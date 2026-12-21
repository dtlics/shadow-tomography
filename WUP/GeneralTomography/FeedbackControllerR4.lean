/-
Copyright (c) 2026 WUP Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import WUP.Foundations.RAMBitModel
import WUP.GeneralTomography.CompiledFresh

/-!
# Exact R4 Arithmetic & Incremental Word-RAM Fresh Feedback Controller (`WUP.GeneralTomography.FeedbackControllerR4`)

Closes **Regression Test R4** and the **Fresh Feedback Controller** obligation of **Item 07**
(the implementation review) on top of `WUP.Foundations.RAMBitModel` (`RAMComp`, `RatWord`,
`ramRatCmp`, `ramRatRoundToDyadic`) and `WUP.GeneralTomography.CompiledFresh`, with ZERO
modifications to any baseline module and ZERO artificial word-width or history-length caps.

## Structure
- **Section 1 (`§1`):** Exact integer/rational geometry of the circular rotation schedule
  `WUP.InfoGain.rotP`, `rotp`, `pathWeight`, `pathCoeff`, and `pathPred`, two-accumulator
  factorization (`pathPred_eq_two_acc`, `|α_j| + |β_j| < 1`), last-turn final-estimator
  factorization (`hHat_eq_last_turn_sum`), and exact R4 evaluation (`r4_exact_params_and_a21`).
- **Section 2 (`§2`):** 100% computable Word-RAM fixed-width helpers and modular step-geometry
  evaluator (`ramArcEval`, `ramRotStepRat`, `ramRotStepCoeffs`) producing exact `RatWord`s and
  `2^(-p_fp)`-accurate dyadic words in `O((log(r * s) + p_fp)^2)` ops (independent of `T`).
- **Section 3 (`§3`):** 100% computable Word-RAM step readout tally (`ramStepReadoutTally`),
  exact-rational safe abort cutoff (`ramSafeRatAbortCoord`, `ramSafeRatAbortStep`), safely-rounded
  fixed-point abort cutoff (`ramSafeRoundedAbortDecision`), and concrete boundary perturbation
  test (`regression_abort_threshold_boundary`).
- **Section 4 (`§4`):** 100% computable `O(1)`-per-step incremental two-accumulator Word-RAM
  Fresh Feedback Controller (`ramFreshCtrlInit`, `ramFreshCtrlPredict`, `ramFreshCtrlUpdate`,
  `ramFreshCtrlRun`, `ramFreshCtrlFinalize`), full inductive invariant, error & abort soundness,
  and strictly linear-in-`T` polynomial Word-RAM total cost.
- **Section 5 (`§5`):** Concrete R4 acceptance & regression theorem
  (`regression_R4_fresh_feedback_controller`).
-/

namespace WUP.GeneralTomography

open BigOperators WUP.Foundations WUP.InfoGain WUP.FeedbackInfo

/-! ## Section 1: Exact Integer/Rational Geometry of `rotP`, `rotp`, `pathPred`, and R4 `a₂₁` -/

section ExactCircularGeometry

/-- Natural-number turn radius `R_q = 4r - 2q`. -/
def rotRadiusNat (r q : ℕ) : ℕ := 4 * r - 2 * q

lemma rotRadiusNat_cast {r q : ℕ} (hqr : q ≤ r) :
    (rotRadiusNat r q : ℝ) = rotRadius r q := by
  unfold rotRadiusNat rotRadius
  have hle : 2 * q ≤ 4 * r := by omega
  rw [Nat.cast_sub hle]
  push_cast
  ring

/-- Exact integer numerator of `arcV1 R (((R - 2) / R) * (k / s))` over `arcDenNat R s k`. -/
def arcNum1Int (R s k : ℕ) : ℤ :=
  let a : ℤ := ((R - 2 : ℕ) : ℤ) * (k : ℤ)
  let b : ℤ := (R : ℤ) * (s : ℤ)
  (b ^ 2 - a ^ 2) * ((R : ℤ) - 1) - 2 * a * b

/-- Exact integer numerator of `arcV2 R (((R - 2) / R) * (k / s))` over `arcDenNat R s k`. -/
def arcNum2Int (R s k : ℕ) : ℤ :=
  let a : ℤ := ((R - 2 : ℕ) : ℤ) * (k : ℤ)
  let b : ℤ := (R : ℤ) * (s : ℤ)
  2 * a * b * ((R : ℤ) - 1) + (b ^ 2 - a ^ 2)

/-- Exact positive natural denominator `b^2 + a^2` of `arcV1` and `arcV2` at step `k`. -/
def arcDenNat (R s k : ℕ) : ℕ :=
  let a : ℕ := (R - 2) * k
  let b : ℕ := R * s
  b ^ 2 + a ^ 2

lemma arcDenNat_pos {R s : ℕ} (hR : 1 ≤ R) (hs : 1 ≤ s) (k : ℕ) :
    0 < arcDenNat R s k := by
  unfold arcDenNat
  exact Nat.add_pos_left (pow_pos (Nat.mul_pos hR hs) 2) _

lemma arcV1_eq_int_div {R s : ℕ} (hR : 2 ≤ R) (hs : 1 ≤ s) (k : ℕ) :
    arcV1 (R : ℝ) ((((R : ℝ) - 2) / (R : ℝ)) * ((k : ℝ) / (s : ℝ))) =
      (arcNum1Int R s k : ℝ) / (arcDenNat R s k : ℝ) := by
  unfold arcV1 arcNum1Int arcDenNat
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hRsub : ((R - 2 : ℕ) : ℝ) = (R : ℝ) - 2 := by
    rw [Nat.cast_sub hR]; norm_num
  have hden1 : (1 : ℝ) + ((((R : ℝ) - 2) / (R : ℝ)) * ((k : ℝ) / (s : ℝ))) ^ 2 ≠ 0 := by positivity
  have hden2 : (((R * s) ^ 2 + ((R - 2) * k) ^ 2 : ℕ) : ℝ) ≠ 0 := by
    have hpos := arcDenNat_pos (by omega : 1 ≤ R) hs k
    unfold arcDenNat at hpos
    exact Nat.cast_ne_zero.mpr hpos.ne'
  push_cast
  rw [hRsub]
  field_simp [hR_pos.ne', hs_pos.ne', hden1, hden2]

lemma arcV2_eq_int_div {R s : ℕ} (hR : 2 ≤ R) (hs : 1 ≤ s) (k : ℕ) :
    arcV2 (R : ℝ) ((((R : ℝ) - 2) / (R : ℝ)) * ((k : ℝ) / (s : ℝ))) =
      (arcNum2Int R s k : ℝ) / (arcDenNat R s k : ℝ) := by
  unfold arcV2 arcNum2Int arcDenNat
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hRsub : ((R - 2 : ℕ) : ℝ) = (R : ℝ) - 2 := by
    rw [Nat.cast_sub hR]; norm_num
  have hden1 : (1 : ℝ) + ((((R : ℝ) - 2) / (R : ℝ)) * ((k : ℝ) / (s : ℝ))) ^ 2 ≠ 0 := by positivity
  have hden2 : (((R * s) ^ 2 + ((R - 2) * k) ^ 2 : ℕ) : ℝ) ≠ 0 := by
    have hpos := arcDenNat_pos (by omega : 1 ≤ R) hs k
    unfold arcDenNat at hpos
    exact Nat.cast_ne_zero.mpr hpos.ne'
  push_cast
  rw [hRsub]
  field_simp [hR_pos.ne', hs_pos.ne', hden1, hden2]

/-- Exact integer numerator of `p_j(q) = arcV1 R t₂ - arcV1 R t₁` over `rotStepDenNat R s step`. -/
def rotStepNum1Int (R s step : ℕ) : ℤ :=
  arcNum1Int R s step * (arcDenNat R s (step - 1) : ℤ) -
    arcNum1Int R s (step - 1) * (arcDenNat R s step : ℤ)

/-- Exact integer numerator of `p_j(q+1) = arcV2 R t₂ - arcV2 R t₁` over `rotStepDenNat R s step`. -/
def rotStepNum2Int (R s step : ℕ) : ℤ :=
  arcNum2Int R s step * (arcDenNat R s (step - 1) : ℤ) -
    arcNum2Int R s (step - 1) * (arcDenNat R s step : ℤ)

/-- Exact positive natural denominator `D_step * D_{step-1}` of `p_j(q)` and `p_j(q+1)`. -/
def rotStepDenNat (R s step : ℕ) : ℕ :=
  arcDenNat R s step * arcDenNat R s (step - 1)

/-- Exact integer numerator of step weight `w_j = -p_j · P_{j-1}` over `D_step * D_{step-1}^2`. -/
def rotWeightNumInt (R s step : ℕ) : ℤ :=
  -(rotStepNum1Int R s step * ((arcDenNat R s (step - 1) : ℤ) + arcNum1Int R s (step - 1)) +
    rotStepNum2Int R s step * (arcNum2Int R s (step - 1) - (arcDenNat R s (step - 1) : ℤ)))

/-- Exact integer numerator of `α_j = -p_j(q) / w_j` over `rotWeightNumInt R s step`. -/
def rotAlphaNumInt (R s step : ℕ) : ℤ :=
  -(rotStepNum1Int R s step * (arcDenNat R s (step - 1) : ℤ))

/-- Exact integer numerator of `β_j = -p_j(q+1) / w_j` over `rotWeightNumInt R s step`. -/
def rotBetaNumInt (R s step : ℕ) : ℤ :=
  -(rotStepNum2Int R s step * (arcDenNat R s (step - 1) : ℤ))

lemma rotStepDenNat_pos {R s : ℕ} (hR : 1 ≤ R) (hs : 1 ≤ s) (step : ℕ) :
    0 < rotStepDenNat R s step :=
  Nat.mul_pos (arcDenNat_pos hR hs step) (arcDenNat_pos hR hs (step - 1))

/-- Exact rational identities for `rotp`, `pathWeight`, `α_j = -p_j(q) / w_j`, and
    `β_j = -p_j(q+1) / w_j` at any step `j > 0` of the circular rotation schedule. -/
theorem rotp_step_exact_rationals {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (j : Fin (g * rotStep r γ + 1)) (hj : 0 < j.val) :
    let s := rotStep r γ
    let q := (j.val - 1) / s
    let step := (j.val - 1) % s + 1
    let R := rotRadiusNat r q
    have hq_lt : q < g := (rotp_step_coords hg hgr hγ0 hγ1 j hj).1
    rotp r g γ j ⟨q, by omega⟩ = (rotStepNum1Int R s step : ℝ) / (rotStepDenNat R s step : ℝ) ∧
    rotp r g γ j ⟨q + 1, by omega⟩ = (rotStepNum2Int R s step : ℝ) / (rotStepDenNat R s step : ℝ) ∧
    pathWeight (rotp r g γ) j =
      (rotWeightNumInt R s step : ℝ) /
        ((arcDenNat R s step : ℝ) * (arcDenNat R s (step - 1) : ℝ) ^ 2) ∧
    0 < rotWeightNumInt R s step ∧
    -(rotp r g γ j ⟨q, by omega⟩) / pathWeight (rotp r g γ) j =
      (rotAlphaNumInt R s step : ℝ) / (rotWeightNumInt R s step : ℝ) ∧
    -(rotp r g γ j ⟨q + 1, by omega⟩) / pathWeight (rotp r g γ) j =
      (rotBetaNumInt R s step : ℝ) / (rotWeightNumInt R s step : ℝ) := by
  intro s q step R hq_lt
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hs_pos : 0 < s := (rotStep_bounds hr1 hγ0 hγ1).1
  have hcoords := rotp_step_coords hg hgr hγ0 hγ1 j hj
  dsimp only at hcoords
  obtain ⟨_, hstep1, hstep_le, _, _, _, hcoord, _, _⟩ := hcoords
  have hgeom := rotp_step_geom hg hgr hγ0 hγ1 j hj
  dsimp only at hgeom
  have hR_eq : (R : ℝ) = rotRadius r q := rotRadiusNat_cast (by omega)
  have hR4 : 4 ≤ R := by dsimp only [R, rotRadiusNat]; omega
  have hD2_pos : (0 : ℝ) < (arcDenNat R s step : ℝ) :=
    Nat.cast_pos.mpr (arcDenNat_pos (by omega) hs_pos step)
  have hD1_pos : (0 : ℝ) < (arcDenNat R s (step - 1) : ℝ) :=
    Nat.cast_pos.mpr (arcDenNat_pos (by omega) hs_pos (step - 1))
  have hpq : rotp r g γ j ⟨q, by omega⟩ =
      (rotStepNum1Int R s step : ℝ) / (rotStepDenNat R s step : ℝ) := by
    have h := hcoord ⟨q, by omega⟩
    change rotp r g γ j ⟨q, by omega⟩ =
      if q = q then arcV1 (rotRadius r q) ((rotRadius r q - 2) / rotRadius r q * ((step : ℝ) / (s : ℝ))) -
          arcV1 (rotRadius r q) ((rotRadius r q - 2) / rotRadius r q * (((step - 1 : ℕ) : ℝ) / (s : ℝ)))
      else _ at h
    rw [ite_eq_left rfl, ← hR_eq] at h
    rw [h, arcV1_eq_int_div (by omega) hs_pos step, arcV1_eq_int_div (by omega) hs_pos (step - 1)]
    unfold rotStepNum1Int rotStepDenNat
    push_cast
    field_simp [hD2_pos.ne', hD1_pos.ne']
  have hpq1 : rotp r g γ j ⟨q + 1, by omega⟩ =
      (rotStepNum2Int R s step : ℝ) / (rotStepDenNat R s step : ℝ) := by
    have h := hcoord ⟨q + 1, by omega⟩
    have hne : q + 1 ≠ q := by omega
    change rotp r g γ j ⟨q + 1, by omega⟩ =
      if q + 1 = q then _
      else if q + 1 = q + 1 then
        arcV2 (rotRadius r q) ((rotRadius r q - 2) / rotRadius r q * ((step : ℝ) / (s : ℝ))) -
          arcV2 (rotRadius r q) ((rotRadius r q - 2) / rotRadius r q * (((step - 1 : ℕ) : ℝ) / (s : ℝ)))
      else 0 at h
    rw [ite_eq_right hne, ite_eq_left rfl, ← hR_eq] at h
    rw [h, arcV2_eq_int_div (by omega) hs_pos step, arcV2_eq_int_div (by omega) hs_pos (step - 1)]
    unfold rotStepNum2Int rotStepDenNat
    push_cast
    field_simp [hD2_pos.ne', hD1_pos.ne']
  have hw_eq : pathWeight (rotp r g γ) j =
      (rotWeightNumInt R s step : ℝ) /
        ((arcDenNat R s step : ℝ) * (arcDenNat R s (step - 1) : ℝ) ^ 2) := by
    unfold pathWeight
    have hj_lt : j.val < g * s + 1 := j.isLt
    have hjPrev_lt : j.val - 1 < g * s + 1 := by omega
    have hPprev_sum : ∀ c : Fin (g + 1),
        ∑ k ∈ Finset.univ.filter (· < j), rotp r g γ k c = rotP r g γ ⟨j.val - 1, hjPrev_lt⟩ c := by
      intro c
      have hfilt : Finset.univ.filter (· < j) =
          Finset.univ.filter (· ≤ (⟨j.val - 1, hjPrev_lt⟩ : Fin (g * s + 1))) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]; omega
      rw [hfilt]
      exact congrFun (rotP_eq_cumWeight r g γ ⟨j.val - 1, hjPrev_lt⟩) c
    simp_rw [hPprev_sum]
    let cq : Fin (g + 1) := ⟨q, by omega⟩
    let cq1 : Fin (g + 1) := ⟨q + 1, by omega⟩
    have hcq_ne : cq ≠ cq1 := fun h => by have := congrArg Fin.val h; dsimp [cq, cq1] at this; omega
    have hsum2 : ∑ c : Fin (g + 1), rotp r g γ j c * rotP r g γ ⟨j.val - 1, hjPrev_lt⟩ c =
        rotp r g γ j cq * rotP r g γ ⟨j.val - 1, hjPrev_lt⟩ cq +
        rotp r g γ j cq1 * rotP r g γ ⟨j.val - 1, hjPrev_lt⟩ cq1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cq)]
      have hmem : cq1 ∈ Finset.univ.erase cq := Finset.mem_erase.mpr ⟨hcq_ne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have hz : ∑ c ∈ (Finset.univ.erase cq).erase cq1,
          rotp r g γ j c * rotP r g γ ⟨j.val - 1, hjPrev_lt⟩ c = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        have h1 : c.val ≠ q := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1 (Fin.ext h)
        have h2 : c.val ≠ q + 1 := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext h)
        have hc0 := hcoord c
        change rotp r g γ j c = if c.val = q then _ else if c.val = q + 1 then _ else 0 at hc0
        rw [ite_eq_right h1, ite_eq_right h2] at hc0
        rw [hc0, zero_mul]
      rw [hz, add_zero]
    rw [hsum2]
    have hdm : q * s + (j.val - 1) % s = j.val - 1 := by
      dsimp [q]; rw [mul_comm]; exact Nat.div_add_mod (j.val - 1) s
    have hstep_sub : step - 1 = (j.val - 1) % s := rfl
    have hjPrev_eq : j.val - 1 = q * s + (step - 1) := by rw [hstep_sub]; exact hdm.symm
    have hstep_pred_le : step - 1 ≤ s := by
      have : (j.val - 1) % s < s := Nat.mod_lt _ hs_pos
      omega
    have hPprev_eval := rotP_turn_eval hg hgr hγ0 q (step - 1) hq_lt hstep_pred_le
      (hjPrev_eq ▸ hjPrev_lt)
    dsimp only at hPprev_eval
    have hPq : rotP r g γ ⟨j.val - 1, hjPrev_lt⟩ cq =
        1 + (arcNum1Int R s (step - 1) : ℝ) / (arcDenNat R s (step - 1) : ℝ) := by
      have h1 : rotP r g γ ⟨j.val - 1, hjPrev_lt⟩ cq =
          rotP r g γ ⟨q * s + (step - 1), hjPrev_eq ▸ hjPrev_lt⟩ cq := by
        congr 1; exact Fin.ext hjPrev_eq
      rw [h1]
      have hev := hPprev_eval cq
      have hlt : ¬ q < q := lt_irrefl q
      change rotP r g γ ⟨q * s + (step - 1), hjPrev_eq ▸ hjPrev_lt⟩ cq =
        if q < q then 2
        else if q = q then 1 + arcV1 (rotRadius r q) ((rotRadius r q - 2) / rotRadius r q * (((step - 1 : ℕ) : ℝ) / (s : ℝ)))
        else _ at hev
      rw [ite_eq_right hlt, ite_eq_left rfl, ← hR_eq] at hev
      rw [hev, arcV1_eq_int_div (by omega) hs_pos (step - 1)]
    have hPq1 : rotP r g γ ⟨j.val - 1, hjPrev_lt⟩ cq1 =
        -1 + (arcNum2Int R s (step - 1) : ℝ) / (arcDenNat R s (step - 1) : ℝ) := by
      have h1 : rotP r g γ ⟨j.val - 1, hjPrev_lt⟩ cq1 =
          rotP r g γ ⟨q * s + (step - 1), hjPrev_eq ▸ hjPrev_lt⟩ cq1 := by
        congr 1; exact Fin.ext hjPrev_eq
      rw [h1]
      have hev := hPprev_eval cq1
      have hlt : ¬ q + 1 < q := by omega
      have hne : q + 1 ≠ q := by omega
      change rotP r g γ ⟨q * s + (step - 1), hjPrev_eq ▸ hjPrev_lt⟩ cq1 =
        if q + 1 < q then 2
        else if q + 1 = q then _
        else if q + 1 = q + 1 then
          -1 + arcV2 (rotRadius r q) ((rotRadius r q - 2) / rotRadius r q * (((step - 1 : ℕ) : ℝ) / (s : ℝ)))
        else 0 at hev
      rw [ite_eq_right hlt, ite_eq_right hne, ite_eq_left rfl, ← hR_eq] at hev
      rw [hev, arcV2_eq_int_div (by omega) hs_pos (step - 1)]
    rw [hpq, hpq1, hPq, hPq1]
    unfold rotWeightNumInt rotStepDenNat
    push_cast
    field_simp [hD2_pos.ne', hD1_pos.ne']
    ring
  have hw_pos : 0 < pathWeight (rotp r g γ) j := by
    have hlo := hgeom.2.2.2.2.1
    linarith
  have hW_pos : 0 < rotWeightNumInt R s step := by
    have hW_posR : (0 : ℝ) < (rotWeightNumInt R s step : ℝ) := by
      rw [hw_eq] at hw_pos
      have hden_pos : (0 : ℝ) < (arcDenNat R s step : ℝ) * (arcDenNat R s (step - 1) : ℝ) ^ 2 := by
        positivity
      exact (div_pos_iff_of_pos_right hden_pos).mp hw_pos
    exact_mod_cast hW_posR
  have hW_ne : (rotWeightNumInt R s step : ℝ) ≠ 0 := by exact_mod_cast hW_pos.ne'
  have hα : -(rotp r g γ j ⟨q, by omega⟩) / pathWeight (rotp r g γ) j =
      (rotAlphaNumInt R s step : ℝ) / (rotWeightNumInt R s step : ℝ) := by
    rw [hpq, hw_eq]
    unfold rotAlphaNumInt rotStepDenNat
    push_cast
    field_simp [hD2_pos.ne', hD1_pos.ne', hW_ne]
  have hβ : -(rotp r g γ j ⟨q + 1, by omega⟩) / pathWeight (rotp r g γ) j =
      (rotBetaNumInt R s step : ℝ) / (rotWeightNumInt R s step : ℝ) := by
    rw [hpq1, hw_eq]
    unfold rotBetaNumInt rotStepDenNat
    push_cast
    field_simp [hD2_pos.ne', hD1_pos.ne', hW_ne]
  exact ⟨hpq, hpq1, hw_eq, hW_pos, hα, hβ⟩

/-- **Two-Accumulator Factorization of `pathPred` (`pathPred_eq_two_acc`)**:
    On the circular rotation schedule `rotp r g γ`, every step `j > 0` (turn `q = (j - 1) / s`)
    satisfies the exact `O(1)`-coordinate identity
    `pathPred (rotp r g γ) y j i = α_j * Z_{j-1}(q, i) + β_j * Z_{j-1}(q + 1, i)`,
    where `Z_{j-1}(c, i) = ∑_{k < j} p_k(c) * y_k(i)` and `|α_j| + |β_j| < 1`! -/
theorem pathPred_eq_two_acc {r g : ℕ} {γ : ℝ} {ι : Type}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (y : Fin (g * rotStep r γ + 1) → ι → ℝ)
    (j : Fin (g * rotStep r γ + 1)) (hj : 0 < j.val) (i : ι) :
    let s := rotStep r γ
    let q := (j.val - 1) / s
    have hq_lt : q < g := (rotp_step_coords hg hgr hγ0 hγ1 j hj).1
    let α := -(rotp r g γ j ⟨q, by omega⟩) / pathWeight (rotp r g γ) j
    let β := -(rotp r g γ j ⟨q + 1, by omega⟩) / pathWeight (rotp r g γ) j
    pathPred (rotp r g γ) y j i =
      α * (∑ k ∈ Finset.univ.filter (· < j), rotp r g γ k ⟨q, by omega⟩ * y k i) +
      β * (∑ k ∈ Finset.univ.filter (· < j), rotp r g γ k ⟨q + 1, by omega⟩ * y k i) := by
  intro s q hq_lt α β
  have hcoords := rotp_step_coords hg hgr hγ0 hγ1 j hj
  dsimp only at hcoords
  obtain ⟨_, _, _, _, _, _, hcoord, _, _⟩ := hcoords
  let cq : Fin (g + 1) := ⟨q, by omega⟩
  let cq1 : Fin (g + 1) := ⟨q + 1, by omega⟩
  have hcq_ne : cq ≠ cq1 := fun h => by have := congrArg Fin.val h; dsimp [cq, cq1] at this; omega
  have hgram2 : ∀ k : Fin (g * s + 1),
      pathGram (rotp r g γ) j k =
        rotp r g γ j cq * rotp r g γ k cq + rotp r g γ j cq1 * rotp r g γ k cq1 := fun k => by
    unfold pathGram vecDot
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cq)]
    have hmem : cq1 ∈ Finset.univ.erase cq := Finset.mem_erase.mpr ⟨hcq_ne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have hz : ∑ c ∈ (Finset.univ.erase cq).erase cq1, rotp r g γ j c * rotp r g γ k c = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      have h1 : c.val ≠ q := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1 (Fin.ext h)
      have h2 : c.val ≠ q + 1 := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext h)
      have hc0 := hcoord c
      change rotp r g γ j c = if c.val = q then _ else if c.val = q + 1 then _ else 0 at hc0
      rw [ite_eq_right h1, ite_eq_right h2] at hc0
      rw [hc0, zero_mul]
    rw [hz, add_zero]
  unfold pathPred pathCoeff
  simp_rw [hgram2]
  have hterm : ∀ k : Fin (g * s + 1),
      -(rotp r g γ j cq * rotp r g γ k cq + rotp r g γ j cq1 * rotp r g γ k cq1) /
          pathWeight (rotp r g γ) j * y k i =
        α * (rotp r g γ k cq * y k i) + β * (rotp r g γ k cq1 * y k i) := fun k => by
    dsimp only [α, β, cq, cq1]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Contraction bound: `0 < α_j < 1`, `-1 < β_j < 0`, and `|α_j| + |β_j| < 1` at EVERY step `j > 0`,
    so fixed-point accumulator rounding error is NEVER amplified by prediction weights! -/
theorem rotp_alpha_beta_contraction {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (j : Fin (g * rotStep r γ + 1)) (hj : 0 < j.val) :
    let s := rotStep r γ
    let q := (j.val - 1) / s
    have hq_lt : q < g := (rotp_step_coords hg hgr hγ0 hγ1 j hj).1
    let α := -(rotp r g γ j ⟨q, by omega⟩) / pathWeight (rotp r g γ) j
    let β := -(rotp r g γ j ⟨q + 1, by omega⟩) / pathWeight (rotp r g γ) j
    0 < α ∧ β < 0 ∧ |α| + |β| < 1 := by
  intro s q hq_lt α β
  have hcoords := rotp_step_coords hg hgr hγ0 hγ1 j hj
  dsimp only at hcoords
  obtain ⟨_, _, _, _, _, _, hcoord, hneg1, hpos2⟩ := hcoords
  have hgeom := rotp_step_geom hg hgr hγ0 hγ1 j hj
  dsimp only at hgeom
  have hw_eq : pathWeight (rotp r g γ) j = vecL1 (rotp r g γ j) + vecNormSq (rotp r g γ j) / 2 :=
    hgeom.1
  have hw_pos : 0 < pathWeight (rotp r g γ) j := by linarith [hgeom.2.2.2.2.1]
  let cq : Fin (g + 1) := ⟨q, by omega⟩
  let cq1 : Fin (g + 1) := ⟨q + 1, by omega⟩
  have hcq_ne : cq ≠ cq1 := fun h => by have := congrArg Fin.val h; dsimp [cq, cq1] at this; omega
  have hpq_neg : rotp r g γ j cq < 0 := by
    have h := hcoord cq
    change rotp r g γ j cq = if q = q then _ else _ at h
    rw [ite_eq_left rfl] at h; rw [h]; exact hneg1
  have hpq1_pos : 0 < rotp r g γ j cq1 := by
    have h := hcoord cq1
    have hne : q + 1 ≠ q := by omega
    change rotp r g γ j cq1 = if q + 1 = q then _ else if q + 1 = q + 1 then _ else 0 at h
    rw [ite_eq_right hne, ite_eq_left rfl] at h; rw [h]; exact hpos2
  have hl1_eq : vecL1 (rotp r g γ j) = -(rotp r g γ j cq) + rotp r g γ j cq1 := by
    unfold vecL1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cq)]
    have hmem : cq1 ∈ Finset.univ.erase cq := Finset.mem_erase.mpr ⟨hcq_ne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have hz : ∑ c ∈ (Finset.univ.erase cq).erase cq1, |rotp r g γ j c| = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      have h1 : c.val ≠ q := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1 (Fin.ext h)
      have h2 : c.val ≠ q + 1 := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext h)
      have hc0 := hcoord c
      change rotp r g γ j c = if c.val = q then _ else if c.val = q + 1 then _ else 0 at hc0
      rw [ite_eq_right h1, ite_eq_right h2] at hc0
      simp [hc0]
    rw [hz, add_zero, abs_of_neg hpq_neg, abs_of_pos hpq1_pos]
  have hnsq_pos : 0 < vecNormSq (rotp r g γ j) := by
    have hge := hgeom.2.1
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (le_trans hg hgr)
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (rotStep_bounds (le_trans hg hgr) hγ0 hγ1).1
    have hsq_pos : 0 < Real.sqrt (vecNormSq (rotp r g γ j)) := lt_of_lt_of_le (by positivity) hge
    exact Real.sqrt_pos.mp hsq_pos
  have hα_pos : 0 < α := div_pos (neg_pos.mpr hpq_neg) hw_pos
  have hβ_neg : β < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hpq1_pos) hw_pos
  refine ⟨hα_pos, hβ_neg, ?_⟩
  rw [abs_of_pos hα_pos, abs_of_neg hβ_neg]
  have hsum : α + -β = (-(rotp r g γ j cq) + rotp r g γ j cq1) / pathWeight (rotp r g γ) j := by
    dsimp only [α, β, cq, cq1]; ring
  rw [hsum, div_lt_one hw_pos]
  linarith [hw_eq, hl1_eq, hnsq_pos]

/-- Exact integer value of the final-turn denominator `rotP r g γ T ⟨g, _⟩ = 4r - 2g > 0`. -/
lemma rotP_final_last_coord {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    rotP r g γ ⟨g * rotStep r γ, Nat.lt_succ_self _⟩ ⟨g, Nat.lt_succ_self g⟩ =
      ((4 * r - 2 * g : ℕ) : ℝ) := by
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hs_pos : 0 < rotStep r γ := (rotStep_bounds hr1 hγ0 hγ1).1
  have hT_eq : g * rotStep r γ = (g - 1) * rotStep r γ + rotStep r γ := by
    cases g with
    | zero => omega
    | succ g' => simp only [Nat.add_sub_cancel, Nat.succ_mul]
  have hev := rotP_turn_eval hg hgr hγ0 (g - 1) (rotStep r γ) (by omega) le_rfl
    (hT_eq ▸ Nat.lt_succ_self _) ⟨g, Nat.lt_succ_self g⟩
  dsimp only at hev
  have hidx : rotP r g γ ⟨g * rotStep r γ, Nat.lt_succ_self _⟩ ⟨g, Nat.lt_succ_self g⟩ =
      rotP r g γ ⟨(g - 1) * rotStep r γ + rotStep r γ, hT_eq ▸ Nat.lt_succ_self _⟩ ⟨g, Nat.lt_succ_self g⟩ := by
    congr 1; exact Fin.ext hT_eq
  rw [hidx, hev]
  have hlt : ¬ g < g - 1 := by omega
  have hne : g ≠ g - 1 := by omega
  have heq : g = g - 1 + 1 := by omega
  rw [ite_eq_right hlt, ite_eq_right hne, ite_eq_left heq]
  rw [div_self (Nat.cast_ne_zero.mpr hs_pos.ne'), mul_one]
  have hR4 : 4 ≤ rotRadius r (g - 1) := by
    unfold rotRadius
    have h1 : ((g - 1 : ℕ) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (show g - 1 + 1 ≤ r by omega)
    have h2 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    linarith
  rw [(arc_at_end hR4).2]
  unfold rotRadius
  have hsub1 : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by rw [Nat.cast_sub hg]; norm_num
  have hsub2 : ((4 * r - 2 * g : ℕ) : ℝ) = 4 * (r : ℝ) - 2 * (g : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 * g ≤ 4 * r)]; push_cast; ring
  rw [hsub1, hsub2]; ring

/-- Final estimator `StateIndepFeedbackSpec.hHat` ONLY sums over the final turn `q = g - 1`
    (steps `(g - 1) * s < j ≤ g * s`) with exact positive integer denominator `4 * r - 2 * g`! -/
theorem hHat_eq_last_turn_sum {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (S : StateIndepFeedbackSpec d r g M B γ) (u_star : ℝ)
    (h : WUP.FeedbackInfo.DepPrefix S.StepOut (g * rotStep r γ + 1)) (i : Fin M) :
    S.hHat u_star h i =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (g * rotStep r γ + 1) =>
          (g - 1) * rotStep r γ < j.val),
        rotp r g γ j ⟨g, Nat.lt_succ_self g⟩ *
          ∑ l : Fin (S.B_nat j.val),
            (1 / Real.sqrt (S.N_cnt j.val i : ℝ)) *
              ∑ q ∈ Finset.univ.filter (fun q : Fin (S.S_shot j.val) => S.shotCoord j.val q = i),
                signVal (depGet j.val j.isLt h l q).1) /
      (((4 * r - 2 * g : ℕ) : ℝ) * (2 * u_star * (B : ℝ))) := by
  unfold StateIndepFeedbackSpec.hHat
  rw [rotP_final_last_coord hg hgr hγ0 hγ1]
  have hterm : ∀ j : Fin (g * rotStep r γ + 1),
      ((rotp r g γ j ⟨g, Nat.lt_succ_self g⟩ / ((4 * r - 2 * g : ℕ) : ℝ)) / (2 * u_star * (B : ℝ))) *
          (∑ l : Fin (S.B_nat j.val),
            (1 / Real.sqrt (S.N_cnt j.val i : ℝ)) *
              ∑ q ∈ Finset.univ.filter (fun q : Fin (S.S_shot j.val) => S.shotCoord j.val q = i),
                signVal (depGet j.val j.isLt h l q).1) =
        (rotp r g γ j ⟨g, Nat.lt_succ_self g⟩ *
          (∑ l : Fin (S.B_nat j.val),
            (1 / Real.sqrt (S.N_cnt j.val i : ℝ)) *
              ∑ q ∈ Finset.univ.filter (fun q : Fin (S.S_shot j.val) => S.shotCoord j.val q = i),
                signVal (depGet j.val j.isLt h l q).1)) /
          (((4 * r - 2 * g : ℕ) : ℝ) * (2 * u_star * (B : ℝ))) := fun j => by
    rw [div_div, div_mul_eq_mul_div]
  simp_rw [hterm, ← Finset.sum_div]
  congr 1
  have hs_pos : 0 < rotStep r γ := (rotStep_bounds (le_trans hg hgr) hγ0 hγ1).1
  symm
  refine Finset.sum_subset (fun j hj => ?_) (fun j hj hnot => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hnot
    have hq_lt : (j.val - 1) / rotStep r γ < g - 1 := by
      have hle : j.val - 1 < (g - 1) * rotStep r γ := by omega
      exact (Nat.div_lt_iff_lt_mul hs_pos).mpr hle
    have hcoord := (rotp_step_coords hg hgr hγ0 hγ1 j hj).2.2.2.2.2.2.1 ⟨g, Nat.lt_succ_self g⟩
    have hne1 : g ≠ (j.val - 1) / rotStep r γ := by omega
    have hne2 : g ≠ (j.val - 1) / rotStep r γ + 1 := by omega
    change rotp r g γ j ⟨g, Nat.lt_succ_self g⟩ =
      if g = (j.val - 1) / rotStep r γ then _ else if g = (j.val - 1) / rotStep r γ + 1 then _ else 0 at hcoord
    rw [ite_eq_right hne1, ite_eq_right hne2] at hcoord
    rw [hcoord, zero_mul]

/-- **Exact R4 Parameter & Circular-Path Evaluation (`r4_exact_params_and_a21`)**:
    Reproduces R4 verbatim from the actual Lean definitions (`peelingLevels`, `peelingX`,
    `freshParams`, `rotStep`, `rotp`, `pathCoeff`, `paperLog`). -/
theorem r4_exact_params_and_a21 :
    let fp := WUP.FeedbackInfo.freshParams (peelingX 2 0 : ℝ) (1 / (64 * (2 : ℝ))) 1 true
    let L_cap := Nat.ceil (paperLog (max 2 ((2 : ℝ) * ((1 + 1 : ℕ) : ℝ) * (1 : ℝ) / (1 / 2 : ℝ))))
    peelingLevels (1 / 2 : ℝ) = 3 ∧
    peelingX 2 0 = 32768 ∧
    fp.kX = 15 ∧
    fp.g = 32 ∧
    fp.r = 40960 ∧
    fp.s = 10485760 ∧
    fp.g * fp.s = 335544320 ∧
    L_cap = 3 ∧
    L_cap < fp.g * fp.s ∧
    WUP.InfoGain.pathCoeff (WUP.InfoGain.rotp 40960 32 1)
      ⟨2, by
        have hs : rotStep 40960 1 = 10485760 := by
          unfold rotStep; rw [div_one, Nat.ceil_natCast]
        omega⟩
      ⟨1, by
        have hs : rotStep 40960 1 = 10485760 := by
          unfold rotStep; rw [div_one, Nat.ceil_natCast]
        omega⟩ =
      (-11528933573668728995840 : ℝ) / 374699453811557987942399 ∧
    Nat.gcd 11528933573668728995840 374699453811557987942399 = 1 ∧
    (∀ (m : ℤ) (k : ℕ),
      (-11528933573668728995840 : ℝ) / 374699453811557987942399 ≠ (m : ℝ) / (2 : ℝ) ^ k) := by
  intro fp L_cap
  have hX : peelingX 2 0 = 32768 := by
    dsimp only [peelingX, peelingAExp]
    have hclog2 : Nat.clog 2 2 = 1 := by decide
    rw [hclog2]; norm_num
  have hJ : peelingLevels (1 / 2 : ℝ) = 3 := by
    unfold peelingLevels
    have hpos : (0 : ℝ) < 1 / 2 := by norm_num
    rw [dite_eq_left hpos]
    have hle : Nat.find (exists_three_fourth_pow_le hpos) ≤ 3 :=
      Nat.find_min' _ (by norm_num)
    have hge : 3 ≤ Nat.find (exists_three_fourth_pow_le hpos) := by
      by_contra hlt; push Not at hlt
      have hspec := Nat.find_spec (exists_three_fourth_pow_le hpos)
      set m := Nat.find (exists_three_fourth_pow_le hpos)
      interval_cases m <;> norm_num at hspec
    omega
  have hkX : fp.kX = 15 := by
    change Nat.clog 2 ⌈(peelingX 2 0 : ℝ)⌉₊ = 15
    rw [hX, Nat.ceil_natCast, show (32768 : ℕ) = 2 ^ 15 by norm_num, Nat.clog_pow 2 15 (by norm_num)]
  have hg : fp.g = 32 := by
    have : fp.g = 2 * fp.kX + 2 := rfl
    rw [this, hkX]
  have hr : fp.r = 40960 := by
    have hdef : fp.r = max fp.g ⌈10 * (fp.g : ℝ) / (1 / (64 * (2 : ℝ)))⌉₊ := rfl
    rw [hdef, hg]
    have h40960 : 10 * ((32 : ℕ) : ℝ) / (1 / (64 * (2 : ℝ))) = ((40960 : ℕ) : ℝ) := by norm_num
    rw [h40960, Nat.ceil_natCast]
    norm_num
  have hs : rotStep 40960 1 = 10485760 := by
    unfold rotStep
    rw [div_one, Nat.ceil_natCast]
  have hfps : fp.s = 10485760 := by
    have hdef : fp.s = rotStep fp.r 1 := rfl
    rw [hdef, hr, hs]
  have hLcap : L_cap = 3 := by
    dsimp only [L_cap]
    have h8 : max (2 : ℝ) ((2 : ℝ) * ((1 + 1 : ℕ) : ℝ) * (1 : ℝ) / (1 / 2 : ℝ)) = 8 := by norm_num
    rw [h8]
    unfold paperLog
    have hlog8 : Real.logb 2 (8 : ℝ) = 3 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]; norm_num
    rw [hlog8, show max (1 : ℝ) 3 = ((3 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  have ha21 : WUP.InfoGain.pathCoeff (WUP.InfoGain.rotp 40960 32 1)
        ⟨2, by omega⟩ ⟨1, by omega⟩ =
      (-11528933573668728995840 : ℝ) / 374699453811557987942399 := by
    have h1 := rotp_step_exact_rationals (r := 40960) (g := 32) (γ := 1)
      (by omega) (by omega) zero_lt_one le_rfl ⟨1, by omega⟩ (by norm_num)
    have h2 := rotp_step_exact_rationals (r := 40960) (g := 32) (γ := 1)
      (by omega) (by omega) zero_lt_one le_rfl ⟨2, by omega⟩ (by norm_num)
    have hq1 : (1 - 1) / rotStep 40960 1 = 0 := by rw [hs]
    have hst1 : (1 - 1) % rotStep 40960 1 + 1 = 1 := by rw [hs]
    have hq2 : (2 - 1) / rotStep 40960 1 = 0 := by rw [hs]
    have hst2 : (2 - 1) % rotStep 40960 1 + 1 = 2 := by rw [hs]
    have hc2 := (rotp_step_coords (r := 40960) (g := 32) (γ := 1)
      (by omega) (by omega) zero_lt_one le_rfl ⟨2, by omega⟩ (by norm_num)).2.2.2.2.2.2.1
    have hgram : pathGram (rotp 40960 32 1) ⟨2, by omega⟩ ⟨1, by omega⟩ =
        rotp 40960 32 1 ⟨2, by omega⟩ ⟨0, by omega⟩ * rotp 40960 32 1 ⟨1, by omega⟩ ⟨0, by omega⟩ +
        rotp 40960 32 1 ⟨2, by omega⟩ ⟨1, by omega⟩ * rotp 40960 32 1 ⟨1, by omega⟩ ⟨1, by omega⟩ := by
      unfold pathGram vecDot
      let c0 : Fin 33 := ⟨0, by omega⟩
      let c1 : Fin 33 := ⟨1, by omega⟩
      have hne : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; dsimp [c0, c1] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
      have hmem : c1 ∈ Finset.univ.erase c0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have hz : ∑ c ∈ (Finset.univ.erase c0).erase c1,
          rotp 40960 32 1 ⟨2, by omega⟩ c * rotp 40960 32 1 ⟨1, by omega⟩ c = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        have hn0 : c.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1 (Fin.ext h)
        have hn1 : c.val ≠ 1 := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext h)
        have hcc := hc2 c
        dsimp only at hcc
        rw [hq2, ite_eq_right hn0, ite_eq_right hn1] at hcc
        rw [hcc, zero_mul]
      rw [hz, add_zero]
    unfold pathCoeff
    rw [hgram]
    dsimp only at h1 h2
    have h1_0 : rotp 40960 32 1 ⟨1, by omega⟩ ⟨0, by omega⟩ =
        (rotStepNum1Int 163840 10485760 1 : ℝ) / (rotStepDenNat 163840 10485760 1 : ℝ) := by
      simpa only [hq1, hst1, hs, rotRadiusNat] using h1.1
    have h1_1 : rotp 40960 32 1 ⟨1, by omega⟩ ⟨1, by omega⟩ =
        (rotStepNum2Int 163840 10485760 1 : ℝ) / (rotStepDenNat 163840 10485760 1 : ℝ) := by
      simpa only [hq1, hst1, hs, rotRadiusNat] using h1.2.1
    have h2_0 : rotp 40960 32 1 ⟨2, by omega⟩ ⟨0, by omega⟩ =
        (rotStepNum1Int 163840 10485760 2 : ℝ) / (rotStepDenNat 163840 10485760 2 : ℝ) := by
      simpa only [hq2, hst2, hs, rotRadiusNat] using h2.1
    have h2_1 : rotp 40960 32 1 ⟨2, by omega⟩ ⟨1, by omega⟩ =
        (rotStepNum2Int 163840 10485760 2 : ℝ) / (rotStepDenNat 163840 10485760 2 : ℝ) := by
      simpa only [hq2, hst2, hs, rotRadiusNat] using h2.2.1
    have hw2 : pathWeight (rotp 40960 32 1) ⟨2, by omega⟩ =
        (rotWeightNumInt 163840 10485760 2 : ℝ) /
          ((arcDenNat 163840 10485760 2 : ℝ) * (arcDenNat 163840 10485760 1 : ℝ) ^ 2) := by
      simpa only [hq2, hst2, hs, rotRadiusNat] using h2.2.2.1
    rw [h1_0, h1_1, h2_0, h2_1, hw2]
    norm_num [rotStepNum1Int, rotStepNum2Int, rotStepDenNat, rotWeightNumInt,
      arcNum1Int, arcNum2Int, arcDenNat]
  have hodd := regression_R4_odd_denom_rational 0
  refine ⟨hJ, hX, hkX, hg, hr, hfps, by rw [hg, hfps], hLcap, by rw [hLcap, hg, hfps]; omega,
    ha21, hodd.1, hodd.2.1⟩

end ExactCircularGeometry

/-! ## Section 2: Computable Word-RAM Fixed-Width Helpers & Step-Geometry Evaluator (`RAMComp`) -/

section ComputableStepGeometry

private lemma ramBNot_val (x : Bool) : (RAMComp.ramBNot x).val = !x := rfl
private lemma ramBNot_totalOps (x : Bool) : (RAMComp.ramBNot x).cost.totalOps = 1 := rfl
private lemma ramBOr_val (x y : Bool) : (RAMComp.ramBOr x y).val = (x || y) := rfl
private lemma ramBOr_totalOps (x y : Bool) : (RAMComp.ramBOr x y).cost.totalOps = 1 := rfl
private lemma ramWordMux_val (w : ℕ) (sel : Bool) (x y : BitWord w) :
    (RAMComp.ramWordMux w sel x y).val = (if sel then x else y) := wordMux_val w sel x y
private lemma ramWordMux_totalOps (w : ℕ) (sel : Bool) (x y : BitWord w) :
    (RAMComp.ramWordMux w sel x y).cost.totalOps = w := by
  change (wordMux w sel x y).steps + 0 = w; rw [add_zero, wordMux_steps]
private lemma ramIntCmp_val (w : ℕ) (x y : BitWord w) :
    (RAMComp.ramIntCmp w x y).val = decide (intWordToInt x ≤ intWordToInt y) := intCmp_val w x y
private lemma ramIntCmp_totalOps_le (w : ℕ) (x y : BitWord w) :
    (RAMComp.ramIntCmp w x y).cost.totalOps ≤ 8 * w + 2 := by
  change (intCmp w x y).steps + 0 ≤ 8 * w + 2; rw [add_zero]; exact intCmp_steps_le w x y

/-- Zero-gate structural wire sign-extension of a `(w₁ + 1)`-bit signed word to `(w₂ + 1)` bits. -/
def signExtendTo {w₁ w₂ : ℕ} (h : w₁ ≤ w₂) (x : BitWord (w₁ + 1)) : BitWord (w₂ + 1) :=
  fun i => signExtendBy w₁ (w₂ - w₁) x ⟨i.val, by omega⟩

lemma intWordToInt_signExtendTo {w₁ w₂ : ℕ} (h : w₁ ≤ w₂) (x : BitWord (w₁ + 1)) :
    intWordToInt (signExtendTo h x) = intWordToInt x := by
  have heq : w₁ + (w₂ - w₁) + 1 = w₂ + 1 := by omega
  have hcast : ∀ (n m : ℕ) (hnm : n = m) (y : BitWord n),
      intWordToInt (fun i : Fin m => y ⟨i.val, by omega⟩) = intWordToInt y := by
    intro n m hnm y; subst hnm; rfl
  rw [show signExtendTo h x = fun i : Fin (w₂ + 1) => signExtendBy w₁ (w₂ - w₁) x ⟨i.val, by omega⟩ from rfl,
    hcast _ _ heq, intWordToInt_signExtendBy]

/-- Zero-gate structural wire truncation of a `(w₁ + 1)`-bit signed word to `(w₂ + 1)` bits. -/
def truncSigned {w₁ w₂ : ℕ} (h : w₂ ≤ w₁) (x : BitWord (w₁ + 1)) : BitWord (w₂ + 1) :=
  fun i => x ⟨i.val, by omega⟩

private lemma wordToNat_congr_len {n m : ℕ} (h : n = m) (x : BitWord n) (y : BitWord m)
    (hxy : ∀ i : Fin m, y i = x ⟨i.val, by omega⟩) :
    wordToNat y = wordToNat x := by
  subst h; congr 1; funext i; exact hxy i

private lemma wordToNat_split_at : ∀ (n k : ℕ) (hk : k ≤ n) (x : BitWord n),
    wordToNat x = wordToNat (fun i : Fin k => x ⟨i.val, by omega⟩) +
      2 ^ k * wordToNat (fun i : Fin (n - k) => x ⟨i.val + k, by omega⟩)
  | 0, k, hk, x => by
      have hk0 : k = 0 := by omega
      subst hk0; simp [wordToNat]
  | n + 1, 0, _, x => by
      simp only [pow_zero, one_mul, Nat.sub_zero]
      have h0 : wordToNat (fun i : Fin 0 => x ⟨i.val, by omega⟩) = 0 := rfl
      rw [h0, zero_add]
      exact (wordToNat_congr_len rfl x _ fun i => by simp).symm
  | n + 1, k + 1, hk, x => by
      have ih := wordToNat_split_at n k (by omega) (fun i : Fin n => x i.succ)
      change (x 0).toNat + 2 * wordToNat (fun i : Fin n => x i.succ) =
        ((x 0).toNat + 2 * wordToNat (fun i : Fin k => x ⟨i.val + 1, by omega⟩)) +
        2 ^ (k + 1) * wordToNat (fun i : Fin (n + 1 - (k + 1)) => x ⟨i.val + (k + 1), by omega⟩)
      rw [ih]
      have hlo : wordToNat (fun i : Fin k => x (⟨i.val, by omega⟩ : Fin n).succ) =
          wordToNat (fun i : Fin k => x ⟨i.val + 1, by omega⟩) :=
        wordToNat_congr_len rfl _ _ fun i => rfl
      have hhi : wordToNat (fun i : Fin (n - k) => x (⟨i.val + k, by omega⟩ : Fin n).succ) =
          wordToNat (fun i : Fin (n + 1 - (k + 1)) => x ⟨i.val + (k + 1), by omega⟩) :=
        wordToNat_congr_len (by omega)
          (fun i : Fin (n + 1 - (k + 1)) => x ⟨i.val + (k + 1), by omega⟩)
          (fun i : Fin (n - k) => x (⟨i.val + k, by omega⟩ : Fin n).succ)
          fun i => rfl
      rw [hlo, hhi, pow_succ']
      ring

private lemma intWordToInt_eq_of_mod_local {w : ℕ} (x : BitWord (w + 1)) (z : ℤ)
    (hlo : -(2 ^ w : ℤ) ≤ z) (hhi : z < (2 ^ w : ℤ))
    (hmod : (wordToNat x : ℤ) ≡ z [ZMOD (2 ^ (w + 1) : ℤ)]) :
    intWordToInt x = z := by
  have hx := intWordToInt_bounds x
  have hsub := intWordToInt_eq_sub x
  have hmod2 : intWordToInt x ≡ z [ZMOD (2 ^ (w + 1) : ℤ)] := by
    rw [Int.modEq_iff_dvd] at hmod ⊢
    rcases hmod with ⟨q, hq⟩
    refine ⟨q + if x (Fin.last w) then 1 else 0, ?_⟩
    rw [hsub]; split_ifs <;> linarith
  rw [Int.modEq_iff_dvd] at hmod2
  rcases hmod2 with ⟨q, hq⟩
  have hpow : (0 : ℤ) < (2 ^ (w + 1) : ℤ) := by positivity
  have h2w : (2 ^ (w + 1) : ℤ) = 2 * (2 ^ w : ℤ) := by rw [pow_succ']
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq; omega

/-- Exactness of `truncSigned` whenever `intWordToInt x ∈ [-2^w₂, 2^w₂)`. -/
lemma intWordToInt_truncSigned {w₁ w₂ : ℕ} (h : w₂ ≤ w₁) (x : BitWord (w₁ + 1))
    (hlo : -(2 ^ w₂ : ℤ) ≤ intWordToInt x) (hhi : intWordToInt x < (2 ^ w₂ : ℤ)) :
    intWordToInt (truncSigned h x) = intWordToInt x := by
  refine intWordToInt_eq_of_mod_local (truncSigned h x) (intWordToInt x) hlo hhi ?_
  have hsplit := wordToNat_split_at (w₁ + 1) (w₂ + 1) (by omega) x
  have hsub := intWordToInt_eq_sub x
  rw [Int.modEq_iff_dvd]
  have hdvd_hi : (2 ^ (w₂ + 1) : ℤ) ∣ (2 ^ (w₁ + 1) : ℤ) := by
    refine ⟨(2 ^ (w₁ - w₂) : ℤ), ?_⟩
    rw [← pow_add]; congr 1; omega
  rcases hdvd_hi with ⟨c, hc⟩
  set hi : ℕ := wordToNat (fun i : Fin (w₁ + 1 - (w₂ + 1)) => x ⟨i.val + (w₂ + 1), by omega⟩)
  set sx : ℤ := if x (Fin.last w₁) then 1 else 0
  have hx_eq : intWordToInt x = (wordToNat x : ℤ) - (2 ^ (w₁ + 1) : ℤ) * sx := by
    dsimp only [sx]; rw [hsub]; split_ifs <;> ring
  have hnat_eq : (wordToNat x : ℤ) = (wordToNat (truncSigned h x) : ℤ) + (2 ^ (w₂ + 1) : ℤ) * (hi : ℤ) := by
    exact_mod_cast hsplit
  refine ⟨(hi : ℤ) - c * sx, ?_⟩
  rw [hx_eq, hnat_eq, hc]
  ring

/-- Zero-gate structural wire truncation of an unsigned `w₁`-bit word to `w₂` bits. -/
def truncUnsigned {w₁ w₂ : ℕ} (h : w₂ ≤ w₁) (x : BitWord w₁) : BitWord w₂ :=
  fun i => x ⟨i.val, by omega⟩

lemma wordToNat_truncUnsigned {w₁ w₂ : ℕ} (h : w₂ ≤ w₁) (x : BitWord w₁)
    (hhi : wordToNat x < 2 ^ w₂) :
    wordToNat (truncUnsigned h x) = wordToNat x := by
  have hsplit := wordToNat_split_at w₁ w₂ h x
  set hi := wordToNat (fun i : Fin (w₁ - w₂) => x ⟨i.val + w₂, by omega⟩)
  have hhi0 : hi = 0 := by
    by_contra hne
    have h1 : 1 ≤ hi := Nat.pos_of_ne_zero hne
    have h2 : 2 ^ w₂ ≤ 2 ^ w₂ * hi := Nat.le_mul_of_pos_right _ h1
    omega
  rw [hhi0, mul_zero, add_zero] at hsplit
  exact hsplit.symm

/-- Exact zero-gate signed arithmetic right-shift by `s` bits (floor division by `2^s`!). -/
def ramArithShr (w s : ℕ) (x : BitWord (w + s + 1)) : BitWord (w + 1) :=
  fun i => x ⟨i.val + s, by omega⟩

/-- Exact signed division property of `ramArithShr`: for BOTH positive and negative signed words,
    `|(intWordToInt (ramArithShr w s x) : ℝ) - (intWordToInt x : ℝ) / 2^s| < 1`! -/
lemma intWordToInt_ramArithShr_err (w s : ℕ) (x : BitWord (w + s + 1)) :
    |(intWordToInt (ramArithShr w s x) : ℝ) - (intWordToInt x : ℝ) / (2 : ℝ) ^ s| < 1 := by
  have hsplit := wordToNat_split_at (w + s + 1) s (by omega) x
  set lo := wordToNat (fun i : Fin s => x ⟨i.val, by omega⟩)
  have hlo_lt : lo < 2 ^ s := wordToNat_lt _
  have hhi_eq : wordToNat (fun i : Fin (w + s + 1 - s) => x ⟨i.val + s, by omega⟩) =
      wordToNat (ramArithShr w s x) :=
    wordToNat_congr_len (by omega) (ramArithShr w s x) _ fun i => rfl
  rw [hhi_eq] at hsplit
  have hmsb : x (Fin.last (w + s)) = (ramArithShr w s x) (Fin.last w) := by
    simp [ramArithShr, Fin.last]
  have hsubx := intWordToInt_eq_sub x
  have hsubq := intWordToInt_eq_sub (ramArithShr w s x)
  have hpow_eq : (2 ^ (w + s + 1) : ℤ) = (2 ^ s : ℤ) * (2 ^ (w + 1) : ℤ) := by
    rw [← pow_add]; congr 1; omega
  have hint_eq : intWordToInt x = (lo : ℤ) + (2 ^ s : ℤ) * intWordToInt (ramArithShr w s x) := by
    rw [hsubx, hsubq, hmsb, hpow_eq]
    have hsplitZ : (wordToNat x : ℤ) = (lo : ℤ) + (2 ^ s : ℤ) * (wordToNat (ramArithShr w s x) : ℤ) := by
      exact_mod_cast hsplit
    rw [hsplitZ]
    split_ifs <;> ring
  have hreal_eq : (intWordToInt x : ℝ) = (lo : ℝ) + (2 : ℝ) ^ s * (intWordToInt (ramArithShr w s x) : ℝ) := by
    exact_mod_cast hint_eq
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hdiff : (intWordToInt (ramArithShr w s x) : ℝ) - (intWordToInt x : ℝ) / (2 : ℝ) ^ s =
      -((lo : ℝ) / (2 : ℝ) ^ s) := by
    rw [hreal_eq]; field_simp [h2s.ne']; ring
  rw [hdiff, abs_neg, abs_of_nonneg (by positivity), div_lt_one h2s]
  exact_mod_cast hlo_lt

/-- Fixed-width signed addition `BitWord (w + 1) → BitWord (w + 1) → RAMComp (BitWord (w + 1))`. -/
def ramIntAddTrunc (w : ℕ) (x y : BitWord (w + 1)) : RAMComp (BitWord (w + 1)) :=
  (RAMComp.ramIntAdd (w + 1) x y).bind fun res =>
    RAMComp.pure (truncSigned (Nat.le_succ w) res)

/-- Fixed-width signed subtraction `BitWord (w + 1) → BitWord (w + 1) → RAMComp (BitWord (w + 1))`. -/
def ramIntSubTrunc (w : ℕ) (x y : BitWord (w + 1)) : RAMComp (BitWord (w + 1)) :=
  (RAMComp.ramIntSub (w + 1) x y).bind fun res =>
    RAMComp.pure (truncSigned (Nat.le_succ w) res)

/-- Fixed-width signed multiplication `BitWord (w + 1) → BitWord (w + 1) → RAMComp (BitWord (w + 1))`. -/
def ramIntMulTrunc (w : ℕ) (x y : BitWord (w + 1)) : RAMComp (BitWord (w + 1)) :=
  (RAMComp.ramIntMul (w + 1) x y).bind fun res =>
    RAMComp.pure (truncSigned (show w ≤ 2 * w + 1 by omega) (fun i => res ⟨i.val, by omega⟩))

lemma ramIntAddTrunc_val {w : ℕ} (x y : BitWord (w + 1))
    (hlo : -(2 ^ w : ℤ) ≤ intWordToInt x + intWordToInt y)
    (hhi : intWordToInt x + intWordToInt y < (2 ^ w : ℤ)) :
    intWordToInt (ramIntAddTrunc w x y).val = intWordToInt x + intWordToInt y := by
  simp only [ramIntAddTrunc, RAMComp.bind_val, RAMComp.pure_val]
  have hsp : intWordToInt (RAMComp.ramIntAdd (w + 1) x y).val = intWordToInt x + intWordToInt y :=
    intAdd_spec (w + 1) x y
  rw [intWordToInt_truncSigned (Nat.le_succ w) _ (by rw [hsp]; exact hlo) (by rw [hsp]; exact hhi), hsp]

lemma ramIntSubTrunc_val {w : ℕ} (x y : BitWord (w + 1))
    (hlo : -(2 ^ w : ℤ) ≤ intWordToInt x - intWordToInt y)
    (hhi : intWordToInt x - intWordToInt y < (2 ^ w : ℤ)) :
    intWordToInt (ramIntSubTrunc w x y).val = intWordToInt x - intWordToInt y := by
  simp only [ramIntSubTrunc, RAMComp.bind_val, RAMComp.pure_val]
  have hsp : intWordToInt (RAMComp.ramIntSub (w + 1) x y).val = intWordToInt x - intWordToInt y :=
    intSub_spec (w + 1) x y
  rw [intWordToInt_truncSigned (Nat.le_succ w) _ (by rw [hsp]; exact hlo) (by rw [hsp]; exact hhi), hsp]

lemma ramIntMulTrunc_val {w : ℕ} (x y : BitWord (w + 1))
    (hlo : -(2 ^ w : ℤ) ≤ intWordToInt x * intWordToInt y)
    (hhi : intWordToInt x * intWordToInt y < (2 ^ w : ℤ)) :
    intWordToInt (ramIntMulTrunc w x y).val = intWordToInt x * intWordToInt y := by
  simp only [ramIntMulTrunc, RAMComp.bind_val, RAMComp.pure_val]
  set res := (RAMComp.ramIntMul (w + 1) x y).val
  have hcast : ∀ (n m : ℕ) (hnm : n = m) (z : BitWord n),
      intWordToInt (fun i : Fin m => z ⟨i.val, by omega⟩) = intWordToInt z := by
    intro n m hnm z; subst hnm; rfl
  have hsp : intWordToInt (fun i : Fin (2 * w + 1 + 1) => res ⟨i.val, by omega⟩) =
      intWordToInt x * intWordToInt y := by
    rw [hcast (2 * (w + 1)) (2 * w + 1 + 1) (by omega) res]
    exact intMul_spec (w + 1) x y
  rw [intWordToInt_truncSigned (show w ≤ 2 * w + 1 by omega) _
    (by rw [hsp]; exact hlo) (by rw [hsp]; exact hhi), hsp]

lemma ramIntAddTrunc_totalOps_le (w : ℕ) (x y : BitWord (w + 1)) :
    (ramIntAddTrunc w x y).cost.totalOps ≤ 8 * (w + 2) := by
  simp only [ramIntAddTrunc, RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps,
    RAMCost.zero_totalOps, add_zero]
  exact intAdd_steps_le (w + 1) x y

lemma ramIntSubTrunc_totalOps_le (w : ℕ) (x y : BitWord (w + 1)) :
    (ramIntSubTrunc w x y).cost.totalOps ≤ 16 * (w + 2) := by
  simp only [ramIntSubTrunc, RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps,
    RAMCost.zero_totalOps, add_zero]
  exact intSub_steps_le (w + 1) x y

lemma ramIntMulTrunc_totalOps_le (w : ℕ) (x y : BitWord (w + 1)) :
    (ramIntMulTrunc w x y).cost.totalOps ≤ 32 * (w + 1) ^ 2 + 32 * (w + 1) := by
  simp only [ramIntMulTrunc, RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps,
    RAMCost.zero_totalOps, add_zero]
  exact intMul_steps_le (w + 1) x y

/-- Helper: nonnegative `n < 2^w` represented as `natToWord (w + 1) n` has `intWordToInt = n`. -/
lemma intWordToInt_natToWord_of_lt {w n : ℕ} (hn : n < 2 ^ w) :
    intWordToInt (natToWord (w + 1) n) = (n : ℤ) := by
  have hlt2 : n < 2 ^ (w + 1) := lt_trans hn (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self w))
  have hnat : wordToNat (natToWord (w + 1) n) = n := wordToNat_natToWord_of_lt hlt2
  have hlo : -(2 ^ w : ℤ) ≤ (n : ℤ) := by
    have : (0 : ℤ) ≤ (2 ^ w : ℤ) := by positivity
    linarith [Nat.cast_nonneg (α := ℤ) n]
  refine intWordToInt_eq_of_mod_local _ (n : ℤ) hlo (by exact_mod_cast hn) ?_
  rw [hnat]

/-- Helper: a `(w + 1)`-bit signed word with `0 ≤ intWordToInt x` has `wordToNat x = intWordToInt x`. -/
lemma wordToNat_eq_of_nonneg_intWordToInt {w : ℕ} (x : BitWord (w + 1))
    (hnn : 0 ≤ intWordToInt x) :
    (wordToNat x : ℤ) = intWordToInt x := by
  have hsub := intWordToInt_eq_sub x
  cases hmsb : x (Fin.last w)
  · simp only [hmsb, Bool.false_eq_true, ↓reduceIte, sub_zero] at hsub; exact hsub.symm
  · simp only [hmsb, ↓reduceIte] at hsub
    have hlt : (wordToNat x : ℤ) < (2 ^ (w + 1) : ℤ) := by exact_mod_cast wordToNat_lt x
    linarith

/-- Exact bit-width parameter `rotParamBits` and uniform exact-rational geometry width `rotGeomWidth`
    (ZERO artificial caps; scales strictly logarithmically as `8 * ⌈log₂(4rs + 2)⌉ + 32`). -/
def rotParamBits (r s : ℕ) : ℕ := Nat.clog 2 (4 * r * s + 2) + 2

def rotGeomWidth (r s : ℕ) : ℕ := 8 * rotParamBits r s + 16

/-- Modular 100% computable Word-RAM evaluator for ONE rational circle-arc point `(N1, N2, D)`
    at radius `R`, step count `s`, and index `k` (`0 ≤ k ≤ s`). -/
def ramArcEval (W : ℕ) (wR1 wR2 wb wK : BitWord (W + 1)) :
    RAMComp (BitWord (W + 1) × BitWord (W + 1) × BitWord (W + 1)) :=
  let wTwo : BitWord (W + 1) := natToWord (W + 1) 2
  (ramIntMulTrunc W wR2 wK).bind fun wa =>
  (ramIntMulTrunc W wb wb).bind fun wb2 =>
  (ramIntMulTrunc W wa wa).bind fun wasq =>
  (ramIntMulTrunc W wa wb).bind fun wab =>
  (ramIntMulTrunc W wTwo wab).bind fun w2ab =>
  (ramIntAddTrunc W wb2 wasq).bind fun wD =>
  (ramIntSubTrunc W wb2 wasq).bind fun wDiff =>
  (ramIntMulTrunc W wDiff wR1).bind fun wDiffR1 =>
  (ramIntMulTrunc W w2ab wR1).bind fun w2abR1 =>
  (ramIntSubTrunc W wDiffR1 w2ab).bind fun wN1 =>
  (ramIntAddTrunc W w2abR1 wDiff).bind fun wN2 =>
    RAMComp.pure (wN1, wN2, wD)

lemma ramArcEval_totalOps_le (W : ℕ) (wR1 wR2 wb wK : BitWord (W + 1)) :
    (ramArcEval W wR1 wR2 wb wK).cost.totalOps ≤ 260 * (W + 2) ^ 2 := by
  have hM : ∀ x y : BitWord (W + 1), (ramIntMulTrunc W x y).cost.totalOps ≤ 32 * (W + 2) ^ 2 := fun x y => by
    have h1 := ramIntMulTrunc_totalOps_le W x y
    nlinarith
  have hA : ∀ x y : BitWord (W + 1), (ramIntAddTrunc W x y).cost.totalOps ≤ 8 * (W + 2) ^ 2 := fun x y => by
    have h1 := ramIntAddTrunc_totalOps_le W x y
    nlinarith
  have hS : ∀ x y : BitWord (W + 1), (ramIntSubTrunc W x y).cost.totalOps ≤ 16 * (W + 2) ^ 2 := fun x y => by
    have h1 := ramIntSubTrunc_totalOps_le W x y
    nlinarith
  unfold ramArcEval
  simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps, RAMCost.zero_totalOps, add_zero]
  -- 7 muls (≤ 32 each = 224) + 2 adds (≤ 8 each = 16) + 2 subs (≤ 16 each = 32)? 224 + 16 + 32 = 272 -> tighten!
  -- Wait: 32*(W+1)^2 + 32*(W+1) ≤ 32*(W+2)^2, and 8*(W+2) ≤ 4*(W+2)^2, 16*(W+2) ≤ 8*(W+2)^2!
  have hA' : ∀ x y : BitWord (W + 1), (ramIntAddTrunc W x y).cost.totalOps ≤ 4 * (W + 2) ^ 2 := fun x y => by
    have h1 := ramIntAddTrunc_totalOps_le W x y; nlinarith
  have hS' : ∀ x y : BitWord (W + 1), (ramIntSubTrunc W x y).cost.totalOps ≤ 8 * (W + 2) ^ 2 := fun x y => by
    have h1 := ramIntSubTrunc_totalOps_le W x y; nlinarith
  -- 7*32 + 2*4 + 2*8 = 224 + 8 + 16 = 248 ≤ 260!
  have := hM wR2 wK; have := hM wb wb
  have := hM (ramIntMulTrunc W wR2 wK).val (ramIntMulTrunc W wR2 wK).val
  have := hM (ramIntMulTrunc W wR2 wK).val wb
  have := hM (natToWord (W + 1) 2) (ramIntMulTrunc W (ramIntMulTrunc W wR2 wK).val wb).val
  have := hA' (ramIntMulTrunc W wb wb).val (ramIntMulTrunc W (ramIntMulTrunc W wR2 wK).val (ramIntMulTrunc W wR2 wK).val).val
  have := hS' (ramIntMulTrunc W wb wb).val (ramIntMulTrunc W (ramIntMulTrunc W wR2 wK).val (ramIntMulTrunc W wR2 wK).val).val
  have := hM (ramIntSubTrunc W (ramIntMulTrunc W wb wb).val (ramIntMulTrunc W (ramIntMulTrunc W wR2 wK).val (ramIntMulTrunc W wR2 wK).val).val).val wR1
  have := hM (ramIntMulTrunc W (natToWord (W + 1) 2) (ramIntMulTrunc W (ramIntMulTrunc W wR2 wK).val wb).val).val wR1
  have := hS' (ramIntMulTrunc W (ramIntSubTrunc W (ramIntMulTrunc W wb wb).val (ramIntMulTrunc W (ramIntMulTrunc W wR2 wK).val (ramIntMulTrunc W wR2 wK).val).val).val wR1).val
    (ramIntMulTrunc W (natToWord (W + 1) 2) (ramIntMulTrunc W (ramIntMulTrunc W wR2 wK).val wb).val).val
  have := hA' (ramIntMulTrunc W (ramIntMulTrunc W (natToWord (W + 1) 2) (ramIntMulTrunc W (ramIntMulTrunc W wR2 wK).val wb).val).val wR1).val
    (ramIntSubTrunc W (ramIntMulTrunc W wb wb).val (ramIntMulTrunc W (ramIntMulTrunc W wR2 wK).val (ramIntMulTrunc W wR2 wK).val).val).val
  omega

lemma ramArcEval_spec {W R s k : ℕ} {B : ℤ}
    (hR4 : 4 ≤ R) (hks : k ≤ s) (hB6 : 6 ≤ B)
    (hB3 : 4 * B ^ 3 ≤ (2 ^ W : ℤ))
    (hb_lt : (R : ℤ) * (s : ℤ) < B) (hR_lt : (R : ℤ) < B)
    (wR1 wR2 wb wK : BitWord (W + 1))
    (hwR1 : intWordToInt wR1 = (R : ℤ) - 1)
    (hwR2 : intWordToInt wR2 = ((R - 2 : ℕ) : ℤ))
    (hwb : intWordToInt wb = (R : ℤ) * (s : ℤ))
    (hwK : intWordToInt wK = (k : ℤ)) :
    let out := (ramArcEval W wR1 wR2 wb wK).val
    intWordToInt out.1 = arcNum1Int R s k ∧
    intWordToInt out.2.1 = arcNum2Int R s k ∧
    intWordToInt out.2.2 = (arcDenNat R s k : ℤ) ∧
    |arcNum1Int R s k| < 4 * B ^ 3 ∧
    |arcNum2Int R s k| < 4 * B ^ 3 ∧
    (arcDenNat R s k : ℤ) < 2 * B ^ 2 := by
  intro out
  have hfit : ∀ z : ℤ, |z| < 4 * B ^ 3 → -(2 ^ W : ℤ) ≤ z ∧ z < (2 ^ W : ℤ) := fun z hz => by
    have := abs_lt.mp hz; constructor <;> linarith
  have hB_pos : 0 < B := by omega
  have hB1 : B ≤ B ^ 3 := by
    have := pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ B) (by omega : 1 ≤ 3)
    simpa only [pow_one] using this
  have hB2 : B ^ 2 ≤ B ^ 3 := pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ B) (by omega : 2 ≤ 3)
  have h2_lt : 2 < 2 ^ W := by
    have : (2 : ℤ) < (2 ^ W : ℤ) := by linarith
    exact_mod_cast this
  have hZ2 : intWordToInt (natToWord (W + 1) 2) = 2 := intWordToInt_natToWord_of_lt h2_lt
  set bZ : ℤ := (R : ℤ) * (s : ℤ)
  set aZ : ℤ := ((R - 2 : ℕ) : ℤ) * (k : ℤ)
  have hb_nn : 0 ≤ bZ := by positivity
  have ha_nn : 0 ≤ aZ := by positivity
  have ha_le_b : aZ ≤ bZ := by
    have : (R - 2) * k ≤ R * s := Nat.mul_le_mul (Nat.sub_le R 2) hks
    dsimp only [aZ, bZ]; exact_mod_cast this
  have ha_lt : aZ < B := lt_of_le_of_lt ha_le_b hb_lt
  have hb2_lt : bZ ^ 2 < B ^ 2 := by nlinarith
  have hasq_lt : aZ ^ 2 < B ^ 2 := by nlinarith
  have hab_lt : aZ * bZ < B ^ 2 := by nlinarith
  have hD_eq : (arcDenNat R s k : ℤ) = bZ ^ 2 + aZ ^ 2 := by unfold arcDenNat; push_cast; rfl
  have hD_lt : (arcDenNat R s k : ℤ) < 2 * B ^ 2 := by linarith
  have hD_nn : 0 ≤ (arcDenNat R s k : ℤ) := Nat.cast_nonneg _
  have hdiff_nn : 0 ≤ bZ ^ 2 - aZ ^ 2 := by nlinarith
  have hdiff_lt : bZ ^ 2 - aZ ^ 2 < B ^ 2 := by nlinarith
  have hR1_nn : (0 : ℤ) ≤ (R : ℤ) - 1 := by omega
  have hR1_lt : (R : ℤ) - 1 < B := by omega
  have hDR1_lt : (bZ ^ 2 - aZ ^ 2) * ((R : ℤ) - 1) < B ^ 3 := by
    have := mul_lt_mul'' hdiff_lt hR1_lt hdiff_nn hR1_nn; linarith [show B ^ 2 * B = B ^ 3 by ring]
  have h2abR1_lt : 2 * aZ * bZ * ((R : ℤ) - 1) < 2 * B ^ 3 := by
    have := mul_lt_mul'' hab_lt hR1_lt (mul_nonneg ha_nn hb_nn) hR1_nn; linarith [show B ^ 2 * B = B ^ 3 by ring]
  have hnn1 : 0 ≤ (bZ ^ 2 - aZ ^ 2) * ((R : ℤ) - 1) := mul_nonneg hdiff_nn hR1_nn
  have hnn2 : 0 ≤ 2 * aZ * bZ * ((R : ℤ) - 1) := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha_nn) hb_nn) hR1_nn
  have hN1_eq : arcNum1Int R s k = (bZ ^ 2 - aZ ^ 2) * ((R : ℤ) - 1) - 2 * aZ * bZ := rfl
  have hN2_eq : arcNum2Int R s k = 2 * aZ * bZ * ((R : ℤ) - 1) + (bZ ^ 2 - aZ ^ 2) := rfl
  have hN1_abs : |arcNum1Int R s k| < 4 * B ^ 3 := by
    rw [hN1_eq, abs_lt]; constructor <;> linarith [mul_nonneg ha_nn hb_nn]
  have hN2_abs : |arcNum2Int R s k| < 4 * B ^ 3 := by
    rw [hN2_eq, abs_lt]; constructor <;> linarith
  set wa := (ramIntMulTrunc W wR2 wK).val
  have hwa : intWordToInt wa = aZ := by
    rw [ramIntMulTrunc_val _ _ (by rw [hwR2, hwK]; exact (hfit _ (by rw [abs_of_nonneg ha_nn]; linarith)).1)
      (by rw [hwR2, hwK]; exact (hfit _ (by rw [abs_of_nonneg ha_nn]; linarith)).2), hwR2, hwK]
  set wb2 := (ramIntMulTrunc W wb wb).val
  have hwb2 : intWordToInt wb2 = bZ ^ 2 := by
    rw [ramIntMulTrunc_val _ _ (by rw [hwb, ← sq]; exact (hfit _ (by rw [abs_of_nonneg (sq_nonneg _)]; linarith)).1)
      (by rw [hwb, ← sq]; exact (hfit _ (by rw [abs_of_nonneg (sq_nonneg _)]; linarith)).2), hwb, sq]
  set wasq := (ramIntMulTrunc W wa wa).val
  have hwasq : intWordToInt wasq = aZ ^ 2 := by
    rw [ramIntMulTrunc_val _ _ (by rw [hwa, ← sq]; exact (hfit _ (by rw [abs_of_nonneg (sq_nonneg _)]; linarith)).1)
      (by rw [hwa, ← sq]; exact (hfit _ (by rw [abs_of_nonneg (sq_nonneg _)]; linarith)).2), hwa, sq]
  set wab := (ramIntMulTrunc W wa wb).val
  have hwab : intWordToInt wab = aZ * bZ := by
    rw [ramIntMulTrunc_val _ _ (by rw [hwa, hwb]; exact (hfit _ (by rw [abs_of_nonneg (mul_nonneg ha_nn hb_nn)]; linarith)).1)
      (by rw [hwa, hwb]; exact (hfit _ (by rw [abs_of_nonneg (mul_nonneg ha_nn hb_nn)]; linarith)).2), hwa, hwb]
  set w2ab := (ramIntMulTrunc W (natToWord (W + 1) 2) wab).val
  have hw2ab : intWordToInt w2ab = 2 * aZ * bZ := by
    have h2ab_nn : 0 ≤ 2 * (aZ * bZ) := mul_nonneg (by norm_num) (mul_nonneg ha_nn hb_nn)
    rw [ramIntMulTrunc_val _ _ (by rw [hZ2, hwab]; exact (hfit _ (by rw [abs_of_nonneg h2ab_nn]; linarith)).1)
      (by rw [hZ2, hwab]; exact (hfit _ (by rw [abs_of_nonneg h2ab_nn]; linarith)).2), hZ2, hwab]; ring
  set wD := (ramIntAddTrunc W wb2 wasq).val
  have hwD : intWordToInt wD = (arcDenNat R s k : ℤ) := by
    rw [ramIntAddTrunc_val _ _ (by rw [hwb2, hwasq, ← hD_eq]; exact (hfit _ (by rw [abs_of_nonneg hD_nn]; linarith)).1)
      (by rw [hwb2, hwasq, ← hD_eq]; exact (hfit _ (by rw [abs_of_nonneg hD_nn]; linarith)).2), hwb2, hwasq, ← hD_eq]
  set wDiff := (ramIntSubTrunc W wb2 wasq).val
  have hwDiff : intWordToInt wDiff = bZ ^ 2 - aZ ^ 2 := by
    rw [ramIntSubTrunc_val _ _ (by rw [hwb2, hwasq]; exact (hfit _ (by rw [abs_of_nonneg hdiff_nn]; linarith)).1)
      (by rw [hwb2, hwasq]; exact (hfit _ (by rw [abs_of_nonneg hdiff_nn]; linarith)).2), hwb2, hwasq]
  set wDiffR1 := (ramIntMulTrunc W wDiff wR1).val
  have hwDiffR1 : intWordToInt wDiffR1 = (bZ ^ 2 - aZ ^ 2) * ((R : ℤ) - 1) := by
    rw [ramIntMulTrunc_val _ _ (by rw [hwDiff, hwR1]; exact (hfit _ (by rw [abs_of_nonneg hnn1]; linarith)).1)
      (by rw [hwDiff, hwR1]; exact (hfit _ (by rw [abs_of_nonneg hnn1]; linarith)).2), hwDiff, hwR1]
  set w2abR1 := (ramIntMulTrunc W w2ab wR1).val
  have hw2abR1 : intWordToInt w2abR1 = 2 * aZ * bZ * ((R : ℤ) - 1) := by
    rw [ramIntMulTrunc_val _ _ (by rw [hw2ab, hwR1]; exact (hfit _ (by rw [abs_of_nonneg hnn2]; linarith)).1)
      (by rw [hw2ab, hwR1]; exact (hfit _ (by rw [abs_of_nonneg hnn2]; linarith)).2), hw2ab, hwR1]
  set wN1 := (ramIntSubTrunc W wDiffR1 w2ab).val
  have hwN1 : intWordToInt wN1 = arcNum1Int R s k := by
    rw [ramIntSubTrunc_val _ _ (by rw [hwDiffR1, hw2ab, ← hN1_eq]; exact (hfit _ hN1_abs).1)
      (by rw [hwDiffR1, hw2ab, ← hN1_eq]; exact (hfit _ hN1_abs).2), hwDiffR1, hw2ab, ← hN1_eq]
  set wN2 := (ramIntAddTrunc W w2abR1 wDiff).val
  have hwN2 : intWordToInt wN2 = arcNum2Int R s k := by
    rw [ramIntAddTrunc_val _ _ (by rw [hw2abR1, hwDiff, ← hN2_eq]; exact (hfit _ hN2_abs).1)
      (by rw [hw2abR1, hwDiff, ← hN2_eq]; exact (hfit _ hN2_abs).2), hw2abR1, hwDiff, ← hN2_eq]
  exact ⟨hwN1, hwN2, hwD, hN1_abs, hN2_abs, hD_lt⟩

/-- Modular 100% computable Word-RAM exact-rational evaluator for step `(q, step)` of `rotp`:
    returns `(p0Rat, p1Rat, alphaRat, betaRat)` as exact `RatWord (rotGeomWidth r s + 1)`. -/
def ramRotStepRat (r s q step : ℕ) :
    RAMComp (RatWord (rotGeomWidth r s + 1) × RatWord (rotGeomWidth r s + 1) ×
      RatWord (rotGeomWidth r s + 1) × RatWord (rotGeomWidth r s + 1)) :=
  let W := rotGeomWidth r s
  let wZero : BitWord (W + 1) := zeroWord (W + 1)
  let wOne  : BitWord (W + 1) := natToWord (W + 1) 1
  let wTwo  : BitWord (W + 1) := natToWord (W + 1) 2
  let wFour : BitWord (W + 1) := natToWord (W + 1) 4
  (ramIntMulTrunc W wFour (natToWord (W + 1) r)).bind fun fourR =>
  (ramIntMulTrunc W wTwo (natToWord (W + 1) q)).bind fun twoQ =>
  (ramIntSubTrunc W fourR twoQ).bind fun wR =>
  (ramIntSubTrunc W wR wOne).bind fun wR1 =>
  (ramIntSubTrunc W wR wTwo).bind fun wR2 =>
  (ramIntMulTrunc W wR (natToWord (W + 1) s)).bind fun wb =>
  (ramArcEval W wR1 wR2 wb (natToWord (W + 1) (step - 1))).bind fun arc1 =>
  (ramArcEval W wR1 wR2 wb (natToWord (W + 1) step)).bind fun arc2 =>
  let wN1_1 := arc1.1
  let wN2_1 := arc1.2.1
  let wD1 := arc1.2.2
  let wN1_2 := arc2.1
  let wN2_2 := arc2.2.1
  let wD2 := arc2.2.2
  (ramIntMulTrunc W wN1_2 wD1).bind fun t1 =>
  (ramIntMulTrunc W wN1_1 wD2).bind fun t2 =>
  (ramIntSubTrunc W t1 t2).bind fun wdp1 =>
  (ramIntMulTrunc W wN2_2 wD1).bind fun t3 =>
  (ramIntMulTrunc W wN2_1 wD2).bind fun t4 =>
  (ramIntSubTrunc W t3 t4).bind fun wdp2 =>
  (ramIntMulTrunc W wD2 wD1).bind fun wdd =>
  (ramIntAddTrunc W wD1 wN1_1).bind fun wP1q =>
  (ramIntSubTrunc W wN2_1 wD1).bind fun wP1q1 =>
  (ramIntMulTrunc W wdp1 wP1q).bind fun wTerm1 =>
  (ramIntMulTrunc W wdp2 wP1q1).bind fun wTerm2 =>
  (ramIntAddTrunc W wTerm1 wTerm2).bind fun wNegW =>
  (ramIntSubTrunc W wZero wNegW).bind fun wWden =>
  (ramIntMulTrunc W wdp1 wD1).bind fun wNegA =>
  (ramIntSubTrunc W wZero wNegA).bind fun wAnum =>
  (ramIntMulTrunc W wdp2 wD1).bind fun wNegB =>
  (ramIntSubTrunc W wZero wNegB).bind fun wBnum =>
    RAMComp.pure (⟨wdp1, wdd⟩, ⟨wdp2, wdd⟩, ⟨wAnum, wWden⟩, ⟨wBnum, wWden⟩)

lemma ramRotStepRat_totalOps_le (r s q step : ℕ) :
    (ramRotStepRat r s q step).cost.totalOps ≤ 1024 * (rotGeomWidth r s + 2) ^ 2 := by
  set W := rotGeomWidth r s
  have hM : ∀ x y : BitWord (W + 1), (ramIntMulTrunc W x y).cost.totalOps ≤ 32 * (W + 2) ^ 2 := fun x y => by
    have := ramIntMulTrunc_totalOps_le W x y; nlinarith
  have hA : ∀ x y : BitWord (W + 1), (ramIntAddTrunc W x y).cost.totalOps ≤ 4 * (W + 2) ^ 2 := fun x y => by
    have := ramIntAddTrunc_totalOps_le W x y; nlinarith
  have hS : ∀ x y : BitWord (W + 1), (ramIntSubTrunc W x y).cost.totalOps ≤ 8 * (W + 2) ^ 2 := fun x y => by
    have := ramIntSubTrunc_totalOps_le W x y; nlinarith
  have hArc : ∀ a b c d, (ramArcEval W a b c d).cost.totalOps ≤ 260 * (W + 2) ^ 2 := ramArcEval_totalOps_le W
  unfold ramRotStepRat
  dsimp only
  simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps, RAMCost.zero_totalOps, add_zero]
  -- 12 muls (384) + 2 arcEvals (520) + 2 adds (8) + 9 subs (72) = 984 ≤ 1024!
  have hb : ∀ (a b c d : ℕ), a ≤ c → b ≤ d → a + b ≤ c + d := fun _ _ _ _ => Nat.add_le_add
  refine (hb _ _ _ _ (hM _ _) (hb _ _ _ _ (hM _ _) (hb _ _ _ _ (hS _ _) (hb _ _ _ _ (hS _ _)
    (hb _ _ _ _ (hS _ _) (hb _ _ _ _ (hM _ _) (hb _ _ _ _ (hArc _ _ _ _) (hb _ _ _ _ (hArc _ _ _ _)
    (hb _ _ _ _ (hM _ _) (hb _ _ _ _ (hM _ _) (hb _ _ _ _ (hS _ _) (hb _ _ _ _ (hM _ _)
    (hb _ _ _ _ (hM _ _) (hb _ _ _ _ (hS _ _) (hb _ _ _ _ (hM _ _) (hb _ _ _ _ (hA _ _)
    (hb _ _ _ _ (hS _ _) (hb _ _ _ _ (hM _ _) (hb _ _ _ _ (hM _ _) (hb _ _ _ _ (hA _ _)
    (hb _ _ _ _ (hS _ _) (hb _ _ _ _ (hM _ _) (hb _ _ _ _ (hS _ _) (hb _ _ _ _ (hM _ _) (hS _ _)
    )))))))))))))))))))))))).trans ?_
  change _ ≤ 1024 * (W + 2) ^ 2
  omega

/-- Output record of `ramRotStepCoeffs`: exact signed rationals `RatWord (W + 1)` AND
    `p_fp`-bit dyadic fixed-point words `BitWord (W + p_fp + 2)` for `p_j(q), p_j(q+1), α_j, β_j`. -/
structure RotStepCoeffsOut (W p_fp : ℕ) where
  p0Rat    : RatWord (W + 1)
  p1Rat    : RatWord (W + 1)
  alphaRat : RatWord (W + 1)
  betaRat  : RatWord (W + 1)
  p0Hat    : BitWord (W + p_fp + 2)
  p1Hat    : BitWord (W + p_fp + 2)
  alphaHat : BitWord (W + p_fp + 2)
  betaHat  : BitWord (W + p_fp + 2)

/-- **100% Computable Word-RAM Circular-Path Step Geometry Evaluator (`ramRotStepCoeffs`)**:
    computes BOTH exact `RatWord`s AND `p_fp`-bit rounded fixed-point words for `p_j(q), p_j(q+1),
    α_j, β_j` in `≤ 1216 * (rotGeomWidth r s + p_fp + 2)^2` total Word-RAM ops (independent of `T`!). -/
def ramRotStepCoeffs (r s p_fp q step : ℕ) : RAMComp (RotStepCoeffsOut (rotGeomWidth r s) p_fp) :=
  let W := rotGeomWidth r s
  (ramRotStepRat r s q step).bind fun rats =>
  let p0Rat := rats.1
  let p1Rat := rats.2.1
  let alphaRat := rats.2.2.1
  let betaRat := rats.2.2.2
  (ramRatRoundToDyadic W p_fp p0Rat).bind fun p0Hat =>
  (ramRatRoundToDyadic W p_fp p1Rat).bind fun p1Hat =>
  (ramRatRoundToDyadic W p_fp alphaRat).bind fun alphaHat =>
  (ramRatRoundToDyadic W p_fp betaRat).bind fun betaHat =>
    RAMComp.pure ⟨p0Rat, p1Rat, alphaRat, betaRat, p0Hat, p1Hat, alphaHat, betaHat⟩

theorem ramRotStepCoeffs_totalOps_le (r s p_fp q step : ℕ) :
    (ramRotStepCoeffs r s p_fp q step).cost.totalOps ≤
      1216 * (rotGeomWidth r s + p_fp + 2) ^ 2 := by
  unfold ramRotStepCoeffs
  simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps, RAMCost.zero_totalOps, add_zero]
  have h1 := ramRotStepRat_totalOps_le r s q step
  have hsq : (rotGeomWidth r s + 2) ^ 2 ≤ (rotGeomWidth r s + p_fp + 2) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have h2 := ramRatRoundToDyadic_totalOps_le (rotGeomWidth r s) p_fp (ramRotStepRat r s q step).val.1
  have h3 := ramRatRoundToDyadic_totalOps_le (rotGeomWidth r s) p_fp (ramRotStepRat r s q step).val.2.1
  have h4 := ramRatRoundToDyadic_totalOps_le (rotGeomWidth r s) p_fp (ramRotStepRat r s q step).val.2.2.1
  have h5 := ramRatRoundToDyadic_totalOps_le (rotGeomWidth r s) p_fp (ramRotStepRat r s q step).val.2.2.2
  nlinarith

lemma ramRotStepRat_spec {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (j : Fin (g * rotStep r γ + 1)) (hj : 0 < j.val) :
    let s := rotStep r γ
    let q := (j.val - 1) / s
    let step := (j.val - 1) % s + 1
    let rats := (ramRotStepRat r s q step).val
    have hq_lt : q < g := (rotp_step_coords hg hgr hγ0 hγ1 j hj).1
    let p0 := rotp r g γ j ⟨q, by omega⟩
    let p1 := rotp r g γ j ⟨q + 1, by omega⟩
    let α := -p0 / pathWeight (rotp r g γ) j
    let β := -p1 / pathWeight (rotp r g γ) j
    0 < wordToNat rats.1.den ∧
    0 < wordToNat rats.2.1.den ∧
    0 < wordToNat rats.2.2.1.den ∧
    0 < wordToNat rats.2.2.2.den ∧
    ratWordToReal rats.1 = p0 ∧
    ratWordToReal rats.2.1 = p1 ∧
    ratWordToReal rats.2.2.1 = α ∧
    ratWordToReal rats.2.2.2 = β := by
  intro s q step rats hq_lt p0 p1 α β
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hs1 : 1 ≤ s := (rotStep_bounds hr1 hγ0 hγ1).1
  have hcoords := rotp_step_coords hg hgr hγ0 hγ1 j hj
  dsimp only at hcoords
  obtain ⟨_, hstep1, hstep_le, _, _, _, _, _, _⟩ := hcoords
  have hrat := rotp_step_exact_rationals hg hgr hγ0 hγ1 j hj
  dsimp only at hrat
  let W := rotGeomWidth r s
  let R : ℕ := rotRadiusNat r q
  have hR4 : 4 ≤ R := by dsimp only [R, rotRadiusNat]; omega
  let cLog := Nat.clog 2 (4 * r * s + 2)
  let B : ℤ := (2 ^ cLog : ℤ)
  have hB_ge : (4 * r * s + 2 : ℤ) ≤ B := by
    dsimp only [B, cLog]; exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (4 * r * s + 2)
  have hB6 : 6 ≤ B := by
    have hrs1 : (1 : ℤ) ≤ (r : ℤ) * (s : ℤ) := by exact_mod_cast Nat.mul_pos hr1 hs1
    linarith only [hB_ge, hrs1]
  have h2W_ge : 256 * B ^ 8 ≤ (2 ^ W : ℤ) := by
    have hW_eq : W = 8 * cLog + 32 := by dsimp only [W, rotGeomWidth, rotParamBits, cLog]; omega
    have hB8 : B ^ 8 = (2 ^ (8 * cLog) : ℤ) := by dsimp only [B]; rw [← pow_mul, mul_comm]
    have h256 : (256 : ℤ) ≤ (2 ^ 32 : ℤ) :=
      (show (256 : ℤ) = (2 ^ 8 : ℤ) by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [hW_eq, hB8, pow_add, mul_comm (256 : ℤ)]
    exact mul_le_mul_of_nonneg_left h256 (by positivity)
  have hfit : ∀ z : ℤ, |z| < 256 * B ^ 8 → -(2 ^ W : ℤ) ≤ z ∧ z < (2 ^ W : ℤ) := fun z hz => by
    have := abs_lt.mp hz; constructor <;> linarith only [this.1, this.2, h2W_ge]
  have hfitN : ∀ n : ℕ, (n : ℤ) < 256 * B ^ 8 → n < 2 ^ W := fun n hn => by
    have : (n : ℤ) < (2 ^ W : ℤ) := lt_of_lt_of_le hn h2W_ge
    exact_mod_cast this
  have hB_pow : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → B ^ k₁ ≤ B ^ k₂ := fun k₁ k₂ hle => pow_le_pow_right₀ (by linarith only [hB6]) hle
  have hB1 : B ≤ B ^ 8 := by simpa only [pow_one] using hB_pow 1 8 (by omega)
  have hB2 : B ^ 2 ≤ B ^ 8 := hB_pow 2 8 (by omega)
  have hB3 : B ^ 3 ≤ B ^ 8 := hB_pow 3 8 (by omega)
  have hB4 : B ^ 4 ≤ B ^ 8 := hB_pow 4 8 (by omega)
  have hB5 : B ^ 5 ≤ B ^ 8 := hB_pow 5 8 (by omega)
  have hB7 : B ^ 7 ≤ B ^ 8 := hB_pow 7 8 (by omega)
  have h4r_lt : 4 * (r : ℤ) < B := by
    have h1 : 4 * r ≤ 4 * r * s := Nat.le_mul_of_pos_right (4 * r) hs1
    have h2 : 4 * (r : ℤ) ≤ 4 * (r : ℤ) * (s : ℤ) := by exact_mod_cast h1
    linarith only [h2, hB_ge]
  have hR_Z : (R : ℤ) = 4 * (r : ℤ) - 2 * (q : ℤ) := by dsimp only [R, rotRadiusNat]; omega
  have hR_lt : (R : ℤ) < B := by
    have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    linarith only [hR_Z, h4r_lt, hq0]
  have hb_lt : (R : ℤ) * (s : ℤ) < B := by
    have h1 : R * s ≤ 4 * r * s := Nat.mul_le_mul_right s (by dsimp only [R, rotRadiusNat]; omega)
    have h2 : (R : ℤ) * (s : ℤ) ≤ 4 * (r : ℤ) * (s : ℤ) := by exact_mod_cast h1
    linarith only [h2, hB_ge]
  have hs_lt : (s : ℤ) < B := by
    have h1 : s ≤ 4 * r * s := Nat.le_mul_of_pos_left s (by omega)
    have h2 : (s : ℤ) ≤ 4 * (r : ℤ) * (s : ℤ) := by exact_mod_cast h1
    linarith only [h2, hB_ge]
  have hr_lt : (r : ℤ) < B := by linarith only [h4r_lt, Nat.cast_nonneg (α := ℤ) r]
  have hq_ltB : (q : ℤ) < B := by
    have : (q : ℤ) < (r : ℤ) := by exact_mod_cast (show q < r by omega)
    linarith only [this, hr_lt]
  have hZ0 : intWordToInt (zeroWord (W + 1)) = 0 := intWordToInt_zeroWord (W + 1)
  have hZ1 : intWordToInt (natToWord (W + 1) 1) = 1 :=
    intWordToInt_natToWord_of_lt (hfitN 1 (by show (1 : ℤ) < 256 * B ^ 8; linarith only [hB6, hB1]))
  have hZ2 : intWordToInt (natToWord (W + 1) 2) = 2 :=
    intWordToInt_natToWord_of_lt (hfitN 2 (by show (2 : ℤ) < 256 * B ^ 8; linarith only [hB6, hB1]))
  have hZ4 : intWordToInt (natToWord (W + 1) 4) = 4 :=
    intWordToInt_natToWord_of_lt (hfitN 4 (by show (4 : ℤ) < 256 * B ^ 8; linarith only [hB6, hB1]))
  have hZr : intWordToInt (natToWord (W + 1) r) = (r : ℤ) := intWordToInt_natToWord_of_lt (hfitN r (by linarith only [hr_lt, hB1, hB6]))
  have hZs : intWordToInt (natToWord (W + 1) s) = (s : ℤ) := intWordToInt_natToWord_of_lt (hfitN s (by linarith only [hs_lt, hB1, hB6]))
  have hZq : intWordToInt (natToWord (W + 1) q) = (q : ℤ) := intWordToInt_natToWord_of_lt (hfitN q (by linarith only [hq_ltB, hB1, hB6]))
  have hZst2 : intWordToInt (natToWord (W + 1) step) = (step : ℤ) := intWordToInt_natToWord_of_lt (hfitN step (by
    have : (step : ℤ) ≤ (s : ℤ) := by exact_mod_cast hstep_le
    linarith only [this, hs_lt, hB1, hB6]))
  have hstep_pred_le : step - 1 ≤ s := Nat.le_trans (Nat.sub_le step 1) hstep_le
  have hZst1 : intWordToInt (natToWord (W + 1) (step - 1)) = ((step - 1 : ℕ) : ℤ) :=
    intWordToInt_natToWord_of_lt (hfitN (step - 1) (by
      have : ((step - 1 : ℕ) : ℤ) ≤ (s : ℤ) := by exact_mod_cast hstep_pred_le
      linarith only [this, hs_lt, hB1, hB6]))
  let fourR := (ramIntMulTrunc W (natToWord (W + 1) 4) (natToWord (W + 1) r)).val
  have hfourR : intWordToInt fourR = 4 * (r : ℤ) := by
    rw [ramIntMulTrunc_val _ _ (by rw [hZ4, hZr]; exact (hfit _ (by rw [abs_of_nonneg (by positivity)]; linarith only [h4r_lt, hB1, hB6])).1)
      (by rw [hZ4, hZr]; exact (hfit _ (by rw [abs_of_nonneg (by positivity)]; linarith only [h4r_lt, hB1, hB6])).2), hZ4, hZr]
  let twoQ := (ramIntMulTrunc W (natToWord (W + 1) 2) (natToWord (W + 1) q)).val
  have htwoQ : intWordToInt twoQ = 2 * (q : ℤ) := by
    rw [ramIntMulTrunc_val _ _ (by rw [hZ2, hZq]; exact (hfit _ (by rw [abs_of_nonneg (by positivity)]; linarith only [hq_ltB, hB1, hB6])).1)
      (by rw [hZ2, hZq]; exact (hfit _ (by rw [abs_of_nonneg (by positivity)]; linarith only [hq_ltB, hB1, hB6])).2), hZ2, hZq]
  let wR := (ramIntSubTrunc W fourR twoQ).val
  have hwR : intWordToInt wR = (R : ℤ) := by
    have hRnn : (0 : ℤ) ≤ (R : ℤ) := Nat.cast_nonneg R
    rw [ramIntSubTrunc_val _ _ (by rw [hfourR, htwoQ, ← hR_Z]; exact (hfit _ (by rw [abs_of_nonneg hRnn]; linarith only [hR_lt, hB1, hB6])).1)
      (by rw [hfourR, htwoQ, ← hR_Z]; exact (hfit _ (by rw [abs_of_nonneg hRnn]; linarith only [hR_lt, hB1, hB6])).2), hfourR, htwoQ, ← hR_Z]
  let wR1 := (ramIntSubTrunc W wR (natToWord (W + 1) 1)).val
  have hwR1 : intWordToInt wR1 = (R : ℤ) - 1 := by
    have hnn : (0 : ℤ) ≤ (R : ℤ) - 1 := by omega
    rw [ramIntSubTrunc_val _ _ (by rw [hwR, hZ1]; exact (hfit _ (by rw [abs_of_nonneg hnn]; linarith only [hR_lt, hB1, hB6])).1)
      (by rw [hwR, hZ1]; exact (hfit _ (by rw [abs_of_nonneg hnn]; linarith only [hR_lt, hB1, hB6])).2), hwR, hZ1]
  let wR2 := (ramIntSubTrunc W wR (natToWord (W + 1) 2)).val
  have hwR2 : intWordToInt wR2 = ((R - 2 : ℕ) : ℤ) := by
    have hR2Z : ((R - 2 : ℕ) : ℤ) = (R : ℤ) - 2 := by omega
    have hnn : (0 : ℤ) ≤ (R : ℤ) - 2 := by omega
    rw [ramIntSubTrunc_val _ _ (by rw [hwR, hZ2]; exact (hfit _ (by rw [abs_of_nonneg hnn]; linarith only [hR_lt, hB1, hB6])).1)
      (by rw [hwR, hZ2]; exact (hfit _ (by rw [abs_of_nonneg hnn]; linarith only [hR_lt, hB1, hB6])).2), hwR, hZ2, hR2Z]
  let wb := (ramIntMulTrunc W wR (natToWord (W + 1) s)).val
  have hwb : intWordToInt wb = (R : ℤ) * (s : ℤ) := by
    have hnn : (0 : ℤ) ≤ (R : ℤ) * (s : ℤ) := by positivity
    rw [ramIntMulTrunc_val _ _ (by rw [hwR, hZs]; exact (hfit _ (by rw [abs_of_nonneg hnn]; linarith only [hb_lt, hB1, hB6])).1)
      (by rw [hwR, hZs]; exact (hfit _ (by rw [abs_of_nonneg hnn]; linarith only [hb_lt, hB1, hB6])).2), hwR, hZs]
  have h4B3 : 4 * B ^ 3 ≤ (2 ^ W : ℤ) := by linarith only [hB3, h2W_ge, hB6, hB1]
  have harc1 := ramArcEval_spec hR4 hstep_pred_le hB6 h4B3 hb_lt hR_lt wR1 wR2 wb
    (natToWord (W + 1) (step - 1)) hwR1 hwR2 hwb hZst1
  have harc2 := ramArcEval_spec hR4 hstep_le hB6 h4B3 hb_lt hR_lt wR1 wR2 wb
    (natToWord (W + 1) step) hwR1 hwR2 hwb hZst2
  let arc1 := (ramArcEval W wR1 wR2 wb (natToWord (W + 1) (step - 1))).val
  let arc2 := (ramArcEval W wR1 wR2 wb (natToWord (W + 1) step)).val
  obtain ⟨hwN1_1, hwN2_1, hwD1, hN1_1_abs, hN2_1_abs, hD1_lt⟩ := harc1
  obtain ⟨hwN1_2, hwN2_2, hwD2, hN1_2_abs, hN2_2_abs, hD2_lt⟩ := harc2
  have hD1_nn : 0 ≤ (arcDenNat R s (step - 1) : ℤ) := Nat.cast_nonneg _
  have hD2_nn : 0 ≤ (arcDenNat R s step : ℤ) := Nat.cast_nonneg _
  have hB23 : B ^ 2 ≤ B ^ 3 := hB_pow 2 3 (by omega)
  have hP1q_abs : |(arcDenNat R s (step - 1) : ℤ) + arcNum1Int R s (step - 1)| < 6 * B ^ 3 := by
    have := abs_lt.mp hN1_1_abs; rw [abs_lt]; constructor <;> linarith only [this.1, this.2, hD1_nn, hD1_lt, hB23]
  have hP1q1_abs : |arcNum2Int R s (step - 1) - (arcDenNat R s (step - 1) : ℤ)| < 6 * B ^ 3 := by
    have := abs_lt.mp hN2_1_abs; rw [abs_lt]; constructor <;> linarith only [this.1, this.2, hD1_nn, hD1_lt, hB23]
  have ht1_abs : |arcNum1Int R s step * (arcDenNat R s (step - 1) : ℤ)| < 8 * B ^ 5 := by
    rw [abs_mul, abs_of_nonneg hD1_nn]
    linarith only [mul_lt_mul'' hN1_2_abs hD1_lt (abs_nonneg _) hD1_nn, show (4 * B ^ 3) * (2 * B ^ 2) = 8 * B ^ 5 by ring]
  have ht2_abs : |arcNum1Int R s (step - 1) * (arcDenNat R s step : ℤ)| < 8 * B ^ 5 := by
    rw [abs_mul, abs_of_nonneg hD2_nn]
    linarith only [mul_lt_mul'' hN1_1_abs hD2_lt (abs_nonneg _) hD2_nn, show (4 * B ^ 3) * (2 * B ^ 2) = 8 * B ^ 5 by ring]
  have ht3_abs : |arcNum2Int R s step * (arcDenNat R s (step - 1) : ℤ)| < 8 * B ^ 5 := by
    rw [abs_mul, abs_of_nonneg hD1_nn]
    linarith only [mul_lt_mul'' hN2_2_abs hD1_lt (abs_nonneg _) hD1_nn, show (4 * B ^ 3) * (2 * B ^ 2) = 8 * B ^ 5 by ring]
  have ht4_abs : |arcNum2Int R s (step - 1) * (arcDenNat R s step : ℤ)| < 8 * B ^ 5 := by
    rw [abs_mul, abs_of_nonneg hD2_nn]
    linarith only [mul_lt_mul'' hN2_1_abs hD2_lt (abs_nonneg _) hD2_nn, show (4 * B ^ 3) * (2 * B ^ 2) = 8 * B ^ 5 by ring]
  have hdp1_abs : |rotStepNum1Int R s step| < 16 * B ^ 5 := by
    unfold rotStepNum1Int
    linarith only [abs_sub (arcNum1Int R s step * (arcDenNat R s (step - 1) : ℤ))
      (arcNum1Int R s (step - 1) * (arcDenNat R s step : ℤ)), ht1_abs, ht2_abs]
  have hdp2_abs : |rotStepNum2Int R s step| < 16 * B ^ 5 := by
    unfold rotStepNum2Int
    linarith only [abs_sub (arcNum2Int R s step * (arcDenNat R s (step - 1) : ℤ))
      (arcNum2Int R s (step - 1) * (arcDenNat R s step : ℤ)), ht3_abs, ht4_abs]
  have hdd_lt : (rotStepDenNat R s step : ℤ) < 4 * B ^ 4 := by
    unfold rotStepDenNat; push_cast
    linarith only [mul_lt_mul'' hD2_lt hD1_lt hD2_nn hD1_nn, show (2 * B ^ 2) * (2 * B ^ 2) = 4 * B ^ 4 by ring]
  have hwT1_abs : |rotStepNum1Int R s step * ((arcDenNat R s (step - 1) : ℤ) + arcNum1Int R s (step - 1))| < 96 * B ^ 8 := by
    rw [abs_mul]
    linarith only [mul_lt_mul'' hdp1_abs hP1q_abs (abs_nonneg _) (abs_nonneg _), show (16 * B ^ 5) * (6 * B ^ 3) = 96 * B ^ 8 by ring]
  have hwT2_abs : |rotStepNum2Int R s step * (arcNum2Int R s (step - 1) - (arcDenNat R s (step - 1) : ℤ))| < 96 * B ^ 8 := by
    rw [abs_mul]
    linarith only [mul_lt_mul'' hdp2_abs hP1q1_abs (abs_nonneg _) (abs_nonneg _), show (16 * B ^ 5) * (6 * B ^ 3) = 96 * B ^ 8 by ring]
  have hWden_abs : |rotWeightNumInt R s step| < 192 * B ^ 8 := by
    unfold rotWeightNumInt; rw [abs_neg]; exact lt_of_le_of_lt (abs_add_le _ _) (by linarith only [hwT1_abs, hwT2_abs])
  have hAnum_abs : |rotAlphaNumInt R s step| < 32 * B ^ 7 := by
    unfold rotAlphaNumInt; rw [abs_neg, abs_mul, abs_of_nonneg hD1_nn]
    linarith only [mul_lt_mul'' hdp1_abs hD1_lt (abs_nonneg _) hD1_nn, show (16 * B ^ 5) * (2 * B ^ 2) = 32 * B ^ 7 by ring]
  have hBnum_abs : |rotBetaNumInt R s step| < 32 * B ^ 7 := by
    unfold rotBetaNumInt; rw [abs_neg, abs_mul, abs_of_nonneg hD1_nn]
    linarith only [mul_lt_mul'' hdp2_abs hD1_lt (abs_nonneg _) hD1_nn, show (16 * B ^ 5) * (2 * B ^ 2) = 32 * B ^ 7 by ring]
  have hB8_pos : 0 < B ^ 8 := by linarith only [hB6, hB1]
  -- Evaluate the 12 remaining ops of `ramRotStepRat`:
  let t1 := (ramIntMulTrunc W arc2.1 arc1.2.2).val
  have ht1 : intWordToInt t1 = arcNum1Int R s step * (arcDenNat R s (step - 1) : ℤ) := by
    rw [ramIntMulTrunc_val _ _ (by rw [hwN1_2, hwD1]; exact (hfit _ (by linarith only [ht1_abs, hB5, hB8_pos])).1)
      (by rw [hwN1_2, hwD1]; exact (hfit _ (by linarith only [ht1_abs, hB5, hB8_pos])).2), hwN1_2, hwD1]
  let t2 := (ramIntMulTrunc W arc1.1 arc2.2.2).val
  have ht2 : intWordToInt t2 = arcNum1Int R s (step - 1) * (arcDenNat R s step : ℤ) := by
    rw [ramIntMulTrunc_val _ _ (by rw [hwN1_1, hwD2]; exact (hfit _ (by linarith only [ht2_abs, hB5, hB8_pos])).1)
      (by rw [hwN1_1, hwD2]; exact (hfit _ (by linarith only [ht2_abs, hB5, hB8_pos])).2), hwN1_1, hwD2]
  let wdp1 := (ramIntSubTrunc W t1 t2).val
  have hwdp1 : intWordToInt wdp1 = rotStepNum1Int R s step := by
    have hbd : |intWordToInt t1 - intWordToInt t2| < 256 * B ^ 8 := by
      rw [ht1, ht2]; change |rotStepNum1Int R s step| < 256 * B ^ 8; linarith only [hdp1_abs, hB5, hB8_pos]
    rw [ramIntSubTrunc_val _ _ (hfit _ hbd).1 (hfit _ hbd).2, ht1, ht2]; rfl
  let t3 := (ramIntMulTrunc W arc2.2.1 arc1.2.2).val
  have ht3 : intWordToInt t3 = arcNum2Int R s step * (arcDenNat R s (step - 1) : ℤ) := by
    rw [ramIntMulTrunc_val _ _ (by rw [hwN2_2, hwD1]; exact (hfit _ (by linarith only [ht3_abs, hB5, hB8_pos])).1)
      (by rw [hwN2_2, hwD1]; exact (hfit _ (by linarith only [ht3_abs, hB5, hB8_pos])).2), hwN2_2, hwD1]
  let t4 := (ramIntMulTrunc W arc1.2.1 arc2.2.2).val
  have ht4 : intWordToInt t4 = arcNum2Int R s (step - 1) * (arcDenNat R s step : ℤ) := by
    rw [ramIntMulTrunc_val _ _ (by rw [hwN2_1, hwD2]; exact (hfit _ (by linarith only [ht4_abs, hB5, hB8_pos])).1)
      (by rw [hwN2_1, hwD2]; exact (hfit _ (by linarith only [ht4_abs, hB5, hB8_pos])).2), hwN2_1, hwD2]
  let wdp2 := (ramIntSubTrunc W t3 t4).val
  have hwdp2 : intWordToInt wdp2 = rotStepNum2Int R s step := by
    have hbd : |intWordToInt t3 - intWordToInt t4| < 256 * B ^ 8 := by
      rw [ht3, ht4]; change |rotStepNum2Int R s step| < 256 * B ^ 8; linarith only [hdp2_abs, hB5, hB8_pos]
    rw [ramIntSubTrunc_val _ _ (hfit _ hbd).1 (hfit _ hbd).2, ht3, ht4]; rfl
  let wdd := (ramIntMulTrunc W arc2.2.2 arc1.2.2).val
  have hwdd : intWordToInt wdd = (rotStepDenNat R s step : ℤ) := by
    have hbd : |intWordToInt arc2.2.2 * intWordToInt arc1.2.2| < 256 * B ^ 8 := by
      rw [hwD2, hwD1, abs_of_nonneg (mul_nonneg hD2_nn hD1_nn)]
      have hdd_eq : (arcDenNat R s step : ℤ) * (arcDenNat R s (step - 1) : ℤ) = (rotStepDenNat R s step : ℤ) := by
        unfold rotStepDenNat; push_cast; rfl
      rw [hdd_eq]; linarith only [hdd_lt, hB4, hB8_pos]
    rw [ramIntMulTrunc_val _ _ (hfit _ hbd).1 (hfit _ hbd).2, hwD2, hwD1]; unfold rotStepDenNat; push_cast; rfl
  let wP1q := (ramIntAddTrunc W arc1.2.2 arc1.1).val
  have hwP1q : intWordToInt wP1q = (arcDenNat R s (step - 1) : ℤ) + arcNum1Int R s (step - 1) := by
    rw [ramIntAddTrunc_val _ _ (by rw [hwD1, hwN1_1]; exact (hfit _ (by linarith only [hP1q_abs, hB3, hB8_pos])).1)
      (by rw [hwD1, hwN1_1]; exact (hfit _ (by linarith only [hP1q_abs, hB3, hB8_pos])).2), hwD1, hwN1_1]
  let wP1q1 := (ramIntSubTrunc W arc1.2.1 arc1.2.2).val
  have hwP1q1 : intWordToInt wP1q1 = arcNum2Int R s (step - 1) - (arcDenNat R s (step - 1) : ℤ) := by
    rw [ramIntSubTrunc_val _ _ (by rw [hwN2_1, hwD1]; exact (hfit _ (by linarith only [hP1q1_abs, hB3, hB8_pos])).1)
      (by rw [hwN2_1, hwD1]; exact (hfit _ (by linarith only [hP1q1_abs, hB3, hB8_pos])).2), hwN2_1, hwD1]
  let wTerm1 := (ramIntMulTrunc W wdp1 wP1q).val
  have hwTerm1 : intWordToInt wTerm1 =
      rotStepNum1Int R s step * ((arcDenNat R s (step - 1) : ℤ) + arcNum1Int R s (step - 1)) := by
    rw [ramIntMulTrunc_val _ _ (by rw [hwdp1, hwP1q]; exact (hfit _ (by linarith only [hwT1_abs, hB8_pos])).1)
      (by rw [hwdp1, hwP1q]; exact (hfit _ (by linarith only [hwT1_abs, hB8_pos])).2), hwdp1, hwP1q]
  let wTerm2 := (ramIntMulTrunc W wdp2 wP1q1).val
  have hwTerm2 : intWordToInt wTerm2 =
      rotStepNum2Int R s step * (arcNum2Int R s (step - 1) - (arcDenNat R s (step - 1) : ℤ)) := by
    rw [ramIntMulTrunc_val _ _ (by rw [hwdp2, hwP1q1]; exact (hfit _ (by linarith only [hwT2_abs, hB8_pos])).1)
      (by rw [hwdp2, hwP1q1]; exact (hfit _ (by linarith only [hwT2_abs, hB8_pos])).2), hwdp2, hwP1q1]
  let wNegW := (ramIntAddTrunc W wTerm1 wTerm2).val
  have hwNegW : intWordToInt wNegW = -rotWeightNumInt R s step := by
    have hsum : intWordToInt wTerm1 + intWordToInt wTerm2 = -rotWeightNumInt R s step := by
      rw [hwTerm1, hwTerm2]; unfold rotWeightNumInt; ring
    have habs : |-rotWeightNumInt R s step| < 256 * B ^ 8 := by rw [abs_neg]; linarith only [hWden_abs, hB8_pos]
    rw [ramIntAddTrunc_val _ _ (by rw [hsum]; exact (hfit _ habs).1) (by rw [hsum]; exact (hfit _ habs).2), hsum]
  let wWden := (ramIntSubTrunc W (zeroWord (W + 1)) wNegW).val
  have hwWden : intWordToInt wWden = rotWeightNumInt R s step := by
    have hdiff : intWordToInt (zeroWord (W + 1)) - intWordToInt wNegW = rotWeightNumInt R s step := by
      rw [hZ0, hwNegW]; ring
    rw [ramIntSubTrunc_val _ _ (by rw [hdiff]; exact (hfit _ (by linarith only [hWden_abs, hB8_pos])).1)
      (by rw [hdiff]; exact (hfit _ (by linarith only [hWden_abs, hB8_pos])).2), hdiff]
  let wNegA := (ramIntMulTrunc W wdp1 arc1.2.2).val
  have hwNegA : intWordToInt wNegA = -rotAlphaNumInt R s step := by
    have hmul : intWordToInt wdp1 * intWordToInt arc1.2.2 = -rotAlphaNumInt R s step := by
      rw [hwdp1, hwD1]; unfold rotAlphaNumInt; ring
    have habs : |-rotAlphaNumInt R s step| < 256 * B ^ 8 := by rw [abs_neg]; linarith only [hAnum_abs, hB7, hB8_pos]
    rw [ramIntMulTrunc_val _ _ (by rw [hmul]; exact (hfit _ habs).1) (by rw [hmul]; exact (hfit _ habs).2), hmul]
  let wAnum := (ramIntSubTrunc W (zeroWord (W + 1)) wNegA).val
  have hwAnum : intWordToInt wAnum = rotAlphaNumInt R s step := by
    have hdiff : intWordToInt (zeroWord (W + 1)) - intWordToInt wNegA = rotAlphaNumInt R s step := by
      rw [hZ0, hwNegA]; ring
    rw [ramIntSubTrunc_val _ _ (by rw [hdiff]; exact (hfit _ (by linarith only [hAnum_abs, hB7, hB8_pos])).1)
      (by rw [hdiff]; exact (hfit _ (by linarith only [hAnum_abs, hB7, hB8_pos])).2), hdiff]
  let wNegB := (ramIntMulTrunc W wdp2 arc1.2.2).val
  have hwNegB : intWordToInt wNegB = -rotBetaNumInt R s step := by
    have hmul : intWordToInt wdp2 * intWordToInt arc1.2.2 = -rotBetaNumInt R s step := by
      rw [hwdp2, hwD1]; unfold rotBetaNumInt; ring
    have habs : |-rotBetaNumInt R s step| < 256 * B ^ 8 := by rw [abs_neg]; linarith only [hBnum_abs, hB7, hB8_pos]
    rw [ramIntMulTrunc_val _ _ (by rw [hmul]; exact (hfit _ habs).1) (by rw [hmul]; exact (hfit _ habs).2), hmul]
  let wBnum := (ramIntSubTrunc W (zeroWord (W + 1)) wNegB).val
  have hwBnum : intWordToInt wBnum = rotBetaNumInt R s step := by
    have hdiff : intWordToInt (zeroWord (W + 1)) - intWordToInt wNegB = rotBetaNumInt R s step := by
      rw [hZ0, hwNegB]; ring
    rw [ramIntSubTrunc_val _ _ (by rw [hdiff]; exact (hfit _ (by linarith only [hBnum_abs, hB7, hB8_pos])).1)
      (by rw [hdiff]; exact (hfit _ (by linarith only [hBnum_abs, hB7, hB8_pos])).2), hdiff]
  have hdd_pos_nat : 0 < rotStepDenNat R s step := rotStepDenNat_pos (by omega) hs1 step
  have hdd_nat : (wordToNat wdd : ℤ) = (rotStepDenNat R s step : ℤ) := by
    rw [wordToNat_eq_of_nonneg_intWordToInt wdd (by rw [hwdd]; exact Nat.cast_nonneg _), hwdd]
  have hdd_pos : 0 < wordToNat wdd := by omega
  have hW_posZ : 0 < rotWeightNumInt R s step := hrat.2.2.2.1
  have hWden_nat : (wordToNat wWden : ℤ) = rotWeightNumInt R s step := by
    rw [wordToNat_eq_of_nonneg_intWordToInt wWden (by rw [hwWden]; exact hW_posZ.le), hwWden]
  have hWden_pos : 0 < wordToNat wWden := by omega
  have hrats_eq : rats = (⟨wdp1, wdd⟩, ⟨wdp2, wdd⟩, ⟨wAnum, wWden⟩, ⟨wBnum, wWden⟩) := by
    dsimp only [rats, ramRotStepRat, RAMComp.bind_val, RAMComp.pure_val]
  rw [hrats_eq]
  refine ⟨hdd_pos, hdd_pos, hWden_pos, hWden_pos, ?_, ?_, ?_, ?_⟩
  · unfold ratWordToReal; rw [hwdp1, show (wordToNat wdd : ℝ) = (rotStepDenNat R s step : ℝ) by exact_mod_cast hdd_nat]
    exact hrat.1.symm
  · unfold ratWordToReal; rw [hwdp2, show (wordToNat wdd : ℝ) = (rotStepDenNat R s step : ℝ) by exact_mod_cast hdd_nat]
    exact hrat.2.1.symm
  · unfold ratWordToReal; rw [hwAnum, show (wordToNat wWden : ℝ) = (rotWeightNumInt R s step : ℝ) by exact_mod_cast hWden_nat]
    exact hrat.2.2.2.2.1.symm
  · unfold ratWordToReal; rw [hwBnum, show (wordToNat wWden : ℝ) = (rotWeightNumInt R s step : ℝ) by exact_mod_cast hWden_nat]
    exact hrat.2.2.2.2.2.symm

/-- **Exactness & Rounding Specification of `ramRotStepCoeffs`**:
    all 4 `RatWord`s are exact and all 4 rounded `p_fp`-bit words agree within `2^(-p_fp)`. -/
theorem ramRotStepCoeffs_spec {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (p_fp : ℕ)
    (j : Fin (g * rotStep r γ + 1)) (hj : 0 < j.val) :
    let s := rotStep r γ
    let q := (j.val - 1) / s
    let step := (j.val - 1) % s + 1
    let out := (ramRotStepCoeffs r s p_fp q step).val
    have hq_lt : q < g := (rotp_step_coords hg hgr hγ0 hγ1 j hj).1
    let p0 := rotp r g γ j ⟨q, by omega⟩
    let p1 := rotp r g γ j ⟨q + 1, by omega⟩
    let α := -p0 / pathWeight (rotp r g γ) j
    let β := -p1 / pathWeight (rotp r g γ) j
    0 < wordToNat out.p0Rat.den ∧
    0 < wordToNat out.alphaRat.den ∧
    ratWordToReal out.p0Rat = p0 ∧
    ratWordToReal out.p1Rat = p1 ∧
    ratWordToReal out.alphaRat = α ∧
    ratWordToReal out.betaRat = β ∧
    |(intWordToInt out.p0Hat : ℝ) / (2 : ℝ) ^ p_fp - p0| ≤ (1 : ℝ) / (2 : ℝ) ^ p_fp ∧
    |(intWordToInt out.p1Hat : ℝ) / (2 : ℝ) ^ p_fp - p1| ≤ (1 : ℝ) / (2 : ℝ) ^ p_fp ∧
    |(intWordToInt out.alphaHat : ℝ) / (2 : ℝ) ^ p_fp - α| ≤ (1 : ℝ) / (2 : ℝ) ^ p_fp ∧
    |(intWordToInt out.betaHat : ℝ) / (2 : ℝ) ^ p_fp - β| ≤ (1 : ℝ) / (2 : ℝ) ^ p_fp := by
  intro s q step out hq_lt p0 p1 α β
  have h := ramRotStepRat_spec hg hgr hγ0 hγ1 j hj
  dsimp only at h
  let W := rotGeomWidth r s
  let rats := (ramRotStepRat r s q step).val
  obtain ⟨hd1, hd2, hd3, hd4, hr1, hr2, hr3, hr4⟩ := h
  have hp0_eq : out.p0Rat = rats.1 := by dsimp only [out, rats, ramRotStepCoeffs, RAMComp.bind_val, RAMComp.pure_val]
  have hp1_eq : out.p1Rat = rats.2.1 := by dsimp only [out, rats, ramRotStepCoeffs, RAMComp.bind_val, RAMComp.pure_val]
  have ha_eq  : out.alphaRat = rats.2.2.1 := by dsimp only [out, rats, ramRotStepCoeffs, RAMComp.bind_val, RAMComp.pure_val]
  have hb_eq  : out.betaRat = rats.2.2.2 := by dsimp only [out, rats, ramRotStepCoeffs, RAMComp.bind_val, RAMComp.pure_val]
  have hp0h   : out.p0Hat = (ramRatRoundToDyadic W p_fp rats.1).val := by
    dsimp only [out, rats, W, ramRotStepCoeffs, RAMComp.bind_val, RAMComp.pure_val]
  have hp1h   : out.p1Hat = (ramRatRoundToDyadic W p_fp rats.2.1).val := by
    dsimp only [out, rats, W, ramRotStepCoeffs, RAMComp.bind_val, RAMComp.pure_val]
  have hah    : out.alphaHat = (ramRatRoundToDyadic W p_fp rats.2.2.1).val := by
    dsimp only [out, rats, W, ramRotStepCoeffs, RAMComp.bind_val, RAMComp.pure_val]
  have hbh    : out.betaHat = (ramRatRoundToDyadic W p_fp rats.2.2.2).val := by
    dsimp only [out, rats, W, ramRotStepCoeffs, RAMComp.bind_val, RAMComp.pure_val]
  refine ⟨by rw [hp0_eq]; exact hd1, by rw [ha_eq]; exact hd3,
    by rw [hp0_eq]; exact hr1, by rw [hp1_eq]; exact hr2,
    by rw [ha_eq]; exact hr3, by rw [hb_eq]; exact hr4, ?_, ?_, ?_, ?_⟩
  · rw [hp0h]; dsimp only [p0]; rw [← hr1]; exact ramRatRoundToDyadic_spec W p_fp rats.1 hd1
  · rw [hp1h]; dsimp only [p1]; rw [← hr2]; exact ramRatRoundToDyadic_spec W p_fp rats.2.1 hd2
  · rw [hah]; dsimp only [α, p0]; rw [← hr3]; exact ramRatRoundToDyadic_spec W p_fp rats.2.2.1 hd3
  · rw [hbh]; dsimp only [β, p1]; rw [← hr4]; exact ramRatRoundToDyadic_spec W p_fp rats.2.2.2 hd4

end ComputableStepGeometry

/-! ## Section 3: Computable Step Readout Tally & Safely-Rounded Abort Cutoff (`RAMComp`) -/

section ReadoutAndSafeAbort

/-- Bit-width of the exact signed integer tally `∑_{l < B_k} 2^m * (signVal + cellMidpoint)`
    for `B_k` shots and cell exponent `m` (`M_shot = 2^m`). -/
def tallyWidth (B_k m : ℕ) : ℕ := m + Nat.clog 2 (B_k + 1) + 3

/-- Bit-width of the exact signed integer sign tally `∑_{l < B_k} signVal` for `B_k` shots. -/
def signTallyWidth (B_k : ℕ) : ℕ := Nat.clog 2 (B_k + 1) + 2

/-- Bit-width of the exact rational square `(2 u_k y_k)^2 = cellSum^2 / (B_k * 2^m)^2`. -/
def sqRatWidth (B_k m : ℕ) : ℕ := 2 * tallyWidth B_k m + 2

/-- Exact rational readout width for `y_k = cellSum * 2^e_k / (2 * B_k * 2^m)`. -/
def readoutRatWidth (B_k m e_k : ℕ) : ℕ := tallyWidth B_k m + e_k + 2

/-- Output of `ramStepReadoutTally` for one observable at step `k`:
    - `cellSum`: exact signed integer `∑_{l < B_k} 2^m * (signVal (b l) + cellMidpoint (2^m) (c l))`,
    - `signSum`: exact signed integer `∑_{l < B_k} signVal (b l)`,
    - `sqRat`: exact `RatWord` for `(2 * u_k * y_k)^2`,
    - `yRat`: exact `RatWord` for `y_k`,
    - `yHat`: `p_fp`-bit rounded fixed-point signed word for `y_k`. -/
structure StepReadoutTallyOut (B_k m e_k p_fp : ℕ) where
  cellSum : BitWord (tallyWidth B_k m + 1)
  signSum : BitWord (signTallyWidth B_k + 1)
  sqRat   : RatWord (sqRatWidth B_k m + 1)
  yRat    : RatWord (readoutRatWidth B_k m e_k + 1)
  yHat    : BitWord (readoutRatWidth B_k m e_k + p_fp + 2)

/-- Zero-gate unsigned left-shift of `x` by `sh` bits into a `W`-bit word. -/
def zeroPadShl (w sh W : ℕ) (x : BitWord w) : BitWord W :=
  fun i => if _h1 : i.val < sh then false
           else if h2 : i.val - sh < w then x ⟨i.val - sh, h2⟩
           else false

private lemma wordToNat_zeroPadShl : ∀ (w sh W : ℕ) (_h : w + sh ≤ W) (x : BitWord w),
    wordToNat (zeroPadShl w sh W x) = 2 ^ sh * wordToNat x
  | w, 0, W, h, x => by
      simp only [pow_zero, one_mul]
      have hsplit := wordToNat_split_at W w (by omega) (zeroPadShl w 0 W x)
      have hlo : wordToNat (fun i : Fin w => zeroPadShl w 0 W x ⟨i.val, by omega⟩) = wordToNat x :=
        wordToNat_congr_len rfl x _ fun i => by simp [zeroPadShl, i.isLt]
      have hhi : wordToNat (fun i : Fin (W - w) => zeroPadShl w 0 W x ⟨i.val + w, by omega⟩) = 0 := by
        have hzero : (fun i : Fin (W - w) => zeroPadShl w 0 W x ⟨i.val + w, by omega⟩) = zeroWord (W - w) := by
          funext i; simp only [zeroPadShl, zeroWord, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
          have hnot : ¬ (i.val + w < w) := by omega
          simp [hnot]
        rw [hzero, wordToNat_zeroWord]
      rw [hsplit, hlo, hhi, mul_zero, add_zero]
  | w, sh + 1, 0, h, _ => by omega
  | w, sh + 1, W + 1, h, x => by
      have ih := wordToNat_zeroPadShl w sh W (by omega) x
      change (zeroPadShl w (sh + 1) (W + 1) x 0).toNat +
          2 * wordToNat (fun i : Fin W => zeroPadShl w (sh + 1) (W + 1) x i.succ) =
        2 ^ (sh + 1) * wordToNat x
      have h0 : zeroPadShl w (sh + 1) (W + 1) x 0 = false := by simp [zeroPadShl]
      have htail : (fun i : Fin W => zeroPadShl w (sh + 1) (W + 1) x i.succ) = zeroPadShl w sh W x := by
        funext i
        simp only [zeroPadShl, Fin.val_succ]
        by_cases hi : i.val < sh
        · have hi1 : i.val + 1 < sh + 1 := by omega
          simp [hi, hi1]
        · have hi1 : ¬ (i.val + 1 < sh + 1) := by omega
          simp only [hi, hi1, ↓reduceDIte]
          have hsub : i.val + 1 - (sh + 1) = i.val - sh := by omega
          simp [hsub]
      rw [h0, Bool.toNat_false, zero_add, htail, ih, pow_succ']; ring

/-- Exact zero-gate signed word representing `2 * wordToNat cl + 1` in `tallyWidth B_k m + 1` bits. -/
def shotPosWord (B_k m : ℕ) (cl : BitWord m) : BitWord (tallyWidth B_k m + 1) :=
  fun i => if _h0 : i.val = 0 then true
           else if h1 : i.val - 1 < m then cl ⟨i.val - 1, h1⟩
           else false

/-- Single-shot body of `ramStepReadoutLoop` (extracted for fast kernel verification). -/
def ramStepReadoutIterBody (B_k m : ℕ) (b : Fin B_k → Bool) (c : Fin B_k → BitWord m)
    (l : Fin B_k) (st : BitWord (tallyWidth B_k m + 1) × BitWord (signTallyWidth B_k + 1)) :
    RAMComp (BitWord (tallyWidth B_k m + 1) × BitWord (signTallyWidth B_k + 1)) :=
  let addrB := Nat.clog 2 (max 2 B_k)
  let wT := tallyWidth B_k m
  let wS := signTallyWidth B_k
  (RAMComp.ramReadFin addrB 1 b l).bind fun bl =>
  (RAMComp.ramReadFin addrB m c l).bind fun cl =>
    let posTerm := shotPosWord B_k m cl
    (ramIntSubTrunc wT posTerm (natToWord (wT + 1) (2 ^ (m + 1)))).bind fun negTerm =>
    (RAMComp.ramWordMux (wT + 1) bl posTerm negTerm).bind fun cellTerm =>
    (ramIntAddTrunc wT st.1 cellTerm).bind fun nextCell =>
    (RAMComp.ramWordMux (wS + 1) bl (natToWord (wS + 1) 1) (intToWord (wS + 1) (-1))).bind fun signTerm =>
    (ramIntAddTrunc wS st.2 signTerm).bind fun nextSign =>
      RAMComp.pure (nextCell, nextSign)

/-- Step-readout inner loop (`ramStepReadoutLoop`): reads all `B_k` shots `(b l, c l)` from RAM and
    accumulates exact signed integer tallies `(cellSum, signSum)` in linear-in-`B_k` Word-RAM ops. -/
def ramStepReadoutLoop (B_k m : ℕ) (b : Fin B_k → Bool) (c : Fin B_k → BitWord m) :
    RAMComp (BitWord (tallyWidth B_k m + 1) × BitWord (signTallyWidth B_k + 1)) :=
  RAMComp.iter B_k (zeroWord (tallyWidth B_k m + 1), zeroWord (signTallyWidth B_k + 1))
    (ramStepReadoutIterBody B_k m b c)

/-- Step-readout post-processor (`ramStepReadoutPost`): given exact integer tallies `(cellSum, signSum)`,
    builds exact `RatWord`s for `(2 u_k y_k)^2` and `y_k`, and rounds `y_k` to `p_fp`-bit fixed-point. -/
def ramStepReadoutPost (B_k m e_k p_fp : ℕ)
    (cellSum : BitWord (tallyWidth B_k m + 1)) (signSum : BitWord (signTallyWidth B_k + 1)) :
    RAMComp (StepReadoutTallyOut B_k m e_k p_fp) :=
  let wT := tallyWidth B_k m
  let wS := signTallyWidth B_k
  let wSq := sqRatWidth B_k m
  let wY := readoutRatWidth B_k m e_k
  -- Exact rational `(2 * u_k * y_k)^2 = cellSum^2 / (B_k * 2^m)^2`:
  let cellExtSq : BitWord (wSq + 1) := signExtendTo (show wT ≤ wSq by dsimp [wT, wSq, sqRatWidth]; omega) cellSum
  let denBase : BitWord (wT + 1) := zeroPadShl (wS + 1) m (wT + 1) (natToWord (wS + 1) B_k)
  let denExtSq : BitWord (wSq + 1) := signExtendTo (show wT ≤ wSq by dsimp [wT, wSq, sqRatWidth]; omega) denBase
  (ramIntMulTrunc wSq cellExtSq cellExtSq).bind fun cellSq =>
  (ramIntMulTrunc wSq denExtSq denExtSq).bind fun denSq =>
  let sqRat : RatWord (wSq + 1) := ⟨cellSq, denSq⟩
  -- Exact rational `y_k = cellSum * 2^e_k / (2 * B_k * 2^m)`:
  let cellExtY : BitWord (wY + 1) := signExtendTo (show wT ≤ wY by dsimp [wT, wY, readoutRatWidth]; omega) cellSum
  let yNumShift : BitWord (wY + 1) :=
    if m + 1 < e_k then
      let sh := e_k - (m + 1)
      fun i => if _h1 : i.val < sh then false
               else if h2 : i.val - sh < wT + 1 then cellSum ⟨i.val - sh, h2⟩
               else cellSum (Fin.last wT)
    else cellExtY
  let yDen : BitWord (wY + 1) :=
    if m + 1 < e_k then
      zeroPadShl (wS + 1) 0 (wY + 1) (natToWord (wS + 1) B_k)
    else
      zeroPadShl (wS + 1) (m + 1 - e_k) (wY + 1) (natToWord (wS + 1) B_k)
  let yRat : RatWord (wY + 1) := ⟨yNumShift, yDen⟩
  (ramRatRoundToDyadic wY p_fp yRat).bind fun yHat =>
    RAMComp.pure ⟨cellSum, signSum, sqRat, yRat, yHat⟩

/-- **100% Computable Word-RAM Step Readout Tally (`ramStepReadoutTally`)**:
    reads all `B_k` shots `(b l, c l)` from RAM, accumulates exact `cellSum` and `signSum`,
    builds exact `RatWord`s for `(2 u_k y_k)^2` and `y_k`, and rounds `y_k` to `p_fp`-bit fixed-point! -/
def ramStepReadoutTally (B_k m e_k p_fp : ℕ)
    (b : Fin B_k → Bool) (c : Fin B_k → BitWord m) :
    RAMComp (StepReadoutTallyOut B_k m e_k p_fp) :=
  (ramStepReadoutLoop B_k m b c).bind fun tallies =>
    ramStepReadoutPost B_k m e_k p_fp tallies.1 tallies.2

/-- Helper: exact integer value of left-shifted sign-extended word (`2^sh * intWordToInt x`). -/
private lemma intWordToInt_shl_signExt {w sh W : ℕ} (h : w + sh ≤ W) (x : BitWord (w + 1)) :
    intWordToInt (fun i : Fin (W + 1) =>
      if _h1 : i.val < sh then false
      else if h2 : i.val - sh < w + 1 then x ⟨i.val - sh, h2⟩
      else x (Fin.last w)) = (2 ^ sh : ℤ) * intWordToInt x := by
  set y : BitWord (W + 1) := fun i =>
    if _h1 : i.val < sh then false
    else if h2 : i.val - sh < w + 1 then x ⟨i.val - sh, h2⟩
    else x (Fin.last w)
  have hx := intWordToInt_bounds x
  have hlo : -(2 ^ W : ℤ) ≤ (2 ^ sh : ℤ) * intWordToInt x := by
    have hpow : (2 ^ w : ℤ) * (2 ^ sh : ℤ) ≤ (2 ^ W : ℤ) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) h
    nlinarith [show (0 : ℤ) ≤ (2 ^ sh : ℤ) by positivity]
  have hhi : (2 ^ sh : ℤ) * intWordToInt x < (2 ^ W : ℤ) := by
    have hpow : (2 ^ sh : ℤ) * (2 ^ w : ℤ) ≤ (2 ^ W : ℤ) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [show (0 : ℤ) < (2 ^ sh : ℤ) by positivity]
  refine intWordToInt_eq_of_mod_local y ((2 ^ sh : ℤ) * intWordToInt x) hlo hhi ?_
  have hsplit := wordToNat_split_at (W + 1) sh (by omega) y
  have hlo0 : wordToNat (fun i : Fin sh => y ⟨i.val, by omega⟩) = 0 := by
    have hz : (fun i : Fin sh => y ⟨i.val, by omega⟩) = zeroWord sh := by
      funext i; simp [y, zeroWord, i.isLt]
    rw [hz, wordToNat_zeroWord]
  have hhi_eq : wordToNat (fun i : Fin (W + 1 - sh) => y ⟨i.val + sh, by omega⟩) =
      wordToNat (signExtendTo (show w ≤ W - sh by omega) x) := by
    refine (wordToNat_congr_len (by omega) _ _ fun i => ?_).symm
    have hge : ¬ (i.val + sh < sh) := by omega
    have hsub : i.val + sh - sh = i.val := Nat.add_sub_cancel i.val sh
    dsimp only [y]
    rw [dite_eq_right hge]
    simp only [hsub]
    -- Show `signExtendTo _ x i` equals `if i.val < w + 1 then x ⟨i.val, _⟩ else x (Fin.last w)`:
    have hse_bit : ∀ (k : ℕ) (z : BitWord (w + 1)) (idx : Fin (w + k + 1)),
        signExtendBy w k z idx = if h2 : idx.val < w + 1 then z ⟨idx.val, h2⟩ else z (Fin.last w) := by
      intro k
      induction k with
      | zero =>
          intro z idx; simp only [signExtendBy, idx.isLt, ↓reduceDIte]
      | succ k ih =>
          intro z idx
          change signExtend (signExtendBy w k z) idx = _
          refine Fin.lastCases ?_ ?_ idx
          · simp only [signExtend, snocBit]
            have hnot : ¬ (w + (k + 1) < w + 1) := by omega
            simp only [Fin.val_last, hnot, ↓reduceDIte]
            have hsn : Fin.snoc (α := fun _ => Bool) (signExtendBy w k z) (signExtendBy w k z (Fin.last (w + k)))
                (Fin.last (w + k + 1)) = signExtendBy w k z (Fin.last (w + k)) := Fin.snoc_last _ _
            change Fin.snoc (α := fun _ => Bool) (signExtendBy w k z) (signExtendBy w k z (Fin.last (w + k)))
                (Fin.last (w + k + 1)) = z (Fin.last w)
            rw [hsn, ih z (Fin.last (w + k))]
            by_cases hk0 : k = 0
            · subst hk0; simp [Fin.last]
            · have hnot2 : ¬ (w + k < w + 1) := by omega
              simp [Fin.val_last, hnot2]
          · intro j
            simp only [signExtend, snocBit, Fin.snoc_castSucc, Fin.val_castSucc]
            exact ih z j
    dsimp only [signExtendTo]
    exact (hse_bit (W - sh - w) x ⟨i.val, by omega⟩)
  rw [hsplit, hlo0, zero_add, hhi_eq]
  have hse := intWordToInt_signExtendTo (show w ≤ W - sh by omega) x
  have hse_sub := intWordToInt_eq_sub (signExtendTo (show w ≤ W - sh by omega) x)
  rw [hse] at hse_sub
  rw [Int.modEq_iff_dvd]
  have hpow : (2 ^ (W + 1) : ℤ) = (2 ^ sh : ℤ) * (2 ^ (W - sh + 1) : ℤ) := by
    rw [← pow_add]; congr 1; omega
  set sbit : ℤ := if signExtendTo (show w ≤ W - sh by omega) x (Fin.last (W - sh)) then 1 else 0
  have hx_eq : intWordToInt x = (wordToNat (signExtendTo (show w ≤ W - sh by omega) x) : ℤ) -
      (2 ^ (W - sh + 1) : ℤ) * sbit := by
    dsimp only [sbit]; rw [hse_sub]; split_ifs <;> ring
  refine ⟨-sbit, ?_⟩
  rw [hx_eq, hpow]
  push_cast
  ring

lemma ramStepReadoutLoop_totalOps_le (B_k m : ℕ) (b : Fin B_k → Bool) (c : Fin B_k → BitWord m) :
    (ramStepReadoutLoop B_k m b c).cost.totalOps ≤
      B_k * (40 * (tallyWidth B_k m + 2) + 2 * (Nat.clog 2 (max 2 B_k) + m + 2)) := by
  have hwS_le : signTallyWidth B_k ≤ tallyWidth B_k m := by
    unfold signTallyWidth tallyWidth; omega
  unfold ramStepReadoutLoop
  refine RAMComp.iter_totalOps_le B_k (zeroWord (tallyWidth B_k m + 1), zeroWord (signTallyWidth B_k + 1)) _ _ fun l st => ?_
  unfold ramStepReadoutIterBody
  dsimp only
  simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps, RAMCost.zero_totalOps,
    add_zero, RAMComp.ramReadFin, RAMCost.oneRead_totalOps, ramWordMux_totalOps]
  have h1 := ramIntSubTrunc_totalOps_le (tallyWidth B_k m)
    (shotPosWord B_k m (c l))
    (natToWord (tallyWidth B_k m + 1) (2 ^ (m + 1)))
  have h2 := ramIntAddTrunc_totalOps_le (tallyWidth B_k m) st.1
    (RAMComp.ramWordMux (tallyWidth B_k m + 1) (b l) (shotPosWord B_k m (c l))
      (ramIntSubTrunc (tallyWidth B_k m) (shotPosWord B_k m (c l))
        (natToWord (tallyWidth B_k m + 1) (2 ^ (m + 1)))).val).val
  have h3 := ramIntAddTrunc_totalOps_le (signTallyWidth B_k) st.2
    (RAMComp.ramWordMux (signTallyWidth B_k + 1) (b l)
      (natToWord (signTallyWidth B_k + 1) 1) (intToWord (signTallyWidth B_k + 1) (-1))).val
  omega

lemma ramStepReadoutPost_totalOps_le (B_k m e_k p_fp : ℕ)
    (cellSum : BitWord (tallyWidth B_k m + 1)) (signSum : BitWord (signTallyWidth B_k + 1)) :
    (ramStepReadoutPost B_k m e_k p_fp cellSum signSum).cost.totalOps ≤
      64 * (sqRatWidth B_k m + 2) ^ 2 + 48 * (readoutRatWidth B_k m e_k + p_fp + 2) ^ 2 := by
  unfold ramStepReadoutPost
  dsimp only
  simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps, RAMCost.zero_totalOps, add_zero]
  have hm1 : (ramIntMulTrunc (sqRatWidth B_k m)
      (signExtendTo (show tallyWidth B_k m ≤ sqRatWidth B_k m by unfold sqRatWidth; omega) cellSum)
      (signExtendTo (show tallyWidth B_k m ≤ sqRatWidth B_k m by unfold sqRatWidth; omega) cellSum)).cost.totalOps ≤
      32 * (sqRatWidth B_k m + 2) ^ 2 := by
    have := ramIntMulTrunc_totalOps_le (sqRatWidth B_k m)
      (signExtendTo (show tallyWidth B_k m ≤ sqRatWidth B_k m by unfold sqRatWidth; omega) cellSum)
      (signExtendTo (show tallyWidth B_k m ≤ sqRatWidth B_k m by unfold sqRatWidth; omega) cellSum)
    nlinarith
  have hm2 : (ramIntMulTrunc (sqRatWidth B_k m)
      (signExtendTo (show tallyWidth B_k m ≤ sqRatWidth B_k m by unfold sqRatWidth; omega)
        (zeroPadShl (signTallyWidth B_k + 1) m (tallyWidth B_k m + 1) (natToWord (signTallyWidth B_k + 1) B_k)))
      (signExtendTo (show tallyWidth B_k m ≤ sqRatWidth B_k m by unfold sqRatWidth; omega)
        (zeroPadShl (signTallyWidth B_k + 1) m (tallyWidth B_k m + 1) (natToWord (signTallyWidth B_k + 1) B_k)))).cost.totalOps ≤
      32 * (sqRatWidth B_k m + 2) ^ 2 := by
    have := ramIntMulTrunc_totalOps_le (sqRatWidth B_k m)
      (signExtendTo (show tallyWidth B_k m ≤ sqRatWidth B_k m by unfold sqRatWidth; omega)
        (zeroPadShl (signTallyWidth B_k + 1) m (tallyWidth B_k m + 1) (natToWord (signTallyWidth B_k + 1) B_k)))
      (signExtendTo (show tallyWidth B_k m ≤ sqRatWidth B_k m by unfold sqRatWidth; omega)
        (zeroPadShl (signTallyWidth B_k + 1) m (tallyWidth B_k m + 1) (natToWord (signTallyWidth B_k + 1) B_k)))
    nlinarith
  have hr := ramRatRoundToDyadic_totalOps_le (readoutRatWidth B_k m e_k) p_fp
    ⟨if m + 1 < e_k then fun i =>
        if _h1 : i.val < e_k - (m + 1) then false
        else if h2 : i.val - (e_k - (m + 1)) < tallyWidth B_k m + 1 then cellSum ⟨i.val - (e_k - (m + 1)), h2⟩
        else cellSum (Fin.last (tallyWidth B_k m))
      else signExtendTo (show tallyWidth B_k m ≤ readoutRatWidth B_k m e_k by unfold readoutRatWidth; omega) cellSum,
     if m + 1 < e_k then zeroPadShl (signTallyWidth B_k + 1) 0 (readoutRatWidth B_k m e_k + 1) (natToWord (signTallyWidth B_k + 1) B_k)
     else zeroPadShl (signTallyWidth B_k + 1) (m + 1 - e_k) (readoutRatWidth B_k m e_k + 1) (natToWord (signTallyWidth B_k + 1) B_k)⟩
  refine (Nat.add_le_add hm1 (Nat.add_le_add hm2 hr)).trans ?_
  omega

/-- Explicit linear-in-`B_k` Word-RAM total cost bound for `ramStepReadoutTally`. -/
theorem ramStepReadoutTally_totalOps_le (B_k m e_k p_fp : ℕ)
    (b : Fin B_k → Bool) (c : Fin B_k → BitWord m) :
    (ramStepReadoutTally B_k m e_k p_fp b c).cost.totalOps ≤
      B_k * (40 * (tallyWidth B_k m + 2) + 2 * (Nat.clog 2 (max 2 B_k) + m + 2)) +
      64 * (sqRatWidth B_k m + 2) ^ 2 +
      48 * (readoutRatWidth B_k m e_k + p_fp + 2) ^ 2 := by
  unfold ramStepReadoutTally
  simp only [RAMComp.bind_cost, RAMCost.add_totalOps]
  have h1 := ramStepReadoutLoop_totalOps_le B_k m b c
  have h2 := ramStepReadoutPost_totalOps_le B_k m e_k p_fp
    (ramStepReadoutLoop B_k m b c).val.1 (ramStepReadoutLoop B_k m b c).val.2
  omega

private lemma intWordToInt_shotPosWord (B_k m : ℕ) (cl : BitWord m) :
    intWordToInt (shotPosWord B_k m cl) = (2 * wordToNat cl + 1 : ℤ) := by
  let wT := tallyWidth B_k m
  have h2m1_lt_wT : 2 ^ (m + 1) < 2 ^ wT :=
    Nat.pow_lt_pow_right (by omega) (by dsimp [wT, tallyWidth]; omega)
  have hnat : wordToNat (shotPosWord B_k m cl) = 2 * wordToNat cl + 1 := by
    have htail : (fun i : Fin wT => shotPosWord B_k m cl i.succ) = zeroPadShl m 0 wT cl := by
      funext i; simp [shotPosWord, zeroPadShl]
    change (shotPosWord B_k m cl 0).toNat + 2 * wordToNat (fun i : Fin wT => shotPosWord B_k m cl i.succ) =
      2 * wordToNat cl + 1
    have h0 : shotPosWord B_k m cl 0 = true := by simp [shotPosWord]
    rw [h0, Bool.toNat_true, htail, wordToNat_zeroPadShl m 0 wT (by dsimp [wT, tallyWidth]; omega) cl,
      pow_zero, one_mul]; ring
  have hlt : 2 * wordToNat cl + 1 < 2 ^ wT := by
    have hcl := wordToNat_lt cl
    have h2m : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ']
    omega
  have hlo : -(2 ^ wT : ℤ) ≤ (2 * wordToNat cl + 1 : ℤ) := by
    have : (0 : ℤ) ≤ (2 ^ wT : ℤ) := by positivity
    linarith [Nat.cast_nonneg (α := ℤ) (2 * wordToNat cl + 1)]
  refine intWordToInt_eq_of_mod_local (shotPosWord B_k m cl) _ hlo (by exact_mod_cast hlt) ?_
  rw [hnat]; push_cast; rfl

private lemma ramStepReadoutIterBody_spec {B_k m : ℕ}
    (b : Fin B_k → Bool) (c : Fin B_k → BitWord m) (l : Fin B_k)
    (st : BitWord (tallyWidth B_k m + 1) × BitWord (signTallyWidth B_k + 1))
    (h1_bd : |intWordToInt st.1 + (if b l then (2 * wordToNat (c l) + 1 : ℤ)
        else (2 * wordToNat (c l) + 1 : ℤ) - (2 ^ (m + 1) : ℤ))| < (2 ^ tallyWidth B_k m : ℤ))
    (h2_bd : |intWordToInt st.2 + (if b l then (1 : ℤ) else -1)| < (2 ^ signTallyWidth B_k : ℤ)) :
    intWordToInt (ramStepReadoutIterBody B_k m b c l st).val.1 =
      intWordToInt st.1 + (if b l then (2 * wordToNat (c l) + 1 : ℤ)
        else (2 * wordToNat (c l) + 1 : ℤ) - (2 ^ (m + 1) : ℤ)) ∧
    intWordToInt (ramStepReadoutIterBody B_k m b c l st).val.2 =
      intWordToInt st.2 + (if b l then (1 : ℤ) else -1) := by
  let wT := tallyWidth B_k m
  let wS := signTallyWidth B_k
  have h2m1_lt_wT : 2 ^ (m + 1) < 2 ^ wT :=
    Nat.pow_lt_pow_right (by omega) (by dsimp [wT, tallyWidth]; omega)
  have hOneS : intWordToInt (natToWord (wS + 1) 1) = 1 :=
    intWordToInt_natToWord_of_lt (Nat.one_lt_two_pow (by dsimp [wS, signTallyWidth]; omega))
  have hNegOneS : intWordToInt (intToWord (wS + 1) (-1)) = -1 := by
    refine intWordToInt_intToWord (w := wS) ?_ ?_
    · have : (1 : ℤ) ≤ (2 ^ wS : ℤ) := one_le_pow₀ (by norm_num); omega
    · have : (1 : ℤ) ≤ (2 ^ wS : ℤ) := one_le_pow₀ (by norm_num); omega
  have hPowM1 : intWordToInt (natToWord (wT + 1) (2 ^ (m + 1))) = (2 ^ (m + 1) : ℤ) :=
    intWordToInt_natToWord_of_lt h2m1_lt_wT
  have hpos := intWordToInt_shotPosWord B_k m (c l)
  have hneg_bd : |(2 * wordToNat (c l) + 1 : ℤ) - (2 ^ (m + 1) : ℤ)| < (2 ^ wT : ℤ) := by
    have hcl : (wordToNat (c l) : ℤ) < (2 ^ m : ℤ) := by exact_mod_cast wordToNat_lt (c l)
    have h2m : (2 ^ (m + 1) : ℤ) = 2 * (2 ^ m : ℤ) := by rw [pow_succ']
    have h2lt : (2 ^ (m + 1) : ℤ) < (2 ^ wT : ℤ) := by exact_mod_cast h2m1_lt_wT
    rw [abs_lt]; constructor <;> omega
  have hneg : intWordToInt (ramIntSubTrunc wT (shotPosWord B_k m (c l))
      (natToWord (wT + 1) (2 ^ (m + 1)))).val =
      (2 * wordToNat (c l) + 1 : ℤ) - (2 ^ (m + 1) : ℤ) := by
    rw [ramIntSubTrunc_val _ _
      (by rw [hpos, hPowM1]; exact (abs_lt.mp hneg_bd).1.le)
      (by rw [hpos, hPowM1]; exact (abs_lt.mp hneg_bd).2), hpos, hPowM1]
  have hcellTerm : intWordToInt (RAMComp.ramWordMux (wT + 1) (b l) (shotPosWord B_k m (c l))
      (ramIntSubTrunc wT (shotPosWord B_k m (c l)) (natToWord (wT + 1) (2 ^ (m + 1)))).val).val =
      if b l then (2 * wordToNat (c l) + 1 : ℤ) else (2 * wordToNat (c l) + 1 : ℤ) - (2 ^ (m + 1) : ℤ) := by
    rw [ramWordMux_val]
    cases b l
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hneg
    · simp only [↓reduceIte]; exact hpos
  have hsignTerm : intWordToInt (RAMComp.ramWordMux (wS + 1) (b l)
      (natToWord (wS + 1) 1) (intToWord (wS + 1) (-1))).val =
      if b l then (1 : ℤ) else -1 := by
    rw [ramWordMux_val]
    cases b l
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hNegOneS
    · simp only [↓reduceIte]; exact hOneS
  unfold ramStepReadoutIterBody
  simp only [RAMComp.bind_val, RAMComp.pure_val, RAMComp.ramReadFin]
  constructor
  · rw [ramIntAddTrunc_val _ _
      (by rw [hcellTerm]; exact (abs_lt.mp h1_bd).1.le)
      (by rw [hcellTerm]; exact (abs_lt.mp h1_bd).2), hcellTerm]
  · rw [ramIntAddTrunc_val _ _
      (by rw [hsignTerm]; exact (abs_lt.mp h2_bd).1.le)
      (by rw [hsignTerm]; exact (abs_lt.mp h2_bd).2), hsignTerm]

private lemma ramIter_congr_step {α : Type} :
    ∀ {n : ℕ} (init : α) (f g : Fin n → α → RAMComp α),
      (∀ i a, f i a = g i a) → (RAMComp.iter n init f).val = (RAMComp.iter n init g).val
  | 0, _, _, _, _ => rfl
  | n + 1, init, f, g, h => by
      simp only [RAMComp.iter, RAMComp.bind_val]
      rw [ramIter_congr_step init (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i a => h i.castSucc a),
        h (Fin.last n)]

private lemma ramIter_prefix_succ {α : Type} {N : ℕ} (init : α) (step : Fin N → α → RAMComp α)
    {k : ℕ} (hk : k + 1 ≤ N) :
    (RAMComp.iter (k + 1) init (fun i => step ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).val =
      (step ⟨k, hk⟩ (RAMComp.iter k init (fun i => step ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩)).val).val := by
  simp only [RAMComp.iter, RAMComp.bind_val]
  congr 1

private lemma ramIter_prefix_end {α : Type} {N : ℕ} (init : α) (step : Fin N → α → RAMComp α) :
    (RAMComp.iter N init (fun i => step ⟨i.val, lt_of_lt_of_le i.isLt le_rfl⟩)).val =
      (RAMComp.iter N init step).val :=
  ramIter_congr_step init _ _ (fun _ _ => rfl)

private lemma ramIter_prefix_induction {α : Type} {N : ℕ} (init : α) (step : Fin N → α → RAMComp α)
    (P : (k : ℕ) → k ≤ N → α → Prop)
    (h0 : P 0 (Nat.zero_le N) init)
    (hstep : ∀ (k : ℕ) (hk : k + 1 ≤ N) (st : α),
      P k (Nat.le_of_succ_le hk) st → P (k + 1) hk (step ⟨k, hk⟩ st).val) :
    ∀ (k : ℕ) (hk : k ≤ N),
      P k hk (RAMComp.iter k init (fun i => step ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).val := by
  intro k
  induction k with
  | zero => intro _; exact h0
  | succ k ih =>
      intro hk
      rw [ramIter_prefix_succ init step hk]
      exact hstep k hk _ (ih (Nat.le_of_succ_le hk))

private lemma ramIter_induction {α : Type} {N : ℕ} (init : α) (step : Fin N → α → RAMComp α)
    (P : (k : ℕ) → k ≤ N → α → Prop)
    (h0 : P 0 (Nat.zero_le N) init)
    (hstep : ∀ (k : ℕ) (hk : k + 1 ≤ N) (st : α),
      P k (Nat.le_of_succ_le hk) st → P (k + 1) hk (step ⟨k, hk⟩ st).val) :
    P N le_rfl (RAMComp.iter N init step).val := by
  rw [← ramIter_prefix_end init step]
  exact ramIter_prefix_induction init step P h0 hstep N le_rfl

private lemma ramStepReadoutLoop_spec {B_k m : ℕ} (_hB : 1 ≤ B_k)
    (b : Fin B_k → Bool) (c : Fin B_k → BitWord m) :
    let out := (ramStepReadoutLoop B_k m b c).val
    let shotZ : Fin B_k → ℤ := fun l =>
      if b l then (2 * wordToNat (c l) + 1 : ℤ) else (2 * wordToNat (c l) + 1 : ℤ) - (2 ^ (m + 1) : ℤ)
    let signZ : Fin B_k → ℤ := fun l => if b l then 1 else -1
    intWordToInt out.1 = ∑ l : Fin B_k, shotZ l ∧
    intWordToInt out.2 = ∑ l : Fin B_k, signZ l ∧
    |intWordToInt out.1| < (2 ^ tallyWidth B_k m : ℤ) := by
  intro out shotZ signZ
  let wT := tallyWidth B_k m
  let wS := signTallyWidth B_k
  have hB_lt_clog : B_k < 2 ^ Nat.clog 2 (B_k + 1) := by
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (B_k + 1); omega
  have hB_lt_wS : B_k < 2 ^ wS := by
    have : Nat.clog 2 (B_k + 1) < wS := by dsimp [wS, signTallyWidth]; omega
    exact lt_trans hB_lt_clog (Nat.pow_lt_pow_right (by omega) this)
  have hBk2m1_lt_wT : B_k * 2 ^ (m + 1) < 2 ^ wT := by
    calc B_k * 2 ^ (m + 1)
        < 2 ^ Nat.clog 2 (B_k + 1) * 2 ^ (m + 1) := Nat.mul_lt_mul_of_pos_right hB_lt_clog (by positivity)
      _ = 2 ^ (Nat.clog 2 (B_k + 1) + (m + 1)) := (pow_add 2 _ _).symm
      _ < 2 ^ wT := Nat.pow_lt_pow_right (by omega) (by dsimp [wT, tallyWidth]; omega)
  have hshotZ_abs : ∀ l : Fin B_k, |shotZ l| < (2 ^ (m + 1) : ℤ) := fun l => by
    have hcl : (wordToNat (c l) : ℤ) < (2 ^ m : ℤ) := by exact_mod_cast wordToNat_lt (c l)
    have hcl0 : (0 : ℤ) ≤ (wordToNat (c l) : ℤ) := Nat.cast_nonneg _
    have h2m : (2 ^ (m + 1) : ℤ) = 2 * (2 ^ m : ℤ) := by rw [pow_succ']
    dsimp only [shotZ]; cases b l <;> simp only [↓reduceIte, Bool.false_eq_true, abs_lt] <;> constructor <;> omega
  have hloop := ramIter_induction
    (zeroWord (tallyWidth B_k m + 1), zeroWord (signTallyWidth B_k + 1)) (ramStepReadoutIterBody B_k m b c)
    (fun k hk st =>
      intWordToInt st.1 = ∑ i : Fin k, shotZ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ∧
      intWordToInt st.2 = ∑ i : Fin k, signZ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)
    ⟨by simp [intWordToInt_zeroWord], by simp [intWordToInt_zeroWord]⟩
    (fun k hk st ⟨ih1, ih2⟩ => by
      have hstep_sum1 : intWordToInt st.1 + shotZ ⟨k, hk⟩ =
          ∑ i : Fin (k + 1), shotZ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
        rw [ih1, Fin.sum_univ_castSucc]; rfl
      have hstep_sum2 : intWordToInt st.2 + signZ ⟨k, hk⟩ =
          ∑ i : Fin (k + 1), signZ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
        rw [ih2, Fin.sum_univ_castSucc]; rfl
      have hsum1_bd : |intWordToInt st.1 + shotZ ⟨k, hk⟩| < (2 ^ tallyWidth B_k m : ℤ) := by
        rw [hstep_sum1]
        calc |∑ i : Fin (k + 1), shotZ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩|
            ≤ ∑ i : Fin (k + 1), |shotZ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin (k + 1), (2 ^ (m + 1) : ℤ) := Finset.sum_le_sum fun i _ => (hshotZ_abs _).le
          _ = ((k + 1 : ℕ) : ℤ) * (2 ^ (m + 1) : ℤ) := by simp [Finset.sum_const]
          _ ≤ (B_k : ℤ) * (2 ^ (m + 1) : ℤ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
          _ < (2 ^ tallyWidth B_k m : ℤ) := by exact_mod_cast hBk2m1_lt_wT
      have hsum2_bd : |intWordToInt st.2 + signZ ⟨k, hk⟩| < (2 ^ signTallyWidth B_k : ℤ) := by
        rw [hstep_sum2]
        calc |∑ i : Fin (k + 1), signZ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩|
            ≤ ∑ i : Fin (k + 1), |signZ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin (k + 1), (1 : ℤ) := Finset.sum_le_sum fun i _ => by dsimp [signZ]; split_ifs <;> norm_num
          _ = ((k + 1 : ℕ) : ℤ) := by simp [Finset.sum_const]
          _ ≤ (B_k : ℤ) := by exact_mod_cast hk
          _ < (2 ^ signTallyWidth B_k : ℤ) := by exact_mod_cast hB_lt_wS
      have hbody := ramStepReadoutIterBody_spec b c ⟨k, hk⟩ st hsum1_bd hsum2_bd
      exact ⟨hbody.1.trans hstep_sum1, hbody.2.trans hstep_sum2⟩)
  obtain ⟨hcell_int, hsign_int⟩ := hloop
  have hout_def : out = (RAMComp.iter B_k (zeroWord (tallyWidth B_k m + 1), zeroWord (signTallyWidth B_k + 1))
      (ramStepReadoutIterBody B_k m b c)).val := rfl
  rw [hout_def]
  refine ⟨hcell_int, hsign_int, ?_⟩
  rw [hcell_int]
  calc |∑ l : Fin B_k, shotZ l|
      ≤ ∑ l : Fin B_k, |shotZ l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin B_k, (2 ^ (m + 1) : ℤ) := Finset.sum_le_sum fun l _ => (hshotZ_abs l).le
    _ = (B_k : ℤ) * (2 ^ (m + 1) : ℤ) := by simp [Finset.sum_const]
    _ < (2 ^ wT : ℤ) := by exact_mod_cast hBk2m1_lt_wT

private lemma ramStepReadoutPost_spec {B_k m e_k p_fp : ℕ} (hB : 1 ≤ B_k)
    (cellSum : BitWord (tallyWidth B_k m + 1)) (signSum : BitWord (signTallyWidth B_k + 1))
    (hcell_abs : |intWordToInt cellSum| < (2 ^ tallyWidth B_k m : ℤ)) :
    let out := (ramStepReadoutPost B_k m e_k p_fp cellSum signSum).val
    let u_k : ℝ := (1 / 2 : ℝ) ^ e_k
    let avg : ℝ := (intWordToInt cellSum : ℝ) / ((B_k : ℝ) * (2 : ℝ) ^ m)
    let y_k : ℝ := avg / (2 * u_k)
    out.cellSum = cellSum ∧
    out.signSum = signSum ∧
    0 < wordToNat out.sqRat.den ∧
    ratWordToReal out.sqRat = avg ^ 2 ∧
    0 < wordToNat out.yRat.den ∧
    ratWordToReal out.yRat = y_k ∧
    |(intWordToInt out.yHat : ℝ) / (2 : ℝ) ^ p_fp - y_k| ≤ (1 : ℝ) / (2 : ℝ) ^ p_fp := by
  intro out u_k avg y_k
  let wT := tallyWidth B_k m
  let wS := signTallyWidth B_k
  let wSq := sqRatWidth B_k m
  let wY := readoutRatWidth B_k m e_k
  have hB_posR : (0 : ℝ) < (B_k : ℝ) := Nat.cast_pos.mpr hB
  have h2m_posR : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hB_lt_clog : B_k < 2 ^ Nat.clog 2 (B_k + 1) := by
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (B_k + 1); omega
  have hB_lt_wS : B_k < 2 ^ wS := by
    have : Nat.clog 2 (B_k + 1) < wS := by dsimp [wS, signTallyWidth]; omega
    exact lt_trans hB_lt_clog (Nat.pow_lt_pow_right (by omega) this)
  have hBk2m1_lt_wT : B_k * 2 ^ (m + 1) < 2 ^ wT := by
    calc B_k * 2 ^ (m + 1)
        < 2 ^ Nat.clog 2 (B_k + 1) * 2 ^ (m + 1) := Nat.mul_lt_mul_of_pos_right hB_lt_clog (by positivity)
      _ = 2 ^ (Nat.clog 2 (B_k + 1) + (m + 1)) := (pow_add 2 _ _).symm
      _ < 2 ^ wT := Nat.pow_lt_pow_right (by omega) (by dsimp [wT, tallyWidth]; omega)
  have hdenBase_nat : wordToNat (zeroPadShl (wS + 1) m (wT + 1) (natToWord (wS + 1) B_k)) = 2 ^ m * B_k := by
    rw [wordToNat_zeroPadShl (wS + 1) m (wT + 1) (by dsimp [wS, wT, signTallyWidth, tallyWidth]; omega),
      wordToNat_natToWord_of_lt (lt_trans hB_lt_wS (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self wS)))]
  have hdenBase_lt : 2 ^ m * B_k < 2 ^ wT := by
    have h2m_pos : 0 < 2 ^ m := by positivity
    have : 2 ^ m * B_k < B_k * 2 ^ (m + 1) := by rw [pow_succ', Nat.mul_comm (2 ^ m)]; nlinarith
    exact lt_trans this hBk2m1_lt_wT
  have hdenBase_int : intWordToInt (zeroPadShl (wS + 1) m (wT + 1) (natToWord (wS + 1) B_k)) = (2 ^ m * B_k : ℤ) := by
    refine intWordToInt_eq_of_mod_local _ _
      (by have h1 : (0 : ℤ) ≤ (2 ^ wT : ℤ) := by positivity
          have h2 : (0 : ℤ) ≤ (2 ^ m : ℤ) * (B_k : ℤ) := by positivity
          linarith)
      (by exact_mod_cast hdenBase_lt) ?_
    rw [hdenBase_nat]; push_cast; rfl
  have h2wSq : (2 ^ wT : ℤ) ^ 2 < (2 ^ wSq : ℤ) := by
    rw [← pow_mul]; exact pow_lt_pow_right₀ (by norm_num) (by dsimp [wSq, sqRatWidth]; omega)
  have hsqNum_def : out.sqRat.num =
      (ramIntMulTrunc wSq (signExtendTo (show wT ≤ wSq by dsimp [wT, wSq, sqRatWidth]; omega) cellSum)
        (signExtendTo (show wT ≤ wSq by dsimp [wT, wSq, sqRatWidth]; omega) cellSum)).val := by
    dsimp only [out, wT, wSq, ramStepReadoutPost, RAMComp.bind_val, RAMComp.pure_val]
  have hsqDen_def : out.sqRat.den =
      (ramIntMulTrunc wSq
        (signExtendTo (show wT ≤ wSq by dsimp [wT, wSq, sqRatWidth]; omega)
          (zeroPadShl (wS + 1) m (wT + 1) (natToWord (wS + 1) B_k)))
        (signExtendTo (show wT ≤ wSq by dsimp [wT, wSq, sqRatWidth]; omega)
          (zeroPadShl (wS + 1) m (wT + 1) (natToWord (wS + 1) B_k)))).val := by
    dsimp only [out, wT, wS, wSq, ramStepReadoutPost, RAMComp.bind_val, RAMComp.pure_val]
  have hcellSq_int : intWordToInt out.sqRat.num = (intWordToInt cellSum) ^ 2 := by
    rw [hsqNum_def]
    have hse := intWordToInt_signExtendTo (show wT ≤ wSq by dsimp [wT, wSq, sqRatWidth]; omega) cellSum
    have hsq_lt : (intWordToInt cellSum) ^ 2 < (2 ^ wSq : ℤ) := by
      have : (intWordToInt cellSum) ^ 2 < (2 ^ wT : ℤ) ^ 2 := by
        rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (intWordToInt cellSum)]) hcell_abs
      exact lt_trans this h2wSq
    rw [ramIntMulTrunc_val _ _
      (by rw [hse, ← sq]; linarith [sq_nonneg (intWordToInt cellSum), show (0 : ℤ) ≤ (2 ^ wSq : ℤ) by positivity])
      (by rw [hse, ← sq]; exact hsq_lt), hse, sq]
  have hdenSq_int : intWordToInt out.sqRat.den = ((2 ^ m * B_k : ℕ) : ℤ) ^ 2 := by
    rw [hsqDen_def]
    have hse := intWordToInt_signExtendTo (show wT ≤ wSq by dsimp [wT, wSq, sqRatWidth]; omega)
      (zeroPadShl (wS + 1) m (wT + 1) (natToWord (wS + 1) B_k))
    rw [hdenBase_int] at hse
    have hsq_lt : (2 ^ m * B_k : ℤ) ^ 2 < (2 ^ wSq : ℤ) := by
      have h1 : (2 ^ m * B_k : ℤ) < (2 ^ wT : ℤ) := by exact_mod_cast hdenBase_lt
      have : (2 ^ m * B_k : ℤ) ^ 2 < (2 ^ wT : ℤ) ^ 2 := by nlinarith [show (0 : ℤ) ≤ (2 ^ m * B_k : ℤ) by positivity]
      exact lt_trans this h2wSq
    rw [ramIntMulTrunc_val _ _
      (by rw [hse, ← sq]; linarith [sq_nonneg (2 ^ m * B_k : ℤ), show (0 : ℤ) ≤ (2 ^ wSq : ℤ) by positivity])
      (by rw [hse, ← sq]; exact hsq_lt), hse, sq]; push_cast; rfl
  have hdenSq_nat : (wordToNat out.sqRat.den : ℤ) = ((2 ^ m * B_k : ℕ) : ℤ) ^ 2 := by
    rw [wordToNat_eq_of_nonneg_intWordToInt out.sqRat.den (by rw [hdenSq_int]; positivity), hdenSq_int]
  have hdenSq_pos : 0 < wordToNat out.sqRat.den := by
    have hpos : (0 : ℤ) < ((2 ^ m * B_k : ℕ) : ℤ) ^ 2 := by positivity
    omega
  have hsqRat_real : ratWordToReal out.sqRat = avg ^ 2 := by
    unfold ratWordToReal
    rw [hcellSq_int, show (wordToNat out.sqRat.den : ℝ) = ((2 : ℝ) ^ m * (B_k : ℝ)) ^ 2 by exact_mod_cast hdenSq_nat]
    dsimp only [avg]; push_cast; ring
  have hyRat_def : out.yRat =
      ⟨if m + 1 < e_k then fun i =>
          if _h1 : i.val < e_k - (m + 1) then false
          else if h2 : i.val - (e_k - (m + 1)) < wT + 1 then cellSum ⟨i.val - (e_k - (m + 1)), h2⟩
          else cellSum (Fin.last wT)
        else signExtendTo (show wT ≤ wY by dsimp [wT, wY, readoutRatWidth]; omega) cellSum,
       if m + 1 < e_k then zeroPadShl (wS + 1) 0 (wY + 1) (natToWord (wS + 1) B_k)
       else zeroPadShl (wS + 1) (m + 1 - e_k) (wY + 1) (natToWord (wS + 1) B_k)⟩ := by
    dsimp only [out, wT, wS, wY, ramStepReadoutPost, RAMComp.bind_val, RAMComp.pure_val]
  have hyRat_spec : 0 < wordToNat out.yRat.den ∧ ratWordToReal out.yRat = y_k := by
    rw [hyRat_def]
    have hBk_nat : wordToNat (natToWord (wS + 1) B_k) = B_k :=
      wordToNat_natToWord_of_lt (lt_trans hB_lt_wS (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self wS)))
    by_cases hme : m + 1 < e_k
    · simp only [hme, ↓reduceIte]
      have hden_nat : wordToNat (zeroPadShl (wS + 1) 0 (wY + 1) (natToWord (wS + 1) B_k)) = B_k := by
        rw [wordToNat_zeroPadShl (wS + 1) 0 (wY + 1) (by dsimp [wS, wY, signTallyWidth, readoutRatWidth, tallyWidth]; omega),
          pow_zero, one_mul, hBk_nat]
      refine ⟨by rw [hden_nat]; exact hB, ?_⟩
      unfold ratWordToReal
      rw [hden_nat, intWordToInt_shl_signExt (show wT + (e_k - (m + 1)) ≤ wY by dsimp [wT, wY, readoutRatWidth]; omega)]
      dsimp only [y_k, u_k, avg]
      have hpow_split : (2 : ℝ) ^ e_k = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (e_k - (m + 1)) := by
        rw [← pow_add]; congr 1; omega
      have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ e_k := by positivity
      push_cast; rw [one_div, inv_pow, hpow_split, pow_succ']
      field_simp [hB_posR.ne', h2m_posR.ne']
    · simp only [hme, ↓reduceIte]
      have hden_nat : wordToNat (zeroPadShl (wS + 1) (m + 1 - e_k) (wY + 1) (natToWord (wS + 1) B_k)) =
          2 ^ (m + 1 - e_k) * B_k := by
        rw [wordToNat_zeroPadShl (wS + 1) (m + 1 - e_k) (wY + 1)
          (by dsimp [wS, wY, signTallyWidth, readoutRatWidth, tallyWidth]; omega), hBk_nat]
      refine ⟨by rw [hden_nat]; exact Nat.mul_pos (by positivity) hB, ?_⟩
      unfold ratWordToReal
      rw [hden_nat, intWordToInt_signExtendTo]
      dsimp only [y_k, u_k, avg]
      have hpow_split : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ e_k * (2 : ℝ) ^ (m + 1 - e_k) := by
        rw [← pow_add]; congr 1; omega
      push_cast; rw [one_div, inv_pow]
      have h2m1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ']
      have h2e : (0 : ℝ) < (2 : ℝ) ^ e_k := by positivity
      have h2d : (0 : ℝ) < (2 : ℝ) ^ (m + 1 - e_k) := by positivity
      rw [div_div]
      have hmul : (2 : ℝ) ^ (m + 1 - e_k) * (2 : ℝ) ^ e_k = 2 * (2 : ℝ) ^ m := by
        rw [mul_comm, ← hpow_split, h2m1]
      field_simp [hB_posR.ne', h2m_posR.ne', h2e.ne', h2d.ne']
      calc (intWordToInt cellSum : ℝ) * (2 : ℝ) ^ m * 2
          = (intWordToInt cellSum : ℝ) * ((2 : ℝ) ^ (m + 1 - e_k) * (2 : ℝ) ^ e_k) := by rw [hmul]; ring
        _ = (intWordToInt cellSum : ℝ) * (2 : ℝ) ^ (m + 1 - e_k) * (2 : ℝ) ^ e_k := by ring
  have hyHat_def : out.yHat = (ramRatRoundToDyadic wY p_fp out.yRat).val := by
    dsimp only [out, wY, ramStepReadoutPost, RAMComp.bind_val, RAMComp.pure_val]
  refine ⟨rfl, rfl, hdenSq_pos, hsqRat_real, hyRat_spec.1, hyRat_spec.2, ?_⟩
  rw [hyHat_def, ← hyRat_spec.2]
  exact ramRatRoundToDyadic_spec wY p_fp out.yRat hyRat_spec.1

/-- **Exact Specification of `ramStepReadoutTally`**:
    proves exact `cellSum`, `signSum`, exact rational `sqRat = (2 u_k y_k)^2`, exact rational
    `yRat = y_k`, and `2^(-p_fp)`-accurate dyadic `yHat` for EVERY `B_k ≥ 1`, `m`, `e_k`, `p_fp`! -/
theorem ramStepReadoutTally_spec {B_k m e_k p_fp : ℕ} (hB : 1 ≤ B_k)
    (b : Fin B_k → Bool) (c : Fin B_k → BitWord m) :
    let out := (ramStepReadoutTally B_k m e_k p_fp b c).val
    let u_k : ℝ := (1 / 2 : ℝ) ^ e_k
    let avg : ℝ := ((B_k : ℝ)⁻¹) * ∑ l : Fin B_k,
      (signVal (b l) + cellMidpoint (2 ^ m) ⟨wordToNat (c l), wordToNat_lt (c l)⟩)
    let y_k : ℝ := avg / (2 * u_k)
    (intWordToInt out.cellSum : ℝ) / ((B_k : ℝ) * (2 : ℝ) ^ m) = avg ∧
    (intWordToInt out.signSum : ℝ) = ∑ l : Fin B_k, signVal (b l) ∧
    0 < wordToNat out.sqRat.den ∧
    ratWordToReal out.sqRat = avg ^ 2 ∧
    0 < wordToNat out.yRat.den ∧
    ratWordToReal out.yRat = y_k ∧
    |(intWordToInt out.yHat : ℝ) / (2 : ℝ) ^ p_fp - y_k| ≤ (1 : ℝ) / (2 : ℝ) ^ p_fp := by
  intro out u_k avg y_k
  have hout : out = (ramStepReadoutPost B_k m e_k p_fp
      (ramStepReadoutLoop B_k m b c).val.1 (ramStepReadoutLoop B_k m b c).val.2).val := by
    dsimp only [out, ramStepReadoutTally, RAMComp.bind_val]
  rw [hout]
  have hstep : ∀ (lp : BitWord (tallyWidth B_k m + 1) × BitWord (signTallyWidth B_k + 1)),
      intWordToInt lp.1 = ∑ l : Fin B_k,
        (if b l then (2 * wordToNat (c l) + 1 : ℤ) else (2 * wordToNat (c l) + 1 : ℤ) - (2 ^ (m + 1) : ℤ)) →
      intWordToInt lp.2 = ∑ l : Fin B_k, (if b l then (1 : ℤ) else -1) →
      |intWordToInt lp.1| < (2 ^ tallyWidth B_k m : ℤ) →
      let res := (ramStepReadoutPost B_k m e_k p_fp lp.1 lp.2).val
      (intWordToInt res.cellSum : ℝ) / ((B_k : ℝ) * (2 : ℝ) ^ m) = avg ∧
      (intWordToInt res.signSum : ℝ) = ∑ l : Fin B_k, signVal (b l) ∧
      0 < wordToNat res.sqRat.den ∧
      ratWordToReal res.sqRat = avg ^ 2 ∧
      0 < wordToNat res.yRat.den ∧
      ratWordToReal res.yRat = y_k ∧
      |(intWordToInt res.yHat : ℝ) / (2 : ℝ) ^ p_fp - y_k| ≤ (1 : ℝ) / (2 : ℝ) ^ p_fp := by
    intro lp hcell_eq hsign_eq hcell_abs res
    obtain ⟨hc_id, hs_id, hsq_den, hsq_val, hy_den, hy_val, hy_hat⟩ :=
      ramStepReadoutPost_spec (e_k := e_k) (p_fp := p_fp) hB lp.1 lp.2 hcell_abs
    have h2m_posR : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have havg_eq : (intWordToInt lp.1 : ℝ) / ((B_k : ℝ) * (2 : ℝ) ^ m) = avg := by
      rw [hcell_eq, Int.cast_sum, Finset.sum_div]
      dsimp only [avg]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hshot : ((if b l then (2 * wordToNat (c l) + 1 : ℤ)
          else (2 * wordToNat (c l) + 1 : ℤ) - (2 ^ (m + 1) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ m =
          signVal (b l) + cellMidpoint (2 ^ m) ⟨wordToNat (c l), wordToNat_lt (c l)⟩ := by
        unfold signVal cellMidpoint
        cases b l
        · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; rw [pow_succ']
          field_simp [h2m_posR.ne']; ring
        · simp only [↓reduceIte]; push_cast; field_simp [h2m_posR.ne']; ring
      rw [← hshot]; ring
    have hsign_real : (intWordToInt lp.2 : ℝ) = ∑ l : Fin B_k, signVal (b l) := by
      rw [hsign_eq, Int.cast_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold signVal; cases b l <;> simp
    rw [hc_id, hs_id]
    rw [havg_eq] at hsq_val hy_val hy_hat
    exact ⟨havg_eq, hsign_real, hsq_den, hsq_val, hy_den, hy_val, hy_hat⟩
  obtain ⟨hcell_eq, hsign_eq, hcell_abs⟩ := ramStepReadoutLoop_spec hB b c
  exact hstep (ramStepReadoutLoop B_k m b c).val hcell_eq hsign_eq hcell_abs

/-! ### 3B. Exact-Rational & Safely-Rounded Fixed-Point Abort Cutoffs (`RAMComp`) -/

/-- Exact rational single-coordinate abort test: returns `true` iff `θ_cut < vSq` (via `ramRatCmp` + `ramBNot`). -/
def ramSafeRatAbortCoord (w : ℕ) (vSq θ_cut : RatWord w) : RAMComp Bool :=
  (ramRatCmp w vSq θ_cut).bind fun hle => RAMComp.ramBNot hle

lemma ramSafeRatAbortCoord_totalOps_le (w : ℕ) (vSq θ_cut : RatWord w) :
    (ramSafeRatAbortCoord w vSq θ_cut).cost.totalOps ≤ 80 * (w + 1) ^ 2 + 80 * (w + 1) + 3 := by
  unfold ramSafeRatAbortCoord
  simp only [RAMComp.bind_cost, RAMCost.add_totalOps, ramBNot_totalOps]
  have h1 := ramRatCmp_totalOps_le w vSq θ_cut
  omega

/-- Exact two-sided soundness of `ramSafeRatAbortCoord` whenever `θ_exact ≤ θ_cut ≤ θ_exact + δ_thr`. -/
theorem ramSafeRatAbortCoord_spec {w : ℕ} (vSq θ_cut : RatWord w)
    (hv_den : 0 < wordToNat vSq.den) (hθ_den : 0 < wordToNat θ_cut.den)
    {θ_exact δ_thr : ℝ}
    (hθ_lo : θ_exact ≤ ratWordToReal θ_cut)
    (hθ_hi : ratWordToReal θ_cut ≤ θ_exact + δ_thr) :
    ((ramSafeRatAbortCoord w vSq θ_cut).val = true → θ_exact < ratWordToReal vSq) ∧
    ((ramSafeRatAbortCoord w vSq θ_cut).val = false → ratWordToReal vSq ≤ θ_exact + δ_thr) := by
  have hval : (ramSafeRatAbortCoord w vSq θ_cut).val =
      decide (ratWordToReal θ_cut < ratWordToReal vSq) := by
    unfold ramSafeRatAbortCoord
    simp only [RAMComp.bind_val, ramBNot_val, ramRatCmp_val w vSq θ_cut hv_den hθ_den]
    by_cases h : ratWordToReal θ_cut < ratWordToReal vSq
    · rw [decide_eq_false (not_le.mpr h), decide_eq_true h]; rfl
    · rw [decide_eq_true (not_lt.mp h), decide_eq_false h]; rfl
  rw [hval]
  constructor
  · intro ht; exact lt_of_le_of_lt hθ_lo (of_decide_eq_true ht)
  · intro hf; exact (not_lt.mp (of_decide_eq_false hf)).trans hθ_hi

/-- Full-step `M`-observable exact-rational abort test in `RAMComp` (linear in `M`). -/
def ramSafeRatAbortStep (M w : ℕ) (vSq : Fin M → RatWord w) (θ_cut : RatWord w) : RAMComp Bool :=
  let addrM := Nat.clog 2 (max 2 M)
  RAMComp.iter M false fun i acc =>
    (RAMComp.ramReadFin addrM (2 * w) vSq i).bind fun vi =>
    (ramSafeRatAbortCoord w vi θ_cut).bind fun ex =>
      RAMComp.ramBOr acc ex

lemma ramSafeRatAbortStep_totalOps_le (M w : ℕ) (vSq : Fin M → RatWord w) (θ_cut : RatWord w) :
    (ramSafeRatAbortStep M w vSq θ_cut).cost.totalOps ≤
      M * (80 * (w + 1) ^ 2 + 80 * (w + 1) + max 1 (Nat.clog 2 (max 2 M) + 2 * w) + 4) := by
  unfold ramSafeRatAbortStep
  refine RAMComp.iter_totalOps_le M false _ _ fun i acc => ?_
  simp only [RAMComp.bind_cost, RAMCost.add_totalOps, RAMComp.ramReadFin, RAMCost.oneRead_totalOps, ramBOr_totalOps]
  have h1 := ramSafeRatAbortCoord_totalOps_le w (vSq i) θ_cut
  omega

theorem ramSafeRatAbortStep_spec {M w : ℕ} (vSq : Fin M → RatWord w) (θ_cut : RatWord w)
    (hv_den : ∀ i, 0 < wordToNat (vSq i).den) (hθ_den : 0 < wordToNat θ_cut.den)
    {θ_exact δ_thr : ℝ}
    (hθ_lo : θ_exact ≤ ratWordToReal θ_cut)
    (hθ_hi : ratWordToReal θ_cut ≤ θ_exact + δ_thr) :
    ((ramSafeRatAbortStep M w vSq θ_cut).val = true → ∃ i : Fin M, θ_exact < ratWordToReal (vSq i)) ∧
    ((ramSafeRatAbortStep M w vSq θ_cut).val = false → ∀ i : Fin M, ratWordToReal (vSq i) ≤ θ_exact + δ_thr) := by
  let stepAb : Fin M → Bool → RAMComp Bool := fun i acc =>
    (RAMComp.ramReadFin (Nat.clog 2 (max 2 M)) (2 * w) vSq i).bind fun vi =>
    (ramSafeRatAbortCoord w vi θ_cut).bind fun ex =>
      RAMComp.ramBOr acc ex
  have hiter : ∀ (k : ℕ) (hk : k ≤ M),
      (RAMComp.iter k false (fun i => stepAb ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).val = true ↔
      ∃ i : Fin k, (ramSafeRatAbortCoord w (vSq ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) θ_cut).val = true := by
    intro k
    induction k with
    | zero => intro _; simp [RAMComp.iter]
    | succ k ih =>
        intro hk
        change ((RAMComp.iter k false (fun i => stepAb ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩)).val ||
            (ramSafeRatAbortCoord w (vSq ⟨k, hk⟩) θ_cut).val) = true ↔ _
        rw [Bool.or_eq_true, ih (Nat.le_of_succ_le hk)]
        constructor
        · rintro (⟨i, hi⟩ | hlast)
          · exact ⟨i.castSucc, hi⟩
          · exact ⟨Fin.last k, hlast⟩
        · rintro ⟨i, hi⟩
          revert hi
          refine Fin.lastCases ?_ ?_ i
          · exact fun h => Or.inr h
          · exact fun j hj => Or.inl ⟨j, hj⟩
  have hiff : (ramSafeRatAbortStep M w vSq θ_cut).val = true ↔
      ∃ i : Fin M, (ramSafeRatAbortCoord w (vSq i) θ_cut).val = true := hiter M le_rfl
  constructor
  · intro ht
    rcases hiff.mp ht with ⟨i, hi⟩
    exact ⟨i, (ramSafeRatAbortCoord_spec (vSq i) θ_cut (hv_den i) hθ_den hθ_lo hθ_hi).1 hi⟩
  · intro hf i
    have hnot : (ramSafeRatAbortCoord w (vSq i) θ_cut).val = false := by
      cases hc : (ramSafeRatAbortCoord w (vSq i) θ_cut).val
      · rfl
      · exfalso; have := hiff.mpr ⟨i, hc⟩; rw [hf] at this; exact Bool.noConfusion this
    exact (ramSafeRatAbortCoord_spec (vSq i) θ_cut (hv_den i) hθ_den hθ_lo hθ_hi).2 hnot

/-- **Safely-Rounded Fixed-Point Abort Cutoff Decision (`ramSafeRoundedAbortDecision`)**:
    Given a `w`-bit signed fixed-point rounded observation `v_hat` (within `±1 ULP = ±2^(-s_ab)` of
    `v_exact`) and a shifted safe cutoff word `θ_cut_word` representing
    `θ_cut ∈ [θ_exact + 2^(-s_ab), θ_exact + 2 * 2^(-s_ab)]`, outputs `true` iff `θ_cut_word < v_hat`
    via `RAMComp.ramIntCmp` + `RAMComp.ramBNot` (`≤ 8 * w + 3` bit ops!). -/
def ramSafeRoundedAbortDecision (w : ℕ) (v_hat θ_cut_word : BitWord w) : RAMComp Bool :=
  (RAMComp.ramIntCmp w v_hat θ_cut_word).bind fun hle => RAMComp.ramBNot hle

lemma ramSafeRoundedAbortDecision_totalOps_le (w : ℕ) (v_hat θ_cut_word : BitWord w) :
    (ramSafeRoundedAbortDecision w v_hat θ_cut_word).cost.totalOps ≤ 8 * w + 3 := by
  unfold ramSafeRoundedAbortDecision
  simp only [RAMComp.bind_cost, RAMCost.add_totalOps, ramBNot_totalOps]
  have h1 := ramIntCmp_totalOps_le w v_hat θ_cut_word
  omega

/-- **Two-Sided Soundness of `ramSafeRoundedAbortDecision`**:
    Even when rounding error `±2^(-s_ab)` flips the rounded comparison across the cutoff,
    BOTH outcomes preserve their exact mathematical guarantees:
    - `val = true → θ_exact < v_exact` (STRICT abort soundness: NEVER falsely aborts below `θ_exact`!),
    - `val = false → v_exact ≤ θ_exact + 3 / 2^s_ab` (tight continue soundness: ALWAYS bounds LCU scale!),
    - `v_exact ≤ θ_exact → val = false`,
    - `θ_exact + 3 / 2^s_ab < v_exact → val = true`. -/
theorem ramSafeRoundedAbortDecision_spec {w s_ab : ℕ} (v_hat θ_cut_word : BitWord w)
    {v_exact θ_exact : ℝ}
    (hv_err : |(intWordToInt v_hat : ℝ) / (2 : ℝ) ^ s_ab - v_exact| ≤ (1 : ℝ) / (2 : ℝ) ^ s_ab)
    (hθ_lo : θ_exact + (1 : ℝ) / (2 : ℝ) ^ s_ab ≤ (intWordToInt θ_cut_word : ℝ) / (2 : ℝ) ^ s_ab)
    (hθ_hi : (intWordToInt θ_cut_word : ℝ) / (2 : ℝ) ^ s_ab ≤ θ_exact + (2 : ℝ) / (2 : ℝ) ^ s_ab) :
    ((ramSafeRoundedAbortDecision w v_hat θ_cut_word).val = true → θ_exact < v_exact) ∧
    ((ramSafeRoundedAbortDecision w v_hat θ_cut_word).val = false →
      v_exact ≤ θ_exact + (3 : ℝ) / (2 : ℝ) ^ s_ab) ∧
    (v_exact ≤ θ_exact → (ramSafeRoundedAbortDecision w v_hat θ_cut_word).val = false) ∧
    (θ_exact + (3 : ℝ) / (2 : ℝ) ^ s_ab < v_exact →
      (ramSafeRoundedAbortDecision w v_hat θ_cut_word).val = true) := by
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s_ab := by positivity
  have hval : (ramSafeRoundedAbortDecision w v_hat θ_cut_word).val =
      decide (intWordToInt θ_cut_word < intWordToInt v_hat) := by
    unfold ramSafeRoundedAbortDecision
    simp only [RAMComp.bind_val, ramBNot_val, ramIntCmp_val]
    by_cases h : intWordToInt θ_cut_word < intWordToInt v_hat
    · rw [decide_eq_false (not_le.mpr h), decide_eq_true h]; rfl
    · rw [decide_eq_true (not_lt.mp h), decide_eq_false h]; rfl
  have habs := abs_le.mp hv_err
  have h1 : (ramSafeRoundedAbortDecision w v_hat θ_cut_word).val = true → θ_exact < v_exact := by
    rw [hval]; intro ht
    have hlt : (intWordToInt θ_cut_word : ℝ) < (intWordToInt v_hat : ℝ) := by
      exact_mod_cast of_decide_eq_true ht
    have hdiv : (intWordToInt θ_cut_word : ℝ) / (2 : ℝ) ^ s_ab < (intWordToInt v_hat : ℝ) / (2 : ℝ) ^ s_ab :=
      div_lt_div_of_pos_right hlt h2s
    linarith
  have h2 : (ramSafeRoundedAbortDecision w v_hat θ_cut_word).val = false →
      v_exact ≤ θ_exact + (3 : ℝ) / (2 : ℝ) ^ s_ab := by
    rw [hval]; intro hf
    have hle : (intWordToInt v_hat : ℝ) ≤ (intWordToInt θ_cut_word : ℝ) := by
      exact_mod_cast not_lt.mp (of_decide_eq_false hf)
    have hdiv : (intWordToInt v_hat : ℝ) / (2 : ℝ) ^ s_ab ≤ (intWordToInt θ_cut_word : ℝ) / (2 : ℝ) ^ s_ab :=
      div_le_div_of_nonneg_right hle h2s.le
    have h3 : (1 : ℝ) / (2 : ℝ) ^ s_ab + (2 : ℝ) / (2 : ℝ) ^ s_ab = (3 : ℝ) / (2 : ℝ) ^ s_ab := by ring
    linarith
  refine ⟨h1, h2, ?_, ?_⟩
  · intro hvle
    cases hd : (ramSafeRoundedAbortDecision w v_hat θ_cut_word).val
    · rfl
    · exfalso; linarith [h1 hd]
  · intro hvgt
    cases hd : (ramSafeRoundedAbortDecision w v_hat θ_cut_word).val
    · exfalso; linarith [h2 hd]
    · rfl

/-- **Concrete Acceptance Check: Varying a Rounding Decision Just Above & Just Below the Abort Threshold**:
    Uses non-dyadic odd-denominator exact threshold `θ_exact = 1 / 3` at `s_ab = 16` (`w = 24`),
    with safe cutoff word `θ_cut = 21847 / 65536 ∈ [1/3 + 2^(-16), 1/3 + 2·2^(-16)]`:
    1. **Just below `θ_exact`**: `v_below = 21845 / 65536 < 1/3` (even with worst-case +1 ULP rounding
       `v_hat = 21846`) ALWAYS continues (`false`) and satisfies `v_below ≤ 1/3 + 3/65536`.
    2. **At the rounding boundary (`v_mid = 21847 / 65536`)**: TWO valid `2^(-16)`-accurate roundings
       `v_hat_lo = 21847` (just at/below cutoff) and `v_hat_hi = 21848` (+1 ULP just above cutoff)
       produce **opposite** decisions (`false` vs `true`) on the **exact same `v_mid`**, AND BOTH
       outcomes preserve their exact mathematical guarantees (`false → v_mid ≤ 1/3 + 3/65536` AND
       `true → 1/3 < v_mid`)!
    3. **Just above `θ_exact + 3/65536`**: `v_above = 21849 / 65536 > 1/3 + 3/65536` (even with
       worst-case -1 ULP rounding `v_hat = 21848`) ALWAYS aborts (`true`) and satisfies `1/3 < v_above`. -/
theorem regression_abort_threshold_boundary :
    let θ_exact : ℝ := 1 / 3
    let θ_cut_word : BitWord 24 := natToWord 24 21847
    let v_below : ℝ := 21845 / 65536
    let v_mid : ℝ := 21847 / 65536
    let v_above : ℝ := 21849 / 65536
    let v_hat_below : BitWord 24 := natToWord 24 21846
    let v_hat_mid_lo : BitWord 24 := natToWord 24 21847
    let v_hat_mid_hi : BitWord 24 := natToWord 24 21848
    let v_hat_above : BitWord 24 := natToWord 24 21848
    -- (1) Below threshold: guaranteed continue
    (v_below < θ_exact ∧
      (ramSafeRoundedAbortDecision 24 v_hat_below θ_cut_word).val = false ∧
      v_below ≤ θ_exact + 3 / (2 : ℝ) ^ (16 : ℕ)) ∧
    -- (2) Same `v_mid` with rounding just below vs just above cutoff flips decision while preserving BOTH guarantees:
    (|(intWordToInt v_hat_mid_lo : ℝ) / (2 : ℝ) ^ (16 : ℕ) - v_mid| ≤ 1 / (2 : ℝ) ^ (16 : ℕ) ∧
      |(intWordToInt v_hat_mid_hi : ℝ) / (2 : ℝ) ^ (16 : ℕ) - v_mid| ≤ 1 / (2 : ℝ) ^ (16 : ℕ) ∧
      (ramSafeRoundedAbortDecision 24 v_hat_mid_lo θ_cut_word).val = false ∧
      v_mid ≤ θ_exact + 3 / (2 : ℝ) ^ (16 : ℕ) ∧
      (ramSafeRoundedAbortDecision 24 v_hat_mid_hi θ_cut_word).val = true ∧
      θ_exact < v_mid) ∧
    -- (3) Above buffer: guaranteed abort, and all decisions cost `≤ 195` total Word-RAM ops
    (θ_exact + 3 / (2 : ℝ) ^ (16 : ℕ) < v_above ∧
      (ramSafeRoundedAbortDecision 24 v_hat_above θ_cut_word).val = true ∧
      θ_exact < v_above ∧
      (ramSafeRoundedAbortDecision 24 v_hat_mid_hi θ_cut_word).cost.totalOps ≤ 195) := by
  intro θ_exact θ_cut_word v_below v_mid v_above v_hat_below v_hat_mid_lo v_hat_mid_hi v_hat_above
  have h24 : ∀ n : ℕ, n < 2 ^ 23 → intWordToInt (natToWord 24 n) = (n : ℤ) := fun n hn =>
    intWordToInt_natToWord_of_lt (w := 23) hn
  have hθ_int : intWordToInt θ_cut_word = 21847 := h24 21847 (by norm_num)
  have hbel_int : intWordToInt v_hat_below = 21846 := h24 21846 (by norm_num)
  have hml_int : intWordToInt v_hat_mid_lo = 21847 := h24 21847 (by norm_num)
  have hmh_int : intWordToInt v_hat_mid_hi = 21848 := h24 21848 (by norm_num)
  have hθ_lo : θ_exact + 1 / (2 : ℝ) ^ (16 : ℕ) ≤ (intWordToInt θ_cut_word : ℝ) / (2 : ℝ) ^ (16 : ℕ) := by
    rw [hθ_int]; dsimp only [θ_exact]; norm_num
  have hθ_hi : (intWordToInt θ_cut_word : ℝ) / (2 : ℝ) ^ (16 : ℕ) ≤ θ_exact + 2 / (2 : ℝ) ^ (16 : ℕ) := by
    rw [hθ_int]; dsimp only [θ_exact]; norm_num
  have herr_bel : |(intWordToInt v_hat_below : ℝ) / (2 : ℝ) ^ (16 : ℕ) - v_below| ≤ 1 / (2 : ℝ) ^ (16 : ℕ) := by
    rw [hbel_int]; dsimp only [v_below]; norm_num
  have herr_ml : |(intWordToInt v_hat_mid_lo : ℝ) / (2 : ℝ) ^ (16 : ℕ) - v_mid| ≤ 1 / (2 : ℝ) ^ (16 : ℕ) := by
    rw [hml_int]; dsimp only [v_mid]; norm_num
  have herr_mh : |(intWordToInt v_hat_mid_hi : ℝ) / (2 : ℝ) ^ (16 : ℕ) - v_mid| ≤ 1 / (2 : ℝ) ^ (16 : ℕ) := by
    rw [hmh_int]; dsimp only [v_mid]; norm_num
  have herr_ab : |(intWordToInt v_hat_above : ℝ) / (2 : ℝ) ^ (16 : ℕ) - v_above| ≤ 1 / (2 : ℝ) ^ (16 : ℕ) := by
    rw [hmh_int]; dsimp only [v_above]; norm_num
  have hsp_bel := ramSafeRoundedAbortDecision_spec v_hat_below θ_cut_word herr_bel hθ_lo hθ_hi
  have hsp_ml := ramSafeRoundedAbortDecision_spec v_hat_mid_lo θ_cut_word herr_ml hθ_lo hθ_hi
  have hsp_mh := ramSafeRoundedAbortDecision_spec v_hat_mid_hi θ_cut_word herr_mh hθ_lo hθ_hi
  have hsp_ab := ramSafeRoundedAbortDecision_spec v_hat_above θ_cut_word herr_ab hθ_lo hθ_hi
  have hml_val : (ramSafeRoundedAbortDecision 24 v_hat_mid_lo θ_cut_word).val = false := by
    unfold ramSafeRoundedAbortDecision
    simp only [RAMComp.bind_val, ramBNot_val, ramIntCmp_val, hml_int, hθ_int]
    rfl
  have hmh_val : (ramSafeRoundedAbortDecision 24 v_hat_mid_hi θ_cut_word).val = true := by
    unfold ramSafeRoundedAbortDecision
    simp only [RAMComp.bind_val, ramBNot_val, ramIntCmp_val, hmh_int, hθ_int]
    rfl
  have hbel_lt : v_below < θ_exact := by dsimp only [v_below, θ_exact]; norm_num
  have hab_gt : θ_exact + 3 / (2 : ℝ) ^ (16 : ℕ) < v_above := by dsimp only [v_above, θ_exact]; norm_num
  have hbel_false : (ramSafeRoundedAbortDecision 24 v_hat_below θ_cut_word).val = false :=
    hsp_bel.2.2.1 hbel_lt.le
  have hab_true : (ramSafeRoundedAbortDecision 24 v_hat_above θ_cut_word).val = true :=
    hsp_ab.2.2.2 hab_gt
  refine ⟨⟨hbel_lt, hbel_false, hsp_bel.2.1 hbel_false⟩,
    ⟨herr_ml, herr_mh, hml_val, hsp_ml.2.1 hml_val, hmh_val, hsp_mh.1 hmh_val⟩,
    ⟨hab_gt, hab_true, hsp_ab.1 hab_true, ramSafeRoundedAbortDecision_totalOps_le 24 v_hat_mid_hi θ_cut_word⟩⟩

end ReadoutAndSafeAbort

/-! ## Section 4: Incremental O(1)-Per-Step Word-RAM Fresh Feedback Controller (`RAMComp`) -/

section IncrementalFreshController

private lemma ramBXor_val (x y : Bool) : (RAMComp.ramBXor x y).val = xor x y := rfl
private lemma ramBXor_totalOps (x y : Bool) : (RAMComp.ramBXor x y).cost.totalOps = 1 := rfl

/-- Zero-gate structural signed word resize (`signExtendTo` if growing, `truncSigned` if shrinking). -/
def resizeSigned (w₁ w₂ : ℕ) (x : BitWord (w₁ + 1)) : BitWord (w₂ + 1) :=
  if h : w₁ ≤ w₂ then signExtendTo h x else truncSigned (by omega) x

lemma intWordToInt_resizeSigned (w₁ w₂ : ℕ) (x : BitWord (w₁ + 1))
    (hlo : -(2 ^ w₂ : ℤ) ≤ intWordToInt x) (hhi : intWordToInt x < (2 ^ w₂ : ℤ)) :
    intWordToInt (resizeSigned w₁ w₂ x) = intWordToInt x := by
  unfold resizeSigned
  split_ifs with h
  · exact intWordToInt_signExtendTo h x
  · exact intWordToInt_truncSigned (by omega) x hlo hhi

/-- Bit-width of the two live `2^(2*p_fp)`-scaled signed accumulators `accCur, accNext`
    (strictly `O(log(r + s) + e_max + p_fp)`, independent of total step count `T = g * s`). -/
def freshAccWidth (r s e_max p_fp : ℕ) : ℕ :=
  Nat.clog 2 (4 * r + 4 * s + 1) + e_max + 2 * p_fp + 6

/-- Bit-width of the `2^p_fp`-scaled prediction output `cHatHat` (after 0-gate `ramArithShr` by `2*p_fp`). -/
def freshPredWidth (r s e_max p_fp : ℕ) : ℕ :=
  max (rotGeomWidth r s + 2) (Nat.clog 2 (4 * r + 4 * s + 1) + e_max + p_fp + 10)

/-- Bit-width of the intermediate product `alphaHat * accCur + betaHat * accNext`
    (`freshPredWidth + 2 * p_fp` definitionally so `ramArithShr` needs zero width casts). -/
def freshMulWidth (r s e_max p_fp : ℕ) : ℕ :=
  freshPredWidth r s e_max p_fp + 2 * p_fp

/-- Bit-width of the final-turn `2^p_fp`-scaled sign accumulator `hAcc`. -/
def freshHAccWidth (s B p_fp : ℕ) : ℕ :=
  Nat.clog 2 (2 * s * B + 1) + p_fp + 4

/-- Bit-width of the exact final rational estimator `hHatRat` in `ramFreshCtrlFinalize`. -/
def freshHFinWidth (r s B aStar p_fp : ℕ) : ℕ :=
  freshHAccWidth s B p_fp + Nat.clog 2 (4 * r + 1) + aStar + 4

/-- Single-step shot readout record for `M` observables, each having `B_k` shots `(Bool, BitWord m_k)`. -/
structure FreshStepShots (M B_k m_k : ℕ) where
  b : Fin M → Fin B_k → Bool
  c : Fin M → Fin B_k → BitWord m_k

/-- Live streaming state of the O(1)-per-step Word-RAM Fresh Feedback Controller:
    ONLY TWO live accumulators `(accCur, accNext)` per observable, plus final-turn `hAcc` and `aborted`! -/
structure FreshCtrlState (M wAcc wH : ℕ) where
  accCur  : Fin M → BitWord (wAcc + 1)
  accNext : Fin M → BitWord (wAcc + 1)
  hAcc    : Fin M → BitWord (wH + 1)
  aborted : Bool

/-- Output of `ramFreshCtrlPredict` at step `j ≥ 1`: step geometry coeffs, shifted accumulators,
    and `p_fp`-bit rounded prediction `cHatHat i` for all `i : Fin M`. -/
structure FreshStepPredictOut (r s M e_max p_fp : ℕ) where
  coeffs  : RotStepCoeffsOut (rotGeomWidth r s) p_fp
  curArr  : Fin M → BitWord (freshAccWidth r s e_max p_fp + 1)
  nextArr : Fin M → BitWord (freshAccWidth r s e_max p_fp + 1)
  cHatHat : Fin M → BitWord (freshPredWidth r s e_max p_fp + 1)

/-- Output of `ramFreshCtrlFinalize`: exact final rational `hHatRat`, `p_out`-bit rounded `hHatHat`,
    and exact peeling sign update `nextSigns : PeelingSigns M`. -/
structure FreshCtrlFinalizeOut (r s M B aStar p_fp p_out : ℕ) where
  hHatRat   : Fin M → RatWord (freshHFinWidth r s B aStar p_fp + 1)
  hHatHat   : Fin M → BitWord (freshHFinWidth r s B aStar p_fp + p_out + 2)
  nextSigns : PeelingSigns M

/-- Exact real step average `((B_k)⁻¹) * ∑ l, (signVal + cellMidpoint)` of `shots` at coord `i`. -/
noncomputable def stepAvgOfShots {M B_k m_k : ℕ} (shots : FreshStepShots M B_k m_k) (i : Fin M) : ℝ :=
  ((B_k : ℝ)⁻¹) * ∑ l : Fin B_k,
    (signVal (shots.b i l) + cellMidpoint (2 ^ m_k) ⟨wordToNat (shots.c i l), wordToNat_lt (shots.c i l)⟩)

/-- Exact real step readout `y_k = avg / (2 * (1/2)^e_k)` of `shots` at coord `i`. -/
noncomputable def stepYOfShots {M B_k m_k : ℕ} (e_k : ℕ) (shots : FreshStepShots M B_k m_k) (i : Fin M) : ℝ :=
  stepAvgOfShots shots i / (2 * (1 / 2 : ℝ) ^ e_k)

/-- Exact real sign sum `∑ l, signVal (shots.b i l)` at coord `i`. -/
noncomputable def stepSignSumOfShots {M B_k m_k : ℕ} (shots : FreshStepShots M B_k m_k) (i : Fin M) : ℝ :=
  ∑ l : Fin B_k, signVal (shots.b i l)

private lemma abs_stepAvgOfShots_le_two {M B_k m_k : ℕ} (hB : 1 ≤ B_k)
    (shots : FreshStepShots M B_k m_k) (i : Fin M) :
    |stepAvgOfShots shots i| ≤ 2 := by
  unfold stepAvgOfShots
  have hBpos : (0 : ℝ) < (B_k : ℝ) := Nat.cast_pos.mpr hB
  rw [abs_mul, abs_of_pos (inv_pos.mpr hBpos), inv_mul_le_iff₀ hBpos]
  calc |∑ l : Fin B_k, (signVal (shots.b i l) +
          cellMidpoint (2 ^ m_k) ⟨wordToNat (shots.c i l), wordToNat_lt (shots.c i l)⟩)|
      ≤ ∑ l : Fin B_k, |signVal (shots.b i l) +
          cellMidpoint (2 ^ m_k) ⟨wordToNat (shots.c i l), wordToNat_lt (shots.c i l)⟩| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin B_k, (2 : ℝ) := Finset.sum_le_sum fun l _ => by
        have hc := cellMidpoint_mem_Icc (by positivity : 0 < 2 ^ m_k)
          ⟨wordToNat (shots.c i l), wordToNat_lt (shots.c i l)⟩
        have hs : |signVal (shots.b i l)| = 1 := by unfold signVal; cases shots.b i l <;> norm_num
        have hc_abs : |cellMidpoint (2 ^ m_k) ⟨wordToNat (shots.c i l), wordToNat_lt (shots.c i l)⟩| ≤ 1 := by
          rw [abs_le]; exact ⟨hc.1, hc.2⟩
        linarith only [abs_add_le (signVal (shots.b i l))
          (cellMidpoint (2 ^ m_k) ⟨wordToNat (shots.c i l), wordToNat_lt (shots.c i l)⟩), hs, hc_abs]
    _ = (B_k : ℝ) * 2 := by simp [Finset.sum_const]

private lemma abs_stepYOfShots_le {M B_k m_k e_k e_max : ℕ} (hB : 1 ≤ B_k) (he : e_k ≤ e_max)
    (shots : FreshStepShots M B_k m_k) (i : Fin M) :
    |stepYOfShots e_k shots i| ≤ (2 : ℝ) ^ e_max := by
  unfold stepYOfShots
  have havg := abs_stepAvgOfShots_le_two hB shots i
  have h2e : (0 : ℝ) < (2 : ℝ) ^ e_k := by positivity
  have hrew : stepAvgOfShots shots i / (2 * (1 / 2 : ℝ) ^ e_k) =
      stepAvgOfShots shots i * (2 : ℝ) ^ e_k / 2 := by
    rw [one_div, inv_pow]; field_simp [h2e.ne']
  rw [hrew, abs_div, abs_mul, abs_of_pos h2e, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpow : (2 : ℝ) ^ e_k ≤ (2 : ℝ) ^ e_max := pow_le_pow_right₀ (by norm_num) he
  have h1 : |stepAvgOfShots shots i| * (2 : ℝ) ^ e_k / 2 ≤ 2 * (2 : ℝ) ^ e_k / 2 := by
    nlinarith only [havg, h2e]
  linarith only [h1, hpow]

private lemma rotp_coord_abs_lt_one {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (j : Fin (g * rotStep r γ + 1)) (hj : 0 < j.val) (c : Fin (g + 1)) :
    |rotp r g γ j c| < 1 := by
  have hgeom := rotp_step_geom hg hgr hγ0 hγ1 j hj
  have hle_l1 : |rotp r g γ j c| ≤ vecL1 (rotp r g γ j) :=
    Finset.single_le_sum (f := fun c' => |rotp r g γ j c'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
  have hnsq : 0 ≤ vecNormSq (rotp r g γ j) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw_le : pathWeight (rotp r g γ) j ≤ γ / 16 := hgeom.2.2.2.2.2.1
  linarith only [hle_l1, hgeom.1, hnsq, hw_le, hγ1]

/-- Helper: integer magnitude bound `|intWordToInt x| ≤ (B + 1) * 2^p_fp` from real approximation. -/
private lemma intWordToInt_abs_le_of_approx {w p_fp : ℕ} (x : BitWord (w + 1)) {v : ℝ} {B : ℕ}
    (hv : |v| ≤ (B : ℝ))
    (herr : |(intWordToInt x : ℝ) / (2 : ℝ) ^ p_fp - v| ≤ (1 : ℝ) / (2 : ℝ) ^ p_fp) :
    |intWordToInt x| ≤ ((B : ℤ) + 1) * (2 ^ p_fp : ℤ) := by
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p_fp := by positivity
  have h1 : |(intWordToInt x : ℝ) / (2 : ℝ) ^ p_fp| ≤ (B : ℝ) + (1 : ℝ) / (2 : ℝ) ^ p_fp := by
    have htri := abs_sub_abs_le_abs_sub ((intWordToInt x : ℝ) / (2 : ℝ) ^ p_fp) v
    linarith only [htri, hv, herr]
  rw [abs_div, abs_of_pos h2p, div_le_iff₀ h2p] at h1
  have h1' : |(intWordToInt x : ℝ)| ≤ ((B : ℝ) + 1) * (2 : ℝ) ^ p_fp := by
    have hmul : ((B : ℝ) + (1 : ℝ) / (2 : ℝ) ^ p_fp) * (2 : ℝ) ^ p_fp = (B : ℝ) * (2 : ℝ) ^ p_fp + 1 := by
      field_simp [h2p.ne']
    have h2p1 : (1 : ℝ) ≤ (2 : ℝ) ^ p_fp := one_le_pow₀ (by norm_num)
    linarith only [h1, hmul, h2p1]
  have hcast : ((|intWordToInt x| : ℤ) : ℝ) ≤ ((((B : ℤ) + 1) * (2 ^ p_fp : ℤ) : ℤ) : ℝ) := by
    push_cast; exact h1'
  exact_mod_cast hcast

/-! ### 4A. Computable Step-0 Initializer (`ramFreshCtrlInit`) -/

/-- Step-0 single-observable accumulator initializer: `accCur i = (4 * r * 2^p_fp) * yHat_0 i`. -/
def ramFreshCtrlInitCoord (r s B0 m0 e0 e_max p_fp : ℕ)
    (tally : StepReadoutTallyOut B0 m0 e0 p_fp) :
    RAMComp (BitWord (freshAccWidth r s e_max p_fp + 1)) :=
  let wAcc := freshAccWidth r s e_max p_fp
  let w4r := Nat.clog 2 (4 * r + 1) + 2
  let w4rPow : BitWord (wAcc + 1) := zeroPadShl w4r p_fp (wAcc + 1) (natToWord w4r (4 * r))
  let yExt : BitWord (wAcc + 1) := resizeSigned (readoutRatWidth B0 m0 e0 + p_fp + 1) wAcc tally.yHat
  ramIntMulTrunc wAcc w4rPow yExt

/-- **100% Computable Word-RAM Step-0 Controller Initializer (`ramFreshCtrlInit`)**:
    tallies all `M` observables' step-0 shots, checks exact rational abort threshold `θ_cut0`,
    and initializes `accCur i = 4 * r * 2^p_fp * yHat_0 i`, `accNext = 0`, `hAcc = 0`. -/
def ramFreshCtrlInit (r s M B0 B m0 e0 e_max p_fp : ℕ)
    (shots0 : FreshStepShots M B0 m0) (θ_cut0 : RatWord (sqRatWidth B0 m0 + 1)) :
    RAMComp (FreshCtrlState M (freshAccWidth r s e_max p_fp) (freshHAccWidth s B p_fp)) :=
  let addrM := Nat.clog 2 (max 2 M)
  let wAcc := freshAccWidth r s e_max p_fp
  let wH := freshHAccWidth s B p_fp
  let wTallyOut := tallyWidth B0 m0 + signTallyWidth B0 + 2 * sqRatWidth B0 m0 +
    3 * readoutRatWidth B0 m0 e0 + p_fp + 8
  (RAMComp.buildArray M addrM wTallyOut fun i =>
    ramStepReadoutTally B0 m0 e0 p_fp (shots0.b i) (shots0.c i)).bind fun tallies =>
  (ramSafeRatAbortStep M (sqRatWidth B0 m0 + 1) (fun i => (tallies i).sqRat) θ_cut0).bind fun ab0 =>
  (RAMComp.buildArray M addrM (wAcc + 1) fun i =>
    (RAMComp.ramReadFin addrM wTallyOut tallies i).bind fun ti =>
      ramFreshCtrlInitCoord r s B0 m0 e0 e_max p_fp ti).bind fun accCur =>
  (RAMComp.buildArray M addrM (wAcc + 1) fun _ => RAMComp.pure (zeroWord (wAcc + 1))).bind fun accNext =>
  (RAMComp.buildArray M addrM (wH + 1) fun _ => RAMComp.pure (zeroWord (wH + 1))).bind fun hAcc =>
    RAMComp.pure ⟨accCur, accNext, hAcc, ab0⟩

/-! ### 4B. Computable O(1)-in-T Per-Step Predictor (`ramFreshCtrlPredict`) -/

/-- Single-observable O(1)-in-`T` predictor: computes `ramArithShr (2*p_fp) (alphaHat * cur + betaHat * next)`. -/
def ramFreshCtrlPredictCoord (r s M e_max p_fp : ℕ)
    (alphaHat betaHat : BitWord (rotGeomWidth r s + p_fp + 2))
    (curArr nextArr : Fin M → BitWord (freshAccWidth r s e_max p_fp + 1))
    (i : Fin M) : RAMComp (BitWord (freshPredWidth r s e_max p_fp + 1)) :=
  let addrM := Nat.clog 2 (max 2 M)
  let wAcc := freshAccWidth r s e_max p_fp
  let wPred := freshPredWidth r s e_max p_fp
  let wMul := freshMulWidth r s e_max p_fp
  let alphaExt : BitWord (wMul + 1) :=
    signExtendTo (show rotGeomWidth r s + p_fp + 1 ≤ wMul by
      dsimp only [wMul, freshMulWidth, freshPredWidth]; omega) alphaHat
  let betaExt : BitWord (wMul + 1) :=
    signExtendTo (show rotGeomWidth r s + p_fp + 1 ≤ wMul by
      dsimp only [wMul, freshMulWidth, freshPredWidth]; omega) betaHat
  (RAMComp.ramReadFin addrM (wAcc + 1) curArr i).bind fun curW =>
  (RAMComp.ramReadFin addrM (wAcc + 1) nextArr i).bind fun nextW =>
    let curExt : BitWord (wMul + 1) :=
      signExtendTo (show wAcc ≤ wMul by
        dsimp only [wAcc, wMul, freshAccWidth, freshMulWidth, freshPredWidth]; omega) curW
    let nextExt : BitWord (wMul + 1) :=
      signExtendTo (show wAcc ≤ wMul by
        dsimp only [wAcc, wMul, freshAccWidth, freshMulWidth, freshPredWidth]; omega) nextW
    (ramIntMulTrunc wMul alphaExt curExt).bind fun t1 =>
    (ramIntMulTrunc wMul betaExt nextExt).bind fun t2 =>
    (ramIntAddTrunc wMul t1 t2).bind fun prodSum =>
      RAMComp.pure (ramArithShr wPred (2 * p_fp) prodSum)

/-- **100% Computable O(1)-in-`T` Word-RAM Per-Step Predictor (`ramFreshCtrlPredict`)**:
    shifts `(curArr, nextArr) ← (accNext, 0)` on turn boundaries (`t > 0 ∧ t % s = 0`),
    evaluates `ramRotStepCoeffs r s p_fp (t / s) (t % s + 1)` ONCE, and predicts `cHatHat i`
    for all `i : Fin M` using ONLY the two live accumulators! -/
def ramFreshCtrlPredict (r s M B e_max p_fp : ℕ)
    (t : ℕ) (st : FreshCtrlState M (freshAccWidth r s e_max p_fp) (freshHAccWidth s B p_fp)) :
    RAMComp (FreshStepPredictOut r s M e_max p_fp) :=
  let addrM := Nat.clog 2 (max 2 M)
  let wAcc := freshAccWidth r s e_max p_fp
  let wPred := freshPredWidth r s e_max p_fp
  let q := t / s
  let step := t % s + 1
  (if 0 < t ∧ t % s = 0 then
    (RAMComp.buildArray M addrM (wAcc + 1) fun _ => RAMComp.pure (zeroWord (wAcc + 1))).bind fun zArr =>
      RAMComp.pure (st.accNext, zArr)
   else
    RAMComp.pure (st.accCur, st.accNext)).bind fun shifted =>
  let curArr := shifted.1
  let nextArr := shifted.2
  (ramRotStepCoeffs r s p_fp q step).bind fun coeffs =>
  (RAMComp.buildArray M addrM (wPred + 1)
    (ramFreshCtrlPredictCoord r s M e_max p_fp coeffs.alphaHat coeffs.betaHat curArr nextArr)).bind fun cHat =>
    RAMComp.pure ⟨coeffs, curArr, nextArr, cHat⟩

lemma ramFreshCtrlPredictCoord_totalOps_le (r s M e_max p_fp : ℕ)
    (alphaHat betaHat : BitWord (rotGeomWidth r s + p_fp + 2))
    (curArr nextArr : Fin M → BitWord (freshAccWidth r s e_max p_fp + 1)) (i : Fin M) :
    (ramFreshCtrlPredictCoord r s M e_max p_fp alphaHat betaHat curArr nextArr i).cost.totalOps ≤
      72 * (freshMulWidth r s e_max p_fp + 2) ^ 2 +
      2 * max 1 (Nat.clog 2 (max 2 M) + (freshAccWidth r s e_max p_fp + 1)) := by
  unfold ramFreshCtrlPredictCoord
  dsimp only
  simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps, RAMCost.zero_totalOps,
    add_zero, RAMComp.ramReadFin, RAMCost.oneRead_totalOps]
  let wMul := freshMulWidth r s e_max p_fp
  let aExt := signExtendTo (show rotGeomWidth r s + p_fp + 1 ≤ wMul by
    dsimp only [wMul, freshMulWidth, freshPredWidth]; omega) alphaHat
  let bExt := signExtendTo (show rotGeomWidth r s + p_fp + 1 ≤ wMul by
    dsimp only [wMul, freshMulWidth, freshPredWidth]; omega) betaHat
  let cExt := signExtendTo (show freshAccWidth r s e_max p_fp ≤ wMul by
    dsimp only [wMul, freshAccWidth, freshMulWidth, freshPredWidth]; omega) (curArr i)
  let nExt := signExtendTo (show freshAccWidth r s e_max p_fp ≤ wMul by
    dsimp only [wMul, freshAccWidth, freshMulWidth, freshPredWidth]; omega) (nextArr i)
  have hm1 := ramIntMulTrunc_totalOps_le wMul aExt cExt
  have hm2 := ramIntMulTrunc_totalOps_le wMul bExt nExt
  have ha := ramIntAddTrunc_totalOps_le wMul (ramIntMulTrunc wMul aExt cExt).val (ramIntMulTrunc wMul bExt nExt).val
  nlinarith only [hm1, hm2, ha]

/-- **Explicit O(1)-in-`T` Per-Step Prediction Word-RAM Cost Bound (`ramFreshCtrlPredict_totalOps_le`)**:
    completely independent of total step count `T = g * s` (depends ONLY on `W, wMul, M`)! -/
theorem ramFreshCtrlPredict_totalOps_le (r s M B e_max p_fp : ℕ)
    (t : ℕ) (st : FreshCtrlState M (freshAccWidth r s e_max p_fp) (freshHAccWidth s B p_fp)) :
    (ramFreshCtrlPredict r s M B e_max p_fp t st).cost.totalOps ≤
      1216 * (rotGeomWidth r s + p_fp + 2) ^ 2 +
      M * (72 * (freshMulWidth r s e_max p_fp + 2) ^ 2 +
        3 * max 1 (Nat.clog 2 (max 2 M) + (freshAccWidth r s e_max p_fp + 1)) +
        max 1 (Nat.clog 2 (max 2 M) + (freshPredWidth r s e_max p_fp + 1))) := by
  unfold ramFreshCtrlPredict
  dsimp only
  simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps, RAMCost.zero_totalOps, add_zero]
  have hshift : (if 0 < t ∧ t % s = 0 then
      (RAMComp.buildArray M (Nat.clog 2 (max 2 M)) (freshAccWidth r s e_max p_fp + 1)
        fun _ => RAMComp.pure (zeroWord (freshAccWidth r s e_max p_fp + 1))).bind
          fun zArr => RAMComp.pure (st.accNext, zArr)
    else RAMComp.pure (st.accCur, st.accNext)).cost.totalOps ≤
      M * max 1 (Nat.clog 2 (max 2 M) + (freshAccWidth r s e_max p_fp + 1)) := by
    split_ifs
    · simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps, RAMCost.zero_totalOps, add_zero]
      have hb := RAMComp.buildArray_totalOps_le M (Nat.clog 2 (max 2 M)) (freshAccWidth r s e_max p_fp + 1)
        (fun _ => RAMComp.pure (zeroWord (freshAccWidth r s e_max p_fp + 1))) 0 (fun _ => le_rfl)
      simpa only [zero_add] using hb
    · simp only [RAMComp.pure_cost, RAMCost.zero_totalOps]; exact Nat.zero_le _
  let sh := (if 0 < t ∧ t % s = 0 then
      (RAMComp.buildArray M (Nat.clog 2 (max 2 M)) (freshAccWidth r s e_max p_fp + 1)
        fun _ => RAMComp.pure (zeroWord (freshAccWidth r s e_max p_fp + 1))).bind
          fun zArr => RAMComp.pure (st.accNext, zArr)
    else RAMComp.pure (st.accCur, st.accNext)).val
  have hgeom := ramRotStepCoeffs_totalOps_le r s p_fp (t / s) (t % s + 1)
  have hpred := RAMComp.buildArray_totalOps_le M (Nat.clog 2 (max 2 M)) (freshPredWidth r s e_max p_fp + 1)
    (ramFreshCtrlPredictCoord r s M e_max p_fp
      (ramRotStepCoeffs r s p_fp (t / s) (t % s + 1)).val.alphaHat
      (ramRotStepCoeffs r s p_fp (t / s) (t % s + 1)).val.betaHat sh.1 sh.2)
    (72 * (freshMulWidth r s e_max p_fp + 2) ^ 2 +
      2 * max 1 (Nat.clog 2 (max 2 M) + (freshAccWidth r s e_max p_fp + 1)))
    (fun i => ramFreshCtrlPredictCoord_totalOps_le r s M e_max p_fp
      (ramRotStepCoeffs r s p_fp (t / s) (t % s + 1)).val.alphaHat
      (ramRotStepCoeffs r s p_fp (t / s) (t % s + 1)).val.betaHat sh.1 sh.2 i)
  have hmul : M * max 1 (Nat.clog 2 (max 2 M) + (freshAccWidth r s e_max p_fp + 1)) +
      M * (72 * (freshMulWidth r s e_max p_fp + 2) ^ 2 +
        2 * max 1 (Nat.clog 2 (max 2 M) + (freshAccWidth r s e_max p_fp + 1)) +
        max 1 (Nat.clog 2 (max 2 M) + (freshPredWidth r s e_max p_fp + 1))) =
      M * (72 * (freshMulWidth r s e_max p_fp + 2) ^ 2 +
        3 * max 1 (Nat.clog 2 (max 2 M) + (freshAccWidth r s e_max p_fp + 1)) +
        max 1 (Nat.clog 2 (max 2 M) + (freshPredWidth r s e_max p_fp + 1))) := by ring
  dsimp only [sh] at hpred
  omega

/-! ### 4C. Computable O(1)-in-T Per-Step State Update (`ramFreshCtrlUpdate`) & Full Run (`ramFreshCtrlRun`) -/

/-- Single-observable accumulator update `acc_i + pHat * yHat_i` in `freshAccWidth` bits. -/
def ramFreshCtrlUpdateAccCoord (r s M B m_k e_k e_max p_fp : ℕ)
    (pHat : BitWord (rotGeomWidth r s + p_fp + 2))
    (tallies : Fin M → StepReadoutTallyOut B m_k e_k p_fp)
    (accArr : Fin M → BitWord (freshAccWidth r s e_max p_fp + 1))
    (i : Fin M) : RAMComp (BitWord (freshAccWidth r s e_max p_fp + 1)) :=
  let addrM := Nat.clog 2 (max 2 M)
  let wAcc := freshAccWidth r s e_max p_fp
  let wYHat := readoutRatWidth B m_k e_k + p_fp + 2
  (RAMComp.ramReadFin addrM (wAcc + 1) accArr i).bind fun oldAcc =>
  (RAMComp.ramReadFin addrM wYHat (fun i' => (tallies i').yHat) i).bind fun yH =>
    let pExt : BitWord (wAcc + 1) := resizeSigned (rotGeomWidth r s + p_fp + 1) wAcc pHat
    let yExt : BitWord (wAcc + 1) := resizeSigned (readoutRatWidth B m_k e_k + p_fp + 1) wAcc yH
    (ramIntMulTrunc wAcc pExt yExt).bind fun prod =>
      ramIntAddTrunc wAcc oldAcc prod

/-- Single-observable final-turn `hAcc` update `h_i + p1Hat * signSum_i` in `freshHAccWidth` bits. -/
def ramFreshCtrlUpdateHCoord (r s M B m_k e_k p_fp : ℕ)
    (p1Hat : BitWord (rotGeomWidth r s + p_fp + 2))
    (tallies : Fin M → StepReadoutTallyOut B m_k e_k p_fp)
    (hArr : Fin M → BitWord (freshHAccWidth s B p_fp + 1))
    (i : Fin M) : RAMComp (BitWord (freshHAccWidth s B p_fp + 1)) :=
  let addrM := Nat.clog 2 (max 2 M)
  let wH := freshHAccWidth s B p_fp
  let wS := signTallyWidth B
  (RAMComp.ramReadFin addrM (wH + 1) hArr i).bind fun oldH =>
  (RAMComp.ramReadFin addrM (wS + 1) (fun i' => (tallies i').signSum) i).bind fun sgn =>
    let pExt : BitWord (wH + 1) := resizeSigned (rotGeomWidth r s + p_fp + 1) wH p1Hat
    let sExt : BitWord (wH + 1) := resizeSigned wS wH sgn
    (ramIntMulTrunc wH pExt sExt).bind fun prod =>
      ramIntAddTrunc wH oldH prod

/-- **100% Computable Per-Step State Update (`ramFreshCtrlUpdate`)**:
    tallies step shots, updates monotone exact-rational abort flag, updates the two live
    accumulators `(accCur, accNext)`, and updates `hAcc` on the final turn `q + 1 = g`. -/
def ramFreshCtrlUpdate (r g s M B m_k e_k e_max p_fp : ℕ)
    (q : ℕ) (pred : FreshStepPredictOut r s M e_max p_fp)
    (oldH : Fin M → BitWord (freshHAccWidth s B p_fp + 1)) (oldAb : Bool)
    (shots : FreshStepShots M B m_k) (θ_cut : RatWord (sqRatWidth B m_k + 1)) :
    RAMComp (FreshCtrlState M (freshAccWidth r s e_max p_fp) (freshHAccWidth s B p_fp)) :=
  let addrM := Nat.clog 2 (max 2 M)
  let wAcc := freshAccWidth r s e_max p_fp
  let wH := freshHAccWidth s B p_fp
  let wTallyOut := tallyWidth B m_k + signTallyWidth B + 2 * sqRatWidth B m_k +
    3 * readoutRatWidth B m_k e_k + p_fp + 8
  (RAMComp.buildArray M addrM wTallyOut fun i =>
    ramStepReadoutTally B m_k e_k p_fp (shots.b i) (shots.c i)).bind fun tallies =>
  (ramSafeRatAbortStep M (sqRatWidth B m_k + 1) (fun i => (tallies i).sqRat) θ_cut).bind fun stepAb =>
  (RAMComp.ramBOr oldAb stepAb).bind fun nextAb =>
  (RAMComp.buildArray M addrM (wAcc + 1)
    (ramFreshCtrlUpdateAccCoord r s M B m_k e_k e_max p_fp pred.coeffs.p0Hat tallies pred.curArr)).bind fun nextCur =>
  (RAMComp.buildArray M addrM (wAcc + 1)
    (ramFreshCtrlUpdateAccCoord r s M B m_k e_k e_max p_fp pred.coeffs.p1Hat tallies pred.nextArr)).bind fun nextNext =>
  (if q + 1 = g then
    RAMComp.buildArray M addrM (wH + 1)
      (ramFreshCtrlUpdateHCoord r s M B m_k e_k p_fp pred.coeffs.p1Hat tallies oldH)
   else RAMComp.pure oldH).bind fun nextH =>
    RAMComp.pure ⟨nextCur, nextNext, nextH, nextAb⟩

/-- Single combined controller step at `t : Fin (g * s)` (corresponding to protocol step `j = t + 1`). -/
def ramFreshCtrlStep (r g s M B e_max p_fp : ℕ)
    (mOf eOf : ℕ → ℕ)
    (shots : (t : Fin (g * s)) → FreshStepShots M B (mOf t.val))
    (θ_cut : (t : Fin (g * s)) → RatWord (sqRatWidth B (mOf t.val) + 1))
    (t : Fin (g * s))
    (st : FreshCtrlState M (freshAccWidth r s e_max p_fp) (freshHAccWidth s B p_fp)) :
    RAMComp (FreshCtrlState M (freshAccWidth r s e_max p_fp) (freshHAccWidth s B p_fp)) :=
  (ramFreshCtrlPredict r s M B e_max p_fp t.val st).bind fun pred =>
    ramFreshCtrlUpdate r g s M B (mOf t.val) (eOf t.val) e_max p_fp
      (t.val / s) pred st.hAcc st.aborted (shots t) (θ_cut t)

/-- **Full `(g * s + 1)`-Step Streaming Word-RAM Fresh Feedback Controller (`ramFreshCtrlRun`)**:
    executes step `0` (`ramFreshCtrlInit`) followed by all `T = g * s` steps via `RAMComp.iter`,
    with strictly LINEAR-in-`T` total Word-RAM cost and `O(M)` live state! -/
def ramFreshCtrlRun (r g s M B0 B m0 e0 e_max p_fp : ℕ)
    (mOf eOf : ℕ → ℕ)
    (shots0 : FreshStepShots M B0 m0) (θ_cut0 : RatWord (sqRatWidth B0 m0 + 1))
    (shots : (t : Fin (g * s)) → FreshStepShots M B (mOf t.val))
    (θ_cut : (t : Fin (g * s)) → RatWord (sqRatWidth B (mOf t.val) + 1)) :
    RAMComp (FreshCtrlState M (freshAccWidth r s e_max p_fp) (freshHAccWidth s B p_fp)) :=
  (ramFreshCtrlInit r s M B0 B m0 e0 e_max p_fp shots0 θ_cut0).bind fun st0 =>
    RAMComp.iter (g * s) st0 (ramFreshCtrlStep r g s M B e_max p_fp mOf eOf shots θ_cut)

/-! ### 4D. Computable Final Estimator & Peeling Sign Update (`ramFreshCtrlFinalize`) -/

/-- Zero-gate rational packing of `hAcc i` into `RatWord (freshHFinWidth r s B aStar p_fp + 1)`. -/
def freshFinalizeRat (r g s B aStar p_fp : ℕ)
    (hi : BitWord (freshHAccWidth s B p_fp + 1)) :
    RatWord (freshHFinWidth r s B aStar p_fp + 1) :=
  let wH := freshHAccWidth s B p_fp
  let wF := freshHFinWidth r s B aStar p_fp
  let wDenBase := Nat.clog 2 (4 * r + 1) + Nat.clog 2 (2 * s * B + 1) + 2
  let denBaseWord : BitWord wDenBase := natToWord wDenBase ((4 * r - 2 * g) * B)
  let hNum : BitWord (wF + 1) :=
    if p_fp + 1 < aStar then
      let sh := aStar - (p_fp + 1)
      fun k => if _h1 : k.val < sh then false
               else if h2 : k.val - sh < wH + 1 then hi ⟨k.val - sh, h2⟩
               else hi (Fin.last wH)
    else signExtendTo (show wH ≤ wF by dsimp only [wH, wF, freshHFinWidth]; omega) hi
  let hDen : BitWord (wF + 1) :=
    if p_fp + 1 < aStar then
      zeroPadShl wDenBase 0 (wF + 1) denBaseWord
    else
      zeroPadShl wDenBase (p_fp + 1 - aStar) (wF + 1) denBaseWord
  ⟨hNum, hDen⟩

/-- Single-observable exact rational `hHatRat`, `p_out`-bit rounded `hHatHat`, and exact `nextPeelingSigns` bit. -/
def ramFreshCtrlFinalizeCoord (r g s M B aStar p_fp p_out : ℕ)
    (hAcc : Fin M → BitWord (freshHAccWidth s B p_fp + 1)) (σ : PeelingSigns M) (i : Fin M) :
    RAMComp (RatWord (freshHFinWidth r s B aStar p_fp + 1) ×
      BitWord (freshHFinWidth r s B aStar p_fp + p_out + 2) × Bool) :=
  let addrM := Nat.clog 2 (max 2 M)
  let wH := freshHAccWidth s B p_fp
  let wF := freshHFinWidth r s B aStar p_fp
  let quarterRat : RatWord (wF + 1) := ⟨natToWord (wF + 1) 1, natToWord (wF + 1) 4⟩
  (RAMComp.ramReadFin addrM (wH + 1) hAcc i).bind fun hi =>
  (RAMComp.ramReadFin addrM 1 σ i).bind fun si =>
    let hRat : RatWord (wF + 1) := freshFinalizeRat r g s B aStar p_fp hi
    (ramRatRoundToDyadic wF p_out hRat).bind fun hHat =>
    (ramRatCmp (wF + 1) hRat quarterRat).bind fun leQ =>
    (RAMComp.ramBNot leQ).bind fun flip =>
    (RAMComp.ramBXor si flip).bind fun nextBit =>
      RAMComp.pure (hRat, hHat, nextBit)

/-- **100% Computable Final Estimator & Peeling Sign Updater (`ramFreshCtrlFinalize`)**:
    runs in `O(M * (freshHFinWidth + p_out)^2)` Word-RAM ops (independent of `T = g * s`!). -/
def ramFreshCtrlFinalize {e_max : ℕ} (r g s M B aStar p_fp p_out : ℕ)
    (st : FreshCtrlState M (freshAccWidth r s e_max p_fp) (freshHAccWidth s B p_fp))
    (σ : PeelingSigns M) :
    RAMComp (FreshCtrlFinalizeOut r s M B aStar p_fp p_out) :=
  let addrM := Nat.clog 2 (max 2 M)
  let wF := freshHFinWidth r s B aStar p_fp
  (RAMComp.buildArray M addrM (3 * wF + p_out + 5)
    (ramFreshCtrlFinalizeCoord r g s M B aStar p_fp p_out st.hAcc σ)).bind fun arr =>
    RAMComp.pure ⟨fun i => (arr i).1, fun i => (arr i).2.1, fun i => (arr i).2.2⟩

/-- Explicit O(1)-in-`T` Word-RAM total cost bound for `ramFreshCtrlFinalize`. -/
theorem ramFreshCtrlFinalize_totalOps_le {e_max : ℕ} (r g s M B aStar p_fp p_out : ℕ)
    (st : FreshCtrlState M (freshAccWidth r s e_max p_fp) (freshHAccWidth s B p_fp))
    (σ : PeelingSigns M) :
    (ramFreshCtrlFinalize r g s M B aStar p_fp p_out st σ).cost.totalOps ≤
      M * (140 * (freshHFinWidth r s B aStar p_fp + p_out + 2) ^ 2 +
        200 * (freshHFinWidth r s B aStar p_fp + p_out + 2) +
        3 * max 1 (Nat.clog 2 (max 2 M) + (3 * freshHFinWidth r s B aStar p_fp + p_out + 5)) + 10) := by
  unfold ramFreshCtrlFinalize
  dsimp only
  simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps, RAMCost.zero_totalOps, add_zero]
  let wF := freshHFinWidth r s B aStar p_fp
  let wH := freshHAccWidth s B p_fp
  let addrM := Nat.clog 2 (max 2 M)
  have hwH_le : wH + 1 ≤ 3 * wF + p_out + 5 := by dsimp only [wH, wF, freshHFinWidth]; omega
  have hcoord : ∀ i : Fin M,
      (ramFreshCtrlFinalizeCoord r g s M B aStar p_fp p_out st.hAcc σ i).cost.totalOps ≤
        140 * (wF + p_out + 2) ^ 2 + 200 * (wF + p_out + 2) +
        2 * max 1 (addrM + (3 * wF + p_out + 5)) + 10 := fun i => by
    unfold ramFreshCtrlFinalizeCoord
    dsimp only
    simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps, RAMCost.zero_totalOps,
      add_zero, RAMComp.ramReadFin, RAMCost.oneRead_totalOps, ramBNot_totalOps, ramBXor_totalOps]
    have h1 := ramRatRoundToDyadic_totalOps_le wF p_out (freshFinalizeRat r g s B aStar p_fp (st.hAcc i))
    have h2 := ramRatCmp_totalOps_le (wF + 1) (freshFinalizeRat r g s B aStar p_fp (st.hAcc i))
      ⟨natToWord (wF + 1) 1, natToWord (wF + 1) 4⟩
    have hsq : (wF + 1 + 1) ^ 2 ≤ (wF + p_out + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hr1 : max 1 (addrM + (wH + 1)) ≤ max 1 (addrM + (3 * wF + p_out + 5)) := by omega
    have hr2 : max 1 (addrM + 1) ≤ max 1 (addrM + (3 * wF + p_out + 5)) := by omega
    nlinarith only [h1, h2, hsq, hr1, hr2]
  have hb := RAMComp.buildArray_totalOps_le M addrM (3 * wF + p_out + 5)
    (ramFreshCtrlFinalizeCoord r g s M B aStar p_fp p_out st.hAcc σ) _ hcoord
  refine hb.trans (Nat.mul_le_mul_left M ?_)
  dsimp only [wF, addrM]; omega

private lemma ramFreshCtrlUpdateAccCoord_totalOps_le (r s M B m_k e_k m_max e_max p_fp : ℕ)
    (hm : m_k ≤ m_max) (he : e_k ≤ e_max)
    (pHat : BitWord (rotGeomWidth r s + p_fp + 2))
    (tallies : Fin M → StepReadoutTallyOut B m_k e_k p_fp)
    (arr : Fin M → BitWord (freshAccWidth r s e_max p_fp + 1)) (i : Fin M) :
    (ramFreshCtrlUpdateAccCoord r s M B m_k e_k e_max p_fp pHat tallies arr i).cost.totalOps ≤
      40 * (freshAccWidth r s e_max p_fp + 2) ^ 2 +
      max 1 (Nat.clog 2 (max 2 M) + (freshAccWidth r s e_max p_fp + 1)) +
      max 1 (Nat.clog 2 (max 2 M) + (readoutRatWidth B m_max e_max + p_fp + 2)) := by
  unfold ramFreshCtrlUpdateAccCoord
  dsimp only
  simp only [RAMComp.bind_cost, RAMCost.add_totalOps, RAMComp.ramReadFin, RAMCost.oneRead_totalOps]
  let wAcc := freshAccWidth r s e_max p_fp
  have hm_op := ramIntMulTrunc_totalOps_le wAcc
    (resizeSigned (rotGeomWidth r s + p_fp + 1) wAcc pHat)
    (resizeSigned (readoutRatWidth B m_k e_k + p_fp + 1) wAcc (tallies i).yHat)
  have ha_op := ramIntAddTrunc_totalOps_le wAcc (arr i)
    (ramIntMulTrunc wAcc (resizeSigned (rotGeomWidth r s + p_fp + 1) wAcc pHat)
      (resizeSigned (readoutRatWidth B m_k e_k + p_fp + 1) wAcc (tallies i).yHat)).val
  have hwY_le : readoutRatWidth B m_k e_k ≤ readoutRatWidth B m_max e_max := by
    unfold readoutRatWidth tallyWidth; omega
  have hmx : max 1 (Nat.clog 2 (max 2 M) + (readoutRatWidth B m_k e_k + p_fp + 2)) ≤
      max 1 (Nat.clog 2 (max 2 M) + (readoutRatWidth B m_max e_max + p_fp + 2)) := by omega
  nlinarith only [hm_op, ha_op, hmx]

private lemma ramFreshCtrlUpdateHCoord_totalOps_le (r s M B m_k e_k p_fp : ℕ)
    (p1Hat : BitWord (rotGeomWidth r s + p_fp + 2))
    (tallies : Fin M → StepReadoutTallyOut B m_k e_k p_fp)
    (hArr : Fin M → BitWord (freshHAccWidth s B p_fp + 1)) (i : Fin M) :
    (ramFreshCtrlUpdateHCoord r s M B m_k e_k p_fp p1Hat tallies hArr i).cost.totalOps ≤
      40 * (freshHAccWidth s B p_fp + 2) ^ 2 +
      max 1 (Nat.clog 2 (max 2 M) + (freshHAccWidth s B p_fp + 1)) +
      max 1 (Nat.clog 2 (max 2 M) + (signTallyWidth B + 1)) := by
  unfold ramFreshCtrlUpdateHCoord
  dsimp only
  simp only [RAMComp.bind_cost, RAMCost.add_totalOps, RAMComp.ramReadFin, RAMCost.oneRead_totalOps]
  let wH := freshHAccWidth s B p_fp
  have hm_op := ramIntMulTrunc_totalOps_le wH
    (resizeSigned (rotGeomWidth r s + p_fp + 1) wH p1Hat)
    (resizeSigned (signTallyWidth B) wH (tallies i).signSum)
  have ha_op := ramIntAddTrunc_totalOps_le wH (hArr i)
    (ramIntMulTrunc wH (resizeSigned (rotGeomWidth r s + p_fp + 1) wH p1Hat)
      (resizeSigned (signTallyWidth B) wH (tallies i).signSum)).val
  nlinarith only [hm_op, ha_op]

private lemma ramFreshCtrlUpdate_totalOps_le (r g s M B m_k e_k m_max e_max p_fp q : ℕ)
    (hm : m_k ≤ m_max) (he : e_k ≤ e_max)
    (pred : FreshStepPredictOut r s M e_max p_fp)
    (oldH : Fin M → BitWord (freshHAccWidth s B p_fp + 1)) (oldAb : Bool)
    (shots : FreshStepShots M B m_k) (θ_cut : RatWord (sqRatWidth B m_k + 1)) :
    let addrM := Nat.clog 2 (max 2 M)
    let wAcc := freshAccWidth r s e_max p_fp
    let wH := freshHAccWidth s B p_fp
    let wT := tallyWidth B m_max
    let wSq := sqRatWidth B m_max
    let wY := readoutRatWidth B m_max e_max
    let wTallyOut := wT + signTallyWidth B + 2 * wSq + 3 * wY + p_fp + 8
    (ramFreshCtrlUpdate r g s M B m_k e_k e_max p_fp q pred oldH oldAb shots θ_cut).cost.totalOps ≤
      M * (B * (40 * (wT + 2) + 2 * (Nat.clog 2 (max 2 B) + m_max + 2)) +
        144 * (wSq + 2) ^ 2 + 80 * (wSq + 2) + 48 * (wY + p_fp + 2) ^ 2 +
        80 * (wAcc + 2) ^ 2 + 40 * (wH + 2) ^ 2 +
        max 1 (addrM + wTallyOut) + max 1 (addrM + 2 * (wSq + 1)) +
        4 * max 1 (addrM + (wAcc + 1)) + 2 * max 1 (addrM + (wY + p_fp + 2)) +
        2 * max 1 (addrM + (wH + 1)) + max 1 (addrM + (signTallyWidth B + 1)) + 4) + 1 := by
  intro addrM wAcc wH wT wSq wY wTallyOut
  have hwT_le : tallyWidth B m_k ≤ wT := by dsimp only [wT, tallyWidth]; omega
  have hwSq_le : sqRatWidth B m_k ≤ wSq := by dsimp only [wSq, sqRatWidth, tallyWidth]; omega
  have hwY_le : readoutRatWidth B m_k e_k ≤ wY := by dsimp only [wY, readoutRatWidth, tallyWidth]; omega
  unfold ramFreshCtrlUpdate
  dsimp only
  simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps, RAMCost.zero_totalOps,
    add_zero, ramBOr_totalOps]
  have h1 : (RAMComp.buildArray M addrM
      (tallyWidth B m_k + signTallyWidth B + 2 * sqRatWidth B m_k +
        3 * readoutRatWidth B m_k e_k + p_fp + 8)
      fun i => ramStepReadoutTally B m_k e_k p_fp (shots.b i) (shots.c i)).cost.totalOps ≤
      M * (B * (40 * (wT + 2) + 2 * (Nat.clog 2 (max 2 B) + m_max + 2)) +
        64 * (wSq + 2) ^ 2 + 48 * (wY + p_fp + 2) ^ 2 + max 1 (addrM + wTallyOut)) := by
    have hb := RAMComp.buildArray_totalOps_le M addrM
      (tallyWidth B m_k + signTallyWidth B + 2 * sqRatWidth B m_k +
        3 * readoutRatWidth B m_k e_k + p_fp + 8)
      (fun i => ramStepReadoutTally B m_k e_k p_fp (shots.b i) (shots.c i))
      (B * (40 * (wT + 2) + 2 * (Nat.clog 2 (max 2 B) + m_max + 2)) +
        64 * (wSq + 2) ^ 2 + 48 * (wY + p_fp + 2) ^ 2)
      (fun i => (ramStepReadoutTally_totalOps_le B m_k e_k p_fp _ _).trans (by
        have hsq1 : (sqRatWidth B m_k + 2) ^ 2 ≤ (wSq + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hsq2 : (readoutRatWidth B m_k e_k + p_fp + 2) ^ 2 ≤ (wY + p_fp + 2) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have hbm : B * (40 * (tallyWidth B m_k + 2) + 2 * (Nat.clog 2 (max 2 B) + m_k + 2)) ≤
            B * (40 * (wT + 2) + 2 * (Nat.clog 2 (max 2 B) + m_max + 2)) :=
          Nat.mul_le_mul_left B (by omega)
        omega))
    have hwt_mx : max 1 (addrM + (tallyWidth B m_k + signTallyWidth B + 2 * sqRatWidth B m_k +
        3 * readoutRatWidth B m_k e_k + p_fp + 8)) ≤ max 1 (addrM + wTallyOut) := by
      dsimp only [wTallyOut]; omega
    exact hb.trans (Nat.mul_le_mul_left M (by omega))
  have hrest : ∀ tallies : Fin M → StepReadoutTallyOut B m_k e_k p_fp,
      (ramSafeRatAbortStep M (sqRatWidth B m_k + 1) (fun i => (tallies i).sqRat) θ_cut).cost.totalOps +
      (1 +
      ((RAMComp.buildArray M addrM (wAcc + 1)
          (ramFreshCtrlUpdateAccCoord r s M B m_k e_k e_max p_fp pred.coeffs.p0Hat tallies pred.curArr)).cost.totalOps +
      ((RAMComp.buildArray M addrM (wAcc + 1)
          (ramFreshCtrlUpdateAccCoord r s M B m_k e_k e_max p_fp pred.coeffs.p1Hat tallies pred.nextArr)).cost.totalOps +
      (if q + 1 = g then
          RAMComp.buildArray M addrM (wH + 1)
            (ramFreshCtrlUpdateHCoord r s M B m_k e_k p_fp pred.coeffs.p1Hat tallies oldH)
        else RAMComp.pure oldH).cost.totalOps))) ≤
      M * (80 * (wSq + 2) ^ 2 + 80 * (wSq + 2) + max 1 (addrM + 2 * (wSq + 1)) + 4) +
      (1 +
      (M * (40 * (wAcc + 2) ^ 2 + max 1 (addrM + (wAcc + 1)) + max 1 (addrM + (wY + p_fp + 2)) +
        max 1 (addrM + (wAcc + 1))) +
      (M * (40 * (wAcc + 2) ^ 2 + max 1 (addrM + (wAcc + 1)) + max 1 (addrM + (wY + p_fp + 2)) +
        max 1 (addrM + (wAcc + 1))) +
      M * (40 * (wH + 2) ^ 2 + 2 * max 1 (addrM + (wH + 1)) + max 1 (addrM + (signTallyWidth B + 1)))))) := by
    intro tallies
    have h2 : (ramSafeRatAbortStep M (sqRatWidth B m_k + 1) (fun i => (tallies i).sqRat) θ_cut).cost.totalOps ≤
        M * (80 * (wSq + 2) ^ 2 + 80 * (wSq + 2) + max 1 (addrM + 2 * (wSq + 1)) + 4) :=
      (ramSafeRatAbortStep_totalOps_le M (sqRatWidth B m_k + 1) _ θ_cut).trans (Nat.mul_le_mul_left M (by
        have hsq : (sqRatWidth B m_k + 1 + 1) ^ 2 ≤ (wSq + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hmx : max 1 (addrM + 2 * (sqRatWidth B m_k + 1)) ≤ max 1 (addrM + 2 * (wSq + 1)) := by omega
        dsimp only [addrM] at hmx ⊢; omega))
    have h3 := RAMComp.buildArray_totalOps_le M addrM (wAcc + 1)
      (ramFreshCtrlUpdateAccCoord r s M B m_k e_k e_max p_fp pred.coeffs.p0Hat tallies pred.curArr)
      _ (ramFreshCtrlUpdateAccCoord_totalOps_le r s M B m_k e_k m_max e_max p_fp hm he
          pred.coeffs.p0Hat tallies pred.curArr)
    have h4 := RAMComp.buildArray_totalOps_le M addrM (wAcc + 1)
      (ramFreshCtrlUpdateAccCoord r s M B m_k e_k e_max p_fp pred.coeffs.p1Hat tallies pred.nextArr)
      _ (ramFreshCtrlUpdateAccCoord_totalOps_le r s M B m_k e_k m_max e_max p_fp hm he
          pred.coeffs.p1Hat tallies pred.nextArr)
    have h5 : (if q + 1 = g then
          RAMComp.buildArray M addrM (wH + 1)
            (ramFreshCtrlUpdateHCoord r s M B m_k e_k p_fp pred.coeffs.p1Hat tallies oldH)
        else RAMComp.pure oldH).cost.totalOps ≤
        M * (40 * (wH + 2) ^ 2 + 2 * max 1 (addrM + (wH + 1)) + max 1 (addrM + (signTallyWidth B + 1))) := by
      split_ifs
      · exact (RAMComp.buildArray_totalOps_le M addrM (wH + 1)
          (ramFreshCtrlUpdateHCoord r s M B m_k e_k p_fp pred.coeffs.p1Hat tallies oldH)
          _ (ramFreshCtrlUpdateHCoord_totalOps_le r s M B m_k e_k p_fp pred.coeffs.p1Hat tallies oldH)).trans
          (Nat.mul_le_mul_left M (by dsimp only [wH, addrM]; omega))
      · simp only [RAMComp.pure_cost, RAMCost.zero_totalOps]; exact Nat.zero_le _
    exact Nat.add_le_add h2 (Nat.add_le_add_left (Nat.add_le_add h3 (Nat.add_le_add h4 h5)) 1)
  refine (Nat.add_le_add h1 (hrest _)).trans_eq ?_
  ring

/-- Explicit linear-in-`T` Word-RAM total cost bound for `ramFreshCtrlRun`:
    `totalOps(ramFreshCtrlRun) ≤ initOps + (g * s) * (predictOps + updateOps)`,
    proving ZERO `O(T^2)` blowup at arbitrary `T = g * s`! -/
theorem ramFreshCtrlRun_totalOps_le (r g s M B0 B m0 e0 m_max e_max p_fp : ℕ)
    (mOf eOf : ℕ → ℕ)
    (hm_le : ∀ t : Fin (g * s), mOf t.val ≤ m_max)
    (he_le : ∀ t : Fin (g * s), eOf t.val ≤ e_max)
    (shots0 : FreshStepShots M B0 m0) (θ_cut0 : RatWord (sqRatWidth B0 m0 + 1))
    (shots : (t : Fin (g * s)) → FreshStepShots M B (mOf t.val))
    (θ_cut : (t : Fin (g * s)) → RatWord (sqRatWidth B (mOf t.val) + 1)) :
    let addrM := Nat.clog 2 (max 2 M)
    let wAcc := freshAccWidth r s e_max p_fp
    let wPred := freshPredWidth r s e_max p_fp
    let wMul := freshMulWidth r s e_max p_fp
    let wH := freshHAccWidth s B p_fp
    let wT := tallyWidth B m_max
    let wSq := sqRatWidth B m_max
    let wY := readoutRatWidth B m_max e_max
    let wTallyOut := wT + signTallyWidth B + 2 * wSq + 3 * wY + p_fp + 8
    let stepPredictOps :=
      1216 * (rotGeomWidth r s + p_fp + 2) ^ 2 +
      M * (72 * (wMul + 2) ^ 2 + 3 * max 1 (addrM + (wAcc + 1)) + max 1 (addrM + (wPred + 1)))
    let stepUpdateOps :=
      M * (B * (40 * (wT + 2) + 2 * (Nat.clog 2 (max 2 B) + m_max + 2)) +
        144 * (wSq + 2) ^ 2 + 80 * (wSq + 2) + 48 * (wY + p_fp + 2) ^ 2 +
        80 * (wAcc + 2) ^ 2 + 40 * (wH + 2) ^ 2 +
        max 1 (addrM + wTallyOut) + max 1 (addrM + 2 * (wSq + 1)) +
        4 * max 1 (addrM + (wAcc + 1)) + 2 * max 1 (addrM + (wY + p_fp + 2)) +
        2 * max 1 (addrM + (wH + 1)) + max 1 (addrM + (signTallyWidth B + 1)) + 4) + 1
    (ramFreshCtrlRun r g s M B0 B m0 e0 e_max p_fp mOf eOf shots0 θ_cut0 shots θ_cut).cost.totalOps ≤
      (ramFreshCtrlInit r s M B0 B m0 e0 e_max p_fp shots0 θ_cut0).cost.totalOps +
      (g * s) * (stepPredictOps + stepUpdateOps) := by
  intro addrM wAcc wPred wMul wH wT wSq wY wTallyOut stepPredictOps stepUpdateOps
  unfold ramFreshCtrlRun
  simp only [RAMComp.bind_cost, RAMCost.add_totalOps]
  refine Nat.add_le_add_left ?_ _
  refine RAMComp.iter_totalOps_le (g * s) _ _ (stepPredictOps + stepUpdateOps) fun t st => ?_
  unfold ramFreshCtrlStep
  simp only [RAMComp.bind_cost, RAMCost.add_totalOps]
  exact Nat.add_le_add (ramFreshCtrlPredict_totalOps_le r s M B e_max p_fp t.val st)
    (ramFreshCtrlUpdate_totalOps_le r g s M B (mOf t.val) (eOf t.val) m_max e_max p_fp (t.val / s)
      (hm_le t) (he_le t) _ st.hAcc st.aborted (shots t) (θ_cut t))

/-! ### 4E. Exact No-Overflow, Two-Accumulator Tracking, & Certified Budgeted Error Bounds -/

/-- Turn index `q_t` currently held in `st.accCur` after processing steps `0, ..., t`. -/
def freshStateTurn (s t : ℕ) : ℕ := if t = 0 then 0 else (t - 1) / s

/-- Number of `k ≥ 1` steps in `{1, ..., t}` touching coordinate `q_t` (`≤ 2 * s`). -/
def freshCurCount (s t : ℕ) : ℕ :=
  if freshStateTurn s t = 0 then t else s + ((t - 1) % s + 1)

/-- Number of `k ≥ 1` steps in `{1, ..., t}` touching coordinate `q_t + 1` (`≤ s`). -/
def freshNextCount (s t : ℕ) : ℕ :=
  if t = 0 then 0 else (t - 1) % s + 1

private lemma freshAccWidth_bound (r s e_max p_fp : ℕ) :
    ((4 * r + 4 * s : ℕ) : ℤ) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) <
      (2 ^ freshAccWidth r s e_max p_fp : ℤ) := by
  let c := Nat.clog 2 (4 * r + 4 * s + 1)
  have hc : (4 * r + 4 * s + 1 : ℤ) ≤ (2 ^ c : ℤ) := by
    dsimp only [c]; exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (4 * r + 4 * s + 1)
  have h1 : ((4 * r + 4 * s : ℕ) : ℤ) < (2 ^ c : ℤ) := by push_cast; omega
  have h2 : (2 ^ e_max : ℤ) + 1 ≤ 2 * (2 ^ e_max : ℤ) := by
    have : (1 : ℤ) ≤ (2 ^ e_max : ℤ) := one_le_pow₀ (by norm_num); omega
  have h3 : ((4 * r + 4 * s : ℕ) : ℤ) * ((2 ^ e_max : ℤ) + 1) < (2 ^ (c + e_max + 1) : ℤ) := by
    have hmul : ((4 * r + 4 * s : ℕ) : ℤ) * ((2 ^ e_max : ℤ) + 1) <
        (2 ^ c : ℤ) * (2 * (2 ^ e_max : ℤ)) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 (by positivity)) (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hpow : (2 ^ c : ℤ) * (2 * (2 ^ e_max : ℤ)) = (2 ^ (c + e_max + 1) : ℤ) := by
      rw [pow_succ, pow_add]; ring
    linarith only [hmul, hpow]
  have h4 : ((4 * r + 4 * s : ℕ) : ℤ) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) <
      (2 ^ (c + e_max + 1 + 2 * p_fp) : ℤ) := by
    rw [pow_add]
    exact mul_lt_mul_of_pos_right h3 (by positivity)
  have h5 : (2 ^ (c + e_max + 1 + 2 * p_fp) : ℤ) ≤ (2 ^ freshAccWidth r s e_max p_fp : ℤ) :=
    pow_le_pow_right₀ (by norm_num) (by unfold freshAccWidth; dsimp only [c]; omega)
  linarith only [h4, h5]

private lemma ramFreshCtrlPredictCoord_spec {r s M e_max p_fp : ℕ}
    (alphaHat betaHat : BitWord (rotGeomWidth r s + p_fp + 2))
    (curArr nextArr : Fin M → BitWord (freshAccWidth r s e_max p_fp + 1)) (i : Fin M)
    {α β Z_cur Z_next errCur errNext B_cur B_next : ℝ}
    (hα_err : |(intWordToInt alphaHat : ℝ) / (2 : ℝ) ^ p_fp - α| ≤ (1 : ℝ) / (2 : ℝ) ^ p_fp)
    (hβ_err : |(intWordToInt betaHat : ℝ) / (2 : ℝ) ^ p_fp - β| ≤ (1 : ℝ) / (2 : ℝ) ^ p_fp)
    (hcontract : |α| + |β| < 1)
    (hcur_err : |(intWordToInt (curArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp) - Z_cur| ≤ errCur)
    (hnext_err : |(intWordToInt (nextArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp) - Z_next| ≤ errNext)
    (hcur_bd : |(intWordToInt (curArr i) : ℝ)| ≤ B_cur * (2 : ℝ) ^ (2 * p_fp))
    (hnext_bd : |(intWordToInt (nextArr i) : ℝ)| ≤ B_next * (2 : ℝ) ^ (2 * p_fp))
    (_hB_cur_nn : 0 ≤ B_cur) (_hB_next_nn : 0 ≤ B_next) :
    let out := (ramFreshCtrlPredictCoord r s M e_max p_fp alphaHat betaHat curArr nextArr i).val
    |(intWordToInt out : ℝ) / (2 : ℝ) ^ p_fp - (α * Z_cur + β * Z_next)| ≤
      max errCur errNext + (B_cur + B_next + 1) / (2 : ℝ) ^ p_fp := by
  intro out
  let wAcc := freshAccWidth r s e_max p_fp
  let wPred := freshPredWidth r s e_max p_fp
  let wMul := freshMulWidth r s e_max p_fp
  have hα_lt1 : |α| ≤ 1 := by linarith only [hcontract, abs_nonneg β]
  have hβ_lt1 : |β| ≤ 1 := by linarith only [hcontract, abs_nonneg α]
  have hα_int : |intWordToInt alphaHat| ≤ 2 * (2 ^ p_fp : ℤ) := by
    have := intWordToInt_abs_le_of_approx alphaHat (B := 1) (by simpa using hα_lt1) hα_err
    simpa only [Nat.cast_one, one_add_one_eq_two] using this
  have hβ_int : |intWordToInt betaHat| ≤ 2 * (2 ^ p_fp : ℤ) := by
    have := intWordToInt_abs_le_of_approx betaHat (B := 1) (by simpa using hβ_lt1) hβ_err
    simpa only [Nat.cast_one, one_add_one_eq_two] using this
  have hcur_w : |intWordToInt (curArr i)| ≤ (2 ^ wAcc : ℤ) := by
    have hb := intWordToInt_bounds (curArr i)
    rw [abs_le]; exact ⟨hb.1, hb.2.le⟩
  have hnext_w : |intWordToInt (nextArr i)| ≤ (2 ^ wAcc : ℤ) := by
    have hb := intWordToInt_bounds (nextArr i)
    rw [abs_le]; exact ⟨hb.1, hb.2.le⟩
  have h2wMul : 4 * (2 ^ p_fp : ℤ) * (2 ^ wAcc : ℤ) < (2 ^ wMul : ℤ) := by
    have hpow : 4 * (2 ^ p_fp : ℤ) * (2 ^ wAcc : ℤ) = (2 ^ (wAcc + p_fp + 2) : ℤ) := by
      rw [pow_add, pow_add]; ring
    rw [hpow]
    exact pow_lt_pow_right₀ (by norm_num) (by dsimp only [wAcc, wMul, freshAccWidth, freshMulWidth, freshPredWidth]; omega)
  have ht1_abs : |intWordToInt alphaHat * intWordToInt (curArr i)| < (2 ^ wMul : ℤ) := by
    rw [abs_mul]
    have hm := mul_le_mul hα_int hcur_w (abs_nonneg _) (by positivity)
    linarith only [hm, h2wMul, show (0 : ℤ) < (2 ^ p_fp : ℤ) * (2 ^ wAcc : ℤ) by positivity]
  have ht2_abs : |intWordToInt betaHat * intWordToInt (nextArr i)| < (2 ^ wMul : ℤ) := by
    rw [abs_mul]
    have hm := mul_le_mul hβ_int hnext_w (abs_nonneg _) (by positivity)
    linarith only [hm, h2wMul, show (0 : ℤ) < (2 ^ p_fp : ℤ) * (2 ^ wAcc : ℤ) by positivity]
  have hsum_abs : |intWordToInt alphaHat * intWordToInt (curArr i) +
      intWordToInt betaHat * intWordToInt (nextArr i)| < (2 ^ wMul : ℤ) := by
    have hm1 := mul_le_mul hα_int hcur_w (abs_nonneg _) (by positivity)
    have hm2 := mul_le_mul hβ_int hnext_w (abs_nonneg _) (by positivity)
    have htri := abs_add_le (intWordToInt alphaHat * intWordToInt (curArr i))
      (intWordToInt betaHat * intWordToInt (nextArr i))
    rw [abs_mul, abs_mul] at htri
    linarith only [htri, hm1, hm2, h2wMul]
  let alphaExt : BitWord (wMul + 1) :=
    signExtendTo (show rotGeomWidth r s + p_fp + 1 ≤ wMul by dsimp only [wMul, freshMulWidth, freshPredWidth]; omega) alphaHat
  let betaExt : BitWord (wMul + 1) :=
    signExtendTo (show rotGeomWidth r s + p_fp + 1 ≤ wMul by dsimp only [wMul, freshMulWidth, freshPredWidth]; omega) betaHat
  let curExt : BitWord (wMul + 1) :=
    signExtendTo (show wAcc ≤ wMul by dsimp only [wAcc, wMul, freshAccWidth, freshMulWidth, freshPredWidth]; omega) (curArr i)
  let nextExt : BitWord (wMul + 1) :=
    signExtendTo (show wAcc ≤ wMul by dsimp only [wAcc, wMul, freshAccWidth, freshMulWidth, freshPredWidth]; omega) (nextArr i)
  have hse_a : intWordToInt alphaExt = intWordToInt alphaHat := intWordToInt_signExtendTo _ alphaHat
  have hse_b : intWordToInt betaExt = intWordToInt betaHat := intWordToInt_signExtendTo _ betaHat
  have hse_c : intWordToInt curExt = intWordToInt (curArr i) := intWordToInt_signExtendTo _ (curArr i)
  have hse_n : intWordToInt nextExt = intWordToInt (nextArr i) := intWordToInt_signExtendTo _ (nextArr i)
  let t1 := (ramIntMulTrunc wMul alphaExt curExt).val
  let t2 := (ramIntMulTrunc wMul betaExt nextExt).val
  let prodSum := (ramIntAddTrunc wMul t1 t2).val
  have ht1 : intWordToInt t1 = intWordToInt alphaHat * intWordToInt (curArr i) := by
    rw [ramIntMulTrunc_val _ _ (by rw [hse_a, hse_c]; exact (abs_lt.mp ht1_abs).1.le)
      (by rw [hse_a, hse_c]; exact (abs_lt.mp ht1_abs).2), hse_a, hse_c]
  have ht2 : intWordToInt t2 = intWordToInt betaHat * intWordToInt (nextArr i) := by
    rw [ramIntMulTrunc_val _ _ (by rw [hse_b, hse_n]; exact (abs_lt.mp ht2_abs).1.le)
      (by rw [hse_b, hse_n]; exact (abs_lt.mp ht2_abs).2), hse_b, hse_n]
  have hps : intWordToInt prodSum =
      intWordToInt alphaHat * intWordToInt (curArr i) + intWordToInt betaHat * intWordToInt (nextArr i) := by
    rw [ramIntAddTrunc_val _ _ (by rw [ht1, ht2]; exact (abs_lt.mp hsum_abs).1.le)
      (by rw [ht1, ht2]; exact (abs_lt.mp hsum_abs).2), ht1, ht2]
  have hout_eq : out = ramArithShr wPred (2 * p_fp) prodSum := by
    dsimp only [out, ramFreshCtrlPredictCoord, RAMComp.bind_val, RAMComp.pure_val, RAMComp.ramReadFin,
      prodSum, t1, t2, alphaExt, betaExt, curExt, nextExt, wMul, wPred, wAcc]
  rw [hout_eq]
  have hshr := intWordToInt_ramArithShr_err wPred (2 * p_fp) prodSum
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p_fp := by positivity
  have h22p : (0 : ℝ) < (2 : ℝ) ^ (2 * p_fp) := by positivity
  have hshr_scaled : |(intWordToInt (ramArithShr wPred (2 * p_fp) prodSum) : ℝ) / (2 : ℝ) ^ p_fp -
      ((intWordToInt alphaHat : ℝ) / (2 : ℝ) ^ p_fp * ((intWordToInt (curArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp)) +
       (intWordToInt betaHat : ℝ) / (2 : ℝ) ^ p_fp * ((intWordToInt (nextArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp)))| ≤
      (1 : ℝ) / (2 : ℝ) ^ p_fp := by
    have hpsR : (intWordToInt prodSum : ℝ) / (2 : ℝ) ^ (2 * p_fp) / (2 : ℝ) ^ p_fp =
        (intWordToInt alphaHat : ℝ) / (2 : ℝ) ^ p_fp * ((intWordToInt (curArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp)) +
        (intWordToInt betaHat : ℝ) / (2 : ℝ) ^ p_fp * ((intWordToInt (nextArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp)) := by
      rw [hps]; push_cast; field_simp [h2p.ne', h22p.ne']
    rw [← hpsR, ← sub_div, abs_div, abs_of_pos h2p]
    exact div_le_div_of_nonneg_right hshr.le h2p.le
  -- Bound bilinear error using `|α| + |β| < 1` contraction!
  have hcur_div : |(intWordToInt (curArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp)| ≤ B_cur := by
    rw [abs_div, abs_of_pos h22p, div_le_iff₀ h22p]; exact hcur_bd
  have hnext_div : |(intWordToInt (nextArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp)| ≤ B_next := by
    rw [abs_div, abs_of_pos h22p, div_le_iff₀ h22p]; exact hnext_bd
  have hbilin : |((intWordToInt alphaHat : ℝ) / (2 : ℝ) ^ p_fp * ((intWordToInt (curArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp)) +
        (intWordToInt betaHat : ℝ) / (2 : ℝ) ^ p_fp * ((intWordToInt (nextArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp))) -
      (α * Z_cur + β * Z_next)| ≤ max errCur errNext + (B_cur + B_next) / (2 : ℝ) ^ p_fp := by
    have hdecomp : ((intWordToInt alphaHat : ℝ) / (2 : ℝ) ^ p_fp * ((intWordToInt (curArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp)) +
          (intWordToInt betaHat : ℝ) / (2 : ℝ) ^ p_fp * ((intWordToInt (nextArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp))) -
        (α * Z_cur + β * Z_next) =
        (((intWordToInt alphaHat : ℝ) / (2 : ℝ) ^ p_fp - α) * ((intWordToInt (curArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp)) +
         ((intWordToInt betaHat : ℝ) / (2 : ℝ) ^ p_fp - β) * ((intWordToInt (nextArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp))) +
        (α * ((intWordToInt (curArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp) - Z_cur) +
         β * ((intWordToInt (nextArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp) - Z_next)) := by ring
    rw [hdecomp]
    have htri1 := abs_add_le
      (((intWordToInt alphaHat : ℝ) / (2 : ℝ) ^ p_fp - α) * ((intWordToInt (curArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp)) +
       ((intWordToInt betaHat : ℝ) / (2 : ℝ) ^ p_fp - β) * ((intWordToInt (nextArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp)))
      (α * ((intWordToInt (curArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp) - Z_cur) +
       β * ((intWordToInt (nextArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp) - Z_next))
    have hpart1 : |((intWordToInt alphaHat : ℝ) / (2 : ℝ) ^ p_fp - α) * ((intWordToInt (curArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp)) +
        ((intWordToInt betaHat : ℝ) / (2 : ℝ) ^ p_fp - β) * ((intWordToInt (nextArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp))| ≤
        (B_cur + B_next) / (2 : ℝ) ^ p_fp := by
      have ht := abs_add_le
        (((intWordToInt alphaHat : ℝ) / (2 : ℝ) ^ p_fp - α) * ((intWordToInt (curArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp)))
        (((intWordToInt betaHat : ℝ) / (2 : ℝ) ^ p_fp - β) * ((intWordToInt (nextArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp)))
      rw [abs_mul, abs_mul] at ht
      have hm1 := mul_le_mul hα_err hcur_div (abs_nonneg _) (by positivity)
      have hm2 := mul_le_mul hβ_err hnext_div (abs_nonneg _) (by positivity)
      have hadd : (1 : ℝ) / (2 : ℝ) ^ p_fp * B_cur + (1 : ℝ) / (2 : ℝ) ^ p_fp * B_next =
          (B_cur + B_next) / (2 : ℝ) ^ p_fp := by ring
      linarith only [ht, hm1, hm2, hadd]
    have hpart2 : |α * ((intWordToInt (curArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp) - Z_cur) +
        β * ((intWordToInt (nextArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp) - Z_next)| ≤ max errCur errNext := by
      have ht := abs_add_le
        (α * ((intWordToInt (curArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp) - Z_cur))
        (β * ((intWordToInt (nextArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp) - Z_next))
      rw [abs_mul, abs_mul] at ht
      have hm1 := mul_le_mul_of_nonneg_left (hcur_err.trans (le_max_left errCur errNext)) (abs_nonneg α)
      have hm2 := mul_le_mul_of_nonneg_left (hnext_err.trans (le_max_right errCur errNext)) (abs_nonneg β)
      have hmax_nn : 0 ≤ max errCur errNext := (abs_nonneg _).trans (hcur_err.trans (le_max_left _ _))
      have hmul : (|α| + |β|) * max errCur errNext ≤ 1 * max errCur errNext :=
        mul_le_mul_of_nonneg_right hcontract.le hmax_nn
      linarith only [ht, hm1, hm2, hmul]
    linarith only [htri1, hpart1, hpart2]
  have htri := abs_sub_le
    ((intWordToInt (ramArithShr wPred (2 * p_fp) prodSum) : ℝ) / (2 : ℝ) ^ p_fp)
    ((intWordToInt alphaHat : ℝ) / (2 : ℝ) ^ p_fp * ((intWordToInt (curArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp)) +
      (intWordToInt betaHat : ℝ) / (2 : ℝ) ^ p_fp * ((intWordToInt (nextArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp)))
    (α * Z_cur + β * Z_next)
  have hcomb : (B_cur + B_next) / (2 : ℝ) ^ p_fp + (1 : ℝ) / (2 : ℝ) ^ p_fp =
      (B_cur + B_next + 1) / (2 : ℝ) ^ p_fp := by ring
  linarith only [htri, hshr_scaled, hbilin, hcomb]

/-! ### 4E-1. Projection Lemmas for `ramFreshCtrlInit / Predict / Update / Step / Finalize` -/

private lemma ramFreshCtrlInit_aborted (r s M B0 B m0 e0 e_max p_fp : ℕ)
    (shots0 : FreshStepShots M B0 m0) (θ_cut0 : RatWord (sqRatWidth B0 m0 + 1)) :
    (ramFreshCtrlInit r s M B0 B m0 e0 e_max p_fp shots0 θ_cut0).val.aborted =
      (ramSafeRatAbortStep M (sqRatWidth B0 m0 + 1)
        (fun i => (ramStepReadoutTally B0 m0 e0 p_fp (shots0.b i) (shots0.c i)).val.sqRat) θ_cut0).val := by
  dsimp only [ramFreshCtrlInit, RAMComp.bind_val, RAMComp.pure_val]
  have hta : (fun i => ((RAMComp.buildArray M (Nat.clog 2 (max 2 M))
      (tallyWidth B0 m0 + signTallyWidth B0 + 2 * sqRatWidth B0 m0 +
        3 * readoutRatWidth B0 m0 e0 + p_fp + 8)
      fun i => ramStepReadoutTally B0 m0 e0 p_fp (shots0.b i) (shots0.c i)).val i).sqRat) =
      (fun i => (ramStepReadoutTally B0 m0 e0 p_fp (shots0.b i) (shots0.c i)).val.sqRat) :=
    funext fun i => congrArg StepReadoutTallyOut.sqRat (RAMComp.buildArray_val M _ _ _ i)
  rw [hta]

private lemma ramFreshCtrlInit_accCur (r s M B0 B m0 e0 e_max p_fp : ℕ)
    (shots0 : FreshStepShots M B0 m0) (θ_cut0 : RatWord (sqRatWidth B0 m0 + 1)) (i : Fin M) :
    (ramFreshCtrlInit r s M B0 B m0 e0 e_max p_fp shots0 θ_cut0).val.accCur i =
      (ramFreshCtrlInitCoord r s B0 m0 e0 e_max p_fp
        (ramStepReadoutTally B0 m0 e0 p_fp (shots0.b i) (shots0.c i)).val).val := by
  dsimp only [ramFreshCtrlInit, RAMComp.bind_val, RAMComp.pure_val]
  rw [RAMComp.buildArray_val]
  dsimp only [RAMComp.bind_val, RAMComp.ramReadFin]
  rw [RAMComp.buildArray_val]

private lemma ramFreshCtrlInit_accNext (r s M B0 B m0 e0 e_max p_fp : ℕ)
    (shots0 : FreshStepShots M B0 m0) (θ_cut0 : RatWord (sqRatWidth B0 m0 + 1)) (i : Fin M) :
    (ramFreshCtrlInit r s M B0 B m0 e0 e_max p_fp shots0 θ_cut0).val.accNext i =
      zeroWord (freshAccWidth r s e_max p_fp + 1) := by
  dsimp only [ramFreshCtrlInit, RAMComp.bind_val, RAMComp.pure_val]
  exact RAMComp.buildArray_val M _ _ _ i

private lemma ramFreshCtrlInit_hAcc (r s M B0 B m0 e0 e_max p_fp : ℕ)
    (shots0 : FreshStepShots M B0 m0) (θ_cut0 : RatWord (sqRatWidth B0 m0 + 1)) (i : Fin M) :
    (ramFreshCtrlInit r s M B0 B m0 e0 e_max p_fp shots0 θ_cut0).val.hAcc i =
      zeroWord (freshHAccWidth s B p_fp + 1) := by
  dsimp only [ramFreshCtrlInit, RAMComp.bind_val, RAMComp.pure_val]
  exact RAMComp.buildArray_val M _ _ _ i

private lemma ramFreshCtrlPredict_coeffs (r s M B e_max p_fp t : ℕ)
    (st : FreshCtrlState M (freshAccWidth r s e_max p_fp) (freshHAccWidth s B p_fp)) :
    (ramFreshCtrlPredict r s M B e_max p_fp t st).val.coeffs =
      (ramRotStepCoeffs r s p_fp (t / s) (t % s + 1)).val := by
  dsimp only [ramFreshCtrlPredict, RAMComp.bind_val, RAMComp.pure_val]

private lemma ramFreshCtrlPredict_curArr (r s M B e_max p_fp t : ℕ)
    (st : FreshCtrlState M (freshAccWidth r s e_max p_fp) (freshHAccWidth s B p_fp)) (i : Fin M) :
    (ramFreshCtrlPredict r s M B e_max p_fp t st).val.curArr i =
      if 0 < t ∧ t % s = 0 then st.accNext i else st.accCur i := by
  dsimp only [ramFreshCtrlPredict, RAMComp.bind_val, RAMComp.pure_val]
  split_ifs <;> rfl

private lemma ramFreshCtrlPredict_nextArr (r s M B e_max p_fp t : ℕ)
    (st : FreshCtrlState M (freshAccWidth r s e_max p_fp) (freshHAccWidth s B p_fp)) (i : Fin M) :
    (ramFreshCtrlPredict r s M B e_max p_fp t st).val.nextArr i =
      if 0 < t ∧ t % s = 0 then zeroWord (freshAccWidth r s e_max p_fp + 1) else st.accNext i := by
  dsimp only [ramFreshCtrlPredict, RAMComp.bind_val, RAMComp.pure_val]
  split_ifs
  · exact RAMComp.buildArray_val M _ _ _ i
  · rfl

private lemma ramFreshCtrlPredict_cHatHat (r s M B e_max p_fp t : ℕ)
    (st : FreshCtrlState M (freshAccWidth r s e_max p_fp) (freshHAccWidth s B p_fp)) (i : Fin M) :
    let pred := (ramFreshCtrlPredict r s M B e_max p_fp t st).val
    pred.cHatHat i = (ramFreshCtrlPredictCoord r s M e_max p_fp
      pred.coeffs.alphaHat pred.coeffs.betaHat pred.curArr pred.nextArr i).val := by
  dsimp only [ramFreshCtrlPredict, RAMComp.bind_val, RAMComp.pure_val]
  exact RAMComp.buildArray_val M _ _ _ i

private lemma ramFreshCtrlUpdate_aborted (r g s M B m_k e_k e_max p_fp q : ℕ)
    (pred : FreshStepPredictOut r s M e_max p_fp)
    (oldH : Fin M → BitWord (freshHAccWidth s B p_fp + 1)) (oldAb : Bool)
    (shots : FreshStepShots M B m_k) (θ_cut : RatWord (sqRatWidth B m_k + 1)) :
    (ramFreshCtrlUpdate r g s M B m_k e_k e_max p_fp q pred oldH oldAb shots θ_cut).val.aborted =
      (oldAb || (ramSafeRatAbortStep M (sqRatWidth B m_k + 1)
        (fun i => (ramStepReadoutTally B m_k e_k p_fp (shots.b i) (shots.c i)).val.sqRat) θ_cut).val) := by
  dsimp only [ramFreshCtrlUpdate, RAMComp.bind_val, RAMComp.pure_val, ramBOr_val]
  have hta : (fun i => ((RAMComp.buildArray M (Nat.clog 2 (max 2 M))
      (tallyWidth B m_k + signTallyWidth B + 2 * sqRatWidth B m_k +
        3 * readoutRatWidth B m_k e_k + p_fp + 8)
      fun i => ramStepReadoutTally B m_k e_k p_fp (shots.b i) (shots.c i)).val i).sqRat) =
      (fun i => (ramStepReadoutTally B m_k e_k p_fp (shots.b i) (shots.c i)).val.sqRat) :=
    funext fun i => congrArg StepReadoutTallyOut.sqRat (RAMComp.buildArray_val M _ _ _ i)
  rw [hta]

private lemma ramFreshCtrlUpdate_accCur (r g s M B m_k e_k e_max p_fp q : ℕ)
    (pred : FreshStepPredictOut r s M e_max p_fp)
    (oldH : Fin M → BitWord (freshHAccWidth s B p_fp + 1)) (oldAb : Bool)
    (shots : FreshStepShots M B m_k) (θ_cut : RatWord (sqRatWidth B m_k + 1)) (i : Fin M) :
    (ramFreshCtrlUpdate r g s M B m_k e_k e_max p_fp q pred oldH oldAb shots θ_cut).val.accCur i =
      (ramFreshCtrlUpdateAccCoord r s M B m_k e_k e_max p_fp pred.coeffs.p0Hat
        (fun i' => (ramStepReadoutTally B m_k e_k p_fp (shots.b i') (shots.c i')).val) pred.curArr i).val := by
  dsimp only [ramFreshCtrlUpdate, RAMComp.bind_val, RAMComp.pure_val]
  rw [RAMComp.buildArray_val]
  have hta : (RAMComp.buildArray M (Nat.clog 2 (max 2 M))
      (tallyWidth B m_k + signTallyWidth B + 2 * sqRatWidth B m_k +
        3 * readoutRatWidth B m_k e_k + p_fp + 8)
      fun i' => ramStepReadoutTally B m_k e_k p_fp (shots.b i') (shots.c i')).val =
      fun i' => (ramStepReadoutTally B m_k e_k p_fp (shots.b i') (shots.c i')).val :=
    funext (RAMComp.buildArray_val M _ _ _)
  rw [hta]

private lemma ramFreshCtrlUpdate_accNext (r g s M B m_k e_k e_max p_fp q : ℕ)
    (pred : FreshStepPredictOut r s M e_max p_fp)
    (oldH : Fin M → BitWord (freshHAccWidth s B p_fp + 1)) (oldAb : Bool)
    (shots : FreshStepShots M B m_k) (θ_cut : RatWord (sqRatWidth B m_k + 1)) (i : Fin M) :
    (ramFreshCtrlUpdate r g s M B m_k e_k e_max p_fp q pred oldH oldAb shots θ_cut).val.accNext i =
      (ramFreshCtrlUpdateAccCoord r s M B m_k e_k e_max p_fp pred.coeffs.p1Hat
        (fun i' => (ramStepReadoutTally B m_k e_k p_fp (shots.b i') (shots.c i')).val) pred.nextArr i).val := by
  dsimp only [ramFreshCtrlUpdate, RAMComp.bind_val, RAMComp.pure_val]
  rw [RAMComp.buildArray_val]
  have hta : (RAMComp.buildArray M (Nat.clog 2 (max 2 M))
      (tallyWidth B m_k + signTallyWidth B + 2 * sqRatWidth B m_k +
        3 * readoutRatWidth B m_k e_k + p_fp + 8)
      fun i' => ramStepReadoutTally B m_k e_k p_fp (shots.b i') (shots.c i')).val =
      fun i' => (ramStepReadoutTally B m_k e_k p_fp (shots.b i') (shots.c i')).val :=
    funext (RAMComp.buildArray_val M _ _ _)
  rw [hta]

private lemma ramFreshCtrlUpdate_hAcc (r g s M B m_k e_k e_max p_fp q : ℕ)
    (pred : FreshStepPredictOut r s M e_max p_fp)
    (oldH : Fin M → BitWord (freshHAccWidth s B p_fp + 1)) (oldAb : Bool)
    (shots : FreshStepShots M B m_k) (θ_cut : RatWord (sqRatWidth B m_k + 1)) (i : Fin M) :
    (ramFreshCtrlUpdate r g s M B m_k e_k e_max p_fp q pred oldH oldAb shots θ_cut).val.hAcc i =
      if q + 1 = g then
        (ramFreshCtrlUpdateHCoord r s M B m_k e_k p_fp pred.coeffs.p1Hat
          (fun i' => (ramStepReadoutTally B m_k e_k p_fp (shots.b i') (shots.c i')).val) oldH i).val
      else oldH i := by
  dsimp only [ramFreshCtrlUpdate, RAMComp.bind_val, RAMComp.pure_val]
  split_ifs
  · rw [RAMComp.buildArray_val]
    have hta : (RAMComp.buildArray M (Nat.clog 2 (max 2 M))
        (tallyWidth B m_k + signTallyWidth B + 2 * sqRatWidth B m_k +
          3 * readoutRatWidth B m_k e_k + p_fp + 8)
        fun i' => ramStepReadoutTally B m_k e_k p_fp (shots.b i') (shots.c i')).val =
        fun i' => (ramStepReadoutTally B m_k e_k p_fp (shots.b i') (shots.c i')).val :=
      funext (RAMComp.buildArray_val M _ _ _)
    rw [hta]
  · rfl

private lemma ramFreshCtrlFinalizeCoord_val (r g s M B aStar p_fp p_out : ℕ)
    (hAcc : Fin M → BitWord (freshHAccWidth s B p_fp + 1)) (σ : PeelingSigns M) (i : Fin M) :
    let wF := freshHFinWidth r s B aStar p_fp
    let hRat := freshFinalizeRat r g s B aStar p_fp (hAcc i)
    (ramFreshCtrlFinalizeCoord r g s M B aStar p_fp p_out hAcc σ i).val =
      (hRat, (ramRatRoundToDyadic wF p_out hRat).val,
       xor (σ i) (!(ramRatCmp (wF + 1) hRat ⟨natToWord (wF + 1) 1, natToWord (wF + 1) 4⟩).val)) := by
  dsimp only [ramFreshCtrlFinalizeCoord, RAMComp.bind_val, RAMComp.pure_val,
    RAMComp.ramReadFin, ramBNot_val, ramBXor_val]

private lemma ramFreshCtrlFinalize_val_fields {e_max : ℕ} (r g s M B aStar p_fp p_out : ℕ)
    (st : FreshCtrlState M (freshAccWidth r s e_max p_fp) (freshHAccWidth s B p_fp))
    (σ : PeelingSigns M) (i : Fin M) :
    let out := (ramFreshCtrlFinalize r g s M B aStar p_fp p_out st σ).val
    let wF := freshHFinWidth r s B aStar p_fp
    out.hHatRat i = freshFinalizeRat r g s B aStar p_fp (st.hAcc i) ∧
    out.hHatHat i = (ramRatRoundToDyadic wF p_out (out.hHatRat i)).val ∧
    out.nextSigns i = xor (σ i) (!(ramRatCmp (wF + 1) (out.hHatRat i)
      ⟨natToWord (wF + 1) 1, natToWord (wF + 1) 4⟩).val) := by
  intro out wF
  have h1 : out.hHatRat i = freshFinalizeRat r g s B aStar p_fp (st.hAcc i) := by
    dsimp only [out, ramFreshCtrlFinalize, RAMComp.bind_val, RAMComp.pure_val]
    rw [RAMComp.buildArray_val, ramFreshCtrlFinalizeCoord_val]
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]
    dsimp only [out, ramFreshCtrlFinalize, RAMComp.bind_val, RAMComp.pure_val]
    rw [RAMComp.buildArray_val, ramFreshCtrlFinalizeCoord_val]
  · rw [h1]
    dsimp only [out, ramFreshCtrlFinalize, RAMComp.bind_val, RAMComp.pure_val]
    rw [RAMComp.buildArray_val, ramFreshCtrlFinalizeCoord_val]

/-! ### 4E-2. Modular Per-Coordinate & Prefix Invariant Lemmas -/

private lemma freshHAccWidth_bound (s B p_fp : ℕ) :
    (2 * (s : ℤ) * (B : ℤ)) * (2 ^ p_fp : ℤ) < (2 ^ freshHAccWidth s B p_fp : ℤ) := by
  let cH := Nat.clog 2 (2 * s * B + 1)
  have hcH : (2 * s * B + 1 : ℤ) ≤ (2 ^ cH : ℤ) := by
    dsimp only [cH]; exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (2 * s * B + 1)
  have hlt : 2 * (s : ℤ) * (B : ℤ) < (2 ^ cH : ℤ) := by linarith only [hcH]
  have hm : 2 * (s : ℤ) * (B : ℤ) * (2 ^ p_fp : ℤ) < (2 ^ (cH + p_fp) : ℤ) := by
    rw [pow_add]; exact mul_lt_mul_of_pos_right hlt (by positivity)
  have hle : (2 ^ (cH + p_fp) : ℤ) ≤ (2 ^ freshHAccWidth s B p_fp : ℤ) :=
    pow_le_pow_right₀ (by norm_num) (by unfold freshHAccWidth; dsimp only [cH]; omega)
  linarith only [hm, hle]

private lemma ramFreshCtrlInitCoord_spec {r s B0 m0 e0 e_max p_fp : ℕ}
    (hr1 : 1 ≤ r) (tally : StepReadoutTallyOut B0 m0 e0 p_fp) {y0 : ℝ}
    (hy0_bd : |y0| ≤ (2 : ℝ) ^ e_max)
    (hy0_err : |(intWordToInt tally.yHat : ℝ) / (2 : ℝ) ^ p_fp - y0| ≤ (1 : ℝ) / (2 : ℝ) ^ p_fp) :
    let res := (ramFreshCtrlInitCoord r s B0 m0 e0 e_max p_fp tally).val
    |(intWordToInt res : ℝ) / (2 : ℝ) ^ (2 * p_fp) - (4 * (r : ℝ)) * y0| ≤ (4 * (r : ℝ)) / (2 : ℝ) ^ p_fp ∧
    |intWordToInt res| ≤ (4 * (r : ℤ)) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) := by
  intro res
  let wAcc := freshAccWidth r s e_max p_fp
  let w4r := Nat.clog 2 (4 * r + 1) + 2
  have hAccBound := freshAccWidth_bound r s e_max p_fp
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p_fp := by positivity
  have h4r_lt_c : 4 * r < 2 ^ Nat.clog 2 (4 * r + 1) := by
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (4 * r + 1); omega
  have h4r_lt_w4r : 4 * r < 2 ^ w4r :=
    lt_trans h4r_lt_c (Nat.pow_lt_pow_right (by omega) (by dsimp only [w4r]; omega))
  have hw4r_sh : w4r + p_fp ≤ wAcc + 1 := by
    have hc_le : Nat.clog 2 (4 * r + 1) ≤ Nat.clog 2 (4 * r + 4 * s + 1) :=
      Nat.clog_mono_right 2 (by omega)
    dsimp only [w4r, wAcc, freshAccWidth]; omega
  have hw4r_nat : wordToNat (zeroPadShl w4r p_fp (wAcc + 1) (natToWord w4r (4 * r))) = 2 ^ p_fp * (4 * r) := by
    rw [wordToNat_zeroPadShl w4r p_fp (wAcc + 1) hw4r_sh, wordToNat_natToWord_of_lt h4r_lt_w4r]
  have hw4r_lt_wAcc : 2 ^ p_fp * (4 * r) < 2 ^ wAcc := by
    have h1 : 2 ^ p_fp * (4 * r) < 2 ^ p_fp * 2 ^ Nat.clog 2 (4 * r + 1) :=
      Nat.mul_lt_mul_of_pos_left h4r_lt_c (by positivity)
    have h2 : Nat.clog 2 (4 * r + 1) ≤ Nat.clog 2 (4 * r + 4 * s + 1) :=
      Nat.clog_mono_right 2 (by omega)
    rw [← pow_add] at h1
    exact lt_trans h1 (Nat.pow_lt_pow_right (by omega) (by dsimp only [wAcc, freshAccWidth]; omega))
  have hw4r_int : intWordToInt (zeroPadShl w4r p_fp (wAcc + 1) (natToWord w4r (4 * r))) =
      (2 ^ p_fp : ℤ) * (4 * (r : ℤ)) := by
    refine intWordToInt_eq_of_mod_local _ _
      (by have h1 : (0 : ℤ) ≤ (2 ^ wAcc : ℤ) := by positivity
          have h2 : (0 : ℤ) ≤ (2 ^ p_fp : ℤ) * (4 * (r : ℤ)) := by positivity
          linarith only [h1, h2])
      (by exact_mod_cast hw4r_lt_wAcc) ?_
    rw [hw4r_nat]; push_cast; rfl
  have hyHat_int : |intWordToInt tally.yHat| ≤ ((2 ^ e_max : ℤ) + 1) * (2 ^ p_fp : ℤ) := by
    have := intWordToInt_abs_le_of_approx tally.yHat (B := 2 ^ e_max)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hy0_bd) hy0_err
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
  have hprod_bd : |(2 ^ p_fp : ℤ) * (4 * (r : ℤ)) * intWordToInt tally.yHat| ≤
      (4 * (r : ℤ)) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 ^ p_fp : ℤ) * (4 * (r : ℤ)))]
    have hm := mul_le_mul_of_nonneg_left hyHat_int (by positivity : (0 : ℤ) ≤ (2 ^ p_fp : ℤ) * (4 * (r : ℤ)))
    have hpow : (2 ^ p_fp : ℤ) * (2 ^ p_fp : ℤ) = (2 ^ (2 * p_fp) : ℤ) := by
      rw [← pow_add]; congr 1; omega
    calc (2 ^ p_fp : ℤ) * (4 * (r : ℤ)) * |intWordToInt tally.yHat|
        ≤ (2 ^ p_fp : ℤ) * (4 * (r : ℤ)) * (((2 ^ e_max : ℤ) + 1) * (2 ^ p_fp : ℤ)) := hm
      _ = 4 * (r : ℤ) * ((2 ^ e_max : ℤ) + 1) * ((2 ^ p_fp : ℤ) * (2 ^ p_fp : ℤ)) := by ring
      _ = 4 * (r : ℤ) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) := by rw [hpow]
  have hprod_lt : |(2 ^ p_fp : ℤ) * (4 * (r : ℤ)) * intWordToInt tally.yHat| < (2 ^ wAcc : ℤ) := by
    have hle : (4 * (r : ℤ)) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) ≤
        ((4 * r + 4 * s : ℕ) : ℤ) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) := by
      have h4r_le : 4 * (r : ℤ) ≤ ((4 * r + 4 * s : ℕ) : ℤ) := by exact_mod_cast (show 4 * r ≤ 4 * r + 4 * s by omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4r_le (by positivity)) (by positivity)
    linarith only [hprod_bd, hle, hAccBound]
  have hyHat_lt : |intWordToInt tally.yHat| < (2 ^ wAcc : ℤ) := by
    have h1 : ((2 ^ e_max : ℤ) + 1) * (2 ^ p_fp : ℤ) ≤
        ((4 * r + 4 * s : ℕ) : ℤ) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) := by
      have h4rs : (1 : ℤ) ≤ ((4 * r + 4 * s : ℕ) : ℤ) := by exact_mod_cast (show 1 ≤ 4 * r + 4 * s by omega)
      have h2p_le : (2 ^ p_fp : ℤ) ≤ (2 ^ (2 * p_fp) : ℤ) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hm1 : ((2 ^ e_max : ℤ) + 1) ≤ ((4 * r + 4 * s : ℕ) : ℤ) * ((2 ^ e_max : ℤ) + 1) :=
        le_mul_of_one_le_left (by positivity) h4rs
      exact mul_le_mul hm1 h2p_le (by positivity) (by positivity)
    linarith only [hyHat_int, h1, hAccBound]
  have hyExt : intWordToInt (resizeSigned (readoutRatWidth B0 m0 e0 + p_fp + 1) wAcc tally.yHat) =
      intWordToInt tally.yHat :=
    intWordToInt_resizeSigned _ wAcc _ (abs_lt.mp hyHat_lt).1.le (abs_lt.mp hyHat_lt).2
  have hres_val : intWordToInt res = (2 ^ p_fp : ℤ) * (4 * (r : ℤ)) * intWordToInt tally.yHat := by
    dsimp only [res, ramFreshCtrlInitCoord]
    dsimp only [wAcc, w4r] at hw4r_int hyExt hprod_lt
    rw [ramIntMulTrunc_val _ _
      (by rw [hw4r_int, hyExt]; exact (abs_lt.mp hprod_lt).1.le)
      (by rw [hw4r_int, hyExt]; exact (abs_lt.mp hprod_lt).2), hw4r_int, hyExt]
  refine ⟨?_, by rw [hres_val]; exact hprod_bd⟩
  rw [hres_val]
  have hrew : (((2 ^ p_fp : ℤ) * (4 * (r : ℤ)) * intWordToInt tally.yHat : ℤ) : ℝ) /
        (2 : ℝ) ^ (2 * p_fp) - 4 * (r : ℝ) * y0 =
      (4 * (r : ℝ)) * ((intWordToInt tally.yHat : ℝ) / (2 : ℝ) ^ p_fp - y0) := by
    have hpow : (2 : ℝ) ^ (2 * p_fp) = (2 : ℝ) ^ p_fp * (2 : ℝ) ^ p_fp := by
      rw [← pow_add]; congr 1; omega
    push_cast; rw [hpow]; field_simp [h2p_pos.ne']
  rw [hrew, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (r : ℝ))]
  have hm := mul_le_mul_of_nonneg_left hy0_err (by positivity : (0 : ℝ) ≤ 4 * (r : ℝ))
  have heq : 4 * (r : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ p_fp) = (4 * (r : ℝ)) / (2 : ℝ) ^ p_fp := by ring
  linarith only [hm, heq]

private lemma ramFreshCtrlUpdateAccCoord_spec {r s M B m_k e_k e_max p_fp : ℕ}
    (hr1 : 1 ≤ r)
    (pHat : BitWord (rotGeomWidth r s + p_fp + 2))
    (tallies : Fin M → StepReadoutTallyOut B m_k e_k p_fp)
    (arr : Fin M → BitWord (freshAccWidth r s e_max p_fp + 1)) (i : Fin M)
    {pReal yReal zOld : ℝ} {base_cnt base_r : ℕ}
    (hcnt_le : base_r + 2 * (base_cnt + 1) ≤ 4 * r + 4 * s)
    (hp_abs : |pReal| < 1)
    (hp_err : |(intWordToInt pHat : ℝ) / (2 : ℝ) ^ p_fp - pReal| ≤ (1 : ℝ) / (2 : ℝ) ^ p_fp)
    (hy_bd : |yReal| ≤ (2 : ℝ) ^ e_max)
    (hy_err : |(intWordToInt (tallies i).yHat : ℝ) / (2 : ℝ) ^ p_fp - yReal| ≤ (1 : ℝ) / (2 : ℝ) ^ p_fp)
    (harr_err : |(intWordToInt (arr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp) - zOld| ≤
      ((base_r : ℝ) + (base_cnt : ℝ) * ((2 : ℝ) ^ e_max + 2)) / (2 : ℝ) ^ p_fp)
    (harr_bd : |intWordToInt (arr i)| ≤
      ((base_r : ℤ) + 2 * (base_cnt : ℤ)) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ)) :
    let res := (ramFreshCtrlUpdateAccCoord r s M B m_k e_k e_max p_fp pHat tallies arr i).val
    |(intWordToInt res : ℝ) / (2 : ℝ) ^ (2 * p_fp) - (zOld + pReal * yReal)| ≤
      ((base_r : ℝ) + ((base_cnt + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ e_max + 2)) / (2 : ℝ) ^ p_fp ∧
    |intWordToInt res| ≤
      ((base_r : ℤ) + 2 * ((base_cnt + 1 : ℕ) : ℤ)) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) := by
  intro res
  let wAcc := freshAccWidth r s e_max p_fp
  have hAccBound := freshAccWidth_bound r s e_max p_fp
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p_fp := by positivity
  have hp_int : |intWordToInt pHat| ≤ 2 * (2 ^ p_fp : ℤ) := by
    have := intWordToInt_abs_le_of_approx pHat (B := 1) (by simpa using hp_abs.le) hp_err
    simpa only [Nat.cast_one, one_add_one_eq_two] using this
  have hyHat_int : |intWordToInt (tallies i).yHat| ≤ ((2 ^ e_max : ℤ) + 1) * (2 ^ p_fp : ℤ) := by
    have := intWordToInt_abs_le_of_approx (tallies i).yHat (B := 2 ^ e_max)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hy_bd) hy_err
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
  have h4rs2 : (2 : ℤ) ≤ ((4 * r + 4 * s : ℕ) : ℤ) := by exact_mod_cast (show 2 ≤ 4 * r + 4 * s by omega)
  have h4rs1 : (1 : ℤ) ≤ ((4 * r + 4 * s : ℕ) : ℤ) := by linarith only [h4rs2]
  have hp_lt_wAcc : |intWordToInt pHat| < (2 ^ wAcc : ℤ) := by
    have h1 : 2 * (2 ^ p_fp : ℤ) ≤ ((4 * r + 4 * s : ℕ) : ℤ) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) := by
      have h2p_le : (2 ^ p_fp : ℤ) ≤ (2 ^ (2 * p_fp) : ℤ) := pow_le_pow_right₀ (by norm_num) (by omega)
      have he1 : (1 : ℤ) ≤ (2 ^ e_max : ℤ) + 1 := by
        have : (0 : ℤ) ≤ (2 ^ e_max : ℤ) := by positivity
        omega
      have hm1 : (2 : ℤ) ≤ ((4 * r + 4 * s : ℕ) : ℤ) * ((2 ^ e_max : ℤ) + 1) :=
        h4rs2.trans (le_mul_of_one_le_right (by positivity) he1)
      exact mul_le_mul hm1 h2p_le (by positivity) (by positivity)
    linarith only [hp_int, h1, hAccBound]
  have hy_lt_wAcc : |intWordToInt (tallies i).yHat| < (2 ^ wAcc : ℤ) := by
    have h1 : ((2 ^ e_max : ℤ) + 1) * (2 ^ p_fp : ℤ) ≤
        ((4 * r + 4 * s : ℕ) : ℤ) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) := by
      have h2p_le : (2 ^ p_fp : ℤ) ≤ (2 ^ (2 * p_fp) : ℤ) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hm1 : (2 ^ e_max : ℤ) + 1 ≤ ((4 * r + 4 * s : ℕ) : ℤ) * ((2 ^ e_max : ℤ) + 1) :=
        le_mul_of_one_le_left (by positivity) h4rs1
      exact mul_le_mul hm1 h2p_le (by positivity) (by positivity)
    linarith only [hyHat_int, h1, hAccBound]
  have hprod_bd : |intWordToInt pHat * intWordToInt (tallies i).yHat| ≤
      2 * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) := by
    rw [abs_mul]
    have hm := mul_le_mul hp_int hyHat_int (abs_nonneg _) (by positivity)
    have hpow : (2 ^ p_fp : ℤ) * (2 ^ p_fp : ℤ) = (2 ^ (2 * p_fp) : ℤ) := by
      rw [← pow_add]; congr 1; omega
    calc |intWordToInt pHat| * |intWordToInt (tallies i).yHat|
        ≤ 2 * (2 ^ p_fp : ℤ) * (((2 ^ e_max : ℤ) + 1) * (2 ^ p_fp : ℤ)) := hm
      _ = 2 * ((2 ^ e_max : ℤ) + 1) * ((2 ^ p_fp : ℤ) * (2 ^ p_fp : ℤ)) := by ring
      _ = 2 * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) := by rw [hpow]
  have hprod_lt : |intWordToInt pHat * intWordToInt (tallies i).yHat| < (2 ^ wAcc : ℤ) := by
    have hle : 2 * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) ≤
        ((4 * r + 4 * s : ℕ) : ℤ) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4rs2 (by positivity)) (by positivity)
    linarith only [hprod_bd, hle, hAccBound]
  have hsum_bd : |intWordToInt (arr i) + intWordToInt pHat * intWordToInt (tallies i).yHat| ≤
      ((base_r : ℤ) + 2 * ((base_cnt + 1 : ℕ) : ℤ)) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) := by
    have htri := abs_add_le (intWordToInt (arr i)) (intWordToInt pHat * intWordToInt (tallies i).yHat)
    have hadd : ((base_r : ℤ) + 2 * (base_cnt : ℤ)) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) +
        2 * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) =
        ((base_r : ℤ) + 2 * ((base_cnt + 1 : ℕ) : ℤ)) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) := by
      push_cast; ring
    linarith only [htri, harr_bd, hprod_bd, hadd]
  have hsum_lt : |intWordToInt (arr i) + intWordToInt pHat * intWordToInt (tallies i).yHat| < (2 ^ wAcc : ℤ) := by
    have hle : ((base_r : ℤ) + 2 * ((base_cnt + 1 : ℕ) : ℤ)) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) ≤
        ((4 * r + 4 * s : ℕ) : ℤ) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) := by
      have hcZ : (base_r : ℤ) + 2 * ((base_cnt + 1 : ℕ) : ℤ) ≤ ((4 * r + 4 * s : ℕ) : ℤ) := by
        exact_mod_cast hcnt_le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcZ (by positivity)) (by positivity)
    linarith only [hsum_bd, hle, hAccBound]
  have hpExt := intWordToInt_resizeSigned (rotGeomWidth r s + p_fp + 1) wAcc pHat
    (abs_lt.mp hp_lt_wAcc).1.le (abs_lt.mp hp_lt_wAcc).2
  have hyExt := intWordToInt_resizeSigned (readoutRatWidth B m_k e_k + p_fp + 1) wAcc
    (tallies i).yHat (abs_lt.mp hy_lt_wAcc).1.le (abs_lt.mp hy_lt_wAcc).2
  have hres_int : intWordToInt res = intWordToInt (arr i) + intWordToInt pHat * intWordToInt (tallies i).yHat := by
    dsimp only [res, ramFreshCtrlUpdateAccCoord, RAMComp.bind_val, RAMComp.ramReadFin]
    dsimp only [wAcc] at hpExt hyExt hprod_lt hsum_lt
    have hmul_val : intWordToInt (ramIntMulTrunc (freshAccWidth r s e_max p_fp)
        (resizeSigned (rotGeomWidth r s + p_fp + 1) (freshAccWidth r s e_max p_fp) pHat)
        (resizeSigned (readoutRatWidth B m_k e_k + p_fp + 1) (freshAccWidth r s e_max p_fp) (tallies i).yHat)).val =
        intWordToInt pHat * intWordToInt (tallies i).yHat := by
      rw [ramIntMulTrunc_val _ _ (by rw [hpExt, hyExt]; exact (abs_lt.mp hprod_lt).1.le)
        (by rw [hpExt, hyExt]; exact (abs_lt.mp hprod_lt).2), hpExt, hyExt]
    rw [ramIntAddTrunc_val _ _ (by rw [hmul_val]; exact (abs_lt.mp hsum_lt).1.le)
      (by rw [hmul_val]; exact (abs_lt.mp hsum_lt).2), hmul_val]
  refine ⟨?_, by rw [hres_int]; exact hsum_bd⟩
  rw [hres_int]
  have hpow : (2 : ℝ) ^ (2 * p_fp) = (2 : ℝ) ^ p_fp * (2 : ℝ) ^ p_fp := by
    rw [← pow_add]; congr 1; omega
  have hsplit : ((intWordToInt (arr i) + intWordToInt pHat * intWordToInt (tallies i).yHat : ℤ) : ℝ) /
        (2 : ℝ) ^ (2 * p_fp) - (zOld + pReal * yReal) =
      ((intWordToInt (arr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp) - zOld) +
      (((intWordToInt pHat : ℝ) / (2 : ℝ) ^ p_fp - pReal) *
          ((intWordToInt (tallies i).yHat : ℝ) / (2 : ℝ) ^ p_fp) +
        pReal * ((intWordToInt (tallies i).yHat : ℝ) / (2 : ℝ) ^ p_fp - yReal)) := by
    push_cast; rw [hpow]; field_simp [h2p_pos.ne']; ring
  rw [hsplit]
  have hyHat_div : |(intWordToInt (tallies i).yHat : ℝ) / (2 : ℝ) ^ p_fp| ≤ (2 : ℝ) ^ e_max + 1 := by
    rw [abs_div, abs_of_pos h2p_pos, div_le_iff₀ h2p_pos]
    have hcast : ((|intWordToInt (tallies i).yHat| : ℤ) : ℝ) ≤
        ((((2 ^ e_max : ℤ) + 1) * (2 ^ p_fp : ℤ) : ℤ) : ℝ) := by exact_mod_cast hyHat_int
    simpa only [Int.cast_abs, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using hcast
  have hterm_err : |((intWordToInt pHat : ℝ) / (2 : ℝ) ^ p_fp - pReal) *
        ((intWordToInt (tallies i).yHat : ℝ) / (2 : ℝ) ^ p_fp) +
      pReal * ((intWordToInt (tallies i).yHat : ℝ) / (2 : ℝ) ^ p_fp - yReal)| ≤
      ((2 : ℝ) ^ e_max + 2) / (2 : ℝ) ^ p_fp := by
    have ht := abs_add_le
      (((intWordToInt pHat : ℝ) / (2 : ℝ) ^ p_fp - pReal) *
        ((intWordToInt (tallies i).yHat : ℝ) / (2 : ℝ) ^ p_fp))
      (pReal * ((intWordToInt (tallies i).yHat : ℝ) / (2 : ℝ) ^ p_fp - yReal))
    rw [abs_mul, abs_mul] at ht
    have hm1 := mul_le_mul hp_err hyHat_div (abs_nonneg _) (by positivity)
    have hm2 := mul_le_mul hp_abs.le hy_err (abs_nonneg _) (by positivity)
    have hadd : (1 : ℝ) / (2 : ℝ) ^ p_fp * ((2 : ℝ) ^ e_max + 1) + 1 * ((1 : ℝ) / (2 : ℝ) ^ p_fp) =
        ((2 : ℝ) ^ e_max + 2) / (2 : ℝ) ^ p_fp := by ring
    linarith only [ht, hm1, hm2, hadd]
  have htri := abs_add_le
    ((intWordToInt (arr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp) - zOld)
    (((intWordToInt pHat : ℝ) / (2 : ℝ) ^ p_fp - pReal) *
        ((intWordToInt (tallies i).yHat : ℝ) / (2 : ℝ) ^ p_fp) +
      pReal * ((intWordToInt (tallies i).yHat : ℝ) / (2 : ℝ) ^ p_fp - yReal))
  have hadd : ((base_r : ℝ) + (base_cnt : ℝ) * ((2 : ℝ) ^ e_max + 2)) / (2 : ℝ) ^ p_fp +
      ((2 : ℝ) ^ e_max + 2) / (2 : ℝ) ^ p_fp =
      ((base_r : ℝ) + ((base_cnt + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ e_max + 2)) / (2 : ℝ) ^ p_fp := by
    push_cast; ring
  linarith only [htri, harr_err, hterm_err, hadd]

private lemma ramFreshCtrlUpdateHCoord_spec {r s M B m_k e_k p_fp : ℕ}
    (hs1 : 1 ≤ s) (hB : 1 ≤ B)
    (p1Hat : BitWord (rotGeomWidth r s + p_fp + 2))
    (tallies : Fin M → StepReadoutTallyOut B m_k e_k p_fp)
    (hArr : Fin M → BitWord (freshHAccWidth s B p_fp + 1)) (i : Fin M)
    {p1Real signReal hOld : ℝ} {nH_old : ℕ}
    (hnH_le : nH_old + 1 ≤ s)
    (hp1_abs : |p1Real| < 1)
    (hp1_err : |(intWordToInt p1Hat : ℝ) / (2 : ℝ) ^ p_fp - p1Real| ≤ (1 : ℝ) / (2 : ℝ) ^ p_fp)
    (hsgn_eq : (intWordToInt (tallies i).signSum : ℝ) = signReal)
    (hsgn_abs : |intWordToInt (tallies i).signSum| ≤ (B : ℤ))
    (hh_err : |(intWordToInt (hArr i) : ℝ) / (2 : ℝ) ^ p_fp - hOld| ≤ ((nH_old : ℝ) * (B : ℝ)) / (2 : ℝ) ^ p_fp)
    (hh_bd : |intWordToInt (hArr i)| ≤ 2 * (nH_old : ℤ) * (B : ℤ) * (2 ^ p_fp : ℤ)) :
    let res := (ramFreshCtrlUpdateHCoord r s M B m_k e_k p_fp p1Hat tallies hArr i).val
    |(intWordToInt res : ℝ) / (2 : ℝ) ^ p_fp - (hOld + p1Real * signReal)| ≤
      (((nH_old + 1 : ℕ) : ℝ) * (B : ℝ)) / (2 : ℝ) ^ p_fp ∧
    |intWordToInt res| ≤ 2 * ((nH_old + 1 : ℕ) : ℤ) * (B : ℤ) * (2 ^ p_fp : ℤ) := by
  intro res
  let wH := freshHAccWidth s B p_fp
  have hHBound := freshHAccWidth_bound s B p_fp
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p_fp := by positivity
  have hp1_int : |intWordToInt p1Hat| ≤ 2 * (2 ^ p_fp : ℤ) := by
    have := intWordToInt_abs_le_of_approx p1Hat (B := 1) (by simpa using hp1_abs.le) hp1_err
    simpa only [Nat.cast_one, one_add_one_eq_two] using this
  have hp1_lt_wH : |intWordToInt p1Hat| < (2 ^ wH : ℤ) := by
    have h1 : 2 * (2 ^ p_fp : ℤ) ≤ 2 * (s : ℤ) * (B : ℤ) * (2 ^ p_fp : ℤ) := by
      have hsb : (1 : ℤ) ≤ (s : ℤ) * (B : ℤ) := by exact_mod_cast Nat.mul_pos hs1 hB
      nlinarith only [hsb, show (0 : ℤ) < (2 ^ p_fp : ℤ) by positivity]
    linarith only [hp1_int, h1, hHBound]
  have hsgn_lt_wH : |intWordToInt (tallies i).signSum| < (2 ^ wH : ℤ) := by
    have h1 : (B : ℤ) ≤ 2 * (s : ℤ) * (B : ℤ) * (2 ^ p_fp : ℤ) := by
      have : (1 : ℤ) ≤ 2 * (s : ℤ) * (2 ^ p_fp : ℤ) := by
        have h2p1 : (1 : ℤ) ≤ (2 ^ p_fp : ℤ) := one_le_pow₀ (by norm_num)
        have hs1Z : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs1
        nlinarith only [h2p1, hs1Z]
      nlinarith only [this, show (0 : ℤ) ≤ (B : ℤ) by positivity]
    linarith only [hsgn_abs, h1, hHBound]
  have hprodH_bd : |intWordToInt p1Hat * intWordToInt (tallies i).signSum| ≤
      2 * (B : ℤ) * (2 ^ p_fp : ℤ) := by
    rw [abs_mul]
    have hm := mul_le_mul hp1_int hsgn_abs (abs_nonneg _) (by positivity)
    linarith only [hm, show 2 * (2 ^ p_fp : ℤ) * (B : ℤ) = 2 * (B : ℤ) * (2 ^ p_fp : ℤ) by ring]
  have hprodH_lt : |intWordToInt p1Hat * intWordToInt (tallies i).signSum| < (2 ^ wH : ℤ) := by
    have hs1Z : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs1
    have hle : 2 * (B : ℤ) * (2 ^ p_fp : ℤ) ≤ 2 * (s : ℤ) * (B : ℤ) * (2 ^ p_fp : ℤ) := by
      have hnn : (0 : ℤ) ≤ 2 * (B : ℤ) * (2 ^ p_fp : ℤ) := by positivity
      nlinarith only [hs1Z, hnn]
    linarith only [hprodH_bd, hle, hHBound]
  have hsumH_bd : |intWordToInt (hArr i) + intWordToInt p1Hat * intWordToInt (tallies i).signSum| ≤
      2 * ((nH_old + 1 : ℕ) : ℤ) * (B : ℤ) * (2 ^ p_fp : ℤ) := by
    have htri := abs_add_le (intWordToInt (hArr i)) (intWordToInt p1Hat * intWordToInt (tallies i).signSum)
    push_cast; linarith only [htri, hh_bd, hprodH_bd]
  have hsumH_lt : |intWordToInt (hArr i) + intWordToInt p1Hat * intWordToInt (tallies i).signSum| < (2 ^ wH : ℤ) := by
    have hle : 2 * ((nH_old + 1 : ℕ) : ℤ) * (B : ℤ) * (2 ^ p_fp : ℤ) ≤
        2 * (s : ℤ) * (B : ℤ) * (2 ^ p_fp : ℤ) := by
      have hnZ : ((nH_old + 1 : ℕ) : ℤ) ≤ (s : ℤ) := by exact_mod_cast hnH_le
      have hnn : (0 : ℤ) ≤ 2 * (B : ℤ) * (2 ^ p_fp : ℤ) := by positivity
      nlinarith only [hnZ, hnn]
    linarith only [hsumH_bd, hle, hHBound]
  have hpE := intWordToInt_resizeSigned (rotGeomWidth r s + p_fp + 1) wH p1Hat
    (abs_lt.mp hp1_lt_wH).1.le (abs_lt.mp hp1_lt_wH).2
  have hsE := intWordToInt_resizeSigned (signTallyWidth B) wH (tallies i).signSum
    (abs_lt.mp hsgn_lt_wH).1.le (abs_lt.mp hsgn_lt_wH).2
  have hres_int : intWordToInt res = intWordToInt (hArr i) + intWordToInt p1Hat * intWordToInt (tallies i).signSum := by
    dsimp only [res, ramFreshCtrlUpdateHCoord, RAMComp.bind_val, RAMComp.ramReadFin]
    dsimp only [wH] at hpE hsE hprodH_lt hsumH_lt
    have hmul_val : intWordToInt (ramIntMulTrunc (freshHAccWidth s B p_fp)
        (resizeSigned (rotGeomWidth r s + p_fp + 1) (freshHAccWidth s B p_fp) p1Hat)
        (resizeSigned (signTallyWidth B) (freshHAccWidth s B p_fp) (tallies i).signSum)).val =
        intWordToInt p1Hat * intWordToInt (tallies i).signSum := by
      rw [ramIntMulTrunc_val _ _ (by rw [hpE, hsE]; exact (abs_lt.mp hprodH_lt).1.le)
        (by rw [hpE, hsE]; exact (abs_lt.mp hprodH_lt).2), hpE, hsE]
    rw [ramIntAddTrunc_val _ _ (by rw [hmul_val]; exact (abs_lt.mp hsumH_lt).1.le)
      (by rw [hmul_val]; exact (abs_lt.mp hsumH_lt).2), hmul_val]
  refine ⟨?_, by rw [hres_int]; exact hsumH_bd⟩
  rw [hres_int]
  have hsplit : ((intWordToInt (hArr i) + intWordToInt p1Hat * intWordToInt (tallies i).signSum : ℤ) : ℝ) /
        (2 : ℝ) ^ p_fp - (hOld + p1Real * signReal) =
      ((intWordToInt (hArr i) : ℝ) / (2 : ℝ) ^ p_fp - hOld) +
      ((intWordToInt p1Hat : ℝ) / (2 : ℝ) ^ p_fp - p1Real) * (intWordToInt (tallies i).signSum : ℝ) := by
    rw [← hsgn_eq]; push_cast; field_simp [h2p_pos.ne']; ring
  rw [hsplit]
  have htri := abs_add_le
    ((intWordToInt (hArr i) : ℝ) / (2 : ℝ) ^ p_fp - hOld)
    (((intWordToInt p1Hat : ℝ) / (2 : ℝ) ^ p_fp - p1Real) * (intWordToInt (tallies i).signSum : ℝ))
  rw [abs_mul] at htri
  have hsgnR : |(intWordToInt (tallies i).signSum : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hsgn_abs
  have hm := mul_le_mul hp1_err hsgnR (abs_nonneg _) (by positivity)
  have hadd : ((nH_old : ℝ) * (B : ℝ)) / (2 : ℝ) ^ p_fp + (1 : ℝ) / (2 : ℝ) ^ p_fp * (B : ℝ) =
      (((nH_old + 1 : ℕ) : ℝ) * (B : ℝ)) / (2 : ℝ) ^ p_fp := by
    push_cast; ring
  linarith only [htri, hh_err, hm, hadd]

/-- Prefix invariant of the streaming O(1)-per-step controller after processing steps `0, ..., t`. -/
private def freshCtrlInv {r g M B e_max p_fp : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (avgAll yAll signAll : Fin (g * rotStep r γ + 1) → Fin M → ℝ)
    (θ_exact δ_thr : ℝ) (t : ℕ) (ht : t ≤ g * rotStep r γ)
    (st : FreshCtrlState M (freshAccWidth r (rotStep r γ) e_max p_fp)
      (freshHAccWidth (rotStep r γ) B p_fp)) : Prop :=
  let s := rotStep r γ
  have hs1 : 1 ≤ s := (rotStep_bounds (le_trans hg hgr) hγ0 hγ1).1
  let qt := freshStateTurn s t
  have hqt_lt : qt < g := by
    have ht' : t ≤ g * s := ht
    dsimp only [qt, freshStateTurn]
    split_ifs with h0
    · omega
    · exact (Nat.div_lt_iff_lt_mul hs1).mpr (by omega)
  let cCur : Fin (g + 1) := ⟨qt, by omega⟩
  let cNext : Fin (g + 1) := ⟨qt + 1, by omega⟩
  let baseR : ℕ := if qt = 0 then 4 * r else 0
  let Zsum : Fin (g + 1) → Fin M → ℝ := fun c i =>
    ∑ k ∈ Finset.univ.filter (fun k : Fin (g * s + 1) => k.val ≤ t), rotp r g γ k c * yAll k i
  let Hsum : Fin M → ℝ := fun i =>
    ∑ k ∈ Finset.univ.filter (fun k : Fin (g * s + 1) => (g - 1) * s < k.val ∧ k.val ≤ t),
      rotp r g γ k ⟨g, Nat.lt_succ_self g⟩ * signAll k i
  let nH : ℕ := if (g - 1) * s < t then t - (g - 1) * s else 0
  (∀ i : Fin M,
    |(intWordToInt (st.accCur i) : ℝ) / (2 : ℝ) ^ (2 * p_fp) - Zsum cCur i| ≤
      ((baseR : ℝ) + (freshCurCount s t : ℝ) * ((2 : ℝ) ^ e_max + 2)) / (2 : ℝ) ^ p_fp ∧
    |intWordToInt (st.accCur i)| ≤
      ((baseR : ℤ) + 2 * (freshCurCount s t : ℤ)) *
        ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) ∧
    |(intWordToInt (st.accNext i) : ℝ) / (2 : ℝ) ^ (2 * p_fp) - Zsum cNext i| ≤
      ((freshNextCount s t : ℝ) * ((2 : ℝ) ^ e_max + 2)) / (2 : ℝ) ^ p_fp ∧
    |intWordToInt (st.accNext i)| ≤
      (2 * (freshNextCount s t : ℤ)) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) ∧
    |(intWordToInt (st.hAcc i) : ℝ) / (2 : ℝ) ^ p_fp - Hsum i| ≤
      ((nH : ℝ) * (B : ℝ)) / (2 : ℝ) ^ p_fp ∧
    |intWordToInt (st.hAcc i)| ≤ 2 * (nH : ℤ) * (B : ℤ) * (2 ^ p_fp : ℤ)) ∧
  (st.aborted = true → ∃ k : Fin (g * s + 1), k.val ≤ t ∧ ∃ i : Fin M, θ_exact < (avgAll k i) ^ 2) ∧
  (st.aborted = false → ∀ (k : Fin (g * s + 1)), k.val ≤ t → ∀ i : Fin M, (avgAll k i) ^ 2 ≤ θ_exact + δ_thr)

private lemma ramFreshCtrlInit_spec {r g M B0 B m0 e0 e_max p_fp : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hB0 : 1 ≤ B0) (he0 : e0 ≤ e_max)
    (shots0 : FreshStepShots M B0 m0) (θ_cut0 : RatWord (sqRatWidth B0 m0 + 1))
    (avgAll yAll signAll : Fin (g * rotStep r γ + 1) → Fin M → ℝ)
    (havg0 : ∀ i, avgAll ⟨0, Nat.zero_lt_succ _⟩ i = stepAvgOfShots shots0 i)
    (hy0 : ∀ i, yAll ⟨0, Nat.zero_lt_succ _⟩ i = stepYOfShots e0 shots0 i)
    {θ_exact δ_thr : ℝ}
    (hθ0_den : 0 < wordToNat θ_cut0.den)
    (hθ0_lo : θ_exact ≤ ratWordToReal θ_cut0) (hθ0_hi : ratWordToReal θ_cut0 ≤ θ_exact + δ_thr) :
    freshCtrlInv (B := B) (e_max := e_max) (p_fp := p_fp) hg hgr hγ0 hγ1
      avgAll yAll signAll θ_exact δ_thr 0 (Nat.zero_le _)
      (ramFreshCtrlInit r (rotStep r γ) M B0 B m0 e0 e_max p_fp shots0 θ_cut0).val := by
  let s := rotStep r γ
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hsp0 : ∀ i : Fin M,
      0 < wordToNat (ramStepReadoutTally B0 m0 e0 p_fp (shots0.b i) (shots0.c i)).val.sqRat.den ∧
      ratWordToReal (ramStepReadoutTally B0 m0 e0 p_fp (shots0.b i) (shots0.c i)).val.sqRat =
        (stepAvgOfShots shots0 i) ^ 2 ∧
      |(intWordToInt (ramStepReadoutTally B0 m0 e0 p_fp (shots0.b i) (shots0.c i)).val.yHat : ℝ) / (2 : ℝ) ^ p_fp -
        stepYOfShots e0 shots0 i| ≤ (1 : ℝ) / (2 : ℝ) ^ p_fp := fun i => by
    have h := ramStepReadoutTally_spec (e_k := e0) (p_fp := p_fp) hB0 (shots0.b i) (shots0.c i)
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩
  have hab0 := ramSafeRatAbortStep_spec
    (fun i => (ramStepReadoutTally B0 m0 e0 p_fp (shots0.b i) (shots0.c i)).val.sqRat) θ_cut0
    (fun i => (hsp0 i).1) hθ0_den hθ0_lo hθ0_hi
  have hZ0 : ∀ (c : Fin (g + 1)) (i : Fin M),
      ∑ k ∈ Finset.univ.filter (fun k : Fin (g * s + 1) => k.val ≤ 0), rotp r g γ k c * yAll k i =
        if c.val = 0 then (4 * (r : ℝ)) * stepYOfShots e0 shots0 i else 0 := fun c i => by
    have hfilt : Finset.univ.filter (fun k : Fin (g * s + 1) => k.val ≤ 0) = {⟨0, Nat.zero_lt_succ _⟩} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_singleton, hy0 i]
    have hp0 : rotp r g γ ⟨0, Nat.zero_lt_succ _⟩ c = if c.val = 0 then (4 * (r : ℝ)) else 0 := by
      simp [rotp, rotP]
    rw [hp0]; split_ifs <;> ring
  have hH0 : ∀ i : Fin M,
      ∑ k ∈ Finset.univ.filter (fun k : Fin (g * s + 1) => (g - 1) * s < k.val ∧ k.val ≤ 0),
        rotp r g γ k ⟨g, Nat.lt_succ_self g⟩ * signAll k i = 0 := fun i => by
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega
  unfold freshCtrlInv
  dsimp only
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have hqt0 : freshStateTurn (rotStep r γ) 0 = 0 := rfl
    have hcur0 : freshCurCount (rotStep r γ) 0 = 0 := by simp [freshCurCount, freshStateTurn]
    have hnext0 : freshNextCount (rotStep r γ) 0 = 0 := rfl
    have hinit := ramFreshCtrlInitCoord_spec (r := r) (s := rotStep r γ) (e_max := e_max) hr1
      (ramStepReadoutTally B0 m0 e0 p_fp (shots0.b i) (shots0.c i)).val
      (abs_stepYOfShots_le hB0 he0 shots0 i) (hsp0 i).2.2
    dsimp only [s] at hZ0 hH0
    simp only [hqt0, hcur0, hnext0, ↓reduceIte, Nat.not_lt_zero, Nat.cast_zero, zero_mul, add_zero,
      mul_zero, zero_div, Nat.cast_mul, Nat.cast_ofNat]
    rw [ramFreshCtrlInit_accCur, ramFreshCtrlInit_accNext, ramFreshCtrlInit_hAcc,
      hZ0 ⟨0, by omega⟩ i, hZ0 ⟨1, by omega⟩ i, hH0 i]
    simp only [↓reduceIte, Nat.one_ne_zero]
    refine ⟨hinit.1, hinit.2, ?_, ?_, ?_, ?_⟩
    · rw [intWordToInt_zeroWord]; simp
    · rw [intWordToInt_zeroWord, abs_zero]
    · rw [intWordToInt_zeroWord]; simp
    · rw [intWordToInt_zeroWord, abs_zero]
  · intro hab
    rw [ramFreshCtrlInit_aborted] at hab
    obtain ⟨i, hi⟩ := hab0.1 hab
    rw [(hsp0 i).2.1, ← havg0 i] at hi
    exact ⟨⟨0, Nat.zero_lt_succ _⟩, le_rfl, i, hi⟩
  · intro hno k hk i
    rw [ramFreshCtrlInit_aborted] at hno
    have hk0 : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (Nat.eq_zero_of_le_zero hk)
    have hle := hab0.2 hno i
    rw [(hsp0 i).2.1, ← havg0 i] at hle
    rwa [hk0]

private lemma ramFreshCtrlPredict_shift_spec {r g M B e_max p_fp : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {avgAll yAll signAll : Fin (g * rotStep r γ + 1) → Fin M → ℝ}
    {θ_exact δ_thr : ℝ} {t : ℕ} (ht_lt : t < g * rotStep r γ)
    {st : FreshCtrlState M (freshAccWidth r (rotStep r γ) e_max p_fp)
      (freshHAccWidth (rotStep r γ) B p_fp)}
    (hinv : freshCtrlInv hg hgr hγ0 hγ1 avgAll yAll signAll θ_exact δ_thr t (Nat.le_of_lt ht_lt) st) :
    let s := rotStep r γ
    let q := t / s
    have hs1 : 1 ≤ s := (rotStep_bounds (le_trans hg hgr) hγ0 hγ1).1
    have hq_lt : q < g := (Nat.div_lt_iff_lt_mul hs1).mpr ht_lt
    let baseR : ℕ := if q = 0 then 4 * r else 0
    let curCntPrev : ℕ := if q = 0 then t else s + t % s
    let nextCntPrev : ℕ := t % s
    let pred := (ramFreshCtrlPredict r s M B e_max p_fp t st).val
    let Zsum : Fin (g + 1) → Fin M → ℝ := fun c i =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin (g * s + 1) => k.val ≤ t), rotp r g γ k c * yAll k i
    ∀ i : Fin M,
      |(intWordToInt (pred.curArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp) - Zsum ⟨q, by omega⟩ i| ≤
        ((baseR : ℝ) + (curCntPrev : ℝ) * ((2 : ℝ) ^ e_max + 2)) / (2 : ℝ) ^ p_fp ∧
      |intWordToInt (pred.curArr i)| ≤
        ((baseR : ℤ) + 2 * (curCntPrev : ℤ)) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) ∧
      |(intWordToInt (pred.nextArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp) - Zsum ⟨q + 1, by omega⟩ i| ≤
        ((nextCntPrev : ℝ) * ((2 : ℝ) ^ e_max + 2)) / (2 : ℝ) ^ p_fp ∧
      |intWordToInt (pred.nextArr i)| ≤
        (2 * (nextCntPrev : ℤ)) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) := by
  intro s q hs1 hq_lt baseR curCntPrev nextCntPrev pred Zsum i
  obtain ⟨h1, h2, h3, h4, _, _⟩ := hinv.1 i
  rw [ramFreshCtrlPredict_curArr, ramFreshCtrlPredict_nextArr]
  by_cases hnew : 0 < t ∧ t % s = 0
  · simp only [hnew, and_self, ↓reduceIte]
    have hdm : t = q * s := by
      have := Nat.div_add_mod t s; rw [hnew.2, add_zero] at this; dsimp only [q]; linarith
    have hq_pos : 0 < q := by
      by_contra h0
      have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
      rw [hq0, zero_mul] at hdm; omega
    have hsub : t - 1 = (q - 1) * s + (s - 1) := by
      have hmul : q * s = (q - 1) * s + s := by
        calc q * s = ((q - 1) + 1) * s := by rw [Nat.sub_add_cancel hq_pos]
          _ = (q - 1) * s + s := by rw [Nat.add_mul, one_mul]
      omega
    have hq_prev : freshStateTurn s t = q - 1 := by
      dsimp only [freshStateTurn]
      simp only [hnew.1.ne', ↓reduceIte]
      rw [hsub, add_comm, mul_comm (q - 1) s,
        Nat.add_mul_div_left _ _ hs1, Nat.div_eq_of_lt (by omega : s - 1 < s), zero_add]
    have hnext_prev : freshNextCount s t = s := by
      dsimp only [freshNextCount]
      simp only [hnew.1.ne', ↓reduceIte]
      rw [hsub, mul_comm (q - 1) s, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : s - 1 < s)]; omega
    have hZnext0 : Zsum ⟨q + 1, by omega⟩ i = 0 := by
      dsimp only [Zsum]
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      by_cases hk0 : k.val = 0
      · have hp0 : rotp r g γ k ⟨q + 1, by omega⟩ = 0 := by simp [rotp, hk0, rotP]
        rw [hp0, zero_mul]
      · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
        have hkq : (k.val - 1) / rotStep r γ < q := (Nat.div_lt_iff_lt_mul hs1).mpr (by omega)
        have hc := (rotp_step_coords hg hgr hγ0 hγ1 k hk_pos).2.2.2.2.2.2.1 ⟨q + 1, by omega⟩
        dsimp only at hc
        have hne1 : ¬ (q + 1 = (k.val - 1) / rotStep r γ) := by omega
        have hne2 : ¬ (q + 1 = (k.val - 1) / rotStep r γ + 1) := by omega
        simp only [hne1, hne2, ↓reduceIte] at hc
        rw [hc, zero_mul]
    have hq1_eq : (⟨freshStateTurn (rotStep r γ) t + 1, by
        have : freshStateTurn (rotStep r γ) t = q - 1 := hq_prev; omega⟩ : Fin (g + 1)) = ⟨q, by omega⟩ := by
      ext; dsimp only; have : freshStateTurn (rotStep r γ) t = q - 1 := hq_prev; omega
    have hbase0 : baseR = 0 := by dsimp only [baseR]; simp [hq_pos.ne']
    have hcur_s : curCntPrev = s := by dsimp only [curCntPrev]; simp [hq_pos.ne', hnew.2]
    have hnext_0 : nextCntPrev = 0 := hnew.2
    have hnext_prev' : freshNextCount (rotStep r γ) t = s := hnext_prev
    rw [hq1_eq, hnext_prev'] at h3
    rw [hnext_prev'] at h4
    rw [hbase0, hcur_s, hnext_0, hZnext0]
    simp only [Nat.cast_zero, zero_add, zero_mul, mul_zero, zero_div]
    exact ⟨h3, h4, by rw [intWordToInt_zeroWord]; simp, by rw [intWordToInt_zeroWord, abs_zero]⟩
  · simp only [hnew, ↓reduceIte]
    have hmod_lt : t % s < s := Nat.mod_lt t hs1
    have hqt_eq : freshStateTurn s t = q := by
      dsimp only [freshStateTurn]
      by_cases ht0 : t = 0
      · subst ht0; simp [q]
      · simp only [ht0, ↓reduceIte]
        have hmod_pos : 0 < t % s := by
          have hnot : ¬ (t % s = 0) := fun h => hnew ⟨Nat.pos_of_ne_zero ht0, h⟩
          omega
        have hdm := Nat.div_add_mod t s
        have hsub : t - 1 = s * q + (t % s - 1) := by dsimp only [q]; omega
        rw [hsub, Nat.mul_add_div hs1, Nat.div_eq_of_lt (by omega : t % s - 1 < s), add_zero]
    have hcnt_cur : freshCurCount s t = curCntPrev := by
      dsimp only [freshCurCount, curCntPrev]; rw [hqt_eq]
      split_ifs with hq0
      · rfl
      · have ht0 : t ≠ 0 := by intro h; subst h; simp [q] at hq0
        have hmod_pos : 0 < t % s := by
          have hnot : ¬ (t % s = 0) := fun h => hnew ⟨Nat.pos_of_ne_zero ht0, h⟩
          omega
        have hdm := Nat.div_add_mod t s
        have hsub : t - 1 = s * q + (t % s - 1) := by dsimp only [q]; omega
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : t % s - 1 < s)]; omega
    have hcnt_next : freshNextCount s t = nextCntPrev := by
      dsimp only [freshNextCount, nextCntPrev]
      by_cases ht0 : t = 0
      · subst ht0; simp
      · simp only [ht0, ↓reduceIte]
        have hmod_pos : 0 < t % s := by
          have hnot : ¬ (t % s = 0) := fun h => hnew ⟨Nat.pos_of_ne_zero ht0, h⟩
          omega
        have hdm := Nat.div_add_mod t s
        have hsub : t - 1 = s * q + (t % s - 1) := by dsimp only [q]; omega
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : t % s - 1 < s)]; omega
    have hqt_eq' : freshStateTurn (rotStep r γ) t = q := hqt_eq
    have hcnt_cur' : freshCurCount (rotStep r γ) t = curCntPrev := hcnt_cur
    have hcnt_next' : freshNextCount (rotStep r γ) t = nextCntPrev := hcnt_next
    have hc1_eq : (⟨freshStateTurn (rotStep r γ) t, by omega⟩ : Fin (g + 1)) = ⟨q, by omega⟩ := Fin.ext hqt_eq'
    have hc2_eq : (⟨freshStateTurn (rotStep r γ) t + 1, by omega⟩ : Fin (g + 1)) = ⟨q + 1, by omega⟩ := by
      ext; dsimp only; omega
    dsimp only [baseR]
    rw [hc1_eq, hqt_eq', hcnt_cur'] at h1
    rw [hqt_eq', hcnt_cur'] at h2
    rw [hc2_eq, hcnt_next'] at h3
    rw [hcnt_next'] at h4
    exact ⟨h1, h2, h3, h4⟩

private lemma ramFreshCtrlStep_preserves_inv {r g M B e_max p_fp : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hB : 1 ≤ B)
    (mOf eOf : ℕ → ℕ) (he_le : ∀ t : Fin (g * rotStep r γ), eOf t.val ≤ e_max)
    (shots : (t : Fin (g * rotStep r γ)) → FreshStepShots M B (mOf t.val))
    (θ_cut : (t : Fin (g * rotStep r γ)) → RatWord (sqRatWidth B (mOf t.val) + 1))
    (avgAll yAll signAll : Fin (g * rotStep r γ + 1) → Fin M → ℝ)
    (havg_succ : ∀ (t : Fin (g * rotStep r γ)) (i : Fin M),
      avgAll ⟨t.val + 1, by omega⟩ i = stepAvgOfShots (shots t) i)
    (hy_succ : ∀ (t : Fin (g * rotStep r γ)) (i : Fin M),
      yAll ⟨t.val + 1, by omega⟩ i = stepYOfShots (eOf t.val) (shots t) i)
    (hsign_succ : ∀ (t : Fin (g * rotStep r γ)) (i : Fin M),
      signAll ⟨t.val + 1, by omega⟩ i = stepSignSumOfShots (shots t) i)
    {θ_exact δ_thr : ℝ}
    (hθ_den : ∀ t, 0 < wordToNat (θ_cut t).den)
    (hθ_lo : ∀ t, θ_exact ≤ ratWordToReal (θ_cut t))
    (hθ_hi : ∀ t, ratWordToReal (θ_cut t) ≤ θ_exact + δ_thr)
    {t : ℕ} (ht : t + 1 ≤ g * rotStep r γ)
    {prev : FreshCtrlState M (freshAccWidth r (rotStep r γ) e_max p_fp)
      (freshHAccWidth (rotStep r γ) B p_fp)}
    (ih : freshCtrlInv hg hgr hγ0 hγ1 avgAll yAll signAll θ_exact δ_thr t (Nat.le_of_succ_le ht) prev) :
    freshCtrlInv hg hgr hγ0 hγ1 avgAll yAll signAll θ_exact δ_thr (t + 1) ht
      (ramFreshCtrlStep r g (rotStep r γ) M B e_max p_fp mOf eOf shots θ_cut ⟨t, ht⟩ prev).val := by
  let s := rotStep r γ
  have ht' : t + 1 ≤ g * s := ht
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hs1 : 1 ≤ s := (rotStep_bounds hr1 hγ0 hγ1).1
  let tFin : Fin (g * s) := ⟨t, ht'⟩
  let jFin : Fin (g * s + 1) := ⟨t + 1, by omega⟩
  let q := t / s
  have hq_lt : q < g := (Nat.div_lt_iff_lt_mul hs1).mpr ht
  have hqt1 : freshStateTurn s (t + 1) = q := by simp [freshStateTurn, q]
  have hcur1 : freshCurCount s (t + 1) = (if q = 0 then t else s + t % s) + 1 := by
    simp [freshCurCount, hqt1]; split_ifs <;> omega
  have hnext1 : freshNextCount s (t + 1) = t % s + 1 := by simp [freshNextCount]
  have hcur1_le : (if q = 0 then 4 * r else 0) + 2 * ((if q = 0 then t else s + t % s) + 1) ≤ 4 * r + 4 * s := by
    split_ifs with hq0
    · have : t < s := by have := Nat.div_eq_zero_iff.mp hq0; omega
      omega
    · have := Nat.mod_lt t hs1; omega
  have hnext1_le : 0 + 2 * (t % s + 1) ≤ 4 * r + 4 * s := by
    have := Nat.mod_lt t hs1; omega
  let pred := (ramFreshCtrlPredict r s M B e_max p_fp t prev).val
  let tallies := fun i' : Fin M => (ramStepReadoutTally B (mOf t) (eOf t) p_fp ((shots tFin).b i') ((shots tFin).c i')).val
  have hshift := ramFreshCtrlPredict_shift_spec hg hgr hγ0 hγ1 ht ih
  have hgeom_j := ramRotStepCoeffs_spec hg hgr hγ0 hγ1 p_fp jFin (Nat.succ_pos t)
  dsimp only at hgeom_j
  have hp0_err : |(intWordToInt pred.coeffs.p0Hat : ℝ) / (2 : ℝ) ^ p_fp - rotp r g γ jFin ⟨q, by omega⟩| ≤
      (1 : ℝ) / (2 : ℝ) ^ p_fp := by
    rw [ramFreshCtrlPredict_coeffs]; exact hgeom_j.2.2.2.2.2.2.1
  have hp1_err : |(intWordToInt pred.coeffs.p1Hat : ℝ) / (2 : ℝ) ^ p_fp - rotp r g γ jFin ⟨q + 1, by omega⟩| ≤
      (1 : ℝ) / (2 : ℝ) ^ p_fp := by
    rw [ramFreshCtrlPredict_coeffs]; exact hgeom_j.2.2.2.2.2.2.2.1
  have hp0_abs := rotp_coord_abs_lt_one hg hgr hγ0 hγ1 jFin (Nat.succ_pos t) ⟨q, by omega⟩
  have hp1_abs := rotp_coord_abs_lt_one hg hgr hγ0 hγ1 jFin (Nat.succ_pos t) ⟨q + 1, by omega⟩
  have hsp_j : ∀ i : Fin M,
      (intWordToInt (tallies i).signSum : ℝ) = stepSignSumOfShots (shots tFin) i ∧
      0 < wordToNat (tallies i).sqRat.den ∧
      ratWordToReal (tallies i).sqRat = (stepAvgOfShots (shots tFin) i) ^ 2 ∧
      |(intWordToInt (tallies i).yHat : ℝ) / (2 : ℝ) ^ p_fp - stepYOfShots (eOf t) (shots tFin) i| ≤
        (1 : ℝ) / (2 : ℝ) ^ p_fp := fun i => by
    have h := ramStepReadoutTally_spec (e_k := eOf t) (p_fp := p_fp) hB ((shots tFin).b i) ((shots tFin).c i)
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩
  have hab_j := ramSafeRatAbortStep_spec (fun i => (tallies i).sqRat) (θ_cut tFin)
    (fun i => (hsp_j i).2.1) (hθ_den tFin) (hθ_lo tFin) (hθ_hi tFin)
  have hZ_step : ∀ (c : Fin (g + 1)) (i : Fin M),
      ∑ k ∈ Finset.univ.filter (fun k : Fin (g * s + 1) => k.val ≤ t + 1), rotp r g γ k c * yAll k i =
        (∑ k ∈ Finset.univ.filter (fun k : Fin (g * s + 1) => k.val ≤ t), rotp r g γ k c * yAll k i) +
        rotp r g γ jFin c * stepYOfShots (eOf t) (shots tFin) i := fun c i => by
    have hfilt : Finset.univ.filter (fun k : Fin (g * s + 1) => k.val ≤ t + 1) =
        insert jFin (Finset.univ.filter (fun k : Fin (g * s + 1) => k.val ≤ t)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      dsimp only [jFin]; omega
    have hnot : jFin ∉ Finset.univ.filter (fun k : Fin (g * s + 1) => k.val ≤ t) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, jFin]; omega
    rw [hfilt, Finset.sum_insert hnot, add_comm, hy_succ tFin i]
  have hstep_def : (ramFreshCtrlStep r g (rotStep r γ) M B e_max p_fp mOf eOf shots θ_cut ⟨t, ht⟩ prev).val =
      (ramFreshCtrlUpdate r g (rotStep r γ) M B (mOf t) (eOf t) e_max p_fp q pred prev.hAcc prev.aborted
        (shots ⟨t, ht⟩) (θ_cut ⟨t, ht⟩)).val := by
    dsimp only [ramFreshCtrlStep, RAMComp.bind_val, pred, s, q]
  unfold freshCtrlInv
  dsimp only
  rw [hstep_def]
  refine ⟨fun i => ?_, ?_, ?_⟩
  · obtain ⟨hs1_e, hs1_b, hs2_e, hs2_b⟩ := hshift i
    have hcur_upd := ramFreshCtrlUpdateAccCoord_spec hr1 pred.coeffs.p0Hat tallies pred.curArr i
      hcur1_le hp0_abs hp0_err (abs_stepYOfShots_le hB (he_le tFin) (shots tFin) i) (hsp_j i).2.2.2 hs1_e hs1_b
    have hnext_upd := ramFreshCtrlUpdateAccCoord_spec hr1 pred.coeffs.p1Hat tallies pred.nextArr i
      hnext1_le hp1_abs hp1_err (abs_stepYOfShots_le hB (he_le tFin) (shots tFin) i) (hsp_j i).2.2.2
      (by simpa only [Nat.cast_zero, zero_add] using hs2_e)
      (by simpa only [Nat.cast_zero, zero_add] using hs2_b)
    obtain ⟨_, _, _, _, ih_herr, ih_hbd⟩ := ih.1 i
    have hh_upd :
        |(intWordToInt ((ramFreshCtrlUpdate r g s M B (mOf t) (eOf t) e_max p_fp q pred prev.hAcc prev.aborted
            (shots tFin) (θ_cut tFin)).val.hAcc i) : ℝ) / (2 : ℝ) ^ p_fp -
          ∑ k ∈ Finset.univ.filter (fun k : Fin (g * s + 1) => (g - 1) * s < k.val ∧ k.val ≤ t + 1),
            rotp r g γ k ⟨g, Nat.lt_succ_self g⟩ * signAll k i| ≤
          (((if (g - 1) * s < t + 1 then t + 1 - (g - 1) * s else 0 : ℕ) : ℝ) * (B : ℝ)) / (2 : ℝ) ^ p_fp ∧
        |intWordToInt ((ramFreshCtrlUpdate r g s M B (mOf t) (eOf t) e_max p_fp q pred prev.hAcc prev.aborted
            (shots tFin) (θ_cut tFin)).val.hAcc i)| ≤
          2 * ((if (g - 1) * s < t + 1 then t + 1 - (g - 1) * s else 0 : ℕ) : ℤ) * (B : ℤ) * (2 ^ p_fp : ℤ) := by
      rw [ramFreshCtrlUpdate_hAcc]
      by_cases hlast : q + 1 = g
      · simp only [hlast, ↓reduceIte]
        have hqg : q = g - 1 := by omega
        have ht_ge : (g - 1) * s ≤ t := by
          have hdm := Nat.div_add_mod t s; dsimp only [q] at hqg; rw [hqg, mul_comm] at hdm; omega
        have ht_gt : (g - 1) * s < t + 1 := by omega
        have hnH_succ : (if (g - 1) * s < t + 1 then t + 1 - (g - 1) * s else 0) =
            (if (g - 1) * s < t then t - (g - 1) * s else 0) + 1 := by
          simp only [ht_gt, ↓reduceIte]; split_ifs <;> omega
        have hnH_le : (if (g - 1) * s < t then t - (g - 1) * s else 0) + 1 ≤ s := by
          rw [← hnH_succ]; simp only [ht_gt, ↓reduceIte]
          have : (g - 1) * s + s = g * s := by cases g with | zero => omega | succ g' => simp [Nat.succ_mul]
          omega
        have hH_step :
            ∑ k ∈ Finset.univ.filter (fun k : Fin (g * s + 1) => (g - 1) * s < k.val ∧ k.val ≤ t + 1),
              rotp r g γ k ⟨g, Nat.lt_succ_self g⟩ * signAll k i =
            (∑ k ∈ Finset.univ.filter (fun k : Fin (g * s + 1) => (g - 1) * s < k.val ∧ k.val ≤ t),
              rotp r g γ k ⟨g, Nat.lt_succ_self g⟩ * signAll k i) +
            rotp r g γ jFin ⟨g, Nat.lt_succ_self g⟩ * stepSignSumOfShots (shots tFin) i := by
          have hfilt : Finset.univ.filter (fun k : Fin (g * s + 1) => (g - 1) * s < k.val ∧ k.val ≤ t + 1) =
              insert jFin (Finset.univ.filter (fun k : Fin (g * s + 1) => (g - 1) * s < k.val ∧ k.val ≤ t)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            dsimp only [jFin]; omega
          have hnot : jFin ∉ Finset.univ.filter (fun k : Fin (g * s + 1) => (g - 1) * s < k.val ∧ k.val ≤ t) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, jFin]; omega
          rw [hfilt, Finset.sum_insert hnot, add_comm, hsign_succ tFin i]
        have hsgn_abs : |intWordToInt (tallies i).signSum| ≤ (B : ℤ) := by
          have hreal : |(intWordToInt (tallies i).signSum : ℝ)| ≤ (B : ℝ) := by
            rw [(hsp_j i).1]; unfold stepSignSumOfShots
            calc |∑ l : Fin B, signVal ((shots tFin).b i l)|
                ≤ ∑ l : Fin B, |signVal ((shots tFin).b i l)| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ _l : Fin B, (1 : ℝ) := Finset.sum_congr rfl fun l _ => by
                  unfold signVal; cases (shots tFin).b i l <;> norm_num
              _ = (B : ℝ) := by simp [Finset.sum_const]
          exact_mod_cast hreal
        have hcg : (⟨q + 1, by omega⟩ : Fin (g + 1)) = ⟨g, Nat.lt_succ_self g⟩ := Fin.ext hlast
        rw [hcg] at hp1_abs hp1_err
        rw [hH_step, hnH_succ]
        exact ramFreshCtrlUpdateHCoord_spec hs1 hB pred.coeffs.p1Hat tallies prev.hAcc i
          hnH_le hp1_abs hp1_err (hsp_j i).1 hsgn_abs ih_herr ih_hbd
      · simp only [hlast, ↓reduceIte]
        have hle_turn : t + 1 ≤ (g - 1) * s := by
          have hdm := Nat.div_add_mod t s
          have hql : q + 1 ≤ g - 1 := by omega
          have hmod_lt := Nat.mod_lt t hs1
          have hmul : s * (q + 1) ≤ s * (g - 1) := Nat.mul_le_mul_left s hql
          dsimp only [q] at hmul; nlinarith only [hdm, hmod_lt, hmul]
        have hnH_eq : (if (g - 1) * s < t + 1 then t + 1 - (g - 1) * s else 0) =
            (if (g - 1) * s < t then t - (g - 1) * s else 0) := by
          have h1 : ¬ ((g - 1) * s < t + 1) := by omega
          have h2 : ¬ ((g - 1) * s < t) := by omega
          simp only [h1, h2, ↓reduceIte]
        have hH_eq :
            ∑ k ∈ Finset.univ.filter (fun k : Fin (g * s + 1) => (g - 1) * s < k.val ∧ k.val ≤ t + 1),
              rotp r g γ k ⟨g, Nat.lt_succ_self g⟩ * signAll k i =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (g * s + 1) => (g - 1) * s < k.val ∧ k.val ≤ t),
              rotp r g γ k ⟨g, Nat.lt_succ_self g⟩ * signAll k i := by
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hnH_eq, hH_eq]
        exact ⟨ih_herr, ih_hbd⟩
    have hcCur_eq : (⟨freshStateTurn s (t + 1), by omega⟩ : Fin (g + 1)) = ⟨q, by omega⟩ := Fin.ext hqt1
    have hcNext_eq : (⟨freshStateTurn s (t + 1) + 1, by omega⟩ : Fin (g + 1)) = ⟨q + 1, by omega⟩ := by
      ext; dsimp only; omega
    dsimp only [s, tFin] at hcur_upd hnext_upd hh_upd hqt1 hcur1 hnext1 hcCur_eq hcNext_eq hZ_step
    rw [ramFreshCtrlUpdate_accCur, ramFreshCtrlUpdate_accNext, hcCur_eq, hcNext_eq,
      hqt1, hcur1, hnext1, hZ_step ⟨q, by omega⟩ i, hZ_step ⟨q + 1, by omega⟩ i]
    refine ⟨hcur_upd.1, hcur_upd.2, ?_, ?_, hh_upd.1, hh_upd.2⟩
    · simpa only [Nat.cast_zero, zero_add] using hnext_upd.1
    · simpa only [Nat.cast_zero, zero_add] using hnext_upd.2
  · intro hab
    rw [ramFreshCtrlUpdate_aborted, Bool.or_eq_true] at hab
    rcases hab with hprev_ab | hstep_ab
    · obtain ⟨k, hk, i, hi⟩ := ih.2.1 hprev_ab
      exact ⟨k, by omega, i, hi⟩
    · obtain ⟨i, hi⟩ := hab_j.1 hstep_ab
      rw [(hsp_j i).2.2.1, ← havg_succ tFin i] at hi
      exact ⟨jFin, le_rfl, i, hi⟩
  · intro hno k hk i
    rw [ramFreshCtrlUpdate_aborted] at hno
    cases hpa : prev.aborted
    · simp only [hpa, Bool.false_or] at hno
      rcases Nat.lt_or_eq_of_le hk with hlt | heq
      · exact ih.2.2 hpa k (Nat.le_of_lt_succ hlt) i
      · have hle := hab_j.2 hno i
        rw [(hsp_j i).2.2.1, ← havg_succ tFin i] at hle
        have hkeq : k = jFin := Fin.ext heq
        rwa [hkeq]
    · simp [hpa] at hno

/-! ### 4E-3. Master Streaming Controller & Finalizer Correctness Theorems -/

/-- **Master Correctness & Error Budget Theorem for `ramFreshCtrlRun`**:
    proves by clean induction over all `t ∈ {0, ..., g * s}`:
    1. Exact per-step prediction accuracy at EVERY step `j ∈ {1, ..., g * s}` against
       `WUP.InfoGain.pathPred (WUP.InfoGain.rotp r g γ) yAll j i` (uniformly `O((r+s) * 2^e_max / 2^p_fp)`!),
    2. Final-turn `hAcc` accuracy against the exact final-turn sum of `hHat_eq_last_turn_sum`,
    3. Two-sided abort soundness across all `T + 1` steps (`true → ∃ k i, θ_exact < avg_k^2`,
       `false → ∀ k i, avg_k^2 ≤ θ_exact + δ_thr`)! -/
theorem ramFreshCtrlRun_spec {r g M B0 B m0 e0 e_max p_fp : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hB0 : 1 ≤ B0) (hB : 1 ≤ B) (he0 : e0 ≤ e_max)
    (mOf eOf : ℕ → ℕ) (he_le : ∀ t : Fin (g * rotStep r γ), eOf t.val ≤ e_max)
    (shots0 : FreshStepShots M B0 m0) (θ_cut0 : RatWord (sqRatWidth B0 m0 + 1))
    (shots : (t : Fin (g * rotStep r γ)) → FreshStepShots M B (mOf t.val))
    (θ_cut : (t : Fin (g * rotStep r γ)) → RatWord (sqRatWidth B (mOf t.val) + 1))
    {θ_exact δ_thr : ℝ}
    (hθ0_den : 0 < wordToNat θ_cut0.den)
    (hθ0_lo : θ_exact ≤ ratWordToReal θ_cut0) (hθ0_hi : ratWordToReal θ_cut0 ≤ θ_exact + δ_thr)
    (hθ_den : ∀ t, 0 < wordToNat (θ_cut t).den)
    (hθ_lo : ∀ t, θ_exact ≤ ratWordToReal (θ_cut t))
    (hθ_hi : ∀ t, ratWordToReal (θ_cut t) ≤ θ_exact + δ_thr) :
    let s := rotStep r γ
    let st0 := (ramFreshCtrlInit r s M B0 B m0 e0 e_max p_fp shots0 θ_cut0).val
    let stateAt : (t : ℕ) → t ≤ g * s →
        FreshCtrlState M (freshAccWidth r s e_max p_fp) (freshHAccWidth s B p_fp) := fun t ht =>
      (RAMComp.iter t st0 (fun idx =>
        ramFreshCtrlStep r g s M B e_max p_fp mOf eOf shots θ_cut
          ⟨idx.val, lt_of_lt_of_le idx.isLt ht⟩)).val
    let stFinal := (ramFreshCtrlRun r g s M B0 B m0 e0 e_max p_fp mOf eOf shots0 θ_cut0 shots θ_cut).val
    let avgAll : Fin (g * s + 1) → Fin M → ℝ := fun k i =>
      if hk : k.val = 0 then stepAvgOfShots shots0 i
      else stepAvgOfShots (shots ⟨k.val - 1, by have hkl : k.val < g * rotStep r γ + 1 := k.isLt; omega⟩) i
    let yAll : Fin (g * s + 1) → Fin M → ℝ := fun k i =>
      if hk : k.val = 0 then stepYOfShots e0 shots0 i
      else stepYOfShots (eOf (k.val - 1)) (shots ⟨k.val - 1, by have hkl : k.val < g * rotStep r γ + 1 := k.isLt; omega⟩) i
    let signAll : Fin (g * s + 1) → Fin M → ℝ := fun k i =>
      if hk : k.val = 0 then stepSignSumOfShots shots0 i
      else stepSignSumOfShots (shots ⟨k.val - 1, by have hkl : k.val < g * rotStep r γ + 1 := k.isLt; omega⟩) i
    -- (1) Uniform prediction accuracy at EVERY step `j = t + 1 ∈ {1, ..., g * s}`:
    (∀ (t : Fin (g * s)) (i : Fin M),
      let pred := (ramFreshCtrlPredict r s M B e_max p_fp t.val (stateAt t.val (Nat.le_of_lt t.isLt))).val
      |(intWordToInt (pred.cHatHat i) : ℝ) / (2 : ℝ) ^ p_fp -
        pathPred (rotp r g γ) yAll ⟨t.val + 1, by have htl : t.val < g * rotStep r γ := t.isLt; omega⟩ i| ≤
        ((8 * (r : ℝ) + 8 * (s : ℝ) + 1) * ((2 : ℝ) ^ e_max + 2)) / (2 : ℝ) ^ p_fp) ∧
    -- (2) Final-turn `hAcc` accuracy matching `hHat_eq_last_turn_sum`:
    (∀ i : Fin M,
      |(intWordToInt (stFinal.hAcc i) : ℝ) / (2 : ℝ) ^ p_fp -
        ∑ j ∈ Finset.univ.filter (fun j : Fin (g * s + 1) => (g - 1) * s < j.val),
          rotp r g γ j ⟨g, Nat.lt_succ_self g⟩ * signAll j i| ≤
        ((s : ℝ) * (B : ℝ)) / (2 : ℝ) ^ p_fp) ∧
    -- (3) Exact two-sided abort soundness across all `g * s + 1` steps:
    (stFinal.aborted = true → ∃ k : Fin (g * s + 1), ∃ i : Fin M, θ_exact < (avgAll k i) ^ 2) ∧
    (stFinal.aborted = false → ∀ (k : Fin (g * s + 1)) (i : Fin M), (avgAll k i) ^ 2 ≤ θ_exact + δ_thr) := by
  intro s st0 stateAt stFinal avgAll yAll signAll
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hs1 : 1 ≤ s := (rotStep_bounds hr1 hγ0 hγ1).1
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p_fp := by positivity
  have hinv : ∀ (t : ℕ) (ht : t ≤ g * s),
      freshCtrlInv hg hgr hγ0 hγ1 avgAll yAll signAll θ_exact δ_thr t ht (stateAt t ht) :=
    ramIter_prefix_induction st0 (ramFreshCtrlStep r g s M B e_max p_fp mOf eOf shots θ_cut)
      (freshCtrlInv hg hgr hγ0 hγ1 avgAll yAll signAll θ_exact δ_thr)
      (ramFreshCtrlInit_spec hg hgr hγ0 hγ1 hB0 he0 shots0 θ_cut0 avgAll yAll signAll
        (fun _ => by simp [avgAll]) (fun _ => by simp [yAll]) hθ0_den hθ0_lo hθ0_hi)
      (fun t ht st ih => ramFreshCtrlStep_preserves_inv hg hgr hγ0 hγ1 hB mOf eOf he_le shots θ_cut
        avgAll yAll signAll
        (fun t' i => by dsimp only [avgAll]; simp)
        (fun t' i => by dsimp only [yAll]; simp)
        (fun t' i => by dsimp only [signAll]; simp)
        hθ_den hθ_lo hθ_hi ht ih)
  have hstFinal_eq : stFinal = stateAt (g * s) le_rfl :=
    (ramIter_prefix_end st0 (ramFreshCtrlStep r g s M B e_max p_fp mOf eOf shots θ_cut)).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Uniform prediction accuracy at EVERY step `j = t + 1`:
    intro t i
    let pred := (ramFreshCtrlPredict r s M B e_max p_fp t.val (stateAt t.val (Nat.le_of_lt t.isLt))).val
    let jFin : Fin (g * s + 1) := ⟨t.val + 1, by omega⟩
    let q := t.val / s
    have hq_lt : q < g := (Nat.div_lt_iff_lt_mul hs1).mpr t.isLt
    have htwo := pathPred_eq_two_acc hg hgr hγ0 hγ1 yAll jFin (Nat.succ_pos t.val) i
    dsimp only at htwo
    have hcontr := rotp_alpha_beta_contraction hg hgr hγ0 hγ1 jFin (Nat.succ_pos t.val)
    dsimp only at hcontr
    have hgeom_j := ramRotStepCoeffs_spec hg hgr hγ0 hγ1 p_fp jFin (Nat.succ_pos t.val)
    dsimp only at hgeom_j
    have hα_err : |(intWordToInt pred.coeffs.alphaHat : ℝ) / (2 : ℝ) ^ p_fp -
        (-(rotp r g γ jFin ⟨q, by omega⟩) / pathWeight (rotp r g γ) jFin)| ≤ (1 : ℝ) / (2 : ℝ) ^ p_fp := by
      rw [ramFreshCtrlPredict_coeffs]; exact hgeom_j.2.2.2.2.2.2.2.2.1
    have hβ_err : |(intWordToInt pred.coeffs.betaHat : ℝ) / (2 : ℝ) ^ p_fp -
        (-(rotp r g γ jFin ⟨q + 1, by omega⟩) / pathWeight (rotp r g γ) jFin)| ≤ (1 : ℝ) / (2 : ℝ) ^ p_fp := by
      rw [ramFreshCtrlPredict_coeffs]; exact hgeom_j.2.2.2.2.2.2.2.2.2
    obtain ⟨hs1_e, hs1_b, hs2_e, hs2_b⟩ :=
      ramFreshCtrlPredict_shift_spec hg hgr hγ0 hγ1 t.isLt (hinv t.val (Nat.le_of_lt t.isLt)) i
    have hZ_lt : ∀ c : Fin (g + 1),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (g * s + 1) => k.val ≤ t.val), rotp r g γ k c * yAll k i =
        ∑ k ∈ Finset.univ.filter (· < jFin), rotp r g γ k c * yAll k i := fun c => by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, jFin]; omega
    have hcur_cnt_le : (if q = 0 then t.val else s + t.val % s) ≤ 2 * s := by
      split_ifs with hq0
      · have : t.val < s := by have := Nat.div_eq_zero_iff.mp hq0; omega
        omega
      · have := Nat.mod_lt t.val hs1; omega
    have hnext_cnt_le : t.val % s ≤ s := Nat.le_of_lt (Nat.mod_lt t.val hs1)
    have hbaseR_le : ((if q = 0 then 4 * r else 0 : ℕ) : ℝ) ≤ 4 * (r : ℝ) := by
      split_ifs
      · push_cast; exact le_rfl
      · push_cast; positivity
    have hcur_cntR : ((if q = 0 then t.val else s + t.val % s : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
      exact_mod_cast hcur_cnt_le
    have hnext_cntR : ((t.val % s : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hnext_cnt_le
    have hcur_err : |(intWordToInt (pred.curArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp) -
        ∑ k ∈ Finset.univ.filter (· < jFin), rotp r g γ k ⟨q, by omega⟩ * yAll k i| ≤
        ((4 * (r : ℝ) + 2 * (s : ℝ)) * ((2 : ℝ) ^ e_max + 2)) / (2 : ℝ) ^ p_fp := by
      rw [← hZ_lt ⟨q, by omega⟩]
      refine hs1_e.trans (div_le_div_of_nonneg_right ?_ h2p_pos.le)
      have h1e : (1 : ℝ) ≤ (2 : ℝ) ^ e_max + 2 := by
        have : (0 : ℝ) < (2 : ℝ) ^ e_max := by positivity
        linarith only [this]
      nlinarith only [hbaseR_le, hcur_cntR, h1e, show (0 : ℝ) ≤ (r : ℝ) by positivity]
    have hnext_err : |(intWordToInt (pred.nextArr i) : ℝ) / (2 : ℝ) ^ (2 * p_fp) -
        ∑ k ∈ Finset.univ.filter (· < jFin), rotp r g γ k ⟨q + 1, by omega⟩ * yAll k i| ≤
        ((4 * (r : ℝ) + 2 * (s : ℝ)) * ((2 : ℝ) ^ e_max + 2)) / (2 : ℝ) ^ p_fp := by
      rw [← hZ_lt ⟨q + 1, by omega⟩]
      refine hs2_e.trans (div_le_div_of_nonneg_right ?_ h2p_pos.le)
      nlinarith only [hnext_cntR, show (0 : ℝ) ≤ (r : ℝ) by positivity,
        show (0 : ℝ) ≤ (s : ℝ) by positivity, show (0 : ℝ) < (2 : ℝ) ^ e_max by positivity]
    have hcur_bd : |(intWordToInt (pred.curArr i) : ℝ)| ≤
        (4 * (r : ℝ) + 4 * (s : ℝ)) * ((2 : ℝ) ^ e_max + 1) * (2 : ℝ) ^ (2 * p_fp) := by
      have hR : |(intWordToInt (pred.curArr i) : ℝ)| ≤
          (((if q = 0 then 4 * r else 0 : ℕ) : ℝ) + 2 * ((if q = 0 then t.val else s + t.val % s : ℕ) : ℝ)) *
            ((2 : ℝ) ^ e_max + 1) * (2 : ℝ) ^ (2 * p_fp) := by
        have hcast : ((|intWordToInt (pred.curArr i)| : ℤ) : ℝ) ≤
            ((((if q = 0 then 4 * r else 0 : ℕ) : ℤ) + 2 * ((if q = 0 then t.val else s + t.val % s : ℕ) : ℤ)) *
              ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) : ℤ) := by exact_mod_cast hs1_b
        simpa only [Int.cast_abs, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_one,
          Int.cast_natCast] using hcast
      exact hR.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [hbaseR_le, hcur_cntR]) (by positivity)) (by positivity))
    have hnext_bd : |(intWordToInt (pred.nextArr i) : ℝ)| ≤
        (2 * (s : ℝ)) * ((2 : ℝ) ^ e_max + 1) * (2 : ℝ) ^ (2 * p_fp) := by
      have hR : |(intWordToInt (pred.nextArr i) : ℝ)| ≤
          (2 * ((t.val % s : ℕ) : ℝ)) * ((2 : ℝ) ^ e_max + 1) * (2 : ℝ) ^ (2 * p_fp) := by
        have hcast : ((|intWordToInt (pred.nextArr i)| : ℤ) : ℝ) ≤
            (((2 * ((t.val % s : ℕ) : ℤ)) * ((2 ^ e_max : ℤ) + 1) * (2 ^ (2 * p_fp) : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast hs2_b
        simpa only [Int.cast_abs, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_one,
          Int.cast_natCast] using hcast
      exact hR.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [hnext_cntR]) (by positivity)) (by positivity))
    dsimp only
    rw [ramFreshCtrlPredict_cHatHat, htwo]
    have hpc := ramFreshCtrlPredictCoord_spec pred.coeffs.alphaHat pred.coeffs.betaHat
      pred.curArr pred.nextArr i hα_err hβ_err hcontr.2.2 hcur_err hnext_err hcur_bd hnext_bd
      (by positivity) (by positivity)
    refine hpc.trans ?_
    rw [max_self, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h2p_pos.le
    have hE : (0 : ℝ) < (2 : ℝ) ^ e_max := by positivity
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    nlinarith only [hE, hr0, hs0]
  · -- (2) Final-turn `hAcc` accuracy:
    intro i
    obtain ⟨_, _, _, _, hh_err, _⟩ := (hinv (g * s) le_rfl).1 i
    have hnHT : (if (g - 1) * s < g * s then g * s - (g - 1) * s else 0) = s := by
      have heq : (g - 1) * s + s = g * s := by cases g with | zero => omega | succ g' => simp [Nat.succ_mul]
      have hlt : (g - 1) * s < g * s := by omega
      simp only [hlt, ↓reduceIte]; omega
    have hHT :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (g * s + 1) => (g - 1) * s < k.val ∧ k.val ≤ g * s),
          rotp r g γ k ⟨g, Nat.lt_succ_self g⟩ * signAll k i =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (g * s + 1) => (g - 1) * s < j.val),
          rotp r g γ j ⟨g, Nat.lt_succ_self g⟩ * signAll j i := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := j.isLt; omega
    rw [hstFinal_eq, ← hHT]
    rwa [hnHT] at hh_err
  · -- (3a) Abort `true` soundness:
    rw [hstFinal_eq]; intro hab
    obtain ⟨k, _, i, hi⟩ := (hinv (g * s) le_rfl).2.1 hab
    exact ⟨k, i, hi⟩
  · -- (3b) Abort `false` soundness:
    rw [hstFinal_eq]; intro hno k i
    exact (hinv (g * s) le_rfl).2.2 hno k (Nat.le_of_lt_succ k.isLt) i

/-- **Final Estimator & Peeling Sign Update Specification (`ramFreshCtrlFinalize_spec`)**:
    proves exact rational `hHatRat` accuracy against `hHat_exact`, `p_out`-bit dyadic `hHatHat`
    accuracy, and EXACT `nextSigns = nextPeelingSigns σ (fun i => ratWordToReal (hHatRat i))`! -/
theorem ramFreshCtrlFinalize_spec {r g M B aStar e_max p_fp p_out : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hB : 1 ≤ B)
    (st : FreshCtrlState M (freshAccWidth r (rotStep r γ) e_max p_fp) (freshHAccWidth (rotStep r γ) B p_fp))
    (σ : PeelingSigns M) (exactNum : Fin M → ℝ)
    (hh_err : ∀ i : Fin M,
      |(intWordToInt (st.hAcc i) : ℝ) / (2 : ℝ) ^ p_fp - exactNum i| ≤
        ((rotStep r γ : ℝ) * (B : ℝ)) / (2 : ℝ) ^ p_fp) :
    let s := rotStep r γ
    let out := (ramFreshCtrlFinalize r g s M B aStar p_fp p_out st σ).val
    let u_star : ℝ := (1 / 2 : ℝ) ^ aStar
    let hHat_exact : Fin M → ℝ := fun i =>
      exactNum i / (((4 * r - 2 * g : ℕ) : ℝ) * (2 * u_star * (B : ℝ)))
    (∀ i : Fin M,
      0 < wordToNat (out.hHatRat i).den ∧
      |ratWordToReal (out.hHatRat i) - hHat_exact i| ≤
        ((s : ℝ) * (2 : ℝ) ^ aStar) / (2 * ((4 * r - 2 * g : ℕ) : ℝ) * (2 : ℝ) ^ p_fp) ∧
      |(intWordToInt (out.hHatHat i) : ℝ) / (2 : ℝ) ^ p_out - hHat_exact i| ≤
        ((s : ℝ) * (2 : ℝ) ^ aStar) / (2 * ((4 * r - 2 * g : ℕ) : ℝ) * (2 : ℝ) ^ p_fp) +
          (1 : ℝ) / (2 : ℝ) ^ p_out) ∧
    out.nextSigns = nextPeelingSigns σ (fun i => ratWordToReal (out.hHatRat i)) := by
  intro s out u_star hHat_exact
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hs1 : 1 ≤ s := (rotStep_bounds hr1 hγ0 hγ1).1
  let wH := freshHAccWidth s B p_fp
  let wF := freshHFinWidth r s B aStar p_fp
  let wDenBase := Nat.clog 2 (4 * r + 1) + Nat.clog 2 (2 * s * B + 1) + 2
  have h4r2g_pos : 0 < 4 * r - 2 * g := by omega
  have hden_pos : 0 < (4 * r - 2 * g) * B := Nat.mul_pos h4r2g_pos hB
  have hden_lt : (4 * r - 2 * g) * B < 2 ^ wDenBase := by
    have h1 : 4 * r - 2 * g < 2 ^ Nat.clog 2 (4 * r + 1) := by
      have := Nat.le_pow_clog (by norm_num : 1 < 2) (4 * r + 1); omega
    have h2 : B < 2 ^ Nat.clog 2 (2 * s * B + 1) := by
      have hB_le : B ≤ 2 * s * B := Nat.le_mul_of_pos_left B (by omega)
      have := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * s * B + 1); omega
    have hm := Nat.mul_lt_mul'' h1 h2
    rw [← pow_add] at hm
    exact lt_trans hm (Nat.pow_lt_pow_right (by omega) (by dsimp only [wDenBase]; omega))
  have hdenBase_nat : wordToNat (natToWord wDenBase ((4 * r - 2 * g) * B)) = (4 * r - 2 * g) * B :=
    wordToNat_natToWord_of_lt hden_lt
  have hrat_val : ∀ i : Fin M,
      0 < wordToNat (out.hHatRat i).den ∧
      ratWordToReal (out.hHatRat i) =
        ((intWordToInt (st.hAcc i) : ℝ) / (2 : ℝ) ^ p_fp) /
          (((4 * r - 2 * g : ℕ) : ℝ) * (2 * u_star * (B : ℝ))) := fun i => by
    rw [(ramFreshCtrlFinalize_val_fields r g s M B aStar p_fp p_out st σ i).1]
    dsimp only [freshFinalizeRat]
    have h4rR : (0 : ℝ) < ((4 * r - 2 * g : ℕ) : ℝ) := Nat.cast_pos.mpr h4r2g_pos
    have hBR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    have h2pR : (0 : ℝ) < (2 : ℝ) ^ p_fp := by positivity
    have h2aR : (0 : ℝ) < (2 : ℝ) ^ aStar := by positivity
    by_cases hpa : p_fp + 1 < aStar
    · simp only [hpa, ↓reduceIte]
      have hden_n : wordToNat (zeroPadShl wDenBase 0 (wF + 1) (natToWord wDenBase ((4 * r - 2 * g) * B))) =
          (4 * r - 2 * g) * B := by
        rw [wordToNat_zeroPadShl wDenBase 0 (wF + 1)
          (by dsimp only [wDenBase, wF, freshHFinWidth, freshHAccWidth]; omega), pow_zero, one_mul, hdenBase_nat]
      refine ⟨by rw [hden_n]; exact hden_pos, ?_⟩
      unfold ratWordToReal
      rw [hden_n, intWordToInt_shl_signExt (show wH + (aStar - (p_fp + 1)) ≤ wF by
        dsimp only [wH, wF, freshHFinWidth]; omega)]
      dsimp only [u_star]
      have hpow_split : (2 : ℝ) ^ aStar = (2 : ℝ) ^ (p_fp + 1) * (2 : ℝ) ^ (aStar - (p_fp + 1)) := by
        rw [← pow_add]; congr 1; omega
      push_cast; rw [one_div, inv_pow, hpow_split, pow_succ']
      field_simp [h4rR.ne', hBR.ne', h2pR.ne']
    · simp only [hpa, ↓reduceIte]
      have hden_n : wordToNat (zeroPadShl wDenBase (p_fp + 1 - aStar) (wF + 1)
          (natToWord wDenBase ((4 * r - 2 * g) * B))) = 2 ^ (p_fp + 1 - aStar) * ((4 * r - 2 * g) * B) := by
        rw [wordToNat_zeroPadShl wDenBase (p_fp + 1 - aStar) (wF + 1)
          (by dsimp only [wDenBase, wF, freshHFinWidth, freshHAccWidth]; omega), hdenBase_nat]
      refine ⟨by rw [hden_n]; exact Nat.mul_pos (by positivity) hden_pos, ?_⟩
      unfold ratWordToReal
      rw [hden_n, intWordToInt_signExtendTo]
      dsimp only [u_star]
      have hpow_split : (2 : ℝ) ^ (p_fp + 1) = (2 : ℝ) ^ aStar * (2 : ℝ) ^ (p_fp + 1 - aStar) := by
        rw [← pow_add]; congr 1; omega
      have h2d : (0 : ℝ) < (2 : ℝ) ^ (p_fp + 1 - aStar) := by positivity
      have h2p1 : (2 : ℝ) ^ (p_fp + 1) = 2 * (2 : ℝ) ^ p_fp := by rw [pow_succ']
      have hmul : (2 : ℝ) ^ (p_fp + 1 - aStar) * (2 : ℝ) ^ aStar = 2 * (2 : ℝ) ^ p_fp := by
        rw [mul_comm, ← hpow_split, h2p1]
      push_cast; rw [one_div, inv_pow, div_div]
      field_simp [h4rR.ne', hBR.ne', h2pR.ne', h2aR.ne', h2d.ne']
      calc (intWordToInt (st.hAcc i) : ℝ) * (2 : ℝ) ^ p_fp * 2
          = (intWordToInt (st.hAcc i) : ℝ) * ((2 : ℝ) ^ (p_fp + 1 - aStar) * (2 : ℝ) ^ aStar) := by rw [hmul]; ring
        _ = (intWordToInt (st.hAcc i) : ℝ) * (2 : ℝ) ^ (p_fp + 1 - aStar) * (2 : ℝ) ^ aStar := by ring
  constructor
  · intro i
    obtain ⟨hden_i, hval_i⟩ := hrat_val i
    have h4rR : (0 : ℝ) < ((4 * r - 2 * g : ℕ) : ℝ) := Nat.cast_pos.mpr h4r2g_pos
    have hBR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    have h2pR : (0 : ℝ) < (2 : ℝ) ^ p_fp := by positivity
    have h2aR : (0 : ℝ) < (2 : ℝ) ^ aStar := by positivity
    have hdenR_pos : 0 < ((4 * r - 2 * g : ℕ) : ℝ) * (2 * u_star * (B : ℝ)) := by dsimp only [u_star]; positivity
    have herr_rat : |ratWordToReal (out.hHatRat i) - hHat_exact i| ≤
        ((s : ℝ) * (2 : ℝ) ^ aStar) / (2 * ((4 * r - 2 * g : ℕ) : ℝ) * (2 : ℝ) ^ p_fp) := by
      rw [hval_i]; dsimp only [hHat_exact]
      rw [← sub_div, abs_div, abs_of_pos hdenR_pos]
      refine (div_le_div_of_nonneg_right (hh_err i) hdenR_pos.le).trans_eq ?_
      dsimp only [u_star]; rw [one_div, inv_pow]
      field_simp [h4rR.ne', hBR.ne', h2pR.ne', h2aR.ne']; ring
    have hhat_eq := (ramFreshCtrlFinalize_val_fields r g s M B aStar p_fp p_out st σ i).2.1
    have hround := ramRatRoundToDyadic_spec wF p_out (out.hHatRat i) hden_i
    rw [← hhat_eq] at hround
    have herr_hat : |(intWordToInt (out.hHatHat i) : ℝ) / (2 : ℝ) ^ p_out - hHat_exact i| ≤
        ((s : ℝ) * (2 : ℝ) ^ aStar) / (2 * ((4 * r - 2 * g : ℕ) : ℝ) * (2 : ℝ) ^ p_fp) +
          (1 : ℝ) / (2 : ℝ) ^ p_out := by
      have htri := abs_sub_le ((intWordToInt (out.hHatHat i) : ℝ) / (2 : ℝ) ^ p_out)
        (ratWordToReal (out.hHatRat i)) (hHat_exact i)
      linarith only [htri, hround, herr_rat]
    exact ⟨hden_i, herr_rat, herr_hat⟩
  · funext i
    have hq_den : 0 < wordToNat (natToWord (wF + 1) 4) := by
      have h4_lt : 4 < 2 ^ (wF + 1) := by
        have : 8 ≤ wF + 1 := by dsimp only [wF, freshHFinWidth, freshHAccWidth]; omega
        calc 4 < 2 ^ 8 := by norm_num
          _ ≤ 2 ^ (wF + 1) := Nat.pow_le_pow_right (by omega) this
      rw [wordToNat_natToWord_of_lt h4_lt]; omega
    have hq_real : ratWordToReal (⟨natToWord (wF + 1) 1, natToWord (wF + 1) 4⟩ : RatWord (wF + 1)) = 1 / 4 := by
      have h4_lt : 4 < 2 ^ wF := by
        have : 8 ≤ wF := by dsimp only [wF, freshHFinWidth, freshHAccWidth]; omega
        calc 4 < 2 ^ 8 := by norm_num
          _ ≤ 2 ^ wF := Nat.pow_le_pow_right (by omega) this
      unfold ratWordToReal
      rw [intWordToInt_natToWord_of_lt (lt_trans (by norm_num : 1 < 4) h4_lt),
        wordToNat_natToWord_of_lt (lt_trans h4_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self wF)))]
      norm_num
    have hcmp := ramRatCmp_val (wF + 1) (out.hHatRat i) ⟨natToWord (wF + 1) 1, natToWord (wF + 1) 4⟩
      (hrat_val i).1 hq_den
    rw [hq_real] at hcmp
    rw [(ramFreshCtrlFinalize_val_fields r g s M B aStar p_fp p_out st σ i).2.2, hcmp]
    unfold nextPeelingSigns
    by_cases hgt : (1 / 4 : ℝ) < ratWordToReal (out.hHatRat i)
    · rw [decide_eq_false (not_le.mpr hgt)]; simp only [hgt, ↓reduceIte]; cases σ i <;> rfl
    · rw [decide_eq_true (not_lt.mp hgt)]; simp only [hgt, ↓reduceIte]; cases σ i <;> rfl

end IncrementalFreshController

/-! ## Section 5: R4 End-to-End Acceptance Regression Check (`regression_R4_fresh_feedback_controller`) -/

section RegressionR4FreshController

/-- Polymorphic end-to-end packaging of `ramFreshCtrlRun_spec`, `ramFreshCtrlPredict_totalOps_le`,
    and `ramFreshCtrlFinalize_spec` so concrete regression theorems check in `O(1)` kernel time. -/
private lemma ramFreshCtrl_endToEnd_packaged
    {r g M B0 B m0 e0 aStar e_max p_fp p_out : ℕ} {γ ε_pred ε_fin : ℝ} {opsBound : ℕ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hB0 : 1 ≤ B0) (hB : 1 ≤ B) (he0 : e0 ≤ e_max)
    (mOf eOf : ℕ → ℕ) (he_le : ∀ t : Fin (g * rotStep r γ), eOf t.val ≤ e_max)
    (shots0 : FreshStepShots M B0 m0) (θ_cut0 : RatWord (sqRatWidth B0 m0 + 1))
    (shots : (t : Fin (g * rotStep r γ)) → FreshStepShots M B (mOf t.val))
    (θ_cut : (t : Fin (g * rotStep r γ)) → RatWord (sqRatWidth B (mOf t.val) + 1))
    (σ : PeelingSigns M)
    {θ_exact δ_thr : ℝ}
    (hθ0_den : 0 < wordToNat θ_cut0.den)
    (hθ0_lo : θ_exact ≤ ratWordToReal θ_cut0) (hθ0_hi : ratWordToReal θ_cut0 ≤ θ_exact + δ_thr)
    (hθ_den : ∀ t, 0 < wordToNat (θ_cut t).den)
    (hθ_lo : ∀ t, θ_exact ≤ ratWordToReal (θ_cut t))
    (hθ_hi : ∀ t, ratWordToReal (θ_cut t) ≤ θ_exact + δ_thr)
    (hpred_err : ((8 * (r : ℝ) + 8 * (rotStep r γ : ℝ) + 1) * ((2 : ℝ) ^ e_max + 2)) / (2 : ℝ) ^ p_fp ≤ ε_pred)
    (hpred_ops :
      1216 * (rotGeomWidth r (rotStep r γ) + p_fp + 2) ^ 2 +
      M * (72 * (freshMulWidth r (rotStep r γ) e_max p_fp + 2) ^ 2 +
        3 * max 1 (Nat.clog 2 (max 2 M) + (freshAccWidth r (rotStep r γ) e_max p_fp + 1)) +
        max 1 (Nat.clog 2 (max 2 M) + (freshPredWidth r (rotStep r γ) e_max p_fp + 1))) ≤ opsBound)
    (hfin_err :
      ((rotStep r γ : ℝ) * (2 : ℝ) ^ aStar) / (2 * ((4 * r - 2 * g : ℕ) : ℝ) * (2 : ℝ) ^ p_fp) +
        (1 : ℝ) / (2 : ℝ) ^ p_out ≤ ε_fin) :
    let s := rotStep r γ
    let st0 := (ramFreshCtrlInit r s M B0 B m0 e0 e_max p_fp shots0 θ_cut0).val
    let stateAt : (t : ℕ) → t ≤ g * s →
        FreshCtrlState M (freshAccWidth r s e_max p_fp) (freshHAccWidth s B p_fp) := fun t ht =>
      (RAMComp.iter t st0 (fun idx =>
        ramFreshCtrlStep r g s M B e_max p_fp mOf eOf shots θ_cut
          ⟨idx.val, lt_of_lt_of_le idx.isLt ht⟩)).val
    let stFinal := (ramFreshCtrlRun r g s M B0 B m0 e0 e_max p_fp mOf eOf shots0 θ_cut0 shots θ_cut).val
    let finOut := (ramFreshCtrlFinalize r g s M B aStar p_fp p_out stFinal σ).val
    let yAll : Fin (g * s + 1) → Fin M → ℝ := fun k i =>
      if hk : k.val = 0 then stepYOfShots e0 shots0 i
      else stepYOfShots (eOf (k.val - 1)) (shots ⟨k.val - 1, by have hkl : k.val < g * rotStep r γ + 1 := k.isLt; omega⟩) i
    let signAll : Fin (g * s + 1) → Fin M → ℝ := fun k i =>
      if hk : k.val = 0 then stepSignSumOfShots shots0 i
      else stepSignSumOfShots (shots ⟨k.val - 1, by have hkl : k.val < g * rotStep r γ + 1 := k.isLt; omega⟩) i
    let hHat_exact : Fin M → ℝ := fun i =>
      (∑ j ∈ Finset.univ.filter (fun j : Fin (g * s + 1) => (g - 1) * s < j.val),
        rotp r g γ j ⟨g, Nat.lt_succ_self g⟩ * signAll j i) /
      (((4 * r - 2 * g : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) ^ aStar * (B : ℝ)))
    (∀ (t : Fin (g * s)) (i : Fin M),
      let predComp := ramFreshCtrlPredict r s M B e_max p_fp t.val (stateAt t.val (Nat.le_of_lt t.isLt))
      |(intWordToInt (predComp.val.cHatHat i) : ℝ) / (2 : ℝ) ^ p_fp -
        pathPred (rotp r g γ) yAll ⟨t.val + 1, by have htl : t.val < g * rotStep r γ := t.isLt; omega⟩ i| ≤ ε_pred ∧
      predComp.cost.totalOps ≤ opsBound) ∧
    (∀ i : Fin M, |(intWordToInt (finOut.hHatHat i) : ℝ) / (2 : ℝ) ^ p_out - hHat_exact i| ≤ ε_fin) ∧
    finOut.nextSigns = nextPeelingSigns σ (fun i => ratWordToReal (finOut.hHatRat i)) := by
  intro s st0 stateAt stFinal finOut yAll signAll hHat_exact
  have hrun := ramFreshCtrlRun_spec (p_fp := p_fp) hg hgr hγ0 hγ1 hB0 hB he0 mOf eOf he_le
    shots0 θ_cut0 shots θ_cut hθ0_den hθ0_lo hθ0_hi hθ_den hθ_lo hθ_hi
  have hfin := ramFreshCtrlFinalize_spec (aStar := aStar) (p_out := p_out) hg hgr hγ0 hγ1 hB stFinal σ
    (fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin (g * s + 1) => (g - 1) * s < j.val),
      rotp r g γ j ⟨g, Nat.lt_succ_self g⟩ * signAll j i)
    hrun.2.1
  refine ⟨fun t i => ⟨(hrun.1 t i).trans hpred_err,
      (ramFreshCtrlPredict_totalOps_le r s M B e_max p_fp t.val _).trans hpred_ops⟩,
    fun i => (hfin.1 i).2.2.trans hfin_err, hfin.2⟩

/-- **End-to-End R4 Acceptance Check (`regression_R4_fresh_feedback_controller`)**:
    Instantiates the exact R4 parameters (`n = S = 1, a = 0, M = q = 2, ε = 1/2, δ = 1/4`,
    unfiltered fresh branch):
    1. Exact R4 parameters (`peelingLevels (1/2) = 3`, `peelingX 2 0 = 32768`, `kX = 15`,
       `g = 32`, `r = 40960`, `s = 10485760`, `T = g * s = 335544320`, `aStar = 15`,
       old broken certificate cap `L_cap = 3 < 335544320`),
    2. Exact odd-denominator non-dyadic coefficient
       `pathCoeff (rotp 40960 32 1) ⟨2, _⟩ ⟨1, _⟩ = -11528933573668728995840 / 374699453811557987942399`,
    3. Exact computable `ramRotStepCoeffs` width (`W = 360`) and exact `RatWord 361` representation at `j = 2`,
    4. Full `335,544,320`-step `ramFreshCtrlRun` + `ramFreshCtrlFinalize` at `M = 2, p_fp = 140, p_out = 70`:
       - certified prediction accuracy **`≤ 2^(-64)`** across ALL **`335,544,320` steps**,
       - certified final `hHat` accuracy **`≤ 2^(-64)`** and EXACT `nextPeelingSigns`,
       - strictly O(1)-in-`T` per-step prediction Word-RAM cost **`≤ 4 * 10^8` ops** (independent of `T = 335,544,320`)! -/
theorem regression_R4_fresh_feedback_controller
    {B0 B m0 e0 : ℕ} (hB0 : 1 ≤ B0) (hB : 1 ≤ B) (he0 : e0 ≤ 47)
    (mOf eOf : ℕ → ℕ) (he_le : ∀ t : Fin (32 * rotStep 40960 1), eOf t.val ≤ 47)
    (shots0 : FreshStepShots 2 B0 m0) (θ_cut0 : RatWord (sqRatWidth B0 m0 + 1))
    (shots : (t : Fin (32 * rotStep 40960 1)) → FreshStepShots 2 B (mOf t.val))
    (θ_cut : (t : Fin (32 * rotStep 40960 1)) → RatWord (sqRatWidth B (mOf t.val) + 1))
    (σ : PeelingSigns 2)
    {θ_exact δ_thr : ℝ}
    (hθ0_den : 0 < wordToNat θ_cut0.den)
    (hθ0_lo : θ_exact ≤ ratWordToReal θ_cut0) (hθ0_hi : ratWordToReal θ_cut0 ≤ θ_exact + δ_thr)
    (hθ_den : ∀ t, 0 < wordToNat (θ_cut t).den)
    (hθ_lo : ∀ t, θ_exact ≤ ratWordToReal (θ_cut t))
    (hθ_hi : ∀ t, ratWordToReal (θ_cut t) ≤ θ_exact + δ_thr) :
    let fp := WUP.FeedbackInfo.freshParams (peelingX 2 0 : ℝ) (1 / (64 * (2 : ℝ))) 1 true
    let L_cap := Nat.ceil (paperLog (max 2 ((2 : ℝ) * ((1 + 1 : ℕ) : ℝ) * (1 : ℝ) / (1 / 2 : ℝ))))
    let s := rotStep 40960 1
    let st0 := (ramFreshCtrlInit 40960 s 2 B0 B m0 e0 47 140 shots0 θ_cut0).val
    let stateAt : (t : ℕ) → t ≤ 32 * s →
        FreshCtrlState 2 (freshAccWidth 40960 s 47 140) (freshHAccWidth s B 140) := fun t ht =>
      (RAMComp.iter t st0 (fun idx =>
        ramFreshCtrlStep 40960 32 s 2 B 47 140 mOf eOf shots θ_cut
          ⟨idx.val, lt_of_lt_of_le idx.isLt ht⟩)).val
    let stFinal := (ramFreshCtrlRun 40960 32 s 2 B0 B m0 e0 47 140 mOf eOf shots0 θ_cut0 shots θ_cut).val
    let finOut := (ramFreshCtrlFinalize 40960 32 s 2 B 15 140 70 stFinal σ).val
    let yAll : Fin (32 * s + 1) → Fin 2 → ℝ := fun k i =>
      if hk : k.val = 0 then stepYOfShots e0 shots0 i
      else stepYOfShots (eOf (k.val - 1)) (shots ⟨k.val - 1, by have hkl : k.val < 32 * rotStep 40960 1 + 1 := k.isLt; omega⟩) i
    let signAll : Fin (32 * s + 1) → Fin 2 → ℝ := fun k i =>
      if hk : k.val = 0 then stepSignSumOfShots shots0 i
      else stepSignSumOfShots (shots ⟨k.val - 1, by have hkl : k.val < 32 * rotStep 40960 1 + 1 := k.isLt; omega⟩) i
    let hHat_exact : Fin 2 → ℝ := fun i =>
      (∑ j ∈ Finset.univ.filter (fun j : Fin (32 * s + 1) => (32 - 1) * s < j.val),
        rotp 40960 32 1 j ⟨32, Nat.lt_succ_self 32⟩ * signAll j i) /
      (((4 * 40960 - 2 * 32 : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) ^ (15 : ℕ) * (B : ℝ)))
    -- (1) Exact R4 parameters + `L_cap = 3 < 335544320` + exact non-dyadic `a₂₁`:
    (fp.g = 32 ∧ fp.r = 40960 ∧ fp.s = 10485760 ∧ fp.g * fp.s = 335544320 ∧ fp.aStar = 15 ∧
      L_cap = 3 ∧ L_cap < fp.g * fp.s ∧
      WUP.InfoGain.pathCoeff (WUP.InfoGain.rotp 40960 32 1)
        ⟨2, by have h : rotStep 40960 1 = 10485760 := by unfold rotStep; rw [div_one, Nat.ceil_natCast]
               omega⟩
        ⟨1, by have h : rotStep 40960 1 = 10485760 := by unfold rotStep; rw [div_one, Nat.ceil_natCast]
               omega⟩ =
        (-11528933573668728995840 : ℝ) / 374699453811557987942399 ∧
      (∀ (m : ℤ) (k : ℕ),
        (-11528933573668728995840 : ℝ) / 374699453811557987942399 ≠ (m : ℝ) / (2 : ℝ) ^ k)) ∧
    -- (2) Certified `≤ 2^(-64)` prediction accuracy & O(1)-in-`T` cost (`≤ 4*10^8` ops) across ALL 335,544,320 steps:
    (∀ (t : Fin (32 * s)) (i : Fin 2),
      let predComp := ramFreshCtrlPredict 40960 s 2 B 47 140 t.val (stateAt t.val (Nat.le_of_lt t.isLt))
      |(intWordToInt (predComp.val.cHatHat i) : ℝ) / (2 : ℝ) ^ (140 : ℕ) -
        pathPred (rotp 40960 32 1) yAll ⟨t.val + 1, by have htl : t.val < 32 * rotStep 40960 1 := t.isLt; omega⟩ i| ≤ (1 : ℝ) / (2 : ℝ) ^ (64 : ℕ) ∧
      predComp.cost.totalOps ≤ 400000000) ∧
    -- (3) Certified `≤ 2^(-64)` final `hHat` accuracy & exact `nextPeelingSigns`:
    (∀ i : Fin 2,
      |(intWordToInt (finOut.hHatHat i) : ℝ) / (2 : ℝ) ^ (70 : ℕ) - hHat_exact i| ≤
        (1 : ℝ) / (2 : ℝ) ^ (64 : ℕ)) ∧
    finOut.nextSigns = nextPeelingSigns σ (fun i => ratWordToReal (finOut.hHatRat i)) := by
  intro fp L_cap s st0 stateAt stFinal finOut yAll signAll hHat_exact
  have hr4 := r4_exact_params_and_a21
  dsimp only at hr4
  obtain ⟨_, _, _, hg, hr, hfps, hgs, hLcap, hLlt, ha21, _, hnd⟩ := hr4
  have hs_val : rotStep 40960 1 = 10485760 := by
    unfold rotStep; rw [div_one, Nat.ceil_natCast]
  have haStar : fp.aStar = 15 := by
    have hdef : fp.aStar = Nat.clog 4 ⌈9216 * (fp.r : ℝ) / 1⌉₊ := rfl
    rw [hdef, hr, div_one]
    have hval : 9216 * ((40960 : ℕ) : ℝ) = ((377487360 : ℕ) : ℝ) := by norm_num
    rw [hval, Nat.ceil_natCast]
    have hle : Nat.clog 4 377487360 ≤ 15 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
    have hge : 15 ≤ Nat.clog 4 377487360 := by
      by_contra hlt; push Not at hlt
      have : 377487360 ≤ 4 ^ 14 := (Nat.clog_le_iff_le_pow (by norm_num)).mp (by omega)
      norm_num at this
    omega
  have hW_r4 : rotGeomWidth 40960 (rotStep 40960 1) = 360 := by
    rw [hs_val]; unfold rotGeomWidth rotParamBits
    have hc : Nat.clog 2 (4 * 40960 * 10485760 + 2) = 41 := by
      have h1 : Nat.clog 2 (4 * 40960 * 10485760 + 2) ≤ 41 :=
        (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
      have h2 : 41 ≤ Nat.clog 2 (4 * 40960 * 10485760 + 2) := by
        by_contra hlt; push Not at hlt
        have : 4 * 40960 * 10485760 + 2 ≤ 2 ^ 40 := (Nat.clog_le_iff_le_pow (by norm_num)).mp (by omega)
        norm_num at this
      omega
    omega
  have hcAcc_r4 : Nat.clog 2 (4 * 40960 + 4 * rotStep 40960 1 + 1) = 26 := by
    rw [hs_val]
    have h1 : Nat.clog 2 (4 * 40960 + 4 * 10485760 + 1) ≤ 26 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
    have h2 : 26 ≤ Nat.clog 2 (4 * 40960 + 4 * 10485760 + 1) := by
      by_contra hlt; push Not at hlt
      have : 4 * 40960 + 4 * 10485760 + 1 ≤ 2 ^ 25 := (Nat.clog_le_iff_le_pow (by norm_num)).mp (by omega)
      norm_num at this
    omega
  have hwAcc_r4 : freshAccWidth 40960 (rotStep 40960 1) 47 140 = 359 := by unfold freshAccWidth; rw [hcAcc_r4]
  have hwPred_r4 : freshPredWidth 40960 (rotStep 40960 1) 47 140 = 362 := by
    unfold freshPredWidth; rw [hW_r4, hcAcc_r4]; norm_num
  have hwMul_r4 : freshMulWidth 40960 (rotStep 40960 1) 47 140 = 642 := by unfold freshMulWidth; rw [hwPred_r4]
  have hpred_err : ((8 * (40960 : ℝ) + 8 * (rotStep 40960 1 : ℝ) + 1) * ((2 : ℝ) ^ (47 : ℕ) + 2)) /
      (2 : ℝ) ^ (140 : ℕ) ≤ (1 : ℝ) / (2 : ℝ) ^ (64 : ℕ) := by
    rw [hs_val]; norm_num
  have hpred_ops :
      1216 * (rotGeomWidth 40960 (rotStep 40960 1) + 140 + 2) ^ 2 +
      2 * (72 * (freshMulWidth 40960 (rotStep 40960 1) 47 140 + 2) ^ 2 +
        3 * max 1 (Nat.clog 2 (max 2 2) + (freshAccWidth 40960 (rotStep 40960 1) 47 140 + 1)) +
        max 1 (Nat.clog 2 (max 2 2) + (freshPredWidth 40960 (rotStep 40960 1) 47 140 + 1))) ≤ 400000000 := by
    rw [hW_r4, hwAcc_r4, hwPred_r4, hwMul_r4]
    have hc2 : Nat.clog 2 (max 2 2) = 1 := by decide
    rw [hc2]; norm_num
  have hfin_err : ((rotStep 40960 1 : ℝ) * (2 : ℝ) ^ (15 : ℕ)) /
      (2 * ((4 * 40960 - 2 * 32 : ℕ) : ℝ) * (2 : ℝ) ^ (140 : ℕ)) +
      (1 : ℝ) / (2 : ℝ) ^ (70 : ℕ) ≤ (1 : ℝ) / (2 : ℝ) ^ (64 : ℕ) := by
    rw [hs_val]; norm_num
  have hpkg := ramFreshCtrl_endToEnd_packaged
    (r := 40960) (g := 32) (M := 2) (aStar := 15) (e_max := 47) (p_fp := 140) (p_out := 70)
    (γ := 1) (ε_pred := (1 : ℝ) / (2 : ℝ) ^ (64 : ℕ)) (ε_fin := (1 : ℝ) / (2 : ℝ) ^ (64 : ℕ))
    (opsBound := 400000000)
    (by omega) (by omega) zero_lt_one le_rfl hB0 hB he0 mOf eOf he_le
    shots0 θ_cut0 shots θ_cut σ hθ0_den hθ0_lo hθ0_hi hθ_den hθ_lo hθ_hi
    hpred_err hpred_ops hfin_err
  exact ⟨⟨hg, hr, hfps, hgs, haStar, hLcap, hLlt, ha21, hnd⟩, hpkg.1, hpkg.2.1, hpkg.2.2⟩

end RegressionR4FreshController

end WUP.GeneralTomography
