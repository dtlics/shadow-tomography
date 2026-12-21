/-
Copyright (c) 2026 WUP Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import WUP.GeneralTomography.CompiledMain
import WUP.GeneralTomography.CompiledCircuitInput
import WUP.Foundations.SolovayKitaev

/-!
# Sharp Main Theorem 2 Fresh-Input Core (`WUP.GeneralTomography.SharpFreshH5Core`)

Core formalization of **Item 07 (`H.5 · Main 2 fresh`, `app_general_circuits.tex:10–20, 120–141`,
`sec_general_st.tex:119–169`)** with ZERO modifications to any certified baseline or Wave 1 module:

1. **Separated quantum gates, oracle calls, and classical Word-RAM bit operations (`§1`):**
   - `compiledFreshStageCosted_gates_sharp_le` bounds `CostedBatchProtocol.transcriptGates` DIRECTLY
     via `compiledFeedbackPrefixCosted_gates_le` (never going through `transcriptWork`), eliminating
     the spurious `q³` blowup in `CompiledFresh`/`CompiledMain` and proving exact **`q²`** scaling!
   - `compiledFreshStageCosted_oracles_zero` proves `CostedBatchProtocol.transcriptOracleCalls τ = 0`
     identically when `perCallOracles = 0` (all gates compiled into Clifford+T).
   - `compiledFreshStageCosted_bitOps_le` bounds classical `CostedBatchProtocol.transcriptBitOps`
     separately as a polynomial in `(q, M, log X, log(1/ξ))`.
   - `FreshSpaceBreakdown` and `compiledFreshStageCosted_space_le` separate batch data wires `n * K`
     from auxiliary wires **`M + O(S + log(M / ε))`** with literal coefficient **`1`** on `M`!
2. **Sharp single-run level summations (`§2`):**
   - `fresh_single_run_gates_q2_sum_le`: exact **`Õ(q² · (M² S / ε + M n / ε²))`** Clifford+T gate
     sum with `L_gate` independent of `q`!
   - `fresh_single_run_bitOps_poly_sum_le`: separate polynomial classical bit-ops sum `Õ(q³ M) ≤ Õ(M⁴)`.
   - `sharpFreshRunSpace_bounds`: exact `dataWidth + extraAuxWidth` with literal
     `extraAuxWidth ≤ M + 75 S + 37014 paperLog (M / ε)`.
3. **Explicit named ideal process & amplified median on the EXACT SAME runs (`§3`):**
   - Public named `freshIdealStageLaw`, `freshIdealProcessOf`, `freshIdealProcess` (ZERO existential
     `∃ idealLaw`!), `sharpFreshSingleRunProto`, and `sharpFreshAmplifiedProto` (**definitionally**
     `costedMedianAmp k_med (sharpFreshSingleRunProto ...) (medianPostBitOps M J b_runs)`).
   - `thm_freshIdealProcess_fail_le`, `thm_sharpFreshSingleRun_H5` (Lemma H.5),
     `thm_sharpFreshMain2_amplified` (parametric `q = 2^k_q`), `thm_sharpFreshMain2_q2` (`q = 2`),
     and unconditional gate-level circuit-input theorem `thm_sharpFresh_circuitInput_H5`
     (`LocalGateCircuitDesc a n S` + `WUP.Foundations.solovayKitaevInstance`).
4. **Acceptance check: `q = M = 2^k` scaling separation (`§4`):**
   - `item07_q_eq_M_power_of_two_scaling_check` instantiates both single-run and amplified theorems
     along `q = M = 2^k` (`k ≥ 1`) and proves for ANY constant `A > 0` that the Clifford+T gate
     upper bound is strictly `< A * q³ * (M² S / ε + M n / ε²)` for all large `k` (proving no factor
     of `q` can hide in polylogs!) and `extraAuxWidth < c * M` for any `c > 1` (proving coefficient `1`
     on `M`!).
-/

noncomputable section

namespace WUP.GeneralTomography

open BigOperators Matrix Matrix.Norms.L2Operator
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

/-! ## Section 1: Real-Valued `bitOps` / Zero-Oracle Combinators & Sharp Stage Bounds -/

section StageResourceSeparation

lemma costedLiftBlock_oracles_zero {d Out : Type} [Fintype d] [DecidableEq d]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot)
    (P : CostedBatchProtocol (Fin K → d) Out B_blk)
    (hO : ∀ τ : P.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0)
    (τ : (costedLiftBlock K hB P).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 :=
  Nat.eq_zero_of_le_zero (costedLiftBlock_oracles_le K hB P (C := 0) (fun t => (hO t).le) τ)

lemma costedIterStage_oracles_zero {d S : Type} [Fintype d] [DecidableEq d] {B : ℕ} (init : S)
    (L : ℕ) (stage : Fin L → S → CostedBatchProtocol d S B)
    (hO : ∀ k s τ, CostedBatchProtocol.transcriptOracleCalls (P := stage k s) τ = 0)
    (τ : (costedIterStage init L stage).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  have h := costedIterStage_oracles_le init L stage (fun _ => 0) (fun k s t => (hO k s t).le) τ
  simp only [Finset.sum_const_zero] at h
  exact Nat.eq_zero_of_le_zero h

lemma costedIterLevels_oracles_zero {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (J : ℕ) (lvl : (j : Fin J) → (Fin j.val → Out) → CostedBatchProtocol d Out B)
    (hO : ∀ j hist τ, CostedBatchProtocol.transcriptOracleCalls (P := lvl j hist) τ = 0)
    (τ : (costedIterLevels J lvl).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  have h := costedIterLevels_oracles_le J lvl (fun _ => 0) (fun j hist t => (hO j hist t).le) τ
  simp only [Finset.sum_const_zero] at h
  exact Nat.eq_zero_of_le_zero h

lemma costedMedianAmp_oracles_zero {d : Type} [Fintype d] [DecidableEq d] {M J B : ℕ}
    (k_med : ℕ) (P_one : CostedBatchProtocol d (Fin J → PeelingSigns M) B) (postBitOps : ℕ)
    (hO : ∀ τ : P_one.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0)
    (τ : (costedMedianAmp k_med P_one postBitOps).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  have h := costedMedianAmp_oracles_le k_med P_one postBitOps (C := 0) (fun t => (hO t).le) τ
  rw [Nat.mul_zero] at h
  exact Nat.eq_zero_of_le_zero h

lemma costedLiftBlock_bitOps_real_le {d Out : Type} [Fintype d] [DecidableEq d]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot)
    (P : CostedBatchProtocol (Fin K → d) Out B_blk) {C : ℝ}
    (hC : ∀ τ : P.Transcript, (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤ C)
    (τ : (costedLiftBlock K hB P).Transcript) :
    (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤ C := by
  have hC_nn : 0 ≤ C := by
    obtain ⟨t₀⟩ := costed_transcript_nonempty P
    exact le_trans (Nat.cast_nonneg _) (hC t₀)
  have hnat := costedLiftBlock_bitOps_le K hB P (C := ⌊C⌋₊) (fun t => Nat.le_floor (hC t)) τ
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hC_nn)

lemma costedIterStage_bitOps_real_le {d S : Type} [Fintype d] [DecidableEq d] {B : ℕ} (init : S)
    (L : ℕ) (stage : Fin L → S → CostedBatchProtocol d S B) (C : Fin L → ℝ)
    (hC : ∀ k s τ, (CostedBatchProtocol.transcriptBitOps (P := stage k s) τ : ℝ) ≤ C k)
    (τ : (costedIterStage init L stage).Transcript) :
    (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤ ∑ k : Fin L, C k := by
  have hnat := costedIterStage_bitOps_le init L stage (fun k => ⌊C k⌋₊)
    (fun k s t => Nat.le_floor (hC k s t)) τ
  refine (Nat.cast_le.mpr hnat).trans ?_
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun k _ => Nat.floor_le ?_
  obtain ⟨t₀⟩ := costed_transcript_nonempty (stage k init)
  exact le_trans (Nat.cast_nonneg _) (hC k init t₀)

lemma costedIterLevels_bitOps_real_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (J : ℕ) (lvl : (j : Fin J) → (Fin j.val → Out) → CostedBatchProtocol d Out B)
    (C : Fin J → ℝ) (hC_nn : ∀ j, 0 ≤ C j)
    (hC : ∀ j hist τ, (CostedBatchProtocol.transcriptBitOps (P := lvl j hist) τ : ℝ) ≤ C j)
    (τ : (costedIterLevels J lvl).Transcript) :
    (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤ ∑ j : Fin J, C j := by
  have hnat := costedIterLevels_bitOps_le J lvl (fun j => ⌊C j⌋₊)
    (fun j hist t => Nat.le_floor (hC j hist t)) τ
  refine (Nat.cast_le.mpr hnat).trans ?_
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum fun j _ => Nat.floor_le (hC_nn j)

lemma costedMedianAmp_bitOps_real_le {d : Type} [Fintype d] [DecidableEq d] {M J B : ℕ}
    (k_med : ℕ) (P_one : CostedBatchProtocol d (Fin J → PeelingSigns M) B) (postBitOps : ℕ)
    {C : ℝ} (hC : ∀ τ : P_one.Transcript, (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤ C)
    (τ : (costedMedianAmp k_med P_one postBitOps).Transcript) :
    (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤ ((2 * k_med + 1 : ℕ) : ℝ) * C + (postBitOps : ℝ) := by
  have hC_nn : 0 ≤ C := by
    obtain ⟨t₀⟩ := costed_transcript_nonempty P_one
    exact le_trans (Nat.cast_nonneg _) (hC t₀)
  have hnat := costedMedianAmp_bitOps_le k_med P_one postBitOps (C := ⌊C⌋₊)
    (fun t => Nat.le_floor (hC t)) τ
  have hcast : (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤
      ((2 * k_med + 1 : ℕ) : ℝ) * (⌊C⌋₊ : ℝ) + (postBitOps : ℝ) := by
    exact_mod_cast hnat
  exact hcast.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Nat.floor_le hC_nn) (Nat.cast_nonneg _)) le_rfl)

/-- Public sharp simulation parameter bounds for `compiledFreshStageCosted`
    (`L_ab, r_seg, m_tay`, and clean simulation ancilla wires). -/
lemma freshStage_sim_param_bounds_h5 {M q X : ℕ} (hM : 1 ≤ M) (hq2 : 2 ≤ q) (hX2 : 2 ≤ X)
    {ξ_stage : ℝ} (hξ0 : 0 < ξ_stage) (hξ1 : ξ_stage < 1) :
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
    let T := fp.g * fp.s
    let B_tot : ℕ := (fp.g + 1) * fp.s * fp.B
    let N_ab : ℕ := (T + 1) * max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊
    let c_μ : ℝ := 2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)
    let C_ab : ℝ := max 256 (4 * c_μ ^ 2)
    let L_ab : ℝ := paperLog ((M * N_ab : ℕ) : ℝ)
    let t_max : ℝ := ((M : ℝ) / 2) * (64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) *
      Real.sqrt (C_ab * L_ab) + 9)
    let ξ_shot : ℝ := ξ_stage / (2 * (B_tot : ℝ))
    let r_seg : ℕ := max 1 ⌈2 * t_max⌉₊
    let m_tay : ℕ := max 1 (Nat.clog 2 ⌈32 * (r_seg : ℝ) / ξ_shot⌉₊)
    let L_tot : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))
    L_ab ≤ 32 * L_tot ∧
    (r_seg : ℝ) ≤ 2 ^ 14 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ∧
    (m_tay : ℝ) ≤ 2 ^ 10 * L_tot ∧
    (Nat.clog 2 (2 * M) : ℝ) + 2 * (Nat.clog 2 (2 * m_tay + 1) : ℝ) + 4 ≤ 64 * (L_tot + 1) := by
  intro η fp T B_tot N_ab c_μ C_ab L_ab t_max ξ_shot r_seg m_tay L_tot
  obtain ⟨_, hg1, _, hs1, hB1, _, hg_le, _, hs_le, hB_le, _⟩ := freshParams_peeling_bounds hq2 hX2
  have hΛ1 := freshEngineLambda_ge_one
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hX2r : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
  have hPLX_le_X : paperLog (X : ℝ) ≤ (X : ℝ) := paperLog_le_self_of_ge_one (by linarith only [hX2r])
  set Z : ℝ := (M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage
  have hMX_ge2 : 2 ≤ (M : ℝ) * (X : ℝ) := by nlinarith only [hM1r, hX2r]
  have hMXq_ge4 : 4 ≤ (M : ℝ) * (X : ℝ) * (q : ℝ) := by nlinarith only [hMX_ge2, hq2r]
  have hMXq_le_Z : (M : ℝ) * (X : ℝ) * (q : ℝ) ≤ Z := by
    dsimp only [Z]; rw [le_div_iff₀ hξ0]; nlinarith only [hMXq_ge4, hξ1]
  have hZ_ge4 : 4 ≤ Z := by linarith only [hMXq_ge4, hMXq_le_Z]
  have hLtot_eq : L_tot = paperLog Z := by
    dsimp only [L_tot]; rw [max_eq_right (by linarith only [hZ_ge4])]
  have hLtot_ge2 : 2 ≤ L_tot := by
    rw [hLtot_eq]; unfold paperLog
    have h2 : (2 : ℝ) ≤ Real.logb 2 Z := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith only [hZ_ge4])]; norm_num; linarith only [hZ_ge4]
    exact h2.trans (le_max_right _ _)
  have hXq_ge4 : 4 ≤ (X : ℝ) * (q : ℝ) := by nlinarith only [hX2r, hq2r]
  have hMq_ge2 : 2 ≤ (M : ℝ) * (q : ℝ) := by nlinarith only [hM1r, hq2r]
  have hM_le_Z : (M : ℝ) ≤ Z := by
    have : (M : ℝ) ≤ (M : ℝ) * ((X : ℝ) * (q : ℝ)) := by nlinarith only [hM1r, hXq_ge4]
    linarith only [this, hMXq_le_Z]
  have hX_le_Z : (X : ℝ) ≤ Z := by
    have : (X : ℝ) ≤ (X : ℝ) * ((M : ℝ) * (q : ℝ)) := by nlinarith only [hX2r, hMq_ge2]
    linarith only [this, hMXq_le_Z]
  have hq_le_Z : (q : ℝ) ≤ Z := by
    have : (q : ℝ) ≤ (q : ℝ) * ((M : ℝ) * (X : ℝ)) := by nlinarith only [hq2r, hMX_ge2]
    linarith only [this, hMXq_le_Z]
  have hinvξ_le_Z : 1 / ξ_stage ≤ Z :=
    div_le_div_of_nonneg_right (by linarith only [hMXq_ge4]) hξ0.le
  have hT_le : (T : ℝ) + 1 ≤ (2 : ℝ) ^ (26 : ℕ) * Z ^ 3 := by
    have hgZ : (fp.g : ℝ) ≤ 8 * Z := hg_le.trans (by linarith only [hPLX_le_X, hX_le_Z])
    have hsZ : (fp.s : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) * Z ^ 2 := by
      calc (fp.s : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) * (q : ℝ) * paperLog (X : ℝ) := hs_le
        _ ≤ (2 : ℝ) ^ (22 : ℕ) * Z * Z :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq_le_Z (by positivity))
            (hPLX_le_X.trans hX_le_Z) ((paperLog_ge_one _).trans' zero_le_one) (by positivity)
        _ = (2 : ℝ) ^ (22 : ℕ) * Z ^ 2 := by ring
    have hTZ : (T : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) * Z ^ 3 := by
      dsimp only [T]; push_cast
      calc (fp.g : ℝ) * (fp.s : ℝ) ≤ (8 * Z) * ((2 : ℝ) ^ (22 : ℕ) * Z ^ 2) := by gcongr
        _ = (2 : ℝ) ^ (25 : ℕ) * Z ^ 3 := by ring
    have hZ3 : 1 ≤ Z ^ 3 := one_le_pow₀ (by linarith only [hZ_ge4])
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) * Z ^ 3 :=
      (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ)).trans (le_mul_of_one_le_right (by norm_num) hZ3)
    have h2 : (2 : ℝ) ^ (25 : ℕ) * Z ^ 3 + (2 : ℝ) ^ (25 : ℕ) * Z ^ 3 = (2 : ℝ) ^ (26 : ℕ) * Z ^ 3 := by
      rw [show (26 : ℕ) = 25 + 1 by rfl, pow_succ]; ring
    linarith only [hTZ, h1, h2]
  have hMNab_le : ((M * N_ab : ℕ) : ℝ) ≤ (2 : ℝ) ^ (27 : ℕ) * Z ^ 5 := by
    have hceil_le : (max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊ : ℝ) ≤ 2 * Z := by
      refine max_le (by linarith only [hZ_ge4]) ?_
      have h1 : (⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊ : ℝ) ≤ 1 / (20 * (M : ℝ) ^ 2 * ξ_stage) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : 1 / (20 * (M : ℝ) ^ 2 * ξ_stage) ≤ 1 / ξ_stage := by
        have hM2 : (1 : ℝ) ≤ 20 * (M : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hM1r
          linarith only [this]
        exact div_le_div_of_nonneg_left zero_le_one hξ0 (by nlinarith only [hM2, hξ0])
      linarith only [h1, h2, hinvξ_le_Z, hZ_ge4]
    have hNab : (N_ab : ℝ) ≤ ((2 : ℝ) ^ (26 : ℕ) * Z ^ 3) * (2 * Z) := by
      dsimp only [N_ab]; push_cast; exact mul_le_mul hT_le hceil_le (by positivity) (by positivity)
    push_cast
    calc (M : ℝ) * (N_ab : ℝ) ≤ Z * (((2 : ℝ) ^ (26 : ℕ) * Z ^ 3) * (2 * Z)) := by gcongr
      _ = (2 : ℝ) ^ (27 : ℕ) * Z ^ 5 := by ring
  have hLab_le : L_ab ≤ 32 * L_tot := by
    have hMNpos : (0 : ℝ) < ((M * N_ab : ℕ) : ℝ) := by
      have : 1 ≤ N_ab := Nat.mul_pos (Nat.succ_pos T) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
      exact_mod_cast Nat.mul_pos hM this
    rw [hLtot_eq]
    calc L_ab ≤ paperLog ((2 : ℝ) ^ (27 : ℕ) * Z ^ 5) := paperLog_mono hMNpos hMNab_le
      _ ≤ paperLog ((2 : ℝ) ^ (27 : ℕ)) + paperLog (Z ^ 5) :=
          paperLog_mul_le_add (by norm_num) (one_le_pow₀ (by linarith only [hZ_ge4]))
      _ ≤ 27 * paperLog (2 : ℝ) + 5 * paperLog Z :=
          add_le_add (paperLog_pow_le (by norm_num) (by omega)) (paperLog_pow_le (by linarith only [hZ_ge4]) (by omega))
      _ = 27 + 5 * paperLog Z := by rw [paperLog_two_eq_one]; ring
      _ ≤ 32 * paperLog Z := by rw [← hLtot_eq]; linarith only [hLtot_ge2]
  have hCab_le : C_ab ≤ 16 * (WUP.FeedbackInfo.freshEngineLambda + 16) := by
    dsimp only [C_ab, c_μ]
    refine max_le (by linarith only [hΛ1]) ?_
    rw [mul_pow, Real.sq_sqrt (by linarith only [hΛ1])]; linarith only [hΛ1]
  have htmax_le : t_max ≤ 2 ^ 12 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot := by
    have hsq1 : Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) ≤ Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 16) :=
      Real.sqrt_le_sqrt (by linarith only [hΛ1])
    have hsq2 : Real.sqrt (C_ab * L_ab) ≤ Real.sqrt (16 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (32 * L_tot)) :=
      Real.sqrt_le_sqrt (mul_le_mul hCab_le hLab_le ((paperLog_ge_one _).trans' zero_le_one) (by positivity))
    have hprod_sq : Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) * Real.sqrt (C_ab * L_ab) ≤
        24 * (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot := by
      have h1 : Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 16) *
          Real.sqrt (16 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (32 * L_tot)) ≤
          24 * (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot := by
        have hsq : (Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 16) *
            Real.sqrt (16 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (32 * L_tot))) ^ 2 ≤
            (24 * (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith only [hΛ1]), Real.sq_sqrt (by positivity)]
          have hL2 : L_tot ≤ L_tot ^ 2 := by nlinarith only [hLtot_ge2]
          have hΛ2 : 0 ≤ (WUP.FeedbackInfo.freshEngineLambda + 16) ^ 2 := sq_nonneg _
          nlinarith only [hL2, hΛ2]
        have hnn : 0 ≤ Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 16) *
            Real.sqrt (16 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (32 * L_tot)) := by positivity
        calc _ = Real.sqrt ((Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 16) *
              Real.sqrt (16 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (32 * L_tot))) ^ 2) := (Real.sqrt_sq hnn).symm
          _ ≤ Real.sqrt ((24 * (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 24 * (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot := Real.sqrt_sq (by positivity)
      exact (mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans h1
    dsimp only [t_max]
    have h9 : (9 : ℝ) ≤ 9 * (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot := by
      have : 1 ≤ (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot := by nlinarith only [hΛ1, hLtot_ge2]
      linarith only [this]
    have hsum : 64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) * Real.sqrt (C_ab * L_ab) + 9 ≤
        (64 * 24 + 9 : ℝ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot := by linarith only [hprod_sq, h9]
    calc ((M : ℝ) / 2) * (64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) * Real.sqrt (C_ab * L_ab) + 9)
        ≤ ((M : ℝ) / 2) * ((64 * 24 + 9 : ℝ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((64 * 24 + 9) / 2 : ℝ) * ((WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot) := by ring
      _ ≤ (2 ^ 12 : ℝ) * ((WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 2 ^ 12 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot := by ring
  have hrseg_le : (r_seg : ℝ) ≤ 2 ^ 14 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot := by
    have hbase : 1 ≤ (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot := by
      have h1 : 1 ≤ (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) := by nlinarith only [hΛ1, hM1r]
      nlinarith only [h1, hLtot_ge2]
    dsimp only [r_seg]; push_cast
    refine max_le (by linarith only [hbase]) ?_
    have h1 : (⌈2 * t_max⌉₊ : ℝ) ≤ 2 * t_max + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 2 * t_max + 1 ≤ (2 * 2 ^ 12 + 1) * ((WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot) := by
      linarith only [htmax_le, hbase]
    exact h1.trans (h2.trans (by
      have hcoef : (2 * 2 ^ 12 + 1 : ℝ) ≤ 2 ^ 14 := by norm_num
      calc _ ≤ (2 ^ 14 : ℝ) * ((WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = 2 ^ 14 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot := by ring))
  have hBtot_le : (B_tot : ℝ) ≤ (2 : ℝ) ^ (110 : ℕ) * Z ^ 5 := by
    have hΛ60 := freshEngineLambda_add_le_pow60
    have hg1Z : (fp.g : ℝ) + 1 ≤ 16 * Z := by linarith only [hg_le, hPLX_le_X, hX_le_Z, hZ_ge4]
    have hsZ : (fp.s : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) * Z ^ 2 := by
      calc (fp.s : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) * (q : ℝ) * paperLog (X : ℝ) := hs_le
        _ ≤ (2 : ℝ) ^ (22 : ℕ) * Z * Z :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq_le_Z (by positivity))
            (hPLX_le_X.trans hX_le_Z) ((paperLog_ge_one _).trans' zero_le_one) (by positivity)
        _ = (2 : ℝ) ^ (22 : ℕ) * Z ^ 2 := by ring
    have hBZ : (fp.B : ℝ) ≤ (2 : ℝ) ^ (82 : ℕ) * Z ^ 2 := by
      have hΛ59 : WUP.FeedbackInfo.freshEngineLambda + 1 ≤ (2 : ℝ) ^ (60 : ℕ) := by linarith only [hΛ60]
      calc (fp.B : ℝ) ≤ (WUP.FeedbackInfo.freshEngineLambda + 1) * (fp.s : ℝ) := hB_le
        _ ≤ (2 : ℝ) ^ (60 : ℕ) * ((2 : ℝ) ^ (22 : ℕ) * Z ^ 2) := by gcongr
        _ = (2 : ℝ) ^ (82 : ℕ) * Z ^ 2 := by ring
    dsimp only [B_tot]; push_cast
    calc ((fp.g : ℝ) + 1) * (fp.s : ℝ) * (fp.B : ℝ)
        ≤ (16 * Z) * ((2 : ℝ) ^ (22 : ℕ) * Z ^ 2) * ((2 : ℝ) ^ (82 : ℕ) * Z ^ 2) := by gcongr
      _ = (2 : ℝ) ^ (108 : ℕ) * Z ^ 5 := by ring
      _ ≤ (2 : ℝ) ^ (110 : ℕ) * Z ^ 5 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have harg_mtay : 32 * (r_seg : ℝ) / ξ_shot ≤ (2 : ℝ) ^ (192 : ℕ) * Z ^ 8 := by
    have hΛ60 := freshEngineLambda_add_le_pow60
    have hrew : 32 * (r_seg : ℝ) / ξ_shot = 64 * (r_seg : ℝ) * (B_tot : ℝ) * (1 / ξ_stage) := by
      dsimp only [ξ_shot]; field_simp [hξ0.ne']; ring
    rw [hrew]
    have hLtot_le_Z : L_tot ≤ Z := by rw [hLtot_eq]; exact paperLog_le_self_of_ge_one (by linarith only [hZ_ge4])
    have hr_Z : (r_seg : ℝ) ≤ (2 : ℝ) ^ (74 : ℕ) * Z ^ 2 := by
      calc (r_seg : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot := hrseg_le
        _ ≤ (2 : ℝ) ^ (14 : ℕ) * (2 : ℝ) ^ (60 : ℕ) * Z * Z := by gcongr
        _ = (2 : ℝ) ^ (74 : ℕ) * Z ^ 2 := by ring
    calc 64 * (r_seg : ℝ) * (B_tot : ℝ) * (1 / ξ_stage)
        ≤ 64 * ((2 : ℝ) ^ (74 : ℕ) * Z ^ 2) * ((2 : ℝ) ^ (110 : ℕ) * Z ^ 5) * Z := by gcongr
      _ = (2 : ℝ) ^ (190 : ℕ) * Z ^ 8 := by ring
      _ ≤ (2 : ℝ) ^ (192 : ℕ) * Z ^ 8 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hmtay_le : (m_tay : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) * L_tot := by
    have harg_ge2 : 2 ≤ 32 * (r_seg : ℝ) / ξ_shot := by
      have h1 : (1 : ℝ) ≤ (r_seg : ℝ) := by exact_mod_cast le_max_left 1 _
      have h2 : (1 : ℝ) ≤ (B_tot : ℝ) := by exact_mod_cast (by positivity : 0 < B_tot)
      have hrew : 32 * (r_seg : ℝ) / ξ_shot = 64 * (r_seg : ℝ) * (B_tot : ℝ) / ξ_stage := by
        dsimp only [ξ_shot]; field_simp [hξ0.ne']; ring
      rw [hrew, le_div_iff₀ hξ0]
      have h12 : 1 ≤ (r_seg : ℝ) * (B_tot : ℝ) := by nlinarith only [h1, h2]
      nlinarith only [h12, hξ1]
    have hcl := nat_clog2_ceil_le_three_paperLog harg_ge2
    have hpl : paperLog (32 * (r_seg : ℝ) / ξ_shot) ≤ 192 + 8 * L_tot := by
      rw [hLtot_eq]
      calc paperLog (32 * (r_seg : ℝ) / ξ_shot)
          ≤ paperLog ((2 : ℝ) ^ (192 : ℕ) * Z ^ 8) := paperLog_mono (by linarith only [harg_ge2]) harg_mtay
        _ ≤ paperLog ((2 : ℝ) ^ (192 : ℕ)) + paperLog (Z ^ 8) :=
            paperLog_mul_le_add (by norm_num) (one_le_pow₀ (by linarith only [hZ_ge4]))
        _ ≤ 192 * paperLog (2 : ℝ) + 8 * paperLog Z :=
            add_le_add (paperLog_pow_le (by norm_num) (by omega)) (paperLog_pow_le (by linarith only [hZ_ge4]) (by omega))
        _ = 192 + 8 * paperLog Z := by rw [paperLog_two_eq_one]; ring
    dsimp only [m_tay]; push_cast
    refine max_le (by linarith only [hLtot_ge2]) ?_
    linarith only [hcl, hpl, hLtot_ge2]
  have hanc_le : (Nat.clog 2 (2 * M) : ℝ) + 2 * (Nat.clog 2 (2 * m_tay + 1) : ℝ) + 4 ≤ 64 * (L_tot + 1) := by
    have hc1 : (Nat.clog 2 (2 * M) : ℝ) ≤ 2 * (1 + L_tot) := by
      have h1 := nat_clog2_le_two_paperLog (2 * M)
      have h2 : max 2 ((2 * M : ℕ) : ℝ) ≤ 2 * Z := by
        push_cast; refine max_le (by linarith only [hZ_ge4]) (by linarith only [hM_le_Z])
      have h3 : paperLog (max 2 ((2 * M : ℕ) : ℝ)) ≤ 1 + L_tot := by
        rw [hLtot_eq]
        calc paperLog (max 2 ((2 * M : ℕ) : ℝ)) ≤ paperLog (2 * Z) := paperLog_mono (by positivity) h2
          _ ≤ paperLog 2 + paperLog Z := paperLog_mul_le_add (by norm_num) (by linarith only [hZ_ge4])
          _ = 1 + paperLog Z := by rw [paperLog_two_eq_one]
      linarith only [h1, h3]
    have hc2 : (Nat.clog 2 (2 * m_tay + 1) : ℝ) ≤ 2 * (12 + L_tot) := by
      have h1 := nat_clog2_le_two_paperLog (2 * m_tay + 1)
      have h2 : max 2 ((2 * m_tay + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ) * L_tot := by
        push_cast; refine max_le (by linarith only [hLtot_ge2]) (by linarith only [hmtay_le, hLtot_ge2])
      have h3 : paperLog (max 2 ((2 * m_tay + 1 : ℕ) : ℝ)) ≤ 12 + L_tot := by
        calc paperLog (max 2 ((2 * m_tay + 1 : ℕ) : ℝ))
            ≤ paperLog ((2 : ℝ) ^ (12 : ℕ) * L_tot) := paperLog_mono (by positivity) h2
          _ ≤ paperLog ((2 : ℝ) ^ (12 : ℕ)) + paperLog L_tot :=
              paperLog_mul_le_add (by norm_num) (by linarith only [hLtot_ge2])
          _ ≤ 12 * paperLog 2 + L_tot :=
              add_le_add (paperLog_pow_le (by norm_num) (by omega))
                (paperLog_le_self_of_ge_one (by linarith only [hLtot_ge2]))
          _ = 12 + L_tot := by rw [paperLog_two_eq_one]; ring
      linarith only [h1, h3]
    linarith only [hc1, hc2, hLtot_ge2]
  exact ⟨hLab_le, hrseg_le, hmtay_le, hanc_le⟩

/-- **Sharp `q²` Executed Clifford+T Gate Bound for `compiledFreshStageCosted` (Fixing `q³` Blowup!):**
    Counts `CostedBatchProtocol.transcriptGates` DIRECTLY via `compiledFeedbackPrefixCosted_gates_le`,
    completely decoupled from `transcriptBitOps`, achieving exact **`q²`** scaling:
    `transcriptGates τ ≤ freshStageWorkConst * C_fresh * q² * M * (paperLog X)³ * L_tot² * (perCallGates + M + 1)`! -/
theorem compiledFreshStageCosted_gates_sharp_le {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits).Transcript) :
    (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
      freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 * (M : ℝ) *
        (paperLog (X : ℝ)) ^ 3 * (paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))) ^ 2 *
        ((perCallGates : ℝ) + (M : ℝ) + 1) := by
  generalize hPeq : compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
    perCallGates perCallOracles auxQubits = P at τ ⊢
  by_cases hξ1 : 1 ≤ ξ_stage
  · unfold compiledFreshStageCosted at hPeq
    simp only [hξ1, ↓reduceDIte] at hPeq
    subst hPeq
    rcases τ with ⟨⟩
    change ((0 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]
    have hW := freshStageWorkConst_ge_one
    have hC := freshL2EngineSpec_of_feedbackInfo.hC_fresh
    have hPLX := paperLog_ge_one (X : ℝ)
    have hPLt := paperLog_ge_one (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))
    positivity
  · unfold compiledFreshStageCosted at hPeq
    simp only [hξ1, ↓reduceDIte] at hPeq
    subst hPeq
    have hξ_lt : ξ_stage < 1 := lt_of_not_ge hξ1
    obtain ⟨_, hrseg_le, hmtay_le, _⟩ := freshStage_sim_param_bounds_h5 hM hq2 hX2 hξ hξ_lt
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
    let T := fp.g * fp.s
    let B_tot : ℕ := (fp.g + 1) * fp.s * fp.B
    let N_ab : ℕ := (T + 1) * max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊
    let c_μ : ℝ := 2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)
    let C_ab : ℝ := max 256 (4 * c_μ ^ 2)
    let L_ab : ℝ := paperLog ((M * N_ab : ℕ) : ℝ)
    let t_max : ℝ := ((M : ℝ) / 2) * (64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) *
      Real.sqrt (C_ab * L_ab) + 9)
    let ξ_shot : ℝ := ξ_stage / (2 * (B_tot : ℝ))
    let r_seg : ℕ := max 1 ⌈2 * t_max⌉₊
    let m_tay : ℕ := max 1 (Nat.clog 2 ⌈32 * (r_seg : ℝ) / ξ_shot⌉₊)
    let shotGates : ℕ := 10 * r_seg * m_tay * (2 * perCallGates + 16 * M) + M
    let L_tot : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))
    let E := fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
    let hE_bd := fun i => compiledEffect_bounds V hV
      (stageAccTable z p_mid Δ k σ) (stageAccTable_le_one z p_mid Δ k σ) i
    let hop := effect_half_op_bounds E (fun i => (hE_bd i).1) (fun i => (hE_bd i).2)
    let tests : Fin M → QuantumTest (Fin K → QubitVec n) := fun i =>
      mkQuantumTestOfRD ((1 / 2 : ℝ) • E i) ((1 / 4 : ℝ) • E i) (hop i).2.2.2
    let S := freshFeedbackSpec tests (X : ℝ) η 1
    -- Direct `transcriptGates` bound via `compiledFeedbackPrefixCosted_gates_le` (ZERO `shotBitOps`!)
    have hmap_g := CostedBatchProtocol.costedMap_transcriptGates_le (nextPeelingSigns σ) M 0 _
      (CostedBatchProtocol.costedMap_transcriptGates_le _ (M * (T + 2)) 0 _
        (compiledFeedbackPrefixCosted_gates_le S _ _ _
          (fun _ => shotGates)
          (fun j yp τ' => by
            rcases τ' with ⟨idx, ⟨⟩⟩
            change shotGates + 0 ≤ shotGates
            omega)
          (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1) le_rfl)) τ
    have hsum_B : ∑ t ∈ Finset.range (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1),
        S.B_nat t * shotGates = B_tot * shotGates := by
      rw [← Finset.sum_mul]; congr 1
      rw [Finset.sum_range_succ']
      have h0 : S.B_nat 0 = fp.s * fp.B := by simp [StateIndepFeedbackSpec.B_nat]; rfl
      have hp : ∀ t, S.B_nat (t + 1) = fp.B := fun t => by simp [StateIndepFeedbackSpec.B_nat]; rfl
      simp_rw [h0, hp, Finset.sum_const, Finset.card_range, smul_eq_mul]
      change fp.g * fp.s * fp.B + fp.s * fp.B = (fp.g + 1) * fp.s * fp.B; ring
    have hnat_g : CostedBatchProtocol.transcriptGates τ ≤ B_tot * shotGates := by
      rwa [hsum_B] at hmap_g
    have hr_g : (CostedBatchProtocol.transcriptGates τ : ℝ) ≤ (B_tot : ℝ) * (shotGates : ℝ) := by
      exact_mod_cast hnat_g
    -- Bound `B_tot ≤ C_fresh * (64 * q)^2 * (paperLog X)^3`
    have hBtot_r : (B_tot : ℝ) ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (X : ℝ)) ^ 3 := by
      have hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2 := fun i => by
        rw [(mkQuantumTestOfRD_R_D _ _ (hop i).2.2.2).1]; exact (hop i).2.2.1
      have hω₀ : MState (Fin K → QubitVec n) := MState.pure (Ket.basis (fun _ _ => 0))
      have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      have hthm := (WUP.FeedbackInfo.thm_l2_engine_fresh_single_probe (X := (X : ℝ)) tests hR_norm hω₀
        0 (fun τ => Finset.sum_nonneg fun i _ => QuantumTest.testVar_nonneg (tests i) τ)
        (by exact_mod_cast hXM) (by exact_mod_cast hX2)
        (by positivity : (0 : ℝ) < 1 / (64 * (q : ℝ)))
        (by rw [div_le_one (by linarith)]; linarith) zero_lt_one le_rfl).1
      refine hthm.trans ?_
      have hinv : (1 * (1 / (64 * (q : ℝ))))⁻¹ ^ 2 = (64 * (q : ℝ)) ^ 2 := by
        rw [one_mul, one_div, inv_inv]
      rw [hinv]
      have hfac : 0 ≤ (64 * (q : ℝ)) ^ 2 * (paperLog (X : ℝ)) ^ 3 := by
        have := paperLog_ge_one (X : ℝ); positivity
      have hC : WUP.FeedbackInfo.freshEngineCopyConst ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh :=
        le_max_right _ _
      simpa [mul_assoc, paperLog] using mul_le_mul_of_nonneg_right hC hfac
    have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hLtot1 : 1 ≤ L_tot := paperLog_ge_one _
    have hΛ1 := freshEngineLambda_ge_one
    set G_cost : ℝ := (perCallGates : ℝ) + (M : ℝ) + 1
    have hG1 : 1 ≤ G_cost := by
      dsimp only [G_cost]; linarith only [Nat.cast_nonneg (α := ℝ) perCallGates, hM1r]
    -- Bound `shotGates ≤ 2^32 * (Λ + 16) * M * L_tot^2 * G_cost` (ZERO factor of `q`!)
    have hshot_g : (shotGates : ℝ) ≤
        (2 : ℝ) ^ (32 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2 * G_cost := by
      have hrm : (r_seg : ℝ) * (m_tay : ℝ) ≤
          (2 : ℝ) ^ (24 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2 := by
        calc (r_seg : ℝ) * (m_tay : ℝ)
            ≤ ((2 : ℝ) ^ (14 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot) *
              ((2 : ℝ) ^ (10 : ℕ) * L_tot) := by gcongr
          _ = (2 : ℝ) ^ (24 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2 := by ring
      have hlin : 2 * (perCallGates : ℝ) + 16 * (M : ℝ) ≤ 16 * G_cost := by
        dsimp only [G_cost]; linarith only [Nat.cast_nonneg (α := ℝ) perCallGates, hM1r]
      have h1 : (shotGates : ℝ) =
          10 * ((r_seg : ℝ) * (m_tay : ℝ)) * (2 * (perCallGates : ℝ) + 16 * (M : ℝ)) + (M : ℝ) := by
        dsimp only [shotGates]; push_cast; ring
      rw [h1]
      have hterm1 : 10 * ((r_seg : ℝ) * (m_tay : ℝ)) * (2 * (perCallGates : ℝ) + 16 * (M : ℝ)) ≤
          ((160 : ℝ) * (2 : ℝ) ^ (24 : ℕ)) * ((WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2 * G_cost) := by
        calc _ ≤ 10 * ((2 : ℝ) ^ (24 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2) * (16 * G_cost) := by gcongr
          _ = _ := by ring
      have hM_le : (M : ℝ) ≤ (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2 * G_cost := by
        have hL2 : 1 ≤ L_tot ^ 2 := one_le_pow₀ hLtot1
        have h1a : 1 ≤ (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot ^ 2 := by nlinarith only [hΛ1, hL2]
        have h1b : 1 ≤ (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot ^ 2 * G_cost := by nlinarith only [h1a, hG1]
        nlinarith only [h1b, hM1r]
      have h161 : (160 : ℝ) * (2 : ℝ) ^ (24 : ℕ) + 1 ≤ (2 : ℝ) ^ (32 : ℕ) := by norm_num
      have hcore_nn : 0 ≤ (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2 * G_cost := by positivity
      calc 10 * ((r_seg : ℝ) * (m_tay : ℝ)) * (2 * (perCallGates : ℝ) + 16 * (M : ℝ)) + (M : ℝ)
          ≤ ((160 : ℝ) * (2 : ℝ) ^ (24 : ℕ) + 1) * ((WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2 * G_cost) :=
            (add_le_add hterm1 hM_le).trans_eq (by ring)
        _ ≤ (2 : ℝ) ^ (32 : ℕ) * ((WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2 * G_cost) :=
            mul_le_mul_of_nonneg_right h161 hcore_nn
        _ = _ := by ring
    have hconst : (2 : ℝ) ^ (44 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) ≤ freshStageWorkConst := by
      unfold freshStageWorkConst
      have h1 : WUP.FeedbackInfo.freshEngineLambda + 16 ≤ (WUP.FeedbackInfo.freshEngineLambda + 256) ^ 3 := by
        have hge : 1 ≤ WUP.FeedbackInfo.freshEngineLambda + 256 := by linarith only [hΛ1]
        have hsq : WUP.FeedbackInfo.freshEngineLambda + 256 ≤ (WUP.FeedbackInfo.freshEngineLambda + 256) ^ 2 := by
          nlinarith only [hge]
        nlinarith only [hge, hsq]
      have h2 : (2 : ℝ) ^ (44 : ℕ) ≤ (2 : ℝ) ^ (50 : ℕ) := by norm_num
      nlinarith only [h1, h2, hΛ1]
    have hPLX1 : 1 ≤ paperLog (X : ℝ) := paperLog_ge_one _
    have hC1 := freshL2EngineSpec_of_feedbackInfo.hC_fresh
    have hcore_nn : 0 ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 * (M : ℝ) *
        (paperLog (X : ℝ)) ^ 3 * L_tot ^ 2 * G_cost := by positivity
    calc (CostedBatchProtocol.transcriptGates τ : ℝ)
        ≤ (B_tot : ℝ) * (shotGates : ℝ) := hr_g
      _ ≤ (freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (X : ℝ)) ^ 3) *
            ((2 : ℝ) ^ (32 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2 * G_cost) := by gcongr
      _ = ((2 : ℝ) ^ (44 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16)) *
            (freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 * (M : ℝ) *
              (paperLog (X : ℝ)) ^ 3 * L_tot ^ 2 * G_cost) := by ring
      _ ≤ freshStageWorkConst *
            (freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 * (M : ℝ) *
              (paperLog (X : ℝ)) ^ 3 * L_tot ^ 2 * G_cost) := mul_le_mul_of_nonneg_right hconst hcore_nn
      _ = _ := by ring

/-- **Zero Black-Box Oracle Calls for `compiledFreshStageCosted` when `perCallOracles = 0`:**
    When all observable gates are compiled into Clifford+T (`perCallOracles = 0`), every transcript
    executes `0` oracle calls (`transcriptOracleCalls τ = 0`). -/
theorem compiledFreshStageCosted_oracles_zero {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates auxQubits : ℕ)
    (τ : (compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates 0 auxQubits).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  generalize hPeq : compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
    perCallGates 0 auxQubits = P at τ ⊢
  by_cases hξ1 : 1 ≤ ξ_stage
  · unfold compiledFreshStageCosted at hPeq
    simp only [hξ1, ↓reduceDIte] at hPeq
    subst hPeq; rcases τ with ⟨⟩; rfl
  · unfold compiledFreshStageCosted at hPeq
    simp only [hξ1, ↓reduceDIte] at hPeq
    subst hPeq
    have hmap_o := CostedBatchProtocol.costedMap_transcriptOracleCalls_le (nextPeelingSigns σ) M 0 _
      (CostedBatchProtocol.costedMap_transcriptOracleCalls_le _ _ 0 _
        (compiledFeedbackPrefixCosted_oracles_le _ _ _ _
          (fun _ => 0)
          (fun _ _ τ' => by
            rcases τ' with ⟨_, ⟨⟩⟩
            change 10 * _ * _ * (2 * 0) + 0 ≤ 0
            simp)
          _ le_rfl)) τ
    simp only [mul_zero, Finset.sum_const_zero] at hmap_o
    exact Nat.eq_zero_of_le_zero hmap_o

/-- **Separated Classical Word-RAM Bit-Operations Bound for `compiledFreshStageCosted`:**
    Bounds `CostedBatchProtocol.transcriptBitOps` cleanly and separately from Clifford+T gates:
    `transcriptBitOps τ ≤ 2^40 * C_fresh * q³ * M * (paperLog X)⁵ * L_tot`! -/
theorem compiledFreshStageCosted_bitOps_le {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits).Transcript) :
    (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤
      (2 : ℝ) ^ (40 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
        (paperLog (X : ℝ)) ^ 5 * paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage)) := by
  generalize hPeq : compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
    perCallGates perCallOracles auxQubits = P at τ ⊢
  by_cases hξ1 : 1 ≤ ξ_stage
  · unfold compiledFreshStageCosted at hPeq
    simp only [hξ1, ↓reduceDIte] at hPeq
    subst hPeq; rcases τ with ⟨⟩
    change ((0 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]
    have hC := freshL2EngineSpec_of_feedbackInfo.hC_fresh
    have hPLX := paperLog_ge_one (X : ℝ)
    have hPLt := paperLog_ge_one (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))
    positivity
  · unfold compiledFreshStageCosted at hPeq
    simp only [hξ1, ↓reduceDIte] at hPeq
    subst hPeq
    have hξ_lt : ξ_stage < 1 := lt_of_not_ge hξ1
    obtain ⟨_, hg1, _, hs1, hB1, hkX, hg_le, _, hs_le, _, haStar_le⟩ := freshParams_peeling_bounds hq2 hX2
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
    let T := fp.g * fp.s
    let B_tot : ℕ := (fp.g + 1) * fp.s * fp.B
    let shotBitOps : ℕ := M * (fp.kX + fp.aStar + fp.g + T + 4)
    let postBitOps : ℕ := M * (T + 2)
    let L_tot : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))
    let E := fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
    let hE_bd := fun i => compiledEffect_bounds V hV
      (stageAccTable z p_mid Δ k σ) (stageAccTable_le_one z p_mid Δ k σ) i
    let hop := effect_half_op_bounds E (fun i => (hE_bd i).1) (fun i => (hE_bd i).2)
    let tests : Fin M → QuantumTest (Fin K → QubitVec n) := fun i =>
      mkQuantumTestOfRD ((1 / 2 : ℝ) • E i) ((1 / 4 : ℝ) • E i) (hop i).2.2.2
    let S := freshFeedbackSpec tests (X : ℝ) η 1
    have hmap_b := CostedBatchProtocol.costedMap_transcriptBitOps_le (nextPeelingSigns σ) M 0 _
      (CostedBatchProtocol.costedMap_transcriptBitOps_le _ postBitOps 0 _
        (compiledFeedbackPrefixCosted_bitOps_le S _ _ _
          (fun _ => shotBitOps)
          (fun _ _ τ' => by
            rcases τ' with ⟨_, ⟨⟩⟩
            change shotBitOps + 0 ≤ shotBitOps
            omega)
          (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1) le_rfl)) τ
    have hsum_B : ∑ t ∈ Finset.range (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1),
        S.B_nat t * shotBitOps = B_tot * shotBitOps := by
      rw [← Finset.sum_mul]; congr 1
      rw [Finset.sum_range_succ']
      have h0 : S.B_nat 0 = fp.s * fp.B := by simp [StateIndepFeedbackSpec.B_nat]; rfl
      have hp : ∀ t, S.B_nat (t + 1) = fp.B := fun t => by simp [StateIndepFeedbackSpec.B_nat]; rfl
      simp_rw [h0, hp, Finset.sum_const, Finset.card_range, smul_eq_mul]
      change fp.g * fp.s * fp.B + fp.s * fp.B = (fp.g + 1) * fp.s * fp.B; ring
    have hnat_b : CostedBatchProtocol.transcriptBitOps τ ≤ B_tot * shotBitOps + postBitOps + M := by
      have h1 : CostedBatchProtocol.transcriptBitOps τ ≤
          (∑ t ∈ Finset.range (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1), S.B_nat t * shotBitOps) +
            postBitOps + M := hmap_b.trans (by omega)
      rwa [hsum_B] at h1
    have hr_b : (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤
        (B_tot : ℝ) * (shotBitOps : ℝ) + (postBitOps : ℝ) + (M : ℝ) := by exact_mod_cast hnat_b
    have hBtot_r : (B_tot : ℝ) ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (X : ℝ)) ^ 3 := by
      have hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2 := fun i => by
        rw [(mkQuantumTestOfRD_R_D _ _ (hop i).2.2.2).1]; exact (hop i).2.2.1
      have hω₀ : MState (Fin K → QubitVec n) := MState.pure (Ket.basis (fun _ _ => 0))
      have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      have hthm := (WUP.FeedbackInfo.thm_l2_engine_fresh_single_probe (X := (X : ℝ)) tests hR_norm hω₀
        0 (fun τ => Finset.sum_nonneg fun i _ => QuantumTest.testVar_nonneg (tests i) τ)
        (by exact_mod_cast hXM) (by exact_mod_cast hX2)
        (by positivity : (0 : ℝ) < 1 / (64 * (q : ℝ)))
        (by rw [div_le_one (by linarith)]; linarith) zero_lt_one le_rfl).1
      refine hthm.trans ?_
      have hinv : (1 * (1 / (64 * (q : ℝ))))⁻¹ ^ 2 = (64 * (q : ℝ)) ^ 2 := by rw [one_mul, one_div, inv_inv]
      rw [hinv]
      have hfac : 0 ≤ (64 * (q : ℝ)) ^ 2 * (paperLog (X : ℝ)) ^ 3 := by
        have := paperLog_ge_one (X : ℝ); positivity
      have hC : WUP.FeedbackInfo.freshEngineCopyConst ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh := le_max_right _ _
      simpa [mul_assoc, paperLog] using mul_le_mul_of_nonneg_right hC hfac
    have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hPLX1 : 1 ≤ paperLog (X : ℝ) := paperLog_ge_one _
    have hLtot1 : 1 ≤ L_tot := paperLog_ge_one _
    have hC1 := freshL2EngineSpec_of_feedbackInfo.hC_fresh
    have hT_r : (T : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) * (q : ℝ) * (paperLog (X : ℝ)) ^ 2 := by
      dsimp only [T]; push_cast
      calc (fp.g : ℝ) * (fp.s : ℝ)
          ≤ (8 * paperLog (X : ℝ)) * ((2 : ℝ) ^ (22 : ℕ) * (q : ℝ) * paperLog (X : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ (25 : ℕ) * (q : ℝ) * (paperLog (X : ℝ)) ^ 2 := by ring
    have hqX_le_Ltot : paperLog (max 2 ((q : ℝ) * (X : ℝ))) ≤ L_tot := by
      dsimp only [L_tot]
      refine paperLog_mono (by positivity) (max_le (le_max_left _ _) ?_)
      have h1 : (q : ℝ) * (X : ℝ) ≤ (M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage := by
        rw [le_div_iff₀ hξ]
        have hqX : (0 : ℝ) < (q : ℝ) * (X : ℝ) := by positivity
        nlinarith only [hM1r, hξ_lt, hqX]
      exact h1.trans (le_max_right _ _)
    have hbit_r : (shotBitOps : ℝ) ≤ (2 : ℝ) ^ (27 : ℕ) * (q : ℝ) * (M : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot := by
      have haS : (fp.aStar : ℝ) ≤ 15 * L_tot := haStar_le.trans (by linarith)
      have hPL2 : paperLog (X : ℝ) ≤ (paperLog (X : ℝ)) ^ 2 := by nlinarith only [hPLX1]
      have hbase : 1 ≤ (q : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot := by
        have h1 : 1 ≤ (q : ℝ) * (paperLog (X : ℝ)) ^ 2 := by nlinarith only [hq2r, hPLX1, hPL2]
        nlinarith only [h1, hLtot1]
      have hT_L : (T : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) * ((q : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot) := by
        calc (T : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) * (q : ℝ) * (paperLog (X : ℝ)) ^ 2 := hT_r
          _ ≤ ((2 : ℝ) ^ (25 : ℕ) * (q : ℝ) * (paperLog (X : ℝ)) ^ 2) * L_tot :=
              le_mul_of_one_le_right (by positivity) hLtot1
          _ = _ := by ring
      have hqL : paperLog (X : ℝ) ≤ (q : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot := by
        calc paperLog (X : ℝ) ≤ (paperLog (X : ℝ)) ^ 2 := hPL2
          _ ≤ (q : ℝ) * (paperLog (X : ℝ)) ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith)
          _ ≤ ((q : ℝ) * (paperLog (X : ℝ)) ^ 2) * L_tot := le_mul_of_one_le_right (by positivity) hLtot1
      have hL_le : L_tot ≤ (q : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot := by
        have h1 : 1 ≤ (q : ℝ) * (paperLog (X : ℝ)) ^ 2 := by nlinarith only [hq2r, hPLX1, hPL2]
        exact le_mul_of_one_le_left (by positivity) h1
      have hcoef : (2 : ℝ) ^ (25 : ℕ) + 30 ≤ (2 : ℝ) ^ (27 : ℕ) := by norm_num
      have hinner : (fp.kX : ℝ) + (fp.aStar : ℝ) + (fp.g : ℝ) + (T : ℝ) + 4 ≤
          (2 : ℝ) ^ (27 : ℕ) * ((q : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot) := by
        calc _ ≤ ((2 : ℝ) ^ (25 : ℕ) + 30) * ((q : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot) := by
                linarith [hkX, hg_le, haS, hT_L, hqL, hL_le, hbase]
          _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)
      dsimp only [shotBitOps]; push_cast
      calc (M : ℝ) * ((fp.kX : ℝ) + (fp.aStar : ℝ) + (fp.g : ℝ) + (T : ℝ) + 4)
          ≤ (M : ℝ) * ((2 : ℝ) ^ (27 : ℕ) * ((q : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot)) := by gcongr
        _ = _ := by ring
    have hpost_r : (postBitOps : ℝ) + (M : ℝ) ≤ (2 : ℝ) ^ (27 : ℕ) * (q : ℝ) * (M : ℝ) * (paperLog (X : ℝ)) ^ 2 := by
      dsimp only [postBitOps]; push_cast
      have h1 : 1 ≤ (q : ℝ) * (paperLog (X : ℝ)) ^ 2 := by
        have h2 : 1 ≤ (paperLog (X : ℝ)) ^ 2 := one_le_pow₀ hPLX1
        nlinarith only [hq2r, h2]
      have hcoef : (2 : ℝ) ^ (25 : ℕ) + 3 ≤ (2 : ℝ) ^ (27 : ℕ) := by norm_num
      have hinner : (T : ℝ) + 3 ≤ (2 : ℝ) ^ (27 : ℕ) * ((q : ℝ) * (paperLog (X : ℝ)) ^ 2) :=
        (by linarith [hT_r, h1] : (T : ℝ) + 3 ≤ ((2 : ℝ) ^ (25 : ℕ) + 3) * ((q : ℝ) * (paperLog (X : ℝ)) ^ 2)).trans
          (mul_le_mul_of_nonneg_right hcoef (by positivity))
      calc (M : ℝ) * ((T : ℝ) + 2) + (M : ℝ) = (M : ℝ) * ((T : ℝ) + 3) := by ring
        _ ≤ (M : ℝ) * ((2 : ℝ) ^ (27 : ℕ) * ((q : ℝ) * (paperLog (X : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = _ := by ring
    have hmain_prod : (B_tot : ℝ) * (shotBitOps : ℝ) ≤
        (2 : ℝ) ^ (39 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
          (paperLog (X : ℝ)) ^ 5 * L_tot := by
      calc (B_tot : ℝ) * (shotBitOps : ℝ)
          ≤ (freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (X : ℝ)) ^ 3) *
            ((2 : ℝ) ^ (27 : ℕ) * (q : ℝ) * (M : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot) := by gcongr
        _ = (2 : ℝ) ^ (39 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
            (paperLog (X : ℝ)) ^ 5 * L_tot := by ring
    have hpost_absorb : (postBitOps : ℝ) + (M : ℝ) ≤
        (2 : ℝ) ^ (39 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
          (paperLog (X : ℝ)) ^ 5 * L_tot := by
      have hq3 : (q : ℝ) ≤ (q : ℝ) ^ 3 := by
        have hq2' : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq2r]
        nlinarith only [hq2r, hq2']
      have hPL5 : (paperLog (X : ℝ)) ^ 2 ≤ (paperLog (X : ℝ)) ^ 5 := pow_le_pow_right₀ hPLX1 (by omega)
      have h27 : (2 : ℝ) ^ (27 : ℕ) ≤ (2 : ℝ) ^ (39 : ℕ) := by norm_num
      have hC_L : 1 ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh * L_tot := by nlinarith only [hC1, hLtot1]
      refine hpost_r.trans ?_
      calc (2 : ℝ) ^ (27 : ℕ) * (q : ℝ) * (M : ℝ) * (paperLog (X : ℝ)) ^ 2
          ≤ (2 : ℝ) ^ (39 : ℕ) * (q : ℝ) ^ 3 * (M : ℝ) * (paperLog (X : ℝ)) ^ 5 := by gcongr
        _ ≤ ((2 : ℝ) ^ (39 : ℕ) * (q : ℝ) ^ 3 * (M : ℝ) * (paperLog (X : ℝ)) ^ 5) *
              (freshL2EngineSpec_of_feedbackInfo.C_fresh * L_tot) := le_mul_of_one_le_right (by positivity) hC_L
        _ = _ := by ring
    have h40 : (2 : ℝ) ^ (39 : ℕ) + (2 : ℝ) ^ (39 : ℕ) = (2 : ℝ) ^ (40 : ℕ) := by
      rw [show (40 : ℕ) = 39 + 1 by rfl, pow_succ]; ring
    refine hr_b.trans ?_
    rw [add_assoc]
    exact (add_le_add hmain_prod hpost_absorb).trans_eq (by rw [← h40]; ring)

/-- Explicit live-qubit breakdown separating batch data qubits (`n * K`) from the `M` single-qubit
    probes (`probeQubits = M`) and the remaining sampler + clean-simulation auxiliary wires
    (`O(S + log(M / ε))`), giving literal **`M + O(S + log(M / ε))`** extra qubits! -/
structure FreshSpaceBreakdown where
  batchDataQubits : ℕ
  probeQubits : ℕ
  samplerAndSimAuxQubits : ℕ

def FreshSpaceBreakdown.extraAuxQubits (b : FreshSpaceBreakdown) : ℕ :=
  b.probeQubits + b.samplerAndSimAuxQubits

def FreshSpaceBreakdown.totalPeakQubits (b : FreshSpaceBreakdown) : ℕ :=
  b.batchDataQubits + b.extraAuxQubits

/-- Stage-level space breakdown matching `compiledFreshStageCosted`'s exact `shotLiveQubits`. -/
def freshStageSpaceBreakdown (n M K q X auxQubits : ℕ) (ξ_stage : ℝ) : FreshSpaceBreakdown :=
  let η : ℝ := 1 / (64 * (q : ℝ))
  let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
  let T := fp.g * fp.s
  let B_tot : ℕ := (fp.g + 1) * fp.s * fp.B
  let N_ab : ℕ := (T + 1) * max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊
  let c_μ : ℝ := 2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)
  let C_ab : ℝ := max 256 (4 * c_μ ^ 2)
  let L_ab : ℝ := paperLog ((M * N_ab : ℕ) : ℝ)
  let t_max : ℝ := ((M : ℝ) / 2) * (64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) *
    Real.sqrt (C_ab * L_ab) + 9)
  let ξ_shot : ℝ := ξ_stage / (2 * (B_tot : ℝ))
  let r_seg : ℕ := max 1 ⌈2 * t_max⌉₊
  let m_tay : ℕ := max 1 (Nat.clog 2 ⌈32 * (r_seg : ℝ) / ξ_shot⌉₊)
  { batchDataQubits := n * K
    probeQubits := M
    samplerAndSimAuxQubits := auxQubits + Nat.clog 2 (2 * M) + 2 * Nat.clog 2 (2 * m_tay + 1) + 4 }

/-- Exact peak-qubit breakdown for `compiledFreshStageCosted`:
    `transcriptPeakQubits τ ≤ b.totalPeakQubits` with `b.probeQubits = M` and
    `b.samplerAndSimAuxQubits ≤ auxQubits + 64 * (L_tot + 1)`. -/
theorem compiledFreshStageCosted_space_le {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits).Transcript) :
    let b := freshStageSpaceBreakdown n M K q X auxQubits ξ_stage
    CostedBatchProtocol.transcriptPeakQubits τ ≤ b.totalPeakQubits ∧
    b.batchDataQubits = n * K ∧
    b.probeQubits = M ∧
    (ξ_stage < 1 →
      (b.samplerAndSimAuxQubits : ℝ) ≤
        (auxQubits : ℝ) + 64 * (paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage)) + 1)) := by
  intro b
  refine ⟨?_, rfl, rfl, fun hξ_lt => ?_⟩
  · generalize hPeq : compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits = P at τ ⊢
    by_cases hξ1 : 1 ≤ ξ_stage
    · unfold compiledFreshStageCosted at hPeq
      simp only [hξ1, ↓reduceDIte] at hPeq
      subst hPeq; rcases τ with ⟨⟩; exact Nat.zero_le _
    · unfold compiledFreshStageCosted at hPeq
      simp only [hξ1, ↓reduceDIte] at hPeq
      subst hPeq
      have hmap_q := CostedBatchProtocol.costedMap_transcriptPeakQubits_le (nextPeelingSigns σ) M 0 _
        (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ _ 0 _
          (compiledFeedbackPrefixCosted_peakQubits_le _ _ _ _ b.totalPeakQubits
            (fun _ _ τ' => by
              rcases τ' with ⟨_, ⟨⟩⟩
              change max _ _ ≤ b.totalPeakQubits
              have heq : n * K + M + auxQubits + Nat.clog 2 (2 * M) +
                  2 * Nat.clog 2 (2 * max 1 (Nat.clog 2 ⌈32 *
                    ((max 1 ⌈2 * (((M : ℝ) / 2) * (64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) *
                      Real.sqrt (max 256 (4 * (2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)) ^ 2) *
                        paperLog ((M * (((WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).g *
                          (WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).s + 1) *
                          max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊) : ℕ) : ℝ)) + 9))⌉₊ : ℕ) : ℝ) /
                    (ξ_stage / (2 * ((((WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).g + 1) *
                      (WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).s *
                      (WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).B : ℕ) : ℝ)))⌉₊) + 1) + 4 =
                  b.totalPeakQubits := by
                dsimp only [b, FreshSpaceBreakdown.totalPeakQubits, FreshSpaceBreakdown.extraAuxQubits,
                  freshStageSpaceBreakdown]
                omega
              rw [heq]; exact max_le le_rfl le_rfl)
            _ le_rfl)) τ
      exact hmap_q.trans (by omega)
  · obtain ⟨_, _, _, hanc_le⟩ := freshStage_sim_param_bounds_h5 hM hq2 hX2 hξ hξ_lt
    dsimp only [b, freshStageSpaceBreakdown]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    linarith only [hanc_le]

end StageResourceSeparation

/-! ## Section 2: Sharp Single-Run Level Summations (`q²` Gates, Polynomial `bitOps`, `1*M + O(S+log)` Aux) -/

section SingleRunSummations

private lemma h5_sum_fin_rev_eq_range (J : ℕ) (f : ℕ → ℝ) :
    ∑ j : Fin J, f (J - 1 - j.val) = ∑ l ∈ Finset.range J, f l := by
  let e : Fin J ≃ Fin J :=
    { toFun := fun j => ⟨J - 1 - j.val, by omega⟩
      invFun := fun j => ⟨J - 1 - j.val, by omega⟩
      left_inv := fun j => Fin.ext (by dsimp; omega)
      right_inv := fun j => Fin.ext (by dsimp; omega) }
  calc ∑ j : Fin J, f (J - 1 - j.val)
      = ∑ j : Fin J, f (e j).val := rfl
    _ = ∑ j : Fin J, f j.val := Equiv.sum_comp e (fun j : Fin J => f j.val)
    _ = ∑ l ∈ Finset.range J, f l := Fin.sum_univ_eq_sum_range f J

/-- **Sharp `q²` Clifford+T Gate Summation Across All Peeling Levels (`lem:shared-qsvt-compile`):**
    Sums `peelingStages * (C_work * C_fresh * q² * M * (paperLog X_l)³ * L_tot² * (res.cliffordTGates + M + 1))`
    over all `J = peelingLevels ε` levels, proving exact **`q² · (M² S / ε + M n / ε²) · L_gate ^ (sk.polyDeg + 11)`**
    with `L_gate` completely independent of `q`! -/
lemma fresh_single_run_gates_q2_sum_le {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (sk : SolovayKitaevSpec) (C_work C_fresh : ℝ) (hC_work : 1 ≤ C_work) (hC_fresh : 1 ≤ C_fresh)
    (hgate_all : ∀ j : Fin (peelingLevels ε),
      let l := peelingLevels ε - 1 - j.val
      ((projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk).cliffordTGates : ℝ) ≤
        sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
          ((peelingK M k_q j.val l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ)) *
          (paperLog (max 2 ((M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
            (peelingX M l : ℝ) / ε))) ^ (sk.polyDeg + 3)) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    (∑ j : Fin J,
      let l := J - 1 - j.val
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M k_q ε j
      let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
      (peelingStages M k_q l : ℝ) *
        (C_work * C_fresh * (q : ℝ) ^ 2 * (M : ℝ) * (paperLog (X_l : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ 2 *
          ((res.cliffordTGates : ℝ) + (M : ℝ) + 1))) ≤
      C_work * C_fresh * (q : ℝ) ^ 2 * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
        L_gate ^ (sk.polyDeg + 11) := by
  intro J q L_gate
  have hL_ge1 : 1 ≤ L_gate := paperLog_ge_one _
  have hPLM_le : paperLog (M : ℝ) ≤ L_gate := paperLog_M_le_L_gate hM hS hε0 hε1
  have hPLMeps_le : paperLog ((M : ℝ) / ε) ≤ L_gate := paperLog_Meps_le_L_gate hM hS hε0
  let a₀ : ℝ := ((12 + 3 * Nat.clog 2 M : ℕ) : ℝ)
  have ha0_bd := peelingAExp_paperLog_bounds hM 0
  have ha0_ge1 : 1 ≤ a₀ := ha0_bd.1
  have ha0_ub : a₀ ≤ 18 * L_gate := ha0_bd.2.1.trans (by linarith)
  set C_sk : ℝ := max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (43 : ℕ) * L_gate ^ (sk.polyDeg + 3)
  have hCsk_ge1 : 1 ≤ C_sk := by
    dsimp only [C_sk]
    have h1 : (1 : ℝ) ≤ max 1 sk.constC := le_max_left _ _
    have h2 : (1 : ℝ) ≤ (8400 : ℝ) ^ sk.polyDeg := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (43 : ℕ) := by norm_num
    have h4 : (1 : ℝ) ≤ L_gate ^ (sk.polyDeg + 3) := one_le_pow₀ hL_ge1
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4
  have hkq1 : (1 : ℝ) ≤ (k_q : ℝ) := by exact_mod_cast hkq
  have hterm : ∀ j : Fin J,
      let l := J - 1 - j.val
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M k_q ε j
      let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
      (peelingStages M k_q l : ℝ) *
        (C_work * C_fresh * (q : ℝ) ^ 2 * (M : ℝ) * (paperLog (X_l : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ 2 *
          ((res.cliffordTGates : ℝ) + (M : ℝ) + 1)) ≤
      C_work * C_fresh * (q : ℝ) ^ 2 * C_sk * 5000 * L_gate ^ 2 *
        (18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6) +
         18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5) +
         2 * 18 ^ 4 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 4) := by
    intro j l X_l ξ_j res
    set K_j := peelingK M k_q j.val l
    have hres_le := peeling_res_gates_le_Csk hM hS hε0 hε1 hMeps2 hkq hkq_le sk j (hgate_all j)
    have hlogξ : paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j)) ≤ 50 * L_gate :=
      (stageLogArg_le_paperLog_Meps hM hε0 hε1 hMeps2 hkq hkq_le j).trans (by linarith)
    have hlogξ2 : (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ 2 ≤ 2500 * L_gate ^ 2 := by
      calc _ ≤ (50 * L_gate) ^ 2 := pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hlogξ 2
        _ = 2500 * L_gate ^ 2 := by ring
    have ha_eq : (peelingAExp M l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.1
    have hPLX : paperLog (X_l : ℝ) = a₀ + (l : ℝ) :=
      (peelingAExp_paperLog_bounds hM l).2.2.2.trans ha_eq
    have hL_le : (peelingStages M k_q l : ℝ) ≤ 2 * (a₀ + (l : ℝ)) := by
      have h1 := (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le l)).2.2.1
      rw [ha_eq] at h1
      exact h1.trans (div_le_self (by positivity) hkq1)
    have ha_le_18 : a₀ + (l : ℝ) ≤ 18 * L_gate := by
      rw [← ha_eq]; exact (peelingAExp_le_18_paperLog_Meps hM hε0 hε1 hMeps2 j).trans (by linarith)
    have hK_ub : (K_j : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 := by
      have h1 := (peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)).2.2
      rw [ha_eq] at h1
      refine h1.trans ?_
      apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hε0)
      exact le_mul_of_one_le_right (sq_nonneg ε) hkq1
    have hsqrtK_ub : Real.sqrt (K_j : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε := by
      have h1 : Real.sqrt (K_j : ℝ) ≤ Real.sqrt (18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2) :=
        Real.sqrt_le_sqrt hK_ub
      have h916 : (9 / 16 : ℝ) ^ l = ((3 / 4 : ℝ) ^ l) ^ 2 := by
        rw [← pow_mul, mul_comm l 2, pow_mul]; norm_num
      have hsq : 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 =
          18504 * ((a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) ^ 2 := by rw [h916]; ring
      rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)] at h1
      have hrt : Real.sqrt 18504 ≤ 18504 := by
        calc Real.sqrt 18504 ≤ Real.sqrt (18504 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 18504 := Real.sqrt_sq (by norm_num)
      have hrew : (18504 : ℝ) * ((a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) =
          18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε := by ring
      exact h1.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right hrt (by positivity)) hrew)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hM_le_MS : (M : ℝ) ≤ (M : ℝ) * (S : ℝ) / ε := by
      have h1 : (1 : ℝ) ≤ (S : ℝ) / ε := by rw [le_div_iff₀ hε0]; linarith
      calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
        _ ≤ (M : ℝ) * ((S : ℝ) / ε) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (M : ℝ) * (S : ℝ) / ε := by ring
    have hbracket :
        (res.cliffordTGates : ℝ) + (M : ℝ) + 1 ≤
        C_sk * ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ) +
          2 * ((M : ℝ) * (S : ℝ) / ε)) := by
      have hM2 : (M : ℝ) + 1 ≤ 2 * ((M : ℝ) * (S : ℝ) / ε) := by linarith
      have h3 := hM2.trans (le_mul_of_one_le_left (by positivity) hCsk_ge1)
      linarith
    rw [hPLX]
    have hprod_bound :
        (peelingStages M k_q l : ℝ) *
          (C_work * C_fresh * (q : ℝ) ^ 2 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 3 *
            (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ 2 *
            ((res.cliffordTGates : ℝ) + (M : ℝ) + 1)) ≤
        C_work * C_fresh * (q : ℝ) ^ 2 * C_sk * 5000 * L_gate ^ 2 *
          ((M : ℝ) * (a₀ + (l : ℝ)) ^ 4 *
            ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ) +
              2 * ((M : ℝ) * (S : ℝ) / ε))) := by
      have h1 := mul_le_mul hlogξ2 hbracket (by positivity) (by positivity)
      have h2 := mul_le_mul hL_le
        (mul_le_mul_of_nonneg_left h1 (show 0 ≤ C_work * C_fresh * (q : ℝ) ^ 2 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 3 by positivity))
        (by positivity) (by positivity)
      linarith
    refine hprod_bound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hpart1 : (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * ((K_j : ℝ) * (n : ℝ)) ≤
        18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6) := by
      have hmul := mul_le_mul_of_nonneg_left hK_ub (show 0 ≤ (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (n : ℝ) by positivity)
      calc (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * ((K_j : ℝ) * (n : ℝ))
          = (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (n : ℝ) * (K_j : ℝ) := by ring
        _ ≤ (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (n : ℝ) *
            (18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2) := hmul
        _ = 18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6) := by ring
    have hpart2 : (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ)) ≤
        18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5) := by
      have hmul := mul_le_mul_of_nonneg_left hsqrtK_ub (show 0 ≤ (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (M : ℝ) * (S : ℝ) by positivity)
      calc (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ))
          = (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (M : ℝ) * (S : ℝ) * Real.sqrt (K_j : ℝ) := by ring
        _ ≤ (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (M : ℝ) * (S : ℝ) *
            (18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) := hmul
        _ = 18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5) := by ring
    have hpart3 : (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (2 * ((M : ℝ) * (S : ℝ) / ε)) ≤
        2 * 18 ^ 4 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 4 := by
      have hpow4 : (a₀ + (l : ℝ)) ^ 4 ≤ (18 * L_gate) ^ 4 := pow_le_pow_left₀ (by positivity) ha_le_18 4
      calc (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (2 * ((M : ℝ) * (S : ℝ) / ε))
          = 2 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (a₀ + (l : ℝ)) ^ 4 := by ring
        _ ≤ 2 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (18 * L_gate) ^ 4 :=
            mul_le_mul_of_nonneg_left hpow4 (by positivity)
        _ = 2 * 18 ^ 4 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 4 := by ring
    linarith
  have hsum6 := (geom_poly_sum_bound (d := 6) (by omega) ha0_ge1 J).2.2.2
  have hsum5 := (geom_poly_sum_bound (d := 5) (by omega) ha0_ge1 J).2.1
  have hJ_le : (J : ℝ) ≤ 4 * L_gate := (peelingLevels_le_four_paperLog hM hε0 hε1 hMeps2).trans (by linarith)
  have hS1 : ∑ j : Fin J, (9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 6 ≤
      20 * (40 : ℝ) ^ 6 * (18 : ℝ) ^ 6 * L_gate ^ 6 := by
    rw [h5_sum_fin_rev_eq_range J (fun l => (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6)]
    calc ∑ l ∈ Finset.range J, (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6
        ≤ 20 * (40 : ℝ) ^ 6 * a₀ ^ 6 := hsum6
      _ ≤ 20 * (40 : ℝ) ^ 6 * (18 * L_gate) ^ 6 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha0_ub 6) (by positivity)
      _ = 20 * (40 : ℝ) ^ 6 * (18 : ℝ) ^ 6 * L_gate ^ 6 := by ring
  have hS2 : ∑ j : Fin J, (3 / 4 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 5 ≤
      20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 6 := by
    rw [h5_sum_fin_rev_eq_range J (fun l => (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5)]
    have hL56 : L_gate ^ 5 ≤ L_gate ^ 6 := pow_le_pow_right₀ hL_ge1 (by omega)
    calc ∑ l ∈ Finset.range J, (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5
        ≤ 20 * (40 : ℝ) ^ 5 * a₀ ^ 5 := hsum5
      _ ≤ 20 * (40 : ℝ) ^ 5 * (18 * L_gate) ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha0_ub 5) (by positivity)
      _ = 20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 5 := by ring
      _ ≤ 20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 6 :=
          mul_le_mul_of_nonneg_left hL56 (by positivity)
  have hS3 : (J : ℝ) * L_gate ^ 4 ≤ 4 * L_gate ^ 6 := by
    have hL56 : L_gate ^ 5 ≤ L_gate ^ 6 := pow_le_pow_right₀ hL_ge1 (by omega)
    calc (J : ℝ) * L_gate ^ 4 ≤ (4 * L_gate) * L_gate ^ 4 := mul_le_mul_of_nonneg_right hJ_le (by positivity)
      _ = 4 * L_gate ^ 5 := by ring
      _ ≤ 4 * L_gate ^ 6 := mul_le_mul_of_nonneg_left hL56 (by norm_num)
  have hsum_le :
      (∑ j : Fin J,
        (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          (C_work * C_fresh * (q : ℝ) ^ 2 * (M : ℝ) * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3 *
            (paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j))) ^ 2 *
            (((projectivePhaseResources n M (peelingKExp M k_q j.val (J - 1 - j.val))
                (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ) + (M : ℝ) + 1))) ≤
      C_work * C_fresh * (q : ℝ) ^ 2 * C_sk * 5000 * L_gate ^ 2 *
        (18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 6 * (18 : ℝ) ^ 6 * L_gate ^ 6) +
         18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 6) +
         2 * 18 ^ 4 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (4 * L_gate ^ 6)) := by
    calc ∑ j : Fin J, _
        ≤ ∑ j : Fin J, (C_work * C_fresh * (q : ℝ) ^ 2 * C_sk * 5000 * L_gate ^ 2 *
            (18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 6) +
             18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 5) +
             2 * 18 ^ 4 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 4)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = C_work * C_fresh * (q : ℝ) ^ 2 * C_sk * 5000 * L_gate ^ 2 *
            (18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) *
                (∑ j : Fin J, (9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 6) +
             18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) *
                (∑ j : Fin J, (3 / 4 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 5) +
             2 * 18 ^ 4 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((J : ℝ) * L_gate ^ 4)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 := mul_le_mul_of_nonneg_left hS1 (show 0 ≤ 18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) by positivity)
          have h2 := mul_le_mul_of_nonneg_left hS2 (show 0 ≤ 18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) by positivity)
          have h3 := mul_le_mul_of_nonneg_left hS3 (show 0 ≤ 2 * 18 ^ 4 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) by positivity)
          linarith
  refine hsum_le.trans ?_
  have hcoef1 : (5000 * (18504 * (20 * (40 : ℝ) ^ 6 * (18 : ℝ) ^ 6)) : ℝ) ≤ (2 : ℝ) ^ (117 : ℕ) := by norm_num
  have hcoef2 : (5000 * (18504 * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5) + 2 * 18 ^ 4 * 4) : ℝ) ≤ (2 : ℝ) ^ (117 : ℕ) := by norm_num
  have h2pow : (2 : ℝ) ^ (43 : ℕ) * (2 : ℝ) ^ (117 : ℕ) = (2 : ℝ) ^ (160 : ℕ) := by rw [← pow_add]
  have hLpow : L_gate ^ (sk.polyDeg + 3) * L_gate ^ 2 * L_gate ^ 6 = L_gate ^ (sk.polyDeg + 11) := by
    rw [← pow_add, ← pow_add]
  have hinner :
      5000 * (18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 6 * (18 : ℝ) ^ 6 * L_gate ^ 6) +
        18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 6) +
        2 * 18 ^ 4 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (4 * L_gate ^ 6)) ≤
      (2 : ℝ) ^ (117 : ℕ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ 6 := by
    have hnn1 : 0 ≤ (M : ℝ) * (n : ℝ) / ε ^ 2 * L_gate ^ 6 := by positivity
    have hnn2 : 0 ≤ (M : ℝ) ^ 2 * (S : ℝ) / ε * L_gate ^ 6 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hcoef1 hnn1
    have h2 := mul_le_mul_of_nonneg_right hcoef2 hnn2
    linarith
  have hC_nn : 0 ≤ C_work * C_fresh * (q : ℝ) ^ 2 * C_sk * L_gate ^ 2 := by positivity
  calc C_work * C_fresh * (q : ℝ) ^ 2 * C_sk * 5000 * L_gate ^ 2 * _
      = (C_work * C_fresh * (q : ℝ) ^ 2 * C_sk * L_gate ^ 2) *
        (5000 * (18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 6 * (18 : ℝ) ^ 6 * L_gate ^ 6) +
          18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 6) +
          2 * 18 ^ 4 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (4 * L_gate ^ 6))) := by ring
    _ ≤ (C_work * C_fresh * (q : ℝ) ^ 2 * C_sk * L_gate ^ 2) *
        ((2 : ℝ) ^ (117 : ℕ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ 6) :=
        mul_le_mul_of_nonneg_left hinner hC_nn
    _ = C_work * C_fresh * (q : ℝ) ^ 2 * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg *
        ((2 : ℝ) ^ (43 : ℕ) * (2 : ℝ) ^ (117 : ℕ)) *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
        (L_gate ^ (sk.polyDeg + 3) * L_gate ^ 2 * L_gate ^ 6) := by dsimp only [C_sk]; ring
    _ = _ := by rw [h2pow, hLpow]

/-- **Separate Polynomial Classical Bit-Operations Summation Across All Peeling Levels:**
    `≤ 2^74 * C_fresh * q³ * M * L_gate⁸` (and since `q ≤ max 2 M ≤ 2 M`, `≤ 2^77 * C_fresh * M⁴ * L_gate⁸`,
    strictly polynomial in `(n, M, S, 1/ε)`!). -/
lemma fresh_single_run_bitOps_poly_sum_le {n M S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    (∑ j : Fin J,
      let l := J - 1 - j.val
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M k_q ε j
      (peelingStages M k_q l : ℝ) *
        ((2 : ℝ) ^ (40 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
          (paperLog (X_l : ℝ)) ^ 5 * paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j)))) ≤
      (2 : ℝ) ^ (74 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * L_gate ^ 8 := by
  intro J q L_gate
  have hL_ge1 : 1 ≤ L_gate := paperLog_ge_one _
  have hPLMeps_le : paperLog ((M : ℝ) / ε) ≤ L_gate := paperLog_Meps_le_L_gate hM hS hε0
  have hC1 := freshL2EngineSpec_of_feedbackInfo.hC_fresh
  have hkq1 : (1 : ℝ) ≤ (k_q : ℝ) := by exact_mod_cast hkq
  have hJ_le : (J : ℝ) ≤ 4 * L_gate := (peelingLevels_le_four_paperLog hM hε0 hε1 hMeps2).trans (by linarith)
  have hterm : ∀ j : Fin J,
      let l := J - 1 - j.val
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M k_q ε j
      (peelingStages M k_q l : ℝ) *
        ((2 : ℝ) ^ (40 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
          (paperLog (X_l : ℝ)) ^ 5 * paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ≤
      (2 : ℝ) ^ (72 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * L_gate ^ 7 := by
    intro j l X_l ξ_j
    have ha_le : (peelingAExp M l : ℝ) ≤ 18 * L_gate :=
      (peelingAExp_le_18_paperLog_Meps hM hε0 hε1 hMeps2 j).trans (by linarith)
    have hPLX_eq : paperLog (X_l : ℝ) = (peelingAExp M l : ℝ) := by
      have h := peelingAExp_paperLog_bounds hM l
      rw [h.2.2.2, h.2.2.1]
    have hL_le : (peelingStages M k_q l : ℝ) ≤ 36 * L_gate := by
      have h1 := (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le l)).2.2.1
      exact h1.trans ((div_le_self (by positivity) hkq1).trans (by linarith))
    have hlogξ : paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j)) ≤ 50 * L_gate :=
      (stageLogArg_le_paperLog_Meps hM hε0 hε1 hMeps2 hkq hkq_le j).trans (by linarith)
    have hPLX5 : (paperLog (X_l : ℝ)) ^ 5 ≤ (18 * L_gate) ^ 5 := by
      rw [hPLX_eq]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) ha_le 5
    have hcoef : (36 : ℝ) * (2 : ℝ) ^ (40 : ℕ) * (18 : ℝ) ^ 5 * 50 ≤ (2 : ℝ) ^ (72 : ℕ) := by norm_num
    have hcore_nn : 0 ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * L_gate ^ 7 := by positivity
    have hplX0 : 0 ≤ paperLog (X_l : ℝ) := (paperLog_ge_one _).trans' zero_le_one
    have hplξ0 : 0 ≤ paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j)) := (paperLog_ge_one _).trans' zero_le_one
    calc (peelingStages M k_q l : ℝ) *
            ((2 : ℝ) ^ (40 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
              (paperLog (X_l : ℝ)) ^ 5 * paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j)))
        ≤ (36 * L_gate) *
            ((2 : ℝ) ^ (40 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
              (18 * L_gate) ^ 5 * (50 * L_gate)) := by gcongr
      _ = ((36 : ℝ) * (2 : ℝ) ^ (40 : ℕ) * (18 : ℝ) ^ 5 * 50) *
            (freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * L_gate ^ 7) := by ring
      _ ≤ (2 : ℝ) ^ (72 : ℕ) *
            (freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * L_gate ^ 7) :=
            mul_le_mul_of_nonneg_right hcoef hcore_nn
      _ = _ := by ring
  calc ∑ j : Fin J, _
      ≤ ∑ _j : Fin J, ((2 : ℝ) ^ (72 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * L_gate ^ 7) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (J : ℝ) * ((2 : ℝ) ^ (72 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * L_gate ^ 7) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (4 * L_gate) * ((2 : ℝ) ^ (72 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * L_gate ^ 7) :=
        mul_le_mul_of_nonneg_right hJ_le (by positivity)
    _ = _ := by
        have h74 : (4 : ℝ) * (2 : ℝ) ^ (72 : ℕ) = (2 : ℝ) ^ (74 : ℕ) := by norm_num
        calc (4 * L_gate) * ((2 : ℝ) ^ (72 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * L_gate ^ 7)
            = ((4 : ℝ) * (2 : ℝ) ^ (72 : ℕ)) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
                (L_gate * L_gate ^ 7) := by ring
          _ = _ := by rw [h74, ← pow_succ']

/-- Batch size of the sharp compiled fresh-inputs run (`max_j peelingK M k_q j (J - 1 - j)`). -/
def sharpFreshBatchSize (M k_q : ℕ) (ε : ℝ) : ℕ :=
  let J := peelingLevels ε
  Finset.univ.sup (fun j : Fin J => peelingK M k_q j.val (J - 1 - j.val))

lemma sharpFreshBatchSize_ge (M k_q : ℕ) (ε : ℝ) (j : Fin (peelingLevels ε)) :
    1 * peelingK M k_q j.val (peelingLevels ε - 1 - j.val) ≤ sharpFreshBatchSize M k_q ε := by
  rw [one_mul]
  exact Finset.le_sup (f := fun j : Fin (peelingLevels ε) => peelingK M k_q j.val (peelingLevels ε - 1 - j.val))
    (Finset.mem_univ j)

/-- Exact run-level space breakdown across all `J` levels of the sharp fresh-inputs protocol:
    - `batchDataQubits = n * sharpFreshBatchSize M k_q ε`,
    - `probeQubits = M` (exact coefficient `1`!),
    - `samplerAndSimAuxQubits = sup_j (freshStageSpaceBreakdown ...).samplerAndSimAuxQubits`. -/
def sharpFreshRunSpace (n M a S k_q : ℕ) (ε : ℝ) (sk : SolovayKitaevSpec) : FreshSpaceBreakdown :=
  let J := peelingLevels ε
  let q := 2 ^ k_q
  { batchDataQubits := n * sharpFreshBatchSize M k_q ε
    probeQubits := M
    samplerAndSimAuxQubits := Finset.univ.sup (fun j : Fin J =>
      let l := J - 1 - j.val
      let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
      (freshStageSpaceBreakdown n M (peelingK M k_q j.val l) q (peelingX M l) res.auxQubits
        (stageTVBudget M k_q ε j)).samplerAndSimAuxQubits) }

lemma sharpFreshRunSpace_stage_le {n M a S k_q : ℕ} {ε : ℝ} (sk : SolovayKitaevSpec)
    (j : Fin (peelingLevels ε)) :
    let J := peelingLevels ε
    let l := J - 1 - j.val
    let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
    (freshStageSpaceBreakdown n M (peelingK M k_q j.val l) (2 ^ k_q) (peelingX M l) res.auxQubits
      (stageTVBudget M k_q ε j)).totalPeakQubits ≤
      (sharpFreshRunSpace n M a S k_q ε sk).totalPeakQubits := by
  intro J l res
  unfold FreshSpaceBreakdown.totalPeakQubits FreshSpaceBreakdown.extraAuxQubits
    sharpFreshRunSpace freshStageSpaceBreakdown
  dsimp only
  have h1 : n * peelingK M k_q j.val l ≤ n * sharpFreshBatchSize M k_q ε :=
    Nat.mul_le_mul_left n (by simpa [one_mul] using sharpFreshBatchSize_ge M k_q ε j)
  have h2 : (freshStageSpaceBreakdown n M (peelingK M k_q j.val (peelingLevels ε - 1 - j.val)) (2 ^ k_q)
        (peelingX M (peelingLevels ε - 1 - j.val))
        (projectivePhaseResources n M (peelingKExp M k_q j.val (peelingLevels ε - 1 - j.val))
          (peelingAExp M (peelingLevels ε - 1 - j.val)) a S 0 sk).auxQubits
        (stageTVBudget M k_q ε j)).samplerAndSimAuxQubits ≤
      Finset.univ.sup (fun j' : Fin (peelingLevels ε) =>
        let l' := peelingLevels ε - 1 - j'.val
        let res' := projectivePhaseResources n M (peelingKExp M k_q j'.val l') (peelingAExp M l') a S 0 sk
        (freshStageSpaceBreakdown n M (peelingK M k_q j'.val l') (2 ^ k_q) (peelingX M l') res'.auxQubits
          (stageTVBudget M k_q ε j')).samplerAndSimAuxQubits) :=
    Finset.le_sup (f := fun j' : Fin (peelingLevels ε) =>
      let l' := peelingLevels ε - 1 - j'.val
      let res' := projectivePhaseResources n M (peelingKExp M k_q j'.val l') (peelingAExp M l') a S 0 sk
      (freshStageSpaceBreakdown n M (peelingK M k_q j'.val l') (2 ^ k_q) (peelingX M l') res'.auxQubits
        (stageTVBudget M k_q ε j')).samplerAndSimAuxQubits) (Finset.mem_univ j)
  dsimp only [freshStageSpaceBreakdown] at h2
  dsimp only [J, l, res] at h1 ⊢
  omega

/-- **Exact `M + O(S + log(M / ε))` Auxiliary Wire Bound (Literal Coefficient `1` on `M`!):**
    - `batchDataQubits ≤ (18504 * 40^2 * 18^2) * n * (paperLog M)^2 / (ε^2 * log₂ q)`,
    - `probeQubits = M`,
    - `samplerAndSimAuxQubits ≤ 75 * S + 37014 * paperLog (M / ε)`,
    - **`extraAuxQubits ≤ (M : ℝ) + 75 * (S : ℝ) + 37014 * paperLog ((M : ℝ) / ε)`**! -/
theorem sharpFreshRunSpace_bounds {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M) (sk : SolovayKitaevSpec)
    (haux_of : ∀ j : Fin (peelingLevels ε),
      let l := peelingLevels ε - 1 - j.val
      ((projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk).auxQubits : ℝ) ≤
        75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε))) :
    let q : ℕ := 2 ^ k_q
    let sp := sharpFreshRunSpace n M a S k_q ε sk
    (sp.batchDataQubits : ℝ) ≤
      (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
    sp.probeQubits = M ∧
    (sp.samplerAndSimAuxQubits : ℝ) ≤ 75 * (S : ℝ) + 37014 * paperLog ((M : ℝ) / ε) ∧
    (sp.extraAuxQubits : ℝ) ≤ (M : ℝ) + 75 * (S : ℝ) + 37014 * paperLog ((M : ℝ) / ε) := by
  intro q sp
  have hq2 : 2 ≤ q := Nat.le_self_pow (by omega) 2
  have hlogq_pos : 0 < Real.logb 2 (q : ℝ) := by
    have hq_eq : (q : ℝ) = (2 : ℝ) ^ k_q := by dsimp only [q]; push_cast; rfl
    rw [hq_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    exact_mod_cast (by omega : 0 < k_q)
  obtain ⟨hf_b, _, _⟩ := peeling_fresh_resource_bounds hM hε0 hε1 hMeps2 hkq hkq_le
    freshL2EngineSpec_of_feedbackInfo.hC_fresh
  have hBf_le : (sharpFreshBatchSize M k_q ε : ℝ) ≤
      (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) := by
    refine nat_sup_cast_le _ (by have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity) fun j => hf_b j
  have hdat : (sp.batchDataQubits : ℝ) ≤
      (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) := by
    dsimp only [sp, sharpFreshRunSpace]
    rw [Nat.cast_mul]
    calc (n : ℝ) * (sharpFreshBatchSize M k_q ε : ℝ)
        ≤ (n : ℝ) * ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) :=
          mul_le_mul_of_nonneg_left hBf_le (Nat.cast_nonneg n)
      _ = _ := by ring
  have haux : (sp.samplerAndSimAuxQubits : ℝ) ≤ 75 * (S : ℝ) + 37014 * paperLog ((M : ℝ) / ε) := by
    dsimp only [sp, sharpFreshRunSpace]
    have hPL_ge1 : 1 ≤ paperLog ((M : ℝ) / ε) := paperLog_ge_one _
    refine nat_sup_cast_le _ (by positivity) fun j => ?_
    let J := peelingLevels ε
    let l := J - 1 - j.val
    let X_l := peelingX M l
    let ξ_j := stageTVBudget M k_q ε j
    have hX2 : 2 ≤ X_l := by have := (peelingX_ge_bounds M l).2.1; omega
    have hξ0 : 0 < ξ_j := stageTVBudget_pos hM hkq hkq_le j
    have hξ1 : ξ_j < 1 := by
      have hsum := sum_stageTVBudget_le hM hkq hkq_le (ε := ε)
      have hterm : (peelingStages M k_q l : ℝ) * ξ_j ≤ 1 / (20 * (M : ℝ) ^ 2) :=
        (Finset.single_le_sum (f := fun j' : Fin J =>
          (peelingStages M k_q (J - 1 - j'.val) : ℝ) * stageTVBudget M k_q ε j')
          (fun j' _ => mul_nonneg (Nat.cast_nonneg _) (stageTVBudget_pos hM hkq hkq_le j').le)
          (Finset.mem_univ j)).trans hsum
      have hst1 : (1 : ℝ) ≤ (peelingStages M k_q l : ℝ) := by
        exact_mod_cast (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le l)).1
      have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have h20 : (1 : ℝ) / (20 * (M : ℝ) ^ 2) < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith only [hM1r]
      nlinarith only [hterm, hst1, hξ0, h20]
    obtain ⟨_, _, _, hanc_le⟩ := freshStage_sim_param_bounds_h5 hM hq2 hX2 hξ0 hξ1
    have haux_j := haux_of j
    have hlogξ := stageLogArg_le_paperLog_Meps hM hε0 hε1 hMeps2 hkq hkq_le j
    dsimp only [freshStageSpaceBreakdown]
    dsimp only [J, l, X_l, ξ_j, q] at hanc_le
    dsimp only at haux_j hlogξ
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    linarith only [hanc_le, haux_j, hlogξ, hPL_ge1]
  have hextra : (sp.extraAuxQubits : ℝ) ≤ (M : ℝ) + 75 * (S : ℝ) + 37014 * paperLog ((M : ℝ) / ε) := by
    unfold FreshSpaceBreakdown.extraAuxQubits
    rw [Nat.cast_add]
    have hp : sp.probeQubits = M := rfl
    rw [hp]; linarith only [haux]
  exact ⟨hdat, rfl, haux, hextra⟩

end SingleRunSummations

/-! ## Section 3: Explicit Named Ideal Process, Single-Run Lemma H.5, & Amplified Main Theorem 2 -/

section NamedFreshProtocols

/-- Public named compiled single-stage fresh protocol on `QubitVec n` (`perCallOracles := 0`!). -/
def sharpFreshCompiledStage {n M K D B_f : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (hB : 1 * K ≤ B_f)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates auxQubits : ℕ) :
    CostedBatchProtocol (QubitVec n) (PeelingSigns M) B_f :=
  costedLiftBlock K hB
    (compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates 0 auxQubits)

/-- **Public Named Ideal Single-Stage Markov Kernel** on `QubitVec n` (exact `freshL2EngineSpec_of_feedbackInfo`
    acting on the compiled projective-phase effects `compiledEffect V hV (stageAccTable ...)`). -/
def freshIdealStageLaw {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ρ : MState (QubitVec n)) : ProbDistribution (PeelingSigns M) :=
  let E := fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
  let hE_bd := fun i => compiledEffect_bounds V hV
    (stageAccTable z p_mid Δ k σ) (stageAccTable_le_one z p_mid Δ k σ) i
  let hop := effect_half_op_bounds E (fun i => (hE_bd i).1) (fun i => (hE_bd i).2)
  let eng := freshL2EngineSpec_of_feedbackInfo.run hM (fun i => (1 / 2 : ℝ) • E i) (fun i => (1 / 4 : ℝ) • E i)
    (fun i => (hop i).2.2.1) (fun i => (hop i).2.2.2)
    (X := (X : ℝ)) (η := 1 / (64 * (q : ℝ))) (γ := 1)
    (by exact_mod_cast hXM) (by exact_mod_cast hX2)
    (by have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega); positivity)
    (by have hqR : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq2
        rw [div_le_one (by linarith)]; linarith)
    zero_lt_one le_rfl
  (protoMapOut (nextPeelingSigns σ) eng.proto).protocolLaw (ρ ⊗ᴹ^ K)

/-- Exact single-stage TV bound matching `sharpFreshCompiledStage` directly to `freshIdealStageLaw`. -/
lemma sharpFreshCompiledStage_tvLe {n M K D B_f : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (hB : 1 * K ≤ B_f)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates auxQubits : ℕ)
    (ρ : MState (QubitVec n)) :
    tvDist ((sharpFreshCompiledStage hM q X hq2 hXM hX2 hB V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates auxQubits).protocolLaw ρ)
      (freshIdealStageLaw hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ρ) ≤ ξ_stage := by
  unfold sharpFreshCompiledStage freshIdealStageLaw
  rw [costedLiftBlock_protocolLaw]
  exact compiledFreshStageCosted_tvLe hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
    perCallGates 0 auxQubits (ρ ⊗ᴹ^ K)

/-- **Public Named Ideal Multi-Level Fresh Peeling Process** (from explicit level samplers `S_of`):
    the exact multi-level Markov chain `pathLaw` of `markovChainLaw` of `freshIdealStageLaw` —
    ZERO existential `∃ idealLaw`! -/
def freshIdealProcessOf {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (sk : SolovayKitaevSpec)
    (S_of : (j : Fin (peelingLevels ε)) →
      CompiledLevelSampler (a := a) (S := S) (ε := ε) O sk k_q j.val (peelingLevels ε - 1 - j.val))
    (ρ : MState (QubitVec n)) : ProbDistribution (Fin (peelingLevels ε) → PeelingSigns M) :=
  let J := peelingLevels ε
  let q := 2 ^ k_q
  have hq2 : 2 ≤ q := Nat.le_self_pow (by omega) 2
  pathLaw J (fun j hist => markovChainLaw (fun _ => true)
    (peelingStages M k_q (J - 1 - j.val)) (fun k σ =>
      freshIdealStageLaw hM q (peelingX M (J - 1 - j.val)) hq2
        (peelingX_ge_bounds M (J - 1 - j.val)).2.2
        (by have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1; omega)
        (S_of j).V (S_of j).hV (S_of j).z
        (peelingMidAt j.val hist) (peelingDelta M k_q j.val (J - 1 - j.val)) k.val σ ρ))

/-- **Public Named Compiled Single-Run Fresh Protocol** (from explicit level samplers `S_of`),
    compiling all `J` levels and `peelingStages` stages with `perCallOracles := 0`! -/
def sharpFreshSingleRunProtoOf {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (sk : SolovayKitaevSpec)
    (S_of : (j : Fin (peelingLevels ε)) →
      CompiledLevelSampler (a := a) (S := S) (ε := ε) O sk k_q j.val (peelingLevels ε - 1 - j.val)) :
    CostedBatchProtocol (QubitVec n) (Fin (peelingLevels ε) → PeelingSigns M)
      (sharpFreshBatchSize M k_q ε) :=
  let J := peelingLevels ε
  let q := 2 ^ k_q
  have hq2 : 2 ≤ q := Nat.le_self_pow (by omega) 2
  costedIterLevels J (fun j hist =>
    costedIterStage (fun _ => true) (peelingStages M k_q (J - 1 - j.val)) (fun k σ =>
      let l := J - 1 - j.val
      let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
      sharpFreshCompiledStage hM q (peelingX M l) hq2
        (peelingX_ge_bounds M l).2.2
        (by have := (peelingX_ge_bounds M l).2.1; omega)
        (sharpFreshBatchSize_ge M k_q ε j)
        (S_of j).V (S_of j).hV (S_of j).z
        (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ
        (stageTVBudget M k_q ε j) (stageTVBudget_pos hM hkq hkq_le j)
        res.cliffordTGates res.auxQubits))

/-- Number of half-repetitions `k_med = ⌈4 log₂(1/δ) / paperLog M⌉` for median amplification. -/
def sharpFreshMedK (M : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))

/-- **Public Named Amplified Fresh Protocol**: DEFINITIONALLY runs `costedMedianAmp` on the
    **EXACT SAME** compiled single-run protocol `sharpFreshSingleRunProtoOf`! -/
def sharpFreshAmplifiedProtoOf {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (sk : SolovayKitaevSpec)
    (S_of : (j : Fin (peelingLevels ε)) →
      CompiledLevelSampler (a := a) (S := S) (ε := ε) O sk k_q j.val (peelingLevels ε - 1 - j.val))
    (δ : ℝ) :
    CostedBatchProtocol (QubitVec n) (Fin M → ℝ) (sharpFreshBatchSize M k_q ε) :=
  let k_med := sharpFreshMedK M δ
  let b_runs := 2 * k_med + 1
  costedMedianAmp k_med (sharpFreshSingleRunProtoOf hM hkq hkq_le O sk S_of)
    (medianPostBitOps M (peelingLevels ε) b_runs)

/-- Canonical state-independent level sampler family built from `compiled_peeling_level_sampler`. -/
def sharpFreshSamplers {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    (j : Fin (peelingLevels ε)) →
      CompiledLevelSampler (a := a) (S := S) (ε := ε) O sk k_q j.val (peelingLevels ε - 1 - j.val) :=
  fun j => Classical.choice (compiled_peeling_level_sampler hM haS hS hε0 hε1 hMeps2 hkq hkq_le
    O hO U_O hU_O hU_zb sk j)

/-- Canonical public named ideal fresh process (ZERO existential `∃ idealLaw`!). -/
def freshIdealProcess {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    MState (QubitVec n) → ProbDistribution (Fin (peelingLevels ε) → PeelingSigns M) :=
  freshIdealProcessOf hM hkq O sk
    (sharpFreshSamplers hM haS hS hε0 hε1 hMeps2 hkq hkq_le O hO U_O hU_O hU_zb sk)

/-- Canonical public named compiled single-run fresh protocol. -/
def sharpFreshSingleRunProto {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    CostedBatchProtocol (QubitVec n) (Fin (peelingLevels ε) → PeelingSigns M)
      (sharpFreshBatchSize M k_q ε) :=
  sharpFreshSingleRunProtoOf hM hkq hkq_le O sk
    (sharpFreshSamplers hM haS hS hε0 hε1 hMeps2 hkq hkq_le O hO U_O hU_O hU_zb sk)

/-- Canonical public named amplified fresh protocol — **definitionally** `costedMedianAmp` on
    `sharpFreshSingleRunProto`! -/
def sharpFreshAmplifiedProto {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) (δ : ℝ) :
    CostedBatchProtocol (QubitVec n) (Fin M → ℝ) (sharpFreshBatchSize M k_q ε) :=
  sharpFreshAmplifiedProtoOf hM hkq hkq_le O sk
    (sharpFreshSamplers hM haS hS hε0 hε1 hMeps2 hkq hkq_le O hO U_O hU_O hU_zb sk) δ

lemma sharpFreshAmplifiedProto_eq_costedMedianAmp {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) (δ : ℝ) :
    sharpFreshAmplifiedProto hM haS hS hε0 hε1 hMeps2 hkq hkq_le O hO U_O hU_O hU_zb sk δ =
      costedMedianAmp (sharpFreshMedK M δ)
        (sharpFreshSingleRunProto hM haS hS hε0 hε1 hMeps2 hkq hkq_le O hO U_O hU_O hU_zb sk)
        (medianPostBitOps M (peelingLevels ε) (2 * sharpFreshMedK M δ + 1)) := rfl

private lemma freshIdealStageLaw_contract {n M L K D : ℕ} {w : ℝ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (hw0 : 0 < w) (hw2 : w ≤ 2) (q X : ℕ) (hq2 : 2 ≤ q) (hX256 : 256 ≤ X) (hXM : M ≤ X)
    (hK_bd : 256 * Real.logb 2 (q : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
    (ρ : MState (QubitVec n)) (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ)
    (hcp : ∀ i : Fin M, ∃ π : ProbDistribution (Fin D × (Fin K → QubitVec n)),
      probMap Prod.fst π = (samplerPOVM (V i) (hV i)).measure (ρ ⊗ᴹ^ K) ∧
      probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
      probEvent π (fun p => 1 / (2 * Real.sqrt (K : ℝ)) < |z p.1 - copyAvgEig K (O i) p.2|) ≤ 1 / (X : ℝ))
    (p_mid : Fin M → ℝ) (Δ : ℝ) (hΔ : Δ = w / (4 * ((L : ℝ) + 1))) (k : ℕ) (σ : PeelingSigns M) :
    let p_read : Fin M → ProbDistribution (Fin D) := fun i => (samplerPOVM (V i) (hV i)).measure (ρ ⊗ᴹ^ K)
    probExpect (freshIdealStageLaw hM q X hq2 hXM (by omega) V hV z p_mid Δ k σ ρ)
      (fun σ' => stagePotential p_read z p_mid Δ (k + 1) (signsToReal σ')) ≤
      stagePotential p_read z p_mid Δ k (signsToReal σ) / (q : ℝ) + 66 * (M : ℝ) / (X : ℝ) := by
  subst hΔ
  intro p_read
  unfold freshIdealStageLaw AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw
  dsimp only
  rw [probExpect_map, probExpect_transcriptLaw_protoMapOut
    (h := fun s => stagePotential p_read z p_mid (w / (4 * ((L : ℝ) + 1))) (k + 1) (signsToReal s))]
  exact (mistake_contraction_step_fresh hM hw0 hw2 hq2 hX256 hXM hK_bd
    ρ O hO p_read z hcp p_mid k σ _
    (fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one _ _ _ _ _) i).1)
    (fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one _ _ _ _ _) i).2)
    (fun i => compiledEffect_exp_val_eq_stageAlarmProb V hV _ _ _ _ _ _ i) _).2

/-- Exact ideal failure bound `≤ 1 / (10 M²)` for the public named `freshIdealProcessOf`. -/
theorem thm_freshIdealProcessOf_fail_le {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (sk : SolovayKitaevSpec)
    (S_of : (j : Fin (peelingLevels ε)) →
      CompiledLevelSampler (a := a) (S := S) (ε := ε) O sk k_q j.val (peelingLevels ε - 1 - j.val))
    (ρ : MState (QubitVec n)) :
    probEvent (freshIdealProcessOf hM hkq O sk S_of ρ)
      (fun traj => ∃ i : Fin M, ε < |peelingMidAt (peelingLevels ε) traj i - ρ.exp_val (O i)|) ≤
      1 / (10 * (M : ℝ) ^ 2) := by
  unfold freshIdealProcessOf
  have hq2 : 2 ≤ 2 ^ k_q := Nat.le_self_pow (by omega) 2
  let p_read : (j : Fin (peelingLevels ε)) → Fin M → ProbDistribution (Fin (S_of j).D_out) := fun j i =>
    (samplerPOVM ((S_of j).V i) ((S_of j).hV i)).measure (ρ ⊗ᴹ^ peelingK M k_q j.val (peelingLevels ε - 1 - j.val))
  refine peeling_multi_level_fail_le hM hε0 hkq (fun j => kq_le_peelingAExp hkq_le _)
    ρ O hO (fun j => Fin (S_of j).D_out) p_read (fun j => (S_of j).z)
    (fun j => (S_of j).hcouple ρ)
    (fun j hist k σ => freshIdealStageLaw hM (2 ^ k_q) (peelingX M (peelingLevels ε - 1 - j.val)) hq2
      (peelingX_ge_bounds M (peelingLevels ε - 1 - j.val)).2.2
      (by have := (peelingX_ge_bounds M (peelingLevels ε - 1 - j.val)).2.1; omega)
      (S_of j).V (S_of j).hV (S_of j).z
      (peelingMidAt j.val hist) (peelingDelta M k_q j.val (peelingLevels ε - 1 - j.val)) k.val σ ρ) ?_
  intro j hist k σ
  let l := peelingLevels ε - 1 - j.val
  have hw := peelingLevels_width_bounds hε0 j.isLt
  have hX_bd := peelingX_ge_bounds M l
  have hK_bd := peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)
  have hK_bd' : 256 * Real.logb 2 ((2 ^ k_q : ℕ) : ℝ) ≤
      (peelingK M k_q j.val l : ℝ) * (peelingWidth j.val / (4 * ((peelingStages M k_q l : ℝ) + 1))) ^ 2 := by
    simpa only [peelingDelta] using hK_bd.2.1
  exact freshIdealStageLaw_contract (L := peelingStages M k_q l) hM hw.2.1 hw.2.2
    (2 ^ k_q) (peelingX M l) hq2 hX_bd.2.1 hX_bd.2.2 hK_bd' ρ O hO (S_of j).V (S_of j).hV (S_of j).z
    ((S_of j).hcouple ρ) (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) rfl k.val σ

private lemma sharpFreshSingleRunOf_tvLe {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (sk : SolovayKitaevSpec)
    (S_of : (j : Fin (peelingLevels ε)) →
      CompiledLevelSampler (a := a) (S := S) (ε := ε) O sk k_q j.val (peelingLevels ε - 1 - j.val))
    (ρ : MState (QubitVec n)) :
    tvDist ((sharpFreshSingleRunProtoOf hM hkq hkq_le O sk S_of).protocolLaw ρ)
      (freshIdealProcessOf hM hkq O sk S_of ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) := by
  let J := peelingLevels ε
  let q := 2 ^ k_q
  have hq2 : 2 ≤ q := Nat.le_self_pow (by omega) 2
  let stageProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M k_q (J - 1 - j.val)) → PeelingSigns M →
      CostedBatchProtocol (QubitVec n) (PeelingSigns M) (sharpFreshBatchSize M k_q ε) := fun j hist k σ =>
    let l := J - 1 - j.val
    let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
    sharpFreshCompiledStage hM q (peelingX M l) hq2
      (peelingX_ge_bounds M l).2.2
      (by have := (peelingX_ge_bounds M l).2.1; omega)
      (sharpFreshBatchSize_ge M k_q ε j)
      (S_of j).V (S_of j).hV (S_of j).z
      (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ
      (stageTVBudget M k_q ε j) (stageTVBudget_pos hM hkq hkq_le j)
      res.cliffordTGates res.auxQubits
  let lvlProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      CostedBatchProtocol (QubitVec n) (PeelingSigns M) (sharpFreshBatchSize M k_q ε) := fun j hist =>
    costedIterStage (fun _ => true) (peelingStages M k_q (J - 1 - j.val)) (stageProto j hist)
  let idealStage : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M k_q (J - 1 - j.val)) → PeelingSigns M →
      MState (QubitVec n) → ProbDistribution (PeelingSigns M) := fun j hist k σ ρ' =>
    freshIdealStageLaw hM q (peelingX M (J - 1 - j.val)) hq2
      (peelingX_ge_bounds M (J - 1 - j.val)).2.2
      (by have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1; omega)
      (S_of j).V (S_of j).hV (S_of j).z
      (peelingMidAt j.val hist) (peelingDelta M k_q j.val (J - 1 - j.val)) k.val σ ρ'
  have htv := costedIterLevels_tvLe J lvlProto
    (fun j hist ρ' => markovChainLaw (fun _ => true)
      (peelingStages M k_q (J - 1 - j.val)) (fun k σ => idealStage j hist k σ ρ'))
    (fun j => (peelingStages M k_q (J - 1 - j.val) : ℝ) * stageTVBudget M k_q ε j)
    (fun j hist ρ' => by
      have hlvl := costedIterStage_tvLe (fun _ => true) (peelingStages M k_q (J - 1 - j.val))
        (stageProto j hist) (fun k σ ρ'' => idealStage j hist k σ ρ'')
        (fun _ => stageTVBudget M k_q ε j)
        (fun k σ ρ'' =>
          let l := J - 1 - j.val
          let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
          sharpFreshCompiledStage_tvLe hM q (peelingX M l) hq2
            (peelingX_ge_bounds M l).2.2
            (by have := (peelingX_ge_bounds M l).2.1; omega)
            (sharpFreshBatchSize_ge M k_q ε j)
            (S_of j).V (S_of j).hV (S_of j).z (peelingMidAt j.val hist)
            (peelingDelta M k_q j.val l) k.val σ (stageTVBudget M k_q ε j)
            (stageTVBudget_pos hM hkq hkq_le j) res.cliffordTGates res.auxQubits ρ'') ρ'
      exact hlvl.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])) ρ
  exact htv.trans (sum_stageTVBudget_le hM hkq hkq_le)

/-- **Core Named Single-Run Lemma H.5 (`lem:shared-qsvt-compile`) for any level sampler family `S_of`:**
    Proves on the **EXACT** named `P_one := sharpFreshSingleRunProtoOf ...` and named
    `freshIdealProcessOf ...`:
    1. Batch size `B_f ≤ O((paperLog M)² / (ε² log₂ q))`,
    2. Executed copies `≤ O(C_fresh · q² (paperLog M)⁶ / (ε² (log₂ q)²))`,
    3. **Separated pure Clifford+T gates `Õ(q² · (M² S / ε + M n / ε²))`** (fixing `q³` → `q²`!),
    4. **Zero oracle calls (`transcriptOracleCalls τ = 0`)**,
    5. **Separated polynomial classical `transcriptBitOps τ ≤ 2^74 * C_fresh * q³ * M * L_gate⁸`**,
    6. **Exact `M + O(S + log(M / ε))` auxiliary wire separation** (`transcriptPeakQubits τ ≤ sp.totalPeakQubits`,
       `sp.probeQubits = M`, `sp.extraAuxQubits ≤ M + 75 S + 37014 paperLog (M / ε)`),
    7. **Named ideal-process TV `≤ 1 / (20 M²)`** & ideal failure `≤ 1 / (10 M²)` for EVERY `ρ`! -/
theorem thm_sharpFreshSingleRunOf_H5 {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (sk : SolovayKitaevSpec)
    (S_of : (j : Fin (peelingLevels ε)) →
      CompiledLevelSampler (a := a) (S := S) (ε := ε) O sk k_q j.val (peelingLevels ε - 1 - j.val)) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    let B_f := sharpFreshBatchSize M k_q ε
    let sp := sharpFreshRunSpace n M a S k_q ε sk
    let P_one := sharpFreshSingleRunProtoOf hM hkq hkq_le O sk S_of
    let idealLaw := freshIdealProcessOf hM hkq O sk S_of
    -- (1) Batch size
    (B_f : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
    -- (2) Copies
    (∀ τ : P_one.Transcript,
      (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (q : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
    -- (3) Pure Clifford+T gates: EXACT `q²` scaling!
    (∀ τ : P_one.Transcript,
      (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
        freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
          max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 11)) ∧
    -- (4) Zero oracle calls
    (∀ τ : P_one.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
    -- (5) Separate polynomial classical Word-RAM bit operations
    (∀ τ : P_one.Transcript,
      (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤
        (2 : ℝ) ^ (74 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (q : ℝ) ^ 3 * (M : ℝ) * L_gate ^ 8) ∧
    -- (6) Strict data + `M + O(S + log(M / ε))` auxiliary wire separation
    (∀ τ : P_one.Transcript, CostedBatchProtocol.transcriptPeakQubits τ ≤ sp.totalPeakQubits) ∧
    (sp.batchDataQubits : ℝ) ≤
      (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
    sp.probeQubits = M ∧
    (sp.extraAuxQubits : ℝ) ≤ (M : ℝ) + 75 * (S : ℝ) + 37014 * paperLog ((M : ℝ) / ε) ∧
    -- (7) Named ideal-process TV `≤ 1 / (20 M²)` & ideal failure `≤ 1 / (10 M²)` for EVERY `ρ`
    (∀ ρ : MState (QubitVec n),
      tvDist (P_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) ∧
      probEvent (idealLaw ρ)
        (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
        1 / (10 * (M : ℝ) ^ 2)) := by
  intro J q L_gate B_f sp P_one idealLaw
  have hq2 : 2 ≤ q := Nat.le_self_pow (by omega) 2
  have hlogq_pos : 0 < Real.logb 2 (q : ℝ) := by
    have hq_eq : (q : ℝ) = (2 : ℝ) ^ k_q := by dsimp only [q]; push_cast; rfl
    rw [hq_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    exact_mod_cast (by omega : 0 < k_q)
  obtain ⟨hf_b, hf_c, _⟩ := peeling_fresh_resource_bounds hM hε0 hε1 hMeps2 hkq hkq_le
    freshL2EngineSpec_of_feedbackInfo.hC_fresh
  obtain ⟨hdat, hprobe, _, hextra⟩ := sharpFreshRunSpace_bounds hM hε0 hε1 hMeps2 hkq hkq_le sk
    (fun j => (S_of j).haux)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hdat, hprobe, hextra, ?_⟩
  · -- (1) Batch size
    refine nat_sup_cast_le _ (by have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity) fun j => hf_b j
  · -- (2) Executed copies
    intro τ
    have hsum : (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        ∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          (freshL2EngineSpec_of_feedbackInfo.C_fresh * ((64 * (q : ℝ)) ^ 2) *
            (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) *
          (peelingK M k_q j.val (J - 1 - j.val) : ℝ) := by
      refine costedIterLevels_copies_real_le J _ _ (fun j hist τ_lvl => ?_) τ
      set l := J - 1 - j.val
      have hst := costedIterStage_copies_real_le (fun _ => true) (peelingStages M k_q l) _
        (fun _ => freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ)) ^ 2 *
          (paperLog (peelingX M l : ℝ)) ^ 3 * (peelingK M k_q j.val l : ℝ))
        (fun k σ τ_st => costedLiftBlock_copies_real_le (peelingK M k_q j.val l)
          (sharpFreshBatchSize_ge M k_q ε j) _
          (compiledFreshStageCosted_copies_real_le hM q (peelingX M l) hq2
            (peelingX_ge_bounds M l).2.2 (by have := (peelingX_ge_bounds M l).2.1; omega)
            (S_of j).V (S_of j).hV (S_of j).z (peelingMidAt j.val hist)
            (peelingDelta M k_q j.val l) k.val σ (stageTVBudget M k_q ε j)
            (stageTVBudget_pos hM hkq hkq_le j) _ 0 _) τ_st) τ_lvl
      exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    exact hsum.trans hf_c
  · -- (3) Pure Clifford+T gates: EXACT `q²` scaling!
    intro τ
    let levelGates : Fin J → ℝ := fun j =>
      let l := J - 1 - j.val
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M k_q ε j
      let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
      (peelingStages M k_q l : ℝ) *
        (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 * (M : ℝ) *
          (paperLog (X_l : ℝ)) ^ 3 * (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ 2 *
          ((res.cliffordTGates : ℝ) + (M : ℝ) + 1))
    have hlevel_nn : ∀ j : Fin J, 0 ≤ levelGates j := fun j => by
      dsimp only [levelGates]
      have h1 := freshStageWorkConst_ge_one
      have h2 := freshL2EngineSpec_of_feedbackInfo.hC_fresh
      have h3 := (paperLog_ge_one (peelingX M (J - 1 - j.val) : ℝ)).trans' zero_le_one
      have h4 := (paperLog_ge_one (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j))).trans' zero_le_one
      positivity
    have hsum : (CostedBatchProtocol.transcriptGates τ : ℝ) ≤ ∑ j : Fin J, levelGates j := by
      refine costedIterLevels_gates_real_le J _ levelGates hlevel_nn (fun j hist τ_lvl => ?_) τ
      set l := J - 1 - j.val
      let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
      have hst := costedIterStage_gates_real_le (fun _ => true) (peelingStages M k_q l) _
        (fun _ => freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 * (M : ℝ) *
          (paperLog (peelingX M l : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (peelingX M l : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j))) ^ 2 *
          ((res.cliffordTGates : ℝ) + (M : ℝ) + 1))
        (fun k σ τ_st => costedLiftBlock_gates_real_le (peelingK M k_q j.val l)
          (sharpFreshBatchSize_ge M k_q ε j) _
          (compiledFreshStageCosted_gates_sharp_le hM q (peelingX M l) hq2
            (peelingX_ge_bounds M l).2.2 (by have := (peelingX_ge_bounds M l).2.1; omega)
            (S_of j).V (S_of j).hV (S_of j).z (peelingMidAt j.val hist)
            (peelingDelta M k_q j.val l) k.val σ (stageTVBudget M k_q ε j)
            (stageTVBudget_pos hM hkq hkq_le j) res.cliffordTGates 0 res.auxQubits) τ_st) τ_lvl
      exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    exact hsum.trans (fresh_single_run_gates_q2_sum_le hM hS hε0 hε1 hMeps2 hkq hkq_le sk
      freshStageWorkConst freshL2EngineSpec_of_feedbackInfo.C_fresh
      freshStageWorkConst_ge_one freshL2EngineSpec_of_feedbackInfo.hC_fresh (fun j => (S_of j).hgate))
  · -- (4) Zero oracle calls
    intro τ
    refine costedIterLevels_oracles_zero J _ (fun j hist τ_lvl => ?_) τ
    refine costedIterStage_oracles_zero (fun _ => true) _ _ (fun k σ τ_st => ?_) τ_lvl
    exact costedLiftBlock_oracles_zero (peelingK M k_q j.val (J - 1 - j.val))
      (sharpFreshBatchSize_ge M k_q ε j) _
      (compiledFreshStageCosted_oracles_zero hM q (peelingX M (J - 1 - j.val)) hq2
        (peelingX_ge_bounds M (J - 1 - j.val)).2.2
        (by have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1; omega)
        (S_of j).V (S_of j).hV (S_of j).z (peelingMidAt j.val hist)
        (peelingDelta M k_q j.val (J - 1 - j.val)) k.val σ (stageTVBudget M k_q ε j)
        (stageTVBudget_pos hM hkq hkq_le j) _ _) τ_st
  · -- (5) Separate polynomial classical bit operations
    intro τ
    let levelBits : Fin J → ℝ := fun j =>
      let l := J - 1 - j.val
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M k_q ε j
      (peelingStages M k_q l : ℝ) *
        ((2 : ℝ) ^ (40 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
          (paperLog (X_l : ℝ)) ^ 5 * paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j)))
    have hlevel_nn : ∀ j : Fin J, 0 ≤ levelBits j := fun j => by
      dsimp only [levelBits]
      have h2 := freshL2EngineSpec_of_feedbackInfo.hC_fresh
      have h3 := (paperLog_ge_one (peelingX M (J - 1 - j.val) : ℝ)).trans' zero_le_one
      have h4 := (paperLog_ge_one (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j))).trans' zero_le_one
      positivity
    have hsum : (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤ ∑ j : Fin J, levelBits j := by
      refine costedIterLevels_bitOps_real_le J _ levelBits hlevel_nn (fun j hist τ_lvl => ?_) τ
      set l := J - 1 - j.val
      have hst := costedIterStage_bitOps_real_le (fun _ => true) (peelingStages M k_q l) _
        (fun _ => (2 : ℝ) ^ (40 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
          (paperLog (peelingX M l : ℝ)) ^ 5 *
          paperLog (max 2 ((M : ℝ) * (peelingX M l : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j)))
        (fun k σ τ_st => costedLiftBlock_bitOps_real_le (peelingK M k_q j.val l)
          (sharpFreshBatchSize_ge M k_q ε j) _
          (compiledFreshStageCosted_bitOps_le hM q (peelingX M l) hq2
            (peelingX_ge_bounds M l).2.2 (by have := (peelingX_ge_bounds M l).2.1; omega)
            (S_of j).V (S_of j).hV (S_of j).z (peelingMidAt j.val hist)
            (peelingDelta M k_q j.val l) k.val σ (stageTVBudget M k_q ε j)
            (stageTVBudget_pos hM hkq hkq_le j) _ 0 _) τ_st) τ_lvl
      exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    exact hsum.trans (fresh_single_run_bitOps_poly_sum_le hM hS hε0 hε1 hMeps2 hkq hkq_le)
  · -- (6) Exact `transcriptPeakQubits τ ≤ sp.totalPeakQubits`
    intro τ
    refine costedIterLevels_peakQubits_le J _ sp.totalPeakQubits (fun j hist τ_lvl => ?_) τ
    refine costedIterStage_peakQubits_le (fun _ => true) _ _ sp.totalPeakQubits (fun k σ τ_st => ?_) τ_lvl
    refine costedLiftBlock_peakQubits_le (peelingK M k_q j.val (J - 1 - j.val))
      (sharpFreshBatchSize_ge M k_q ε j) _ (fun τ_in => ?_) τ_st
    have hst := (compiledFreshStageCosted_space_le hM q (peelingX M (J - 1 - j.val)) hq2
      (peelingX_ge_bounds M (J - 1 - j.val)).2.2
      (by have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1; omega)
      (S_of j).V (S_of j).hV (S_of j).z (peelingMidAt j.val hist)
      (peelingDelta M k_q j.val (J - 1 - j.val)) k.val σ (stageTVBudget M k_q ε j)
      (stageTVBudget_pos hM hkq hkq_le j) _ 0 _ τ_in).1
    exact hst.trans (sharpFreshRunSpace_stage_le sk j)
  · -- (7) Named ideal-process TV `≤ 1 / (20 M²)` & ideal failure `≤ 1 / (10 M²)` for EVERY `ρ`
    intro ρ
    exact ⟨sharpFreshSingleRunOf_tvLe hM hkq hkq_le O sk S_of ρ,
      thm_freshIdealProcessOf_fail_le hM hε0 hkq hkq_le O hO sk S_of ρ⟩

/-- **Item 07 Headline Single-Run Theorem (Lemma H.5 / `lem:shared-qsvt-compile`):**
    Instantiates `thm_sharpFreshSingleRunOf_H5` directly on the canonical public named
    `sharpFreshSingleRunProto` and `freshIdealProcess` (ZERO existential `∃ idealLaw`!),
    parametric in `k_q ≥ 1` (`q = 2^k_q ≤ max 2 M`). -/
theorem thm_sharpFreshSingleRun_H5 {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    let B_f := sharpFreshBatchSize M k_q ε
    let sp := sharpFreshRunSpace n M a S k_q ε sk
    let P_one := sharpFreshSingleRunProto hM haS hS hε0 hε1 hMeps2 hkq hkq_le O hO U_O hU_O hU_zb sk
    let idealLaw := freshIdealProcess hM haS hS hε0 hε1 hMeps2 hkq hkq_le O hO U_O hU_O hU_zb sk
    (B_f : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
    (∀ τ : P_one.Transcript,
      (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (q : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
    (∀ τ : P_one.Transcript,
      (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
        freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
          max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 11)) ∧
    (∀ τ : P_one.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
    (∀ τ : P_one.Transcript,
      (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤
        (2 : ℝ) ^ (74 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (q : ℝ) ^ 3 * (M : ℝ) * L_gate ^ 8) ∧
    (∀ τ : P_one.Transcript, CostedBatchProtocol.transcriptPeakQubits τ ≤ sp.totalPeakQubits) ∧
    (sp.batchDataQubits : ℝ) ≤
      (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
    sp.probeQubits = M ∧
    (sp.extraAuxQubits : ℝ) ≤ (M : ℝ) + 75 * (S : ℝ) + 37014 * paperLog ((M : ℝ) / ε) ∧
    (∀ ρ : MState (QubitVec n),
      tvDist (P_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) ∧
      probEvent (idealLaw ρ)
        (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
        1 / (10 * (M : ℝ) ^ 2)) :=
  thm_sharpFreshSingleRunOf_H5 hM hS hε0 hε1 hMeps2 hkq hkq_le O hO sk
    (sharpFreshSamplers hM haS hS hε0 hε1 hMeps2 hkq hkq_le O hO U_O hU_O hU_zb sk)

private lemma h5_eps_half_bounds {M : ℕ} {ε : ℝ} (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let ε' : ℝ := min ε (1 / 2)
    0 < ε' ∧ ε' ≤ 1 ∧ ε' ≤ ε ∧ ε / 2 ≤ ε' ∧
    2 ≤ (M : ℝ) / ε' ∧
    1 / ε' ≤ 2 / ε ∧
    1 / ε' ^ 2 ≤ 4 / ε ^ 2 ∧
    paperLog ((M : ℝ) / ε') ≤ 2 * paperLog ((M : ℝ) / ε) := by
  intro ε'
  have h0 : 0 < ε' := lt_min hε0 (by norm_num)
  have h1 : ε' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hle : ε' ≤ ε := min_le_left _ _
  have hhalf : ε / 2 ≤ ε' := le_min (by linarith) (by linarith)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h2 : 2 ≤ (M : ℝ) / ε' := by rw [le_div_iff₀ h0]; linarith [min_le_right ε (1 / 2)]
  have hinv1 : 1 / ε' ≤ 2 / ε := by rw [div_le_div_iff₀ h0 hε0]; linarith
  have hinv2 : 1 / ε' ^ 2 ≤ 4 / ε ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / ε') hinv1 2
    have hL : (1 / ε') ^ 2 = 1 / ε' ^ 2 := by ring
    have hR : (2 / ε) ^ 2 = 4 / ε ^ 2 := by ring
    linarith
  have hPL : paperLog ((M : ℝ) / ε') ≤ 2 * paperLog ((M : ℝ) / ε) := by
    have hPL1 : 1 ≤ paperLog ((M : ℝ) / ε) := paperLog_ge_one _
    have hMeps : (M : ℝ) / ε' ≤ 2 * ((M : ℝ) / ε) := by
      rw [show 2 * ((M : ℝ) / ε) = (M : ℝ) * (2 / ε) by ring, div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left hinv1 (by positivity)
    have hlog : Real.logb 2 ((M : ℝ) / ε') ≤ Real.logb 2 ((M : ℝ) / ε) + 1 := by
      calc Real.logb 2 ((M : ℝ) / ε')
          ≤ Real.logb 2 (2 * ((M : ℝ) / ε)) := Real.logb_le_logb_of_le one_lt_two (by positivity) hMeps
        _ = Real.logb 2 2 + Real.logb 2 ((M : ℝ) / ε) := Real.logb_mul (by norm_num) (by positivity)
        _ = Real.logb 2 ((M : ℝ) / ε) + 1 := by rw [Real.logb_self_eq_one one_lt_two]; ring
    unfold paperLog at hPL1 ⊢
    exact max_le (by linarith) (by linarith [le_max_right (1 : ℝ) (Real.logb 2 ((M : ℝ) / ε))])
  exact ⟨h0, h1, hle, hhalf, h2, hinv1, hinv2, hPL⟩

private lemma h5_b_runs_le {M : ℕ} {δ : ℝ} (hM : 1 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ((2 * sharpFreshMedK M δ + 1 : ℕ) : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ) := by
  have hdummy : probEvent (ProbDistribution.constant (0 : Fin 1))
      (fun _ => ∃ i : Fin M, (1 : ℝ) < |(0 : ℝ) - 0|) ≤ 1 / (5 * (M : ℝ) ^ 2) := by
    have h0 : probEvent (ProbDistribution.constant (0 : Fin 1))
        (fun _ => ∃ i : Fin M, (1 : ℝ) < |(0 : ℝ) - 0|) = 0 := by
      unfold probEvent; refine Finset.sum_eq_zero fun x hx => ?_
      rcases (Finset.mem_filter.mp hx).2 with ⟨_, hi⟩; norm_num at hi
    rw [h0]; positivity
  exact (median_amp_runs_of_inv_sq (ε := 1) hM hδ0 hδ1 (ProbDistribution.constant (0 : Fin 1))
    (fun _ _ => 0) (fun _ => 0) hdummy).2

/-- **Item 07 Headline Amplified Theorem (Main Theorem 2 Fresh Branch, Parametric in `q = 2^k_q`):**
    On the **EXACT SAME** compiled single-run protocol `P_one := sharpFreshSingleRunProto ...` (at `ε' = min ε (1/2)`)
    and its **definitional** median amplification `P_amp := sharpFreshAmplifiedProto ... = costedMedianAmp k_med P_one ...`:
    - Single-run named TV `tvDist (P_one.protocolLaw ρ) (freshIdealProcess ... ρ) ≤ 1 / (20 M²)` (ZERO `∃ idealLaw`!),
    - Separate pure Clifford+T gates with exact **`q²`** scaling on BOTH `P_one` and `P_amp`,
    - Zero oracle calls (`transcriptOracleCalls τ = 0`) on BOTH `P_one` and `P_amp`,
    - Separate polynomial classical Word-RAM `transcriptBitOps` on BOTH `P_one` and `P_amp`,
    - Strict data + literal **`1 * M + O(S + log(M / ε))`** auxiliary wire separation on BOTH `P_one` and `P_amp`,
    - Amplified copies `O(C_fresh · q² (paperLog M)⁵ paperLog (M / δ) / (ε² (log₂ q)²))`,
    - Unconditional accuracy `∀ ρ, fail ≤ δ`! -/
theorem thm_sharpFreshMain2_amplified {n M a S k_q : ℕ} {ε δ : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let ε' : ℝ := min ε (1 / 2)
    let hε' := h5_eps_half_bounds hM hε0 hε1
    let J := peelingLevels ε'
    let q : ℕ := 2 ^ k_q
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    let B_f := sharpFreshBatchSize M k_q ε'
    let sp := sharpFreshRunSpace n M a S k_q ε' sk
    let P_one := sharpFreshSingleRunProto hM haS hS hε'.1 hε'.2.1 hε'.2.2.2.2.1 hkq hkq_le O hO U_O hU_O hU_zb sk
    let idealLaw := freshIdealProcess hM haS hS hε'.1 hε'.2.1 hε'.2.2.2.2.1 hkq hkq_le O hO U_O hU_O hU_zb sk
    let P_amp := sharpFreshAmplifiedProto hM haS hS hε'.1 hε'.2.1 hε'.2.2.2.2.1 hkq hkq_le O hO U_O hU_O hU_zb sk δ
    -- (0) Amplified protocol is LITERALLY `costedMedianAmp` on `P_one`
    P_amp = costedMedianAmp (sharpFreshMedK M δ) P_one (medianPostBitOps M J (2 * sharpFreshMedK M δ + 1)) ∧
    -- (1) Batch size at `ε`
    (B_f : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
    -- (2) Single-run named TV `≤ 1 / (20 M²)` & ideal failure `≤ 1 / (10 M²)`
    (∀ ρ : MState (QubitVec n),
      tvDist (P_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) ∧
      probEvent (idealLaw ρ)
        (fun traj => ∃ i : Fin M, ε' < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
        1 / (10 * (M : ℝ) ^ 2)) ∧
    -- (3) Single-run pure Clifford+T gates (`q²`!)
    (∀ τ : P_one.Transcript,
      (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
        freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
          max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (173 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 11)) ∧
    -- (4) Amplified pure Clifford+T gates (`q² * (log(M/δ)/log M)`!)
    (∀ τ : P_amp.Transcript,
      (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
        freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
          max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (177 : ℕ) *
          (paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 11)) ∧
    -- (5) Zero oracle calls on BOTH `P_one` and `P_amp`
    (∀ τ : P_one.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
    (∀ τ : P_amp.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
    -- (6) Separate polynomial classical Word-RAM bit operations on BOTH `P_one` and `P_amp`
    (∀ τ : P_one.Transcript,
      (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤
        (2 : ℝ) ^ (82 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (q : ℝ) ^ 3 * (M : ℝ) * L_gate ^ 8) ∧
    (∀ τ : P_amp.Transcript,
      (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤
        (2 : ℝ) ^ (87 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (q : ℝ) ^ 3 * (M : ℝ) * (paperLog ((M : ℝ) / δ)) ^ 2 * L_gate ^ 8) ∧
    -- (7) Amplified copies
    (∀ τ : P_amp.Transcript,
      (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        (44 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) *
          freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
    -- (8) Strict data + literal `1 * M + O(S + log(M / ε))` aux wire separation on BOTH `P_one` and `P_amp`
    (∀ τ : P_one.Transcript, CostedBatchProtocol.transcriptPeakQubits τ ≤ sp.totalPeakQubits) ∧
    (∀ τ : P_amp.Transcript, CostedBatchProtocol.transcriptPeakQubits τ ≤ sp.totalPeakQubits) ∧
    (sp.batchDataQubits : ℝ) ≤
      (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
    sp.probeQubits = M ∧
    (sp.extraAuxQubits : ℝ) ≤ (M : ℝ) + 75 * (S : ℝ) + 74028 * paperLog ((M : ℝ) / ε) ∧
    -- (9) Unconditional accuracy `≤ δ` for EVERY `ρ`
    (∀ ρ : MState (QubitVec n),
      probEvent (P_amp.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ) := by
  intro ε' hε' J q L_gate B_f sp P_one idealLaw P_amp
  obtain ⟨hε'0, hε'1, hε'le, _, hMeps'2, _, hinv2, hPL'⟩ := hε'
  obtain ⟨hB_one, hC_one, hG_one, hO_one, hBit_one, hQ_one, hdat_one, hprobe_one, hextra_one, htv_fail⟩ :=
    thm_sharpFreshSingleRun_H5 hM haS hS hε'0 hε'1 hMeps'2 hkq hkq_le O hO U_O hU_O hU_zb sk
  obtain ⟨hLg_le, hwork_le⟩ := cm_eps_half_L_gate_and_work (n := n) hM hS hε0 hε1
  have hlogq_pos : 0 < Real.logb 2 (q : ℝ) := by
    have hq_eq : (q : ℝ) = (2 : ℝ) ^ k_q := by dsimp only [q]; push_cast; rfl
    rw [hq_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    exact_mod_cast (by omega : 0 < k_q)
  have hL1 : 1 ≤ L_gate := paperLog_ge_one _
  have hPLM1 : 1 ≤ paperLog (M : ℝ) := paperLog_ge_one _
  have hPLMd1 : 1 ≤ paperLog ((M : ℝ) / δ) := paperLog_ge_one _
  have hW1 := freshStageWorkConst_ge_one
  have hC1 := freshL2EngineSpec_of_feedbackInfo.hC_fresh
  have hsk1 : (1 : ℝ) ≤ max 1 sk.constC := le_max_left _ _
  have hbr := h5_b_runs_le hM hδ0 hδ1
  let k_med := sharpFreshMedK M δ
  let b_runs := 2 * k_med + 1
  -- Scale single-run gates bound from `ε'` to `ε`
  have hG_one_eps : ∀ τ : P_one.Transcript,
      (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
        freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
          max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (173 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 11) := by
    intro τ
    refine (hG_one τ).trans ?_
    set L_gate' := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε'))
    have hLpow : L_gate' ^ (sk.polyDeg + 11) ≤
        (2 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (11 : ℕ) * L_gate ^ (sk.polyDeg + 11) := by
      calc L_gate' ^ (sk.polyDeg + 11)
          ≤ (2 * L_gate) ^ (sk.polyDeg + 11) := pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hLg_le _
        _ = (2 : ℝ) ^ (sk.polyDeg + 11) * L_gate ^ (sk.polyDeg + 11) := mul_pow _ _ _
        _ = (2 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (11 : ℕ) * L_gate ^ (sk.polyDeg + 11) := by rw [pow_add]
    have h16800 : (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ sk.polyDeg = (16800 : ℝ) ^ sk.polyDeg := by
      rw [← mul_pow]; norm_num
    have h2pow : (2 : ℝ) ^ (160 : ℕ) * 4 * (2 : ℝ) ^ (11 : ℕ) = (2 : ℝ) ^ (173 : ℕ) := by norm_num
    have hLg0 : 0 ≤ L_gate' := (paperLog_ge_one _).trans' zero_le_one
    calc freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
            max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε' + (M : ℝ) * (n : ℝ) / ε' ^ 2) * L_gate' ^ (sk.polyDeg + 11)
        ≤ freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
            max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            (4 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2)) *
            ((2 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (11 : ℕ) * L_gate ^ (sk.polyDeg + 11)) := by gcongr
      _ = freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
            max 1 sk.constC * ((8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ sk.polyDeg) *
            ((2 : ℝ) ^ (160 : ℕ) * 4 * (2 : ℝ) ^ (11 : ℕ)) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 11) := by ring
      _ = _ := by rw [h16800, h2pow]
  -- Scale single-run `bitOps` bound from `ε'` to `ε`
  have hBit_one_eps : ∀ τ : P_one.Transcript,
      (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤
        (2 : ℝ) ^ (82 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (q : ℝ) ^ 3 * (M : ℝ) * L_gate ^ 8 := by
    intro τ
    refine (hBit_one τ).trans ?_
    set L_gate' := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε'))
    have hL8 : L_gate' ^ 8 ≤ (2 : ℝ) ^ (8 : ℕ) * L_gate ^ 8 := by
      calc L_gate' ^ 8 ≤ (2 * L_gate) ^ 8 := pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hLg_le 8
        _ = (2 : ℝ) ^ (8 : ℕ) * L_gate ^ 8 := mul_pow _ _ _
    have h82 : (2 : ℝ) ^ (74 : ℕ) * (2 : ℝ) ^ (8 : ℕ) = (2 : ℝ) ^ (82 : ℕ) := by norm_num
    calc (2 : ℝ) ^ (74 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * L_gate' ^ 8
        ≤ (2 : ℝ) ^ (74 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
            ((2 : ℝ) ^ (8 : ℕ) * L_gate ^ 8) := by gcongr
      _ = ((2 : ℝ) ^ (74 : ℕ) * (2 : ℝ) ^ (8 : ℕ)) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (q : ℝ) ^ 3 * (M : ℝ) * L_gate ^ 8 := by ring
      _ = _ := by rw [h82]
  refine ⟨rfl, ?_, htv_fail, hG_one_eps, ?_, hO_one, ?_, hBit_one_eps, ?_, ?_, hQ_one, ?_, ?_, hprobe_one, ?_, ?_⟩
  · -- (1) Batch size at `ε`
    refine hB_one.trans ?_
    have hL : (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε' ^ 2 * Real.logb 2 (q : ℝ)) =
        ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / Real.logb 2 (q : ℝ)) * (1 / ε' ^ 2) := by ring
    have hR : (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) =
        ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / Real.logb 2 (q : ℝ)) * (4 / ε ^ 2) := by ring
    rw [hL, hR]; exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
  · -- (4) Amplified pure Clifford+T gates (`q² * (log(M/δ) / log M)`)
    intro τ
    have hg := costedMedianAmp_gates_real_le k_med P_one (medianPostBitOps M J b_runs) hG_one_eps τ
    refine hg.trans ?_
    have h11 : (11 : ℝ) * (2 : ℝ) ^ (173 : ℕ) ≤ (2 : ℝ) ^ (177 : ℕ) := by norm_num
    have hG_nn : 0 ≤ freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
        max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (173 : ℕ) *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 11) := by positivity
    calc (b_runs : ℝ) * _
        ≤ (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) * _ := mul_le_mul_of_nonneg_right hbr hG_nn
      _ = freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
            max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * ((11 : ℝ) * (2 : ℝ) ^ (173 : ℕ)) *
            (paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 11) := by ring
      _ ≤ _ := by gcongr
  · -- (5b) Amplified zero oracle calls
    exact fun τ => costedMedianAmp_oracles_zero k_med P_one (medianPostBitOps M J b_runs) hO_one τ
  · -- (6b) Amplified classical bit operations
    intro τ
    have hb := costedMedianAmp_bitOps_real_le k_med P_one (medianPostBitOps M J b_runs) hBit_one_eps τ
    have hbr11 : (b_runs : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) :=
      hbr.trans (div_le_self (by positivity) hPLM1)
    have hPLMd2 : paperLog ((M : ℝ) / δ) ≤ (paperLog ((M : ℝ) / δ)) ^ 2 := by nlinarith only [hPLMd1]
    have h1 : (b_runs : ℝ) * ((2 : ℝ) ^ (82 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (q : ℝ) ^ 3 * (M : ℝ) * L_gate ^ 8) ≤
        (2 : ℝ) ^ (86 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (q : ℝ) ^ 3 * (M : ℝ) * (paperLog ((M : ℝ) / δ)) ^ 2 * L_gate ^ 8 := by
      have h11 : (11 : ℝ) * (2 : ℝ) ^ (82 : ℕ) ≤ (2 : ℝ) ^ (86 : ℕ) := by norm_num
      calc _ ≤ (11 * paperLog ((M : ℝ) / δ)) * ((2 : ℝ) ^ (82 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
              (q : ℝ) ^ 3 * (M : ℝ) * L_gate ^ 8) := mul_le_mul_of_nonneg_right hbr11 (by positivity)
        _ = ((11 : ℝ) * (2 : ℝ) ^ (82 : ℕ)) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
              (q : ℝ) ^ 3 * (M : ℝ) * paperLog ((M : ℝ) / δ) * L_gate ^ 8 := by ring
        _ ≤ (2 : ℝ) ^ (86 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
              (q : ℝ) ^ 3 * (M : ℝ) * (paperLog ((M : ℝ) / δ)) ^ 2 * L_gate ^ 8 := by gcongr
    have h2 : (medianPostBitOps M J b_runs : ℝ) ≤
        (2 : ℝ) ^ (86 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (q : ℝ) ^ 3 * (M : ℝ) * (paperLog ((M : ℝ) / δ)) ^ 2 * L_gate ^ 8 := by
      have hm := medianPostBitOps_le M J b_runs
      have hJ_le : (J : ℝ) + 1 ≤ 9 * L_gate := by
        have h1' := peelingLevels_le_four_paperLog hM hε'0 hε'1 hMeps'2
        have h2' : paperLog ((M : ℝ) / ε') ≤ 2 * L_gate :=
          hPL'.trans (by linarith [paperLog_Meps_le_L_gate (n := n) hM hS hε0])
        linarith
      have hbr2 : (b_runs : ℝ) + 2 ≤ 13 * paperLog ((M : ℝ) / δ) := by linarith
      have hL18 : L_gate ≤ L_gate ^ 8 := by
        calc L_gate = L_gate ^ 1 := (pow_one _).symm
          _ ≤ L_gate ^ 8 := pow_le_pow_right₀ hL1 (by omega)
      have hq3_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ 3 := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_pow k_q 2 (by norm_num)
        exact one_le_pow₀ hq1
      have hnum : (11 * 13 * 9 : ℝ) ≤ (2 : ℝ) ^ (86 : ℕ) := by norm_num
      refine hm.trans ?_
      calc (M : ℝ) * (b_runs : ℝ) * ((b_runs : ℝ) + 2) * ((J : ℝ) + 1)
          ≤ (M : ℝ) * (11 * paperLog ((M : ℝ) / δ)) * (13 * paperLog ((M : ℝ) / δ)) * (9 * L_gate) := by gcongr
        _ = (11 * 13 * 9 : ℝ) * 1 * 1 * (M : ℝ) * (paperLog ((M : ℝ) / δ)) ^ 2 * L_gate := by ring
        _ ≤ (2 : ℝ) ^ (86 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
              (M : ℝ) * (paperLog ((M : ℝ) / δ)) ^ 2 * L_gate ^ 8 := by gcongr
    have h87 : (2 : ℝ) ^ (86 : ℕ) + (2 : ℝ) ^ (86 : ℕ) = (2 : ℝ) ^ (87 : ℕ) := by
      rw [show (87 : ℕ) = 86 + 1 by rfl, pow_succ]; ring
    exact hb.trans ((add_le_add h1 h2).trans_eq (by rw [← h87]; ring))
  · -- (7) Amplified copies
    intro τ
    have hc := costedMedianAmp_copies_real_le k_med P_one (medianPostBitOps M J b_runs) hC_one τ
    have hC_eps :
        (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (q : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / (ε' ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2) ≤
        (4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (q : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2) := by
      have hL : (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (q : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / (ε' ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2) =
          ((2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (q : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / (Real.logb 2 (q : ℝ)) ^ 2) * (1 / ε' ^ 2) := by ring
      have hR : (4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (q : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2) =
          ((2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (q : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / (Real.logb 2 (q : ℝ)) ^ 2) * (4 / ε ^ 2) := by ring
      rw [hL, hR]; exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
    refine hc.trans ?_
    have hPLM_pos : 0 < paperLog (M : ℝ) := lt_of_lt_of_le zero_lt_one hPLM1
    calc (b_runs : ℝ) * _
        ≤ (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
            ((4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
              (q : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) :=
          mul_le_mul hbr hC_eps (by positivity) (by positivity)
      _ = _ := by field_simp [hPLM_pos.ne', hε0.ne', hlogq_pos.ne']; ring
  · -- (8b) Amplified peak qubits ≤ sp.totalPeakQubits
    exact fun τ => costedMedianAmp_peakQubits_le k_med P_one (medianPostBitOps M J b_runs) hQ_one τ
  · -- (8c) `batchDataQubits` at `ε`
    refine hdat_one.trans ?_
    have hL : (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε' ^ 2 * Real.logb 2 (q : ℝ)) =
        ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / Real.logb 2 (q : ℝ)) * (1 / ε' ^ 2) := by ring
    have hR : (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) =
        ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / Real.logb 2 (q : ℝ)) * (4 / ε ^ 2) := by ring
    rw [hL, hR]; exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
  · -- (8e) Literal `1 * M + O(S + log(M / ε))` aux wires at `ε`
    refine hextra_one.trans ?_
    linarith only [hPL']
  · -- (9) Unconditional accuracy `≤ δ` for EVERY `ρ`
    intro ρ
    have htv10 : tvDist (P_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (10 * (M : ℝ) ^ 2) :=
      (htv_fail ρ).1.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
    exact costedMedianAmp_fail_le_of_tv hM hδ0 hδ1 hε'le P_one (medianPostBitOps M J b_runs)
      ρ (fun i => ρ.exp_val (O i)) (idealLaw ρ) (htv_fail ρ).2 htv10

/-- **Main Theorem 2 Fresh Branch at `q = 2` (`k_q = 1`)** — direct corollary of `thm_sharpFreshMain2_amplified`. -/
theorem thm_sharpFreshMain2_q2 {n M a S : ℕ} {ε δ : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let ε' : ℝ := min ε (1 / 2)
    let hε' := h5_eps_half_bounds hM hε0 hε1
    let h1le : 2 ^ 1 ≤ max 2 M := by omega
    let J := peelingLevels ε'
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    let B_f := sharpFreshBatchSize M 1 ε'
    let sp := sharpFreshRunSpace n M a S 1 ε' sk
    let P_one := sharpFreshSingleRunProto hM haS hS hε'.1 hε'.2.1 hε'.2.2.2.2.1 le_rfl h1le O hO U_O hU_O hU_zb sk
    let idealLaw := freshIdealProcess hM haS hS hε'.1 hε'.2.1 hε'.2.2.2.2.1 le_rfl h1le O hO U_O hU_O hU_zb sk
    let P_amp := sharpFreshAmplifiedProto hM haS hS hε'.1 hε'.2.1 hε'.2.2.2.2.1 le_rfl h1le O hO U_O hU_O hU_zb sk δ
    P_amp = costedMedianAmp (sharpFreshMedK M δ) P_one (medianPostBitOps M J (2 * sharpFreshMedK M δ + 1)) ∧
    (B_f : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
    (∀ ρ : MState (QubitVec n), tvDist (P_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (20 * (M : ℝ) ^ 2)) ∧
    (∀ τ : P_one.Transcript,
      (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
        freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (175 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 11)) ∧
    (∀ τ : P_amp.Transcript,
      (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
        freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (179 : ℕ) *
          (paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 11)) ∧
    (∀ τ : P_amp.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
    (∀ τ : P_amp.Transcript,
      (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤
        (2 : ℝ) ^ (90 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (M : ℝ) * (paperLog ((M : ℝ) / δ)) ^ 2 * L_gate ^ 8) ∧
    (∀ τ : P_amp.Transcript,
      (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        (44 * 4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) *
          freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
    (∀ τ : P_amp.Transcript, CostedBatchProtocol.transcriptPeakQubits τ ≤ sp.totalPeakQubits) ∧
    (sp.batchDataQubits : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
    sp.probeQubits = M ∧
    (sp.extraAuxQubits : ℝ) ≤ (M : ℝ) + 75 * (S : ℝ) + 74028 * paperLog ((M : ℝ) / ε) ∧
    (∀ ρ : MState (QubitVec n),
      probEvent (P_amp.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ) := by
  intro ε' hε' h1le J L_gate B_f sp P_one idealLaw P_amp
  obtain ⟨hamp, hB, htv, hG1, hGa, _, hOa, _, hBa, hCa, _, hQa, hdat, hpr, hex, hfail⟩ :=
    thm_sharpFreshMain2_amplified hM haS hS hε0 hε1 hδ0 hδ1 le_rfl h1le O hO U_O hU_O hU_zb sk
  have hlog2 : Real.logb 2 ((2 ^ 1 : ℕ) : ℝ) = 1 := by rw [pow_one]; norm_num
  have hq2 : ((2 ^ 1 : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  have hq3 : ((2 ^ 1 : ℕ) : ℝ) ^ 3 = (2 : ℝ) ^ (3 : ℕ) := by norm_num
  refine ⟨hamp, ?_, fun ρ => (htv ρ).1, ?_, ?_, hOa, ?_, ?_, hQa, ?_, hpr, hex, hfail⟩
  · rw [hlog2, mul_one] at hB; exact hB
  · intro τ; exact (hG1 τ).trans_eq (by rw [hq2, show (175 : ℕ) = 173 + 2 by rfl, pow_add]; ring)
  · intro τ; exact (hGa τ).trans_eq (by rw [hq2, show (179 : ℕ) = 177 + 2 by rfl, pow_add]; ring)
  · intro τ; exact (hBa τ).trans_eq (by rw [hq3, show (90 : ℕ) = 87 + 3 by rfl, pow_add]; ring)
  · intro τ
    have h := hCa τ
    rw [hlog2, one_pow, mul_one] at h
    exact h.trans_eq (by norm_num; ring)
  · rw [hlog2, mul_one] at hdat; exact hdat

/-- **100% Unconditional Gate-Level Circuit-Input Theorem (`LocalGateCircuitDesc a n S` +
    `WUP.Foundations.solovayKitaevInstance`):**
    Takes explicit `S`-gate 1- and 2-qubit local circuit descriptions `C : Fin M → LocalGateCircuitDesc a n S`
    (ZERO abstract unitary oracle `U_O`, ZERO `SolovayKitaevSpec` premise!) and delivers ALL sharp `q²`
    Clifford+T gate, `0`-oracle, separate polynomial `bitOps`, literal `1 * M + O(S + log(M / ε))` aux wire,
    named ideal-process TV, and same-run amplified accuracy guarantees! -/
theorem thm_sharpFresh_circuitInput_H5 {n M a S k_q : ℕ} {ε δ : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hC_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let ε' : ℝ := min ε (1 / 2)
    let hε' := h5_eps_half_bounds hM hε0 hε1
    let sk := WUP.Foundations.solovayKitaevInstance
    let J := peelingLevels ε'
    let q : ℕ := 2 ^ k_q
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    let B_f := sharpFreshBatchSize M k_q ε'
    let sp := sharpFreshRunSpace n M a S k_q ε' sk
    let U_O := fun i => evalLocalCircuit (C i)
    let hU_O := fun i => evalLocalCircuit_mem_unitary (C i)
    let P_one := sharpFreshSingleRunProto hM haS hS hε'.1 hε'.2.1 hε'.2.2.2.2.1 hkq hkq_le O hO U_O hU_O hC_zb sk
    let idealLaw := freshIdealProcess hM haS hS hε'.1 hε'.2.1 hε'.2.2.2.2.1 hkq hkq_le O hO U_O hU_O hC_zb sk
    let P_amp := sharpFreshAmplifiedProto hM haS hS hε'.1 hε'.2.1 hε'.2.2.2.2.1 hkq hkq_le O hO U_O hU_O hC_zb sk δ
    P_amp = costedMedianAmp (sharpFreshMedK M δ) P_one (medianPostBitOps M J (2 * sharpFreshMedK M δ + 1)) ∧
    (B_f : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
    (∀ ρ : MState (QubitVec n),
      tvDist (P_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) ∧
      probEvent (idealLaw ρ)
        (fun traj => ∃ i : Fin M, ε' < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
        1 / (10 * (M : ℝ) ^ 2)) ∧
    (∀ τ : P_one.Transcript,
      (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
        freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
          max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (173 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 11)) ∧
    (∀ τ : P_amp.Transcript,
      (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
        freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
          max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (177 : ℕ) *
          (paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 11)) ∧
    (∀ τ : P_one.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
    (∀ τ : P_amp.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
    (∀ τ : P_one.Transcript,
      (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤
        (2 : ℝ) ^ (82 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (q : ℝ) ^ 3 * (M : ℝ) * L_gate ^ 8) ∧
    (∀ τ : P_amp.Transcript,
      (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤
        (2 : ℝ) ^ (87 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (q : ℝ) ^ 3 * (M : ℝ) * (paperLog ((M : ℝ) / δ)) ^ 2 * L_gate ^ 8) ∧
    (∀ τ : P_amp.Transcript,
      (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        (44 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) *
          freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
    (∀ τ : P_one.Transcript, CostedBatchProtocol.transcriptPeakQubits τ ≤ sp.totalPeakQubits) ∧
    (∀ τ : P_amp.Transcript, CostedBatchProtocol.transcriptPeakQubits τ ≤ sp.totalPeakQubits) ∧
    (sp.batchDataQubits : ℝ) ≤
      (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
    sp.probeQubits = M ∧
    (sp.extraAuxQubits : ℝ) ≤ (M : ℝ) + 75 * (S : ℝ) + 74028 * paperLog ((M : ℝ) / ε) ∧
    (∀ ρ : MState (QubitVec n),
      probEvent (P_amp.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ) :=
  thm_sharpFreshMain2_amplified hM haS hS hε0 hε1 hδ0 hδ1 hkq hkq_le O hO
    (fun i => evalLocalCircuit (C i)) (fun i => evalLocalCircuit_mem_unitary (C i)) hC_zb
    WUP.Foundations.solovayKitaevInstance

end NamedFreshProtocols

/-! ## Section 4: Acceptance Check — `q = M` Along Powers of Two (`q²` vs `q³` Separation!) -/

section PowerOfTwoScalingCheck

private lemma nat_succ_le_two_pow (m : ℕ) : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      push_cast
      rw [pow_succ]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith

/-- Elementary polynomial-vs-exponential domination: for any `C ≥ 0` and degree `p : ℕ`,
    `C * ((k : ℝ) + 1) ^ p < (2 : ℝ) ^ k` for all sufficiently large `k : ℕ`. -/
lemma h5_poly_lt_two_pow (C : ℝ) (hC : 0 ≤ C) (p : ℕ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → C * ((k : ℝ) + 1) ^ p < (2 : ℝ) ^ k := by
  let D : ℝ := (2 * ((p + 2 : ℕ) : ℝ)) ^ (p + 1)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  let m₀ : ℕ := Nat.ceil (C * D) + 1
  refine ⟨(p + 2) * m₀, Nat.mul_pos (by omega) (by omega), fun k hk => ?_⟩
  let m : ℕ := k / (p + 2)
  have hm_ge : m₀ ≤ m := by
    dsimp only [m]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < p + 2)).mpr (by rw [mul_comm]; exact hk)
  have hk_ge : (p + 2) * m ≤ k := Nat.mul_div_le k (p + 2)
  have hk_lt : k < (p + 2) * (m + 1) := by
    have := Nat.lt_div_mul_add (a := k) (b := p + 2) (by omega)
    dsimp only [m]; linarith
  have hm_pow : ((m : ℝ) + 1) ^ (p + 2) ≤ (2 : ℝ) ^ k := by
    calc ((m : ℝ) + 1) ^ (p + 2)
        ≤ ((2 : ℝ) ^ m) ^ (p + 2) := pow_le_pow_left₀ (by positivity) (nat_succ_le_two_pow m) (p + 2)
      _ = (2 : ℝ) ^ (m * (p + 2)) := (pow_mul (2 : ℝ) m (p + 2)).symm
      _ = (2 : ℝ) ^ ((p + 2) * m) := by rw [mul_comm]
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk_ge
  have hk1_le : (k : ℝ) + 1 ≤ (2 * ((p + 2 : ℕ) : ℝ)) * ((m : ℝ) + 1) := by
    have hk_le : (k : ℝ) + 1 ≤ ((p + 2 : ℕ) : ℝ) * ((m : ℝ) + 1) := by
      have : k + 1 ≤ (p + 2) * (m + 1) := hk_lt
      exact_mod_cast this
    have hp2 : (0 : ℝ) ≤ ((p + 2 : ℕ) : ℝ) * ((m : ℝ) + 1) := by positivity
    linarith
  have hpow_le : ((k : ℝ) + 1) ^ p ≤ D * ((m : ℝ) + 1) ^ (p + 1) := by
    have h1 : ((k : ℝ) + 1) ^ p ≤ ((k : ℝ) + 1) ^ (p + 1) :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by omega)
    calc ((k : ℝ) + 1) ^ p ≤ ((k : ℝ) + 1) ^ (p + 1) := h1
      _ ≤ ((2 * ((p + 2 : ℕ) : ℝ)) * ((m : ℝ) + 1)) ^ (p + 1) := pow_le_pow_left₀ (by positivity) hk1_le (p + 1)
      _ = D * ((m : ℝ) + 1) ^ (p + 1) := by rw [mul_pow]
  have hCD_lt : C * D < (m : ℝ) + 1 := by
    have h1 : C * D ≤ (Nat.ceil (C * D) : ℝ) := Nat.le_ceil _
    have h2 : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    dsimp only [m₀] at h2; push_cast at h2
    linarith
  have hm1_pow_pos : (0 : ℝ) < ((m : ℝ) + 1) ^ (p + 1) := by positivity
  calc C * ((k : ℝ) + 1) ^ p
      ≤ C * (D * ((m : ℝ) + 1) ^ (p + 1)) := mul_le_mul_of_nonneg_left hpow_le hC
    _ = (C * D) * ((m : ℝ) + 1) ^ (p + 1) := by ring
    _ < ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (p + 1) := mul_lt_mul_of_pos_right hCD_lt hm1_pow_pos
    _ = ((m : ℝ) + 1) ^ (p + 2) := by rw [← pow_succ']
    _ ≤ (2 : ℝ) ^ k := hm_pow

/-- **Item 07 Acceptance Check (`q = M = 2^k` Along All Powers of Two):**
    Explicitly tests `q = M = 2^k` (`k_q = k ≥ 1`) for EVERY power of two, proving:
    1. **Genuine `q²` vs `q³` scaling separation:** For ANY fixed `(n, a, S, ε, sk)` and ANY constant
       `A > 0`, there exists `k₀` such that for ALL `k ≥ k₀` with `M = q = 2^k`, our proved single-run
       Clifford+T gate bound satisfies
       `G_ub(k) < A * q³ * (M² S / ε + M n / ε²)` — **proving a factor of `q` CANNOT hide in polylogs!**
    2. **Exact `1 * M + O(S + log(M / ε))` auxiliary wire separation:** For ANY `c > 1`, there exists
       `k₁` such that for ALL `k ≥ k₁` (`M = 2^k`), `extraAuxWidth(k) < c * M` (strictly ruling out
       any `C * M` blowup with `C ≥ 2`!).
    3. **Full instantiation at `q = M = 2^k`:** For EVERY `k ≥ 1`, instantiates `thm_sharpFreshSingleRun_H5`
       and `thm_sharpFreshMain2_amplified` on ANY `2^k` observables `O_i` (`‖O_i‖ ≤ 1`) with block encodings
       `U_O i`, proving `q²` gates, `0` oracle calls, separate polynomial `transcriptBitOps`, named
       `freshIdealProcess` TV `≤ 1 / (20 * (2^k)²)` and same-run `costedMedianAmp` accuracy `≤ δ`! -/
theorem item07_q_eq_M_power_of_two_scaling_check
    {n a S : ℕ} (haS : a ≤ S) (hS : 1 ≤ S)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (sk : SolovayKitaevSpec) :
    -- (1) Genuine `q²` vs `q³` separation along `q = M = 2^k` for ANY constant `A > 0`
    (∀ A : ℝ, 0 < A → ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      let M : ℕ := 2 ^ k
      let q : ℕ := 2 ^ k
      let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
      freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
        max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 11) <
      A * (q : ℝ) ^ 3 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2)) ∧
    -- (2) Exact coefficient `1` on `M` in `M + O(S + log(M / ε))` aux wires along `M = 2^k`
    (∀ c : ℝ, 1 < c → ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k : ℕ, k₁ ≤ k →
      let M : ℕ := 2 ^ k
      (M : ℝ) + 75 * (S : ℝ) + 37014 * paperLog ((M : ℝ) / ε) < c * (M : ℝ)) ∧
    -- (3) Full single-run + amplified instantiation at `q = M = 2^k` for EVERY `k ≥ 1`
    (∀ (k : ℕ) (hk : 1 ≤ k)
      (O : Fin (2 ^ k) → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
      (U_O : Fin (2 ^ k) → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
      (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
      (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat),
      have hM : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have hMeps2 : 2 ≤ ((2 ^ k : ℕ) : ℝ) / ε := by
        have h2k : (2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow (by omega) 2
        rw [le_div_iff₀ hε0]; nlinarith
      have hkle : 2 ^ k ≤ max 2 (2 ^ k) := le_max_right _ _
      let ε' : ℝ := min ε (1 / 2)
      let hε' := h5_eps_half_bounds hM hε0 hε1
      let P_one := sharpFreshSingleRunProto hM haS hS hε0 hε1 hMeps2 hk hkle O hO U_O hU_O hU_zb sk
      let idealLaw := freshIdealProcess hM haS hS hε0 hε1 hMeps2 hk hkle O hO U_O hU_O hU_zb sk
      let sp := sharpFreshRunSpace n (2 ^ k) a S k ε sk
      let P_one' := sharpFreshSingleRunProto hM haS hS hε'.1 hε'.2.1 hε'.2.2.2.2.1 hk hkle O hO U_O hU_O hU_zb sk
      let P_amp := sharpFreshAmplifiedProto hM haS hS hε'.1 hε'.2.1 hε'.2.2.2.2.1 hk hkle O hO U_O hU_O hU_zb sk δ
      let L_gate : ℝ := paperLog (max 2 (((2 ^ k : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
      (∀ τ : P_one.Transcript,
        (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
          freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * ((2 ^ k : ℕ) : ℝ) ^ 2 *
            max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            (((2 ^ k : ℕ) : ℝ) ^ 2 * (S : ℝ) / ε + ((2 ^ k : ℕ) : ℝ) * (n : ℝ) / ε ^ 2) *
            L_gate ^ (sk.polyDeg + 11)) ∧
      (∀ τ : P_one.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
      (∀ τ : P_one.Transcript, CostedBatchProtocol.transcriptPeakQubits τ ≤ sp.totalPeakQubits) ∧
      sp.probeQubits = 2 ^ k ∧
      (sp.extraAuxQubits : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) + 75 * (S : ℝ) + 37014 * paperLog (((2 ^ k : ℕ) : ℝ) / ε) ∧
      (∀ ρ : MState (QubitVec n), tvDist (P_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (20 * ((2 ^ k : ℕ) : ℝ) ^ 2)) ∧
      P_amp = costedMedianAmp (sharpFreshMedK (2 ^ k) δ) P_one'
        (medianPostBitOps (2 ^ k) (peelingLevels ε') (2 * sharpFreshMedK (2 ^ k) δ + 1)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (P_amp.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin (2 ^ k), ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `q²` vs `q³` separation along `q = M = 2^k`
    intro A hA
    let B₀ : ℝ := paperLog (max 2 (((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    have hB0_ge1 : 1 ≤ B₀ := paperLog_ge_one _
    let C_pre : ℝ := freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh *
      max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) * B₀ ^ (sk.polyDeg + 11) / A
    have hC_nn : 0 ≤ C_pre := by
      have := freshStageWorkConst_ge_one
      have := freshL2EngineSpec_of_feedbackInfo.hC_fresh
      have : (0 : ℝ) ≤ max 1 sk.constC := le_trans zero_le_one (le_max_left _ _)
      dsimp only [C_pre]; positivity
    obtain ⟨k₀, hk₀1, hk₀⟩ := h5_poly_lt_two_pow C_pre hC_nn (sk.polyDeg + 11)
    refine ⟨k₀, hk₀1, fun k hk => ?_⟩
    intro M q L_gate
    have hM_eq : (M : ℝ) = (2 : ℝ) ^ k := by dsimp only [M]; push_cast; rfl
    have hq_eq : (q : ℝ) = (2 : ℝ) ^ k := hM_eq
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hB_arg : 1 ≤ ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε := by
      rw [le_div_iff₀ hε0]
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have hL_le : L_gate ≤ B₀ * ((k : ℝ) + 1) := by
      have harg_le : max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) ≤
          (2 : ℝ) ^ k * max 2 (((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) := by
        rw [hM_eq]
        refine max_le ?_ ?_
        · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have h2 : (2 : ℝ) ≤ max 2 (((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) := le_max_left _ _
          nlinarith
        · have h1 : ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε ≤ max 2 (((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) := le_max_right _ _
          calc (2 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε
              = (2 : ℝ) ^ k * (((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) := by ring
            _ ≤ (2 : ℝ) ^ k * max 2 (((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
      have hlog : L_gate ≤ (k : ℝ) + B₀ := by
        calc L_gate ≤ paperLog ((2 : ℝ) ^ k * max 2 (((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)) :=
              paperLog_mono (by positivity) harg_le
          _ ≤ paperLog ((2 : ℝ) ^ k) + B₀ :=
              paperLog_mul_le_add (one_le_pow₀ (by norm_num)) (by linarith [le_max_left (2 : ℝ) (((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)])
          _ ≤ (k : ℝ) * paperLog (2 : ℝ) + B₀ := by
              have hk1 : 1 ≤ k := le_trans hk₀1 hk
              linarith [paperLog_pow_le (a := (2 : ℝ)) (by norm_num) hk1]
          _ = (k : ℝ) + B₀ := by rw [paperLog_two_eq_one]; ring
      nlinarith only [hlog, hB0_ge1, Nat.cast_nonneg (α := ℝ) k]
    have hL_pow : L_gate ^ (sk.polyDeg + 11) ≤ B₀ ^ (sk.polyDeg + 11) * ((k : ℝ) + 1) ^ (sk.polyDeg + 11) := by
      calc L_gate ^ (sk.polyDeg + 11) ≤ (B₀ * ((k : ℝ) + 1)) ^ (sk.polyDeg + 11) :=
            pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hL_le _
        _ = B₀ ^ (sk.polyDeg + 11) * ((k : ℝ) + 1) ^ (sk.polyDeg + 11) := mul_pow _ _ _
    have hlt := hk₀ k hk
    have hfac_lt : freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh *
        max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
        L_gate ^ (sk.polyDeg + 11) < A * (q : ℝ) := by
      have h1 : freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            (B₀ ^ (sk.polyDeg + 11) * ((k : ℝ) + 1) ^ (sk.polyDeg + 11)) =
          A * (C_pre * ((k : ℝ) + 1) ^ (sk.polyDeg + 11)) := by
        dsimp only [C_pre]; field_simp [hA.ne']
      have hW1 := freshStageWorkConst_ge_one
      have hC1 := freshL2EngineSpec_of_feedbackInfo.hC_fresh
      have hsk1 : (0 : ℝ) ≤ max 1 sk.constC := le_trans zero_le_one (le_max_left _ _)
      calc freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh *
              max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
              L_gate ^ (sk.polyDeg + 11)
          ≤ freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh *
              max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
              (B₀ ^ (sk.polyDeg + 11) * ((k : ℝ) + 1) ^ (sk.polyDeg + 11)) := by gcongr
        _ = A * (C_pre * ((k : ℝ) + 1) ^ (sk.polyDeg + 11)) := h1
        _ < A * (2 : ℝ) ^ k := mul_lt_mul_of_pos_left hlt hA
        _ = A * (q : ℝ) := by rw [hq_eq]
    have hpos_core : 0 < (q : ℝ) ^ 2 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by rw [hq_eq]; positivity
      have hM_pos : (0 : ℝ) < (M : ℝ) := by rw [hM_eq]; positivity
      have h1 : 0 < (M : ℝ) ^ 2 * (S : ℝ) / ε := by positivity
      have h2 : 0 ≤ (M : ℝ) * (n : ℝ) / ε ^ 2 := by positivity
      have h3 : 0 < (M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2 := by linarith
      positivity
    calc freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
            max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 11)
        = (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            L_gate ^ (sk.polyDeg + 11)) *
            ((q : ℝ) ^ 2 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2)) := by ring
      _ < (A * (q : ℝ)) * ((q : ℝ) ^ 2 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2)) :=
            mul_lt_mul_of_pos_right hfac_lt hpos_core
      _ = A * (q : ℝ) ^ 3 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) := by ring
  · -- (2) Exact coefficient `1` on `M` in `M + O(S + log(M / ε))` along `M = 2^k`
    intro c hc
    let D₁ : ℝ := (75 * (S : ℝ) + 37014 * paperLog (1 / ε) + 37014) / (c - 1)
    have hD1_nn : 0 ≤ D₁ := by
      have := (paperLog_ge_one (1 / ε)).trans' zero_le_one
      have : 0 < c - 1 := by linarith
      dsimp only [D₁]; positivity
    obtain ⟨k₁, hk₁1, hk₁⟩ := h5_poly_lt_two_pow D₁ hD1_nn 1
    refine ⟨k₁, hk₁1, fun k hk => ?_⟩
    intro M
    have hM_eq : (M : ℝ) = (2 : ℝ) ^ k := by dsimp only [M]; push_cast; rfl
    have hlogM : paperLog ((M : ℝ) / ε) ≤ (k : ℝ) + paperLog (1 / ε) := by
      rw [hM_eq, show (2 : ℝ) ^ k / ε = (2 : ℝ) ^ k * (1 / ε) by ring]
      have h1e : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε1
      have hk1 : 1 ≤ k := le_trans hk₁1 hk
      calc paperLog ((2 : ℝ) ^ k * (1 / ε))
          ≤ paperLog ((2 : ℝ) ^ k) + paperLog (1 / ε) :=
            paperLog_mul_le_add (one_le_pow₀ (by norm_num)) h1e
        _ ≤ (k : ℝ) * paperLog (2 : ℝ) + paperLog (1 / ε) := by
            linarith [paperLog_pow_le (a := (2 : ℝ)) (by norm_num) hk1]
        _ = (k : ℝ) + paperLog (1 / ε) := by rw [paperLog_two_eq_one]; ring
    have hlt := hk₁ k hk
    rw [pow_one] at hlt
    have hcm1 : 0 < c - 1 := by linarith
    have hrem : 75 * (S : ℝ) + 37014 * paperLog ((M : ℝ) / ε) < (c - 1) * (M : ℝ) := by
      have h1 : 75 * (S : ℝ) + 37014 * ((k : ℝ) + paperLog (1 / ε)) ≤
          (75 * (S : ℝ) + 37014 * paperLog (1 / ε) + 37014) * ((k : ℝ) + 1) := by
        have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
        have hP0 : 0 ≤ paperLog (1 / ε) := (paperLog_ge_one _).trans' zero_le_one
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      have h2 : (75 * (S : ℝ) + 37014 * paperLog (1 / ε) + 37014) * ((k : ℝ) + 1) =
          (c - 1) * (D₁ * ((k : ℝ) + 1)) := by dsimp only [D₁]; field_simp [hcm1.ne']
      calc 75 * (S : ℝ) + 37014 * paperLog ((M : ℝ) / ε)
          ≤ 75 * (S : ℝ) + 37014 * ((k : ℝ) + paperLog (1 / ε)) := by linarith only [hlogM]
        _ ≤ (c - 1) * (D₁ * ((k : ℝ) + 1)) := h1.trans_eq h2
        _ < (c - 1) * (2 : ℝ) ^ k := mul_lt_mul_of_pos_left hlt hcm1
        _ = (c - 1) * (M : ℝ) := by rw [hM_eq]
    linarith
  · -- (3) Full single-run + amplified instantiation at `q = M = 2^k`
    intro k hk O hO U_O hU_O hU_zb hM hMeps2 hkle ε' hε' P_one idealLaw sp P_one' P_amp L_gate
    have h1 := thm_sharpFreshSingleRun_H5 hM haS hS hε0 hε1 hMeps2 hk hkle O hO U_O hU_O hU_zb sk
    have h2 := thm_sharpFreshMain2_amplified hM haS hS hε0 hε1 hδ0 hδ1 hk hkle O hO U_O hU_O hU_zb sk
    exact ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.2.2.1, fun ρ => (h1.2.2.2.2.2.2.2.2.2 ρ).1, h2.1, h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end PowerOfTwoScalingCheck

end WUP.GeneralTomography

end
