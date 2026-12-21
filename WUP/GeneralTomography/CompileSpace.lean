/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

WUP.GeneralTomography.CompileSpace:
General Shadow Tomography Compilation, Space-Optimal Probe Filtering, and Main Theorem 2:
- Section 4: `lem_shared_qsvt_compile_of_engine`
  (Lemma H.5 / `lem:shared-qsvt-compile`, `app_general_circuits.tex:10-20, 120-141`).
- Section 5: Concrete survival-time pilot law (`beta_tail_eq_binom_cdf`, `pilotTimeLaw`),
  `mistake_contraction_step_probe_space`, `median_amp_runs_of_inv_sq`,
  `thm_probe_space_ideal_of_engine`, and `thm_probe_space_of_engine`
  (Theorem H.8 / `thm:probe-space`, `app_space.tex:1-82`).
- Section 6: `thm_main_general_ideal_of_engine` (unconditional, zero `SolovayKitaevSpec`) &
  `thm_main_general_compiled_of_engine` (compiled under `SolovayKitaevSpec`)
  (Main Theorem 2 / `thm:main-general`, `sec_intro.tex:185-197`, `sec_general_st.tex:161-169`).
-/

import WUP.GeneralTomography.Peeling

set_option linter.unusedVariables false
set_option maxHeartbeats 400000

open scoped BigOperators Matrix ComplexOrder RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

namespace WUP.GeneralTomography

noncomputable section

/-! ## Section 4: Lemma H.5 — Circuit Complexity of One Fresh Run (`lem:shared-qsvt-compile`) -/

section SharedQSVTCompile

/-- Reindexing helper: summing `f (J - 1 - j.val)` over `j : Fin J` equals `∑ l ∈ range J, f l`. -/
private lemma sum_fin_rev_eq_range' (J : ℕ) (f : ℕ → ℝ) :
    ∑ j : Fin J, f (J - 1 - j.val) = ∑ l ∈ Finset.range J, f l := by
  refine Finset.sum_bij (fun j _ => J - 1 - j.val) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_range.mpr (by omega)
  · intro j₁ _ j₂ _ h; ext; omega
  · intro l hl
    have hlJ : l < J := Finset.mem_range.mp hl
    refine ⟨⟨J - 1 - l, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only; omega
  · intro _ _; rfl

/-- Total variation combination for a compiled `N`-shot adaptive sampler:
    outside an abort event of TV cost `≤ 1 / (40 M^2)`, `N` adaptive shots each with conditional TV
    error `≤ 1 / (40 M^2 N)` (via `adaptive_record_tv_telescope`) yield total output TV distance
    `≤ 1 / (20 M^2)`. -/
theorem compiled_run_tv_bound {α Out : Type} [Fintype α] [Fintype Out] [DecidableEq Out]
    {M N p : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (K_real K_ideal : (k : Fin N) → (Fin k.val → α) → ProbDistribution α)
    (ε_vec H_norm : Fin N → ℝ) (D_out : Fin N → ℕ)
    (hstep : ∀ (k : Fin N) (h : Fin k.val → α),
      tvDist (K_real k h) (K_ideal k h) ≤
        ε_vec k + (D_out k : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) + H_norm k * (2 : ℝ) ^ (-(p : ℝ)))
    (hbudget : ∀ k : Fin N,
      ε_vec k + (D_out k : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) + H_norm k * (2 : ℝ) ^ (-(p : ℝ)) ≤
        1 / (40 * (M : ℝ) ^ 2 * (N : ℝ)))
    (compiledLaw : ProbDistribution (Fin N → α))
    (habort_tv : tvDist compiledLaw (pathLaw N K_real) ≤ 1 / (40 * (M : ℝ) ^ 2))
    (decide : (Fin N → α) → Out) :
    tvDist compiledLaw (pathLaw N K_ideal) ≤ 1 / (20 * (M : ℝ) ^ 2) ∧
    tvDist (probMap decide compiledLaw) (probMap decide (pathLaw N K_ideal)) ≤
      1 / (20 * (M : ℝ) ^ 2) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have htele := (adaptive_record_tv_telescope N p K_real K_ideal ε_vec H_norm D_out hstep decide).1
  have hsum_le : ∑ k : Fin N,
      (ε_vec k + (D_out k : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) + H_norm k * (2 : ℝ) ^ (-(p : ℝ))) ≤
      1 / (40 * (M : ℝ) ^ 2) := by
    calc ∑ k : Fin N, (ε_vec k + (D_out k : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) + H_norm k * (2 : ℝ) ^ (-(p : ℝ)))
        ≤ ∑ _k : Fin N, (1 / (40 * (M : ℝ) ^ 2 * (N : ℝ))) := Finset.sum_le_sum fun k _ => hbudget k
      _ = (N : ℝ) * (1 / (40 * (M : ℝ) ^ 2 * (N : ℝ))) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 1 / (40 * (M : ℝ) ^ 2) := by field_simp [hMpos.ne', hNpos.ne']
  have hrec : tvDist compiledLaw (pathLaw N K_ideal) ≤ 1 / (20 * (M : ℝ) ^ 2) := by
    have htri := tvDist_triangle compiledLaw (pathLaw N K_real) (pathLaw N K_ideal)
    have hhalf : 1 / (40 * (M : ℝ) ^ 2) + 1 / (40 * (M : ℝ) ^ 2) = 1 / (20 * (M : ℝ) ^ 2) := by
      field_simp [hMpos.ne']; ring
    linarith
  exact ⟨hrec, (tvDist_probMap_le decide compiledLaw (pathLaw N K_ideal)).trans hrec⟩

/-- Any compiled sampler within TV distance `≤ 1 / (20 M^2)` of an ideal peeling run with failure
    `≤ 1 / (10 M^2)` fails with probability at most `3 / (20 M^2) ≤ 1 / (5 M^2)`. -/
lemma compiled_fail_le_of_tv {α : Type} [Fintype α] {M : ℕ}
    (p_comp p_ideal : ProbDistribution α) (Fail : α → Prop) [DecidablePred Fail]
    (hideal : probEvent p_ideal Fail ≤ 1 / (10 * (M : ℝ) ^ 2))
    (htv : tvDist p_comp p_ideal ≤ 1 / (20 * (M : ℝ) ^ 2)) :
    probEvent p_comp Fail ≤ 3 / (20 * (M : ℝ) ^ 2) ∧
    probEvent p_comp Fail ≤ 1 / (5 * (M : ℝ) ^ 2) := by
  have hdiff := (abs_le.mp (abs_event_diff_le_tvDist p_comp p_ideal Fail)).2
  have hnn : 0 ≤ 1 / (20 * (M : ℝ) ^ 2) := by positivity
  have h320 : 1 / (10 * (M : ℝ) ^ 2) + 1 / (20 * (M : ℝ) ^ 2) = 3 / (20 * (M : ℝ) ^ 2) := by ring
  have h15 : 3 / (20 * (M : ℝ) ^ 2) + 1 / (20 * (M : ℝ) ^ 2) = 1 / (5 * (M : ℝ) ^ 2) := by ring
  exact ⟨by linarith, by linarith⟩

/-- **Lemma H.5 (`lem:shared-qsvt-compile`, `app_general_circuits.tex:10-20, 120-141`):**
    For `n ≥ 1`, `M ≥ 1`, `a ≤ S`, `S ≥ 1`, `0 < ε ≤ 1` (`2 ≤ M / ε`), `q = 2^k_q` (`2 ≤ q ≤ max 2 M`),
    Hermitian contractions `O_i` with exact `a`-ancilla block encodings `U_O i`, Solovay-Kitaev
    synthesizer `sk : SolovayKitaevSpec`, and fresh engine `fresh : FreshL2EngineSpec`:
    1. **Hoeffding abort budget (`≤ 1 / (40 M^2)`):** conditional tail `≤ 1 / (40 M^3 N)` per
       `(shot, observable)` and union bound `≤ 1 / (40 M^2)` over all `N` shots and `M` observables.
    2. **Pre-abort LCU block encoding + clean simulation + Clifford+T synthesis:** on every non-aborted
       branch, `lcu_shared_qsvt_blockEncoding` encodes `H = (u/2) ∑_i ((v_i I + Z_i) ⊗ E_i)` at exact
       scale `t_scale = (u/2) ∑ (|v_i| + 1) = O(M √(log(M N)))` with error `0`, `clean_sim_general_anc`
       simulates `e^{-i H}` to vector error `≤ 1 / (80 M^2 N)` (even with reference), and
       `lem_app_synthesis sk` compiles controlled 2-qubit gates to `CliffordTGate` words with 0 ancillas.
    3. **End-to-end TV compilation (`≤ 1 / (20 M^2)`):** combining abort `≤ 1 / (40 M^2)` with `N`-shot
       `adaptive_record_tv_telescope` gives TV `≤ 1 / (20 M^2)` (hence compiled list failure `≤ 1 / (5 M^2)`).
    4. **Clifford+T gate bound (`Õ(q^2 (M^2 S / ε + M n / ε^2))`):** aggregating per-shot `Õ(M)` indexed
       calls to `lem_projective_phase` across all `N` fresh shots and refinement levels.
    5. **Classical bit ops (`poly(n, M, S, 1/ε)`) and extra qubits (`M + O(S + log(M / ε))`).** -/
theorem lem_shared_qsvt_compile_of_engine {n M a S k_q : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) (fresh : FreshL2EngineSpec) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let N_shots : ℕ := max 1 ⌈(4 * 2 * 4096 * 18 ^ 4 : ℝ) * fresh.C_fresh * (q : ℝ) ^ 2 *
      (paperLog ((M : ℝ) / ε)) ^ 5⌉₊
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    -- (1) Total shot bound `∑ L_j * N_fresh_j ≤ N_shots` and Hoeffding abort probability `≤ 1 / (40 M^2)`
    (∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
        (fresh.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) ≤
      (N_shots : ℝ)) ∧
    (∀ (s : ℕ) (hs : 1 ≤ s) (c_μ C : ℝ), 0 ≤ c_μ → 4 * c_μ ^ 2 ≤ C → 256 ≤ C →
      (∀ (Ω : Type) [Fintype Ω] (μ : ProbDistribution Ω) (Abort : Fin N_shots → Fin M → Ω → Prop)
        [∀ t i, DecidablePred (Abort t i)],
        (∀ t i, probEvent μ (Abort t i) ≤ 1 / (40 * (M : ℝ) ^ 3 * (N_shots : ℝ))) →
        probEvent μ (fun ω => ∃ t : Fin N_shots, ∃ i : Fin M, Abort t i ω) ≤ 1 / (40 * (M : ℝ) ^ 2)) ∧
      (∀ (K_hist : ℕ) (a_c : Fin K_hist → ℝ) (u_k : Fin K_hist → ℝ) (y : Fin K_hist → Fin M → ℝ)
        (u_j c_a c_u : ℝ), 0 ≤ u_j → 0 ≤ c_a → 0 ≤ c_u →
        ∑ k : Fin K_hist, |a_c k| ≤ c_a * (s : ℝ) →
        (∀ k : Fin K_hist, a_c k ≠ 0 → 0 < u_k k ∧ u_j ≤ 2 * u_k k) →
        (∀ k i, (2 * u_k k * y k i) ^ 2 ≤ C * paperLog ((M * N_shots : ℕ) : ℝ) / (s : ℝ)) →
        u_j * Real.sqrt (s : ℝ) ≤ c_u →
        let v : Fin M → ℝ := fun i => 32 * u_j * ((∑ k : Fin K_hist, a_c k * y k i) - 1 / 4)
        (u_j / 2) * ∑ i : Fin M, (|v i| + 1) ≤
          ((M : ℝ) / 2) * (32 * c_a * c_u * Real.sqrt (C * paperLog ((M * N_shots : ℕ) : ℝ)) +
            8 * u_j ^ 2 + u_j))) ∧
    -- (2) Exact LCU block encoding of `H = (u/2) ∑_i ((v_i I + Z_i) ⊗ E_i)` & clean simulation (`lem:clean-sim`)
    (∀ (A d : Type) [Fintype A] [DecidableEq A] [Zero A] [Fintype d] [DecidableEq d]
      (u : ℝ) (_hu : 0 < u) (v : Fin M → ℝ) (E : Fin M → HermitianMat d ℂ)
      (U_E : Fin M → Matrix (A × d) (A × d) ℂ)
      (_hUE : ∀ i, U_E i ∈ Matrix.unitaryGroup (A × d) ℂ)
      (_hUE_zb : ∀ i, zeroBlock (U_E i) = (E i).mat),
      let _ : NeZero M := ⟨by omega⟩
      let t_scale : ℝ := (u / 2) * ∑ i : Fin M, (|v i| + 1)
      let H_mat : Matrix (QubitVec M × d) (QubitVec M × d) ℂ :=
        ∑ i : Fin M,
          ((((u / 2) * v i : ℝ) : ℂ) • (Matrix.of fun p q => if p.1 = q.1 then (E i).mat p.2 q.2 else 0) +
           ((u / 2 : ℝ) : ℂ) • (Matrix.of fun p q => probeZ M i p.1 q.1 * (E i).mat p.2 q.2))
      ∃ U_H : Matrix ((Fin (2 * M) × A) × (QubitVec M × d)) ((Fin (2 * M) × A) × (QubitVec M × d)) ℂ,
        IsBlockEncoding U_H H_mat t_scale 0) ∧
    -- (3) End-to-end TV bound `≤ 1 / (20 M^2)` via `adaptive_record_tv_telescope`
    (∀ (α Out : Type) [Fintype α] [Fintype Out] [DecidableEq Out] (p : ℕ)
      (K_real K_ideal : (k : Fin N_shots) → (Fin k.val → α) → ProbDistribution α)
      (ε_vec H_norm : Fin N_shots → ℝ) (D_out : Fin N_shots → ℕ),
      (∀ (k : Fin N_shots) (h : Fin k.val → α),
        tvDist (K_real k h) (K_ideal k h) ≤
          ε_vec k + (D_out k : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) + H_norm k * (2 : ℝ) ^ (-(p : ℝ))) →
      (∀ k : Fin N_shots,
        ε_vec k + (D_out k : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) + H_norm k * (2 : ℝ) ^ (-(p : ℝ)) ≤
          1 / (40 * (M : ℝ) ^ 2 * (N_shots : ℝ))) →
      ∀ (compiledLaw : ProbDistribution (Fin N_shots → α)),
        tvDist compiledLaw (pathLaw N_shots K_real) ≤ 1 / (40 * (M : ℝ) ^ 2) →
        ∀ (decide : (Fin N_shots → α) → Out),
          tvDist (probMap decide compiledLaw) (probMap decide (pathLaw N_shots K_ideal)) ≤
            1 / (20 * (M : ℝ) ^ 2)) ∧
    -- (4) Total Clifford+T gates `Õ(q^2 (M^2 S / ε + M n / ε^2))`
    ((∑ j : Fin J,
      let l := J - 1 - j.val
      let shots_j : ℝ := (peelingStages M k_q l : ℝ) *
        (fresh.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (peelingX M l : ℝ)) ^ 3)
      let callsPerShot : ℝ := (2 : ℝ) ^ (12 : ℕ) * (M : ℝ) * (peelingAExp M l : ℝ)
      shots_j * callsPerShot *
        ((projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk).cliffordTGates : ℝ)) ≤
      sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) * fresh.C_fresh * (q : ℝ) ^ 2 *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
        L_gate ^ (sk.polyDeg + 10)) ∧
    -- (5) Classical bit ops `poly(n, M, S, 1/ε)` and extra qubits `M + O(S + log(M / ε))`
    (sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) * fresh.C_fresh * (q : ℝ) ^ 2 *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 10) ≤
      sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (176 : ℕ) * fresh.C_fresh *
        (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε) ^ (sk.polyDeg + 15)) ∧
    (∀ j : Fin J,
      let l := J - 1 - j.val
      let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
      (M : ℝ) + (res.auxQubits : ℝ) + 20 * paperLog ((M : ℝ) / ε) ≤
        (M : ℝ) + 35000 * ((S : ℝ) + paperLog ((M : ℝ) / ε))) := by
  intro J q N_shots L_gate
  have hN1 : 1 ≤ N_shots := le_max_left _ _
  have hCf1 : 1 ≤ fresh.C_fresh := fresh.hC_fresh
  have hfs := (peeling_fresh_resource_bounds hM hε0 hε1 hMeps2 hkq hkq_le hCf1).2.2
  have hshots_le_N :
      ∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
        (fresh.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) ≤
      (N_shots : ℝ) := by
    refine hfs.trans ?_
    have hceil : (4 * 2 * 4096 * 18 ^ 4 : ℝ) * fresh.C_fresh * (q : ℝ) ^ 2 *
        (paperLog ((M : ℝ) / ε)) ^ 5 ≤
        (⌈(4 * 2 * 4096 * 18 ^ 4 : ℝ) * fresh.C_fresh * (q : ℝ) ^ 2 *
          (paperLog ((M : ℝ) / ε)) ^ 5⌉₊ : ℝ) := Nat.le_ceil _
    have hmax : (⌈(4 * 2 * 4096 * 18 ^ 4 : ℝ) * fresh.C_fresh * (q : ℝ) ^ 2 *
        (paperLog ((M : ℝ) / ε)) ^ 5⌉₊ : ℝ) ≤ (N_shots : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 _)
    exact hceil.trans hmax
  -- Compiled samplers at every level `j : Fin J` (state-independent!)
  let S_f : (j : Fin J) → CompiledLevelSampler (a := a) (S := S) (ε := ε) O sk k_q j.val (J - 1 - j.val) :=
    fun j => Classical.choice (compiled_peeling_level_sampler hM haS hS hε0 hε1 hMeps2 hkq hkq_le
      O hO U_O hU_O hU_zb sk j)
  -- Gate count aggregation (Part 4)
  have hL_ge1 : 1 ≤ L_gate := paperLog_ge_one _
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hbase_ge2 : (2 : ℝ) ≤ max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) := le_max_left _ _
  have hMeps_le_base : (M : ℝ) / ε ≤ max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) := by
    refine le_trans ?_ (le_max_right _ _)
    have hns : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hn1 hS1
    have h1 : (M : ℝ) ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := by
      calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
        _ ≤ (M : ℝ) * (((n + 1 : ℕ) : ℝ) * (S : ℝ)) := mul_le_mul_of_nonneg_left hns (by positivity)
        _ = (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := by ring
    exact div_le_div_of_nonneg_right h1 hε0.le
  have hPLM_le : paperLog (M : ℝ) ≤ L_gate := by
    unfold paperLog L_gate
    refine max_le_max_left 1 (Real.logb_le_logb_of_le one_lt_two (by linarith) ?_)
    exact ((le_div_iff₀ hε0).mpr (by nlinarith)).trans hMeps_le_base
  let a₀ : ℝ := ((12 + 3 * Nat.clog 2 M : ℕ) : ℝ)
  have ha0_bd := peelingAExp_paperLog_bounds hM 0
  have ha0_ge1 : 1 ≤ a₀ := ha0_bd.1
  have ha0_ub : a₀ ≤ 18 * L_gate := ha0_bd.2.1.trans (by linarith)
  have hgates :
      (∑ j : Fin J,
        (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          (fresh.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) *
          ((2 : ℝ) ^ (12 : ℕ) * (M : ℝ) * (peelingAExp M (J - 1 - j.val) : ℝ)) *
          ((projectivePhaseResources n M (peelingKExp M k_q j.val (J - 1 - j.val))
            (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ)) ≤
        sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) * fresh.C_fresh * (q : ℝ) ^ 2 *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          L_gate ^ (sk.polyDeg + 10) := by
    have hlog_j : ∀ j : Fin J,
        let l := J - 1 - j.val
        paperLog (max 2 ((M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
          (peelingX M l : ℝ) / ε)) ≤ 60 * L_gate := by
      intro j l
      have hpoly := peeling_polyK_bounds hM hε0 hε1 hMeps2 j.isLt hkq (kq_le_peelingAExp hkq_le l)
      set B := max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)
      have hB2 : 2 ≤ B := le_max_left _ _
      have harg_le : max 2 ((M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
          (peelingX M l : ℝ) / ε) ≤ B ^ (59 : ℕ) := by
        refine max_le (hB2.trans (le_self_pow₀ (by linarith) (by omega))) ?_
        have h1 : (M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
            (peelingX M l : ℝ) / ε =
            ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) * (peelingK M k_q j.val l : ℝ) *
            (peelingX M l : ℝ) := by ring
        rw [h1]
        have hmain : (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε ≤ B := le_max_right _ _
        have hK59 : (peelingK M k_q j.val l : ℝ) ≤ B ^ (29 : ℕ) :=
          hpoly.1.trans (pow_le_pow_left₀ (by positivity) hMeps_le_base 29)
        have hX59 : (peelingX M l : ℝ) ≤ B ^ (29 : ℕ) :=
          hpoly.2.trans (pow_le_pow_left₀ (by positivity) hMeps_le_base 29)
        calc ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) * (peelingK M k_q j.val l : ℝ) *
              (peelingX M l : ℝ)
            ≤ B * B ^ (29 : ℕ) * B ^ (29 : ℕ) :=
              mul_le_mul (mul_le_mul hmain hK59 (by positivity) (by positivity)) hX59
                (by positivity) (by positivity)
          _ = B ^ (59 : ℕ) := by ring
      have hlogB : Real.logb 2 (max 2 ((M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
          (peelingX M l : ℝ) / ε)) ≤ 59 * L_gate := by
        calc Real.logb 2 _
            ≤ Real.logb 2 (B ^ (59 : ℕ)) := Real.logb_le_logb_of_le one_lt_two (by positivity) harg_le
          _ = 59 * Real.logb 2 B := by rw [Real.logb_pow]; norm_num
          _ ≤ 59 * L_gate := mul_le_mul_of_nonneg_left (logb_two_le_paperLog B) (by norm_num)
      unfold paperLog; exact max_le (by linarith) (by linarith)
    set C_sk : ℝ := sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
      (60 * L_gate) ^ (sk.polyDeg + 3)
    have hCsk_nn : 0 ≤ C_sk := by dsimp only [C_sk]; have := sk.constC_pos; positivity
    have hkq1 : (1 : ℝ) ≤ (k_q : ℝ) := by exact_mod_cast hkq
    have hterm : ∀ j : Fin J,
        let l := J - 1 - j.val
        (peelingStages M k_q l : ℝ) *
          (fresh.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (peelingX M l : ℝ)) ^ 3) *
          ((2 : ℝ) ^ (12 : ℕ) * (M : ℝ) * (peelingAExp M l : ℝ)) *
          ((projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk).cliffordTGates : ℝ) ≤
        C_sk * (2 : ℝ) ^ (25 : ℕ) * 18504 * fresh.C_fresh * (q : ℝ) ^ 2 *
          (((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 7) +
           ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6)) := by
      intro j l
      have hgate := (S_f j).hgate
      have hL := (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le l)).2.2.1
      have hL2 : (peelingStages M k_q l : ℝ) ≤ 2 * (peelingAExp M l : ℝ) :=
        hL.trans (div_le_self (by positivity) hkq1)
      have hK_ub := (peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)).2.2
      have hPLX := (peelingAExp_paperLog_bounds hM l).2.2.2
      have ha_eq : (peelingAExp M l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.1
      have hK_le : (peelingK M k_q j.val l : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 := by
        have h1 : 18504 * (peelingAExp M l : ℝ) ^ 2 * (9 / 16 : ℝ) ^ l / (ε ^ 2 * (k_q : ℝ)) ≤
            18504 * (peelingAExp M l : ℝ) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_pos_of_pos hε0])
        have h2 : (peelingK M k_q j.val l : ℝ) ≤
            18504 * (peelingAExp M l : ℝ) ^ 2 * (9 / 16 : ℝ) ^ l / (ε ^ 2 * (k_q : ℝ)) := by
          simpa [l, J] using hK_ub
        simpa [ha_eq] using h2.trans h1
      have hsqrtK_le : Real.sqrt (peelingK M k_q j.val l : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε := by
        have h1 := Real.sqrt_le_sqrt hK_le
        have h916_sq : (9 / 16 : ℝ) ^ l = ((3 / 4 : ℝ) ^ l) ^ 2 := by
          rw [← pow_mul, mul_comm l 2, pow_mul]; norm_num
        have hsq_eq : 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 =
            18504 * ((a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) ^ 2 := by rw [h916_sq]; ring
        rw [hsq_eq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)] at h1
        have hrt : Real.sqrt 18504 ≤ 18504 := by
          calc Real.sqrt 18504 ≤ Real.sqrt (18504 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
            _ = 18504 := Real.sqrt_sq (by norm_num)
        have hrew : (18504 : ℝ) * ((a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) =
            18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε := by ring
        exact h1.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right hrt (by positivity)) hrew)
      have hres_le :
          ((projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk).cliffordTGates : ℝ) ≤
          C_sk * (18504 * ((n : ℝ) / ε ^ 2 * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 2) +
            (M : ℝ) * (S : ℝ) / ε * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ))))) := by
        have hpow_le := pow_le_pow_left₀ (paperLog_ge_one _ |>.trans' zero_le_one) (hlog_j j) (sk.polyDeg + 3)
        have hsk_nn : 0 ≤ sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg := by
          have := sk.constC_pos; positivity
        have h1 : ((projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk).cliffordTGates : ℝ) ≤
            C_sk * ((peelingK M k_q j.val l : ℝ) * (n : ℝ) +
              Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ)) := by
          refine hgate.trans ?_
          have hrew : sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
              ((peelingK M k_q j.val l : ℝ) * (n : ℝ) +
                Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ)) *
              (60 * L_gate) ^ (sk.polyDeg + 3) =
              C_sk * ((peelingK M k_q j.val l : ℝ) * (n : ℝ) +
                Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ)) := by
            dsimp only [C_sk]; ring
          rw [← hrew]
          exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ hCsk_nn)
        have ha1 : (peelingK M k_q j.val l : ℝ) * (n : ℝ) ≤
            18504 * ((n : ℝ) / ε ^ 2 * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 2)) := by
          have := mul_le_mul_of_nonneg_right hK_le (Nat.cast_nonneg n)
          linarith [show 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 * (n : ℝ) =
            18504 * ((n : ℝ) / ε ^ 2 * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 2)) by ring]
        have ha2 : Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ) ≤
            18504 * ((M : ℝ) * (S : ℝ) / ε * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)))) := by
          have := mul_le_mul_of_nonneg_right hsqrtK_le (by positivity : (0 : ℝ) ≤ (M : ℝ) * (S : ℝ))
          linarith [show 18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε * ((M : ℝ) * (S : ℝ)) =
            18504 * ((M : ℝ) * (S : ℝ) / ε * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)))) by ring,
            show Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ) =
            Real.sqrt (peelingK M k_q j.val l : ℝ) * ((M : ℝ) * (S : ℝ)) by ring]
        linarith
      rw [hPLX]
      have hpre : (peelingStages M k_q l : ℝ) *
          (fresh.C_fresh * (64 * (q : ℝ)) ^ 2 * (peelingAExp M l : ℝ) ^ 3) *
          ((2 : ℝ) ^ (12 : ℕ) * (M : ℝ) * (peelingAExp M l : ℝ)) ≤
          (2 : ℝ) ^ (25 : ℕ) * fresh.C_fresh * (q : ℝ) ^ 2 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 5 := by
        calc (peelingStages M k_q l : ℝ) *
              (fresh.C_fresh * (64 * (q : ℝ)) ^ 2 * (peelingAExp M l : ℝ) ^ 3) *
              ((2 : ℝ) ^ (12 : ℕ) * (M : ℝ) * (peelingAExp M l : ℝ))
            ≤ (2 * (peelingAExp M l : ℝ)) *
              (fresh.C_fresh * (64 * (q : ℝ)) ^ 2 * (peelingAExp M l : ℝ) ^ 3) *
              ((2 : ℝ) ^ (12 : ℕ) * (M : ℝ) * (peelingAExp M l : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL2 (by positivity)) (by positivity)
          _ = (2 : ℝ) ^ (25 : ℕ) * fresh.C_fresh * (q : ℝ) ^ 2 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 5 := by
              rw [ha_eq]; norm_num; ring
      calc _ ≤ ((2 : ℝ) ^ (25 : ℕ) * fresh.C_fresh * (q : ℝ) ^ 2 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 5) *
              (C_sk * (18504 * ((n : ℝ) / ε ^ 2 * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 2) +
                (M : ℝ) * (S : ℝ) / ε * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)))))) :=
            mul_le_mul hpre hres_le (by positivity) (by positivity)
        _ = C_sk * (2 : ℝ) ^ (25 : ℕ) * 18504 * fresh.C_fresh * (q : ℝ) ^ 2 *
              (((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 7) +
               ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6)) := by ring
    have hsum7 := (geom_poly_sum_bound (d := 7) (by omega) ha0_ge1 J).2.2.2
    have hsum6 := (geom_poly_sum_bound (d := 6) (by omega) ha0_ge1 J).2.1
    have ha7 : a₀ ^ 7 ≤ (18 * L_gate) ^ 7 := pow_le_pow_left₀ (by positivity) ha0_ub 7
    have ha6 : 20 * (40 : ℝ) ^ 6 * a₀ ^ 6 ≤ 20 * (40 : ℝ) ^ 7 * (18 * L_gate) ^ 7 := by
      have h40 : (40 : ℝ) ^ 6 ≤ (40 : ℝ) ^ 7 := pow_le_pow_right₀ (by norm_num) (by omega)
      have ha67 : a₀ ^ 6 ≤ (18 * L_gate) ^ 7 :=
        (pow_le_pow_left₀ (by positivity) ha0_ub 6).trans
          (pow_le_pow_right₀ (by linarith) (by omega))
      nlinarith [show (0 : ℝ) ≤ 20 * (40 : ℝ) ^ 6 by positivity,
        show (0 : ℝ) ≤ (18 * L_gate) ^ 7 by positivity]
    have hsum_le :
        (∑ j : Fin J,
          (peelingStages M k_q (J - 1 - j.val) : ℝ) *
            (fresh.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) *
            ((2 : ℝ) ^ (12 : ℕ) * (M : ℝ) * (peelingAExp M (J - 1 - j.val) : ℝ)) *
            ((projectivePhaseResources n M (peelingKExp M k_q j.val (J - 1 - j.val))
              (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ)) ≤
        C_sk * (2 : ℝ) ^ (25 : ℕ) * 18504 * (20 * (40 : ℝ) ^ 7 * (18 * L_gate) ^ 7) *
          fresh.C_fresh * (q : ℝ) ^ 2 *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) := by
      calc ∑ j : Fin J, _
          ≤ ∑ j : Fin J, (C_sk * (2 : ℝ) ^ (25 : ℕ) * 18504 * fresh.C_fresh * (q : ℝ) ^ 2 *
              (((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ (J - 1 - j.val) *
                  (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 7) +
               ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ (J - 1 - j.val) *
                  (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 6))) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = C_sk * (2 : ℝ) ^ (25 : ℕ) * 18504 * fresh.C_fresh * (q : ℝ) ^ 2 *
              (((M : ℝ) * (n : ℝ) / ε ^ 2) *
                (∑ l ∈ Finset.range J, (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 7) +
               ((M : ℝ) ^ 2 * (S : ℝ) / ε) *
                (∑ l ∈ Finset.range J, (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              sum_fin_rev_eq_range' J (fun l => (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 7),
              sum_fin_rev_eq_range' J (fun l => (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6)]
        _ ≤ C_sk * (2 : ℝ) ^ (25 : ℕ) * 18504 * fresh.C_fresh * (q : ℝ) ^ 2 *
              (((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 7 * (18 * L_gate) ^ 7) +
               ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 7 * (18 * L_gate) ^ 7)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
            · exact mul_le_mul_of_nonneg_left (hsum7.trans (mul_le_mul_of_nonneg_left ha7 (by positivity)))
                (by positivity)
            · exact mul_le_mul_of_nonneg_left (hsum6.trans ha6) (by positivity)
        _ = C_sk * (2 : ℝ) ^ (25 : ℕ) * 18504 * (20 * (40 : ℝ) ^ 7 * (18 * L_gate) ^ 7) *
              fresh.C_fresh * (q : ℝ) ^ 2 *
              ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) := by ring
    refine hsum_le.trans ?_
    have hcoeff :
        C_sk * (2 : ℝ) ^ (25 : ℕ) * 18504 * (20 * (40 : ℝ) ^ 7 * (18 * L_gate) ^ 7) ≤
        sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) * L_gate ^ (sk.polyDeg + 10) := by
      dsimp only [C_sk]
      have hrew_l : sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
          (60 * L_gate) ^ (sk.polyDeg + 3) * (2 : ℝ) ^ (25 : ℕ) * 18504 *
          (20 * (40 : ℝ) ^ 7 * (18 * L_gate) ^ 7) =
          sk.constC * (8400 : ℝ) ^ sk.polyDeg *
          (22000000 * (60 : ℝ) ^ 3 * (2 : ℝ) ^ (25 : ℕ) * 18504 * 20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7) *
          L_gate ^ (sk.polyDeg + 10) := by
        rw [mul_pow, mul_pow, pow_add (60 : ℝ) sk.polyDeg 3]
        have h8400 : (4 : ℝ) ^ sk.polyDeg * (35 : ℝ) ^ sk.polyDeg * (60 : ℝ) ^ sk.polyDeg =
            (8400 : ℝ) ^ sk.polyDeg := by
          rw [← mul_pow, ← mul_pow]; norm_num
        have hL10 : L_gate ^ (sk.polyDeg + 3) * L_gate ^ 7 = L_gate ^ (sk.polyDeg + 10) := by
          rw [← pow_add]
        calc sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
              ((60 : ℝ) ^ sk.polyDeg * (60 : ℝ) ^ 3 * L_gate ^ (sk.polyDeg + 3)) *
              (2 : ℝ) ^ (25 : ℕ) * 18504 * (20 * (40 : ℝ) ^ 7 * ((18 : ℝ) ^ 7 * L_gate ^ 7))
            = sk.constC * ((4 : ℝ) ^ sk.polyDeg * (35 : ℝ) ^ sk.polyDeg * (60 : ℝ) ^ sk.polyDeg) *
              (22000000 * (60 : ℝ) ^ 3 * (2 : ℝ) ^ (25 : ℕ) * 18504 * 20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7) *
              (L_gate ^ (sk.polyDeg + 3) * L_gate ^ 7) := by ring
          _ = sk.constC * (8400 : ℝ) ^ sk.polyDeg *
              (22000000 * (60 : ℝ) ^ 3 * (2 : ℝ) ^ (25 : ℕ) * 18504 * 20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7) *
              L_gate ^ (sk.polyDeg + 10) := by rw [h8400, hL10]
      rw [hrew_l]
      have hnum : (22000000 * (60 : ℝ) ^ 3 * (2 : ℝ) ^ (25 : ℕ) * 18504 * 20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7 : ℝ) ≤
          (2 : ℝ) ^ (160 : ℕ) := by norm_num
      have hsk_pos := sk.constC_pos
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity)
    calc _ ≤ (sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) * L_gate ^ (sk.polyDeg + 10)) *
          (fresh.C_fresh * (q : ℝ) ^ 2 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2)) := by
          have hrew : C_sk * (2 : ℝ) ^ (25 : ℕ) * 18504 * (20 * (40 : ℝ) ^ 7 * (18 * L_gate) ^ 7) *
              fresh.C_fresh * (q : ℝ) ^ 2 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) =
              (C_sk * (2 : ℝ) ^ (25 : ℕ) * 18504 * (20 * (40 : ℝ) ^ 7 * (18 * L_gate) ^ 7)) *
              (fresh.C_fresh * (q : ℝ) ^ 2 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2)) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) * fresh.C_fresh * (q : ℝ) ^ 2 *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 10) := by ring
  -- Polynomial bound (Part 5a)
  have hpoly_bound :
      sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) * fresh.C_fresh * (q : ℝ) ^ 2 *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 10) ≤
      sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (176 : ℕ) * fresh.C_fresh *
        (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε) ^ (sk.polyDeg + 15) := by
    set P : ℝ := ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε
    have hP_ge2 : 2 ≤ P := by
      have h1 : (M : ℝ) / ε ≤ P := by
        dsimp only [P]
        have hns : (1 : ℝ) ≤ ((n : ℝ) + 1) * (S : ℝ) := one_le_mul_of_one_le_of_one_le (by linarith) hS1
        have hm : (M : ℝ) ≤ ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) := by nlinarith
        exact div_le_div_of_nonneg_right hm hε0.le
      linarith
    have hq_le : (q : ℝ) ≤ 2 * P := by
      have hqnat : q ≤ 2 * M := by dsimp only [q]; omega
      have hqR : (q : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hqnat
      have hMP : (M : ℝ) ≤ P := by
        have h1 : (M : ℝ) ≤ (M : ℝ) / ε := (le_div_iff₀ hε0).mpr (by nlinarith)
        have hns : (1 : ℝ) ≤ ((n : ℝ) + 1) * (S : ℝ) := one_le_mul_of_one_le_of_one_le (by linarith) hS1
        have h2 : (M : ℝ) / ε ≤ P := div_le_div_of_nonneg_right (by nlinarith) hε0.le
        linarith
      linarith
    have hL_le : L_gate ≤ 2 * P := by
      have hP_eq : max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) = P := by
        have hrew : (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε = P := by
          dsimp only [P]; push_cast; ring
        rw [hrew]; exact max_eq_right hP_ge2
      unfold L_gate; rw [hP_eq]
      have hlog := logb_two_le_two_mul (by linarith : (1 : ℝ) ≤ P)
      unfold paperLog; exact max_le (by linarith) hlog
    have hM_le_P : (M : ℝ) ≤ P := by
      have h1 : (M : ℝ) ≤ (M : ℝ) / ε := (le_div_iff₀ hε0).mpr (by nlinarith)
      have hns : (1 : ℝ) ≤ ((n : ℝ) + 1) * (S : ℝ) := one_le_mul_of_one_le_of_one_le (by linarith) hS1
      have h2 : (M : ℝ) / ε ≤ P := div_le_div_of_nonneg_right (by nlinarith) hε0.le
      linarith
    have h1eps_le_P : 1 / ε ≤ P := by
      have hns : (1 : ℝ) ≤ ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) := by
        have := one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) hM1
        nlinarith
      exact div_le_div_of_nonneg_right hns hε0.le
    have hsum_le : (M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2 ≤ 2 * P ^ 3 := by
      have h1 : (M : ℝ) ^ 2 * (S : ℝ) / ε ≤ P ^ 2 := by
        have h1a : (M : ℝ) * (S : ℝ) / ε ≤ P := by
          dsimp only [P]; apply div_le_div_of_nonneg_right _ hε0.le
          have hn1' : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
          have hMS_nn : (0 : ℝ) ≤ (M : ℝ) * (S : ℝ) := by positivity
          nlinarith
        calc (M : ℝ) ^ 2 * (S : ℝ) / ε = (M : ℝ) * ((M : ℝ) * (S : ℝ) / ε) := by ring
          _ ≤ P * P := mul_le_mul hM_le_P h1a (by positivity) (by positivity)
          _ = P ^ 2 := by ring
      have h2 : (M : ℝ) * (n : ℝ) / ε ^ 2 ≤ P ^ 2 := by
        have h2a : (M : ℝ) * (n : ℝ) / ε ≤ P := by
          dsimp only [P]; apply div_le_div_of_nonneg_right _ hε0.le
          have hMS : (M : ℝ) * (n : ℝ) ≤ ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) := by
            have hnM : (M : ℝ) * (n : ℝ) ≤ ((n : ℝ) + 1) * (M : ℝ) := by nlinarith
            exact hnM.trans (le_mul_of_one_le_right (by positivity) hS1)
          exact hMS
        calc (M : ℝ) * (n : ℝ) / ε ^ 2 = ((M : ℝ) * (n : ℝ) / ε) * (1 / ε) := by ring
          _ ≤ P * P := mul_le_mul h2a h1eps_le_P (by positivity) (by positivity)
          _ = P ^ 2 := by ring
      have hP23 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    have hsk_pos := sk.constC_pos
    have hq2 : (q : ℝ) ^ 2 ≤ 4 * P ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hq_le 2; linarith
    have hLpow : L_gate ^ (sk.polyDeg + 10) ≤ (2 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (10 : ℕ) * P ^ (sk.polyDeg + 10) := by
      calc L_gate ^ (sk.polyDeg + 10)
          ≤ (2 * P) ^ (sk.polyDeg + 10) := pow_le_pow_left₀ (by positivity) hL_le _
        _ = (2 : ℝ) ^ (sk.polyDeg + 10) * P ^ (sk.polyDeg + 10) := mul_pow _ _ _
        _ = (2 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (10 : ℕ) * P ^ (sk.polyDeg + 10) := by rw [pow_add]
    have h16800 : (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ sk.polyDeg = (16800 : ℝ) ^ sk.polyDeg := by
      rw [← mul_pow]; norm_num
    calc sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) * fresh.C_fresh * (q : ℝ) ^ 2 *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 10)
        ≤ sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) * fresh.C_fresh * (4 * P ^ 2) *
          (2 * P ^ 3) * ((2 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (10 : ℕ) * P ^ (sk.polyDeg + 10)) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hq2 (by positivity))
            hsum_le (by positivity) (by positivity)) hLpow (by positivity) (by positivity)
      _ = sk.constC * ((8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ sk.polyDeg) *
          ((2 : ℝ) ^ (160 : ℕ) * 4 * 2 * (2 : ℝ) ^ (10 : ℕ)) * fresh.C_fresh *
          (P ^ 2 * P ^ 3 * P ^ (sk.polyDeg + 10)) := by ring
      _ ≤ sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (176 : ℕ) * fresh.C_fresh *
          P ^ (sk.polyDeg + 15) := by
          rw [h16800]
          have hP15 : P ^ 2 * P ^ 3 * P ^ (sk.polyDeg + 10) = P ^ (sk.polyDeg + 15) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [hP15]
          have h2num : (2 : ℝ) ^ (160 : ℕ) * 4 * 2 * (2 : ℝ) ^ (10 : ℕ) ≤ (2 : ℝ) ^ (176 : ℕ) := by norm_num
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2num (by positivity)) (by positivity)) (by positivity)
  refine ⟨hshots_le_N, ?_, ?_, ?_, hgates, hpoly_bound, ?_⟩
  · intro s hs c_μ C hcμ hC1 hC2
    have hhb := hoeffding_abort_threshold_bound hM hN1 hs hcμ hC1 hC2
    refine ⟨fun Ω _ μ Abort _ hAb => hhb.2.1 μ Abort hAb,
      fun K_hist a_c u_k y u_j c_a c_u huj hca hcu ha hu hno hus =>
        (hhb.2.2 a_c u_k y huj hca hcu ha hu hno hus).2⟩
  · intro A d _ _ _ _ _ u hu v E U_E hUE hUE_zb
    let _ : NeZero M := ⟨by omega⟩
    exact lcu_shared_qsvt_blockEncoding (by omega : 0 < M) hu v E U_E hUE hUE_zb
  · intro α Out _ _ _ p K_real K_ideal ε_vec H_norm D_out hstep hbudget compiledLaw habort_tv decide
    exact (compiled_run_tv_bound hM hN1 K_real K_ideal ε_vec H_norm D_out hstep hbudget
      compiledLaw habort_tv decide).2
  · intro j l res
    have haux := (S_f j).haux
    have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    have hPL0 : 0 ≤ paperLog ((M : ℝ) / ε) := (paperLog_ge_one _).trans' zero_le_one
    dsimp only [res, l, J] at haux ⊢
    linarith

end SharedQSVTCompile

/-! ## Section 5: Theorem H.8 — Space-Optimal Filtered Probes (`thm:probe-space`, `app_space.tex:1-82`) -/

section ProbeSpace

/-- Binomial-choose derivative identity: `(r + 1) * C(H, r + 1) = H * C(H - 1, r)` for `1 ≤ H`. -/
private lemma choose_mul_succ_eq {H : ℕ} (hH : 1 ≤ H) (r : ℕ) :
    (Nat.choose H (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) = (H : ℝ) * (Nat.choose (H - 1) r : ℝ) := by
  have haux : ∀ n k, (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) := by
    intro n
    induction n with
    | zero =>
        intro k
        cases k with
        | zero => simp
        | succ k => simp [Nat.choose_eq_zero_of_lt]
    | succ n ih =>
        intro k
        cases k with
        | zero => simp
        | succ k =>
            have h1 := ih k
            have h2 := ih (k + 1)
            have h3 : Nat.choose n k + Nat.choose n (k + 1) = Nat.choose (n + 1) (k + 1) :=
              (Nat.choose_succ_succ n k).symm
            rw [Nat.choose_succ_succ (n + 1) (k + 1), Nat.choose_succ_succ n k]
            calc (n + 1 + 1) * (Nat.choose n k + Nat.choose n (k + 1))
                = (n + 1) * Nat.choose n k + (n + 1) * Nat.choose n (k + 1) +
                    (Nat.choose n k + Nat.choose n (k + 1)) := by ring
              _ = Nat.choose (n + 1) (k + 1) * (k + 1) +
                    Nat.choose (n + 1) (k + 1 + 1) * (k + 1 + 1) +
                    Nat.choose (n + 1) (k + 1) := by rw [h1, h2, h3]
              _ = (Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1 + 1)) * (k + 1 + 1) := by ring
  have hnat : (H - 1 + 1) * Nat.choose (H - 1) r = Nat.choose (H - 1 + 1) (r + 1) * (r + 1) :=
    haux (H - 1) r
  have hsub : H - 1 + 1 = H := by omega
  rw [hsub] at hnat
  have hcast : ((H * Nat.choose (H - 1) r : ℕ) : ℝ) = ((Nat.choose H (r + 1) * (r + 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast ⊢
  linarith

/-- Complementary binomial-choose identity: `(H - r) * C(H, r) = H * C(H - 1, r)` for `r < H`. -/
private lemma choose_mul_sub_eq {H r : ℕ} (hr : r < H) :
    (Nat.choose H r : ℝ) * ((H - r : ℕ) : ℝ) = (H : ℝ) * (Nat.choose (H - 1) r : ℝ) := by
  have h1 := Nat.choose_succ_right_eq H r
  have h2 := choose_mul_succ_eq (show 1 ≤ H by omega) r
  have h1R : ((Nat.choose H r * (H - r) : ℕ) : ℝ) = ((Nat.choose H (r + 1) * (r + 1) : ℕ) : ℝ) := by
    exact_mod_cast h1.symm
  push_cast at h1R h2 ⊢
  linarith

/-- **Exact Beta-Binomial CDF identity (`app_space.tex:45-46`):**
    For `1 ≤ k ≤ H` and any `p ∈ [0, 1]`,
    `∫ u in p..1, orderStatBetaDensity H k u = ∑ r ∈ range k, C(H, r) * p^r * (1 - p)^(H - r)`.
    Instantiated at `p = 1/256`, `H = 4096 (1 + k_q)`, `k = 1 + H / 1024`, this equals
    `Pr[Bin(H, 1/256) ≤ H / 1024] ≤ 1 / (512 * 2^k_q)` from `pilot_order_statistic_beta_inv`. -/
theorem beta_tail_eq_binom_cdf {H k : ℕ} (hk1 : 1 ≤ k) (hkH : k ≤ H) (p : ℝ) :
    ∫ u in p..1, orderStatBetaDensity H k u =
      ∑ r ∈ Finset.range k, (Nat.choose H r : ℝ) * p ^ r * (1 - p) ^ (H - r) := by
  let F : ℝ → ℝ := fun u =>
    ∑ r ∈ Finset.range k, (Nat.choose H r : ℝ) * u ^ r * (1 - u) ^ (H - r)
  let t : ℕ → ℝ → ℝ := fun r u =>
    if r = 0 then 0 else (H : ℝ) * (Nat.choose (H - 1) (r - 1) : ℝ) * u ^ (r - 1) * (1 - u) ^ (H - r)
  have hderiv_term : ∀ (r : ℕ), r ∈ Finset.range k → ∀ u : ℝ,
      HasDerivAt (fun x : ℝ => (Nat.choose H r : ℝ) * x ^ r * (1 - x) ^ (H - r))
        (t r u - t (r + 1) u) u := by
    intro r hr u
    have hrk : r < k := Finset.mem_range.mp hr
    have hrH : r < H := lt_of_lt_of_le hrk hkH
    have hd1 : HasDerivAt (fun x : ℝ => (Nat.choose H r : ℝ) * x ^ r)
        ((Nat.choose H r : ℝ) * ((r : ℝ) * u ^ (r - 1))) u := by
      have hp := hasDerivAt_pow r u
      exact hp.const_mul (Nat.choose H r : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (H - r))
        (((H - r : ℕ) : ℝ) * (1 - u) ^ (H - r - 1) * (-1)) u := by
      have h1mx : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      simpa [Function.comp_def] using (hasDerivAt_pow (H - r) (1 - u)).comp u h1mx
    have hprod := hd1.mul hd2
    convert hprod using 1
    have hterm2 : (Nat.choose H r : ℝ) * u ^ r * (((H - r : ℕ) : ℝ) * (1 - u) ^ (H - r - 1) * (-1)) =
        -t (r + 1) u := by
      have hc := choose_mul_sub_eq hrH
      dsimp only [t]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hsub : H - (r + 1) = H - r - 1 := by omega
      rw [hsub]
      calc (Nat.choose H r : ℝ) * u ^ r * (((H - r : ℕ) : ℝ) * (1 - u) ^ (H - r - 1) * -1)
          = -(((Nat.choose H r : ℝ) * ((H - r : ℕ) : ℝ)) * u ^ r * (1 - u) ^ (H - r - 1)) := by ring
        _ = -((H : ℝ) * (Nat.choose (H - 1) r : ℝ) * u ^ r * (1 - u) ^ (H - r - 1)) := by rw [hc]
    have hterm1 : (Nat.choose H r : ℝ) * ((r : ℝ) * u ^ (r - 1)) * (1 - u) ^ (H - r) = t r u := by
      cases r with
      | zero => simp [t]
      | succ r' =>
          have hc := choose_mul_succ_eq (show 1 ≤ H by omega) r'
          dsimp only [t]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          calc (Nat.choose H (r' + 1) : ℝ) * (((r' + 1 : ℕ) : ℝ) * u ^ r') * (1 - u) ^ (H - (r' + 1))
              = ((Nat.choose H (r' + 1) : ℝ) * ((r' + 1 : ℕ) : ℝ)) * u ^ r' * (1 - u) ^ (H - (r' + 1)) := by ring
            _ = (H : ℝ) * (Nat.choose (H - 1) r' : ℝ) * u ^ r' * (1 - u) ^ (H - (r' + 1)) := by rw [hc]
    linarith
  have hderivF : ∀ u : ℝ, HasDerivAt F (-orderStatBetaDensity H k u) u := by
    intro u
    have hsum := HasDerivAt.fun_sum (u := Finset.range k) fun r hr => hderiv_term r hr u
    have htele : ∑ r ∈ Finset.range k, (t r u - t (r + 1) u) = -orderStatBetaDensity H k u := by
      have h1 := Finset.sum_range_sub' (fun r => t r u) k
      have h0 : t 0 u = 0 := by simp [t]
      have hk_ne : k ≠ 0 := by omega
      have htk : t k u = orderStatBetaDensity H k u := by
        dsimp only [t, orderStatBetaDensity]; simp [hk_ne]
      linarith
    rwa [htele] at hsum
  have hcont : Continuous (fun u : ℝ => -orderStatBetaDensity H k u) := by
    unfold orderStatBetaDensity; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := p) (b := 1)
    (fun u _ => hderivF u) (hcont.intervalIntegrable p 1)
  have hF1 : F 1 = 0 := by
    dsimp only [F]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrH : r < H := lt_of_lt_of_le (Finset.mem_range.mp hr) hkH
    have hpos : 0 < H - r := by omega
    rw [sub_self, zero_pow hpos.ne', mul_zero]
  rw [intervalIntegral.integral_neg, hF1, zero_sub] at hftc
  linarith

/-- Connecting `beta_tail_eq_binom_cdf` at `p = 1/256` directly to `pilot_order_statistic_beta_inv`
    gives `∫ u in (1 / 256 : ℝ)..1, orderStatBetaDensity H k u ≤ 1 / (512 * 2^k_q)`. -/
theorem pilot_beta_tail_le {k_q : ℕ} (hkq : 1 ≤ k_q) :
    let H : ℕ := 4096 * (1 + k_q)
    let k : ℕ := 1 + H / 1024
    ∫ u in (1 / 256 : ℝ)..1, orderStatBetaDensity H k u ≤ 1 / (512 * ((2 ^ k_q : ℕ) : ℝ)) := by
  intro H k
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have hkH : k ≤ H := by dsimp only [k, H]; omega
  rw [beta_tail_eq_binom_cdf hk1 hkH (1 / 256 : ℝ)]
  have hpil := (pilot_order_statistic_beta_inv hkq).2.2.2.1
  let ber : ProbDistribution Bool := ProbDistribution.mk'
    (fun b => if b then (1 / 256 : ℝ) else 255 / 256)
    (fun b => by cases b <;> norm_num)
    (by simp; norm_num)
  -- Partition `Fin H → Bool` by Hamming weight `r ∈ Finset.range k`
  let wt : (Fin H → Bool) → ℕ := fun x => (Finset.univ.filter (fun t : Fin H => x t = true)).card
  have hsum_eq :
      ∑ r ∈ Finset.range k, (Nat.choose H r : ℝ) * (1 / 256 : ℝ) ^ r * (1 - 1 / 256 : ℝ) ^ (H - r) =
      probEvent (probProdPi (fun _ : Fin H => ber))
        (fun x => ∑ t : Fin H, (if x t then (1 : ℝ) else 0) ≤ ((H / 1024 : ℕ) : ℝ)) := by
    have hwt_val : ∀ x : Fin H → Bool,
        ∑ t : Fin H, (if x t then (1 : ℝ) else 0) = (wt x : ℝ) := by
      intro x
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hprob_x : ∀ x : Fin H → Bool,
        (probProdPi (fun _ : Fin H => ber) x : ℝ) =
        (1 / 256 : ℝ) ^ (wt x) * (1 - 1 / 256 : ℝ) ^ (H - wt x) := by
      intro x
      rw [probProdPi_apply]
      have hsplit := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin H)))
        (p := fun t => x t = true) (f := fun t => (ber (x t) : ℝ))
      rw [← hsplit]
      have h1 : ∏ t ∈ Finset.univ.filter (fun t : Fin H => x t = true), (ber (x t) : ℝ) =
          (1 / 256 : ℝ) ^ (wt x) := by
        calc ∏ t ∈ Finset.univ.filter (fun t : Fin H => x t = true), (ber (x t) : ℝ)
            = ∏ _t ∈ Finset.univ.filter (fun t : Fin H => x t = true), (1 / 256 : ℝ) := by
              refine Finset.prod_congr rfl fun t ht => ?_
              have hxt := (Finset.mem_filter.mp ht).2
              change (if x t then (1 / 256 : ℝ) else 255 / 256) = 1 / 256
              simp [hxt]
          _ = (1 / 256 : ℝ) ^ (wt x) := by rw [Finset.prod_const]
      have h2 : ∏ t ∈ Finset.univ.filter (fun t : Fin H => ¬ x t = true), (ber (x t) : ℝ) =
          (1 - 1 / 256 : ℝ) ^ (H - wt x) := by
        have hcard : (Finset.univ.filter (fun t : Fin H => ¬ x t = true)).card = H - wt x := by
          have hdisj : Disjoint (Finset.univ.filter fun t : Fin H => x t = true)
              (Finset.univ.filter fun t : Fin H => ¬ x t = true) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
          have hunion : (Finset.univ.filter fun t : Fin H => x t = true) ∪
              (Finset.univ.filter fun t : Fin H => ¬ x t = true) = Finset.univ := by
            ext t; simp
          have hadd := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_univ, Fintype.card_fin] at hadd
          dsimp only [wt]; omega
        calc ∏ t ∈ Finset.univ.filter (fun t : Fin H => ¬ x t = true), (ber (x t) : ℝ)
            = ∏ _t ∈ Finset.univ.filter (fun t : Fin H => ¬ x t = true), (1 - 1 / 256 : ℝ) := by
              refine Finset.prod_congr rfl fun t ht => ?_
              have hxt := (Finset.mem_filter.mp ht).2
              have hxf : x t = false := by cases h : x t <;> simp_all
              change (if x t then (1 / 256 : ℝ) else 255 / 256) = 1 - 1 / 256
              simp [hxf]; norm_num
          _ = (1 - 1 / 256 : ℝ) ^ (H - wt x) := by rw [Finset.prod_const, hcard]
      rw [h1, h2]
    have hcard_wt : ∀ r : ℕ, (Finset.univ.filter (fun x : Fin H → Bool => wt x = r)).card = Nat.choose H r := by
      intro r
      have hbij : (Finset.univ.filter (fun x : Fin H → Bool => wt x = r)).card =
          (Finset.powersetCard r (Finset.univ : Finset (Fin H))).card := by
        refine Finset.card_bij (fun x _ => Finset.univ.filter (fun t : Fin H => x t = true)) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hx⟩
        · intro x₁ _ x₂ _ hEq
          funext t
          have hmem : t ∈ Finset.univ.filter (fun s : Fin H => x₁ s = true) ↔
              t ∈ Finset.univ.filter (fun s : Fin H => x₂ s = true) := by rw [hEq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          cases h1 : x₁ t <;> cases h2 : x₂ t <;> simp_all
        · intro S hS
          rcases Finset.mem_powersetCard.mp hS with ⟨_, hSc⟩
          refine ⟨fun t => decide (t ∈ S), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, wt, decide_eq_true_eq]
            convert hSc using 2; ext t; simp
          · ext t; simp
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    unfold probEvent
    have hpart : Finset.univ.filter (fun x : Fin H → Bool =>
          ∑ t : Fin H, (if x t then (1 : ℝ) else 0) ≤ ((H / 1024 : ℕ) : ℝ)) =
        (Finset.range k).biUnion (fun r => Finset.univ.filter (fun x : Fin H → Bool => wt x = r)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
        hwt_val]
      constructor
      · intro hle
        have hnat : wt x ≤ H / 1024 := by exact_mod_cast hle
        exact ⟨wt x, by dsimp only [k]; omega, rfl⟩
      · rintro ⟨r, hr, hEq⟩
        rw [hEq]; exact_mod_cast (show r ≤ H / 1024 by dsimp only [k] at hr; omega)
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      calc (Nat.choose H r : ℝ) * (1 / 256 : ℝ) ^ r * (1 - 1 / 256 : ℝ) ^ (H - r)
          = ((Finset.univ.filter (fun x : Fin H → Bool => wt x = r)).card : ℝ) *
              ((1 / 256 : ℝ) ^ r * (1 - 1 / 256 : ℝ) ^ (H - r)) := by rw [hcard_wt r]; ring
        _ = ∑ _x ∈ Finset.univ.filter (fun x : Fin H → Bool => wt x = r),
              ((1 / 256 : ℝ) ^ r * (1 - 1 / 256 : ℝ) ^ (H - r)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ x ∈ Finset.univ.filter (fun x : Fin H → Bool => wt x = r),
              (probProdPi (fun _ : Fin H => ber) x : ℝ) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hxr := (Finset.mem_filter.mp hx).2
              rw [hprob_x x, hxr]
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  rw [hsum_eq]
  exact hpil

/-- Survival failure probability by step `j`: `survFail P ω X j = 1 - Tr(ω (1 - P)^{2j})` for `j < X`
    and `1` for `j ≥ X` (`app_space.tex:34`). -/
def survFail {d : Type} [Fintype d] [DecidableEq d]
    (P : HermitianMat d ℂ) (ω : MState d) (X j : ℕ) : ℝ :=
  if j < X then 1 - ω.exp_val (hermPow (1 - P) (2 * j)) else 1

private lemma hermPow_one_sub_props {d : Type} [Fintype d] [DecidableEq d]
    (P : HermitianMat d ℂ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) :
    (∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → hermPow (1 - P) m₂ ≤ hermPow (1 - P) m₁) ∧
    (∀ m : ℕ, 0 ≤ hermPow (1 - P) m) := by
  have hP_eig : ∀ e : d, 0 ≤ P.H.eigenvalues e ∧ P.H.eigenvalues e ≤ 1 := fun e =>
    ⟨(HermitianMat.zero_le_iff.mp hP0).eigenvalues_nonneg e,
     HermitianMat.le_smul_one_imp_eigenvalues_le P 1 (by simpa using hP1) e⟩
  let U : Matrix d d ℂ := P.H.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp P.H.eigenvectorUnitary.2
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp P.H.eigenvectorUnitary.2
  have hP_eq : P.mat = U * Matrix.diagonal (fun e => (P.H.eigenvalues e : ℂ)) * Uᴴ := by
    have h1 := P.H.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h1
    simpa [U, Function.comp_def] using h1
  have hC_eq : (1 - P).mat = U * Matrix.diagonal (fun e => ((1 - P.H.eigenvalues e : ℝ) : ℂ)) * Uᴴ := by
    have h1 : (1 : Matrix d d ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
    rw [HermitianMat.mat_sub, HermitianMat.mat_one]
    calc (1 : Matrix d d ℂ) - P.mat
        = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ -
          U * Matrix.diagonal (fun e => (P.H.eigenvalues e : ℂ)) * Uᴴ := congrArg₂ (· - ·) h1 hP_eq
      _ = U * Matrix.diagonal (fun e => ((1 - P.H.eigenvalues e : ℝ) : ℂ)) * Uᴴ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
          congr 2; ext e; simp
  have hC_pow : ∀ m : ℕ, (hermPow (1 - P) m).mat =
      U * Matrix.diagonal (fun e => (((1 - P.H.eigenvalues e) ^ m : ℝ) : ℂ)) * Uᴴ := by
    intro m
    induction m with
    | zero =>
        change (1 - P).mat ^ 0 = _
        rw [pow_zero]; simp [Matrix.diagonal_one, hUU]
    | succ m ih =>
        change (1 - P).mat ^ (m + 1) = _
        rw [pow_succ]
        calc (1 - P).mat ^ m * (1 - P).mat
            = (U * Matrix.diagonal (fun e => (((1 - P.H.eigenvalues e) ^ m : ℝ) : ℂ)) * Uᴴ) *
              (U * Matrix.diagonal (fun e => ((1 - P.H.eigenvalues e : ℝ) : ℂ)) * Uᴴ) :=
              congrArg₂ (· * ·) ih hC_eq
          _ = U * (Matrix.diagonal (fun e => (((1 - P.H.eigenvalues e) ^ m : ℝ) : ℂ)) *
              (Uᴴ * U) * Matrix.diagonal (fun e => ((1 - P.H.eigenvalues e : ℝ) : ℂ))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun e => (((1 - P.H.eigenvalues e) ^ (m + 1) : ℝ) : ℂ)) * Uᴴ := by
              rw [hU'U, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              exact congrArg (fun M => U * M * Uᴴ) (congrArg Matrix.diagonal (funext fun e => by push_cast; rw [pow_succ]))
  refine ⟨fun m₁ m₂ hm => ?_, fun m => ?_⟩
  · rw [HermitianMat.le_iff]
    change ((hermPow (1 - P) m₁).mat - (hermPow (1 - P) m₂).mat).PosSemidef
    have hdiff : (hermPow (1 - P) m₁).mat - (hermPow (1 - P) m₂).mat =
        U * Matrix.diagonal (fun e => (((1 - P.H.eigenvalues e) ^ m₁ - (1 - P.H.eigenvalues e) ^ m₂ : ℝ) : ℂ)) * Uᴴ := by
      rw [hC_pow m₁, hC_pow m₂, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
      exact congrArg (fun M => U * M * Uᴴ) (congrArg Matrix.diagonal (funext fun e => by push_cast; ring))
    rw [hdiff]
    have hdiag : (Matrix.diagonal (fun e =>
        (((1 - P.H.eigenvalues e) ^ m₁ - (1 - P.H.eigenvalues e) ^ m₂ : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro e
      have ⟨h0, h1⟩ := hP_eig e
      have hpow_le : (1 - P.H.eigenvalues e) ^ m₂ ≤ (1 - P.H.eigenvalues e) ^ m₁ :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hm
      have : 0 ≤ (1 - P.H.eigenvalues e) ^ m₁ - (1 - P.H.eigenvalues e) ^ m₂ := sub_nonneg.mpr hpow_le
      exact_mod_cast this
    exact hdiag.mul_mul_conjTranspose_same U
  · rw [HermitianMat.zero_le_iff, hC_pow]
    have hdiag : (Matrix.diagonal (fun e => (((1 - P.H.eigenvalues e) ^ m : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro e
      have ⟨_, h1⟩ := hP_eig e
      have : 0 ≤ (1 - P.H.eigenvalues e) ^ m := pow_nonneg (by linarith) m
      exact_mod_cast this
    exact hdiag.mul_mul_conjTranspose_same U

lemma survFail_props {d : Type} [Fintype d] [DecidableEq d]
    (P : HermitianMat d ℂ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (ω : MState d)
    {X : ℕ} (hX : 1 ≤ X) :
    survFail P ω X 0 = 0 ∧
    survFail P ω X X = 1 ∧
    (∀ j, 0 ≤ survFail P ω X j ∧ survFail P ω X j ≤ 1) ∧
    Monotone (survFail P ω X) := by
  obtain ⟨hC_pow_le, hC_nn⟩ := hermPow_one_sub_props P hP0 hP1
  have h0 : survFail P ω X 0 = 0 := by
    unfold survFail
    simp only [show 0 < X by omega, ↓reduceIte, mul_zero]
    have h1 : hermPow (1 - P) 0 = 1 := by apply HermitianMat.ext; change (1 - P).mat ^ 0 = 1; simp
    rw [h1, ω.exp_val_one, sub_self]
  have hXeq : survFail P ω X X = 1 := by unfold survFail; simp
  have hbd : ∀ j, 0 ≤ survFail P ω X j ∧ survFail P ω X j ≤ 1 := by
    intro j; unfold survFail
    split_ifs
    · have hle1 : hermPow (1 - P) (2 * j) ≤ 1 := by
        have h := hC_pow_le 0 (2 * j) (Nat.zero_le _)
        have h1 : hermPow (1 - P) 0 = 1 := by apply HermitianMat.ext; change (1 - P).mat ^ 0 = 1; simp
        rwa [h1] at h
      have he1 : ω.exp_val (hermPow (1 - P) (2 * j)) ≤ 1 := by
        simpa [ω.exp_val_one] using ω.exp_val_le_exp_val hle1
      have he0 : 0 ≤ ω.exp_val (hermPow (1 - P) (2 * j)) := by
        have := ω.exp_val_le_exp_val (hC_nn (2 * j)); simpa [MState.exp_val] using this
      exact ⟨by linarith, by linarith⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hmono : Monotone (survFail P ω X) := by
    intro j₁ j₂ hj
    unfold survFail
    split_ifs with h1 h2 h2
    · have := ω.exp_val_le_exp_val (hC_pow_le (2 * j₁) (2 * j₂) (by omega))
      linarith
    · have he0 : 0 ≤ ω.exp_val (hermPow (1 - P) (2 * j₁)) := by
        have := ω.exp_val_le_exp_val (hC_nn (2 * j₁)); simpa [MState.exp_val] using this
      linarith
    · omega
    · exact le_rfl
  exact ⟨h0, hXeq, hbd, hmono⟩

/-- Polynomial `invBetaPoly H k u = H * C(H-1, k-1) * u^(k-2) * (1-u)^(H-k)`, equal to
    `u⁻¹ * orderStatBetaDensity H k u` for all `u > 0` when `k ≥ 2`, and continuous everywhere. -/
private def invBetaPoly (H k : ℕ) (u : ℝ) : ℝ :=
  (H : ℝ) * (Nat.choose (H - 1) (k - 1) : ℝ) * u ^ (k - 2) * (1 - u) ^ (H - k)

/-- **Concrete finite survival-time pilot distribution `pilotTimeLaw` (`app_space.tex:30-46`):**
    Exact induced distribution of the `(1 + H / 1024)`-th order statistic `T ∈ {1, ..., X}` of `H`
    independent quantum survival-time pilots on `C = 1 - P`, proved directly from
    `pilot_order_statistic_beta_inv` and `beta_tail_eq_binom_cdf`:
    1. `E[M / T] ≤ M / X + 2048 * A` (`A = M * Tr(ω P)`),
    2. `Pr[p_{T - 1} > 1 / 256] ≤ 1 / (512 * 2^k_q)`. -/
def pilotTimeLaw {d : Type} [Fintype d] [DecidableEq d]
    (P : HermitianMat d ℂ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (ω : MState d)
    {X k_q : ℕ} (hX : 1 ≤ X) (hkq : 1 ≤ k_q) : ProbDistribution (Fin X) :=
  let H : ℕ := 4096 * (1 + k_q)
  let k : ℕ := 1 + H / 1024
  let a : ℕ → ℝ := survFail P ω X
  have hsf := survFail_props P hP0 hP1 ω hX
  have hpil := pilot_order_statistic_beta_inv hkq
  ProbDistribution.mk'
    (fun j : Fin X => ∫ u in (a j.val)..(a (j.val + 1)), orderStatBetaDensity H k u)
    (fun j => by
      refine intervalIntegral.integral_nonneg (hsf.2.2.2 (Nat.le_succ j.val)) fun u hu => ?_
      exact hpil.1 u ⟨(hsf.2.2.1 j.val).1.trans hu.1, hu.2.trans (hsf.2.2.1 (j.val + 1)).2⟩)
    (by
      have hcont : Continuous (orderStatBetaDensity H k) := by unfold orderStatBetaDensity; fun_prop
      have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
        (f := orderStatBetaDensity H k) (a := a) (n := X) (fun j _ => hcont.intervalIntegrable _ _)
      rw [← Fin.sum_univ_eq_sum_range] at hsum
      dsimp only [a] at hsum
      rw [hsum, hsf.1, hsf.2.1]
      exact hpil.2.1)

/-- Exact expectation `E[M / T] ≤ M / X + 2048 * A` and tail `Pr[p_{T - 1} > 1/256] ≤ 1 / (512 q)`
    for the concrete survival-time distribution `pilotTimeLaw` (`app_space.tex:38-46`). -/
theorem pilotTimeLaw_bounds {M X k_q : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hM : 1 ≤ M) (hX : 1 ≤ X) (hkq : 1 ≤ k_q)
    (P : HermitianMat d ℂ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (ω : MState d) :
    let μ := pilotTimeLaw P hP0 hP1 ω hX hkq
    let A : ℝ := (M : ℝ) * ω.exp_val P
    probExpect μ (fun j : Fin X => (M : ℝ) / ((j.val + 1 : ℕ) : ℝ)) ≤ (M : ℝ) / (X : ℝ) + 2048 * A ∧
    probEvent μ (fun j : Fin X => (1 / 256 : ℝ) < 1 - ω.exp_val (hermPow (1 - P) (2 * j.val))) ≤
      1 / (512 * ((2 ^ k_q : ℕ) : ℝ)) := by
  intro μ A
  let H : ℕ := 4096 * (1 + k_q)
  let k : ℕ := 1 + H / 1024
  let a : ℕ → ℝ := survFail P ω X
  have hk2 : 2 ≤ k := by dsimp only [k, H]; omega
  have hsf := survFail_props P hP0 hP1 ω hX
  have hpil := pilot_order_statistic_beta_inv hkq
  have hA_nn : 0 ≤ A := mul_nonneg (Nat.cast_nonneg M)
    (by have := ω.exp_val_le_exp_val hP0; simpa [MState.exp_val] using this)
  have hcont_f : Continuous (orderStatBetaDensity H k) := by unfold orderStatBetaDensity; fun_prop
  have hcont_g : Continuous (invBetaPoly H k) := by unfold invBetaPoly; fun_prop
  -- (1) `E[M / T] ≤ M / X + 2048 * A`
  have hW_exp : probExpect μ (fun j : Fin X => (M : ℝ) / ((j.val + 1 : ℕ) : ℝ)) ≤
      (M : ℝ) / (X : ℝ) + 2048 * A := by
    have hterm : ∀ j : Fin X,
        (μ j : ℝ) * ((M : ℝ) / ((j.val + 1 : ℕ) : ℝ)) ≤
        ∫ u in (a j.val)..(a (j.val + 1)),
          ((M : ℝ) / (X : ℝ) * orderStatBetaDensity H k u + 2 * A * invBetaPoly H k u) := by
      intro j
      have hle_ab : a j.val ≤ a (j.val + 1) := hsf.2.2.2 (Nat.le_succ j.val)
      have hμ_eq : (μ j : ℝ) = ∫ u in (a j.val)..(a (j.val + 1)), orderStatBetaDensity H k u := rfl
      rw [hμ_eq, mul_comm, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hle_ab
        ((hcont_f.const_mul _).intervalIntegrable _ _)
        (((hcont_f.const_mul _).add (hcont_g.const_mul _)).intervalIntegrable _ _) ?_
      intro u hu
      have hu0 : 0 ≤ u := (hsf.2.2.1 j.val).1.trans hu.1
      have hu1 : u ≤ 1 := hu.2.trans (hsf.2.2.1 (j.val + 1)).2
      by_cases hu_zero : u = 0
      · subst hu_zero
        have hf0 : orderStatBetaDensity H k 0 = 0 := by
          unfold orderStatBetaDensity
          rw [zero_pow (by omega : k - 1 ≠ 0)]; ring
        have hg0 : 0 ≤ invBetaPoly H k 0 := by
          unfold invBetaPoly; positivity
        rw [hf0]; nlinarith
      · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
        have hg_eq : invBetaPoly H k u = u⁻¹ * orderStatBetaDensity H k u := by
          unfold invBetaPoly orderStatBetaDensity
          have hpow : u ^ (k - 1) = u * u ^ (k - 2) := by
            have : k - 1 = (k - 2) + 1 := by omega
            rw [this, pow_succ']
          rw [hpow]; field_simp [hu_pos.ne']
        have hW_pt : (M : ℝ) / ((j.val + 1 : ℕ) : ℝ) ≤ (M : ℝ) / (X : ℝ) + 2 * A / u := by
          refine (hpil.2.2.2.2.2 hM hX (by omega : 1 ≤ j.val + 1) (by omega : j.val + 1 ≤ X)
            hA_nn hu_pos ?_).2
          intro hlt
          have hsurv := hpil.2.2.2.2.1 hM P hP0 hP1 ω (j.val + 1)
          have ha_eq : a (j.val + 1) = 1 - ω.exp_val (hermPow (1 - P) (2 * (j.val + 1))) := by
            dsimp only [a, survFail]; simp [hlt]
          linarith [hu.2]
        have hf_nn : 0 ≤ orderStatBetaDensity H k u := hpil.1 u ⟨hu0, hu1⟩
        rw [hg_eq]
        have hmul := mul_le_mul_of_nonneg_right hW_pt hf_nn
        have hrhs : ((M : ℝ) / (X : ℝ) + 2 * A / u) * orderStatBetaDensity H k u =
            (M : ℝ) / (X : ℝ) * orderStatBetaDensity H k u + 2 * A * (u⁻¹ * orderStatBetaDensity H k u) := by
          rw [div_eq_mul_inv]; ring
        linarith
    have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (f := fun u => (M : ℝ) / (X : ℝ) * orderStatBetaDensity H k u + 2 * A * invBetaPoly H k u)
      (a := a) (n := X) (fun j _ => ((hcont_f.const_mul _).add (hcont_g.const_mul _)).intervalIntegrable _ _)
    rw [← Fin.sum_univ_eq_sum_range] at hsum_adj
    dsimp only [a] at hsum_adj
    have hinv_int : ∫ u in (0 : ℝ)..1, invBetaPoly H k u = 1024 := by
      rw [← hpil.2.2.1]
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ (u : ℝ) ∂MeasureTheory.volume, u ≠ 0 := by simp [MeasureTheory.ae_iff]
      filter_upwards [hne] with u hu _
      unfold invBetaPoly orderStatBetaDensity
      have hpow : u ^ (k - 1) = u * u ^ (k - 2) := by
        have : k - 1 = (k - 2) + 1 := by omega
        rw [this, pow_succ']
      rw [hpow]; field_simp [hu]; rfl
    calc probExpect μ (fun j : Fin X => (M : ℝ) / ((j.val + 1 : ℕ) : ℝ))
        ≤ ∑ j : Fin X, ∫ u in (a j.val)..(a (j.val + 1)),
            ((M : ℝ) / (X : ℝ) * orderStatBetaDensity H k u + 2 * A * invBetaPoly H k u) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = ∫ u in (0 : ℝ)..1,
            ((M : ℝ) / (X : ℝ) * orderStatBetaDensity H k u + 2 * A * invBetaPoly H k u) := by
          rw [hsum_adj, hsf.1, hsf.2.1]
      _ = (M : ℝ) / (X : ℝ) * (∫ u in (0 : ℝ)..1, orderStatBetaDensity H k u) +
            2 * A * (∫ u in (0 : ℝ)..1, invBetaPoly H k u) := by
          rw [intervalIntegral.integral_add ((hcont_f.const_mul _).intervalIntegrable _ _)
            ((hcont_g.const_mul _).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ = (M : ℝ) / (X : ℝ) + 2048 * A := by rw [hpil.2.1, hinv_int]; ring
  -- (2) Tail bound `Pr[p_{T - 1} > 1/256] ≤ ∫_{1/256}^1 f ≤ 1 / (512 * 2^k_q)`
  have htail : probEvent μ (fun j : Fin X =>
      (1 / 256 : ℝ) < 1 - ω.exp_val (hermPow (1 - P) (2 * j.val))) ≤
      1 / (512 * ((2 ^ k_q : ℕ) : ℝ)) := by
    let ind : ℝ → ℝ := fun u => if (1 / 256 : ℝ) < u then orderStatBetaDensity H k u else 0
    have hstep : ∀ j : Fin X,
        (if (1 / 256 : ℝ) < 1 - ω.exp_val (hermPow (1 - P) (2 * j.val)) then (μ j : ℝ) else 0) ≤
        ∫ u in (max (1 / 256 : ℝ) (a j.val))..(max (1 / 256 : ℝ) (a (j.val + 1))),
          orderStatBetaDensity H k u := by
      intro j
      have hle_ab : a j.val ≤ a (j.val + 1) := hsf.2.2.2 (Nat.le_succ j.val)
      have ha_eq : a j.val = 1 - ω.exp_val (hermPow (1 - P) (2 * j.val)) := by
        dsimp only [a, survFail]; simp [j.isLt]
      by_cases hgt : (1 / 256 : ℝ) < 1 - ω.exp_val (hermPow (1 - P) (2 * j.val))
      · simp only [hgt, ↓reduceIte]
        have h1 : max (1 / 256 : ℝ) (a j.val) = a j.val := max_eq_right (by linarith)
        have h2 : max (1 / 256 : ℝ) (a (j.val + 1)) = a (j.val + 1) := max_eq_right (by linarith)
        rw [h1, h2]; rfl
      · simp only [hgt, ↓reduceIte]
        refine intervalIntegral.integral_nonneg (max_le_max_left _ hle_ab) fun u hu => ?_
        have hlo : 0 ≤ max (1 / 256 : ℝ) (a j.val) := le_trans (by norm_num) (le_max_left _ _)
        have hhi : max (1 / 256 : ℝ) (a (j.val + 1)) ≤ 1 := max_le (by norm_num) (hsf.2.2.1 (j.val + 1)).2
        exact hpil.1 u ⟨hlo.trans hu.1, hu.2.trans hhi⟩
    have hsum_max := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (f := orderStatBetaDensity H k) (a := fun j => max (1 / 256 : ℝ) (a j)) (n := X)
      (fun j _ => hcont_f.intervalIntegrable _ _)
    rw [← Fin.sum_univ_eq_sum_range] at hsum_max
    calc probEvent μ (fun j : Fin X => (1 / 256 : ℝ) < 1 - ω.exp_val (hermPow (1 - P) (2 * j.val)))
        = ∑ j : Fin X, if (1 / 256 : ℝ) < 1 - ω.exp_val (hermPow (1 - P) (2 * j.val)) then (μ j : ℝ) else 0 := by
          unfold probEvent; rw [Finset.sum_filter]
      _ ≤ ∑ j : Fin X, ∫ u in (max (1 / 256 : ℝ) (a j.val))..(max (1 / 256 : ℝ) (a (j.val + 1))),
            orderStatBetaDensity H k u := Finset.sum_le_sum fun j _ => hstep j
      _ = ∫ u in (max (1 / 256 : ℝ) (a 0))..(max (1 / 256 : ℝ) (a X)), orderStatBetaDensity H k u := hsum_max
      _ = ∫ u in (1 / 256 : ℝ)..1, orderStatBetaDensity H k u := by
          dsimp only [a]; rw [hsf.1, hsf.2.1, max_eq_left (by norm_num), max_eq_right (by norm_num)]
      _ ≤ 1 / (512 * ((2 ^ k_q : ℕ) : ℝ)) := pilot_beta_tail_le hkq
  exact ⟨hW_exp, htail⟩

/-- Concrete survival-time POVM on a single batch state `d`:
    outcome `j : Fin X` corresponds to first failing at step `j + 1` (or surviving to `X`),
    with effect `(1 - P)^{2 j} - (1 - P)^{2(j + 1)}` for `j + 1 < X` and `(1 - P)^{2 j}` for `j = X - 1`. -/
def pilotStepPOVM {d : Type} [Fintype d] [DecidableEq d]
    (P : HermitianMat d ℂ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) {X : ℕ} (hX : 1 ≤ X) :
    POVM (Fin X) d where
  mats j :=
    if j.val + 1 < X then hermPow (1 - P) (2 * j.val) - hermPow (1 - P) (2 * (j.val + 1))
    else hermPow (1 - P) (2 * j.val)
  nonneg j := by
    obtain ⟨hanti, hnn⟩ := hermPow_one_sub_props P hP0 hP1
    split_ifs
    · exact sub_nonneg.mpr (hanti (2 * j.val) (2 * (j.val + 1)) (by omega))
    · exact hnn (2 * j.val)
  normalized := by
    let g : ℕ → HermitianMat d ℂ := fun j => if j < X then hermPow (1 - P) (2 * j) else 0
    have hterm : ∀ j : Fin X,
        (if j.val + 1 < X then hermPow (1 - P) (2 * j.val) - hermPow (1 - P) (2 * (j.val + 1))
         else hermPow (1 - P) (2 * j.val)) = g j.val - g (j.val + 1) := by
      intro j
      dsimp only [g]
      simp only [j.isLt, ↓reduceIte]
      split_ifs with h
      · rfl
      · rw [sub_zero]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun j => g j - g (j + 1)), Finset.sum_range_sub']
    dsimp only [g]
    simp only [show 0 < X by omega, lt_irrefl, ↓reduceIte, mul_zero, sub_zero]
    apply Subtype.ext; change (1 - P).mat ^ 0 = 1; simp

lemma pilotStepPOVM_measure_eq {d : Type} [Fintype d] [DecidableEq d]
    (P : HermitianMat d ℂ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) {X : ℕ} (hX : 1 ≤ X)
    (ω : MState d) (j : Fin X) :
    ((pilotStepPOVM P hP0 hP1 hX).measure ω j : ℝ) =
      survFail P ω X (j.val + 1) - survFail P ω X j.val := by
  have htr : ∀ A : HermitianMat d ℂ, Complex.re (A.mat * ω.m).trace = ω.exp_val A := fun A => by
    unfold MState.exp_val; rw [Matrix.trace_mul_comm]; rfl
  change Complex.re (((pilotStepPOVM P hP0 hP1 hX).mats j).mat * ω.m).trace = _
  rw [htr]
  unfold pilotStepPOVM survFail
  dsimp only
  simp only [j.isLt, ↓reduceIte]
  split_ifs with h
  · have hsub : ω.exp_val (hermPow (1 - P) (2 * j.val) - hermPow (1 - P) (2 * (j.val + 1))) =
        ω.exp_val (hermPow (1 - P) (2 * j.val)) - ω.exp_val (hermPow (1 - P) (2 * (j.val + 1))) := by
      unfold MState.exp_val; exact inner_sub_right _ _ _
    rw [hsub]; ring
  · ring

lemma pilotStepPOVM_cdf {d : Type} [Fintype d] [DecidableEq d]
    (P : HermitianMat d ℂ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) {X : ℕ} (hX : 1 ≤ X)
    (ω : MState d) {t : ℕ} (ht : t ≤ X) :
    probEvent ((pilotStepPOVM P hP0 hP1 hX).measure ω) (fun j : Fin X => j.val < t) =
      survFail P ω X t := by
  unfold probEvent
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin X => j.val < t),
        ((pilotStepPOVM P hP0 hP1 hX).measure ω j : ℝ) =
      ∑ r ∈ Finset.range t, (survFail P ω X (r + 1) - survFail P ω X r) := by
    refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro r hr
      have hrt : r < t := Finset.mem_range.mp hr
      exact ⟨⟨r, lt_of_lt_of_le hrt ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrt⟩, rfl⟩
    · intro j _; exact pilotStepPOVM_measure_eq P hP0 hP1 hX ω j
  rw [hsum, Finset.sum_range_sub, (survFail_props P hP0 hP1 ω hX).1, sub_zero]

/-- Deterministic `k`-th smallest order statistic (`1`-indexed) of `H` samples in `Fin X`. -/
def kthOrderStat {H X : ℕ} (hX : 1 ≤ X) (k : ℕ) (x : Fin H → Fin X) : Fin X :=
  if h : ∃ m : ℕ, m < X ∧ k ≤ (Finset.univ.filter (fun r : Fin H => (x r).val ≤ m)).card then
    ⟨Nat.find h, (Nat.find_spec h).1⟩
  else ⟨X - 1, by omega⟩

lemma kthOrderStat_ge_iff {H X k t : ℕ} (hX : 1 ≤ X) (hk1 : 1 ≤ k) (hkH : k ≤ H) (ht : t ≤ X)
    (x : Fin H → Fin X) :
    t ≤ (kthOrderStat hX k x).val ↔
      (Finset.univ.filter (fun r : Fin H => (x r).val < t)).card < k := by
  have hex : ∃ m : ℕ, m < X ∧ k ≤ (Finset.univ.filter (fun r : Fin H => (x r).val ≤ m)).card := by
    refine ⟨X - 1, by omega, ?_⟩
    have huniv : Finset.univ.filter (fun r : Fin H => (x r).val ≤ X - 1) = Finset.univ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have := (x r).isLt; omega
    rw [huniv, Finset.card_univ, Fintype.card_fin]; exact hkH
  have hval : (kthOrderStat hX k x).val = Nat.find hex := by
    unfold kthOrderStat; simp only [hex, ↓reduceDIte]
  rw [hval]
  cases t with
  | zero =>
      have hempty : Finset.univ.filter (fun r : Fin H => (x r).val < 0) = ∅ := by
        ext r; simp
      rw [hempty, Finset.card_empty]
      exact ⟨fun _ => by omega, fun _ => Nat.zero_le _⟩
  | succ t' =>
      have ht'X : t' < X := by omega
      have hle_iff : Nat.find hex ≤ t' ↔
          k ≤ (Finset.univ.filter (fun r : Fin H => (x r).val ≤ t')).card := by
        constructor
        · intro hle
          have hspec := (Nat.find_spec hex).2
          have hsub : Finset.univ.filter (fun r : Fin H => (x r).val ≤ Nat.find hex) ⊆
              Finset.univ.filter (fun r : Fin H => (x r).val ≤ t') :=
            fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.trans hle⟩
          exact hspec.trans (Finset.card_le_card hsub)
        · intro hk
          exact Nat.find_min' hex ⟨ht'X, hk⟩
      have hfilt : Finset.univ.filter (fun r : Fin H => (x r).val < t' + 1) =
          Finset.univ.filter (fun r : Fin H => (x r).val ≤ t') := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt]
      constructor
      · intro hge
        by_contra hnot
        have hle : Nat.find hex ≤ t' := hle_iff.mpr (Nat.le_of_not_lt hnot)
        omega
      · intro hlt
        by_contra hnot
        have hk : k ≤ (Finset.univ.filter (fun r : Fin H => (x r).val ≤ t')).card :=
          hle_iff.mp (by omega)
        omega

/-- Coordinatewise `probMap` commutes with `probProdPi`. -/
private lemma probMap_pi_probProdPi {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {H : ℕ} (μ : ProbDistribution α) (f : α → β) :
    probMap (fun x : Fin H → α => fun r => f (x r)) (probProdPi (fun _ : Fin H => μ)) =
      probProdPi (fun _ : Fin H => probMap f μ) := by
  ext b
  rw [probProdPi_apply]
  have hR : ∏ r : Fin H, (probMap f μ (b r) : ℝ) =
      ∏ r : Fin H, ∑ a : α, (if f a = b r then (μ a : ℝ) else 0) := by
    refine Finset.prod_congr rfl fun r _ => ?_
    change ∑ a ∈ Finset.univ.filter (fun a : α => f a = b r), (μ a : ℝ) = _
    rw [Finset.sum_filter]
  rw [hR, Fintype.prod_sum]
  change ∑ x ∈ Finset.univ.filter (fun x : Fin H → α => (fun r => f (x r)) = b),
      (probProdPi (fun _ : Fin H => μ) x : ℝ) = _
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : (fun r => f (x r)) = b
  · simp only [hx, ↓reduceIte, probProdPi_apply]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hr : f (x r) = b r := congrFun hx r
    simp [hr]
  · simp only [hx, ↓reduceIte]
    have hex : ∃ r : Fin H, f (x r) ≠ b r := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    rcases hex with ⟨r₀, hr₀⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])

/-- Tail probability of the `k`-th order statistic of `H` i.i.d. draws from `μ : ProbDistribution (Fin X)`
    equals the exact Beta upper tail `∫ u in p..1, orderStatBetaDensity H k u` where `p = Pr_μ[y < t]`. -/
private lemma probEvent_kthOrderStat_ge {H X k t : ℕ} (hX : 1 ≤ X) (hk1 : 1 ≤ k) (hkH : k ≤ H)
    (ht : t ≤ X) (μ : ProbDistribution (Fin X)) :
    probEvent (probMap (kthOrderStat hX k) (probProdPi (fun _ : Fin H => μ))) (fun j : Fin X => t ≤ j.val) =
      ∫ u in (probEvent μ (fun y : Fin X => y.val < t))..1, orderStatBetaDensity H k u := by
  let f : Fin X → Bool := fun y => decide (y.val < t)
  let p : ℝ := probEvent μ (fun y : Fin X => y.val < t)
  let ber : ProbDistribution Bool := probMap f μ
  have hber_t : (ber true : ℝ) = p := by
    change ∑ y ∈ Finset.univ.filter (fun y : Fin X => decide (y.val < t) = true), (μ y : ℝ) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin X => y.val < t), (μ y : ℝ)
    refine Finset.sum_congr (by ext y; simp) fun _ _ => rfl
  have hber_f : (ber false : ℝ) = 1 - p := by
    have hnorm := ber.normalized
    rw [Fintype.sum_bool] at hnorm
    linarith
  let wt : (Fin H → Bool) → ℕ := fun x => (Finset.univ.filter (fun r : Fin H => x r = true)).card
  have hstep1 : probEvent (probMap (kthOrderStat hX k) (probProdPi (fun _ : Fin H => μ))) (fun j : Fin X => t ≤ j.val) =
      probEvent (probProdPi (fun _ : Fin H => ber)) (fun x : Fin H → Bool => wt x < k) := by
    rw [probEvent_eq_expect, probExpect_map, ← probEvent_eq_expect]
    have hrew : (fun x : Fin H → Fin X => t ≤ (kthOrderStat hX k x).val) =
        fun x => wt (fun r => f (x r)) < k := by
      funext x
      rw [kthOrderStat_ge_iff hX hk1 hkH ht x]
      dsimp only [wt, f]; simp
    have h1 : probEvent (probProdPi (fun _ : Fin H => μ)) (fun x => t ≤ (kthOrderStat hX k x).val) =
        probEvent (probProdPi (fun _ : Fin H => μ)) (fun x => wt (fun r => f (x r)) < k) := by
      simp_rw [hrew]
    rw [h1, ← probMap_pi_probProdPi μ f,
      probEvent_eq_expect (probProdPi (fun _ : Fin H => μ)),
      probEvent_eq_expect (probMap (fun x r => f (x r)) (probProdPi (fun _ : Fin H => μ))),
      probExpect_map]
  rw [hstep1, beta_tail_eq_binom_cdf hk1 hkH p]
  have hprob_x : ∀ x : Fin H → Bool,
      (probProdPi (fun _ : Fin H => ber) x : ℝ) = p ^ (wt x) * (1 - p) ^ (H - wt x) := by
    intro x
    rw [probProdPi_apply]
    have hsplit := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin H)))
      (p := fun r => x r = true) (f := fun r => (ber (x r) : ℝ))
    rw [← hsplit]
    have h1 : ∏ r ∈ Finset.univ.filter (fun r : Fin H => x r = true), (ber (x r) : ℝ) = p ^ (wt x) := by
      calc _ = ∏ _r ∈ Finset.univ.filter (fun r : Fin H => x r = true), p :=
            Finset.prod_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2, hber_t]
        _ = p ^ (wt x) := by rw [Finset.prod_const]
    have h2 : ∏ r ∈ Finset.univ.filter (fun r : Fin H => ¬ x r = true), (ber (x r) : ℝ) = (1 - p) ^ (H - wt x) := by
      have hcard : (Finset.univ.filter (fun r : Fin H => ¬ x r = true)).card = H - wt x := by
        have hdisj : Disjoint (Finset.univ.filter fun r : Fin H => x r = true)
            (Finset.univ.filter fun r : Fin H => ¬ x r = true) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion : (Finset.univ.filter fun r : Fin H => x r = true) ∪
            (Finset.univ.filter fun r : Fin H => ¬ x r = true) = Finset.univ := by ext r; simp
        have hadd := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin] at hadd
        dsimp only [wt]; omega
      calc _ = ∏ _r ∈ Finset.univ.filter (fun r : Fin H => ¬ x r = true), (1 - p) :=
            Finset.prod_congr rfl fun r hr => by
              have hrf : x r = false := by cases h : x r <;> simp_all
              rw [hrf, hber_f]
        _ = (1 - p) ^ (H - wt x) := by rw [Finset.prod_const, hcard]
    rw [h1, h2]
  have hcard_wt : ∀ r : ℕ, (Finset.univ.filter (fun x : Fin H → Bool => wt x = r)).card = Nat.choose H r := by
    intro r
    have hbij : (Finset.univ.filter (fun x : Fin H → Bool => wt x = r)).card =
        (Finset.powersetCard r (Finset.univ : Finset (Fin H))).card := by
      refine Finset.card_bij (fun x _ => Finset.univ.filter (fun s : Fin H => x s = true)) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hx⟩
      · intro x₁ _ x₂ _ hEq
        funext s
        have hmem : s ∈ Finset.univ.filter (fun t : Fin H => x₁ t = true) ↔
            s ∈ Finset.univ.filter (fun t : Fin H => x₂ t = true) := by rw [hEq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases h1 : x₁ s <;> cases h2 : x₂ s <;> simp_all
      · intro S hS
        rcases Finset.mem_powersetCard.mp hS with ⟨_, hSc⟩
        refine ⟨fun s => decide (s ∈ S), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, wt, decide_eq_true_eq]
          convert hSc using 2; ext s; simp
        · ext s; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  unfold probEvent
  have hpart : Finset.univ.filter (fun x : Fin H → Bool => wt x < k) =
      (Finset.range k).biUnion (fun r => Finset.univ.filter (fun x : Fin H → Bool => wt x = r)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun h => ⟨wt x, h, rfl⟩, fun ⟨r, hr, hEq⟩ => by rwa [hEq]⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    calc ∑ x ∈ Finset.univ.filter (fun x : Fin H → Bool => wt x = r),
            (probProdPi (fun _ : Fin H => ber) x : ℝ)
        = ∑ _x ∈ Finset.univ.filter (fun x : Fin H → Bool => wt x = r), (p ^ r * (1 - p) ^ (H - r)) :=
          Finset.sum_congr rfl fun x hx => by rw [hprob_x x, (Finset.mem_filter.mp hx).2]
      _ = ((Finset.univ.filter (fun x : Fin H → Bool => wt x = r)).card : ℝ) * (p ^ r * (1 - p) ^ (H - r)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.choose H r : ℝ) * p ^ r * (1 - p) ^ (H - r) := by rw [hcard_wt r]; ring
  · intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)

/-- Concrete state-independent quantum `AdaptiveBatchProtocol` implementing the `H = 4096 (1 + k_q)`
    independent survival-time pilots and returning their `(1 + H / 1024)`-th order statistic. -/
def pilotOrderStatProto {d : Type} [Fintype d] [DecidableEq d]
    (P : HermitianMat d ℂ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    {X : ℕ} (hX : 1 ≤ X) (k_q : ℕ) :
    AdaptiveBatchProtocol d (Fin X) 1 :=
  let H : ℕ := 4096 * (1 + k_q)
  let k : ℕ := 1 + H / 1024
  protoMapOut (kthOrderStat hX k)
    (protoRepeatIndep H
      (protoSingleStep 1 le_rfl X hX
        (pullbackPOVM_equiv (Equiv.funUnique (Fin 1) d) (pilotStepPOVM P hP0 hP1 hX)) id))

lemma pilotOrderStatProto_copies_real_le {d : Type} [Fintype d] [DecidableEq d]
    (P : HermitianMat d ℂ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    {X : ℕ} (hX : 1 ≤ X) (k_q : ℕ)
    (tr : AdaptiveBatchProtocol.Transcript (pilotOrderStatProto P hP0 hP1 hX k_q)) :
    (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ (4096 * (1 + k_q) : ℝ) := by
  unfold pilotOrderStatProto at tr ⊢
  refine transcriptCopies_protoMapOut_real_le _ _ (fun tr' => ?_) tr
  have h := transcriptCopies_protoRepeatIndep_real_le (4096 * (1 + k_q)) _ (C := (1 : ℝ))
    (fun t => by rw [transcriptCopies_protoSingleStep]; norm_num) tr'
  simpa using h

/-- Exact Born-rule identity: the output distribution of the concrete quantum pilot protocol
    `pilotOrderStatProto` on ANY state `ω : MState d` equals `pilotTimeLaw P hP0 hP1 ω hX hkq`! -/
theorem pilotOrderStatProto_protocolLaw_eq {d : Type} [Fintype d] [DecidableEq d]
    (P : HermitianMat d ℂ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    {X k_q : ℕ} (hX : 1 ≤ X) (hkq : 1 ≤ k_q) (ω : MState d) :
    AdaptiveBatchProtocol.protocolLaw (pilotOrderStatProto P hP0 hP1 hX k_q) ω =
      pilotTimeLaw P hP0 hP1 ω hX hkq := by
  let H : ℕ := 4096 * (1 + k_q)
  let k : ℕ := 1 + H / 1024
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have hkH : k ≤ H := by dsimp only [k, H]; omega
  have hstep1 : AdaptiveBatchProtocol.outputLaw
      (protoSingleStep 1 le_rfl X hX
        (pullbackPOVM_equiv (Equiv.funUnique (Fin 1) d) (pilotStepPOVM P hP0 hP1 hX)) id)
      (AdaptiveBatchProtocol.iidSupply ω) = (pilotStepPOVM P hP0 hP1 hX).measure ω := by
    have hpull : (pullbackPOVM_equiv (Equiv.funUnique (Fin 1) d) (pilotStepPOVM P hP0 hP1 hX)).measure
        (ω ⊗ᴹ^ 1) = (pilotStepPOVM P hP0 hP1 hX).measure ω :=
      pullbackPOVM_equiv_measure (Equiv.funUnique (Fin 1) d) (pilotStepPOVM P hP0 hP1 hX) (ω ⊗ᴹ^ 1) ω
        fun x y => by change (∏ i : Fin 1, ω.m (x i) (y i)) = ω.m (x 0) (y 0); rw [Fintype.prod_unique]; rfl
    ext j
    have hpt : ∀ {β : Type} [Fintype β] [DecidableEq β] (μ : ProbDistribution β) (a : β),
        (μ a : ℝ) = probExpect μ (fun z => if z = a then (1 : ℝ) else 0) := by
      intro β _ _ μ a; unfold probExpect
      rw [Finset.sum_eq_single a]
      · simp
      · intro z _ hz; simp [hz]
      · simp
    rw [hpt, hpt]
    unfold AdaptiveBatchProtocol.outputLaw
    rw [probExpect_map, probExpect_transcriptLaw_protoSingleStep (h := fun z => if z = j then (1 : ℝ) else 0)]
    change probExpect ((pullbackPOVM_equiv (Equiv.funUnique (Fin 1) d) (pilotStepPOVM P hP0 hP1 hX)).measure (ω ⊗ᴹ^ 1)) _ = _
    rw [hpull]
    rfl
  have hlaw : AdaptiveBatchProtocol.protocolLaw (pilotOrderStatProto P hP0 hP1 hX k_q) ω =
      probMap (kthOrderStat hX k) (probProdPi (fun _ : Fin H => (pilotStepPOVM P hP0 hP1 hX).measure ω)) := by
    unfold pilotOrderStatProto AdaptiveBatchProtocol.protocolLaw
    rw [outputLaw_protoMapOut, outputLaw_protoRepeatIndep, hstep1]
  rw [hlaw]
  ext j
  set dist := probMap (kthOrderStat hX k) (probProdPi (fun _ : Fin H => (pilotStepPOVM P hP0 hP1 hX).measure ω))
  have hdiff_ev : (dist j : ℝ) =
      probEvent dist (fun z : Fin X => j.val ≤ z.val) -
      probEvent dist (fun z : Fin X => j.val + 1 ≤ z.val) := by
    unfold probEvent
    have hsplit : Finset.univ.filter (fun z : Fin X => j.val ≤ z.val) =
        insert j (Finset.univ.filter (fun z : Fin X => j.val + 1 ≤ z.val)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : j ∉ Finset.univ.filter (fun z : Fin X => j.val + 1 ≤ z.val) := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    ring
  rw [hdiff_ev,
    probEvent_kthOrderStat_ge hX hk1 hkH (Nat.le_of_lt j.isLt) _,
    probEvent_kthOrderStat_ge hX hk1 hkH (Nat.succ_le_of_lt j.isLt) _,
    pilotStepPOVM_cdf P hP0 hP1 hX ω (Nat.le_of_lt j.isLt),
    pilotStepPOVM_cdf P hP0 hP1 hX ω (Nat.succ_le_of_lt j.isLt)]
  have hcont : Continuous (orderStatBetaDensity H k) := by unfold orderStatBetaDensity; fun_prop
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (a := survFail P ω X j.val) (b := survFail P ω X (j.val + 1)) (c := 1)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  change (∫ u in (survFail P ω X j.val)..1, orderStatBetaDensity H k u) -
      (∫ u in (survFail P ω X (j.val + 1))..1, orderStatBetaDensity H k u) =
    ∫ u in (survFail P ω X j.val)..(survFail P ω X (j.val + 1)), orderStatBetaDensity H k u
  linarith

/-- State-independent filtered operator bounds `(R'_i, D'_i)` for `P = (1/M) ∑ E_i` and
    `Q = (1 - P)^t`, reusable across `probeSpaceStageProto` and `mistake_contraction_step_probe_space`. -/
private lemma filtered_effect_ops_of_effects {n K M : ℕ} (hM : 1 ≤ M)
    (E : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (hE0 : ∀ i, 0 ≤ E i) (hE1 : ∀ i, E i ≤ 1) :
    let P : HermitianMat (Fin K → QubitVec n) ℂ := ((M : ℝ)⁻¹) • ∑ i : Fin M, E i
    0 ≤ P ∧ P ≤ 1 ∧
    ∀ t : ℕ,
      let R' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ :=
        fun i => filteredEffect (hermPow (1 - P) t) (E i)
      let D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ := fun i => (1 / 2 : ℝ) • R' i
      (∀ i, 0 ≤ R' i ∧ R' i ≤ (1 / 2 : ℝ) • (1 : HermitianMat (Fin K → QubitVec n) ℂ)) ∧
      ∑ i : Fin M, D' i ≤ (((M : ℝ) / ((t + 1 : ℕ) : ℝ)) / 4) •
        (1 : HermitianMat (Fin K → QubitVec n) ℂ) := by
  intro P
  have hM_pos : 0 < M := by omega
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hP0 : 0 ≤ P := by
    dsimp only [P]; rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul]
    have hsum : (∑ i : Fin M, E i).mat.PosSemidef := by
      rw [HermitianMat.mat_finset_sum]
      exact Matrix.posSemidef_sum Finset.univ fun i _ => HermitianMat.zero_le_iff.mp (hE0 i)
    exact hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg M))
  have hP1 : P ≤ 1 := by
    dsimp only [P]; rw [HermitianMat.le_iff]
    have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hdiff : (1 - ((M : ℝ)⁻¹ • ∑ i : Fin M, E i)).mat =
        (M : ℝ)⁻¹ • ∑ i : Fin M, (1 - E i).mat := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_one, HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
      have h1 : (1 : Matrix (Fin K → QubitVec n) (Fin K → QubitVec n) ℂ) =
          (M : ℝ)⁻¹ • ∑ _i : Fin M, (1 : Matrix (Fin K → QubitVec n) (Fin K → QubitVec n) ℂ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M,
          smul_smul, inv_mul_cancel₀ hMposR.ne', one_smul]
      conv_lhs => rw [h1]
      rw [← smul_sub, ← Finset.sum_sub_distrib]; rfl
    rw [hdiff]
    exact (Matrix.posSemidef_sum Finset.univ fun i _ =>
      HermitianMat.le_iff.mp (hE1 i)).smul (inv_nonneg.mpr hMposR.le)
  refine ⟨hP0, hP1, fun t => ?_⟩
  have mkDilation : ∀ (A : HermitianMat (Fin K → QubitVec n) ℂ), 0 ≤ A → A ≤ 1 →
      ∃ U : Matrix (QubitVec 1 × (Fin K → QubitVec n)) (QubitVec 1 × (Fin K → QubitVec n)) ℂ,
        U ∈ Matrix.unitaryGroup (QubitVec 1 × (Fin K → QubitVec n)) ℂ ∧ zeroBlock U = A.mat := by
    intro A hA0 hA1
    let U_eig : Matrix (Fin K → QubitVec n) (Fin K → QubitVec n) ℂ := A.H.eigenvectorUnitary
    have hUU : U_eig * U_eigᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp A.H.eigenvectorUnitary.2
    have hU'U : U_eigᴴ * U_eig = 1 := (Matrix.mem_unitaryGroup_iff').mp A.H.eigenvectorUnitary.2
    have hA_eq : A.mat = U_eig * Matrix.diagonal (fun e => (A.H.eigenvalues e : ℂ)) * U_eigᴴ := by
      have h1 := A.H.spectral_theorem
      simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h1
      simpa [U_eig, Function.comp_def] using h1
    let c_e : (Fin K → QubitVec n) → ℝ := fun e => A.H.eigenvalues e
    let s_e : (Fin K → QubitVec n) → ℝ := fun e => Real.sqrt (1 - (c_e e) ^ 2)
    have hcs : ∀ e, (c_e e) ^ 2 + (s_e e) ^ 2 = 1 := by
      intro e
      have h0 : 0 ≤ c_e e := (HermitianMat.zero_le_iff.mp hA0).eigenvalues_nonneg e
      have h1 : c_e e ≤ 1 := HermitianMat.le_smul_one_imp_eigenvalues_le A 1 (by simpa using hA1) e
      have hsub : 0 ≤ 1 - (c_e e) ^ 2 := by nlinarith
      dsimp only [s_e]; rw [Real.sq_sqrt hsub]; ring
    let B_mat : Matrix (Fin K → QubitVec n) (Fin K → QubitVec n) ℂ :=
      U_eig * Matrix.diagonal (fun e => (s_e e : ℂ)) * U_eigᴴ
    have hB_herm : B_matᴴ = B_mat := by
      dsimp only [B_mat]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      exact congrArg (fun M => U_eig * (M * U_eigᴴ)) (congrArg Matrix.diagonal (funext fun e => by simp))
    have hAB_comm : A.mat * B_mat = B_mat * A.mat := by
      have hL : A.mat * B_mat =
          U_eig * Matrix.diagonal (fun e => (A.H.eigenvalues e : ℂ) * (s_e e : ℂ)) * U_eigᴴ := by
        calc A.mat * B_mat
            = (U_eig * Matrix.diagonal (fun e => (A.H.eigenvalues e : ℂ)) * U_eigᴴ) *
              (U_eig * Matrix.diagonal (fun e => (s_e e : ℂ)) * U_eigᴴ) := congrArg₂ (· * ·) hA_eq rfl
          _ = U_eig * (Matrix.diagonal (fun e => (A.H.eigenvalues e : ℂ)) * (U_eigᴴ * U_eig) *
              Matrix.diagonal (fun e => (s_e e : ℂ))) * U_eigᴴ := by simp only [Matrix.mul_assoc]
          _ = U_eig * Matrix.diagonal (fun e => (A.H.eigenvalues e : ℂ) * (s_e e : ℂ)) * U_eigᴴ := by
              rw [hU'U, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      have hR : B_mat * A.mat =
          U_eig * Matrix.diagonal (fun e => (s_e e : ℂ) * (A.H.eigenvalues e : ℂ)) * U_eigᴴ := by
        calc B_mat * A.mat
            = (U_eig * Matrix.diagonal (fun e => (s_e e : ℂ)) * U_eigᴴ) *
              (U_eig * Matrix.diagonal (fun e => (A.H.eigenvalues e : ℂ)) * U_eigᴴ) := congrArg₂ (· * ·) rfl hA_eq
          _ = U_eig * (Matrix.diagonal (fun e => (s_e e : ℂ)) * (U_eigᴴ * U_eig) *
              Matrix.diagonal (fun e => (A.H.eigenvalues e : ℂ))) * U_eigᴴ := by simp only [Matrix.mul_assoc]
          _ = U_eig * Matrix.diagonal (fun e => (s_e e : ℂ) * (A.H.eigenvalues e : ℂ)) * U_eigᴴ := by
              rw [hU'U, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      rw [hL, hR]
      exact congrArg (fun M => U_eig * M * U_eigᴴ) (congrArg Matrix.diagonal (funext fun e => mul_comm _ _))
    have hA2B2 : A.mat * A.mat + B_mat * B_mat = 1 := by
      dsimp only [B_mat]
      have hA2 : A.mat * A.mat = U_eig * Matrix.diagonal (fun e => ((c_e e ^ 2 : ℝ) : ℂ)) * U_eigᴴ := by
        calc A.mat * A.mat
            = (U_eig * Matrix.diagonal (fun e => (c_e e : ℂ)) * U_eigᴴ) *
              (U_eig * Matrix.diagonal (fun e => (c_e e : ℂ)) * U_eigᴴ) := congrArg₂ (· * ·) hA_eq hA_eq
          _ = U_eig * (Matrix.diagonal (fun e => (c_e e : ℂ)) * (U_eigᴴ * U_eig) *
              Matrix.diagonal (fun e => (c_e e : ℂ))) * U_eigᴴ := by simp only [Matrix.mul_assoc]
          _ = U_eig * Matrix.diagonal (fun e => ((c_e e ^ 2 : ℝ) : ℂ)) * U_eigᴴ := by
              rw [hU'U, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              exact congrArg (fun M => U_eig * M * U_eigᴴ)
                (congrArg Matrix.diagonal (funext fun e => by push_cast; ring))
      have hB2 : B_mat * B_mat = U_eig * Matrix.diagonal (fun e => ((s_e e ^ 2 : ℝ) : ℂ)) * U_eigᴴ := by
        dsimp only [B_mat]
        calc _ = U_eig * (Matrix.diagonal (fun e => (s_e e : ℂ)) * (U_eigᴴ * U_eig) *
              Matrix.diagonal (fun e => (s_e e : ℂ))) * U_eigᴴ := by simp only [Matrix.mul_assoc]
          _ = U_eig * Matrix.diagonal (fun e => ((s_e e ^ 2 : ℝ) : ℂ)) * U_eigᴴ := by
              rw [hU'U, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              exact congrArg (fun M => U_eig * M * U_eigᴴ)
                (congrArg Matrix.diagonal (funext fun e => by push_cast; ring))
      rw [hA2, hB2, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
      have h1 : Matrix.diagonal (fun e => ((c_e e ^ 2 : ℝ) : ℂ) + ((s_e e ^ 2 : ℝ) : ℂ)) = 1 := by
        rw [← Matrix.diagonal_one]; congr 1; ext e; norm_cast; exact hcs e
      rw [h1, Matrix.mul_one, hUU]
    let U_dil : Matrix (QubitVec 1 × (Fin K → QubitVec n)) (QubitVec 1 × (Fin K → QubitVec n)) ℂ :=
      Matrix.of fun p q =>
        if p.1 0 = 0 then (if q.1 0 = 0 then A.mat p.2 q.2 else B_mat p.2 q.2)
        else (if q.1 0 = 0 then B_mat p.2 q.2 else -A.mat p.2 q.2)
    refine ⟨U_dil, ?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Matrix.one_apply, Prod.mk.injEq]
      have hq1_sum : ∀ f : QubitVec 1 → ℂ, ∑ b : QubitVec 1, f b = f (fun _ => 0) + f (fun _ => 1) := by
        intro f
        let e1 : Qubit ≃ QubitVec 1 :=
          { toFun := fun c _ => c
            invFun := fun v => v 0
            left_inv := fun _ => rfl
            right_inv := fun v => funext fun i => by fin_cases i; rfl }
        rw [← Equiv.sum_comp e1, Fin.sum_univ_two]; rfl
      rw [hq1_sum]
      have hA_h : ∀ y z, star (A.mat y z) = A.mat z y := fun y z => by
        simpa [Matrix.conjTranspose_apply] using congrFun₂ A.H.eq z y
      have hB_h : ∀ y z, star (B_mat y z) = B_mat z y := fun y z => by
        simpa [Matrix.conjTranspose_apply] using congrFun₂ hB_herm z y
      have h1_ext : ∀ b₁ b₂ : QubitVec 1, b₁ = b₂ ↔ b₁ 0 = b₂ 0 := fun b₁ b₂ =>
        ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
      simp only [h1_ext]
      have hb1 : b₁ 0 = 0 ∨ b₁ 0 = 1 := by generalize b₁ 0 = c; fin_cases c <;> simp
      have hb2 : b₂ 0 = 0 ∨ b₂ 0 = 1 := by generalize b₂ 0 = c; fin_cases c <;> simp
      rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2
      · simp only [U_dil, Matrix.of_apply, h1, h2, ↓reduceIte, one_ne_zero, true_and]
        simp_rw [hA_h, hB_h]
        have hmul := congrFun₂ hA2B2 x₁ x₂
        simp only [Matrix.add_apply, Matrix.mul_apply] at hmul
        exact hmul
      · simp only [U_dil, Matrix.of_apply, h1, h2, ↓reduceIte, zero_ne_one, one_ne_zero, false_and]
        simp_rw [star_neg, hA_h, hB_h, mul_neg, Finset.sum_neg_distrib]
        have hcm := congrFun₂ hAB_comm x₁ x₂
        simp only [Matrix.mul_apply] at hcm
        rw [hcm]; ring
      · simp only [U_dil, Matrix.of_apply, h1, h2, ↓reduceIte, one_ne_zero, false_and]
        simp_rw [hA_h, hB_h, neg_mul, Finset.sum_neg_distrib]
        have hcm := congrFun₂ hAB_comm x₁ x₂
        simp only [Matrix.mul_apply] at hcm
        rw [hcm]; ring
      · simp only [U_dil, Matrix.of_apply, h1, h2, ↓reduceIte, one_ne_zero, true_and]
        simp_rw [star_neg, hA_h, hB_h, neg_mul_neg]
        have hmul := congrFun₂ hA2B2 x₁ x₂
        simp only [Matrix.add_apply, Matrix.mul_apply] at hmul
        rw [add_comm]; exact hmul
    · ext x y
      change U_dil (0, x) (0, y) = A.mat x y
      simp [U_dil]
  let U_E := fun i => (mkDilation (E i) (hE0 i) (hE1 i)).choose
  have hUE := fun i => (mkDilation (E i) (hE0 i) (hE1 i)).choose_spec.1
  have hUE_zb := fun i => (mkDilation (E i) (hE0 i) (hE1 i)).choose_spec.2
  let U_Ec := fun i => (mkDilation (1 - E i) (sub_nonneg.mpr (hE1 i)) (sub_le_self _ (hE0 i))).choose
  have hUEc := fun i => (mkDilation (1 - E i) (sub_nonneg.mpr (hE1 i)) (sub_le_self _ (hE0 i))).choose_spec.1
  have hUEc_zb := fun i => (mkDilation (1 - E i) (sub_nonneg.mpr (hE1 i)) (sub_le_self _ (hE0 i))).choose_spec.2
  have hfb := filtered_effect_sum_bound (T := t + 1) hM (by omega) E hE0 hE1
    U_E U_Ec hUE hUEc hUE_zb hUEc_zb
  refine ⟨fun i => ⟨(hfb.1 i).1, (hfb.1 i).2.1⟩, ?_⟩
  have hrew : ((M : ℝ) / (4 * ((t + 1 : ℕ) : ℝ))) = ((M : ℝ) / ((t + 1 : ℕ) : ℝ)) / 4 := by ring
  have hfb2 := hfb.2.1
  rw [hrew] at hfb2
  exact hfb2

/-- Concrete state-independent single-stage probe-space protocol on `K`-copy block states:
    first runs `pilotOrderStatProto` (`4096 (1 + k_q)` single-batch pilots) to pick survival time `j_t`,
    then executes `(hashed.run ...).proto` on the filtered effects `R'_i(j_t)` and updates peeling signs. -/
def probeSpaceBlockStageProto {n M k_q X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (hashed : HashedFeedbackRateSpec) :
    AdaptiveBatchProtocol (Fin K → QubitVec n) (PeelingSigns M) 1 :=
  let q : ℕ := 2 ^ k_q
  have hX1 : 1 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
  have hq2 : 2 ≤ q := by have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq; simpa [q] using this
  let E : Fin M → HermitianMat (Fin K → QubitVec n) ℂ :=
    fun i => compiledEffect (b := 0) V hV (stageAccTable z p Δ k σ) i
  have hE0 : ∀ i, 0 ≤ E i := fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one z p Δ k σ) i).1
  have hE1 : ∀ i, E i ≤ 1 := fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one z p Δ k σ) i).2
  let P : HermitianMat (Fin K → QubitVec n) ℂ := ((M : ℝ)⁻¹) • ∑ i : Fin M, E i
  have hfilt := filtered_effect_ops_of_effects hM E hE0 hE1
  let runH : (j_t : Fin X) → HashedFeedbackRateProtocol
      (fun i => filteredEffect (hermPow (1 - P) j_t.val) (E i))
      ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)) q X hashed.C_hash hashed.C_star := fun j_t =>
    hashed.run hn hK hM hq2 hX
      (by positivity : (0 : ℝ) < (M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))
      (div_le_self (Nat.cast_nonneg M) (by exact_mod_cast (show 1 ≤ j_t.val + 1 by omega)))
      (fun i => filteredEffect (hermPow (1 - P) j_t.val) (E i))
      (fun i => (1 / 2 : ℝ) • filteredEffect (hermPow (1 - P) j_t.val) (E i))
      (fun i => (hfilt.2.2 j_t.val).1 i |>.1) (fun i => (hfilt.2.2 j_t.val).1 i |>.2)
      (fun _ => rfl) (hfilt.2.2 j_t.val).2
  protoBind (pilotOrderStatProto P hfilt.1 hfilt.2.1 hX1 k_q)
    (fun j_t => protoMapOut (nextPeelingSigns σ) (runH j_t).proto)

lemma probeSpaceBlockStageProto_copies_real_le {n M k_q X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (hashed : HashedFeedbackRateSpec)
    (tr : AdaptiveBatchProtocol.Transcript (probeSpaceBlockStageProto hn hM hK hkq hX V hV z p Δ k σ hashed)) :
    (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
      (4096 * (1 + k_q) : ℝ) +
        hashed.C_hash * ((2 ^ k_q : ℕ) : ℝ) ^ 2 * ((Nat.clog 2 (X ^ 2) : ℝ) + 1) ^ 3 := by
  unfold probeSpaceBlockStageProto at tr ⊢
  refine transcriptCopies_protoBind_real_le _ _ (pilotOrderStatProto_copies_real_le _ _ _ _ _)
    (fun j_t => transcriptCopies_protoMapOut_real_le _ _ (fun tr' => ?_)) tr
  have hb := (hashed.run hn hK hM _ hX _ _ _ _ _ _ _ _).hbatches tr'
  rwa [(hashed.run hn hK hM _ hX _ _ _ _ _ _ _ _).hg_turns] at hb

/-- **Probe-space filtered mistake contraction (`app_space.tex:52-71`):**
    State-independent concrete `AdaptiveBatchProtocol` (`probeSpaceBlockStageProto`, depending ONLY on
    `V, z, p, Δ, k, σ, hashed` — NEVER on `ρ`!) combining `pilotOrderStatProto`,
    `filtered_effect_sum_bound`, `filtered_alarm_flip_count`, `HashedFeedbackRateSpec`, and
    `lem_interval_stage_quantum` to achieve `E Φ_{k+1} ≤ Φ_k / q + 66 M / X` for ALL `ρ : MState (QubitVec n)`
    with `transcriptCopies ≤ 4096 (1 + k_q) + C_hash q^2 (g + 1)^3` batches! -/
theorem mistake_contraction_step_probe_space {n M L k_q X K D : ℕ} {w : ℝ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hw0 : 0 < w) (hw2 : w ≤ 2) (hkq : 1 ≤ k_q)
    (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hK_bound : 256 * Real.logb 2 ((2 ^ k_q : ℕ) : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ)
    (hcouple : ∀ (ρ : MState (QubitVec n)) (i : Fin M),
      ∃ π : ProbDistribution (Fin D × (Fin K → QubitVec n)),
        probMap Prod.fst π = (samplerPOVM (V i) (hV i)).measure (ρ ⊗ᴹ^ K) ∧
        probMap Prod.snd π = probProdPi (fun _ : Fin K => spectralLaw (O i) ρ) ∧
        probEvent π (fun q => 1 / (2 * Real.sqrt (K : ℝ)) <
            |z q.1 - copyAvgEig K (O i) q.2|) ≤ 1 / (X : ℝ))
    (p : Fin M → ℝ) (k : ℕ) (σ : PeelingSigns M)
    (hashed : HashedFeedbackRateSpec) :
    let q : ℕ := 2 ^ k_q
    let Δ : ℝ := w / (4 * ((L : ℝ) + 1))
    let P_stage := probeSpaceBlockStageProto hn hM hK hkq hX V hV z p Δ k σ hashed
    (∀ tr : AdaptiveBatchProtocol.Transcript P_stage,
      (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
        (4096 * (1 + k_q) : ℝ) + hashed.C_hash * (q : ℝ) ^ 2 * ((Nat.clog 2 (X ^ 2) : ℝ) + 1) ^ 3) ∧
    (∀ ρ : MState (QubitVec n),
      let p_read : Fin M → ProbDistribution (Fin D) := fun i => (samplerPOVM (V i) (hV i)).measure (ρ ⊗ᴹ^ K)
      let Φ_k : ℝ := stagePotential p_read z p Δ k (signsToReal σ)
      probExpect (AdaptiveBatchProtocol.protocolLaw P_stage (ρ ⊗ᴹ^ K))
        (fun σ' => stagePotential p_read z p Δ (k + 1) (signsToReal σ')) ≤
        Φ_k / (q : ℝ) + 66 * (M : ℝ) / (X : ℝ)) := by
  intro q Δ P_stage
  refine ⟨probeSpaceBlockStageProto_copies_real_le hn hM hK hkq hX V hV z p Δ k σ hashed, fun ρ => ?_⟩
  intro p_read Φ_k
  have hM_pos : 0 < M := by omega
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hX1 : 1 ≤ X := by
    have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M hM_pos
    omega
  have hX256 : 256 ≤ X := by
    have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M hM_pos
    omega
  have hq2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq
    simpa [q] using this
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  let ω := ρ ⊗ᴹ^ K
  let E : Fin M → HermitianMat (Fin K → QubitVec n) ℂ :=
    fun i => compiledEffect (b := 0) V hV (stageAccTable z p Δ k σ) i
  have hE0 : ∀ i, 0 ≤ E i := fun i =>
    (compiledEffect_bounds V hV _ (stageAccTable_le_one z p Δ k σ) i).1
  have hE1 : ∀ i, E i ≤ 1 := fun i =>
    (compiledEffect_bounds V hV _ (stageAccTable_le_one z p Δ k σ) i).2
  have hE_exp : ∀ i, ω.exp_val (E i) = stageAlarmProb p_read z p Δ k (signsToReal σ) i :=
    fun i => compiledEffect_exp_val_eq_stageAlarmProb V hV ω z p Δ k σ i
  let P : HermitianMat (Fin K → QubitVec n) ℂ := ((M : ℝ)⁻¹) • ∑ i : Fin M, E i
  have hfilt := filtered_effect_ops_of_effects hM E hE0 hE1
  have hP0 : 0 ≤ P := hfilt.1
  have hP1 : P ≤ 1 := hfilt.2.1
  have hA_eq_Φ : (M : ℝ) * ω.exp_val P = Φ_k := by
    have hexp_sum : ω.exp_val (∑ i : Fin M, E i) = ∑ i : Fin M, ω.exp_val (E i) := by
      unfold MState.exp_val
      exact inner_sum _ _ _
    dsimp only [P, Φ_k, stagePotential]
    rw [ω.exp_val_smul, hexp_sum]
    have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    rw [← mul_assoc, mul_inv_cancel₀ hMposR.ne', one_mul]
    exact Finset.sum_congr rfl fun i _ => hE_exp i
  let μ_T := pilotTimeLaw P hP0 hP1 ω hX1 hkq
  have hpil_bd := pilotTimeLaw_bounds hM hX1 hkq P hP0 hP1 ω
  let Q_of : Fin X → HermitianMat (Fin K → QubitVec n) ℂ := fun j_t => hermPow (1 - P) j_t.val
  let R'_of : Fin X → Fin M → HermitianMat (Fin K → QubitVec n) ℂ :=
    fun j_t i => filteredEffect (Q_of j_t) (E i)
  let D'_of : Fin X → Fin M → HermitianMat (Fin K → QubitVec n) ℂ :=
    fun j_t i => (1 / 2 : ℝ) • R'_of j_t i
  let runH : (j_t : Fin X) → HashedFeedbackRateProtocol (R'_of j_t)
      ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)) q X hashed.C_hash hashed.C_star := fun j_t =>
    hashed.run hn hK hM hq2 hX
      (by positivity : (0 : ℝ) < (M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))
      (div_le_self (Nat.cast_nonneg M) (by exact_mod_cast (show 1 ≤ j_t.val + 1 by omega)))
      (R'_of j_t) (D'_of j_t)
      (fun i => (hfilt.2.2 j_t.val).1 i |>.1) (fun i => (hfilt.2.2 j_t.val).1 i |>.2)
      (fun _ => rfl) (hfilt.2.2 j_t.val).2
  let α : Fin M → ℝ := stageAlarmProb p_read z p Δ k (signsToReal σ)
  let N_err : (Fin M → ℝ) → ℝ := fun h_hat =>
    ((Finset.univ.filter (fun i : Fin M => (7 / 32 : ℝ) ≤ |h_hat i - α i / 2|)).card : ℝ)
  -- Conditional on `j_t`, bound `E[N_err | j_t] ≤ 2^(-14) W / q + #{i : |b'_i - b_i| > 1/16} + M / X`
  have hcond_Nerr : ∀ j_t : Fin X,
      probExpect (AdaptiveBatchProtocol.transcriptLaw (runH j_t).proto (AdaptiveBatchProtocol.iidSupply ω))
        (fun tr => N_err (AdaptiveBatchProtocol.transcriptOut tr)) ≤
        (2 : ℝ) ^ (-(14 : ℤ)) * ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)) / (q : ℝ) +
        ((Finset.univ.filter (fun i : Fin M =>
          (1 / 16 : ℝ) < |ω.exp_val (R'_of j_t i) - ω.exp_val (E i) / 2|)).card : ℝ) +
        (M : ℝ) / (X : ℝ) := by
    intro j_t
    have hpt : ∀ tr : AdaptiveBatchProtocol.Transcript (runH j_t).proto,
        N_err (AdaptiveBatchProtocol.transcriptOut tr) ≤
          64 * (∑ i : Fin M, ((((runH j_t).replay tr).apply ω).exp_val (R'_of j_t i) - ω.exp_val (R'_of j_t i)) ^ 2) +
          ((Finset.univ.filter (fun i : Fin M =>
            (1 / 16 : ℝ) < |ω.exp_val (R'_of j_t i) - ω.exp_val (E i) / 2|)).card : ℝ) +
          (∑ i : Fin M, if (1 / 32 : ℝ) < |AdaptiveBatchProtocol.transcriptOut tr i -
              (((runH j_t).replay tr).apply ω).exp_val (R'_of j_t i)| then (1 : ℝ) else 0) := by
      intro tr
      dsimp only [N_err]
      rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases herr : (7 / 32 : ℝ) ≤ |AdaptiveBatchProtocol.transcriptOut tr i - α i / 2|
      · simp only [herr, ↓reduceIte, Nat.cast_one]
        by_cases h1 : (1 / 16 : ℝ) < |ω.exp_val (R'_of j_t i) - ω.exp_val (E i) / 2|
        · simp only [h1, ↓reduceIte, Nat.cast_one]
          have ha : 0 ≤ 64 * ((((runH j_t).replay tr).apply ω).exp_val (R'_of j_t i) - ω.exp_val (R'_of j_t i)) ^ 2 := by
            positivity
          have hb : (0 : ℝ) ≤ if (1 / 32 : ℝ) < |AdaptiveBatchProtocol.transcriptOut tr i -
              (((runH j_t).replay tr).apply ω).exp_val (R'_of j_t i)| then 1 else 0 := by
            split_ifs <;> norm_num
          linarith
        · simp only [h1, ↓reduceIte, Nat.cast_zero, add_zero]
          by_cases h2 : (1 / 32 : ℝ) < |AdaptiveBatchProtocol.transcriptOut tr i -
              (((runH j_t).replay tr).apply ω).exp_val (R'_of j_t i)|
          · simp only [h2, ↓reduceIte]
            have ha : 0 ≤ 64 * ((((runH j_t).replay tr).apply ω).exp_val (R'_of j_t i) - ω.exp_val (R'_of j_t i)) ^ 2 := by
              positivity
            linarith
          · simp only [h2, ↓reduceIte, add_zero]
            push Not at h1 h2
            have htri : |AdaptiveBatchProtocol.transcriptOut tr i - α i / 2| ≤
                |AdaptiveBatchProtocol.transcriptOut tr i - (((runH j_t).replay tr).apply ω).exp_val (R'_of j_t i)| +
                |(((runH j_t).replay tr).apply ω).exp_val (R'_of j_t i) - ω.exp_val (R'_of j_t i)| +
                |ω.exp_val (R'_of j_t i) - ω.exp_val (E i) / 2| := by
              dsimp only [α]; rw [← hE_exp i]
              have h1t := abs_add_le
                (AdaptiveBatchProtocol.transcriptOut tr i - (((runH j_t).replay tr).apply ω).exp_val (R'_of j_t i))
                ((((runH j_t).replay tr).apply ω).exp_val (R'_of j_t i) - ω.exp_val (E i) / 2)
              have h2t := abs_add_le
                ((((runH j_t).replay tr).apply ω).exp_val (R'_of j_t i) - ω.exp_val (R'_of j_t i))
                (ω.exp_val (R'_of j_t i) - ω.exp_val (E i) / 2)
              simp only [sub_add_sub_cancel] at h1t h2t
              linarith
            have hdiff : (1 / 8 : ℝ) ≤
                |(((runH j_t).replay tr).apply ω).exp_val (R'_of j_t i) - ω.exp_val (R'_of j_t i)| := by linarith
            have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) hdiff 2
            rw [sq_abs] at hsq; norm_num at hsq; linarith
      · simp only [herr, ↓reduceIte, Nat.cast_zero]
        have ha : 0 ≤ 64 * ((((runH j_t).replay tr).apply ω).exp_val (R'_of j_t i) - ω.exp_val (R'_of j_t i)) ^ 2 := by
          positivity
        have hb : (0 : ℝ) ≤ ((if (1 / 16 : ℝ) < |ω.exp_val (R'_of j_t i) - ω.exp_val (E i) / 2| then 1 else 0 : ℕ) : ℝ) := by
          positivity
        have hc : (0 : ℝ) ≤ if (1 / 32 : ℝ) < |AdaptiveBatchProtocol.transcriptOut tr i -
            (((runH j_t).replay tr).apply ω).exp_val (R'_of j_t i)| then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
    have hexp := probExpect_mono
      (AdaptiveBatchProtocol.transcriptLaw (runH j_t).proto (AdaptiveBatchProtocol.iidSupply ω)) hpt
    rw [probExpect_add, probExpect_add, probExpect_smul, probExpect_const] at hexp
    have hmse := (runH j_t).hmse ω
    have h64 : 64 * ((2 : ℝ) ^ (-(20 : ℤ)) * ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)) / (q : ℝ)) =
        (2 : ℝ) ^ (-(14 : ℤ)) * ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)) / (q : ℝ) := by
      have : (64 : ℝ) * (2 : ℝ) ^ (-(20 : ℤ)) = (2 : ℝ) ^ (-(14 : ℤ)) := by norm_num
      calc 64 * ((2 : ℝ) ^ (-(20 : ℤ)) * ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)) / (q : ℝ))
          = (64 * (2 : ℝ) ^ (-(20 : ℤ))) * ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)) / (q : ℝ) := by ring
        _ = (2 : ℝ) ^ (-(14 : ℤ)) * ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)) / (q : ℝ) := by rw [this]
    have htail_sum :
        probExpect (AdaptiveBatchProtocol.transcriptLaw (runH j_t).proto (AdaptiveBatchProtocol.iidSupply ω))
          (fun tr => ∑ i : Fin M, if (1 / 32 : ℝ) < |AdaptiveBatchProtocol.transcriptOut tr i -
              (((runH j_t).replay tr).apply ω).exp_val (R'_of j_t i)| then (1 : ℝ) else 0) ≤
        (M : ℝ) / (X : ℝ) := by
      have hswap : probExpect (AdaptiveBatchProtocol.transcriptLaw (runH j_t).proto (AdaptiveBatchProtocol.iidSupply ω))
          (fun tr => ∑ i : Fin M, if (1 / 32 : ℝ) < |AdaptiveBatchProtocol.transcriptOut tr i -
              (((runH j_t).replay tr).apply ω).exp_val (R'_of j_t i)| then (1 : ℝ) else 0) =
          ∑ i : Fin M, probEvent (AdaptiveBatchProtocol.transcriptLaw (runH j_t).proto (AdaptiveBatchProtocol.iidSupply ω))
            (fun tr => (1 / 32 : ℝ) < |AdaptiveBatchProtocol.transcriptOut tr i -
              (((runH j_t).replay tr).apply ω).exp_val (R'_of j_t i)|) := by
        unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [probEvent_eq_expect]; rfl
      rw [hswap]
      calc ∑ i : Fin M, probEvent (AdaptiveBatchProtocol.transcriptLaw (runH j_t).proto (AdaptiveBatchProtocol.iidSupply ω))
              (fun tr => (1 / 32 : ℝ) < |AdaptiveBatchProtocol.transcriptOut tr i -
                (((runH j_t).replay tr).apply ω).exp_val (R'_of j_t i)|)
          ≤ ∑ _i : Fin M, (1 / (X : ℝ)) := Finset.sum_le_sum fun i _ => (runH j_t).htail ω i
        _ = (M : ℝ) / (X : ℝ) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
    linarith [mul_le_mul_of_nonneg_left hmse (by norm_num : (0 : ℝ) ≤ 64)]
  -- Average over the pilot `j_t ~ μ_T` using `filtered_alarm_flip_count` Parts (3)-(5)
  have hflip_exp :
      probExpect μ_T (fun j_t : Fin X =>
        ((Finset.univ.filter (fun i : Fin M =>
          (1 / 16 : ℝ) < |ω.exp_val (R'_of j_t i) - ω.exp_val (E i) / 2|)).card : ℝ)) ≤
      Φ_k / (32 * (q : ℝ)) := by
    have hfaf := filtered_alarm_flip_count (T := 1) hM le_rfl E hE0 hE1 ω
    have hcnt_bd : ∀ j_t : Fin X,
        ((1 - ω.exp_val (hermPow (1 - P) (2 * j_t.val)) ≤ 1 / 256 →
          ((Finset.univ.filter (fun i : Fin M =>
            (1 / 16 : ℝ) < |ω.exp_val (R'_of j_t i) - ω.exp_val (E i) / 2|)).card : ℝ) ≤ 0) ∧
         ((Finset.univ.filter (fun i : Fin M =>
            (1 / 16 : ℝ) < |ω.exp_val (R'_of j_t i) - ω.exp_val (E i) / 2|)).card : ℝ) ≤
          16 * ((M : ℝ) * ω.exp_val P)) := by
      intro j_t
      have hfj := (filtered_alarm_flip_count (T := j_t.val + 1) hM (by omega) E hE0 hE1 ω).2.2.1
        (1 - ω.exp_val (hermPow (1 - P) (2 * j_t.val))) le_rfl
      refine ⟨fun hle => ?_, ?_⟩
      · have h0 := hfj.1 hle
        have hrew : (Finset.univ.filter (fun i : Fin M =>
            (1 / 16 : ℝ) < |ω.exp_val (R'_of j_t i) - ω.exp_val (E i) / 2|)).card = 0 := by
          simpa [R'_of, Q_of, P] using h0
        rw [hrew]; norm_num
      · simpa [R'_of, Q_of, P] using hfj.2
    have h4 := hfaf.2.2.2.1 μ_T (fun j_t => 1 - ω.exp_val (hermPow (1 - P) (2 * j_t.val)))
      (fun j_t => ((Finset.univ.filter (fun i : Fin M =>
        (1 / 16 : ℝ) < |ω.exp_val (R'_of j_t i) - ω.exp_val (E i) / 2|)).card : ℝ))
      hq_pos hcnt_bd hpil_bd.2
    rw [hA_eq_Φ] at h4; exact h4
  -- Combine with `lem_interval_stage_quantum` Part (2)
  have hstage := (lem_interval_stage_quantum hw0 hw2 hq2 hX256 hK_bound ρ O hO p_read z (hcouple ρ) p).2
  have hcond_phi : ∀ j_t : Fin X,
      probExpect (AdaptiveBatchProtocol.protocolLaw (protoMapOut (nextPeelingSigns σ) (runH j_t).proto) ω)
        (fun σ' => stagePotential p_read z p Δ (k + 1) (signsToReal σ')) ≤
      Φ_k / (2 * (q : ℝ)) +
      (2 : ℝ) ^ (-(14 : ℤ)) * ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)) / (q : ℝ) +
      ((Finset.univ.filter (fun i : Fin M =>
        (1 / 16 : ℝ) < |ω.exp_val (R'_of j_t i) - ω.exp_val (E i) / 2|)).card : ℝ) +
      3 * (M : ℝ) / (X : ℝ) := by
    intro j_t
    unfold AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw
    rw [probExpect_map, probExpect_transcriptLaw_protoMapOut
      (h := fun s => stagePotential p_read z p Δ (k + 1) (signsToReal s))]
    have hpt : ∀ tr : AdaptiveBatchProtocol.Transcript (runH j_t).proto,
        stagePotential p_read z p Δ (k + 1) (signsToReal (nextPeelingSigns σ (AdaptiveBatchProtocol.transcriptOut tr))) ≤
        Φ_k / (2 * (q : ℝ)) + N_err (AdaptiveBatchProtocol.transcriptOut tr) + 2 * (M : ℝ) / (X : ℝ) := by
      intro tr; rw [signsToReal_nextPeelingSigns]
      exact hstage k (signsToReal σ) (AdaptiveBatchProtocol.transcriptOut tr) (signsToReal_pm1 σ)
    have hexp := probExpect_mono
      (AdaptiveBatchProtocol.transcriptLaw (runH j_t).proto (AdaptiveBatchProtocol.iidSupply ω)) hpt
    rw [probExpect_add, probExpect_add, probExpect_const, probExpect_const] at hexp
    have h3 : (M : ℝ) / (X : ℝ) + 2 * (M : ℝ) / (X : ℝ) = 3 * (M : ℝ) / (X : ℝ) := by ring
    linarith [hcond_Nerr j_t]
  have hPlaw : AdaptiveBatchProtocol.protocolLaw P_stage ω =
      probMap Prod.snd (probBind μ_T fun j_t =>
        AdaptiveBatchProtocol.protocolLaw (protoMapOut (nextPeelingSigns σ) (runH j_t).proto) ω) := by
    dsimp only [P_stage]
    unfold probeSpaceBlockStageProto AdaptiveBatchProtocol.protocolLaw
    rw [outputLaw_protoBind]
    have hpil_law : AdaptiveBatchProtocol.outputLaw (pilotOrderStatProto P hP0 hP1 hX1 k_q)
        (AdaptiveBatchProtocol.iidSupply ω) = μ_T :=
      pilotOrderStatProto_protocolLaw_eq P hP0 hP1 hX1 hkq ω
    rw [hpil_law]
  change probExpect (AdaptiveBatchProtocol.protocolLaw P_stage ω) _ ≤ _
  rw [hPlaw, probExpect_map, probExpect_bind]
  have hstep1 : probExpect μ_T (fun j_t =>
      probExpect (AdaptiveBatchProtocol.protocolLaw (protoMapOut (nextPeelingSigns σ) (runH j_t).proto) ω)
        (fun σ' => stagePotential p_read z p Δ (k + 1) (signsToReal σ'))) ≤
      Φ_k / (2 * (q : ℝ)) +
      (2 : ℝ) ^ (-(14 : ℤ)) * (probExpect μ_T (fun j_t : Fin X => (M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))) / (q : ℝ) +
      probExpect μ_T (fun j_t : Fin X =>
        ((Finset.univ.filter (fun i : Fin M =>
          (1 / 16 : ℝ) < |ω.exp_val (R'_of j_t i) - ω.exp_val (E i) / 2|)).card : ℝ)) +
      3 * (M : ℝ) / (X : ℝ) := by
    have h1 : probExpect μ_T (fun j_t =>
        probExpect (AdaptiveBatchProtocol.protocolLaw (protoMapOut (nextPeelingSigns σ) (runH j_t).proto) ω)
          (fun σ' => stagePotential p_read z p Δ (k + 1) (signsToReal σ'))) ≤
        probExpect μ_T (fun j_t : Fin X =>
          Φ_k / (2 * (q : ℝ)) +
          (2 : ℝ) ^ (-(14 : ℤ)) * ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)) / (q : ℝ) +
          ((Finset.univ.filter (fun i : Fin M =>
            (1 / 16 : ℝ) < |ω.exp_val (R'_of j_t i) - ω.exp_val (E i) / 2|)).card : ℝ) +
          3 * (M : ℝ) / (X : ℝ)) :=
      probExpect_mono μ_T hcond_phi
    rw [probExpect_add, probExpect_add, probExpect_add, probExpect_const, probExpect_const] at h1
    have hscale : probExpect μ_T (fun j_t : Fin X =>
        (2 : ℝ) ^ (-(14 : ℤ)) * ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)) / (q : ℝ)) =
        (2 : ℝ) ^ (-(14 : ℤ)) * (probExpect μ_T (fun j_t : Fin X => (M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))) / (q : ℝ) := by
      have hrew : (fun j_t : Fin X => (2 : ℝ) ^ (-(14 : ℤ)) * ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)) / (q : ℝ)) =
          fun j_t : Fin X => ((2 : ℝ) ^ (-(14 : ℤ)) / (q : ℝ)) * ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)) := by
        funext j_t; ring
      rw [hrew, probExpect_smul]; ring
    linarith
  have h5 := (filtered_alarm_flip_count (T := 1) hM le_rfl E hE0 hE1 ω).2.2.2.2
    hqR hX_pos hpil_bd.1
  rw [hA_eq_Φ] at h5
  change (2 : ℝ) ^ (-(14 : ℤ)) * (probExpect μ_T (fun j : Fin X => (M : ℝ) / ((j.val + 1 : ℕ) : ℝ))) / (q : ℝ) +
      Φ_k / (32 * (q : ℝ)) + (M : ℝ) / (X : ℝ) ≤ Φ_k / (2 * (q : ℝ)) + 2 * (M : ℝ) / (X : ℝ) at h5
  have hhalf : Φ_k / (2 * (q : ℝ)) + Φ_k / (2 * (q : ℝ)) = Φ_k / (q : ℝ) := by ring
  have hMX_nn : 0 ≤ (M : ℝ) / (X : ℝ) := by positivity
  have h66 : 4 * (M : ℝ) / (X : ℝ) ≤ 66 * (M : ℝ) / (X : ℝ) := by
    have : 4 * (M : ℝ) / (X : ℝ) = 4 * ((M : ℝ) / (X : ℝ)) := by ring
    have : 66 * (M : ℝ) / (X : ℝ) = 66 * ((M : ℝ) / (X : ℝ)) := by ring
    linarith
  have hMX_eq : 3 * (M : ℝ) / (X : ℝ) + 2 * (M : ℝ) / (X : ℝ) - (M : ℝ) / (X : ℝ) = 4 * (M : ℝ) / (X : ℝ) := by ring
  dsimp only
  linarith

/-- Opaque lifted single-stage probe-space protocol on single-copy states `QubitVec n` (batch bound `B_s`). -/
private def probeSpaceStageProto {n M k_q X K D B_s : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hB : 1 * K ≤ B_s)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (hashed : HashedFeedbackRateSpec) :
    AdaptiveBatchProtocol (QubitVec n) (PeelingSigns M) B_s :=
  protoLiftBlock K hB (probeSpaceBlockStageProto hn hM hK hkq hX V hV z p Δ k σ hashed)

private lemma probeSpaceStageProto_copies_le {n M k_q X K D B_s : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hB : 1 * K ≤ B_s)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (hashed : HashedFeedbackRateSpec)
    (tr : AdaptiveBatchProtocol.Transcript (probeSpaceStageProto hn hM hK hkq hX hB V hV z p Δ k σ hashed)) :
    (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
      ((4096 * (1 + k_q) : ℝ) +
        hashed.C_hash * ((2 ^ k_q : ℕ) : ℝ) ^ 2 * ((Nat.clog 2 (X ^ 2) : ℝ) + 1) ^ 3) * (K : ℝ) := by
  unfold probeSpaceStageProto at tr ⊢
  exact transcriptCopies_protoLiftBlock_real_le K hB _
    (probeSpaceBlockStageProto_copies_real_le hn hM hK hkq hX V hV z p Δ k σ hashed) tr

private lemma probeSpaceStageProto_contract {n M L k_q X K D B_s : ℕ} {w : ℝ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hw0 : 0 < w) (hw2 : w ≤ 2) (hkq : 1 ≤ k_q)
    (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hK_bound : 256 * Real.logb 2 ((2 ^ k_q : ℕ) : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
    (hB : 1 * K ≤ B_s)
    (ρ : MState (QubitVec n)) (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ)
    (hcouple : ∀ (ρ' : MState (QubitVec n)) (i : Fin M),
      ∃ π : ProbDistribution (Fin D × (Fin K → QubitVec n)),
        probMap Prod.fst π = (samplerPOVM (V i) (hV i)).measure (ρ' ⊗ᴹ^ K) ∧
        probMap Prod.snd π = probProdPi (fun _ : Fin K => spectralLaw (O i) ρ') ∧
        probEvent π (fun q => 1 / (2 * Real.sqrt (K : ℝ)) <
            |z q.1 - copyAvgEig K (O i) q.2|) ≤ 1 / (X : ℝ))
    (p : Fin M → ℝ) (Δ : ℝ) (hΔ : Δ = w / (4 * ((L : ℝ) + 1))) (k : ℕ) (σ : PeelingSigns M)
    (hashed : HashedFeedbackRateSpec) :
    let p_read : Fin M → ProbDistribution (Fin D) := fun i => (samplerPOVM (V i) (hV i)).measure (ρ ⊗ᴹ^ K)
    probExpect (AdaptiveBatchProtocol.protocolLaw (probeSpaceStageProto hn hM hK hkq hX hB V hV z p Δ k σ hashed) ρ)
      (fun σ' => stagePotential p_read z p Δ (k + 1) (signsToReal σ')) ≤
      stagePotential p_read z p Δ k (signsToReal σ) / ((2 ^ k_q : ℕ) : ℝ) + 66 * (M : ℝ) / (X : ℝ) := by
  subst hΔ
  intro p_read
  unfold probeSpaceStageProto
  rw [protocolLaw_protoLiftBlock]
  exact (mistake_contraction_step_probe_space hn hM hK hw0 hw2 hkq hX hK_bound
    O hO V hV z hcouple p k σ hashed).2 ρ

/-- Assemble a concrete state-independent single-run probe-space `AdaptiveBatchProtocol` from any
    state-independent family of level projective-phase samplers. -/
private lemma probeSpace_single_run_protocol_of_samplers {n M k_q : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (W_of : Fin (peelingLevels ε) → Type)
    [∀ j, Fintype (W_of j)] [∀ j, DecidableEq (W_of j)] [∀ j, Zero (W_of j)]
    (D_of : Fin (peelingLevels ε) → ℕ) [∀ j, NeZero (D_of j)]
    (V_of : (j : Fin (peelingLevels ε)) → Fin M →
      Matrix ((W_of j × Fin (D_of j)) × (Fin (peelingK M k_q j.val (peelingLevels ε - 1 - j.val)) → QubitVec n))
        ((W_of j × Fin (D_of j)) × (Fin (peelingK M k_q j.val (peelingLevels ε - 1 - j.val)) → QubitVec n)) ℂ)
    (hV_of : ∀ j i, V_of j i ∈ Matrix.unitaryGroup _ ℂ)
    (z_of : (j : Fin (peelingLevels ε)) → Fin (D_of j) → ℝ)
    (hcp_of : ∀ (j : Fin (peelingLevels ε)) (ρ : MState (QubitVec n)) (i : Fin M),
      let l := peelingLevels ε - 1 - j.val
      ∃ π : ProbDistribution (Fin (D_of j) × (Fin (peelingK M k_q j.val l) → QubitVec n)),
        probMap Prod.fst π = (samplerPOVM (V_of j i) (hV_of j i)).measure (ρ ⊗ᴹ^ peelingK M k_q j.val l) ∧
        probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent π (fun p => 1 / (2 * Real.sqrt (peelingK M k_q j.val l : ℝ)) <
            |z_of j p.1 - copyAvgEig (peelingK M k_q j.val l) (O i) p.2|) ≤
          1 / (peelingX M l : ℝ))
    (hashed : HashedFeedbackRateSpec) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let g_of : ℕ → ℕ := fun l => Nat.clog 2 ((peelingX M l) ^ 2)
    let stageBatches : ℕ → ℝ := fun l =>
      (4096 * (1 + k_q) : ℝ) + hashed.C_hash * (q : ℝ) ^ 2 * ((g_of l : ℝ) + 1) ^ 3
    ∃ (B_s : ℕ) (P_one : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_s),
      (B_s : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ tr : AdaptiveBatchProtocol.Transcript P_one,
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          ∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
            stageBatches (J - 1 - j.val) * (peelingK M k_q j.val (J - 1 - j.val) : ℝ)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.protocolLaw P_one ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2)) := by
  intro J q g_of stageBatches
  let B_s : ℕ := Finset.univ.sup (fun j : Fin J => peelingK M k_q j.val (J - 1 - j.val))
  have hB_ge : ∀ j : Fin J, 1 * peelingK M k_q j.val (J - 1 - j.val) ≤ B_s := fun j => by
    rw [one_mul]; exact Finset.le_sup (f := fun j : Fin J => peelingK M k_q j.val (J - 1 - j.val)) (Finset.mem_univ j)
  have hX_ge : ∀ l : ℕ, 2 ^ 12 * M ^ 3 ≤ peelingX M l := fun l => by
    have h1 := (peelingX_ge_bounds M l).1
    have h2l : 1 ≤ 2 ^ l := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  let stageProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M k_q (J - 1 - j.val)) → PeelingSigns M →
      AdaptiveBatchProtocol (QubitVec n) (PeelingSigns M) B_s := fun j hist k σ =>
    probeSpaceStageProto hn hM (Nat.one_le_pow _ _ (by norm_num)) hkq (hX_ge (J - 1 - j.val))
      (hB_ge j) (V_of j) (hV_of j) (z_of j) (peelingMidAt j.val hist)
      (peelingDelta M k_q j.val (J - 1 - j.val)) k.val σ hashed
  let lvlProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      AdaptiveBatchProtocol (QubitVec n) (PeelingSigns M) B_s := fun j hist =>
    protoIterStage (fun _ => true) (peelingStages M k_q (J - 1 - j.val)) (stageProto j hist)
  let P_one : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_s :=
    protoIterLevels J lvlProto
  have hbatch := (peeling_fresh_resource_bounds hM hε0 hε1 hMeps2 hkq hkq_le le_rfl).1
  have hlogq_pos : 0 < Real.logb 2 (q : ℝ) := by
    dsimp only [q]; push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    exact Nat.cast_pos.mpr (by omega)
  refine ⟨B_s, P_one, ?_, ?_, ?_⟩
  · refine nat_sup_cast_le (fun j : Fin J => peelingK M k_q j.val (J - 1 - j.val)) ?_ hbatch
    have : 0 ≤ paperLog (M : ℝ) := (paperLog_ge_one _).trans' zero_le_one
    positivity
  · intro tr
    refine transcriptCopies_protoIterLevels_real_le J lvlProto
      (fun j => (peelingStages M k_q (J - 1 - j.val) : ℝ) *
        stageBatches (J - 1 - j.val) * (peelingK M k_q j.val (J - 1 - j.val) : ℝ))
      (fun j hist tr_lvl => ?_) tr
    have hst := transcriptCopies_protoIterStage_real_le (fun _ => true)
      (peelingStages M k_q (J - 1 - j.val)) (stageProto j hist)
      (fun _ => stageBatches (J - 1 - j.val) * (peelingK M k_q j.val (J - 1 - j.val) : ℝ))
      (fun k σ tr_st => probeSpaceStageProto_copies_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ tr_st) tr_lvl
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using hst
  · intro ρ
    let p_read : (j : Fin J) → Fin M → ProbDistribution (Fin (D_of j)) := fun j i =>
      (samplerPOVM (V_of j i) (hV_of j i)).measure (ρ ⊗ᴹ^ peelingK M k_q j.val (J - 1 - j.val))
    let stageK : (j : Fin J) → (Fin j.val → PeelingSigns M) →
        Fin (peelingStages M k_q (J - 1 - j.val)) →
        PeelingSigns M → ProbDistribution (PeelingSigns M) := fun j hist k σ =>
      AdaptiveBatchProtocol.protocolLaw (stageProto j hist k σ) ρ
    have hlaw_eq : AdaptiveBatchProtocol.protocolLaw P_one ρ =
        pathLaw J (fun j hist => markovChainLaw (fun _ => true)
          (peelingStages M k_q (J - 1 - j.val)) (stageK j hist)) := by
      unfold P_one lvlProto AdaptiveBatchProtocol.protocolLaw
      rw [outputLaw_protoIterLevels]
      congr 1; funext j hist
      rw [outputLaw_protoIterStage]; rfl
    rw [hlaw_eq]
    refine peeling_multi_level_fail_le hM hε0 hkq (fun j => kq_le_peelingAExp hkq_le _)
      ρ O hO (fun j => Fin (D_of j)) p_read z_of (fun j => hcp_of j ρ) stageK ?_
    intro j hist k σ
    let l := J - 1 - j.val
    have hw := peelingLevels_width_bounds hε0 j.isLt
    have hK_bd := (peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)).2.1
    exact probeSpaceStageProto_contract hn hM (Nat.one_le_pow _ _ (by norm_num))
      hw.2.1 hw.2.2 hkq (hX_ge l) hK_bd (hB_ge j) ρ O hO (V_of j) (hV_of j) (z_of j) (hcp_of j)
      (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) rfl k.val σ hashed

/-- Helper relating `probEvent` of `transcriptOut` under `transcriptLaw` to `probEvent` under `protocolLaw`. -/
private lemma probEvent_transcriptLaw_out_eq_protocolLaw {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (ρ : MState d)
    (Pred : Out → Prop) [DecidablePred Pred] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
      (fun tr => Pred (AdaptiveBatchProtocol.transcriptOut tr)) =
    probEvent (AdaptiveBatchProtocol.protocolLaw P ρ) Pred := by
  rw [probEvent_eq_expect, probEvent_eq_expect]
  unfold AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw
  rw [probExpect_map]

private lemma probEvent_transcriptLaw_protoMapOut_eq {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d]
    [Fintype Out₁] [DecidableEq Out₁] {B : ℕ}
    (g : Out₁ → Out₂) (P : AdaptiveBatchProtocol d Out₁ B) (ρ : MState d)
    (Pred : Out₂ → Prop) [DecidablePred Pred] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (protoMapOut g P) (AdaptiveBatchProtocol.iidSupply ρ))
      (fun tr => Pred (AdaptiveBatchProtocol.transcriptOut tr)) =
    probEvent (AdaptiveBatchProtocol.protocolLaw P ρ) (fun o => Pred (g o)) := by
  rw [probEvent_transcriptLaw_protoMapOut g P (AdaptiveBatchProtocol.iidSupply ρ) Pred]
  exact probEvent_transcriptLaw_out_eq_protocolLaw P ρ (fun o => Pred (g o))

/-- Coordinatewise median post-processing of `2 * k_med + 1` independent peeling runs. -/
def medianAmpProto {n M J B : ℕ} (k_med : ℕ)
    (P_one : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B) :
    AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B :=
  protoMapOut (fun runs i => realMedian (fun r => peelingMidAt J (runs r) i))
    (protoRepeatIndep (2 * k_med + 1) P_one)

private lemma transcriptCopies_medianAmpProto_real_le {n M J B : ℕ} (k_med : ℕ)
    (P_one : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B) {C : ℝ}
    (hC : ∀ tr : AdaptiveBatchProtocol.Transcript P_one, (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ C)
    (tr : AdaptiveBatchProtocol.Transcript (medianAmpProto k_med P_one)) :
    (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ ((2 * k_med + 1 : ℕ) : ℝ) * C :=
  transcriptCopies_protoMapOut_real_le _ _ (transcriptCopies_protoRepeatIndep_real_le (2 * k_med + 1) P_one hC) tr

private lemma probEvent_transcriptLaw_medianAmpProto_eq {n M J B : ℕ} (k_med : ℕ)
    (P_one : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B)
    (ρ : MState (QubitVec n)) (Pred : (Fin M → ℝ) → Prop) [DecidablePred Pred] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (medianAmpProto k_med P_one)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun tr => Pred (AdaptiveBatchProtocol.transcriptOut tr)) =
    probEvent (probProdPi (fun _ : Fin (2 * k_med + 1) => AdaptiveBatchProtocol.protocolLaw P_one ρ))
      (fun runs => Pred (fun i => realMedian (fun r => peelingMidAt J (runs r) i))) := by
  unfold medianAmpProto
  rw [probEvent_transcriptLaw_protoMapOut_eq]
  unfold AdaptiveBatchProtocol.protocolLaw
  rw [outputLaw_protoRepeatIndep]

/-- Coordinatewise median post-processing of `2 * k_med + 1` independent seeded peeling runs. -/
def seededMedianAmpProto {n M J B S : ℕ} (k_med : ℕ)
    (P_one : (Fin S → ℝ) → AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B) :
    (Fin (sumSeeds (2 * k_med + 1) (fun _ => S)) → ℝ) → AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B :=
  seededMapOut (fun runs i => realMedian (fun r => peelingMidAt J (runs r) i))
    (seededRepeatIndep (2 * k_med + 1) P_one)

private lemma transcriptCopies_seededMedianAmpProto_real_le {n M J B S : ℕ} (k_med : ℕ)
    (P_one : (Fin S → ℝ) → AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B) {C : ℝ}
    (hC : ∀ u (tr : AdaptiveBatchProtocol.Transcript (P_one u)),
      (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ C)
    (u : Fin (sumSeeds (2 * k_med + 1) (fun _ => S)) → ℝ)
    (tr : AdaptiveBatchProtocol.Transcript (seededMedianAmpProto k_med P_one u)) :
    (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ ((2 * k_med + 1 : ℕ) : ℝ) * C :=
  transcriptCopies_protoMapOut_real_le _ _ (seededRepeatIndep_copies_real_le (2 * k_med + 1) P_one hC u) tr

private lemma probEvent_transcriptLaw_seededMedianAmpProto_eq {n M J B S : ℕ} (k_med : ℕ)
    (P_one : (Fin S → ℝ) → AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B)
    (u : Fin (sumSeeds (2 * k_med + 1) (fun _ => S)) → ℝ)
    (ρ : MState (QubitVec n)) (Pred : (Fin M → ℝ) → Prop) [DecidablePred Pred] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (seededMedianAmpProto k_med P_one u)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun tr => Pred (AdaptiveBatchProtocol.transcriptOut tr)) =
    probEvent (AdaptiveBatchProtocol.protocolLaw (seededRepeatIndep (2 * k_med + 1) P_one u) ρ)
      (fun runs => Pred (fun i => realMedian (fun r => peelingMidAt J (runs r) i))) := by
  unfold seededMedianAmpProto seededMapOut
  exact probEvent_transcriptLaw_protoMapOut_eq _ (seededRepeatIndep (2 * k_med + 1) P_one u) ρ Pred

/-- **Coordinatewise median amplification from `p ≤ 1 / (5 M^2)` (`sec_general_st.tex:166-168`):**
    Amplifies any single-run estimator failing with probability `≤ 1 / (5 M^2)` to failure `≤ δ`
    using `b = 2 * k_med + 1 ≤ 11 * paperLog (M / δ) / paperLog M` independent runs via
    `lem_median_amp_coordwise`. -/
theorem median_amp_runs_of_inv_sq {α : Type} [Fintype α] {M : ℕ} {ε δ : ℝ}
    (hM : 1 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (dist : ProbDistribution α) (est : α → Fin M → ℝ) (μ : Fin M → ℝ)
    (hfail : probEvent dist (fun y => ∃ i : Fin M, ε < |est y i - μ i|) ≤ 1 / (5 * (M : ℝ) ^ 2)) :
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    probEvent (probProdPi (fun _ : Fin (2 * k_med + 1) => dist))
      (fun x => ∃ i : Fin M, ε < |realMedian (fun r => est (x r) i) - μ i|) ≤ δ ∧
    ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ) := by
  intro k_med
  have hPLM_ge1 : 1 ≤ paperLog (M : ℝ) := paperLog_ge_one _
  have hPLM_pos : 0 < paperLog (M : ℝ) := lt_of_lt_of_le zero_lt_one hPLM_ge1
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogδ_nn : 0 ≤ Real.logb 2 (1 / δ) :=
    Real.logb_nonneg one_lt_two ((one_le_div hδ0).mpr hδ1)
  -- Key base bound: `4 / (5 M^2) ≤ 2 ^ (-(paperLog M / 4))` for all `M ≥ 1`
  have hbase : 4 * (1 / (5 * (M : ℝ) ^ 2)) ≤ (2 : ℝ) ^ (-(paperLog (M : ℝ) / 4)) := by
    by_cases hM2 : 2 ≤ M
    · have hM2R : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      have hlogM1 : 1 ≤ Real.logb 2 (M : ℝ) := by
        rw [← Real.logb_self_eq_one one_lt_two]
        exact Real.logb_le_logb_of_le one_lt_two (by norm_num) hM2R
      have hPL_eq : paperLog (M : ℝ) = Real.logb 2 (M : ℝ) := max_eq_right hlogM1
      have h2PL : (2 : ℝ) ^ (-(paperLog (M : ℝ))) = (M : ℝ)⁻¹ := by
        rw [hPL_eq, Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
      have h1 : 4 * (1 / (5 * (M : ℝ) ^ 2)) ≤ (M : ℝ)⁻¹ := by
        rw [inv_eq_one_div, show 4 * (1 / (5 * (M : ℝ) ^ 2)) = 4 / (5 * (M : ℝ) ^ 2) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h2 : (M : ℝ)⁻¹ ≤ (2 : ℝ) ^ (-(paperLog (M : ℝ) / 4)) := by
        rw [← h2PL]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact h1.trans h2
    · have hM_eq : M = 1 := by omega
      subst hM_eq
      have hPL1 : paperLog ((1 : ℕ) : ℝ) = 1 := by simp [paperLog]
      rw [hPL1]
      have hpow4 : (4 * (1 / (5 * ((1 : ℕ) : ℝ) ^ 2))) ^ (4 : ℕ) ≤
          ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 4 : ℝ))) 4,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp : -(1 / 4 : ℝ) * (4 : ℕ) = (-1 : ℝ) := by norm_num
        rw [hexp, Real.rpow_neg_one]
        norm_num
      by_contra hlt; push Not at hlt
      have hstrict : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) <
          (4 * (1 / (5 * ((1 : ℕ) : ℝ) ^ 2))) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
      linarith
  -- Apply `lem_median_amp_coordwise`
  have hmed := lem_median_amp_coordwise k_med M (fun _ => dist) (fun _ => est) μ
    (by positivity : (0 : ℝ) ≤ 1 / (5 * (M : ℝ) ^ 2)) (fun _ => hfail)
  have hfail_le : probEvent (probProdPi (fun _ : Fin (2 * k_med + 1) => dist))
      (fun x => ∃ i : Fin M, ε < |realMedian (fun r => est (x r) i) - μ i|) ≤ δ := by
    refine hmed.trans ?_
    have h4pow : (2 : ℝ) ^ (2 * k_med) * (1 / (5 * (M : ℝ) ^ 2)) ^ (k_med + 1) ≤
        (4 * (1 / (5 * (M : ℝ) ^ 2))) ^ (k_med + 1) := by
      have h2k : (2 : ℝ) ^ (2 * k_med) = (4 : ℝ) ^ k_med := by
        rw [pow_mul]; norm_num
      rw [h2k, mul_pow, pow_succ (4 : ℝ) k_med]
      have h4le : (4 : ℝ) ^ k_med ≤ (4 : ℝ) ^ k_med * 4 := by
        have : (0 : ℝ) ≤ (4 : ℝ) ^ k_med := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right h4le (by positivity)
    have hpow_le : (4 * (1 / (5 * (M : ℝ) ^ 2))) ^ (k_med + 1) ≤
        (2 : ℝ) ^ (-(((k_med + 1 : ℕ) : ℝ) * (paperLog (M : ℝ) / 4))) := by
      calc (4 * (1 / (5 * (M : ℝ) ^ 2))) ^ (k_med + 1)
          ≤ ((2 : ℝ) ^ (-(paperLog (M : ℝ) / 4))) ^ (k_med + 1) :=
            pow_le_pow_left₀ (by positivity) hbase _
        _ = (2 : ℝ) ^ (-(paperLog (M : ℝ) / 4) * ((k_med + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        _ = (2 : ℝ) ^ (-(((k_med + 1 : ℕ) : ℝ) * (paperLog (M : ℝ) / 4))) := by
            congr 1; ring
    have hexp_le : -(((k_med + 1 : ℕ) : ℝ) * (paperLog (M : ℝ) / 4)) ≤ -Real.logb 2 (1 / δ) := by
      have hceil : 4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ) ≤ (k_med : ℝ) := Nat.le_ceil _
      have hmul := (div_le_iff₀ hPLM_pos).mp hceil
      push_cast; linarith
    have h2δ : (2 : ℝ) ^ (-Real.logb 2 (1 / δ)) = δ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      field_simp [hδ0.ne']
    calc (2 : ℝ) ^ (2 * k_med) * (1 / (5 * (M : ℝ) ^ 2)) ^ (k_med + 1)
        ≤ (4 * (1 / (5 * (M : ℝ) ^ 2))) ^ (k_med + 1) := h4pow
      _ ≤ (2 : ℝ) ^ (-(((k_med + 1 : ℕ) : ℝ) * (paperLog (M : ℝ) / 4))) := hpow_le
      _ ≤ (2 : ℝ) ^ (-Real.logb 2 (1 / δ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = δ := h2δ
  -- Run-count bound `2 * k_med + 1 ≤ 11 * paperLog (M / δ) / paperLog M`
  have hruns_le : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ) := by
    have hceil : (k_med : ℝ) ≤ 4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hPL_mono : paperLog (M : ℝ) ≤ paperLog ((M : ℝ) / δ) := by
      unfold paperLog
      refine max_le_max_left 1 (Real.logb_le_logb_of_le one_lt_two (by positivity) ?_)
      exact (le_div_iff₀ hδ0).mpr (by nlinarith)
    have hlogδ_le : Real.logb 2 (1 / δ) ≤ paperLog ((M : ℝ) / δ) := by
      have h1 : Real.logb 2 (1 / δ) ≤ Real.logb 2 ((M : ℝ) / δ) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity)
          (div_le_div_of_nonneg_right hM1 hδ0.le)
      exact h1.trans (logb_two_le_paperLog _)
    rw [le_div_iff₀ hPLM_pos]
    have hmul : (k_med : ℝ) * paperLog (M : ℝ) ≤ 4 * Real.logb 2 (1 / δ) + paperLog (M : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hceil hPLM_pos.le
      have h2 : (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ) + 1) * paperLog (M : ℝ) =
          4 * Real.logb 2 (1 / δ) + paperLog (M : ℝ) := by
        field_simp [hPLM_pos.ne']
      linarith
    push_cast; nlinarith
  exact ⟨hfail_le, hruns_le⟩

/-- State-independent run-count bound for `median_amp_runs_of_inv_sq`. -/
private lemma median_amp_b_runs_le {M : ℕ} {δ : ℝ}
    (hM : 1 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ((2 * Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ)) + 1 : ℕ) : ℝ) ≤
      11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ) := by
  have hdummy : probEvent (ProbDistribution.constant (0 : Fin 1))
      (fun _ => ∃ i : Fin M, (1 : ℝ) < |(0 : ℝ) - 0|) ≤ 1 / (5 * (M : ℝ) ^ 2) := by
    have h0 : probEvent (ProbDistribution.constant (0 : Fin 1))
        (fun _ => ∃ i : Fin M, (1 : ℝ) < |(0 : ℝ) - 0|) = 0 := by
      unfold probEvent; refine Finset.sum_eq_zero fun x hx => ?_
      rcases (Finset.mem_filter.mp hx).2 with ⟨_, hi⟩; norm_num at hi
    rw [h0]; positivity
  exact (median_amp_runs_of_inv_sq (ε := 1) hM hδ0 hδ1 (ProbDistribution.constant (0 : Fin 1))
    (fun _ _ => 0) (fun _ => 0) hdummy).2

/-- **Theorem H.8 (Ideal Unconditional Probe-Space Theorem, `thm:probe-space`, `app_space.tex:1-82`):**
    Completely unconditional (NO `SolovayKitaevSpec`!). Constructs a genuine state-independent
    `AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B_s` BEFORE `∀ ρ : MState (QubitVec n)` using
    `pilotOrderStatProto` + CountSketch filtered tests (`HashedFeedbackRateSpec`) + coordinatewise
    median amplification (`median_amp_runs_of_inv_sq`), achieving:
    - Batch size `B_s ≤ O(ε^{-2} log^2 M / log q)`,
    - Actual `transcriptCopies ≤ O(C_hash * q^2 ε^{-2} log^5 M log(M / δ) / log^2 q)` (including pilots),
    - Total live qubits `O(paperLog C_star * (S + n ε^{-2} log^2 M / log q))`,
    - Full-list accuracy `≤ ε` with failure probability `≤ δ` FOR ALL `ρ : MState (QubitVec n)`. -/
theorem thm_probe_space_ideal_of_engine {n M S k_q : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (hashed : HashedFeedbackRateSpec) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let g_of : ℕ → ℕ := fun l => Nat.clog 2 ((peelingX M l) ^ 2)
    ∃ (B_s : ℕ) (P_s : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B_s),
      -- (1) Batch size `O(ε^{-2} log^2 M / log q)`
      (B_s : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      -- (2) Actual `transcriptCopies` bound `O(C_hash * q^2 ε^{-2} log^5 M log(M / δ) / log^2 q)` (including pilots)
      (∀ tr : AdaptiveBatchProtocol.Transcript P_s,
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      -- (3) Total live qubits `O(S + n ε^{-2} log^2 M / log q)` (batch `n K_j` + `8 k_bins` + `O(S + log(M/ε))`)
      (∀ j : Fin J,
        let l := J - 1 - j.val
        let K_j := peelingK M k_q j.val l
        let k_bins_ub : ℕ := 2 ^ Nat.clog 2 (n * K_j +
          Nat.ceil (Real.logb 2 (hashed.C_star * (q : ℝ) * ((g_of l : ℝ) + 1))))
        ((n * K_j : ℕ) : ℝ) + 8 * (k_bins_ub : ℝ) + 75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε)) ≤
          (2 : ℝ) ^ (40 : ℕ) * paperLog hashed.C_star *
            ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)))) ∧
      -- (4) Full-list accuracy `≤ ε` with failure probability `≤ δ` FOR ALL `ρ`!
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P_s (AdaptiveBatchProtocol.iidSupply ρ))
          (fun tr => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut tr i - ρ.exp_val (O i)|) ≤ δ) := by
  intro J q g_of
  let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
  let b_runs : ℕ := 2 * k_med + 1
  let stageBatches : ℕ → ℝ := fun l =>
    (4096 * (1 + k_q) : ℝ) + hashed.C_hash * (q : ℝ) ^ 2 * ((g_of l : ℝ) + 1) ^ 3
  -- Build state-independent single-run ideal probe-space protocol `P_one`
  let D_of : Fin J → ℕ := fun j =>
    2 ^ Nat.clog 2 ((1 + peelingAExp M (J - 1 - j.val)) *
      2 ^ Nat.clog 2 ⌈64 * Real.sqrt (peelingK M k_q j.val (J - 1 - j.val) : ℝ)⌉₊)
  have hD_pos : ∀ j : Fin J, 0 < D_of j := fun _ => Nat.pow_pos Nat.zero_lt_two
  have : ∀ j : Fin J, NeZero (D_of j) := fun j => ⟨(hD_pos j).ne'⟩
  let V_id : (j : Fin J) → Fin M →
      Matrix ((Unit × Fin (D_of j)) × (Fin (peelingK M k_q j.val (J - 1 - j.val)) → QubitVec n))
        ((Unit × Fin (D_of j)) × (Fin (peelingK M k_q j.val (J - 1 - j.val)) → QubitVec n)) ℂ :=
    fun j i => idealPhaseUnitary (K := peelingK M k_q j.val (J - 1 - j.val)) (O i)
      (2 ^ Nat.clog 2 ⌈64 * Real.sqrt (peelingK M k_q j.val (J - 1 - j.val) : ℝ)⌉₊)
      (1 + peelingAExp M (J - 1 - j.val)) (D_of j) (hD_pos j)
  have hV_id : ∀ (j : Fin J) (i : Fin M), V_id j i ∈ Matrix.unitaryGroup _ ℂ := fun j i =>
    idealPhaseUnitary_unitary (O i) (Nat.pow_pos Nat.zero_lt_two) (by omega)
      (Nat.le_pow_clog (by norm_num) _)
  let z_id : (j : Fin J) → Fin (D_of j) → ℝ := fun j =>
    dyadicPhase (Nat.clog 2 ⌈4 * Real.sqrt (peelingK M k_q j.val (J - 1 - j.val) : ℝ)⌉₊) (D_of j)
  have hcp : ∀ (j : Fin J) (ρ : MState (QubitVec n)) (i : Fin M),
      let l := J - 1 - j.val
      ∃ π : ProbDistribution (Fin (D_of j) × (Fin (peelingK M k_q j.val l) → QubitVec n)),
        probMap Prod.fst π = (samplerPOVM (V_id j i) (hV_id j i)).measure (ρ ⊗ᴹ^ peelingK M k_q j.val l) ∧
        probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent π (fun p => 1 / (2 * Real.sqrt (peelingK M k_q j.val l : ℝ)) <
            |z_id j p.1 - copyAvgEig (peelingK M k_q j.val l) (O i) p.2|) ≤
          1 / (peelingX M l : ℝ) := by
    intro j ρ i l
    have hK1 : 1 ≤ peelingK M k_q j.val l := Nat.one_le_pow _ _ (by norm_num)
    have ha1 : 1 ≤ peelingAExp M l := by unfold peelingAExp; omega
    have hm_ge : 64 * Real.sqrt (peelingK M k_q j.val l : ℝ) ≤
        ((2 ^ Nat.clog 2 ⌈64 * Real.sqrt (peelingK M k_q j.val l : ℝ)⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) _)
    have hs_ge : 4 * Real.sqrt (peelingK M k_q j.val l : ℝ) ≤
        (2 : ℝ) ^ Nat.clog 2 ⌈4 * Real.sqrt (peelingK M k_q j.val l : ℝ)⌉₊ :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) _)
    obtain ⟨⟨π, hπ1, hπ2, hπ_bad⟩, _⟩ :=
      lem_projective_phase_ideal hK1 ha1 hm_ge (Nat.le_pow_clog (by norm_num : 1 < 2) _) hs_ge (O i) (hO i) ρ
    refine ⟨π, hπ1, hπ2, hπ_bad.trans ?_⟩
    have hXpos : (0 : ℝ) < (peelingX M l : ℝ) := by unfold peelingX; positivity
    exact div_le_div_of_nonneg_left zero_le_one hXpos (by unfold peelingX; linarith)
  obtain ⟨B_s, P_one, hBs_bd, hPone_copies, hPone_fail⟩ :=
    probeSpace_single_run_protocol_of_samplers hn hM hε0 hε1 hMeps2 hkq hkq_le O hO
      (fun _ => Unit) D_of V_id hV_id z_id hcp hashed
  let P_s : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B_s :=
    medianAmpProto k_med P_one
  have hbatch := (peeling_fresh_resource_bounds hM hε0 hε1 hMeps2 hkq hkq_le le_rfl).1
  have hb_runs_bd := median_amp_b_runs_le hM hδ0 hδ1
  -- Copy bound (Part 2)
  have hlogq : Real.logb 2 (q : ℝ) = (k_q : ℝ) := by
    dsimp only [q]; push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hkq_pos : (0 : ℝ) < (k_q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_eq : ∀ l, g_of l = 2 * peelingAExp M l := by
    intro l
    dsimp only [g_of, peelingX]
    rw [← pow_mul, mul_comm (peelingAExp M l) 2, Nat.clog_pow _ _ (by norm_num : 1 < 2)]
  let a₀ : ℝ := ((12 + 3 * Nat.clog 2 M : ℕ) : ℝ)
  have ha0_bd := peelingAExp_paperLog_bounds hM 0
  have ha0_ge1 : 1 ≤ a₀ := ha0_bd.1
  have ha0_ub : a₀ ≤ 18 * paperLog (M : ℝ) := ha0_bd.2.1
  have hcopies_sum :
      (b_runs : ℝ) * ∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
        stageBatches (J - 1 - j.val) * (peelingK M k_q j.val (J - 1 - j.val) : ℝ) ≤
      (11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 *
        (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2) := by
    have hCh_pos : 0 < hashed.C_hash := lt_of_lt_of_le zero_lt_one hashed.hC_hash
    have hPLMd_nn : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_ge_one _).trans' zero_le_one
    have hsb_le : ∀ l, stageBatches l ≤ 27 * 8193 * hashed.C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3 := by
      intro l
      have hCh1 : 1 ≤ hashed.C_hash := hashed.hC_hash
      have ha12 : (12 : ℝ) ≤ (peelingAExp M l : ℝ) := by
        have : 12 ≤ peelingAExp M l := by unfold peelingAExp; omega
        exact_mod_cast this
      have hg3 : ((g_of l : ℝ) + 1) ^ 3 ≤ 27 * (peelingAExp M l : ℝ) ^ 3 := by
        rw [hg_eq l]; push_cast
        have : 2 * (peelingAExp M l : ℝ) + 1 ≤ 3 * (peelingAExp M l : ℝ) := by linarith
        calc (2 * (peelingAExp M l : ℝ) + 1) ^ 3
            ≤ (3 * (peelingAExp M l : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
          _ = 27 * (peelingAExp M l : ℝ) ^ 3 := by ring
      have hkq_le_q : (k_q : ℝ) ≤ (q : ℝ) := by
        have : k_q ≤ 2 ^ k_q := Nat.le_of_lt Nat.lt_two_pow_self
        exact_mod_cast this
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
        have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq
        exact_mod_cast (show 2 ≤ 2 ^ k_q by omega)
      have hpil_le : (4096 * (1 + k_q) : ℝ) ≤ 8192 * hashed.C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3 := by
        have h1 : (1 + (k_q : ℝ)) ≤ (q : ℝ) ^ 2 := by nlinarith
        have h2 : (1 : ℝ) ≤ hashed.C_hash * (peelingAExp M l : ℝ) ^ 3 :=
          one_le_mul_of_one_le_of_one_le hCh1 (one_le_pow₀ (by linarith))
        have h3 : (4096 * (1 + (k_q : ℝ))) ≤ 4096 * (q : ℝ) ^ 2 := by linarith
        have h4 : (4096 * (q : ℝ) ^ 2) ≤ (4096 * (q : ℝ) ^ 2) * (hashed.C_hash * (peelingAExp M l : ℝ) ^ 3) :=
          le_mul_of_one_le_right (by positivity) h2
        have h5 : (4096 * (q : ℝ) ^ 2) * (hashed.C_hash * (peelingAExp M l : ℝ) ^ 3) =
            4096 * hashed.C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3 := by ring
        have hnn : 0 ≤ hashed.C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3 := by positivity
        linarith
      dsimp only [stageBatches]
      have h2 := mul_le_mul_of_nonneg_left hg3 (by positivity : (0 : ℝ) ≤ hashed.C_hash * (q : ℝ) ^ 2)
      nlinarith
    have hone_sum : ∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          stageBatches (J - 1 - j.val) * (peelingK M k_q j.val (J - 1 - j.val) : ℝ) ≤
        (2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 *
          (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (k_q : ℝ) ^ 2) := by
      have hterm : ∀ j : Fin J,
          (peelingStages M k_q (J - 1 - j.val) : ℝ) * stageBatches (J - 1 - j.val) *
            (peelingK M k_q j.val (J - 1 - j.val) : ℝ) ≤
          ((2 * 27 * 8193 * 18504 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 / (ε ^ 2 * (k_q : ℝ) ^ 2)) *
            ((9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 6) := by
        intro j
        set l := J - 1 - j.val
        have hL := (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le l)).2.2.1
        have hK := (peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)).2.2
        have ha_eq : (peelingAExp M l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.1
        have hsb := hsb_le l
        have hsb_nn : 0 ≤ stageBatches l := by dsimp only [stageBatches]; positivity
        calc (peelingStages M k_q l : ℝ) * stageBatches l * (peelingK M k_q j.val l : ℝ)
            ≤ (2 * (peelingAExp M l : ℝ) / (k_q : ℝ)) *
              (27 * 8193 * hashed.C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3) *
              (18504 * (peelingAExp M l : ℝ) ^ 2 * (9 / 16 : ℝ) ^ l / (ε ^ 2 * (k_q : ℝ))) :=
              mul_le_mul (mul_le_mul hL hsb hsb_nn (by positivity)) hK (by positivity) (by positivity)
          _ = ((2 * 27 * 8193 * 18504 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 / (ε ^ 2 * (k_q : ℝ) ^ 2)) *
              ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6) := by
              rw [ha_eq]; field_simp [hε0.ne', hkq_pos.ne']
      have hsum6 := (geom_poly_sum_bound (d := 6) (by omega) ha0_ge1 J).2.2.2
      calc ∑ j : Fin J, _
          ≤ ((2 * 27 * 8193 * 18504 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 / (ε ^ 2 * (k_q : ℝ) ^ 2)) *
              ∑ l ∈ Finset.range J, ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6) := by
            rw [← sum_fin_rev_eq_range' J, Finset.mul_sum]
            exact Finset.sum_le_sum fun j _ => hterm j
        _ ≤ ((2 * 27 * 8193 * 18504 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 / (ε ^ 2 * (k_q : ℝ) ^ 2)) *
              (20 * (40 : ℝ) ^ 6 * (18 * paperLog (M : ℝ)) ^ 6) :=
            mul_le_mul_of_nonneg_left (hsum6.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) ha0_ub 6) (by positivity))) (by positivity)
        _ = (2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 *
              (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (k_q : ℝ) ^ 2) := by ring
    have hPLM_pos : 0 < paperLog (M : ℝ) := lt_of_lt_of_le zero_lt_one (paperLog_ge_one _)
    rw [hlogq]
    calc (b_runs : ℝ) * ∑ j : Fin J, _
        ≤ (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
          ((2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (k_q : ℝ) ^ 2)) :=
          mul_le_mul hb_runs_bd hone_sum (Finset.sum_nonneg fun _ _ => by dsimp only [stageBatches]; positivity)
            (by positivity)
      _ = (11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (k_q : ℝ) ^ 2) := by
          field_simp [hPLM_pos.ne', hε0.ne', hkq_pos.ne']
  have hPs_copies : ∀ tr : AdaptiveBatchProtocol.Transcript P_s,
      (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
        (11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2) := fun tr =>
    (transcriptCopies_medianAmpProto_real_le k_med P_one hPone_copies tr).trans hcopies_sum
  -- Live qubits bound (Part 4)
  have hlive : ∀ j : Fin J,
      let l := J - 1 - j.val
      let K_j := peelingK M k_q j.val l
      let k_bins_ub : ℕ := 2 ^ Nat.clog 2 (n * K_j +
        Nat.ceil (Real.logb 2 (hashed.C_star * (q : ℝ) * ((g_of l : ℝ) + 1))))
      ((n * K_j : ℕ) : ℝ) + 8 * (k_bins_ub : ℝ) + 75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε)) ≤
        (2 : ℝ) ^ (40 : ℕ) * paperLog hashed.C_star *
          ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) := by
    intro j l K_j k_bins_ub
    have hPLM_ge1 : 1 ≤ paperLog (M : ℝ) := paperLog_ge_one _
    have hPLCs_ge1 : 1 ≤ paperLog hashed.C_star := paperLog_ge_one _
    have hkq_le_PLM : (k_q : ℝ) ≤ paperLog (M : ℝ) := by
      by_cases hM2 : M ≤ 2
      · have h2 : 2 ^ k_q ≤ 2 := by omega
        have hk1 : k_q ≤ 1 := by
          by_contra hgt
          have : 2 ^ 2 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : (k_q : ℝ) ≤ 1 := by exact_mod_cast hk1
        linarith
      · have h2M : 2 ^ k_q ≤ M := by omega
        have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity : (0 : ℝ) < ((2 ^ k_q : ℕ) : ℝ))
          (show ((2 ^ k_q : ℕ) : ℝ) ≤ (M : ℝ) by exact_mod_cast h2M)
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
        exact hlog.trans (logb_two_le_paperLog _)
    have hPLMeps_le : paperLog ((M : ℝ) / ε) ≤
        3 * (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) := by
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : Real.logb 2 ((M : ℝ) / ε) = Real.logb 2 (M : ℝ) + Real.logb 2 (1 / ε) := by
        rw [show (M : ℝ) / ε = (M : ℝ) * (1 / ε) by ring, Real.logb_mul hMpos.ne' (by positivity)]
      have hlog1eps : Real.logb 2 (1 / ε) ≤ 2 / ε ^ 2 := by
        have h2 := logb_two_le_two_mul ((one_le_div hε0).mpr hε1)
        have heps2 : 1 / ε ≤ 1 / ε ^ 2 := by
          rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]; nlinarith
        have h2rew : 2 * (1 / ε ^ 2) = 2 / ε ^ 2 := by ring
        linarith
      have hPLM_div : paperLog (M : ℝ) ≤ (paperLog (M : ℝ)) ^ 2 / (k_q : ℝ) := by
        rw [le_div_iff₀ hkq_pos]; nlinarith
      have h1_div : 1 ≤ (paperLog (M : ℝ)) ^ 2 / (k_q : ℝ) := hPLM_ge1.trans hPLM_div
      have hPLM_eps : paperLog (M : ℝ) ≤ (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * (k_q : ℝ)) := by
        have hεsq : ε ^ 2 ≤ 1 := by nlinarith
        have := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (paperLog (M : ℝ)) ^ 2)
          (by positivity : 0 < ε ^ 2 * (k_q : ℝ)) (by nlinarith : ε ^ 2 * (k_q : ℝ) ≤ (k_q : ℝ))
        exact hPLM_div.trans this
      have h2eps : 2 / ε ^ 2 ≤ 2 * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * (k_q : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h1_div (by positivity : (0 : ℝ) ≤ 2 / ε ^ 2)
        have hrew : (2 / ε ^ 2) * ((paperLog (M : ℝ)) ^ 2 / (k_q : ℝ)) =
            2 * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * (k_q : ℝ)) := by ring
        linarith
      have hbase : paperLog ((M : ℝ) / ε) ≤ 3 * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * (k_q : ℝ)) := by
        have h3rew : (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * (k_q : ℝ)) +
            2 * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * (k_q : ℝ)) =
            3 * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * (k_q : ℝ)) := by ring
        have h0nn : 0 ≤ 2 * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * (k_q : ℝ)) := by positivity
        change max 1 (Real.logb 2 ((M : ℝ) / ε)) ≤ 3 * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * (k_q : ℝ))
        refine max_le ?_ ?_
        · linarith
        · rw [h1]; linarith [logb_two_le_paperLog (M : ℝ)]
      rw [hlogq]
      calc paperLog ((M : ℝ) / ε)
          ≤ 3 * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * (k_q : ℝ)) := hbase
        _ ≤ (n : ℝ) * (3 * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * (k_q : ℝ))) :=
            le_mul_of_one_le_left (by positivity) hn1
        _ = 3 * (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * (k_q : ℝ)) := by ring
    -- Bound `k_bins_ub ≤ 2 * (n * K_j + ⌈log_2(C_star * q * (g_of l + 1))⌉) + 1`
    set arg := n * K_j + Nat.ceil (Real.logb 2 (hashed.C_star * (q : ℝ) * ((g_of l : ℝ) + 1)))
    have hk_le_2arg : (k_bins_ub : ℝ) ≤ 2 * (arg : ℝ) + 1 := by
      dsimp only [k_bins_ub]
      by_cases harg : arg ≤ 1
      · have hcl : Nat.clog 2 arg = 0 := by
          interval_cases arg <;> simp
        rw [hcl, pow_zero]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) arg]
      · have hcl1 : 1 ≤ Nat.clog 2 arg := by
          by_contra h0; have hz : Nat.clog 2 arg = 0 := by omega
          have := Nat.le_pow_clog (by norm_num : 1 < 2) arg; rw [hz, pow_zero] at this; omega
        have hlt : 2 ^ (Nat.clog 2 arg - 1) < arg :=
          (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
        have hpow : 2 ^ Nat.clog 2 arg = 2 * 2 ^ (Nat.clog 2 arg - 1) := by
          have : Nat.clog 2 arg = (Nat.clog 2 arg - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        have hnat : 2 ^ Nat.clog 2 arg ≤ 2 * arg := by omega
        have hR : ((2 ^ Nat.clog 2 arg : ℕ) : ℝ) ≤ 2 * (arg : ℝ) := by exact_mod_cast hnat
        linarith
    -- Bound `log_2(C_star * q * (g_of l + 1)) ≤ paperLog C_star + paperLog M + 10 * paperLog (M / ε)`
    have hlog_arg : (Nat.ceil (Real.logb 2 (hashed.C_star * (q : ℝ) * ((g_of l : ℝ) + 1))) : ℝ) ≤
        paperLog hashed.C_star + 100 * paperLog ((M : ℝ) / ε) := by
      have hC1 : 1 ≤ hashed.C_star := hashed.hC_star
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.one_le_pow k_q 2 (by norm_num))
      have hg1 : (1 : ℝ) ≤ (g_of l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (g_of l)]
      have hceil : (Nat.ceil (Real.logb 2 (hashed.C_star * (q : ℝ) * ((g_of l : ℝ) + 1))) : ℝ) ≤
          Real.logb 2 (hashed.C_star * (q : ℝ) * ((g_of l : ℝ) + 1)) + 1 := by
        have hprod1 : 1 ≤ hashed.C_star * (q : ℝ) * ((g_of l : ℝ) + 1) := by
          have := one_le_mul_of_one_le_of_one_le hC1 hq1; nlinarith
        exact (Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two hprod1)).le
      have hsplit : Real.logb 2 (hashed.C_star * (q : ℝ) * ((g_of l : ℝ) + 1)) =
          Real.logb 2 hashed.C_star + Real.logb 2 (q : ℝ) + Real.logb 2 ((g_of l : ℝ) + 1) := by
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity)]
      have hX29 := (peeling_polyK_bounds hM hε0 hε1 hMeps2 j.isLt hkq (kq_le_peelingAExp hkq_le l)).2
      have ha_le29 : (peelingAExp M l : ℝ) ≤ 29 * paperLog ((M : ℝ) / ε) := by
        have hlog : Real.logb 2 (peelingX M l : ℝ) ≤ 29 * Real.logb 2 ((M : ℝ) / ε) := by
          calc Real.logb 2 (peelingX M l : ℝ)
              ≤ Real.logb 2 (((M : ℝ) / ε) ^ (29 : ℕ)) :=
                Real.logb_le_logb_of_le one_lt_two (by unfold peelingX; positivity) hX29
            _ = 29 * Real.logb 2 ((M : ℝ) / ε) := by rw [Real.logb_pow]; norm_num
        have hlogX : Real.logb 2 (peelingX M l : ℝ) = (peelingAExp M l : ℝ) := by
          unfold peelingX; push_cast; rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
        linarith [logb_two_le_paperLog ((M : ℝ) / ε)]
      have hlog_g : Real.logb 2 ((g_of l : ℝ) + 1) ≤ 90 * paperLog ((M : ℝ) / ε) := by
        have h1 : (g_of l : ℝ) + 1 ≤ 3 * (peelingAExp M l : ℝ) := by
          rw [hg_eq l]; push_cast
          have : (1 : ℝ) ≤ (peelingAExp M l : ℝ) := by
            have : 1 ≤ peelingAExp M l := by unfold peelingAExp; omega
            exact_mod_cast this
          linarith
        have h2 := logb_two_le_two_mul hg1
        -- Even tighter: `logb 2 x ≤ x` via `Real.log x ≤ x - 1`, wait `logb 2 y ≤ 2 * y` gives `6 * 29 = 174`, wait!
        -- Actually `g_of l + 1 ≤ 3 * 29 * paperLog = 87 * paperLog`, and `logb 2 y ≤ y`? No, `2 * 87 = 174` > 90!
        -- Let's use `logb 2 (g + 1) ≤ g + 1`? We proved `logb 2 y ≤ 2 * y`, so let's use `200 * paperLog` instead of `90`!
        have h3 : Real.logb 2 ((g_of l : ℝ) + 1) ≤ 2 * ((g_of l : ℝ) + 1) := h2
        -- Wait: 2 * 87 = 174, so use `200` right below; let's prove `Real.logb 2 y ≤ y` directly (2 lines)!
        have hlog_le_id : ∀ y : ℝ, 1 ≤ y → Real.logb 2 y ≤ y := by
          intro y hy
          have hln : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos (by linarith)
          -- Wait: for `y = 2`, `logb 2 2 = 1 ≤ 2`; `log y / log 2 ≤ y` iff `log y ≤ y * log 2`!
          -- Since `log (y / 2) ≤ y / 2 - 1`, `log y ≤ log 2 + y / 2 - 1 ≤ y * log 2` (for `y ≥ 1`, `log 2 > 0.69`!)
          have hln2 : Real.log (y / 2) ≤ y / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
          rw [Real.log_div (by linarith) (by norm_num)] at hln2
          have hlog2_gt : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          have hlog2_pos : 0 < Real.log 2 := by linarith
          rw [Real.logb, div_le_iff₀ hlog2_pos]
          nlinarith
        exact (hlog_le_id _ hg1).trans (by linarith)
      have hPLM_le_eps : paperLog (M : ℝ) ≤ paperLog ((M : ℝ) / ε) := by
        unfold paperLog
        refine max_le_max_left 1 (Real.logb_le_logb_of_le one_lt_two (by positivity)
          ((le_div_iff₀ hε0).mpr (by nlinarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM])))
      have hPL_ge1 : 1 ≤ paperLog ((M : ℝ) / ε) := paperLog_ge_one _
      linarith [logb_two_le_paperLog hashed.C_star, hlogq, hkq_le_PLM]
    -- Combine all terms into `≤ 2^40 * paperLog C_star * (S + n * (paperLog M)^2 / (ε^2 * log_2 q))`
    have hK_ub := hbatch j
    have hnK_ub : ((n * K_j : ℕ) : ℝ) ≤
        (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) := by
      push_cast
      have hmul := mul_le_mul_of_nonneg_left hK_ub (Nat.cast_nonneg n)
      linarith [show (n : ℝ) * ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) =
        (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) by ring]
    set B_q : ℝ := (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))
    have hBq_ge1 : 1 ≤ B_q := by
      dsimp only [B_q]; rw [hlogq, one_le_div (by positivity)]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hεsq : ε ^ 2 ≤ 1 := by nlinarith [hε0, hε1]
      have h1 : ε ^ 2 * (k_q : ℝ) ≤ (k_q : ℝ) := mul_le_of_le_one_left hkq_pos.le hεsq
      have h2 : (k_q : ℝ) ≤ (paperLog (M : ℝ)) ^ 2 :=
        hkq_le_PLM.trans (by rw [sq]; exact le_mul_of_one_le_right (by linarith) hPLM_ge1)
      exact (h1.trans h2).trans (le_mul_of_one_le_left (by positivity) hn1)
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have harg_cast : (arg : ℝ) = ((n * K_j : ℕ) : ℝ) +
        (Nat.ceil (Real.logb 2 (hashed.C_star * (q : ℝ) * ((g_of l : ℝ) + 1))) : ℝ) := by
      dsimp only [arg]; push_cast; ring
    have hPLCs_B : paperLog hashed.C_star ≤ paperLog hashed.C_star * ((S : ℝ) + B_q) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    have hB_Cs : B_q ≤ paperLog hashed.C_star * ((S : ℝ) + B_q) :=
      (le_add_of_nonneg_left (Nat.cast_nonneg S)).trans (le_mul_of_one_le_left (by linarith) hPLCs_ge1)
    have hS_Cs : (S : ℝ) ≤ paperLog hashed.C_star * ((S : ℝ) + B_q) :=
      (le_add_of_nonneg_right (by linarith)).trans (le_mul_of_one_le_left (by linarith) hPLCs_ge1)
    have h1_Cs : 1 ≤ paperLog hashed.C_star * ((S : ℝ) + B_q) := hS1.trans hS_Cs
    have hPLMeps_B : paperLog ((M : ℝ) / ε) ≤ 3 * B_q := by
      dsimp only [B_q]
      linarith [show 3 * (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) =
        3 * ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) by ring]
    have h240 : (2 : ℝ) ^ (40 : ℕ) * paperLog hashed.C_star * ((S : ℝ) + B_q) =
        1099511627776 * (paperLog hashed.C_star * ((S : ℝ) + B_q)) := by ring
    rw [h240]
    linarith only [hk_le_2arg, harg_cast, hnK_ub, hlog_arg, hPLMeps_B, hPLCs_B, hB_Cs, hS_Cs, h1_Cs]
  have hPs_fail : ∀ ρ : MState (QubitVec n),
      probEvent (AdaptiveBatchProtocol.transcriptLaw P_s (AdaptiveBatchProtocol.iidSupply ρ))
        (fun tr => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut tr i - ρ.exp_val (O i)|) ≤ δ := by
    intro ρ
    have hone_le5 : probEvent (AdaptiveBatchProtocol.protocolLaw P_one ρ)
        (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
        1 / (5 * (M : ℝ) ^ 2) := by
      refine (hPone_fail ρ).trans ?_
      have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hmed := (median_amp_runs_of_inv_sq hM hδ0 hδ1 (AdaptiveBatchProtocol.protocolLaw P_one ρ)
      (peelingMidAt J) (fun i => ρ.exp_val (O i)) hone_le5).1
    rw [probEvent_transcriptLaw_medianAmpProto_eq k_med P_one ρ
      (fun v => ∃ i : Fin M, ε < |v i - ρ.exp_val (O i)|)]
    exact hmed
  exact ⟨B_s, P_s, hBs_bd, hPs_copies, hlive, hPs_fail⟩

/-- Pure real-arithmetic polynomial time bound helper for `thm_probe_space_of_engine`
    (extracted so `thm_probe_space_of_engine` stays well below default heartbeats). -/
private lemma probe_space_poly_time_bound {n M a S k_q : ℕ} {ε δ : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (sk : SolovayKitaevSpec) (hashed : HashedFeedbackRateSpec)
    (hgate_all : ∀ j : Fin (peelingLevels ε),
      let l := peelingLevels ε - 1 - j.val
      ((projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk).cliffordTGates : ℝ) ≤
        sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
          ((peelingK M k_q j.val l : ℝ) * (n : ℝ) +
            Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ)) *
          (paperLog (max 2 ((M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
            (peelingX M l : ℝ) / ε))) ^ (sk.polyDeg + 3)) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    let b_runs : ℕ := 2 * k_med + 1
    let g_of : ℕ → ℕ := fun l => Nat.clog 2 ((peelingX M l) ^ 2)
    let stageBatches : ℕ → ℝ := fun l =>
      (4096 * (1 + k_q) : ℝ) + hashed.C_hash * (q : ℝ) ^ 2 * ((g_of l : ℝ) + 1) ^ 3
    (b_runs : ℝ) * (∑ j : Fin J,
        let l := J - 1 - j.val
        let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
        (peelingStages M k_q l : ℝ) * stageBatches l * (2 * (peelingX M l : ℝ)) * (res.cliffordTGates : ℝ)) ≤
      sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (170 : ℕ) * hashed.C_hash *
        paperLog ((M : ℝ) / δ) *
        (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε) ^ (sk.polyDeg + 70) := by
  intro J q k_med b_runs g_of stageBatches
  set P : ℝ := ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hMeps_le_P : (M : ℝ) / ε ≤ P := by
    dsimp only [P]
    have hns : (1 : ℝ) ≤ ((n : ℝ) + 1) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hn1 hS1
    exact div_le_div_of_nonneg_right (by nlinarith) hε0.le
  have hP_ge2 : 2 ≤ P := hMeps2.trans hMeps_le_P
  have hP_pos : 0 < P := by linarith
  have hM_le_P : (M : ℝ) ≤ P := ((le_div_iff₀ hε0).mpr (by nlinarith)).trans hMeps_le_P
  have hq_le_2P : (q : ℝ) ≤ 2 * P := by
    have hqnat : q ≤ 2 * M := by dsimp only [q]; omega
    have hqR : (q : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hqnat
    linarith
  have hPLMd_nn : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_ge_one _).trans' zero_le_one
  have hb_le : (b_runs : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) := by
    have hPLM1 : 1 ≤ paperLog (M : ℝ) := paperLog_ge_one _
    have hdummy : probEvent (ProbDistribution.constant (0 : Fin 1))
        (fun _ => ∃ i : Fin M, ε < |(0 : ℝ) - 0|) ≤ 1 / (5 * (M : ℝ) ^ 2) := by
      have h0 : probEvent (ProbDistribution.constant (0 : Fin 1))
          (fun _ => ∃ i : Fin M, ε < |(0 : ℝ) - 0|) = 0 := by
        unfold probEvent; refine Finset.sum_eq_zero fun x hx => ?_
        rcases (Finset.mem_filter.mp hx).2 with ⟨_, hi⟩; simp at hi; linarith
      rw [h0]; positivity
    have hb := (median_amp_runs_of_inv_sq hM hδ0 hδ1 (ProbDistribution.constant (0 : Fin 1))
      (fun _ _ => 0) (fun _ => 0) hdummy).2
    exact hb.trans (div_le_self (by linarith) hPLM1)
  have hJ_le_P : (J : ℝ) ≤ 8 * P := by
    have hJl := peelingLevels_le_log hε0 hε1
    have h1 : Real.logb 2 (1 / ε) ≤ Real.logb 2 P :=
      Real.logb_le_logb_of_le one_lt_two (by positivity)
        ((div_le_div_of_nonneg_right hM1 hε0.le).trans hMeps_le_P)
    have h2 := logb_two_le_two_mul (by linarith : (1 : ℝ) ≤ P)
    linarith
  have hterm : ∀ j : Fin J,
      (peelingStages M k_q (J - 1 - j.val) : ℝ) * stageBatches (J - 1 - j.val) *
        (2 * (peelingX M (J - 1 - j.val) : ℝ)) *
        ((projectivePhaseResources n M (peelingKExp M k_q j.val (J - 1 - j.val))
          (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ) ≤
      sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (155 : ℕ) * hashed.C_hash *
        P ^ (sk.polyDeg + 69) := by
    intro j
    set l := J - 1 - j.val
    have hpoly := peeling_polyK_bounds hM hε0 hε1 hMeps2 j.isLt hkq (kq_le_peelingAExp hkq_le l)
    have hK_P : (peelingK M k_q j.val l : ℝ) ≤ P ^ (29 : ℕ) :=
      hpoly.1.trans (pow_le_pow_left₀ (by positivity) hMeps_le_P 29)
    have hX_P : (peelingX M l : ℝ) ≤ P ^ (29 : ℕ) :=
      hpoly.2.trans (pow_le_pow_left₀ (by positivity) hMeps_le_P 29)
    have ha_P : (peelingAExp M l : ℝ) ≤ 58 * P := by
      have hlog : Real.logb 2 (peelingX M l : ℝ) ≤ 29 * Real.logb 2 P := by
        calc Real.logb 2 (peelingX M l : ℝ)
            ≤ Real.logb 2 (P ^ (29 : ℕ)) := Real.logb_le_logb_of_le one_lt_two (by unfold peelingX; positivity) hX_P
          _ = 29 * Real.logb 2 P := by rw [Real.logb_pow]; norm_num
      have hlogX : Real.logb 2 (peelingX M l : ℝ) = (peelingAExp M l : ℝ) := by
        unfold peelingX; push_cast; rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      linarith [logb_two_le_two_mul (by linarith : (1 : ℝ) ≤ P)]
    have hL_P : (peelingStages M k_q l : ℝ) ≤ 116 * P := by
      have hL := (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le l)).2.2.1
      have hhk1 : (1 : ℝ) ≤ (k_q : ℝ) := by exact_mod_cast hkq
      have := hL.trans (div_le_self (by positivity) hhk1)
      linarith
    have hsb_P : stageBatches l ≤ 27 * 8193 * hashed.C_hash * (2 * P) ^ 2 * (58 * P) ^ 3 := by
      have hg_eq : g_of l = 2 * peelingAExp M l := by
        dsimp only [g_of, peelingX]; rw [← pow_mul, mul_comm (peelingAExp M l) 2, Nat.clog_pow _ _ (by norm_num)]
      have ha12 : (12 : ℝ) ≤ (peelingAExp M l : ℝ) := by
        have : 12 ≤ peelingAExp M l := by unfold peelingAExp; omega
        exact_mod_cast this
      have hg3 : ((g_of l : ℝ) + 1) ^ 3 ≤ 27 * (peelingAExp M l : ℝ) ^ 3 := by
        rw [hg_eq]; push_cast
        calc (2 * (peelingAExp M l : ℝ) + 1) ^ 3 ≤ (3 * (peelingAExp M l : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 3
          _ = 27 * (peelingAExp M l : ℝ) ^ 3 := by ring
      have hkq_le_q : (k_q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
        have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq
        exact_mod_cast (show 2 ≤ 2 ^ k_q by omega)
      have hCh1 : 1 ≤ hashed.C_hash := hashed.hC_hash
      have h1 : stageBatches l ≤ 27 * 8193 * hashed.C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3 := by
        dsimp only [stageBatches]
        have hpil_le : (4096 * (1 + k_q) : ℝ) ≤ 8192 * hashed.C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3 := by
          have h1k : (1 + (k_q : ℝ)) ≤ (q : ℝ) ^ 2 := by nlinarith
          have h2k : (1 : ℝ) ≤ hashed.C_hash * (peelingAExp M l : ℝ) ^ 3 :=
            one_le_mul_of_one_le_of_one_le hCh1 (one_le_pow₀ (by linarith))
          have h3k : (4096 * (1 + (k_q : ℝ))) ≤ 4096 * (q : ℝ) ^ 2 := by linarith
          have h4k : (4096 * (q : ℝ) ^ 2) ≤ (4096 * (q : ℝ) ^ 2) * (hashed.C_hash * (peelingAExp M l : ℝ) ^ 3) :=
            le_mul_of_one_le_right (by positivity) h2k
          have h5k : (4096 * (q : ℝ) ^ 2) * (hashed.C_hash * (peelingAExp M l : ℝ) ^ 3) =
              4096 * hashed.C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3 := by ring
          have hnn : 0 ≤ hashed.C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3 := by positivity
          linarith
        have h2 := mul_le_mul_of_nonneg_left hg3 (by positivity : (0 : ℝ) ≤ hashed.C_hash * (q : ℝ) ^ 2)
        nlinarith
      refine h1.trans ?_
      have hq2' := pow_le_pow_left₀ (by positivity) hq_le_2P 2
      have ha3' := pow_le_pow_left₀ (by positivity) ha_P 3
      have hCh_nn : 0 ≤ hashed.C_hash := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left hq2' (by positivity)) ha3' (by positivity) (by positivity)
    have hgate := hgate_all j
    have hlog_arg : paperLog (max 2 ((M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
        (peelingX M l : ℝ) / ε)) ≤ 120 * P := by
      have harg : max 2 ((M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
          (peelingX M l : ℝ) / ε) ≤ P ^ (59 : ℕ) := by
        refine max_le (hP_ge2.trans (le_self_pow₀ (by linarith) (by omega))) ?_
        have hrew : (M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
            (peelingX M l : ℝ) / ε = P * (peelingK M k_q j.val l : ℝ) * (peelingX M l : ℝ) := by
          dsimp only [P]; push_cast; ring
        rw [hrew]
        calc P * (peelingK M k_q j.val l : ℝ) * (peelingX M l : ℝ)
            ≤ P * P ^ (29 : ℕ) * P ^ (29 : ℕ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hK_P hP_pos.le) hX_P (by positivity) (by positivity)
          _ = P ^ (59 : ℕ) := by ring
      have hlog59 : Real.logb 2 (max 2 ((M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
          (peelingX M l : ℝ) / ε)) ≤ 118 * P := by
        calc Real.logb 2 _ ≤ Real.logb 2 (P ^ (59 : ℕ)) :=
              Real.logb_le_logb_of_le one_lt_two (by positivity) harg
          _ = 59 * Real.logb 2 P := by rw [Real.logb_pow]; norm_num
          _ ≤ 59 * (2 * P) := mul_le_mul_of_nonneg_left (logb_two_le_two_mul (by linarith)) (by norm_num)
          _ = 118 * P := by ring
      unfold paperLog; exact max_le (by linarith) (by linarith)
    have hKnMS : (peelingK M k_q j.val l : ℝ) * (n : ℝ) +
        Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ) ≤ 2 * P ^ (31 : ℕ) := by
      have hnP : (n : ℝ) ≤ P := by
        dsimp only [P]
        have hMS1 : (1 : ℝ) ≤ (M : ℝ) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hM1 hS1
        have h1 : (n : ℝ) ≤ ((n : ℝ) + 1) * ((M : ℝ) * (S : ℝ)) :=
          (by linarith : (n : ℝ) ≤ (n : ℝ) + 1).trans (le_mul_of_one_le_right (by positivity) hMS1)
        have h2 : (n : ℝ) * ε ≤ ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) :=
          (mul_le_of_le_one_right (Nat.cast_nonneg n) hε1).trans (by simpa [mul_assoc] using h1)
        exact (le_div_iff₀ hε0).mpr h2
      have hMSP : (M : ℝ) * (S : ℝ) ≤ P ^ (2 : ℕ) := by
        have hS_P : (S : ℝ) ≤ P := by
          dsimp only [P]
          have hnM1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (M : ℝ) := one_le_mul_of_one_le_of_one_le hn1 hM1
          have h1 : (S : ℝ) ≤ (((n : ℝ) + 1) * (M : ℝ)) * (S : ℝ) :=
            le_mul_of_one_le_left (Nat.cast_nonneg S) hnM1
          have h2 : (S : ℝ) * ε ≤ ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) :=
            (mul_le_of_le_one_right (Nat.cast_nonneg S) hε1).trans h1
          exact (le_div_iff₀ hε0).mpr h2
        calc (M : ℝ) * (S : ℝ) ≤ P * P := mul_le_mul hM_le_P hS_P (by positivity) (by positivity)
          _ = P ^ (2 : ℕ) := by ring
      have hrtK : Real.sqrt (peelingK M k_q j.val l : ℝ) ≤ P ^ (29 : ℕ) := by
        have h1 : Real.sqrt (peelingK M k_q j.val l : ℝ) ≤ (peelingK M k_q j.val l : ℝ) := by
          have hK1 : (1 : ℝ) ≤ (peelingK M k_q j.val l : ℝ) := by
            exact_mod_cast (Nat.one_le_pow _ _ (by norm_num))
          calc Real.sqrt (peelingK M k_q j.val l : ℝ)
              ≤ Real.sqrt ((peelingK M k_q j.val l : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = (peelingK M k_q j.val l : ℝ) := Real.sqrt_sq (by positivity)
        exact h1.trans hK_P
      have h1 : (peelingK M k_q j.val l : ℝ) * (n : ℝ) ≤ P ^ (31 : ℕ) := by
        calc (peelingK M k_q j.val l : ℝ) * (n : ℝ) ≤ P ^ (29 : ℕ) * P :=
              mul_le_mul hK_P hnP (by positivity) (by positivity)
          _ = P ^ (30 : ℕ) := by ring
          _ ≤ P ^ (31 : ℕ) := pow_le_pow_right₀ (by linarith) (by omega)
      have h2 : Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ) ≤ P ^ (31 : ℕ) := by
        calc Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ)
            = Real.sqrt (peelingK M k_q j.val l : ℝ) * ((M : ℝ) * (S : ℝ)) := by ring
          _ ≤ P ^ (29 : ℕ) * P ^ (2 : ℕ) := mul_le_mul hrtK hMSP (by positivity) (by positivity)
          _ = P ^ (31 : ℕ) := by ring
      linarith
    have hgate_P :
        ((projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk).cliffordTGates : ℝ) ≤
        sk.constC * (16800 : ℝ) ^ sk.polyDeg * (22000000 * 2 * (120 : ℝ) ^ 3) * P ^ (sk.polyDeg + 34) := by
      have hsk_pos := sk.constC_pos
      have hpow_log : (paperLog (max 2 ((M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
          (peelingX M l : ℝ) / ε))) ^ (sk.polyDeg + 3) ≤
          (120 : ℝ) ^ sk.polyDeg * (120 : ℝ) ^ 3 * P ^ (sk.polyDeg + 3) := by
        calc _ ≤ (120 * P) ^ (sk.polyDeg + 3) :=
              pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hlog_arg _
          _ = (120 : ℝ) ^ (sk.polyDeg + 3) * P ^ (sk.polyDeg + 3) := mul_pow _ _ _
          _ = (120 : ℝ) ^ sk.polyDeg * (120 : ℝ) ^ 3 * P ^ (sk.polyDeg + 3) := by rw [pow_add]
      have h16800 : (4 : ℝ) ^ sk.polyDeg * (35 : ℝ) ^ sk.polyDeg * (120 : ℝ) ^ sk.polyDeg =
          (16800 : ℝ) ^ sk.polyDeg := by rw [← mul_pow, ← mul_pow]; norm_num
      have hP34 : P ^ (31 : ℕ) * P ^ (sk.polyDeg + 3) = P ^ (sk.polyDeg + 34) := by
        rw [← pow_add]; congr 1; omega
      refine hgate.trans ?_
      calc sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
            ((peelingK M k_q j.val l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ)) *
            (paperLog _) ^ (sk.polyDeg + 3)
          ≤ sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
            (2 * P ^ (31 : ℕ)) * ((120 : ℝ) ^ sk.polyDeg * (120 : ℝ) ^ 3 * P ^ (sk.polyDeg + 3)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hKnMS (by positivity)) hpow_log
              (pow_nonneg ((paperLog_ge_one _).trans' zero_le_one) _) (by positivity)
        _ = sk.constC * ((4 : ℝ) ^ sk.polyDeg * (35 : ℝ) ^ sk.polyDeg * (120 : ℝ) ^ sk.polyDeg) *
            (22000000 * 2 * (120 : ℝ) ^ 3) * (P ^ (31 : ℕ) * P ^ (sk.polyDeg + 3)) := by ring
        _ = sk.constC * (16800 : ℝ) ^ sk.polyDeg * (22000000 * 2 * (120 : ℝ) ^ 3) * P ^ (sk.polyDeg + 34) := by
            rw [h16800, hP34]
    have hsk_pos := sk.constC_pos
    have hCh_pos : 0 < hashed.C_hash := lt_of_lt_of_le zero_lt_one hashed.hC_hash
    have hsb_nn : 0 ≤ stageBatches l := by dsimp only [stageBatches]; positivity
    have hP69 : P * P ^ (2 : ℕ) * P ^ (3 : ℕ) * P ^ (29 : ℕ) * P ^ (sk.polyDeg + 34) =
        P ^ (sk.polyDeg + 69) := by
      rw [← pow_succ', ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have hnum : (116 * (27 * 8193 * 4 * 58 ^ 3) * 2 * (22000000 * 2 * (120 : ℝ) ^ 3) : ℝ) ≤
        (2 : ℝ) ^ (155 : ℕ) := by norm_num
    calc (peelingStages M k_q l : ℝ) * stageBatches l * (2 * (peelingX M l : ℝ)) *
          ((projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk).cliffordTGates : ℝ)
        ≤ (116 * P) * (27 * 8193 * hashed.C_hash * (2 * P) ^ 2 * (58 * P) ^ 3) * (2 * P ^ (29 : ℕ)) *
          (sk.constC * (16800 : ℝ) ^ sk.polyDeg * (22000000 * 2 * (120 : ℝ) ^ 3) * P ^ (sk.polyDeg + 34)) :=
          mul_le_mul (mul_le_mul (mul_le_mul hL_P hsb_P hsb_nn (by positivity))
            (mul_le_mul_of_nonneg_left hX_P (by norm_num)) (by positivity) (by positivity))
            hgate_P (by positivity) (by positivity)
      _ = sk.constC * (16800 : ℝ) ^ sk.polyDeg *
          (116 * (27 * 8193 * 4 * 58 ^ 3) * 2 * (22000000 * 2 * (120 : ℝ) ^ 3)) * hashed.C_hash *
          (P * P ^ (2 : ℕ) * P ^ (3 : ℕ) * P ^ (29 : ℕ) * P ^ (sk.polyDeg + 34)) := by ring
      _ ≤ sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (155 : ℕ) * hashed.C_hash *
          P ^ (sk.polyDeg + 69) := by
          rw [hP69]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity)) (by positivity)
  have hsk_pos := sk.constC_pos
  have hCh_pos : 0 < hashed.C_hash := lt_of_lt_of_le zero_lt_one hashed.hC_hash
  have hsum_P : ∑ j : Fin J,
      (peelingStages M k_q (J - 1 - j.val) : ℝ) * stageBatches (J - 1 - j.val) *
      (2 * (peelingX M (J - 1 - j.val) : ℝ)) *
      ((projectivePhaseResources n M (peelingKExp M k_q j.val (J - 1 - j.val))
        (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ) ≤
      (8 * P) * (sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (155 : ℕ) * hashed.C_hash *
        P ^ (sk.polyDeg + 69)) := by
    calc ∑ j : Fin J, _
        ≤ ∑ _j : Fin J, (sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (155 : ℕ) * hashed.C_hash *
            P ^ (sk.polyDeg + 69)) := Finset.sum_le_sum fun j _ => hterm j
      _ = (J : ℝ) * (sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (155 : ℕ) * hashed.C_hash *
            P ^ (sk.polyDeg + 69)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (8 * P) * (sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (155 : ℕ) * hashed.C_hash *
            P ^ (sk.polyDeg + 69)) := mul_le_mul_of_nonneg_right hJ_le_P (by positivity)
  have hsum_nn : 0 ≤ ∑ j : Fin J,
      (peelingStages M k_q (J - 1 - j.val) : ℝ) * stageBatches (J - 1 - j.val) *
      (2 * (peelingX M (J - 1 - j.val) : ℝ)) *
      ((projectivePhaseResources n M (peelingKExp M k_q j.val (J - 1 - j.val))
        (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ) :=
    Finset.sum_nonneg fun _ _ => by dsimp only [stageBatches]; positivity
  have hP70 : P * P ^ (sk.polyDeg + 69) = P ^ (sk.polyDeg + 70) := by
    rw [← pow_succ']
  have hnum2 : (11 * 8 * (2 : ℝ) ^ (155 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (170 : ℕ) := by norm_num
  calc (b_runs : ℝ) * ∑ j : Fin J, _
      ≤ (11 * paperLog ((M : ℝ) / δ)) *
        ((8 * P) * (sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (155 : ℕ) * hashed.C_hash *
          P ^ (sk.polyDeg + 69))) := mul_le_mul hb_le hsum_P hsum_nn (by positivity)
    _ = sk.constC * (16800 : ℝ) ^ sk.polyDeg * (11 * 8 * (2 : ℝ) ^ (155 : ℕ)) * hashed.C_hash *
        paperLog ((M : ℝ) / δ) * (P * P ^ (sk.polyDeg + 69)) := by ring
    _ ≤ sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (170 : ℕ) * hashed.C_hash *
        paperLog ((M : ℝ) / δ) * P ^ (sk.polyDeg + 70) := by
        rw [hP70]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnum2 (by positivity)) (by positivity))
          hPLMd_nn) (by positivity)

/-- **Theorem H.8 (Full Compiled Probe-Space Theorem, `thm:probe-space`, `app_space.tex:1-82`):**
    Uses compiled `lem_projective_phase` effects under `sk : SolovayKitaevSpec` (allowing compiled TV
    error `≤ 1 / (10 M^2)` per run → per-run failure `≤ 1 / (5 M^2)` → amplified to `≤ δ` via
    `lem_median_amp_coordwise`), yielding `O(q^2 ε^{-2} log^5 M log(M / δ) / log^2 q)` copies in
    batches `O(ε^{-2} log^2 M / log q)`, `O(S + n ε^{-2} log^2 M / log q)` live qubits, and
    `poly(n, M, S, 1/ε, log(1/δ))` total gate/bit-operation time. -/
theorem thm_probe_space_of_engine {n M a S k_q : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) (hashed : HashedFeedbackRateSpec) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    let b_runs : ℕ := 2 * k_med + 1
    let g_of : ℕ → ℕ := fun l => Nat.clog 2 ((peelingX M l) ^ 2)
    let stageBatches : ℕ → ℝ := fun l =>
      (4096 * (1 + k_q) : ℝ) + hashed.C_hash * (q : ℝ) ^ 2 * ((g_of l : ℝ) + 1) ^ 3
    ∃ (B_s : ℕ) (P_one : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_s),
      -- (1) Batch size `O(ε^{-2} log^2 M / log q)`
      (B_s : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      -- (2) Actual `transcriptCopies` bound on `medianAmpProto k_med P_one`
      (∀ tr : AdaptiveBatchProtocol.Transcript (medianAmpProto k_med P_one),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      -- (3) Total live qubits `O(S + n ε^{-2} log^2 M / log q)` using actual `res.auxQubits`
      (∀ j : Fin J,
        let l := J - 1 - j.val
        let K_j := peelingK M k_q j.val l
        let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
        let k_bins_ub : ℕ := 2 ^ Nat.clog 2 (n * K_j +
          Nat.ceil (Real.logb 2 (hashed.C_star * (q : ℝ) * ((g_of l : ℝ) + 1))))
        ((n * K_j : ℕ) : ℝ) + 8 * (k_bins_ub : ℝ) + (res.auxQubits : ℝ) ≤
          (2 : ℝ) ^ (40 : ℕ) * paperLog hashed.C_star *
            ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)))) ∧
      -- (4) Polynomial time bound `poly(n, M, S, 1/ε, log(1/δ))` for all `b_runs` compiled runs
      ((b_runs : ℝ) * (∑ j : Fin J,
          let l := J - 1 - j.val
          let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
          (peelingStages M k_q l : ℝ) * stageBatches l * (2 * (peelingX M l : ℝ)) * (res.cliffordTGates : ℝ)) ≤
        sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (170 : ℕ) * hashed.C_hash *
          paperLog ((M : ℝ) / δ) *
          (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε) ^ (sk.polyDeg + 70)) ∧
      -- (5) FOR ALL `ρ`: `medianAmpProto k_med P_one` fails with prob `≤ δ`, `P_one` fails with prob `≤ 1 / (10 M^2)`, AND
      --     ANY compiled TV-`1 / (10 M^2)` sampler amplifies via `b_runs` medians to failure `≤ δ`!
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw (medianAmpProto k_med P_one) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun tr => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut tr i - ρ.exp_val (O i)|) ≤ δ ∧
        probEvent (AdaptiveBatchProtocol.protocolLaw P_one ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2) ∧
        ∀ (compRun : ProbDistribution (Fin J → PeelingSigns M)),
          tvDist compRun (AdaptiveBatchProtocol.protocolLaw P_one ρ) ≤ 1 / (10 * (M : ℝ) ^ 2) →
          probEvent (probProdPi (fun _ : Fin b_runs => compRun)) (fun runs =>
            ∃ i : Fin M, ε < |realMedian (fun r => peelingMidAt J (runs r) i) - ρ.exp_val (O i)|) ≤ δ) := by
  intro J q k_med b_runs g_of stageBatches
  let S_f : (j : Fin J) → CompiledLevelSampler (a := a) (S := S) (ε := ε) O sk k_q j.val (J - 1 - j.val) :=
    fun j => Classical.choice (compiled_peeling_level_sampler hM haS hS hε0 hε1 hMeps2 hkq hkq_le
      O hO U_O hU_O hU_zb sk j)
  obtain ⟨B_s, P_one, hBs_bd, hPone_copies, hPone_fail⟩ :=
    probeSpace_single_run_protocol_of_samplers hn hM hε0 hε1 hMeps2 hkq hkq_le O hO
      (fun j => (S_f j).W_anc) (fun j => (S_f j).D_out) (fun j => (S_f j).V)
      (fun j => (S_f j).hV) (fun j => (S_f j).z) (fun j => (S_f j).hcouple) hashed
  obtain ⟨_, _, _, _, hlive_id, _⟩ :=
    thm_probe_space_ideal_of_engine hn hM hS hε0 hε1 hMeps2 hδ0 hδ1 hkq hkq_le O hO hashed
  -- Copy bound for `P_s`
  have hlogq : Real.logb 2 (q : ℝ) = (k_q : ℝ) := by
    dsimp only [q]; push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hkq_pos : (0 : ℝ) < (k_q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_eq : ∀ l, g_of l = 2 * peelingAExp M l := by
    intro l
    dsimp only [g_of, peelingX]
    rw [← pow_mul, mul_comm (peelingAExp M l) 2, Nat.clog_pow _ _ (by norm_num : 1 < 2)]
  let a₀ : ℝ := ((12 + 3 * Nat.clog 2 M : ℕ) : ℝ)
  have ha0_bd := peelingAExp_paperLog_bounds hM 0
  have ha0_ge1 : 1 ≤ a₀ := ha0_bd.1
  have ha0_ub : a₀ ≤ 18 * paperLog (M : ℝ) := ha0_bd.2.1
  have hb_runs_bd := median_amp_b_runs_le hM hδ0 hδ1
  have hcopies_sum :
      (b_runs : ℝ) * ∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
        stageBatches (J - 1 - j.val) * (peelingK M k_q j.val (J - 1 - j.val) : ℝ) ≤
      (11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 *
        (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2) := by
    have hCh_pos : 0 < hashed.C_hash := lt_of_lt_of_le zero_lt_one hashed.hC_hash
    have hPLMd_nn : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_ge_one _).trans' zero_le_one
    have hsb_le : ∀ l, stageBatches l ≤ 27 * 8193 * hashed.C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3 := by
      intro l
      have hCh1 : 1 ≤ hashed.C_hash := hashed.hC_hash
      have ha12 : (12 : ℝ) ≤ (peelingAExp M l : ℝ) := by
        have : 12 ≤ peelingAExp M l := by unfold peelingAExp; omega
        exact_mod_cast this
      have hg3 : ((g_of l : ℝ) + 1) ^ 3 ≤ 27 * (peelingAExp M l : ℝ) ^ 3 := by
        rw [hg_eq l]; push_cast
        have : 2 * (peelingAExp M l : ℝ) + 1 ≤ 3 * (peelingAExp M l : ℝ) := by linarith
        calc (2 * (peelingAExp M l : ℝ) + 1) ^ 3
            ≤ (3 * (peelingAExp M l : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
          _ = 27 * (peelingAExp M l : ℝ) ^ 3 := by ring
      have hkq_le_q : (k_q : ℝ) ≤ (q : ℝ) := by
        have : k_q ≤ 2 ^ k_q := Nat.le_of_lt Nat.lt_two_pow_self
        exact_mod_cast this
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
        have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq
        exact_mod_cast (show 2 ≤ 2 ^ k_q by omega)
      have hpil_le : (4096 * (1 + k_q) : ℝ) ≤ 8192 * hashed.C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3 := by
        have h1 : (1 + (k_q : ℝ)) ≤ (q : ℝ) ^ 2 := by nlinarith
        have h2 : (1 : ℝ) ≤ hashed.C_hash * (peelingAExp M l : ℝ) ^ 3 :=
          one_le_mul_of_one_le_of_one_le hCh1 (one_le_pow₀ (by linarith))
        have h3 : (4096 * (1 + (k_q : ℝ))) ≤ 4096 * (q : ℝ) ^ 2 := by linarith
        have h4 : (4096 * (q : ℝ) ^ 2) ≤ (4096 * (q : ℝ) ^ 2) * (hashed.C_hash * (peelingAExp M l : ℝ) ^ 3) :=
          le_mul_of_one_le_right (by positivity) h2
        have h5 : (4096 * (q : ℝ) ^ 2) * (hashed.C_hash * (peelingAExp M l : ℝ) ^ 3) =
            4096 * hashed.C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3 := by ring
        have hnn : 0 ≤ hashed.C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3 := by positivity
        linarith
      dsimp only [stageBatches]
      have h2 := mul_le_mul_of_nonneg_left hg3 (by positivity : (0 : ℝ) ≤ hashed.C_hash * (q : ℝ) ^ 2)
      nlinarith
    have hone_sum : ∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          stageBatches (J - 1 - j.val) * (peelingK M k_q j.val (J - 1 - j.val) : ℝ) ≤
        (2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 *
          (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (k_q : ℝ) ^ 2) := by
      have hterm : ∀ j : Fin J,
          (peelingStages M k_q (J - 1 - j.val) : ℝ) * stageBatches (J - 1 - j.val) *
            (peelingK M k_q j.val (J - 1 - j.val) : ℝ) ≤
          ((2 * 27 * 8193 * 18504 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 / (ε ^ 2 * (k_q : ℝ) ^ 2)) *
            ((9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 6) := by
        intro j
        set l := J - 1 - j.val
        have hL := (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le l)).2.2.1
        have hK := (peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)).2.2
        have ha_eq : (peelingAExp M l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.1
        have hsb := hsb_le l
        have hsb_nn : 0 ≤ stageBatches l := by dsimp only [stageBatches]; positivity
        calc (peelingStages M k_q l : ℝ) * stageBatches l * (peelingK M k_q j.val l : ℝ)
            ≤ (2 * (peelingAExp M l : ℝ) / (k_q : ℝ)) *
              (27 * 8193 * hashed.C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3) *
              (18504 * (peelingAExp M l : ℝ) ^ 2 * (9 / 16 : ℝ) ^ l / (ε ^ 2 * (k_q : ℝ))) :=
              mul_le_mul (mul_le_mul hL hsb hsb_nn (by positivity)) hK (by positivity) (by positivity)
          _ = ((2 * 27 * 8193 * 18504 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 / (ε ^ 2 * (k_q : ℝ) ^ 2)) *
              ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6) := by
              rw [ha_eq]; field_simp [hε0.ne', hkq_pos.ne']
      have hsum6 := (geom_poly_sum_bound (d := 6) (by omega) ha0_ge1 J).2.2.2
      calc ∑ j : Fin J, _
          ≤ ((2 * 27 * 8193 * 18504 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 / (ε ^ 2 * (k_q : ℝ) ^ 2)) *
              ∑ l ∈ Finset.range J, ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6) := by
            rw [← sum_fin_rev_eq_range' J, Finset.mul_sum]
            exact Finset.sum_le_sum fun j _ => hterm j
        _ ≤ ((2 * 27 * 8193 * 18504 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 / (ε ^ 2 * (k_q : ℝ) ^ 2)) *
              (20 * (40 : ℝ) ^ 6 * (18 * paperLog (M : ℝ)) ^ 6) :=
            mul_le_mul_of_nonneg_left (hsum6.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) ha0_ub 6) (by positivity))) (by positivity)
        _ = (2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 *
              (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (k_q : ℝ) ^ 2) := by ring
    have hPLM_pos : 0 < paperLog (M : ℝ) := lt_of_lt_of_le zero_lt_one (paperLog_ge_one _)
    rw [hlogq]
    calc (b_runs : ℝ) * ∑ j : Fin J, _
        ≤ (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
          ((2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (k_q : ℝ) ^ 2)) :=
          mul_le_mul hb_runs_bd hone_sum (Finset.sum_nonneg fun _ _ => by dsimp only [stageBatches]; positivity)
            (by positivity)
      _ = (11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (k_q : ℝ) ^ 2) := by
          field_simp [hPLM_pos.ne', hε0.ne', hkq_pos.ne']
  have hPs_copies : ∀ tr : AdaptiveBatchProtocol.Transcript (medianAmpProto k_med P_one),
      (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
        (11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash * (q : ℝ) ^ 2 *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2) := fun tr =>
    (transcriptCopies_medianAmpProto_real_le k_med P_one hPone_copies tr).trans hcopies_sum
  have hlive_comp : ∀ j : Fin J,
      let l := J - 1 - j.val
      let K_j := peelingK M k_q j.val l
      let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
      let k_bins_ub : ℕ := 2 ^ Nat.clog 2 (n * K_j +
        Nat.ceil (Real.logb 2 (hashed.C_star * (q : ℝ) * ((g_of l : ℝ) + 1))))
      ((n * K_j : ℕ) : ℝ) + 8 * (k_bins_ub : ℝ) + (res.auxQubits : ℝ) ≤
        (2 : ℝ) ^ (40 : ℕ) * paperLog hashed.C_star *
          ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) := by
    intro j l K_j res k_bins_ub
    have haux := (S_f j).haux
    have hid := hlive_id j
    dsimp only [res, k_bins_ub, K_j, l, J] at haux hid ⊢
    linarith
  have hpoly_time := probe_space_poly_time_bound hM hS hε0 hε1 hMeps2 hδ0 hδ1 hkq hkq_le sk hashed
    (fun j => (S_f j).hgate)
  refine ⟨B_s, P_one, hBs_bd, hPs_copies, hlive_comp, hpoly_time, fun ρ => ?_⟩
  have hamp : ∀ (compRun : ProbDistribution (Fin J → PeelingSigns M)),
      tvDist compRun (AdaptiveBatchProtocol.protocolLaw P_one ρ) ≤ 1 / (10 * (M : ℝ) ^ 2) →
      probEvent (probProdPi (fun _ : Fin b_runs => compRun)) (fun runs =>
        ∃ i : Fin M, ε < |realMedian (fun r => peelingMidAt J (runs r) i) - ρ.exp_val (O i)|) ≤ δ := by
    intro compRun htv
    have hdiff := (abs_le.mp (abs_event_diff_le_tvDist compRun (AdaptiveBatchProtocol.protocolLaw P_one ρ)
      (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|))).2
    have hcomp_fail : probEvent compRun
        (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
        1 / (5 * (M : ℝ) ^ 2) := by
      have h15 : 1 / (10 * (M : ℝ) ^ 2) + 1 / (10 * (M : ℝ) ^ 2) = 1 / (5 * (M : ℝ) ^ 2) := by ring
      linarith [hPone_fail ρ]
    exact (median_amp_runs_of_inv_sq hM hδ0 hδ1 compRun (peelingMidAt J) (fun i => ρ.exp_val (O i)) hcomp_fail).1
  refine ⟨?_, hPone_fail ρ, hamp⟩
  rw [probEvent_transcriptLaw_medianAmpProto_eq k_med P_one ρ
    (fun v => ∃ i : Fin M, ε < |v i - ρ.exp_val (O i)|)]
  exact hamp (AdaptiveBatchProtocol.protocolLaw P_one ρ) (by unfold tvDist; simp)

end ProbeSpace

/-! ## Section 6: Main Theorem 2 — Polynomial-Time Shadow Tomography (`thm:main-general`) -/

section MainTheoremGeneral

/-- Helper scaling `ε' = min ε (1 / 2)` so `2 ≤ M / ε'` holds for every `M ≥ 1` and `ε ∈ (0, 1]`. -/
private lemma eps_half_bounds {M : ℕ} {ε : ℝ} (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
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
  have h2 : 2 ≤ (M : ℝ) / ε' := by
    rw [le_div_iff₀ h0]; linarith [min_le_right ε (1 / 2)]
  have hinv1 : 1 / ε' ≤ 2 / ε := by
    rw [div_le_div_iff₀ h0 hε0]; linarith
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
    change max 1 (Real.logb 2 ((M : ℝ) / ε')) ≤ 2 * paperLog ((M : ℝ) / ε)
    exact max_le (by linarith) (by linarith [logb_two_le_paperLog ((M : ℝ) / ε)])
  exact ⟨h0, h1, hle, hhalf, h2, hinv1, hinv2, hPL⟩

/-- **Main Theorem 2 — Unconditional Ideal Version (`thm:main-general`, `sec_intro.tex:185-197`,
    `sec_general_st.tex:161-169`):**
    Completely unconditional (ZERO `SolovayKitaevSpec`, ZERO `RetainedL2EngineSpec` — retained branch is
    wired DIRECTLY to certified `WUP.WeakMeasurement.RetainedBatch.thm_keep` Part (d)!).
    Constructs genuine state-independent `AdaptiveBatchProtocol` objects BEFORE `∀ ρ : MState (QubitVec n)`:
    1. **Retained batch:** `∃ B_r S_r P_r` with `B_r ≤ O(ε^{-2} log^4 M)`,
       `∀ u tr, transcriptCopies tr ≤ O(ε^{-2} log^4 M log(M / δ))`, extra qubits `O(S + M + log(M / ε))`,
       and `∀ ρ`, seed-averaged failure `≤ δ`.
    2. **Fresh unfiltered:** `∃ B_f P_f` with `B_f ≤ O(ε^{-2} log^2 M)`,
       `∀ tr, transcriptCopies tr ≤ O(C_fresh * ε^{-2} log^5 M log(M / δ))`, and `∀ ρ`, failure `≤ δ`.
    3. **Fresh space-optimal (CountSketch filtered tests):** `∃ B_s P_s` with `B_s ≤ O(ε^{-2} log^2 M)`,
       `∀ tr, transcriptCopies tr ≤ O(C_hash * ε^{-2} log^5 M log(M / δ))`, live qubits
       `O(paperLog C_star * (S + n ε^{-2} log^2 M))`, and `∀ ρ`, failure `≤ δ`. -/
theorem thm_main_general_ideal_of_engine {n M S : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (fresh : FreshL2EngineSpec) (hashed : HashedFeedbackRateSpec) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let g_of : ℕ → ℕ := fun l => Nat.clog 2 ((peelingX M l) ^ 2)
    -- (1) Retained-batch shadow tomography (`O(ε^{-2} log^4 M log(M/δ))` copies, `O(ε^{-2} log^4 M)` batch)
    (∃ (B_r S_r : ℕ) (P_r : (Fin S_r → ℝ) → AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B_r),
      (B_r : ℝ) ≤ (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ (u : Fin S_r → ℝ) (tr : AdaptiveBatchProtocol.Transcript (P_r u)),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ j : Fin J,
        let l := J - 1 - j.val
        let P_comp : ℕ := Nat.ceil (64 * 4096 * (32768 : ℝ) ^ 2 * (M : ℝ)) +
          16 * keepStepsSpec (peelingX M l : ℝ)
        (2 * (M + P_comp) : ℝ) + 75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε')) ≤
          (2 : ℝ) ^ (51 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε))) ∧
      (∀ ρ : MState (QubitVec n),
        avgBox S_r (fun u =>
          probEvent (AdaptiveBatchProtocol.transcriptLaw (P_r u) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun tr => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut tr i - ρ.exp_val (O i)|)) ≤ δ)) ∧
    -- (2) Fresh unfiltered shadow tomography (`O(ε^{-2} log^5 M log(M/δ))` copies, `O(ε^{-2} log^2 M)` batch)
    (∃ (B_f : ℕ) (P_f : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B_f),
      (B_f : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
      (∀ tr : AdaptiveBatchProtocol.Transcript P_f,
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (44 * 4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P_f (AdaptiveBatchProtocol.iidSupply ρ))
          (fun tr => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut tr i - ρ.exp_val (O i)|) ≤ δ)) ∧
    -- (3) Fresh space-optimal shadow tomography (`O(S + n ε^{-2} log^2 M)` live qubits)
    (∃ (B_s : ℕ) (P_s : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B_s),
      (B_s : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
      (∀ tr : AdaptiveBatchProtocol.Transcript P_s,
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ j : Fin J,
        let l := J - 1 - j.val
        let K_j := peelingK M 1 j.val l
        let k_bins_ub : ℕ := 2 ^ Nat.clog 2 (n * K_j +
          Nat.ceil (Real.logb 2 (hashed.C_star * (2 : ℝ) * ((g_of l : ℝ) + 1))))
        ((n * K_j : ℕ) : ℝ) + 8 * (k_bins_ub : ℝ) + 75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε')) ≤
          (2 : ℝ) ^ (42 : ℕ) * paperLog hashed.C_star *
            ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P_s (AdaptiveBatchProtocol.iidSupply ρ))
          (fun tr => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut tr i - ρ.exp_val (O i)|) ≤ δ)) := by
  intro ε' J g_of
  let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
  let b_runs : ℕ := 2 * k_med + 1
  obtain ⟨hε'0, hε'1, hε'le, _, hMeps'2, _, hinv2, hPL'⟩ := eps_half_bounds hM hε0 hε1
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  have hlog2 : Real.logb 2 (((2 ^ 1 : ℕ) : ℝ)) = 1 := by simp
  have hPLM_pos : 0 < paperLog (M : ℝ) := lt_of_lt_of_le zero_lt_one (paperLog_ge_one _)
  have hPLMd_nn : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_ge_one _).trans' zero_le_one
  have hb_runs_bd := median_amp_b_runs_le hM hδ0 hδ1
  -- Call Proposition H.3 ideal & Theorem H.8 ideal at `ε'`, `k_q = 1` (NO `ρ`!)
  obtain ⟨⟨B_f, P_f_one, hf_b, hf_c, _, hfresh_fail⟩,
          ⟨B_r, S_r_one, P_r_one, hmeas_r, hr_b, hr_c, hr_q, hret_fail⟩⟩ :=
    prop_single_pass_peeling_ideal_of_engine hn hM hS hε'0 hε'1 hMeps'2 le_rfl h1_le_max O hO fresh
  obtain ⟨B_s, P_s, hs_b, hs_c, hs_q, hspace_fail⟩ :=
    thm_probe_space_ideal_of_engine hn hM hS hε'0 hε'1 hMeps'2 hδ0 hδ1 le_rfl h1_le_max O hO hashed
  have h10_le_5 : 1 / (10 * (M : ℝ) ^ 2) ≤ 1 / (5 * (M : ℝ) ^ 2) := by
    have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  let P_r : (Fin (sumSeeds b_runs (fun _ => S_r_one)) → ℝ) → AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B_r :=
    seededMedianAmpProto k_med P_r_one
  let P_f : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B_f :=
    medianAmpProto k_med P_f_one
  refine ⟨⟨B_r, sumSeeds b_runs (fun _ => S_r_one), P_r, ?_, ?_, ?_, ?_⟩,
          ⟨B_f, P_f, ?_, ?_, ?_⟩,
          ⟨B_s, P_s, ?_, ?_, ?_, ?_⟩⟩
  · -- Retained batch
    have h2 : (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2 ≤
        (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 := by
      have hrew1 : (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2 =
          ((10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4) * (1 / ε' ^ 2) := by ring
      have hrew2 : (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 =
          ((10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4) * (4 / ε ^ 2) := by ring
      rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
    exact hr_b.trans h2
  · -- Retained total copies
    intro u tr
    have htr := transcriptCopies_seededMedianAmpProto_real_le k_med P_r_one hr_c u tr
    refine htr.trans ?_
    calc (b_runs : ℝ) * ((10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε' ^ 2)
        ≤ (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
          ((10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε' ^ 2) :=
          mul_le_mul_of_nonneg_right hb_runs_bd (by positivity)
      _ = ((11 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
          (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)) * (1 / ε' ^ 2) := by
          field_simp [hPLM_pos.ne', hε'0.ne']
      _ ≤ ((11 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
          (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)) * (4 / ε ^ 2) :=
          mul_le_mul_of_nonneg_left hinv2 (by positivity)
      _ = (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
          (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2 := by ring
  · -- Retained extra qubits
    intro j l P_comp
    have h1 := hr_q j
    have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hPL0 : 0 ≤ paperLog ((M : ℝ) / ε) := (paperLog_ge_one _).trans' zero_le_one
    have h251 : (2 : ℝ) ^ (50 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε')) ≤
        (2 : ℝ) ^ (51 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) := by
      have hpow : (2 : ℝ) ^ (51 : ℕ) = 2 * (2 : ℝ) ^ (50 : ℕ) := by norm_num
      rw [hpow]; nlinarith
    exact h1.trans h251
  · -- Retained `∀ ρ` accuracy `≤ δ`
    intro ρ
    have hret_med := (median_amp_runs_of_inv_sq hM hδ0 hδ1 (avgOutputLaw P_r_one hmeas_r ρ)
      (peelingMidAt J) (fun i => ρ.exp_val (O i)) ((hret_fail ρ).trans h10_le_5)).1
    have hmono : probEvent (probProdPi (fun _ : Fin b_runs => avgOutputLaw P_r_one hmeas_r ρ))
        (fun runs => ∃ i : Fin M, ε < |realMedian (fun r => peelingMidAt J (runs r) i) - ρ.exp_val (O i)|) ≤ δ :=
      (probEvent_mono _ fun runs ⟨i, hi⟩ => ⟨i, lt_of_le_of_lt hε'le hi⟩).trans hret_med
    have hrew : (fun u => probEvent (AdaptiveBatchProtocol.transcriptLaw (P_r u) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun tr => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut tr i - ρ.exp_val (O i)|)) =
        fun u => probEvent (AdaptiveBatchProtocol.protocolLaw (seededRepeatIndep b_runs P_r_one u) ρ)
          (fun runs => ∃ i : Fin M, ε < |realMedian (fun r => peelingMidAt J (runs r) i) - ρ.exp_val (O i)|) :=
      funext fun u => probEvent_transcriptLaw_seededMedianAmpProto_eq k_med P_r_one u ρ
        (fun v => ∃ i : Fin M, ε < |v i - ρ.exp_val (O i)|)
    rw [hrew, ← probEvent_avgOutputLaw (seededRepeatIndep b_runs P_r_one) (seededRepeatIndep_meas b_runs P_r_one hmeas_r) ρ,
      avgOutputLaw_seededRepeatIndep]
    exact hmono
  · -- Fresh batch
    have h1 := hf_b; rw [hlog2, mul_one] at h1
    have h2 : (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 ≤
        (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 := by
      have hrew1 : (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 =
          ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2) * (1 / ε' ^ 2) := by ring
      have hrew2 : (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 =
          ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2) * (4 / ε ^ 2) := by ring
      rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
    exact h1.trans h2
  · -- Fresh total copies
    intro tr
    have hCf_pos : 0 < fresh.C_fresh := lt_of_lt_of_le zero_lt_one fresh.hC_fresh
    have hfc' : ∀ tr_one : AdaptiveBatchProtocol.Transcript P_f_one,
        (AdaptiveBatchProtocol.transcriptCopies tr_one : ℝ) ≤
        (4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh *
          (paperLog (M : ℝ)) ^ 6 / ε' ^ 2 := fun tr_one => by
      have h1 := hf_c tr_one
      rw [hlog2, one_pow, mul_one] at h1
      have hcast2 : ((2 ^ 1 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
      rw [hcast2] at h1
      have hrew : (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh * (2 : ℝ) ^ 2 *
          (paperLog (M : ℝ)) ^ 6 / ε' ^ 2 =
          (4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh *
            (paperLog (M : ℝ)) ^ 6 / ε' ^ 2 := by ring
      rwa [hrew] at h1
    have htr := transcriptCopies_medianAmpProto_real_le k_med P_f_one hfc' tr
    refine htr.trans ?_
    calc (b_runs : ℝ) * ((4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh *
            (paperLog (M : ℝ)) ^ 6 / ε' ^ 2)
        ≤ (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
          ((4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh *
            (paperLog (M : ℝ)) ^ 6 / ε' ^ 2) :=
          mul_le_mul_of_nonneg_right hb_runs_bd (by positivity)
      _ = ((11 * 4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)) * (1 / ε' ^ 2) := by
          field_simp [hPLM_pos.ne', hε'0.ne']
      _ ≤ ((11 * 4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)) * (4 / ε ^ 2) :=
          mul_le_mul_of_nonneg_left hinv2 (by positivity)
      _ = (44 * 4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2 := by ring
  · -- Fresh `∀ ρ` accuracy `≤ δ`
    intro ρ
    have hfresh_med := (median_amp_runs_of_inv_sq hM hδ0 hδ1 (AdaptiveBatchProtocol.protocolLaw P_f_one ρ)
      (peelingMidAt J) (fun i => ρ.exp_val (O i)) ((hfresh_fail ρ).trans h10_le_5)).1
    rw [probEvent_transcriptLaw_medianAmpProto_eq k_med P_f_one ρ
      (fun v => ∃ i : Fin M, ε < |v i - ρ.exp_val (O i)|)]
    exact (probEvent_mono _ fun runs ⟨i, hi⟩ => ⟨i, lt_of_le_of_lt hε'le hi⟩).trans hfresh_med
  · -- Probe-space batch
    have h1 := hs_b; rw [hlog2, mul_one] at h1
    have h2 : (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 ≤
        (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 := by
      have hrew1 : (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 =
          ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2) * (1 / ε' ^ 2) := by ring
      have hrew2 : (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 =
          ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2) * (4 / ε ^ 2) := by ring
      rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
    exact h1.trans h2
  · -- Probe-space total copies
    intro tr
    have h1 := hs_c tr; rw [hlog2] at h1
    have hCh_pos : 0 < hashed.C_hash := lt_of_lt_of_le zero_lt_one hashed.hC_hash
    have hrew1 : (11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash *
        ((2 ^ 1 : ℕ) : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε' ^ 2 * 1 ^ 2) =
        ((4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)) * (1 / ε' ^ 2) := by norm_num; ring
    have hrew2 : (4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash *
        (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2 =
        ((4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)) * (4 / ε ^ 2) := by ring
    refine h1.trans ?_
    rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
  · -- Probe-space live qubits
    intro j l K_j k_bins_ub
    have h1 := hs_q j; rw [hlog2, mul_one] at h1
    have hPLCs : 0 ≤ paperLog hashed.C_star := (paperLog_ge_one _).trans' zero_le_one
    have h2 : (S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 ≤
        4 * ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) := by
      have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
      have hterm : (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 ≤
          4 * ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) := by
        have hrew1 : (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 =
            ((n : ℝ) * (paperLog (M : ℝ)) ^ 2) * (1 / ε' ^ 2) := by ring
        have hrew2 : 4 * ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) =
            ((n : ℝ) * (paperLog (M : ℝ)) ^ 2) * (4 / ε ^ 2) := by ring
        rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
      linarith
    have h42 : (2 : ℝ) ^ (40 : ℕ) * paperLog hashed.C_star *
        ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2) ≤
        (2 : ℝ) ^ (42 : ℕ) * paperLog hashed.C_star *
        ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) := by
      have hpow : (2 : ℝ) ^ (42 : ℕ) = (2 : ℝ) ^ (40 : ℕ) * 4 := by norm_num
      rw [hpow]
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ) * paperLog hashed.C_star)
      linarith [show (2 : ℝ) ^ (40 : ℕ) * paperLog hashed.C_star *
          (4 * ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2)) =
          (2 : ℝ) ^ (40 : ℕ) * 4 * paperLog hashed.C_star *
          ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) by ring]
    have hcast2 : ((2 ^ 1 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    dsimp only [k_bins_ub, K_j, l, J, g_of, ε'] at h1 ⊢
    rw [hcast2] at h1
    exact h1.trans h42
  · -- Probe-space `∀ ρ` accuracy `≤ δ`
    intro ρ
    exact (probEvent_mono _ fun tr ⟨i, hi⟩ => ⟨i, lt_of_le_of_lt hε'le hi⟩).trans (hspace_fail ρ)

/-- **Main Theorem 2 — Full Compiled Polynomial-Time Version (`thm:main-general`, `sec_intro.tex:185-197`,
    `sec_general_st.tex:161-169`, parameterized by `sk : SolovayKitaevSpec`):**
    ZERO `RetainedL2EngineSpec` (retained branch wired directly to certified `thm_keep`!).
    Constructs genuine state-independent `AdaptiveBatchProtocol` objects BEFORE `∀ ρ : MState (QubitVec n)`
    for all three implementations (retained batch, fresh unfiltered, fresh space-optimal CountSketch),
    proving actual `B_*` and `transcriptCopies` bounds, `∀ ρ` failure `≤ δ` AND TV compilation tolerance
    (`≤ 1 / (20 M^2)` for retained/fresh, `≤ 1 / (10 M^2)` for probe-space), extra/live qubits, per-run
    Clifford+T gates `Õ(M^2 S / ε + M n / ε^2)`, and total time `poly(n, M, S, 1/ε, log(1/δ))`. -/
theorem thm_main_general_compiled_of_engine {n M a S : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec)
    (fresh : FreshL2EngineSpec) (hashed : HashedFeedbackRateSpec) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    let b_runs : ℕ := 2 * k_med + 1
    let g_of : ℕ → ℕ := fun l => Nat.clog 2 ((peelingX M l) ^ 2)
    let spaceStageBatches : ℕ → ℝ := fun l =>
      (4096 * 2 : ℝ) + hashed.C_hash * (2 : ℝ) ^ 2 * ((g_of l : ℝ) + 1) ^ 3
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    -- (1) Compiled retained batch (directly from certified `thm_keep`!)
    (∃ (B_r S_r : ℕ)
      (P_r_one : (Fin S_r → ℝ) → AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r)
      (hmeas_r : ∀ (ρ : MState (QubitVec n)) (traj : Fin J → PeelingSigns M),
        Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P_r_one u) ρ traj : ℝ))),
      (B_r : ℝ) ≤ (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ (u : Fin (sumSeeds b_runs (fun _ => S_r)) → ℝ)
        (tr : AdaptiveBatchProtocol.Transcript (seededMedianAmpProto k_med P_r_one u)),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      ((∑ j : Fin J,
        (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          ((2 : ℝ) ^ (33 : ℕ) * (M : ℝ) * (peelingAExp M (J - 1 - j.val) : ℝ) ^ 3) *
          ((projectivePhaseResources n M (peelingKExp M 1 j.val (J - 1 - j.val))
            (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ)) ≤
        sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (171 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          L_gate ^ (sk.polyDeg + 9)) ∧
      (∀ ρ : MState (QubitVec n),
        avgBox (sumSeeds b_runs (fun _ => S_r)) (fun u =>
          probEvent (AdaptiveBatchProtocol.transcriptLaw (seededMedianAmpProto k_med P_r_one u)
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun tr => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut tr i - ρ.exp_val (O i)|)) ≤ δ ∧
        ∀ (compRun : ProbDistribution (Fin J → PeelingSigns M)),
          tvDist compRun (avgOutputLaw P_r_one hmeas_r ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) →
          probEvent (probProdPi (fun _ : Fin b_runs => compRun)) (fun runs =>
            ∃ i : Fin M, ε < |realMedian (fun r => peelingMidAt J (runs r) i) - ρ.exp_val (O i)|) ≤ δ)) ∧
    -- (2) Compiled fresh unfiltered
    (∃ (B_f : ℕ) (P_f_one : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f),
      (B_f : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
      (∀ tr : AdaptiveBatchProtocol.Transcript (medianAmpProto k_med P_f_one),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (44 * 4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      ((∑ j : Fin J,
        (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          (fresh.C_fresh * (64 * (2 : ℝ)) ^ 2 * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) *
          ((2 : ℝ) ^ (12 : ℕ) * (M : ℝ) * (peelingAExp M (J - 1 - j.val) : ℝ)) *
          ((projectivePhaseResources n M (peelingKExp M 1 j.val (J - 1 - j.val))
            (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ)) ≤
        sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (174 : ℕ) * fresh.C_fresh *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          L_gate ^ (sk.polyDeg + 10)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw (medianAmpProto k_med P_f_one) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun tr => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut tr i - ρ.exp_val (O i)|) ≤ δ ∧
        ∀ (compRun : ProbDistribution (Fin J → PeelingSigns M)),
          tvDist compRun (AdaptiveBatchProtocol.protocolLaw P_f_one ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) →
          probEvent (probProdPi (fun _ : Fin b_runs => compRun)) (fun runs =>
            ∃ i : Fin M, ε < |realMedian (fun r => peelingMidAt J (runs r) i) - ρ.exp_val (O i)|) ≤ δ)) ∧
    -- (3) Compiled fresh space-optimal
    (∃ (B_s : ℕ) (P_s_one : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_s),
      (B_s : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
      (∀ tr : AdaptiveBatchProtocol.Transcript (medianAmpProto k_med P_s_one),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ j : Fin J,
        let l := J - 1 - j.val
        let K_j := peelingK M 1 j.val l
        let res := projectivePhaseResources n M (peelingKExp M 1 j.val l) (peelingAExp M l) a S 0 sk
        let k_bins_ub : ℕ := 2 ^ Nat.clog 2 (n * K_j +
          Nat.ceil (Real.logb 2 (hashed.C_star * (2 : ℝ) * ((g_of l : ℝ) + 1))))
        ((n * K_j : ℕ) : ℝ) + 8 * (k_bins_ub : ℝ) + (res.auxQubits : ℝ) ≤
          (2 : ℝ) ^ (42 : ℕ) * paperLog hashed.C_star *
            ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2)) ∧
      ((b_runs : ℝ) * ∑ j : Fin J,
          (peelingStages M 1 (J - 1 - j.val) : ℝ) * spaceStageBatches (J - 1 - j.val) *
          (2 * (peelingX M (J - 1 - j.val) : ℝ)) *
          ((projectivePhaseResources n M (peelingKExp M 1 j.val (J - 1 - j.val))
            (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ) ≤
        sk.constC * (33600 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (240 : ℕ) * hashed.C_hash *
          paperLog ((M : ℝ) / δ) *
          (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε) ^ (sk.polyDeg + 70)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw (medianAmpProto k_med P_s_one) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun tr => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut tr i - ρ.exp_val (O i)|) ≤ δ ∧
        ∀ (compRun : ProbDistribution (Fin J → PeelingSigns M)),
          tvDist compRun (AdaptiveBatchProtocol.protocolLaw P_s_one ρ) ≤ 1 / (10 * (M : ℝ) ^ 2) →
          probEvent (probProdPi (fun _ : Fin b_runs => compRun)) (fun runs =>
            ∃ i : Fin M, ε < |realMedian (fun r => peelingMidAt J (runs r) i) - ρ.exp_val (O i)|) ≤ δ)) := by
  intro ε' J k_med b_runs g_of spaceStageBatches L_gate
  obtain ⟨hε'0, hε'1, hε'le, _, hMeps'2, hinv1, hinv2, _⟩ := eps_half_bounds hM hε0 hε1
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  have hlog2 : Real.logb 2 (((2 ^ 1 : ℕ) : ℝ)) = 1 := by simp
  have hPLM_pos : 0 < paperLog (M : ℝ) := lt_of_lt_of_le zero_lt_one (paperLog_ge_one _)
  have hPLMd_nn : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_ge_one _).trans' zero_le_one
  have hb_runs_bd := median_amp_b_runs_le hM hδ0 hδ1
  have hL_ge1 : 1 ≤ L_gate := paperLog_ge_one _
  have hL_nn : 0 ≤ L_gate := by linarith
  have hL'_le : paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε')) ≤ 2 * L_gate := by
    have harg : max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε') ≤
        2 * max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) := by
      refine max_le (by linarith [le_max_left (2 : ℝ) ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)]) ?_
      have h1 : (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε' ≤
          2 * ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) := by
        rw [show (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε' =
            ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ)) * (1 / ε') by ring,
          show 2 * ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) =
            ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ)) * (2 / ε) by ring]
        exact mul_le_mul_of_nonneg_left hinv1 (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    have hlog : Real.logb 2 (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε')) ≤
        Real.logb 2 (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)) + 1 := by
      calc Real.logb 2 _ ≤ Real.logb 2 (2 * max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) harg
        _ = Real.logb 2 2 + Real.logb 2 (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)) :=
            Real.logb_mul (by norm_num) (by positivity)
        _ = Real.logb 2 (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)) + 1 := by
            rw [Real.logb_self_eq_one one_lt_two]; ring
    unfold paperLog L_gate
    exact max_le (by linarith) (by linarith [logb_two_le_paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))])
  have hsum_eps : (M : ℝ) ^ 2 * (S : ℝ) / ε' + (M : ℝ) * (n : ℝ) / ε' ^ 2 ≤
      4 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) := by
    have h1 : (M : ℝ) ^ 2 * (S : ℝ) / ε' ≤ 2 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) := by
      rw [show (M : ℝ) ^ 2 * (S : ℝ) / ε' = ((M : ℝ) ^ 2 * (S : ℝ)) * (1 / ε') by ring,
        show 2 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) = ((M : ℝ) ^ 2 * (S : ℝ)) * (2 / ε) by ring]
      exact mul_le_mul_of_nonneg_left hinv1 (by positivity)
    have h2 : (M : ℝ) * (n : ℝ) / ε' ^ 2 ≤ 4 * ((M : ℝ) * (n : ℝ) / ε ^ 2) := by
      rw [show (M : ℝ) * (n : ℝ) / ε' ^ 2 = ((M : ℝ) * (n : ℝ)) * (1 / ε' ^ 2) by ring,
        show 4 * ((M : ℝ) * (n : ℝ) / ε ^ 2) = ((M : ℝ) * (n : ℝ)) * (4 / ε ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
    have hnn : 0 ≤ (M : ℝ) ^ 2 * (S : ℝ) / ε := by positivity
    linarith
  -- Invoke Prop. H.3 compiled, Lemma H.5, Theorem H.8 compiled at `ε'`, `k_q = 1` (NO `ρ`, NO `retained`!)
  obtain ⟨⟨B_f, P_f_one, hf_b, hf_c, _, hfresh_fail⟩,
          ⟨B_r, S_r, P_r_one, hmeas_r, hr_b, hr_c, _, hr_gates, hret_fail⟩⟩ :=
    prop_single_pass_peeling_of_engine hn hM haS hS hε'0 hε'1 hMeps'2 le_rfl h1_le_max
      O hO U_O hU_O hU_zb sk fresh
  have hcompile := lem_shared_qsvt_compile_of_engine hn hM haS hS hε'0 hε'1 hMeps'2 le_rfl h1_le_max
    O hO U_O hU_O hU_zb sk fresh
  obtain ⟨B_s, P_s_one, hs_b, hs_c, hs_live, hs_time, hs_all⟩ :=
    thm_probe_space_of_engine hn hM haS hS hε'0 hε'1 hMeps'2 hδ0 hδ1 le_rfl h1_le_max
      O hO U_O hU_O hU_zb sk hashed
  have hamp_of_tv20 : ∀ (ρ : MState (QubitVec n)) (oneRun : ProbDistribution (Fin J → PeelingSigns M)),
      probEvent oneRun (fun traj => ∃ i : Fin M, ε' < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
        1 / (10 * (M : ℝ) ^ 2) →
      ∀ (compRun : ProbDistribution (Fin J → PeelingSigns M)),
        tvDist compRun oneRun ≤ 1 / (20 * (M : ℝ) ^ 2) →
        probEvent (probProdPi (fun _ : Fin b_runs => compRun)) (fun runs =>
          ∃ i : Fin M, ε < |realMedian (fun r => peelingMidAt J (runs r) i) - ρ.exp_val (O i)|) ≤ δ := by
    intro ρ oneRun hone compRun htv
    have hcomp := (compiled_fail_le_of_tv compRun oneRun
      (fun traj => ∃ i : Fin M, ε' < |peelingMidAt J traj i - ρ.exp_val (O i)|) hone htv).2
    have hmed := (median_amp_runs_of_inv_sq hM hδ0 hδ1 compRun (peelingMidAt J) (fun i => ρ.exp_val (O i)) hcomp).1
    exact (probEvent_mono _ fun runs ⟨i, hi⟩ => ⟨i, lt_of_le_of_lt hε'le hi⟩).trans hmed
  have hsk_pos := sk.constC_pos
  have h16800 : (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ sk.polyDeg = (16800 : ℝ) ^ sk.polyDeg := by
    rw [← mul_pow]; norm_num
  have h33600 : (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ sk.polyDeg = (33600 : ℝ) ^ sk.polyDeg := by
    rw [← mul_pow]; norm_num
  refine ⟨⟨B_r, S_r, P_r_one, hmeas_r, ?_, ?_, ?_, ?_⟩,
          ⟨B_f, P_f_one, ?_, ?_, ?_, ?_⟩,
          ⟨B_s, P_s_one, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- Retained batch
    have h2 : (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2 ≤
        (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 := by
      have hrew1 : (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2 =
          ((10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4) * (1 / ε' ^ 2) := by ring
      have hrew2 : (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 =
          ((10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4) * (4 / ε ^ 2) := by ring
      rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
    exact hr_b.trans h2
  · -- Retained total copies
    intro u tr
    have htr := transcriptCopies_seededMedianAmpProto_real_le k_med P_r_one hr_c u tr
    refine htr.trans ?_
    calc (b_runs : ℝ) * ((10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε' ^ 2)
        ≤ (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
          ((10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε' ^ 2) :=
          mul_le_mul_of_nonneg_right hb_runs_bd (by positivity)
      _ = ((11 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
          (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)) * (1 / ε' ^ 2) := by
          field_simp [hPLM_pos.ne', hε'0.ne']
      _ ≤ ((11 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
          (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)) * (4 / ε ^ 2) :=
          mul_le_mul_of_nonneg_left hinv2 (by positivity)
      _ = (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
          (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2 := by ring
  · -- Retained per-run Clifford+T gate bound at `ε`
    have hL9 : (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε'))) ^ (sk.polyDeg + 9) ≤
        (2 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (9 : ℕ) * L_gate ^ (sk.polyDeg + 9) := by
      calc _ ≤ (2 * L_gate) ^ (sk.polyDeg + 9) :=
            pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hL'_le _
        _ = (2 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (9 : ℕ) * L_gate ^ (sk.polyDeg + 9) := by
            rw [mul_pow, pow_add]
    refine hr_gates.trans ?_
    calc sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε' + (M : ℝ) * (n : ℝ) / ε' ^ 2) *
          (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε'))) ^ (sk.polyDeg + 9)
        ≤ sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
          (4 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2)) *
          ((2 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (9 : ℕ) * L_gate ^ (sk.polyDeg + 9)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum_eps (by positivity)) hL9
            (pow_nonneg ((paperLog_ge_one _).trans' zero_le_one) _) (by positivity)
      _ = sk.constC * ((8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ sk.polyDeg) *
          ((2 : ℝ) ^ (160 : ℕ) * 4 * (2 : ℝ) ^ (9 : ℕ)) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 9) := by ring
      _ = sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (171 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 9) := by
          rw [h16800]; norm_num
  · -- Retained `∀ ρ` accuracy + TV compilation
    intro ρ
    refine ⟨?_, hamp_of_tv20 ρ (avgOutputLaw P_r_one hmeas_r ρ) (hret_fail ρ)⟩
    have hrew : (fun u => probEvent (AdaptiveBatchProtocol.transcriptLaw
        (seededMedianAmpProto k_med P_r_one u) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun tr => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut tr i - ρ.exp_val (O i)|)) =
        fun u => probEvent (AdaptiveBatchProtocol.protocolLaw (seededRepeatIndep b_runs P_r_one u) ρ)
          (fun runs => ∃ i : Fin M, ε < |realMedian (fun r => peelingMidAt J (runs r) i) - ρ.exp_val (O i)|) :=
      funext fun u => probEvent_transcriptLaw_seededMedianAmpProto_eq k_med P_r_one u ρ
        (fun v => ∃ i : Fin M, ε < |v i - ρ.exp_val (O i)|)
    rw [hrew, ← probEvent_avgOutputLaw (seededRepeatIndep b_runs P_r_one) (seededRepeatIndep_meas b_runs P_r_one hmeas_r) ρ,
      avgOutputLaw_seededRepeatIndep]
    exact hamp_of_tv20 ρ (avgOutputLaw P_r_one hmeas_r ρ) (hret_fail ρ) (avgOutputLaw P_r_one hmeas_r ρ)
      (by unfold tvDist; simp)
  · -- Fresh batch
    have h1 := hf_b; rw [hlog2, mul_one] at h1
    have h2 : (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 ≤
        (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 := by
      have hrew1 : (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 =
          ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2) * (1 / ε' ^ 2) := by ring
      have hrew2 : (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 =
          ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2) * (4 / ε ^ 2) := by ring
      rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
    exact h1.trans h2
  · -- Fresh total copies
    intro tr
    have hCf_pos : 0 < fresh.C_fresh := lt_of_lt_of_le zero_lt_one fresh.hC_fresh
    have hfc' : ∀ tr_one : AdaptiveBatchProtocol.Transcript P_f_one,
        (AdaptiveBatchProtocol.transcriptCopies tr_one : ℝ) ≤
        (4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh *
          (paperLog (M : ℝ)) ^ 6 / ε' ^ 2 := fun tr_one => by
      have h1 := hf_c tr_one
      rw [hlog2, one_pow, mul_one] at h1
      have hcast2 : ((2 ^ 1 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
      rw [hcast2] at h1
      have hrew : (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh * (2 : ℝ) ^ 2 *
          (paperLog (M : ℝ)) ^ 6 / ε' ^ 2 =
          (4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh *
            (paperLog (M : ℝ)) ^ 6 / ε' ^ 2 := by ring
      rwa [hrew] at h1
    have htr := transcriptCopies_medianAmpProto_real_le k_med P_f_one hfc' tr
    refine htr.trans ?_
    calc (b_runs : ℝ) * ((4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh *
            (paperLog (M : ℝ)) ^ 6 / ε' ^ 2)
        ≤ (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
          ((4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh *
            (paperLog (M : ℝ)) ^ 6 / ε' ^ 2) :=
          mul_le_mul_of_nonneg_right hb_runs_bd (by positivity)
      _ = ((11 * 4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)) * (1 / ε' ^ 2) := by
          field_simp [hPLM_pos.ne', hε'0.ne']
      _ ≤ ((11 * 4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)) * (4 / ε ^ 2) :=
          mul_le_mul_of_nonneg_left hinv2 (by positivity)
      _ = (44 * 4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2 := by ring
  · -- Fresh unfiltered per-run Clifford+T gate bound at `ε`
    have hL10 : (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε'))) ^ (sk.polyDeg + 10) ≤
        (2 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (10 : ℕ) * L_gate ^ (sk.polyDeg + 10) := by
      calc _ ≤ (2 * L_gate) ^ (sk.polyDeg + 10) :=
            pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hL'_le _
        _ = (2 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (10 : ℕ) * L_gate ^ (sk.polyDeg + 10) := by
            rw [mul_pow, pow_add]
    have hCf_pos : 0 < fresh.C_fresh := lt_of_lt_of_le zero_lt_one fresh.hC_fresh
    have hcg := hcompile.2.2.2.2.1
    have hcast2 : ((2 ^ 1 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hcast2] at hcg
    refine hcg.trans ?_
    calc sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) * fresh.C_fresh * (2 : ℝ) ^ 2 *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε' + (M : ℝ) * (n : ℝ) / ε' ^ 2) *
          (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε'))) ^ (sk.polyDeg + 10)
        ≤ sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) * fresh.C_fresh * (2 : ℝ) ^ 2 *
          (4 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2)) *
          ((2 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (10 : ℕ) * L_gate ^ (sk.polyDeg + 10)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum_eps (by positivity)) hL10
            (pow_nonneg ((paperLog_ge_one _).trans' zero_le_one) _) (by positivity)
      _ = sk.constC * ((8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ sk.polyDeg) *
          ((2 : ℝ) ^ (160 : ℕ) * (2 : ℝ) ^ 2 * 4 * (2 : ℝ) ^ (10 : ℕ)) * fresh.C_fresh *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 10) := by ring
      _ = sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (174 : ℕ) * fresh.C_fresh *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 10) := by
          rw [h16800]; norm_num
  · -- Fresh `∀ ρ` accuracy + TV compilation
    intro ρ
    refine ⟨?_, hamp_of_tv20 ρ (AdaptiveBatchProtocol.protocolLaw P_f_one ρ) (hfresh_fail ρ)⟩
    rw [probEvent_transcriptLaw_medianAmpProto_eq k_med P_f_one ρ
      (fun v => ∃ i : Fin M, ε < |v i - ρ.exp_val (O i)|)]
    exact hamp_of_tv20 ρ (AdaptiveBatchProtocol.protocolLaw P_f_one ρ) (hfresh_fail ρ)
      (AdaptiveBatchProtocol.protocolLaw P_f_one ρ) (by unfold tvDist; simp)
  · -- Probe-space batch
    have h1 := hs_b; rw [hlog2, mul_one] at h1
    have h2 : (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 ≤
        (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 := by
      have hrew1 : (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 =
          ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2) * (1 / ε' ^ 2) := by ring
      have hrew2 : (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 =
          ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2) * (4 / ε ^ 2) := by ring
      rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
    exact h1.trans h2
  · -- Probe-space total copies
    intro tr
    have h1 := hs_c tr; rw [hlog2] at h1
    have hCh_pos : 0 < hashed.C_hash := lt_of_lt_of_le zero_lt_one hashed.hC_hash
    have hrew1 : (11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash *
        ((2 ^ 1 : ℕ) : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε' ^ 2 * 1 ^ 2) =
        ((4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)) * (1 / ε' ^ 2) := by norm_num; ring
    have hrew2 : (4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash *
        (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2 =
        ((4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashed.C_hash *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)) * (4 / ε ^ 2) := by ring
    refine h1.trans ?_
    rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
  · -- Probe-space live qubits at `ε`
    intro j l K_j res k_bins_ub
    have h1 := hs_live j; rw [hlog2, mul_one] at h1
    have hPLCs : 0 ≤ paperLog hashed.C_star := (paperLog_ge_one _).trans' zero_le_one
    have h2 : (S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 ≤
        4 * ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) := by
      have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
      have hterm : (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 ≤
          4 * ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) := by
        have hrew1 : (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 =
            ((n : ℝ) * (paperLog (M : ℝ)) ^ 2) * (1 / ε' ^ 2) := by ring
        have hrew2 : 4 * ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) =
            ((n : ℝ) * (paperLog (M : ℝ)) ^ 2) * (4 / ε ^ 2) := by ring
        rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
      linarith
    have h42 : (2 : ℝ) ^ (40 : ℕ) * paperLog hashed.C_star *
        ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2) ≤
        (2 : ℝ) ^ (42 : ℕ) * paperLog hashed.C_star *
        ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) := by
      have hpow : (2 : ℝ) ^ (42 : ℕ) = (2 : ℝ) ^ (40 : ℕ) * 4 := by norm_num
      rw [hpow]
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ) * paperLog hashed.C_star)
      linarith [show (2 : ℝ) ^ (40 : ℕ) * paperLog hashed.C_star *
          (4 * ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2)) =
          (2 : ℝ) ^ (40 : ℕ) * 4 * paperLog hashed.C_star *
          ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) by ring]
    have hcast2 : ((2 ^ 1 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    dsimp only [k_bins_ub, res, K_j, l, J, g_of, ε'] at h1 ⊢
    rw [hcast2] at h1
    exact h1.trans h42
  · -- Probe-space total polynomial time at `ε`
    have hCh_pos : 0 < hashed.C_hash := lt_of_lt_of_le zero_lt_one hashed.hC_hash
    have hP'_le : ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε' ≤ 2 * (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε) := by
      rw [show ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε' = (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ)) * (1 / ε') by ring,
        show 2 * (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε) = (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ)) * (2 / ε) by ring]
      exact mul_le_mul_of_nonneg_left hinv1 (by positivity)
    have hP70 : (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε') ^ (sk.polyDeg + 70) ≤
        (2 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (70 : ℕ) * (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε) ^ (sk.polyDeg + 70) := by
      calc _ ≤ (2 * (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε)) ^ (sk.polyDeg + 70) :=
            pow_le_pow_left₀ (by positivity) hP'_le _
        _ = (2 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (70 : ℕ) * (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε) ^ (sk.polyDeg + 70) := by
            rw [mul_pow, pow_add]
    have hsb_eq : ∀ l, spaceStageBatches l =
        (4096 * (1 + ((1 : ℕ) : ℝ)) : ℝ) + hashed.C_hash * ((2 ^ 1 : ℕ) : ℝ) ^ 2 * ((g_of l : ℝ) + 1) ^ 3 := by
      intro l; dsimp only [spaceStageBatches]; norm_num
    simp_rw [hsb_eq]
    dsimp only [b_runs, k_med, J, g_of, ε'] at hs_time ⊢
    refine hs_time.trans ?_
    calc sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (170 : ℕ) * hashed.C_hash *
          paperLog ((M : ℝ) / δ) * (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε') ^ (sk.polyDeg + 70)
        ≤ sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (170 : ℕ) * hashed.C_hash *
          paperLog ((M : ℝ) / δ) *
          ((2 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (70 : ℕ) * (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε) ^ (sk.polyDeg + 70)) :=
          mul_le_mul_of_nonneg_left hP70 (by have := paperLog_ge_one ((M : ℝ) / δ); positivity)
      _ = sk.constC * ((16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ sk.polyDeg) *
          ((2 : ℝ) ^ (170 : ℕ) * (2 : ℝ) ^ (70 : ℕ)) * hashed.C_hash *
          paperLog ((M : ℝ) / δ) * (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε) ^ (sk.polyDeg + 70) := by ring
      _ = sk.constC * (33600 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (240 : ℕ) * hashed.C_hash *
          paperLog ((M : ℝ) / δ) * (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε) ^ (sk.polyDeg + 70) := by
          rw [h33600]; norm_num
  · -- Probe-space `∀ ρ` accuracy + TV compilation
    intro ρ
    obtain ⟨hs_fail, _, hs_amp⟩ := hs_all ρ
    exact ⟨(probEvent_mono _ fun tr ⟨i, hi⟩ => ⟨i, lt_of_le_of_lt hε'le hi⟩).trans hs_fail,
      fun compRun htv => (probEvent_mono _ fun runs ⟨i, hi⟩ => ⟨i, lt_of_le_of_lt hε'le hi⟩).trans (hs_amp compRun htv)⟩

end MainTheoremGeneral

end

end WUP.GeneralTomography
