import WUP.GeneralTomography
import WUP.GeneralTomography.CompiledPeelingRealized
import WUP.GeneralTomography.CompiledFresh
import WUP.GeneralTomography.CompiledMain
import WUP.GeneralTomography.SharpRetainedH3

/-!
# Unconditional Main Theorem 2 from Realized Local-Gate Circuits (`WUP.GeneralTomography.CompiledMain2Realized`)

Completes the **Main 2 (`CostedBatchProtocol`, arbitrary `0 < ε, δ ≤ 1`)** layer of **Item 05**
(`H.1 · H.5–H.7 · Main 2`, `app_general_circuits.tex:10–117`):

- Accepts explicit finite local-gate circuits `C : Fin M → LocalGateCircuitDesc a n S`
  (**ZERO** opaque `U_O`, **ZERO** `SolovayKitaevSpec`, **ZERO** `FreshL2EngineSpec` premises!).
- Instantiates the shared address-indexed Clifford+T sampler `RealizedLevelSampler` at every
  peeling level with `unconditionalFiniteSynthSpec` (backed by certified `uniformSolovayKitaevInstance`),
  passing its **actual realized Clifford+T gate count** `perCallGates := (S j).w_idx.length + 12 * (S j).q_M`,
  **zero oracle calls** (`perCallOracles := 0`), and **actual clean ancilla count**
  `auxQubits := (S j).w_anc` directly into:
  1. **Retained (`q = 2`)** `sharpRetainedStageCosted` + `costedMedianAmp` (from certified Item 08
     `WUP.GeneralTomography.SharpRetainedH3`) with strict `dataWidth + extraAuxWidth` wire separation
     and sharp `extraAuxWidth ≤ O(S + M + log(M / ε))`, AND
  2. **Fresh (`q = 2^{k_q}`)** `compiledFreshStageCosted` + `costedMedianAmp` (from
     `WUP.GeneralTomography.CompiledFresh`).
- Proves exact (`scale = 1, error = 0`) `compiledEffectWord` block encodings of BOTH `E_i` and `I - E_i`
  reusing `(S j).w_at i` at every level/history/stage, single-run TV `≤ 1 / (20 M^2)`, all actual
  copy/gate/work/qubit bounds, and unconditional `δ`-accuracy `∀ ρ, fail ≤ δ` on the exact same
  implemented protocols (`thm_main2_of_realized_circuits`).
-/

noncomputable section

namespace WUP.GeneralTomography

open BigOperators Matrix WUP.Foundations WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

/-! ## Section 1: Arithmetic & Summation Helpers for Actual Realized Gate Counts -/

section RealizedMain2Helpers

private lemma rm_sum_fin_rev_eq_range (J : ℕ) (f : ℕ → ℝ) :
    ∑ j : Fin J, f (J - 1 - j.val) = ∑ l ∈ Finset.range J, f l := by
  refine Finset.sum_bij (fun j _ => J - 1 - j.val) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_range.mpr (by omega)
  · intro j₁ _ j₂ _ h; ext; omega
  · intro l hl; rw [Finset.mem_range] at hl
    exact ⟨⟨J - 1 - l, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro _ _; rfl

private lemma rm_nat_sup_cast_le {ι : Type} [Fintype ι] (f : ι → ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i : ι, (f i : ℝ) ≤ B) : ((Finset.univ.sup f : ℕ) : ℝ) ≤ B := by
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne f
    rw [hi₀]; exact hf i₀
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero]; exact hB

private lemma rm_eps_half_bounds {M : ℕ} {ε : ℝ} (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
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
    linarith only [hsq, hL, hR]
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
    exact max_le (by linarith only [hPL1]) (by linarith only [hlog, hPL1, le_max_right (1 : ℝ) (Real.logb 2 ((M : ℝ) / ε))])
  exact ⟨h0, h1, hle, hhalf, h2, hinv1, hinv2, hPL⟩

private lemma rm_median_amp_b_runs_le {M : ℕ} {δ : ℝ}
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

/-- Bound actual per-call Clifford+T gates `(S j).w_idx.length + 12 * (S j).q_M` by
    `C_sk * (K_j * n + √K_j * M * S)` where
    `C_sk = max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * (2 : ℝ) ^ 43 * L_gate ^ (fsk.polyDeg + 3)`. -/
private lemma realized_perCallGates_le {n M a S k_q : ℕ} {ε : ℝ}
    (fsk : FiniteSynthSpec) (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S) (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (j : Fin (peelingLevels ε))
    (Sj : RealizedLevelSampler (ε := ε) fsk C O k_q j.val (peelingLevels ε - 1 - j.val)) :
    let l := peelingLevels ε - 1 - j.val
    let K_j := peelingK M k_q j.val l
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    ((Sj.w_idx.length + 12 * Sj.q_M : ℕ) : ℝ) ≤
      (max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * (2 : ℝ) ^ (43 : ℕ) * L_gate ^ (fsk.polyDeg + 3)) *
        ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ)) := by
  intro l K_j L_gate
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hL1 : 1 ≤ L_gate := paperLog_ge_one _
  have hK_ge1 : 1 ≤ K_j := by
    have hk := (peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)).1
    change 1 ≤ 2 ^ peelingKExp M k_q j.val l
    exact Nat.one_le_pow _ _ (by norm_num)
  have hsqrtK1 : (1 : ℝ) ≤ Real.sqrt (K_j : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK_ge1)
  have hbase1 : (1 : ℝ) ≤ (K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ) := by
    have hMS : (1 : ℝ) ≤ (M : ℝ) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hM1 hS1
    have h2 : (1 : ℝ) ≤ Real.sqrt (K_j : ℝ) * ((M : ℝ) * (S : ℝ)) := one_le_mul_of_one_le_of_one_le hsqrtK1 hMS
    have hnn : (0 : ℝ) ≤ (K_j : ℝ) * (n : ℝ) := by positivity
    linarith only [h2, hnn]
  have hqM_le : (Sj.q_M : ℝ) ≤ 2 * L_gate := by
    have hclog : (Nat.clog 2 M : ℝ) ≤ 2 * paperLog (M : ℝ) := by
      have ha0 := peelingAExp_paperLog_bounds hM 0
      have h1 : ((12 + 3 * Nat.clog 2 M : ℕ) : ℝ) ≤ 18 * paperLog (M : ℝ) := ha0.2.1
      have hPL1 : 1 ≤ paperLog (M : ℝ) := paperLog_ge_one _
      by_cases hM1' : M ≤ 1
      · have hM_eq : M = 1 := by omega
        have hclog1 : Nat.clog 2 1 = 0 := by decide
        subst hM_eq
        rw [hclog1, Nat.cast_zero]
        linarith only [hPL1]
      · have hM2 : 2 ≤ M := by omega
        have hpow : (2 : ℝ) ^ (Nat.clog 2 M - 1) < (M : ℝ) := by
          have := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < M)
          exact_mod_cast this
        have hlt : ((Nat.clog 2 M - 1 : ℕ) : ℝ) < Real.logb 2 (M : ℝ) := by
          have h1' : (2 : ℝ) ^ ((Nat.clog 2 M - 1 : ℕ) : ℝ) < (M : ℝ) := by
            rw [Real.rpow_natCast]; exact hpow
          have h2' := (Real.lt_logb_iff_rpow_lt one_lt_two (by positivity : (0 : ℝ) < (M : ℝ))).mpr h1'
          exact h2'
        have hpos : 1 ≤ Nat.clog 2 M := by
          by_contra h0
          have hq0 : Nat.clog 2 M = 0 := by omega
          have hle := Nat.le_pow_clog (by norm_num : 1 < 2) M
          rw [hq0, pow_zero] at hle; omega
        rw [Nat.cast_sub hpos, Nat.cast_one] at hlt
        have hlog_le : Real.logb 2 (M : ℝ) ≤ paperLog (M : ℝ) := le_max_right _ _
        linarith only [hlt, hlog_le, hPL1]
    have hPLM : paperLog (M : ℝ) ≤ L_gate := paperLog_M_le_L_gate hM hS hε0 hε1
    rw [Sj.hqM_eq]
    linarith only [hclog, hPLM]
  have h1520 : (1520 : ℝ) ^ fsk.polyDeg ≤ (8400 : ℝ) ^ fsk.polyDeg :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hC1 : (1 : ℝ) ≤ max 1 fsk.constC := le_max_left _ _
  have h8400_1 : (1 : ℝ) ≤ (8400 : ℝ) ^ fsk.polyDeg := one_le_pow₀ (by norm_num)
  have hLpow1 : (1 : ℝ) ≤ L_gate ^ (fsk.polyDeg + 3) := one_le_pow₀ hL1
  have hL_le_pow : L_gate ≤ L_gate ^ (fsk.polyDeg + 3) := by
    calc L_gate = L_gate ^ (1 : ℕ) := (pow_one L_gate).symm
      _ ≤ L_gate ^ (fsk.polyDeg + 3) := pow_le_pow_right₀ hL1 (by omega)
  have hw1 : (Sj.w_idx.length : ℝ) ≤
      ((2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * L_gate ^ (fsk.polyDeg + 3)) *
        ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ)) := by
    have hg := Sj.hgate_actual
    have hnn1 : 0 ≤ (K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ) := by positivity
    calc (Sj.w_idx.length : ℝ)
        ≤ (2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
            ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ)) *
            L_gate ^ (fsk.polyDeg + 3) := hg
      _ ≤ (2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg *
            ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ)) *
            L_gate ^ (fsk.polyDeg + 3) := by
          gcongr
      _ = _ := by ring
  have hw2 : (12 * (Sj.q_M : ℝ)) ≤
      ((2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * L_gate ^ (fsk.polyDeg + 3)) *
        ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ)) := by
    have h24 : (24 : ℝ) ≤ (2 : ℝ) ^ (42 : ℕ) := by norm_num
    have hpref : (2 : ℝ) ^ (42 : ℕ) * L_gate ^ (fsk.polyDeg + 3) ≤
        ((2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * L_gate ^ (fsk.polyDeg + 3)) *
          ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ)) := by
      have ha : (1 : ℝ) ≤ max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg := one_le_mul_of_one_le_of_one_le hC1 h8400_1
      have hb : (1 : ℝ) ≤ (max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg) *
          ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ)) := one_le_mul_of_one_le_of_one_le ha hbase1
      have h1 := le_mul_of_one_le_right (by positivity : 0 ≤ (2 : ℝ) ^ (42 : ℕ) * L_gate ^ (fsk.polyDeg + 3)) hb
      linarith only [h1, show ((2 : ℝ) ^ (42 : ℕ) * L_gate ^ (fsk.polyDeg + 3)) *
          ((max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg) *
            ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ))) =
          ((2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * L_gate ^ (fsk.polyDeg + 3)) *
            ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ)) by ring]
    calc 12 * (Sj.q_M : ℝ) ≤ 12 * (2 * L_gate) := mul_le_mul_of_nonneg_left hqM_le (by norm_num)
      _ = 24 * L_gate := by ring
      _ ≤ (2 : ℝ) ^ (42 : ℕ) * L_gate ^ (fsk.polyDeg + 3) := mul_le_mul h24 hL_le_pow (by positivity) (by positivity)
      _ ≤ _ := hpref
  have h43 : (2 : ℝ) ^ (43 : ℕ) = 2 * (2 : ℝ) ^ (42 : ℕ) := by norm_num
  push_cast
  linarith only [hw1, hw2, show (max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * (2 : ℝ) ^ (43 : ℕ) *
      L_gate ^ (fsk.polyDeg + 3)) * ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ)) =
    2 * (((2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * L_gate ^ (fsk.polyDeg + 3)) *
      ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ))) by rw [h43]; ring]

/-- Generic Retained single-run work sum bound directly on actual realized per-call gate counts `g_of`. -/
private lemma realized_retained_work_sum_le {n M S : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (C_work C_sk : ℝ) (hC_work : 1 ≤ C_work) (hC_sk : 1 ≤ C_sk)
    (g_of : Fin (peelingLevels ε) → ℕ)
    (hg_of : ∀ j : Fin (peelingLevels ε),
      let l := peelingLevels ε - 1 - j.val
      let K_j := peelingK M 1 j.val l
      (g_of j : ℝ) ≤ C_sk * ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ))) :
    let J := peelingLevels ε
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    (∑ j : Fin J,
      let l := J - 1 - j.val
      let K_j := peelingK M 1 j.val l
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M 1 ε j
      (peelingStages M 1 l : ℝ) *
        (C_work * (M : ℝ) * (paperLog (X_l : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j))) ^ 2 *
          ((g_of j : ℝ) + 0 + ((n : ℝ) * (K_j : ℝ) + 1) * (paperLog (X_l : ℝ)) ^ 2 + (M : ℝ) + 1))) ≤
      C_work * C_sk * (2 : ℝ) ^ (117 : ℕ) *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ 10 := by
  intro J L_gate
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hL1 : 1 ≤ L_gate := paperLog_ge_one _
  have hPLM_le : paperLog (M : ℝ) ≤ L_gate := paperLog_M_le_L_gate hM hS hε0 hε1
  have hPLMeps_le : paperLog ((M : ℝ) / ε) ≤ L_gate := paperLog_Meps_le_L_gate hM hS hε0
  let a₀ : ℝ := ((12 + 3 * Nat.clog 2 M : ℕ) : ℝ)
  have ha0_bd := peelingAExp_paperLog_bounds hM 0
  have ha0_ge1 : 1 ≤ a₀ := ha0_bd.1
  have ha0_ub : a₀ ≤ 18 * L_gate := ha0_bd.2.1.trans (by linarith only [hPLM_le])
  have hJ_le : (J : ℝ) ≤ 4 * L_gate := (peelingLevels_le_four_paperLog hM hε0 hε1 hMeps2).trans (by linarith only [hPLMeps_le])
  have hterm : ∀ j : Fin J,
      let l := J - 1 - j.val
      let K_j := peelingK M 1 j.val l
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M 1 ε j
      (peelingStages M 1 l : ℝ) *
        (C_work * (M : ℝ) * (paperLog (X_l : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j))) ^ 2 *
          ((g_of j : ℝ) + 0 + ((n : ℝ) * (K_j : ℝ) + 1) * (paperLog (X_l : ℝ)) ^ 2 + (M : ℝ) + 1)) ≤
      C_work * C_sk * 2500 * L_gate ^ 2 *
        (74016 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8) +
         274 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5) +
         6 * 22 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 6) := by
    intro j l K_j X_l ξ_j
    have ha_eq : (peelingAExp M l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.1
    have hPLX : paperLog (X_l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.2.trans ha_eq
    have hal1 : (1 : ℝ) ≤ a₀ + (l : ℝ) := by linarith only [ha0_ge1, Nat.cast_nonneg (α := ℝ) l]
    have hal_le : a₀ + (l : ℝ) ≤ 22 * L_gate := by
      have hl_le : (l : ℝ) ≤ (J : ℝ) := by exact_mod_cast (show l ≤ J by omega)
      linarith only [ha0_ub, hl_le, hJ_le]
    have hL_st : (peelingStages M 1 l : ℝ) ≤ 2 * (a₀ + (l : ℝ)) := by
      have h1 := (peelingStages_bounds (M := M) (k_q := 1) (l := l) le_rfl (kq_le_peelingAExp h1_le_max l)).2.2.1
      rw [Nat.cast_one, div_one, ha_eq] at h1; exact h1
    have hlogξ : paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j)) ≤ 50 * L_gate :=
      (stageLogArg_noQ_le_paperLog_Meps hM hε0 hε1 hMeps2 j).trans (by linarith only [hPLMeps_le])
    have hlogξ2 : (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j))) ^ 2 ≤ 2500 * L_gate ^ 2 := by
      calc _ ≤ (50 * L_gate) ^ 2 := pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hlogξ 2
        _ = 2500 * L_gate ^ 2 := by ring
    have hK_ub : (K_j : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 := by
      have h1 := (peelingK_bounds hε0 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)).2.2
      simpa [K_j, l, J, ha_eq] using h1
    have hsqrtK_ub : Real.sqrt (K_j : ℝ) ≤ 137 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε := by
      have hsq : (K_j : ℝ) ≤ (137 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) ^ 2 := by
        have h137 : (18504 : ℝ) ≤ 137 ^ 2 := by norm_num
        have h916 : (9 / 16 : ℝ) ^ l = ((3 / 4 : ℝ) ^ l) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [h916] at hK_ub
        calc (K_j : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) ^ 2 * ((3 / 4 : ℝ) ^ l) ^ 2 / ε ^ 2 := hK_ub
          _ ≤ 137 ^ 2 * (a₀ + (l : ℝ)) ^ 2 * ((3 / 4 : ℝ) ^ l) ^ 2 / ε ^ 2 := by gcongr
          _ = (137 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) ^ 2 := by ring
      exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
    have hinner : (g_of j : ℝ) + 0 + ((n : ℝ) * (K_j : ℝ) + 1) * (a₀ + (l : ℝ)) ^ 2 + (M : ℝ) + 1 ≤
        C_sk * (2 * (n : ℝ) * (K_j : ℝ) * (a₀ + (l : ℝ)) ^ 2 +
          Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ) + 3 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 2) := by
      have hg := hg_of j
      have hal2 : (1 : ℝ) ≤ (a₀ + (l : ℝ)) ^ 2 := one_le_pow₀ hal1
      have hkn_le : (K_j : ℝ) * (n : ℝ) ≤ (n : ℝ) * (K_j : ℝ) * (a₀ + (l : ℝ)) ^ 2 := by
        rw [mul_comm (K_j : ℝ) (n : ℝ)]; exact le_mul_of_one_le_right (by positivity) hal2
      have hnk_C : (n : ℝ) * (K_j : ℝ) * (a₀ + (l : ℝ)) ^ 2 ≤ C_sk * ((n : ℝ) * (K_j : ℝ) * (a₀ + (l : ℝ)) ^ 2) :=
        le_mul_of_one_le_left (by positivity) hC_sk
      have hrest : (a₀ + (l : ℝ)) ^ 2 + (M : ℝ) + 1 ≤ C_sk * (3 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 2) := by
        have h1 : (a₀ + (l : ℝ)) ^ 2 ≤ (M : ℝ) * (a₀ + (l : ℝ)) ^ 2 := le_mul_of_one_le_left (by positivity) hM1
        have h2 : (M : ℝ) ≤ (M : ℝ) * (a₀ + (l : ℝ)) ^ 2 := le_mul_of_one_le_right (by positivity) hal2
        have h3 : (1 : ℝ) ≤ (M : ℝ) * (a₀ + (l : ℝ)) ^ 2 := one_le_mul_of_one_le_of_one_le hM1 hal2
        have hsum3 : (a₀ + (l : ℝ)) ^ 2 + (M : ℝ) + 1 ≤ 3 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 2 := by linarith only [h1, h2, h3]
        exact hsum3.trans (le_mul_of_one_le_left (by positivity) hC_sk)
      have hknC : C_sk * ((K_j : ℝ) * (n : ℝ)) ≤ C_sk * ((n : ℝ) * (K_j : ℝ) * (a₀ + (l : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hkn_le (by positivity)
      linarith only [hg, hknC, hnk_C, hrest]
    have hprod_le : (peelingStages M 1 l : ℝ) * (C_work * (M : ℝ) * (a₀ + (l : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j))) ^ 2 *
          ((g_of j : ℝ) + 0 + ((n : ℝ) * (K_j : ℝ) + 1) * (a₀ + (l : ℝ)) ^ 2 + (M : ℝ) + 1)) ≤
        C_work * C_sk * 2500 * L_gate ^ 2 *
          (2 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 *
            (2 * (n : ℝ) * (K_j : ℝ) * (a₀ + (l : ℝ)) ^ 2 +
              Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ) + 3 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 2)) := by
      have hA : (peelingStages M 1 l : ℝ) * (C_work * (M : ℝ) * (a₀ + (l : ℝ)) ^ 3 *
            (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j))) ^ 2) ≤
          (2 * (a₀ + (l : ℝ))) * (C_work * (M : ℝ) * (a₀ + (l : ℝ)) ^ 3 * (2500 * L_gate ^ 2)) :=
        mul_le_mul hL_st (mul_le_mul_of_nonneg_left hlogξ2 (by positivity)) (by positivity) (by positivity)
      have hB := mul_le_mul hA hinner (by positivity) (by positivity)
      rw [← mul_assoc]
      refine hB.trans_eq ?_; ring
    rw [hPLX]
    refine hprod_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have ht1 : 2 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (2 * (n : ℝ) * (K_j : ℝ) * (a₀ + (l : ℝ)) ^ 2) ≤
        74016 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8) := by
      calc 2 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (2 * (n : ℝ) * (K_j : ℝ) * (a₀ + (l : ℝ)) ^ 2)
          = 4 * (M : ℝ) * (n : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (K_j : ℝ) := by ring
        _ ≤ 4 * (M : ℝ) * (n : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2) :=
            mul_le_mul_of_nonneg_left hK_ub (by positivity)
        _ = 74016 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8) := by ring
    have ht2 : 2 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ)) ≤
        274 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5) := by
      calc 2 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ))
          = 2 * (M : ℝ) ^ 2 * (S : ℝ) * (a₀ + (l : ℝ)) ^ 4 * Real.sqrt (K_j : ℝ) := by ring
        _ ≤ 2 * (M : ℝ) ^ 2 * (S : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (137 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) :=
            mul_le_mul_of_nonneg_left hsqrtK_ub (by positivity)
        _ = 274 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5) := by ring
    have ht3 : 2 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (3 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 2) ≤
        6 * 22 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 6 := by
      have hSeps : (1 : ℝ) ≤ (S : ℝ) / ε := (le_div_iff₀ hε0).mpr (by linarith only [hS1, hε1])
      have hM2_le : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * (S : ℝ) / ε := by
        rw [mul_div_assoc]; exact le_mul_of_one_le_right (by positivity) hSeps
      have hpow6 : (a₀ + (l : ℝ)) ^ 6 ≤ (22 * L_gate) ^ 6 := pow_le_pow_left₀ (by positivity) hal_le 6
      calc 2 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (3 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 2)
          = 6 * (M : ℝ) ^ 2 * (a₀ + (l : ℝ)) ^ 6 := by ring
        _ ≤ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (22 * L_gate) ^ 6 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hM2_le (by norm_num)) hpow6 (by positivity) (by positivity)
        _ = 6 * 22 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 6 := by ring
    linarith only [ht1, ht2, ht3]
  have hsum8 := (geom_poly_sum_bound (d := 8) (by omega) ha0_ge1 J).2.2.2
  have hsum5 := (geom_poly_sum_bound (d := 5) (by omega) ha0_ge1 J).2.1
  have hS1 : ∑ j : Fin J, (9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 8 ≤
      20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8 := by
    rw [rm_sum_fin_rev_eq_range J (fun l => (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8)]
    calc _ ≤ 20 * (40 : ℝ) ^ 8 * a₀ ^ 8 := hsum8
      _ ≤ 20 * (40 : ℝ) ^ 8 * (18 * L_gate) ^ 8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha0_ub 8) (by positivity)
      _ = 20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8 := by ring
  have hS2 : ∑ j : Fin J, (3 / 4 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 5 ≤
      20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 8 := by
    rw [rm_sum_fin_rev_eq_range J (fun l => (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5)]
    have hL58 : L_gate ^ 5 ≤ L_gate ^ 8 := pow_le_pow_right₀ hL1 (by omega)
    calc _ ≤ 20 * (40 : ℝ) ^ 5 * a₀ ^ 5 := hsum5
      _ ≤ 20 * (40 : ℝ) ^ 5 * (18 * L_gate) ^ 5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha0_ub 5) (by positivity)
      _ = 20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 5 := by ring
      _ ≤ 20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 8 := mul_le_mul_of_nonneg_left hL58 (by positivity)
  have hS3 : (J : ℝ) * L_gate ^ 6 ≤ 4 * L_gate ^ 8 := by
    have hL78 : L_gate ^ 7 ≤ L_gate ^ 8 := pow_le_pow_right₀ hL1 (by omega)
    calc (J : ℝ) * L_gate ^ 6 ≤ (4 * L_gate) * L_gate ^ 6 := mul_le_mul_of_nonneg_right hJ_le (by positivity)
      _ = 4 * L_gate ^ 7 := by ring
      _ ≤ 4 * L_gate ^ 8 := mul_le_mul_of_nonneg_left hL78 (by norm_num)
  have hsum_le := (Finset.sum_le_sum fun (j : Fin J) _ => hterm j).trans (by
    calc ∑ j : Fin J, (C_work * C_sk * 2500 * L_gate ^ 2 *
            (74016 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 8) +
             274 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 5) +
             6 * 22 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 6))
        = C_work * C_sk * 2500 * L_gate ^ 2 *
            (74016 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * (∑ j : Fin J, (9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 8) +
             274 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (∑ j : Fin J, (3 / 4 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 5) +
             6 * 22 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((J : ℝ) * L_gate ^ 6)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ C_work * C_sk * 2500 * L_gate ^ 2 *
            (74016 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8) +
             274 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 8) +
             6 * 22 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (4 * L_gate ^ 8)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 := mul_le_mul_of_nonneg_left hS1 (by positivity : 0 ≤ 74016 * ((M : ℝ) * (n : ℝ) / ε ^ 2))
          have h2 := mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ 274 * ((M : ℝ) ^ 2 * (S : ℝ) / ε))
          have h3 := mul_le_mul_of_nonneg_left hS3 (by positivity : 0 ≤ 6 * 22 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε))
          linarith only [h1, h2, h3])
  refine hsum_le.trans ?_
  have hc1 : (2500 * (74016 * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8)) : ℝ) ≤ (2 : ℝ) ^ (117 : ℕ) := by norm_num
  have hc2 : (2500 * (274 * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5) + 6 * 22 ^ 6 * 4) : ℝ) ≤ (2 : ℝ) ^ (117 : ℕ) := by norm_num
  have h1 := mul_le_mul_of_nonneg_right hc1 (by positivity : 0 ≤ (M : ℝ) * (n : ℝ) / ε ^ 2)
  have h2 := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ (M : ℝ) ^ 2 * (S : ℝ) / ε)
  have hinner : 2500 * (74016 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8) +
      274 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 8) +
      6 * 22 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (4 * L_gate ^ 8)) ≤
      (2 : ℝ) ^ (117 : ℕ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ 8 := by
    have hsumc : (2500 * (74016 * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8))) * ((M : ℝ) * (n : ℝ) / ε ^ 2) +
        (2500 * (274 * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5) + 6 * 22 ^ 6 * 4)) * ((M : ℝ) ^ 2 * (S : ℝ) / ε) ≤
        (2 : ℝ) ^ (117 : ℕ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) := by linarith only [h1, h2]
    calc _ = ((2500 * (74016 * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8))) * ((M : ℝ) * (n : ℝ) / ε ^ 2) +
            (2500 * (274 * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5) + 6 * 22 ^ 6 * 4)) * ((M : ℝ) ^ 2 * (S : ℝ) / ε)) *
            L_gate ^ 8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsumc (by positivity)
  calc C_work * C_sk * 2500 * L_gate ^ 2 * _
      = (C_work * C_sk * L_gate ^ 2) * (2500 * _) := by ring
    _ ≤ (C_work * C_sk * L_gate ^ 2) *
          ((2 : ℝ) ^ (117 : ℕ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ 8) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = C_work * C_sk * (2 : ℝ) ^ (117 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ 10 := by ring

/-- Generic Fresh single-run work sum bound directly on actual realized per-call gate counts `g_of`. -/
private lemma realized_fresh_work_sum_le {n M S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C_work C_fresh C_sk : ℝ) (hC_work : 1 ≤ C_work) (hC_fresh : 1 ≤ C_fresh) (hC_sk : 1 ≤ C_sk)
    (g_of : Fin (peelingLevels ε) → ℕ)
    (hg_of : ∀ j : Fin (peelingLevels ε),
      let l := peelingLevels ε - 1 - j.val
      let K_j := peelingK M k_q j.val l
      (g_of j : ℝ) ≤ C_sk * ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ))) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    (∑ j : Fin J,
      let l := J - 1 - j.val
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M k_q ε j
      (peelingStages M k_q l : ℝ) *
        (C_work * C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * (paperLog (X_l : ℝ)) ^ 5 *
          (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ 2 *
          ((g_of j : ℝ) + 0 + (M : ℝ) + 1))) ≤
      C_work * C_fresh * (q : ℝ) ^ 3 * C_sk * (2 : ℝ) ^ (117 : ℕ) *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ 10 := by
  intro J q L_gate
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hkq1 : (1 : ℝ) ≤ (k_q : ℝ) := by exact_mod_cast hkq
  have hL1 : 1 ≤ L_gate := paperLog_ge_one _
  have hPLM_le : paperLog (M : ℝ) ≤ L_gate := paperLog_M_le_L_gate hM hS hε0 hε1
  have hPLMeps_le : paperLog ((M : ℝ) / ε) ≤ L_gate := paperLog_Meps_le_L_gate hM hS hε0
  let a₀ : ℝ := ((12 + 3 * Nat.clog 2 M : ℕ) : ℝ)
  have ha0_bd := peelingAExp_paperLog_bounds hM 0
  have ha0_ge1 : 1 ≤ a₀ := ha0_bd.1
  have ha0_ub : a₀ ≤ 18 * L_gate := ha0_bd.2.1.trans (by linarith only [hPLM_le])
  have hJ_le : (J : ℝ) ≤ 4 * L_gate := (peelingLevels_le_four_paperLog hM hε0 hε1 hMeps2).trans (by linarith only [hPLMeps_le])
  have hterm : ∀ j : Fin J,
      let l := J - 1 - j.val
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M k_q ε j
      (peelingStages M k_q l : ℝ) *
        (C_work * C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * (paperLog (X_l : ℝ)) ^ 5 *
          (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ 2 *
          ((g_of j : ℝ) + 0 + (M : ℝ) + 1)) ≤
      C_work * C_fresh * (q : ℝ) ^ 3 * C_sk * 2500 * L_gate ^ 2 *
        (37008 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8) +
         274 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 7) +
         4 * 22 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 6) := by
    intro j l X_l ξ_j
    let K_j := peelingK M k_q j.val l
    have ha_eq : (peelingAExp M l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.1
    have hPLX : paperLog (X_l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.2.trans ha_eq
    have hal1 : (1 : ℝ) ≤ a₀ + (l : ℝ) := by linarith only [ha0_ge1, Nat.cast_nonneg (α := ℝ) l]
    have hal_le : a₀ + (l : ℝ) ≤ 22 * L_gate := by
      have hl_le : (l : ℝ) ≤ (J : ℝ) := by exact_mod_cast (show l ≤ J by omega)
      linarith only [ha0_ub, hl_le, hJ_le]
    have hL_st : (peelingStages M k_q l : ℝ) ≤ 2 * (a₀ + (l : ℝ)) := by
      have h1 := (peelingStages_bounds (M := M) (k_q := k_q) (l := l) hkq (kq_le_peelingAExp hkq_le l)).2.2.1
      rw [ha_eq] at h1
      exact h1.trans (div_le_self (by positivity) hkq1)
    have hlogξ : paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j)) ≤ 50 * L_gate :=
      (stageLogArg_le_paperLog_Meps hM hε0 hε1 hMeps2 hkq hkq_le j).trans (by linarith only [hPLMeps_le])
    have hlogξ2 : (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ 2 ≤ 2500 * L_gate ^ 2 := by
      calc _ ≤ (50 * L_gate) ^ 2 := pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hlogξ 2
        _ = 2500 * L_gate ^ 2 := by ring
    have hK_ub : (K_j : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 := by
      have h1 := (peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)).2.2
      rw [ha_eq] at h1
      have hdiv : ε ^ 2 ≤ ε ^ 2 * (k_q : ℝ) := le_mul_of_one_le_right (by positivity) hkq1
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hdiv)
    have hsqrtK_ub : Real.sqrt (K_j : ℝ) ≤ 137 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε := by
      have hsq : (K_j : ℝ) ≤ (137 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) ^ 2 := by
        have h137 : (18504 : ℝ) ≤ 137 ^ 2 := by norm_num
        have h916 : (9 / 16 : ℝ) ^ l = ((3 / 4 : ℝ) ^ l) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [h916] at hK_ub
        calc (K_j : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) ^ 2 * ((3 / 4 : ℝ) ^ l) ^ 2 / ε ^ 2 := hK_ub
          _ ≤ 137 ^ 2 * (a₀ + (l : ℝ)) ^ 2 * ((3 / 4 : ℝ) ^ l) ^ 2 / ε ^ 2 := by gcongr
          _ = (137 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) ^ 2 := by ring
      exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
    have hinner : (g_of j : ℝ) + 0 + (M : ℝ) + 1 ≤
        C_sk * ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ) + 2 * (M : ℝ)) := by
      have hg := hg_of j
      have hM2 : (M : ℝ) + 1 ≤ C_sk * (2 * (M : ℝ)) :=
        (by linarith only [hM1] : (M : ℝ) + 1 ≤ 2 * (M : ℝ)).trans (le_mul_of_one_le_left (by positivity) hC_sk)
      linarith only [hg, hM2]
    have hprod_le : (peelingStages M k_q l : ℝ) *
          (C_work * C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 5 *
            (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ 2 *
            ((g_of j : ℝ) + 0 + (M : ℝ) + 1)) ≤
        C_work * C_fresh * (q : ℝ) ^ 3 * C_sk * 2500 * L_gate ^ 2 *
          (2 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 6 *
            ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ) + 2 * (M : ℝ))) := by
      have hA : (peelingStages M k_q l : ℝ) *
            (C_work * C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 5 *
              (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ 2) ≤
          (2 * (a₀ + (l : ℝ))) *
            (C_work * C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 5 * (2500 * L_gate ^ 2)) :=
        mul_le_mul hL_st (mul_le_mul_of_nonneg_left hlogξ2 (by positivity)) (by positivity) (by positivity)
      rw [← mul_assoc]
      refine (mul_le_mul hA hinner (by positivity) (by positivity)).trans_eq ?_; ring
    rw [hPLX]
    refine hprod_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have ht1 : 2 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 6 * ((K_j : ℝ) * (n : ℝ)) ≤
        37008 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8) := by
      calc 2 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 6 * ((K_j : ℝ) * (n : ℝ))
          = 2 * (M : ℝ) * (n : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (K_j : ℝ) := by ring
        _ ≤ 2 * (M : ℝ) * (n : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2) :=
            mul_le_mul_of_nonneg_left hK_ub (by positivity)
        _ = 37008 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8) := by ring
    have ht2 : 2 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ)) ≤
        274 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 7) := by
      calc 2 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ))
          = 2 * (M : ℝ) ^ 2 * (S : ℝ) * (a₀ + (l : ℝ)) ^ 6 * Real.sqrt (K_j : ℝ) := by ring
        _ ≤ 2 * (M : ℝ) ^ 2 * (S : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (137 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) :=
            mul_le_mul_of_nonneg_left hsqrtK_ub (by positivity)
        _ = 274 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 7) := by ring
    have ht3 : 2 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (2 * (M : ℝ)) ≤
        4 * 22 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 6 := by
      have hSeps : (1 : ℝ) ≤ (S : ℝ) / ε := (le_div_iff₀ hε0).mpr (by linarith only [hS1, hε1])
      have hM2_le : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * (S : ℝ) / ε := by
        rw [mul_div_assoc]; exact le_mul_of_one_le_right (by positivity) hSeps
      have hpow6 : (a₀ + (l : ℝ)) ^ 6 ≤ (22 * L_gate) ^ 6 := pow_le_pow_left₀ (by positivity) hal_le 6
      calc 2 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (2 * (M : ℝ))
          = 4 * (M : ℝ) ^ 2 * (a₀ + (l : ℝ)) ^ 6 := by ring
        _ ≤ 4 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (22 * L_gate) ^ 6 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hM2_le (by norm_num)) hpow6 (by positivity) (by positivity)
        _ = 4 * 22 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 6 := by ring
    linarith only [ht1, ht2, ht3]
  have hsum8 := (geom_poly_sum_bound (d := 8) (by omega) ha0_ge1 J).2.2.2
  have hsum7 := (geom_poly_sum_bound (d := 7) (by omega) ha0_ge1 J).2.1
  have hS1 : ∑ j : Fin J, (9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 8 ≤
      20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8 := by
    rw [rm_sum_fin_rev_eq_range J (fun l => (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8)]
    calc _ ≤ 20 * (40 : ℝ) ^ 8 * a₀ ^ 8 := hsum8
      _ ≤ 20 * (40 : ℝ) ^ 8 * (18 * L_gate) ^ 8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha0_ub 8) (by positivity)
      _ = 20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8 := by ring
  have hS2 : ∑ j : Fin J, (3 / 4 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 7 ≤
      20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7 * L_gate ^ 8 := by
    rw [rm_sum_fin_rev_eq_range J (fun l => (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 7)]
    have hL78 : L_gate ^ 7 ≤ L_gate ^ 8 := pow_le_pow_right₀ hL1 (by omega)
    calc _ ≤ 20 * (40 : ℝ) ^ 7 * a₀ ^ 7 := hsum7
      _ ≤ 20 * (40 : ℝ) ^ 7 * (18 * L_gate) ^ 7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha0_ub 7) (by positivity)
      _ = 20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7 * L_gate ^ 7 := by ring
      _ ≤ 20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7 * L_gate ^ 8 := mul_le_mul_of_nonneg_left hL78 (by positivity)
  have hS3 : (J : ℝ) * L_gate ^ 6 ≤ 4 * L_gate ^ 8 := by
    have hL78 : L_gate ^ 7 ≤ L_gate ^ 8 := pow_le_pow_right₀ hL1 (by omega)
    calc (J : ℝ) * L_gate ^ 6 ≤ (4 * L_gate) * L_gate ^ 6 := mul_le_mul_of_nonneg_right hJ_le (by positivity)
      _ = 4 * L_gate ^ 7 := by ring
      _ ≤ 4 * L_gate ^ 8 := mul_le_mul_of_nonneg_left hL78 (by norm_num)
  have hsum_le := (Finset.sum_le_sum fun (j : Fin J) _ => hterm j).trans (by
    calc ∑ j : Fin J, (C_work * C_fresh * (q : ℝ) ^ 3 * C_sk * 2500 * L_gate ^ 2 *
            (37008 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 8) +
             274 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 7) +
             4 * 22 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 6))
        = C_work * C_fresh * (q : ℝ) ^ 3 * C_sk * 2500 * L_gate ^ 2 *
            (37008 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * (∑ j : Fin J, (9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 8) +
             274 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (∑ j : Fin J, (3 / 4 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 7) +
             4 * 22 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((J : ℝ) * L_gate ^ 6)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ C_work * C_fresh * (q : ℝ) ^ 3 * C_sk * 2500 * L_gate ^ 2 *
            (37008 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8) +
             274 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7 * L_gate ^ 8) +
             4 * 22 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (4 * L_gate ^ 8)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 := mul_le_mul_of_nonneg_left hS1 (by positivity : 0 ≤ 37008 * ((M : ℝ) * (n : ℝ) / ε ^ 2))
          have h2 := mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ 274 * ((M : ℝ) ^ 2 * (S : ℝ) / ε))
          have h3 := mul_le_mul_of_nonneg_left hS3 (by positivity : 0 ≤ 4 * 22 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε))
          linarith only [h1, h2, h3])
  refine hsum_le.trans ?_
  have hc1 : (2500 * (37008 * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8)) : ℝ) ≤ (2 : ℝ) ^ (117 : ℕ) := by norm_num
  have hc2 : (2500 * (274 * (20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7) + 4 * 22 ^ 6 * 4) : ℝ) ≤ (2 : ℝ) ^ (117 : ℕ) := by norm_num
  have h1 := mul_le_mul_of_nonneg_right hc1 (by positivity : 0 ≤ (M : ℝ) * (n : ℝ) / ε ^ 2)
  have h2 := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ (M : ℝ) ^ 2 * (S : ℝ) / ε)
  have hinner : 2500 * (37008 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8) +
      274 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7 * L_gate ^ 8) +
      4 * 22 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (4 * L_gate ^ 8)) ≤
      (2 : ℝ) ^ (117 : ℕ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ 8 := by
    have hsumc : (2500 * (37008 * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8))) * ((M : ℝ) * (n : ℝ) / ε ^ 2) +
        (2500 * (274 * (20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7) + 4 * 22 ^ 6 * 4)) * ((M : ℝ) ^ 2 * (S : ℝ) / ε) ≤
        (2 : ℝ) ^ (117 : ℕ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) := by linarith only [h1, h2]
    calc _ = ((2500 * (37008 * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8))) * ((M : ℝ) * (n : ℝ) / ε ^ 2) +
            (2500 * (274 * (20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7) + 4 * 22 ^ 6 * 4)) * ((M : ℝ) ^ 2 * (S : ℝ) / ε)) *
            L_gate ^ 8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsumc (by positivity)
  calc C_work * C_fresh * (q : ℝ) ^ 3 * C_sk * 2500 * L_gate ^ 2 * _
      = (C_work * C_fresh * (q : ℝ) ^ 3 * C_sk * L_gate ^ 2) * (2500 * _) := by ring
    _ ≤ (C_work * C_fresh * (q : ℝ) ^ 3 * C_sk * L_gate ^ 2) *
          ((2 : ℝ) ^ (117 : ℕ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ 8) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = C_work * C_fresh * (q : ℝ) ^ 3 * C_sk * (2 : ℝ) ^ (117 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ 10 := by ring

/-- Level-wise sharp data and extra-auxiliary width bounds directly on actual realized `auxQubits`. -/
private lemma realized_retained_level_widths_le {n M S : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (j : Fin (peelingLevels ε)) (auxQubits : ℕ)
    (haux : (auxQubits : ℝ) ≤ 75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε))) :
    let l := peelingLevels ε - 1 - j.val
    let K_j := peelingK M 1 j.val l
    let X_l := peelingX M l
    let ξ_j := stageTVBudget M 1 ε j
    sharpRetainedDataQubitConst * (((n * K_j : ℕ) : ℝ) * (paperLog (X_l : ℝ)) ^ 2) ≤
      (2 : ℝ) ^ (87 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) ∧
    sharpRetainedExtraAuxConst *
      ((auxQubits : ℝ) + (M : ℝ) + paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j))) ≤
      (2 : ℝ) ^ (70 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) := by
  intro l K_j X_l ξ_j
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  let a₀ : ℝ := ((12 + 3 * Nat.clog 2 M : ℕ) : ℝ)
  have ha0_bd := peelingAExp_paperLog_bounds hM 0
  have ha0_ge1 : 1 ≤ a₀ := ha0_bd.1
  have ha0_ub : a₀ ≤ 18 * paperLog (M : ℝ) := ha0_bd.2.1
  have ha_eq : (peelingAExp M l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.1
  have hPLX : paperLog (X_l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.2.trans ha_eq
  have hK_ub : (K_j : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 := by
    have h1 := (peelingK_bounds hε0 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)).2.2
    simpa [K_j, l, ha_eq] using h1
  have hgp := (geom_poly_sum_bound (d := 4) (by omega) ha0_ge1 (peelingLevels ε)).2.2.1 l
  constructor
  · have ht1 : ((n * K_j : ℕ) : ℝ) * (paperLog (X_l : ℝ)) ^ 2 ≤
        (18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) := by
      rw [Nat.cast_mul, hPLX]
      calc (n : ℝ) * (K_j : ℝ) * (a₀ + (l : ℝ)) ^ 2
          ≤ (n : ℝ) * (18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2) * (a₀ + (l : ℝ)) ^ 2 := by gcongr
        _ = 18504 * (n : ℝ) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 4) / ε ^ 2 := by ring
        _ ≤ 18504 * (n : ℝ) * ((40 : ℝ) ^ 4 * a₀ ^ 4) / ε ^ 2 := by gcongr
        _ ≤ 18504 * (n : ℝ) * ((40 : ℝ) ^ 4 * (18 * paperLog (M : ℝ)) ^ 4) / ε ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) ha0_ub 4; gcongr
        _ = (18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) := by ring
    unfold sharpRetainedDataQubitConst
    have hcoef : (2 : ℝ) ^ (33 : ℕ) * (18504 * 40 ^ 4 * 18 ^ 4 : ℝ) ≤ (2 : ℝ) ^ (87 : ℕ) := by norm_num
    have hnn : 0 ≤ (n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 := by positivity
    calc (2 : ℝ) ^ (33 : ℕ) * (((n * K_j : ℕ) : ℝ) * (paperLog (X_l : ℝ)) ^ 2)
        ≤ (2 : ℝ) ^ (33 : ℕ) * ((18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2)) :=
          mul_le_mul_of_nonneg_left ht1 (by norm_num)
      _ = ((2 : ℝ) ^ (33 : ℕ) * (18504 * 40 ^ 4 * 18 ^ 4 : ℝ)) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) := by ring
      _ ≤ (2 : ℝ) ^ (87 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef hnn
  · have ht3 := stageLogArg_noQ_le_paperLog_Meps hM hε0 hε1 hMeps2 j
    dsimp only [X_l, ξ_j, l] at ht3 ⊢
    unfold sharpRetainedExtraAuxConst
    have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hL0 : (0 : ℝ) ≤ paperLog ((M : ℝ) / ε) := (paperLog_ge_one _).trans' zero_le_one
    have hsum : (auxQubits : ℝ) + (M : ℝ) + paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j)) ≤
        (2 : ℝ) ^ (16 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) := by
      linarith only [haux, ht3, hS0, hM0, hL0]
    have h70 : (2 : ℝ) ^ (54 : ℕ) * (2 : ℝ) ^ (16 : ℕ) = (2 : ℝ) ^ (70 : ℕ) := by norm_num
    calc (2 : ℝ) ^ (54 : ℕ) * ((auxQubits : ℝ) + (M : ℝ) + paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j)))
        ≤ (2 : ℝ) ^ (54 : ℕ) * ((2 : ℝ) ^ (16 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε))) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = (2 : ℝ) ^ (70 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) := by rw [← mul_assoc, h70]

end RealizedMain2Helpers

/-! ## Section 2: Single-Run Realized `CostedBatchProtocol` Assembly (Retained & Fresh) -/

section RealizedSingleRunCosted

/-- Ideal single-stage retained Markov kernel directly from a realized sampler `(V, hV, z)`. -/
private def rmRetainedIdealStageK {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (X : ℕ)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ρ : MState (QubitVec n)) : ProbDistribution (PeelingSigns M) :=
  let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
  let T := keepStepsSpec (X : ℝ)
  let h_avg := Nat.ceil (20 * (T : ℝ) / η)
  let B_blk := Nat.ceil (1 + 65536 * (T : ℝ))
  let b_star := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
  let N_cnt := keepCounterCutoffSpec T b_star
  let R := fun i => (1 / 2 : ℝ) • compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
  avgOutputLaw (keepSeedStageProto h_avg B_blk T N_cnt R b_star σ)
    (keepSeedStageProto_meas h_avg B_blk T N_cnt R b_star σ) (ρ ⊗ᴹ^ K)

/-- Ideal single-stage fresh Markov kernel directly from a realized sampler `(V, hV, z)`. -/
private def rmFreshIdealStageK {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ρ : MState (QubitVec n)) : ProbDistribution (PeelingSigns M) :=
  let E := fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
  let hE_bd := fun i => compiledEffect_bounds V hV (stageAccTable z p_mid Δ k σ) (stageAccTable_le_one z p_mid Δ k σ) i
  let hop := effect_half_op_bounds E (fun i => (hE_bd i).1) (fun i => (hE_bd i).2)
  let eng := freshL2EngineSpec_of_feedbackInfo.run hM (fun i => (1 / 2 : ℝ) • E i) (fun i => (1 / 4 : ℝ) • E i)
    (fun i => (hop i).2.2.1) (fun i => (hop i).2.2.2) (X := (X : ℝ)) (η := 1 / (64 * (q : ℝ))) (γ := 1)
    (by exact_mod_cast hXM) (by exact_mod_cast hX2)
    (by have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega); positivity)
    (by have hqR : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq2; rw [div_le_one (by linarith)]; linarith)
    zero_lt_one le_rfl
  (protoMapOut (nextPeelingSigns σ) eng.proto).protocolLaw (ρ ⊗ᴹ^ K)

/-- Single-run **Retained (`q = 2`)** `CostedBatchProtocol` assembled directly from explicit
    `LocalGateCircuitDesc` circuits via `RealizedLevelSampler` + `sharpRetainedStageCosted`,
    passing ACTUAL `perCallGates := (S_r j).w_idx.length + 12 * (S_r j).q_M`, `perCallOracles := 0`,
    and ACTUAL `auxQubits := (S_r j).w_anc`! -/
private lemma realized_retained_single_run {n M a S : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let fsk := unconditionalFiniteSynthSpec
    let J := peelingLevels ε
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    ∃ (S_r : (j : Fin J) → RealizedLevelSampler (ε := ε) fsk C O 1 j.val (J - 1 - j.val))
      (B_r dataWidth extraAuxWidth : ℕ)
      (P_r_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r)
      (idealLaw : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M)),
      (∀ (j : Fin J) (hist : Fin j.val → PeelingSigns M) (k : Fin (peelingStages M 1 (J - 1 - j.val)))
          (σ : PeelingSigns M) (i : Fin M) (flipOnReject : Bool),
        let l := J - 1 - j.val
        let acc_i := stageAccTable (S_r j).z (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k.val σ i
        let w_eff := compiledEffectWord (b_acc := 0) (S_r j).yEmb ((S_r j).w_at i) acc_i flipOnReject
        let U_eff := reindexMat (effSplitEquiv (b_acc := 0) (S_r j).e_s) (evalCliffordTWord w_eff)
        let E_i := compiledEffect (b := 0) (S_r j).V_real (S_r j).hV_u
          (stageAccTable (S_r j).z (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k.val σ) i
        IsBlockEncoding U_eff (if flipOnReject then E_i.mat else 1 - E_i.mat) 1 0) ∧
      (B_r : ℝ) ≤ (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2) ∧
      (∀ τ : P_r_one.Transcript,
        CostedBatchProtocol.transcriptPeakQubits τ ≤ dataWidth + extraAuxWidth) ∧
      (dataWidth : ℝ) ≤ (2 : ℝ) ^ (87 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) ∧
      (extraAuxWidth : ℝ) ≤ (2 : ℝ) ^ (70 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
          sharpRetainedStageWorkConst * max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (fsk.polyDeg + 13)) ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          sharpRetainedStageWorkConst * max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (fsk.polyDeg + 13)) ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_r_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) ∧
        probEvent (idealLaw ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2)) := by
  intro fsk J L_gate
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  let S_r : (j : Fin J) → RealizedLevelSampler (ε := ε) fsk C O 1 j.val (J - 1 - j.val) :=
    fun j => Classical.choice (compiled_peeling_level_sampler_realized hM haS hS hε0 hε1 hMeps2
      le_rfl h1_le_max fsk C O hO_norm hO_zb j)
  let B_r : ℕ := Finset.univ.sup (fun j : Fin J =>
    (Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
      Nat.ceil (20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
      peelingK M 1 j.val (J - 1 - j.val))
  have hB_ge : ∀ j : Fin J,
      (Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
        Nat.ceil (20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
        peelingK M 1 j.val (J - 1 - j.val) ≤ B_r :=
    fun j => Finset.le_sup (f := fun j : Fin J =>
      (Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
        Nat.ceil (20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
        peelingK M 1 j.val (J - 1 - j.val)) (Finset.mem_univ j)
  let g_of : Fin J → ℕ := fun j => (S_r j).w_idx.length + 12 * (S_r j).q_M
  let sp_of : Fin J → SharpRetainedSpaceBreakdown := fun j =>
    sharpRetainedStageSpaceOf n M (peelingK M 1 j.val (J - 1 - j.val))
      (peelingX M (J - 1 - j.val)) (S_r j).w_anc (stageTVBudget M 1 ε j)
  let dataWidth : ℕ := Finset.univ.sup (fun j : Fin J => (sp_of j).dataQubits)
  let extraAuxWidth : ℕ := Finset.univ.sup (fun j : Fin J => (sp_of j).extraAuxQubits)
  let stageProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M 1 (J - 1 - j.val)) → PeelingSigns M →
      CostedBatchProtocol (QubitVec n) (PeelingSigns M) B_r := fun j hist k σ =>
    costedLiftBlock (peelingK M 1 j.val (J - 1 - j.val)) (hB_ge j)
      (sharpRetainedStageCosted hM (peelingX M (J - 1 - j.val)) (peelingX_ge_bounds M (J - 1 - j.val)).2.1
        (S_r j).V_real (S_r j).hV_u (S_r j).z (peelingMidAt j.val hist)
        (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ
        (stageTVBudget M 1 ε j) (stageTVBudget_pos hM le_rfl h1_le_max j)
        (g_of j) 0 (S_r j).w_anc)
  let lvlProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      CostedBatchProtocol (QubitVec n) (PeelingSigns M) B_r := fun j hist =>
    costedIterStage (fun _ => true) (peelingStages M 1 (J - 1 - j.val)) (stageProto j hist)
  let P_r_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r :=
    costedIterLevels J lvlProto
  let idealStageK : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M 1 (J - 1 - j.val)) → PeelingSigns M →
      MState (QubitVec n) → ProbDistribution (PeelingSigns M) := fun j hist k σ ρ =>
    rmRetainedIdealStageK (peelingX M (J - 1 - j.val)) (S_r j).V_real (S_r j).hV_u (S_r j).z
      (peelingMidAt j.val hist) (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ ρ
  let idealLaw : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M) := fun ρ =>
    pathLaw J (fun j hist => markovChainLaw (fun _ => true)
      (peelingStages M 1 (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ))
  obtain ⟨hr_b, hr_c, _⟩ := peeling_retained_resource_bounds hM hS hε0 hε1 hMeps2
  set C_sk : ℝ := max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * (2 : ℝ) ^ (43 : ℕ) * L_gate ^ (fsk.polyDeg + 3)
  have hCsk1 : 1 ≤ C_sk := by
    have hL1 : 1 ≤ L_gate := paperLog_ge_one _
    have h1 : (1 : ℝ) ≤ max 1 fsk.constC := le_max_left _ _
    have h2 : (1 : ℝ) ≤ (8400 : ℝ) ^ fsk.polyDeg := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (43 : ℕ) := by norm_num
    have h4 : (1 : ℝ) ≤ L_gate ^ (fsk.polyDeg + 3) := one_le_pow₀ hL1
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4
  have hwork_all : ∀ τ : P_r_one.Transcript,
      (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
        sharpRetainedStageWorkConst * max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (fsk.polyDeg + 13) := by
    intro τ
    let levelWork : Fin J → ℝ := fun j =>
      let l := J - 1 - j.val
      let K_j := peelingK M 1 j.val l
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M 1 ε j
      (peelingStages M 1 l : ℝ) *
        (sharpRetainedStageWorkConst * (M : ℝ) * (paperLog (X_l : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j))) ^ 2 *
          ((g_of j : ℝ) + 0 + ((n : ℝ) * (K_j : ℝ) + 1) * (paperLog (X_l : ℝ)) ^ 2 + (M : ℝ) + 1))
    have hlevel_nn : ∀ j : Fin J, 0 ≤ levelWork j := fun j => by
      dsimp only [levelWork]
      have := sharpRetainedStageWorkConst_ge_one
      have := (paperLog_ge_one (peelingX M (J - 1 - j.val) : ℝ)).trans' zero_le_one
      have := (paperLog_ge_one (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) / stageTVBudget M 1 ε j))).trans' zero_le_one
      positivity
    have hsum : (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ ∑ j : Fin J, levelWork j := by
      refine costedIterLevels_work_real_le J lvlProto levelWork hlevel_nn (fun j hist τ_lvl => ?_) τ
      let l := J - 1 - j.val
      have hst := costedIterStage_work_real_le (fun _ => true) (peelingStages M 1 l) (stageProto j hist)
        (fun _ => sharpRetainedStageWorkConst * (M : ℝ) * (paperLog (peelingX M l : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (peelingX M l : ℝ) / stageTVBudget M 1 ε j))) ^ 2 *
          ((g_of j : ℝ) + 0 + ((n : ℝ) * (peelingK M 1 j.val l : ℝ) + 1) * (paperLog (peelingX M l : ℝ)) ^ 2 + (M : ℝ) + 1))
        (fun k σ τ_st => by
          have hw := costedLiftBlock_work_real_le (peelingK M 1 j.val l) (hB_ge j) _
            (sharpRetainedStageCosted_work_le hM (peelingX M l) (peelingX_ge_bounds M l).2.1
              (S_r j).V_real (S_r j).hV_u (S_r j).z (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k.val σ
              (stageTVBudget M 1 ε j) (stageTVBudget_pos hM le_rfl h1_le_max j) (g_of j) 0 (S_r j).w_anc) τ_st
          exact hw.trans_eq (by push_cast; ring)) τ_lvl
      exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hsum2 := realized_retained_work_sum_le hM hS hε0 hε1 hMeps2
      sharpRetainedStageWorkConst C_sk sharpRetainedStageWorkConst_ge_one hCsk1 g_of
      (fun j => realized_perCallGates_le fsk hM hS hε0 hε1 le_rfl h1_le_max C O j (S_r j))
    have h2pow : (2 : ℝ) ^ (43 : ℕ) * (2 : ℝ) ^ (117 : ℕ) = (2 : ℝ) ^ (160 : ℕ) := by rw [← pow_add]
    have hLpow : L_gate ^ (fsk.polyDeg + 3) * L_gate ^ 10 = L_gate ^ (fsk.polyDeg + 13) := by rw [← pow_add]
    exact (hsum.trans hsum2).trans_eq (by
      dsimp only [C_sk]
      calc sharpRetainedStageWorkConst *
            (max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * (2 : ℝ) ^ (43 : ℕ) * L_gate ^ (fsk.polyDeg + 3)) *
            (2 : ℝ) ^ (117 : ℕ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ 10
          = sharpRetainedStageWorkConst * max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg *
              ((2 : ℝ) ^ (43 : ℕ) * (2 : ℝ) ^ (117 : ℕ)) *
              ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
              (L_gate ^ (fsk.polyDeg + 3) * L_gate ^ 10) := by ring
        _ = _ := by rw [h2pow, hLpow])
  refine ⟨S_r, B_r, dataWidth, extraAuxWidth, P_r_one, idealLaw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hwork_all, ?_⟩
  · -- (0) Exact `scale = 1, error = 0` realized Clifford+T effect block encodings reusing `(S_r j).w_at i`
    intro j hist k σ i flipOnReject
    exact ((S_r j).heffect i 0 _ (stageAccTable_le_one _ _ _ _ _ i) flipOnReject).2.2
  · -- (1) Batch size
    refine rm_nat_sup_cast_le _ (by have := paperLog_ge_one (M : ℝ); positivity) fun j => ?_
    let l := J - 1 - j.val
    have h128 : (1 / (64 * ((2 : ℕ) : ℝ)) : ℝ) = (1 / 128 : ℝ) := by norm_num
    have hh : (Nat.ceil (20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) ≤
        1 + 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ) := by
      rw [h128]
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ))
      linarith only [this]
    have hB' : (Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)) : ℝ) ≤
        2 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ))
      linarith only [this]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul hh hB' (Nat.cast_nonneg _) (by positivity))
      (Nat.cast_nonneg (peelingK M 1 j.val l))
    have hrew : (((Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)) *
        Nat.ceil (20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
        peelingK M 1 j.val l : ℕ) : ℝ) =
        (Nat.ceil (20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) *
        (Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)) : ℝ) *
        (peelingK M 1 j.val l : ℝ) := by push_cast; ring
    rw [hrew]; exact hmul.trans (hr_b j)
  · -- (2) Executed `transcriptCopies`
    intro τ
    have hsum : (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        ∑ j : Fin J, (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          (1 + 20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
          (peelingK M 1 j.val (J - 1 - j.val) : ℝ) := by
      refine costedIterLevels_copies_real_le J lvlProto
        (fun j => (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          (1 + 20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
          (peelingK M 1 j.val (J - 1 - j.val) : ℝ))
        (fun j hist τ_lvl => ?_) τ
      let l := J - 1 - j.val
      have hst := costedIterStage_copies_real_le (fun _ => true) (peelingStages M 1 l) (stageProto j hist)
        (fun _ => (1 + 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)) * (peelingK M 1 j.val l : ℝ))
        (fun k σ τ_st => costedLiftBlock_copies_real_le (peelingK M 1 j.val l) (hB_ge j) _
          (sharpRetainedStageCosted_copies_real_le hM (peelingX M l) (peelingX_ge_bounds M l).2.1
            (S_r j).V_real (S_r j).hV_u (S_r j).z (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k.val σ
            (stageTVBudget M 1 ε j) (stageTVBudget_pos hM le_rfl h1_le_max j) (g_of j) 0 (S_r j).w_anc) τ_st) τ_lvl
      exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    exact hsum.trans hr_c
  · -- (3) Strict wire separation `transcriptPeakQubits τ ≤ dataWidth + extraAuxWidth`
    intro τ
    refine costedIterLevels_peakQubits_le J lvlProto (dataWidth + extraAuxWidth) (fun j hist τ_lvl => ?_) τ
    refine costedIterStage_peakQubits_le (fun _ => true) (peelingStages M 1 (J - 1 - j.val))
      (stageProto j hist) (dataWidth + extraAuxWidth) (fun k σ τ_st => ?_) τ_lvl
    refine costedLiftBlock_peakQubits_le (peelingK M 1 j.val (J - 1 - j.val)) (hB_ge j) _
      (Q := dataWidth + extraAuxWidth) (fun τ_in => ?_) τ_st
    have hsp := (sharpRetainedStageCosted_space_le hM (peelingX M (J - 1 - j.val))
      (peelingX_ge_bounds M (J - 1 - j.val)).2.1 (S_r j).V_real (S_r j).hV_u (S_r j).z
      (peelingMidAt j.val hist) (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ
      (stageTVBudget M 1 ε j) (stageTVBudget_pos hM le_rfl h1_le_max j) (g_of j) 0 (S_r j).w_anc).1 τ_in
    have hdat_le : (sp_of j).dataQubits ≤ dataWidth :=
      Finset.le_sup (f := fun j : Fin J => (sp_of j).dataQubits) (Finset.mem_univ j)
    have haux_le : (sp_of j).extraAuxQubits ≤ extraAuxWidth :=
      Finset.le_sup (f := fun j : Fin J => (sp_of j).extraAuxQubits) (Finset.mem_univ j)
    exact hsp.trans (Nat.add_le_add hdat_le haux_le)
  · -- (4) `dataWidth`
    refine rm_nat_sup_cast_le _ (by have := paperLog_ge_one (M : ℝ); positivity) fun j => ?_
    have hsp := (sharpRetainedStageCosted_space_le hM (peelingX M (J - 1 - j.val))
      (peelingX_ge_bounds M (J - 1 - j.val)).2.1 (S_r j).V_real (S_r j).hV_u (S_r j).z
      (fun _ => 0) 0 0 (fun _ => true)
      (stageTVBudget M 1 ε j) (stageTVBudget_pos hM le_rfl h1_le_max j) (g_of j) 0 (S_r j).w_anc).2.1
    exact hsp.trans (realized_retained_level_widths_le hM hε0 hε1 hMeps2 j (S_r j).w_anc (S_r j).haux_actual).1
  · -- (5) Sharp `extraAuxWidth`
    refine rm_nat_sup_cast_le _ (by have := (paperLog_ge_one ((M : ℝ) / ε)).trans' zero_le_one; positivity) fun j => ?_
    have hsp := (sharpRetainedStageCosted_space_le hM (peelingX M (J - 1 - j.val))
      (peelingX_ge_bounds M (J - 1 - j.val)).2.1 (S_r j).V_real (S_r j).hV_u (S_r j).z
      (fun _ => 0) 0 0 (fun _ => true)
      (stageTVBudget M 1 ε j) (stageTVBudget_pos hM le_rfl h1_le_max j) (g_of j) 0 (S_r j).w_anc).2.2
    exact hsp.trans (realized_retained_level_widths_le (n := n) hM hε0 hε1 hMeps2 j (S_r j).w_anc (S_r j).haux_actual).2
  · -- (6) Separate Clifford+T gate bound on `P_r_one`
    intro τ
    have hgw : CostedBatchProtocol.transcriptGates τ ≤ CostedBatchProtocol.transcriptWork τ := by
      unfold CostedBatchProtocol.transcriptWork; omega
    exact (Nat.cast_le.mpr hgw).trans (hwork_all τ)
  · -- (8) Uniform single-run TV `≤ 1 / (20 M^2)` + ideal failure `≤ 1 / (10 M^2)`
    intro ρ
    refine ⟨?_, ?_⟩
    · have htv := costedIterLevels_tvLe J lvlProto
        (fun j hist ρ' => markovChainLaw (fun _ => true)
          (peelingStages M 1 (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ'))
        (fun j => (peelingStages M 1 (J - 1 - j.val) : ℝ) * stageTVBudget M 1 ε j)
        (fun j hist ρ' => by
          have hlvl := costedIterStage_tvLe (fun _ => true) (peelingStages M 1 (J - 1 - j.val))
            (stageProto j hist) (fun k σ ρ'' => idealStageK j hist k σ ρ'')
            (fun _ => stageTVBudget M 1 ε j)
            (fun k σ ρ'' => costedLiftBlock_tvLe (peelingK M 1 j.val (J - 1 - j.val)) (hB_ge j) _ _
              (sharpRetainedStageCosted_tvLe hM (peelingX M (J - 1 - j.val))
                (peelingX_ge_bounds M (J - 1 - j.val)).2.1 (S_r j).V_real (S_r j).hV_u (S_r j).z
                (peelingMidAt j.val hist) (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ
                (stageTVBudget M 1 ε j) (stageTVBudget_pos hM le_rfl h1_le_max j) (g_of j) 0 (S_r j).w_anc) ρ'') ρ'
          exact hlvl.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])) ρ
      exact htv.trans (sum_stageTVBudget_le hM le_rfl h1_le_max)
    · let p_read : (j : Fin J) → Fin M → ProbDistribution (Fin (2 ^ (S_r j).q_D)) := fun j i =>
        (samplerPOVM ((S_r j).V_real i) ((S_r j).hV_u i)).measure (ρ ⊗ᴹ^ peelingK M 1 j.val (J - 1 - j.val))
      refine peeling_multi_level_fail_le hM hε0 le_rfl (fun j => kq_le_peelingAExp h1_le_max _)
        ρ O hO_norm (fun j => Fin (2 ^ (S_r j).q_D)) p_read (fun j => (S_r j).z)
        (fun j => (S_r j).hcouple ρ) (fun j hist k σ => idealStageK j hist k σ ρ) ?_
      intro j hist k σ
      dsimp only
      let l : ℕ := J - 1 - j.val
      have hw := peelingLevels_width_bounds hε0 j.isLt
      have hX_bd := peelingX_ge_bounds M l
      have hK_bd := peelingK_bounds hε0 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)
      dsimp only [idealStageK, rmRetainedIdealStageK]
      rw [pow_one]
      exact mistake_contraction_step_retained hM hw.2.1 hw.2.2 (q := 2) le_rfl hX_bd.2.1 hX_bd.2.2
        (by simpa [peelingDelta] using hK_bd.2.1) ρ O hO_norm (p_read j) (S_r j).z ((S_r j).hcouple ρ)
        (peelingMidAt j.val hist) k.val σ _
        (fun i => (compiledEffect_bounds (S_r j).V_real (S_r j).hV_u _ (stageAccTable_le_one _ _ _ _ _) i).1)
        (fun i => (compiledEffect_bounds (S_r j).V_real (S_r j).hV_u _ (stageAccTable_le_one _ _ _ _ _) i).2)
        (fun i => compiledEffect_exp_val_eq_stageAlarmProb (S_r j).V_real (S_r j).hV_u _ _ _ _ _ _ i)

/-- Single-run **Fresh (`q = 2^{k_q}`)** `CostedBatchProtocol` assembled directly from explicit
    `LocalGateCircuitDesc` circuits via `RealizedLevelSampler` + `compiledFreshStageCosted`,
    passing ACTUAL `perCallGates := (S_f j).w_idx.length + 12 * (S_f j).q_M`, `perCallOracles := 0`,
    and ACTUAL `auxQubits := (S_f j).w_anc`! -/
private lemma realized_fresh_single_run {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let fsk := unconditionalFiniteSynthSpec
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    ∃ (S_f : (j : Fin J) → RealizedLevelSampler (ε := ε) fsk C O k_q j.val (J - 1 - j.val))
      (B_f : ℕ)
      (P_f_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f)
      (idealLaw : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M)),
      (∀ (j : Fin J) (hist : Fin j.val → PeelingSigns M) (k : Fin (peelingStages M k_q (J - 1 - j.val)))
          (σ : PeelingSigns M) (i : Fin M) (flipOnReject : Bool),
        let l := J - 1 - j.val
        let acc_i := stageAccTable (S_f j).z (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ i
        let w_eff := compiledEffectWord (b_acc := 0) (S_f j).yEmb ((S_f j).w_at i) acc_i flipOnReject
        let U_eff := reindexMat (effSplitEquiv (b_acc := 0) (S_f j).e_s) (evalCliffordTWord w_eff)
        let E_i := compiledEffect (b := 0) (S_f j).V_real (S_f j).hV_u
          (stageAccTable (S_f j).z (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ) i
        IsBlockEncoding U_eff (if flipOnReject then E_i.mat else 1 - E_i.mat) 1 0) ∧
      (B_f : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ τ : P_f_one.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (q : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      (∀ τ : P_f_one.Transcript,
        (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
          freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
            max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (fsk.polyDeg + 13)) ∧
      (∀ τ : P_f_one.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
            max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (fsk.polyDeg + 13)) ∧
      (∀ τ : P_f_one.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (35 : ℕ) *
            ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) +
              (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)))) ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_f_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) ∧
        probEvent (idealLaw ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2)) := by
  intro fsk J q L_gate
  have hq2 : 2 ≤ q := Nat.le_self_pow (by omega) 2
  have hlogq_pos : 0 < Real.logb 2 (q : ℝ) := by
    have hq_eq : (q : ℝ) = (2 : ℝ) ^ k_q := by dsimp only [q]; push_cast; rfl
    rw [hq_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    exact_mod_cast (by omega : 0 < k_q)
  let S_f : (j : Fin J) → RealizedLevelSampler (ε := ε) fsk C O k_q j.val (J - 1 - j.val) :=
    fun j => Classical.choice (compiled_peeling_level_sampler_realized hM haS hS hε0 hε1 hMeps2
      hkq hkq_le fsk C O hO_norm hO_zb j)
  let B_f : ℕ := Finset.univ.sup (fun j : Fin J => peelingK M k_q j.val (J - 1 - j.val))
  have hB_ge : ∀ j : Fin J, 1 * peelingK M k_q j.val (J - 1 - j.val) ≤ B_f := fun j => by
    rw [one_mul]; exact Finset.le_sup (f := fun j : Fin J => peelingK M k_q j.val (J - 1 - j.val)) (Finset.mem_univ j)
  let g_of : Fin J → ℕ := fun j => (S_f j).w_idx.length + 12 * (S_f j).q_M
  let stageProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M k_q (J - 1 - j.val)) → PeelingSigns M →
      CostedBatchProtocol (QubitVec n) (PeelingSigns M) B_f := fun j hist k σ =>
    costedLiftBlock (peelingK M k_q j.val (J - 1 - j.val)) (hB_ge j)
      (compiledFreshStageCosted hM q (peelingX M (J - 1 - j.val)) hq2
        (peelingX_ge_bounds M (J - 1 - j.val)).2.2
        (by have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1; omega)
        (S_f j).V_real (S_f j).hV_u (S_f j).z (peelingMidAt j.val hist)
        (peelingDelta M k_q j.val (J - 1 - j.val)) k.val σ
        (stageTVBudget M k_q ε j) (stageTVBudget_pos hM hkq hkq_le j)
        (g_of j) 0 (S_f j).w_anc)
  let lvlProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      CostedBatchProtocol (QubitVec n) (PeelingSigns M) B_f := fun j hist =>
    costedIterStage (fun _ => true) (peelingStages M k_q (J - 1 - j.val)) (stageProto j hist)
  let P_f_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f :=
    costedIterLevels J lvlProto
  let idealStageK : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M k_q (J - 1 - j.val)) → PeelingSigns M →
      MState (QubitVec n) → ProbDistribution (PeelingSigns M) := fun j hist k σ ρ =>
    rmFreshIdealStageK hM q (peelingX M (J - 1 - j.val)) hq2
      (peelingX_ge_bounds M (J - 1 - j.val)).2.2
      (by have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1; omega)
      (S_f j).V_real (S_f j).hV_u (S_f j).z (peelingMidAt j.val hist)
      (peelingDelta M k_q j.val (J - 1 - j.val)) k.val σ ρ
  let idealLaw : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M) := fun ρ =>
    pathLaw J (fun j hist => markovChainLaw (fun _ => true)
      (peelingStages M k_q (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ))
  obtain ⟨hf_b, hf_c, _⟩ := peeling_fresh_resource_bounds hM hε0 hε1 hMeps2 hkq hkq_le
    freshL2EngineSpec_of_feedbackInfo.hC_fresh
  set C_sk : ℝ := max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * (2 : ℝ) ^ (43 : ℕ) * L_gate ^ (fsk.polyDeg + 3)
  have hCsk1 : 1 ≤ C_sk := by
    have hL1 : 1 ≤ L_gate := paperLog_ge_one _
    have h1 : (1 : ℝ) ≤ max 1 fsk.constC := le_max_left _ _
    have h2 : (1 : ℝ) ≤ (8400 : ℝ) ^ fsk.polyDeg := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (43 : ℕ) := by norm_num
    have h4 : (1 : ℝ) ≤ L_gate ^ (fsk.polyDeg + 3) := one_le_pow₀ hL1
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4
  have hwork_all : ∀ τ : P_f_one.Transcript,
      (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
        freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
          max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (fsk.polyDeg + 13) := by
    intro τ
    let levelWork : Fin J → ℝ := fun j =>
      let l := J - 1 - j.val
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M k_q ε j
      (peelingStages M k_q l : ℝ) *
        (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
          (paperLog (X_l : ℝ)) ^ 5 * (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ 2 *
          ((g_of j : ℝ) + 0 + (M : ℝ) + 1))
    have hlevel_nn : ∀ j : Fin J, 0 ≤ levelWork j := fun j => by
      dsimp only [levelWork]
      have := freshStageWorkConst_ge_one
      have := freshL2EngineSpec_of_feedbackInfo.hC_fresh
      have := (paperLog_ge_one (peelingX M (J - 1 - j.val) : ℝ)).trans' zero_le_one
      have := (paperLog_ge_one (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j))).trans' zero_le_one
      positivity
    have hsum : (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ ∑ j : Fin J, levelWork j := by
      refine costedIterLevels_work_real_le J lvlProto levelWork hlevel_nn (fun j hist τ_lvl => ?_) τ
      let l := J - 1 - j.val
      have hst := costedIterStage_work_real_le (fun _ => true) (peelingStages M k_q l) (stageProto j hist)
        (fun _ => freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
          (paperLog (peelingX M l : ℝ)) ^ 5 *
          (paperLog (max 2 ((M : ℝ) * (peelingX M l : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j))) ^ 2 *
          ((g_of j : ℝ) + 0 + (M : ℝ) + 1))
        (fun k σ τ_st => by
          have hw := costedLiftBlock_work_real_le (peelingK M k_q j.val l) (hB_ge j) _
            (compiledFreshStageCosted_work_le hM q (peelingX M l) hq2 (peelingX_ge_bounds M l).2.2
              (by have := (peelingX_ge_bounds M l).2.1; omega)
              (S_f j).V_real (S_f j).hV_u (S_f j).z (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ
              (stageTVBudget M k_q ε j) (stageTVBudget_pos hM hkq hkq_le j) (g_of j) 0 (S_f j).w_anc) τ_st
          exact hw.trans_eq (by push_cast; ring)) τ_lvl
      exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hsum2 := realized_fresh_work_sum_le hM hS hε0 hε1 hMeps2 hkq hkq_le
      freshStageWorkConst freshL2EngineSpec_of_feedbackInfo.C_fresh C_sk
      freshStageWorkConst_ge_one freshL2EngineSpec_of_feedbackInfo.hC_fresh hCsk1 g_of
      (fun j => realized_perCallGates_le fsk hM hS hε0 hε1 hkq hkq_le C O j (S_f j))
    have h2pow : (2 : ℝ) ^ (43 : ℕ) * (2 : ℝ) ^ (117 : ℕ) = (2 : ℝ) ^ (160 : ℕ) := by rw [← pow_add]
    have hLpow : L_gate ^ (fsk.polyDeg + 3) * L_gate ^ 10 = L_gate ^ (fsk.polyDeg + 13) := by rw [← pow_add]
    exact (hsum.trans hsum2).trans_eq (by
      dsimp only [C_sk]
      calc freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
            (max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * (2 : ℝ) ^ (43 : ℕ) * L_gate ^ (fsk.polyDeg + 3)) *
            (2 : ℝ) ^ (117 : ℕ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ 10
          = freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
              max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg *
              ((2 : ℝ) ^ (43 : ℕ) * (2 : ℝ) ^ (117 : ℕ)) *
              ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
              (L_gate ^ (fsk.polyDeg + 3) * L_gate ^ 10) := by ring
        _ = _ := by rw [h2pow, hLpow])
  refine ⟨S_f, B_f, P_f_one, idealLaw, ?_, ?_, ?_, ?_, hwork_all, ?_, ?_⟩
  · -- (0) Exact `scale = 1, error = 0` realized Clifford+T effect block encodings reusing `(S_f j).w_at i`
    intro j hist k σ i flipOnReject
    exact ((S_f j).heffect i 0 _ (stageAccTable_le_one _ _ _ _ _ i) flipOnReject).2.2
  · -- (1) Batch size
    exact rm_nat_sup_cast_le _ (by have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity) hf_b
  · -- (2) Executed `transcriptCopies`
    intro τ
    have hsum : (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        ∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          (freshL2EngineSpec_of_feedbackInfo.C_fresh * ((64 * (q : ℝ)) ^ 2) *
            (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) *
          (peelingK M k_q j.val (J - 1 - j.val) : ℝ) := by
      refine costedIterLevels_copies_real_le J lvlProto
        (fun j => (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          (freshL2EngineSpec_of_feedbackInfo.C_fresh * ((64 * (q : ℝ)) ^ 2) *
            (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) *
          (peelingK M k_q j.val (J - 1 - j.val) : ℝ))
        (fun j hist τ_lvl => ?_) τ
      let l := J - 1 - j.val
      have hst := costedIterStage_copies_real_le (fun _ => true) (peelingStages M k_q l) (stageProto j hist)
        (fun _ => freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ)) ^ 2 *
          (paperLog (peelingX M l : ℝ)) ^ 3 * (peelingK M k_q j.val l : ℝ))
        (fun k σ τ_st => costedLiftBlock_copies_real_le (peelingK M k_q j.val l) (hB_ge j) _
          (compiledFreshStageCosted_copies_real_le hM q (peelingX M l) hq2 (peelingX_ge_bounds M l).2.2
            (by have := (peelingX_ge_bounds M l).2.1; omega)
            (S_f j).V_real (S_f j).hV_u (S_f j).z (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ
            (stageTVBudget M k_q ε j) (stageTVBudget_pos hM hkq hkq_le j) (g_of j) 0 (S_f j).w_anc) τ_st) τ_lvl
      exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    exact hsum.trans hf_c
  · -- (3) Separate Clifford+T gate bound on `P_f_one`
    intro τ
    have hgw : CostedBatchProtocol.transcriptGates τ ≤ CostedBatchProtocol.transcriptWork τ := by
      unfold CostedBatchProtocol.transcriptWork; omega
    exact (Nat.cast_le.mpr hgw).trans (hwork_all τ)
  · -- (5) Actual `transcriptPeakQubits`
    intro τ
    have hQ_nn : 0 ≤ (2 : ℝ) ^ (35 : ℕ) *
        ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) +
          (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) := by
      have := (paperLog_ge_one ((M : ℝ) / ε)).trans' zero_le_one
      have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one
      positivity
    refine costedIterLevels_peakQubits_real_le J lvlProto hQ_nn (fun j hist τ_lvl => ?_) τ
    refine costedIterStage_peakQubits_real_le (fun _ => true) (peelingStages M k_q (J - 1 - j.val))
      (stageProto j hist) hQ_nn (fun k σ τ_st => ?_) τ_lvl
    have hq_st := costedLiftBlock_peakQubits_real_le (peelingK M k_q j.val (J - 1 - j.val)) (hB_ge j) _
      (compiledFreshStageCosted_peakQubits_le hM q (peelingX M (J - 1 - j.val)) hq2
        (peelingX_ge_bounds M (J - 1 - j.val)).2.2
        (by have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1; omega)
        (S_f j).V_real (S_f j).hV_u (S_f j).z (peelingMidAt j.val hist) (peelingDelta M k_q j.val (J - 1 - j.val)) k.val σ
        (stageTVBudget M k_q ε j) (stageTVBudget_pos hM hkq hkq_le j) (g_of j) 0 (S_f j).w_anc) τ_st
    have hnK : ((n * peelingK M k_q j.val (J - 1 - j.val) : ℕ) : ℝ) ≤
        (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) := by
      rw [Nat.cast_mul]
      calc (n : ℝ) * (peelingK M k_q j.val (J - 1 - j.val) : ℝ)
          ≤ (n : ℝ) * ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) :=
            mul_le_mul_of_nonneg_left (hf_b j) (Nat.cast_nonneg n)
        _ = _ := by ring
    have haux_j := (S_f j).haux_actual
    have hlogξ := stageLogArg_le_paperLog_Meps hM hε0 hε1 hMeps2 hkq hkq_le j
    have hPL_ge1 : 1 ≤ paperLog ((M : ℝ) / ε) := paperLog_ge_one _
    have hS_nn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hterm_nn : 0 ≤ (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) := by
      have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity
    have h64 : 64 * (paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j)) + 1) ≤
        3264 * paperLog ((M : ℝ) / ε) := by linarith only [hlogξ, hPL_ge1]
    have hc1 : (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) ≤ (2 : ℝ) ^ (35 : ℕ) := by norm_num
    have hc2 : (75 * 450 + 3264 : ℝ) ≤ (2 : ℝ) ^ (35 : ℕ) := by norm_num
    have h1 := mul_le_mul_of_nonneg_right hc1 hterm_nn
    have h2 := mul_le_mul_of_nonneg_right hc2 (by linarith only [hPL_ge1] : 0 ≤ paperLog ((M : ℝ) / ε))
    have h3 : (75 : ℝ) * (S : ℝ) ≤ (2 : ℝ) ^ (35 : ℕ) * (S : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) hS_nn
    have h4 : (M : ℝ) ≤ (2 : ℝ) ^ (35 : ℕ) * (M : ℝ) := le_mul_of_one_le_left hM_nn (by norm_num)
    exact hq_st.trans (by linarith only [hnK, haux_j, h64, h1, h2, h3, h4])
  · -- (6) Uniform single-run TV `≤ 1 / (20 M^2)` + ideal failure `≤ 1 / (10 M^2)`
    intro ρ
    refine ⟨?_, ?_⟩
    · have htv := costedIterLevels_tvLe J lvlProto
        (fun j hist ρ' => markovChainLaw (fun _ => true)
          (peelingStages M k_q (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ'))
        (fun j => (peelingStages M k_q (J - 1 - j.val) : ℝ) * stageTVBudget M k_q ε j)
        (fun j hist ρ' => by
          have hlvl := costedIterStage_tvLe (fun _ => true) (peelingStages M k_q (J - 1 - j.val))
            (stageProto j hist) (fun k σ ρ'' => idealStageK j hist k σ ρ'')
            (fun _ => stageTVBudget M k_q ε j)
            (fun k σ ρ'' => costedLiftBlock_tvLe (peelingK M k_q j.val (J - 1 - j.val)) (hB_ge j) _ _
              (compiledFreshStageCosted_tvLe hM q (peelingX M (J - 1 - j.val)) hq2
                (peelingX_ge_bounds M (J - 1 - j.val)).2.2
                (by have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1; omega)
                (S_f j).V_real (S_f j).hV_u (S_f j).z (peelingMidAt j.val hist) (peelingDelta M k_q j.val (J - 1 - j.val)) k.val σ
                (stageTVBudget M k_q ε j) (stageTVBudget_pos hM hkq hkq_le j) (g_of j) 0 (S_f j).w_anc) ρ'') ρ'
          exact hlvl.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])) ρ
      exact htv.trans (sum_stageTVBudget_le hM hkq hkq_le)
    · let p_read : (j : Fin J) → Fin M → ProbDistribution (Fin (2 ^ (S_f j).q_D)) := fun j i =>
        (samplerPOVM ((S_f j).V_real i) ((S_f j).hV_u i)).measure (ρ ⊗ᴹ^ peelingK M k_q j.val (J - 1 - j.val))
      refine peeling_multi_level_fail_le hM hε0 hkq (fun j => kq_le_peelingAExp hkq_le _)
        ρ O hO_norm (fun j => Fin (2 ^ (S_f j).q_D)) p_read (fun j => (S_f j).z)
        (fun j => (S_f j).hcouple ρ) (fun j hist k σ => idealStageK j hist k σ ρ) ?_
      intro j hist k σ
      dsimp only
      let l : ℕ := J - 1 - j.val
      have hw := peelingLevels_width_bounds hε0 j.isLt
      have hX_bd := peelingX_ge_bounds M l
      have hK_bd := peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)
      dsimp only [idealStageK, rmFreshIdealStageK]
      unfold AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw
      rw [probExpect_map, probExpect_transcriptLaw_protoMapOut
        (h := fun s => stagePotential (p_read j) (S_f j).z (peelingMidAt j.val hist)
          (peelingDelta M k_q j.val l) (k.val + 1) (signsToReal s))]
      exact (mistake_contraction_step_fresh hM hw.2.1 hw.2.2 hq2 hX_bd.2.1 hX_bd.2.2
        (by simpa only [peelingDelta] using hK_bd.2.1) ρ O hO_norm (p_read j) (S_f j).z ((S_f j).hcouple ρ)
        (peelingMidAt j.val hist) k.val σ _
        (fun i => (compiledEffect_bounds (S_f j).V_real (S_f j).hV_u _ (stageAccTable_le_one _ _ _ _ _) i).1)
        (fun i => (compiledEffect_bounds (S_f j).V_real (S_f j).hV_u _ (stageAccTable_le_one _ _ _ _ _) i).2)
        (fun i => compiledEffect_exp_val_eq_stageAlarmProb (S_f j).V_real (S_f j).hV_u _ _ _ _ _ _ i) _).2

end RealizedSingleRunCosted

/-! ## Section 3: Unconditional Main Theorem 2 from Realized Local-Gate Circuits -/

section RealizedMain2Headline

/-- **Unconditional Main Theorem 2 from Explicit Local-Gate Circuits (`thm_main2_of_realized_circuits`):**
    Accepts finite 1- and 2-qubit local-gate descriptions `C : Fin M → LocalGateCircuitDesc a n S`
    (**ZERO** opaque `U_O`, **ZERO** `SolovayKitaevSpec`, **ZERO** `FreshL2EngineSpec` premises!)
    for arbitrary `0 < ε ≤ 1, 0 < δ ≤ 1` (`1 ≤ n, 1 ≤ M, a ≤ S, 1 ≤ S, 1 ≤ k_q, 2^k_q ≤ max 2 M`),
    and simultaneously delivers BOTH amplified `CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B` branches:
    1. **Retained (`q = 2`)** wired to `sharpRetainedStageCosted` + `costedMedianAmp` with strict
       `dataWidth + extraAuxWidth` wire separation, sharp `extraAuxWidth ≤ O(S + M + log(M / ε))`,
       actual realized gate/work/copy bounds, exact `error = 0` `compiledEffectWord` reuse at every
       level/history/stage, single-run TV `≤ 1 / (20 M^2)`, and `∀ ρ, fail ≤ δ`.
    2. **Fresh (`q = 2^{k_q}`)** wired to `compiledFreshStageCosted` + `costedMedianAmp` with
       actual realized gate/work/copy/peak-qubit bounds, exact `error = 0` `compiledEffectWord` reuse
       at every level/history/stage, single-run TV `≤ 1 / (20 M^2)`, and `∀ ρ, fail ≤ δ`. -/
theorem thm_main2_of_realized_circuits {n M a S k_q : ℕ} {ε δ : ℝ}
    (_hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let fsk := unconditionalFiniteSynthSpec
    let sk := finiteSolovayKitaevInstance
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let q : ℕ := 2 ^ k_q
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    -- (1) Retained (`q = 2`) Main 2 `CostedBatchProtocol` with sharp `extraAuxWidth`
    (∃ (S_r : (j : Fin J) → RealizedLevelSampler (ε := ε') fsk C O 1 j.val (J - 1 - j.val))
      (B_r dataWidth extraAuxWidth : ℕ)
      (P_r_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r)
      (idealLaw_r : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M))
      (P_r : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_r),
      (∀ (j : Fin J) (hist : Fin j.val → PeelingSigns M) (k : Fin (peelingStages M 1 (J - 1 - j.val)))
          (σ : PeelingSigns M) (i : Fin M) (flipOnReject : Bool),
        let l := J - 1 - j.val
        let acc_i := stageAccTable (S_r j).z (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k.val σ i
        let w_eff := compiledEffectWord (b_acc := 0) (S_r j).yEmb ((S_r j).w_at i) acc_i flipOnReject
        let U_eff := reindexMat (effSplitEquiv (b_acc := 0) (S_r j).e_s) (evalCliffordTWord w_eff)
        let E_i := compiledEffect (b := 0) (S_r j).V_real (S_r j).hV_u
          (stageAccTable (S_r j).z (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k.val σ) i
        IsBlockEncoding U_eff (if flipOnReject then E_i.mat else 1 - E_i.mat) 1 0) ∧
      (B_r : ℝ) ≤ (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ τ : P_r_one.Transcript, CostedBatchProtocol.transcriptPeakQubits τ ≤ dataWidth + extraAuxWidth) ∧
      (∀ τ : P_r.Transcript, CostedBatchProtocol.transcriptPeakQubits τ ≤ dataWidth + extraAuxWidth) ∧
      (dataWidth : ℝ) ≤ (2 : ℝ) ^ (89 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) ∧
      (extraAuxWidth : ℝ) ≤ (2 : ℝ) ^ (71 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
          sharpRetainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (175 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          sharpRetainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (175 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ ρ : MState (QubitVec n), tvDist (P_r_one.protocolLaw ρ) (idealLaw_r ρ) ≤ 1 / (20 * (M : ℝ) ^ 2)) ∧
      (∀ τ : P_r.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ τ : P_r.Transcript,
        (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
          sharpRetainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (179 : ℕ) *
            paperLog ((M : ℝ) / δ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ τ : P_r.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          sharpRetainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (180 : ℕ) *
            (paperLog ((M : ℝ) / δ)) ^ 2 *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (P_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ)) ∧
    -- (2) Fresh (`q = 2^{k_q}`) Main 2 `CostedBatchProtocol`
    (∃ (S_f : (j : Fin J) → RealizedLevelSampler (ε := ε') fsk C O k_q j.val (J - 1 - j.val))
      (B_f : ℕ)
      (P_f_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f)
      (idealLaw_f : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M))
      (P_f : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_f),
      (∀ (j : Fin J) (hist : Fin j.val → PeelingSigns M) (k : Fin (peelingStages M k_q (J - 1 - j.val)))
          (σ : PeelingSigns M) (i : Fin M) (flipOnReject : Bool),
        let l := J - 1 - j.val
        let acc_i := stageAccTable (S_f j).z (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ i
        let w_eff := compiledEffectWord (b_acc := 0) (S_f j).yEmb ((S_f j).w_at i) acc_i flipOnReject
        let U_eff := reindexMat (effSplitEquiv (b_acc := 0) (S_f j).e_s) (evalCliffordTWord w_eff)
        let E_i := compiledEffect (b := 0) (S_f j).V_real (S_f j).hV_u
          (stageAccTable (S_f j).z (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ) i
        IsBlockEncoding U_eff (if flipOnReject then E_i.mat else 1 - E_i.mat) 1 0) ∧
      (B_f : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ τ : P_f_one.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (37 : ℕ) *
            ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) +
              (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)))) ∧
      (∀ τ : P_f.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (37 : ℕ) *
            ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) +
              (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)))) ∧
      (∀ τ : P_f_one.Transcript,
        (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
          freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
            max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (175 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ τ : P_f_one.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
            max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (175 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ ρ : MState (QubitVec n), tvDist (P_f_one.protocolLaw ρ) (idealLaw_f ρ) ≤ 1 / (20 * (M : ℝ) ^ 2)) ∧
      (∀ τ : P_f.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (44 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) *
            freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      (∀ τ : P_f.Transcript,
        (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
          freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
            max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (179 : ℕ) *
            paperLog ((M : ℝ) / δ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ τ : P_f.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
            max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (180 : ℕ) *
            (paperLog ((M : ℝ) / δ)) ^ 2 *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (P_f.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ)) := by
  intro fsk sk ε' J q L_gate
  have hC_le : max 1 fsk.constC ≤ max 1 sk.constC :=
    max_le_max_left 1 (by
      change uniformSolovayKitaevInstance.constC ≤ uniformSolovayKitaevInstance.constC + 2
      linarith)
  obtain ⟨hε'0, hε'1, hε'le, _, hMeps'2, _, hinv2, hPL'⟩ := rm_eps_half_bounds hM hε0 hε1
  let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
  let b_runs : ℕ := 2 * k_med + 1
  have hb_div := rm_median_amp_b_runs_le hM hδ0 hδ1
  have hb_le : (b_runs : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) :=
    hb_div.trans (div_le_self (by have := (paperLog_ge_one ((M : ℝ) / δ)).trans' zero_le_one; positivity) (paperLog_ge_one _))
  have hPLM_pos : 0 < paperLog (M : ℝ) := lt_of_lt_of_le zero_lt_one (paperLog_ge_one _)
  have hpos1 : 0 ≤ max 1 fsk.constC := le_trans zero_le_one (le_max_left _ _)
  have hL_nn : 0 ≤ L_gate := (paperLog_ge_one _).trans' zero_le_one
  have hPLMd_nn : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_ge_one _).trans' zero_le_one
  have h11 : (11 : ℝ) * (2 : ℝ) ^ (175 : ℕ) ≤ (2 : ℝ) ^ (179 : ℕ) := by norm_num
  -- Note: `fsk` and `finiteSolovayKitaevInstance` share identical `.constC` and `.polyDeg` (`rfl`).
  constructor
  · -- Branch 1: Retained (`q = 2`)
    obtain ⟨S_r, B_r, dataWidth, extraAuxWidth, P_r_one, idealLaw_r,
        heff_r, hB_r, hC_one, hQ_one, hdat_one, haux_one, hG_one, hW_one, htv_fail⟩ :=
      realized_retained_single_run hM haS hS hε'0 hε'1 hMeps'2 C O hO_norm hO_zb
    let P_r : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_r :=
      costedMedianAmp k_med P_r_one (medianPostBitOps M J b_runs)
    obtain ⟨hW_one_eps_raw, hW_amp_eps_raw⟩ := cm_amp_work_of_single_run (n := n) hM hS hε0 hε1 hδ0 hδ1
      sk sharpRetainedStageWorkConst sharpRetainedStageWorkConst_ge_one 160 le_rfl
    have hW_one_eps :
        sharpRetainedStageWorkConst * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε' + (M : ℝ) * (n : ℝ) / ε' ^ 2) *
          (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε'))) ^ (sk.polyDeg + 13) ≤
        sharpRetainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (175 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          L_gate ^ (sk.polyDeg + 13) := hW_one_eps_raw
    have hW_amp_eps :
        (b_runs : ℝ) *
            (sharpRetainedStageWorkConst * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
              ((M : ℝ) ^ 2 * (S : ℝ) / ε' + (M : ℝ) * (n : ℝ) / ε' ^ 2) *
              (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε'))) ^ (sk.polyDeg + 13)) +
          (medianPostBitOps M J b_runs : ℝ) ≤
        sharpRetainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (180 : ℕ) *
          (paperLog ((M : ℝ) / δ)) ^ 2 *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          L_gate ^ (sk.polyDeg + 13) := hW_amp_eps_raw
    have hLift : sharpRetainedStageWorkConst * max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε' + (M : ℝ) * (n : ℝ) / ε' ^ 2) *
          (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε'))) ^ (fsk.polyDeg + 13) ≤
        sharpRetainedStageWorkConst * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε' + (M : ℝ) * (n : ℝ) / ε' ^ 2) *
          (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε'))) ^ (sk.polyDeg + 13) := by
      have hSr_nn : 0 ≤ sharpRetainedStageWorkConst := le_trans zero_le_one sharpRetainedStageWorkConst_ge_one
      have hL'_nn : 0 ≤ paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε')) :=
        (paperLog_ge_one _).trans' zero_le_one
      have hdeg : fsk.polyDeg = sk.polyDeg := rfl
      rw [hdeg]
      gcongr
    have hG_one_sk := fun τ => (hG_one τ).trans hLift
    have hW_one_sk := fun τ => (hW_one τ).trans hLift
    refine ⟨S_r, B_r, dataWidth, extraAuxWidth, P_r_one, idealLaw_r, P_r,
      heff_r, ?_, hQ_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine hB_r.trans ?_
      calc (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2
          = ((10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4) * (1 / ε' ^ 2) := by ring
        _ ≤ ((10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4) * (4 / ε ^ 2) :=
            mul_le_mul_of_nonneg_left hinv2 (by positivity)
        _ = _ := by ring
    · exact fun τ => costedMedianAmp_peakQubits_le k_med P_r_one (medianPostBitOps M J b_runs) hQ_one τ
    · refine hdat_one.trans ?_
      calc (2 : ℝ) ^ (87 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2)
          = ((2 : ℝ) ^ (87 : ℕ) * (n : ℝ) * (paperLog (M : ℝ)) ^ 4) * (1 / ε' ^ 2) := by ring
        _ ≤ ((2 : ℝ) ^ (87 : ℕ) * (n : ℝ) * (paperLog (M : ℝ)) ^ 4) * (4 / ε ^ 2) :=
            mul_le_mul_of_nonneg_left hinv2 (by positivity)
        _ = (2 : ℝ) ^ (89 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) := by norm_num; ring
    · refine haux_one.trans ?_
      have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hinner : (S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε') ≤
          2 * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) := by linarith only [hS0, hM0, hPL']
      have h71 : (2 : ℝ) ^ (70 : ℕ) * 2 = (2 : ℝ) ^ (71 : ℕ) := by norm_num
      calc (2 : ℝ) ^ (70 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε'))
          ≤ (2 : ℝ) ^ (70 : ℕ) * (2 * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε))) :=
            mul_le_mul_of_nonneg_left hinner (by norm_num)
        _ = (2 : ℝ) ^ (71 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) := by rw [← mul_assoc, h71]
    · exact fun τ => (hG_one_sk τ).trans hW_one_eps
    · exact fun τ => (hW_one_sk τ).trans hW_one_eps
    · exact fun ρ => (htv_fail ρ).1
    · intro τ
      have hc := costedMedianAmp_copies_real_le k_med P_r_one (medianPostBitOps M J b_runs) hC_one τ
      have hC_eps : (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε' ^ 2 ≤
          (4 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2 := by
        calc _ = ((10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5) * (1 / ε' ^ 2) := by ring
          _ ≤ ((10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5) * (4 / ε ^ 2) :=
              mul_le_mul_of_nonneg_left hinv2 (by positivity)
          _ = _ := by ring
      refine hc.trans ?_
      calc (b_runs : ℝ) * _
          ≤ (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
            ((4 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2) :=
            mul_le_mul hb_div hC_eps (by positivity) (by positivity)
        _ = (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
              (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2 := by
            have hpow : (paperLog (M : ℝ)) ^ 5 = (paperLog (M : ℝ)) ^ 4 * paperLog (M : ℝ) := by ring
            rw [hpow, show (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
                ((4 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
                  ((paperLog (M : ℝ)) ^ 4 * paperLog (M : ℝ)) / ε ^ 2) =
                (paperLog (M : ℝ) / paperLog (M : ℝ)) *
                ((44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
                  (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2) by ring,
              div_self hPLM_pos.ne', one_mul]
    · intro τ
      have hg := costedMedianAmp_gates_real_le k_med P_r_one (medianPostBitOps M J b_runs)
        (fun τ₁ => (hG_one_sk τ₁).trans hW_one_eps) τ
      have hC1 : 0 ≤ sharpRetainedStageWorkConst := le_trans zero_le_one sharpRetainedStageWorkConst_ge_one
      refine hg.trans ?_
      calc (b_runs : ℝ) * _
          ≤ (11 * paperLog ((M : ℝ) / δ)) *
              (sharpRetainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (175 : ℕ) *
                ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) :=
            mul_le_mul_of_nonneg_right hb_le (by positivity)
        _ = (sharpRetainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg) *
              ((11 : ℝ) * (2 : ℝ) ^ (175 : ℕ)) *
              (paperLog ((M : ℝ) / δ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
                L_gate ^ (sk.polyDeg + 13)) := by ring
        _ ≤ (sharpRetainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg) *
              (2 : ℝ) ^ (179 : ℕ) *
              (paperLog ((M : ℝ) / δ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
                L_gate ^ (sk.polyDeg + 13)) := by gcongr
        _ = _ := by ring
    · exact fun τ => (costedMedianAmp_work_real_le k_med P_r_one (medianPostBitOps M J b_runs) hW_one_sk τ).trans hW_amp_eps
    · intro ρ
      have htv10 : tvDist (P_r_one.protocolLaw ρ) (idealLaw_r ρ) ≤ 1 / (10 * (M : ℝ) ^ 2) :=
        (htv_fail ρ).1.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [sq_nonneg (M : ℝ)]))
      exact costedMedianAmp_fail_le_of_tv hM hδ0 hδ1 hε'le P_r_one (medianPostBitOps M J b_runs)
        ρ (fun i => ρ.exp_val (O i)) (idealLaw_r ρ) (htv_fail ρ).2 htv10
  · -- Branch 2: Fresh (`q = 2^{k_q}`)
    obtain ⟨S_f, B_f, P_f_one, idealLaw_f,
        heff_f, hB_f, hC_one, hG_one, hW_one, hQ_one, htv_fail⟩ :=
      realized_fresh_single_run hM haS hS hε'0 hε'1 hMeps'2 hkq hkq_le C O hO_norm hO_zb
    let P_f : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_f :=
      costedMedianAmp k_med P_f_one (medianPostBitOps M J b_runs)
    have hlogq_pos : 0 < Real.logb 2 (q : ℝ) := by
      have hq_eq : (q : ℝ) = (2 : ℝ) ^ k_q := by dsimp only [q]; push_cast; rfl
      rw [hq_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      exact_mod_cast (by omega : 0 < k_q)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.one_le_pow k_q 2 (by norm_num) : 1 ≤ q)
    have hCpre1 : 1 ≤ freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le freshStageWorkConst_ge_one freshL2EngineSpec_of_feedbackInfo.hC_fresh)
        (one_le_pow₀ hq1)
    obtain ⟨hW_one_eps_raw, hW_amp_eps_raw⟩ := cm_amp_work_of_single_run (n := n) hM hS hε0 hε1 hδ0 hδ1
      sk
      (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3) hCpre1 160 le_rfl
    have hW_one_eps :
        freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
            max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε' + (M : ℝ) * (n : ℝ) / ε' ^ 2) *
          (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε'))) ^ (sk.polyDeg + 13) ≤
        freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
            max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (175 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          L_gate ^ (sk.polyDeg + 13) := hW_one_eps_raw
    have hW_amp_eps :
        (b_runs : ℝ) *
            (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
              max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
              ((M : ℝ) ^ 2 * (S : ℝ) / ε' + (M : ℝ) * (n : ℝ) / ε' ^ 2) *
              (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε'))) ^ (sk.polyDeg + 13)) +
          (medianPostBitOps M J b_runs : ℝ) ≤
        freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
            max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (180 : ℕ) *
          (paperLog ((M : ℝ) / δ)) ^ 2 *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          L_gate ^ (sk.polyDeg + 13) := hW_amp_eps_raw
    have hLift : freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
            max 1 fsk.constC * (8400 : ℝ) ^ fsk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε' + (M : ℝ) * (n : ℝ) / ε' ^ 2) *
          (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε'))) ^ (fsk.polyDeg + 13) ≤
        freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
            max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε' + (M : ℝ) * (n : ℝ) / ε' ^ 2) *
          (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε'))) ^ (sk.polyDeg + 13) := by
      have hCpre_nn : 0 ≤ freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 :=
        le_trans zero_le_one hCpre1
      have hL'_nn : 0 ≤ paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε')) :=
        (paperLog_ge_one _).trans' zero_le_one
      have hdeg : fsk.polyDeg = sk.polyDeg := rfl
      rw [hdeg]
      gcongr
    have hG_one_sk := fun τ => (hG_one τ).trans hLift
    have hW_one_sk := fun τ => (hW_one τ).trans hLift
    have hQ_eps : ∀ τ : P_f_one.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (37 : ℕ) *
            ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) +
              (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) := fun τ => by
      refine (hQ_one τ).trans ?_
      have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hPL0 : (0 : ℝ) ≤ paperLog ((M : ℝ) / ε) := (paperLog_ge_one _).trans' zero_le_one
      have hn_term : (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε' ^ 2 * Real.logb 2 (q : ℝ)) ≤
          4 * ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) := by
        calc _ = ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / Real.logb 2 (q : ℝ)) * (1 / ε' ^ 2) := by
              rw [div_mul_div_comm]; ring
          _ ≤ ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / Real.logb 2 (q : ℝ)) * (4 / ε ^ 2) :=
              mul_le_mul_of_nonneg_left hinv2 (by positivity)
          _ = _ := by rw [div_mul_div_comm]; ring
      have hsum : (S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε') +
            (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε' ^ 2 * Real.logb 2 (q : ℝ)) ≤
          4 * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) +
            (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) := by
        linarith only [hS0, hM0, hPL0, hPL', hn_term]
      have h37 : (2 : ℝ) ^ (35 : ℕ) * 4 = (2 : ℝ) ^ (37 : ℕ) := by norm_num
      calc (2 : ℝ) ^ (35 : ℕ) * _
          ≤ (2 : ℝ) ^ (35 : ℕ) * (4 * _) := mul_le_mul_of_nonneg_left hsum (by norm_num)
        _ = (2 : ℝ) ^ (37 : ℕ) * _ := by rw [← mul_assoc, h37]
    refine ⟨S_f, B_f, P_f_one, idealLaw_f, P_f,
      heff_f, ?_, hQ_eps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine hB_f.trans ?_
      calc (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε' ^ 2 * Real.logb 2 (q : ℝ))
          = ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / Real.logb 2 (q : ℝ)) * (1 / ε' ^ 2) := by
              rw [div_mul_div_comm]; ring
        _ ≤ ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / Real.logb 2 (q : ℝ)) * (4 / ε ^ 2) :=
            mul_le_mul_of_nonneg_left hinv2 (by positivity)
        _ = _ := by rw [div_mul_div_comm]; ring
    · exact fun τ => costedMedianAmp_peakQubits_real_le k_med P_f_one (medianPostBitOps M J b_runs) hQ_eps τ
    · exact fun τ => (hG_one_sk τ).trans hW_one_eps
    · exact fun τ => (hW_one_sk τ).trans hW_one_eps
    · exact fun ρ => (htv_fail ρ).1
    · intro τ
      have hc := costedMedianAmp_copies_real_le k_med P_f_one (medianPostBitOps M J b_runs) hC_one τ
      have hCf_nn : 0 ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh :=
        le_trans zero_le_one freshL2EngineSpec_of_feedbackInfo.hC_fresh
      have hC_eps : (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (q : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / (ε' ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2) ≤
          (4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (q : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2) := by
        calc _ = ((2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
              (q : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / (Real.logb 2 (q : ℝ)) ^ 2) * (1 / ε' ^ 2) := by
              rw [div_mul_div_comm]; ring
          _ ≤ ((2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
              (q : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / (Real.logb 2 (q : ℝ)) ^ 2) * (4 / ε ^ 2) :=
              mul_le_mul_of_nonneg_left hinv2 (by positivity)
          _ = _ := by rw [div_mul_div_comm]; ring
      refine hc.trans ?_
      calc (b_runs : ℝ) * _
          ≤ (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
            ((4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
              (q : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) :=
            mul_le_mul hb_div hC_eps (by positivity) (by positivity)
        _ = (44 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) *
              freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
              (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2) := by
            have hpow : (paperLog (M : ℝ)) ^ 6 = (paperLog (M : ℝ)) ^ 5 * paperLog (M : ℝ) := by ring
            rw [hpow, show (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
                ((4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) *
                  freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
                  ((paperLog (M : ℝ)) ^ 5 * paperLog (M : ℝ)) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) =
                (paperLog (M : ℝ) / paperLog (M : ℝ)) *
                ((44 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) *
                  freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
                  (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) by ring,
              div_self hPLM_pos.ne', one_mul]
    · intro τ
      have hg := costedMedianAmp_gates_real_le k_med P_f_one (medianPostBitOps M J b_runs)
        (fun τ₁ => (hG_one_sk τ₁).trans hW_one_eps) τ
      have hCpre_nn : 0 ≤ freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 :=
        le_trans zero_le_one hCpre1
      refine hg.trans ?_
      calc (b_runs : ℝ) * _
          ≤ (11 * paperLog ((M : ℝ) / δ)) *
              (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
                max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (175 : ℕ) *
                ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) :=
            mul_le_mul_of_nonneg_right hb_le (by positivity)
        _ = (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
              max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg) *
              ((11 : ℝ) * (2 : ℝ) ^ (175 : ℕ)) *
              (paperLog ((M : ℝ) / δ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
                L_gate ^ (sk.polyDeg + 13)) := by ring
        _ ≤ (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
              max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg) *
              (2 : ℝ) ^ (179 : ℕ) *
              (paperLog ((M : ℝ) / δ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
                L_gate ^ (sk.polyDeg + 13)) := by gcongr
        _ = _ := by ring
    · exact fun τ => (costedMedianAmp_work_real_le k_med P_f_one (medianPostBitOps M J b_runs) hW_one_sk τ).trans hW_amp_eps
    · intro ρ
      have htv10 : tvDist (P_f_one.protocolLaw ρ) (idealLaw_f ρ) ≤ 1 / (10 * (M : ℝ) ^ 2) :=
        (htv_fail ρ).1.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [sq_nonneg (M : ℝ)]))
      exact costedMedianAmp_fail_le_of_tv hM hδ0 hδ1 hε'le P_f_one (medianPostBitOps M J b_runs)
        ρ (fun i => ρ.exp_val (O i)) (idealLaw_f ρ) (htv_fail ρ).2 htv10

end RealizedMain2Headline

end WUP.GeneralTomography

end
