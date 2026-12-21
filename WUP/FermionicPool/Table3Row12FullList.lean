import WUP.FermionicPool.Table3CliffordCore

/-!
# Table 3 Rows 1 & 2 Compiled Full-List Schedules (`WUP.FermionicPool.Table3Row12FullList`)

Constructs explicit `Table3Schedule` instances (and compiles them via
`Table3Schedule.compile_sound` to genuine `CostedBatchProtocol`s with ancilla-free
Clifford+T circuits, `pBits`-bit dyadic / Fisher-Yates draws, `≤ δ / 2` TV slack,
zero oracle calls, and polynomial total work) for Table 3 **Rows 1 & 2 Full List**:

1. **Shared polynomial work & dyadic precision bounds (`dyadicPrecisionBits_le_paperLog`,
   `table3Schedule_compile_poly_work`)** and shared per-index assembly (`assembleWordSchedules_prob_ge`).
2. **Random perfect Majorana matching (`randomMatchingSched_ub`):**
   `B = 1` (`L ≥ n` regime) with `O(n^2 L^2 paperLog(n / δ))` copies.
3. **Row 2 Two-Copy Full List (`row2FullListCompiled`):**
   `B = 2`, `O(s^2 L^2 paperLog(n / δ))` copies (`s = min(n, L)`), peak width `≤ 2n`,
   `0` oracles, polynomial total work, simultaneously outputting BOTH the signed excitation
   gradient list (`≤ ε / 2` error via word tolerance `ε / 4` and row norm `2`) AND the
   `ε`-optimal selected candidate `argmaxCandidate` on the **EXACT SAME transcript distribution**
   with probability `≥ 1 - δ`.
4. **Row 1 Single-Copy Full List (`row1FullListCompiled`):**
   `B = 1`, `O(n^2 L^2 paperLog((2 + s) / δ))` copies (`s = min(n, L)`), peak width `≤ n`,
   `0` oracles, polynomial total work, simultaneously outputting BOTH the signed excitation
   gradient list (`≤ ε / 2` error) AND the `ε`-optimal selected candidate `argmaxCandidate`
   on the **EXACT SAME transcript distribution** with probability `≥ 1 - δ`.
-/

noncomputable section

namespace WUP.FermionicPool

open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: Dyadic Precision Linear Bound, Polynomial Work Helper, & Shared Assembly -/

section SharedHelpers

lemma paperLog_le_two_mul {x : ℝ} (hx : 1 ≤ x) : paperLog x ≤ 2 * x := by
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        exact real_exp_one_le_four
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h1 := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h1
  unfold paperLog
  refine max_le (by linarith) ?_
  rw [Real.logb]
  have hlogx : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
  rw [div_le_iff₀ (Real.log_pos one_lt_two)]
  nlinarith [Real.log_pos one_lt_two]

lemma nat_clog2_le_paperLog_add_one (k : ℕ) :
    (Nat.clog 2 k : ℝ) ≤ paperLog (k : ℝ) + 1 := by
  by_cases hk : k ≤ 1
  · have hc0 : Nat.clog 2 k = 0 := by
      interval_cases k <;> decide
    rw [hc0, Nat.cast_zero]
    have := paperLog_pos (k : ℝ)
    linarith
  · push Not at hk
    have hc1 : 1 ≤ Nat.clog 2 k := by
      by_contra h0; push Not at h0
      have hcz : Nat.clog 2 k = 0 := by omega
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) k
      rw [hcz] at hle; omega
    have hlt : 2 ^ (Nat.clog 2 k - 1) < k :=
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega)
    have hlt_r : (2 : ℝ) ^ (Nat.clog 2 k - 1) < (k : ℝ) := by exact_mod_cast hlt
    have hlogb : ((Nat.clog 2 k - 1 : ℕ) : ℝ) < Real.logb 2 (k : ℝ) := by
      have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt_r
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
      exact h1
    have hcast : ((Nat.clog 2 k - 1 : ℕ) : ℝ) = (Nat.clog 2 k : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hc1
    have hpl : Real.logb 2 (k : ℝ) ≤ paperLog (k : ℝ) := le_max_right _ _
    linarith

/-- Logarithmic upper bound on `Table3Schedule.dyadicPrecisionBits`: depends ONLY logarithmically on
    `B_N`, `numTerms`, `n`, and `1 / δ` (ZERO polynomial dependence on `1 / δ`). -/
lemma dyadicPrecisionBits_le_paperLog (n numTerms N_max : ℕ) {δ B_N : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hBN1 : 1 ≤ B_N) (hN : (N_max : ℝ) ≤ B_N) :
    (Table3Schedule.dyadicPrecisionBits n numTerms N_max δ : ℝ) ≤
      10 * (paperLog B_N + paperLog ((numTerms : ℝ) + (n : ℝ) ^ 2 + 1) + paperLog (1 / δ)) := by
  unfold Table3Schedule.dyadicPrecisionBits
  rw [Nat.cast_add, Nat.cast_one]
  set A : ℝ := 2 * (max N_max 1 : ℝ) * (2 * (numTerms : ℝ) + 4 * (n : ℝ) ^ 2 + 1) / δ
  have hmax_le : max (N_max : ℝ) 1 ≤ B_N := max_le hN hBN1
  have hmax_ge1 : (1 : ℝ) ≤ max (N_max : ℝ) 1 := le_max_right _ _
  have hfac_ge1 : (1 : ℝ) ≤ 2 * (numTerms : ℝ) + 4 * (n : ℝ) ^ 2 + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) numTerms, sq_nonneg (n : ℝ)]
  have hA_ge2 : (2 : ℝ) ≤ A := by
    dsimp only [A]
    rw [le_div_iff₀ hδ0]
    have h1 : (2 : ℝ) ≤ 2 * (max N_max 1 : ℝ) * (2 * (numTerms : ℝ) + 4 * (n : ℝ) ^ 2 + 1) := by
      have : (1 : ℝ) ≤ (max N_max 1 : ℝ) * (2 * (numTerms : ℝ) + 4 * (n : ℝ) ^ 2 + 1) := by nlinarith
      linarith
    nlinarith
  have hceil_le : (Nat.ceil A : ℝ) ≤ 16 * B_N * ((numTerms : ℝ) + (n : ℝ) ^ 2 + 1) * (1 / δ) := by
    have h1 : (Nat.ceil A : ℝ) ≤ A + 1 := le_of_lt (Nat.ceil_lt_add_one (by linarith))
    have h2 : A + 1 ≤ 2 * A := by linarith
    have hA_le : A ≤ 8 * B_N * ((numTerms : ℝ) + (n : ℝ) ^ 2 + 1) * (1 / δ) := by
      dsimp only [A]
      rw [div_eq_mul_inv, one_div]
      have hfac_le : 2 * (numTerms : ℝ) + 4 * (n : ℝ) ^ 2 + 1 ≤
          4 * ((numTerms : ℝ) + (n : ℝ) ^ 2 + 1) := by linarith [Nat.cast_nonneg (α := ℝ) numTerms]
      have hprod : 2 * (max N_max 1 : ℝ) * (2 * (numTerms : ℝ) + 4 * (n : ℝ) ^ 2 + 1) ≤
          2 * B_N * (4 * ((numTerms : ℝ) + (n : ℝ) ^ 2 + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmax_le zero_le_two) hfac_le (by positivity) (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hδ0.le)
      linarith [show 2 * B_N * (4 * ((numTerms : ℝ) + (n : ℝ) ^ 2 + 1)) * δ⁻¹ =
          8 * B_N * ((numTerms : ℝ) + (n : ℝ) ^ 2 + 1) * δ⁻¹ by ring]
    linarith
  have h1d_ge1 : (1 : ℝ) ≤ 1 / δ := by rw [one_le_div hδ0]; exact hδ1.le
  have hbase_ge1 : (1 : ℝ) ≤ (numTerms : ℝ) + (n : ℝ) ^ 2 + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) numTerms, sq_nonneg (n : ℝ)]
  have hpl_ceil : paperLog (Nat.ceil A : ℝ) ≤
      4 + paperLog B_N + paperLog ((numTerms : ℝ) + (n : ℝ) ^ 2 + 1) + paperLog (1 / δ) := by
    have hceil_pos : (0 : ℝ) < (Nat.ceil A : ℝ) := by
      have : (2 : ℝ) ≤ (Nat.ceil A : ℝ) := hA_ge2.trans (Nat.le_ceil A)
      linarith
    have hmono := paperLog_mono hceil_pos hceil_le
    have h1 := paperLog_mul_le (show (1 : ℝ) ≤ 16 * B_N * ((numTerms : ℝ) + (n : ℝ) ^ 2 + 1) by
      have : (1 : ℝ) ≤ B_N * ((numTerms : ℝ) + (n : ℝ) ^ 2 + 1) := by nlinarith
      linarith) h1d_ge1
    have h2 := paperLog_mul_le (show (1 : ℝ) ≤ 16 * B_N by linarith) hbase_ge1
    have h3 := paperLog_mul_le (show (1 : ℝ) ≤ 16 by norm_num) hBN1
    have h16 : paperLog 16 = 4 := by
      rw [paperLog_eq_logb (by norm_num), show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    linarith
  have hclog := nat_clog2_le_paperLog_add_one (Nat.ceil A)
  have hp1 := paperLog_ge_one B_N
  have hp2 := paperLog_ge_one ((numTerms : ℝ) + (n : ℝ) ^ 2 + 1)
  have hp3 := paperLog_ge_one (1 / δ)
  linarith

lemma dyadicPrecisionBits_poly_le (n numTerms N : ℕ) {L δ C_N : ℝ}
    (hn : 2 ≤ n) (hL : 1 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hCN : 1 ≤ C_N)
    (hN_le : (N : ℝ) ≤ C_N * ((n : ℝ) + (numTerms : ℝ) + L + paperLog (1 / δ)) ^ 5) :
    let X : ℝ := (n : ℝ) + (numTerms : ℝ) + L + paperLog (1 / δ)
    (Table3Schedule.dyadicPrecisionBits n numTerms N δ : ℝ) ≤ 250 * C_N * X := by
  intro X
  have hpl_ge1 : (1 : ℝ) ≤ paperLog (1 / δ) := paperLog_ge_one _
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hX_ge1 : (1 : ℝ) ≤ X := by
    dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) numTerms]
  have hX_pos : (0 : ℝ) < X := by linarith
  have hn_le_X : (n : ℝ) ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) numTerms]
  have hι_le_X : (numTerms : ℝ) ≤ X := by dsimp only [X]; linarith
  have hpl_le_X : paperLog (1 / δ) ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) numTerms]
  have hX12 : X ≤ X ^ 2 := by nlinarith only [hX_ge1]
  have h1_X2 : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ hX_ge1
  have h1_X5 : (1 : ℝ) ≤ X ^ 5 := one_le_pow₀ hX_ge1
  have hBN1 : (1 : ℝ) ≤ C_N * X ^ 5 := by nlinarith only [hCN, h1_X5]
  have hp := dyadicPrecisionBits_le_paperLog n numTerms N hδ0 hδ1 hBN1 hN_le
  have hlog1 : paperLog (C_N * X ^ 5) ≤ 2 * C_N + 10 * X := by
    have h1 := paperLog_mul_le hCN h1_X5
    have h2 : paperLog C_N ≤ 2 * C_N := paperLog_le_two_mul hCN
    have h3 : paperLog (X ^ 5) ≤ 5 * paperLog X := by
      unfold paperLog
      refine max_le (by linarith [le_max_left 1 (Real.logb 2 X)]) ?_
      rw [Real.logb_pow]
      exact mul_le_mul_of_nonneg_left (le_max_right 1 (Real.logb 2 X)) (by norm_num)
    have h4 : paperLog X ≤ 2 * X := paperLog_le_two_mul hX_ge1
    linarith only [h1, h2, h3, h4]
  have hlog2 : paperLog ((numTerms : ℝ) + (n : ℝ) ^ 2 + 1) ≤ 8 * X := by
    have h1n : (n : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_X 2
    have harg : (numTerms : ℝ) + (n : ℝ) ^ 2 + 1 ≤ 3 * X ^ 2 := by
      linarith only [hι_le_X, hX12, h1n, h1_X2]
    have hmono := paperLog_mono (by linarith [Nat.cast_nonneg (α := ℝ) numTerms, sq_nonneg (n : ℝ)]) harg
    have h1 := paperLog_mul_le (by norm_num : (1 : ℝ) ≤ 3) h1_X2
    have hlog3 : paperLog 3 ≤ 2 := by
      unfold paperLog
      refine max_le (by norm_num) ?_
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) (by norm_num : (3 : ℝ) ≤ 4)
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)] at h
      push_cast at h
      linarith only [h]
    have h2 : paperLog (X ^ 2) ≤ 2 * paperLog X := by
      unfold paperLog
      refine max_le (by linarith [le_max_left 1 (Real.logb 2 X)]) ?_
      rw [Real.logb_pow]
      exact mul_le_mul_of_nonneg_left (le_max_right 1 (Real.logb 2 X)) (by norm_num)
    have h3 : paperLog X ≤ 2 * X := paperLog_le_two_mul hX_ge1
    linarith only [hmono, h1, hlog3, h2, h3, hX_ge1]
  have hCN_le : C_N ≤ C_N * X := by nlinarith only [hCN, hX_ge1]
  have hX_le_CNX : X ≤ C_N * X := by nlinarith only [hCN, hX_pos]
  linarith only [hp, hlog1, hlog2, hpl_le_X, hCN_le, hX_le_CNX]

private lemma poly_work_arith_9 {n numTerms N M_obs Post pBits : ℕ} {X C_N : ℝ}
    (hn : 2 ≤ n) (hX_ge1 : 1 ≤ X) (hn_le_X : (n : ℝ) ≤ X) (hι_le_X : (numTerms : ℝ) ≤ X)
    (hCN : 1 ≤ C_N) (hN_le : (N : ℝ) ≤ C_N * X ^ 5)
    (hM_le : M_obs ≤ 2 * (2 * n) ^ 3 + 1) (hPost_le : Post ≤ 1024 * (2 * n) ^ 4 * (N + 1))
    (hpBits_le : (pBits : ℝ) ≤ 250 * C_N * X) :
    (N : ℝ) * ((Table3Schedule.singleShotGates n : ℝ) + (Table3Schedule.bellShotGates n : ℝ) +
        (Table3Schedule.stepBitOps n numTerms M_obs pBits : ℝ)) + (Post : ℝ) ≤
      (10 ^ 9 * C_N ^ 2) * X ^ 9 := by
  have hX_pos : (0 : ℝ) < X := by linarith only [hX_ge1]
  have hX_nn : (0 : ℝ) ≤ X := hX_pos.le
  have hCN_nn : (0 : ℝ) ≤ C_N := by linarith only [hCN]
  have hX12 : X ≤ X ^ 2 := by nlinarith only [hX_ge1]
  have hX23 : X ^ 2 ≤ X ^ 3 := by
    have : X ^ 3 = X * X ^ 2 := by ring
    nlinarith only [hX_ge1, this, sq_nonneg X]
  have hX13 : X ≤ X ^ 3 := hX12.trans hX23
  have hX24 : X ^ 2 ≤ X ^ 4 := by
    have : X ^ 4 = X ^ 2 * X ^ 2 := by ring
    nlinarith only [hX_ge1, hX12, this, sq_nonneg X]
  have h1_X2 : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ hX_ge1
  have h1_X3 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ hX_ge1
  have h1_X5 : (1 : ℝ) ≤ X ^ 5 := one_le_pow₀ hX_ge1
  have hBN1 : (1 : ℝ) ≤ C_N * X ^ 5 := by nlinarith only [hCN, h1_X5]
  have hn2_X2 : (n : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_X 2
  have hn3_X3 : (n : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_X 3
  have hn4_X4 : (n : ℝ) ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_X 4
  have hgates : (Table3Schedule.singleShotGates n : ℝ) + (Table3Schedule.bellShotGates n : ℝ) ≤ 40 * X ^ 2 := by
    unfold Table3Schedule.singleShotGates Table3Schedule.bellShotGates
    push_cast
    linarith only [hn2_X2, hn_le_X, hX12, h1_X2]
  have hM_r : (M_obs : ℝ) ≤ 17 * X ^ 3 := by
    have h1 : (M_obs : ℝ) ≤ 2 * (2 * (n : ℝ)) ^ 3 + 1 := by exact_mod_cast hM_le
    linarith only [h1, hn3_X3, h1_X3, show 2 * (2 * (n : ℝ)) ^ 3 = 16 * (n : ℝ) ^ 3 by ring]
  have hX4_nn : 0 ≤ C_N * X ^ 4 := mul_nonneg hCN_nn (pow_nonneg hX_nn 4)
  have hstep : (Table3Schedule.stepBitOps n numTerms M_obs pBits : ℝ) ≤
      (5 * 10 ^ 5 * C_N) * X ^ 4 := by
    unfold Table3Schedule.stepBitOps
    push_cast
    have hf1 : 2 * (numTerms : ℝ) + (M_obs : ℝ) + 4 * (n : ℝ) ^ 2 + 1 ≤ 24 * X ^ 3 := by
      linarith only [hι_le_X, hX13, hM_r, hn2_X2, hX23, h1_X3]
    have hf2 : (pBits : ℝ) + (n : ℝ) + 1 ≤ 252 * C_N * X := by
      have h1 : (n : ℝ) + 1 ≤ 2 * X := by linarith only [hn_le_X, hX_ge1]
      have h2 : X ≤ C_N * X := by nlinarith only [hCN, hX_pos]
      linarith only [hpBits_le, h1, h2]
    have hprod := mul_le_mul hf1 hf2
      (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one)
      (mul_nonneg (by norm_num) (pow_nonneg hX_nn 3))
    have hmul := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 64)
    linarith only [hmul, hX4_nn,
      show 64 * (24 * X ^ 3 * (252 * C_N * X)) = 387072 * (C_N * X ^ 4) by ring,
      show (5 * 10 ^ 5 * C_N) * X ^ 4 = 500000 * (C_N * X ^ 4) by ring]
  have hstep_tot : (Table3Schedule.singleShotGates n : ℝ) + (Table3Schedule.bellShotGates n : ℝ) +
      (Table3Schedule.stepBitOps n numTerms M_obs pBits : ℝ) ≤ (6 * 10 ^ 5 * C_N) * X ^ 4 := by
    have h40 : 40 * X ^ 2 ≤ 40 * C_N * X ^ 4 := by
      have h1 : X ^ 4 ≤ C_N * X ^ 4 := by
        have := mul_le_mul_of_nonneg_right hCN (pow_nonneg hX_nn 4)
        linarith only [this]
      linarith only [hX24, h1]
    linarith only [hgates, hstep, h40, hX4_nn]
  have hterm1 : (N : ℝ) * ((Table3Schedule.singleShotGates n : ℝ) + (Table3Schedule.bellShotGates n : ℝ) +
      (Table3Schedule.stepBitOps n numTerms M_obs pBits : ℝ)) ≤
      (6 * 10 ^ 5 * C_N ^ 2) * X ^ 9 := by
    have hstep_nn : 0 ≤ (Table3Schedule.singleShotGates n : ℝ) + (Table3Schedule.bellShotGates n : ℝ) +
        (Table3Schedule.stepBitOps n numTerms M_obs pBits : ℝ) :=
      add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hprod := mul_le_mul hN_le hstep_tot hstep_nn (mul_nonneg hCN_nn (pow_nonneg hX_nn 5))
    linarith only [hprod,
      show (C_N * X ^ 5) * ((6 * 10 ^ 5 * C_N) * X ^ 4) = (6 * 10 ^ 5 * C_N ^ 2) * X ^ 9 by ring]
  have hX9 : 0 ≤ X ^ 9 := pow_nonneg hX_nn 9
  have hCNX : 0 ≤ C_N ^ 2 * X ^ 9 := mul_nonneg (sq_nonneg C_N) hX9
  have hPost_r : (Post : ℝ) ≤ (4 * 10 ^ 4 * C_N ^ 2) * X ^ 9 := by
    have h1 : (Post : ℝ) ≤ 1024 * (2 * (n : ℝ)) ^ 4 * ((N : ℝ) + 1) := by exact_mod_cast hPost_le
    have h3 : (N : ℝ) + 1 ≤ 2 * C_N * X ^ 5 := by linarith only [hN_le, hBN1]
    have h4 : 1024 * (2 * (n : ℝ)) ^ 4 ≤ 16384 * X ^ 4 := by
      linarith only [hn4_X4, show 1024 * (2 * (n : ℝ)) ^ 4 = 16384 * (n : ℝ) ^ 4 by ring]
    have hprod := mul_le_mul h4 h3 (add_nonneg (Nat.cast_nonneg N) zero_le_one)
      (mul_nonneg (by norm_num) (pow_nonneg hX_nn 4))
    have hCN_sq : C_N ≤ C_N ^ 2 := by nlinarith only [hCN]
    have hle_sq : 32768 * C_N * X ^ 9 ≤ 32768 * C_N ^ 2 * X ^ 9 := by
      have := mul_le_mul_of_nonneg_right hCN_sq hX9
      linarith only [this]
    linarith only [h1, hprod, hle_sq, hCNX,
      show (16384 * X ^ 4) * (2 * C_N * X ^ 5) = 32768 * C_N * X ^ 9 by ring,
      show (4 * 10 ^ 4 * C_N ^ 2) * X ^ 9 = 40000 * (C_N ^ 2 * X ^ 9) by ring,
      show 32768 * C_N ^ 2 * X ^ 9 = 32768 * (C_N ^ 2 * X ^ 9) by ring]
  have _ := hn
  linarith only [hterm1, hPost_r, hCNX,
    show (6 * 10 ^ 5 * C_N ^ 2) * X ^ 9 + (4 * 10 ^ 4 * C_N ^ 2) * X ^ 9 =
      640000 * (C_N ^ 2 * X ^ 9) by ring,
    show (10 ^ 9 * C_N ^ 2) * X ^ 9 = 1000000000 * (C_N ^ 2 * X ^ 9) by ring]

/-- Reusable polynomial work bound for ANY compiled `Table3Schedule`:
    whenever `N ≤ C_N * X^5`, `M_obs ≤ 2 * (2*n)^3 + 1`, and `Post ≤ 1024 * (2*n)^4 * (N + 1)`
    with `X = n + |H.ι| + L + paperLog(1 / δ)`, the compiled `CostedBatchProtocol` at
    `pBits = Table3Schedule.dyadicPrecisionBits n |H.ι| N δ` has total work `≤ (10^9 * C_N^2) * X^9`! -/
lemma table3Schedule_compile_poly_work {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) {Out : Type} {B N M_obs Post : ℕ}
    {L δ C_N : ℝ} (hL : 1 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hCN : 1 ≤ C_N)
    (S : Table3Schedule H Out B) (hB : S.Bounded N M_obs Post)
    (hN_le : (N : ℝ) ≤ C_N * ((n : ℝ) + (Fintype.card H.ι : ℝ) + L + paperLog (1 / δ)) ^ 5)
    (hM_le : M_obs ≤ 2 * (2 * n) ^ 3 + 1)
    (hPost_le : Post ≤ 1024 * (2 * n) ^ 4 * (N + 1)) :
    let X : ℝ := (n : ℝ) + (Fintype.card H.ι : ℝ) + L + paperLog (1 / δ)
    let pBits := Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ
    ∀ τ : (S.toCompiled pBits).Transcript,
      ((S.toCompiled pBits).transcriptWork τ : ℝ) ≤ (10 ^ 9 * C_N ^ 2) * X ^ 9 := by
  intro X pBits τ
  have hpl_ge1 : (1 : ℝ) ≤ paperLog (1 / δ) := paperLog_ge_one _
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hX_ge1 : (1 : ℝ) ≤ X := by
    dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  have hn_le_X : (n : ℝ) ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  have hι_le_X : (Fintype.card H.ι : ℝ) ≤ X := by dsimp only [X]; linarith
  have hpBits_le : (pBits : ℝ) ≤ 250 * C_N * X :=
    dyadicPrecisionBits_poly_le n (Fintype.card H.ι) N hn hL hδ0 hδ1 hCN hN_le
  have hwork_r : ((S.toCompiled pBits).transcriptWork τ : ℝ) ≤
      (N : ℝ) * ((Table3Schedule.singleShotGates n : ℝ) + (Table3Schedule.bellShotGates n : ℝ) +
        (Table3Schedule.stepBitOps n (Fintype.card H.ι) M_obs pBits : ℝ)) + (Post : ℝ) := by
    exact_mod_cast (S.compile_sound pBits hB).2.2.2.1 τ
  exact hwork_r.trans (poly_work_arith_9 hn hX_ge1 hn_le_X hι_le_X hCN hN_le hM_le hPost_le hpBits_le)

/-- Shared per-index assembly lemma (works for BOTH `B = 1` and `B = 2`):
    if each per-index schedule `Si i` estimates `H.componentZ ρ i T` within `H.poolTol ε i`
    with probability `≥ 1 - H.poolFail δ i`, then combining via `∑_{i ∈ T} u_i * z_{i, T}`
    estimates EVERY quadratic and quartic Majorana word `g(Q_T)` within `ε / 2` with
    probability `≥ 1 - δ`. -/
lemma assembleWordSchedules_prob_ge {n B : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (Si : Fin (2 * n) → Table3Schedule H (Finset (Fin (2 * n)) → ℝ) B)
    (hprob_i : ∀ i : Fin (2 * n), ∀ ρ : MState (QubitVec n),
      probEvent ((Si i).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∀ T : Finset (Fin (2 * n)),
          (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
          |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤
            if 0 < H.commonWeight i then H.poolTol ε i else 0) ≥
        1 - H.poolFail δ i)
    (postCost : ℕ) (ρ : MState (QubitVec n)) :
    let Scomb := Table3Schedule.schedMap
      (fun zEst T => ∑ i ∈ T, H.commonWeight i * zEst i T) postCost
      (Table3Schedule.schedSeqFin Si)
    probEvent (Scomb.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
        |(AdaptiveBatchProtocol.transcriptOut t) T -
          gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2) ≥ 1 - δ := by
  intro Scomb
  rw [ge_iff_le]
  let Pi : Fin (2 * n) → AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) B :=
    fun i => (Si i).toIdeal
  have hScomb_eq : Scomb.toIdeal =
      protocolMap (fun zEst T => ∑ i ∈ T, H.commonWeight i * zEst i T) (protocolSeqFin Pi) := by
    dsimp only [Scomb]
    rw [Table3Schedule.schedMap_toIdeal, Table3Schedule.schedSeqFin_toIdeal]
  rw [probEvent_protocol_eq hScomb_eq _ (fun est : Finset (Fin (2 * n)) → ℝ =>
      ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
        |est T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2)]
  let Pcomb := protocolMap (fun zEst T => ∑ i ∈ T, H.commonWeight i * zEst i T) (protocolSeqFin Pi)
  let failI : Fin (2 * n) → (Finset (Fin (2 * n)) → ℝ) → Prop := fun i est =>
    ∃ T : Finset (Fin (2 * n)),
      (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) ∧
      (if 0 < H.commonWeight i then H.poolTol ε i else 0) < |est T - H.componentZ ρ i T|
  have hfail_sub : probEvent (AdaptiveBatchProtocol.transcriptLaw Pcomb (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ¬ ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
        |(AdaptiveBatchProtocol.transcriptOut t) T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2) ≤
      probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolSeqFin Pi) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∃ i : Fin (2 * n), failI i ((AdaptiveBatchProtocol.transcriptOut t) i)) := by
    rw [probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ =>
      ¬ ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
        |est T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2)]
    apply probEvent_mono
    intro t hbad
    by_contra hgood
    push Not at hgood
    apply hbad
    intro T hTcard
    rw [H.gradVal_eq_sum_commonIndex ρ T, ← Finset.sum_sub_distrib]
    have hrew : ∑ i ∈ T, (H.commonWeight i * (AdaptiveBatchProtocol.transcriptOut t) i T -
        H.commonWeight i * H.componentZ ρ i T) =
        ∑ i ∈ T, H.commonWeight i * ((AdaptiveBatchProtocol.transcriptOut t) i T - H.componentZ ρ i T) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]
    have hterm_le : ∀ i ∈ T,
        |H.commonWeight i * ((AdaptiveBatchProtocol.transcriptOut t) i T - H.componentZ ρ i T)| ≤ ε / 8 := by
      intro i hiT
      have hmem : T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e := by
        rcases hTcard with h2 | h4
        · left
          have hcard_er : (T.erase i).card = 1 := by rw [Finset.card_erase_of_mem hiT, h2]
          rcases Finset.card_eq_one.mp hcard_er with ⟨j, hj⟩
          have hji : j ≠ i := by
            intro heq; subst heq
            have := Finset.notMem_erase j T
            rw [hj] at this; exact this (Finset.mem_singleton_self j)
          refine Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, ?_⟩
          rw [← Finset.insert_erase hiT, hj]
        · right
          refine ⟨T.erase i, ?_, (Finset.insert_erase hiT).symm⟩
          rw [triplesAt_mem_iff]
          exact ⟨by rw [Finset.card_erase_of_mem hiT, h4], Finset.notMem_erase i T⟩
      have hgi : |(AdaptiveBatchProtocol.transcriptOut t) i T - H.componentZ ρ i T| ≤
          if 0 < H.commonWeight i then H.poolTol ε i else 0 := by
        by_contra hlt; push Not at hlt
        exact hgood i ⟨T, hmem, hlt⟩
      rw [abs_mul, abs_of_nonneg (H.commonWeight_nonneg i)]
      by_cases hui : 0 < H.commonWeight i
      · simp only [hui, ↓reduceIte] at hgi
        have hmul := mul_le_mul_of_nonneg_left hgi hui.le
        have hprod : H.commonWeight i * H.poolTol ε i = ε / 8 := by
          unfold FermionicObjective.poolTol; field_simp [hui.ne']
        linarith only [hmul, hprod]
      · have hu0 : H.commonWeight i = 0 := le_antisymm (not_lt.mp hui) (H.commonWeight_nonneg i)
        rw [hu0, zero_mul]; linarith only [hε]
    have hTcard_le : (T.card : ℝ) ≤ 4 := by
      rcases hTcard with h2 | h4
      · rw [h2]; norm_num
      · rw [h4]; norm_num
    calc |∑ i ∈ T, H.commonWeight i * ((AdaptiveBatchProtocol.transcriptOut t) i T - H.componentZ ρ i T)|
        ≤ ∑ i ∈ T, |H.commonWeight i * ((AdaptiveBatchProtocol.transcriptOut t) i T - H.componentZ ρ i T)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ T, (ε / 8) := Finset.sum_le_sum hterm_le
      _ = (T.card : ℝ) * (ε / 8) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (ε / 8) := by nlinarith only [hTcard_le, hε]
      _ = ε / 2 := by ring
  have hunion := probEvent_seqFin_union_le (AdaptiveBatchProtocol.iidSupply ρ) Pi failI
  have hfail_i : ∀ i : Fin (2 * n),
      probEvent (AdaptiveBatchProtocol.transcriptLaw (Pi i) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => failI i (AdaptiveBatchProtocol.transcriptOut t)) ≤ H.poolFail δ i := by
    intro i
    have hcompl_i : probEvent (AdaptiveBatchProtocol.transcriptLaw (Pi i) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => failI i (AdaptiveBatchProtocol.transcriptOut t)) =
        1 - probEvent (AdaptiveBatchProtocol.transcriptLaw (Pi i) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤
              if 0 < H.commonWeight i then H.poolTol ε i else 0) := by
      rw [← probEvent_compl]
      congr 1; funext t; apply propext
      simp only [failI, not_forall, not_le]
      exact exists_congr fun T => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
    rw [hcompl_i]
    linarith [hprob_i i ρ]
  have htot_fail : probEvent (AdaptiveBatchProtocol.transcriptLaw Pcomb (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ¬ ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
        |(AdaptiveBatchProtocol.transcriptOut t) T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2) ≤ δ := by
    calc _ ≤ ∑ i : Fin (2 * n), probEvent (AdaptiveBatchProtocol.transcriptLaw (Pi i)
          (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => failI i (AdaptiveBatchProtocol.transcriptOut t)) := hfail_sub.trans hunion
      _ ≤ ∑ i : Fin (2 * n), H.poolFail δ i := Finset.sum_le_sum fun i _ => hfail_i i
      _ ≤ δ := H.sum_poolFail_le (by omega) hδ0.le hlam
  rw [probEvent_compl] at htot_fail
  linarith

/-- Shared wrapper compiling any bounded Majorana word-estimation `Table3Schedule` (at word error
    `≤ ε / 4`, ideal failure `≤ δ / 2`) into ONE `CostedBatchProtocol` outputting BOTH the signed
    excitation gradient list (`≤ ε / 2`) AND the `ε`-optimal selected candidate `argmaxCandidate`
    on the **EXACT SAME transcript distribution** with total failure `≤ δ`! -/
lemma compileWordScheduleToFullListAndArgmax {n B N M_obs Post : ℕ} (hn : 2 ≤ n)
    {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) {ε δ L C_N : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hCN : 1 ≤ C_N)
    (S : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) B)
    (hB : S.Bounded N M_obs Post)
    (hN_le : (N : ℝ) ≤ C_N * ((n : ℝ) + (Fintype.card H.ι : ℝ) + L + paperLog (1 / δ)) ^ 5)
    (hM_le : M_obs ≤ 2 * (2 * n) ^ 3 + 1)
    (hPost_le : Post ≤ 512 * (2 * n) ^ 4 * (N + 1))
    (hIdeal : ∀ ρ : MState (QubitVec n),
      probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
          |(AdaptiveBatchProtocol.transcriptOut t) T -
            gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 4) ≥ 1 - δ / 2) :
    let X : ℝ := (n : ℝ) + (Fintype.card H.ι : ℝ) + L + paperLog (1 / δ)
    ∃ (P : CostedBatchProtocol (QubitVec n)
        ((ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc) B),
      (∀ τ : P.Transcript, P.transcriptCopies τ ≤ N) ∧
      (∀ τ : P.Transcript, P.transcriptPeakQubits τ ≤ B * n) ∧
      (∀ τ : P.Transcript, P.transcriptOracleCalls τ = 0) ∧
      (∀ τ : P.Transcript, (P.transcriptWork τ : ℝ) ≤ (10 ^ 9 * C_N ^ 2) * X ^ 9) ∧
      ∀ ρ : MState (QubitVec n),
        1 - δ ≤ probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          (∀ c : ExcitationCandidate n isOcc,
            |(CostedBatchProtocol.transcriptOut τ).1 c - c.grad H ρ| ≤ ε / 2) ∧
          (∀ c : ExcitationCandidate n isOcc,
            |c.grad H ρ| ≤ |((CostedBatchProtocol.transcriptOut τ).2).grad H ρ| + ε)) := by
  classical
  intro X
  let postFun : (Finset (Fin (2 * n)) → ℝ) →
      (ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc :=
    fun wEst =>
      let gEst := signedExcGradOfWords wEst
      (gEst, argmaxCandidate hne gEst)
  let Sfull := Table3Schedule.schedMap postFun (64 * (2 * n) ^ 4) S
  have hBfull : Sfull.Bounded N M_obs (Post + 64 * (2 * n) ^ 4) :=
    Table3Schedule.schedMap_bounded postFun (64 * (2 * n) ^ 4) hB
  let pBits := Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ
  let P := Sfull.toCompiled pBits
  have hcs := Sfull.compile_sound pBits hBfull
  have hPost_tot : Post + 64 * (2 * n) ^ 4 ≤ 1024 * (2 * n) ^ 4 * (N + 1) := by
    have h1 : 64 * (2 * n) ^ 4 ≤ 512 * (2 * n) ^ 4 * (N + 1) := by
      calc 64 * (2 * n) ^ 4 = 64 * (2 * n) ^ 4 * 1 := by ring
        _ ≤ 512 * (2 * n) ^ 4 * (N + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.succ_pos N)
    calc Post + 64 * (2 * n) ^ 4
        ≤ 512 * (2 * n) ^ 4 * (N + 1) + 512 * (2 * n) ^ 4 * (N + 1) := Nat.add_le_add hPost_le h1
      _ = 1024 * (2 * n) ^ 4 * (N + 1) := by ring
  refine ⟨P, hcs.1, hcs.2.1, hcs.2.2.1,
    table3Schedule_compile_poly_work hn H hL hδ0 hδ1 hCN Sfull hBfull hN_le hM_le hPost_tot, ?_⟩
  intro ρ
  let Egood : (ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc → Prop := fun out =>
    (∀ c : ExcitationCandidate n isOcc, |out.1 c - c.grad H ρ| ≤ ε / 2) ∧
    (∀ c : ExcitationCandidate n isOcc, |c.grad H ρ| ≤ |(out.2).grad H ρ| + ε)
  have htv := hcs.2.2.2.2 ρ Egood
  have hslack := Table3Schedule.dyadicPrecisionBits_slack_le n (Fintype.card H.ι) N hδ0
  have hIdeal_full : 1 - δ / 2 ≤ probEvent (Sfull.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => Egood (AdaptiveBatchProtocol.transcriptOut t)) := by
    rw [probEvent_protocol_eq (Table3Schedule.schedMap_toIdeal postFun (64 * (2 * n) ^ 4) S) _ Egood,
      probEvent_protocolMap (E := Egood)]
    refine (hIdeal ρ).trans (probEvent_mono _ fun t ht => ?_)
    have hgrad : ∀ c : ExcitationCandidate n isOcc,
        |signedExcGradOfWords (AdaptiveBatchProtocol.transcriptOut t) c - c.grad H ρ| ≤ ε / 2 := by
      intro c
      have h := signedExcGradOfWords_err_le H ρ (AdaptiveBatchProtocol.transcriptOut t)
        (τ := ε / 4) (by linarith) ht c
      linarith
    exact ⟨hgrad, argmaxCandidate_eps_optimal hne _ _ hgrad⟩
  have habs := abs_sub_le_iff.mp (htv.trans hslack)
  linarith only [hIdeal_full, habs.2]

end SharedHelpers

/-! ## Section 2: Random Perfect Majorana Matching Schedule (`B = 1`, `L ≥ n`) -/

section RandomMatchingSchedule

/-- Explicit `Table3Schedule` version of `random_matching_full_list_ub` (`B = 1`, `L ≥ n` regime). -/
theorem randomMatchingSched_ub {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    ∃ (N : ℕ) (S : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1),
      (N : ℝ) ≤ 256 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) ∧
      S.Bounded N ((2 * n) ^ 3 + 1) (16 * (2 * n) ^ 4 * (N + 1)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
            |(AdaptiveBatchProtocol.transcriptOut t) T -
              gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2) ≥ 1 - δ := by
  intro L
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let N : ℕ := Nat.ceil (160 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ))
  have hN_ge : 160 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ 256 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 160 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) by
      have := paperLog_pos ((n : ℝ) / δ); positivity)
    have h1 : 1 ≤ (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) := by
      have hpl := paperLog_ge_one ((n : ℝ) / δ)
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      have h12 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * L ^ 2 := by nlinarith
      nlinarith
    linarith
  refine ⟨N, randomMatchingSched H hlam N, hN_le,
    (randomMatchingSched_bounded H hlam N).mono le_rfl (by
      have h1 : 2 * n ≤ (2 * n) ^ 3 := by
        calc 2 * n = (2 * n) * 1 := by ring
          _ ≤ (2 * n) * (2 * n) ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 (2 * n) (by omega))
          _ = (2 * n) ^ 3 := by ring
      omega) le_rfl, ?_⟩
  intro ρ
  rw [probEvent_protocol_eq (randomMatchingSched_toIdeal H hlam N) _
      (fun est : Finset (Fin (2 * n)) → ℝ =>
        ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
          |est T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2)]
  let allT : Finset (Finset (Fin (2 * n))) :=
    Finset.univ.filter (fun T : Finset (Fin (2 * n)) => T.card = 2 ∨ T.card = 4)
  have hallT_card : (allT.card : ℝ) ≤ (2 * (n : ℝ)) ^ 4 := by
    have hsub : allT ⊆ Finset.powersetCard 2 Finset.univ ∪ Finset.powersetCard 4 Finset.univ := by
      intro T hT
      simp only [allT, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      rcases hT with h2 | h4
      · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h4⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle
    have hc2 : (2 * n).choose 2 ≤ (2 * n) ^ 2 := by
      calc (2 * n).choose 2 = n * (2 * n - 1) := by
            rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
        _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul (by omega) (by omega)
        _ = (2 * n) ^ 2 := by ring
    have hc4 : 24 * (2 * n).choose 4 ≤ (2 * n) ^ 4 := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (2 * n) 4
      have h4f : Nat.factorial 4 = 24 := by decide
      rw [h4f] at hdesc; rw [← hdesc]
      exact Nat.descFactorial_le_pow (2 * n) 4
    have hsum_le : (2 * n).choose 2 + (2 * n).choose 4 ≤ (2 * n) ^ 4 := by
      have h2le4 : (2 * n) ^ 2 * 16 ≤ (2 * n) ^ 4 := by
        have : 16 ≤ (2 * n) ^ 2 := by nlinarith
        nlinarith
      omega
    exact_mod_cast (hle.trans hsum_le)
  rw [ge_iff_le]
  have hcompl : 1 - probEvent (AdaptiveBatchProtocol.transcriptLaw (randomMatchingProtocol H hlam N)
      (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
        |(AdaptiveBatchProtocol.transcriptOut t) T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw (randomMatchingProtocol H hlam N)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∃ T ∈ allT, ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) T -
        gradVal H.mat ρ (majoranaWordHerm n T)|) := by
    rw [← probEvent_compl]
    congr 1; funext t; apply propext
    simp only [allT, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le]
    exact exists_congr fun T => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  suffices hbad : probEvent (AdaptiveBatchProtocol.transcriptLaw (randomMatchingProtocol H hlam N)
      (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∃ T ∈ allT, ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) T -
        gradVal H.mat ρ (majoranaWordHerm n T)|) ≤ δ by linarith
  refine (probEvent_biUnion_le _ allT _).trans ?_
  have hperT : ∀ T ∈ allT,
      probEvent (AdaptiveBatchProtocol.transcriptLaw (randomMatchingProtocol H hlam N)
        (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) T -
          gradVal H.mat ρ (majoranaWordHerm n T)|) ≤ δ / (2 * (n : ℝ)) ^ 4 := by
    intro T hT
    have hTcard : T.card = 2 ∨ T.card = 4 := (Finset.mem_filter.mp hT).2
    unfold randomMatchingProtocol
    dsimp only
    let m := Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))
    let eOut : Fin m ≃ (Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool) :=
      (Fintype.equivFin _).symm
    rw [probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ =>
        ε / 2 < |est T - gradVal H.mat ρ (majoranaWordHerm n T)|),
      probEvent_protocolSeqSteps (E := fun outcomes : Fin N → Fin m =>
        ε / 2 < |(let hits := Finset.univ.filter (fun t : Fin N => permCovers (eOut (outcomes t)).1.1 T)
          if hits.card = 0 then 0
          else H.lambdaH * (hits.card : ℝ)⁻¹ *
            ∑ t ∈ hits, (if (eOut (outcomes t)).1.2.2 then (1 : ℝ) else -1) *
              matchingReadout (eOut (outcomes t)).1.1 T (eOut (outcomes t)).2) -
          gradVal H.mat ρ (majoranaWordHerm n T)|)]
    let stepCondDist : Equiv.Perm (Fin (2 * n)) → ProbDistribution ((H.ι × Bool) × (Fin n → Bool)) :=
      fun π => probBind (probBind (objectiveTermDist H hlam) fun _ => fairBoolDist)
        (fun ab => (matchingPOVM n π).measure
          (reversedShiftState (majoranaWordHerm n (H.supp ab.1))
            (if ab.2 then FermionicObjective.coeffSign (H.coeff ab.1)
             else -FermionicObjective.coeffSign (H.coeff ab.1)) ρ))
    have hcond_mean : ∀ π : Equiv.Perm (Fin (2 * n)), permCovers π T →
        probExpect (stepCondDist π)
          (fun r => (if r.1.2 then (1 : ℝ) else -1) * matchingReadout π T r.2) =
          gradVal H.mat ρ (majoranaWordHerm n T) / H.lambdaH := by
      intro π hcov
      dsimp [stepCondDist]
      rw [probExpect_bind, probExpect_bind]
      have hinner : ∀ a : H.ι, ∀ b : Bool,
          probExpect ((matchingPOVM n π).measure
            (reversedShiftState (majoranaWordHerm n (H.supp a))
              (if b then FermionicObjective.coeffSign (H.coeff a)
               else -FermionicObjective.coeffSign (H.coeff a)) ρ))
            (fun y => (if b then (1 : ℝ) else -1) * matchingReadout π T y) =
          (if b then (1 : ℝ) else -1) *
            (reversedShiftState (majoranaWordHerm n (H.supp a))
              (if b then FermionicObjective.coeffSign (H.coeff a)
               else -FermionicObjective.coeffSign (H.coeff a)) ρ).exp_val (majoranaWordHerm n T) := by
        intro a b; rw [probExpect_smul, matchingReadout_expect π T hcov]
      simp_rw [hinner]
      have hfair : ∀ a : H.ι,
          probExpect fairBoolDist (fun b =>
            (if b then (1 : ℝ) else -1) *
              (reversedShiftState (majoranaWordHerm n (H.supp a))
                (if b then FermionicObjective.coeffSign (H.coeff a)
                 else -FermionicObjective.coeffSign (H.coeff a)) ρ).exp_val (majoranaWordHerm n T)) =
          FermionicObjective.coeffSign (H.coeff a) *
            gradVal (majoranaWordHerm n (H.supp a)) ρ (majoranaWordHerm n T) := by
        intro a
        have ht : (fairBoolDist true : ℝ) = 1 / 2 := rfl
        have hf : (fairBoolDist false : ℝ) = 1 / 2 := rfl
        simp only [probExpect, Fintype.sum_bool, ht, hf, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
        have hca : majoranaWord n (H.supp a) * majoranaWord n T =
            majoranaWord n T * majoranaWord n (H.supp a) ∨
            majoranaWord n (H.supp a) * majoranaWord n T =
            -(majoranaWord n T * majoranaWord n (H.supp a)) := by
          rcases Nat.even_or_odd (H.supp a ∩ T).card with hev | hodd
          · exact Or.inl (majoranaWord_even_comm (Or.inl (H.supp_even a)) hev)
          · exact Or.inr (majoranaWord_even_anticomm (Or.inl (H.supp_even a)) hodd)
        have hshift := gradVal_single_involution_shift (majoranaWordHerm n (H.supp a))
          (majoranaWordHerm n T) (majoranaWord_sq_one n (H.supp a))
          (FermionicObjective.coeffSign_cases (H.coeff a)) ρ hca
        linarith
      simp_rw [hfair]
      have hobj : ∀ a : H.ι, (objectiveTermDist H hlam a : ℝ) = |H.coeff a| / H.lambdaH := fun _ => rfl
      simp only [probExpect, hobj]
      have hsum_grad : ∑ a : H.ι, |H.coeff a| / H.lambdaH *
          (FermionicObjective.coeffSign (H.coeff a) *
            gradVal (majoranaWordHerm n (H.supp a)) ρ (majoranaWordHerm n T)) =
          (∑ a : H.ι, H.coeff a * gradVal (majoranaWordHerm n (H.supp a)) ρ (majoranaWordHerm n T)) /
            H.lambdaH := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        have habs := FermionicObjective.abs_mul_coeffSign (H.coeff a)
        calc |H.coeff a| / H.lambdaH * (FermionicObjective.coeffSign (H.coeff a) *
              gradVal (majoranaWordHerm n (H.supp a)) ρ (majoranaWordHerm n T))
            = (|H.coeff a| * FermionicObjective.coeffSign (H.coeff a)) *
              gradVal (majoranaWordHerm n (H.supp a)) ρ (majoranaWordHerm n T) / H.lambdaH := by ring
          _ = H.coeff a * gradVal (majoranaWordHerm n (H.supp a)) ρ (majoranaWordHerm n T) /
              H.lambdaH := by rw [habs]
      rw [hsum_grad]; congr 1
      unfold gradVal FermionicObjective.mat
      have hmat : (∑ a : H.ι, H.coeff a • majoranaWordHerm n (H.supp a)).mat =
          ∑ a : H.ι, (H.coeff a : ℂ) • majoranaWord n (H.supp a) := by
        simp [HermitianMat.mat_finset_sum]
      rw [hmat, majoranaWordHerm_mat, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.smul_sum, Matrix.trace_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.mul_smul, smul_smul,
        mul_comm (Complex.I / 2 : ℂ) (H.coeff a : ℂ), ← smul_smul, Matrix.trace_smul]
      simp
    let eProd : (Fin N → Fin m) ≃
        (Fin N → Equiv.Perm (Fin (2 * n))) × (Fin N → (H.ι × Bool) × (Fin n → Bool)) :=
      { toFun := fun x => (fun t => (eOut (x t)).1.1, fun t => ((eOut (x t)).1.2, (eOut (x t)).2))
        invFun := fun pr t => eOut.symm ((pr.1 t, (pr.2 t).1), (pr.2 t).2)
        left_inv := fun x => by funext t; simp
        right_inv := fun ⟨πs, rs⟩ => by ext t <;> simp }
    let pPerm : ProbDistribution (Fin N → Equiv.Perm (Fin (2 * n))) :=
      probProdPi (fun _ : Fin N => uniformPermDist n)
    let pJointN : ProbDistribution ((Fin N → Equiv.Perm (Fin (2 * n))) ×
        (Fin N → (H.ι × Bool) × (Fin n → Bool))) :=
      probBind pPerm (fun πs => probProdPi (fun t : Fin N => stepCondDist (πs t)))
    have hlaw_eq : ∀ x : Fin N → Fin m,
        (probProdPi (fun _ : Fin N => (randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1)) x : ℝ) =
        (pJointN (eProd x) : ℝ) := by
      intro x
      have hpair : eProd x = ((eProd x).1, (eProd x).2) := rfl
      have hb : (pJointN (eProd x) : ℝ) =
          (pPerm (eProd x).1 : ℝ) * (probProdPi (fun t : Fin N => stepCondDist ((eProd x).1 t)) (eProd x).2 : ℝ) := by
        rw [hpair]; exact probBind_apply pPerm (fun πs => probProdPi fun t => stepCondDist (πs t)) _ _
      rw [hb, probProdPi_apply, probProdPi_apply, probProdPi_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      have hm1 := randomizedSinglePOVM_measure_eq
        (probBind (uniformPermDist n) fun _ => probBind (objectiveTermDist H hlam) fun _ => fairBoolDist)
        (fun cfg => ⟨reversedShiftUnitary (majoranaWordHerm n (H.supp cfg.2.1))
          (if cfg.2.2 then FermionicObjective.coeffSign (H.coeff cfg.2.1)
           else -FermionicObjective.coeffSign (H.coeff cfg.2.1)), unitaryEvol_unitary _ _⟩)
        (fun cfg => matchingPOVM n cfg.1) ρ (x t)
      change ((randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1) (x t) : ℝ) = _
      rw [randomMatchingPOVM, hm1]
      set z := eOut (x t)
      have hLHS : ((probBind (probBind (uniformPermDist n) fun _ =>
          probBind (objectiveTermDist H hlam) fun _ => fairBoolDist)
          (fun a => (matchingPOVM n a.1).measure
            (ρ.uConj ⟨reversedShiftUnitary (majoranaWordHerm n (H.supp a.2.1))
              (if a.2.2 then FermionicObjective.coeffSign (H.coeff a.2.1)
               else -FermionicObjective.coeffSign (H.coeff a.2.1)), unitaryEvol_unitary _ _⟩))) z : ℝ) =
          (uniformPermDist n z.1.1 : ℝ) *
            ((probBind (objectiveTermDist H hlam) fun _ => fairBoolDist) z.1.2 : ℝ) *
            ((matchingPOVM n z.1.1).measure
              (reversedShiftState (majoranaWordHerm n (H.supp z.1.2.1))
                (if z.1.2.2 then FermionicObjective.coeffSign (H.coeff z.1.2.1)
                 else -FermionicObjective.coeffSign (H.coeff z.1.2.1)) ρ) z.2 : ℝ) := by
        have h1 : (z : (Equiv.Perm (Fin (2 * n)) × H.ι × Bool) × (Fin n → Bool)) = (z.1, z.2) := rfl
        have h2 : z.1 = (z.1.1, z.1.2) := rfl
        conv_lhs => rw [h1, probBind_apply, h2, probBind_apply]
        rfl
      have hRHS : (uniformPermDist n ((eProd x).1 t) : ℝ) * (stepCondDist ((eProd x).1 t) ((eProd x).2 t) : ℝ) =
          (uniformPermDist n z.1.1 : ℝ) *
            (((probBind (objectiveTermDist H hlam) fun _ => fairBoolDist) z.1.2 : ℝ) *
            ((matchingPOVM n z.1.1).measure
              (reversedShiftState (majoranaWordHerm n (H.supp z.1.2.1))
                (if z.1.2.2 then FermionicObjective.coeffSign (H.coeff z.1.2.1)
                 else -FermionicObjective.coeffSign (H.coeff z.1.2.1)) ρ) z.2 : ℝ)) := by
        dsimp only [eProd, Equiv.coe_fn_mk, stepCondDist]
        change (uniformPermDist n z.1.1 : ℝ) * ((probBind _ _) (z.1.2, z.2) : ℝ) = _
        rw [probBind_apply]
      rw [hLHS, hRHS]; ring
    have hev_eq : probEvent (probProdPi (fun _ : Fin N => (randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1)))
        (fun outcomes => ε / 2 <
          |(let hits := Finset.univ.filter (fun t : Fin N => permCovers (eOut (outcomes t)).1.1 T)
            if hits.card = 0 then 0
            else H.lambdaH * (hits.card : ℝ)⁻¹ *
              ∑ t ∈ hits, (if (eOut (outcomes t)).1.2.2 then (1 : ℝ) else -1) *
                matchingReadout (eOut (outcomes t)).1.1 T (eOut (outcomes t)).2) -
            gradVal H.mat ρ (majoranaWordHerm n T)|) =
        probExpect pPerm (fun πs =>
          let hits := Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)
          probEvent (probProdPi (fun t : Fin N => stepCondDist (πs t)))
            (fun rs => ε / 2 <
              |(if hits.card = 0 then 0
                else H.lambdaH * (hits.card : ℝ)⁻¹ *
                  ∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) *
                    matchingReadout (πs t) T (rs t).2) -
                gradVal H.mat ρ (majoranaWordHerm n T)|)) := by
      rw [probEvent_eq_expect]; unfold probExpect; simp_rw [hlaw_eq]
      let gJoint : ((Fin N → Equiv.Perm (Fin (2 * n))) × (Fin N → (H.ι × Bool) × (Fin n → Bool))) → ℝ :=
        fun pr =>
          (pJointN pr : ℝ) *
            (if ε / 2 <
              |(let hits := Finset.univ.filter (fun t : Fin N => permCovers (pr.1 t) T)
                if hits.card = 0 then 0
                else H.lambdaH * (hits.card : ℝ)⁻¹ *
                  ∑ t ∈ hits, (if (pr.2 t).1.2 then (1 : ℝ) else -1) *
                    matchingReadout (pr.1 t) T (pr.2 t).2) -
                gradVal H.mat ρ (majoranaWordHerm n T)| then (1 : ℝ) else 0)
      have hcomp : (∑ x : Fin N → Fin m, gJoint (eProd x)) = ∑ pr, gJoint pr :=
        Equiv.sum_comp eProd gJoint
      change (∑ x : Fin N → Fin m, gJoint (eProd x)) = _
      rw [hcomp]; change probExpect pJointN _ = _; rw [probExpect_bind]
      refine congrArg _ (funext fun πs => ?_); rw [probEvent_eq_expect]
    change probEvent (probProdPi (fun _ : Fin N => (randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1))) _ ≤ _
    rw [hev_eq]
    set pT := probEvent (uniformPermDist n) (fun π => permCovers π T)
    have hpT_ge : 3 / (4 * (n : ℝ) ^ 2) ≤ pT := by
      rcases hTcard with h2 | h4
      · rw [show pT = 1 / (2 * (n : ℝ) - 1) from (uniformPerm_covers_prob hn T).1 h2]
        rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
      · rw [show pT = 3 / ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3)) from
          (uniformPerm_covers_prob hn T).2 h4]
        have hden : (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
        have hpos1 : 0 < (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) := by nlinarith
        exact div_le_div_of_nonneg_left (by norm_num) hpos1 hden
    set μhits : ℝ := (N : ℝ) * pT
    have hμ_ge : 120 * L ^ 2 * paperLog ((n : ℝ) / δ) ≤ μhits := by
      dsimp [μhits]
      calc 120 * L ^ 2 * paperLog ((n : ℝ) / δ)
          = (160 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ)) * (3 / (4 * (n : ℝ) ^ 2)) := by
            field_simp [hn_pos.ne']; ring
        _ ≤ (N : ℝ) * pT := mul_le_mul hN_ge hpT_ge (by positivity) (by positivity)
    have hpl_ge : 1 ≤ paperLog ((n : ℝ) / δ) := paperLog_ge_one _
    have hlog7 : Real.log (4 * (2 * (n : ℝ)) ^ 4 / δ) ≤ 7 * paperLog ((n : ℝ) / δ) := by
      have h1 : 4 * (2 * (n : ℝ)) ^ 4 / δ ≤ ((n : ℝ) / δ) ^ 10 := by
        have hnd : (2 : ℝ) ≤ (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith only [h2n, hδ0, hδ1]
        have h64 : (64 : ℝ) ≤ ((n : ℝ) / δ) ^ 6 :=
          (by norm_num : (64 : ℝ) = 2 ^ 6).le.trans (pow_le_pow_left₀ (by norm_num) hnd 6)
        have h4 : (n : ℝ) ^ 4 / δ ≤ ((n : ℝ) / δ) ^ 4 := by
          rw [div_pow]; apply div_le_div_of_nonneg_left (pow_nonneg hn_pos.le 4) (pow_pos hδ0 4)
          have hle1 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1.le; nlinarith only [hle1, hδ0]
        calc 4 * (2 * (n : ℝ)) ^ 4 / δ = 64 * ((n : ℝ) ^ 4 / δ) := by ring
          _ ≤ ((n : ℝ) / δ) ^ 6 * ((n : ℝ) / δ) ^ 4 :=
              mul_le_mul h64 h4 (div_nonneg (pow_nonneg hn_pos.le 4) hδ0.le)
                (pow_nonneg (div_nonneg hn_pos.le hδ0.le) 6)
          _ = ((n : ℝ) / δ) ^ 10 := by ring
      have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
      calc Real.log (4 * (2 * (n : ℝ)) ^ 4 / δ)
          ≤ Real.log (((n : ℝ) / δ) ^ 10) := Real.log_le_log (by positivity) h1
        _ = 10 * Real.log ((n : ℝ) / δ) := Real.log_pow _ 10
        _ ≤ 10 * (paperLog ((n : ℝ) / δ) * Real.log 2) :=
            mul_le_mul_of_nonneg_left log_le_paperLog_mul_log_two (by norm_num)
        _ ≤ 7 * paperLog ((n : ℝ) / δ) := by nlinarith only [hln2, paperLog_pos ((n : ℝ) / δ)]
    have hLpos : 0 < L := div_pos hlam hε
    have hhoeff_good : ∀ πs : Fin N → Equiv.Perm (Fin (2 * n)),
        (1 / 2 : ℝ) * μhits < ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ) →
        probEvent (probProdPi (fun t : Fin N => stepCondDist (πs t)))
          (fun rs => ε / 2 <
            |(if (Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card = 0 then 0
              else H.lambdaH * ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ)⁻¹ *
                ∑ t ∈ Finset.univ.filter (fun t : Fin N => permCovers (πs t) T),
                  (if (rs t).1.2 then (1 : ℝ) else -1) * matchingReadout (πs t) T (rs t).2) -
              gradVal H.mat ρ (majoranaWordHerm n T)|) ≤
          δ / (2 * (2 * (n : ℝ)) ^ 4) := by
      intro πs hhits
      set hits := Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)
      have hhits_pos : 0 < hits.card :=
        (Nat.cast_pos (α := ℝ)).mp (lt_trans (by nlinarith only [hμ_ge, hL, hpl_ge]) hhits)
      have hne0 : hits.card ≠ 0 := hhits_pos.ne'
      have hmono : probEvent (probProdPi (fun t : Fin N => stepCondDist (πs t)))
          (fun rs => ε / 2 <
            |(if hits.card = 0 then 0
              else H.lambdaH * (hits.card : ℝ)⁻¹ *
                ∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) * matchingReadout (πs t) T (rs t).2) -
              gradVal H.mat ρ (majoranaWordHerm n T)|) ≤
          probEvent (probProdPi (fun t : Fin N => stepCondDist (πs t)))
            (fun rs => 1 / (2 * L) ≤
              |(hits.card : ℝ)⁻¹ *
                (∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) * matchingReadout (πs t) T (rs t).2) -
                gradVal H.mat ρ (majoranaWordHerm n T) / H.lambdaH|) := by
        apply probEvent_mono; intro rs hrs
        simp only [hne0, ↓reduceIte] at hrs
        have hfac : H.lambdaH * (hits.card : ℝ)⁻¹ *
            (∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) * matchingReadout (πs t) T (rs t).2) -
            gradVal H.mat ρ (majoranaWordHerm n T) =
            H.lambdaH * ((hits.card : ℝ)⁻¹ *
              (∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) * matchingReadout (πs t) T (rs t).2) -
              gradVal H.mat ρ (majoranaWordHerm n T) / H.lambdaH) := by field_simp [hlam.ne']
        rw [hfac, abs_mul, abs_of_pos hlam] at hrs
        have hLdef : 1 / (2 * L) = (ε / 2) / H.lambdaH := by dsimp [L]; field_simp [hε.ne', hlam.ne']
        rw [hLdef, div_le_iff₀' hlam]; exact hrs.le
      refine hmono.trans ?_
      have hh := hoeffding_subset_avg (fun t : Fin N => stepCondDist (πs t))
        (fun t r => (if r.1.2 then (1 : ℝ) else -1) * matchingReadout (πs t) T r.2)
        hits hhits_pos
        (fun t _ r => by
          have hb := matchingReadout_bounds (πs t) T r.2
          cases r.1.2 <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] <;>
            constructor <;> linarith only [hb.1, hb.2])
        (fun t ht => hcond_mean (πs t) (Finset.mem_filter.mp ht).2)
        (τ := 1 / (2 * L)) (by positivity)
      refine hh.trans ?_
      have hexp_arg : -((hits.card : ℝ) * (1 / (2 * L)) ^ 2 / 2) ≤
          -Real.log (4 * (2 * (n : ℝ)) ^ 4 / δ) := by
        have h1 : (1 / 2 : ℝ) * (120 * L ^ 2 * paperLog ((n : ℝ) / δ)) ≤ (hits.card : ℝ) := by
          linarith only [hhits, hμ_ge]
        have h2 : 7.5 * paperLog ((n : ℝ) / δ) ≤ (hits.card : ℝ) * (1 / (2 * L)) ^ 2 / 2 := by
          have hsimp : (1 / 2 : ℝ) * (120 * L ^ 2 * paperLog ((n : ℝ) / δ)) * ((1 / (2 * L)) ^ 2 / 2) =
              7.5 * paperLog ((n : ℝ) / δ) := by field_simp [hLpos.ne']; ring
          have hmul := mul_le_mul_of_nonneg_right h1 (div_nonneg (sq_nonneg (1 / (2 * L))) zero_le_two)
          linarith only [hmul, hsimp]
        linarith only [h2, hlog7, paperLog_pos ((n : ℝ) / δ)]
      calc 2 * Real.exp (-(hits.card : ℝ) * (1 / (2 * L)) ^ 2 / 2)
          ≤ 2 * Real.exp (-Real.log (4 * (2 * (n : ℝ)) ^ 4 / δ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hexp_arg])) zero_le_two
        _ = 2 * (4 * (2 * (n : ℝ)) ^ 4 / δ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ / (2 * (2 * (n : ℝ)) ^ 4) := by field_simp [hδ0.ne', hn_pos.ne']; ring
    have hchern : probEvent pPerm (fun πs =>
        ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ) ≤ (1 / 2 : ℝ) * μhits) ≤
        δ / (2 * (2 * (n : ℝ)) ^ 4) := by
      let X : ∀ _ : Fin N, Equiv.Perm (Fin (2 * n)) → ℝ := fun _ π => if permCovers π T then 1 else 0
      have hch := chernoff_lower_tail (fun _ : Fin N => uniformPermDist n) X
        (fun _ π => by dsimp [X]; split_ifs <;> simp) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      have hμ_eq : ∑ _t : Fin N, probExpect (uniformPermDist n) (fun π => if permCovers π T then (1 : ℝ) else 0) =
          μhits := by
        simp_rw [← probEvent_eq_expect]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum_eq : ∀ πs : Fin N → Equiv.Perm (Fin (2 * n)),
          ∑ t : Fin N, X t (πs t) =
            ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ) := by
        intro πs; dsimp only [X]; rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
      have hev_ch : probEvent pPerm (fun πs =>
          ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ) ≤ (1 / 2 : ℝ) * μhits) =
          probEvent (probProdPi (fun _ : Fin N => uniformPermDist n))
            (fun πs => ∑ t : Fin N, X t (πs t) ≤ (1 - 1 / 2) * ∑ t : Fin N, probExpect (uniformPermDist n) (X t)) := by
        congr 1; funext πs; rw [hsum_eq, hμ_eq]; norm_num
      rw [hev_ch]; refine hch.trans ?_; rw [hμ_eq]
      have hexp_le : -((1 / 2 : ℝ) ^ 2) * μhits / 2 ≤ -Real.log (2 * (2 * (n : ℝ)) ^ 4 / δ) := by
        have h1 : (1 / 8 : ℝ) * μhits ≥ 15 * paperLog ((n : ℝ) / δ) := by
          have hL1 : 1 ≤ L ^ 2 := by nlinarith
          nlinarith [paperLog_pos ((n : ℝ) / δ)]
        have h2 : Real.log (2 * (2 * (n : ℝ)) ^ 4 / δ) ≤ Real.log (4 * (2 * (n : ℝ)) ^ 4 / δ) :=
          Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
            (by linarith only [pow_nonneg (mul_nonneg zero_le_two hn_pos.le) 4]) hδ0.le)
        linarith only [h1, h2, hlog7, hpl_ge]
      calc Real.exp (-((1 / 2 : ℝ) ^ 2) * μhits / 2)
          ≤ Real.exp (-Real.log (2 * (2 * (n : ℝ)) ^ 4 / δ)) := Real.exp_le_exp.mpr hexp_le
        _ = (2 * (2 * (n : ℝ)) ^ 4 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ / (2 * (2 * (n : ℝ)) ^ 4) := by field_simp [hδ0.ne', hn_pos.ne']
    have hper_nonneg : (0 : ℝ) ≤ δ / (2 * (2 * (n : ℝ)) ^ 4) := by positivity
    calc probExpect pPerm (fun πs => _)
        ≤ probExpect pPerm (fun πs =>
            (if ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ) ≤ (1 / 2 : ℝ) * μhits
              then (1 : ℝ) else 0) + δ / (2 * (2 * (n : ℝ)) ^ 4)) := by
          apply probExpect_mono; intro πs; split_ifs with hlow
          · exact (probEvent_le_one _ _).trans (by linarith only [hper_nonneg])
          · push Not at hlow; rw [zero_add]; exact hhoeff_good πs hlow
      _ = probEvent pPerm (fun πs =>
            ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ) ≤ (1 / 2 : ℝ) * μhits) +
          δ / (2 * (2 * (n : ℝ)) ^ 4) := by rw [probExpect_add, probExpect_const, ← probEvent_eq_expect]
      _ ≤ δ / (2 * (2 * (n : ℝ)) ^ 4) + δ / (2 * (2 * (n : ℝ)) ^ 4) := add_le_add hchern le_rfl
      _ = δ / (2 * (n : ℝ)) ^ 4 := by ring
  calc ∑ T ∈ allT, _ ≤ ∑ _T ∈ allT, (δ / (2 * (n : ℝ)) ^ 4) := Finset.sum_le_sum hperT
    _ = (allT.card : ℝ) * (δ / (2 * (n : ℝ)) ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (n : ℝ)) ^ 4 * (δ / (2 * (n : ℝ)) ^ 4) := mul_le_mul_of_nonneg_right hallT_card (by positivity)
    _ = δ := by field_simp [hn_pos.ne']

end RandomMatchingSchedule

/-! ## Section 3: Table 3 Row 2 Two-Copy Full List Schedule & Compiled Protocol (`B = 2`) -/

section Row2FullList

private lemma stage2_fail_allSupps_local {n : ℕ} (hn1 : 1 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (bEst : Finset (Fin (2 * n)) → ℝ) {η : ℝ} (hη0 : 0 < η)
    {sShots Tcap : ℕ} (hsShots : 0 < sShots) (ρ : MState (QubitVec n))
    (hbell_ok : ∀ T ∈ singletonsAt n i ∪ (triplesAt n i).image (insert i),
      |bEst T - (H.componentZ ρ i T) ^ 2| ≤ η ^ 2 / 4)
    (htrip_cov : ∀ e ∈ (triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e)),
      sShots ≤ (Finset.univ.filter (fun s : Fin Tcap =>
        e ∈ halvingGroup (pickHeavyMatching hn1
          ((triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e)))) s.val)).card) :
    let allSupps := singletonsAt n i ∪ (triplesAt n i).image (insert i)
    let Ssing := (singletonsAt n i).filter (fun T => η ^ 2 / 2 < bEst T)
    let Strip := (triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e))
    probEvent (AdaptiveBatchProtocol.transcriptLaw
        (poolPairsStage2Pos hn1 H i hi Ssing Strip (Finset.filter_subset _ _) sShots Tcap)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∃ T ∈ allSupps, η < |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) ≤
      (allSupps.card : ℝ) * (2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2)) := by
  intro allSupps Ssing Strip
  refine (probEvent_biUnion_le _ allSupps _).trans ?_
  have hper : ∀ T ∈ allSupps,
      probEvent (AdaptiveBatchProtocol.transcriptLaw
          (poolPairsStage2Pos hn1 H i hi Ssing Strip (Finset.filter_subset _ _) sShots Tcap)
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => η < |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) ≤
        2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2) := by
    intro T hT
    rcases Finset.mem_union.mp hT with hS | hImg
    · by_cases hsurv : T ∈ Ssing
      · exact poolPairsStage2Pos_fail_singleton hn1 H i hi Ssing Strip (Finset.filter_subset _ _)
          hsShots ρ hsurv hη0.le
      · have hnot_big : ¬ (η ^ 2 / 2 < bEst T) := fun h => hsurv (Finset.mem_filter.mpr ⟨hS, h⟩)
        have hnot_trip : ¬ (T.erase i ∈ Strip ∧ T = insert i (T.erase i)) := by
          rintro ⟨he, _⟩
          rcases Finset.mem_image.mp hS with ⟨j, hj, rfl⟩
          have h1 : (({i, j} : Finset (Fin (2 * n))).erase i).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_insert_self i _),
              Finset.card_pair (Finset.mem_erase.mp hj).1.symm]
          have h2 := (triplesAt_mem_iff.mp (Finset.mem_filter.mp he).1).1
          omega
        have hz_le : |H.componentZ ρ i T| ≤ η := by
          have h1 := abs_sub_le_iff.mp (hbell_ok T (Finset.mem_union_left _ hS))
          have hsq : |H.componentZ ρ i T| ^ 2 ≤ η ^ 2 := by rw [sq_abs]; linarith [not_lt.mp hnot_big]
          nlinarith [abs_nonneg (H.componentZ ρ i T)]
        rw [poolPairsStage2Pos_fail_omitted hn1 H i hi Ssing Strip (Finset.filter_subset _ _)
          sShots Tcap ρ hsurv hnot_trip hz_le]
        exact mul_nonneg zero_le_two (Real.exp_pos _).le
    · rcases Finset.mem_image.mp hImg with ⟨e, heT, rfl⟩
      have hnotS : insert i e ∉ Ssing := by
        intro hmem
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hmem).1 with ⟨j, hj, heq⟩
        have h1 : (insert i e).card = 4 := by
          rw [Finset.card_insert_of_notMem (triplesAt_mem_iff.mp heT).2, (triplesAt_mem_iff.mp heT).1]
        have h2 : ({i, j} : Finset (Fin (2 * n))).card = 2 :=
          Finset.card_pair (Finset.mem_erase.mp hj).1.symm
        rw [← heq] at h1; omega
      by_cases hsurv : e ∈ Strip
      · have her : (insert i e).erase i = e := Finset.erase_insert (triplesAt_mem_iff.mp heT).2
        have hTT : (insert i e).erase i ∈ Strip ∧ insert i e = insert i ((insert i e).erase i) :=
          ⟨by rw [her]; exact hsurv, by rw [her]⟩
        exact poolPairsStage2Pos_fail_triple hn1 H i hi Ssing Strip (Finset.filter_subset _ _)
          hsShots ρ hnotS hTT (by rw [her]; exact htrip_cov e hsurv) hη0.le
      · have hnot_big : ¬ (η ^ 2 / 2 < bEst (insert i e)) := fun h => hsurv (Finset.mem_filter.mpr ⟨heT, h⟩)
        have hnot_trip : ¬ ((insert i e).erase i ∈ Strip ∧ insert i e = insert i ((insert i e).erase i)) := by
          rintro ⟨he, _⟩; rw [Finset.erase_insert (triplesAt_mem_iff.mp heT).2] at he; exact hsurv he
        have hz_le : |H.componentZ ρ i (insert i e)| ≤ η := by
          have h1 := abs_sub_le_iff.mp (hbell_ok (insert i e) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ heT)))
          have hsq : |H.componentZ ρ i (insert i e)| ^ 2 ≤ η ^ 2 := by rw [sq_abs]; linarith [not_lt.mp hnot_big]
          nlinarith [abs_nonneg (H.componentZ ρ i (insert i e))]
        rw [poolPairsStage2Pos_fail_omitted hn1 H i hi Ssing Strip (Finset.filter_subset _ _)
          sShots Tcap ρ hnotS hnot_trip hz_le]
        exact mul_nonneg zero_le_two (Real.exp_pos _).le
  calc ∑ T ∈ allSupps, _ ≤ ∑ _T ∈ allSupps, (2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2)) := Finset.sum_le_sum hper
    _ = (allSupps.card : ℝ) * (2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Explicit `Table3Schedule` lift of `pool_pairs_fixed_index` (`B = 2`). -/
theorem row2FixedIndexSched_exists {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ (N : ℕ) (S : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 2),
      (N : ℝ) ≤ 2500 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) ∧
      S.Bounded N (2 * (2 * n) ^ 3 + 1) (32 * (2 * n) ^ 3 * (N + 1)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) ≥ 1 - ξ := by
  have hn1 : 1 ≤ n := by omega
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n_ge4 : (4 : ℝ) ≤ 2 * (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  let allSupps : Finset (Finset (Fin (2 * n))) :=
    singletonsAt n i ∪ (triplesAt n i).image (insert i)
  have hallSupps_nat : allSupps.card ≤ 2 * (2 * n) ^ 3 := by
    have h1 : allSupps.card ≤ (singletonsAt n i).card + (triplesAt n i).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    have hs := card_singletonsAt_le n i
    have ht := card_triplesAt_le n i
    have hpow : 2 * n ≤ (2 * n) ^ 3 := by
      calc 2 * n = (2 * n) * 1 := by ring
        _ ≤ (2 * n) * (2 * n) ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 (2 * n) (by omega))
        _ = (2 * n) ^ 3 := by ring
    omega
  have hallSupps_card : (allSupps.card : ℝ) ≤ 2 * (2 * (n : ℝ)) ^ 3 := by exact_mod_cast hallSupps_nat
  have hlog_all : Real.log (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ) ≤ 7 * paperLog ((n : ℝ) / ξ) := by
    have hnd : (2 : ℝ) ≤ (n : ℝ) / ξ := by rw [le_div_iff₀ hξ0]; nlinarith
    have hpow : 4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ ≤ ((n : ℝ) / ξ) ^ 10 := by
      have h64 : (64 : ℝ) ≤ ((n : ℝ) / ξ) ^ 6 :=
        (by norm_num : (64 : ℝ) = 2 ^ 6).le.trans (pow_le_pow_left₀ (by norm_num) hnd 6)
      have h3 : (n : ℝ) ^ 3 / ξ ≤ ((n : ℝ) / ξ) ^ 4 := by
        rw [div_pow]
        have h1 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by nlinarith [sq_nonneg (n : ℝ)]
        have h2 : ξ ^ 4 ≤ ξ := by
          have hξ3 : ξ ^ 3 ≤ 1 := pow_le_one₀ hξ0.le hξ1.le
          nlinarith
        exact (div_le_div_of_nonneg_right h1 hξ0.le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h2)
      calc 4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ = 64 * ((n : ℝ) ^ 3 / ξ) := by ring
        _ ≤ ((n : ℝ) / ξ) ^ 6 * ((n : ℝ) / ξ) ^ 4 := mul_le_mul h64 h3 (by positivity) (by positivity)
        _ = ((n : ℝ) / ξ) ^ 10 := by ring
    have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
    calc Real.log (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ)
        ≤ Real.log (((n : ℝ) / ξ) ^ 10) := Real.log_le_log (by positivity) hpow
      _ = 10 * Real.log ((n : ℝ) / ξ) := Real.log_pow _ 10
      _ ≤ 10 * (paperLog ((n : ℝ) / ξ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left log_le_paperLog_mul_log_two (by norm_num)
      _ ≤ 7 * paperLog ((n : ℝ) / ξ) := by nlinarith [paperLog_pos ((n : ℝ) / ξ)]
  let mBell : ℕ := Nat.ceil (32 * η ^ (-4 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)))
  let sShots : ℕ := Nat.ceil (2 * η ^ (-2 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)))
  let singCap : ℕ := Nat.floor (4 / η ^ 2)
  let Tcap : ℕ := Nat.ceil ((48 / η ^ 2) * ((sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1))
  let Ntot : ℕ := 2 * mBell + singCap * sShots + Tcap
  let eAll : Fin allSupps.card ≃ allSupps := (Fintype.equivFinOfCardEq (Fintype.card_coe allSupps)).symm
  let Lbell : Fin allSupps.card → Finset (Fin (2 * n)) := fun r => (eAll r).1
  let Sbell : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 2 :=
    Table3Schedule.schedMap
      (fun outcomes T =>
        if hT : T ∈ allSupps then
          let r := eAll.symm ⟨T, hT⟩
          (mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell r (outcomes t)
        else 0)
      (8 * (2 * n) ^ 3 * (mBell + 1))
      (Table3Schedule.schedSeqBellSteps H i hi Lbell mBell)
  let Sstage2 (bEst : Finset (Fin (2 * n)) → ℝ) : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 2 :=
    let Ssing := (singletonsAt n i).filter (fun T => η ^ 2 / 2 < bEst T)
    let Strip := (triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e))
    let pick := pickHeavyMatching hn1 Strip
    if _hcap : Ssing.card ≤ singCap ∧
        ∀ e ∈ Strip, sShots ≤ (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card then
      poolPairsStage2PosSched hn1 H i hi Ssing Strip (Finset.filter_subset _ _) sShots Tcap
    else
      .halt (fun _ => 0) 0
  let Sfull : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 2 :=
    Table3Schedule.schedBind Sbell Sstage2
  have hη_le1 : η ≤ 1 := hη1.le
  have hpl_ge1 : 1 ≤ paperLog ((n : ℝ) / ξ) := paperLog_ge_one _
  have hη2_eq : η ^ (-2 : ℤ) = 1 / η ^ 2 := by rw [_root_.zpow_neg, zpow_ofNat, one_div]
  have hη4_eq : η ^ (-4 : ℤ) = 1 / η ^ 4 := by rw [_root_.zpow_neg, zpow_ofNat, one_div]
  have hη4_ge1 : 1 ≤ η ^ (-4 : ℤ) := by
    rw [hη4_eq, one_le_div (pow_pos hη0 4)]; exact pow_le_one₀ hη0.le hη_le1
  have hη2_ge1 : 1 ≤ η ^ (-2 : ℤ) := by
    rw [hη2_eq, one_le_div (pow_pos hη0 2)]; exact pow_le_one₀ hη0.le hη_le1
  have hmBell_le : (mBell : ℝ) ≤ 225 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 32 * η ^ (-4 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)) by
      have := paperLog_pos ((n : ℝ) / ξ); positivity)
    have h1 : 1 ≤ η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by nlinarith
    linarith
  have hsShots_le : (sShots : ℝ) ≤ 15 * η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * η ^ (-2 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)) by
      have := paperLog_pos ((n : ℝ) / ξ); positivity)
    have h1 : 1 ≤ η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ) := by nlinarith
    linarith
  have hsing_le : (singCap : ℝ) ≤ 4 * η ^ (-2 : ℤ) := by
    rw [hη2_eq, mul_one_div]; exact Nat.floor_le (by positivity)
  have hlog2n : 3 * Real.log (2 * (n : ℝ)) + 1 ≤ 6 * paperLog ((n : ℝ) / ξ) := by
    have h2n_le : 2 * (n : ℝ) ≤ ((n : ℝ) / ξ) ^ 2 := by
      have hnd : (2 : ℝ) ≤ (n : ℝ) / ξ := by rw [le_div_iff₀ hξ0]; linarith
      have hn_le : (n : ℝ) ≤ (n : ℝ) / ξ := by rw [le_div_iff₀ hξ0]; nlinarith
      nlinarith
    have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
    calc 3 * Real.log (2 * (n : ℝ)) + 1
        ≤ 3 * Real.log (((n : ℝ) / ξ) ^ 2) + 1 := by linarith [Real.log_le_log (by positivity) h2n_le]
      _ = 6 * Real.log ((n : ℝ) / ξ) + 1 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 6 * (paperLog ((n : ℝ) / ξ) * Real.log 2) + 1 := by
          linarith [log_le_paperLog_mul_log_two (x := (n : ℝ) / ξ)]
      _ ≤ 6 * paperLog ((n : ℝ) / ξ) := by nlinarith
  have hTcap_le : (Tcap : ℝ) ≤ 1000 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ (48 / η ^ 2) * ((sShots : ℝ) * Real.log 2 +
        3 * Real.log (2 * (n : ℝ)) + 1) by
      have : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
      have : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
      positivity)
    have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
    have hinside : (sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1 ≤
        17 * η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ) := by
      have h6 : 6 * paperLog ((n : ℝ) / ξ) ≤ 6 * η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ) := by
        nlinarith [paperLog_pos ((n : ℝ) / ξ)]
      have hprod : (sShots : ℝ) * Real.log 2 ≤ 15 * η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ) * (7 / 10) :=
        mul_le_mul hsShots_le hln2 (Real.log_pos one_lt_two).le (by have := paperLog_pos ((n : ℝ) / ξ); positivity)
      linarith
    have hmul : (48 / η ^ 2) * ((sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1) ≤
        48 * 17 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
      have hsq : (48 / η ^ 2) * (17 * η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ)) =
          48 * 17 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
        rw [hη2_eq, hη4_eq]; field_simp [hη0.ne']
      exact (mul_le_mul_of_nonneg_left hinside (by positivity)).trans (le_of_eq hsq)
    have h1 : 1 ≤ η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by nlinarith
    linarith
  have hNtot_le : (Ntot : ℝ) ≤ 2500 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
    dsimp [Ntot]; push_cast
    have hprod_sing : (singCap : ℝ) * (sShots : ℝ) ≤ 60 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
      have hmul := mul_le_mul hsing_le hsShots_le (Nat.cast_nonneg _) (by positivity)
      have heq : 4 * η ^ (-2 : ℤ) * (15 * η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ)) =
          60 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
        rw [hη2_eq, hη4_eq]; field_simp [hη0.ne']; ring
      linarith
    linarith
  have hsShots_pos : 0 < sShots := Nat.ceil_pos.mpr (by have := paperLog_pos ((n : ℝ) / ξ); positivity)
  have hBfull : Sfull.Bounded Ntot (2 * (2 * n) ^ 3 + 1) (32 * (2 * n) ^ 3 * (Ntot + 1)) := by
    have hBbell : Sbell.Bounded (2 * mBell) (2 * (2 * n) ^ 3 + 1) (8 * (2 * n) ^ 3 * (mBell + 1)) := by
      have hseq := (Table3Schedule.schedSeqBellSteps_bounded H i hi Lbell mBell).mono
        le_rfl (by omega : allSupps.card ≤ 2 * (2 * n) ^ 3 + 1) le_rfl
      simpa using Table3Schedule.schedMap_bounded _ (8 * (2 * n) ^ 3 * (mBell + 1)) hseq
    have hBstage2 : ∀ bEst, (Sstage2 bEst).Bounded (singCap * sShots + Tcap)
        (2 * (2 * n) ^ 3 + 1)
        (singCap * (8 * (sShots + 1)) + (8 * (2 * n) ^ 3 * (Tcap + 1) + 8 * (2 * n) ^ 3)) := by
      intro bEst; dsimp only [Sstage2]
      split_ifs with hcap
      · exact (poolPairsStage2PosSched_bounded hn1 H i hi _ _ _ sShots Tcap).mono
          (Nat.add_le_add_right (Nat.mul_le_mul_right sShots hcap.1) Tcap)
          (by omega)
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcap.1) _)
      · exact Nat.zero_le _
    refine (Table3Schedule.schedBind_bounded hBbell hBstage2).mono (by dsimp [Ntot]; omega) (by simp) ?_
    have hsing_post : singCap * (8 * (sShots + 1)) ≤ 16 * (2 * n) ^ 3 * (singCap * sShots) := by
      have h1 : sShots + 1 ≤ 2 * sShots := by omega
      have h2 : 1 ≤ (2 * n) ^ 3 := Nat.one_le_pow 3 (2 * n) (by omega)
      calc singCap * (8 * (sShots + 1)) ≤ singCap * (8 * (2 * sShots)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 8 h1)
        _ = 16 * (singCap * sShots) := by ring
        _ ≤ 16 * (2 * n) ^ 3 * (singCap * sShots) := by
            have := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right (singCap * sShots) h2)
            simpa [mul_assoc] using this
    have h8m : 8 * (2 * n) ^ 3 * (mBell + 1) ≤ 8 * (2 * n) ^ 3 * (2 * mBell + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hcomb : 8 * (2 * n) ^ 3 * (2 * mBell + 1) +
        (16 * (2 * n) ^ 3 * (singCap * sShots) + (8 * (2 * n) ^ 3 * (Tcap + 1) + 8 * (2 * n) ^ 3)) ≤
        32 * (2 * n) ^ 3 * (2 * mBell + singCap * sShots + Tcap + 1) := by
      set B3 := (2 * n) ^ 3
      calc 8 * B3 * (2 * mBell + 1) + (16 * B3 * (singCap * sShots) + (8 * B3 * (Tcap + 1) + 8 * B3))
          = B3 * (16 * mBell + 16 * (singCap * sShots) + 8 * Tcap + 24) := by ring
        _ ≤ B3 * (32 * (2 * mBell + singCap * sShots + Tcap + 1)) := Nat.mul_le_mul_left B3 (by omega)
        _ = 32 * B3 * (2 * mBell + singCap * sShots + Tcap + 1) := by ring
    dsimp only [Ntot]; omega
  refine ⟨Ntot, Sfull, hNtot_le, hBfull, ?_⟩
  intro ρ
  rw [ge_iff_le]
  let Pbell := Sbell.toIdeal
  let Pstage2 := fun bEst => (Sstage2 bEst).toIdeal
  have hSfull_eq : Sfull.toIdeal = protocolBind Pbell Pstage2 := Table3Schedule.schedBind_toIdeal Sbell Sstage2
  rw [probEvent_protocol_eq hSfull_eq _ (fun est : Finset (Fin (2 * n)) → ℝ =>
      ∀ T : Finset (Fin (2 * n)),
        (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
        |est T - H.componentZ ρ i T| ≤ η)]
  let badFinal : (Finset (Fin (2 * n)) → ℝ) → Prop := fun est =>
    ∃ T ∈ allSupps, η < |est T - H.componentZ ρ i T|
  have hcompl : 1 - probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolBind Pbell Pstage2)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∀ T : Finset (Fin (2 * n)),
        (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
        |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolBind Pbell Pstage2)
        (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) := by
    rw [← probEvent_compl]; congr 1; funext t; apply propext
    simp only [badFinal, allSupps, Finset.mem_union, Finset.mem_image, not_forall, not_le]
    exact exists_congr fun T => ⟨fun ⟨h1, h2⟩ => ⟨by rcases h1 with hS | ⟨e, he, rfl⟩; exact Or.inl hS; exact Or.inr ⟨e, he, rfl⟩, h2⟩,
      fun ⟨h1, h2⟩ => ⟨by rcases h1 with hS | ⟨e, he, rfl⟩; exact Or.inl hS; exact Or.inr ⟨e, he, rfl⟩, h2⟩⟩
  suffices hbad : probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolBind Pbell Pstage2)
      (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ by linarith
  let badBell : (Finset (Fin (2 * n)) → ℝ) → Prop := fun bEst =>
    ∃ T ∈ allSupps, η ^ 2 / 4 < |bEst T - (H.componentZ ρ i T) ^ 2|
  have hPbell_eq : Pbell = protocolMap
      (fun outcomes T =>
        if hT : T ∈ allSupps then
          let r := eAll.symm ⟨T, hT⟩
          (mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell r (outcomes t)
        else 0)
      (protocolSeqSteps (B := 2) 2 le_rfl (T := mBell)
        (fun _ => Fintype.card ((H.ι × H.ι) × (Fin allSupps.card → Bool)))
        (fun _ => card_shiftedBell_pos H i hi)
        (fun _ => shiftedBellPOVM H i hi Lbell)) := by
    dsimp only [Pbell, Sbell]
    rw [Table3Schedule.schedMap_toIdeal, Table3Schedule.schedSeqBellSteps_toIdeal]
  have hBell_fail : probEvent (AdaptiveBatchProtocol.transcriptLaw Pbell (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => badBell (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 2 := by
    refine (probEvent_biUnion_le _ allSupps _).trans ?_
    have hper : ∀ T ∈ allSupps,
        probEvent (AdaptiveBatchProtocol.transcriptLaw Pbell (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => η ^ 2 / 4 < |(AdaptiveBatchProtocol.transcriptOut t) T - (H.componentZ ρ i T) ^ 2|) ≤
          ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3)) := by
      intro T hT
      rw [probEvent_protocol_eq hPbell_eq _ (fun bEst : Finset (Fin (2 * n)) → ℝ =>
          η ^ 2 / 4 < |bEst T - (H.componentZ ρ i T) ^ 2|),
        probEvent_protocolMap (E := fun bEst : Finset (Fin (2 * n)) → ℝ =>
          η ^ 2 / 4 < |bEst T - (H.componentZ ρ i T) ^ 2|),
        probEvent_protocolSeqSteps (E := fun outcomes : Fin mBell → Fin (Fintype.card ((H.ι × H.ι) × (Fin allSupps.card → Bool))) =>
          η ^ 2 / 4 < |(if hT' : T ∈ allSupps then
              (mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell (eAll.symm ⟨T, hT'⟩) (outcomes t)
            else 0) - (H.componentZ ρ i T) ^ 2|)]
      let r := eAll.symm ⟨T, hT⟩
      have hLr : Lbell r = T := by simp [Lbell, r]
      have hmBell_pos : 0 < mBell := Nat.ceil_pos.mpr (by have := paperLog_pos ((n : ℝ) / ξ); positivity)
      have hmono : probEvent (probProdPi (fun _ : Fin mBell => (shiftedBellPOVM H i hi Lbell).measure (ρ ⊗ᴹ^ 2)))
          (fun outcomes => η ^ 2 / 4 <
            |(if hT' : T ∈ allSupps then
                (mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell (eAll.symm ⟨T, hT'⟩) (outcomes t)
              else 0) - (H.componentZ ρ i T) ^ 2|) ≤
          probEvent (probProdPi (fun _ : Fin mBell => (shiftedBellPOVM H i hi Lbell).measure (ρ ⊗ᴹ^ 2)))
            (fun outcomes => η ^ 2 / 4 ≤
              |(mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell r (outcomes t) -
                (H.componentZ ρ i (Lbell r)) ^ 2|) := by
        apply probEvent_mono; intro outcomes h
        simp only [hT, ↓reduceDIte] at h; rw [hLr]; exact h.le
      refine hmono.trans ?_
      have hh := hoeffding_subset_avg
        (fun _ : Fin mBell => (shiftedBellPOVM H i hi Lbell).measure (ρ ⊗ᴹ^ 2))
        (fun _ y => shiftedBellSample H i Lbell r y)
        Finset.univ (by simpa using hmBell_pos)
        (fun _ _ y => shiftedBellSample_bounds H i Lbell r y)
        (fun _ _ => shiftedBellPOVM_expect H i hi Lbell r ρ)
        (τ := η ^ 2 / 4) (by positivity)
      simp only [Finset.card_univ, Fintype.card_fin] at hh
      refine hh.trans ?_
      have hmBell_ge : 32 * η ^ (-4 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)) ≤ (mBell : ℝ) := Nat.le_ceil _
      have hexp_arg : -((mBell : ℝ) * (η ^ 2 / 4) ^ 2 / 2) ≤
          -Real.log (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ) := by
        have h1 : 7 * paperLog ((n : ℝ) / ξ) ≤ (mBell : ℝ) * (η ^ 2 / 4) ^ 2 / 2 := by
          have hmul := mul_le_mul_of_nonneg_right hmBell_ge (show 0 ≤ (η ^ 2 / 4) ^ 2 / 2 by positivity)
          have hsimp : 32 * η ^ (-4 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)) * ((η ^ 2 / 4) ^ 2 / 2) =
              7 * paperLog ((n : ℝ) / ξ) := by rw [hη4_eq]; field_simp [hη0.ne']; ring
          linarith
        linarith
      calc 2 * Real.exp (-(mBell : ℝ) * (η ^ 2 / 4) ^ 2 / 2)
          ≤ 2 * Real.exp (-Real.log (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
        _ = 2 * (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3)) := by field_simp [hξ0.ne', hn_pos.ne']; ring
    calc ∑ T ∈ allSupps, _ ≤ ∑ _T ∈ allSupps, ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3)) := Finset.sum_le_sum hper
      _ = (allSupps.card : ℝ) * (ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (2 * (n : ℝ)) ^ 3) * (ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3))) :=
          mul_le_mul_of_nonneg_right hallSupps_card (by positivity)
      _ = ξ / 2 := by field_simp [hn_pos.ne']
  have hStage2_fail : ∀ bEst, ¬ badBell bEst →
      probEvent (AdaptiveBatchProtocol.transcriptLaw (Pstage2 bEst) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 2 := by
    intro bEst hgood
    have hbell_ok : ∀ T ∈ allSupps, |bEst T - (H.componentZ ρ i T) ^ 2| ≤ η ^ 2 / 4 := by
      intro T hT; by_contra hlt; push Not at hlt; exact hgood ⟨T, hT, hlt⟩
    let Ssing := (singletonsAt n i).filter (fun T => η ^ 2 / 2 < bEst T)
    let Strip := (triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e))
    let pick := pickHeavyMatching hn1 Strip
    have hsing_large : ∀ T ∈ Ssing, η ^ 2 / 4 < (H.componentZ ρ i T) ^ 2 := fun T hT => by
      have h1 := Finset.mem_filter.mp hT
      have h2 := abs_sub_le_iff.mp (hbell_ok T (Finset.mem_union_left _ h1.1))
      linarith only [h1.2, h2.1]
    have htrip_large : ∀ e ∈ Strip, η ^ 2 / 4 < (H.componentZ ρ i (insert i e)) ^ 2 := fun e he => by
      have h1 := Finset.mem_filter.mp he
      have h2 := abs_sub_le_iff.mp (hbell_ok (insert i e)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1.1)))
      linarith only [h1.2, h2.1]
    have hsing_cap : Ssing.card ≤ singCap := by
      have hanti : ∀ T₁ ∈ Ssing, ∀ T₂ ∈ Ssing, T₁ ≠ T₂ →
          majoranaWord n T₁ * majoranaWord n T₂ = -(majoranaWord n T₂ * majoranaWord n T₁) := by
        intro T₁ h1 T₂ h2 hne
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨j₁, hj₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨j₂, hj₂, rfl⟩
        have hne_i1 : j₁ ≠ i := (Finset.mem_erase.mp hj₁).1
        have hne_j : j₁ ≠ j₂ := fun h => hne (by rw [h])
        have hinter : ({i, j₁} ∩ {i, j₂} : Finset (Fin (2 * n))) = {i} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h1 | h1, h2 | h2⟩
            · exact h1
            · exact h1
            · exact h2
            · exact False.elim (hne_j (h1.symm.trans h2))
          · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
        refine majoranaWord_even_anticomm (Or.inl ?_) ?_
        · rw [Finset.card_pair hne_i1.symm]; exact ⟨1, rfl⟩
        · rw [hinter, Finset.card_singleton]; exact ⟨0, rfl⟩
      have hsum := H.componentZ_anticomm_sum_sq_le_one ρ i Ssing hanti
      have hlow : (Ssing.card : ℝ) * (η ^ 2 / 4) ≤ ∑ T ∈ Ssing, (H.componentZ ρ i T) ^ 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun T hT => (hsing_large T hT).le
      exact Nat.le_floor (by rw [le_div_iff₀ (pow_pos hη0 2)]; linarith only [hlow, hsum])
    have htrip_cov : ∀ e ∈ Strip, sShots ≤
        (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card := by
      refine halving_schedule_coverage Strip pick (α_frac := η ^ 2 / 24)
        (by positivity) (fun w => pickHeavyMatching_subset hn1 Strip w) ?_ Tcap sShots ?_
      · intro w hw
        have hlem := (lem_triple hn1 i Strip
          (fun e he => triplesAt_mem_iff.mp (Finset.mem_filter.mp he).1)
          (fun _ => 1) (fun _ _ => Or.inl rfl) w hw).2 H ρ
        have hlow : (η ^ 2 / 4) * ∑ e ∈ Strip, w e ≤
            ∑ e ∈ Strip, w e * (H.componentZ ρ i (insert i e)) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun e he => ?_
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (htrip_large e he).le (hw e he)
        have hmax_eq : ∑ e ∈ pick w, w e = maxGreedyMatchingWeight hn1 Strip w :=
          pickHeavyMatching_weight_eq hn1 Strip w
        linarith only [hlem, hlow, hmax_eq]
      · have hStrip_card : (Strip.card : ℝ) ≤ (2 * (n : ℝ)) ^ 3 := by
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_triplesAt_le n i)
        have hTge : (48 / η ^ 2) * ((sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1) ≤ (Tcap : ℝ) :=
          Nat.le_ceil _
        have h1 : (sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1 ≤
            (Tcap : ℝ) * (η ^ 2 / 24) / 2 := by
          have hmul := mul_le_mul_of_nonneg_right hTge
            (show (0 : ℝ) ≤ (η ^ 2 / 24) / 2 by positivity)
          have hsimp : (48 / η ^ 2) * ((sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1) *
              ((η ^ 2 / 24) / 2) = (sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1 := by
            field_simp [hη0.ne']; ring
          linarith only [hmul, hsimp]
        have hpow_eq : (2 * (n : ℝ)) ^ 3 = Real.exp (3 * Real.log (2 * (n : ℝ))) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
            Real.exp_log (pow_pos (mul_pos zero_lt_two hn_pos) 3)]
        have hrhs_eq : (1 / 2 : ℝ) ^ sShots = Real.exp (-((sShots : ℝ) * Real.log 2)) := by
          rw [one_div, inv_pow, ← Real.log_pow, Real.exp_neg, Real.exp_log (pow_pos zero_lt_two sShots)]
        have hexp_lt : (2 * (n : ℝ)) ^ 3 * Real.exp (-(Tcap : ℝ) * (η ^ 2 / 24) / 2) < (1 / 2 : ℝ) ^ sShots := by
          rw [hpow_eq, hrhs_eq, ← Real.exp_add]; exact Real.exp_lt_exp.mpr (by linarith only [h1])
        exact (mul_le_mul_of_nonneg_right hStrip_card (Real.exp_pos _).le).trans_lt hexp_lt
    have hcap_ok : Ssing.card ≤ singCap ∧
        ∀ e ∈ Strip, sShots ≤ (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card :=
      ⟨hsing_cap, htrip_cov⟩
    have hP2_eq : Pstage2 bEst = poolPairsStage2Pos hn1 H i hi Ssing Strip (Finset.filter_subset _ _) sShots Tcap := by
      dsimp only [Pstage2, Sstage2]
      rw [dite_eq_left hcap_ok, poolPairsStage2PosSched_toIdeal]
    rw [probEvent_protocol_eq hP2_eq _ badFinal]
    have hstage2_ub := stage2_fail_allSupps_local hn1 H i hi bEst hη0 hsShots_pos ρ hbell_ok htrip_cov
    have hexp_bound : 2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2) ≤ ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3)) := by
      have hs_ge : 2 * η ^ (-2 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)) ≤ (sShots : ℝ) := Nat.le_ceil _
      have hexp : -(sShots : ℝ) * η ^ 2 / 2 ≤ -Real.log (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ) := by
        have h1 : 7 * paperLog ((n : ℝ) / ξ) ≤ (sShots : ℝ) * η ^ 2 / 2 := by
          have hmul := mul_le_mul_of_nonneg_right hs_ge (div_nonneg (sq_nonneg η) zero_le_two)
          have hsimp : 2 * η ^ (-2 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)) * (η ^ 2 / 2) =
              7 * paperLog ((n : ℝ) / ξ) := by rw [hη2_eq]; field_simp [hη0.ne']
          linarith only [hmul, hsimp]
        linarith only [h1, hlog_all]
      calc 2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2)
          ≤ 2 * Real.exp (-Real.log (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) zero_le_two
        _ = 2 * (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3)) := by field_simp [hξ0.ne', hn_pos.ne']; ring
    calc _ ≤ (allSupps.card : ℝ) * (2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2)) := hstage2_ub
      _ ≤ (2 * (2 * (n : ℝ)) ^ 3) * (ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3))) :=
          mul_le_mul hallSupps_card hexp_bound (mul_nonneg zero_le_two (Real.exp_pos _).le)
            (mul_nonneg zero_le_two (pow_nonneg (mul_nonneg zero_le_two hn_pos.le) 3))
      _ = ξ / 2 := by field_simp [hn_pos.ne']
  have hcomb := probEvent_protocolBind_le Pbell Pstage2 (AdaptiveBatchProtocol.iidSupply ρ)
    badBell badFinal (by positivity) hBell_fail hStage2_fail
  linarith

/-- Explicit `Table3Schedule` lift of `pool_pairs_full_list_ub` (`B = 2`, word error `≤ ε / 2`). -/
theorem row2FullListWordSched_exists {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    ∃ (N : ℕ) (S : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 2),
      (N : ℝ) ≤ 3 * 10 ^ 8 * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) ∧
      S.Bounded N (2 * (2 * n) ^ 3 + 1) (64 * (2 * n) ^ 4 * (N + 1)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
            |(AdaptiveBatchProtocol.transcriptOut t) T -
              gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2) ≥ 1 - δ := by
  intro L s
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hLn : (n : ℝ) ≤ L
  · have hs : s = (n : ℝ) := min_eq_left hLn
    obtain ⟨N, S₁, hN, hB₁, hprob⟩ := randomMatchingSched_ub hn H hlam hε hL hδ0 hδ1
    refine ⟨N, Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2) S₁, ?_,
      (Table3Schedule.schedLiftBatch_bounded (by omega) hB₁).mono le_rfl (by omega)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))), fun ρ => ?_⟩
    · rw [hs]
      have hpl := paperLog_pos ((n : ℝ) / δ)
      have hnn : 0 ≤ (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hpl.le
      linarith [hN,
        show 256 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) =
          256 * ((n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ)) by ring,
        show 3 * (10 : ℝ) ^ 8 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) =
          300000000 * ((n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ)) by ring]
    · rw [probEvent_protocol_eq (Table3Schedule.schedLiftBatch_toIdeal (by omega) S₁) _
          (fun est : Finset (Fin (2 * n)) → ℝ =>
            ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
              |est T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2),
        probEvent_protocolLiftBatch (E := fun est : Finset (Fin (2 * n)) → ℝ =>
          ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
            |est T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2)]
      exact hprob ρ
  · push Not at hLn
    have hs : s = L := min_eq_right hLn.le
    have hn_pos : (0 : ℝ) < n := by positivity
    have hchoice : ∀ i : Fin (2 * n),
        ∃ (Ni : ℕ) (Si : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 2),
          (Ni : ℝ) ≤ (if 0 < H.commonWeight i ∧ H.poolTol ε i < 1 then
            2500 * (H.poolTol ε i) ^ (-4 : ℤ) * paperLog ((n : ℝ) / H.poolFail δ i) else 0) ∧
          Si.Bounded Ni (2 * (2 * n) ^ 3 + 1) (32 * (2 * n) ^ 3 * (Ni + 1)) ∧
          ∀ ρ : MState (QubitVec n),
            probEvent (Si.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => ∀ T : Finset (Fin (2 * n)),
                (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
                |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤
                  if 0 < H.commonWeight i then H.poolTol ε i else 0) ≥
              1 - H.poolFail δ i := by
      intro i
      by_cases hact : 0 < H.commonWeight i ∧ H.poolTol ε i < 1
      · have hξ0 : 0 < H.poolFail δ i := by
          unfold FermionicObjective.poolFail; have := H.commonWeight_nonneg i; positivity
        have hξ1 : H.poolFail δ i < 1 := by
          unfold FermionicObjective.poolFail
          have hu_le := H.commonWeight_le_lambdaH i
          have h1 : δ / (4 * (n : ℝ)) ≤ δ / 8 := div_le_div_of_nonneg_left hδ0.le (by norm_num) (by linarith)
          have h2 : δ * H.commonWeight i / (8 * H.lambdaH) ≤ δ / 8 := by
            calc δ * H.commonWeight i / (8 * H.lambdaH) ≤ δ * H.lambdaH / (8 * H.lambdaH) := by gcongr
              _ = δ / 8 := by field_simp [hlam.ne']
          linarith
        have hη0 : 0 < H.poolTol ε i := by unfold FermionicObjective.poolTol; exact div_pos hε (by linarith [hact.1])
        obtain ⟨Ni, Si, hNi, hBi, hprob⟩ := row2FixedIndexSched_exists hn H i hact.1 hη0 hact.2 hξ0 hξ1
        refine ⟨Ni, Si, by simp only [hact, and_self, ↓reduceIte]; exact hNi, hBi, fun ρ => ?_⟩
        simpa [hact.1] using hprob ρ
      · refine ⟨0, .halt (fun _ => 0) 0, by simp [hact], Nat.zero_le _, fun ρ => ?_⟩
        have hξ0 : 0 ≤ H.poolFail δ i := by
          unfold FermionicObjective.poolFail; have := H.commonWeight_nonneg i; positivity
        have hdet : ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(0 : ℝ) - H.componentZ ρ i T| ≤ if 0 < H.commonWeight i then H.poolTol ε i else 0 := by
          intro T _
          by_cases hui : 0 < H.commonWeight i
          · simp only [hui, ↓reduceIte, zero_sub, abs_neg]
            have hge1 : 1 ≤ H.poolTol ε i := by by_contra hlt; push Not at hlt; exact hact ⟨hui, hlt⟩
            have hz_le1 : |H.componentZ ρ i T| ≤ 1 := by
              have h1 := H.componentZ_anticomm_sum_sq_le_one ρ i {T} (fun _ h1 _ h2 hne =>
                False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
              simp only [Finset.sum_singleton] at h1
              have hsq : |H.componentZ ρ i T| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
              nlinarith [abs_nonneg (H.componentZ ρ i T)]
            exact hz_le1.trans hge1
          · have hu0 : H.commonWeight i = 0 := le_antisymm (not_lt.mp hui) (H.commonWeight_nonneg i)
            simp [FermionicObjective.componentZ, hu0]
        rw [ge_iff_le,
          probEvent_protocol_eq (show (Table3Schedule.halt (H := H) (B := 2)
              (fun _ : Finset (Fin (2 * n)) => (0 : ℝ)) 0).toIdeal =
              AdaptiveBatchProtocol.halt (fun _ : Finset (Fin (2 * n)) => (0 : ℝ)) from rfl) _
            (fun est : Finset (Fin (2 * n)) → ℝ =>
              ∀ T : Finset (Fin (2 * n)), (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
                |est T - H.componentZ ρ i T| ≤ if 0 < H.commonWeight i then H.poolTol ε i else 0),
          probEvent_halt (E := fun est : Finset (Fin (2 * n)) → ℝ =>
            ∀ T : Finset (Fin (2 * n)), (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
              |est T - H.componentZ ρ i T| ≤ if 0 < H.commonWeight i then H.poolTol ε i else 0),
          ite_eq_left hdet]
        linarith
    choose Ni Si hNi hBi hprob_i using hchoice
    let Scomb : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 2 :=
      Table3Schedule.schedMap (fun zEst T => ∑ i ∈ T, H.commonWeight i * zEst i T)
        (16 * (2 * n) ^ 4) (Table3Schedule.schedSeqFin Si)
    refine ⟨∑ i : Fin (2 * n), Ni i, Scomb, ?_, ?_,
      assembleWordSchedules_prob_ge hn H hlam hε hδ0 Si hprob_i (16 * (2 * n) ^ 4)⟩
    · rw [hs, Nat.cast_sum]
      have hlog_xi : ∀ i : Fin (2 * n), paperLog ((n : ℝ) / H.poolFail δ i) ≤ 5 * paperLog ((n : ℝ) / δ) := by
        intro i
        have hξ_ge : δ / (4 * (n : ℝ)) ≤ H.poolFail δ i := by
          unfold FermionicObjective.poolFail
          have : 0 ≤ δ * H.commonWeight i / (8 * H.lambdaH) := by have := H.commonWeight_nonneg i; positivity
          linarith
        have hdiv_le : (n : ℝ) / H.poolFail δ i ≤ 4 * (n : ℝ) ^ 2 / δ := by
          have h1 := div_le_div_of_nonneg_left hn_pos.le (by positivity) hξ_ge
          have heq : (n : ℝ) / (δ / (4 * (n : ℝ))) = 4 * (n : ℝ) ^ 2 / δ := by field_simp [hδ0.ne', hn_pos.ne']
          linarith
        have hnd : (2 : ℝ) ≤ (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
        have hpow5 : 4 * (n : ℝ) ^ 2 / δ ≤ ((n : ℝ) / δ) ^ 5 := by
          have h4 : (4 : ℝ) ≤ ((n : ℝ) / δ) ^ 3 :=
            (by norm_num : (4 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hnd 3)
          have h2 : (n : ℝ) ^ 2 / δ ≤ ((n : ℝ) / δ) ^ 2 := by
            rw [div_pow]; apply div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hδ0); nlinarith
          calc 4 * (n : ℝ) ^ 2 / δ = 4 * ((n : ℝ) ^ 2 / δ) := by ring
            _ ≤ ((n : ℝ) / δ) ^ 3 * ((n : ℝ) / δ) ^ 2 := mul_le_mul h4 h2 (by positivity) (by positivity)
            _ = ((n : ℝ) / δ) ^ 5 := by ring
        have hpl_mono := paperLog_mono (by
          have : 0 < H.poolFail δ i := lt_of_lt_of_le (by positivity) hξ_ge
          exact div_pos hn_pos this) (hdiv_le.trans hpow5)
        have hpl_pow : paperLog (((n : ℝ) / δ) ^ 5) ≤ 5 * paperLog ((n : ℝ) / δ) := by
          unfold paperLog
          refine max_le (by linarith [le_max_left 1 (Real.logb 2 ((n : ℝ) / δ))]) ?_
          rw [Real.logb_pow]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
        exact hpl_mono.trans hpl_pow
      have hterm : ∀ i : Fin (2 * n), (Ni i : ℝ) ≤
          2500 * 5 * 4096 * (H.commonWeight i / ε) ^ 4 * paperLog ((n : ℝ) / δ) := by
        intro i; refine (hNi i).trans ?_
        by_cases hact : 0 < H.commonWeight i ∧ H.poolTol ε i < 1
        · simp only [hact, and_self, ↓reduceIte]
          have hη4 : (H.poolTol ε i) ^ (-4 : ℤ) = 4096 * (H.commonWeight i / ε) ^ 4 := by
            unfold FermionicObjective.poolTol; rw [_root_.zpow_neg, zpow_ofNat, div_pow, inv_div]
            field_simp [hε.ne']; ring
          rw [hη4]
          have hmul := mul_le_mul_of_nonneg_left (hlog_xi i)
            (show 0 ≤ 2500 * (4096 * (H.commonWeight i / ε) ^ 4) by positivity)
          linarith
        · simp only [hact, ↓reduceIte]; have := paperLog_pos ((n : ℝ) / δ); positivity
      have hsum_u4 : ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 4 ≤ 4 * L ^ 4 := by
        have hper : ∀ i : Fin (2 * n), (H.commonWeight i / ε) ^ 4 ≤ L ^ 2 * (H.commonWeight i / ε) ^ 2 := by
          intro i
          have hle : H.commonWeight i / ε ≤ L := div_le_div_of_nonneg_right (H.commonWeight_le_lambdaH i) hε.le
          have hsq : (H.commonWeight i / ε) ^ 2 ≤ L ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (H.commonWeight_nonneg i) hε.le) hle 2
          calc (H.commonWeight i / ε) ^ 4 = (H.commonWeight i / ε) ^ 2 * (H.commonWeight i / ε) ^ 2 := by ring
            _ ≤ L ^ 2 * (H.commonWeight i / ε) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        have hsum2 : ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 ≤ 4 * L ^ 2 := by
          simp_rw [div_pow, ← Finset.sum_div]
          calc (∑ i : Fin (2 * n), (H.commonWeight i) ^ 2) / ε ^ 2 ≤ (4 * H.lambdaH ^ 2) / ε ^ 2 :=
                div_le_div_of_nonneg_right H.sum_commonWeight_sq_le (sq_nonneg ε)
            _ = 4 * L ^ 2 := by dsimp [L]; rw [div_pow]; ring
        calc ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 4
            ≤ ∑ i : Fin (2 * n), L ^ 2 * (H.commonWeight i / ε) ^ 2 := Finset.sum_le_sum fun i _ => hper i
          _ = L ^ 2 * ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 := (Finset.mul_sum _ _ _).symm
          _ ≤ L ^ 2 * (4 * L ^ 2) := mul_le_mul_of_nonneg_left hsum2 (sq_nonneg L)
          _ = 4 * L ^ 4 := by ring
      have hpl_nn : 0 ≤ paperLog ((n : ℝ) / δ) := (paperLog_pos _).le
      calc ∑ i : Fin (2 * n), (Ni i : ℝ)
          ≤ ∑ i : Fin (2 * n), 2500 * 5 * 4096 * (H.commonWeight i / ε) ^ 4 * paperLog ((n : ℝ) / δ) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = 2500 * 5 * 4096 * paperLog ((n : ℝ) / δ) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 4 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 2500 * 5 * 4096 * paperLog ((n : ℝ) / δ) * (4 * L ^ 4) :=
            mul_le_mul_of_nonneg_left hsum_u4 (by positivity)
        _ ≤ 3 * 10 ^ 8 * L ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) := by
            have hnn : 0 ≤ L ^ 4 * paperLog ((n : ℝ) / δ) := by positivity
            linarith [show 2500 * 5 * 4096 * paperLog ((n : ℝ) / δ) * (4 * L ^ 4) =
                204800000 * (L ^ 4 * paperLog ((n : ℝ) / δ)) by ring,
              show 3 * (10 : ℝ) ^ 8 * L ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) =
                300000000 * (L ^ 4 * paperLog ((n : ℝ) / δ)) by ring]
    · refine (Table3Schedule.schedMap_bounded _ (16 * (2 * n) ^ 4)
        (Table3Schedule.schedSeqFin_bounded Si Ni (2 * (2 * n) ^ 3 + 1)
          (fun i => 32 * (2 * n) ^ 3 * (Ni i + 1)) hBi)).mono le_rfl le_rfl ?_
      have hsum_p : ∑ i : Fin (2 * n), 32 * (2 * n) ^ 3 * (Ni i + 1) =
          32 * (2 * n) ^ 3 * (∑ i : Fin (2 * n), Ni i) + 32 * (2 * n) ^ 4 := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
      rw [hsum_p]
      have h34 : (2 * n) ^ 3 ≤ (2 * n) ^ 4 := by
        calc (2 * n) ^ 3 = (2 * n) ^ 3 * 1 := by ring
          _ ≤ (2 * n) ^ 3 * (2 * n) := Nat.mul_le_mul_left _ (by omega)
          _ = (2 * n) ^ 4 := by ring
      have h1 : 32 * (2 * n) ^ 3 * (∑ i : Fin (2 * n), Ni i) ≤
          64 * (2 * n) ^ 4 * (∑ i : Fin (2 * n), Ni i) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h34)
      have h2 : 32 * (2 * n) ^ 4 + 16 * (2 * n) ^ 4 ≤ 64 * (2 * n) ^ 4 := by omega
      calc 32 * (2 * n) ^ 3 * (∑ i : Fin (2 * n), Ni i) + 32 * (2 * n) ^ 4 + 16 * (2 * n) ^ 4
          ≤ 64 * (2 * n) ^ 4 * (∑ i : Fin (2 * n), Ni i) + 64 * (2 * n) ^ 4 := by omega
        _ = 64 * (2 * n) ^ 4 * (∑ i : Fin (2 * n), Ni i + 1) := by ring

/-- **Table 3 Row 2 Compiled Full-List + `ε`-Optimal Selection Protocol (`B = 2`):**
    ONE genuine `CostedBatchProtocol` (ancilla-free Clifford+T + Bell basis + `pBits`-bit dyadic
    & Fisher-Yates draws, peak width `≤ 2n`, `0` oracles, polynomial work) outputting BOTH the
    signed excitation gradient list (`≤ ε / 2`) AND the `ε`-optimal selected candidate on the
    **EXACT SAME transcript distribution** with probability `≥ 1 - δ`, using
    `O(s^2 L^2 paperLog(n / δ))` copies (`s = min(n, L)`). -/
theorem row2FullListCompiled {n : ℕ} (hn : 2 ≤ n)
    {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    let X : ℝ := (n : ℝ) + (Fintype.card H.ι : ℝ) + L + paperLog (1 / δ)
    ∃ (P : CostedBatchProtocol (QubitVec n)
        ((ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc) 2),
      (∀ τ : P.Transcript, (P.transcriptCopies τ : ℝ) ≤
        10 ^ 10 * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ)) ∧
      (∀ τ : P.Transcript, P.transcriptPeakQubits τ ≤ 2 * n) ∧
      (∀ τ : P.Transcript, P.transcriptOracleCalls τ = 0) ∧
      (∀ τ : P.Transcript, (P.transcriptWork τ : ℝ) ≤ 10 ^ 31 * X ^ 9) ∧
      ∀ ρ : MState (QubitVec n),
        1 - δ ≤ probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          (∀ c : ExcitationCandidate n isOcc,
            |(CostedBatchProtocol.transcriptOut τ).1 c - c.grad H ρ| ≤ ε / 2) ∧
          (∀ c : ExcitationCandidate n isOcc,
            |c.grad H ρ| ≤ |((CostedBatchProtocol.transcriptOut τ).2).grad H ρ| + ε)) := by
  intro L s X
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hε2 : 0 < ε / 2 := div_pos hε zero_lt_two
  have hL_eq : H.lambdaH / (ε / 2) = 2 * L := by dsimp [L]; field_simp [hε.ne']
  have hL2 : 1 ≤ H.lambdaH / (ε / 2) := by rw [hL_eq]; linarith
  have hδ2_pos : 0 < δ / 2 := div_pos hδ0 zero_lt_two
  have hδ2_lt1 : δ / 2 < 1 := by linarith
  obtain ⟨N, S, hN_raw, hBS, hIdeal⟩ :=
    row2FullListWordSched_exists hn H hlam hε2 hL2 hδ2_pos hδ2_lt1
  have hs_le : min (n : ℝ) (H.lambdaH / (ε / 2)) ≤ 2 * s := by
    rw [hL_eq]; dsimp only [s]
    rcases le_total (n : ℝ) L with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]; exact (min_le_right _ _).trans le_rfl
  have hpl2 : paperLog ((n : ℝ) / (δ / 2)) ≤ 2 * paperLog ((n : ℝ) / δ) := by
    have heq : (n : ℝ) / (δ / 2) = 2 * ((n : ℝ) / δ) := by field_simp [hδ0.ne']
    rw [heq]
    have hnd1 : (1 : ℝ) ≤ (n : ℝ) / δ := by rw [one_le_div hδ0]; linarith
    have h1 := paperLog_mul_le (by norm_num : (1 : ℝ) ≤ 2) hnd1
    have h2 : paperLog 2 = 1 := by rw [paperLog_eq_logb (by norm_num), Real.logb_self_eq_one (by norm_num)]
    linarith [paperLog_ge_one ((n : ℝ) / δ)]
  have hN_copy : (N : ℝ) ≤ 10 ^ 10 * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) := by
    have hs_nn : 0 ≤ min (n : ℝ) (2 * L) := le_min (Nat.cast_nonneg n) (by positivity)
    have hs_le' : min (n : ℝ) (2 * L) ≤ 2 * s := by rwa [hL_eq] at hs_le
    have hsq_s : (min (n : ℝ) (2 * L)) ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ hs_nn hs_le' 2
    have hpl_nn : 0 ≤ paperLog ((n : ℝ) / δ) := (paperLog_pos _).le
    have hnn : 0 ≤ s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) := by positivity
    rw [hL_eq] at hN_raw
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq_s (by positivity : (0 : ℝ) ≤ 3 * 10 ^ 8)) (sq_nonneg (2 * L)))
      hpl2 (paperLog_pos _).le (by positivity)
    linarith [hN_raw, h1,
      show 3 * (10 : ℝ) ^ 8 * (2 * s) ^ 2 * (2 * L) ^ 2 * (2 * paperLog ((n : ℝ) / δ)) =
        96 * 10 ^ 8 * (s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ)) by ring,
      show (10 : ℝ) ^ 10 * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) =
        100 * 10 ^ 8 * (s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ)) by ring]
  have hN_X5 : (N : ℝ) ≤ (3 * 10 ^ 10) * X ^ 5 := by
    have hn_le_X : (n : ℝ) ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι), paperLog_pos (1 / δ)]
    have hL_le_X : L ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι), paperLog_pos (1 / δ)]
    have hs_le_X : s ≤ X := (min_le_left _ _).trans hn_le_X
    have hpl_X : paperLog ((n : ℝ) / δ) ≤ 3 * X := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
      have h1d : (1 : ℝ) ≤ 1 / δ := by rw [one_le_div hδ0]; exact hδ1.le
      have hmul := paperLog_mul_le hn1 h1d
      rw [show (n : ℝ) * (1 / δ) = (n : ℝ) / δ by ring] at hmul
      have hln := paperLog_le_two_mul hn1
      have hpld : paperLog (1 / δ) ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
      linarith
    have hs_nn : 0 ≤ s := le_min (Nat.cast_nonneg n) (by positivity)
    have h1 : s ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hs_nn hs_le_X 2
    have h2 : L ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hL_le_X 2
    have hprod := mul_le_mul (mul_le_mul h1 h2 (sq_nonneg L) (sq_nonneg X)) hpl_X (paperLog_pos _).le (by positivity)
    linarith [hN_copy, mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 10 ^ 10),
      show (10 : ℝ) ^ 10 * (X ^ 2 * X ^ 2 * (3 * X)) = (3 * 10 ^ 10) * X ^ 5 by ring]
  have hIdeal4 : ∀ ρ, probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
        |(AdaptiveBatchProtocol.transcriptOut t) T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 4) ≥ 1 - δ / 2 := by
    intro ρ; simpa [show (ε / 2) / 2 = ε / 4 by ring] using hIdeal ρ
  obtain ⟨P, hcop, hpk, hor, hwk, hacc⟩ :=
    compileWordScheduleToFullListAndArgmax hn hne H hε hL hδ0 hδ1 (by norm_num : (1 : ℝ) ≤ 3 * 10 ^ 10)
      S hBS hN_X5 le_rfl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) hIdeal4
  refine ⟨P, fun τ => (by exact_mod_cast hcop τ : (P.transcriptCopies τ : ℝ) ≤ (N : ℝ)).trans hN_copy,
    hpk, hor, fun τ => (hwk τ).trans ?_, hacc⟩
  have hX9 : 0 ≤ X ^ 9 := pow_nonneg (by dsimp [X]; have := paperLog_pos (1 / δ); positivity) 9
  linarith [show (10 ^ 9 * (3 * 10 ^ 10 : ℝ) ^ 2) * X ^ 9 = 9 * 10 ^ 29 * X ^ 9 by ring,
    show (10 : ℝ) ^ 31 * X ^ 9 = 100 * 10 ^ 29 * X ^ 9 by ring]

end Row2FullList

/-! ## Section 4: Table 3 Row 1 Single-Copy Full List Schedule & Compiled Protocol (`B = 1`) -/

section Row1FullList

private lemma pairCapOk_triplesAt' {n : ℕ} (i : Fin (2 * n)) :
    pairCapOk (triplesAt n i) (2 * n) := by
  intro u v huv
  unfold pairDegree
  have hcard : ((triplesAt n i).filter (fun e => u ∈ e ∧ v ∈ e)).card ≤
      (Finset.univ : Finset (Fin (2 * n))).card := by
    refine Finset.card_le_card_of_injOn
      (fun e => if h : ((e.erase u).erase v).Nonempty then ((e.erase u).erase v).min' h else i)
      (fun _ _ => Finset.mem_univ _) ?_
    intro e₁ h1 e₂ h2 heq
    rcases Finset.mem_filter.mp h1 with ⟨ht1, hu1, hv1⟩
    rcases Finset.mem_filter.mp h2 with ⟨ht2, hu2, hv2⟩
    have hc1 : ((e₁.erase u).erase v).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv1⟩),
        Finset.card_erase_of_mem hu1, (triplesAt_mem_iff.mp ht1).1]
    have hc2 : ((e₂.erase u).erase v).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv2⟩),
        Finset.card_erase_of_mem hu2, (triplesAt_mem_iff.mp ht2).1]
    rcases Finset.card_eq_one.mp hc1 with ⟨z₁, hz₁⟩
    rcases Finset.card_eq_one.mp hc2 with ⟨z₂, hz₂⟩
    have hne1 : ((e₁.erase u).erase v).Nonempty := by rw [hz₁]; simp
    have hne2 : ((e₂.erase u).erase v).Nonempty := by rw [hz₂]; simp
    simp only [hne1, hne2, ↓reduceDIte] at heq
    have hz1_eq : ((e₁.erase u).erase v).min' hne1 = z₁ :=
      Finset.mem_singleton.mp (hz₁.subset (Finset.min'_mem _ hne1))
    have hz2_eq : ((e₂.erase u).erase v).min' hne2 = z₂ :=
      Finset.mem_singleton.mp (hz₂.subset (Finset.min'_mem _ hne2))
    have hzeq : z₁ = z₂ := hz1_eq.symm.trans (heq.trans hz2_eq)
    have hr1 : e₁ = insert u (insert v {z₁}) := by
      rw [← hz₁, Finset.insert_erase (Finset.mem_erase.mpr ⟨huv.symm, hv1⟩), Finset.insert_erase hu1]
    have hr2 : e₂ = insert u (insert v {z₂}) := by
      rw [← hz₂, Finset.insert_erase (Finset.mem_erase.mpr ⟨huv.symm, hv2⟩), Finset.insert_erase hu2]
    rw [hr1, hr2, hzeq]
  simpa using hcard

private lemma single_pruning_cap_arith {n m J : ℕ} {ξ : ℝ}
    (hm17 : 17 ≤ m) (hmn : m ^ 2 < 2 * n)
    (hJ_eq : J = (Nat.clog 2 (2 * n) + 1) / 2)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    let d := 2 * n
    let p0 : ℝ := ξ / (1024 * (m : ℝ) ^ 3)
    (∑ s ∈ Finset.Ico 1 J,
      (d : ℝ) ^ 2 * ((d.choose (Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)) : ℝ) *
        p0 ^ (s * Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)))) ≤ ξ / 8 ∧
    (d : ℝ) ^ 3 * p0 ^ J ≤ ξ / 8 := by
  intro d p0
  have hd_gt : 289 < d := by
    have h289 : 289 ≤ m ^ 2 := by nlinarith
    dsimp only [d]; omega
  have hd_ge2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hp0_pos : 0 < p0 := by dsimp [p0]; positivity
  have hp0_le : p0 ≤ ξ / (2 : ℝ) ^ 22 := by
    dsimp [p0]; apply div_le_div_of_nonneg_left hξ0.le (by positivity)
    have h17 : (17 : ℝ) ≤ m := by exact_mod_cast hm17
    have h17_3 : (4096 : ℝ) ≤ (m : ℝ) ^ 3 :=
      (by norm_num : (4096 : ℝ) ≤ 17 ^ 3).trans (pow_le_pow_left₀ (by norm_num) h17 3)
    nlinarith
  have hclog_ge1 : 1 ≤ Nat.clog 2 d := by
    by_contra h0; push Not at h0
    have hcz : Nat.clog 2 d = 0 := by omega
    have := Nat.le_pow_clog (by norm_num : 1 < 2) d; rw [hcz] at this; omega
  have hpow_le_d : 2 ^ (Nat.clog 2 d - 1) < d :=
    (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega)
  have hJ_d : J = (Nat.clog 2 d + 1) / 2 := hJ_eq
  have hd_le_pow2J : d ≤ 2 ^ (2 * J) :=
    (Nat.le_pow_clog (by norm_num : 1 < 2) d).trans (Nat.pow_le_pow_right (by norm_num) (by rw [hJ_d]; omega))
  have hJ_pos : 1 ≤ J := by rw [hJ_d]; omega
  have hJ_le_d : J ≤ d := by
    have hclog_le : Nat.clog 2 d ≤ d :=
      (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (le_of_lt Nat.lt_two_pow_self)
    rw [hJ_d]; omega
  constructor
  · have hper_s : ∀ s ∈ Finset.Ico 1 J,
        (d : ℝ) ^ 2 * ((d.choose (Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)) : ℝ) *
          p0 ^ (s * Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s))) ≤ ξ / (8 * (d : ℝ)) := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
      have hsJ : s < J := (Finset.mem_Ico.mp hs).2
      set t := Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)
      have h2s_lt : 2 ^ (2 * s) < d :=
        (Nat.pow_le_pow_right (by norm_num) (by rw [hJ_d] at hsJ; omega : 2 * s ≤ Nat.clog 2 d - 1)).trans_lt hpow_le_d
      have h2s_r : ((2 : ℝ) ^ s) ^ 2 < (d : ℝ) := by
        have hcast : ((2 ^ (2 * s) : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast h2s_lt
        have heq : ((2 : ℝ) ^ s) ^ 2 = ((2 ^ (2 * s) : ℕ) : ℝ) := by
          rw [← pow_mul, mul_comm s 2]; push_cast; rfl
        linarith
      have ht_ge_div : (d : ℝ) / (2 : ℝ) ^ s ≤ (t : ℝ) := Nat.le_ceil _
      have hd_le_tsq : (d : ℝ) ≤ (t : ℝ) ^ 2 := by
        have h1 : (d : ℝ) < ((d : ℝ) / (2 : ℝ) ^ s) ^ 2 := by
          rw [div_pow, lt_div_iff₀ (by positivity)]; nlinarith
        have h2 : ((d : ℝ) / (2 : ℝ) ^ s) ^ 2 ≤ (t : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) ht_ge_div 2
        linarith
      have ht_ge1 : 1 ≤ t := by
        have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
        exact Nat.cast_pos.mp (by nlinarith : (0 : ℝ) < (t : ℝ))
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht_ge1
      have hch := choose_le_exp_pow (N := d) ht_ge1
      have hratio : (d : ℝ) / (t : ℝ) ≤ (2 : ℝ) ^ s := by
        rw [div_le_iff₀ ht_pos]
        have hmul := mul_le_mul_of_nonneg_left ht_ge_div (show (0 : ℝ) ≤ (2 : ℝ) ^ s by positivity)
        rwa [mul_div_cancel₀ _ (by positivity)] at hmul
      have h2p0_le1 : 2 * p0 ≤ 1 := by
        have : ξ / (2 : ℝ) ^ 22 ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hp0_s : (2 : ℝ) ^ s * p0 ^ s ≤ 2 * p0 := by
        rw [← mul_pow]; simpa using pow_le_pow_of_le_one (by positivity) h2p0_le1 hs1
      have hbase : Real.exp 1 * ((d : ℝ) / (t : ℝ)) * p0 ^ s ≤ ξ / (2 : ℝ) ^ 19 := by
        calc Real.exp 1 * ((d : ℝ) / (t : ℝ)) * p0 ^ s
            ≤ 4 * ((2 : ℝ) ^ s * p0 ^ s) := by
              rw [mul_assoc]
              exact mul_le_mul real_exp_one_le_four (mul_le_mul_of_nonneg_right hratio (pow_nonneg hp0_pos.le s))
                (by positivity) (by norm_num)
          _ ≤ 4 * (2 * p0) := mul_le_mul_of_nonneg_left hp0_s (by norm_num)
          _ ≤ 4 * (2 * (ξ / (2 : ℝ) ^ 22)) := by linarith
          _ = ξ / (2 : ℝ) ^ 19 := by ring
      have hterm_le : (d.choose t : ℝ) * p0 ^ (s * t) ≤ ξ / (2 : ℝ) ^ (19 * t) := by
        calc (d.choose t : ℝ) * p0 ^ (s * t)
            ≤ (Real.exp 1 * (d : ℝ) / (t : ℝ)) ^ t * (p0 ^ s) ^ t := by
              rw [pow_mul]; exact mul_le_mul_of_nonneg_right hch (by positivity)
          _ = (Real.exp 1 * ((d : ℝ) / (t : ℝ)) * p0 ^ s) ^ t := by rw [← mul_pow]; congr 1; ring
          _ ≤ (ξ / (2 : ℝ) ^ 19) ^ t := pow_le_pow_left₀ (by positivity) hbase t
          _ = ξ ^ t / (2 : ℝ) ^ (19 * t) := by rw [div_pow, ← pow_mul]
          _ ≤ ξ / (2 : ℝ) ^ (19 * t) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              simpa using pow_le_pow_of_le_one hξ0.le hξ1.le ht_ge1
      have hdom : 8 * (d : ℝ) ^ 3 ≤ (2 : ℝ) ^ (19 * t) := by
        have ht_lt2 : (t : ℝ) < (2 : ℝ) ^ t := by exact_mod_cast Nat.lt_two_pow_self (n := t)
        have hd3 : (d : ℝ) ^ 3 ≤ (t : ℝ) ^ 6 := by
          calc (d : ℝ) ^ 3 ≤ ((t : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ hd_pos.le hd_le_tsq 3
            _ = (t : ℝ) ^ 6 := by ring
        have ht6 : (t : ℝ) ^ 6 ≤ ((2 : ℝ) ^ t) ^ 6 := pow_le_pow_left₀ ht_pos.le ht_lt2.le 6
        calc 8 * (d : ℝ) ^ 3 ≤ 8 * ((2 : ℝ) ^ t) ^ 6 := by linarith
          _ = (2 : ℝ) ^ (6 * t + 3) := by rw [← pow_mul, pow_add]; ring
          _ ≤ (2 : ℝ) ^ (19 * t) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (d : ℝ) ^ 2 * ((d.choose t : ℝ) * p0 ^ (s * t))
          ≤ (d : ℝ) ^ 2 * (ξ / (2 : ℝ) ^ (19 * t)) := mul_le_mul_of_nonneg_left hterm_le (by positivity)
        _ ≤ ξ / (8 * (d : ℝ)) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            linarith [mul_le_mul_of_nonneg_left hdom hξ0.le]
    calc ∑ s ∈ Finset.Ico 1 J, _
        ≤ ∑ _s ∈ Finset.Ico 1 J, (ξ / (8 * (d : ℝ))) := Finset.sum_le_sum hper_s
      _ = ((Finset.Ico 1 J).card : ℝ) * (ξ / (8 * (d : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (ξ / (8 * (d : ℝ))) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show (Finset.Ico 1 J).card ≤ d by rw [Nat.card_Ico]; omega)) (by positivity)
      _ = ξ / 8 := by field_simp [hd_pos.ne']
  · have hpow_d : (d : ℝ) ^ 11 ≤ ((2 : ℝ) ^ 22) ^ J := by
      have hd2J : (d : ℝ) ≤ (2 : ℝ) ^ (2 * J) := by exact_mod_cast hd_le_pow2J
      calc (d : ℝ) ^ 11 ≤ ((2 : ℝ) ^ (2 * J)) ^ 11 := pow_le_pow_left₀ hd_pos.le hd2J 11
        _ = ((2 : ℝ) ^ 22) ^ J := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hp0J : p0 ^ J ≤ ξ / (d : ℝ) ^ 11 := by
      calc p0 ^ J ≤ (ξ / (2 : ℝ) ^ 22) ^ J := pow_le_pow_left₀ hp0_pos.le hp0_le J
        _ = ξ ^ J / ((2 : ℝ) ^ 22) ^ J := div_pow _ _ _
        _ ≤ ξ / (d : ℝ) ^ 11 :=
            (div_le_div_of_nonneg_right (by simpa using pow_le_pow_of_le_one hξ0.le hξ1.le hJ_pos) (by positivity)).trans
              (div_le_div_of_nonneg_left hξ0.le (by positivity) hpow_d)
    calc (d : ℝ) ^ 3 * p0 ^ J ≤ (d : ℝ) ^ 3 * (ξ / (d : ℝ) ^ 11) := mul_le_mul_of_nonneg_left hp0J (by positivity)
      _ = ξ / (d : ℝ) ^ 8 := by field_simp [hd_pos.ne']
      _ ≤ ξ / 8 := div_le_div_of_nonneg_left hξ0.le (by norm_num)
          ((by norm_num : (8 : ℝ) ≤ 2 ^ 8).trans (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd_ge2) 8))

private theorem row1FixedIndexSched_small {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hsmall : 2 * n ≤ (Nat.ceil (16 / η ^ 2)) ^ 2) :
    let m : ℕ := Nat.ceil (16 / η ^ 2)
    ∃ (N : ℕ) (S : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1),
      (N : ℝ) ≤ 200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) ∧
      S.Bounded N ((2 * n) ^ 3 + 1) (64 * (2 * n) ^ 3 * (N + 1)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) ≥ 1 - ξ := by
  classical
  intro m
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n_ge4 : (4 : ℝ) ≤ 2 * (n : ℝ) := by linarith
  have hη2_eq : η ^ (-2 : ℤ) = 1 / η ^ 2 := by rw [_root_.zpow_neg, zpow_ofNat, one_div]
  have hη2_ge1 : 1 ≤ η ^ (-2 : ℤ) := by
    rw [hη2_eq, one_le_div (pow_pos hη0 2)]; exact pow_le_one₀ hη0.le hη1.le
  have hm_ge17 : 17 ≤ m := by
    have hlt : (16 : ℝ) < 16 / η ^ 2 := by rw [lt_div_iff₀ (pow_pos hη0 2)]; nlinarith
    have : (16 : ℝ) < (m : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil _)
    have : (16 : ℕ) < m := by exact_mod_cast this
    omega
  have hm17_r : (17 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge17
  have hm_pos : (0 : ℝ) < m := by positivity
  have hpl_ge1 : 1 ≤ paperLog ((m : ℝ) / ξ) := paperLog_ge_one _
  have hmξ_ge17 : (17 : ℝ) ≤ (m : ℝ) / ξ := by rw [le_div_iff₀ hξ0]; nlinarith
  have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
  have hpair_all := pairCapOk_triplesAt' i
  have hlog_small : Real.log (4 * (2 * (n : ℝ)) ^ 3 / ξ) ≤ 7 * paperLog ((m : ℝ) / ξ) := by
    have h2n_le : 2 * (n : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hsmall
    have hpow : 4 * (2 * (n : ℝ)) ^ 3 / ξ ≤ ((m : ℝ) / ξ) ^ 8 := by
      have h4 : (4 : ℝ) ≤ ((m : ℝ) / ξ) ^ 2 := by nlinarith
      have h6 : (2 * (n : ℝ)) ^ 3 / ξ ≤ ((m : ℝ) / ξ) ^ 6 := by
        rw [div_pow]
        have hnum : (2 * (n : ℝ)) ^ 3 ≤ (m : ℝ) ^ 6 := by
          calc (2 * (n : ℝ)) ^ 3 ≤ ((m : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h2n_le 3
            _ = (m : ℝ) ^ 6 := by ring
        have hden : ξ ^ 6 ≤ ξ := by have : ξ ^ 5 ≤ 1 := pow_le_one₀ hξ0.le hξ1.le; nlinarith
        exact (div_le_div_of_nonneg_right hnum hξ0.le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      calc 4 * (2 * (n : ℝ)) ^ 3 / ξ = 4 * ((2 * (n : ℝ)) ^ 3 / ξ) := by ring
        _ ≤ ((m : ℝ) / ξ) ^ 2 * ((m : ℝ) / ξ) ^ 6 := mul_le_mul h4 h6 (by positivity) (by positivity)
        _ = ((m : ℝ) / ξ) ^ 8 := by ring
    calc Real.log (4 * (2 * (n : ℝ)) ^ 3 / ξ)
        ≤ Real.log (((m : ℝ) / ξ) ^ 8) := Real.log_le_log (by positivity) hpow
      _ = 8 * Real.log ((m : ℝ) / ξ) := Real.log_pow _ 8
      _ ≤ 8 * (paperLog ((m : ℝ) / ξ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left log_le_paperLog_mul_log_two (by norm_num)
      _ ≤ 7 * paperLog ((m : ℝ) / ξ) := by nlinarith [paperLog_pos ((m : ℝ) / ξ)]
  let shots : ℕ := Nat.ceil (2 * η ^ (-2 : ℤ) * (7 * paperLog ((m : ℝ) / ξ)))
  have hshots_pos : 0 < shots := Nat.ceil_pos.mpr (by have := paperLog_pos ((m : ℝ) / ξ); positivity)
  have hshots_le : (shots : ℝ) ≤ 15 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * η ^ (-2 : ℤ) * (7 * paperLog ((m : ℝ) / ξ)) by
      have := paperLog_pos ((m : ℝ) / ξ); positivity)
    have h1 : 1 ≤ η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by nlinarith
    linarith
  have hexp_dir : 2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2) ≤ ξ / (2 * (2 * (n : ℝ)) ^ 3) := by
    have hge : 2 * η ^ (-2 : ℤ) * (7 * paperLog ((m : ℝ) / ξ)) ≤ (shots : ℝ) := Nat.le_ceil _
    have harg : -(shots : ℝ) * η ^ 2 / 2 ≤ -Real.log (4 * (2 * (n : ℝ)) ^ 3 / ξ) := by
      have h1 : 7 * paperLog ((m : ℝ) / ξ) ≤ (shots : ℝ) * η ^ 2 / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hge (div_nonneg (sq_nonneg η) zero_le_two)
        have hsimp : 2 * η ^ (-2 : ℤ) * (7 * paperLog ((m : ℝ) / ξ)) * (η ^ 2 / 2) =
            7 * paperLog ((m : ℝ) / ξ) := by rw [hη2_eq]; field_simp [hη0.ne']
        linarith only [hmul, hsimp]
      linarith only [h1, hlog_small]
    calc 2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2)
        ≤ 2 * Real.exp (-Real.log (4 * (2 * (n : ℝ)) ^ 3 / ξ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) zero_le_two
      _ = 2 * (4 * (2 * (n : ℝ)) ^ 3 / ξ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = ξ / (2 * (2 * (n : ℝ)) ^ 3) := by field_simp [hξ0.ne', hn_pos.ne']; ring
  have hcopies_bound : ((2 * n * shots + 4 * n * (2 * n) * shots : ℕ) : ℝ) ≤
      200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
    push_cast
    have h2n_le_n2 : (2 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hrew : 2 * (n : ℝ) * (shots : ℝ) + 4 * (n : ℝ) * (2 * (n : ℝ)) * (shots : ℝ) =
        (2 * (n : ℝ) + 8 * (n : ℝ) ^ 2) * (shots : ℝ) := by ring
    rw [hrew]
    calc (2 * (n : ℝ) + 8 * (n : ℝ) ^ 2) * (shots : ℝ)
        ≤ (9 * (n : ℝ) ^ 2) * (15 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) :=
          mul_le_mul (by linarith) hshots_le (Nat.cast_nonneg shots) (by positivity)
      _ = 135 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) := by ring
      _ ≤ 200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
          have : 0 ≤ (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
            have := paperLog_pos ((m : ℝ) / ξ); positivity
          linarith [show 200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) =
            200000 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) by ring]
  let Ppart := (pairCapPartition (triplesAt n i) (fun e he => (triplesAt_mem_iff.mp he).1) (2 * n) hpair_all).1
  have hPpart_num : Ppart.numGroups = 4 * n * (2 * n) :=
    (pairCapPartition (triplesAt n i) (fun e he => (triplesAt_mem_iff.mp he).1) (2 * n) hpair_all).2
  let Sdir : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1 :=
    Table3Schedule.schedBind (measureSingletonsSched H i hi shots hshots_pos) fun estSing =>
      Table3Schedule.schedMap
        (fun estTrip T =>
          if T ∈ singletonsAt n i then estSing T
          else if (T.erase i) ∈ triplesAt n i ∧ T = insert i (T.erase i) then estTrip (T.erase i)
          else 0)
        (8 * (2 * n) ^ 3)
        (measurePartitionSched H i hi Finset.Subset.rfl Ppart shots hshots_pos)
  have hBdir : Sdir.Bounded (2 * n * shots + 4 * n * (2 * n) * shots) ((2 * n) ^ 3 + 1)
      (64 * (2 * n) ^ 3 * (2 * n * shots + 4 * n * (2 * n) * shots + 1)) := by
    have h1 := measureSingletonsSched_bounded H i hi shots hshots_pos
    have h2 := fun (estSing : Finset (Fin (2 * n)) → ℝ) =>
      Table3Schedule.schedMap_bounded
        (fun estTrip T =>
          if T ∈ singletonsAt n i then estSing T
          else if (T.erase i) ∈ triplesAt n i ∧ T = insert i (T.erase i) then estTrip (T.erase i)
          else 0)
        (8 * (2 * n) ^ 3)
        (measurePartitionSched_bounded H i hi Finset.Subset.rfl Ppart shots hshots_pos)
    refine (Table3Schedule.schedBind_bounded h1 h2).mono (by rw [hPpart_num]) (by simp) ?_
    rw [hPpart_num]
    have hsh2 : shots + 1 ≤ 2 * shots := by omega
    have h2n_le : 2 * n ≤ (2 * n) ^ 3 := by
      calc 2 * n = (2 * n) * 1 := by ring
        _ ≤ (2 * n) * (2 * n) ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 (2 * n) (by omega))
        _ = (2 * n) ^ 3 := by ring
    have ha : 2 * n * (8 * (shots + 1)) + 8 * (2 * n) ≤ 16 * (2 * n) ^ 3 * (2 * n * shots) + 8 * (2 * n) ^ 3 := by
      have h0 : 2 * n * (8 * (shots + 1)) ≤ 16 * (2 * n * shots) := by
        calc 2 * n * (8 * (shots + 1)) ≤ 2 * n * (8 * (2 * shots)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 8 hsh2)
          _ = 16 * (2 * n * shots) := by ring
      have h1' : 1 ≤ (2 * n) ^ 3 := Nat.one_le_pow 3 (2 * n) (by omega)
      have h2' : 16 * (2 * n * shots) ≤ 16 * (2 * n) ^ 3 * (2 * n * shots) := by
        have := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right (2 * n * shots) h1')
        simpa [mul_assoc] using this
      omega
    have hb : 4 * n * (2 * n) * (8 * (2 * n) ^ 3 * (shots + 1)) + 8 * (2 * n) ^ 3 + 8 * (2 * n) ^ 3 ≤
        16 * (2 * n) ^ 3 * (4 * n * (2 * n) * shots) + 16 * (2 * n) ^ 3 := by
      have h1' : 4 * n * (2 * n) * (8 * (2 * n) ^ 3 * (shots + 1)) ≤
          4 * n * (2 * n) * (8 * (2 * n) ^ 3 * (2 * shots)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsh2)
      have h2' : 4 * n * (2 * n) * (8 * (2 * n) ^ 3 * (2 * shots)) =
          16 * (2 * n) ^ 3 * (4 * n * (2 * n) * shots) := by ring
      omega
    set B3 := (2 * n) ^ 3
    set N1 := 2 * n * shots
    set N2 := 4 * n * (2 * n) * shots
    have hsum : 16 * B3 * N1 + 8 * B3 + (16 * B3 * N2 + 16 * B3) ≤ 64 * B3 * (N1 + N2 + 1) := by
      calc 16 * B3 * N1 + 8 * B3 + (16 * B3 * N2 + 16 * B3)
          = B3 * (16 * N1 + 16 * N2 + 24) := by ring
        _ ≤ B3 * (64 * (N1 + N2 + 1)) := Nat.mul_le_mul_left B3 (by omega)
        _ = 64 * B3 * (N1 + N2 + 1) := by ring
    omega
  refine ⟨2 * n * shots + 4 * n * (2 * n) * shots, Sdir, hcopies_bound, hBdir, ?_⟩
  intro ρ
  rw [ge_iff_le]
  have hSdir_eq : Sdir.toIdeal =
      protocolBind (measureSingletonsProtocol H i hi shots hshots_pos) fun estSing =>
        protocolMap
          (fun estTrip T =>
            if T ∈ singletonsAt n i then estSing T
            else if (T.erase i) ∈ triplesAt n i ∧ T = insert i (T.erase i) then estTrip (T.erase i)
            else 0)
          (measurePartitionProtocol H i hi Finset.Subset.rfl Ppart shots hshots_pos) := by
    dsimp only [Sdir]
    rw [Table3Schedule.schedBind_toIdeal, measureSingletonsSched_toIdeal]
    congr 1; funext estSing
    rw [Table3Schedule.schedMap_toIdeal, measurePartitionSched_toIdeal]
  rw [probEvent_protocol_eq hSdir_eq _ (fun est : Finset (Fin (2 * n)) → ℝ =>
      ∀ T, (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
        |est T - H.componentZ ρ i T| ≤ η)]
  let badSing : (Finset (Fin (2 * n)) → ℝ) → Prop := fun est =>
    ∃ T ∈ singletonsAt n i, η < |est T - H.componentZ ρ i T|
  let badAll : (Finset (Fin (2 * n)) → ℝ) → Prop := fun est =>
    ∃ T, (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) ∧
      η < |est T - H.componentZ ρ i T|
  let Psmall := protocolBind (measureSingletonsProtocol H i hi shots hshots_pos) fun estSing =>
      protocolMap (fun estTrip T =>
        if T ∈ singletonsAt n i then estSing T
        else if (T.erase i) ∈ triplesAt n i ∧ T = insert i (T.erase i) then estTrip (T.erase i)
        else 0) (measurePartitionProtocol H i hi Finset.Subset.rfl Ppart shots hshots_pos)
  have hcompl : 1 - probEvent (AdaptiveBatchProtocol.transcriptLaw Psmall
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∀ T, (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
        |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw Psmall (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badAll (AdaptiveBatchProtocol.transcriptOut t)) := by
    rw [← probEvent_compl]; congr 1; funext t; apply propext
    simp only [badAll, not_forall, not_le]
    exact exists_congr fun T => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  suffices hfail : probEvent (AdaptiveBatchProtocol.transcriptLaw Psmall (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => badAll (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ by
    linarith only [hcompl, hfail]
  have hSing_le : probEvent (AdaptiveBatchProtocol.transcriptLaw
        (measureSingletonsProtocol H i hi shots hshots_pos) (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => badSing (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 2 := by
    calc _ ≤ (2 * (n : ℝ)) * (2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2)) :=
          measureSingletonsProtocol_fail_le H i hi shots hshots_pos ρ hη0.le
      _ ≤ (2 * (n : ℝ)) * (ξ / (2 * (2 * (n : ℝ)) ^ 3)) :=
          mul_le_mul_of_nonneg_left hexp_dir (mul_nonneg zero_le_two hn_pos.le)
      _ ≤ ξ / 2 := by
          have h1 : (2 * (n : ℝ)) ≤ (2 * (n : ℝ)) ^ 3 := by nlinarith [h2n_ge4, sq_nonneg (2 * (n : ℝ))]
          rw [mul_div_assoc', div_le_div_iff₀ (mul_pos zero_lt_two (pow_pos (mul_pos zero_lt_two hn_pos) 3)) zero_lt_two]
          nlinarith only [h1, hξ0]
  have hTrip_le : ∀ estSing, ¬ badSing estSing →
      probEvent (AdaptiveBatchProtocol.transcriptLaw
        (protocolMap (fun estTrip T =>
            if T ∈ singletonsAt n i then estSing T
            else if (T.erase i) ∈ triplesAt n i ∧ T = insert i (T.erase i) then estTrip (T.erase i)
            else 0)
          (measurePartitionProtocol H i hi Finset.Subset.rfl Ppart shots hshots_pos))
        (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badAll (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 2 := by
    intro estSing hgood
    rw [probEvent_protocolMap (E := badAll)]
    refine (probEvent_mono _
        (F := fun t => ∃ e ∈ triplesAt n i, η < |(AdaptiveBatchProtocol.transcriptOut t) e -
          H.componentZ ρ i (insert i e)|) ?_).trans ((probEvent_biUnion_le _ (triplesAt n i) _).trans ?_)
    · rintro t ⟨T, hT1 | ⟨e, heT, rfl⟩, hTbad⟩
      · exfalso; simp only [hT1, ↓reduceIte] at hTbad; exact hgood ⟨T, hT1, hTbad⟩
      · have hnotS : insert i e ∉ singletonsAt n i := by
          intro hS; rcases Finset.mem_image.mp hS with ⟨j, hj, heq⟩
          have h1 : (insert i e).card = 4 := by
            rw [Finset.card_insert_of_notMem (triplesAt_mem_iff.mp heT).2, (triplesAt_mem_iff.mp heT).1]
          have h2 : ({i, j} : Finset (Fin (2 * n))).card = 2 := Finset.card_pair (Finset.mem_erase.mp hj).1.symm
          rw [← heq] at h1; omega
        have herase : (insert i e).erase i = e := Finset.erase_insert (triplesAt_mem_iff.mp heT).2
        have hcond : (insert i e).erase i ∈ triplesAt n i ∧ insert i e = insert i ((insert i e).erase i) :=
          ⟨by rw [herase]; exact heT, by rw [herase]⟩
        dsimp only at hTbad; split_ifs at hTbad; rw [herase] at hTbad
        exact ⟨e, heT, hTbad⟩
    · have hper : ∀ e ∈ triplesAt n i,
          probEvent (AdaptiveBatchProtocol.transcriptLaw
              (measurePartitionProtocol H i hi Finset.Subset.rfl Ppart shots hshots_pos)
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => η < |(AdaptiveBatchProtocol.transcriptOut t) e - H.componentZ ρ i (insert i e)|) ≤
            2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2) := by
        intro e heT
        have hm := probEvent_mono (AdaptiveBatchProtocol.transcriptLaw
            (measurePartitionProtocol H i hi Finset.Subset.rfl Ppart shots hshots_pos)
            (AdaptiveBatchProtocol.iidSupply ρ))
          (E := fun t => η < |(AdaptiveBatchProtocol.transcriptOut t) e - H.componentZ ρ i (insert i e)|)
          (F := fun t => ∀ e' ∈ ({e} : Finset _), η ≤ |(AdaptiveBatchProtocol.transcriptOut t) e' - H.componentZ ρ i (insert i e')|)
          (fun t ht e' he' => by rw [Finset.mem_singleton.mp he']; exact ht.le)
        have hj := measurePartitionProtocol_joint_dev_le H i hi Finset.Subset.rfl Ppart shots hshots_pos ρ {e}
          (Finset.singleton_subset_iff.mpr heT)
          (fun e₁ h1 e₂ h2 hne => False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
          hη0.le
        simpa only [Finset.card_singleton, pow_one] using hm.trans hj
      calc ∑ e ∈ triplesAt n i, _ ≤ ∑ _e ∈ triplesAt n i, (2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2)) :=
            Finset.sum_le_sum hper
        _ = ((triplesAt n i).card : ℝ) * (2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (n : ℝ)) ^ 3 * (ξ / (2 * (2 * (n : ℝ)) ^ 3)) :=
            mul_le_mul (by exact_mod_cast card_triplesAt_le n i) hexp_dir
              (mul_nonneg zero_le_two (Real.exp_pos _).le) (pow_nonneg (mul_nonneg zero_le_two hn_pos.le) 3)
        _ = ξ / 2 := by field_simp [hn_pos.ne']
  have hcomb := probEvent_protocolBind_le _ _ (AdaptiveBatchProtocol.iidSupply ρ)
    badSing badAll (div_nonneg hξ0.le zero_le_two) hSing_le hTrip_le
  linarith only [hcomb]

private lemma finset_prod_le_prod_nonneg' {ι : Type} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma row1Prune_phase_fail_le {n : ℕ}
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hsmall : (Nat.ceil (16 / η ^ 2)) ^ 2 < 2 * n)
    (ρ : MState (QubitVec n))
    (W : Finset (Finset (Fin (2 * n))))
    (hBpair : pairCapOk ((triplesAt n i).filter (fun e => η / 4 ≤ |H.componentZ ρ i (insert i e)|))
      (Nat.ceil (16 / η ^ 2)))
    (hW_sub : W ⊆ (triplesAt n i).filter (fun e => η < |H.componentZ ρ i (insert i e)|))
    (hW_card : W.card ≤ 10 * (Nat.ceil (16 / η ^ 2)) ^ 3)
    (Δ shots : ℕ → ℕ) (hshots_pos : ∀ s, 0 < shots s)
    (hΔ_def : ∀ s, Δ s = if s = 0 then 2 * n else Nat.ceil (16 / η ^ 2) + Nat.ceil ((2 * n : ℝ) / (2 : ℝ) ^ s))
    (hexp_s : ∀ s, 2 * Real.exp (-(shots s : ℝ) * (η / 4) ^ 2 / 2) ≤
      ξ / ((2 : ℝ) ^ (10 + s) * (Nat.ceil (16 / η ^ 2) : ℝ) ^ 3)) :
    let d : ℕ := 2 * n
    let J : ℕ := (Nat.clog 2 d + 1) / 2
    let Bset : Finset (Finset (Fin (2 * n))) :=
      (triplesAt n i).filter (fun e => η / 4 ≤ |H.componentZ ρ i (insert i e)|)
    probEvent (AdaptiveBatchProtocol.transcriptLaw (pruneRoundsProtocol H i hi Δ shots hshots_pos η J)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = true ∨
        ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset) ∨
        ¬ (W ⊆ (AdaptiveBatchProtocol.transcriptOut t).1)) ≤ 3 * ξ / 8 := by
  intro d J Bset
  set m : ℕ := Nat.ceil (16 / η ^ 2)
  have hm_ge17 : 17 ≤ m := by
    have hlt : (16 : ℝ) < 16 / η ^ 2 := by rw [lt_div_iff₀ (pow_pos hη0 2)]; nlinarith
    have : (16 : ℝ) < (m : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil _)
    have : (16 : ℕ) < m := by exact_mod_cast this
    omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hd_gt289 : 289 < d := by
    have h289 : 289 ≤ m ^ 2 := by simpa using Nat.pow_le_pow_left hm_ge17 2
    have hsm : m ^ 2 < d := hsmall
    omega
  have hd_pos : (0 : ℝ) < d := by positivity
  let t_s : ℕ → ℕ := fun s => Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)
  let p_s : ℕ → ℝ := fun s => ξ / ((2 : ℝ) ^ (10 + s) * (m : ℝ) ^ 3)
  have hp0_eq : p_s 0 = ξ / (1024 * (m : ℝ) ^ 3) := by dsimp [p_s]; norm_num
  have hps_pos : ∀ s, 0 < p_s s := fun s => by dsimp [p_s]; positivity
  have hps_le_p0 : ∀ s, p_s s ≤ p_s 0 := fun s => by
    dsimp [p_s]
    exact div_le_div_of_nonneg_left hξ0.le (mul_pos (pow_pos zero_lt_two _) (pow_pos hm_pos 3))
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (pow_nonneg hm_pos.le 3))
  have hcap_arith := single_pruning_cap_arith hm_ge17 hsmall rfl hξ0 hξ1
  let lawP := AdaptiveBatchProtocol.transcriptLaw (pruneRoundsProtocol H i hi Δ shots hshots_pos η J)
    (AdaptiveBatchProtocol.iidSupply ρ)
  have habort_le : probEvent lawP (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = true) ≤ ξ / 8 := by
    refine (pruneRoundsProtocol_abort_le H i hi Δ shots hshots_pos η ρ J).trans ?_
    have hs0_zero : probEvent (AdaptiveBatchProtocol.transcriptLaw
        (pruneRoundsProtocol H i hi Δ shots hshots_pos η 0) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧
          ¬ pairCapOk (AdaptiveBatchProtocol.transcriptOut t).1 (Δ 0)) = 0 := by
      rw [probEvent_protocol_eq (show pruneRoundsProtocol H i hi Δ shots hshots_pos η 0 = .halt (triplesAt n i, false) from rfl) _
            (fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = false ∧ ¬ pairCapOk p.1 (Δ 0)),
          probEvent_halt (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = false ∧ ¬ pairCapOk p.1 (Δ 0))]
      have hok0 : pairCapOk (triplesAt n i) (Δ 0) := by
        rw [hΔ_def 0]; simp only [↓reduceIte]; exact pairCapOk_triplesAt' i
      simp [hok0]
    have hper_s : ∀ s ∈ Finset.Ico 1 J,
        probEvent (AdaptiveBatchProtocol.transcriptLaw
            (pruneRoundsProtocol H i hi Δ shots hshots_pos η s) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧
            ¬ pairCapOk (AdaptiveBatchProtocol.transcriptOut t).1 (Δ s)) ≤
          (d : ℝ) ^ 2 * ((d.choose (t_s s) : ℝ) * (p_s 0) ^ (s * t_s s)) := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
      have hs0 : s ≠ 0 := by omega
      have hts_pos : 1 ≤ t_s s := Nat.ceil_pos.mpr (div_pos hd_pos (pow_pos zero_lt_two s))
      let lawS := AdaptiveBatchProtocol.transcriptLaw
        (pruneRoundsProtocol H i hi Δ shots hshots_pos η s) (AdaptiveBatchProtocol.iidSupply ρ)
      let falsePool : Fin (2 * n) × Fin (2 * n) → Finset (Finset (Fin (2 * n))) := fun uw =>
        ((triplesAt n i) \ Bset).filter (fun e => uw.1 ∈ e ∧ uw.2 ∈ e)
      have hsub_ev : probEvent lawS (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧
            ¬ pairCapOk (AdaptiveBatchProtocol.transcriptOut t).1 (Δ s)) ≤
          probEvent lawS (fun t => (∃ uw ∈ (Finset.univ : Finset (Fin (2 * n) × Fin (2 * n))),
              uw.1 ≠ uw.2 ∧ ∃ F ∈ (falsePool uw).powersetCard (t_s s),
                F ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) ∨
            ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ triplesAt n i)) := by
        apply probEvent_mono; rintro t ⟨_, hnotcap⟩
        by_cases hsubT : (AdaptiveBatchProtocol.transcriptOut t).1 ⊆ triplesAt n i
        · left; unfold pairCapOk at hnotcap; push Not at hnotcap
          rcases hnotcap with ⟨u, w, huw, hdeg_gt⟩
          unfold pairDegree at hdeg_gt; rw [hΔ_def s, ite_eq_right hs0] at hdeg_gt
          have hcast_d : ((2 * n : ℝ) / (2 : ℝ) ^ s) = ((d : ℝ) / (2 : ℝ) ^ s) := by dsimp [d]; push_cast; rfl
          rw [hcast_d] at hdeg_gt
          let St := (AdaptiveBatchProtocol.transcriptOut t).1
          have hsplit : (St.filter (fun e => u ∈ e ∧ w ∈ e)).card ≤
              (Bset.filter (fun e => u ∈ e ∧ w ∈ e)).card + (St ∩ falsePool (u, w)).card := by
            have hsubU : St.filter (fun e => u ∈ e ∧ w ∈ e) ⊆
                Bset.filter (fun e => u ∈ e ∧ w ∈ e) ∪ (St ∩ falsePool (u, w)) := by
              intro e he; rcases Finset.mem_filter.mp he with ⟨heSt, huw_e⟩
              by_cases heB : e ∈ Bset
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heB, huw_e⟩)
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨heSt,
                  Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hsubT heSt, heB⟩, huw_e⟩⟩)
            exact (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
          have hBdeg : (Bset.filter (fun e => u ∈ e ∧ w ∈ e)).card ≤ m := hBpair u w huw
          have hdeg_gt' : m + t_s s < (St.filter (fun e => u ∈ e ∧ w ∈ e)).card := hdeg_gt
          obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq (show t_s s ≤ (St ∩ falsePool (u, w)).card by omega)
          exact ⟨(u, w), Finset.mem_univ _, huw, F,
            Finset.mem_powersetCard.mpr ⟨hFsub.trans Finset.inter_subset_right, hFcard⟩,
            hFsub.trans Finset.inter_subset_left⟩
        · exact Or.inr hsubT
      refine hsub_ev.trans ((probEvent_union_le lawS _ _).trans ?_)
      rw [pruneRoundsProtocol_sub_triplesAt H i hi Δ shots hshots_pos η ρ s, add_zero]
      refine (probEvent_biUnion_le lawS (Finset.univ : Finset (Fin (2 * n) × Fin (2 * n))) _).trans ?_
      have hper_uw : ∀ uw : Fin (2 * n) × Fin (2 * n),
          probEvent lawS (fun t => uw.1 ≠ uw.2 ∧ ∃ F ∈ (falsePool uw).powersetCard (t_s s),
              F ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) ≤
            (d.choose (t_s s) : ℝ) * (p_s 0) ^ (s * t_s s) := by
        intro uw
        by_cases huw : uw.1 ≠ uw.2
        · have hsimp_ev : probEvent lawS (fun t => uw.1 ≠ uw.2 ∧ ∃ F ∈ (falsePool uw).powersetCard (t_s s),
              F ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) =
              probEvent lawS (fun t => ∃ F ∈ (falsePool uw).powersetCard (t_s s),
                F ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) := by
            congr 1; funext t; exact propext ⟨fun h => h.2, fun h => ⟨huw, h⟩⟩
          rw [hsimp_ev]
          refine (probEvent_biUnion_le lawS ((falsePool uw).powersetCard (t_s s)) _).trans ?_
          have hperF : ∀ F ∈ (falsePool uw).powersetCard (t_s s),
              probEvent lawS (fun t => F ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) ≤
                (p_s 0) ^ (s * t_s s) := by
            intro F hF
            rcases Finset.mem_powersetCard.mp hF with ⟨hFsub, hFcard⟩
            have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
            have hFfalse : ∀ e ∈ F, |H.componentZ ρ i (insert i e)| < η / 4 := fun e heF => by
              have hm := Finset.mem_sdiff.mp (Finset.mem_filter.mp (hFsub heF)).1
              by_contra hge; push Not at hge; exact hm.2 (Finset.mem_filter.mpr ⟨hm.1, hge⟩)
            have hFsep : F.card = 1 ∨ ∃ u w : Fin (2 * n), u ≠ w ∧ ∀ e ∈ F, u ∈ e ∧ w ∈ e :=
              Or.inr ⟨uw.1, uw.2, huw, fun e heF => (Finset.mem_filter.mp (hFsub heF)).2⟩
            refine (pruneRoundsProtocol_joint_false_le H i hi Δ shots hshots_pos hη0 ρ F hFne hFfalse hFsep s).trans ?_
            calc ∏ a ∈ Finset.range s, (2 * Real.exp (-(shots a : ℝ) * (η / 4) ^ 2 / 2)) ^ F.card
                ≤ ∏ _a ∈ Finset.range s, (p_s 0) ^ (t_s s) :=
                  finset_prod_le_prod_nonneg' (Finset.range s)
                    (fun a => (2 * Real.exp (-(shots a : ℝ) * (η / 4) ^ 2 / 2)) ^ F.card)
                    (fun _ => (p_s 0) ^ (t_s s))
                    (fun _ _ => pow_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) _)
                    (fun a _ => by rw [hFcard]; exact pow_le_pow_left₀ (mul_nonneg zero_le_two (Real.exp_pos _).le) ((hexp_s a).trans (hps_le_p0 a)) _)
              _ = ((p_s 0) ^ (t_s s)) ^ s := by rw [Finset.prod_const, Finset.card_range]
              _ = (p_s 0) ^ (s * t_s s) := by rw [← pow_mul, mul_comm]
          have hfp_card : (falsePool uw).card ≤ d :=
            (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
              (pairCapOk_triplesAt' i uw.1 uw.2 huw)
          calc ∑ F ∈ (falsePool uw).powersetCard (t_s s), _
              ≤ ∑ _F ∈ (falsePool uw).powersetCard (t_s s), (p_s 0) ^ (s * t_s s) := Finset.sum_le_sum hperF
            _ = (((falsePool uw).card.choose (t_s s)) : ℝ) * (p_s 0) ^ (s * t_s s) := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
            _ ≤ (d.choose (t_s s) : ℝ) * (p_s 0) ^ (s * t_s s) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose (t_s s) hfp_card)
                  (pow_nonneg (hps_pos 0).le _)
        · simp only [huw, false_and, probEvent, Finset.filter_false, Finset.sum_empty]
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hps_pos 0).le _)
      calc ∑ uw : Fin (2 * n) × Fin (2 * n), _
          ≤ ∑ _uw : Fin (2 * n) × Fin (2 * n), ((d.choose (t_s s) : ℝ) * (p_s 0) ^ (s * t_s s)) :=
            Finset.sum_le_sum fun uw _ => hper_uw uw
        _ = (d : ℝ) ^ 2 * ((d.choose (t_s s) : ℝ) * (p_s 0) ^ (s * t_s s)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            dsimp [d]; push_cast; ring
    have hJ_pos : 1 ≤ J := by
      have hclog_ge1 : 1 ≤ Nat.clog 2 d := by
        by_contra h0; push Not at h0
        have hcz : Nat.clog 2 d = 0 := by omega
        have := Nat.le_pow_clog (by norm_num : 1 < 2) d; rw [hcz] at this; omega
      omega
    have hsplit_range : Finset.range J = insert 0 (Finset.Ico 1 J) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit_range, Finset.sum_insert (by simp), hs0_zero, zero_add]
    refine (Finset.sum_le_sum hper_s).trans ?_
    simp_rw [hp0_eq]; exact hcap_arith.1
  have hfalse_le : probEvent lawP (fun t => ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset)) ≤ ξ / 8 := by
    have hsub_ev : probEvent lawP (fun t => ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset)) ≤
        probEvent lawP (fun t => (∃ e ∈ (triplesAt n i) \ Bset, e ∈ (AdaptiveBatchProtocol.transcriptOut t).1) ∨
            ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ triplesAt n i)) := by
      apply probEvent_mono; intro t ht
      by_cases hsubT : (AdaptiveBatchProtocol.transcriptOut t).1 ⊆ triplesAt n i
      · left; rw [Finset.subset_iff] at ht; push Not at ht
        rcases ht with ⟨e, he1, heB⟩; exact ⟨e, Finset.mem_sdiff.mpr ⟨hsubT he1, heB⟩, he1⟩
      · exact Or.inr hsubT
    refine hsub_ev.trans ((probEvent_union_le lawP _ _).trans ?_)
    rw [pruneRoundsProtocol_sub_triplesAt H i hi Δ shots hshots_pos η ρ J, add_zero]
    refine (probEvent_biUnion_le lawP ((triplesAt n i) \ Bset) _).trans ?_
    have hper_e : ∀ e ∈ (triplesAt n i) \ Bset,
        probEvent lawP (fun t => e ∈ (AdaptiveBatchProtocol.transcriptOut t).1) ≤ (p_s 0) ^ J := by
      intro e he
      have heT : e ∈ triplesAt n i := (Finset.mem_sdiff.mp he).1
      have heNotB : e ∉ Bset := (Finset.mem_sdiff.mp he).2
      have hfz : |H.componentZ ρ i (insert i e)| < η / 4 := by
        by_contra hge; push Not at hge; exact heNotB (Finset.mem_filter.mpr ⟨heT, hge⟩)
      have hrew : probEvent lawP (fun t => e ∈ (AdaptiveBatchProtocol.transcriptOut t).1) =
          probEvent lawP (fun t => ({e} : Finset _) ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) := by
        congr 1; funext t; exact propext Finset.singleton_subset_iff.symm
      rw [hrew]
      refine (pruneRoundsProtocol_joint_false_le H i hi Δ shots hshots_pos hη0 ρ {e}
        (Finset.singleton_nonempty e)
        (fun e' he' => by rw [Finset.mem_singleton.mp he']; exact hfz)
        (Or.inl (Finset.card_singleton e)) J).trans ?_
      calc ∏ a ∈ Finset.range J, (2 * Real.exp (-(shots a : ℝ) * (η / 4) ^ 2 / 2)) ^ ({e} : Finset _).card
          ≤ ∏ _a ∈ Finset.range J, p_s 0 :=
            finset_prod_le_prod_nonneg' (Finset.range J)
              (fun a => (2 * Real.exp (-(shots a : ℝ) * (η / 4) ^ 2 / 2)) ^ ({e} : Finset _).card)
              (fun _ => p_s 0)
              (fun _ _ => pow_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) _)
              (fun a _ => by rw [Finset.card_singleton, pow_one]; exact (hexp_s a).trans (hps_le_p0 a))
        _ = (p_s 0) ^ J := by rw [Finset.prod_const, Finset.card_range]
    calc ∑ e ∈ (triplesAt n i) \ Bset, _
        ≤ ∑ _e ∈ (triplesAt n i) \ Bset, (p_s 0) ^ J := Finset.sum_le_sum hper_e
      _ = (((triplesAt n i) \ Bset).card : ℝ) * (p_s 0) ^ J := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ 3 * (p_s 0) ^ J := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (card_triplesAt_le n i))
          (pow_nonneg (hps_pos 0).le J)
      _ ≤ ξ / 8 := by rw [hp0_eq]; exact hcap_arith.2
  have hwit_le : probEvent lawP
      (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧ ¬ (W ⊆ (AdaptiveBatchProtocol.transcriptOut t).1)) ≤
      ξ / 8 := by
    have hsub_ev : probEvent lawP
        (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧ ¬ (W ⊆ (AdaptiveBatchProtocol.transcriptOut t).1)) ≤
        probEvent lawP (fun t => ∃ e ∈ W, (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧
            e ∉ (AdaptiveBatchProtocol.transcriptOut t).1) := by
      apply probEvent_mono; rintro t ⟨hfalse, hnotW⟩
      rw [Finset.subset_iff] at hnotW; push Not at hnotW
      rcases hnotW with ⟨e, heW, heNot⟩; exact ⟨e, heW, hfalse, heNot⟩
    refine hsub_ev.trans ((probEvent_biUnion_le lawP W _).trans ?_)
    have hper_w : ∀ e ∈ W, probEvent lawP
        (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧
          e ∉ (AdaptiveBatchProtocol.transcriptOut t).1) ≤ 2 * p_s 0 := by
      intro e heW
      have heH := hW_sub heW
      have heT : e ∈ triplesAt n i := (Finset.mem_filter.mp heH).1
      have hHz : η < |H.componentZ ρ i (insert i e)| := (Finset.mem_filter.mp heH).2
      refine (pruneRoundsProtocol_witness_drop_le H i hi Δ shots hshots_pos hη0 ρ heT hHz J).trans ?_
      have hsum_le : ∑ s ∈ Finset.range J, 2 * Real.exp (-(shots s : ℝ) * (η / 4) ^ 2 / 2) ≤
          p_s 0 * ∑ s ∈ Finset.range J, (1 / 2 : ℝ) ^ s := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ => (hexp_s s).trans (le_of_eq (by
          dsimp [p_s]; rw [pow_add, one_div, inv_pow]; field_simp [hξ0.ne', hm_pos.ne']))
      have hg := mul_le_mul_of_nonneg_left (geom_sum_half_le J) (hps_pos 0).le
      linarith only [hsum_le, hg]
    calc ∑ e ∈ W, _ ≤ ∑ _e ∈ W, (2 * p_s 0) := Finset.sum_le_sum hper_w
      _ = (W.card : ℝ) * (2 * p_s 0) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (10 * (m : ℝ) ^ 3) * (2 * (ξ / (1024 * (m : ℝ) ^ 3))) := by
          rw [← hp0_eq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hW_card) (mul_nonneg zero_le_two (hps_pos 0).le)
      _ = 20 * ξ / 1024 := by field_simp [hm_pos.ne']; ring
      _ ≤ ξ / 8 := by linarith only [hξ0]
  have h1 : probEvent lawP (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = true ∨
        ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset) ∨
        ¬ (W ⊆ (AdaptiveBatchProtocol.transcriptOut t).1)) ≤
      probEvent lawP (fun t => ((AdaptiveBatchProtocol.transcriptOut t).2 = true ∨
        ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset)) ∨
        ((AdaptiveBatchProtocol.transcriptOut t).2 = false ∧
          ¬ (W ⊆ (AdaptiveBatchProtocol.transcriptOut t).1))) := by
    apply probEvent_mono; intro t ht; rcases ht with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · by_cases hab : (AdaptiveBatchProtocol.transcriptOut t).2 = true
      · exact Or.inl (Or.inl hab)
      · exact Or.inr ⟨Bool.eq_false_iff.mpr hab, h3⟩
  have hu1 := probEvent_union_le lawP
    (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = true ∨ ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset))
    (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧ ¬ (W ⊆ (AdaptiveBatchProtocol.transcriptOut t).1))
  have hu2 := probEvent_union_le lawP
    (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = true)
    (fun t => ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset))
  linarith only [h1, hu1, hu2, habort_le, hfalse_le, hwit_le]

private lemma row1Prune_copies_le {n : ℕ} (hn : 2 ≤ n)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hsmall : (Nat.ceil (16 / η ^ 2)) ^ 2 < 2 * n) :
    let m : ℕ := Nat.ceil (16 / η ^ 2)
    let d : ℕ := 2 * n
    let J : ℕ := (Nat.clog 2 d + 1) / 2
    let t_s : ℕ → ℕ := fun s => Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)
    let Δ : ℕ → ℕ := fun s => if s = 0 then d else m + t_s s
    let p_s : ℕ → ℝ := fun s => ξ / ((2 : ℝ) ^ (10 + s) * (m : ℝ) ^ 3)
    let shots : ℕ → ℕ := fun s => Nat.ceil (32 * η ^ (-2 : ℤ) * Real.log (2 / p_s s))
    let sRec : ℕ := Nat.ceil (2 * η ^ (-2 : ℤ) * Real.log (8 * (d : ℝ) ^ 3 / ξ))
    (((∑ s ∈ Finset.range J, 4 * n * Δ s * shots s) + (16 * n * m * sRec + 2 * n * sRec) : ℕ) : ℝ) ≤
      200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
  intro m d J t_s Δ p_s shots sRec
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη2_eq : η ^ (-2 : ℤ) = 1 / η ^ 2 := by rw [_root_.zpow_neg, zpow_ofNat, one_div]
  have hη2_ge1 : 1 ≤ η ^ (-2 : ℤ) := by
    rw [hη2_eq, one_le_div (pow_pos hη0 2)]; exact pow_le_one₀ hη0.le hη1.le
  have hm_ge17 : 17 ≤ m := by
    have hlt : (16 : ℝ) < 16 / η ^ 2 := by rw [lt_div_iff₀ (pow_pos hη0 2)]; nlinarith only [hη0, hη1]
    have : (16 : ℝ) < (m : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil _)
    have : (16 : ℕ) < m := by exact_mod_cast this
    omega
  have hm17_r : (17 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge17
  have hm_pos : (0 : ℝ) < m := by positivity
  have hpl_ge1 : 1 ≤ paperLog ((m : ℝ) / ξ) := paperLog_ge_one _
  have hmξ_ge17 : (17 : ℝ) ≤ (m : ℝ) / ξ := by rw [le_div_iff₀ hξ0]; nlinarith only [hm17_r, hξ0, hξ1]
  have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
  have hd_gt289 : 289 < d := by
    have h289 : 289 ≤ m ^ 2 := by simpa using Nat.pow_le_pow_left hm_ge17 2
    have hsm : m ^ 2 < d := hsmall
    omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hps_pos : ∀ s, 0 < p_s s := fun s => by dsimp [p_s]; positivity
  have hps_lt1 : ∀ s, p_s s < 1 := fun s => by
    dsimp [p_s]; rw [div_lt_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (10 + s) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hm17_r])
    nlinarith only [h1, h2, hξ1]
  have hcopies_part1 : ((∑ s ∈ Finset.range J, 4 * n * Δ s * shots s : ℕ) : ℝ) ≤
      50000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
    have hlog_ps : ∀ s, Real.log (2 / p_s s) ≤ 6 * paperLog ((m : ℝ) / ξ) + (s : ℝ) := by
      intro s
      have hrew : 2 / p_s s = (2 : ℝ) ^ s * (2048 * (m : ℝ) ^ 3 / ξ) := by
        dsimp [p_s]; rw [pow_add]; field_simp [hξ0.ne', hm_pos.ne']; ring
      rw [hrew, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h2048 : 2048 * (m : ℝ) ^ 3 / ξ ≤ ((m : ℝ) / ξ) ^ 6 := by
        have h3 : (2048 : ℝ) ≤ ((m : ℝ) / ξ) ^ 3 :=
          (by norm_num : (2048 : ℝ) ≤ 17 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hmξ_ge17 3)
        have hm3 : (m : ℝ) ^ 3 / ξ ≤ ((m : ℝ) / ξ) ^ 3 := by
          rw [div_pow]; apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          have hsq : ξ ^ 2 ≤ 1 := pow_le_one₀ hξ0.le hξ1.le
          nlinarith only [hsq, hξ0]
        calc 2048 * (m : ℝ) ^ 3 / ξ = 2048 * ((m : ℝ) ^ 3 / ξ) := by ring
          _ ≤ ((m : ℝ) / ξ) ^ 3 * ((m : ℝ) / ξ) ^ 3 := mul_le_mul h3 hm3 (by positivity) (by positivity)
          _ = ((m : ℝ) / ξ) ^ 6 := by ring
      have hlog1 : Real.log (2048 * (m : ℝ) ^ 3 / ξ) ≤ 6 * paperLog ((m : ℝ) / ξ) := by
        calc Real.log (2048 * (m : ℝ) ^ 3 / ξ) ≤ Real.log (((m : ℝ) / ξ) ^ 6) := Real.log_le_log (by positivity) h2048
          _ = 6 * Real.log ((m : ℝ) / ξ) := Real.log_pow _ 6
          _ ≤ 6 * (paperLog ((m : ℝ) / ξ) * Real.log 2) := mul_le_mul_of_nonneg_left log_le_paperLog_mul_log_two (by norm_num)
          _ ≤ 6 * paperLog ((m : ℝ) / ξ) := by nlinarith only [hln2, paperLog_pos ((m : ℝ) / ξ)]
      have hlog2s : (s : ℝ) * Real.log 2 ≤ (s : ℝ) := by nlinarith only [hln2, Nat.cast_nonneg (α := ℝ) s]
      linarith only [hlog1, hlog2s]
    have hshots_le : ∀ s, (shots s : ℝ) ≤ 193 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) + 32 * η ^ (-2 : ℤ) * (s : ℝ) := by
      intro s
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ 32 * η ^ (-2 : ℤ) * Real.log (2 / p_s s) by
        exact mul_nonneg (by positivity) (Real.log_nonneg (by rw [one_le_div (hps_pos s)]; linarith [hps_lt1 s])))
      have h1 : 1 ≤ η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by nlinarith only [hη2_ge1, hpl_ge1]
      have hmul := mul_le_mul_of_nonneg_left (hlog_ps s) (show 0 ≤ 32 * η ^ (-2 : ℤ) by positivity)
      linarith only [hlt, h1, hmul]
    have hΔ_le : ∀ s ∈ Finset.range J, (Δ s : ℝ) ≤ 3 * (d : ℝ) * (1 / 2 : ℝ) ^ s := by
      intro s hs; have hsJ : s < J := Finset.mem_range.mp hs
      by_cases hs0 : s = 0
      · subst hs0; simp [Δ]; linarith only [hd_pos]
      · simp only [Δ, hs0, ↓reduceIte, Nat.cast_add]
        have hclog_ge1 : 1 ≤ Nat.clog 2 d := by
          by_contra h0; push Not at h0
          have hcz : Nat.clog 2 d = 0 := by omega
          have := Nat.le_pow_clog (by norm_num : 1 < 2) d; rw [hcz] at this; omega
        have h2s_lt : 2 ^ (2 * s) < d :=
          (Nat.pow_le_pow_right (by norm_num) (by omega : 2 * s ≤ Nat.clog 2 d - 1)).trans_lt
            ((Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega))
        have hm_lt_div : (m : ℝ) ≤ (d : ℝ) / (2 : ℝ) ^ s := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : (m : ℝ) ^ 2 < (d : ℝ) := by exact_mod_cast hsmall
          have h2 : ((2 : ℝ) ^ s) ^ 2 < (d : ℝ) := by
            have hcast : ((2 ^ (2 * s) : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast h2s_lt
            have heq : ((2 : ℝ) ^ s) ^ 2 = ((2 ^ (2 * s) : ℕ) : ℝ) := by rw [← pow_mul, mul_comm s 2]; push_cast; rfl
            linarith only [hcast, heq]
          have hsq : ((m : ℝ) * (2 : ℝ) ^ s) ^ 2 ≤ (d : ℝ) ^ 2 := by
            have hprod := mul_le_mul h1.le h2.le (sq_nonneg _) hd_pos.le
            linarith only [hprod, show ((m : ℝ) * (2 : ℝ) ^ s) ^ 2 = (m : ℝ) ^ 2 * ((2 : ℝ) ^ s) ^ 2 by ring,
              show (d : ℝ) ^ 2 = (d : ℝ) * (d : ℝ) by ring]
          nlinarith only [hsq, mul_nonneg hm_pos.le (show (0 : ℝ) ≤ (2 : ℝ) ^ s by positivity), hd_pos]
        have ht_le : (t_s s : ℝ) ≤ (d : ℝ) / (2 : ℝ) ^ s + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
        have h1_le : (1 : ℝ) ≤ (d : ℝ) / (2 : ℝ) ^ s := by linarith only [hm17_r, hm_lt_div]
        have hdiv_eq : (d : ℝ) / (2 : ℝ) ^ s = (d : ℝ) * (1 / 2 : ℝ) ^ s := by rw [one_div, inv_pow, div_eq_mul_inv]
        linarith only [hm_lt_div, ht_le, h1_le, hdiv_eq]
    rw [Nat.cast_sum]
    have hterm : ∀ s ∈ Finset.range J,
        ((4 * n * Δ s * shots s : ℕ) : ℝ) ≤
        (24 * (n : ℝ) ^ 2) * (193 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) * (1 / 2 : ℝ) ^ s +
          32 * η ^ (-2 : ℤ) * ((s : ℝ) * (1 / 2 : ℝ) ^ s)) := by
      intro s hs; push_cast
      have h4nd : 4 * (n : ℝ) * (3 * (d : ℝ) * (1 / 2 : ℝ) ^ s) = 24 * (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ s := by
        dsimp [d]; push_cast; ring
      calc 4 * (n : ℝ) * (Δ s : ℝ) * (shots s : ℝ)
          ≤ (4 * (n : ℝ) * (3 * (d : ℝ) * (1 / 2 : ℝ) ^ s)) *
              (193 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) + 32 * η ^ (-2 : ℤ) * (s : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hΔ_le s hs) (by positivity)) (hshots_le s) (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [h4nd]; ring
    calc ∑ s ∈ Finset.range J, ((4 * n * Δ s * shots s : ℕ) : ℝ)
        ≤ ∑ s ∈ Finset.range J, (24 * (n : ℝ) ^ 2) *
            (193 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) * (1 / 2 : ℝ) ^ s +
              32 * η ^ (-2 : ℤ) * ((s : ℝ) * (1 / 2 : ℝ) ^ s)) := Finset.sum_le_sum hterm
      _ = (24 * (n : ℝ) ^ 2) *
            (193 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) * (∑ s ∈ Finset.range J, (1 / 2 : ℝ) ^ s) +
              32 * η ^ (-2 : ℤ) * (∑ s ∈ Finset.range J, (s : ℝ) * (1 / 2 : ℝ) ^ s)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (24 * (n : ℝ) ^ 2) * (193 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) * 2 + 32 * η ^ (-2 : ℤ) * 2) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (geom_sum_half_le J) (by have := paperLog_pos ((m : ℝ) / ξ); positivity))
              (mul_le_mul_of_nonneg_left (weighted_geom_sum_half_le J) (by positivity))) (by positivity)
      _ ≤ (24 * (n : ℝ) ^ 2) * (450 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have h64 : 32 * η ^ (-2 : ℤ) * 2 ≤ 64 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
              nlinarith only [hpl_ge1, zpow_nonneg hη0.le (-2 : ℤ)]
            linarith only [h64]
      _ ≤ 50000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
            have hnn : 0 ≤ (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) :=
              mul_nonneg (mul_nonneg (sq_nonneg _) (zpow_nonneg hη0.le _)) (paperLog_pos ((m : ℝ) / ξ)).le
            linarith only [hnn,
              show (24 * (n : ℝ) ^ 2) * (450 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) =
                10800 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) by ring,
              show 50000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) =
                50000 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) by ring]
  have hcopies_part2 : ((16 * n * m * sRec + 2 * n * sRec : ℕ) : ℝ) ≤
      150000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
    have hmlogd : (m : ℝ) * Real.log (d : ℝ) ≤ 4 * (n : ℝ) := by
      have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
      have hm_le_sq : (m : ℝ) ≤ Real.sqrt (d : ℝ) := by
        have := Real.sqrt_le_sqrt (by exact_mod_cast hsmall.le : (m : ℝ) ^ 2 ≤ (d : ℝ))
        rwa [Real.sqrt_sq hm_pos.le] at this
      have hlog_sq : Real.log (d : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
        have heq : Real.log (d : ℝ) = 2 * Real.log (Real.sqrt (d : ℝ)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt hd_pos.le]
        rw [heq]; linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
      calc (m : ℝ) * Real.log (d : ℝ)
          ≤ Real.sqrt (d : ℝ) * (2 * Real.sqrt (d : ℝ)) :=
            mul_le_mul hm_le_sq hlog_sq (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))) hsqrt_pos.le
        _ = 2 * (Real.sqrt (d : ℝ)) ^ 2 := by ring
        _ = 2 * (d : ℝ) := by rw [Real.sq_sqrt hd_pos.le]
        _ = 4 * (n : ℝ) := by dsimp [d]; push_cast; ring
    have hmlog_all : (m : ℝ) * Real.log (8 * (d : ℝ) ^ 3 / ξ) ≤ 20 * (n : ℝ) * paperLog ((m : ℝ) / ξ) := by
      have hsplit : Real.log (8 * (d : ℝ) ^ 3 / ξ) = 3 * Real.log (d : ℝ) + Real.log (8 / ξ) := by
        rw [show 8 * (d : ℝ) ^ 3 / ξ = (d : ℝ) ^ 3 * (8 / ξ) by ring,
          Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; rfl
      have h8ξ : Real.log (8 / ξ) ≤ paperLog ((m : ℝ) / ξ) := by
        have hle : 8 / ξ ≤ (m : ℝ) / ξ := div_le_div_of_nonneg_right (by linarith only [hm17_r]) hξ0.le
        calc Real.log (8 / ξ) ≤ Real.log ((m : ℝ) / ξ) := Real.log_le_log (by positivity) hle
          _ ≤ paperLog ((m : ℝ) / ξ) * Real.log 2 := log_le_paperLog_mul_log_two
          _ ≤ paperLog ((m : ℝ) / ξ) := by nlinarith only [hln2, paperLog_pos ((m : ℝ) / ξ)]
      have hm_le_n : (m : ℝ) ≤ 2 * (n : ℝ) := by
        have h1 : (m : ℝ) ^ 2 < 2 * (n : ℝ) := by exact_mod_cast hsmall
        nlinarith only [h1, hm17_r]
      rw [hsplit, mul_add]
      have h1 : (m : ℝ) * (3 * Real.log (d : ℝ)) ≤ 12 * (n : ℝ) * paperLog ((m : ℝ) / ξ) := by
        have h3 : (m : ℝ) * (3 * Real.log (d : ℝ)) ≤ 12 * (n : ℝ) := by linarith only [hmlogd]
        have hmul := mul_le_mul_of_nonneg_left hpl_ge1 (show (0 : ℝ) ≤ 12 * (n : ℝ) by positivity)
        linarith only [h3, hmul]
      have h2 : (m : ℝ) * Real.log (8 / ξ) ≤ 2 * (n : ℝ) * paperLog ((m : ℝ) / ξ) :=
        mul_le_mul hm_le_n h8ξ (Real.log_nonneg (by rw [one_le_div hξ0]; linarith only [hξ1])) (by positivity)
      have hnp : 0 ≤ (n : ℝ) * paperLog ((m : ℝ) / ξ) :=
        mul_nonneg (Nat.cast_nonneg n) (paperLog_pos ((m : ℝ) / ξ)).le
      linarith only [h1, h2, hnp]
    have hsRec_le : (sRec : ℝ) ≤ 2 * η ^ (-2 : ℤ) * Real.log (8 * (d : ℝ) ^ 3 / ξ) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (Real.log_nonneg (by
        rw [one_le_div hξ0]
        have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
        linarith only [hd3, hξ1]))))
    have h18_le : (16 * (n : ℝ) * (m : ℝ) + 2 * (n : ℝ)) ≤ 18 * (n : ℝ) * (m : ℝ) := by
      have hmn : 2 * (n : ℝ) ≤ 2 * (n : ℝ) * (m : ℝ) := by nlinarith only [hn_pos, hm17_r]
      linarith only [hmn]
    have hm_le_2n : (m : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : (m : ℝ) ^ 2 < 2 * (n : ℝ) := by exact_mod_cast hsmall
      nlinarith only [h1, hm17_r]
    push_cast
    calc 16 * (n : ℝ) * (m : ℝ) * (sRec : ℝ) + 2 * (n : ℝ) * (sRec : ℝ)
        = (16 * (n : ℝ) * (m : ℝ) + 2 * (n : ℝ)) * (sRec : ℝ) := by ring
      _ ≤ (18 * (n : ℝ) * (m : ℝ)) * (2 * η ^ (-2 : ℤ) * Real.log (8 * (d : ℝ) ^ 3 / ξ) + 1) :=
          mul_le_mul h18_le hsRec_le (Nat.cast_nonneg _) (by positivity)
      _ = 36 * (n : ℝ) * η ^ (-2 : ℤ) * ((m : ℝ) * Real.log (8 * (d : ℝ) ^ 3 / ξ)) + 18 * (n : ℝ) * (m : ℝ) := by ring
      _ ≤ 36 * (n : ℝ) * η ^ (-2 : ℤ) * (20 * (n : ℝ) * paperLog ((m : ℝ) / ξ)) + 18 * (n : ℝ) * (2 * (n : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hmlog_all (by positivity)) (mul_le_mul_of_nonneg_left hm_le_2n (by positivity))
      _ = 720 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) + 36 * (n : ℝ) ^ 2 := by ring
      _ ≤ 150000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
          have h1 : 36 * (n : ℝ) ^ 2 ≤ 36 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) := by
            have hge1 : 1 ≤ η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by nlinarith only [hη2_ge1, hpl_ge1]
            nlinarith only [hge1, sq_nonneg (n : ℝ)]
          have hnn : 0 ≤ (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) :=
            mul_nonneg (mul_nonneg (sq_nonneg _) (zpow_nonneg hη0.le _)) (paperLog_pos ((m : ℝ) / ξ)).le
          linarith only [h1, hnn,
            show 150000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) =
              150000 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) by ring]
  rw [Nat.cast_add]; linarith only [hcopies_part1, hcopies_part2]

private theorem row1FixedIndexSched_prune {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hsmall : (Nat.ceil (16 / η ^ 2)) ^ 2 < 2 * n) :
    let m : ℕ := Nat.ceil (16 / η ^ 2)
    ∃ (N : ℕ) (S : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1),
      (N : ℝ) ≤ 200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) ∧
      S.Bounded N ((2 * n) ^ 3 + 1) (64 * (2 * n) ^ 3 * (N + 1)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) ≥ 1 - ξ := by
  classical
  intro m
  have hn_pos : (0 : ℝ) < n := by positivity
  have hη2_eq : η ^ (-2 : ℤ) = 1 / η ^ 2 := by rw [_root_.zpow_neg, zpow_ofNat, one_div]
  have hm_ge17 : 17 ≤ m := by
    have hlt : (16 : ℝ) < 16 / η ^ 2 := by rw [lt_div_iff₀ (pow_pos hη0 2)]; nlinarith only [hη0, hη1]
    have : (16 : ℝ) < (m : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil _)
    have : (16 : ℕ) < m := by exact_mod_cast this
    omega
  have hm17_r : (17 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge17
  have hm_pos : (0 : ℝ) < m := by positivity
  let d : ℕ := 2 * n
  let J : ℕ := (Nat.clog 2 d + 1) / 2
  let t_s : ℕ → ℕ := fun s => Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)
  let Δ : ℕ → ℕ := fun s => if s = 0 then d else m + t_s s
  let p_s : ℕ → ℝ := fun s => ξ / ((2 : ℝ) ^ (10 + s) * (m : ℝ) ^ 3)
  let shots : ℕ → ℕ := fun s => Nat.ceil (32 * η ^ (-2 : ℤ) * Real.log (2 / p_s s))
  let sRec : ℕ := Nat.ceil (2 * η ^ (-2 : ℤ) * Real.log (8 * (d : ℝ) ^ 3 / ξ))
  have hd_gt289 : 289 < d := by
    have h289 : 289 ≤ m ^ 2 := by simpa using Nat.pow_le_pow_left hm_ge17 2
    have hsm : m ^ 2 < d := hsmall
    omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hps_pos : ∀ s, 0 < p_s s := fun s => by dsimp [p_s]; positivity
  have hps_lt1 : ∀ s, p_s s < 1 := fun s => by
    dsimp [p_s]; rw [div_lt_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (10 + s) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hm17_r])
    nlinarith only [h1, h2, hξ1]
  have hshots_pos : ∀ s, 0 < shots s := fun s =>
    Nat.ceil_pos.mpr (mul_pos (by positivity) (Real.log_pos (by rw [one_lt_div (hps_pos s)]; linarith [hps_lt1 s])))
  have hsRec_pos : 0 < sRec :=
    Nat.ceil_pos.mpr (mul_pos (by positivity) (Real.log_pos (by
      rw [one_lt_div hξ0]
      have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
      linarith only [hd3, hξ1])))
  have hexp_s : ∀ s, 2 * Real.exp (-(shots s : ℝ) * (η / 4) ^ 2 / 2) ≤ p_s s := by
    intro s
    have hge : 32 * η ^ (-2 : ℤ) * Real.log (2 / p_s s) ≤ (shots s : ℝ) := Nat.le_ceil _
    have harg : -(shots s : ℝ) * (η / 4) ^ 2 / 2 ≤ -Real.log (2 / p_s s) := by
      have hmul := mul_le_mul_of_nonneg_right hge (div_nonneg (sq_nonneg (η / 4)) zero_le_two)
      have hsimp : 32 * η ^ (-2 : ℤ) * Real.log (2 / p_s s) * ((η / 4) ^ 2 / 2) = Real.log (2 / p_s s) := by
        rw [hη2_eq]; field_simp [hη0.ne']; ring
      linarith only [hmul, hsimp]
    calc 2 * Real.exp (-(shots s : ℝ) * (η / 4) ^ 2 / 2)
        ≤ 2 * Real.exp (-Real.log (2 / p_s s)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) zero_le_two
      _ = 2 * (2 / p_s s)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two (hps_pos s))]
      _ = p_s s := by field_simp [(hps_pos s).ne']
  have hexp_rec : 2 * Real.exp (-(sRec : ℝ) * η ^ 2 / 2) ≤ ξ / (4 * (2 * (n : ℝ)) ^ 3) := by
    have hd_eq : (d : ℝ) = 2 * (n : ℝ) := by dsimp [d]; push_cast; ring
    have hge : 2 * η ^ (-2 : ℤ) * Real.log (8 * (d : ℝ) ^ 3 / ξ) ≤ (sRec : ℝ) := Nat.le_ceil _
    have harg : -(sRec : ℝ) * η ^ 2 / 2 ≤ -Real.log (8 * (d : ℝ) ^ 3 / ξ) := by
      have hmul := mul_le_mul_of_nonneg_right hge (div_nonneg (sq_nonneg η) zero_le_two)
      have hsimp : 2 * η ^ (-2 : ℤ) * Real.log (8 * (d : ℝ) ^ 3 / ξ) * (η ^ 2 / 2) =
          Real.log (8 * (d : ℝ) ^ 3 / ξ) := by rw [hη2_eq]; field_simp [hη0.ne']
      linarith only [hmul, hsimp]
    calc 2 * Real.exp (-(sRec : ℝ) * η ^ 2 / 2)
        ≤ 2 * Real.exp (-Real.log (8 * (d : ℝ) ^ 3 / ξ)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) zero_le_two
      _ = 2 * (8 * (d : ℝ) ^ 3 / ξ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = ξ / (4 * (d : ℝ) ^ 3) := by field_simp [hξ0.ne', hd_pos.ne']; ring
      _ = ξ / (4 * (2 * (n : ℝ)) ^ 3) := by rw [hd_eq]
  let Sprune := pruneRoundsSched H i hi Δ shots hshots_pos η J
  let Srec : Finset (Finset (Fin (2 * n))) × Bool → Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1
    | (_, true) => .halt (fun _ => 0) 0
    | (S, false) =>
        Table3Schedule.schedBind (measureSingletonsSched H i hi sRec hsRec_pos) fun estSing =>
          Table3Schedule.schedMap
            (fun estTrip T => if T ∈ singletonsAt n i then estSing T else estTrip T)
            (8 * (2 * n) ^ 3)
            (recoveryTriplesSched H i hi S m sRec hsRec_pos)
  let Sfull := Table3Schedule.schedBind Sprune Srec
  let Ntot : ℕ := (∑ s ∈ Finset.range J, 4 * n * Δ s * shots s) + (16 * n * m * sRec + 2 * n * sRec)
  have hcopies_bound : (Ntot : ℝ) ≤ 200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) :=
    row1Prune_copies_le hn hη0 hη1 hξ0 hξ1 hsmall
  have hBfull : Sfull.Bounded Ntot ((2 * n) ^ 3 + 1) (64 * (2 * n) ^ 3 * (Ntot + 1)) := by
    have hBp := pruneRoundsSched_bounded H i hi Δ shots hshots_pos η J
    have hBr : ∀ st, (Srec st).Bounded (2 * n * sRec + 16 * n * m * sRec) ((2 * n) ^ 3 + 1)
        ((2 * n * (8 * (sRec + 1)) + 8 * (2 * n)) +
          ((16 * n * m * (8 * (2 * n) ^ 3 * (sRec + 1)) + 24 * (2 * n) ^ 3) + 8 * (2 * n) ^ 3)) := by
      rintro ⟨S, b⟩; cases b
      · dsimp only [Srec]
        simpa only [max_self] using Table3Schedule.schedBind_bounded
          (measureSingletonsSched_bounded H i hi sRec hsRec_pos)
          (fun estSing => Table3Schedule.schedMap_bounded
            (fun estTrip T => if T ∈ singletonsAt n i then estSing T else estTrip T)
            (8 * (2 * n) ^ 3) (recoveryTriplesSched_bounded H i hi S m sRec hsRec_pos))
      · exact Nat.zero_le _
    refine (Table3Schedule.schedBind_bounded hBp hBr).mono (by dsimp [Ntot]; omega) (by rw [max_self]) ?_
    have hprune_p : ∑ s ∈ Finset.range J, (4 * n * Δ s * (8 * (2 * n) ^ 3 * (shots s + 1)) + 16 * (2 * n) ^ 3) ≤
        32 * (2 * n) ^ 3 * (∑ s ∈ Finset.range J, 4 * n * Δ s * shots s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      have hsh : shots s + 1 ≤ 2 * shots s := by have := hshots_pos s; omega
      have hΔ1 : 1 ≤ Δ s := by dsimp only [Δ]; split_ifs <;> omega
      have h1 : 1 ≤ 4 * n * Δ s * shots s := by
        have hsp := hshots_pos s
        have h4n : 1 ≤ 4 * n * Δ s := by
          calc 1 = 1 * 1 := by ring
            _ ≤ (4 * n) * Δ s := Nat.mul_le_mul (by omega) hΔ1
        calc 1 = 1 * 1 := by ring
          _ ≤ (4 * n * Δ s) * shots s := Nat.mul_le_mul h4n hsp
      have h2 : 4 * n * Δ s * (8 * (2 * n) ^ 3 * (shots s + 1)) ≤
          16 * (2 * n) ^ 3 * (4 * n * Δ s * shots s) := by
        calc 4 * n * Δ s * (8 * (2 * n) ^ 3 * (shots s + 1))
            ≤ 4 * n * Δ s * (8 * (2 * n) ^ 3 * (2 * shots s)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsh)
          _ = 16 * (2 * n) ^ 3 * (4 * n * Δ s * shots s) := by ring
      have h3 : 16 * (2 * n) ^ 3 ≤ 16 * (2 * n) ^ 3 * (4 * n * Δ s * shots s) :=
        Nat.le_mul_of_pos_right _ (by omega)
      calc 4 * n * Δ s * (8 * (2 * n) ^ 3 * (shots s + 1)) + 16 * (2 * n) ^ 3
          ≤ 16 * (2 * n) ^ 3 * (4 * n * Δ s * shots s) + 16 * (2 * n) ^ 3 * (4 * n * Δ s * shots s) :=
            Nat.add_le_add h2 h3
        _ = 32 * (2 * n) ^ 3 * (4 * n * Δ s * shots s) := by ring
    have hrec_p : (2 * n * (8 * (sRec + 1)) + 8 * (2 * n)) +
        ((16 * n * m * (8 * (2 * n) ^ 3 * (sRec + 1)) + 24 * (2 * n) ^ 3) + 8 * (2 * n) ^ 3) ≤
        32 * (2 * n) ^ 3 * (16 * n * m * sRec + 2 * n * sRec) + 40 * (2 * n) ^ 3 := by
      have hsh : sRec + 1 ≤ 2 * sRec := by omega
      have h2n_le : 2 * n ≤ (2 * n) ^ 3 := by
        calc 2 * n = (2 * n) * 1 := by ring
          _ ≤ (2 * n) * (2 * n) ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 (2 * n) (by omega))
          _ = (2 * n) ^ 3 := by ring
      have ha : 2 * n * (8 * (sRec + 1)) ≤ 16 * (2 * n) ^ 3 * (2 * n * sRec) := by
        have h0 : 2 * n * (8 * (sRec + 1)) ≤ 16 * (2 * n * sRec) := by
          calc 2 * n * (8 * (sRec + 1)) ≤ 2 * n * (8 * (2 * sRec)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 8 hsh)
            _ = 16 * (2 * n * sRec) := by ring
        have h1 : 1 ≤ (2 * n) ^ 3 := Nat.one_le_pow 3 (2 * n) (by omega)
        calc 2 * n * (8 * (sRec + 1)) ≤ 16 * (2 * n * sRec) := h0
          _ = 16 * (1 * (2 * n * sRec)) := by ring
          _ ≤ 16 * ((2 * n) ^ 3 * (2 * n * sRec)) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ h1)
          _ = 16 * (2 * n) ^ 3 * (2 * n * sRec) := by ring
      have hb : 16 * n * m * (8 * (2 * n) ^ 3 * (sRec + 1)) ≤ 16 * (2 * n) ^ 3 * (16 * n * m * sRec) := by
        calc 16 * n * m * (8 * (2 * n) ^ 3 * (sRec + 1))
            ≤ 16 * n * m * (8 * (2 * n) ^ 3 * (2 * sRec)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsh)
          _ = 16 * (2 * n) ^ 3 * (16 * n * m * sRec) := by ring
      set B3 := (2 * n) ^ 3
      set A1 := 16 * n * m * sRec
      set A2 := 2 * n * sRec
      have h8 : 8 * (2 * n) ≤ 8 * B3 := Nat.mul_le_mul_left 8 h2n_le
      calc (2 * n * (8 * (sRec + 1)) + 8 * (2 * n)) + ((16 * n * m * (8 * B3 * (sRec + 1)) + 24 * B3) + 8 * B3)
          ≤ (16 * B3 * A2 + 8 * B3) + ((16 * B3 * A1 + 24 * B3) + 8 * B3) := by omega
        _ = 16 * B3 * (A1 + A2) + 40 * B3 := by ring
        _ ≤ 32 * B3 * (A1 + A2) + 40 * B3 := by
            have := Nat.mul_le_mul_right (A1 + A2) (Nat.mul_le_mul_right B3 (by omega : 16 ≤ 32))
            omega
    set B3 := (2 * n) ^ 3
    set N1 := ∑ s ∈ Finset.range J, 4 * n * Δ s * shots s
    set N2 := 16 * n * m * sRec + 2 * n * sRec
    have htot_p : 32 * B3 * N1 + (32 * B3 * N2 + 40 * B3) ≤ 64 * B3 * (N1 + N2 + 1) := by
      calc 32 * B3 * N1 + (32 * B3 * N2 + 40 * B3)
          = B3 * (32 * N1 + 32 * N2 + 40) := by ring
        _ ≤ B3 * (64 * (N1 + N2 + 1)) := Nat.mul_le_mul_left B3 (by omega)
        _ = 64 * B3 * (N1 + N2 + 1) := by ring
    exact (Nat.add_le_add hprune_p hrec_p).trans htot_p
  refine ⟨Ntot, Sfull, hcopies_bound, hBfull, ?_⟩
  intro ρ
  rw [ge_iff_le]
  let Pprune := pruneRoundsProtocol H i hi Δ shots hshots_pos η J
  let Prec := fun st => (Srec st).toIdeal
  have hSfull_eq : Sfull.toIdeal = protocolBind Pprune Prec := by
    dsimp only [Sfull, Sprune]
    rw [Table3Schedule.schedBind_toIdeal, pruneRoundsSched_toIdeal]
  rw [probEvent_protocol_eq hSfull_eq _ (fun est : Finset (Fin (2 * n)) → ℝ =>
      ∀ T, (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
        |est T - H.componentZ ρ i T| ≤ η)]
  obtain ⟨_, hBpair, C, W, hC_card, hW_sub, hW_card, hWitness⟩ := single_witness_structure H i ρ hη0 hη1
  let Bset : Finset (Finset (Fin (2 * n))) :=
    (triplesAt n i).filter (fun e => η / 4 ≤ |H.componentZ ρ i (insert i e)|)
  let badPrune : (Finset (Finset (Fin (2 * n))) × Bool) → Prop := fun st =>
    st.2 = true ∨ ¬ (st.1 ⊆ Bset) ∨ ¬ (W ⊆ st.1)
  let badFinal : (Finset (Fin (2 * n)) → ℝ) → Prop := fun est =>
    ∃ T, (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) ∧
      η < |est T - H.componentZ ρ i T|
  have hcompl : 1 - probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolBind Pprune Prec)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∀ T, (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
        |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolBind Pprune Prec)
        (AdaptiveBatchProtocol.iidSupply ρ)) (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) := by
    rw [← probEvent_compl]; congr 1; funext t; apply propext
    simp only [badFinal, not_forall, not_le]
    exact exists_congr fun T => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  suffices hbad : probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolBind Pprune Prec)
      (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ by linarith only [hcompl, hbad]
  have hPrune_fail : probEvent (AdaptiveBatchProtocol.transcriptLaw Pprune (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => badPrune (AdaptiveBatchProtocol.transcriptOut t)) ≤ 3 * ξ / 8 :=
    row1Prune_phase_fail_le H i hi hη0 hη1 hξ0 hξ1 hsmall ρ W hBpair hW_sub hW_card
      Δ shots hshots_pos (fun s => by dsimp only [Δ, d, t_s]; split_ifs <;> simp [m]) hexp_s
  have hRec_fail : ∀ st, ¬ badPrune st →
      probEvent (AdaptiveBatchProtocol.transcriptLaw (Prec st) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 2 := by
    rintro ⟨S, b⟩ hgood
    have hb : b = false := Bool.eq_false_iff.mpr fun h => hgood (Or.inl h)
    subst hb
    have hSB : S ⊆ Bset := by by_contra h; exact hgood (Or.inr (Or.inl h))
    have hWS : W ⊆ S := by by_contra h; exact hgood (Or.inr (Or.inr h))
    have hsubT : S ⊆ triplesAt n i := hSB.trans (Finset.filter_subset _ _)
    have hcapS : pairCapOk S m := fun u v huv =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hSB)).trans (hBpair u v huv)
    obtain ⟨hMC, hHcov⟩ := hWitness S hSB hWS
    have hMle : (Finset.univ.filter (fun v : Fin (2 * n) => 3 * m ^ 2 < (S.filter (fun e => v ∈ e)).card)).card ≤
        3 * m := (Finset.card_le_card hMC).trans hC_card
    have hPrec_eq : Prec (S, false) =
        protocolBind (measureSingletonsProtocol H i hi sRec hsRec_pos) fun estSing =>
          protocolMap (fun estTrip T => if T ∈ singletonsAt n i then estSing T else estTrip T)
            (recoveryTriplesProtocol H i hi S m sRec hsRec_pos) := by
      dsimp only [Prec, Srec]
      rw [Table3Schedule.schedBind_toIdeal, measureSingletonsSched_toIdeal]
      congr 1; funext estSing
      rw [Table3Schedule.schedMap_toIdeal, recoveryTriplesSched_toIdeal]
    rw [probEvent_protocol_eq hPrec_eq _ badFinal]
    let badSing : (Finset (Fin (2 * n)) → ℝ) → Prop := fun est =>
      ∃ T ∈ singletonsAt n i, η < |est T - H.componentZ ρ i T|
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := mul_pos zero_lt_two hn_pos
    have hSing : probEvent (AdaptiveBatchProtocol.transcriptLaw
          (measureSingletonsProtocol H i hi sRec hsRec_pos) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badSing (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 4 := by
      calc _ ≤ (2 * (n : ℝ)) * (2 * Real.exp (-(sRec : ℝ) * η ^ 2 / 2)) :=
            measureSingletonsProtocol_fail_le H i hi sRec hsRec_pos ρ hη0.le
        _ ≤ (2 * (n : ℝ)) * (ξ / (4 * (2 * (n : ℝ)) ^ 3)) := mul_le_mul_of_nonneg_left hexp_rec h2n_pos.le
        _ ≤ ξ / 4 := by
            have h2n_ge4 : (4 : ℝ) ≤ 2 * (n : ℝ) := by
              have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            have hd1 : 2 * (n : ℝ) ≤ (2 * (n : ℝ)) ^ 3 := by nlinarith only [h2n_ge4, sq_nonneg (2 * (n : ℝ))]
            rw [mul_div_assoc', div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos h2n_pos 3)) (by norm_num)]
            nlinarith only [hd1, hξ0]
    have hTrip : ∀ estSing, ¬ badSing estSing →
        probEvent (AdaptiveBatchProtocol.transcriptLaw
          (protocolMap (fun estTrip T => if T ∈ singletonsAt n i then estSing T else estTrip T)
            (recoveryTriplesProtocol H i hi S m sRec hsRec_pos))
          (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 4 := by
      intro estSing hgoodS
      rw [probEvent_protocolMap (E := badFinal)]
      refine (probEvent_mono _
          (F := fun t => ∃ e ∈ triplesAt n i, η < |(AdaptiveBatchProtocol.transcriptOut t) (insert i e) -
            H.componentZ ρ i (insert i e)|) ?_).trans ?_
      · rintro t ⟨T, hT1 | ⟨e, heT, rfl⟩, hTbad⟩
        · exfalso; simp only [hT1, ↓reduceIte] at hTbad; exact hgoodS ⟨T, hT1, hTbad⟩
        · have hnotS : insert i e ∉ singletonsAt n i := by
            intro hS; rcases Finset.mem_image.mp hS with ⟨j, hj, heq⟩
            have h1 : (insert i e).card = 4 := by
              rw [Finset.card_insert_of_notMem (triplesAt_mem_iff.mp heT).2, (triplesAt_mem_iff.mp heT).1]
            have h2 : ({i, j} : Finset (Fin (2 * n))).card = 2 := Finset.card_pair (Finset.mem_erase.mp hj).1.symm
            rw [← heq] at h1; omega
          simp only [hnotS, ↓reduceIte] at hTbad; exact ⟨e, heT, hTbad⟩
      · have hrec := recoveryTriplesProtocol_fail_le H i hi S m sRec hsRec_pos ρ hη0.le
          hsubT hcapS hMle (fun e heT hHz => hHcov e (Finset.mem_filter.mpr ⟨heT, hHz⟩))
        calc _ ≤ (2 * (n : ℝ)) ^ 3 * (2 * Real.exp (-(sRec : ℝ) * η ^ 2 / 2)) := hrec
          _ ≤ (2 * (n : ℝ)) ^ 3 * (ξ / (4 * (2 * (n : ℝ)) ^ 3)) :=
              mul_le_mul_of_nonneg_left hexp_rec (pow_nonneg h2n_pos.le 3)
          _ = ξ / 4 := by field_simp [h2n_pos.ne']
    have hc := probEvent_protocolBind_le _ _ (AdaptiveBatchProtocol.iidSupply ρ)
      badSing badFinal (div_nonneg hξ0.le (by norm_num)) hSing hTrip
    linarith only [hc]
  have hcomb := probEvent_protocolBind_le Pprune Prec (AdaptiveBatchProtocol.iidSupply ρ)
    badPrune badFinal (div_nonneg hξ0.le zero_le_two) hPrune_fail hRec_fail
  linarith only [hcomb, hξ0]

/-- Explicit `Table3Schedule` lift of `pool_single_fixed_index` (`B = 1`). -/
theorem row1FixedIndexSched_exists {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    let m : ℕ := Nat.ceil (16 / η ^ 2)
    ∃ (N : ℕ) (S : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1),
      (N : ℝ) ≤ 200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) ∧
      S.Bounded N ((2 * n) ^ 3 + 1) (64 * (2 * n) ^ 3 * (N + 1)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) ≥ 1 - ξ := by
  by_cases hsmall : 2 * n ≤ (Nat.ceil (16 / η ^ 2)) ^ 2
  · exact row1FixedIndexSched_small hn H i hi hη0 hη1 hξ0 hξ1 hsmall
  · exact row1FixedIndexSched_prune hn H i hi hη0 hη1 hξ0 hξ1 (not_le.mp hsmall)

/-- Explicit `Table3Schedule` lift of `pool_single_full_list_ub` (`B = 1`, word error `≤ ε / 2`). -/
theorem row1FullListWordSched_exists {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    ∃ (N : ℕ) (S : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1),
      (N : ℝ) ≤ 10 ^ 9 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ) ∧
      S.Bounded N ((2 * n) ^ 3 + 1) (128 * (2 * n) ^ 4 * (N + 1)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
            |(AdaptiveBatchProtocol.transcriptOut t) T -
              gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2) ≥ 1 - δ := by
  intro L s
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hLn : (n : ℝ) ≤ L
  · have hs : s = (n : ℝ) := min_eq_left hLn
    obtain ⟨N, S, hN, hBS, hprob⟩ := randomMatchingSched_ub hn H hlam hε hL hδ0 hδ1
    refine ⟨N, S, ?_, hBS.mono le_rfl le_rfl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))), hprob⟩
    rw [hs]
    have hmono : paperLog ((n : ℝ) / δ) ≤ paperLog ((2 + (n : ℝ)) / δ) :=
      paperLog_mono (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ0.le)
    have hpl := paperLog_pos ((2 + (n : ℝ)) / δ)
    have h1 := mul_le_mul_of_nonneg_left hmono (show 0 ≤ 256 * (n : ℝ) ^ 2 * L ^ 2 by positivity)
    have hnn : 0 ≤ (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + (n : ℝ)) / δ) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hpl.le
    linarith [hN, h1,
      show 256 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + (n : ℝ)) / δ) =
        256 * ((n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + (n : ℝ)) / δ)) by ring,
      show (10 : ℝ) ^ 9 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + (n : ℝ)) / δ) =
        1000000000 * ((n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + (n : ℝ)) / δ)) by ring]
  · push Not at hLn
    have hs : s = L := min_eq_right hLn.le
    have hchoice : ∀ i : Fin (2 * n),
        ∃ (Ni : ℕ) (Si : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1),
          (Ni : ℝ) ≤ (if 0 < H.commonWeight i ∧ H.poolTol ε i < 1 then
            200000 * (n : ℝ) ^ 2 * (H.poolTol ε i) ^ (-2 : ℤ) *
              paperLog ((Nat.ceil (16 / (H.poolTol ε i) ^ 2) : ℝ) / H.poolFail δ i) else 0) ∧
          Si.Bounded Ni ((2 * n) ^ 3 + 1) (64 * (2 * n) ^ 3 * (Ni + 1)) ∧
          ∀ ρ : MState (QubitVec n),
            probEvent (Si.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => ∀ T : Finset (Fin (2 * n)),
                (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
                |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤
                  if 0 < H.commonWeight i then H.poolTol ε i else 0) ≥
              1 - H.poolFail δ i := by
      intro i
      by_cases hact : 0 < H.commonWeight i ∧ H.poolTol ε i < 1
      · have hξ0 : 0 < H.poolFail δ i := by
          unfold FermionicObjective.poolFail; have := H.commonWeight_nonneg i; positivity
        have hξ1 : H.poolFail δ i < 1 := by
          unfold FermionicObjective.poolFail
          have hu_le := H.commonWeight_le_lambdaH i
          have h1 : δ / (4 * (n : ℝ)) ≤ δ / 8 := div_le_div_of_nonneg_left hδ0.le (by norm_num) (by linarith)
          have h2 : δ * H.commonWeight i / (8 * H.lambdaH) ≤ δ / 8 := by
            calc δ * H.commonWeight i / (8 * H.lambdaH) ≤ δ * H.lambdaH / (8 * H.lambdaH) := by gcongr
              _ = δ / 8 := by field_simp [hlam.ne']
          linarith
        have hη0 : 0 < H.poolTol ε i := by unfold FermionicObjective.poolTol; exact div_pos hε (by linarith [hact.1])
        obtain ⟨Ni, Si, hNi, hBi, hprob⟩ := row1FixedIndexSched_exists hn H i hact.1 hη0 hact.2 hξ0 hξ1
        refine ⟨Ni, Si, by simp only [hact, and_self, ↓reduceIte]; exact hNi, hBi, fun ρ => ?_⟩
        simpa [hact.1] using hprob ρ
      · refine ⟨0, .halt (fun _ => 0) 0, by simp [hact], Nat.zero_le _, fun ρ => ?_⟩
        have hξ0 : 0 ≤ H.poolFail δ i := by
          unfold FermionicObjective.poolFail; have := H.commonWeight_nonneg i; positivity
        have hdet : ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(0 : ℝ) - H.componentZ ρ i T| ≤ if 0 < H.commonWeight i then H.poolTol ε i else 0 := by
          intro T _
          by_cases hui : 0 < H.commonWeight i
          · simp only [hui, ↓reduceIte, zero_sub, abs_neg]
            have hge1 : 1 ≤ H.poolTol ε i := by by_contra hlt; push Not at hlt; exact hact ⟨hui, hlt⟩
            have hz_le1 : |H.componentZ ρ i T| ≤ 1 := by
              have h1 := H.componentZ_anticomm_sum_sq_le_one ρ i {T} (fun _ h1 _ h2 hne =>
                False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
              simp only [Finset.sum_singleton] at h1
              have hsq : |H.componentZ ρ i T| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
              nlinarith [abs_nonneg (H.componentZ ρ i T)]
            exact hz_le1.trans hge1
          · have hu0 : H.commonWeight i = 0 := le_antisymm (not_lt.mp hui) (H.commonWeight_nonneg i)
            simp [FermionicObjective.componentZ, hu0]
        rw [ge_iff_le,
          probEvent_protocol_eq (show (Table3Schedule.halt (H := H) (B := 1)
              (fun _ : Finset (Fin (2 * n)) => (0 : ℝ)) 0).toIdeal =
              AdaptiveBatchProtocol.halt (fun _ : Finset (Fin (2 * n)) => (0 : ℝ)) from rfl) _
            (fun est : Finset (Fin (2 * n)) → ℝ =>
              ∀ T : Finset (Fin (2 * n)), (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
                |est T - H.componentZ ρ i T| ≤ if 0 < H.commonWeight i then H.poolTol ε i else 0),
          probEvent_halt (E := fun est : Finset (Fin (2 * n)) → ℝ =>
            ∀ T : Finset (Fin (2 * n)), (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
              |est T - H.componentZ ρ i T| ≤ if 0 < H.commonWeight i then H.poolTol ε i else 0),
          ite_eq_left hdet]
        linarith
    choose Ni Si hNi hBi hprob_i using hchoice
    let Scomb : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1 :=
      Table3Schedule.schedMap (fun zEst T => ∑ i ∈ T, H.commonWeight i * zEst i T)
        (16 * (2 * n) ^ 4) (Table3Schedule.schedSeqFin Si)
    refine ⟨∑ i : Fin (2 * n), Ni i, Scomb, ?_, ?_,
      assembleWordSchedules_prob_ge hn H hlam hε hδ0 Si hprob_i (16 * (2 * n) ^ 4)⟩
    · rw [hs, Nat.cast_sum]
      have hlog_mi : ∀ i : Fin (2 * n), 0 < H.commonWeight i → H.poolTol ε i < 1 →
          paperLog ((Nat.ceil (16 / (H.poolTol ε i) ^ 2) : ℝ) / H.poolFail δ i) ≤
            15 * paperLog ((2 + L) / δ) := by
        intro i hui hηlt1
        have hη0 : 0 < H.poolTol ε i := by unfold FermionicObjective.poolTol; exact div_pos hε (by linarith)
        have hξ0 : 0 < H.poolFail δ i := by unfold FermionicObjective.poolFail; have := H.commonWeight_nonneg i; positivity
        have hξ1 : H.poolFail δ i < 1 := by
          unfold FermionicObjective.poolFail
          have hu_le := H.commonWeight_le_lambdaH i
          have h1 : δ / (4 * (n : ℝ)) ≤ δ / 8 := div_le_div_of_nonneg_left hδ0.le (by norm_num) (by linarith)
          have h2 : δ * H.commonWeight i / (8 * H.lambdaH) ≤ δ / 8 := by
            calc δ * H.commonWeight i / (8 * H.lambdaH) ≤ δ * H.lambdaH / (8 * H.lambdaH) := by gcongr
              _ = δ / 8 := by field_simp [hlam.ne']
          linarith
        have hprod := H.poolTol_mul_poolFail_ge hε hδ0 hlam i hui
        have hm_le : (Nat.ceil (16 / (H.poolTol ε i) ^ 2) : ℝ) ≤ 17 / (H.poolTol ε i) ^ 2 := by
          have hlt := Nat.ceil_lt_add_one (show 0 ≤ 16 / (H.poolTol ε i) ^ 2 by positivity)
          have h1 : 1 ≤ 1 / (H.poolTol ε i) ^ 2 := by
            rw [one_le_div (pow_pos hη0 2)]; exact pow_le_one₀ hη0.le hηlt1.le
          have hadd : 16 / (H.poolTol ε i) ^ 2 + 1 / (H.poolTol ε i) ^ 2 = 17 / (H.poolTol ε i) ^ 2 := by ring
          linarith
        have hratio : (Nat.ceil (16 / (H.poolTol ε i) ^ 2) : ℝ) / H.poolFail δ i ≤ 17 * (64 * L / δ) ^ 2 := by
          have hden : (δ / (64 * L)) ^ 2 ≤ (H.poolTol ε i) ^ 2 * H.poolFail δ i := by
            have h1 : (δ / (64 * L)) ^ 2 ≤ (H.poolTol ε i * H.poolFail δ i) ^ 2 := pow_le_pow_left₀ (by positivity) hprod 2
            have h2 : (H.poolFail δ i) ^ 2 ≤ H.poolFail δ i := by nlinarith
            rw [mul_pow] at h1; exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
          calc (Nat.ceil (16 / (H.poolTol ε i) ^ 2) : ℝ) / H.poolFail δ i
              ≤ (17 / (H.poolTol ε i) ^ 2) / H.poolFail δ i := div_le_div_of_nonneg_right hm_le hξ0.le
            _ = 17 / ((H.poolTol ε i) ^ 2 * H.poolFail δ i) := by rw [div_div]
            _ ≤ 17 / (δ / (64 * L)) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
            _ = 17 * (64 * L / δ) ^ 2 := by
                have hLpos : 0 < L := by positivity
                field_simp [hδ0.ne', hLpos.ne']
        have hbase_ge3 : (3 : ℝ) ≤ (2 + L) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
        have hpow15 : 17 * (64 * L / δ) ^ 2 ≤ ((2 + L) / δ) ^ 15 := by
          have hconst : (17 * 64 ^ 2 : ℝ) ≤ ((2 + L) / δ) ^ 13 :=
            (by norm_num : (17 * 64 ^ 2 : ℝ) ≤ 3 ^ 13).trans (pow_le_pow_left₀ (by norm_num) hbase_ge3 13)
          have hL2 : (L / δ) ^ 2 ≤ ((2 + L) / δ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ0.le) 2
          calc 17 * (64 * L / δ) ^ 2 = (17 * 64 ^ 2) * (L / δ) ^ 2 := by ring
            _ ≤ ((2 + L) / δ) ^ 13 * ((2 + L) / δ) ^ 2 := mul_le_mul hconst hL2 (by positivity) (by positivity)
            _ = ((2 + L) / δ) ^ 15 := by ring
        have hpl_mono := paperLog_mono (by positivity) (hratio.trans hpow15)
        have hpl_pow : paperLog (((2 + L) / δ) ^ 15) ≤ 15 * paperLog ((2 + L) / δ) := by
          unfold paperLog
          refine max_le (by linarith [le_max_left 1 (Real.logb 2 ((2 + L) / δ))]) ?_
          rw [Real.logb_pow]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
        exact hpl_mono.trans hpl_pow
      have hterm : ∀ i : Fin (2 * n), (Ni i : ℝ) ≤
          200000 * 15 * 64 * (n : ℝ) ^ 2 * (H.commonWeight i / ε) ^ 2 * paperLog ((2 + L) / δ) := by
        intro i; refine (hNi i).trans ?_
        by_cases hact : 0 < H.commonWeight i ∧ H.poolTol ε i < 1
        · simp only [hact, and_self, ↓reduceIte]
          have hη2 : (H.poolTol ε i) ^ (-2 : ℤ) = 64 * (H.commonWeight i / ε) ^ 2 := by
            unfold FermionicObjective.poolTol; rw [_root_.zpow_neg, zpow_ofNat, div_pow, inv_div]
            field_simp [hε.ne']; ring
          rw [hη2]
          have hmul := mul_le_mul_of_nonneg_left (hlog_mi i hact.1 hact.2)
            (show 0 ≤ 200000 * (n : ℝ) ^ 2 * (64 * (H.commonWeight i / ε) ^ 2) by positivity)
          linarith
        · simp only [hact, ↓reduceIte]; have := paperLog_pos ((2 + L) / δ); positivity
      have hsum_u2 : ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 ≤ 4 * L ^ 2 := by
        simp_rw [div_pow, ← Finset.sum_div]
        calc (∑ i : Fin (2 * n), (H.commonWeight i) ^ 2) / ε ^ 2 ≤ (4 * H.lambdaH ^ 2) / ε ^ 2 :=
              div_le_div_of_nonneg_right H.sum_commonWeight_sq_le (by positivity)
          _ = 4 * L ^ 2 := by dsimp [L]; rw [div_pow]; ring
      calc ∑ i : Fin (2 * n), (Ni i : ℝ)
          ≤ ∑ i : Fin (2 * n), 200000 * 15 * 64 * (n : ℝ) ^ 2 * (H.commonWeight i / ε) ^ 2 * paperLog ((2 + L) / δ) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = 200000 * 15 * 64 * (n : ℝ) ^ 2 * paperLog ((2 + L) / δ) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 200000 * 15 * 64 * (n : ℝ) ^ 2 * paperLog ((2 + L) / δ) * (4 * L ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_u2 (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (paperLog_pos _).le)
        _ ≤ 10 ^ 9 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + L) / δ) := by
            have hnn : 0 ≤ (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + L) / δ) :=
              mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (paperLog_pos _).le
            linarith [show 200000 * 15 * 64 * (n : ℝ) ^ 2 * paperLog ((2 + L) / δ) * (4 * L ^ 2) =
                768000000 * ((n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + L) / δ)) by ring,
              show (10 : ℝ) ^ 9 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + L) / δ) =
                1000000000 * ((n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + L) / δ)) by ring]
    · refine (Table3Schedule.schedMap_bounded _ (16 * (2 * n) ^ 4)
        (Table3Schedule.schedSeqFin_bounded Si Ni ((2 * n) ^ 3 + 1)
          (fun i => 64 * (2 * n) ^ 3 * (Ni i + 1)) hBi)).mono le_rfl le_rfl ?_
      have hsum_p : ∑ i : Fin (2 * n), 64 * (2 * n) ^ 3 * (Ni i + 1) =
          64 * (2 * n) ^ 3 * (∑ i : Fin (2 * n), Ni i) + 64 * (2 * n) ^ 4 := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
      rw [hsum_p]
      have h34 : (2 * n) ^ 3 ≤ (2 * n) ^ 4 := by
        calc (2 * n) ^ 3 = (2 * n) ^ 3 * 1 := by ring
          _ ≤ (2 * n) ^ 3 * (2 * n) := Nat.mul_le_mul_left _ (by omega)
          _ = (2 * n) ^ 4 := by ring
      have h1 : 64 * (2 * n) ^ 3 * (∑ i : Fin (2 * n), Ni i) ≤
          128 * (2 * n) ^ 4 * (∑ i : Fin (2 * n), Ni i) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h34)
      have h2 : 64 * (2 * n) ^ 4 + 16 * (2 * n) ^ 4 ≤ 128 * (2 * n) ^ 4 := by omega
      calc 64 * (2 * n) ^ 3 * (∑ i : Fin (2 * n), Ni i) + 64 * (2 * n) ^ 4 + 16 * (2 * n) ^ 4
          ≤ 128 * (2 * n) ^ 4 * (∑ i : Fin (2 * n), Ni i) + 128 * (2 * n) ^ 4 := by omega
        _ = 128 * (2 * n) ^ 4 * (∑ i : Fin (2 * n), Ni i + 1) := by ring

/-- **Table 3 Row 1 Compiled Full-List + `ε`-Optimal Selection Protocol (`B = 1`):**
    ONE genuine `CostedBatchProtocol` (ancilla-free Clifford+T + `pBits`-bit dyadic & Fisher-Yates
    draws, peak width `≤ n`, `0` oracles, polynomial work) outputting BOTH the signed excitation
    gradient list (`≤ ε / 2`) AND the `ε`-optimal selected candidate on the **EXACT SAME transcript
    distribution** with probability `≥ 1 - δ`, using `O(n^2 L^2 paperLog((2 + s) / δ))` copies
    (`s = min(n, L)`). -/
theorem row1FullListCompiled {n : ℕ} (hn : 2 ≤ n)
    {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    let X : ℝ := (n : ℝ) + (Fintype.card H.ι : ℝ) + L + paperLog (1 / δ)
    ∃ (P : CostedBatchProtocol (QubitVec n)
        ((ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc) 1),
      (∀ τ : P.Transcript, (P.transcriptCopies τ : ℝ) ≤
        2 * 10 ^ 10 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ)) ∧
      (∀ τ : P.Transcript, P.transcriptPeakQubits τ ≤ n) ∧
      (∀ τ : P.Transcript, P.transcriptOracleCalls τ = 0) ∧
      (∀ τ : P.Transcript, (P.transcriptWork τ : ℝ) ≤ 10 ^ 32 * X ^ 9) ∧
      ∀ ρ : MState (QubitVec n),
        1 - δ ≤ probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          (∀ c : ExcitationCandidate n isOcc,
            |(CostedBatchProtocol.transcriptOut τ).1 c - c.grad H ρ| ≤ ε / 2) ∧
          (∀ c : ExcitationCandidate n isOcc,
            |c.grad H ρ| ≤ |((CostedBatchProtocol.transcriptOut τ).2).grad H ρ| + ε)) := by
  intro L s X
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hε2 : 0 < ε / 2 := div_pos hε zero_lt_two
  have hL_eq : H.lambdaH / (ε / 2) = 2 * L := by dsimp [L]; field_simp [hε.ne']
  have hL2 : 1 ≤ H.lambdaH / (ε / 2) := by rw [hL_eq]; linarith
  have hδ2_pos : 0 < δ / 2 := div_pos hδ0 zero_lt_two
  have hδ2_lt1 : δ / 2 < 1 := by linarith
  obtain ⟨N, S, hN_raw, hBS, hIdeal⟩ :=
    row1FullListWordSched_exists hn H hlam hε2 hL2 hδ2_pos hδ2_lt1
  have hs_le : min (n : ℝ) (2 * L) ≤ 2 * s := by
    dsimp only [s]
    rcases le_total (n : ℝ) L with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]; exact (min_le_right _ _).trans le_rfl
  have hs_nn : 0 ≤ s := le_min (Nat.cast_nonneg n) (by positivity)
  have hpl_le : paperLog ((2 + min (n : ℝ) (2 * L)) / (δ / 2)) ≤ 3 * paperLog ((2 + s) / δ) := by
    have harg : (2 + min (n : ℝ) (2 * L)) / (δ / 2) ≤ 4 * ((2 + s) / δ) := by
      have hnum : 2 + min (n : ℝ) (2 * L) ≤ 2 * (2 + s) := by linarith
      calc (2 + min (n : ℝ) (2 * L)) / (δ / 2)
          ≤ (2 * (2 + s)) / (δ / 2) := div_le_div_of_nonneg_right hnum hδ2_pos.le
        _ = 4 * ((2 + s) / δ) := by field_simp [hδ0.ne']; ring
    have hpos : 0 < (2 + min (n : ℝ) (2 * L)) / (δ / 2) :=
      div_pos (by linarith [le_min (Nat.cast_nonneg (α := ℝ) n) (by positivity : (0 : ℝ) ≤ 2 * L)]) hδ2_pos
    have h1 := paperLog_mono hpos harg
    have hge1 : (1 : ℝ) ≤ (2 + s) / δ := by rw [one_le_div hδ0]; linarith
    have h2 := paperLog_mul_le (by norm_num : (1 : ℝ) ≤ 4) hge1
    have h4 : paperLog 4 = 2 := by
      rw [paperLog_eq_logb (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    linarith [paperLog_ge_one ((2 + s) / δ)]
  have hN_copy : (N : ℝ) ≤ 2 * 10 ^ 10 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ) := by
    rw [hL_eq] at hN_raw
    have hpl_nn : 0 ≤ paperLog ((2 + s) / δ) := (paperLog_pos _).le
    have hnn : 0 ≤ (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hpl_le (show 0 ≤ (10 : ℝ) ^ 9 * (n : ℝ) ^ 2 * (2 * L) ^ 2 by positivity)
    linarith [hN_raw, h1,
      show (10 : ℝ) ^ 9 * (n : ℝ) ^ 2 * (2 * L) ^ 2 * (3 * paperLog ((2 + s) / δ)) =
        12 * 10 ^ 9 * ((n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ)) by ring,
      show 2 * (10 : ℝ) ^ 10 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ) =
        20 * 10 ^ 9 * ((n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ)) by ring]
  have hN_X5 : (N : ℝ) ≤ (10 ^ 11) * X ^ 5 := by
    have hn_le_X : (n : ℝ) ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι), paperLog_pos (1 / δ)]
    have hL_le_X : L ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι), paperLog_pos (1 / δ)]
    have hs_le_X : s ≤ X := (min_le_left _ _).trans hn_le_X
    have hpl_X : paperLog ((2 + s) / δ) ≤ 5 * X := by
      have h2s1 : (1 : ℝ) ≤ 2 + s := by linarith
      have h1d : (1 : ℝ) ≤ 1 / δ := by rw [one_le_div hδ0]; exact hδ1.le
      have hmul := paperLog_mul_le h2s1 h1d
      rw [show (2 + s) * (1 / δ) = (2 + s) / δ by ring] at hmul
      have h2s_le := paperLog_le_two_mul h2s1
      have hpld : paperLog (1 / δ) ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
      have hX4 : (4 : ℝ) ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι), paperLog_ge_one (1 / δ)]
      linarith
    have h1 : (n : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hn_le_X 2
    have h2 : L ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hL_le_X 2
    have hprod := mul_le_mul (mul_le_mul h1 h2 (sq_nonneg L) (sq_nonneg X)) hpl_X (paperLog_pos _).le (by positivity)
    linarith [hN_copy, mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 2 * 10 ^ 10),
      show 2 * (10 : ℝ) ^ 10 * (X ^ 2 * X ^ 2 * (5 * X)) = 10 ^ 11 * X ^ 5 by ring]
  have hIdeal4 : ∀ ρ, probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
        |(AdaptiveBatchProtocol.transcriptOut t) T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 4) ≥ 1 - δ / 2 := by
    intro ρ; simpa [show (ε / 2) / 2 = ε / 4 by ring] using hIdeal ρ
  obtain ⟨P, hcop, hpk, hor, hwk, hacc⟩ :=
    compileWordScheduleToFullListAndArgmax hn hne H hε hL hδ0 hδ1 (by norm_num : (1 : ℝ) ≤ 10 ^ 11)
      S hBS hN_X5 (by omega) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) hIdeal4
  refine ⟨P, fun τ => (by exact_mod_cast hcop τ : (P.transcriptCopies τ : ℝ) ≤ (N : ℝ)).trans hN_copy,
    fun τ => by simpa using hpk τ, hor, fun τ => (hwk τ).trans ?_, hacc⟩
  have hX9 : 0 ≤ X ^ 9 := pow_nonneg (by dsimp [X]; have := paperLog_pos (1 / δ); positivity) 9
  linarith [show (10 ^ 9 * (10 ^ 11 : ℝ) ^ 2) * X ^ 9 = 10 ^ 31 * X ^ 9 by ring,
    show (10 : ℝ) ^ 32 * X ^ 9 = 10 * 10 ^ 31 * X ^ 9 by ring]

end Row1FullList

end WUP.FermionicPool
