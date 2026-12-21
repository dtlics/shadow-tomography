import WUP.ADAPTGradients.GradientsAndPathsCore
import WUP.GeneralTomography.CompiledMain
import WUP.ADAPTGradients
import WUP.UnconditionalMain

/-!
# Wave 2 Capstone: Indexed Suffix Sweeps, Random-Path Product Formulas & Trial-Copy/Local-Shadow Gradients
(`WUP.ADAPTGradients.GradientsAndPaths`)

Completes Items 14, 15, and 19 with ZERO `sorry`, ZERO custom axioms, ZERO free tomography or
Solovay–Kitaev oracle parameters, and ZERO free `gateCost`/`wt` parameters:

1. **Section 1 — Item 14 (`J · indexed suffixes · U12`, `app_gradients.tex:128–171`):**
   - `indexedProjectivePhaseResources` replacing `M * S` by actual executed single-sweep circuit cost
     `Ξ := (singleSweepFlagCircuitWord G_circ gap Q).length + a_w = O(s_* + a_w + ∑ (wt(Q_l) + log m))`
   - `boundedRejectionDist`, `integer_rejection_sampling_cap` (`r_cap = ⌈log₂(4 D_* / δ)⌉`, failure `≤ δ / 4`),
     and `rounded_coeff_row_error_budget` (combined classical+cap budget `≤ δ / 2`)
   - `thm_indexed_sweep_retained_gradients`: unconditional retained-batch gradient protocol wired to
     `singleSweepFlagCircuitWord` + `costedPullbackProtocol` (`pauliPiOver4Word` shift gates `≤ 8 n + 2`),
     proving `Õ(m Ξ β L + m n (β L)²)` Clifford+T gates per run, `O(1 + log(1/δ) / log m)` runs,
     `O(N n)` shift gates, `O(a_w + m log²(m β L) + n (β L)² log⁴ m)` peak live qubits, and `≥ 1 - δ / 2`
     quantum accuracy (`≥ 1 - δ` with classical+cap budget) on ALL mixed states `ρ`
   - `item14_nonidentity_multi_gap_check`: concrete `n = 2, a_w = 0, R = 2, m = 3, gap = ![0, 0, 1]`
     nonidentity circuit check verifying `LayerImplementsUnitary`, nonidentity conjugation, clean ancillas,
     and strict executed circuit length bounds

2. **Section 2 — Item 15 (`L · product formula · U16`, `app_extensions.tex:262–331`):**
   - `cor_product_formula_random_paths`: UNCONDITIONAL (wired to `pauliTomoOracle`) `TwoStagePathGradProtocol`
     drawing `K_p = O(y² log(M / δ))` independent signed paths per coordinate `j : Fin M` AFTER calibration,
     running ONE Pauli tomography call on all `M * K_p` drawn flagged Paulis (commutation rank `≤ 2 d₀`),
     outputting ALL `M` coordinates (`Fin M → ℝ`) with `B ≤ 2`, `liveQubits ≤ 2(n+1) + a_H`,
     `O(L x³ log(2 + d₀) log(M x / δ))` queries, and exact `HasDerivAt`
   - `cor_product_formula_single_trial_copies`: trial-copy variant (`R = T = 1, H₀ = 0`, arbitrary mixed `ρ`,
     tied `Fin B_tied → ℝ` + untied `Fin M → ℝ` corollary) achieving `B ≤ 2` and
     `O((β L)⁴ log(2 + d₀) log(M β L / δ))` trial copies in pairs
   - `item15_fixed_repeat_insufficient_and_M_coords`: concrete `n = 1, M = 2` witness proving fixed single-path
     repeats fail `ε = 1 / 4` against exact derivative `-1 / 2` and instantiating `cor_product_formula_random_paths`

3. **Section 3 — Item 19 (`J · mixed states, tied estimates & insertion positions · U12`,
   `sec_applications.tex:53–136`, `app_gradients.tex:55–127`):**
   - `shared_shift_pair_counterexample`: concrete 2-copy counterexample showing shared `(b, l)` yields `1 ≠ 0`
   - `thm_trial_copy_grad_pauli` & `thm_trial_copy_grad_general_retained`: UNCONDITIONAL end-to-end trial-copy
     reductions on arbitrary mixed `ρ` (with `O(N n)` exact Clifford+T shift gates via `pauliPiOver4Word`,
     tied rows, nonidentical suffixes `W : Fin R → U(2^n)`, and zero-copy early return when `β L ≤ 1`)
   - `thm_trial_copy_grad_all_gaps`: all-gap corollary for `K` candidates at all `p + 1` gaps of a `p`-gate circuit
   - `thm_local_shadow_gradients`: genuine 3-axis `{X, Y, Z}` single-copy protocol (`B = 1`) proving
     `O(3^w (β L)² log(M / δ))` copies (linear in `3^w`, NOT `9^w`) for ANY mixed `ρ` and ANY non-local `H`
   - `item19_local_shadow_Z_support_check`: concrete `n = 2`, strictly mixed `ρ`, `Z`-support check
-/

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations WUP.GeneralTomography WUP.FermionicPool WUP.BlockEncoding
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1 (Item 14): Indexed Suffix Retained Algorithm, Rejection Cap & Concrete Check -/

section Item14IndexedSweep

/-- Projective-phase resource counts using the **actual executed single-sweep circuit cost** `Ξ`
    in place of `M * S` (`app_gradients.tex:144–156`). -/
def indexedProjectivePhaseResources (n_q m kExp xExp a_sweep Ξ bAcc : ℕ)
    (sk : SolovayKitaevSpec) : ProjectivePhaseResources :=
  let K : ℕ := 2 ^ kExp
  let X : ℕ := 2 ^ xExp
  let b : ℕ := 2 ^ (kExp / 2)
  let J : ℕ := 2 ^ (kExp - kExp / 2)
  let c : ℕ := 1 + xExp
  let m_grid : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
  let D : ℕ := 2 ^ Nat.clog 2 (c * m_grid)
  let r_sim : ℕ := max 1 ⌈2 * (D : ℝ) / (J : ℝ)⌉₊
  let ξ_step : ℝ := 1 / (4 * (J : ℝ) * (X : ℝ))
  let m_sim : ℕ := ⌈2 * Real.logb 2 (4 * (r_sim : ℝ) / ξ_step)⌉₊
  let elemGates : ℕ :=
    2 * (J * r_sim * (3 * m_sim * (b * n_q + Ξ + a_sweep + counterBits m_sim + 1) + 20 * (m_sim + 2)) +
      D * (Nat.clog 2 D + 1)) + m * D * (bAcc + 1)
  let p_sk : ℕ := max 1 (Nat.clog 2 (4 * (elemGates + 1) * X))
  { elementaryGates := elemGates
    synthPrec := p_sk
    cliffordTGates := elemGates * sk.gateCount 2 p_sk
    auxQubits := a_sweep + (kExp / 2) + counterBits m_sim + Nat.clog 2 (m_sim + 2) + 1 +
      Nat.clog 2 D + bAcc + 1 }

private lemma gp_clog2_eq_zero_of_le_one {k : ℕ} (hk : k ≤ 1) : Nat.clog 2 k = 0 :=
  Nat.eq_zero_of_le_zero ((Nat.clog_le_iff_le_pow one_lt_two).mpr (by simpa using hk))

private lemma gp_clog2_succ_le_self (t : ℕ) : Nat.clog 2 (t + 1) ≤ t := by
  refine Nat.clog_le_of_le_pow ?_
  induction t with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

private lemma gp_clog2_le_logb_add_one (N : ℕ) (hN : 1 ≤ N) :
    (Nat.clog 2 N : ℝ) ≤ Real.logb 2 (N : ℝ) + 1 := by
  by_cases h1 : N ≤ 1
  · rw [gp_clog2_eq_zero_of_le_one h1, Nat.cast_zero]
    linarith [Real.logb_nonneg one_lt_two (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ))]
  · have hcl_pos : 1 ≤ Nat.clog 2 N := by
      have h0 : 0 < Nat.clog 2 N := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
      omega
    have hprev : 2 ^ (Nat.clog 2 N - 1) < N := (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
    have hprevR : ((2 : ℝ) ^ (Nat.clog 2 N - 1)) < (N : ℝ) := by exact_mod_cast hprev
    have hlog_gt : ((Nat.clog 2 N - 1 : ℕ) : ℝ) < Real.logb 2 (N : ℝ) := by
      have := Real.logb_lt_logb one_lt_two (by positivity) hprevR
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at this
    rw [Nat.cast_sub hcl_pos, Nat.cast_one] at hlog_gt
    linarith only [hlog_gt]

private lemma gp_paperLog_le_self {A : ℝ} (hA : 2 ≤ A) : paperLog A ≤ A := by
  rw [paperLog_eq_logb hA]
  refine (Real.logb_le_iff_le_rpow one_lt_two (by linarith)).mpr ?_
  have hpow : (2 : ℝ) ^ A = Real.exp (A * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [hpow]
  have hlog_le : Real.log A ≤ A * Real.log 2 := by
    have h1' : Real.log (A / 2) ≤ A / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at h1'
    have hlt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hgt_half : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    nlinarith only [hA, h1', hlt1, hgt_half]
  calc A = Real.exp (Real.log A) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp (A * Real.log 2) := Real.exp_le_exp.mpr hlog_le

private lemma indexed_phase_size_estimates {kExp xExp : ℕ}
    (hkExp : 1 ≤ kExp) (hxExp : 1 ≤ xExp) :
    let K : ℕ := 2 ^ kExp
    let X : ℕ := 2 ^ xExp
    let b : ℕ := 2 ^ (kExp / 2)
    let J : ℕ := 2 ^ (kExp - kExp / 2)
    let c : ℕ := 1 + xExp
    let m_grid : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let D : ℕ := 2 ^ Nat.clog 2 (c * m_grid)
    let r_sim : ℕ := max 1 ⌈2 * (D : ℝ) / (J : ℝ)⌉₊
    let ξ_step : ℝ := 1 / (4 * (J : ℝ) * (X : ℝ))
    let m_sim : ℕ := ⌈2 * Real.logb 2 (4 * (r_sim : ℝ) / ξ_step)⌉₊
    J * b = K ∧
    (J : ℝ) ≤ 2 * Real.sqrt (K : ℝ) ∧
    (D : ℝ) ≤ 260 * (c : ℝ) * Real.sqrt (K : ℝ) ∧
    (r_sim : ℝ) ≤ 521 * (c : ℝ) ∧
    Nat.clog 2 D ≤ 9 + xExp + kExp ∧
    (m_sim : ℝ) ≤ 31 + 2 * (kExp : ℝ) + 4 * (xExp : ℝ) := by
  intro K X b J c m_grid D r_sim ξ_step m_sim
  have hJb : J * b = K := by
    dsimp only [J, b, K]; rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self kExp 2)]
  have hJ_pos : 0 < J := pow_pos (by norm_num) _
  have hc_pos : 0 < c := by omega
  have hK_ge2 : 2 ≤ K := by
    have : 2 ^ 1 ≤ 2 ^ kExp := Nat.pow_le_pow_right (by norm_num) hkExp; simpa [K] using this
  have hX_ge2 : 2 ≤ X := by
    have : 2 ^ 1 ≤ 2 ^ xExp := Nat.pow_le_pow_right (by norm_num) hxExp; simpa [X] using this
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hsqrtK_ge1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ K by omega))
  have hm_geK : 64 * Real.sqrt (K : ℝ) ≤ (m_grid : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
  have hsqrt_le_J : Real.sqrt (K : ℝ) ≤ (J : ℝ) := by
    have h2 : K ≤ J * J := by
      dsimp only [J, K]; rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2R : (K : ℝ) ≤ (J : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h2
    calc Real.sqrt (K : ℝ) ≤ Real.sqrt ((J : ℝ) ^ 2) := Real.sqrt_le_sqrt h2R
      _ = (J : ℝ) := Real.sqrt_sq (Nat.cast_nonneg J)
  have hJ_le_2sqrt : (J : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
    have h2 : J * J ≤ 2 * K := by
      dsimp only [J, K]; rw [← pow_add, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2R : (J : ℝ) ^ 2 ≤ 4 * (K : ℝ) := by
      have : ((J * J : ℕ) : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this; rw [sq]; linarith
    have hsq : (2 * Real.sqrt (K : ℝ)) ^ 2 = 4 * (K : ℝ) := by rw [mul_pow, Real.sq_sqrt hK_pos.le]; ring
    nlinarith only [h2R, hsq, Nat.cast_nonneg (α := ℝ) J, Real.sqrt_nonneg (K : ℝ)]
  have hm_le : (m_grid : ℝ) ≤ 130 * Real.sqrt (K : ℝ) := by
    have hlt : m_grid ≤ 2 * ⌈64 * Real.sqrt (K : ℝ)⌉₊ := by
      dsimp only [m_grid]
      by_cases h1 : ⌈64 * Real.sqrt (K : ℝ)⌉₊ ≤ 1
      · rw [gp_clog2_eq_zero_of_le_one h1]
        have hpos : 1 ≤ ⌈64 * Real.sqrt (K : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
        omega
      · have hcl_pos : 1 ≤ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊ := by
          have := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (show 2 ^ 0 < ⌈64 * Real.sqrt (K : ℝ)⌉₊ by omega)
          omega
        have hprev : 2 ^ (Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊ - 1) < ⌈64 * Real.sqrt (K : ℝ)⌉₊ :=
          (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
        have hpow : 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊ =
            2 * 2 ^ (Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊ - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hcl_pos]
        omega
    have hceil_lt : (⌈64 * Real.sqrt (K : ℝ)⌉₊ : ℝ) < 64 * Real.sqrt (K : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hltR : (m_grid : ℝ) ≤ 2 * (⌈64 * Real.sqrt (K : ℝ)⌉₊ : ℝ) := by exact_mod_cast hlt
    linarith
  have hD_le : (D : ℝ) ≤ 260 * (c : ℝ) * Real.sqrt (K : ℝ) := by
    have hcm_ge2 : 2 ≤ c * m_grid := by
      have hm2 : 2 ≤ m_grid := by exact_mod_cast (show (2 : ℝ) ≤ (m_grid : ℝ) by linarith [hm_geK, hsqrtK_ge1])
      nlinarith
    have hcl_pos : 1 ≤ Nat.clog 2 (c * m_grid) := by
      have := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (show 2 ^ 0 < c * m_grid by omega); omega
    have hprev : 2 ^ (Nat.clog 2 (c * m_grid) - 1) < c * m_grid :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
    have hD_lt : D ≤ 2 * (c * m_grid) := by
      dsimp only [D]
      have hpow : 2 ^ Nat.clog 2 (c * m_grid) = 2 * 2 ^ (Nat.clog 2 (c * m_grid) - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hcl_pos]
      omega
    have hD_ltR : (D : ℝ) ≤ 2 * (c : ℝ) * (m_grid : ℝ) := by
      have : (D : ℝ) ≤ ((2 * (c * m_grid) : ℕ) : ℝ) := by exact_mod_cast hD_lt
      push_cast at this; linarith
    nlinarith only [hD_ltR, hm_le, Nat.cast_nonneg (α := ℝ) c]
  have hr_le : (r_sim : ℝ) ≤ 521 * (c : ℝ) := by
    have hdiv : (D : ℝ) / (J : ℝ) ≤ 260 * (c : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hJ_pos)]
      calc (D : ℝ) ≤ 260 * (c : ℝ) * Real.sqrt (K : ℝ) := hD_le
        _ ≤ 260 * (c : ℝ) * (J : ℝ) := by nlinarith only [hsqrt_le_J, Nat.cast_nonneg (α := ℝ) c]
    have hceil_lt : (⌈2 * (D : ℝ) / (J : ℝ)⌉₊ : ℝ) < 2 * (D : ℝ) / (J : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
    have hmax : (r_sim : ℝ) = max 1 (⌈2 * (D : ℝ) / (J : ℝ)⌉₊ : ℝ) := by dsimp only [r_sim]; push_cast; rfl
    rw [hmax]; exact max_le (by linarith) (by linarith [show 2 * (D : ℝ) / (J : ℝ) = 2 * ((D : ℝ) / (J : ℝ)) by ring])
  have h1x_le_X : c ≤ X := by
    have hpow_ge : ∀ t : ℕ, 1 ≤ t → 1 + t ≤ 2 ^ t := fun t ht => by
      induction t, ht using Nat.le_induction with
      | base => norm_num
      | succ k _ ih => rw [pow_succ]; omega
    exact hpow_ge xExp hxExp
  have hD_clog_le : Nat.clog 2 D ≤ 9 + xExp + kExp := by
    have hD_nat : D ≤ 2 ^ (9 + xExp + kExp) := by
      have hsqrtK_le_K : Real.sqrt (K : ℝ) ≤ (K : ℝ) := by
        nlinarith only [Real.sq_sqrt hK_pos.le, hsqrtK_ge1]
      have hD_R : (D : ℝ) ≤ ((2 ^ (9 + xExp + kExp) : ℕ) : ℝ) := by
        have h1 : (c : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1x_le_X
        have h2 : (D : ℝ) ≤ 260 * (X : ℝ) * (K : ℝ) :=
          hD_le.trans (mul_le_mul (by linarith) hsqrtK_le_K (Real.sqrt_nonneg _) (by positivity))
        have h3 : ((2 ^ (9 + xExp + kExp) : ℕ) : ℝ) = 512 * (X : ℝ) * (K : ℝ) := by
          dsimp only [X, K]; rw [pow_add, pow_add]; push_cast; norm_num
        linarith [show (0 : ℝ) ≤ (X : ℝ) * (K : ℝ) by positivity]
      exact_mod_cast hD_R
    exact Nat.clog_le_of_le_pow hD_nat
  have hm_sim_le_kx : (m_sim : ℝ) ≤ 31 + 2 * (kExp : ℝ) + 4 * (xExp : ℝ) := by
    have hrew : 4 * (r_sim : ℝ) / ξ_step = 16 * (r_sim : ℝ) * (J : ℝ) * (X : ℝ) := by
      dsimp only [ξ_step]
      field_simp [Nat.cast_ne_zero.mpr hJ_pos.ne', Nat.cast_ne_zero.mpr (by omega : X ≠ 0)]
      ring
    have hprod_le : 4 * (r_sim : ℝ) / ξ_step ≤ (2 : ℝ) ^ (15 + kExp + 2 * xExp) := by
      rw [hrew]
      have hcX : (c : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1x_le_X
      have hrX : (r_sim : ℝ) ≤ 521 * (X : ℝ) := by linarith [hr_le]
      have hJK : (J : ℝ) ≤ 2 * (K : ℝ) := by
        have : Real.sqrt (K : ℝ) ≤ (K : ℝ) := by nlinarith only [Real.sq_sqrt hK_pos.le, hsqrtK_ge1]
        linarith [hJ_le_2sqrt]
      have hpow_eq : (2 : ℝ) ^ (15 + kExp + 2 * xExp) = 32768 * (K : ℝ) * (X : ℝ) ^ 2 := by
        dsimp only [K, X]; rw [pow_add, pow_add, mul_comm 2 xExp, pow_mul]; push_cast; norm_num
      rw [hpow_eq]
      have h1 : 16 * (r_sim : ℝ) * (J : ℝ) ≤ 16 * (521 * (X : ℝ)) * (2 * (K : ℝ)) :=
        mul_le_mul (by linarith) hJK (Nat.cast_nonneg J) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) X)
      linarith [show (0 : ℝ) ≤ (K : ℝ) * (X : ℝ) ^ 2 by positivity]
    have hr1 : (1 : ℝ) ≤ (r_sim : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_pos
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hge1 : (1 : ℝ) ≤ 4 * (r_sim : ℝ) / ξ_step := by
      rw [hrew]
      have h123 : (1 : ℝ) ≤ (r_sim : ℝ) * (J : ℝ) * (X : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hr1 hJ1) hX1
      linarith [show 16 * (r_sim : ℝ) * (J : ℝ) * (X : ℝ) = 16 * ((r_sim : ℝ) * (J : ℝ) * (X : ℝ)) by ring]
    have hlog_le : Real.logb 2 (4 * (r_sim : ℝ) / ξ_step) ≤ (15 + kExp + 2 * xExp : ℕ) := by
      calc Real.logb 2 (4 * (r_sim : ℝ) / ξ_step)
          ≤ Real.logb 2 ((2 : ℝ) ^ (15 + kExp + 2 * xExp)) :=
            Real.logb_le_logb_of_le one_lt_two (by linarith) hprod_le
        _ = ((15 + kExp + 2 * xExp : ℕ) : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    have hceil_lt : (m_sim : ℝ) < 2 * Real.logb 2 (4 * (r_sim : ℝ) / ξ_step) + 1 :=
      Nat.ceil_lt_add_one (by linarith [Real.logb_nonneg one_lt_two hge1])
    push_cast at hlog_le; linarith
  exact ⟨hJb, hJ_le_2sqrt, hD_le, hr_le, hD_clog_le, hm_sim_le_kx⟩

/-- Gate bound for `indexedProjectivePhaseResources` (`Õ(K n_q + √K Ξ)` replacing `M * S` by `Ξ`). -/
theorem indexedProjectivePhaseResources_gates_le
    {n_q m kExp xExp a_sweep Ξ : ℕ} {ε : ℝ}
    (hm : 1 ≤ m) (hkExp : 1 ≤ kExp) (hxExp : 1 ≤ xExp)
    (ha_le : a_sweep ≤ Ξ) (hm_le : m ≤ Ξ) (hΞ : 1 ≤ Ξ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (sk : SolovayKitaevSpec) :
    let K : ℕ := 2 ^ kExp
    let X : ℕ := 2 ^ xExp
    ((indexedProjectivePhaseResources n_q m kExp xExp a_sweep Ξ 0 sk).cliffordTGates : ℝ) ≤
      sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
        ((K : ℝ) * (n_q : ℝ) + Real.sqrt (K : ℝ) * (Ξ : ℝ)) *
        (paperLog (max 2 ((m : ℝ) * (K : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) * (X : ℝ) / ε))) ^
          (sk.polyDeg + 3) := by
  intro K X
  obtain ⟨hJb, hJ_le_2sqrt, hD_le, hr_le, hD_clog_le, hm_sim_le_kx⟩ :=
    indexed_phase_size_estimates hkExp hxExp
  set b : ℕ := 2 ^ (kExp / 2)
  set J : ℕ := 2 ^ (kExp - kExp / 2)
  set c : ℕ := 1 + xExp
  set m_grid : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
  set D : ℕ := 2 ^ Nat.clog 2 (c * m_grid)
  set r_sim : ℕ := max 1 ⌈2 * (D : ℝ) / (J : ℝ)⌉₊
  set ξ_step : ℝ := 1 / (4 * (J : ℝ) * (X : ℝ))
  set m_sim : ℕ := ⌈2 * Real.logb 2 (4 * (r_sim : ℝ) / ξ_step)⌉₊
  set elemGates : ℕ :=
    2 * (J * r_sim * (3 * m_sim * (b * n_q + Ξ + a_sweep + counterBits m_sim + 1) + 20 * (m_sim + 2)) +
      D * (Nat.clog 2 D + 1)) + m * D * (0 + 1)
  set p_sk : ℕ := max 1 (Nat.clog 2 (4 * (elemGates + 1) * X))
  have hK_ge2 : 2 ≤ K := by
    have : 2 ^ 1 ≤ 2 ^ kExp := Nat.pow_le_pow_right (by norm_num) hkExp; simpa [K] using this
  have hX_ge2 : 2 ≤ X := by
    have : 2 ^ 1 ≤ 2 ^ xExp := Nat.pow_le_pow_right (by norm_num) hxExp; simpa [X] using this
  have hsqrtK_ge1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ K by omega))
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hΞ1 : (1 : ℝ) ≤ (Ξ : ℝ) := by exact_mod_cast hΞ
  have hX_ge2R : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge2
  have hK_ge2R : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
  set A_big : ℝ := max 2 ((m : ℝ) * (K : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) * (X : ℝ) / ε)
  set L_big : ℝ := paperLog A_big
  have hA_ge2 : 2 ≤ A_big := le_max_left _ _
  have hL_ge1 : 1 ≤ L_big := paperLog_ge_one _
  have hL_eq : L_big = Real.logb 2 A_big := paperLog_eq_logb hA_ge2
  have hL_le_A : L_big ≤ A_big := gp_paperLog_le_self hA_ge2
  have hn1 : (1 : ℝ) ≤ ((n_q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n_q
  have harg_ge_X : (X : ℝ) ≤ A_big := by
    refine le_trans ?_ (le_max_right _ _)
    have h1234 : 1 ≤ (m : ℝ) * (K : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) := by
      have h1 := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hm1 (show (1 : ℝ) ≤ (K : ℝ) by linarith only [hK_ge2R]))
        (one_le_mul_of_one_le_of_one_le hn1 hΞ1)
      linarith [show ((m : ℝ) * (K : ℝ)) * (((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ)) =
        (m : ℝ) * (K : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) by ring]
    have hfac : 1 ≤ (m : ℝ) * (K : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) / ε :=
      (one_le_div hε0).mpr (by linarith)
    have hm := mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg (α := ℝ) X)
    linarith [show (m : ℝ) * (K : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) / ε * (X : ℝ) =
      (m : ℝ) * (K : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) * (X : ℝ) / ε by ring]
  have harg_ge_K : (K : ℝ) ≤ A_big := by
    refine le_trans ?_ (le_max_right _ _)
    have h12 : 1 ≤ (m : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) * (X : ℝ) := by
      have h1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm1 hn1)
        (one_le_mul_of_one_le_of_one_le hΞ1 (show (1 : ℝ) ≤ (X : ℝ) by linarith only [hX_ge2R]))
      linarith [show ((m : ℝ) * ((n_q + 1 : ℕ) : ℝ)) * ((Ξ : ℝ) * (X : ℝ)) =
        (m : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) * (X : ℝ) by ring]
    have hfac : 1 ≤ (m : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) * (X : ℝ) / ε :=
      (one_le_div hε0).mpr (by linarith)
    have hm := mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg (α := ℝ) K)
    linarith [show (K : ℝ) * ((m : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) * (X : ℝ) / ε) =
      (m : ℝ) * (K : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) * (X : ℝ) / ε by ring]
  have hxExp_le_L : (xExp : ℝ) ≤ L_big := by
    have h1 : (xExp : ℝ) = paperLog (X : ℝ) := by
      rw [paperLog_eq_logb hX_ge2R]; dsimp only [X]; push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    rw [h1]; exact WUP.Foundations.paperLog_mono (by positivity) harg_ge_X
  have hkExp_le_L : (kExp : ℝ) ≤ L_big := by
    have h1 : (kExp : ℝ) = paperLog (K : ℝ) := by
      rw [paperLog_eq_logb hK_ge2R]; dsimp only [K]; push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    rw [h1]; exact WUP.Foundations.paperLog_mono (by positivity) harg_ge_K
  have hc_le_2L : ((1 + xExp : ℕ) : ℝ) ≤ 2 * L_big := by push_cast; linarith only [hxExp_le_L, hL_ge1]
  have hm_sim_le_37L : (m_sim : ℝ) ≤ 37 * L_big := by linarith only [hm_sim_le_kx, hxExp_le_L, hkExp_le_L, hL_ge1]
  have hcb_le_37L : (counterBits m_sim : ℝ) ≤ 37 * L_big := by
    have : (counterBits m_sim : ℝ) ≤ (m_sim : ℝ) := by exact_mod_cast gp_clog2_succ_le_self m_sim
    linarith only [this, hm_sim_le_37L]
  set T : ℝ := (K : ℝ) * (n_q : ℝ) + Real.sqrt (K : ℝ) * (Ξ : ℝ)
  have hsqrt_le_T : Real.sqrt (K : ℝ) ≤ T := by
    have hKn : 0 ≤ (K : ℝ) * (n_q : ℝ) := by positivity
    have h1 : Real.sqrt (K : ℝ) * 1 ≤ Real.sqrt (K : ℝ) * (Ξ : ℝ) :=
      mul_le_mul_of_nonneg_left hΞ1 (Real.sqrt_nonneg _)
    dsimp only [T]; linarith only [hKn, h1]
  have hT_ge1 : 1 ≤ T := le_trans hsqrtK_ge1 hsqrt_le_T
  have helem_le : (elemGates : ℝ) ≤ 22000000 * L_big ^ 3 * T := by
    have ha_le_Ξ : (a_sweep : ℝ) ≤ (Ξ : ℝ) := by exact_mod_cast ha_le
    have hm_le_Ξ : (m : ℝ) ≤ (Ξ : ℝ) := by exact_mod_cast hm_le
    have hinner_le :
        3 * (m_sim : ℝ) * ((b : ℝ) * (n_q : ℝ) + (Ξ : ℝ) + (a_sweep : ℝ) + (counterBits m_sim : ℝ) + 1) +
          20 * ((m_sim : ℝ) + 2) ≤
        5220 * L_big ^ 2 * ((b : ℝ) * (n_q : ℝ) + (Ξ : ℝ)) := by
      have h1 : (a_sweep : ℝ) + (counterBits m_sim : ℝ) + 1 ≤ (39 * L_big) * (Ξ : ℝ) := by
        have h1' : (counterBits m_sim : ℝ) + 1 ≤ 38 * L_big := by linarith only [hcb_le_37L, hL_ge1]
        nlinarith only [ha_le_Ξ, h1', hL_ge1, hΞ1]
      have h2 : (b : ℝ) * (n_q : ℝ) + (Ξ : ℝ) + (a_sweep : ℝ) + (counterBits m_sim : ℝ) + 1 ≤
          (40 * L_big) * ((b : ℝ) * (n_q : ℝ) + (Ξ : ℝ)) := by
        have hbn : 0 ≤ (b : ℝ) * (n_q : ℝ) := by positivity
        nlinarith only [h1, hbn, hL_ge1, hΞ1]
      have h3 := mul_le_mul (show 3 * (m_sim : ℝ) ≤ 3 * (37 * L_big) by linarith only [hm_sim_le_37L])
        h2 (by positivity) (by positivity)
      have h4 : 20 * ((m_sim : ℝ) + 2) ≤ 780 * L_big ^ 2 * ((b : ℝ) * (n_q : ℝ) + (Ξ : ℝ)) := by
        have h4a : 20 * ((m_sim : ℝ) + 2) ≤ 780 * L_big := by linarith only [hm_sim_le_37L, hL_ge1]
        have hL2 : L_big ≤ L_big ^ 2 := by nlinarith only [hL_ge1]
        have hsum_ge1 : 1 ≤ (b : ℝ) * (n_q : ℝ) + (Ξ : ℝ) := by linarith [show (0 : ℝ) ≤ (b : ℝ) * (n_q : ℝ) by positivity, hΞ1]
        nlinarith only [h4a, hL2, hsum_ge1, show (0 : ℝ) ≤ L_big ^ 2 by positivity]
      nlinarith only [h3, h4]
    have hJ_bnΞ : (J : ℝ) * ((b : ℝ) * (n_q : ℝ) + (Ξ : ℝ)) ≤ 2 * T := by
      have hJbR : (J : ℝ) * (b : ℝ) = (K : ℝ) := by exact_mod_cast hJb
      have h1 : (J : ℝ) * ((b : ℝ) * (n_q : ℝ)) = (K : ℝ) * (n_q : ℝ) := by rw [← mul_assoc, hJbR]
      have h2 := mul_le_mul_of_nonneg_right hJ_le_2sqrt (Nat.cast_nonneg (α := ℝ) Ξ)
      rw [mul_add, h1]; dsimp only [T]; linarith only [h2, show (0 : ℝ) ≤ (K : ℝ) * (n_q : ℝ) by positivity]
    have hr_2L : (r_sim : ℝ) ≤ 1042 * L_big := by linarith only [hr_le, hc_le_2L]
    have hterm1 :
        2 * ((J : ℝ) * (r_sim : ℝ) *
          (3 * (m_sim : ℝ) * ((b : ℝ) * (n_q : ℝ) + (Ξ : ℝ) + (a_sweep : ℝ) + (counterBits m_sim : ℝ) + 1) +
            20 * ((m_sim : ℝ) + 2))) ≤ 21800000 * L_big ^ 3 * T := by
      have hA := mul_le_mul (mul_le_mul_of_nonneg_left hr_2L (Nat.cast_nonneg (α := ℝ) J))
        hinner_le (by positivity) (by positivity)
      have hC := mul_le_mul_of_nonneg_left hJ_bnΞ (show (0 : ℝ) ≤ 5439240 * L_big ^ 3 by positivity)
      have hB : (J : ℝ) * (1042 * L_big) * (5220 * L_big ^ 2 * ((b : ℝ) * (n_q : ℝ) + (Ξ : ℝ))) =
          5439240 * L_big ^ 3 * ((J : ℝ) * ((b : ℝ) * (n_q : ℝ) + (Ξ : ℝ))) := by ring
      rw [hB] at hA
      have hL3T : 0 ≤ L_big ^ 3 * T := by positivity
      linarith only [hA, hC, hL3T]
    have hD_520 : (D : ℝ) ≤ 520 * L_big * Real.sqrt (K : ℝ) := by
      have := mul_le_mul_of_nonneg_right (show 260 * ((1 + xExp : ℕ) : ℝ) ≤ 520 * L_big by linarith only [hc_le_2L])
        (Real.sqrt_nonneg (K : ℝ))
      linarith only [hD_le, this]
    have hterm2 : 2 * ((D : ℝ) * ((Nat.clog 2 D : ℝ) + 1)) ≤ 12480 * L_big ^ 3 * T := by
      have hcl : (Nat.clog 2 D : ℝ) + 1 ≤ 12 * L_big := by
        have h1 : (Nat.clog 2 D : ℝ) ≤ 9 + (xExp : ℝ) + (kExp : ℝ) := by exact_mod_cast hD_clog_le
        linarith only [h1, hxExp_le_L, hkExp_le_L, hL_ge1]
      have hD_T : (D : ℝ) ≤ 520 * L_big * T := by
        have := mul_le_mul_of_nonneg_left hsqrt_le_T (by positivity : (0 : ℝ) ≤ 520 * L_big)
        linarith only [hD_520, this]
      have hmul := mul_le_mul hD_T hcl (by positivity) (by positivity)
      have hL23 : L_big ^ 2 ≤ L_big ^ 3 := by nlinarith only [hL_ge1]
      have h1 : 2 * ((D : ℝ) * ((Nat.clog 2 D : ℝ) + 1)) ≤ 12480 * L_big ^ 2 * T := by nlinarith only [hmul]
      nlinarith only [h1, hL23, hT_ge1]
    have hterm3 : (m : ℝ) * (D : ℝ) * ((0 + 1 : ℕ) : ℝ) ≤ 520 * L_big ^ 3 * T := by
      have h1 : (m : ℝ) * (D : ℝ) ≤ 520 * L_big * (Real.sqrt (K : ℝ) * (Ξ : ℝ)) := by
        have hm1' := mul_le_mul hm_le_Ξ hD_520 (Nat.cast_nonneg _) (by positivity)
        linarith [show (Ξ : ℝ) * (520 * L_big * Real.sqrt (K : ℝ)) = 520 * L_big * (Real.sqrt (K : ℝ) * (Ξ : ℝ)) by ring]
      have h2 : Real.sqrt (K : ℝ) * (Ξ : ℝ) ≤ T := by
        dsimp only [T]; linarith [show (0 : ℝ) ≤ (K : ℝ) * (n_q : ℝ) by positivity]
      have hL2 : L_big ≤ L_big ^ 2 := by nlinarith only [hL_ge1]
      have h3 : L_big ≤ L_big ^ 3 := by nlinarith only [hL_ge1, hL2]
      have h4 : (m : ℝ) * (D : ℝ) ≤ 520 * L_big * T :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      rw [Nat.zero_add, Nat.cast_one, mul_one]; nlinarith only [h4, h3, hT_ge1]
    have hcast : (elemGates : ℝ) =
        2 * ((J : ℝ) * (r_sim : ℝ) *
          (3 * (m_sim : ℝ) * ((b : ℝ) * (n_q : ℝ) + (Ξ : ℝ) + (a_sweep : ℝ) + (counterBits m_sim : ℝ) + 1) +
            20 * ((m_sim : ℝ) + 2)) + (D : ℝ) * ((Nat.clog 2 D : ℝ) + 1)) +
        (m : ℝ) * (D : ℝ) * ((0 + 1 : ℕ) : ℝ) := by dsimp only [elemGates]; push_cast; rfl
    rw [hcast]
    have hL3T : 0 ≤ L_big ^ 3 * T := by positivity
    linarith only [hterm1, hterm2, hterm3, hL3T]
  -- Bound `p_sk ≤ 35 * L_big`:
  have hT_le_2A : T ≤ 2 * A_big := by
    have hKn_le : (K : ℝ) * (n_q : ℝ) ≤ A_big := by
      refine le_trans ?_ (le_max_right _ _)
      have h1 : (n_q : ℝ) ≤ ((n_q + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h2 : 1 ≤ (m : ℝ) * (Ξ : ℝ) * (X : ℝ) / ε :=
        (one_le_div hε0).mpr (by
          have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm1 hΞ1) (by linarith only [hX_ge2R])
          linarith)
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) K)) h2 zero_le_one (by positivity)
      linarith [show (K : ℝ) * ((n_q + 1 : ℕ) : ℝ) * ((m : ℝ) * (Ξ : ℝ) * (X : ℝ) / ε) =
        (m : ℝ) * (K : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) * (X : ℝ) / ε by ring]
    have hrtΞ_le : Real.sqrt (K : ℝ) * (Ξ : ℝ) ≤ A_big := by
      refine le_trans ?_ (le_max_right _ _)
      have hrt : Real.sqrt (K : ℝ) ≤ (K : ℝ) := by nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ (K : ℝ) by positivity), hsqrtK_ge1]
      have h2 : 1 ≤ (m : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (X : ℝ) / ε :=
        (one_le_div hε0).mpr (by
          have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm1 hn1) (by linarith only [hX_ge2R])
          linarith)
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_right hrt (Nat.cast_nonneg (α := ℝ) Ξ)) h2 zero_le_one (by positivity)
      linarith [show (K : ℝ) * (Ξ : ℝ) * ((m : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (X : ℝ) / ε) =
        (m : ℝ) * (K : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) * (X : ℝ) / ε by ring]
    dsimp only [T]; linarith
  have hp_sk_le : (p_sk : ℝ) ≤ 35 * L_big := by
    have helem1 : (elemGates : ℝ) + 1 ≤ 44000001 * A_big ^ 4 := by
      have hL3 : L_big ^ 3 ≤ A_big ^ 3 := pow_le_pow_left₀ (by linarith) hL_le_A 3
      have h1 : 22000000 * L_big ^ 3 * T ≤ 22000000 * A_big ^ 3 * (2 * A_big) := by
        have := mul_le_mul hL3 hT_le_2A (by linarith) (by positivity)
        nlinarith only [this]
      have h2 : 1 ≤ A_big ^ 4 := one_le_pow₀ (by linarith)
      have hA4 : 0 ≤ A_big ^ 4 := by positivity
      linarith only [helem_le, h1, h2, hA4, show 22000000 * A_big ^ 3 * (2 * A_big) = 44000000 * A_big ^ 4 by ring]
    have h4X : (4 * (elemGates + 1) * X : ℝ) ≤ (2 : ℝ) ^ (28 : ℕ) * A_big ^ 5 := by
      have h1 : (4 * (elemGates + 1) : ℝ) ≤ 4 * (44000001 * A_big ^ 4) := by
        have hA4 : 0 ≤ A_big ^ 4 := by positivity
        linarith only [helem1, hA4]
      have h2 := mul_le_mul h1 harg_ge_X (Nat.cast_nonneg (α := ℝ) X) (by positivity)
      have hA5 : 0 ≤ A_big ^ 5 := by positivity
      have hnum : (4 * 44000001 : ℝ) ≤ (2 : ℝ) ^ (28 : ℕ) := by norm_num
      nlinarith only [h2, hnum, hA5]
    have hlog_bd : Real.logb 2 ((4 * (elemGates + 1) * X : ℕ) : ℝ) ≤ 28 + 5 * L_big := by
      have hcast4 : ((4 * (elemGates + 1) * X : ℕ) : ℝ) = 4 * ((elemGates : ℝ) + 1) * (X : ℝ) := by push_cast; ring
      have hpos4 : (0 : ℝ) < ((4 * (elemGates + 1) * X : ℕ) : ℝ) := by positivity
      calc Real.logb 2 ((4 * (elemGates + 1) * X : ℕ) : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ (28 : ℕ) * A_big ^ 5) :=
            Real.logb_le_logb_of_le one_lt_two hpos4 (by rw [hcast4]; exact h4X)
        _ = Real.logb 2 ((2 : ℝ) ^ (28 : ℕ)) + Real.logb 2 (A_big ^ 5) :=
            Real.logb_mul (by positivity) (by positivity)
        _ = 28 + 5 * L_big := by
            rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, Real.logb_pow, ← hL_eq]; norm_num
    have hcl_le := gp_clog2_le_logb_add_one (4 * (elemGates + 1) * X)
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) (by omega))
    have hmax : (p_sk : ℝ) = max 1 (Nat.clog 2 (4 * (elemGates + 1) * X) : ℝ) := by
      dsimp only [p_sk]; push_cast; rfl
    rw [hmax]; exact max_le (by linarith) (by linarith)
  have hsk := sk.gateCount_poly 2 p_sk (le_max_left 1 _)
  have hp_pow : (p_sk : ℝ) ^ sk.polyDeg ≤ (35 : ℝ) ^ sk.polyDeg * L_big ^ sk.polyDeg := by
    calc (p_sk : ℝ) ^ sk.polyDeg ≤ (35 * L_big) ^ sk.polyDeg :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hp_sk_le _
      _ = (35 : ℝ) ^ sk.polyDeg * L_big ^ sk.polyDeg := mul_pow _ _ _
  have hsk_le : (sk.gateCount 2 p_sk : ℝ) ≤
      sk.constC * (4 : ℝ) ^ sk.polyDeg * (35 : ℝ) ^ sk.polyDeg * L_big ^ sk.polyDeg := by
    have h4 : ((2 ^ 2 : ℝ) ^ sk.polyDeg) = (4 : ℝ) ^ sk.polyDeg := by norm_num
    rw [h4] at hsk
    exact hsk.trans (by
      have hmul := mul_le_mul_of_nonneg_left hp_pow
        (mul_nonneg sk.constC_pos.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) sk.polyDeg))
      exact hmul.trans_eq (by ring))
  change ((elemGates * sk.gateCount 2 p_sk : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul]
  have hprod := mul_le_mul helem_le hsk_le (Nat.cast_nonneg _) (by positivity)
  refine hprod.trans_eq ?_
  rw [pow_add]; ring

/-- Auxiliary qubit bound for `indexedProjectivePhaseResources`: `≤ a_sweep + 510 * paperLog (m / ε)`. -/
theorem indexedProjectivePhaseResources_aux_le
    {n_q m kExp xExp a_sweep Ξ : ℕ} {ε : ℝ}
    (_hm : 1 ≤ m) (hkExp : 1 ≤ kExp) (hxExp : 1 ≤ xExp)
    (_hε0 : 0 < ε) (_hε1 : ε ≤ 1) (hmeps2 : 2 ≤ (m : ℝ) / ε)
    (hK_poly : ((2 ^ kExp : ℕ) : ℝ) ≤ ((m : ℝ) / ε) ^ (29 : ℕ))
    (hX_poly : ((2 ^ xExp : ℕ) : ℝ) ≤ ((m : ℝ) / ε) ^ (29 : ℕ))
    (sk : SolovayKitaevSpec) :
    ((indexedProjectivePhaseResources n_q m kExp xExp a_sweep Ξ 0 sk).auxQubits : ℝ) ≤
      (a_sweep : ℝ) + 510 * paperLog ((m : ℝ) / ε) := by
  obtain ⟨_, _, _, _, hD_clog_le, hm_sim_le_kx⟩ := indexed_phase_size_estimates hkExp hxExp
  have hPL_ge1 : 1 ≤ paperLog ((m : ℝ) / ε) := paperLog_ge_one _
  have hPL_eq : paperLog ((m : ℝ) / ε) = Real.logb 2 ((m : ℝ) / ε) := paperLog_eq_logb hmeps2
  have hk_le : (kExp : ℝ) ≤ 29 * paperLog ((m : ℝ) / ε) := by
    have h1 := Real.logb_le_logb_of_le one_lt_two (by positivity) hK_poly
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      Real.logb_pow, ← hPL_eq] at h1
    exact h1
  have hx_le : (xExp : ℝ) ≤ 29 * paperLog ((m : ℝ) / ε) := by
    have h1 := Real.logb_le_logb_of_le one_lt_two (by positivity) hX_poly
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      Real.logb_pow, ← hPL_eq] at h1
    exact h1
  set K : ℕ := 2 ^ kExp
  set X : ℕ := 2 ^ xExp
  set J : ℕ := 2 ^ (kExp - kExp / 2)
  set c : ℕ := 1 + xExp
  set m_grid : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
  set D : ℕ := 2 ^ Nat.clog 2 (c * m_grid)
  set r_sim : ℕ := max 1 ⌈2 * (D : ℝ) / (J : ℝ)⌉₊
  set ξ_step : ℝ := 1 / (4 * (J : ℝ) * (X : ℝ))
  set m_sim : ℕ := ⌈2 * Real.logb 2 (4 * (r_sim : ℝ) / ξ_step)⌉₊
  have hm_le : (m_sim : ℝ) ≤ 205 * paperLog ((m : ℝ) / ε) := by linarith only [hm_sim_le_kx, hk_le, hx_le, hPL_ge1]
  have hcb_le : (counterBits m_sim : ℝ) ≤ (m_sim : ℝ) := by exact_mod_cast gp_clog2_succ_le_self m_sim
  have hcm2_le : (Nat.clog 2 (m_sim + 2) : ℝ) ≤ (m_sim : ℝ) + 1 := by
    have := gp_clog2_succ_le_self (m_sim + 1); exact_mod_cast this
  have hdiv_le : ((kExp / 2 : ℕ) : ℝ) ≤ (kExp : ℝ) := by exact_mod_cast Nat.div_le_self kExp 2
  have hD_le : (Nat.clog 2 D : ℝ) ≤ 9 + (xExp : ℝ) + (kExp : ℝ) := by exact_mod_cast hD_clog_le
  change ((a_sweep + (kExp / 2) + counterBits m_sim + Nat.clog 2 (m_sim + 2) + 1 +
      Nat.clog 2 D + 0 + 1 : ℕ) : ℝ) ≤ _
  push_cast
  linarith only [hdiv_le, hk_le, hx_le, hm_le, hcb_le, hcm2_le, hD_le, hPL_ge1]

/-! ### Integer Rejection Sampling Cap & Rounded-Input Coefficient Error Budget (`app_gradients.tex:165–171`) -/

/-- Distribution of a single bounded integer-rejection draw capped at `r_cap` trials
    with per-trial acceptance probability `q ∈ [0, 1]`: outputs `true` iff accepted within `r_cap` trials. -/
def boundedRejectionDist (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (r_cap : ℕ) : ProbDistribution Bool :=
  ProbDistribution.mk'
    (fun b => if b then 1 - (1 - q) ^ r_cap else (1 - q) ^ r_cap)
    (fun b => by
      have h0 : 0 ≤ (1 - q) ^ r_cap := pow_nonneg (by linarith) r_cap
      have h1 : (1 - q) ^ r_cap ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith)
    (by rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]; ring)

private lemma gp_probMap_probProdPi_eval {m : ℕ}
    {α : Fin m → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (p : ∀ i, ProbDistribution (α i)) (j : Fin m) :
    probMap (fun f : ∀ i, α i => f j) (probProdPi p) = p j := by
  ext a
  rw [probMap_apply]
  let e : (α j × (∀ i : {i : Fin m // i ≠ j}, α i.1)) ≃ (∀ i, α i) :=
    { toFun := fun q i => if hi : i = j then hi ▸ q.1 else q.2 ⟨i, hi⟩
      invFun := fun f => (f j, fun i => f i.1)
      left_inv := fun ⟨x, r⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by simp [hi])
      right_inv := fun f => funext fun i => by
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi] }
  have hsum : ∑ f ∈ Finset.univ.filter (fun f : ∀ i, α i => f j = a), (probProdPi p f : ℝ) =
      ∑ r : ∀ i : {i : Fin m // i ≠ j}, α i.1, (probProdPi p (e (a, r)) : ℝ) := by
    refine Finset.sum_bij (fun f _ => (e.symm f).2) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro f₁ hf₁ f₂ hf₂ h
      funext i; by_cases hi : i = j
      · subst hi; rw [(Finset.mem_filter.mp hf₁).2, (Finset.mem_filter.mp hf₂).2]
      · exact congrFun h ⟨i, hi⟩
    · intro r _
      exact ⟨e (a, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩,
        funext fun ⟨i, hi⟩ => by simp [e, hi]⟩
    · intro f hf
      have heq : f = e (a, (e.symm f).2) := funext fun i => by
        by_cases hi : i = j
        · subst hi; simp [e, (Finset.mem_filter.mp hf).2]
        · simp [e, hi]
      conv_lhs => rw [heq]
  have hprod : ∀ r : ∀ i : {i : Fin m // i ≠ j}, α i.1,
      (probProdPi p (e (a, r)) : ℝ) = (p j a : ℝ) * ∏ i : {i : Fin m // i ≠ j}, (p i.1 (r i) : ℝ) := by
    intro r
    change ∏ i : Fin m, (p i (e (a, r) i) : ℝ) = _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp [e]
    · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by simpa using congrArg Subtype.val h)
        (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩)
        (fun i hi => by simp [e, (Finset.mem_erase.mp hi).1])
  have hnorm : ∑ r : ∀ i : {i : Fin m // i ≠ j}, α i.1,
      ∏ i : {i : Fin m // i ≠ j}, (p i.1 (r i) : ℝ) = 1 := by
    rw [← Fintype.prod_sum (fun (i : {i : Fin m // i ≠ j}) (x : α i.1) => (p i.1 x : ℝ))]
    exact Finset.prod_eq_one fun i _ => by exact_mod_cast (p i.1).normalized
  change ∑ f ∈ Finset.univ.filter (fun f : ∀ i, α i => f j = a), (probProdPi p f : ℝ) = _
  rw [hsum]; simp_rw [hprod, ← Finset.mul_sum, hnorm, mul_one]

private lemma boundedRejectionDist_false (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (r_cap : ℕ) :
    (boundedRejectionDist q hq0 hq1 r_cap false : ℝ) = (1 - q) ^ r_cap := by
  unfold boundedRejectionDist ProbDistribution.mk'
  rfl

/-- **Integer Rejection Sampling Cap (`app_gradients.tex:165–167`):**
    If every draw has acceptance probability `q ≥ 1 / 2` and at most `D_star` draws are performed,
    capping each draw at `r_cap = ⌈log₂(4 D_star / δ)⌉` trials keeps the probability that ANY draw
    hits the cap at most `δ / 4`. -/
theorem integer_rejection_sampling_cap {q δ : ℝ} (hq_half : 1 / 2 ≤ q) (hq1 : q ≤ 1)
    {D_star : ℕ} (hD : 1 ≤ D_star) (hδ0 : 0 < δ) :
    let r_cap : ℕ := Nat.clog 2 (Nat.ceil (4 * (D_star : ℝ) / δ))
    probEvent (probProdPi fun _ : Fin D_star => boundedRejectionDist q (by linarith) hq1 r_cap)
      (fun res => ∃ d : Fin D_star, res d = false) ≤ δ / 4 := by
  intro r_cap
  have h1q_le : 1 - q ≤ 1 / 2 := by linarith
  have hpow_le : (1 - q) ^ r_cap ≤ δ / (4 * (D_star : ℝ)) := by
    have h2pow : (4 * (D_star : ℝ) / δ) ≤ (2 : ℝ) ^ r_cap := by
      have h1 : ⌈4 * (D_star : ℝ) / δ⌉₊ ≤ 2 ^ r_cap := Nat.le_pow_clog one_lt_two _
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hDpos : (0 : ℝ) < (D_star : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (1 - q) ^ r_cap ≤ (1 / 2 : ℝ) ^ r_cap := pow_le_pow_left₀ (by linarith) h1q_le r_cap
      _ = ((2 : ℝ) ^ r_cap)⁻¹ := by rw [one_div, inv_pow]
      _ ≤ (4 * (D_star : ℝ) / δ)⁻¹ := inv_anti₀ (by positivity) h2pow
      _ = δ / (4 * (D_star : ℝ)) := by field_simp [hδ0.ne', hDpos.ne']
  let μ := probProdPi fun _ : Fin D_star => boundedRejectionDist q (by linarith) hq1 r_cap
  change probEvent μ (fun res => ∃ d : Fin D_star, res d = false) ≤ δ / 4
  have hbi := probEvent_biUnion_le μ (Finset.univ : Finset (Fin D_star)) (fun d res => res d = false)
  have hrew : probEvent μ (fun res => ∃ d : Fin D_star, res d = false) =
      probEvent μ (fun res => ∃ d ∈ (Finset.univ : Finset (Fin D_star)), res d = false) :=
    le_antisymm
      (probEvent_mono _ fun res ⟨d, hd⟩ => ⟨d, Finset.mem_univ d, hd⟩)
      (probEvent_mono _ fun res ⟨d, _, hd⟩ => ⟨d, hd⟩)
  rw [hrew]
  refine hbi.trans ?_
  have hper : ∀ d : Fin D_star,
      probEvent μ (fun res => res d = false) ≤ δ / (4 * (D_star : ℝ)) := by
    intro d
    -- Peel coordinate `d` cleanly using `gp_probMap_probProdPi_eval` + `probEvent_map`
    have hmarg : probEvent μ (fun res => res d = false) =
        (boundedRejectionDist q (by linarith) hq1 r_cap false : ℝ) := by
      have hmap : probMap (fun res : Fin D_star → Bool => res d) μ =
          boundedRejectionDist q (by linarith) hq1 r_cap :=
        gp_probMap_probProdPi_eval (fun _ : Fin D_star => boundedRejectionDist q (by linarith) hq1 r_cap) d
      have hev : probEvent μ (fun res => res d = false) =
          probEvent (probMap (fun res : Fin D_star → Bool => res d) μ) (fun b => b = false) := by
        rw [probEvent_map]
      rw [hev, hmap, probEvent_eq_expect, probExpect, Fintype.sum_bool]
      simp
    rw [hmarg, boundedRejectionDist_false]
    exact hpow_le
  calc ∑ d : Fin D_star, probEvent μ (fun res => res d = false)
      ≤ ∑ _d : Fin D_star, (δ / (4 * (D_star : ℝ))) := Finset.sum_le_sum fun d _ => hper d
    _ = δ / 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hDne : (D_star : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hDne]

/-- **Rounded-Input Coefficient Error Budget (`app_gradients.tex:168–170`):**
    Reserving `ε / 2` for coefficient rounding errors (`∑_l |β_hat b l - β_mat b l| * lamH ≤ ε / 2`)
    and `ε / 2` for quantum estimation (`|est l - g l / lamH| ≤ ε / (2 * β_hat * lamH)`) gives
    simultaneous `≤ ε` accuracy on every tied derivative. -/
theorem rounded_coeff_row_error_budget {m B_tied : ℕ}
    (β_mat β_hat : Fin B_tied → Fin m → ℝ) (g est : Fin m → ℝ)
    {lamH β_max ε : ℝ} (hlam : 0 < lamH) (hβ_max : 0 < β_max) (hε : 0 < ε)
    (hg_bd : ∀ l : Fin m, |g l| ≤ lamH)
    (hβ_hat_row : ∀ b : Fin B_tied, ∑ l : Fin m, |β_hat b l| ≤ β_max)
    (hround : ∀ b : Fin B_tied, (∑ l : Fin m, |β_hat b l - β_mat b l|) * lamH ≤ ε / 2)
    (hest : ∀ l : Fin m, |est l - g l / lamH| ≤ ε / (2 * β_max * lamH)) :
    ∀ b : Fin B_tied,
      |∑ l : Fin m, β_hat b l * (lamH * est l) - ∑ l : Fin m, β_mat b l * g l| ≤ ε := by
  intro b
  have hsplit : ∑ l : Fin m, β_hat b l * (lamH * est l) - ∑ l : Fin m, β_mat b l * g l =
      (∑ l : Fin m, β_hat b l * (lamH * (est l - g l / lamH))) +
      (∑ l : Fin m, (β_hat b l - β_mat b l) * g l) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp [hlam.ne']; ring
  rw [hsplit]
  have h1 : |∑ l : Fin m, β_hat b l * (lamH * (est l - g l / lamH))| ≤ ε / 2 := by
    calc |∑ l : Fin m, β_hat b l * (lamH * (est l - g l / lamH))|
        ≤ ∑ l : Fin m, |β_hat b l * (lamH * (est l - g l / lamH))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : Fin m, |β_hat b l| * (lamH * (ε / (2 * β_max * lamH))) := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [abs_mul, abs_mul, abs_of_pos hlam]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hest l) hlam.le) (abs_nonneg _)
      _ = (∑ l : Fin m, |β_hat b l|) * (lamH * (ε / (2 * β_max * lamH))) := by rw [← Finset.sum_mul]
      _ ≤ β_max * (lamH * (ε / (2 * β_max * lamH))) :=
          mul_le_mul_of_nonneg_right (hβ_hat_row b) (by positivity)
      _ = ε / 2 := by field_simp [hlam.ne', hβ_max.ne']
  have h2 : |∑ l : Fin m, (β_hat b l - β_mat b l) * g l| ≤ ε / 2 := by
    calc |∑ l : Fin m, (β_hat b l - β_mat b l) * g l|
        ≤ ∑ l : Fin m, |(β_hat b l - β_mat b l) * g l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : Fin m, |β_hat b l - β_mat b l| * lamH := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg_bd l) (abs_nonneg _)
      _ = (∑ l : Fin m, |β_hat b l - β_mat b l|) * lamH := by rw [← Finset.sum_mul]
      _ ≤ ε / 2 := hround b
  exact (abs_add_le _ _).trans (by linarith)

/-! ### Exact Clean-Ancilla Block Encoding Built Directly From `singleSweepFlagCircuitWord` -/

/-- Number of clean ancilla qubits in `singleSweepFlagCircuitWord`:
    `k` label qubits + `k` prefix-match ancillas + `1` equality flag + `a_w` clean work qubits. -/
def sweepAncTotal (m a_w : ℕ) : ℕ :=
  Nat.clog 2 m + Nat.clog 2 m + 1 + a_w

/-- Exact wire bijection splitting `sweepTotalQubits m n a_w` into `(sweepAncTotal m a_w) × (n + 1)`
    (ancillas × flag+data), shifting label bits by XOR with `pat : QubitVec (Nat.clog 2 m)`. -/
def sweepBlockEquiv (m n a_w : ℕ) (pat : QubitVec (Nat.clog 2 m)) :
    QubitVec (sweepAncTotal m a_w) × QubitVec (n + 1) ≃ QubitVec (sweepTotalQubits m n a_w) where
  toFun := fun p wire =>
    let k := Nat.clog 2 m
    if h1 : wire.val < k then
      if pat ⟨wire.val, h1⟩ = 1 then 1 - p.1 ⟨wire.val, by unfold sweepAncTotal; omega⟩
      else p.1 ⟨wire.val, by unfold sweepAncTotal; omega⟩
    else if h2 : wire.val < k + k then
      p.1 ⟨wire.val, by unfold sweepAncTotal; omega⟩
    else if h3 : wire.val = k + k then
      p.1 ⟨k + k, by unfold sweepAncTotal; omega⟩
    else if h4 : wire.val = k + k + 1 then
      p.2 0
    else if h5 : wire.val < k + k + 1 + 1 + n then
      p.2 ⟨wire.val - (k + k + 1), by omega⟩
    else
      p.1 ⟨wire.val - (n + 1), by unfold sweepTotalQubits at wire; unfold sweepAncTotal; have := wire.isLt; omega⟩
  invFun := fun x =>
    let k := Nat.clog 2 m
    (fun a =>
      if h1 : a.val < k then
        if pat ⟨a.val, h1⟩ = 1 then 1 - x ⟨a.val, by unfold sweepTotalQubits; omega⟩
        else x ⟨a.val, by unfold sweepTotalQubits; omega⟩
      else if h2 : a.val < k + k + 1 then
        x ⟨a.val, by unfold sweepTotalQubits; omega⟩
      else
        x ⟨a.val + (n + 1), by unfold sweepAncTotal at a; unfold sweepTotalQubits; have := a.isLt; omega⟩,
     fun fd =>
      if h0 : fd.val = 0 then x (sweepFlagWire m n a_w)
      else x (sweepDataEmb m n a_w ⟨fd.val - 1, by have := fd.isLt; omega⟩))
  left_inv := fun ⟨a, fd⟩ => by
    apply Prod.ext
    · funext i; dsimp only
      by_cases h1 : i.val < Nat.clog 2 m
      · rw [dite_eq_left h1, dite_eq_left h1]
        by_cases hp : pat ⟨i.val, h1⟩ = 1
        · rw [ite_eq_left hp, ite_eq_left hp]
          generalize a i = u; fin_cases u <;> decide
        · rw [ite_eq_right hp, ite_eq_right hp]
      · rw [dite_eq_right h1]
        by_cases h2 : i.val < Nat.clog 2 m + Nat.clog 2 m + 1
        · rw [dite_eq_left h2, dite_eq_right h1]
          by_cases h2' : i.val < Nat.clog 2 m + Nat.clog 2 m
          · rw [dite_eq_left h2']
          · have h3 : i.val = Nat.clog 2 m + Nat.clog 2 m := by omega
            rw [dite_eq_right h2', dite_eq_left h3]; congr 1; exact Fin.ext h3.symm
        · rw [dite_eq_right h2]
          have hn1 : ¬ (i.val + (n + 1) < Nat.clog 2 m) := by omega
          have hn2 : ¬ (i.val + (n + 1) < Nat.clog 2 m + Nat.clog 2 m) := by omega
          have hn3 : ¬ (i.val + (n + 1) = Nat.clog 2 m + Nat.clog 2 m) := by omega
          have hn4 : ¬ (i.val + (n + 1) = Nat.clog 2 m + Nat.clog 2 m + 1) := by omega
          have hn5 : ¬ (i.val + (n + 1) < Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n) := by omega
          rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_right hn3, dite_eq_right hn4, dite_eq_right hn5]
          congr 1; apply Fin.ext; dsimp only; omega
    · funext fd_i; dsimp only
      by_cases h0 : fd_i.val = 0
      · rw [dite_eq_left h0]
        have hn1 : ¬ ((sweepFlagWire m n a_w).val < Nat.clog 2 m) := by unfold sweepFlagWire; dsimp only; omega
        have hn2 : ¬ ((sweepFlagWire m n a_w).val < Nat.clog 2 m + Nat.clog 2 m) := by unfold sweepFlagWire; dsimp only; omega
        have hn3 : ¬ ((sweepFlagWire m n a_w).val = Nat.clog 2 m + Nat.clog 2 m) := by unfold sweepFlagWire; dsimp only; omega
        have h4 : (sweepFlagWire m n a_w).val = Nat.clog 2 m + Nat.clog 2 m + 1 := by unfold sweepFlagWire; rfl
        rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_right hn3, dite_eq_left h4]
        congr 1; exact Fin.ext h0.symm
      · rw [dite_eq_right h0]
        have hval : (sweepDataEmb m n a_w ⟨fd_i.val - 1, by omega⟩).val =
            Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + (fd_i.val - 1) := rfl
        have hlt := fd_i.isLt
        have hn1 : ¬ ((sweepDataEmb m n a_w ⟨fd_i.val - 1, by omega⟩).val < Nat.clog 2 m) := by rw [hval]; omega
        have hn2 : ¬ ((sweepDataEmb m n a_w ⟨fd_i.val - 1, by omega⟩).val < Nat.clog 2 m + Nat.clog 2 m) := by rw [hval]; omega
        have hn3 : ¬ ((sweepDataEmb m n a_w ⟨fd_i.val - 1, by omega⟩).val = Nat.clog 2 m + Nat.clog 2 m) := by rw [hval]; omega
        have hn4 : ¬ ((sweepDataEmb m n a_w ⟨fd_i.val - 1, by omega⟩).val = Nat.clog 2 m + Nat.clog 2 m + 1) := by rw [hval]; omega
        have h5 : (sweepDataEmb m n a_w ⟨fd_i.val - 1, by omega⟩).val < Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n := by rw [hval]; omega
        rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_right hn3, dite_eq_right hn4, dite_eq_left h5]
        congr 1; apply Fin.ext; dsimp only; rw [hval]; omega
  right_inv := fun x => by
    funext wire; dsimp only
    by_cases h1 : wire.val < Nat.clog 2 m
    · rw [dite_eq_left h1, dite_eq_left h1]
      by_cases hp : pat ⟨wire.val, h1⟩ = 1
      · rw [ite_eq_left hp, ite_eq_left hp]
        generalize x wire = u; fin_cases u <;> decide
      · rw [ite_eq_right hp, ite_eq_right hp]
    · rw [dite_eq_right h1]
      by_cases h2 : wire.val < Nat.clog 2 m + Nat.clog 2 m
      · rw [dite_eq_left h2, dite_eq_right h1, dite_eq_left (by omega : wire.val < Nat.clog 2 m + Nat.clog 2 m + 1)]
      · rw [dite_eq_right h2]
        by_cases h3 : wire.val = Nat.clog 2 m + Nat.clog 2 m
        · rw [dite_eq_left h3]
          have hn1 : ¬ (Nat.clog 2 m + Nat.clog 2 m < Nat.clog 2 m) := by omega
          have h2' : Nat.clog 2 m + Nat.clog 2 m < Nat.clog 2 m + Nat.clog 2 m + 1 := by omega
          rw [dite_eq_right hn1, dite_eq_left h2']; congr 1; exact Fin.ext h3.symm
        · rw [dite_eq_right h3]
          by_cases h4 : wire.val = Nat.clog 2 m + Nat.clog 2 m + 1
          · rw [dite_eq_left h4]; simp [sweepFlagWire]; congr 1; exact Fin.ext h4.symm
          · rw [dite_eq_right h4]
            by_cases h5 : wire.val < Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n
            · rw [dite_eq_left h5]
              have hne0 : ¬ (wire.val - (Nat.clog 2 m + Nat.clog 2 m + 1) = 0) := by omega
              rw [dite_eq_right hne0]; congr 1; apply Fin.ext
              change Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + (wire.val - (Nat.clog 2 m + Nat.clog 2 m + 1) - 1) = wire.val
              omega
            · rw [dite_eq_right h5]
              have hn1 : ¬ (wire.val - (n + 1) < Nat.clog 2 m) := by omega
              have hn2 : ¬ (wire.val - (n + 1) < Nat.clog 2 m + Nat.clog 2 m + 1) := by omega
              rw [dite_eq_right hn1, dite_eq_right hn2]
              congr 1; apply Fin.ext; dsimp only; omega

lemma sweepBlockEquiv_zero (m n a_w : ℕ) (pat : QubitVec (Nat.clog 2 m)) (fd : QubitVec (n + 1)) :
    sweepBlockEquiv m n a_w pat (0, fd) =
      sweepPackClean m n a_w pat (fd 0) (fun q => fd q.succ) := by
  funext wire
  simp only [sweepBlockEquiv, sweepPackClean, Equiv.coe_fn_mk]
  by_cases h1 : wire.val < Nat.clog 2 m
  · rw [dite_eq_left h1, dite_eq_left h1]
    change (if pat ⟨wire.val, h1⟩ = 1 then 1 - (0 : Qubit) else (0 : Qubit)) = pat ⟨wire.val, h1⟩
    generalize pat ⟨wire.val, h1⟩ = u; fin_cases u <;> decide
  · rw [dite_eq_right h1, dite_eq_right h1]
    by_cases h2 : wire.val < Nat.clog 2 m + Nat.clog 2 m
    · rw [dite_eq_left h2, dite_eq_left h2]; rfl
    · rw [dite_eq_right h2, dite_eq_right h2]
      by_cases h3 : wire.val = Nat.clog 2 m + Nat.clog 2 m
      · rw [dite_eq_left h3, dite_eq_left h3]; rfl
      · rw [dite_eq_right h3, dite_eq_right h3]
        by_cases h4 : wire.val = Nat.clog 2 m + Nat.clog 2 m + 1
        · rw [dite_eq_left h4, dite_eq_left h4]
        · rw [dite_eq_right h4, dite_eq_right h4]
          by_cases h5 : wire.val < Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n
          · rw [dite_eq_left h5, dite_eq_left h5]
            congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
          · rw [dite_eq_right h5, dite_eq_right h5]; rfl

/-- Exact clean-ancilla block encoding of `(-Y) ⊗ (W_{gap l} Q_l W_{gap l}†)` built directly by
    reindexing `evalCliffordTWord (singleSweepFlagCircuitWord G_circ gap Q)` with `sweepBlockEquiv`. -/
def sweepLabelBlockEncoding {R m n a_w : ℕ}
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n) (l : Fin m) :
    Matrix (QubitVec (sweepAncTotal m a_w) × QubitVec (n + 1))
      (QubitVec (sweepAncTotal m a_w) × QubitVec (n + 1)) ℂ :=
  let e := sweepBlockEquiv m n a_w (WUP.GeneralTomography.natToQubitVec (Nat.clog 2 m) l.val)
  let U := evalCliffordTWord (singleSweepFlagCircuitWord G_circ gap Q)
  Matrix.of fun p q => U (e p) (e q)

lemma sweepLabelBlockEncoding_unitary {R m n a_w : ℕ}
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n) (l : Fin m) :
    sweepLabelBlockEncoding G_circ gap Q l ∈
      Matrix.unitaryGroup (QubitVec (sweepAncTotal m a_w) × QubitVec (n + 1)) ℂ := by
  let e := sweepBlockEquiv m n a_w (WUP.GeneralTomography.natToQubitVec (Nat.clog 2 m) l.val)
  let U := evalCliffordTWord (singleSweepFlagCircuitWord G_circ gap Q)
  have hU := (Matrix.mem_unitaryGroup_iff).mp (evalCliffordTWord_mem_unitary (singleSweepFlagCircuitWord G_circ gap Q))
  rw [Matrix.star_eq_conjTranspose] at hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext p q
  simp only [sweepLabelBlockEncoding, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  change ∑ r, U (e p) (e r) * star (U (e q) (e r)) = if p = q then 1 else 0
  rw [Equiv.sum_comp e (fun z => U (e p) z * star (U (e q) z))]
  have h := congrFun₂ hU (e p) (e q)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
  rw [h]; simp only [e.injective.eq_iff]

lemma sweepLabelBlockEncoding_zeroBlock {R m n a_w : ℕ}
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hG_impl : ∀ r : Fin R, LayerImplementsUnitary (G_circ r) (G_mat r))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n) (l : Fin m) :
    let W : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ := fun r => ((List.ofFn G_mat).take r.val).prod
    zeroBlock (sweepLabelBlockEncoding G_circ gap Q l) =
      (liftFlagHerm (negYFlagOp (unitaryConjHerm (W (gap l)) (pauliHerm (Q l))))).mat := by
  intro W
  ext x y
  change evalCliffordTWord (singleSweepFlagCircuitWord G_circ gap Q)
      (sweepBlockEquiv m n a_w (WUP.GeneralTomography.natToQubitVec (Nat.clog 2 m) l.val) (0, x))
      (sweepBlockEquiv m n a_w (WUP.GeneralTomography.natToQubitVec (Nat.clog 2 m) l.val) (0, y)) = _
  rw [sweepBlockEquiv_zero, sweepBlockEquiv_zero,
    evalCliffordTWord_singleSweepFlagCircuit G_circ G_mat hG_u hG_impl gap Q l]
  have hex : ∃ (f' : Qubit) (d' : QubitVec n),
      sweepPackClean m n a_w (WUP.GeneralTomography.natToQubitVec (Nat.clog 2 m) l.val) (x 0) (fun q => x q.succ) =
        sweepPackClean m n a_w (WUP.GeneralTomography.natToQubitVec (Nat.clog 2 m) l.val) f' d' :=
    ⟨x 0, fun q => x q.succ, rfl⟩
  rw [ite_eq_left hex]
  have hw := sweepPackClean_wires m n a_w (WUP.GeneralTomography.natToQubitVec (Nat.clog 2 m) l.val)
    (x 0) (fun q => x q.succ)
  rw [hw.2.2.2.1]
  have hdata : (fun q => sweepPackClean m n a_w (WUP.GeneralTomography.natToQubitVec (Nat.clog 2 m) l.val)
      (x 0) (fun q => x q.succ) (sweepDataEmb m n a_w q)) = (fun q => x q.succ) :=
    funext fun q => hw.2.2.2.2.1 q
  rw [hdata]
  change (-(pauli1Mat .Y)) (x 0) (y 0) *
      (W (gap l) * pauliMat (Q l) * (W (gap l))ᴴ) (fun q => x q.succ) (fun q => y q.succ) =
    Matrix.kroneckerMap (· * ·) flagNegY.mat (W (gap l) * pauliMat (Q l) * (W (gap l))ᴴ)
      ((qubitProdEquiv n).symm x) ((qubitProdEquiv n).symm y)
  rw [Matrix.kroneckerMap_apply]
  rfl

/-! ### Indexed Retained Single-Run Work & Live-Qubit Algebra (`M * S ↦ Ξ`) -/

private lemma indexed_peeling_res_gates_le {n_q m a_sweep Ξ : ℕ} {ε : ℝ}
    (hm : 1 ≤ m) (hΞ : 1 ≤ Ξ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hmeps2 : 2 ≤ (m : ℝ) / ε)
    (ha_le : a_sweep ≤ Ξ) (hm_le : m ≤ Ξ) (sk : SolovayKitaevSpec)
    (j : Fin (peelingLevels ε)) :
    let l := peelingLevels ε - 1 - j.val
    let L_gate : ℝ := paperLog (max 2 ((m : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) / ε))
    ((indexedProjectivePhaseResources n_q m (peelingKExp m 1 j.val l) (peelingAExp m l)
        a_sweep Ξ 0 sk).cliffordTGates : ℝ) ≤
      max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (43 : ℕ) * L_gate ^ (sk.polyDeg + 3) *
        ((peelingK m 1 j.val l : ℝ) * (n_q : ℝ) + Real.sqrt (peelingK m 1 j.val l : ℝ) * (Ξ : ℝ)) := by
  intro l L_gate
  have h1_le_max : 2 ^ 1 ≤ max 2 m := by omega
  have hk1 : 1 ≤ peelingKExp m 1 j.val l := le_max_left _ _
  have hx1 : 1 ≤ peelingAExp m l := by unfold peelingAExp; omega
  have hgate := indexedProjectivePhaseResources_gates_le (n_q := n_q) hm hk1 hx1 ha_le hm_le hΞ hε0 hε1 sk
  have hpoly := peeling_polyK_bounds hm hε0 hε1 hmeps2 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)
  set B := max 2 ((m : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) / ε)
  have hB2 : 2 ≤ B := le_max_left _ _
  have hL_ge1 : 1 ≤ L_gate := paperLog_ge_one _
  have hmeps_le_B : (m : ℝ) / ε ≤ B := by
    refine le_trans ?_ (le_max_right _ _)
    have hns : (1 : ℝ) ≤ ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos n_q) (by exact_mod_cast hΞ)
    have h1 : (m : ℝ) ≤ (m : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) := by
      calc (m : ℝ) = (m : ℝ) * 1 := (mul_one _).symm
        _ ≤ (m : ℝ) * (((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ)) := mul_le_mul_of_nonneg_left hns (by positivity)
        _ = (m : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) := by ring
    exact div_le_div_of_nonneg_right h1 hε0.le
  have harg_le : max 2 ((m : ℝ) * (peelingK m 1 j.val l : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) *
      (peelingX m l : ℝ) / ε) ≤ B ^ (59 : ℕ) := by
    refine max_le (hB2.trans (le_self_pow₀ (by linarith) (by omega))) ?_
    have h1 : (m : ℝ) * (peelingK m 1 j.val l : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) *
        (peelingX m l : ℝ) / ε =
        ((m : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) / ε) * (peelingK m 1 j.val l : ℝ) *
        (peelingX m l : ℝ) := by ring
    rw [h1]
    have hK59 : (peelingK m 1 j.val l : ℝ) ≤ B ^ (29 : ℕ) :=
      hpoly.1.trans (pow_le_pow_left₀ (by positivity) hmeps_le_B 29)
    have hX59 : (peelingX m l : ℝ) ≤ B ^ (29 : ℕ) :=
      hpoly.2.trans (pow_le_pow_left₀ (by positivity) hmeps_le_B 29)
    calc ((m : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) / ε) * (peelingK m 1 j.val l : ℝ) * (peelingX m l : ℝ)
        ≤ B * B ^ (29 : ℕ) * B ^ (29 : ℕ) :=
          mul_le_mul (mul_le_mul (le_max_right _ _) hK59 (by positivity) (by positivity)) hX59 (by positivity) (by positivity)
      _ = B ^ (59 : ℕ) := by ring
  have hlog60 : paperLog (max 2 ((m : ℝ) * (peelingK m 1 j.val l : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) *
      (peelingX m l : ℝ) / ε)) ≤ 60 * L_gate := by
    have hlog59 : Real.logb 2 (max 2 ((m : ℝ) * (peelingK m 1 j.val l : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) *
        (peelingX m l : ℝ) / ε)) ≤ 59 * L_gate := by
      calc Real.logb 2 _ ≤ Real.logb 2 (B ^ (59 : ℕ)) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) harg_le
        _ = 59 * Real.logb 2 B := by rw [Real.logb_pow]; norm_num
        _ ≤ 59 * L_gate := mul_le_mul_of_nonneg_left (logb_two_le_paperLog B) (by norm_num)
    unfold paperLog; exact max_le (by linarith) (by linarith)
  have hpow60 : (paperLog (max 2 ((m : ℝ) * (peelingK m 1 j.val l : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) *
      (peelingX m l : ℝ) / ε))) ^ (sk.polyDeg + 3) ≤
      (60 : ℝ) ^ sk.polyDeg * (60 : ℝ) ^ 3 * L_gate ^ (sk.polyDeg + 3) := by
    calc _ ≤ (60 * L_gate) ^ (sk.polyDeg + 3) :=
          pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hlog60 _
      _ = (60 : ℝ) ^ (sk.polyDeg + 3) * L_gate ^ (sk.polyDeg + 3) := mul_pow _ _ _
      _ = (60 : ℝ) ^ sk.polyDeg * (60 : ℝ) ^ 3 * L_gate ^ (sk.polyDeg + 3) := by rw [pow_add]
  have h8400 : (4 : ℝ) ^ sk.polyDeg * (35 : ℝ) ^ sk.polyDeg * (60 : ℝ) ^ sk.polyDeg =
      (8400 : ℝ) ^ sk.polyDeg := by rw [← mul_pow, ← mul_pow]; norm_num
  have hnum : (22000000 * (60 : ℝ) ^ 3 : ℝ) ≤ (2 : ℝ) ^ (43 : ℕ) := by norm_num
  have hsk_le : sk.constC ≤ max 1 sk.constC := le_max_right _ _
  refine hgate.trans ?_
  calc sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
        ((peelingK m 1 j.val l : ℝ) * (n_q : ℝ) + Real.sqrt (peelingK m 1 j.val l : ℝ) * (Ξ : ℝ)) *
        (paperLog _) ^ (sk.polyDeg + 3)
      ≤ max 1 sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
        ((peelingK m 1 j.val l : ℝ) * (n_q : ℝ) + Real.sqrt (peelingK m 1 j.val l : ℝ) * (Ξ : ℝ)) *
        ((60 : ℝ) ^ sk.polyDeg * (60 : ℝ) ^ 3 * L_gate ^ (sk.polyDeg + 3)) := by
        have hsk_pos := sk.constC_pos
        have h1 : 0 ≤ (peelingK m 1 j.val l : ℝ) * (n_q : ℝ) + Real.sqrt (peelingK m 1 j.val l : ℝ) * (Ξ : ℝ) := by positivity
        have hleft : sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
            ((peelingK m 1 j.val l : ℝ) * (n_q : ℝ) + Real.sqrt (peelingK m 1 j.val l : ℝ) * (Ξ : ℝ)) ≤
            max 1 sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
            ((peelingK m 1 j.val l : ℝ) * (n_q : ℝ) + Real.sqrt (peelingK m 1 j.val l : ℝ) * (Ξ : ℝ)) := by gcongr
        exact mul_le_mul hleft hpow60 (pow_nonneg ((paperLog_ge_one _).trans' zero_le_one) _) (by positivity)
    _ = max 1 sk.constC * ((4 : ℝ) ^ sk.polyDeg * (35 : ℝ) ^ sk.polyDeg * (60 : ℝ) ^ sk.polyDeg) *
        (22000000 * (60 : ℝ) ^ 3) * L_gate ^ (sk.polyDeg + 3) *
        ((peelingK m 1 j.val l : ℝ) * (n_q : ℝ) + Real.sqrt (peelingK m 1 j.val l : ℝ) * (Ξ : ℝ)) := by ring
    _ ≤ max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (43 : ℕ) * L_gate ^ (sk.polyDeg + 3) *
        ((peelingK m 1 j.val l : ℝ) * (n_q : ℝ) + Real.sqrt (peelingK m 1 j.val l : ℝ) * (Ξ : ℝ)) := by
        rw [h8400]; have hpos1 : 0 ≤ max 1 sk.constC := le_trans zero_le_one (le_max_left _ _); gcongr

private lemma gp_sum_fin_rev_eq_range (J : ℕ) (f : ℕ → ℝ) :
    ∑ j : Fin J, f (J - 1 - j.val) = ∑ l ∈ Finset.range J, f l := by
  refine Finset.sum_bij (fun j _ => J - 1 - j.val) (fun j _ => Finset.mem_range.mpr (by omega))
    (fun j₁ _ j₂ _ h => by ext; omega)
    (fun l hl => ⟨⟨J - 1 - l, by have := Finset.mem_range.mp hl; omega⟩, Finset.mem_univ _, by
      have := Finset.mem_range.mp hl; dsimp only; omega⟩)
    (fun _ _ => rfl)

/-- Single-run work/gate summation bound with indexed single-sweep cost `Ξ` (`Õ(m Ξ / ε + m n_q / ε²)`). -/
lemma indexed_retained_single_run_work_sum_le {n_q m a_sweep Ξ : ℕ} {ε : ℝ}
    (hm : 1 ≤ m) (hΞ : 1 ≤ Ξ) (ha_le : a_sweep ≤ Ξ) (hm_le : m ≤ Ξ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hmeps2 : 2 ≤ (m : ℝ) / ε)
    (sk : SolovayKitaevSpec) (C_work : ℝ) (hC_work : 1 ≤ C_work) :
    let J := peelingLevels ε
    let L_gate : ℝ := paperLog (max 2 ((m : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) / ε))
    (∑ j : Fin J,
      let l := J - 1 - j.val
      let K_j := peelingK m 1 j.val l
      let X_l := peelingX m l
      let ξ_j := stageTVBudget m 1 ε j
      let res := indexedProjectivePhaseResources n_q m (peelingKExp m 1 j.val l) (peelingAExp m l)
        a_sweep Ξ 0 sk
      (peelingStages m 1 l : ℝ) *
        (C_work * (m : ℝ) * (paperLog (X_l : ℝ)) ^ 3 *
          (paperLog (max 2 ((m : ℝ) * (X_l : ℝ) / ξ_j))) ^ 2 *
          ((res.cliffordTGates : ℝ) + 1 + ((n_q : ℝ) * (K_j : ℝ) + 1) * (paperLog (X_l : ℝ)) ^ 2 + (m : ℝ) + 1))) ≤
      C_work * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
        ((m : ℝ) * (Ξ : ℝ) / ε + (m : ℝ) * (n_q : ℝ) / ε ^ 2) *
        L_gate ^ (sk.polyDeg + 13) := by
  intro J L_gate
  have h1_le_max : 2 ^ 1 ≤ max 2 m := by omega
  have hL_ge1 : 1 ≤ L_gate := paperLog_ge_one _
  have hPLm_le : paperLog (m : ℝ) ≤ L_gate := by
    refine WUP.Foundations.paperLog_mono (by exact_mod_cast hm) (le_trans ?_ (le_max_right _ _))
    have hns : (1 : ℝ) ≤ ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos n_q) (by exact_mod_cast hΞ)
    have h1 : (m : ℝ) * ε ≤ (m : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hns hm0
      have := mul_le_mul_of_nonneg_left hε1 hm0
      nlinarith
    exact (le_div_iff₀ hε0).mpr h1
  have hPLmeps_le : paperLog ((m : ℝ) / ε) ≤ L_gate := by
    refine WUP.Foundations.paperLog_mono (by positivity) (le_trans ?_ (le_max_right _ _))
    have hns : (1 : ℝ) ≤ ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos n_q) (by exact_mod_cast hΞ)
    have h1 : (m : ℝ) ≤ (m : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) := by
      calc (m : ℝ) = (m : ℝ) * 1 := (mul_one _).symm
        _ ≤ (m : ℝ) * (((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ)) := mul_le_mul_of_nonneg_left hns (by positivity)
        _ = (m : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) := by ring
    exact div_le_div_of_nonneg_right h1 hε0.le
  let a₀ : ℝ := ((12 + 3 * Nat.clog 2 m : ℕ) : ℝ)
  have ha0_bd := peelingAExp_paperLog_bounds hm 0
  have ha0_ge1 : 1 ≤ a₀ := ha0_bd.1
  have ha0_ub : a₀ ≤ 18 * L_gate := ha0_bd.2.1.trans (by linarith)
  set C_sk : ℝ := max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (43 : ℕ) * L_gate ^ (sk.polyDeg + 3)
  have hCsk_ge1 : 1 ≤ C_sk := by
    dsimp only [C_sk]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (by norm_num)))
        (by norm_num)) (one_le_pow₀ hL_ge1)
  have hterm : ∀ j : Fin J,
      let l := J - 1 - j.val
      let K_j := peelingK m 1 j.val l
      let X_l := peelingX m l
      let ξ_j := stageTVBudget m 1 ε j
      let res := indexedProjectivePhaseResources n_q m (peelingKExp m 1 j.val l) (peelingAExp m l)
        a_sweep Ξ 0 sk
      (peelingStages m 1 l : ℝ) *
        (C_work * (m : ℝ) * (paperLog (X_l : ℝ)) ^ 3 *
          (paperLog (max 2 ((m : ℝ) * (X_l : ℝ) / ξ_j))) ^ 2 *
          ((res.cliffordTGates : ℝ) + 1 + ((n_q : ℝ) * (K_j : ℝ) + 1) * (paperLog (X_l : ℝ)) ^ 2 + (m : ℝ) + 1)) ≤
      C_work * C_sk * 2500 * L_gate ^ 2 *
        (37008 * ((m : ℝ) * (n_q : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8) +
         18504 * ((m : ℝ) * (Ξ : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5) +
         4 * 18 ^ 6 * ((m : ℝ) * (Ξ : ℝ) / ε) * L_gate ^ 6) := by
    intro j l K_j X_l ξ_j res
    have hres_le := indexed_peeling_res_gates_le (n_q := n_q) hm hΞ hε0 hε1 hmeps2 ha_le hm_le sk j
    have hlogξ : paperLog (max 2 ((m : ℝ) * (X_l : ℝ) / ξ_j)) ≤ 50 * L_gate :=
      (stageLogArg_noQ_le_paperLog_Meps hm hε0 hε1 hmeps2 j).trans (by linarith)
    have hlogξ2 : (paperLog (max 2 ((m : ℝ) * (X_l : ℝ) / ξ_j))) ^ 2 ≤ 2500 * L_gate ^ 2 := by
      calc _ ≤ (50 * L_gate) ^ 2 := pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hlogξ 2
        _ = 2500 * L_gate ^ 2 := by ring
    have ha_eq : (peelingAExp m l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hm l).2.2.1
    have hPLX : paperLog (X_l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hm l).2.2.2.trans ha_eq
    have hL1 : (peelingStages m 1 l : ℝ) = a₀ + (l : ℝ) := by unfold peelingStages; simp [ha_eq]
    have ha_le_18 : a₀ + (l : ℝ) ≤ 18 * L_gate := by
      rw [← ha_eq]; exact (peelingAExp_le_18_paperLog_Meps hm hε0 hε1 hmeps2 j).trans (by linarith)
    have ha_ge1 : 1 ≤ a₀ + (l : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) l]
    have hK_ub : (K_j : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 := by
      have h1 := (peelingK_bounds hε0 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)).2.2
      simpa [K_j, J, l, ha_eq] using h1
    have hsqrtK_ub : Real.sqrt (K_j : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε := by
      have h1 : Real.sqrt (K_j : ℝ) ≤ Real.sqrt (18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2) :=
        Real.sqrt_le_sqrt hK_ub
      have h916 : (9 / 16 : ℝ) ^ l = ((3 / 4 : ℝ) ^ l) ^ 2 := by rw [← pow_mul, mul_comm l 2, pow_mul]; norm_num
      have hsq : 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 =
          18504 * ((a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) ^ 2 := by rw [h916]; ring
      rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)] at h1
      have hrt : Real.sqrt 18504 ≤ 18504 := by
        calc Real.sqrt 18504 ≤ Real.sqrt (18504 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 18504 := Real.sqrt_sq (by norm_num)
      exact h1.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right hrt (by positivity)) (by ring))
    have hm_le_Ξ_eps : (m : ℝ) ≤ (Ξ : ℝ) / ε := by
      rw [le_div_iff₀ hε0]
      have hmΞ : (m : ℝ) ≤ (Ξ : ℝ) := by exact_mod_cast hm_le
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hΞ_eps_ge1 : (1 : ℝ) ≤ (Ξ : ℝ) / ε := by
      rw [one_le_div hε0]
      have hΞ1 : (1 : ℝ) ≤ (Ξ : ℝ) := by exact_mod_cast hΞ
      linarith
    have hbracket :
        (res.cliffordTGates : ℝ) + 1 + ((n_q : ℝ) * (K_j : ℝ) + 1) * (a₀ + (l : ℝ)) ^ 2 + (m : ℝ) + 1 ≤
        C_sk * (2 * (K_j : ℝ) * (n_q : ℝ) * (a₀ + (l : ℝ)) ^ 2 +
          Real.sqrt (K_j : ℝ) * (Ξ : ℝ) + 4 * ((Ξ : ℝ) / ε) * (a₀ + (l : ℝ)) ^ 2) := by
      have ha2 : (1 : ℝ) ≤ (a₀ + (l : ℝ)) ^ 2 := one_le_pow₀ ha_ge1
      have hKn_le : (K_j : ℝ) * (n_q : ℝ) ≤ (K_j : ℝ) * (n_q : ℝ) * (a₀ + (l : ℝ)) ^ 2 :=
        le_mul_of_one_le_right (by positivity) ha2
      have hrest_le : 1 + ((n_q : ℝ) * (K_j : ℝ) + 1) * (a₀ + (l : ℝ)) ^ 2 + (m : ℝ) + 1 ≤
          C_sk * ((K_j : ℝ) * (n_q : ℝ) * (a₀ + (l : ℝ)) ^ 2 + 4 * ((Ξ : ℝ) / ε) * (a₀ + (l : ℝ)) ^ 2) := by
        have h2a : (1 : ℝ) + 1 * (a₀ + (l : ℝ)) ^ 2 + (m : ℝ) + 1 ≤ 4 * ((Ξ : ℝ) / ε) * (a₀ + (l : ℝ)) ^ 2 := by
          nlinarith only [hm_le_Ξ_eps, hΞ_eps_ge1, ha2]
        have hsum : 1 + ((n_q : ℝ) * (K_j : ℝ) + 1) * (a₀ + (l : ℝ)) ^ 2 + (m : ℝ) + 1 ≤
            (K_j : ℝ) * (n_q : ℝ) * (a₀ + (l : ℝ)) ^ 2 + 4 * ((Ξ : ℝ) / ε) * (a₀ + (l : ℝ)) ^ 2 := by
          linarith only [h2a]
        exact hsum.trans (le_mul_of_one_le_left (by positivity) hCsk_ge1)
      have hres_le' : (res.cliffordTGates : ℝ) ≤
          C_sk * ((K_j : ℝ) * (n_q : ℝ) * (a₀ + (l : ℝ)) ^ 2 + Real.sqrt (K_j : ℝ) * (Ξ : ℝ)) := by
        refine hres_le.trans ?_
        dsimp only [C_sk]
        exact mul_le_mul_of_nonneg_left (by linarith only [hKn_le]) (by positivity)
      linarith only [hres_le', hrest_le]
    rw [hPLX, hL1]
    have hprod_bound :
        (a₀ + (l : ℝ)) * (C_work * (m : ℝ) * (a₀ + (l : ℝ)) ^ 3 *
          (paperLog (max 2 ((m : ℝ) * (X_l : ℝ) / ξ_j))) ^ 2 *
          ((res.cliffordTGates : ℝ) + 1 + ((n_q : ℝ) * (K_j : ℝ) + 1) * (a₀ + (l : ℝ)) ^ 2 + (m : ℝ) + 1)) ≤
        C_work * C_sk * 2500 * L_gate ^ 2 *
          ((m : ℝ) * (a₀ + (l : ℝ)) ^ 4 *
            (2 * (K_j : ℝ) * (n_q : ℝ) * (a₀ + (l : ℝ)) ^ 2 +
              Real.sqrt (K_j : ℝ) * (Ξ : ℝ) + 4 * ((Ξ : ℝ) / ε) * (a₀ + (l : ℝ)) ^ 2)) := by
      have h1 := mul_le_mul hlogξ2 hbracket (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (a₀ + (l : ℝ)) * (C_work * (m : ℝ) * (a₀ + (l : ℝ)) ^ 3) by positivity)
      linarith
    refine hprod_bound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hpart1 : (m : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (2 * (K_j : ℝ) * (n_q : ℝ) * (a₀ + (l : ℝ)) ^ 2) ≤
        37008 * ((m : ℝ) * (n_q : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8) := by
      have hmul := mul_le_mul_of_nonneg_left hK_ub (show 0 ≤ 2 * (m : ℝ) * (n_q : ℝ) * (a₀ + (l : ℝ)) ^ 6 by positivity)
      calc (m : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (2 * (K_j : ℝ) * (n_q : ℝ) * (a₀ + (l : ℝ)) ^ 2)
          = 2 * (m : ℝ) * (n_q : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (K_j : ℝ) := by ring
        _ ≤ 2 * (m : ℝ) * (n_q : ℝ) * (a₀ + (l : ℝ)) ^ 6 *
            (18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2) := hmul
        _ = 37008 * ((m : ℝ) * (n_q : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8) := by ring
    have hpart2 : (m : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (Real.sqrt (K_j : ℝ) * (Ξ : ℝ)) ≤
        18504 * ((m : ℝ) * (Ξ : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5) := by
      have hmul := mul_le_mul_of_nonneg_left hsqrtK_ub (show 0 ≤ (m : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (Ξ : ℝ) by positivity)
      calc (m : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (Real.sqrt (K_j : ℝ) * (Ξ : ℝ))
          = (m : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (Ξ : ℝ) * Real.sqrt (K_j : ℝ) := by ring
        _ ≤ (m : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (Ξ : ℝ) *
            (18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) := hmul
        _ = 18504 * ((m : ℝ) * (Ξ : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5) := by ring
    have hpart3 : (m : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (4 * ((Ξ : ℝ) / ε) * (a₀ + (l : ℝ)) ^ 2) ≤
        4 * 18 ^ 6 * ((m : ℝ) * (Ξ : ℝ) / ε) * L_gate ^ 6 := by
      have hpow6 : (a₀ + (l : ℝ)) ^ 6 ≤ (18 * L_gate) ^ 6 := pow_le_pow_left₀ (by positivity) ha_le_18 6
      calc (m : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (4 * ((Ξ : ℝ) / ε) * (a₀ + (l : ℝ)) ^ 2)
          = 4 * ((m : ℝ) * (Ξ : ℝ) / ε) * (a₀ + (l : ℝ)) ^ 6 := by ring
        _ ≤ 4 * ((m : ℝ) * (Ξ : ℝ) / ε) * (18 * L_gate) ^ 6 := mul_le_mul_of_nonneg_left hpow6 (by positivity)
        _ = 4 * 18 ^ 6 * ((m : ℝ) * (Ξ : ℝ) / ε) * L_gate ^ 6 := by ring
    linarith
  have hsum8 := (geom_poly_sum_bound (d := 8) (by omega) ha0_ge1 J).2.2.2
  have hsum5 := (geom_poly_sum_bound (d := 5) (by omega) ha0_ge1 J).2.1
  have hJ_le : (J : ℝ) ≤ 4 * L_gate := (peelingLevels_le_four_paperLog hm hε0 hε1 hmeps2).trans (by linarith)
  have hS1 : ∑ j : Fin J, (9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 8 ≤
      20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8 := by
    rw [gp_sum_fin_rev_eq_range J (fun l => (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8)]
    calc _ ≤ 20 * (40 : ℝ) ^ 8 * a₀ ^ 8 := hsum8
      _ ≤ 20 * (40 : ℝ) ^ 8 * (18 * L_gate) ^ 8 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha0_ub 8) (by positivity)
      _ = 20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8 := by ring
  have hS2 : ∑ j : Fin J, (3 / 4 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 5 ≤
      20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 8 := by
    rw [gp_sum_fin_rev_eq_range J (fun l => (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5)]
    have hL58 : L_gate ^ 5 ≤ L_gate ^ 8 := pow_le_pow_right₀ hL_ge1 (by omega)
    calc _ ≤ 20 * (40 : ℝ) ^ 5 * a₀ ^ 5 := hsum5
      _ ≤ 20 * (40 : ℝ) ^ 5 * (18 * L_gate) ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha0_ub 5) (by positivity)
      _ = 20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 5 := by ring
      _ ≤ 20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 8 := mul_le_mul_of_nonneg_left hL58 (by positivity)
  have hS3 : (J : ℝ) * L_gate ^ 6 ≤ 4 * L_gate ^ 8 := by
    have hL78 : L_gate ^ 7 ≤ L_gate ^ 8 := pow_le_pow_right₀ hL_ge1 (by omega)
    calc (J : ℝ) * L_gate ^ 6 ≤ (4 * L_gate) * L_gate ^ 6 := mul_le_mul_of_nonneg_right hJ_le (by positivity)
      _ = 4 * L_gate ^ 7 := by ring
      _ ≤ 4 * L_gate ^ 8 := mul_le_mul_of_nonneg_left hL78 (by norm_num)
  have hsum_le :
      (∑ j : Fin J,
        (peelingStages m 1 (J - 1 - j.val) : ℝ) *
          (C_work * (m : ℝ) * (paperLog (peelingX m (J - 1 - j.val) : ℝ)) ^ 3 *
            (paperLog (max 2 ((m : ℝ) * (peelingX m (J - 1 - j.val) : ℝ) / stageTVBudget m 1 ε j))) ^ 2 *
            (((indexedProjectivePhaseResources n_q m (peelingKExp m 1 j.val (J - 1 - j.val))
                (peelingAExp m (J - 1 - j.val)) a_sweep Ξ 0 sk).cliffordTGates : ℝ) + 1 +
              ((n_q : ℝ) * (peelingK m 1 j.val (J - 1 - j.val) : ℝ) + 1) *
                (paperLog (peelingX m (J - 1 - j.val) : ℝ)) ^ 2 + (m : ℝ) + 1))) ≤
      C_work * C_sk * 2500 * L_gate ^ 2 *
        (37008 * ((m : ℝ) * (n_q : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8) +
         18504 * ((m : ℝ) * (Ξ : ℝ) / ε) * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 8) +
         4 * 18 ^ 6 * ((m : ℝ) * (Ξ : ℝ) / ε) * (4 * L_gate ^ 8)) := by
    calc ∑ j : Fin J, _
        ≤ ∑ j : Fin J, (C_work * C_sk * 2500 * L_gate ^ 2 *
            (37008 * ((m : ℝ) * (n_q : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 8) +
             18504 * ((m : ℝ) * (Ξ : ℝ) / ε) * ((3 / 4 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 5) +
             4 * 18 ^ 6 * ((m : ℝ) * (Ξ : ℝ) / ε) * L_gate ^ 6)) := Finset.sum_le_sum fun j _ => hterm j
      _ = C_work * C_sk * 2500 * L_gate ^ 2 *
            (37008 * ((m : ℝ) * (n_q : ℝ) / ε ^ 2) *
                (∑ j : Fin J, (9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 8) +
             18504 * ((m : ℝ) * (Ξ : ℝ) / ε) *
                (∑ j : Fin J, (3 / 4 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 5) +
             4 * 18 ^ 6 * ((m : ℝ) * (Ξ : ℝ) / ε) * ((J : ℝ) * L_gate ^ 6)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 := mul_le_mul_of_nonneg_left hS1 (show 0 ≤ 37008 * ((m : ℝ) * (n_q : ℝ) / ε ^ 2) by positivity)
          have h2 := mul_le_mul_of_nonneg_left hS2 (show 0 ≤ 18504 * ((m : ℝ) * (Ξ : ℝ) / ε) by positivity)
          have h3 := mul_le_mul_of_nonneg_left hS3 (show 0 ≤ 4 * 18 ^ 6 * ((m : ℝ) * (Ξ : ℝ) / ε) by positivity)
          linarith
  refine hsum_le.trans ?_
  have hcoef1 : (2500 * (37008 * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8)) : ℝ) ≤ (2 : ℝ) ^ (117 : ℕ) := by norm_num
  have hcoef2 : (2500 * (18504 * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5) + 4 * 18 ^ 6 * 4) : ℝ) ≤ (2 : ℝ) ^ (117 : ℕ) := by norm_num
  have hinner :
      2500 * (37008 * ((m : ℝ) * (n_q : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8) +
        18504 * ((m : ℝ) * (Ξ : ℝ) / ε) * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 8) +
        4 * 18 ^ 6 * ((m : ℝ) * (Ξ : ℝ) / ε) * (4 * L_gate ^ 8)) ≤
      (2 : ℝ) ^ (117 : ℕ) * ((m : ℝ) * (Ξ : ℝ) / ε + (m : ℝ) * (n_q : ℝ) / ε ^ 2) * L_gate ^ 8 := by
    have hrew :
        2500 * (37008 * ((m : ℝ) * (n_q : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8) +
          18504 * ((m : ℝ) * (Ξ : ℝ) / ε) * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 8) +
          4 * 18 ^ 6 * ((m : ℝ) * (Ξ : ℝ) / ε) * (4 * L_gate ^ 8)) =
        ((2500 * (37008 * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8))) * ((m : ℝ) * (n_q : ℝ) / ε ^ 2) +
         (2500 * (18504 * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5) + 4 * 18 ^ 6 * 4)) *
           ((m : ℝ) * (Ξ : ℝ) / ε)) * L_gate ^ 8 := by ring
    rw [hrew]
    have h1 := mul_le_mul_of_nonneg_right hcoef1 (show 0 ≤ (m : ℝ) * (n_q : ℝ) / ε ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hcoef2 (show 0 ≤ (m : ℝ) * (Ξ : ℝ) / ε by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2pow : (2 : ℝ) ^ (43 : ℕ) * (2 : ℝ) ^ (117 : ℕ) = (2 : ℝ) ^ (160 : ℕ) := by rw [← pow_add]
  have hLpow : L_gate ^ (sk.polyDeg + 3) * L_gate ^ 2 * L_gate ^ 8 = L_gate ^ (sk.polyDeg + 13) := by
    rw [← pow_add, ← pow_add]
  have hfact :
      C_work * C_sk * 2500 * L_gate ^ 2 *
        (37008 * ((m : ℝ) * (n_q : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8) +
         18504 * ((m : ℝ) * (Ξ : ℝ) / ε) * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 8) +
         4 * 18 ^ 6 * ((m : ℝ) * (Ξ : ℝ) / ε) * (4 * L_gate ^ 8)) =
      (C_work * C_sk * L_gate ^ 2) *
        (2500 * (37008 * ((m : ℝ) * (n_q : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8) +
         18504 * ((m : ℝ) * (Ξ : ℝ) / ε) * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 8) +
         4 * 18 ^ 6 * ((m : ℝ) * (Ξ : ℝ) / ε) * (4 * L_gate ^ 8))) := by ring
  rw [hfact]
  calc (C_work * C_sk * L_gate ^ 2) * _
      ≤ (C_work * C_sk * L_gate ^ 2) *
          ((2 : ℝ) ^ (117 : ℕ) * ((m : ℝ) * (Ξ : ℝ) / ε + (m : ℝ) * (n_q : ℝ) / ε ^ 2) * L_gate ^ 8) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = C_work * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg *
          ((2 : ℝ) ^ (43 : ℕ) * (2 : ℝ) ^ (117 : ℕ)) *
          ((m : ℝ) * (Ξ : ℝ) / ε + (m : ℝ) * (n_q : ℝ) / ε ^ 2) *
          (L_gate ^ (sk.polyDeg + 3) * L_gate ^ 2 * L_gate ^ 8) := by dsimp only [C_sk]; ring
    _ = C_work * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
          ((m : ℝ) * (Ξ : ℝ) / ε + (m : ℝ) * (n_q : ℝ) / ε ^ 2) *
          L_gate ^ (sk.polyDeg + 13) := by rw [h2pow, hLpow]

/-- Live-qubit bound for each stage of the indexed retained algorithm:
    `O(a_w + m * log²(m / ε) + n_q * log⁴ m / ε²)`. -/
lemma indexed_retained_stage_qubits_le {n_q m a_w Ξ : ℕ} {ε : ℝ}
    (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hmeps2 : 2 ≤ (m : ℝ) / ε)
    (sk : SolovayKitaevSpec) (C_q : ℝ) (hC_q : 1 ≤ C_q)
    (j : Fin (peelingLevels ε)) :
    let l := peelingLevels ε - 1 - j.val
    let K_j := peelingK m 1 j.val l
    let X_l := peelingX m l
    let ξ_j := stageTVBudget m 1 ε j
    let res := indexedProjectivePhaseResources n_q m (peelingKExp m 1 j.val l) (peelingAExp m l)
      (sweepAncTotal m a_w) Ξ 0 sk
    C_q * (((n_q * K_j : ℕ) : ℝ) * (paperLog (X_l : ℝ)) ^ 2 + (m : ℝ) * (paperLog (X_l : ℝ)) ^ 2 +
        (res.auxQubits : ℝ) + paperLog (max 2 ((m : ℝ) * (X_l : ℝ) / ξ_j))) ≤
      C_q * (2 : ℝ) ^ (54 : ℕ) *
        ((a_w : ℝ) + (m : ℝ) * (paperLog ((m : ℝ) / ε)) ^ 2 + (n_q : ℝ) * (paperLog (m : ℝ)) ^ 4 / ε ^ 2) := by
  intro l K_j X_l ξ_j res
  have h1_le_max : 2 ^ 1 ≤ max 2 m := by omega
  have hpoly := peeling_polyK_bounds hm hε0 hε1 hmeps2 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)
  have haux : (res.auxQubits : ℝ) ≤ (sweepAncTotal m a_w : ℝ) + 510 * paperLog ((m : ℝ) / ε) :=
    indexedProjectivePhaseResources_aux_le (n_q := n_q) (a_sweep := sweepAncTotal m a_w) (Ξ := Ξ)
      hm (show 1 ≤ peelingKExp m 1 j.val l from le_max_left _ _) (by unfold peelingAExp; omega)
      hε0 hε1 hmeps2 hpoly.1 hpoly.2 sk
  let a₀ : ℝ := ((12 + 3 * Nat.clog 2 m : ℕ) : ℝ)
  have ha0_bd := peelingAExp_paperLog_bounds hm 0
  have ha0_ge1 : 1 ≤ a₀ := ha0_bd.1
  have ha0_ub : a₀ ≤ 18 * paperLog (m : ℝ) := ha0_bd.2.1
  have ha_eq : (peelingAExp m l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hm l).2.2.1
  have hPLX : paperLog (X_l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hm l).2.2.2.trans ha_eq
  have hK_ub : (K_j : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 := by
    simpa [K_j, l, ha_eq] using (peelingK_bounds hε0 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)).2.2
  have hgp := (geom_poly_sum_bound (d := 4) (by omega) ha0_ge1 (peelingLevels ε)).2.2.1 l
  have ht1 : ((n_q * K_j : ℕ) : ℝ) * (paperLog (X_l : ℝ)) ^ 2 ≤
      (18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * ((n_q : ℝ) * (paperLog (m : ℝ)) ^ 4 / ε ^ 2) := by
    rw [Nat.cast_mul, hPLX]
    calc (n_q : ℝ) * (K_j : ℝ) * (a₀ + (l : ℝ)) ^ 2
        ≤ (n_q : ℝ) * (18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2) * (a₀ + (l : ℝ)) ^ 2 := by gcongr
      _ = 18504 * (n_q : ℝ) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 4) / ε ^ 2 := by ring
      _ ≤ 18504 * (n_q : ℝ) * ((40 : ℝ) ^ 4 * a₀ ^ 4) / ε ^ 2 := by gcongr
      _ ≤ 18504 * (n_q : ℝ) * ((40 : ℝ) ^ 4 * (18 * paperLog (m : ℝ)) ^ 4) / ε ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) ha0_ub 4; gcongr
      _ = (18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * ((n_q : ℝ) * (paperLog (m : ℝ)) ^ 4 / ε ^ 2) := by ring
  have ha_le18 : a₀ + (l : ℝ) ≤ 18 * paperLog ((m : ℝ) / ε) := by
    rw [← ha_eq]; exact peelingAExp_le_18_paperLog_Meps hm hε0 hε1 hmeps2 j
  have ht2 : (m : ℝ) * (paperLog (X_l : ℝ)) ^ 2 ≤ 324 * ((m : ℝ) * (paperLog ((m : ℝ) / ε)) ^ 2) := by
    rw [hPLX]
    calc (m : ℝ) * (a₀ + (l : ℝ)) ^ 2 ≤ (m : ℝ) * (18 * paperLog ((m : ℝ) / ε)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha_le18 2) (by positivity)
      _ = 324 * ((m : ℝ) * (paperLog ((m : ℝ) / ε)) ^ 2) := by ring
  have ht3 := stageLogArg_noQ_le_paperLog_Meps hm hε0 hε1 hmeps2 j
  have hPL1 : 1 ≤ paperLog ((m : ℝ) / ε) := paperLog_ge_one _
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hclog_le : (Nat.clog 2 m : ℝ) ≤ 2 * paperLog ((m : ℝ) / ε) := by
    have h1 := clog_two_le_two_mul_paperLog m
    have h2 : paperLog (m : ℝ) ≤ paperLog ((m : ℝ) / ε) :=
      WUP.Foundations.paperLog_mono (by exact_mod_cast hm) ((le_div_iff₀ hε0).mpr (by nlinarith))
    linarith
  have hasw : (sweepAncTotal m a_w : ℝ) ≤ (a_w : ℝ) + 5 * paperLog ((m : ℝ) / ε) := by
    unfold sweepAncTotal; push_cast; linarith
  have hPL_le_m : paperLog ((m : ℝ) / ε) ≤ (m : ℝ) * (paperLog ((m : ℝ) / ε)) ^ 2 := by
    have h1 : paperLog ((m : ℝ) / ε) ≤ (paperLog ((m : ℝ) / ε)) ^ 2 := by nlinarith only [hPL1]
    exact h1.trans (le_mul_of_one_le_left (by positivity) hm1)
  rw [mul_assoc C_q]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hC_q])
  have hnum1 : (18504 * 40 ^ 4 * 18 ^ 4 : ℝ) ≤ (2 : ℝ) ^ (54 : ℕ) := by norm_num
  have hnum2 : (324 + 565 : ℝ) ≤ (2 : ℝ) ^ (54 : ℕ) := by norm_num
  have hnum3 : (1 : ℝ) ≤ (2 : ℝ) ^ (54 : ℕ) := by norm_num
  have h1 := mul_le_mul_of_nonneg_right hnum1 (show 0 ≤ (n_q : ℝ) * (paperLog (m : ℝ)) ^ 4 / ε ^ 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hnum2 (show 0 ≤ (m : ℝ) * (paperLog ((m : ℝ) / ε)) ^ 2 by positivity)
  have h3 := mul_le_mul_of_nonneg_right hnum3 (Nat.cast_nonneg (α := ℝ) a_w)
  linarith only [haux, ht1, ht2, ht3, hasw, hPL_le_m, h1, h2, h3]

/-- Opaque top-level compiled stage for the indexed-sweep retained algorithm. -/
private def indexedRetainedStage {n_q m K D B_r : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hm : 1 ≤ m) (X : ℕ) (hX256 : 256 ≤ X) (hXm : m ≤ X)
    (hB : (Nat.ceil (1 + 65536 * (WUP.WeakMeasurement.keepSteps (X : ℝ) : ℝ)) *
      Nat.ceil (20 * (WUP.WeakMeasurement.keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) * K ≤ B_r)
    (V : Fin m → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n_q))
      ((W_anc × Fin D) × (Fin K → QubitVec n_q)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin m → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns m)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (perCallGates auxQubits : ℕ) :
    CostedBatchProtocol (QubitVec n_q) (PeelingSigns m) B_r :=
  costedLiftBlock K hB
    (compiledRetainedStageCosted hm X hX256 hXm V hV z p_mid Δ k σ ξ_stage hξ perCallGates 1 auxQubits)

private def indexedIdealStageK {n_q m K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (X : ℕ)
    (V : Fin m → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n_q))
      ((W_anc × Fin D) × (Fin K → QubitVec n_q)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin m → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns m)
    (ρ : MState (QubitVec n_q)) : ProbDistribution (PeelingSigns m) :=
  let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
  let T := WUP.WeakMeasurement.keepSteps (X : ℝ)
  let h_avg := Nat.ceil (20 * (T : ℝ) / η)
  let B_blk := Nat.ceil (1 + 65536 * (T : ℝ))
  let b_star := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (m : ℝ) * (X : ℝ))
  let N_cnt := WUP.WeakMeasurement.keepCounterCutoff T b_star
  let R := fun i => (1 / 2 : ℝ) • compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
  avgOutputLaw (keepSeedStageProto h_avg B_blk T N_cnt R b_star σ)
    (keepSeedStageProto_meas h_avg B_blk T N_cnt R b_star σ) (ρ ⊗ᴹ^ K)

/-- Helper: single-pass compiled indexed retained algorithm on `QubitVec n_q` replacing `M * S` by `Ξ`. -/
private theorem indexed_retained_single_run {n_q m a_w Ξ : ℕ} {ε : ℝ}
    (hm : 1 ≤ m) (hΞ : 1 ≤ Ξ) (ha_le : sweepAncTotal m a_w ≤ Ξ) (hm_le : m ≤ Ξ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hmeps2 : 2 ≤ (m : ℝ) / ε)
    (O : Fin m → HermitianMat (QubitVec n_q) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin m → Matrix (QubitVec (sweepAncTotal m a_w) × QubitVec n_q)
      (QubitVec (sweepAncTotal m a_w) × QubitVec n_q) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup _ ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let J := peelingLevels ε
    let L_gate : ℝ := paperLog (max 2 ((m : ℝ) * ((n_q + 1 : ℕ) : ℝ) * (Ξ : ℝ) / ε))
    ∃ (B_r : ℕ)
      (P_one : CostedBatchProtocol (QubitVec n_q) (Fin J → PeelingSigns m) B_r)
      (idealLaw : MState (QubitVec n_q) → ProbDistribution (Fin J → PeelingSigns m)),
      (B_r : ℝ) ≤ (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (m : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ τ : P_one.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (m : ℝ)) ^ 5 / ε ^ 2) ∧
      (∀ τ : P_one.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          retainedStageWorkConst * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((m : ℝ) * (Ξ : ℝ) / ε + (m : ℝ) * (n_q : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ τ : P_one.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          retainedStageQubitConst * (2 : ℝ) ^ (54 : ℕ) *
            ((a_w : ℝ) + (m : ℝ) * (paperLog ((m : ℝ) / ε)) ^ 2 + (n_q : ℝ) * (paperLog (m : ℝ)) ^ 4 / ε ^ 2)) ∧
      (∀ ρ : MState (QubitVec n_q),
        tvDist (P_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (20 * (m : ℝ) ^ 2) ∧
        probEvent (idealLaw ρ)
          (fun traj => ∃ i : Fin m, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (m : ℝ) ^ 2)) := by
  intro J L_gate
  have h1_le_max : 2 ^ 1 ≤ max 2 m := by omega
  let S_r : (j : Fin J) →
      CompiledLevelSampler (a := sweepAncTotal m a_w) (S := Ξ) (ε := ε) O sk 1 j.val (J - 1 - j.val) :=
    fun j => Classical.choice (compiled_peeling_level_sampler hm ha_le hΞ hε0 hε1 hmeps2 le_rfl h1_le_max
      O hO U_O hU_O hU_zb sk j)
  let B_r : ℕ := Finset.univ.sup (fun j : Fin J =>
    (Nat.ceil (1 + 65536 * (WUP.WeakMeasurement.keepSteps (peelingX m (J - 1 - j.val) : ℝ) : ℝ)) *
      Nat.ceil (20 * (WUP.WeakMeasurement.keepSteps (peelingX m (J - 1 - j.val) : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
      peelingK m 1 j.val (J - 1 - j.val))
  have hB_ge : ∀ j : Fin J,
      (Nat.ceil (1 + 65536 * (WUP.WeakMeasurement.keepSteps (peelingX m (J - 1 - j.val) : ℝ) : ℝ)) *
        Nat.ceil (20 * (WUP.WeakMeasurement.keepSteps (peelingX m (J - 1 - j.val) : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
        peelingK m 1 j.val (J - 1 - j.val) ≤ B_r :=
    fun j => Finset.le_sup (f := fun j : Fin J =>
      (Nat.ceil (1 + 65536 * (WUP.WeakMeasurement.keepSteps (peelingX m (J - 1 - j.val) : ℝ) : ℝ)) *
        Nat.ceil (20 * (WUP.WeakMeasurement.keepSteps (peelingX m (J - 1 - j.val) : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
        peelingK m 1 j.val (J - 1 - j.val)) (Finset.mem_univ j)
  let res_of : Fin J → ProjectivePhaseResources := fun j =>
    indexedProjectivePhaseResources n_q m (peelingKExp m 1 j.val (J - 1 - j.val))
      (peelingAExp m (J - 1 - j.val)) (sweepAncTotal m a_w) Ξ 0 sk
  let stageProto : (j : Fin J) → (Fin j.val → PeelingSigns m) →
      Fin (peelingStages m 1 (J - 1 - j.val)) → PeelingSigns m →
      CostedBatchProtocol (QubitVec n_q) (PeelingSigns m) B_r := fun j hist k σ =>
    indexedRetainedStage hm (peelingX m (J - 1 - j.val))
      (peelingX_ge_bounds m (J - 1 - j.val)).2.1 (peelingX_ge_bounds m (J - 1 - j.val)).2.2
      (hB_ge j) (S_r j).V (S_r j).hV (S_r j).z (peelingMidAt j.val hist)
      (peelingDelta m 1 j.val (J - 1 - j.val)) k.val σ
      (stageTVBudget m 1 ε j) (stageTVBudget_pos hm le_rfl h1_le_max j)
      (res_of j).cliffordTGates (res_of j).auxQubits
  let lvlProto : (j : Fin J) → (Fin j.val → PeelingSigns m) →
      CostedBatchProtocol (QubitVec n_q) (PeelingSigns m) B_r := fun j hist =>
    costedIterStage (fun _ => true) (peelingStages m 1 (J - 1 - j.val)) (stageProto j hist)
  let P_one : CostedBatchProtocol (QubitVec n_q) (Fin J → PeelingSigns m) B_r :=
    costedIterLevels J lvlProto
  let idealStageK : (j : Fin J) → (Fin j.val → PeelingSigns m) →
      Fin (peelingStages m 1 (J - 1 - j.val)) → PeelingSigns m →
      MState (QubitVec n_q) → ProbDistribution (PeelingSigns m) := fun j hist k σ ρ =>
    indexedIdealStageK (peelingX m (J - 1 - j.val)) (S_r j).V (S_r j).hV (S_r j).z
      (peelingMidAt j.val hist) (peelingDelta m 1 j.val (J - 1 - j.val)) k.val σ ρ
  let idealLaw : MState (QubitVec n_q) → ProbDistribution (Fin J → PeelingSigns m) := fun ρ =>
    pathLaw J (fun j hist => markovChainLaw (fun _ => true)
      (peelingStages m 1 (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ))
  obtain ⟨hr_b, hr_c, _⟩ := peeling_retained_resource_bounds hm hΞ hε0 hε1 hmeps2
  refine ⟨B_r, P_one, idealLaw, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Batch size
    have hsup : ∀ (f : Fin J → ℕ) (C : ℝ), 0 ≤ C → (∀ j, (f j : ℝ) ≤ C) → ((Finset.univ.sup f : ℕ) : ℝ) ≤ C := by
      intro f C hC hle
      by_cases h0 : Finset.univ.sup f = 0
      · rw [h0, Nat.cast_zero]; exact hC
      · rcases Finset.exists_mem_eq_sup Finset.univ (by
          by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [hempty, Finset.sup_empty] at h0; exact h0 rfl) f with ⟨j, _, hj⟩
        rw [hj]; exact hle j
    refine hsup _ _ (by have := (paperLog_ge_one (m : ℝ)).trans' zero_le_one; positivity) fun j => ?_
    set l := J - 1 - j.val
    have h128 : (1 / (64 * ((2 : ℕ) : ℝ)) : ℝ) = (1 / 128 : ℝ) := by norm_num
    have hh : (Nat.ceil (20 * (WUP.WeakMeasurement.keepSteps (peelingX m l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) ≤
        1 + 20 * (keepStepsSpec (peelingX m l : ℝ) : ℝ) / (1 / 128 : ℝ) := by
      rw [h128]; linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 20 * (WUP.WeakMeasurement.keepSteps (peelingX m l : ℝ) : ℝ) / (1 / 128 : ℝ))]
    have hB' : (Nat.ceil (1 + 65536 * (WUP.WeakMeasurement.keepSteps (peelingX m l : ℝ) : ℝ)) : ℝ) ≤
        2 + 65536 * (keepStepsSpec (peelingX m l : ℝ) : ℝ) := by
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 + 65536 * (WUP.WeakMeasurement.keepSteps (peelingX m l : ℝ) : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul hh hB' (Nat.cast_nonneg _) (by positivity))
      (Nat.cast_nonneg (peelingK m 1 j.val l))
    have hrew : (((Nat.ceil (1 + 65536 * (WUP.WeakMeasurement.keepSteps (peelingX m l : ℝ) : ℝ)) *
        Nat.ceil (20 * (WUP.WeakMeasurement.keepSteps (peelingX m l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
        peelingK m 1 j.val l : ℕ) : ℝ) =
        (Nat.ceil (20 * (WUP.WeakMeasurement.keepSteps (peelingX m l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) *
        (Nat.ceil (1 + 65536 * (WUP.WeakMeasurement.keepSteps (peelingX m l : ℝ) : ℝ)) : ℝ) *
        (peelingK m 1 j.val l : ℝ) := by push_cast; ring
    rw [hrew]; exact hmul.trans (hr_b j)
  · -- (2) Copies
    intro τ
    have hsum : (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        ∑ j : Fin J, (peelingStages m 1 (J - 1 - j.val) : ℝ) *
          (1 + 20 * (keepStepsSpec (peelingX m (J - 1 - j.val) : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX m (J - 1 - j.val) : ℝ) : ℝ)) *
          (peelingK m 1 j.val (J - 1 - j.val) : ℝ) := by
      refine costedIterLevels_copies_real_le J lvlProto
        (fun j => (peelingStages m 1 (J - 1 - j.val) : ℝ) *
          (1 + 20 * (keepStepsSpec (peelingX m (J - 1 - j.val) : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX m (J - 1 - j.val) : ℝ) : ℝ)) *
          (peelingK m 1 j.val (J - 1 - j.val) : ℝ))
        (fun j hist τ_lvl => ?_) τ
      set l := J - 1 - j.val
      have hst := costedIterStage_copies_real_le (fun _ => true) (peelingStages m 1 l) (stageProto j hist)
        (fun _ => (1 + 20 * (keepStepsSpec (peelingX m l : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX m l : ℝ) : ℝ)) * (peelingK m 1 j.val l : ℝ))
        (fun k σ τ_st => costedLiftBlock_copies_real_le _ _ _
          (compiledRetainedStageCosted_copies_real_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) τ_st) τ_lvl
      exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    exact hsum.trans hr_c
  · -- (3) Work (and hence executed gates!) `Õ(m Ξ / ε + m n_q / ε²)`
    intro τ
    let levelWork : Fin J → ℝ := fun j =>
      let l := J - 1 - j.val
      let K_j := peelingK m 1 j.val l
      let X_l := peelingX m l
      let ξ_j := stageTVBudget m 1 ε j
      (peelingStages m 1 l : ℝ) *
        (retainedStageWorkConst * (m : ℝ) * (paperLog (X_l : ℝ)) ^ 3 *
          (paperLog (max 2 ((m : ℝ) * (X_l : ℝ) / ξ_j))) ^ 2 *
          (((res_of j).cliffordTGates : ℝ) + 1 + ((n_q : ℝ) * (K_j : ℝ) + 1) * (paperLog (X_l : ℝ)) ^ 2 + (m : ℝ) + 1))
    have hlevel_nn : ∀ j : Fin J, 0 ≤ levelWork j := fun j => by
      dsimp only [levelWork]
      have := retainedStageWorkConst_ge_one
      have := (paperLog_ge_one (peelingX m (J - 1 - j.val) : ℝ)).trans' zero_le_one
      have := (paperLog_ge_one (max 2 ((m : ℝ) * (peelingX m (J - 1 - j.val) : ℝ) / stageTVBudget m 1 ε j))).trans' zero_le_one
      positivity
    have hsum : (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ ∑ j : Fin J, levelWork j := by
      refine costedIterLevels_work_real_le J lvlProto levelWork hlevel_nn (fun j hist τ_lvl => ?_) τ
      set l := J - 1 - j.val
      have hst := costedIterStage_work_real_le (fun _ => true) (peelingStages m 1 l) (stageProto j hist)
        (fun _ => retainedStageWorkConst * (m : ℝ) * (paperLog (peelingX m l : ℝ)) ^ 3 *
          (paperLog (max 2 ((m : ℝ) * (peelingX m l : ℝ) / stageTVBudget m 1 ε j))) ^ 2 *
          (((res_of j).cliffordTGates : ℝ) + 1 +
            ((n_q : ℝ) * (peelingK m 1 j.val l : ℝ) + 1) * (paperLog (peelingX m l : ℝ)) ^ 2 + (m : ℝ) + 1))
        (fun k σ τ_st => (costedLiftBlock_work_real_le _ _ _
          (compiledRetainedStageCosted_work_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) τ_st).trans_eq
            (by push_cast; ring)) τ_lvl
      exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    exact hsum.trans (indexed_retained_single_run_work_sum_le hm hΞ ha_le hm_le hε0 hε1 hmeps2 sk
      retainedStageWorkConst retainedStageWorkConst_ge_one)
  · -- (4) Peak live qubits `O(a_w + m log²(m/ε) + n_q log⁴ m / ε²)`
    intro τ
    have hQ_nn : 0 ≤ retainedStageQubitConst * (2 : ℝ) ^ (54 : ℕ) *
        ((a_w : ℝ) + (m : ℝ) * (paperLog ((m : ℝ) / ε)) ^ 2 + (n_q : ℝ) * (paperLog (m : ℝ)) ^ 4 / ε ^ 2) := by
      have := retainedStageQubitConst_ge_one
      have := (paperLog_ge_one ((m : ℝ) / ε)).trans' zero_le_one
      have := (paperLog_ge_one (m : ℝ)).trans' zero_le_one
      positivity
    refine costedIterLevels_peakQubits_real_le J lvlProto hQ_nn (fun j hist τ_lvl => ?_) τ
    refine costedIterStage_peakQubits_real_le (fun _ => true) (peelingStages m 1 (J - 1 - j.val))
      (stageProto j hist) hQ_nn (fun k σ τ_st => ?_) τ_lvl
    have hq := costedLiftBlock_peakQubits_real_le _ _ _
      (compiledRetainedStageCosted_peakQubits_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) τ_st
    exact hq.trans (indexed_retained_stage_qubits_le hm hε0 hε1 hmeps2 sk
      retainedStageQubitConst retainedStageQubitConst_ge_one j)
  · -- (5) Uniform TV `≤ 1 / (20 m²)` and ideal failure `≤ 1 / (10 m²)`
    intro ρ
    refine ⟨?_, ?_⟩
    · have htv := costedIterLevels_tvLe J lvlProto
        (fun j hist ρ' => markovChainLaw (fun _ => true)
          (peelingStages m 1 (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ'))
        (fun j => (peelingStages m 1 (J - 1 - j.val) : ℝ) * stageTVBudget m 1 ε j)
        (fun j hist ρ' => by
          have hlvl := costedIterStage_tvLe (fun _ => true) (peelingStages m 1 (J - 1 - j.val))
            (stageProto j hist) (fun k σ ρ'' => idealStageK j hist k σ ρ'')
            (fun _ => stageTVBudget m 1 ε j)
            (fun k σ ρ'' => costedLiftBlock_tvLe _ _ _ _
              (compiledRetainedStageCosted_tvLe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ρ'') ρ'
          exact hlvl.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])) ρ
      exact htv.trans (sum_stageTVBudget_le hm le_rfl h1_le_max)
    · let p_read : (j : Fin J) → Fin m → ProbDistribution (Fin (S_r j).D_out) := fun j i =>
        (samplerPOVM ((S_r j).V i) ((S_r j).hV i)).measure (ρ ⊗ᴹ^ peelingK m 1 j.val (J - 1 - j.val))
      refine peeling_multi_level_fail_le hm hε0 le_rfl (fun j => kq_le_peelingAExp h1_le_max _)
        ρ O hO (fun j => Fin (S_r j).D_out) p_read (fun j => (S_r j).z)
        (fun j => (S_r j).hcouple ρ) (fun j hist k σ => idealStageK j hist k σ ρ) ?_
      intro j hist k σ
      let l := J - 1 - j.val
      have hw := peelingLevels_width_bounds hε0 j.isLt
      have hX_bd := peelingX_ge_bounds m l
      have hK_bd := peelingK_bounds hε0 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)
      have hK_bd' : 256 * Real.logb 2 ((2 : ℕ) : ℝ) ≤
          (peelingK m 1 j.val l : ℝ) * (peelingWidth j.val / (4 * ((peelingStages m 1 l : ℝ) + 1))) ^ 2 := by
        simpa only [peelingDelta, pow_one] using hK_bd.2.1
      dsimp only [idealStageK, indexedIdealStageK]
      rw [show (2 ^ 1 : ℕ) = 2 by rfl]
      exact mistake_contraction_step_retained (L := peelingStages m 1 l) hm hw.2.1 hw.2.2 (q := 2) le_rfl
        hX_bd.2.1 hX_bd.2.2 hK_bd' ρ O hO (p_read j) (S_r j).z ((S_r j).hcouple ρ)
        (peelingMidAt j.val hist) k.val σ _
        (fun i => (compiledEffect_bounds (S_r j).V (S_r j).hV _ (stageAccTable_le_one _ _ _ _ _) i).1)
        (fun i => (compiledEffect_bounds (S_r j).V (S_r j).hV _ (stageAccTable_le_one _ _ _ _ _) i).2)
        (fun i => compiledEffect_exp_val_eq_stageAlarmProb (S_r j).V (S_r j).hV _ _ _ _ _ _ i)

private lemma gp_b_runs_bound {m : ℕ} {δ : ℝ} (hm : 2 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / (δ / 2)) / paperLog (m : ℝ))
    let b_runs : ℕ := 2 * k_med + 1
    (b_runs : ℝ) ≤ 11 + 8 * Real.logb 2 (1 / δ) / paperLog (m : ℝ) ∧
    (b_runs : ℝ) ≤ 19 * paperLog ((m : ℝ) / δ) / paperLog (m : ℝ) := by
  intro k_med b_runs
  have hPLm1 : 1 ≤ paperLog (m : ℝ) := paperLog_ge_one _
  have hPLm_pos : 0 < paperLog (m : ℝ) := lt_of_lt_of_le zero_lt_one hPLm1
  have hlog2 : Real.logb 2 (1 / (δ / 2)) = 1 + Real.logb 2 (1 / δ) := by
    rw [show 1 / (δ / 2) = 2 * (1 / δ) by field_simp [hδ0.ne'],
      Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one one_lt_two]
  have hlog_nn : 0 ≤ Real.logb 2 (1 / δ) :=
    Real.logb_nonneg one_lt_two ((one_le_div hδ0).mpr (by linarith))
  have hceil : (k_med : ℝ) < 4 * Real.logb 2 (1 / (δ / 2)) / paperLog (m : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by rw [hlog2]; positivity)
  have hdiv1 : 8 / paperLog (m : ℝ) ≤ 8 := div_le_self (by norm_num) hPLm1
  have h1 : (b_runs : ℝ) ≤ 11 + 8 * Real.logb 2 (1 / δ) / paperLog (m : ℝ) := by
    dsimp only [b_runs]; push_cast
    rw [hlog2] at hceil
    have hsplit : 4 * (1 + Real.logb 2 (1 / δ)) / paperLog (m : ℝ) =
        4 / paperLog (m : ℝ) + 4 * Real.logb 2 (1 / δ) / paperLog (m : ℝ) := by ring
    rw [hsplit] at hceil
    linarith [show 2 * (4 / paperLog (m : ℝ)) = 8 / paperLog (m : ℝ) by ring,
      show 2 * (4 * Real.logb 2 (1 / δ) / paperLog (m : ℝ)) = 8 * Real.logb 2 (1 / δ) / paperLog (m : ℝ) by ring]
  have h2 : (b_runs : ℝ) ≤ 19 * paperLog ((m : ℝ) / δ) / paperLog (m : ℝ) := by
    have hPL_ge_m : paperLog (m : ℝ) ≤ paperLog ((m : ℝ) / δ) :=
      WUP.Foundations.paperLog_mono (by exact_mod_cast (show 1 ≤ m by omega)) ((le_div_iff₀ hδ0).mpr (by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        nlinarith))
    have hPL_ge_d : Real.logb 2 (1 / δ) ≤ paperLog ((m : ℝ) / δ) := by
      calc Real.logb 2 (1 / δ) ≤ Real.logb 2 ((m : ℝ) / δ) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity)
              (div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ m by omega)) hδ0.le)
        _ ≤ paperLog ((m : ℝ) / δ) := logb_two_le_paperLog _
    refine h1.trans ?_
    have h11 : 11 ≤ 11 * paperLog ((m : ℝ) / δ) / paperLog (m : ℝ) := by
      rw [le_div_iff₀ hPLm_pos]; linarith
    have h8 : 8 * Real.logb 2 (1 / δ) / paperLog (m : ℝ) ≤ 8 * paperLog ((m : ℝ) / δ) / paperLog (m : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hPLm_pos.le
    linarith [show 11 * paperLog ((m : ℝ) / δ) / paperLog (m : ℝ) + 8 * paperLog ((m : ℝ) / δ) / paperLog (m : ℝ) =
      19 * paperLog ((m : ℝ) / δ) / paperLog (m : ℝ) by ring]
  exact ⟨h1, h2⟩

/-- Helper: `|gradDir H ρ D| ≤ lamH` for any mixed state `ρ`, Pauli-sum `H`, and `‖D‖ ≤ 1`. -/
lemma gradDir_abs_le_lamH {n T_H : ℕ} (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|) (ρ : MState (QubitVec n))
    (D : HermitianMat (QubitVec n) ℂ) (hD : ‖D.mat‖ ≤ 1) :
    let H : HermitianMat (QubitVec n) ℂ := h0 • 1 + ∑ l : Fin T_H, c l • pauliHerm (P_H l)
    let lamH : ℝ := ∑ l : Fin T_H, |c l|
    |gradDir H ρ D| ≤ lamH := by
  intro H lamH
  have hrev := (direct_reverse_shift_identity h0 c P_H hlam ρ).2.1 D
  have h1 : |(revShiftFlagState c P_H hlam ρ).exp_val (negYFlagOp D)| ≤ 1 :=
    (exp_val_abs_le_opNorm _ _).trans ((negYFlagOp_norm_le D).trans hD)
  have h2 : gradDir H ρ D = lamH * (revShiftFlagState c P_H hlam ρ).exp_val (negYFlagOp D) := by
    dsimp only [H, lamH]; rw [hrev]; field_simp [hlam.ne']
  rw [h2, abs_mul, abs_of_pos hlam]
  exact mul_le_of_le_one_right hlam.le h1

private lemma gp_indexed_sweep_work_cap_le {m n Ξ : ℕ} {β L ε_eff L_gate : ℝ}
    (hβL : 1 < β * L) (hε_inv : ε_eff⁻¹ = 2 * β * L) (hLg1 : 1 ≤ L_gate) :
    retainedStageWorkConst * max 1 solovayKitaevInstance.constC * (8400 : ℝ) ^ solovayKitaevInstance.polyDeg *
      (2 : ℝ) ^ (160 : ℕ) * ((m : ℝ) * (Ξ : ℝ) / ε_eff + (m : ℝ) * ((n + 1 : ℕ) : ℝ) / ε_eff ^ 2) *
      L_gate ^ (solovayKitaevInstance.polyDeg + 13) ≤
    retainedStageWorkConst * max 1 solovayKitaevInstance.constC * (8400 : ℝ) ^ solovayKitaevInstance.polyDeg *
      (2 : ℝ) ^ (164 : ℕ) *
      ((m : ℝ) * (Ξ : ℝ) * (β * L) + (m : ℝ) * ((n + 1 : ℕ) : ℝ) * (β * L) ^ 2) *
      L_gate ^ (solovayKitaevInstance.polyDeg + 13) := by
  have hβL0 : 0 ≤ β * L := by linarith
  have h1 : (m : ℝ) * (Ξ : ℝ) / ε_eff + (m : ℝ) * ((n + 1 : ℕ) : ℝ) / ε_eff ^ 2 ≤
      4 * ((m : ℝ) * (Ξ : ℝ) * (β * L) + (m : ℝ) * ((n + 1 : ℕ) : ℝ) * (β * L) ^ 2) := by
    have ha : (m : ℝ) * (Ξ : ℝ) / ε_eff = 2 * ((m : ℝ) * (Ξ : ℝ) * (β * L)) := by
      rw [div_eq_mul_inv, hε_inv]; ring
    have hb : (m : ℝ) * ((n + 1 : ℕ) : ℝ) / ε_eff ^ 2 = 4 * ((m : ℝ) * ((n + 1 : ℕ) : ℝ) * (β * L) ^ 2) := by
      rw [div_eq_mul_inv, ← inv_pow, hε_inv]; ring
    rw [ha, hb]; linarith [show (0 : ℝ) ≤ (m : ℝ) * (Ξ : ℝ) * (β * L) by positivity]
  have hbase : 0 ≤ retainedStageWorkConst * max 1 solovayKitaevInstance.constC *
      (8400 : ℝ) ^ solovayKitaevInstance.polyDeg := by
    have := retainedStageWorkConst_ge_one
    have : 0 ≤ max 1 solovayKitaevInstance.constC := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hpref : 0 ≤ retainedStageWorkConst * max 1 solovayKitaevInstance.constC *
      (8400 : ℝ) ^ solovayKitaevInstance.polyDeg * (2 : ℝ) ^ (160 : ℕ) := by positivity
  have hLnn : 0 ≤ L_gate ^ (solovayKitaevInstance.polyDeg + 13) := pow_nonneg (by linarith) _
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hpref) hLnn
  refine hmul.trans ?_
  have hrew1 : retainedStageWorkConst * max 1 solovayKitaevInstance.constC *
        (8400 : ℝ) ^ solovayKitaevInstance.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
        (4 * ((m : ℝ) * (Ξ : ℝ) * (β * L) + (m : ℝ) * ((n + 1 : ℕ) : ℝ) * (β * L) ^ 2)) *
        L_gate ^ (solovayKitaevInstance.polyDeg + 13) =
      retainedStageWorkConst * max 1 solovayKitaevInstance.constC *
        (8400 : ℝ) ^ solovayKitaevInstance.polyDeg * ((2 : ℝ) ^ (160 : ℕ) * 4) *
        ((m : ℝ) * (Ξ : ℝ) * (β * L) + (m : ℝ) * ((n + 1 : ℕ) : ℝ) * (β * L) ^ 2) *
        L_gate ^ (solovayKitaevInstance.polyDeg + 13) := by ring
  rw [hrew1]
  have h164 : (2 : ℝ) ^ (160 : ℕ) * 4 ≤ (2 : ℝ) ^ (164 : ℕ) := by norm_num
  have hcore : 0 ≤ ((m : ℝ) * (Ξ : ℝ) * (β * L) + (m : ℝ) * ((n + 1 : ℕ) : ℝ) * (β * L) ^ 2) *
      L_gate ^ (solovayKitaevInstance.polyDeg + 13) := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h164 hbase) hcore]

private lemma gp_indexed_sweep_qubit_cap_le {m n a_w : ℕ} {β L ε_eff : ℝ}
    (hε_inv : ε_eff⁻¹ = 2 * β * L) :
    retainedStageQubitConst * (2 : ℝ) ^ (54 : ℕ) *
      ((a_w : ℝ) + (m : ℝ) * (paperLog ((m : ℝ) / ε_eff)) ^ 2 +
        ((n + 1 : ℕ) : ℝ) * (paperLog (m : ℝ)) ^ 4 / ε_eff ^ 2) ≤
    retainedStageQubitConst * (2 : ℝ) ^ (58 : ℕ) *
      ((a_w : ℝ) + (m : ℝ) * (paperLog ((m : ℝ) * (2 * β * L))) ^ 2 +
        ((n + 1 : ℕ) : ℝ) * (β * L) ^ 2 * (paperLog (m : ℝ)) ^ 4) := by
  have hme : (m : ℝ) / ε_eff = (m : ℝ) * (2 * β * L) := by rw [div_eq_mul_inv, hε_inv]
  have h2sq : ((n + 1 : ℕ) : ℝ) * (paperLog (m : ℝ)) ^ 4 / ε_eff ^ 2 =
      4 * (((n + 1 : ℕ) : ℝ) * (β * L) ^ 2 * (paperLog (m : ℝ)) ^ 4) := by
    rw [div_eq_mul_inv, ← inv_pow, hε_inv]; ring
  rw [hme, h2sq]
  have h54 : (2 : ℝ) ^ (54 : ℕ) * 4 ≤ (2 : ℝ) ^ (58 : ℕ) := by norm_num
  have hCq : 0 ≤ retainedStageQubitConst := (retainedStageQubitConst_ge_one).trans' zero_le_one
  have h1 : (a_w : ℝ) + (m : ℝ) * (paperLog ((m : ℝ) * (2 * β * L))) ^ 2 +
        4 * (((n + 1 : ℕ) : ℝ) * (β * L) ^ 2 * (paperLog (m : ℝ)) ^ 4) ≤
      4 * ((a_w : ℝ) + (m : ℝ) * (paperLog ((m : ℝ) * (2 * β * L))) ^ 2 +
        ((n + 1 : ℕ) : ℝ) * (β * L) ^ 2 * (paperLog (m : ℝ)) ^ 4) := by
    have : 0 ≤ (a_w : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ (m : ℝ) * (paperLog ((m : ℝ) * (2 * β * L))) ^ 2 := by positivity
    linarith
  have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCq (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (54 : ℕ)))
  refine hmul.trans ?_
  have hrew : retainedStageQubitConst * (2 : ℝ) ^ (54 : ℕ) *
        (4 * ((a_w : ℝ) + (m : ℝ) * (paperLog ((m : ℝ) * (2 * β * L))) ^ 2 +
          ((n + 1 : ℕ) : ℝ) * (β * L) ^ 2 * (paperLog (m : ℝ)) ^ 4)) =
      retainedStageQubitConst * ((2 : ℝ) ^ (54 : ℕ) * 4) *
        ((a_w : ℝ) + (m : ℝ) * (paperLog ((m : ℝ) * (2 * β * L))) ^ 2 +
          ((n + 1 : ℕ) : ℝ) * (β * L) ^ 2 * (paperLog (m : ℝ)) ^ 4) := by ring
  rw [hrew]
  have hpos : 0 ≤ (a_w : ℝ) + (m : ℝ) * (paperLog ((m : ℝ) * (2 * β * L))) ^ 2 +
      ((n + 1 : ℕ) : ℝ) * (β * L) ^ 2 * (paperLog (m : ℝ)) ^ 4 := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h54 hCq) hpos]

private lemma gp_indexed_sweep_row_err_le {m : ℕ} (β_row : Fin m → ℝ) (est truev g : Fin m → ℝ)
    {lamH β ε : ℝ} (hlam : 0 < lamH) (hβ : 1 ≤ β) (hε : 0 < ε)
    (hβ_sum : ∑ l : Fin m, |β_row l| ≤ β)
    (hg : ∀ l : Fin m, lamH * truev l = g l)
    (hest : ∀ l : Fin m, |est l - truev l| ≤ 1 / (2 * β * (lamH / ε))) :
    |(∑ l : Fin m, β_row l * (lamH * est l)) - (∑ l : Fin m, β_row l * g l)| ≤ ε := by
  have hdiff : (∑ l : Fin m, β_row l * (lamH * est l)) - (∑ l : Fin m, β_row l * g l) =
      ∑ l : Fin m, β_row l * (lamH * (est l - truev l)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => by rw [← hg l]; ring
  rw [hdiff]
  calc |∑ l : Fin m, β_row l * (lamH * (est l - truev l))|
      ≤ ∑ l : Fin m, |β_row l * (lamH * (est l - truev l))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Fin m, |β_row l| * (lamH * (1 / (2 * β * (lamH / ε)))) := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul, abs_mul, abs_of_pos hlam]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hest l) hlam.le) (abs_nonneg _)
    _ = (∑ l : Fin m, |β_row l|) * (lamH * (1 / (2 * β * (lamH / ε)))) := by rw [← Finset.sum_mul]
    _ ≤ β * (lamH * (1 / (2 * β * (lamH / ε)))) := mul_le_mul_of_nonneg_right hβ_sum (by positivity)
    _ = ε / 2 := by
        have hβ0 : β ≠ 0 := by linarith
        field_simp [hβ0, hlam.ne', hε.ne']
    _ ≤ ε := by linarith

/-- **Item 14 Headline (`thm_indexed_sweep_retained_gradients`, `app_gradients.tex:128–171`):**
    100% UNCONDITIONAL (uses `solovayKitaevInstance`, ZERO free `gateCost`/`wt` parameters!).
    Given actual Clifford+T layer circuits `G_circ : Fin R → List (CliffordTGate (n + a_w))` implementing
    unitaries `G_mat : Fin R → U(2^n)` with clean ancillas `a_w`, gap assignments `gap : Fin m → Fin R`,
    and Pauli words `Q : Fin m → PauliString n` (`2 ≤ m`), builds the gate-level single-sweep circuit
    `singleSweepFlagCircuitWord G_circ gap Q` of actual executed length `len` and `Ξ := len + a_w`,
    substitutes `Ξ` into the compiled retained-batch algorithm, and pulls it back via `costedPullbackProtocol`
    with exact `pauliPiOver4Word` shifts (`≤ 8 n + 2` Clifford+T gates/copy), achieving:
    1. Exact gate-length bounds `10 + 2 s_* + 2 m + a_w ≤ Ξ ≤ 10 + 2 s_* + a_w + ∑ (5 wt(Q_l) + 108 ⌈log₂ m⌉ + 12)`;
    2. Single-run executed Clifford+T gates (and work) `Õ(m Ξ β L + m n (β L)²)` beyond shift preparation;
    3. Amplified run count `b_runs = O(1 + log(1 / δ) / log m)` (`≤ 11 + 8 log₂(1/δ) / paperLog m`);
    4. Exact shift gate overhead `N(τ) * (8 n + 2) = O(N n)` and total copies `O((β L)² log⁴ m log(m / δ))`;
    5. Peak live qubits `O(a_w + m log²(m β L) + n (β L)² log⁴ m)` (hence `≤ O(Ξ + ...)`);
    6. Quantum failure probability `≤ δ / 2` on EVERY mixed state `ρ` (leaving `δ / 2` for classical+cap
       rejection budget `r_cap = ⌈log₂(4 D_* / δ)⌉`, total failure `≤ δ`). -/
theorem thm_indexed_sweep_retained_gradients
    {R m n a_w T_H B_tied : ℕ} (hm : 2 ≤ m)
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hG_impl : ∀ r : Fin R, LayerImplementsUnitary (G_circ r) (G_mat r))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|)
    (β_mat : Fin B_tied → Fin m → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ l : Fin m, |β_mat b l| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let H : HermitianMat (QubitVec n) ℂ := h0 • 1 + ∑ l : Fin T_H, c l • pauliHerm (P_H l)
    let lamH : ℝ := ∑ l : Fin T_H, |c l|
    let L : ℝ := lamH / ε
    let W : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ := fun r => ((List.ofFn G_mat).take r.val).prod
    let s_star : ℕ := ∑ r : Fin R, (G_circ r).length
    let len : ℕ := (singleSweepFlagCircuitWord G_circ gap Q).length
    let Ξ : ℕ := len + a_w
    let L_gate : ℝ := paperLog (max 2 ((m : ℝ) * ((n + 2 : ℕ) : ℝ) * (Ξ : ℝ) * max 2 (2 * β * L)))
    (10 + 2 * s_star + 2 * m + a_w ≤ Ξ ∧
     Ξ ≤ 10 + 2 * s_star + a_w + ∑ l : Fin m, (5 * pauliWeight (Q l) + 108 * Nat.clog 2 m + 12)) ∧
    (∃ (B_r b_runs : ℕ) (singleRunGatesCap : ℝ)
      (P_final : CostedBatchProtocol (QubitVec n) (Fin B_tied → ℝ) B_r),
      (b_runs : ℝ) ≤ 11 + 8 * Real.logb 2 (1 / δ) / paperLog (m : ℝ) ∧
      singleRunGatesCap ≤
        retainedStageWorkConst * max 1 solovayKitaevInstance.constC *
          (8400 : ℝ) ^ solovayKitaevInstance.polyDeg * (2 : ℝ) ^ (164 : ℕ) *
          ((m : ℝ) * (Ξ : ℝ) * (max 1 (β * L)) + (m : ℝ) * ((n + 1 : ℕ) : ℝ) * (max 1 (β * L)) ^ 2) *
          L_gate ^ (solovayKitaevInstance.polyDeg + 13) ∧
      (B_r : ℝ) ≤ (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) *
        (max 1 (β * L)) ^ 2 * (paperLog (m : ℝ)) ^ 4 ∧
      (∀ τ : P_final.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (76 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (max 1 (β * L)) ^ 2 * (paperLog (m : ℝ)) ^ 4 * paperLog ((m : ℝ) / δ)) ∧
      (∀ τ : P_final.Transcript,
        (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
          (b_runs : ℝ) * singleRunGatesCap +
            (CostedBatchProtocol.transcriptCopies τ : ℝ) * ((8 * n + 2 : ℕ) : ℝ)) ∧
      (∀ τ : P_final.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          retainedStageQubitConst * (2 : ℝ) ^ (58 : ℕ) *
            ((a_w : ℝ) + (m : ℝ) * (paperLog ((m : ℝ) * max 2 (2 * β * L))) ^ 2 +
              ((n + 1 : ℕ) : ℝ) * (max 1 (β * L)) ^ 2 * (paperLog (m : ℝ)) ^ 4)) ∧
      (∀ ρ : MState (QubitVec n),
        1 - δ / 2 ≤ probEvent (P_final.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          ∀ b : Fin B_tied,
            |CostedBatchProtocol.transcriptOut τ b -
              ∑ l : Fin m, β_mat b l * gradDir H ρ (unitaryConjHerm (W (gap l)) (pauliHerm (Q l)))| ≤ ε))) := by
  intro H lamH L W s_star len Ξ L_gate
  have hlen := singleSweepFlagCircuitWord_length_bounds G_circ gap Q
  have hΞ_bd : 10 + 2 * s_star + 2 * m + a_w ≤ Ξ ∧
      Ξ ≤ 10 + 2 * s_star + a_w + ∑ l : Fin m, (5 * pauliWeight (Q l) + 108 * Nat.clog 2 m + 12) := by
    dsimp only [Ξ, len, s_star]; omega
  refine ⟨hΞ_bd, ?_⟩
  have hW_u : ∀ r : Fin R, W r ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun r => by
    dsimp only [W]
    have hmem : ∀ M ∈ (List.ofFn G_mat).take r.val, M ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
      intro M hM; rcases List.mem_ofFn.mp (List.mem_of_mem_take hM) with ⟨j, rfl⟩; exact hG_u j
    generalize (List.ofFn G_mat).take r.val = L_mats at hmem ⊢
    induction L_mats with
    | nil => exact Submonoid.one_mem _
    | cons A rest ih =>
      rw [List.prod_cons]
      exact Submonoid.mul_mem _ (hmem A List.mem_cons_self) (ih fun M hM => hmem M (List.mem_cons_of_mem A hM))
  -- Case 1: `β * L ≤ 1` — zero-copy early-return protocol!
  by_cases hsmall : β * L ≤ 1
  · refine ⟨0, 0, 0, .halt (fun _ => 0) 0 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hlog_nn : 0 ≤ Real.logb 2 (1 / δ) := Real.logb_nonneg one_lt_two ((one_le_div hδ0).mpr (by linarith))
      have hPLm_pos : 0 < paperLog (m : ℝ) := lt_of_lt_of_le zero_lt_one (paperLog_ge_one _)
      have : 0 ≤ 8 * Real.logb 2 (1 / δ) / paperLog (m : ℝ) := by positivity
      rw [Nat.cast_zero]; linarith
    · have := retainedStageWorkConst_ge_one
      have := (paperLog_ge_one (max 2 ((m : ℝ) * ((n + 2 : ℕ) : ℝ) * (Ξ : ℝ) * max 2 (2 * β * L)))).trans' zero_le_one
      have : 0 ≤ max 1 solovayKitaevInstance.constC := le_trans zero_le_one (le_max_left _ _)
      have : (0 : ℝ) ≤ max 1 (β * L) := le_trans zero_le_one (le_max_left _ _)
      positivity
    · have := (paperLog_ge_one (m : ℝ)).trans' zero_le_one
      have : (0 : ℝ) ≤ max 1 (β * L) := le_trans zero_le_one (le_max_left _ _)
      simp only [Nat.cast_zero]; positivity
    · intro τ
      rw [show CostedBatchProtocol.transcriptCopies τ = 0 from rfl, Nat.cast_zero]
      have := (paperLog_ge_one (m : ℝ)).trans' zero_le_one
      have := (paperLog_ge_one ((m : ℝ) / δ)).trans' zero_le_one
      have : (0 : ℝ) ≤ max 1 (β * L) := le_trans zero_le_one (le_max_left _ _)
      positivity
    · intro τ
      rw [show CostedBatchProtocol.transcriptGates τ = 0 from rfl,
        show CostedBatchProtocol.transcriptCopies τ = 0 from rfl]
      norm_num
    · intro τ
      rw [show CostedBatchProtocol.transcriptPeakQubits τ = 0 from rfl, Nat.cast_zero]
      have := retainedStageQubitConst_ge_one
      have := (paperLog_ge_one ((m : ℝ) * max 2 (2 * β * L))).trans' zero_le_one
      have := (paperLog_ge_one (m : ℝ)).trans' zero_le_one
      have : (0 : ℝ) ≤ max 1 (β * L) := le_trans zero_le_one (le_max_left _ _)
      positivity
    · intro ρ
      have hok : ∀ b : Fin B_tied,
          |(0 : ℝ) - ∑ l : Fin m, β_mat b l * gradDir H ρ (unitaryConjHerm (W (gap l)) (pauliHerm (Q l)))| ≤ ε := by
        intro b
        rw [zero_sub, abs_neg]
        calc |∑ l : Fin m, β_mat b l * gradDir H ρ (unitaryConjHerm (W (gap l)) (pauliHerm (Q l)))|
            ≤ ∑ l : Fin m, |β_mat b l * gradDir H ρ (unitaryConjHerm (W (gap l)) (pauliHerm (Q l)))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ l : Fin m, |β_mat b l| * lamH := by
              refine Finset.sum_le_sum fun l _ => ?_
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left (gradDir_abs_le_lamH h0 c P_H hlam ρ _ ?_) (abs_nonneg _)
              exact (unitaryConjHerm_norm_le _ (hW_u (gap l)) _).trans
                (by rw [pauliHerm_mat]; exact unitary_l2_opNorm_le_one (pauliMat_unitary (Q l)))
          _ = (∑ l : Fin m, |β_mat b l|) * lamH := by rw [← Finset.sum_mul]
          _ ≤ β * lamH := mul_le_mul_of_nonneg_right (hβ_row b) hlam.le
          _ = (β * L) * ε := by dsimp only [L]; field_simp [hε.ne']
          _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hsmall hε.le
          _ = ε := one_mul ε
      have h1 : probEvent ((CostedBatchProtocol.halt (B := 0) (fun _ : Fin B_tied => (0 : ℝ)) 0 0).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => ∀ b : Fin B_tied,
              |CostedBatchProtocol.transcriptOut τ b -
                ∑ l : Fin m, β_mat b l * gradDir H ρ (unitaryConjHerm (W (gap l)) (pauliHerm (Q l)))| ≤ ε) = 1 := by
        unfold probEvent
        rw [Finset.filter_true_of_mem (fun τ _ => by cases τ; exact hok)]
        exact (CostedBatchProtocol.transcriptLaw _ _).normalized
      rw [h1]; linarith
  -- Case 2: `1 < β * L` — full indexed single-sweep retained protocol!
  push Not at hsmall
  let ε_eff : ℝ := 1 / (2 * β * L)
  have hε_eff0 : 0 < ε_eff := by dsimp only [ε_eff, L]; positivity
  have hε_eff1 : ε_eff ≤ 1 / 2 := by
    dsimp only [ε_eff]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hε_eff_le1 : ε_eff ≤ 1 := hε_eff1.trans (by norm_num)
  have hmeps2 : 2 ≤ (m : ℝ) / ε_eff := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [le_div_iff₀ hε_eff0]; nlinarith
  let O : Fin m → HermitianMat (QubitVec (n + 1)) ℂ := fun l =>
    liftFlagHerm (negYFlagOp (unitaryConjHerm (W (gap l)) (pauliHerm (Q l))))
  have hO_norm : ∀ l : Fin m, ‖(O l).mat‖ ≤ 1 := fun l =>
    ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans
      ((unitaryConjHerm_norm_le _ (hW_u (gap l)) _).trans
        (by rw [pauliHerm_mat]; exact unitary_l2_opNorm_le_one (pauliMat_unitary (Q l))))
  have hclog_le_m : Nat.clog 2 m ≤ m := (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_two_pow_self.le)
  have ha_le : sweepAncTotal m a_w ≤ Ξ := by unfold sweepAncTotal; omega
  have hm_le : m ≤ Ξ := by omega
  have hΞ1 : 1 ≤ Ξ := by omega
  obtain ⟨B_r, P_one, idealLaw, hB_r, hC_one, hW_one, hQ_one, htv_fail⟩ :=
    indexed_retained_single_run (n_q := n + 1) (a_w := a_w) (Ξ := Ξ)
      (by omega) hΞ1 ha_le hm_le hε_eff0 hε_eff_le1 hmeps2 O hO_norm
      (sweepLabelBlockEncoding G_circ gap Q)
      (sweepLabelBlockEncoding_unitary G_circ gap Q)
      (sweepLabelBlockEncoding_zeroBlock G_circ G_mat hG_u hG_impl gap Q)
      solovayKitaevInstance
  let J := peelingLevels ε_eff
  let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / (δ / 2)) / paperLog (m : ℝ))
  let b_runs : ℕ := 2 * k_med + 1
  let P_amp : CostedBatchProtocol (QubitVec (n + 1)) (Fin m → ℝ) B_r :=
    costedMedianAmp k_med P_one (medianPostBitOps m J b_runs)
  let postTied : (Fin m → ℝ) → Fin B_tied → ℝ := fun raw b =>
    ∑ l : Fin m, β_mat b l * (lamH * raw l)
  let P_final : CostedBatchProtocol (QubitVec n) (Fin B_tied → ℝ) B_r :=
    costedPullbackProtocol (revShiftJointDist c hlam) (revShiftFlagIso c P_H)
      (revShiftFlagIso_isometry c P_H) postTied (8 * n + 2) 0 0 0 P_amp
  let W_one_cap : ℝ :=
    retainedStageWorkConst * max 1 solovayKitaevInstance.constC * (8400 : ℝ) ^ solovayKitaevInstance.polyDeg *
      (2 : ℝ) ^ (160 : ℕ) * ((m : ℝ) * (Ξ : ℝ) / ε_eff + (m : ℝ) * ((n + 1 : ℕ) : ℝ) / ε_eff ^ 2) *
      (paperLog (max 2 ((m : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * (Ξ : ℝ) / ε_eff))) ^ (solovayKitaevInstance.polyDeg + 13)
  have hε_inv : ε_eff⁻¹ = 2 * β * L := by dsimp only [ε_eff]; simp
  have hmax1 : max 1 (β * L) = β * L := max_eq_right hsmall.le
  have hmax2 : max 2 (2 * β * L) = 2 * β * L := max_eq_right (by linarith only [hsmall])
  have hLg_eq : paperLog (max 2 ((m : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * (Ξ : ℝ) / ε_eff)) = L_gate := by
    dsimp only [L_gate]; rw [hmax2, div_eq_mul_inv, hε_inv]
  have hbr := gp_b_runs_bound hm hδ0 hδ1
  refine ⟨B_r, b_runs, W_one_cap, P_final, hbr.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Single-run gates cap `≤ Õ(m Ξ β L + m n (β L)²)`
    dsimp only [W_one_cap]; rw [hLg_eq, hmax1]
    exact gp_indexed_sweep_work_cap_le hsmall hε_inv (paperLog_ge_one _)
  · -- Batch size
    rw [hmax1]
    refine hB_r.trans_eq ?_
    rw [div_eq_mul_inv, ← inv_pow, hε_inv]; ring
  · -- Total copies
    intro τ; rw [hmax1]
    obtain ⟨τ₀, hcp, _, _, _, _⟩ := costedPullbackProtocol_resources _ _ _ _ _ _ _ _ P_amp τ
    rw [hcp]
    have hc := costedMedianAmp_copies_real_le k_med P_one (medianPostBitOps m J b_runs) hC_one τ₀
    have hPLm_pos : 0 < paperLog (m : ℝ) := lt_of_lt_of_le zero_lt_one (paperLog_ge_one _)
    have hCeq : (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (m : ℝ)) ^ 5 / ε_eff ^ 2 =
        (4 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (β * L) ^ 2 * (paperLog (m : ℝ)) ^ 5 := by
      rw [div_eq_mul_inv, ← inv_pow, hε_inv]; ring
    rw [hCeq] at hc
    refine hc.trans ?_
    calc (b_runs : ℝ) * ((4 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (β * L) ^ 2 * (paperLog (m : ℝ)) ^ 5)
        ≤ (19 * paperLog ((m : ℝ) / δ) / paperLog (m : ℝ)) *
          ((4 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (β * L) ^ 2 * (paperLog (m : ℝ)) ^ 5) :=
          mul_le_mul_of_nonneg_right hbr.2 (by positivity)
      _ = (76 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (β * L) ^ 2 * (paperLog (m : ℝ)) ^ 4 * paperLog ((m : ℝ) / δ) := by
          field_simp [hPLm_pos.ne']; ring
  · -- Executed Clifford+T gates `≤ b_runs * singleRunGatesCap + N(τ) * (8 n + 2)`
    intro τ
    obtain ⟨τ₀, hcp, hgt, _, _, _⟩ := costedPullbackProtocol_resources _ _ _ _ _ _ _ _ P_amp τ
    rw [hgt, ← hcp, Nat.cast_add, Nat.cast_mul]
    have hg1 : ∀ t : P_one.Transcript, (CostedBatchProtocol.transcriptGates t : ℝ) ≤ W_one_cap := fun t => by
      have hgw : CostedBatchProtocol.transcriptGates t ≤ CostedBatchProtocol.transcriptWork t := by
        unfold CostedBatchProtocol.transcriptWork; omega
      exact (Nat.cast_le.mpr hgw).trans (hW_one t)
    have hg_amp := costedMedianAmp_gates_real_le k_med P_one (medianPostBitOps m J b_runs) hg1 τ₀
    linarith only [hg_amp]
  · -- Peak live qubits
    intro τ
    obtain ⟨τ₀, _, _, _, _, hq⟩ := costedPullbackProtocol_resources _ _ _ _ _ _ _ _ P_amp τ
    rw [hq, Nat.add_zero]
    have hqa := costedMedianAmp_peakQubits_real_le k_med P_one (medianPostBitOps m J b_runs) hQ_one τ₀
    rw [hmax1, hmax2]
    exact hqa.trans (gp_indexed_sweep_qubit_cap_le hε_inv)
  · -- Accuracy `≥ 1 - δ / 2` for EVERY mixed state `ρ`
    intro ρ
    let E_ok : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied,
      |est b - ∑ l : Fin m, β_mat b l * gradDir H ρ (unitaryConjHerm (W (gap l)) (pauliHerm (Q l)))| ≤ ε
    rw [costedPullbackProtocol_event_prob (E := E_ok)]
    let σ := liftFlagState (revShiftFlagState c P_H hlam ρ)
    have hσ : isoMixtureState (revShiftJointDist c hlam) (revShiftFlagIso c P_H)
        (revShiftFlagIso_isometry c P_H) ρ = σ := (liftFlagState_revShiftFlagState_eq_isoMixture c P_H hlam ρ).symm
    rw [hσ]
    have hfail := costedMedianAmp_fail_le_of_tv (ε := ε_eff) (ε' := ε_eff) (δ := δ / 2)
      (by omega) (by positivity) (by linarith only [hδ1]) le_rfl P_one (medianPostBitOps m J b_runs) σ
      (fun l => σ.exp_val (O l)) (idealLaw σ) (htv_fail σ).2
      ((htv_fail σ).1.trans (by
        have hpos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hpos]))
    have hgood := probEvent_compl_of_fail_le _ (fun τ => CostedBatchProtocol.transcriptOut τ)
      (fun l => σ.exp_val (O l)) hfail
    refine hgood.trans (probEvent_mono _ fun τ hτ b => ?_)
    have hexp_eq : ∀ l : Fin m, lamH * σ.exp_val (O l) =
        gradDir H ρ (unitaryConjHerm (W (gap l)) (pauliHerm (Q l))) := fun l => by
      dsimp only [σ, O, H, lamH]
      rw [liftFlagState_exp_val, (direct_reverse_shift_identity h0 c P_H hlam ρ).2.1]
      field_simp [hlam.ne']
    exact gp_indexed_sweep_row_err_le (β_mat b) (CostedBatchProtocol.transcriptOut τ)
      (fun l => σ.exp_val (O l)) (fun l => gradDir H ρ (unitaryConjHerm (W (gap l)) (pauliHerm (Q l))))
      hlam hβ hε (hβ_row b) hexp_eq hτ

/-- **Item 14 Concrete Multi-Gap Nonidentity Check (`item14_nonidentity_multi_gap_check`):**
    Concrete `n = 2, a_w = 0, R = 2, m = 3, gap = ![0, 0, 1]` (two insertions in gap `0`, one in gap `1`),
    nonidentity Clifford+T layers `G_circ 0 = [.H 0, .CNOT 0 1 _]` and `G_circ 1 = [.T 1, .H 1]`,
    Pauli words `Q = ![X₀ Z₁, Y₀ I₁, I₀ Z₁]`, verifying:
    1. `LayerImplementsUnitary (G_circ r) (G_mat r)` for all `r : Fin 2`;
    2. Strictly nonidentity suffix conjugation at gap `1`:
       `W 1 * pauliMat (Q 2) * (W 1)ᴴ ≠ pauliMat (Q 2)` (in fact `(00, 10)` entry is `1 ≠ 0`);
    3. Exact clean-ancilla label-dependent semantics of `singleSweepFlagCircuitWord G_circ gap Q` for all `l : Fin 3`;
    4. Exact executed circuit length bounds `24 ≤ (singleSweepFlagCircuitWord G_circ gap Q).length ≤ 724`
       determined purely by `(G_circ, gap, Q)` with ZERO free `gateCost`/`wt` parameters! -/
theorem item14_nonidentity_multi_gap_check :
    let G_circ : Fin 2 → List (CliffordTGate (2 + 0)) :=
      ![[.H 0, .CNOT 0 1 (by decide)], [.T 1, .H 1]]
    let G_mat : Fin 2 → Matrix (QubitVec 2) (QubitVec 2) ℂ := fun r => evalCliffordTWord (G_circ r)
    let gap : Fin 3 → Fin 2 := ![0, 0, 1]
    let Q : Fin 3 → PauliString 2 :=
      ![![Pauli1.X, Pauli1.Z], ![Pauli1.Y, Pauli1.I], ![Pauli1.I, Pauli1.Z]]
    let W : Fin 2 → Matrix (QubitVec 2) (QubitVec 2) ℂ := fun r => ((List.ofFn G_mat).take r.val).prod
    let len := (singleSweepFlagCircuitWord G_circ gap Q).length
    (∀ r : Fin 2, LayerImplementsUnitary (G_circ r) (G_mat r)) ∧
    W 1 * pauliMat (Q 2) * (W 1)ᴴ ≠ pauliMat (Q 2) ∧
    (∀ (l : Fin 3) (flag : Qubit) (data : QubitVec 2) (x : QubitVec (sweepTotalQubits 3 2 0)),
      evalCliffordTWord (singleSweepFlagCircuitWord G_circ gap Q) x
          (sweepPackClean 3 2 0 (WUP.GeneralTomography.natToQubitVec (Nat.clog 2 3) l.val) flag data) =
        if ∃ (f' : Qubit) (d' : QubitVec 2),
            x = sweepPackClean 3 2 0 (WUP.GeneralTomography.natToQubitVec (Nat.clog 2 3) l.val) f' d' then
          (-(pauli1Mat .Y)) (x (sweepFlagWire 3 2 0)) flag *
            (W (gap l) * pauliMat (Q l) * (W (gap l))ᴴ) (fun q => x (sweepDataEmb 3 2 0 q)) data
        else 0) ∧
    (24 ≤ len ∧ len ≤ 724) := by
  intro G_circ G_mat gap Q W len
  have hG_u : ∀ r : Fin 2, G_mat r ∈ Matrix.unitaryGroup (QubitVec 2) ℂ := fun r =>
    evalCliffordTWord_mem_unitary (G_circ r)
  have hG_impl : ∀ r : Fin 2, LayerImplementsUnitary (G_circ r) (G_mat r) := by
    intro r x y
    have h0 : ∀ j : Fin 0, x ⟨2 + j.val, by omega⟩ = 0 := fun j => Fin.elim0 j
    rw [ite_eq_left h0]
    have h1 : joinDataWork y (0 : QubitVec 0) = y := funext fun q => by
      unfold joinDataWork; simp [q.isLt]
    have h2 : (fun q : Fin 2 => x ⟨q.val, by omega⟩) = x := funext fun q => by congr 1
    rw [h1, h2]
  have hnonid : W 1 * pauliMat (Q 2) * (W 1)ᴴ ≠ pauliMat (Q 2) := by
    intro heq
    let v00 : QubitVec 2 := ![0, 0]
    let v10 : QubitVec 2 := ![1, 0]
    have hent := congrFun₂ heq v00 v10
    have hI_ent : ∀ u v : Qubit, (1 : Matrix Qubit Qubit ℂ) u v = if u = v then 1 else 0 := fun _ _ => Matrix.one_apply
    have hZ_ent : ∀ u v : Qubit, (Qubit.Z : Matrix Qubit Qubit ℂ) u v =
        if u = v then (if u = 0 then 1 else -1) else 0 := by
      intro u v; fin_cases u <;> fin_cases v <;> rfl
    have hhad : ∀ u v : Qubit, hadamard1Mat u v =
        if u = 1 ∧ v = 1 then -((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
      intro u v; fin_cases u <;> fin_cases v <;> simp [hadamard1Mat]
    have hrhs : pauliMat (Q 2) v00 v10 = 0 := by
      simp [pauliMat, Q, v00, v10, Fin.prod_univ_two, pauli1Mat, hI_ent, hZ_ent]
    have hW1 : W 1 = evalCliffordTGate (.H (0 : Fin 2)) * evalCliffordTGate (.CNOT 0 1 (by decide)) := by
      dsimp only [W, G_mat, G_circ]
      simp [List.ofFn_succ, evalCliffordTWord]
    have hrow : ∀ (a : Qubit) (z : QubitVec 2),
        W 1 ![a, 0] z =
          if z = ![0, 0] then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
          else if z = ![1, 1] then (if a = 0 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else -((Real.sqrt 2 : ℝ)⁻¹ : ℂ))
          else 0 := by
      intro a z
      rw [hW1, Matrix.mul_apply]
      have hH : ∀ k : QubitVec 2, evalCliffordTGate (.H (0 : Fin 2)) ![a, 0] k =
          if k 1 = 0 then hadamard1Mat a (k 0) else 0 := fun k => by
        simp only [evalCliffordTGate, liftSingleQubitGate]
        have hiff : (∀ j : Fin 2, j ≠ 0 → (![a, 0] : QubitVec 2) j = k j) ↔ k 1 = 0 := by
          constructor
          · intro h; exact (h 1 (by decide)).symm
          · intro h j hj; fin_cases j
            · exact absurd rfl hj
            · exact h.symm
        by_cases hk1 : k 1 = 0
        · rw [ite_eq_left (hiff.mpr hk1), ite_eq_left hk1]; rfl
        · rw [ite_eq_right (fun h => hk1 (hiff.mp h)), ite_eq_right hk1]
      have hCN : ∀ k : QubitVec 2, evalCliffordTGate (.CNOT (0 : Fin 2) 1 (by decide)) k z =
          if k 0 = z 0 ∧ k 1 = (if z 0 = 1 then 1 - z 1 else z 1) then 1 else 0 := fun k => by
        simp only [evalCliffordTGate, cnotQubitGate]
        have hiff : ((∀ j : Fin 2, j ≠ 1 → k j = z j) ∧ k 1 = if z 0 = 1 then 1 - z 1 else z 1) ↔
            (k 0 = z 0 ∧ k 1 = if z 0 = 1 then 1 - z 1 else z 1) := by
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1 0 (by decide), h2⟩
          · rintro ⟨h1, h2⟩; refine ⟨fun j hj => ?_, h2⟩; fin_cases j
            · exact h1
            · exact absurd rfl hj
        by_cases h : k 0 = z 0 ∧ k 1 = if z 0 = 1 then 1 - z 1 else z 1
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
      simp_rw [hH, hCN, hhad]
      have hcard : ∀ f : QubitVec 2 → ℂ, ∑ k : QubitVec 2, f k =
          f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := fun f => by
        let e : Qubit × Qubit ≃ QubitVec 2 :=
          { toFun := fun p => ![p.1, p.2]
            invFun := fun k => (k 0, k 1)
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun k => funext fun i => by fin_cases i <;> rfl }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        simp [e, Fin.sum_univ_two, add_assoc]
      rw [hcard]
      have hz : z = ![z 0, z 1] := funext fun i => by fin_cases i <;> rfl
      rw [hz]; generalize z 0 = z0; generalize z 1 = z1
      fin_cases a <;> fin_cases z0 <;> fin_cases z1 <;> simp
    have hlhs : (W 1 * pauliMat (Q 2) * (W 1)ᴴ) v00 v10 = 1 := by
      rw [Matrix.mul_apply]
      have hQ20 : Q 2 0 = Pauli1.I := rfl
      have hQ21 : Q 2 1 = Pauli1.Z := rfl
      have hdiag : ∀ k : QubitVec 2, (W 1 * pauliMat (Q 2)) v00 k =
          W 1 v00 k * (if k 1 = 0 then (1 : ℂ) else -1) := fun k => by
        rw [Matrix.mul_apply, Finset.sum_eq_single k]
        · congr 1
          simp only [pauliMat, Matrix.of_apply, Fin.prod_univ_two, hQ20, hQ21, pauli1Mat, hI_ent, hZ_ent, ↓reduceIte, one_mul]
        · intro y _ hyk
          have h0 : pauliMat (Q 2) y k = 0 := by
            simp only [pauliMat, Matrix.of_apply, Fin.prod_univ_two, hQ20, hQ21, pauli1Mat, hI_ent, hZ_ent]
            by_cases h0 : y 0 = k 0
            · have h1 : y 1 ≠ k 1 := fun h1 => hyk (funext fun i => by fin_cases i <;> assumption)
              simp [h1]
            · simp [h0]
          rw [h0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hdiag, Matrix.conjTranspose_apply, v00, v10, hrow]
      have hcard : ∀ f : QubitVec 2 → ℂ, ∑ k : QubitVec 2, f k =
          f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := fun f => by
        let e : Qubit × Qubit ≃ QubitVec 2 :=
          { toFun := fun p => ![p.1, p.2]
            invFun := fun k => (k 0, k 1)
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun k => funext fun i => by fin_cases i <;> rfl }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        simp [e, Fin.sum_univ_two, add_assoc]
      rw [hcard]
      have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
        have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
          exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        rw [← mul_inv, h2]
      have hne01 : (![0, 1] : QubitVec 2) ≠ ![0, 0] := fun h => by
        have := congrFun h 1; simp at this
      have hne01' : (![0, 1] : QubitVec 2) ≠ ![1, 1] := fun h => by
        have := congrFun h 0; simp at this
      have hne10 : (![1, 0] : QubitVec 2) ≠ ![0, 0] := fun h => by
        have := congrFun h 0; simp at this
      have hne10' : (![1, 0] : QubitVec 2) ≠ ![1, 1] := fun h => by
        have := congrFun h 1; simp at this
      have hne11 : (![1, 1] : QubitVec 2) ≠ ![0, 0] := fun h => by
        have := congrFun h 0; simp at this
      have hst : star (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
        rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
      have h00_1 : (![0, 0] : QubitVec 2) 1 = 0 := rfl
      have h11_1 : (![1, 1] : QubitVec 2) 1 = 1 := rfl
      simp only [hne01, hne01', hne10, hne10', hne11, h00_1, h11_1, ↓reduceIte,
        zero_mul, add_zero, one_ne_zero, mul_neg, star_neg, hst]
      ring_nf; rw [pow_two, hsq]; norm_num
    rw [hlhs, hrhs] at hent
    exact one_ne_zero hent
  have hlen := singleSweepFlagCircuitWord_length_bounds G_circ gap Q
  have hs : ∑ r : Fin 2, (G_circ r).length = 4 := by
    simp [Fin.sum_univ_two, G_circ]
  have hwt_exact : ∑ l : Fin 3, (5 * pauliWeight (Q l) + 108 * Nat.clog 2 3 + 12) ≤ 706 := by
    have hc3 : Nat.clog 2 3 = 2 := by decide
    have h0 : pauliWeight (Q 0) ≤ 2 := pauliWeight_le_n (Q 0)
    have h1 : pauliWeight (Q 1) ≤ 1 := by
      unfold pauliWeight pauliSupport
      have hsub : Finset.univ.filter (fun q : Fin 2 => Q 1 q ≠ Pauli1.I) ⊆ {0} := by
        intro q hq; fin_cases q
        · simp
        · simp [Q] at hq
      exact (Finset.card_le_card hsub).trans (by simp)
    have h2 : pauliWeight (Q 2) ≤ 1 := by
      unfold pauliWeight pauliSupport
      have hsub : Finset.univ.filter (fun q : Fin 2 => Q 2 q ≠ Pauli1.I) ⊆ {1} := by
        intro q hq; fin_cases q
        · simp [Q] at hq
        · simp
      exact (Finset.card_le_card hsub).trans (by simp)
    rw [hc3, Fin.sum_univ_three]; omega
  refine ⟨hG_impl, hnonid,
    fun l flag data x => evalCliffordTWord_singleSweepFlagCircuit G_circ G_mat hG_u hG_impl gap Q l flag data x,
    ⟨by dsimp only [len]; omega, by dsimp only [len]; omega⟩⟩

end Item14IndexedSweep

/-! ## Section 2 (Item 15): Random-Path Product-Formula Query & Trial-Copy Theorems -/

section Item15ProductFormulaRandomPaths

/-- Generic 2-stage `probBindSigma` union bound:
    if `Pr[¬ G a] ≤ q₁` and `∀ a, G a → Pr[E ⟨a, b⟩] ≤ q₂`, then `Pr[E ⟨a, b⟩] ≤ q₁ + q₂`. -/
private lemma probBindSigma_fail_le {α : Type} {β : α → Type} [Fintype α] [∀ a, Fintype (β a)]
    (p : ProbDistribution α) (k : ∀ a, ProbDistribution (β a))
    (G : α → Prop) [DecidablePred G]
    (E : (Σ a, β a) → Prop) [DecidablePred E] {q₁ q₂ : ℝ} (hq2 : 0 ≤ q₂)
    (h1 : probEvent p (fun a => ¬ G a) ≤ q₁)
    (h2 : ∀ a, G a → probEvent (k a) (fun b => E ⟨a, b⟩) ≤ q₂) :
    probEvent (probBindSigma p k) E ≤ q₁ + q₂ := by
  have hsplit : probEvent (probBindSigma p k) E =
      ∑ a : α, (p a : ℝ) * probEvent (k a) (fun b => E ⟨a, b⟩) := by
    rw [probEvent_eq_expect, probExpect, probBindSigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [probEvent_eq_expect, probExpect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by
      change ((p a : ℝ) * (k a b : ℝ)) * _ = _; ring
  rw [hsplit]
  have hterm : ∀ a : α, (p a : ℝ) * probEvent (k a) (fun b => E ⟨a, b⟩) ≤
      (p a : ℝ) * (if G a then q₂ else 1) := fun a => by
    refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg p a)
    by_cases hg : G a
    · rw [ite_eq_left hg]; exact h2 a hg
    · rw [ite_eq_right hg]; exact probEvent_le_one (k a) _
  calc ∑ a : α, (p a : ℝ) * probEvent (k a) (fun b => E ⟨a, b⟩)
      ≤ ∑ a : α, (p a : ℝ) * (if G a then q₂ else 1) := Finset.sum_le_sum fun a _ => hterm a
    _ = (∑ a : α, if G a then (p a : ℝ) * q₂ else 0) +
        (∑ a : α, if ¬ G a then (p a : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by by_cases hg : G a <;> simp [hg]
    _ ≤ (∑ a : α, (p a : ℝ)) * q₂ + probEvent p (fun a => ¬ G a) := by
        have h1' : (∑ a : α, if G a then (p a : ℝ) * q₂ else 0) ≤ (∑ a : α, (p a : ℝ)) * q₂ := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases hg : G a
          · simp [hg]
          · simp [hg]; exact mul_nonneg (prob_nonneg p a) hq2
        have h2' : (∑ a : α, if ¬ G a then (p a : ℝ) else 0) = probEvent p (fun a => ¬ G a) := by
          unfold probEvent; rw [Finset.sum_filter]
        linarith
    _ = q₂ + probEvent p (fun a => ¬ G a) := by rw [p.normalized, one_mul]
    _ ≤ q₁ + q₂ := by linarith

/-- Batch-bound weakening for `AdaptiveBatchProtocol` (`B₁ ≤ B₂`), preserving copies and outcome law. -/
def liftBatchBound {d Out : Type} [Fintype d] [DecidableEq d] {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    AdaptiveBatchProtocol d Out B₁ → AdaptiveBatchProtocol d Out B₂
  | .halt out => .halt out
  | .step k hk m hm Λ next => .step k (hk.trans hB) m hm Λ (fun y => liftBatchBound hB (next y))

lemma liftBatchBound_copies {d Out : Type} [Fintype d] [DecidableEq d] {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    ∀ (P : AdaptiveBatchProtocol d Out B₁) (τ : (liftBatchBound hB P).Transcript),
      ∃ τ₀ : P.Transcript, AdaptiveBatchProtocol.transcriptCopies τ = AdaptiveBatchProtocol.transcriptCopies τ₀
  | .halt _, PUnit.unit => ⟨PUnit.unit, rfl⟩
  | .step k _ _ _ _ next, ⟨y, t⟩ =>
      let ⟨t₀, ht⟩ := liftBatchBound_copies hB (next y) t
      ⟨⟨y, t₀⟩, by change k + _ = k + _; rw [ht]⟩

lemma liftBatchBound_event_prob {d Out : Type} [Fintype d] [DecidableEq d] {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    (P : AdaptiveBatchProtocol d Out B₁) (ρ : MState d) (E : Out → Prop) [DecidablePred E] :
    protocolEventProb (liftBatchBound hB P) ρ E = protocolEventProb P ρ E := by
  induction P with
  | halt out => simp [liftBatchBound, protocolEventProb_halt]
  | step k hk m hm Λ next ih =>
      simp only [liftBatchBound, protocolEventProb_step]
      unfold probExpect
      exact Finset.sum_congr rfl fun y _ => congrArg (_ * ·) (ih y)

private lemma gp_prodFormula_log_MKp_le {M y K_p : ℕ} {x δ : ℝ}
    (hM : 2 ≤ M) (hx_ge1 : 1 ≤ x) (hy_pos : (0 : ℝ) < (y : ℝ)) (hy_bd : (y : ℝ) ≤ 6 * x)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hKp1 : 1 ≤ K_p)
    (hKp_eq : K_p = max 1 (Nat.ceil ((18 / (1 / (8 * (y : ℝ))) ^ 2) * Real.log (2 * (M : ℝ) / (δ / 4))))) :
    paperLog (((M * K_p : ℕ) : ℝ) / (δ / 4)) ≤ 25 * paperLog ((M : ℝ) * x / δ) := by
  have hM2R : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  set U := (M : ℝ) * x / δ
  have hU4 : 4 ≤ U := by
    dsimp only [U]; rw [le_div_iff₀ hδ0]; nlinarith only [hM2R, hx_ge1, hδ0, hδ1]
  have hU_ge1 : 1 ≤ U := by linarith only [hU4]
  have hPLU_ge1 : 1 ≤ paperLog U := paperLog_ge_one U
  have hPLU_eq : paperLog U = Real.logb 2 U := paperLog_eq_logb (by linarith only [hU4])
  have hKp_le : (K_p : ℝ) ≤ 331777 * U ^ 3 := by
    have hlog_le : Real.log (2 * (M : ℝ) / (δ / 4)) ≤ 8 * U := by
      have h1 : 2 * (M : ℝ) / (δ / 4) = 8 * ((M : ℝ) / δ) := by field_simp [hδ0.ne']; ring
      have h2 : (M : ℝ) / δ ≤ U := div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hx_ge1) hδ0.le
      have h3 := Real.log_le_sub_one_of_pos (show 0 < 2 * (M : ℝ) / (δ / 4) by positivity)
      linarith only [h1, h2, h3]
    have h18_eq : 18 / (1 / (8 * (y : ℝ))) ^ 2 = 1152 * (y : ℝ) ^ 2 := by field_simp [hy_pos.ne']; ring
    have hy2 : (y : ℝ) ^ 2 ≤ 36 * x ^ 2 := by
      calc (y : ℝ) ^ 2 ≤ (6 * x) ^ 2 := pow_le_pow_left₀ hy_pos.le hy_bd 2
        _ = 36 * x ^ 2 := by ring
    have hx_le_U : x ≤ U := by
      dsimp only [U]; rw [le_div_iff₀ hδ0]; nlinarith only [hM2R, hx_ge1, hδ0, hδ1]
    have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ) / (δ / 4)) :=
      Real.log_nonneg (by rw [one_le_div (by positivity)]; nlinarith only [hM2R, hδ0, hδ1])
    have hterm : (18 / (1 / (8 * (y : ℝ))) ^ 2) * Real.log (2 * (M : ℝ) / (δ / 4)) ≤ 331776 * U ^ 3 := by
      rw [h18_eq]
      have h1 : 1152 * (y : ℝ) ^ 2 ≤ 41472 * U ^ 2 := by
        have hx2 : x ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith only [hx_ge1]) hx_le_U 2
        linarith only [hy2, hx2]
      have hmul := mul_le_mul h1 hlog_le hlog_nn (by positivity)
      linarith only [hmul, show 41472 * U ^ 2 * (8 * U) = 331776 * U ^ 3 by ring]
    have hceil : (Nat.ceil ((18 / (1 / (8 * (y : ℝ))) ^ 2) * Real.log (2 * (M : ℝ) / (δ / 4))) : ℝ) ≤
        331776 * U ^ 3 + 1 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ (18 / (1 / (8 * (y : ℝ))) ^ 2) * Real.log (2 * (M : ℝ) / (δ / 4)) by positivity)
      linarith only [this, hterm]
    have hKp_R : (K_p : ℝ) = max 1 (Nat.ceil ((18 / (1 / (8 * (y : ℝ))) ^ 2) * Real.log (2 * (M : ℝ) / (δ / 4))) : ℝ) := by
      rw [hKp_eq]; push_cast; rfl
    rw [hKp_R]
    have hU3 : 1 ≤ U ^ 3 := one_le_pow₀ hU_ge1
    exact max_le (by linarith only [hU3]) (by linarith only [hceil, hU3])
  have harg : ((M * K_p : ℕ) : ℝ) / (δ / 4) ≤ (2 : ℝ) ^ (21 : ℕ) * U ^ 4 := by
    rw [Nat.cast_mul]
    have h4M : (M : ℝ) / (δ / 4) ≤ 4 * U := by
      have h1 : (M : ℝ) / (δ / 4) = 4 * ((M : ℝ) / δ) := by field_simp [hδ0.ne']
      have h2 : (M : ℝ) / δ ≤ U := div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hx_ge1) hδ0.le
      linarith only [h1, h2]
    have hrew : (M : ℝ) * (K_p : ℝ) / (δ / 4) = ((M : ℝ) / (δ / 4)) * (K_p : ℝ) := by ring
    rw [hrew]
    have hmul := mul_le_mul h4M hKp_le (Nat.cast_nonneg _) (by positivity)
    have hnum : (4 * 331777 : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ) := by norm_num
    have hU4nn : 0 ≤ U ^ 4 := by positivity
    calc _ ≤ (4 * U) * (331777 * U ^ 3) := hmul
      _ = (4 * 331777 : ℝ) * U ^ 4 := by ring
      _ ≤ (2 : ℝ) ^ (21 : ℕ) * U ^ 4 := mul_le_mul_of_nonneg_right hnum hU4nn
  have hlog2 : Real.logb 2 (((M * K_p : ℕ) : ℝ) / (δ / 4)) ≤ 21 + 4 * paperLog U := by
    have hpos : (0 : ℝ) < ((M * K_p : ℕ) : ℝ) / (δ / 4) := by
      have : (0 : ℝ) < ((M * K_p : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
      positivity
    calc Real.logb 2 (((M * K_p : ℕ) : ℝ) / (δ / 4))
        ≤ Real.logb 2 ((2 : ℝ) ^ (21 : ℕ) * U ^ 4) := Real.logb_le_logb_of_le one_lt_two hpos harg
      _ = Real.logb 2 ((2 : ℝ) ^ (21 : ℕ)) + Real.logb 2 (U ^ 4) := Real.logb_mul (by positivity) (by positivity)
      _ = 21 + 4 * paperLog U := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, Real.logb_pow, ← hPLU_eq]; norm_num
  change max 1 (Real.logb 2 (((M * K_p : ℕ) : ℝ) / (δ / 4))) ≤ 25 * paperLog U
  exact max_le (by linarith only [hPLU_ge1]) (by linarith only [hlog2, hPLU_ge1])

/-- **Item 15 Query Headline (`cor_product_formula_random_paths`, `app_extensions.tex:262–321`):**
    100% UNCONDITIONAL (wired directly to `pauliTomoOracle`, ZERO free tomography oracle parameter!).
    1. For EVERY reference state `ψ_ref` and coordinate `j : Fin M`, proves exact `HasDerivAt`
       for `U(θ) = S(θ)^R U_ref` with derivative `deriv ψ_ref j`;
    2. Constructs ONE state-independent `TwoStagePathGradProtocol n (Fin M → ℝ)` BEFORE seeing `ψ_ref`
       that runs Stage 1 QPE calibration, draws `K_p = O(y² log(M / δ))` independent signed paths per
       `j : Fin M` AFTER calibration, runs ONE `pauliTomoOracle` call on all `M * K_p` drawn flagged
       Paulis (preserving commutation rank `≤ 2 d₀`), restores signs and weight `3`, averages over `Fin K_p`,
       and outputs ALL `M` coordinates simultaneously within `ε` with probability `≥ 1 - δ`, using
       `B ≤ 2`, `liveQubits ≤ 2 * (n + 1) + a_H`, and `O(L x³ log(2 + d₀) log(M x / δ))` queries! -/
theorem cor_product_formula_random_paths
    {n M R a_H : ℕ} (hM : 2 ≤ M) (hR : 0 < R)
    (H H₀ : HermitianMat (QubitVec n) ℂ) {lamH T : ℝ} (hlam : 0 < lamH) (hT : 0 < T)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (r : Fin M → ℝ)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ (T / (R : ℝ)) r ℓ ≤ r i)
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ) (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let h := T / (R : ℝ)
    let S₀ := unitaryEvol H₀ h * pauliRotProd Q θ h 0 M
    let hU0 : S₀ ^ R * U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
        (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q θ h 0 M)) R) hU_ref
    let L := lamH * T / ε
    let d₀ : ℕ := (pauliCommMatrix Q).rank / 2
    let V_s : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ := fun s =>
      S₀ ^ (R - 1 - s.val) * unitaryEvol H₀ h
    let hV_s_u : ∀ s : Fin R, V_s s ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun _ =>
      Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
        (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q θ h 0 M)) _) (unitaryEvol_unitary H₀ h)
    let W_of : Fin M → Matrix (QubitVec n) (QubitVec n) ℂ := fun j =>
      pauliRotProd Q θ h (j.val + 1) (M - 1 - j.val)
    let deriv : Ket (QubitVec n) → Fin M → ℝ := fun ψ_ref j =>
      let ψ := unitaryMulKet (S₀ ^ R * U_ref) hU0 ψ_ref
      T * probExpect (finUniformDist R hR) (fun s =>
        gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j)))))
    -- Part 1: Exact `HasDerivAt` for every `ψ_ref` and `j : Fin M`
    (∀ (ψ_ref : Ket (QubitVec n)) (j : Fin M),
      let S : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t =>
        unitaryEvol H₀ h * pauliRotProd Q (Function.update θ j t) h 0 M
      let U : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t => S t ^ R * U_ref
      let hU : ∀ t, U t ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun t =>
        Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
          (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q (Function.update θ j t) h 0 M)) R) hU_ref
      HasDerivAt (fun t : ℝ => (unitaryConjState (U t) (hU t) (MState.pure ψ_ref)).exp_val H)
        (deriv ψ_ref j) (θ j)) ∧
    -- Part 2: ONE unconditional `TwoStagePathGradProtocol n (Fin M → ℝ)` with post-calibration random path draws
    (∃ P_prot : TwoStagePathGradProtocol n (Fin M → ℝ),
      (∀ τ : P_prot.Transcript, P_prot.batchSize τ ≤ 2 ∧ P_prot.liveQubits τ ≤ 2 * (n + 1) + a_H) ∧
      ∀ (ψ_ref : Ket (QubitVec n)),
        let ψ := unitaryMulKet (S₀ ^ R * U_ref) hU0 ψ_ref
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        1 - δ ≤ probEvent (P_prot.runLaw U_H hBE_H.1 (finUniformDist R hR) V_s hV_s_u ψ) (fun τ =>
          (P_prot.totalQueries τ : ℝ) ≤ (300000000000 * (1 + pauliTomoOracle.constC)) * L * x ^ 3 *
            paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * x / δ) ∧
          (∀ j : Fin M, |P_prot.output τ j - deriv ψ_ref j| ≤ ε))) := by
  intro h S₀ hU0 L d₀ V_s hV_s_u W_of deriv
  -- Part 1: Exact `HasDerivAt` directly from `product_formula_deriv`
  have hPart1 : ∀ (ψ_ref : Ket (QubitVec n)) (j : Fin M),
      let S : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t =>
        unitaryEvol H₀ h * pauliRotProd Q (Function.update θ j t) h 0 M
      let U : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t => S t ^ R * U_ref
      let hU : ∀ t, U t ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun t =>
        Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
          (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q (Function.update θ j t) h 0 M)) R) hU_ref
      HasDerivAt (fun t : ℝ => (unitaryConjState (U t) (hU t) (MState.pure ψ_ref)).exp_val H)
        (deriv ψ_ref j) (θ j) := by
    intro ψ_ref j S U hU
    have hpd := product_formula_deriv H H₀ Q θ T hR U_ref hU_ref (MState.pure ψ_ref) j
    refine hpd.congr_deriv ?_
    have hupd : Function.update θ j (θ j) = θ := Function.update_eq_self j θ
    have hρ_eq : unitaryConjState ((unitaryEvol H₀ h *
        pauliRotProd Q (Function.update θ j (θ j)) h 0 M) ^ R * U_ref)
        (Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
          (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q (Function.update θ j (θ j)) h 0 M)) R) hU_ref)
        (MState.pure ψ_ref) = MState.pure (unitaryMulKet (S₀ ^ R * U_ref) hU0 ψ_ref) := by
      rw [← unitaryConjState_pure (S₀ ^ R * U_ref) hU0 ψ_ref]
      congr 1; simp only [S₀, hupd]
    have hVs_eq : ∀ s : Fin R,
        (unitaryEvol H₀ h * pauliRotProd Q (Function.update θ j (θ j)) h 0 M) ^ (R - 1 - s.val) *
          unitaryEvol H₀ h = V_s s := fun s => by simp only [V_s, S₀, hupd]
    have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
    dsimp only [deriv]; congr 1
    unfold probExpect
    refine Finset.sum_congr rfl fun s _ => ?_
    have hunif : (ProbDistribution.uniform (α := Fin R) s : ℝ) = (finUniformDist R hR s : ℝ) := by
      simp [ProbDistribution.uniform, finUniformDist_apply]
    rw [hunif]; congr 1
    simp only [show T / (R : ℝ) = h from rfl, hρ_eq, hVs_eq s, W_of]
  refine ⟨hPart1, ?_⟩
  -- Norm bound on `W_of j Q_j W_of j†`
  have hD_norm : ∀ j : Fin M, ‖(unitaryConjHerm (W_of j) (pauliHerm (Q j))).mat‖ ≤ 1 := fun j =>
    (unitaryConjHerm_norm_le _ (pauliRotProd_unitary Q θ h (j.val + 1) (M - 1 - j.val)) _).trans
      (by rw [pauliHerm_mat]; exact unitary_l2_opNorm_le_one (pauliMat_unitary (Q j)))
  let τ_thr : ℝ := ε / (2 * T)
  have hτ : 0 < τ_thr := by dsimp only [τ_thr]; positivity
  let A : ℝ := lamH / τ_thr
  have hA_eq : A = 2 * L := by dsimp only [A, τ_thr, L]; field_simp [hε.ne', hT.ne']
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  -- Case 1: `A ≤ 1` — zero-query early-return protocol!
  by_cases hA_le : A ≤ 1
  · refine ⟨TwoStagePathGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0),
      fun _ => ⟨Nat.zero_le _, by dsimp [TwoStagePathGradProtocol.liveQubits, TwoStagePathGradProtocol.constZero]; omega⟩,
      fun ψ_ref => ?_⟩
    intro ψ E Δ x
    have hAA := grover_residual_aa_identity H hlam U_H hBE_H ψ
    have hΔ_le_τ : Δ ≤ τ_thr := hAA.2.1.2.2.1.trans ((div_le_one hτ).mp hA_le)
    have hok : ∀ τ : (TwoStagePathGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).Transcript,
        ((TwoStagePathGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).totalQueries τ : ℝ) ≤
          (300000000000 * (1 + pauliTomoOracle.constC)) * L * x ^ 3 *
            paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * x / δ) ∧
        ∀ j : Fin M, |(TwoStagePathGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).output τ j - deriv ψ_ref j| ≤ ε := by
      intro τ
      rw [TwoStagePathGradProtocol.constZero_totalQueries, TwoStagePathGradProtocol.constZero_output, Nat.cast_zero]
      have := pauliTomoOracle.constC_pos
      have := paperLog_pos (2 + (d₀ : ℝ))
      have := paperLog_pos ((M : ℝ) * x / δ)
      have hx1 : 1 ≤ x := le_max_left _ _
      refine ⟨by positivity, fun j => ?_⟩
      rw [zero_sub, abs_neg]
      have hterm : |deriv ψ_ref j| ≤ T * Δ := by
        dsimp only [deriv]; rw [abs_mul, abs_of_pos hT]
        refine mul_le_mul_of_nonneg_left ?_ hT.le
        unfold probExpect
        calc |∑ s : Fin R, (finUniformDist R hR s : ℝ) *
                gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j))))|
            ≤ ∑ s : Fin R, |(finUniformDist R hR s : ℝ) *
                gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j))))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s : Fin R, (finUniformDist R hR s : ℝ) * Δ := by
              refine Finset.sum_le_sum fun s _ => ?_
              rw [abs_mul, abs_of_nonneg (prob_nonneg _ s)]
              exact mul_le_mul_of_nonneg_left
                (gradDir_abs_le_Delta_of_norm_le_one H ψ _ ((unitaryConjHerm_norm_le _ (hV_s_u s) _).trans (hD_norm j)))
                (prob_nonneg _ s)
          _ = Δ := by rw [← Finset.sum_mul, (finUniformDist R hR).normalized, one_mul]
      calc |deriv ψ_ref j| ≤ T * Δ := hterm
        _ ≤ T * τ_thr := mul_le_mul_of_nonneg_left hΔ_le_τ hT.le
        _ = ε / 2 := by dsimp only [τ_thr]; field_simp [hT.ne']
        _ ≤ ε := by linarith
    have h1 : probEvent
          ((TwoStagePathGradProtocol.constZero n (n + 1 + a_H) (fun _ : Fin M => (0 : ℝ))).runLaw
            U_H hBE_H.1 (finUniformDist R hR) V_s hV_s_u ψ)
          (fun τ =>
            ((TwoStagePathGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).totalQueries τ : ℝ) ≤
              (300000000000 * (1 + pauliTomoOracle.constC)) * L * x ^ 3 *
                paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * x / δ) ∧
            ∀ j : Fin M, |(TwoStagePathGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).output τ j - deriv ψ_ref j| ≤ ε) = 1 := by
      unfold probEvent
      rw [Finset.filter_true_of_mem (fun τ _ => hok τ)]
      exact (TwoStagePathGradProtocol.runLaw _ _ _ _ _ _ _).normalized
    rw [h1]; linarith
  -- Case 2: `1 < A` — full post-calibration random-path protocol!
  push Not at hA_le
  let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
  let M_grid := 2 ^ m_bits
  let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
  let CalType := Fin (2 * k_med + 1) → Fin M_grid
  let t_hat : CalType → ℝ := fun runs => max 0 (min (1 / 2) (realMedian (fun i => circTurnDist (runs i))))
  -- Parameters conditioned ONLY on `runs` (state-independent!)
  let r_of : CalType → ℕ := fun runs =>
    if 1 / 4 < A * t_hat runs then Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2) else 0
  let f_of : CalType → ℝ := fun runs =>
    max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio (2 * r_of runs + 1) (t_hat runs)))
  let y_of : CalType → ℕ := fun runs => Nat.ceil (f_of runs / τ_thr)
  let Kp_of : CalType → ℕ := fun runs =>
    if 1 / 4 < A * t_hat runs then
      max 1 (Nat.ceil ((18 / (1 / (8 * (y_of runs : ℝ))) ^ 2) * Real.log (2 * (M : ℝ) / (δ / 4))))
    else 1
  -- Build Stage 2 protocol family purely from `(runs, draws)`
  have hstage2 : ∀ (runs : CalType) (draws : PathDraw M (Kp_of runs)),
      ∃ (B_rd lq_rd : ℕ) (prot_rd : AdaptiveBatchProtocol (QubitVec (n + 1)) (Fin M → ℝ) B_rd),
        B_rd ≤ 2 ∧ lq_rd ≤ 2 * (n + 1) + a_H ∧
        (1 / 4 < A * t_hat runs →
          let y := y_of runs
          let K_p := Kp_of runs
          let η_t := 1 / (24 * (y : ℝ))
          let liftedDrawn : Fin (M * K_p) → PauliString (n + 1) := fun idx =>
            Fin.cons Pauli1.Y (prodFormulaDrawnPaulis Q θ h r draws idx)
          (∀ tr : prot_rd.Transcript,
            (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
              pauliTomoOracle.constC * η_t⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) *
                paperLog (((M * K_p : ℕ) : ℝ) / (δ / 4))) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin M → ℝ) → Prop) [DecidablePred E],
            (∀ raw : Fin (M * K_p) → ℝ,
              (∀ idx : Fin (M * K_p), |raw idx - ρ.exp_val (pauliHerm (liftedDrawn idx))| ≤ η_t) →
              E (fun j => T * f_of runs * max (-1) (min 1
                ((K_p : ℝ)⁻¹ * ∑ q : Fin K_p,
                  3 * prodFormulaPathSign Q θ h r j (draws j q) *
                    (-(raw (finProdFinEquiv (j, q)))))))) →
            1 - δ / 4 ≤ protocolEventProb prot_rd ρ E) ∧
        (A * t_hat runs ≤ 1 / 4 →
          (∀ tr : prot_rd.Transcript, AdaptiveBatchProtocol.transcriptCopies tr = 0) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin M → ℝ) → Prop) [DecidablePred E],
            E (fun _ => 0) → protocolEventProb prot_rd ρ E = 1) := by
    intro runs draws
    by_cases hbig : 1 / 4 < A * t_hat runs
    · have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
      have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
      have hprops0 := (calib_least_odd_props (β := 1) hε hT le_rfl hlam (le_refl (0 : ℝ)) hlam.le
        (by simpa only [A, τ_thr, mul_one] using hA_le) hth_lo hth_hi
        (by simpa only [A, τ_thr, mul_one] using hbig)).1
      have hy_ge1 : 1 ≤ y_of runs := by
        have : 1 ≤ Nat.ceil (max (ε / (2 * 1 * T) / 4) (min (2 * lamH)
            (lamH * calibRatio (2 * Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2) + 1) (t_hat runs))) /
            (ε / (2 * 1 * T))) := hprops0.2.2.2.1
        simpa only [y_of, f_of, r_of, hbig, ↓reduceIte, τ_thr, mul_one] using this
      let y := y_of runs
      let K_p := Kp_of runs
      have hKp1 : 1 ≤ K_p := by dsimp only [K_p, Kp_of]; rw [ite_eq_left hbig]; exact le_max_left 1 _
      have hMKp2 : 2 ≤ M * K_p := by nlinarith
      let η_t : ℝ := 1 / (24 * (y : ℝ))
      have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
      have hη0 : 0 < η_t := by dsimp only [η_t]; positivity
      have hη1 : η_t < 1 := by
        dsimp only [η_t]; rw [div_lt_one (by positivity)]
        have hy1R : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge1
        linarith
      let liftedDrawn : Fin (M * K_p) → PauliString (n + 1) := fun idx =>
        Fin.cons Pauli1.Y (prodFormulaDrawnPaulis Q θ h r draws idx)
      have hrk : (pauliCommMatrix liftedDrawn).rank / 2 ≤ d₀ :=
        Nat.div_le_div_right (prodFormula_drawn_comm_rank_le Q θ h r hr_lo hr_hi hr_prod draws).2
      have hlog_d_le : paperLog (2 + (((pauliCommMatrix liftedDrawn).rank / 2 : ℕ) : ℝ)) ≤
          paperLog (2 + (d₀ : ℝ)) :=
        WUP.Foundations.paperLog_mono (by positivity) (by
          have : (((pauliCommMatrix liftedDrawn).rank / 2 : ℕ) : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hrk
          linarith)
      obtain ⟨B_t, lq_t, rawProt, hNt_bd, hBt_bd, hlq_bd, hacc_t⟩ :=
        pauliTomoOracle.estimate (n + 1) (M * K_p) hMKp2 liftedDrawn η_t (δ / 4) hη0 hη1 (by positivity) (by linarith)
      let postProc : (Fin (M * K_p) → ℝ) → Fin M → ℝ := fun raw j =>
        T * f_of runs * max (-1) (min 1 ((K_p : ℝ)⁻¹ * ∑ q : Fin K_p,
          3 * prodFormulaPathSign Q θ h r j (draws j q) * (-(raw (finProdFinEquiv (j, q))))))
      refine ⟨B_t, lq_t + a_H, extMapProtocolOut postProc rawProt, hBt_bd, by omega, ?_, ?_⟩
      · intro _
        refine ⟨fun tr => ?_, fun ρ E _ hE => ?_⟩
        · obtain ⟨tr₀, htr₀⟩ := extMapProtocolOut_copies postProc rawProt tr
          rw [htr₀]
          refine (hNt_bd tr₀).trans ?_
          have := pauliTomoOracle.constC_pos
          have := (paperLog_pos (((M * K_p : ℕ) : ℝ) / (δ / 4))).le
          gcongr
        · rw [extMapProtocolOut_event_prob]
          exact (hacc_t ρ).trans (probEvent_mono _ fun tr htr => hE _ htr)
      · intro hle; linarith
    · push Not at hbig
      refine ⟨0, n + 1 + a_H, .halt (fun _ => 0), Nat.zero_le _, by omega,
        fun hgt => (not_lt_of_ge hbig hgt).elim, fun _ => ⟨fun tr => by cases tr; rfl,
          fun ρ E _ hE => by rw [protocolEventProb_halt]; simp [hE]⟩⟩
  choose batchOf lqOf protOf hB_of hlq_of hbig_of hsmall_of using hstage2
  let P_prot : TwoStagePathGradProtocol n (Fin M → ℝ) :=
    { m_bits := m_bits
      k_med := k_med
      rOf := r_of
      DrawType := fun runs => PathDraw M (Kp_of runs)
      instFinDraw := fun _ => inferInstance
      instDecDraw := fun _ => inferInstance
      drawDistOf := fun runs => prodFormulaMultiPathDist Q θ h r hr_lo hr_hi hr_prod (Kp_of runs)
      batchOf := batchOf
      liveQubitsOf := lqOf
      protOf := protOf }
  refine ⟨P_prot, fun τ => ⟨hB_of τ.1 τ.2.1, hlq_of τ.1 τ.2.1⟩, fun ψ_ref => ?_⟩
  intro ψ E Δ x
  have hAA := grover_residual_aa_identity H hlam U_H hBE_H ψ
  have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _
  have hΔ_le : Δ ≤ lamH := hAA.2.1.2.2.1
  have ht0 : 0 ≤ Real.arcsin (Δ / lamH) / Real.pi := hAA.2.1.2.2.2.1
  have ht1 : Real.arcsin (Δ / lamH) / Real.pi ≤ 1 / 2 := hAA.2.1.2.2.2.2.1
  have hQPE := grover_qpe_calibration H hlam hA_le hδ0 U_H hBE_H ψ
  let t : ℝ := Real.arcsin (Δ / lamH) / Real.pi
  let QBound : ℝ := (300000000000 * (1 + pauliTomoOracle.constC)) * L * x ^ 3 *
    paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * x / δ)
  have hx_ge1 : 1 ≤ x := le_max_left _ _
  have hM2R : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hQ_cal_dom : (P_prot.calQueries : ℝ) ≤ 1441792 * L * x ^ 3 *
      paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * x / δ) := by
    have hmed_bd := two_mul_clog_ceil_four_div_le hδ0 hδ1
    have hlog_mono : paperLog (1 / δ) ≤ paperLog ((M : ℝ) * x / δ) :=
      WUP.Foundations.paperLog_mono (by positivity) (div_le_div_of_nonneg_right
        (one_le_mul_of_one_le_of_one_le (by linarith) hx_ge1) hδ0.le)
    have hqpe_q := hQPE.2.2
    have hQcal : (P_prot.calQueries : ℝ) ≤ 1441792 * L * paperLog ((M : ℝ) * x / δ) := by
      change (((4 * ((2 * k_med + 1) * (M_grid - 1)) : ℕ) : ℝ)) ≤ _
      rw [Nat.cast_mul, Nat.cast_mul]
      have h1 := hqpe_q; rw [Nat.cast_mul] at h1
      calc (4 : ℝ) * (((2 * k_med + 1 : ℕ) : ℝ) * ((M_grid - 1 : ℕ) : ℝ))
          ≤ 4 * (((2 * k_med + 1 : ℕ) : ℝ) * (16384 * A)) := by linarith
        _ ≤ 4 * ((11 * paperLog ((M : ℝ) * x / δ)) * (16384 * A)) := by
            have : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * paperLog ((M : ℝ) * x / δ) := by linarith
            have : 0 ≤ A := by linarith
            gcongr
        _ = 1441792 * L * paperLog ((M : ℝ) * x / δ) := by rw [hA_eq]; ring
    have hmul1 : 1 ≤ x ^ 3 * paperLog (2 + (d₀ : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx_ge1) (paperLog_ge_one _)
    have hbase : 0 ≤ 1441792 * L * paperLog ((M : ℝ) * x / δ) := by
      have := (paperLog_pos ((M : ℝ) * x / δ)).le; positivity
    calc (P_prot.calQueries : ℝ) ≤ 1441792 * L * paperLog ((M : ℝ) * x / δ) := hQcal
      _ ≤ (1441792 * L * paperLog ((M : ℝ) * x / δ)) * (x ^ 3 * paperLog (2 + (d₀ : ℝ))) :=
          le_mul_of_one_le_right hbase hmul1
      _ = 1441792 * L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * x / δ) := by ring
  let GoodCal : P_prot.CalRuns → Prop := fun runs => |t_hat runs - t| ≤ 1 / (1024 * A)
  let Bad : P_prot.Transcript → Prop := fun τ =>
    ¬ ((P_prot.totalQueries τ : ℝ) ≤ QBound ∧ ∀ j : Fin M, |P_prot.output τ j - deriv ψ_ref j| ≤ ε)
  have hcal_fail : probEvent (qpeCalDist U_H hBE_H.1 P_prot.m_bits P_prot.k_med ψ) (fun runs => ¬ GoodCal runs) ≤ δ / 4 := by
    refine (probEvent_mono _ fun runs hng => ?_).trans hQPE.2.1
    have hgt : 1 / (1024 * A) < |t_hat runs - t| := by dsimp only [GoodCal] at hng; linarith
    exact lt_of_lt_of_le hgt (abs_clip0_half_sub_le ht0 ht1)
  have hcond_fail : ∀ runs : P_prot.CalRuns, GoodCal runs →
      probEvent (probBindSigma (P_prot.drawDistOf runs) fun draws =>
        (P_prot.protOf runs draws).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 (finUniformDist R hR) V_s hV_s_u (P_prot.rOf runs) ψ)))
        (fun p => Bad ⟨runs, p.1, p.2⟩) ≤ δ / 2 := by
    intro runs hgood
    have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
    have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
    by_cases hbig : 1 / 4 < A * t_hat runs
    · have hprops := calib_least_odd_props (β := 1) hε hT le_rfl hlam hΔ0 hΔ_le
        (by simpa only [A, τ_thr, mul_one] using hA_le) hth_lo hth_hi
        (by simpa only [A, τ_thr, mul_one] using hbig)
      rcases hprops.2 (by simpa only [GoodCal, A, τ_thr, mul_one] using hgood) with
        ⟨⟨hΔ_pos, _⟩, hk_bd, hsin_kt, _, ⟨_, hft_err⟩, hy_bd⟩
      have hr_eq : P_prot.rOf runs = Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2) := by
        change r_of runs = _; simp only [r_of, hbig, ↓reduceIte]
      have hy_ge1 : 1 ≤ y_of runs := by
        simpa only [y_of, f_of, r_of, hbig, ↓reduceIte, τ_thr, mul_one] using hprops.1.2.2.2.1
      have hy_bd' : (y_of runs : ℝ) ≤ 6 * x := by
        simpa only [y_of, f_of, r_of, hbig, ↓reduceIte, τ_thr, mul_one, one_mul] using hy_bd
      have hft_nn : 0 ≤ f_of runs := by
        have h1 : τ_thr / 4 ≤ f_of runs := le_max_left _ _; linarith
      have hft_err' : |f_of runs - lamH * calibRatio (2 * P_prot.rOf runs + 1) t| ≤ τ_thr / 16 := by
        rw [hr_eq]; simpa only [f_of, r_of, hbig, ↓reduceIte, τ_thr, mul_one] using hft_err
      have hk_bd' : ((2 * P_prot.rOf runs + 1 : ℕ) : ℝ) ≤ 6 * (L / x) := by
        rw [hr_eq]; simpa only [L, mul_one, one_mul] using hk_bd
      set y := y_of runs
      set K_p := Kp_of runs
      have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
      have hKp1 : 1 ≤ K_p := by dsimp only [K_p, Kp_of]; rw [ite_eq_left hbig]; exact le_max_left 1 _
      have hKp_ge : (18 / (1 / (8 * (y : ℝ))) ^ 2) * Real.log (2 * (M : ℝ) / (δ / 4)) ≤ (K_p : ℝ) := by
        dsimp only [K_p, Kp_of]; rw [ite_eq_left hbig]
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      -- Upper bound `paperLog ((M * K_p) / (δ / 4)) ≤ 25 * paperLog (M * x / δ)`
      have hlog_MKp : paperLog (((M * K_p : ℕ) : ℝ) / (δ / 4)) ≤ 25 * paperLog ((M : ℝ) * x / δ) :=
        gp_prodFormula_log_MKp_le hM hx_ge1 hy_pos hy_bd' hδ0 hδ1 hKp1 (by dsimp only [K_p, Kp_of]; rw [ite_eq_left hbig])
      let ρ_tomo := ampSuffixState U_H hBE_H.1 (finUniformDist R hR) V_s hV_s_u (P_prot.rOf runs) ψ
      -- Deterministic query bound for EVERY `(draws, tr)` when `GoodCal runs`
      have hQ_all : ∀ (draws : PathDraw M K_p) (tr : (P_prot.protOf runs draws).Transcript),
          (P_prot.totalQueries ⟨runs, draws, tr⟩ : ℝ) ≤ QBound := by
        intro draws tr
        have hN_tr := (hbig_of runs draws hbig).1 tr
        let η_t : ℝ := 1 / (24 * (y : ℝ))
        have hη_inv : η_t⁻¹ = 24 * (y : ℝ) := by dsimp only [η_t]; simp
        have hη_le : η_t⁻¹ ≤ 144 * x := by rw [hη_inv]; linarith only [hy_bd']
        have hC0 := pauliTomoOracle.constC_pos.le
        have hlogd0_nn : 0 ≤ paperLog (2 + (d₀ : ℝ)) := (paperLog_pos _).le
        have hlogMKp_nn : 0 ≤ paperLog (((M * K_p : ℕ) : ℝ) / (δ / 4)) := (paperLog_pos _).le
        have hNt' : (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
            pauliTomoOracle.constC * (144 * x) ^ 4 * paperLog (2 + (d₀ : ℝ)) * (25 * paperLog ((M : ℝ) * x / δ)) := by
          have hpow4 : η_t⁻¹ ^ 4 ≤ (144 * x) ^ 4 := pow_le_pow_left₀ (by rw [hη_inv]; positivity) hη_le 4
          exact hN_tr.trans (mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow4 hC0) hlogd0_nn)
            hlog_MKp hlogMKp_nn (by positivity))
        have h4k_bd : ((4 * (2 * P_prot.rOf runs + 1) : ℕ) : ℝ) ≤ 24 * (L / x) := by
          push_cast at hk_bd' ⊢; linarith only [hk_bd']
        have htomo_q : ((4 * (2 * P_prot.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤
            258000000000 * pauliTomoOracle.constC * L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * x / δ) := by
          rw [Nat.cast_mul]
          have h1 := mul_le_mul h4k_bd hNt' (Nat.cast_nonneg _) (by positivity)
          have hsimp : 24 * (L / x) * (pauliTomoOracle.constC * (144 * x) ^ 4 *
                paperLog (2 + (d₀ : ℝ)) * (25 * paperLog ((M : ℝ) * x / δ))) =
              257989017600 * pauliTomoOracle.constC * L * x ^ 3 *
                paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * x / δ) := by
            have hx0 : x ≠ 0 := by linarith
            field_simp [hx0]; ring
          have hcore : 0 ≤ pauliTomoOracle.constC * L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * x / δ) := by
            have := (paperLog_pos ((M : ℝ) * x / δ)).le; positivity
          linarith only [h1, hsimp, hcore]
        change ((P_prot.calQueries + 4 * (2 * P_prot.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤ QBound
        rw [Nat.cast_add]
        have hcore : 0 ≤ L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * x / δ) := by
          have := (paperLog_pos (2 + (d₀ : ℝ))).le
          have := (paperLog_pos ((M : ℝ) * x / δ)).le
          positivity
        dsimp only [QBound]
        have h1 : 1441792 * L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * x / δ) +
            258000000000 * pauliTomoOracle.constC * L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * x / δ) ≤
            300000000000 * (1 + pauliTomoOracle.constC) * L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * x / δ) := by
          nlinarith only [hcore, hC0]
        linarith only [hQ_cal_dom, htomo_q, h1]
      -- Express exact `deriv ψ_ref j` via `ρ_tomo`!
      have hSigma : ∀ D : HermitianMat (QubitVec n) ℂ,
          (lamH * calibRatio (2 * P_prot.rOf runs + 1) t) *
            (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ (P_prot.rOf runs)))).exp_val
              (negYFlagOp D) = gradDir H (MState.pure ψ) D := by
        intro D
        rw [partialTraceAncilla_exp_val, (hAA.2.2 (P_prot.rOf runs) D).2.1 hΔ_pos]
        have hsin_t : Real.sin (Real.pi * t) = Δ / lamH := hAA.2.1.2.2.2.2.2
        have hsin_kt' : 1 / 2 ≤ Real.sin (Real.pi * ((2 * P_prot.rOf runs + 1 : ℕ) : ℝ) * t) := by
          rw [hr_eq]; exact hsin_kt
        have hsin_k_ne : Real.sin (Real.pi * ((2 * P_prot.rOf runs + 1 : ℕ) : ℝ) * t) ≠ 0 := by linarith
        unfold calibRatio; rw [hsin_t]
        change lamH * (Δ / lamH / Real.sin (Real.pi * ((2 * P_prot.rOf runs + 1 : ℕ) : ℝ) * t)) *
          (Real.sin (Real.pi * ((2 * P_prot.rOf runs + 1 : ℕ) : ℝ) * t) / Δ * gradDir H (MState.pure ψ) D) = _
        field_simp [hlam.ne', hΔ_pos.ne', hsin_k_ne]
      have hcommon := grad_common_suffix_identity H (MState.pure ψ)
        (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ (P_prot.rOf runs))))
        (lamH * calibRatio (2 * P_prot.rOf runs + 1) t) T hSigma (finUniformDist R hR) V_s hV_s_u
      have hderiv_eq : ∀ j : Fin M,
          deriv ψ_ref j = T * (lamH * calibRatio (2 * P_prot.rOf runs + 1) t) *
            ρ_tomo.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm (W_of j) (pauliHerm (Q j))))) := fun j => by
        dsimp only [deriv, ρ_tomo, ampSuffixState]
        rw [hcommon (unitaryConjHerm (W_of j) (pauliHerm (Q j))), ← liftFlagState_exp_val]
      -- Stage 2a Hoeffding good-draw event + Stage 2b Pauli tomography failure
      let GoodDraw : PathDraw M K_p → Prop := fun draws => ∀ j : Fin M,
        |((K_p : ℝ)⁻¹ * ∑ q : Fin K_p,
            3 * prodFormulaPathSign Q θ h r j (draws j q) *
              ρ_tomo.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ h r j (draws j q)))))) -
          ρ_tomo.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm (W_of j) (pauliHerm (Q j)))))| ≤ 1 / (8 * (y : ℝ))
      have hdraw_fail : probEvent (P_prot.drawDistOf runs) (fun draws => ¬ GoodDraw draws) ≤ δ / 4 := by
        have hhoeff := prodFormula_path_hoeffding_simultaneous (by omega) hKp1 Q θ h r hr_lo hr_hi hr_prod
          ρ_tomo (η_p := 1 / (8 * (y : ℝ))) (δ_p := δ / 4) (by positivity) (by positivity) hKp_ge
        have hcomp := probEvent_compl (P_prot.drawDistOf runs) GoodDraw
        change probEvent (P_prot.drawDistOf runs) (fun draws => ¬ GoodDraw draws) ≤ δ / 4
        linarith
      refine (probBindSigma_fail_le (P_prot.drawDistOf runs) _ GoodDraw _ (q₂ := δ / 4) (by positivity) hdraw_fail ?_).trans (by linarith)
      intro draws hgd
      let E_ok : (Fin M → ℝ) → Prop := fun est => ∀ j : Fin M, |est j - deriv ψ_ref j| ≤ ε
      have hsucc : 1 - δ / 4 ≤ protocolEventProb (P_prot.protOf runs draws) ρ_tomo E_ok := by
        refine (hbig_of runs draws hbig).2 ρ_tomo E_ok fun raw hraw j => ?_
        rw [hderiv_eq j]
        set m_j : ℝ := ρ_tomo.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm (W_of j) (pauliHerm (Q j)))))
        set emp_j : ℝ := (K_p : ℝ)⁻¹ * ∑ q : Fin K_p,
          3 * prodFormulaPathSign Q θ h r j (draws j q) * (-(raw (finProdFinEquiv (j, q))))
        have hm_le1 : |m_j| ≤ 1 := (exp_val_abs_le_opNorm ρ_tomo _).trans
          (((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans (hD_norm j))
        -- Triangle inequality: `|emp_j - m_j| ≤ 3 * (1 / (24 y)) + 1 / (8 y) = 1 / (4 y)`
        have hemp_err : |emp_j - m_j| ≤ 1 / (4 * (y : ℝ)) := by
          set true_avg : ℝ := (K_p : ℝ)⁻¹ * ∑ q : Fin K_p,
            3 * prodFormulaPathSign Q θ h r j (draws j q) *
              ρ_tomo.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ h r j (draws j q)))))
          have htomo_err : |emp_j - true_avg| ≤ 1 / (8 * (y : ℝ)) := by
            have hdiff : emp_j - true_avg = (K_p : ℝ)⁻¹ * ∑ q : Fin K_p,
                3 * prodFormulaPathSign Q θ h r j (draws j q) *
                  ((-(raw (finProdFinEquiv (j, q)))) -
                    ρ_tomo.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ h r j (draws j q)))))) := by
              dsimp only [emp_j, true_avg]; rw [← mul_sub, ← Finset.sum_sub_distrib]
              congr 1; refine Finset.sum_congr rfl fun q _ => by ring
            rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K_p))]
            have hsum_le : |∑ q : Fin K_p, 3 * prodFormulaPathSign Q θ h r j (draws j q) *
                ((-(raw (finProdFinEquiv (j, q)))) -
                  ρ_tomo.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ h r j (draws j q))))))| ≤
                (K_p : ℝ) * (3 * (1 / (24 * (y : ℝ)))) := by
              calc _ ≤ ∑ q : Fin K_p, |3 * prodFormulaPathSign Q θ h r j (draws j q) *
                      ((-(raw (finProdFinEquiv (j, q)))) -
                        ρ_tomo.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ h r j (draws j q))))))| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _q : Fin K_p, (3 * (1 / (24 * (y : ℝ)))) := by
                    refine Finset.sum_le_sum fun q _ => ?_
                    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
                    have hsg := prodFormulaPathSign_abs_le_one Q θ h r j (draws j q)
                    have hcoord : |-(raw (finProdFinEquiv (j, q))) -
                        ρ_tomo.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ h r j (draws j q)))))| ≤
                        1 / (24 * (y : ℝ)) := by
                      have hneg : ρ_tomo.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ h r j (draws j q))))) =
                          -(ρ_tomo.exp_val (pauliHerm (Fin.cons Pauli1.Y (prodFormulaDrawnPaulis Q θ h r draws (finProdFinEquiv (j, q)))))) := by
                        have hdraw_eq : prodFormulaDrawnPaulis Q θ h r draws (finProdFinEquiv (j, q)) =
                            prodFormulaPathPauli Q θ h r j (draws j q) := by
                          unfold prodFormulaDrawnPaulis
                          have hpair : finProdFinEquiv.symm (finProdFinEquiv (j, q)) = (j, q) :=
                            Equiv.symm_apply_apply _ _
                          rw [hpair]
                        rw [hdraw_eq, liftFlagHerm_negY_pauli, MState.exp_val, MState.exp_val, inner_neg_right]
                      rw [hneg]
                      have hsub : -(raw (finProdFinEquiv (j, q))) -
                          -(ρ_tomo.exp_val (pauliHerm (Fin.cons Pauli1.Y (prodFormulaDrawnPaulis Q θ h r draws (finProdFinEquiv (j, q)))))) =
                          -(raw (finProdFinEquiv (j, q)) -
                            ρ_tomo.exp_val (pauliHerm (Fin.cons Pauli1.Y (prodFormulaDrawnPaulis Q θ h r draws (finProdFinEquiv (j, q)))))) := by ring
                      rw [hsub, abs_neg]; exact hraw (finProdFinEquiv (j, q))
                    have h3sg : 3 * |prodFormulaPathSign Q θ h r j (draws j q)| ≤ 3 := by linarith
                    exact mul_le_mul h3sg hcoord (abs_nonneg _) (by norm_num)
                _ = (K_p : ℝ) * (3 * (1 / (24 * (y : ℝ)))) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hKp_ne : (K_p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            calc (K_p : ℝ)⁻¹ * |∑ q : Fin K_p, _|
                ≤ (K_p : ℝ)⁻¹ * ((K_p : ℝ) * (3 * (1 / (24 * (y : ℝ))))) :=
                  mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg K_p))
              _ = 1 / (8 * (y : ℝ)) := by field_simp [hKp_ne, hy_pos.ne']; ring
          have htri := abs_sub_le emp_j true_avg m_j
          have hgd_j : |true_avg - m_j| ≤ 1 / (8 * (y : ℝ)) := hgd j
          have hsum14 : 1 / (8 * (y : ℝ)) + 1 / (8 * (y : ℝ)) = 1 / (4 * (y : ℝ)) := by field_simp [hy_pos.ne']; ring
          linarith
        have hclip : |max (-1) (min 1 emp_j) - m_j| ≤ 1 / (4 * (y : ℝ)) :=
          (abs_clip_sub_le hm_le1).trans hemp_err
        have hft_η : f_of runs * (1 / (4 * (y : ℝ))) ≤ τ_thr / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have hft_le_yt : f_of runs ≤ (y : ℝ) * τ_thr := (div_le_iff₀ hτ).mp (Nat.le_ceil _)
          linarith
        have hsplit : T * f_of runs * max (-1) (min 1 emp_j) -
            T * (lamH * calibRatio (2 * P_prot.rOf runs + 1) t) * m_j =
            T * (f_of runs * (max (-1) (min 1 emp_j) - m_j) +
              (f_of runs - lamH * calibRatio (2 * P_prot.rOf runs + 1) t) * m_j) := by ring
        rw [hsplit, abs_mul, abs_of_pos hT]
        have hinner : |f_of runs * (max (-1) (min 1 emp_j) - m_j) +
            (f_of runs - lamH * calibRatio (2 * P_prot.rOf runs + 1) t) * m_j| ≤ (5 / 16 : ℝ) * τ_thr := by
          calc _ ≤ |f_of runs * (max (-1) (min 1 emp_j) - m_j)| +
                |(f_of runs - lamH * calibRatio (2 * P_prot.rOf runs + 1) t) * m_j| := abs_add_le _ _
            _ = f_of runs * |max (-1) (min 1 emp_j) - m_j| +
                |f_of runs - lamH * calibRatio (2 * P_prot.rOf runs + 1) t| * |m_j| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hft_nn]
            _ ≤ f_of runs * (1 / (4 * (y : ℝ))) + (τ_thr / 16) * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left hclip hft_nn)
                  (mul_le_mul hft_err' hm_le1 (abs_nonneg _) (by positivity))
            _ ≤ (5 / 16 : ℝ) * τ_thr := by linarith
        calc T * |f_of runs * (max (-1) (min 1 emp_j) - m_j) +
                (f_of runs - lamH * calibRatio (2 * P_prot.rOf runs + 1) t) * m_j|
            ≤ T * ((5 / 16 : ℝ) * τ_thr) := mul_le_mul_of_nonneg_left hinner hT.le
          _ = (5 / 32 : ℝ) * ε := by dsimp only [τ_thr]; field_simp [hT.ne']; ring
          _ ≤ ε := by linarith
      have hsucc' : 1 - δ / 4 ≤ probEvent ((P_prot.protOf runs draws).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply ρ_tomo)) (fun tr => ¬ Bad ⟨runs, draws, tr⟩) :=
        hsucc.trans (probEvent_mono _ fun tr htr => by rw [not_not]; exact ⟨hQ_all draws tr, htr⟩)
      have hcomp := probEvent_compl ((P_prot.protOf runs draws).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply ρ_tomo)) (fun tr => Bad ⟨runs, draws, tr⟩)
      linarith
    · push Not at hbig
      have hcal := (calibration_ratio_deriv_bound hτ hlam le_rfl (by linarith only [hτ]) hA_le hΔ0 hΔ_le hgood).1 hbig
      have hΔ_lt_τ : Δ < τ_thr := lt_of_le_of_lt hcal.1 hcal.2
      refine (probBindSigma_fail_le (P_prot.drawDistOf runs) _ (fun _ => True) _ (q₁ := 0) (q₂ := 0) le_rfl
        (by unfold probEvent; simp) ?_).trans (by linarith)
      intro draws _
      rcases hsmall_of runs draws hbig with ⟨hcp0, hout0⟩
      have hQ_all : ∀ tr : (P_prot.protOf runs draws).Transcript,
          (P_prot.totalQueries ⟨runs, draws, tr⟩ : ℝ) ≤ QBound := fun tr => by
        change ((P_prot.calQueries + 4 * (2 * P_prot.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤ QBound
        rw [hcp0 tr, mul_zero, add_zero]
        have hC0 := pauliTomoOracle.constC_pos.le
        have hcore : 0 ≤ L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * x / δ) := by
          have := (paperLog_pos (2 + (d₀ : ℝ))).le
          have := (paperLog_pos ((M : ℝ) * x / δ)).le
          positivity
        dsimp only [QBound]
        nlinarith only [hQ_cal_dom, hcore, hC0]
      have hok0 : ∀ j : Fin M, |(0 : ℝ) - deriv ψ_ref j| ≤ ε := fun j => by
        rw [zero_sub, abs_neg]
        have hterm : |deriv ψ_ref j| ≤ T * Δ := by
          dsimp only [deriv]; rw [abs_mul, abs_of_pos hT]
          refine mul_le_mul_of_nonneg_left ?_ hT.le
          unfold probExpect
          calc |∑ s : Fin R, (finUniformDist R hR s : ℝ) *
                  gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j))))|
              ≤ ∑ s : Fin R, |(finUniformDist R hR s : ℝ) *
                  gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j))))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ s : Fin R, (finUniformDist R hR s : ℝ) * Δ := by
                refine Finset.sum_le_sum fun s _ => ?_
                rw [abs_mul, abs_of_nonneg (prob_nonneg _ s)]
                exact mul_le_mul_of_nonneg_left
                  (gradDir_abs_le_Delta_of_norm_le_one H ψ _ ((unitaryConjHerm_norm_le _ (hV_s_u s) _).trans (hD_norm j)))
                  (prob_nonneg _ s)
            _ = Δ := by rw [← Finset.sum_mul, (finUniformDist R hR).normalized, one_mul]
        calc |deriv ψ_ref j| ≤ T * Δ := hterm
          _ ≤ T * τ_thr := mul_le_mul_of_nonneg_left hΔ_lt_τ.le hT.le
          _ = ε / 2 := by dsimp only [τ_thr]; field_simp [hT.ne']
          _ ≤ ε := by linarith
      have hsucc1 : protocolEventProb (P_prot.protOf runs draws)
          (ampSuffixState U_H hBE_H.1 (finUniformDist R hR) V_s hV_s_u (P_prot.rOf runs) ψ)
          (fun est => ∀ j : Fin M, |est j - deriv ψ_ref j| ≤ ε) = 1 :=
        hout0 _ _ hok0
      have hsucc' : 1 ≤ probEvent ((P_prot.protOf runs draws).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 (finUniformDist R hR) V_s hV_s_u (P_prot.rOf runs) ψ)))
            (fun tr => ¬ Bad ⟨runs, draws, tr⟩) :=
        hsucc1.symm.le.trans (probEvent_mono _ fun tr htr => by rw [not_not]; exact ⟨hQ_all tr, htr⟩)
      have hcomp := probEvent_compl ((P_prot.protOf runs draws).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 (finUniformDist R hR) V_s hV_s_u (P_prot.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, draws, tr⟩)
      linarith
  have htot_fail : probEvent (P_prot.runLaw U_H hBE_H.1 (finUniformDist R hR) V_s hV_s_u ψ) Bad ≤ δ := by
    unfold TwoStagePathGradProtocol.runLaw
    exact (probBindSigma_fail_le _ _ GoodCal Bad (q₂ := δ / 2) (by positivity) hcal_fail hcond_fail).trans (by linarith)
  have hcomp := probEvent_compl (P_prot.runLaw U_H hBE_H.1 (finUniformDist R hR) V_s hV_s_u ψ) Bad
  have hgood_eq : probEvent (P_prot.runLaw U_H hBE_H.1 (finUniformDist R hR) V_s hV_s_u ψ) (fun τ =>
        (P_prot.totalQueries τ : ℝ) ≤ QBound ∧ ∀ j : Fin M, |P_prot.output τ j - deriv ψ_ref j| ≤ ε) =
      probEvent (P_prot.runLaw U_H hBE_H.1 (finUniformDist R hR) V_s hV_s_u ψ) (fun τ => ¬ Bad τ) :=
    le_antisymm
      (probEvent_mono _ fun τ h => not_not.mpr h)
      (probEvent_mono _ fun τ h => not_not.mp h)
  rw [hgood_eq]; linarith

/-- **Item 15 Single-Product Trial-Copy Variant (`cor_product_formula_single_trial_copies`,
    `app_extensions.tex:323–330`):**
    100% UNCONDITIONAL (uses `pauliTomoOracle`, ZERO free tomography oracle!).
    For a single product (`R = T = 1, H₀ = 0`) and ANY mixed trial state `ρ : MState (QubitVec n)`:
    1. Proves exact `HasDerivAt` for `U(t) = pauliRotProd Q (Function.update θ j t) 1 0 M` on ANY mixed `ρ`;
    2. Constructs ONE state-independent `RandDrawBatchProtocol (QubitVec n) (Fin B_tied → ℝ) 2`
       drawing `K_p = O((β L)² log(M / δ))` independent signed paths per `j : Fin M`, running ONE
       `pullbackProtocol` of `pauliTomoOracle` through `revShiftFlagIso` (`B ≤ 2`), using
       `O((β L)⁴ log(2 + d₀) log(M β L / δ))` trial copies in pairs, and achieving simultaneous `≤ ε`
       error on ALL `B_tied` tied outputs with probability `≥ 1 - δ` for EVERY mixed `ρ`! -/
theorem cor_product_formula_single_trial_copies
    {n M T_H B_tied : ℕ} (hM : 2 ≤ M)
    (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|)
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (r : Fin M → ℝ)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ 1 r ℓ ≤ r i)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let H : HermitianMat (QubitVec n) ℂ := h0 • 1 + ∑ l : Fin T_H, c l • pauliHerm (P_H l)
    let lamH : ℝ := ∑ l : Fin T_H, |c l|
    let L : ℝ := lamH / ε
    let d₀ : ℕ := (pauliCommMatrix Q).rank / 2
    let W_of : Fin M → Matrix (QubitVec n) (QubitVec n) ℂ := fun j =>
      pauliRotProd Q θ 1 (j.val + 1) (M - 1 - j.val)
    -- Part 1: Exact `HasDerivAt` for single-product `U(t) = ∏ e^{-i θ_ℓ Q_ℓ / 2}` on ANY mixed `ρ_ref`
    (∀ (ρ_ref : MState (QubitVec n)) (j : Fin M),
      let U : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t => pauliRotProd Q (Function.update θ j t) 1 0 M
      let hU : ∀ t, U t ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun _ => pauliRotProd_unitary _ _ _ _ _
      let ρ := unitaryConjState (pauliRotProd Q θ 1 0 M) (pauliRotProd_unitary Q θ 1 0 M) ρ_ref
      HasDerivAt (fun t : ℝ => (unitaryConjState (U t) (hU t) ρ_ref).exp_val H)
        (gradDir H ρ (unitaryConjHerm (W_of j) (pauliHerm (Q j)))) (θ j)) ∧
    -- Part 2: Pair-query (`B = 2`) trial-copy protocol on ANY mixed trial state `ρ`
    (∃ P_prot : RandDrawBatchProtocol (QubitVec n) (Fin B_tied → ℝ) 2,
      (∀ τ : P_prot.Transcript,
        (P_prot.transcriptCopies τ : ℝ) ≤
          (32000 * pauliTomoOracle.constC) * (max 1 (β * L)) ^ 4 *
            paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * max 1 (β * L) / δ)) ∧
      ∀ (ρ : MState (QubitVec n)),
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * gradDir H ρ (unitaryConjHerm (W_of j) (pauliHerm (Q j)))
        1 - δ ≤ probEvent (P_prot.runLaw ρ) (fun τ =>
          ∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε)) := by
  intro H lamH L d₀ W_of
  have hPart1 : ∀ (ρ_ref : MState (QubitVec n)) (j : Fin M),
      let U : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t => pauliRotProd Q (Function.update θ j t) 1 0 M
      let hU : ∀ t, U t ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun _ => pauliRotProd_unitary _ _ _ _ _
      let ρ := unitaryConjState (pauliRotProd Q θ 1 0 M) (pauliRotProd_unitary Q θ 1 0 M) ρ_ref
      HasDerivAt (fun t : ℝ => (unitaryConjState (U t) (hU t) ρ_ref).exp_val H)
        (gradDir H ρ (unitaryConjHerm (W_of j) (pauliHerm (Q j)))) (θ j) := by
    intro ρ_ref j U hU ρ
    have h0evol : unitaryEvol (0 : HermitianMat (QubitVec n) ℂ) 1 = 1 := by
      unfold unitaryEvol; simp [HermitianMat.mat_zero]
    have hpd := product_formula_deriv H 0 Q θ 1 (by omega : 0 < 1) 1 (Submonoid.one_mem _) ρ_ref j
    have hfun : (fun t : ℝ => (unitaryConjState
        ((unitaryEvol (0 : HermitianMat (QubitVec n) ℂ) (1 / ((1 : ℕ) : ℝ)) *
          pauliRotProd Q (Function.update θ j t) (1 / ((1 : ℕ) : ℝ)) 0 M) ^ 1 * 1)
          (Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
            (unitaryEvol_unitary _ _) (pauliRotProd_unitary _ _ _ _ _)) 1) (Submonoid.one_mem _)) ρ_ref).exp_val H) =
        (fun t : ℝ => (unitaryConjState (U t) (hU t) ρ_ref).exp_val H) := by
      funext t; congr 2
      simp only [Nat.cast_one, div_one, pow_one, Matrix.mul_one, h0evol, Matrix.one_mul, U]
    dsimp only at hpd
    rw [hfun] at hpd
    refine hpd.congr_deriv ?_
    have hupd : Function.update θ j (θ j) = θ := Function.update_eq_self j θ
    have hρ_eq : unitaryConjState
        ((unitaryEvol (0 : HermitianMat (QubitVec n) ℂ) (1 / ((1 : ℕ) : ℝ)) *
          pauliRotProd Q (Function.update θ j (θ j)) (1 / ((1 : ℕ) : ℝ)) 0 M) ^ 1 * 1)
          (Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
            (unitaryEvol_unitary _ _) (pauliRotProd_unitary _ _ _ _ _)) 1) (Submonoid.one_mem _)) ρ_ref = ρ := by
      apply MState.ext_m
      simp only [unitaryConjState_m, Nat.cast_one, div_one, pow_one, Matrix.mul_one, h0evol, Matrix.one_mul, hupd, ρ]
    unfold probExpect
    have : Nonempty (Fin 1) := ⟨0⟩
    rw [Fin.sum_univ_one]
    have hu : (ProbDistribution.uniform (α := Fin 1) 0 : ℝ) = 1 := by simp [ProbDistribution.uniform]
    rw [hu, one_mul, one_mul, hρ_eq]
    have hV0 : (unitaryEvol (0 : HermitianMat (QubitVec n) ℂ) (1 / ((1 : ℕ) : ℝ)) *
        pauliRotProd Q (Function.update θ j (θ j)) (1 / ((1 : ℕ) : ℝ)) 0 M) ^ (1 - 1 - (0 : Fin 1).val) *
        unitaryEvol (0 : HermitianMat (QubitVec n) ℂ) (1 / ((1 : ℕ) : ℝ)) = 1 := by
      simp [h0evol]
    dsimp only
    rw [hV0]
    have hconj1 : ∀ A : HermitianMat (QubitVec n) ℂ, unitaryConjHerm 1 A = A := fun A => by
      apply Subtype.ext; simp [unitaryConjHerm_mat]
    rw [hconj1]; simp only [Nat.cast_one, div_one, W_of]
  refine ⟨hPart1, ?_⟩
  have hW_u : ∀ j : Fin M, W_of j ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun j =>
    pauliRotProd_unitary Q θ 1 (j.val + 1) (M - 1 - j.val)
  -- Case 1: `β * L ≤ 1` — zero-copy early return
  by_cases hsmall : β * L ≤ 1
  · let P0 : RandDrawBatchProtocol (QubitVec n) (Fin B_tied → ℝ) 2 :=
      { DrawType := Unit, instFinDraw := inferInstance, instDecDraw := inferInstance,
        drawDist := ProbDistribution.constant (), protOf := fun _ => .halt (fun _ => 0) }
    refine ⟨P0, fun τ => ?_, fun ρ => ?_⟩
    · rcases τ with ⟨_, ⟨⟩⟩
      rw [show P0.transcriptCopies ⟨(), PUnit.unit⟩ = 0 from rfl, Nat.cast_zero]
      have := pauliTomoOracle.constC_pos
      have := paperLog_pos (2 + (d₀ : ℝ))
      have := paperLog_pos ((M : ℝ) * max 1 (β * L) / δ)
      have : (0 : ℝ) ≤ max 1 (β * L) := le_trans zero_le_one (le_max_left _ _)
      positivity
    · intro target
      have hok : ∀ b : Fin B_tied, |(0 : ℝ) - target b| ≤ ε := fun b => by
        rw [zero_sub, abs_neg]
        calc |target b|
            ≤ ∑ j : Fin M, |β_mat b j * gradDir H ρ (unitaryConjHerm (W_of j) (pauliHerm (Q j)))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin M, |β_mat b j| * lamH := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (gradDir_abs_le_lamH h0 c P_H hlam ρ _
                ((unitaryConjHerm_norm_le _ (hW_u j) _).trans
                  (by rw [pauliHerm_mat]; exact unitary_l2_opNorm_le_one (pauliMat_unitary (Q j))))) (abs_nonneg _)
          _ = (∑ j : Fin M, |β_mat b j|) * lamH := by rw [← Finset.sum_mul]
          _ ≤ β * lamH := mul_le_mul_of_nonneg_right (hβ_row b) hlam.le
          _ = (β * L) * ε := by dsimp only [L]; field_simp [hε.ne']
          _ ≤ ε := by nlinarith
      have h1 : probEvent (P0.runLaw ρ) (fun τ => ∀ b : Fin B_tied, |P0.output τ b - target b| ≤ ε) = 1 := by
        unfold probEvent
        rw [Finset.filter_true_of_mem (fun τ _ => by rcases τ with ⟨_, ⟨⟩⟩; exact hok)]
        exact (P0.runLaw ρ).normalized
      rw [h1]; linarith
  -- Case 2: `1 < β * L`
  push Not at hsmall
  have hmax1 : max 1 (β * L) = β * L := max_eq_right hsmall.le
  let η_p : ℝ := 1 / (2 * β * L)
  let η_t : ℝ := 1 / (6 * β * L)
  have hηp0 : 0 < η_p := by dsimp only [η_p, L]; positivity
  have hηt0 : 0 < η_t := by dsimp only [η_t, L]; positivity
  have hηt1 : η_t < 1 := by dsimp only [η_t]; rw [div_lt_one (by linarith)]; linarith
  let K_p : ℕ := max 1 (Nat.ceil ((18 / η_p ^ 2) * Real.log (2 * (M : ℝ) / (δ / 2))))
  have hKp1 : 1 ≤ K_p := le_max_left 1 _
  have hMKp2 : 2 ≤ M * K_p := by nlinarith
  have hKp_ge : (18 / η_p ^ 2) * Real.log (2 * (M : ℝ) / (δ / 2)) ≤ (K_p : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  -- Log factor bound `paperLog ((M * K_p) / (δ / 2)) ≤ 24 * paperLog (M * β * L / δ)`
  have hlog_MKp : paperLog (((M * K_p : ℕ) : ℝ) / (δ / 2)) ≤ 24 * paperLog ((M : ℝ) * (β * L) / δ) := by
    set U := (M : ℝ) * (β * L) / δ
    have hM2R : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hU4 : 4 ≤ U := by dsimp only [U]; rw [le_div_iff₀ hδ0]; nlinarith
    have hU1 : 1 ≤ U := by linarith
    have hPLU1 : 1 ≤ paperLog U := paperLog_ge_one U
    have hPLU_eq : paperLog U = Real.logb 2 U := paperLog_eq_logb (by linarith)
    have hKp_le : (K_p : ℝ) ≤ 289 * U ^ 3 := by
      have hlog_le : Real.log (2 * (M : ℝ) / (δ / 2)) ≤ 4 * U := by
        have h1 : 2 * (M : ℝ) / (δ / 2) = 4 * ((M : ℝ) / δ) := by field_simp [hδ0.ne']; ring
        have h2 : (M : ℝ) / δ ≤ U := div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hsmall.le) hδ0.le
        have h3 := Real.log_le_sub_one_of_pos (show 0 < 2 * (M : ℝ) / (δ / 2) by positivity)
        linarith
      have h18_eq : 18 / η_p ^ 2 = 72 * (β * L) ^ 2 := by dsimp only [η_p]; field_simp [show β * L ≠ 0 by linarith]; ring
      have hβL_le_U : β * L ≤ U := by dsimp only [U]; rw [le_div_iff₀ hδ0]; nlinarith
      have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ) / (δ / 2)) :=
        Real.log_nonneg (by rw [one_le_div (by positivity)]; nlinarith)
      have hterm : (18 / η_p ^ 2) * Real.log (2 * (M : ℝ) / (δ / 2)) ≤ 288 * U ^ 3 := by
        rw [h18_eq]
        have h1 : 72 * (β * L) ^ 2 ≤ 72 * U ^ 2 := by
          have := pow_le_pow_left₀ (by linarith) hβL_le_U 2; linarith
        have hmul := mul_le_mul h1 hlog_le hlog_nn (by positivity)
        linarith [show 72 * U ^ 2 * (4 * U) = 288 * U ^ 3 by ring]
      have hceil : (Nat.ceil ((18 / η_p ^ 2) * Real.log (2 * (M : ℝ) / (δ / 2))) : ℝ) ≤ 288 * U ^ 3 + 1 := by
        have := Nat.ceil_lt_add_one (show 0 ≤ (18 / η_p ^ 2) * Real.log (2 * (M : ℝ) / (δ / 2)) by positivity)
        linarith
      have hKp_eq : (K_p : ℝ) = max 1 (Nat.ceil ((18 / η_p ^ 2) * Real.log (2 * (M : ℝ) / (δ / 2))) : ℝ) := by
        dsimp only [K_p]; push_cast; rfl
      rw [hKp_eq]; have hU3 : 1 ≤ U ^ 3 := one_le_pow₀ hU1; exact max_le (by linarith) (by linarith)
    have harg : ((M * K_p : ℕ) : ℝ) / (δ / 2) ≤ (2 : ℝ) ^ (10 : ℕ) * U ^ 4 := by
      rw [Nat.cast_mul]
      have h2M : (M : ℝ) / (δ / 2) ≤ 2 * U := by
        have h1 : (M : ℝ) / (δ / 2) = 2 * ((M : ℝ) / δ) := by field_simp [hδ0.ne']
        have h2 : (M : ℝ) / δ ≤ U := div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hsmall.le) hδ0.le
        linarith
      have hrew : (M : ℝ) * (K_p : ℝ) / (δ / 2) = ((M : ℝ) / (δ / 2)) * (K_p : ℝ) := by ring
      rw [hrew]
      have hmul := mul_le_mul h2M hKp_le (Nat.cast_nonneg _) (by positivity)
      have hnum : (2 * 289 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
      calc _ ≤ (2 * U) * (289 * U ^ 3) := hmul
        _ = (2 * 289 : ℝ) * U ^ 4 := by ring
        _ ≤ (2 : ℝ) ^ (10 : ℕ) * U ^ 4 := mul_le_mul_of_nonneg_right hnum (by positivity)
    have hlog2 : Real.logb 2 (((M * K_p : ℕ) : ℝ) / (δ / 2)) ≤ 10 + 4 * paperLog U := by
      have hpos : (0 : ℝ) < ((M * K_p : ℕ) : ℝ) / (δ / 2) := by
        have : (0 : ℝ) < ((M * K_p : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith); positivity
      calc Real.logb 2 _ ≤ Real.logb 2 ((2 : ℝ) ^ (10 : ℕ) * U ^ 4) := Real.logb_le_logb_of_le one_lt_two hpos harg
        _ = Real.logb 2 ((2 : ℝ) ^ (10 : ℕ)) + Real.logb 2 (U ^ 4) := Real.logb_mul (by positivity) (by positivity)
        _ = 10 + 4 * paperLog U := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, Real.logb_pow, ← hPLU_eq]; norm_num
    change max 1 (Real.logb 2 (((M * K_p : ℕ) : ℝ) / (δ / 2))) ≤ 24 * paperLog U
    exact max_le (by linarith) (by linarith)
  -- For each realization `draws : PathDraw M K_p`, construct ONE pulled-back pair protocol (`B = 2`)
  have hper_draw : ∀ draws : PathDraw M K_p,
      ∃ prot_d : AdaptiveBatchProtocol (QubitVec n) (Fin B_tied → ℝ) 2,
        (∀ tr : prot_d.Transcript,
          (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
            (32000 * pauliTomoOracle.constC) * (β * L) ^ 4 *
              paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * (β * L) / δ)) ∧
        ∀ (ρ : MState (QubitVec n)) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
          (let σ := liftFlagState (revShiftFlagState c P_H hlam ρ)
           let liftedDrawn : Fin (M * K_p) → PauliString (n + 1) := fun idx =>
             Fin.cons Pauli1.Y (prodFormulaDrawnPaulis Q θ 1 r draws idx)
           ∀ raw : Fin (M * K_p) → ℝ,
             (∀ idx : Fin (M * K_p), |raw idx - σ.exp_val (pauliHerm (liftedDrawn idx))| ≤ η_t) →
             E (fun b => ∑ j : Fin M, β_mat b j * (lamH * ((K_p : ℝ)⁻¹ * ∑ q : Fin K_p,
               3 * prodFormulaPathSign Q θ 1 r j (draws j q) * (-(raw (finProdFinEquiv (j, q)))))))) →
          1 - δ / 2 ≤ protocolEventProb prot_d ρ E := by
    intro draws
    let liftedDrawn : Fin (M * K_p) → PauliString (n + 1) := fun idx =>
      Fin.cons Pauli1.Y (prodFormulaDrawnPaulis Q θ 1 r draws idx)
    have hrk : (pauliCommMatrix liftedDrawn).rank / 2 ≤ d₀ :=
      Nat.div_le_div_right (prodFormula_drawn_comm_rank_le Q θ 1 r hr_lo hr_hi hr_prod draws).2
    have hlog_d_le : paperLog (2 + (((pauliCommMatrix liftedDrawn).rank / 2 : ℕ) : ℝ)) ≤
        paperLog (2 + (d₀ : ℝ)) :=
      WUP.Foundations.paperLog_mono (by positivity) (by
        have : (((pauliCommMatrix liftedDrawn).rank / 2 : ℕ) : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hrk
        linarith)
    obtain ⟨B_t, _, rawProt, hNt_bd, hBt_bd, _, hacc_t⟩ :=
      pauliTomoOracle.estimate (n + 1) (M * K_p) hMKp2 liftedDrawn η_t (δ / 2) hηt0 hηt1 (by positivity) (by linarith)
    let postTied : (Fin (M * K_p) → ℝ) → Fin B_tied → ℝ := fun raw b =>
      ∑ j : Fin M, β_mat b j * (lamH * ((K_p : ℝ)⁻¹ * ∑ q : Fin K_p,
        3 * prodFormulaPathSign Q θ 1 r j (draws j q) * (-(raw (finProdFinEquiv (j, q))))))
    let pb := liftBatchBound hBt_bd
      (pullbackProtocol (revShiftJointDist c hlam) (revShiftFlagIso c P_H)
        (revShiftFlagIso_isometry c P_H) postTied rawProt)
    refine ⟨pb, fun tr => ?_, fun ρ E _ hE => ?_⟩
    · obtain ⟨tr1, htr1⟩ := liftBatchBound_copies hBt_bd _ tr
      obtain ⟨tr0, htr0⟩ := pullbackProtocol_copies _ _ _ _ rawProt tr1
      rw [htr1, htr0]
      have hηinv : η_t⁻¹ = 6 * (β * L) := by dsimp only [η_t]; field_simp
      have hC0 := pauliTomoOracle.constC_pos.le
      have hlogd0_nn : 0 ≤ paperLog (2 + (d₀ : ℝ)) := (paperLog_pos _).le
      have hlogMKp_nn : 0 ≤ paperLog (((M * K_p : ℕ) : ℝ) / (δ / 2)) := (paperLog_pos _).le
      have hstep := (hNt_bd tr0).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hlog_d_le (by positivity))
        hlog_MKp hlogMKp_nn (by positivity))
      rw [hηinv] at hstep
      have hnum : (6 ^ 4 * 24 : ℝ) ≤ 32000 := by norm_num
      have hcore : 0 ≤ pauliTomoOracle.constC * (β * L) ^ 4 *
          paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * (β * L) / δ) := by
        have := (paperLog_pos (2 + (d₀ : ℝ))).le
        have := (paperLog_pos ((M : ℝ) * (β * L) / δ)).le
        positivity
      calc (AdaptiveBatchProtocol.transcriptCopies tr0 : ℝ)
          ≤ pauliTomoOracle.constC * (6 * (β * L)) ^ 4 * paperLog (2 + (d₀ : ℝ)) *
              (24 * paperLog ((M : ℝ) * (β * L) / δ)) := hstep
        _ = (6 ^ 4 * 24 : ℝ) * (pauliTomoOracle.constC * (β * L) ^ 4 *
              paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * (β * L) / δ)) := by ring
        _ ≤ 32000 * (pauliTomoOracle.constC * (β * L) ^ 4 *
              paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * (β * L) / δ)) :=
            mul_le_mul_of_nonneg_right hnum hcore
        _ = (32000 * pauliTomoOracle.constC) * (β * L) ^ 4 *
              paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * (β * L) / δ) := by ring
    · dsimp only [pb]
      rw [liftBatchBound_event_prob, pullbackProtocol_event_prob,
        ← liftFlagState_revShiftFlagState_eq_isoMixture c P_H hlam ρ]
      exact (hacc_t _).trans (probEvent_mono _ fun tr htr => hE _ htr)
  choose protOf hcpOf haccOf using hper_draw
  let P_prot : RandDrawBatchProtocol (QubitVec n) (Fin B_tied → ℝ) 2 :=
    { DrawType := PathDraw M K_p, instFinDraw := inferInstance, instDecDraw := inferInstance,
      drawDist := prodFormulaMultiPathDist Q θ 1 r hr_lo hr_hi hr_prod K_p,
      protOf := protOf }
  refine ⟨P_prot, fun τ => by rw [hmax1]; exact hcpOf τ.1 τ.2, fun ρ => ?_⟩
  intro target
  let σ := liftFlagState (revShiftFlagState c P_H hlam ρ)
  let GoodDraw : PathDraw M K_p → Prop := fun draws => ∀ j : Fin M,
    |((K_p : ℝ)⁻¹ * ∑ q : Fin K_p,
        3 * prodFormulaPathSign Q θ 1 r j (draws j q) *
          σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ 1 r j (draws j q)))))) -
      σ.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm (W_of j) (pauliHerm (Q j)))))| ≤ η_p
  have hdraw_fail : probEvent P_prot.drawDist (fun draws => ¬ GoodDraw draws) ≤ δ / 2 := by
    have hhoeff := prodFormula_path_hoeffding_simultaneous (by omega) hKp1 Q θ 1 r hr_lo hr_hi hr_prod
      σ hηp0 (by positivity) hKp_ge
    have hcomp := probEvent_compl P_prot.drawDist GoodDraw
    linarith
  let Bad : P_prot.Transcript → Prop := fun τ => ¬ ∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε
  have hfail : probEvent (P_prot.runLaw ρ) Bad ≤ δ := by
    unfold RandDrawBatchProtocol.runLaw
    refine (probBindSigma_fail_le P_prot.drawDist _ GoodDraw Bad (q₂ := δ / 2) (by positivity) hdraw_fail ?_).trans (by linarith)
    intro draws hgd
    let E_ok : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε
    have hsucc : 1 - δ / 2 ≤ protocolEventProb (protOf draws) ρ E_ok := by
      refine haccOf draws ρ E_ok fun raw hraw b => ?_
      have hcoord_err : ∀ j : Fin M,
          |((K_p : ℝ)⁻¹ * ∑ q : Fin K_p,
              3 * prodFormulaPathSign Q θ 1 r j (draws j q) * (-(raw (finProdFinEquiv (j, q))))) -
            σ.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm (W_of j) (pauliHerm (Q j)))))| ≤ 1 / (β * L) := by
        intro j
        set emp_j := (K_p : ℝ)⁻¹ * ∑ q : Fin K_p,
          3 * prodFormulaPathSign Q θ 1 r j (draws j q) * (-(raw (finProdFinEquiv (j, q))))
        set true_avg := (K_p : ℝ)⁻¹ * ∑ q : Fin K_p,
          3 * prodFormulaPathSign Q θ 1 r j (draws j q) *
            σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ 1 r j (draws j q)))))
        have htomo_err : |emp_j - true_avg| ≤ 3 * η_t := by
          have hdiff : emp_j - true_avg = (K_p : ℝ)⁻¹ * ∑ q : Fin K_p,
              3 * prodFormulaPathSign Q θ 1 r j (draws j q) *
                ((-(raw (finProdFinEquiv (j, q)))) -
                  σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ 1 r j (draws j q)))))) := by
            dsimp only [emp_j, true_avg]; rw [← mul_sub, ← Finset.sum_sub_distrib]
            congr 1; refine Finset.sum_congr rfl fun q _ => by ring
          rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K_p))]
          have hsum_le : |∑ q : Fin K_p, 3 * prodFormulaPathSign Q θ 1 r j (draws j q) *
              ((-(raw (finProdFinEquiv (j, q)))) -
                σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ 1 r j (draws j q))))))| ≤
              (K_p : ℝ) * (3 * η_t) := by
            calc _ ≤ ∑ q : Fin K_p, |3 * prodFormulaPathSign Q θ 1 r j (draws j q) *
                    ((-(raw (finProdFinEquiv (j, q)))) -
                      σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ 1 r j (draws j q))))))| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _q : Fin K_p, (3 * η_t) := by
                  refine Finset.sum_le_sum fun q _ => ?_
                  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
                  have hsg := prodFormulaPathSign_abs_le_one Q θ 1 r j (draws j q)
                  have hcoord : |-(raw (finProdFinEquiv (j, q))) -
                      σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ 1 r j (draws j q)))))| ≤ η_t := by
                    have hneg : σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ 1 r j (draws j q))))) =
                        -(σ.exp_val (pauliHerm (Fin.cons Pauli1.Y (prodFormulaDrawnPaulis Q θ 1 r draws (finProdFinEquiv (j, q)))))) := by
                      have hdq : prodFormulaDrawnPaulis Q θ 1 r draws (finProdFinEquiv (j, q)) =
                          prodFormulaPathPauli Q θ 1 r j (draws j q) := by
                        unfold prodFormulaDrawnPaulis
                        have hpair : finProdFinEquiv.symm (finProdFinEquiv (j, q)) = (j, q) :=
                          Equiv.symm_apply_apply _ _
                        rw [hpair]
                      rw [hdq, liftFlagHerm_negY_pauli, MState.exp_val, MState.exp_val, inner_neg_right]
                    rw [hneg]
                    have hsub : -(raw (finProdFinEquiv (j, q))) -
                        -(σ.exp_val (pauliHerm (Fin.cons Pauli1.Y (prodFormulaDrawnPaulis Q θ 1 r draws (finProdFinEquiv (j, q)))))) =
                        -(raw (finProdFinEquiv (j, q)) -
                          σ.exp_val (pauliHerm (Fin.cons Pauli1.Y (prodFormulaDrawnPaulis Q θ 1 r draws (finProdFinEquiv (j, q)))))) := by ring
                    rw [hsub, abs_neg]; exact hraw (finProdFinEquiv (j, q))
                  exact mul_le_mul (by linarith) hcoord (abs_nonneg _) (by norm_num)
              _ = (K_p : ℝ) * (3 * η_t) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hKp_ne : (K_p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          calc (K_p : ℝ)⁻¹ * |∑ q : Fin K_p, _| ≤ (K_p : ℝ)⁻¹ * ((K_p : ℝ) * (3 * η_t)) :=
                mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg K_p))
            _ = 3 * η_t := by field_simp [hKp_ne]
        have htri := abs_sub_le emp_j true_avg (σ.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm (W_of j) (pauliHerm (Q j))))))
        have h3t : 3 * η_t + η_p = 1 / (β * L) := by
          dsimp only [η_t, η_p]; field_simp [show β * L ≠ 0 by linarith]; ring
        have hgd_j : |true_avg - σ.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm (W_of j) (pauliHerm (Q j)))))| ≤ η_p := hgd j
        linarith
      have hgrad_eq : ∀ j : Fin M, lamH * σ.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm (W_of j) (pauliHerm (Q j))))) =
          gradDir H ρ (unitaryConjHerm (W_of j) (pauliHerm (Q j))) := fun j => by
        dsimp only [σ, H, lamH]; rw [liftFlagState_exp_val, (direct_reverse_shift_identity h0 c P_H hlam ρ).2.1]
        field_simp [hlam.ne']
      have hdiff : (∑ j : Fin M, β_mat b j * (lamH * ((K_p : ℝ)⁻¹ * ∑ q : Fin K_p,
            3 * prodFormulaPathSign Q θ 1 r j (draws j q) * (-(raw (finProdFinEquiv (j, q))))))) - target b =
          ∑ j : Fin M, β_mat b j * (lamH * (((K_p : ℝ)⁻¹ * ∑ q : Fin K_p,
            3 * prodFormulaPathSign Q θ 1 r j (draws j q) * (-(raw (finProdFinEquiv (j, q))))) -
              σ.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm (W_of j) (pauliHerm (Q j))))))) := by
        dsimp only [target]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [← hgrad_eq j]; ring
      rw [hdiff]
      calc |∑ j : Fin M, β_mat b j * (lamH * _)|
          ≤ ∑ j : Fin M, |β_mat b j * (lamH * _)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin M, |β_mat b j| * (lamH * (1 / (β * L))) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul, abs_of_pos hlam]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcoord_err j) hlam.le) (abs_nonneg _)
        _ = (∑ j : Fin M, |β_mat b j|) * (lamH * (1 / (β * L))) := by rw [← Finset.sum_mul]
        _ ≤ β * (lamH * (1 / (β * L))) := mul_le_mul_of_nonneg_right (hβ_row b) (by positivity)
        _ = ε := by
            dsimp only [L]
            have hβ0 : β ≠ 0 := by linarith
            have hlam_ne : lamH ≠ 0 := hlam.ne'
            field_simp [hβ0, hlam_ne, hε.ne']
    have hsucc' : 1 - δ / 2 ≤ probEvent ((protOf draws).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun tr => ¬ Bad ⟨draws, tr⟩) := hsucc.trans (probEvent_mono _ fun tr htr => not_not.mpr htr)
    have hcomp := probEvent_compl ((protOf draws).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun tr => Bad ⟨draws, tr⟩)
    linarith
  have hcomp := probEvent_compl (P_prot.runLaw ρ) Bad
  have hgood_eq : probEvent (P_prot.runLaw ρ) (fun τ => ∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε) =
      probEvent (P_prot.runLaw ρ) (fun τ => ¬ Bad τ) :=
    le_antisymm (probEvent_mono _ fun τ h => not_not.mpr h) (probEvent_mono _ fun τ h => not_not.mp h)
  rw [hgood_eq]; linarith

/-- **Item 15 Untied Single-Product Trial-Copy Corollary (`cor_product_formula_single_trial_copies_untied`):**
    Immediate untied (`Fin M → ℝ`, `β = 1`, `β_mat = id`) specialization of
    `cor_product_formula_single_trial_copies` achieving `O(L⁴ log(2 + d₀) log(M L / δ))` trial copies
    in pairs on ANY mixed trial state `ρ`! -/
theorem cor_product_formula_single_trial_copies_untied
    {n M T_H : ℕ} (hM : 2 ≤ M)
    (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|)
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (r : Fin M → ℝ)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ 1 r ℓ ≤ r i)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let H : HermitianMat (QubitVec n) ℂ := h0 • 1 + ∑ l : Fin T_H, c l • pauliHerm (P_H l)
    let lamH : ℝ := ∑ l : Fin T_H, |c l|
    let L : ℝ := lamH / ε
    let d₀ : ℕ := (pauliCommMatrix Q).rank / 2
    let W_of : Fin M → Matrix (QubitVec n) (QubitVec n) ℂ := fun j =>
      pauliRotProd Q θ 1 (j.val + 1) (M - 1 - j.val)
    ∃ P_prot : RandDrawBatchProtocol (QubitVec n) (Fin M → ℝ) 2,
      (∀ τ : P_prot.Transcript,
        (P_prot.transcriptCopies τ : ℝ) ≤
          (32000 * pauliTomoOracle.constC) * (max 1 L) ^ 4 *
            paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) * max 1 L / δ)) ∧
      ∀ (ρ : MState (QubitVec n)),
        1 - δ ≤ probEvent (P_prot.runLaw ρ) (fun τ =>
          ∀ j : Fin M, |P_prot.output τ j - gradDir H ρ (unitaryConjHerm (W_of j) (pauliHerm (Q j)))| ≤ ε) := by
  intro H lamH L d₀ W_of
  let β_id : Fin M → Fin M → ℝ := fun b j => if b = j then 1 else 0
  have hβ_row : ∀ b : Fin M, ∑ j : Fin M, |β_id b j| ≤ 1 := fun b => by
    rw [Finset.sum_eq_single b (fun j _ hj => by simp [β_id, Ne.symm hj])
      (fun h => absurd (Finset.mem_univ b) h)]
    simp [β_id]
  obtain ⟨_, P_prot, hcp, hacc⟩ := cor_product_formula_single_trial_copies hM h0 c P_H hlam Q θ r
    hr_lo hr_hi hr_prod β_id le_rfl hβ_row hε hδ0 hδ1
  refine ⟨P_prot, fun τ => by simpa only [one_mul] using hcp τ, fun ρ => ?_⟩
  refine (hacc ρ).trans (probEvent_mono _ fun τ hτ j => ?_)
  have hj := hτ j
  have hsum : ∑ k : Fin M, β_id j k * gradDir H ρ (unitaryConjHerm (W_of k) (pauliHerm (Q k))) =
      gradDir H ρ (unitaryConjHerm (W_of j) (pauliHerm (Q j))) := by
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [β_id, Ne.symm hk])
      (fun h => absurd (Finset.mem_univ j) h)]
    simp [β_id]
  dsimp only [H, W_of] at hsum ⊢
  dsimp only at hj
  rwa [hsum] at hj

/-- **Item 15 Concrete Counterexample & `M = 2` Instantiation (`item15_fixed_repeat_insufficient_and_M_coords`):**
    Concrete 1-qubit, `M = 2` product formula `Q = ![X, Z]`, `θ = ![0, π / 6]`, `H = Z`,
    `U_ref = (pauliRotProd Q θ 1 0 2)ᴴ`, `ψ_ref = |+⟩` (so `ψ = |+⟩`), proving:
    1. Path `b = ![false]` gives `X` with directional derivative `0`, while path `b = ![true]` gives `Y`
       with directional derivative `-1`;
    2. Exact product-formula derivative for `j = 0` is `-1 / 2`;
    3. Any fixed single-path repeat (either `X`-branch mean `0`, or `Y`-branch mean `-1` or `±3 * (-1)`)
       errs from `-1 / 2` by at least `1 / 2 > 1 / 4` (strictly failing `ε = 1 / 4`);
    4. Instantiates `cor_product_formula_random_paths` with `M = 2` (`Fin 2 → ℝ`) on this exact system! -/
theorem item15_fixed_repeat_insufficient_and_M_coords :
    let Q : Fin 2 → PauliString 1 := ![fun _ => Pauli1.X, fun _ => Pauli1.Z]
    let θ : Fin 2 → ℝ := ![0, Real.pi / 6]
    let r : Fin 2 → ℝ := ![Real.exp 1, Real.exp 1]
    let H : HermitianMat (QubitVec 1) ℂ := pauliHerm (fun _ => Pauli1.Z)
    let ψ_plus : Ket (QubitVec 1) :=
      ⟨fun _ => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ), by
        have hsq : ((Real.sqrt 2 : ℝ)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
        have hcard : Fintype.card (QubitVec 1) = 2 := by simp [QubitVec]
        change ∑ _ : QubitVec 1, ‖((Real.sqrt 2 : ℝ)⁻¹ : ℂ)‖ ^ 2 = 1
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← Complex.ofReal_inv,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hsq]; norm_num⟩
    let W0 := pauliRotProd Q θ 1 1 1
    -- (1) Exact path Paulis & directional derivatives for the two branches at `j = 0`
    (pauliPathEval Q θ 1 r 0 1 (by omega) (fun _ => false)).pauli = (fun _ => Pauli1.X) ∧
    (pauliPathEval Q θ 1 r 0 1 (by omega) (fun _ => true)).pauli = (fun _ => Pauli1.Y) ∧
    gradDir H (MState.pure ψ_plus) (pauliHerm (fun _ => Pauli1.X)) = 0 ∧
    gradDir H (MState.pure ψ_plus) (pauliHerm (fun _ => Pauli1.Y)) = -1 ∧
    -- (2) Exact derivative for `j = 0` is `-1 / 2`, so fixed single-path repeats fail `ε = 1 / 4`
    gradDir H (MState.pure ψ_plus) (unitaryConjHerm W0 (pauliHerm (Q 0))) = -(1 / 2) ∧
    (1 / 4 : ℝ) < |(0 : ℝ) - (-(1 / 2))| ∧
    (1 / 4 : ℝ) < |(-1 : ℝ) - (-(1 / 2))| ∧
    (1 / 4 : ℝ) < |(-3 : ℝ) - (-(1 / 2))| ∧
    -- (3) Unconditional `cor_product_formula_random_paths` instantiation returning `Fin 2 → ℝ`
    (∃ P_prot : TwoStagePathGradProtocol 1 (Fin 2 → ℝ),
      ∀ τ : P_prot.Transcript, P_prot.batchSize τ ≤ 2 ∧ P_prot.liveQubits τ ≤ 4) := by
  intro Q θ r H ψ_plus W0
  let U_ref : Matrix (QubitVec 1) (QubitVec 1) ℂ := (pauliRotProd Q θ 1 0 2)ᴴ
  have h1_symp : pauliSymplectic (fun _ : Fin 1 => Pauli1.Z) (fun _ => Pauli1.X) = 1 := by
    simp [pauliSymplectic, pauli1Symplectic, pauli1X, pauli1Z]
  have hp0 : (pauliPathEval Q θ 1 r 0 1 (by omega) (fun _ => false)).pauli = (fun _ => Pauli1.X) := by
    simp [pauliPathEval, pauliPathStep, Q, h1_symp]
  have hp1 : (pauliPathEval Q θ 1 r 0 1 (by omega) (fun _ => true)).pauli = (fun _ => Pauli1.Y) := by
    have hzx : pauliMul (fun _ : Fin 1 => Pauli1.Z) (fun _ : Fin 1 => Pauli1.X) = (fun _ => Pauli1.Y) := by
      funext i; fin_cases i; rfl
    simp [pauliPathEval, pauliPathStep, Q, h1_symp, hzx]
  have hsq2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_inv, h2]
  have hst2 : star (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hsum1 : ∀ f : QubitVec 1 → ℂ, ∑ x : QubitVec 1, f x = f (fun _ => 0) + f (fun _ => 1) := fun f => by
    let e : Qubit ≃ QubitVec 1 :=
      { toFun := fun b _ => b, invFun := fun x => x 0,
        left_inv := fun _ => rfl, right_inv := fun x => funext fun i => by fin_cases i; rfl }
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]; rfl
  have hexp_plus : ∀ p : Pauli1,
      (MState.pure ψ_plus).exp_val (pauliHerm (fun _ : Fin 1 => p)) =
        match p with | .I => 1 | .X => 1 | .Y => 0 | .Z => 0 := by
    intro p
    rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M, pauliHerm_mat]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, MState.pure_apply, pauliMat_apply, Fin.prod_univ_one]
    simp_rw [hsum1]
    have hvec : ∀ x : QubitVec 1, ψ_plus x = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := fun _ => rfl
    simp only [hvec]
    cases p <;> simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z] <;>
      ring_nf <;> rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> norm_num
  have hgX : gradDir H (MState.pure ψ_plus) (pauliHerm (fun _ => Pauli1.X)) = 0 := by
    change (MState.pure ψ_plus).exp_val (hermCommutator (pauliHerm (fun _ => Pauli1.X)) H) = 0
    have hcomm : hermCommutator (pauliHerm (fun _ => Pauli1.X)) H = pauliHerm (fun _ => Pauli1.Y) := by
      apply Subtype.ext
      change (hermCommutator (pauliHerm (fun _ => Pauli1.X)) H).mat = (pauliHerm (fun _ => Pauli1.Y)).mat
      ext x y
      simp only [hermCommutator_mat, pauliHerm_mat, H, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.mul_apply, hsum1, pauliMat_apply, Fin.prod_univ_one, smul_eq_mul]
      have hx : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
      have hy : y = fun _ => y 0 := funext fun i => by fin_cases i; rfl
      rw [hx, hy]; generalize x 0 = a; generalize y 0 = b
      fin_cases a <;> fin_cases b <;> simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z] <;> ring
    rw [hcomm, hexp_plus .Y]
  have hgY : gradDir H (MState.pure ψ_plus) (pauliHerm (fun _ => Pauli1.Y)) = -1 := by
    change (MState.pure ψ_plus).exp_val (hermCommutator (pauliHerm (fun _ => Pauli1.Y)) H) = -1
    have hcomm : hermCommutator (pauliHerm (fun _ => Pauli1.Y)) H = -(pauliHerm (fun _ => Pauli1.X)) := by
      apply Subtype.ext
      change (hermCommutator (pauliHerm (fun _ => Pauli1.Y)) H).mat = (-(pauliHerm (fun _ => Pauli1.X))).mat
      ext x y
      simp only [hermCommutator_mat, pauliHerm_mat, HermitianMat.mat_neg, H, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, hsum1, pauliMat_apply, Fin.prod_univ_one, smul_eq_mul]
      have hx : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
      have hy : y = fun _ => y 0 := funext fun i => by fin_cases i; rfl
      rw [hx, hy]; generalize x 0 = a; generalize y 0 = b
      fin_cases a <;> fin_cases b <;> simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z] <;> ring_nf <;> simp [Complex.I_sq]
    rw [hcomm, MState.exp_val, inner_neg_right]
    change -((MState.pure ψ_plus).exp_val (pauliHerm (fun _ => Pauli1.X))) = -1
    rw [hexp_plus .X]
  -- Exact rotated observable `W0 X W0† = cos(π/6) X + sin(π/6) Y`
  have hW0_conj : unitaryConjHerm W0 (pauliHerm (Q 0)) =
      (Real.cos (Real.pi / 6)) • pauliHerm (fun _ => Pauli1.X) +
      (Real.sin (Real.pi / 6)) • pauliHerm (fun _ => Pauli1.Y) := by
    have hW0_eq : W0 = unitaryEvol (pauliHerm (fun _ => Pauli1.Z)) ((Real.pi / 6) / 2) := by
      dsimp only [W0, pauliRotProd, pauliRotGate, Q, θ]
      simp
    have hZsq : (pauliHerm (fun _ : Fin 1 => Pauli1.Z)).mat * (pauliHerm (fun _ : Fin 1 => Pauli1.Z)).mat = 1 := by
      rw [pauliHerm_mat]; exact pauliMat_sq_one _
    have heul := unitaryEvol_involutory (pauliHerm (fun _ : Fin 1 => Pauli1.Z)) hZsq ((Real.pi / 6) / 2)
    have hcos_sq : Real.cos (Real.pi / 6 / 2) ^ 2 - Real.sin (Real.pi / 6 / 2) ^ 2 = Real.cos (Real.pi / 6) := by
      have := Real.cos_two_mul (Real.pi / 6 / 2)
      have hsc := Real.sin_sq_add_cos_sq (Real.pi / 6 / 2)
      rw [show 2 * (Real.pi / 6 / 2) = Real.pi / 6 by ring] at this; linarith
    have hsin2 : 2 * Real.sin (Real.pi / 6 / 2) * Real.cos (Real.pi / 6 / 2) = Real.sin (Real.pi / 6) := by
      have := Real.sin_two_mul (Real.pi / 6 / 2)
      rw [show 2 * (Real.pi / 6 / 2) = Real.pi / 6 by ring] at this
      exact this.symm
    have hZX : pauliMat (fun _ : Fin 1 => Pauli1.Z) * pauliMat (fun _ : Fin 1 => Pauli1.X) =
        Complex.I • pauliMat (fun _ : Fin 1 => Pauli1.Y) := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.smul_apply, hsum1, pauliMat_apply, Fin.prod_univ_one, smul_eq_mul]
      have hx : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
      have hy : y = fun _ => y 0 := funext fun i => by fin_cases i; rfl
      rw [hx, hy]; generalize x 0 = a; generalize y 0 = b
      fin_cases a <;> fin_cases b <;> simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z]
    have hXZ : pauliMat (fun _ : Fin 1 => Pauli1.X) * pauliMat (fun _ : Fin 1 => Pauli1.Z) =
        (-Complex.I) • pauliMat (fun _ : Fin 1 => Pauli1.Y) := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.smul_apply, hsum1, pauliMat_apply, Fin.prod_univ_one, smul_eq_mul]
      have hx : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
      have hy : y = fun _ => y 0 := funext fun i => by fin_cases i; rfl
      rw [hx, hy]; generalize x 0 = a; generalize y 0 = b
      fin_cases a <;> fin_cases b <;> simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z]
    have hYZ : pauliMat (fun _ : Fin 1 => Pauli1.Y) * pauliMat (fun _ : Fin 1 => Pauli1.Z) =
        Complex.I • pauliMat (fun _ : Fin 1 => Pauli1.X) := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.smul_apply, hsum1, pauliMat_apply, Fin.prod_univ_one, smul_eq_mul]
      have hx : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
      have hy : y = fun _ => y 0 := funext fun i => by fin_cases i; rfl
      rw [hx, hy]; generalize x 0 = a; generalize y 0 = b
      fin_cases a <;> fin_cases b <;> simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z]
    have hZh : (pauliMat (fun _ : Fin 1 => Pauli1.Z))ᴴ = pauliMat (fun _ : Fin 1 => Pauli1.Z) := by
      simpa [pauliHerm_mat] using (pauliHerm (fun _ : Fin 1 => Pauli1.Z)).H.eq
    have hst_re : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => by rw [Complex.star_def, Complex.conj_ofReal]
    have hst_I : star Complex.I = -Complex.I := by simp
    have hcsC : ((Real.cos (Real.pi / 6 / 2) : ℂ) ^ 2 - (Real.sin (Real.pi / 6 / 2) : ℂ) ^ 2) =
        (Real.cos (Real.pi / 6) : ℂ) := by exact_mod_cast hcos_sq
    have hs2C : (2 : ℂ) * (Real.sin (Real.pi / 6 / 2) : ℂ) * (Real.cos (Real.pi / 6 / 2) : ℂ) =
        (Real.sin (Real.pi / 6) : ℂ) := by exact_mod_cast hsin2
    apply Subtype.ext
    change (unitaryConjHerm W0 (pauliHerm (Q 0))).mat =
      ((Real.cos (Real.pi / 6)) • pauliHerm (fun _ => Pauli1.X) +
       (Real.sin (Real.pi / 6)) • pauliHerm (fun _ => Pauli1.Y)).mat
    rw [unitaryConjHerm_mat, hW0_eq, heul, HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul]
    simp_rw [pauliHerm_mat]
    change (((Real.cos (Real.pi / 6 / 2) : ℂ) • (1 : Matrix (QubitVec 1) (QubitVec 1) ℂ) -
        (Complex.I * (Real.sin (Real.pi / 6 / 2) : ℂ)) • pauliMat (fun _ => Pauli1.Z)) *
      pauliMat (fun _ => Pauli1.X) *
      ((Real.cos (Real.pi / 6 / 2) : ℂ) • (1 : Matrix (QubitVec 1) (QubitVec 1) ℂ) -
        (Complex.I * (Real.sin (Real.pi / 6 / 2) : ℂ)) • pauliMat (fun _ => Pauli1.Z))ᴴ) =
      (Real.cos (Real.pi / 6) : ℂ) • pauliMat (fun _ => Pauli1.X) +
      (Real.sin (Real.pi / 6) : ℂ) • pauliMat (fun _ => Pauli1.Y)
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hZh,
      star_mul', hst_re, hst_I]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hZX, hXZ, hYZ, smul_smul]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← hcsC, ← hs2C]
    ring_nf; simp [Complex.I_sq]
  have hderiv0 : gradDir H (MState.pure ψ_plus) (unitaryConjHerm W0 (pauliHerm (Q 0))) = -(1 / 2) := by
    have hcomm_lin : hermCommutator (unitaryConjHerm W0 (pauliHerm (Q 0))) H =
        (Real.cos (Real.pi / 6)) • hermCommutator (pauliHerm (fun _ => Pauli1.X)) H +
        (Real.sin (Real.pi / 6)) • hermCommutator (pauliHerm (fun _ => Pauli1.Y)) H := by
      rw [hW0_conj]; apply Subtype.ext
      change HermitianMat.mat (hermCommutator _ H) =
        HermitianMat.mat ((Real.cos (Real.pi / 6)) • hermCommutator (pauliHerm (fun _ => Pauli1.X)) H +
          (Real.sin (Real.pi / 6)) • hermCommutator (pauliHerm (fun _ => Pauli1.Y)) H)
      simp only [hermCommutator_mat, HermitianMat.mat_add, HermitianMat.mat_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; ring
    change (MState.pure ψ_plus).exp_val (hermCommutator (unitaryConjHerm W0 (pauliHerm (Q 0))) H) = -(1 / 2)
    rw [hcomm_lin, MState.exp_val, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    change Real.cos (Real.pi / 6) * gradDir H (MState.pure ψ_plus) (pauliHerm (fun _ => Pauli1.X)) +
        Real.sin (Real.pi / 6) * gradDir H (MState.pure ψ_plus) (pauliHerm (fun _ => Pauli1.Y)) = -(1 / 2)
    rw [hgX, hgY, Real.sin_pi_div_six]; ring
  -- Verify `hr_prod` for `r = ![e, e]` at `θ = ![0, π / 6]` and instantiate `cor_product_formula_random_paths`!
  have he_ge1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hr_lo : ∀ i : Fin 2, 1 ≤ r i := fun i => by fin_cases i <;> exact he_ge1
  have hr_hi : ∀ i : Fin 2, r i ≤ Real.exp 1 := fun i => by fin_cases i <;> exact le_rfl
  have hr_prod : ∀ i : Fin 2, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ (1 / ((1 : ℕ) : ℝ)) r ℓ ≤ r i := by
    intro i; fin_cases i
    · change ∏ ℓ ∈ pauliPathSucc Q 0, pauliPathP θ (1 / ((1 : ℕ) : ℝ)) r ℓ ≤ r 0
      have hsucc0 : pauliPathSucc Q 0 = {1} := by
        ext ℓ; fin_cases ℓ <;> simp [pauliPathSucc, pauliSymplectic, Q, pauli1Symplectic, pauli1X, pauli1Z]
      rw [hsucc0, Finset.prod_singleton]
      unfold pauliPathP; dsimp only [θ, r]
      simp only [Nat.cast_one, div_one, one_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Real.sin_pi_div_six, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hcos_le1 : |Real.cos (Real.pi / 6)| ≤ 1 := Real.abs_cos_le_one _
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      linarith
    · change ∏ ℓ ∈ pauliPathSucc Q 1, pauliPathP θ (1 / ((1 : ℕ) : ℝ)) r ℓ ≤ r 1
      have hsucc1 : pauliPathSucc Q 1 = ∅ := by
        ext ℓ; fin_cases ℓ <;> simp [pauliPathSucc]
      rw [hsucc1, Finset.prod_empty]; exact he_ge1
  -- Build exact `0`-ancilla block encoding of `H = Z` (`lamH = 1`)
  let U_H : Matrix (QubitVec 0 × QubitVec 1) (QubitVec 0 × QubitVec 1) ℂ :=
    Matrix.of fun p q => H.mat p.2 q.2
  have hBE_H : IsBlockEncoding U_H ((((1 : ℝ)⁻¹ : ℝ) : ℂ) • H.mat) 1 0 := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext ⟨a, x⟩ ⟨b, y⟩
      have hab : a = b := funext fun i => Fin.elim0 i
      subst hab
      simp only [U_H, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      have h0u : ∀ f : QubitVec 0 → ℂ, ∑ c : QubitVec 0, f c = f a := fun f => by
        rw [Finset.sum_eq_single a]
        · intro c _ hc; exact absurd (funext fun i => Fin.elim0 i) hc
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [h0u]
      have hZ2 := pauliMat_sq_one (fun _ : Fin 1 => Pauli1.Z)
      have hZh := (pauliHerm (fun _ : Fin 1 => Pauli1.Z)).H
      have hZZ : H.mat * H.matᴴ = 1 := by
        dsimp only [H]; rw [hZh, pauliHerm_mat]; exact hZ2
      have h := congrFun₂ hZZ x y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
      simpa using h
    · have hzb : zeroBlock U_H = H.mat := by ext x y; rfl
      rw [hzb]; simp
  have hU_ref_u : U_ref ∈ Matrix.unitaryGroup (QubitVec 1) ℂ :=
    (Matrix.mem_unitaryGroup_iff).mpr (by
      have h := (Matrix.mem_unitaryGroup_iff').mp (pauliRotProd_unitary Q θ 1 0 2)
      simpa [U_ref, Matrix.star_eq_conjTranspose] using h)
  obtain ⟨_, ⟨P_prot, hdet, _⟩⟩ := cor_product_formula_random_paths (n := 1) (M := 2) (R := 1) (a_H := 0)
    le_rfl (by omega) H 0 (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    U_H hBE_H Q θ r hr_lo hr_hi hr_prod U_ref hU_ref_u
    (ε := 1 / 4) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hp0, hp1, hgX, hgY, hderiv0, by norm_num, by norm_num, by norm_num, ⟨P_prot, hdet⟩⟩

end Item15ProductFormulaRandomPaths


/-! ## Section 3 (Item 19): Trial-Copy Reductions, All-Gap Corollary & 3-Axis Local Shadows -/

section Item19TrialCopiesAndLocalShadows

/-- **Shared-Shift Pair Counterexample (`sec_applications.tex:95–96`):**
    On `n = 1`, `H = Z`, `ρ = |0⟩⟨0|`, `D = Z`:
    - `R_{Z, b} |0⟩⟨0| R_{Z, b}† = |0⟩⟨0|` for BOTH `b = true` and `b = false`, so `Tr(Z (R_{Z,b} ρ R_{Z,b}†)) = 1`;
    - With **independent** redraws (`Σ ⊗ Σ`), `Tr((Σ ⊗ Σ) ((-Y ⊗ Z) ⊗ (-Y ⊗ Z))) = (g(Z) / lamH)² = 0² = 0`;
    - With **shared** `(b, l)` across the pair, `Σ_shared = (1/2) (|-y, 0⟩⟨-y, 0|)^{⊗2} + (1/2) (|+y, 0⟩⟨+y, 0|)^{⊗2}`
      gives `Tr(Σ_shared ((-Y ⊗ Z) ⊗ (-Y ⊗ Z))) = E[b²] = 1 ≠ 0` ("a mean of squares when we need the square of a mean")! -/
theorem shared_shift_pair_counterexample :
    let c : Fin 1 → ℝ := ![1]
    let P_H : Fin 1 → PauliString 1 := ![fun _ => Pauli1.Z]
    let hlam : 0 < ∑ l : Fin 1, |c l| := by simp [c]
    let ρ : MState (QubitVec 1) := MState.pure (stdBasisKet (QubitVec 1) (fun _ => 0))
    let D : HermitianMat (QubitVec 1) ℂ := pauliHerm (fun _ => Pauli1.Z)
    let O_flag : HermitianMat (Qubit × QubitVec 1) ℂ := negYFlagOp D
    let sigmaIndep : MState ((Qubit × QubitVec 1) × (Qubit × QubitVec 1)) :=
      revShiftFlagState c P_H hlam ρ ⊗ᴹ revShiftFlagState c P_H hlam ρ
    let singleOf : Bool → MState (Qubit × QubitVec 1) := fun b =>
      MState.pure (if b then ketNegY else ketPosY) ⊗ᴹ
        unitaryConjState (revShiftUnit (c 0) (P_H 0) b) (revShiftUnit_mem_unitary _ _ _) ρ
    let sigmaShared : MState ((Qubit × QubitVec 1) × (Qubit × QubitVec 1)) :=
      mixMState (ProbDistribution.uniform (α := Bool)) (fun b => singleOf b ⊗ᴹ singleOf b)
    sigmaIndep.exp_val (O_flag.kronecker O_flag) = 0 ∧
    sigmaShared.exp_val (O_flag.kronecker O_flag) = 1 ∧
    sigmaIndep.exp_val (O_flag.kronecker O_flag) ≠ sigmaShared.exp_val (O_flag.kronecker O_flag) := by
  intro c P_H hlam ρ D O_flag sigmaIndep singleOf sigmaShared
  have hsum1 : ∀ f : QubitVec 1 → ℂ, ∑ x : QubitVec 1, f x = f (fun _ => 0) + f (fun _ => 1) := fun f => by
    let e : Qubit ≃ QubitVec 1 :=
      { toFun := fun b _ => b, invFun := fun x => x 0,
        left_inv := fun _ => rfl, right_inv := fun x => funext fun i => by fin_cases i; rfl }
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]; rfl
  -- `revShiftUnit 1 Z b` preserves `|0⟩⟨0|`, so `(singleOf b).exp_val O_flag = boolSign b`!
  have hR_pres : ∀ b : Bool,
      unitaryConjState (revShiftUnit (c 0) (P_H 0) b) (revShiftUnit_mem_unitary _ _ _) ρ = ρ := by
    intro b
    have hcomm : revShiftUnit (c 0) (P_H 0) b * ρ.m = ρ.m * revShiftUnit (c 0) (P_H 0) b := by
      rw [revShiftUnit_eq]
      have hZ_comm : pauliMat (P_H 0) * ρ.m = ρ.m * pauliMat (P_H 0) := by
        ext x y
        simp only [Matrix.mul_apply, hsum1, ρ, MState.pure_apply, stdBasisKet_apply, pauliMat_apply,
          Fin.prod_univ_one, P_H, Matrix.cons_val_zero]
        have hx : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
        have hy : y = fun _ => y 0 := funext fun i => by fin_cases i; rfl
        have hne01 : (fun _ : Fin 1 => (0 : Qubit)) ≠ (fun _ => 1) := fun h => by have := congrFun h 0; simp at this
        rw [hx, hy]; generalize x 0 = a; generalize y 0 = b'
        fin_cases a <;> fin_cases b' <;> simp [pauli1Mat, Qubit.Z, hne01.symm]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one, hZ_comm]
    apply MState.ext_m
    rw [unitaryConjState_m, hcomm, Matrix.mul_assoc]
    have hUU : revShiftUnit (c 0) (P_H 0) b * (revShiftUnit (c 0) (P_H 0) b)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp (revShiftUnit_mem_unitary (c 0) (P_H 0) b)
    rw [hUU, Matrix.mul_one]
  have hD0 : ρ.exp_val D = 1 := by
    rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M, pauliHerm_mat]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hsum1, ρ, MState.pure_apply, stdBasisKet_apply,
      pauliMat_apply, Fin.prod_univ_one, pauli1Mat, Qubit.Z]
    have hne : (fun _ : Fin 1 => (1 : Qubit)) ≠ (fun _ => 0) := fun h => by have := congrFun h 0; simp at this
    simp [hne]
  have hflagY : ∀ b : Bool, (MState.pure (if b then ketNegY else ketPosY)).exp_val flagNegY =
      WUP.LowerBounds.boolSign b := fun b => by
    have hny0 : ketNegY 0 = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := rfl
    have hny1 : ketNegY 1 = -Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := rfl
    have hpy0 : ketPosY 0 = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := rfl
    have hpy1 : ketPosY 1 = Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := rfl
    rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M, flagNegY_mat]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, MState.pure_apply,
      Matrix.neg_apply, pauli1Mat, Qubit.Y]
    cases b <;>
      simp [hny0, hny1, hpy0, hpy1, WUP.LowerBounds.boolSign] <;>
      ring_nf <;> rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> norm_num
  have hsingle_exp : ∀ b : Bool, (singleOf b).exp_val O_flag = WUP.LowerBounds.boolSign b := fun b => by
    dsimp only [singleOf, O_flag, negYFlagOp]
    rw [hR_pres b, prod_exp_val_kronecker, hflagY b, hD0, mul_one]
  -- Independent pair: `0 * 0 = 0`
  have hindep : sigmaIndep.exp_val (O_flag.kronecker O_flag) = 0 := by
    dsimp only [sigmaIndep]
    rw [prod_exp_val_kronecker]
    have h1 : (revShiftFlagState c P_H hlam ρ).exp_val O_flag = 0 := by
      have hrev := (direct_reverse_shift_identity (0 : ℝ) c P_H hlam ρ).2.1 D
      have hcomm0 : gradDir ((0 : ℝ) • (1 : HermitianMat (QubitVec 1) ℂ) + ∑ l : Fin 1, c l • pauliHerm (P_H l)) ρ D = 0 := by
        change ρ.exp_val (hermCommutator D ((0 : ℝ) • (1 : HermitianMat (QubitVec 1) ℂ) + ∑ l : Fin 1, c l • pauliHerm (P_H l))) = 0
        have hH_eq : (0 : ℝ) • (1 : HermitianMat (QubitVec 1) ℂ) + ∑ l : Fin 1, c l • pauliHerm (P_H l) = D := by
          apply Subtype.ext; simp [c, P_H, D]
        rw [hH_eq]
        have h0 : hermCommutator D D = 0 := by
          apply Subtype.ext; change (hermCommutator D D).mat = (0 : HermitianMat (QubitVec 1) ℂ).mat
          simp [hermCommutator_mat, HermitianMat.mat_zero]
        rw [h0, MState.exp_val, inner_zero_right]
      rw [hrev, hcomm0, zero_div]
    rw [h1, mul_zero]
  -- Shared pair: `(1/2) * 1² + (1/2) * (-1)² = 1`
  have hshared : sigmaShared.exp_val (O_flag.kronecker O_flag) = 1 := by
    dsimp only [sigmaShared]
    rw [mixMState_exp_val, Fintype.sum_bool]
    have h1 : ∀ b : Bool, (singleOf b ⊗ᴹ singleOf b).exp_val (O_flag.kronecker O_flag) = 1 := fun b => by
      rw [prod_exp_val_kronecker, hsingle_exp b]
      cases b <;> simp [WUP.LowerBounds.boolSign]
    have hu : ∀ b : Bool, (ProbDistribution.uniform (α := Bool) b : ℝ) = 1 / 2 := fun _ => by
      simp [ProbDistribution.uniform]; rfl
    rw [h1 true, h1 false, hu true, hu false]; norm_num
  exact ⟨hindep, hshared, by rw [hindep, hshared]; norm_num⟩

/-- **Item 19 Pauli Trial-Copy Reduction (`thm_trial_copy_grad_pauli`, `sec_applications.tex:80–115`):**
    100% UNCONDITIONAL (wired to `thm_main_pauli_fully_unconditional` + `costedPullbackProtocol`
    + exact `pauliPiOver4Word` shifts `≤ 8 n + 2` gates/copy!).
    Works for ANY mixed state `ρ`, tied rows `β_mat`, independent redraw per copy, `B ≤ 2`,
    zero-copy early return when `β L ≤ 1`, copies `O((β L)⁴ log(2 + d₀) log(M / δ))`,
    executed work polynomial + `O(N n)` shift gates, and `≥ 1 - δ` simultaneous `≤ ε` accuracy! -/
theorem thm_trial_copy_grad_pauli :
    ∃ (constC : ℝ) (polyDeg : ℕ) (timeConst : ℝ),
      0 < constC ∧ 0 < timeConst ∧
      ∀ {n M T_H B_tied : ℕ} (_hM : 2 ≤ M)
        (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
        (_hlam : 0 < ∑ l : Fin T_H, |c l|)
        (Q : Fin M → PauliString n)
        (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (_hβ : 1 ≤ β)
        (_hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
        {ε δ : ℝ} (_hε : 0 < ε) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
        let H : HermitianMat (QubitVec n) ℂ := h0 • 1 + ∑ l : Fin T_H, c l • pauliHerm (P_H l)
        let lamH : ℝ := ∑ l : Fin T_H, |c l|
        let L : ℝ := lamH / ε
        let d₀ : ℕ := (pauliCommMatrix Q).rank / 2
        ∃ (B : ℕ) (prot : CostedBatchProtocol (QubitVec n) (Fin B_tied → ℝ) B),
          B ≤ 2 ∧
          (∀ τ : prot.Transcript,
            (prot.transcriptCopies τ : ℝ) ≤
              constC * (max 1 (β * L)) ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)) ∧
          (∀ τ : prot.Transcript, prot.transcriptPeakQubits τ ≤ 2 * (n + 1)) ∧
          (∀ τ : prot.Transcript,
            (prot.transcriptWork τ : ℝ) ≤
              timeConst * (((n + 1 : ℕ) : ℝ) + (M : ℝ) + max 1 (β * L) + paperLog (1 / δ)) ^ polyDeg +
                (prot.transcriptCopies τ : ℝ) * ((8 * n + 2 : ℕ) : ℝ)) ∧
          ∀ (ρ : MState (QubitVec n)),
            1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
              ∀ b : Fin B_tied,
                |CostedBatchProtocol.transcriptOut τ b -
                  ∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (Q j))| ≤ ε) := by
  obtain ⟨constC, polyDeg, timeConst, hC0, hT0, hmain⟩ := thm_main_pauli_fully_unconditional
  refine ⟨constC, polyDeg, timeConst, hC0, hT0, ?_⟩
  intro n M T_H B_tied hM h0 c P_H hlam Q β_mat β hβ hβ_row ε δ hε hδ0 hδ1 H lamH L d₀
  -- Case 1: `β * L ≤ 1` — zero-copy early return
  by_cases hsmall : β * L ≤ 1
  · refine ⟨0, .halt (fun _ => 0) 0 0, by omega, ?_, ?_, ?_, ?_⟩
    · intro τ
      rw [show CostedBatchProtocol.transcriptCopies τ = 0 from rfl, Nat.cast_zero]
      have := (paperLog_ge_one (2 + (d₀ : ℝ))).trans' zero_le_one
      have := (paperLog_ge_one ((M : ℝ) / δ)).trans' zero_le_one
      have : (0 : ℝ) ≤ max 1 (β * L) := le_trans zero_le_one (le_max_left _ _)
      positivity
    · intro τ; rw [show CostedBatchProtocol.transcriptPeakQubits τ = 0 from rfl]; exact Nat.zero_le _
    · intro τ
      rw [show CostedBatchProtocol.transcriptWork τ = 0 from rfl,
        show CostedBatchProtocol.transcriptCopies τ = 0 from rfl,
        Nat.cast_zero, zero_mul, add_zero]
      have := (paperLog_ge_one (1 / δ)).trans' zero_le_one
      have : (0 : ℝ) ≤ max 1 (β * L) := le_trans zero_le_one (le_max_left _ _)
      positivity
    · intro ρ
      have hok : ∀ b : Fin B_tied, |(0 : ℝ) - ∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (Q j))| ≤ ε := fun b => by
        rw [zero_sub, abs_neg]
        calc |∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (Q j))|
            ≤ ∑ j : Fin M, |β_mat b j * gradDir H ρ (pauliHerm (Q j))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin M, |β_mat b j| * lamH := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (gradDir_abs_le_lamH h0 c P_H hlam ρ _
                (by rw [pauliHerm_mat]; exact unitary_l2_opNorm_le_one (pauliMat_unitary (Q j)))) (abs_nonneg _)
          _ = (∑ j : Fin M, |β_mat b j|) * lamH := by rw [← Finset.sum_mul]
          _ ≤ β * lamH := mul_le_mul_of_nonneg_right (hβ_row b) hlam.le
          _ = (β * L) * ε := by dsimp only [L]; field_simp [hε.ne']
          _ ≤ ε := by nlinarith
      have h1 : probEvent ((CostedBatchProtocol.halt (B := 0) (fun _ : Fin B_tied => (0 : ℝ)) 0 0).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => ∀ b : Fin B_tied,
              |CostedBatchProtocol.transcriptOut τ b - ∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (Q j))| ≤ ε) = 1 := by
        unfold probEvent; rw [Finset.filter_true_of_mem (fun τ _ => by cases τ; exact hok)]
        exact (CostedBatchProtocol.transcriptLaw _ _).normalized
      rw [h1]; linarith
  -- Case 2: `1 < β * L` — pull back `thm_main_pauli_fully_unconditional` through `revShiftFlagIso`!
  push Not at hsmall
  have hmax1 : max 1 (β * L) = β * L := max_eq_right hsmall.le
  let ε_eff : ℝ := (β * L)⁻¹
  have hε0' : 0 < ε_eff := by dsimp only [ε_eff]; positivity
  have hε1' : ε_eff < 1 := by dsimp only [ε_eff]; exact inv_lt_one_of_one_lt₀ hsmall
  let liftedQ : Fin M → PauliString (n + 1) := fun j => Fin.cons Pauli1.Y (Q j)
  have hd0_eq : (pauliCommMatrix liftedQ).rank / 2 = d₀ := by
    have hcomm := (pauli_product_comm_rank_le Q Q 1 (fun a => by simp [Matrix.one_apply])).2.2.1 Pauli1.Y
    dsimp only [liftedQ, d₀]; rw [hcomm]
  obtain ⟨B, rawProt, _, hB2, _, hcp_raw, hq_raw, _, hwork_raw, hacc_raw⟩ :=
    hmain (n + 1) M hM liftedQ ε_eff δ hε0' hε1' hδ0 hδ1
  let postTied : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
    ∑ j : Fin M, β_mat b j * (lamH * (-(raw j)))
  let prot : CostedBatchProtocol (QubitVec n) (Fin B_tied → ℝ) B :=
    costedPullbackProtocol (revShiftJointDist c hlam) (revShiftFlagIso c P_H)
      (revShiftFlagIso_isometry c P_H) postTied (8 * n + 2) 0 0 0 rawProt
  refine ⟨B, prot, hB2, ?_, ?_, ?_, ?_⟩
  · intro τ; rw [hmax1]
    obtain ⟨τ₀, hcp, _, _, _, _⟩ := costedPullbackProtocol_resources _ _ _ _ _ _ _ _ rawProt τ
    rw [hcp]
    have h1 := hcp_raw τ₀
    rwa [hd0_eq, show ε_eff⁻¹ = β * L by dsimp only [ε_eff]; rw [inv_inv]] at h1
  · intro τ
    obtain ⟨τ₀, _, _, _, _, hq⟩ := costedPullbackProtocol_resources _ _ _ _ _ _ _ _ rawProt τ
    rw [hq, Nat.add_zero]; exact hq_raw τ₀
  · intro τ; rw [hmax1]
    obtain ⟨τ₀, hcp, hgt, ho, hb, _⟩ := costedPullbackProtocol_resources _ _ _ _ _ _ _ _ rawProt τ
    have hw_eq : CostedBatchProtocol.transcriptWork τ =
        CostedBatchProtocol.transcriptWork τ₀ + CostedBatchProtocol.transcriptCopies τ * (8 * n + 2) := by
      unfold CostedBatchProtocol.transcriptWork
      rw [hgt, ho, hb, hcp]; omega
    rw [hw_eq, Nat.cast_add, Nat.cast_mul]
    have hw0 := hwork_raw τ₀
    rw [show ε_eff⁻¹ = β * L by dsimp only [ε_eff]; rw [inv_inv]] at hw0
    linarith
  · intro ρ
    let E_ok : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied,
      |est b - ∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (Q j))| ≤ ε
    rw [costedPullbackProtocol_event_prob (E := E_ok)]
    let σ := liftFlagState (revShiftFlagState c P_H hlam ρ)
    rw [← liftFlagState_revShiftFlagState_eq_isoMixture c P_H hlam ρ]
    refine (hacc_raw σ).trans (probEvent_mono _ fun τ hτ b => ?_)
    have hmean : ∀ j : Fin M, lamH * (-(σ.exp_val (pauliHerm (liftedQ j)))) = gradDir H ρ (pauliHerm (Q j)) := fun j => by
      have hneg : -(σ.exp_val (pauliHerm (liftedQ j))) = σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (Q j)))) := by
        rw [liftFlagHerm_negY_pauli (Q j), MState.exp_val, MState.exp_val, inner_neg_right]
      rw [hneg]; dsimp only [σ, H, lamH]
      rw [liftFlagState_exp_val, (direct_reverse_shift_identity h0 c P_H hlam ρ).2.1]
      field_simp [hlam.ne']
    dsimp only [E_ok, postTied]
    have hdiff : (∑ j : Fin M, β_mat b j * (lamH * (-(CostedBatchProtocol.transcriptOut τ j)))) -
        (∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (Q j))) =
        ∑ j : Fin M, β_mat b j * (lamH * (-(CostedBatchProtocol.transcriptOut τ j) - (-(σ.exp_val (pauliHerm (liftedQ j)))))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [← hmean j]; ring
    rw [hdiff]
    calc |∑ j : Fin M, β_mat b j * (lamH * _)|
        ≤ ∑ j : Fin M, |β_mat b j * (lamH * _)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin M, |β_mat b j| * (lamH * ε_eff) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul, abs_of_pos hlam]
          have hsub : -(CostedBatchProtocol.transcriptOut τ j) - -(σ.exp_val (pauliHerm (liftedQ j))) =
              -(CostedBatchProtocol.transcriptOut τ j - σ.exp_val (pauliHerm (liftedQ j))) := by ring
          rw [hsub, abs_neg]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hτ j) hlam.le) (abs_nonneg _)
      _ = (∑ j : Fin M, |β_mat b j|) * (lamH * ε_eff) := by rw [← Finset.sum_mul]
      _ ≤ β * (lamH * ε_eff) := mul_le_mul_of_nonneg_right (hβ_row b) (by positivity)
      _ = ε := by
          dsimp only [ε_eff, L]
          have hβ0 : β ≠ 0 := by linarith
          have hlam_ne : lamH ≠ 0 := hlam.ne'
          field_simp [hβ0, hlam_ne, hε.ne']

/-- **Item 19 General Retained Trial-Copy Reduction with Nonidentical Suffixes & Tied Rows
    (`thm_trial_copy_grad_general_retained`, `sec_applications.tex:66–115`, `app_gradients.tex:103–126`):**
    100% UNCONDITIONAL (wired to `thm_main_general_fully_unconditional` Branch 1 + `costedPullbackProtocol`
    + exact `pauliPiOver4Word` shifts `≤ 8 n + 2` gates/copy!).
    Supports arbitrary mixed `ρ`, arbitrary NONIDENTICAL suffixes `W : Fin R → U(2^n)` per gap
    `gap : Fin M → Fin R`, arbitrary tied angle-derivative/coefficient rows `φ' b (gap j) * β_mat b j`
    with `∑_j |φ' b (gap j) * β_mat b j| ≤ β`, `B_r = O((β L)² log⁴ M)`,
    `O((β L)² log⁴ M log(M / δ))` trial copies, executed work + `O(N n)` shift gates, and `≥ 1 - δ`
    simultaneous `≤ ε` accuracy on ALL `B_tied` tied outputs! -/
theorem thm_trial_copy_grad_general_retained
    {n M R a S T_H B_tied : ℕ} (hM : 2 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|)
    (W : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r : Fin R, W r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (gap : Fin M → Fin R) (Q : Fin M → PauliString n)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec (n + 1)) (QubitVec a × QubitVec (n + 1)) ℂ)
    (hU_O : ∀ j : Fin M, U_O j ∈ Matrix.unitaryGroup (QubitVec a × QubitVec (n + 1)) ℂ)
    (hU_zb : ∀ j : Fin M,
      zeroBlock (U_O j) = (liftFlagHerm (negYFlagOp (unitaryConjHerm (W (gap j)) (pauliHerm (Q j))))).mat)
    (φ' : Fin B_tied → Fin R → ℝ) (β_mat : Fin B_tied → Fin M → ℝ)
    {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |φ' b (gap j) * β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let H : HermitianMat (QubitVec n) ℂ := h0 • 1 + ∑ l : Fin T_H, c l • pauliHerm (P_H l)
    let lamH : ℝ := ∑ l : Fin T_H, |c l|
    let L : ℝ := lamH / ε
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 2 : ℕ) : ℝ) * (S : ℝ) * max 1 (β * L)))
    ∃ (B_r : ℕ) (prot : CostedBatchProtocol (QubitVec n) (Fin B_tied → ℝ) B_r),
      (B_r : ℝ) ≤ (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) *
        (max 1 (β * L)) ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
      (∀ τ : prot.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (max 1 (β * L)) ^ 2 * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)) ∧
      (∀ τ : prot.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          retainedStageWorkConst * max 1 solovayKitaevInstance.constC *
            (16800 : ℝ) ^ solovayKitaevInstance.polyDeg * (2 : ℝ) ^ (196 : ℕ) *
            (paperLog ((M : ℝ) / δ)) ^ 3 *
            ((M : ℝ) ^ 2 * (S : ℝ) * max 1 (β * L) + (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (max 1 (β * L)) ^ 2) *
            L_gate ^ (solovayKitaevInstance.polyDeg + 14) +
          (CostedBatchProtocol.transcriptCopies τ : ℝ) * ((8 * n + 2 : ℕ) : ℝ)) ∧
      (∀ τ : prot.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          retainedStageQubitConst * (2 : ℝ) ^ (56 : ℕ) *
            ((S : ℝ) + (M : ℝ) * (paperLog ((M : ℝ) * max 1 (β * L))) ^ 2 +
              ((n + 1 : ℕ) : ℝ) * (max 1 (β * L)) ^ 2 * (paperLog (M : ℝ)) ^ 4)) ∧
      ∀ (ρ : MState (QubitVec n)),
        1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          ∀ b : Fin B_tied,
            |CostedBatchProtocol.transcriptOut τ b -
              ∑ j : Fin M, (φ' b (gap j) * β_mat b j) *
                gradDir H ρ (unitaryConjHerm (W (gap j)) (pauliHerm (Q j)))| ≤ ε) := by
  intro H lamH L L_gate
  -- Case 1: `β * L ≤ 1` — zero-copy early return
  by_cases hsmall : β * L ≤ 1
  · refine ⟨0, .halt (fun _ => 0) 0 0, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Nat.cast_zero]
      have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one
      have : (0 : ℝ) ≤ max 1 (β * L) := le_trans zero_le_one (le_max_left _ _)
      positivity
    · intro τ
      rw [show CostedBatchProtocol.transcriptCopies τ = 0 from rfl, Nat.cast_zero]
      have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one
      have := (paperLog_ge_one ((M : ℝ) / δ)).trans' zero_le_one
      have : (0 : ℝ) ≤ max 1 (β * L) := le_trans zero_le_one (le_max_left _ _)
      positivity
    · intro τ
      rw [show CostedBatchProtocol.transcriptWork τ = 0 from rfl,
        show CostedBatchProtocol.transcriptCopies τ = 0 from rfl,
        Nat.cast_zero, zero_mul, add_zero]
      have := retainedStageWorkConst_ge_one
      have : 0 ≤ max 1 solovayKitaevInstance.constC := le_trans zero_le_one (le_max_left _ _)
      have := (paperLog_ge_one ((M : ℝ) / δ)).trans' zero_le_one
      have := (paperLog_ge_one (max 2 ((M : ℝ) * ((n + 2 : ℕ) : ℝ) * (S : ℝ) * max 1 (β * L)))).trans' zero_le_one
      have : (0 : ℝ) ≤ max 1 (β * L) := le_trans zero_le_one (le_max_left _ _)
      positivity
    · intro τ
      rw [show CostedBatchProtocol.transcriptPeakQubits τ = 0 from rfl, Nat.cast_zero]
      have := retainedStageQubitConst_ge_one
      have := (paperLog_ge_one ((M : ℝ) * max 1 (β * L))).trans' zero_le_one
      have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one
      have : (0 : ℝ) ≤ max 1 (β * L) := le_trans zero_le_one (le_max_left _ _)
      positivity
    · intro ρ
      have hok : ∀ b : Fin B_tied,
          |(0 : ℝ) - ∑ j : Fin M, (φ' b (gap j) * β_mat b j) *
            gradDir H ρ (unitaryConjHerm (W (gap j)) (pauliHerm (Q j)))| ≤ ε := fun b => by
        rw [zero_sub, abs_neg]
        calc _ ≤ ∑ j : Fin M, |(φ' b (gap j) * β_mat b j) *
                gradDir H ρ (unitaryConjHerm (W (gap j)) (pauliHerm (Q j)))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin M, |φ' b (gap j) * β_mat b j| * lamH := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (gradDir_abs_le_lamH h0 c P_H hlam ρ _
                ((unitaryConjHerm_norm_le _ (hW (gap j)) _).trans
                  (by rw [pauliHerm_mat]; exact unitary_l2_opNorm_le_one (pauliMat_unitary (Q j))))) (abs_nonneg _)
          _ = (∑ j : Fin M, |φ' b (gap j) * β_mat b j|) * lamH := by rw [← Finset.sum_mul]
          _ ≤ β * lamH := mul_le_mul_of_nonneg_right (hβ_row b) hlam.le
          _ = (β * L) * ε := by dsimp only [L]; field_simp [hε.ne']
          _ ≤ ε := by nlinarith
      have h1 : probEvent ((CostedBatchProtocol.halt (B := 0) (fun _ : Fin B_tied => (0 : ℝ)) 0 0).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => ∀ b : Fin B_tied,
              |CostedBatchProtocol.transcriptOut τ b -
                ∑ j : Fin M, (φ' b (gap j) * β_mat b j) *
                  gradDir H ρ (unitaryConjHerm (W (gap j)) (pauliHerm (Q j)))| ≤ ε) = 1 := by
        unfold probEvent; rw [Finset.filter_true_of_mem (fun τ _ => by cases τ; exact hok)]
        exact (CostedBatchProtocol.transcriptLaw _ _).normalized
      rw [h1]; linarith
  -- Case 2: `1 < β * L`
  push Not at hsmall
  have hmax1 : max 1 (β * L) = β * L := max_eq_right hsmall.le
  let ε_eff : ℝ := (β * L)⁻¹
  have hε0' : 0 < ε_eff := by dsimp only [ε_eff]; positivity
  have hε1' : ε_eff ≤ 1 := (inv_lt_one_of_one_lt₀ hsmall).le
  let O : Fin M → HermitianMat (QubitVec (n + 1)) ℂ := fun j =>
    liftFlagHerm (negYFlagOp (unitaryConjHerm (W (gap j)) (pauliHerm (Q j))))
  have hO_norm : ∀ j : Fin M, ‖(O j).mat‖ ≤ 1 := fun j =>
    ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans
      ((unitaryConjHerm_norm_le _ (hW (gap j)) _).trans
        (by rw [pauliHerm_mat]; exact unitary_l2_opNorm_le_one (pauliMat_unitary (Q j))))
  obtain ⟨⟨B_r, _, _, P_r, _, _, hB_r, _, hC_r, hW_r, hQ_r, hfail_r⟩, _, _⟩ :=
    thm_main_general_fully_unconditional (n := n + 1) (M := M) (a := a) (S := S) (ε := ε_eff) (δ := δ)
      (by omega) (by omega) haS hS hε0' hε1' hδ0 hδ1 O hO_norm U_O hU_O hU_zb
  let postTied : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
    ∑ j : Fin M, (φ' b (gap j) * β_mat b j) * (lamH * raw j)
  let prot : CostedBatchProtocol (QubitVec n) (Fin B_tied → ℝ) B_r :=
    costedPullbackProtocol (revShiftJointDist c hlam) (revShiftFlagIso c P_H)
      (revShiftFlagIso_isometry c P_H) postTied (8 * n + 2) 0 0 0 P_r
  have hεinv : ε_eff⁻¹ = β * L := by dsimp only [ε_eff]; rw [inv_inv]
  refine ⟨B_r, prot, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmax1]; refine hB_r.trans_eq ?_
    rw [div_eq_mul_inv, ← inv_pow, hεinv]; ring
  · intro τ; rw [hmax1]
    obtain ⟨τ₀, hcp, _, _, _, _⟩ := costedPullbackProtocol_resources _ _ _ _ _ _ _ _ P_r τ
    rw [hcp]; refine (hC_r τ₀).trans_eq ?_
    rw [div_eq_mul_inv, ← inv_pow, hεinv]; ring
  · intro τ; rw [hmax1]
    obtain ⟨τ₀, hcp, hgt, ho, hb, _⟩ := costedPullbackProtocol_resources _ _ _ _ _ _ _ _ P_r τ
    have hw_eq : CostedBatchProtocol.transcriptWork τ =
        CostedBatchProtocol.transcriptWork τ₀ + CostedBatchProtocol.transcriptCopies τ * (8 * n + 2) := by
      unfold CostedBatchProtocol.transcriptWork; rw [hgt, ho, hb, hcp]; omega
    rw [hw_eq, Nat.cast_add, Nat.cast_mul]
    have hw0 := hW_r τ₀
    have hL_eq : paperLog (max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * (S : ℝ) / ε_eff)) = L_gate := by
      dsimp only [L_gate]; rw [hmax1, div_eq_mul_inv, hεinv]
    have hms : (M : ℝ) ^ 2 * (S : ℝ) / ε_eff + (M : ℝ) * ((n + 1 : ℕ) : ℝ) / ε_eff ^ 2 =
        (M : ℝ) ^ 2 * (S : ℝ) * (β * L) + (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (β * L) ^ 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, hεinv]
    rw [hL_eq, hms] at hw0; linarith
  · intro τ; rw [hmax1]
    obtain ⟨τ₀, _, _, _, _, hq⟩ := costedPullbackProtocol_resources _ _ _ _ _ _ _ _ P_r τ
    rw [hq, Nat.add_zero]
    refine (hQ_r τ₀).trans_eq ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, hεinv]; ring
  · intro ρ
    let E_ok : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied,
      |est b - ∑ j : Fin M, (φ' b (gap j) * β_mat b j) *
        gradDir H ρ (unitaryConjHerm (W (gap j)) (pauliHerm (Q j)))| ≤ ε
    rw [costedPullbackProtocol_event_prob (E := E_ok)]
    let σ := liftFlagState (revShiftFlagState c P_H hlam ρ)
    rw [← liftFlagState_revShiftFlagState_eq_isoMixture c P_H hlam ρ]
    have hgood := probEvent_compl_of_fail_le _ (fun τ => CostedBatchProtocol.transcriptOut τ)
      (fun j => σ.exp_val (O j)) (hfail_r σ)
    refine hgood.trans (probEvent_mono _ fun τ hτ b => ?_)
    have hexp_eq : ∀ j : Fin M, lamH * σ.exp_val (O j) =
        gradDir H ρ (unitaryConjHerm (W (gap j)) (pauliHerm (Q j))) := fun j => by
      dsimp only [σ, O, H, lamH]; rw [liftFlagState_exp_val, (direct_reverse_shift_identity h0 c P_H hlam ρ).2.1]
      field_simp [hlam.ne']
    dsimp only [E_ok, postTied]
    have hdiff : (∑ j : Fin M, (φ' b (gap j) * β_mat b j) * (lamH * CostedBatchProtocol.transcriptOut τ j)) -
        (∑ j : Fin M, (φ' b (gap j) * β_mat b j) * gradDir H ρ (unitaryConjHerm (W (gap j)) (pauliHerm (Q j)))) =
        ∑ j : Fin M, (φ' b (gap j) * β_mat b j) * (lamH * (CostedBatchProtocol.transcriptOut τ j - σ.exp_val (O j))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [← hexp_eq j]; ring
    rw [hdiff]
    calc |∑ j : Fin M, (φ' b (gap j) * β_mat b j) * (lamH * _)|
        ≤ ∑ j : Fin M, |(φ' b (gap j) * β_mat b j) * (lamH * _)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin M, |φ' b (gap j) * β_mat b j| * (lamH * ε_eff) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul (φ' b (gap j) * β_mat b j), abs_mul lamH, abs_of_pos hlam]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hτ j) hlam.le) (abs_nonneg _)
      _ = (∑ j : Fin M, |φ' b (gap j) * β_mat b j|) * (lamH * ε_eff) := by rw [← Finset.sum_mul]
      _ ≤ β * (lamH * ε_eff) := mul_le_mul_of_nonneg_right (hβ_row b) (by positivity)
      _ = ε := by
          dsimp only [ε_eff, L]
          have hβ0 : β ≠ 0 := by linarith
          have hlam_ne : lamH ≠ 0 := hlam.ne'
          field_simp [hβ0, hlam_ne, hε.ne']

/-- **Item 19 All-Gap Insertion Corollary (`thm_trial_copy_grad_all_gaps`, `app_gradients.tex:120–126`):**
    Inserting ALL `K` candidate operators (each with `C_cand` Pauli components and coefficient `ℓ₁` sum `≤ β`)
    at ALL `p + 1` gaps of a `p`-gate circuit `G : Fin p → U(2^n)` (`m = K * (p + 1) * C_cand`),
    using distinct suffixes `W r = ((List.ofFn G).take r.val).prod` per gap `r : Fin (p + 1)`:
    estimates ALL `K * (p + 1)` candidate-position derivatives simultaneously within `ε` with probability `≥ 1 - δ`
    on ANY mixed state `ρ` using `O((β L)² (paperLog m)⁴ paperLog(m / δ))` trial copies! -/
theorem thm_trial_copy_grad_all_gaps
    {n p K C_cand T_H : ℕ} (hm : 2 ≤ K * (p + 1) * C_cand)
    (G : Fin p → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG : ∀ r : Fin p, G r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (cand : Fin K → Fin C_cand → PauliString n)
    (coeff : Fin K → Fin C_cand → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hcoeff : ∀ k : Fin K, ∑ c_i : Fin C_cand, |coeff k c_i| ≤ β)
    (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let m : ℕ := K * (p + 1) * C_cand
    let H : HermitianMat (QubitVec n) ℂ := h0 • 1 + ∑ l : Fin T_H, c l • pauliHerm (P_H l)
    let lamH : ℝ := ∑ l : Fin T_H, |c l|
    let L : ℝ := lamH / ε
    let W : Fin (p + 1) → Matrix (QubitVec n) (QubitVec n) ℂ := fun r => ((List.ofFn G).take r.val).prod
    ∃ (B_r : ℕ) (prot : CostedBatchProtocol (QubitVec n) (Fin (K * (p + 1)) → ℝ) B_r),
      (B_r : ℝ) ≤ (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) *
        (max 1 (β * L)) ^ 2 * (paperLog (m : ℝ)) ^ 4 ∧
      (∀ τ : prot.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (max 1 (β * L)) ^ 2 * (paperLog (m : ℝ)) ^ 4 * paperLog ((m : ℝ) / δ)) ∧
      ∀ (ρ : MState (QubitVec n)),
        1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          ∀ (k : Fin K) (r : Fin (p + 1)),
            |CostedBatchProtocol.transcriptOut τ (finProdFinEquiv (k, r)) -
              ∑ c_i : Fin C_cand, coeff k c_i *
                gradDir H ρ (unitaryConjHerm (W r) (pauliHerm (cand k c_i)))| ≤ ε) := by
  intro m H lamH L W
  have hW_u : ∀ r : Fin (p + 1), W r ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun r => by
    dsimp only [W]
    have hmem : ∀ A ∈ (List.ofFn G).take r.val, A ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun A hA => by
      rcases List.mem_ofFn.mp (List.mem_of_mem_take hA) with ⟨j, rfl⟩; exact hG j
    generalize (List.ofFn G).take r.val = L_mats at hmem ⊢
    induction L_mats with
    | nil => exact Submonoid.one_mem _
    | cons A rest ih =>
      rw [List.prod_cons]
      exact Submonoid.mul_mem _ (hmem A List.mem_cons_self) (ih fun B hB => hmem B (List.mem_cons_of_mem A hB))
  -- Index all `m = (K * (p + 1)) * C_cand` component observables `(k, r, c_i)`!
  let decIdx : Fin m → Fin K × Fin (p + 1) × Fin C_cand := fun idx =>
    let pair := finProdFinEquiv.symm idx
    let kr := finProdFinEquiv.symm pair.1
    (kr.1, kr.2, pair.2)
  let gap : Fin m → Fin (p + 1) := fun idx => (decIdx idx).2.1
  let Q : Fin m → PauliString n := fun idx => cand (decIdx idx).1 (decIdx idx).2.2
  let φ' : Fin (K * (p + 1)) → Fin (p + 1) → ℝ := fun _ _ => 1
  let β_mat : Fin (K * (p + 1)) → Fin m → ℝ := fun b idx =>
    if (finProdFinEquiv.symm idx).1 = b then coeff (decIdx idx).1 (decIdx idx).2.2 else 0
  have hβ_row : ∀ b : Fin (K * (p + 1)), ∑ idx : Fin m, |φ' b (gap idx) * β_mat b idx| ≤ β := by
    intro b
    have hsum : ∑ idx : Fin m, |φ' b (gap idx) * β_mat b idx| =
        ∑ c_i : Fin C_cand, |coeff (finProdFinEquiv.symm b).1 c_i| := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun c_i _ => ?_
        simp only [φ', β_mat, decIdx, Equiv.symm_apply_apply, ↓reduceIte, one_mul]
      · intro b' _ hb'; refine Finset.sum_eq_zero fun c_i _ => by
          simp only [φ', β_mat, Equiv.symm_apply_apply, hb', ↓reduceIte, mul_zero, abs_zero]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hsum]; exact hcoeff (finProdFinEquiv.symm b).1
  -- Canonical 0-ancilla unitary block encoding of `(-Y) ⊗ (W r Q W r†)` (it is ALREADY unitary!)
  let O_mat : Fin m → Matrix (QubitVec (n + 1)) (QubitVec (n + 1)) ℂ := fun idx =>
    (liftFlagHerm (negYFlagOp (unitaryConjHerm (W (gap idx)) (pauliHerm (Q idx))))).mat
  let U_O : Fin m → Matrix (QubitVec 0 × QubitVec (n + 1)) (QubitVec 0 × QubitVec (n + 1)) ℂ := fun idx =>
    Matrix.of fun x y => O_mat idx x.2 y.2
  have hU_O : ∀ idx : Fin m, U_O idx ∈ Matrix.unitaryGroup (QubitVec 0 × QubitVec (n + 1)) ℂ := by
    intro idx
    have hO_u : O_mat idx ∈ Matrix.unitaryGroup (QubitVec (n + 1)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      have hH_h := (liftFlagHerm (negYFlagOp (unitaryConjHerm (W (gap idx)) (pauliHerm (Q idx))))).H
      rw [hH_h]
      ext x y
      change (O_mat idx * O_mat idx) x y = (1 : Matrix (QubitVec (n + 1)) (QubitVec (n + 1)) ℂ) x y
      rw [Matrix.mul_apply]
      let A := unitaryConjHerm (W (gap idx)) (pauliHerm (Q idx))
      have hA2 : A.mat * A.mat = 1 := by
        dsimp only [A]; rw [unitaryConjHerm_mat, pauliHerm_mat]
        have hWu := hW_u (gap idx)
        have hW'W : (W (gap idx))ᴴ * W (gap idx) = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hWu
        have hWW' : W (gap idx) * (W (gap idx))ᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hWu
        calc W (gap idx) * pauliMat (Q idx) * (W (gap idx))ᴴ * (W (gap idx) * pauliMat (Q idx) * (W (gap idx))ᴴ)
            = W (gap idx) * pauliMat (Q idx) * ((W (gap idx))ᴴ * W (gap idx)) * pauliMat (Q idx) * (W (gap idx))ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = W (gap idx) * (pauliMat (Q idx) * pauliMat (Q idx)) * (W (gap idx))ᴴ := by
                rw [hW'W, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [pauliMat_sq_one, Matrix.mul_one, hWW']
      have hY2 : flagNegY.mat * flagNegY.mat = 1 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [flagNegY_mat, Matrix.mul_apply, Fin.sum_univ_two, pauli1Mat, Qubit.Y]
      have hO_eq : ∀ u v, O_mat idx u v =
          (flagNegY.mat ⊗ₖ A.mat) ((qubitProdEquiv n).symm u) ((qubitProdEquiv n).symm v) := fun _ _ => rfl
      simp_rw [hO_eq]
      rw [Equiv.sum_comp (qubitProdEquiv n).symm
        (fun z => (flagNegY.mat ⊗ₖ A.mat) ((qubitProdEquiv n).symm x) z *
          (flagNegY.mat ⊗ₖ A.mat) z ((qubitProdEquiv n).symm y))]
      change ((flagNegY.mat ⊗ₖ A.mat) * (flagNegY.mat ⊗ₖ A.mat)) ((qubitProdEquiv n).symm x) ((qubitProdEquiv n).symm y) = _
      rw [← Matrix.mul_kronecker_mul, hY2, hA2, Matrix.one_kronecker_one, Matrix.one_apply, Matrix.one_apply]
      simp only [(qubitProdEquiv n).symm.injective.eq_iff]
    have hO_eq := (Matrix.mem_unitaryGroup_iff).mp hO_u
    rw [Matrix.star_eq_conjTranspose] at hO_eq
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨a, x⟩ ⟨b, y⟩
    have hab : a = b := funext fun i => Fin.elim0 i
    subst hab
    simp only [U_O, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    have h0u : ∀ f : QubitVec 0 → ℂ, ∑ c0 : QubitVec 0, f c0 = f a := fun f => by
      rw [Finset.sum_eq_single a]
      · intro c0 _ hc; exact absurd (funext fun i => Fin.elim0 i) hc
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [h0u]
    have h := congrFun₂ hO_eq x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    simpa using h
  have hU_zb : ∀ idx : Fin m, zeroBlock (U_O idx) =
      (liftFlagHerm (negYFlagOp (unitaryConjHerm (W (gap idx)) (pauliHerm (Q idx))))).mat := fun _ => rfl
  obtain ⟨B_r, prot, hB_r, hC_r, _, _, hacc⟩ :=
    thm_trial_copy_grad_general_retained (a := 0) (S := 1) hm (by omega) le_rfl
      h0 c P_H hlam W hW_u gap Q U_O hU_O hU_zb φ' β_mat hβ hβ_row hε hδ0 hδ1
  refine ⟨B_r, prot, hB_r, hC_r, fun ρ => ?_⟩
  refine (hacc ρ).trans (probEvent_mono _ fun τ hτ k r => ?_)
  have hb := hτ (finProdFinEquiv (k, r))
  have hsum : ∑ idx : Fin m, (φ' (finProdFinEquiv (k, r)) (gap idx) * β_mat (finProdFinEquiv (k, r)) idx) *
      gradDir H ρ (unitaryConjHerm (W (gap idx)) (pauliHerm (Q idx))) =
      ∑ c_i : Fin C_cand, coeff k c_i * gradDir H ρ (unitaryConjHerm (W r) (pauliHerm (cand k c_i))) := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single (finProdFinEquiv (k, r))]
    · refine Finset.sum_congr rfl fun c_i _ => by
        simp only [φ', β_mat, gap, Q, decIdx, Equiv.symm_apply_apply, ↓reduceIte, one_mul]
    · intro b' _ hb'; refine Finset.sum_eq_zero fun c_i _ => by
        simp only [φ', β_mat, Equiv.symm_apply_apply, hb', ↓reduceIte, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rwa [hsum] at hb

/-! ### Genuine 3-Axis Single-Copy Local Shadow Protocol (`B = 1`, `O(3^w (β L)² log(M / δ))`) -/

private def liftSingleCopyMat {X d : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]
    (Λ : POVM X d) (i : Fin (Fintype.card X)) : HermitianMat (Fin 1 → d) ℂ :=
  ⟨Matrix.of fun u v : Fin 1 → d => (Λ.mats ((Fintype.equivFin X).symm i)).mat (u 0) (v 0), by
    change (Matrix.of fun u v : Fin 1 → d => (Λ.mats ((Fintype.equivFin X).symm i)).mat (u 0) (v 0))ᴴ = _
    ext u v; simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    have hH := congrFun₂ (Λ.mats ((Fintype.equivFin X).symm i)).H.eq (u 0) (v 0)
    simpa [Matrix.conjTranspose_apply] using hH⟩

/-- Lift a single-copy POVM `Λ : POVM X d` to a 1-copy batch POVM on `Fin 1 → d` indexed by `Fin (Fintype.card X)`. -/
def liftSingleCopyPOVM {X d : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]
    (Λ : POVM X d) : POVM (Fin (Fintype.card X)) (Fin 1 → d) where
  mats := liftSingleCopyMat Λ
  nonneg := fun i => by
    refine HermitianMat.zero_le_iff.mpr ?_
    let e := Fintype.equivFin X
    let e1 : (Fin 1 → d) ≃ d := Equiv.funUnique (Fin 1) d
    have hsub : (liftSingleCopyMat Λ i).mat = (Λ.mats (e.symm i)).mat.submatrix e1 e1 := rfl
    rw [hsub]
    exact (HermitianMat.zero_le_iff.mp (Λ.nonneg (e.symm i))).submatrix e1
  normalized := by
    apply Subtype.ext
    change (∑ x : Fin (Fintype.card X), liftSingleCopyMat Λ x).mat = (1 : HermitianMat (Fin 1 → d) ℂ).mat
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    ext u v
    rw [Matrix.sum_apply]
    let e := Fintype.equivFin X
    change ∑ i : Fin (Fintype.card X), (Λ.mats (e.symm i)).mat (u 0) (v 0) = (1 : Matrix (Fin 1 → d) (Fin 1 → d) ℂ) u v
    rw [Equiv.sum_comp e.symm (fun x => (Λ.mats x).mat (u 0) (v 0))]
    have hcomp := congrFun₂ (congrArg HermitianMat.mat Λ.normalized) (u 0) (v 0)
    rw [HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.mat_one] at hcomp
    rw [hcomp, Matrix.one_apply, Matrix.one_apply]
    have hiff : u 0 = v 0 ↔ u = v := ⟨fun h => funext fun j => by fin_cases j; exact h, fun h => congrFun h 0⟩
    by_cases h : u 0 = v 0
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]

lemma liftSingleCopyPOVM_measure {X d : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]
    (Λ : POVM X d) (ρ : MState d) (i : Fin (Fintype.card X)) :
    ((liftSingleCopyPOVM Λ).measure (ρ ⊗ᴹ^ 1) i : ℝ) = (Λ.measure ρ ((Fintype.equivFin X).symm i) : ℝ) := by
  change ⟪(liftSingleCopyPOVM Λ).mats i, (ρ ⊗ᴹ^ 1).M⟫ = ⟪Λ.mats ((Fintype.equivFin X).symm i), ρ.M⟫
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, RCLike.re_to_complex,
    MState.mat_M, MState.mat_M]
  congr 1
  let e1 : (Fin 1 → d) ≃ d := Equiv.funUnique (Fin 1) d
  have hρ1 : ∀ u v : Fin 1 → d, (ρ ⊗ᴹ^ 1).m u v = ρ.m (u 0) (v 0) := fun u v => by
    rw [show (ρ ⊗ᴹ^ 1).m u v = ∏ j : Fin 1, ρ.m (u j) (v j) from rfl, Fin.prod_univ_one]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have h1 : ∀ u : Fin 1 → d, ∑ v : Fin 1 → d, ((liftSingleCopyPOVM Λ).mats i).mat u v * (ρ ⊗ᴹ^ 1).m v u =
      ∑ y : d, (Λ.mats ((Fintype.equivFin X).symm i)).mat (u 0) y * ρ.m y (u 0) := fun u => by
    simp_rw [hρ1]
    exact Equiv.sum_comp e1 (fun y => (Λ.mats ((Fintype.equivFin X).symm i)).mat (u 0) y * ρ.m y (u 0))
  simp_rw [h1]
  exact Equiv.sum_comp e1 (fun x => ∑ y : d, (Λ.mats ((Fintype.equivFin X).symm i)).mat x y * ρ.m y x)

/-- Repeat a single-copy POVM `Λ : POVM X d` independently `N` times as a genuine `B = 1`
    `AdaptiveBatchProtocol d Out 1`, applying classical post-processing `f : (Fin N → X) → Out`. -/
def repeatSingleCopyPOVM {X d Out : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]
    (Λ : POVM X d) (hX : 0 < Fintype.card X) :
    (N : ℕ) → ((Fin N → X) → Out) → AdaptiveBatchProtocol d Out 1
  | 0, f => .halt (f Fin.elim0)
  | N + 1, f =>
      .step 1 le_rfl (Fintype.card X) hX (liftSingleCopyPOVM Λ) fun y =>
        repeatSingleCopyPOVM Λ hX N fun rest =>
          f (Fin.cons ((Fintype.equivFin X).symm y) rest)

lemma repeatSingleCopyPOVM_copies {X d Out : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]
    (Λ : POVM X d) (hX : 0 < Fintype.card X) :
    ∀ (N : ℕ) (f : (Fin N → X) → Out) (τ : (repeatSingleCopyPOVM Λ hX N f).Transcript),
      AdaptiveBatchProtocol.transcriptCopies τ = N
  | 0, _, PUnit.unit => rfl
  | N + 1, f, ⟨y, t⟩ => by
      change 1 + AdaptiveBatchProtocol.transcriptCopies t = N + 1
      rw [repeatSingleCopyPOVM_copies Λ hX N _ t]; omega

private lemma gp_probProdPi_apply {m : ℕ} {α : Fin m → Type} [∀ i, Fintype (α i)]
    (p : ∀ i, ProbDistribution (α i)) (f : ∀ i, α i) :
    (probProdPi p f : ℝ) = ∏ i : Fin m, (p i (f i) : ℝ) := rfl

lemma repeatSingleCopyPOVM_event_prob {X d Out : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]
    (Λ : POVM X d) (hX : 0 < Fintype.card X) (ρ : MState d) :
    ∀ (N : ℕ) (f : (Fin N → X) → Out) (E : Out → Prop) [DecidablePred E],
      protocolEventProb (repeatSingleCopyPOVM Λ hX N f) ρ E =
        probEvent (probProdPi fun _ : Fin N => Λ.measure ρ) (fun xs => E (f xs))
  | 0, f, E, _ => by
      rw [repeatSingleCopyPOVM, protocolEventProb_halt, probEvent_eq_expect, probExpect]
      have huniq : ∀ xs : Fin 0 → X, xs = Fin.elim0 := fun xs => funext fun i => Fin.elim0 i
      rw [Finset.sum_eq_single Fin.elim0]
      · rw [gp_probProdPi_apply, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      · intro xs _ hne; exact absurd (huniq xs) hne
      · intro h; exact absurd (Finset.mem_univ _) h
  | N + 1, f, E, _ => by
      rw [repeatSingleCopyPOVM, protocolEventProb_step]
      unfold probExpect
      let e := Fintype.equivFin X
      have hstep : ∑ y : Fin (Fintype.card X),
            ((liftSingleCopyPOVM Λ).measure (ρ ⊗ᴹ^ 1) y : ℝ) *
              protocolEventProb (repeatSingleCopyPOVM Λ hX N fun rest => f (Fin.cons (e.symm y) rest)) ρ E =
          ∑ x : X, (Λ.measure ρ x : ℝ) *
            probEvent (probProdPi fun _ : Fin N => Λ.measure ρ) (fun rest => E (f (Fin.cons x rest))) := by
        simp_rw [liftSingleCopyPOVM_measure, repeatSingleCopyPOVM_event_prob Λ hX ρ N]
        exact Equiv.sum_comp e.symm (fun x => (Λ.measure ρ x : ℝ) *
          probEvent (probProdPi fun _ : Fin N => Λ.measure ρ) (fun rest => E (f (Fin.cons x rest))))
      rw [hstep]
      let eFin : (X × (Fin N → X)) ≃ (Fin (N + 1) → X) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun xs => (xs 0, fun i => xs i.succ)
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
          right_inv := fun xs => funext fun i => Fin.cases rfl (fun _ => rfl) i }
      rw [probEvent_eq_expect, probExpect, ← Equiv.sum_comp eFin, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [probEvent_eq_expect, probExpect, Finset.mul_sum]
      refine Finset.sum_congr rfl fun rest _ => ?_
      have hp : (probProdPi (fun _ : Fin (N + 1) => Λ.measure ρ) (Fin.cons x rest) : ℝ) =
          (Λ.measure ρ x : ℝ) * (probProdPi (fun _ : Fin N => Λ.measure ρ) rest : ℝ) := by
        rw [gp_probProdPi_apply, Fin.prod_univ_succ, ← gp_probProdPi_apply]
        simp only [Fin.cons_zero, Fin.cons_succ]
      simp only [eFin, Equiv.coe_fn_mk]; rw [hp]; ring

/-- **Item 19 Genuine 3-Axis Single-Copy Local Shadow Theorem (`thm_local_shadow_gradients`,
    `sec_applications.tex:129–136`):**
    For ANY mixed state `ρ`, ANY (possibly non-local!) Pauli-sum Hamiltonian `H = h₀ I + ∑ c_l P_{H,l}`,
    and `M` Pauli strings `Q_j` of weight `pauliWeight (Q j) ≤ w`:
    constructs ONE state-independent **single-copy (`B = 1`)** `AdaptiveBatchProtocol (QubitVec n) (Fin B_tied → ℝ) 1`
    repeating the genuine 3-axis `{X, Y, Z}` single-copy reversed-shift POVM `localShadowSingleShotPOVM`
    for `K_grp * S_grp` shots (`realMedian` of group means), proving:
    - Exact copy count **`O(3^w (β L)² log(M / δ))`** (**LINEAR in `3^w`, NOT `9^w`!**);
    - Simultaneous `≤ ε` error on ALL `B_tied` tied derivatives with Born-rule probability `≥ 1 - δ`
      on EVERY mixed state `ρ`! -/
theorem thm_local_shadow_gradients
    {n M w T_H B_tied : ℕ} (hM : 1 ≤ M)
    (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|)
    (Q : Fin M → PauliString n) (hwt : ∀ j : Fin M, pauliWeight (Q j) ≤ w)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let H : HermitianMat (QubitVec n) ℂ := h0 • 1 + ∑ l : Fin T_H, c l • pauliHerm (P_H l)
    let lamH : ℝ := ∑ l : Fin T_H, |c l|
    let L : ℝ := lamH / ε
    ∃ P : AdaptiveBatchProtocol (QubitVec n) (Fin B_tied → ℝ) 1,
      (∀ τ : P.Transcript,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          55 * (3 : ℝ) ^ w * (max 1 (β * L)) ^ 2 * paperLog ((M : ℝ) / δ)) ∧
      ∀ (ρ : MState (QubitVec n)),
        1 - δ ≤ probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          ∀ b : Fin B_tied,
            |AdaptiveBatchProtocol.transcriptOut τ b -
              ∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (Q j))| ≤ ε) := by
  intro H lamH L
  -- Case 1: `β * L ≤ 1` — 0-copy early return
  by_cases hsmall : β * L ≤ 1
  · refine ⟨.halt (fun _ => 0), ?_, ?_⟩
    · intro τ; cases τ
      simp only [AdaptiveBatchProtocol.transcriptCopies, Nat.cast_zero]
      have := (paperLog_ge_one ((M : ℝ) / δ)).trans' zero_le_one
      have : (0 : ℝ) ≤ max 1 (β * L) := le_trans zero_le_one (le_max_left _ _)
      positivity
    · intro ρ
      have hok : ∀ b : Fin B_tied, |(0 : ℝ) - ∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (Q j))| ≤ ε := fun b => by
        rw [zero_sub, abs_neg]
        calc _ ≤ ∑ j : Fin M, |β_mat b j * gradDir H ρ (pauliHerm (Q j))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin M, |β_mat b j| * lamH := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (gradDir_abs_le_lamH h0 c P_H hlam ρ _
                (by rw [pauliHerm_mat]; exact unitary_l2_opNorm_le_one (pauliMat_unitary (Q j)))) (abs_nonneg _)
          _ = (∑ j : Fin M, |β_mat b j|) * lamH := by rw [← Finset.sum_mul]
          _ ≤ β * lamH := mul_le_mul_of_nonneg_right (hβ_row b) hlam.le
          _ = (β * L) * ε := by dsimp only [L]; field_simp [hε.ne']
          _ ≤ ε := by nlinarith
      have h1 : probEvent ((AdaptiveBatchProtocol.halt (B := 1) (fun _ : Fin B_tied => (0 : ℝ))).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => ∀ b : Fin B_tied,
              |AdaptiveBatchProtocol.transcriptOut τ b - ∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (Q j))| ≤ ε) = 1 := by
        unfold probEvent; rw [Finset.filter_true_of_mem (fun τ _ => by cases τ; exact hok)]
        exact (AdaptiveBatchProtocol.transcriptLaw _ _).normalized
      rw [h1]; linarith
  -- Case 2: `1 < β * L` — genuine 3-axis median-of-means single-copy protocol!
  push Not at hsmall
  have hmax1 : max 1 (β * L) = β * L := max_eq_right hsmall.le
  have hTpos : 0 < T_H := by
    by_contra h0'; push Not at h0'
    have hTz : T_H = 0 := by omega
    subst hTz; simp at hlam
  let X := (Bool × Fin T_H) × (Fin n → Fin 3) × QubitVec n
  have hXpos : 0 < Fintype.card X := by
    have : Nonempty X := ⟨((true, ⟨0, hTpos⟩), fun _ => 0, fun _ => 0)⟩
    exact Fintype.card_pos
  let η : ℝ := 1 / (β * L)
  have hη0 : 0 < η := by dsimp only [η]; positivity
  let k_med : ℕ := Nat.ceil (4 * Real.log ((M : ℝ) / δ))
  let K_grp : ℕ := 2 * k_med + 1
  let S_grp : ℕ := max 1 (Nat.ceil (4 * (3 : ℝ) ^ w * (β * L) ^ 2))
  let N_tot : ℕ := K_grp * S_grp
  let postMed : (Fin N_tot → X) → Fin B_tied → ℝ := fun xs b =>
    ∑ j : Fin M, β_mat b j * (lamH *
      realMedian (fun g : Fin K_grp =>
        (S_grp : ℝ)⁻¹ * ∑ s : Fin S_grp, localShadowEst (Q j) (xs (finProdFinEquiv (g, s)))))
  let P := repeatSingleCopyPOVM (localShadowSingleShotPOVM c P_H hlam) hXpos N_tot postMed
  refine ⟨P, ?_, ?_⟩
  · -- Exact copy count `N_tot = K_grp * S_grp ≤ 55 * 3^w * (β L)² * paperLog (M / δ)`!
    intro τ; rw [hmax1, repeatSingleCopyPOVM_copies]
    have hMδ_ge1 : 1 ≤ (M : ℝ) / δ := (one_le_div hδ0).mpr (by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith)
    have hlog_le : Real.log ((M : ℝ) / δ) ≤ paperLog ((M : ℝ) / δ) := by
      have hlog2 : Real.log ((M : ℝ) / δ) = Real.log 2 * Real.logb 2 ((M : ℝ) / δ) := by
        rw [Real.logb]; field_simp [Real.log_pos one_lt_two |>.ne']
      have hl2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
      have hlnn : 0 ≤ Real.logb 2 ((M : ℝ) / δ) := Real.logb_nonneg one_lt_two hMδ_ge1
      have h1 : Real.log ((M : ℝ) / δ) ≤ Real.logb 2 ((M : ℝ) / δ) := by
        rw [hlog2]; nlinarith
      exact h1.trans (logb_two_le_paperLog _)
    have hPL1 : 1 ≤ paperLog ((M : ℝ) / δ) := paperLog_ge_one _
    have hK_le : (K_grp : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) := by
      have hceil : (k_med : ℝ) < 4 * Real.log ((M : ℝ) / δ) + 1 :=
        Nat.ceil_lt_add_one (by have := Real.log_nonneg hMδ_ge1; positivity)
      dsimp only [K_grp]; push_cast; linarith
    have hS_le : (S_grp : ℝ) ≤ 5 * (3 : ℝ) ^ w * (β * L) ^ 2 := by
      have hceil : (Nat.ceil (4 * (3 : ℝ) ^ w * (β * L) ^ 2) : ℝ) < 4 * (3 : ℝ) ^ w * (β * L) ^ 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1_le : (1 : ℝ) ≤ (3 : ℝ) ^ w * (β * L) ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hsmall.le)
      have hSeq : (S_grp : ℝ) = max 1 (Nat.ceil (4 * (3 : ℝ) ^ w * (β * L) ^ 2) : ℝ) := by
        dsimp only [S_grp]; push_cast; rfl
      rw [hSeq]; exact max_le (by linarith) (by linarith)
    dsimp only [N_tot]; rw [Nat.cast_mul]
    calc (K_grp : ℝ) * (S_grp : ℝ)
        ≤ (11 * paperLog ((M : ℝ) / δ)) * (5 * (3 : ℝ) ^ w * (β * L) ^ 2) :=
          mul_le_mul hK_le hS_le (Nat.cast_nonneg _) (by positivity)
      _ = 55 * (3 : ℝ) ^ w * (β * L) ^ 2 * paperLog ((M : ℝ) / δ) := by ring
  · -- Accuracy `≥ 1 - δ` for EVERY mixed state `ρ` via `median_of_means_tail` + union bound over `j : Fin M`!
    intro ρ
    let p_shot := (localShadowSingleShotPOVM c P_H hlam).measure ρ
    let E_ok : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied,
      |est b - ∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (Q j))| ≤ ε
    change 1 - δ ≤ protocolEventProb P ρ E_ok
    rw [repeatSingleCopyPOVM_event_prob]
    -- Reindex `Fin (K_grp * S_grp) → X` as `Fin K_grp → Fin S_grp → X`!
    let grpDist : ProbDistribution (Fin S_grp → X) := probProdPi fun _ : Fin S_grp => p_shot
    let ePack : (Fin K_grp → Fin S_grp → X) ≃ (Fin N_tot → X) :=
      { toFun := fun xss idx => let p := finProdFinEquiv.symm idx; xss p.1 p.2
        invFun := fun xs g s => xs (finProdFinEquiv (g, s))
        left_inv := fun xss => funext fun g => funext fun s => by simp only [Equiv.symm_apply_apply]
        right_inv := fun xs => funext fun idx => by
          change xs (finProdFinEquiv (finProdFinEquiv.symm idx)) = xs idx
          rw [Equiv.apply_symm_apply] }
    have hdist_eq : probMap ePack (probProdPi fun _ : Fin K_grp => grpDist) =
        probProdPi fun _ : Fin N_tot => p_shot := by
      ext xs
      rw [probMap_apply]
      change ∑ xss ∈ Finset.univ.filter (fun xss => ePack xss = xs),
          (probProdPi (fun _ : Fin K_grp => grpDist) xss : ℝ) = _
      rw [Finset.sum_eq_single (ePack.symm xs)]
      · change ∏ g : Fin K_grp, ∏ s : Fin S_grp, (p_shot (xs (finProdFinEquiv (g, s))) : ℝ) =
          ∏ idx : Fin N_tot, (p_shot (xs idx) : ℝ)
        rw [← Fintype.prod_prod_type', Equiv.prod_comp finProdFinEquiv (fun idx => (p_shot (xs idx) : ℝ))]
      · intro xss hxss hne
        exact absurd (ePack.injective ((Finset.mem_filter.mp hxss).2.trans (ePack.apply_symm_apply xs).symm)) hne
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (ePack.symm xs), ePack.apply_symm_apply xs⟩) h
    rw [← hdist_eq, probEvent_map]
    -- Good event: every `j : Fin M` median-of-means is within `η = 1 / (β * L)` of `gradDir / lamH`!
    let bad_j : Fin M → (Fin K_grp → Fin S_grp → X) → Prop := fun j xss =>
      η < |realMedian (fun g : Fin K_grp => (S_grp : ℝ)⁻¹ * ∑ s : Fin S_grp, localShadowEst (Q j) (xss g s)) -
        gradDir H ρ (pauliHerm (Q j)) / lamH|
    have hper_j : ∀ j : Fin M, probEvent (probProdPi fun _ : Fin K_grp => grpDist) (bad_j j) ≤ δ / (M : ℝ) := by
      intro j
      have hmean := localShadowEst_expect_eq h0 c P_H hlam ρ (Q j)
      have hsq : probExpect p_shot (fun s => (localShadowEst (Q j) s) ^ 2) ≤ (3 : ℝ) ^ w := by
        rw [localShadowEst_sq_expect_eq c P_H hlam ρ (Q j)]
        exact pow_le_pow_right₀ (by norm_num) (hwt j)
      have hS_pos : 0 < S_grp := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
      have hS_ge : 4 * (3 : ℝ) ^ w / η ^ 2 ≤ (S_grp : ℝ) := by
        have hrew : 4 * (3 : ℝ) ^ w / η ^ 2 = 4 * (3 : ℝ) ^ w * (β * L) ^ 2 := by
          dsimp only [η]; field_simp [show β * L ≠ 0 by linarith]
        rw [hrew]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have hmom := median_of_means_tail p_shot (localShadowEst (Q j)) hS_pos k_med hη0 hsq hS_ge
      rw [hmean] at hmom
      refine hmom.trans ?_
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hexp_le : -((K_grp : ℝ) / 8) ≤ -Real.log ((M : ℝ) / δ) := by
        have h1 : 4 * Real.log ((M : ℝ) / δ) ≤ (k_med : ℝ) := Nat.le_ceil _
        have h2 : (K_grp : ℝ) = 2 * (k_med : ℝ) + 1 := by dsimp only [K_grp]; push_cast; rfl
        linarith
      calc Real.exp (-((K_grp : ℝ) / 8))
          ≤ Real.exp (-Real.log ((M : ℝ) / δ)) := Real.exp_le_exp.mpr hexp_le
        _ = ((M : ℝ) / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ / (M : ℝ) := by field_simp [hMpos.ne', hδ0.ne']
    have hunion : probEvent (probProdPi fun _ : Fin K_grp => grpDist) (fun xss => ∃ j : Fin M, bad_j j xss) ≤ δ := by
      have hbi := probEvent_biUnion_le (probProdPi fun _ : Fin K_grp => grpDist) (Finset.univ : Finset (Fin M)) bad_j
      have hrew : probEvent (probProdPi fun _ : Fin K_grp => grpDist) (fun xss => ∃ j : Fin M, bad_j j xss) =
          probEvent (probProdPi fun _ : Fin K_grp => grpDist) (fun xss => ∃ j ∈ (Finset.univ : Finset (Fin M)), bad_j j xss) :=
        le_antisymm
          (probEvent_mono _ fun xss ⟨j, hj⟩ => ⟨j, Finset.mem_univ j, hj⟩)
          (probEvent_mono _ fun xss ⟨j, _, hj⟩ => ⟨j, hj⟩)
      calc _ ≤ ∑ j : Fin M, probEvent (probProdPi fun _ : Fin K_grp => grpDist) (bad_j j) := hrew ▸ hbi
        _ ≤ ∑ _j : Fin M, (δ / (M : ℝ)) := Finset.sum_le_sum fun j _ => hper_j j
        _ = δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hMne]
    have hcomp := probEvent_compl (probProdPi fun _ : Fin K_grp => grpDist) (fun xss => ∃ j : Fin M, bad_j j xss)
    have hgood_prob : 1 - δ ≤ probEvent (probProdPi fun _ : Fin K_grp => grpDist)
        (fun xss => ∀ j : Fin M, ¬ bad_j j xss) := by
      have heq : probEvent (probProdPi fun _ : Fin K_grp => grpDist) (fun xss => ∀ j : Fin M, ¬ bad_j j xss) =
          probEvent (probProdPi fun _ : Fin K_grp => grpDist) (fun xss => ¬ ∃ j : Fin M, bad_j j xss) :=
        le_antisymm
          (probEvent_mono _ fun xss h ⟨j, hj⟩ => h j hj)
          (probEvent_mono _ fun xss h j hj => h ⟨j, hj⟩)
      rw [heq]; linarith
    refine hgood_prob.trans (probEvent_mono _ fun xss hgood b => ?_)
    dsimp only [E_ok, postMed, ePack]
    have hdiff : (∑ j : Fin M, β_mat b j * (lamH * realMedian (fun g : Fin K_grp =>
          (S_grp : ℝ)⁻¹ * ∑ s : Fin S_grp, localShadowEst (Q j) (xss g s)))) -
        (∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (Q j))) =
        ∑ j : Fin M, β_mat b j * (lamH * (realMedian (fun g : Fin K_grp =>
          (S_grp : ℝ)⁻¹ * ∑ s : Fin S_grp, localShadowEst (Q j) (xss g s)) -
          gradDir H ρ (pauliHerm (Q j)) / lamH)) := by
      rw [← Finset.sum_sub_distrib]
      have hlam_ne : lamH ≠ 0 := hlam.ne'
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_sub, mul_div_cancel₀ _ hlam_ne]; ring
    simp only [Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    rw [hdiff]
    calc |∑ j : Fin M, β_mat b j * (lamH * _)|
        ≤ ∑ j : Fin M, |β_mat b j * (lamH * _)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin M, |β_mat b j| * (lamH * η) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul, abs_of_pos hlam]
          have hle : |realMedian (fun g : Fin K_grp =>
              (S_grp : ℝ)⁻¹ * ∑ s : Fin S_grp, localShadowEst (Q j) (xss g s)) -
              gradDir H ρ (pauliHerm (Q j)) / lamH| ≤ η := not_lt.mp (hgood j)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hlam.le) (abs_nonneg _)
      _ = (∑ j : Fin M, |β_mat b j|) * (lamH * η) := by rw [← Finset.sum_mul]
      _ ≤ β * (lamH * η) := mul_le_mul_of_nonneg_right (hβ_row b) (by positivity)
      _ = ε := by
          dsimp only [η, L]
          have hβ0 : β ≠ 0 := by linarith
          have hlam_ne : lamH ≠ 0 := hlam.ne'
          field_simp [hβ0, hlam_ne, hε.ne']

/-- **Item 19 Concrete Mixed-State `Z`-Support Check (`item19_local_shadow_Z_support_check`):**
    Concrete `n = 2`, `H = X₀ I₁`, strictly mixed state `ρ = (3/4)|+y, 0⟩⟨+y, 0| + (1/4)|-y, 0⟩⟨-y, 0|`
    (`Tr(ρ²) = 5/8 < 1`), Pauli words `Q 0 = Z₀ I₁` (`wt = 1`, explicit `Z` support!) and `Q 1 = Z₀ X₁` (`wt = 2`),
    verifying:
    1. `ρ` is strictly mixed (`((ρ.m * ρ.m).trace).re = 5 / 8 < 1`);
    2. `axisMatchesPauli u (Q 0) = true ↔ u 0 = 2` (exact `Z`-axis match!);
    3. Exact nonzero derivative `gradDir H ρ (pauliHerm (Q 0)) = -(1 / 2) ≠ 0`;
    4. Exact unbiasedness `E[localShadowEst (Q 0)] = -(1 / 2)`;
    5. Exact second moments `E[(localShadowEst (Q 0))²] = 3` and `E[(localShadowEst (Q 1))²] = 9`;
    6. Instantiation of `thm_local_shadow_gradients` (`B = 1`) on this exact concrete system! -/
theorem item19_local_shadow_Z_support_check :
    let c : Fin 1 → ℝ := ![1]
    let P_H : Fin 1 → PauliString 2 := ![![Pauli1.X, Pauli1.I]]
    let hlam : 0 < ∑ l : Fin 1, |c l| := by simp [c]
    let H : HermitianMat (QubitVec 2) ℂ := (0 : ℝ) • 1 + ∑ l : Fin 1, c l • pauliHerm (P_H l)
    let Q : Fin 2 → PauliString 2 := ![![Pauli1.Z, Pauli1.I], ![Pauli1.Z, Pauli1.X]]
    let ketPosY0 : Ket (QubitVec 2) :=
      ⟨fun x => if x 1 = 0 then (if x 0 = 0 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) else 0, by
        have hsq : ((Real.sqrt 2 : ℝ)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
        have hn : ‖((Real.sqrt 2 : ℝ)⁻¹ : ℂ)‖ = (Real.sqrt 2 : ℝ)⁻¹ := by
          rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        let e : Qubit × Qubit ≃ QubitVec 2 :=
          { toFun := fun p => ![p.1, p.2], invFun := fun x => (x 0, x 1),
            left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun x => funext fun i => by fin_cases i <;> rfl }
        change ∑ x : QubitVec 2, ‖if x 1 = 0 then (if x 0 = 0 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) else 0‖ ^ 2 = 1
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          ↓reduceIte, one_ne_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
          norm_mul, Complex.norm_I, one_mul, hn, hsq]
        norm_num⟩
    let ketNegY0 : Ket (QubitVec 2) :=
      ⟨fun x => if x 1 = 0 then (if x 0 = 0 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else -(Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))) else 0, by
        have hsq : ((Real.sqrt 2 : ℝ)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
        have hn : ‖((Real.sqrt 2 : ℝ)⁻¹ : ℂ)‖ = (Real.sqrt 2 : ℝ)⁻¹ := by
          rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        let e : Qubit × Qubit ≃ QubitVec 2 :=
          { toFun := fun p => ![p.1, p.2], invFun := fun x => (x 0, x 1),
            left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun x => funext fun i => by fin_cases i <;> rfl }
        change ∑ x : QubitVec 2, ‖if x 1 = 0 then (if x 0 = 0 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else -(Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))) else 0‖ ^ 2 = 1
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          ↓reduceIte, one_ne_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
          norm_neg, norm_mul, Complex.norm_I, one_mul, hn, hsq]
        norm_num⟩
    let p34 : ProbDistribution Bool :=
      ProbDistribution.mk' (fun b => if b then 3 / 4 else 1 / 4)
        (fun b => by cases b <;> norm_num) (by rw [Fintype.sum_bool]; norm_num)
    let ρ_mix : MState (QubitVec 2) :=
      mixMState p34 (fun b => if b then MState.pure ketPosY0 else MState.pure ketNegY0)
    ((ρ_mix.m * ρ_mix.m).trace).re = 5 / 8 ∧
    (∀ u : Fin 2 → Fin 3, axisMatchesPauli u (Q 0) = true ↔ u 0 = 2) ∧
    gradDir H ρ_mix (pauliHerm (Q 0)) = -(1 / 2) ∧
    probExpect ((localShadowSingleShotPOVM c P_H hlam).measure ρ_mix) (localShadowEst (Q 0)) = -(1 / 2) ∧
    probExpect ((localShadowSingleShotPOVM c P_H hlam).measure ρ_mix) (fun s => (localShadowEst (Q 0) s) ^ 2) = 3 ∧
    probExpect ((localShadowSingleShotPOVM c P_H hlam).measure ρ_mix) (fun s => (localShadowEst (Q 1) s) ^ 2) = 9 ∧
    (∃ P : AdaptiveBatchProtocol (QubitVec 2) (Fin 2 → ℝ) 1,
      ∀ τ : P.Transcript, (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤ 55 * 9 * 16 * paperLog 8) := by
  intro c P_H hlam H Q ketPosY0 ketNegY0 p34 ρ_mix
  have hsum2 : ∀ f : QubitVec 2 → ℂ, ∑ x : QubitVec 2, f x =
      f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := fun f => by
    let e : Qubit × Qubit ≃ QubitVec 2 :=
      { toFun := fun p => ![p.1, p.2], invFun := fun x => (x 0, x 1),
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun x => funext fun i => by fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp [e, Fin.sum_univ_two, add_assoc]
  have hsq2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_inv, h2]
  have hsq2p : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [pow_two]; exact hsq2
  have hconj2 : (starRingEnd ℂ) ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  have hp34_t : (p34 true : ℝ) = 3 / 4 := rfl
  have hp34_f : (p34 false : ℝ) = 1 / 4 := rfl
  have hkp_val : ∀ x : QubitVec 2, ketPosY0 x =
      if x 1 = 0 then (if x 0 = 0 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) else 0 :=
    fun _ => rfl
  have hkn_val : ∀ x : QubitVec 2, ketNegY0 x =
      if x 1 = 0 then (if x 0 = 0 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else -(Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))) else 0 :=
    fun _ => rfl
  -- (1) Purity = 5/8 < 1 (strictly mixed!)
  have hpur : ((ρ_mix.m * ρ_mix.m).trace).re = 5 / 8 := by
    have hρ_ent : ∀ (a b : QubitVec 2),
        ρ_mix.m a b =
          if a 1 = 0 ∧ b 1 = 0 then
            if a 0 = b 0 then (2 : ℂ)⁻¹
            else if a 0 = 0 then -(4 : ℂ)⁻¹ * Complex.I
            else (4 : ℂ)⁻¹ * Complex.I
          else 0 := by
      intro a b
      dsimp only [ρ_mix]; rw [mixMState_m, Fintype.sum_bool]
      simp only [Matrix.add_apply, Matrix.smul_apply, hp34_t, hp34_f, ↓reduceIte, Bool.false_eq_true,
        smul_eq_mul, MState.pure_apply, hkp_val, hkn_val]
      by_cases ha1 : a 1 = 0
      · by_cases hb1 : b 1 = 0
        · simp only [ha1, hb1, and_self, ↓reduceIte]
          generalize a 0 = a0; generalize b 0 = b0
          fin_cases a0 <;> fin_cases b0 <;> simp <;> ring_nf <;> simp [hsq2p] <;> ring
        · simp [hb1]
      · simp [ha1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hsum2, hρ_ent,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [and_self, and_false, false_and, ↓reduceIte, one_ne_zero, zero_ne_one, mul_zero, add_zero]
    ring_nf; rw [Complex.I_sq]; norm_num
  -- (2) Explicit `Z`-axis match for `Q 0 = Z₀ I₁`
  have hmatch : ∀ u : Fin 2 → Fin 3, axisMatchesPauli u (Q 0) = true ↔ u 0 = 2 := by
    intro u
    simp only [axisMatchesPauli, decide_eq_true_eq]
    constructor
    · intro h
      have h0 := h 0 (by simp [Q])
      simp only [Q, Matrix.cons_val_zero] at h0
      generalize u 0 = a at h0 ⊢; fin_cases a <;> simp [pauli1OfAxis] at h0 ⊢
    · intro hu0 q hq
      fin_cases q
      · simp [hu0, Q, pauli1OfAxis]
      · simp [Q] at hq
  -- (3) Exact nonzero gradient `gradDir H ρ_mix (pauliHerm (Q 0)) = -1 / 2`
  have hgrad : gradDir H ρ_mix (pauliHerm (Q 0)) = -(1 / 2) := by
    have hH_eq : H = pauliHerm ![Pauli1.X, Pauli1.I] := by
      apply Subtype.ext; simp [H, c, P_H]
    have hcomm : hermCommutator (pauliHerm (Q 0)) H = -(pauliHerm ![Pauli1.Y, Pauli1.I]) := by
      rw [hH_eq]; apply Subtype.ext
      change (hermCommutator (pauliHerm (Q 0)) (pauliHerm ![Pauli1.X, Pauli1.I])).mat =
        (-(pauliHerm ![Pauli1.Y, Pauli1.I])).mat
      ext x y
      simp only [hermCommutator_mat, pauliHerm_mat, HermitianMat.mat_neg, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, hsum2, pauliMat_apply,
        Fin.prod_univ_two, Q, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      have hx : x = ![x 0, x 1] := funext fun i => by fin_cases i <;> rfl
      have hy : y = ![y 0, y 1] := funext fun i => by fin_cases i <;> rfl
      rw [hx, hy]; generalize x 0 = x0; generalize x 1 = x1; generalize y 0 = y0; generalize y 1 = y1
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
        simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        ring
    change ρ_mix.exp_val (hermCommutator (pauliHerm (Q 0)) H) = -(1 / 2)
    rw [hcomm, MState.exp_val, inner_neg_right]
    change -(ρ_mix.exp_val (pauliHerm ![Pauli1.Y, Pauli1.I])) = -(1 / 2)
    rw [neg_inj]
    dsimp only [ρ_mix]
    rw [mixMState_exp_val, Fintype.sum_bool]
    have hexp_pos : (MState.pure ketPosY0).exp_val (pauliHerm ![Pauli1.Y, Pauli1.I]) = 1 := by
      rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M, pauliHerm_mat]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hsum2, MState.pure_apply, hkp_val,
        pauliMat_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, one_ne_zero, zero_ne_one, pauli1Mat, Qubit.Y, Matrix.one_apply,
        mul_zero, zero_mul, add_zero, mul_one]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]
      simp only [map_mul, Complex.conj_I, hconj2]
      ring_nf; rw [Complex.I_sq, hsq2p]; norm_num
    have hexp_neg : (MState.pure ketNegY0).exp_val (pauliHerm ![Pauli1.Y, Pauli1.I]) = -1 := by
      rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M, pauliHerm_mat]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hsum2, MState.pure_apply, hkn_val,
        pauliMat_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, one_ne_zero, zero_ne_one, pauli1Mat, Qubit.Y, Matrix.one_apply,
        mul_zero, zero_mul, add_zero, mul_one]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]
      simp only [map_neg, map_mul, Complex.conj_I, hconj2]
      ring_nf; rw [Complex.I_sq, hsq2p]; norm_num
    simp only [hp34_t, hp34_f, ↓reduceIte, Bool.false_eq_true, hexp_pos, hexp_neg]; norm_num
  -- (4) & (5) Exact unbiasedness and second moments (`3` and `9`)
  have hunb : probExpect ((localShadowSingleShotPOVM c P_H hlam).measure ρ_mix) (localShadowEst (Q 0)) = -(1 / 2) := by
    rw [localShadowEst_expect_eq 0 c P_H hlam ρ_mix (Q 0)]
    have hlam1 : ∑ l : Fin 1, |c l| = 1 := by simp [c]
    rw [hlam1, div_one]; exact hgrad
  have hwt0 : pauliWeight (Q 0) = 1 := by
    unfold pauliWeight pauliSupport
    have heq : Finset.univ.filter (fun q : Fin 2 => Q 0 q ≠ Pauli1.I) = {0} := by
      ext q; fin_cases q <;> simp [Q]
    rw [heq]; rfl
  have hwt1 : pauliWeight (Q 1) = 2 := by
    unfold pauliWeight pauliSupport
    have heq : Finset.univ.filter (fun q : Fin 2 => Q 1 q ≠ Pauli1.I) = Finset.univ := by
      ext q; fin_cases q <;> simp [Q]
    rw [heq]; decide
  have hsq0 : probExpect ((localShadowSingleShotPOVM c P_H hlam).measure ρ_mix) (fun s => (localShadowEst (Q 0) s) ^ 2) = 3 := by
    rw [localShadowEst_sq_expect_eq c P_H hlam ρ_mix (Q 0), hwt0]; norm_num
  have hsq1 : probExpect ((localShadowSingleShotPOVM c P_H hlam).measure ρ_mix) (fun s => (localShadowEst (Q 1) s) ^ 2) = 9 := by
    rw [localShadowEst_sq_expect_eq c P_H hlam ρ_mix (Q 1), hwt1]; norm_num
  -- (6) Instantiate `thm_local_shadow_gradients` on `(H, Q, ρ_mix)` (`w = 2, β = 1, ε = 1/4, δ = 1/4`)!
  let β_id : Fin 2 → Fin 2 → ℝ := fun b j => if b = j then 1 else 0
  have hβ_row : ∀ b : Fin 2, ∑ j : Fin 2, |β_id b j| ≤ 1 := fun b => by
    fin_cases b <;> simp [β_id, Fin.sum_univ_two]
  have hwt_le : ∀ j : Fin 2, pauliWeight (Q j) ≤ 2 := fun j => pauliWeight_le_n (Q j)
  obtain ⟨P_ls, hcp_ls, _⟩ := thm_local_shadow_gradients (M := 2) (w := 2) (B_tied := 2)
    (by omega) 0 c P_H hlam Q hwt_le β_id le_rfl hβ_row
    (ε := 1 / 4) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hpur, hmatch, hgrad, hunb, hsq0, hsq1, ⟨P_ls, fun τ => ?_⟩⟩
  have h := hcp_ls τ
  have hlam1 : ∑ l : Fin 1, |c l| = 1 := by simp [c]
  rw [hlam1] at h
  norm_num at h ⊢
  exact h

end Item19TrialCopiesAndLocalShadows

end WUP.ADAPTGradients
