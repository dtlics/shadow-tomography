import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import WUP.ADAPTGradients.RecycledCalCore

/-!
# Computable `RAMComp` Machin `π`, Contractive Fixed-Point `sin`, and Calibration Ratio (`WUP.ADAPTGradients.RecycledCalTrig`)

Supporting module for `WUP.ADAPTGradients.RecycledCalAndL1` (**Item 10 + R6**): provides
100% computable `RAMComp` evaluation (zero RAM accesses, zero `noncomputable` on executable defs,
zero exact real `sin` ratios) of `arctan(1/q)`, `π` (via Machin's formula), `sin`, and
`calibRatio k t̂ = sin(π t̂) / sin(π k t̂)` with provable error `≤ 2048 * S / 2^S` and
polynomial bit-operation bounds `≤ 600 * (S + 1) * W^2`.
-/

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: Pure Calculus Bounds & Computable `RAMComp` Evaluation of `π`, `sin`, `calibRatio` -/

section ComputableTrigAndCalibRatio

/-! ### 1A. Pure Calculus Identities (`machin_pi_identity`, `arctan`, `sin`, `calibRatio 3 (1/8)`) -/

private lemma tan_add_of_cos_ne_zero {x y : ℝ} (hx : Real.cos x ≠ 0) (hy : Real.cos y ≠ 0)
    (hxy : 1 - Real.tan x * Real.tan y ≠ 0) :
    Real.tan (x + y) = (Real.tan x + Real.tan y) / (1 - Real.tan x * Real.tan y) := by
  rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, Real.tan_eq_sin_div_cos,
    Real.tan_eq_sin_div_cos]
  have hcos : Real.cos x * Real.cos y - Real.sin x * Real.sin y ≠ 0 := by
    intro h0
    apply hxy
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hx, hy]
    linarith
  field_simp [hx, hy, hcos]

private lemma tan_sub_of_cos_ne_zero {x y : ℝ} (hx : Real.cos x ≠ 0) (hy : Real.cos y ≠ 0)
    (hxy : 1 + Real.tan x * Real.tan y ≠ 0) :
    Real.tan (x - y) = (Real.tan x - Real.tan y) / (1 + Real.tan x * Real.tan y) := by
  rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, Real.tan_eq_sin_div_cos,
    Real.tan_eq_sin_div_cos]
  have hcos : Real.cos x * Real.cos y + Real.sin x * Real.sin y ≠ 0 := by
    intro h0
    apply hxy
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hx, hy]
    linarith
  field_simp [hx, hy, hcos]

/-- Exact Machin identity `Real.pi / 4 = 4 * Real.arctan (1 / 5) - Real.arctan (1 / 239)`. -/
theorem machin_pi_identity :
    Real.pi / 4 = 4 * Real.arctan (1 / 5 : ℝ) - Real.arctan (1 / 239 : ℝ) := by
  set α : ℝ := Real.arctan (1 / 5 : ℝ)
  set β : ℝ := Real.arctan (1 / 239 : ℝ)
  have hα_pos : 0 < α := Real.arctan_pos.mpr (by norm_num)
  have hα_lt : α < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono (by norm_num)
  have hβ_pos : 0 < β := Real.arctan_pos.mpr (by norm_num)
  have hβ_lt : β < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono (by norm_num)
  have hcosα : Real.cos α ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  have htanα : Real.tan α = 1 / 5 := Real.tan_arctan _
  have htan2α : Real.tan (2 * α) = 5 / 12 := by
    rw [two_mul, tan_add_of_cos_ne_zero hcosα hcosα (by rw [htanα]; norm_num), htanα]
    norm_num
  have h2α_mem : 2 * α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have h2α_eq : 2 * α = Real.arctan (5 / 12 : ℝ) := by
    rw [← htan2α, Real.arctan_tan h2α_mem.1 h2α_mem.2]
  have h2α_lt : 2 * α < Real.pi / 4 := by
    rw [h2α_eq, ← Real.arctan_one]
    exact Real.arctan_strictMono (by norm_num)
  have hcos2α : Real.cos (2 * α) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo h2α_mem).ne'
  have htan4α : Real.tan (4 * α) = 120 / 119 := by
    rw [show (4 : ℝ) * α = 2 * α + 2 * α by ring,
      tan_add_of_cos_ne_zero hcos2α hcos2α (by rw [htan2α]; norm_num), htan2α]
    norm_num
  have h4α_mem : 4 * α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos4α : Real.cos (4 * α) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo h4α_mem).ne'
  have hβ_mem : β ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcosβ : Real.cos β ≠ 0 := (Real.cos_pos_of_mem_Ioo hβ_mem).ne'
  have htanβ : Real.tan β = 1 / 239 := Real.tan_arctan _
  have htan_diff : Real.tan (4 * α - β) = 1 := by
    rw [tan_sub_of_cos_ne_zero hcos4α hcosβ (by rw [htan4α, htanβ]; norm_num), htan4α, htanβ]
    norm_num
  have hdiff_mem : 4 * α - β ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hfin := Real.arctan_tan hdiff_mem.1 hdiff_mem.2
  rw [htan_diff, Real.arctan_one] at hfin
  exact hfin

/-- Elementary monotone-barrier integration bound: if `f 0 = 0` and `|f' t| ≤ C * t ^ k` on `[0, x]`
    (`x ≥ 0`), then `|f x| ≤ C * x ^ (k + 1) / (k + 1)`. -/
private lemma abs_le_of_deriv_le_pow {f f' : ℝ → ℝ} {C x : ℝ} {k : ℕ}
    (hx : 0 ≤ x) (hf0 : f 0 = 0)
    (hderiv : ∀ t ∈ Set.Icc 0 x, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Set.Icc 0 x, |f' t| ≤ C * t ^ k) :
    |f x| ≤ C * x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  let g : ℝ → ℝ := fun t => C * t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
  have hg_d : ∀ t : ℝ, HasDerivAt g (C * t ^ k) t := fun t => by
    have hp : HasDerivAt (fun u : ℝ => u ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
      simpa using hasDerivAt_pow (k + 1) t
    have h1 := (hp.const_mul C).div_const ((k + 1 : ℕ) : ℝ)
    refine h1.congr_deriv ?_
    field_simp [hk1.ne']
  have hg0 : g 0 = 0 := by simp [g]
  have hupper : f x ≤ g x := by
    let h : ℝ → ℝ := fun t => g t - f t
    have hh_d : ∀ t ∈ Set.Icc 0 x, HasDerivAt h (C * t ^ k - f' t) t :=
      fun t ht => (hg_d t).sub (hderiv t ht)
    have hmono : MonotoneOn h (Set.Icc 0 x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t ht => (hh_d t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hh_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hh_d t ht').deriv]
          linarith [(abs_le.mp (hbound t ht')).2])
    have hle := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    dsimp only [h] at hle
    linarith [hf0, hg0]
  have hlower : -g x ≤ f x := by
    let h : ℝ → ℝ := fun t => g t + f t
    have hh_d : ∀ t ∈ Set.Icc 0 x, HasDerivAt h (C * t ^ k + f' t) t :=
      fun t ht => (hg_d t).add (hderiv t ht)
    have hmono : MonotoneOn h (Set.Icc 0 x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t ht => (hh_d t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hh_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hh_d t ht').deriv]
          linarith [(abs_le.mp (hbound t ht')).1])
    have hle := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    dsimp only [h] at hle
    linarith [hf0, hg0]
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Truncated Taylor error bound for `Real.arctan u` on `u ≥ 0`:
    `|arctan u - ∑ j < N, (-1)^j * u^(2j+1) / (2j+1)| ≤ u^(2N+1)`. -/
theorem arctan_taylor_err_le (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |Real.arctan u - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)| ≤
      u ^ (2 * N + 1) := by
  let f : ℝ → ℝ := fun t =>
    Real.arctan t - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)
  let f' : ℝ → ℝ := fun t => (-(t ^ 2)) ^ N / (1 + t ^ 2)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Set.Icc 0 u, HasDerivAt f (f' t) t := by
    intro t _
    have hsum_d : HasDerivAt
        (fun s : ℝ => ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * s ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
        (∑ j ∈ Finset.range N, (-(t ^ 2)) ^ j) t := by
      have hterm : ∀ j ∈ Finset.range N, HasDerivAt
          (fun s : ℝ => (-1 : ℝ) ^ j * s ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
          ((-(t ^ 2)) ^ j) t := by
        intro j _
        have hpos : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hp : HasDerivAt (fun s : ℝ => s ^ (2 * j + 1))
            (((2 * j + 1 : ℕ) : ℝ) * t ^ (2 * j)) t := by
          simpa using hasDerivAt_pow (2 * j + 1) t
        refine ((hp.const_mul ((-1 : ℝ) ^ j)).div_const ((2 * j + 1 : ℕ) : ℝ)).congr_deriv ?_
        have hpow : (-(t ^ 2)) ^ j = (-1 : ℝ) ^ j * t ^ (2 * j) := by
          rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
        rw [hpow]; field_simp [hpos.ne']
      simpa using HasDerivAt.fun_sum hterm
    have hsub := (Real.hasDerivAt_arctan t).sub hsum_d
    refine hsub.congr_deriv ?_
    have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have hgeom : (∑ j ∈ Finset.range N, (-(t ^ 2)) ^ j) * (1 + t ^ 2) = 1 - (-(t ^ 2)) ^ N := by
      have hg := geom_sum_mul (-(t ^ 2)) N
      linarith
    dsimp only [f']
    rw [eq_div_iff hpos.ne', sub_mul, one_div_mul_cancel hpos.ne', hgeom]
    ring
  have hbd : ∀ t ∈ Set.Icc 0 u, |f' t| ≤ 1 * t ^ (2 * N) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    dsimp only [f']
    have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have hge1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith
    rw [abs_div, abs_of_pos hpos, abs_pow, abs_neg, abs_of_nonneg (sq_nonneg t), ← pow_mul, one_mul]
    exact div_le_self (by positivity) hge1
  have hres := abs_le_of_deriv_le_pow hu hf0 hderiv hbd
  have hdiv_le : 1 * u ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ) ≤ u ^ (2 * N + 1) := by
    rw [one_mul]
    exact div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ 2 * N + 1 by omega))
  exact hres.trans hdiv_le

/-- Simultaneous Taylor remainder bounds for `sin` and `cos` on `x ≥ 0`:
    `|cos x - ∑_{j < m} (-1)^j x^{2j}/(2j)!| ≤ x^(2m)/(2m)!` and
    `|sin x - ∑_{j < m} (-1)^j x^{2j+1}/(2j+1)!| ≤ x^(2m+1)/(2m+1)!`. -/
theorem sin_cos_taylor_err_le : ∀ (m : ℕ) {x : ℝ}, 0 ≤ x →
    |Real.cos x - ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * x ^ (2 * j) / ((Nat.factorial (2 * j) : ℕ) : ℝ)| ≤
      x ^ (2 * m) / ((Nat.factorial (2 * m) : ℕ) : ℝ) ∧
    |Real.sin x - ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((Nat.factorial (2 * j + 1) : ℕ) : ℝ)| ≤
      x ^ (2 * m + 1) / ((Nat.factorial (2 * m + 1) : ℕ) : ℝ)
  | 0, x, hx => by
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, mul_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one]
      exact ⟨Real.abs_cos_le_one x, (Real.abs_sin_le_abs).trans_eq (abs_of_nonneg hx)⟩
  | m + 1, x, hx => by
      have hcos_succ : ∀ {y : ℝ}, 0 ≤ y →
          |Real.cos y - ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * y ^ (2 * j) / ((Nat.factorial (2 * j) : ℕ) : ℝ)| ≤
            y ^ (2 * (m + 1)) / ((Nat.factorial (2 * (m + 1)) : ℕ) : ℝ) := by
        intro y hy
        let f : ℝ → ℝ := fun t =>
          Real.cos t - ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * t ^ (2 * j) / ((Nat.factorial (2 * j) : ℕ) : ℝ)
        let f' : ℝ → ℝ := fun t =>
          -(Real.sin t - ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * t ^ (2 * j + 1) / ((Nat.factorial (2 * j + 1) : ℕ) : ℝ))
        have hf0 : f 0 = 0 := by
          dsimp only [f]
          rw [Finset.sum_range_succ']
          simp
        have hderiv : ∀ t ∈ Set.Icc 0 y, HasDerivAt f (f' t) t := by
          intro t _
          have hsum_eq : (fun s : ℝ => ∑ j ∈ Finset.range (m + 1),
                (-1 : ℝ) ^ j * s ^ (2 * j) / ((Nat.factorial (2 * j) : ℕ) : ℝ)) =
              fun s => (∑ j ∈ Finset.range m,
                (-1 : ℝ) ^ (j + 1) * s ^ (2 * j + 2) / ((Nat.factorial (2 * j + 2) : ℕ) : ℝ)) + 1 := by
            funext s
            rw [Finset.sum_range_succ']
            simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
            congr 1
          have hsum_d : HasDerivAt
              (fun s : ℝ => ∑ j ∈ Finset.range (m + 1),
                (-1 : ℝ) ^ j * s ^ (2 * j) / ((Nat.factorial (2 * j) : ℕ) : ℝ))
              (∑ j ∈ Finset.range m,
                -((-1 : ℝ) ^ j * t ^ (2 * j + 1) / ((Nat.factorial (2 * j + 1) : ℕ) : ℝ))) t := by
            rw [hsum_eq]
            have hterm : ∀ j ∈ Finset.range m, HasDerivAt
                (fun s : ℝ => (-1 : ℝ) ^ (j + 1) * s ^ (2 * j + 2) / ((Nat.factorial (2 * j + 2) : ℕ) : ℝ))
                (-((-1 : ℝ) ^ j * t ^ (2 * j + 1) / ((Nat.factorial (2 * j + 1) : ℕ) : ℝ))) t := by
              intro j _
              have hp : HasDerivAt (fun s : ℝ => s ^ (2 * j + 2))
                  (((2 * j + 2 : ℕ) : ℝ) * t ^ (2 * j + 1)) t := by
                simpa using hasDerivAt_pow (2 * j + 2) t
              refine ((hp.const_mul ((-1 : ℝ) ^ (j + 1))).div_const ((Nat.factorial (2 * j + 2) : ℕ) : ℝ)).congr_deriv ?_
              have hfac : ((Nat.factorial (2 * j + 2) : ℕ) : ℝ) =
                  ((2 * j + 2 : ℕ) : ℝ) * ((Nat.factorial (2 * j + 1) : ℕ) : ℝ) := by
                exact_mod_cast Nat.factorial_succ (2 * j + 1)
              have hfac1 : (0 : ℝ) < ((Nat.factorial (2 * j + 1) : ℕ) : ℝ) :=
                Nat.cast_pos.mpr (Nat.factorial_pos _)
              have h2j2 : (0 : ℝ) < ((2 * j + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
              rw [hfac, pow_succ]
              field_simp [hfac1.ne', h2j2.ne']
            exact ((HasDerivAt.fun_sum hterm).add (hasDerivAt_const t (1 : ℝ))).congr_deriv (by simp)
          refine ((Real.hasDerivAt_cos t).sub hsum_d).congr_deriv ?_
          dsimp only [f']
          rw [Finset.sum_neg_distrib]; ring
        have hbd : ∀ t ∈ Set.Icc 0 y, |f' t| ≤ (1 / ((Nat.factorial (2 * m + 1) : ℕ) : ℝ)) * t ^ (2 * m + 1) := by
          intro t ht
          dsimp only [f']
          rw [abs_neg, one_div_mul_eq_div]
          exact (sin_cos_taylor_err_le m ht.1).2
        have hres := abs_le_of_deriv_le_pow hy hf0 hderiv hbd
        refine hres.trans_eq ?_
        have hfac : ((Nat.factorial (2 * (m + 1)) : ℕ) : ℝ) =
            ((2 * m + 2 : ℕ) : ℝ) * ((Nat.factorial (2 * m + 1) : ℕ) : ℝ) := by
          have : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
          rw [this]; exact_mod_cast Nat.factorial_succ (2 * m + 1)
        have h2m2 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
        rw [hfac, h2m2]; ring
      have hsin_succ :
          |Real.sin x - ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((Nat.factorial (2 * j + 1) : ℕ) : ℝ)| ≤
            x ^ (2 * (m + 1) + 1) / ((Nat.factorial (2 * (m + 1) + 1) : ℕ) : ℝ) := by
        let f : ℝ → ℝ := fun t =>
          Real.sin t - ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * t ^ (2 * j + 1) / ((Nat.factorial (2 * j + 1) : ℕ) : ℝ)
        let f' : ℝ → ℝ := fun t =>
          Real.cos t - ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * t ^ (2 * j) / ((Nat.factorial (2 * j) : ℕ) : ℝ)
        have hf0 : f 0 = 0 := by simp [f]
        have hderiv : ∀ t ∈ Set.Icc 0 x, HasDerivAt f (f' t) t := by
          intro t _
          have hterm : ∀ j ∈ Finset.range (m + 1), HasDerivAt
              (fun s : ℝ => (-1 : ℝ) ^ j * s ^ (2 * j + 1) / ((Nat.factorial (2 * j + 1) : ℕ) : ℝ))
              ((-1 : ℝ) ^ j * t ^ (2 * j) / ((Nat.factorial (2 * j) : ℕ) : ℝ)) t := by
            intro j _
            have hp : HasDerivAt (fun s : ℝ => s ^ (2 * j + 1))
                (((2 * j + 1 : ℕ) : ℝ) * t ^ (2 * j)) t := by
              simpa using hasDerivAt_pow (2 * j + 1) t
            refine ((hp.const_mul ((-1 : ℝ) ^ j)).div_const ((Nat.factorial (2 * j + 1) : ℕ) : ℝ)).congr_deriv ?_
            have hfac : ((Nat.factorial (2 * j + 1) : ℕ) : ℝ) =
                ((2 * j + 1 : ℕ) : ℝ) * ((Nat.factorial (2 * j) : ℕ) : ℝ) := by
              exact_mod_cast Nat.factorial_succ (2 * j)
            have hfac0 : (0 : ℝ) < ((Nat.factorial (2 * j) : ℕ) : ℝ) :=
              Nat.cast_pos.mpr (Nat.factorial_pos _)
            have h2j1 : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [hfac]; field_simp [hfac0.ne', h2j1.ne']
          exact (Real.hasDerivAt_sin t).sub (by simpa using HasDerivAt.fun_sum hterm)
        have hbd : ∀ t ∈ Set.Icc 0 x,
            |f' t| ≤ (1 / ((Nat.factorial (2 * (m + 1)) : ℕ) : ℝ)) * t ^ (2 * (m + 1)) := by
          intro t ht
          rw [one_div_mul_eq_div]
          exact hcos_succ ht.1
        have hres := abs_le_of_deriv_le_pow hx hf0 hderiv hbd
        refine hres.trans_eq ?_
        have hfac : ((Nat.factorial (2 * (m + 1) + 1) : ℕ) : ℝ) =
            ((2 * (m + 1) + 1 : ℕ) : ℝ) * ((Nat.factorial (2 * (m + 1)) : ℕ) : ℝ) := by
          exact_mod_cast Nat.factorial_succ (2 * (m + 1))
        rw [hfac]; ring
      exact ⟨hcos_succ hx, hsin_succ⟩

/-- Helper decay bound: `3 ^ (2 * M + 1) / (2 * M + 1)! ≤ 1 / 2 ^ M` for all `M ≥ 12`. -/
lemma three_pow_div_fact_le_inv_two_pow : ∀ M : ℕ, 12 ≤ M →
    (3 : ℝ) ^ (2 * M + 1) / ((Nat.factorial (2 * M + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ M := by
  intro M hM
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction k with
  | zero =>
      simp only [add_zero]
      have hnum : (3 : ℝ) ^ 25 = 847288609443 := by norm_num
      have hden : ((Nat.factorial 25 : ℕ) : ℝ) ≥ 10 ^ 18 := by
        have h10 : 10 ^ 18 ≤ Nat.factorial 25 := by decide
        exact_mod_cast h10
      have h212 : (2 : ℝ) ^ 12 = 4096 := by norm_num
      rw [hnum, h212, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by norm_num)]
      linarith
  | succ k ih =>
      have hstep_fac : ((Nat.factorial (2 * (12 + (k + 1)) + 1) : ℕ) : ℝ) =
          ((2 * (12 + k) + 3 : ℕ) : ℝ) * ((2 * (12 + k) + 2 : ℕ) : ℝ) *
            ((Nat.factorial (2 * (12 + k) + 1) : ℕ) : ℝ) := by
        have h1 : 2 * (12 + (k + 1)) + 1 = (2 * (12 + k) + 2) + 1 := by ring
        have h2 : 2 * (12 + k) + 2 = (2 * (12 + k) + 1) + 1 := by ring
        rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
        push_cast; ring
      have hpow : (3 : ℝ) ^ (2 * (12 + (k + 1)) + 1) = 9 * (3 : ℝ) ^ (2 * (12 + k) + 1) := by
        have : 2 * (12 + (k + 1)) + 1 = (2 * (12 + k) + 1) + 2 := by ring
        rw [this, pow_add]; ring
      have hfac_pos : (0 : ℝ) < ((Nat.factorial (2 * (12 + k) + 1) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hratio : (9 : ℝ) / (((2 * (12 + k) + 3 : ℕ) : ℝ) * ((2 * (12 + k) + 2 : ℕ) : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hge : (26 : ℝ) ≤ ((2 * (12 + k) + 2 : ℕ) : ℝ) := by exact_mod_cast (show 26 ≤ 2 * (12 + k) + 2 by omega)
        have hge2 : (27 : ℝ) ≤ ((2 * (12 + k) + 3 : ℕ) : ℝ) := by exact_mod_cast (show 27 ≤ 2 * (12 + k) + 3 by omega)
        nlinarith
      rw [hpow, hstep_fac, show 12 + (k + 1) = (12 + k) + 1 by ring, pow_succ]
      calc 9 * (3 : ℝ) ^ (2 * (12 + k) + 1) /
            (((2 * (12 + k) + 3 : ℕ) : ℝ) * ((2 * (12 + k) + 2 : ℕ) : ℝ) *
              ((Nat.factorial (2 * (12 + k) + 1) : ℕ) : ℝ))
          = (9 / (((2 * (12 + k) + 3 : ℕ) : ℝ) * ((2 * (12 + k) + 2 : ℕ) : ℝ))) *
              ((3 : ℝ) ^ (2 * (12 + k) + 1) / ((Nat.factorial (2 * (12 + k) + 1) : ℕ) : ℝ)) := by ring
        _ ≤ (1 / 2) * ((1 : ℝ) / (2 : ℝ) ^ (12 + k)) :=
            mul_le_mul hratio (ih (by omega)) (by positivity) (by norm_num)
        _ = (1 : ℝ) / ((2 : ℝ) ^ (12 + k) * 2) := by ring

/-- **Exact R6 Algebraic Identity (`calibRatio 3 (1 / 8) = √2 - 1`):**
    At folded phase `t̂ = 1/8` and odd amplification order `k = 3`,
    `sin(π/8) / sin(3π/8) = tan(π/8) = √2 - 1`! -/
theorem calibRatio_three_eighth_eq_sqrt2_sub_one :
    calibRatio 3 (1 / 8 : ℝ) = Real.sqrt 2 - 1 := by
  unfold calibRatio
  have h38 : Real.pi * ((3 : ℕ) : ℝ) * (1 / 8 : ℝ) = Real.pi / 2 - Real.pi / 8 := by push_cast; ring
  have h18 : Real.pi * (1 / 8 : ℝ) = Real.pi / 8 := by ring
  rw [h38, h18, Real.sin_pi_div_two_sub]
  have hsin_pos : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hcos2 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsq_sin : Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
    have hd := Real.cos_two_mul' (Real.pi / 8)
    have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    rw [h2, hcos2] at hd
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi / 8)
    linarith
  have hsq_cos : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi / 8)
    linarith
  have hsq_eq : (Real.sin (Real.pi / 8) / Real.cos (Real.pi / 8)) ^ 2 = (Real.sqrt 2 - 1) ^ 2 := by
    rw [div_pow, hsq_sin, hsq_cos]
    have hpos : (0 : ℝ) < (2 + Real.sqrt 2) / 4 := by positivity
    rw [div_eq_iff hpos.ne']
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [h2]
  have hnn1 : 0 ≤ Real.sin (Real.pi / 8) / Real.cos (Real.pi / 8) := div_nonneg hsin_pos.le hcos_pos.le
  have hnn2 : 0 ≤ Real.sqrt 2 - 1 := by linarith
  nlinarith [hsq_eq, hnn1, hnn2]

/-! ### 1B. Clean `rfl` Bridge Lemmas for `RAMComp` Pure-Gate Primitives & Bit-Wire Helpers -/

private lemma ramBinDivMod_val (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramBinDivMod w a b).val = (binDivMod w a b).val := rfl
private lemma ramBinDivMod_cost (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramBinDivMod w a b).cost = RAMCost.ofBits (binDivMod w a b).steps := rfl
private lemma ramRippleAdd_val (w : ℕ) (a b : BitWord w) (c : Bool) :
    (RAMComp.ramRippleAdd w a b c).val = (rippleAdd w a b c).val := rfl
private lemma ramRippleAdd_cost (w : ℕ) (a b : BitWord w) (c : Bool) :
    (RAMComp.ramRippleAdd w a b c).cost = RAMCost.ofBits (rippleAdd w a b c).steps := rfl
private lemma ramRippleSub_val (w : ℕ) (a b : BitWord w) (c : Bool) :
    (RAMComp.ramRippleSub w a b c).val = (rippleSub w a b c).val := rfl
private lemma ramRippleSub_cost (w : ℕ) (a b : BitWord w) (c : Bool) :
    (RAMComp.ramRippleSub w a b c).cost = RAMCost.ofBits (rippleSub w a b c).steps := rfl
private lemma ramWordMux_val (w : ℕ) (sel : Bool) (a b : BitWord w) :
    (RAMComp.ramWordMux w sel a b).val = (wordMux w sel a b).val := rfl
private lemma ramWordMux_cost (w : ℕ) (sel : Bool) (a b : BitWord w) :
    (RAMComp.ramWordMux w sel a b).cost = RAMCost.ofBits (wordMux w sel a b).steps := rfl
private lemma ramShiftAddMul_val (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramShiftAddMul w a b).val = (shiftAddMul w a b).val := rfl
private lemma ramShiftAddMul_cost (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramShiftAddMul w a b).cost = RAMCost.ofBits (shiftAddMul w a b).steps := rfl
private lemma ramIntSub_val (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramIntSub w a b).val = (intSub w a b).val := rfl
private lemma ramIntSub_cost (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramIntSub w a b).cost = RAMCost.ofBits (intSub w a b).steps := rfl
private lemma ramIntAdd_val (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramIntAdd w a b).val = (intAdd w a b).val := rfl
private lemma ramIntAdd_cost (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramIntAdd w a b).cost = RAMCost.ofBits (intAdd w a b).steps := rfl
private lemma ramIntMul_val (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramIntMul w a b).val = (intMul w a b).val := rfl
private lemma ramIntMul_cost (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramIntMul w a b).cost = RAMCost.ofBits (intMul w a b).steps := rfl
private lemma ramIntCmp_val (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramIntCmp w a b).val = (intCmp w a b).val := rfl
private lemma ramIntCmp_cost (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramIntCmp w a b).cost = RAMCost.ofBits (intCmp w a b).steps := rfl
private lemma ramBitCmp_val (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramBitCmp w a b).val = (bitCmp w a b).val := rfl
private lemma ramBitCmp_cost (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramBitCmp w a b).cost = RAMCost.ofBits (bitCmp w a b).steps := rfl

private lemma iter_ramZero {α : Type} :
    ∀ (t : ℕ) (init : α) (step : Fin t → α → RAMComp α),
      (∀ i st, (step i st).cost.ramReads = 0 ∧ (step i st).cost.ramWrites = 0 ∧
        (step i st).cost.ramBitCost = 0) →
      (RAMComp.iter t init step).cost.ramReads = 0 ∧
      (RAMComp.iter t init step).cost.ramWrites = 0 ∧
      (RAMComp.iter t init step).cost.ramBitCost = 0
  | 0, _, _, _ => ⟨rfl, rfl, rfl⟩
  | t + 1, init, step, hstep => by
      have h1 := iter_ramZero t init (fun i => step i.castSucc) (fun i st => hstep i.castSucc st)
      have h2 := hstep (Fin.last t) (RAMComp.iter t init (fun i => step i.castSucc)).val
      simp only [RAMComp.iter, RAMComp.bind_cost, RAMCost.add_ramReads, RAMCost.add_ramWrites,
        RAMCost.add_ramBitCost, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, add_zero, and_self]

/-- Any set bit `x k = true` contributes at least `2 ^ k.val` to `wordToNat x`. -/
private lemma bit_true_pow_le_wordToNat : ∀ {w : ℕ} (x : BitWord w) (k : Fin w),
    x k = true → 2 ^ k.val ≤ wordToNat x
  | 0, _, k, _ => k.elim0
  | w + 1, x, k, hk => by
      refine Fin.cases ?_ ?_ k hk
      · intro h0
        change 2 ^ 0 ≤ (x 0).toNat + 2 * wordToNat (fun i : Fin w => x i.succ)
        rw [h0]; simp
      · intro j hj
        have ih := bit_true_pow_le_wordToNat (fun i : Fin w => x i.succ) j hj
        change 2 ^ (j.val + 1) ≤ (x 0).toNat + 2 * wordToNat (fun i : Fin w => x i.succ)
        rw [pow_succ']
        omega

/-- Zero-gate fixed-wire unsigned bit-width truncation / zero-extension (`BitWord w₁ → BitWord w₂`). -/
def wireResizeWord {w₁ : ℕ} (w₂ : ℕ) (x : BitWord w₁) : BitWord w₂ :=
  fun i => if h : i.val < w₁ then x ⟨i.val, h⟩ else false

/-- Zero-gate fixed-wire unsigned right shift by `sh` bits (`x ↦ ⌊x / 2^sh⌋`). -/
def wireShiftRight {w₁ : ℕ} (w₂ sh : ℕ) (x : BitWord w₁) : BitWord w₂ :=
  fun i => if h : i.val + sh < w₁ then x ⟨i.val + sh, h⟩ else false

/-- Zero-gate fixed-wire unsigned left shift by `sh` bits (`x ↦ x * 2^sh`). -/
def wireShiftLeft {w₁ : ℕ} (w₂ sh : ℕ) (x : BitWord w₁) : BitWord w₂ :=
  fun i => if _h1 : i.val < sh then false
           else if h2 : i.val - sh < w₁ then x ⟨i.val - sh, h2⟩ else false

lemma wordToNat_wireResize_of_le {w₁ w₂ : ℕ} (hle : w₁ ≤ w₂) (x : BitWord w₁) :
    wordToNat (wireResizeWord w₂ x) = wordToNat x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero =>
      congr 1; funext i; simp [wireResizeWord]
  | succ d ih =>
      have hsnoc : wireResizeWord (w₁ + (d + 1)) x =
          snocBit (wireResizeWord (w₁ + d) x) false := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [wireResizeWord, snocBit, Fin.val_last]
          have hnot : ¬ (w₁ + d < w₁) := by omega
          simp [hnot]
        · intro j; simp [wireResizeWord, snocBit]
      rw [hsnoc, wordToNat_snocBit, ih (by omega)]; simp

lemma wordToNat_wireResize_of_lt {w₁ w₂ : ℕ} (x : BitWord w₁) (hfit : wordToNat x < 2 ^ w₂) :
    wordToNat (wireResizeWord w₂ x) = wordToNat x := by
  by_cases hle : w₁ ≤ w₂
  · exact wordToNat_wireResize_of_le hle x
  · have hge : w₂ ≤ w₁ := by omega
    have heq : wireResizeWord w₁ (wireResizeWord w₂ x) = x := by
      funext k
      simp only [wireResizeWord]
      by_cases hk : k.val < w₂
      · simp [hk]
      · simp only [hk, ↓reduceDIte]; symm
        by_contra hne
        have htrue : x k = true := by cases h : x k <;> simp_all
        have h1 := bit_true_pow_le_wordToNat x k htrue
        have h2 : 2 ^ w₂ ≤ 2 ^ k.val := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    calc wordToNat (wireResizeWord w₂ x)
        = wordToNat (wireResizeWord w₁ (wireResizeWord w₂ x)) := (wordToNat_wireResize_of_le hge _).symm
      _ = wordToNat x := by rw [heq]

lemma wordToNat_wireShiftRight_exact {w₁ w₂ sh : ℕ} (x : BitWord w₁)
    (hfit : w₁ ≤ w₂ + sh) :
    wordToNat (wireShiftRight w₂ sh x) = wordToNat x / 2 ^ sh := by
  induction sh generalizing w₁ x with
  | zero =>
      simp only [pow_zero, Nat.div_one]
      have heq : wireShiftRight w₂ 0 x = wireResizeWord w₂ x := by
        funext i; simp [wireShiftRight, wireResizeWord]
      rw [heq, wordToNat_wireResize_of_le (by omega)]
  | succ sh ih =>
      cases w₁ with
      | zero =>
          have h0 : wireShiftRight w₂ (sh + 1) x = zeroWord w₂ := by
            funext i; simp [wireShiftRight, zeroWord]
          rw [h0, wordToNat_zeroWord]
          have hx0 : wordToNat x = 0 := rfl
          rw [hx0, Nat.zero_div]
      | succ w₁' =>
          have htail : wireShiftRight w₂ (sh + 1) x =
              wireShiftRight w₂ sh (fun i : Fin w₁' => x i.succ) := by
            funext i
            simp only [wireShiftRight]
            by_cases h : i.val + sh < w₁'
            · have h' : i.val + (sh + 1) < w₁' + 1 := by omega
              simp only [h, h', ↓reduceDIte]
              congr 1
            · have h' : ¬ (i.val + (sh + 1) < w₁' + 1) := by omega
              simp [h, h']
          rw [htail, ih (fun i : Fin w₁' => x i.succ) (by omega)]
          have hx : wordToNat x = (x 0).toNat + 2 * wordToNat (fun i : Fin w₁' => x i.succ) := rfl
          rw [hx, pow_succ', ← Nat.div_div_eq_div_mul]
          congr 1
          cases x 0
          · simp
          · simp; omega

lemma wordToNat_wireShiftRight_of_lt {w₁ w₂ sh : ℕ} (x : BitWord w₁)
    (hfit : wordToNat x < 2 ^ (w₂ + sh)) :
    wordToNat (wireShiftRight w₂ sh x) = wordToNat x / 2 ^ sh := by
  by_cases hle : w₁ ≤ w₂ + sh
  · exact wordToNat_wireShiftRight_exact x hle
  · have htr : wireShiftRight w₂ sh x = wireShiftRight w₂ sh (wireResizeWord (w₂ + sh) x) := by
      funext i
      simp only [wireShiftRight, wireResizeWord]
      have hi1 : i.val + sh < w₂ + sh := by have := i.isLt; omega
      have hi2 : i.val + sh < w₁ := by omega
      simp [hi1, hi2]
    rw [htr, wordToNat_wireShiftRight_exact _ le_rfl, wordToNat_wireResize_of_lt x hfit]

lemma wordToNat_wireShiftLeft_exact {w₁ w₂ sh : ℕ} (x : BitWord w₁)
    (hfit : w₁ + sh ≤ w₂) :
    wordToNat (wireShiftLeft w₂ sh x) = 2 ^ sh * wordToNat x := by
  induction sh generalizing w₂ with
  | zero =>
      simp only [pow_zero, one_mul]
      have heq : wireShiftLeft w₂ 0 x = wireResizeWord w₂ x := by
        funext i; simp [wireShiftLeft, wireResizeWord]
      rw [heq, wordToNat_wireResize_of_le (by omega)]
  | succ sh ih =>
      cases w₂ with
      | zero => omega
      | succ w₂' =>
          have hcons : wireShiftLeft (w₂' + 1) (sh + 1) x =
              consBit false (wireShiftLeft w₂' sh x) := by
            funext i
            refine Fin.cases ?_ ?_ i
            · simp [wireShiftLeft, consBit]
            · intro j
              simp only [wireShiftLeft, consBit, Fin.cons_succ, Fin.val_succ]
              by_cases hj : j.val < sh
              · have hj1 : j.val + 1 < sh + 1 := by omega
                simp [hj, hj1]
              · have hj1 : ¬ (j.val + 1 < sh + 1) := by omega
                simp only [hj, hj1, ↓reduceDIte]
                have hsub : j.val + 1 - (sh + 1) = j.val - sh := by omega
                simp [hsub]
          rw [hcons, wordToNat_consBit, ih (by omega), pow_succ']
          simp; ring

lemma wordToNat_wireShiftLeft_of_lt {w₁ w₂ sh k : ℕ} (x : BitWord w₁)
    (hx : wordToNat x < 2 ^ k) (hfit : k + sh ≤ w₂) :
    wordToNat (wireShiftLeft w₂ sh x) = 2 ^ sh * wordToNat x := by
  have htr : wireShiftLeft w₂ sh x = wireShiftLeft w₂ sh (wireResizeWord k x) := by
    funext i
    simp only [wireShiftLeft, wireResizeWord]
    by_cases h1 : i.val < sh
    · simp [h1]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : i.val - sh < k
      · simp [h2]
      · simp only [h2, ↓reduceDIte]
        by_cases h3 : i.val - sh < w₁
        · simp only [h3, ↓reduceDIte]
          by_contra hne
          have htrue : x ⟨i.val - sh, h3⟩ = true := by cases h : x ⟨i.val - sh, h3⟩ <;> simp_all
          have hge := bit_true_pow_le_wordToNat x ⟨i.val - sh, h3⟩ htrue
          dsimp only at hge
          have hpow : 2 ^ k ≤ 2 ^ (i.val - sh) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        · simp [h3]
  rw [htr, wordToNat_wireShiftLeft_exact _ hfit, wordToNat_wireResize_of_lt x hx]

/-! ### 1C. 100% Computable `RAMComp` Fixed-Point Evaluators for `arctan(1/q)`, `π`, `sin`, `calibRatio` -/

/-- Unsigned bit-width for `ramAtanInv` / `ramApproxPi` (`S` fractional bits, `N` series terms). -/
def trigWordWidth (N S : ℕ) : ℕ := S + 2 * N + 20

/-- **Computable `RAMComp` Machin-series evaluator for `arctan(1 / q)` (`q ≥ 5`):**
    returns an unsigned `BitWord (trigWordWidth N S)` representing `arctan(1 / q) * 2^S`
    with ZERO RAM reads/writes (`O(N * (S + N)^2)` 1-bit Boolean gates). -/
def ramAtanInv (q N S : ℕ) : RAMComp (BitWord (trigWordWidth N S)) :=
  let W := trigWordWidth N S
  (RAMComp.ramBinDivMod W (natToWord W (2 ^ S)) (natToWord W q)).bind fun init =>
    (RAMComp.iter N (zeroWord W, init.1) fun j st =>
      (RAMComp.ramBinDivMod W st.2 (natToWord W (2 * j.val + 1))).bind fun qRes =>
        (RAMComp.ramRippleAdd W st.1 qRes.1 false).bind fun addRes =>
          (RAMComp.ramRippleSub W st.1 qRes.1 false).bind fun subRes =>
            (RAMComp.ramWordMux W (decide (j.val % 2 = 0)) addRes.1 subRes.1).bind fun acc' =>
              (RAMComp.ramBinDivMod W st.2 (natToWord W (q * q))).bind fun nxt =>
                RAMComp.pure (acc', nxt.1)).fst

lemma ramAtanInv_ramZero (q N S : ℕ) :
    (ramAtanInv q N S).cost.ramReads = 0 ∧ (ramAtanInv q N S).cost.ramWrites = 0 ∧
    (ramAtanInv q N S).cost.ramBitCost = 0 := by
  unfold ramAtanInv
  simp only [RAMComp.bind_cost, RAMComp.fst_cost, RAMCost.add_ramReads, RAMCost.add_ramWrites,
    RAMCost.add_ramBitCost, ramBinDivMod_cost, RAMCost.ofBits_ramReads, RAMCost.ofBits_ramWrites,
    RAMCost.ofBits_ramBitCost, zero_add]
  exact iter_ramZero N _ _ fun j st => by
    simp only [RAMComp.bind_cost, RAMComp.pure_cost, ramBinDivMod_cost, ramRippleAdd_cost,
      ramRippleSub_cost, ramWordMux_cost, RAMCost.add_ramReads, RAMCost.add_ramWrites,
      RAMCost.add_ramBitCost, RAMCost.ofBits_ramReads, RAMCost.ofBits_ramWrites,
      RAMCost.ofBits_ramBitCost, RAMCost.zero_ramReads, RAMCost.zero_ramWrites,
      RAMCost.zero_ramBitCost, add_zero, and_self]

private lemma iter_succ_val {α : Type} (n : ℕ) (init : α) (f : Fin (n + 1) → α → RAMComp α) :
    (RAMComp.iter (n + 1) init f).val =
      (f (Fin.last n) (RAMComp.iter n init (fun i => f i.castSucc)).val).val := by
  rw [RAMComp.iter, RAMComp.bind_val]

lemma ramAtanInv_totalOps_le (q N S : ℕ) :
    (ramAtanInv q N S).cost.totalOps ≤ 100 * (N + 1) * (trigWordWidth N S) ^ 2 := by
  unfold ramAtanInv
  simp only [RAMComp.bind_cost, RAMComp.fst_cost, RAMCost.add_totalOps, ramBinDivMod_cost,
    RAMCost.ofBits_totalOps]
  set W := trigWordWidth N S
  have hW1 : 1 ≤ W := by dsimp only [W, trigWordWidth]; omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hinit := binDivMod_steps_le W (natToWord W (2 ^ S)) (natToWord W q)
  have hiter : (RAMComp.iter N (zeroWord W, (RAMComp.ramBinDivMod W (natToWord W (2 ^ S)) (natToWord W q)).val.1)
      (fun j st =>
        (RAMComp.ramBinDivMod W st.2 (natToWord W (2 * j.val + 1))).bind fun qRes =>
          (RAMComp.ramRippleAdd W st.1 qRes.1 false).bind fun addRes =>
            (RAMComp.ramRippleSub W st.1 qRes.1 false).bind fun subRes =>
              (RAMComp.ramWordMux W (decide (j.val % 2 = 0)) addRes.1 subRes.1).bind fun acc' =>
                (RAMComp.ramBinDivMod W st.2 (natToWord W (q * q))).bind fun nxt =>
                  RAMComp.pure (acc', nxt.1))).cost.totalOps ≤ N * (100 * W ^ 2) := by
    refine RAMComp.iter_totalOps_le N _ _ (100 * W ^ 2) fun j st => ?_
    simp only [RAMComp.bind_cost, RAMComp.pure_cost, ramBinDivMod_cost, ramRippleAdd_cost,
      ramRippleSub_cost, ramWordMux_cost, RAMCost.add_totalOps, RAMCost.ofBits_totalOps,
      RAMCost.zero_totalOps, rippleAdd_steps, rippleSub_steps, wordMux_steps, add_zero]
    have hd1 := binDivMod_steps_le W st.2 (natToWord W (2 * j.val + 1))
    have hd2 := binDivMod_steps_le W st.2 (natToWord W (q * q))
    omega
  have hlin : 40 * W ^ 2 + N * (100 * W ^ 2) ≤ 100 * (N + 1) * W ^ 2 := by
    have : 100 * (N + 1) * W ^ 2 = 100 * W ^ 2 + N * (100 * W ^ 2) := by ring
    omega
  omega

/-- Exact accuracy invariant of `ramAtanInv q N S` for `5 ≤ q ≤ 256`:
    `wordToNat ≤ 2^S` AND `|wordToNat / 2^S - arctan (1 / q)| ≤ (1 / q)^(2N+1) + 3 * N / 2^S`! -/
theorem ramAtanInv_spec (q N S : ℕ) (hq5 : 5 ≤ q) (hq256 : q ≤ 256) :
    wordToNat (ramAtanInv q N S).val ≤ 2 ^ S ∧
    |(wordToNat (ramAtanInv q N S).val : ℝ) / (2 : ℝ) ^ S - Real.arctan (1 / (q : ℝ))| ≤
      (1 / (q : ℝ)) ^ (2 * N + 1) + 3 * (N : ℝ) / (2 : ℝ) ^ S := by
  set W := trigWordWidth N S
  have h2S_lt : 2 ^ S < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by dsimp only [W, trigWordWidth]; omega)
  have hq_lt : q < 2 ^ W := by
    have : 2 ^ 16 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, trigWordWidth]; omega)
    omega
  have hqq_lt : q * q < 2 ^ W := by
    have h1 : q * q ≤ 256 * 256 := Nat.mul_le_mul hq256 hq256
    have h2 : 2 ^ 17 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, trigWordWidth]; omega)
    omega
  have hq_pos : 0 < q := by omega
  have hqq_pos : 0 < q * q := by positivity
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have h2SR : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  let initTerm := (binDivMod W (natToWord W (2 ^ S)) (natToWord W q)).val.1
  have hinit_val : wordToNat initTerm = 2 ^ S / q := by
    have hspec := binDivMod_spec W (natToWord W (2 ^ S)) (natToWord W q)
      (by rw [wordToNat_natToWord_of_lt hq_lt]; exact hq_pos)
    rw [hspec.1, wordToNat_natToWord_of_lt h2S_lt, wordToNat_natToWord_of_lt hq_lt]
  let step : ℕ → BitWord W × BitWord W → RAMComp (BitWord W × BitWord W) := fun j st =>
    (RAMComp.ramBinDivMod W st.2 (natToWord W (2 * j + 1))).bind fun qRes =>
      (RAMComp.ramRippleAdd W st.1 qRes.1 false).bind fun addRes =>
        (RAMComp.ramRippleSub W st.1 qRes.1 false).bind fun subRes =>
          (RAMComp.ramWordMux W (decide (j % 2 = 0)) addRes.1 subRes.1).bind fun acc' =>
            (RAMComp.ramBinDivMod W st.2 (natToWord W (q * q))).bind fun nxt =>
              RAMComp.pure (acc', nxt.1)
  have hinv : ∀ (t : ℕ) (ht : t ≤ N),
      let st := (RAMComp.iter t (zeroWord W, initTerm) (fun i => step i.val)).val
      wordToNat st.1 ≤ 2 ^ S ∧
      (t % 2 = 0 → wordToNat st.1 + wordToNat st.2 / (2 * t + 1) ≤ 2 ^ S) ∧
      (t % 2 = 1 → wordToNat st.2 / (2 * t + 1) ≤ wordToNat st.1) ∧
      wordToNat st.2 ≤ 2 ^ S ∧
      0 ≤ (2 : ℝ) ^ S / (q : ℝ) ^ (2 * t + 1) - (wordToNat st.2 : ℝ) ∧
      (2 : ℝ) ^ S / (q : ℝ) ^ (2 * t + 1) - (wordToNat st.2 : ℝ) ≤ 2 ∧
      |(wordToNat st.1 : ℝ) -
        ∑ j ∈ Finset.range t, (-1 : ℝ) ^ j * ((2 : ℝ) ^ S / (q : ℝ) ^ (2 * j + 1)) / ((2 * j + 1 : ℕ) : ℝ)| ≤
        3 * (t : ℝ) := by
    intro t ht
    induction t with
    | zero =>
        simp only [RAMComp.iter, RAMComp.pure_val, wordToNat_zeroWord, Nat.zero_le, Nat.zero_mod,
          zero_ne_one, false_implies, hinit_val, mul_zero, zero_add, pow_one, Finset.range_zero,
          Finset.sum_empty, sub_zero, Nat.cast_zero, abs_zero, le_refl, true_and, and_true,
          Nat.div_one, forall_true_left]
        have hdm := Nat.div_add_mod (2 ^ S) q
        have hmod_lt : 2 ^ S % q < q := Nat.mod_lt _ hq_pos
        have hdmR : (q : ℝ) * ((2 ^ S / q : ℕ) : ℝ) + ((2 ^ S % q : ℕ) : ℝ) = (2 : ℝ) ^ S := by
          exact_mod_cast hdm
        have hmodR_lt : ((2 ^ S % q : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast hmod_lt
        have hsub : (2 : ℝ) ^ S / (q : ℝ) - ((2 ^ S / q : ℕ) : ℝ) =
            ((2 ^ S % q : ℕ) : ℝ) / (q : ℝ) := by
          field_simp [hqR.ne']; linarith
        refine ⟨Nat.div_le_self _ _, Nat.div_le_self _ _, ?_, ?_⟩
        · rw [hsub]; positivity
        · rw [hsub]
          have h1 : ((2 ^ S % q : ℕ) : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hqR).mpr hmodR_lt.le
          linarith
    | succ t ih =>
        obtain ⟨hacc_le, heven_le, hodd_ge, hterm_le, herr_lo, herr_hi, hsum_err⟩ := ih (by omega)
        set st := (RAMComp.iter t (zeroWord W, initTerm) (fun i => step i.val)).val
        have h2t1_lt : 2 * t + 1 < 2 ^ W := by
          have h1 : 2 * t + 1 < 2 ^ (2 * N + 2) := by
            have hlt : 2 * N + 2 ≤ 2 ^ (2 * N + 2) := Nat.le_of_lt (Nat.lt_two_pow_self)
            omega
          have h2 : 2 ^ (2 * N + 2) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, trigWordWidth]; omega)
          exact lt_of_lt_of_le h1 h2
        have h2t1_pos : 0 < 2 * t + 1 := by omega
        have hqRes : wordToNat (binDivMod W st.2 (natToWord W (2 * t + 1))).val.1 =
            wordToNat st.2 / (2 * t + 1) := by
          have hs := binDivMod_spec W st.2 (natToWord W (2 * t + 1))
            (by rw [wordToNat_natToWord_of_lt h2t1_lt]; exact h2t1_pos)
          rw [hs.1, wordToNat_natToWord_of_lt h2t1_lt]
        have hnxt : wordToNat (binDivMod W st.2 (natToWord W (q * q))).val.1 =
            wordToNat st.2 / (q * q) := by
          have hs := binDivMod_spec W st.2 (natToWord W (q * q))
            (by rw [wordToNat_natToWord_of_lt hqq_lt]; exact hqq_pos)
          rw [hs.1, wordToNat_natToWord_of_lt hqq_lt]
        set q_t := wordToNat st.2 / (2 * t + 1)
        have hqt_le : q_t ≤ 2 ^ S := (Nat.div_le_self _ _).trans hterm_le
        have hst'_eq :
            (RAMComp.iter (t + 1) (zeroWord W, initTerm) (fun i => step i.val)).val =
            (step t st).val :=
          iter_succ_val t (zeroWord W, initTerm) (fun i => step i.val)
        have hst'_2 : wordToNat (step t st).val.2 = wordToNat st.2 / (q * q) := by
          simpa only [step, RAMComp.bind_val, RAMComp.pure_val, ramBinDivMod_val] using hnxt
        have hst'_1_val :
            wordToNat (step t st).val.1 =
              if t % 2 = 0 then wordToNat st.1 + q_t else wordToNat st.1 - q_t := by
          simp only [step, RAMComp.bind_val, RAMComp.pure_val, ramBinDivMod_val, ramRippleAdd_val,
            ramRippleSub_val, ramWordMux_val, wordMux_val]
          by_cases hev : t % 2 = 0
          · simp only [hev, ↓reduceIte]
            have hadd := rippleAdd_spec W st.1 (binDivMod W st.2 (natToWord W (2 * t + 1))).val.1 false
            simp only [Bool.toNat_false, add_zero, hqRes] at hadd
            have hsum_lt : wordToNat st.1 + q_t < 2 ^ W := by
              have h2 : 2 ^ S + 2 ^ S < 2 ^ W := by
                have : 2 ^ (S + 2) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, trigWordWidth]; omega)
                have h4 : 2 ^ S + 2 ^ S < 2 ^ (S + 2) := by
                  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]; have := Nat.two_pow_pos S; omega
                exact lt_of_lt_of_le h4 this
              omega
            have hcout : (rippleAdd W st.1 (binDivMod W st.2 (natToWord W (2 * t + 1))).val.1 false).val.2 = false := by
              cases hc : (rippleAdd W st.1 (binDivMod W st.2 (natToWord W (2 * t + 1))).val.1 false).val.2
              · rfl
              · rw [hc] at hadd; simp at hadd; omega
            rw [hcout] at hadd; simp at hadd; exact hadd
          · simp only [decide_eq_false hev, Bool.false_eq_true, ↓reduceIte]
            simp only [hev, ↓reduceIte]
            have hge : q_t ≤ wordToNat st.1 := hodd_ge (by omega)
            have hsub := rippleSub_spec W st.1 (binDivMod W st.2 (natToWord W (2 * t + 1))).val.1 false
            simp only [Bool.toNat_false, add_zero, hqRes] at hsub
            have hbout : (rippleSub W st.1 (binDivMod W st.2 (natToWord W (2 * t + 1))).val.1 false).val.2 = false := by
              cases hb : (rippleSub W st.1 (binDivMod W st.2 (natToWord W (2 * t + 1))).val.1 false).val.2
              · rfl
              · rw [hb] at hsub; simp at hsub
                have := wordToNat_lt (rippleSub W st.1 (binDivMod W st.2 (natToWord W (2 * t + 1))).val.1 false).val.1
                omega
            rw [hbout] at hsub; simp at hsub; omega
        have hnext_err :
            0 ≤ (2 : ℝ) ^ S / (q : ℝ) ^ (2 * (t + 1) + 1) - (wordToNat st.2 / (q * q) : ℕ) ∧
            (2 : ℝ) ^ S / (q : ℝ) ^ (2 * (t + 1) + 1) - (wordToNat st.2 / (q * q) : ℕ) ≤ 2 := by
          have hdm := Nat.div_add_mod (wordToNat st.2) (q * q)
          have hmod_lt : wordToNat st.2 % (q * q) < q * q := Nat.mod_lt _ hqq_pos
          have hdmR : ((q * q : ℕ) : ℝ) * ((wordToNat st.2 / (q * q) : ℕ) : ℝ) +
              ((wordToNat st.2 % (q * q) : ℕ) : ℝ) = (wordToNat st.2 : ℝ) := by exact_mod_cast hdm
          have hmodR_lt : ((wordToNat st.2 % (q * q) : ℕ) : ℝ) < ((q * q : ℕ) : ℝ) := by exact_mod_cast hmod_lt
          have hqqR : (0 : ℝ) < ((q * q : ℕ) : ℝ) := Nat.cast_pos.mpr hqq_pos
          have hqq_ge25 : (25 : ℝ) ≤ ((q * q : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_le_mul hq5 hq5)
          have hpow : (q : ℝ) ^ (2 * (t + 1) + 1) = (q : ℝ) ^ (2 * t + 1) * ((q * q : ℕ) : ℝ) := by
            have : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by ring
            rw [this, pow_add]; push_cast; ring
          have hdecomp : (2 : ℝ) ^ S / (q : ℝ) ^ (2 * (t + 1) + 1) - ((wordToNat st.2 / (q * q) : ℕ) : ℝ) =
              ((2 : ℝ) ^ S / (q : ℝ) ^ (2 * t + 1) - (wordToNat st.2 : ℝ)) / ((q * q : ℕ) : ℝ) +
              ((wordToNat st.2 % (q * q) : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) := by
            rw [hpow, ← div_div]
            field_simp [hqqR.ne']
            rw [← hdmR]; ring
          rw [hdecomp]
          constructor
          · exact add_nonneg (div_nonneg herr_lo hqqR.le) (by positivity)
          · have h1 : ((2 : ℝ) ^ S / (q : ℝ) ^ (2 * t + 1) - (wordToNat st.2 : ℝ)) / ((q * q : ℕ) : ℝ) ≤ 1 := by
              rw [div_le_one hqqR]; linarith
            have h2 : ((wordToNat st.2 % (q * q) : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) ≤ 1 :=
              (div_le_one hqqR).mpr hmodR_lt.le
            linarith
        have hqt_err : |(q_t : ℝ) - ((2 : ℝ) ^ S / (q : ℝ) ^ (2 * t + 1)) / ((2 * t + 1 : ℕ) : ℝ)| ≤ 3 := by
          have hdm := Nat.div_add_mod (wordToNat st.2) (2 * t + 1)
          have hmod_lt : wordToNat st.2 % (2 * t + 1) < 2 * t + 1 := Nat.mod_lt _ h2t1_pos
          have hdmR : ((2 * t + 1 : ℕ) : ℝ) * (q_t : ℝ) + ((wordToNat st.2 % (2 * t + 1) : ℕ) : ℝ) =
              (wordToNat st.2 : ℝ) := by exact_mod_cast hdm
          have h2t1R : (0 : ℝ) < ((2 * t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr h2t1_pos
          have h2t1_ge1 : (1 : ℝ) ≤ ((2 * t + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * t + 1 by omega)
          have hdiff : ((2 : ℝ) ^ S / (q : ℝ) ^ (2 * t + 1)) / ((2 * t + 1 : ℕ) : ℝ) - (q_t : ℝ) =
              ((2 : ℝ) ^ S / (q : ℝ) ^ (2 * t + 1) - (wordToNat st.2 : ℝ)) / ((2 * t + 1 : ℕ) : ℝ) +
              ((wordToNat st.2 % (2 * t + 1) : ℕ) : ℝ) / ((2 * t + 1 : ℕ) : ℝ) := by
            field_simp [h2t1R.ne']; rw [← hdmR]; ring
          have hnn : 0 ≤ ((2 : ℝ) ^ S / (q : ℝ) ^ (2 * t + 1)) / ((2 * t + 1 : ℕ) : ℝ) - (q_t : ℝ) := by
            rw [hdiff]; exact add_nonneg (div_nonneg herr_lo h2t1R.le) (by positivity)
          have hle3 : ((2 : ℝ) ^ S / (q : ℝ) ^ (2 * t + 1)) / ((2 * t + 1 : ℕ) : ℝ) - (q_t : ℝ) ≤ 3 := by
            rw [hdiff]
            have h1 : ((2 : ℝ) ^ S / (q : ℝ) ^ (2 * t + 1) - (wordToNat st.2 : ℝ)) / ((2 * t + 1 : ℕ) : ℝ) ≤ 2 :=
              (div_le_self herr_lo h2t1_ge1).trans herr_hi
            have h2 : ((wordToNat st.2 % (2 * t + 1) : ℕ) : ℝ) / ((2 * t + 1 : ℕ) : ℝ) ≤ 1 :=
              (div_le_one h2t1R).mpr (by exact_mod_cast hmod_lt.le)
            linarith
          rw [abs_sub_comm, abs_of_nonneg hnn]; exact hle3
        have hsum_err' : |(wordToNat (step t st).val.1 : ℝ) -
            ∑ j ∈ Finset.range (t + 1), (-1 : ℝ) ^ j * ((2 : ℝ) ^ S / (q : ℝ) ^ (2 * j + 1)) / ((2 * j + 1 : ℕ) : ℝ)| ≤
            3 * ((t + 1 : ℕ) : ℝ) := by
          rw [hst'_1_val, Finset.sum_range_succ]
          by_cases hev : t % 2 = 0
          · simp only [hev, ↓reduceIte]
            rw [Nat.cast_add]
            have hm1 : (-1 : ℝ) ^ t = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
            rw [hm1, one_mul]
            have hdecomp : (wordToNat st.1 : ℝ) + (q_t : ℝ) -
                ((∑ j ∈ Finset.range t, (-1 : ℝ) ^ j * ((2 : ℝ) ^ S / (q : ℝ) ^ (2 * j + 1)) / ((2 * j + 1 : ℕ) : ℝ)) +
                  (2 : ℝ) ^ S / (q : ℝ) ^ (2 * t + 1) / ((2 * t + 1 : ℕ) : ℝ)) =
                ((wordToNat st.1 : ℝ) -
                  ∑ j ∈ Finset.range t, (-1 : ℝ) ^ j * ((2 : ℝ) ^ S / (q : ℝ) ^ (2 * j + 1)) / ((2 * j + 1 : ℕ) : ℝ)) +
                ((q_t : ℝ) - (2 : ℝ) ^ S / (q : ℝ) ^ (2 * t + 1) / ((2 * t + 1 : ℕ) : ℝ)) := by ring
            rw [hdecomp]
            have htri := abs_add_le
              ((wordToNat st.1 : ℝ) - ∑ j ∈ Finset.range t, (-1 : ℝ) ^ j * ((2 : ℝ) ^ S / (q : ℝ) ^ (2 * j + 1)) / ((2 * j + 1 : ℕ) : ℝ))
              ((q_t : ℝ) - (2 : ℝ) ^ S / (q : ℝ) ^ (2 * t + 1) / ((2 * t + 1 : ℕ) : ℝ))
            have h3t : 3 * ((t + 1 : ℕ) : ℝ) = 3 * (t : ℝ) + 3 := by push_cast; ring
            linarith
          · simp only [hev, ↓reduceIte]
            have hge : q_t ≤ wordToNat st.1 := hodd_ge (by omega)
            rw [Nat.cast_sub hge]
            have hm1 : (-1 : ℝ) ^ t = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
            rw [hm1]
            have hdecomp : (wordToNat st.1 : ℝ) - (q_t : ℝ) -
                ((∑ j ∈ Finset.range t, (-1 : ℝ) ^ j * ((2 : ℝ) ^ S / (q : ℝ) ^ (2 * j + 1)) / ((2 * j + 1 : ℕ) : ℝ)) +
                  (-1 : ℝ) * ((2 : ℝ) ^ S / (q : ℝ) ^ (2 * t + 1)) / ((2 * t + 1 : ℕ) : ℝ)) =
                ((wordToNat st.1 : ℝ) -
                  ∑ j ∈ Finset.range t, (-1 : ℝ) ^ j * ((2 : ℝ) ^ S / (q : ℝ) ^ (2 * j + 1)) / ((2 * j + 1 : ℕ) : ℝ)) -
                ((q_t : ℝ) - (2 : ℝ) ^ S / (q : ℝ) ^ (2 * t + 1) / ((2 * t + 1 : ℕ) : ℝ)) := by ring
            rw [hdecomp]
            have htri := abs_sub
              ((wordToNat st.1 : ℝ) - ∑ j ∈ Finset.range t, (-1 : ℝ) ^ j * ((2 : ℝ) ^ S / (q : ℝ) ^ (2 * j + 1)) / ((2 * j + 1 : ℕ) : ℝ))
              ((q_t : ℝ) - (2 : ℝ) ^ S / (q : ℝ) ^ (2 * t + 1) / ((2 * t + 1 : ℕ) : ℝ))
            have h3t : 3 * ((t + 1 : ℕ) : ℝ) = 3 * (t : ℝ) + 3 := by push_cast; ring
            linarith
        have hmon : wordToNat st.2 / (q * q) / (2 * (t + 1) + 1) ≤ q_t := by
          calc wordToNat st.2 / (q * q) / (2 * (t + 1) + 1)
              ≤ wordToNat st.2 / (2 * (t + 1) + 1) := Nat.div_le_div_right (Nat.div_le_self _ _)
            _ ≤ wordToNat st.2 / (2 * t + 1) := Nat.div_le_div_left (by omega) h2t1_pos
        have hacc'_le : wordToNat (step t st).val.1 ≤ 2 ^ S := by
          rw [hst'_1_val]
          by_cases hev : t % 2 = 0
          · simp only [hev, ↓reduceIte]; exact heven_le hev
          · simp only [hev, ↓reduceIte]; exact (Nat.sub_le _ _).trans hacc_le
        rw [hst'_eq]
        dsimp only
        refine ⟨hacc'_le, fun hev' => ?_, fun hodd' => ?_, ?_,
          by rw [hst'_2]; exact hnext_err.1, by rw [hst'_2]; exact hnext_err.2, hsum_err'⟩
        · rw [hst'_2, hst'_1_val]
          have hodd : t % 2 = 1 := by omega
          have hne : t % 2 ≠ 0 := by omega
          have hge : q_t ≤ wordToNat st.1 := hodd_ge hodd
          simp only [hne, ↓reduceIte]; omega
        · rw [hst'_2, hst'_1_val]
          have hev : t % 2 = 0 := by omega
          simp only [hev, ↓reduceIte]; omega
        · rw [hst'_2]; exact (Nat.div_le_self _ _).trans hterm_le
  have hN := hinv N le_rfl
  have hval_eq : (ramAtanInv q N S).val =
      (RAMComp.iter N (zeroWord W, initTerm) (fun i => step i.val)).val.1 := by
    unfold ramAtanInv
    rw [RAMComp.bind_val, RAMComp.fst_val, ramBinDivMod_val]
  rw [hval_eq]
  refine ⟨hN.1, ?_⟩
  have h1 := hN.2.2.2.2.2.2
  have hdiv : |(wordToNat (RAMComp.iter N (zeroWord W, initTerm) (fun i => step i.val)).val.1 : ℝ) / (2 : ℝ) ^ S -
      (∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * ((2 : ℝ) ^ S / (q : ℝ) ^ (2 * j + 1)) / ((2 * j + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ S| ≤
      3 * (N : ℝ) / (2 : ℝ) ^ S := by
    rw [← sub_div, abs_div, abs_of_pos h2SR]
    exact div_le_div_of_nonneg_right h1 h2SR.le
  have hsum_div : (∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * ((2 : ℝ) ^ S / (q : ℝ) ^ (2 * j + 1)) / ((2 * j + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ S =
      ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (1 / (q : ℝ)) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.one_div_pow]; field_simp [h2SR.ne']
  rw [hsum_div] at hdiv
  have htr := arctan_taylor_err_le N (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
  have htri := abs_sub_le ((wordToNat (RAMComp.iter N (zeroWord W, initTerm) (fun i => step i.val)).val.1 : ℝ) / (2 : ℝ) ^ S)
    (∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (1 / (q : ℝ)) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
    (Real.arctan (1 / (q : ℝ)))
  rw [abs_sub_comm (∑ j ∈ Finset.range N, _)] at htri
  linarith

/-- **Computable `RAMComp` Machin evaluator for `π` (`ramApproxPi N S`):**
    computes `16 * ramAtanInv 5 N S - 4 * ramAtanInv 239 N S` in `O(N * (S + N)^2)` 1-bit gates
    and ZERO RAM accesses (`ramReads = 0, ramWrites = 0`). -/
def ramApproxPi (N S : ℕ) : RAMComp (BitWord (trigWordWidth N S)) :=
  let W := trigWordWidth N S
  (ramAtanInv 5 N S).bind fun a5 =>
    (ramAtanInv 239 N S).bind fun a239 =>
      let t16 : BitWord W := wireShiftLeft W 4 a5
      let t4 : BitWord W := wireShiftLeft W 2 a239
      (RAMComp.ramRippleSub W t16 t4 false).bind fun res =>
        RAMComp.pure res.1

lemma ramApproxPi_ramZero (N S : ℕ) :
    (ramApproxPi N S).cost.ramReads = 0 ∧ (ramApproxPi N S).cost.ramWrites = 0 ∧
    (ramApproxPi N S).cost.ramBitCost = 0 := by
  have h5 := ramAtanInv_ramZero 5 N S
  have h239 := ramAtanInv_ramZero 239 N S
  simp only [ramApproxPi, RAMComp.bind_cost, RAMComp.pure_cost, ramRippleSub_cost,
    RAMCost.add_ramReads, RAMCost.add_ramWrites, RAMCost.add_ramBitCost,
    RAMCost.ofBits_ramReads, RAMCost.ofBits_ramWrites, RAMCost.ofBits_ramBitCost,
    RAMCost.zero_ramReads, RAMCost.zero_ramWrites, RAMCost.zero_ramBitCost,
    h5.1, h5.2.1, h5.2.2, h239.1, h239.2.1, h239.2.2, add_zero, and_self]

lemma ramApproxPi_totalOps_le (N S : ℕ) :
    (ramApproxPi N S).cost.totalOps ≤ 210 * (N + 1) * (trigWordWidth N S) ^ 2 := by
  simp only [ramApproxPi, RAMComp.bind_cost, RAMComp.pure_cost, ramRippleSub_cost,
    RAMCost.add_totalOps, RAMCost.ofBits_totalOps, RAMCost.zero_totalOps,
    rippleSub_steps, add_zero]
  set W := trigWordWidth N S
  have h5 : (ramAtanInv 5 N S).cost.totalOps ≤ 100 * (N + 1) * W ^ 2 := ramAtanInv_totalOps_le 5 N S
  have h239 : (ramAtanInv 239 N S).cost.totalOps ≤ 100 * (N + 1) * W ^ 2 := ramAtanInv_totalOps_le 239 N S
  have hW1 : 1 ≤ W := by dsimp only [W, trigWordWidth]; omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hlin : 7 * W ≤ 10 * (N + 1) * W ^ 2 := by
    have : 10 * (N + 1) * W ^ 2 = 10 * W ^ 2 + 10 * N * W ^ 2 := by ring
    omega
  have hsum : 100 * (N + 1) * W ^ 2 + 100 * (N + 1) * W ^ 2 + 10 * (N + 1) * W ^ 2 =
      210 * (N + 1) * W ^ 2 := by ring
  change (ramAtanInv 5 N S).cost.totalOps +
    ((ramAtanInv 239 N S).cost.totalOps + 7 * W) ≤ 210 * (N + 1) * W ^ 2
  omega

private lemma ramApproxPi_core (S : ℕ) (hS : 12 ≤ S)
    (a5 a239 : BitWord (trigWordWidth S S))
    (h5 : wordToNat a5 ≤ 2 ^ S ∧
      |(wordToNat a5 : ℝ) / (2 : ℝ) ^ S - Real.arctan (1 / (5 : ℝ))| ≤
        (1 / (5 : ℝ)) ^ (2 * S + 1) + 3 * (S : ℝ) / (2 : ℝ) ^ S)
    (h239 : wordToNat a239 ≤ 2 ^ S ∧
      |(wordToNat a239 : ℝ) / (2 : ℝ) ^ S - Real.arctan (1 / (239 : ℝ))| ≤
        (1 / (239 : ℝ)) ^ (2 * S + 1) + 3 * (S : ℝ) / (2 : ℝ) ^ S) :
    let W := trigWordWidth S S
    let res := (rippleSub W (wireShiftLeft W 4 a5) (wireShiftLeft W 2 a239) false).val.1
    wordToNat res ≤ 4 * 2 ^ S ∧
    |(wordToNat res : ℝ) / (2 : ℝ) ^ S - Real.pi| ≤
      (60 * (S : ℝ) + 20) / (2 : ℝ) ^ S := by
  intro W res
  have h2SR : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hpow5 : (1 / (5 : ℝ)) ^ (2 * S + 1) ≤ (1 : ℝ) / (2 : ℝ) ^ S := by
    rw [_root_.one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
    calc (2 : ℝ) ^ S ≤ (5 : ℝ) ^ S := pow_le_pow_left₀ (by norm_num) (by norm_num) S
      _ ≤ (5 : ℝ) ^ (2 * S + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow239 : (1 / (239 : ℝ)) ^ (2 * S + 1) ≤ (1 : ℝ) / (2 : ℝ) ^ S := by
    rw [_root_.one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
    calc (2 : ℝ) ^ S ≤ (239 : ℝ) ^ S := pow_le_pow_left₀ (by norm_num) (by norm_num) S
      _ ≤ (239 : ℝ) ^ (2 * S + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hmach : Real.pi = 16 * Real.arctan (1 / 5 : ℝ) - 4 * Real.arctan (1 / 239 : ℝ) := by
    linarith [machin_pi_identity]
  have hcomb_err :
      |(16 * ((wordToNat a5 : ℝ) / (2 : ℝ) ^ S) -
        4 * ((wordToNat a239 : ℝ) / (2 : ℝ) ^ S)) - Real.pi| ≤
      (60 * (S : ℝ) + 20) / (2 : ℝ) ^ S := by
    rw [hmach]
    have hd : (16 * ((wordToNat a5 : ℝ) / (2 : ℝ) ^ S) -
          4 * ((wordToNat a239 : ℝ) / (2 : ℝ) ^ S)) -
        (16 * Real.arctan (1 / 5 : ℝ) - 4 * Real.arctan (1 / 239 : ℝ)) =
        16 * ((wordToNat a5 : ℝ) / (2 : ℝ) ^ S - Real.arctan (1 / 5 : ℝ)) -
        4 * ((wordToNat a239 : ℝ) / (2 : ℝ) ^ S - Real.arctan (1 / 239 : ℝ)) := by ring
    rw [hd]
    have htri := abs_sub
      (16 * ((wordToNat a5 : ℝ) / (2 : ℝ) ^ S - Real.arctan (1 / 5 : ℝ)))
      (4 * ((wordToNat a239 : ℝ) / (2 : ℝ) ^ S - Real.arctan (1 / 239 : ℝ)))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)] at htri
    have hsum : 16 * ((1 : ℝ) / (2 : ℝ) ^ S + 3 * (S : ℝ) / (2 : ℝ) ^ S) +
        4 * ((1 : ℝ) / (2 : ℝ) ^ S + 3 * (S : ℝ) / (2 : ℝ) ^ S) =
        (60 * (S : ℝ) + 20) / (2 : ℝ) ^ S := by ring
    linarith [htri, h5.2, h239.2, hpow5, hpow239, hsum]
  have herr_half : (60 * (S : ℝ) + 20) / (2 : ℝ) ^ S ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h2SR (by norm_num)]
    have h2S : ∀ n : ℕ, 12 ≤ n → 120 * n + 40 ≤ 2 ^ n := by
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction k with
      | zero => norm_num
      | succ k ih =>
          have ih' := ih (by omega)
          have hpow : 2 ^ (12 + (k + 1)) = 2 * 2 ^ (12 + k) := by
            rw [show 12 + (k + 1) = (12 + k) + 1 by ring, pow_succ']
          omega
    have hR : ((120 * S + 40 : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by exact_mod_cast h2S S hS
    push_cast at hR; linarith
  have hpi_lo : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have h16_ge_4 : 4 * wordToNat a239 ≤ 16 * wordToNat a5 := by
    have hposR : 0 ≤ 16 * ((wordToNat a5 : ℝ) / (2 : ℝ) ^ S) -
        4 * ((wordToNat a239 : ℝ) / (2 : ℝ) ^ S) := by
      linarith [(abs_le.mp hcomb_err).1]
    have hmul := mul_nonneg hposR h2SR.le
    have hleR : (4 * wordToNat a239 : ℝ) ≤ (16 * wordToNat a5 : ℝ) := by
      have : (16 * ((wordToNat a5 : ℝ) / (2 : ℝ) ^ S) -
          4 * ((wordToNat a239 : ℝ) / (2 : ℝ) ^ S)) * (2 : ℝ) ^ S =
          16 * (wordToNat a5 : ℝ) - 4 * (wordToNat a239 : ℝ) := by
        rw [sub_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ h2SR.ne', div_mul_cancel₀ _ h2SR.ne']
      linarith
    exact_mod_cast hleR
  have h5_lt : wordToNat a5 < 2 ^ (S + 1) := by
    rw [pow_succ']; have := h5.1; have := Nat.two_pow_pos S; omega
  have h239_lt : wordToNat a239 < 2 ^ (S + 1) := by
    rw [pow_succ']; have := h239.1; have := Nat.two_pow_pos S; omega
  have hsh5 : wordToNat (wireShiftLeft W 4 a5) = 16 * wordToNat a5 := by
    rw [wordToNat_wireShiftLeft_of_lt _ h5_lt (by dsimp only [W, trigWordWidth]; omega)]; norm_num
  have hsh239 : wordToNat (wireShiftLeft W 2 a239) = 4 * wordToNat a239 := by
    rw [wordToNat_wireShiftLeft_of_lt _ h239_lt (by dsimp only [W, trigWordWidth]; omega)]; norm_num
  have hpi_val : wordToNat res = 16 * wordToNat a5 - 4 * wordToNat a239 := by
    have hsub := rippleSub_spec W (wireShiftLeft W 4 a5) (wireShiftLeft W 2 a239) false
    simp only [Bool.toNat_false, add_zero, hsh5, hsh239] at hsub
    have hres_eq : (rippleSub W (wireShiftLeft W 4 a5) (wireShiftLeft W 2 a239) false).val.1 = res := rfl
    rw [hres_eq] at hsub
    have hbout : (rippleSub W (wireShiftLeft W 4 a5) (wireShiftLeft W 2 a239) false).val.2 = false := by
      cases hb : (rippleSub W (wireShiftLeft W 4 a5) (wireShiftLeft W 2 a239) false).val.2
      · rfl
      · rw [hb] at hsub; simp only [Bool.toNat_true, mul_one] at hsub
        have := wordToNat_lt res
        omega
    rw [hbout] at hsub; simp only [Bool.toNat_false, mul_zero, add_zero] at hsub; omega
  have hpi_eqR : (wordToNat res : ℝ) / (2 : ℝ) ^ S =
      16 * ((wordToNat a5 : ℝ) / (2 : ℝ) ^ S) - 4 * ((wordToNat a239 : ℝ) / (2 : ℝ) ^ S) := by
    rw [hpi_val, Nat.cast_sub h16_ge_4]; push_cast; ring
  rw [hpi_eqR]
  refine ⟨?_, hcomb_err⟩
  have hle4R : (wordToNat res : ℝ) / (2 : ℝ) ^ S ≤ 4 := by
    rw [hpi_eqR]; linarith [(abs_le.mp hcomb_err).2]
  have hle4 : (wordToNat res : ℝ) ≤ ((4 * 2 ^ S : ℕ) : ℝ) := by
    have := (div_le_iff₀ h2SR).mp hle4R
    push_cast; linarith
  exact_mod_cast hle4

/-- Accuracy bound of `ramApproxPi S S` (`S ≥ 12`):
    `|(ramApproxPi S S) / 2^S - π| ≤ (60 * S + 20) / 2^S` and `wordToNat ≤ 4 * 2^S`! -/
theorem ramApproxPi_spec (S : ℕ) (hS : 12 ≤ S) :
    wordToNat (ramApproxPi S S).val ≤ 4 * 2 ^ S ∧
    |(wordToNat (ramApproxPi S S).val : ℝ) / (2 : ℝ) ^ S - Real.pi| ≤
      (60 * (S : ℝ) + 20) / (2 : ℝ) ^ S := by
  have h5 := ramAtanInv_spec 5 S S (by norm_num) (by norm_num)
  have h239 := ramAtanInv_spec 239 S S (by norm_num) (by norm_num)
  rw [Nat.cast_ofNat] at h5 h239
  have hdef : (ramApproxPi S S).val =
      (rippleSub (trigWordWidth S S)
        (wireShiftLeft (trigWordWidth S S) 4 (ramAtanInv 5 S S).val)
        (wireShiftLeft (trigWordWidth S S) 2 (ramAtanInv 239 S S).val) false).val.1 := by
    simp only [ramApproxPi, RAMComp.bind_val, RAMComp.pure_val, ramRippleSub_val]
  rw [hdef]
  exact ramApproxPi_core S hS (ramAtanInv 5 S S).val (ramAtanInv 239 S S).val h5 h239

/-- Unsigned accumulator width for `ramApproxSin M S`. -/
def sinWordWidth (M S : ℕ) : ℕ := S + 2 * M + 20

/-- **Computable `RAMComp` Taylor evaluator for `sin(x)` on `x = x_fp / 2^S ∈ [0, 3]`:**
    accumulates even-index (`pos`) and odd-index (`neg`) Taylor terms separately in unsigned
    `BitWord (sinWordWidth M S)` and takes ONE signed subtraction at the end (`0` RAM ops,
    `O(M * (M + S)^2)` 1-bit Boolean gates). -/
def ramApproxSin (M S : ℕ) (x_fp : BitWord (S + 4)) :
    RAMComp (BitWord (sinWordWidth M S + 2)) :=
  let W := sinWordWidth M S
  let xExt : BitWord W := wireResizeWord W x_fp
  (RAMComp.ramShiftAddMul W xExt xExt).bind fun x2Wide =>
    let x2 : BitWord W := wireShiftRight W S x2Wide
    (RAMComp.iter M (zeroWord W, zeroWord W, xExt) fun j st =>
      (RAMComp.ramRippleAdd W st.1 st.2.2 false).bind fun posAdd =>
        (RAMComp.ramRippleAdd W st.2.1 st.2.2 false).bind fun negAdd =>
          (RAMComp.ramWordMux W (decide (j.val % 2 = 0)) posAdd.1 st.1).bind fun pos' =>
            (RAMComp.ramWordMux W (decide (j.val % 2 = 0)) st.2.1 negAdd.1).bind fun neg' =>
              (RAMComp.ramShiftAddMul W st.2.2 x2).bind fun prodWide =>
                let prodSh : BitWord W := wireShiftRight W S prodWide
                let denW : BitWord W := natToWord W ((2 * j.val + 2) * (2 * j.val + 3))
                (RAMComp.ramBinDivMod W prodSh denW).bind fun nxt =>
                  RAMComp.pure (pos', neg', nxt.1)).bind fun final =>
      RAMComp.ramIntSub (W + 1) (snocBit final.1 false) (snocBit final.2.1 false)

lemma ramApproxSin_ramZero (M S : ℕ) (x_fp : BitWord (S + 4)) :
    (ramApproxSin M S x_fp).cost.ramReads = 0 ∧ (ramApproxSin M S x_fp).cost.ramWrites = 0 ∧
    (ramApproxSin M S x_fp).cost.ramBitCost = 0 := by
  unfold ramApproxSin
  simp only [RAMComp.bind_cost, ramShiftAddMul_cost, ramIntSub_cost,
    RAMCost.add_ramReads, RAMCost.add_ramWrites, RAMCost.add_ramBitCost,
    RAMCost.ofBits_ramReads, RAMCost.ofBits_ramWrites, RAMCost.ofBits_ramBitCost,
    zero_add, add_zero]
  exact iter_ramZero M _ _ fun j st => by
    simp only [RAMComp.bind_cost, RAMComp.pure_cost, ramRippleAdd_cost, ramWordMux_cost,
      ramShiftAddMul_cost, ramBinDivMod_cost, RAMCost.add_ramReads, RAMCost.add_ramWrites,
      RAMCost.add_ramBitCost, RAMCost.ofBits_ramReads, RAMCost.ofBits_ramWrites,
      RAMCost.ofBits_ramBitCost, RAMCost.zero_ramReads, RAMCost.zero_ramWrites,
      RAMCost.zero_ramBitCost, add_zero, and_self]

lemma ramApproxSin_totalOps_le (M S : ℕ) (x_fp : BitWord (S + 4)) :
    (ramApproxSin M S x_fp).cost.totalOps ≤ 100 * (M + 1) * (sinWordWidth M S) ^ 2 := by
  unfold ramApproxSin
  simp only [RAMComp.bind_cost, ramShiftAddMul_cost, ramIntSub_cost,
    RAMCost.add_totalOps, RAMCost.ofBits_totalOps]
  set W := sinWordWidth M S
  have hW1 : 1 ≤ W := by dsimp only [W, sinWordWidth]; omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  let f : Fin M → BitWord W × BitWord W × BitWord W → RAMComp (BitWord W × BitWord W × BitWord W) :=
    fun j st =>
      (RAMComp.ramRippleAdd W st.1 st.2.2 false).bind fun posAdd =>
        (RAMComp.ramRippleAdd W st.2.1 st.2.2 false).bind fun negAdd =>
          (RAMComp.ramWordMux W (decide (j.val % 2 = 0)) posAdd.1 st.1).bind fun pos' =>
            (RAMComp.ramWordMux W (decide (j.val % 2 = 0)) st.2.1 negAdd.1).bind fun neg' =>
              (RAMComp.ramShiftAddMul W st.2.2
                (wireShiftRight W S (RAMComp.ramShiftAddMul W (wireResizeWord W x_fp) (wireResizeWord W x_fp)).val)).bind fun prodWide =>
                (RAMComp.ramBinDivMod W (wireShiftRight W S prodWide)
                  (natToWord W ((2 * j.val + 2) * (2 * j.val + 3)))).bind fun nxt =>
                  RAMComp.pure (pos', neg', nxt.1)
  have hm0 := shiftAddMul_steps_le W (wireResizeWord W x_fp) (wireResizeWord W x_fp)
  have hsub := intSub_steps_le (W + 1)
    (snocBit (RAMComp.iter M (zeroWord W, zeroWord W, wireResizeWord W x_fp) f).val.1 false)
    (snocBit (RAMComp.iter M (zeroWord W, zeroWord W, wireResizeWord W x_fp) f).val.2.1 false)
  have hiter : (RAMComp.iter M (zeroWord W, zeroWord W, wireResizeWord W x_fp) f).cost.totalOps ≤
      M * (100 * W ^ 2) := by
    refine RAMComp.iter_totalOps_le M _ f (100 * W ^ 2) fun j st => ?_
    simp only [f, RAMComp.bind_cost, RAMComp.pure_cost, ramRippleAdd_cost, ramWordMux_cost,
      ramShiftAddMul_cost, ramBinDivMod_cost, RAMCost.add_totalOps, RAMCost.ofBits_totalOps,
      RAMCost.zero_totalOps, rippleAdd_steps, wordMux_steps, add_zero]
    have hm1 := shiftAddMul_steps_le W st.2.2
      (wireShiftRight W S (RAMComp.ramShiftAddMul W (wireResizeWord W x_fp) (wireResizeWord W x_fp)).val)
    have hd1 := binDivMod_steps_le W
      (wireShiftRight W S (RAMComp.ramShiftAddMul W st.2.2
        (wireShiftRight W S (RAMComp.ramShiftAddMul W (wireResizeWord W x_fp) (wireResizeWord W x_fp)).val)).val)
      (natToWord W ((2 * j.val + 2) * (2 * j.val + 3)))
    omega
  have h2 : 10 * (W + 1) ≤ 20 * W ^ 2 := by nlinarith
  have h3 : 100 * (M + 1) * W ^ 2 = 100 * W ^ 2 + M * (100 * W ^ 2) := by ring
  change (shiftAddMul W (wireResizeWord W x_fp) (wireResizeWord W x_fp)).steps +
    ((RAMComp.iter M (zeroWord W, zeroWord W, wireResizeWord W x_fp) f).cost.totalOps +
     (intSub (W + 1)
       (snocBit (RAMComp.iter M (zeroWord W, zeroWord W, wireResizeWord W x_fp) f).val.1 false)
       (snocBit (RAMComp.iter M (zeroWord W, zeroWord W, wireResizeWord W x_fp) f).val.2.1 false)).steps) ≤
    100 * (M + 1) * W ^ 2
  omega

private lemma three_pow_div_fact_le_nine_half : ∀ j : ℕ,
    (3 : ℝ) ^ (2 * j + 1) / ((Nat.factorial (2 * j + 1) : ℕ) : ℝ) ≤ 9 / 2 := by
  intro j
  induction j with
  | zero => norm_num
  | succ j ih =>
      have hstep : (3 : ℝ) ^ (2 * (j + 1) + 1) / ((Nat.factorial (2 * (j + 1) + 1) : ℕ) : ℝ) =
          (9 / (((2 * j + 3 : ℕ) : ℝ) * ((2 * j + 2 : ℕ) : ℝ))) *
            ((3 : ℝ) ^ (2 * j + 1) / ((Nat.factorial (2 * j + 1) : ℕ) : ℝ)) := by
        have hfac : ((Nat.factorial (2 * (j + 1) + 1) : ℕ) : ℝ) =
            ((2 * j + 3 : ℕ) : ℝ) * ((2 * j + 2 : ℕ) : ℝ) * ((Nat.factorial (2 * j + 1) : ℕ) : ℝ) := by
          have h1 : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by ring
          have h2 : 2 * j + 2 = (2 * j + 1) + 1 := by ring
          rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]; push_cast; ring
        have hpow : (3 : ℝ) ^ (2 * (j + 1) + 1) = 9 * (3 : ℝ) ^ (2 * j + 1) := by
          have : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by ring
          rw [this, pow_add]; ring
        rw [hfac, hpow]; ring
      rw [hstep]
      cases j with
      | zero => norm_num
      | succ j' =>
          have hrat : (9 : ℝ) / (((2 * (j' + 1) + 3 : ℕ) : ℝ) * ((2 * (j' + 1) + 2 : ℕ) : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have : 9 ≤ (2 * (j' + 1) + 3) * (2 * (j' + 1) + 2) := by nlinarith
            exact_mod_cast this
          calc _ ≤ 1 * (9 / 2) := mul_le_mul hrat ih (by positivity) (by norm_num)
            _ = 9 / 2 := one_mul _

private lemma ramApproxSin_step_err (S t : ℕ) (hS : 12 ≤ S)
    (x : ℝ) (hx0 : 0 ≤ x) (hx3 : x ≤ 3)
    (termNat x2Nat : ℕ)
    (hx2_le : x2Nat ≤ 9 * 2 ^ S)
    (hx2_err : 0 ≤ x ^ 2 - (x2Nat : ℝ) / (2 : ℝ) ^ S ∧
      x ^ 2 - (x2Nat : ℝ) / (2 : ℝ) ^ S ≤ 1 / (2 : ℝ) ^ S)
    (hterm_err : |(termNat : ℝ) / (2 : ℝ) ^ S - x ^ (2 * t + 1) / ((Nat.factorial (2 * t + 1) : ℕ) : ℝ)| ≤
      6 / (2 : ℝ) ^ S)
    (ht0_exact : t = 0 → (termNat : ℝ) / (2 : ℝ) ^ S = x) :
    let d_t : ℕ := (2 * t + 2) * (2 * t + 3)
    ((termNat * x2Nat) / 2 ^ S) / d_t ≤ 5 * 2 ^ S ∧
    |(((termNat * x2Nat) / 2 ^ S / d_t : ℕ) : ℝ) / (2 : ℝ) ^ S -
      x ^ (2 * (t + 1) + 1) / ((Nat.factorial (2 * (t + 1) + 1) : ℕ) : ℝ)| ≤ 6 / (2 : ℝ) ^ S := by
  intro d_t
  have h2SR : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hdt_pos : 0 < d_t := by dsimp only [d_t]; positivity
  set A_true := x ^ (2 * t + 1) / ((Nat.factorial (2 * t + 1) : ℕ) : ℝ)
  have hA_nn : 0 ≤ A_true := by positivity
  have hA_le : A_true ≤ 9 / 2 := by
    calc A_true ≤ (3 : ℝ) ^ (2 * t + 1) / ((Nat.factorial (2 * t + 1) : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hx3 _) (by positivity)
      _ ≤ 9 / 2 := three_pow_div_fact_le_nine_half t
  have htrue_step : x ^ (2 * (t + 1) + 1) / ((Nat.factorial (2 * (t + 1) + 1) : ℕ) : ℝ) =
      A_true * x ^ 2 / (d_t : ℝ) := by
    dsimp only [A_true, d_t]
    have hfac : ((Nat.factorial (2 * (t + 1) + 1) : ℕ) : ℝ) =
        (((2 * t + 2) * (2 * t + 3) : ℕ) : ℝ) * ((Nat.factorial (2 * t + 1) : ℕ) : ℝ) := by
      have h1 : 2 * (t + 1) + 1 = (2 * t + 2) + 1 := by ring
      have h2 : 2 * t + 2 = (2 * t + 1) + 1 := by ring
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]; push_cast; ring
    have hpow : x ^ (2 * (t + 1) + 1) = x ^ (2 * t + 1) * x ^ 2 := by
      have : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by ring
      rw [this, pow_add]
    rw [hfac, hpow]; ring
  set pSh := (termNat * x2Nat) / 2 ^ S
  have hpSh_err : |(pSh : ℝ) / (2 : ℝ) ^ S - ((termNat : ℝ) / (2 : ℝ) ^ S) * ((x2Nat : ℝ) / (2 : ℝ) ^ S)| ≤
      1 / (2 : ℝ) ^ S := by
    have hdm := Nat.div_add_mod (termNat * x2Nat) (2 ^ S)
    have hmod_lt : (termNat * x2Nat) % 2 ^ S < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
    have hdmR : (2 : ℝ) ^ S * (pSh : ℝ) + (((termNat * x2Nat) % 2 ^ S : ℕ) : ℝ) =
        (termNat : ℝ) * (x2Nat : ℝ) := by exact_mod_cast hdm
    have hsub : ((termNat : ℝ) / (2 : ℝ) ^ S) * ((x2Nat : ℝ) / (2 : ℝ) ^ S) - (pSh : ℝ) / (2 : ℝ) ^ S =
        (((termNat * x2Nat) % 2 ^ S : ℕ) : ℝ) / ((2 : ℝ) ^ S * (2 : ℝ) ^ S) := by
      field_simp [h2SR.ne']; linarith
    rw [abs_sub_comm, hsub, abs_of_nonneg (by positivity)]
    have hltR : (((termNat * x2Nat) % 2 ^ S : ℕ) : ℝ) ≤ (2 : ℝ) ^ S := by exact_mod_cast hmod_lt.le
    calc _ ≤ (2 : ℝ) ^ S / ((2 : ℝ) ^ S * (2 : ℝ) ^ S) := div_le_div_of_nonneg_right hltR (by positivity)
      _ = 1 / (2 : ℝ) ^ S := by field_simp [h2SR.ne']
  have hdiv_err : |((pSh / d_t : ℕ) : ℝ) / (2 : ℝ) ^ S - ((pSh : ℝ) / (2 : ℝ) ^ S) / (d_t : ℝ)| ≤
      1 / (2 : ℝ) ^ S := by
    have hdm := Nat.div_add_mod pSh d_t
    have hmod_lt : pSh % d_t < d_t := Nat.mod_lt _ hdt_pos
    have hdmR : (d_t : ℝ) * ((pSh / d_t : ℕ) : ℝ) + ((pSh % d_t : ℕ) : ℝ) = (pSh : ℝ) := by exact_mod_cast hdm
    have hdtR : (0 : ℝ) < (d_t : ℝ) := Nat.cast_pos.mpr hdt_pos
    have hsub : ((pSh : ℝ) / (2 : ℝ) ^ S) / (d_t : ℝ) - ((pSh / d_t : ℕ) : ℝ) / (2 : ℝ) ^ S =
        ((pSh % d_t : ℕ) : ℝ) / ((2 : ℝ) ^ S * (d_t : ℝ)) := by
      field_simp [h2SR.ne', hdtR.ne']; linarith
    rw [abs_sub_comm, hsub, abs_of_nonneg (by positivity)]
    have hltR : ((pSh % d_t : ℕ) : ℝ) ≤ (d_t : ℝ) := by exact_mod_cast hmod_lt.le
    calc _ ≤ (d_t : ℝ) / ((2 : ℝ) ^ S * (d_t : ℝ)) := div_le_div_of_nonneg_right hltR (by positivity)
      _ = 1 / (2 : ℝ) ^ S := by field_simp [hdtR.ne']
  have hprod_err : |((termNat : ℝ) / (2 : ℝ) ^ S) * ((x2Nat : ℝ) / (2 : ℝ) ^ S) - A_true * x ^ 2| ≤
      (if t = 0 then 3 else 59) / (2 : ℝ) ^ S := by
    have hx2_le9 : (x2Nat : ℝ) / (2 : ℝ) ^ S ≤ 9 := by
      rw [div_le_iff₀ h2SR]; exact_mod_cast hx2_le
    have hx2_nn : 0 ≤ (x2Nat : ℝ) / (2 : ℝ) ^ S := by positivity
    have hdecomp : ((termNat : ℝ) / (2 : ℝ) ^ S) * ((x2Nat : ℝ) / (2 : ℝ) ^ S) - A_true * x ^ 2 =
        (((termNat : ℝ) / (2 : ℝ) ^ S) - A_true) * ((x2Nat : ℝ) / (2 : ℝ) ^ S) -
        A_true * (x ^ 2 - (x2Nat : ℝ) / (2 : ℝ) ^ S) := by ring
    rw [hdecomp]
    have htri := abs_sub
      ((((termNat : ℝ) / (2 : ℝ) ^ S) - A_true) * ((x2Nat : ℝ) / (2 : ℝ) ^ S))
      (A_true * (x ^ 2 - (x2Nat : ℝ) / (2 : ℝ) ^ S))
    rw [abs_mul, abs_mul, abs_of_nonneg hx2_nn, abs_of_nonneg hA_nn, abs_of_nonneg hx2_err.1] at htri
    by_cases ht0 : t = 0
    · subst ht0
      have hst0 : (termNat : ℝ) / (2 : ℝ) ^ S = A_true := by
        simpa [A_true] using ht0_exact rfl
      rw [hst0] at htri ⊢
      simp only [sub_self, zero_mul, zero_sub, abs_neg, abs_zero, zero_add] at htri ⊢
      have hA3 : A_true ≤ 3 := by simp only [A_true, mul_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]; exact hx3
      have hmul : A_true * (x ^ 2 - (x2Nat : ℝ) / (2 : ℝ) ^ S) ≤ 3 * (1 / (2 : ℝ) ^ S) :=
        mul_le_mul hA3 hx2_err.2 hx2_err.1 (by norm_num)
      simp only [↓reduceIte]
      linarith [show 3 * (1 / (2 : ℝ) ^ S) = 3 / (2 : ℝ) ^ S by ring]
    · simp only [ht0, ↓reduceIte]
      have hm1 : |(termNat : ℝ) / (2 : ℝ) ^ S - A_true| * ((x2Nat : ℝ) / (2 : ℝ) ^ S) ≤
          (6 / (2 : ℝ) ^ S) * 9 := mul_le_mul hterm_err hx2_le9 hx2_nn (by positivity)
      have hm2 : A_true * (x ^ 2 - (x2Nat : ℝ) / (2 : ℝ) ^ S) ≤ (9 / 2) * (1 / (2 : ℝ) ^ S) :=
        mul_le_mul hA_le hx2_err.2 hx2_err.1 (by norm_num)
      have h59 : (6 / (2 : ℝ) ^ S) * 9 + (9 / 2) * (1 / (2 : ℝ) ^ S) ≤ 59 / (2 : ℝ) ^ S := by
        rw [show (6 / (2 : ℝ) ^ S) * 9 + (9 / 2) * (1 / (2 : ℝ) ^ S) = (117 / 2) / (2 : ℝ) ^ S by ring]
        exact div_le_div_of_nonneg_right (by norm_num) h2SR.le
      linarith
  have herr : |((pSh / d_t : ℕ) : ℝ) / (2 : ℝ) ^ S -
      x ^ (2 * (t + 1) + 1) / ((Nat.factorial (2 * (t + 1) + 1) : ℕ) : ℝ)| ≤ 6 / (2 : ℝ) ^ S := by
    rw [htrue_step]
    have hdtR : (0 : ℝ) < (d_t : ℝ) := Nat.cast_pos.mpr hdt_pos
    have htri1 := abs_sub_le (((pSh / d_t : ℕ) : ℝ) / (2 : ℝ) ^ S)
      (((pSh : ℝ) / (2 : ℝ) ^ S) / (d_t : ℝ)) (A_true * x ^ 2 / (d_t : ℝ))
    have hdiv_comb : |((pSh : ℝ) / (2 : ℝ) ^ S) / (d_t : ℝ) - A_true * x ^ 2 / (d_t : ℝ)| ≤
        ((if t = 0 then 3 else 59) + 1) / ((d_t : ℝ) * (2 : ℝ) ^ S) := by
      rw [← sub_div, abs_div, abs_of_pos hdtR]
      have htri2 := abs_sub_le ((pSh : ℝ) / (2 : ℝ) ^ S)
        (((termNat : ℝ) / (2 : ℝ) ^ S) * ((x2Nat : ℝ) / (2 : ℝ) ^ S)) (A_true * x ^ 2)
      rw [show ((if t = 0 then (3 : ℝ) else 59) + 1) / ((d_t : ℝ) * (2 : ℝ) ^ S) =
        (((if t = 0 then (3 : ℝ) else 59) + 1) / (2 : ℝ) ^ S) / (d_t : ℝ) by ring]
      exact div_le_div_of_nonneg_right
        (by linarith [show 1 / (2 : ℝ) ^ S + (if t = 0 then (3 : ℝ) else 59) / (2 : ℝ) ^ S =
          ((if t = 0 then (3 : ℝ) else 59) + 1) / (2 : ℝ) ^ S by ring]) hdtR.le
    have hfrac_le5 : ((if t = 0 then (3 : ℝ) else 59) + 1) / ((d_t : ℝ) * (2 : ℝ) ^ S) ≤ 5 / (2 : ℝ) ^ S := by
      rw [div_le_div_iff₀ (by positivity) h2SR]
      by_cases ht0 : t = 0
      · subst ht0; simp only [↓reduceIte, d_t]; push_cast; linarith [h2SR]
      · simp only [ht0, ↓reduceIte]
        have hdt20 : (20 : ℝ) ≤ (d_t : ℝ) := by
          have hnat : 20 ≤ (2 * t + 2) * (2 * t + 3) :=
            calc 20 = 4 * 5 := by norm_num
              _ ≤ (2 * t + 2) * (2 * t + 3) := Nat.mul_le_mul (by omega) (by omega)
          exact_mod_cast hnat
        have h60 : (60 : ℝ) ≤ 5 * (d_t : ℝ) := by linarith
        calc ((59 : ℝ) + 1) * (2 : ℝ) ^ S = 60 * (2 : ℝ) ^ S := by ring
          _ ≤ (5 * (d_t : ℝ)) * (2 : ℝ) ^ S := mul_le_mul_of_nonneg_right h60 h2SR.le
          _ = 5 * ((d_t : ℝ) * (2 : ℝ) ^ S) := by ring
    linarith [show 1 / (2 : ℝ) ^ S + 5 / (2 : ℝ) ^ S = 6 / (2 : ℝ) ^ S by ring]
  refine ⟨?_, herr⟩
  have hA1_le : x ^ (2 * (t + 1) + 1) / ((Nat.factorial (2 * (t + 1) + 1) : ℕ) : ℝ) ≤ 9 / 2 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hx3 _) (by positivity)).trans
      (three_pow_div_fact_le_nine_half (t + 1))
  have h6le : 6 / (2 : ℝ) ^ S ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h2SR (by norm_num)]
    have : 12 ≤ 2 ^ S := (show 12 ≤ 2 ^ 12 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) hS)
    have hR : ((12 : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hR; linarith
  have hle5R : ((pSh / d_t : ℕ) : ℝ) / (2 : ℝ) ^ S ≤ 5 := by
    linarith [(abs_le.mp herr).2]
  have hle5 := (div_le_iff₀ h2SR).mp hle5R
  exact_mod_cast (show ((pSh / d_t : ℕ) : ℝ) ≤ ((5 * 2 ^ S : ℕ) : ℝ) by push_cast; linarith)

/-- **Contractive Fixed-Point Accuracy Theorem for `ramApproxSin M S x_fp`:**
    For `12 ≤ S ≤ M` and `wordToNat x_fp ≤ 3 * 2^S`, the signed output represents `sin(x_fp / 2^S)`
    within `(6 * M + 1) / 2^S`! -/
theorem ramApproxSin_spec (M S : ℕ) (hS : 12 ≤ S) (hSM : S ≤ M) (x_fp : BitWord (S + 4))
    (hx_le : wordToNat x_fp ≤ 3 * 2 ^ S) :
    let x : ℝ := (wordToNat x_fp : ℝ) / (2 : ℝ) ^ S
    |(intWordToInt (ramApproxSin M S x_fp).val : ℝ) / (2 : ℝ) ^ S - Real.sin x| ≤
      (6 * (M : ℝ) + 1) / (2 : ℝ) ^ S := by
  have hM : 12 ≤ M := hS.trans hSM
  intro x
  set W := sinWordWidth M S
  have h2SR : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hx3 : x ≤ 3 := by
    dsimp only [x]; rw [div_le_iff₀ h2SR]; exact_mod_cast hx_le
  have hW_ge : S + 4 ≤ W := by dsimp only [W, sinWordWidth]; omega
  let xExt : BitWord W := wireResizeWord W x_fp
  have hxExt : wordToNat xExt = wordToNat x_fp := wordToNat_wireResize_of_le hW_ge x_fp
  let x2Wide := (shiftAddMul W xExt xExt).val
  have hx2Wide : wordToNat x2Wide = wordToNat x_fp * wordToNat x_fp := by
    rw [shiftAddMul_spec, hxExt]
  let x2 : BitWord W := wireShiftRight W S x2Wide
  have hx2_lt : wordToNat x2Wide < 2 ^ (W + S) := by
    rw [hx2Wide]
    have h1 : wordToNat x_fp * wordToNat x_fp ≤ 9 * 2 ^ (2 * S) := by
      have := Nat.mul_le_mul hx_le hx_le
      calc wordToNat x_fp * wordToNat x_fp ≤ (3 * 2 ^ S) * (3 * 2 ^ S) := this
        _ = 9 * 2 ^ (2 * S) := by rw [two_mul, pow_add]; ring
    have h2 : 9 * 2 ^ (2 * S) < 2 ^ (2 * S + 4) := by
      rw [pow_add, show (2 : ℕ) ^ 4 = 16 by norm_num]; have := Nat.two_pow_pos (2 * S); omega
    have h3 : 2 ^ (2 * S + 4) ≤ 2 ^ (W + S) :=
      Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, sinWordWidth]; omega)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  have hx2_nat : wordToNat x2 = (wordToNat x_fp * wordToNat x_fp) / 2 ^ S := by
    rw [wordToNat_wireShiftRight_of_lt x2Wide hx2_lt, hx2Wide]
  have hx2_le : wordToNat x2 ≤ 9 * 2 ^ S := by
    rw [hx2_nat]
    have h1 : wordToNat x_fp * wordToNat x_fp ≤ (9 * 2 ^ S) * 2 ^ S := by
      have := Nat.mul_le_mul hx_le hx_le; linarith
    exact Nat.div_le_of_le_mul (by linarith)
  have hx2_err : 0 ≤ x ^ 2 - (wordToNat x2 : ℝ) / (2 : ℝ) ^ S ∧
      x ^ 2 - (wordToNat x2 : ℝ) / (2 : ℝ) ^ S ≤ 1 / (2 : ℝ) ^ S := by
    rw [hx2_nat]
    have hdm := Nat.div_add_mod (wordToNat x_fp * wordToNat x_fp) (2 ^ S)
    have hmod_lt : (wordToNat x_fp * wordToNat x_fp) % 2 ^ S < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
    have hdmR : (2 : ℝ) ^ S * (((wordToNat x_fp * wordToNat x_fp) / 2 ^ S : ℕ) : ℝ) +
        (((wordToNat x_fp * wordToNat x_fp) % 2 ^ S : ℕ) : ℝ) =
        (wordToNat x_fp : ℝ) * (wordToNat x_fp : ℝ) := by exact_mod_cast hdm
    have hsub : x ^ 2 - (((wordToNat x_fp * wordToNat x_fp) / 2 ^ S : ℕ) : ℝ) / (2 : ℝ) ^ S =
        (((wordToNat x_fp * wordToNat x_fp) % 2 ^ S : ℕ) : ℝ) / ((2 : ℝ) ^ S * (2 : ℝ) ^ S) := by
      dsimp only [x]; rw [div_pow, sq]; field_simp [h2SR.ne']; linarith
    rw [hsub]
    constructor
    · positivity
    · have hltR : (((wordToNat x_fp * wordToNat x_fp) % 2 ^ S : ℕ) : ℝ) ≤ (2 : ℝ) ^ S := by exact_mod_cast hmod_lt.le
      calc _ ≤ (2 : ℝ) ^ S / ((2 : ℝ) ^ S * (2 : ℝ) ^ S) := div_le_div_of_nonneg_right hltR (by positivity)
        _ = 1 / (2 : ℝ) ^ S := by field_simp [h2SR.ne']
  let step : ℕ → (BitWord W × BitWord W × BitWord W) → RAMComp (BitWord W × BitWord W × BitWord W) :=
    fun j st =>
      (RAMComp.ramRippleAdd W st.1 st.2.2 false).bind fun posAdd =>
        (RAMComp.ramRippleAdd W st.2.1 st.2.2 false).bind fun negAdd =>
          (RAMComp.ramWordMux W (decide (j % 2 = 0)) posAdd.1 st.1).bind fun pos' =>
            (RAMComp.ramWordMux W (decide (j % 2 = 0)) st.2.1 negAdd.1).bind fun neg' =>
              (RAMComp.ramShiftAddMul W st.2.2 x2).bind fun prodWide =>
                let prodSh : BitWord W := wireShiftRight W S prodWide
                let denW : BitWord W := natToWord W ((2 * j + 2) * (2 * j + 3))
                (RAMComp.ramBinDivMod W prodSh denW).bind fun nxt =>
                  RAMComp.pure (pos', neg', nxt.1)
  have hinv : ∀ (t : ℕ) (ht : t ≤ M),
      let st := (RAMComp.iter t (zeroWord W, zeroWord W, xExt) (fun i => step i.val)).val
      wordToNat st.1 ≤ 5 * t * 2 ^ S ∧
      wordToNat st.2.1 ≤ 5 * t * 2 ^ S ∧
      wordToNat st.2.2 ≤ 5 * 2 ^ S ∧
      |(wordToNat st.2.2 : ℝ) / (2 : ℝ) ^ S - x ^ (2 * t + 1) / ((Nat.factorial (2 * t + 1) : ℕ) : ℝ)| ≤
        6 / (2 : ℝ) ^ S ∧
      |(((wordToNat st.1 : ℝ) - (wordToNat st.2.1 : ℝ)) / (2 : ℝ) ^ S) -
        ∑ j ∈ Finset.range t, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((Nat.factorial (2 * j + 1) : ℕ) : ℝ)| ≤
        6 * (t : ℝ) / (2 : ℝ) ^ S := by
    intro t ht
    induction t with
    | zero =>
        simp only [RAMComp.iter, RAMComp.pure_val, wordToNat_zeroWord, hxExt, mul_zero, zero_mul,
          le_refl, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, Finset.range_zero,
          Finset.sum_empty, Nat.cast_zero, sub_self, zero_div, abs_zero, true_and, and_true]
        exact ⟨by omega, by simp only [x, sub_self, abs_zero]; positivity⟩
    | succ t ih =>
        obtain ⟨hpos_le, hneg_le, hterm_le, hterm_err, hsum_err⟩ := ih (by omega)
        set st := (RAMComp.iter t (zeroWord W, zeroWord W, xExt) (fun i => step i.val)).val
        have hcap : 5 * (t + 1) * 2 ^ S < 2 ^ W := by
          have h5t : 5 * (t + 1) < 2 ^ (M + 4) := by
            have hlt : M + 1 < 2 ^ (M + 1) := Nat.lt_two_pow_self
            have hpow : 2 ^ (M + 4) = 8 * 2 ^ (M + 1) := by rw [pow_add]; ring
            omega
          have h1 : 5 * (t + 1) * 2 ^ S < 2 ^ (M + 4) * 2 ^ S :=
            Nat.mul_lt_mul_of_pos_right h5t (Nat.two_pow_pos S)
          have h2 : 2 ^ (M + 4) * 2 ^ S ≤ 2 ^ W := by
            rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, sinWordWidth]; omega)
          exact lt_of_lt_of_le h1 h2
        have hpos_add : wordToNat (rippleAdd W st.1 st.2.2 false).val.1 = wordToNat st.1 + wordToNat st.2.2 := by
          have h := rippleAdd_spec W st.1 st.2.2 false
          simp only [Bool.toNat_false, add_zero] at h
          have hlt : wordToNat st.1 + wordToNat st.2.2 < 2 ^ W := by
            have : 5 * t * 2 ^ S + 5 * 2 ^ S = 5 * (t + 1) * 2 ^ S := by ring
            omega
          have hc : (rippleAdd W st.1 st.2.2 false).val.2 = false := by
            cases hc' : (rippleAdd W st.1 st.2.2 false).val.2
            · rfl
            · rw [hc'] at h; simp at h; omega
          rw [hc] at h; simp at h; exact h
        have hneg_add : wordToNat (rippleAdd W st.2.1 st.2.2 false).val.1 = wordToNat st.2.1 + wordToNat st.2.2 := by
          have h := rippleAdd_spec W st.2.1 st.2.2 false
          simp only [Bool.toNat_false, add_zero] at h
          have hlt : wordToNat st.2.1 + wordToNat st.2.2 < 2 ^ W := by
            have : 5 * t * 2 ^ S + 5 * 2 ^ S = 5 * (t + 1) * 2 ^ S := by ring
            omega
          have hc : (rippleAdd W st.2.1 st.2.2 false).val.2 = false := by
            cases hc' : (rippleAdd W st.2.1 st.2.2 false).val.2
            · rfl
            · rw [hc'] at h; simp at h; omega
          rw [hc] at h; simp at h; exact h
        let prodWide := (shiftAddMul W st.2.2 x2).val
        have hprodWide : wordToNat prodWide = wordToNat st.2.2 * wordToNat x2 := shiftAddMul_spec W st.2.2 x2
        have hprodWide_lt : wordToNat prodWide < 2 ^ (W + S) := by
          rw [hprodWide]
          have h1 : wordToNat st.2.2 * wordToNat x2 ≤ 45 * 2 ^ (2 * S) := by
            have := Nat.mul_le_mul hterm_le hx2_le
            calc _ ≤ (5 * 2 ^ S) * (9 * 2 ^ S) := this
              _ = 45 * 2 ^ (2 * S) := by rw [two_mul, pow_add]; ring
          have h2 : 45 * 2 ^ (2 * S) < 2 ^ (2 * S + 6) := by
            rw [pow_add, show (2 : ℕ) ^ 6 = 64 by norm_num]; have := Nat.two_pow_pos (2 * S); omega
          have h3 : 2 ^ (2 * S + 6) ≤ 2 ^ (W + S) :=
            Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, sinWordWidth]; omega)
          exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
        have hprodSh_nat : wordToNat (wireShiftRight W S prodWide) =
            (wordToNat st.2.2 * wordToNat x2) / 2 ^ S := by
          rw [wordToNat_wireShiftRight_of_lt prodWide hprodWide_lt, hprodWide]
        set d_t : ℕ := (2 * t + 2) * (2 * t + 3)
        have hdt_pos : 0 < d_t := by dsimp only [d_t]; positivity
        have hdt_lt : d_t < 2 ^ W := by
          have h1 : d_t ≤ (2 * M + 3) ^ 2 := by
            dsimp only [d_t]; rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
          have h2 : 2 * M + 3 < 2 ^ (M + 2) := by
            have hlt := Nat.lt_two_pow_self (n := M + 1)
            have hpow : 2 ^ (M + 2) = 2 * 2 ^ (M + 1) := by rw [pow_succ']
            omega
          have h3 : (2 * M + 3) ^ 2 < 2 ^ (2 * M + 4) := by
            calc (2 * M + 3) ^ 2 < (2 ^ (M + 2)) ^ 2 := Nat.pow_lt_pow_left h2 (by norm_num)
              _ = 2 ^ (2 * M + 4) := by rw [← pow_mul, show (M + 2) * 2 = 2 * M + 4 by ring]
          have h4 : 2 ^ (2 * M + 4) ≤ 2 ^ W :=
            Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, sinWordWidth]; omega)
          exact lt_of_le_of_lt h1 (lt_of_lt_of_le h3 h4)
        have hnxt_nat : wordToNat (binDivMod W (wireShiftRight W S prodWide) (natToWord W d_t)).val.1 =
            ((wordToNat st.2.2 * wordToNat x2) / 2 ^ S) / d_t := by
          have hs := binDivMod_spec W (wireShiftRight W S prodWide) (natToWord W d_t)
            (by rw [wordToNat_natToWord_of_lt hdt_lt]; exact hdt_pos)
          rw [hs.1, hprodSh_nat, wordToNat_natToWord_of_lt hdt_lt]
        have ⟨hnxt_le, hnxt_err⟩ := ramApproxSin_step_err S t hS x hx0 hx3 (wordToNat st.2.2) (wordToNat x2)
          hx2_le hx2_err hterm_err (fun ht0 => by subst ht0; simp [st, RAMComp.iter, hxExt, x])
        have hst'_eq :
            (RAMComp.iter (t + 1) (zeroWord W, zeroWord W, xExt) (fun i => step i.val)).val =
            (step t st).val :=
          iter_succ_val t (zeroWord W, zeroWord W, xExt) (fun i => step i.val)
        rw [hst'_eq]
        have h1 : wordToNat (step t st).val.1 =
            if t % 2 = 0 then wordToNat st.1 + wordToNat st.2.2 else wordToNat st.1 := by
          simp only [step, RAMComp.bind_val, RAMComp.pure_val, ramRippleAdd_val, ramWordMux_val, wordMux_val]
          by_cases hev : t % 2 = 0
          · simp [hev, hpos_add]
          · simp [hev]
        have h2 : wordToNat (step t st).val.2.1 =
            if t % 2 = 0 then wordToNat st.2.1 else wordToNat st.2.1 + wordToNat st.2.2 := by
          simp only [step, RAMComp.bind_val, RAMComp.pure_val, ramRippleAdd_val, ramWordMux_val, wordMux_val]
          by_cases hev : t % 2 = 0
          · simp [hev]
          · simp [hev, hneg_add]
        have h3 : wordToNat (step t st).val.2.2 =
            (wordToNat st.2.2 * wordToNat x2) / 2 ^ S / ((2 * t + 2) * (2 * t + 3)) := by
          simp only [step, RAMComp.bind_val, RAMComp.pure_val, ramShiftAddMul_val, ramBinDivMod_val]
          dsimp only [prodWide, d_t] at hnxt_nat
          exact hnxt_nat
        dsimp only
        rw [h1, h2, h3]
        refine ⟨?_, ?_, hnxt_le, hnxt_err, ?_⟩
        · split_ifs
          · have : 5 * t * 2 ^ S + 5 * 2 ^ S = 5 * (t + 1) * 2 ^ S := by ring
            omega
          · have : 5 * t * 2 ^ S ≤ 5 * (t + 1) * 2 ^ S := Nat.mul_le_mul_right _ (by omega)
            omega
        · split_ifs
          · have : 5 * t * 2 ^ S ≤ 5 * (t + 1) * 2 ^ S := Nat.mul_le_mul_right _ (by omega)
            omega
          · have : 5 * t * 2 ^ S + 5 * 2 ^ S = 5 * (t + 1) * 2 ^ S := by ring
            omega
        · rw [Finset.sum_range_succ]
          by_cases hev : t % 2 = 0
          · simp only [hev, ↓reduceIte]
            have hm1 : (-1 : ℝ) ^ t = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
            rw [hm1, one_mul, Nat.cast_add]
            have hdecomp : (((wordToNat st.1 : ℝ) + (wordToNat st.2.2 : ℝ)) - (wordToNat st.2.1 : ℝ)) / (2 : ℝ) ^ S -
                ((∑ j ∈ Finset.range t, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((Nat.factorial (2 * j + 1) : ℕ) : ℝ)) +
                  x ^ (2 * t + 1) / ((Nat.factorial (2 * t + 1) : ℕ) : ℝ)) =
                ((((wordToNat st.1 : ℝ) - (wordToNat st.2.1 : ℝ)) / (2 : ℝ) ^ S) -
                  ∑ j ∈ Finset.range t, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((Nat.factorial (2 * j + 1) : ℕ) : ℝ)) +
                ((wordToNat st.2.2 : ℝ) / (2 : ℝ) ^ S - x ^ (2 * t + 1) / ((Nat.factorial (2 * t + 1) : ℕ) : ℝ)) := by ring
            rw [hdecomp]
            have htri := abs_add_le
              ((((wordToNat st.1 : ℝ) - (wordToNat st.2.1 : ℝ)) / (2 : ℝ) ^ S) -
                ∑ j ∈ Finset.range t, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((Nat.factorial (2 * j + 1) : ℕ) : ℝ))
              ((wordToNat st.2.2 : ℝ) / (2 : ℝ) ^ S - x ^ (2 * t + 1) / ((Nat.factorial (2 * t + 1) : ℕ) : ℝ))
            have h6t : 6 * ((t + 1 : ℕ) : ℝ) / (2 : ℝ) ^ S = 6 * (t : ℝ) / (2 : ℝ) ^ S + 6 / (2 : ℝ) ^ S := by
              push_cast; ring
            linarith
          · simp only [hev, ↓reduceIte]
            have hm1 : (-1 : ℝ) ^ t = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
            rw [hm1, Nat.cast_add]
            have hdecomp : ((wordToNat st.1 : ℝ) - ((wordToNat st.2.1 : ℝ) + (wordToNat st.2.2 : ℝ))) / (2 : ℝ) ^ S -
                ((∑ j ∈ Finset.range t, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((Nat.factorial (2 * j + 1) : ℕ) : ℝ)) +
                  (-1 : ℝ) * x ^ (2 * t + 1) / ((Nat.factorial (2 * t + 1) : ℕ) : ℝ)) =
                ((((wordToNat st.1 : ℝ) - (wordToNat st.2.1 : ℝ)) / (2 : ℝ) ^ S) -
                  ∑ j ∈ Finset.range t, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((Nat.factorial (2 * j + 1) : ℕ) : ℝ)) -
                ((wordToNat st.2.2 : ℝ) / (2 : ℝ) ^ S - x ^ (2 * t + 1) / ((Nat.factorial (2 * t + 1) : ℕ) : ℝ)) := by ring
            rw [hdecomp]
            have htri := abs_sub
              ((((wordToNat st.1 : ℝ) - (wordToNat st.2.1 : ℝ)) / (2 : ℝ) ^ S) -
                ∑ j ∈ Finset.range t, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((Nat.factorial (2 * j + 1) : ℕ) : ℝ))
              ((wordToNat st.2.2 : ℝ) / (2 : ℝ) ^ S - x ^ (2 * t + 1) / ((Nat.factorial (2 * t + 1) : ℕ) : ℝ))
            have h6t : 6 * ((t + 1 : ℕ) : ℝ) / (2 : ℝ) ^ S = 6 * (t : ℝ) / (2 : ℝ) ^ S + 6 / (2 : ℝ) ^ S := by
              push_cast; ring
            linarith
  have hM_inv := hinv M le_rfl
  set final := (RAMComp.iter M (zeroWord W, zeroWord W, xExt) (fun i => step i.val)).val
  have hval_int : intWordToInt (ramApproxSin M S x_fp).val =
      (wordToNat final.1 : ℤ) - (wordToNat final.2.1 : ℤ) := by
    have hdef : (ramApproxSin M S x_fp).val =
        (intSub (W + 1) (snocBit final.1 false) (snocBit final.2.1 false)).val := by
      unfold ramApproxSin
      simp only [RAMComp.bind_val, ramShiftAddMul_val, ramIntSub_val]
      rfl
    rw [hdef, intSub_spec]
    have hsnoc : ∀ u : BitWord W, intWordToInt (snocBit u false) = (wordToNat u : ℤ) := fun u => by
      rw [intWordToInt_eq_sub, wordToNat_snocBit]
      have hlast : snocBit u false (Fin.last W) = false := by simp only [snocBit, Fin.snoc_last]
      simp only [hlast, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, mul_zero, add_zero, sub_zero]
    rw [hsnoc final.1, hsnoc final.2.1]
  rw [hval_int, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have htr := (sin_cos_taylor_err_le M hx0).2
  have htr_bd : x ^ (2 * M + 1) / ((Nat.factorial (2 * M + 1) : ℕ) : ℝ) ≤ 1 / (2 : ℝ) ^ S := by
    calc x ^ (2 * M + 1) / ((Nat.factorial (2 * M + 1) : ℕ) : ℝ)
        ≤ (3 : ℝ) ^ (2 * M + 1) / ((Nat.factorial (2 * M + 1) : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hx3 _) (by positivity)
      _ ≤ 1 / (2 : ℝ) ^ M := three_pow_div_fact_le_inv_two_pow M hM
      _ ≤ 1 / (2 : ℝ) ^ S :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hSM)
  have htri := abs_sub_le (((wordToNat final.1 : ℝ) - (wordToNat final.2.1 : ℝ)) / (2 : ℝ) ^ S)
    (∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((Nat.factorial (2 * j + 1) : ℕ) : ℝ))
    (Real.sin x)
  rw [abs_sub_comm (∑ j ∈ Finset.range M, _)] at htri
  linarith [hM_inv.2.2.2.2, htr, htr_bd, htri,
    show 6 * (M : ℝ) / (2 : ℝ) ^ S + 1 / (2 : ℝ) ^ S = (6 * (M : ℝ) + 1) / (2 : ℝ) ^ S by ring]

/-- Working bit-width for `ramApproxCalibRatio m_bits k S`. -/
def calibRatioWidth (m_bits k S : ℕ) : ℕ :=
  max (trigWordWidth S S) (max (sinWordWidth S S + 2) (m_bits + Nat.clog 2 (k + 1) + S + 24))

/-- **100% Computable `RAMComp` Evaluator for `calibRatio k t̂ = sin(π t̂) / sin(π k t̂)`:**
    uses ZERO exact real operations — composes `ramApproxPi S S`, unsigned multiply-and-shift,
    `ramApproxSin S S`, clamping to nonnegative / positive, and ONE `ramBinDivMod`!
    Returns an unsigned `BitWord (calibRatioWidth m_bits k S)` representing `r_hat / 2^S`
    with `0` RAM accesses and polynomial 1-bit Boolean gate count. -/
def ramApproxCalibRatio (m_bits : ℕ) (d_med : BitWord (m_bits + 1)) (k S : ℕ) :
    RAMComp (BitWord (calibRatioWidth m_bits k S)) :=
  let W := calibRatioWidth m_bits k S
  let Wsin := sinWordWidth S S + 2
  (ramApproxPi S S).bind fun pi_fp =>
    let piExt : BitWord W := wireResizeWord W pi_fp
    let dExt : BitWord W := wireResizeWord W d_med
    let kW : BitWord W := natToWord W k
    (RAMComp.ramShiftAddMul W piExt dExt).bind fun pdWide =>
      let x1 : BitWord (S + 4) := wireShiftRight (S + 4) m_bits pdWide
      (RAMComp.ramShiftAddMul W kW dExt).bind fun kdWide =>
        let kd : BitWord W := wireResizeWord W kdWide
        (RAMComp.ramShiftAddMul W piExt kd).bind fun pkdWide =>
          let x2 : BitWord (S + 4) := wireShiftRight (S + 4) m_bits pkdWide
          (ramApproxSin S S x1).bind fun s1Signed =>
            (ramApproxSin S S x2).bind fun s2Signed =>
              (RAMComp.ramIntCmp Wsin (zeroWord Wsin) s1Signed).bind fun s1Pos =>
                (RAMComp.ramWordMux Wsin s1Pos s1Signed (zeroWord Wsin)).bind fun s1Clamp =>
                  let oneW : BitWord Wsin := natToWord Wsin 1
                  (RAMComp.ramIntCmp Wsin oneW s2Signed).bind fun s2Ge1 =>
                    (RAMComp.ramWordMux Wsin s2Ge1 s2Signed oneW).bind fun s2Clamp =>
                      let numSh : BitWord W := wireShiftLeft W S s1Clamp
                      let denExt : BitWord W := wireResizeWord W s2Clamp
                      (RAMComp.ramBinDivMod W numSh denExt).bind fun qRes =>
                        RAMComp.pure qRes.1

lemma ramApproxCalibRatio_ramZero (m_bits : ℕ) (d_med : BitWord (m_bits + 1)) (k S : ℕ) :
    (ramApproxCalibRatio m_bits d_med k S).cost.ramReads = 0 ∧
    (ramApproxCalibRatio m_bits d_med k S).cost.ramWrites = 0 ∧
    (ramApproxCalibRatio m_bits d_med k S).cost.ramBitCost = 0 := by
  have hp := ramApproxPi_ramZero S S
  have hs1 : ∀ u, (ramApproxSin S S u).cost.ramReads = 0 := fun u => (ramApproxSin_ramZero S S u).1
  have hs2 : ∀ u, (ramApproxSin S S u).cost.ramWrites = 0 := fun u => (ramApproxSin_ramZero S S u).2.1
  have hs3 : ∀ u, (ramApproxSin S S u).cost.ramBitCost = 0 := fun u => (ramApproxSin_ramZero S S u).2.2
  simp only [ramApproxCalibRatio, RAMComp.bind_cost, RAMComp.pure_cost, ramShiftAddMul_cost,
    ramIntCmp_cost, ramWordMux_cost, ramBinDivMod_cost, RAMCost.add_ramReads,
    RAMCost.add_ramWrites, RAMCost.add_ramBitCost, RAMCost.ofBits_ramReads,
    RAMCost.ofBits_ramWrites, RAMCost.ofBits_ramBitCost, RAMCost.zero_ramReads,
    RAMCost.zero_ramWrites, RAMCost.zero_ramBitCost,
    hp.1, hp.2.1, hp.2.2, hs1, hs2, hs3, add_zero, and_self]

lemma ramApproxCalibRatio_totalOps_le (m_bits : ℕ) (d_med : BitWord (m_bits + 1)) (k S : ℕ) :
    (ramApproxCalibRatio m_bits d_med k S).cost.totalOps ≤
      600 * (S + 1) * (calibRatioWidth m_bits k S) ^ 2 := by
  unfold ramApproxCalibRatio
  simp only [RAMComp.bind_cost, RAMComp.pure_cost, ramShiftAddMul_cost,
    ramIntCmp_cost, ramWordMux_cost, ramBinDivMod_cost, ramShiftAddMul_val,
    ramIntCmp_val, ramWordMux_val,
    RAMCost.add_totalOps, RAMCost.ofBits_totalOps, RAMCost.zero_totalOps, wordMux_steps, add_zero]
  set W := calibRatioWidth m_bits k S
  have hW_pi : trigWordWidth S S ≤ W := le_max_left _ _
  have hW_sin : sinWordWidth S S + 2 ≤ W := le_trans (le_max_left _ _) (le_max_right _ _)
  have hW1 : 1 ≤ W := by
    have : 1 ≤ trigWordWidth S S := by unfold trigWordWidth; omega
    omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hpi := (ramApproxPi_totalOps_le S S).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW_pi 2))
  have hs : ∀ u, (ramApproxSin S S u).cost.totalOps ≤ 100 * (S + 1) * W ^ 2 := fun u =>
    (ramApproxSin_totalOps_le S S u).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : sinWordWidth S S ≤ W) 2))
  set pi_fp := (ramApproxPi S S).val
  set x1 := wireShiftRight (S + 4) m_bits (shiftAddMul W (wireResizeWord W pi_fp) (wireResizeWord W d_med)).val
  set x2 := wireShiftRight (S + 4) m_bits (shiftAddMul W (wireResizeWord W pi_fp)
    (wireResizeWord W (shiftAddMul W (natToWord W k) (wireResizeWord W d_med)).val)).val
  have hs1 := hs x1
  have hs2 := hs x2
  have hm1 := shiftAddMul_steps_le W (wireResizeWord W pi_fp) (wireResizeWord W d_med)
  have hm2 := shiftAddMul_steps_le W (natToWord W k) (wireResizeWord W d_med)
  have hm3 := shiftAddMul_steps_le W (wireResizeWord W pi_fp)
    (wireResizeWord W (shiftAddMul W (natToWord W k) (wireResizeWord W d_med)).val)
  have hc1 := intCmp_steps_le (sinWordWidth S S + 2) (zeroWord (sinWordWidth S S + 2)) (ramApproxSin S S x1).val
  have hc2 := intCmp_steps_le (sinWordWidth S S + 2) (natToWord (sinWordWidth S S + 2) 1) (ramApproxSin S S x2).val
  have hdiv := binDivMod_steps_le W
    (wireShiftLeft W S (wordMux (sinWordWidth S S + 2)
      (intCmp (sinWordWidth S S + 2) (zeroWord (sinWordWidth S S + 2)) (ramApproxSin S S x1).val).val
      (ramApproxSin S S x1).val (zeroWord (sinWordWidth S S + 2))).val)
    (wireResizeWord W (wordMux (sinWordWidth S S + 2)
      (intCmp (sinWordWidth S S + 2) (natToWord (sinWordWidth S S + 2) 1) (ramApproxSin S S x2).val).val
      (ramApproxSin S S x2).val (natToWord (sinWordWidth S S + 2) 1)).val)
  have h4 : 18 * (sinWordWidth S S + 2) + 4 ≤ 22 * W ^ 2 := by
    have : sinWordWidth S S + 2 ≤ W ^ 2 := hW_sin.trans hWsq
    omega
  have h1 : 110 * W ^ 2 ≤ 190 * (S + 1) * W ^ 2 := by
    have : 190 * (S + 1) * W ^ 2 = 190 * W ^ 2 + 190 * S * W ^ 2 := by ring
    omega
  have hsum : 210 * (S + 1) * W ^ 2 + 100 * (S + 1) * W ^ 2 + 100 * (S + 1) * W ^ 2 +
      190 * (S + 1) * W ^ 2 = 600 * (S + 1) * W ^ 2 := by ring
  omega

private lemma two_pow_ge_280_mul_add_80 : ∀ n : ℕ, 16 ≤ n → 280 * n + 80 ≤ 2 ^ n := by
  intro n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction r with
  | zero => norm_num
  | succ r ih =>
      have ih' := ih (by omega)
      have hpow : 2 ^ (16 + (r + 1)) = 2 * 2 ^ (16 + r) := by
        rw [show 16 + (r + 1) = (16 + r) + 1 by ring, pow_succ']
      omega

private lemma ramApproxCalibRatio_args_err (m_bits : ℕ) (d_med : BitWord (m_bits + 1)) (k S : ℕ)
    (hS : 16 ≤ S)
    (ht_hi : (wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits ≤ 1 / 2)
    (hkt_hi : (k : ℝ) * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits) ≤ 3 / 4)
    (pi_fp : BitWord (trigWordWidth S S))
    (hpi : wordToNat pi_fp ≤ 4 * 2 ^ S ∧
      |(wordToNat pi_fp : ℝ) / (2 : ℝ) ^ S - Real.pi| ≤ (60 * (S : ℝ) + 20) / (2 : ℝ) ^ S) :
    let W := calibRatioWidth m_bits k S
    let t_hat : ℝ := (wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits
    let x1 : BitWord (S + 4) := wireShiftRight (S + 4) m_bits
      (shiftAddMul W (wireResizeWord W pi_fp) (wireResizeWord W d_med)).val
    let kd : BitWord W := wireResizeWord W (shiftAddMul W (natToWord W k) (wireResizeWord W d_med)).val
    let x2 : BitWord (S + 4) := wireShiftRight (S + 4) m_bits
      (shiftAddMul W (wireResizeWord W pi_fp) kd).val
    wordToNat x1 ≤ 3 * 2 ^ S ∧
    wordToNat x2 ≤ 3 * 2 ^ S ∧
    |(wordToNat x1 : ℝ) / (2 : ℝ) ^ S - Real.pi * t_hat| ≤ (60 * (S : ℝ) + 21) / (2 : ℝ) ^ S ∧
    |(wordToNat x2 : ℝ) / (2 : ℝ) ^ S - Real.pi * (k : ℝ) * t_hat| ≤ (60 * (S : ℝ) + 21) / (2 : ℝ) ^ S := by
  intro W t_hat x1 kd x2
  have h2SR : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have h2mR : (0 : ℝ) < (2 : ℝ) ^ m_bits := by positivity
  have ht0 : 0 ≤ t_hat := by positivity
  have hpi_err_le : (60 * (S : ℝ) + 20) / (2 : ℝ) ^ S ≤ 1 / 4 := by
    rw [div_le_div_iff₀ h2SR (by norm_num)]
    have hR : ((280 * S + 80 : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by exact_mod_cast two_pow_ge_280_mul_add_80 S hS
    push_cast at hR; linarith
  have hpi_le35 : (wordToNat pi_fp : ℝ) / (2 : ℝ) ^ S ≤ 3.5 := by
    have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
    linarith [(abs_le.mp hpi.2).2]
  have hW_pi : trigWordWidth S S ≤ W := le_max_left _ _
  have hW_d : m_bits + 1 ≤ W := by
    have : m_bits + Nat.clog 2 (k + 1) + S + 24 ≤ W := le_trans (le_max_right _ _) (le_max_right _ _)
    omega
  have hk_lt_W : k < 2 ^ W := by
    have h1 : k + 1 ≤ 2 ^ Nat.clog 2 (k + 1) := Nat.le_pow_clog (by norm_num) (k + 1)
    have h2 : Nat.clog 2 (k + 1) ≤ W := by
      have : m_bits + Nat.clog 2 (k + 1) + S + 24 ≤ W := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    have h3 : 2 ^ Nat.clog 2 (k + 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) h2
    omega
  have hd_le_half : 2 * wordToNat d_med ≤ 2 ^ m_bits := by
    have h1 := (div_le_iff₀ h2mR).mp ht_hi
    have h2 : (2 * wordToNat d_med : ℝ) ≤ (2 ^ m_bits : ℝ) := by linarith
    exact_mod_cast h2
  have hkd_le_34 : 4 * (k * wordToNat d_med) ≤ 3 * 2 ^ m_bits := by
    have h1 : (k : ℝ) * (wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits ≤ 3 / 4 := by
      simpa [mul_div_assoc] using hkt_hi
    have h2 := (div_le_iff₀ h2mR).mp h1
    have h3 : ((4 * (k * wordToNat d_med) : ℕ) : ℝ) ≤ ((3 * 2 ^ m_bits : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  set pdWide := (shiftAddMul W (wireResizeWord W pi_fp) (wireResizeWord W d_med)).val
  have hpd_val : wordToNat pdWide = wordToNat pi_fp * wordToNat d_med := by
    rw [shiftAddMul_spec, wordToNat_wireResize_of_le hW_pi, wordToNat_wireResize_of_le hW_d]
  have hpd_lt : wordToNat pdWide < 2 ^ (S + 4 + m_bits) := by
    rw [hpd_val]
    have h1 : wordToNat pi_fp * wordToNat d_med ≤ (4 * 2 ^ S) * 2 ^ m_bits :=
      Nat.mul_le_mul hpi.1 (by omega)
    have h2 : (4 * 2 ^ S) * 2 ^ m_bits < 2 ^ (S + 4 + m_bits) := by
      have h4 : (4 : ℕ) < 2 ^ 4 := by norm_num
      calc (4 * 2 ^ S) * 2 ^ m_bits < (2 ^ 4 * 2 ^ S) * 2 ^ m_bits :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h4 (Nat.two_pow_pos S)) (Nat.two_pow_pos m_bits)
        _ = 2 ^ (S + 4 + m_bits) := by rw [pow_add, pow_add]; ring
    exact lt_of_le_of_lt h1 h2
  have hx1_nat : wordToNat x1 = (wordToNat pi_fp * wordToNat d_med) / 2 ^ m_bits := by
    dsimp only [x1]; rw [wordToNat_wireShiftRight_of_lt pdWide hpd_lt, hpd_val]
  have hx1_le3 : wordToNat x1 ≤ 3 * 2 ^ S := by
    rw [hx1_nat]
    have h1 : (wordToNat pi_fp : ℝ) * (wordToNat d_med : ℝ) ≤ (3.5 * (2 : ℝ) ^ S) * ((2 : ℝ) ^ m_bits / 2) :=
      mul_le_mul ((div_le_iff₀ h2SR).mp hpi_le35) (by linarith [(div_le_iff₀ h2mR).mp ht_hi]) (Nat.cast_nonneg _) (by positivity)
    have h2 : ((wordToNat pi_fp * wordToNat d_med : ℕ) : ℝ) ≤ ((3 * 2 ^ S * 2 ^ m_bits : ℕ) : ℝ) := by
      push_cast; linarith [h1, mul_pos h2SR h2mR]
    have h3 : wordToNat pi_fp * wordToNat d_med ≤ (3 * 2 ^ S) * 2 ^ m_bits := by exact_mod_cast h2
    exact Nat.div_le_of_le_mul (h3.trans_eq (mul_comm _ _))
  set kdWide := (shiftAddMul W (natToWord W k) (wireResizeWord W d_med)).val
  have hkdWide : wordToNat kdWide = k * wordToNat d_med := by
    rw [shiftAddMul_spec, wordToNat_natToWord_of_lt hk_lt_W, wordToNat_wireResize_of_le hW_d]
  have hkd_lt_W : wordToNat kdWide < 2 ^ W := by
    rw [hkdWide]
    have h1 : k * wordToNat d_med ≤ 2 ^ m_bits := by omega
    have h2 : 2 ^ m_bits < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact lt_of_le_of_lt h1 h2
  have hkd_val : wordToNat kd = k * wordToNat d_med := by
    dsimp only [kd]; rw [wordToNat_wireResize_of_lt kdWide hkd_lt_W, hkdWide]
  set pkdWide := (shiftAddMul W (wireResizeWord W pi_fp) kd).val
  have hpkd_val : wordToNat pkdWide = wordToNat pi_fp * (k * wordToNat d_med) := by
    rw [shiftAddMul_spec, wordToNat_wireResize_of_le hW_pi, hkd_val]
  have hpkd_lt : wordToNat pkdWide < 2 ^ (S + 4 + m_bits) := by
    rw [hpkd_val]
    have h1 : wordToNat pi_fp * (k * wordToNat d_med) ≤ (4 * 2 ^ S) * 2 ^ m_bits :=
      Nat.mul_le_mul hpi.1 (by omega)
    have h2 : (4 * 2 ^ S) * 2 ^ m_bits < 2 ^ (S + 4 + m_bits) := by
      have h4 : (4 : ℕ) < 2 ^ 4 := by norm_num
      calc (4 * 2 ^ S) * 2 ^ m_bits < (2 ^ 4 * 2 ^ S) * 2 ^ m_bits :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h4 (Nat.two_pow_pos S)) (Nat.two_pow_pos m_bits)
        _ = 2 ^ (S + 4 + m_bits) := by rw [pow_add, pow_add]; ring
    exact lt_of_le_of_lt h1 h2
  have hx2_nat : wordToNat x2 = (wordToNat pi_fp * (k * wordToNat d_med)) / 2 ^ m_bits := by
    dsimp only [x2]; rw [wordToNat_wireShiftRight_of_lt pkdWide hpkd_lt, hpkd_val]
  have hx2_le3 : wordToNat x2 ≤ 3 * 2 ^ S := by
    rw [hx2_nat]
    have h1 : (wordToNat pi_fp : ℝ) * ((k * wordToNat d_med : ℕ) : ℝ) ≤
        (3.5 * (2 : ℝ) ^ S) * (3 * (2 : ℝ) ^ m_bits / 4) :=
      mul_le_mul ((div_le_iff₀ h2SR).mp hpi_le35)
        (by have h4 : ((4 * (k * wordToNat d_med) : ℕ) : ℝ) ≤ ((3 * 2 ^ m_bits : ℕ) : ℝ) := by exact_mod_cast hkd_le_34
            push_cast at h4; rw [Nat.cast_mul]; linarith) (Nat.cast_nonneg _) (by positivity)
    have h2 : ((wordToNat pi_fp * (k * wordToNat d_med) : ℕ) : ℝ) ≤ ((3 * 2 ^ S * 2 ^ m_bits : ℕ) : ℝ) := by
      push_cast at h1 ⊢; linarith [h1, mul_pos h2SR h2mR]
    have h3 : wordToNat pi_fp * (k * wordToNat d_med) ≤ (3 * 2 ^ S) * 2 ^ m_bits := by exact_mod_cast h2
    exact Nat.div_le_of_le_mul (h3.trans_eq (mul_comm _ _))
  have hx1_err : |(wordToNat x1 : ℝ) / (2 : ℝ) ^ S - Real.pi * t_hat| ≤ (60 * (S : ℝ) + 21) / (2 : ℝ) ^ S := by
    rw [hx1_nat]
    have hdm := Nat.div_add_mod (wordToNat pi_fp * wordToNat d_med) (2 ^ m_bits)
    have hmod_lt : (wordToNat pi_fp * wordToNat d_med) % 2 ^ m_bits < 2 ^ m_bits := Nat.mod_lt _ (Nat.two_pow_pos m_bits)
    have hdmR : (2 : ℝ) ^ m_bits * (((wordToNat pi_fp * wordToNat d_med) / 2 ^ m_bits : ℕ) : ℝ) +
        (((wordToNat pi_fp * wordToNat d_med) % 2 ^ m_bits : ℕ) : ℝ) =
        (wordToNat pi_fp : ℝ) * (wordToNat d_med : ℝ) := by exact_mod_cast hdm
    have htrunc : |(((wordToNat pi_fp * wordToNat d_med) / 2 ^ m_bits : ℕ) : ℝ) / (2 : ℝ) ^ S -
        ((wordToNat pi_fp : ℝ) / (2 : ℝ) ^ S) * t_hat| ≤ 1 / (2 : ℝ) ^ S := by
      have hsub : ((wordToNat pi_fp : ℝ) / (2 : ℝ) ^ S) * t_hat -
          (((wordToNat pi_fp * wordToNat d_med) / 2 ^ m_bits : ℕ) : ℝ) / (2 : ℝ) ^ S =
          (((wordToNat pi_fp * wordToNat d_med) % 2 ^ m_bits : ℕ) : ℝ) / ((2 : ℝ) ^ S * (2 : ℝ) ^ m_bits) := by
        dsimp only [t_hat]; field_simp [h2SR.ne', h2mR.ne']; linarith
      rw [abs_sub_comm, hsub, abs_of_nonneg (by positivity)]
      have hltR : (((wordToNat pi_fp * wordToNat d_med) % 2 ^ m_bits : ℕ) : ℝ) ≤ (2 : ℝ) ^ m_bits := by exact_mod_cast hmod_lt.le
      calc _ ≤ (2 : ℝ) ^ m_bits / ((2 : ℝ) ^ S * (2 : ℝ) ^ m_bits) := div_le_div_of_nonneg_right hltR (by positivity)
        _ = 1 / (2 : ℝ) ^ S := by field_simp [h2mR.ne']
    have hmul_err : |((wordToNat pi_fp : ℝ) / (2 : ℝ) ^ S) * t_hat - Real.pi * t_hat| ≤
        (60 * (S : ℝ) + 20) / (2 : ℝ) ^ S := by
      rw [← sub_mul, abs_mul, abs_of_nonneg ht0]
      have h1 : |(wordToNat pi_fp : ℝ) / (2 : ℝ) ^ S - Real.pi| * t_hat ≤
          ((60 * (S : ℝ) + 20) / (2 : ℝ) ^ S) * 1 :=
        mul_le_mul hpi.2 (by linarith) ht0 (by positivity)
      linarith
    have htri := abs_sub_le ((((wordToNat pi_fp * wordToNat d_med) / 2 ^ m_bits : ℕ) : ℝ) / (2 : ℝ) ^ S)
      (((wordToNat pi_fp : ℝ) / (2 : ℝ) ^ S) * t_hat) (Real.pi * t_hat)
    linarith [show (60 * (S : ℝ) + 20) / (2 : ℝ) ^ S + 1 / (2 : ℝ) ^ S = (60 * (S : ℝ) + 21) / (2 : ℝ) ^ S by ring]
  have hx2_err : |(wordToNat x2 : ℝ) / (2 : ℝ) ^ S - Real.pi * (k : ℝ) * t_hat| ≤ (60 * (S : ℝ) + 21) / (2 : ℝ) ^ S := by
    rw [hx2_nat]
    have hdm := Nat.div_add_mod (wordToNat pi_fp * (k * wordToNat d_med)) (2 ^ m_bits)
    have hmod_lt : (wordToNat pi_fp * (k * wordToNat d_med)) % 2 ^ m_bits < 2 ^ m_bits := Nat.mod_lt _ (Nat.two_pow_pos m_bits)
    have hdmR : (2 : ℝ) ^ m_bits * (((wordToNat pi_fp * (k * wordToNat d_med)) / 2 ^ m_bits : ℕ) : ℝ) +
        (((wordToNat pi_fp * (k * wordToNat d_med)) % 2 ^ m_bits : ℕ) : ℝ) =
        (wordToNat pi_fp : ℝ) * ((k : ℝ) * (wordToNat d_med : ℝ)) := by exact_mod_cast hdm
    have htrunc : |(((wordToNat pi_fp * (k * wordToNat d_med)) / 2 ^ m_bits : ℕ) : ℝ) / (2 : ℝ) ^ S -
        ((wordToNat pi_fp : ℝ) / (2 : ℝ) ^ S) * ((k : ℝ) * t_hat)| ≤ 1 / (2 : ℝ) ^ S := by
      have hsub : ((wordToNat pi_fp : ℝ) / (2 : ℝ) ^ S) * ((k : ℝ) * t_hat) -
          (((wordToNat pi_fp * (k * wordToNat d_med)) / 2 ^ m_bits : ℕ) : ℝ) / (2 : ℝ) ^ S =
          (((wordToNat pi_fp * (k * wordToNat d_med)) % 2 ^ m_bits : ℕ) : ℝ) / ((2 : ℝ) ^ S * (2 : ℝ) ^ m_bits) := by
        dsimp only [t_hat]; field_simp [h2SR.ne', h2mR.ne']; linarith
      rw [abs_sub_comm, hsub, abs_of_nonneg (by positivity)]
      have hltR : (((wordToNat pi_fp * (k * wordToNat d_med)) % 2 ^ m_bits : ℕ) : ℝ) ≤ (2 : ℝ) ^ m_bits := by exact_mod_cast hmod_lt.le
      calc _ ≤ (2 : ℝ) ^ m_bits / ((2 : ℝ) ^ S * (2 : ℝ) ^ m_bits) := div_le_div_of_nonneg_right hltR (by positivity)
        _ = 1 / (2 : ℝ) ^ S := by field_simp [h2mR.ne']
    have hmul_err : |((wordToNat pi_fp : ℝ) / (2 : ℝ) ^ S) * ((k : ℝ) * t_hat) - Real.pi * (k : ℝ) * t_hat| ≤
        (60 * (S : ℝ) + 20) / (2 : ℝ) ^ S := by
      have hkt0 : 0 ≤ (k : ℝ) * t_hat := mul_nonneg (Nat.cast_nonneg k) ht0
      rw [show ((wordToNat pi_fp : ℝ) / (2 : ℝ) ^ S) * ((k : ℝ) * t_hat) - Real.pi * (k : ℝ) * t_hat =
        ((wordToNat pi_fp : ℝ) / (2 : ℝ) ^ S - Real.pi) * ((k : ℝ) * t_hat) by ring,
        abs_mul, abs_of_nonneg hkt0]
      have h1 : |(wordToNat pi_fp : ℝ) / (2 : ℝ) ^ S - Real.pi| * ((k : ℝ) * t_hat) ≤
          ((60 * (S : ℝ) + 20) / (2 : ℝ) ^ S) * 1 :=
        mul_le_mul hpi.2 (by linarith) hkt0 (by positivity)
      linarith
    have htri := abs_sub_le ((((wordToNat pi_fp * (k * wordToNat d_med)) / 2 ^ m_bits : ℕ) : ℝ) / (2 : ℝ) ^ S)
      (((wordToNat pi_fp : ℝ) / (2 : ℝ) ^ S) * ((k : ℝ) * t_hat)) (Real.pi * (k : ℝ) * t_hat)
    linarith [show (60 * (S : ℝ) + 20) / (2 : ℝ) ^ S + 1 / (2 : ℝ) ^ S = (60 * (S : ℝ) + 21) / (2 : ℝ) ^ S by ring]
  exact ⟨hx1_le3, hx2_le3, hx1_err, hx2_err⟩

private lemma ramApproxCalibRatio_quot_err (m_bits k S : ℕ) (hS : 16 ≤ S)
    (t_hat : ℝ) (ht0 : 0 ≤ t_hat) (ht_hi : t_hat ≤ 1 / 2)
    (hkt_lo : 1 / 4 ≤ (k : ℝ) * t_hat) (hkt_hi : (k : ℝ) * t_hat ≤ 3 / 4)
    (s1Signed s2Signed : BitWord (sinWordWidth S S + 2))
    (hs1_err : |(intWordToInt s1Signed : ℝ) / (2 : ℝ) ^ S - Real.sin (Real.pi * t_hat)| ≤
      70 * (S : ℝ) / (2 : ℝ) ^ S)
    (hs2_err : |(intWordToInt s2Signed : ℝ) / (2 : ℝ) ^ S - Real.sin (Real.pi * (k : ℝ) * t_hat)| ≤
      70 * (S : ℝ) / (2 : ℝ) ^ S) :
    let W := calibRatioWidth m_bits k S
    let Wsin := sinWordWidth S S + 2
    let s1Clamp := (wordMux Wsin (intCmp Wsin (zeroWord Wsin) s1Signed).val s1Signed (zeroWord Wsin)).val
    let s2Clamp := (wordMux Wsin (intCmp Wsin (natToWord Wsin 1) s2Signed).val s2Signed (natToWord Wsin 1)).val
    |(wordToNat (binDivMod W (wireShiftLeft W S s1Clamp) (wireResizeWord W s2Clamp)).val.1 : ℝ) / (2 : ℝ) ^ S -
      calibRatio k t_hat| ≤ 2048 * (S : ℝ) / (2 : ℝ) ^ S := by
  intro W Wsin s1Clamp s2Clamp
  have h2SR : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have h70_lt_quarter : 70 * (S : ℝ) / (2 : ℝ) ^ S ≤ 1 / 4 := by
    rw [div_le_div_iff₀ h2SR (by norm_num)]
    have hR : ((280 * S + 80 : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by exact_mod_cast two_pow_ge_280_mul_add_80 S hS
    push_cast at hR; linarith
  have hsin1_nn : 0 ≤ Real.sin (Real.pi * t_hat) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsin1_le1 : Real.sin (Real.pi * t_hat) ≤ 1 := Real.sin_le_one _
  have hsin2_ge : 1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * t_hat) := by
    rw [show Real.pi * (k : ℝ) * t_hat = Real.pi * ((k : ℝ) * t_hat) by ring]
    exact sin_pi_ge_half_of_mem (by linarith) (by linarith)
  have hsin2_le1 : Real.sin (Real.pi * (k : ℝ) * t_hat) ≤ 1 := Real.sin_le_one _
  have honeW_int : intWordToInt (natToWord Wsin 1) = 1 := by
    have hnat1 : wordToNat (natToWord Wsin 1) = 1 := wordToNat_natToWord_of_lt (by
      have : 1 ≤ Wsin := by dsimp only [Wsin, sinWordWidth]; omega
      exact lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) this))
    have hlast : natToWord (sinWordWidth S S + 2) 1 (Fin.last (sinWordWidth S S + 1)) = false := by
      by_contra hne
      have htrue : natToWord (sinWordWidth S S + 2) 1 (Fin.last (sinWordWidth S S + 1)) = true := by
        cases h : natToWord (sinWordWidth S S + 2) 1 (Fin.last (sinWordWidth S S + 1)) <;> simp_all
      have hge := bit_true_pow_le_wordToNat (natToWord (sinWordWidth S S + 2) 1) (Fin.last (sinWordWidth S S + 1)) htrue
      have hpow : 2 ≤ 2 ^ (sinWordWidth S S + 1) :=
        (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp only [Fin.val_last] at hge
      have hnat1' : wordToNat (natToWord (sinWordWidth S S + 2) 1) = 1 := hnat1
      omega
    change intWordToInt (natToWord (sinWordWidth S S + 2) 1) = 1
    rw [intWordToInt_eq_sub, hlast]
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    have hnat1' : wordToNat (natToWord (sinWordWidth S S + 2) 1) = 1 := hnat1
    exact_mod_cast hnat1'
  have hnn_wordToNat : ∀ (u : BitWord Wsin), 0 ≤ intWordToInt u → (wordToNat u : ℤ) = intWordToInt u := by
    intro u hu
    rw [intWordToInt_eq_sub (w := sinWordWidth S S + 1)]
    have hmsb : u (Fin.last (sinWordWidth S S + 1)) = false := by
      by_contra hne
      have htrue : u (Fin.last (sinWordWidth S S + 1)) = true := by
        cases h : u (Fin.last (sinWordWidth S S + 1)) <;> simp_all
      have hlt : wordToNat u < 2 ^ (sinWordWidth S S + 2) := wordToNat_lt u
      have hsub := intWordToInt_eq_sub (w := sinWordWidth S S + 1) u
      rw [htrue] at hsub; simp only [↓reduceIte] at hsub
      have hltZ : (wordToNat u : ℤ) < (2 : ℤ) ^ (sinWordWidth S S + 2) := by exact_mod_cast hlt
      have hpow : (2 : ℤ) ^ (sinWordWidth S S + 2) = 4 * (2 : ℤ) ^ sinWordWidth S S := by rw [pow_add]; ring
      omega
    simp only [hmsb, Bool.false_eq_true, ↓reduceIte, sub_zero]
  have hs1Clamp_val : (wordToNat s1Clamp : ℝ) = max 0 (intWordToInt s1Signed : ℝ) := by
    dsimp only [s1Clamp]; rw [wordMux_val, intCmp_val, intWordToInt_zeroWord]
    by_cases h0 : (0 : ℤ) ≤ intWordToInt s1Signed
    · simp only [decide_eq_true h0, ↓reduceIte]
      have h0R : (0 : ℝ) ≤ (intWordToInt s1Signed : ℝ) := by exact_mod_cast h0
      rw [max_eq_right h0R]; exact_mod_cast hnn_wordToNat s1Signed h0
    · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte, wordToNat_zeroWord, Nat.cast_zero]
      have h0R : (intWordToInt s1Signed : ℝ) ≤ 0 := by exact_mod_cast (show intWordToInt s1Signed ≤ 0 by omega)
      rw [max_eq_left h0R]
  have hs2_ge_quarter : 1 / 4 ≤ (intWordToInt s2Signed : ℝ) / (2 : ℝ) ^ S := by
    linarith [(abs_le.mp hs2_err).1]
  have hs2_int_ge1 : (1 : ℤ) ≤ intWordToInt s2Signed := by
    have h1 : (2 : ℝ) ^ S / 4 ≤ (intWordToInt s2Signed : ℝ) := by
      have := (le_div_iff₀ h2SR).mp hs2_ge_quarter; linarith
    have h2S : (4 : ℝ) ≤ (2 : ℝ) ^ S := by
      have : 4 ≤ 2 ^ S := (show 4 ≤ 2 ^ 16 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) hS)
      exact_mod_cast this
    have hge1R : (1 : ℝ) ≤ (intWordToInt s2Signed : ℝ) := by linarith
    exact_mod_cast hge1R
  have hs2Clamp_val : (wordToNat s2Clamp : ℝ) = (intWordToInt s2Signed : ℝ) := by
    dsimp only [s2Clamp]; rw [wordMux_val, intCmp_val, honeW_int]
    simp only [decide_eq_true hs2_int_ge1, ↓reduceIte]
    exact_mod_cast hnn_wordToNat s2Signed (by omega)
  have hs1Clamp_lt : wordToNat s1Clamp < 2 ^ (S + 2) := by
    have hle2 : (wordToNat s1Clamp : ℝ) / (2 : ℝ) ^ S ≤ 2 := by
      rw [hs1Clamp_val, div_le_iff₀ h2SR]
      have h1 : (intWordToInt s1Signed : ℝ) / (2 : ℝ) ^ S ≤ 2 := by linarith [(abs_le.mp hs1_err).2]
      have h2 := (div_le_iff₀ h2SR).mp h1
      exact max_le (by positivity) h2
    have h2' : (wordToNat s1Clamp : ℝ) ≤ ((2 * 2 ^ S : ℕ) : ℝ) := by
      have := (div_le_iff₀ h2SR).mp hle2; push_cast; linarith
    have hnat : wordToNat s1Clamp ≤ 2 * 2 ^ S := by exact_mod_cast h2'
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]; have := Nat.two_pow_pos S; omega
  have hs1Clamp_err : |(wordToNat s1Clamp : ℝ) / (2 : ℝ) ^ S - Real.sin (Real.pi * t_hat)| ≤
      70 * (S : ℝ) / (2 : ℝ) ^ S := by
    rw [hs1Clamp_val]
    by_cases h0 : (0 : ℝ) ≤ (intWordToInt s1Signed : ℝ)
    · rw [max_eq_right h0]; exact hs1_err
    · push Not at h0
      rw [max_eq_left h0.le, zero_div, zero_sub, abs_neg, abs_of_nonneg hsin1_nn]
      have := (abs_le.mp hs1_err).1
      have hneg : (intWordToInt s1Signed : ℝ) / (2 : ℝ) ^ S ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0.le h2SR.le
      linarith
  have hW_sin_le : Wsin ≤ W := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnumSh : wordToNat (wireShiftLeft W S s1Clamp) = 2 ^ S * wordToNat s1Clamp :=
    wordToNat_wireShiftLeft_of_lt s1Clamp hs1Clamp_lt (by
      have : sinWordWidth S S + 2 ≤ W := hW_sin_le
      dsimp only [sinWordWidth] at this; omega)
  have hdenExt : wordToNat (wireResizeWord W s2Clamp) = wordToNat s2Clamp :=
    wordToNat_wireResize_of_le hW_sin_le s2Clamp
  have hs2_pos_nat : 0 < wordToNat s2Clamp := by
    have : (1 : ℝ) ≤ (wordToNat s2Clamp : ℝ) := by rw [hs2Clamp_val]; exact_mod_cast hs2_int_ge1
    exact_mod_cast (show (0 : ℝ) < (wordToNat s2Clamp : ℝ) by linarith)
  have hq_nat : wordToNat (binDivMod W (wireShiftLeft W S s1Clamp) (wireResizeWord W s2Clamp)).val.1 =
      (2 ^ S * wordToNat s1Clamp) / wordToNat s2Clamp := by
    have hs := binDivMod_spec W (wireShiftLeft W S s1Clamp) (wireResizeWord W s2Clamp)
      (by rw [hdenExt]; exact hs2_pos_nat)
    rw [hs.1, hnumSh, hdenExt]
  rw [hq_nat]
  set a' := (wordToNat s1Clamp : ℝ) / (2 : ℝ) ^ S
  set b' := (wordToNat s2Clamp : ℝ) / (2 : ℝ) ^ S
  set a := Real.sin (Real.pi * t_hat)
  set b := Real.sin (Real.pi * (k : ℝ) * t_hat)
  have hb'_ge : 1 / 4 ≤ b' := by dsimp only [b']; rw [hs2Clamp_val]; exact hs2_ge_quarter
  have hb'_err : |b' - b| ≤ 70 * (S : ℝ) / (2 : ℝ) ^ S := by dsimp only [b']; rw [hs2Clamp_val]; exact hs2_err
  have hdiv_trunc : |(((2 ^ S * wordToNat s1Clamp) / wordToNat s2Clamp : ℕ) : ℝ) / (2 : ℝ) ^ S - a' / b'| ≤
      1 / (2 : ℝ) ^ S := by
    have hdm := Nat.div_add_mod (2 ^ S * wordToNat s1Clamp) (wordToNat s2Clamp)
    have hmod_lt : (2 ^ S * wordToNat s1Clamp) % wordToNat s2Clamp < wordToNat s2Clamp := Nat.mod_lt _ hs2_pos_nat
    have hdmR : (wordToNat s2Clamp : ℝ) * (((2 ^ S * wordToNat s1Clamp) / wordToNat s2Clamp : ℕ) : ℝ) +
        (((2 ^ S * wordToNat s1Clamp) % wordToNat s2Clamp : ℕ) : ℝ) =
        (2 : ℝ) ^ S * (wordToNat s1Clamp : ℝ) := by exact_mod_cast hdm
    have hs2R : (0 : ℝ) < (wordToNat s2Clamp : ℝ) := Nat.cast_pos.mpr hs2_pos_nat
    have hsub : a' / b' - (((2 ^ S * wordToNat s1Clamp) / wordToNat s2Clamp : ℕ) : ℝ) / (2 : ℝ) ^ S =
        (((2 ^ S * wordToNat s1Clamp) % wordToNat s2Clamp : ℕ) : ℝ) / ((2 : ℝ) ^ S * (wordToNat s2Clamp : ℝ)) := by
      dsimp only [a', b']; field_simp [h2SR.ne', hs2R.ne']; linarith
    rw [abs_sub_comm, hsub, abs_of_nonneg (by positivity)]
    have hltR : (((2 ^ S * wordToNat s1Clamp) % wordToNat s2Clamp : ℕ) : ℝ) ≤ (wordToNat s2Clamp : ℝ) := by exact_mod_cast hmod_lt.le
    calc _ ≤ (wordToNat s2Clamp : ℝ) / ((2 : ℝ) ^ S * (wordToNat s2Clamp : ℝ)) := div_le_div_of_nonneg_right hltR (by positivity)
      _ = 1 / (2 : ℝ) ^ S := by field_simp [hs2R.ne']
  have hquot_err : |a' / b' - a / b| ≤ 1120 * (S : ℝ) / (2 : ℝ) ^ S := by
    have hbb' : (1 / 8 : ℝ) ≤ b * b' := by
      calc (1 / 8 : ℝ) = (1 / 2) * (1 / 4) := by norm_num
        _ ≤ b * b' := mul_le_mul hsin2_ge hb'_ge (by norm_num) (by linarith)
    have hb_pos : 0 < b := by linarith
    have hb'_pos : 0 < b' := by linarith
    have hsub : a' / b' - a / b = ((a' - a) * b + a * (b - b')) / (b * b') := by
      field_simp [hb_pos.ne', hb'_pos.ne']; ring
    rw [hsub, abs_div, abs_of_pos (mul_pos hb_pos hb'_pos)]
    have hnum : |(a' - a) * b + a * (b - b')| ≤ 140 * (S : ℝ) / (2 : ℝ) ^ S := by
      have htri := abs_add_le ((a' - a) * b) (a * (b - b'))
      rw [abs_mul, abs_mul, abs_of_pos hb_pos, abs_of_nonneg hsin1_nn, abs_sub_comm b b'] at htri
      have h1 : |a' - a| * b ≤ (70 * (S : ℝ) / (2 : ℝ) ^ S) * 1 :=
        mul_le_mul hs1Clamp_err hsin2_le1 hb_pos.le (by positivity)
      have h2 : a * |b' - b| ≤ 1 * (70 * (S : ℝ) / (2 : ℝ) ^ S) :=
        mul_le_mul hsin1_le1 hb'_err (abs_nonneg _) (by norm_num)
      linarith [show (70 * (S : ℝ) / (2 : ℝ) ^ S) * 1 + 1 * (70 * (S : ℝ) / (2 : ℝ) ^ S) =
        140 * (S : ℝ) / (2 : ℝ) ^ S by ring]
    calc |(a' - a) * b + a * (b - b')| / (b * b')
        ≤ (140 * (S : ℝ) / (2 : ℝ) ^ S) / (1 / 8) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hbb'
      _ = 1120 * (S : ℝ) / (2 : ℝ) ^ S := by ring
  unfold calibRatio
  have htri := abs_sub_le ((((2 ^ S * wordToNat s1Clamp) / wordToNat s2Clamp : ℕ) : ℝ) / (2 : ℝ) ^ S) (a' / b') (a / b)
  have hS16 : (16 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hfin : 1 / (2 : ℝ) ^ S + 1120 * (S : ℝ) / (2 : ℝ) ^ S ≤ 2048 * (S : ℝ) / (2 : ℝ) ^ S := by
    rw [← add_div]; apply div_le_div_of_nonneg_right _ h2SR.le; linarith
  linarith

/-- **Exact Error Bound for Executable `ramApproxCalibRatio` (`NO exact real sin`):**
    For `S ≥ 16`, `t̂ = d_med / 2^m_bits ∈ [0, 1/2]`, and `k ≥ 1` with `1/4 ≤ k * t̂ ≤ 3/4`:
    `|(ramApproxCalibRatio m_bits d_med k S) / 2^S - calibRatio k t̂| ≤ 2048 * S / 2^S`! -/
theorem ramApproxCalibRatio_spec (m_bits : ℕ) (d_med : BitWord (m_bits + 1)) (k S : ℕ)
    (hS : 16 ≤ S)
    (ht_hi : (wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits ≤ 1 / 2)
    (hkt_lo : 1 / 4 ≤ (k : ℝ) * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits))
    (hkt_hi : (k : ℝ) * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits) ≤ 3 / 4) :
    let t_hat : ℝ := (wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits
    |(wordToNat (ramApproxCalibRatio m_bits d_med k S).val : ℝ) / (2 : ℝ) ^ S -
      calibRatio k t_hat| ≤ 2048 * (S : ℝ) / (2 : ℝ) ^ S := by
  intro t_hat
  have h2SR : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hS16 : (16 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hpi := ramApproxPi_spec S (by omega)
  have hargs := ramApproxCalibRatio_args_err m_bits d_med k S hS ht_hi hkt_hi (ramApproxPi S S).val hpi
  dsimp only at hargs
  obtain ⟨hx1_le3, hx2_le3, hx1_err, hx2_err⟩ := hargs
  set W := calibRatioWidth m_bits k S
  set pi_fp := (ramApproxPi S S).val
  set x1 : BitWord (S + 4) := wireShiftRight (S + 4) m_bits
    (shiftAddMul W (wireResizeWord W pi_fp) (wireResizeWord W d_med)).val
  set kd : BitWord W := wireResizeWord W (shiftAddMul W (natToWord W k) (wireResizeWord W d_med)).val
  set x2 : BitWord (S + 4) := wireShiftRight (S + 4) m_bits
    (shiftAddMul W (wireResizeWord W pi_fp) kd).val
  have hs1_spec := ramApproxSin_spec S S (by omega) le_rfl x1 hx1_le3
  have hs2_spec := ramApproxSin_spec S S (by omega) le_rfl x2 hx2_le3
  have hs1_err : |(intWordToInt (ramApproxSin S S x1).val : ℝ) / (2 : ℝ) ^ S - Real.sin (Real.pi * t_hat)| ≤
      70 * (S : ℝ) / (2 : ℝ) ^ S := by
    have h2 := Real.abs_sin_sub_sin_le ((wordToNat x1 : ℝ) / (2 : ℝ) ^ S) (Real.pi * t_hat)
    have htri := abs_sub_le ((intWordToInt (ramApproxSin S S x1).val : ℝ) / (2 : ℝ) ^ S)
      (Real.sin ((wordToNat x1 : ℝ) / (2 : ℝ) ^ S)) (Real.sin (Real.pi * t_hat))
    have hcoef : (6 * (S : ℝ) + 1) / (2 : ℝ) ^ S + (60 * (S : ℝ) + 21) / (2 : ℝ) ^ S ≤ 70 * (S : ℝ) / (2 : ℝ) ^ S := by
      rw [← add_div]; apply div_le_div_of_nonneg_right _ h2SR.le; linarith
    linarith [hs1_spec]
  have hs2_err : |(intWordToInt (ramApproxSin S S x2).val : ℝ) / (2 : ℝ) ^ S - Real.sin (Real.pi * (k : ℝ) * t_hat)| ≤
      70 * (S : ℝ) / (2 : ℝ) ^ S := by
    have h2 := Real.abs_sin_sub_sin_le ((wordToNat x2 : ℝ) / (2 : ℝ) ^ S) (Real.pi * (k : ℝ) * t_hat)
    have htri := abs_sub_le ((intWordToInt (ramApproxSin S S x2).val : ℝ) / (2 : ℝ) ^ S)
      (Real.sin ((wordToNat x2 : ℝ) / (2 : ℝ) ^ S)) (Real.sin (Real.pi * (k : ℝ) * t_hat))
    have hcoef : (6 * (S : ℝ) + 1) / (2 : ℝ) ^ S + (60 * (S : ℝ) + 21) / (2 : ℝ) ^ S ≤ 70 * (S : ℝ) / (2 : ℝ) ^ S := by
      rw [← add_div]; apply div_le_div_of_nonneg_right _ h2SR.le; linarith
    linarith [hs2_spec]
  have hdef : (ramApproxCalibRatio m_bits d_med k S).val =
      (let Wsin := sinWordWidth S S + 2
       let s1Signed := (ramApproxSin S S x1).val
       let s2Signed := (ramApproxSin S S x2).val
       let s1Clamp := (wordMux Wsin (intCmp Wsin (zeroWord Wsin) s1Signed).val s1Signed (zeroWord Wsin)).val
       let s2Clamp := (wordMux Wsin (intCmp Wsin (natToWord Wsin 1) s2Signed).val s2Signed (natToWord Wsin 1)).val
       (binDivMod W (wireShiftLeft W S s1Clamp) (wireResizeWord W s2Clamp)).val.1) := by
    simp only [ramApproxCalibRatio, RAMComp.bind_val, RAMComp.pure_val, ramShiftAddMul_val,
      ramIntCmp_val, ramWordMux_val, ramBinDivMod_val, W, pi_fp, x1, kd, x2]
  rw [hdef]
  exact ramApproxCalibRatio_quot_err m_bits k S hS t_hat (by positivity) ht_hi hkt_lo hkt_hi
    (ramApproxSin S S x1).val (ramApproxSin S S x2).val hs1_err hs2_err

end ComputableTrigAndCalibRatio

end WUP.ADAPTGradients
