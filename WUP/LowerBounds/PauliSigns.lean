import WUP.Foundations
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import QuantumInfo.ForMathlib.HermitianMat.Sqrt

/-!
# Pauli-Sign Lower Bounds & Benchmark Upper Bounds (Appendix I.1 + Commuting LB)

Faithful Lean 4 formalization of Appendix I.1 (`app_signs.tex`) and the commuting
total-copy lower bound (`app_batch.tex` L2–25) of *What Uncertainty Protects*, using
genuine `pauliMat`, `majoranaMat`, `MState`, `POVM`, `AdaptiveBatchProtocol`,
`kl_clipped_bound`, `adaptive_kl_chain_rule_avg`, and `binary_dpi_kl` from
`WUP.Foundations`.

## Exported Main Theorems
1. `commuting_total_copies_lb` (`app_batch.tex:2–25`):
   `M` nonidentity diagonal Paulis on `⌈log_2(M+1)⌉` qubits force
   `N = Ω(ε⁻² log(M/δ))` expected copies even for unrestricted batch size `B`.
2. `sign_kl_batch_bound` (`eq:sign-kl-batch`, `app_signs.tex:45`) &
   `prop_sign_kl` (**Proposition I.1**, `prop:sign-kl`, `app_signs.tex:14`):
   `⌈M/d⌉` independent blocks of `≤ d = min(M, ⌊1/(16ε²)⌋)` anticommuting Paulis
   on `≤ M` qubits force `N = Ω(ε⁻² log(M/δ) max(1, min(M, ε⁻²) / B))` expected
   copies for any adaptive batch-`B` protocol, even given all exact Pauli magnitudes
   (including off-list Paulis).
3. `cor_pair_benchmark` (**Corollary I.2**, `cor:pair-benchmark`, `app_signs.tex:81`):
   matching upper & lower bounds `Θ(ε⁻² min(M, ε⁻²) log(M/δ))` for adaptive pairs
   (given only the list) and for single-copy measurements (given all exact Pauli
   magnitudes), with a self-contained Bell-pilot + finite `ε`-net state-search
   upper bound.
4. `fixed_list_singles_nonadaptive_pairs_lb` (`app_signs.tex:103–133`):
   adaptive singles and nonadaptive pairs each require `Ω(n ε⁻² log(1/δ))` copies
   on `2n` pairwise anticommuting Paulis (`δ ≤ 1/3`, `ε ≤ 1/4`).
5. `single_list_three_bounds` (`app_signs.tex:134–165`):
   an explicit single list of `n²` Paulis `P_i ⊗ D_a` (`n ≥ 16`) attaining
   `Θ(ε⁻² min(n, ε⁻²) log(n/δ))` for adaptive pairs (even given all magnitudes)
   while forcing `Ω(n ε⁻² log(1/δ))` for adaptive singles and nonadaptive pairs.
-/

noncomputable section

namespace WUP.LowerBounds

open BigOperators Finset Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace

/-! ## Section 1: Elementary Real & Information-Theoretic Lemmas -/

section RealInfoHelpers

/-- Sign value `+1` for `true`, `-1` for `false`. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma signVal_true : signVal true = 1 := rfl
@[simp] lemma signVal_false : signVal false = -1 := rfl

lemma signVal_sq (b : Bool) : (signVal b) ^ 2 = 1 := by
  cases b <;> norm_num [signVal]

lemma abs_signVal (b : Bool) : |signVal b| = 1 := by
  cases b <;> norm_num [signVal]

lemma signVal_not (b : Bool) : signVal (!b) = -signVal b := by
  cases b <;> norm_num [signVal]

/-- `1 / 2 < log 2` and `log 2 ≤ 1`. -/
lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    have h1 : Real.exp 1 < 4 := by
      have := Real.exp_one_lt_d9
      linarith
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) < 2 * 2 := by
      rw [← Real.exp_add]
      norm_num
      exact h1
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h := Real.log_lt_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at h

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

/-- For `x ≥ 2`, `paperLog x ≤ 2 * Real.log x`. -/
lemma paperLog_le_two_mul_log {x : ℝ} (hx : 2 ≤ x) :
    paperLog x ≤ 2 * Real.log x := by
  rw [paperLog_eq_logb hx, Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  nlinarith [half_lt_log_two]

/-- For `x ≥ 2`, `(1/2) * paperLog x ≤ Real.log x`. -/
lemma half_paperLog_le_log {x : ℝ} (hx : 2 ≤ x) :
    (1 / 2 : ℝ) * paperLog x ≤ Real.log x := by
  linarith [paperLog_le_two_mul_log hx]

/-- Binary Pinsker bound: `2 * (a - b)^2 ≤ binaryKL a b` for `0 ≤ a ≤ 1`, `0 < b < 1`. -/
lemma two_mul_sq_le_binaryKL {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ binaryKL a b := by
  let pa : ProbDistribution (Fin 2) := ProbDistribution.mk'
    (fun i => if i = 0 then a else 1 - a)
    (fun i => by fin_cases i <;> simp [ha0, sub_nonneg.mpr ha1])
    (by simp [Fin.sum_univ_two])
  let pb : ProbDistribution (Fin 2) := ProbDistribution.mk'
    (fun i => if i = 0 then b else 1 - b)
    (fun i => by fin_cases i <;> simp [hb0.le, sub_nonneg.mpr hb1.le])
    (by simp [Fin.sum_univ_two])
  have hpa0 : (pa 0 : ℝ) = a := rfl
  have hpa1 : (pa 1 : ℝ) = 1 - a := rfl
  have hpb0 : (pb 0 : ℝ) = b := rfl
  have hpb1 : (pb 1 : ℝ) = 1 - b := rfl
  have hac : AbsCont pa pb := by
    intro i hi
    fin_cases i
    · change b = 0 at hi; linarith
    · change 1 - b = 0 at hi; linarith
  have hkl : klDiv pa pb = binaryKL a b := by
    simp only [klDiv, Fin.sum_univ_two, hpa0, hpa1, hpb0, hpb1, binaryKL]
  have htv : tvDist pa pb = |a - b| := by
    simp only [tvDist, Fin.sum_univ_two, hpa0, hpa1, hpb0, hpb1]
    have h1 : |(1 - a) - (1 - b)| = |a - b| := by
      rw [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg]
    rw [h1]; ring
  have hp := pinsker_ineq hac
  rw [hkl, htv, sq_abs] at hp
  exact hp

/-- Sharp gap-based lower bound on binary KL (`app_causal_lb.tex` L29–30):
    if `0 ≤ a ≤ 1`, `0 < b ≤ b₀ < 1`, and `1/6 ≤ a - b`, then
    `(1 / 216) * Real.log (1 / b₀) ≤ binaryKL a b`. -/
theorem binaryKL_ge_of_gap {a b b₀ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 < b) (hbb₀ : b ≤ b₀) (hb₀1 : b₀ < 1) (hgap : 1 / 6 ≤ a - b) :
    (1 / 216 : ℝ) * Real.log (1 / b₀) ≤ binaryKL a b := by
  have hb1 : b < 1 := lt_of_le_of_lt hbb₀ hb₀1
  have hlog_mono : Real.log (1 / b₀) ≤ Real.log (1 / b) :=
    Real.log_le_log (one_div_pos.mpr (lt_of_lt_of_le hb0 hbb₀))
      (one_div_le_one_div_of_le hb0 hbb₀)
  suffices h : (1 / 216 : ℝ) * Real.log (1 / b) ≤ binaryKL a b by
    linarith [mul_le_mul_of_nonneg_left hlog_mono (show (0 : ℝ) ≤ 1 / 216 by norm_num)]
  by_cases hsmall : b ≤ (2 : ℝ) ^ (-12 : ℤ)
  · have hinv : (2 : ℝ) ^ (12 : ℕ) ≤ 1 / b := by
      rw [le_div_iff₀ hb0]
      have hpow : (2 : ℝ) ^ (-12 : ℤ) = ((2 : ℝ) ^ (12 : ℕ))⁻¹ := by norm_num
      rw [hpow] at hsmall
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (12 : ℕ) := by positivity
      have := mul_le_mul_of_nonneg_left hsmall hpos.le
      rwa [mul_inv_cancel₀ hpos.ne'] at this
    have hlog12 : 12 * Real.log 2 ≤ Real.log (1 / b) := by
      have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (12 : ℕ)) hinv
      rwa [Real.log_pow] at this
    have hbin := binaryKL_ge_mul_log_inv ha0 ha1 hb0 hb1
    have ha_ge : (1 / 6 : ℝ) ≤ a := by linarith
    have hlog_nn : 0 ≤ Real.log (1 / b) := Real.log_nonneg (by
      rw [one_le_div hb0]; exact hb1.le)
    have h1 : (1 / 6 : ℝ) * Real.log (1 / b) ≤ a * Real.log (1 / b) :=
      mul_le_mul_of_nonneg_right ha_ge hlog_nn
    linarith
  · push Not at hsmall
    have hinv : 1 / b < (2 : ℝ) ^ (12 : ℕ) := by
      rw [div_lt_iff₀ hb0]
      have hpow : (2 : ℝ) ^ (-12 : ℤ) = ((2 : ℝ) ^ (12 : ℕ))⁻¹ := by norm_num
      rw [hpow] at hsmall
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (12 : ℕ) := by positivity
      have := mul_lt_mul_of_pos_left hsmall hpos
      rwa [mul_inv_cancel₀ hpos.ne'] at this
    have hlog_lt : Real.log (1 / b) < 12 := by
      have h1 := Real.log_lt_log (one_div_pos.mpr hb0) hinv
      rw [Real.log_pow] at h1
      nlinarith [log_two_le_one]
    have hp := two_mul_sq_le_binaryKL ha0 ha1 hb0 hb1
    have hsq : (1 / 18 : ℝ) ≤ 2 * (a - b) ^ 2 := by nlinarith
    linarith

/-- Elementary quadratic log bound (`app_signs.tex` L67):
    for `u ≥ -2/3`, `-Real.log (1 + u) ≤ -u + (3/2) * u^2`. -/
lemma neg_log_one_add_le {u : ℝ} (hu : -(2 / 3 : ℝ) ≤ u) :
    -Real.log (1 + u) ≤ -u + (3 / 2 : ℝ) * u ^ 2 := by
  let g : ℝ → ℝ := fun x => -x + (3 / 2 : ℝ) * x ^ 2 + Real.log (1 + x)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_deriv : ∀ x : ℝ, -1 < x → HasDerivAt g (-1 + 3 * x + 1 / (1 + x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => -t + (3 / 2 : ℝ) * t ^ 2) (-1 + 3 * x) x := by
      have ha : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
      have hb : HasDerivAt (fun t : ℝ => (3 / 2 : ℝ) * t ^ 2) (3 * x) x := by
        have := (hasDerivAt_pow 2 x).const_mul (3 / 2 : ℝ)
        have hv : (3 / 2 : ℝ) * ((2 : ℕ) * x ^ (2 - 1)) = 3 * x := by norm_num; ring
        rwa [hv] at this
      exact ha.fun_add hb
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      have hadd : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      exact hadd.log (by linarith)
    exact h1.fun_add h2
  have hg_nn : 0 ≤ g u := by
    rcases le_total 0 u with hu0 | hu0
    · have hmono : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun x hx => (hg_deriv x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
        · exact fun x hx => (hg_deriv x (by
            have : (0 : ℝ) < x := by simpa [interior_Ici] using hx
            linarith)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx0 : (0 : ℝ) < x := by simpa [interior_Ici] using hx
          rw [(hg_deriv x (by linarith)).deriv]
          have h1x : 0 < 1 + x := by linarith
          have hrew : -1 + 3 * x + 1 / (1 + x) = x * (3 * x + 2) / (1 + x) := by
            field_simp [h1x.ne']; ring
          rw [hrew]
          exact div_nonneg (by nlinarith) h1x.le
      have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu0) hu0
      simpa [hg0] using this
    · have hanti : AntitoneOn g (Set.Icc (-(2 / 3 : ℝ)) 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun x hx => (hg_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt
        · exact fun x hx => (hg_deriv x (by
            rw [interior_Icc] at hx; linarith [hx.1])).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hg_deriv x (by linarith [hx.1])).deriv]
          have h1x : 0 < 1 + x := by linarith [hx.1]
          have hrew : -1 + 3 * x + 1 / (1 + x) = x * (3 * x + 2) / (1 + x) := by
            field_simp [h1x.ne']; ring
          rw [hrew]
          exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hx.1, hx.2]) h1x.le
      have := hanti ⟨hu, hu0⟩ ⟨by norm_num, le_rfl⟩ hu0
      simpa [hg0] using this
  dsimp [g] at hg_nn
  linarith

/-- Elementary exponential remainder bound (`app_signs.tex` L74):
    for `0 ≤ x ≤ 4`, `Real.exp x - 1 - x ≤ 32 * x ^ 2`. -/
lemma exp_sub_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 4) :
    Real.exp x - 1 - x ≤ 32 * x ^ 2 := by
  have he4 : Real.exp 4 ≤ 64 := by
    have h1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    have : (2.7182818286 : ℝ) ^ 4 ≤ 64 := by norm_num
    exact le_trans (pow_le_pow_left₀ (Real.exp_pos 1).le h1 4) this
  let h : ℝ → ℝ := fun t => 32 * t ^ 2 - (Real.exp t - 1 - t)
  let h' : ℝ → ℝ := fun t => 64 * t - (Real.exp t - 1)
  have hh'_deriv : ∀ t : ℝ, HasDerivAt h' (64 - Real.exp t) t := by
    intro t
    have ha : HasDerivAt (fun s : ℝ => 64 * s) 64 t := by
      simpa using (hasDerivAt_id t).const_mul (64 : ℝ)
    have hb : HasDerivAt (fun s : ℝ => Real.exp s - 1) (Real.exp t) t :=
      (Real.hasDerivAt_exp t).sub_const 1
    exact ha.fun_sub hb
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    have ha : HasDerivAt (fun s : ℝ => 32 * s ^ 2) (64 * t) t := by
      have := (hasDerivAt_pow 2 t).const_mul (32 : ℝ)
      have hv : (32 : ℝ) * ((2 : ℕ) * t ^ (2 - 1)) = 64 * t := by norm_num; ring
      rwa [hv] at this
    have hb : HasDerivAt (fun s : ℝ => Real.exp s - 1 - s) (Real.exp t - 1) t :=
      ((Real.hasDerivAt_exp t).sub_const 1).fun_sub (hasDerivAt_id t)
    exact ha.fun_sub hb
  have hh'_nn : ∀ t ∈ Set.Icc (0 : ℝ) 4, 0 ≤ h' t := by
    intro t ht
    have hmono : MonotoneOn h' (Set.Icc 0 4) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 4)
      · exact fun s _ => (hh'_deriv s).continuousAt.continuousWithinAt
      · exact fun s _ => (hh'_deriv s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hh'_deriv s).deriv]
        have := Real.exp_le_exp.mpr hs.2.le
        linarith
    have h0 : h' 0 = 0 := by simp [h']
    have := hmono ⟨le_rfl, by norm_num⟩ ht ht.1
    linarith
  have hh_mono : MonotoneOn h (Set.Icc 0 4) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 4)
    · exact fun s _ => (hh_deriv s).continuousAt.continuousWithinAt
    · exact fun s _ => (hh_deriv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hh_deriv s).deriv]
      exact hh'_nn s ⟨hs.1.le, hs.2.le⟩
  have h0 : h 0 = 0 := by simp [h]
  have := hh_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx4⟩ hx0
  dsimp [h] at this
  linarith

/-- Jensen's inequality for `x ↦ x^2` on a finite `ProbDistribution`. -/
lemma sq_probExpect_le {α : Type*} [Fintype α] (p : ProbDistribution α) (f : α → ℝ) :
    (probExpect p f) ^ 2 ≤ probExpect p (fun x => (f x) ^ 2) := by
  set μ := probExpect p f
  have hnn : 0 ≤ probExpect p (fun x => (f x - μ) ^ 2) :=
    probExpect_nonneg p fun x => sq_nonneg _
  have hexp : probExpect p (fun x => (f x - μ) ^ 2) =
      probExpect p (fun x => (f x) ^ 2) - μ ^ 2 := by
    have hpt : (fun x => (f x - μ) ^ 2) = fun x => (f x) ^ 2 - (2 * μ) * f x + μ ^ 2 := by
      funext x; ring
    rw [hpt, probExpect_add, probExpect_sub, probExpect_smul, probExpect_const]
    change probExpect p (fun x => (f x) ^ 2) - 2 * μ * μ + μ ^ 2 = _
    ring
  linarith

/-- Jensen's inequality for `-Real.log` on a finite `ProbDistribution` with positive values
    (proved directly from `log t ≤ t - 1`). -/
lemma neg_log_probExpect_le {α : Type*} [Fintype α] (p : ProbDistribution α) (f : α → ℝ)
    (hf : ∀ x, 0 < f x) :
    -Real.log (probExpect p f) ≤ probExpect p (fun x => -Real.log (f x)) := by
  set M := probExpect p f
  have hM_pos : 0 < M := by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : α, 0 < (p x₀ : ℝ) := by
      by_contra hall
      push Not at hall
      have h0 : ∑ x : α, (p x : ℝ) = 0 :=
        Finset.sum_eq_zero fun x _ => le_antisymm (hall x) (prob_nonneg p x)
      linarith [p.normalized]
    have hle : (p x₀ : ℝ) * f x₀ ≤ M :=
      Finset.single_le_sum (f := fun x => (p x : ℝ) * f x)
        (fun x _ => mul_nonneg (prob_nonneg p x) (hf x).le) (Finset.mem_univ x₀)
    exact lt_of_lt_of_le (mul_pos hx₀ (hf x₀)) hle
  have hpt : ∀ x : α, Real.log (f x) - Real.log M ≤ f x / M - 1 := by
    intro x
    have := Real.log_le_sub_one_of_pos (div_pos (hf x) hM_pos)
    rwa [Real.log_div (hf x).ne' hM_pos.ne'] at this
  have hsum := probExpect_mono p hpt
  rw [probExpect_sub, probExpect_const, probExpect_sub, probExpect_const] at hsum
  have hdiv : probExpect p (fun x => f x / M) = 1 := by
    have : (fun x => f x / M) = fun x => M⁻¹ * f x := by funext x; rw [div_eq_inv_mul]
    rw [this, probExpect_smul]
    exact inv_mul_cancel₀ hM_pos.ne'
  rw [hdiv, sub_self] at hsum
  have hneg : probExpect p (fun x => -Real.log (f x)) = -probExpect p (fun x => Real.log (f x)) := by
    have : (fun x => -Real.log (f x)) = fun x => (-1 : ℝ) * Real.log (f x) := by funext x; ring
    rw [this, probExpect_smul]; ring
  linarith

/-- Additivity of KL divergence on independent product distributions `probProdPi`. -/
theorem kl_prodPi : ∀ {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (p q : ∀ i, ProbDistribution (α i)),
    (∀ i, AbsCont (p i) (q i)) →
    klDiv (probProdPi p) (probProdPi q) = ∑ i : Fin m, klDiv (p i) (q i)
  | 0, α, _, p, q, _ => by
      simp only [klDiv, probProdPi_apply, Finset.univ_eq_empty, Finset.prod_empty,
        div_one, Real.log_one, mul_zero, ite_self, Finset.sum_const_zero, Finset.sum_empty]
  | m + 1, α, _, p, q, hac => by
      let p' : ∀ i : Fin m, ProbDistribution (α i.castSucc) := fun i => p i.castSucc
      let q' : ∀ i : Fin m, ProbDistribution (α i.castSucc) := fun i => q i.castSucc
      let e : ((∀ i : Fin m, α i.castSucc) × α (Fin.last m)) ≃ (∀ i : Fin (m + 1), α i) :=
        { toFun := fun ⟨x, y⟩ i => Fin.lastCases y (fun j => x j) i
          invFun := fun z => (fun j => z j.castSucc, z (Fin.last m))
          left_inv := fun ⟨x, y⟩ => by ext i <;> simp
          right_inv := fun z => by
            funext i
            refine Fin.lastCases ?_ ?_ i <;> simp }
      have hkl_eq : klDiv (probProdPi p) (probProdPi q) =
          klDiv (probBind (probProdPi p') (fun _ => p (Fin.last m)))
                (probBind (probProdPi q') (fun _ => q (Fin.last m))) := by
        unfold klDiv
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
        have hp_eq : (probProdPi p (e (x, y)) : ℝ) =
            (probBind (probProdPi p') (fun _ => p (Fin.last m)) (x, y) : ℝ) := by
          simp only [probProdPi_apply, probBind_apply, Fin.prod_univ_castSucc, e, p']
          simp
        have hq_eq : (probProdPi q (e (x, y)) : ℝ) =
            (probBind (probProdPi q') (fun _ => q (Fin.last m)) (x, y) : ℝ) := by
          simp only [probProdPi_apply, probBind_apply, Fin.prod_univ_castSucc, e, q']
          simp
        rw [hp_eq, hq_eq]
      have hac_base : AbsCont (probProdPi p') (probProdPi q') := by
        intro x hx
        rw [probProdPi_apply] at hx ⊢
        rw [Finset.prod_eq_zero_iff] at hx ⊢
        rcases hx with ⟨i, hi, h0⟩
        exact ⟨i, hi, hac i.castSucc (x i) h0⟩
      rw [hkl_eq, kl_chain_rule (probProdPi p') (probProdPi q')
        (fun _ => p (Fin.last m)) (fun _ => q (Fin.last m)) hac_base (fun _ _ => hac (Fin.last m)),
        probExpect_const, kl_prodPi p' q' (fun i => hac i.castSucc), Fin.sum_univ_castSucc]

end RealInfoHelpers

/-! ## Section 2: Quantum Matrix Products, POVM Operations, Outcome States & Protocol Combinators -/

section QuantumHelpers

/-- Construct a `HermitianMat` from `M.IsHermitian` without leaking `selfAdjoint` transparency mismatches. -/
def mkHerm {d : Type*} [Fintype d] [DecidableEq d] (M : Matrix d d ℂ) (h : M.IsHermitian) :
    HermitianMat d ℂ :=
  ⟨M, Matrix.isHermitian_iff_isSelfAdjoint.mp h⟩

@[simp] lemma mkHerm_mat {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℂ) (h : M.IsHermitian) : (mkHerm M h).mat = M := rfl

lemma hermitian_smul_le_smul_of_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    {A B : HermitianMat d ℂ} {c : ℝ} (hAB : A ≤ B) (hc : 0 ≤ c) :
    c • A ≤ c • B := by
  rw [HermitianMat.le_iff] at hAB ⊢
  rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_smul, ← smul_sub]
  have heq : c • (B.mat - A.mat) = ((c : ℂ) • (B.mat - A.mat)) := by
    ext i j; simp [Complex.real_smul]
  rw [heq]
  exact hAB.smul (by exact_mod_cast hc)

lemma hermitian_smul_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    {A : HermitianMat d ℂ} {c : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) :
    0 ≤ c • A := by
  have := hermitian_smul_le_smul_of_nonneg hA hc
  rwa [smul_zero] at this

lemma hermitian_trace_finset_sum {ι d : Type*} [Fintype d] [DecidableEq d]
    (s : Finset ι) (f : ι → HermitianMat d ℂ) :
    (∑ i ∈ s, f i).trace = ∑ i ∈ s, (f i).trace := by
  simp only [HermitianMat.trace_eq_re_trace, HermitianMat.mat_finset_sum, Matrix.trace_sum, map_sum]

lemma piProd_apply {ι : Type*} [Fintype ι] {d : ι → Type*}
    (A : ∀ i, Matrix (d i) (d i) ℂ) (x y : ∀ i, d i) :
    Matrix.piProd A x y = ∏ i, A i (x i) (y i) := rfl

lemma piProd_one {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ i, DecidableEq (d i)] :
    Matrix.piProd (fun i : ι => (1 : Matrix (d i) (d i) ℂ)) = 1 := by
  classical
  ext x y
  simp only [Matrix.piProd, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun hc => (h hc).elim]
    have hex : ∃ i : ι, x i ≠ y i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma piProd_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → Type*} [∀ i, Fintype (d i)]
    (A B : ∀ i, Matrix (d i) (d i) ℂ) :
    Matrix.piProd A * Matrix.piProd B = Matrix.piProd (fun i => A i * B i) := by
  ext x z
  simp only [Matrix.mul_apply, Matrix.piProd, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm

lemma piProd_conjTranspose {ι : Type*} [Fintype ι] {d : ι → Type*}
    (A : ∀ i, Matrix (d i) (d i) ℂ) :
    (Matrix.piProd A)ᴴ = Matrix.piProd (fun i => (A i)ᴴ) := by
  ext x y
  simp [Matrix.piProd, Matrix.conjTranspose_apply, star_prod]

lemma piProd_smul {ι : Type*} [Fintype ι] {d : ι → Type*}
    (c : ι → ℂ) (A : ∀ i, Matrix (d i) (d i) ℂ) :
    Matrix.piProd (fun i => c i • A i) = (∏ i, c i) • Matrix.piProd A := by
  ext x y
  change ∏ i, c i * A i (x i) (y i) = (∏ i, c i) * ∏ i, A i (x i) (y i)
  rw [Finset.prod_mul_distrib]

lemma piProd_trace {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*} [∀ i, Fintype (d i)]
    (A : ∀ i, Matrix (d i) (d i) ℂ) :
    (Matrix.piProd A).trace = ∏ i, (A i).trace := by
  change ∑ x : ∀ i, d i, ∏ i : ι, A i (x i) (x i) = ∏ i : ι, ∑ y : d i, A i y y
  exact (Fintype.prod_sum (fun i x => A i x x)).symm

lemma npow_m_eq_piProd {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) (k : ℕ) :
    (ρ ⊗ᴹ^ k).m = Matrix.piProd (fun _ : Fin k => ρ.m) := rfl

/-- Helper: `A⁻¹^{1/2} * A^{1/2} = 1` and `A^{1/2} * A⁻¹^{1/2} = 1` for `A.mat.PosDef`. -/
lemma sqrt_inv_mul_sqrt_eq_one {d : Type*} [Fintype d] [DecidableEq d]
    {A : HermitianMat d ℂ} (hA : A.mat.PosDef) :
    (A⁻¹).sqrt.mat * A.sqrt.mat = 1 ∧ A.sqrt.mat * (A⁻¹).sqrt.mat = 1 := by
  let S := A.sqrt.mat
  let Sinv := (A⁻¹).sqrt.mat
  have hS_sq : S * S = A.mat := HermitianMat.sqrt_sq (HermitianMat.zero_le_iff.mpr hA.posSemidef)
  have hc : Commute (A⁻¹).mat A.mat := by
    change (A.mat)⁻¹ * A.mat = A.mat * (A.mat)⁻¹
    have hu : IsUnit A.mat.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
    rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu]
  have hcomm : Commute Sinv S :=
    HermitianMat.commute_sqrt_right (HermitianMat.commute_sqrt_left hc)
  have h1 : Sinv * S = 1 := by
    have hmul := HermitianMat.sqrt_inv_mul_self_mul_sqrt_inv_eq_one hA
    have hprod_psd : (Sinv * S).PosSemidef := by
      have hSinv_psd : Sinv.PosSemidef := HermitianMat.zero_le_iff.mp (HermitianMat.sqrt_nonneg _)
      have hS_half := HermitianMat.sqrt_sq (HermitianMat.sqrt_nonneg A)
      let T := A.sqrt.sqrt.mat
      have hTH : Tᴴ = T := A.sqrt.sqrt.H
      have hcommT : Commute Sinv T := HermitianMat.commute_sqrt_right hcomm
      have heq : Sinv * S = Tᴴ * Sinv * T := by
        rw [hTH, ← hcommT.eq, Matrix.mul_assoc, hS_half]
      rw [heq]
      exact hSinv_psd.conjTranspose_mul_mul_same T
    have hsq : (Sinv * S) * (Sinv * S) = 1 := by
      calc (Sinv * S) * (Sinv * S)
          = (Sinv * S) * (S * Sinv) := by rw [hcomm.eq]
        _ = Sinv * (S * S) * Sinv := by simp only [Matrix.mul_assoc]
        _ = Sinv * A.mat * Sinv := by rw [hS_sq]
        _ = 1 := hmul
    have hH := hprod_psd.isHermitian
    have heig : ∀ i, hH.eigenvalues i = 1 := by
      intro i
      have hnn := hprod_psd.eigenvalues_nonneg i
      have hv := hH.mulVec_eigenvectorBasis i
      have hv2 : ((Sinv * S) * (Sinv * S)) *ᵥ (hH.eigenvectorBasis i).ofLp =
          ((hH.eigenvalues i) ^ 2 : ℝ) • (hH.eigenvectorBasis i).ofLp := by
        rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, sq]
      rw [hsq, Matrix.one_mulVec] at hv2
      have hne : (hH.eigenvectorBasis i).ofLp ≠ 0 := by
        intro h0
        have hn := hH.eigenvectorBasis.orthonormal.1 i
        have : ‖hH.eigenvectorBasis i‖ = 0 := by
          rw [norm_eq_zero]; exact PiLp.ext fun j => congrFun h0 j
        linarith
      have hsq1 : (hH.eigenvalues i) ^ 2 = 1 := by
        by_contra hne1
        have : ((hH.eigenvalues i) ^ 2 - 1 : ℝ) • (hH.eigenvectorBasis i).ofLp = 0 := by
          rw [sub_smul, one_smul, hv2.symm, sub_self]
        exact hne ((smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne1))
      nlinarith
    have hspec := hH.spectral_theorem
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) = (1 : Matrix d d ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [heig]
      · simp [hij]
    rw [hdiag, map_one] at hspec
    exact hspec
  exact ⟨h1, by rw [← hcomm.eq, h1]⟩

/-- If `ρ.m.PosDef`, then `(ρ ⊗ᴹ^ k).m.PosDef`. -/
lemma npow_posDef {d : Type*} [Fintype d] [DecidableEq d] {ρ : MState d}
    (hρ : ρ.m.PosDef) (k : ℕ) :
    (ρ ⊗ᴹ^ k).m.PosDef := by
  rw [npow_m_eq_piProd]
  have hPSD : (Matrix.piProd (fun _ : Fin k => ρ.m)).PosSemidef :=
    Matrix.PosSemidef.piProd (fun _ => ρ.psd)
  rw [hPSD.posDef_iff_isUnit]
  let Sinv := Matrix.piProd (fun _ : Fin k => (ρ.M⁻¹).mat)
  have hmul : Matrix.piProd (fun _ : Fin k => ρ.m) * Sinv = 1 := by
    rw [piProd_mul (d := fun _ : Fin k => d)]
    have h1 : (fun _ : Fin k => ρ.m * (ρ.M⁻¹).mat) = fun _ => (1 : Matrix d d ℂ) := by
      funext _
      change ρ.M.mat * (ρ.M.mat)⁻¹ = 1
      exact Matrix.mul_nonsing_inv ρ.M.mat (isUnit_iff_ne_zero.mpr hρ.det_pos.ne')
    rw [h1, piProd_one]
  exact isUnit_iff_exists_inv.mpr ⟨Sinv, hmul⟩

/-- For any positive-definite state `σ`, `Λ.measure ρ ≪ Λ.measure σ` for every POVM `Λ`. -/
lemma absCont_measure_of_posDef {X d : Type*} [Fintype X] [Fintype d] [DecidableEq d]
    (Λ : POVM X d) (ρ σ : MState d) (hσ : σ.m.PosDef) :
    AbsCont (Λ.measure ρ) (Λ.measure σ) := by
  intro y hy
  have hinner0 : ⟪Λ.mats y, σ.M⟫ = 0 := hy
  have hEy0 : Λ.mats y = 0 := by
    have htr : ((Λ.mats y).mat * σ.m).trace = 0 := by
      have hconj := HermitianMat.inner_eq_trace_rc (Λ.mats y) σ.M
      have hEq : ((Λ.mats y).mat * σ.m).trace = (⟪Λ.mats y, σ.M⟫ : ℂ) := hconj.symm
      rw [hEq, hinner0]; simp
    let S := σ.M.sqrt.mat
    let Sinv := (σ.M⁻¹).sqrt.mat
    have hS_sq : S * S = σ.m := HermitianMat.sqrt_sq σ.nonneg
    have hSES_psd : (S * (Λ.mats y).mat * S).PosSemidef := by
      have hEpsd : (Λ.mats y).mat.PosSemidef := HermitianMat.zero_le_iff.mp (Λ.nonneg y)
      have hSH : Sᴴ = S := σ.M.sqrt.H
      simpa [hSH] using hEpsd.conjTranspose_mul_mul_same S
    have hSES_tr : (S * (Λ.mats y).mat * S).trace = 0 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hS_sq, Matrix.trace_mul_comm]
      exact htr
    have hSES_zero : S * (Λ.mats y).mat * S = 0 :=
      (Matrix.PosSemidef.trace_zero_iff hSES_psd).mp hSES_tr
    have hinv := sqrt_inv_mul_sqrt_eq_one hσ
    have hmat0 : (Λ.mats y).mat = 0 := by
      calc (Λ.mats y).mat
          = (Sinv * S) * (Λ.mats y).mat * (S * Sinv) := by
              rw [hinv.1, hinv.2, Matrix.one_mul, Matrix.mul_one]
        _ = Sinv * (S * (Λ.mats y).mat * S) * Sinv := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hSES_zero, Matrix.mul_zero, Matrix.zero_mul]
    exact HermitianMat.ext hmat0
  change ⟪Λ.mats y, ρ.M⟫ = 0
  rw [hEy0, inner_zero_left]

/-- Classical-channel DPI for measuring a diagonal (`MState.ofClassical`) state with any POVM. -/
theorem povm_classical_kl_le {X d : Type*} [Fintype X] [Fintype d] [DecidableEq d]
    (Λ : POVM X d) (p q : ProbDistribution d) (hac : AbsCont p q) :
    klDiv (Λ.measure (MState.ofClassical p)) (Λ.measure (MState.ofClassical q)) ≤ klDiv p q := by
  classical
  let K : d → ProbDistribution X := fun x => ProbDistribution.mk'
    (fun y => Complex.re ((Λ.mats y).mat x x))
    (fun y => by
      have hpsd : (Λ.mats y).mat.PosSemidef := HermitianMat.zero_le_iff.mp (Λ.nonneg y)
      exact (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := x))).1)
    (by
      have hsum : (∑ y : X, (Λ.mats y).mat x x) = 1 := by
        have h1 : (∑ y : X, (Λ.mats y).mat) x x = (1 : Matrix d d ℂ) x x := by
          rw [← HermitianMat.mat_finset_sum, Λ.normalized]; rfl
        simpa [Matrix.sum_apply] using h1
      have := congrArg Complex.re hsum
      simpa [Complex.re_sum] using this)
  have hmeas_eq : ∀ r : ProbDistribution d,
      Λ.measure (MState.ofClassical r) = probMap Prod.snd (probBind r K) := by
    intro r
    ext y
    change ⟪Λ.mats y, (MState.ofClassical r).M⟫ =
      ∑ xy ∈ Finset.univ.filter (fun xy : d × X => xy.2 = y), (r xy.1 : ℝ) * (K xy.1 xy.2 : ℝ)
    rw [HermitianMat.inner_eq_re_trace]
    have htr : ((Λ.mats y).mat * (MState.ofClassical r).m).trace =
        ∑ x : d, (Λ.mats y).mat x x * (r x : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.m,
        MState.coe_ofClassical, HermitianMat.diagonal]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hzx
        change (Λ.mats y).mat x z * Matrix.diagonal (fun u : d => ((r u : ℝ) : ℂ)) z x = 0
        rw [Matrix.diagonal_apply_ne _ hzx, mul_zero]
      · simp
    change Complex.re ((Λ.mats y).mat * (MState.ofClassical r).m).trace = _
    rw [htr, Complex.re_sum]
    have hfilter : ∑ xy ∈ Finset.univ.filter (fun xy : d × X => xy.2 = y),
        (r xy.1 : ℝ) * (K xy.1 xy.2 : ℝ) =
        ∑ x : d, (r x : ℝ) * (K x y : ℝ) := by
      refine Finset.sum_bij (fun xy _ => xy.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Prod.ext hx (h₁.trans h₂.symm)
      · intro x _
        exact ⟨(x, y), by simp, rfl⟩
      · intro ⟨x, y'⟩ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        subst h; rfl
    rw [hfilter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hK : (K x y : ℝ) = Complex.re ((Λ.mats y).mat x x) := rfl
    rw [hK, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hmeas_eq p, hmeas_eq q]
  have hac_bind : AbsCont (probBind p K) (probBind q K) := by
    intro ⟨x, y⟩ h0
    simp only [probBind_apply] at h0 ⊢
    rcases mul_eq_zero.mp h0 with hq0 | hk0
    · rw [hac x hq0, zero_mul]
    · rw [hk0, mul_zero]
  calc klDiv (probMap Prod.snd (probBind p K)) (probMap Prod.snd (probBind q K))
      ≤ klDiv (probBind p K) (probBind q K) := data_processing_kl Prod.snd hac_bind
    _ = klDiv p q + probExpect p (fun x => klDiv (K x) (K x)) :=
        kl_chain_rule p q K K hac (fun _ _ => absCont_refl _)
    _ = klDiv p q := by
        have h0 : ∀ x, klDiv (K x) (K x) = 0 := fun x => by
          unfold klDiv
          refine Finset.sum_eq_zero fun y _ => ?_
          split_ifs with h
          · rfl
          · rw [div_self h, Real.log_one, mul_zero]
        simp [probExpect, h0]

/-- Reindex a POVM along an equivalence of Hilbert-space basis types `e : d₂ ≃ d₁`. -/
def povmReindex {X d₁ d₂ : Type*} [Fintype X] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] (Λ : POVM X d₁) (e : d₂ ≃ d₁) : POVM X d₂ where
  mats x := (Λ.mats x).reindex e.symm
  nonneg x := by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_reindex]
    exact (HermitianMat.zero_le_iff.mp (Λ.nonneg x)).submatrix e
  normalized := by
    ext i j
    have h := congrFun₂ (congrArg HermitianMat.mat Λ.normalized) (e i) (e j)
    simp only [HermitianMat.mat_finset_sum, HermitianMat.mat_reindex, HermitianMat.mat_one,
      Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply] at h ⊢
    simpa [Equiv.apply_eq_iff_eq] using h

lemma povmReindex_measure {X d₁ d₂ : Type*} [Fintype X] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] (Λ : POVM X d₁) (e : d₂ ≃ d₁) (ρ : MState d₂) :
    (povmReindex Λ e).measure ρ = Λ.measure (ρ.relabel e.symm) := by
  ext y
  change ⟪(Λ.mats y).reindex e.symm, ρ.M⟫ = ⟪Λ.mats y, ρ.M.reindex e⟫
  simp only [HermitianMat.inner_eq_re_trace, HermitianMat.mat_reindex]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm]
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- Raw matrix of the right-absorbed POVM effect `Tr_R((I ⊗ σ) E_y)` via spectral decomposition of `σ`. -/
def povmAbsorbRightMat {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (E : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) (σ : MState d₂) : Matrix d₁ d₁ ℂ :=
  let U : Matrix d₂ d₂ ℂ := (σ.M.H.eigenvectorUnitary : Matrix d₂ d₂ ℂ)
  let ev : d₂ → ℝ := σ.M.H.eigenvalues
  let V : d₂ → Matrix (d₁ × d₂) d₁ ℂ := fun a =>
    Matrix.of fun p i => if p.1 = i then U p.2 a else 0
  ∑ a : d₂, ((ev a : ℝ) : ℂ) • ((V a)ᴴ * E * V a)

lemma povmAbsorbRightMat_posSemidef {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    {E : Matrix (d₁ × d₂) (d₁ × d₂) ℂ} (hE : E.PosSemidef) (σ : MState d₂) :
    (povmAbsorbRightMat E σ).PosSemidef := by
  unfold povmAbsorbRightMat
  refine Finset.sum_induction _ (fun M : Matrix d₁ d₁ ℂ => M.PosSemidef)
    (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun a _ => ?_
  have hlam : (0 : ℂ) ≤ (σ.M.H.eigenvalues a : ℂ) := by
    exact_mod_cast σ.psd.eigenvalues_nonneg a
  exact (hE.conjTranspose_mul_mul_same _).smul hlam

/-- Absorb a fixed ancilla state `σ : MState d₂` into a joint POVM `Λ : POVM X (d₁ × d₂)`,
    yielding a genuine POVM on `d₁` whose Born distribution on `ρ` equals `Λ.measure (ρ ⊗ᴹ σ)`. -/
def povmAbsorbRight {X d₁ d₂ : Type*} [Fintype X] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] (Λ : POVM X (d₁ × d₂)) (σ : MState d₂) :
    POVM X d₁ where
  mats y := mkHerm (povmAbsorbRightMat (Λ.mats y).mat σ)
    (povmAbsorbRightMat_posSemidef (HermitianMat.zero_le_iff.mp (Λ.nonneg y)) σ).isHermitian
  nonneg y := HermitianMat.zero_le_iff.mpr
    (povmAbsorbRightMat_posSemidef (HermitianMat.zero_le_iff.mp (Λ.nonneg y)) σ)
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    change ∑ y : X, povmAbsorbRightMat (Λ.mats y).mat σ = 1
    let U : Matrix d₂ d₂ ℂ := (σ.M.H.eigenvectorUnitary : Matrix d₂ d₂ ℂ)
    let V : d₂ → Matrix (d₁ × d₂) d₁ ℂ := fun a =>
      Matrix.of fun p i => if p.1 = i then U p.2 a else 0
    have hV_iso : ∀ a : d₂, (V a)ᴴ * V a = (1 : Matrix d₁ d₁ ℂ) := by
      intro a
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply,
        Fintype.sum_prod_type, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          have hcol := Matrix.unitaryGroup_row_norm σ.M.H.eigenvectorUnitary a
          have hsum : ∑ b : d₂, star (U b a) * U b a = ((∑ b : d₂, ‖U b a‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Complex.star_def, Complex.conj_mul']
            norm_cast
          rw [hsum, hcol]; simp
        · intro k _ hki
          refine Finset.sum_eq_zero fun b _ => ?_; simp [hki]
        · simp
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki]
    unfold povmAbsorbRightMat
    rw [Finset.sum_comm]
    have hinner : ∀ a : d₂,
        ∑ y : X, ((σ.M.H.eigenvalues a : ℝ) : ℂ) • ((V a)ᴴ * (Λ.mats y).mat * V a) =
          ((σ.M.H.eigenvalues a : ℝ) : ℂ) • (1 : Matrix d₁ d₁ ℂ) := by
      intro a
      rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
        ← HermitianMat.mat_finset_sum, Λ.normalized, HermitianMat.mat_one, Matrix.mul_one,
        hV_iso a]
    change ∑ a : d₂, ∑ y : X, ((σ.M.H.eigenvalues a : ℝ) : ℂ) • ((V a)ᴴ * (Λ.mats y).mat * V a) = 1
    simp_rw [hinner, ← Finset.sum_smul]
    have htr : ∑ a : d₂, ((σ.M.H.eigenvalues a : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum]
      have := σ.M.sum_eigenvalues_eq_trace
      rw [σ.tr] at this
      exact_mod_cast this
    rw [htr, one_smul]

lemma povmAbsorbRight_measure {X d₁ d₂ : Type*} [Fintype X] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] (Λ : POVM X (d₁ × d₂)) (σ : MState d₂) (ρ : MState d₁) :
    (povmAbsorbRight Λ σ).measure ρ = Λ.measure (ρ ⊗ᴹ σ) := by
  ext y
  change ⟪(povmAbsorbRight Λ σ).mats y, ρ.M⟫ = ⟪Λ.mats y, (ρ ⊗ᴹ σ).M⟫
  simp only [HermitianMat.inner_eq_re_trace]
  congr 1
  let U : Matrix d₂ d₂ ℂ := (σ.M.H.eigenvectorUnitary : Matrix d₂ d₂ ℂ)
  let ev : d₂ → ℝ := σ.M.H.eigenvalues
  have hσ_entry : ∀ b₁ b₂ : d₂, σ.m b₁ b₂ = ∑ a : d₂, (ev a : ℂ) * U b₁ a * star (U b₂ a) := by
    intro b₁ b₂
    have hspec := σ.M.H.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have h := congrFun₂ hspec b₁ b₂
    change σ.m b₁ b₂ = (U * Matrix.diagonal (Complex.ofReal ∘ ev) * Uᴴ) b₁ b₂ at h
    rw [h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Function.comp_apply]
    ring
  change (povmAbsorbRightMat (Λ.mats y).mat σ * ρ.m).trace = ((Λ.mats y).mat * (ρ ⊗ᴹ σ).m).trace
  unfold povmAbsorbRightMat
  rw [Finset.sum_mul, Matrix.trace_sum]
  simp_rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type]
  have hterm : ∀ a : d₂,
      (ev a : ℂ) * ∑ i : d₁, ∑ j : d₁,
        (∑ k : d₁, ∑ b₂ : d₂,
          (∑ l : d₁, ∑ b₁ : d₂,
            star (if l = i then U b₁ a else 0) * (Λ.mats y).mat (l, b₁) (k, b₂)) *
            (if k = j then U b₂ a else 0)) * ρ.m j i =
      ∑ i : d₁, ∑ j : d₁, ∑ b₁ : d₂, ∑ b₂ : d₂,
        (Λ.mats y).mat (i, b₁) (j, b₂) * (ρ.m j i * ((ev a : ℂ) * U b₂ a * star (U b₁ a))) := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk : ∑ k : d₁, ∑ b₂ : d₂,
        (∑ l : d₁, ∑ b₁ : d₂,
          star (if l = i then U b₁ a else 0) * (Λ.mats y).mat (l, b₁) (k, b₂)) *
          (if k = j then U b₂ a else 0) =
        ∑ b₂ : d₂, (∑ b₁ : d₂, star (U b₁ a) * (Λ.mats y).mat (i, b₁) (j, b₂)) * U b₂ a := by
      rw [Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun b₂ _ => ?_
        simp only [↓reduceIte]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli
          refine Finset.sum_eq_zero fun b₁ _ => ?_; simp [hli]
        · simp
      · intro k _ hkj
        refine Finset.sum_eq_zero fun b₂ _ => ?_; simp [hkj]
      · simp
    rw [hk]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by ring
  have hlhs_eq : (∑ a : d₂, (ev a : ℂ) * ∑ i : d₁, ∑ j : d₁,
      (∑ k : d₁, ∑ b₂ : d₂,
        (∑ l : d₁, ∑ b₁ : d₂,
          star (if l = i then U b₁ a else 0) * (Λ.mats y).mat (l, b₁) (k, b₂)) *
          (if k = j then U b₂ a else 0)) * ρ.m j i) =
      ∑ a : d₂, ∑ i : d₁, ∑ j : d₁, ∑ b₁ : d₂, ∑ b₂ : d₂,
        (Λ.mats y).mat (i, b₁) (j, b₂) * (ρ.m j i * ((ev a : ℂ) * U b₂ a * star (U b₁ a))) :=
    Finset.sum_congr rfl fun a _ => hterm a
  change (∑ a : d₂, (ev a : ℂ) * ∑ i : d₁, ∑ j : d₁,
      (∑ k : d₁, ∑ b₂ : d₂,
        (∑ l : d₁, ∑ b₁ : d₂,
          star (if l = i then U b₁ a else 0) * (Λ.mats y).mat (l, b₁) (k, b₂)) *
          (if k = j then U b₂ a else 0)) * ρ.m j i) = _
  rw [hlhs_eq]
  have hrhs : ∑ i : d₁, ∑ b₁ : d₂, ∑ j : d₁, ∑ b₂ : d₂,
        (Λ.mats y).mat (i, b₁) (j, b₂) * (ρ ⊗ᴹ σ).m (j, b₂) (i, b₁) =
      ∑ i : d₁, ∑ j : d₁, ∑ b₁ : d₂, ∑ b₂ : d₂,
        (Λ.mats y).mat (i, b₁) (j, b₂) * (ρ.m j i * σ.m b₂ b₁) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b₁ _ =>
      Finset.sum_congr rfl fun b₂ _ => ?_
    rfl
  rw [hrhs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  rw [hσ_entry b₂ b₁, Finset.mul_sum, Finset.mul_sum]

/-- Equivalence `((Fin k → d₁) × (Fin k → d₂)) ≃ (Fin k → d₁ × d₂)`. -/
def prodFunEquiv {d₁ d₂ : Type*} (k : ℕ) :
    ((Fin k → d₁) × (Fin k → d₂)) ≃ (Fin k → d₁ × d₂) where
  toFun p i := (p.1 i, p.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Absorb a fixed right ancilla state `σ : MState d₂` into a `k`-copy POVM on `d₁ × d₂`,
    yielding a `k`-copy POVM on `d₁`. -/
def povmAbsorbRightCopy {X d₁ d₂ : Type*} [Fintype X] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {k : ℕ}
    (Λ : POVM X (Fin k → d₁ × d₂)) (σ : MState d₂) :
    POVM X (Fin k → d₁) :=
  povmAbsorbRight (povmReindex Λ (prodFunEquiv k)) (σ ⊗ᴹ^ k)

lemma povmAbsorbRightCopy_measure {X d₁ d₂ : Type*} [Fintype X] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {k : ℕ}
    (Λ : POVM X (Fin k → d₁ × d₂)) (σ : MState d₂) (ρ : MState d₁) :
    (povmAbsorbRightCopy Λ σ).measure (ρ ⊗ᴹ^ k) = Λ.measure ((ρ ⊗ᴹ σ) ⊗ᴹ^ k) := by
  unfold povmAbsorbRightCopy
  rw [povmAbsorbRight_measure, povmReindex_measure]
  congr 1
  apply MState.ext_m
  ext x y
  simp only [MState.m, MState.prod, HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply,
    MState.npow, MState.piProd, Matrix.piProd, prodFunEquiv, Finset.prod_mul_distrib]
  rfl

/-- Success probability of a `Fin M → ℝ`-output protocol on state `ρ` for Pauli list `P` at error `ε`. -/
def pauliEstSuccess {n M : ℕ} (P : Fin M → PauliString n) (ε : ℝ)
    (ρ : MState (QubitVec n)) (μhat : Fin M → ℝ) : Prop :=
  ∀ i : Fin M, |μhat i - ρ.exp_val (pauliHerm (P i))| ≤ ε

/-- Event probability on transcripts for an arbitrary output predicate `E : Out → Prop`
    (does not require `Fintype Out`). -/
def protocolEventProb {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (prot : AdaptiveBatchProtocol d Out B) (ρ : MState d)
    (E : Out → Prop) [DecidablePred E] : ℝ :=
  probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
    (fun t => E (AdaptiveBatchProtocol.transcriptOut t))

lemma protocolEventProb_halt {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (out : Out) (ρ : MState d) (E : Out → Prop) [DecidablePred E] :
    protocolEventProb (.halt out : AdaptiveBatchProtocol d Out B) ρ E =
      if E out then 1 else 0 := by
  rw [protocolEventProb, probEvent_eq_expect, probExpect]
  change ∑ t : PUnit, (ProbDistribution.constant PUnit.unit t : ℝ) * (if E out then (1 : ℝ) else 0) = _
  simp [ProbDistribution.constant]

lemma protocolEventProb_step {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (k : ℕ) (hk : k ≤ B) (m : ℕ) (hm : 0 < m)
    (Λ : POVM (Fin m) (Fin k → d)) (next : Fin m → AdaptiveBatchProtocol d Out B)
    (ρ : MState d) (E : Out → Prop) [DecidablePred E] :
    protocolEventProb (.step k hk m hm Λ next) ρ E =
      probExpect (Λ.measure (ρ ⊗ᴹ^ k)) (fun y => protocolEventProb (next y) ρ E) := by
  simp only [protocolEventProb, probEvent_eq_expect, probExpect]
  rw [AdaptiveBatchProtocol.sum_transcript_step]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change ((Λ.measure (ρ ⊗ᴹ^ k) y : ℝ) *
      (AdaptiveBatchProtocol.transcriptLaw (next y) (AdaptiveBatchProtocol.iidSupply ρ) t : ℝ)) *
      (if E (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0) = _
  ring

/-- Output distribution at a `halt` node (for finite `Out`). -/
lemma outputLaw_halt {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] {B : ℕ}
    (out : Out) (supply : AdaptiveBatchProtocol.BatchSupply d B) (o : Out) :
    (AdaptiveBatchProtocol.outputLaw (.halt out : AdaptiveBatchProtocol d Out B) supply o : ℝ) =
      if out = o then 1 else 0 := by
  rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
  change ∑ t ∈ Finset.univ.filter (fun _ : PUnit => out = o),
      (ProbDistribution.constant PUnit.unit t : ℝ) = _
  rw [Finset.sum_filter]
  simp [ProbDistribution.constant]

/-- Output distribution at a `step` node decomposes by conditioning on the first outcome. -/
lemma outputLaw_step {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] {B : ℕ}
    (k : ℕ) (hk : k ≤ B) (m : ℕ) (hm : 0 < m)
    (Λ : POVM (Fin m) (Fin k → d)) (next : Fin m → AdaptiveBatchProtocol d Out B)
    (supply : AdaptiveBatchProtocol.BatchSupply d B) (o : Out) :
    (AdaptiveBatchProtocol.outputLaw (.step k hk m hm Λ next) supply o : ℝ) =
      probExpect (Λ.measure (supply k hk))
        (fun y => (AdaptiveBatchProtocol.outputLaw (next y) supply o : ℝ)) := by
  simp only [AdaptiveBatchProtocol.outputLaw, probMap_apply, Finset.sum_filter]
  rw [AdaptiveBatchProtocol.sum_transcript_step]
  unfold probExpect
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (if AdaptiveBatchProtocol.transcriptOut t = o then
      (Λ.measure (supply k hk) y : ℝ) * (AdaptiveBatchProtocol.transcriptLaw (next y) supply t : ℝ)
    else 0) = _
  split_ifs <;> ring

/-- Lift `povmReindex` to a full `AdaptiveBatchProtocol` (arbitrary `Out`), preserving
    transcript event probabilities and `expectedCopies`. -/
def protocolReindex {d₁ d₂ Out : Type} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B : ℕ} (P : AdaptiveBatchProtocol d₁ Out B) (e : d₂ ≃ d₁) :
    AdaptiveBatchProtocol d₂ Out B :=
  match P with
  | .halt out => .halt out
  | .step k hk m hm Λ next =>
      .step k hk m hm (povmReindex Λ (Equiv.arrowCongr (Equiv.refl (Fin k)) e))
        (fun y => protocolReindex (next y) e)

lemma protocolReindex_event_and_copies {d₁ d₂ Out : Type}
    [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] {B : ℕ}
    (P : AdaptiveBatchProtocol d₁ Out B) (e : d₂ ≃ d₁) (ρ : MState d₂)
    (E : Out → Prop) [DecidablePred E] :
    protocolEventProb (protocolReindex P e) ρ E = protocolEventProb P (ρ.relabel e.symm) E ∧
    (protocolReindex P e).expectedCopies ρ = P.expectedCopies (ρ.relabel e.symm) := by
  have hrel : ∀ (k : ℕ), (ρ ⊗ᴹ^ k).relabel (Equiv.arrowCongr (Equiv.refl (Fin k)) e).symm =
      (ρ.relabel e.symm) ⊗ᴹ^ k := by
    intro k
    apply MState.ext_m
    ext x y
    change ∏ i : Fin k, ρ.m (e.symm (x i)) (e.symm (y i)) =
      ∏ i : Fin k, ρ.m (e.symm (x i)) (e.symm (y i))
    rfl
  induction P with
  | halt out =>
      exact ⟨by simp [protocolReindex, protocolEventProb_halt], by
        simp [protocolReindex, AdaptiveBatchProtocol.expectedCopies,
          AdaptiveBatchProtocol.expectedCopiesSupply_halt]⟩
  | step k hk m hm Λ next ih =>
      have hmeas : (povmReindex Λ (Equiv.arrowCongr (Equiv.refl (Fin k)) e)).measure (ρ ⊗ᴹ^ k) =
          Λ.measure ((ρ.relabel e.symm) ⊗ᴹ^ k) := by
        rw [povmReindex_measure, hrel]
      constructor
      · simp only [protocolReindex, protocolEventProb_step]
        rw [hmeas]
        unfold probExpect
        refine Finset.sum_congr rfl fun y _ => congrArg _ (ih y).1
      · simp only [protocolReindex, AdaptiveBatchProtocol.expectedCopies,
          AdaptiveBatchProtocol.expectedCopiesSupply_step, AdaptiveBatchProtocol.iidSupply]
        rw [hmeas]
        unfold probExpect
        congr 1
        refine Finset.sum_congr rfl fun y _ => congrArg _ (ih y).2

/-- Lift `povmAbsorbRightCopy` to a full `AdaptiveBatchProtocol` on `d₁ × d₂` (arbitrary `Out`),
    absorbing a fixed ancilla state `σ : MState d₂` on every copy. -/
def protocolAbsorbRight {d₁ d₂ Out : Type} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {B : ℕ}
    (P : AdaptiveBatchProtocol (d₁ × d₂) Out B) (σ : MState d₂) :
    AdaptiveBatchProtocol d₁ Out B :=
  match P with
  | .halt out => .halt out
  | .step k hk m hm Λ next =>
      .step k hk m hm (povmAbsorbRightCopy Λ σ) (fun y => protocolAbsorbRight (next y) σ)

lemma protocolAbsorbRight_event_and_copies {d₁ d₂ Out : Type} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {B : ℕ}
    (P : AdaptiveBatchProtocol (d₁ × d₂) Out B) (σ : MState d₂) (ρ : MState d₁)
    (E : Out → Prop) [DecidablePred E] :
    protocolEventProb (protocolAbsorbRight P σ) ρ E = protocolEventProb P (ρ ⊗ᴹ σ) E ∧
    (protocolAbsorbRight P σ).expectedCopies ρ = P.expectedCopies (ρ ⊗ᴹ σ) := by
  induction P with
  | halt out =>
      exact ⟨by simp [protocolAbsorbRight, protocolEventProb_halt], by
        simp [protocolAbsorbRight, AdaptiveBatchProtocol.expectedCopies,
          AdaptiveBatchProtocol.expectedCopiesSupply_halt]⟩
  | step k hk m hm Λ next ih =>
      have hmeas : (povmAbsorbRightCopy Λ σ).measure (ρ ⊗ᴹ^ k) = Λ.measure ((ρ ⊗ᴹ σ) ⊗ᴹ^ k) :=
        povmAbsorbRightCopy_measure Λ σ ρ
      constructor
      · simp only [protocolAbsorbRight, protocolEventProb_step]
        rw [hmeas]
        unfold probExpect
        refine Finset.sum_congr rfl fun y _ => congrArg _ (ih y).1
      · simp only [protocolAbsorbRight, AdaptiveBatchProtocol.expectedCopies,
          AdaptiveBatchProtocol.expectedCopiesSupply_step, AdaptiveBatchProtocol.iidSupply]
        rw [hmeas]
        unfold probExpect
        congr 1
        refine Finset.sum_congr rfl fun y _ => congrArg _ (ih y).2

/-- Outcome state `A_y = p_y⁻¹ (ρ^{1/2})^{⊗ K} E_y (ρ^{1/2})^{⊗ K}` for a `K`-copy POVM effect
    `E` with positive probability `p = Tr(E ρ^{⊗ K}) > 0` (`app_causal_lb.tex` L35). -/
def outcomeStateK {d : Type*} [Fintype d] [DecidableEq d] {K : ℕ}
    (ρ : MState d) (E : HermitianMat (Fin K → d) ℂ) (hE : 0 ≤ E)
    (hp : 0 < ⟪E, (ρ ⊗ᴹ^ K).M⟫) : MState (Fin K → d) :=
  let S : Matrix (Fin K → d) (Fin K → d) ℂ := Matrix.piProd (fun _ : Fin K => ρ.M.sqrt.mat)
  let p : ℝ := ⟪E, (ρ ⊗ᴹ^ K).M⟫
  have hSH : Sᴴ = S := by
    rw [piProd_conjTranspose]
    exact congrArg Matrix.piProd (funext fun _ => ρ.M.sqrt.H)
  have hSsq : S * S = (ρ ⊗ᴹ^ K).m := by
    rw [piProd_mul (d := fun _ : Fin K => d), npow_m_eq_piProd]
    exact congrArg Matrix.piProd (funext fun _ => HermitianMat.sqrt_sq ρ.nonneg)
  have hSES_psd : (S * E.mat * S).PosSemidef := by
    have hEpsd : E.mat.PosSemidef := HermitianMat.zero_le_iff.mp hE
    simpa [hSH] using hEpsd.conjTranspose_mul_mul_same S
  have hmat_psd : (((p⁻¹ : ℝ) : ℂ) • (S * E.mat * S)).PosSemidef := by
    have hp_inv : (0 : ℂ) ≤ ((p⁻¹ : ℝ) : ℂ) := by exact_mod_cast (inv_pos.mpr hp).le
    exact hSES_psd.smul hp_inv
  let Hmat : HermitianMat (Fin K → d) ℂ :=
    mkHerm (((p⁻¹ : ℝ) : ℂ) • (S * E.mat * S)) hmat_psd.isHermitian
  { M := Hmat
    nonneg := HermitianMat.zero_le_iff.mpr hmat_psd
    tr := by
      rw [HermitianMat.trace_eq_re_trace]
      change Complex.re (((p⁻¹ : ℝ) : ℂ) • (S * E.mat * S)).trace = 1
      rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (S * E.mat) S,
        ← Matrix.mul_assoc, hSsq, Matrix.trace_mul_comm]
      have htrE : (E.mat * (ρ ⊗ᴹ^ K).m).trace = (p : ℂ) :=
        (HermitianMat.inner_eq_trace_rc E (ρ ⊗ᴹ^ K).M).symm
      rw [htrE, ← Complex.ofReal_mul, inv_mul_cancel₀ hp.ne', Complex.ofReal_one, Complex.one_re] }

/-- Exact likelihood ratio identity (`app_causal_lb.tex` L37):
    for positive-definite `ρ` and any `β : MState d`,
    `Tr(E β^{⊗ K}) / Tr(E ρ^{⊗ K}) = Tr(A_y (ρ^{-1/2} β ρ^{-1/2})^{⊗ K})`. -/
lemma outcomeStateK_likelihood_ratio {d : Type*} [Fintype d] [DecidableEq d] {K : ℕ}
    (ρ β : MState d) (hρ : ρ.m.PosDef)
    (E : HermitianMat (Fin K → d) ℂ) (hE : 0 ≤ E)
    (hp : 0 < ⟪E, (ρ ⊗ᴹ^ K).M⟫) :
    let R : Matrix d d ℂ := (ρ.M⁻¹).sqrt.mat * β.m * (ρ.M⁻¹).sqrt.mat
    ⟪E, (β ⊗ᴹ^ K).M⟫ / ⟪E, (ρ ⊗ᴹ^ K).M⟫ =
      Complex.re ((outcomeStateK ρ E hE hp).m * Matrix.piProd (fun _ : Fin K => R)).trace := by
  intro R
  let S : Matrix (Fin K → d) (Fin K → d) ℂ := Matrix.piProd (fun _ : Fin K => ρ.M.sqrt.mat)
  let Sinv : Matrix (Fin K → d) (Fin K → d) ℂ := Matrix.piProd (fun _ : Fin K => (ρ.M⁻¹).sqrt.mat)
  have h1 := sqrt_inv_mul_sqrt_eq_one hρ
  have hSSinv : S * Sinv = 1 := by
    rw [piProd_mul (d := fun _ : Fin K => d)]
    exact (congrArg Matrix.piProd (funext fun _ => h1.2)).trans piProd_one
  have hSinvS : Sinv * S = 1 := by
    rw [piProd_mul (d := fun _ : Fin K => d)]
    exact (congrArg Matrix.piProd (funext fun _ => h1.1)).trans piProd_one
  have hpiR : Matrix.piProd (fun _ : Fin K => R) = Sinv * (β ⊗ᴹ^ K).m * Sinv := by
    rw [npow_m_eq_piProd, piProd_mul (d := fun _ : Fin K => d), piProd_mul (d := fun _ : Fin K => d)]
  set p := ⟪E, (ρ ⊗ᴹ^ K).M⟫
  have htr : ((outcomeStateK ρ E hE hp).m * Matrix.piProd (fun _ : Fin K => R)).trace =
      ((p⁻¹ : ℝ) : ℂ) * (E.mat * (β ⊗ᴹ^ K).m).trace := by
    change (((p⁻¹ : ℝ) : ℂ) • (S * E.mat * S) * Matrix.piProd (fun _ : Fin K => R)).trace = _
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hpiR]
    congr 1
    calc (S * E.mat * S * (Sinv * (β ⊗ᴹ^ K).m * Sinv)).trace
        = (S * E.mat * (S * Sinv) * (β ⊗ᴹ^ K).m * Sinv).trace := by simp [Matrix.mul_assoc]
      _ = (S * E.mat * (β ⊗ᴹ^ K).m * Sinv).trace := by rw [hSSinv, Matrix.mul_one]
      _ = (Sinv * (S * E.mat * (β ⊗ᴹ^ K).m)).trace := Matrix.trace_mul_comm _ _
      _ = ((Sinv * S) * E.mat * (β ⊗ᴹ^ K).m).trace := by simp [Matrix.mul_assoc]
      _ = (E.mat * (β ⊗ᴹ^ K).m).trace := by rw [hSinvS, Matrix.one_mul]
  rw [htr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [show Complex.re (E.mat * (β ⊗ᴹ^ K).m).trace = ⟪E, (β ⊗ᴹ^ K).M⟫ from
    (HermitianMat.inner_eq_re_trace E (β ⊗ᴹ^ K).M).symm]
  rw [div_eq_inv_mul]

/-- The `j`-th single-copy marginal state of a `K`-copy state `A : MState (Fin K → d)`. -/
def marginalStateK {d : Type*} [Fintype d] [DecidableEq d] {K : ℕ}
    (A : MState (Fin K → d)) (j : Fin K) : MState d :=
  let e : (Fin K → d) ≃ (d × ({k : Fin K // k ≠ j} → d)) :=
    { toFun := fun x => (x j, fun k => x k.1)
      invFun := fun p k => if hk : k = j then p.1 else p.2 ⟨k, hk⟩
      left_inv := fun x => by funext k; by_cases hk : k = j <;> simp [hk]
      right_inv := fun ⟨a, f⟩ => by
        refine Prod.ext (by simp) ?_
        funext k; simp [k.2] }
  (A.relabel e.symm).traceRight

/-- Single-site operator embedded at register `j : Fin K`: `H^{(j)} = I ⊗ ⋯ ⊗ H ⊗ ⋯ ⊗ I`. -/
def siteOpK {d : Type*} [Fintype d] [DecidableEq d] {K : ℕ}
    (H : Matrix d d ℂ) (j : Fin K) : Matrix (Fin K → d) (Fin K → d) ℂ :=
  Matrix.piProd (fun k : Fin K => if k = j then H else 1)

lemma exp_val_marginalStateK {d : Type*} [Fintype d] [DecidableEq d] {K : ℕ}
    (A : MState (Fin K → d)) (H : HermitianMat d ℂ) (j : Fin K) :
    (marginalStateK A j).exp_val H =
      Complex.re (A.m * siteOpK H.mat j).trace := by
  let e : (Fin K → d) ≃ (d × ({k : Fin K // k ≠ j} → d)) :=
    { toFun := fun x => (x j, fun k => x k.1)
      invFun := fun p k => if hk : k = j then p.1 else p.2 ⟨k, hk⟩
      left_inv := fun x => by funext k; by_cases hk : k = j <;> simp [hk]
      right_inv := fun ⟨a, f⟩ => by
        refine Prod.ext (by simp) ?_
        funext k; simp [k.2] }
  change Complex.re ((marginalStateK A j).m * H.mat).trace = _
  congr 1
  have htrL : ((marginalStateK A j).m * H.mat).trace =
      ∑ a : d, ∑ b : d, ∑ f : {k : Fin K // k ≠ j} → d,
        A.m (e.symm (a, f)) (e.symm (b, f)) * H.mat b a := by
    change ∑ a : d, ∑ b : d,
        (∑ f : {k : Fin K // k ≠ j} → d, A.m (e.symm (a, f)) (e.symm (b, f))) * H.mat b a = _
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_mul _ _ _
  rw [htrL]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hinner : ∀ f : {k : Fin K // k ≠ j} → d,
      ∑ y : Fin K → d, A.m (e.symm (a, f)) y * siteOpK H.mat j y (e.symm (a, f)) =
      ∑ b : d, A.m (e.symm (a, f)) (e.symm (b, f)) * H.mat b a := by
    intro f
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hsite : ∀ g : {k : Fin K // k ≠ j} → d,
        siteOpK H.mat j (e.symm (b, g)) (e.symm (a, f)) =
          if g = f then H.mat b a else 0 := by
      intro g
      simp only [siteOpK, Matrix.piProd, Matrix.of_apply]
      by_cases hgf : g = f
      · subst hgf
        rw [ite_eq_left_iff.mpr fun h => (h rfl).elim]
        rw [Finset.prod_eq_single j]
        · simp [e]
        · intro k _ hkj
          simp [hkj, e, Matrix.one_apply]
        · simp
      · rw [ite_eq_right_iff.mpr fun h => (hgf h).elim]
        have hex : ∃ k : {k : Fin K // k ≠ j}, g k ≠ f k := by
          by_contra hall; push Not at hall; exact hgf (funext hall)
        rcases hex with ⟨⟨k, hkj⟩, hne⟩
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        simp [hkj, e, hne]
    simp_rw [hsite]
    rw [Finset.sum_eq_single f]
    · simp
    · intro g _ hgf; simp [hgf]
    · simp
  simp_rw [hinner]
  exact Finset.sum_comm

/-- Genuine single-copy Pauli projective measurement `{(I + P)/2, (I - P)/2}`. -/
def pauliPOVM {n : ℕ} (P : PauliString n) : POVM (Fin 2) (QubitVec n) where
  mats i :=
    let s : ℝ := if i = 0 then 1 else -1
    (1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) + s • pauliHerm P)
  nonneg i := by
    rw [HermitianMat.zero_le_iff]
    set s : ℝ := if i = 0 then 1 else -1
    have hs2 : (s : ℂ) ^ 2 = 1 := by fin_cases i <;> norm_num [s]
    let A : Matrix (QubitVec n) (QubitVec n) ℂ :=
      ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) + (s : ℂ) • pauliMat P)
    have hAH : Aᴴ = A := by
      simp only [A, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
      congr 1; congr 1; congr 1
      exact pauliMat_hermitian P
    have hAsq : Aᴴ * A = ((1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) + s • pauliHerm P)).mat := by
      rw [hAH]
      simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add,
        Matrix.one_mul, Matrix.mul_one, pauliMat_sq_one]
      ext x y
      simp only [Matrix.smul_apply, Matrix.add_apply, HermitianMat.mat_smul, HermitianMat.mat_add,
        HermitianMat.mat_one, pauliHerm_mat, Complex.real_smul, smul_eq_mul]
      push_cast
      linear_combination ((1 / 4 : ℂ) * (1 : Matrix (QubitVec n) (QubitVec n) ℂ) x y) * hs2
    rw [← hAsq]
    exact Matrix.posSemidef_conjTranspose_mul_self A
  normalized := by
    apply HermitianMat.ext
    ext x y
    rw [HermitianMat.mat_finset_sum]
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      Matrix.add_apply, HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_one,
      Matrix.smul_apply, Complex.real_smul]
    push_cast; ring

lemma pauliPOVM_expect {n : ℕ} (P : PauliString n) (ρ : MState (QubitVec n)) :
    probExpect ((pauliPOVM P).measure ρ) (fun i : Fin 2 => if i = 0 then (1 : ℝ) else -1) =
      ρ.exp_val (pauliHerm P) := by
  simp only [probExpect, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
    OfNat.ofNat_ne_one, mul_one, mul_neg]
  change ⟪(pauliPOVM P).mats 0, ρ.M⟫ + -⟪(pauliPOVM P).mats 1, ρ.M⟫ = ⟪ρ.M, pauliHerm P⟫
  rw [real_inner_comm ρ.M ((pauliPOVM P).mats 0), real_inner_comm ρ.M ((pauliPOVM P).mats 1)]
  simp only [pauliPOVM, Fin.isValue, ↓reduceIte, one_smul, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
    neg_smul, inner_smul_right, inner_add_right, inner_neg_right]
  have h1 : ⟪ρ.M, (1 : HermitianMat (QubitVec n) ℂ)⟫ = 1 := by
    simp
  rw [h1]; ring

/-- Computational-basis projective POVM `{|x⟩⟨x|}` on `d`. -/
def compBasisPOVM (d : Type*) [Fintype d] [DecidableEq d] : POVM d d where
  mats x := mkHerm (Matrix.single x x (1 : ℂ))
    ((Matrix.PosSemidef.stdBasisMatrix_iff_eq x x (zero_lt_one' ℂ)).mpr rfl).isHermitian
  nonneg x := HermitianMat.zero_le_iff.mpr
    ((Matrix.PosSemidef.stdBasisMatrix_iff_eq x x (zero_lt_one' ℂ)).mpr rfl)
  normalized := by
    apply HermitianMat.ext
    ext i j
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    simp only [Matrix.sum_apply, Matrix.one_apply]
    change ∑ x : d, Matrix.single x x (1 : ℂ) i j = if i = j then 1 else 0
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr fun h => (h rfl).elim]
      rw [Finset.sum_eq_single i]
      · simp [Matrix.single]
      · intro x _ hxi; simp [Matrix.single, hxi]
      · simp
    · rw [ite_eq_right_iff.mpr fun h => (hij h).elim]
      refine Finset.sum_eq_zero fun x _ => ?_
      simp only [Matrix.single, Matrix.of_apply]
      by_cases hxi : x = i
      · subst hxi; simp [hij]
      · simp [hxi]

/-- Single-qubit Bell ket `|Φ_{a,b}⟩ = (1/√2) ∑_x (-1)^{a x} |x, x ⊕ b⟩` on `Fin 2 → Qubit`. -/
def bellKet1Vec (ab : Qubit × Qubit) (u : Fin 2 → Qubit) : ℂ :=
  if u 0 + ab.2 = u 1 then
    ((Real.sqrt 2)⁻¹ : ℂ) * (if ab.1 = 1 ∧ u 0 = 1 then (-1 : ℂ) else 1)
  else 0

/-- Single-qubit Bell projector `|Φ_{a,b}⟩⟨Φ_{a,b}|` on `Fin 2 → Qubit`. -/
def bellProj1 (ab : Qubit × Qubit) : Matrix (Fin 2 → Qubit) (Fin 2 → Qubit) ℂ :=
  Matrix.vecMulVec (bellKet1Vec ab) (star (bellKet1Vec ab))

/-- Bell eigenvalue sign of `p ⊗ p` on `|Φ_{a,b}⟩`:
    `I ↦ +1`, `X ↦ (-1)^a`, `Z ↦ (-1)^b`, `Y ↦ -(-1)^{a+b}`. -/
def bellSign1 (p : Pauli1) (ab : Qubit × Qubit) : ℝ :=
  match p with
  | .I => 1
  | .X => if ab.1 = 0 then 1 else -1
  | .Z => if ab.2 = 0 then 1 else -1
  | .Y => -(if ab.1 = 0 then (1 : ℝ) else -1) * (if ab.2 = 0 then 1 else -1)

lemma bellSign1_abs (p : Pauli1) (ab : Qubit × Qubit) : |bellSign1 p ab| = 1 := by
  cases p <;> rcases ab with ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;> norm_num [bellSign1]

lemma bellProj1_posSemidef (ab : Qubit × Qubit) : (bellProj1 ab).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext u v
    simp [bellProj1, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · intro x
    have hval : star x ⬝ᵥ (bellProj1 ab *ᵥ x) =
        star (star (bellKet1Vec ab) ⬝ᵥ x) * (star (bellKet1Vec ab) ⬝ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, bellProj1, Matrix.vecMulVec_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hval, Complex.star_def, Complex.conj_mul']
    exact_mod_cast (sq_nonneg (‖star (bellKet1Vec ab) ⬝ᵥ x‖ : ℝ))

private lemma inv_sqrt_two_sq_eq_half :
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hreal : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, hsq]; norm_num
  rw [hreal]; norm_num

lemma bellProj1_sum_eq_one :
    ∑ ab : Qubit × Qubit, bellProj1 ab = 1 := by
  have hstar : star ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  ext u v
  have hu : u = ![u 0, u 1] := funext fun i => by fin_cases i <;> rfl
  have hv : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
  rw [hu, hv]
  generalize u 0 = a0
  generalize u 1 = a1
  generalize v 0 = b0
  generalize v 1 = b1
  simp only [Matrix.sum_apply, bellProj1, Matrix.vecMulVec_apply, Pi.star_apply, bellKet1Vec,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]
  fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    simp [hstar, inv_sqrt_two_sq_eq_half] <;> ring

lemma bellProj1_pauli_spectral (p : Pauli1) :
    ∑ ab : Qubit × Qubit, (bellSign1 p ab : ℂ) • bellProj1 ab =
      Matrix.piProd (fun _ : Fin 2 => pauli1Mat p) := by
  have hstar : star ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  ext u v
  have hu : u = ![u 0, u 1] := funext fun i => by fin_cases i <;> rfl
  have hv : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
  rw [hu, hv]
  generalize u 0 = a0
  generalize u 1 = a1
  generalize v 0 = b0
  generalize v 1 = b1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, bellProj1, Matrix.vecMulVec_apply,
    Pi.star_apply, bellKet1Vec, Matrix.piProd, Matrix.of_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.prod_univ_two]
  cases p <;> fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    simp [bellSign1, pauli1Mat, Matrix.one_apply, Qubit.X, Qubit.Y, Qubit.Z,
      hstar, inv_sqrt_two_sq_eq_half] <;>
    ring

/-- Genuine `n`-qubit two-copy Bell measurement POVM on `Fin 2 → QubitVec n`, indexed by
    `Fin n → Qubit × Qubit`. -/
def bellPOVM (n : ℕ) : POVM (Fin n → Qubit × Qubit) (Fin 2 → QubitVec n) :=
  let e : (Fin 2 → QubitVec n) ≃ (Fin n → Fin 2 → Qubit) :=
    { toFun := fun f r c => f c r
      invFun := fun g c r => g r c
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let rawPOVM : POVM (Fin n → Qubit × Qubit) (Fin n → Fin 2 → Qubit) :=
    { mats := fun z => mkHerm (Matrix.piProd (fun r => bellProj1 (z r)))
        (Matrix.PosSemidef.piProd (fun r => bellProj1_posSemidef (z r))).isHermitian
      nonneg := fun z => HermitianMat.zero_le_iff.mpr
        (Matrix.PosSemidef.piProd (fun r => bellProj1_posSemidef (z r)))
      normalized := by
        apply HermitianMat.ext
        rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
        ext x y
        simp only [Matrix.sum_apply]
        change ∑ z : Fin n → Qubit × Qubit, ∏ r : Fin n, bellProj1 (z r) (x r) (y r) = _
        rw [← Fintype.prod_sum (fun r ab => bellProj1 ab (x r) (y r))]
        have hsite : ∀ r : Fin n,
            ∑ ab : Qubit × Qubit, bellProj1 ab (x r) (y r) =
              (1 : Matrix (Fin 2 → Qubit) (Fin 2 → Qubit) ℂ) (x r) (y r) := by
          intro r
          simpa [Matrix.sum_apply] using congrFun₂ bellProj1_sum_eq_one (x r) (y r)
        simp_rw [hsite]
        simpa [Matrix.piProd] using congrFun₂ (piProd_one (ι := Fin n) (d := fun _ => Fin 2 → Qubit)) x y }
  povmReindex rawPOVM e

/-- `±1`-valued Bell payoff for an `n`-qubit Pauli string `P` on Bell outcome `z`. -/
def bellPayoff {n : ℕ} (P : PauliString n) (z : Fin n → Qubit × Qubit) : ℝ :=
  ∏ r : Fin n, bellSign1 (P r) (z r)

lemma bellPayoff_bounds {n : ℕ} (P : PauliString n) (z : Fin n → Qubit × Qubit) :
    -1 ≤ bellPayoff P z ∧ bellPayoff P z ≤ 1 := by
  have habs : |bellPayoff P z| = 1 := by
    unfold bellPayoff
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun r _ => bellSign1_abs (P r) (z r)
  exact abs_le.mp habs.le

/-- Fundamental Bell expectation identity for ANY two `n`-qubit states `ρ, σ`:
    `E_{z ~ bellPOVM(ρ ⊗ σ)}[bellPayoff P z] = Tr(ρ P) * Tr(σ P)`. -/
theorem bellPOVM_expect_prod {n : ℕ} (P : PauliString n) (ρ σ : MState (QubitVec n)) :
    let e2 : (QubitVec n × QubitVec n) ≃ (Fin 2 → QubitVec n) :=
      { toFun := fun p c => if c = 0 then p.1 else p.2
        invFun := fun f => (f 0, f 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => funext fun c => by fin_cases c <;> rfl }
    probExpect ((povmReindex (bellPOVM n) e2).measure (ρ ⊗ᴹ σ)) (bellPayoff P) =
      ρ.exp_val (pauliHerm P) * σ.exp_val (pauliHerm P) := by
  intro e2
  -- First compute `∑ z, bellPayoff P z • (povmReindex (bellPOVM n) e2).mats z = pauliMat P ⊗ₖ pauliMat P`.
  have hsum_op :
      ∑ z : Fin n → Qubit × Qubit, (bellPayoff P z : ℂ) • ((povmReindex (bellPOVM n) e2).mats z).mat =
        pauliMat P ⊗ₖ pauliMat P := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, povmReindex, bellPOVM,
      HermitianMat.mat_reindex, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.kroneckerMap_apply, pauliMat_apply, bellPayoff, Complex.ofReal_prod]
    change ∑ z : Fin n → Qubit × Qubit,
        (∏ r : Fin n, (bellSign1 (P r) (z r) : ℂ)) *
        (∏ r : Fin n, bellProj1 (z r) (fun c => if c = 0 then x₁ r else x₂ r)
          (fun c => if c = 0 then y₁ r else y₂ r)) = _
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun r ab =>
      (bellSign1 (P r) ab : ℂ) * bellProj1 ab (fun c => if c = 0 then x₁ r else x₂ r)
        (fun c => if c = 0 then y₁ r else y₂ r))]
    refine Finset.prod_congr rfl fun r _ => ?_
    have h1 := congrFun₂ (bellProj1_pauli_spectral (P r))
      (fun c => if c = 0 then x₁ r else x₂ r)
      (fun c => if c = 0 then y₁ r else y₂ r)
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.piProd, Fin.prod_univ_two] using h1
  unfold probExpect
  have hprob : ∀ z, ((povmReindex (bellPOVM n) e2).measure (ρ ⊗ᴹ σ) z : ℝ) * bellPayoff P z =
      Complex.re (((bellPayoff P z : ℂ) • ((povmReindex (bellPOVM n) e2).mats z).mat * (ρ ⊗ᴹ σ).m).trace) := by
    intro z
    change ⟪(povmReindex (bellPOVM n) e2).mats z, (ρ ⊗ᴹ σ).M⟫ * bellPayoff P z = _
    rw [HermitianMat.inner_eq_re_trace, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
    rfl
  simp_rw [hprob, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hsum_op]
  change Complex.re ((pauliMat P ⊗ₖ pauliMat P * (ρ.m ⊗ₖ σ.m)).trace) = _
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  have htr_re : ∀ (τ : MState (QubitVec n)),
      (pauliMat P * τ.m).trace = (τ.exp_val (pauliHerm P) : ℂ) := by
    intro τ
    have hc := HermitianMat.inner_eq_trace_rc (pauliHerm P) τ.M
    rw [real_inner_comm] at hc
    exact hc.symm
  rw [htr_re ρ, htr_re σ, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Specialization of `bellPOVM_expect_prod` to two identical copies `ρ ⊗ᴹ^ 2`:
    `E_{z ~ bellPOVM(ρ^{⊗ 2})}[bellPayoff P z] = (Tr(ρ P))^2`. -/
theorem bellPOVM_expect_two_copies {n : ℕ} (P : PauliString n) (ρ : MState (QubitVec n)) :
    probExpect ((bellPOVM n).measure (ρ ⊗ᴹ^ 2)) (bellPayoff P) =
      (ρ.exp_val (pauliHerm P)) ^ 2 := by
  let e2 : (QubitVec n × QubitVec n) ≃ (Fin 2 → QubitVec n) :=
    { toFun := fun p c => if c = 0 then p.1 else p.2
      invFun := fun f => (f 0, f 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => funext fun c => by fin_cases c <;> rfl }
  have hrel : (ρ ⊗ᴹ ρ).relabel e2.symm = ρ ⊗ᴹ^ 2 := by
    apply MState.ext_m
    ext x y
    change ρ.m (x 0) (y 0) * ρ.m (x 1) (y 1) = ∏ c : Fin 2, ρ.m (x c) (y c)
    rw [Fin.prod_univ_two]
  have hmeas : (povmReindex (bellPOVM n) e2).measure (ρ ⊗ᴹ ρ) = (bellPOVM n).measure (ρ ⊗ᴹ^ 2) := by
    rw [povmReindex_measure, hrel]
  rw [← hmeas, bellPOVM_expect_prod, sq]

/-- Post-process the classical output of an `AdaptiveBatchProtocol` (target `Out₂` need not be finite). -/
def protocolMapOut {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (f : Out₁ → Out₂) : AdaptiveBatchProtocol d Out₁ B → AdaptiveBatchProtocol d Out₂ B
  | .halt o => .halt (f o)
  | .step k hk m hm Λ next => .step k hk m hm Λ (fun y => protocolMapOut f (next y))

lemma protocolMapOut_event_and_copies {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (f : Out₁ → Out₂) (P : AdaptiveBatchProtocol d Out₁ B) (ρ : MState d)
    (E : Out₂ → Prop) [DecidablePred E] :
    protocolEventProb (protocolMapOut f P) ρ E =
      protocolEventProb P ρ (fun o => E (f o)) ∧
    (protocolMapOut f P).expectedCopies ρ = P.expectedCopies ρ := by
  induction P with
  | halt o =>
      exact ⟨by simp [protocolMapOut, protocolEventProb_halt], by
        simp [protocolMapOut, AdaptiveBatchProtocol.expectedCopies,
          AdaptiveBatchProtocol.expectedCopiesSupply_halt]⟩
  | step k hk m hm Λ next ih =>
      constructor
      · simp only [protocolMapOut, protocolEventProb_step]
        unfold probExpect
        refine Finset.sum_congr rfl fun y _ => congrArg _ (ih y).1
      · simp only [protocolMapOut, AdaptiveBatchProtocol.expectedCopies,
          AdaptiveBatchProtocol.expectedCopiesSupply_step, AdaptiveBatchProtocol.iidSupply]
        congr 1
        unfold probExpect
        refine Finset.sum_congr rfl fun y _ => congrArg _ (ih y).2

lemma protocolMapOut_law_and_copies {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d]
    [Fintype Out₁] [DecidableEq Out₁] [Fintype Out₂] [DecidableEq Out₂] {B : ℕ}
    (f : Out₁ → Out₂) (P : AdaptiveBatchProtocol d Out₁ B) (ρ : MState d) :
    (protocolMapOut f P).protocolLaw ρ = probMap f (P.protocolLaw ρ) ∧
    (protocolMapOut f P).expectedCopies ρ = P.expectedCopies ρ := by
  induction P with
  | halt o =>
      constructor
      · ext o₂
        simp only [protocolMapOut, AdaptiveBatchProtocol.protocolLaw, outputLaw_halt,
          probMap_apply]
        rw [Finset.sum_filter]
        rw [Finset.sum_eq_single o]
        · by_cases h : f o = o₂ <;> simp [h]
        · intro x _ hxo; simp [Ne.symm hxo]
        · intro h; simp at h
      · simp [protocolMapOut, AdaptiveBatchProtocol.expectedCopies,
          AdaptiveBatchProtocol.expectedCopiesSupply_halt]
  | step k hk m hm Λ next ih =>
      constructor
      · ext o₂
        simp only [protocolMapOut, AdaptiveBatchProtocol.protocolLaw, outputLaw_step,
          AdaptiveBatchProtocol.iidSupply]
        have hstep : ∀ y : Fin m,
            ((protocolMapOut f (next y)).outputLaw (AdaptiveBatchProtocol.iidSupply ρ) o₂ : ℝ) =
            (probMap f ((next y).outputLaw (AdaptiveBatchProtocol.iidSupply ρ)) o₂ : ℝ) := by
          intro y; exact congrArg (fun p => (p o₂ : ℝ)) (ih y).1
        simp_rw [hstep, probMap_apply, probExpect, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun o₁ _ => ?_
        rw [outputLaw_step]
        rfl
      · simp only [protocolMapOut, AdaptiveBatchProtocol.expectedCopies,
          AdaptiveBatchProtocol.expectedCopiesSupply_step, AdaptiveBatchProtocol.iidSupply]
        congr 1
        unfold probExpect
        refine Finset.sum_congr rfl fun y _ => ?_
        exact congrArg _ (ih y).2

lemma protocolEventProb_eq_protocolLaw {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (ρ : MState d)
    (E : Out → Prop) [DecidablePred E] :
    protocolEventProb P ρ E = probEvent (P.protocolLaw ρ) E := by
  simp only [protocolEventProb, AdaptiveBatchProtocol.protocolLaw, AdaptiveBatchProtocol.outputLaw,
    probEvent_eq_expect, probExpect_map]

/-- Sequential adaptive composition of two protocols, retaining both classical outputs `(o₁, o₂)`. -/
def protocolBindPair {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d]
    [Fintype Out₁] [DecidableEq Out₁] [Fintype Out₂] [DecidableEq Out₂] {B : ℕ}
    (P₁ : AdaptiveBatchProtocol d Out₁ B)
    (P₂ : Out₁ → AdaptiveBatchProtocol d Out₂ B) :
    AdaptiveBatchProtocol d (Out₁ × Out₂) B :=
  match P₁ with
  | .halt o₁ => protocolMapOut (fun o₂ => (o₁, o₂)) (P₂ o₁)
  | .step k hk m hm Λ next =>
      .step k hk m hm Λ (fun y => protocolBindPair (next y) P₂)

lemma protocolBindPair_law_and_copies {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d]
    [Fintype Out₁] [DecidableEq Out₁] [Fintype Out₂] [DecidableEq Out₂] {B : ℕ}
    (P₁ : AdaptiveBatchProtocol d Out₁ B)
    (P₂ : Out₁ → AdaptiveBatchProtocol d Out₂ B) (ρ : MState d) :
    (protocolBindPair P₁ P₂).protocolLaw ρ =
      probBind (P₁.protocolLaw ρ) (fun o₁ => (P₂ o₁).protocolLaw ρ) ∧
    (protocolBindPair P₁ P₂).expectedCopies ρ =
      P₁.expectedCopies ρ + probExpect (P₁.protocolLaw ρ) (fun o₁ => (P₂ o₁).expectedCopies ρ) := by
  induction P₁ with
  | halt o₁ =>
      have hm := protocolMapOut_law_and_copies (fun o₂ => (o₁, o₂)) (P₂ o₁) ρ
      constructor
      · ext ⟨a, b⟩
        rw [protocolBindPair, hm.1, probMap_apply, probBind_apply]
        change _ = (AdaptiveBatchProtocol.outputLaw (.halt o₁) _ a : ℝ) * _
        rw [outputLaw_halt]
        by_cases h : o₁ = a
        · subst h
          simp only [↓reduceIte, one_mul]
          rw [Finset.sum_filter, Finset.sum_eq_single b]
          · simp
          · intro x _ hxb; simp [hxb]
          · simp
        · simp only [h, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hx
          exact False.elim (h hx.1)
      · rw [protocolBindPair, hm.2]
        simp only [AdaptiveBatchProtocol.expectedCopies,
          AdaptiveBatchProtocol.expectedCopiesSupply_halt, zero_add, probExpect]
        symm
        rw [Finset.sum_eq_single o₁]
        · change (AdaptiveBatchProtocol.outputLaw (.halt o₁) _ o₁ : ℝ) * _ = _
          rw [outputLaw_halt]; simp
        · intro x _ hxo
          change (AdaptiveBatchProtocol.outputLaw (.halt o₁) _ x : ℝ) * _ = 0
          rw [outputLaw_halt, ite_eq_right_iff.mpr fun h => (hxo h.symm).elim, zero_mul]
        · simp
  | step k hk m hm Λ next ih =>
      constructor
      · ext ⟨a, b⟩
        simp only [protocolBindPair, AdaptiveBatchProtocol.protocolLaw, outputLaw_step,
          AdaptiveBatchProtocol.iidSupply, probBind_apply]
        have hstep : ∀ y : Fin m,
            ((protocolBindPair (next y) P₂).outputLaw (AdaptiveBatchProtocol.iidSupply ρ) (a, b) : ℝ) =
            ((next y).outputLaw (AdaptiveBatchProtocol.iidSupply ρ) a : ℝ) *
              ((P₂ a).outputLaw (AdaptiveBatchProtocol.iidSupply ρ) b : ℝ) := by
          intro y
          have := congrArg (fun p => (p (a, b) : ℝ)) (ih y).1
          exact this
        unfold probExpect
        simp_rw [hstep]
        have hmul : ∀ x : Fin m,
            (Λ.measure (ρ ⊗ᴹ^ k) x : ℝ) *
              (((next x).outputLaw (AdaptiveBatchProtocol.iidSupply ρ) a : ℝ) *
                ((P₂ a).outputLaw (AdaptiveBatchProtocol.iidSupply ρ) b : ℝ)) =
            ((Λ.measure (ρ ⊗ᴹ^ k) x : ℝ) *
              ((next x).outputLaw (AdaptiveBatchProtocol.iidSupply ρ) a : ℝ)) *
                ((P₂ a).outputLaw (AdaptiveBatchProtocol.iidSupply ρ) b : ℝ) := fun _ => by ring
        simp_rw [hmul, ← Finset.sum_mul]
      · simp only [protocolBindPair, AdaptiveBatchProtocol.expectedCopies,
          AdaptiveBatchProtocol.expectedCopiesSupply_step, AdaptiveBatchProtocol.iidSupply]
        have hstep : ∀ y : Fin m,
            (protocolBindPair (next y) P₂).expectedCopiesSupply (AdaptiveBatchProtocol.iidSupply ρ) =
            (next y).expectedCopiesSupply (AdaptiveBatchProtocol.iidSupply ρ) +
              probExpect ((next y).protocolLaw ρ) (fun o₁ => (P₂ o₁).expectedCopies ρ) :=
          fun y => (ih y).2
        simp_rw [hstep, probExpect_add]
        have hlaw : probExpect ((AdaptiveBatchProtocol.step k hk m hm Λ next).protocolLaw ρ)
              (fun o₁ => (P₂ o₁).expectedCopiesSupply (AdaptiveBatchProtocol.iidSupply ρ)) =
            probExpect (Λ.measure (ρ ⊗ᴹ^ k))
              (fun y => probExpect ((next y).protocolLaw ρ) (fun o₁ => (P₂ o₁).expectedCopies ρ)) := by
          simp only [probExpect, AdaptiveBatchProtocol.protocolLaw, outputLaw_step,
            AdaptiveBatchProtocol.iidSupply, AdaptiveBatchProtocol.expectedCopies,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun o₁ _ => by ring
        rw [hlaw]; ring

/-- Repeat a single `k`-copy POVM `Λ` independently `T` times as a genuine `AdaptiveBatchProtocol`,
    with `protocolLaw = probProdPi` and `expectedCopies = T * k`. -/
def repeatMeasureClean {d : Type} [Fintype d] [DecidableEq d] {B k m : ℕ}
    (hk : k ≤ B) (hm : 0 < m) (Λ : POVM (Fin m) (Fin k → d)) :
    (T : ℕ) → AdaptiveBatchProtocol d (Fin T → Fin m) B
  | 0 => .halt Fin.elim0
  | T + 1 =>
      .step k hk m hm Λ (fun y =>
        protocolMapOut (fun (rest : Fin T → Fin m) => Fin.cons (α := fun _ => Fin m) y rest)
          (repeatMeasureClean hk hm Λ T))

lemma repeatMeasureClean_law_and_copies {d : Type} [Fintype d] [DecidableEq d] {B k m : ℕ}
    (hk : k ≤ B) (hm : 0 < m) (Λ : POVM (Fin m) (Fin k → d)) (T : ℕ) (ρ : MState d) :
    (repeatMeasureClean hk hm Λ T).protocolLaw ρ =
      probProdPi (fun _ : Fin T => Λ.measure (ρ ⊗ᴹ^ k)) ∧
    (repeatMeasureClean hk hm Λ T).expectedCopies ρ = (T : ℝ) * (k : ℝ) := by
  induction T with
  | zero =>
      constructor
      · ext f
        have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
        subst hf
        simp [repeatMeasureClean, AdaptiveBatchProtocol.protocolLaw, outputLaw_halt, probProdPi_apply]
      · simp [repeatMeasureClean, AdaptiveBatchProtocol.expectedCopies,
          AdaptiveBatchProtocol.expectedCopiesSupply_halt]
  | succ T ih =>
      constructor
      · ext f
        simp only [repeatMeasureClean, AdaptiveBatchProtocol.protocolLaw, outputLaw_step,
          AdaptiveBatchProtocol.iidSupply, probProdPi_apply, Fin.prod_univ_succ]
        have hcons : ∀ y : Fin m,
            ((protocolMapOut (fun (rest : Fin T → Fin m) => Fin.cons (α := fun _ => Fin m) y rest)
              (repeatMeasureClean hk hm Λ T)).outputLaw (AdaptiveBatchProtocol.iidSupply ρ) f : ℝ) =
            if y = f 0 then
              (probProdPi (fun _ : Fin T => Λ.measure (ρ ⊗ᴹ^ k)) (Fin.tail f) : ℝ)
            else 0 := by
          intro y
          have hm1 := (protocolMapOut_law_and_copies
            (fun (rest : Fin T → Fin m) => Fin.cons (α := fun _ => Fin m) y rest)
            (repeatMeasureClean hk hm Λ T) ρ).1
          have hm2 := congrArg (fun p => (p f : ℝ)) hm1
          rw [ih.1] at hm2
          change ((protocolMapOut _ _).protocolLaw ρ f : ℝ) = _
          rw [hm2, probMap_apply]
          by_cases hy : y = f 0
          · subst hy
            rw [ite_eq_left_iff.mpr fun h => (h rfl).elim]
            rw [Finset.sum_filter, Finset.sum_eq_single (Fin.tail f)]
            · simp [Fin.cons_self_tail]
            · intro g _ hne
              have hne' : Fin.cons (α := fun _ => Fin m) (f 0) g ≠ f := by
                intro heq
                apply hne
                funext i
                have := congrFun heq i.succ
                simpa [Fin.cons, Fin.tail] using this
              simp [hne']
            · simp
          · rw [ite_eq_right_iff.mpr fun h => (hy h).elim]
            refine Finset.sum_eq_zero fun g hg => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
            have := congrFun hg 0
            simp [Fin.cons] at this
            exact False.elim (hy this)
        simp_rw [hcons, probExpect]
        rw [Finset.sum_eq_single (f 0)]
        · simp [probProdPi_apply, Fin.tail]
        · intro y _ hy; simp [hy]
        · simp
      · simp only [repeatMeasureClean, AdaptiveBatchProtocol.expectedCopies,
          AdaptiveBatchProtocol.expectedCopiesSupply_step, AdaptiveBatchProtocol.iidSupply]
        have hstep : ∀ y : Fin m,
            (protocolMapOut (fun (rest : Fin T → Fin m) => Fin.cons (α := fun _ => Fin m) y rest)
              (repeatMeasureClean hk hm Λ T)).expectedCopiesSupply (AdaptiveBatchProtocol.iidSupply ρ) =
            (T : ℝ) * (k : ℝ) := fun y => by
          have h := (protocolMapOut_law_and_copies
            (fun (rest : Fin T → Fin m) => Fin.cons (α := fun _ => Fin m) y rest)
            (repeatMeasureClean hk hm Λ T) ρ).2
          exact h.trans ih.2
        simp_rw [hstep, probExpect_const]
        push_cast; ring

end QuantumHelpers

/-! ## Section 3: Commuting Total-Copy Lower Bound (`app_batch.tex` L2–25) -/

section CommutingLB

/-- Diagonal Pauli string encoded by the binary bits of `m : ℕ` (`I` for 0, `Z` for 1). -/
def diagPauliOfNat (q : ℕ) (m : ℕ) : PauliString q :=
  fun r => if Nat.testBit m r.val then .Z else .I

/-- Parity character `χ_m(x) ∈ {-1, +1}` of `diagPauliOfNat q m` on computational basis state `x`. -/
def diagPauliChar (q : ℕ) (m : ℕ) (x : QubitVec q) : ℝ :=
  ∏ r : Fin q, if Nat.testBit m r.val then (if x r = 0 then (1 : ℝ) else -1) else 1

lemma diagPauliChar_sq (q m : ℕ) (x : QubitVec q) :
    (diagPauliChar q m x) ^ 2 = 1 := by
  unfold diagPauliChar
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun r _ => ?_
  split_ifs <;> norm_num

lemma pauliMat_diagPauliOfNat (q m : ℕ) (x y : QubitVec q) :
    pauliMat (diagPauliOfNat q m) x y =
      if x = y then (diagPauliChar q m x : ℂ) else 0 := by
  rw [pauliMat_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left_iff.mpr fun h => (h rfl).elim, diagPauliChar, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    unfold diagPauliOfNat
    generalize hxr : x r = b
    split_ifs with hbit hb
    · simp [pauli1Mat, Qubit.Z, hb]
    · fin_cases b
      · exact False.elim (hb rfl)
      · simp [pauli1Mat, Qubit.Z]
    · simp [pauli1Mat]
  · rw [ite_eq_right_iff.mpr fun h => (hxy h).elim]
    have hex : ∃ r : Fin q, x r ≠ y r := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨r, hr⟩
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    unfold diagPauliOfNat
    split_ifs with hbit
    · generalize hxr : x r = bx
      generalize hyr : y r = by_
      rw [hxr, hyr] at hr
      fin_cases bx <;> fin_cases by_ <;> simp_all [pauli1Mat, Qubit.Z]
    · simp [pauli1Mat, hr]

lemma diagPauliOfNat_ne_id {q m : ℕ} (hm0 : 0 < m) (hmlt : m < 2 ^ q) :
    diagPauliOfNat q m ≠ (fun _ => .I) := by
  intro heq
  have hbits : ∀ k : ℕ, Nat.testBit m k = false := by
    intro k
    by_cases hk : k < q
    · have := congrFun heq ⟨k, hk⟩
      simp only [diagPauliOfNat] at this
      cases h : Nat.testBit m k
      · rfl
      · simp [h] at this
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hmlt (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hm0' : m = 0 := Nat.eq_of_testBit_eq fun k => by simp [hbits k]
  omega

lemma diagPauliOfNat_inj {q m₁ m₂ : ℕ} (h1 : m₁ < 2 ^ q) (h2 : m₂ < 2 ^ q)
    (heq : diagPauliOfNat q m₁ = diagPauliOfNat q m₂) : m₁ = m₂ := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < q
  · have h := congrFun heq ⟨k, hk⟩
    simp only [diagPauliOfNat] at h
    cases hb1 : Nat.testBit m₁ k <;> cases hb2 : Nat.testBit m₂ k <;> simp_all
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega)))]

lemma sum_diagPauliChar_eq_zero {q m : ℕ} (hm0 : 0 < m) (hmlt : m < 2 ^ q) :
    ∑ x : QubitVec q, diagPauliChar q m x = 0 := by
  have htr := pauliMat_trace (diagPauliOfNat q m)
  rw [ite_eq_right_iff.mpr fun h => (diagPauliOfNat_ne_id hm0 hmlt h).elim] at htr
  have htr' : (pauliMat (diagPauliOfNat q m)).trace = ((∑ x : QubitVec q, diagPauliChar q m x : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, pauliMat_diagPauliOfNat, ↓reduceIte,
      Complex.ofReal_sum]
  rw [htr'] at htr
  exact Complex.ofReal_eq_zero.mp htr

lemma sum_diagPauliChar_mul {q m₁ m₂ : ℕ} (h1 : m₁ < 2 ^ q) (h2 : m₂ < 2 ^ q) :
    ∑ x : QubitVec q, diagPauliChar q m₁ x * diagPauliChar q m₂ x =
      if m₁ = m₂ then (2 ^ q : ℝ) else 0 := by
  have hprod : ∀ x : QubitVec q,
      diagPauliChar q m₁ x * diagPauliChar q m₂ x = diagPauliChar q (m₁ ^^^ m₂) x := by
    intro x
    simp only [diagPauliChar, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Nat.testBit_xor]
    generalize hxr : x r = b
    cases Nat.testBit m₁ r.val <;> cases Nat.testBit m₂ r.val <;>
      fin_cases b <;> norm_num
  simp_rw [hprod]
  by_cases heq : m₁ = m₂
  · subst heq
    have hxor : m₁ ^^^ m₁ = 0 := Nat.xor_self m₁
    rw [ite_eq_left_iff.mpr fun h => (h rfl).elim, hxor]
    have h1x : ∀ x : QubitVec q, diagPauliChar q 0 x = 1 := fun x => by
      simp [diagPauliChar]
    simp [h1x, Fintype.card_pi, Fintype.card_fin]
  · rw [ite_eq_right_iff.mpr fun h => (heq h).elim]
    have hpos : 0 < m₁ ^^^ m₂ := by
      apply Nat.pos_of_ne_zero
      intro h0
      apply heq
      apply Nat.eq_of_testBit_eq
      intro k
      have hk : Nat.testBit (m₁ ^^^ m₂) k = false := by rw [h0]; simp
      rw [Nat.testBit_xor] at hk
      cases h1k : Nat.testBit m₁ k <;> cases h2k : Nat.testBit m₂ k <;> simp_all
    have hlt : m₁ ^^^ m₂ < 2 ^ q := Nat.xor_lt_two_pow h1 h2
    exact sum_diagPauliChar_eq_zero hpos hlt

/-- **Commuting Total-Copy Lower Bound (`app_batch.tex` L4–21):**
    For `M ≥ 2`, `0 < ε ≤ 1/4`, `0 < δ < 1/2`, and ANY batch size `B : ℕ`, there exist `M`
    distinct nonidentity pairwise-commuting (diagonal) Pauli strings on `q = ⌈log₂(M+1)⌉` qubits
    such that every adaptive batch-`B` protocol estimating all `M` expectations within `ε` with
    probability `≥ 1 - δ` requires expected copies
    `N ≥ (1 / 3888) * ε⁻² * paperLog (M / δ)` on some state in the family. -/
theorem commuting_total_copies_lb (M : ℕ) (hM : 2 ≤ M) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let q := Nat.clog 2 (M + 1)
    ∃ P : Fin M → PauliString q,
      (∀ i, P i ≠ (fun _ => .I)) ∧
      Function.Injective P ∧
      (∀ i j, pauliSymplectic (P i) (P j) = 0) ∧
      ∀ (B : ℕ) (prot : AdaptiveBatchProtocol (QubitVec q) (Fin M → ℝ) B),
        (∀ ρ : MState (QubitVec q),
          1 - δ ≤ @protocolEventProb _ _ _ _ B prot ρ (pauliEstSuccess P ε ρ) (Classical.decPred _)) →
        ∃ ρ : MState (QubitVec q),
          (1 / 3888 : ℝ) * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) ≤ prot.expectedCopies ρ := by
  classical
  intro q
  have hMlt : M + 1 ≤ 2 ^ q := Nat.le_pow_clog (by norm_num) (M + 1)
  let P : Fin M → PauliString q := fun j => diagPauliOfNat q (j.val + 1)
  have hneI : ∀ i : Fin M, P i ≠ (fun _ => .I) := fun i =>
    diagPauliOfNat_ne_id (by omega) (by omega)
  have hinj : Function.Injective P := by
    intro i j hij
    have := diagPauliOfNat_inj (by omega) (by omega) hij
    exact Fin.ext (by omega)
  have hcomm : ∀ i j : Fin M, pauliSymplectic (P i) (P j) = 0 := by
    intro i j
    unfold pauliSymplectic pauli1Symplectic
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [P, diagPauliOfNat]
    split_ifs <;> decide
  refine ⟨P, hneI, hinj, hcomm, ?_⟩
  intro B prot hsucc
  have hcard : (Fintype.card (QubitVec q) : ℝ) = (2 ^ q : ℝ) := by
    simp [Fintype.card_pi, Fintype.card_fin]
  have h2q_pos : (0 : ℝ) < (2 ^ q : ℝ) := by positivity
  let p₀ : ProbDistribution (QubitVec q) := ProbDistribution.mk'
    (fun _ => (2 ^ q : ℝ)⁻¹)
    (fun _ => inv_nonneg.mpr h2q_pos.le)
    (by simp [h2q_pos.ne'])
  let pAlt : Fin M → ProbDistribution (QubitVec q) := fun j => ProbDistribution.mk'
    (fun x => (1 + 3 * ε * diagPauliChar q (j.val + 1) x) / (2 ^ q : ℝ))
    (fun x => by
      apply div_nonneg _ h2q_pos.le
      have hsq := diagPauliChar_sq q (j.val + 1) x
      have hge : -1 ≤ diagPauliChar q (j.val + 1) x := by nlinarith
      nlinarith)
    (by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_diagPauliChar_eq_zero (by omega) (by omega), mul_zero, add_zero]
      simp [h2q_pos.ne'])
  let ρ₀ : MState (QubitVec q) := MState.ofClassical p₀
  let ρAlt : Fin M → MState (QubitVec q) := fun j => MState.ofClassical (pAlt j)
  have hexp_cl : ∀ (p : ProbDistribution (QubitVec q)) (k : Fin M),
      (MState.ofClassical p).exp_val (pauliHerm (P k)) =
        ∑ x : QubitVec q, (p x : ℝ) * diagPauliChar q (k.val + 1) x := by
    intro p k
    change Complex.re ((MState.ofClassical p).m * pauliMat (P k)).trace = _
    have htr : ((MState.ofClassical p).m * pauliMat (P k)).trace =
        ((∑ x : QubitVec q, (p x : ℝ) * diagPauliChar q (k.val + 1) x : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.m, MState.coe_ofClassical,
        HermitianMat.diagonal, pauliMat_diagPauliOfNat, P, Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [hyx]
      · simp
    rw [htr, Complex.ofReal_re]
  have hexp₀ : ∀ k : Fin M, ρ₀.exp_val (pauliHerm (P k)) = 0 := by
    intro k
    rw [hexp_cl]
    change ∑ x : QubitVec q, (2 ^ q : ℝ)⁻¹ * diagPauliChar q (k.val + 1) x = 0
    rw [← Finset.mul_sum, sum_diagPauliChar_eq_zero (by omega) (by omega), mul_zero]
  have hexpAlt : ∀ j k : Fin M, (ρAlt j).exp_val (pauliHerm (P k)) = if j = k then 3 * ε else 0 := by
    intro j k
    rw [hexp_cl]
    have hsum : ∑ x : QubitVec q,
        ((1 + 3 * ε * diagPauliChar q (j.val + 1) x) / (2 ^ q : ℝ)) * diagPauliChar q (k.val + 1) x =
        (2 ^ q : ℝ)⁻¹ * (∑ x : QubitVec q, diagPauliChar q (k.val + 1) x) +
        (3 * ε / (2 ^ q : ℝ)) * ∑ x : QubitVec q,
          diagPauliChar q (j.val + 1) x * diagPauliChar q (k.val + 1) x := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    change ∑ x : QubitVec q,
      ((1 + 3 * ε * diagPauliChar q (j.val + 1) x) / (2 ^ q : ℝ)) * diagPauliChar q (k.val + 1) x = _
    rw [hsum, sum_diagPauliChar_eq_zero (by omega) (by omega), mul_zero, zero_add,
      sum_diagPauliChar_mul (by omega) (by omega)]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      field_simp [h2q_pos.ne']
    · have hne' : j.val ≠ k.val := fun h => hjk (Fin.ext h)
      simp [hjk, hne']
  let law0 := prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ₀)
  let lawAlt : Fin M → ProbDistribution prot.Transcript :=
    fun j => prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρAlt j))
  let E₀ : prot.Transcript → Prop := fun t => pauliEstSuccess P ε ρ₀ (AdaptiveBatchProtocol.transcriptOut t)
  let EAlt : Fin M → prot.Transcript → Prop :=
    fun j t => pauliEstSuccess P ε (ρAlt j) (AdaptiveBatchProtocol.transcriptOut t)
  have hdisj_alt : ∀ j k : Fin M, j ≠ k → ∀ t, ¬ (EAlt j t ∧ EAlt k t) := by
    intro j k hjk t ⟨hj, hk⟩
    have h1 := hj j
    have h2 := hk j
    rw [hexpAlt j j, ite_eq_left_iff.mpr fun h => (h rfl).elim] at h1
    rw [hexpAlt k j, ite_eq_right_iff.mpr fun h => (hjk h.symm).elim] at h2
    rw [abs_le] at h1 h2
    linarith
  have hdisj_zero : ∀ j : Fin M, ∀ t, ¬ (EAlt j t ∧ E₀ t) := by
    intro j t ⟨hj, h0⟩
    have h1 := hj j
    have h2 := h0 j
    rw [hexpAlt j j, ite_eq_left_iff.mpr fun h => (h rfl).elim] at h1
    rw [hexp₀ j] at h2
    rw [abs_le] at h1 h2
    linarith
  have hsum_prob : ∑ j : Fin M, probEvent law0 (EAlt j) ≤ δ := by
    have hle1 : probEvent law0 E₀ + ∑ j : Fin M, probEvent law0 (EAlt j) ≤ 1 := by
      simp only [probEvent_eq_expect]
      have hsum_exp : probExpect law0 (fun t => if E₀ t then (1 : ℝ) else 0) +
          ∑ j : Fin M, probExpect law0 (fun t => if EAlt j t then (1 : ℝ) else 0) =
          probExpect law0
            (fun t => (if E₀ t then (1 : ℝ) else 0) + ∑ j : Fin M, if EAlt j t then (1 : ℝ) else 0) := by
        unfold probExpect
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun j t => (law0 t : ℝ) * if EAlt j t then (1 : ℝ) else 0),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.mul_sum, ← mul_add]
      rw [hsum_exp]
      refine (probExpect_mono law0 fun t => ?_).trans_eq (probExpect_const law0 1)
      by_cases h0 : E₀ t
      · have hall : ∀ j : Fin M, ¬ EAlt j t := fun j hj => hdisj_zero j t ⟨hj, h0⟩
        simp [h0, hall]
      · simp only [h0, ↓reduceIte, zero_add]
        by_cases hex : ∃ j : Fin M, EAlt j t
        · rcases hex with ⟨j, hj⟩
          rw [Finset.sum_eq_single j]
          · simp [hj]
          · intro k _ hkj
            have : ¬ EAlt k t := fun hk => hdisj_alt j k (Ne.symm hkj) t ⟨hj, hk⟩
            simp [this]
          · simp
        · push Not at hex
          simp [hex]
    have h0succ : 1 - δ ≤ probEvent law0 E₀ := by simpa [protocolEventProb, law0, E₀] using hsucc ρ₀
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  obtain ⟨jstar, hjstar⟩ : ∃ j : Fin M, probEvent law0 (EAlt j) ≤ δ / (M : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ _j : Fin M, (δ / (M : ℝ)) < ∑ j : Fin M, probEvent law0 (EAlt j) := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      intro j _; exact hall j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    rw [mul_div_cancel₀ _ hM_pos.ne'] at hlt
    linarith
  have hρ₀_pd : ρ₀.m.PosDef := by
    have hdiag : ρ₀.m = Matrix.diagonal (fun _ : QubitVec q => ((2 ^ q : ℝ)⁻¹ : ℂ)) := by
      ext x y
      by_cases h : x = y
      · subst h
        simp [ρ₀, p₀, MState.m, MState.ofClassical, HermitianMat.diagonal, ProbDistribution.mk']
      · simp [ρ₀, p₀, MState.m, HermitianMat.diagonal, h]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    intro _; exact_mod_cast inv_pos.mpr h2q_pos
  have hac_step : ∀ (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → QubitVec q)),
      AbsCont (Λ.measure ((ρAlt jstar) ⊗ᴹ^ k)) (Λ.measure (ρ₀ ⊗ᴹ^ k)) :=
    fun k _ _ Λ => absCont_measure_of_posDef Λ _ _ (npow_posDef hρ₀_pd k)
  have hkl_one : klDiv (pAlt jstar) p₀ ≤ 9 * ε ^ 2 := by
    have hac1 : AbsCont (pAlt jstar) p₀ := fun x hx => by
      exfalso
      have : (0 : ℝ) < (p₀ x : ℝ) := inv_pos.mpr h2q_pos
      linarith
    calc klDiv (pAlt jstar) p₀
        ≤ chiSqDiv (pAlt jstar) p₀ := kl_le_chiSq hac1
      _ = 9 * ε ^ 2 := by
          unfold chiSqDiv
          have hterm : ∀ x : QubitVec q,
              (if (p₀ x : ℝ) = 0 then (0 : ℝ)
                else ((pAlt jstar x : ℝ) - (p₀ x : ℝ)) ^ 2 / (p₀ x : ℝ)) =
              (9 * ε ^ 2) / (2 ^ q : ℝ) := by
            intro x
            have hp0ne : (p₀ x : ℝ) ≠ 0 := (inv_pos.mpr h2q_pos).ne'
            rw [ite_eq_right_iff.mpr fun h => (hp0ne h).elim]
            change ((1 + 3 * ε * diagPauliChar q (jstar.val + 1) x) / (2 ^ q : ℝ) - (2 ^ q : ℝ)⁻¹) ^ 2 /
                (2 ^ q : ℝ)⁻¹ = _
            have hsq := diagPauliChar_sq q (jstar.val + 1) x
            have hsub : (1 + 3 * ε * diagPauliChar q (jstar.val + 1) x) / (2 ^ q : ℝ) - (2 ^ q : ℝ)⁻¹ =
                (3 * ε * diagPauliChar q (jstar.val + 1) x) / (2 ^ q : ℝ) := by
              field_simp [h2q_pos.ne']; ring
            rw [hsub]
            field_simp [h2q_pos.ne']
            nlinarith [hsq]
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
          field_simp [h2q_pos.ne']
  have hstep_kl : ∀ (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → QubitVec q)),
      klDiv (Λ.measure ((ρAlt jstar) ⊗ᴹ^ k)) (Λ.measure (ρ₀ ⊗ᴹ^ k)) ≤ (9 * ε ^ 2) * (k : ℝ) := by
    intro k _ m Λ
    have hcl : ∀ r : ProbDistribution (QubitVec q),
        (MState.ofClassical r) ⊗ᴹ^ k = MState.ofClassical (probProdPi (fun _ : Fin k => r)) := by
      intro r
      apply MState.ext_m
      ext x y
      change (∏ i : Fin k, (MState.ofClassical r).m (x i) (y i)) =
        if x = y then ((∏ i : Fin k, (r (x i) : ℝ) : ℝ) : ℂ) else 0
      by_cases hxy : x = y
      · subst hxy
        rw [ite_eq_left_iff.mpr fun h => (h rfl).elim, Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun i _ => by simp [MState.m, HermitianMat.diagonal]
      · rw [ite_eq_right_iff.mpr fun h => (hxy h).elim]
        have hex : ∃ i : Fin k, x i ≠ y i := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        rcases hex with ⟨i, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [MState.m, HermitianMat.diagonal, hi])
    have hac1 : AbsCont (pAlt jstar) p₀ := fun x hx => by
      exfalso; linarith [show (0 : ℝ) < (p₀ x : ℝ) from inv_pos.mpr h2q_pos]
    have hac_k : AbsCont (probProdPi (fun _ : Fin k => pAlt jstar))
        (probProdPi (fun _ : Fin k => p₀)) := fun x hx => by
      rw [probProdPi_apply] at hx ⊢
      rw [Finset.prod_eq_zero_iff] at hx ⊢
      rcases hx with ⟨i, hi, h0⟩
      exact ⟨i, hi, hac1 (x i) h0⟩
    rw [hcl (pAlt jstar), hcl p₀]
    calc klDiv (Λ.measure (MState.ofClassical (probProdPi fun _ : Fin k => pAlt jstar)))
               (Λ.measure (MState.ofClassical (probProdPi fun _ : Fin k => p₀)))
        ≤ klDiv (probProdPi fun _ : Fin k => pAlt jstar)
                (probProdPi fun _ : Fin k => p₀) := povm_classical_kl_le Λ _ _ hac_k
      _ = ∑ _i : Fin k, klDiv (pAlt jstar) p₀ := kl_prodPi _ _ (fun _ => hac1)
      _ = (k : ℝ) * klDiv (pAlt jstar) p₀ := by simp
      _ ≤ (k : ℝ) * (9 * ε ^ 2) := mul_le_mul_of_nonneg_left hkl_one (Nat.cast_nonneg k)
      _ = (9 * ε ^ 2) * (k : ℝ) := mul_comm _ _
  have hkl_upper : klDiv (lawAlt jstar) law0 ≤ (9 * ε ^ 2) * prot.expectedCopies (ρAlt jstar) :=
    AdaptiveBatchProtocol.adaptive_kl_chain_rule prot _ _ (9 * ε ^ 2) hac_step hstep_kl
  have hac_tr : AbsCont (lawAlt jstar) law0 :=
    AdaptiveBatchProtocol.transcriptLaw_absCont prot _ _ hac_step
  have hdpi := binary_dpi_kl hac_tr (EAlt jstar)
  set a := probEvent (lawAlt jstar) (EAlt jstar)
  set b := probEvent law0 (EAlt jstar)
  have ha_ge : 1 - δ ≤ a := by simpa [a, protocolEventProb, lawAlt, EAlt] using hsucc (ρAlt jstar)
  have hb_pos : 0 < b := by
    apply lt_of_le_of_ne (probEvent_nonneg _ _)
    intro hb0
    have hq0 : ∀ t ∈ Finset.univ.filter (EAlt jstar), (law0 t : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => prob_nonneg _ _).mp hb0.symm
    have ha0 : a = 0 := Finset.sum_eq_zero fun t ht => hac_tr t (hq0 t ht)
    linarith
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hb₀_lt : δ / (M : ℝ) < 1 := by
    rw [div_lt_one hM_pos]; linarith
  have hgap : (1 / 6 : ℝ) ≤ a - b := by
    have : δ / (M : ℝ) ≤ δ / 2 := div_le_div_of_nonneg_left hδ0.le (by norm_num) hM2
    linarith
  have hbin := binaryKL_ge_of_gap (probEvent_nonneg _ _) (probEvent_le_one _ _)
    hb_pos hjstar hb₀_lt hgap
  have hinv_eq : 1 / (δ / (M : ℝ)) = (M : ℝ) / δ := by field_simp [hδ0.ne', hM_pos.ne']
  rw [hinv_eq] at hbin
  have hlog_ge : (1 / 2 : ℝ) * paperLog ((M : ℝ) / δ) ≤ Real.log ((M : ℝ) / δ) :=
    half_paperLog_le_log (by rw [le_div_iff₀ hδ0]; linarith)
  refine ⟨ρAlt jstar, ?_⟩
  have h9ε_pos : 0 < 9 * ε ^ 2 := by positivity
  have hcomb : (1 / 432 : ℝ) * paperLog ((M : ℝ) / δ) ≤ (9 * ε ^ 2) * prot.expectedCopies (ρAlt jstar) := by
    linarith [hbin.trans (hdpi.trans hkl_upper)]
  have hdiv := (div_le_iff₀' h9ε_pos).mpr hcomb
  have hrew : (1 / 432 : ℝ) * paperLog ((M : ℝ) / δ) / (9 * ε ^ 2) =
      (1 / 3888 : ℝ) * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) := by
    rw [_root_.zpow_neg, zpow_two]; field_simp [hε0.ne']; ring
  linarith

end CommutingLB

/-! ## Section 4: Single-Block Pauli-Sign KL Bound (`eq:sign-kl-batch`) & Proposition I.1 (`prop:sign-kl`) -/

section PauliSignKL

/-- Pauli orthogonality on a single qubit: `Tr(pauli1Mat p * pauli1Mat q) = if p = q then 2 else 0`. -/
lemma pauli1Mat_mul_trace (p q : Pauli1) :
    (pauli1Mat p * pauli1Mat q).trace = if p = q then 2 else 0 := by
  cases p <;> cases q <;>
    simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, Matrix.trace, Fin.sum_univ_two] <;> norm_num

/-- Multi-qubit Pauli trace orthogonality: `Tr(pauliMat P * pauliMat Q) = if P = Q then 2^n else 0`. -/
theorem pauliMat_mul_trace {n : ℕ} (P Q : PauliString n) :
    (pauliMat P * pauliMat Q).trace = if P = Q then (2 ^ n : ℂ) else 0 := by
  have htr : (pauliMat P * pauliMat Q).trace =
      ∏ r : Fin n, (pauli1Mat (P r) * pauli1Mat (Q r)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, pauliMat_mul_apply]
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun (r : Fin n) (x : Qubit) =>
        (pauli1Mat (P r) * pauli1Mat (Q r)) x x)).symm
  rw [htr]
  by_cases hPQ : P = Q
  · subst hPQ
    simp_rw [pauli1Mat_mul_trace]
    simp
  · rw [ite_eq_right_iff.mpr fun h => (hPQ h).elim]
    have hex : ∃ r : Fin n, P r ≠ Q r := by
      by_contra hall; push Not at hall; exact hPQ (funext hall)
    rcases hex with ⟨r, hr⟩
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    rw [pauli1Mat_mul_trace, ite_eq_right_iff.mpr fun h => (hr h).elim]

open scoped Matrix.Norms.L2Operator in
/-- L2 operator norm of a Hermitian matrix is bounded by `c ≥ 0` if all eigenvalues satisfy `|λ_i| ≤ c`. -/
lemma hermitian_l2_opNorm_le_of_eigenvalues {d : Type} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hev : ∀ i, |hH.eigenvalues i| ≤ c) : ‖H‖ ≤ c := by
  have hspec := hH.spectral_theorem
  set U : Matrix d d ℂ := (hH.eigenvectorUnitary : Matrix d d ℂ)
  have hU : ‖U‖ ≤ 1 := unitary_l2_opNorm_le_one hH.eigenvectorUnitary.2
  have hUs : ‖star U‖ ≤ 1 := by
    rw [show star U = Uᴴ from rfl, Matrix.l2_opNorm_conjTranspose]; exact hU
  have hdiag : ‖Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues : d → ℂ)‖ ≤ c := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hc]
    intro i
    simpa [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hev i
  have hEq : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues : d → ℂ) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hspec
  rw [hEq]
  calc ‖U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues : d → ℂ) * star U‖
      ≤ ‖U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues : d → ℂ)‖ * ‖star U‖ := norm_mul_le _ _
    _ ≤ (‖U‖ * ‖Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues : d → ℂ)‖) * ‖star U‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * c) * 1 := by gcongr
    _ = c := by ring

open scoped Matrix.Norms.L2Operator in
/-- Every eigenvalue of a Hermitian matrix satisfies `|λ_i| ≤ ‖H‖` in L2 operator norm. -/
lemma hermitian_eigenvalues_abs_le_l2_opNorm {d : Type} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (i : d) :
    |hH.eigenvalues i| ≤ ‖H‖ := by
  let v := hH.eigenvectorBasis i
  have hv_unit : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hv_eig : Matrix.toEuclideanCLM (𝕜 := ℂ) H v = (hH.eigenvalues i : ℂ) • v := by
    apply PiLp.ext; intro j
    have := congrFun (hH.mulVec_eigenvectorBasis i) j
    simpa [Matrix.ofLp_toEuclideanCLM, Complex.real_smul] using this
  have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H v‖ ≤ ‖H‖ * ‖v‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact ContinuousLinearMap.le_opNorm _ v
  rw [hv_eig, norm_smul, Complex.norm_real, Real.norm_eq_abs, hv_unit, mul_one, mul_one] at hle
  exact hle

open scoped Matrix.Norms.L2Operator in
/-- Expectation value bound: for any state `ρ` and Hermitian `H`, `|ρ.exp_val H| ≤ ‖H.mat‖`. -/
lemma abs_exp_val_le_l2_opNorm {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (H : HermitianMat d ℂ) :
    |ρ.exp_val H| ≤ ‖H.mat‖ := by
  have hev : ∀ i, |H.H.eigenvalues i| ≤ ‖H.mat‖ :=
    fun i => hermitian_eigenvalues_abs_le_l2_opNorm H.H i
  have hle : H ≤ ‖H.mat‖ • (1 : HermitianMat d ℂ) := by
    open MatrixOrder in
    change H.mat ≤ ‖H.mat‖ • (1 : Matrix d d ℂ)
    rw [← Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff H.H]
    intro i; exact (abs_le.mp (hev i)).2
  have hge : (-‖H.mat‖) • (1 : HermitianMat d ℂ) ≤ H := by
    have hneg : -H ≤ ‖H.mat‖ • (1 : HermitianMat d ℂ) := by
      open MatrixOrder in
      change (-H.mat) ≤ ‖H.mat‖ • (1 : Matrix d d ℂ)
      rw [← Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff H.H.neg]
      intro i
      have := hermitian_eigenvalues_abs_le_l2_opNorm H.H.neg i
      rw [norm_neg] at this
      exact (abs_le.mp this).2
    have := neg_le_neg hneg
    simpa [neg_smul] using this
  rw [abs_le]
  constructor
  · have h1 := ρ.exp_val_le_exp_val hge
    have h2 : ρ.exp_val ((-‖H.mat‖) • (1 : HermitianMat d ℂ)) = -‖H.mat‖ := by
      change ⟪ρ.M, (-‖H.mat‖) • (1 : HermitianMat d ℂ)⟫ = _
      rw [inner_smul_right]
      simp
    linarith
  · have h1 := ρ.exp_val_le_exp_val hle
    have h2 : ρ.exp_val (‖H.mat‖ • (1 : HermitianMat d ℂ)) = ‖H.mat‖ := by
      change ⟪ρ.M, ‖H.mat‖ • (1 : HermitianMat d ℂ)⟫ = _
      rw [inner_smul_right]
      simp
    linarith

/-- The `i`-th anticommuting Pauli string in a block of size `m` on `⌈m/2⌉ = (m+1)/2` qubits
    (first `m` Jordan-Wigner Majorana operators). -/
def blockPauli (m : ℕ) (i : Fin m) : PauliString ((m + 1) / 2) :=
  majoranaPauli ((m + 1) / 2) ⟨i.val, by omega⟩

lemma blockPauli_anticomm {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    pauliSymplectic (blockPauli m i) (blockPauli m j) = 1 := by
  apply majoranaPauli_symplectic_of_ne
  intro h
  have hv : i.val = j.val := congrArg (fun x : Fin (2 * ((m + 1) / 2)) => x.val) h
  exact hij (Fin.ext hv)

lemma blockPauli_ne_id {m : ℕ} (i : Fin m) :
    blockPauli m i ≠ (fun _ => .I) := by
  intro heq
  have hsite := congrFun heq ⟨i.val / 2, by omega⟩
  simp only [blockPauli, majoranaPauli, lt_irrefl, ↓reduceIte] at hsite
  split_ifs at hsite

lemma blockPauli_inj (m : ℕ) : Function.Injective (blockPauli m) := by
  intro i j hij
  by_contra hne
  have h1 := blockPauli_anticomm hne
  rw [hij, pauliSymplectic_self] at h1
  exact absurd h1 (by decide)

/-- Real signed sum `∑_{i : Fin m} b s_i P_i` on `(m + 1) / 2` qubits. -/
def blockPauliSum (m : ℕ) (b : ℝ) (s : Fin m → Bool) :
    HermitianMat (QubitVec ((m + 1) / 2)) ℂ :=
  ∑ i : Fin m, (b * signVal (s i)) • pauliHerm (blockPauli m i)

lemma blockPauliSum_sq (m : ℕ) (b : ℝ) (s : Fin m → Bool) :
    (blockPauliSum m b s).mat * (blockPauliSum m b s).mat =
      (((m : ℝ) * b ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitVec ((m + 1) / 2)) (QubitVec ((m + 1) / 2)) ℂ) := by
  have hmat : (blockPauliSum m b s).mat =
      ∑ i : Fin m, ((b * signVal (s i) : ℝ) : ℂ) • pauliMat (blockPauli m i) := by
    simp only [blockPauliSum, HermitianMat.mat_finset_sum, HermitianMat.mat_smul, pauliHerm_mat]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext x y
    simp [Complex.real_smul]
  rw [hmat, pauli_anticomm_sq (blockPauli m) (fun _ _ h => blockPauli_anticomm h) (fun i => b * signVal (s i))]
  congr 1
  have hsum : ∑ i : Fin m, (b * signVal (s i)) ^ 2 = (m : ℝ) * b ^ 2 := by
    have hpt : ∀ i : Fin m, (b * signVal (s i)) ^ 2 = b ^ 2 := fun i => by
      rw [mul_pow, signVal_sq, mul_one]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]

lemma blockPauliSum_eigenvalue_abs_le {m : ℕ} {b : ℝ} (hbm : (m : ℝ) * b ^ 2 ≤ 1 / 4)
    (s : Fin m → Bool) (x : QubitVec ((m + 1) / 2)) :
    |(blockPauliSum m b s).H.eigenvalues x| ≤ 1 / 2 := by
  set H := blockPauliSum m b s
  have hv := H.H.mulVec_eigenvectorBasis x
  have hv2 : (H.mat * H.mat) *ᵥ (H.H.eigenvectorBasis x).ofLp =
      ((H.H.eigenvalues x) ^ 2 : ℝ) • (H.H.eigenvectorBasis x).ofLp := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, sq]
  rw [blockPauliSum_sq, Matrix.smul_mulVec, Matrix.one_mulVec] at hv2
  have hne : (H.H.eigenvectorBasis x).ofLp ≠ 0 := by
    intro h0
    have hn := H.H.eigenvectorBasis.orthonormal.1 x
    have : ‖H.H.eigenvectorBasis x‖ = 0 := by
      rw [norm_eq_zero]; exact PiLp.ext fun j => congrFun h0 j
    linarith
  have hsq : (H.H.eigenvalues x) ^ 2 = (m : ℝ) * b ^ 2 := by
    by_contra hneq
    have hzero : (((H.H.eigenvalues x) ^ 2 - (m : ℝ) * b ^ 2 : ℝ) : ℂ) •
        (H.H.eigenvectorBasis x).ofLp = 0 := by
      rw [Complex.ofReal_sub, sub_smul]
      have hl : (((H.H.eigenvalues x) ^ 2 : ℝ) : ℂ) • (H.H.eigenvectorBasis x).ofLp =
          ((H.H.eigenvalues x) ^ 2 : ℝ) • (H.H.eigenvectorBasis x).ofLp := by
        ext j; simp [Complex.real_smul]
      rw [hl, ← hv2, sub_self]
    have hsc : (((H.H.eigenvalues x) ^ 2 - (m : ℝ) * b ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hneq)
    exact hne ((smul_eq_zero.mp hzero).resolve_left hsc)
  rw [abs_le]
  constructor <;> nlinarith

/-- Single-block quantum state `ρ_{s, J} = L⁻¹ (I + b ∑_{i ∈ J} s_i P_i)` on `⌈m/2⌉` qubits
    (`app_signs.tex` L33). -/
def blockPauliState (m : ℕ) (b : ℝ) (hbm : (m : ℝ) * b ^ 2 ≤ 1 / 4) (s : Fin m → Bool) :
    MState (QubitVec ((m + 1) / 2)) :=
  let L : ℝ := (2 ^ ((m + 1) / 2) : ℝ)
  have hL_pos : 0 < L := by positivity
  let M : HermitianMat (QubitVec ((m + 1) / 2)) ℂ :=
    L⁻¹ • ((1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) + blockPauliSum m b s)
  have hlow : (1 / (2 * L)) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) ≤ M := by
    have hge_half : (-(1 / 2 : ℝ)) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) ≤ blockPauliSum m b s := by
      have hneg : -(blockPauliSum m b s) ≤ (1 / 2 : ℝ) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) := by
        open MatrixOrder in
        change -(blockPauliSum m b s).mat ≤ (1 / 2 : ℝ) • (1 : Matrix _ _ ℂ)
        rw [← Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff (blockPauliSum m b s).H.neg]
        intro x
        open scoped Matrix.Norms.L2Operator in
        have h1 : |(blockPauliSum m b s).H.neg.eigenvalues x| ≤ ‖-(blockPauliSum m b s).mat‖ :=
          hermitian_eigenvalues_abs_le_l2_opNorm (blockPauliSum m b s).H.neg x
        open scoped Matrix.Norms.L2Operator in
        have h2 : ‖(blockPauliSum m b s).mat‖ ≤ 1 / 2 :=
          hermitian_l2_opNorm_le_of_eigenvalues (blockPauliSum m b s).H (by norm_num)
            (blockPauliSum_eigenvalue_abs_le hbm s)
        rw [norm_neg] at h1
        exact (abs_le.mp (h1.trans h2)).2
      simpa [neg_smul] using neg_le_neg hneg
    have h1 : (1 / 2 : ℝ) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) ≤
        (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) + blockPauliSum m b s := by
      have := add_le_add_left hge_half (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ)
      rw [add_comm _ (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ),
        add_comm (blockPauliSum m b s) (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ)] at this
      have hrew : (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) +
          (-(1 / 2 : ℝ)) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) =
          (1 / 2 : ℝ) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) := by
        apply HermitianMat.ext; ext x y
        simp only [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one,
          Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
        push_cast; ring
      rwa [hrew] at this
    have h2 := hermitian_smul_le_smul_of_nonneg h1 (inv_nonneg.mpr hL_pos.le)
    rw [smul_smul] at h2
    have hc : L⁻¹ * (1 / 2 : ℝ) = 1 / (2 * L) := by ring
    rwa [hc] at h2
  { M := M
    nonneg := le_trans (hermitian_smul_nonneg (by positivity)
      ((HermitianMat.zero_le_iff (A := (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ))).mpr
        Matrix.PosSemidef.one)) hlow
    tr := by
      simp only [M, HermitianMat.trace_smul, HermitianMat.trace_add, HermitianMat.trace_one,
        blockPauliSum, hermitian_trace_finset_sum]
      have hcard : (Fintype.card (QubitVec ((m + 1) / 2)) : ℝ) = L := by
        simp [L, Fintype.card_pi, Fintype.card_fin]
      have hsum0 : ∑ i : Fin m, (b * signVal (s i)) * (pauliHerm (blockPauli m i)).trace = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have htr0 : (pauliHerm (blockPauli m i)).trace = 0 := by
          rw [HermitianMat.trace_eq_re_trace, pauliHerm_mat, pauliMat_trace,
            ite_eq_right_iff.mpr fun h => (blockPauli_ne_id i h).elim, map_zero]
        rw [htr0, mul_zero]
      rw [hcard, hsum0, add_zero, inv_mul_cancel₀ hL_pos.ne'] }

/-- Two-sided Loewner sandwich `(1 / (2 L)) I ≤ ρ_{s, J} ≤ (3 / (2 L)) I` (`app_signs.tex` L33). -/
lemma blockPauliState_bounds (m : ℕ) (b : ℝ) (hbm : (m : ℝ) * b ^ 2 ≤ 1 / 4) (s : Fin m → Bool) :
    let L : ℝ := (2 ^ ((m + 1) / 2) : ℝ)
    (1 / (2 * L)) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) ≤ (blockPauliState m b hbm s).M ∧
    (blockPauliState m b hbm s).M ≤ (3 / (2 * L)) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) := by
  intro L
  have hL_pos : 0 < L := by positivity
  constructor
  · have hge_half : (-(1 / 2 : ℝ)) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) ≤ blockPauliSum m b s := by
      have hneg : -(blockPauliSum m b s) ≤ (1 / 2 : ℝ) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) := by
        open MatrixOrder in
        change -(blockPauliSum m b s).mat ≤ (1 / 2 : ℝ) • (1 : Matrix _ _ ℂ)
        rw [← Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff (blockPauliSum m b s).H.neg]
        intro x
        open scoped Matrix.Norms.L2Operator in
        have h1 : |(blockPauliSum m b s).H.neg.eigenvalues x| ≤ ‖-(blockPauliSum m b s).mat‖ :=
          hermitian_eigenvalues_abs_le_l2_opNorm (blockPauliSum m b s).H.neg x
        open scoped Matrix.Norms.L2Operator in
        have h2 : ‖(blockPauliSum m b s).mat‖ ≤ 1 / 2 :=
          hermitian_l2_opNorm_le_of_eigenvalues (blockPauliSum m b s).H (by norm_num)
            (blockPauliSum_eigenvalue_abs_le hbm s)
        rw [norm_neg] at h1
        exact (abs_le.mp (h1.trans h2)).2
      simpa [neg_smul] using neg_le_neg hneg
    have h1 : (1 / 2 : ℝ) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) ≤
        (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) + blockPauliSum m b s := by
      have := add_le_add_left hge_half (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ)
      rw [add_comm _ (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ),
        add_comm (blockPauliSum m b s) (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ)] at this
      have hrew : (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) +
          (-(1 / 2 : ℝ)) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) =
          (1 / 2 : ℝ) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) := by
        apply HermitianMat.ext; ext x y
        simp only [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one,
          Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
        push_cast; ring
      rwa [hrew] at this
    have h2 := hermitian_smul_le_smul_of_nonneg h1 (inv_nonneg.mpr hL_pos.le)
    rw [smul_smul] at h2
    have hc : L⁻¹ * (1 / 2 : ℝ) = 1 / (2 * L) := by ring
    simpa [blockPauliState, L, hc] using h2
  · have hle_half : blockPauliSum m b s ≤ (1 / 2 : ℝ) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) := by
      open MatrixOrder in
      change (blockPauliSum m b s).mat ≤ (1 / 2 : ℝ) • (1 : Matrix _ _ ℂ)
      rw [← Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff (blockPauliSum m b s).H]
      intro x
      exact (abs_le.mp (blockPauliSum_eigenvalue_abs_le hbm s x)).2
    have h1 : (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) + blockPauliSum m b s ≤
        (3 / 2 : ℝ) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) := by
      have := add_le_add_left hle_half (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ)
      rw [add_comm (blockPauliSum m b s) (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ),
        add_comm _ (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ)] at this
      have hrew : (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) +
          (1 / 2 : ℝ) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) =
          (3 / 2 : ℝ) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) := by
        apply HermitianMat.ext; ext x y
        simp only [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one,
          Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
        push_cast; ring
      rwa [hrew] at this
    have h2 := hermitian_smul_le_smul_of_nonneg h1 (inv_nonneg.mpr hL_pos.le)
    rw [smul_smul] at h2
    have hc : L⁻¹ * (3 / 2 : ℝ) = 3 / (2 * L) := by ring
    simpa [blockPauliState, L, hc] using h2

lemma blockPauliState_posDef (m : ℕ) (b : ℝ) (hbm : (m : ℝ) * b ^ 2 ≤ 1 / 4) (s : Fin m → Bool) :
    (blockPauliState m b hbm s).m.PosDef := by
  let L : ℝ := (2 ^ ((m + 1) / 2) : ℝ)
  have hlow := (blockPauliState_bounds m b hbm s).1
  have hpsd_diff : ((blockPauliState m b hbm s).m -
      ((1 / (2 * L) : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)).PosSemidef := by
    convert HermitianMat.le_iff.mp hlow using 1
    ext u v
    simp only [MState.m, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
      Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    dsimp only [L]
    push_cast; ring
  have hpd1 : (((1 / (2 * L) : ℝ) : ℂ) • (1 : Matrix (QubitVec ((m + 1) / 2)) _ ℂ)).PosDef := by
    have hpos : (0 : ℂ) < ((1 / (2 * L) : ℝ) : ℂ) := by
      exact_mod_cast (show (0 : ℝ) < 1 / (2 * L) by positivity)
    exact Matrix.PosDef.one.smul hpos
  have heq : (blockPauliState m b hbm s).m =
      (((1 / (2 * L) : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)) +
      ((blockPauliState m b hbm s).m - ((1 / (2 * L) : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)) := by
    abel
  rw [heq]
  exact hpd1.add_posSemidef hpsd_diff

/-- Exact Pauli expectation of `blockPauliState` on EVERY Pauli string `Q` (including off-list!). -/
lemma blockPauliState_exp_val_any (m : ℕ) (b : ℝ) (hbm : (m : ℝ) * b ^ 2 ≤ 1 / 4)
    (s : Fin m → Bool) (Q : PauliString ((m + 1) / 2)) :
    (blockPauliState m b hbm s).exp_val (pauliHerm Q) =
      (if Q = fun _ => .I then (1 : ℝ) else 0) +
      ∑ i : Fin m, if blockPauli m i = Q then b * signVal (s i) else 0 := by
  let L : ℝ := (2 ^ ((m + 1) / 2) : ℝ)
  have hL_pos : 0 < L := by positivity
  change ⟪(blockPauliState m b hbm s).M, pauliHerm Q⟫ = _
  simp only [blockPauliState, inner_smul_left, inner_add_left, blockPauliSum,
    sum_inner, RCLike.conj_to_real]
  have hLre : ((2 ^ ((m + 1) / 2) : ℂ)).re = L := by
    rw [show (2 ^ ((m + 1) / 2) : ℂ) = (L : ℂ) by dsimp [L]; push_cast; rfl, Complex.ofReal_re]
  have h1 : ⟪(1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ), pauliHerm Q⟫ =
      if Q = fun _ => .I then L else 0 := by
    rw [HermitianMat.inner_eq_re_trace, HermitianMat.mat_one, Matrix.one_mul, pauliHerm_mat,
      pauliMat_trace]
    split_ifs
    · exact hLre
    · exact map_zero RCLike.re
  have h2 : ∀ i : Fin m, ⟪pauliHerm (blockPauli m i), pauliHerm Q⟫ =
      if blockPauli m i = Q then L else 0 := by
    intro i
    rw [HermitianMat.inner_eq_re_trace, pauliHerm_mat, pauliHerm_mat, pauliMat_mul_trace]
    split_ifs
    · exact hLre
    · exact map_zero RCLike.re
  simp_rw [h1, h2]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · split_ifs
    · exact inv_mul_cancel₀ hL_pos.ne'
    · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · dsimp only [L]; field_simp [hL_pos.ne']
    · simp

lemma blockPauliState_exp_val_list (m : ℕ) (b : ℝ) (hbm : (m : ℝ) * b ^ 2 ≤ 1 / 4)
    (s : Fin m → Bool) (i : Fin m) :
    (blockPauliState m b hbm s).exp_val (pauliHerm (blockPauli m i)) = b * signVal (s i) := by
  rw [blockPauliState_exp_val_any]
  rw [ite_eq_right_iff.mpr fun h => (blockPauli_ne_id i h).elim, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [ite_eq_right_iff.mpr fun h => (hji (blockPauli_inj m h)).elim]
  · simp

/-- Sign-independence of ALL Pauli magnitudes (including off-list Paulis!) on `blockPauliState`. -/
lemma blockPauliState_abs_exp_val_indep (m : ℕ) (b : ℝ) (hbm : (m : ℝ) * b ^ 2 ≤ 1 / 4)
    (s₁ s₂ : Fin m → Bool) (Q : PauliString ((m + 1) / 2)) :
    |(blockPauliState m b hbm s₁).exp_val (pauliHerm Q)| =
      |(blockPauliState m b hbm s₂).exp_val (pauliHerm Q)| := by
  by_cases hI : Q = fun _ => .I
  · subst hI
    rw [blockPauliState_exp_val_any, blockPauliState_exp_val_any]
    have h0 : ∀ s : Fin m → Bool,
        ∑ i : Fin m, (if blockPauli m i = fun _ => .I then b * signVal (s i) else 0) = 0 :=
      fun s => Finset.sum_eq_zero fun i _ =>
        ite_eq_right_iff.mpr fun h => (blockPauli_ne_id i h).elim
    rw [h0 s₁, h0 s₂]
  · by_cases hex : ∃ i : Fin m, blockPauli m i = Q
    · rcases hex with ⟨i, rfl⟩
      rw [blockPauliState_exp_val_list, blockPauliState_exp_val_list, abs_mul, abs_mul,
        abs_signVal, abs_signVal]
    · push Not at hex
      rw [blockPauliState_exp_val_any, blockPauliState_exp_val_any]
      have h0 : ∀ s : Fin m → Bool,
          ∑ i : Fin m, (if blockPauli m i = Q then b * signVal (s i) else 0) = 0 :=
        fun s => Finset.sum_eq_zero fun i _ => ite_eq_right_iff.mpr fun h => (hex i h).elim
      rw [h0 s₁, h0 s₂]

/-- Perturbation operator `X_i = ρ⁻¹/² (ρ_{s^i} - ρ_s) ρ⁻¹/²` (`app_signs.tex` L52). -/
def blockPertOp (m : ℕ) (b : ℝ) (hbm : (m : ℝ) * b ^ 2 ≤ 1 / 4)
    (s : Fin m → Bool) (i : Fin m) : HermitianMat (QubitVec ((m + 1) / 2)) ℂ :=
  let ρ := blockPauliState m b hbm s
  let ρi := blockPauliState m b hbm (Function.update s i (!s i))
  (ρi.M - ρ.M).conj (ρ.M⁻¹).sqrt.mat

lemma blockPertOp_one_add (m : ℕ) (b : ℝ) (hbm : (m : ℝ) * b ^ 2 ≤ 1 / 4)
    (s : Fin m → Bool) (i : Fin m) :
    let ρ := blockPauliState m b hbm s
    let ρi := blockPauliState m b hbm (Function.update s i (!s i))
    (1 : Matrix (QubitVec ((m + 1) / 2)) _ ℂ) + (blockPertOp m b hbm s i).mat =
      (ρ.M⁻¹).sqrt.mat * ρi.m * (ρ.M⁻¹).sqrt.mat := by
  intro ρ ρi
  have h1 := HermitianMat.sqrt_inv_mul_self_mul_sqrt_inv_eq_one (blockPauliState_posDef m b hbm s)
  have hS : ((ρ.M⁻¹).sqrt.mat)ᴴ = (ρ.M⁻¹).sqrt.mat := (ρ.M⁻¹).sqrt.H
  change 1 + ((ρ.M⁻¹).sqrt.mat) * (ρi.m - ρ.m) * ((ρ.M⁻¹).sqrt.mat)ᴴ = _
  rw [hS, mul_sub, sub_mul]
  have h1' : (ρ.M⁻¹).sqrt.mat * ρ.m * (ρ.M⁻¹).sqrt.mat = 1 := h1
  rw [h1']
  abel

lemma blockPertOp_eq_conj_pauli (m : ℕ) (b : ℝ) (hbm : (m : ℝ) * b ^ 2 ≤ 1 / 4)
    (s : Fin m → Bool) (i : Fin m) :
    let L : ℝ := (2 ^ ((m + 1) / 2) : ℝ)
    let ρ := blockPauliState m b hbm s
    (blockPertOp m b hbm s i).mat =
      (((-2 * b * signVal (s i) / L) : ℝ) : ℂ) •
        ((ρ.M⁻¹).sqrt.mat * pauliMat (blockPauli m i) * (ρ.M⁻¹).sqrt.mat) := by
  intro L ρ
  let ρi := blockPauliState m b hbm (Function.update s i (!s i))
  have hdiff : ρi.m - ρ.m = (((-2 * b * signVal (s i) / L) : ℝ) : ℂ) • pauliMat (blockPauli m i) := by
    have hsum : (blockPauliSum m b (Function.update s i (!s i))).mat - (blockPauliSum m b s).mat =
        (((-2 * b * signVal (s i)) : ℝ) : ℂ) • pauliMat (blockPauli m i) := by
      simp only [blockPauliSum, HermitianMat.mat_finset_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · simp only [Function.update_self, signVal_not, HermitianMat.mat_smul, pauliHerm_mat]
        ext x y
        simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        push_cast; ring
      · intro j _ hji
        simp [Function.update_of_ne hji]
      · simp
    change (L⁻¹ : ℝ) • ((1 : Matrix _ _ ℂ) + (blockPauliSum m b (Function.update s i (!s i))).mat) -
      (L⁻¹ : ℝ) • ((1 : Matrix _ _ ℂ) + (blockPauliSum m b s).mat) = _
    rw [← smul_sub, show (1 + (blockPauliSum m b (Function.update s i (!s i))).mat) -
        (1 + (blockPauliSum m b s).mat) =
        (blockPauliSum m b (Function.update s i (!s i))).mat - (blockPauliSum m b s).mat by abel,
      hsum]
    ext x y
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast; ring
  have hS : ((ρ.M⁻¹).sqrt.mat)ᴴ = (ρ.M⁻¹).sqrt.mat := (ρ.M⁻¹).sqrt.H
  change (ρ.M⁻¹).sqrt.mat * (ρi.m - ρ.m) * ((ρ.M⁻¹).sqrt.mat)ᴴ = _
  rw [hS, hdiff, Matrix.mul_smul, Matrix.smul_mul]

lemma blockPertOp_eigenvalue_ge {m : ℕ} {b : ℝ} (hbm : (m : ℝ) * b ^ 2 ≤ 1 / 4)
    (s : Fin m → Bool) (i : Fin m) (a : QubitVec ((m + 1) / 2)) :
    -(2 / 3 : ℝ) ≤ (blockPertOp m b hbm s i).H.eigenvalues a := by
  let L : ℝ := (2 ^ ((m + 1) / 2) : ℝ)
  let ρ := blockPauliState m b hbm s
  let ρi := blockPauliState m b hbm (Function.update s i (!s i))
  have hL_pos : 0 < L := by positivity
  have hρ_up := (blockPauliState_bounds m b hbm s).2
  have hρi_lo := (blockPauliState_bounds m b hbm (Function.update s i (!s i))).1
  -- `(1/3) • ρ.M ≤ (1/(2L)) • 1 ≤ ρi.M`
  have hthird : (1 / 3 : ℝ) • ρ.M ≤ ρi.M := by
    have h1 := hermitian_smul_le_smul_of_nonneg hρ_up (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [smul_smul] at h1
    have hc : (1 / 3 : ℝ) * (3 / (2 * L)) = 1 / (2 * L) := by ring
    rw [hc] at h1
    exact h1.trans hρi_lo
  -- Conjugate by `Sinv = (ρ.M⁻¹).sqrt.mat`: `(1/3) • 1 ≤ 1 + X_i`.
  open MatrixOrder in
  have hconj : ((1 / 3 : ℝ) • (1 : Matrix (QubitVec ((m + 1) / 2)) _ ℂ)) ≤
      1 + (blockPertOp m b hbm s i).mat := by
    have hS : ((ρ.M⁻¹).sqrt.mat)ᴴ = (ρ.M⁻¹).sqrt.mat := (ρ.M⁻¹).sqrt.H
    have hleM : (1 / 3 : ℝ) • ρ.m ≤ ρi.m := hthird
    have hc := Matrix.PosSemidef.conjTranspose_mul_mul_mono (ρ.M⁻¹).sqrt.mat hleM
    rw [hS] at hc
    rw [blockPertOp_one_add]
    have hlhs : (ρ.M⁻¹).sqrt.mat * ((1 / 3 : ℝ) • ρ.m) * (ρ.M⁻¹).sqrt.mat =
        (1 / 3 : ℝ) • (1 : Matrix (QubitVec ((m + 1) / 2)) _ ℂ) := by
      have hinv1 : (ρ.M⁻¹).sqrt.mat * ρ.m * (ρ.M⁻¹).sqrt.mat = 1 :=
        HermitianMat.sqrt_inv_mul_self_mul_sqrt_inv_eq_one (blockPauliState_posDef m b hbm s)
      rw [Matrix.mul_smul, Matrix.smul_mul, hinv1]
    rwa [hlhs] at hc
  -- Therefore `(-2/3) • 1 ≤ X_i`, i.e., `-X_i ≤ (2/3) • 1`, so all eigenvalues of `X_i` are `≥ -2/3`.
  have hpsd : ((blockPertOp m b hbm s i).mat - (-(2 / 3 : ℝ)) • (1 : Matrix _ _ ℂ)).PosSemidef := by
    have hsub : (1 + (blockPertOp m b hbm s i).mat) - (1 / 3 : ℝ) • (1 : Matrix _ _ ℂ) =
        (blockPertOp m b hbm s i).mat - (-(2 / 3 : ℝ)) • (1 : Matrix _ _ ℂ) := by
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [← hsub]
    open MatrixOrder in
    exact Matrix.le_iff.mp hconj
  have hv := (blockPertOp m b hbm s i).H.mulVec_eigenvectorBasis a
  have hdot := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 ((blockPertOp m b hbm s i).H.eigenvectorBasis a).ofLp
  set v := ((blockPertOp m b hbm s i).H.eigenvectorBasis a).ofLp
  have hvn : star v ⬝ᵥ v = 1 := by
    have h1 := (blockPertOp m b hbm s i).H.eigenvectorBasis.orthonormal.1 a
    have hsq : ∑ x, ‖v x‖ ^ 2 = 1 := by
      have := ((blockPertOp m b hbm s i).H.eigenvectorBasis a).norm_sq_eq
      rw [h1, one_pow] at this; exact this.symm
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    have : ∑ x, (‖v x‖ : ℂ) ^ 2 = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun _ _ => by norm_cast
    rw [this, hsq]; simp
  have hval : star v ⬝ᵥ (((blockPertOp m b hbm s i).mat - (-(2 / 3 : ℝ)) • (1 : Matrix _ _ ℂ)) *ᵥ v) =
      (((blockPertOp m b hbm s i).H.eigenvalues a + 2 / 3 : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, hvn]
    simp only [Complex.real_smul, mul_one]
    push_cast; ring
  rw [hval] at hdot
  have hr : 0 ≤ (blockPertOp m b hbm s i).H.eigenvalues a + 2 / 3 := by
    exact_mod_cast hdot
  linarith

open scoped Matrix.Norms.L2Operator in
/-- Key operator-norm bound (`app_signs.tex` L53):
    `‖∑ i, x_i X_i‖ ≤ 4 b √(∑ x_i^2)`. -/
lemma blockPertOp_lincomb_norm_le {m : ℕ} {b : ℝ} (hb0 : 0 < b)
    (hbm : (m : ℝ) * b ^ 2 ≤ 1 / 4) (s : Fin m → Bool) (x : Fin m → ℝ) :
    ‖∑ i : Fin m, (x i : ℂ) • (blockPertOp m b hbm s i).mat‖ ≤
      4 * b * Real.sqrt (∑ i : Fin m, (x i) ^ 2) := by
  let L : ℝ := (2 ^ ((m + 1) / 2) : ℝ)
  let ρ := blockPauliState m b hbm s
  have hL_pos : 0 < L := by positivity
  let Sinv := (ρ.M⁻¹).sqrt.mat
  -- First show `‖Sinv‖ ^ 2 ≤ 2 * L`.
  have hSinv_sq : ‖Sinv‖ ^ 2 ≤ 2 * L := by
    have hSinv_H : Sinvᴴ = Sinv := (ρ.M⁻¹).sqrt.H
    have hSinv_mul : Sinvᴴ * Sinv = (ρ.M⁻¹).mat := by
      rw [hSinv_H]
      exact HermitianMat.sqrt_sq (HermitianMat.zero_le_iff.mpr (blockPauliState_posDef m b hbm s).inv.posSemidef)
    have hnorm_sq : ‖Sinv‖ ^ 2 = ‖(ρ.M⁻¹).mat‖ := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hSinv_mul]
    rw [hnorm_sq]
    open MatrixOrder in
    have hinv_le : (ρ.M⁻¹).mat ≤ (2 * L : ℝ) • (1 : Matrix _ _ ℂ) := by
      have hlow : (1 / (2 * L) : ℝ) • (1 : Matrix _ _ ℂ) ≤ ρ.m := (blockPauliState_bounds m b hbm s).1
      have hc := Matrix.PosSemidef.conjTranspose_mul_mul_mono Sinv hlow
      have hSinv_sq_eq : Sinv * Sinv = (ρ.M⁻¹).mat := by simpa [hSinv_H] using hSinv_mul
      have hinv1 : Sinv * ρ.m * Sinv = 1 :=
        HermitianMat.sqrt_inv_mul_self_mul_sqrt_inv_eq_one (blockPauliState_posDef m b hbm s)
      rw [hSinv_H, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSinv_sq_eq, hinv1] at hc
      have hmul := Matrix.PosSemidef.smul (Matrix.le_iff.mp hc)
        (show (0 : ℂ) ≤ ((2 * L : ℝ) : ℂ) by exact_mod_cast (by positivity : (0 : ℝ) ≤ 2 * L))
      rw [Matrix.le_iff]
      convert hmul using 1
      ext u v
      simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      push_cast
      field_simp [hL_pos.ne']
    apply hermitian_l2_opNorm_le_of_eigenvalues (ρ.M⁻¹).H (by positivity)
    intro a
    have hnn : 0 ≤ (ρ.M⁻¹).H.eigenvalues a :=
      (blockPauliState_posDef m b hbm s).inv.posSemidef.eigenvalues_nonneg a
    have hle : (ρ.M⁻¹).H.eigenvalues a ≤ 2 * L := by
      open MatrixOrder in
      exact (Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff (ρ.M⁻¹).H (2 * L)).mpr hinv_le a
    rw [abs_of_nonneg hnn]
    exact hle
  -- Factor `∑ x_i X_i = (-2b / L) • (Sinv * (∑ (x_i s_i) P_i) * Sinv)`.
  let Psum : Matrix (QubitVec ((m + 1) / 2)) _ ℂ :=
    ∑ i : Fin m, ((x i * signVal (s i) : ℝ) : ℂ) • pauliMat (blockPauli m i)
  have hfac : ∑ i : Fin m, (x i : ℂ) • (blockPertOp m b hbm s i).mat =
      (((-2 * b / L) : ℝ) : ℂ) • (Sinv * Psum * Sinv) := by
    simp_rw [blockPertOp_eq_conj_pauli]
    simp only [Psum, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; dsimp only [L]; push_cast; ring
  have hPnorm : ‖Psum‖ = Real.sqrt (∑ i : Fin m, (x i) ^ 2) := by
    have hsq := (pauli_anticomm_uncertainty (blockPauli m) (fun _ _ h => blockPauli_anticomm h)).1
      (fun i => x i * signVal (s i))
    have hsum : ∑ i : Fin m, (x i * signVal (s i)) ^ 2 = ∑ i : Fin m, (x i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, signVal_sq, mul_one]
    rw [hsum] at hsq
    have := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at this
  rw [hfac, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have habs : |-2 * b / L| = 2 * b / L := by
    rw [show -2 * b / L = -(2 * b / L) by ring, abs_neg, abs_of_pos (by positivity)]
  rw [habs]
  calc (2 * b / L) * ‖Sinv * Psum * Sinv‖
      ≤ (2 * b / L) * (‖Sinv * Psum‖ * ‖Sinv‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
    _ ≤ (2 * b / L) * ((‖Sinv‖ * ‖Psum‖) * ‖Sinv‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (by positivity)
    _ = (2 * b / L) * (‖Sinv‖ ^ 2 * ‖Psum‖) := by ring
    _ ≤ (2 * b / L) * ((2 * L) * ‖Psum‖) := by
        gcongr
    _ = 4 * b * Real.sqrt (∑ i : Fin m, (x i) ^ 2) := by
        rw [hPnorm]; field_simp [hL_pos.ne']; ring

open scoped Matrix.Norms.L2Operator in
lemma blockPertOp_norm_le {m : ℕ} {b : ℝ} (hb0 : 0 < b)
    (hbm : (m : ℝ) * b ^ 2 ≤ 1 / 4) (s : Fin m → Bool) (i : Fin m) :
    ‖(blockPertOp m b hbm s i).mat‖ ≤ 4 * b := by
  let x : Fin m → ℝ := fun j => if j = i then 1 else 0
  have h1 := blockPertOp_lincomb_norm_le hb0 hbm s x
  have hsum : ∑ j : Fin m, (x j : ℂ) • (blockPertOp m b hbm s j).mat = (blockPertOp m b hbm s i).mat := by
    rw [Finset.sum_eq_single i]
    · simp [x]
    · intro j _ hji; simp [x, hji]
    · simp
  have hsq : ∑ j : Fin m, (x j) ^ 2 = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [x]
    · intro j _ hji; simp [x, hji]
    · simp
  rw [hsum, hsq, Real.sqrt_one, mul_one] at h1
  exact h1

/-- Duality bound (`app_signs.tex` L61): for every state `σ`, `∑_i (Tr(σ X_i))^2 ≤ 16 b^2`. -/
lemma blockPertOp_exp_val_sq_sum_le {m : ℕ} {b : ℝ} (hb0 : 0 < b)
    (hbm : (m : ℝ) * b ^ 2 ≤ 1 / 4) (s : Fin m → Bool)
    (σ : MState (QubitVec ((m + 1) / 2))) :
    ∑ i : Fin m, (σ.exp_val (blockPertOp m b hbm s i)) ^ 2 ≤ 16 * b ^ 2 := by
  let x : Fin m → ℝ := fun i => σ.exp_val (blockPertOp m b hbm s i)
  set S : ℝ := ∑ i : Fin m, (x i) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let H : HermitianMat (QubitVec ((m + 1) / 2)) ℂ := ∑ i : Fin m, x i • blockPertOp m b hbm s i
  have hH_exp : σ.exp_val H = S := by
    change ⟪σ.M, ∑ i : Fin m, x i • blockPertOp m b hbm s i⟫ = _
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right]; change x i * x i = (x i) ^ 2; rw [sq]
  open scoped Matrix.Norms.L2Operator in
  have hle : S ≤ 4 * b * Real.sqrt S := by
    calc S = σ.exp_val H := hH_exp.symm
      _ ≤ |σ.exp_val H| := le_abs_self _
      _ ≤ ‖H.mat‖ := abs_exp_val_le_l2_opNorm σ H
      _ ≤ 4 * b * Real.sqrt S := by
          have hHmat : H.mat = ∑ i : Fin m, (x i : ℂ) • (blockPertOp m b hbm s i).mat := by
            simp [H, HermitianMat.mat_finset_sum]
          rw [hHmat]
          exact blockPertOp_lincomb_norm_le hb0 hbm s x
  have hsq := sq_le_sq.mpr (show |S| ≤ |4 * b * Real.sqrt S| by
    rw [abs_of_nonneg hS_nn, abs_of_nonneg (by positivity)]; exact hle)
  rw [mul_pow, Real.sq_sqrt hS_nn] at hsq
  by_cases hS0 : S = 0
  · rw [hS0]; positivity
  · have hSpos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    nlinarith

lemma blockPertOp_exp_val_ref_zero {m : ℕ} {b : ℝ} (hbm : (m : ℝ) * b ^ 2 ≤ 1 / 4)
    (s : Fin m → Bool) (i : Fin m) :
    (blockPauliState m b hbm s).exp_val (blockPertOp m b hbm s i) = 0 := by
  let ρ := blockPauliState m b hbm s
  let ρi := blockPauliState m b hbm (Function.update s i (!s i))
  have h1 := blockPertOp_one_add m b hbm s i
  have htr : (ρ.m * (blockPertOp m b hbm s i).mat).trace = 0 := by
    have hS : ((ρ.M⁻¹).sqrt.mat)ᴴ = (ρ.M⁻¹).sqrt.mat := (ρ.M⁻¹).sqrt.H
    have hinv : (ρ.M⁻¹).sqrt.mat * ρ.m * (ρ.M⁻¹).sqrt.mat = 1 :=
      HermitianMat.sqrt_inv_mul_self_mul_sqrt_inv_eq_one (blockPauliState_posDef m b hbm s)
    change (ρ.m * ((ρ.M⁻¹).sqrt.mat * (ρi.m - ρ.m) * ((ρ.M⁻¹).sqrt.mat)ᴴ)).trace = 0
    rw [hS, Matrix.trace_mul_comm ρ.m _]
    have hcyc : (((ρ.M⁻¹).sqrt.mat * (ρi.m - ρ.m) * (ρ.M⁻¹).sqrt.mat) * ρ.m).trace =
        (((ρ.M⁻¹).sqrt.mat * ρ.m * (ρ.M⁻¹).sqrt.mat) * (ρi.m - ρ.m)).trace := by
      calc (((ρ.M⁻¹).sqrt.mat * (ρi.m - ρ.m) * (ρ.M⁻¹).sqrt.mat) * ρ.m).trace
          = ((ρ.M⁻¹).sqrt.mat * ((ρi.m - ρ.m) * (ρ.M⁻¹).sqrt.mat * ρ.m)).trace := by simp [Matrix.mul_assoc]
        _ = (((ρi.m - ρ.m) * (ρ.M⁻¹).sqrt.mat * ρ.m) * (ρ.M⁻¹).sqrt.mat).trace := Matrix.trace_mul_comm _ _
        _ = ((ρi.m - ρ.m) * ((ρ.M⁻¹).sqrt.mat * ρ.m * (ρ.M⁻¹).sqrt.mat)).trace := by simp [Matrix.mul_assoc]
        _ = (((ρ.M⁻¹).sqrt.mat * ρ.m * (ρ.M⁻¹).sqrt.mat) * (ρi.m - ρ.m)).trace := Matrix.trace_mul_comm _ _
    rw [hcyc, hinv, Matrix.one_mul, Matrix.trace_sub, ρi.tr', ρ.tr', sub_self]
  change Complex.re (ρ.m * (blockPertOp m b hbm s i).mat).trace = 0
  rw [htr, Complex.zero_re]

/-- Spectral diagonal distribution `a ↦ Re((U^{⊗ K}† τ U^{⊗ K}) a a)` of a `K`-copy state `τ`
    in the product eigenbasis of unitary `U`. -/
def spectralDistK {d : Type*} [Fintype d] [DecidableEq d] {K : ℕ}
    (U : Matrix.unitaryGroup d ℂ) (τ : MState (Fin K → d)) : ProbDistribution (Fin K → d) :=
  let UK : Matrix (Fin K → d) (Fin K → d) ℂ := Matrix.piProd (fun _ : Fin K => (U : Matrix d d ℂ))
  have hUK_unit : UK * UKᴴ = 1 := by
    rw [piProd_conjTranspose, piProd_mul (d := fun _ : Fin K => d)]
    have hU : (U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp U.2
    exact (congrArg Matrix.piProd (funext fun _ => hU)).trans piProd_one
  ProbDistribution.mk'
    (fun a => Complex.re ((UKᴴ * τ.m * UK) a a))
    (fun a => by
      have hpsd : (UKᴴ * τ.m * UK).PosSemidef := τ.psd.conjTranspose_mul_mul_same UK
      exact (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := a))).1)
    (by
      rw [← Complex.re_sum]
      change Complex.re (UKᴴ * τ.m * UK).trace = 1
      rw [Matrix.trace_mul_comm (UKᴴ * τ.m) UK, ← Matrix.mul_assoc, hUK_unit,
        Matrix.one_mul, τ.tr', Complex.one_re])

/-- Single-copy spectral distribution `a ↦ Re((U† ρ U) a a)`. -/
def spectralDist1 {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (ρ : MState d) : ProbDistribution d :=
  ProbDistribution.mk'
    (fun a => Complex.re (((U : Matrix d d ℂ)ᴴ * ρ.m * (U : Matrix d d ℂ)) a a))
    (fun a => by
      have hpsd : ((U : Matrix d d ℂ)ᴴ * ρ.m * (U : Matrix d d ℂ)).PosSemidef :=
        ρ.psd.conjTranspose_mul_mul_same (U : Matrix d d ℂ)
      exact (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := a))).1)
    (by
      rw [← Complex.re_sum]
      change Complex.re ((U : Matrix d d ℂ)ᴴ * ρ.m * (U : Matrix d d ℂ)).trace = 1
      have hU : (U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp U.2
      rw [Matrix.trace_mul_comm ((U : Matrix d d ℂ)ᴴ * ρ.m) _, ← Matrix.mul_assoc, hU,
        Matrix.one_mul, ρ.tr', Complex.one_re])

lemma spectralDistK_npow {d : Type*} [Fintype d] [DecidableEq d] {K : ℕ}
    (U : Matrix.unitaryGroup d ℂ) (ρ : MState d) :
    spectralDistK U (ρ ⊗ᴹ^ K) = probProdPi (fun _ : Fin K => spectralDist1 U ρ) := by
  ext a
  change Complex.re (((Matrix.piProd (fun _ : Fin K => (U : Matrix d d ℂ)))ᴴ * (ρ ⊗ᴹ^ K).m *
      Matrix.piProd (fun _ : Fin K => (U : Matrix d d ℂ))) a a) =
    ∏ j : Fin K, Complex.re (((U : Matrix d d ℂ)ᴴ * ρ.m * (U : Matrix d d ℂ)) (a j) (a j))
  have hprod : (Matrix.piProd (fun _ : Fin K => (U : Matrix d d ℂ)))ᴴ * (ρ ⊗ᴹ^ K).m *
      Matrix.piProd (fun _ : Fin K => (U : Matrix d d ℂ)) =
      Matrix.piProd (fun _ : Fin K => (U : Matrix d d ℂ)ᴴ * ρ.m * (U : Matrix d d ℂ)) := by
    rw [piProd_conjTranspose, npow_m_eq_piProd,
      piProd_mul (d := fun _ : Fin K => d), piProd_mul (d := fun _ : Fin K => d)]
  rw [hprod, piProd_apply]
  have hreal : ∀ j : Fin K,
      ((U : Matrix d d ℂ)ᴴ * ρ.m * (U : Matrix d d ℂ)) (a j) (a j) =
        ((Complex.re (((U : Matrix d d ℂ)ᴴ * ρ.m * (U : Matrix d d ℂ)) (a j) (a j)) : ℝ) : ℂ) := by
    intro j
    have hpsd : ((U : Matrix d d ℂ)ᴴ * ρ.m * (U : Matrix d d ℂ)).PosSemidef :=
      ρ.psd.conjTranspose_mul_mul_same (U : Matrix d d ℂ)
    have hdiag := hpsd.diag_nonneg (i := a j)
    exact Complex.ext rfl (by simp [(Complex.nonneg_iff.mp hdiag).2])
  have hrew : ∏ j : Fin K, ((U : Matrix d d ℂ)ᴴ * ρ.m * (U : Matrix d d ℂ)) (a j) (a j) =
      ((∏ j : Fin K, Complex.re (((U : Matrix d d ℂ)ᴴ * ρ.m * (U : Matrix d d ℂ)) (a j) (a j)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun j _ => hreal j
  rw [hrew, Complex.ofReal_re]

/-- Exact 5-line orthogonal-monomial variance identity (`app_signs.tex` L70–74):
    for i.i.d. centered `f` under `ν` with second moment `v = E[f^2]`,
    `E[(∏ (1 + f_j) - 1 - ∑ f_j)^2] = (1 + v)^K - 1 - K * v`. -/
lemma prod_minus_lin_sq_expect {d : Type*} [Fintype d] {K : ℕ}
    (ν : ProbDistribution d) (f : d → ℝ) (hzero : probExpect ν f = 0) :
    let v := probExpect ν (fun x => (f x) ^ 2)
    probExpect (probProdPi (fun _ : Fin K => ν))
      (fun a => ((∏ j : Fin K, (1 + f (a j))) - 1 - ∑ j : Fin K, f (a j)) ^ 2) =
      (1 + v) ^ K - 1 - (K : ℝ) * v := by
  intro v
  let P : (Fin K → d) → ℝ := fun a => ∏ j : Fin K, (1 + f (a j))
  let S : (Fin K → d) → ℝ := fun a => ∑ j : Fin K, f (a j)
  let π := probProdPi (fun _ : Fin K => ν)
  have h1f : probExpect ν (fun x => 1 + f x) = 1 := by
    rw [probExpect_add, probExpect_const, hzero, add_zero]
  have h1f2 : probExpect ν (fun x => (1 + f x) ^ 2) = 1 + v := by
    have : (fun x => (1 + f x) ^ 2) = fun x => 1 + 2 * f x + (f x) ^ 2 := by funext x; ring
    rw [this, probExpect_add, probExpect_add, probExpect_const, probExpect_smul, hzero]
    change 1 + 2 * 0 + v = 1 + v; ring
  have hf1f : probExpect ν (fun x => f x * (1 + f x)) = v := by
    have : (fun x => f x * (1 + f x)) = fun x => f x + (f x) ^ 2 := by funext x; ring
    rw [this, probExpect_add, hzero, zero_add]
  have hEP : probExpect π P = 1 := by
    dsimp only [π, P]
    rw [probExpect_prodPi_prod (g := fun _ x => 1 + f x)]; simp [h1f]
  have hEP2 : probExpect π (fun a => (P a) ^ 2) = (1 + v) ^ K := by
    have hrew : (fun a => (P a) ^ 2) = fun a => ∏ j : Fin K, (1 + f (a j)) ^ 2 := by
      funext a; simp [P, Finset.prod_pow]
    rw [hrew]
    dsimp only [π]
    rw [probExpect_prodPi_prod (g := fun _ x => (1 + f x) ^ 2)]
    simp [h1f2]
  have hES : probExpect π S = 0 := by
    simp only [S, probExpect, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hcoord : (fun a : Fin K → d => f (a j)) =
        fun a => ∏ k : Fin K, if k = j then f (a k) else 1 := by
      funext a
      rw [Finset.prod_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · simp
    change probExpect π (fun a => f (a j)) = 0
    rw [hcoord]
    dsimp only [π]
    rw [probExpect_prodPi_prod (g := fun k x => if k = j then f x else 1)]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [hzero]
  have hES2 : probExpect π (fun a => (S a) ^ 2) = (K : ℝ) * v := by
    have hsq : (fun a => (S a) ^ 2) = fun a => ∑ j : Fin K, ∑ k : Fin K, f (a j) * f (a k) := by
      funext a
      simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsq]
    simp only [probExpect, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin K,
        ∑ a : Fin K → d, ∑ k : Fin K, (π a : ℝ) * (f (a j) * f (a k)) = v := by
      intro j
      rw [Finset.sum_comm, Finset.sum_eq_single j]
      · have hcoord : (fun a : Fin K → d => f (a j) * f (a j)) =
            fun a => ∏ r : Fin K, if r = j then (f (a r)) ^ 2 else 1 := by
          funext a
          rw [Finset.prod_eq_single j]
          · simp [sq]
          · intro r _ hrj; simp [hrj]
          · simp
        change probExpect π (fun a => f (a j) * f (a j)) = v
        rw [hcoord]
        dsimp only [π]
        rw [probExpect_prodPi_prod (g := fun r x => if r = j then (f x) ^ 2 else 1), Finset.prod_eq_single j]
        · simp [v]
        · intro r _ hrj; simp [hrj, probExpect_const]
        · simp
      · intro k _ hkj
        have hcoord : (fun a : Fin K → d => f (a j) * f (a k)) =
            fun a => ∏ r : Fin K, if r = j then f (a r) else if r = k then f (a r) else 1 := by
          funext a
          have hsub : ({j, k} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.prod_subset hsub]
          · rw [Finset.prod_pair (Ne.symm hkj)]
            simp [hkj]
          · intro r _ hr
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
            simp [hr.1, hr.2]
        change probExpect π (fun a => f (a j) * f (a k)) = 0
        rw [hcoord]
        dsimp only [π]
        rw [probExpect_prodPi_prod (g := fun r x => if r = j then f x else if r = k then f x else 1)]
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [hzero]
      · simp
    simp_rw [hterm]
    simp
  have hEPS : probExpect π (fun a => P a * S a) = (K : ℝ) * v := by
    have hmul : (fun a => P a * S a) =
        fun a => ∑ j : Fin K, ∏ k : Fin K, if k = j then f (a k) * (1 + f (a k)) else 1 + f (a k) := by
      funext a
      simp only [P, S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun k => if k = j then f (a k) * (1 + f (a k)) else 1 + f (a k)) (Finset.mem_univ j)]
      simp only [↓reduceIte]
      have herase : ∏ k ∈ Finset.univ.erase j, (if k = j then f (a k) * (1 + f (a k)) else 1 + f (a k)) =
          ∏ k ∈ Finset.univ.erase j, (1 + f (a k)) :=
        Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
      rw [herase]; ring
    rw [hmul]
    simp only [probExpect, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin K,
        ∑ a : Fin K → d, (π a : ℝ) *
          ∏ k : Fin K, (if k = j then f (a k) * (1 + f (a k)) else 1 + f (a k)) = v := by
      intro j
      change probExpect π (fun a => ∏ k : Fin K, if k = j then f (a k) * (1 + f (a k)) else 1 + f (a k)) = v
      dsimp only [π]
      rw [probExpect_prodPi_prod (g := fun k x => if k = j then f x * (1 + f x) else 1 + f x),
        Finset.prod_eq_single j]
      · simp [hf1f]
      · intro k _ hkj; simp [hkj, h1f]
      · simp
    simp_rw [hterm]
    simp
  have hexp : (fun a => (P a - 1 - S a) ^ 2) =
      fun a => (P a) ^ 2 + 1 + (S a) ^ 2 + (-2) * P a + (-2) * (P a * S a) + 2 * S a := by
    funext a; ring
  change probExpect π (fun a => (P a - 1 - S a) ^ 2) = _
  rw [hexp, probExpect_add, probExpect_add, probExpect_add, probExpect_add, probExpect_add,
    probExpect_const, probExpect_smul, probExpect_smul, probExpect_smul,
    hEP2, hES2, hEP, hEPS, hES]
  ring

/-- **Single-block Pauli-sign KL batch bound (`eq:sign-kl-batch`, `app_signs.tex` L45):**
    For `m ≥ 1` pairwise anticommuting Paulis with `m b^2 ≤ 1/4` and ANY `K`-copy POVM `Λ`,
    `∑_{i : Fin m} D(Λ(ρ_s^{⊗ K}) ‖ Λ(ρ_{s^i}^{⊗ K})) ≤ 8896 * b^2 * K * min(K, m)`. -/
theorem sign_kl_batch_bound {m K M_out : ℕ} (hm : 1 ≤ m) {b : ℝ}
    (hb0 : 0 < b) (hbm : (m : ℝ) * b ^ 2 ≤ 1 / 4)
    (s : Fin m → Bool)
    (Λ : POVM (Fin M_out) (Fin K → QubitVec ((m + 1) / 2))) :
    let ρ := blockPauliState m b hbm s
    let ρi := fun i : Fin m => blockPauliState m b hbm (Function.update s i (!s i))
    ∑ i : Fin m, klDiv (Λ.measure (ρ ⊗ᴹ^ K)) (Λ.measure (ρi i ⊗ᴹ^ K)) ≤
      8896 * b ^ 2 * (K : ℝ) * min (K : ℝ) (m : ℝ) := by
  classical
  intro ρ ρi
  set p := Λ.measure (ρ ⊗ᴹ^ K)
  set q := fun i : Fin m => Λ.measure (ρi i ⊗ᴹ^ K)
  have hρ_pd : ρ.m.PosDef := blockPauliState_posDef m b hbm s
  have hρi_pd : ∀ i : Fin m, (ρi i).m.PosDef := fun i =>
    blockPauliState_posDef m b hbm (Function.update s i (!s i))
  have hac : ∀ i : Fin m, AbsCont p (q i) :=
    fun i => absCont_measure_of_posDef Λ _ _ (npow_posDef (hρi_pd i) K)
  have hac_rev : ∀ i : Fin m, AbsCont (q i) p :=
    fun i => absCont_measure_of_posDef Λ _ _ (npow_posDef hρ_pd K)
  -- Helper: outcome state `A_y` for `y` with `p y > 0`, defaulting to `ρ ⊗ᴹ^ K` if `p y = 0`.
  let A : Fin M_out → MState (Fin K → QubitVec ((m + 1) / 2)) := fun y =>
    if hy : 0 < (p y : ℝ) then outcomeStateK ρ (Λ.mats y) (Λ.nonneg y) hy else ρ ⊗ᴹ^ K
  -- Sum of `p y • A y = ρ ⊗ᴹ^ K`.
  have hA_avg : ∑ y : Fin M_out, ((p y : ℝ) : ℂ) • (A y).m = (ρ ⊗ᴹ^ K).m := by
    let S : Matrix (Fin K → QubitVec ((m + 1) / 2)) _ ℂ :=
      Matrix.piProd (fun _ : Fin K => ρ.M.sqrt.mat)
    have hSsq : S * S = (ρ ⊗ᴹ^ K).m := by
      rw [piProd_mul (d := fun _ : Fin K => QubitVec ((m + 1) / 2)), npow_m_eq_piProd]
      exact congrArg Matrix.piProd (funext fun _ => HermitianMat.sqrt_sq ρ.nonneg)
    have hterm : ∀ y : Fin M_out, ((p y : ℝ) : ℂ) • (A y).m = S * (Λ.mats y).mat * S := by
      intro y
      by_cases hy : 0 < (p y : ℝ)
      · simp only [A, hy, ↓reduceDIte]
        change ((p y : ℝ) : ℂ) • (((p y : ℝ)⁻¹ : ℝ) : ℂ) • (S * (Λ.mats y).mat * S) = _
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hy.ne', Complex.ofReal_one, one_smul]
      · have hp0 : (p y : ℝ) = 0 := le_antisymm (not_lt.mp hy) (prob_nonneg p y)
        rw [hp0, Complex.ofReal_zero, zero_smul]
        -- Since `ρ ⊗ᴹ^ K` is `PosDef` and `p y = 0`, `Λ.mats y = 0`.
        have htr0 : ((Λ.mats y).mat * (ρ ⊗ᴹ^ K).m).trace = 0 := by
          have hc := HermitianMat.inner_eq_trace_rc (Λ.mats y) (ρ ⊗ᴹ^ K).M
          have h0 : ⟪Λ.mats y, (ρ ⊗ᴹ^ K).M⟫ = 0 := hp0
          change ((Λ.mats y).mat * (ρ ⊗ᴹ^ K).M.mat).trace = 0
          rw [← hc, h0]; simp
        have hSES_psd : (S * (Λ.mats y).mat * S).PosSemidef := by
          have hSH : Sᴴ = S := by
            rw [piProd_conjTranspose]
            exact congrArg Matrix.piProd (funext fun _ => ρ.M.sqrt.H)
          simpa [hSH] using (HermitianMat.zero_le_iff.mp (Λ.nonneg y)).conjTranspose_mul_mul_same S
        have hSES_tr : (S * (Λ.mats y).mat * S).trace = 0 := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hSsq, Matrix.trace_mul_comm]; exact htr0
        exact ((Matrix.PosSemidef.trace_zero_iff hSES_psd).mp hSES_tr).symm
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, ← HermitianMat.mat_finset_sum,
      Λ.normalized, HermitianMat.mat_one, Matrix.mul_one, hSsq]
  -- Perturbation operators `X_i`, eigenbases `U_i`, eigenvalues `ev_i`, spectral laws `μ_{i, y}` and `ν_i`.
  let X : Fin m → HermitianMat (QubitVec ((m + 1) / 2)) ℂ := blockPertOp m b hbm s
  let U : Fin m → Matrix.unitaryGroup (QubitVec ((m + 1) / 2)) ℂ := fun i => (X i).H.eigenvectorUnitary
  let ev : Fin m → QubitVec ((m + 1) / 2) → ℝ := fun i => (X i).H.eigenvalues
  let μ : Fin m → Fin M_out → ProbDistribution (Fin K → QubitVec ((m + 1) / 2)) :=
    fun i y => spectralDistK (U i) (A y)
  let ν : Fin m → ProbDistribution (QubitVec ((m + 1) / 2)) :=
    fun i => spectralDist1 (U i) ρ
  let r : Fin m → Fin M_out → ℝ := fun i y => (q i y : ℝ) / (p y : ℝ)
  let t : Fin m → Fin M_out → ℝ := fun i y =>
    probExpect (μ i y) (fun a => ∑ j : Fin K, ev i (a j))
  -- Key properties of `ev i`, `ν i`, `μ i y`, `r i y`, `t i y`.
  have hev_ge : ∀ i a, -(2 / 3 : ℝ) ≤ ev i a := fun i a => blockPertOp_eigenvalue_ge hbm s i a
  have hev_abs : ∀ i a, |ev i a| ≤ 4 * b := fun i a => by
    open scoped Matrix.Norms.L2Operator in
    exact (hermitian_eigenvalues_abs_le_l2_opNorm (X i).H a).trans (blockPertOp_norm_le hb0 hbm s i)
  have hev_sq : ∀ i a, (ev i a) ^ 2 ≤ 16 * b ^ 2 := fun i a => by
    have h4b : (0 : ℝ) < 4 * b := by positivity
    have hle : |ev i a| ≤ |4 * b| := by rw [abs_of_pos h4b]; exact hev_abs i a
    have := sq_le_sq.mpr hle
    linarith [show (4 * b) ^ 2 = 16 * b ^ 2 by ring]
  -- Marginal averaging: `∑_y p y * μ_{i, y}(a) = (probProdPi (fun _ => ν i)) a`.
  have hμ_avg : ∀ (i : Fin m) (a : Fin K → QubitVec ((m + 1) / 2)),
      ∑ y : Fin M_out, (p y : ℝ) * (μ i y a : ℝ) =
        (probProdPi (fun _ : Fin K => ν i) a : ℝ) := by
    intro i a
    rw [← spectralDistK_npow (U i) ρ]
    let UK : Matrix (Fin K → QubitVec ((m + 1) / 2)) _ ℂ :=
      Matrix.piProd (fun _ : Fin K => (U i : Matrix _ _ ℂ))
    change ∑ y : Fin M_out, (p y : ℝ) * Complex.re ((UKᴴ * (A y).m * UK) a a) =
      Complex.re ((UKᴴ * (ρ ⊗ᴹ^ K).m * UK) a a)
    have hlhs : ∑ y : Fin M_out, (p y : ℝ) * Complex.re ((UKᴴ * (A y).m * UK) a a) =
        Complex.re ((UKᴴ * (∑ y : Fin M_out, ((p y : ℝ) : ℂ) • (A y).m) * UK) a a) := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hlhs, hA_avg]
  -- Expectation under `ν i`: `E[ev i] = 0` and `E[(ev i)^2] ≤ 16 b^2`.
  have hν_mean : ∀ i : Fin m, probExpect (ν i) (ev i) = 0 := by
    intro i
    let Ui : Matrix (QubitVec ((m + 1) / 2)) (QubitVec ((m + 1) / 2)) ℂ := U i
    have hXspec : (X i).mat = Ui * Matrix.diagonal (RCLike.ofReal ∘ ev i) * Uiᴴ := by
      simpa [Ui, U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using (X i).H.spectral_theorem
    have htr : (Uiᴴ * ρ.m * Ui * Matrix.diagonal (RCLike.ofReal ∘ ev i)).trace = (ρ.m * (X i).mat).trace := by
      rw [hXspec]
      calc (Uiᴴ * ρ.m * Ui * Matrix.diagonal (RCLike.ofReal ∘ ev i)).trace
          = (Uiᴴ * (ρ.m * Ui * Matrix.diagonal (RCLike.ofReal ∘ ev i))).trace := by simp [Matrix.mul_assoc]
        _ = ((ρ.m * Ui * Matrix.diagonal (RCLike.ofReal ∘ ev i)) * Uiᴴ).trace := Matrix.trace_mul_comm _ _
        _ = (ρ.m * (Ui * Matrix.diagonal (RCLike.ofReal ∘ ev i) * Uiᴴ)).trace := by simp [Matrix.mul_assoc]
    have hre : probExpect (ν i) (ev i) = ρ.exp_val (X i) := by
      change ∑ a : QubitVec ((m + 1) / 2), Complex.re ((Uiᴴ * ρ.m * Ui) a a) * ev i a =
        Complex.re (ρ.m * (X i).mat).trace
      rw [← htr]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Function.comp_apply,
        Complex.coe_algebraMap, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre]
    exact blockPertOp_exp_val_ref_zero hbm s i
  have hν_var : ∀ i : Fin m, probExpect (ν i) (fun a => (ev i a) ^ 2) ≤ 16 * b ^ 2 := by
    intro i
    calc probExpect (ν i) (fun a => (ev i a) ^ 2)
        ≤ probExpect (ν i) (fun _ => 16 * b ^ 2) := probExpect_mono _ (hev_sq i)
      _ = 16 * b ^ 2 := probExpect_const _ _
  -- Likelihood ratio `r i y = E_{μ i y}[∏ j, (1 + ev i (a j))]` whenever `p y > 0`.
  have hr_eq : ∀ (i : Fin m) (y : Fin M_out), 0 < (p y : ℝ) →
      r i y = probExpect (μ i y) (fun a => ∏ j : Fin K, (1 + ev i (a j))) := by
    intro i y hy
    let Ui : Matrix (QubitVec ((m + 1) / 2)) (QubitVec ((m + 1) / 2)) ℂ := U i
    have hlr := outcomeStateK_likelihood_ratio ρ (ρi i) hρ_pd (Λ.mats y) (Λ.nonneg y) hy
    change r i y = _
    have hr_def : r i y = ⟪Λ.mats y, (ρi i ⊗ᴹ^ K).M⟫ / ⟪Λ.mats y, (ρ ⊗ᴹ^ K).M⟫ := rfl
    rw [hr_def, hlr]
    have hR : (ρ.M⁻¹).sqrt.mat * (ρi i).m * (ρ.M⁻¹).sqrt.mat =
        Ui * Matrix.diagonal (fun a => ((1 + ev i a : ℝ) : ℂ)) * Uiᴴ := by
      rw [← blockPertOp_one_add m b hbm s i]
      have hXspec : (X i).mat = Ui * Matrix.diagonal (RCLike.ofReal ∘ ev i) * Uiᴴ := by
        simpa [Ui, U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using (X i).H.spectral_theorem
      have hUU : Ui * Uiᴴ = 1 := by
        simpa [Ui, Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff (A := Ui)).mp (U i).2
      change 1 + (X i).mat = _
      rw [hXspec]
      have h1 : (1 : Matrix (QubitVec ((m + 1) / 2)) _ ℂ) =
          Ui * Matrix.diagonal (fun _ => (1 : ℂ)) * Uiᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
      conv_lhs => rw [h1]
      rw [← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext u v
      by_cases huv : u = v <;> simp [huv]
    let UK : Matrix (Fin K → QubitVec ((m + 1) / 2)) _ ℂ := Matrix.piProd (fun _ : Fin K => Ui)
    let Dprod : Matrix (Fin K → QubitVec ((m + 1) / 2)) _ ℂ :=
      Matrix.diagonal (fun a : Fin K → QubitVec ((m + 1) / 2) =>
        ((∏ j : Fin K, (1 + ev i (a j)) : ℝ) : ℂ))
    have hpiR : Matrix.piProd (fun _ : Fin K => (ρ.M⁻¹).sqrt.mat * (ρi i).m * (ρ.M⁻¹).sqrt.mat) =
        UK * Dprod * UKᴴ := by
      simp_rw [hR]
      rw [← piProd_mul (d := fun _ : Fin K => QubitVec ((m + 1) / 2)),
        ← piProd_mul (d := fun _ : Fin K => QubitVec ((m + 1) / 2)), ← piProd_conjTranspose]
      congr 2
      ext a₁ a₂
      simp only [Dprod, Matrix.piProd, Matrix.of_apply, Matrix.diagonal_apply, Complex.ofReal_prod]
      by_cases h : a₁ = a₂
      · subst h; simp
      · rw [ite_eq_right_iff.mpr fun hc => (h hc).elim]
        have hex : ∃ j : Fin K, a₁ j ≠ a₂ j := by
          by_contra hall; push Not at hall; exact h (funext hall)
        rcases hex with ⟨j, hj⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    rw [hpiR]
    have hAeq : outcomeStateK ρ (Λ.mats y) (Λ.nonneg y) hy = A y := by simp only [A, hy, ↓reduceDIte]
    rw [hAeq]
    have htr_eq : ((A y).m * (UK * Dprod * UKᴴ)).trace = (UKᴴ * (A y).m * UK * Dprod).trace := by
      calc ((A y).m * (UK * Dprod * UKᴴ)).trace
          = (((A y).m * UK * Dprod) * UKᴴ).trace := by simp [Matrix.mul_assoc]
        _ = (UKᴴ * ((A y).m * UK * Dprod)).trace := Matrix.trace_mul_comm _ _
        _ = (UKᴴ * (A y).m * UK * Dprod).trace := by simp [Matrix.mul_assoc]
    rw [htr_eq]
    simp only [Dprod, probExpect, μ, spectralDistK, ProbDistribution.mk', ProbDistribution.funlike_apply,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rfl
  -- Linear term `t i y = ∑ j, (marginalStateK (A y) j).exp_val (X i)`, hence `∑_i t_{i, y}^2 ≤ 16 b^2 K^2`.
  have ht_eq : ∀ (i : Fin m) (y : Fin M_out),
      t i y = ∑ j : Fin K, (marginalStateK (A y) j).exp_val (X i) := by
    intro i y
    let Ui : Matrix (QubitVec ((m + 1) / 2)) (QubitVec ((m + 1) / 2)) ℂ := U i
    let UK : Matrix (Fin K → QubitVec ((m + 1) / 2)) _ ℂ := Matrix.piProd (fun _ : Fin K => Ui)
    have hXspec : (X i).mat = Ui * Matrix.diagonal (RCLike.ofReal ∘ ev i) * Uiᴴ := by
      simpa [Ui, U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using (X i).H.spectral_theorem
    have hUU : Ui * Uiᴴ = 1 := by
      simpa [Ui, Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff (A := Ui)).mp (U i).2
    have hsite_eq : ∀ j : Fin K,
        siteOpK (X i).mat j = UK * Matrix.diagonal (fun a : Fin K → QubitVec ((m + 1) / 2) =>
          ((ev i (a j) : ℝ) : ℂ)) * UKᴴ := by
      intro j
      have h1 : ∀ k : Fin K, (if k = j then (X i).mat else 1) =
          Ui * (if k = j then Matrix.diagonal (RCLike.ofReal ∘ ev i) else 1) * Uiᴴ := by
        intro k
        by_cases hkj : k = j
        · subst hkj; simpa using hXspec
        · simp [hkj, hUU]
      unfold siteOpK
      simp_rw [h1]
      rw [← piProd_mul (d := fun _ : Fin K => QubitVec ((m + 1) / 2)),
        ← piProd_mul (d := fun _ : Fin K => QubitVec ((m + 1) / 2)), ← piProd_conjTranspose]
      congr 2
      ext a₁ a₂
      simp only [Matrix.piProd, Matrix.of_apply, Matrix.diagonal_apply]
      by_cases ha : a₁ = a₂
      · subst ha
        rw [ite_eq_left_iff.mpr fun h => (h rfl).elim]
        rw [Finset.prod_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · simp
      · rw [ite_eq_right_iff.mpr fun h => (ha h).elim]
        have hex : ∃ k : Fin K, a₁ k ≠ a₂ k := by
          by_contra hall; push Not at hall; exact ha (funext hall)
        rcases hex with ⟨k, hk⟩
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        by_cases hkj : k = j
        · subst hkj; simp [hk]
        · simp [hkj, hk]
    simp only [t, probExpect, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    let Dj : Matrix (Fin K → QubitVec ((m + 1) / 2)) _ ℂ :=
      Matrix.diagonal (fun a : Fin K → QubitVec ((m + 1) / 2) => ((ev i (a j) : ℝ) : ℂ))
    rw [exp_val_marginalStateK, hsite_eq j]
    have htr_eq : ((A y).m * (UK * Dj * UKᴴ)).trace = (UKᴴ * (A y).m * UK * Dj).trace := by
      calc ((A y).m * (UK * Dj * UKᴴ)).trace
          = (((A y).m * UK * Dj) * UKᴴ).trace := by simp [Matrix.mul_assoc]
        _ = (UKᴴ * ((A y).m * UK * Dj)).trace := Matrix.trace_mul_comm _ _
        _ = (UKᴴ * (A y).m * UK * Dj).trace := by simp [Matrix.mul_assoc]
    change _ = Complex.re ((A y).m * (UK * Dj * UKᴴ)).trace
    rw [htr_eq]
    simp only [Dj, μ, spectralDistK, ProbDistribution.mk', ProbDistribution.funlike_apply,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rfl
  have ht_sq_sum : ∀ y : Fin M_out, ∑ i : Fin m, (t i y) ^ 2 ≤ 16 * b ^ 2 * (K : ℝ) ^ 2 := by
    intro y
    simp_rw [ht_eq]
    calc ∑ i : Fin m, (∑ j : Fin K, (marginalStateK (A y) j).exp_val (X i)) ^ 2
        ≤ ∑ i : Fin m, (K : ℝ) * ∑ j : Fin K, ((marginalStateK (A y) j).exp_val (X i)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          let f : Fin K → ℝ := fun j => (marginalStateK (A y) j).exp_val (X i)
          have hnn : (0 : ℝ) ≤ ∑ j : Fin K, ∑ k : Fin K, (f j - f k) ^ 2 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hexp : ∑ j : Fin K, ∑ k : Fin K, (f j - f k) ^ 2 =
              2 * (K : ℝ) * (∑ j : Fin K, (f j) ^ 2) - 2 * (∑ j : Fin K, f j) ^ 2 := by
            simp only [sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hmul : ∑ j : Fin K, ∑ k : Fin K, 2 * f j * f k = 2 * (∑ j : Fin K, f j) ^ 2 := by
              simp only [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
            have hsum1 : ∑ j : Fin K, (K : ℝ) * (f j) ^ 2 = (K : ℝ) * ∑ j : Fin K, (f j) ^ 2 :=
              (Finset.mul_sum Finset.univ _ (K : ℝ)).symm
            rw [hmul, hsum1]; ring
          linarith
      _ = (K : ℝ) * ∑ j : Fin K, ∑ i : Fin m, ((marginalStateK (A y) j).exp_val (X i)) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (K : ℝ) * ∑ _j : Fin K, (16 * b ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
          exact Finset.sum_le_sum fun j _ => blockPertOp_exp_val_sq_sum_le hb0 hbm s _
      _ = 16 * b ^ 2 * (K : ℝ) ^ 2 := by simp; ring
  -- Pointwise log upper bound: for `p y > 0`, `-log (r i y) ≤ -t i y + 24 * K * b^2`.
  have hneg_log_le : ∀ (i : Fin m) (y : Fin M_out), 0 < (p y : ℝ) →
      -Real.log (r i y) ≤ -t i y + 24 * (K : ℝ) * b ^ 2 := by
    intro i y hy
    rw [hr_eq i y hy]
    have hpos_prod : ∀ a : Fin K → QubitVec ((m + 1) / 2), 0 < ∏ j : Fin K, (1 + ev i (a j)) :=
      fun a => Finset.prod_pos fun j _ => by linarith [hev_ge i (a j)]
    have hjens := neg_log_probExpect_le (μ i y) (fun a => ∏ j : Fin K, (1 + ev i (a j))) hpos_prod
    have hpt : ∀ a : Fin K → QubitVec ((m + 1) / 2), -Real.log (∏ j : Fin K, (1 + ev i (a j))) ≤
        -(∑ j : Fin K, ev i (a j)) + 24 * (K : ℝ) * b ^ 2 := by
      intro a
      rw [Real.log_prod (fun j _ => by linarith [hev_ge i (a j)]), ← Finset.sum_neg_distrib]
      calc ∑ j : Fin K, (-Real.log (1 + ev i (a j)))
          ≤ ∑ j : Fin K, (-ev i (a j) + (3 / 2 : ℝ) * (ev i (a j)) ^ 2) :=
            Finset.sum_le_sum fun j _ => neg_log_one_add_le (hev_ge i (a j))
        _ ≤ ∑ j : Fin K, (-ev i (a j) + 24 * b ^ 2) :=
            Finset.sum_le_sum fun j _ => by linarith [hev_sq i (a j)]
        _ = -(∑ j : Fin K, ev i (a j)) + 24 * (K : ℝ) * b ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc -Real.log (probExpect (μ i y) (fun a => ∏ j : Fin K, (1 + ev i (a j))))
        ≤ probExpect (μ i y) (fun a => -Real.log (∏ j : Fin K, (1 + ev i (a j)))) := hjens
      _ ≤ probExpect (μ i y) (fun a => -(∑ j : Fin K, ev i (a j)) + 24 * (K : ℝ) * b ^ 2) :=
          probExpect_mono _ hpt
      _ = -t i y + 24 * (K : ℝ) * b ^ 2 := by
          rw [probExpect_add, probExpect_const]
          have hneg : probExpect (μ i y) (fun a : Fin K → QubitVec ((m + 1) / 2) => -(∑ j : Fin K, ev i (a j))) = -t i y := by
            have : (fun a : Fin K → QubitVec ((m + 1) / 2) => -(∑ j : Fin K, ev i (a j))) =
                fun a => (-1 : ℝ) * (∑ j : Fin K, ev i (a j)) := by
              funext a; ring
            rw [this, probExpect_smul]; change (-1 : ℝ) * t i y = -t i y; ring
          rw [hneg]
  -- Mean of `t i y` over `y ~ p` is `0`.
  have ht_mean_zero : ∀ i : Fin m, probExpect p (t i) = 0 := by
    intro i
    have h1 : probExpect p (t i) = ∑ y : Fin M_out, ∑ a : Fin K → QubitVec ((m + 1) / 2),
        (p y : ℝ) * ((μ i y a : ℝ) * ∑ j : Fin K, ev i (a j)) := by
      unfold probExpect
      refine Finset.sum_congr rfl fun y _ => Finset.mul_sum _ _ _
    rw [h1, Finset.sum_comm]
    have hrew : ∑ a : Fin K → QubitVec ((m + 1) / 2),
        ∑ y : Fin M_out, (p y : ℝ) * ((μ i y a : ℝ) * ∑ j : Fin K, ev i (a j)) =
        probExpect (probProdPi (fun _ : Fin K => ν i)) (fun a => ∑ j : Fin K, ev i (a j)) := by
      unfold probExpect
      refine Finset.sum_congr rfl fun a _ => ?_
      have h2 : ∀ y, (p y : ℝ) * ((μ i y a : ℝ) * ∑ j : Fin K, ev i (a j)) =
          ((p y : ℝ) * (μ i y a : ℝ)) * ∑ j : Fin K, ev i (a j) := fun y => by ring
      simp_rw [h2, ← Finset.sum_mul, hμ_avg i a]
    rw [hrew]
    simp only [probExpect, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hcoord : (fun a : Fin K → QubitVec ((m + 1) / 2) => ev i (a j)) =
        fun a => ∏ k : Fin K, if k = j then ev i (a k) else 1 := by
      funext a
      rw [Finset.prod_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · simp
    change probExpect (probProdPi (fun _ : Fin K => ν i)) (fun a => ev i (a j)) = 0
    rw [hcoord, probExpect_prodPi_prod (g := fun k x => if k = j then ev i x else 1)]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [hν_mean i]
  -- Split into `m ≤ K` (direct Jensen bound) and `K < m` (clipped KL + orthogonal moments).
  by_cases hKm : m ≤ K
  · have hmin : min (K : ℝ) (m : ℝ) = (m : ℝ) := min_eq_right (by exact_mod_cast hKm)
    rw [hmin]
    have hper : ∀ i : Fin m, klDiv p (q i) ≤ 24 * (K : ℝ) * b ^ 2 := by
      intro i
      have hkl_le : klDiv p (q i) ≤ probExpect p (fun y => -t i y + 24 * (K : ℝ) * b ^ 2) := by
        unfold klDiv probExpect
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hp0 : (p y : ℝ) = 0
        · simp [hp0]
        · have hy : 0 < (p y : ℝ) := lt_of_le_of_ne (prob_nonneg p y) (Ne.symm hp0)
          have hqne : (q i y : ℝ) ≠ 0 := fun h0 => hp0 (hac i y h0)
          have hqpos : 0 < (q i y : ℝ) := lt_of_le_of_ne (prob_nonneg (q i) y) (Ne.symm hqne)
          rw [ite_eq_right_iff.mpr fun h => (hp0 h).elim]
          have hlog : Real.log ((p y : ℝ) / (q i y : ℝ)) = -Real.log (r i y) := by
            dsimp [r]; rw [Real.log_div hy.ne' hqpos.ne', Real.log_div hqpos.ne' hy.ne']; ring
          rw [hlog]
          exact mul_le_mul_of_nonneg_left (hneg_log_le i y hy) hy.le
      have hexp : probExpect p (fun y => -t i y + 24 * (K : ℝ) * b ^ 2) = 24 * (K : ℝ) * b ^ 2 := by
        rw [probExpect_add, probExpect_const]
        have : (fun y => -t i y) = fun y => (-1 : ℝ) * t i y := by funext y; ring
        rw [this, probExpect_smul, ht_mean_zero i]; ring
      linarith
    calc ∑ i : Fin m, klDiv p (q i)
        ≤ ∑ _i : Fin m, (24 * (K : ℝ) * b ^ 2) := Finset.sum_le_sum fun i _ => hper i
      _ = 24 * b ^ 2 * (K : ℝ) * (m : ℝ) := by simp; ring
      _ ≤ 8896 * b ^ 2 * (K : ℝ) * (m : ℝ) := by
          have : 0 ≤ b ^ 2 * (K : ℝ) * (m : ℝ) := by positivity
          linarith
  · push Not at hKm
    have hmin : min (K : ℝ) (m : ℝ) = (K : ℝ) := min_eq_left (by exact_mod_cast hKm.le)
    rw [hmin]
    have hKb2 : (K : ℝ) * b ^ 2 ≤ 1 / 4 := by
      have hKm' : (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast hKm.le
      nlinarith [sq_nonneg b]
    -- Per-`i` bound via `kl_clipped_bound` with `f = r i`.
    have hper : ∀ i : Fin m, klDiv p (q i) ≤
        8 * probExpect p (fun y => (t i y) ^ 2) + 35072 * (K : ℝ) ^ 2 * b ^ 4 := by
      intro i
      have hclip := kl_clipped_bound (hac i) (r i) (fun y hp0 => by
        refine ⟨div_nonneg (prob_nonneg (q i) y) (prob_nonneg p y), le_rfl⟩)
      -- `probExpect p (r i) = 1` (since `q i ≪ p`!).
      have hEr : probExpect p (r i) = 1 := by
        unfold probExpect
        have hterm : ∀ y : Fin M_out, (p y : ℝ) * r i y = (q i y : ℝ) := by
          intro y
          by_cases hp0 : (p y : ℝ) = 0
          · rw [hp0, zero_mul, hac_rev i y hp0]
          · dsimp [r]; exact mul_div_cancel₀ _ hp0
        simp_rw [hterm]
        exact (q i).normalized
      -- Bound `E[(r i - 1 - t i)^2] ≤ 8192 K^2 b^4`.
      have hrem : probExpect p (fun y => (r i y - 1 - t i y) ^ 2) ≤ 8192 * (K : ℝ) ^ 2 * b ^ 4 := by
        let Z : (Fin K → QubitVec ((m + 1) / 2)) → ℝ :=
          fun a => (∏ j : Fin K, (1 + ev i (a j))) - 1 - ∑ j : Fin K, ev i (a j)
        have hpt_sq : ∀ y : Fin M_out, (p y : ℝ) * (r i y - 1 - t i y) ^ 2 ≤
            (p y : ℝ) * probExpect (μ i y) (fun a => (Z a) ^ 2) := by
          intro y
          by_cases hp0 : (p y : ℝ) = 0
          · simp [hp0]
          · have hy : 0 < (p y : ℝ) := lt_of_le_of_ne (prob_nonneg p y) (Ne.symm hp0)
            apply mul_le_mul_of_nonneg_left _ hy.le
            have hdiff : r i y - 1 - t i y = probExpect (μ i y) Z := by
              rw [hr_eq i y hy]
              dsimp only [Z, t]
              rw [probExpect_sub, probExpect_sub, probExpect_const]
            rw [hdiff]
            exact sq_probExpect_le (μ i y) Z
        have havg_Z : probExpect p (fun y => probExpect (μ i y) (fun a => (Z a) ^ 2)) =
            probExpect (probProdPi (fun _ : Fin K => ν i)) (fun a => (Z a) ^ 2) := by
          simp only [probExpect, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          have h1 : ∀ y, (p y : ℝ) * ((μ i y a : ℝ) * (Z a) ^ 2) =
              ((p y : ℝ) * (μ i y a : ℝ)) * (Z a) ^ 2 := fun y => by ring
          simp_rw [h1, ← Finset.sum_mul, hμ_avg i a]
        set v := probExpect (ν i) (fun a => (ev i a) ^ 2)
        have hv_nn : 0 ≤ v := probExpect_nonneg _ fun _ => sq_nonneg _
        have hv_le : v ≤ 16 * b ^ 2 := hν_var i
        have hKv_le : (K : ℝ) * v ≤ 4 := by nlinarith
        have hpow_le : (1 + v) ^ K ≤ Real.exp ((K : ℝ) * v) := by
          have h1 : 1 + v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
          calc (1 + v) ^ K
              ≤ (Real.exp v) ^ K := pow_le_pow_left₀ (by linarith) h1 K
            _ = Real.exp ((K : ℝ) * v) := (Real.exp_nat_mul v K).symm
        calc probExpect p (fun y => (r i y - 1 - t i y) ^ 2)
            ≤ probExpect p (fun y => probExpect (μ i y) (fun a => (Z a) ^ 2)) :=
              Finset.sum_le_sum fun y _ => hpt_sq y
          _ = probExpect (probProdPi (fun _ : Fin K => ν i)) (fun a => (Z a) ^ 2) := havg_Z
          _ = (1 + v) ^ K - 1 - (K : ℝ) * v := prod_minus_lin_sq_expect (ν i) (ev i) (hν_mean i)
          _ ≤ Real.exp ((K : ℝ) * v) - 1 - (K : ℝ) * v := by linarith
          _ ≤ 32 * ((K : ℝ) * v) ^ 2 := exp_sub_one_sub_le (mul_nonneg (Nat.cast_nonneg K) hv_nn) hKv_le
          _ ≤ 32 * ((K : ℝ) * (16 * b ^ 2)) ^ 2 := by
              gcongr
          _ = 8192 * (K : ℝ) ^ 2 * b ^ 4 := by ring
      -- Bound `2 * E[(r i - 1)^2] ≤ 4 * E[t_i^2] + 4 * 8192 K^2 b^4`.
      have hquad : 2 * probExpect p (fun y => (r i y - 1) ^ 2) ≤
          4 * probExpect p (fun y => (t i y) ^ 2) + 32768 * (K : ℝ) ^ 2 * b ^ 4 := by
        have hpt : ∀ y, (r i y - 1) ^ 2 ≤ 2 * (t i y) ^ 2 + 2 * (r i y - 1 - t i y) ^ 2 := fun y => by
          nlinarith [sq_nonneg (t i y - (r i y - 1 - t i y))]
        have := probExpect_mono p hpt
        rw [probExpect_add, probExpect_smul, probExpect_smul] at this
        linarith
      -- Bound the clipped tail `∑_{p y ≠ 0 ∧ r i y < 1/2} p y * log(1 / r i y) ≤ 4 E[t_i^2] + 2304 K^2 b^4`.
      have htail : (∑ y : Fin M_out,
          if (p y : ℝ) ≠ 0 ∧ r i y < 1 / 2 then (p y : ℝ) * Real.log (1 / r i y) else 0) ≤
          4 * probExpect p (fun y => (t i y) ^ 2) + 2304 * (K : ℝ) ^ 2 * b ^ 4 := by
        have hpt : ∀ y : Fin M_out,
            (if (p y : ℝ) ≠ 0 ∧ r i y < 1 / 2 then (p y : ℝ) * Real.log (1 / r i y) else 0) ≤
            (p y : ℝ) * (4 * (t i y) ^ 2 + 2304 * (K : ℝ) ^ 2 * b ^ 4) := by
          intro y
          split_ifs with hcond
          · rcases hcond with ⟨hp0, hr_half⟩
            have hy : 0 < (p y : ℝ) := lt_of_le_of_ne (prob_nonneg p y) (Ne.symm hp0)
            have hqne : (q i y : ℝ) ≠ 0 := fun h0 => hp0 (hac i y h0)
            have hr_pos : 0 < r i y := div_pos (lt_of_le_of_ne (prob_nonneg (q i) y) (Ne.symm hqne)) hy
            apply mul_le_mul_of_nonneg_left _ hy.le
            have hinv_gt : 2 < 1 / r i y := by
              rw [lt_div_iff₀ hr_pos]; linarith
            have hlog_gt : (1 / 2 : ℝ) < Real.log (1 / r i y) :=
              half_lt_log_two.trans (Real.log_lt_log (by norm_num) hinv_gt)
            have hlog_le : Real.log (1 / r i y) ≤ |t i y| + 24 * (K : ℝ) * b ^ 2 := by
              rw [one_div, Real.log_inv]
              linarith [hneg_log_le i y hy, neg_le_abs (t i y)]
            have hsq_le : (Real.log (1 / r i y)) ^ 2 ≤ (|t i y| + 24 * (K : ℝ) * b ^ 2) ^ 2 :=
              sq_le_sq.mpr (by
                rw [abs_of_pos (by linarith), abs_of_nonneg (by positivity)]
                exact hlog_le)
            have h2sq : (|t i y| + 24 * (K : ℝ) * b ^ 2) ^ 2 ≤
                2 * (t i y) ^ 2 + 1152 * (K : ℝ) ^ 2 * b ^ 4 := by
              have hsqabs : |t i y| ^ 2 = (t i y) ^ 2 := sq_abs _
              nlinarith [sq_nonneg (|t i y| - 24 * (K : ℝ) * b ^ 2), hsqabs]
            nlinarith
          · exact mul_nonneg (prob_nonneg p y) (by positivity)
        calc (∑ y : Fin M_out,
              if (p y : ℝ) ≠ 0 ∧ r i y < 1 / 2 then (p y : ℝ) * Real.log (1 / r i y) else 0)
            ≤ probExpect p (fun y => 4 * (t i y) ^ 2 + 2304 * (K : ℝ) ^ 2 * b ^ 4) :=
              Finset.sum_le_sum fun y _ => hpt y
          _ = 4 * probExpect p (fun y => (t i y) ^ 2) + 2304 * (K : ℝ) ^ 2 * b ^ 4 := by
              rw [probExpect_add, probExpect_smul, probExpect_const]
      linarith
    calc ∑ i : Fin m, klDiv p (q i)
        ≤ ∑ i : Fin m, (8 * probExpect p (fun y => (t i y) ^ 2) + 35072 * (K : ℝ) ^ 2 * b ^ 4) :=
          Finset.sum_le_sum fun i _ => hper i
      _ = 8 * probExpect p (fun y => ∑ i : Fin m, (t i y) ^ 2) +
          35072 * ((m : ℝ) * b ^ 2) * (K : ℝ) ^ 2 * b ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          congr 1
          · congr 1
            simp only [probExpect, Finset.mul_sum]
            exact Finset.sum_comm
          · ring
      _ ≤ 8 * (16 * b ^ 2 * (K : ℝ) ^ 2) + 35072 * (1 / 4) * (K : ℝ) ^ 2 * b ^ 2 := by
          have h1 : probExpect p (fun y => ∑ i : Fin m, (t i y) ^ 2) ≤ 16 * b ^ 2 * (K : ℝ) ^ 2 :=
            (probExpect_mono p ht_sq_sum).trans_eq (probExpect_const p _)
          have h2 : 0 ≤ (K : ℝ) ^ 2 * b ^ 2 := by positivity
          nlinarith
      _ = 8896 * b ^ 2 * (K : ℝ) * (K : ℝ) := by ring

/-- Canonical bijection `Fin (∑ r : Fin R, f r) ≃ Σ r : Fin R, Fin (f r)` by induction on `R`. -/
def finSumEquiv : ∀ {R : ℕ} (f : Fin R → ℕ), Fin (∑ r : Fin R, f r) ≃ Σ r : Fin R, Fin (f r)
  | 0, _ =>
      { toFun := fun i => Fin.elim0 (by simpa using i)
        invFun := fun ⟨r, _⟩ => Fin.elim0 r
        left_inv := fun i => Fin.elim0 (by simpa using i)
        right_inv := fun ⟨r, _⟩ => Fin.elim0 r }
  | R + 1, f =>
      let ih := finSumEquiv (fun r : Fin R => f r.castSucc)
      have hsum : ∑ r : Fin (R + 1), f r = (∑ r : Fin R, f r.castSucc) + f (Fin.last R) :=
        Fin.sum_univ_castSucc f
      (finCongr hsum).trans <| finSumFinEquiv.symm.trans <|
        { toFun := fun s =>
            match s with
            | Sum.inl i => let p := ih i; ⟨p.1.castSucc, p.2⟩
            | Sum.inr j => ⟨Fin.last R, j⟩
          invFun := fun ⟨r, j⟩ =>
            Fin.lastCases (motive := fun r => Fin (f r) → Fin (∑ r' : Fin R, f r'.castSucc) ⊕ Fin (f (Fin.last R)))
              (fun j' => Sum.inr j')
              (fun r' j' => Sum.inl (ih.symm ⟨r', j'⟩)) r j
          left_inv := fun s => by
            cases s with
            | inl i => simp
            | inr j => simp
          right_inv := fun ⟨r, j⟩ => by
            revert j
            refine Fin.lastCases ?_ ?_ r
            · intro j'; simp
            · intro r' j'
              dsimp only
              rw [Fin.lastCases_castSucc]
              dsimp only
              rw [ih.apply_symm_apply] }

lemma pauliHerm_id (n : ℕ) : pauliHerm (fun _ : Fin n => Pauli1.I) = 1 := by
  apply HermitianMat.ext; ext x y
  simp only [pauliHerm_mat, pauliMat_apply, pauli1Mat, HermitianMat.mat_one, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun hc => (h hc).elim]
    have hex : ∃ r : Fin n, x r ≠ y r := by by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨r, hr⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

/-- Canonical qubit-register equivalence splitting `n = (∑ r, qs r) + nExtra` qubits into
    `R` disjoint block registers plus `nExtra` unused ancilla qubits. -/
def multiBlockQubitEquiv {R : ℕ} (qs : Fin R → ℕ) (nExtra : ℕ) :
    QubitVec ((∑ r : Fin R, qs r) + nExtra) ≃ ((∀ r : Fin R, QubitVec (qs r)) × QubitVec nExtra) :=
  let e1 : Fin ((∑ r : Fin R, qs r) + nExtra) ≃ (Σ r : Fin R, Fin (qs r)) ⊕ Fin nExtra :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (finSumEquiv qs) (Equiv.refl _))
  let eSigma : ((Σ r : Fin R, Fin (qs r)) → Qubit) ≃ (∀ r : Fin R, QubitVec (qs r)) :=
    { toFun := fun f r k => f ⟨r, k⟩
      invFun := fun g p => g p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  (Equiv.arrowCongr e1 (Equiv.refl Qubit)).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ Qubit).trans <|
      Equiv.prodCongr eSigma (Equiv.refl _)

/-- Block-embedded Pauli string on `(∑ r, qs r) + nExtra` qubits:
    acts as `P_local` on block `r₀`, and `.I` everywhere else. -/
def embedBlockPauli {R : ℕ} (qs : Fin R → ℕ) (nExtra : ℕ)
    (r₀ : Fin R) (P_local : PauliString (qs r₀)) :
    PauliString ((∑ r : Fin R, qs r) + nExtra) :=
  fun idx =>
    match finSumFinEquiv.symm idx with
    | Sum.inl k =>
        let p := finSumEquiv qs k
        if h : p.1 = r₀ then P_local (h ▸ p.2) else .I
    | Sum.inr _ => .I

/-- Multi-block product state on `(∑ r, qs r) + nExtra` qubits:
    puts `blockPauliState (ms r) b _ (s_r)` on block `r`, and `MState.uniform` on `nExtra` qubits. -/
def multiBlockState {R : ℕ} (ms : Fin R → ℕ) (nExtra : ℕ)
    {b : ℝ} (hbm : ∀ r, (ms r : ℝ) * b ^ 2 ≤ 1 / 4)
    (s : (r : Fin R) → Fin (ms r) → Bool) :
    MState (QubitVec ((∑ r : Fin R, (ms r + 1) / 2) + nExtra)) :=
  let qs : Fin R → ℕ := fun r => (ms r + 1) / 2
  let ρ_blocks : MState (∀ r : Fin R, QubitVec (qs r)) :=
    MState.piProd (fun r => blockPauliState (ms r) b (hbm r) (s r))
  let ρ_extra : MState (QubitVec nExtra) := MState.uniform
  (ρ_blocks ⊗ᴹ ρ_extra).relabel (multiBlockQubitEquiv qs nExtra)

/-- Expectation of ANY Pauli string `Q` on `multiBlockState` factors across blocks and extra qubits. -/
lemma multiBlockState_exp_val_factor {R : ℕ} (ms : Fin R → ℕ) (nExtra : ℕ)
    {b : ℝ} (hbm : ∀ r, (ms r : ℝ) * b ^ 2 ≤ 1 / 4)
    (s : (r : Fin R) → Fin (ms r) → Bool)
    (Q : PauliString ((∑ r : Fin R, (ms r + 1) / 2) + nExtra)) :
    let qs : Fin R → ℕ := fun r => (ms r + 1) / 2
    let Q_blk : (r : Fin R) → PauliString (qs r) := fun r k =>
      Q (finSumFinEquiv (Sum.inl ((finSumEquiv qs).symm ⟨r, k⟩)))
    let Q_ext : PauliString nExtra := fun k => Q (finSumFinEquiv (Sum.inr k))
    (multiBlockState ms nExtra hbm s).exp_val (pauliHerm Q) =
      (∏ r : Fin R, (blockPauliState (ms r) b (hbm r) (s r)).exp_val (pauliHerm (Q_blk r))) *
      (MState.uniform : MState (QubitVec nExtra)).exp_val (pauliHerm Q_ext) := by
  intro qs Q_blk Q_ext
  let e := multiBlockQubitEquiv qs nExtra
  -- Show `pauliMat Q` relabeled via `e.symm` equals `(piProd (pauliMat ∘ Q_blk)) ⊗ₖ (pauliMat Q_ext)`.
  have hQ_sub : (pauliMat Q).submatrix e.symm e.symm =
      Matrix.piProd (fun r : Fin R => pauliMat (Q_blk r)) ⊗ₖ pauliMat Q_ext := by
    ext ⟨xB, xE⟩ ⟨yB, yE⟩
    simp only [Matrix.submatrix_apply, pauliMat_apply, Matrix.kroneckerMap_apply, Matrix.piProd,
      Matrix.of_apply]
    let eIdx : ((Σ r : Fin R, Fin (qs r)) ⊕ Fin nExtra) ≃ Fin ((∑ r : Fin R, qs r) + nExtra) :=
      (Equiv.sumCongr (finSumEquiv qs).symm (Equiv.refl _)).trans finSumFinEquiv
    rw [← Equiv.prod_comp eIdx, Fintype.prod_sum_type, Fintype.prod_sigma]
    congr 1
    · refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun k _ => ?_
      have hx : e.symm (xB, xE) (eIdx (Sum.inl ⟨r, k⟩)) = xB r k := by
        simp [e, eIdx, multiBlockQubitEquiv]
      have hy : e.symm (yB, yE) (eIdx (Sum.inl ⟨r, k⟩)) = yB r k := by
        simp [e, eIdx, multiBlockQubitEquiv]
      rw [hx, hy]; rfl
    · refine Finset.prod_congr rfl fun k _ => ?_
      have hx : e.symm (xB, xE) (eIdx (Sum.inr k)) = xE k := by
        simp [e, eIdx, multiBlockQubitEquiv]
      have hy : e.symm (yB, yE) (eIdx (Sum.inr k)) = yE k := by
        simp [e, eIdx, multiBlockQubitEquiv]
      rw [hx, hy]; rfl
  let ρ_blocks : MState (∀ r : Fin R, QubitVec (qs r)) :=
    MState.piProd (fun r => blockPauliState (ms r) b (hbm r) (s r))
  let ρ_extra : MState (QubitVec nExtra) := MState.uniform
  have htr : ((multiBlockState ms nExtra hbm s).m * pauliMat Q).trace =
      ((ρ_blocks ⊗ᴹ ρ_extra).m * (pauliMat Q).submatrix e.symm e.symm).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, multiBlockState, MState.relabel_m,
      Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [e, qs, ρ_blocks, ρ_extra]
  change Complex.re ((multiBlockState ms nExtra hbm s).m * pauliMat Q).trace = _
  rw [htr, hQ_sub]
  change Complex.re ((ρ_blocks.m ⊗ₖ ρ_extra.m *
      (Matrix.piProd (fun r : Fin R => pauliMat (Q_blk r)) ⊗ₖ pauliMat Q_ext)).trace) = _
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  have htr_blocks : (ρ_blocks.m * Matrix.piProd (fun r : Fin R => pauliMat (Q_blk r))).trace =
      ((∏ r : Fin R, (blockPauliState (ms r) b (hbm r) (s r)).exp_val (pauliHerm (Q_blk r)) : ℝ) : ℂ) := by
    change (Matrix.piProd (fun r => (blockPauliState (ms r) b (hbm r) (s r)).m) *
        Matrix.piProd (fun r => pauliMat (Q_blk r))).trace = _
    rw [piProd_mul, piProd_trace, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    exact (HermitianMat.inner_eq_trace_rc (blockPauliState (ms r) b (hbm r) (s r)).M
      (pauliHerm (Q_blk r))).symm
  have htr_ext : (ρ_extra.m * pauliMat Q_ext).trace =
      (ρ_extra.exp_val (pauliHerm Q_ext) : ℂ) :=
    (HermitianMat.inner_eq_trace_rc ρ_extra.M (pauliHerm Q_ext)).symm
  rw [htr_blocks, htr_ext, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Off-list magnitude invariance on `multiBlockState`: ALL `4^n` Pauli strings (including off-list)
    have the exact same magnitude `|Tr(ρ_s Q)|` independent of the sign vector `s`. -/
lemma multiBlockState_abs_exp_val_indep {R : ℕ} (ms : Fin R → ℕ) (nExtra : ℕ)
    {b : ℝ} (hbm : ∀ r, (ms r : ℝ) * b ^ 2 ≤ 1 / 4)
    (s₁ s₂ : (r : Fin R) → Fin (ms r) → Bool)
    (Q : PauliString ((∑ r : Fin R, (ms r + 1) / 2) + nExtra)) :
    |(multiBlockState ms nExtra hbm s₁).exp_val (pauliHerm Q)| =
      |(multiBlockState ms nExtra hbm s₂).exp_val (pauliHerm Q)| := by
  rw [multiBlockState_exp_val_factor, multiBlockState_exp_val_factor]
  dsimp only
  rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
  exact congrArg (· * |(MState.uniform : MState (QubitVec nExtra)).exp_val _|)
    (Finset.prod_congr rfl fun r _ => blockPauliState_abs_exp_val_indep (ms r) b (hbm r) (s₁ r) (s₂ r) _)

/-- On-list expectation of `embedBlockPauli` under `multiBlockState` equals `b * signVal (s r₀ a)`. -/
lemma multiBlockState_exp_val_embed {R : ℕ} (ms : Fin R → ℕ) (nExtra : ℕ)
    {b : ℝ} (hbm : ∀ r, (ms r : ℝ) * b ^ 2 ≤ 1 / 4)
    (s : (r : Fin R) → Fin (ms r) → Bool) (r₀ : Fin R) (a : Fin (ms r₀)) :
    (multiBlockState ms nExtra hbm s).exp_val
        (pauliHerm (embedBlockPauli (fun r => (ms r + 1) / 2) nExtra r₀ (blockPauli (ms r₀) a))) =
      b * signVal (s r₀ a) := by
  rw [multiBlockState_exp_val_factor]
  dsimp only
  have hQext : (fun k : Fin nExtra =>
      embedBlockPauli (fun r => (ms r + 1) / 2) nExtra r₀ (blockPauli (ms r₀) a)
        (finSumFinEquiv (Sum.inr k))) = fun _ => .I := by
    funext k; simp [embedBlockPauli]
  rw [hQext, pauliHerm_id, MState.exp_val_one, mul_one]
  rw [Finset.prod_eq_single r₀]
  · have hQr₀ : (fun k : Fin ((ms r₀ + 1) / 2) =>
        embedBlockPauli (fun r => (ms r + 1) / 2) nExtra r₀ (blockPauli (ms r₀) a)
          (finSumFinEquiv (Sum.inl ((finSumEquiv (fun r => (ms r + 1) / 2)).symm ⟨r₀, k⟩)))) =
        blockPauli (ms r₀) a := by
      funext k
      unfold embedBlockPauli
      simp only [Equiv.symm_apply_apply]
      rw [(finSumEquiv (fun r => (ms r + 1) / 2)).apply_symm_apply]
      simp
    rw [hQr₀, blockPauliState_exp_val_list]
  · intro r _ hrr₀
    have hQr : (fun k : Fin ((ms r + 1) / 2) =>
        embedBlockPauli (fun r' => (ms r' + 1) / 2) nExtra r₀ (blockPauli (ms r₀) a)
          (finSumFinEquiv (Sum.inl ((finSumEquiv (fun r' => (ms r' + 1) / 2)).symm ⟨r, k⟩)))) =
        fun _ => .I := by
      funext k
      unfold embedBlockPauli
      simp only [Equiv.symm_apply_apply]
      rw [(finSumEquiv (fun r' => (ms r' + 1) / 2)).apply_symm_apply]
      simp [hrr₀]
    rw [hQr, pauliHerm_id, MState.exp_val_one]
  · simp

/-- Indexed multi-block Pauli string list on `(∑ r, (ms r + 1) / 2) + nExtra` qubits. -/
def multiBlockPauli {R : ℕ} (ms : Fin R → ℕ) (nExtra : ℕ) :
    Fin (∑ r : Fin R, ms r) → PauliString ((∑ r : Fin R, (ms r + 1) / 2) + nExtra) :=
  fun i =>
    let p := finSumEquiv ms i
    embedBlockPauli (fun r => (ms r + 1) / 2) nExtra p.1 (blockPauli (ms p.1) p.2)

/-- Indexed multi-block sign-encoded state family on `(∑ r, (ms r + 1) / 2) + nExtra` qubits. -/
def multiBlockSignState {R : ℕ} (ms : Fin R → ℕ) (nExtra : ℕ)
    {b : ℝ} (hbm : ∀ r, (ms r : ℝ) * b ^ 2 ≤ 1 / 4) :
    (Fin (∑ r : Fin R, ms r) → Bool) →
      MState (QubitVec ((∑ r : Fin R, (ms r + 1) / 2) + nExtra)) :=
  fun s => multiBlockState ms nExtra hbm (fun r a => s ((finSumEquiv ms).symm ⟨r, a⟩))

/-- General multi-block Pauli-sign lower bound (`app_signs.tex` L25–79):
    for `R ≥ 1` blocks of sizes `ms r ∈ [1, d]` (`M' = ∑ ms r ≥ 2`, `d * (2ε)² ≤ 1/4`)
    and `nExtra` unused qubits, every adaptive batch-`B` protocol succeeding with probability
    `≥ 1 - δ` on all states `multiBlockSignState s` (which share all exact Pauli magnitudes,
    including off-list!) requires expected copies
    `N ≥ (1 / (216 * 8896)) * (M' / R) * Real.log (M' / δ) / (4 ε² * min B d)`
    (and is impossible for `B = 0`). -/
theorem multiBlock_sign_kl_lb {R : ℕ} (hR : 1 ≤ R) (ms : Fin R → ℕ) (nExtra : ℕ)
    {d : ℕ} (hms1 : ∀ r, 1 ≤ ms r) (hmsd : ∀ r, ms r ≤ d)
    (hM2 : 2 ≤ ∑ r : Fin R, ms r)
    {ε δ : ℝ} (hε0 : 0 < ε) (hbm : ∀ r, (ms r : ℝ) * (2 * ε) ^ 2 ≤ 1 / 4)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (∀ s₁ s₂ Q,
      |(multiBlockSignState ms nExtra hbm s₁).exp_val (pauliHerm Q)| =
        |(multiBlockSignState ms nExtra hbm s₂).exp_val (pauliHerm Q)|) ∧
    (∀ (B : ℕ)
      (prot : AdaptiveBatchProtocol (QubitVec ((∑ r : Fin R, (ms r + 1) / 2) + nExtra))
        (Fin (∑ r : Fin R, ms r) → ℝ) B),
      (∀ s : Fin (∑ r : Fin R, ms r) → Bool,
        1 - δ ≤ @protocolEventProb _ _ _ _ B prot (multiBlockSignState ms nExtra hbm s)
          (pauliEstSuccess (multiBlockPauli ms nExtra) ε (multiBlockSignState ms nExtra hbm s))
          (Classical.decPred _)) →
      1 ≤ B ∧ ∃ s : Fin (∑ r : Fin R, ms r) → Bool,
        (1 / (216 * 8896 : ℝ)) * (((∑ r : Fin R, ms r : ℕ) : ℝ) / (R : ℝ)) *
          Real.log (((∑ r : Fin R, ms r : ℕ) : ℝ) / δ) /
          ((2 * ε) ^ 2 * min (B : ℝ) (d : ℝ)) ≤
            prot.expectedCopies (multiBlockSignState ms nExtra hbm s)) := by
  let qs : Fin R → ℕ := fun r => (ms r + 1) / 2
  let n : ℕ := (∑ r : Fin R, qs r) + nExtra
  let M' : ℕ := ∑ r : Fin R, ms r
  let P : Fin M' → PauliString n := multiBlockPauli ms nExtra
  let ρ : (Fin M' → Bool) → MState (QubitVec n) := multiBlockSignState ms nExtra hbm
  refine ⟨fun s₁ s₂ Q => multiBlockState_abs_exp_val_indep ms nExtra hbm _ _ Q, ?_⟩
  intro B prot hsucc
  -- On-list means: `(ρ s).exp_val (pauliHerm (P i)) = 2 * ε * signVal (s i)`.
  have hexp_list : ∀ (s : Fin M' → Bool) (i : Fin M'),
      (ρ s).exp_val (pauliHerm (P i)) = 2 * ε * signVal (s i) := by
    intro s i
    dsimp only [ρ, P, multiBlockSignState, multiBlockPauli]
    rw [multiBlockState_exp_val_embed]
    simp
  -- Disjointness of `pauliEstSuccess P ε (ρ s)` for distinct `s`.
  have hdisj : ∀ s₁ s₂ : Fin M' → Bool, s₁ ≠ s₂ → ∀ μhat,
      ¬ (pauliEstSuccess P ε (ρ s₁) μhat ∧ pauliEstSuccess P ε (ρ s₂) μhat) := by
    intro s₁ s₂ hne μhat ⟨h1, h2⟩
    have hex : ∃ i : Fin M', s₁ i ≠ s₂ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    have hi1 := h1 i
    have hi2 := h2 i
    rw [hexp_list] at hi1 hi2
    rw [abs_le] at hi1 hi2
    cases hs1 : s₁ i <;> cases hs2 : s₂ i <;> simp_all [signVal] <;> linarith
  -- Positive definiteness of every `ρ s`.
  have hρ_pd : ∀ s : Fin M' → Bool, (ρ s).m.PosDef := by
    intro s
    apply MState.PosDef.relabel
    apply MState.PosDef.kron _ MState.uniform_posDef
    -- `piProd` of `PosDef` is `PosDef`.
    have hPSD : (Matrix.piProd (fun r : Fin R =>
        (blockPauliState (ms r) (2 * ε) (hbm r) (fun a => s ((finSumEquiv ms).symm ⟨r, a⟩))).m)).PosSemidef :=
      Matrix.PosSemidef.piProd fun r => (blockPauliState _ _ _ _).psd
    have hpd_pi : (Matrix.piProd (fun r : Fin R =>
        (blockPauliState (ms r) (2 * ε) (hbm r) (fun a => s ((finSumEquiv ms).symm ⟨r, a⟩))).m)).PosDef := by
      rw [hPSD.posDef_iff_isUnit]
      let Sinv := Matrix.piProd (fun r : Fin R =>
        ((blockPauliState (ms r) (2 * ε) (hbm r) (fun a => s ((finSumEquiv ms).symm ⟨r, a⟩))).M⁻¹).mat)
      refine isUnit_iff_exists_inv.mpr ⟨Sinv, ?_⟩
      rw [piProd_mul]
      have h1 : (fun r : Fin R =>
          (blockPauliState (ms r) (2 * ε) (hbm r) (fun a => s ((finSumEquiv ms).symm ⟨r, a⟩))).m *
          ((blockPauliState (ms r) (2 * ε) (hbm r) (fun a => s ((finSumEquiv ms).symm ⟨r, a⟩))).M⁻¹).mat) =
          fun _ => 1 := by
        funext r
        exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (blockPauliState_posDef _ _ _ _).det_pos.ne')
      rw [h1, piProd_one]
    exact hpd_pi
  -- Single-step averaged KL bound over `i : Fin M'`:
  -- `∑_{i : Fin M'} D(Λ(ρ_s^{⊗ K}) ‖ Λ(ρ_{s^i}^{⊗ K})) ≤ 8896 * R * (2ε)^2 * K * min K d`.
  have hstep_sum : ∀ (s : Fin M' → Bool) (K : ℕ) (m_out : ℕ)
      (Λ : POVM (Fin m_out) (Fin K → QubitVec n)),
      ∑ i : Fin M', klDiv (Λ.measure ((ρ s) ⊗ᴹ^ K))
          (Λ.measure ((ρ (Function.update s i (!s i))) ⊗ᴹ^ K)) ≤
        8896 * (R : ℝ) * (2 * ε) ^ 2 * (K : ℝ) * min (K : ℝ) (d : ℝ) := by
    intro s K m_out Λ
    -- Reindex the sum over `i : Fin M'` as `∑ r : Fin R, ∑ a : Fin (ms r)`.
    rw [← Equiv.sum_comp (finSumEquiv ms).symm, Fintype.sum_sigma]
    have hblk : ∀ r₀ : Fin R,
        ∑ a : Fin (ms r₀), klDiv (Λ.measure ((ρ s) ⊗ᴹ^ K))
            (Λ.measure ((ρ (Function.update s ((finSumEquiv ms).symm ⟨r₀, a⟩)
              (!s ((finSumEquiv ms).symm ⟨r₀, a⟩)))) ⊗ᴹ^ K)) ≤
          8896 * (2 * ε) ^ 2 * (K : ℝ) * min (K : ℝ) (d : ℝ) := by
      intro r₀
      -- Split `QubitVec n ≃ QubitVec (qs r₀) × Rest` and absorb unchanged blocks!
      let Rest := (∀ r : {r : Fin R // r ≠ r₀}, QubitVec (qs r.1)) × QubitVec nExtra
      let eSplit : (QubitVec (qs r₀) × Rest) ≃ QubitVec n :=
        let eBlocks : (QubitVec (qs r₀) × (∀ r : {r : Fin R // r ≠ r₀}, QubitVec (qs r.1))) ≃
            (∀ r : Fin R, QubitVec (qs r)) :=
          { toFun := fun p r => if h : r = r₀ then h ▸ p.1 else p.2 ⟨r, h⟩
            invFun := fun f => (f r₀, fun r => f r.1)
            left_inv := fun ⟨v, g⟩ => by
              refine Prod.ext (by simp) ?_
              funext ⟨r, hr⟩; simp [hr]
            right_inv := fun f => by
              funext r; by_cases h : r = r₀
              · subst h; simp
              · simp [h] }
        let eAssoc : (QubitVec (qs r₀) × Rest) ≃
            ((∀ r : Fin R, QubitVec (qs r)) × QubitVec nExtra) :=
          (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr eBlocks (Equiv.refl _))
        eAssoc.trans (multiBlockQubitEquiv qs nExtra).symm
      -- Unchanged ancilla state on `Rest`.
      let sBlk : (r : Fin R) → Fin (ms r) → Bool :=
        fun r a => s ((finSumEquiv ms).symm ⟨r, a⟩)
      let σ_rest : MState Rest :=
        (MState.piProd (fun r : {r : Fin R // r ≠ r₀} =>
          blockPauliState (ms r.1) (2 * ε) (hbm r.1) (sBlk r.1))) ⊗ᴹ (MState.uniform : MState (QubitVec nExtra))
      -- For any local sign vector `t : Fin (ms r₀) → Bool`, relabeling `(blockState t ⊗ σ_rest)` via `eSplit.symm`
      -- matches `multiBlockState` with block `r₀` set to `t`!
      have hrel_state : ∀ (t : Fin (ms r₀) → Bool),
          ((blockPauliState (ms r₀) (2 * ε) (hbm r₀) t) ⊗ᴹ σ_rest).relabel eSplit.symm =
            multiBlockState ms nExtra hbm (fun r => if h : r = r₀ then h ▸ t else sBlk r) := by
        intro t
        apply MState.ext_m
        ext x y
        simp only [MState.m, MState.prod, multiBlockState, MState.piProd, Matrix.piProd, σ_rest, eSplit]
        -- Compare factor-by-factor across `r : Fin R` and `nExtra`.
        set p := multiBlockQubitEquiv qs nExtra x
        set q := multiBlockQubitEquiv qs nExtra y
        have hprod_split :
            (blockPauliState (ms r₀) (2 * ε) (hbm r₀) t).m (p.1 r₀) (q.1 r₀) *
            ∏ r : {r : Fin R // r ≠ r₀},
              (blockPauliState (ms r.1) (2 * ε) (hbm r.1) (sBlk r.1)).m (p.1 r.1) (q.1 r.1) =
            ∏ r : Fin R,
              (blockPauliState (ms r) (2 * ε) (hbm r) (if h : r = r₀ then h ▸ t else sBlk r)).m
                (p.1 r) (q.1 r) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
          congr 1
          · simp
          · symm
            refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro r₁ _ r₂ _ h; exact congrArg Subtype.val h
            · intro ⟨r, hr⟩ _; exact ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩, rfl⟩
            · intro r hr
              have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
              simp [hne]
        change ((blockPauliState (ms r₀) (2 * ε) (hbm r₀) t).m (p.1 r₀) (q.1 r₀) *
          ((∏ r : {r : Fin R // r ≠ r₀},
              (blockPauliState (ms r.1) (2 * ε) (hbm r.1) (sBlk r.1)).m (p.1 r.1) (q.1 r.1)) *
            (MState.uniform : MState (QubitVec nExtra)).m p.2 q.2)) =
          (∏ r : Fin R,
            (blockPauliState (ms r) (2 * ε) (hbm r) (if h : r = r₀ then h ▸ t else sBlk r)).m
              (p.1 r) (q.1 r)) *
          (MState.uniform : MState (QubitVec nExtra)).m p.2 q.2
        rw [← mul_assoc, hprod_split]
      -- Construct absorbed `K`-copy POVM `Λ_r₀` on `QubitVec (qs r₀)`.
      let _ : DecidableEq (Fin K → QubitVec (qs r₀) × Rest) := Fintype.decidablePiFintype
      let Λ_r₀ : POVM (Fin m_out) (Fin K → QubitVec (qs r₀)) :=
        povmAbsorbRightCopy (povmReindex Λ (Equiv.arrowCongr (Equiv.refl (Fin K)) eSplit)) σ_rest
      have hmeas_eq : ∀ (t : Fin (ms r₀) → Bool),
          Λ_r₀.measure ((blockPauliState (ms r₀) (2 * ε) (hbm r₀) t) ⊗ᴹ^ K) =
          Λ.measure ((multiBlockState ms nExtra hbm (fun r => if h : r = r₀ then h ▸ t else sBlk r)) ⊗ᴹ^ K) := by
        intro t
        rw [povmAbsorbRightCopy_measure, povmReindex_measure]
        congr 1
        rw [← hrel_state t]
        apply MState.ext_m; ext x y
        change ∏ j : Fin K, _ = ∏ j : Fin K, _
        rfl
      -- Match `sBlk r₀` and `Function.update (sBlk r₀) a (!sBlk r₀ a)`.
      have hstate_base : ρ s =
          multiBlockState ms nExtra hbm (fun r => if h : r = r₀ then h ▸ sBlk r₀ else sBlk r) := by
        dsimp only [ρ, multiBlockSignState]
        congr 1; funext r a
        by_cases h : r = r₀
        · subst h; simp [sBlk]
        · simp [h, sBlk]
      have hstate_flip : ∀ a : Fin (ms r₀),
          ρ (Function.update s ((finSumEquiv ms).symm ⟨r₀, a⟩) (!s ((finSumEquiv ms).symm ⟨r₀, a⟩))) =
          multiBlockState ms nExtra hbm
            (fun r => if h : r = r₀ then h ▸ Function.update (sBlk r₀) a (!sBlk r₀ a) else sBlk r) := by
        intro a
        dsimp only [ρ, multiBlockSignState]
        congr 1; funext r c
        by_cases hr : r = r₀
        · subst hr
          simp only [↓reduceDIte]
          by_cases hca : c = a
          · subst hca; simp [sBlk]
          · have hne : (finSumEquiv ms).symm ⟨r, c⟩ ≠ (finSumEquiv ms).symm ⟨r, a⟩ := by
              intro heq
              have := (finSumEquiv ms).symm.injective heq
              exact hca (by simpa using this)
            simp [Function.update_of_ne hne, Function.update_of_ne hca, sBlk]
        · simp only [hr, ↓reduceDIte]
          have hne : (finSumEquiv ms).symm ⟨r, c⟩ ≠ (finSumEquiv ms).symm ⟨r₀, a⟩ := by
            intro heq
            have := congrArg Sigma.fst ((finSumEquiv ms).symm.injective heq)
            exact hr this
          simp [Function.update_of_ne hne, sBlk]
      simp_rw [hstate_base, hstate_flip, ← hmeas_eq]
      have hbound := sign_kl_batch_bound (hms1 r₀) (by positivity : 0 < 2 * ε) (hbm r₀) (sBlk r₀) Λ_r₀
      have hmin_le : min (K : ℝ) (ms r₀ : ℝ) ≤ min (K : ℝ) (d : ℝ) :=
        min_le_min_left (K : ℝ) (by exact_mod_cast hmsd r₀)
      calc ∑ a : Fin (ms r₀), _
          ≤ 8896 * (2 * ε) ^ 2 * (K : ℝ) * min (K : ℝ) (ms r₀ : ℝ) := hbound
        _ ≤ 8896 * (2 * ε) ^ 2 * (K : ℝ) * min (K : ℝ) (d : ℝ) :=
            mul_le_mul_of_nonneg_left hmin_le (by positivity)
    calc ∑ r : Fin R, ∑ a : Fin (ms r), _
        ≤ ∑ _r : Fin R, (8896 * (2 * ε) ^ 2 * (K : ℝ) * min (K : ℝ) (d : ℝ)) :=
          Finset.sum_le_sum fun r _ => hblk r
      _ = 8896 * (R : ℝ) * (2 * ε) ^ 2 * (K : ℝ) * min (K : ℝ) (d : ℝ) := by
          simp; ring
  -- Joint distributions `P_ref`, `P_alt` over `((Fin M' → Bool) × Fin M') × prot.Transcript`.
  classical
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := by positivity
  have : Nonempty ((Fin M' → Bool) × Fin M') := ⟨(fun _ => true, ⟨0, by omega⟩)⟩
  let prior : ProbDistribution ((Fin M' → Bool) × Fin M') := ProbDistribution.uniform
  let Kref : ((Fin M' → Bool) × Fin M') → ProbDistribution prot.Transcript :=
    fun si => prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ si.1))
  let Kalt : ((Fin M' → Bool) × Fin M') → ProbDistribution prot.Transcript :=
    fun si => prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ (Function.update si.1 si.2 (!si.1 si.2))))
  let Pref := probBind prior Kref
  let Palt := probBind prior Kalt
  have hac_trans : ∀ (s₁ s₂ : Fin M' → Bool),
      AbsCont (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ s₁)))
              (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ s₂))) := fun s₁ s₂ =>
    AdaptiveBatchProtocol.transcriptLaw_absCont prot _ _
      (fun k _ _ Λ => absCont_measure_of_posDef Λ _ _ (npow_posDef (hρ_pd s₂) k))
  have hac_joint : AbsCont Pref Palt := by
    intro ⟨si, t⟩ h0
    simp only [Pref, Palt, probBind_apply] at h0 ⊢
    rcases mul_eq_zero.mp h0 with hp0 | ht0
    · rw [hp0, zero_mul]
    · rw [hac_trans si.1 _ t ht0, mul_zero]
  -- Event `E_dec ⟨(s, i), t⟩ := pauliEstSuccess P ε (ρ s) (transcriptOut t)`.
  let Edec : (((Fin M' → Bool) × Fin M') × prot.Transcript) → Prop :=
    fun sit => pauliEstSuccess P ε (ρ sit.1.1) (AdaptiveBatchProtocol.transcriptOut sit.2)
  have hPref_E : 1 - δ ≤ probEvent Pref Edec := by
    rw [probEvent_eq_expect, probExpect_bind]
    have hge : ∀ si : (Fin M' → Bool) × Fin M',
        1 - δ ≤ probExpect (Kref si) (fun t => if Edec (si, t) then (1 : ℝ) else 0) := by
      intro si
      have := hsucc si.1
      simpa [protocolEventProb, probEvent_eq_expect, Kref, Edec] using this
    exact (probExpect_const prior (1 - δ)).symm.le.trans (probExpect_mono prior hge)
  have hPalt_E : probEvent Palt Edec ≤ δ / (M' : ℝ) := by
    rw [probEvent_eq_expect, probExpect_bind]
    have hcard_si : (Fintype.card ((Fin M' → Bool) × Fin M') : ℝ) =
        (Fintype.card (Fin M' → Bool) : ℝ) * (M' : ℝ) := by
      simp [Fintype.card_prod]
    -- Change of variables `(s, i) ↦ (s^i, i)` is an involution!
    let flipEquiv : ((Fin M' → Bool) × Fin M') ≃ ((Fin M' → Bool) × Fin M') :=
      { toFun := fun ⟨s, i⟩ => (Function.update s i (!s i), i)
        invFun := fun ⟨s, i⟩ => (Function.update s i (!s i), i)
        left_inv := fun ⟨s, i⟩ => by
          refine Prod.ext ?_ rfl
          funext j; by_cases hj : j = i <;> simp [hj]
        right_inv := fun ⟨s, i⟩ => by
          refine Prod.ext ?_ rfl
          funext j; by_cases hj : j = i <;> simp [hj] }
    have hsum_flip :
        probExpect prior (fun si => probExpect (Kalt si) (fun t => if Edec (si, t) then (1 : ℝ) else 0)) =
        (Fintype.card ((Fin M' → Bool) × Fin M') : ℝ)⁻¹ *
          ∑ s : Fin M' → Bool, ∑ i : Fin M',
            probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ s)))
              (fun t => pauliEstSuccess P ε (ρ (Function.update s i (!s i)))
                (AdaptiveBatchProtocol.transcriptOut t)) := by
      simp only [probExpect, prior, ProbDistribution.uniform, ProbDistribution.funlike_apply,
        one_div, Finset.card_univ, ← Finset.mul_sum]
      congr 1
      rw [← Equiv.sum_comp flipEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
      have hupd : Function.update (Function.update s i (!s i)) i (!(Function.update s i (!s i) i)) = s := by
        funext j; by_cases hj : j = i <;> simp [hj]
      simp only [flipEquiv, Equiv.coe_fn_mk, Kalt, Edec, hupd, probEvent_eq_expect, probExpect]
    rw [hsum_flip]
    -- For each `s`, the `M'` flipped events are pairwise disjoint and disjoint from `E_s`.
    have hper_s : ∀ s : Fin M' → Bool,
        ∑ i : Fin M', probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ s)))
            (fun t => pauliEstSuccess P ε (ρ (Function.update s i (!s i)))
              (AdaptiveBatchProtocol.transcriptOut t)) ≤ δ := by
      intro s
      set law := prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ s))
      have hle1 : probEvent law (fun t => pauliEstSuccess P ε (ρ s) (AdaptiveBatchProtocol.transcriptOut t)) +
          ∑ i : Fin M', probEvent law
            (fun t => pauliEstSuccess P ε (ρ (Function.update s i (!s i)))
              (AdaptiveBatchProtocol.transcriptOut t)) ≤ 1 := by
        simp only [probEvent_eq_expect]
        have hcomb : probExpect law (fun t => if pauliEstSuccess P ε (ρ s) (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0) +
            ∑ i : Fin M', probExpect law (fun t => if pauliEstSuccess P ε (ρ (Function.update s i (!s i))) (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0) =
            probExpect law (fun t =>
              (if pauliEstSuccess P ε (ρ s) (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0) +
              ∑ i : Fin M', if pauliEstSuccess P ε (ρ (Function.update s i (!s i))) (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0) := by
          unfold probExpect
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun i t => (law t : ℝ) * if pauliEstSuccess P ε (ρ (Function.update s i (!s i))) (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0),
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => by rw [← Finset.mul_sum, ← mul_add]
        rw [hcomb]
        refine (probExpect_mono law fun t => ?_).trans_eq (probExpect_const law 1)
        by_cases h0 : pauliEstSuccess P ε (ρ s) (AdaptiveBatchProtocol.transcriptOut t)
        · have hall : ∀ i : Fin M', ¬ pauliEstSuccess P ε (ρ (Function.update s i (!s i))) (AdaptiveBatchProtocol.transcriptOut t) := by
            intro i hi
            have hne : Function.update s i (!s i) ≠ s := by
              intro h; have := congrFun h i; simp at this
            exact hdisj _ _ hne _ ⟨hi, h0⟩
          simp [h0, hall]
        · simp only [h0, ↓reduceIte, zero_add]
          by_cases hex : ∃ i : Fin M', pauliEstSuccess P ε (ρ (Function.update s i (!s i))) (AdaptiveBatchProtocol.transcriptOut t)
          · rcases hex with ⟨i, hi⟩
            rw [Finset.sum_eq_single i]
            · simp [hi]
            · intro j _ hji
              have hne : Function.update s j (!s j) ≠ Function.update s i (!s i) := by
                intro h; have := congrFun h j; simp [hji] at this
              have : ¬ pauliEstSuccess P ε (ρ (Function.update s j (!s j))) (AdaptiveBatchProtocol.transcriptOut t) :=
                fun hj => hdisj _ _ hne _ ⟨hj, hi⟩
              simp [this]
            · simp
          · push Not at hex; simp [hex]
      have hs := hsucc s
      linarith [show probEvent law (fun t => pauliEstSuccess P ε (ρ s) (AdaptiveBatchProtocol.transcriptOut t)) =
        @protocolEventProb _ _ _ _ B prot (ρ s) (pauliEstSuccess P ε (ρ s)) (Classical.decPred _) from rfl]
    calc (Fintype.card ((Fin M' → Bool) × Fin M') : ℝ)⁻¹ *
          ∑ s : Fin M' → Bool, ∑ i : Fin M', _
        ≤ (Fintype.card ((Fin M' → Bool) × Fin M') : ℝ)⁻¹ *
          ∑ _s : Fin M' → Bool, δ := by
          apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hper_s s) (by positivity)
      _ = δ / (M' : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_si]
          have hcs : (0 : ℝ) < (Fintype.card (Fin M' → Bool) : ℝ) := by positivity
          field_simp [hcs.ne', hM'_pos.ne']
  -- Lower bound on `klDiv Pref Palt` via binary DPI.
  have hdpi := binary_dpi_kl hac_joint Edec
  have hb_pos : 0 < probEvent Palt Edec := by
    apply lt_of_le_of_ne (probEvent_nonneg _ _)
    intro hb0
    have hq0 : ∀ sit ∈ Finset.univ.filter Edec, (Palt sit : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => prob_nonneg _ _).mp hb0.symm
    have ha0 : probEvent Pref Edec = 0 := Finset.sum_eq_zero fun sit hsit => hac_joint sit (hq0 sit hsit)
    linarith
  have hM'2 : (2 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM2
  have hb₀_lt : δ / (M' : ℝ) < 1 := by rw [div_lt_one hM'_pos]; linarith
  have hgap : (1 / 6 : ℝ) ≤ probEvent Pref Edec - probEvent Palt Edec := by
    have : δ / (M' : ℝ) ≤ δ / 2 := div_le_div_of_nonneg_left hδ0.le (by norm_num) hM'2
    linarith
  have hkl_lower : (1 / 216 : ℝ) * Real.log ((M' : ℝ) / δ) ≤ klDiv Pref Palt := by
    have hbin := binaryKL_ge_of_gap (probEvent_nonneg _ _) (probEvent_le_one _ _)
      hb_pos hPalt_E hb₀_lt hgap
    have hinv : 1 / (δ / (M' : ℝ)) = (M' : ℝ) / δ := by field_simp [hδ0.ne', hM'_pos.ne']
    rw [hinv] at hbin
    exact hbin.trans hdpi
  -- Upper bound on `klDiv Pref Palt` via `kl_chain_rule` + `adaptive_kl_chain_rule_avg`.
  let rate : ℝ := 8896 * (R : ℝ) / (M' : ℝ) * (2 * ε) ^ 2 * min (B : ℝ) (d : ℝ)
  have hkl_upper : klDiv Pref Palt ≤
      rate * ((Fintype.card (Fin M' → Bool) : ℝ)⁻¹ * ∑ s : Fin M' → Bool, prot.expectedCopies (ρ s)) := by
    have hchain := kl_chain_rule prior prior Kref Kalt (absCont_refl prior)
      (fun si _ => hac_trans si.1 _)
    have hkl0 : klDiv prior prior = 0 := by
      unfold klDiv
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with h
      · rfl
      · rw [div_self h, Real.log_one, mul_zero]
    rw [hchain, hkl0, zero_add]
    have hcard_si : (Fintype.card ((Fin M' → Bool) × Fin M') : ℝ) =
        (Fintype.card (Fin M' → Bool) : ℝ) * (M' : ℝ) := by
      simp [Fintype.card_prod]
    have : Nonempty (Fin M') := ⟨⟨0, by omega⟩⟩
    have hsplit : probExpect prior (fun si => klDiv (Kref si) (Kalt si)) =
        (Fintype.card (Fin M' → Bool) : ℝ)⁻¹ *
          ∑ s : Fin M' → Bool, probExpect (ProbDistribution.uniform : ProbDistribution (Fin M'))
            (fun i => klDiv (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ s)))
              (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ (Function.update s i (!s i)))))) := by
      simp only [probExpect, prior, ProbDistribution.uniform, ProbDistribution.funlike_apply,
        one_div, Finset.card_univ, Fintype.sum_prod_type, ← Finset.mul_sum, hcard_si,
        Fintype.card_fin]
      rw [mul_inv, mul_assoc]
    rw [hsplit]
    have hper_s : ∀ s : Fin M' → Bool,
        probExpect (ProbDistribution.uniform : ProbDistribution (Fin M'))
          (fun i => klDiv (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ s)))
            (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ (Function.update s i (!s i)))))) ≤
        rate * prot.expectedCopies (ρ s) := by
      intro s
      apply AdaptiveBatchProtocol.adaptive_kl_chain_rule_avg
        (ProbDistribution.uniform : ProbDistribution (Fin M')) prot
        (AdaptiveBatchProtocol.iidSupply (ρ s))
        (fun i => AdaptiveBatchProtocol.iidSupply (ρ (Function.update s i (!s i))))
        rate
      · intro i k _ _ Λ
        exact absCont_measure_of_posDef Λ _ _ (npow_posDef (hρ_pd _) k)
      · intro k hk m_out Λ
        simp only [probExpect, ProbDistribution.uniform, ProbDistribution.funlike_apply,
          one_div, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum,
          AdaptiveBatchProtocol.iidSupply]
        have hs := hstep_sum s k m_out Λ
        have hminB : min (k : ℝ) (d : ℝ) ≤ min (B : ℝ) (d : ℝ) :=
          min_le_min_right (d : ℝ) (by exact_mod_cast hk)
        calc (M' : ℝ)⁻¹ * ∑ i : Fin M', _
            ≤ (M' : ℝ)⁻¹ * (8896 * (R : ℝ) * (2 * ε) ^ 2 * (k : ℝ) * min (k : ℝ) (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hs (by positivity)
          _ ≤ (M' : ℝ)⁻¹ * (8896 * (R : ℝ) * (2 * ε) ^ 2 * (k : ℝ) * min (B : ℝ) (d : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hminB (by positivity)) (by positivity)
          _ = rate * (k : ℝ) := by dsimp [rate]; ring
    calc (Fintype.card (Fin M' → Bool) : ℝ)⁻¹ * ∑ s : Fin M' → Bool, _
        ≤ (Fintype.card (Fin M' → Bool) : ℝ)⁻¹ * ∑ s : Fin M' → Bool, (rate * prot.expectedCopies (ρ s)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hper_s s) (by positivity)
      _ = rate * ((Fintype.card (Fin M' → Bool) : ℝ)⁻¹ * ∑ s : Fin M' → Bool, prot.expectedCopies (ρ s)) := by
          rw [← Finset.mul_sum]; ring
  have hlog_pos : 0 < Real.log ((M' : ℝ) / δ) :=
    Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hB1 : 1 ≤ B := by
    by_contra hB0
    have hBz : B = 0 := by omega
    subst hBz
    have hrate0 : rate = 0 := by simp [rate]
    rw [hrate0, zero_mul] at hkl_upper
    linarith
  refine ⟨hB1, ?_⟩
  have hd1 : 1 ≤ d := le_trans (hms1 ⟨0, by omega⟩) (hmsd ⟨0, by omega⟩)
  have hmin_pos : 0 < min (B : ℝ) (d : ℝ) := lt_min (by positivity) (by positivity)
  have hrate_pos : 0 < rate := by
    dsimp [rate]; positivity
  -- Average expected copies satisfies the lower bound, hence some `s` attains it.
  have havg_ge : (1 / (216 * 8896 : ℝ)) * ((M' : ℝ) / (R : ℝ)) * Real.log ((M' : ℝ) / δ) /
        ((2 * ε) ^ 2 * min (B : ℝ) (d : ℝ)) ≤
      (Fintype.card (Fin M' → Bool) : ℝ)⁻¹ * ∑ s : Fin M' → Bool, prot.expectedCopies (ρ s) := by
    have hdiv := (div_le_iff₀' hrate_pos).mpr (hkl_lower.trans hkl_upper)
    have hrew : (1 / 216 : ℝ) * Real.log ((M' : ℝ) / δ) / rate =
        (1 / (216 * 8896 : ℝ)) * ((M' : ℝ) / (R : ℝ)) * Real.log ((M' : ℝ) / δ) /
          ((2 * ε) ^ 2 * min (B : ℝ) (d : ℝ)) := by
      dsimp [rate]
      have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
      field_simp [hRpos.ne', hM'_pos.ne', hε0.ne', hmin_pos.ne']
    linarith
  by_contra hall
  push Not at hall
  have hlt : ∑ s : Fin M' → Bool, prot.expectedCopies (ρ s) <
      ∑ _s : Fin M' → Bool, ((1 / (216 * 8896 : ℝ)) * ((M' : ℝ) / (R : ℝ)) * Real.log ((M' : ℝ) / δ) /
          ((2 * ε) ^ 2 * min (B : ℝ) (d : ℝ))) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨fun _ => true⟩)
    intro s _; exact hall s
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  have hcs_pos : (0 : ℝ) < (Fintype.card (Fin M' → Bool) : ℝ) := by positivity
  have hlt' := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hcs_pos)
  rw [← mul_assoc, inv_mul_cancel₀ hcs_pos.ne', one_mul] at hlt'
  linarith

private lemma prop_sign_kl_arith {M R dNat B : ℕ} (hM : 2 ≤ M)
    (hR1 : 1 ≤ R) (hd1 : 1 ≤ dNat) (hdM : dNat ≤ M) (hB1 : 1 ≤ B)
    (hRd : R * dNat ≤ M + dNat)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hd_fl : (1 / 32 : ℝ) * min (M : ℝ) (ε ^ (-2 : ℤ)) ≤ (dNat : ℝ)) :
    (1 / (10 ^ 9 : ℝ)) * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) *
      max 1 (min (M : ℝ) (ε ^ (-2 : ℤ)) / (B : ℝ)) ≤
    (1 / (216 * 8896 : ℝ)) * ((M : ℝ) / (R : ℝ)) * Real.log ((M : ℝ) / δ) /
      ((2 * ε) ^ 2 * min (B : ℝ) (dNat : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (dNat : ℝ) := by positivity
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hMR : (dNat : ℝ) / 2 ≤ (M : ℝ) / (R : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hR_pos]
    have h1 : (R : ℝ) * (dNat : ℝ) ≤ (M : ℝ) + (dNat : ℝ) := by exact_mod_cast hRd
    have h2 : (dNat : ℝ) ≤ (M : ℝ) := by exact_mod_cast hdM
    linarith
  have hratio : (1 / 64 : ℝ) * max 1 (min (M : ℝ) (ε ^ (-2 : ℤ)) / (B : ℝ)) ≤
      ((M : ℝ) / (R : ℝ)) / min (B : ℝ) (dNat : ℝ) := by
    have hmin_pos : 0 < min (B : ℝ) (dNat : ℝ) := lt_min hB_pos hd_pos
    have h1 : (1 / 2 : ℝ) * max 1 ((dNat : ℝ) / (B : ℝ)) ≤ ((M : ℝ) / (R : ℝ)) / min (B : ℝ) (dNat : ℝ) := by
      have hstep : (dNat : ℝ) / (2 * min (B : ℝ) (dNat : ℝ)) ≤ ((M : ℝ) / (R : ℝ)) / min (B : ℝ) (dNat : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hmin_pos]
        have := mul_le_mul_of_nonneg_right hMR hmin_pos.le
        linarith
      refine le_trans ?_ hstep
      rcases le_total (B : ℝ) (dNat : ℝ) with hBd | hdB
      · rw [min_eq_left hBd, max_eq_right ((one_le_div hB_pos).mpr hBd)]
        exact le_of_eq (by field_simp [hB_pos.ne'])
      · rw [min_eq_right hdB, max_eq_left ((div_le_one hB_pos).mpr hdB)]
        exact le_of_eq (by field_simp [hd_pos.ne'])
    have h2 : (1 / 32 : ℝ) * max 1 (min (M : ℝ) (ε ^ (-2 : ℤ)) / (B : ℝ)) ≤
        max 1 ((dNat : ℝ) / (B : ℝ)) := by
      rw [mul_max_of_nonneg _ _ (by norm_num)]
      apply max_le
      · linarith [le_max_left (1 : ℝ) ((dNat : ℝ) / (B : ℝ))]
      · have : (1 / 32 : ℝ) * (min (M : ℝ) (ε ^ (-2 : ℤ)) / (B : ℝ)) ≤ (dNat : ℝ) / (B : ℝ) := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hB_pos]; exact hd_fl
        exact this.trans (le_max_right _ _)
    linarith
  have hlog_ge : (1 / 2 : ℝ) * paperLog ((M : ℝ) / δ) ≤ Real.log ((M : ℝ) / δ) :=
    half_paperLog_le_log (by
      have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      rw [le_div_iff₀ hδ0]; linarith)
  have hmin_pos : 0 < min (B : ℝ) (dNat : ℝ) := lt_min hB_pos hd_pos
  have hrew : (1 / (216 * 8896 : ℝ)) * ((M : ℝ) / (R : ℝ)) * Real.log ((M : ℝ) / δ) /
      ((2 * ε) ^ 2 * min (B : ℝ) (dNat : ℝ)) =
      (1 / (4 * 216 * 8896 : ℝ)) * ε ^ (-2 : ℤ) * Real.log ((M : ℝ) / δ) *
      (((M : ℝ) / (R : ℝ)) / min (B : ℝ) (dNat : ℝ)) := by
    rw [_root_.zpow_neg, zpow_two]
    field_simp [hR_pos.ne', hε0.ne', hmin_pos.ne']
    ring
  rw [hrew]
  have hε2_pos : 0 < ε ^ (-2 : ℤ) := by rw [_root_.zpow_neg, zpow_two]; positivity
  have hp_pos : 0 < paperLog ((M : ℝ) / δ) := paperLog_pos _
  have hmax_pos : 0 < max (1 : ℝ) (min (M : ℝ) (ε ^ (-2 : ℤ)) / (B : ℝ)) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog_nn : 0 ≤ Real.log ((M : ℝ) / δ) := le_trans (by positivity) hlog_ge
  have hprod_ge :
      (1 / (4 * 216 * 8896 : ℝ)) * ε ^ (-2 : ℤ) * ((1 / 2 : ℝ) * paperLog ((M : ℝ) / δ)) *
        ((1 / 64 : ℝ) * max 1 (min (M : ℝ) (ε ^ (-2 : ℤ)) / (B : ℝ))) ≤
      (1 / (4 * 216 * 8896 : ℝ)) * ε ^ (-2 : ℤ) * Real.log ((M : ℝ) / δ) *
        (((M : ℝ) / (R : ℝ)) / min (B : ℝ) (dNat : ℝ)) := by
    gcongr
  have hconst : (1 / (10 ^ 9 : ℝ)) ≤ (1 / (4 * 216 * 8896 : ℝ)) * (1 / 2) * (1 / 64) := by
    norm_num
  have hfac_nn : 0 ≤ ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) *
      max 1 (min (M : ℝ) (ε ^ (-2 : ℤ)) / (B : ℝ)) := by positivity
  calc (1 / (10 ^ 9 : ℝ)) * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) *
        max 1 (min (M : ℝ) (ε ^ (-2 : ℤ)) / (B : ℝ))
      = (1 / (10 ^ 9 : ℝ)) * (ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) *
        max 1 (min (M : ℝ) (ε ^ (-2 : ℤ)) / (B : ℝ))) := by ring
    _ ≤ ((1 / (4 * 216 * 8896 : ℝ)) * (1 / 2) * (1 / 64)) *
        (ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) *
          max 1 (min (M : ℝ) (ε ^ (-2 : ℤ)) / (B : ℝ))) :=
        mul_le_mul_of_nonneg_right hconst hfac_nn
    _ = (1 / (4 * 216 * 8896 : ℝ)) * ε ^ (-2 : ℤ) * ((1 / 2 : ℝ) * paperLog ((M : ℝ) / δ)) *
        ((1 / 64 : ℝ) * max 1 (min (M : ℝ) (ε ^ (-2 : ℤ)) / (B : ℝ))) := by ring
    _ ≤ _ := hprod_ge

/-- **Proposition I.1 (`prop:sign-kl`, `app_signs.tex` L14):**
    For `M ≥ 2`, `0 < ε ≤ 1/4`, `0 < δ < 1/2`, there exist `n ≤ M` qubits, `M` Pauli strings `P`,
    and a family of states `ρ s` ALL sharing the exact same magnitudes `|Tr(ρ Q)|` on EVERY
    `n`-qubit Pauli string `Q` (including off-list Paulis!), such that every adaptive batch-`B`
    protocol succeeding with probability `≥ 1 - δ` on all `ρ s` requires expected copies
    `N = Ω(ε⁻² paperLog(M / δ) * max(1, min(M, ε⁻²) / B))`. -/
theorem prop_sign_kl (M : ℕ) (hM : 2 ≤ M) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ (n : ℕ) (_ : n ≤ M) (P : Fin M → PauliString n)
      (ρ : (Fin M → Bool) → MState (QubitVec n)),
      (∀ s₁ s₂ Q, |(ρ s₁).exp_val (pauliHerm Q)| = |(ρ s₂).exp_val (pauliHerm Q)|) ∧
      ∀ (B : ℕ) (prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B),
        (∀ s : Fin M → Bool,
          1 - δ ≤ @protocolEventProb _ _ _ _ B prot (ρ s) (pauliEstSuccess P ε (ρ s)) (Classical.decPred _)) →
        1 ≤ B ∧ ∃ s : Fin M → Bool,
          (1 / (10 ^ 9 : ℝ)) * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) *
            max 1 (min (M : ℝ) (ε ^ (-2 : ℤ)) / (B : ℝ)) ≤ prot.expectedCopies (ρ s) := by
  let dNat : ℕ := min M (Nat.floor (1 / (16 * ε ^ 2)))
  have h16_ge : (1 : ℝ) ≤ 1 / (16 * ε ^ 2) := by
    rw [one_le_div (by positivity)]; nlinarith
  have hfl_ge1 : 1 ≤ Nat.floor (1 / (16 * ε ^ 2)) := Nat.le_floor (by simpa using h16_ge)
  have hd_ge1 : 1 ≤ dNat := le_min (by omega) hfl_ge1
  have hd_leM : dNat ≤ M := min_le_left _ _
  let R : ℕ := (M + dNat - 1) / dNat
  have hR_ge1 : 1 ≤ R := Nat.div_pos (by omega) (by omega)
  let ms : Fin R → ℕ := fun r => min dNat (M - r.val * dNat)
  have hRd_le : R * dNat ≤ M + dNat - 1 := Nat.div_mul_le_self (M + dNat - 1) dNat
  have hR_mul_ge : M ≤ R * dNat := by
    have hdiv : dNat * R + (M + dNat - 1) % dNat = M + dNat - 1 := Nat.div_add_mod (M + dNat - 1) dNat
    have hmod : (M + dNat - 1) % dNat < dNat := Nat.mod_lt (M + dNat - 1) (by omega)
    have hcomm : dNat * R = R * dNat := mul_comm _ _
    omega
  have hR_mul_lt : (R - 1) * dNat < M := by
    have hmul : (R - 1) * dNat + dNat = R * dNat := by
      have : R - 1 + 1 = R := by omega
      calc (R - 1) * dNat + dNat = (R - 1 + 1) * dNat := by ring
        _ = R * dNat := by rw [this]
    omega
  have hms1 : ∀ r : Fin R, 1 ≤ ms r := by
    intro r
    have hr : r.val ≤ R - 1 := by omega
    have hlt : r.val * dNat < M := lt_of_le_of_lt (Nat.mul_le_mul_right dNat hr) hR_mul_lt
    exact le_min hd_ge1 (by omega)
  have hmsd : ∀ r : Fin R, ms r ≤ dNat := fun r => min_le_left _ _
  have hsum_ms : ∑ r : Fin R, ms r = M := by
    have hR1 : R = (R - 1) + 1 := by omega
    have hrec : ∀ k : ℕ, k * dNat ≤ M → ∑ r ∈ Finset.range k, min dNat (M - r * dNat) = k * dNat := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk
          have hk' : k * dNat + dNat ≤ M := by linarith [show (k + 1) * dNat = k * dNat + dNat by ring]
          rw [Finset.sum_range_succ, ih (by omega)]
          have hmin : min dNat (M - k * dNat) = dNat := min_eq_left (by omega)
          rw [hmin]; ring
    have hsum_range : ∑ r : Fin R, ms r = ∑ r ∈ Finset.range R, min dNat (M - r * dNat) :=
      Fin.sum_univ_eq_sum_range (fun r => min dNat (M - r * dNat)) R
    rw [hsum_range, hR1, Finset.sum_range_succ, hrec (R - 1) (le_of_lt hR_mul_lt)]
    have hlast : min dNat (M - (R - 1) * dNat) = M - (R - 1) * dNat := by
      apply min_eq_right
      have hmul : (R - 1) * dNat + dNat = R * dNat := by
        have : R - 1 + 1 = R := by omega
        calc (R - 1) * dNat + dNat = (R - 1 + 1) * dNat := by ring
          _ = R * dNat := by rw [this]
      omega
    rw [hlast]; omega
  have hbm : ∀ r, (ms r : ℝ) * (2 * ε) ^ 2 ≤ 1 / 4 := by
    intro r
    have hfl : (Nat.floor (1 / (16 * ε ^ 2)) : ℝ) ≤ 1 / (16 * ε ^ 2) := Nat.floor_le (by positivity)
    have hmr : (ms r : ℝ) ≤ 1 / (16 * ε ^ 2) :=
      (by exact_mod_cast (hmsd r).trans (min_le_right M _) : (ms r : ℝ) ≤ _).trans hfl
    have hmul := mul_le_mul_of_nonneg_right hmr (show (0 : ℝ) ≤ (2 * ε) ^ 2 by positivity)
    have hsimp : (1 / (16 * ε ^ 2)) * (2 * ε) ^ 2 = 1 / 4 := by field_simp [hε0.ne']; ring
    linarith
  have hM2' : 2 ≤ ∑ r : Fin R, ms r := by omega
  obtain ⟨hmag_base, hlb_prot⟩ := multiBlock_sign_kl_lb hR_ge1 ms 0 hms1 hmsd hM2' hε0 hbm hδ0 hδ1
  have hn_le : (∑ r : Fin R, (ms r + 1) / 2) + 0 ≤ M := by
    rw [add_zero, ← hsum_ms]
    refine Finset.sum_le_sum fun r _ => ?_
    have := hms1 r; omega
  let eM : Fin M ≃ Fin (∑ r : Fin R, ms r) := finCongr hsum_ms.symm
  let P : Fin M → PauliString ((∑ r : Fin R, (ms r + 1) / 2) + 0) :=
    fun i => multiBlockPauli ms 0 (eM i)
  let ρ : (Fin M → Bool) → MState (QubitVec ((∑ r : Fin R, (ms r + 1) / 2) + 0)) :=
    fun s => multiBlockSignState ms 0 hbm (fun i => s (eM.symm i))
  refine ⟨(∑ r : Fin R, (ms r + 1) / 2) + 0, hn_le, P, ρ, fun s₁ s₂ Q => hmag_base _ _ Q, ?_⟩
  intro B prot hsucc
  let prot' := protocolMapOut (fun (v : Fin M → ℝ) j => v (eM.symm j)) prot
  have hsucc' : ∀ s : Fin (∑ r : Fin R, ms r) → Bool,
      1 - δ ≤ @protocolEventProb _ _ _ _ B prot' (multiBlockSignState ms 0 hbm s)
        (pauliEstSuccess (multiBlockPauli ms 0) ε (multiBlockSignState ms 0 hbm s))
        (Classical.decPred _) := by
    intro s
    have hm := (@protocolMapOut_event_and_copies _ _ _ _ _ B
      (fun (v : Fin M → ℝ) j => v (eM.symm j)) prot (multiBlockSignState ms 0 hbm s)
      (pauliEstSuccess (multiBlockPauli ms 0) ε (multiBlockSignState ms 0 hbm s))
      (Classical.decPred _)).1
    have hreq : ρ (fun i => s (eM i)) = multiBlockSignState ms 0 hbm s := by
      simp only [ρ, Equiv.apply_symm_apply]
    have hpred : (fun v : Fin M → ℝ =>
        pauliEstSuccess (multiBlockPauli ms 0) ε (multiBlockSignState ms 0 hbm s) (fun j => v (eM.symm j))) =
        pauliEstSuccess P ε (ρ (fun i => s (eM i))) := by
      funext v; apply propext
      rw [hreq]
      constructor
      · intro h i; simpa [P] using h (eM i)
      · intro h j; simpa [P] using h (eM.symm j)
    have hprot_eq : @protocolEventProb _ _ _ _ B prot (multiBlockSignState ms 0 hbm s)
        (fun v => pauliEstSuccess (multiBlockPauli ms 0) ε (multiBlockSignState ms 0 hbm s) (fun j => v (eM.symm j)))
        (Classical.decPred _) =
      @protocolEventProb _ _ _ _ B prot (ρ (fun i => s (eM i)))
        (pauliEstSuccess P ε (ρ (fun i => s (eM i)))) (Classical.decPred _) := by
      rw [hreq]
      unfold protocolEventProb
      simp only [probEvent_eq_expect]
      refine Finset.sum_congr rfl fun t _ => ?_
      have ht := congrFun hpred (AdaptiveBatchProtocol.transcriptOut t)
      by_cases h1 : pauliEstSuccess (multiBlockPauli ms 0) ε (multiBlockSignState ms 0 hbm s)
          (fun j => AdaptiveBatchProtocol.transcriptOut t (eM.symm j))
      · have h2 : pauliEstSuccess P ε (multiBlockSignState ms 0 hbm s) (AdaptiveBatchProtocol.transcriptOut t) := by
          rw [← hreq]; exact ht.mp h1
        simp [h1, h2]
      · have h2 : ¬ pauliEstSuccess P ε (multiBlockSignState ms 0 hbm s) (AdaptiveBatchProtocol.transcriptOut t) := by
          rw [← hreq]; exact fun hc => h1 (ht.mpr hc)
        simp [h1, h2]
    rw [hm, hprot_eq]
    exact hsucc (fun i => s (eM i))
  obtain ⟨hB1, s₀, hs₀⟩ := hlb_prot B prot' hsucc'
  refine ⟨hB1, fun i => s₀ (eM i), ?_⟩
  have hreq : ρ (fun i => s₀ (eM i)) = multiBlockSignState ms 0 hbm s₀ := by
    simp only [ρ, Equiv.apply_symm_apply]
  have hcopy : prot'.expectedCopies (multiBlockSignState ms 0 hbm s₀) =
      prot.expectedCopies (ρ (fun i => s₀ (eM i))) := by
    rw [hreq]; exact (protocolMapOut_event_and_copies _ prot (multiBlockSignState ms 0 hbm s₀) (fun _ => True)).2
  rw [← hcopy]
  have hd_lb : (1 / 32 : ℝ) * min (M : ℝ) (ε ^ (-2 : ℤ)) ≤ (dNat : ℝ) := by
    have hfl_ge : 1 / (32 * ε ^ 2) ≤ (Nat.floor (1 / (16 * ε ^ 2)) : ℝ) := by
      have h1 := Nat.lt_floor_add_one (1 / (16 * ε ^ 2))
      have h2 : (1 : ℝ) ≤ (Nat.floor (1 / (16 * ε ^ 2)) : ℝ) := by exact_mod_cast hfl_ge1
      have hhalf : 1 / (32 * ε ^ 2) = (1 / 2) * (1 / (16 * ε ^ 2)) := by ring
      linarith
    have hfl_eq : 1 / (32 * ε ^ 2) = (1 / 32 : ℝ) * ε ^ (-2 : ℤ) := by
      rw [_root_.zpow_neg, zpow_two]; field_simp [hε0.ne']
    rw [hfl_eq] at hfl_ge
    dsimp [dNat]
    rw [Nat.cast_min]
    apply le_min
    · have : min (M : ℝ) (ε ^ (-2 : ℤ)) ≤ (M : ℝ) := min_le_left _ _
      linarith
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans hfl_ge
  have hsum_cast : ((∑ r : Fin R, ms r : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hsum_ms
  rw [hsum_cast] at hs₀
  exact (prop_sign_kl_arith hM hR_ge1 hd_ge1 hd_leM hB1 (by omega) hε0 hδ0 hδ1 hd_lb).trans hs₀

end PauliSignKL

/-! ## Section 5: Optimal Copy Count with Pairs (`cor:pair-benchmark`, `app_signs.tex` L81–101) -/

section PairBenchmark

/-- Lift a single-copy POVM on `d` to a 1-copy batch POVM on `Fin 1 → d`. -/
def povmSingleCopy {X d : Type*} [Fintype X] [Fintype d] [DecidableEq d]
    (Λ : POVM X d) : POVM X (Fin 1 → d) :=
  povmReindex Λ (Equiv.funUnique (Fin 1) d)

lemma povmSingleCopy_measure {X d : Type*} [Fintype X] [Fintype d] [DecidableEq d]
    (Λ : POVM X d) (ρ : MState d) :
    (povmSingleCopy Λ).measure (ρ ⊗ᴹ^ 1) = Λ.measure ρ := by
  unfold povmSingleCopy
  rw [povmReindex_measure]
  congr 1
  apply MState.ext_m
  ext x y
  change ∏ _ : Fin 1, ρ.m x y = ρ.m x y
  simp

/-- Reindex the outcome space of a POVM along `e : Y ≃ X`. -/
def povmReindexOut {X Y d : Type*} [Fintype X] [Fintype Y] [Fintype d] [DecidableEq d]
    (Λ : POVM X d) (e : Y ≃ X) : POVM Y d where
  mats y := Λ.mats (e y)
  nonneg y := Λ.nonneg (e y)
  normalized := by
    rw [Equiv.sum_comp e]
    exact Λ.normalized

lemma povmReindexOut_measure {X Y d : Type*} [Fintype X] [Fintype Y] [Fintype d] [DecidableEq d]
    (Λ : POVM X d) (e : Y ≃ X) (ρ : MState d) (y : Y) :
    ((povmReindexOut Λ e).measure ρ y : ℝ) = (Λ.measure ρ (e y) : ℝ) := rfl

lemma probExpect_povmReindexOut {X Y d : Type*} [Fintype X] [Fintype Y] [Fintype d] [DecidableEq d]
    (Λ : POVM X d) (e : Y ≃ X) (ρ : MState d) (f : X → ℝ) :
    probExpect ((povmReindexOut Λ e).measure ρ) (fun y => f (e y)) =
      probExpect (Λ.measure ρ) f := by
  unfold probExpect
  exact Equiv.sum_comp e fun x => (Λ.measure ρ x : ℝ) * f x

/-- Sequential measurement of `L` POVMs, repeating each independently `T` times. -/
def seqMeasureList {d : Type} [Fintype d] [DecidableEq d] {B k m : ℕ}
    (hk : k ≤ B) (hm : 0 < m) :
    (L : ℕ) → (Fin L → POVM (Fin m) (Fin k → d)) → (T : ℕ) →
      AdaptiveBatchProtocol d (Fin L → Fin T → Fin m) B
  | 0, _, _ => .halt Fin.elim0
  | L + 1, Λs, T =>
      protocolMapOut (fun p => Fin.cons (α := fun _ => Fin T → Fin m) p.1 p.2)
        (protocolBindPair (repeatMeasureClean hk hm (Λs 0) T)
          (fun _ => seqMeasureList hk hm L (fun i => Λs i.succ) T))

lemma seqMeasureList_law_and_copies {d : Type} [Fintype d] [DecidableEq d] {B k m : ℕ}
    (hk : k ≤ B) (hm : 0 < m) :
    ∀ (L : ℕ) (Λs : Fin L → POVM (Fin m) (Fin k → d)) (T : ℕ) (ρ : MState d),
      (seqMeasureList hk hm L Λs T).protocolLaw ρ =
        probProdPi (fun l : Fin L => probProdPi (fun _ : Fin T => (Λs l).measure (ρ ⊗ᴹ^ k))) ∧
      (seqMeasureList hk hm L Λs T).expectedCopies ρ = (L : ℝ) * (T : ℝ) * (k : ℝ)
  | 0, Λs, T, ρ => by
      constructor
      · ext f
        have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
        subst hf
        simp [seqMeasureList, AdaptiveBatchProtocol.protocolLaw, outputLaw_halt, probProdPi_apply]
      · simp [seqMeasureList, AdaptiveBatchProtocol.expectedCopies,
          AdaptiveBatchProtocol.expectedCopiesSupply_halt]
  | L + 1, Λs, T, ρ => by
      have ih := seqMeasureList_law_and_copies hk hm L (fun i => Λs i.succ) T ρ
      have hrep := repeatMeasureClean_law_and_copies hk hm (Λs 0) T ρ
      have hbind := protocolBindPair_law_and_copies (repeatMeasureClean hk hm (Λs 0) T)
        (fun _ => seqMeasureList hk hm L (fun i => Λs i.succ) T) ρ
      have hmap := protocolMapOut_law_and_copies
        (fun p : (Fin T → Fin m) × (Fin L → Fin T → Fin m) =>
          Fin.cons (α := fun _ => Fin T → Fin m) p.1 p.2)
        (protocolBindPair (repeatMeasureClean hk hm (Λs 0) T)
          (fun _ => seqMeasureList hk hm L (fun i => Λs i.succ) T)) ρ
      constructor
      · ext f
        rw [seqMeasureList, hmap.1, hbind.1, hrep.1, probMap_apply]
        have hpair : ∀ p : (Fin T → Fin m) × (Fin L → Fin T → Fin m),
            (Fin.cons (α := fun _ => Fin T → Fin m) p.1 p.2 = f) ↔ p = (f 0, Fin.tail f) := by
          intro ⟨a, b⟩
          constructor
          · intro heq
            refine Prod.ext ?_ ?_
            · have := congrFun heq 0; simpa [Fin.cons] using this
            · funext i; have := congrFun heq i.succ; simpa [Fin.cons, Fin.tail] using this
          · rintro ⟨rfl, rfl⟩; exact Fin.cons_self_tail f
        rw [Finset.sum_filter, Finset.sum_eq_single (f 0, Fin.tail f)]
        · rw [ite_eq_left_iff.mpr fun h => (h (Fin.cons_self_tail f)).elim, probBind_apply, ih.1]
          symm
          rw [probProdPi_apply, Fin.prod_univ_succ]
          rfl
        · intro p _ hp
          have hne : ¬ (Fin.cons (α := fun _ => Fin T → Fin m) p.1 p.2 = f) :=
            fun h => hp ((hpair p).mp h)
          simp only [hne, ↓reduceIte]
        · simp
      · rw [seqMeasureList, hmap.2, hbind.2, hrep.2]
        simp_rw [ih.2, probExpect_const]
        push_cast; ring

/-- Coordinate marginal event identity for `probProdPi`. -/
lemma probEvent_eval_probProdPi {L : ℕ} {α : Fin L → Type*} [∀ l, Fintype (α l)]
    (π : ∀ l, ProbDistribution (α l)) (l₀ : Fin L) (E : α l₀ → Prop) [DecidablePred E] :
    probEvent (probProdPi π) (fun x => E (x l₀)) = probEvent (π l₀) E := by
  rw [probEvent_eq_expect, probEvent_eq_expect]
  have h : (fun x : ∀ l, α l => if E (x l₀) then (1 : ℝ) else 0) =
      fun x => ∏ l : Fin L, if hl : l = l₀ then (if E (hl ▸ x l) then (1 : ℝ) else 0) else 1 := by
    funext x
    rw [Finset.prod_eq_single l₀]
    · simp
    · intro l _ hl; simp [hl]
    · simp
  rw [h, probExpect_prodPi_prod
    (g := fun l y => if hl : l = l₀ then (if E (hl ▸ y) then (1 : ℝ) else 0) else 1),
    Finset.prod_eq_single l₀]
  · simp
  · intro l _ hl; simp [hl, probExpect_const]
  · simp

/-- Union bound over a finite `Finset` of events. -/
lemma probEvent_exists_le_sum {α ι : Type*} [Fintype α] [Fintype ι]
    (p : ProbDistribution α) (E : ι → α → Prop) [∀ i, DecidablePred (E i)]
    [DecidablePred (fun x => ∃ i : ι, E i x)] :
    probEvent p (fun x => ∃ i : ι, E i x) ≤ ∑ i : ι, probEvent p (E i) := by
  simp only [probEvent_eq_expect]
  have hsum : ∑ i : ι, probExpect p (fun x => if E i x then (1 : ℝ) else 0) =
      probExpect p (fun x => ∑ i : ι, if E i x then (1 : ℝ) else 0) := by
    unfold probExpect
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum Finset.univ _ _).symm
  rw [hsum]
  apply probExpect_mono
  intro x
  by_cases hex : ∃ i : ι, E i x
  · rcases hex with ⟨i₀, hi₀⟩
    simp only [show ∃ i : ι, E i x from ⟨i₀, hi₀⟩, ↓reduceIte]
    calc (1 : ℝ) = (if E i₀ x then (1 : ℝ) else 0) := by simp [hi₀]
      _ ≤ ∑ i : ι, if E i x then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun i => if E i x then (1 : ℝ) else 0)
          (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
  · simp only [hex, ↓reduceIte]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

/-- `probEvent` is invariant under pointwise equivalence of predicates (for any `DecidablePred` instances). -/
lemma probEvent_congr {α : Type*} [Fintype α] (p : ProbDistribution α)
    {E₁ E₂ : α → Prop} [DecidablePred E₁] [DecidablePred E₂]
    (h : ∀ x, E₁ x ↔ E₂ x) : probEvent p E₁ = probEvent p E₂ := by
  simp only [probEvent_eq_expect]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : E₁ x
  · simp [hx, (h x).mp hx]
  · simp [hx, mt (h x).mpr hx]

/-- Complement identity `probEvent p E₁ = 1 - probEvent p E₂` whenever `E₂ x ↔ ¬ E₁ x`
    (independent of `DecidablePred` instances). -/
lemma probEvent_eq_one_sub_of_iff_not {α : Type*} [Fintype α] (p : ProbDistribution α)
    {E₁ E₂ : α → Prop} [DecidablePred E₁] [DecidablePred E₂]
    (h : ∀ x, E₂ x ↔ ¬ E₁ x) : probEvent p E₁ = 1 - probEvent p E₂ := by
  have hsum : probEvent p E₁ + probEvent p E₂ = 1 := by
    simp only [probEvent_eq_expect]
    rw [← probExpect_add]
    have h1 : (fun x => (if E₁ x then (1 : ℝ) else 0) + (if E₂ x then (1 : ℝ) else 0)) = fun _ => 1 := by
      funext x
      by_cases hx : E₁ x
      · have hx2 : ¬ E₂ x := fun h2 => (h x).mp h2 hx
        simp [hx, hx2]
      · have hx2 : E₂ x := (h x).mpr hx
        simp [hx, hx2]
    rw [h1, probExpect_const]
  linarith

/-- Reusable Hoeffding + union bound for `T` i.i.d. shots of a single distribution `p`
    and `L ≥ 1` bounded payoffs `g : Fin L → α → ℝ` in `[-1, 1]`. -/
lemma hoeffding_union_bound {α : Type*} [Fintype α] {L T : ℕ}
    (hL : 1 ≤ L) (hT : 0 < T) (p : ProbDistribution α)
    (g : Fin L → α → ℝ) (hbound : ∀ l y, -1 ≤ g l y ∧ g l y ≤ 1)
    {τ δ₀ : ℝ} (hτ : 0 < τ) (hδ₀ : 0 < δ₀)
    (hT_ge : (2 / τ ^ 2) * Real.log (2 * (L : ℝ) / δ₀) ≤ (T : ℝ)) :
    1 - δ₀ ≤ @probEvent _ _ (probProdPi (fun _ : Fin T => p))
      (fun x => ∀ l : Fin L, |((T : ℝ)⁻¹ * ∑ t : Fin T, g l (x t)) - probExpect p (g l)| ≤ τ)
      (Classical.decPred _) := by
  classical
  set π := probProdPi (fun _ : Fin T => p)
  have hcomp : @probEvent _ _ π (fun x => ∀ l : Fin L,
        |((T : ℝ)⁻¹ * ∑ t : Fin T, g l (x t)) - probExpect p (g l)| ≤ τ) (Classical.decPred _) =
      1 - probEvent π (fun x => ∃ l : Fin L,
        τ < |((T : ℝ)⁻¹ * ∑ t : Fin T, g l (x t)) - probExpect p (g l)|) :=
    @probEvent_eq_one_sub_of_iff_not _ _ π _ _ (Classical.decPred _) _ fun x => by simp [not_le]
  rw [hcomp]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hper : ∀ l : Fin L, probEvent π
      (fun x => τ < |((T : ℝ)⁻¹ * ∑ t : Fin T, g l (x t)) - probExpect p (g l)|) ≤ δ₀ / (L : ℝ) := by
    intro l
    have hmono : probEvent π
        (fun x => τ < |((T : ℝ)⁻¹ * ∑ t : Fin T, g l (x t)) - probExpect p (g l)|) ≤
      probEvent π
        (fun x => τ ≤ |((T : ℝ)⁻¹ * ∑ t : Fin T, g l (x t)) - probExpect p (g l)|) :=
      probEvent_mono π fun _ hx => le_of_lt hx
    have hμ : (T : ℝ)⁻¹ * ∑ _t : Fin T, probExpect p (g l) = probExpect p (g l) := by
      have hTp : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
      simp [Finset.sum_const, Finset.card_univ, inv_mul_cancel_left₀ hTp.ne']
    have hh := hoeffding_avg hT (fun _ : Fin T => p) (fun _ => g l)
      (a := -1) (b := 1) (by norm_num) (fun _ y => hbound l y) hτ.le
    simp only [hμ] at hh
    have hexp_le : 2 * Real.exp (-2 * (T : ℝ) * τ ^ 2 / (1 - -1) ^ 2) ≤ δ₀ / (L : ℝ) := by
      have harg : -2 * (T : ℝ) * τ ^ 2 / (1 - -1) ^ 2 ≤ Real.log (δ₀ / (2 * (L : ℝ))) := by
        have hneg : Real.log (δ₀ / (2 * (L : ℝ))) = -Real.log (2 * (L : ℝ) / δ₀) := by
          rw [Real.log_div hδ₀.ne' (by positivity), Real.log_div (by positivity) hδ₀.ne']; ring
        rw [hneg]
        have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
        have hmul := mul_le_mul_of_nonneg_right hT_ge hτ2.le
        have hlhs : (2 / τ ^ 2) * Real.log (2 * (L : ℝ) / δ₀) * τ ^ 2 =
            2 * Real.log (2 * (L : ℝ) / δ₀) := by field_simp [hτ2.ne']
        linarith
      calc 2 * Real.exp (-2 * (T : ℝ) * τ ^ 2 / (1 - -1) ^ 2)
          ≤ 2 * Real.exp (Real.log (δ₀ / (2 * (L : ℝ)))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
        _ = 2 * (δ₀ / (2 * (L : ℝ))) := by rw [Real.exp_log (by positivity)]
        _ = δ₀ / (L : ℝ) := by field_simp [hL_pos.ne']
    exact hmono.trans (hh.trans hexp_le)
  have hunion : probEvent π (fun x => ∃ l : Fin L,
        τ < |((T : ℝ)⁻¹ * ∑ t : Fin T, g l (x t)) - probExpect p (g l)|) ≤ δ₀ := by
    calc probEvent π _
        ≤ ∑ l : Fin L, probEvent π
            (fun x => τ < |((T : ℝ)⁻¹ * ∑ t : Fin T, g l (x t)) - probExpect p (g l)|) :=
          probEvent_exists_le_sum π _
      _ ≤ ∑ _l : Fin L, (δ₀ / (L : ℝ)) := Finset.sum_le_sum fun l _ => hper l
      _ = δ₀ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_div_cancel₀ _ hL_pos.ne'
  linarith

/-- Continuity of Pauli expectation value `ρ ↦ Tr(ρ P)` on `MState (QubitVec n)`. -/
lemma continuous_pauli_exp_val {n : ℕ} (P : PauliString n) :
    Continuous (fun ρ : MState (QubitVec n) => ρ.exp_val (pauliHerm P)) := by
  have heq : (fun ρ : MState (QubitVec n) => ρ.exp_val (pauliHerm P)) =
      fun ρ => Complex.re (∑ x : QubitVec n, ∑ y : QubitVec n, ρ.m x y * pauliMat P y x) := by
    funext ρ
    change Complex.re (ρ.m * pauliMat P).trace = _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [heq]
  apply Complex.continuous_re.comp
  apply continuous_finsetSum
  intro x _
  apply continuous_finsetSum
  intro y _
  have hentry : Continuous (fun ρ : MState (QubitVec n) => ρ.m x y) :=
    (continuous_apply y).comp ((continuous_apply x).comp MState.Continuous_Matrix)
  exact hentry.mul continuous_const

/-- Finite `η`-net over `MState (QubitVec n)` approximating all squared Pauli expectations
    `(Tr(ρ P_i))^2` simultaneously within `η > 0` (`app_signs.tex` L93–95),
    constructed genuinely via `CompactSpace (MState (QubitVec n))`. -/
lemma exists_pauli_sq_net {n M : ℕ} (P : Fin M → PauliString n) {η : ℝ} (hη : 0 < η) :
    ∃ N_net : Finset (MState (QubitVec n)),
      ∀ ρ : MState (QubitVec n), ∃ σ ∈ N_net,
        ∀ i : Fin M, |(σ.exp_val (pauliHerm (P i))) ^ 2 - (ρ.exp_val (pauliHerm (P i))) ^ 2| < η := by
  let U : MState (QubitVec n) → Set (MState (QubitVec n)) := fun σ =>
    ⋂ i : Fin M, { ρ : MState (QubitVec n) |
      |(σ.exp_val (pauliHerm (P i))) ^ 2 - (ρ.exp_val (pauliHerm (P i))) ^ 2| < η }
  have hU_open : ∀ σ : MState (QubitVec n), IsOpen (U σ) := by
    intro σ
    apply isOpen_iInter_of_finite
    intro i
    have hcont : Continuous (fun ρ : MState (QubitVec n) =>
        |(σ.exp_val (pauliHerm (P i))) ^ 2 - (ρ.exp_val (pauliHerm (P i))) ^ 2|) :=
      continuous_abs.comp (continuous_const.sub ((continuous_pauli_exp_val (P i)).pow 2))
    exact isOpen_lt hcont continuous_const
  have hcover : (Set.univ : Set (MState (QubitVec n))) ⊆ ⋃ σ, U σ := by
    intro ρ _
    refine Set.mem_iUnion.mpr ⟨ρ, Set.mem_iInter.mpr fun i => ?_⟩
    simp [hη]
  obtain ⟨N_net, hsub⟩ := isCompact_univ.elim_finite_subcover U hU_open hcover
  refine ⟨N_net, fun ρ => ?_⟩
  have hmem := hsub (Set.mem_univ ρ)
  simp only [Set.mem_iUnion] at hmem
  rcases hmem with ⟨σ, hσ, hρU⟩
  exact ⟨σ, hσ, fun i => Set.mem_iInter.mp hρU i⟩

/-- Sequential single-copy Pauli estimator for any `B ≥ 1`, `M ≥ 2`, `0 < ε ≤ 1/4`, `0 < δ < 1/2`:
    estimates all `M` Pauli expectations within `ε` with prob `≥ 1 - δ` using
    `≤ 5 * M * ε⁻² * paperLog (M / δ)` copies (attains `cor:pair-benchmark` when `M ≤ ε⁻²`). -/
lemma pauli_seq_single_ub {n M B : ℕ} (hM : 2 ≤ M) (hB : 1 ≤ B)
    (P : Fin M → PauliString n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B,
      ∀ ρ : MState (QubitVec n),
        1 - δ ≤ @protocolEventProb _ _ _ _ B prot ρ (pauliEstSuccess P ε ρ) (Classical.decPred _) ∧
        prot.expectedCopies ρ ≤ 5 * (M : ℝ) * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) := by
  classical
  let T : ℕ := max 1 (Nat.ceil ((2 / ε ^ 2) * Real.log (2 * (M : ℝ) / δ)))
  have hT_pos : 0 < T := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let Λs : Fin M → POVM (Fin 2) (Fin 1 → QubitVec n) := fun i => povmSingleCopy (pauliPOVM (P i))
  let rawProt : AdaptiveBatchProtocol (QubitVec n) (Fin M → Fin T → Fin 2) B :=
    seqMeasureList hB (by norm_num) M Λs T
  let post : (Fin M → Fin T → Fin 2) → (Fin M → ℝ) :=
    fun outs i => (T : ℝ)⁻¹ * ∑ t : Fin T, if outs i t = 0 then (1 : ℝ) else -1
  let prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B := protocolMapOut post rawProt
  refine ⟨prot, fun ρ => ?_⟩
  have hraw := seqMeasureList_law_and_copies hB (by norm_num) M Λs T ρ
  have hmap := @protocolMapOut_event_and_copies _ _ _ _ _ B post rawProt ρ
    (pauliEstSuccess P ε ρ) (Classical.decPred _)
  constructor
  · rw [hmap.1, protocolEventProb_eq_protocolLaw, hraw.1]
    set π := probProdPi (fun l : Fin M => probProdPi (fun _ : Fin T => (Λs l).measure (ρ ⊗ᴹ^ 1)))
    have hcomp : @probEvent _ _ π (fun outs => pauliEstSuccess P ε ρ (post outs)) (Classical.decPred _) =
        1 - probEvent π (fun outs => ∃ i : Fin M, ε < |post outs i - ρ.exp_val (pauliHerm (P i))|) :=
      probEvent_eq_one_sub_of_iff_not π fun outs => by simp [pauliEstSuccess, not_le]
    rw [hcomp]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hper : ∀ i : Fin M,
        probEvent π (fun outs => ε < |post outs i - ρ.exp_val (pauliHerm (P i))|) ≤ δ / (M : ℝ) := by
      intro i
      rw [probEvent_eval_probProdPi
        (π := fun l : Fin M => probProdPi (fun _ : Fin T => (Λs l).measure (ρ ⊗ᴹ^ 1))) i
        (E := fun y => ε < |((T : ℝ)⁻¹ * ∑ t : Fin T, if y t = 0 then (1 : ℝ) else -1) -
          ρ.exp_val (pauliHerm (P i))|)]
      have hmeas : (Λs i).measure (ρ ⊗ᴹ^ 1) = (pauliPOVM (P i)).measure ρ :=
        povmSingleCopy_measure (pauliPOVM (P i)) ρ
      rw [hmeas]
      have hmono : probEvent (probProdPi fun _ : Fin T => (pauliPOVM (P i)).measure ρ)
          (fun y => ε < |((T : ℝ)⁻¹ * ∑ t : Fin T, if y t = 0 then (1 : ℝ) else -1) -
            ρ.exp_val (pauliHerm (P i))|) ≤
        probEvent (probProdPi fun _ : Fin T => (pauliPOVM (P i)).measure ρ)
          (fun y => ε ≤ |((T : ℝ)⁻¹ * ∑ t : Fin T, if y t = 0 then (1 : ℝ) else -1) -
            ρ.exp_val (pauliHerm (P i))|) :=
        probEvent_mono _ fun _ hx => le_of_lt hx
      have hμ : (T : ℝ)⁻¹ * ∑ _t : Fin T,
          probExpect ((pauliPOVM (P i)).measure ρ) (fun b : Fin 2 => if b = 0 then (1 : ℝ) else -1) =
          ρ.exp_val (pauliHerm (P i)) := by
        have hTp : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
        simp [pauliPOVM_expect, Finset.sum_const, Finset.card_univ, inv_mul_cancel_left₀ hTp.ne']
      have hh := hoeffding_avg hT_pos (fun _ : Fin T => (pauliPOVM (P i)).measure ρ)
        (fun _ b => if b = 0 then (1 : ℝ) else -1) (a := -1) (b := 1) (by norm_num)
        (fun _ b => by fin_cases b <;> norm_num) hε0.le
      simp only [hμ] at hh
      have hT_ge : (2 / ε ^ 2) * Real.log (2 * (M : ℝ) / δ) ≤ (T : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have harg : -2 * (T : ℝ) * ε ^ 2 / (1 - -1) ^ 2 ≤ Real.log (δ / (2 * (M : ℝ))) := by
        have hneg : Real.log (δ / (2 * (M : ℝ))) = -Real.log (2 * (M : ℝ) / δ) := by
          rw [Real.log_div hδ0.ne' (by positivity), Real.log_div (by positivity) hδ0.ne']; ring
        rw [hneg]
        have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
        have hmul := mul_le_mul_of_nonneg_right hT_ge hε2.le
        have hlhs : (2 / ε ^ 2) * Real.log (2 * (M : ℝ) / δ) * ε ^ 2 =
            2 * Real.log (2 * (M : ℝ) / δ) := by field_simp [hε2.ne']
        linarith
      have hexp_le : 2 * Real.exp (-2 * (T : ℝ) * ε ^ 2 / (1 - -1) ^ 2) ≤ δ / (M : ℝ) := by
        calc 2 * Real.exp (-2 * (T : ℝ) * ε ^ 2 / (1 - -1) ^ 2)
            ≤ 2 * Real.exp (Real.log (δ / (2 * (M : ℝ)))) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
          _ = 2 * (δ / (2 * (M : ℝ))) := by rw [Real.exp_log (by positivity)]
          _ = δ / (M : ℝ) := by field_simp [hM_pos.ne']
      exact hmono.trans (hh.trans hexp_le)
    have hunion : probEvent π (fun outs => ∃ i : Fin M,
          ε < |post outs i - ρ.exp_val (pauliHerm (P i))|) ≤ δ := by
      calc probEvent π _
          ≤ ∑ i : Fin M, probEvent π (fun outs => ε < |post outs i - ρ.exp_val (pauliHerm (P i))|) :=
            probEvent_exists_le_sum π _
        _ ≤ ∑ _i : Fin M, (δ / (M : ℝ)) := Finset.sum_le_sum fun i _ => hper i
        _ = δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_div_cancel₀ _ hM_pos.ne'
    linarith
  · rw [hmap.2, hraw.2, Nat.cast_one, mul_one]
    -- Bound `T ≤ 5 * ε⁻² * paperLog (M / δ)`.
    have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hMd4 : (4 : ℝ) ≤ (M : ℝ) / δ := by rw [le_div_iff₀ hδ0]; linarith
    have hlog2M : Real.log (2 * (M : ℝ) / δ) ≤ 2 * paperLog ((M : ℝ) / δ) := by
      have h1 : 2 * (M : ℝ) / δ ≤ ((M : ℝ) / δ) ^ 2 := by rw [mul_div_assoc]; nlinarith only [hMd4]
      have h2 : Real.log (2 * (M : ℝ) / δ) ≤ Real.log (((M : ℝ) / δ) ^ 2) :=
        Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      have hlog_le : Real.log ((M : ℝ) / δ) ≤ paperLog ((M : ℝ) / δ) := by
        rw [paperLog_eq_logb (by linarith), Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
        have hnn : 0 ≤ Real.log ((M : ℝ) / δ) := Real.log_nonneg (by linarith)
        nlinarith [log_two_le_one]
      norm_num at h2
      linarith
    have hε2_eq : 1 / ε ^ 2 = ε ^ (-2 : ℤ) := by
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast, one_div]
    have hε2_ge16 : (16 : ℝ) ≤ ε ^ (-2 : ℤ) := by
      rw [← hε2_eq, le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith
    have hp_ge1 : (1 : ℝ) ≤ paperLog ((M : ℝ) / δ) := by
      rw [paperLog_eq_logb (by linarith), Real.logb, one_le_div (Real.log_pos one_lt_two)]
      exact Real.log_le_log (by norm_num) (by linarith)
    have hT_le : (T : ℝ) ≤ 5 * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) := by
      dsimp only [T]
      rw [Nat.cast_max, Nat.cast_one]
      have h1le : 1 ≤ ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) := by nlinarith only [hε2_ge16, hp_ge1]
      apply max_le
      · linarith only [h1le]
      · have hceil : (Nat.ceil ((2 / ε ^ 2) * Real.log (2 * (M : ℝ) / δ)) : ℝ) ≤
            (2 / ε ^ 2) * Real.log (2 * (M : ℝ) / δ) + 1 := by
          have hnn : 0 ≤ (2 / ε ^ 2) * Real.log (2 * (M : ℝ) / δ) :=
            mul_nonneg (by positivity) (Real.log_nonneg (by rw [one_le_div hδ0]; linarith))
          exact (Nat.ceil_lt_add_one hnn).le
        have h2eq : (2 / ε ^ 2) = 2 * ε ^ (-2 : ℤ) := by rw [← hε2_eq]; ring
        rw [h2eq] at hceil ⊢
        have hmul := mul_le_mul_of_nonneg_left hlog2M (show (0 : ℝ) ≤ 2 * ε ^ (-2 : ℤ) by linarith only [hε2_ge16])
        have hmul' : 2 * ε ^ (-2 : ℤ) * Real.log (2 * (M : ℝ) / δ) ≤
            4 * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) := by
          linarith only [hmul, show 2 * ε ^ (-2 : ℤ) * (2 * paperLog ((M : ℝ) / δ)) =
            4 * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) by ring]
        linarith only [hceil, hmul', h1le]
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := by positivity
    nlinarith

/-- Bell-comparison Stage-2 single-copy estimator (`B = 1 ≤ B`): given a known reference state `σ`
    whose squared means fit `ρ` within `3 ε² / 8`, `T` single-copy shots of
    `povmAbsorbRight (povmReindex (bellPOVM n) e2) σ` estimate all `M` Pauli expectations of `ρ`
    within `ε` whenever all `M` empirical cross-means `ŵ_i` are within `ε² / 8` of `μ_i * ν_i`. -/
private lemma bell_stage2_accuracy {M : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (μ ν wHat : Fin M → ℝ)
    (hfit : ∀ i : Fin M, |(ν i) ^ 2 - (μ i) ^ 2| ≤ 3 * ε ^ 2 / 8)
    (hcross : ∀ i : Fin M, |wHat i - μ i * ν i| ≤ ε ^ 2 / 8) :
    ∀ i : Fin M, |(if |ν i| ≤ ε / 2 then (0 : ℝ) else wHat i / ν i) - μ i| ≤ ε := by
  intro i
  by_cases hsmall : |ν i| ≤ ε / 2
  · simp only [hsmall, ↓reduceIte, zero_sub, abs_neg]
    have hν2 : (ν i) ^ 2 ≤ ε ^ 2 / 4 := by
      have := sq_le_sq.mpr (show |ν i| ≤ |ε / 2| by rw [abs_of_pos (show (0 : ℝ) < ε / 2 by positivity)]; exact hsmall)
      linarith [show (ε / 2) ^ 2 = ε ^ 2 / 4 by ring]
    have hμ2 : (μ i) ^ 2 ≤ 5 * ε ^ 2 / 8 := by
      linarith [(abs_le.mp (hfit i)).1]
    have hsq : |μ i| ^ 2 ≤ ε ^ 2 := by rw [sq_abs]; nlinarith
    exact le_of_sq_le_sq hsq hε0.le
  · simp only [hsmall, ↓reduceIte]
    push Not at hsmall
    have hνne : ν i ≠ 0 := fun h0 => by simp [h0] at hsmall; linarith
    have hrew : wHat i / ν i - μ i = (wHat i - μ i * ν i) / ν i := by
      field_simp [hνne]
    rw [hrew, abs_div, div_le_iff₀ (abs_pos.mpr hνne)]
    calc |wHat i - μ i * ν i|
        ≤ ε ^ 2 / 8 := hcross i
      _ ≤ ε * |ν i| := by nlinarith

/-- **Corollary I.2 (`cor:pair-benchmark`, `app_signs.tex` L81–101):**
    For `M ≥ 2`, `0 < ε ≤ 1/4`, `0 < δ < 1/2`:
    1. **Lower bounds** (even given ALL exact Pauli magnitudes, including off-list!): both adaptive
       pairs (`B = 2`) and single-copy protocols (`B = 1`) require
       `Ω(ε⁻² min(M, ε⁻²) paperLog(M / δ))` expected copies on an explicit `n ≤ M`-qubit family.
    2. **Matching upper bound for adaptive pairs (`B = 2`, given only the list `P`):**
       works uniformly for EVERY width `n`, EVERY list `P` of `M` Paulis, and EVERY state `ρ`,
       in `O(ε⁻² min(M, ε⁻²) paperLog(M / δ))` copies via sequential single-copy readout (`M ≤ ε⁻²`)
       or Bell-pilot + finite `ε`-net state search + 1-copy Bell comparison (`M > ε⁻²`).
    3. **Matching upper bound for single-copy protocols (`B = 1`, given exact Pauli magnitudes):**
       works for EVERY width `n`, EVERY list `P`, and EVERY target magnitude profile `mags`,
       in `O(ε⁻² min(M, ε⁻²) paperLog(M / δ))` copies via net lookup + 1-copy Bell comparison. -/
theorem cor_pair_benchmark (M : ℕ) (hM : 2 ≤ M) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    -- Part 1: Matching lower bounds (adaptive pairs B = 2 and single-copy B = 1, even given all magnitudes)
    (∃ (n : ℕ) (_ : n ≤ M) (P : Fin M → PauliString n)
      (ρ : (Fin M → Bool) → MState (QubitVec n)),
      (∀ s₁ s₂ Q, |(ρ s₁).exp_val (pauliHerm Q)| = |(ρ s₂).exp_val (pauliHerm Q)|) ∧
      (∀ (prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2),
        (∀ s, 1 - δ ≤ @protocolEventProb _ _ _ _ 2 prot (ρ s) (pauliEstSuccess P ε (ρ s)) (Classical.decPred _)) →
        ∃ s, (1 / (2 * 10 ^ 9 : ℝ)) * ε ^ (-2 : ℤ) * min (M : ℝ) (ε ^ (-2 : ℤ)) *
          paperLog ((M : ℝ) / δ) ≤ prot.expectedCopies (ρ s)) ∧
      (∀ (prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 1),
        (∀ s, 1 - δ ≤ @protocolEventProb _ _ _ _ 1 prot (ρ s) (pauliEstSuccess P ε (ρ s)) (Classical.decPred _)) →
        ∃ s, (1 / (2 * 10 ^ 9 : ℝ)) * ε ^ (-2 : ℤ) * min (M : ℝ) (ε ^ (-2 : ℤ)) *
          paperLog ((M : ℝ) / δ) ≤ prot.expectedCopies (ρ s))) ∧
    -- Part 2: Matching upper bound for adaptive pairs (B = 2, given only the list P)
    (∀ (n : ℕ) (P : Fin M → PauliString n),
      ∃ prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2,
        ∀ ρ : MState (QubitVec n),
          1 - δ ≤ @protocolEventProb _ _ _ _ 2 prot ρ (pauliEstSuccess P ε ρ) (Classical.decPred _) ∧
          prot.expectedCopies ρ ≤ 2000 * ε ^ (-2 : ℤ) * min (M : ℝ) (ε ^ (-2 : ℤ)) *
            paperLog ((M : ℝ) / δ)) ∧
    -- Part 3: Matching upper bound for single-copy measurements (B = 1, given exact magnitudes)
    (∀ (n : ℕ) (P : Fin M → PauliString n) (mags : Fin M → ℝ),
      ∃ prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 1,
        ∀ ρ : MState (QubitVec n),
          (∀ i, |ρ.exp_val (pauliHerm (P i))| = mags i) →
          1 - δ ≤ @protocolEventProb _ _ _ _ 1 prot ρ (pauliEstSuccess P ε ρ) (Classical.decPred _) ∧
          prot.expectedCopies ρ ≤ 2000 * ε ^ (-2 : ℤ) * min (M : ℝ) (ε ^ (-2 : ℤ)) *
            paperLog ((M : ℝ) / δ)) := by
  classical
  have hε2_eq : 1 / ε ^ 2 = ε ^ (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast, one_div]
  have hε2_ge16 : (16 : ℝ) ≤ ε ^ (-2 : ℤ) := by
    rw [← hε2_eq, le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith
  have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hmin_ge2 : (2 : ℝ) ≤ min (M : ℝ) (ε ^ (-2 : ℤ)) := le_min hM2r (by linarith)
  have hMd4 : (4 : ℝ) ≤ (M : ℝ) / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hp_ge1 : (1 : ℝ) ≤ paperLog ((M : ℝ) / δ) := by
    rw [paperLog_eq_logb (by linarith), Real.logb, one_le_div (Real.log_pos one_lt_two)]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hlog_le_paper : Real.log ((M : ℝ) / δ) ≤ paperLog ((M : ℝ) / δ) := by
    rw [paperLog_eq_logb (by linarith), Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
    have hnn : 0 ≤ Real.log ((M : ℝ) / δ) := Real.log_nonneg (by linarith)
    nlinarith [log_two_le_one]
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Lower bounds directly from `prop_sign_kl` at `B = 2` and `B = 1`.
    obtain ⟨n, hn, P, ρ, hmag, hlb⟩ := prop_sign_kl M hM hε0 hε1 hδ0 hδ1
    refine ⟨n, hn, P, ρ, hmag, ?_, ?_⟩
    · intro prot hsucc
      obtain ⟨_, s, hs⟩ := hlb 2 prot hsucc
      refine ⟨s, le_trans ?_ hs⟩
      have hmax : max (1 : ℝ) (min (M : ℝ) (ε ^ (-2 : ℤ)) / (2 : ℕ)) =
          min (M : ℝ) (ε ^ (-2 : ℤ)) / 2 := by
        rw [Nat.cast_ofNat, max_eq_right (by linarith)]
      rw [hmax]
      linarith [show (1 / (2 * 10 ^ 9 : ℝ)) * ε ^ (-2 : ℤ) * min (M : ℝ) (ε ^ (-2 : ℤ)) *
            paperLog ((M : ℝ) / δ) =
          (1 / (10 ^ 9 : ℝ)) * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) *
            (min (M : ℝ) (ε ^ (-2 : ℤ)) / 2) by ring]
    · intro prot hsucc
      obtain ⟨_, s, hs⟩ := hlb 1 prot hsucc
      refine ⟨s, le_trans ?_ hs⟩
      have hmax : max (1 : ℝ) (min (M : ℝ) (ε ^ (-2 : ℤ)) / (1 : ℕ)) =
          min (M : ℝ) (ε ^ (-2 : ℤ)) := by
        rw [Nat.cast_one, div_one, max_eq_right (by linarith)]
      rw [hmax]
      have hnn : 0 ≤ ε ^ (-2 : ℤ) * min (M : ℝ) (ε ^ (-2 : ℤ)) * paperLog ((M : ℝ) / δ) := by
        have : 0 < ε ^ (-2 : ℤ) := by linarith
        positivity
      nlinarith
  · -- Part 2: Adaptive pairs upper bound (`B = 2`, given only `P`).
    intro n P
    by_cases hMle : (M : ℝ) ≤ ε ^ (-2 : ℤ)
    · -- Direct single-copy readout of each Pauli in `P`.
      obtain ⟨prot, hprot⟩ := pauli_seq_single_ub hM (B := 2) (by norm_num) P hε0 hε1 hδ0 hδ1
      refine ⟨prot, fun ρ => ⟨(hprot ρ).1, ?_⟩⟩
      rw [min_eq_left hMle]
      have hnn : 0 ≤ (M : ℝ) * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) := by
        have : 0 < ε ^ (-2 : ℤ) := by linarith
        positivity
      linarith [(hprot ρ).2]
    · -- State-search + Bell-comparison upper bound (`M > ε⁻²`).
      push Not at hMle
      have hmin_eq : min (M : ℝ) (ε ^ (-2 : ℤ)) = ε ^ (-2 : ℤ) := min_eq_right hMle.le
      obtain ⟨N_net, hnet⟩ := exists_pauli_sq_net P (η := ε ^ 2 / 8) (by positivity)
      let eOut : Fin (Fintype.card (Fin n → Qubit × Qubit)) ≃ (Fin n → Qubit × Qubit) :=
        (Fintype.equivFin (Fin n → Qubit × Qubit)).symm
      let mBell : ℕ := Fintype.card (Fin n → Qubit × Qubit)
      have hmBell : 0 < mBell := Fintype.card_pos_iff.mpr ⟨fun _ => (0, 0)⟩
      let Λ_bell2 : POVM (Fin mBell) (Fin 2 → QubitVec n) := povmReindexOut (bellPOVM n) eOut
      let e2 : (QubitVec n × QubitVec n) ≃ (Fin 2 → QubitVec n) :=
        { toFun := fun p c => if c = 0 then p.1 else p.2
          invFun := fun f => (f 0, f 1)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun f => funext fun c => by fin_cases c <;> rfl }
      let Λ_bell1 : MState (QubitVec n) → POVM (Fin mBell) (Fin 1 → QubitVec n) := fun σ =>
        povmSingleCopy (povmReindexOut (povmAbsorbRight (povmReindex (bellPOVM n) e2) σ) eOut)
      let T : ℕ := max 1 (Nat.ceil ((2 / (ε ^ 2 / 8) ^ 2) * Real.log (2 * (M : ℝ) / (δ / 2))))
      have hT_pos : 0 < T := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      let qHat : (Fin T → Fin mBell) → Fin M → ℝ := fun o₁ i =>
        (T : ℝ)⁻¹ * ∑ t : Fin T, bellPayoff (P i) (eOut (o₁ t))
      let pickState : (Fin T → Fin mBell) → MState (QubitVec n) := fun o₁ =>
        if h : ∃ τ ∈ N_net, ∀ i : Fin M, |(τ.exp_val (pauliHerm (P i))) ^ 2 - qHat o₁ i| ≤ ε ^ 2 / 4
        then Classical.choose h
        else MState.uniform
      let P₁ : AdaptiveBatchProtocol (QubitVec n) (Fin T → Fin mBell) 2 :=
        repeatMeasureClean (by norm_num : 2 ≤ 2) hmBell Λ_bell2 T
      let P₂ : (Fin T → Fin mBell) → AdaptiveBatchProtocol (QubitVec n) (Fin T → Fin mBell) 2 :=
        fun o₁ => repeatMeasureClean (by norm_num : 1 ≤ 2) hmBell (Λ_bell1 (pickState o₁)) T
      let post : ((Fin T → Fin mBell) × (Fin T → Fin mBell)) → Fin M → ℝ := fun ⟨o₁, o₂⟩ i =>
        let σ := pickState o₁
        let ν := σ.exp_val (pauliHerm (P i))
        let wHat := (T : ℝ)⁻¹ * ∑ t : Fin T, bellPayoff (P i) (eOut (o₂ t))
        if |ν| ≤ ε / 2 then 0 else wHat / ν
      let prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2 :=
        protocolMapOut post (protocolBindPair P₁ P₂)
      refine ⟨prot, fun ρ => ?_⟩
      have hmap := @protocolMapOut_event_and_copies _ _ _ _ _ 2 post (protocolBindPair P₁ P₂) ρ
        (pauliEstSuccess P ε ρ) (Classical.decPred _)
      have hbind := protocolBindPair_law_and_copies P₁ P₂ ρ
      have hP₁ := repeatMeasureClean_law_and_copies (by norm_num : 2 ≤ 2) hmBell Λ_bell2 T ρ
      have hP₂ : ∀ o₁, (P₂ o₁).protocolLaw ρ =
            probProdPi (fun _ : Fin T => (Λ_bell1 (pickState o₁)).measure (ρ ⊗ᴹ^ 1)) ∧
          (P₂ o₁).expectedCopies ρ = (T : ℝ) * (1 : ℕ) :=
        fun o₁ => repeatMeasureClean_law_and_copies (by norm_num : 1 ≤ 2) hmBell (Λ_bell1 (pickState o₁)) T ρ
      constructor
      · -- Success probability ≥ 1 - δ via Stage-1 Hoeffding (≤ δ/2) + Stage-2 Hoeffding (≤ δ/2).
        rw [hmap.1, protocolEventProb_eq_protocolLaw, hbind.1]
        let Good₁ : (Fin T → Fin mBell) → Prop := fun o₁ =>
          ∀ i : Fin M, |qHat o₁ i - (ρ.exp_val (pauliHerm (P i))) ^ 2| ≤ ε ^ 2 / 8
        let Good₂ : (Fin T → Fin mBell) → (Fin T → Fin mBell) → Prop := fun o₁ o₂ =>
          ∀ i : Fin M,
            |((T : ℝ)⁻¹ * ∑ t : Fin T, bellPayoff (P i) (eOut (o₂ t))) -
              ρ.exp_val (pauliHerm (P i)) * (pickState o₁).exp_val (pauliHerm (P i))| ≤ ε ^ 2 / 8
        have himp : ∀ o₁ o₂, Good₁ o₁ → Good₂ o₁ o₂ → pauliEstSuccess P ε ρ (post (o₁, o₂)) := by
          intro o₁ o₂ hg₁ hg₂
          -- Since `Good₁ o₁` holds, `N_net` contains a state fitting `qHat o₁` within `ε² / 4`.
          obtain ⟨τ₀, hτ₀_mem, hτ₀_fit⟩ := hnet ρ
          have hex : ∃ τ ∈ N_net, ∀ i : Fin M,
              |(τ.exp_val (pauliHerm (P i))) ^ 2 - qHat o₁ i| ≤ ε ^ 2 / 4 := by
            refine ⟨τ₀, hτ₀_mem, fun i => ?_⟩
            have h1 := (hτ₀_fit i).le
            have h2 := hg₁ i
            have htri : |(τ₀.exp_val (pauliHerm (P i))) ^ 2 - qHat o₁ i| ≤
                |(τ₀.exp_val (pauliHerm (P i))) ^ 2 - (ρ.exp_val (pauliHerm (P i))) ^ 2| +
                |(ρ.exp_val (pauliHerm (P i))) ^ 2 - qHat o₁ i| := abs_sub_le _ _ _
            rw [abs_sub_comm ((ρ.exp_val (pauliHerm (P i))) ^ 2)] at htri
            linarith
          have hpick : ∀ i : Fin M,
              |((pickState o₁).exp_val (pauliHerm (P i))) ^ 2 - qHat o₁ i| ≤ ε ^ 2 / 4 := by
            have hspec := (Classical.choose_spec hex).2
            simpa only [pickState, hex, ↓reduceDIte] using hspec
          have hfit : ∀ i : Fin M,
              |((pickState o₁).exp_val (pauliHerm (P i))) ^ 2 - (ρ.exp_val (pauliHerm (P i))) ^ 2| ≤
                3 * ε ^ 2 / 8 := by
            intro i
            have htri : |((pickState o₁).exp_val (pauliHerm (P i))) ^ 2 - (ρ.exp_val (pauliHerm (P i))) ^ 2| ≤
                |((pickState o₁).exp_val (pauliHerm (P i))) ^ 2 - qHat o₁ i| +
                |qHat o₁ i - (ρ.exp_val (pauliHerm (P i))) ^ 2| := abs_sub_le _ _ _
            linarith [hpick i, hg₁ i]
          exact bell_stage2_accuracy hε0 (fun i => ρ.exp_val (pauliHerm (P i)))
            (fun i => (pickState o₁).exp_val (pauliHerm (P i)))
            (fun i => (T : ℝ)⁻¹ * ∑ t : Fin T, bellPayoff (P i) (eOut (o₂ t))) hfit hg₂
        have hT_ge : (2 / (ε ^ 2 / 8) ^ 2) * Real.log (2 * (M : ℝ) / (δ / 2)) ≤ (T : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
        have hG₁_prob : 1 - δ / 2 ≤ probEvent (P₁.protocolLaw ρ) Good₁ := by
          rw [hP₁.1]
          have hmean : ∀ i : Fin M,
              probExpect (Λ_bell2.measure (ρ ⊗ᴹ^ 2)) (fun y => bellPayoff (P i) (eOut y)) =
                (ρ.exp_val (pauliHerm (P i))) ^ 2 := by
            intro i
            rw [probExpect_povmReindexOut (bellPOVM n) eOut (ρ ⊗ᴹ^ 2) (bellPayoff (P i)),
              bellPOVM_expect_two_copies]
          have hh := hoeffding_union_bound (by omega : 1 ≤ M) hT_pos (Λ_bell2.measure (ρ ⊗ᴹ^ 2))
            (fun i y => bellPayoff (P i) (eOut y)) (fun i y => bellPayoff_bounds (P i) (eOut y))
            (by positivity : 0 < ε ^ 2 / 8) (by positivity : 0 < δ / 2) hT_ge
          simpa only [Good₁, qHat, hmean] using hh
        have hG₂_prob : ∀ o₁, 1 - δ / 2 ≤ probEvent ((P₂ o₁).protocolLaw ρ) (Good₂ o₁) := by
          intro o₁
          rw [(hP₂ o₁).1]
          have hmean : ∀ i : Fin M,
              probExpect ((Λ_bell1 (pickState o₁)).measure (ρ ⊗ᴹ^ 1)) (fun y => bellPayoff (P i) (eOut y)) =
                ρ.exp_val (pauliHerm (P i)) * (pickState o₁).exp_val (pauliHerm (P i)) := by
            intro i
            dsimp only [Λ_bell1]
            rw [povmSingleCopy_measure,
              probExpect_povmReindexOut _ eOut ρ (bellPayoff (P i)),
              povmAbsorbRight_measure, bellPOVM_expect_prod]
          have hh := hoeffding_union_bound (by omega : 1 ≤ M) hT_pos
            ((Λ_bell1 (pickState o₁)).measure (ρ ⊗ᴹ^ 1))
            (fun i y => bellPayoff (P i) (eOut y)) (fun i y => bellPayoff_bounds (P i) (eOut y))
            (by positivity : 0 < ε ^ 2 / 8) (by positivity : 0 < δ / 2) hT_ge
          simpa only [Good₂, hmean] using hh
        -- Combine `probBind` lower bound: `Pr(Good₁ ∧ Good₂) ≥ (1 - δ/2) * (1 - δ/2) ≥ 1 - δ`.
        have hsub : probEvent (probBind (P₁.protocolLaw ρ) (fun o₁ => (P₂ o₁).protocolLaw ρ))
              (fun p => Good₁ p.1 ∧ Good₂ p.1 p.2) ≤
            probEvent (probBind (P₁.protocolLaw ρ) (fun o₁ => (P₂ o₁).protocolLaw ρ))
              (fun p => pauliEstSuccess P ε ρ (post p)) :=
          probEvent_mono _ fun ⟨o₁, o₂⟩ ⟨h1, h2⟩ => himp o₁ o₂ h1 h2
        have hprod_lb : (1 - δ / 2) * (1 - δ / 2) ≤
            probEvent (probBind (P₁.protocolLaw ρ) (fun o₁ => (P₂ o₁).protocolLaw ρ))
              (fun p => Good₁ p.1 ∧ Good₂ p.1 p.2) := by
          rw [probEvent_eq_expect, probExpect_bind]
          have hinner : ∀ o₁, (if Good₁ o₁ then (1 : ℝ) else 0) * (1 - δ / 2) ≤
              probExpect ((P₂ o₁).protocolLaw ρ) (fun o₂ => if Good₁ o₁ ∧ Good₂ o₁ o₂ then (1 : ℝ) else 0) := by
            intro o₁
            by_cases h1 : Good₁ o₁
            · simp only [h1, true_and, ↓reduceIte, one_mul]
              simpa [probEvent_eq_expect] using hG₂_prob o₁
            · simp [h1, probExpect_const]
          calc (1 - δ / 2) * (1 - δ / 2)
              ≤ probEvent (P₁.protocolLaw ρ) Good₁ * (1 - δ / 2) :=
                mul_le_mul_of_nonneg_right hG₁_prob (by linarith)
            _ = probExpect (P₁.protocolLaw ρ) (fun o₁ => (if Good₁ o₁ then (1 : ℝ) else 0) * (1 - δ / 2)) := by
                rw [probEvent_eq_expect, show (fun o₁ => (if Good₁ o₁ then (1 : ℝ) else 0) * (1 - δ / 2)) =
                  fun o₁ => (1 - δ / 2) * (if Good₁ o₁ then (1 : ℝ) else 0) by funext _; ring,
                  probExpect_smul, mul_comm]
            _ ≤ probExpect (P₁.protocolLaw ρ)
                  (fun o₁ => probExpect ((P₂ o₁).protocolLaw ρ)
                    (fun o₂ => if Good₁ o₁ ∧ Good₂ o₁ o₂ then (1 : ℝ) else 0)) :=
                probExpect_mono _ hinner
        have hsq : 1 - δ ≤ (1 - δ / 2) * (1 - δ / 2) := by nlinarith
        linarith
      · -- Expected copies = `2 * T + 1 * T = 3 * T ≤ 2000 * ε⁻⁴ * paperLog (M / δ)`.
        rw [hmap.2, hbind.2, hP₁.2]
        simp_rw [(hP₂ _).2, probExpect_const]
        rw [hmin_eq]
        have hlog4M : Real.log (2 * (M : ℝ) / (δ / 2)) ≤ 3 * paperLog ((M : ℝ) / δ) := by
          have h4eq : 2 * (M : ℝ) / (δ / 2) = 4 * ((M : ℝ) / δ) := by field_simp [hδ0.ne']; ring
          rw [h4eq]
          have h1 : 4 * ((M : ℝ) / δ) ≤ ((M : ℝ) / δ) ^ 3 := by
            have h2 : 4 * ((M : ℝ) / δ) ≤ ((M : ℝ) / δ) ^ 2 := by nlinarith only [hMd4]
            have h3 : ((M : ℝ) / δ) ^ 2 ≤ ((M : ℝ) / δ) ^ 3 := by
              nlinarith only [hMd4, sq_nonneg ((M : ℝ) / δ)]
            linarith only [h2, h3]
          have h2 := Real.log_le_log (by positivity) h1
          rw [Real.log_pow] at h2
          norm_num at h2
          linarith only [h2, hlog_le_paper]
        have hcoeff : 2 / (ε ^ 2 / 8) ^ 2 = 128 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) := by
          rw [← hε2_eq]; field_simp [hε0.ne']; ring
        have hT_le : (T : ℝ) ≤ 400 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * paperLog ((M : ℝ) / δ) := by
          dsimp only [T]
          rw [Nat.cast_max, Nat.cast_one]
          have hε4 : (256 : ℝ) ≤ ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ) := by nlinarith only [hε2_ge16]
          have h1le : 1 ≤ (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * paperLog ((M : ℝ) / δ) := by
            nlinarith only [hε4, hp_ge1]
          apply max_le
          · linarith only [h1le]
          · have hnn : 0 ≤ (2 / (ε ^ 2 / 8) ^ 2) * Real.log (2 * (M : ℝ) / (δ / 2)) :=
              mul_nonneg (by positivity) (Real.log_nonneg (by rw [one_le_div (by positivity)]; linarith))
            have hceil : (Nat.ceil ((2 / (ε ^ 2 / 8) ^ 2) * Real.log (2 * (M : ℝ) / (δ / 2))) : ℝ) ≤
                (2 / (ε ^ 2 / 8) ^ 2) * Real.log (2 * (M : ℝ) / (δ / 2)) + 1 :=
              (Nat.ceil_lt_add_one hnn).le
            rw [hcoeff] at hceil ⊢
            have hmul := mul_le_mul_of_nonneg_left hlog4M
              (show (0 : ℝ) ≤ 128 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) by linarith only [hε4])
            have hmul' : 128 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * Real.log (2 * (M : ℝ) / (δ / 2)) ≤
                384 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * paperLog ((M : ℝ) / δ) := by
              linarith only [hmul, show 128 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * (3 * paperLog ((M : ℝ) / δ)) =
                384 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * paperLog ((M : ℝ) / δ) by ring]
            linarith only [hceil, hmul', h1le]
        push_cast
        linarith only [hT_le]
  · -- Part 3: Single-copy upper bound (`B = 1`, given exact magnitudes `mags`).
    intro n P mags
    by_cases hMle : (M : ℝ) ≤ ε ^ (-2 : ℤ)
    · obtain ⟨prot, hprot⟩ := pauli_seq_single_ub hM (B := 1) le_rfl P hε0 hε1 hδ0 hδ1
      refine ⟨prot, fun ρ _ => ⟨(hprot ρ).1, ?_⟩⟩
      rw [min_eq_left hMle]
      have hnn : 0 ≤ (M : ℝ) * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) := by
        have : 0 < ε ^ (-2 : ℤ) := by linarith
        positivity
      linarith [(hprot ρ).2]
    · push Not at hMle
      have hmin_eq : min (M : ℝ) (ε ^ (-2 : ℤ)) = ε ^ (-2 : ℤ) := min_eq_right hMle.le
      obtain ⟨N_net, hnet⟩ := exists_pauli_sq_net P (η := ε ^ 2 / 8) (by positivity)
      let σ : MState (QubitVec n) :=
        if h : ∃ τ ∈ N_net, ∀ i : Fin M, |(τ.exp_val (pauliHerm (P i))) ^ 2 - (mags i) ^ 2| < ε ^ 2 / 8
        then Classical.choose h
        else MState.uniform
      let eOut : Fin (Fintype.card (Fin n → Qubit × Qubit)) ≃ (Fin n → Qubit × Qubit) :=
        (Fintype.equivFin (Fin n → Qubit × Qubit)).symm
      let mBell : ℕ := Fintype.card (Fin n → Qubit × Qubit)
      have hmBell : 0 < mBell := Fintype.card_pos_iff.mpr ⟨fun _ => (0, 0)⟩
      let e2 : (QubitVec n × QubitVec n) ≃ (Fin 2 → QubitVec n) :=
        { toFun := fun p c => if c = 0 then p.1 else p.2
          invFun := fun f => (f 0, f 1)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun f => funext fun c => by fin_cases c <;> rfl }
      let Λ_bell1 : POVM (Fin mBell) (Fin 1 → QubitVec n) :=
        povmSingleCopy (povmReindexOut (povmAbsorbRight (povmReindex (bellPOVM n) e2) σ) eOut)
      let T : ℕ := max 1 (Nat.ceil ((2 / (ε ^ 2 / 8) ^ 2) * Real.log (2 * (M : ℝ) / δ)))
      have hT_pos : 0 < T := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      let rawProt : AdaptiveBatchProtocol (QubitVec n) (Fin T → Fin mBell) 1 :=
        repeatMeasureClean le_rfl hmBell Λ_bell1 T
      let post : (Fin T → Fin mBell) → Fin M → ℝ := fun o i =>
        let ν := σ.exp_val (pauliHerm (P i))
        let wHat := (T : ℝ)⁻¹ * ∑ t : Fin T, bellPayoff (P i) (eOut (o t))
        if |ν| ≤ ε / 2 then 0 else wHat / ν
      let prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 1 := protocolMapOut post rawProt
      refine ⟨prot, fun ρ hmags => ?_⟩
      have hmap := @protocolMapOut_event_and_copies _ _ _ _ _ 1 post rawProt ρ
        (pauliEstSuccess P ε ρ) (Classical.decPred _)
      have hrep := repeatMeasureClean_law_and_copies le_rfl hmBell Λ_bell1 T ρ
      constructor
      · rw [hmap.1, protocolEventProb_eq_protocolLaw, hrep.1]
        have hsq_eq : ∀ i : Fin M, (mags i) ^ 2 = (ρ.exp_val (pauliHerm (P i))) ^ 2 := by
          intro i; rw [← hmags i, sq_abs]
        have hex : ∃ τ ∈ N_net, ∀ i : Fin M,
            |(τ.exp_val (pauliHerm (P i))) ^ 2 - (mags i) ^ 2| < ε ^ 2 / 8 := by
          obtain ⟨τ₀, hτ₀_mem, hτ₀_fit⟩ := hnet ρ
          exact ⟨τ₀, hτ₀_mem, fun i => by rw [hsq_eq i]; exact hτ₀_fit i⟩
        have hfit : ∀ i : Fin M,
            |(σ.exp_val (pauliHerm (P i))) ^ 2 - (ρ.exp_val (pauliHerm (P i))) ^ 2| ≤ 3 * ε ^ 2 / 8 := by
          intro i
          have hspec := (Classical.choose_spec hex).2 i
          have hlt : |(σ.exp_val (pauliHerm (P i))) ^ 2 - (mags i) ^ 2| < ε ^ 2 / 8 := by
            simpa only [σ, hex, ↓reduceDIte] using hspec
          rw [hsq_eq i] at hlt
          linarith [sq_nonneg ε]
        have hmean : ∀ i : Fin M,
            probExpect (Λ_bell1.measure (ρ ⊗ᴹ^ 1)) (fun y => bellPayoff (P i) (eOut y)) =
              ρ.exp_val (pauliHerm (P i)) * σ.exp_val (pauliHerm (P i)) := by
          intro i
          dsimp only [Λ_bell1]
          rw [povmSingleCopy_measure,
            probExpect_povmReindexOut _ eOut ρ (bellPayoff (P i)),
            povmAbsorbRight_measure, bellPOVM_expect_prod]
        have hT_ge : (2 / (ε ^ 2 / 8) ^ 2) * Real.log (2 * (M : ℝ) / δ) ≤ (T : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
        have hh := hoeffding_union_bound (by omega : 1 ≤ M) hT_pos (Λ_bell1.measure (ρ ⊗ᴹ^ 1))
          (fun i y => bellPayoff (P i) (eOut y)) (fun i y => bellPayoff_bounds (P i) (eOut y))
          (by positivity : 0 < ε ^ 2 / 8) hδ0 hT_ge
        simp only [hmean] at hh
        exact hh.trans (probEvent_mono _ fun o ho =>
          bell_stage2_accuracy hε0 (fun i => ρ.exp_val (pauliHerm (P i)))
            (fun i => σ.exp_val (pauliHerm (P i)))
            (fun i => (T : ℝ)⁻¹ * ∑ t : Fin T, bellPayoff (P i) (eOut (o t))) hfit ho)
      · rw [hmap.2, hrep.2, Nat.cast_one, mul_one, hmin_eq]
        have hlog2M : Real.log (2 * (M : ℝ) / δ) ≤ 2 * paperLog ((M : ℝ) / δ) := by
          have h1 : 2 * (M : ℝ) / δ ≤ ((M : ℝ) / δ) ^ 2 := by rw [mul_div_assoc]; nlinarith only [hMd4]
          have h2 := Real.log_le_log (by positivity) h1
          rw [Real.log_pow] at h2
          norm_num at h2
          linarith only [h2, hlog_le_paper]
        have hcoeff : 2 / (ε ^ 2 / 8) ^ 2 = 128 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) := by
          rw [← hε2_eq]; field_simp [hε0.ne']; ring
        have hε4 : (256 : ℝ) ≤ ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ) := by nlinarith only [hε2_ge16]
        have h1le : 1 ≤ (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * paperLog ((M : ℝ) / δ) := by
          nlinarith only [hε4, hp_ge1]
        dsimp only [T]
        rw [Nat.cast_max, Nat.cast_one]
        apply max_le
        · linarith only [h1le]
        · have hnn : 0 ≤ (2 / (ε ^ 2 / 8) ^ 2) * Real.log (2 * (M : ℝ) / δ) :=
            mul_nonneg (by positivity) (Real.log_nonneg (by rw [one_le_div hδ0]; linarith only [hM2r, hδ1]))
          have hceil : (Nat.ceil ((2 / (ε ^ 2 / 8) ^ 2) * Real.log (2 * (M : ℝ) / δ)) : ℝ) ≤
              (2 / (ε ^ 2 / 8) ^ 2) * Real.log (2 * (M : ℝ) / δ) + 1 :=
            (Nat.ceil_lt_add_one hnn).le
          rw [hcoeff] at hceil ⊢
          have hmul := mul_le_mul_of_nonneg_left hlog2M
            (show (0 : ℝ) ≤ 128 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) by linarith only [hε4])
          have hmul' : 128 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * Real.log (2 * (M : ℝ) / δ) ≤
              256 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * paperLog ((M : ℝ) / δ) := by
            linarith only [hmul, show 128 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * (2 * paperLog ((M : ℝ) / δ)) =
              256 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * paperLog ((M : ℝ) / δ) by ring]
          linarith only [hceil, hmul', h1le]

end PairBenchmark

/-! ## Section 6: Adaptive Singles & Nonadaptive Pairs Lower Bounds (`app_signs.tex` L103–133) -/

section SinglesAndNonadaptivePairsLB

/-- Eigenvalues of any Pauli observable `pauliHerm P` lie in `[-1, 1]`. -/
lemma pauliHerm_eigenvalue_abs_le_one {n : ℕ} (P : PauliString n) (x : QubitVec n) :
    |(pauliHerm P).H.eigenvalues x| ≤ 1 := by
  have hv := (pauliHerm P).H.mulVec_eigenvectorBasis x
  have hv2 : ((pauliHerm P).mat * (pauliHerm P).mat) *ᵥ ((pauliHerm P).H.eigenvectorBasis x).ofLp =
      (((pauliHerm P).H.eigenvalues x) ^ 2 : ℝ) • ((pauliHerm P).H.eigenvectorBasis x).ofLp := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, sq]
  have hsq_mat : (pauliHerm P).mat * (pauliHerm P).mat = 1 := by
    rw [pauliHerm_mat, pauliMat_sq_one]
  rw [hsq_mat, Matrix.one_mulVec] at hv2
  have hne : ((pauliHerm P).H.eigenvectorBasis x).ofLp ≠ 0 := by
    intro h0
    have hn := (pauliHerm P).H.eigenvectorBasis.orthonormal.1 x
    have : ‖(pauliHerm P).H.eigenvectorBasis x‖ = 0 := by
      rw [norm_eq_zero]; exact PiLp.ext fun j => congrFun h0 j
    linarith
  have hsq : ((pauliHerm P).H.eigenvalues x) ^ 2 = 1 := by
    by_contra hneq
    have hzero : ((((pauliHerm P).H.eigenvalues x) ^ 2 - 1 : ℝ)) •
        ((pauliHerm P).H.eigenvectorBasis x).ofLp = 0 := by
      rw [sub_smul, one_smul, ← hv2, sub_self]
    exact hne ((smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hneq))
  rw [abs_le]; constructor <;> nlinarith

/-- Single-Pauli perturbed state `L⁻¹ (I + w P_i)` on `⌈m/2⌉` qubits (`app_signs.tex` L114),
    valid for all `|w| ≤ 3 / 4`. -/
def singlePauliState (m : ℕ) (w : ℝ) (hw : |w| ≤ 3 / 4) (i : Fin m) :
    MState (QubitVec ((m + 1) / 2)) :=
  let L : ℝ := (2 ^ ((m + 1) / 2) : ℝ)
  have hL_pos : 0 < L := by positivity
  let M : HermitianMat (QubitVec ((m + 1) / 2)) ℂ :=
    L⁻¹ • ((1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) + w • pauliHerm (blockPauli m i))
  have hlow : ((1 - |w|) / L) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) ≤ M := by
    have hge : (-|w|) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) ≤ w • pauliHerm (blockPauli m i) := by
      have hneg : -(w • pauliHerm (blockPauli m i)) ≤ |w| • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) := by
        open MatrixOrder in
        change (-(w • pauliHerm (blockPauli m i)).mat) ≤ |w| • (1 : Matrix _ _ ℂ)
        rw [← Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff (w • pauliHerm (blockPauli m i)).H.neg]
        intro x
        open scoped Matrix.Norms.L2Operator in
        have h1 : |(w • pauliHerm (blockPauli m i)).H.neg.eigenvalues x| ≤
            ‖-(w • pauliHerm (blockPauli m i)).mat‖ :=
          hermitian_eigenvalues_abs_le_l2_opNorm (w • pauliHerm (blockPauli m i)).H.neg x
        open scoped Matrix.Norms.L2Operator in
        have h2 : ‖(pauliHerm (blockPauli m i)).mat‖ ≤ 1 :=
          hermitian_l2_opNorm_le_of_eigenvalues (pauliHerm (blockPauli m i)).H zero_le_one
            (pauliHerm_eigenvalue_abs_le_one (blockPauli m i))
        open scoped Matrix.Norms.L2Operator in
        have h3 : ‖-(w • pauliHerm (blockPauli m i)).mat‖ ≤ |w| := by
          rw [norm_neg, HermitianMat.mat_smul, norm_smul, Real.norm_eq_abs]
          nlinarith [abs_nonneg w]
        exact (abs_le.mp (h1.trans h3)).2
      simpa [neg_smul] using neg_le_neg hneg
    have h1 : (1 - |w|) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) ≤
        (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) + w • pauliHerm (blockPauli m i) := by
      have hadd := add_le_add_left hge (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ)
      rw [add_comm _ (1 : HermitianMat _ ℂ), add_comm (w • pauliHerm (blockPauli m i)) (1 : HermitianMat _ ℂ)] at hadd
      have hrew : (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) +
          (-|w|) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) =
          (1 - |w|) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) := by
        apply HermitianMat.ext; ext x y
        simp only [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one,
          Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
        push_cast; ring
      rwa [hrew] at hadd
    have h2 := hermitian_smul_le_smul_of_nonneg h1 (inv_nonneg.mpr hL_pos.le)
    rw [smul_smul] at h2
    have hc : L⁻¹ * (1 - |w|) = (1 - |w|) / L := by ring
    rwa [hc] at h2
  { M := M
    nonneg := le_trans (hermitian_smul_nonneg (div_nonneg (by linarith) hL_pos.le)
      ((HermitianMat.zero_le_iff (A := (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ))).mpr
        Matrix.PosSemidef.one)) hlow
    tr := by
      simp only [M, HermitianMat.trace_smul, HermitianMat.trace_add, HermitianMat.trace_one]
      have hcard : (Fintype.card (QubitVec ((m + 1) / 2)) : ℝ) = L := by
        simp [L, Fintype.card_pi, Fintype.card_fin]
      have htr0 : (pauliHerm (blockPauli m i)).trace = 0 := by
        rw [HermitianMat.trace_eq_re_trace, pauliHerm_mat, pauliMat_trace,
          ite_eq_right_iff.mpr fun h => (blockPauli_ne_id i h).elim, map_zero]
      rw [hcard, htr0, mul_zero, add_zero, inv_mul_cancel₀ hL_pos.ne'] }

lemma singlePauliState_posDef (m : ℕ) (w : ℝ) (hw : |w| ≤ 3 / 4) (i : Fin m) :
    (singlePauliState m w hw i).m.PosDef := by
  let L : ℝ := (2 ^ ((m + 1) / 2) : ℝ)
  have hL_pos : 0 < L := by positivity
  have hlow : (1 / (4 * L)) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) ≤
      (singlePauliState m w hw i).M := by
    have hge : (-(3 / 4 : ℝ)) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) ≤
        w • pauliHerm (blockPauli m i) := by
      have hneg : -(w • pauliHerm (blockPauli m i)) ≤
          (3 / 4 : ℝ) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) := by
        open MatrixOrder in
        change (-(w • pauliHerm (blockPauli m i)).mat) ≤ (3 / 4 : ℝ) • (1 : Matrix _ _ ℂ)
        rw [← Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff (w • pauliHerm (blockPauli m i)).H.neg]
        intro x
        open scoped Matrix.Norms.L2Operator in
        have h1 : |(w • pauliHerm (blockPauli m i)).H.neg.eigenvalues x| ≤
            ‖-(w • pauliHerm (blockPauli m i)).mat‖ :=
          hermitian_eigenvalues_abs_le_l2_opNorm (w • pauliHerm (blockPauli m i)).H.neg x
        open scoped Matrix.Norms.L2Operator in
        have h2 : ‖(pauliHerm (blockPauli m i)).mat‖ ≤ 1 :=
          hermitian_l2_opNorm_le_of_eigenvalues (pauliHerm (blockPauli m i)).H zero_le_one
            (pauliHerm_eigenvalue_abs_le_one (blockPauli m i))
        open scoped Matrix.Norms.L2Operator in
        have h3 : ‖-(w • pauliHerm (blockPauli m i)).mat‖ ≤ 3 / 4 := by
          rw [norm_neg, HermitianMat.mat_smul, norm_smul, Real.norm_eq_abs]
          nlinarith [abs_nonneg w]
        exact (abs_le.mp (h1.trans h3)).2
      simpa [neg_smul] using neg_le_neg hneg
    have h1 : (1 / 4 : ℝ) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) ≤
        (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) + w • pauliHerm (blockPauli m i) := by
      have hadd := add_le_add_left hge (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ)
      rw [add_comm _ (1 : HermitianMat _ ℂ), add_comm (w • pauliHerm (blockPauli m i)) (1 : HermitianMat _ ℂ)] at hadd
      have hrew : (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) +
          (-(3 / 4 : ℝ)) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) =
          (1 / 4 : ℝ) • (1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ) := by
        apply HermitianMat.ext; ext x y
        simp only [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one,
          Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
        push_cast; ring
      rwa [hrew] at hadd
    have h2 := hermitian_smul_le_smul_of_nonneg h1 (inv_nonneg.mpr hL_pos.le)
    rw [smul_smul] at h2
    have hc : L⁻¹ * (1 / 4 : ℝ) = 1 / (4 * L) := by ring
    simpa [singlePauliState, L, hc] using h2
  have hpsd_diff : ((singlePauliState m w hw i).m -
      ((1 / (4 * L) : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)).PosSemidef := by
    convert HermitianMat.le_iff.mp hlow using 1
    ext u v
    simp only [MState.m, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
      Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    dsimp only [L]; push_cast; ring
  have hpd1 : (((1 / (4 * L) : ℝ) : ℂ) • (1 : Matrix (QubitVec ((m + 1) / 2)) _ ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by exact_mod_cast (show (0 : ℝ) < 1 / (4 * L) by positivity))
  have heq : (singlePauliState m w hw i).m =
      (((1 / (4 * L) : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)) +
      ((singlePauliState m w hw i).m - ((1 / (4 * L) : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)) := by abel
  rw [heq]
  exact hpd1.add_posSemidef hpsd_diff

lemma singlePauliState_exp_val (m : ℕ) (w : ℝ) (hw : |w| ≤ 3 / 4) (i j : Fin m) :
    (singlePauliState m w hw i).exp_val (pauliHerm (blockPauli m j)) =
      if j = i then w else 0 := by
  let L : ℝ := (2 ^ ((m + 1) / 2) : ℝ)
  have hL_pos : 0 < L := by positivity
  change ⟪(singlePauliState m w hw i).M, pauliHerm (blockPauli m j)⟫ = _
  simp only [singlePauliState, inner_smul_left, inner_add_left, RCLike.conj_to_real]
  have h1 : ⟪(1 : HermitianMat (QubitVec ((m + 1) / 2)) ℂ), pauliHerm (blockPauli m j)⟫ = 0 := by
    rw [HermitianMat.inner_eq_re_trace, HermitianMat.mat_one, Matrix.one_mul, pauliHerm_mat,
      pauliMat_trace, ite_eq_right_iff.mpr fun h => (blockPauli_ne_id j h).elim, map_zero]
  have hLre : ((2 ^ ((m + 1) / 2) : ℂ)).re = L := by
    rw [show (2 ^ ((m + 1) / 2) : ℂ) = (L : ℂ) by dsimp [L]; push_cast; rfl, Complex.ofReal_re]
  have h2 : ⟪pauliHerm (blockPauli m i), pauliHerm (blockPauli m j)⟫ =
      if j = i then L else 0 := by
    rw [HermitianMat.inner_eq_re_trace, pauliHerm_mat, pauliHerm_mat, pauliMat_mul_trace]
    by_cases hji : j = i
    · subst hji; simp [hLre]
    · have hne : blockPauli m i ≠ blockPauli m j := fun h => hji (blockPauli_inj m h).symm
      rw [ite_eq_right_iff.mpr fun h => (hne h).elim, ite_eq_right_iff.mpr fun h => (hji h).elim,
        map_zero]
  rw [h1, h2, zero_add]
  split_ifs
  · dsimp only [L]; field_simp [hL_pos.ne']
  · simp

lemma singlePauliState_zero_eq_uniform (m : ℕ) (i : Fin m) :
    singlePauliState m 0 (by norm_num) i = MState.uniform := by
  apply MState.ext_m
  ext x y
  by_cases h : x = y
  · subst h
    simp [singlePauliState, MState.m, MState.uniform, MState.ofClassical,
      HermitianMat.diagonal, ProbDistribution.uniform]
  · simp [singlePauliState, MState.m, MState.uniform, MState.ofClassical, HermitianMat.diagonal, h]

private lemma one_add_pauli_sub_smul_posSemidef {n : ℕ} (P : PauliString n) {v c : ℝ}
    (hv : |v| ≤ 1 - c) :
    ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) + (v : ℂ) • pauliMat P -
      (c : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ)).PosSemidef := by
  have hBH : ((1 : HermitianMat (QubitVec n) ℂ) + v • pauliHerm P -
      c • (1 : HermitianMat (QubitVec n) ℂ)).mat =
      1 + (v : ℂ) • pauliMat P - (c : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
    ext a b
    simp only [HermitianMat.mat_sub, HermitianMat.mat_add, HermitianMat.mat_smul,
      HermitianMat.mat_one, pauliHerm_mat, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [← hBH, ← HermitianMat.zero_le_iff]
  have hneg : -(v • pauliHerm P) ≤ (1 - c) • (1 : HermitianMat (QubitVec n) ℂ) := by
    open MatrixOrder in
    change (-(v • pauliHerm P).mat) ≤ (1 - c) • (1 : Matrix _ _ ℂ)
    rw [← Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff (v • pauliHerm P).H.neg]
    intro x
    open scoped Matrix.Norms.L2Operator in
    have h1 := hermitian_eigenvalues_abs_le_l2_opNorm (v • pauliHerm P).H.neg x
    open scoped Matrix.Norms.L2Operator in
    have h2 : ‖(pauliHerm P).mat‖ ≤ 1 :=
      hermitian_l2_opNorm_le_of_eigenvalues (pauliHerm P).H zero_le_one
        (pauliHerm_eigenvalue_abs_le_one P)
    open scoped Matrix.Norms.L2Operator in
    have h3 : ‖-(v • pauliHerm P).mat‖ ≤ 1 - c := by
      rw [norm_neg, HermitianMat.mat_smul, norm_smul, Real.norm_eq_abs]; nlinarith [abs_nonneg v]
    exact (abs_le.mp (h1.trans h3)).2
  have hge : (-(1 - c)) • (1 : HermitianMat (QubitVec n) ℂ) ≤ v • pauliHerm P := by
    rw [neg_smul]; simpa using neg_le_neg hneg
  have hadd := add_le_add_left hge (1 : HermitianMat (QubitVec n) ℂ)
  rw [add_comm _ (1 : HermitianMat _ ℂ), add_comm (v • pauliHerm P) (1 : HermitianMat _ ℂ)] at hadd
  rw [sub_nonneg]
  have hrew : (1 : HermitianMat (QubitVec n) ℂ) + (-(1 - c)) • (1 : HermitianMat (QubitVec n) ℂ) =
      c • (1 : HermitianMat (QubitVec n) ℂ) := by
    apply HermitianMat.ext; ext a b
    simp only [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]; push_cast; ring
  rwa [hrew] at hadd

private lemma piProd_sub_quarter_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {K : ℕ} (hK : K ≤ 2) {B : Matrix d d ℂ}
    (hcond : (K ≤ 1 ∧ (B - ((1 / 4 : ℝ) : ℂ) • (1 : Matrix d d ℂ)).PosSemidef) ∨
      (B - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ)).PosSemidef) :
    (Matrix.piProd (fun _ : Fin K => B) -
      ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin K → d) (Fin K → d) ℂ)).PosSemidef := by
  rcases hcond with ⟨hK1, hB_ge⟩ | hB_ge
  · interval_cases K
    · have heq : Matrix.piProd (fun _ : Fin 0 => B) -
          ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 0 → d) (Fin 0 → d) ℂ) =
          ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 0 → d) (Fin 0 → d) ℂ) := by
        ext x y
        have hxy : x = y := funext fun j => Fin.elim0 j
        subst hxy
        simp [Matrix.piProd]; norm_num
      rw [heq]; exact Matrix.PosSemidef.one.smul (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 3 / 4))
    · have heq : Matrix.piProd (fun _ : Fin 1 => B) -
          ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1 → d) (Fin 1 → d) ℂ) =
          Matrix.piProd (fun _ : Fin 1 => B - ((1 / 4 : ℝ) : ℂ) • (1 : Matrix d d ℂ)) := by
        ext x y
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.piProd, Matrix.of_apply,
          Fin.prod_univ_one, Matrix.one_apply, smul_eq_mul]
        have hiff : (x = y) ↔ (x 0 = y 0) :=
          ⟨fun h => congrFun h 0, fun h => funext fun j => by fin_cases j; exact h⟩
        by_cases h0 : x 0 = y 0
        · have hxy : x = y := hiff.mpr h0; simp [hxy]
        · have hxy : x ≠ y := fun h => h0 (hiff.mp h); simp [hxy, h0]
      rw [heq]; exact Matrix.PosSemidef.piProd (fun _ => hB_ge)
  · have hB_psd : B.PosSemidef := by
      have h1 : B = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) + (B - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ)) := by abel
      rw [h1]
      exact (Matrix.PosSemidef.one.smul (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))).add hB_ge
    interval_cases K
    · have heq : Matrix.piProd (fun _ : Fin 0 => B) -
          ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 0 → d) (Fin 0 → d) ℂ) =
          ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 0 → d) (Fin 0 → d) ℂ) := by
        ext x y
        have hxy : x = y := funext fun j => Fin.elim0 j
        subst hxy
        simp [Matrix.piProd]; norm_num
      rw [heq]; exact Matrix.PosSemidef.one.smul (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 3 / 4))
    · have heq : Matrix.piProd (fun _ : Fin 1 => B) -
          ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1 → d) (Fin 1 → d) ℂ) =
          Matrix.piProd (fun _ : Fin 1 => B - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ)) +
          ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1 → d) (Fin 1 → d) ℂ) := by
        ext x y
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.piProd,
          Matrix.of_apply, Fin.prod_univ_one, Matrix.one_apply, smul_eq_mul]
        have hiff : (x = y) ↔ (x 0 = y 0) :=
          ⟨fun h => congrFun h 0, fun h => funext fun j => by fin_cases j; exact h⟩
        by_cases h0 : x 0 = y 0
        · have hxy : x = y := hiff.mpr h0; simp [hxy]; ring
        · have hxy : x ≠ y := fun h => h0 (hiff.mp h); simp [hxy, h0]
      rw [heq]
      exact (Matrix.PosSemidef.piProd (fun _ => hB_ge)).add
        (Matrix.PosSemidef.one.smul (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 4)))
    · have heq : Matrix.piProd (fun _ : Fin 2 => B) -
          ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) =
          Matrix.piProd (fun c : Fin 2 => if c = 0 then B - ((1 / 2 : ℝ) : ℂ) • 1 else B) +
          Matrix.piProd (fun c : Fin 2 => if c = 0 then ((1 / 2 : ℝ) : ℂ) • 1 else B - ((1 / 2 : ℝ) : ℂ) • 1) := by
        ext x y
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.piProd,
          Matrix.of_apply, Fin.prod_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one, Matrix.one_apply, smul_eq_mul]
        have hiff : (x = y) ↔ (x 0 = y 0 ∧ x 1 = y 1) :=
          ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ => funext fun c => by fin_cases c <;> assumption⟩
        by_cases h0 : x 0 = y 0 <;> by_cases h1 : x 1 = y 1
        · have hxy : x = y := hiff.mpr ⟨h0, h1⟩; simp [hxy]; ring
        · have hxy : x ≠ y := fun h => h1 (hiff.mp h).2; simp [hxy, h0, h1]; ring
        · have hxy : x ≠ y := fun h => h0 (hiff.mp h).1; simp [hxy, h0, h1]
        · have hxy : x ≠ y := fun h => h0 (hiff.mp h).1; simp [hxy, h0, h1]
      rw [heq]
      have hhalf : (((1 / 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
      refine (Matrix.PosSemidef.piProd fun c => ?_).add (Matrix.PosSemidef.piProd fun c => ?_)
      · fin_cases c
        · simpa using hB_ge
        · simpa using hB_psd
      · fin_cases c
        · simpa using hhalf
        · simpa using hB_ge

private lemma piProd_one_add_sub {d : Type*} [Fintype d] [DecidableEq d]
    {K : ℕ} (hK : K ≤ 2) (P : Matrix d d ℂ) {u v : ℝ} (hcond : K ≤ 1 ∨ u ^ 2 = v ^ 2) :
    Matrix.piProd (fun _ : Fin K => (1 : Matrix d d ℂ) + (u : ℂ) • P) -
    Matrix.piProd (fun _ : Fin K => (1 : Matrix d d ℂ) + (v : ℂ) • P) =
    ((u - v : ℝ) : ℂ) • ∑ j : Fin K, siteOpK P j := by
  interval_cases K
  · ext a b; simp [Matrix.piProd]
  · ext a b
    simp only [Matrix.sub_apply, Matrix.piProd, Matrix.of_apply, Fin.prod_univ_one,
      Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_one, siteOpK,
      ↓reduceIte, smul_eq_mul]
    push_cast; ring
  · have huv2 : (u : ℂ) ^ 2 - (v : ℂ) ^ 2 = 0 := by
      rcases hcond with hK1 | hsq
      · omega
      · exact_mod_cast (sub_eq_zero.mpr hsq)
    ext a b
    simp only [Matrix.sub_apply, Matrix.piProd, Matrix.of_apply, Fin.prod_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_two, siteOpK,
      Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, smul_eq_mul]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [h01, ↓reduceIte]
    push_cast
    linear_combination (P (a 0) (b 0) * P (a 1) (b 1)) * huv2

/-- Single-step `χ²` KL bound for comparing `L⁻¹(I + u P_i)` vs `L⁻¹(I + v P_i)` on `K ≤ 2`
    copies (`app_signs.tex` L114–125):
    holds when either `(K ≤ 1)` (singles) or `(|v| ≤ 1/2 ∧ u^2 = v^2)`
    (pairs with quadratic cancellation). -/
theorem singlePauli_kl_sum_le {m K M_out : ℕ} (hK : K ≤ 2)
    {u v : ℝ} (hu : |u| ≤ 3 / 4) (hv : |v| ≤ 3 / 4)
    (hcond : K ≤ 1 ∨ (|v| ≤ 1 / 2 ∧ u ^ 2 = v ^ 2))
    (Λ : POVM (Fin M_out) (Fin K → QubitVec ((m + 1) / 2))) :
    ∑ i : Fin m,
      klDiv (Λ.measure (singlePauliState m u hu i ⊗ᴹ^ K))
            (Λ.measure (singlePauliState m v hv i ⊗ᴹ^ K)) ≤
      4 * (K : ℝ) ^ 2 * (u - v) ^ 2 := by
  let d := QubitVec ((m + 1) / 2)
  let L : ℝ := (2 ^ ((m + 1) / 2) : ℝ)
  have hL_pos : 0 < L := by positivity
  let ρ₀ : MState d := MState.uniform
  have hρ₀_m : ρ₀.m = ((L⁻¹ : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
    ext x y
    by_cases h : x = y
    · subst h
      simp [ρ₀, MState.uniform, MState.ofClassical, MState.m, HermitianMat.diagonal,
        ProbDistribution.uniform, L, d]
    · simp [ρ₀, MState.uniform, MState.ofClassical, MState.m, HermitianMat.diagonal, h]
  have hρ₀K_m : (ρ₀ ⊗ᴹ^ K).m = (((L⁻¹ : ℝ) ^ K : ℝ) : ℂ) • (1 : Matrix (Fin K → d) (Fin K → d) ℂ) := by
    rw [npow_m_eq_piProd, hρ₀_m, piProd_smul, piProd_one]
    simp [Complex.ofReal_pow]
  have hLsmul : ∀ (w : ℝ) (hw : |w| ≤ 3 / 4) (i : Fin m),
      (L : ℂ) • (singlePauliState m w hw i).m = 1 + (w : ℂ) • pauliMat (blockPauli m i) := by
    intro w hw i
    ext x y
    simp only [singlePauliState, MState.m, HermitianMat.mat_smul, HermitianMat.mat_add,
      HermitianMat.mat_one, pauliHerm_mat, Matrix.smul_apply, Matrix.add_apply, Complex.real_smul,
      smul_eq_mul]
    dsimp only [L]; push_cast
    have hLne : ((2 : ℂ) ^ ((m + 1) / 2)) ≠ 0 := by positivity
    field_simp [hLne]
  let p₀ := Λ.measure (ρ₀ ⊗ᴹ^ K)
  let p : Fin m → ProbDistribution (Fin M_out) := fun i => Λ.measure (singlePauliState m u hu i ⊗ᴹ^ K)
  let q : Fin m → ProbDistribution (Fin M_out) := fun i => Λ.measure (singlePauliState m v hv i ⊗ᴹ^ K)
  let mkA : ∀ (y : Fin M_out), 0 < (p₀ y : ℝ) → MState (Fin K → d) := fun y hy =>
    let c : ℝ := (p₀ y : ℝ)⁻¹ * (L⁻¹ : ℝ) ^ K
    have hc_pos : 0 < c := by positivity
    have hpsd : ((c : ℂ) • (Λ.mats y).mat).PosSemidef :=
      (HermitianMat.zero_le_iff.mp (Λ.nonneg y)).smul (by exact_mod_cast hc_pos.le)
    { M := mkHerm ((c : ℂ) • (Λ.mats y).mat) hpsd.isHermitian
      nonneg := HermitianMat.zero_le_iff.mpr hpsd
      tr := by
        rw [HermitianMat.trace_eq_re_trace]
        change Complex.re (((c : ℂ) • (Λ.mats y).mat).trace) = 1
        rw [Matrix.trace_smul, smul_eq_mul]
        have htrE : ((Λ.mats y).mat * (ρ₀ ⊗ᴹ^ K).m).trace = ((p₀ y : ℝ) : ℂ) :=
          (HermitianMat.inner_eq_trace_rc (Λ.mats y) (ρ₀ ⊗ᴹ^ K).M).symm
        rw [hρ₀K_m, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at htrE
        have heq : (c : ℂ) * (Λ.mats y).mat.trace =
            (((p₀ y : ℝ)⁻¹ : ℝ) : ℂ) * ((((L⁻¹ : ℝ) ^ K : ℝ) : ℂ) * (Λ.mats y).mat.trace) := by
          dsimp only [c]; push_cast; ring
        rw [heq, htrE, ← Complex.ofReal_mul, inv_mul_cancel₀ hy.ne', Complex.ofReal_one, Complex.one_re] }
  have hlik : ∀ (y : Fin M_out) (hy : 0 < (p₀ y : ℝ)) (σ : MState d),
      (Λ.measure (σ ⊗ᴹ^ K) y : ℝ) / (p₀ y : ℝ) =
        Complex.re ((mkA y hy).m * Matrix.piProd (fun _ : Fin K => (L : ℂ) • σ.m)).trace := by
    intro y hy σ
    have htr : ((mkA y hy).m * Matrix.piProd (fun _ : Fin K => (L : ℂ) • σ.m)).trace =
        (((p₀ y : ℝ)⁻¹ : ℝ) : ℂ) * ((Λ.mats y).mat * (σ ⊗ᴹ^ K).m).trace := by
      change ((((p₀ y : ℝ)⁻¹ * (L⁻¹ : ℝ) ^ K : ℝ) : ℂ) • (Λ.mats y).mat *
          Matrix.piProd (fun _ : Fin K => (L : ℂ) • σ.m)).trace = _
      rw [piProd_smul, ← npow_m_eq_piProd, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.trace_smul, smul_eq_mul]
      have hsc : (((p₀ y : ℝ)⁻¹ * (L⁻¹ : ℝ) ^ K : ℝ) : ℂ) * (∏ _ : Fin K, (L : ℂ)) =
          (((p₀ y : ℝ)⁻¹ : ℝ) : ℂ) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hinvL : (L⁻¹ : ℝ) ^ K * L ^ K = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hL_pos.ne', one_pow]
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_assoc, hinvL, mul_one]
      rw [hsc]
    rw [htr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hinner : Complex.re ((Λ.mats y).mat * (σ ⊗ᴹ^ K).m).trace = (Λ.measure (σ ⊗ᴹ^ K) y : ℝ) :=
      (HermitianMat.inner_eq_re_trace (Λ.mats y) (σ ⊗ᴹ^ K).M).symm
    rw [hinner, div_eq_inv_mul]
  have hq_ge : ∀ (y : Fin M_out) (hy : 0 < (p₀ y : ℝ)) (i : Fin m),
      (1 / 4 : ℝ) ≤ (q i y : ℝ) / (p₀ y : ℝ) := by
    intro y hy i
    rw [hlik y hy (singlePauliState m v hv i), hLsmul v hv i]
    have hBK_ge : (Matrix.piProd (fun _ : Fin K => (1 : Matrix d d ℂ) + (v : ℂ) • pauliMat (blockPauli m i)) -
        ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin K → d) (Fin K → d) ℂ)).PosSemidef := by
      apply piProd_sub_quarter_posSemidef hK
      rcases hcond with hK1 | ⟨hv_half, _⟩
      · exact Or.inl ⟨hK1, one_add_pauli_sub_smul_posSemidef (blockPauli m i) (by linarith)⟩
      · exact Or.inr (one_add_pauli_sub_smul_posSemidef (blockPauli m i) (by linarith))
    have hnn : 0 ≤ Complex.re ((mkA y hy).m *
        (Matrix.piProd (fun _ : Fin K => (1 : Matrix d d ℂ) + (v : ℂ) • pauliMat (blockPauli m i)) -
          ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin K → d) _ ℂ))).trace := by
      let Hdiff : HermitianMat (Fin K → d) ℂ := mkHerm _ hBK_ge.isHermitian
      have h0 : 0 ≤ Hdiff := (HermitianMat.zero_le_iff (A := Hdiff)).mpr hBK_ge
      have hexp : 0 ≤ (mkA y hy).exp_val Hdiff := (mkA y hy).exp_val_nonneg h0
      rw [MState.exp_val, HermitianMat.inner_eq_re_trace] at hexp
      exact hexp
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, (mkA y hy).tr', mul_one, Complex.sub_re] at hnn
    have h14 : Complex.re (((1 / 4 : ℝ) : ℂ)) = 1 / 4 := Complex.ofReal_re (1 / 4)
    rw [h14] at hnn
    linarith
  have hdiff_sum : ∀ (y : Fin M_out) (hy : 0 < (p₀ y : ℝ)),
      ∑ i : Fin m, ((p i y : ℝ) / (p₀ y : ℝ) - (q i y : ℝ) / (p₀ y : ℝ)) ^ 2 ≤
        (K : ℝ) ^ 2 * (u - v) ^ 2 := by
    intro y hy
    have hdiff_i : ∀ i : Fin m,
        (p i y : ℝ) / (p₀ y : ℝ) - (q i y : ℝ) / (p₀ y : ℝ) =
          (u - v) * ∑ j : Fin K, (marginalStateK (mkA y hy) j).exp_val (pauliHerm (blockPauli m i)) := by
      intro i
      rw [hlik y hy (singlePauliState m u hu i), hlik y hy (singlePauliState m v hv i),
        hLsmul u hu i, hLsmul v hv i, ← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub]
      have hmat_diff := piProd_one_add_sub hK (pauliMat (blockPauli m i)) (hcond.imp id And.right)
      rw [hmat_diff, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum,
        Matrix.trace_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => (exp_val_marginalStateK (mkA y hy) (pauliHerm (blockPauli m i)) j).symm
    simp_rw [hdiff_i, mul_pow, ← Finset.mul_sum]
    have hsum_le : ∑ i : Fin m,
        (∑ j : Fin K, (marginalStateK (mkA y hy) j).exp_val (pauliHerm (blockPauli m i))) ^ 2 ≤ (K : ℝ) ^ 2 := by
      have hcs : ∀ i : Fin m,
          (∑ j : Fin K, (marginalStateK (mkA y hy) j).exp_val (pauliHerm (blockPauli m i))) ^ 2 ≤
          (K : ℝ) * ∑ j : Fin K, ((marginalStateK (mkA y hy) j).exp_val (pauliHerm (blockPauli m i))) ^ 2 := by
        intro i
        let f : Fin K → ℝ := fun j => (marginalStateK (mkA y hy) j).exp_val (pauliHerm (blockPauli m i))
        have hnn : (0 : ℝ) ≤ ∑ j : Fin K, ∑ k : Fin K, (f j - f k) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : ∑ j : Fin K, ∑ k : Fin K, (f j - f k) ^ 2 =
            2 * (K : ℝ) * (∑ j : Fin K, (f j) ^ 2) - 2 * (∑ j : Fin K, f j) ^ 2 := by
          simp only [sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hmul : ∑ j : Fin K, ∑ k : Fin K, 2 * f j * f k = 2 * (∑ j : Fin K, f j) ^ 2 := by
            simp only [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
          have hsum1 : ∑ j : Fin K, (K : ℝ) * (f j) ^ 2 = (K : ℝ) * ∑ j : Fin K, (f j) ^ 2 :=
            (Finset.mul_sum Finset.univ _ (K : ℝ)).symm
          rw [hmul, hsum1]; ring
        linarith
      calc ∑ i : Fin m, _
          ≤ ∑ i : Fin m, (K : ℝ) * ∑ j : Fin K,
              ((marginalStateK (mkA y hy) j).exp_val (pauliHerm (blockPauli m i))) ^ 2 :=
            Finset.sum_le_sum fun i _ => hcs i
        _ = (K : ℝ) * ∑ j : Fin K, ∑ i : Fin m,
              ((marginalStateK (mkA y hy) j).exp_val (pauliHerm (blockPauli m i))) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (K : ℝ) * ∑ _j : Fin K, (1 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
            refine Finset.sum_le_sum fun j _ => ?_
            exact (pauli_anticomm_uncertainty (blockPauli m) (fun _ _ h => blockPauli_anticomm h)).2
              (marginalStateK (mkA y hy) j)
        _ = (K : ℝ) ^ 2 := by simp [sq]
    nlinarith [sq_nonneg (u - v)]
  -- Combine via `klDiv ≤ chiSqDiv`.
  have hac_pq : ∀ i : Fin m, AbsCont (p i) (q i) := fun i =>
    absCont_measure_of_posDef Λ _ _ (npow_posDef (singlePauliState_posDef m v hv i) K)
  have hac_p0 : ∀ i : Fin m, AbsCont (p i) p₀ := fun i =>
    absCont_measure_of_posDef Λ _ _ (npow_posDef MState.uniform_posDef K)
  have hac_q0 : ∀ i : Fin m, AbsCont (q i) p₀ := fun i =>
    absCont_measure_of_posDef Λ _ _ (npow_posDef MState.uniform_posDef K)
  calc ∑ i : Fin m, klDiv (p i) (q i)
      ≤ ∑ i : Fin m, chiSqDiv (p i) (q i) := Finset.sum_le_sum fun i _ => kl_le_chiSq (hac_pq i)
    _ = ∑ y : Fin M_out, ∑ i : Fin m,
          if (q i y : ℝ) = 0 then (0 : ℝ) else ((p i y : ℝ) - (q i y : ℝ)) ^ 2 / (q i y : ℝ) := by
        unfold chiSqDiv; exact Finset.sum_comm
    _ ≤ ∑ y : Fin M_out, (p₀ y : ℝ) * (4 * (K : ℝ) ^ 2 * (u - v) ^ 2) := by
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hp0 : (p₀ y : ℝ) = 0
        · rw [hp0, zero_mul]
          refine Finset.sum_nonpos fun i _ => ?_
          rw [hac_q0 i y hp0]; simp
        · have hy : 0 < (p₀ y : ℝ) := lt_of_le_of_ne (prob_nonneg p₀ y) (Ne.symm hp0)
          have hterm : ∀ i : Fin m,
              (if (q i y : ℝ) = 0 then (0 : ℝ) else ((p i y : ℝ) - (q i y : ℝ)) ^ 2 / (q i y : ℝ)) ≤
              4 * (p₀ y : ℝ) * ((p i y : ℝ) / (p₀ y : ℝ) - (q i y : ℝ) / (p₀ y : ℝ)) ^ 2 := by
            intro i
            have hqi_lb := hq_ge y hy i
            have hqi_pos : 0 < (q i y : ℝ) := by
              have := mul_pos (show (0 : ℝ) < 1 / 4 by norm_num) hy
              rw [le_div_iff₀ hy] at hqi_lb; linarith
            rw [ite_eq_right_iff.mpr fun h => (hqi_pos.ne' h).elim]
            have hrew : ((p i y : ℝ) - (q i y : ℝ)) ^ 2 / (q i y : ℝ) =
                (p₀ y : ℝ) * ((p i y : ℝ) / (p₀ y : ℝ) - (q i y : ℝ) / (p₀ y : ℝ)) ^ 2 /
                  ((q i y : ℝ) / (p₀ y : ℝ)) := by
              field_simp [hy.ne', hqi_pos.ne']
            rw [hrew, div_le_iff₀ (div_pos hqi_pos hy)]
            have hnn : 0 ≤ (p₀ y : ℝ) * ((p i y : ℝ) / (p₀ y : ℝ) - (q i y : ℝ) / (p₀ y : ℝ)) ^ 2 := by
              positivity
            nlinarith
          calc ∑ i : Fin m, _
              ≤ ∑ i : Fin m, 4 * (p₀ y : ℝ) *
                  ((p i y : ℝ) / (p₀ y : ℝ) - (q i y : ℝ) / (p₀ y : ℝ)) ^ 2 :=
                Finset.sum_le_sum fun i _ => hterm i
            _ = 4 * (p₀ y : ℝ) * ∑ i : Fin m,
                  ((p i y : ℝ) / (p₀ y : ℝ) - (q i y : ℝ) / (p₀ y : ℝ)) ^ 2 :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ 4 * (p₀ y : ℝ) * ((K : ℝ) ^ 2 * (u - v) ^ 2) :=
                mul_le_mul_of_nonneg_left (hdiff_sum y hy) (by positivity)
            _ = (p₀ y : ℝ) * (4 * (K : ℝ) ^ 2 * (u - v) ^ 2) := by ring
    _ = 4 * (K : ℝ) ^ 2 * (u - v) ^ 2 := by
        rw [← Finset.sum_mul, p₀.normalized, one_mul]

/-- A fixed (nonadaptive) measurement schedule of length `len` with batch sizes `≤ B`. -/
structure FixedSchedule (d : Type) [Fintype d] [DecidableEq d] (B : ℕ) where
  len : ℕ
  batchSize : Fin len → ℕ
  batchLe : ∀ t, batchSize t ≤ B
  numOut : Fin len → ℕ
  numOutPos : ∀ t, 0 < numOut t
  povm : ∀ t, POVM (Fin (numOut t)) (Fin (batchSize t) → d)

/-- Protocol `prot` follows fixed schedule `sched` starting from step `t₀`
    (allowing arbitrary adaptive early stopping, while measurement choices stay fixed). -/
inductive IsNonadaptiveFrom {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (sched : FixedSchedule d B) : ℕ → AdaptiveBatchProtocol d Out B → Prop
  | halt (t : ℕ) (out : Out) : IsNonadaptiveFrom sched t (.halt out)
  | step (t : ℕ) (hlt : t < sched.len)
      (next : Fin (sched.numOut ⟨t, hlt⟩) → AdaptiveBatchProtocol d Out B) :
      (∀ y, IsNonadaptiveFrom sched (t + 1) (next y)) →
      IsNonadaptiveFrom sched t
        (.step (sched.batchSize ⟨t, hlt⟩) (sched.batchLe ⟨t, hlt⟩)
          (sched.numOut ⟨t, hlt⟩) (sched.numOutPos ⟨t, hlt⟩) (sched.povm ⟨t, hlt⟩) next)

/-- A protocol is nonadaptive if it follows some fixed measurement schedule from step `0`. -/
def IsNonadaptive {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (prot : AdaptiveBatchProtocol d Out B) : Prop :=
  ∃ sched : FixedSchedule d B, IsNonadaptiveFrom sched 0 prot

def scheduleReindex {d₁ d₂ : Type} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B : ℕ} (sched : FixedSchedule d₁ B) (e : d₂ ≃ d₁) : FixedSchedule d₂ B where
  len := sched.len
  batchSize := sched.batchSize
  batchLe := sched.batchLe
  numOut := sched.numOut
  numOutPos := sched.numOutPos
  povm t := povmReindex (sched.povm t) (Equiv.arrowCongr (Equiv.refl (Fin (sched.batchSize t))) e)

def scheduleAbsorbRight {d₁ d₂ : Type} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B : ℕ} (sched : FixedSchedule (d₁ × d₂) B) (σ : MState d₂) : FixedSchedule d₁ B where
  len := sched.len
  batchSize := sched.batchSize
  batchLe := sched.batchLe
  numOut := sched.numOut
  numOutPos := sched.numOutPos
  povm t := povmAbsorbRightCopy (sched.povm t) σ

lemma isNonadaptiveFrom_reindex {d₁ d₂ Out : Type} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {B : ℕ} {sched : FixedSchedule d₁ B}
    {t : ℕ} {prot : AdaptiveBatchProtocol d₁ Out B}
    (h : IsNonadaptiveFrom sched t prot) (e : d₂ ≃ d₁) :
    IsNonadaptiveFrom (scheduleReindex sched e) t (protocolReindex prot e) := by
  induction h with
  | halt t out => exact .halt t out
  | step t hlt next _ ih =>
      dsimp only [protocolReindex]
      exact IsNonadaptiveFrom.step (sched := scheduleReindex sched e) t hlt _ ih

lemma isNonadaptive_reindex {d₁ d₂ Out : Type} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {B : ℕ} {prot : AdaptiveBatchProtocol d₁ Out B}
    (h : IsNonadaptive prot) (e : d₂ ≃ d₁) :
    IsNonadaptive (protocolReindex prot e) :=
  let ⟨sched, hs⟩ := h
  ⟨scheduleReindex sched e, isNonadaptiveFrom_reindex hs e⟩

lemma isNonadaptiveFrom_absorbRight {d₁ d₂ Out : Type} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {B : ℕ} {sched : FixedSchedule (d₁ × d₂) B}
    {t : ℕ} {prot : AdaptiveBatchProtocol (d₁ × d₂) Out B}
    (h : IsNonadaptiveFrom sched t prot) (σ : MState d₂) :
    IsNonadaptiveFrom (scheduleAbsorbRight sched σ) t (protocolAbsorbRight prot σ) := by
  induction h with
  | halt t out => exact .halt t out
  | step t hlt next _ ih =>
      dsimp only [protocolAbsorbRight]
      exact IsNonadaptiveFrom.step (sched := scheduleAbsorbRight sched σ) t hlt _ ih

lemma isNonadaptive_absorbRight {d₁ d₂ Out : Type} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {B : ℕ} {prot : AdaptiveBatchProtocol (d₁ × d₂) Out B}
    (h : IsNonadaptive prot) (σ : MState d₂) :
    IsNonadaptive (protocolAbsorbRight prot σ) :=
  let ⟨sched, hs⟩ := h
  ⟨scheduleAbsorbRight sched σ, isNonadaptiveFrom_absorbRight hs σ⟩

lemma isNonadaptiveFrom_mapOut {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d]
    {B : ℕ} {sched : FixedSchedule d B} {t : ℕ} {prot : AdaptiveBatchProtocol d Out₁ B}
    (h : IsNonadaptiveFrom sched t prot) (f : Out₁ → Out₂) :
    IsNonadaptiveFrom sched t (protocolMapOut f prot) := by
  induction h with
  | halt t out => exact .halt t (f out)
  | step t hlt next _ ih => exact .step t hlt _ ih

lemma isNonadaptive_mapOut {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d]
    {B : ℕ} {prot : AdaptiveBatchProtocol d Out₁ B}
    (h : IsNonadaptive prot) (f : Out₁ → Out₂) :
    IsNonadaptive (protocolMapOut f prot) :=
  let ⟨sched, hs⟩ := h
  ⟨sched, isNonadaptiveFrom_mapOut hs f⟩

/-- Deterministic cumulative copies used by the first `t` steps of a fixed schedule. -/
def prefixCopies {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (sched : FixedSchedule d B) (t : ℕ) : ℕ :=
  ∑ i : Fin sched.len, if i.val < t then sched.batchSize i else 0

lemma prefixCopies_zero {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (sched : FixedSchedule d B) : prefixCopies sched 0 = 0 := by
  simp [prefixCopies]

lemma prefixCopies_succ {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (sched : FixedSchedule d B) {t : ℕ} (ht : t < sched.len) :
    prefixCopies sched (t + 1) = prefixCopies sched t + sched.batchSize ⟨t, ht⟩ := by
  unfold prefixCopies
  have hsplit : ∀ i : Fin sched.len,
      (if i.val < t + 1 then sched.batchSize i else 0) =
      (if i.val < t then sched.batchSize i else 0) +
      (if i = ⟨t, ht⟩ then sched.batchSize i else 0) := by
    intro i
    by_cases hlt : i.val < t
    · have h1 : i.val < t + 1 := by omega
      have hne : i ≠ ⟨t, ht⟩ := fun h => by subst h; simp at hlt
      simp [hlt, h1, hne]
    · by_cases heq : i.val = t
      · have hi : i = ⟨t, ht⟩ := Fin.ext heq
        simp [hi]
      · have h1 : ¬ i.val < t + 1 := by omega
        have hne : i ≠ ⟨t, ht⟩ := fun h => heq (congrArg Fin.val h)
        simp [hlt, h1, hne]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ⟨t, ht⟩]
  · simp
  · intro i _ hi; simp [hi]
  · simp

lemma prefixCopies_mono {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (sched : FixedSchedule d B) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    prefixCopies sched t₁ ≤ prefixCopies sched t₂ := by
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

/-- Conditioning a `probProdPi` expectation on a single coordinate `j₀` when the integrand
    `F y ω` does not depend on `ω j₀`. -/
lemma probExpect_prodPi_condition {T : ℕ} {α : Fin T → Type*} [∀ j, Fintype (α j)]
    (π : ∀ j, ProbDistribution (α j)) (j₀ : Fin T)
    (F : α j₀ → (∀ j : Fin T, α j) → ℝ)
    (hindep : ∀ y ω₁ ω₂, (∀ j : Fin T, j ≠ j₀ → ω₁ j = ω₂ j) → F y ω₁ = F y ω₂) :
    probExpect (probProdPi π) (fun ω => F (ω j₀) ω) =
      probExpect (π j₀) (fun y => probExpect (probProdPi π) (fun ω => F y ω)) := by
  let Rest := ∀ j : {j : Fin T // j ≠ j₀}, α j.1
  let e : (α j₀ × Rest) ≃ (∀ j : Fin T, α j) :=
    { toFun := fun ⟨y, r⟩ j => if h : j = j₀ then h ▸ y else r ⟨j, h⟩
      invFun := fun ω => (ω j₀, fun j => ω j.1)
      left_inv := fun ⟨y, r⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])
      right_inv := fun ω => funext fun j => by
        by_cases h : j = j₀
        · subst h; simp
        · simp [h] }
  have hpi : ∀ y r, (probProdPi π (e (y, r)) : ℝ) =
      (π j₀ y : ℝ) * ∏ j : {j : Fin T // j ≠ j₀}, (π j.1 (r j) : ℝ) := by
    intro y r
    rw [probProdPi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    congr 1
    · simp [e]
    · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
      · intro ⟨j, hj⟩ _; exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩
      · intro j hj
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp [e, hne]
  have hinner : ∀ y : α j₀,
      probExpect (probProdPi π) (fun ω => F y ω) =
        ∑ r : Rest, (∏ j : {j : Fin T // j ≠ j₀}, (π j.1 (r j) : ℝ)) * F y (e (y, r)) := by
    intro y
    unfold probExpect
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hterm : ∀ (y' : α j₀) (r : Rest),
        (probProdPi π (e (y', r)) : ℝ) * F y (e (y', r)) =
          (π j₀ y' : ℝ) * ((∏ j : {j : Fin T // j ≠ j₀}, (π j.1 (r j) : ℝ)) * F y (e (y, r))) := by
      intro y' r
      rw [hpi y' r, hindep y (e (y', r)) (e (y, r)) (fun j hj => by simp [e, hj])]
      ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, (π j₀).normalized, one_mul]
  unfold probExpect
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  change _ = (π j₀ y : ℝ) * probExpect (probProdPi π) (fun ω => F y ω)
  rw [hinner y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have he0 : e (y, r) j₀ = y := by simp [e]
  dsimp only
  rw [hpi y r, he0]; ring

/-- Lifting a decidable predicate `E : Out → Prop` to `Option Out` (returning `False` on `none`). -/
def optPred {Out : Type*} (E : Out → Prop) : Option Out → Prop
  | some o => E o
  | none => False

instance instDecidablePredOptPred {Out : Type*} (E : Out → Prop) [DecidablePred E] :
    DecidablePred (optPred E)
  | some o => inferInstanceAs (Decidable (E o))
  | none => isFalse id

/-- Simulate a protocol against the first `T ≤ sched.len` fixed-schedule outcomes,
    returning `none` if the protocol attempts to measure at step `≥ T` or mismatches `numOut`. -/
def simNonadaptive {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (sched : FixedSchedule d B) (T : ℕ) (hT : T ≤ sched.len) :
    ℕ → AdaptiveBatchProtocol d Out B →
    (∀ j : Fin T, Fin (sched.numOut ⟨j.val, by omega⟩)) → Option Out
  | _, .halt out, _ => some out
  | t, .step _ _ M_out _ _ next, ω =>
      if ht : t < T then
        if hM : M_out = sched.numOut ⟨t, by omega⟩ then
          simNonadaptive sched T hT (t + 1) (next (Fin.cast hM.symm (ω ⟨t, ht⟩))) ω
        else none
      else none

lemma simNonadaptive_step_eq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (sched : FixedSchedule d B) (T : ℕ) (hT : T ≤ sched.len)
    {t : ℕ} (hlt : t < sched.len)
    (next : Fin (sched.numOut ⟨t, hlt⟩) → AdaptiveBatchProtocol d Out B)
    (ω : ∀ j : Fin T, Fin (sched.numOut ⟨j.val, by omega⟩)) :
    simNonadaptive sched T hT t
      (.step (sched.batchSize ⟨t, hlt⟩) (sched.batchLe ⟨t, hlt⟩)
        (sched.numOut ⟨t, hlt⟩) (sched.numOutPos ⟨t, hlt⟩) (sched.povm ⟨t, hlt⟩) next) ω =
    if ht : t < T then simNonadaptive sched T hT (t + 1) (next (ω ⟨t, ht⟩)) ω else none := by
  conv_lhs => unfold simNonadaptive
  by_cases ht : t < T
  · simp only [ht, ↓reduceDIte]; rfl
  · simp only [ht, ↓reduceDIte]

lemma simNonadaptive_eq_of_eq_ge {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (sched : FixedSchedule d B) (T : ℕ) (hT : T ≤ sched.len)
    {t₀ : ℕ} {prot : AdaptiveBatchProtocol d Out B}
    (h : IsNonadaptiveFrom sched t₀ prot)
    (ω₁ ω₂ : ∀ j : Fin T, Fin (sched.numOut ⟨j.val, by omega⟩))
    (heq : ∀ j : Fin T, t₀ ≤ j.val → ω₁ j = ω₂ j) :
    simNonadaptive sched T hT t₀ prot ω₁ = simNonadaptive sched T hT t₀ prot ω₂ := by
  induction h with
  | halt _ _ => rfl
  | step t hlt next _ ih =>
      rw [simNonadaptive_step_eq, simNonadaptive_step_eq]
      by_cases ht : t < T
      · simp only [ht, ↓reduceDIte]
        rw [heq ⟨t, ht⟩ le_rfl]
        exact ih (ω₂ ⟨t, ht⟩) (fun j hj => heq j (by omega))
      · simp only [ht, ↓reduceDIte]

private lemma expectedCopies_nonneg {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (prot : AdaptiveBatchProtocol d Out B) (ρ : MState d) :
    0 ≤ prot.expectedCopies ρ := by
  induction prot with
  | halt _ =>
      rw [AdaptiveBatchProtocol.expectedCopies, AdaptiveBatchProtocol.expectedCopiesSupply_halt]
  | step k _ _ _ Λ next ih =>
      rw [AdaptiveBatchProtocol.expectedCopies, AdaptiveBatchProtocol.expectedCopiesSupply_step]
      have hnn : 0 ≤ probExpect (Λ.measure (ρ ⊗ᴹ^ k)) (fun y => (next y).expectedCopies ρ) :=
        probExpect_nonneg (Λ.measure (ρ ⊗ᴹ^ k)) fun y => ih y
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exact add_nonneg hk hnn

/-- Core truncation & Markov-stopping lemma for nonadaptive protocols (`app_signs.tex` L126–132):
    simultaneously bounds simulated event probability from above and below, and bounds the
    non-halting probability by `expectedCopies / remBudget`. -/
lemma simNonadaptive_bounds {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (sched : FixedSchedule d B) (T : ℕ) (hT : T ≤ sched.len)
    {t₀ : ℕ} {prot : AdaptiveBatchProtocol d Out B}
    (h : IsNonadaptiveFrom sched t₀ prot) (ρ : MState d)
    (E : Out → Prop) [DecidablePred E] :
    let π := probProdPi (fun j : Fin T =>
      (sched.povm ⟨j.val, by omega⟩).measure (ρ ⊗ᴹ^ sched.batchSize ⟨j.val, by omega⟩))
    let sim := simNonadaptive sched T hT t₀ prot
    let remBudget : ℝ :=
      if t₀ ≤ T then
        (if T < sched.len then ((prefixCopies sched (T + 1) - prefixCopies sched t₀ : ℕ) : ℝ) else 0)
      else 0
    probEvent π (fun ω => optPred E (sim ω)) ≤ protocolEventProb prot ρ E ∧
    protocolEventProb prot ρ E - probEvent π (fun ω => optPred E (sim ω)) ≤
      probEvent π (fun ω => sim ω = none) ∧
    remBudget * probEvent π (fun ω => sim ω = none) ≤ prot.expectedCopies ρ := by
  induction h with
  | halt t out =>
      dsimp only
      have h1 : probEvent (probProdPi fun j : Fin T =>
          (sched.povm ⟨j.val, by omega⟩).measure (ρ ⊗ᴹ^ sched.batchSize ⟨j.val, by omega⟩))
          (fun ω => optPred E (simNonadaptive sched T hT t (.halt out) ω)) = if E out then (1 : ℝ) else 0 := by
        rw [probEvent_eq_expect]
        by_cases hE : E out <;> simp [simNonadaptive, optPred, hE, probExpect_const]
      have h2 : probEvent (probProdPi fun j : Fin T =>
          (sched.povm ⟨j.val, by omega⟩).measure (ρ ⊗ᴹ^ sched.batchSize ⟨j.val, by omega⟩))
          (fun ω => simNonadaptive sched T hT t (.halt out) ω = none) = 0 := by
        rw [probEvent_eq_expect]
        simp [simNonadaptive, probExpect_const]
      refine ⟨?_, ?_, ?_⟩
      · rw [protocolEventProb_halt, h1]
      · rw [protocolEventProb_halt, h1, h2, sub_self]
      · rw [h2, mul_zero, AdaptiveBatchProtocol.expectedCopies,
          AdaptiveBatchProtocol.expectedCopiesSupply_halt]
  | step t hlt next hnext ih =>
      set π := probProdPi (fun j : Fin T =>
        (sched.povm ⟨j.val, by omega⟩).measure (ρ ⊗ᴹ^ sched.batchSize ⟨j.val, by omega⟩))
      set pt := (sched.povm ⟨t, hlt⟩).measure (ρ ⊗ᴹ^ sched.batchSize ⟨t, hlt⟩)
      by_cases ht : t < T
      · have hE_eq : probEvent π
            (fun ω => optPred E (simNonadaptive sched T hT t
              (.step (sched.batchSize ⟨t, hlt⟩) (sched.batchLe ⟨t, hlt⟩)
                (sched.numOut ⟨t, hlt⟩) (sched.numOutPos ⟨t, hlt⟩) (sched.povm ⟨t, hlt⟩) next) ω)) =
          probExpect pt (fun y => probEvent π
            (fun ω => optPred E (simNonadaptive sched T hT (t + 1) (next y) ω))) := by
          rw [probEvent_eq_expect]
          have hrew : (fun ω => if optPred E (simNonadaptive sched T hT t
                (.step (sched.batchSize ⟨t, hlt⟩) (sched.batchLe ⟨t, hlt⟩)
                  (sched.numOut ⟨t, hlt⟩) (sched.numOutPos ⟨t, hlt⟩) (sched.povm ⟨t, hlt⟩) next) ω)
                then (1 : ℝ) else 0) =
              fun ω => (fun y ω' => if optPred E (simNonadaptive sched T hT (t + 1) (next y) ω')
                then (1 : ℝ) else 0) (ω ⟨t, ht⟩) ω := by
            funext ω; rw [simNonadaptive_step_eq]; simp only [ht, ↓reduceDIte]
          rw [hrew]
          dsimp only [π]
          rw [probExpect_prodPi_condition _ ⟨t, ht⟩
            (F := fun y ω' => if optPred E (simNonadaptive sched T hT (t + 1) (next y) ω') then (1 : ℝ) else 0)]
          · simp only [probEvent_eq_expect]; rfl
          · intro y ω₁ ω₂ hne
            have hsim := simNonadaptive_eq_of_eq_ge sched T hT (hnext y) ω₁ ω₂
              (fun j hj => hne j (fun h => by rw [h] at hj; simp at hj))
            rw [hsim]
        have hN_eq : probEvent π
            (fun ω => simNonadaptive sched T hT t
              (.step (sched.batchSize ⟨t, hlt⟩) (sched.batchLe ⟨t, hlt⟩)
                (sched.numOut ⟨t, hlt⟩) (sched.numOutPos ⟨t, hlt⟩) (sched.povm ⟨t, hlt⟩) next) ω = none) =
            probExpect pt (fun y => probEvent π (fun ω => simNonadaptive sched T hT (t + 1) (next y) ω = none)) := by
          rw [probEvent_eq_expect]
          have hrew : (fun ω => if simNonadaptive sched T hT t
                (.step (sched.batchSize ⟨t, hlt⟩) (sched.batchLe ⟨t, hlt⟩)
                  (sched.numOut ⟨t, hlt⟩) (sched.numOutPos ⟨t, hlt⟩) (sched.povm ⟨t, hlt⟩) next) ω = none
                then (1 : ℝ) else 0) =
              fun ω => (fun y ω' => if simNonadaptive sched T hT (t + 1) (next y) ω' = none
                then (1 : ℝ) else 0) (ω ⟨t, ht⟩) ω := by
            funext ω; rw [simNonadaptive_step_eq]; simp only [ht, ↓reduceDIte]
          rw [hrew]
          dsimp only [π]
          rw [probExpect_prodPi_condition _ ⟨t, ht⟩
            (F := fun y ω' => if simNonadaptive sched T hT (t + 1) (next y) ω' = none then (1 : ℝ) else 0)]
          · simp only [probEvent_eq_expect]; rfl
          · intro y ω₁ ω₂ hne
            have hsim := simNonadaptive_eq_of_eq_ge sched T hT (hnext y) ω₁ ω₂
              (fun j hj => hne j (fun h => by rw [h] at hj; simp at hj))
            rw [hsim]
        have hprotE : protocolEventProb
            (.step (sched.batchSize ⟨t, hlt⟩) (sched.batchLe ⟨t, hlt⟩)
              (sched.numOut ⟨t, hlt⟩) (sched.numOutPos ⟨t, hlt⟩) (sched.povm ⟨t, hlt⟩) next) ρ E =
            probExpect pt (fun y => protocolEventProb (next y) ρ E) :=
          protocolEventProb_step (sched.batchSize ⟨t, hlt⟩) (sched.batchLe ⟨t, hlt⟩)
            (sched.numOut ⟨t, hlt⟩) (sched.numOutPos ⟨t, hlt⟩) (sched.povm ⟨t, hlt⟩) next ρ E
        have hprotC : (AdaptiveBatchProtocol.step (sched.batchSize ⟨t, hlt⟩) (sched.batchLe ⟨t, hlt⟩)
            (sched.numOut ⟨t, hlt⟩) (sched.numOutPos ⟨t, hlt⟩) (sched.povm ⟨t, hlt⟩) next).expectedCopies ρ =
            (sched.batchSize ⟨t, hlt⟩ : ℝ) + probExpect pt (fun y => (next y).expectedCopies ρ) :=
          AdaptiveBatchProtocol.expectedCopiesSupply_step _ _ _ _ _ _ _
        refine ⟨?_, ?_, ?_⟩
        · rw [hE_eq, hprotE]; exact probExpect_mono pt fun y => (ih y).1
        · rw [hprotE, hE_eq, hN_eq, ← probExpect_sub]
          exact probExpect_mono pt fun y => (ih y).2.1
        · rw [hprotC, hN_eq]
          have ht_le : t ≤ T := ht.le
          have ht1_le : t + 1 ≤ T := ht
          simp only [ht_le, ↓reduceIte]
          by_cases hTlt : T < sched.len
          · simp only [hTlt, ↓reduceIte]
            have hsplit_nat : prefixCopies sched (T + 1) - prefixCopies sched t =
                sched.batchSize ⟨t, hlt⟩ + (prefixCopies sched (T + 1) - prefixCopies sched (t + 1)) := by
              have h1 : prefixCopies sched (t + 1) = prefixCopies sched t + sched.batchSize ⟨t, hlt⟩ :=
                prefixCopies_succ sched hlt
              have h2 : prefixCopies sched (t + 1) ≤ prefixCopies sched (T + 1) :=
                prefixCopies_mono sched (by omega)
              omega
            have hsplit_r : ((prefixCopies sched (T + 1) - prefixCopies sched t : ℕ) : ℝ) =
                (sched.batchSize ⟨t, hlt⟩ : ℝ) +
                ((prefixCopies sched (T + 1) - prefixCopies sched (t + 1) : ℕ) : ℝ) := by
              exact_mod_cast hsplit_nat
            rw [hsplit_r, add_mul]
            have hfirst : (sched.batchSize ⟨t, hlt⟩ : ℝ) *
                probExpect pt (fun y => probEvent π (fun ω => simNonadaptive sched T hT (t + 1) (next y) ω = none)) ≤
                (sched.batchSize ⟨t, hlt⟩ : ℝ) := by
              have hle1 : probExpect pt (fun y => probEvent π (fun ω => simNonadaptive sched T hT (t + 1) (next y) ω = none)) ≤ 1 :=
                (probExpect_mono pt fun y => probEvent_le_one _ _).trans_eq (probExpect_const pt 1)
              have hnn : (0 : ℝ) ≤ (sched.batchSize ⟨t, hlt⟩ : ℝ) := Nat.cast_nonneg _
              nlinarith
            have hsecond : ((prefixCopies sched (T + 1) - prefixCopies sched (t + 1) : ℕ) : ℝ) *
                probExpect pt (fun y => probEvent π (fun ω => simNonadaptive sched T hT (t + 1) (next y) ω = none)) ≤
                probExpect pt (fun y => (next y).expectedCopies ρ) := by
              rw [← probExpect_smul]
              refine probExpect_mono pt fun y => ?_
              have hihy := (ih y).2.2
              simp only [ht1_le, hTlt, ↓reduceIte] at hihy
              exact hihy
            linarith
          · simp only [hTlt, ↓reduceIte, zero_mul]
            have hnn : 0 ≤ probExpect pt (fun y => (next y).expectedCopies ρ) :=
              probExpect_nonneg pt fun y => expectedCopies_nonneg (next y) ρ
            positivity
      · have hsim_none : ∀ ω, simNonadaptive sched T hT t
            (.step (sched.batchSize ⟨t, hlt⟩) (sched.batchLe ⟨t, hlt⟩)
              (sched.numOut ⟨t, hlt⟩) (sched.numOutPos ⟨t, hlt⟩) (sched.povm ⟨t, hlt⟩) next) ω = none := by
          intro ω; rw [simNonadaptive_step_eq]; simp only [ht, ↓reduceDIte]
        have hE0 : probEvent π
            (fun ω => optPred E (simNonadaptive sched T hT t
              (.step (sched.batchSize ⟨t, hlt⟩) (sched.batchLe ⟨t, hlt⟩)
                (sched.numOut ⟨t, hlt⟩) (sched.numOutPos ⟨t, hlt⟩) (sched.povm ⟨t, hlt⟩) next) ω)) = 0 := by
          simp [hsim_none, optPred, probEvent_eq_expect, probExpect_const]
        have hN1 : probEvent π
            (fun ω => simNonadaptive sched T hT t
              (.step (sched.batchSize ⟨t, hlt⟩) (sched.batchLe ⟨t, hlt⟩)
                (sched.numOut ⟨t, hlt⟩) (sched.numOutPos ⟨t, hlt⟩) (sched.povm ⟨t, hlt⟩) next) ω = none) = 1 := by
          simp [hsim_none, probEvent_eq_expect, probExpect_const]
        refine ⟨?_, ?_, ?_⟩
        · rw [hE0]; exact probEvent_nonneg _ _
        · rw [hE0, hN1, sub_zero]; exact probEvent_le_one _ _
        · rw [hN1, mul_one]
          by_cases ht_le : t ≤ T
          · have hteq : t = T := by omega
            subst hteq
            simp only [le_refl, hlt, ↓reduceIte]
            have hdiff : prefixCopies sched (t + 1) - prefixCopies sched t = sched.batchSize ⟨t, hlt⟩ := by
              rw [prefixCopies_succ sched hlt]; omega
            rw [hdiff, AdaptiveBatchProtocol.expectedCopies, AdaptiveBatchProtocol.expectedCopiesSupply_step]
            exact le_add_of_nonneg_right (probExpect_nonneg pt fun y => expectedCopies_nonneg (next y) ρ)
          · simp only [ht_le, ↓reduceIte]
            exact expectedCopies_nonneg _ ρ

/-- General adaptive-singles & nonadaptive-pairs lower bound on ANY `m ≥ 1` pairwise
    anticommuting Pauli strings `blockPauli m` on `⌈m/2⌉` qubits (`app_signs.tex` L103–133):
    for `0 < ε ≤ 1/4`, `0 < δ ≤ 1/3`, both adaptive singles (`B = 1`) and nonadaptive pairs
    (`B = 2`, `IsNonadaptive`) require `Ω(m ε⁻² paperLog (1 / δ))` expected copies. -/
theorem anticomm_singles_nonadaptive_pairs_lb (m : ℕ) (hm : 1 ≤ m) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) :
    let q := (m + 1) / 2
    let P : Fin m → PauliString q := blockPauli m
    -- (1) Adaptive singles (`B = 1`)
    (∀ prot : AdaptiveBatchProtocol (QubitVec q) (Fin m → ℝ) 1,
      (∀ ρ : MState (QubitVec q),
        1 - δ ≤ @protocolEventProb _ _ _ _ 1 prot ρ (pauliEstSuccess P ε ρ) (Classical.decPred _)) →
      ∃ ρ : MState (QubitVec q),
        (1 / (10 ^ 6 : ℝ)) * (m : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤ prot.expectedCopies ρ) ∧
    -- (2) Nonadaptive pairs (`B = 2`, `IsNonadaptive`)
    (∀ prot : AdaptiveBatchProtocol (QubitVec q) (Fin m → ℝ) 2,
      IsNonadaptive prot →
      (∀ ρ : MState (QubitVec q),
        1 - δ ≤ @protocolEventProb _ _ _ _ 2 prot ρ (pauliEstSuccess P ε ρ) (Classical.decPred _)) →
      ∃ ρ : MState (QubitVec q),
        (1 / (10 ^ 6 : ℝ)) * (m : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤ prot.expectedCopies ρ) := by
  intro q P
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_ge : (1 / 2 : ℝ) * paperLog (1 / δ) ≤ Real.log (1 / δ) :=
    half_paperLog_le_log (by rw [le_div_iff₀ hδ0]; linarith)
  have hε2_eq : 1 / ε ^ 2 = ε ^ (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast, one_div]
  constructor
  · -- (1) Adaptive singles (`B = 1`): compare `ρ₀ = uniform` (`u = 0`) against `ρi i = L⁻¹(I + 3ε P_i)` (`v = 3ε`).
    intro prot hsucc
    have hu : |(0 : ℝ)| ≤ 3 / 4 := by norm_num
    have hv : |3 * ε| ≤ 3 / 4 := by rw [abs_of_pos (by positivity)]; linarith
    let ρ₀ : MState (QubitVec q) := MState.uniform
    let ρi : Fin m → MState (QubitVec q) := fun i => singlePauliState m (3 * ε) hv i
    have hρ₀_eq : ∀ i, singlePauliState m 0 hu i = ρ₀ := fun i => singlePauliState_zero_eq_uniform m i
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    -- Averaged KL bound on the common reference `ρ₀` via `adaptive_kl_chain_rule_avg`.
    have havg_kl :
        probExpect (ProbDistribution.uniform : ProbDistribution (Fin m))
          (fun i => klDiv (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ₀))
            (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρi i)))) ≤
        (36 * ε ^ 2 / (m : ℝ)) * prot.expectedCopies ρ₀ := by
      apply AdaptiveBatchProtocol.adaptive_kl_chain_rule_avg
        (ProbDistribution.uniform : ProbDistribution (Fin m)) prot
        (AdaptiveBatchProtocol.iidSupply ρ₀)
        (fun i => AdaptiveBatchProtocol.iidSupply (ρi i))
        (36 * ε ^ 2 / (m : ℝ))
      · intro i k _ _ Λ
        exact absCont_measure_of_posDef Λ _ _ (npow_posDef (singlePauliState_posDef m (3 * ε) hv i) k)
      · intro k hk m_out Λ
        simp only [probExpect, ProbDistribution.uniform, ProbDistribution.funlike_apply,
          one_div, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum,
          AdaptiveBatchProtocol.iidSupply]
        have hstep := singlePauli_kl_sum_le (m := m) (K := k) (by omega) hu hv (Or.inl hk) Λ
        simp_rw [hρ₀_eq] at hstep
        have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) := by
          interval_cases k <;> norm_num
        have h36 : 4 * (k : ℝ) ^ 2 * (0 - 3 * ε) ^ 2 ≤ 36 * ε ^ 2 * (k : ℝ) := by
          have : (0 - 3 * ε) ^ 2 = 9 * ε ^ 2 := by ring
          rw [this]; nlinarith [sq_nonneg ε]
        calc (m : ℝ)⁻¹ * ∑ i : Fin m, _
            ≤ (m : ℝ)⁻¹ * (4 * (k : ℝ) ^ 2 * (0 - 3 * ε) ^ 2) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ ≤ (m : ℝ)⁻¹ * (36 * ε ^ 2 * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left h36 (by positivity)
          _ = (36 * ε ^ 2 / (m : ℝ)) * (k : ℝ) := by ring
    -- For each `i`, `E₀ := pauliEstSuccess P ε ρ₀` separates `ρ₀` (`≥ 1 - δ`) from `ρi i` (`≤ δ`).
    classical
    let E₀ : prot.Transcript → Prop := fun t => pauliEstSuccess P ε ρ₀ (AdaptiveBatchProtocol.transcriptOut t)
    have hper_lb : ∀ i : Fin m, (1 / 216 : ℝ) * Real.log (1 / δ) ≤
        klDiv (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ₀))
          (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρi i))) := by
      intro i
      have hac : AbsCont (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ₀))
          (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρi i))) :=
        AdaptiveBatchProtocol.transcriptLaw_absCont prot _ _
          (fun k _ _ Λ => absCont_measure_of_posDef Λ _ _ (npow_posDef (singlePauliState_posDef m (3 * ε) hv i) k))
      have hdpi := binary_dpi_kl hac E₀
      set a := probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ₀)) E₀
      set b := probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρi i))) E₀
      have ha_ge : 1 - δ ≤ a := (hsucc ρ₀).trans_eq (probEvent_congr _ fun _ => Iff.rfl)
      -- Disjointness of `E₀` and `E_i` gives `b ≤ δ`.
      have hdisj : ∀ t, ¬ (E₀ t ∧ pauliEstSuccess P ε (ρi i) (AdaptiveBatchProtocol.transcriptOut t)) := by
        intro t ⟨h0, hi⟩
        have h0i := h0 i
        have hii := hi i
        have hexp0 : ρ₀.exp_val (pauliHerm (P i)) = 0 := by
          rw [← hρ₀_eq i, singlePauliState_exp_val]; simp
        have hexpi : (ρi i).exp_val (pauliHerm (P i)) = 3 * ε := by
          dsimp only [ρi, P]; rw [singlePauliState_exp_val]; simp
        rw [hexp0] at h0i; rw [hexpi] at hii
        rw [abs_le] at h0i hii; linarith
      have hb_le : b ≤ δ := by
        have hsum : b + protocolEventProb prot (ρi i) (pauliEstSuccess P ε (ρi i)) ≤ 1 := by
          simp only [b, protocolEventProb, probEvent_eq_expect]
          rw [← probExpect_add]
          refine (probExpect_mono _ fun t => ?_).trans_eq (probExpect_const _ 1)
          by_cases h0 : E₀ t
          · have hni : ¬ pauliEstSuccess P ε (ρi i) (AdaptiveBatchProtocol.transcriptOut t) :=
              fun hi => hdisj t ⟨h0, hi⟩
            simp [h0, hni]
          · by_cases hi : pauliEstSuccess P ε (ρi i) (AdaptiveBatchProtocol.transcriptOut t) <;> simp [h0, hi]
        linarith [hsucc (ρi i)]
      have hb_pos : 0 < b := by
        apply lt_of_le_of_ne (probEvent_nonneg _ _)
        intro hb0
        have hq0 : ∀ t ∈ Finset.univ.filter E₀,
            (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρi i)) t : ℝ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => prob_nonneg _ _).mp hb0.symm
        have ha0 : a = 0 := Finset.sum_eq_zero fun t ht => hac t (hq0 t ht)
        linarith
      have hbin := binaryKL_ge_of_gap (a := a) (b := b) (probEvent_nonneg _ _) (probEvent_le_one _ _)
        hb_pos hb_le (by linarith) (by linarith)
      exact hbin.trans hdpi
    have havg_lb : (1 / 216 : ℝ) * Real.log (1 / δ) ≤
        probExpect (ProbDistribution.uniform : ProbDistribution (Fin m))
          (fun i => klDiv (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ₀))
            (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρi i)))) :=
      (probExpect_const _ _).symm.le.trans (probExpect_mono _ hper_lb)
    refine ⟨ρ₀, ?_⟩
    have hrate_pos : 0 < 36 * ε ^ 2 / (m : ℝ) := by positivity
    have hdiv := (div_le_iff₀' hrate_pos).mpr (havg_lb.trans havg_kl)
    have hrew : (1 / 216 : ℝ) * Real.log (1 / δ) / (36 * ε ^ 2 / (m : ℝ)) =
        (1 / (216 * 36 : ℝ)) * (m : ℝ) * ε ^ (-2 : ℤ) * Real.log (1 / δ) := by
      rw [← hε2_eq]; field_simp [hm_pos.ne', hε0.ne']
    rw [hrew] at hdiv
    have hp_pos : 0 < paperLog (1 / δ) := paperLog_pos _
    have hε2_pos : 0 < ε ^ (-2 : ℤ) := by rw [← hε2_eq]; positivity
    have hprod_ge : (1 / (2 * 216 * 36 : ℝ)) * (m : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤
        (1 / (216 * 36 : ℝ)) * (m : ℝ) * ε ^ (-2 : ℤ) * Real.log (1 / δ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_ge
        (show (0 : ℝ) ≤ (1 / (216 * 36 : ℝ)) * (m : ℝ) * ε ^ (-2 : ℤ) by positivity)
      linarith
    have hconst : (1 / (10 ^ 6 : ℝ)) ≤ 1 / (2 * 216 * 36 : ℝ) := by norm_num
    have hfac_nn : 0 ≤ (m : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) := by positivity
    nlinarith
  · -- (2) Nonadaptive pairs (`B = 2`, `IsNonadaptive prot`):
    -- compare `ρP i = L⁻¹(I + 2ε P_i)` against `ρM i = L⁻¹(I - 2ε P_i)` on truncated fixed schedule.
    intro prot ⟨sched, hna⟩ hsucc
    have hu : |2 * ε| ≤ 3 / 4 := by rw [abs_of_pos (by positivity)]; linarith
    have hv : |-(2 * ε)| ≤ 3 / 4 := by rw [abs_neg, abs_of_pos (by positivity)]; linarith
    have hv_half : |-(2 * ε)| ≤ 1 / 2 := by rw [abs_neg, abs_of_pos (by positivity)]; linarith
    let ρP : Fin m → MState (QubitVec q) := fun i => singlePauliState m (2 * ε) hu i
    let ρM : Fin m → MState (QubitVec q) := fun i => singlePauliState m (-(2 * ε)) hv i
    set N_target : ℝ := (1 / (10 ^ 6 : ℝ)) * (m : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ)
    have hε2_pos : 0 < ε ^ (-2 : ℤ) := by rw [← hε2_eq]; positivity
    have hp_pos : 0 < paperLog (1 / δ) := paperLog_pos _
    have hN_pos : 0 < N_target := by positivity
    by_contra hall
    push Not at hall
    -- Every state uses `< N_target` expected copies; truncate `sched` at copy budget `C = ⌊8 * N_target⌋₊`.
    let C : ℕ := Nat.floor (8 * N_target)
    let S : Finset ℕ := (Finset.range (sched.len + 1)).filter (fun t => prefixCopies sched t ≤ C)
    have h0S : 0 ∈ S := by simp [S, prefixCopies_zero]
    let T : ℕ := S.max' ⟨0, h0S⟩
    have hTS : T ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hT_le : T ≤ sched.len := by
      have := (Finset.mem_filter.mp hTS).1
      rw [Finset.mem_range] at this; omega
    have hT_copies : prefixCopies sched T ≤ C := (Finset.mem_filter.mp hTS).2
    have hT_max : T < sched.len → C < prefixCopies sched (T + 1) := by
      intro hlt
      by_contra hle
      push Not at hle
      have hmem : T + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
      have := Finset.le_max' S (T + 1) hmem
      omega
    -- Product distribution over the first `T` fixed-schedule steps.
    let π : MState (QubitVec q) →
        ProbDistribution (∀ j : Fin T, Fin (sched.numOut ⟨j.val, by omega⟩)) := fun ρ =>
      probProdPi (fun j : Fin T =>
        (sched.povm ⟨j.val, by omega⟩).measure (ρ ⊗ᴹ^ sched.batchSize ⟨j.val, by omega⟩))
    let sim := simNonadaptive sched T hT_le 0 prot
    -- Lower bound `klDiv (π (ρP i)) (π (ρM i)) ≥ (1 / 216) * Real.log (1 / δ)` for every `i : Fin m`.
    classical
    have hac_π : ∀ i : Fin m, AbsCont (π (ρP i)) (π (ρM i)) := by
      intro i ω h0
      rw [probProdPi_apply, Finset.prod_eq_zero_iff] at h0 ⊢
      rcases h0 with ⟨j, hj, hzero⟩
      refine ⟨j, hj, absCont_measure_of_posDef _ _ _
        (npow_posDef (singlePauliState_posDef m (-(2 * ε)) hv i) _) (ω j) hzero⟩
    have hper_lb : ∀ i : Fin m, (1 / 216 : ℝ) * Real.log (1 / δ) ≤ klDiv (π (ρP i)) (π (ρM i)) := by
      intro i
      let Ei : (Fin m → ℝ) → Prop := pauliEstSuccess P ε (ρP i)
      let Ai : (∀ j : Fin T, Fin (sched.numOut ⟨j.val, by omega⟩)) → Prop :=
        fun ω => optPred Ei (sim ω)
      have hdpi := binary_dpi_kl (hac_π i) Ai
      have hsbP := simNonadaptive_bounds sched T hT_le hna (ρP i) Ei
      have hsbM := simNonadaptive_bounds sched T hT_le hna (ρM i) Ei
      -- Show `probEvent (π (ρP i)) (sim = none) ≤ 1 / 8`.
      have hnone_le : probEvent (π (ρP i)) (fun ω => sim ω = none) ≤ 1 / 8 := by
        by_cases hTlt : T < sched.len
        · have hbd := hsbP.2.2
          simp only [Nat.zero_le, hTlt, prefixCopies_zero, Nat.sub_zero, ↓reduceIte] at hbd
          have hC1 : 8 * N_target < (prefixCopies sched (T + 1) : ℝ) := by
            have h1 : 8 * N_target < (C : ℝ) + 1 := Nat.lt_floor_add_one (8 * N_target)
            have h2 : (C : ℝ) + 1 ≤ (prefixCopies sched (T + 1) : ℝ) := by
              exact_mod_cast hT_max hTlt
            linarith
          have hN_lt : prot.expectedCopies (ρP i) < N_target := hall (ρP i)
          have hnn : 0 ≤ probEvent (π (ρP i)) (fun ω => sim ω = none) := probEvent_nonneg _ _
          nlinarith
        · have hT_eq : T = sched.len := by omega
          have hnever : ∀ {t₀ : ℕ} {pr : AdaptiveBatchProtocol (QubitVec q) (Fin m → ℝ) 2}
              (_ : IsNonadaptiveFrom sched t₀ pr) (ω : ∀ j : Fin T, Fin (sched.numOut ⟨j.val, by omega⟩)),
              simNonadaptive sched T hT_le t₀ pr ω ≠ none := by
            intro t₀ pr hpr ω
            induction hpr with
            | halt _ _ => simp [simNonadaptive]
            | step t hlt next _ ih =>
                have ht : t < T := by omega
                rw [simNonadaptive_step_eq]
                simp only [ht, ↓reduceDIte]
                exact ih (ω ⟨t, ht⟩)
          have h0 : probEvent (π (ρP i)) (fun ω => sim ω = none) = 0 := by
            rw [probEvent_eq_expect]
            have hfun : (fun ω => if sim ω = none then (1 : ℝ) else 0) = fun _ => 0 := by
              funext ω; simp [sim, hnever hna ω]
            rw [hfun, probExpect_const]
          linarith
      -- Lower bound on `a = probEvent (π (ρP i)) Ai ≥ 1 - δ - 1 / 8`.
      have ha_ge : 1 - δ - 1 / 8 ≤ probEvent (π (ρP i)) Ai := by
        have h1 : 1 - δ ≤ protocolEventProb prot (ρP i) Ei :=
          (hsucc (ρP i)).trans_eq (probEvent_congr _ fun _ => Iff.rfl)
        have h2 : protocolEventProb prot (ρP i) Ei - probEvent (π (ρP i)) Ai ≤
            probEvent (π (ρP i)) (fun ω => sim ω = none) :=
          (sub_le_sub_left (probEvent_congr _ fun _ => Iff.rfl).le _).trans hsbP.2.1
        linarith
      -- Upper bound on `b = probEvent (π (ρM i)) Ai ≤ δ`.
      have hb_le : probEvent (π (ρM i)) Ai ≤ δ := by
        have hdisj : ∀ o, ¬ (Ei o ∧ pauliEstSuccess P ε (ρM i) o) := by
          intro o ⟨h1, h2⟩
          have h1i := h1 i
          have h2i := h2 i
          have hexpP : (ρP i).exp_val (pauliHerm (P i)) = 2 * ε := by
            dsimp only [ρP, P]; rw [singlePauliState_exp_val]; simp
          have hexpM : (ρM i).exp_val (pauliHerm (P i)) = -(2 * ε) := by
            dsimp only [ρM, P]; rw [singlePauliState_exp_val]; simp
          rw [hexpP] at h1i; rw [hexpM] at h2i
          rw [abs_le] at h1i h2i; linarith
        have hsum : protocolEventProb prot (ρM i) Ei +
            @protocolEventProb _ _ _ _ 2 prot (ρM i) (pauliEstSuccess P ε (ρM i)) (Classical.decPred _) ≤ 1 := by
          simp only [protocolEventProb, probEvent_eq_expect]
          rw [← probExpect_add]
          refine (probExpect_mono _ fun t => ?_).trans_eq (probExpect_const _ 1)
          by_cases h1 : Ei (AdaptiveBatchProtocol.transcriptOut t)
          · have h2 : ¬ pauliEstSuccess P ε (ρM i) (AdaptiveBatchProtocol.transcriptOut t) :=
              fun hc => hdisj _ ⟨h1, hc⟩
            simp [h1, h2]
          · by_cases h2 : pauliEstSuccess P ε (ρM i) (AdaptiveBatchProtocol.transcriptOut t) <;> simp [h1, h2]
        have hleM : probEvent (π (ρM i)) Ai ≤ protocolEventProb prot (ρM i) Ei :=
          (probEvent_congr _ fun _ => Iff.rfl).le.trans hsbM.1
        linarith [hleM, hsucc (ρM i)]
      have hb_pos : 0 < probEvent (π (ρM i)) Ai := by
        apply lt_of_le_of_ne (probEvent_nonneg _ _)
        intro hb0
        have hq0 : ∀ ω ∈ Finset.univ.filter Ai, (π (ρM i) ω : ℝ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => prob_nonneg _ _).mp hb0.symm
        have ha0 : probEvent (π (ρP i)) Ai = 0 := Finset.sum_eq_zero fun ω hω => hac_π i ω (hq0 ω hω)
        linarith
      have hbin := binaryKL_ge_of_gap (a := probEvent (π (ρP i)) Ai) (b := probEvent (π (ρM i)) Ai)
        (probEvent_nonneg _ _) (probEvent_le_one _ _) hb_pos hb_le (by linarith) (by linarith)
      exact hbin.trans hdpi
    -- Upper bound `∑ i, klDiv (π (ρP i)) (π (ρM i)) ≤ 1024 * ε^2 * N_target` via `kl_prodPi` + `singlePauli_kl_sum_le`.
    have hsum_kl : ∑ i : Fin m, klDiv (π (ρP i)) (π (ρM i)) ≤ 1024 * ε ^ 2 * N_target := by
      have hprod : ∀ i : Fin m, klDiv (π (ρP i)) (π (ρM i)) =
          ∑ j : Fin T, klDiv
            ((sched.povm ⟨j.val, by omega⟩).measure (ρP i ⊗ᴹ^ sched.batchSize ⟨j.val, by omega⟩))
            ((sched.povm ⟨j.val, by omega⟩).measure (ρM i ⊗ᴹ^ sched.batchSize ⟨j.val, by omega⟩)) := by
        intro i
        exact kl_prodPi _ _ fun j =>
          absCont_measure_of_posDef _ _ _ (npow_posDef (singlePauliState_posDef m (-(2 * ε)) hv i) _)
      simp_rw [hprod]
      rw [Finset.sum_comm]
      have hper_step : ∀ j : Fin T,
          ∑ i : Fin m, klDiv
            ((sched.povm ⟨j.val, by omega⟩).measure (ρP i ⊗ᴹ^ sched.batchSize ⟨j.val, by omega⟩))
            ((sched.povm ⟨j.val, by omega⟩).measure (ρM i ⊗ᴹ^ sched.batchSize ⟨j.val, by omega⟩)) ≤
          128 * ε ^ 2 * (sched.batchSize ⟨j.val, by omega⟩ : ℝ) := by
        intro j
        set k := sched.batchSize ⟨j.val, by omega⟩
        have hk2 : k ≤ 2 := sched.batchLe ⟨j.val, by omega⟩
        have hstep := singlePauli_kl_sum_le (m := m) (K := k) hk2 hu hv
          (Or.inr ⟨hv_half, by ring⟩) (sched.povm ⟨j.val, by omega⟩)
        have hksq : (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) := by
          have hk2r : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
          have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith
        have h4 : 4 * (k : ℝ) ^ 2 * (2 * ε - -(2 * ε)) ^ 2 ≤ 128 * ε ^ 2 * (k : ℝ) := by
          have : (2 * ε - -(2 * ε)) ^ 2 = 16 * ε ^ 2 := by ring
          rw [this]; nlinarith [sq_nonneg ε]
        exact hstep.trans h4
      have hsum_k : ∑ j : Fin T, (sched.batchSize ⟨j.val, by omega⟩ : ℝ) = (prefixCopies sched T : ℝ) := by
        unfold prefixCopies
        rw [Nat.cast_sum]
        refine Finset.sum_bij_ne_zero (fun j _ _ => (⟨j.val, by omega⟩ : Fin sched.len)) ?_ ?_ ?_ ?_
        · intro j _ _; exact Finset.mem_univ _
        · intro j₁ _ _ j₂ _ _ h; exact Fin.ext (congrArg (Fin.val (n := sched.len)) h)
        · intro i _ hi
          by_cases hlt : i.val < T
          · exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, by simpa [hlt] using hi, rfl⟩
          · simp [hlt] at hi
        · intro j _ _; simp [j.isLt]
      have hC_le : (C : ℝ) ≤ 8 * N_target := Nat.floor_le (by positivity)
      calc ∑ j : Fin T, ∑ i : Fin m, _
          ≤ ∑ j : Fin T, (128 * ε ^ 2 * (sched.batchSize ⟨j.val, by omega⟩ : ℝ)) :=
            Finset.sum_le_sum fun j _ => hper_step j
        _ = 128 * ε ^ 2 * ∑ j : Fin T, (sched.batchSize ⟨j.val, by omega⟩ : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ = 128 * ε ^ 2 * (prefixCopies sched T : ℝ) := by rw [hsum_k]
        _ ≤ 128 * ε ^ 2 * (C : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hT_copies) (by positivity)
        _ ≤ 128 * ε ^ 2 * (8 * N_target) := mul_le_mul_of_nonneg_left hC_le (by positivity)
        _ = 1024 * ε ^ 2 * N_target := by ring
    -- Contradiction: `m * (1 / 432) * paperLog(1/δ) ≤ (1024 / 10^6) * m * paperLog(1/δ)`.
    have hsum_lb : (m : ℝ) * ((1 / 216 : ℝ) * Real.log (1 / δ)) ≤
        ∑ i : Fin m, klDiv (π (ρP i)) (π (ρM i)) := by
      calc (m : ℝ) * ((1 / 216 : ℝ) * Real.log (1 / δ))
          = ∑ _i : Fin m, ((1 / 216 : ℝ) * Real.log (1 / δ)) := by simp
        _ ≤ ∑ i : Fin m, klDiv (π (ρP i)) (π (ρM i)) := Finset.sum_le_sum fun i _ => hper_lb i
    have h1 : (1 / 432 : ℝ) * (m : ℝ) * paperLog (1 / δ) ≤
        (m : ℝ) * ((1 / 216 : ℝ) * Real.log (1 / δ)) := by
      have := mul_le_mul_of_nonneg_left hlog_ge (show (0 : ℝ) ≤ (m : ℝ) * (1 / 216 : ℝ) by positivity)
      linarith
    have h2 : 1024 * ε ^ 2 * N_target = (1024 / (10 ^ 6 : ℝ)) * (m : ℝ) * paperLog (1 / δ) := by
      dsimp only [N_target]; rw [← hε2_eq]; field_simp [hε0.ne']
    have hmp : 0 < (m : ℝ) * paperLog (1 / δ) := mul_pos hm_pos hp_pos
    nlinarith

/-- **Fixed-List Adaptive Singles & Nonadaptive Pairs Lower Bound (`app_signs.tex` L103–133):**
    For `n ≥ 1`, `0 < ε ≤ 1/4`, `0 < δ ≤ 1/3`, on the fixed list of `2n` pairwise anticommuting
    Majorana Pauli strings on `n` qubits, BOTH adaptive single-copy protocols (`B = 1`) and
    nonadaptive pair protocols (`B = 2`, `IsNonadaptive`) require
    `Ω(n ε⁻² paperLog (1 / δ))` expected copies. -/
theorem fixed_list_singles_nonadaptive_pairs_lb (n : ℕ) (hn : 1 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) :
    let P : Fin (2 * n) → PauliString n := majoranaPauli n
    (∀ i j : Fin (2 * n), i ≠ j → pauliSymplectic (P i) (P j) = 1) ∧
    (∀ prot : AdaptiveBatchProtocol (QubitVec n) (Fin (2 * n) → ℝ) 1,
      (∀ ρ : MState (QubitVec n),
        1 - δ ≤ @protocolEventProb _ _ _ _ 1 prot ρ (pauliEstSuccess P ε ρ) (Classical.decPred _)) →
      ∃ ρ : MState (QubitVec n),
        (1 / (10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤ prot.expectedCopies ρ) ∧
    (∀ prot : AdaptiveBatchProtocol (QubitVec n) (Fin (2 * n) → ℝ) 2,
      IsNonadaptive prot →
      (∀ ρ : MState (QubitVec n),
        1 - δ ≤ @protocolEventProb _ _ _ _ 2 prot ρ (pauliEstSuccess P ε ρ) (Classical.decPred _)) →
      ∃ ρ : MState (QubitVec n),
        (1 / (10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤ prot.expectedCopies ρ) := by
  intro P
  have hdiv : (2 * n + 1) / 2 = n := by omega
  obtain ⟨h1, h2⟩ := anticomm_singles_nonadaptive_pairs_lb (2 * n) (by omega) hε0 hε1 hδ0 hδ1
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  have hε2_pos : 0 < ε ^ (-2 : ℤ) := by rw [_root_.zpow_neg, zpow_two]; positivity
  have hp_pos : 0 < paperLog (1 / δ) := paperLog_pos _
  refine ⟨fun i j hij => majoranaPauli_symplectic_of_ne hij, ?_, ?_⟩
  · intro prot hsucc
    let eQ : QubitVec ((2 * n + 1) / 2) ≃ QubitVec n :=
      Equiv.arrowCongr (finCongr hdiv) (Equiv.refl Qubit)
    let prot' := protocolReindex prot eQ
    have hsucc' : ∀ ρ : MState (QubitVec ((2 * n + 1) / 2)),
        1 - δ ≤ @protocolEventProb _ _ _ _ 1 prot' ρ (pauliEstSuccess (blockPauli (2 * n)) ε ρ) (Classical.decPred _) := by
      intro ρ
      have hre := (@protocolReindex_event_and_copies _ _ _ _ _ _ _ 1 prot eQ ρ
        (pauliEstSuccess P ε (ρ.relabel eQ.symm)) (Classical.decPred _)).1
      have hpred : pauliEstSuccess (blockPauli (2 * n)) ε ρ = pauliEstSuccess P ε (ρ.relabel eQ.symm) := by
        funext v; apply propext
        have hexp : ∀ i : Fin (2 * n),
            ρ.exp_val (pauliHerm (blockPauli (2 * n) i)) =
              (ρ.relabel eQ.symm).exp_val (pauliHerm (P i)) := by
          intro i
          change Complex.re (ρ.m * pauliMat (blockPauli (2 * n) i)).trace =
            Complex.re ((ρ.relabel eQ.symm).m * pauliMat (P i)).trace
          congr 1
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.relabel_m,
            Matrix.submatrix_apply]
          rw [← Equiv.sum_comp eQ]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Equiv.sum_comp eQ]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Equiv.symm_apply_apply]
          congr 1
          simp only [pauliMat_apply]
          rw [← Equiv.prod_comp (finCongr hdiv)]
          refine Finset.prod_congr rfl fun r _ => ?_
          have hP : P i (finCongr hdiv r) = blockPauli (2 * n) i r := by
            simp [P, blockPauli, majoranaPauli]
          have hx : eQ y (finCongr hdiv r) = y r := by simp [eQ]
          have hy : eQ x (finCongr hdiv r) = x r := by simp [eQ]
          rw [hP, hx, hy]
        simp_rw [pauliEstSuccess, hexp]
      have heq_ev : @protocolEventProb _ _ _ _ 1 prot' ρ (pauliEstSuccess (blockPauli (2 * n)) ε ρ) (Classical.decPred _) =
          @protocolEventProb _ _ _ _ 1 prot' ρ (pauliEstSuccess P ε (ρ.relabel eQ.symm)) (Classical.decPred _) := by
        unfold protocolEventProb
        exact @probEvent_congr _ _ _ _ _ (Classical.decPred _) (Classical.decPred _)
          fun t => (congrFun hpred (AdaptiveBatchProtocol.transcriptOut t)).to_iff
      rw [heq_ev, hre]
      exact hsucc (ρ.relabel eQ.symm)
    obtain ⟨ρ, hρ⟩ := h1 prot' hsucc'
    refine ⟨ρ.relabel eQ.symm, ?_⟩
    rw [← (protocolReindex_event_and_copies prot eQ ρ (fun _ => True)).2]
    rw [hcast] at hρ
    have hnn : 0 ≤ (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) := by positivity
    linarith
  · intro prot hna hsucc
    let eQ : QubitVec ((2 * n + 1) / 2) ≃ QubitVec n :=
      Equiv.arrowCongr (finCongr hdiv) (Equiv.refl Qubit)
    let prot' := protocolReindex prot eQ
    have hna' : IsNonadaptive prot' := isNonadaptive_reindex hna eQ
    have hsucc' : ∀ ρ : MState (QubitVec ((2 * n + 1) / 2)),
        1 - δ ≤ @protocolEventProb _ _ _ _ 2 prot' ρ (pauliEstSuccess (blockPauli (2 * n)) ε ρ) (Classical.decPred _) := by
      intro ρ
      have hre := (@protocolReindex_event_and_copies _ _ _ _ _ _ _ 2 prot eQ ρ
        (pauliEstSuccess P ε (ρ.relabel eQ.symm)) (Classical.decPred _)).1
      have hpred : pauliEstSuccess (blockPauli (2 * n)) ε ρ = pauliEstSuccess P ε (ρ.relabel eQ.symm) := by
        funext v; apply propext
        have hexp : ∀ i : Fin (2 * n),
            ρ.exp_val (pauliHerm (blockPauli (2 * n) i)) =
              (ρ.relabel eQ.symm).exp_val (pauliHerm (P i)) := by
          intro i
          change Complex.re (ρ.m * pauliMat (blockPauli (2 * n) i)).trace =
            Complex.re ((ρ.relabel eQ.symm).m * pauliMat (P i)).trace
          congr 1
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.relabel_m,
            Matrix.submatrix_apply]
          rw [← Equiv.sum_comp eQ]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Equiv.sum_comp eQ]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Equiv.symm_apply_apply]
          congr 1
          simp only [pauliMat_apply]
          rw [← Equiv.prod_comp (finCongr hdiv)]
          refine Finset.prod_congr rfl fun r _ => ?_
          have hP : P i (finCongr hdiv r) = blockPauli (2 * n) i r := by
            simp [P, blockPauli, majoranaPauli]
          have hx : eQ y (finCongr hdiv r) = y r := by simp [eQ]
          have hy : eQ x (finCongr hdiv r) = x r := by simp [eQ]
          rw [hP, hx, hy]
        simp_rw [pauliEstSuccess, hexp]
      have heq_ev : @protocolEventProb _ _ _ _ 2 prot' ρ (pauliEstSuccess (blockPauli (2 * n)) ε ρ) (Classical.decPred _) =
          @protocolEventProb _ _ _ _ 2 prot' ρ (pauliEstSuccess P ε (ρ.relabel eQ.symm)) (Classical.decPred _) := by
        unfold protocolEventProb
        exact @probEvent_congr _ _ _ _ _ (Classical.decPred _) (Classical.decPred _)
          fun t => (congrFun hpred (AdaptiveBatchProtocol.transcriptOut t)).to_iff
      rw [heq_ev, hre]
      exact hsucc (ρ.relabel eQ.symm)
    obtain ⟨ρ, hρ⟩ := h2 prot' hna' hsucc'
    refine ⟨ρ.relabel eQ.symm, ?_⟩
    rw [← (protocolReindex_event_and_copies prot eQ ρ (fun _ => True)).2]
    rw [hcast] at hρ
    have hnn : 0 ≤ (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) := by positivity
    linarith

end SinglesAndNonadaptivePairsLB

/-! ## Section 7: One Explicit List with All Three Bounds (`app_signs.tex` L134–165) -/

section SingleListThreeBounds

/-- Block-and-column embedded Pauli string `P_{r₀} ⊗ D_col` on `(∑ r, qs r) + nCol` qubits. -/
def embedBlockColPauli {R : ℕ} (qs : Fin R → ℕ) (nCol : ℕ)
    (r₀ : Fin R) (P_local : PauliString (qs r₀)) (D_col : PauliString nCol) :
    PauliString ((∑ r : Fin R, qs r) + nCol) :=
  fun idx =>
    match finSumFinEquiv.symm idx with
    | Sum.inl k =>
        let p := finSumEquiv qs k
        if h : p.1 = r₀ then P_local (h ▸ p.2) else .I
    | Sum.inr c => D_col c

lemma embedBlockColPauli_id_col {R : ℕ} (qs : Fin R → ℕ) (nCol : ℕ)
    (r₀ : Fin R) (P_local : PauliString (qs r₀)) :
    embedBlockColPauli qs nCol r₀ P_local (diagPauliOfNat nCol 0) =
      embedBlockPauli qs nCol r₀ P_local := by
  funext idx
  unfold embedBlockColPauli embedBlockPauli
  cases finSumFinEquiv.symm idx <;> simp [diagPauliOfNat]

/-- Any choice of column diagonal Paulis on distinct rows of the same block `r₀` anticommutes. -/
lemma embedBlockColPauli_anticomm {R : ℕ} (ms : Fin R → ℕ) (nCol : ℕ)
    (r₀ : Fin R) {j₁ j₂ : Fin (ms r₀)} (hne : j₁ ≠ j₂) (a₁ a₂ : ℕ) :
    pauliSymplectic
      (embedBlockColPauli (fun r => (ms r + 1) / 2) nCol r₀ (blockPauli (ms r₀) j₁) (diagPauliOfNat nCol a₁))
      (embedBlockColPauli (fun r => (ms r + 1) / 2) nCol r₀ (blockPauli (ms r₀) j₂) (diagPauliOfNat nCol a₂)) = 1 := by
  let qs : Fin R → ℕ := fun r => (ms r + 1) / 2
  unfold pauliSymplectic
  let eIdx : ((Σ r : Fin R, Fin (qs r)) ⊕ Fin nCol) ≃ Fin ((∑ r : Fin R, qs r) + nCol) :=
    (Equiv.sumCongr (finSumEquiv qs).symm (Equiv.refl _)).trans finSumFinEquiv
  rw [← Equiv.sum_comp eIdx, Fintype.sum_sum_type, Fintype.sum_sigma]
  have hcol0 : ∑ c : Fin nCol,
      pauli1Symplectic
        (embedBlockColPauli qs nCol r₀ (blockPauli (ms r₀) j₁) (diagPauliOfNat nCol a₁) (eIdx (Sum.inr c)))
        (embedBlockColPauli qs nCol r₀ (blockPauli (ms r₀) j₂) (diagPauliOfNat nCol a₂) (eIdx (Sum.inr c))) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [eIdx, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
      embedBlockColPauli, Equiv.symm_apply_apply, diagPauliOfNat]
    split_ifs <;> decide
  rw [hcol0, add_zero, Finset.sum_eq_single r₀]
  · have hblk : ∀ k : Fin (qs r₀),
        pauli1Symplectic
          (embedBlockColPauli qs nCol r₀ (blockPauli (ms r₀) j₁) (diagPauliOfNat nCol a₁)
            (eIdx (Sum.inl ⟨r₀, k⟩)))
          (embedBlockColPauli qs nCol r₀ (blockPauli (ms r₀) j₂) (diagPauliOfNat nCol a₂)
            (eIdx (Sum.inl ⟨r₀, k⟩))) =
        pauli1Symplectic (blockPauli (ms r₀) j₁ k) (blockPauli (ms r₀) j₂ k) := by
      intro k
      unfold embedBlockColPauli
      simp only [eIdx, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply]
      rw [(finSumEquiv qs).apply_symm_apply]
      dsimp only
      simp only [↓reduceDIte]
    exact (Finset.sum_congr rfl fun k _ => hblk k).trans (blockPauli_anticomm hne)
  · intro r _ hrr₀
    refine Finset.sum_eq_zero fun k _ => ?_
    unfold embedBlockColPauli
    simp only [eIdx, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply]
    rw [(finSumEquiv qs).apply_symm_apply]
    dsimp only
    simp only [hrr₀, ↓reduceDIte]; decide
  · simp

/-- Block uncertainty (`app_signs.tex` L140–144): for every state `ρ`, block `r₀`, and column
    assignment `colChoice : Fin (ms r₀) → Fin n`, the sum of squared expectations across the block is `≤ 1`. -/
lemma grid_block_uncertainty {R n : ℕ} (ms : Fin R → ℕ) (nCol : ℕ)
    (r₀ : Fin R) (colChoice : Fin (ms r₀) → Fin n)
    (ρ : MState (QubitVec ((∑ r : Fin R, (ms r + 1) / 2) + nCol))) :
    ∑ j : Fin (ms r₀),
      (ρ.exp_val (pauliHerm (embedBlockColPauli (fun r => (ms r + 1) / 2) nCol r₀
        (blockPauli (ms r₀) j) (diagPauliOfNat nCol (colChoice j).val)))) ^ 2 ≤ 1 := by
  exact (pauli_anticomm_uncertainty
    (fun j => embedBlockColPauli (fun r => (ms r + 1) / 2) nCol r₀
      (blockPauli (ms r₀) j) (diagPauliOfNat nCol (colChoice j).val))
    (fun _ _ hne => embedBlockColPauli_anticomm ms nCol r₀ hne _ _)).2 ρ

/-- Parallel single-copy POVM measuring one chosen row Pauli `sel r` per block `r : Fin R`
    simultaneously with the computational basis on all `nCol` column qubits. -/
def povmBlockCol {R : ℕ} (ms : Fin R → ℕ) (nCol : ℕ)
    (sel : ∀ r : Fin R, Fin (ms r)) :
    POVM ((Fin R → Fin 2) × QubitVec nCol) (QubitVec ((∑ r : Fin R, (ms r + 1) / 2) + nCol)) :=
  let qs : Fin R → ℕ := fun r => (ms r + 1) / 2
  let rawPOVM : POVM ((Fin R → Fin 2) × QubitVec nCol)
      ((∀ r : Fin R, QubitVec (qs r)) × QubitVec nCol) :=
    { mats := fun ⟨b, x⟩ =>
        let Mblk : Matrix (∀ r : Fin R, QubitVec (qs r)) (∀ r : Fin R, QubitVec (qs r)) ℂ :=
          Matrix.piProd (fun r => ((pauliPOVM (blockPauli (ms r) (sel r))).mats (b r)).mat)
        let Mcol : Matrix (QubitVec nCol) (QubitVec nCol) ℂ :=
          ((compBasisPOVM (QubitVec nCol)).mats x).mat
        have hpsd : (Mblk ⊗ₖ Mcol).PosSemidef :=
          (Matrix.PosSemidef.piProd fun r =>
            HermitianMat.zero_le_iff.mp ((pauliPOVM (blockPauli (ms r) (sel r))).nonneg (b r))).kronecker
          (HermitianMat.zero_le_iff.mp ((compBasisPOVM (QubitVec nCol)).nonneg x))
        mkHerm (Mblk ⊗ₖ Mcol) hpsd.isHermitian
      nonneg := fun ⟨b, x⟩ => HermitianMat.zero_le_iff.mpr <|
        (Matrix.PosSemidef.piProd fun r =>
          HermitianMat.zero_le_iff.mp ((pauliPOVM (blockPauli (ms r) (sel r))).nonneg (b r))).kronecker
        (HermitianMat.zero_le_iff.mp ((compBasisPOVM (QubitVec nCol)).nonneg x))
      normalized := by
        apply HermitianMat.ext
        rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
        ext ⟨uB, uC⟩ ⟨vB, vC⟩
        simp only [Matrix.sum_apply, Fintype.sum_prod_type]
        change ∑ b : Fin R → Fin 2, ∑ x : QubitVec nCol,
            (∏ r : Fin R, ((pauliPOVM (blockPauli (ms r) (sel r))).mats (b r)).mat (uB r) (vB r)) *
            ((compBasisPOVM (QubitVec nCol)).mats x).mat uC vC =
          (1 : Matrix _ _ ℂ) (uB, uC) (vB, vC)
        simp_rw [← Finset.mul_sum]
        have hcol1 : ∑ x : QubitVec nCol, ((compBasisPOVM (QubitVec nCol)).mats x).mat uC vC =
            (1 : Matrix (QubitVec nCol) (QubitVec nCol) ℂ) uC vC := by
          have h := (compBasisPOVM (QubitVec nCol)).normalized
          rw [HermitianMat.ext_iff, HermitianMat.mat_finset_sum, HermitianMat.mat_one] at h
          simpa [Matrix.sum_apply] using congrFun₂ h uC vC
        rw [hcol1, ← Finset.sum_mul]
        rw [← Fintype.prod_sum (fun r c => ((pauliPOVM (blockPauli (ms r) (sel r))).mats c).mat (uB r) (vB r))]
        have hblk1 : ∀ r : Fin R,
            ∑ c : Fin 2, ((pauliPOVM (blockPauli (ms r) (sel r))).mats c).mat (uB r) (vB r) =
              (1 : Matrix (QubitVec (qs r)) (QubitVec (qs r)) ℂ) (uB r) (vB r) := by
          intro r
          have h := (pauliPOVM (blockPauli (ms r) (sel r))).normalized
          rw [HermitianMat.ext_iff, HermitianMat.mat_finset_sum, HermitianMat.mat_one] at h
          simpa [Matrix.sum_apply] using congrFun₂ h (uB r) (vB r)
        simp_rw [hblk1]
        have hpi1 := congrFun₂ (piProd_one (ι := Fin R) (d := fun r => QubitVec (qs r))) uB vB
        change (Matrix.piProd (fun r : Fin R => (1 : Matrix (QubitVec (qs r)) (QubitVec (qs r)) ℂ)) uB vB) * _ = _
        rw [hpi1]
        simp only [Matrix.one_apply, Prod.mk.injEq]
        by_cases hB : uB = vB <;> by_cases hC : uC = vC <;> simp [hB, hC] }
  povmReindex rawPOVM (multiBlockQubitEquiv qs nCol)

/-- `±1`-valued parallel readout payoff for block `r₀` and column `a` on outcome `(b, x)`. -/
def parPayoff {R : ℕ} (nCol : ℕ) (r₀ : Fin R) (a : ℕ) (bx : (Fin R → Fin 2) × QubitVec nCol) : ℝ :=
  (if bx.1 r₀ = 0 then (1 : ℝ) else -1) * diagPauliChar nCol a bx.2

lemma parPayoff_bounds {R : ℕ} (nCol : ℕ) (r₀ : Fin R) (a : ℕ)
    (bx : (Fin R → Fin 2) × QubitVec nCol) :
    -1 ≤ parPayoff nCol r₀ a bx ∧ parPayoff nCol r₀ a bx ≤ 1 := by
  have hsq : (parPayoff nCol r₀ a bx) ^ 2 = 1 := by
    unfold parPayoff
    rw [mul_pow, diagPauliChar_sq, mul_one]
    split_ifs <;> norm_num
  constructor <;> nlinarith

/-- Exact simultaneous readout expectation identity: one shot of `povmBlockCol` is an unbiased
    `±1` estimator of `Tr(ρ (P_{r₀, sel r₀} ⊗ D_a))` for ALL blocks `r₀` and ALL columns `a` at once! -/
theorem povmBlockCol_expect {R : ℕ} (ms : Fin R → ℕ) (nCol : ℕ)
    (sel : ∀ r : Fin R, Fin (ms r)) (r₀ : Fin R) (a : ℕ)
    (ρ : MState (QubitVec ((∑ r : Fin R, (ms r + 1) / 2) + nCol))) :
    probExpect ((povmBlockCol ms nCol sel).measure ρ) (parPayoff nCol r₀ a) =
      ρ.exp_val (pauliHerm (embedBlockColPauli (fun r => (ms r + 1) / 2) nCol r₀
        (blockPauli (ms r₀) (sel r₀)) (diagPauliOfNat nCol a))) := by
  let qs : Fin R → ℕ := fun r => (ms r + 1) / 2
  let Q := embedBlockColPauli qs nCol r₀ (blockPauli (ms r₀) (sel r₀)) (diagPauliOfNat nCol a)
  let e := multiBlockQubitEquiv qs nCol
  -- First show `∑ bx, parPayoff bx • (povmBlockCol.mats bx).mat = pauliMat Q`.
  have hsum_op :
      ∑ bx : (Fin R → Fin 2) × QubitVec nCol,
        (parPayoff nCol r₀ a bx : ℂ) • ((povmBlockCol ms nCol sel).mats bx).mat = pauliMat Q := by
    ext u v
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    set p := e u
    set q := e v
    change ∑ b : Fin R → Fin 2, ∑ x : QubitVec nCol,
        (((if b r₀ = 0 then (1 : ℝ) else -1) * diagPauliChar nCol a x : ℝ) : ℂ) *
          ((∏ r : Fin R, ((pauliPOVM (blockPauli (ms r) (sel r))).mats (b r)).mat (p.1 r) (q.1 r)) *
            ((compBasisPOVM (QubitVec nCol)).mats x).mat p.2 q.2) = pauliMat Q u v
    -- Separate the `b` sum and the `x` sum.
    have hsep : ∀ (b : Fin R → Fin 2) (x : QubitVec nCol),
        (((if b r₀ = 0 then (1 : ℝ) else -1) * diagPauliChar nCol a x : ℝ) : ℂ) *
          ((∏ r : Fin R, ((pauliPOVM (blockPauli (ms r) (sel r))).mats (b r)).mat (p.1 r) (q.1 r)) *
            ((compBasisPOVM (QubitVec nCol)).mats x).mat p.2 q.2) =
        ((((if b r₀ = 0 then (1 : ℝ) else -1) : ℝ) : ℂ) *
          ∏ r : Fin R, ((pauliPOVM (blockPauli (ms r) (sel r))).mats (b r)).mat (p.1 r) (q.1 r)) *
        ((diagPauliChar nCol a x : ℂ) * ((compBasisPOVM (QubitVec nCol)).mats x).mat p.2 q.2) := by
      intro b x; push_cast; ring
    simp_rw [hsep, ← Finset.mul_sum, ← Finset.sum_mul]
    -- Evaluate the `x` sum: `pauliMat (diagPauliOfNat nCol a) p.2 q.2`.
    have hcol : ∑ x : QubitVec nCol,
        (diagPauliChar nCol a x : ℂ) * ((compBasisPOVM (QubitVec nCol)).mats x).mat p.2 q.2 =
        pauliMat (diagPauliOfNat nCol a) p.2 q.2 := by
      rw [pauliMat_diagPauliOfNat]
      by_cases hpc : p.2 = q.2
      · rw [hpc, ite_eq_left_iff.mpr fun h => (h rfl).elim]
        rw [Finset.sum_eq_single q.2]
        · simp [compBasisPOVM, mkHerm, Matrix.single]
        · intro x _ hxq; simp [compBasisPOVM, mkHerm, Matrix.single, hxq]
        · simp
      · rw [ite_eq_right_iff.mpr fun h => (hpc h).elim]
        refine Finset.sum_eq_zero fun x _ => ?_
        change (diagPauliChar nCol a x : ℂ) * Matrix.single x x (1 : ℂ) p.2 q.2 = 0
        simp only [Matrix.single, Matrix.of_apply]
        by_cases hxp : x = p.2
        · subst hxp; simp [hpc]
        · simp [hxp]
    -- Evaluate the `b` sum: `∏ r, (if r = r₀ then pauliMat (blockPauli (ms r) (sel r)) else 1) (p.1 r) (q.1 r)`.
    have hblk : ∑ b : Fin R → Fin 2,
        (((if b r₀ = 0 then (1 : ℝ) else -1) : ℝ) : ℂ) *
          ∏ r : Fin R, ((pauliPOVM (blockPauli (ms r) (sel r))).mats (b r)).mat (p.1 r) (q.1 r) =
        ∏ r : Fin R,
          (if r = r₀ then pauliMat (blockPauli (ms r) (sel r)) (p.1 r) (q.1 r)
            else (1 : Matrix (QubitVec (qs r)) (QubitVec (qs r)) ℂ) (p.1 r) (q.1 r)) := by
      have hfac : ∀ b : Fin R → Fin 2,
          (((if b r₀ = 0 then (1 : ℝ) else -1) : ℝ) : ℂ) *
            ∏ r : Fin R, ((pauliPOVM (blockPauli (ms r) (sel r))).mats (b r)).mat (p.1 r) (q.1 r) =
          ∏ r : Fin R,
            (if r = r₀ then (((if b r = 0 then (1 : ℝ) else -1) : ℝ) : ℂ) else 1) *
              ((pauliPOVM (blockPauli (ms r) (sel r))).mats (b r)).mat (p.1 r) (q.1 r) := by
        intro b
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_eq_single r₀]
        · simp
        · intro r _ hrr₀; simp [hrr₀]
        · simp
      simp_rw [hfac]
      rw [← Fintype.prod_sum (fun r c =>
        (if r = r₀ then (((if c = 0 then (1 : ℝ) else -1) : ℝ) : ℂ) else 1) *
          ((pauliPOVM (blockPauli (ms r) (sel r))).mats c).mat (p.1 r) (q.1 r))]
      refine Finset.prod_congr rfl fun r _ => ?_
      by_cases hrr₀ : r = r₀
      · simp only [hrr₀, ↓reduceIte, Fin.sum_univ_two, Fin.isValue, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one, pauliPOVM, HermitianMat.mat_smul, HermitianMat.mat_add,
          HermitianMat.mat_one, pauliHerm_mat, Matrix.smul_apply, Matrix.add_apply,
          Complex.real_smul]
        push_cast; ring
      · simp only [hrr₀, ↓reduceIte, one_mul]
        have h := (pauliPOVM (blockPauli (ms r) (sel r))).normalized
        rw [HermitianMat.ext_iff, HermitianMat.mat_finset_sum, HermitianMat.mat_one] at h
        simpa [Matrix.sum_apply] using congrFun₂ h (p.1 r) (q.1 r)
    rw [hcol, hblk]
    -- Now expand `pauliMat Q u v` along `eIdx` to match RHS!
    let eIdx : ((Σ r : Fin R, Fin (qs r)) ⊕ Fin nCol) ≃ Fin ((∑ r : Fin R, qs r) + nCol) :=
      (Equiv.sumCongr (finSumEquiv qs).symm (Equiv.refl _)).trans finSumFinEquiv
    symm
    rw [pauliMat_apply, ← Equiv.prod_comp eIdx, Fintype.prod_sum_type, Fintype.prod_sigma]
    symm
    congr 1
    · refine Finset.prod_congr rfl fun r _ => ?_
      have hu_eq : ∀ k : Fin (qs r), u (eIdx (Sum.inl ⟨r, k⟩)) = p.1 r k := fun k => by
        simp [p, e, eIdx, multiBlockQubitEquiv]
      have hv_eq : ∀ k : Fin (qs r), v (eIdx (Sum.inl ⟨r, k⟩)) = q.1 r k := fun k => by
        simp [q, e, eIdx, multiBlockQubitEquiv]
      by_cases hrr₀ : r = r₀
      · subst hrr₀
        simp only [↓reduceIte, pauliMat_apply]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [hu_eq k, hv_eq k]
        unfold Q embedBlockColPauli
        simp only [eIdx, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply]
        rw [(finSumEquiv qs).apply_symm_apply]
        simp
      · simp only [hrr₀, ↓reduceIte]
        have hI : ∀ k : Fin (qs r), Q (eIdx (Sum.inl ⟨r, k⟩)) = .I := fun k => by
          unfold Q embedBlockColPauli
          simp only [eIdx, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply]
          rw [(finSumEquiv qs).apply_symm_apply]
          simp [hrr₀]
        simp_rw [hI, hu_eq, hv_eq, pauli1Mat]
        have h1 : pauliMat (fun _ : Fin (qs r) => Pauli1.I) = 1 := by
          rw [← pauliHerm_mat, pauliHerm_id, HermitianMat.mat_one]
        simpa [pauliMat_apply, pauli1Mat] using (congrFun₂ h1 (p.1 r) (q.1 r)).symm
    · rw [pauliMat_apply]
      refine Finset.prod_congr rfl fun c _ => ?_
      have hu_eq : u (eIdx (Sum.inr c)) = p.2 c := by simp [p, e, eIdx, multiBlockQubitEquiv]
      have hv_eq : v (eIdx (Sum.inr c)) = q.2 c := by simp [q, e, eIdx, multiBlockQubitEquiv]
      have hQc : Q (eIdx (Sum.inr c)) = diagPauliOfNat nCol a c := by
        simp [Q, embedBlockColPauli, eIdx]
      rw [hu_eq, hv_eq, hQc]
  unfold probExpect
  have hprob : ∀ bx, ((povmBlockCol ms nCol sel).measure ρ bx : ℝ) * parPayoff nCol r₀ a bx =
      Complex.re (((parPayoff nCol r₀ a bx : ℂ) • ((povmBlockCol ms nCol sel).mats bx).mat * ρ.m).trace) := by
    intro bx
    change ⟪(povmBlockCol ms nCol sel).mats bx, ρ.M⟫ * parPayoff nCol r₀ a bx = _
    rw [HermitianMat.inner_eq_re_trace, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
    rfl
  simp_rw [hprob, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hsum_op]
  rw [Matrix.trace_mul_comm]
  rfl

/-- Block sizes for the `n²` single-list three-bounds construction (`app_signs.tex` L135–138):
    `q = ⌊√n / 2⌋` small blocks of size `2q`, plus `1` large block of size `n - 2q²`. -/
def threeBoundsMs (n : ℕ) : Fin (Nat.sqrt n / 2 + 1) → ℕ :=
  let q := Nat.sqrt n / 2
  fun r => if r.val < q then 2 * q else n - 2 * q ^ 2

lemma threeBounds_params {n : ℕ} (hn : 16 ≤ n) :
    let q := Nat.sqrt n / 2
    2 ≤ q ∧ 4 * q ^ 2 ≤ n ∧ n ≤ q ^ 6 ∧
    (∀ r : Fin (q + 1), 1 ≤ threeBoundsMs n r) ∧
    (∀ r : Fin (q + 1), threeBoundsMs n r ≤ n - 2 * q ^ 2) ∧
    (∑ r : Fin (q + 1), threeBoundsMs n r = n) ∧
    (∑ r : Fin (q + 1), (threeBoundsMs n r + 1) / 2 = (n + 1) / 2) := by
  intro q
  have hsq4 : 4 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]; omega
  have hq2 : 2 ≤ q := by dsimp [q]; omega
  have h4q2 : 4 * q ^ 2 ≤ n := by
    have hle : 2 * q ≤ Nat.sqrt n := by dsimp [q]; omega
    have hmul : (2 * q) ^ 2 ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left hle 2
    have hsn : (Nat.sqrt n) ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
    nlinarith
  have hnq6 : n ≤ q ^ 6 := by
    have hlt : n < (Nat.sqrt n + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
    have hle1 : Nat.sqrt n + 1 ≤ 2 * q + 2 := by dsimp [q]; omega
    have hle2 : (Nat.sqrt n + 1) ^ 2 ≤ (2 * q + 2) ^ 2 := Nat.pow_le_pow_left hle1 2
    have h16q2 : (2 * q + 2) ^ 2 ≤ 16 * q ^ 2 := by nlinarith
    have hq4 : 16 ≤ q ^ 4 := by
      have : 2 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hq2 4
      omega
    have hq6 : 16 * q ^ 2 ≤ q ^ 6 := by
      calc 16 * q ^ 2 ≤ q ^ 4 * q ^ 2 := Nat.mul_le_mul_right (q ^ 2) hq4
        _ = q ^ 6 := by ring
    omega
  have hms_def : ∀ r : Fin (q + 1), threeBoundsMs n r = if r.val < q then 2 * q else n - 2 * q ^ 2 :=
    fun _ => rfl
  have hms1 : ∀ r : Fin (q + 1), 1 ≤ threeBoundsMs n r := by
    intro r; rw [hms_def]
    split_ifs <;> omega
  have hms_le : ∀ r : Fin (q + 1), threeBoundsMs n r ≤ n - 2 * q ^ 2 := by
    intro r; rw [hms_def]
    split_ifs
    · have : 2 * q ≤ 2 * q ^ 2 := by nlinarith
      omega
    · exact le_rfl
  have hsum_ms : ∑ r : Fin (q + 1), threeBoundsMs n r = n := by
    rw [Fin.sum_univ_castSucc]
    have hsmall : ∑ r : Fin q, threeBoundsMs n r.castSucc = 2 * q ^ 2 := by
      have hpt : ∀ r : Fin q, threeBoundsMs n r.castSucc = 2 * q := fun r => by
        rw [hms_def]; simp [r.isLt]
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hlast : threeBoundsMs n (Fin.last q) = n - 2 * q ^ 2 := by
      rw [hms_def]; simp
    rw [hsmall, hlast]; omega
  have hsum_qs : ∑ r : Fin (q + 1), (threeBoundsMs n r + 1) / 2 = (n + 1) / 2 := by
    rw [Fin.sum_univ_castSucc]
    have hsmall : ∑ r : Fin q, (threeBoundsMs n r.castSucc + 1) / 2 = q ^ 2 := by
      have hpt : ∀ r : Fin q, (threeBoundsMs n r.castSucc + 1) / 2 = q := fun r => by
        rw [hms_def]; simp only [Fin.val_castSucc, r.isLt, ↓reduceIte]; omega
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]
    have hlast : (threeBoundsMs n (Fin.last q) + 1) / 2 = (n + 1) / 2 - q ^ 2 := by
      rw [hms_def]; simp only [Fin.val_last, lt_irrefl, ↓reduceIte]; omega
    rw [hsmall, hlast]; omega
  exact ⟨hq2, h4q2, hnq6, hms1, hms_le, hsum_ms, hsum_qs⟩

/-- Helper: transporting a Pauli-sign lower bound on a subset of qubits (via a qubit bijection
    `eQ : QubitVec nSub ≃ QubitVec nTot` and an index map `idxMap : Fin Msub → Fin Mtot`)
    preserves off-list magnitude invariance and lifts expected-copy bounds. -/
private lemma transport_pauli_sign_lb {nSub nTot Msub Mtot B : ℕ}
    (eQ : QubitVec nSub ≃ QubitVec nTot)
    (eQ_perm : Fin nSub ≃ Fin nTot)
    (heQ_eq : ∀ (x : QubitVec nSub) (k : Fin nSub), eQ x (eQ_perm k) = x k)
    (Psub : Fin Msub → PauliString nSub) (Ptot : Fin Mtot → PauliString nTot)
    (idxMap : Fin Msub → Fin Mtot)
    (hP_match : ∀ (i : Fin Msub) (k : Fin nSub), Ptot (idxMap i) (eQ_perm k) = Psub i k)
    (ρsub : (Fin Msub → Bool) → MState (QubitVec nSub))
    (hmag_sub : ∀ s₁ s₂ Q, |(ρsub s₁).exp_val (pauliHerm Q)| = |(ρsub s₂).exp_val (pauliHerm Q)|) :
    let ρtot : (Fin Msub → Bool) → MState (QubitVec nTot) := fun s => (ρsub s).relabel eQ.symm
    (∀ s₁ s₂ Q, |(ρtot s₁).exp_val (pauliHerm Q)| = |(ρtot s₂).exp_val (pauliHerm Q)|) ∧
    (∀ (prot : AdaptiveBatchProtocol (QubitVec nTot) (Fin Mtot → ℝ) B) (ε δ : ℝ),
      (∀ s, 1 - δ ≤ @protocolEventProb _ _ _ _ B prot (ρtot s) (pauliEstSuccess Ptot ε (ρtot s)) (Classical.decPred _)) →
      let protSub : AdaptiveBatchProtocol (QubitVec nSub) (Fin Msub → ℝ) B :=
        protocolReindex (protocolMapOut (fun v i => v (idxMap i)) prot) eQ
      (∀ s, 1 - δ ≤ @protocolEventProb _ _ _ _ B protSub (ρsub s) (pauliEstSuccess Psub ε (ρsub s)) (Classical.decPred _)) ∧
      (∀ s, protSub.expectedCopies (ρsub s) = prot.expectedCopies (ρtot s))) := by
  intro ρtot
  have hexp_pull : ∀ (τ : MState (QubitVec nSub)) (Q : PauliString nTot),
      (τ.relabel eQ.symm).exp_val (pauliHerm Q) = τ.exp_val (pauliHerm (fun k => Q (eQ_perm k))) := by
    intro τ Q
    change Complex.re ((τ.relabel eQ.symm).m * pauliMat Q).trace =
      Complex.re (τ.m * pauliMat (fun k => Q (eQ_perm k))).trace
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.relabel_m, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp eQ]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp eQ]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.symm_apply_apply]
    congr 1
    simp only [pauliMat_apply]
    rw [← Equiv.prod_comp eQ_perm]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [heQ_eq y k, heQ_eq x k]
  refine ⟨fun s₁ s₂ Q => by rw [hexp_pull, hexp_pull]; exact hmag_sub s₁ s₂ _, ?_⟩
  intro prot ε δ hsucc protSub
  constructor
  · intro s
    have hre := (@protocolReindex_event_and_copies _ _ _ _ _ _ _ B
      (protocolMapOut (fun v i => v (idxMap i)) prot) eQ (ρsub s)
      (pauliEstSuccess Psub ε (ρsub s)) (Classical.decPred _)).1
    have hmap := (@protocolMapOut_event_and_copies _ _ _ _ _ B
      (fun (v : Fin Mtot → ℝ) i => v (idxMap i)) prot (ρtot s)
      (pauliEstSuccess Psub ε (ρsub s)) (Classical.decPred _)).1
    rw [hre, hmap]
    have himp : ∀ v : Fin Mtot → ℝ,
        pauliEstSuccess Ptot ε (ρtot s) v → pauliEstSuccess Psub ε (ρsub s) (fun i => v (idxMap i)) := by
      intro v hv i
      have hi := hv (idxMap i)
      rw [hexp_pull] at hi
      have hQeq : (fun k => Ptot (idxMap i) (eQ_perm k)) = Psub i := funext (hP_match i)
      rwa [hQeq] at hi
    exact (hsucc s).trans (@probEvent_mono _ _ _ _ _ (Classical.decPred _) (Classical.decPred _)
      fun t ht => himp _ ht)
  · intro s
    rw [(protocolReindex_event_and_copies _ eQ (ρsub s) (fun _ => True)).2,
      (protocolMapOut_event_and_copies _ prot (ρtot s) (fun _ => True)).2]

/-- Row bijection `Fin n ≃ Σ r, Fin (threeBoundsMs n r)` for `n ≥ 16`. -/
def threeBoundsRowEquiv (n : ℕ) (hn : 16 ≤ n) :
    Fin n ≃ Σ r : Fin (Nat.sqrt n / 2 + 1), Fin (threeBoundsMs n r) :=
  (finCongr (threeBounds_params hn).2.2.2.2.2.1.symm).trans (finSumEquiv (threeBoundsMs n))

/-- The explicit single list of `n²` Pauli strings `P_i ⊗ D_a` on `⌈n/2⌉ + ⌈log₂ n⌉` qubits. -/
def threeBoundsList (n : ℕ) (hn : 16 ≤ n) :
    Fin (n * n) → PauliString ((∑ r : Fin (Nat.sqrt n / 2 + 1), (threeBoundsMs n r + 1) / 2) + Nat.clog 2 n) :=
  let qs : Fin (Nat.sqrt n / 2 + 1) → ℕ := fun r => (threeBoundsMs n r + 1) / 2
  let eRow := threeBoundsRowEquiv n hn
  fun idx =>
    let ia := finProdFinEquiv.symm idx
    let p := eRow ia.1
    embedBlockColPauli qs (Nat.clog 2 n) p.1 (blockPauli (threeBoundsMs n p.1) p.2)
      (diagPauliOfNat (Nat.clog 2 n) ia.2.val)

private lemma threeBoundsList_apply (n : ℕ) (hn : 16 ≤ n) (r : Fin (Nat.sqrt n / 2 + 1))
    (j : Fin (threeBoundsMs n r)) (a : Fin n) :
    threeBoundsList n hn (finProdFinEquiv ((threeBoundsRowEquiv n hn).symm ⟨r, j⟩, a)) =
      embedBlockColPauli (fun r' => (threeBoundsMs n r' + 1) / 2) (Nat.clog 2 n) r
        (blockPauli (threeBoundsMs n r) j) (diagPauliOfNat (Nat.clog 2 n) a.val) := by
  unfold threeBoundsList
  dsimp only
  rw [Equiv.symm_apply_apply]
  dsimp only
  rw [Equiv.apply_symm_apply]

private lemma threeBounds_adaptive_pairs_ub (n : ℕ) (hn : 16 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) :
    let q := Nat.sqrt n / 2
    let nCol := Nat.clog 2 n
    let nTot := (∑ r : Fin (q + 1), (threeBoundsMs n r + 1) / 2) + nCol
    ∃ prot : AdaptiveBatchProtocol (QubitVec nTot) (Fin (n * n) → ℝ) 2,
      ∀ ρ : MState (QubitVec nTot),
        1 - δ ≤ @protocolEventProb _ _ _ _ 2 prot ρ (pauliEstSuccess (threeBoundsList n hn) ε ρ) (Classical.decPred _) ∧
        prot.expectedCopies ρ ≤ 400 * ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) *
          paperLog ((n : ℝ) / δ) := by
  intro q nCol nTot
  obtain ⟨hq2, h4q2, _, hms1, hms_le, _, _⟩ := threeBounds_params hn
  have hq2' : 2 ≤ q := hq2
  have h4q2' : 4 * q ^ 2 ≤ n := h4q2
  let ms := threeBoundsMs n
  let qs : Fin (q + 1) → ℕ := fun r => (ms r + 1) / 2
  let eRow := threeBoundsRowEquiv n hn
  let L := threeBoundsList n hn
  have hε2_eq : 1 / ε ^ 2 = ε ^ (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast, one_div]
  have hε2_ge16 : (16 : ℝ) ≤ ε ^ (-2 : ℤ) := by
    rw [← hε2_eq, le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith only [hε0, hε1]
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnd48 : (48 : ℝ) ≤ (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; linarith only [hn16, hδ1]
  have hp_ge1 : (1 : ℝ) ≤ paperLog ((n : ℝ) / δ) := by
    rw [paperLog_eq_logb (by linarith only [hnd48]), Real.logb, one_le_div (Real.log_pos one_lt_two)]
    exact Real.log_le_log (by norm_num) (by linarith only [hnd48])
  have hlog_le_paper : Real.log ((n : ℝ) / δ) ≤ paperLog ((n : ℝ) / δ) := by
    rw [paperLog_eq_logb (by linarith only [hnd48]), Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
    have hnn : 0 ≤ Real.log ((n : ℝ) / δ) := Real.log_nonneg (by linarith only [hnd48])
    nlinarith only [hnn, log_two_le_one]
  have hlog4n2 : Real.log (2 * ((n * n : ℕ) : ℝ) / (δ / 2)) ≤ 4 * paperLog ((n : ℝ) / δ) := by
    have hrew : 2 * ((n * n : ℕ) : ℝ) / (δ / 2) = 4 * (n : ℝ) ^ 2 / δ := by
      push_cast; field_simp [hδ0.ne']; ring
    rw [hrew]
    have h1 : 4 * (n : ℝ) ^ 2 / δ ≤ ((n : ℝ) / δ) ^ 4 := by
      have hsub : 4 * (n : ℝ) ^ 2 / δ = (4 / (n : ℝ) ^ 2 * δ ^ 3) * ((n : ℝ) / δ) ^ 4 := by
        field_simp [hδ0.ne', (show (n : ℝ) ≠ 0 by positivity)]
      rw [hsub]
      have hfac : 4 / (n : ℝ) ^ 2 * δ ^ 3 ≤ 1 := by
        have h4 : 4 / (n : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hn16]
        have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le (by linarith only [hδ1])
        nlinarith only [h4, hδ3, show (0 : ℝ) ≤ 4 / (n : ℝ) ^ 2 by positivity, show (0 : ℝ) ≤ δ ^ 3 by positivity]
      nlinarith only [hfac, show (0 : ℝ) ≤ ((n : ℝ) / δ) ^ 4 by positivity]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    norm_num at h2
    linarith only [h2, hlog_le_paper]
  have hlog2n2 : Real.log (2 * ((n * n : ℕ) : ℝ) / δ) ≤ 4 * paperLog ((n : ℝ) / δ) := by
    have hle : 2 * ((n * n : ℕ) : ℝ) / δ ≤ 2 * ((n * n : ℕ) : ℝ) / (δ / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hδ0])
    exact (Real.log_le_log (by positivity) hle).trans hlog4n2
  classical
  let eParOut : Fin (Fintype.card ((Fin (q + 1) → Fin 2) × QubitVec nCol)) ≃
      ((Fin (q + 1) → Fin 2) × QubitVec nCol) :=
    (Fintype.equivFin _).symm
  let mPar : ℕ := Fintype.card ((Fin (q + 1) → Fin 2) × QubitVec nCol)
  have hmPar : 0 < mPar := Fintype.card_pos_iff.mpr ⟨(fun _ => 0, fun _ => 0)⟩
  let mkParPOVM : (∀ r : Fin (q + 1), Fin (ms r)) → POVM (Fin mPar) (Fin 1 → QubitVec nTot) :=
    fun sel => povmSingleCopy (povmReindexOut (povmBlockCol ms nCol sel) eParOut)
  by_cases hnle : (n : ℝ) ≤ ε ^ (-2 : ℤ)
  · -- Skip screening: read all rows in `m_max = n - 2 q^2 ≤ n` parallel rounds.
    rw [min_eq_left hnle]
    let mMax : ℕ := n - 2 * q ^ 2
    have hmMax_pos : 0 < mMax := by
      have : 1 ≤ q ^ 2 := by nlinarith only [hq2']
      dsimp only [mMax]; omega
    let selRound : Fin mMax → (∀ r : Fin (q + 1), Fin (ms r)) := fun s r =>
      ⟨min s.val (ms r - 1), by have : 1 ≤ ms r := hms1 r; omega⟩
    let T : ℕ := max 1 (Nat.ceil ((2 / ε ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / δ)))
    have hT_pos : 0 < T := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    let rawProt : AdaptiveBatchProtocol (QubitVec nTot) (Fin mMax → Fin T → Fin mPar) 2 :=
      seqMeasureList (by norm_num : 1 ≤ 2) hmPar mMax (fun s => mkParPOVM (selRound s)) T
    let post : (Fin mMax → Fin T → Fin mPar) → Fin (n * n) → ℝ := fun outs idx =>
      let ia := finProdFinEquiv.symm idx
      let p := eRow ia.1
      let s : Fin mMax := ⟨p.2.val, lt_of_lt_of_le p.2.isLt (hms_le p.1)⟩
      (T : ℝ)⁻¹ * ∑ t : Fin T, parPayoff nCol p.1 ia.2.val (eParOut (outs s t))
    let prot : AdaptiveBatchProtocol (QubitVec nTot) (Fin (n * n) → ℝ) 2 := protocolMapOut post rawProt
    refine ⟨prot, fun ρ => ?_⟩
    have hraw := seqMeasureList_law_and_copies (by norm_num : 1 ≤ 2) hmPar mMax
      (fun s => mkParPOVM (selRound s)) T ρ
    have hmap := @protocolMapOut_event_and_copies _ _ _ _ _ 2 post rawProt ρ
      (pauliEstSuccess L ε ρ) (Classical.decPred _)
    constructor
    · rw [hmap.1, protocolEventProb_eq_protocolLaw, hraw.1]
      set π := probProdPi (fun s : Fin mMax => probProdPi (fun _ : Fin T => (mkParPOVM (selRound s)).measure (ρ ⊗ᴹ^ 1)))
      have hcomp : @probEvent _ _ π (fun outs => pauliEstSuccess L ε ρ (post outs)) (Classical.decPred _) =
          1 - probEvent π (fun outs => ∃ idx : Fin (n * n), ε < |post outs idx - ρ.exp_val (pauliHerm (L idx))|) :=
        @probEvent_eq_one_sub_of_iff_not _ _ π _ _ (Classical.decPred _) _ fun outs => by simp [pauliEstSuccess, not_le]
      rw [hcomp]
      have hnn_pos : (0 : ℝ) < ((n * n : ℕ) : ℝ) := by positivity
      have hper : ∀ idx : Fin (n * n),
          probEvent π (fun outs => ε < |post outs idx - ρ.exp_val (pauliHerm (L idx))|) ≤
            δ / ((n * n : ℕ) : ℝ) := by
        intro idx
        set ia := finProdFinEquiv.symm idx
        set p := eRow ia.1
        set s : Fin mMax := ⟨p.2.val, lt_of_lt_of_le p.2.isLt (hms_le p.1)⟩
        have hsel : selRound s p.1 = p.2 := Fin.ext (by
          dsimp only [selRound, s, ms]; exact Nat.min_eq_left (by have := p.2.isLt; omega))
        rw [probEvent_eval_probProdPi
          (π := fun s' : Fin mMax => probProdPi (fun _ : Fin T => (mkParPOVM (selRound s')).measure (ρ ⊗ᴹ^ 1))) s
          (E := fun y => ε < |((T : ℝ)⁻¹ * ∑ t : Fin T, parPayoff nCol p.1 ia.2.val (eParOut (y t))) -
            ρ.exp_val (pauliHerm (L idx))|)]
        have hmean : probExpect ((mkParPOVM (selRound s)).measure (ρ ⊗ᴹ^ 1))
            (fun y => parPayoff nCol p.1 ia.2.val (eParOut y)) = ρ.exp_val (pauliHerm (L idx)) := by
          dsimp only [mkParPOVM]
          rw [povmSingleCopy_measure, probExpect_povmReindexOut _ eParOut ρ _, povmBlockCol_expect, hsel]
          rfl
        have hmono := probEvent_mono (probProdPi fun _ : Fin T => (mkParPOVM (selRound s)).measure (ρ ⊗ᴹ^ 1))
          (fun y (hy : ε < |((T : ℝ)⁻¹ * ∑ t : Fin T, parPayoff nCol p.1 ia.2.val (eParOut (y t))) -
            ρ.exp_val (pauliHerm (L idx))|) => le_of_lt hy)
        have hμ : (T : ℝ)⁻¹ * ∑ _t : Fin T,
            probExpect ((mkParPOVM (selRound s)).measure (ρ ⊗ᴹ^ 1))
              (fun y => parPayoff nCol p.1 ia.2.val (eParOut y)) = ρ.exp_val (pauliHerm (L idx)) := by
          have hTp : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
          simp [hmean, Finset.sum_const, Finset.card_univ, inv_mul_cancel_left₀ hTp.ne']
        have hh := hoeffding_avg hT_pos (fun _ : Fin T => (mkParPOVM (selRound s)).measure (ρ ⊗ᴹ^ 1))
          (fun _ y => parPayoff nCol p.1 ia.2.val (eParOut y))
          (a := -1) (b := 1) (by norm_num)
          (fun _ y => parPayoff_bounds nCol p.1 ia.2.val (eParOut y)) hε0.le
        simp only [hμ] at hh
        have hT_ge : (2 / ε ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / δ) ≤ (T : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
        have harg : -2 * (T : ℝ) * ε ^ 2 / (1 - -1) ^ 2 ≤ Real.log (δ / (2 * ((n * n : ℕ) : ℝ))) := by
          have hneg : Real.log (δ / (2 * ((n * n : ℕ) : ℝ))) = -Real.log (2 * ((n * n : ℕ) : ℝ) / δ) := by
            rw [← Real.log_inv, inv_div]
          rw [hneg]
          have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
          have hmul := mul_le_mul_of_nonneg_right hT_ge hε2.le
          have hlhs : (2 / ε ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / δ) * ε ^ 2 =
              2 * Real.log (2 * ((n * n : ℕ) : ℝ) / δ) := by field_simp [hε2.ne']
          linarith only [hmul, hlhs]
        have hexp_le : 2 * Real.exp (-2 * (T : ℝ) * ε ^ 2 / (1 - -1) ^ 2) ≤ δ / ((n * n : ℕ) : ℝ) := by
          calc 2 * Real.exp (-2 * (T : ℝ) * ε ^ 2 / (1 - -1) ^ 2)
              ≤ 2 * Real.exp (Real.log (δ / (2 * ((n * n : ℕ) : ℝ)))) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
            _ = 2 * (δ / (2 * ((n * n : ℕ) : ℝ))) := by rw [Real.exp_log (by positivity)]
            _ = δ / ((n * n : ℕ) : ℝ) := by field_simp [hnn_pos.ne']
        exact hmono.trans (hh.trans hexp_le)
      have hunion : probEvent π (fun outs => ∃ idx : Fin (n * n),
            ε < |post outs idx - ρ.exp_val (pauliHerm (L idx))|) ≤ δ := by
        calc probEvent π _
            ≤ ∑ idx : Fin (n * n), probEvent π
                (fun outs => ε < |post outs idx - ρ.exp_val (pauliHerm (L idx))|) :=
              probEvent_exists_le_sum π _
          _ ≤ ∑ _idx : Fin (n * n), (δ / ((n * n : ℕ) : ℝ)) := Finset.sum_le_sum fun idx _ => hper idx
          _ = δ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              exact mul_div_cancel₀ _ hnn_pos.ne'
      linarith only [hunion]
    · rw [hmap.2, hraw.2, Nat.cast_one, mul_one]
      have hmMax_le : (mMax : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n (2 * q ^ 2)
      have hT_le : (T : ℝ) ≤ 9 * ε ^ (-2 : ℤ) * paperLog ((n : ℝ) / δ) := by
        dsimp only [T]
        rw [Nat.cast_max, Nat.cast_one]
        have h1le : 1 ≤ ε ^ (-2 : ℤ) * paperLog ((n : ℝ) / δ) := by nlinarith only [hε2_ge16, hp_ge1]
        apply max_le
        · linarith only [h1le]
        · have hnn : 0 ≤ (2 / ε ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / δ) :=
            mul_nonneg (by positivity) (Real.log_nonneg (by
              rw [one_le_div hδ0]
              have : (16 : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast (show 16 ≤ n * n by nlinarith only [hn])
              linarith only [this, hδ1]))
          have hceil := (Nat.ceil_lt_add_one hnn).le
          have h2eq : 2 / ε ^ 2 = 2 * ε ^ (-2 : ℤ) := by rw [← hε2_eq]; ring
          rw [h2eq] at hceil ⊢
          have hmul := mul_le_mul_of_nonneg_left hlog2n2 (show (0 : ℝ) ≤ 2 * ε ^ (-2 : ℤ) by linarith only [hε2_ge16])
          have hmul' : 2 * ε ^ (-2 : ℤ) * Real.log (2 * ((n * n : ℕ) : ℝ) / δ) ≤
              8 * ε ^ (-2 : ℤ) * paperLog ((n : ℝ) / δ) := by
            linarith only [hmul, show 2 * ε ^ (-2 : ℤ) * (4 * paperLog ((n : ℝ) / δ)) =
              8 * ε ^ (-2 : ℤ) * paperLog ((n : ℝ) / δ) by ring]
          linarith only [hceil, hmul', h1le]
      have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
      have hprod := mul_le_mul hmMax_le hT_le hT_nn (by positivity : (0 : ℝ) ≤ (n : ℝ))
      have hpos_rhs : 0 ≤ ε ^ (-2 : ℤ) * (n : ℝ) * paperLog ((n : ℝ) / δ) := by
        have : 0 < ε ^ (-2 : ℤ) := by linarith only [hε2_ge16]
        positivity
      have hrew : (n : ℝ) * (9 * ε ^ (-2 : ℤ) * paperLog ((n : ℝ) / δ)) =
          9 * (ε ^ (-2 : ℤ) * (n : ℝ) * paperLog ((n : ℝ) / δ)) := by ring
      linarith only [hprod, hpos_rhs, hrew]
  · -- `ε⁻² < n`: Bell screening + hard-capped parallel readout (`C_cap = ⌊4 / ε²⌋`).
    push Not at hnle
    rw [min_eq_right hnle.le]
    let eBellOut : Fin (Fintype.card (Fin nTot → Qubit × Qubit)) ≃ (Fin nTot → Qubit × Qubit) :=
      (Fintype.equivFin _).symm
    let mBell : ℕ := Fintype.card (Fin nTot → Qubit × Qubit)
    have hmBell : 0 < mBell := Fintype.card_pos_iff.mpr ⟨fun _ => (0, 0)⟩
    let Λ_bell2 : POVM (Fin mBell) (Fin 2 → QubitVec nTot) := povmReindexOut (bellPOVM nTot) eBellOut
    let T₁ : ℕ := max 1 (Nat.ceil ((2 / (ε ^ 2 / 4) ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / (δ / 2))))
    let T₂ : ℕ := max 1 (Nat.ceil ((2 / ε ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / (δ / 2))))
    have hT₁_pos : 0 < T₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hT₂_pos : 0 < T₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    let Ccap : ℕ := Nat.floor (4 / ε ^ 2)
    have hCcap_pos : 0 < Ccap := Nat.floor_pos.mpr (by rw [one_le_div (sq_pos_of_pos hε0)]; nlinarith only [hε0, hε1])
    let qHat : (Fin T₁ → Fin mBell) → Fin (n * n) → ℝ := fun o₁ idx =>
      (T₁ : ℝ)⁻¹ * ∑ t : Fin T₁, bellPayoff (L idx) (eBellOut (o₁ t))
    let activeSet : (Fin T₁ → Fin mBell) → (r : Fin (q + 1)) → Finset (Fin (ms r)) := fun o₁ r =>
      Finset.univ.filter (fun j => ∃ a : Fin n,
        ε ^ 2 / 2 ≤ qHat o₁ (finProdFinEquiv (eRow.symm ⟨r, j⟩, a)))
    let activeList : (Fin T₁ → Fin mBell) → (r : Fin (q + 1)) → List (Fin (ms r)) := fun o₁ r =>
      (activeSet o₁ r).toList
    let selRow : (Fin T₁ → Fin mBell) → Fin Ccap → (∀ r : Fin (q + 1), Fin (ms r)) := fun o₁ s r =>
      (activeList o₁ r).getD s.val ⟨0, hms1 r⟩
    let P₁ : AdaptiveBatchProtocol (QubitVec nTot) (Fin T₁ → Fin mBell) 2 :=
      repeatMeasureClean (by norm_num : 2 ≤ 2) hmBell Λ_bell2 T₁
    let P₂ : (Fin T₁ → Fin mBell) → AdaptiveBatchProtocol (QubitVec nTot) (Fin Ccap → Fin T₂ → Fin mPar) 2 :=
      fun o₁ => seqMeasureList (by norm_num : 1 ≤ 2) hmPar Ccap (fun s => mkParPOVM (selRow o₁ s)) T₂
    let post : ((Fin T₁ → Fin mBell) × (Fin Ccap → Fin T₂ → Fin mPar)) → Fin (n * n) → ℝ :=
      fun ⟨o₁, o₂⟩ idx =>
        let ia := finProdFinEquiv.symm idx
        let p := eRow ia.1
        if h : ∃ s : Fin Ccap, selRow o₁ s p.1 = p.2 ∧ p.2 ∈ activeSet o₁ p.1 then
          let s := Classical.choose h
          (T₂ : ℝ)⁻¹ * ∑ t : Fin T₂, parPayoff nCol p.1 ia.2.val (eParOut (o₂ s t))
        else 0
    let prot : AdaptiveBatchProtocol (QubitVec nTot) (Fin (n * n) → ℝ) 2 :=
      protocolMapOut post (protocolBindPair P₁ P₂)
    refine ⟨prot, fun ρ => ?_⟩
    have hmap := @protocolMapOut_event_and_copies _ _ _ _ _ 2 post (protocolBindPair P₁ P₂) ρ
      (pauliEstSuccess L ε ρ) (Classical.decPred _)
    have hbind := protocolBindPair_law_and_copies P₁ P₂ ρ
    have hP₁ := repeatMeasureClean_law_and_copies (by norm_num : 2 ≤ 2) hmBell Λ_bell2 T₁ ρ
    have hP₂ : ∀ o₁, (P₂ o₁).protocolLaw ρ =
          probProdPi (fun s : Fin Ccap => probProdPi (fun _ : Fin T₂ => (mkParPOVM (selRow o₁ s)).measure (ρ ⊗ᴹ^ 1))) ∧
        (P₂ o₁).expectedCopies ρ = (Ccap : ℝ) * (T₂ : ℝ) * (1 : ℕ) :=
      fun o₁ => seqMeasureList_law_and_copies (by norm_num : 1 ≤ 2) hmPar Ccap
        (fun s => mkParPOVM (selRow o₁ s)) T₂ ρ
    constructor
    · rw [hmap.1, protocolEventProb_eq_protocolLaw, hbind.1]
      let Good₁ : (Fin T₁ → Fin mBell) → Prop := fun o₁ =>
        ∀ idx : Fin (n * n), |qHat o₁ idx - (ρ.exp_val (pauliHerm (L idx))) ^ 2| ≤ ε ^ 2 / 4
      let Good₂ : (Fin T₁ → Fin mBell) → (Fin Ccap → Fin T₂ → Fin mPar) → Prop := fun o₁ o₂ =>
        ∀ idx : Fin (n * n),
          ∀ (h : ∃ s : Fin Ccap, selRow o₁ s (eRow (finProdFinEquiv.symm idx).1).1 =
              (eRow (finProdFinEquiv.symm idx).1).2 ∧
            (eRow (finProdFinEquiv.symm idx).1).2 ∈ activeSet o₁ (eRow (finProdFinEquiv.symm idx).1).1),
            |((T₂ : ℝ)⁻¹ * ∑ t : Fin T₂,
              parPayoff nCol (eRow (finProdFinEquiv.symm idx).1).1 (finProdFinEquiv.symm idx).2.val
                (eParOut (o₂ (Classical.choose h) t))) -
              ρ.exp_val (pauliHerm (L idx))| ≤ ε
      have himp : ∀ o₁ o₂, Good₁ o₁ → Good₂ o₁ o₂ → pauliEstSuccess L ε ρ (post (o₁, o₂)) := by
        intro o₁ o₂ hg₁ hg₂ idx
        set ia := finProdFinEquiv.symm idx
        set p := eRow ia.1
        by_cases hact : p.2 ∈ activeSet o₁ p.1
        · have hcard_le : (activeSet o₁ p.1).card ≤ Ccap := by
            let colWit : Fin (ms p.1) → Fin n := fun j =>
              if hj : ∃ a : Fin n, ε ^ 2 / 2 ≤ qHat o₁ (finProdFinEquiv (eRow.symm ⟨p.1, j⟩, a))
              then Classical.choose hj else ⟨0, by omega⟩
            have hunc := grid_block_uncertainty ms nCol p.1 colWit ρ
            have hge_each : ∀ j ∈ activeSet o₁ p.1,
                ε ^ 2 / 4 ≤ (ρ.exp_val (pauliHerm (embedBlockColPauli qs nCol p.1
                  (blockPauli (ms p.1) j) (diagPauliOfNat nCol (colWit j).val)))) ^ 2 := by
              intro j hj
              have hex : ∃ a : Fin n, ε ^ 2 / 2 ≤ qHat o₁ (finProdFinEquiv (eRow.symm ⟨p.1, j⟩, a)) :=
                (Finset.mem_filter.mp hj).2
              have hspec : ε ^ 2 / 2 ≤ qHat o₁ (finProdFinEquiv (eRow.symm ⟨p.1, j⟩, colWit j)) := by
                simpa only [colWit, hex, ↓reduceDIte] using Classical.choose_spec hex
              have hgood := hg₁ (finProdFinEquiv (eRow.symm ⟨p.1, j⟩, colWit j))
              have hLeq : L (finProdFinEquiv (eRow.symm ⟨p.1, j⟩, colWit j)) =
                  embedBlockColPauli qs nCol p.1 (blockPauli (ms p.1) j) (diagPauliOfNat nCol (colWit j).val) :=
                threeBoundsList_apply n hn p.1 j (colWit j)
              rw [hLeq] at hgood
              linarith [(abs_le.mp hgood).2]
            have hsum_ge : ((activeSet o₁ p.1).card : ℝ) * (ε ^ 2 / 4) ≤ 1 := by
              calc ((activeSet o₁ p.1).card : ℝ) * (ε ^ 2 / 4)
                  = ∑ _j ∈ activeSet o₁ p.1, (ε ^ 2 / 4) := by simp
                _ ≤ ∑ j ∈ activeSet o₁ p.1,
                      (ρ.exp_val (pauliHerm (embedBlockColPauli qs nCol p.1
                        (blockPauli (ms p.1) j) (diagPauliOfNat nCol (colWit j).val)))) ^ 2 :=
                    Finset.sum_le_sum hge_each
                _ ≤ ∑ j : Fin (ms p.1),
                      (ρ.exp_val (pauliHerm (embedBlockColPauli qs nCol p.1
                        (blockPauli (ms p.1) j) (diagPauliOfNat nCol (colWit j).val)))) ^ 2 :=
                    Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
                _ ≤ 1 := hunc
            apply Nat.le_floor
            rw [le_div_iff₀ (sq_pos_of_pos hε0)]
            linarith only [hsum_ge]
          have hmemL : p.2 ∈ activeList o₁ p.1 := Finset.mem_toList.mpr hact
          obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmemL
          have hk_cap : k < Ccap := lt_of_lt_of_le hk_lt (by simpa [activeList] using hcard_le)
          have hex_s : ∃ s : Fin Ccap, selRow o₁ s p.1 = p.2 ∧ p.2 ∈ activeSet o₁ p.1 := by
            refine ⟨⟨k, hk_cap⟩, ?_, hact⟩
            dsimp only [selRow]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some, hk_eq]
          dsimp only [post]
          split_ifs with h
          · exact hg₂ idx h
          · exact (h hex_s).elim
        · have hnot_ex : ¬ ∃ s : Fin Ccap, selRow o₁ s p.1 = p.2 ∧ p.2 ∈ activeSet o₁ p.1 :=
            fun ⟨_, _, hm⟩ => hact hm
          dsimp only [post]
          split_ifs with h
          · exact (hnot_ex h).elim
          · rw [zero_sub, abs_neg]
            have hlt_q : qHat o₁ idx < ε ^ 2 / 2 := by
              by_contra hge
              push Not at hge
              apply hact
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ia.2, ?_⟩⟩
              have hidx : finProdFinEquiv (eRow.symm ⟨p.1, p.2⟩, ia.2) = idx := by
                rw [Sigma.eta, Equiv.symm_apply_apply]
                exact finProdFinEquiv.apply_symm_apply idx
              rwa [hidx]
            have hμ2 : (ρ.exp_val (pauliHerm (L idx))) ^ 2 < 3 * ε ^ 2 / 4 := by
              linarith [(abs_le.mp (hg₁ idx)).1]
            have hsq : |ρ.exp_val (pauliHerm (L idx))| ^ 2 ≤ ε ^ 2 := by rw [sq_abs]; nlinarith only [hμ2, sq_nonneg ε]
            exact le_of_sq_le_sq hsq hε0.le
      have hT₁_ge : (2 / (ε ^ 2 / 4) ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / (δ / 2)) ≤ (T₁ : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have hG₁_prob : 1 - δ / 2 ≤ probEvent (P₁.protocolLaw ρ) Good₁ := by
        rw [hP₁.1]
        have hmean : ∀ idx : Fin (n * n),
            probExpect (Λ_bell2.measure (ρ ⊗ᴹ^ 2)) (fun y => bellPayoff (L idx) (eBellOut y)) =
              (ρ.exp_val (pauliHerm (L idx))) ^ 2 := fun idx => by
          rw [probExpect_povmReindexOut (bellPOVM nTot) eBellOut (ρ ⊗ᴹ^ 2) (bellPayoff (L idx)),
            bellPOVM_expect_two_copies]
        have hh := hoeffding_union_bound (by nlinarith only [hn] : 1 ≤ n * n) hT₁_pos
          (Λ_bell2.measure (ρ ⊗ᴹ^ 2)) (fun idx y => bellPayoff (L idx) (eBellOut y))
          (fun idx y => bellPayoff_bounds (L idx) (eBellOut y))
          (by positivity : 0 < ε ^ 2 / 4) (by positivity : 0 < δ / 2) hT₁_ge
        simpa only [Good₁, qHat, hmean] using hh
      have hG₂_prob : ∀ o₁, 1 - δ / 2 ≤ probEvent ((P₂ o₁).protocolLaw ρ) (Good₂ o₁) := by
        intro o₁
        rw [(hP₂ o₁).1]
        set π₂ := probProdPi (fun s : Fin Ccap =>
          probProdPi (fun _ : Fin T₂ => (mkParPOVM (selRow o₁ s)).measure (ρ ⊗ᴹ^ 1)))
        let Bad₂ : Fin (n * n) → (Fin Ccap → Fin T₂ → Fin mPar) → Prop := fun idx o₂ =>
          ∃ (h : ∃ s : Fin Ccap, selRow o₁ s (eRow (finProdFinEquiv.symm idx).1).1 =
              (eRow (finProdFinEquiv.symm idx).1).2 ∧
            (eRow (finProdFinEquiv.symm idx).1).2 ∈ activeSet o₁ (eRow (finProdFinEquiv.symm idx).1).1),
            ε < |((T₂ : ℝ)⁻¹ * ∑ t : Fin T₂,
              parPayoff nCol (eRow (finProdFinEquiv.symm idx).1).1 (finProdFinEquiv.symm idx).2.val
                (eParOut (o₂ (Classical.choose h) t))) -
              ρ.exp_val (pauliHerm (L idx))|
        have hcomp : probEvent π₂ (Good₂ o₁) =
            1 - probEvent π₂ (fun o₂ => ∃ idx : Fin (n * n), Bad₂ idx o₂) :=
          probEvent_eq_one_sub_of_iff_not π₂ fun o₂ => by
            dsimp only [Good₂, Bad₂]; push Not; rfl
        rw [hcomp]
        have hnn_pos : (0 : ℝ) < ((n * n : ℕ) : ℝ) := by positivity
        have hper : ∀ idx : Fin (n * n), probEvent π₂ (Bad₂ idx) ≤ (δ / 2) / ((n * n : ℕ) : ℝ) := by
          intro idx
          dsimp only [Bad₂]
          set ia := finProdFinEquiv.symm idx
          set p := eRow ia.1
          by_cases hex : ∃ s : Fin Ccap, selRow o₁ s p.1 = p.2 ∧ p.2 ∈ activeSet o₁ p.1
          · set s := Classical.choose hex
            have hsel : selRow o₁ s p.1 = p.2 := (Classical.choose_spec hex).1
            rw [probEvent_congr π₂
              (E₂ := fun o₂ => ε < |((T₂ : ℝ)⁻¹ * ∑ t : Fin T₂, parPayoff nCol p.1 ia.2.val (eParOut (o₂ s t))) -
                ρ.exp_val (pauliHerm (L idx))|)
              (fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hex, h⟩⟩)]
            rw [probEvent_eval_probProdPi
              (π := fun s' : Fin Ccap => probProdPi (fun _ : Fin T₂ => (mkParPOVM (selRow o₁ s')).measure (ρ ⊗ᴹ^ 1))) s
              (E := fun y => ε < |((T₂ : ℝ)⁻¹ * ∑ t : Fin T₂, parPayoff nCol p.1 ia.2.val (eParOut (y t))) -
                ρ.exp_val (pauliHerm (L idx))|)]
            have hmean : probExpect ((mkParPOVM (selRow o₁ s)).measure (ρ ⊗ᴹ^ 1))
                (fun y => parPayoff nCol p.1 ia.2.val (eParOut y)) = ρ.exp_val (pauliHerm (L idx)) := by
              dsimp only [mkParPOVM]
              rw [povmSingleCopy_measure, probExpect_povmReindexOut _ eParOut ρ _, povmBlockCol_expect, hsel]
              rfl
            have hmono := probEvent_mono (probProdPi fun _ : Fin T₂ => (mkParPOVM (selRow o₁ s)).measure (ρ ⊗ᴹ^ 1))
              (fun y (hy : ε < |((T₂ : ℝ)⁻¹ * ∑ t : Fin T₂, parPayoff nCol p.1 ia.2.val (eParOut (y t))) -
                ρ.exp_val (pauliHerm (L idx))|) => le_of_lt hy)
            have hμ : (T₂ : ℝ)⁻¹ * ∑ _t : Fin T₂,
                probExpect ((mkParPOVM (selRow o₁ s)).measure (ρ ⊗ᴹ^ 1))
                  (fun y => parPayoff nCol p.1 ia.2.val (eParOut y)) = ρ.exp_val (pauliHerm (L idx)) := by
              have hTp : (0 : ℝ) < (T₂ : ℝ) := Nat.cast_pos.mpr hT₂_pos
              simp [hmean, Finset.sum_const, Finset.card_univ, inv_mul_cancel_left₀ hTp.ne']
            have hh := hoeffding_avg hT₂_pos (fun _ : Fin T₂ => (mkParPOVM (selRow o₁ s)).measure (ρ ⊗ᴹ^ 1))
              (fun _ y => parPayoff nCol p.1 ia.2.val (eParOut y))
              (a := -1) (b := 1) (by norm_num)
              (fun _ y => parPayoff_bounds nCol p.1 ia.2.val (eParOut y)) hε0.le
            simp only [hμ] at hh
            have hT₂_ge : (2 / ε ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / (δ / 2)) ≤ (T₂ : ℝ) :=
              (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
            have harg : -2 * (T₂ : ℝ) * ε ^ 2 / (1 - -1) ^ 2 ≤ Real.log ((δ / 2) / (2 * ((n * n : ℕ) : ℝ))) := by
              have hneg : Real.log ((δ / 2) / (2 * ((n * n : ℕ) : ℝ))) =
                  -Real.log (2 * ((n * n : ℕ) : ℝ) / (δ / 2)) := by
                rw [← Real.log_inv, inv_div]
              rw [hneg]
              have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
              have hmul := mul_le_mul_of_nonneg_right hT₂_ge hε2.le
              have hlhs : (2 / ε ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / (δ / 2)) * ε ^ 2 =
                  2 * Real.log (2 * ((n * n : ℕ) : ℝ) / (δ / 2)) := by field_simp [hε2.ne']
              linarith only [hmul, hlhs]
            have hexp_le : 2 * Real.exp (-2 * (T₂ : ℝ) * ε ^ 2 / (1 - -1) ^ 2) ≤ (δ / 2) / ((n * n : ℕ) : ℝ) := by
              calc 2 * Real.exp (-2 * (T₂ : ℝ) * ε ^ 2 / (1 - -1) ^ 2)
                  ≤ 2 * Real.exp (Real.log ((δ / 2) / (2 * ((n * n : ℕ) : ℝ)))) :=
                    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
                _ = 2 * ((δ / 2) / (2 * ((n * n : ℕ) : ℝ))) := by rw [Real.exp_log (by positivity)]
                _ = (δ / 2) / ((n * n : ℕ) : ℝ) := by field_simp [hnn_pos.ne']
            exact hmono.trans (hh.trans hexp_le)
          · have h0 : probEvent π₂ (fun _ => False) = 0 := by simp [probEvent_eq_expect, probExpect_const]
            rw [probEvent_congr π₂ (E₂ := fun _ => False) (fun _ => ⟨fun ⟨h, _⟩ => hex h, False.elim⟩), h0]
            positivity
        have hunion : probEvent π₂ (fun o₂ => ∃ idx : Fin (n * n), Bad₂ idx o₂) ≤ δ / 2 := by
          calc probEvent π₂ (fun o₂ => ∃ idx : Fin (n * n), Bad₂ idx o₂)
              ≤ ∑ idx : Fin (n * n), probEvent π₂ (Bad₂ idx) := probEvent_exists_le_sum π₂ Bad₂
            _ ≤ ∑ _idx : Fin (n * n), ((δ / 2) / ((n * n : ℕ) : ℝ)) := Finset.sum_le_sum fun idx _ => hper idx
            _ = δ / 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                exact mul_div_cancel₀ _ hnn_pos.ne'
        linarith only [hunion]
      have hsub : probEvent (probBind (P₁.protocolLaw ρ) (fun o₁ => (P₂ o₁).protocolLaw ρ))
            (fun p => Good₁ p.1 ∧ Good₂ p.1 p.2) ≤
          probEvent (probBind (P₁.protocolLaw ρ) (fun o₁ => (P₂ o₁).protocolLaw ρ))
            (fun p => pauliEstSuccess L ε ρ (post p)) :=
        probEvent_mono _ fun ⟨o₁, o₂⟩ ⟨h1, h2⟩ => himp o₁ o₂ h1 h2
      have hprod_lb : (1 - δ / 2) * (1 - δ / 2) ≤
          probEvent (probBind (P₁.protocolLaw ρ) (fun o₁ => (P₂ o₁).protocolLaw ρ))
            (fun p => Good₁ p.1 ∧ Good₂ p.1 p.2) := by
        rw [probEvent_eq_expect, probExpect_bind]
        have hinner : ∀ o₁, (if Good₁ o₁ then (1 : ℝ) else 0) * (1 - δ / 2) ≤
            probExpect ((P₂ o₁).protocolLaw ρ) (fun o₂ => if Good₁ o₁ ∧ Good₂ o₁ o₂ then (1 : ℝ) else 0) := by
          intro o₁
          by_cases h1 : Good₁ o₁
          · simp only [h1, true_and, ↓reduceIte, one_mul]
            simpa [probEvent_eq_expect] using hG₂_prob o₁
          · simp [h1, probExpect_const]
        calc (1 - δ / 2) * (1 - δ / 2)
            ≤ probEvent (P₁.protocolLaw ρ) Good₁ * (1 - δ / 2) :=
              mul_le_mul_of_nonneg_right hG₁_prob (by linarith only [hδ1])
          _ = probExpect (P₁.protocolLaw ρ) (fun o₁ => (if Good₁ o₁ then (1 : ℝ) else 0) * (1 - δ / 2)) := by
              rw [probEvent_eq_expect, show (fun o₁ => (if Good₁ o₁ then (1 : ℝ) else 0) * (1 - δ / 2)) =
                fun o₁ => (1 - δ / 2) * (if Good₁ o₁ then (1 : ℝ) else 0) by funext _; ring,
                probExpect_smul, mul_comm]
          _ ≤ probExpect (P₁.protocolLaw ρ)
                (fun o₁ => probExpect ((P₂ o₁).protocolLaw ρ)
                  (fun o₂ => if Good₁ o₁ ∧ Good₂ o₁ o₂ then (1 : ℝ) else 0)) :=
              probExpect_mono _ hinner
      have hsq : 1 - δ ≤ (1 - δ / 2) * (1 - δ / 2) := by nlinarith only [hδ0]
      linarith only [hsub, hprod_lb, hsq]
    · rw [hmap.2, hbind.2, hP₁.2]
      simp_rw [(hP₂ _).2, probExpect_const]
      have hε4 : (256 : ℝ) ≤ ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ) := by nlinarith only [hε2_ge16]
      have h1le2 : 1 ≤ ε ^ (-2 : ℤ) * paperLog ((n : ℝ) / δ) := by nlinarith only [hε2_ge16, hp_ge1]
      have h1le4 : 1 ≤ (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ) := by nlinarith only [hε4, hp_ge1]
      have hT₁_le : (T₁ : ℝ) ≤ 130 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ) := by
        dsimp only [T₁]
        rw [Nat.cast_max, Nat.cast_one]
        apply max_le
        · linarith only [h1le4]
        · have hnn : 0 ≤ (2 / (ε ^ 2 / 4) ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / (δ / 2)) :=
            mul_nonneg (by positivity) (Real.log_nonneg (by
              rw [one_le_div (by positivity)]
              have : (16 : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast (show 16 ≤ n * n by nlinarith only [hn])
              linarith only [this, hδ1]))
          have hceil := (Nat.ceil_lt_add_one hnn).le
          have hcoeff : 2 / (ε ^ 2 / 4) ^ 2 = 32 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) := by
            rw [← hε2_eq]; field_simp [hε0.ne']; ring
          rw [hcoeff] at hceil ⊢
          have hmul := mul_le_mul_of_nonneg_left hlog4n2
            (show (0 : ℝ) ≤ 32 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) by linarith only [hε4])
          have hmul' : 32 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * Real.log (2 * ((n * n : ℕ) : ℝ) / (δ / 2)) ≤
              128 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ) := by
            linarith only [hmul, show 32 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * (4 * paperLog ((n : ℝ) / δ)) =
              128 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ) by ring]
          linarith only [hceil, hmul', h1le4]
      have hT₂_le : (T₂ : ℝ) ≤ 9 * ε ^ (-2 : ℤ) * paperLog ((n : ℝ) / δ) := by
        dsimp only [T₂]
        rw [Nat.cast_max, Nat.cast_one]
        apply max_le
        · linarith only [h1le2]
        · have hnn : 0 ≤ (2 / ε ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / (δ / 2)) :=
            mul_nonneg (by positivity) (Real.log_nonneg (by
              rw [one_le_div (by positivity)]
              have : (16 : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast (show 16 ≤ n * n by nlinarith only [hn])
              linarith only [this, hδ1]))
          have hceil := (Nat.ceil_lt_add_one hnn).le
          have h2eq : 2 / ε ^ 2 = 2 * ε ^ (-2 : ℤ) := by rw [← hε2_eq]; ring
          rw [h2eq] at hceil ⊢
          have hmul := mul_le_mul_of_nonneg_left hlog4n2 (show (0 : ℝ) ≤ 2 * ε ^ (-2 : ℤ) by linarith only [hε2_ge16])
          have hmul' : 2 * ε ^ (-2 : ℤ) * Real.log (2 * ((n * n : ℕ) : ℝ) / (δ / 2)) ≤
              8 * ε ^ (-2 : ℤ) * paperLog ((n : ℝ) / δ) := by
            linarith only [hmul, show 2 * ε ^ (-2 : ℤ) * (4 * paperLog ((n : ℝ) / δ)) =
              8 * ε ^ (-2 : ℤ) * paperLog ((n : ℝ) / δ) by ring]
          linarith only [hceil, hmul', h1le2]
      have hCcap_le : (Ccap : ℝ) ≤ 4 * ε ^ (-2 : ℤ) := by
        have hfl : (Ccap : ℝ) ≤ 4 / ε ^ 2 := Nat.floor_le (by positivity)
        have h4eq : 4 / ε ^ 2 = 4 * ε ^ (-2 : ℤ) := by rw [← hε2_eq]; ring
        linarith only [hfl, h4eq]
      have hprod2 : (Ccap : ℝ) * (T₂ : ℝ) ≤ 36 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ) := by
        have h1 := mul_le_mul hCcap_le hT₂_le (Nat.cast_nonneg T₂) (by linarith only [hε2_ge16])
        have hrew : (4 * ε ^ (-2 : ℤ)) * (9 * ε ^ (-2 : ℤ) * paperLog ((n : ℝ) / δ)) =
            36 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ) := by ring
        linarith only [h1, hrew]
      push_cast
      have hrew_all : 400 * ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ) * paperLog ((n : ℝ) / δ) =
          400 * (ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ) := by ring
      linarith only [hT₁_le, hprod2, h1le4, hrew_all]

private lemma threeBounds_adaptive_pairs_lb (n : ℕ) (hn : 16 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) :
    let q := Nat.sqrt n / 2
    let nCol := Nat.clog 2 n
    let nTot := (∑ r : Fin (q + 1), (threeBoundsMs n r + 1) / 2) + nCol
    ∃ (Msub : ℕ) (ρs : (Fin Msub → Bool) → MState (QubitVec nTot)),
      (∀ s₁ s₂ Q, |(ρs s₁).exp_val (pauliHerm Q)| = |(ρs s₂).exp_val (pauliHerm Q)|) ∧
      ∀ prot : AdaptiveBatchProtocol (QubitVec nTot) (Fin (n * n) → ℝ) 2,
        (∀ s, 1 - δ ≤ @protocolEventProb _ _ _ _ 2 prot (ρs s)
          (pauliEstSuccess (threeBoundsList n hn) ε (ρs s)) (Classical.decPred _)) →
        ∃ s, (1 / (10 ^ 10 : ℝ)) * ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) *
          paperLog ((n : ℝ) / δ) ≤ prot.expectedCopies (ρs s) := by
  intro q nCol nTot
  obtain ⟨hq2, h4q2, hnq6, _, _, _, _⟩ := threeBounds_params hn
  have hq2' : 2 ≤ q := hq2
  have h4q2' : 4 * q ^ 2 ≤ n := h4q2
  have hnq6' : n ≤ q ^ 6 := hnq6
  let ms := threeBoundsMs n
  have hms_def : ∀ r : Fin (q + 1), ms r = if r.val < q then 2 * q else n - 2 * q ^ 2 := fun _ => rfl
  let qs : Fin (q + 1) → ℕ := fun r => (ms r + 1) / 2
  let eRow := threeBoundsRowEquiv n hn
  let L := threeBoundsList n hn
  have hε2_eq : 1 / ε ^ 2 = ε ^ (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast, one_div]
  have hε2_ge16 : (16 : ℝ) ≤ ε ^ (-2 : ℤ) := by
    rw [← hε2_eq, le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith only [hε0, hε1]
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnd48 : (48 : ℝ) ≤ (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; linarith only [hn16, hδ1]
  let dNat : ℕ := min (n - 2 * q ^ 2) (Nat.floor (1 / (16 * ε ^ 2)))
  have h16_ge : (1 : ℝ) ≤ 1 / (16 * ε ^ 2) := by
    rw [one_le_div (by positivity)]; nlinarith only [hε0, hε1]
  have hfl_ge1 : 1 ≤ Nat.floor (1 / (16 * ε ^ 2)) := Nat.le_floor (by simpa using h16_ge)
  have hq2pos : 1 ≤ q ^ 2 := by nlinarith only [hq2']
  have hd_ge1 : 1 ≤ dNat := le_min (by omega) hfl_ge1
  have hd_big : dNat ≤ n - 2 * q ^ 2 := min_le_left _ _
  have hdb_single : (dNat : ℝ) * (2 * ε) ^ 2 ≤ 1 / 4 := by
    have hfl : (Nat.floor (1 / (16 * ε ^ 2)) : ℝ) ≤ 1 / (16 * ε ^ 2) := Nat.floor_le (by positivity)
    have hd_le : (dNat : ℝ) ≤ 1 / (16 * ε ^ 2) :=
      (by exact_mod_cast min_le_right _ _ : (dNat : ℝ) ≤ _).trans hfl
    have hmul := mul_le_mul_of_nonneg_right hd_le (show (0 : ℝ) ≤ (2 * ε) ^ 2 by positivity)
    have hsimp : (1 / (16 * ε ^ 2)) * (2 * ε) ^ 2 = 1 / 4 := by field_simp [hε0.ne']; ring
    linarith only [hmul, hsimp]
  have hd_lb : (1 / 32 : ℝ) * min (n : ℝ) (ε ^ (-2 : ℤ)) ≤ (dNat : ℝ) := by
    have hfl_ge : (1 / 32 : ℝ) * ε ^ (-2 : ℤ) ≤ (Nat.floor (1 / (16 * ε ^ 2)) : ℝ) := by
      have h1 := Nat.lt_floor_add_one (1 / (16 * ε ^ 2))
      have h2 : (1 : ℝ) ≤ (Nat.floor (1 / (16 * ε ^ 2)) : ℝ) := by exact_mod_cast hfl_ge1
      have h16eq : 1 / (16 * ε ^ 2) = (1 / 16 : ℝ) * ε ^ (-2 : ℤ) := by rw [← hε2_eq]; ring
      linarith only [h1, h2, h16eq]
    have hbig_ge : (n : ℝ) / 2 ≤ ((n - 2 * q ^ 2 : ℕ) : ℝ) := by
      have hnat : n ≤ 2 * (n - 2 * q ^ 2) := by omega
      have hr : (n : ℝ) ≤ 2 * ((n - 2 * q ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [hr]
    dsimp only [dNat]
    rw [Nat.cast_min]
    apply le_min
    · have : min (n : ℝ) (ε ^ (-2 : ℤ)) ≤ (n : ℝ) := min_le_left _ _
      linarith only [this, hbig_ge, hn16]
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans hfl_ge
  have hlog_q : (1 / 12 : ℝ) * paperLog ((n : ℝ) / δ) ≤ Real.log ((q : ℝ) / δ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hpow : (n : ℝ) / δ ≤ ((q : ℝ) / δ) ^ 6 := by
      have hn_le_q6 : (n : ℝ) ≤ (q : ℝ) ^ 6 := by exact_mod_cast hnq6'
      have hδ5 : δ ^ 5 ≤ 1 := pow_le_one₀ hδ0.le (by linarith only [hδ1])
      have hrew : ((q : ℝ) / δ) ^ 6 = ((q : ℝ) ^ 6 / δ) * (1 / δ ^ 5) := by field_simp [hδ0.ne']
      rw [hrew]
      have h1 : (n : ℝ) / δ ≤ (q : ℝ) ^ 6 / δ := div_le_div_of_nonneg_right hn_le_q6 hδ0.le
      have h2 : 1 ≤ 1 / δ ^ 5 := (one_le_div (by positivity)).mpr hδ5
      nlinarith only [h1, h2, show (0 : ℝ) ≤ (q : ℝ) ^ 6 / δ by positivity]
    have hlog6 := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog6
    have hhalf := half_paperLog_le_log (by linarith only [hnd48] : (2 : ℝ) ≤ (n : ℝ) / δ)
    norm_num at hlog6
    linarith only [hlog6, hhalf]
  let eTot : ((Σ r : Fin (q + 1), Fin (qs r)) ⊕ Fin nCol) ≃ Fin nTot :=
    (Equiv.sumCongr (finSumEquiv qs).symm (Equiv.refl _)).trans finSumFinEquiv
  have hconst_combine : ∀ (M' : ℕ), q ≤ M' →
      (1 / (10 ^ 10 : ℝ)) * ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ) ≤
      (1 / (216 * 8896 : ℝ)) * (dNat : ℝ) * Real.log ((M' : ℝ) / δ) /
        ((2 * ε) ^ 2 * min ((2 : ℕ) : ℝ) (dNat : ℝ)) := by
    intro M' hqM'
    have hlog_M' : (1 / 12 : ℝ) * paperLog ((n : ℝ) / δ) ≤ Real.log ((M' : ℝ) / δ) :=
      hlog_q.trans (Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast hqM') hδ0.le))
    have hd_pos : (0 : ℝ) < (dNat : ℝ) := by positivity
    have hp_pos : 0 < paperLog ((n : ℝ) / δ) := paperLog_pos _
    have hmin_pos : 0 < min ((2 : ℕ) : ℝ) (dNat : ℝ) := lt_min (by positivity) hd_pos
    have hmin_le2 : min ((2 : ℕ) : ℝ) (dNat : ℝ) ≤ 2 := (min_le_left _ _).trans_eq Nat.cast_ofNat
    have hstep1 : (1 / (8 * 216 * 8896 : ℝ)) * ε ^ (-2 : ℤ) * (dNat : ℝ) * Real.log ((M' : ℝ) / δ) ≤
        (1 / (216 * 8896 : ℝ)) * (dNat : ℝ) * Real.log ((M' : ℝ) / δ) /
          ((2 * ε) ^ 2 * min ((2 : ℕ) : ℝ) (dNat : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hlog_nn : 0 ≤ Real.log ((M' : ℝ) / δ) := le_trans (mul_nonneg (by norm_num) hp_pos.le) hlog_M'
      have hlhs : (1 / (8 * 216 * 8896 : ℝ)) * ε ^ (-2 : ℤ) * (dNat : ℝ) * Real.log ((M' : ℝ) / δ) *
          ((2 * ε) ^ 2 * min ((2 : ℕ) : ℝ) (dNat : ℝ)) =
          (1 / (216 * 8896 : ℝ)) * (dNat : ℝ) * Real.log ((M' : ℝ) / δ) *
            (min ((2 : ℕ) : ℝ) (dNat : ℝ) / 2) := by
        rw [← hε2_eq]; field_simp [hε0.ne']; ring
      rw [hlhs]
      have hfac : min ((2 : ℕ) : ℝ) (dNat : ℝ) / 2 ≤ 1 := by
        rw [div_le_one (by norm_num)]; exact hmin_le2
      nlinarith only [hfac, show 0 ≤ (1 / (216 * 8896 : ℝ)) * (dNat : ℝ) * Real.log ((M' : ℝ) / δ) by positivity]
    have hε2_pos : 0 < ε ^ (-2 : ℤ) := by linarith only [hε2_ge16]
    have hmin_nn : 0 ≤ min (n : ℝ) (ε ^ (-2 : ℤ)) := le_min (by positivity) hε2_pos.le
    have hstep2 : (1 / (8 * 216 * 8896 : ℝ)) * ε ^ (-2 : ℤ) *
          ((1 / 32 : ℝ) * min (n : ℝ) (ε ^ (-2 : ℤ))) * ((1 / 12 : ℝ) * paperLog ((n : ℝ) / δ)) ≤
        (1 / (8 * 216 * 8896 : ℝ)) * ε ^ (-2 : ℤ) * (dNat : ℝ) * Real.log ((M' : ℝ) / δ) := by
      gcongr
    have hconst : (1 / (10 ^ 10 : ℝ)) ≤ (1 / (8 * 216 * 8896 : ℝ)) * (1 / 32) * (1 / 12) := by norm_num
    have hfac_nn : 0 ≤ ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ) :=
      mul_nonneg (mul_nonneg hε2_pos.le hmin_nn) hp_pos.le
    calc (1 / (10 ^ 10 : ℝ)) * ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ)
        = (1 / (10 ^ 10 : ℝ)) * (ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ)) := by ring
      _ ≤ ((1 / (8 * 216 * 8896 : ℝ)) * (1 / 32) * (1 / 12)) *
          (ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_right hconst hfac_nn
      _ = (1 / (8 * 216 * 8896 : ℝ)) * ε ^ (-2 : ℤ) *
          ((1 / 32 : ℝ) * min (n : ℝ) (ε ^ (-2 : ℤ))) * ((1 / 12 : ℝ) * paperLog ((n : ℝ) / δ)) := by ring
      _ ≤ _ := hstep2.trans hstep1
  by_cases hd_small : dNat ≤ 2 * q
  · -- Subcase A (`dNat ≤ 2 q`): use first `dNat` rows of all `q` small blocks in column `0` (`I`).
    let msSub : Fin q → ℕ := fun _ => dNat
    let qsSub : Fin q → ℕ := fun _ => (dNat + 1) / 2
    have hqsSub_le : (dNat + 1) / 2 ≤ q := by omega
    let isAct : Fin nTot → Prop := fun idx =>
      match eTot.symm idx with
      | Sum.inl ⟨r, k⟩ => r.val < q ∧ k.val < (dNat + 1) / 2
      | Sum.inr _ => False
    let _ : DecidablePred isAct := Classical.decPred isAct
    let nExtraSub : ℕ := Fintype.card {idx : Fin nTot // ¬ isAct idx}
    have hms_small : ∀ r : Fin q, ms r.castSucc = 2 * q := fun r => by
      rw [hms_def]; simp [r.isLt]
    have hqs_small : ∀ r : Fin q, qs r.castSucc = q := fun r => by
      dsimp only [qs]; rw [hms_small r]; omega
    let toAct : (Σ r : Fin q, Fin (qsSub r)) → {idx : Fin nTot // isAct idx} := fun ⟨r, k⟩ =>
      ⟨eTot (Sum.inl ⟨r.castSucc, ⟨k.val, by rw [hqs_small r]; have := k.isLt; dsimp only [qsSub] at this; omega⟩⟩), by
        simp only [isAct, Equiv.symm_apply_apply]; exact ⟨r.isLt, k.isLt⟩⟩
    let invAct : {idx : Fin nTot // isAct idx} → (Σ r : Fin q, Fin (qsSub r)) := fun ⟨idx, hidx⟩ =>
      match he : eTot.symm idx with
      | Sum.inl ⟨r, k⟩ =>
          have h' : r.val < q ∧ k.val < (dNat + 1) / 2 := by simpa [isAct, he] using hidx
          ⟨⟨r.val, h'.1⟩, ⟨k.val, h'.2⟩⟩
      | Sum.inr c => False.elim (by simp [isAct, he] at hidx)
    have hinvAct : ∀ (idx : Fin nTot) (hidx : isAct idx) (r : Fin (q + 1)) (k : Fin (qs r))
        (he : eTot.symm idx = Sum.inl ⟨r, k⟩),
        invAct ⟨idx, hidx⟩ =
          ⟨⟨r.val, (by simpa [isAct, he] using hidx : r.val < q ∧ k.val < (dNat + 1) / 2).1⟩,
           ⟨k.val, (by simpa [isAct, he] using hidx : r.val < q ∧ k.val < (dNat + 1) / 2).2⟩⟩ := by
      intro idx hidx r k he
      dsimp only [invAct]
      split
      · rename_i r' k' he'
        rw [he] at he'
        cases he'; rfl
      · rename_i c he'
        rw [he] at he'
        cases he'
    let eAct : Fin (∑ r : Fin q, qsSub r) ≃ {idx : Fin nTot // isAct idx} :=
      (finSumEquiv qsSub).trans
        { toFun := toAct
          invFun := invAct
          left_inv := fun ⟨r, k⟩ => by
            dsimp only [toAct]
            rw [hinvAct _ (by simp only [isAct, Equiv.symm_apply_apply]; exact ⟨r.isLt, k.isLt⟩)
              r.castSucc ⟨k.val, by rw [hqs_small r]; have := k.isLt; dsimp only [qsSub] at this; omega⟩
              (Equiv.symm_apply_apply eTot _)]
            exact Sigma.ext (Fin.ext rfl) ((Fin.heq_ext_iff rfl).mpr rfl)
          right_inv := fun ⟨idx, hidx⟩ => by
            cases he : eTot.symm idx with
            | inr c => exact False.elim (by simp [isAct, he] at hidx)
            | inl rk =>
                rcases rk with ⟨r, k⟩
                rw [hinvAct idx hidx r k he]
                apply Subtype.ext
                dsimp only [toAct]
                have h' : r.val < q ∧ k.val < (dNat + 1) / 2 := by simpa [isAct, he] using hidx
                have hr : (⟨r.val, h'.1⟩ : Fin q).castSucc = r := Fin.ext rfl
                have heq : (⟨(⟨r.val, h'.1⟩ : Fin q).castSucc,
                    ⟨k.val, by rw [hqs_small ⟨r.val, h'.1⟩]; omega⟩⟩ : Σ r : Fin (q + 1), Fin (qs r)) =
                    ⟨r, k⟩ :=
                  Sigma.ext hr ((Fin.heq_ext_iff (congrArg qs hr)).mpr rfl)
                rw [heq, ← he, Equiv.apply_symm_apply] }
    let ePerm : Fin ((∑ r : Fin q, qsSub r) + nExtraSub) ≃ Fin nTot :=
      finSumFinEquiv.symm.trans <|
        (Equiv.sumCongr eAct (Fintype.equivFin {idx : Fin nTot // ¬ isAct idx}).symm).trans
          (Equiv.sumCompl isAct)
    let eQ : QubitVec ((∑ r : Fin q, qsSub r) + nExtraSub) ≃ QubitVec nTot :=
      Equiv.arrowCongr ePerm (Equiv.refl Qubit)
    let idxMap : Fin (∑ r : Fin q, msSub r) → Fin (n * n) := fun i =>
      let p := finSumEquiv msSub i
      have hlt : p.2.val < ms p.1.castSucc := by
        rw [hms_small p.1]; exact lt_of_lt_of_le p.2.isLt hd_small
      finProdFinEquiv (eRow.symm ⟨p.1.castSucc, ⟨p.2.val, hlt⟩⟩, ⟨0, by omega⟩)
    have hP_match : ∀ (i : Fin (∑ r : Fin q, msSub r)) (k : Fin ((∑ r : Fin q, qsSub r) + nExtraSub)),
        L (idxMap i) (ePerm k) = multiBlockPauli msSub nExtraSub i k := by
      intro i k
      rcases hp : finSumEquiv msSub i with ⟨r₂, j₂⟩
      have hj₂_lt : j₂.val < ms r₂.castSucc := by
        rw [hms_small r₂]; exact lt_of_lt_of_le j₂.isLt hd_small
      have hL_eq : L (idxMap i) =
          embedBlockPauli qs nCol r₂.castSucc (blockPauli (ms r₂.castSucc) ⟨j₂.val, hj₂_lt⟩) := by
        have hpair : (⟨(finSumEquiv msSub i).1.castSucc,
            ⟨(finSumEquiv msSub i).2.val, by
              rw [hms_small (finSumEquiv msSub i).1]
              exact lt_of_lt_of_le (finSumEquiv msSub i).2.isLt hd_small⟩⟩ :
            Σ r : Fin (q + 1), Fin (ms r)) = ⟨r₂.castSucc, ⟨j₂.val, hj₂_lt⟩⟩ := by
          refine Sigma.ext (congrArg (fun x => x.1.castSucc) hp) ?_
          refine (Fin.heq_ext_iff (congrArg (fun x => ms x.1.castSucc) hp)).mpr ?_
          exact congrArg (fun x => x.2.val) hp
        dsimp only [L, idxMap]
        rw [hpair, threeBoundsList_apply n hn r₂.castSucc ⟨j₂.val, hj₂_lt⟩ ⟨0, by omega⟩]
        exact embedBlockColPauli_id_col qs nCol r₂.castSucc _
      rw [hL_eq]
      unfold multiBlockPauli embedBlockPauli
      cases hk : finSumFinEquiv.symm k with
      | inl k₁ =>
          rcases hrk : finSumEquiv qsSub k₁ with ⟨r₁, k₁'⟩
          have hrk' : finSumEquiv (fun r => (msSub r + 1) / 2) k₁ = ⟨r₁, k₁'⟩ := hrk
          have hperm : ePerm k = eTot (Sum.inl ⟨r₁.castSucc, ⟨k₁'.val, by rw [hqs_small r₁]; have := k₁'.isLt; dsimp only [qsSub] at this; omega⟩⟩) := by
            have hact : (eAct k₁).1 = (toAct ⟨r₁, k₁'⟩).1 := by
              change (toAct ((finSumEquiv qsSub) k₁)).1 = (toAct ⟨r₁, k₁'⟩).1
              rw [hrk]
            simp [ePerm, hk, hact, toAct]
          rw [hperm]
          simp only [eTot, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply]
          rw [(finSumEquiv qs).apply_symm_apply, hrk', hp]
          dsimp only
          by_cases hr : r₁ = r₂
          · subst hr
            simp only [↓reduceDIte, blockPauli, majoranaPauli]
          · have hne : r₁.castSucc ≠ r₂.castSucc := fun h => hr (Fin.castSucc_injective q h)
            simp only [hr, hne, ↓reduceDIte]
      | inr k₂ =>
          have hnot : ¬ isAct (ePerm k) := by
            have hperm : ePerm k = ((Fintype.equivFin {idx : Fin nTot // ¬ isAct idx}).symm k₂).1 := by
              simp [ePerm, hk]
            rw [hperm]; exact ((Fintype.equivFin {idx : Fin nTot // ¬ isAct idx}).symm k₂).2
          cases he : eTot.symm (ePerm k) with
          | inr c =>
              have hfs : finSumFinEquiv.symm (ePerm k) = Sum.inr c := by
                have := congrArg eTot he
                rw [Equiv.apply_symm_apply] at this
                rw [this]; simp [eTot]
              rw [hfs]
          | inl rk =>
              rcases rk with ⟨r, j⟩
              have hfs : finSumFinEquiv.symm (ePerm k) = Sum.inl ((finSumEquiv qs).symm ⟨r, j⟩) := by
                have := congrArg eTot he
                rw [Equiv.apply_symm_apply] at this
                rw [this]; simp [eTot]
              rw [hfs]
              dsimp only
              rw [(finSumEquiv qs).apply_symm_apply]
              dsimp only
              by_cases hr : r = r₂.castSucc
              · subst hr
                have hge : (dNat + 1) / 2 ≤ j.val := by
                  simp only [isAct, he, Fin.val_castSucc, r₂.isLt, true_and, not_lt] at hnot
                  exact hnot
                have hgt : j₂.val / 2 < j.val := by
                  have : j₂.val < dNat := j₂.isLt; omega
                simp only [↓reduceDIte, blockPauli, majoranaPauli]
                have hne1 : ¬ j.val < j₂.val / 2 := by omega
                have hne2 : j.val ≠ j₂.val / 2 := by omega
                simp [hne1, hne2]
              · simp [hr]
    have hM'sum : ∑ r : Fin q, msSub r = q * dNat := by simp [msSub]
    have hM'2 : 2 ≤ ∑ r : Fin q, msSub r := by rw [hM'sum]; nlinarith only [hq2', hd_ge1]
    obtain ⟨hmag_sub, hlb_sub⟩ := multiBlock_sign_kl_lb (by omega : 1 ≤ q) msSub nExtraSub
      (fun _ => hd_ge1) (fun _ => le_rfl) hM'2 hε0 (fun _ => hdb_single) hδ0 (by linarith only [hδ1])
    obtain ⟨hmag_tot, htrans⟩ := transport_pauli_sign_lb eQ ePerm
      (fun x k => by simp [eQ]) (multiBlockPauli msSub nExtraSub) L idxMap hP_match
      (multiBlockSignState msSub nExtraSub (fun _ => hdb_single)) hmag_sub
    refine ⟨∑ r : Fin q, msSub r, fun s => (multiBlockSignState msSub nExtraSub (fun _ => hdb_single) s).relabel eQ.symm,
      hmag_tot, fun prot hsucc => ?_⟩
    obtain ⟨hsucc_sub, hcopy_sub⟩ := htrans prot ε δ hsucc
    obtain ⟨_, s₀, hs₀⟩ := hlb_sub 2 _ hsucc_sub
    refine ⟨s₀, ?_⟩
    rw [← hcopy_sub s₀]
    have hdiv : ((∑ r : Fin q, msSub r : ℕ) : ℝ) / (q : ℝ) = (dNat : ℝ) := by
      rw [hM'sum]; push_cast
      have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
      field_simp [hqpos.ne']
    rw [hdiv] at hs₀
    exact (hconst_combine (∑ r : Fin q, msSub r) (by rw [hM'sum]; nlinarith only [hq2', hd_ge1])).trans hs₀
  · -- Subcase B (`2 q < dNat`): use first `dNat` rows of the LARGE block `Fin.last q` alone!
    push Not at hd_small
    let msSub : Fin 1 → ℕ := fun _ => dNat
    let qsSub : Fin 1 → ℕ := fun _ => (dNat + 1) / 2
    have hms_big : ms (Fin.last q) = n - 2 * q ^ 2 := by rw [hms_def]; simp
    have hqs_big : qs (Fin.last q) = (n - 2 * q ^ 2 + 1) / 2 := by dsimp only [qs]; rw [hms_big]
    have hqsSub_le : (dNat + 1) / 2 ≤ qs (Fin.last q) := by rw [hqs_big]; omega
    let isAct : Fin nTot → Prop := fun idx =>
      match eTot.symm idx with
      | Sum.inl ⟨r, k⟩ => r = Fin.last q ∧ k.val < (dNat + 1) / 2
      | Sum.inr _ => False
    let _ : DecidablePred isAct := Classical.decPred isAct
    let nExtraSub : ℕ := Fintype.card {idx : Fin nTot // ¬ isAct idx}
    let eAct : Fin (∑ r : Fin 1, qsSub r) ≃ {idx : Fin nTot // isAct idx} :=
      (finSumEquiv qsSub).trans
        { toFun := fun ⟨_, k⟩ =>
            ⟨eTot (Sum.inl ⟨Fin.last q, ⟨k.val, lt_of_lt_of_le k.isLt hqsSub_le⟩⟩), by
              simp only [isAct, Equiv.symm_apply_apply]; exact ⟨trivial, k.isLt⟩⟩
          invFun := fun ⟨idx, hidx⟩ =>
            match he : eTot.symm idx with
            | Sum.inl ⟨r, k⟩ =>
                have h' : r = Fin.last q ∧ k.val < (dNat + 1) / 2 := by simpa [isAct, he] using hidx
                ⟨0, ⟨k.val, h'.2⟩⟩
            | Sum.inr c => False.elim (by simp [isAct, he] at hidx)
          left_inv := fun ⟨r, k⟩ => by
            fin_cases r
            dsimp only
            split
            · rename_i r' k' he
              rw [Equiv.symm_apply_apply] at he
              cases he; rfl
            · rename_i c he
              rw [Equiv.symm_apply_apply] at he
              cases he
          right_inv := fun ⟨idx, hidx⟩ => by
            apply Subtype.ext
            dsimp only
            split
            · rename_i r k he
              have h' : r = Fin.last q ∧ k.val < (dNat + 1) / 2 := by simpa [isAct, he] using hidx
              rcases h' with ⟨hr, _⟩
              subst hr
              have hidx_eq : eTot (Sum.inl ⟨Fin.last q, k⟩) = idx := by rw [← he, Equiv.apply_symm_apply]
              simpa using hidx_eq
            · rename_i c he
              simp [isAct, he] at hidx }
    let ePerm : Fin ((∑ r : Fin 1, qsSub r) + nExtraSub) ≃ Fin nTot :=
      finSumFinEquiv.symm.trans <|
        (Equiv.sumCongr eAct (Fintype.equivFin {idx : Fin nTot // ¬ isAct idx}).symm).trans
          (Equiv.sumCompl isAct)
    let eQ : QubitVec ((∑ r : Fin 1, qsSub r) + nExtraSub) ≃ QubitVec nTot :=
      Equiv.arrowCongr ePerm (Equiv.refl Qubit)
    let idxMap : Fin (∑ r : Fin 1, msSub r) → Fin (n * n) := fun i =>
      let p := finSumEquiv msSub i
      have hlt : p.2.val < ms (Fin.last q) := by rw [hms_big]; exact lt_of_lt_of_le p.2.isLt hd_big
      finProdFinEquiv (eRow.symm ⟨Fin.last q, ⟨p.2.val, hlt⟩⟩, ⟨0, by omega⟩)
    have hP_match : ∀ (i : Fin (∑ r : Fin 1, msSub r)) (k : Fin ((∑ r : Fin 1, qsSub r) + nExtraSub)),
        L (idxMap i) (ePerm k) = multiBlockPauli msSub nExtraSub i k := by
      intro i k
      rcases hp : finSumEquiv msSub i with ⟨r₂, j₂⟩
      have hj₂_lt : j₂.val < ms (Fin.last q) := by rw [hms_big]; exact lt_of_lt_of_le j₂.isLt hd_big
      have hL_eq : L (idxMap i) =
          embedBlockPauli qs nCol (Fin.last q) (blockPauli (ms (Fin.last q)) ⟨j₂.val, hj₂_lt⟩) := by
        have hfin : (⟨(finSumEquiv msSub i).2.val, by
            rw [hms_big]; exact lt_of_lt_of_le (finSumEquiv msSub i).2.isLt hd_big⟩ :
            Fin (ms (Fin.last q))) = ⟨j₂.val, hj₂_lt⟩ :=
          Fin.ext (congrArg (fun x => x.2.val) hp)
        dsimp only [L, idxMap]
        rw [hfin, threeBoundsList_apply n hn (Fin.last q) ⟨j₂.val, hj₂_lt⟩ ⟨0, by omega⟩]
        exact embedBlockColPauli_id_col qs nCol (Fin.last q) _
      rw [hL_eq]
      unfold multiBlockPauli embedBlockPauli
      cases hk : finSumFinEquiv.symm k with
      | inl k₁ =>
          rcases hrk : finSumEquiv qsSub k₁ with ⟨r₁, k₁'⟩
          have hrk' : finSumEquiv (fun r => (msSub r + 1) / 2) k₁ = ⟨r₁, k₁'⟩ := hrk
          have hr12 : r₁ = r₂ := Subsingleton.elim _ _
          subst hr12
          have hperm : ePerm k = eTot (Sum.inl ⟨Fin.last q, ⟨k₁'.val, lt_of_lt_of_le k₁'.isLt hqsSub_le⟩⟩) := by
            simp [ePerm, hk, eAct]
            exact congrArg (fun x => x.2.val) hrk
          rw [hperm]
          simp only [eTot, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply]
          rw [(finSumEquiv qs).apply_symm_apply, hrk', hp]
          simp only [↓reduceDIte, blockPauli, majoranaPauli]
      | inr k₂ =>
          have hnot : ¬ isAct (ePerm k) := by
            have hperm : ePerm k = ((Fintype.equivFin {idx : Fin nTot // ¬ isAct idx}).symm k₂).1 := by
              simp [ePerm, hk]
            rw [hperm]; exact ((Fintype.equivFin {idx : Fin nTot // ¬ isAct idx}).symm k₂).2
          cases he : eTot.symm (ePerm k) with
          | inr c =>
              have hfs : finSumFinEquiv.symm (ePerm k) = Sum.inr c := by
                have := congrArg eTot he
                rw [Equiv.apply_symm_apply] at this
                rw [this]; simp [eTot]
              rw [hfs]
          | inl rk =>
              rcases rk with ⟨r, j⟩
              have hfs : finSumFinEquiv.symm (ePerm k) = Sum.inl ((finSumEquiv qs).symm ⟨r, j⟩) := by
                have := congrArg eTot he
                rw [Equiv.apply_symm_apply] at this
                rw [this]; simp [eTot]
              rw [hfs]
              dsimp only
              rw [(finSumEquiv qs).apply_symm_apply]
              dsimp only
              by_cases hr : r = Fin.last q
              · subst hr
                have hge : (dNat + 1) / 2 ≤ j.val := by
                  simp only [isAct, he, true_and, not_lt] at hnot
                  exact hnot
                have hgt : j₂.val / 2 < j.val := by
                  have : j₂.val < dNat := j₂.isLt; omega
                simp only [↓reduceDIte, blockPauli, majoranaPauli]
                have hne1 : ¬ j.val < j₂.val / 2 := by omega
                have hne2 : j.val ≠ j₂.val / 2 := by omega
                simp [hne1, hne2]
              · simp [hr]
    have hM'sum : ∑ r : Fin 1, msSub r = dNat := by simp [msSub]
    have hM'2 : 2 ≤ ∑ r : Fin 1, msSub r := by rw [hM'sum]; omega
    obtain ⟨hmag_sub, hlb_sub⟩ := multiBlock_sign_kl_lb (by norm_num : 1 ≤ 1) msSub nExtraSub
      (fun _ => hd_ge1) (fun _ => le_rfl) hM'2 hε0 (fun _ => hdb_single) hδ0 (by linarith only [hδ1])
    obtain ⟨hmag_tot, htrans⟩ := transport_pauli_sign_lb eQ ePerm
      (fun x k => by simp [eQ]) (multiBlockPauli msSub nExtraSub) L idxMap hP_match
      (multiBlockSignState msSub nExtraSub (fun _ => hdb_single)) hmag_sub
    refine ⟨∑ r : Fin 1, msSub r, fun s => (multiBlockSignState msSub nExtraSub (fun _ => hdb_single) s).relabel eQ.symm,
      hmag_tot, fun prot hsucc => ?_⟩
    obtain ⟨hsucc_sub, hcopy_sub⟩ := htrans prot ε δ hsucc
    obtain ⟨_, s₀, hs₀⟩ := hlb_sub 2 _ hsucc_sub
    refine ⟨s₀, ?_⟩
    rw [← hcopy_sub s₀]
    have hdiv : ((∑ r : Fin 1, msSub r : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = (dNat : ℝ) := by
      rw [hM'sum]; simp
    rw [hdiv] at hs₀
    exact (hconst_combine (∑ r : Fin 1, msSub r) (by rw [hM'sum]; omega)).trans hs₀

private lemma threeBounds_singles_nonadaptive_lb (n : ℕ) (hn : 16 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) :
    let q := Nat.sqrt n / 2
    let nCol := Nat.clog 2 n
    let nTot := (∑ r : Fin (q + 1), (threeBoundsMs n r + 1) / 2) + nCol
    (∀ prot : AdaptiveBatchProtocol (QubitVec nTot) (Fin (n * n) → ℝ) 1,
      (∀ ρ : MState (QubitVec nTot),
        1 - δ ≤ @protocolEventProb _ _ _ _ 1 prot ρ
          (pauliEstSuccess (threeBoundsList n hn) ε ρ) (Classical.decPred _)) →
      ∃ ρ : MState (QubitVec nTot),
        (1 / (2 * 10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤ prot.expectedCopies ρ) ∧
    (∀ prot : AdaptiveBatchProtocol (QubitVec nTot) (Fin (n * n) → ℝ) 2,
      IsNonadaptive prot →
      (∀ ρ : MState (QubitVec nTot),
        1 - δ ≤ @protocolEventProb _ _ _ _ 2 prot ρ
          (pauliEstSuccess (threeBoundsList n hn) ε ρ) (Classical.decPred _)) →
      ∃ ρ : MState (QubitVec nTot),
        (1 / (2 * 10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤ prot.expectedCopies ρ) := by
  intro q nCol nTot
  obtain ⟨hq2, h4q2, _, _, _, _, _⟩ := threeBounds_params hn
  have hq2' : 2 ≤ q := hq2
  have h4q2' : 4 * q ^ 2 ≤ n := h4q2
  let ms := threeBoundsMs n
  have hms_def : ∀ r : Fin (q + 1), ms r = if r.val < q then 2 * q else n - 2 * q ^ 2 := fun _ => rfl
  let qs : Fin (q + 1) → ℕ := fun r => (ms r + 1) / 2
  let eRow := threeBoundsRowEquiv n hn
  let L := threeBoundsList n hn
  let mBig : ℕ := n - 2 * q ^ 2
  have hmBig_ge : n ≤ 2 * mBig := by dsimp only [mBig]; omega
  have hms_big : ms (Fin.last q) = mBig := by rw [hms_def]; simp [mBig]
  have hqs_big : qs (Fin.last q) = (mBig + 1) / 2 := by dsimp only [qs]; rw [hms_big]
  let eTot : ((Σ r : Fin (q + 1), Fin (qs r)) ⊕ Fin nCol) ≃ Fin nTot :=
    (Equiv.sumCongr (finSumEquiv qs).symm (Equiv.refl _)).trans finSumFinEquiv
  let isBig : Fin nTot → Prop := fun idx =>
    match eTot.symm idx with
    | Sum.inl ⟨r, _⟩ => r = Fin.last q
    | Sum.inr _ => False
  let _ : DecidablePred isBig := Classical.decPred isBig
  let nRest : ℕ := Fintype.card {idx : Fin nTot // ¬ isBig idx}
  let toBig : Fin ((mBig + 1) / 2) → {idx : Fin nTot // isBig idx} := fun k =>
    ⟨eTot (Sum.inl ⟨Fin.last q, ⟨k.val, by rw [hqs_big]; exact k.isLt⟩⟩), by simp [isBig]⟩
  let invBig : {idx : Fin nTot // isBig idx} → Fin ((mBig + 1) / 2) := fun ⟨idx, hidx⟩ =>
    match he : eTot.symm idx with
    | Sum.inl ⟨r, k⟩ =>
        have hr : r = Fin.last q := by simpa [isBig, he] using hidx
        ⟨k.val, by rw [← hqs_big, ← hr]; exact k.isLt⟩
    | Sum.inr c => False.elim (by simp [isBig, he] at hidx)
  have hinvBig : ∀ (idx : Fin nTot) (hidx : isBig idx) (r : Fin (q + 1)) (k : Fin (qs r))
      (he : eTot.symm idx = Sum.inl ⟨r, k⟩),
      invBig ⟨idx, hidx⟩ =
        ⟨k.val, by
          have hr : r = Fin.last q := by simpa [isBig, he] using hidx
          rw [← hqs_big, ← hr]; exact k.isLt⟩ := by
    intro idx hidx r k he
    dsimp only [invBig]
    split
    · rename_i r' k' he'
      rw [he] at he'
      cases he'; rfl
    · rename_i c he'
      rw [he] at he'
      cases he'
  let eBig : Fin ((mBig + 1) / 2) ≃ {idx : Fin nTot // isBig idx} :=
    { toFun := toBig
      invFun := invBig
      left_inv := fun k => by
        dsimp only [toBig]
        rw [hinvBig _ (by simp [isBig]) (Fin.last q) ⟨k.val, by rw [hqs_big]; exact k.isLt⟩
          (Equiv.symm_apply_apply eTot _)]
      right_inv := fun ⟨idx, hidx⟩ => by
        cases he : eTot.symm idx with
        | inr c => exact False.elim (by simp [isBig, he] at hidx)
        | inl rk =>
            rcases rk with ⟨r, k⟩
            rw [hinvBig idx hidx r k he]
            apply Subtype.ext
            dsimp only [toBig]
            have hr : r = Fin.last q := by simpa [isBig, he] using hidx
            subst hr
            rw [Fin.eta, ← he, Equiv.apply_symm_apply] }
  let ePerm : (Fin ((mBig + 1) / 2) ⊕ Fin nRest) ≃ Fin nTot :=
    (Equiv.sumCongr eBig (Fintype.equivFin {idx : Fin nTot // ¬ isBig idx}).symm).trans
      (Equiv.sumCompl isBig)
  let eQ : (QubitVec ((mBig + 1) / 2) × QubitVec nRest) ≃ QubitVec nTot :=
    (Equiv.sumArrowEquivProdArrow _ _ Qubit).symm.trans (Equiv.arrowCongr ePerm (Equiv.refl Qubit))
  let idxMap : Fin mBig → Fin (n * n) := fun j =>
    finProdFinEquiv (eRow.symm ⟨Fin.last q, ⟨j.val, by change j.val < ms (Fin.last q); rw [hms_big]; exact j.isLt⟩⟩, ⟨0, by omega⟩)
  have hexp_big : ∀ (ρ : MState (QubitVec ((mBig + 1) / 2))) (j : Fin mBig),
      ((ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).relabel eQ.symm).exp_val (pauliHerm (threeBoundsList n hn (idxMap j))) =
        ρ.exp_val (pauliHerm (blockPauli mBig j)) := by
    intro ρ j
    have hj_lt : j.val < ms (Fin.last q) := by rw [hms_big]; exact j.isLt
    have hL_eq : threeBoundsList n hn (idxMap j) =
        embedBlockPauli qs nCol (Fin.last q) (blockPauli (ms (Fin.last q)) ⟨j.val, hj_lt⟩) := by
      dsimp only [idxMap]
      rw [threeBoundsList_apply n hn (Fin.last q) ⟨j.val, hj_lt⟩ ⟨0, by omega⟩]
      exact embedBlockColPauli_id_col qs nCol (Fin.last q) _
    have hQ_sub : (pauliMat (threeBoundsList n hn (idxMap j))).submatrix eQ eQ =
        pauliMat (blockPauli mBig j) ⊗ₖ (1 : Matrix (QubitVec nRest) (QubitVec nRest) ℂ) := by
      ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
      simp only [Matrix.submatrix_apply, pauliMat_apply, Matrix.kroneckerMap_apply]
      rw [← Equiv.prod_comp ePerm, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        have hx : eQ (x₁, x₂) (ePerm (Sum.inl k)) = x₁ k := by simp [eQ]
        have hy : eQ (y₁, y₂) (ePerm (Sum.inl k)) = y₁ k := by simp [eQ]
        rw [hx, hy, hL_eq]
        unfold embedBlockPauli
        have hfs : finSumFinEquiv.symm (ePerm (Sum.inl k)) =
            Sum.inl ((finSumEquiv qs).symm ⟨Fin.last q, ⟨k.val, by rw [hqs_big]; exact k.isLt⟩⟩) := by
          simp [ePerm, eBig, toBig, eTot]
        rw [hfs]
        dsimp only
        rw [(finSumEquiv qs).apply_symm_apply]
        dsimp only
        simp only [↓reduceDIte, blockPauli, majoranaPauli]
      · have hI : ∀ k : Fin nRest, threeBoundsList n hn (idxMap j) (ePerm (Sum.inr k)) = .I := by
          intro k
          have hnot : ¬ isBig (ePerm (Sum.inr k)) := by
            have hperm : ePerm (Sum.inr k) = ((Fintype.equivFin {idx : Fin nTot // ¬ isBig idx}).symm k).1 := by
              simp [ePerm]
            rw [hperm]; exact ((Fintype.equivFin {idx : Fin nTot // ¬ isBig idx}).symm k).2
          rw [hL_eq]; unfold embedBlockPauli
          cases he : eTot.symm (ePerm (Sum.inr k)) with
          | inr c =>
              have hfs : finSumFinEquiv.symm (ePerm (Sum.inr k)) = Sum.inr c := by
                have := congrArg eTot he; rw [Equiv.apply_symm_apply] at this
                rw [this]; simp [eTot]
              rw [hfs]
          | inl rk =>
              rcases rk with ⟨r, k'⟩
              have hne : r ≠ Fin.last q := by simpa [isBig, he] using hnot
              have hfs : finSumFinEquiv.symm (ePerm (Sum.inr k)) = Sum.inl ((finSumEquiv qs).symm ⟨r, k'⟩) := by
                have := congrArg eTot he; rw [Equiv.apply_symm_apply] at this
                rw [this]; simp [eTot]
              rw [hfs]
              dsimp only
              rw [(finSumEquiv qs).apply_symm_apply]
              dsimp only
              simp [hne]
        have hx : ∀ k : Fin nRest, eQ (x₁, x₂) (ePerm (Sum.inr k)) = x₂ k := fun k => by simp [eQ]
        have hy : ∀ k : Fin nRest, eQ (y₁, y₂) (ePerm (Sum.inr k)) = y₂ k := fun k => by simp [eQ]
        simp_rw [hI, hx, hy, pauli1Mat]
        have h1 : pauliMat (fun _ : Fin nRest => Pauli1.I) = 1 := by
          rw [← pauliHerm_mat, pauliHerm_id, HermitianMat.mat_one]
        simpa [pauliMat_apply, pauli1Mat] using congrFun₂ h1 x₂ y₂
    change Complex.re (((ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).relabel eQ.symm).m *
        pauliMat (threeBoundsList n hn (idxMap j))).trace = Complex.re (ρ.m * pauliMat (blockPauli mBig j)).trace
    congr 1
    have htr : (((ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).relabel eQ.symm).m *
          pauliMat (threeBoundsList n hn (idxMap j))).trace =
        ((ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).m * (pauliMat (threeBoundsList n hn (idxMap j))).submatrix eQ eQ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.relabel_m, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp eQ]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp eQ]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp
    rw [htr, hQ_sub]
    change ((ρ.m ⊗ₖ (MState.uniform : MState (QubitVec nRest)).m) *
      (pauliMat (blockPauli mBig j) ⊗ₖ (1 : Matrix (QubitVec nRest) _ ℂ))).trace = _
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.mul_one,
      (MState.uniform : MState (QubitVec nRest)).tr', mul_one]
  have hε2_pos : 0 < ε ^ (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast]; positivity
  have hp_pos : 0 < paperLog (1 / δ) := paperLog_pos _
  have hmBig_r : (n : ℝ) / 2 ≤ (mBig : ℝ) := by
    have hr : (n : ℝ) ≤ 2 * (mBig : ℝ) := by exact_mod_cast hmBig_ge
    linarith only [hr]
  have hq2pos : 1 ≤ q ^ 2 := by nlinarith only [hq2']
  obtain ⟨hlb1, hlb2⟩ := anticomm_singles_nonadaptive_pairs_lb mBig (by dsimp only [mBig]; omega) hε0 hε1 hδ0 hδ1
  constructor
  · intro prot hsucc
    let protSub : AdaptiveBatchProtocol (QubitVec ((mBig + 1) / 2)) (Fin mBig → ℝ) 1 :=
      protocolAbsorbRight (protocolReindex (protocolMapOut (fun v j => v (idxMap j)) prot) eQ) MState.uniform
    have hsuccSub : ∀ ρ : MState (QubitVec ((mBig + 1) / 2)),
        1 - δ ≤ @protocolEventProb _ _ _ _ 1 protSub ρ (pauliEstSuccess (blockPauli mBig) ε ρ) (Classical.decPred _) := by
      intro ρ
      have habs := (@protocolAbsorbRight_event_and_copies _ _ _ _ _ _ _ 1
        (protocolReindex (protocolMapOut (fun v j => v (idxMap j)) prot) eQ) MState.uniform ρ
        (pauliEstSuccess (blockPauli mBig) ε ρ) (Classical.decPred _)).1
      have hre := (@protocolReindex_event_and_copies _ _ _ _ _ _ _ 1
        (protocolMapOut (fun v j => v (idxMap j)) prot) eQ (ρ ⊗ᴹ MState.uniform)
        (pauliEstSuccess (blockPauli mBig) ε ρ) (Classical.decPred _)).1
      have hmap := (@protocolMapOut_event_and_copies _ _ _ _ _ 1
        (fun (v : Fin (n * n) → ℝ) j => v (idxMap j)) prot ((ρ ⊗ᴹ MState.uniform).relabel eQ.symm)
        (pauliEstSuccess (blockPauli mBig) ε ρ) (Classical.decPred _)).1
      rw [habs, hre, hmap]
      exact (hsucc ((ρ ⊗ᴹ MState.uniform).relabel eQ.symm)).trans
        (@probEvent_mono _ _ _ _ _ (Classical.decPred _) (Classical.decPred _)
          fun t ht j => by simpa only [hexp_big ρ j] using ht (idxMap j))
    obtain ⟨ρ₀, hρ₀⟩ := hlb1 protSub hsuccSub
    refine ⟨(ρ₀ ⊗ᴹ MState.uniform).relabel eQ.symm, ?_⟩
    have hcopy : protSub.expectedCopies ρ₀ = prot.expectedCopies ((ρ₀ ⊗ᴹ MState.uniform).relabel eQ.symm) := by
      rw [(protocolAbsorbRight_event_and_copies _ MState.uniform ρ₀ (fun _ => True)).2,
        (protocolReindex_event_and_copies _ eQ (ρ₀ ⊗ᴹ MState.uniform) (fun _ => True)).2,
        (protocolMapOut_event_and_copies _ prot _ (fun _ => True)).2]
    rw [← hcopy]
    have hstep : (1 / (2 * 10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤
        (1 / (10 ^ 6 : ℝ)) * (mBig : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) := by
      have := mul_le_mul_of_nonneg_right hmBig_r
        (show (0 : ℝ) ≤ (1 / (10 ^ 6 : ℝ)) * ε ^ (-2 : ℤ) * paperLog (1 / δ) by positivity)
      linarith only [this, show ((n : ℝ) / 2) * ((1 / (10 ^ 6 : ℝ)) * ε ^ (-2 : ℤ) * paperLog (1 / δ)) =
        (1 / (2 * 10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) by ring,
        show (mBig : ℝ) * ((1 / (10 ^ 6 : ℝ)) * ε ^ (-2 : ℤ) * paperLog (1 / δ)) =
        (1 / (10 ^ 6 : ℝ)) * (mBig : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) by ring]
    exact hstep.trans hρ₀
  · intro prot hna hsucc
    let protSub : AdaptiveBatchProtocol (QubitVec ((mBig + 1) / 2)) (Fin mBig → ℝ) 2 :=
      protocolAbsorbRight (protocolReindex (protocolMapOut (fun v j => v (idxMap j)) prot) eQ) MState.uniform
    have hnaSub : IsNonadaptive protSub :=
      isNonadaptive_absorbRight (isNonadaptive_reindex (isNonadaptive_mapOut hna _) eQ) MState.uniform
    have hsuccSub : ∀ ρ : MState (QubitVec ((mBig + 1) / 2)),
        1 - δ ≤ @protocolEventProb _ _ _ _ 2 protSub ρ (pauliEstSuccess (blockPauli mBig) ε ρ) (Classical.decPred _) := by
      intro ρ
      have habs := (@protocolAbsorbRight_event_and_copies _ _ _ _ _ _ _ 2
        (protocolReindex (protocolMapOut (fun v j => v (idxMap j)) prot) eQ) MState.uniform ρ
        (pauliEstSuccess (blockPauli mBig) ε ρ) (Classical.decPred _)).1
      have hre := (@protocolReindex_event_and_copies _ _ _ _ _ _ _ 2
        (protocolMapOut (fun v j => v (idxMap j)) prot) eQ (ρ ⊗ᴹ MState.uniform)
        (pauliEstSuccess (blockPauli mBig) ε ρ) (Classical.decPred _)).1
      have hmap := (@protocolMapOut_event_and_copies _ _ _ _ _ 2
        (fun (v : Fin (n * n) → ℝ) j => v (idxMap j)) prot ((ρ ⊗ᴹ MState.uniform).relabel eQ.symm)
        (pauliEstSuccess (blockPauli mBig) ε ρ) (Classical.decPred _)).1
      rw [habs, hre, hmap]
      exact (hsucc ((ρ ⊗ᴹ MState.uniform).relabel eQ.symm)).trans
        (@probEvent_mono _ _ _ _ _ (Classical.decPred _) (Classical.decPred _)
          fun t ht j => by simpa only [hexp_big ρ j] using ht (idxMap j))
    obtain ⟨ρ₀, hρ₀⟩ := hlb2 protSub hnaSub hsuccSub
    refine ⟨(ρ₀ ⊗ᴹ MState.uniform).relabel eQ.symm, ?_⟩
    have hcopy : protSub.expectedCopies ρ₀ = prot.expectedCopies ((ρ₀ ⊗ᴹ MState.uniform).relabel eQ.symm) := by
      rw [(protocolAbsorbRight_event_and_copies _ MState.uniform ρ₀ (fun _ => True)).2,
        (protocolReindex_event_and_copies _ eQ (ρ₀ ⊗ᴹ MState.uniform) (fun _ => True)).2,
        (protocolMapOut_event_and_copies _ prot _ (fun _ => True)).2]
    rw [← hcopy]
    have hstep : (1 / (2 * 10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤
        (1 / (10 ^ 6 : ℝ)) * (mBig : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) := by
      have := mul_le_mul_of_nonneg_right hmBig_r
        (show (0 : ℝ) ≤ (1 / (10 ^ 6 : ℝ)) * ε ^ (-2 : ℤ) * paperLog (1 / δ) by positivity)
      linarith only [this, show ((n : ℝ) / 2) * ((1 / (10 ^ 6 : ℝ)) * ε ^ (-2 : ℤ) * paperLog (1 / δ)) =
        (1 / (2 * 10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) by ring,
        show (mBig : ℝ) * ((1 / (10 ^ 6 : ℝ)) * ε ^ (-2 : ℤ) * paperLog (1 / δ)) =
        (1 / (10 ^ 6 : ℝ)) * (mBig : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) by ring]
    exact hstep.trans hρ₀

/-- **One Explicit List with All Three Bounds (`app_signs.tex` L134–165):**
    For every `n ≥ 16`, `0 < ε ≤ 1/4`, `0 < δ ≤ 1/3`, there is a SINGLE explicit list `L` of `n²`
    Pauli strings `P_i ⊗ D_a` on `n_tot = ⌈n/2⌉ + ⌈log₂ n⌉` qubits simultaneously achieving:
    1. **Block uncertainty:** `∑_{i ∈ block r} (Tr(ρ (P_i ⊗ D_{col i})))² ≤ 1` for every state `ρ`
       and every column assignment `col`.
    2. **Adaptive pairs upper bound (`B = 2`, given only `L`):**
       `O(ε⁻² min(n, ε⁻²) paperLog(n / δ))` copies uniformly over all states `ρ`.
    3. **Matching adaptive pairs lower bound (`B = 2`, even given ALL exact Pauli magnitudes!):**
       `Ω(ε⁻² min(n, ε⁻²) paperLog(n / δ))` expected copies on a sign-encoded family sharing all
       `4^{n_tot}` Pauli magnitudes.
    4. **Adaptive singles (`B = 1`) and nonadaptive pairs (`B = 2`, `IsNonadaptive`) lower bounds:**
       each requires `Ω(n ε⁻² paperLog(1 / δ))` expected copies on this SAME list `L`. -/
theorem single_list_three_bounds (n : ℕ) (hn : 16 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) :
    let q := Nat.sqrt n / 2
    let nCol := Nat.clog 2 n
    let nTot := (∑ r : Fin (q + 1), (threeBoundsMs n r + 1) / 2) + nCol
    ∃ L : Fin (n * n) → PauliString nTot,
      -- (0) Exact qubit count `nTot = ⌈n/2⌉ + ⌈log₂ n⌉`.
      nTot = (n + 1) / 2 + nCol ∧
      -- (1) Adaptive pairs upper bound (`B = 2`, given only the list `L`, for ALL states `ρ`).
      (∃ prot : AdaptiveBatchProtocol (QubitVec nTot) (Fin (n * n) → ℝ) 2,
        ∀ ρ : MState (QubitVec nTot),
          1 - δ ≤ @protocolEventProb _ _ _ _ 2 prot ρ (pauliEstSuccess L ε ρ) (Classical.decPred _) ∧
          prot.expectedCopies ρ ≤ 400 * ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) *
            paperLog ((n : ℝ) / δ)) ∧
      -- (2) Matching adaptive pairs lower bound (`B = 2`, even given ALL exact Pauli magnitudes!).
      (∃ (Msub : ℕ) (ρs : (Fin Msub → Bool) → MState (QubitVec nTot)),
        (∀ s₁ s₂ Q, |(ρs s₁).exp_val (pauliHerm Q)| = |(ρs s₂).exp_val (pauliHerm Q)|) ∧
        ∀ prot : AdaptiveBatchProtocol (QubitVec nTot) (Fin (n * n) → ℝ) 2,
          (∀ s, 1 - δ ≤ @protocolEventProb _ _ _ _ 2 prot (ρs s) (pauliEstSuccess L ε (ρs s)) (Classical.decPred _)) →
          ∃ s, (1 / (10 ^ 10 : ℝ)) * ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) *
            paperLog ((n : ℝ) / δ) ≤ prot.expectedCopies (ρs s)) ∧
      -- (3) Adaptive singles lower bound (`B = 1`): `Ω(n ε⁻² paperLog (1 / δ))`.
      (∀ prot : AdaptiveBatchProtocol (QubitVec nTot) (Fin (n * n) → ℝ) 1,
        (∀ ρ : MState (QubitVec nTot),
          1 - δ ≤ @protocolEventProb _ _ _ _ 1 prot ρ (pauliEstSuccess L ε ρ) (Classical.decPred _)) →
        ∃ ρ : MState (QubitVec nTot),
          (1 / (2 * 10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤ prot.expectedCopies ρ) ∧
      -- (4) Nonadaptive pairs lower bound (`B = 2`, `IsNonadaptive`): `Ω(n ε⁻² paperLog (1 / δ))`.
      (∀ prot : AdaptiveBatchProtocol (QubitVec nTot) (Fin (n * n) → ℝ) 2,
        IsNonadaptive prot →
        (∀ ρ : MState (QubitVec nTot),
          1 - δ ≤ @protocolEventProb _ _ _ _ 2 prot ρ (pauliEstSuccess L ε ρ) (Classical.decPred _)) →
        ∃ ρ : MState (QubitVec nTot),
          (1 / (2 * 10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤ prot.expectedCopies ρ) := by
  intro q nCol nTot
  obtain ⟨hlb1, hlb2⟩ := threeBounds_singles_nonadaptive_lb n hn hε0 hε1 hδ0 hδ1
  exact ⟨threeBoundsList n hn,
    by dsimp only [nTot]; rw [(threeBounds_params hn).2.2.2.2.2.2],
    threeBounds_adaptive_pairs_ub n hn hε0 hε1 hδ0 hδ1,
    threeBounds_adaptive_pairs_lb n hn hε0 hε1 hδ0 hδ1,
    hlb1, hlb2⟩

end SingleListThreeBounds

end WUP.LowerBounds


