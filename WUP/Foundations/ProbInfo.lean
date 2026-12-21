import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Nat.Choose.Sum
import QuantumInfo.ClassicalInfo.Distribution
import QuantumInfo.States.Mixed.MState
import QuantumInfo.States.Pure.Qubit
import QuantumInfo.Measurements.POVM

/-!
# Foundations: Probability, Concentration, Information Divergences & Adaptive Protocols

Shared probability, concentration, classical information-theory, adaptive quantum batch-protocol,
and external-citation hypothesis layer for *What Uncertainty Protects* (Wave 0).

This module has ZERO local `WUP.*` imports so it compiles in parallel with
`WUP.Foundations.Quantum`. All proofs are self-contained over Mathlib v4.35.0 and `QuantumInfo`
with zero `sorry`, zero `axiom`, and zero forbidden tokens.

## Main Contents
1. `paperLog`: paper resource-bound logarithm `max 1 (log_2 x)`.
2. Finite probability & concentration on `ProbDistribution`:
   - `probExpect`, `probEvent`, `probMap`, `probBind`, `probProdPi`, `pathLaw`
   - `markov_nonneg`, `chernoff_exp_upper`, `hoeffding_mgf_bound`
   - `hoeffding_finset`, `hoeffding_finset_two_sided`, `hoeffding_avg`
   - `chernoff_lower_tail`
   - `azuma_hoeffding_martingale`, `azuma_hoeffding_martingale_two_sided`
   - `lem_median_amp`, `realMedian`, `lem_median_amp_coordwise` (Lemma G.2, `lem:median-amp`)
3. Classical divergences on `ProbDistribution`:
   - `AbsCont`, `klDiv`, `tvDist`, `hellingerSq`, `chiSqDiv`, `binaryKL`
   - `kl_nonneg`, `kl_le_chiSq`, `kl_clipped_bound` (`eq:lb-clipped`)
   - `log_sum_ineq`, `data_processing_kl`, `binary_dpi_kl`, `binaryKL_ge_mul_log_inv`, `binaryKL_ge_gap`
   - `pinsker_ineq`, `tv_hellinger_bound`, `kl_chain_rule`
4. `AdaptiveBatchProtocol d Out B`:
   - Genuine adaptive quantum protocol tree selecting `k ≤ B` and `Λ : POVM (Fin m) (Fin k → d)`
     evaluated against `ρ ⊗ᴹ^ k` (or any batch-state oracle `supply k hk`). Works for arbitrary
     output types `Out` (including `Fin M → ℝ`).
   - `Transcript`, `transcriptLaw`, `outputLaw`, `expectedCopies`
   - `adaptive_kl_chain_rule`, `adaptive_kl_chain_rule_avg`, `adaptive_kl_output_le_transcript`,
     `adaptive_batch_kl_step_reduction`, `adaptive_tv_chain_rule`
5. External hypothesis structures (NEVER `axiom`):
   - `CliffordTGate`, `evalCliffordTWord`, `SolovayKitaevSpec` (`[vMW12, Thm. 4.3]` / Lemma G.1)
   - `CoherentGradOracleSpec` (`[Huggins22, SI Thm. 6]` / Proposition L.2)
-/

noncomputable section

namespace WUP.Foundations

open BigOperators Finset
open scoped RealInnerProductSpace

/-! ## Section 1: Paper Logarithm Convention -/

/-- Paper resource-bound logarithm (`app_measurement.tex` L9): `log x := max 1 (log_2 x)`. -/
def paperLog (x : ℝ) : ℝ := max 1 (Real.logb 2 x)

lemma paperLog_ge_one (x : ℝ) : 1 ≤ paperLog x :=
  le_max_left 1 (Real.logb 2 x)

lemma paperLog_pos (x : ℝ) : 0 < paperLog x :=
  lt_of_lt_of_le zero_lt_one (paperLog_ge_one x)

lemma logb_two_le_paperLog (x : ℝ) : Real.logb 2 x ≤ paperLog x :=
  le_max_right 1 (Real.logb 2 x)

lemma paperLog_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : paperLog x ≤ paperLog y := by
  unfold paperLog
  exact max_le_max_left 1 (Real.logb_le_logb_of_le one_lt_two hx hxy)

lemma paperLog_eq_logb {x : ℝ} (hx : 2 ≤ x) : paperLog x = Real.logb 2 x := by
  unfold paperLog
  apply max_eq_right
  have h1 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
  rw [h1]
  exact Real.logb_le_logb_of_le one_lt_two zero_lt_two hx

lemma paperLog_mul_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    paperLog (x * y) ≤ paperLog x + paperLog y := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  unfold paperLog
  refine max_le ?_ ?_
  · linarith [le_max_left 1 (Real.logb 2 x), le_max_left 1 (Real.logb 2 y)]
  · rw [Real.logb_mul hx0.ne' hy0.ne']
    exact add_le_add (le_max_right _ _) (le_max_right _ _)

lemma log_le_paperLog_mul_log_two {x : ℝ} :
    Real.log x ≤ paperLog x * Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h : Real.logb 2 x ≤ paperLog x := logb_two_le_paperLog x
  have hmul := mul_le_mul_of_nonneg_right h hlog2.le
  rwa [Real.logb, div_mul_cancel₀ _ hlog2.ne'] at hmul

/-! ## Section 2: Finite Probability Operations & Concentration -/

section FiniteProb

/-- Expectation of a real-valued function under a finite `ProbDistribution`. -/
def probExpect {α : Type*} [Fintype α] (p : ProbDistribution α) (f : α → ℝ) : ℝ :=
  ∑ x : α, (p x : ℝ) * f x

/-- Probability of a decidable event under a finite `ProbDistribution`. -/
def probEvent {α : Type*} [Fintype α] (p : ProbDistribution α) (E : α → Prop)
    [DecidablePred E] : ℝ :=
  ∑ x ∈ Finset.univ.filter E, (p x : ℝ)

lemma prob_nonneg {α : Type*} [Fintype α] (p : ProbDistribution α) (x : α) :
    0 ≤ (p x : ℝ) :=
  Prob.zero_le_coe

lemma prob_le_one {α : Type*} [Fintype α] (p : ProbDistribution α) (x : α) :
    (p x : ℝ) ≤ 1 :=
  Prob.coe_le_one

lemma probExpect_const {α : Type*} [Fintype α] (p : ProbDistribution α) (c : ℝ) :
    probExpect p (fun _ => c) = c := by
  simp [probExpect, ← Finset.sum_mul, p.normalized]

lemma probExpect_add {α : Type*} [Fintype α] (p : ProbDistribution α) (f g : α → ℝ) :
    probExpect p (fun x => f x + g x) = probExpect p f + probExpect p g := by
  simp [probExpect, mul_add, Finset.sum_add_distrib]

lemma probExpect_sub {α : Type*} [Fintype α] (p : ProbDistribution α) (f g : α → ℝ) :
    probExpect p (fun x => f x - g x) = probExpect p f - probExpect p g := by
  simp [probExpect, mul_sub, Finset.sum_sub_distrib]

lemma probExpect_smul {α : Type*} [Fintype α] (p : ProbDistribution α) (c : ℝ) (f : α → ℝ) :
    probExpect p (fun x => c * f x) = c * probExpect p f := by
  simp [probExpect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma probExpect_nonneg {α : Type*} [Fintype α] (p : ProbDistribution α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ probExpect p f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (prob_nonneg p x) (hf x)

lemma probExpect_mono {α : Type*} [Fintype α] (p : ProbDistribution α) {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : probExpect p f ≤ probExpect p g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (prob_nonneg p x)

lemma probEvent_eq_expect {α : Type*} [Fintype α] (p : ProbDistribution α) (E : α → Prop)
    [DecidablePred E] :
    probEvent p E = probExpect p (fun x => if E x then (1 : ℝ) else 0) := by
  simp [probEvent, probExpect, Finset.sum_filter]

lemma probEvent_nonneg {α : Type*} [Fintype α] (p : ProbDistribution α) (E : α → Prop)
    [DecidablePred E] : 0 ≤ probEvent p E :=
  Finset.sum_nonneg fun x _ => prob_nonneg p x

lemma probEvent_le_one {α : Type*} [Fintype α] (p : ProbDistribution α) (E : α → Prop)
    [DecidablePred E] : probEvent p E ≤ 1 := by
  calc
    probEvent p E = ∑ x ∈ Finset.univ.filter E, (p x : ℝ) := rfl
    _ ≤ ∑ x : α, (p x : ℝ) :=
      Finset.sum_le_univ_sum_of_nonneg (fun x => prob_nonneg p x)
    _ = 1 := p.normalized

lemma probEvent_mono {α : Type*} [Fintype α] (p : ProbDistribution α) {E F : α → Prop}
    [DecidablePred E] [DecidablePred F] (h : ∀ x, E x → F x) :
    probEvent p E ≤ probEvent p F := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx
  · intro x _ _; exact prob_nonneg p x

lemma probEvent_compl {α : Type*} [Fintype α] (p : ProbDistribution α) (E : α → Prop)
    [DecidablePred E] :
    probEvent p (fun x => ¬ E x) = 1 - probEvent p E := by
  have h := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := E) (f := fun x => (p x : ℝ))
  rw [p.normalized] at h
  change probEvent p E + probEvent p (fun x => ¬ E x) = 1 at h
  linarith

lemma probEvent_union_le {α : Type*} [Fintype α] (p : ProbDistribution α) (E F : α → Prop)
    [DecidablePred E] [DecidablePred F] :
    probEvent p (fun x => E x ∨ F x) ≤ probEvent p E + probEvent p F := by
  rw [probEvent_eq_expect, probEvent_eq_expect, probEvent_eq_expect, ← probExpect_add]
  apply probExpect_mono
  intro x
  by_cases hE : E x <;> by_cases hF : F x <;> simp [hE, hF]

lemma probEvent_biUnion_le {α ι : Type*} [Fintype α] (p : ProbDistribution α)
    (s : Finset ι) (E : ι → α → Prop) [∀ i, DecidablePred (E i)]
    [DecidablePred (fun x => ∃ i ∈ s, E i x)] :
    probEvent p (fun x => ∃ i ∈ s, E i x) ≤ ∑ i ∈ s, probEvent p (E i) := by
  classical
  rw [probEvent_eq_expect]
  simp_rw [probEvent_eq_expect]
  calc
    probExpect p (fun x => if ∃ i ∈ s, E i x then (1 : ℝ) else 0)
      ≤ probExpect p (fun x => ∑ i ∈ s, if E i x then (1 : ℝ) else 0) := by
        apply probExpect_mono
        intro x
        split_ifs with hx
        · rcases hx with ⟨i, hi, hEi⟩
          have h1 : (if E i x then (1 : ℝ) else 0) ≤ ∑ j ∈ s, if E j x then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun j => if E j x then (1 : ℝ) else 0)
              (fun j _ => by split_ifs <;> norm_num) hi
          simpa [hEi] using h1
        · exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
    _ = ∑ i ∈ s, probExpect p (fun x => if E i x then (1 : ℝ) else 0) := by
        simp only [probExpect, Finset.mul_sum]
        rw [Finset.sum_comm]

/-- Pushforward of a `ProbDistribution` along a map `g : α → β`. -/
def probMap {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (p : ProbDistribution α) : ProbDistribution β :=
  ProbDistribution.mk'
    (fun y => ∑ x ∈ Finset.univ.filter (fun x => g x = y), (p x : ℝ))
    (fun y => Finset.sum_nonneg fun x _ => prob_nonneg p x)
    (by
      have h := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset α))
        (t := (Finset.univ : Finset β)) (g := g) (fun _ _ => Finset.mem_univ _) (fun x => (p x : ℝ))
      exact h.trans p.normalized)

lemma probMap_apply {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (p : ProbDistribution α) (y : β) :
    (probMap g p y : ℝ) = ∑ x ∈ Finset.univ.filter (fun x => g x = y), (p x : ℝ) :=
  rfl

lemma probExpect_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (p : ProbDistribution α) (f : β → ℝ) :
    probExpect (probMap g p) f = probExpect p (fun x => f (g x)) := by
  simp only [probExpect, probMap_apply, Finset.sum_mul]
  have hfiber : ∀ y : β,
      ∑ x ∈ Finset.univ.filter (fun x => g x = y), (p x : ℝ) * f y =
      ∑ x ∈ Finset.univ.filter (fun x => g x = y), (p x : ℝ) * f (g x) := by
    intro y
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [hx]
  simp_rw [hfiber]
  exact Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) (fun x => (p x : ℝ) * f (g x))

/-- Joint distribution formed from a prior `p` on `α` and transition kernel `K : α → ProbDistribution β`. -/
def probBind {α β : Type*} [Fintype α] [Fintype β]
    (p : ProbDistribution α) (K : α → ProbDistribution β) : ProbDistribution (α × β) :=
  ProbDistribution.mk'
    (fun xy => (p xy.1 : ℝ) * (K xy.1 xy.2 : ℝ))
    (fun xy => mul_nonneg (prob_nonneg p xy.1) (prob_nonneg (K xy.1) xy.2))
    (by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (K _).normalized, mul_one]
      exact p.normalized)

lemma probBind_apply {α β : Type*} [Fintype α] [Fintype β]
    (p : ProbDistribution α) (K : α → ProbDistribution β) (x : α) (y : β) :
    (probBind p K (x, y) : ℝ) = (p x : ℝ) * (K x y : ℝ) :=
  rfl

lemma probExpect_bind {α β : Type*} [Fintype α] [Fintype β]
    (p : ProbDistribution α) (K : α → ProbDistribution β) (f : α × β → ℝ) :
    probExpect (probBind p K) f =
      probExpect p (fun x => probExpect (K x) (fun y => f (x, y))) := by
  simp only [probExpect, probBind_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Independent product distribution over a finite family `i : Fin m`. -/
def probProdPi {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, ProbDistribution (α i)) : ProbDistribution (∀ i, α i) :=
  ProbDistribution.mk'
    (fun x => ∏ i : Fin m, (p i (x i) : ℝ))
    (fun x => Finset.prod_nonneg fun i _ => prob_nonneg (p i) (x i))
    (by
      rw [← Fintype.prod_sum (fun i y => (p i y : ℝ))]
      simp [(p _).normalized])

lemma probProdPi_apply {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, ProbDistribution (α i)) (x : ∀ i, α i) :
    (probProdPi p x : ℝ) = ∏ i : Fin m, (p i (x i) : ℝ) :=
  rfl

lemma probExpect_prodPi_prod {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, ProbDistribution (α i)) (g : ∀ i, α i → ℝ) :
    probExpect (probProdPi p) (fun x => ∏ i, g i (x i)) =
      ∏ i : Fin m, probExpect (p i) (g i) := by
  simp only [probExpect, probProdPi_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => (p i y : ℝ) * g i y)).symm

/-- Markov's inequality for a nonnegative random variable (`t ≤ f`). -/
theorem markov_nonneg {α : Type*} [Fintype α] (p : ProbDistribution α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    probEvent p (fun x => t ≤ f x) ≤ probExpect p f / t := by
  rw [le_div_iff₀ ht, probEvent_eq_expect, mul_comm, ← probExpect_smul]
  apply probExpect_mono
  intro x
  split_ifs with h
  · simpa using h
  · simpa using hf x

/-- Strict Markov inequality (`t < f`). -/
theorem markov_nonneg_lt {α : Type*} [Fintype α] (p : ProbDistribution α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    probEvent p (fun x => t < f x) ≤ probExpect p f / t :=
  (probEvent_mono p fun _ hx => le_of_lt hx).trans (markov_nonneg p hf ht)

/-- Exponential Markov / Chernoff upper-tail inequality. -/
theorem chernoff_exp_upper {α : Type*} [Fintype α] (p : ProbDistribution α) (f : α → ℝ)
    (t : ℝ) {s : ℝ} (hs : 0 < s) :
    probEvent p (fun x => t ≤ f x) ≤
      Real.exp (-s * t) * probExpect p (fun x => Real.exp (s * f x)) := by
  have h1 : probEvent p (fun x => t ≤ f x) ≤
      probEvent p (fun x => Real.exp (s * t) ≤ Real.exp (s * f x)) := by
    apply probEvent_mono
    intro x hx
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hs.le)
  have h2 := markov_nonneg p (f := fun x => Real.exp (s * f x))
    (fun x => (Real.exp_pos _).le) (Real.exp_pos (s * t))
  calc
    probEvent p (fun x => t ≤ f x)
      ≤ probExpect p (fun x => Real.exp (s * f x)) / Real.exp (s * t) := h1.trans h2
    _ = Real.exp (-s * t) * probExpect p (fun x => Real.exp (s * f x)) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul, mul_comm]

/-- Scalar core of Hoeffding's Lemma:
    for `θ ∈ [0, 1]` and all `h : ℝ`, `exp (-θ * h) * (1 - θ + θ * exp h) ≤ exp (h^2 / 8)`. -/
lemma hoeffding_scalar_ineq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (h : ℝ) :
    Real.exp (-θ * h) * (1 - θ + θ * Real.exp h) ≤ Real.exp (h ^ 2 / 8) := by
  have hpos : ∀ t : ℝ, 0 < 1 - θ + θ * Real.exp t := by
    intro t
    by_cases h0 : θ = 0
    · simp [h0]
    · have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm h0)
      nlinarith [Real.exp_pos t]
  rw [← Real.exp_log (hpos h), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  -- Show φ(t) = t^2 / 8 + θ * t - log(1 - θ + θ * exp t) ≥ 0 for all t.
  let g : ℝ → ℝ := fun t => 1 - θ + θ * Real.exp t
  let φ : ℝ → ℝ := fun t => t ^ 2 / 8 + θ * t - Real.log (g t)
  let φ' : ℝ → ℝ := fun t => t / 4 + θ - θ * Real.exp t / g t
  have hg_pos : ∀ t, 0 < g t := hpos
  have hg_deriv : ∀ t, HasDerivAt g (θ * Real.exp t) t := by
    intro t
    simpa [g] using ((Real.hasDerivAt_exp t).const_mul θ).const_add (1 - θ)
  have hφ_deriv : ∀ t, HasDerivAt φ (φ' t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (t / 4) t := by
      have := (hasDerivAt_pow 2 t).div_const 8
      have hval : (2 : ℕ) * t ^ (2 - 1) / 8 = t / 4 := by norm_num; ring
      rwa [hval] at this
    have h2 : HasDerivAt (fun x : ℝ => θ * x) θ t := by
      simpa using (hasDerivAt_id t).const_mul θ
    have h3 : HasDerivAt (fun x : ℝ => Real.log (g x)) (θ * Real.exp t / g t) t :=
      (hg_deriv t).log (hg_pos t).ne'
    exact (h1.fun_add h2).fun_sub h3
  have hφ'_deriv : ∀ t, HasDerivAt φ'
      (1 / 4 - (θ * Real.exp t / g t) * (1 - θ * Real.exp t / g t)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x / 4 + θ) (1 / 4) t := by
      have := ((hasDerivAt_id t).div_const 4).add_const θ
      simpa using this
    have hnum : HasDerivAt (fun x : ℝ => θ * Real.exp x) (θ * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul θ
    have hq := hnum.fun_div (hg_deriv t) (hg_pos t).ne'
    have hval : (θ * Real.exp t * g t - θ * Real.exp t * (θ * Real.exp t)) / g t ^ 2 =
        (θ * Real.exp t / g t) * (1 - θ * Real.exp t / g t) := by
      have hgne : g t ≠ 0 := (hg_pos t).ne'
      field_simp [hgne]
    rw [← hval]
    exact h1.fun_sub hq
  have hφ'_mono : Monotone φ' := by
    apply monotone_of_deriv_nonneg
    · exact fun t => (hφ'_deriv t).differentiableAt
    · intro t
      rw [(hφ'_deriv t).deriv]
      set q := θ * Real.exp t / g t
      have hsq : 0 ≤ (q - 1 / 2) ^ 2 := sq_nonneg _
      linarith
  have hφ'0 : φ' 0 = 0 := by simp [φ', g]
  have hφ0 : φ 0 = 0 := by simp [φ, g]
  have hφ_nonneg : 0 ≤ φ h := by
    rcases le_total 0 h with hh | hh
    · have hmono : MonotoneOn φ (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt
        · exact fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [(hφ_deriv t).deriv]
          have : (0 : ℝ) ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
          rw [← hφ'0]
          exact hφ'_mono this
      have := hmono (Set.mem_Ici.mpr le_rfl) hh hh
      simpa [hφ0] using this
    · have hanti : AntitoneOn φ (Set.Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
        · exact fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt
        · exact fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [(hφ_deriv t).deriv]
          have : t ≤ (0 : ℝ) := le_of_lt (by simpa [interior_Iic] using ht)
          rw [← hφ'0]
          exact hφ'_mono this
      have := hanti hh (Set.mem_Iic.mpr le_rfl) hh
      simpa [hφ0] using this
  dsimp [φ, g] at hφ_nonneg
  linarith

private lemma finset_prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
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

/-- Hoeffding's MGF Lemma on any finite `ProbDistribution`:
    if `a ≤ f x ≤ b` everywhere and `μ = probExpect p f`, then
    `E[exp(s * (f - μ))] ≤ exp(s^2 * (b - a)^2 / 8)`. -/
theorem hoeffding_mgf_bound {α : Type*} [Fintype α] (p : ProbDistribution α) (f : α → ℝ)
    {a b : ℝ} (hbound : ∀ x, a ≤ f x ∧ f x ≤ b) (s : ℝ) :
    let μ := probExpect p f
    probExpect p (fun x => Real.exp (s * (f x - μ))) ≤
      Real.exp (s ^ 2 * (b - a) ^ 2 / 8) := by
  intro μ
  have hab : a ≤ b := by
    obtain ⟨x₀⟩ := p.nonempty
    exact (hbound x₀).1.trans (hbound x₀).2
  by_cases heq : a = b
  · subst heq
    have hfx : ∀ x, f x = a := fun x => le_antisymm (hbound x).2 (hbound x).1
    have hμ : μ = a := by
      dsimp [μ]
      have hfeq : f = fun _ => a := funext hfx
      rw [hfeq, probExpect_const]
    have hexp : probExpect p (fun x => Real.exp (s * (f x - μ))) = 1 := by
      have hfeq : (fun x => Real.exp (s * (f x - μ))) = fun _ => (1 : ℝ) := by
        funext x; simp [hfx x, hμ]
      rw [hfeq, probExpect_const]
    rw [hexp]
    norm_num
  · have hab_pos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
    have hμ_ge : a ≤ μ := by
      calc a = probExpect p (fun _ => a) := (probExpect_const p a).symm
        _ ≤ probExpect p f := probExpect_mono p (fun x => (hbound x).1)
    have hμ_le : μ ≤ b := by
      calc μ = probExpect p f := rfl
        _ ≤ probExpect p (fun _ => b) := probExpect_mono p (fun x => (hbound x).2)
        _ = b := probExpect_const p b
    set θ := (μ - a) / (b - a)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hμ_ge) hab_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
    -- Convexity of exp on [a, b]
    have hconv : ∀ x, Real.exp (s * f x) ≤
        ((b - f x) / (b - a)) * Real.exp (s * a) + ((f x - a) / (b - a)) * Real.exp (s * b) := by
      intro x
      set w1 := (b - f x) / (b - a)
      set w2 := (f x - a) / (b - a)
      have hw1 : 0 ≤ w1 := div_nonneg (sub_nonneg.mpr (hbound x).2) hab_pos.le
      have hw2 : 0 ≤ w2 := div_nonneg (sub_nonneg.mpr (hbound x).1) hab_pos.le
      have hw12 : w1 + w2 = 1 := by
        dsimp [w1, w2]; field_simp [hab_pos.ne']; ring
      have hlin : w1 * (s * a) + w2 * (s * b) = s * f x := by
        dsimp [w1, w2]; field_simp [hab_pos.ne']; ring
      have hc := convexOn_exp.2 (Set.mem_univ (s * a)) (Set.mem_univ (s * b)) hw1 hw2 hw12
      simpa [smul_eq_mul, hlin] using hc
    have hexp_le : probExpect p (fun x => Real.exp (s * f x)) ≤
        (1 - θ) * Real.exp (s * a) + θ * Real.exp (s * b) := by
      calc
        probExpect p (fun x => Real.exp (s * f x))
          ≤ probExpect p (fun x =>
              ((b - f x) / (b - a)) * Real.exp (s * a) +
              ((f x - a) / (b - a)) * Real.exp (s * b)) := probExpect_mono p hconv
        _ = (1 - θ) * Real.exp (s * a) + θ * Real.exp (s * b) := by
          simp only [probExpect, mul_add, Finset.sum_add_distrib]
          have hA : ∑ x : α, (p x : ℝ) * ((b - f x) / (b - a) * Real.exp (s * a)) =
              (1 - θ) * Real.exp (s * a) := by
            have h1 : ∀ x : α, (p x : ℝ) * ((b - f x) / (b - a) * Real.exp (s * a)) =
                ((p x : ℝ) * b - (p x : ℝ) * f x) * (Real.exp (s * a) / (b - a)) := by
              intro x; ring
            simp_rw [h1, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul,
              p.normalized, one_mul]
            change (b - μ) * (Real.exp (s * a) / (b - a)) = (1 - θ) * Real.exp (s * a)
            dsimp [θ]; field_simp [hab_pos.ne']; ring
          have hB : ∑ x : α, (p x : ℝ) * ((f x - a) / (b - a) * Real.exp (s * b)) =
              θ * Real.exp (s * b) := by
            have h1 : ∀ x : α, (p x : ℝ) * ((f x - a) / (b - a) * Real.exp (s * b)) =
                ((p x : ℝ) * f x - (p x : ℝ) * a) * (Real.exp (s * b) / (b - a)) := by
              intro x; ring
            simp_rw [h1, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul,
              p.normalized, one_mul]
            change (μ - a) * (Real.exp (s * b) / (b - a)) = θ * Real.exp (s * b)
            dsimp [θ]; field_simp [hab_pos.ne']
          rw [hA, hB]
    have hshift : probExpect p (fun x => Real.exp (s * (f x - μ))) =
        Real.exp (-s * μ) * probExpect p (fun x => Real.exp (s * f x)) := by
      rw [← probExpect_smul]
      congr 1; funext x
      rw [← Real.exp_add]; congr 1; ring
    rw [hshift]
    calc
      Real.exp (-s * μ) * probExpect p (fun x => Real.exp (s * f x))
        ≤ Real.exp (-s * μ) * ((1 - θ) * Real.exp (s * a) + θ * Real.exp (s * b)) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
      _ = Real.exp (-θ * (s * (b - a))) * (1 - θ + θ * Real.exp (s * (b - a))) := by
          have hμ_eq : s * μ = s * a + θ * (s * (b - a)) := by
            dsimp [θ]; field_simp [hab_pos.ne']; ring
          have hsb : s * b = s * a + s * (b - a) := by ring
          rw [hsb, Real.exp_add (s * a) (s * (b - a))]
          have hfactor : (1 - θ) * Real.exp (s * a) + θ * (Real.exp (s * a) * Real.exp (s * (b - a))) =
              Real.exp (s * a) * (1 - θ + θ * Real.exp (s * (b - a))) := by ring
          rw [hfactor, ← mul_assoc, ← Real.exp_add]
          congr 1; congr 1; linarith
      _ ≤ Real.exp ((s * (b - a)) ^ 2 / 8) := hoeffding_scalar_ineq hθ0 hθ1 (s * (b - a))
      _ = Real.exp (s ^ 2 * (b - a) ^ 2 / 8) := by congr 1; ring

/-- Hoeffding's inequality (one-sided) for independent bounded random variables on `Fin m`. -/
theorem hoeffding_finset {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, ProbDistribution (α i)) (f : ∀ i, α i → ℝ)
    (a b : Fin m → ℝ) (hbound : ∀ i y, a i ≤ f i y ∧ f i y ≤ b i)
    {t : ℝ} (ht : 0 ≤ t) (hV : 0 < ∑ i : Fin m, (b i - a i) ^ 2) :
    let μ := fun i => probExpect (p i) (f i)
    probEvent (probProdPi p) (fun x => t ≤ ∑ i : Fin m, (f i (x i) - μ i)) ≤
      Real.exp (-2 * t ^ 2 / ∑ i : Fin m, (b i - a i) ^ 2) := by
  intro μ
  set V := ∑ i : Fin m, (b i - a i) ^ 2
  by_cases ht0 : t = 0
  · subst ht0
    simp only [sq, mul_zero, zero_div, Real.exp_zero]
    exact probEvent_le_one _ _
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    set s := 4 * t / V
    have hs_pos : 0 < s := div_pos (by linarith) hV
    have hch := chernoff_exp_upper (probProdPi p) (fun x => ∑ i : Fin m, (f i (x i) - μ i)) t hs_pos
    have hmgf : probExpect (probProdPi p)
        (fun x => Real.exp (s * ∑ i : Fin m, (f i (x i) - μ i))) ≤
        Real.exp (s ^ 2 * V / 8) := by
      have hrew : (fun x : ∀ i, α i => Real.exp (s * ∑ i : Fin m, (f i (x i) - μ i))) =
          (fun x => ∏ i : Fin m, Real.exp (s * (f i (x i) - μ i))) := by
        funext x
        rw [Finset.mul_sum, Real.exp_sum]
      rw [hrew, probExpect_prodPi_prod p (fun i y => Real.exp (s * (f i y - μ i)))]
      calc
        ∏ i : Fin m, probExpect (p i) (fun y => Real.exp (s * (f i y - μ i)))
          ≤ ∏ i : Fin m, Real.exp (s ^ 2 * (b i - a i) ^ 2 / 8) :=
            finset_prod_le_prod_nonneg (fun i _ => probExpect_nonneg (p i) fun y => (Real.exp_pos _).le)
              (fun i _ => hoeffding_mgf_bound (p i) (f i) (hbound i) s)
        _ = Real.exp (∑ i : Fin m, s ^ 2 * (b i - a i) ^ 2 / 8) := (Real.exp_sum _ _).symm
        _ = Real.exp (s ^ 2 * V / 8) := by
            congr 1; simp only [V, div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
    calc
      probEvent (probProdPi p) (fun x => t ≤ ∑ i : Fin m, (f i (x i) - μ i))
        ≤ Real.exp (-s * t) * Real.exp (s ^ 2 * V / 8) :=
          hch.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
      _ = Real.exp (-2 * t ^ 2 / V) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [s]
          field_simp [hV.ne']
          ring

/-- Hoeffding's inequality (two-sided) for independent bounded random variables on `Fin m`. -/
theorem hoeffding_finset_two_sided {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, ProbDistribution (α i)) (f : ∀ i, α i → ℝ)
    (a b : Fin m → ℝ) (hbound : ∀ i y, a i ≤ f i y ∧ f i y ≤ b i)
    {t : ℝ} (ht : 0 ≤ t) (hV : 0 < ∑ i : Fin m, (b i - a i) ^ 2) :
    let μ := fun i => probExpect (p i) (f i)
    probEvent (probProdPi p) (fun x => t ≤ |∑ i : Fin m, (f i (x i) - μ i)|) ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ i : Fin m, (b i - a i) ^ 2) := by
  intro μ
  have hsplit : probEvent (probProdPi p) (fun x => t ≤ |∑ i : Fin m, (f i (x i) - μ i)|) ≤
      probEvent (probProdPi p) (fun x => t ≤ ∑ i : Fin m, (f i (x i) - μ i)) +
      probEvent (probProdPi p) (fun x => t ≤ ∑ i : Fin m, ((-f i (x i)) - (-μ i))) := by
    calc
      probEvent (probProdPi p) (fun x => t ≤ |∑ i : Fin m, (f i (x i) - μ i)|)
        ≤ probEvent (probProdPi p) (fun x =>
            (t ≤ ∑ i : Fin m, (f i (x i) - μ i)) ∨
            (t ≤ ∑ i : Fin m, ((-f i (x i)) - (-μ i)))) := by
          apply probEvent_mono
          intro x hx
          have hneg : ∑ i : Fin m, ((-f i (x i)) - (-μ i)) = -∑ i : Fin m, (f i (x i) - μ i) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [hneg]
          exact le_abs.mp hx
      _ ≤ _ := probEvent_union_le _ _ _
  have h1 := hoeffding_finset p f a b hbound ht hV
  have hbound_neg : ∀ i y, -b i ≤ -f i y ∧ -f i y ≤ -a i :=
    fun i y => ⟨neg_le_neg (hbound i y).2, neg_le_neg (hbound i y).1⟩
  have hV_neg : ∑ i : Fin m, (-a i - -b i) ^ 2 = ∑ i : Fin m, (b i - a i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  have h2 := hoeffding_finset p (fun i y => -f i y) (fun i => -b i) (fun i => -a i)
    hbound_neg ht (hV_neg.symm ▸ hV)
  have hμ_neg : ∀ i, probExpect (p i) (fun y => -f i y) = -μ i := by
    intro i; dsimp [μ]; simp [probExpect, ← Finset.sum_neg_distrib]
  simp only [hμ_neg, hV_neg] at h2
  linarith

/-- Hoeffding's inequality for the sample average of `m > 0` independent `[a, b]`-bounded variables. -/
theorem hoeffding_avg {m : ℕ} (hm : 0 < m) {α : Type*} [Fintype α]
    (p : Fin m → ProbDistribution α) (f : Fin m → α → ℝ)
    {a b : ℝ} (hab : a < b) (hbound : ∀ i y, a ≤ f i y ∧ f i y ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    let μ := fun i => probExpect (p i) (f i)
    probEvent (probProdPi p)
      (fun x => t ≤ |((m : ℝ)⁻¹ * ∑ i : Fin m, f i (x i)) - ((m : ℝ)⁻¹ * ∑ i : Fin m, μ i)|) ≤
      2 * Real.exp (-2 * (m : ℝ) * t ^ 2 / (b - a) ^ 2) := by
  intro μ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hV : ∑ _i : Fin m, (b - a) ^ 2 = (m : ℝ) * (b - a) ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ]
  have hV_pos : 0 < ∑ _i : Fin m, (b - a) ^ 2 := by
    rw [hV]; positivity
  have hmt : 0 ≤ (m : ℝ) * t := mul_nonneg hm_pos.le ht
  have hrew : probEvent (probProdPi p)
      (fun x => t ≤ |((m : ℝ)⁻¹ * ∑ i : Fin m, f i (x i)) - ((m : ℝ)⁻¹ * ∑ i : Fin m, μ i)|) =
      probEvent (probProdPi p) (fun x => (m : ℝ) * t ≤ |∑ i : Fin m, (f i (x i) - μ i)|) := by
    congr 1; funext x
    have h1 : ((m : ℝ)⁻¹ * ∑ i : Fin m, f i (x i)) - ((m : ℝ)⁻¹ * ∑ i : Fin m, μ i) =
        (m : ℝ)⁻¹ * ∑ i : Fin m, (f i (x i) - μ i) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hm_pos), inv_mul_eq_div, le_div_iff₀' hm_pos]
  rw [hrew]
  calc
    probEvent (probProdPi p) (fun x => (m : ℝ) * t ≤ |∑ i : Fin m, (f i (x i) - μ i)|)
      ≤ 2 * Real.exp (-2 * ((m : ℝ) * t) ^ 2 / ∑ _i : Fin m, (b - a) ^ 2) :=
        hoeffding_finset_two_sided p f (fun _ => a) (fun _ => b) hbound hmt hV_pos
    _ = 2 * Real.exp (-2 * (m : ℝ) * t ^ 2 / (b - a) ^ 2) := by
        rw [hV]; congr 2; field_simp [hm_pos.ne', hba_pos.ne']

/-- Multiplicative lower Chernoff bound for independent `{0, 1}` Bernoulli random variables:
    `Pr(∑ X_i ≤ (1 - δ) * μ) ≤ exp(-δ^2 * μ / 2)` for `0 ≤ δ ≤ 1` and `μ = ∑ q_i`. -/
theorem chernoff_lower_tail {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, ProbDistribution (α i)) (X : ∀ i, α i → ℝ)
    (hbin : ∀ i y, X i y = 0 ∨ X i y = 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    let μ := ∑ i : Fin m, probExpect (p i) (X i)
    probEvent (probProdPi p) (fun x => ∑ i : Fin m, X i (x i) ≤ (1 - δ) * μ) ≤
      Real.exp (-(δ ^ 2) * μ / 2) := by
  intro μ
  by_cases hδ_zero : δ = 0
  · subst hδ_zero
    simp only [sq, mul_zero, neg_zero, zero_mul, zero_div, Real.exp_zero]
    exact probEvent_le_one _ _
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_zero)
    -- Apply exponential Markov to `f(x) = -∑ X_i(x_i)` with parameter `s = δ > 0`.
    have hch := chernoff_exp_upper (probProdPi p)
      (fun x => -∑ i : Fin m, X i (x i)) (-(1 - δ) * μ) hδ_pos
    have hev : probEvent (probProdPi p) (fun x => ∑ i : Fin m, X i (x i) ≤ (1 - δ) * μ) =
        probEvent (probProdPi p) (fun x => -(1 - δ) * μ ≤ -∑ i : Fin m, X i (x i)) := by
      congr 1; funext x; exact propext ⟨fun h => by linarith, fun h => by linarith⟩
    rw [hev]
    -- Key elementary inequality: `exp (-δ) - 1 ≤ -δ + δ^2 / 2` for `δ ≥ 0`.
    have hexp_quad : Real.exp (-δ) - 1 ≤ -δ + δ ^ 2 / 2 := by
      let g : ℝ → ℝ := fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)
      have hg0 : g 0 = 0 := by simp [g]
      have hg_deriv : ∀ u, HasDerivAt g (-1 + u + Real.exp (-u)) u := by
        intro u
        have h1 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + u) u := by
          have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
            have := (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
            simpa using this
          have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
            have := (hasDerivAt_pow 2 u).div_const 2
            have hv : (2 : ℕ) * u ^ (2 - 1) / 2 = u := by norm_num
            rwa [hv] at this
          exact ha.fun_add hb
        have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
          have := (hasDerivAt_neg u).exp
          simpa using this
        have hsub := h1.fun_sub h2
        have hv : -1 + u - -Real.exp (-u) = -1 + u + Real.exp (-u) := by ring
        rwa [hv] at hsub
      have hg_mono : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun u _ => (hg_deriv u).continuousAt.continuousWithinAt
        · exact fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt
        · intro u _
          rw [(hg_deriv u).deriv]
          have hlin := Real.add_one_le_exp (-u)
          linarith
      have hge := hg_mono (Set.mem_Ici.mpr le_rfl) hδ0 hδ0
      rw [hg0] at hge
      dsimp [g] at hge
      linarith
    -- Per-coordinate MGF bound: `E[exp(-δ X_i)] = 1 + q_i (exp(-δ) - 1) ≤ exp(q_i (exp(-δ) - 1))`
    have hcoord : ∀ i : Fin m,
        probExpect (p i) (fun y => Real.exp (δ * (-X i y))) ≤
          Real.exp (probExpect (p i) (X i) * (Real.exp (-δ) - 1)) := by
      intro i
      have hval : probExpect (p i) (fun y => Real.exp (δ * (-X i y))) =
          1 + probExpect (p i) (X i) * (Real.exp (-δ) - 1) := by
        have hpt : ∀ y, Real.exp (δ * (-X i y)) = 1 + X i y * (Real.exp (-δ) - 1) := by
          intro y
          rcases hbin i y with hy | hy <;> simp [hy]
        simp_rw [hpt]
        rw [probExpect_add, probExpect_const]
        congr 1
        simp only [probExpect, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hval, add_comm]
      exact Real.add_one_le_exp _
    have hmgf : probExpect (probProdPi p) (fun x => Real.exp (δ * -∑ i : Fin m, X i (x i))) ≤
        Real.exp (μ * (Real.exp (-δ) - 1)) := by
      have hrew : (fun x : ∀ i, α i => Real.exp (δ * -∑ i : Fin m, X i (x i))) =
          (fun x => ∏ i : Fin m, Real.exp (δ * (-X i (x i)))) := by
        funext x
        rw [← Finset.sum_neg_distrib, Finset.mul_sum, Real.exp_sum]
      rw [hrew, probExpect_prodPi_prod p (fun i y => Real.exp (δ * (-X i y)))]
      calc
        ∏ i : Fin m, probExpect (p i) (fun y => Real.exp (δ * (-X i y)))
          ≤ ∏ i : Fin m, Real.exp (probExpect (p i) (X i) * (Real.exp (-δ) - 1)) :=
            finset_prod_le_prod_nonneg (fun i _ => probExpect_nonneg (p i) fun y => (Real.exp_pos _).le)
              (fun i _ => hcoord i)
        _ = Real.exp (∑ i : Fin m, probExpect (p i) (X i) * (Real.exp (-δ) - 1)) :=
            (Real.exp_sum _ _).symm
        _ = Real.exp (μ * (Real.exp (-δ) - 1)) := by
            congr 1; rw [← Finset.sum_mul]
    have hμ_nonneg : 0 ≤ μ := by
      refine Finset.sum_nonneg fun i _ => probExpect_nonneg (p i) fun y => ?_
      rcases hbin i y with hy | hy <;> simp [hy]
    calc
      probEvent (probProdPi p) (fun x => -(1 - δ) * μ ≤ -∑ i : Fin m, X i (x i))
        ≤ Real.exp (-δ * (-(1 - δ) * μ)) * Real.exp (μ * (Real.exp (-δ) - 1)) :=
          hch.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
      _ = Real.exp (μ * (δ * (1 - δ) + (Real.exp (-δ) - 1))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(δ ^ 2) * μ / 2) := by
          apply Real.exp_le_exp.mpr
          have h1 : δ * (1 - δ) + (Real.exp (-δ) - 1) ≤ -(δ ^ 2) / 2 := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 hμ_nonneg
          linarith

/-! ### Adaptive Path Distributions & Azuma-Hoeffding Martingale Inequality -/

/-- Prefix of length `k ≤ m` of a path `x : Fin m → α`. -/
def pathPrefix {m : ℕ} {α : Type*} (k : ℕ) (hk : k ≤ m) (x : Fin m → α) : Fin k → α :=
  fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

/-- Joint distribution on `Fin m → α` generated by adaptive single-step transition kernels
    `K k h : ProbDistribution α` depending on the prefix `h : Fin k → α`. -/
def pathLaw {α : Type*} [Fintype α] :
    (m : ℕ) → ((k : Fin m) → (Fin k.val → α) → ProbDistribution α) →
    ProbDistribution (Fin m → α)
  | 0, _ => ProbDistribution.constant Fin.elim0
  | m + 1, K =>
      let prevK : (k : Fin m) → (Fin k.val → α) → ProbDistribution α :=
        fun k => K k.castSucc
      let prevLaw := pathLaw m prevK
      let lastK : (Fin m → α) → ProbDistribution α := K (Fin.last m)
      let e : (Fin m → α) × α ≃ (Fin (m + 1) → α) :=
        { toFun := fun py => Fin.snoc py.1 py.2
          invFun := fun x => (Fin.init x, x (Fin.last m))
          left_inv := fun ⟨p, y⟩ => by
            ext i <;> simp [Fin.init, Fin.snoc]
          right_inv := fun x => by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp [Fin.snoc]
            · intro j; simp [Fin.snoc, Fin.init] }
      ProbDistribution.congr e (probBind prevLaw lastK)

lemma probExpect_pathLaw_succ {α : Type*} [Fintype α] (m : ℕ)
    (K : (k : Fin (m + 1)) → (Fin k.val → α) → ProbDistribution α)
    (f : (Fin (m + 1) → α) → ℝ) :
    probExpect (pathLaw (m + 1) K) f =
      probExpect (pathLaw m (fun k => K k.castSucc))
        (fun h => probExpect (K (Fin.last m) h) (fun y => f (Fin.snoc h y))) := by
  let e : (Fin m → α) × α ≃ (Fin (m + 1) → α) :=
    { toFun := fun py => Fin.snoc py.1 py.2
      invFun := fun x => (Fin.init x, x (Fin.last m))
      left_inv := fun ⟨p, y⟩ => by ext i <;> simp [Fin.init, Fin.snoc]
      right_inv := fun x => by
        funext i
        refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc, Fin.init] }
  change probExpect (ProbDistribution.congr e (probBind (pathLaw m (fun k => K k.castSucc))
      (K (Fin.last m)))) f = _
  refine Eq.trans ?_
    (probExpect_bind (pathLaw m (fun k => K k.castSucc)) (K (Fin.last m)) (fun py => f (e py)))
  simp only [probExpect, ProbDistribution.congr_apply]
  refine (Equiv.sum_comp e (fun x => ((probBind (pathLaw m (fun k => K k.castSucc))
      (K (Fin.last m))) (e.symm x) : ℝ) * f x)).symm.trans ?_
  refine Finset.sum_congr rfl fun py _ => ?_
  simp [e]

/-- Inductive MGF bound for a bounded-difference adaptive martingale on `pathLaw`. -/
lemma azuma_mgf_bound {α : Type*} [Fintype α] :
    ∀ (m : ℕ)
      (K : (k : Fin m) → (Fin k.val → α) → ProbDistribution α)
      (D : (k : Fin m) → (Fin (k.val + 1) → α) → ℝ)
      (a : (k : Fin m) → (Fin k.val → α) → ℝ)
      (c : Fin m → ℝ)
      (_hc : ∀ k, 0 ≤ c k)
      (_hmean : ∀ k h, probExpect (K k h) (fun y => D k (Fin.snoc h y)) = 0)
      (_hbound : ∀ k h y, a k h ≤ D k (Fin.snoc h y) ∧ D k (Fin.snoc h y) ≤ a k h + c k)
      (s : ℝ),
      probExpect (pathLaw m K)
        (fun x => Real.exp (s * ∑ k : Fin m, D k (pathPrefix (k.val + 1) k.isLt x))) ≤
        Real.exp (s ^ 2 * (∑ k : Fin m, (c k) ^ 2) / 8)
  | 0, _, _, _, _, _, _, _, s => by
      simp [pathLaw, probExpect, ProbDistribution.constant]
  | m + 1, K, D, a, c, hc, hmean, hbound, s => by
      rw [probExpect_pathLaw_succ]
      let K' : (k : Fin m) → (Fin k.val → α) → ProbDistribution α := fun k => K k.castSucc
      let D' : (k : Fin m) → (Fin (k.val + 1) → α) → ℝ := fun k => D k.castSucc
      have hprefix_cast : ∀ (h : Fin m → α) (y : α) (k : Fin m),
          pathPrefix (k.val + 1) k.castSucc.isLt (Fin.snoc h y) =
            pathPrefix (k.val + 1) k.isLt h := by
        intro h y k
        funext i
        have hi : i.val < m := lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt k.isLt)
        simp only [pathPrefix]
        have hcast : (⟨i.val, lt_of_lt_of_le i.isLt k.castSucc.isLt⟩ : Fin (m + 1)) =
            (⟨i.val, hi⟩ : Fin m).castSucc := rfl
        rw [hcast, Fin.snoc_castSucc]
      have hprefix_last : ∀ (h : Fin m → α) (y : α),
          pathPrefix ((Fin.last m).val + 1) (Fin.last m).isLt (Fin.snoc h y) = Fin.snoc h y := by
        intro h y; funext i; simp [pathPrefix]
      have hstep : ∀ h : Fin m → α,
          probExpect (K (Fin.last m) h)
            (fun y => Real.exp (s * ∑ k : Fin (m + 1),
              D k (pathPrefix (k.val + 1) k.isLt (Fin.snoc h y)))) ≤
          Real.exp (s * ∑ k : Fin m, D' k (pathPrefix (k.val + 1) k.isLt h)) *
            Real.exp (s ^ 2 * (c (Fin.last m)) ^ 2 / 8) := by
        intro h
        have hsplit : ∀ y : α,
            Real.exp (s * ∑ k : Fin (m + 1), D k (pathPrefix (k.val + 1) k.isLt (Fin.snoc h y))) =
            Real.exp (s * ∑ k : Fin m, D' k (pathPrefix (k.val + 1) k.isLt h)) *
              Real.exp (s * (D (Fin.last m) (Fin.snoc h y) -
                probExpect (K (Fin.last m) h) (fun z => D (Fin.last m) (Fin.snoc h z)))) := by
          intro y
          rw [Fin.sum_univ_castSucc, hprefix_last, hmean (Fin.last m) h, sub_zero,
            mul_add, Real.exp_add]
          congr 2
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [D']
          rw [hprefix_cast]
        simp_rw [hsplit]
        rw [probExpect_smul]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have hmgf := hoeffding_mgf_bound (K (Fin.last m) h)
          (fun y => D (Fin.last m) (Fin.snoc h y)) (hbound (Fin.last m) h) s
        simpa [add_sub_cancel_left] using hmgf
      have hih := azuma_mgf_bound m K' D' (fun k => a k.castSucc) (fun k => c k.castSucc)
        (fun k => hc k.castSucc) (fun k => hmean k.castSucc) (fun k => hbound k.castSucc) s
      calc
        probExpect (pathLaw m K')
          (fun h => probExpect (K (Fin.last m) h)
            (fun y => Real.exp (s * ∑ k : Fin (m + 1),
              D k (pathPrefix (k.val + 1) k.isLt (Fin.snoc h y)))))
          ≤ probExpect (pathLaw m K')
              (fun h => Real.exp (s * ∑ k : Fin m, D' k (pathPrefix (k.val + 1) k.isLt h)) *
                Real.exp (s ^ 2 * (c (Fin.last m)) ^ 2 / 8)) := probExpect_mono _ hstep
        _ = Real.exp (s ^ 2 * (c (Fin.last m)) ^ 2 / 8) *
            probExpect (pathLaw m K')
              (fun h => Real.exp (s * ∑ k : Fin m, D' k (pathPrefix (k.val + 1) k.isLt h))) := by
            rw [← probExpect_smul]; congr 1; funext h; ring
        _ ≤ Real.exp (s ^ 2 * (c (Fin.last m)) ^ 2 / 8) *
            Real.exp (s ^ 2 * (∑ k : Fin m, (c k.castSucc) ^ 2) / 8) :=
            mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
        _ = Real.exp (s ^ 2 * (∑ k : Fin (m + 1), (c k) ^ 2) / 8) := by
            rw [← Real.exp_add, Fin.sum_univ_castSucc]; congr 1; ring

/-- Discrete Azuma-Hoeffding inequality (one-sided) for an adaptive bounded-difference martingale. -/
theorem azuma_hoeffding_martingale {α : Type*} [Fintype α] (m : ℕ)
    (K : (k : Fin m) → (Fin k.val → α) → ProbDistribution α)
    (D : (k : Fin m) → (Fin (k.val + 1) → α) → ℝ)
    (a : (k : Fin m) → (Fin k.val → α) → ℝ)
    (c : Fin m → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hmean : ∀ k h, probExpect (K k h) (fun y => D k (Fin.snoc h y)) = 0)
    (hbound : ∀ k h y, a k h ≤ D k (Fin.snoc h y) ∧ D k (Fin.snoc h y) ≤ a k h + c k)
    {t : ℝ} (ht : 0 ≤ t) (hV : 0 < ∑ k : Fin m, (c k) ^ 2) :
    probEvent (pathLaw m K)
      (fun x => t ≤ ∑ k : Fin m, D k (pathPrefix (k.val + 1) k.isLt x)) ≤
      Real.exp (-2 * t ^ 2 / ∑ k : Fin m, (c k) ^ 2) := by
  set V := ∑ k : Fin m, (c k) ^ 2
  by_cases ht0 : t = 0
  · subst ht0; simp only [sq, mul_zero, zero_div, Real.exp_zero]; exact probEvent_le_one _ _
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    set s := 4 * t / V
    have hs_pos : 0 < s := div_pos (by linarith) hV
    have hch := chernoff_exp_upper (pathLaw m K)
      (fun x => ∑ k : Fin m, D k (pathPrefix (k.val + 1) k.isLt x)) t hs_pos
    have hmgf := azuma_mgf_bound m K D a c hc hmean hbound s
    calc
      probEvent (pathLaw m K)
        (fun x => t ≤ ∑ k : Fin m, D k (pathPrefix (k.val + 1) k.isLt x))
        ≤ Real.exp (-s * t) * Real.exp (s ^ 2 * V / 8) :=
          hch.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
      _ = Real.exp (-2 * t ^ 2 / V) := by
          rw [← Real.exp_add]; congr 1; dsimp [s]; field_simp [hV.ne']; ring

/-- Discrete Azuma-Hoeffding inequality (two-sided) for an adaptive bounded-difference martingale. -/
theorem azuma_hoeffding_martingale_two_sided {α : Type*} [Fintype α] (m : ℕ)
    (K : (k : Fin m) → (Fin k.val → α) → ProbDistribution α)
    (D : (k : Fin m) → (Fin (k.val + 1) → α) → ℝ)
    (a : (k : Fin m) → (Fin k.val → α) → ℝ)
    (c : Fin m → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hmean : ∀ k h, probExpect (K k h) (fun y => D k (Fin.snoc h y)) = 0)
    (hbound : ∀ k h y, a k h ≤ D k (Fin.snoc h y) ∧ D k (Fin.snoc h y) ≤ a k h + c k)
    {t : ℝ} (ht : 0 ≤ t) (hV : 0 < ∑ k : Fin m, (c k) ^ 2) :
    probEvent (pathLaw m K)
      (fun x => t ≤ |∑ k : Fin m, D k (pathPrefix (k.val + 1) k.isLt x)|) ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ k : Fin m, (c k) ^ 2) := by
  have h1 := azuma_hoeffding_martingale m K D a c hc hmean hbound ht hV
  have hmean_neg : ∀ k h, probExpect (K k h) (fun y => -D k (Fin.snoc h y)) = 0 := by
    intro k h
    have : probExpect (K k h) (fun y => (-1 : ℝ) * D k (Fin.snoc h y)) = (-1 : ℝ) * 0 := by
      rw [probExpect_smul, hmean k h]
    simpa using this
  have hbound_neg : ∀ k h y, -(a k h + c k) ≤ -D k (Fin.snoc h y) ∧
      -D k (Fin.snoc h y) ≤ -(a k h + c k) + c k := by
    intro k h y
    exact ⟨neg_le_neg (hbound k h y).2, by linarith [(hbound k h y).1]⟩
  have h2 := azuma_hoeffding_martingale m K (fun k x => -D k x) (fun k h => -(a k h + c k))
    c hc hmean_neg hbound_neg ht hV
  have hsplit : probEvent (pathLaw m K)
      (fun x => t ≤ |∑ k : Fin m, D k (pathPrefix (k.val + 1) k.isLt x)|) ≤
      probEvent (pathLaw m K)
        (fun x => t ≤ ∑ k : Fin m, D k (pathPrefix (k.val + 1) k.isLt x)) +
      probEvent (pathLaw m K)
        (fun x => t ≤ ∑ k : Fin m, -D k (pathPrefix (k.val + 1) k.isLt x)) := by
    calc
      _ ≤ probEvent (pathLaw m K) (fun x =>
            (t ≤ ∑ k : Fin m, D k (pathPrefix (k.val + 1) k.isLt x)) ∨
            (t ≤ ∑ k : Fin m, -D k (pathPrefix (k.val + 1) k.isLt x))) := by
          apply probEvent_mono
          intro x hx
          rw [Finset.sum_neg_distrib]
          exact le_abs.mp hx
      _ ≤ _ := probEvent_union_le _ _ _
  linarith

/-! ### Lemma G.2 (`lem:median-amp`): Amplifying One Run by Odd-Majority Voting / Medians -/

/-- The number of subsets of `Fin (2 * k + 1)` of cardinality `k + 1` is at most `2^(2 * k)`. -/
lemma card_powersetCard_half_le (k : ℕ) :
    (Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (2 * k + 1)))).card ≤ 2 ^ (2 * k) := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
    have := Nat.choose_symm (show k + 1 ≤ 2 * k + 1 by omega)
    simpa [show 2 * k + 1 - (k + 1) = k by omega] using this.symm
  have hsum := Nat.sum_range_choose (2 * k + 1)
  have hle : (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) ≤
      ∑ i ∈ Finset.range (2 * k + 1 + 1), (2 * k + 1).choose i := by
    have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (2 * k + 1 + 1) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_range]
      omega
    have h1 := Finset.sum_le_sum_of_subset (f := fun i => (2 * k + 1).choose i) hsub
    simpa [Finset.sum_pair (show k ≠ k + 1 by omega)] using h1
  rw [hsum, ← hsymm] at hle
  have hpow : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by ring
  omega

/-- **Lemma G.2 (`lem:median-amp`):** If each of `b = 2 * k + 1` independent runs fails with
    probability at most `p`, then the probability that at least `(b + 1) / 2 = k + 1` runs fail
    is at most `2 ^ (b - 1) * p ^ ((b + 1) / 2)`. -/
theorem lem_median_amp {α : Type*} [Fintype α] (k : ℕ)
    (dist : Fin (2 * k + 1) → ProbDistribution α)
    (fail : Fin (2 * k + 1) → α → Prop) [∀ i, DecidablePred (fail i)]
    {p : ℝ} (hp0 : 0 ≤ p) (hfail : ∀ i, probEvent (dist i) (fail i) ≤ p) :
    probEvent (probProdPi dist)
      (fun x => k + 1 ≤ (Finset.univ.filter (fun i => fail i (x i))).card) ≤
      (2 : ℝ) ^ (2 * k) * p ^ (k + 1) := by
  classical
  let majSets := Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (2 * k + 1)))
  -- If at least `k + 1` runs fail, some `(k + 1)`-subset of runs all fail.
  have hsub : probEvent (probProdPi dist)
      (fun x => k + 1 ≤ (Finset.univ.filter (fun i => fail i (x i))).card) ≤
      probEvent (probProdPi dist) (fun x => ∃ S ∈ majSets, ∀ i ∈ S, fail i (x i)) := by
    apply probEvent_mono
    intro x hx
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hx
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
    intro i hi
    have := hSsub hi
    simpa using this
  -- For a fixed `(k + 1)`-subset `S`, independence gives `Pr(∀ i ∈ S, fail i) ≤ p ^ (k + 1)`.
  have hfixed : ∀ S ∈ majSets,
      probEvent (probProdPi dist) (fun x => ∀ i ∈ S, fail i (x i)) ≤ p ^ (k + 1) := by
    intro S hS
    have hScard : S.card = k + 1 := (Finset.mem_powersetCard.mp hS).2
    rw [probEvent_eq_expect]
    have hind : (fun x : Fin (2 * k + 1) → α => if ∀ i ∈ S, fail i (x i) then (1 : ℝ) else 0) =
        (fun x => ∏ i : Fin (2 * k + 1), if i ∈ S then (if fail i (x i) then (1 : ℝ) else 0) else 1) := by
      funext x
      split_ifs with hall
      · symm
        apply Finset.prod_eq_one
        intro i _
        split_ifs with hi hfi
        · rfl
        · exact False.elim (hfi (hall i hi))
        · rfl
      · push Not at hall
        rcases hall with ⟨i, hiS, hni⟩
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [hiS, hni]
    rw [hind, probExpect_prodPi_prod dist
      (fun i y => if i ∈ S then (if fail i y then (1 : ℝ) else 0) else 1)]
    calc
      ∏ i : Fin (2 * k + 1),
        probExpect (dist i) (fun y => if i ∈ S then (if fail i y then (1 : ℝ) else 0) else 1)
        = ∏ i ∈ S, probEvent (dist i) (fail i) := by
          rw [← Finset.prod_subset (Finset.subset_univ S)]
          · refine Finset.prod_congr rfl fun i hi => ?_
            simp [hi, probEvent_eq_expect]
          · intro i _ hi
            simp [hi, probExpect_const]
      _ ≤ ∏ _i ∈ S, p :=
          finset_prod_le_prod_nonneg (fun i _ => probEvent_nonneg _ _) (fun i _ => hfail i)
      _ = p ^ (k + 1) := by rw [Finset.prod_const, hScard]
  calc
    probEvent (probProdPi dist)
      (fun x => k + 1 ≤ (Finset.univ.filter (fun i => fail i (x i))).card)
      ≤ ∑ S ∈ majSets, probEvent (probProdPi dist) (fun x => ∀ i ∈ S, fail i (x i)) :=
        hsub.trans (probEvent_biUnion_le _ majSets _)
    _ ≤ ∑ _S ∈ majSets, p ^ (k + 1) := Finset.sum_le_sum hfixed
    _ = (majSets.card : ℝ) * p ^ (k + 1) := by simp [Finset.sum_const]
    _ ≤ (2 : ℝ) ^ (2 * k) * p ^ (k + 1) := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp0 _)
        exact_mod_cast card_powersetCard_half_le k

private lemma countP_ofFn_eq_card_filter {α : Type*} {n : ℕ} (f : Fin n → α) (p : α → Bool) :
    (List.ofFn f).countP p = (Finset.univ.filter (fun i : Fin n => p (f i) = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons, ih (fun i => f i.succ)]
    simp only [Finset.card_filter, Fin.sum_univ_succ]
    cases p (f 0) <;> simp [Nat.add_comm]

/-- Real-valued median of `2 * k + 1` real numbers: the middle (`k`-th) entry after sorting. -/
def realMedian {k : ℕ} (v : Fin (2 * k + 1) → ℝ) : ℝ :=
  ((List.ofFn v).mergeSort (· ≤ ·)).getD k 0

/-- Real-valued median of `2 * k + 1` numbers lies within `[a, b]` whenever strictly more than
    half (i.e. at least `k + 1`) of the entries lie in `[a, b]`. -/
lemma median_mem_Icc_of_strict_majority {k : ℕ} (v : Fin (2 * k + 1) → ℝ) {a b : ℝ}
    (hmaj : k + 1 ≤ (Finset.univ.filter (fun i => a ≤ v i ∧ v i ≤ b)).card) :
    a ≤ realMedian v ∧ realMedian v ≤ b := by
  let sorted := (List.ofFn v).mergeSort (· ≤ ·)
  let med := realMedian v
  change a ≤ med ∧ med ≤ b
  have hlen : sorted.length = 2 * k + 1 := by
    simp [sorted, List.length_mergeSort]
  have hk_lt : k < sorted.length := by omega
  have hperm : sorted.Perm (List.ofFn v) := List.mergeSort_perm _ _
  have hpair : sorted.Pairwise (· ≤ ·) := by
    have hp := List.pairwise_mergeSort (le := fun x y : ℝ => decide (x ≤ y))
      (fun x y z hxy hyz => by simp only [decide_eq_true_eq] at hxy hyz ⊢; exact le_trans hxy hyz)
      (fun x y => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total x y)
      (List.ofFn v)
    simpa [sorted] using hp
  have hmed_eq : med = sorted[k]'hk_lt := by
    change sorted.getD k 0 = sorted[k]'hk_lt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
    rfl
  -- Count elements in `sorted` with `x ≤ b` (at least `k + 1`) and `a ≤ x` (at least `k + 1`).
  have hcount_in : k + 1 ≤ sorted.countP (fun x => decide (a ≤ x ∧ x ≤ b)) := by
    rw [hperm.countP_eq, countP_ofFn_eq_card_filter]
    simpa only [decide_eq_true_eq] using hmaj
  have hsorted_ofFn :
      sorted = List.ofFn (fun j : Fin (2 * k + 1) => sorted[j.val]'(by omega)) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]
  have hcnt_sorted : sorted.countP (fun x => decide (a ≤ x ∧ x ≤ b)) =
      (Finset.univ.filter (fun j : Fin (2 * k + 1) =>
        a ≤ sorted[j.val]'(by omega) ∧ sorted[j.val]'(by omega) ≤ b)).card := by
    conv_lhs => rw [hsorted_ofFn]
    rw [countP_ofFn_eq_card_filter]
    simp only [decide_eq_true_eq]
  constructor
  · -- Show `a ≤ sorted[k]`: if `sorted[k] < a`, then all indices `j ≤ k` have `sorted[j] < a`,
    -- leaving at most `k` elements `≥ a`, contradicting `k + 1 ≤ countP`.
    by_contra hlt
    push Not at hlt
    rw [hmed_eq] at hlt
    have hbad : ∀ j : Fin (2 * k + 1), j.val ≤ k → sorted[j.val]'(by omega) < a := by
      intro j hj
      rcases eq_or_lt_of_le hj with hjk | hltj
      · simpa [hjk] using hlt
      · exact lt_of_le_of_lt (List.pairwise_iff_getElem.mp hpair j.val k (by omega) hk_lt hltj) hlt
    have hle_cnt : sorted.countP (fun x => decide (a ≤ x ∧ x ≤ b)) ≤ k := by
      rw [hcnt_sorted]
      have hsub : Finset.univ.filter (fun j : Fin (2 * k + 1) =>
            a ≤ sorted[j.val]'(by omega) ∧ sorted[j.val]'(by omega) ≤ b) ⊆
          Finset.univ.filter (fun j : Fin (2 * k + 1) => k < j.val) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hle
        push Not at hle
        linarith [hbad j hle]
      have hcard_gt : (Finset.univ.filter (fun j : Fin (2 * k + 1) => k < j.val)).card = k := by
        have : (Finset.univ.filter (fun j : Fin (2 * k + 1) => k < j.val)).card =
            ((Finset.range (2 * k + 1)).filter (fun j => k < j)).card := by
          refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
            exact ⟨j.isLt, hj⟩
          · intro j1 _ j2 _ h; exact Fin.ext h
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_range] at hj
            exact ⟨⟨j, hj.1⟩, by simp [hj.2], rfl⟩
        rw [this]
        have heq : (Finset.range (2 * k + 1)).filter (fun j => k < j) =
            Finset.Ico (k + 1) (2 * k + 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [heq, Nat.card_Ico]; omega
      exact (Finset.card_le_card hsub).trans hcard_gt.le
    omega
  · -- Show `sorted[k] ≤ b`: symmetric argument on `j ≥ k`.
    by_contra hgt
    push Not at hgt
    rw [hmed_eq] at hgt
    have hbad : ∀ j : Fin (2 * k + 1), k ≤ j.val → b < sorted[j.val]'(by omega) := by
      intro j hj
      rcases eq_or_lt_of_le hj with hjk | hltj
      · simpa [← hjk] using hgt
      · exact lt_of_lt_of_le hgt (List.pairwise_iff_getElem.mp hpair k j.val hk_lt (by omega) hltj)
    have hle_cnt : sorted.countP (fun x => decide (a ≤ x ∧ x ≤ b)) ≤ k := by
      rw [hcnt_sorted]
      have hsub : Finset.univ.filter (fun j : Fin (2 * k + 1) =>
            a ≤ sorted[j.val]'(by omega) ∧ sorted[j.val]'(by omega) ≤ b) ⊆
          Finset.univ.filter (fun j : Fin (2 * k + 1) => j.val < k) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hge
        push Not at hge
        linarith [hbad j hge]
      have hcard_lt : (Finset.univ.filter (fun j : Fin (2 * k + 1) => j.val < k)).card = k := by
        have : (Finset.univ.filter (fun j : Fin (2 * k + 1) => j.val < k)).card =
            ((Finset.range (2 * k + 1)).filter (fun j => j < k)).card := by
          refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
            exact ⟨j.isLt, hj⟩
          · intro j1 _ j2 _ h; exact Fin.ext h
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_range] at hj
            exact ⟨⟨j, hj.1⟩, by simp [hj.2], rfl⟩
        rw [this]
        have heq : (Finset.range (2 * k + 1)).filter (fun j => j < k) = Finset.range k := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [heq, Finset.card_range]
      exact (Finset.card_le_card hsub).trans hcard_lt.le
    omega

/-- **Lemma G.2 (`lem:median-amp`, coordinatewise median version):**
    If each of `b = 2 * k + 1` independent runs fails to estimate every coordinate of a list
    `μ : Fin M → ℝ` within additive error `ε` with probability at most `p`, then the coordinatewise
    median `fun j => realMedian (fun i => est i (x i) j)` fails on the list with probability at
    most `2 ^ (2 * k) * p ^ (k + 1)`. -/
theorem lem_median_amp_coordwise {α : Type*} [Fintype α] (k M : ℕ)
    (dist : Fin (2 * k + 1) → ProbDistribution α)
    (est : Fin (2 * k + 1) → α → Fin M → ℝ) (μ : Fin M → ℝ) {ε p : ℝ}
    (hp0 : 0 ≤ p)
    (hfail : ∀ i : Fin (2 * k + 1),
      probEvent (dist i) (fun y => ∃ j : Fin M, ε < |est i y j - μ j|) ≤ p) :
    probEvent (probProdPi dist)
      (fun x => ∃ j : Fin M, ε < |realMedian (fun i => est i (x i) j) - μ j|) ≤
      (2 : ℝ) ^ (2 * k) * p ^ (k + 1) := by
  classical
  let fail : Fin (2 * k + 1) → α → Prop := fun i y => ∃ j : Fin M, ε < |est i y j - μ j|
  have hmono : probEvent (probProdPi dist)
      (fun x => ∃ j : Fin M, ε < |realMedian (fun i => est i (x i) j) - μ j|) ≤
      probEvent (probProdPi dist)
        (fun x => k + 1 ≤ (Finset.univ.filter (fun i => fail i (x i))).card) := by
    apply probEvent_mono
    intro x hx
    by_contra hlt
    push Not at hlt
    rcases hx with ⟨j, hj⟩
    have hcomp_card :
        (Finset.univ.filter (fun i : Fin (2 * k + 1) => fail i (x i))).card +
        (Finset.univ.filter (fun i : Fin (2 * k + 1) => ¬ fail i (x i))).card = 2 * k + 1 := by
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin (2 * k + 1),
          (if fail i (x i) then 1 else 0) + (if ¬ fail i (x i) then 1 else 0) = 1 := by
        intro i; by_cases h : fail i (x i) <;> simp [h]
      simp_rw [h1]
      simp
    have hgood_ge : k + 1 ≤ (Finset.univ.filter (fun i : Fin (2 * k + 1) => ¬ fail i (x i))).card := by
      omega
    have hsub : Finset.univ.filter (fun i : Fin (2 * k + 1) => ¬ fail i (x i)) ⊆
        Finset.univ.filter (fun i : Fin (2 * k + 1) =>
          μ j - ε ≤ est i (x i) j ∧ est i (x i) j ≤ μ j + ε) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fail] at hi ⊢
      push Not at hi
      have hij := abs_le.mp (hi j)
      constructor <;> linarith
    have hmaj : k + 1 ≤ (Finset.univ.filter (fun i : Fin (2 * k + 1) =>
        μ j - ε ≤ est i (x i) j ∧ est i (x i) j ≤ μ j + ε)).card :=
      hgood_ge.trans (Finset.card_le_card hsub)
    have hmed := median_mem_Icc_of_strict_majority (fun i => est i (x i) j) hmaj
    have habs : |realMedian (fun i => est i (x i) j) - μ j| ≤ ε :=
      abs_le.mpr ⟨by linarith [hmed.1], by linarith [hmed.2]⟩
    linarith
  exact hmono.trans (lem_median_amp k dist fail hp0 hfail)

end FiniteProb

/-! ## Section 3: Divergences on Finite Distributions -/

section Divergences

/-- Absolute continuity `p ≪ q`: whenever `q x = 0`, we also have `p x = 0`. -/
def AbsCont {α : Type*} [Fintype α] (p q : ProbDistribution α) : Prop :=
  ∀ x : α, (q x : ℝ) = 0 → (p x : ℝ) = 0

lemma absCont_refl {α : Type*} [Fintype α] (p : ProbDistribution α) : AbsCont p p :=
  fun _ h => h

lemma absCont_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) {p q : ProbDistribution α} (h : AbsCont p q) :
    AbsCont (probMap g p) (probMap g q) := by
  intro y hy
  rw [probMap_apply] at hy ⊢
  have hq0 : ∀ x ∈ Finset.univ.filter (fun x => g x = y), (q x : ℝ) = 0 := by
    intro x hx
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => prob_nonneg q z)).mp hy x hx
  exact Finset.sum_eq_zero fun x hx => h x (hq0 x hx)

/-- Kullback-Leibler divergence `D(p ‖ q)` in nats on a finite type. -/
def klDiv {α : Type*} [Fintype α] (p q : ProbDistribution α) : ℝ :=
  ∑ x : α, if (p x : ℝ) = 0 then 0 else (p x : ℝ) * Real.log ((p x : ℝ) / (q x : ℝ))

/-- Total variation distance `TV(p, q) = (1/2) ∑ |p x - q x|`. -/
def tvDist {α : Type*} [Fintype α] (p q : ProbDistribution α) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |(p x : ℝ) - (q x : ℝ)|

/-- Squared Hellinger distance in the paper's convention (`app_pool_lower.tex` L230):
    `H^2(p, q) = ∑ (√(p x) - √(q x))^2`. -/
def hellingerSq {α : Type*} [Fintype α] (p q : ProbDistribution α) : ℝ :=
  ∑ x : α, (Real.sqrt (p x : ℝ) - Real.sqrt (q x : ℝ)) ^ 2

/-- Pearson χ² divergence `χ²(p ‖ q) = ∑ (p x - q x)^2 / q x`. -/
def chiSqDiv {α : Type*} [Fintype α] (p q : ProbDistribution α) : ℝ :=
  ∑ x : α, if (q x : ℝ) = 0 then 0 else ((p x : ℝ) - (q x : ℝ)) ^ 2 / (q x : ℝ)

/-- Binary KL divergence `D(Ber(a) ‖ Ber(b))` in nats. -/
def binaryKL (a b : ℝ) : ℝ :=
  (if a = 0 then 0 else a * Real.log (a / b)) +
  (if 1 - a = 0 then 0 else (1 - a) * Real.log ((1 - a) / (1 - b)))

lemma tvDist_nonneg {α : Type*} [Fintype α] (p q : ProbDistribution α) :
    0 ≤ tvDist p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma tvDist_comm {α : Type*} [Fintype α] (p q : ProbDistribution α) :
    tvDist p q = tvDist q p := by
  simp only [tvDist]
  congr 1
  exact Finset.sum_congr rfl fun x _ => abs_sub_comm _ _

lemma tvDist_triangle {α : Type*} [Fintype α] (p q r : ProbDistribution α) :
    tvDist p r ≤ tvDist p q + tvDist q r := by
  simp only [tvDist, ← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum fun x _ => abs_sub_le _ _ _

lemma tvDist_eq_pos_part {α : Type*} [Fintype α] (p q : ProbDistribution α) :
    tvDist p q = ∑ x ∈ Finset.univ.filter (fun x => (q x : ℝ) ≤ (p x : ℝ)),
      ((p x : ℝ) - (q x : ℝ)) := by
  classical
  have hsum0 : ∑ x : α, ((p x : ℝ) - (q x : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, p.normalized, q.normalized, sub_self]
  let S := Finset.univ.filter (fun x : α => (q x : ℝ) ≤ (p x : ℝ))
  let Sc := Finset.univ.filter (fun x : α => ¬ ((q x : ℝ) ≤ (p x : ℝ)))
  have hsplit_abs : ∑ x : α, |(p x : ℝ) - (q x : ℝ)| =
      (∑ x ∈ S, ((p x : ℝ) - (q x : ℝ))) + (∑ x ∈ Sc, ((q x : ℝ) - (p x : ℝ))) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => (q x : ℝ) ≤ (p x : ℝ))]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact abs_of_nonneg (sub_nonneg.mpr hx)
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
      rw [abs_of_neg (sub_neg.mpr hx), neg_sub]
  have hsplit_diff : (∑ x ∈ S, ((p x : ℝ) - (q x : ℝ))) - (∑ x ∈ Sc, ((q x : ℝ) - (p x : ℝ))) = 0 := by
    have hneg : ∑ x ∈ Sc, ((p x : ℝ) - (q x : ℝ)) = -∑ x ∈ Sc, ((q x : ℝ) - (p x : ℝ)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    calc
      (∑ x ∈ S, ((p x : ℝ) - (q x : ℝ))) - (∑ x ∈ Sc, ((q x : ℝ) - (p x : ℝ)))
        = (∑ x ∈ S, ((p x : ℝ) - (q x : ℝ))) + (∑ x ∈ Sc, ((p x : ℝ) - (q x : ℝ))) := by
            rw [hneg]; ring
      _ = ∑ x : α, ((p x : ℝ) - (q x : ℝ)) :=
            Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => (q x : ℝ) ≤ (p x : ℝ)) _
      _ = 0 := hsum0
  rw [tvDist, hsplit_abs]
  linarith

lemma abs_event_diff_le_tvDist {α : Type*} [Fintype α] (p q : ProbDistribution α)
    (E : α → Prop) [DecidablePred E] :
    |probEvent p E - probEvent q E| ≤ tvDist p q := by
  classical
  have hle : ∀ (p' q' : ProbDistribution α), probEvent p' E - probEvent q' E ≤ tvDist p' q' := by
    intro p' q'
    rw [tvDist_eq_pos_part, probEvent, probEvent, ← Finset.sum_sub_distrib]
    calc
      ∑ x ∈ Finset.univ.filter E, ((p' x : ℝ) - (q' x : ℝ))
        ≤ ∑ x ∈ Finset.univ.filter E, max ((p' x : ℝ) - (q' x : ℝ)) 0 :=
          Finset.sum_le_sum fun _ _ => le_max_left _ _
      _ ≤ ∑ x : α, max ((p' x : ℝ) - (q' x : ℝ)) 0 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => le_max_right _ _)
      _ = ∑ x ∈ Finset.univ.filter (fun x => (q' x : ℝ) ≤ (p' x : ℝ)), ((p' x : ℝ) - (q' x : ℝ)) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => (q' x : ℝ) ≤ (p' x : ℝ))]
          have h1 : ∑ x ∈ Finset.univ.filter (fun x => (q' x : ℝ) ≤ (p' x : ℝ)),
              max ((p' x : ℝ) - (q' x : ℝ)) 0 =
              ∑ x ∈ Finset.univ.filter (fun x => (q' x : ℝ) ≤ (p' x : ℝ)), ((p' x : ℝ) - (q' x : ℝ)) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact max_eq_left (sub_nonneg.mpr hx)
          have h2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ (q' x : ℝ) ≤ (p' x : ℝ)),
              max ((p' x : ℝ) - (q' x : ℝ)) 0 = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
            exact max_eq_right (sub_nonpos.mpr hx.le)
          rw [h1, h2, add_zero]
  rw [abs_le]
  constructor
  · have := hle q p; rw [tvDist_comm] at this; linarith
  · exact hle p q

/-- Gibbs' inequality: `D(p ‖ q) ≥ 0` whenever `p ≪ q`. -/
theorem kl_nonneg {α : Type*} [Fintype α] {p q : ProbDistribution α} (hac : AbsCont p q) :
    0 ≤ klDiv p q := by
  have hterm : ∀ x : α,
      (p x : ℝ) - (q x : ℝ) ≤
        if (p x : ℝ) = 0 then 0 else (p x : ℝ) * Real.log ((p x : ℝ) / (q x : ℝ)) := by
    intro x
    split_ifs with hp0
    · linarith [prob_nonneg q x]
    · have hp_pos : 0 < (p x : ℝ) := lt_of_le_of_ne (prob_nonneg p x) (Ne.symm hp0)
      have hq_ne : (q x : ℝ) ≠ 0 := fun hq0 => hp0 (hac x hq0)
      have hq_pos : 0 < (q x : ℝ) := lt_of_le_of_ne (prob_nonneg q x) (Ne.symm hq_ne)
      have hlog : Real.log ((q x : ℝ) / (p x : ℝ)) ≤ (q x : ℝ) / (p x : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      have hneg : -Real.log ((q x : ℝ) / (p x : ℝ)) = Real.log ((p x : ℝ) / (q x : ℝ)) := by
        rw [Real.log_div hq_pos.ne' hp_pos.ne', Real.log_div hp_pos.ne' hq_pos.ne']; ring
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hp_pos.ne', mul_one] at hmul
      have hmul' : (p x : ℝ) - (q x : ℝ) ≤ (p x : ℝ) * -Real.log ((q x : ℝ) / (p x : ℝ)) := by
        linarith
      rwa [hneg] at hmul'
  calc
    (0 : ℝ) = ∑ x : α, ((p x : ℝ) - (q x : ℝ)) := by
        rw [Finset.sum_sub_distrib, p.normalized, q.normalized, sub_self]
    _ ≤ klDiv p q := Finset.sum_le_sum fun x _ => hterm x

/-- `D(p ‖ q) ≤ χ²(p ‖ q)` whenever `p ≪ q`. -/
theorem kl_le_chiSq {α : Type*} [Fintype α] {p q : ProbDistribution α} (hac : AbsCont p q) :
    klDiv p q ≤ chiSqDiv p q := by
  have hterm : ∀ x : α,
      (if (p x : ℝ) = 0 then 0 else (p x : ℝ) * Real.log ((p x : ℝ) / (q x : ℝ))) ≤
        (if (q x : ℝ) = 0 then 0 else ((p x : ℝ) - (q x : ℝ)) ^ 2 / (q x : ℝ)) +
        ((p x : ℝ) - (q x : ℝ)) := by
    intro x
    by_cases hq0 : (q x : ℝ) = 0
    · have hp0 : (p x : ℝ) = 0 := hac x hq0
      simp [hp0, hq0]
    · have hq_pos : 0 < (q x : ℝ) := lt_of_le_of_ne (prob_nonneg q x) (Ne.symm hq0)
      simp only [hq0, ↓reduceIte]
      by_cases hp0 : (p x : ℝ) = 0
      · simp only [hp0, ↓reduceIte]
        have : (0 - (q x : ℝ)) ^ 2 / (q x : ℝ) + (0 - (q x : ℝ)) = 0 := by
          field_simp [hq_pos.ne']; ring
        linarith
      · simp only [hp0, ↓reduceIte]
        have hp_pos : 0 < (p x : ℝ) := lt_of_le_of_ne (prob_nonneg p x) (Ne.symm hp0)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hp_pos hq_pos)
        have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
        have hid : (p x : ℝ) * ((p x : ℝ) / (q x : ℝ) - 1) =
            ((p x : ℝ) - (q x : ℝ)) ^ 2 / (q x : ℝ) + ((p x : ℝ) - (q x : ℝ)) := by
          field_simp [hq_pos.ne']; ring
        linarith
  calc
    klDiv p q ≤ ∑ x : α, ((if (q x : ℝ) = 0 then 0 else ((p x : ℝ) - (q x : ℝ)) ^ 2 / (q x : ℝ)) +
        ((p x : ℝ) - (q x : ℝ))) := Finset.sum_le_sum fun x _ => hterm x
    _ = chiSqDiv p q + (∑ x : α, ((p x : ℝ) - (q x : ℝ))) := Finset.sum_add_distrib
    _ = chiSqDiv p q := by
        rw [Finset.sum_sub_distrib, p.normalized, q.normalized, sub_self, add_zero]

/-- **Clipped-ratio KL inequality (`eq:lb-clipped`, `app_causal_lb.tex` L42–46):**
    Writing `r x = q x / p x`, for any `0 ≤ f x ≤ r x` on the support of `p`,
    `D(p ‖ q) ≤ (1 - E_p f) + 2 E_p (f - 1)^2 + E_p [1_{r < 1/2} ln(1/r)]`. -/
theorem kl_clipped_bound {α : Type*} [Fintype α] {p q : ProbDistribution α}
    (hac : AbsCont p q) (f : α → ℝ)
    (hf : ∀ x, (p x : ℝ) ≠ 0 → 0 ≤ f x ∧ f x ≤ (q x : ℝ) / (p x : ℝ)) :
    let r := fun x => (q x : ℝ) / (p x : ℝ)
    klDiv p q ≤
      (1 - probExpect p f) + 2 * probExpect p (fun x => (f x - 1) ^ 2) +
      ∑ x : α, if (p x : ℝ) ≠ 0 ∧ r x < 1 / 2 then (p x : ℝ) * Real.log (1 / r x) else 0 := by
  intro r
  -- Pointwise scalar inequality: for `u ≤ 1/2`, `-log(1 - u) ≤ u + 2 u^2`.
  have hlog_taylor : ∀ t : ℝ, 1 / 2 ≤ t → -Real.log t ≤ (1 - t) + 2 * (t - 1) ^ 2 := by
    intro t ht
    let g : ℝ → ℝ := fun u => u + 2 * u ^ 2 + Real.log (1 - u)
    have hg0 : g 0 = 0 := by simp [g]
    have hg_deriv : ∀ u < (1 : ℝ), HasDerivAt g (1 + 4 * u - 1 / (1 - u)) u := by
      intro u hu
      have h1 : HasDerivAt (fun x : ℝ => x + 2 * x ^ 2) (1 + 4 * u) u := by
        have ha := hasDerivAt_id u
        have hb : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * u) u := by
          have := (hasDerivAt_pow 2 u).const_mul 2
          have hv : 2 * ((2 : ℕ) * u ^ (2 - 1)) = 4 * u := by norm_num; ring
          rwa [hv] at this
        exact ha.fun_add hb
      have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - u)) u := by
        have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
          have := (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
          simpa using this
        exact hsub.log (sub_pos.mpr hu).ne'
      have hsum := h1.fun_add h2
      have hv : 1 + 4 * u + -1 / (1 - u) = 1 + 4 * u - 1 / (1 - u) := by ring
      rwa [hv] at hsum
    set u := 1 - t
    have hu_le : u ≤ 1 / 2 := by linarith
    have hg_nonneg : 0 ≤ g u := by
      rcases le_total 0 u with hu0 | hu0
      · have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
          · intro x hx
            exact (hg_deriv x (by linarith [hx.2])).continuousAt.continuousWithinAt
          · intro x hx
            rw [interior_Icc] at hx
            exact (hg_deriv x (by linarith [hx.2])).differentiableAt.differentiableWithinAt
          · intro x hx
            rw [interior_Icc] at hx
            rw [(hg_deriv x (by linarith [hx.2])).deriv]
            have h1x : 0 < 1 - x := by linarith [hx.2]
            have hnum : 0 ≤ x * (3 - 4 * x) := by nlinarith [hx.1, hx.2]
            have hrew : 1 + 4 * x - 1 / (1 - x) = x * (3 - 4 * x) / (1 - x) := by
              field_simp [h1x.ne']; ring
            rw [hrew]; exact div_nonneg hnum h1x.le
        have := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu_le⟩ hu0
        simpa [hg0] using this
      · have hanti : AntitoneOn g (Set.Iic 0) := by
          apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
          · intro x hx
            exact (hg_deriv x (by linarith [show x ≤ 0 from hx])).continuousAt.continuousWithinAt
          · intro x hx
            rw [interior_Iic] at hx
            exact (hg_deriv x (by linarith [show x < 0 from hx])).differentiableAt.differentiableWithinAt
          · intro x hx
            rw [interior_Iic] at hx
            have hx0 : x < 0 := hx
            rw [(hg_deriv x (by linarith)).deriv]
            have h1x : 0 < 1 - x := by linarith
            have hnum : x * (3 - 4 * x) ≤ 0 := by nlinarith
            have hrew : 1 + 4 * x - 1 / (1 - x) = x * (3 - 4 * x) / (1 - x) := by
              field_simp [h1x.ne']; ring
            rw [hrew]; exact div_nonpos_of_nonpos_of_nonneg hnum h1x.le
        have := hanti hu0 (Set.mem_Iic.mpr le_rfl) hu0
        simpa [hg0] using this
    dsimp [g, u] at hg_nonneg
    have ht1 : 1 - (1 - t) = t := by ring
    rw [ht1] at hg_nonneg
    linarith [show (1 - t) ^ 2 = (t - 1) ^ 2 by ring]
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  -- Combine pointwise over all `x`.
  have hpt : ∀ x : α,
      (if (p x : ℝ) = 0 then 0 else (p x : ℝ) * Real.log ((p x : ℝ) / (q x : ℝ))) ≤
      (p x : ℝ) * (1 - f x + 2 * (f x - 1) ^ 2) +
      (if (p x : ℝ) ≠ 0 ∧ r x < 1 / 2 then (p x : ℝ) * Real.log (1 / r x) else 0) := by
    intro x
    by_cases hp0 : (p x : ℝ) = 0
    · simp [hp0]
    · have hp_pos : 0 < (p x : ℝ) := lt_of_le_of_ne (prob_nonneg p x) (Ne.symm hp0)
      have hq_ne : (q x : ℝ) ≠ 0 := fun hq0 => hp0 (hac x hq0)
      have hq_pos : 0 < (q x : ℝ) := lt_of_le_of_ne (prob_nonneg q x) (Ne.symm hq_ne)
      have hr_pos : 0 < r x := div_pos hq_pos hp_pos
      have hlog_eq : Real.log ((p x : ℝ) / (q x : ℝ)) = -Real.log (r x) := by
        dsimp [r]; rw [Real.log_div hp_pos.ne' hq_pos.ne', Real.log_div hq_pos.ne' hp_pos.ne']; ring
      have hlog_inv : Real.log (1 / r x) = -Real.log (r x) := by
        rw [one_div, Real.log_inv]
      simp only [hp0, ↓reduceIte, hlog_eq]
      by_cases hfhalf : 1 / 2 ≤ f x
      · have hrf : 1 / 2 ≤ r x := hfhalf.trans (hf x hp0).2
        have hnot : ¬ ((p x : ℝ) ≠ 0 ∧ r x < 1 / 2) := fun h => not_lt.mpr hrf h.2
        simp only [hnot, ↓reduceIte, add_zero]
        apply mul_le_mul_of_nonneg_left _ hp_pos.le
        have hmono : -Real.log (r x) ≤ -Real.log (f x) :=
          neg_le_neg (Real.log_le_log (by linarith) (hf x hp0).2)
        exact hmono.trans (hlog_taylor (f x) hfhalf)
      · push Not at hfhalf
        have hquad_ge_one : 1 ≤ 1 - f x + 2 * (f x - 1) ^ 2 := by nlinarith
        by_cases hrhalf : r x < 1 / 2
        · split_ifs with hcond
          · rw [hlog_inv]
            have : 0 ≤ (p x : ℝ) * (1 - f x + 2 * (f x - 1) ^ 2) :=
              mul_nonneg hp_pos.le (by linarith)
            linarith
          · exact False.elim (hcond ⟨hp0, hrhalf⟩)
        · push Not at hrhalf
          have hnot : ¬ ((p x : ℝ) ≠ 0 ∧ r x < 1 / 2) := fun h => not_le.mpr h.2 hrhalf
          simp only [hnot, ↓reduceIte, add_zero]
          apply mul_le_mul_of_nonneg_left _ hp_pos.le
          have h1 : -Real.log (r x) ≤ Real.log 2 := by
            have := Real.log_le_log (show (0 : ℝ) < 1 / 2 by norm_num) hrhalf
            rw [one_div, Real.log_inv] at this
            linarith
          linarith
  calc
    klDiv p q ≤ ∑ x : α,
        ((p x : ℝ) * (1 - f x + 2 * (f x - 1) ^ 2) +
          (if (p x : ℝ) ≠ 0 ∧ r x < 1 / 2 then (p x : ℝ) * Real.log (1 / r x) else 0)) :=
      Finset.sum_le_sum fun x _ => hpt x
    _ = (∑ x : α, (p x : ℝ) * (1 - f x + 2 * (f x - 1) ^ 2)) +
        ∑ x : α, (if (p x : ℝ) ≠ 0 ∧ r x < 1 / 2 then (p x : ℝ) * Real.log (1 / r x) else 0) :=
      Finset.sum_add_distrib
    _ = (1 - probExpect p f) + 2 * probExpect p (fun x => (f x - 1) ^ 2) +
        ∑ x : α, (if (p x : ℝ) ≠ 0 ∧ r x < 1 / 2 then (p x : ℝ) * Real.log (1 / r x) else 0) := by
      congr 1
      have hexp : ∑ x : α, (p x : ℝ) * (1 - f x + 2 * (f x - 1) ^ 2) =
          (∑ x : α, (p x : ℝ)) - (∑ x : α, (p x : ℝ) * f x) +
          2 * (∑ x : α, (p x : ℝ) * (f x - 1) ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hexp, p.normalized]; rfl

/-- Finite log-sum inequality: for `a_i ≥ 0`, `b_i ≥ 0` with `b_i = 0 → a_i = 0`,
    `(∑ a_i) * log ((∑ a_i) / (∑ b_i)) ≤ ∑ a_i * log (a_i / b_i)`. -/
lemma log_sum_ineq {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hac : ∀ i ∈ s, b i = 0 → a i = 0) :
    let A := ∑ i ∈ s, a i
    let B := ∑ i ∈ s, b i
    (if A = 0 then 0 else A * Real.log (A / B)) ≤
      ∑ i ∈ s, if a i = 0 then 0 else a i * Real.log (a i / b i) := by
  intro A B
  by_cases hA : A = 0
  · simp only [hA, ↓reduceIte]
    have ha0 : ∀ i ∈ s, a i = 0 := fun i hi =>
      (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA i hi
    have hzero : ∑ i ∈ s, (if a i = 0 then (0 : ℝ) else a i * Real.log (a i / b i)) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [ha0 i hi]
    rw [hzero]
  · simp only [hA, ↓reduceIte]
    have hA_pos : 0 < A := lt_of_le_of_ne (Finset.sum_nonneg ha) (Ne.symm hA)
    have hB_pos : 0 < B := by
      have hB_nn : 0 ≤ B := Finset.sum_nonneg hb
      apply lt_of_le_of_ne hB_nn
      intro hB0
      have hb0 : ∀ i ∈ s, b i = 0 := fun i hi =>
        (Finset.sum_eq_zero_iff_of_nonneg hb).mp hB0.symm i hi
      exact hA (Finset.sum_eq_zero fun i hi => hac i hi (hb0 i hi))
    have hpt : ∀ i ∈ s,
        a i * Real.log (A / B) + (a i - b i * (A / B)) ≤
          if a i = 0 then 0 else a i * Real.log (a i / b i) := by
      intro i hi
      by_cases hai : a i = 0
      · simp only [hai, ↓reduceIte, zero_mul, zero_add, zero_sub]
        have : 0 ≤ b i * (A / B) := mul_nonneg (hb i hi) (div_nonneg hA_pos.le hB_pos.le)
        linarith
      · simp only [hai, ↓reduceIte]
        have hai_pos : 0 < a i := lt_of_le_of_ne (ha i hi) (Ne.symm hai)
        have hbi_ne : b i ≠ 0 := fun h0 => hai (hac i hi h0)
        have hbi_pos : 0 < b i := lt_of_le_of_ne (hb i hi) (Ne.symm hbi_ne)
        have hratio_pos : 0 < (b i / a i) * (A / B) :=
          mul_pos (div_pos hbi_pos hai_pos) (div_pos hA_pos hB_pos)
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        have hlog_eq : Real.log ((b i / a i) * (A / B)) =
            Real.log (A / B) - Real.log (a i / b i) := by
          rw [Real.log_mul (div_pos hbi_pos hai_pos).ne' (div_pos hA_pos hB_pos).ne',
            Real.log_div hbi_pos.ne' hai_pos.ne', Real.log_div hai_pos.ne' hbi_pos.ne']
          ring
        rw [hlog_eq] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hai_pos.le
        have hsimp : a i * ((b i / a i) * (A / B) - 1) = b i * (A / B) - a i := by
          field_simp [hai_pos.ne']
        rw [hsimp] at hmul
        linarith
    have hsum := Finset.sum_le_sum hpt
    have hlhs : ∑ i ∈ s, (a i * Real.log (A / B) + (a i - b i * (A / B))) = A * Real.log (A / B) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
      change A * Real.log (A / B) + (A - B * (A / B)) = A * Real.log (A / B)
      rw [mul_div_cancel₀ _ hB_pos.ne', sub_self, add_zero]
    linarith

/-- Classical data-processing inequality for KL divergence under any deterministic map `g`. -/
theorem data_processing_kl {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) {p q : ProbDistribution α} (hac : AbsCont p q) :
    klDiv (probMap g p) (probMap g q) ≤ klDiv p q := by
  simp only [klDiv, probMap_apply]
  calc
    ∑ y : β, (if (∑ x ∈ Finset.univ.filter (fun x => g x = y), (p x : ℝ)) = 0 then 0 else
        (∑ x ∈ Finset.univ.filter (fun x => g x = y), (p x : ℝ)) *
          Real.log ((∑ x ∈ Finset.univ.filter (fun x => g x = y), (p x : ℝ)) /
            (∑ x ∈ Finset.univ.filter (fun x => g x = y), (q x : ℝ))))
      ≤ ∑ y : β, ∑ x ∈ Finset.univ.filter (fun x => g x = y),
          (if (p x : ℝ) = 0 then 0 else (p x : ℝ) * Real.log ((p x : ℝ) / (q x : ℝ))) := by
        refine Finset.sum_le_sum fun y _ => ?_
        exact log_sum_ineq _ (fun x => (p x : ℝ)) (fun x => (q x : ℝ))
          (fun x _ => prob_nonneg p x) (fun x _ => prob_nonneg q x) (fun x _ h => hac x h)
    _ = ∑ x : α, (if (p x : ℝ) = 0 then 0 else (p x : ℝ) * Real.log ((p x : ℝ) / (q x : ℝ))) :=
        Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) _

/-- Binary data-processing inequality: for any event `E`, `D(Ber(p(E)) ‖ Ber(q(E))) ≤ D(p ‖ q)`. -/
theorem binary_dpi_kl {α : Type*} [Fintype α] {p q : ProbDistribution α} (hac : AbsCont p q)
    (E : α → Prop) [DecidablePred E] :
    binaryKL (probEvent p E) (probEvent q E) ≤ klDiv p q := by
  let g : α → Fin 2 := fun x => if E x then 0 else 1
  have hdpi := data_processing_kl g hac
  have h0 : ∀ r : ProbDistribution α, (probMap g r 0 : ℝ) = probEvent r E := by
    intro r
    rw [probMap_apply, probEvent]
    congr 1; ext x; simp [g]
  have h1 : ∀ r : ProbDistribution α, (probMap g r 1 : ℝ) = 1 - probEvent r E := by
    intro r
    rw [probMap_apply, ← probEvent_compl, probEvent]
    congr 1; ext x; simp [g]
  have heq : klDiv (probMap g p) (probMap g q) = binaryKL (probEvent p E) (probEvent q E) := by
    simp [klDiv, Fin.sum_univ_two, h0, h1, binaryKL]
  rwa [← heq]

/-- Explicit lower bound on `binaryKL a b` (`app_causal_lb.tex` L29–30):
    for `0 ≤ a ≤ 1` and `0 < b < 1`, `a * log(1 / b) - log 2 ≤ binaryKL a b`. -/
theorem binaryKL_ge_mul_log_inv {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    a * Real.log (1 / b) - Real.log 2 ≤ binaryKL a b := by
  -- Use `a * log a + (1 - a) * log (1 - a) ≥ -log 2` (from Gibbs against uniform `(1/2, 1/2)`).
  have hent : -Real.log 2 ≤
      (if a = 0 then 0 else a * Real.log a) +
      (if 1 - a = 0 then 0 else (1 - a) * Real.log (1 - a)) := by
    let pA : ProbDistribution (Fin 2) := ProbDistribution.mk'
      (fun i => if i = 0 then a else 1 - a)
      (fun i => by fin_cases i <;> simp [ha0, sub_nonneg.mpr ha1])
      (by simp [Fin.sum_univ_two])
    let u2 : ProbDistribution (Fin 2) := ProbDistribution.mk'
      (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) (by simp)
    have hkl := kl_nonneg (p := pA) (q := u2) (fun i hi => by
      change (1 / 2 : ℝ) = 0 at hi; norm_num at hi)
    have hkl' : 0 ≤ (if a = 0 then 0 else a * Real.log (a / (1 / 2))) +
        (if 1 - a = 0 then 0 else (1 - a) * Real.log ((1 - a) / (1 / 2))) := by
      have hp0 : (pA 0 : ℝ) = a := by simp [pA, ProbDistribution.mk']
      have hp1 : (pA 1 : ℝ) = 1 - a := by simp [pA, ProbDistribution.mk']
      have hu0 : (u2 0 : ℝ) = 1 / 2 := rfl
      have hu1 : (u2 1 : ℝ) = 1 / 2 := rfl
      simpa [klDiv, Fin.sum_univ_two, hp0, hp1, hu0, hu1] using hkl
    have hrew1 : (if a = 0 then (0 : ℝ) else a * Real.log (a / (1 / 2))) =
        (if a = 0 then 0 else a * Real.log a) + a * Real.log 2 := by
      split_ifs with h
      · simp [h]
      · have hap : 0 < a := lt_of_le_of_ne ha0 (Ne.symm h)
        rw [div_div_eq_mul_div, div_one, Real.log_mul hap.ne' (by norm_num)]; ring
    have hrew2 : (if 1 - a = 0 then (0 : ℝ) else (1 - a) * Real.log ((1 - a) / (1 / 2))) =
        (if 1 - a = 0 then 0 else (1 - a) * Real.log (1 - a)) + (1 - a) * Real.log 2 := by
      split_ifs with h
      · simp [h]
      · have hap : 0 < 1 - a := lt_of_le_of_ne (sub_nonneg.mpr ha1) (Ne.symm h)
        rw [div_div_eq_mul_div, div_one, Real.log_mul hap.ne' (by norm_num)]; ring
    rw [hrew1, hrew2] at hkl'
    linarith
  have h1 : (if a = 0 then 0 else a * Real.log (a / b)) =
      (if a = 0 then 0 else a * Real.log a) + a * Real.log (1 / b) := by
    split_ifs with h
    · simp [h]
    · have hap : 0 < a := lt_of_le_of_ne ha0 (Ne.symm h)
      rw [Real.log_div hap.ne' hb0.ne', one_div, Real.log_inv]; ring
  have h2 : (if 1 - a = 0 then 0 else (1 - a) * Real.log (1 - a)) ≤
      (if 1 - a = 0 then 0 else (1 - a) * Real.log ((1 - a) / (1 - b))) := by
    split_ifs with h
    · exact le_rfl
    · have hap : 0 < 1 - a := lt_of_le_of_ne (sub_nonneg.mpr ha1) (Ne.symm h)
      have hbp : 0 < 1 - b := sub_pos.mpr hb1
      have hlog : Real.log (1 - b) ≤ 0 := Real.log_nonpos hbp.le (by linarith)
      rw [Real.log_div hap.ne' hbp.ne']
      nlinarith
  unfold binaryKL
  linarith

/-- Pinsker's inequality: `2 * (tvDist p q)^2 ≤ klDiv p q` whenever `p ≪ q`. -/
theorem pinsker_ineq {α : Type*} [Fintype α] {p q : ProbDistribution α} (hac : AbsCont p q) :
    2 * (tvDist p q) ^ 2 ≤ klDiv p q := by
  classical
  let E : α → Prop := fun x => (q x : ℝ) ≤ (p x : ℝ)
  set a := probEvent p E
  set b := probEvent q E
  have htv : tvDist p q = a - b := by
    rw [tvDist_eq_pos_part]
    dsimp only [a, b, probEvent]
    rw [← Finset.sum_sub_distrib]
  have hdpi := binary_dpi_kl hac E
  have ha0 : 0 ≤ a := probEvent_nonneg p E
  have ha1 : a ≤ 1 := probEvent_le_one p E
  have hb0 : 0 ≤ b := probEvent_nonneg q E
  have hb1 : b ≤ 1 := probEvent_le_one q E
  have hba : b ≤ a := by linarith [tvDist_nonneg p q]
  suffices hbin : 2 * (a - b) ^ 2 ≤ binaryKL a b by rw [htv]; exact hbin.trans hdpi
  -- Handle boundary cases `b = 0` or `a = 1` or `a = b`.
  by_cases hab_eq : a = b
  · rw [hab_eq]
    have h0 : binaryKL b b = 0 := by
      unfold binaryKL; split_ifs <;> simp
    rw [h0]; norm_num
  have hba_lt : b < a := lt_of_le_of_ne hba (Ne.symm hab_eq)
  have hb1_lt : b < 1 := lt_of_lt_of_le hba_lt ha1
  have ha0_pos : 0 < a := lt_of_le_of_lt hb0 hba_lt
  by_cases hb_zero : b = 0
  · -- If `b = 0`, then `q(E) = 0`, so by `AbsCont`, `p(E) = 0`, contradicting `a > 0`.
    exfalso
    have hq0 : ∀ x ∈ Finset.univ.filter E, (q x : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => prob_nonneg q _)).mp hb_zero
    have ha_zero : a = 0 := Finset.sum_eq_zero fun x hx => hac x (hq0 x hx)
    linarith
  have hb0_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_zero)
  -- For `b ∈ (0, 1)`, show `φ(x) = binaryKL x b - 2 * (x - b)^2 ≥ 0` on `[b, 1]`.
  let φ : ℝ → ℝ := fun x => binaryKL x b - 2 * (x - b) ^ 2
  let φ' : ℝ → ℝ := fun x => Real.log (x / b) - Real.log ((1 - x) / (1 - b)) - 4 * (x - b)
  have hφ_cont : ContinuousOn φ (Set.Icc b 1) := by
    have h1 : ContinuousOn (fun x : ℝ => if x = 0 then (0 : ℝ) else x * Real.log (x / b)) (Set.Icc b 1) := by
      refine ContinuousOn.congr (f := fun x => x * Real.log (x / b)) ?_ ?_
      · exact continuousOn_id.mul
          ((continuousOn_id.div_const b).log fun x hx => (div_pos (lt_of_lt_of_le hb0_pos hx.1) hb0_pos).ne')
      · intro x hx
        dsimp only
        simp [(lt_of_lt_of_le hb0_pos hx.1).ne']
    have h2 : ContinuousOn
        (fun x : ℝ => if 1 - x = 0 then (0 : ℝ) else (1 - x) * Real.log ((1 - x) / (1 - b)))
        (Set.Icc b 1) := by
      have hbase : ContinuousOn
          (fun x : ℝ => (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - b)) (Set.Icc b 1) := by
        have hcomp : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
          Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
        exact hcomp.continuousOn.sub
          ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
      refine hbase.congr ?_
      intro x _
      dsimp only
      by_cases hx1 : 1 - x = 0
      · simp [hx1]
      · simp only [hx1, ↓reduceIte]
        rw [Real.log_div hx1 (sub_pos.mpr hb1_lt).ne']; ring
    have h3 : ContinuousOn (fun x : ℝ => 2 * (x - b) ^ 2) (Set.Icc b 1) :=
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn
    exact (h1.add h2).sub h3
  have hφ_deriv : ∀ x ∈ Set.Ioo b 1, HasDerivAt φ (φ' x) x := by
    intro x hx
    have hx0 : 0 < x := lt_trans hb0_pos hx.1
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have h1b : 0 < 1 - b := sub_pos.mpr hb1_lt
    have heq : ∀ᶠ y in nhds x, φ y =
        y * Real.log (y / b) + (1 - y) * Real.log ((1 - y) / (1 - b)) - 2 * (y - b) ^ 2 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      have hy0 : y ≠ 0 := (lt_trans hb0_pos hy.1).ne'
      have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
      simp [φ, binaryKL, hy0, hy1]
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    have hd1 : HasDerivAt (fun y => y * Real.log (y / b)) (Real.log (x / b) + 1) x := by
      have hlog : HasDerivAt (fun y => Real.log (y / b)) (1 / x) x := by
        have := ((hasDerivAt_id' x).div_const b).log (div_pos hx0 hb0_pos).ne'
        have hv : 1 / b / (x / b) = 1 / x := by field_simp [hx0.ne', hb0_pos.ne']
        rwa [hv] at this
      have hm := (hasDerivAt_id' x).fun_mul hlog
      have hv : 1 * Real.log (x / b) + x * (1 / x) = Real.log (x / b) + 1 := by
        rw [one_mul, mul_one_div_cancel hx0.ne']
      rwa [hv] at hm
    have hd2 : HasDerivAt (fun y => (1 - y) * Real.log ((1 - y) / (1 - b)))
        (-Real.log ((1 - x) / (1 - b)) - 1) x := by
      have hsub : HasDerivAt (fun y => 1 - y) (-1) x := by
        have := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
        simpa using this
      have hlog : HasDerivAt (fun y => Real.log ((1 - y) / (1 - b))) (-1 / (1 - x)) x := by
        have := (hsub.div_const (1 - b)).log (div_pos hx1 h1b).ne'
        have hv : -1 / (1 - b) / ((1 - x) / (1 - b)) = -1 / (1 - x) := by
          field_simp [hx1.ne', h1b.ne']
        rwa [hv] at this
      have hm := hsub.fun_mul hlog
      have hv : -1 * Real.log ((1 - x) / (1 - b)) + (1 - x) * (-1 / (1 - x)) =
          -Real.log ((1 - x) / (1 - b)) - 1 := by
        field_simp [hx1.ne']; ring
      rwa [hv] at hm
    have hd3 : HasDerivAt (fun y => 2 * (y - b) ^ 2) (4 * (x - b)) x := by
      have hlin : HasDerivAt (fun y => y - b) 1 x := (hasDerivAt_id' x).sub_const b
      have hsq : HasDerivAt (fun y => (y - b) * (y - b)) (1 * (x - b) + (x - b) * 1) x :=
        hlin.fun_mul hlin
      have h2 := hsq.const_mul 2
      have hfn : (fun y : ℝ => 2 * ((y - b) * (y - b))) = (fun y => 2 * (y - b) ^ 2) := by
        funext y; ring
      have hv : 2 * (1 * (x - b) + (x - b) * 1) = 4 * (x - b) := by ring
      rwa [hfn, hv] at h2
    have hall := (hd1.fun_add hd2).fun_sub hd3
    have hv : Real.log (x / b) + 1 + (-Real.log ((1 - x) / (1 - b)) - 1) - 4 * (x - b) = φ' x := by
      dsimp [φ']; ring
    rwa [hv] at hall
  have hφ'_deriv : ∀ x ∈ Set.Ioo b 1, HasDerivAt φ' (1 / (x * (1 - x)) - 4) x := by
    intro x hx
    have hx0 : 0 < x := lt_trans hb0_pos hx.1
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have h1b : 0 < 1 - b := sub_pos.mpr hb1_lt
    have hd1 : HasDerivAt (fun y => Real.log (y / b)) (1 / x) x := by
      have := ((hasDerivAt_id' x).div_const b).log (div_pos hx0 hb0_pos).ne'
      have hv : 1 / b / (x / b) = 1 / x := by field_simp [hx0.ne', hb0_pos.ne']
      rwa [hv] at this
    have hd2 : HasDerivAt (fun y => Real.log ((1 - y) / (1 - b))) (-1 / (1 - x)) x := by
      have hsub : HasDerivAt (fun y => 1 - y) (-1) x := by
        have := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
        simpa using this
      have := (hsub.div_const (1 - b)).log (div_pos hx1 h1b).ne'
      have hv : -1 / (1 - b) / ((1 - x) / (1 - b)) = -1 / (1 - x) := by
        field_simp [hx1.ne', h1b.ne']
      rwa [hv] at this
    have hd3 : HasDerivAt (fun y => 4 * (y - b)) 4 x := by
      simpa using ((hasDerivAt_id x).sub_const b).const_mul 4
    have hall := (hd1.fun_sub hd2).fun_sub hd3
    have hv : 1 / x - -1 / (1 - x) - 4 = 1 / (x * (1 - x)) - 4 := by
      field_simp [hx0.ne', hx1.ne']; ring
    rwa [hv] at hall
  have hφ'_nonneg : ∀ x ∈ Set.Ioo b 1, 0 ≤ φ' x := by
    intro x hx
    have hmono : MonotoneOn φ' (Set.Ico b 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico b 1)
      · intro y hy
        have hy0 : 0 < y := lt_of_lt_of_le hb0_pos hy.1
        have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
        have h1b : 0 < 1 - b := sub_pos.mpr hb1_lt
        have hc1 := ((continuousAt_id.div_const b).log (div_pos hy0 hb0_pos).ne')
        have hc2 := (((continuousAt_const.sub continuousAt_id).div_const (1 - b)).log
          (div_pos hy1 h1b).ne')
        have hc3 : ContinuousAt (fun z : ℝ => 4 * (z - b)) y :=
          continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
        exact ((hc1.sub hc2).sub hc3).continuousWithinAt
      · intro y hy
        rw [interior_Ico] at hy
        exact (hφ'_deriv y hy).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ico] at hy
        rw [(hφ'_deriv y hy).deriv]
        have hy0 : 0 < y := lt_trans hb0_pos hy.1
        have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
        have hprod : y * (1 - y) ≤ 1 / 4 := by nlinarith [sq_nonneg (y - 1 / 2)]
        have hdiv : 4 ≤ 1 / (y * (1 - y)) := by
          rw [le_div_iff₀ (mul_pos hy0 hy1)]; linarith
        linarith
    have hφ'b : φ' b = 0 := by
      simp [φ', div_self hb0_pos.ne', div_self (sub_pos.mpr hb1_lt).ne']
    have := hmono ⟨le_rfl, hb1_lt⟩ ⟨hx.1.le, hx.2⟩ hx.1.le
    linarith
  have hφ_mono : MonotoneOn φ (Set.Icc b 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc b 1) hφ_cont
    · intro x hx
      rw [interior_Icc] at hx
      exact (hφ_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hφ_deriv x hx).deriv]
      exact hφ'_nonneg x hx
  have hφb : φ b = 0 := by
    simp [φ, binaryKL, hb0_pos.ne', (sub_pos.mpr hb1_lt).ne', div_self]
  have hge := hφ_mono ⟨le_rfl, hb1_lt.le⟩ ⟨hba, ha1⟩ hba
  dsimp [φ] at hge
  linarith

/-- **Gap-based binary KL lower bound (`app_causal_lb.tex` L29–30):**
    If an event has probability `p` vs `q` with `0 < q < 1`, `0 ≤ p ≤ 1`, and `p - q ≥ 1/6`, then
    `D(Ber(p) ‖ Ber(q)) ≥ (1 / 126) * log(1 / q)`. -/
theorem binaryKL_ge_gap {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hgap : 1 / 6 ≤ p - q) :
    (1 / 126 : ℝ) * Real.log (1 / q) ≤ binaryKL p q := by
  have hlog_pos : 0 < Real.log (1 / q) :=
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hq0).mpr hq1)
  by_cases hbig : 7 * Real.log 2 ≤ Real.log (1 / q)
  · have hmul := binaryKL_ge_mul_log_inv hp0 hp1 hq0 hq1
    have hp_ge : 1 / 6 ≤ p := by linarith
    have h1 : (1 / 6 : ℝ) * Real.log (1 / q) ≤ p * Real.log (1 / q) :=
      mul_le_mul_of_nonneg_right hp_ge hlog_pos.le
    linarith
  · push Not at hbig
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hlog_lt7 : Real.log (1 / q) < 7 := by linarith
    let bP : ProbDistribution (Fin 2) := ProbDistribution.mk'
      (fun i => if i = 0 then p else 1 - p)
      (fun i => by fin_cases i <;> simp [hp0, sub_nonneg.mpr hp1])
      (by simp [Fin.sum_univ_two])
    let bQ : ProbDistribution (Fin 2) := ProbDistribution.mk'
      (fun i => if i = 0 then q else 1 - q)
      (fun i => by fin_cases i <;> simp [hq0.le, sub_nonneg.mpr hq1.le])
      (by simp [Fin.sum_univ_two])
    have hac : AbsCont bP bQ := by
      intro i hi
      fin_cases i
      · change q = 0 at hi; linarith
      · change 1 - q = 0 at hi; linarith
    have hpin := pinsker_ineq hac
    have htv : tvDist bP bQ = p - q := by
      have hp0' : (bP 0 : ℝ) = p := by simp [bP, ProbDistribution.mk']
      have hp1' : (bP 1 : ℝ) = 1 - p := by simp [bP, ProbDistribution.mk']
      have hq0' : (bQ 0 : ℝ) = q := by simp [bQ, ProbDistribution.mk']
      have hq1' : (bQ 1 : ℝ) = 1 - q := by simp [bQ, ProbDistribution.mk']
      simp only [tvDist, Fin.sum_univ_two, hp0', hp1', hq0', hq1']
      have h1 : |p - q| = p - q := abs_of_nonneg (by linarith)
      have h2 : |1 - p - (1 - q)| = p - q := by
        rw [show 1 - p - (1 - q) = -(p - q) by ring, abs_neg, abs_of_nonneg (by linarith)]
      rw [h1, h2]; ring
    have hkl : klDiv bP bQ = binaryKL p q := by
      have hp0' : (bP 0 : ℝ) = p := by simp [bP, ProbDistribution.mk']
      have hp1' : (bP 1 : ℝ) = 1 - p := by simp [bP, ProbDistribution.mk']
      have hq0' : (bQ 0 : ℝ) = q := by simp [bQ, ProbDistribution.mk']
      have hq1' : (bQ 1 : ℝ) = 1 - q := by simp [bQ, ProbDistribution.mk']
      simp [klDiv, binaryKL, Fin.sum_univ_two, hp0', hp1', hq0', hq1']
    rw [htv, hkl] at hpin
    nlinarith

/-- Total variation vs squared Hellinger (`app_pool_lower.tex` L235):
    `(tvDist p q)^2 ≤ hellingerSq p q`, hence `tvDist p q ≤ √(hellingerSq p q)`. -/
theorem tv_sq_le_hellingerSq {α : Type*} [Fintype α] (p q : ProbDistribution α) :
    (tvDist p q) ^ 2 ≤ hellingerSq p q := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset α))
    (f := fun x => |Real.sqrt (p x : ℝ) - Real.sqrt (q x : ℝ)|)
    (g := fun x => Real.sqrt (p x : ℝ) + Real.sqrt (q x : ℝ))
  have hlhs : ∑ x : α, |(p x : ℝ) - (q x : ℝ)| =
      ∑ x : α, |Real.sqrt (p x : ℝ) - Real.sqrt (q x : ℝ)| *
        (Real.sqrt (p x : ℝ) + Real.sqrt (q x : ℝ)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hpos : 0 ≤ Real.sqrt (p x : ℝ) + Real.sqrt (q x : ℝ) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← abs_of_nonneg hpos, ← abs_mul]
    congr 1
    have hp := Real.mul_self_sqrt (prob_nonneg p x)
    have hq := Real.mul_self_sqrt (prob_nonneg q x)
    nlinarith
  have hsq1 : ∑ x : α, |Real.sqrt (p x : ℝ) - Real.sqrt (q x : ℝ)| ^ 2 = hellingerSq p q := by
    simp [hellingerSq]
  have hsq2 : ∑ x : α, (Real.sqrt (p x : ℝ) + Real.sqrt (q x : ℝ)) ^ 2 ≤ 4 := by
    calc
      ∑ x : α, (Real.sqrt (p x : ℝ) + Real.sqrt (q x : ℝ)) ^ 2
        ≤ ∑ x : α, (2 * (p x : ℝ) + 2 * (q x : ℝ)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hp := Real.sq_sqrt (prob_nonneg p x)
          have hq := Real.sq_sqrt (prob_nonneg q x)
          nlinarith [sq_nonneg (Real.sqrt (p x : ℝ) - Real.sqrt (q x : ℝ))]
      _ = 2 * (∑ x : α, (p x : ℝ)) + 2 * (∑ x : α, (q x : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 4 := by rw [p.normalized, q.normalized]; ring
  rw [tvDist, mul_pow, hlhs]
  have hcs' : (∑ x : α, |Real.sqrt (p x : ℝ) - Real.sqrt (q x : ℝ)| *
      (Real.sqrt (p x : ℝ) + Real.sqrt (q x : ℝ))) ^ 2 ≤ hellingerSq p q * 4 := by
    calc
      _ ≤ (∑ x : α, |Real.sqrt (p x : ℝ) - Real.sqrt (q x : ℝ)| ^ 2) *
          (∑ x : α, (Real.sqrt (p x : ℝ) + Real.sqrt (q x : ℝ)) ^ 2) := hcs
      _ = hellingerSq p q * ∑ x : α, (Real.sqrt (p x : ℝ) + Real.sqrt (q x : ℝ)) ^ 2 := by
          rw [hsq1]
      _ ≤ hellingerSq p q * 4 :=
          mul_le_mul_of_nonneg_left hsq2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

theorem tv_hellinger_bound {α : Type*} [Fintype α] (p q : ProbDistribution α) :
    tvDist p q ≤ Real.sqrt (hellingerSq p q) := by
  have := Real.sqrt_le_sqrt (tv_sq_le_hellingerSq p q)
  rwa [Real.sqrt_sq (tvDist_nonneg p q)] at this

/-- Chain rule for KL divergence on joint distributions `probBind p K` vs `probBind q L`. -/
theorem kl_chain_rule {α β : Type*} [Fintype α] [Fintype β]
    (p q : ProbDistribution α) (K L : α → ProbDistribution β)
    (hac_base : AbsCont p q)
    (hac_step : ∀ x, (p x : ℝ) ≠ 0 → AbsCont (K x) (L x)) :
    klDiv (probBind p K) (probBind q L) =
      klDiv p q + probExpect p (fun x => klDiv (K x) (L x)) := by
  simp only [klDiv, probBind_apply, Fintype.sum_prod_type, probExpect, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hpx : (p x : ℝ) = 0
  · simp [hpx]
  · have hpx_pos : 0 < (p x : ℝ) := lt_of_le_of_ne (prob_nonneg p x) (Ne.symm hpx)
    have hqx_ne : (q x : ℝ) ≠ 0 := fun h0 => hpx (hac_base x h0)
    have hqx_pos : 0 < (q x : ℝ) := lt_of_le_of_ne (prob_nonneg q x) (Ne.symm hqx_ne)
    simp only [hpx, ↓reduceIte]
    have hinner : ∑ y : β,
        (if (p x : ℝ) * (K x y : ℝ) = 0 then (0 : ℝ) else
          (p x : ℝ) * (K x y : ℝ) * Real.log (((p x : ℝ) * (K x y : ℝ)) / ((q x : ℝ) * (L x y : ℝ)))) =
        ∑ y : β,
          ((p x : ℝ) * (K x y : ℝ) * Real.log ((p x : ℝ) / (q x : ℝ)) +
            (p x : ℝ) * (if (K x y : ℝ) = 0 then 0 else (K x y : ℝ) * Real.log ((K x y : ℝ) / (L x y : ℝ)))) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hky : (K x y : ℝ) = 0
      · simp [hky]
      · have hky_pos : 0 < (K x y : ℝ) := lt_of_le_of_ne (prob_nonneg (K x) y) (Ne.symm hky)
        have hly_ne : (L x y : ℝ) ≠ 0 := fun h0 => hky (hac_step x hpx y h0)
        have hly_pos : 0 < (L x y : ℝ) := lt_of_le_of_ne (prob_nonneg (L x) y) (Ne.symm hly_ne)
        have hmul_ne : (p x : ℝ) * (K x y : ℝ) ≠ 0 := mul_ne_zero hpx hky
        simp only [hmul_ne, hky, ↓reduceIte]
        rw [mul_div_mul_comm, Real.log_mul (div_pos hpx_pos hqx_pos).ne' (div_pos hky_pos hly_pos).ne']
        ring
    refine hinner.trans ?_
    rw [Finset.sum_add_distrib]
    congr 1
    have hfactor : ∑ y : β, (p x : ℝ) * (K x y : ℝ) * Real.log ((p x : ℝ) / (q x : ℝ)) =
        (p x : ℝ) * (∑ y : β, (K x y : ℝ)) * Real.log ((p x : ℝ) / (q x : ℝ)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hfactor, (K x).normalized, mul_one]

/-- Chain rule for total variation distance on joint distributions `probBind p K` vs `probBind q L`. -/
theorem tv_chain_rule {α β : Type*} [Fintype α] [Fintype β]
    (p q : ProbDistribution α) (K L : α → ProbDistribution β) :
    tvDist (probBind p K) (probBind q L) ≤
      tvDist p q + probExpect p (fun x => tvDist (K x) (L x)) := by
  simp only [tvDist, probBind_apply, Fintype.sum_prod_type, probExpect, Finset.mul_sum]
  have hstep : ∀ x : α,
      (1 / 2 : ℝ) * ∑ y : β, |(p x : ℝ) * (K x y : ℝ) - (q x : ℝ) * (L x y : ℝ)| ≤
      (1 / 2 : ℝ) * |(p x : ℝ) - (q x : ℝ)| +
      (p x : ℝ) * ((1 / 2 : ℝ) * ∑ y : β, |(K x y : ℝ) - (L x y : ℝ)|) := by
    intro x
    have htri : ∀ y : β,
        |(p x : ℝ) * (K x y : ℝ) - (q x : ℝ) * (L x y : ℝ)| ≤
        (p x : ℝ) * |(K x y : ℝ) - (L x y : ℝ)| + |(p x : ℝ) - (q x : ℝ)| * (L x y : ℝ) := by
      intro y
      have heq : (p x : ℝ) * (K x y : ℝ) - (q x : ℝ) * (L x y : ℝ) =
          (p x : ℝ) * ((K x y : ℝ) - (L x y : ℝ)) + ((p x : ℝ) - (q x : ℝ)) * (L x y : ℝ) := by ring
      rw [heq]
      calc
        |(p x : ℝ) * ((K x y : ℝ) - (L x y : ℝ)) + ((p x : ℝ) - (q x : ℝ)) * (L x y : ℝ)|
          ≤ |(p x : ℝ) * ((K x y : ℝ) - (L x y : ℝ))| + |((p x : ℝ) - (q x : ℝ)) * (L x y : ℝ)| :=
            abs_add_le _ _
        _ = (p x : ℝ) * |(K x y : ℝ) - (L x y : ℝ)| + |(p x : ℝ) - (q x : ℝ)| * (L x y : ℝ) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (prob_nonneg p x), abs_of_nonneg (prob_nonneg (L x) y)]
    have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => htri y
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (L x).normalized, mul_one] at hsum
    linarith
  have htotal := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hstep x
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at htotal
  simpa [Finset.mul_sum] using htotal

end Divergences

/-! ## Section 4: Adaptive Quantum Batch Protocols & Adaptive KL Chain Rule -/

section AdaptiveProtocols

/-- A finite adaptive quantum protocol on a `d`-dimensional quantum system with batch size at most
    `B` and classical output type `Out`.

    At each internal node (`step`), the protocol chooses a batch size `k ≤ B`, a finite outcome
    count `m > 0`, a genuine `k`-copy quantum measurement `Λ : POVM (Fin m) (Fin k → d)`, and an
    adaptive continuation `next : Fin m → AdaptiveBatchProtocol d Out B`. -/
inductive AdaptiveBatchProtocol (d : Type) [Fintype d] [DecidableEq d]
    (Out : Type) (B : ℕ) : Type 1 where
  | halt (out : Out) : AdaptiveBatchProtocol d Out B
  | step (k : ℕ) (hk : k ≤ B) (m : ℕ) (hm : 0 < m)
      (Λ : POVM (Fin m) (Fin k → d))
      (next : Fin m → AdaptiveBatchProtocol d Out B) :
      AdaptiveBatchProtocol d Out B

namespace AdaptiveBatchProtocol

variable {d : Type} [Fintype d] [DecidableEq d]
variable {Out : Type}
variable {B : ℕ}

/-- A batch-state supply oracle provides a `k`-copy quantum state for each batch size `k ≤ B`.
    - For i.i.d. copies of `ρ : MState d`, use `iidSupply ρ := fun k _ => ρ ⊗ᴹ^ k`.
    - For fresh symmetric batches (`lem:sym-transfer`), supply `ω_k(ρ)`. -/
abbrev BatchSupply (d : Type) [Fintype d] [DecidableEq d] (B : ℕ) :=
  (k : ℕ) → k ≤ B → MState (Fin k → d)

/-- Standard i.i.d. supply of `k` independent copies `ρ ⊗ᴹ^ k` of `ρ : MState d`. -/
def iidSupply (ρ : MState d) : BatchSupply d B :=
  fun k _ => ρ ⊗ᴹ^ k

/-- Classical transcript type of a protocol `P`: a path from the root to a `halt` leaf. -/
def Transcript : AdaptiveBatchProtocol d Out B → Type
  | .halt _ => PUnit
  | .step _ _ m _ _ next => Σ y : Fin m, Transcript (next y)

instance instFintypeTranscript : (P : AdaptiveBatchProtocol d Out B) → Fintype (Transcript P)
  | .halt _ => inferInstanceAs (Fintype PUnit)
  | .step _ _ m _ _ next =>
      letI : ∀ y : Fin m, Fintype (Transcript (next y)) := fun y => instFintypeTranscript (next y)
      inferInstanceAs (Fintype (Σ y : Fin m, Transcript (next y)))

instance instDecidableEqTranscript :
    (P : AdaptiveBatchProtocol d Out B) → DecidableEq (Transcript P)
  | .halt _ => inferInstanceAs (DecidableEq PUnit)
  | .step _ _ m _ _ next =>
      letI : ∀ y : Fin m, DecidableEq (Transcript (next y)) :=
        fun y => instDecidableEqTranscript (next y)
      inferInstanceAs (DecidableEq (Σ y : Fin m, Transcript (next y)))

/-- Final classical output recorded by a transcript. -/
def transcriptOut : {P : AdaptiveBatchProtocol d Out B} → Transcript P → Out
  | .halt out, _ => out
  | .step _ _ _ _ _ _, ⟨_, t⟩ => transcriptOut t

/-- Total number of copies consumed along a transcript. -/
def transcriptCopies : {P : AdaptiveBatchProtocol d Out B} → Transcript P → ℕ
  | .halt _, _ => 0
  | .step k _ _ _ _ _, ⟨_, t⟩ => k + transcriptCopies t

/-- Sum of an arbitrary per-step weight `w k` along a transcript. -/
def transcriptStepSum (w : (k : ℕ) → k ≤ B → ℝ) :
    {P : AdaptiveBatchProtocol d Out B} → Transcript P → ℝ
  | .halt _, _ => 0
  | .step k hk _ _ _ _, ⟨_, t⟩ => w k hk + transcriptStepSum w t

/-- Helper: sum over `Transcript (.step ...)` splits as double sum over outcome `y` and
    continuation transcript `t`. -/
lemma sum_transcript_step {k : ℕ} {hk : k ≤ B} {m : ℕ} {hm : 0 < m}
    {Λ : POVM (Fin m) (Fin k → d)} {next : Fin m → AdaptiveBatchProtocol d Out B}
    (f : Transcript (.step k hk m hm Λ next) → ℝ) :
    ∑ x : Transcript (.step k hk m hm Λ next), f x =
      ∑ y : Fin m, ∑ t : Transcript (next y), f ⟨y, t⟩ :=
  Fintype.sum_sigma (fun x : Σ y : Fin m, Transcript (next y) => f x)

/-- Born-rule probability distribution over transcripts when `P` interacts with `supply`. -/
def transcriptLaw : (P : AdaptiveBatchProtocol d Out B) → BatchSupply d B →
    ProbDistribution (Transcript P)
  | .halt _, _ => ProbDistribution.constant PUnit.unit
  | .step k hk m hm Λ next, supply =>
      let stepDist : ProbDistribution (Fin m) := Λ.measure (supply k hk)
      let contDist : (y : Fin m) → ProbDistribution (Transcript (next y)) :=
        fun y => transcriptLaw (next y) supply
      ProbDistribution.mk'
        (fun ⟨y, t⟩ => (stepDist y : ℝ) * (contDist y t : ℝ))
        (fun ⟨y, t⟩ => mul_nonneg (prob_nonneg stepDist y) (prob_nonneg (contDist y) t))
        (by
          rw [sum_transcript_step (hm := hm)]
          simp_rw [← Finset.mul_sum, (contDist _).normalized, mul_one]
          exact stepDist.normalized)

/-- Born-rule output distribution induced on `Out` by running `P` against `supply`. -/
def outputLaw [Fintype Out] [DecidableEq Out]
    (P : AdaptiveBatchProtocol d Out B) (supply : BatchSupply d B) :
    ProbDistribution Out :=
  probMap transcriptOut (transcriptLaw P supply)

/-- Born-rule output distribution on i.i.d. copies of `ρ : MState d`. -/
def protocolLaw [Fintype Out] [DecidableEq Out]
    (P : AdaptiveBatchProtocol d Out B) (ρ : MState d) :
    ProbDistribution Out :=
  outputLaw P (iidSupply ρ)

/-- Expected total number of copies consumed by `P` against `supply`. -/
def expectedCopiesSupply (P : AdaptiveBatchProtocol d Out B) (supply : BatchSupply d B) : ℝ :=
  probExpect (transcriptLaw P supply) (fun t => (transcriptCopies t : ℝ))

/-- Expected total number of copies consumed by `P` on i.i.d. copies of `ρ`. -/
def expectedCopies (P : AdaptiveBatchProtocol d Out B) (ρ : MState d) : ℝ :=
  expectedCopiesSupply P (iidSupply ρ)

lemma expectedCopiesSupply_halt (out : Out) (supply : BatchSupply d B) :
    expectedCopiesSupply (.halt out : AdaptiveBatchProtocol d Out B) supply = 0 := by
  simp [expectedCopiesSupply, transcriptLaw, transcriptCopies, probExpect]

lemma expectedCopiesSupply_step (k : ℕ) (hk : k ≤ B) (m : ℕ) (hm : 0 < m)
    (Λ : POVM (Fin m) (Fin k → d)) (next : Fin m → AdaptiveBatchProtocol d Out B)
    (supply : BatchSupply d B) :
    expectedCopiesSupply (.step k hk m hm Λ next) supply =
      (k : ℝ) + probExpect (Λ.measure (supply k hk))
        (fun y => expectedCopiesSupply (next y) supply) := by
  unfold expectedCopiesSupply probExpect
  rw [sum_transcript_step]
  have hsplit : ∀ y : Fin m,
      ∑ t : Transcript (next y),
        (transcriptLaw (.step k hk m hm Λ next) supply ⟨y, t⟩ : ℝ) *
          (transcriptCopies (P := .step k hk m hm Λ next) ⟨y, t⟩ : ℝ) =
      (Λ.measure (supply k hk) y : ℝ) * (k : ℝ) +
      (Λ.measure (supply k hk) y : ℝ) *
        ∑ t : Transcript (next y),
          (transcriptLaw (next y) supply t : ℝ) * (transcriptCopies t : ℝ) := by
    intro y
    have h1 : ∀ t : Transcript (next y),
        (transcriptLaw (.step k hk m hm Λ next) supply ⟨y, t⟩ : ℝ) *
          (transcriptCopies (P := .step k hk m hm Λ next) ⟨y, t⟩ : ℝ) =
        (Λ.measure (supply k hk) y : ℝ) * (k : ℝ) * (transcriptLaw (next y) supply t : ℝ) +
        (Λ.measure (supply k hk) y : ℝ) *
          ((transcriptLaw (next y) supply t : ℝ) * (transcriptCopies t : ℝ)) := by
      intro t
      change ((Λ.measure (supply k hk) y : ℝ) * (transcriptLaw (next y) supply t : ℝ)) *
        ((k + transcriptCopies t : ℕ) : ℝ) = _
      rw [Nat.cast_add]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, (transcriptLaw (next y) supply).normalized,
      mul_one]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, (Λ.measure (supply k hk)).normalized,
    one_mul]

/-- Absolute continuity lifts from single-step measurements to full transcripts. -/
lemma transcriptLaw_absCont (P : AdaptiveBatchProtocol d Out B)
    (s₁ s₂ : BatchSupply d B)
    (hac : ∀ (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → d)),
      AbsCont (Λ.measure (s₁ k hk)) (Λ.measure (s₂ k hk))) :
    AbsCont (transcriptLaw P s₁) (transcriptLaw P s₂) := by
  induction P with
  | halt out => exact absCont_refl _
  | step k hk m hm Λ next ih =>
      intro ⟨y, t⟩ h0
      change (Λ.measure (s₂ k hk) y : ℝ) * (transcriptLaw (next y) s₂ t : ℝ) = 0 at h0
      change (Λ.measure (s₁ k hk) y : ℝ) * (transcriptLaw (next y) s₁ t : ℝ) = 0
      rcases mul_eq_zero.mp h0 with hy | ht
      · rw [hac k hk m Λ y hy, zero_mul]
      · rw [ih y t ht, mul_zero]

/-- Exact adaptive KL chain rule for one step of `AdaptiveBatchProtocol`. -/
lemma klDiv_transcriptLaw_step (k : ℕ) (hk : k ≤ B) (m : ℕ) (hm : 0 < m)
    (Λ : POVM (Fin m) (Fin k → d)) (next : Fin m → AdaptiveBatchProtocol d Out B)
    (s₁ s₂ : BatchSupply d B)
    (hac_step : AbsCont (Λ.measure (s₁ k hk)) (Λ.measure (s₂ k hk)))
    (hac_cont : ∀ y, AbsCont (transcriptLaw (next y) s₁) (transcriptLaw (next y) s₂)) :
    klDiv (transcriptLaw (.step k hk m hm Λ next) s₁)
          (transcriptLaw (.step k hk m hm Λ next) s₂) =
      klDiv (Λ.measure (s₁ k hk)) (Λ.measure (s₂ k hk)) +
      probExpect (Λ.measure (s₁ k hk))
        (fun y => klDiv (transcriptLaw (next y) s₁) (transcriptLaw (next y) s₂)) := by
  unfold klDiv probExpect
  rw [sum_transcript_step]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hpy : (Λ.measure (s₁ k hk) y : ℝ) = 0
  · simp only [hpy, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_eq_zero fun t _ => ?_
    change (if (Λ.measure (s₁ k hk) y : ℝ) * (transcriptLaw (next y) s₁ t : ℝ) = 0 then (0 : ℝ) else _) = 0
    simp [hpy]
  · have hpy_pos : 0 < (Λ.measure (s₁ k hk) y : ℝ) :=
      lt_of_le_of_ne (prob_nonneg _ y) (Ne.symm hpy)
    have hqy_ne : (Λ.measure (s₂ k hk) y : ℝ) ≠ 0 := fun h0 => hpy (hac_step y h0)
    have hqy_pos : 0 < (Λ.measure (s₂ k hk) y : ℝ) :=
      lt_of_le_of_ne (prob_nonneg _ y) (Ne.symm hqy_ne)
    simp only [hpy, ↓reduceIte]
    have hinner : ∑ t : Transcript (next y),
        (if (transcriptLaw (.step k hk m hm Λ next) s₁ ⟨y, t⟩ : ℝ) = 0 then (0 : ℝ) else
          (transcriptLaw (.step k hk m hm Λ next) s₁ ⟨y, t⟩ : ℝ) *
            Real.log ((transcriptLaw (.step k hk m hm Λ next) s₁ ⟨y, t⟩ : ℝ) /
              (transcriptLaw (.step k hk m hm Λ next) s₂ ⟨y, t⟩ : ℝ))) =
        ∑ t : Transcript (next y),
          ((Λ.measure (s₁ k hk) y : ℝ) * (transcriptLaw (next y) s₁ t : ℝ) *
              Real.log ((Λ.measure (s₁ k hk) y : ℝ) / (Λ.measure (s₂ k hk) y : ℝ)) +
            (Λ.measure (s₁ k hk) y : ℝ) *
              (if (transcriptLaw (next y) s₁ t : ℝ) = 0 then 0 else
                (transcriptLaw (next y) s₁ t : ℝ) *
                  Real.log ((transcriptLaw (next y) s₁ t : ℝ) /
                    (transcriptLaw (next y) s₂ t : ℝ)))) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      change (if (Λ.measure (s₁ k hk) y : ℝ) * (transcriptLaw (next y) s₁ t : ℝ) = 0 then (0 : ℝ) else
        (Λ.measure (s₁ k hk) y : ℝ) * (transcriptLaw (next y) s₁ t : ℝ) *
          Real.log (((Λ.measure (s₁ k hk) y : ℝ) * (transcriptLaw (next y) s₁ t : ℝ)) /
            ((Λ.measure (s₂ k hk) y : ℝ) * (transcriptLaw (next y) s₂ t : ℝ)))) = _
      by_cases hpt : (transcriptLaw (next y) s₁ t : ℝ) = 0
      · simp [hpt]
      · have hpt_pos : 0 < (transcriptLaw (next y) s₁ t : ℝ) :=
          lt_of_le_of_ne (prob_nonneg _ t) (Ne.symm hpt)
        have hqt_ne : (transcriptLaw (next y) s₂ t : ℝ) ≠ 0 := fun h0 => hpt (hac_cont y t h0)
        have hqt_pos : 0 < (transcriptLaw (next y) s₂ t : ℝ) :=
          lt_of_le_of_ne (prob_nonneg _ t) (Ne.symm hqt_ne)
        have hmul_ne : (Λ.measure (s₁ k hk) y : ℝ) * (transcriptLaw (next y) s₁ t : ℝ) ≠ 0 :=
          mul_ne_zero hpy hpt
        simp only [hmul_ne, hpt, ↓reduceIte]
        rw [mul_div_mul_comm,
          Real.log_mul (div_pos hpy_pos hqy_pos).ne' (div_pos hpt_pos hqt_pos).ne']
        ring
    refine hinner.trans ?_
    rw [Finset.sum_add_distrib]
    congr 1
    have hfactor : ∑ t : Transcript (next y),
        (Λ.measure (s₁ k hk) y : ℝ) * (transcriptLaw (next y) s₁ t : ℝ) *
          Real.log ((Λ.measure (s₁ k hk) y : ℝ) / (Λ.measure (s₂ k hk) y : ℝ)) =
        (Λ.measure (s₁ k hk) y : ℝ) * (∑ t : Transcript (next y), (transcriptLaw (next y) s₁ t : ℝ)) *
          Real.log ((Λ.measure (s₁ k hk) y : ℝ) / (Λ.measure (s₂ k hk) y : ℝ)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hfactor, (transcriptLaw (next y) s₁).normalized, mul_one]

/-- Helper: expectation of `transcriptStepSum w` on a `step` node decomposes cleanly. -/
lemma probExpect_transcriptStepSum_step (k : ℕ) (hk : k ≤ B) (m : ℕ) (hm : 0 < m)
    (Λ : POVM (Fin m) (Fin k → d)) (next : Fin m → AdaptiveBatchProtocol d Out B)
    (s₁ : BatchSupply d B) (w : (k : ℕ) → k ≤ B → ℝ) :
    probExpect (transcriptLaw (.step k hk m hm Λ next) s₁) (transcriptStepSum w) =
      w k hk + probExpect (Λ.measure (s₁ k hk))
        (fun y => probExpect (transcriptLaw (next y) s₁) (transcriptStepSum w)) := by
  unfold probExpect
  rw [sum_transcript_step]
  have hs : ∀ y : Fin m,
      ∑ t : Transcript (next y),
        (transcriptLaw (.step k hk m hm Λ next) s₁ ⟨y, t⟩ : ℝ) *
          transcriptStepSum w (P := .step k hk m hm Λ next) ⟨y, t⟩ =
      (Λ.measure (s₁ k hk) y : ℝ) * w k hk +
      (Λ.measure (s₁ k hk) y : ℝ) *
        ∑ t : Transcript (next y), (transcriptLaw (next y) s₁ t : ℝ) * transcriptStepSum w t := by
    intro y
    have h1 : ∀ t : Transcript (next y),
        (transcriptLaw (.step k hk m hm Λ next) s₁ ⟨y, t⟩ : ℝ) *
          transcriptStepSum w (P := .step k hk m hm Λ next) ⟨y, t⟩ =
        (Λ.measure (s₁ k hk) y : ℝ) * w k hk * (transcriptLaw (next y) s₁ t : ℝ) +
        (Λ.measure (s₁ k hk) y : ℝ) *
          ((transcriptLaw (next y) s₁ t : ℝ) * transcriptStepSum w t) := fun t => by
      change ((Λ.measure (s₁ k hk) y : ℝ) * (transcriptLaw (next y) s₁ t : ℝ)) *
        (w k hk + transcriptStepSum w t) = _
      ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum,
      (transcriptLaw (next y) s₁).normalized, mul_one]
  simp_rw [hs, Finset.sum_add_distrib, ← Finset.sum_mul,
    (Λ.measure (s₁ k hk)).normalized, one_mul]

/-- **Adaptive KL chain rule (general per-step weight):**
    If every `k`-copy measurement `Λ` has `D(Λ(s₁) ‖ Λ(s₂)) ≤ w k hk`, then the full transcript
    divergence is bounded by the expected sum of `w` along the reference transcript. -/
theorem adaptive_kl_chain_rule_weight (P : AdaptiveBatchProtocol d Out B)
    (s₁ s₂ : BatchSupply d B) (w : (k : ℕ) → k ≤ B → ℝ)
    (hac : ∀ (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → d)),
      AbsCont (Λ.measure (s₁ k hk)) (Λ.measure (s₂ k hk)))
    (hstep : ∀ (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → d)),
      klDiv (Λ.measure (s₁ k hk)) (Λ.measure (s₂ k hk)) ≤ w k hk) :
    klDiv (transcriptLaw P s₁) (transcriptLaw P s₂) ≤
      probExpect (transcriptLaw P s₁) (transcriptStepSum w) := by
  induction P with
  | halt out =>
      simp [klDiv, transcriptLaw, transcriptStepSum, probExpect, ProbDistribution.constant]
  | step k hk m hm Λ next ih =>
      rw [klDiv_transcriptLaw_step k hk m hm Λ next s₁ s₂ (hac k hk m Λ)
        (fun y => transcriptLaw_absCont (next y) s₁ s₂ hac),
        probExpect_transcriptStepSum_step]
      exact add_le_add (hstep k hk m Λ) (probExpect_mono _ fun y => ih y)

/-- **Adaptive KL chain rule (linear per-copy rate):**
    If every `k`-copy measurement `Λ` has `D(Λ(s₁) ‖ Λ(s₂)) ≤ rate * k`, then
    `D(transcriptLaw P s₁ ‖ transcriptLaw P s₂) ≤ rate * expectedCopiesSupply P s₁`. -/
theorem adaptive_kl_chain_rule (P : AdaptiveBatchProtocol d Out B)
    (s₁ s₂ : BatchSupply d B) (rate : ℝ)
    (hac : ∀ (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → d)),
      AbsCont (Λ.measure (s₁ k hk)) (Λ.measure (s₂ k hk)))
    (hstep : ∀ (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → d)),
      klDiv (Λ.measure (s₁ k hk)) (Λ.measure (s₂ k hk)) ≤ rate * (k : ℝ)) :
    klDiv (transcriptLaw P s₁) (transcriptLaw P s₂) ≤
      rate * expectedCopiesSupply P s₁ := by
  have h := adaptive_kl_chain_rule_weight P s₁ s₂ (fun k _ => rate * (k : ℝ)) hac hstep
  have heq : ∀ (Q : AdaptiveBatchProtocol d Out B) (t : Transcript Q),
      transcriptStepSum (fun k _ => rate * (k : ℝ)) t = rate * (transcriptCopies t : ℝ) := by
    intro Q t
    induction Q with
    | halt _ => simp [transcriptStepSum, transcriptCopies]
    | step k _ _ _ _ next ih =>
        rcases t with ⟨y, t'⟩
        simp [transcriptStepSum, transcriptCopies, ih y t', mul_add]
  have h2 : probExpect (transcriptLaw P s₁) (transcriptStepSum (fun k _ => rate * (k : ℝ))) =
      rate * expectedCopiesSupply P s₁ := by
    rw [expectedCopiesSupply, ← probExpect_smul]
    congr 1; funext t; exact heq P t
  rwa [h2] at h

/-- **Averaged adaptive KL chain rule over a hidden alternative `θ ~ π`** (Appendix I & K):
    Because the reference history depends ONLY on `s₀` (independent of `θ`), an averaged
    single-step bound `E_θ D(Λ(s₀) ‖ Λ(s₁ θ)) ≤ rate * k` lifts directly to
    `E_θ D(transcriptLaw P s₀ ‖ transcriptLaw P (s₁ θ)) ≤ rate * expectedCopiesSupply P s₀`. -/
theorem adaptive_kl_chain_rule_avg {Θ : Type*} [Fintype Θ]
    (π : ProbDistribution Θ) (P : AdaptiveBatchProtocol d Out B)
    (s₀ : BatchSupply d B) (s₁ : Θ → BatchSupply d B) (rate : ℝ)
    (hac : ∀ (θ : Θ) (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → d)),
      AbsCont (Λ.measure (s₀ k hk)) (Λ.measure (s₁ θ k hk)))
    (hstep : ∀ (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → d)),
      probExpect π (fun θ => klDiv (Λ.measure (s₀ k hk)) (Λ.measure (s₁ θ k hk))) ≤
        rate * (k : ℝ)) :
    probExpect π (fun θ => klDiv (transcriptLaw P s₀) (transcriptLaw P (s₁ θ))) ≤
      rate * expectedCopiesSupply P s₀ := by
  induction P with
  | halt out =>
      rw [expectedCopiesSupply_halt, mul_zero]
      have h0 : ∀ θ, klDiv (transcriptLaw (.halt out : AdaptiveBatchProtocol d Out B) s₀)
          (transcriptLaw (.halt out : AdaptiveBatchProtocol d Out B) (s₁ θ)) = 0 := by
        intro θ; simp [klDiv, transcriptLaw, ProbDistribution.constant]
      simp [probExpect, h0]
  | step k hk m hm Λ next ih =>
      rw [expectedCopiesSupply_step, mul_add]
      have hexp : probExpect π (fun θ =>
          klDiv (transcriptLaw (.step k hk m hm Λ next) s₀)
                (transcriptLaw (.step k hk m hm Λ next) (s₁ θ))) =
          probExpect π (fun θ => klDiv (Λ.measure (s₀ k hk)) (Λ.measure (s₁ θ k hk))) +
          probExpect (Λ.measure (s₀ k hk)) (fun y =>
            probExpect π (fun θ =>
              klDiv (transcriptLaw (next y) s₀) (transcriptLaw (next y) (s₁ θ)))) := by
        have hstep_eq : ∀ θ,
            klDiv (transcriptLaw (.step k hk m hm Λ next) s₀)
                  (transcriptLaw (.step k hk m hm Λ next) (s₁ θ)) =
            klDiv (Λ.measure (s₀ k hk)) (Λ.measure (s₁ θ k hk)) +
            probExpect (Λ.measure (s₀ k hk))
              (fun y => klDiv (transcriptLaw (next y) s₀) (transcriptLaw (next y) (s₁ θ))) :=
          fun θ => klDiv_transcriptLaw_step k hk m hm Λ next s₀ (s₁ θ) (hac θ k hk m Λ)
            (fun y => transcriptLaw_absCont (next y) s₀ (s₁ θ) (hac θ))
        simp_rw [hstep_eq, probExpect_add]
        congr 1
        simp only [probExpect, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun θ _ => by ring
      rw [hexp]
      apply add_le_add (hstep k hk m Λ)
      calc
        probExpect (Λ.measure (s₀ k hk)) (fun y =>
          probExpect π (fun θ => klDiv (transcriptLaw (next y) s₀) (transcriptLaw (next y) (s₁ θ))))
          ≤ probExpect (Λ.measure (s₀ k hk)) (fun y => rate * expectedCopiesSupply (next y) s₀) :=
            probExpect_mono _ fun y => ih y
        _ = rate * probExpect (Λ.measure (s₀ k hk)) (fun y => expectedCopiesSupply (next y) s₀) :=
            probExpect_smul _ _ _

/-- Output KL divergence is bounded by full transcript KL divergence (by classical DPI). -/
theorem adaptive_kl_output_le_transcript [Fintype Out] [DecidableEq Out]
    (P : AdaptiveBatchProtocol d Out B)
    (s₁ s₂ : BatchSupply d B)
    (hac : ∀ (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → d)),
      AbsCont (Λ.measure (s₁ k hk)) (Λ.measure (s₂ k hk))) :
    klDiv (outputLaw P s₁) (outputLaw P s₂) ≤
      klDiv (transcriptLaw P s₁) (transcriptLaw P s₂) :=
  data_processing_kl transcriptOut (transcriptLaw_absCont P s₁ s₂ hac)

/-- Algebraic core of the Appendix I batch-repetition reduction (`app_causal_lb.tex` L15–25):
    if repeating a reference history until `≥ B` copies gives expected repetitions `t > 0`,
    expected copies per repetition `c`, and per-repetition divergence `D₀` with `t * c ≥ B`
    and `t * D₀ ≤ h`, then `D₀ ≤ c * h / B`. -/
theorem adaptive_batch_kl_step_reduction {t c Bval D₀ h : ℝ}
    (ht : 0 < t) (hB : 0 < Bval) (hh : 0 ≤ h)
    (hcopy : Bval ≤ t * c) (hdiv : t * D₀ ≤ h) :
    D₀ ≤ c * h / Bval := by
  rw [le_div_iff₀ hB]
  have h1 : t * (D₀ * Bval) ≤ t * (c * h) := by
    calc
      t * (D₀ * Bval) = (t * D₀) * Bval := by ring
      _ ≤ h * Bval := mul_le_mul_of_nonneg_right hdiv hB.le
      _ ≤ h * (t * c) := mul_le_mul_of_nonneg_left hcopy hh
      _ = t * (c * h) := by ring
  exact le_of_mul_le_mul_left h1 ht

/-- Adaptive TV telescoping (`app:subsec-classical`): if each `k`-copy step has TV error
    at most `w k hk`, then full transcript TV is at most the expected sum of `w`. -/
theorem adaptive_tv_chain_rule (P : AdaptiveBatchProtocol d Out B)
    (s₁ s₂ : BatchSupply d B) (w : (k : ℕ) → k ≤ B → ℝ)
    (hstep : ∀ (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → d)),
      tvDist (Λ.measure (s₁ k hk)) (Λ.measure (s₂ k hk)) ≤ w k hk) :
    tvDist (transcriptLaw P s₁) (transcriptLaw P s₂) ≤
      probExpect (transcriptLaw P s₁) (transcriptStepSum w) := by
  induction P with
  | halt out =>
      simp [tvDist, transcriptLaw, transcriptStepSum, probExpect, ProbDistribution.constant]
  | step k hk m hm Λ next ih =>
      have htv_step : tvDist (transcriptLaw (.step k hk m hm Λ next) s₁)
            (transcriptLaw (.step k hk m hm Λ next) s₂) ≤
          tvDist (Λ.measure (s₁ k hk)) (Λ.measure (s₂ k hk)) +
          probExpect (Λ.measure (s₁ k hk))
            (fun y => tvDist (transcriptLaw (next y) s₁) (transcriptLaw (next y) s₂)) := by
        unfold tvDist probExpect
        rw [sum_transcript_step]
        have hper : ∀ y : Fin m,
            (1 / 2 : ℝ) * ∑ t : Transcript (next y),
              |(transcriptLaw (.step k hk m hm Λ next) s₁ ⟨y, t⟩ : ℝ) -
               (transcriptLaw (.step k hk m hm Λ next) s₂ ⟨y, t⟩ : ℝ)| ≤
            (1 / 2 : ℝ) * |(Λ.measure (s₁ k hk) y : ℝ) - (Λ.measure (s₂ k hk) y : ℝ)| +
            (Λ.measure (s₁ k hk) y : ℝ) * ((1 / 2 : ℝ) * ∑ t : Transcript (next y),
              |(transcriptLaw (next y) s₁ t : ℝ) - (transcriptLaw (next y) s₂ t : ℝ)|) := by
          intro y
          have htri : ∀ t : Transcript (next y),
              |(transcriptLaw (.step k hk m hm Λ next) s₁ ⟨y, t⟩ : ℝ) -
               (transcriptLaw (.step k hk m hm Λ next) s₂ ⟨y, t⟩ : ℝ)| ≤
              (Λ.measure (s₁ k hk) y : ℝ) *
                |(transcriptLaw (next y) s₁ t : ℝ) - (transcriptLaw (next y) s₂ t : ℝ)| +
              |(Λ.measure (s₁ k hk) y : ℝ) - (Λ.measure (s₂ k hk) y : ℝ)| *
                (transcriptLaw (next y) s₂ t : ℝ) := by
            intro t
            change |(Λ.measure (s₁ k hk) y : ℝ) * (transcriptLaw (next y) s₁ t : ℝ) -
                (Λ.measure (s₂ k hk) y : ℝ) * (transcriptLaw (next y) s₂ t : ℝ)| ≤ _
            have heq : (Λ.measure (s₁ k hk) y : ℝ) * (transcriptLaw (next y) s₁ t : ℝ) -
                (Λ.measure (s₂ k hk) y : ℝ) * (transcriptLaw (next y) s₂ t : ℝ) =
                (Λ.measure (s₁ k hk) y : ℝ) *
                  ((transcriptLaw (next y) s₁ t : ℝ) - (transcriptLaw (next y) s₂ t : ℝ)) +
                ((Λ.measure (s₁ k hk) y : ℝ) - (Λ.measure (s₂ k hk) y : ℝ)) *
                  (transcriptLaw (next y) s₂ t : ℝ) := by ring
            rw [heq]
            calc
              _ ≤ |(Λ.measure (s₁ k hk) y : ℝ) *
                    ((transcriptLaw (next y) s₁ t : ℝ) - (transcriptLaw (next y) s₂ t : ℝ))| +
                  |((Λ.measure (s₁ k hk) y : ℝ) - (Λ.measure (s₂ k hk) y : ℝ)) *
                    (transcriptLaw (next y) s₂ t : ℝ)| := abs_add_le _ _
              _ = _ := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (prob_nonneg _ y),
                    abs_of_nonneg (prob_nonneg _ t)]
          have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => htri t
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            (transcriptLaw (next y) s₂).normalized, mul_one] at hsum
          linarith
        have htot := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hper y
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at htot
        exact htot
      rw [probExpect_transcriptStepSum_step]
      exact htv_step.trans (add_le_add (hstep k hk m Λ) (probExpect_mono _ fun y => ih y))

end AdaptiveBatchProtocol

end AdaptiveProtocols

/-! ## Section 5: Explicit External Literature Hypothesis Structures (NEVER `axiom`) -/

section ExternalSpecs

/-- Concrete inverse-closed Clifford+T gate set on `q` qubits (`app_pauli_gates.tex` L20):
    single-qubit `H`, `T`, `T†`, and two-qubit `CNOT` on distinct qubits. -/
inductive CliffordTGate (q : ℕ) : Type
  | H (i : Fin q) : CliffordTGate q
  | T (i : Fin q) : CliffordTGate q
  | Tdag (i : Fin q) : CliffordTGate q
  | CNOT (ctrl tgt : Fin q) (hne : ctrl ≠ tgt) : CliffordTGate q
  deriving DecidableEq

/-- Single-qubit Hadamard matrix `(1 / √2) * [[1, 1], [1, -1]]`. -/
def hadamard1Mat : Matrix Qubit Qubit ℂ :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • !![(1 : ℂ), 1; 1, -1]

/-- Single-qubit `T` phase gate `diag(1, exp(i π / 4))`. -/
def tGate1Mat : Matrix Qubit Qubit ℂ :=
  Matrix.diagonal ![1, Complex.exp (Complex.I * Real.pi / 4)]

/-- Single-qubit `T†` phase gate `diag(1, exp(-i π / 4))`. -/
def tDagGate1Mat : Matrix Qubit Qubit ℂ :=
  Matrix.diagonal ![1, Complex.exp (-Complex.I * Real.pi / 4)]

/-- Lift a single-qubit matrix `G` to act on qubit `i` of a `q`-qubit register `Fin q → Qubit`. -/
def liftSingleQubitGate {q : ℕ} (i : Fin q) (G : Matrix Qubit Qubit ℂ) :
    Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ :=
  fun x y => if ∀ j : Fin q, j ≠ i → x j = y j then G (x i) (y i) else 0

/-- Concrete `CNOT` matrix on `q` qubits with control `ctrl` and target `tgt`. -/
def cnotQubitGate {q : ℕ} (ctrl tgt : Fin q) :
    Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ :=
  fun x y =>
    if (∀ j : Fin q, j ≠ tgt → x j = y j) ∧
       x tgt = (if y ctrl = 1 then 1 - y tgt else y tgt)
    then 1 else 0

/-- Concrete `2^q × 2^q` unitary matrix semantics of a single `CliffordTGate q`. -/
def evalCliffordTGate {q : ℕ} : CliffordTGate q → Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ
  | .H i => liftSingleQubitGate i hadamard1Mat
  | .T i => liftSingleQubitGate i tGate1Mat
  | .Tdag i => liftSingleQubitGate i tDagGate1Mat
  | .CNOT ctrl tgt _ => cnotQubitGate ctrl tgt

/-- Concrete `2^q × 2^q` unitary matrix semantics of a Clifford+T gate word (right-to-left
    circuit composition `g₁ * g₂ * ...`). -/
def evalCliffordTWord {q : ℕ} : List (CliffordTGate q) → Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ
  | [] => 1
  | g :: gs => evalCliffordTGate g * evalCliffordTWord gs

private lemma liftSingleQubitGate_mem_unitary {q : ℕ} (i : Fin q)
    {G : Matrix Qubit Qubit ℂ} (hG : G ∈ Matrix.unitaryGroup Qubit ℂ) :
    liftSingleQubitGate i G ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hG ⊢
  rw [Matrix.star_eq_conjTranspose] at hG ⊢
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftSingleQubitGate]
  by_cases hother : ∀ j : Fin q, j ≠ i → x j = y j
  · have hsum : (∑ z : Fin q → Qubit,
        star (if ∀ j, j ≠ i → z j = x j then G (z i) (x i) else 0) *
          (if ∀ j, j ≠ i → z j = y j then G (z i) (y i) else 0)) =
        ∑ a : Qubit, star (G a (x i)) * G a (y i) := by
      let f : Qubit → (Fin q → Qubit) := fun a j => if j = i then a else x j
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.image f Finset.univ))]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun a _ => ?_
          have h1 : ∀ j, j ≠ i → f a j = x j := fun j hj => by simp [f, hj]
          have h2 : ∀ j, j ≠ i → f a j = y j := fun j hj => by simp [f, hj, hother j hj]
          have hfi : f a i = a := by simp [f]
          rw [hfi, ite_eq_left_iff.mpr (fun hn => False.elim (hn h1)),
            ite_eq_left_iff.mpr (fun hn => False.elim (hn h2))]
        · intro a _ b _ hab
          have := congrFun hab i
          simpa [f] using this
      · intro z _ hz
        by_cases hzx : ∀ j, j ≠ i → z j = x j
        · exfalso
          apply hz
          rw [Finset.mem_image]
          refine ⟨z i, Finset.mem_univ _, ?_⟩
          funext j
          by_cases hji : j = i
          · subst hji; simp [f]
          · simp [f, hji, hzx j hji]
        · simp [hzx]
    rw [hsum]
    have hGxy := congrFun (congrFun hG (x i)) (y i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hGxy
    rw [hGxy, Matrix.one_apply, Matrix.one_apply]
    by_cases hxi : x i = y i
    · have hxy : x = y := funext fun j => by
        by_cases hji : j = i
        · subst hji; exact hxi
        · exact hother j hji
      simp [hxy]
    · have hxy : x ≠ y := fun h => hxi (congrFun h i)
      simp [hxi, hxy]
  · have hxy : x ≠ y := fun h => hother (fun j _ => congrFun h j)
    rw [Matrix.one_apply]
    simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hzx : ∀ j, j ≠ i → z j = x j
    · have hzy : ¬ ∀ j, j ≠ i → z j = y j := fun h =>
        hother (fun j hj => (hzx j hj).symm.trans (h j hj))
      simp [hzy]
    · simp [hzx]

lemma evalCliffordTGate_mem_unitary {q : ℕ} (g : CliffordTGate q) :
    evalCliffordTGate g ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ := by
  cases g with
  | H i =>
    refine liftSingleQubitGate_mem_unitary i ?_
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [hadamard1Mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      ring_nf
    · norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    · norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  | T i =>
    refine liftSingleQubitGate_mem_unitary i ?_
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [tGate1Mat, Matrix.mul_apply, Fin.sum_univ_two,
        ← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_ofNat]; ring_nf; simp
  | Tdag i =>
    refine liftSingleQubitGate_mem_unitary i ?_
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [tDagGate1Mat, Matrix.mul_apply, Fin.sum_univ_two,
        ← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_ofNat]; ring_nf; simp
  | CNOT ctrl tgt hne =>
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    let flip : (Fin q → Qubit) → (Fin q → Qubit) := fun y j =>
      if j = tgt then (if y ctrl = 1 then 1 - y tgt else y tgt) else y j
    have hflip_inv : ∀ y, flip (flip y) = y := by
      intro y; funext j
      dsimp only [flip]
      by_cases hj : j = tgt
      · subst hj
        simp only [hne, ↓reduceIte]
        by_cases hc : y ctrl = 1
        · simp only [hc, ↓reduceIte]
          have hbit : ∀ b : Qubit, (1 : Qubit) - (1 - b) = b := by decide
          exact hbit (y j)
        · simp [hc]
      · simp [hj]
    have hcnot_eq : ∀ z y, cnotQubitGate ctrl tgt z y = if z = flip y then 1 else 0 := by
      intro z y
      dsimp only [cnotQubitGate]
      have hiff : ((∀ j, j ≠ tgt → z j = y j) ∧ z tgt = (if y ctrl = 1 then 1 - y tgt else y tgt)) ↔
          z = flip y := by
        constructor
        · rintro ⟨ho, ht⟩; funext j
          by_cases hj : j = tgt
          · subst hj; simpa [flip] using ht
          · simp [flip, hj, ho j hj]
        · rintro rfl; exact ⟨fun j hj => by simp [flip, hj], by simp [flip]⟩
      simp only [hiff]
    ext x y
    simp only [evalCliffordTGate, Matrix.mul_apply, Matrix.conjTranspose_apply, hcnot_eq]
    rw [Finset.sum_eq_single (flip x)]
    · simp only [↓reduceIte, star_one, one_mul, Matrix.one_apply]
      have hiff : flip x = flip y ↔ x = y :=
        ⟨fun h => by have := congrArg flip h; simpa [hflip_inv] using this, fun h => by rw [h]⟩
      simp only [hiff]
    · intro z _ hz; simp [hz]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma evalCliffordTWord_mem_unitary {q : ℕ} (w : List (CliffordTGate q)) :
    evalCliffordTWord w ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ := by
  induction w with
  | nil => exact Submonoid.one_mem _
  | cons g gs ih => exact Submonoid.mul_mem _ (evalCliffordTGate_mem_unitary g) ih

open scoped Matrix.Norms.L2Operator in
/-- Explicit hypothesis structure for the finite-precision Solovay-Kitaev gate synthesis theorem
    (`[vMW12, Thm. 4.3]`, cited in Lemma G.1 / `lem:app-synthesis`, `app_pauli_gates.tex:14-23`).
    Never postulated as an `axiom`; passed explicitly only to compiled Clifford+T gate-count
    corollaries. All ideal-evolution, sample, batch, query, and space theorems are proved
    unconditionally without this hypothesis. -/
structure SolovayKitaevSpec where
  /-- Polynomial degree exponent of Clifford+T gate count and deterministic bit operations in `p`. -/
  polyDeg : ℕ
  /-- Constant prefactor of the resource bounds. -/
  constC : ℝ
  constC_pos : 0 < constC
  /-- Clifford+T gate count for synthesizing a `q`-qubit unitary to error `2^(-p)`. -/
  gateCount : ℕ → ℕ → ℕ
  /-- Deterministic polynomial bound on `gateCount q p` (for fixed `q`, `poly(p)`). -/
  gateCount_poly : ∀ (q p : ℕ), 1 ≤ p →
    (gateCount q p : ℝ) ≤ constC * ((2 ^ q : ℝ) ^ polyDeg) * (p : ℝ) ^ polyDeg
  /-- Sufficient bit precision `O(p)` (for fixed `q`) of the input unitary's matrix entries. -/
  entryBits : ℕ → ℕ → ℕ
  /-- Linear bound `O(p)` on entry bits for fixed `q`. -/
  entryBits_linear : ∀ (q p : ℕ), 1 ≤ p →
    (entryBits q p : ℝ) ≤ constC * ((2 ^ q : ℝ) ^ polyDeg) * (p : ℝ)
  /-- Classical deterministic bit operations to compute the Clifford+T sequence. -/
  bitOps : ℕ → ℕ → ℕ
  /-- Polynomial bound `poly(p)` on deterministic bit operations for fixed `q`. -/
  bitOps_poly : ∀ (q p : ℕ), 1 ≤ p →
    (bitOps q p : ℝ) ≤ constC * ((2 ^ q : ℝ) ^ polyDeg) * (p : ℝ) ^ polyDeg
  /-- Existence of a genuine Clifford+T gate word `w` on the same `q` qubits (zero extra ancillas)
      of length `≤ gateCount q p` whose unitary evaluation approximates `U` to L2 spectral operator
      norm `≤ 2^(-p)` up to a global phase `exp(i φ)`, given any entrywise `2^(-entryBits q p)`
      approximation `U_hat` of `U`. -/
  synth_approx : ∀ (q p : ℕ)
    (U U_hat : Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ),
    U ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ →
    1 ≤ p →
    (∀ x y, ‖U_hat x y - U x y‖ ≤ (2 : ℝ) ^ (-(entryBits q p : ℝ))) →
    ∃ (w : List (CliffordTGate q)) (φ : ℝ),
      w.length ≤ gateCount q p ∧
      ‖Complex.exp (Complex.I * φ) • evalCliffordTWord w - U‖ ≤ (2 : ℝ) ^ (-(p : ℝ))

open scoped Matrix.Norms.L2Operator in
/-- Explicit hypothesis structure for the coherent quantum gradient estimation theorem
    (`[Huggins22, SI Thm. 6]`, cited solely for the `Õ(L * n^(3/2))` branch of Proposition L.2 /
    `prop:gradient-cost`, `app_extensions.tex:389-398`).
    Formulated faithfully on genuine `Ket d` states, `HermitianMat d ℂ` observables with operator
    norm bounds `‖G_j‖ ≤ μ_j`, and `Õ(‖μ‖_2 / ε)` coherent state-preparation queries achieving
    additive error `ε` on all `M` expectations simultaneously with probability `≥ 2/3`.
    Never postulated as an `axiom`. -/
structure CoherentGradOracleSpec : Type 1 where
  /-- Polylogarithmic exponent in `M` and `‖μ‖_2 / ε`. -/
  logExp : ℕ
  /-- Constant prefactor for coherent query complexity. -/
  constC : ℝ
  constC_pos : 0 < constC
  /-- Given any finite Hilbert space `d`, pure state `ψ : Ket d`, `M` Hermitian observables
      `G : Fin M → HermitianMat d ℂ` with `‖(G j).mat‖ ≤ μ j` (`0 ≤ μ j`), and target accuracy
      `ε > 0`, there exist a coherent query budget `Q` obeying
      `Q ≤ constC * (‖μ‖_2 / ε) * (paperLog (max 2 (M * (1 + ‖μ‖_2 / ε)))) ^ logExp`
      and a randomized estimator `(N, dist, est)` that estimates every `(MState.pure ψ).exp_val (G j)`
      to additive error `≤ ε` simultaneously with probability at least `2 / 3`. -/
  estimate : ∀ {d : Type} [Fintype d] [DecidableEq d]
    (ψ : Ket d) (M : ℕ) (G : Fin M → HermitianMat d ℂ) (μ : Fin M → ℝ)
    (_hG : ∀ j : Fin M, ‖(G j).mat‖ ≤ μ j)
    (_hμ : ∀ j : Fin M, 0 ≤ μ j)
    (ε : ℝ) (_hε : 0 < ε),
    ∃ (Q N : ℕ) (dist : ProbDistribution (Fin N)) (est : Fin N → Fin M → ℝ),
      let muL2 := Real.sqrt (∑ j : Fin M, (μ j) ^ 2)
      (Q : ℝ) ≤ constC * (muL2 / ε) *
        (paperLog (max 2 ((M : ℝ) * (1 + muL2 / ε)))) ^ logExp ∧
      (2 / 3 : ℝ) ≤ probEvent dist (fun x =>
        ∀ j : Fin M, |est x j - (MState.pure ψ).exp_val (G j)| ≤ ε)

end ExternalSpecs

end WUP.Foundations
