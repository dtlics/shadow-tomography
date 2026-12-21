import WUP.FeedbackInfo.Core
import WUP.FeedbackInfo.Noise
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log

/-!
# Feedback Estimator & Fresh-Inputs L² Engine (`WUP.FeedbackInfo`)

Imports and re-exports `WUP.FeedbackInfo.Core` (schedule geometry, PSD quadratic forms,
`ReplayStepSpec`, `StopPrefix`, `prefixAvg`, joint continuity) and `WUP.FeedbackInfo.Noise`
(Lemma D.1 `lem_feedback_noise`, `feedback_martingale_remainder`, `feedback_row_noise_bound`),
and formalizes:

1. **Section 3A (`mgf_of_subgaussian_tail`, `DepPrefix`/`depPathLaw`/`depAzuma_subgaussian_tail`,
   `singleBitPartition`, `AdaptiveSignProcess`, `signSeqChain`):**
   - Elementary MGF conversion from `Pr[|Z| ≥ x] ≤ 2 exp(-3 x² / 8 + (1/4) x)` (matching
     `n_spin_subgaussian_mgf` Part 4) via pure finite Abel telescoping + MVT.
   - Dependent Azuma–Chernoff concentration on finite adapted trees `depPathLaw`.
   - Exact finite breakpoint-partition coupling (`singleBitPartition` + `AdaptiveSignProcess`)
     bridging Protocol C.2's `depPathLaw` to `pub × uniformSigns K` with zero approximation error,
     exact causality, and exact martingale/offset orthogonality.
2. **Section 3B (Proposition C.2 — `prop_feedback_rates_general`, `prop_feedback_rates`):**
   - General readout interface (`sec_estimator.tex:156–286`) supporting both Option (i) and
     Option (ii) of `lem_feedback_noise`, explicit positive-integer cell counts `√N_{ji} / τ_j ∈ ℕ⁺`,
     concluding `eq:engine-guarantee` and `eq:path-tail`.
   - Concrete `N`-parallel-probe instantiation on `QubitVec (M * N) × d` discharging every
     hypothesis directly from `lem_conservation`, `fresh_move_identity`, `n_spin_subgaussian_mgf`,
     and Option (i) of `lem_feedback_noise`.
3. **Section 4 (Theorem A.1 Fresh-Inputs Half — `cold_start_replay_bound`,
   `thm_l2_engine_fresh`, `thm_l2_engine_fresh_single_probe`):**
   - Cold-start step-0 bound `|(σ_0).exp_val A - ω.exp_val A| ≤ (M u_0² / 2) ‖A‖` via
     `lem_start_pulse`.
   - `O((γ η)⁻² log³ X)` single-copy fresh-input guarantee `eq:replay-guarantee` for both
     `N = 4^⌈log₂ X⌉` (`V_ω + M / X`) and single-probe `N = 1` (`∑_i Tr(ω D_i) + M / X`).
-/

noncomputable section

namespace WUP.FeedbackInfo

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

/-! ## Section 3A: Sub-Gaussian MGF, Dependent Azuma, & Exact Finite Breakpoint Coupling -/

section SubgaussianAndAzuma

/-- Elementary exponential quadratic bound `exp u ≤ 1 + u + (u² / 2) exp |u|` for all `u : ℝ`. -/
lemma exp_le_one_add_add_half_sq_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + (u ^ 2 / 2) * Real.exp |u| := by
  by_cases hu : u ≤ 0
  · let f : ℝ → ℝ := fun x => 1 + x + x ^ 2 / 2 - Real.exp x
    have hf_deriv : ∀ x : ℝ, HasDerivAt f (1 + x - Real.exp x) x := fun x => by
      have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2)
      exact (h1.add h2).sub (Real.hasDerivAt_exp x)
    have hanti : Antitone f := antitone_of_deriv_nonpos
      (fun x => (hf_deriv x).differentiableAt)
      (fun x => by rw [(hf_deriv x).deriv]; linarith [Real.add_one_le_exp x])
    have hf0 : f 0 ≤ f u := hanti hu
    have hf0_val : f 0 = 0 := by simp [f]
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
    have hsq_nn : 0 ≤ u ^ 2 / 2 := by positivity
    dsimp only [f] at hf0 hf0_val
    nlinarith [hf0, hf0_val, hexp_ge1, hsq_nn]
  · push Not at hu
    let h : ℝ → ℝ := fun x => 1 + (x + x ^ 2 / 2 - 1) * Real.exp x
    have hh_deriv : ∀ x : ℝ, HasDerivAt h ((2 * x + x ^ 2 / 2) * Real.exp x) x := fun x => by
      have hpoly : HasDerivAt (fun y : ℝ => y + y ^ 2 / 2 - 1) (1 + x) x := by
        have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
          simpa using ((hasDerivAt_pow 2 x).div_const 2)
        simpa using ((h1.add h2).sub_const 1)
      exact ((hpoly.mul (Real.hasDerivAt_exp x)).const_add 1).congr_deriv (by ring)
    have hh_mono : MonotoneOn h (Set.Ici (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
        (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hh_deriv x).deriv]
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          exact mul_nonneg (by positivity) (Real.exp_pos x).le)
    let g : ℝ → ℝ := fun x => 1 + x + (x ^ 2 / 2) * Real.exp x - Real.exp x
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (h x) x := fun x => by
      have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2)
      exact ((h1.add (h2.mul (Real.hasDerivAt_exp x))).sub (Real.hasDerivAt_exp x)).congr_deriv
        (by dsimp only [h]; ring)
    have hg_mono : MonotoneOn g (Set.Ici (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
        (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hg_deriv x).deriv]
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          have h0 : h 0 ≤ h x := hh_mono Set.self_mem_Ici hx0 hx0
          have h0_val : h 0 = 0 := by simp [h]
          linarith)
    have hg0 : g 0 ≤ g u := hg_mono Set.self_mem_Ici hu.le hu.le
    have hg0_val : g 0 = 0 := by simp [g]
    rw [abs_of_pos hu]
    dsimp only [g] at hg0 hg0_val
    simp only [Real.exp_zero] at hg0
    linarith

/-- Explicit universal sub-Gaussian MGF constant derived from `Pr[|Z| ≥ x] ≤ 2 exp(-3 x² / 8 + x / 4)`. -/
def subgaussianMGFConst : ℝ := Real.exp 23

lemma subgaussianMGFConst_pos : 0 < subgaussianMGFConst := Real.exp_pos 23

/-- Telescoping sum over `Finset.Ico a b` for `a ≤ b`. -/
private lemma sum_Ico_sub_telescope (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (g (j + 1) - g j) = g b - g a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [Finset.sum_Ico_succ_top h, ih h]; ring
    · have ha : a = b + 1 := by omega
      subst ha; simp

/-- Finite Abel-telescoping identity on a strictly increasing list `L` with `L[0] = 0` containing all `Y a`. -/
private lemma abel_sum_sorted_list {α : Type*} [Fintype α] (P : ProbDistribution α)
    (Y : α → ℝ) (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (L : List ℝ) (hL_sorted : L.Pairwise (· < ·))
    (h0 : 0 ∈ L) (hL_nn : ∀ x ∈ L, 0 ≤ x) (hY_mem : ∀ a, Y a ∈ L) :
    probExpect P (fun a => f (Y a)) =
      ∑ j : Fin (L.length - 1),
        (f (L[j.val + 1]'(by omega)) - f (L[j.val]'(by omega))) *
          probEvent P (fun a => L[j.val + 1]'(by omega) ≤ Y a) := by
  have hL_pos : 0 < L.length := List.length_pos_iff.mpr (List.ne_nil_of_mem h0)
  have hget_mono : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i < j → L[i]'hi < L[j]'hj := fun hi hj hij =>
    List.pairwise_iff_getElem.mp hL_sorted _ _ hi hj hij
  have hget_le_iff : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      L[i]'hi ≤ L[j]'hj ↔ i ≤ j := fun hi hj => by
    constructor
    · intro hle; by_contra hgt; push Not at hgt; linarith [hget_mono hj hi hgt]
    · intro hij; rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (hget_mono hi hj hlt).le
  have hL0 : L[0]'hL_pos = 0 := by
    rcases List.mem_iff_getElem.mp h0 with ⟨k, hk, hk0⟩
    have hle : L[0]'hL_pos ≤ 0 := by rw [← hk0]; exact (hget_le_iff hL_pos hk).mpr (Nat.zero_le k)
    have hge : (0 : ℝ) ≤ L[0]'hL_pos := hL_nn (L[0]'hL_pos) (List.getElem_mem hL_pos)
    linarith
  have hpt : ∀ a : α, f (Y a) =
      ∑ j : Fin (L.length - 1),
        if L[j.val + 1]'(by omega) ≤ Y a then
          f (L[j.val + 1]'(by omega)) - f (L[j.val]'(by omega))
        else 0 := by
    intro a
    rcases List.mem_iff_getElem.mp (hY_mem a) with ⟨k, hk, hka⟩
    rw [← hka]
    let g : ℕ → ℝ := fun i => if hi : i < L.length then f (L[i]'hi) else 0
    have hsum_eq : ∑ j : Fin (L.length - 1),
          (if L[j.val + 1]'(by omega) ≤ L[k]'hk then
            f (L[j.val + 1]'(by omega)) - f (L[j.val]'(by omega))
          else 0) =
        ∑ j ∈ Finset.Ico 0 k, (g (j + 1) - g j) := by
      let term : ℕ → ℝ := fun j =>
        if hj : j < L.length - 1 then
          if L[j + 1]'(by omega) ≤ L[k]'hk then
            f (L[j + 1]'(by omega)) - f (L[j]'(by omega))
          else 0
        else 0
      have h1 : ∑ j : Fin (L.length - 1),
            (if L[j.val + 1]'(by omega) ≤ L[k]'hk then
              f (L[j.val + 1]'(by omega)) - f (L[j.val]'(by omega))
            else 0) =
          ∑ j ∈ Finset.range (L.length - 1), term j := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ => by dsimp only [term]; simp only [j.isLt, ↓reduceDIte]
      rw [h1]
      rw [← Finset.sum_subset (show Finset.Ico 0 k ⊆ Finset.range (L.length - 1) by
        intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_Ico] at hj
        have hj1 : j < L.length - 1 := by omega
        have hj_le : L[j + 1]'(by omega) ≤ L[k]'hk := (hget_le_iff (by omega) hk).mpr (by omega)
        simp only [term, hj1, ↓reduceDIte, hj_le, ↓reduceIte, g, (show j + 1 < L.length by omega),
          (show j < L.length by omega)]
      · intro j hj hnot
        simp only [Finset.mem_range] at hj
        simp only [Finset.mem_Ico, not_and, not_lt] at hnot
        have hge : k ≤ j := hnot (Nat.zero_le j)
        have hnotle : ¬ L[j + 1]'(by omega) ≤ L[k]'hk := by
          rw [hget_le_iff (by omega) hk]; omega
        simp only [term, hj, ↓reduceDIte, hnotle, ↓reduceIte]
    rw [hsum_eq, sum_Ico_sub_telescope g (Nat.zero_le k)]
    simp only [g, hk, hL_pos, ↓reduceDIte, hL0, hf0, sub_zero]
  unfold probExpect
  simp_rw [hpt, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [probEvent_eq_expect]
  unfold probExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : L[j.val + 1]'(by omega) ≤ Y a
  · simp only [h, ↓reduceIte]; ring
  · simp only [h, ↓reduceIte]; ring

/-- **Elementary MGF conversion from `n_spin_subgaussian_mgf` Part 4 (`sec_estimator.tex:284–286`):**
    If a real random variable `Z` on a finite distribution `P` satisfies
    `Pr[|Z| ≥ x] ≤ 2 exp(-3 x² / 8 + (1/4) x)` for all `x ≥ 0`, then its centered MGF satisfies
    `E[exp(t (Z - E[Z]))] ≤ exp(subgaussianMGFConst * t²)` for ALL `t : ℝ`. -/
theorem mgf_of_subgaussian_tail {α : Type*} [Fintype α] (P : ProbDistribution α)
    (Z : α → ℝ)
    (htail : ∀ x : ℝ, 0 ≤ x →
      probEvent P (fun a => x ≤ |Z a|) ≤ 2 * Real.exp (-3 * x ^ 2 / 8 + (1 / 4) * x)) :
    ∀ t : ℝ, probExpect P (fun a => Real.exp (t * (Z a - probExpect P Z))) ≤
      Real.exp (subgaussianMGFConst * t ^ 2) := by
  have htail3 : ∀ x : ℝ, 0 ≤ x → probEvent P (fun a => x ≤ |Z a|) ≤ 3 * Real.exp (-x ^ 2 / 4) := by
    intro x hx
    have hexp_alg : -3 * x ^ 2 / 8 + (1 / 4) * x ≤ -x ^ 2 / 4 + 1 / 8 := by
      nlinarith [sq_nonneg (x - 1)]
    have hexp18 : Real.exp (1 / 8 : ℝ) ≤ 3 / 2 := by
      have h1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 8 : ℝ)); linarith
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (1 / 8 : ℝ) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num) hpos] at h1
      linarith
    calc probEvent P (fun a => x ≤ |Z a|)
        ≤ 2 * Real.exp (-3 * x ^ 2 / 8 + (1 / 4) * x) := htail x hx
      _ ≤ 2 * Real.exp (-x ^ 2 / 4 + 1 / 8) := by gcongr
      _ = 2 * Real.exp (1 / 8) * Real.exp (-x ^ 2 / 4) := by rw [Real.exp_add]; ring
      _ ≤ 2 * (3 / 2) * Real.exp (-x ^ 2 / 4) := by gcongr
      _ = 3 * Real.exp (-x ^ 2 / 4) := by ring
  let S : Finset ℝ := insert 0 (Finset.univ.image fun a => |Z a|)
  let L : List ℝ := S.sort (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hL_sorted_le : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hL_sorted_le ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hL_sorted_le i j hi hj hij)
      (fun heq => absurd (hL_nodup.getElem_inj_iff.mp heq) hij.ne)
  have h0_mem : (0 : ℝ) ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self 0 _)
  have hL_nn : ∀ x ∈ L, 0 ≤ x := by
    intro x hx
    rcases Finset.mem_insert.mp ((Finset.mem_sort (· ≤ ·)).mp hx) with rfl | hx'
    · exact le_rfl
    · rcases Finset.mem_image.mp hx' with ⟨a, _, rfl⟩; exact abs_nonneg _
  have hY_mem : ∀ a, |Z a| ∈ L := fun a =>
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have hL_pos : 0 < L.length := List.length_pos_iff.mpr (List.ne_nil_of_mem h0_mem)
  have hL0 : L[0]'hL_pos = 0 := by
    rcases List.mem_iff_getElem.mp h0_mem with ⟨k, hk, hk0⟩
    have hle : L[0]'hL_pos ≤ 0 := by
      rw [← hk0]
      by_cases hk' : k = 0
      · subst hk'; exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hL_sorted 0 k hL_pos hk (Nat.pos_of_ne_zero hk')).le
    linarith [hL_nn _ (List.getElem_mem hL_pos)]
  have htel_exp : ∑ j : Fin (L.length - 1),
        (Real.exp (-(L[j.val]'(by omega))) - Real.exp (-(L[j.val + 1]'(by omega)))) ≤ 1 := by
    let g : ℕ → ℝ := fun i => if hi : i < L.length then -Real.exp (-(L[i]'hi)) else 0
    have hsum : ∑ j : Fin (L.length - 1),
          (Real.exp (-(L[j.val]'(by omega))) - Real.exp (-(L[j.val + 1]'(by omega)))) =
        ∑ j ∈ Finset.Ico 0 (L.length - 1), (g (j + 1) - g j) := by
      let term : ℕ → ℝ := fun j => if hj : j < L.length - 1 then g (j + 1) - g j else 0
      have h1 : ∑ j : Fin (L.length - 1),
            (Real.exp (-(L[j.val]'(by omega))) - Real.exp (-(L[j.val + 1]'(by omega)))) =
          ∑ j ∈ Finset.range (L.length - 1), term j := by
        rw [← Fin.sum_univ_eq_sum_range term]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [term, j.isLt, ↓reduceDIte, g, (show j.val + 1 < L.length by omega),
          (show j.val < L.length by omega)]
        ring
      rw [h1, Finset.range_eq_Ico]
      refine Finset.sum_congr rfl fun j hj => by
        have hlt : j < L.length - 1 := (Finset.mem_Ico.mp hj).2
        simp only [term, hlt, ↓reduceDIte]
    rw [hsum, sum_Ico_sub_telescope g (Nat.zero_le _)]
    simp only [g, hL_pos, (show L.length - 1 < L.length by omega), ↓reduceDIte, hL0, neg_zero, Real.exp_zero]
    linarith [Real.exp_pos (-(L[L.length - 1]'(by omega)))]
  -- Step 1: Bound `E[|Z|] ≤ 3 e ≤ 9`
  have hmean_abs : probExpect P (fun a => |Z a|) ≤ 9 := by
    have hstep : ∀ (a b : ℝ), 0 ≤ a → a ≤ b →
        (b - a) * Real.exp (-b ^ 2 / 4) ≤ Real.exp 1 * (Real.exp (-a) - Real.exp (-b)) := by
      intro a b ha hab
      let ψ : ℝ → ℝ := fun x => Real.exp 1 * (-Real.exp (-x)) - Real.exp (-b ^ 2 / 4) * x
      have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (Real.exp (1 - x) - Real.exp (-b ^ 2 / 4)) x := fun x => by
        have h1 : HasDerivAt (fun y : ℝ => -Real.exp (-y)) (Real.exp (-x)) x :=
          ((hasDerivAt_neg x).exp).neg.congr_deriv (by ring)
        have h2 := (h1.const_mul (Real.exp 1)).sub ((hasDerivAt_id x).const_mul (Real.exp (-b ^ 2 / 4)))
        refine h2.congr_deriv ?_; rw [← Real.exp_add]; ring_nf
      have hmono : MonotoneOn ψ (Set.Icc a b) :=
        monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (fun x _ => (hψ_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hψ_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hψ_deriv x).deriv]
            have hxab : a ≤ x ∧ x ≤ b := ⟨(interior_subset hx).1, (interior_subset hx).2⟩
            have hle : -b ^ 2 / 4 ≤ 1 - x := by
              nlinarith [sq_nonneg (x / 2 - 1), ha, hxab.1, hxab.2]
            linarith [Real.exp_le_exp.mpr hle])
      have hψ := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
      dsimp only [ψ] at hψ; linarith
    have hab := abel_sum_sorted_list P (fun a => |Z a|) id rfl L hL_sorted h0_mem hL_nn hY_mem
    dsimp only [id] at hab
    have h1 : probExpect P (fun a => |Z a|) ≤
        3 * Real.exp 1 * ∑ j : Fin (L.length - 1),
          (Real.exp (-(L[j.val]'(by omega))) - Real.exp (-(L[j.val + 1]'(by omega)))) := by
      rw [hab, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hj_nn : 0 ≤ L[j.val]'(by omega) := hL_nn _ (List.getElem_mem _)
      have hj1_nn : 0 ≤ L[j.val + 1]'(by omega) := hL_nn _ (List.getElem_mem _)
      have hj_lt : L[j.val]'(by omega) < L[j.val + 1]'(by omega) :=
        List.pairwise_iff_getElem.mp hL_sorted _ _ (by omega) (by omega) (Nat.lt_succ_self _)
      calc (L[j.val + 1]'(by omega) - L[j.val]'(by omega)) *
              probEvent P (fun a => L[j.val + 1]'(by omega) ≤ |Z a|)
          ≤ (L[j.val + 1]'(by omega) - L[j.val]'(by omega)) *
              (3 * Real.exp (-(L[j.val + 1]'(by omega)) ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_left (htail3 _ hj1_nn) (by linarith)
        _ = 3 * ((L[j.val + 1]'(by omega) - L[j.val]'(by omega)) *
              Real.exp (-(L[j.val + 1]'(by omega)) ^ 2 / 4)) := by ring
        _ ≤ 3 * (Real.exp 1 * (Real.exp (-(L[j.val]'(by omega))) -
              Real.exp (-(L[j.val + 1]'(by omega))))) :=
            mul_le_mul_of_nonneg_left (hstep _ _ hj_nn hj_lt.le) (by norm_num)
        _ = _ := by ring
    have he3 : Real.exp 1 ≤ 3 := by
      have h10 : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 10 : ℝ)]
      have hpow : (9 / 10 : ℝ) ^ 10 ≤ Real.exp (-1 : ℝ) := by
        have hp := pow_le_pow_left₀ (by norm_num) h10 10
        rw [← Real.exp_nat_mul] at hp
        have hmul10 : ((10 : ℕ) : ℝ) * (-1 / 10 : ℝ) = -1 := by norm_num
        rwa [hmul10] at hp
      have hmul : (9 / 10 : ℝ) ^ 10 * Real.exp 1 ≤ 1 := by
        calc (9 / 10 : ℝ) ^ 10 * Real.exp 1
            ≤ Real.exp (-1 : ℝ) * Real.exp 1 := mul_le_mul_of_nonneg_right hpow (Real.exp_pos 1).le
          _ = 1 := by rw [← Real.exp_add]; norm_num
      have hnum : (1 : ℝ) ≤ 3 * (9 / 10 : ℝ) ^ 10 := by norm_num
      nlinarith [Real.exp_pos 1]
    have h2 : 3 * Real.exp 1 * ∑ j : Fin (L.length - 1),
          (Real.exp (-(L[j.val]'(by omega))) - Real.exp (-(L[j.val + 1]'(by omega)))) ≤
        3 * Real.exp 1 * 1 := mul_le_mul_of_nonneg_left htel_exp (by positivity)
    linarith
  have hmean_le : |probExpect P Z| ≤ 9 := by
    have h1 : |probExpect P Z| ≤ probExpect P (fun a => |Z a|) := by
      unfold probExpect
      calc |∑ a : α, (P a : ℝ) * Z a|
          ≤ ∑ a : α, |(P a : ℝ) * Z a| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a : α, (P a : ℝ) * |Z a| := Finset.sum_congr rfl fun a _ => by
              rw [abs_mul, abs_of_nonneg (prob_nonneg P a)]
    exact h1.trans hmean_abs
  -- Step 2: Bound `E[exp(s |Z|)] ≤ 1 + 3 s exp((s + 1)²)` for all `s ≥ 0`
  have hexp_abs : ∀ s : ℝ, 0 ≤ s →
      probExpect P (fun a => Real.exp (s * |Z a|)) ≤ 1 + 3 * s * Real.exp ((s + 1) ^ 2) := by
    intro s hs
    have hstep : ∀ (a b : ℝ), 0 ≤ a → a ≤ b →
        (Real.exp (s * b) - Real.exp (s * a)) * Real.exp (-b ^ 2 / 4) ≤
          s * Real.exp ((s + 1) ^ 2) * (Real.exp (-a) - Real.exp (-b)) := by
      intro a b ha hab
      let φ : ℝ → ℝ := fun x =>
        s * Real.exp ((s + 1) ^ 2) * (-Real.exp (-x)) - Real.exp (-b ^ 2 / 4) * Real.exp (s * x)
      have hφ_deriv : ∀ x : ℝ, HasDerivAt φ
          (s * Real.exp ((s + 1) ^ 2 - x) - s * Real.exp (s * x - b ^ 2 / 4)) x := fun x => by
        have h1 : HasDerivAt (fun y : ℝ => -Real.exp (-y)) (Real.exp (-x)) x :=
          ((hasDerivAt_neg x).exp).neg.congr_deriv (by ring)
        have h2 : HasDerivAt (fun y : ℝ => Real.exp (s * y)) (Real.exp (s * x) * s) x :=
          (((hasDerivAt_id x).const_mul s).exp).congr_deriv (by dsimp; ring)
        have h3 := (h1.const_mul (s * Real.exp ((s + 1) ^ 2))).sub (h2.const_mul (Real.exp (-b ^ 2 / 4)))
        refine h3.congr_deriv ?_
        rw [show (s + 1) ^ 2 - x = (s + 1) ^ 2 + (-x) by ring, Real.exp_add,
          show s * x - b ^ 2 / 4 = (-b ^ 2 / 4) + s * x by ring, Real.exp_add]
        ring
      have hmono : MonotoneOn φ (Set.Icc a b) :=
        monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (fun x _ => (hφ_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hφ_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hφ_deriv x).deriv]
            have hxab : a ≤ x ∧ x ≤ b := ⟨(interior_subset hx).1, (interior_subset hx).2⟩
            have hle : s * x - b ^ 2 / 4 ≤ (s + 1) ^ 2 - x := by
              nlinarith [sq_nonneg (x / 2 - (s + 1)), ha, hxab.1, hxab.2]
            have hexp_le := Real.exp_le_exp.mpr hle
            nlinarith)
      have hφ := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
      dsimp only [φ] at hφ; linarith
    have heq1 : probExpect P (fun a => Real.exp (s * |Z a|)) =
        1 + probExpect P (fun a => Real.exp (s * |Z a|) - 1) := by
      rw [probExpect_sub, probExpect_const]; ring
    rw [heq1, abel_sum_sorted_list P (fun a => |Z a|) (fun x => Real.exp (s * x) - 1) (by simp)
      L hL_sorted h0_mem hL_nn hY_mem]
    have hsum_le : ∑ j : Fin (L.length - 1),
          ((Real.exp (s * L[j.val + 1]'(by omega)) - 1) - (Real.exp (s * L[j.val]'(by omega)) - 1)) *
            probEvent P (fun a => L[j.val + 1]'(by omega) ≤ |Z a|) ≤
        3 * s * Real.exp ((s + 1) ^ 2) * ∑ j : Fin (L.length - 1),
          (Real.exp (-(L[j.val]'(by omega))) - Real.exp (-(L[j.val + 1]'(by omega)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hj_nn : 0 ≤ L[j.val]'(by omega) := hL_nn _ (List.getElem_mem _)
      have hj1_nn : 0 ≤ L[j.val + 1]'(by omega) := hL_nn _ (List.getElem_mem _)
      have hj_lt : L[j.val]'(by omega) < L[j.val + 1]'(by omega) :=
        List.pairwise_iff_getElem.mp hL_sorted _ _ (by omega) (by omega) (Nat.lt_succ_self _)
      have hdiff_nn : 0 ≤ Real.exp (s * L[j.val + 1]'(by omega)) - Real.exp (s * L[j.val]'(by omega)) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj_lt.le hs))
      calc ((Real.exp (s * L[j.val + 1]'(by omega)) - 1) - (Real.exp (s * L[j.val]'(by omega)) - 1)) *
              probEvent P (fun a => L[j.val + 1]'(by omega) ≤ |Z a|)
          = (Real.exp (s * L[j.val + 1]'(by omega)) - Real.exp (s * L[j.val]'(by omega))) *
              probEvent P (fun a => L[j.val + 1]'(by omega) ≤ |Z a|) := by ring
        _ ≤ (Real.exp (s * L[j.val + 1]'(by omega)) - Real.exp (s * L[j.val]'(by omega))) *
              (3 * Real.exp (-(L[j.val + 1]'(by omega)) ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_left (htail3 _ hj1_nn) hdiff_nn
        _ = 3 * ((Real.exp (s * L[j.val + 1]'(by omega)) - Real.exp (s * L[j.val]'(by omega))) *
              Real.exp (-(L[j.val + 1]'(by omega)) ^ 2 / 4)) := by ring
        _ ≤ 3 * (s * Real.exp ((s + 1) ^ 2) * (Real.exp (-(L[j.val]'(by omega))) -
              Real.exp (-(L[j.val + 1]'(by omega))))) :=
            mul_le_mul_of_nonneg_left (hstep _ _ hj_nn hj_lt.le) (by norm_num)
        _ = _ := by ring
    have hmul := mul_le_mul_of_nonneg_left htel_exp (by positivity : 0 ≤ 3 * s * Real.exp ((s + 1) ^ 2))
    linarith
  -- Step 3: Combine small `|t| ≤ 1/2` and large `|t| > 1/2`
  intro t
  let μ := probExpect P Z
  have hμ_abs : |μ| ≤ 9 := hmean_le
  by_cases ht : |t| ≤ 1 / 2
  · have hpt : ∀ a : α, Real.exp (t * (Z a - μ)) ≤
        1 + t * (Z a - μ) + (t ^ 2 / 2) * (4 * Real.exp (27 / 2) * Real.exp ((3 / 2) * |Z a|)) := by
      intro a
      have h1 := exp_le_one_add_add_half_sq_mul_exp_abs (t * (Z a - μ))
      have habs_W : |Z a - μ| ≤ |Z a| + 9 := by
        calc |Z a - μ| ≤ |Z a| + |μ| := abs_sub _ _
          _ ≤ |Z a| + 9 := by linarith
      have htW : |t * (Z a - μ)| ≤ (1 / 2) * |Z a - μ| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
      have hsq_exp : (Z a - μ) ^ 2 ≤ 4 * Real.exp |Z a - μ| := by
        have hlin : |Z a - μ| / 2 ≤ Real.exp (|Z a - μ| / 2) := by
          linarith [Real.add_one_le_exp (|Z a - μ| / 2)]
        have hsq : (|Z a - μ| / 2) ^ 2 ≤ (Real.exp (|Z a - μ| / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlin 2
        rw [div_pow, sq_abs, ← Real.exp_nat_mul] at hsq
        have h2eq : (2 : ℕ) * (|Z a - μ| / 2) = |Z a - μ| := by push_cast; ring
        rw [h2eq] at hsq; linarith
      have hprod : (Z a - μ) ^ 2 * Real.exp |t * (Z a - μ)| ≤
          4 * Real.exp (27 / 2) * Real.exp ((3 / 2) * |Z a|) := by
        calc (Z a - μ) ^ 2 * Real.exp |t * (Z a - μ)|
            ≤ (4 * Real.exp |Z a - μ|) * Real.exp ((1 / 2) * |Z a - μ|) :=
              mul_le_mul hsq_exp (Real.exp_le_exp.mpr htW) (Real.exp_pos _).le (by positivity)
          _ = 4 * Real.exp ((3 / 2) * |Z a - μ|) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ 4 * Real.exp ((3 / 2) * (|Z a| + 9)) := by gcongr
          _ = 4 * Real.exp (27 / 2) * Real.exp ((3 / 2) * |Z a|) := by
              rw [show (3 / 2) * (|Z a| + 9) = 27 / 2 + (3 / 2) * |Z a| by ring, Real.exp_add]; ring
      have hmul_eq : (t * (Z a - μ)) ^ 2 / 2 * Real.exp |t * (Z a - μ)| =
          (t ^ 2 / 2) * ((Z a - μ) ^ 2 * Real.exp |t * (Z a - μ)|) := by ring
      rw [hmul_eq] at h1
      linarith [mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ t ^ 2 / 2)]
    have hE := probExpect_mono P hpt
    rw [probExpect_add, probExpect_add, probExpect_const, probExpect_smul, probExpect_sub,
      probExpect_const, probExpect_smul, probExpect_smul] at hE
    have hzero : t * (probExpect P Z - μ) = 0 := by dsimp [μ]; ring
    rw [hzero, add_zero] at hE
    have h32 := hexp_abs (3 / 2) (by norm_num)
    have hcoeff : (1 / 2 : ℝ) * (4 * Real.exp (27 / 2) * (1 + 3 * (3 / 2) * Real.exp ((3 / 2 + 1) ^ 2))) ≤
        subgaussianMGFConst := by
      have h1_le : (1 : ℝ) ≤ Real.exp ((3 / 2 + 1 : ℝ) ^ 2) := Real.one_le_exp (by positivity)
      have h12 : (12 : ℝ) ≤ Real.exp (13 / 4 : ℝ) := by
        have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
          linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
        have hq : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
          linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
        have h3_ge : (3 / 2 : ℝ) ^ 6 ≤ Real.exp 3 := by
          have hp := pow_le_pow_left₀ (by norm_num) hhalf 6
          rw [← Real.exp_nat_mul] at hp
          have hmul6 : ((6 : ℕ) : ℝ) * (1 / 2 : ℝ) = 3 := by norm_num
          rwa [hmul6] at hp
        have hmul : (3 / 2 : ℝ) ^ 6 * (5 / 4 : ℝ) ≤ Real.exp (13 / 4 : ℝ) := by
          calc (3 / 2 : ℝ) ^ 6 * (5 / 4 : ℝ)
              ≤ Real.exp 3 * Real.exp (1 / 4 : ℝ) :=
                mul_le_mul h3_ge hq (by norm_num) (Real.exp_pos 3).le
            _ = Real.exp (13 / 4 : ℝ) := by rw [← Real.exp_add]; norm_num
        linarith [show (12 : ℝ) ≤ (3 / 2 : ℝ) ^ 6 * (5 / 4 : ℝ) by norm_num]
      calc (1 / 2 : ℝ) * (4 * Real.exp (27 / 2) * (1 + 3 * (3 / 2) * Real.exp ((3 / 2 + 1) ^ 2)))
          ≤ (1 / 2 : ℝ) * (4 * Real.exp (27 / 2) * (6 * Real.exp ((3 / 2 + 1) ^ 2))) := by
            gcongr; linarith
        _ = 12 * Real.exp (27 / 2 + (3 / 2 + 1) ^ 2) := by rw [Real.exp_add]; ring
        _ ≤ Real.exp (13 / 4) * Real.exp (27 / 2 + (3 / 2 + 1) ^ 2) := by gcongr
        _ = Real.exp (13 / 4 + 27 / 2 + (3 / 2 + 1) ^ 2) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp 23 := Real.exp_le_exp.mpr (by norm_num)
    have hE2 : probExpect P (fun a => Real.exp (t * (Z a - μ))) ≤ 1 + subgaussianMGFConst * t ^ 2 := by
      have hmul : (t ^ 2 / 2) * (4 * Real.exp (27 / 2) * probExpect P (fun a => Real.exp ((3 / 2) * |Z a|))) ≤
          subgaussianMGFConst * t ^ 2 := by
        calc (t ^ 2 / 2) * (4 * Real.exp (27 / 2) * probExpect P (fun a => Real.exp ((3 / 2) * |Z a|)))
            ≤ (t ^ 2 / 2) * (4 * Real.exp (27 / 2) * (1 + 3 * (3 / 2) * Real.exp ((3 / 2 + 1) ^ 2))) := by
              gcongr
          _ = ((1 / 2 : ℝ) * (4 * Real.exp (27 / 2) * (1 + 3 * (3 / 2) * Real.exp ((3 / 2 + 1) ^ 2)))) * t ^ 2 := by
              ring
          _ ≤ subgaussianMGFConst * t ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg t)
      linarith
    exact hE2.trans (by linarith [Real.add_one_le_exp (subgaussianMGFConst * t ^ 2)])
  · push Not at ht
    have hpt : ∀ a : α, Real.exp (t * (Z a - μ)) ≤ Real.exp (9 * |t|) * Real.exp (|t| * |Z a|) := by
      intro a
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : t * (Z a - μ) ≤ |t * (Z a - μ)| := le_abs_self _
      have h2 : |t * (Z a - μ)| ≤ |t| * (|Z a| + 9) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (abs_nonneg t)
      linarith
    have hE : probExpect P (fun a => Real.exp (t * (Z a - μ))) ≤
        Real.exp (9 * |t|) * (1 + 3 * |t| * Real.exp ((|t| + 1) ^ 2)) := by
      calc probExpect P (fun a => Real.exp (t * (Z a - μ)))
          ≤ probExpect P (fun a => Real.exp (9 * |t|) * Real.exp (|t| * |Z a|)) := probExpect_mono P hpt
        _ = Real.exp (9 * |t|) * probExpect P (fun a => Real.exp (|t| * |Z a|)) := probExpect_smul P _ _
        _ ≤ Real.exp (9 * |t|) * (1 + 3 * |t| * Real.exp ((|t| + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left (hexp_abs |t| (abs_nonneg t)) (Real.exp_pos _).le
    have h1_le : (1 : ℝ) ≤ Real.exp ((|t| + 1) ^ 2) := Real.one_le_exp (by positivity)
    have hlin_le : 1 + 3 * |t| ≤ Real.exp (3 * |t|) := by linarith [Real.add_one_le_exp (3 * |t|)]
    have h33 : (33 : ℝ) ≤ subgaussianMGFConst := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h6 : (64 : ℝ) ≤ Real.exp 6 := by
        have h := pow_le_pow_left₀ (by norm_num) he2 6
        rw [← Real.exp_nat_mul] at h; norm_num at h; exact h
      have h623 : Real.exp 6 ≤ Real.exp 23 := Real.exp_le_exp.mpr (by norm_num)
      dsimp only [subgaussianMGFConst]; linarith
    have hexp_arg : 9 * |t| + 3 * |t| + (|t| + 1) ^ 2 ≤ subgaussianMGFConst * t ^ 2 := by
      have ht2 : |t| ^ 2 = t ^ 2 := sq_abs t
      have h1t : (1 : ℝ) ≤ 4 * t ^ 2 := by nlinarith [ht, ht2]
      have h14t : 14 * |t| ≤ 28 * t ^ 2 := by nlinarith [ht, ht2]
      have h33t : 33 * t ^ 2 ≤ subgaussianMGFConst * t ^ 2 := mul_le_mul_of_nonneg_right h33 (sq_nonneg t)
      nlinarith [ht2, h1t, h14t, h33t]
    calc probExpect P (fun a => Real.exp (t * (Z a - μ)))
        ≤ Real.exp (9 * |t|) * (1 + 3 * |t| * Real.exp ((|t| + 1) ^ 2)) := hE
      _ ≤ Real.exp (9 * |t|) * ((1 + 3 * |t|) * Real.exp ((|t| + 1) ^ 2)) := by
          gcongr; nlinarith [Real.exp_pos ((|t| + 1) ^ 2)]
      _ ≤ Real.exp (9 * |t|) * (Real.exp (3 * |t|) * Real.exp ((|t| + 1) ^ 2)) := by gcongr
      _ = Real.exp (9 * |t| + 3 * |t| + (|t| + 1) ^ 2) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (subgaussianMGFConst * t ^ 2) := Real.exp_le_exp.mpr hexp_arg

/-! ### Dependent Prefix Trees & Dependent Azuma–Chernoff Inequality -/

/-- Dependent prefix type for a finite adapted process with step outcome types `α k`. -/
def DepPrefix (α : ℕ → Type) : ℕ → Type
  | 0 => Unit
  | k + 1 => DepPrefix α k × α k

instance instFintypeDepPrefix (α : ℕ → Type) [∀ k, Fintype (α k)] :
    ∀ n, Fintype (DepPrefix α n)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 =>
    letI := instFintypeDepPrefix α k
    inferInstanceAs (Fintype (DepPrefix α k × α k))

instance instDecidableEqDepPrefix (α : ℕ → Type) [∀ k, DecidableEq (α k)] :
    ∀ n, DecidableEq (DepPrefix α n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 =>
    letI := instDecidableEqDepPrefix α k
    inferInstanceAs (DecidableEq (DepPrefix α k × α k))

/-- Joint distribution of `n` adaptive steps with transition kernels `K k : DepPrefix α k → ProbDistribution (α k)`. -/
def depPathLaw {α : ℕ → Type} [∀ k, Fintype (α k)]
    (K : ∀ k, DepPrefix α k → ProbDistribution (α k)) :
    ∀ n, ProbDistribution (DepPrefix α n)
  | 0 => ProbDistribution.constant ()
  | k + 1 => probBind (depPathLaw K k) (K k)

/-- Truncate a `DepPrefix α n` to length `j ≤ n`. -/
def depTake {α : ℕ → Type} : ∀ {n : ℕ} (j : ℕ), j ≤ n → DepPrefix α n → DepPrefix α j
  | 0, j, hj, h =>
    have h0 : j = 0 := by omega
    h0 ▸ h
  | n + 1, j, hj, h =>
    if heq : j = n + 1 then heq ▸ h else depTake j (by omega) h.1

lemma depTake_succ_eq {α : ℕ → Type} (n : ℕ) (hj : n + 1 ≤ n + 1) (h : DepPrefix α (n + 1)) :
    depTake (n + 1) hj h = h := by
  change (if heq : n + 1 = n + 1 then heq ▸ h else depTake (n + 1) (by omega) h.1) = h
  simp only [↓reduceDIte]

lemma depTake_succ_ne {α : ℕ → Type} {n : ℕ} (j : ℕ) (hj : j ≤ n + 1) (hne : j ≠ n + 1)
    (h1 : DepPrefix α n) (a : α n) :
    depTake j hj (h1, a) = depTake j (by omega) h1 := by
  change (if heq : j = n + 1 then heq ▸ (h1, a) else depTake j (by omega) h1) = _
  simp only [hne, ↓reduceDIte]

lemma depTake_self {α : ℕ → Type} : ∀ (n : ℕ) (h : DepPrefix α n), depTake n (le_refl n) h = h
  | 0, _ => rfl
  | n + 1, h => depTake_succ_eq n (le_refl (n + 1)) h

/-- Project step `j < n`'s outcome from `DepPrefix α n`. -/
def depGet {α : ℕ → Type} (j : ℕ) : ∀ {n : ℕ}, j < n → DepPrefix α n → α j
  | 0, hj, _ => absurd hj (Nat.not_lt_zero j)
  | n + 1, hj, h =>
    if heq : j = n then heq ▸ h.2 else depGet j (by omega) h.1

lemma depGet_succ_eq {α : ℕ → Type} (j : ℕ) (hj : j < j + 1) (h1 : DepPrefix α j) (a : α j) :
    depGet j hj (h1, a) = a := by
  change (if heq : j = j then heq ▸ a else depGet j (by omega) h1) = a
  simp only [↓reduceDIte]

lemma depGet_succ_ne {α : ℕ → Type} (j : ℕ) {n : ℕ} (hj : j < n + 1) (hne : j ≠ n)
    (h1 : DepPrefix α n) (a : α n) :
    depGet j hj (h1, a) = depGet j (by omega) h1 := by
  change (if heq : j = n then heq ▸ a else depGet j (by omega) h1) = _
  simp only [hne, ↓reduceDIte]

lemma probExpect_depPathLaw_take {α : ℕ → Type} [∀ k, Fintype (α k)]
    (K : ∀ k, DepPrefix α k → ProbDistribution (α k)) :
    ∀ {n : ℕ} (j : ℕ) (hj : j ≤ n) (f : DepPrefix α j → ℝ),
      probExpect (depPathLaw K n) (fun h => f (depTake j hj h)) =
        probExpect (depPathLaw K j) f
  | 0, j, hj, f => by
    have h0 : j = 0 := by omega
    subst h0; rfl
  | n + 1, j, hj, f => by
    by_cases h : j = n + 1
    · subst h
      have heq : (fun h' => f (depTake (n + 1) hj h')) = f := funext fun h' => by rw [depTake_succ_eq]
      rw [heq]
    · change probExpect (probBind (depPathLaw K n) (K n)) (fun p : DepPrefix α n × α n => f (depTake j hj p)) = _
      rw [probExpect_bind]
      have hinner : ∀ h1 : DepPrefix α n,
          probExpect (K n h1) (fun a => f (depTake j hj (h1, a))) = f (depTake j (by omega) h1) := fun h1 => by
        simp_rw [depTake_succ_ne j hj h h1, probExpect_const]
      simp_rw [hinner]
      exact probExpect_depPathLaw_take K j (by omega) f

lemma depTake_depTake {α : ℕ → Type} :
    ∀ {n : ℕ} {m k : ℕ} (hk : k ≤ m) (hm : m ≤ n) (h : DepPrefix α n),
      depTake k hk (depTake m hm h) = depTake k (le_trans hk hm) h
  | 0, m, k, hk, hm, h => by
    have hm0 : m = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hm0; subst hk0; rfl
  | n + 1, m, k, hk, hm, h => by
    by_cases hmn : m = n + 1
    · subst hmn; rw [depTake_succ_eq]
    · rcases h with ⟨h1, a⟩
      rw [depTake_succ_ne m hm hmn h1 a, depTake_succ_ne k (le_trans hk hm) (by omega) h1 a]
      exact depTake_depTake hk (by omega) h1

lemma depGet_depTake {α : ℕ → Type} (j : ℕ) :
    ∀ {n m : ℕ} (hj : j < m) (hm : m ≤ n) (h : DepPrefix α n),
      depGet j hj (depTake m hm h) = depGet j (lt_of_lt_of_le hj hm) h
  | 0, m, hj, hm, _ => by omega
  | n + 1, m, hj, hm, h => by
    by_cases hmn : m = n + 1
    · subst hmn; rw [depTake_succ_eq]
    · rcases h with ⟨h1, a⟩
      rw [depTake_succ_ne m hm hmn h1 a, depGet_succ_ne j (lt_of_lt_of_le hj hm) (by omega) h1 a]
      exact depGet_depTake j hj (by omega) h1

/-- Exact product-of-kernels formula for the probability mass of a `DepPrefix` under `depPathLaw`. -/
lemma depPathLaw_apply_eq_prod {α : ℕ → Type} [∀ k, Fintype (α k)]
    (K : ∀ k, DepPrefix α k → ProbDistribution (α k)) :
    ∀ (n : ℕ) (h : DepPrefix α n),
      (depPathLaw K n h : ℝ) =
        ∏ a : Fin n, (K a.val (depTake a.val (Nat.le_of_lt a.isLt) h) (depGet a.val a.isLt h) : ℝ)
  | 0, () => by
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    have hnorm : ∑ x : DepPrefix α 0, (depPathLaw K 0 x : ℝ) = 1 := by
      exact_mod_cast (depPathLaw K 0).normalized
    change ∑ x : Unit, (depPathLaw K 0 x : ℝ) = 1 at hnorm
    simpa using hnorm
  | n + 1, ⟨h1, b⟩ => by
    change (probBind (depPathLaw K n) (K n) (h1, b) : ℝ) = _
    rw [probBind_apply, depPathLaw_apply_eq_prod K n h1, Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      simp only [Fin.val_castSucc]
      rw [depTake_succ_ne a.val (Nat.le_of_lt (Nat.lt_succ_of_lt a.isLt)) (by omega) h1 b,
        depGet_succ_ne a.val (Nat.lt_succ_of_lt a.isLt) (by omega) h1 b]
    · simp only [Fin.val_last, depTake_succ_ne n (Nat.le_succ n) (Nat.ne_of_lt (Nat.lt_succ_self n)) h1 b,
        depTake_self, depGet_succ_eq]

/-- Conditional expectation over `d` future steps of `depPathLaw K` starting from a prefix `h` of length `m`. -/
def depTailExpect {α : ℕ → Type} [∀ k, Fintype (α k)]
    (K : ∀ k, DepPrefix α k → ProbDistribution (α k)) :
    ∀ (m d : ℕ), DepPrefix α m → (DepPrefix α (m + d) → ℝ) → ℝ
  | _, 0, h, F => F h
  | m, d + 1, h, F =>
    depTailExpect K m d h (fun h' => probExpect (K (m + d) h') (fun a => F (h', a)))

lemma depTailExpect_congr {α : ℕ → Type} [∀ k, Fintype (α k)]
    (K : ∀ k, DepPrefix α k → ProbDistribution (α k)) :
    ∀ (m d : ℕ) (h : DepPrefix α m) {F G : DepPrefix α (m + d) → ℝ},
      (∀ h', depTake m (Nat.le_add_right m d) h' = h → F h' = G h') →
      depTailExpect K m d h F = depTailExpect K m d h G
  | m, 0, h, F, G, hFG => hFG h (depTake_self m h)
  | m, d + 1, h, F, G, hFG => by
    dsimp only [depTailExpect]
    refine depTailExpect_congr K m d h fun h' hh' => ?_
    unfold probExpect
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    exact hFG (h', a) (by
      rw [depTake_succ_ne m (Nat.le_add_right m (d + 1))
        (Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_add_right m d))) h' a, hh'])

lemma depTailExpect_zero {α : ℕ → Type} [∀ k, Fintype (α k)]
    (K : ∀ k, DepPrefix α k → ProbDistribution (α k)) :
    ∀ (m d : ℕ) (h : DepPrefix α m), depTailExpect K m d h (fun _ => 0) = 0
  | _, 0, _ => rfl
  | m, d + 1, h => by
    dsimp only [depTailExpect]
    have h0 : (fun h' : DepPrefix α (m + d) => probExpect (K (m + d) h') (fun _ => (0 : ℝ))) = fun _ => 0 :=
      funext fun h' => probExpect_const (K (m + d) h') 0
    rw [h0]
    exact depTailExpect_zero K m d h

lemma depTailExpect_const {α : ℕ → Type} [∀ k, Fintype (α k)]
    (K : ∀ k, DepPrefix α k → ProbDistribution (α k)) :
    ∀ (m d : ℕ) (h : DepPrefix α m) (c : ℝ), depTailExpect K m d h (fun _ => c) = c
  | _, 0, _, _ => rfl
  | m, d + 1, h, c => by
    dsimp only [depTailExpect]
    have hc : (fun h' : DepPrefix α (m + d) => probExpect (K (m + d) h') (fun _ => c)) = fun _ => c :=
      funext fun h' => probExpect_const (K (m + d) h') c
    rw [hc]
    exact depTailExpect_const K m d h c

lemma depTailExpect_eq_sum {α : ℕ → Type} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    (K : ∀ k, DepPrefix α k → ProbDistribution (α k)) :
    ∀ (m d : ℕ) (h : DepPrefix α m) (F : DepPrefix α (m + d) → ℝ),
      depTailExpect K m d h F =
        ∑ h' ∈ Finset.univ.filter (fun h' : DepPrefix α (m + d) => depTake m (Nat.le_add_right m d) h' = h),
          (∏ t : Fin d, (K (m + t.val) (depTake (m + t.val) (Nat.add_le_add_left (Nat.le_of_lt t.isLt) m) h')
            (depGet (m + t.val) (Nat.add_lt_add_left t.isLt m) h') : ℝ)) * F h' := by
  intro m d
  induction d with
  | zero =>
    intro h F
    dsimp only [depTailExpect]
    symm
    have hdt : ∀ x : DepPrefix α (m + 0), depTake m (Nat.le_add_right m 0) x = x :=
      fun x => depTake_self m x
    let h0 : DepPrefix α (m + 0) := h
    rw [Finset.sum_eq_single h0]
    · simp [h0]
    · intro h' hh' hne
      exfalso; apply hne
      have h1 := (Finset.mem_filter.mp hh').2
      rw [hdt h'] at h1
      exact h1
    · intro hnot; exfalso; apply hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hdt h0
  | succ d ih =>
    intro h F
    dsimp only [depTailExpect]
    rw [ih h]
    have hprod_step : ∀ (h1 : DepPrefix α (m + d)) (a : α (m + d)),
        (∏ t : Fin (d + 1), (K (m + t.val) (depTake (m + t.val) (Nat.add_le_add_left (Nat.le_of_lt t.isLt) m) (h1, a))
          (depGet (m + t.val) (Nat.add_lt_add_left t.isLt m) (h1, a)) : ℝ)) =
        (∏ t : Fin d, (K (m + t.val) (depTake (m + t.val) (Nat.add_le_add_left (Nat.le_of_lt t.isLt) m) h1)
          (depGet (m + t.val) (Nat.add_lt_add_left t.isLt m) h1) : ℝ)) * (K (m + d) h1 a : ℝ) := fun h1 a => by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun t _ => ?_
        simp only [Fin.val_castSucc]
        rw [depTake_succ_ne (m + t.val) (Nat.add_le_add_left (Nat.le_of_lt (Nat.lt_succ_of_lt t.isLt)) m)
            (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.add_lt_add_left t.isLt m))) h1 a,
          depGet_succ_ne (m + t.val) (Nat.add_lt_add_left (Nat.lt_succ_of_lt t.isLt) m)
            (Nat.ne_of_lt (Nat.add_lt_add_left t.isLt m)) h1 a]
      · simp only [Fin.val_last, depTake_succ_ne (m + d) (Nat.le_succ (m + d))
            (Nat.ne_of_lt (Nat.lt_succ_self (m + d))) h1 a,
          depTake_self, depGet_succ_eq]
    have hrhs : ∑ h' ∈ Finset.univ.filter (fun h' : DepPrefix α (m + (d + 1)) =>
            depTake m (Nat.le_add_right m (d + 1)) h' = h),
          (∏ t : Fin (d + 1), (K (m + t.val) (depTake (m + t.val) (Nat.add_le_add_left (Nat.le_of_lt t.isLt) m) h')
            (depGet (m + t.val) (Nat.add_lt_add_left t.isLt m) h') : ℝ)) * F h' =
        ∑ p ∈ (Finset.univ.filter (fun h1 : DepPrefix α (m + d) =>
            depTake m (Nat.le_add_right m d) h1 = h)) ×ˢ (Finset.univ : Finset (α (m + d))),
          (∏ t : Fin (d + 1), (K (m + t.val) (depTake (m + t.val) (Nat.add_le_add_left (Nat.le_of_lt t.isLt) m) (p.1, p.2))
            (depGet (m + t.val) (Nat.add_lt_add_left t.isLt m) (p.1, p.2)) : ℝ)) * F (p.1, p.2) := by
      refine Finset.sum_bij (fun (h' : DepPrefix α (m + (d + 1))) _ => (h'.1, h'.2))
        (fun h' hh' => by
          have hh := (Finset.mem_filter.mp hh').2
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          have hne : m ≠ m + d + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_add_right m d))
          rwa [← depTake_succ_ne m (Nat.le_add_right m (d + 1)) hne h'.1 h'.2])
        (fun _ _ _ _ heq => Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq))
        (fun ⟨h1, a⟩ hp =>
          let h' : DepPrefix α (m + (d + 1)) := (h1, a)
          ⟨h', by
            have hh := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hne : m ≠ m + d + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_add_right m d))
            change depTake m (Nat.le_add_right m (d + 1)) (h1, a) = h
            rw [depTake_succ_ne m (Nat.le_add_right m (d + 1)) hne h1 a]; exact hh, rfl⟩)
        (fun _ _ => rfl)
    rw [hrhs, Finset.sum_product]
    refine Finset.sum_congr rfl fun h1 _ => ?_
    unfold probExpect; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hprod_step h1 a]; ring

/-- Running adapted sum `∑_{k < n} X_k(h_k, a_k)` on `DepPrefix α n`. -/
def depSum {α : ℕ → Type} (X : ∀ k, DepPrefix α k → α k → ℝ) : ∀ n, DepPrefix α n → ℝ
  | 0, _ => 0
  | n + 1, h => depSum X n h.1 + X n h.1 h.2

/-- Dependent Azuma MGF bound by induction on `n`. -/
theorem depAzuma_mgf {α : ℕ → Type} [∀ k, Fintype (α k)]
    (K : ∀ k, DepPrefix α k → ProbDistribution (α k))
    (X : ∀ k, DepPrefix α k → α k → ℝ) (v : ℕ → ℝ) (t : ℝ)
    (hmgf : ∀ k (h : DepPrefix α k),
      probExpect (K k h) (fun a => Real.exp (t * X k h a)) ≤ Real.exp (v k * t ^ 2)) :
    ∀ n, probExpect (depPathLaw K n) (fun h => Real.exp (t * depSum X n h)) ≤
      Real.exp ((∑ k ∈ Finset.range n, v k) * t ^ 2)
  | 0 => by
    change probExpect (ProbDistribution.constant ()) (fun _ : Unit => Real.exp (t * 0)) ≤
      Real.exp ((∑ k ∈ Finset.range 0, v k) * t ^ 2)
    rw [probExpect_const]; simp
  | n + 1 => by
    change probExpect (probBind (depPathLaw K n) (K n))
      (fun p : DepPrefix α n × α n => Real.exp (t * (depSum X n p.1 + X n p.1 p.2))) ≤ _
    rw [probExpect_bind, Finset.sum_range_succ, add_mul, Real.exp_add]
    have hstep : ∀ h1 : DepPrefix α n,
        probExpect (K n h1) (fun a => Real.exp (t * (depSum X n h1 + X n h1 a))) ≤
          Real.exp (t * depSum X n h1) * Real.exp (v n * t ^ 2) := fun h1 => by
      have heq : (fun a => Real.exp (t * (depSum X n h1 + X n h1 a))) =
          fun a => Real.exp (t * depSum X n h1) * Real.exp (t * X n h1 a) := funext fun a => by
        rw [mul_add, Real.exp_add]
      rw [heq, probExpect_smul]
      exact mul_le_mul_of_nonneg_left (hmgf n h1) (Real.exp_pos _).le
    calc probExpect (depPathLaw K n) (fun h1 => probExpect (K n h1)
            (fun a => Real.exp (t * (depSum X n h1 + X n h1 a))))
        ≤ probExpect (depPathLaw K n) (fun h1 => Real.exp (t * depSum X n h1) * Real.exp (v n * t ^ 2)) :=
          probExpect_mono (depPathLaw K n) hstep
      _ = Real.exp (v n * t ^ 2) * probExpect (depPathLaw K n) (fun h1 => Real.exp (t * depSum X n h1)) := by
          rw [← probExpect_smul]; congr 1; funext h1; ring
      _ ≤ Real.exp (v n * t ^ 2) * Real.exp ((∑ k ∈ Finset.range n, v k) * t ^ 2) :=
          mul_le_mul_of_nonneg_left (depAzuma_mgf K X v t hmgf n) (Real.exp_pos _).le
      _ = _ := by ring

/-- Two-sided dependent Azuma–Chernoff concentration tail (`sec_estimator.tex:275–278`). -/
theorem depAzuma_subgaussian_tail {α : ℕ → Type} [∀ k, Fintype (α k)]
    (K : ∀ k, DepPrefix α k → ProbDistribution (α k))
    (X : ∀ k, DepPrefix α k → α k → ℝ) (v : ℕ → ℝ) (n : ℕ)
    (hmgf : ∀ (t : ℝ) k (h : DepPrefix α k),
      probExpect (K k h) (fun a => Real.exp (t * X k h a)) ≤ Real.exp (v k * t ^ 2))
    {V θ : ℝ} (hV : 0 < V) (hsumV : ∑ k ∈ Finset.range n, v k ≤ V) (hθ : 0 ≤ θ) :
    probEvent (depPathLaw K n) (fun h => θ ≤ |depSum X n h|) ≤
      2 * Real.exp (-θ ^ 2 / (4 * V)) := by
  have hone : ∀ (sg : ℝ), sg = 1 ∨ sg = -1 →
      probEvent (depPathLaw K n) (fun h => θ ≤ sg * depSum X n h) ≤ Real.exp (-θ ^ 2 / (4 * V)) := by
    intro sg hsg
    let t : ℝ := θ / (2 * V)
    have ht : 0 ≤ t := div_nonneg hθ (by positivity)
    have hmarkov : Real.exp (t * θ) * probEvent (depPathLaw K n) (fun h => θ ≤ sg * depSum X n h) ≤
        probExpect (depPathLaw K n) (fun h => Real.exp ((sg * t) * depSum X n h)) := by
      rw [probEvent_eq_expect, ← probExpect_smul]
      refine probExpect_mono (depPathLaw K n) fun h => ?_
      split_ifs with hh
      · rw [mul_one, mul_comm sg t, mul_assoc]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh ht)
      · rw [mul_zero]; exact (Real.exp_pos _).le
    have hmgf_le : probExpect (depPathLaw K n) (fun h => Real.exp ((sg * t) * depSum X n h)) ≤
        Real.exp (V * t ^ 2) := by
      have h1 := depAzuma_mgf K X v (sg * t) (hmgf (sg * t)) n
      have hsg2 : (sg * t) ^ 2 = t ^ 2 := by
        rw [mul_pow]; rcases hsg with rfl | rfl <;> ring
      rw [hsg2] at h1
      exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsumV (sq_nonneg t)))
    have hle := hmarkov.trans hmgf_le
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(t * θ))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
    refine hmul.trans (le_of_eq (congrArg Real.exp ?_))
    dsimp only [t]; field_simp [hV.ne']; ring
  have hsub : ∀ h : DepPrefix α n, θ ≤ |depSum X n h| →
      (θ ≤ 1 * depSum X n h) ∨ (θ ≤ (-1) * depSum X n h) := fun h hh => by
    rcases le_abs.mp hh with h1 | h2
    · left; linarith
    · right; linarith
  calc probEvent (depPathLaw K n) (fun h => θ ≤ |depSum X n h|)
      ≤ probEvent (depPathLaw K n) (fun h => (θ ≤ 1 * depSum X n h) ∨ (θ ≤ (-1) * depSum X n h)) :=
        probEvent_mono (depPathLaw K n) hsub
    _ ≤ probEvent (depPathLaw K n) (fun h => θ ≤ 1 * depSum X n h) +
          probEvent (depPathLaw K n) (fun h => θ ≤ (-1) * depSum X n h) :=
        probEvent_union_le (depPathLaw K n) _ _
    _ ≤ Real.exp (-θ ^ 2 / (4 * V)) + Real.exp (-θ ^ 2 / (4 * V)) :=
        add_le_add (hone 1 (Or.inl rfl)) (hone (-1) (Or.inr rfl))
    _ = 2 * Real.exp (-θ ^ 2 / (4 * V)) := by ring

/-! ### Exact Finite Breakpoint-Partition Coupling (`singleBitPartition` & `AdaptiveSignProcess`) -/

/-- Endpoint `k` (`0 ≤ k ≤ M_cell`) of cell partition for sign `b` and mean `μ` on `[-2, 2]`. -/
def bitCellEndpoint (M_cell : ℕ) (μ : ℝ) (b : Bool) (k : ℕ) : ℝ :=
  if b then -2 * μ + (1 + μ) * (2 * (k : ℝ) / (M_cell : ℝ))
  else -2 + (1 - μ) * (2 * (k : ℝ) / (M_cell : ℝ))

lemma bitCellEndpoint_mem_Icc {M_cell : ℕ} (hM : 0 < M_cell) {μ : ℝ} (hμ0 : -1 ≤ μ) (hμ1 : μ ≤ 1)
    (b : Bool) {k : ℕ} (hk : k ≤ M_cell) :
    bitCellEndpoint M_cell μ b k ∈ Set.Icc (-2 : ℝ) 2 := by
  have hMpos : (0 : ℝ) < (M_cell : ℝ) := Nat.cast_pos.mpr hM
  have hk_le : (k : ℝ) ≤ (M_cell : ℝ) := by exact_mod_cast hk
  have hfrac0 : 0 ≤ 2 * (k : ℝ) / (M_cell : ℝ) := by positivity
  have hfrac2 : 2 * (k : ℝ) / (M_cell : ℝ) ≤ 2 := by rw [div_le_iff₀ hMpos]; linarith
  unfold bitCellEndpoint
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> nlinarith

/-- Finite set of nonneg absolute breakpoints in `[0, 2]` refining all cell intervals for `μ ∈ S_μ`. -/
def bitBreakpoints (M_cell : ℕ) (S_μ : Finset ℝ) : Finset ℝ :=
  insert (0 : ℝ) (insert (2 : ℝ) (S_μ.biUnion fun μ =>
    ((Finset.range (M_cell + 1)).image fun k => |bitCellEndpoint M_cell μ false k|) ∪
    ((Finset.range (M_cell + 1)).image fun k => |bitCellEndpoint M_cell μ true k|)))

/-- Single-bit exact finite breakpoint coupling data for cell count `M_cell` and reachable means `S_μ`. -/
structure BitCouplingData (M_cell : ℕ) (S_μ : Finset ℝ) where
  R : ℕ
  hR : 0 < R
  w : ProbDistribution (Fin R)
  u : Fin R → ℝ
  hu_bounds : ∀ r, 0 ≤ u r ∧ u r ≤ 2
  decY : ℝ → Fin R → Bool → Bool
  decC : ℝ → Fin R → Bool → Fin M_cell
  decD' : ℝ → Fin R → Bool → ℝ
  hcouplingZ : ∀ μ ∈ S_μ, ∀ r χ,
    couplingZ μ (signVal (decY μ r χ)) (decD' μ r χ) = signVal χ * u r
  hD'_bounds : ∀ μ ∈ S_μ, ∀ r χ, -1 ≤ decD' μ r χ ∧ decD' μ r χ ≤ 1
  hround_err : ∀ μ ∈ S_μ, ∀ r χ,
    |cellMidpoint M_cell (decC μ r χ) - decD' μ r χ| ≤ 1 / (M_cell : ℝ)
  hlaw : ∀ μ ∈ S_μ, ∀ (b : Bool) (c : Fin M_cell),
    ∑ r : Fin R, ∑ χ : Bool,
      (if decY μ r χ = b ∧ decC μ r χ = c then (w r : ℝ) * (1 / 2 : ℝ) else 0) =
      ((1 + signVal b * μ) / 2) * (1 / (M_cell : ℝ))
  hD'_cond_cell : ∀ μ ∈ S_μ, ∀ (b : Bool) (c : Fin M_cell),
    ∑ r : Fin R, ∑ χ : Bool,
      (if decY μ r χ = b ∧ decC μ r χ = c then (w r : ℝ) * (1 / 2 : ℝ) * decD' μ r χ else 0) =
      ((1 + signVal b * μ) / 2) * (1 / (M_cell : ℝ)) * cellMidpoint M_cell c

/-- Exact construction of `BitCouplingData M_cell S_μ` via symmetric signed grid telescoping! -/
def buildBitCoupling {M_cell : ℕ} (hM : 0 < M_cell) (S_μ : Finset ℝ)
    (hS : ∀ μ ∈ S_μ, -1 ≤ μ ∧ μ ≤ 1) : BitCouplingData M_cell S_μ := by
  classical
  let pts : List ℝ := (bitBreakpoints M_cell S_μ).sort (· ≤ ·)
  have hpts_nodup : pts.Nodup := Finset.sort_nodup _ (· ≤ ·)
  have hpts_le : pts.Pairwise (· ≤ ·) := Finset.pairwise_sort _ (· ≤ ·)
  have hpts_lt : pts.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hpts_le ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hpts_le i j hi hj hij)
      (fun heq => absurd (hpts_nodup.getElem_inj_iff.mp heq) hij.ne)
  have h0_mem : (0 : ℝ) ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self 0 _)
  have h2_mem : (2 : ℝ) ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr
    (Finset.mem_insert_of_mem (Finset.mem_insert_self 2 _))
  have hpts_Icc : ∀ x ∈ pts, 0 ≤ x ∧ x ≤ 2 := by
    intro x hx
    have hx' := (Finset.mem_sort (· ≤ ·)).mp hx
    rcases Finset.mem_insert.mp hx' with rfl | hx1
    · norm_num
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · norm_num
      · rcases Finset.mem_biUnion.mp hx2 with ⟨μ, hμ, hμx⟩
        rcases Finset.mem_union.mp hμx with hf | ht
        · rcases Finset.mem_image.mp hf with ⟨k, hk, rfl⟩
          have hI := bitCellEndpoint_mem_Icc hM (hS μ hμ).1 (hS μ hμ).2 false
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
          exact ⟨abs_nonneg _, abs_le.mpr ⟨hI.1, hI.2⟩⟩
        · rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
          have hI := bitCellEndpoint_mem_Icc hM (hS μ hμ).1 (hS μ hμ).2 true
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
          exact ⟨abs_nonneg _, abs_le.mpr ⟨hI.1, hI.2⟩⟩
  have hlen_ge2 : 2 ≤ pts.length := by
    rcases List.mem_iff_getElem.mp h0_mem with ⟨i0, hi0, h0e⟩
    rcases List.mem_iff_getElem.mp h2_mem with ⟨i2, hi2, h2e⟩
    have hne : i0 ≠ i2 := fun h => by subst h; linarith
    omega
  let R : ℕ := pts.length - 1
  have hR_pos : 0 < R := by omega
  have hpts_len : pts.length = R + 1 := by omega
  let a : ℕ → ℝ := fun i => if hi : i < pts.length then pts[i]'hi else 2
  have ha_lt : ∀ {i j : ℕ}, i < j → j ≤ R → a i < a j := by
    intro i j hij hj
    simp only [a, (show i < pts.length by omega), (show j < pts.length by omega), ↓reduceDIte]
    exact List.pairwise_iff_getElem.mp hpts_lt i j (by omega) (by omega) hij
  have ha0 : a 0 = 0 := by
    rcases List.mem_iff_getElem.mp h0_mem with ⟨k, hk, hk0⟩
    have hle : a 0 ≤ 0 := by
      by_cases hk' : k = 0
      · subst hk'; simp only [a, (show 0 < pts.length by omega), ↓reduceDIte]; exact hk0.le
      · have h1 := ha_lt (Nat.pos_of_ne_zero hk') (by omega)
        simp only [a, hk, ↓reduceDIte] at h1; linarith
    have hge : 0 ≤ a 0 := by
      simp only [a, (show 0 < pts.length by omega), ↓reduceDIte]
      exact (hpts_Icc _ (List.getElem_mem _)).1
    linarith
  have haR : a R = 2 := by
    rcases List.mem_iff_getElem.mp h2_mem with ⟨k, hk, hk2⟩
    have hge : 2 ≤ a R := by
      by_cases hk' : k = R
      · subst hk'; simp only [a, hk, ↓reduceDIte]; exact hk2.symm.le
      · have h1 := ha_lt (show k < R by omega) le_rfl
        simp only [a, hk, ↓reduceDIte] at h1; linarith
    have hle : a R ≤ 2 := by
      simp only [a, (show R < pts.length by omega), ↓reduceDIte]
      exact (hpts_Icc _ (List.getElem_mem _)).2
    linarith
  have hw_pos : ∀ r : Fin R, 0 < (a (r.val + 1) - a r.val) / 2 := fun r =>
    div_pos (sub_pos.mpr (ha_lt (Nat.lt_succ_self r.val) r.isLt)) (by norm_num)
  have hw_sum : ∑ r : Fin R, (a (r.val + 1) - a r.val) / 2 = 1 := by
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun j => a (j + 1) - a j) R,
      Finset.range_eq_Ico, sum_Ico_sub_telescope a (Nat.zero_le R), haR, ha0]
    norm_num
  let wDist : ProbDistribution (Fin R) :=
    ProbDistribution.mk' (fun r => (a (r.val + 1) - a r.val) / 2)
      (fun r => (hw_pos r).le) hw_sum
  let uVal : Fin R → ℝ := fun r => (a r.val + a (r.val + 1)) / 2
  -- Symmetric signed grid `sGrid : ℕ → ℝ` on `0, ..., 2 * R` covering `[-2, 2]`
  let sGrid : ℕ → ℝ := fun k => if k < R then -a (R - k) else a (k - R)
  have hsGrid_lt : ∀ {i j : ℕ}, i < j → j ≤ 2 * R → sGrid i < sGrid j := by
    intro i j hij hj
    dsimp only [sGrid]
    split_ifs with hi hjl
    · have := ha_lt (show R - j < R - i by omega) (by omega); linarith
    · have h1 : a 0 < a (R - i) := ha_lt (by omega) (by omega)
      have h2 : a 0 ≤ a (j - R) := by
        by_cases h0 : j - R = 0
        · rw [h0]
        · exact (ha_lt (Nat.pos_of_ne_zero h0) (by omega)).le
      linarith [ha0]
    · omega
    · exact ha_lt (by omega) (by omega)
  have hsGrid_le_iff : ∀ {i j : ℕ}, i ≤ 2 * R → j ≤ 2 * R → (sGrid i ≤ sGrid j ↔ i ≤ j) := by
    intro i j hi hj; constructor
    · intro hle; by_contra hgt; push Not at hgt; linarith [hsGrid_lt hgt hi]
    · intro hij; rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (hsGrid_lt hlt hj).le
  have hsGrid_mem_abs : ∀ x : ℝ, |x| ∈ pts → ∃ k ≤ 2 * R, sGrid k = x := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨m, hm, hmx⟩
    have ha_m : a m = |x| := by simp only [a, hm, ↓reduceDIte]; exact hmx
    by_cases hx0 : 0 ≤ x
    · refine ⟨R + m, by omega, ?_⟩
      dsimp only [sGrid]; simp only [(show ¬ R + m < R by omega), ↓reduceIte, Nat.add_sub_cancel_left]
      rw [ha_m, abs_of_nonneg hx0]
    · push Not at hx0
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        rw [ha0] at ha_m; linarith [abs_pos.mpr hx0.ne]
      refine ⟨R - m, by omega, ?_⟩
      dsimp only [sGrid]
      simp only [(show R - m < R by omega), ↓reduceIte, (show R - (R - m) = m by omega)]
      rw [ha_m, abs_of_neg hx0, neg_neg]
  -- Bijection `eGrid : Fin R × Bool ≃ Fin (2 * R)` matching subintervals `[sGrid k, sGrid (k+1)]`
  let eGrid : Fin R × Bool ≃ Fin (2 * R) :=
    { toFun := fun p => if p.2 then ⟨R + p.1.val, by omega⟩ else ⟨R - 1 - p.1.val, by omega⟩
      invFun := fun k => if hk : k.val < R then (⟨R - 1 - k.val, by omega⟩, false)
                         else (⟨k.val - R, by omega⟩, true)
      left_inv := fun ⟨r, b⟩ => by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, (show R - 1 - r.val < R by omega), ↓reduceDIte]
          exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
        · simp only [↓reduceIte, (show ¬ R + r.val < R by omega), ↓reduceDIte]
          exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      right_inv := fun k => by
        by_cases hk : k.val < R
        · simp only [hk, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]; ext; dsimp; omega
        · simp only [hk, ↓reduceDIte, ↓reduceIte]; ext; dsimp; omega }
  have heGrid_mid : ∀ p : Fin R × Bool,
      signVal p.2 * uVal p.1 = (sGrid (eGrid p).val + sGrid ((eGrid p).val + 1)) / 2 := by
    rintro ⟨r, b⟩
    cases b
    · simp only [eGrid, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, signVal, uVal, sGrid]
      have h1 : R - 1 - r.val < R := by omega
      have h2 : R - (R - 1 - r.val) = r.val + 1 := by omega
      by_cases h3 : R - 1 - r.val + 1 < R
      · have h4 : R - (R - 1 - r.val + 1) = r.val := by omega
        simp only [h1, h3, ↓reduceIte, h2, h4]; ring
      · have h4 : r.val = 0 := by omega
        have hlt : R - 1 < R := by omega
        have hge : ¬ R - 1 + 1 < R := by omega
        have hsub1 : R - (R - 1) = 1 := by omega
        have hsub0 : R - 1 + 1 - R = 0 := by omega
        simp only [h4, Nat.sub_zero, hlt, hge, ↓reduceIte, hsub1, hsub0, ha0]; ring
    · simp only [eGrid, Equiv.coe_fn_mk, ↓reduceIte, signVal, uVal, sGrid]
      have h1 : ¬ R + r.val < R := by omega
      have h2 : ¬ R + r.val + 1 < R := by omega
      have h3 : R + r.val - R = r.val := by omega
      have h4 : R + r.val + 1 - R = r.val + 1 := by omega
      simp only [h1, h2, ↓reduceIte, h3, h4]; ring
  have heGrid_width : ∀ p : Fin R × Bool,
      (wDist p.1 : ℝ) * (1 / 2 : ℝ) = (sGrid ((eGrid p).val + 1) - sGrid (eGrid p).val) / 4 := by
    rintro ⟨r, b⟩
    have hw : (wDist r : ℝ) = (a (r.val + 1) - a r.val) / 2 := rfl
    rw [hw]
    cases b
    · simp only [eGrid, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, sGrid]
      have h1 : R - 1 - r.val < R := by omega
      have h2 : R - (R - 1 - r.val) = r.val + 1 := by omega
      by_cases h3 : R - 1 - r.val + 1 < R
      · have h4 : R - (R - 1 - r.val + 1) = r.val := by omega
        simp only [h1, h3, ↓reduceIte, h2, h4]; ring
      · have h4 : r.val = 0 := by omega
        have hlt : R - 1 < R := by omega
        have hge : ¬ R - 1 + 1 < R := by omega
        have hsub1 : R - (R - 1) = 1 := by omega
        have hsub0 : R - 1 + 1 - R = 0 := by omega
        simp only [h4, Nat.sub_zero, hlt, hge, ↓reduceIte, hsub1, hsub0, ha0]; ring
    · simp only [eGrid, Equiv.coe_fn_mk, ↓reduceIte, sGrid]
      have h1 : ¬ R + r.val < R := by omega
      have h2 : ¬ R + r.val + 1 < R := by omega
      have h3 : R + r.val - R = r.val := by omega
      have h4 : R + r.val + 1 - R = r.val + 1 := by omega
      simp only [h1, h2, ↓reduceIte, h3, h4]; ring
  -- Decoder functions from `(μ, r, χ)` via `z = signVal χ * uVal r`
  let decY : ℝ → Fin R → Bool → Bool := fun μ r χ => decide (-2 * μ ≤ signVal χ * uVal r)
  let decD' : ℝ → Fin R → Bool → ℝ := fun μ r χ =>
    let z := signVal χ * uVal r
    let y := signVal (decY μ r χ)
    if 1 + μ * y = 0 then 0 else (z - y + μ) / (1 + μ * y)
  let decC : ℝ → Fin R → Bool → Fin M_cell := fun μ r χ =>
    ⟨min (M_cell - 1) (Nat.floor ((decD' μ r χ + 1) * (M_cell : ℝ) / 2)), by omega⟩
  -- Key characterization: for `μ ∈ S_μ`, `z = signVal χ * uVal r` avoids every endpoint!
  have hz_strict_mem : ∀ μ ∈ S_μ, ∀ (r : Fin R) (χ : Bool),
      ∃ (b : Bool) (c : Fin M_cell),
        bitCellEndpoint M_cell μ b c.val < signVal χ * uVal r ∧
        signVal χ * uVal r < bitCellEndpoint M_cell μ b (c.val + 1) := by
    intro μ hμ r χ
    let k := (eGrid (r, χ)).val
    have hk_lt : k < 2 * R := (eGrid (r, χ)).isLt
    have hz_eq : signVal χ * uVal r = (sGrid k + sGrid (k + 1)) / 2 := heGrid_mid (r, χ)
    have hmid_lo : sGrid k < signVal χ * uVal r := by
      rw [hz_eq]; linarith [hsGrid_lt (Nat.lt_succ_self k) (by omega)]
    have hmid_hi : signVal χ * uVal r < sGrid (k + 1) := by
      rw [hz_eq]; linarith [hsGrid_lt (Nat.lt_succ_self k) (by omega)]
    have hmem_ep : ∀ (b : Bool) (j : ℕ), j ≤ M_cell →
        ∃ m ≤ 2 * R, sGrid m = bitCellEndpoint M_cell μ b j := fun b j hj => by
      refine hsGrid_mem_abs _ ((Finset.mem_sort (· ≤ ·)).mpr
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨μ, hμ, ?_⟩))))
      cases b
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
    obtain ⟨m_mid, hm_mid_le, hm_mid⟩ := hmem_ep true 0 (Nat.zero_le M_cell)
    have hmid_val : bitCellEndpoint M_cell μ true 0 = -2 * μ := by simp [bitCellEndpoint]
    rw [hmid_val] at hm_mid
    have hfind_cell : ∀ (b : Bool) (m_lo m_hi : ℕ),
        m_lo ≤ k → k + 1 ≤ m_hi → m_hi ≤ 2 * R →
        sGrid m_lo = bitCellEndpoint M_cell μ b 0 →
        sGrid m_hi = bitCellEndpoint M_cell μ b M_cell →
        ∃ c : Fin M_cell,
          bitCellEndpoint M_cell μ b c.val < signVal χ * uVal r ∧
          signVal χ * uVal r < bitCellEndpoint M_cell μ b (c.val + 1) := by
      intro b m_lo m_hi hlo hhi hmhi hslo hshi
      have hMpos : (0 : ℝ) < (M_cell : ℝ) := Nat.cast_pos.mpr hM
      have hex_k : ∃ c : ℕ, c < M_cell ∧
          bitCellEndpoint M_cell μ b c ≤ sGrid k ∧ sGrid (k + 1) ≤ bitCellEndpoint M_cell μ b (c + 1) := by
        have hstep : ∀ n : ℕ, n ≤ M_cell →
            (bitCellEndpoint M_cell μ b n ≤ sGrid k) ∨
            ∃ c < n, bitCellEndpoint M_cell μ b c ≤ sGrid k ∧
              sGrid (k + 1) ≤ bitCellEndpoint M_cell μ b (c + 1) := by
          intro n hn
          induction n with
          | zero => left; rw [← hslo]; exact (hsGrid_le_iff (by omega) (by omega)).mpr hlo
          | succ n ih =>
            rcases ih (by omega) with hprev | ⟨c, hc, h1, h2⟩
            · obtain ⟨mn, hmn_le, hmn⟩ := hmem_ep b (n + 1) hn
              by_cases hcmp : mn ≤ k
              · left; rw [← hmn]; exact (hsGrid_le_iff hmn_le (by omega)).mpr hcmp
              · right; refine ⟨n, Nat.lt_succ_self n, hprev, ?_⟩
                rw [← hmn]; exact (hsGrid_le_iff (by omega) hmn_le).mpr (by omega)
            · right; exact ⟨c, by omega, h1, h2⟩
        rcases hstep M_cell le_rfl with htop | ⟨c, hc, h1, h2⟩
        · exfalso
          have : sGrid m_hi ≤ sGrid k := by rw [hshi]; exact htop
          have := (hsGrid_le_iff hmhi (by omega)).mp this; omega
        · exact ⟨c, hc, h1, h2⟩
      rcases hex_k with ⟨c, hc, h1, h2⟩
      exact ⟨⟨c, hc⟩, lt_of_le_of_lt h1 hmid_lo, lt_of_lt_of_le hmid_hi h2⟩
    by_cases hcmp : m_mid ≤ k
    · obtain ⟨m_hi, hm_hi_le, hm_hi⟩ := hmem_ep true M_cell le_rfl
      have hhi_val : bitCellEndpoint M_cell μ true M_cell = 2 := by
        have hMpos : (0 : ℝ) < (M_cell : ℝ) := Nat.cast_pos.mpr hM
        unfold bitCellEndpoint; simp only [↓reduceIte]; field_simp [hMpos.ne']; ring
      have hm_hi_eq : m_hi = 2 * R := by
        have hs2 : sGrid (2 * R) = 2 := by
          dsimp only [sGrid]; simp only [(show ¬ 2 * R < R by omega), ↓reduceIte,
            (show 2 * R - R = R by omega), haR]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [hsGrid_lt hlt le_rfl, hs2, hm_hi, hhi_val]
        · omega
      rcases hfind_cell true m_mid m_hi hcmp (by omega) hm_hi_le (by rw [hm_mid, hmid_val]) hm_hi with
        ⟨c, h1, h2⟩
      exact ⟨true, c, h1, h2⟩
    · obtain ⟨m_lo, hm_lo_le, hm_lo⟩ := hmem_ep false 0 (Nat.zero_le M_cell)
      have hlo_val : bitCellEndpoint M_cell μ false 0 = -2 := by simp [bitCellEndpoint]
      have hm_lo_eq : m_lo = 0 := by
        have hs0 : sGrid 0 = -2 := by
          dsimp only [sGrid]; simp only [hR_pos, ↓reduceIte, Nat.sub_zero, haR]
        by_contra hne
        have hlt : 0 < m_lo := Nat.pos_of_ne_zero hne
        linarith [hsGrid_lt hlt hm_lo_le, hs0, hm_lo, hlo_val]
      have htop_f : bitCellEndpoint M_cell μ false M_cell = -2 * μ := by
        have hMpos : (0 : ℝ) < (M_cell : ℝ) := Nat.cast_pos.mpr hM
        unfold bitCellEndpoint; simp only [Bool.false_eq_true, ↓reduceIte]; field_simp [hMpos.ne']; ring
      rcases hfind_cell false m_lo m_mid (by omega) (by omega) hm_mid_le hm_lo (by rw [hm_mid, htop_f]) with
        ⟨c, h1, h2⟩
      exact ⟨false, c, h1, h2⟩
  -- Equivalence: `(decY μ r χ = b ∧ decC μ r χ = c)` iff `z ∈ (bitCellEndpoint b c, bitCellEndpoint b (c+1))`
  have hdec_iff : ∀ μ ∈ S_μ, ∀ (r : Fin R) (χ : Bool) (b : Bool) (c : Fin M_cell),
      (decY μ r χ = b ∧ decC μ r χ = c) ↔
        (bitCellEndpoint M_cell μ b c.val < signVal χ * uVal r ∧
         signVal χ * uVal r < bitCellEndpoint M_cell μ b (c.val + 1)) := by
    intro μ hμ r χ b c
    have hMpos : (0 : ℝ) < (M_cell : ℝ) := Nat.cast_pos.mpr hM
    have hfwd : ∀ (b' : Bool) (c' : Fin M_cell),
        bitCellEndpoint M_cell μ b' c'.val < signVal χ * uVal r →
        signVal χ * uVal r < bitCellEndpoint M_cell μ b' (c'.val + 1) →
        decY μ r χ = b' ∧ decC μ r χ = c' ∧
        0 < 1 + μ * signVal b' ∧
        -1 + 2 * (c'.val : ℝ) / (M_cell : ℝ) < decD' μ r χ ∧
        decD' μ r χ < -1 + 2 * ((c'.val : ℝ) + 1) / (M_cell : ℝ) := by
      intro b' c' hlo hhi
      have hwidth_pos : 0 < (1 + signVal b' * μ) * (2 / (M_cell : ℝ)) := by
        have hdiff : bitCellEndpoint M_cell μ b' (c'.val + 1) - bitCellEndpoint M_cell μ b' c'.val =
            (1 + signVal b' * μ) * (2 / (M_cell : ℝ)) := by
          unfold bitCellEndpoint; cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte, signVal] <;>
            push_cast <;> ring
        linarith
      have hden_pos : 0 < 1 + μ * signVal b' := by
        have hpos2 : 0 < 2 / (M_cell : ℝ) := by positivity
        nlinarith [mul_comm (signVal b') μ]
      have hy_eq : decY μ r χ = b' := by
        dsimp only [decY]
        cases b'
        · have hle_mid : bitCellEndpoint M_cell μ false (c'.val + 1) ≤ -2 * μ := by
            unfold bitCellEndpoint; simp only [Bool.false_eq_true, ↓reduceIte]
            have h1 : 2 * ((c'.val + 1 : ℕ) : ℝ) / (M_cell : ℝ) ≤ 2 := by
              rw [div_le_iff₀ hMpos]; have : (c'.val : ℝ) + 1 ≤ (M_cell : ℝ) := by exact_mod_cast c'.isLt
              push_cast; linarith
            have h1m : 0 ≤ 1 - μ := by linarith [(hS μ hμ).2]
            nlinarith
          exact decide_eq_false (by linarith)
        · have hge_mid : -2 * μ ≤ bitCellEndpoint M_cell μ true c'.val := by
            unfold bitCellEndpoint; simp only [↓reduceIte]
            have h1p : 0 ≤ 1 + μ := by linarith [(hS μ hμ).1]
            have hfrac : 0 ≤ 2 * (c'.val : ℝ) / (M_cell : ℝ) := by positivity
            nlinarith
          exact decide_eq_true (by linarith)
      have hD'_eq : decD' μ r χ = (signVal χ * uVal r - signVal b' + μ) / (1 + μ * signVal b') := by
        dsimp only [decD']; rw [hy_eq]; simp only [hden_pos.ne', ↓reduceIte]
      have hep_lin : ∀ n : ℕ, bitCellEndpoint M_cell μ b' n =
          signVal b' - μ + (1 + μ * signVal b') * (-1 + 2 * (n : ℝ) / (M_cell : ℝ)) := fun n => by
        unfold bitCellEndpoint; cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte, signVal] <;> ring
      have hD'_lo : -1 + 2 * (c'.val : ℝ) / (M_cell : ℝ) < decD' μ r χ := by
        rw [hD'_eq, lt_div_iff₀ hden_pos]; rw [hep_lin] at hlo; linarith
      have hD'_hi : decD' μ r χ < -1 + 2 * ((c'.val : ℝ) + 1) / (M_cell : ℝ) := by
        rw [hD'_eq, div_lt_iff₀ hden_pos]; rw [hep_lin] at hhi; push_cast at hhi; linarith
      have hfl_eq : Nat.floor ((decD' μ r χ + 1) * (M_cell : ℝ) / 2) = c'.val := by
        rw [Nat.floor_eq_iff (by
          have : 0 ≤ decD' μ r χ + 1 := by
            have : 0 ≤ 2 * (c'.val : ℝ) / (M_cell : ℝ) := by positivity
            linarith
          positivity)]
        constructor
        · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          have h1 := mul_le_mul_of_nonneg_right hD'_lo.le hMpos.le
          have h2 : (-1 + 2 * (c'.val : ℝ) / (M_cell : ℝ)) * (M_cell : ℝ) =
              -(M_cell : ℝ) + 2 * (c'.val : ℝ) := by field_simp [hMpos.ne']
          linarith
        · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
          have h1 := mul_lt_mul_of_pos_right hD'_hi hMpos
          have h2 : (-1 + 2 * ((c'.val : ℝ) + 1) / (M_cell : ℝ)) * (M_cell : ℝ) =
              -(M_cell : ℝ) + 2 * ((c'.val : ℝ) + 1) := by field_simp [hMpos.ne']
          linarith
      have hc_eq : decC μ r χ = c' := by
        apply Fin.ext; dsimp only [decC]; rw [hfl_eq]; omega
      exact ⟨hy_eq, hc_eq, hden_pos, hD'_lo, hD'_hi⟩
    constructor
    · intro ⟨hy, hc⟩
      obtain ⟨b', c', hlo, hhi⟩ := hz_strict_mem μ hμ r χ
      obtain ⟨hy', hc', _, _, _⟩ := hfwd b' c' hlo hhi
      have hb : b = b' := hy.symm.trans hy'
      have hcc : c = c' := hc.symm.trans hc'
      subst hb; subst hcc; exact ⟨hlo, hhi⟩
    · intro ⟨hlo, hhi⟩
      obtain ⟨hy, hc, _, _, _⟩ := hfwd b c hlo hhi
      exact ⟨hy, hc⟩
  -- Prove the 5 `BitCouplingData` fields cleanly!
  refine
    { R := R
      hR := hR_pos
      w := wDist
      u := uVal
      hu_bounds := fun r => by
        have h1 : 0 ≤ a r.val := by
          by_cases hr0 : r.val = 0
          · rw [hr0, ha0]
          · linarith [ha0, ha_lt (Nat.pos_of_ne_zero hr0) (by omega)]
        have h2 : a (r.val + 1) ≤ 2 := by
          by_cases hr1 : r.val + 1 = R
          · rw [hr1, haR]
          · linarith [haR, ha_lt (show r.val + 1 < R by omega) le_rfl]
        have hlt := ha_lt (Nat.lt_succ_self r.val) r.isLt
        dsimp only [uVal]; constructor <;> linarith
      decY := decY
      decC := decC
      decD' := decD'
      hcouplingZ := fun μ hμ r χ => by
        obtain ⟨b, c, hlo, hhi⟩ := hz_strict_mem μ hμ r χ
        have hMpos : (0 : ℝ) < (M_cell : ℝ) := Nat.cast_pos.mpr hM
        have ⟨hy, _, hden_pos⟩ : decY μ r χ = b ∧ decC μ r χ = c ∧ 0 < 1 + μ * signVal b := by
          have ⟨hy, hc⟩ := (hdec_iff μ hμ r χ b c).mpr ⟨hlo, hhi⟩
          have hdiff : bitCellEndpoint M_cell μ b (c.val + 1) - bitCellEndpoint M_cell μ b c.val =
              (1 + signVal b * μ) * (2 / (M_cell : ℝ)) := by
            unfold bitCellEndpoint; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, signVal] <;>
              push_cast <;> ring
          exact ⟨hy, hc, by nlinarith [show (0 : ℝ) < 2 / (M_cell : ℝ) by positivity, mul_comm (signVal b) μ]⟩
        unfold couplingZ; dsimp only [decD']
        rw [hy]; simp only [hden_pos.ne', ↓reduceIte]
        rw [mul_div_cancel₀ _ hden_pos.ne']; ring
      hD'_bounds := fun μ hμ r χ => by
        obtain ⟨b, c, hlo, hhi⟩ := hz_strict_mem μ hμ r χ
        have hMpos : (0 : ℝ) < (M_cell : ℝ) := Nat.cast_pos.mpr hM
        have ⟨hy, _⟩ := (hdec_iff μ hμ r χ b c).mpr ⟨hlo, hhi⟩
        have hdiff : bitCellEndpoint M_cell μ b (c.val + 1) - bitCellEndpoint M_cell μ b c.val =
            (1 + signVal b * μ) * (2 / (M_cell : ℝ)) := by
          unfold bitCellEndpoint; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, signVal] <;>
            push_cast <;> ring
        have hden_pos : 0 < 1 + μ * signVal b := by
          nlinarith [show (0 : ℝ) < 2 / (M_cell : ℝ) by positivity, mul_comm (signVal b) μ]
        have hep_lin : ∀ n : ℕ, bitCellEndpoint M_cell μ b n =
            signVal b - μ + (1 + μ * signVal b) * (-1 + 2 * (n : ℝ) / (M_cell : ℝ)) := fun n => by
          unfold bitCellEndpoint; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, signVal] <;> ring
        have hD'_eq : decD' μ r χ = (signVal χ * uVal r - signVal b + μ) / (1 + μ * signVal b) := by
          dsimp only [decD']; rw [hy]; simp only [hden_pos.ne', ↓reduceIte]
        rw [hD'_eq, le_div_iff₀ hden_pos, div_le_iff₀ hden_pos]
        rw [hep_lin] at hlo hhi
        have hc1 : (c.val : ℝ) + 1 ≤ (M_cell : ℝ) := by exact_mod_cast c.isLt
        have hfrac0 : 0 ≤ 2 * (c.val : ℝ) / (M_cell : ℝ) := by positivity
        have hfrac2 : 2 * ((c.val + 1 : ℕ) : ℝ) / (M_cell : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hMpos]; push_cast; linarith
        constructor <;> nlinarith
      hround_err := fun μ hμ r χ => by
        obtain ⟨b, c, hlo, hhi⟩ := hz_strict_mem μ hμ r χ
        have hMpos : (0 : ℝ) < (M_cell : ℝ) := Nat.cast_pos.mpr hM
        have ⟨hy, hc⟩ := (hdec_iff μ hμ r χ b c).mpr ⟨hlo, hhi⟩
        have hdiff : bitCellEndpoint M_cell μ b (c.val + 1) - bitCellEndpoint M_cell μ b c.val =
            (1 + signVal b * μ) * (2 / (M_cell : ℝ)) := by
          unfold bitCellEndpoint; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, signVal] <;>
            push_cast <;> ring
        have hden_pos : 0 < 1 + μ * signVal b := by
          nlinarith [show (0 : ℝ) < 2 / (M_cell : ℝ) by positivity, mul_comm (signVal b) μ]
        have hep_lin : ∀ n : ℕ, bitCellEndpoint M_cell μ b n =
            signVal b - μ + (1 + μ * signVal b) * (-1 + 2 * (n : ℝ) / (M_cell : ℝ)) := fun n => by
          unfold bitCellEndpoint; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, signVal] <;> ring
        have hD'_eq : decD' μ r χ = (signVal χ * uVal r - signVal b + μ) / (1 + μ * signVal b) := by
          dsimp only [decD']; rw [hy]; simp only [hden_pos.ne', ↓reduceIte]
        have hlo' : -1 + 2 * (c.val : ℝ) / (M_cell : ℝ) < decD' μ r χ := by
          rw [hD'_eq, lt_div_iff₀ hden_pos]; rw [hep_lin] at hlo; linarith
        have hhi' : decD' μ r χ < -1 + 2 * ((c.val : ℝ) + 1) / (M_cell : ℝ) := by
          rw [hD'_eq, div_lt_iff₀ hden_pos]; rw [hep_lin] at hhi; push_cast at hhi; linarith
        rw [hc]; unfold cellMidpoint; rw [abs_le]
        have hmid_lo : (-1 + (2 * (c.val : ℝ) + 1) / (M_cell : ℝ)) - 1 / (M_cell : ℝ) =
            -1 + 2 * (c.val : ℝ) / (M_cell : ℝ) := by field_simp [hMpos.ne']; ring
        have hmid_hi : (-1 + (2 * (c.val : ℝ) + 1) / (M_cell : ℝ)) + 1 / (M_cell : ℝ) =
            -1 + 2 * ((c.val : ℝ) + 1) / (M_cell : ℝ) := by field_simp [hMpos.ne']; ring
        constructor <;> linarith
      hlaw := fun μ hμ b c => by
        have hMpos : (0 : ℝ) < (M_cell : ℝ) := Nat.cast_pos.mpr hM
        have hmem_ep : ∀ j ≤ M_cell, ∃ m ≤ 2 * R, sGrid m = bitCellEndpoint M_cell μ b j := fun j hj => by
          refine hsGrid_mem_abs _ ((Finset.mem_sort (· ≤ ·)).mpr
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_biUnion.mpr ⟨μ, hμ, ?_⟩))))
          cases b
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
        obtain ⟨kL, hkL_le, hkL⟩ := hmem_ep c.val (Nat.le_of_lt c.isLt)
        obtain ⟨kR, hkR_le, hkR⟩ := hmem_ep (c.val + 1) c.isLt
        have hkLR : kL ≤ kR := by
          rw [← hsGrid_le_iff hkL_le hkR_le, hkL, hkR]
          have hdiff : bitCellEndpoint M_cell μ b (c.val + 1) - bitCellEndpoint M_cell μ b c.val =
              (1 + signVal b * μ) * (2 / (M_cell : ℝ)) := by
            unfold bitCellEndpoint; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, signVal] <;>
              push_cast <;> ring
          have h1pm : 0 ≤ 1 + signVal b * μ := by
            cases b <;> simp only [signVal, Bool.false_eq_true, ↓reduceIte] <;> linarith [(hS μ hμ).1, (hS μ hμ).2]
          nlinarith [show (0 : ℝ) < 2 / (M_cell : ℝ) by positivity]
        have hreidx : ∑ r : Fin R, ∑ χ : Bool,
              (if decY μ r χ = b ∧ decC μ r χ = c then (wDist r : ℝ) * (1 / 2 : ℝ) else 0) =
            ∑ k ∈ Finset.Ico kL kR, (sGrid (k + 1) - sGrid k) / 4 := by
          rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eGrid.symm]
          have hterm : ∀ k : Fin (2 * R),
              (if decY μ (eGrid.symm k).1 (eGrid.symm k).2 = b ∧
                  decC μ (eGrid.symm k).1 (eGrid.symm k).2 = c then
                (wDist (eGrid.symm k).1 : ℝ) * (1 / 2 : ℝ) else 0) =
              if kL ≤ k.val ∧ k.val < kR then (sGrid (k.val + 1) - sGrid k.val) / 4 else 0 := by
            intro k
            have hiff : (decY μ (eGrid.symm k).1 (eGrid.symm k).2 = b ∧
                decC μ (eGrid.symm k).1 (eGrid.symm k).2 = c) ↔ (kL ≤ k.val ∧ k.val < kR) := by
              rw [hdec_iff μ hμ, heGrid_mid, eGrid.apply_symm_apply, ← hkL, ← hkR]
              have hstep := hsGrid_lt (Nat.lt_succ_self k.val) (by omega)
              constructor
              · intro ⟨h1, h2⟩
                constructor
                · by_contra hgt; push Not at hgt
                  have := (hsGrid_le_iff (by omega) hkL_le).mpr hgt; linarith
                · by_contra hge; push Not at hge
                  have := (hsGrid_le_iff hkR_le (by omega)).mpr hge; linarith
              · intro ⟨h1, h2⟩
                have hlo := (hsGrid_le_iff hkL_le (by omega)).mpr h1
                have hhi := (hsGrid_le_iff (by omega) hkR_le).mpr h2
                constructor <;> linarith
            by_cases hcnd : decY μ (eGrid.symm k).1 (eGrid.symm k).2 = b ∧
                decC μ (eGrid.symm k).1 (eGrid.symm k).2 = c
            · have hknd := hiff.mp hcnd
              simp only [eq_true hcnd, eq_true hknd, ↓reduceIte]
              rw [heGrid_width, eGrid.apply_symm_apply]
            · have hknd : ¬ (kL ≤ k.val ∧ k.val < kR) := fun h => hcnd (hiff.mpr h)
              simp only [eq_false hcnd, eq_false hknd, ↓reduceIte]
          simp_rw [hterm]
          rw [Fin.sum_univ_eq_sum_range (fun k => if kL ≤ k ∧ k < kR then (sGrid (k + 1) - sGrid k) / 4 else 0) (2 * R)]
          rw [← Finset.sum_filter]; congr 1; ext k
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hreidx, ← Finset.sum_div, sum_Ico_sub_telescope sGrid hkLR, hkR, hkL]
        have hdiff : bitCellEndpoint M_cell μ b (c.val + 1) - bitCellEndpoint M_cell μ b c.val =
            (1 + signVal b * μ) * (2 / (M_cell : ℝ)) := by
          unfold bitCellEndpoint; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, signVal] <;>
            push_cast <;> ring
        rw [hdiff]; ring
      hD'_cond_cell := fun μ hμ b c => by
        have hMpos : (0 : ℝ) < (M_cell : ℝ) := Nat.cast_pos.mpr hM
        by_cases hden0 : 1 + μ * signVal b = 0
        · have hzero_rhs : (1 + signVal b * μ) / 2 * (1 / (M_cell : ℝ)) * cellMidpoint M_cell c = 0 := by
            have : 1 + signVal b * μ = 0 := by linarith
            rw [this]; ring
          rw [hzero_rhs]
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun χ _ => ?_
          split_ifs with hcond
          · exfalso
            have ⟨hlo, hhi⟩ := (hdec_iff μ hμ r χ b c).mp hcond
            have hdiff : bitCellEndpoint M_cell μ b (c.val + 1) - bitCellEndpoint M_cell μ b c.val =
                (1 + signVal b * μ) * (2 / (M_cell : ℝ)) := by
              unfold bitCellEndpoint; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, signVal] <;>
                push_cast <;> ring
            have : 1 + signVal b * μ = 0 := by linarith
            rw [this, zero_mul] at hdiff; linarith
          · rfl
        · have hmem_ep : ∀ j ≤ M_cell, ∃ m ≤ 2 * R, sGrid m = bitCellEndpoint M_cell μ b j := fun j hj => by
            refine hsGrid_mem_abs _ ((Finset.mem_sort (· ≤ ·)).mpr
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_biUnion.mpr ⟨μ, hμ, ?_⟩))))
            cases b
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
            · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
          obtain ⟨kL, hkL_le, hkL⟩ := hmem_ep c.val (Nat.le_of_lt c.isLt)
          obtain ⟨kR, hkR_le, hkR⟩ := hmem_ep (c.val + 1) c.isLt
          have hkLR : kL ≤ kR := by
            rw [← hsGrid_le_iff hkL_le hkR_le, hkL, hkR]
            have hdiff : bitCellEndpoint M_cell μ b (c.val + 1) - bitCellEndpoint M_cell μ b c.val =
                (1 + signVal b * μ) * (2 / (M_cell : ℝ)) := by
              unfold bitCellEndpoint; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, signVal] <;>
                push_cast <;> ring
            have h1pm : 0 ≤ 1 + signVal b * μ := by
              cases b <;> simp only [signVal, Bool.false_eq_true, ↓reduceIte] <;> linarith [(hS μ hμ).1, (hS μ hμ).2]
            nlinarith [show (0 : ℝ) < 2 / (M_cell : ℝ) by positivity]
          have hreidx : ∑ r : Fin R, ∑ χ : Bool,
                (if decY μ r χ = b ∧ decC μ r χ = c then (wDist r : ℝ) * (1 / 2 : ℝ) * decD' μ r χ else 0) =
              (1 / (1 + μ * signVal b)) *
                (∑ k ∈ Finset.Ico kL kR, ((sGrid (k + 1)) ^ 2 - (sGrid k) ^ 2) / 8 +
                 (μ - signVal b) * ∑ k ∈ Finset.Ico kL kR, (sGrid (k + 1) - sGrid k) / 4) := by
            rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eGrid.symm]
            have hterm : ∀ k : Fin (2 * R),
                (if decY μ (eGrid.symm k).1 (eGrid.symm k).2 = b ∧
                    decC μ (eGrid.symm k).1 (eGrid.symm k).2 = c then
                  (wDist (eGrid.symm k).1 : ℝ) * (1 / 2 : ℝ) * decD' μ (eGrid.symm k).1 (eGrid.symm k).2 else 0) =
                if kL ≤ k.val ∧ k.val < kR then
                  (1 / (1 + μ * signVal b)) *
                    (((sGrid (k.val + 1)) ^ 2 - (sGrid k.val) ^ 2) / 8 +
                     (μ - signVal b) * ((sGrid (k.val + 1) - sGrid k.val) / 4))
                else 0 := by
              intro k
              have hiff : (decY μ (eGrid.symm k).1 (eGrid.symm k).2 = b ∧
                  decC μ (eGrid.symm k).1 (eGrid.symm k).2 = c) ↔ (kL ≤ k.val ∧ k.val < kR) := by
                rw [hdec_iff μ hμ, heGrid_mid, eGrid.apply_symm_apply, ← hkL, ← hkR]
                have hstep := hsGrid_lt (Nat.lt_succ_self k.val) (by omega)
                constructor
                · intro ⟨h1, h2⟩
                  constructor
                  · by_contra hgt; push Not at hgt
                    have := (hsGrid_le_iff (by omega) hkL_le).mpr hgt; linarith
                  · by_contra hge; push Not at hge
                    have := (hsGrid_le_iff hkR_le (by omega)).mpr hge; linarith
                · intro ⟨h1, h2⟩
                  have hlo := (hsGrid_le_iff hkL_le (by omega)).mpr h1
                  have hhi := (hsGrid_le_iff (by omega) hkR_le).mpr h2
                  constructor <;> linarith
              by_cases hcnd : decY μ (eGrid.symm k).1 (eGrid.symm k).2 = b ∧
                  decC μ (eGrid.symm k).1 (eGrid.symm k).2 = c
              · have hknd := hiff.mp hcnd
                simp only [eq_true hcnd, eq_true hknd, ↓reduceIte]
                have hD' : decD' μ (eGrid.symm k).1 (eGrid.symm k).2 =
                    ((sGrid k.val + sGrid (k.val + 1)) / 2 - signVal b + μ) / (1 + μ * signVal b) := by
                  dsimp only [decD']; rw [hcnd.1]; simp only [hden0, ↓reduceIte]
                  rw [heGrid_mid, eGrid.apply_symm_apply]
                rw [heGrid_width, eGrid.apply_symm_apply, hD']
                field_simp [hden0]; ring
              · have hknd : ¬ (kL ≤ k.val ∧ k.val < kR) := fun h => hcnd (hiff.mpr h)
                simp [hcnd, hknd]
            simp_rw [hterm]
            rw [Fin.sum_univ_eq_sum_range (fun k => if kL ≤ k ∧ k < kR then
              (1 / (1 + μ * signVal b)) *
                (((sGrid (k + 1)) ^ 2 - (sGrid k) ^ 2) / 8 +
                 (μ - signVal b) * ((sGrid (k + 1) - sGrid k) / 4)) else 0) (2 * R)]
            rw [← Finset.sum_filter]
            have hset : (Finset.range (2 * R)).filter (fun k => kL ≤ k ∧ k < kR) = Finset.Ico kL kR := by
              ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
            rw [hset, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hreidx, ← Finset.sum_div, ← Finset.sum_div,
            sum_Ico_sub_telescope (fun k => (sGrid k) ^ 2) hkLR,
            sum_Ico_sub_telescope sGrid hkLR, hkR, hkL]
          have hL_lin : bitCellEndpoint M_cell μ b c.val =
              signVal b - μ + (1 + μ * signVal b) * (-1 + 2 * (c.val : ℝ) / (M_cell : ℝ)) := by
            unfold bitCellEndpoint; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, signVal] <;> ring
          have hR_lin : bitCellEndpoint M_cell μ b (c.val + 1) =
              signVal b - μ + (1 + μ * signVal b) * (-1 + 2 * ((c.val : ℝ) + 1) / (M_cell : ℝ)) := by
            unfold bitCellEndpoint; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, signVal] <;>
              push_cast <;> ring
          rw [hL_lin, hR_lin]; unfold cellMidpoint
          have hcomm : signVal b * μ = μ * signVal b := mul_comm _ _
          rw [hcomm]; field_simp [hden0, hMpos.ne']; ring }

/-- Marginal `E[d' | y = b] = 0` from `hD'_cond_cell` and `cellMidpoint_avg_zero`. -/
lemma BitCouplingData.hD'_cond_sign {M_cell : ℕ} (hM : 0 < M_cell) {S_μ : Finset ℝ}
    (bc : BitCouplingData M_cell S_μ) {μ : ℝ} (hμ : μ ∈ S_μ) (b : Bool) :
    ∑ r : Fin bc.R, ∑ χ : Bool,
      (if bc.decY μ r χ = b then (bc.w r : ℝ) * (1 / 2 : ℝ) * bc.decD' μ r χ else 0) = 0 := by
  have hpart : ∀ r χ,
      (if bc.decY μ r χ = b then (bc.w r : ℝ) * (1 / 2 : ℝ) * bc.decD' μ r χ else 0) =
      ∑ c : Fin M_cell, if bc.decY μ r χ = b ∧ bc.decC μ r χ = c then
        (bc.w r : ℝ) * (1 / 2 : ℝ) * bc.decD' μ r χ else 0 := fun r χ => by
    by_cases hy : bc.decY μ r χ = b
    · rw [Finset.sum_eq_single (bc.decC μ r χ)]
      · simp [hy]
      · intro c _ hc; simp [hc.symm]
      · simp
    · simp [hy]
  simp_rw [hpart]
  have hswap : ∑ r : Fin bc.R, ∑ χ : Bool, ∑ c : Fin M_cell,
        (if bc.decY μ r χ = b ∧ bc.decC μ r χ = c then (bc.w r : ℝ) * (1 / 2 : ℝ) * bc.decD' μ r χ else 0) =
      ∑ c : Fin M_cell, ∑ r : Fin bc.R, ∑ χ : Bool,
        (if bc.decY μ r χ = b ∧ bc.decC μ r χ = c then (bc.w r : ℝ) * (1 / 2 : ℝ) * bc.decD' μ r χ else 0) := by
    conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hswap]
  simp_rw [bc.hD'_cond_cell μ hμ b, ← Finset.mul_sum]
  have hzero := cellMidpoint_avg_zero hM
  calc ((1 + signVal b * μ) / 2) * (1 / (M_cell : ℝ)) * ∑ c : Fin M_cell, cellMidpoint M_cell c
      = ((1 + signVal b * μ) / 2) * ((1 / (M_cell : ℝ)) * ∑ c : Fin M_cell, cellMidpoint M_cell c) := by ring
    _ = 0 := by rw [hzero, mul_zero]

/-! ### Chronological Adaptive Sign-and-Cell Process (`AdaptiveSignProcess`) -/

/-- Outcome type of single sign-and-cell step `a` (`Bool` sign + uniform cell in `Fin (M_cell a)`). -/
abbrev BitCellOut (M_cell : ℕ → ℕ) (a : ℕ) : Type := Bool × Fin (M_cell a)

/-- One-step Bernoulli × uniform-cell transition kernel at mean `μ ∈ [-1, 1]`. -/
def bitCellKernel (M_cell : ℕ) (hM : 0 < M_cell) (μ : ℝ) (hμ0 : -1 ≤ μ) (hμ1 : μ ≤ 1) :
    ProbDistribution (Bool × Fin M_cell) :=
  ProbDistribution.mk'
    (fun bc => ((1 + signVal bc.1 * μ) / 2) * (1 / (M_cell : ℝ)))
    (fun bc => mul_nonneg (by cases bc.1 <;> simp [signVal] <;> linarith) (by positivity))
    (by
      rw [Fintype.sum_prod_type]
      have hMpos : (0 : ℝ) < (M_cell : ℝ) := Nat.cast_pos.mpr hM
      have hinner : ∀ b : Bool, ∑ _c : Fin M_cell, ((1 + signVal b * μ) / 2) * (1 / (M_cell : ℝ)) =
          (1 + signVal b * μ) / 2 := fun b => by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hMpos.ne']
      simp_rw [hinner]
      simp only [Fintype.sum_bool, signVal, Bool.false_eq_true, ↓reduceIte]; ring)

/-- Exact coupled representation of a length-`K` adaptive sign-and-cell process on
    `pub × uniformSigns K`, with zero approximation error, exact causality, and exact
    martingale/offset orthogonality! -/
structure AdaptiveSignCoupling (K : ℕ) (M_cell : ℕ → ℕ)
    (hM : ∀ a, 0 < M_cell a)
    (μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ)
    (hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1) where
  Ω_pub : Type
  instFin : Fintype Ω_pub
  pub : @ProbDistribution Ω_pub instFin
  uBit : Ω_pub → Fin K → ℝ
  huBit_bounds : ∀ ω a, 0 ≤ uBit ω a ∧ uBit ω a ≤ 2
  decodeHist : ∀ n, n ≤ K → Ω_pub → SignVec K → DepPrefix (BitCellOut M_cell) n
  decodeD' : Fin K → Ω_pub → SignVec K → ℝ
  hdecode_succ : ∀ (n : ℕ) (hn : n < K) (ω : Ω_pub) (sv : SignVec K),
    (decodeHist (n + 1) hn ω sv).1 = decodeHist n (Nat.le_of_lt hn) ω sv
  hdecode_causal : ∀ (n : ℕ) (hn : n ≤ K) (ω : Ω_pub) (a : Fin K), n ≤ a.val → ∀ (sv : SignVec K),
    decodeHist n hn ω (flipSign a sv) = decodeHist n hn ω sv
  hdecode_Z : ∀ (a : Fin K) (ω : Ω_pub) (sv : SignVec K),
    let h_pre := decodeHist a.val (Nat.le_of_lt a.isLt) ω sv
    let y_a := signVal (decodeHist (a.val + 1) a.isLt ω sv).2.1
    couplingZ (μ_fun a.val h_pre) y_a (decodeD' a ω sv) = signCoord a sv * uBit ω a
  hdecode_D'_bounds : ∀ (a : Fin K) (ω : Ω_pub) (sv : SignVec K),
    -1 ≤ decodeD' a ω sv ∧ decodeD' a ω sv ≤ 1
  hdecode_round_err : ∀ (a : Fin K) (ω : Ω_pub) (sv : SignVec K),
    |cellMidpoint (M_cell a.val) (decodeHist (a.val + 1) a.isLt ω sv).2.2 - decodeD' a ω sv| ≤
      1 / (M_cell a.val : ℝ)
  hdecode_law : ∀ (n : ℕ) (hn : n ≤ K) (F : DepPrefix (BitCellOut M_cell) n → ℝ),
    letI := instFin
    probExpect (probBind pub (fun _ => uniformSigns K)) (fun p => F (decodeHist n hn p.1 p.2)) =
      probExpect (depPathLaw (fun a h => bitCellKernel (M_cell a) (hM a) (μ_fun a h) (hμ a h).1 (hμ a h).2) n) F
  -- Exact conditional zero-mean of `D'` given everything strictly before `a` AND `y_a`
  hD'_orth_past : ∀ (a : Fin K) (G : Ω_pub → SignVec K → ℝ),
    (∀ ω sv ω' sv',
      (∀ b : Fin K, b.val < a.val → uBit ω b = uBit ω' b ∧ sv b = sv' b ∧ decodeD' b ω sv = decodeD' b ω' sv') →
      decodeHist a.val (Nat.le_of_lt a.isLt) ω sv = decodeHist a.val (Nat.le_of_lt a.isLt) ω' sv' →
      (decodeHist (a.val + 1) a.isLt ω sv).2.1 = (decodeHist (a.val + 1) a.isLt ω' sv').2.1 →
      G ω sv = G ω' sv') →
    letI := instFin
    probExpect (probBind pub (fun _ => uniformSigns K)) (fun p => G p.1 p.2 * decodeD' a p.1 p.2) = 0
  -- Exact conditional zero-mean of `cellMidpoint c_a - D'_a` given everything up to `(y_a, c_a)`
  hround_orth_past : ∀ (a : Fin K) (G : Ω_pub → SignVec K → ℝ),
    (∀ ω sv ω' sv',
      (∀ b : Fin K, b.val < a.val → uBit ω b = uBit ω' b ∧ sv b = sv' b) →
      decodeHist (a.val + 1) a.isLt ω sv = decodeHist (a.val + 1) a.isLt ω' sv' →
      G ω sv = G ω' sv') →
    letI := instFin
    probExpect (probBind pub (fun _ => uniformSigns K)) (fun p =>
      G p.1 p.2 * (cellMidpoint (M_cell a.val) (decodeHist (a.val + 1) a.isLt p.1 p.2).2.2 -
        decodeD' a p.1 p.2)) = 0
  -- Exact one-step conditional expectation of `F(decodeHist (n + 1))` given everything before `n`
  hstep_cond_expect : ∀ (n : ℕ) (hn : n < K) (G : Ω_pub → SignVec K → ℝ)
      (F : DepPrefix (BitCellOut M_cell) (n + 1) → ℝ),
    (∀ ω sv ω' sv',
      (∀ b : Fin K, b.val < n → uBit ω b = uBit ω' b ∧ sv b = sv' b) →
      decodeHist n (Nat.le_of_lt hn) ω sv = decodeHist n (Nat.le_of_lt hn) ω' sv' →
      G ω sv = G ω' sv') →
    letI := instFin
    probExpect (probBind pub (fun _ => uniformSigns K)) (fun p => G p.1 p.2 * F (decodeHist (n + 1) hn p.1 p.2)) =
    probExpect (probBind pub (fun _ => uniformSigns K)) (fun p =>
      G p.1 p.2 * probExpect (bitCellKernel (M_cell n) (hM n) (μ_fun n (decodeHist n (Nat.le_of_lt hn) p.1 p.2))
        (hμ n _).1 (hμ n _).2) (fun yc => F (decodeHist n (Nat.le_of_lt hn) p.1 p.2, yc)))

/-- Build `AdaptiveSignCoupling` for ANY finite length-`K` adaptive sign-and-cell process by
    taking the product of `buildBitCoupling` over `a : Fin K`! -/
def buildAdaptiveSignCoupling (K : ℕ) (M_cell : ℕ → ℕ)
    (hM : ∀ a, 0 < M_cell a)
    (μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ)
    (hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1) :
    AdaptiveSignCoupling K M_cell hM μ_fun hμ := by
  classical
  let S_μ : Fin K → Finset ℝ := fun a => Finset.univ.image (μ_fun a.val)
  have hS_μ : ∀ (a : Fin K) (μ : ℝ), μ ∈ S_μ a → -1 ≤ μ ∧ μ ≤ 1 := by
    intro a μ hmem
    rcases Finset.mem_image.mp hmem with ⟨h, _, rfl⟩
    exact hμ a.val h
  let bc : ∀ a : Fin K, BitCouplingData (M_cell a.val) (S_μ a) :=
    fun a => buildBitCoupling (hM a.val) (S_μ a) (hS_μ a)
  let Ω_pub : Type := ∀ a : Fin K, Fin (bc a).R
  let pub : ProbDistribution Ω_pub := probProdPi (fun a => (bc a).w)
  let decH : ∀ n, n ≤ K → Ω_pub → SignVec K → DepPrefix (BitCellOut M_cell) n :=
    fun n => Nat.rec (motive := fun m => m ≤ K → Ω_pub → SignVec K → DepPrefix (BitCellOut M_cell) m)
      (fun _ _ _ => ())
      (fun m ih hm ω sv =>
        let pre := ih (Nat.le_of_lt hm) ω sv
        let a : Fin K := ⟨m, hm⟩
        let μ := μ_fun m pre
        (pre, ((bc a).decY μ (ω a) (sv a), (bc a).decC μ (ω a) (sv a))))
      n
  let decD' : ∀ a : Fin K, Ω_pub → SignVec K → ℝ := fun a ω sv =>
    (bc a).decD' (μ_fun a.val (decH a.val (Nat.le_of_lt a.isLt) ω sv)) (ω a) (sv a)
  -- Key coordinate-splitting helper: peel off coordinate `a` from `pub × uniformSigns K`!
  have hpeel : ∀ (a : Fin K) (F : Ω_pub → SignVec K → ℝ),
      probExpect (probBind pub (fun _ => uniformSigns K)) (fun p => F p.1 p.2) =
      ∑ ω0 : (∀ b : {b : Fin K // b ≠ a}, Fin (bc b.1).R),
        (∏ b : {b : Fin K // b ≠ a}, ((bc b.1).w (ω0 b) : ℝ)) *
      ∑ sv0 : ({b : Fin K // b ≠ a} → Bool),
        ((2 ^ (K - 1) : ℝ)⁻¹) *
      ∑ r : Fin (bc a).R, ∑ χ : Bool,
        ((bc a).w r : ℝ) * (1 / 2 : ℝ) *
          F (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
            (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) := by
    intro a F
    let Rest := {b : Fin K // b ≠ a}
    let eΩ : (Fin (bc a).R × (∀ b : Rest, Fin (bc b.1).R)) ≃ Ω_pub :=
      { toFun := fun q b => if hb : b = a then hb ▸ q.1 else q.2 ⟨b, hb⟩
        invFun := fun ω => (ω a, fun b => ω b.1)
        left_inv := fun ⟨r, ω0⟩ => Prod.ext (by simp) (funext fun ⟨b, hb⟩ => by simp [hb])
        right_inv := fun ω => funext fun b => by
          by_cases hb : b = a
          · subst hb; simp
          · simp [hb] }
    let eS : (Bool × (Rest → Bool)) ≃ SignVec K :=
      { toFun := fun q b => if hb : b = a then q.1 else q.2 ⟨b, hb⟩
        invFun := fun sv => (sv a, fun b => sv b.1)
        left_inv := fun ⟨χ, sv0⟩ => Prod.ext (by simp) (funext fun ⟨b, hb⟩ => by simp [hb])
        right_inv := fun sv => funext fun b => by by_cases hb : b = a <;> simp [hb] }
    have hpub_eq : ∀ (r : Fin (bc a).R) (ω0 : ∀ b : Rest, Fin (bc b.1).R),
        (pub (eΩ (r, ω0)) : ℝ) =
          ((bc a).w r : ℝ) * ∏ b : Rest, ((bc b.1).w (ω0 b) : ℝ) := by
      intro r ω0
      change ∏ b : Fin K, ((bc b).w (eΩ (r, ω0) b) : ℝ) = _
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      congr 1
      · simp [eΩ]
      · refine Finset.prod_bij (fun (b : Fin K) hb => (⟨b, (Finset.mem_erase.mp hb).1⟩ : Rest))
          (fun _ _ => Finset.mem_univ _)
          (fun b₁ _ b₂ _ h => congrArg Subtype.val h)
          (fun ⟨b, hb⟩ _ => ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩, rfl⟩)
          (fun b hb => by have hne : b ≠ a := (Finset.mem_erase.mp hb).1; simp [eΩ, hne])
    have hK_ge1 : 1 ≤ K := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 a)
    have h2K : (2 ^ K : ℝ)⁻¹ = (2 ^ (K - 1) : ℝ)⁻¹ * (1 / 2 : ℝ) := by
      have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - 1) * 2 := by
        conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
      rw [hpow, mul_inv]; ring
    rw [probExpect_bind]
    unfold probExpect
    rw [← Equiv.sum_comp eΩ, Fintype.sum_prod_type]
    simp_rw [hpub_eq]
    have hinner : ∀ (r : Fin (bc a).R) (ω0 : ∀ b : Rest, Fin (bc b.1).R),
        ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * F (eΩ (r, ω0)) sv =
        ∑ sv0 : Rest → Bool, ((2 ^ (K - 1) : ℝ)⁻¹) *
          ∑ χ : Bool, (1 / 2 : ℝ) * F (eΩ (r, ω0)) (eS (χ, sv0)) := by
      intro r ω0
      rw [← Equiv.sum_comp eS, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun sv0 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun χ _ => ?_
      have hu : (uniformSigns K (eS (χ, sv0)) : ℝ) = (2 ^ K : ℝ)⁻¹ := rfl
      rw [hu, h2K]; ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω0 _ => ?_
    calc ∑ r : Fin (bc a).R,
          (((bc a).w r : ℝ) * ∏ b : Rest, ((bc b.1).w (ω0 b) : ℝ)) *
            ∑ sv0 : Rest → Bool, ((2 ^ (K - 1) : ℝ)⁻¹) *
              ∑ χ : Bool, (1 / 2 : ℝ) * F (eΩ (r, ω0)) (eS (χ, sv0))
        = ∑ r : Fin (bc a).R, ∑ sv0 : Rest → Bool,
            (((bc a).w r : ℝ) * ∏ b : Rest, ((bc b.1).w (ω0 b) : ℝ)) *
              (((2 ^ (K - 1) : ℝ)⁻¹) * ∑ χ : Bool, (1 / 2 : ℝ) * F (eΩ (r, ω0)) (eS (χ, sv0))) :=
          Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
      _ = ∑ sv0 : Rest → Bool, ∑ r : Fin (bc a).R,
            (((bc a).w r : ℝ) * ∏ b : Rest, ((bc b.1).w (ω0 b) : ℝ)) *
              (((2 ^ (K - 1) : ℝ)⁻¹) * ∑ χ : Bool, (1 / 2 : ℝ) * F (eΩ (r, ω0)) (eS (χ, sv0))) :=
          Finset.sum_comm
      _ = (∏ b : Rest, ((bc b.1).w (ω0 b) : ℝ)) *
            ∑ sv0 : Rest → Bool, ((2 ^ (K - 1) : ℝ)⁻¹) *
              ∑ r : Fin (bc a).R, ∑ χ : Bool,
                ((bc a).w r : ℝ) * (1 / 2 : ℝ) * F (eΩ (r, ω0)) (eS (χ, sv0)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun sv0 _ => ?_
          rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun χ _ => by ring
  have hdecH_succ : ∀ (m : ℕ) (hm : m < K) (ω : Ω_pub) (sv : SignVec K),
      decH (m + 1) hm ω sv =
        (decH m (Nat.le_of_lt hm) ω sv,
          ((bc ⟨m, hm⟩).decY (μ_fun m (decH m (Nat.le_of_lt hm) ω sv)) (ω ⟨m, hm⟩) (sv ⟨m, hm⟩),
           (bc ⟨m, hm⟩).decC (μ_fun m (decH m (Nat.le_of_lt hm) ω sv)) (ω ⟨m, hm⟩) (sv ⟨m, hm⟩))) :=
    fun _ _ _ _ => rfl
  -- Causal independence of `decH n` from coordinates `≥ n`
  have hdecH_dep : ∀ (n : ℕ) (hn : n ≤ K) (ω ω' : Ω_pub) (sv sv' : SignVec K),
      (∀ b : Fin K, b.val < n → ω b = ω' b ∧ sv b = sv' b) →
      decH n hn ω sv = decH n hn ω' sv' := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _; rfl
    | succ n ih =>
      intro hn ω ω' sv sv' hagree
      have hpre := ih (Nat.le_of_lt hn) ω ω' sv sv' fun b hb => hagree b (by omega)
      have hcur := hagree ⟨n, hn⟩ (Nat.lt_succ_self n)
      rw [hdecH_succ, hdecH_succ]
      exact Prod.ext hpre (Prod.ext (by rw [hpre, hcur.1, hcur.2]) (by rw [hpre, hcur.1, hcur.2]))
  -- Exact law induction
  have hlaw : ∀ (n : ℕ) (hn : n ≤ K) (F : DepPrefix (BitCellOut M_cell) n → ℝ),
      probExpect (probBind pub (fun _ => uniformSigns K)) (fun p => F (decH n hn p.1 p.2)) =
        probExpect (depPathLaw (fun a h => bitCellKernel (M_cell a) (hM a) (μ_fun a h) (hμ a h).1 (hμ a h).2) n) F := by
    intro n
    induction n with
    | zero =>
      intro _ F
      have h1 : (fun p : Ω_pub × SignVec K => F (decH 0 (Nat.zero_le K) p.1 p.2)) = fun _ => F () := rfl
      rw [h1, probExpect_const]
      have hF : ∀ x : Unit, F x = F () := fun () => rfl
      change F () = probExpect (ProbDistribution.constant ()) (fun x : Unit => F x)
      simp_rw [hF]
      rw [probExpect_const]
    | succ n ih =>
      intro hn F
      let a : Fin K := ⟨n, hn⟩
      rw [hpeel a (fun ω sv => F (decH (n + 1) hn ω sv))]
      have hstep_inner : ∀ (ω0 : ∀ b : {b : Fin K // b ≠ a}, Fin (bc b.1).R)
          (sv0 : {b : Fin K // b ≠ a} → Bool),
          let ω_any : Ω_pub := fun b => if hb : b = a then hb ▸ ⟨0, (bc a).hR⟩ else ω0 ⟨b, hb⟩
          let sv_any : SignVec K := fun b => if hb : b = a then false else sv0 ⟨b, hb⟩
          let pre := decH n (Nat.le_of_lt hn) ω_any sv_any
          ∑ r : Fin (bc a).R, ∑ χ : Bool,
              ((bc a).w r : ℝ) * (1 / 2 : ℝ) *
                F (decH (n + 1) hn
                  (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                  (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩)) =
          probExpect (bitCellKernel (M_cell n) (hM n) (μ_fun n pre) (hμ n pre).1 (hμ n pre).2)
            (fun y_c => F (pre, y_c)) := by
        intro ω0 sv0 ω_any sv_any pre
        have hpre_eq : ∀ r χ,
            decH n (Nat.le_of_lt hn)
              (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
              (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) = pre := fun r χ =>
          hdecH_dep n (Nat.le_of_lt hn) _ _ _ _ fun b hb => by
            have hne : b ≠ a := fun h => by have := congrArg Fin.val h; dsimp [a] at this; omega
            simp [hne, ω_any, sv_any]
        have hdecn : ∀ r χ,
            decH (n + 1) hn
              (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
              (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) =
            (pre, ((bc a).decY (μ_fun n pre) r χ, (bc a).decC (μ_fun n pre) r χ)) := fun r χ => by
          rw [hdecH_succ]
          exact Prod.ext (hpre_eq r χ) (Prod.ext (by rw [hpre_eq r χ]; simp [a]) (by rw [hpre_eq r χ]; simp [a]))
        simp_rw [hdecn]
        have hpart : ∀ r χ,
            ((bc a).w r : ℝ) * (1 / 2 : ℝ) *
              F (pre, ((bc a).decY (μ_fun n pre) r χ, (bc a).decC (μ_fun n pre) r χ)) =
            ∑ y_c : Bool × Fin (M_cell n),
              (if (bc a).decY (μ_fun n pre) r χ = y_c.1 ∧ (bc a).decC (μ_fun n pre) r χ = y_c.2 then
                ((bc a).w r : ℝ) * (1 / 2 : ℝ) else 0) * F (pre, y_c) := fun r χ => by
          rw [Finset.sum_eq_single ((bc a).decY (μ_fun n pre) r χ, (bc a).decC (μ_fun n pre) r χ)]
          · simp
          · intro y_c _ hne; split_ifs with hc
            · exact absurd (Prod.ext hc.1.symm hc.2.symm) hne
            · rw [zero_mul]
          · simp
        simp_rw [hpart]
        have hswap : ∑ r : Fin (bc a).R, ∑ χ : Bool, ∑ y_c : Bool × Fin (M_cell n),
              (if (bc a).decY (μ_fun n pre) r χ = y_c.1 ∧ (bc a).decC (μ_fun n pre) r χ = y_c.2 then
                ((bc a).w r : ℝ) * (1 / 2 : ℝ) else 0) * F (pre, y_c) =
            ∑ y_c : Bool × Fin (M_cell n),
              (∑ r : Fin (bc a).R, ∑ χ : Bool,
                if (bc a).decY (μ_fun n pre) r χ = y_c.1 ∧ (bc a).decC (μ_fun n pre) r χ = y_c.2 then
                  ((bc a).w r : ℝ) * (1 / 2 : ℝ) else 0) * F (pre, y_c) := by
          conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y_c _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => (Finset.sum_mul _ _ _).symm
        rw [hswap]
        unfold probExpect
        refine Finset.sum_congr rfl fun y_c _ => ?_
        rw [(bc a).hlaw (μ_fun n pre) (Finset.mem_image_of_mem _ (Finset.mem_univ pre)) y_c.1 y_c.2]
        rfl
      simp_rw [hstep_inner]
      let G : DepPrefix (BitCellOut M_cell) n → ℝ := fun pre =>
        probExpect (bitCellKernel (M_cell n) (hM n) (μ_fun n pre) (hμ n pre).1 (hμ n pre).2)
          (fun y_c => F (pre, y_c))
      have hback : probExpect (probBind pub (fun _ => uniformSigns K)) (fun p => G (decH n (Nat.le_of_lt hn) p.1 p.2)) =
          ∑ ω0 : (∀ b : {b : Fin K // b ≠ a}, Fin (bc b.1).R),
            (∏ b : {b : Fin K // b ≠ a}, ((bc b.1).w (ω0 b) : ℝ)) *
          ∑ sv0 : ({b : Fin K // b ≠ a} → Bool),
            ((2 ^ (K - 1) : ℝ)⁻¹) *
            G (decH n (Nat.le_of_lt hn)
              (fun b => if hb : b = a then hb ▸ ⟨0, (bc a).hR⟩ else ω0 ⟨b, hb⟩)
              (fun b => if hb : b = a then false else sv0 ⟨b, hb⟩)) := by
        rw [hpeel a (fun ω sv => G (decH n (Nat.le_of_lt hn) ω sv))]
        refine Finset.sum_congr rfl fun ω0 _ => ?_; congr 1
        refine Finset.sum_congr rfl fun sv0 _ => ?_; congr 1
        have hconst : ∀ r χ,
            decH n (Nat.le_of_lt hn)
              (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
              (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) =
            decH n (Nat.le_of_lt hn)
              (fun b => if hb : b = a then hb ▸ ⟨0, (bc a).hR⟩ else ω0 ⟨b, hb⟩)
              (fun b => if hb : b = a then false else sv0 ⟨b, hb⟩) := fun r χ =>
          hdecH_dep n (Nat.le_of_lt hn) _ _ _ _ fun b hb => by
            have hne : b ≠ a := fun h => by have := congrArg Fin.val h; dsimp [a] at this; omega
            simp [hne]
        simp_rw [hconst, ← Finset.sum_mul, Fintype.sum_bool]
        have hsumw : ∑ r : Fin (bc a).R, ((bc a).w r : ℝ) = 1 := by exact_mod_cast (bc a).w.normalized
        have hhalf : (∑ r : Fin (bc a).R, (((bc a).w r : ℝ) + ((bc a).w r : ℝ))) * (1 / 2 : ℝ) = 1 := by
          rw [Finset.sum_add_distrib, hsumw]; ring
        rw [hhalf, one_mul]
      rw [← hback, ih (Nat.le_of_lt hn) G]
      exact (probExpect_bind (depPathLaw (fun a h => bitCellKernel (M_cell a) (hM a) (μ_fun a h) (hμ a h).1 (hμ a h).2) n)
        (fun h => bitCellKernel (M_cell n) (hM n) (μ_fun n h) (hμ n h).1 (hμ n h).2) F).symm
  -- Now construct the `AdaptiveSignCoupling` record!
  refine
    { Ω_pub := Ω_pub
      instFin := inferInstance
      pub := pub
      uBit := fun ω a => (bc a).u (ω a)
      huBit_bounds := fun ω a => (bc a).hu_bounds (ω a)
      decodeHist := decH
      decodeD' := decD'
      hdecode_succ := fun _ _ _ _ => rfl
      hdecode_causal := fun n hn ω a ha sv =>
        hdecH_dep n hn ω ω (flipSign a sv) sv fun b hb =>
          ⟨rfl, by unfold flipSign; simp [show b ≠ a by intro h; subst h; omega]⟩
      hdecode_Z := fun a ω sv => by
        let pre := decH a.val (Nat.le_of_lt a.isLt) ω sv
        exact (bc a).hcouplingZ (μ_fun a.val pre) (Finset.mem_image_of_mem _ (Finset.mem_univ pre)) (ω a) (sv a)
      hdecode_D'_bounds := fun a ω sv => by
        let pre := decH a.val (Nat.le_of_lt a.isLt) ω sv
        exact (bc a).hD'_bounds (μ_fun a.val pre) (Finset.mem_image_of_mem _ (Finset.mem_univ pre)) (ω a) (sv a)
      hdecode_round_err := fun a ω sv => by
        let pre := decH a.val (Nat.le_of_lt a.isLt) ω sv
        exact (bc a).hround_err (μ_fun a.val pre) (Finset.mem_image_of_mem _ (Finset.mem_univ pre)) (ω a) (sv a)
      hdecode_law := hlaw
      hD'_orth_past := fun a G hG => by
        rw [hpeel a (fun ω sv => G ω sv * decD' a ω sv)]
        refine Finset.sum_eq_zero fun ω0 _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun sv0 _ =>
          mul_eq_zero_of_right _ ?_)
        let ω_base : Ω_pub := fun b => if hb : b = a then hb ▸ ⟨0, (bc a).hR⟩ else ω0 ⟨b, hb⟩
        let sv_base : SignVec K := fun b => if hb : b = a then false else sv0 ⟨b, hb⟩
        let pre := decH a.val (Nat.le_of_lt a.isLt) ω_base sv_base
        have hpre_eq : ∀ r χ,
            decH a.val (Nat.le_of_lt a.isLt)
              (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
              (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) = pre := fun r χ =>
          hdecH_dep a.val (Nat.le_of_lt a.isLt) _ _ _ _ fun b hb => by
            have hne : b ≠ a := fun h => by subst h; omega
            simp [hne, ω_base, sv_base]
        -- Partition by `b_out ∈ {false, true}`: on each fiber `G` is constant!
        have hsplit_b : ∀ r χ,
            ((bc a).w r : ℝ) * (1 / 2 : ℝ) *
              (G (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                 (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) *
               decD' a (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                 (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩)) =
            ∑ b_out : Bool,
              if (bc a).decY (μ_fun a.val pre) r χ = b_out then
                ((bc a).w r : ℝ) * (1 / 2 : ℝ) *
                  (G (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                     (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) *
                   (bc a).decD' (μ_fun a.val pre) r χ)
              else 0 := fun r χ => by
          rw [Finset.sum_eq_single ((bc a).decY (μ_fun a.val pre) r χ)]
          · simp only [↓reduceIte]; congr 2; dsimp only [decD']; rw [hpre_eq r χ]; simp
          · intro b' _ hb'; simp [hb'.symm]
          · simp
        simp_rw [hsplit_b]
        conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun b_out _ => ?_
        by_cases hex : ∃ (r₀ : Fin (bc a).R) (χ₀ : Bool), (bc a).decY (μ_fun a.val pre) r₀ χ₀ = b_out
        · rcases hex with ⟨r₀, χ₀, hr₀⟩
          let gval := G (fun b => if hb : b = a then hb ▸ r₀ else ω0 ⟨b, hb⟩)
                        (fun b => if hb : b = a then χ₀ else sv0 ⟨b, hb⟩)
          have hG_const : ∀ r χ, (bc a).decY (μ_fun a.val pre) r χ = b_out →
              G (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) = gval := fun r χ hy =>
            hG _ _ _ _
              (fun b hb => by
                have hne : b ≠ a := fun h => by subst h; omega
                refine ⟨by simp [hne], by simp [hne], ?_⟩
                dsimp only [decD']
                have hpre_b : decH b.val (Nat.le_of_lt b.isLt)
                    (fun c => if hc : c = a then hc ▸ r else ω0 ⟨c, hc⟩)
                    (fun c => if hc : c = a then χ else sv0 ⟨c, hc⟩) =
                  decH b.val (Nat.le_of_lt b.isLt)
                    (fun c => if hc : c = a then hc ▸ r₀ else ω0 ⟨c, hc⟩)
                    (fun c => if hc : c = a then χ₀ else sv0 ⟨c, hc⟩) :=
                  hdecH_dep b.val (Nat.le_of_lt b.isLt) _ _ _ _ fun c hc => by
                    have hca : c ≠ a := fun h => by subst h; omega
                    simp [hca]
                rw [hpre_b]; simp [hne])
              (by rw [hpre_eq r χ, hpre_eq r₀ χ₀])
              (by change (bc a).decY (μ_fun a.val (decH a.val _ _ _)) _ _ =
                         (bc a).decY (μ_fun a.val (decH a.val _ _ _)) _ _
                  rw [hpre_eq r χ, hpre_eq r₀ χ₀]; simp [hy, hr₀])
          have hpull : ∑ r : Fin (bc a).R, ∑ χ : Bool,
                (if (bc a).decY (μ_fun a.val pre) r χ = b_out then
                  ((bc a).w r : ℝ) * (1 / 2 : ℝ) *
                    (G (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                       (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) *
                     (bc a).decD' (μ_fun a.val pre) r χ)
                else 0) =
              gval * ∑ r : Fin (bc a).R, ∑ χ : Bool,
                (if (bc a).decY (μ_fun a.val pre) r χ = b_out then
                  ((bc a).w r : ℝ) * (1 / 2 : ℝ) * (bc a).decD' (μ_fun a.val pre) r χ else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun χ _ => ?_
            split_ifs with hy
            · rw [hG_const r χ hy]; ring
            · ring
          rw [hpull, (bc a).hD'_cond_sign (hM a.val) (Finset.mem_image_of_mem _ (Finset.mem_univ pre)) b_out, mul_zero]
        · push Not at hex
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun χ _ => by simp [hex r χ]
      hround_orth_past := fun a G hG => by
        rw [hpeel a (fun ω sv => G ω sv * (cellMidpoint (M_cell a.val) (decH (a.val + 1) a.isLt ω sv).2.2 - decD' a ω sv))]
        refine Finset.sum_eq_zero fun ω0 _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun sv0 _ =>
          mul_eq_zero_of_right _ ?_)
        let ω_base : Ω_pub := fun b => if hb : b = a then hb ▸ ⟨0, (bc a).hR⟩ else ω0 ⟨b, hb⟩
        let sv_base : SignVec K := fun b => if hb : b = a then false else sv0 ⟨b, hb⟩
        let pre := decH a.val (Nat.le_of_lt a.isLt) ω_base sv_base
        have hpre_eq : ∀ r χ,
            decH a.val (Nat.le_of_lt a.isLt)
              (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
              (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) = pre := fun r χ =>
          hdecH_dep a.val (Nat.le_of_lt a.isLt) _ _ _ _ fun b hb => by
            have hne : b ≠ a := fun h => by subst h; omega
            simp [hne, ω_base, sv_base]
        have hsplit_bc : ∀ r χ,
            ((bc a).w r : ℝ) * (1 / 2 : ℝ) *
              (G (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                 (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) *
               (cellMidpoint (M_cell a.val)
                  (decH (a.val + 1) a.isLt
                    (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                    (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩)).2.2 -
                decD' a (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                  (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩))) =
            ∑ yc : Bool × Fin (M_cell a.val),
              if (bc a).decY (μ_fun a.val pre) r χ = yc.1 ∧ (bc a).decC (μ_fun a.val pre) r χ = yc.2 then
                ((bc a).w r : ℝ) * (1 / 2 : ℝ) *
                  (G (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                     (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) *
                   (cellMidpoint (M_cell a.val) yc.2 - (bc a).decD' (μ_fun a.val pre) r χ))
              else 0 := fun r χ => by
          rw [Finset.sum_eq_single ((bc a).decY (μ_fun a.val pre) r χ, (bc a).decC (μ_fun a.val pre) r χ)]
          · simp only [and_self, ↓reduceIte]; congr 2; congr 1
            · congr 1; change (bc a).decC (μ_fun a.val (decH a.val _ _ _)) _ _ = _
              rw [hpre_eq r χ]; simp
            · dsimp only [decD']; rw [hpre_eq r χ]; simp
          · intro yc _ hne; split_ifs with hc
            · exact absurd (Prod.ext hc.1.symm hc.2.symm) hne
            · rfl
          · simp
        simp_rw [hsplit_bc]
        conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun yc _ => ?_
        by_cases hex : ∃ (r₀ : Fin (bc a).R) (χ₀ : Bool),
            (bc a).decY (μ_fun a.val pre) r₀ χ₀ = yc.1 ∧ (bc a).decC (μ_fun a.val pre) r₀ χ₀ = yc.2
        · rcases hex with ⟨r₀, χ₀, hr₀y, hr₀c⟩
          let gval := G (fun b => if hb : b = a then hb ▸ r₀ else ω0 ⟨b, hb⟩)
                        (fun b => if hb : b = a then χ₀ else sv0 ⟨b, hb⟩)
          have hG_const : ∀ r χ,
              (bc a).decY (μ_fun a.val pre) r χ = yc.1 ∧ (bc a).decC (μ_fun a.val pre) r χ = yc.2 →
              G (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) = gval := fun r χ hyc =>
            hG _ _ _ _
              (fun b hb => by
                have hne : b ≠ a := fun h => by subst h; omega
                simp [hne])
              (by
                change (decH a.val _ _ _, ((bc a).decY (μ_fun a.val (decH a.val _ _ _)) _ _,
                  (bc a).decC (μ_fun a.val (decH a.val _ _ _)) _ _)) =
                  (decH a.val _ _ _, ((bc a).decY (μ_fun a.val (decH a.val _ _ _)) _ _,
                  (bc a).decC (μ_fun a.val (decH a.val _ _ _)) _ _))
                rw [hpre_eq r χ, hpre_eq r₀ χ₀]; simp [hyc.1, hyc.2, hr₀y, hr₀c])
          have hpull : ∑ r : Fin (bc a).R, ∑ χ : Bool,
                (if (bc a).decY (μ_fun a.val pre) r χ = yc.1 ∧ (bc a).decC (μ_fun a.val pre) r χ = yc.2 then
                  ((bc a).w r : ℝ) * (1 / 2 : ℝ) *
                    (G (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                       (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) *
                     (cellMidpoint (M_cell a.val) yc.2 - (bc a).decD' (μ_fun a.val pre) r χ))
                else 0) =
              gval * (cellMidpoint (M_cell a.val) yc.2 *
                (∑ r : Fin (bc a).R, ∑ χ : Bool,
                  if (bc a).decY (μ_fun a.val pre) r χ = yc.1 ∧ (bc a).decC (μ_fun a.val pre) r χ = yc.2 then
                    ((bc a).w r : ℝ) * (1 / 2 : ℝ) else 0) -
                ∑ r : Fin (bc a).R, ∑ χ : Bool,
                  if (bc a).decY (μ_fun a.val pre) r χ = yc.1 ∧ (bc a).decC (μ_fun a.val pre) r χ = yc.2 then
                    ((bc a).w r : ℝ) * (1 / 2 : ℝ) * (bc a).decD' (μ_fun a.val pre) r χ else 0) := by
            rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun χ _ => ?_
            split_ifs with hyc
            · rw [hG_const r χ hyc]; ring
            · ring
          rw [hpull,
            (bc a).hlaw (μ_fun a.val pre) (Finset.mem_image_of_mem _ (Finset.mem_univ pre)) yc.1 yc.2,
            (bc a).hD'_cond_cell (μ_fun a.val pre) (Finset.mem_image_of_mem _ (Finset.mem_univ pre)) yc.1 yc.2]
          ring
        · push Not at hex
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun χ _ => ?_
          split_ifs with hc
          · exact absurd hc.2 (hex r χ hc.1)
          · rfl
      hstep_cond_expect := fun n hn G F hG => by
        let a : Fin K := ⟨n, hn⟩
        rw [hpeel a (fun ω sv => G ω sv * F (decH (n + 1) hn ω sv)),
          hpeel a (fun ω sv => G ω sv * probExpect (bitCellKernel (M_cell n) (hM n)
            (μ_fun n (decH n (Nat.le_of_lt hn) ω sv)) (hμ n _).1 (hμ n _).2)
            (fun yc => F (decH n (Nat.le_of_lt hn) ω sv, yc)))]
        refine Finset.sum_congr rfl fun ω0 _ => ?_; congr 1
        refine Finset.sum_congr rfl fun sv0 _ => ?_; congr 1
        let ω_any : Ω_pub := fun b => if hb : b = a then hb ▸ ⟨0, (bc a).hR⟩ else ω0 ⟨b, hb⟩
        let sv_any : SignVec K := fun b => if hb : b = a then false else sv0 ⟨b, hb⟩
        let pre := decH n (Nat.le_of_lt hn) ω_any sv_any
        have hpre_eq : ∀ r χ,
            decH n (Nat.le_of_lt hn)
              (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
              (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) = pre := fun r χ =>
          hdecH_dep n (Nat.le_of_lt hn) _ _ _ _ fun b hb => by
            have hne : b ≠ a := fun h => by have := congrArg Fin.val h; dsimp [a] at this; omega
            simp [hne, ω_any, sv_any]
        have hG_eq : ∀ r χ,
            G (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
              (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) = G ω_any sv_any := fun r χ =>
          hG _ _ _ _ (fun b hb => by
            have hne : b ≠ a := fun h => by have := congrArg Fin.val h; dsimp [a] at this; omega
            simp [hne, ω_any, sv_any])
            (hpre_eq r χ)
        have hdecn : ∀ r χ,
            decH (n + 1) hn
              (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
              (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) =
            (pre, ((bc a).decY (μ_fun n pre) r χ, (bc a).decC (μ_fun n pre) r χ)) := fun r χ => by
          rw [hdecH_succ]
          exact Prod.ext (hpre_eq r χ) (Prod.ext (by rw [hpre_eq r χ]; simp [a]) (by rw [hpre_eq r χ]; simp [a]))
        have hlhs_pull : ∑ r : Fin (bc a).R, ∑ χ : Bool,
              ((bc a).w r : ℝ) * (1 / 2 : ℝ) *
                (G (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                   (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) *
                 F (decH (n + 1) hn
                   (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                   (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩))) =
            G ω_any sv_any *
              probExpect (bitCellKernel (M_cell n) (hM n) (μ_fun n pre) (hμ n pre).1 (hμ n pre).2)
                (fun yc => F (pre, yc)) := by
          have h1 : ∀ r χ,
              ((bc a).w r : ℝ) * (1 / 2 : ℝ) *
                (G (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                   (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) *
                 F (decH (n + 1) hn
                   (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                   (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩))) =
              G ω_any sv_any *
                ∑ yc : Bool × Fin (M_cell n),
                  (if (bc a).decY (μ_fun n pre) r χ = yc.1 ∧ (bc a).decC (μ_fun n pre) r χ = yc.2 then
                    ((bc a).w r : ℝ) * (1 / 2 : ℝ) else 0) * F (pre, yc) := fun r χ => by
            rw [hG_eq r χ, hdecn r χ,
              Finset.sum_eq_single ((bc a).decY (μ_fun n pre) r χ, (bc a).decC (μ_fun n pre) r χ)]
            · simp; ring
            · intro yc _ hne; split_ifs with hc
              · exact absurd (Prod.ext hc.1.symm hc.2.symm) hne
              · rw [zero_mul]
            · simp
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          unfold probExpect
          refine Finset.sum_congr rfl fun yc _ => ?_
          have h2 : ∑ r : Fin (bc a).R, ∑ χ : Bool,
              (if (bc a).decY (μ_fun n pre) r χ = yc.1 ∧ (bc a).decC (μ_fun n pre) r χ = yc.2 then
                ((bc a).w r : ℝ) * (1 / 2 : ℝ) else 0) * F (pre, yc) =
            (∑ r : Fin (bc a).R, ∑ χ : Bool,
              if (bc a).decY (μ_fun n pre) r χ = yc.1 ∧ (bc a).decC (μ_fun n pre) r χ = yc.2 then
                ((bc a).w r : ℝ) * (1 / 2 : ℝ) else 0) * F (pre, yc) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => (Finset.sum_mul _ _ _).symm
          rw [h2, (bc a).hlaw (μ_fun n pre) (Finset.mem_image_of_mem _ (Finset.mem_univ pre)) yc.1 yc.2]
          rfl
        have hrhs_pull : ∑ r : Fin (bc a).R, ∑ χ : Bool,
              ((bc a).w r : ℝ) * (1 / 2 : ℝ) *
                (G (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                   (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) *
                 probExpect (bitCellKernel (M_cell n) (hM n) (μ_fun n (decH n (Nat.le_of_lt hn)
                   (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                   (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩))) (hμ n _).1 (hμ n _).2)
                   (fun yc => F (decH n (Nat.le_of_lt hn)
                     (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                     (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩), yc))) =
            G ω_any sv_any *
              probExpect (bitCellKernel (M_cell n) (hM n) (μ_fun n pre) (hμ n pre).1 (hμ n pre).2)
                (fun yc => F (pre, yc)) := by
          have hconst : ∀ r χ,
              G (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) *
              probExpect (bitCellKernel (M_cell n) (hM n) (μ_fun n (decH n (Nat.le_of_lt hn)
                (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩))) (hμ n _).1 (hμ n _).2)
                (fun yc => F (decH n (Nat.le_of_lt hn)
                  (fun b => if hb : b = a then hb ▸ r else ω0 ⟨b, hb⟩)
                  (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩), yc)) =
              G ω_any sv_any *
                probExpect (bitCellKernel (M_cell n) (hM n) (μ_fun n pre) (hμ n pre).1 (hμ n pre).2)
                  (fun yc => F (pre, yc)) := fun r χ => by rw [hG_eq r χ, hpre_eq r χ]
          simp_rw [hconst, ← Finset.sum_mul, Fintype.sum_bool]
          have hsumw : ∑ r : Fin (bc a).R, ((bc a).w r : ℝ) = 1 := by exact_mod_cast (bc a).w.normalized
          have hhalf : (∑ r : Fin (bc a).R, (((bc a).w r : ℝ) + ((bc a).w r : ℝ))) * (1 / 2 : ℝ) = 1 := by
            rw [Finset.sum_add_distrib, hsumw]; ring
          rw [hhalf, one_mul]
        rw [hlhs_pull, hrhs_pull] }

lemma AdaptiveSignCoupling.decodeHist_take {K : ℕ} {M_cell : ℕ → ℕ}
    {hM : ∀ a, 0 < M_cell a} {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : AdaptiveSignCoupling K M_cell hM μ_fun hμ) :
    ∀ {n : ℕ} (hn : n ≤ K) (m : ℕ) (hm : m ≤ n) (ω : asc.Ω_pub) (sv : SignVec K),
      depTake m hm (asc.decodeHist n hn ω sv) = asc.decodeHist m (le_trans hm hn) ω sv
  | 0, hn, m, hm, ω, sv => by
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | n + 1, hn, m, hm, ω, sv => by
    by_cases hmn : m = n + 1
    · subst hmn; rw [depTake_succ_eq]
    · have hsp : asc.decodeHist (n + 1) hn ω sv =
          ((asc.decodeHist (n + 1) hn ω sv).1, (asc.decodeHist (n + 1) hn ω sv).2) := rfl
      rw [hsp, depTake_succ_ne m hm hmn, asc.hdecode_succ n hn ω sv]
      exact asc.decodeHist_take (Nat.le_of_lt hn) m (by omega) ω sv

/-- Multi-step conditional expectation on `AdaptiveSignCoupling`: for any block `[m, m + d]` and any
    past functional `G` depending only on coordinates `< m` and `decodeHist m`,
    `E[G * F(decodeHist (m + d))] = E[G * depTailExpect bitKernel m d (decodeHist m) F]`. -/
lemma AdaptiveSignCoupling.hblock_cond_expect {K : ℕ} {M_cell : ℕ → ℕ}
    {hM : ∀ a, 0 < M_cell a} {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : AdaptiveSignCoupling K M_cell hM μ_fun hμ) :
    ∀ (m d : ℕ) (hmd : m + d ≤ K) (G : asc.Ω_pub → SignVec K → ℝ)
      (F : DepPrefix (BitCellOut M_cell) (m + d) → ℝ),
      (∀ ω sv ω' sv',
        (∀ b : Fin K, b.val < m → asc.uBit ω b = asc.uBit ω' b ∧ sv b = sv' b) →
        asc.decodeHist m (by omega) ω sv = asc.decodeHist m (by omega) ω' sv' →
        G ω sv = G ω' sv') →
      letI := asc.instFin
      probExpect (probBind asc.pub (fun _ => uniformSigns K))
        (fun p => G p.1 p.2 * F (asc.decodeHist (m + d) hmd p.1 p.2)) =
      probExpect (probBind asc.pub (fun _ => uniformSigns K))
        (fun p => G p.1 p.2 * depTailExpect
          (fun a h => bitCellKernel (M_cell a) (hM a) (μ_fun a h) (hμ a h).1 (hμ a h).2)
          m d (asc.decodeHist m (by omega) p.1 p.2) F) := by
  intro m d
  induction d with
  | zero => intro _ _ _ _; rfl
  | succ d ih =>
    intro hmd G F hG
    let := asc.instFin
    have hstep := asc.hstep_cond_expect (m + d) hmd G F fun ω sv ω' sv' hagree hhist =>
      hG ω sv ω' sv' (fun b hb => hagree b (by omega)) (by
        have h1 := asc.decodeHist_take (Nat.le_of_lt hmd) m (Nat.le_add_right m d) ω sv
        have h2 := asc.decodeHist_take (Nat.le_of_lt hmd) m (Nat.le_add_right m d) ω' sv'
        rw [← h1, ← h2]
        exact congrArg (depTake m (Nat.le_add_right m d)) hhist)
    change probExpect (probBind asc.pub (fun _ => uniformSigns K))
        (fun p => G p.1 p.2 * F (asc.decodeHist ((m + d) + 1) hmd p.1 p.2)) = _
    rw [hstep]
    exact ih (Nat.le_of_lt hmd) G
      (fun h' => probExpect (bitCellKernel (M_cell (m + d)) (hM (m + d)) (μ_fun (m + d) h')
        (hμ (m + d) h').1 (hμ (m + d) h').2) (fun yc => F (h', yc))) hG

/-! ### Sequential Prefix Factorization of Any Finite Sign Distribution (`signSeqChain`) -/

/-- Prefix marginal probability of `pre : Fin r → Bool` under `P : ProbDistribution (Fin S → Bool)`. -/
def signPrefProb {S : ℕ} (P : ProbDistribution (Fin S → Bool)) {r : ℕ} (hr : r ≤ S)
    (pre : Fin r → Bool) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Fin S → Bool => ∀ i : Fin r, y ⟨i.val, by omega⟩ = pre i),
    (P y : ℝ)

/-- Sequential conditional mean `μ_r(y_{<r}) = E_P[signVal (Y_r) | Y_{<r} = pre] ∈ [-1, 1]`. -/
def signPrefMean {S : ℕ} (P : ProbDistribution (Fin S → Bool)) {r : ℕ} (hr : r < S)
    (pre : Fin r → Bool) : ℝ :=
  let den := signPrefProb P (Nat.le_of_lt hr) pre
  if den = 0 then 0
  else
    (∑ y ∈ Finset.univ.filter (fun y : Fin S → Bool => ∀ i : Fin r, y ⟨i.val, by omega⟩ = pre i),
      (P y : ℝ) * signVal (y ⟨r, hr⟩)) / den

lemma signPrefMean_bounds {S : ℕ} (P : ProbDistribution (Fin S → Bool)) {r : ℕ} (hr : r < S)
    (pre : Fin r → Bool) :
    -1 ≤ signPrefMean P hr pre ∧ signPrefMean P hr pre ≤ 1 := by
  unfold signPrefMean
  dsimp only
  split_ifs with h0
  · norm_num
  · have hpos : 0 < signPrefProb P (Nat.le_of_lt hr) pre :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => prob_nonneg P _) (Ne.symm h0)
    rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
    unfold signPrefProb
    constructor
    · rw [neg_one_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      cases y ⟨r, hr⟩
      · simp [signVal]
      · simp only [signVal, ↓reduceIte, mul_one]; linarith [prob_nonneg P y]
    · rw [one_mul]
      refine Finset.sum_le_sum fun y _ => ?_
      cases y ⟨r, hr⟩
      · simp only [signVal, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one]; linarith [prob_nonneg P y]
      · simp [signVal]

/-- Exact chain-rule identity: multiplying `(1 + signVal (y r) * signPrefMean P r (y_{<r})) / 2`
    over `r : Fin S` reproduces `P y` identically! -/
lemma signPrefMean_chain_prod {S : ℕ} (P : ProbDistribution (Fin S → Bool)) (y : Fin S → Bool) :
    ∏ r : Fin S, ((1 + signVal (y r) * signPrefMean P r.isLt (fun i : Fin r.val => y ⟨i.val, by omega⟩)) / 2) =
      (P y : ℝ) := by
  have hstep : ∀ (r : ℕ) (hr : r < S),
      signPrefProb P (Nat.le_of_lt hr) (fun i : Fin r => y ⟨i.val, by omega⟩) *
        ((1 + signVal (y ⟨r, hr⟩) * signPrefMean P hr (fun i : Fin r => y ⟨i.val, by omega⟩)) / 2) =
      signPrefProb P hr (fun i : Fin (r + 1) => y ⟨i.val, by omega⟩) := by
    intro r hr
    let F_pre := Finset.univ.filter (fun z : Fin S → Bool => ∀ i : Fin r, z ⟨i.val, by omega⟩ = y ⟨i.val, by omega⟩)
    let F_cur := Finset.univ.filter (fun z : Fin S → Bool => ∀ i : Fin (r + 1), z ⟨i.val, by omega⟩ = y ⟨i.val, by omega⟩)
    have hsplit : ∑ z ∈ F_pre, (P z : ℝ) * ((1 + signVal (y ⟨r, hr⟩) * signVal (z ⟨r, hr⟩)) / 2) =
        ∑ z ∈ F_cur, (P z : ℝ) := by
      have hsub : F_cur ⊆ F_pre := fun z hz => by
        simp only [F_cur, F_pre, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        intro i; exact hz ⟨i.val, by omega⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun z hz => ?_
        have hzr : z ⟨r, hr⟩ = y ⟨r, hr⟩ := (Finset.mem_filter.mp hz).2 ⟨r, Nat.lt_succ_self r⟩
        rw [hzr]; cases y ⟨r, hr⟩ <;> simp [signVal]
      · intro z hz hnot
        have hzr : z ⟨r, hr⟩ ≠ y ⟨r, hr⟩ := by
          intro heq; apply hnot
          simp only [F_cur, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i
          by_cases hir : i.val < r
          · exact (Finset.mem_filter.mp hz).2 ⟨i.val, hir⟩
          · have hri : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
            rw [hri]; exact heq
        cases hy : y ⟨r, hr⟩ <;> cases hz' : z ⟨r, hr⟩ <;> simp_all [signVal]
    unfold signPrefMean; dsimp only
    split_ifs with h0
    · rw [h0, zero_mul]
      have hzero_cur : signPrefProb P hr (fun i : Fin (r + 1) => y ⟨i.val, by omega⟩) = 0 := by
        have hsub : F_cur ⊆ F_pre := fun z hz => by
          simp only [F_cur, F_pre, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          intro i; exact hz ⟨i.val, by omega⟩
        have hle : signPrefProb P hr (fun i : Fin (r + 1) => y ⟨i.val, by omega⟩) ≤
            signPrefProb P (Nat.le_of_lt hr) (fun i : Fin r => y ⟨i.val, by omega⟩) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => prob_nonneg P _
        have hnn : 0 ≤ signPrefProb P hr (fun i : Fin (r + 1) => y ⟨i.val, by omega⟩) :=
          Finset.sum_nonneg fun _ _ => prob_nonneg P _
        linarith
      exact hzero_cur.symm
    · have hnum : signPrefProb P (Nat.le_of_lt hr) (fun i : Fin r => y ⟨i.val, by omega⟩) *
          ((1 + signVal (y ⟨r, hr⟩) * ((∑ z ∈ F_pre, (P z : ℝ) * signVal (z ⟨r, hr⟩)) /
            signPrefProb P (Nat.le_of_lt hr) (fun i : Fin r => y ⟨i.val, by omega⟩))) / 2) =
          ∑ z ∈ F_pre, (P z : ℝ) * ((1 + signVal (y ⟨r, hr⟩) * signVal (z ⟨r, hr⟩)) / 2) := by
        have h1 : (∑ z ∈ F_pre, (P z : ℝ) * ((1 + signVal (y ⟨r, hr⟩) * signVal (z ⟨r, hr⟩)) / 2)) =
            (signPrefProb P (Nat.le_of_lt hr) (fun i : Fin r => y ⟨i.val, by omega⟩) +
              signVal (y ⟨r, hr⟩) * ∑ z ∈ F_pre, (P z : ℝ) * signVal (z ⟨r, hr⟩)) / 2 := by
          unfold signPrefProb; rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun z _ => by ring
        rw [h1]; field_simp [h0]
      rw [hnum]; exact hsplit
  have hind : ∀ n (hn : n ≤ S),
      ∏ r : Fin n, ((1 + signVal (y ⟨r.val, by omega⟩) *
        signPrefMean P (by omega) (fun i : Fin r.val => y ⟨i.val, by omega⟩)) / 2) =
      signPrefProb P hn (fun i : Fin n => y ⟨i.val, by omega⟩) := by
    intro n
    induction n with
    | zero =>
      intro _; simp only [Finset.univ_eq_empty, Finset.prod_empty]
      unfold signPrefProb
      have hfilt : Finset.univ.filter (fun z : Fin S → Bool => ∀ i : Fin 0, z ⟨i.val, by omega⟩ = y ⟨i.val, by omega⟩) =
          Finset.univ := by ext z; simp
      rw [hfilt]; exact_mod_cast P.normalized.symm
    | succ n ih =>
      intro hn
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_lt hn)]
      exact hstep n hn
  have hS := hind S le_rfl
  have hfinal : signPrefProb P le_rfl (fun i : Fin S => y ⟨i.val, i.isLt⟩) = (P y : ℝ) := by
    unfold signPrefProb
    rw [Finset.sum_eq_single y]
    · intro z hz hne; exfalso; apply hne; funext i
      exact (Finset.mem_filter.mp hz).2 i
    · intro hnot; exfalso; apply hnot; simp
  simpa only [Fin.eta] using hS.trans hfinal

/-- Coarsening inequality (`sec_information.tex:58`): prefix conditional mean variance around ANY
    fixed center `c` is bounded by leave-one-out conditional mean variance via `cond_jensen_sq_le`! -/
lemma signPrefMean_sq_le_full {S : ℕ} (P : ProbDistribution (Fin S → Bool))
    (r : Fin S) (c : ℝ) :
    let fullMean : ({j : Fin S // j ≠ r} → Bool) → ℝ := fun y_rest =>
      let p0 := (P (fun j => if h : j = r then false else y_rest ⟨j, h⟩) : ℝ)
      let p1 := (P (fun j => if h : j = r then true else y_rest ⟨j, h⟩) : ℝ)
      if p0 + p1 = 0 then c else (p1 - p0) / (p0 + p1)
    probExpect P (fun y => (signPrefMean P r.isLt (fun i : Fin r.val => y ⟨i.val, by omega⟩) - c) ^ 2) ≤
      probExpect P (fun y => (fullMean (fun j => y j.1) - c) ^ 2) := by
  intro fullMean
  let proj : ({j : Fin S // j ≠ r} → Bool) → (Fin r.val → Bool) :=
    fun y_rest i => y_rest ⟨⟨i.val, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  let qFull : ProbDistribution ({j : Fin S // j ≠ r} → Bool) := probMap (fun y j => y j.1) P
  have hcj := cond_jensen_sq_le qFull proj fullMean c
  -- Relate `probMap proj qFull` to `signPrefProb` and `condMean` to `signPrefMean`!
  have hqFull_val : ∀ y_rest : {j : Fin S // j ≠ r} → Bool,
      (qFull y_rest : ℝ) =
        (P (fun j => if h : j = r then false else y_rest ⟨j, h⟩) : ℝ) +
        (P (fun j => if h : j = r then true else y_rest ⟨j, h⟩) : ℝ) := by
    intro y_rest
    let yF : Fin S → Bool := fun j => if h : j = r then false else y_rest ⟨j, h⟩
    let yT : Fin S → Bool := fun j => if h : j = r then true else y_rest ⟨j, h⟩
    have hne : yF ≠ yT := fun h => by
      have := congrFun h r; simp [yF, yT] at this
    change ∑ y ∈ Finset.univ.filter (fun y : Fin S → Bool => (fun j : {j : Fin S // j ≠ r} => y j.1) = y_rest),
        (P y : ℝ) = (P yF : ℝ) + (P yT : ℝ)
    have hfilt : Finset.univ.filter (fun y : Fin S → Bool => (fun j : {j : Fin S // j ≠ r} => y j.1) = y_rest) =
        {yF, yT} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        cases hyr : y r
        · left; funext j; by_cases hj : j = r
          · subst hj; simp [yF, hyr]
          · simp [yF, hj]; exact congrFun h ⟨j, hj⟩
        · right; funext j; by_cases hj : j = r
          · subst hj; simp [yT, hyr]
          · simp [yT, hj]; exact congrFun h ⟨j, hj⟩
      · rintro (rfl | rfl) <;> (funext ⟨j, hj⟩; simp [yF, yT, hj])
    rw [hfilt, Finset.sum_pair hne]
  have hrhs_eq : probExpect qFull (fun y_rest => (fullMean y_rest - c) ^ 2) =
      probExpect P (fun y => (fullMean (fun j => y j.1) - c) ^ 2) :=
    probExpect_map (fun y j => y j.1) P (fun y_rest => (fullMean y_rest - c) ^ 2)
  have hlhs_eq : probExpect (probMap proj qFull)
        (fun pre => ((if (probMap proj qFull pre : ℝ) = 0 then c
          else (∑ y_rest ∈ Finset.univ.filter (fun y_rest => proj y_rest = pre),
            (qFull y_rest : ℝ) * fullMean y_rest) / (probMap proj qFull pre : ℝ)) - c) ^ 2) =
      probExpect P (fun y => (signPrefMean P r.isLt (fun i : Fin r.val => y ⟨i.val, by omega⟩) - c) ^ 2) := by
    have hmap_eq : ∀ pre : Fin r.val → Bool,
        (probMap proj qFull pre : ℝ) = signPrefProb P (Nat.le_of_lt r.isLt) pre := by
      intro pre
      have h1 : (probMap proj qFull pre : ℝ) =
          probExpect qFull (fun y_rest => if proj y_rest = pre then 1 else 0) := by
        rw [probMap_apply]; unfold probExpect
        simp_rw [mul_ite, mul_one, mul_zero]; rw [← Finset.sum_filter]
      rw [h1, probExpect_map]
      unfold probExpect signPrefProb
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj]
      exact ⟨fun h i => congrFun h i, fun h => funext h⟩
    have hnum_eq : ∀ pre : Fin r.val → Bool,
        ∑ y_rest ∈ Finset.univ.filter (fun y_rest => proj y_rest = pre),
          (qFull y_rest : ℝ) * fullMean y_rest =
        ∑ y ∈ Finset.univ.filter (fun y : Fin S → Bool => ∀ i : Fin r.val, y ⟨i.val, by omega⟩ = pre i),
          (P y : ℝ) * signVal (y r) := by
      intro pre
      have hterm : ∀ y_rest : {j : Fin S // j ≠ r} → Bool,
          (qFull y_rest : ℝ) * fullMean y_rest =
          (P (fun j => if h : j = r then false else y_rest ⟨j, h⟩) : ℝ) * signVal false +
          (P (fun j => if h : j = r then true else y_rest ⟨j, h⟩) : ℝ) * signVal true := by
        intro y_rest; rw [hqFull_val]; dsimp only [fullMean]
        split_ifs with h0
        · have hp0 := prob_nonneg P (fun j => if h : j = r then false else y_rest ⟨j, h⟩)
          have hp1 := prob_nonneg P (fun j => if h : j = r then true else y_rest ⟨j, h⟩)
          have h00 : (P (fun j => if h : j = r then false else y_rest ⟨j, h⟩) : ℝ) = 0 := by linarith
          have h10 : (P (fun j => if h : j = r then true else y_rest ⟨j, h⟩) : ℝ) = 0 := by linarith
          rw [h00, h10]; ring
        · rw [mul_div_cancel₀ _ h0]; simp [signVal]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      let eB : Bool × ({j : Fin S // j ≠ r} → Bool) ≃ (Fin S → Bool) :=
        { toFun := fun q j => if h : j = r then q.1 else q.2 ⟨j, h⟩
          invFun := fun y => (y r, fun j => y j.1)
          left_inv := fun ⟨b, y_rest⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])
          right_inv := fun y => funext fun j => by
            by_cases hj : j = r
            · subst hj; simp
            · simp [hj] }
      have hfilt_eq : ∑ q : Bool × ({j : Fin S // j ≠ r} → Bool),
            (if ∀ i : Fin r.val, eB q ⟨i.val, by omega⟩ = pre i then (P (eB q) : ℝ) * signVal (eB q r) else 0) =
          ∑ y ∈ Finset.univ.filter (fun y : Fin S → Bool => ∀ i : Fin r.val, y ⟨i.val, by omega⟩ = pre i),
            (P y : ℝ) * signVal (y r) := by
        rw [Finset.sum_filter, ← Equiv.sum_comp eB]
      rw [← hfilt_eq, Fintype.sum_prod_type, Fintype.sum_bool]
      have hcond_iff : ∀ (b : Bool) (y_rest : {j : Fin S // j ≠ r} → Bool),
          (∀ i : Fin r.val, eB (b, y_rest) ⟨i.val, by omega⟩ = pre i) ↔ proj y_rest = pre := fun b y_rest => by
        constructor
        · intro h; funext i
          have hi := h i; dsimp only [eB, Equiv.coe_fn_mk] at hi
          have hne : (⟨i.val, by omega⟩ : Fin S) ≠ r := fun hc => by
            have := congrArg Fin.val hc; dsimp at this; omega
          simpa [hne, proj] using hi
        · intro h i
          have hne : (⟨i.val, by omega⟩ : Fin S) ≠ r := fun hc => by
            have := congrArg Fin.val hc; dsimp at this; omega
          dsimp only [eB, Equiv.coe_fn_mk]; simp only [hne, ↓reduceDIte]
          exact congrFun h i
      simp_rw [hcond_iff, ← Finset.sum_filter]
      rw [add_comm]
      congr 1 <;> (refine Finset.sum_congr rfl fun y_rest _ => by simp [eB])
    rw [probExpect_map, probExpect_map]
    have hcomp : ∀ y : Fin S → Bool, proj (fun j => y j.1) = fun i : Fin r.val => y ⟨i.val, by omega⟩ :=
      fun _ => rfl
    simp_rw [hcomp]
    unfold probExpect
    have hgrp : ∀ pre : Fin r.val → Bool,
        ∑ y ∈ Finset.univ.filter (fun y : Fin S → Bool => (fun i : Fin r.val => y ⟨i.val, by omega⟩) = pre),
          (P y : ℝ) *
            ((if (probMap proj qFull pre : ℝ) = 0 then c
              else (∑ y_rest ∈ Finset.univ.filter (fun y_rest => proj y_rest = pre),
                (qFull y_rest : ℝ) * fullMean y_rest) / (probMap proj qFull pre : ℝ)) - c) ^ 2 =
        ∑ y ∈ Finset.univ.filter (fun y : Fin S → Bool => (fun i : Fin r.val => y ⟨i.val, by omega⟩) = pre),
          (P y : ℝ) * (signPrefMean P r.isLt pre - c) ^ 2 := by
      intro pre
      rw [hmap_eq pre, hnum_eq pre]
      by_cases h0 : signPrefProb P (Nat.le_of_lt r.isLt) pre = 0
      · have hall0 : ∀ y ∈ Finset.univ.filter (fun y : Fin S → Bool => (fun i : Fin r.val => y ⟨i.val, by omega⟩) = pre),
            (P y : ℝ) = 0 := by
          intro y hy
          have hmem : y ∈ Finset.univ.filter (fun y : Fin S → Bool => ∀ i : Fin r.val, y ⟨i.val, by omega⟩ = pre i) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact fun i => congrFun hy i
          have hle := Finset.single_le_sum (f := fun z : Fin S → Bool => (P z : ℝ))
            (fun z _ => prob_nonneg P z) hmem
          unfold signPrefProb at h0
          linarith [prob_nonneg P y, h0]
        rw [Finset.sum_eq_zero (fun y hy => by rw [hall0 y hy, zero_mul]),
          Finset.sum_eq_zero (fun y hy => by rw [hall0 y hy, zero_mul])]
      · refine Finset.sum_congr rfl fun y _ => ?_
        unfold signPrefMean; simp [h0]
    have hfib1 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun y : Fin S → Bool => fun i : Fin r.val => y ⟨i.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun y => (P y : ℝ) *
        ((if (probMap proj qFull (fun i : Fin r.val => y ⟨i.val, by omega⟩) : ℝ) = 0 then c
          else (∑ y_rest ∈ Finset.univ.filter (fun y_rest => proj y_rest = fun i : Fin r.val => y ⟨i.val, by omega⟩),
            (qFull y_rest : ℝ) * fullMean y_rest) / (probMap proj qFull (fun i : Fin r.val => y ⟨i.val, by omega⟩) : ℝ)) - c) ^ 2)
    have hfib2 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun y : Fin S → Bool => fun i : Fin r.val => y ⟨i.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun y => (P y : ℝ) * (signPrefMean P r.isLt (fun i : Fin r.val => y ⟨i.val, by omega⟩) - c) ^ 2)
    rw [← hfib1, ← hfib2]
    refine Finset.sum_congr rfl fun pre _ => ?_
    have hcongr1 : ∑ y ∈ Finset.univ.filter (fun y : Fin S → Bool => (fun i : Fin r.val => y ⟨i.val, by omega⟩) = pre),
          (P y : ℝ) *
            ((if (probMap proj qFull (fun i : Fin r.val => y ⟨i.val, by omega⟩) : ℝ) = 0 then c
              else (∑ y_rest ∈ Finset.univ.filter (fun y_rest => proj y_rest = fun i : Fin r.val => y ⟨i.val, by omega⟩),
                (qFull y_rest : ℝ) * fullMean y_rest) /
                (probMap proj qFull (fun i : Fin r.val => y ⟨i.val, by omega⟩) : ℝ)) - c) ^ 2 =
        ∑ y ∈ Finset.univ.filter (fun y : Fin S → Bool => (fun i : Fin r.val => y ⟨i.val, by omega⟩) = pre),
          (P y : ℝ) *
            ((if (probMap proj qFull pre : ℝ) = 0 then c
              else (∑ y_rest ∈ Finset.univ.filter (fun y_rest => proj y_rest = pre),
                (qFull y_rest : ℝ) * fullMean y_rest) / (probMap proj qFull pre : ℝ)) - c) ^ 2 :=
      Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
    have hcongr2 : ∑ y ∈ Finset.univ.filter (fun y : Fin S → Bool => (fun i : Fin r.val => y ⟨i.val, by omega⟩) = pre),
          (P y : ℝ) * (signPrefMean P r.isLt (fun i : Fin r.val => y ⟨i.val, by omega⟩) - c) ^ 2 =
        ∑ y ∈ Finset.univ.filter (fun y : Fin S → Bool => (fun i : Fin r.val => y ⟨i.val, by omega⟩) = pre),
          (P y : ℝ) * (signPrefMean P r.isLt pre - c) ^ 2 :=
      Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
    rw [hcongr1, hcongr2, hgrp pre]
  rw [← hlhs_eq, ← hrhs_eq]; exact hcj

/-- Leave-one-out conditional mean `E_P[signVal (Y_r) | Y_{-r} = y_rest]` of coordinate `r`
    under `P : ProbDistribution (Fin S → Bool)`. -/
def signFullMean {S : ℕ} (P : ProbDistribution (Fin S → Bool)) (r : Fin S)
    (y_rest : {j : Fin S // j ≠ r} → Bool) : ℝ :=
  let p0 := (P (fun j => if h : j = r then false else y_rest ⟨j, h⟩) : ℝ)
  let p1 := (P (fun j => if h : j = r then true else y_rest ⟨j, h⟩) : ℝ)
  if p0 + p1 = 0 then 0 else (p1 - p0) / (p0 + p1)

lemma signPrefMean_sq_le_signFullMean {S : ℕ} (P : ProbDistribution (Fin S → Bool))
    (r : Fin S) (c : ℝ) :
    probExpect P (fun y => (signPrefMean P r.isLt (fun i : Fin r.val => y ⟨i.val, by omega⟩) - c) ^ 2) ≤
      probExpect P (fun y => (signFullMean P r (fun j => y j.1) - c) ^ 2) := by
  refine (signPrefMean_sq_le_full P r c).trans (le_of_eq ?_)
  unfold probExpect
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only [signFullMean]
  set p0 := (P (fun j => if h : j = r then false else y j) : ℝ)
  set p1 := (P (fun j => if h : j = r then true else y j) : ℝ)
  by_cases h0 : p0 + p1 = 0
  · have hp0 : 0 ≤ p0 := prob_nonneg P _
    have hp1 : 0 ≤ p1 := prob_nonneg P _
    have hy0 : (P y : ℝ) = 0 := by
      cases hyr : y r
      · have heq : (fun j : Fin S => if h : j = r then false else y j) = y := funext fun j => by
          by_cases hj : j = r
          · subst hj; simp [hyr]
          · simp [hj]
        have : (P y : ℝ) = p0 := by dsimp only [p0]; rw [heq]
        linarith
      · have heq : (fun j : Fin S => if h : j = r then true else y j) = y := funext fun j => by
          by_cases hj : j = r
          · subst hj; simp [hyr]
          · simp [hj]
        have : (P y : ℝ) = p1 := by dsimp only [p1]; rw [heq]
        linarith
    rw [hy0, zero_mul, zero_mul]
  · simp [h0]

end SubgaussianAndAzuma

/-! ## Section 3B: Protocol C.2 & Proposition C.2 (`prop_feedback_rates_general`, `prop_feedback_rates`) -/

section FeedbackRates

/-! ### Schedule Helpers (`rotp_next_neighbors_card_le`, `rotp_pi_support`, `rotp_pi_sq_sum_le`) -/

/-- Number of later neighbors `j > k` with `K_{jk} ≠ 0` is at most `2 s`. -/
lemma rotp_next_neighbors_card_le {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (k : Fin (g * rotStep r γ + 1)) (hk : 0 < k.val) :
    (Finset.univ.filter fun j : Fin (g * rotStep r γ + 1) =>
      k < j ∧ pathGram (rotp r g γ) j k ≠ 0).card ≤ 2 * rotStep r γ := by
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hs_pos : 0 < rotStep r γ := (rotStep_bounds hr1 hγ0 hγ1).1
  let S := Finset.univ.filter fun j : Fin (g * rotStep r γ + 1) => k < j ∧ pathGram (rotp r g γ) j k ≠ 0
  have hinj : Set.InjOn (fun j : Fin (g * rotStep r γ + 1) => j.val) S := fun a _ b _ hab => Fin.ext hab
  let hi : ℕ := ((k.val - 1) / rotStep r γ + 2) * rotStep r γ + 1
  have hsub : S.image (fun j => j.val) ⊆ Finset.Ico (k.val + 1) hi := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_Ico]
    have hj_pos : 0 < j.val := lt_trans hk hj.1
    refine ⟨hj.1, ?_⟩
    have hex : ∃ c : Fin (g + 1), rotp r g γ j c ≠ 0 ∧ rotp r g γ k c ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hj.2
      unfold pathGram vecDot
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases h1 : rotp r g γ j c = 0
      · simp [h1]
      · simp [hall c h1]
    rcases hex with ⟨c, hcj, hck⟩
    have hj_supp := (rotp_row_support_iff hg hgr hγ0 hγ1 j hj_pos c).mp hcj
    have hk_supp := (rotp_row_support_iff hg hgr hγ0 hγ1 k hk c).mp hck
    have hqj_le : (j.val - 1) / rotStep r γ ≤ (k.val - 1) / rotStep r γ + 1 := by
      rcases hj_supp with h1 | h1 <;> rcases hk_supp with h2 | h2 <;> omega
    have hdivj : (j.val - 1) / rotStep r γ * rotStep r γ + (j.val - 1) % rotStep r γ = j.val - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (j.val - 1) (rotStep r γ)
    have hmodj : (j.val - 1) % rotStep r γ < rotStep r γ := Nat.mod_lt _ hs_pos
    have hmul := Nat.mul_le_mul_right (rotStep r γ) hqj_le
    have hadd_mul : ((k.val - 1) / rotStep r γ + 2) * rotStep r γ =
        ((k.val - 1) / rotStep r γ + 1) * rotStep r γ + rotStep r γ := by
      rw [Nat.add_mul, Nat.add_mul, one_mul]
      omega
    dsimp only [hi]; omega
  have hcard := (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)
  have hico : (Finset.Ico (k.val + 1) hi).card ≤ 2 * rotStep r γ := by
    rw [Nat.card_Ico]
    have hdivk : (k.val - 1) / rotStep r γ * rotStep r γ + (k.val - 1) % rotStep r γ = k.val - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (k.val - 1) (rotStep r γ)
    have hadd_mul : ((k.val - 1) / rotStep r γ + 2) * rotStep r γ =
        (k.val - 1) / rotStep r γ * rotStep r γ + 2 * rotStep r γ := by ring
    dsimp only [hi]; omega
  exact hcard.trans hico

/-- Final-row weight `π_j` is nonzero ONLY on the final turn `(j.val - 1) / s = g - 1`. -/
lemma rotp_pi_support {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (j : Fin (g * rotStep r γ + 1)) (hj : 0 < j.val)
    (hne : rotp r g γ j ⟨g, Nat.lt_succ_self g⟩ ≠ 0) :
    (j.val - 1) / rotStep r γ = g - 1 := by
  have hsupp := (rotp_row_support_iff hg hgr hγ0 hγ1 j hj ⟨g, Nat.lt_succ_self g⟩).mp hne
  have hqlt := (rotp_step_coords hg hgr hγ0 hγ1 j hj).1
  rcases hsupp with h | h <;> (dsimp at h; omega)

/-- Sum of squared final-row probabilities `∑_{j > 0} π_j^2 ≤ 4 / s`. -/
lemma rotp_pi_sq_sum_le {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let s := rotStep r γ
    let T := g * s
    let L := rotP r g γ ⟨T, Nat.lt_succ_self T⟩ ⟨g, Nat.lt_succ_self g⟩
    let π : Fin (T + 1) → ℝ := fun j => rotp r g γ j ⟨g, Nat.lt_succ_self g⟩ / L
    ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), (π j) ^ 2 ≤ 4 / (s : ℝ) := by
  intro s T L π
  have hsched := circular_rotation_schedule r g γ hg hgr hγ0 hγ1
  have hpi_bounds := hsched.2.2.2.2.2.1
  have hpi_sum := hsched.2.2.2.2.2.2
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), (π j) ^ 2
      ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), (4 / (s : ℝ)) * π j := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjb := hpi_bounds j (Finset.mem_filter.mp hj).2
        rw [sq]; exact mul_le_mul_of_nonneg_right hjb.2 hjb.1
    _ = (4 / (s : ℝ)) * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), π j :=
        (Finset.mul_sum _ _ _).symm
    _ = 4 / (s : ℝ) := by rw [hpi_sum, mul_one]

/-! ### Protocol C.2 Formal Specification (`FeedbackProtocol`) & Step Replay Options -/

/-- General Protocol C.2 readout specification on the circular rotation schedule `(r, g, γ)`
    with batch size `B`, explicit positive-integer sign counts `N_cnt` and offset cell counts
    `M_cell`, strengths `u`, multipliers `d_mult`, and causal shot distributions `shotLaw`. -/
structure FeedbackProtocol (r g m B : ℕ) (γ : ℝ) where
  N_cnt : ℕ → Fin m → ℕ
  hN_cnt : ∀ k i, 0 < N_cnt k i
  M_cell : ℕ → Fin m → ℕ
  hM_cell : ∀ k i, 0 < M_cell k i
  u : Fin (g * rotStep r γ + 1) → ℝ
  hu_pos : ∀ k, 0 < u k
  d_mult : Fin (g * rotStep r γ + 1) → Fin m → ℝ
  hd_mult_pos : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val → ∀ i, d_mult j i = 1
  hd_mult_bound : ∀ k i, |d_mult k i| ≤ 2
  shotLaw : ∀ k : Fin (g * rotStep r γ + 1),
    (Fin k.val → Fin m → ℝ) → ProbDistribution (Fin (∑ i : Fin m, N_cnt k.val i) → Bool)

namespace FeedbackProtocol

variable {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)

abbrev sLen : ℕ := rotStep r γ
abbrev TLen : ℕ := g * rotStep r γ

/-- Batch size at step `k`: `s * B` at step `0`, `B` at steps `k > 0`. -/
def B_nat (k : ℕ) : ℕ := let _ := P; if k = 0 then rotStep r γ * B else B

/-- Total number of signs in one shot at step `k`. -/
abbrev S_shot (k : ℕ) : ℕ := ∑ i : Fin m, P.N_cnt k i

/-- Canonical bijection indexing the `S_shot k` signs of one shot at step `k` by `(i, t)`. -/
def shotEquiv (k : ℕ) : (Σ i : Fin m, Fin (P.N_cnt k i)) ≃ Fin (P.S_shot k) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])

/-- Coordinate `i : Fin m` of sign slot `q : Fin (P.S_shot k)`. -/
def shotCoord (k : ℕ) (q : Fin (P.S_shot k)) : Fin m := ((P.shotEquiv k).symm q).1

/-- Cell count for sign slot `q : Fin (P.S_shot k)`. -/
def M_shot (k : ℕ) (q : Fin (P.S_shot k)) : ℕ := P.M_cell k (P.shotCoord k q)

lemma hM_shot (k : ℕ) (q : Fin (P.S_shot k)) : 0 < P.M_shot k q := P.hM_cell k (P.shotCoord k q)

lemma card_filter_shotCoord (k : ℕ) (i : Fin m) :
    (Finset.univ.filter fun q : Fin (P.S_shot k) => P.shotCoord k q = i).card = P.N_cnt k i := by
  have heq : (Finset.univ.filter fun q : Fin (P.S_shot k) => P.shotCoord k q = i) =
      Finset.univ.image (fun t : Fin (P.N_cnt k i) => P.shotEquiv k ⟨i, t⟩) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hq
      cases hs : (P.shotEquiv k).symm q with
      | mk i' t =>
        have hi : i' = i := by simpa [shotCoord, hs] using hq
        subst hi
        refine ⟨t, ?_⟩
        rw [← hs, Equiv.apply_symm_apply]
    · rintro ⟨t, rfl⟩
      simp [shotCoord, Equiv.symm_apply_apply]
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro t₁ t₂ h
    have hsig : (⟨i, t₁⟩ : Σ i' : Fin m, Fin (P.N_cnt k i')) = ⟨i, t₂⟩ :=
      (P.shotEquiv k).injective h
    exact eq_of_heq (Sigma.mk.inj hsig).2

/-- Single-shot outcome: a sign `Bool` and uniform offset cell `Fin (M_shot k q)` per slot `q`. -/
abbrev ShotVal (k : ℕ) : Type := ∀ q : Fin (P.S_shot k), Bool × Fin (P.M_shot k q)

/-- Step-`k` outcome: `B_nat k` independent shots of type `ShotVal k`. -/
abbrev StepOut (k : ℕ) : Type := Fin (P.B_nat k) → P.ShotVal k

/-- Normalized sign sum `(1 / √N_{ki}) ∑_{q : coord q = i} Y_q` for one shot (no offsets). -/
def shotSignSum (k : ℕ) (y : Fin (P.S_shot k) → Bool) (i : Fin m) : ℝ :=
  (1 / Real.sqrt (P.N_cnt k i : ℝ)) *
    ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k) => P.shotCoord k q = i), signVal (y q)

/-- Normalized sign + cell-midpoint sum `(1 / √N_{ki}) ∑_{q : coord q = i} (Y_q + D'_τ,q)` for one shot. -/
def shotReadoutSum (k : ℕ) (s : P.ShotVal k) (i : Fin m) : ℝ :=
  (1 / Real.sqrt (P.N_cnt k i : ℝ)) *
    ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k) => P.shotCoord k q = i),
      (signVal (s q).1 + cellMidpoint (P.M_shot k q) (s q).2)

/-- Step-`k` reading `y_{ki} = (d_{ki} / (2 u_k B_k)) ∑_{l=1}^{B_k} (Y_{kli} + D'_{kli})`. -/
def stepReadout (k : Fin (g * rotStep r γ + 1)) (out : P.StepOut k.val) (i : Fin m) : ℝ :=
  (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ))) *
    ∑ l : Fin (P.B_nat k.val), P.shotReadoutSum k.val (out l) i

/-- Extract the past step readings `y_{<k}` from a step-level prefix `h : DepPrefix P.StepOut k`. -/
def yPastOfPrefix {k : ℕ} (hk : k ≤ g * rotStep r γ + 1) (h : DepPrefix P.StepOut k) :
    Fin k → Fin m → ℝ :=
  fun j i => P.stepReadout ⟨j.val, by omega⟩ (depGet j.val j.isLt h) i

/-- Extract step `k`'s reading `y_k` from a full transcript `h : DepPrefix P.StepOut (T + 1)`. -/
def yOf (h : DepPrefix P.StepOut (g * rotStep r γ + 1))
    (k : Fin (g * rotStep r γ + 1)) (i : Fin m) : ℝ :=
  P.stepReadout k (depGet k.val k.isLt h) i

/-- Extract past readings `y_{<k}` from a full transcript `h : DepPrefix P.StepOut (T + 1)`. -/
def yPastOf (h : DepPrefix P.StepOut (g * rotStep r γ + 1))
    (k : Fin (g * rotStep r γ + 1)) : Fin k.val → Fin m → ℝ :=
  fun j i => P.yOf h ⟨j.val, by omega⟩ i

lemma yPastOfPrefix_take {n k : ℕ} (hk : k ≤ n) (hn : n ≤ g * rotStep r γ + 1)
    (h : DepPrefix P.StepOut n) :
    P.yPastOfPrefix (le_trans hk hn) (depTake k hk h) =
      fun j i => P.stepReadout ⟨j.val, by omega⟩ (depGet j.val (lt_of_lt_of_le j.isLt hk) h) i := by
  funext j i; unfold yPastOfPrefix; rw [depGet_depTake j.val j.isLt hk h]

/-- Single-shot sign-and-cell distribution: draw `y ~ Q` and independent uniform cells in `Fin (M_shot k q)`. -/
def oneShotDist (k : ℕ) (Q : ProbDistribution (Fin (P.S_shot k) → Bool)) :
    ProbDistribution (P.ShotVal k) :=
  ProbDistribution.mk'
    (fun s => (Q (fun q => (s q).1) : ℝ) * ∏ q : Fin (P.S_shot k), (1 / (P.M_shot k q : ℝ)))
    (fun s => mul_nonneg (prob_nonneg Q _) (Finset.prod_nonneg fun q _ => by positivity))
    (by
      let e : (Fin (P.S_shot k) → Bool) × (∀ q : Fin (P.S_shot k), Fin (P.M_shot k q)) ≃ P.ShotVal k :=
        { toFun := fun p q => (p.1 q, p.2 q)
          invFun := fun s => (fun q => (s q).1, fun q => (s q).2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      dsimp only [e, Equiv.coe_fn_mk]
      simp_rw [← Finset.mul_sum]
      have hcell : ∑ _c : (∀ q : Fin (P.S_shot k), Fin (P.M_shot k q)),
            ∏ q : Fin (P.S_shot k), (1 / (P.M_shot k q : ℝ)) = 1 := by
        rw [← Fintype.prod_sum (fun (q : Fin (P.S_shot k)) (_ : Fin (P.M_shot k q)) => (1 / (P.M_shot k q : ℝ)))]
        refine Finset.prod_eq_one fun q _ => ?_
        have hpos : (0 : ℝ) < (P.M_shot k q : ℝ) := Nat.cast_pos.mpr (P.hM_shot k q)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hpos.ne']
      simp_rw [hcell, mul_one]
      exact Q.normalized)

lemma probExpect_oneShotDist_sign (k : ℕ) (Q : ProbDistribution (Fin (P.S_shot k) → Bool))
    (f : (Fin (P.S_shot k) → Bool) → ℝ) :
    probExpect (P.oneShotDist k Q) (fun s => f (fun q => (s q).1)) = probExpect Q f := by
  let e : (Fin (P.S_shot k) → Bool) × (∀ q : Fin (P.S_shot k), Fin (P.M_shot k q)) ≃ P.ShotVal k :=
    { toFun := fun p q => (p.1 q, p.2 q)
      invFun := fun s => (fun q => (s q).1, fun q => (s q).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  unfold probExpect
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  dsimp only [e, Equiv.coe_fn_mk]
  refine Finset.sum_congr rfl fun y _ => ?_
  change ∑ _c : (∀ q : Fin (P.S_shot k), Fin (P.M_shot k q)),
      ((Q y : ℝ) * ∏ q : Fin (P.S_shot k), (1 / (P.M_shot k q : ℝ))) * f y =
    (Q y : ℝ) * f y
  have hpull : ∑ _c : (∀ q : Fin (P.S_shot k), Fin (P.M_shot k q)),
      ((Q y : ℝ) * ∏ q : Fin (P.S_shot k), (1 / (P.M_shot k q : ℝ))) * f y =
      ((Q y : ℝ) * f y) * ∑ _c : (∀ q : Fin (P.S_shot k), Fin (P.M_shot k q)),
        ∏ q : Fin (P.S_shot k), (1 / (P.M_shot k q : ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hpull]
  have h1 : ∑ _c : (∀ q : Fin (P.S_shot k), Fin (P.M_shot k q)),
        ∏ q : Fin (P.S_shot k), (1 / (P.M_shot k q : ℝ)) = 1 := by
    rw [← Fintype.prod_sum (fun (q : Fin (P.S_shot k)) (_ : Fin (P.M_shot k q)) => (1 / (P.M_shot k q : ℝ)))]
    refine Finset.prod_eq_one fun q _ => ?_
    have hpos : (0 : ℝ) < (P.M_shot k q : ℝ) := Nat.cast_pos.mpr (P.hM_shot k q)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hpos.ne']
  rw [h1, mul_one]

lemma probExpect_oneShotDist_cellMidpoint (k : ℕ) (Q : ProbDistribution (Fin (P.S_shot k) → Bool))
    (q₀ : Fin (P.S_shot k)) :
    probExpect (P.oneShotDist k Q) (fun s => cellMidpoint (P.M_shot k q₀) (s q₀).2) = 0 := by
  let e : (Fin (P.S_shot k) → Bool) × (∀ q : Fin (P.S_shot k), Fin (P.M_shot k q)) ≃ P.ShotVal k :=
    { toFun := fun p q => (p.1 q, p.2 q)
      invFun := fun s => (fun q => (s q).1, fun q => (s q).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  unfold probExpect
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  dsimp only [e, Equiv.coe_fn_mk]
  refine Finset.sum_eq_zero fun y _ => ?_
  have hpull : ∑ c : (∀ q : Fin (P.S_shot k), Fin (P.M_shot k q)),
        ((Q y : ℝ) * ∏ q : Fin (P.S_shot k), (1 / (P.M_shot k q : ℝ))) *
          cellMidpoint (P.M_shot k q₀) (c q₀) =
      (Q y : ℝ) * ∏ q : Fin (P.S_shot k),
        ∑ c_q : Fin (P.M_shot k q),
          (1 / (P.M_shot k q : ℝ)) * (if hq : q = q₀ then cellMidpoint (P.M_shot k q₀) (hq ▸ c_q) else 1) := by
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hprod_one : ∏ q : Fin (P.S_shot k),
          (if hq : q = q₀ then cellMidpoint (P.M_shot k q₀) (hq ▸ c q) else 1) =
        cellMidpoint (P.M_shot k q₀) (c q₀) := by
      rw [Finset.prod_eq_single q₀]
      · simp
      · intro q _ hq; simp [hq]
      · simp
    have hrew : ∏ q : Fin (P.S_shot k),
          ((1 / (P.M_shot k q : ℝ)) *
            if hq : q = q₀ then cellMidpoint (P.M_shot k q₀) (hq ▸ c q) else 1) =
        (∏ q : Fin (P.S_shot k), (1 / (P.M_shot k q : ℝ))) * cellMidpoint (P.M_shot k q₀) (c q₀) := by
      rw [Finset.prod_mul_distrib, hprod_one]
    rw [hrew]; ring
  change ∑ c : (∀ q : Fin (P.S_shot k), Fin (P.M_shot k q)),
      ((Q y : ℝ) * ∏ q : Fin (P.S_shot k), (1 / (P.M_shot k q : ℝ))) *
        cellMidpoint (P.M_shot k q₀) (c q₀) = 0
  rw [hpull]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ q₀) ?_)
  simp only [↓reduceDIte, ← Finset.mul_sum]
  exact cellMidpoint_avg_zero (P.hM_shot k q₀)

/-- Step-`k` transition kernel of Protocol C.2: draw `B_k` independent shots from `oneShotDist (shotLaw k y_past)`. -/
def stepKernel (k : ℕ) (h : DepPrefix P.StepOut k) : ProbDistribution (P.StepOut k) :=
  if hk : k < g * rotStep r γ + 1 then
    probProdPi (fun _ : Fin (P.B_nat k) => P.oneShotDist k (P.shotLaw ⟨k, hk⟩ (P.yPastOfPrefix (Nat.le_of_lt hk) h)))
  else
    probProdPi (fun _ : Fin (P.B_nat k) =>
      P.oneShotDist k (ProbDistribution.constant (fun _ => false)))

/-- Exact Protocol C.2 joint probability distribution over all `T + 1` steps. -/
def stepLaw : ProbDistribution (DepPrefix P.StepOut (g * rotStep r γ + 1)) :=
  depPathLaw P.stepKernel (g * rotStep r γ + 1)

/-- Conditional mean `h^{(k)}_i = E[y_{ki} | past]` at step `k`. -/
def hVal (k : Fin (g * rotStep r γ + 1)) (y_past : Fin k.val → Fin m → ℝ) (i : Fin m) : ℝ :=
  (P.d_mult k i / (2 * P.u k)) * probExpect (P.shotLaw k y_past) (fun y => P.shotSignSum k.val y i)

/-- Final-row probability weights `π_j = (p_j)_g / L` on the circular rotation schedule. -/
def piWeight (j : Fin (g * rotStep r γ + 1)) : ℝ :=
  let _ := P
  rotp r g γ j ⟨g, Nat.lt_succ_self g⟩ /
    rotP r g γ ⟨g * rotStep r γ, Nat.lt_succ_self _⟩ ⟨g, Nat.lt_succ_self g⟩

/-- `π`-averaged conditional readout mean `hBar_i = ∑_{j > 0} π_j h^{(j)}_i`. -/
def hBar (h : DepPrefix P.StepOut (g * rotStep r γ + 1)) (i : Fin m) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (g * rotStep r γ + 1) => 0 < j.val),
    P.piWeight j * P.hVal j (P.yPastOf h j) i

/-- Final estimator `ĥ_i = ∑_{j > 0} (π_j / (2 u_* B)) ∑_{l=1}^B Y_{jli}` (no offsets, `sec_estimator.tex:166`). -/
def hHat (u_star : ℝ) (h : DepPrefix P.StepOut (g * rotStep r γ + 1)) (i : Fin m) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (g * rotStep r γ + 1) => 0 < j.val),
    (P.piWeight j / (2 * u_star * (B : ℝ))) *
      ∑ l : Fin (P.B_nat j.val), P.shotSignSum j.val (fun q => (depGet j.val j.isLt h l q).1) i

/-! ### Bit-Level Flattening & Exact Coupling to `pub × uniformSigns K` -/

/-- Number of bits at step `k`. -/
def stepBits (k : ℕ) : ℕ := P.B_nat k * P.S_shot k

/-- Cumulative bit offset before step `k`. -/
def stepStart (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, P.stepBits j

/-- Total number of bits across all `T + 1` steps of Protocol C.2. -/
abbrev totalBits : ℕ := P.stepStart (g * rotStep r γ + 1)

lemma stepStart_zero : P.stepStart 0 = 0 := rfl

lemma stepStart_succ (k : ℕ) : P.stepStart (k + 1) = P.stepStart k + P.stepBits k :=
  Finset.sum_range_succ _ k

lemma stepStart_mono : Monotone P.stepStart := by
  intro a b hab
  unfold stepStart
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun _ _ _ => Nat.zero_le _)

lemma bitIdx_lt {k : Fin (g * rotStep r γ + 1)} (l : Fin (P.B_nat k.val)) (q : Fin (P.S_shot k.val)) :
    P.stepStart k.val + l.val * P.S_shot k.val + q.val < P.totalBits := by
  have h1 : l.val * P.S_shot k.val + q.val < P.stepBits k.val := by
    unfold stepBits
    have hl : l.val + 1 ≤ P.B_nat k.val := l.isLt
    have hmul : (l.val + 1) * P.S_shot k.val ≤ P.B_nat k.val * P.S_shot k.val :=
      Nat.mul_le_mul_right _ hl
    have hadd : (l.val + 1) * P.S_shot k.val = l.val * P.S_shot k.val + P.S_shot k.val := by ring
    omega
  have h2 : P.stepStart (k.val + 1) ≤ P.totalBits := P.stepStart_mono k.isLt
  rw [P.stepStart_succ] at h2
  omega

/-- Global bit index of step `k`, shot `l`, slot `q`. -/
def bitIdx (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val)) (q : Fin (P.S_shot k.val)) :
    Fin P.totalBits :=
  ⟨P.stepStart k.val + l.val * P.S_shot k.val + q.val, P.bitIdx_lt l q⟩

lemma exists_step_of_lt_stepStart :
    ∀ (n a : ℕ), a < P.stepStart n → ∃ k < n, P.stepStart k ≤ a ∧ a < P.stepStart (k + 1)
  | 0, a, ha => by simp [stepStart] at ha
  | n + 1, a, ha => by
    by_cases h : a < P.stepStart n
    · rcases exists_step_of_lt_stepStart n a h with ⟨k, hk, h1, h2⟩
      exact ⟨k, by omega, h1, h2⟩
    · exact ⟨n, Nat.lt_succ_self n, by omega, ha⟩

lemma unique_step_of_bounds {k₁ k₂ a : ℕ}
    (h1 : P.stepStart k₁ ≤ a) (h1' : a < P.stepStart (k₁ + 1))
    (h2 : P.stepStart k₂ ≤ a) (h2' : a < P.stepStart (k₂ + 1)) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := P.stepStart_mono (show k₁ + 1 ≤ k₂ by omega); omega
  · have := P.stepStart_mono (show k₂ + 1 ≤ k₁ by omega); omega

/-- Step index `k` of global bit `a : Fin P.totalBits`. -/
def bitStep (a : Fin P.totalBits) : Fin (g * rotStep r γ + 1) :=
  let h := Classical.choose (P.exists_step_of_lt_stepStart (g * rotStep r γ + 1) a.val a.isLt)
  ⟨h, (Classical.choose_spec (P.exists_step_of_lt_stepStart (g * rotStep r γ + 1) a.val a.isLt)).1⟩

lemma bitStep_spec (a : Fin P.totalBits) :
    P.stepStart (P.bitStep a).val ≤ a.val ∧ a.val < P.stepStart ((P.bitStep a).val + 1) :=
  (Classical.choose_spec (P.exists_step_of_lt_stepStart (g * rotStep r γ + 1) a.val a.isLt)).2

lemma bitStep_S_pos (a : Fin P.totalBits) : 0 < P.S_shot (P.bitStep a).val := by
  have h := P.bitStep_spec a
  rw [P.stepStart_succ] at h
  unfold stepBits at h
  by_contra h0
  have : P.S_shot (P.bitStep a).val = 0 := by omega
  rw [this, mul_zero] at h; omega

/-- Shot index `l` of global bit `a : Fin P.totalBits`. -/
def bitShot (a : Fin P.totalBits) : Fin (P.B_nat (P.bitStep a).val) :=
  ⟨(a.val - P.stepStart (P.bitStep a).val) / P.S_shot (P.bitStep a).val, by
    have h := P.bitStep_spec a
    rw [P.stepStart_succ] at h
    unfold stepBits at h
    have hmul := Nat.mul_comm (P.B_nat (P.bitStep a).val) (P.S_shot (P.bitStep a).val)
    exact Nat.div_lt_of_lt_mul (by omega)⟩

/-- Slot index `q` within the shot of global bit `a : Fin P.totalBits`. -/
def bitPos (a : Fin P.totalBits) : Fin (P.S_shot (P.bitStep a).val) :=
  ⟨(a.val - P.stepStart (P.bitStep a).val) % P.S_shot (P.bitStep a).val,
    Nat.mod_lt _ (P.bitStep_S_pos a)⟩

/-- Coordinate `i : Fin m` of global bit `a : Fin P.totalBits`. -/
def bitCoord (a : Fin P.totalBits) : Fin m := P.shotCoord (P.bitStep a).val (P.bitPos a)

lemma bitIdx_eta (a : Fin P.totalBits) : P.bitIdx (P.bitStep a) (P.bitShot a) (P.bitPos a) = a := by
  apply Fin.ext
  have h := P.bitStep_spec a
  dsimp only [bitIdx, bitShot, bitPos]
  have hdiv := Nat.div_add_mod (a.val - P.stepStart (P.bitStep a).val) (P.S_shot (P.bitStep a).val)
  rw [mul_comm] at hdiv; omega

lemma bitStep_bitIdx (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val)) (q : Fin (P.S_shot k.val)) :
    P.bitStep (P.bitIdx k l q) = k := by
  apply Fin.ext
  have hs := P.bitStep_spec (P.bitIdx k l q)
  have hl_lt : l.val * P.S_shot k.val + q.val < P.stepBits k.val := by
    unfold stepBits
    have hl : l.val + 1 ≤ P.B_nat k.val := l.isLt
    have hmul := Nat.mul_le_mul_right (P.S_shot k.val) hl
    have : (l.val + 1) * P.S_shot k.val = l.val * P.S_shot k.val + P.S_shot k.val := by ring
    omega
  refine P.unique_step_of_bounds hs.1 hs.2 (by dsimp [bitIdx]; omega) ?_
  rw [P.stepStart_succ]; dsimp [bitIdx]; omega

lemma bitShot_bitIdx_val (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val)) (q : Fin (P.S_shot k.val)) :
    (P.bitShot (P.bitIdx k l q)).val = l.val := by
  have hk := P.bitStep_bitIdx k l q
  dsimp only [bitShot]; rw [hk]; dsimp only [bitIdx]
  have hsub : P.stepStart k.val + l.val * P.S_shot k.val + q.val - P.stepStart k.val =
      q.val + P.S_shot k.val * l.val := by ring_nf; omega
  rw [hsub, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (fun h0 => by have := q.isLt; omega)),
    Nat.div_eq_of_lt q.isLt, zero_add]

lemma bitPos_bitIdx_val (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val)) (q : Fin (P.S_shot k.val)) :
    (P.bitPos (P.bitIdx k l q)).val = q.val := by
  have hk := P.bitStep_bitIdx k l q
  dsimp only [bitPos]; rw [hk]; dsimp only [bitIdx]
  have hsub : P.stepStart k.val + l.val * P.S_shot k.val + q.val - P.stepStart k.val =
      q.val + P.S_shot k.val * l.val := by ring_nf; omega
  rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.isLt]

lemma bitCoord_bitIdx (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val)) (q : Fin (P.S_shot k.val)) :
    P.bitCoord (P.bitIdx k l q) = P.shotCoord k.val q := by
  unfold bitCoord
  have hgen : ∀ (k' : Fin (g * rotStep r γ + 1)) (q' : Fin (P.S_shot k'.val)),
      k' = k → q'.val = q.val → P.shotCoord k'.val q' = P.shotCoord k.val q := by
    intro k' q' hk' hq'; subst hk'; congr 1; exact Fin.ext hq'
  exact hgen _ _ (P.bitStep_bitIdx k l q) (P.bitPos_bitIdx_val k l q)

/-- Flattened cell count `M_flat a` at global bit `a`. -/
def M_flat (a : ℕ) : ℕ :=
  if ha : a < P.totalBits then P.M_shot (P.bitStep ⟨a, ha⟩).val (P.bitPos ⟨a, ha⟩) else 1

lemma hM_flat (a : ℕ) : 0 < P.M_flat a := by
  unfold M_flat; split_ifs with ha
  · exact P.hM_shot _ _
  · exact Nat.zero_lt_one

lemma M_flat_bitIdx (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val)) (q : Fin (P.S_shot k.val)) :
    P.M_flat (P.bitIdx k l q).val = P.M_shot k.val q := by
  unfold M_flat
  simp only [(P.bitIdx k l q).isLt, ↓reduceDIte]
  have hgen : ∀ (k' : Fin (g * rotStep r γ + 1)) (q' : Fin (P.S_shot k'.val)),
      k' = k → q'.val = q.val → P.M_shot k'.val q' = P.M_shot k.val q := by
    intro k' q' hk' hq'; subst hk'; congr 1; exact Fin.ext hq'
  exact hgen _ _ (P.bitStep_bitIdx k l q) (P.bitPos_bitIdx_val k l q)

/-- Extract step `k`'s outcome from any bit-level prefix of length `n ≥ stepStart (k + 1)`. -/
def extractStepOut {n : ℕ} (k : Fin (g * rotStep r γ + 1)) (hk : P.stepStart (k.val + 1) ≤ n)
    (h : DepPrefix (BitCellOut P.M_flat) n) : P.StepOut k.val :=
  fun l q =>
    let a := P.bitIdx k l q
    have ha_lt : a.val < n := by
      have h1 : l.val * P.S_shot k.val + q.val < P.stepBits k.val := by
        unfold stepBits
        have hq := q.isLt
        have hl : (l.val + 1) * P.S_shot k.val ≤ P.B_nat k.val * P.S_shot k.val :=
          Nat.mul_le_mul_right (P.S_shot k.val) l.isLt
        have : (l.val + 1) * P.S_shot k.val = l.val * P.S_shot k.val + P.S_shot k.val := by ring
        omega
      have h2 := P.stepStart_succ k.val
      dsimp only [a, bitIdx]; omega
    let yc := depGet a.val ha_lt h
    (yc.1, Fin.cast (P.M_flat_bitIdx k l q) yc.2)

/-- Extract step-level prefix `DepPrefix P.StepOut n` from bit-level prefix `DepPrefix (BitCellOut M_flat) (stepStart n)`. -/
def bitToStepPrefix : ∀ (n : ℕ), n ≤ g * rotStep r γ + 1 →
    DepPrefix (BitCellOut P.M_flat) (P.stepStart n) → DepPrefix P.StepOut n
  | 0, _, _ => ()
  | n + 1, hn, h =>
    (bitToStepPrefix n (Nat.le_of_lt hn) (depTake (P.stepStart n) (P.stepStart_mono (Nat.le_succ n)) h),
     P.extractStepOut ⟨n, hn⟩ le_rfl h)

lemma depGet_bitToStepPrefix :
    ∀ {n : ℕ} (hn : n ≤ g * rotStep r γ + 1) (j : ℕ) (hj : j < n)
      (h : DepPrefix (BitCellOut P.M_flat) (P.stepStart n)),
      depGet j hj (P.bitToStepPrefix n hn h) =
        P.extractStepOut ⟨j, by omega⟩ (P.stepStart_mono hj) h
  | 0, _, _, hj, _ => by omega
  | n + 1, hn, j, hj, h => by
    by_cases hjn : j = n
    · subst hjn
      dsimp only [bitToStepPrefix]
      rw [depGet_succ_eq]
    · dsimp only [bitToStepPrefix]
      rw [depGet_succ_ne j hj hjn, depGet_bitToStepPrefix (Nat.le_of_lt hn) j (by omega)]
      funext l q
      unfold extractStepOut
      simp only [depGet_depTake]

lemma bitToStepPrefix_take :
    ∀ {n m : ℕ} (hm : m ≤ n) (hn : n ≤ g * rotStep r γ + 1)
      (h : DepPrefix (BitCellOut P.M_flat) (P.stepStart n)),
      depTake m hm (P.bitToStepPrefix n hn h) =
        P.bitToStepPrefix m (le_trans hm hn) (depTake (P.stepStart m) (P.stepStart_mono hm) h)
  | 0, m, hm, _, _ => by
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | n + 1, m, hm, hn, h => by
    by_cases hmn : m = n + 1
    · subst hmn; rw [depTake_succ_eq, depTake_self]
    · dsimp only [bitToStepPrefix]
      rw [depTake_succ_ne m hm hmn, bitToStepPrefix_take (by omega) (Nat.le_of_lt hn), depTake_depTake]

/-- Inverse map from `DepPrefix P.StepOut (T + 1)` to `DepPrefix (BitCellOut M_flat) K`. -/
def stepToBitPrefix (h : DepPrefix P.StepOut (g * rotStep r γ + 1)) :
    ∀ (m : ℕ), m ≤ P.totalBits → DepPrefix (BitCellOut P.M_flat) m
  | 0, _ => ()
  | m + 1, hm =>
    let a : Fin P.totalBits := ⟨m, hm⟩
    let k := P.bitStep a
    let l := P.bitShot a
    let q := P.bitPos a
    let yc := depGet k.val k.isLt h l q
    have hM_eq : P.M_shot k.val q = P.M_flat m := by
      have hmlt : m < P.totalBits := hm
      unfold M_flat; simp only [hmlt, ↓reduceDIte]; rfl
    (stepToBitPrefix h m (Nat.le_of_lt hm), (yc.1, Fin.cast hM_eq yc.2))

lemma depGet_stepToBitPrefix (h : DepPrefix P.StepOut (g * rotStep r γ + 1)) :
    ∀ {m : ℕ} (hm : m ≤ P.totalBits) (j : ℕ) (hj : j < m),
      let a : Fin P.totalBits := ⟨j, lt_of_lt_of_le hj hm⟩
      let yc := depGet (P.bitStep a).val (P.bitStep a).isLt h (P.bitShot a) (P.bitPos a)
      depGet j hj (P.stepToBitPrefix h m hm) =
        (yc.1, Fin.cast (by unfold M_flat; simp [a.isLt, a]) yc.2)
  | 0, _, _, hj => by omega
  | m + 1, hm, j, hj => by
    by_cases hjm : j = m
    · subst hjm; dsimp only [stepToBitPrefix]; rw [depGet_succ_eq]
    · dsimp only [stepToBitPrefix]
      rw [depGet_succ_ne j hj hjm]
      exact depGet_stepToBitPrefix h (Nat.le_of_lt hm) j (by omega)

lemma depPrefix_ext {α : ℕ → Type} :
    ∀ {n : ℕ} {h₁ h₂ : DepPrefix α n},
      (∀ j (hj : j < n), depGet j hj h₁ = depGet j hj h₂) → h₁ = h₂
  | 0, (), (), _ => rfl
  | n + 1, (h₁, a₁), (h₂, a₂), hall => by
    have ha : a₁ = a₂ := by
      have := hall n (Nat.lt_succ_self n)
      rwa [depGet_succ_eq, depGet_succ_eq] at this
    have hh : h₁ = h₂ := depPrefix_ext fun j hj => by
      have := hall j (Nat.lt_succ_of_lt hj)
      rwa [depGet_succ_ne j _ (Nat.ne_of_lt hj), depGet_succ_ne j _ (Nat.ne_of_lt hj)] at this
    rw [hh, ha]

/-- Exact bijection `bitToStepEquiv : DepPrefix (BitCellOut M_flat) totalBits ≃ DepPrefix StepOut (T + 1)`. -/
def bitToStepEquiv :
    DepPrefix (BitCellOut P.M_flat) P.totalBits ≃ DepPrefix P.StepOut (g * rotStep r γ + 1) where
  toFun := P.bitToStepPrefix (g * rotStep r γ + 1) le_rfl
  invFun := fun h => P.stepToBitPrefix h P.totalBits le_rfl
  left_inv := fun h => by
    refine depPrefix_ext fun j hj => ?_
    rw [P.depGet_stepToBitPrefix _ le_rfl j hj]
    let a : Fin P.totalBits := ⟨j, hj⟩
    rw [P.depGet_bitToStepPrefix le_rfl (P.bitStep a).val (P.bitStep a).isLt h]
    unfold extractStepOut
    have heta : P.bitIdx (P.bitStep a) (P.bitShot a) (P.bitPos a) = a := P.bitIdx_eta a
    have hval : (P.bitIdx (P.bitStep a) (P.bitShot a) (P.bitPos a)).val = j := congrArg Fin.val heta
    ext
    · dsimp only
      have : ∀ (x y : ℕ) (hx : x < P.totalBits) (hy : y < P.totalBits), x = y →
          (depGet x hx h).1 = (depGet y hy h).1 := fun x y hx hy hxy => by subst hxy; rfl
      exact this _ j _ hj hval
    · simp only [Fin.val_cast]
      have : ∀ (x y : ℕ) (hx : x < P.totalBits) (hy : y < P.totalBits), x = y →
          (depGet x hx h).2.val = (depGet y hy h).2.val := fun x y hx hy hxy => by subst hxy; rfl
      exact this _ j _ hj hval
  right_inv := fun h => by
    refine depPrefix_ext fun k hk => ?_
    dsimp only
    rw [P.depGet_bitToStepPrefix le_rfl k hk]
    funext l q
    unfold extractStepOut
    dsimp only
    rw [P.depGet_stepToBitPrefix h le_rfl]
    have hstep := P.bitStep_bitIdx ⟨k, hk⟩ l q
    have hshot := P.bitShot_bitIdx_val ⟨k, hk⟩ l q
    have hpos := P.bitPos_bitIdx_val ⟨k, hk⟩ l q
    have heq_step : ∀ (k' : Fin (g * rotStep r γ + 1)) (l' : Fin (P.B_nat k'.val)) (q' : Fin (P.S_shot k'.val)),
        k' = ⟨k, hk⟩ → l'.val = l.val → q'.val = q.val →
        (depGet k'.val k'.isLt h l' q').1 = (depGet k hk h l q).1 ∧
        (depGet k'.val k'.isLt h l' q').2.val = (depGet k hk h l q).2.val := by
      intro k' l' q' hk' hl' hq'; subst hk'
      have : l' = l := Fin.ext hl'
      have : q' = q := Fin.ext hq'
      subst this; subst ‹l' = l›; exact ⟨rfl, rfl⟩
    have hres := heq_step _ _ _ hstep hshot hpos
    exact Prod.ext hres.1 (Fin.ext (by simp [hres.2]))

/-- Bit-level conditional mean `μ_flat a h_a` given bit-level prefix `h_a` of length `a`:
    extracts `y_past` from steps `< k` and the prefix of earlier signs within the current shot `l`. -/
def muFlat (a : ℕ) (h : DepPrefix (BitCellOut P.M_flat) a) : ℝ :=
  if ha : a < P.totalBits then
    let af : Fin P.totalBits := ⟨a, ha⟩
    let k := P.bitStep af
    let l := P.bitShot af
    let q := P.bitPos af
    have hk_le : P.stepStart k.val ≤ a := (P.bitStep_spec af).1
    let h_step := P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt) (depTake (P.stepStart k.val) hk_le h)
    let Q := P.shotLaw k (P.yPastOfPrefix (Nat.le_of_lt k.isLt) h_step)
    let pre : Fin q.val → Bool := fun t =>
      (depGet (P.stepStart k.val + l.val * P.S_shot k.val + t.val) (by
        have hdiv := Nat.div_add_mod (a - P.stepStart k.val) (P.S_shot k.val)
        rw [Nat.mul_comm (P.S_shot k.val)] at hdiv
        have ht := t.isLt
        dsimp only [l, q, bitShot, bitPos, k, af] at hk_le hdiv ht ⊢; omega) h).1
    signPrefMean Q q.isLt pre
  else 0

lemma hmuFlat (a : ℕ) (h : DepPrefix (BitCellOut P.M_flat) a) :
    -1 ≤ P.muFlat a h ∧ P.muFlat a h ≤ 1 := by
  unfold muFlat; split_ifs with ha
  · exact signPrefMean_bounds _ _ _
  · norm_num

/-- Bit-level transition kernel on `BitCellOut P.M_flat`. -/
def bitKernel (a : ℕ) (h : DepPrefix (BitCellOut P.M_flat) a) :
    ProbDistribution (BitCellOut P.M_flat a) :=
  bitCellKernel (P.M_flat a) (P.hM_flat a) (P.muFlat a h) (P.hmuFlat a h).1 (P.hmuFlat a h).2

/-- Exact pointwise probability preservation: `bitLaw totalBits h = stepLaw (bitToStepEquiv h)`! -/
lemma bitLaw_apply_eq_stepLaw (h : DepPrefix (BitCellOut P.M_flat) P.totalBits) :
    (depPathLaw P.bitKernel P.totalBits h : ℝ) = (P.stepLaw (P.bitToStepEquiv h) : ℝ) := by
  rw [depPathLaw_apply_eq_prod P.bitKernel P.totalBits h]
  unfold stepLaw
  rw [depPathLaw_apply_eq_prod P.stepKernel (g * rotStep r γ + 1) (P.bitToStepEquiv h)]
  -- Group `a : Fin totalBits` by `(k, l, q)` via `bitIdx`
  let eTriple : (Σ (k : Fin (g * rotStep r γ + 1)), Fin (P.B_nat k.val) × Fin (P.S_shot k.val)) ≃ Fin P.totalBits :=
    { toFun := fun x => P.bitIdx x.1 x.2.1 x.2.2
      invFun := fun a => ⟨P.bitStep a, (P.bitShot a, P.bitPos a)⟩
      left_inv := fun ⟨k, ⟨l, q⟩⟩ => by
        have hgen : ∀ (k' : Fin (g * rotStep r γ + 1)) (l' : Fin (P.B_nat k'.val)) (q' : Fin (P.S_shot k'.val)),
            k' = k → l'.val = l.val → q'.val = q.val →
            (⟨k', (l', q')⟩ : Σ (k : Fin (g * rotStep r γ + 1)), Fin (P.B_nat k.val) × Fin (P.S_shot k.val)) =
              ⟨k, (l, q)⟩ := by
          intro k' l' q' hk' hl' hq'; subst k'
          exact congrArg
            (fun x => (⟨k, x⟩ : Σ (k : Fin (g * rotStep r γ + 1)), Fin (P.B_nat k.val) × Fin (P.S_shot k.val)))
            (Prod.ext (Fin.ext hl') (Fin.ext hq'))
        exact hgen _ _ _ (P.bitStep_bitIdx k l q) (P.bitShot_bitIdx_val k l q) (P.bitPos_bitIdx_val k l q)
      right_inv := P.bitIdx_eta }
  rw [← Equiv.prod_comp eTriple, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fintype.prod_prod_type]
  -- Evaluate stepKernel at `k`
  unfold stepKernel
  simp only [k.isLt, ↓reduceDIte, probProdPi_apply]
  refine Finset.prod_congr rfl fun l _ => ?_
  -- Evaluate `oneShotDist` via `signPrefMean_chain_prod`!
  let h_step_k := depTake k.val (Nat.le_of_lt k.isLt) (P.bitToStepEquiv h)
  let Q := P.shotLaw k (P.yPastOfPrefix (Nat.le_of_lt k.isLt) h_step_k)
  let y_kl : Fin (P.S_shot k.val) → Bool := fun q => (depGet k.val k.isLt (P.bitToStepEquiv h) l q).1
  have hterm : ∀ q : Fin (P.S_shot k.val),
      let a := P.bitIdx k l q
      (P.bitKernel a.val (depTake a.val (Nat.le_of_lt a.isLt) h) (depGet a.val a.isLt h) : ℝ) =
      ((1 + signVal (y_kl q) * signPrefMean Q q.isLt (fun t : Fin q.val => y_kl ⟨t.val, by omega⟩)) / 2) *
        (1 / (P.M_shot k.val q : ℝ)) := by
    intro q a
    change ((1 + signVal (depGet a.val a.isLt h).1 * P.muFlat a.val (depTake a.val (Nat.le_of_lt a.isLt) h)) / 2) *
      (1 / (P.M_flat a.val : ℝ)) = _
    have hM_eq : P.M_flat a.val = P.M_shot k.val q := P.M_flat_bitIdx k l q
    have hy_eq : (depGet a.val a.isLt h).1 = y_kl q := by
      dsimp only [y_kl, bitToStepEquiv, Equiv.coe_fn_mk]
      rw [P.depGet_bitToStepPrefix le_rfl k.val k.isLt h]; rfl
    have hmu_eq : P.muFlat a.val (depTake a.val (Nat.le_of_lt a.isLt) h) =
        signPrefMean Q q.isLt (fun t : Fin q.val => y_kl ⟨t.val, by omega⟩) := by
      unfold muFlat
      simp only [a.isLt, ↓reduceDIte]
      have hstep_eq : P.bitStep a = k := P.bitStep_bitIdx k l q
      have hshot_eq : (P.bitShot a).val = l.val := P.bitShot_bitIdx_val k l q
      have hpos_eq : (P.bitPos a).val = q.val := P.bitPos_bitIdx_val k l q
      have hgen : ∀ (k' : Fin (g * rotStep r γ + 1)) (l' : Fin (P.B_nat k'.val)) (q' : Fin (P.S_shot k'.val))
          (hk'_le : P.stepStart k'.val ≤ a.val) (ht_lt : ∀ t : Fin q'.val, P.stepStart k'.val + l'.val * P.S_shot k'.val + t.val < a.val),
          k' = k → l'.val = l.val → q'.val = q.val →
          signPrefMean
            (P.shotLaw k' (P.yPastOfPrefix (Nat.le_of_lt k'.isLt)
              (P.bitToStepPrefix k'.val (Nat.le_of_lt k'.isLt)
                (depTake (P.stepStart k'.val) hk'_le (depTake a.val (Nat.le_of_lt a.isLt) h)))))
            q'.isLt
            (fun t : Fin q'.val => (depGet (P.stepStart k'.val + l'.val * P.S_shot k'.val + t.val) (ht_lt t)
              (depTake a.val (Nat.le_of_lt a.isLt) h)).1) =
          signPrefMean Q q.isLt (fun t : Fin q.val => y_kl ⟨t.val, by omega⟩) := by
        intro k' l' q' hk'_le ht_lt hk' hl' hq'
        subst k'
        have hl_fin : l' = l := Fin.ext hl'
        have hq_fin : q' = q := Fin.ext hq'
        subst l'; subst q'
        have hhist_eq : P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt)
            (depTake (P.stepStart k.val) hk'_le (depTake a.val (Nat.le_of_lt a.isLt) h)) = h_step_k := by
          dsimp only [h_step_k, bitToStepEquiv, Equiv.coe_fn_mk]
          rw [depTake_depTake, P.bitToStepPrefix_take (Nat.le_of_lt k.isLt) le_rfl h]
        have hpre_eq : (fun t : Fin q.val => (depGet (P.stepStart k.val + l.val * P.S_shot k.val + t.val) (ht_lt t)
            (depTake a.val (Nat.le_of_lt a.isLt) h)).1) =
            (fun t : Fin q.val => y_kl ⟨t.val, by omega⟩) := by
          funext t
          rw [depGet_depTake]
          dsimp only [y_kl, bitToStepEquiv, Equiv.coe_fn_mk]
          rw [P.depGet_bitToStepPrefix le_rfl k.val k.isLt h]; rfl
        rw [hhist_eq, hpre_eq]
      exact hgen (P.bitStep a) (P.bitShot a) (P.bitPos a) _ _ hstep_eq hshot_eq hpos_eq
    rw [hy_eq, hmu_eq]
    congr 1
    exact congrArg (fun n : ℕ => (1 : ℝ) / (n : ℝ)) hM_eq
  have hprod : ∏ q : Fin (P.S_shot k.val),
      (P.bitKernel (eTriple ⟨k, (l, q)⟩).val
        (depTake (eTriple ⟨k, (l, q)⟩).val (Nat.le_of_lt (eTriple ⟨k, (l, q)⟩).isLt) h)
        (depGet (eTriple ⟨k, (l, q)⟩).val (eTriple ⟨k, (l, q)⟩).isLt h) : ℝ) =
      ∏ q : Fin (P.S_shot k.val),
        (((1 + signVal (y_kl q) * signPrefMean Q q.isLt (fun t : Fin q.val => y_kl ⟨t.val, by omega⟩)) / 2) *
          (1 / (P.M_shot k.val q : ℝ))) :=
    Finset.prod_congr rfl fun q _ => hterm q
  rw [hprod, Finset.prod_mul_distrib, signPrefMean_chain_prod Q y_kl]
  rfl

/-- Exact transfer of expectations from `bitLaw` to Protocol C.2's `stepLaw`! -/
lemma probExpect_bitLaw_eq_stepLaw (F : DepPrefix P.StepOut (g * rotStep r γ + 1) → ℝ) :
    probExpect (depPathLaw P.bitKernel P.totalBits) (fun h => F (P.bitToStepEquiv h)) =
      probExpect P.stepLaw F := by
  unfold probExpect
  rw [← Equiv.sum_comp P.bitToStepEquiv]
  exact Finset.sum_congr rfl fun h _ => by rw [P.bitLaw_apply_eq_stepLaw h]

/-- Single-shot tail expectation under `bitKernel` equals `oneShotDist (shotLaw k y_past)`! -/
lemma depTailExpect_shot (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val))
    (h_m : DepPrefix (BitCellOut P.M_flat) (P.stepStart k.val + l.val * P.S_shot k.val))
    (F : P.ShotVal k.val → ℝ) :
    let m₀ := P.stepStart k.val + l.val * P.S_shot k.val
    let h_step_k := P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt)
      (depTake (P.stepStart k.val) (Nat.le_add_right _ _) h_m)
    let Q := P.shotLaw k (P.yPastOfPrefix (Nat.le_of_lt k.isLt) h_step_k)
    depTailExpect P.bitKernel m₀ (P.S_shot k.val) h_m
      (fun h' => F (fun q =>
        let yc := depGet (m₀ + q.val) (by omega) h'
        (yc.1, Fin.cast (P.M_flat_bitIdx k l q) yc.2))) =
    probExpect (P.oneShotDist k.val Q) F := by
  intro m₀ h_step_k Q
  rw [depTailExpect_eq_sum]
  -- Bijection between extensions `h'` of `h_m` of length `m₀ + S_shot k.val` and `P.ShotVal k.val`!
  let mkExt : P.ShotVal k.val → ∀ d ≤ P.S_shot k.val, DepPrefix (BitCellOut P.M_flat) (m₀ + d) :=
    fun s d => Nat.rec (motive := fun d => d ≤ P.S_shot k.val → DepPrefix (BitCellOut P.M_flat) (m₀ + d))
      (fun _ => h_m)
      (fun d ih hd =>
        let q : Fin (P.S_shot k.val) := ⟨d, hd⟩
        (ih (Nat.le_of_lt hd), ((s q).1, Fin.cast (P.M_flat_bitIdx k l q).symm (s q).2)))
      d
  have hmkExt_take : ∀ s d (hd : d ≤ P.S_shot k.val),
      depTake m₀ (Nat.le_add_right m₀ d) (mkExt s d hd) = h_m := by
    intro s d
    induction d with
    | zero => intro _; exact depTake_self m₀ h_m
    | succ d ih =>
      intro hd; dsimp only [mkExt]
      rw [depTake_succ_ne m₀ (Nat.le_add_right m₀ (d + 1)) (Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_add_right m₀ d)))]
      exact ih (Nat.le_of_lt hd)
  have hmkExt_get : ∀ s d (hd : d ≤ P.S_shot k.val) (t : ℕ) (ht : t < d),
      let q : Fin (P.S_shot k.val) := ⟨t, by omega⟩
      depGet (m₀ + t) (by omega) (mkExt s d hd) =
        ((s q).1, Fin.cast (P.M_flat_bitIdx k l q).symm (s q).2) := by
    intro s d
    induction d with
    | zero => intro _ _ ht; omega
    | succ d ih =>
      intro hd t ht
      by_cases htd : t = d
      · subst htd; dsimp only [mkExt]; rw [depGet_succ_eq]; rfl
      · dsimp only [mkExt]; rw [depGet_succ_ne (m₀ + t) (by omega) (by omega)]
        exact ih (Nat.le_of_lt hd) t (by omega)
  unfold probExpect
  refine Finset.sum_bij (fun h' _ q =>
      let yc := depGet (m₀ + q.val) (by omega) h'
      (yc.1, Fin.cast (P.M_flat_bitIdx k l q) yc.2))
    (fun _ _ => Finset.mem_univ _)
    (fun h₁ hh₁ h₂ hh₂ heq => by
      have ht1 := (Finset.mem_filter.mp hh₁).2
      have ht2 := (Finset.mem_filter.mp hh₂).2
      refine depPrefix_ext fun j hj => ?_
      by_cases hjm : j < m₀
      · rw [← depGet_depTake j hjm (Nat.le_add_right m₀ _) h₁, ht1,
          ← depGet_depTake j hjm (Nat.le_add_right m₀ _) h₂, ht2]
      · let q : Fin (P.S_shot k.val) := ⟨j - m₀, by omega⟩
        have hjq : m₀ + q.val = j := by dsimp only [q]; omega
        have hq := congrFun heq q
        dsimp only at hq
        have hq1 : (depGet (m₀ + q.val) (by omega) h₁).1 = (depGet (m₀ + q.val) (by omega) h₂).1 :=
          congrArg (fun p : Bool × Fin (P.M_shot k.val q) => p.1) hq
        have hq2 : (depGet (m₀ + q.val) (by omega) h₁).2.val = (depGet (m₀ + q.val) (by omega) h₂).2.val :=
          congrArg (fun p : Bool × Fin (P.M_shot k.val q) => p.2.val) hq
        have hrew : ∀ (x y : ℕ) (hx : x < m₀ + P.S_shot k.val) (hy : y < m₀ + P.S_shot k.val), x = y →
            (depGet x hx h₁).1 = (depGet x hx h₂).1 → (depGet x hx h₁).2.val = (depGet x hx h₂).2.val →
            depGet y hy h₁ = depGet y hy h₂ := fun x y hx hy hxy h1 h2 => by
          subst hxy; exact Prod.ext h1 (Fin.ext h2)
        exact hrew (m₀ + q.val) j _ hj hjq hq1 hq2)
    (fun s _ => ⟨mkExt s (P.S_shot k.val) le_rfl,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmkExt_take s _ le_rfl⟩,
      funext fun q => by
        rw [hmkExt_get s _ le_rfl q.val q.isLt]
        exact Prod.ext rfl (Fin.ext (by simp))⟩)
    (fun h' hh' => by
      have htake := (Finset.mem_filter.mp hh').2
      congr 1
      let y_s : Fin (P.S_shot k.val) → Bool := fun q => (depGet (m₀ + q.val) (by omega) h').1
      have hterm : ∀ q : Fin (P.S_shot k.val),
          (P.bitKernel (m₀ + q.val) (depTake (m₀ + q.val) (by omega) h')
            (depGet (m₀ + q.val) (by omega) h') : ℝ) =
          ((1 + signVal (y_s q) * signPrefMean Q q.isLt (fun t : Fin q.val => y_s ⟨t.val, by omega⟩)) / 2) *
            (1 / (P.M_shot k.val q : ℝ)) := by
        intro q
        let a : Fin P.totalBits := P.bitIdx k l q
        have ha_val : a.val = m₀ + q.val := rfl
        have hM_eq : P.M_flat (m₀ + q.val) = P.M_shot k.val q := P.M_flat_bitIdx k l q
        have hmu_eq : P.muFlat (m₀ + q.val) (depTake (m₀ + q.val) (by omega) h') =
            signPrefMean Q q.isLt (fun t : Fin q.val => y_s ⟨t.val, by omega⟩) := by
          unfold muFlat
          have halt : m₀ + q.val < P.totalBits := a.isLt
          simp only [halt, ↓reduceDIte]
          have hstep_eq : P.bitStep a = k := P.bitStep_bitIdx k l q
          have hshot_eq : (P.bitShot a).val = l.val := P.bitShot_bitIdx_val k l q
          have hpos_eq : (P.bitPos a).val = q.val := P.bitPos_bitIdx_val k l q
          have hgen : ∀ (k' : Fin (g * rotStep r γ + 1)) (l' : Fin (P.B_nat k'.val)) (q' : Fin (P.S_shot k'.val))
              (hk'_le : P.stepStart k'.val ≤ m₀ + q.val) (ht_lt : ∀ t : Fin q'.val, P.stepStart k'.val + l'.val * P.S_shot k'.val + t.val < m₀ + q.val),
              k' = k → l'.val = l.val → q'.val = q.val →
              signPrefMean
                (P.shotLaw k' (P.yPastOfPrefix (Nat.le_of_lt k'.isLt)
                  (P.bitToStepPrefix k'.val (Nat.le_of_lt k'.isLt)
                    (depTake (P.stepStart k'.val) hk'_le (depTake (m₀ + q.val) (by omega) h')))))
                q'.isLt
                (fun t : Fin q'.val => (depGet (P.stepStart k'.val + l'.val * P.S_shot k'.val + t.val) (ht_lt t)
                  (depTake (m₀ + q.val) (by omega) h')).1) =
              signPrefMean Q q.isLt (fun t : Fin q.val => y_s ⟨t.val, by omega⟩) := by
            intro k' l' q' hk'_le ht_lt hk' hl' hq'
            subst k'
            have hl_fin : l' = l := Fin.ext hl'
            have hq_fin : q' = q := Fin.ext hq'
            subst l'; subst q'
            have hhist_eq : P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt)
                (depTake (P.stepStart k.val) hk'_le (depTake (m₀ + q.val) (by omega) h')) = h_step_k := by
              dsimp only [h_step_k]
              rw [depTake_depTake, ← htake, depTake_depTake]
            have hpre_eq : (fun t : Fin q.val => (depGet (P.stepStart k.val + l.val * P.S_shot k.val + t.val) (ht_lt t)
                (depTake (m₀ + q.val) (by omega) h')).1) =
                (fun t : Fin q.val => y_s ⟨t.val, by omega⟩) := by
              funext t; rw [depGet_depTake]
            rw [hhist_eq, hpre_eq]
          exact hgen (P.bitStep a) (P.bitShot a) (P.bitPos a) _ _ hstep_eq hshot_eq hpos_eq
        change ((1 + signVal (depGet (m₀ + q.val) (by omega) h').1 *
          P.muFlat (m₀ + q.val) (depTake (m₀ + q.val) (by omega) h')) / 2) *
          (1 / (P.M_flat (m₀ + q.val) : ℝ)) = _
        rw [hmu_eq]
        congr 1
        exact congrArg (fun n : ℕ => (1 : ℝ) / (n : ℝ)) hM_eq
      rw [Finset.prod_congr rfl fun q _ => hterm q, Finset.prod_mul_distrib, signPrefMean_chain_prod Q y_s]
      rfl)

end FeedbackProtocol

/-- Replay option for step `j > 0` in `prop_feedback_rates_general`:
    either Option (i) (uniform-stop Hamiltonian evolution `H₀ + ∑_i ((32 ξ_j² / γ) ĉ_i) T_i + α(ĉ) I`)
    or Option (ii) (discrete stop distribution with uniform Holevo bound). -/
inductive StepReplayOption (j_val m : ℕ) (ξ_j γ : ℝ)
    (d_rep : Type) [Fintype d_rep] [DecidableEq d_rep] where
  | field (σ₀ : MState d_rep) (H₀ : HermitianMat d_rep ℂ)
          (T_op : Fin m → HermitianMat d_rep ℂ)
          (α : (Fin m → ℝ) → ℝ)
  | holevo (Stop : Type) (instFin : Fintype Stop) (q : @ProbDistribution Stop instFin)
           (τ : Stop → (Fin j_val → Fin m → ℝ) → MState d_rep)
           (T_op : Fin m → HermitianMat d_rep ℂ)

/-- Drift operator `T_op i` of a `StepReplayOption`. -/
def StepReplayOption.driftOp {j_val m : ℕ} {ξ_j γ : ℝ} {d_rep : Type} [Fintype d_rep] [DecidableEq d_rep] :
    StepReplayOption j_val m ξ_j γ d_rep → Fin m → HermitianMat d_rep ℂ
  | .field _ _ T_op _ => T_op
  | .holevo _ _ _ _ T_op => T_op

/-- Convert a `StepReplayOption` into a `ReplayStepSpec K m d_rep` driven by a coupled reading path `y`. -/
def StepReplayOption.toReplayStepSpec {r g K m : ℕ} {γ : ℝ}
    (j : Fin (g * rotStep r γ + 1)) (ξ_j : ℝ)
    {d_rep : Type} [Fintype d_rep] [DecidableEq d_rep]
    (opt : StepReplayOption j.val m ξ_j γ d_rep)
    (y : Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ) :
    ReplayStepSpec K m d_rep :=
  match opt with
  | .field σ₀ H₀ T_op α =>
    ReplayStepSpec.field σ₀ H₀ (32 * ξ_j ^ 2 / γ)
      (fun i s => pathPred (rotp r g γ) (fun k i' => y k i' s) j i)
      T_op
      (fun s => α (pathPred (rotp r g γ) (fun k i' => y k i' s) j))
  | .holevo Stop instFin q τ _ =>
    ReplayStepSpec.holevo Stop instFin q (fun t s => τ t (fun k i => y ⟨k.val, by omega⟩ i s))

/-- Single-step drift-mean and second-moment expectation value for a `StepReplayOption` at fixed `y_past`. -/
def StepReplayOption.avgExpVal {r g m : ℕ} {γ : ℝ}
    (j : Fin (g * rotStep r γ + 1)) (ξ_j : ℝ)
    {d_rep : Type} [Fintype d_rep] [DecidableEq d_rep]
    (opt : StepReplayOption j.val m ξ_j γ d_rep)
    (y_past : Fin j.val → Fin m → ℝ) (A : Matrix d_rep d_rep ℂ) : ℝ :=
  match opt with
  | .field σ₀ H₀ T_op α =>
    let y_ext : Fin (g * rotStep r γ + 1) → Fin m → ℝ :=
      fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
    let cHat := pathPred (rotp r g γ) y_ext j
    let H := H₀ + (∑ i : Fin m, ((32 * ξ_j ^ 2 / γ) * cHat i) • T_op i) + α cHat • (1 : HermitianMat d_rep ℂ)
    ∫ t in (0 : ℝ)..1, ((evolveState H t σ₀).m * A).trace.re
  | .holevo Stop instFin q τ _ =>
    letI := instFin
    ∑ t : Stop, (q t : ℝ) * ((τ t y_past).m * A).trace.re

/-- Required batch multiplier `Λ` for `prop_feedback_rates_general`. -/
def feedbackGeneralLambda (C_noise C_β C_T C_hol : ℝ) : ℝ :=
  let C_z := 3 * (C_noise + 1)
  let C_su := 1 / (16 * (1 + C_β))
  let C_fb := feedbackNoiseConst 4 C_z C_β C_su C_T C_hol
  max 1 ((8192 * (2 * C_fb + Real.sqrt (C_z / 1024))) ^ 2)

/-- Coordinate-flip involution `flipSign a` as an `Equiv` on `SignVec k`. -/
def flipSignEquiv {k : ℕ} (a : Fin k) : SignVec k ≃ SignVec k where
  toFun := flipSign a
  invFun := flipSign a
  left_inv := fun sv => funext fun b => by unfold flipSign; by_cases h : b = a <;> simp [h]
  right_inv := fun sv => funext fun b => by unfold flipSign; by_cases h : b = a <;> simp [h]


end FeedbackRates

end WUP.FeedbackInfo
