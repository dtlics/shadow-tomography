import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import QuantumInfo.Entropy.VonNeumann
import QuantumInfo.Entropy.SSA
import WUP.Foundations
import WUP.WeakMeasurement.Core

/-!
# Pauli Shadow Tomography Core (`WUP.PauliTomography.Core`)

Formalizes the independent core pillars of Appendix E (`sec_pauli_core.tex`,
`app_full_pair.tex`) on genuine `pauliMat` / `pauliHerm` / `pauliCommMatrix` /
`MState` / `POVM` / `Sᵥₙ` / `lem_start_pulse` objects (importing only
`WUP.Foundations` and `WUP.WeakMeasurement.Core`):

1. **Pilot screening, Bell comparison, excess charge, and rescaled ratio bias
   (`sec_pauli_core.tex:12–107`):**
   - Concrete `n`-qubit Bell measurement `bellPOVM n` on `ρ ⊗ᴹ σ` and single-Pauli
     reading `pauliPOVM P` on `ρ`.
   - `pauli_pilot_screening` (`eq:uniform-bi`): deduplication, sign factoring,
     power-of-two/four discretization, direct-reading branch (`M_0 ≤ a^{-2}`),
     Bell pilot `p_i` (`|p_i - b_i^2| ≤ η_0 a^2` except prob `< 2^{-8J}`), and
     post-screening error `< ε` given exact signs.
   - `bell_comparison_charge_tail` (`eq:bell-cal`, `eq:charge-tail`): Bell comparison
     `z_i` on `V(E)` fresh pairs of `ρ ⊗ᴹ σ` and excess charge
     `D_i = (|z_i - b_i m̄_i|^2 / (η_0^2 a^4) - 1)_+` with
     `Pr[D_i > 0] + E[D_i] ≤ 2^{-100 E}`.
   - `rescaled_ratio_bias` (`eq:ratio-charge`, `eq:arc-seed`): rescaled bias bound
     `|(p_i / z_i) h̄_i - b_i| ≤ 4 η_0 a √(1 + D_i)`, zero-charge pass sign and raw
     mean magnitude `≥ φ a / 2`, zero-charge miss drift `≥ a / 3`, and selection
     initial bias `‖β_0‖^2 ≤ 16 η_0^2 a^2 (m + D)`.
2. **Central-Pauli sector dephasing Holevo bound (`sec_pauli_core.tex:121–138`,
   `app_full_pair.tex:28–30`):**
   - `central_pauli_dephasing_holevo`: for any Pauli list with binary anticommutation
     matrix `Γ` of even rank `2d`, dephasing in the joint eigenspaces of central
     products `v ∈ ker Γ` preserves every tested Pauli mean `Tr(𝒟(ρ) P_i) = Tr(ρ P_i)`
     and gives Holevo information `≤ 2 d ln 2` on 1 register (`0` when commuting) and
     `≤ 4 d ln 2` on 2 registers (`central_pauli_dephasing_holevo_two_reg`).
3. **Cold-start step & 4-quarter retry tree (`lem:retry-tree`,
   `sec_pauli_core.tex:157–230`):**
   - `cold_start_pauli_zero_field`: genuine `lem_start_pulse` + Pauli-diagonal channel
     proof at initial strength `t_0 ≤ c_1 min(a 2^{-H}, 1/√m_0)`.
   - `TransitionAttemptSpec` and `lem_retry_tree_of_attempt`: recursive 4-quarter
     retry tree with `f_k = 4^{-k} / 8` induction proving expected misses `≤ Q^{-2} m_0`
     and total copies `≤ 11 N ν^3` (plus `< 9 N ν^3` for the two-copy empirical square
     variant `prop:pair-nocap`).
4. **Weighted-voting run (`prop:pauli-run`, `sec_pauli_core.tex:233–279`):**
   - `RoundSpec` and `prop_pauli_run_of_round`: `T = 16 J / ν` rounds with
     multiplicative weights `w_i = Q^{-2 v_i}`, position counts `r_i = ⌈M_0 w_i / W⌉`
     (`eq:pauli-positions`), abstaining on misses and majority-voting on passes,
     proving copy cap `B_run` (`eq:pauli-copy-cap`) `= O(ε^{-4} J log(2 + d))` and
     list failure probability `≤ 4 * 2^{-8 J}`.
-/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Finset Matrix
open WUP.Foundations WUP.WeakMeasurement
open scoped ComplexOrder Kronecker RealInnerProductSpace

/-! ## 0. Elementary Exponential & Numerical Inequalities -/

/-- `Real.log 2 < 7 / 10`, proved from the 4-term Taylor sum of `exp(7/10)`. -/
lemma log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
  -- Exact rational evaluation of the 4-term partial sum: 1 + 7/10 + 49/200 + 343/6000 = 12013/6000 > 2
  have hval : ∑ i ∈ Finset.range 4, (7 / 10 : ℝ) ^ i / (Nat.factorial i : ℝ) = 12013 / 6000 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  linarith

/-- For every `E ≥ 1`, `6 * exp(-128 * E) ≤ (2 : ℝ) ^ (-(100 * (E : ℝ)))`. -/
lemma six_mul_exp_neg_128_le_two_pow_neg_100 {E : ℕ} (hE : 1 ≤ E) :
    6 * Real.exp (-128 * (E : ℝ)) ≤ (2 : ℝ) ^ (-(100 * (E : ℝ))) := by
  have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
  have hlog2 : Real.log 2 < 7 / 10 := log_two_lt_seven_tenths
  have h6 : (6 : ℝ) ≤ Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
    have hval : ∑ i ∈ Finset.range 4, (2 : ℝ) ^ i / (Nat.factorial i : ℝ) = 19 / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 6 * Real.exp (-128 * (E : ℝ))
      ≤ Real.exp 2 * Real.exp (-128 * (E : ℝ)) :=
        mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
    _ = Real.exp (2 - 128 * (E : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (Real.log 2 * -(100 * (E : ℝ))) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hlog2, hE1]

/-- For every `J ≥ 1` and `M₀ : ℕ` with `2 * M₀ + 2 ≤ 2 ^ J`,
    `2 * M₀ * exp(-20 * J) < (2 : ℝ) ^ (-(8 * (J : ℝ)))`. -/
lemma two_mul_M0_mul_exp_neg_20_lt {M₀ J : ℕ} (hJ : 1 ≤ J) (hMJ : 2 * M₀ + 2 ≤ 2 ^ J) :
    2 * (M₀ : ℝ) * Real.exp (-20 * (J : ℝ)) < (2 : ℝ) ^ (-(8 * (J : ℝ))) := by
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hlog2 : Real.log 2 < 7 / 10 := log_two_lt_seven_tenths
  have h2M0 : 2 * (M₀ : ℝ) < (2 : ℝ) ^ J := by
    have : 2 * M₀ < 2 ^ J := by omega
    exact_mod_cast this
  have h2J_eq : (2 : ℝ) ^ J = Real.exp ((J : ℝ) * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * (M₀ : ℝ) * Real.exp (-20 * (J : ℝ))
      < (2 : ℝ) ^ J * Real.exp (-20 * (J : ℝ)) :=
        mul_lt_mul_of_pos_right h2M0 (Real.exp_pos _)
    _ = Real.exp ((J : ℝ) * Real.log 2 + (-20 * (J : ℝ))) := by rw [h2J_eq, ← Real.exp_add]
    _ ≤ Real.exp (Real.log 2 * -(8 * (J : ℝ))) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hlog2, hJ1]

/-- Discrete layer-cake expectation bound for excess squared error `max 0 (X - 1)` on any finite
    `ProbDistribution` with exponential tail `Pr(X ≥ t) ≤ 2 exp(-C t)` (`C ≥ 128`). -/
lemma probExpect_excess_of_exp_tail {α : Type*} [Fintype α]
    (μ : ProbDistribution α) (X : α → ℝ)
    {C : ℝ} (hC : 1 ≤ C)
    (htail : ∀ t : ℝ, 0 ≤ t → probEvent μ (fun a => t ≤ X a) ≤ 2 * Real.exp (-C * t)) :
    probEvent μ (fun a => 0 < max 0 (X a - 1)) + probExpect μ (fun a => max 0 (X a - 1)) ≤
      (2 + 2 / (1 - Real.exp (-C))) * Real.exp (-C) := by
  have hprob0 : probEvent μ (fun a => 0 < max 0 (X a - 1)) ≤ 2 * Real.exp (-C) := by
    have hsub : probEvent μ (fun a => 0 < max 0 (X a - 1)) ≤ probEvent μ (fun a => 1 ≤ X a) :=
      probEvent_mono μ (fun a ha => by
        rcases lt_max_iff.mp ha with h0 | h1
        · exact absurd h0 (lt_irrefl 0)
        · linarith)
    calc probEvent μ (fun a => 0 < max 0 (X a - 1))
        ≤ probEvent μ (fun a => 1 ≤ X a) := hsub
      _ ≤ 2 * Real.exp (-C * 1) := htail 1 zero_le_one
      _ = 2 * Real.exp (-C) := by rw [mul_one]
  -- Choose an integer upper bound `K` on `X a` over the finite type `α`
  let K : ℕ := ∑ a : α, Nat.ceil (X a)
  have hXK : ∀ a : α, X a ≤ (K : ℝ) := fun a => by
    have h1 : X a ≤ (Nat.ceil (X a) : ℝ) := Nat.le_ceil (X a)
    have h2 : Nat.ceil (X a) ≤ K :=
      Finset.single_le_sum (f := fun b : α => Nat.ceil (X b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have h2' : (Nat.ceil (X a) : ℝ) ≤ (K : ℝ) := by exact_mod_cast h2
    linarith
  -- Pointwise integer layer-cake: `max 0 (X a - 1) ≤ ∑_{k=0}^{K-1} 1_{1 + k ≤ X a}`
  have hpt : ∀ a : α, max 0 (X a - 1) ≤
      ∑ k ∈ Finset.range K, (if (1 + (k : ℝ)) ≤ X a then (1 : ℝ) else 0) := by
    intro a
    by_cases h1 : X a ≤ 1
    · rw [max_eq_left (by linarith)]
      exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
    · push Not at h1
      rw [max_eq_right (by linarith)]
      -- Let `m = Nat.floor (X a - 1)`; since `X a ≤ K`, `m + 1 ≤ K`, and `1 + k ≤ X a` for `k ≤ m`
      set m : ℕ := Nat.floor (X a - 1)
      have hm_le : (m : ℝ) ≤ X a - 1 := Nat.floor_le (by linarith)
      have hm_lt : X a - 1 < (m : ℝ) + 1 := Nat.lt_floor_add_one (X a - 1)
      have hm1_le_K : m + 1 ≤ K := by
        have hK_real : (m : ℝ) + 1 ≤ (K : ℝ) := by linarith [hXK a]
        exact_mod_cast hK_real
      have hsub_sum : ∑ k ∈ Finset.range (m + 1), (1 : ℝ) ≤
          ∑ k ∈ Finset.range K, (if (1 + (k : ℝ)) ≤ X a then (1 : ℝ) else 0) := by
        calc ∑ k ∈ Finset.range (m + 1), (1 : ℝ)
            = ∑ k ∈ Finset.range (m + 1), (if (1 + (k : ℝ)) ≤ X a then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hk_r : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le
              rw [ite_eq_left (by linarith)]
          _ ≤ ∑ k ∈ Finset.range K, (if (1 + (k : ℝ)) ≤ X a then (1 : ℝ) else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm1_le_K)
                (fun k _ _ => by split_ifs <;> norm_num)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at hsub_sum
      linarith
  have hexp_le : probExpect μ (fun a => max 0 (X a - 1)) ≤
      (2 / (1 - Real.exp (-C))) * Real.exp (-C) := by
    have h1 : probExpect μ (fun a => max 0 (X a - 1)) ≤
        ∑ k ∈ Finset.range K, probEvent μ (fun a => 1 + (k : ℝ) ≤ X a) := by
      calc probExpect μ (fun a => max 0 (X a - 1))
          ≤ probExpect μ (fun a => ∑ k ∈ Finset.range K, (if (1 + (k : ℝ)) ≤ X a then (1 : ℝ) else 0)) :=
            probExpect_mono μ hpt
        _ = ∑ k ∈ Finset.range K, probExpect μ (fun a => if (1 + (k : ℝ)) ≤ X a then (1 : ℝ) else 0) := by
            unfold probExpect
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
        _ = ∑ k ∈ Finset.range K, probEvent μ (fun a => 1 + (k : ℝ) ≤ X a) := by
            refine Finset.sum_congr rfl fun k _ => (probEvent_eq_expect μ _).symm
    have h2 : ∑ k ∈ Finset.range K, probEvent μ (fun a => 1 + (k : ℝ) ≤ X a) ≤
        ∑ k ∈ Finset.range K, (2 * Real.exp (-C) * (Real.exp (-C)) ^ k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have ht := htail (1 + (k : ℝ)) (by positivity)
      have heq : Real.exp (-C * (1 + (k : ℝ))) = Real.exp (-C) * (Real.exp (-C)) ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      rw [heq] at ht
      linarith
    have hq_lt1 : Real.exp (-C) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith
    have hq_nn : 0 ≤ Real.exp (-C) := (Real.exp_pos _).le
    have hgeom : ∑ k ∈ Finset.range K, (Real.exp (-C)) ^ k ≤ 1 / (1 - Real.exp (-C)) := by
      rw [geom_sum_eq hq_lt1.ne]
      have hden_pos : 0 < 1 - Real.exp (-C) := sub_pos.mpr hq_lt1
      have hrew : ((Real.exp (-C)) ^ K - 1) / (Real.exp (-C) - 1) =
          (1 - (Real.exp (-C)) ^ K) / (1 - Real.exp (-C)) := by
        rw [div_eq_div_iff (sub_ne_zero.mpr hq_lt1.ne) hden_pos.ne']
        ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_nn K]) hden_pos.le
    calc probExpect μ (fun a => max 0 (X a - 1))
        ≤ ∑ k ∈ Finset.range K, (2 * Real.exp (-C) * (Real.exp (-C)) ^ k) := h1.trans h2
      _ = (2 * Real.exp (-C)) * ∑ k ∈ Finset.range K, (Real.exp (-C)) ^ k := (Finset.mul_sum ..).symm
      _ ≤ (2 * Real.exp (-C)) * (1 / (1 - Real.exp (-C))) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (2 / (1 - Real.exp (-C))) * Real.exp (-C) := by ring
  linarith

/-! ## 1. Bell Measurement POVM, Pilot Screening, Bell Comparison & Excess Charge -/

/-- Single-qubit Bell basis vector `|Φ_{a,b}⟩ = (|0, b⟩ + (-1)^a |1, 1 - b⟩) / √2` on `Qubit × Qubit`. -/
def bell1Vec (o : Qubit × Qubit) : Qubit × Qubit → ℂ :=
  fun q =>
    if q.1 = 0 ∧ q.2 = o.2 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    else if q.1 = 1 ∧ q.2 = 1 - o.2 then
      (if o.1 = 0 then (1 : ℂ) else -1) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    else 0

/-- Eigenvalue `±1` of `pauli1Mat p ⊗ pauli1Mat p` on the Bell state `|Φ_{a,b}⟩`.
    Matches `Y ⊗ Y = -(X ⊗ X)(Z ⊗ Z)`. -/
def bellPauli1Sign : Pauli1 → (Qubit × Qubit) → ℝ
  | .I, _ => 1
  | .Z, o => if o.2 = 0 then 1 else -1
  | .X, o => if o.1 = 0 then 1 else -1
  | .Y, o => -((if o.1 = 0 then 1 else -1) * (if o.2 = 0 then 1 else -1))

lemma bellPauli1Sign_sq_one (p : Pauli1) (o : Qubit × Qubit) :
    bellPauli1Sign p o * bellPauli1Sign p o = 1 := by
  cases p <;> rcases o with ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;> norm_num [bellPauli1Sign]

lemma bellPauli1Sign_abs_one (p : Pauli1) (o : Qubit × Qubit) :
    |bellPauli1Sign p o| = 1 := by
  cases p <;> rcases o with ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;> norm_num [bellPauli1Sign]

/-- Hermitian Kronecker product `A ⊗ B` as a `HermitianMat`. -/
def hermitianKron {d₁ d₂ : Type*} (A : HermitianMat d₁ ℂ) (B : HermitianMat d₂ ℂ) :
    HermitianMat (d₁ × d₂) ℂ :=
  ⟨A.mat ⊗ₖ B.mat, by
    show (A.mat ⊗ₖ B.mat)ᴴ = A.mat ⊗ₖ B.mat
    rw [Matrix.conjTranspose_kronecker, show A.matᴴ = A.mat from A.H, show B.matᴴ = B.mat from B.H]⟩

@[simp]
lemma hermitianKron_mat {d₁ d₂ : Type*} (A : HermitianMat d₁ ℂ) (B : HermitianMat d₂ ℂ) :
    (hermitianKron A B).mat = A.mat ⊗ₖ B.mat := rfl

lemma bell1Vec_inner (o₁ o₂ : Qubit × Qubit) :
    ∑ q : Qubit × Qubit, star (bell1Vec o₁ q) * bell1Vec o₂ q = if o₁ = o₂ then 1 else 0 := by
  have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rcases o₁ with ⟨a₁, b₁⟩
  rcases o₂ with ⟨a₂, b₂⟩
  rw [Fintype.sum_prod_type]
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [Fin.sum_univ_two, bell1Vec, hsq] <;> ring

lemma bell1Vec_completeness (q₁ q₂ : Qubit × Qubit) :
    ∑ o : Qubit × Qubit, bell1Vec o q₁ * star (bell1Vec o q₂) = if q₁ = q₂ then 1 else 0 := by
  have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rcases q₁ with ⟨x₁, y₁⟩
  rcases q₂ with ⟨x₂, y₂⟩
  rw [Fintype.sum_prod_type]
  fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;>
    simp [Fin.sum_univ_two, bell1Vec, hsq] <;> ring

/-- Exact spectral decomposition of `pauli1Mat p ⊗ pauli1Mat p` in the 1-qubit Bell basis. -/
lemma pauli1_kron_eq_bell_sum (p : Pauli1) (q₁ q₂ : Qubit × Qubit) :
    pauli1Mat p q₁.1 q₂.1 * pauli1Mat p q₁.2 q₂.2 =
      ∑ o : Qubit × Qubit, (bellPauli1Sign p o : ℂ) * (bell1Vec o q₁ * star (bell1Vec o q₂)) := by
  have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rcases q₁ with ⟨x₁, y₁⟩
  rcases q₂ with ⟨x₂, y₂⟩
  rw [Fintype.sum_prod_type]
  cases p <;> fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;>
    simp [Fin.sum_univ_two, pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, bellPauli1Sign, bell1Vec,
      hsq] <;> ring

/-- `n`-qubit Bell basis ket `|Φ_x⟩` on `QubitVec n × QubitVec n`, indexed by
    `x : Fin n → Qubit × Qubit`. -/
def bellBasisKet (n : ℕ) (x : Fin n → Qubit × Qubit) : Ket (QubitVec n × QubitVec n) where
  vec := fun pq => ∏ k : Fin n, bell1Vec (x k) (pq.1 k, pq.2 k)
  normalized' := by
    have hnorm : ∀ pq : QubitVec n × QubitVec n,
        ‖∏ k : Fin n, bell1Vec (x k) (pq.1 k, pq.2 k)‖ ^ 2 =
        ∏ k : Fin n, ‖bell1Vec (x k) (pq.1 k, pq.2 k)‖ ^ 2 := fun pq => by
      rw [norm_prod, Finset.prod_pow]
    simp_rw [hnorm]
    let e : (Fin n → Qubit × Qubit) ≃ (QubitVec n × QubitVec n) :=
      { toFun := fun f => (fun k => (f k).1, fun k => (f k).2)
        invFun := fun pq k => (pq.1 k, pq.2 k)
        left_inv := fun f => by funext k; exact Prod.eta (f k)
        right_inv := fun ⟨u, v⟩ => rfl }
    rw [← Equiv.sum_comp e]
    simp only [e, Equiv.coe_fn_mk, Prod.mk.eta]
    have hprod : ∑ f : Fin n → Qubit × Qubit, ∏ k : Fin n, ‖bell1Vec (x k) (f k)‖ ^ 2 =
        ∏ k : Fin n, ∑ q : Qubit × Qubit, ‖bell1Vec (x k) q‖ ^ 2 :=
      (Fintype.prod_sum (fun (k : Fin n) (q : Qubit × Qubit) => ‖bell1Vec (x k) q‖ ^ 2)).symm
    rw [hprod]
    refine Finset.prod_eq_one fun k _ => ?_
    have hc : ((∑ q : Qubit × Qubit, ‖bell1Vec (x k) q‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have h := bell1Vec_inner (x k) (x k)
      simp only [↓reduceIte] at h
      rw [← h, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast hc

/-- Genuine `n`-qubit Bell measurement `POVM` on `ρ ⊗ᴹ σ` (`QubitVec n × QubitVec n`). -/
def bellPOVM (n : ℕ) : POVM (Fin n → Qubit × Qubit) (QubitVec n × QubitVec n) where
  mats := fun x => (MState.pure (bellBasisKet n x)).M
  nonneg := fun x => (MState.pure (bellBasisKet n x)).nonneg
  normalized := by
    apply Subtype.ext
    change (∑ x : Fin n → Qubit × Qubit, (MState.pure (bellBasisKet n x)).M).mat =
      (1 : HermitianMat (QubitVec n × QubitVec n) ℂ).mat
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    ext pq₁ pq₂
    simp only [Matrix.sum_apply, Matrix.one_apply]
    have hrew : ∀ x : Fin n → Qubit × Qubit,
        (MState.pure (bellBasisKet n x)).M.mat pq₁ pq₂ =
        ∏ k : Fin n, bell1Vec (x k) (pq₁.1 k, pq₁.2 k) *
          star (bell1Vec (x k) (pq₂.1 k, pq₂.2 k)) := fun x => by
      change (bellBasisKet n x).vec pq₁ * star ((bellBasisKet n x).vec pq₂) = _
      simp only [bellBasisKet, star_prod, ← Finset.prod_mul_distrib]
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (k : Fin n) (o : Qubit × Qubit) =>
      bell1Vec o (pq₁.1 k, pq₁.2 k) * star (bell1Vec o (pq₂.1 k, pq₂.2 k)))]
    simp_rw [bell1Vec_completeness]
    by_cases h : pq₁ = pq₂
    · subst h; simp
    · rw [ite_eq_right h]
      have hex : ∃ k : Fin n, (pq₁.1 k, pq₁.2 k) ≠ (pq₂.1 k, pq₂.2 k) := by
        by_contra hall; push Not at hall
        apply h
        exact Prod.ext (funext fun k => congrArg Prod.fst (hall k))
          (funext fun k => congrArg Prod.snd (hall k))
      rcases hex with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

/-- Multi-qubit Bell parity `B_P(x) ∈ {-1, +1}` of `P ⊗ P` on Bell outcome `x`. -/
def bellPauliSign {n : ℕ} (P : PauliString n) (x : Fin n → Qubit × Qubit) : ℝ :=
  ∏ k : Fin n, bellPauli1Sign (P k) (x k)

lemma bellPauliSign_bounds {n : ℕ} (P : PauliString n) (x : Fin n → Qubit × Qubit) :
    -1 ≤ bellPauliSign P x ∧ bellPauliSign P x ≤ 1 := by
  have habs : |bellPauliSign P x| = 1 := by
    unfold bellPauliSign
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun k _ => bellPauli1Sign_abs_one (P k) (x k)
  exact abs_le.mp habs.le

/-- **Exact Bell-measurement parity expectation (`eq:uniform-bi` and `eq:bell-cal`):**
    For ANY `n`-qubit states `ρ, σ : MState (QubitVec n)` and ANY Pauli string `P`,
    the Bell parity `B_P(x) ∈ [-1, 1]` under `(bellPOVM n).measure (ρ ⊗ᴹ σ)` has
    exact expectation `Tr(ρ P) * Tr(σ P)`. -/
theorem bellPOVM_pauli_expect {n : ℕ} (ρ σ : MState (QubitVec n)) (P : PauliString n) :
    probExpect ((bellPOVM n).measure (ρ ⊗ᴹ σ)) (bellPauliSign P) =
      ρ.exp_val (pauliHerm P) * σ.exp_val (pauliHerm P) := by
  -- First prove the operator spectral decomposition `P ⊗ P = ∑_x B_P(x) • |Φ_x⟩⟨Φ_x|`
  have hop : hermitianKron (pauliHerm P) (pauliHerm P) =
      ∑ x : Fin n → Qubit × Qubit, bellPauliSign P x • (bellPOVM n).mats x := by
    apply Subtype.ext
    change (pauliMat P ⊗ₖ pauliMat P) =
      (∑ x : Fin n → Qubit × Qubit, bellPauliSign P x • (bellPOVM n).mats x).mat
    rw [HermitianMat.mat_finset_sum]
    ext pq₁ pq₂
    have hlhs : (pauliMat P ⊗ₖ pauliMat P) pq₁ pq₂ =
        ∏ k : Fin n, pauli1Mat (P k) (pq₁.1 k) (pq₂.1 k) * pauli1Mat (P k) (pq₁.2 k) (pq₂.2 k) := by
      rw [Matrix.kroneckerMap_apply, pauliMat_apply, pauliMat_apply, ← Finset.prod_mul_distrib]
    have hrhs : (∑ x : Fin n → Qubit × Qubit, (bellPauliSign P x • (bellPOVM n).mats x).mat) pq₁ pq₂ =
        ∑ x : Fin n → Qubit × Qubit, ∏ k : Fin n,
          (bellPauli1Sign (P k) (x k) : ℂ) *
            (bell1Vec (x k) (pq₁.1 k, pq₁.2 k) * star (bell1Vec (x k) (pq₂.1 k, pq₂.2 k))) := by
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul]
      change (bellPauliSign P x : ℂ) * ((bellBasisKet n x).vec pq₁ * star ((bellBasisKet n x).vec pq₂)) = _
      simp only [bellPauliSign, bellBasisKet, Complex.ofReal_prod, star_prod, ← Finset.prod_mul_distrib]
    rw [hlhs, hrhs]
    have hprod_eq : ∀ k : Fin n,
        pauli1Mat (P k) (pq₁.1 k) (pq₂.1 k) * pauli1Mat (P k) (pq₁.2 k) (pq₂.2 k) =
        ∑ o : Qubit × Qubit, (bellPauli1Sign (P k) o : ℂ) *
          (bell1Vec o (pq₁.1 k, pq₁.2 k) * star (bell1Vec o (pq₂.1 k, pq₂.2 k))) := fun k =>
      pauli1_kron_eq_bell_sum (P k) (pq₁.1 k, pq₁.2 k) (pq₂.1 k, pq₂.2 k)
    simp_rw [hprod_eq]
    rw [Fintype.prod_sum]
  -- Evaluate `exp_val` of both sides against `ρ ⊗ᴹ σ`
  have h1 : (ρ ⊗ᴹ σ).exp_val (hermitianKron (pauliHerm P) (pauliHerm P)) =
      ρ.exp_val (pauliHerm P) * σ.exp_val (pauliHerm P) := by
    change Complex.re ((ρ.m ⊗ₖ σ.m) * (pauliMat P ⊗ₖ pauliMat P)).trace =
      Complex.re (ρ.m * pauliMat P).trace * Complex.re (σ.m * pauliMat P).trace
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
    have him : ∀ τ : MState (QubitVec n), (τ.m * pauliMat P).trace.im = 0 := fun τ => by
      have hconj : star (τ.m * pauliMat P).trace = (τ.m * pauliMat P).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          show (pauliMat P)ᴴ = pauliMat P from pauliMat_hermitian P,
          show τ.mᴴ = τ.m from τ.M.H, Matrix.trace_mul_comm]
      have h := congrArg Complex.im hconj; simp at h; linarith
    rw [Complex.mul_re, him ρ, him σ, mul_zero, sub_zero]
  have h2 : (ρ ⊗ᴹ σ).exp_val (∑ x : Fin n → Qubit × Qubit, bellPauliSign P x • (bellPOVM n).mats x) =
      probExpect ((bellPOVM n).measure (ρ ⊗ᴹ σ)) (bellPauliSign P) := by
    change ⟪(ρ ⊗ᴹ σ).M, ∑ x, bellPauliSign P x • (bellPOVM n).mats x⟫ = _
    rw [inner_sum]
    unfold probExpect
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [real_inner_smul_right, mul_comm]
    congr 1
    exact real_inner_comm _ _
  rw [← h2, ← hop, h1]

/-- Genuine projective 2-outcome POVM measuring a single Pauli string `P` (`(1 ± P)/2`). -/
def pauliPOVM {n : ℕ} (P : PauliString n) : POVM Qubit (QubitVec n) where
  mats := fun b =>
    if b = 0 then (1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) + pauliHerm P)
    else (1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) - pauliHerm P)
  nonneg := fun b => by
    have hpsd_pm : ∀ s : ℝ, s = 1 ∨ s = -1 →
        (0 : HermitianMat (QubitVec n) ℂ) ≤ (1 / 2 : ℝ) • (1 + s • pauliHerm P) := by
      intro s hs
      let Q : HermitianMat (QubitVec n) ℂ :=
        (1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) + s • pauliHerm P)
      have hsq : Q ^ 2 = Q := by
        apply Subtype.ext
        change (Q ^ 2).mat = Q.mat
        dsimp [Q]
        rw [HermitianMat.mat_pow, sq, HermitianMat.mat_smul, HermitianMat.mat_add,
          HermitianMat.mat_smul, HermitianMat.mat_one, pauliHerm_mat]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, pauliMat_sq_one]
        rcases hs with rfl | rfl <;> (ext x y; simp [Complex.real_smul]; ring)
      change (0 : HermitianMat (QubitVec n) ℂ) ≤ Q
      rw [← hsq, HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
      nth_rw 1 [← Q.H]
      exact Matrix.posSemidef_conjTranspose_mul_self Q.mat
    fin_cases b
    · simpa using hpsd_pm 1 (Or.inl rfl)
    · have hsub : (1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) - pauliHerm P) =
          (1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) + (-1 : ℝ) • pauliHerm P) := by
        apply Subtype.ext
        change ((1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) - pauliHerm P)).mat =
          ((1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) + (-1 : ℝ) • pauliHerm P)).mat
        rw [HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_sub,
          HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one]
        ext x y; simp [Complex.real_smul]; ring
      change (0 : HermitianMat (QubitVec n) ℂ) ≤
        if (1 : Qubit) = 0 then (1 / 2 : ℝ) • (1 + pauliHerm P) else (1 / 2 : ℝ) • (1 - pauliHerm P)
      simp only [Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      rw [hsub]; exact hpsd_pm (-1) (Or.inr rfl)
  normalized := by
    rw [Fin.sum_univ_two]
    apply Subtype.ext
    change ((if (0 : Qubit) = 0 then (1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) + pauliHerm P)
        else (1 / 2 : ℝ) • (1 - pauliHerm P)) +
      (if (1 : Qubit) = 0 then (1 / 2 : ℝ) • (1 + pauliHerm P)
        else (1 / 2 : ℝ) • (1 - pauliHerm P))).mat =
      (1 : HermitianMat (QubitVec n) ℂ).mat
    simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul,
      HermitianMat.mat_add, HermitianMat.mat_sub, HermitianMat.mat_one]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring

lemma pauliPOVM_expect {n : ℕ} (ρ : MState (QubitVec n)) (P : PauliString n) :
    probExpect ((pauliPOVM P).measure ρ) (fun b : Qubit => if b = 0 then (1 : ℝ) else -1) =
      ρ.exp_val (pauliHerm P) := by
  unfold probExpect
  rw [Fin.sum_univ_two]
  change ⟪(1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) + pauliHerm P), ρ.M⟫ * 1 +
    ⟪(1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) - pauliHerm P), ρ.M⟫ * (-1) =
    ⟪ρ.M, pauliHerm P⟫
  rw [real_inner_comm (pauliHerm P) ρ.M, real_inner_smul_left, real_inner_smul_left,
    inner_add_left, inner_sub_left]
  ring

/-- Excess squared error charge `D_i = (|z_i - target|^2 / (η_0^2 a^4) - 1)_+` (`sec_pauli_core.tex:75`). -/
def excessCharge (η₀ a z target : ℝ) : ℝ :=
  max 0 ((z - target) ^ 2 / (η₀ ^ 2 * a ^ 4) - 1)

lemma excessCharge_nonneg (η₀ a z target : ℝ) : 0 ≤ excessCharge η₀ a z target :=
  le_max_left _ _

lemma abs_sub_le_of_excessCharge {η₀ a z target : ℝ} (hη₀ : 0 < η₀) (ha : 0 < a) :
    |z - target| ≤ η₀ * a ^ 2 * Real.sqrt (1 + excessCharge η₀ a z target) := by
  have hden_pos : 0 < η₀ ^ 2 * a ^ 4 := by positivity
  have h1 : (z - target) ^ 2 / (η₀ ^ 2 * a ^ 4) ≤ 1 + excessCharge η₀ a z target := by
    unfold excessCharge
    linarith [le_max_right (0 : ℝ) ((z - target) ^ 2 / (η₀ ^ 2 * a ^ 4) - 1)]
  have hsq : (z - target) ^ 2 ≤ (η₀ * a ^ 2 * Real.sqrt (1 + excessCharge η₀ a z target)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [excessCharge_nonneg η₀ a z target])]
    have hmul := (div_le_iff₀ hden_pos).mp h1
    have hpow : η₀ ^ 2 * (a ^ 2) ^ 2 = η₀ ^ 2 * a ^ 4 := by ring
    linarith
  have hrhs_nn : 0 ≤ η₀ * a ^ 2 * Real.sqrt (1 + excessCharge η₀ a z target) := by positivity
  have habs_sq : |z - target| ^ 2 ≤ (η₀ * a ^ 2 * Real.sqrt (1 + excessCharge η₀ a z target)) ^ 2 := by
    rwa [sq_abs]
  nlinarith [abs_nonneg (z - target), hrhs_nn]

/-- **Bell comparison and excess charge tail (`eq:bell-cal`, `eq:charge-tail`,
    `sec_pauli_core.tex:63–80`):**
    Comparing a replay state `σ` against fresh `ρ` over `V` independent Bell shots
    (with `V ≥ 2^{12} E / (c_1^2 a^4)`, `c_1 ≤ η_0 / 16`, `E ≥ 1`), the sample average
    `z_i` of `B_i / 4 ∈ [-1/4, 1/4]` has exact mean `b_i m̄_i` (where `b_i = Tr(ρ P_i)/2`,
    `m̄_i = Tr(σ P_i)/2`) and satisfies:
    1. `Pr(|z_i - b_i m̄_i| ≥ x η_0 a^2) ≤ 2 exp(-128 E x^2)` for all `x ≥ 0`;
    2. `Pr[D_i > 0] + E[D_i] ≤ 2^{-100 E}` where `D_i = excessCharge η_0 a z_i (b_i m̄_i)`. -/
theorem bell_comparison_charge_tail {n V E : ℕ}
    (ρ σ : MState (QubitVec n)) (P : PauliString n)
    {η₀ c₁ a : ℝ} (hη₀ : 0 < η₀) (hc₁ : 0 < c₁) (hc₁_le : c₁ ≤ η₀ / 16) (ha : 0 < a)
    (hE : 1 ≤ E) (hV_pos : 0 < V)
    (hV_ge : (4096 : ℝ) * (E : ℝ) / ((c₁ * a) * a) ^ 2 ≤ (V : ℝ)) :
    let μV := probProdPi (fun _ : Fin V => (bellPOVM n).measure (ρ ⊗ᴹ σ))
    let z : (Fin V → (Fin n → Qubit × Qubit)) → ℝ :=
      fun xs => (V : ℝ)⁻¹ * ∑ t : Fin V, (bellPauliSign P (xs t) / 4)
    let b_i : ℝ := ρ.exp_val ((1 / 2 : ℝ) • pauliHerm P)
    let mbar_i : ℝ := σ.exp_val ((1 / 2 : ℝ) • pauliHerm P)
    let D : (Fin V → (Fin n → Qubit × Qubit)) → ℝ :=
      fun xs => excessCharge η₀ a (z xs) (b_i * mbar_i)
    (probExpect μV z = b_i * mbar_i) ∧
    (∀ x : ℝ, 0 ≤ x →
      probEvent μV (fun xs => x * η₀ * a ^ 2 ≤ |z xs - b_i * mbar_i|) ≤
        2 * Real.exp (-128 * (E : ℝ) * x ^ 2)) ∧
    (probEvent μV (fun xs => 0 < D xs) + probExpect μV D ≤ (2 : ℝ) ^ (-(100 * (E : ℝ)))) := by
  intro μV z b_i mbar_i D
  have hsingle_mean : probExpect ((bellPOVM n).measure (ρ ⊗ᴹ σ)) (fun o => bellPauliSign P o / 4) =
      b_i * mbar_i := by
    have hdiv : (fun o => bellPauliSign P o / 4) = fun o => (1 / 4 : ℝ) * bellPauliSign P o := by
      funext o; ring
    rw [hdiv, probExpect_smul, bellPOVM_pauli_expect]
    have hb : b_i = (1 / 2 : ℝ) * ρ.exp_val (pauliHerm P) := by
      dsimp [b_i]; change ⟪ρ.M, (1 / 2 : ℝ) • pauliHerm P⟫ = _; rw [real_inner_smul_right]; rfl
    have hm : mbar_i = (1 / 2 : ℝ) * σ.exp_val (pauliHerm P) := by
      dsimp [mbar_i]; change ⟪σ.M, (1 / 2 : ℝ) • pauliHerm P⟫ = _; rw [real_inner_smul_right]; rfl
    rw [hb, hm]; ring
  have hV_rpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV_pos
  have hz_mean : probExpect μV z = b_i * mbar_i := by
    dsimp [z]
    rw [probExpect_smul]
    have hsum_exp : probExpect μV (fun xs => ∑ t : Fin V, bellPauliSign P (xs t) / 4) =
        ∑ _t : Fin V, (b_i * mbar_i) := by
      unfold probExpect
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      -- Marginal of coordinate `t` in `probProdPi` equals the single-shot expectation
      have hmarg : ∑ xs : Fin V → (Fin n → Qubit × Qubit),
          ((μV xs : ℝ) * (bellPauliSign P (xs t) / 4)) =
          probExpect ((bellPOVM n).measure (ρ ⊗ᴹ σ)) (fun o => bellPauliSign P o / 4) := by
        let f : Fin V → (Fin n → Qubit × Qubit) → ℝ := fun s o =>
          if s = t then bellPauliSign P o / 4 else 1
        have hprod_f : ∀ xs : Fin V → (Fin n → Qubit × Qubit),
            (bellPauliSign P (xs t) / 4) = ∏ s : Fin V, f s (xs s) := fun xs => by
          rw [Finset.prod_eq_single t]
          · simp [f]
          · intro s _ hst; simp [f, hst]
          · simp
        have hpe := probExpect_prodPi_prod (fun _ : Fin V => (bellPOVM n).measure (ρ ⊗ᴹ σ)) f
        have hpe' : ∑ xs : Fin V → (Fin n → Qubit × Qubit),
            (μV xs : ℝ) * (bellPauliSign P (xs t) / 4) =
            ∏ s : Fin V, probExpect ((bellPOVM n).measure (ρ ⊗ᴹ σ)) (f s) := by
          simpa [μV, probExpect, hprod_f] using hpe
        rw [hpe', Finset.prod_eq_single t]
        · simp [f]
        · intro s _ hst
          have hf1 : f s = fun _ => (1 : ℝ) := by funext o; simp [f, hst]
          rw [hf1, probExpect_const]
        · simp
      rw [hmarg, hsingle_mean]
    rw [hsum_exp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hV_rpos.ne', one_mul]
  have hratio : (16 : ℝ) ≤ η₀ / c₁ := by
    rw [le_div_iff₀ hc₁]; linarith
  have hcoeff_ge : (128 : ℝ) * (E : ℝ) ≤ 8 * (V : ℝ) * (η₀ * a ^ 2) ^ 2 := by
    have hV_mul : (4096 : ℝ) * (E : ℝ) ≤ (V : ℝ) * ((c₁ * a) * a) ^ 2 :=
      (div_le_iff₀ (by positivity)).mp hV_ge
    have hηc : 256 * c₁ ^ 2 ≤ η₀ ^ 2 := by nlinarith [hc₁, hc₁_le]
    have h1 : 8 * (V : ℝ) * (η₀ * a ^ 2) ^ 2 = 8 * ((V : ℝ) * a ^ 4) * η₀ ^ 2 := by ring
    have h2 : 8 * ((V : ℝ) * a ^ 4) * (256 * c₁ ^ 2) = 2048 * ((V : ℝ) * ((c₁ * a) * a) ^ 2) := by ring
    have h3 : 8 * ((V : ℝ) * a ^ 4) * (256 * c₁ ^ 2) ≤ 8 * ((V : ℝ) * a ^ 4) * η₀ ^ 2 :=
      mul_le_mul_of_nonneg_left hηc (by positivity)
    have hE_nn : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
    nlinarith
  have htail_x : ∀ x : ℝ, 0 ≤ x →
      probEvent μV (fun xs => x * η₀ * a ^ 2 ≤ |z xs - b_i * mbar_i|) ≤
        2 * Real.exp (-128 * (E : ℝ) * x ^ 2) := by
    intro x hx
    have hbd : ∀ (_t : Fin V) (o : Fin n → Qubit × Qubit),
        (-1 / 4 : ℝ) ≤ bellPauliSign P o / 4 ∧ bellPauliSign P o / 4 ≤ 1 / 4 := fun _ o => by
      have ⟨hlo, hhi⟩ := bellPauliSign_bounds P o
      constructor <;> linarith
    have hh := hoeffding_avg hV_pos (fun _ : Fin V => (bellPOVM n).measure (ρ ⊗ᴹ σ))
      (fun _ o => bellPauliSign P o / 4) (a := -1 / 4) (b := 1 / 4) (by norm_num) hbd
      (t := x * η₀ * a ^ 2) (by positivity)
    have havg_mean : (V : ℝ)⁻¹ * ∑ _t : Fin V,
        probExpect ((bellPOVM n).measure (ρ ⊗ᴹ σ)) (fun o => bellPauliSign P o / 4) = b_i * mbar_i := by
      simp_rw [hsingle_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hV_rpos.ne', one_mul]
    dsimp only at hh
    rw [havg_mean] at hh
    have hexp_eq : -2 * (V : ℝ) * (x * η₀ * a ^ 2) ^ 2 / (1 / 4 - -1 / 4 : ℝ) ^ 2 =
        -(8 * (V : ℝ) * (η₀ * a ^ 2) ^ 2) * x ^ 2 := by ring
    rw [hexp_eq] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    nlinarith [sq_nonneg x, hcoeff_ge]
  -- Derive `Pr[D > 0] + E[D] ≤ 2^{-100 E}` from `htail_x` via `probExpect_excess_of_exp_tail`
  have hcharge : probEvent μV (fun xs => 0 < D xs) + probExpect μV D ≤ (2 : ℝ) ^ (-(100 * (E : ℝ))) := by
    let X : (Fin V → (Fin n → Qubit × Qubit)) → ℝ :=
      fun xs => (z xs - b_i * mbar_i) ^ 2 / (η₀ ^ 2 * a ^ 4)
    have hX_tail : ∀ t : ℝ, 0 ≤ t → probEvent μV (fun xs => t ≤ X xs) ≤ 2 * Real.exp (-(128 * (E : ℝ)) * t) := by
      intro t ht
      have heq_ev : probEvent μV (fun xs => t ≤ X xs) =
          probEvent μV (fun xs => Real.sqrt t * η₀ * a ^ 2 ≤ |z xs - b_i * mbar_i|) := by
        congr 1; funext xs
        have hden_pos : 0 < η₀ ^ 2 * a ^ 4 := by positivity
        rw [show (t ≤ (z xs - b_i * mbar_i) ^ 2 / (η₀ ^ 2 * a ^ 4)) ↔
              t * (η₀ ^ 2 * a ^ 4) ≤ (z xs - b_i * mbar_i) ^ 2 from le_div_iff₀ hden_pos]
        have hsq_eq : (Real.sqrt t * η₀ * a ^ 2) ^ 2 = t * (η₀ ^ 2 * a ^ 4) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt ht]; ring
        rw [← hsq_eq, ← sq_abs (z xs - b_i * mbar_i)]
        apply propext
        constructor
        · intro h
          nlinarith [abs_nonneg (z xs - b_i * mbar_i), show (0 : ℝ) ≤ Real.sqrt t * η₀ * a ^ 2 by positivity]
        · intro h
          nlinarith [abs_nonneg (z xs - b_i * mbar_i), show (0 : ℝ) ≤ Real.sqrt t * η₀ * a ^ 2 by positivity]
      rw [heq_ev]
      have htx := htail_x (Real.sqrt t) (Real.sqrt_nonneg t)
      rwa [Real.sq_sqrt ht, show -128 * (E : ℝ) * t = -(128 * (E : ℝ)) * t by ring] at htx
    have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
    have hC1 : (1 : ℝ) ≤ 128 * (E : ℝ) := by linarith
    have hlc := probExpect_excess_of_exp_tail μV X hC1 hX_tail
    have hexp_half : Real.exp (-(128 * (E : ℝ))) ≤ 1 / 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp (128 * (E : ℝ)) := by
        have := Real.add_one_le_exp (128 * (E : ℝ)); linarith
      rw [Real.exp_neg, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h1
    have hcoef : 2 + 2 / (1 - Real.exp (-128 * (E : ℝ))) ≤ 6 := by
      rw [show -128 * (E : ℝ) = -(128 * (E : ℝ)) by ring]
      have hden : (1 / 2 : ℝ) ≤ 1 - Real.exp (-(128 * (E : ℝ))) := by linarith
      have hdiv : 2 / (1 - Real.exp (-(128 * (E : ℝ)))) ≤ 2 / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
      linarith
    calc probEvent μV (fun xs => 0 < D xs) + probExpect μV D
        ≤ (2 + 2 / (1 - Real.exp (-(128 * (E : ℝ))))) * Real.exp (-(128 * (E : ℝ))) := hlc
      _ ≤ 6 * Real.exp (-128 * (E : ℝ)) := by
          rw [show -(128 * (E : ℝ)) = -128 * (E : ℝ) by ring]
          exact mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
      _ ≤ (2 : ℝ) ^ (-(100 * (E : ℝ))) := six_mul_exp_neg_128_le_two_pow_neg_100 hE
  exact ⟨hz_mean, htail_x, hcharge⟩

private lemma rescaled_ratio_bias_hb_ge_a {η₀ a b p : ℝ}
    (hη₀_le : η₀ ≤ 1 / 128) (ha_pos : 0 < a)
    (hp : |p - b ^ 2| ≤ η₀ * a ^ 2) (hp2 : 2 * a ^ 2 ≤ p) : a ≤ |b| := by
  have hlo : (2 - η₀) * a ^ 2 ≤ b ^ 2 := by
    have := (abs_le.mp hp).2; nlinarith
  have ha2 : a ^ 2 ≤ |b| ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg a]
  nlinarith [abs_nonneg b]

private lemma rescaled_ratio_bias_part1 {η₀ c₁ a u : ℝ}
    (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 1 / 128)
    (hc₁_le : c₁ ≤ η₀ / 16)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (hu_nn : 0 ≤ u) (hu_le : u ≤ c₁ * a)
    (b p z mbar hbar : ℝ)
    (hp : |p - b ^ 2| ≤ η₀ * a ^ 2) (hp2 : 2 * a ^ 2 ≤ p)
    (hz : p / 2 ≤ |z|) (hhm : |hbar - mbar| ≤ u ^ 2) :
    let D := excessCharge η₀ a z (b * mbar)
    |(p / z) * hbar - b| ≤ 2 * u ^ 2 + (|p - b ^ 2| + 2 * |b * mbar - z|) / |b| ∧
    |(p / z) * hbar - b| ≤ 4 * η₀ * a * Real.sqrt (1 + D) := by
  intro D
  have hba : a ≤ |b| := rescaled_ratio_bias_hb_ge_a hη₀_le ha_pos hp hp2
  have hb_pos : 0 < |b| := lt_of_lt_of_le ha_pos hba
  have hb_ne : b ≠ 0 := abs_pos.mp hb_pos
  have hp_pos : 0 < p := by nlinarith [sq_nonneg a]
  have hz_pos : 0 < |z| := by linarith
  have hz_ne : z ≠ 0 := abs_pos.mp hz_pos
  have hpz_le2 : |p / z| ≤ 2 := by
    rw [abs_div, abs_of_pos hp_pos, div_le_iff₀ hz_pos]; linarith
  have hid : (p / z) * hbar - b =
      (p / z) * (hbar - mbar) + (p / z) * ((b * mbar - z) / b) + (p - b ^ 2) / b := by
    symm
    calc (p / z) * (hbar - mbar) + (p / z) * ((b * mbar - z) / b) + (p - b ^ 2) / b
        = (p / z) * hbar + (p / z) * (-mbar + (b * mbar - z) / b) + (p - b ^ 2) / b := by ring
      _ = (p / z) * hbar + (p / z) * (-z / b) + (p - b ^ 2) / b := by
          rw [show -mbar + (b * mbar - z) / b = -z / b by
            rw [eq_div_iff hb_ne, add_mul, div_mul_cancel₀ _ hb_ne]; ring]
      _ = (p / z) * hbar + (-p / b) + (p - b ^ 2) / b := by
          congr 1; rw [div_mul_div_comm, show p * -z = -p * z by ring, show z * b = b * z by ring,
            mul_div_mul_right _ _ hz_ne]
      _ = (p / z) * hbar - b := by
          rw [add_assoc, ← add_div, show -p + (p - b ^ 2) = -(b * b) by ring, neg_div,
            mul_div_cancel_right₀ _ hb_ne, sub_eq_add_neg]
  have htri : |(p / z) * hbar - b| ≤ 2 * u ^ 2 + (|p - b ^ 2| + 2 * |b * mbar - z|) / |b| := by
    rw [hid]
    have t1 : |(p / z) * (hbar - mbar)| ≤ 2 * u ^ 2 := by
      rw [abs_mul]
      exact mul_le_mul hpz_le2 hhm (abs_nonneg _) (by norm_num)
    have t2 : |(p / z) * ((b * mbar - z) / b)| ≤ 2 * |b * mbar - z| / |b| := by
      rw [abs_mul, abs_div (b * mbar - z) b]
      have := mul_le_mul_of_nonneg_right hpz_le2 (div_nonneg (abs_nonneg (b * mbar - z)) hb_pos.le)
      linarith [show 2 * (|b * mbar - z| / |b|) = 2 * |b * mbar - z| / |b| by ring]
    have t3 : |(p - b ^ 2) / b| = |p - b ^ 2| / |b| := abs_div _ _
    have hadd1 := abs_add_le ((p / z) * (hbar - mbar) + (p / z) * ((b * mbar - z) / b)) ((p - b ^ 2) / b)
    have hadd2 := abs_add_le ((p / z) * (hbar - mbar)) ((p / z) * ((b * mbar - z) / b))
    rw [add_div]
    linarith
  have hD_nn : 0 ≤ D := excessCharge_nonneg η₀ a z (b * mbar)
  have hsq1 : (1 : ℝ) ≤ Real.sqrt (1 + D) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hz_err : |b * mbar - z| ≤ η₀ * a ^ 2 * Real.sqrt (1 + D) := by
    rw [abs_sub_comm]; exact abs_sub_le_of_excessCharge hη₀_pos ha_pos
  have hu2_le : 2 * u ^ 2 ≤ η₀ * a := by
    have hu1 : u ≤ η₀ * a / 16 := by
      calc u ≤ c₁ * a := hu_le
        _ ≤ (η₀ / 16) * a := mul_le_mul_of_nonneg_right hc₁_le ha_pos.le
        _ = η₀ * a / 16 := by ring
    have hηa : η₀ * a ≤ 1 := by nlinarith
    have hu2 : u ^ 2 ≤ (η₀ * a / 16) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (η₀ * a)]
  have hterm_p : |p - b ^ 2| / |b| ≤ η₀ * a := by
    calc |p - b ^ 2| / |b| ≤ (η₀ * a ^ 2) / a := by
          exact (div_le_div_of_nonneg_right hp hb_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) ha_pos hba)
      _ = η₀ * a := by rw [sq, ← mul_assoc, mul_div_cancel_right₀ _ ha_pos.ne']
  have hterm_z : 2 * |b * mbar - z| / |b| ≤ 2 * η₀ * a * Real.sqrt (1 + D) := by
    calc 2 * |b * mbar - z| / |b|
        ≤ 2 * (η₀ * a ^ 2 * Real.sqrt (1 + D)) / a := by
          exact (div_le_div_of_nonneg_right (by linarith) hb_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) ha_pos hba)
      _ = (2 * η₀ * a * Real.sqrt (1 + D)) * a / a := by ring
      _ = 2 * η₀ * a * Real.sqrt (1 + D) := mul_div_cancel_right₀ _ ha_pos.ne'
  refine ⟨htri, ?_⟩
  rw [add_div] at htri
  nlinarith [show 0 ≤ η₀ * a by positivity, hsq1, hu2_le, hterm_p, hterm_z]

private lemma rescaled_ratio_bias_part2 {η₀ c₁ a u : ℝ}
    (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 1 / 128)
    (hc₁_le : c₁ ≤ η₀ / 16)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (hu_nn : 0 ≤ u) (hu_le : u ≤ c₁ * a)
    (b p z mbar hbar : ℝ)
    (hp : |p - b ^ 2| ≤ η₀ * a ^ 2) (hp2 : 2 * a ^ 2 ≤ p)
    (hz : p / 2 ≤ |z|) (hhm : |hbar - mbar| ≤ u ^ 2)
    (hD0 : excessCharge η₀ a z (b * mbar) = 0) :
    0 < ((p / z) * hbar) * b ∧ u * a / 2 ≤ |2 * u * hbar| := by
  have hba : a ≤ |b| := rescaled_ratio_bias_hb_ge_a hη₀_le ha_pos hp hp2
  have hratio := (rescaled_ratio_bias_part1 hη₀_pos hη₀_le hc₁_le ha_pos ha_le hu_nn hu_le
    b p z mbar hbar hp hp2 hz hhm).2
  rw [hD0, add_zero, Real.sqrt_one, mul_one] at hratio
  have hsmall : |(p / z) * hbar - b| ≤ |b| / 2 := by nlinarith
  have hsign : 0 < ((p / z) * hbar) * b := by
    have hdiff_sq : ((p / z) * hbar - b) ^ 2 ≤ (|b| / 2) ^ 2 := by
      rw [← sq_abs ((p / z) * hbar - b)]; nlinarith [abs_nonneg ((p / z) * hbar - b)]
    have habs2 : |b| ^ 2 = b ^ 2 := sq_abs b
    have hb2_pos : 0 < b ^ 2 := by nlinarith [hba, ha_pos, sq_abs b]
    have hprod : b ^ 2 - 2 * (((p / z) * hbar) * b) ≤ b ^ 2 / 4 := by
      have : ((p / z) * hbar) ^ 2 - 2 * (((p / z) * hbar) * b) + b ^ 2 ≤ b ^ 2 / 4 := by
        nlinarith [hdiff_sq, habs2]
      nlinarith [sq_nonneg ((p / z) * hbar)]
    linarith
  have hp_pos : 0 < p := by nlinarith [sq_nonneg a]
  have hz_pos : 0 < |z| := by linarith
  have hscaled_ge : a / 2 ≤ |(p / z) * hbar| := by
    have hrev := abs_sub_abs_le_abs_sub b ((p / z) * hbar)
    rw [abs_sub_comm] at hrev
    nlinarith
  have hhbar_ge : a / 4 ≤ |hbar| := by
    have heq : |(p / z) * hbar| = (p / |z|) * |hbar| := by
      rw [abs_mul, abs_div, abs_of_pos hp_pos]
    rw [heq] at hscaled_ge
    have hpz : p / |z| ≤ 2 := by rw [div_le_iff₀ hz_pos]; linarith
    nlinarith [abs_nonneg hbar]
  have hraw : u * a / 2 ≤ |2 * u * hbar| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hu_nn]
    have hmul := mul_le_mul_of_nonneg_left hhbar_ge (show (0 : ℝ) ≤ 2 * u by positivity)
    linarith
  exact ⟨hsign, hraw⟩

private lemma rescaled_ratio_bias_part3 {η₀ a : ℝ}
    (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 1 / 128) (ha_pos : 0 < a)
    (b p z mbar : ℝ)
    (hp : |p - b ^ 2| ≤ η₀ * a ^ 2) (hp2 : 2 * a ^ 2 ≤ p)
    (hz : |z| < p / 2) (hD0 : excessCharge η₀ a z (b * mbar) = 0) :
    b ^ 2 / 2 - 3 * η₀ * a ^ 2 / 2 ≤ |b| * |b - mbar| ∧ |b| / 3 ≤ |b - mbar| ∧ a / 3 ≤ |b - mbar| := by
  have hba : a ≤ |b| := rescaled_ratio_bias_hb_ge_a hη₀_le ha_pos hp hp2
  have hb_pos : 0 < |b| := lt_of_lt_of_le ha_pos hba
  have hz_err : |z - b * mbar| ≤ η₀ * a ^ 2 := by
    have h := abs_sub_le_of_excessCharge (z := z) (target := b * mbar) hη₀_pos ha_pos
    rwa [hD0, add_zero, Real.sqrt_one, mul_one] at h
  have hp_hi : p ≤ b ^ 2 + η₀ * a ^ 2 := by linarith [(abs_le.mp hp).2]
  have hbm_le : |b * mbar| < p / 2 + η₀ * a ^ 2 := by
    have := abs_sub_abs_le_abs_sub (b * mbar) z
    rw [abs_sub_comm] at this
    linarith
  have hprod_ge : b ^ 2 / 2 - 3 * η₀ * a ^ 2 / 2 ≤ |b| * |b - mbar| := by
    have h1 : |b| * |b - mbar| = |b ^ 2 - b * mbar| := by
      rw [← abs_mul]; congr 1; ring
    rw [h1]
    have h2 := abs_sub_abs_le_abs_sub (b ^ 2) (b * mbar)
    rw [abs_of_nonneg (sq_nonneg b)] at h2
    linarith
  have hdiv3 : |b| / 3 ≤ |b - mbar| := by
    have hsq_b : a ^ 2 ≤ b ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ ha_pos.le hba 2
    have hη_bd : 3 * η₀ * a ^ 2 / 2 ≤ b ^ 2 / 6 := by
      have h1' : 3 * η₀ / 2 ≤ 1 / 6 := by linarith only [hη₀_le]
      have h2' : 3 * η₀ / 2 * a ^ 2 ≤ (1 / 6) * a ^ 2 := mul_le_mul_of_nonneg_right h1' (sq_nonneg a)
      have hrew : 3 * η₀ * a ^ 2 / 2 = 3 * η₀ / 2 * a ^ 2 := by ring
      linarith only [h2', hsq_b, hrew]
    have hnum : |b| * (|b| / 3) ≤ |b| * |b - mbar| := by
      have hsq_eq : |b| * (|b| / 3) = b ^ 2 / 3 := by rw [← mul_div_assoc, ← sq, sq_abs]
      linarith only [hprod_ge, hη_bd, hsq_eq]
    exact le_of_mul_le_mul_left hnum hb_pos
  exact ⟨hprod_ge, hdiv3, by linarith only [hba, hdiv3]⟩

/-- **Rescaled ratio bias, pass/miss drift dichotomy, and selection seed (`eq:ratio-charge`,
    `eq:arc-seed`, `sec_pauli_core.tex:81–93, 149–151, 251–253`):**
    Under pilot success (`|p_i - b_i^2| ≤ η_0 a^2`, `p_i ≥ 2 a^2`, `η_0 ≤ 1/128`,
    `u ≤ c_1 a`, `c_1 ≤ η_0 / 16`, `0 < a ≤ 1/8`):
    1. On any pass (`|z_i| ≥ p_i / 2`) with `|h̄_i - m̄_i| ≤ u^2`,
       `|(p_i / z_i) h̄_i - b_i| ≤ 2 u^2 + (|p_i - b_i^2| + 2 |b_i m̄_i - z_i|) / |b_i| ≤ 4 η_0 a √(1 + D_i)`.
    2. On any zero-charge pass (`D_i = 0`), the rescaled mean has the exact sign of `b_i`
       (`((p_i / z_i) h̄_i) * b_i > 0`) and for `u > 0`, raw reading mean magnitude
       satisfies `|2 u h̄_i| ≥ u a / 2` (giving `≥ φ a / 2` at `u = φ`).
    3. On any zero-charge miss (`|z_i| < p_i / 2`, `D_i = 0`),
       `|b_i| * |b_i - m̄_i| ≥ b_i^2 / 2 - 3 η_0 a^2 / 2` and `|b_i - m̄_i| ≥ |b_i| / 3 ≥ a / 3`.
    4. For any finite selection `S` of `m = S.card` passed positions with total charge
       `D_tot = ∑_{i ∈ S} D_i`, `∑_{i ∈ S} ((p_i / z_i) h̄_i - b_i)^2 ≤ 16 η_0^2 a^2 (m + D_tot)`. -/
theorem rescaled_ratio_bias {η₀ c₁ a u : ℝ}
    (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 1 / 128)
    (_hc₁_pos : 0 < c₁) (hc₁_le : c₁ ≤ η₀ / 16)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (hu_nn : 0 ≤ u) (hu_le : u ≤ c₁ * a) :
    -- (1) Single-position ratio bound `eq:ratio-charge`
    (∀ (b p z mbar hbar : ℝ),
      |p - b ^ 2| ≤ η₀ * a ^ 2 → 2 * a ^ 2 ≤ p → p / 2 ≤ |z| → |hbar - mbar| ≤ u ^ 2 →
      let D := excessCharge η₀ a z (b * mbar)
      |(p / z) * hbar - b| ≤ 2 * u ^ 2 + (|p - b ^ 2| + 2 * |b * mbar - z|) / |b| ∧
      |(p / z) * hbar - b| ≤ 4 * η₀ * a * Real.sqrt (1 + D)) ∧
    -- (2) Zero-charge pass sign preservation & raw mean magnitude `≥ u a / 2`
    (∀ (b p z mbar hbar : ℝ),
      |p - b ^ 2| ≤ η₀ * a ^ 2 → 2 * a ^ 2 ≤ p → p / 2 ≤ |z| → |hbar - mbar| ≤ u ^ 2 →
      excessCharge η₀ a z (b * mbar) = 0 →
      0 < ((p / z) * hbar) * b ∧ u * a / 2 ≤ |2 * u * hbar|) ∧
    -- (3) Zero-charge miss drift lower bound `|b - mbar| ≥ |b|/3 ≥ a/3`
    (∀ (b p z mbar : ℝ),
      |p - b ^ 2| ≤ η₀ * a ^ 2 → 2 * a ^ 2 ≤ p → |z| < p / 2 →
      excessCharge η₀ a z (b * mbar) = 0 →
      b ^ 2 / 2 - 3 * η₀ * a ^ 2 / 2 ≤ |b| * |b - mbar| ∧ |b| / 3 ≤ |b - mbar| ∧ a / 3 ≤ |b - mbar|) ∧
    -- (4) Selection initial bias bound `eq:arc-seed`
    (∀ (ι : Type) (S : Finset ι) (b p z mbar hbar : ι → ℝ),
      (∀ i ∈ S, |p i - (b i) ^ 2| ≤ η₀ * a ^ 2 ∧ 2 * a ^ 2 ≤ p i ∧
        p i / 2 ≤ |z i| ∧ |hbar i - mbar i| ≤ u ^ 2) →
      ∑ i ∈ S, ((p i / z i) * hbar i - b i) ^ 2 ≤
        16 * η₀ ^ 2 * a ^ 2 * ((S.card : ℝ) + ∑ i ∈ S, excessCharge η₀ a (z i) (b i * mbar i))) := by
  have h1 := rescaled_ratio_bias_part1 hη₀_pos hη₀_le hc₁_le ha_pos ha_le hu_nn hu_le
  have h2 := rescaled_ratio_bias_part2 hη₀_pos hη₀_le hc₁_le ha_pos ha_le hu_nn hu_le
  have h3 := rescaled_ratio_bias_part3 hη₀_pos hη₀_le ha_pos
  refine ⟨h1, h2, h3, ?_⟩
  intro ι S b p z mbar hbar hS
  calc ∑ i ∈ S, ((p i / z i) * hbar i - b i) ^ 2
      ≤ ∑ i ∈ S, (16 * η₀ ^ 2 * a ^ 2 * (1 + excessCharge η₀ a (z i) (b i * mbar i))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hp, hp2, hz, hhm⟩ := hS i hi
        have hbd := (h1 (b i) (p i) (z i) (mbar i) (hbar i) hp hp2 hz hhm).2
        have hsq : ((p i / z i) * hbar i - b i) ^ 2 ≤
            (4 * η₀ * a * Real.sqrt (1 + excessCharge η₀ a (z i) (b i * mbar i))) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
        rw [mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (by linarith [excessCharge_nonneg η₀ a (z i) (b i * mbar i)])] at hsq
        linarith
    _ = 16 * η₀ ^ 2 * a ^ 2 * ∑ i ∈ S, (1 + excessCharge η₀ a (z i) (b i * mbar i)) :=
        (Finset.mul_sum ..).symm
    _ = 16 * η₀ ^ 2 * a ^ 2 * ((S.card : ℝ) + ∑ i ∈ S, excessCharge η₀ a (z i) (b i * mbar i)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Identity Pauli string `I^{⊗ n}`. -/
def pauliId (n : ℕ) : PauliString n := fun _ => .I

lemma pauliMat_pauliId (n : ℕ) : pauliMat (pauliId n) = 1 := by
  ext x y
  simp only [pauliMat_apply, pauliId, pauli1Mat, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma pauliHerm_pauliId_exp_val {n : ℕ} (ρ : MState (QubitVec n)) :
    ρ.exp_val (pauliHerm (pauliId n)) = 1 := by
  have h1 : pauliHerm (pauliId n) = 1 := by
    apply Subtype.ext
    change (pauliHerm (pauliId n)).mat = (1 : HermitianMat (QubitVec n) ℂ).mat
    rw [pauliHerm_mat, pauliMat_pauliId, HermitianMat.mat_one]
  rw [h1]; change ⟪ρ.M, (1 : HermitianMat (QubitVec n) ℂ)⟫ = 1; simp

/-- **Pilot screening & branch reduction (`sec_pauli_core.tex:12–39`, `eq:uniform-bi`):**
    Given a signed Pauli list `(sgn, P_in)` of `M` Pauli strings on `n` qubits (`sgn i ∈ {±1}`),
    deduplicate non-identity labels into `L ≤ M` distinct non-identity Paulis `labels : Fin L → PauliString n`
    with `M_0 = max 2 L`, `J` a power of 4 with `2 * M_0 + 2 ≤ 2 ^ J`, `a` a power of 2 with
    `a ≤ ε / 4` (`0 < ε ≤ 1 / 2`, so `a ≤ 1 / 8`, `a^{-2} ≥ 64`), `0 < η_0 ≤ 1 / 128`,
    `0 < c_1 ≤ η_0 / 16`, `φ = c_1 a`, `V_J ≥ 2^{12} J / (φ a)^2`, and `K_dir ≥ 40 J / a^2`:
    1. **Identity & sign reduction:** Identity entries `P_in i = pauliId n` are answered exactly
       as `sgn i`, and every signed Pauli mean factors as `Tr(ρ (sgn i • P_in i)) = sgn i * Tr(ρ P_in i)`.
    2. **Large-list parameter consequences:** If `(M_0 : ℝ) > a⁻¹ ^ 2` (with distinct non-identity
       labels, so `L < 4 ^ n`), then `4 ^ n > M_0`, `n ≥ 4`, `a > 2 ^ (-(n : ℝ))`, and `J ≥ 16`.
    3. **Direct-reading branch (`M_0 ≤ a^{-2}`):** Averaging `K_dir` independent `pauliPOVM (labels i)`
       shots per label yields estimates `μ̂_i` with `|μ̂_i - μ_i| < a` (hence `< ε`) simultaneously
       for all `L` labels except with probability `< 2^{-8 J}`.
    4. **Bell-pilot branch (`M_0 > a^{-2}`):** Averaging `B_i / 4` over `V_J` independent
       `bellPOVM n` shots on `ρ ⊗ᴹ ρ` yields pilot estimates `p_i` with exact mean `b_i^2`
       and `|p_i - b_i^2| ≤ η_0 a^2` simultaneously for all `L` labels except with probability `< 2^{-8 J}`.
    5. **Post-screening rounding accuracy:** Conditioned on `∀ i, |p_i - b_i^2| ≤ η_0 a^2`:
       - If `p_i < 2 a^2`, then `|μ_i| < 3 a < ε` (reporting `0` errs by `< ε`).
       - If `p_i ≥ 2 a^2`, then `|b_i| ≥ a`, `|√p_i - |b_i|| ≤ η_0 a`, and rounding `2 √p_i`
         down to a multiple of `a` with `sign(b_i)` errs from `μ_i = 2 b_i` by at most
         `(1 + 2 η_0) a < ε`. -/
theorem pauli_pilot_screening {n M L K_dir V_J J : ℕ}
    (ρ : MState (QubitVec n))
    (sgn : Fin M → ℝ) (P_in : Fin M → PauliString n)
    (labels : Fin L → PauliString n)
    (hlabels_inj : Function.Injective labels)
    (hlabels_ne_id : ∀ i : Fin L, labels i ≠ pauliId n)
    (hJ_pow4 : ∃ k_J : ℕ, 1 ≤ k_J ∧ J = 4 ^ k_J)
    (hJ_ge : 2 * max 2 L + 2 ≤ 2 ^ J)
    {ε a η₀ c₁ : ℝ} (_hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (ha_pos : 0 < a) (ha_le : a ≤ ε / 4)
    (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 1 / 128)
    (hc₁_pos : 0 < c₁) (hc₁_le : c₁ ≤ η₀ / 16)
    (hK_pos : 0 < K_dir) (hK_ge : 40 * (J : ℝ) / a ^ 2 ≤ (K_dir : ℝ))
    (hV_pos : 0 < V_J) (hV_ge : 4096 * (J : ℝ) / ((c₁ * a) * a) ^ 2 ≤ (V_J : ℝ)) :
    let M₀ : ℕ := max 2 L
    -- (1) Sign factoring and exact identity answer
    (∀ i : Fin M, ρ.exp_val (sgn i • pauliHerm (P_in i)) = sgn i * ρ.exp_val (pauliHerm (P_in i)) ∧
      (P_in i = pauliId n → ρ.exp_val (sgn i • pauliHerm (P_in i)) = sgn i)) ∧
    -- (2) Large-list consequences when `M₀ > a^{-2}`
    ((a⁻¹ ^ 2 < (M₀ : ℝ)) →
      M₀ < 4 ^ n ∧ 4 ≤ n ∧ (2 : ℝ) ^ (-(n : ℝ)) < a ∧ 16 ≤ J) ∧
    -- (3) Direct-reading branch: union bound `< 2^{-8 J}`
    (let μ_dir := probProdPi (fun i : Fin L => probProdPi (fun _ : Fin K_dir => (pauliPOVM (labels i)).measure ρ))
     let est_dir : (∀ _ : Fin L, Fin K_dir → Qubit) → Fin L → ℝ :=
       fun x i => (K_dir : ℝ)⁻¹ * ∑ t : Fin K_dir, (if x i t = 0 then (1 : ℝ) else -1)
     probEvent μ_dir (fun x => ∃ i : Fin L, a ≤ |est_dir x i - ρ.exp_val (pauliHerm (labels i))|) <
       (2 : ℝ) ^ (-(8 * (J : ℝ)))) ∧
    -- (4) Bell pilot branch: exact mean `b_i^2` and union bound `< 2^{-8 J}`
    (let μ_bell := probProdPi (fun _ : Fin V_J => (bellPOVM n).measure (ρ ⊗ᴹ ρ))
     let p_est : (Fin V_J → (Fin n → Qubit × Qubit)) → Fin L → ℝ :=
       fun xs i => (V_J : ℝ)⁻¹ * ∑ t : Fin V_J, (bellPauliSign (labels i) (xs t) / 4)
     (∀ i : Fin L, probExpect μ_bell (fun xs => p_est xs i) = (ρ.exp_val ((1 / 2 : ℝ) • pauliHerm (labels i))) ^ 2) ∧
     probEvent μ_bell (fun xs => ∃ i : Fin L,
       η₀ * a ^ 2 ≤ |p_est xs i - (ρ.exp_val ((1 / 2 : ℝ) • pauliHerm (labels i))) ^ 2|) <
       (2 : ℝ) ^ (-(8 * (J : ℝ)))) ∧
    -- (5) Post-screening rounding error `< ε`
    (∀ (i : Fin L) (p_i : ℝ),
      let μ_i := ρ.exp_val (pauliHerm (labels i))
      let b_i := ρ.exp_val ((1 / 2 : ℝ) • pauliHerm (labels i))
      |p_i - b_i ^ 2| ≤ η₀ * a ^ 2 →
      (p_i < 2 * a ^ 2 → |μ_i| < 3 * a ∧ |μ_i| < ε) ∧
      (2 * a ^ 2 ≤ p_i →
        a ≤ |b_i| ∧
        |Real.sqrt p_i - abs b_i| ≤ η₀ * a ∧
        let mag_round : ℝ := a * (Int.floor (2 * Real.sqrt p_i / a) : ℝ)
        let sgn_b : ℝ := if 0 ≤ b_i then 1 else -1
        |sgn_b * mag_round - μ_i| ≤ (1 + 2 * η₀) * a ∧
        |sgn_b * mag_round - μ_i| < ε)) := by
  intro M₀
  have ha_le_8 : a ≤ 1 / 8 := by linarith
  have hJ1 : 1 ≤ J := by
    rcases hJ_pow4 with ⟨k_J, hk, rfl⟩
    exact Nat.one_le_pow k_J 4 (by norm_num)
  have hL_le_M0 : L ≤ M₀ := le_max_right 2 L
  -- (1) Sign factoring & exact identity
  have h1 : ∀ i : Fin M, ρ.exp_val (sgn i • pauliHerm (P_in i)) = sgn i * ρ.exp_val (pauliHerm (P_in i)) ∧
      (P_in i = pauliId n → ρ.exp_val (sgn i • pauliHerm (P_in i)) = sgn i) := by
    intro i
    have hfac : ρ.exp_val (sgn i • pauliHerm (P_in i)) = sgn i * ρ.exp_val (pauliHerm (P_in i)) := by
      change ⟪ρ.M, sgn i • pauliHerm (P_in i)⟫ = _; rw [real_inner_smul_right]; rfl
    refine ⟨hfac, fun hid => by rw [hfac, hid, pauliHerm_pauliId_exp_val, mul_one]⟩
  -- (2) Large-list consequences when `M₀ > a^{-2}`
  have h2 : a⁻¹ ^ 2 < (M₀ : ℝ) → M₀ < 4 ^ n ∧ 4 ≤ n ∧ (2 : ℝ) ^ (-(n : ℝ)) < a ∧ 16 ≤ J := by
    intro hM0_gt
    have ha_inv_sq : (64 : ℝ) ≤ a⁻¹ ^ 2 := by
      have h8 : (8 : ℝ) ≤ a⁻¹ := by rw [le_inv_comm₀ (by norm_num) ha_pos]; linarith
      nlinarith
    have hM0_gt64 : 64 < M₀ := by
      have : (64 : ℝ) < (M₀ : ℝ) := by linarith
      exact_mod_cast this
    have hM0_eq_L : M₀ = L := max_eq_right (by omega)
    -- `L` distinct non-identity elements of `PauliString n` (`|PauliString n| = 4^n`) => `L < 4^n`
    have hcard_P : Fintype.card (PauliString n) = 4 ^ n := by
      rw [Fintype.card_fun, Fintype.card_fin]
      have hP1 : Fintype.card Pauli1 = 4 := by decide
      rw [hP1]
    have hL_lt_4n : L < 4 ^ n := by
      have himg_sub : Finset.univ.image labels ⊆ Finset.univ.erase (pauliId n) := by
        intro Q hQ
        rcases Finset.mem_image.mp hQ with ⟨i, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨hlabels_ne_id i, Finset.mem_univ _⟩
      have hcard_le := Finset.card_le_card himg_sub
      rw [Finset.card_image_of_injective _ hlabels_inj, Finset.card_univ, Fintype.card_fin,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_P] at hcard_le
      have h4pos : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
      omega
    have hM0_lt_4n : M₀ < 4 ^ n := by omega
    have hn4 : 4 ≤ n := by
      by_contra hlt; push Not at hlt
      have : 4 ^ n ≤ 4 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this; omega
    have ha_gt : (2 : ℝ) ^ (-(n : ℝ)) < a := by
      have h1 : a⁻¹ ^ 2 < (4 ^ n : ℝ) := by
        have hM4 : (M₀ : ℝ) < (4 ^ n : ℝ) := by exact_mod_cast hM0_lt_4n
        linarith
      have h4eq : (4 ^ n : ℝ) = ((2 : ℝ) ^ n) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4eq] at h1
      have hinv_lt : a⁻¹ < (2 : ℝ) ^ n := by
        nlinarith [inv_pos.mpr ha_pos, pow_pos (by norm_num : (0 : ℝ) < 2) n]
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
      have hlt : ((2 : ℝ) ^ n)⁻¹ < a := by
        rw [inv_lt_comm₀ h2n_pos ha_pos]; exact hinv_lt
      rwa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hJ16 : 16 ≤ J := by
      rcases hJ_pow4 with ⟨k_J, hk, rfl⟩
      by_contra hlt; push Not at hlt
      have hk1 : k_J = 1 := by
        by_contra hne
        have : 2 ≤ k_J := by omega
        have : 4 ^ 2 ≤ 4 ^ k_J := Nat.pow_le_pow_right (by norm_num) this
        norm_num at this; omega
      subst hk1
      norm_num at hJ_ge; omega
    exact ⟨hM0_lt_4n, hn4, ha_gt, hJ16⟩
  -- (3) Direct-reading branch union bound `< 2^{-8 J}`
  have h3 :
      let μ_dir := probProdPi (fun i : Fin L => probProdPi (fun _ : Fin K_dir => (pauliPOVM (labels i)).measure ρ))
      let est_dir : (∀ _ : Fin L, Fin K_dir → Qubit) → Fin L → ℝ :=
        fun x i => (K_dir : ℝ)⁻¹ * ∑ t : Fin K_dir, (if x i t = 0 then (1 : ℝ) else -1)
      probEvent μ_dir (fun x => ∃ i : Fin L, a ≤ |est_dir x i - ρ.exp_val (pauliHerm (labels i))|) <
        (2 : ℝ) ^ (-(8 * (J : ℝ))) := by
    intro μ_dir est_dir
    have hbi := probEvent_biUnion_le μ_dir Finset.univ
      (fun (i : Fin L) (x : ∀ _ : Fin L, Fin K_dir → Qubit) =>
        a ≤ |est_dir x i - ρ.exp_val (pauliHerm (labels i))|)
    have heq_ev : probEvent μ_dir (fun x => ∃ i : Fin L, a ≤ |est_dir x i - ρ.exp_val (pauliHerm (labels i))|) =
        probEvent μ_dir (fun x => ∃ i ∈ (Finset.univ : Finset (Fin L)),
          a ≤ |est_dir x i - ρ.exp_val (pauliHerm (labels i))|) := by
      congr 1; funext x; simp
    rw [heq_ev]
    have hsingle : ∀ i : Fin L,
        probEvent μ_dir (fun x => a ≤ |est_dir x i - ρ.exp_val (pauliHerm (labels i))|) ≤
          2 * Real.exp (-20 * (J : ℝ)) := by
      intro i
      -- Marginalize `μ_dir` onto coordinate `i`
      have hmarg : probEvent μ_dir (fun x => a ≤ |est_dir x i - ρ.exp_val (pauliHerm (labels i))|) =
          probEvent (probProdPi (fun _ : Fin K_dir => (pauliPOVM (labels i)).measure ρ))
            (fun y => a ≤ |((K_dir : ℝ)⁻¹ * ∑ t : Fin K_dir, (if y t = 0 then (1 : ℝ) else -1)) -
              ρ.exp_val (pauliHerm (labels i))|) := by
        rw [probEvent_eq_expect, probEvent_eq_expect]
        let f : Fin L → (Fin K_dir → Qubit) → ℝ := fun j y =>
          if j = i then
            (if a ≤ |((K_dir : ℝ)⁻¹ * ∑ t : Fin K_dir, (if y t = 0 then (1 : ℝ) else -1)) -
              ρ.exp_val (pauliHerm (labels i))| then 1 else 0)
          else 1
        have hpf : ∀ x : ∀ _ : Fin L, Fin K_dir → Qubit,
            (if a ≤ |est_dir x i - ρ.exp_val (pauliHerm (labels i))| then (1 : ℝ) else 0) =
            ∏ j : Fin L, f j (x j) := fun x => by
          rw [Finset.prod_eq_single i]
          · simp [f, est_dir]
          · intro j _ hji; simp [f, hji]
          · simp
        simp_rw [hpf]
        rw [probExpect_prodPi_prod _ f, Finset.prod_eq_single i]
        · simp [f]
        · intro j _ hji
          have hf1 : f j = fun _ => (1 : ℝ) := by funext y; simp [f, hji]
          rw [hf1, probExpect_const]
        · simp
      rw [hmarg]
      have hK_rpos : (0 : ℝ) < (K_dir : ℝ) := Nat.cast_pos.mpr hK_pos
      have hh := hoeffding_avg hK_pos (fun _ : Fin K_dir => (pauliPOVM (labels i)).measure ρ)
        (fun _ b => if b = 0 then (1 : ℝ) else -1) (a := -1) (b := 1) (by norm_num)
        (fun _ b => by split_ifs <;> norm_num) ha_pos.le
      have hmean_eq : (K_dir : ℝ)⁻¹ * ∑ _t : Fin K_dir,
          probExpect ((pauliPOVM (labels i)).measure ρ) (fun b => if b = 0 then (1 : ℝ) else -1) =
          ρ.exp_val (pauliHerm (labels i)) := by
        simp_rw [pauliPOVM_expect, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hK_rpos.ne', one_mul]
      dsimp only at hh
      rw [hmean_eq] at hh
      refine hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      have hKa : 40 * (J : ℝ) ≤ (K_dir : ℝ) * a ^ 2 := (div_le_iff₀ (by positivity)).mp hK_ge
      have hrew : -2 * (K_dir : ℝ) * a ^ 2 / (1 - -1 : ℝ) ^ 2 = -((K_dir : ℝ) * a ^ 2) / 2 := by ring
      rw [hrew]; linarith
    calc probEvent μ_dir (fun x => ∃ i ∈ (Finset.univ : Finset (Fin L)),
          a ≤ |est_dir x i - ρ.exp_val (pauliHerm (labels i))|)
        ≤ ∑ i : Fin L, probEvent μ_dir (fun x => a ≤ |est_dir x i - ρ.exp_val (pauliHerm (labels i))|) := hbi
      _ ≤ ∑ _i : Fin L, (2 * Real.exp (-20 * (J : ℝ))) := Finset.sum_le_sum fun i _ => hsingle i
      _ = 2 * (L : ℝ) * Real.exp (-20 * (J : ℝ)) := by simp [Finset.sum_const]; ring
      _ ≤ 2 * (M₀ : ℝ) * Real.exp (-20 * (J : ℝ)) := by
          have hLM : (L : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hL_le_M0
          nlinarith [Real.exp_pos (-20 * (J : ℝ))]
      _ < (2 : ℝ) ^ (-(8 * (J : ℝ))) := two_mul_M0_mul_exp_neg_20_lt hJ1 hJ_ge
  -- (4) Bell-pilot branch: exact mean `b_i^2` and union bound `< 2^{-8 J}`
  have h4 :
      let μ_bell := probProdPi (fun _ : Fin V_J => (bellPOVM n).measure (ρ ⊗ᴹ ρ))
      let p_est : (Fin V_J → (Fin n → Qubit × Qubit)) → Fin L → ℝ :=
        fun xs i => (V_J : ℝ)⁻¹ * ∑ t : Fin V_J, (bellPauliSign (labels i) (xs t) / 4)
      (∀ i : Fin L, probExpect μ_bell (fun xs => p_est xs i) = (ρ.exp_val ((1 / 2 : ℝ) • pauliHerm (labels i))) ^ 2) ∧
      probEvent μ_bell (fun xs => ∃ i : Fin L,
        η₀ * a ^ 2 ≤ |p_est xs i - (ρ.exp_val ((1 / 2 : ℝ) • pauliHerm (labels i))) ^ 2|) <
        (2 : ℝ) ^ (-(8 * (J : ℝ))) := by
    intro μ_bell p_est
    have hper : ∀ i : Fin L,
        probExpect μ_bell (fun xs => p_est xs i) = (ρ.exp_val ((1 / 2 : ℝ) • pauliHerm (labels i))) ^ 2 ∧
        probEvent μ_bell (fun xs =>
          η₀ * a ^ 2 ≤ |p_est xs i - (ρ.exp_val ((1 / 2 : ℝ) • pauliHerm (labels i))) ^ 2|) ≤
          2 * Real.exp (-20 * (J : ℝ)) := by
      intro i
      have hbc := bell_comparison_charge_tail ρ ρ (labels i) hη₀_pos hc₁_pos hc₁_le ha_pos hJ1 hV_pos hV_ge
      refine ⟨by simpa [sq] using hbc.1, ?_⟩
      have ht1 := hbc.2.1 1 zero_le_one
      simp only [one_mul, one_pow, mul_one, ← sq] at ht1
      refine ht1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
      linarith
    refine ⟨fun i => (hper i).1, ?_⟩
    have hbi := probEvent_biUnion_le μ_bell Finset.univ
      (fun (i : Fin L) (xs : Fin V_J → (Fin n → Qubit × Qubit)) =>
        η₀ * a ^ 2 ≤ |p_est xs i - (ρ.exp_val ((1 / 2 : ℝ) • pauliHerm (labels i))) ^ 2|)
    have heq_ev : probEvent μ_bell (fun xs => ∃ i : Fin L,
          η₀ * a ^ 2 ≤ |p_est xs i - (ρ.exp_val ((1 / 2 : ℝ) • pauliHerm (labels i))) ^ 2|) =
        probEvent μ_bell (fun xs => ∃ i ∈ (Finset.univ : Finset (Fin L)),
          η₀ * a ^ 2 ≤ |p_est xs i - (ρ.exp_val ((1 / 2 : ℝ) • pauliHerm (labels i))) ^ 2|) := by
      congr 1; funext xs; simp
    rw [heq_ev]
    calc probEvent μ_bell (fun xs => ∃ i ∈ (Finset.univ : Finset (Fin L)),
          η₀ * a ^ 2 ≤ |p_est xs i - (ρ.exp_val ((1 / 2 : ℝ) • pauliHerm (labels i))) ^ 2|)
        ≤ ∑ i : Fin L, probEvent μ_bell (fun xs =>
            η₀ * a ^ 2 ≤ |p_est xs i - (ρ.exp_val ((1 / 2 : ℝ) • pauliHerm (labels i))) ^ 2|) := hbi
      _ ≤ ∑ _i : Fin L, (2 * Real.exp (-20 * (J : ℝ))) := Finset.sum_le_sum fun i _ => (hper i).2
      _ = 2 * (L : ℝ) * Real.exp (-20 * (J : ℝ)) := by simp [Finset.sum_const]; ring
      _ ≤ 2 * (M₀ : ℝ) * Real.exp (-20 * (J : ℝ)) := by
          have hLM : (L : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hL_le_M0
          nlinarith [Real.exp_pos (-20 * (J : ℝ))]
      _ < (2 : ℝ) ^ (-(8 * (J : ℝ))) := two_mul_M0_mul_exp_neg_20_lt hJ1 hJ_ge
  -- (5) Post-screening rounding accuracy
  have h5 : ∀ (i : Fin L) (p_i : ℝ),
      let μ_i := ρ.exp_val (pauliHerm (labels i))
      let b_i := ρ.exp_val ((1 / 2 : ℝ) • pauliHerm (labels i))
      |p_i - b_i ^ 2| ≤ η₀ * a ^ 2 →
      (p_i < 2 * a ^ 2 → |μ_i| < 3 * a ∧ |μ_i| < ε) ∧
      (2 * a ^ 2 ≤ p_i →
        a ≤ |b_i| ∧
        |Real.sqrt p_i - abs b_i| ≤ η₀ * a ∧
        let mag_round : ℝ := a * (Int.floor (2 * Real.sqrt p_i / a) : ℝ)
        let sgn_b : ℝ := if 0 ≤ b_i then 1 else -1
        |sgn_b * mag_round - μ_i| ≤ (1 + 2 * η₀) * a ∧
        |sgn_b * mag_round - μ_i| < ε) := by
    intro i p_i μ_i b_i hp
    have hμ_eq : μ_i = 2 * b_i := by
      have hb : b_i = (1 / 2 : ℝ) * μ_i := by
        dsimp [b_i, μ_i]; change ⟪ρ.M, (1 / 2 : ℝ) • pauliHerm (labels i)⟫ = _; rw [real_inner_smul_right]; rfl
      linarith
    constructor
    · intro hp_lt
      have hb2_lt : b_i ^ 2 < (9 / 4 : ℝ) * a ^ 2 := by
        have := (abs_le.mp hp).1; nlinarith [sq_nonneg a]
      have hμ2_lt : μ_i ^ 2 < (3 * a) ^ 2 := by rw [hμ_eq]; nlinarith
      have hμ_lt : |μ_i| < 3 * a := by
        rw [← sq_abs] at hμ2_lt
        nlinarith [abs_nonneg μ_i]
      exact ⟨hμ_lt, by linarith⟩
    · intro hp_ge
      have hba : a ≤ |b_i| := by
        have hlo : (2 - η₀) * a ^ 2 ≤ b_i ^ 2 := by
          have := (abs_le.mp hp).2; nlinarith [sq_nonneg a]
        have ha2 : a ^ 2 ≤ |b_i| ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg a]
        nlinarith [abs_nonneg b_i]
      have hp_nn : 0 ≤ p_i := by nlinarith [sq_nonneg a]
      have hsqrt_err : |Real.sqrt p_i - abs b_i| ≤ η₀ * a := by
        have hsum_ge : a ≤ Real.sqrt p_i + |b_i| := by linarith [Real.sqrt_nonneg p_i]
        have hdiff : (Real.sqrt p_i - |b_i|) * (Real.sqrt p_i + |b_i|) = p_i - b_i ^ 2 := by
          have h1 : Real.sqrt p_i ^ 2 = p_i := Real.sq_sqrt hp_nn
          have h2 : |b_i| ^ 2 = b_i ^ 2 := sq_abs b_i
          nlinarith
        have habs_prod : |Real.sqrt p_i - abs b_i| * (Real.sqrt p_i + |b_i|) = |p_i - b_i ^ 2| := by
          rw [← abs_of_nonneg (by linarith : 0 ≤ Real.sqrt p_i + |b_i|), ← abs_mul, hdiff]
        have hle : |Real.sqrt p_i - abs b_i| * a ≤ η₀ * a ^ 2 := by
          calc |Real.sqrt p_i - abs b_i| * a
              ≤ |Real.sqrt p_i - abs b_i| * (Real.sqrt p_i + |b_i|) :=
                mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
            _ = |p_i - b_i ^ 2| := habs_prod
            _ ≤ η₀ * a ^ 2 := hp
        exact le_of_mul_le_mul_right (by linarith [show η₀ * a * a = η₀ * a ^ 2 by ring] :
          |Real.sqrt p_i - abs b_i| * a ≤ (η₀ * a) * a) ha_pos
      refine ⟨hba, hsqrt_err, ?_⟩
      intro mag_round sgn_b
      have hfloor_lo : 2 * Real.sqrt p_i - a < mag_round := by
        have hlt := Int.sub_one_lt_floor (2 * Real.sqrt p_i / a)
        have hmul := mul_lt_mul_of_pos_left hlt ha_pos
        dsimp [mag_round]
        have heq : a * (2 * Real.sqrt p_i / a - 1) = 2 * Real.sqrt p_i - a := by
          rw [mul_sub, mul_div_cancel₀ _ ha_pos.ne', mul_one]
        linarith only [hmul, heq]
      have hfloor_hi : mag_round ≤ 2 * Real.sqrt p_i := by
        have hle := Int.floor_le (2 * Real.sqrt p_i / a)
        have hmul := mul_le_mul_of_nonneg_left hle ha_pos.le
        dsimp [mag_round]
        have heq : a * (2 * Real.sqrt p_i / a) = 2 * Real.sqrt p_i :=
          mul_div_cancel₀ _ ha_pos.ne'
        linarith only [hmul, heq]
      have hround_diff : |mag_round - 2 * Real.sqrt p_i| ≤ a := by
        rw [abs_le]; constructor <;> linarith only [hfloor_lo, hfloor_hi]
      have hsgn_b_mul : sgn_b * (2 * |b_i|) = μ_i := by
        rw [hμ_eq]
        dsimp [sgn_b]
        split_ifs with hb
        · rw [abs_of_nonneg hb]; ring
        · rw [abs_of_neg (not_le.mp hb)]; ring
      have hsgn_abs : |sgn_b| = 1 := by dsimp [sgn_b]; split_ifs <;> norm_num
      have herr : |sgn_b * mag_round - μ_i| ≤ (1 + 2 * η₀) * a := by
        rw [← hsgn_b_mul, ← mul_sub, abs_mul, hsgn_abs, one_mul]
        have hsplit : mag_round - 2 * |b_i| = (mag_round - 2 * Real.sqrt p_i) + 2 * (Real.sqrt p_i - |b_i|) := by ring
        rw [hsplit]
        calc |(mag_round - 2 * Real.sqrt p_i) + 2 * (Real.sqrt p_i - |b_i|)|
            ≤ |mag_round - 2 * Real.sqrt p_i| + |2 * (Real.sqrt p_i - |b_i|)| := abs_add_le _ _
          _ = |mag_round - 2 * Real.sqrt p_i| + 2 * |Real.sqrt p_i - abs b_i| := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ ≤ a + 2 * (η₀ * a) := by linarith only [hround_diff, hsqrt_err]
          _ = (1 + 2 * η₀) * a := by ring
      have herr_lt : |sgn_b * mag_round - μ_i| < ε := by
        have h2ηa : 2 * η₀ * a ≤ a := by
          have : 2 * η₀ ≤ 1 := by linarith only [hη₀_le]
          calc 2 * η₀ * a ≤ 1 * a := mul_le_mul_of_nonneg_right this ha_pos.le
            _ = a := one_mul a
        have hexp : (1 + 2 * η₀) * a = a + 2 * η₀ * a := by ring
        linarith only [herr, hexp, h2ηa, ha_pos, ha_le]
      exact ⟨herr, herr_lt⟩
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ## 2. Central-Pauli Sector Dephasing & Holevo Bounds (`sec_pauli_core.tex:121–138`, `app_full_pair.tex:28–30`) -/

/-- Single-qubit Pauli product modulo phase (`I, X, Y, Z` form `ZMod 2 × ZMod 2`). -/
def pauli1Mul : Pauli1 → Pauli1 → Pauli1
  | .I, q => q
  | p, .I => p
  | .X, .X => .I
  | .Y, .Y => .I
  | .Z, .Z => .I
  | .X, .Y => .Z
  | .Y, .X => .Z
  | .Y, .Z => .X
  | .Z, .Y => .X
  | .Z, .X => .Y
  | .X, .Z => .Y

/-- Complex phase `c ∈ {±1, ±i}` in `pauli1Mat p * pauli1Mat q = c • pauli1Mat (pauli1Mul p q)`. -/
def pauli1MulPhase : Pauli1 → Pauli1 → ℂ
  | .I, _ => 1
  | _, .I => 1
  | .X, .X => 1
  | .Y, .Y => 1
  | .Z, .Z => 1
  | .X, .Y => Complex.I
  | .Y, .X => -Complex.I
  | .Y, .Z => Complex.I
  | .Z, .Y => -Complex.I
  | .Z, .X => Complex.I
  | .X, .Z => -Complex.I

lemma pauli1Mul_comm (p q : Pauli1) : pauli1Mul p q = pauli1Mul q p := by
  cases p <;> cases q <;> rfl

lemma pauli1Mul_assoc (p q r : Pauli1) : pauli1Mul (pauli1Mul p q) r = pauli1Mul p (pauli1Mul q r) := by
  cases p <;> cases q <;> cases r <;> rfl

lemma pauli1Mul_self (p : Pauli1) : pauli1Mul p p = .I := by
  cases p <;> rfl

lemma pauli1Mul_I_left (p : Pauli1) : pauli1Mul .I p = p := by cases p <;> rfl
lemma pauli1Mul_I_right (p : Pauli1) : pauli1Mul p .I = p := by cases p <;> rfl

lemma pauli1Mat_mul_eq (p q : Pauli1) :
    pauli1Mat p * pauli1Mat q = pauli1MulPhase p q • pauli1Mat (pauli1Mul p q) := by
  cases p <;> cases q <;>
    (ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauli1Mat, pauli1Mul, pauli1MulPhase, Qubit.X, Qubit.Y, Qubit.Z,
        Matrix.mul_apply, Fin.sum_univ_two])

lemma pauli1MulPhase_norm (p q : Pauli1) : ‖pauli1MulPhase p q‖ = 1 := by
  cases p <;> cases q <;> simp [pauli1MulPhase]

/-- Componentwise Pauli-string multiplication (modulo global phase). -/
def pauliMul {n : ℕ} (P Q : PauliString n) : PauliString n :=
  fun k => pauli1Mul (P k) (Q k)

/-- Global unit-modulus phase in `pauliMat P * pauliMat Q = pauliMulPhase P Q • pauliMat (pauliMul P Q)`. -/
def pauliMulPhase {n : ℕ} (P Q : PauliString n) : ℂ :=
  ∏ k : Fin n, pauli1MulPhase (P k) (Q k)

lemma pauliMul_comm {n : ℕ} (P Q : PauliString n) : pauliMul P Q = pauliMul Q P :=
  funext fun k => pauli1Mul_comm (P k) (Q k)

lemma pauliMul_assoc {n : ℕ} (P Q R : PauliString n) :
    pauliMul (pauliMul P Q) R = pauliMul P (pauliMul Q R) :=
  funext fun k => pauli1Mul_assoc (P k) (Q k) (R k)

lemma pauliMul_self {n : ℕ} (P : PauliString n) : pauliMul P P = pauliId n :=
  funext fun k => pauli1Mul_self (P k)

lemma pauliMul_id_left {n : ℕ} (P : PauliString n) : pauliMul (pauliId n) P = P :=
  funext fun k => pauli1Mul_I_left (P k)

lemma pauliMul_id_right {n : ℕ} (P : PauliString n) : pauliMul P (pauliId n) = P :=
  funext fun k => pauli1Mul_I_right (P k)

lemma pauliMulPhase_norm {n : ℕ} (P Q : PauliString n) : ‖pauliMulPhase P Q‖ = 1 := by
  unfold pauliMulPhase
  rw [norm_prod]
  exact Finset.prod_eq_one fun k _ => pauli1MulPhase_norm (P k) (Q k)

lemma pauliMulPhase_ne_zero {n : ℕ} (P Q : PauliString n) : pauliMulPhase P Q ≠ 0 := by
  intro h; have := pauliMulPhase_norm P Q; rw [h, norm_zero] at this; norm_num at this

lemma pauliMat_mul_eq {n : ℕ} (P Q : PauliString n) :
    pauliMat P * pauliMat Q = pauliMulPhase P Q • pauliMat (pauliMul P Q) := by
  ext x z
  rw [pauliMat_mul_apply, Matrix.smul_apply, smul_eq_mul, pauliMulPhase, pauliMat_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h1 := congrFun (congrFun (pauli1Mat_mul_eq (P k) (Q k)) (x k)) (z k)
  simpa [Matrix.mul_apply, pauliMul] using h1

lemma pauliSymplectic_pauliMul_left {n : ℕ} (P Q R : PauliString n) :
    pauliSymplectic (pauliMul P Q) R = pauliSymplectic P R + pauliSymplectic Q R := by
  unfold pauliSymplectic pauliMul
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases P k <;> cases Q k <;> cases R k <;> decide

lemma pauliSymplectic_pauliId_left {n : ℕ} (R : PauliString n) :
    pauliSymplectic (pauliId n) R = 0 := by
  unfold pauliSymplectic pauliId
  exact Finset.sum_eq_zero fun k _ => by cases R k <;> decide

/-- Canonical Hermitian Pauli string `pauliProdStr P v` corresponding to `∏_i P_i^{v_i}`
    (modulo global phase). -/
def pauliProdStrAux {n M : ℕ} (P : Fin M → PauliString n) (v : Fin M → ZMod 2) :
    (k : ℕ) → k ≤ M → PauliString n
  | 0, _ => pauliId n
  | k + 1, hk =>
      if v ⟨k, hk⟩ = 1 then
        pauliMul (pauliProdStrAux P v k (Nat.le_of_succ_le hk)) (P ⟨k, hk⟩)
      else
        pauliProdStrAux P v k (Nat.le_of_succ_le hk)

def pauliProdStr {n M : ℕ} (P : Fin M → PauliString n) (v : Fin M → ZMod 2) : PauliString n :=
  pauliProdStrAux P v M le_rfl

lemma pauliProdStr_zero {n M : ℕ} (P : Fin M → PauliString n) :
    pauliProdStr P 0 = pauliId n := by
  suffices ∀ (k : ℕ) (hk : k ≤ M), pauliProdStrAux P 0 k hk = pauliId n from this M le_rfl
  intro k
  induction k with
  | zero => intro _; rfl
  | succ r ih => intro hr; simp [pauliProdStrAux, ih (Nat.le_of_succ_le hr)]

lemma pauliProdStr_single {n M : ℕ} (P : Fin M → PauliString n) (i : Fin M) :
    pauliProdStr P (Pi.single i (1 : ZMod 2)) = P i := by
  suffices ∀ (k : ℕ) (hk : k ≤ M),
      pauliProdStrAux P (Pi.single i (1 : ZMod 2)) k hk =
        if i.val < k then P i else pauliId n by
    simpa [pauliProdStr, i.isLt] using this M le_rfl
  intro k
  induction k with
  | zero => intro _; simp [pauliProdStrAux]
  | succ r ih =>
    intro hr
    simp only [pauliProdStrAux]
    by_cases hri : (⟨r, hr⟩ : Fin M) = i
    · subst hri
      have h1 : Pi.single (M := fun _ => ZMod 2) (⟨r, hr⟩ : Fin M) (1 : ZMod 2) ⟨r, hr⟩ = 1 := by
        simp
      rw [ite_eq_left h1, ih (Nat.le_of_succ_le hr), ite_eq_right (lt_irrefl r), pauliMul_id_left,
        ite_eq_left (Nat.lt_succ_self r)]
    · have h0 : Pi.single (M := fun _ => ZMod 2) i (1 : ZMod 2) ⟨r, hr⟩ ≠ 1 := by
        rw [Pi.single_eq_of_ne hri]; decide
      rw [ite_eq_right h0, ih (Nat.le_of_succ_le hr)]
      have hiff : i.val < r ↔ i.val < r + 1 := by
        have hne : i.val ≠ r := fun h => hri (Fin.ext h.symm)
        omega
      by_cases hlt : i.val < r
      · rw [ite_eq_left hlt, ite_eq_left (hiff.mp hlt)]
      · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt (hiff.mpr h))]

lemma pauliProdStr_add {n M : ℕ} (P : Fin M → PauliString n) (u v : Fin M → ZMod 2) :
    pauliProdStr P (u + v) = pauliMul (pauliProdStr P u) (pauliProdStr P v) := by
  suffices ∀ (k : ℕ) (hk : k ≤ M),
      pauliProdStrAux P (u + v) k hk =
        pauliMul (pauliProdStrAux P u k hk) (pauliProdStrAux P v k hk) from this M le_rfl
  intro k
  induction k with
  | zero => intro _; simp [pauliProdStrAux, pauliMul_id_left]
  | succ r ih =>
    intro hr
    simp only [pauliProdStrAux, Pi.add_apply]
    rw [ih (Nat.le_of_succ_le hr)]
    set A := pauliProdStrAux P u r (Nat.le_of_succ_le hr)
    set B := pauliProdStrAux P v r (Nat.le_of_succ_le hr)
    set Q := P ⟨r, hr⟩
    have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz (u ⟨r, hr⟩) with hu | hu <;> rcases hz (v ⟨r, hr⟩) with hv | hv
    · simp [hu, hv]
    · simp only [hu, hv, zero_add, ↓reduceIte, zero_ne_one]; exact pauliMul_assoc A B Q
    · simp only [hu, hv, add_zero, ↓reduceIte, zero_ne_one]
      rw [pauliMul_assoc A B Q, pauliMul_comm B Q, ← pauliMul_assoc]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp only [hu, hv, h11, zero_ne_one, ↓reduceIte]
      rw [pauliMul_assoc A Q (pauliMul B Q), ← pauliMul_assoc Q B Q, pauliMul_comm Q B,
        pauliMul_assoc B Q Q, pauliMul_self, pauliMul_id_right]

lemma pauliSymplectic_pauliProdStr {n M : ℕ} (P : Fin M → PauliString n)
    (v : Fin M → ZMod 2) (i : Fin M) :
    pauliSymplectic (pauliProdStr P v) (P i) = (pauliCommMatrix P *ᵥ v) i := by
  suffices ∀ (k : ℕ) (hk : k ≤ M),
      pauliSymplectic (pauliProdStrAux P v k hk) (P i) =
        ∑ j : Fin k, pauliCommMatrix P i ⟨j.val, by omega⟩ * v ⟨j.val, by omega⟩ by
    have h := this M le_rfl
    simpa [pauliProdStr, Matrix.mulVec, dotProduct] using h
  intro k
  induction k with
  | zero =>
    intro _; simp [pauliProdStrAux, pauliSymplectic_pauliId_left]
  | succ r ih =>
    intro hr
    rw [Fin.sum_univ_castSucc]
    simp only [pauliProdStrAux, Fin.val_castSucc, Fin.val_last]
    have hz : v ⟨r, hr⟩ = 0 ∨ v ⟨r, hr⟩ = 1 := by generalize v ⟨r, hr⟩ = x; revert x; decide
    rcases hz with h0 | h1
    · rw [ite_eq_right (by rw [h0]; decide), ih (Nat.le_of_succ_le hr), h0, mul_zero, add_zero]
    · rw [ite_eq_left h1, pauliSymplectic_pauliMul_left, ih (Nat.le_of_succ_le hr), h1, mul_one,
        pauliCommMatrix, Matrix.of_apply, pauliSymplectic_symm]

/-- Any `v ∈ ker Γ` yields a central Hermitian Pauli string commuting with every `P i`. -/
lemma pauliProdStr_comm_of_mem_ker {n M : ℕ} (P : Fin M → PauliString n)
    {v : Fin M → ZMod 2} (hv : v ∈ LinearMap.ker (pauliCommMatrix P).mulVecLin) (i : Fin M) :
    pauliMat (pauliProdStr P v) * pauliMat (P i) = pauliMat (P i) * pauliMat (pauliProdStr P v) := by
  apply pauliMat_comm_of_symplectic_zero
  rw [pauliSymplectic_pauliProdStr]
  have h0 : pauliCommMatrix P *ᵥ v = 0 := hv
  exact congrFun h0 i

lemma pauliProdStr_comm_ker {n M : ℕ} (P : Fin M → PauliString n)
    {u v : Fin M → ZMod 2} (hu : u ∈ LinearMap.ker (pauliCommMatrix P).mulVecLin) :
    pauliMat (pauliProdStr P u) * pauliMat (pauliProdStr P v) =
      pauliMat (pauliProdStr P v) * pauliMat (pauliProdStr P u) := by
  suffices ∀ (k : ℕ) (hk : k ≤ M),
      pauliMat (pauliProdStr P u) * pauliMat (pauliProdStrAux P v k hk) =
        pauliMat (pauliProdStrAux P v k hk) * pauliMat (pauliProdStr P u) from this M le_rfl
  intro k
  induction k with
  | zero => intro _; simp [pauliProdStrAux, pauliMat_pauliId]
  | succ r ih =>
    intro hr
    simp only [pauliProdStrAux]
    split_ifs
    · have hmul := pauliMat_mul_eq (pauliProdStrAux P v r (Nat.le_of_succ_le hr)) (P ⟨r, hr⟩)
      have hne := pauliMulPhase_ne_zero (pauliProdStrAux P v r (Nat.le_of_succ_le hr)) (P ⟨r, hr⟩)
      have hcomm1 := ih (Nat.le_of_succ_le hr)
      have hcomm2 := pauliProdStr_comm_of_mem_ker P hu ⟨r, hr⟩
      have hprod : pauliMat (pauliProdStr P u) *
          (pauliMat (pauliProdStrAux P v r (Nat.le_of_succ_le hr)) * pauliMat (P ⟨r, hr⟩)) =
          (pauliMat (pauliProdStrAux P v r (Nat.le_of_succ_le hr)) * pauliMat (P ⟨r, hr⟩)) *
            pauliMat (pauliProdStr P u) := by
        rw [← Matrix.mul_assoc, hcomm1, Matrix.mul_assoc, hcomm2, ← Matrix.mul_assoc]
      rw [hmul, Matrix.mul_smul, Matrix.smul_mul] at hprod
      exact smul_right_injective _ hne hprod
    · exact ih (Nat.le_of_succ_le hr)

/-- The `ℂ`-subalgebra generated by `{pauliMat (P i) | i : Fin M}`. -/
def pauliAlg {n M : ℕ} (P : Fin M → PauliString n) :
    Subalgebra ℂ (Matrix (QubitVec n) (QubitVec n) ℂ) :=
  Algebra.adjoin ℂ (Set.range fun i : Fin M => pauliMat (P i))

/-- Every operator in `pauliAlg P` lies in the `ℂ`-linear span of `{pauliMat (pauliProdStr P v)}`. -/
lemma pauliAlg_le_span_pauliProdStr {n M : ℕ} (P : Fin M → PauliString n) :
    (pauliAlg P).toSubmodule ≤
      Submodule.span ℂ (Set.range fun v : Fin M → ZMod 2 => pauliMat (pauliProdStr P v)) := by
  let S : Submodule ℂ (Matrix (QubitVec n) (QubitVec n) ℂ) :=
    Submodule.span ℂ (Set.range fun v : Fin M → ZMod 2 => pauliMat (pauliProdStr P v))
  have h1 : (1 : Matrix (QubitVec n) (QubitVec n) ℂ) ∈ S := by
    rw [← pauliMat_pauliId, ← pauliProdStr_zero P]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hmul : ∀ X ∈ S, ∀ Y ∈ S, X * Y ∈ S := by
    intro X hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨u, rfl⟩ Y hY
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
      · rintro _ ⟨v, rfl⟩
        rw [pauliMat_mul_eq, ← pauliProdStr_add]
        exact S.smul_mem _ (Submodule.subset_span ⟨u + v, rfl⟩)
      · rw [Matrix.mul_zero]; exact S.zero_mem
      · intro A B _ _ hA hB; rw [Matrix.mul_add]; exact S.add_mem hA hB
      · intro c A _ hA; rw [Matrix.mul_smul]; exact S.smul_mem c hA
    · intro Y _; rw [Matrix.zero_mul]; exact S.zero_mem
    · intro A B _ _ hA hB Y hY; rw [Matrix.add_mul]; exact S.add_mem (hA Y hY) (hB Y hY)
    · intro c A _ hA Y hY; rw [Matrix.smul_mul]; exact S.smul_mem c (hA Y hY)
  let S_alg : Subalgebra ℂ (Matrix (QubitVec n) (QubitVec n) ℂ) :=
    { S with
      one_mem' := h1
      mul_mem' := fun {a b} ha hb => hmul a ha b hb
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact S.smul_mem c h1 }
  have hgen : Set.range (fun i : Fin M => pauliMat (P i)) ⊆ (S_alg : Set _) := by
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [← pauliProdStr_single P i]
    exact Submodule.subset_span ⟨Pi.single i 1, rfl⟩
  exact Algebra.adjoin_le hgen

/-- Orthogonal joint-eigenspace projector for commuting Hermitian involutions `Q_0, ..., Q_{r-1}`
    at sign vector `s : Fin r → ZMod 2`. -/
def commutingInvolutionProjAux {d : Type*} [Fintype d] [DecidableEq d] {r : ℕ}
    (Q : Fin r → Matrix d d ℂ) (s : Fin r → ZMod 2) : (k : ℕ) → k ≤ r → Matrix d d ℂ
  | 0, _ => 1
  | k + 1, hk =>
      let sgn : ℂ := if s ⟨k, hk⟩ = 0 then 1 else -1
      commutingInvolutionProjAux Q s k (Nat.le_of_succ_le hk) *
        ((1 / 2 : ℂ) • (1 + sgn • Q ⟨k, hk⟩))

def commutingInvolutionProj {d : Type*} [Fintype d] [DecidableEq d] {r : ℕ}
    (Q : Fin r → Matrix d d ℂ) (s : Fin r → ZMod 2) : Matrix d d ℂ :=
  commutingInvolutionProjAux Q s r le_rfl

lemma commutingInvolutionProj_props {d : Type*} [Fintype d] [DecidableEq d] {r : ℕ}
    (Q : Fin r → Matrix d d ℂ)
    (hH : ∀ a, (Q a).IsHermitian)
    (hsq : ∀ a, Q a * Q a = 1)
    (hcomm : ∀ a b, Q a * Q b = Q b * Q a) :
    (∀ s, (commutingInvolutionProj Q s).IsHermitian) ∧
    (∀ s, commutingInvolutionProj Q s * commutingInvolutionProj Q s = commutingInvolutionProj Q s) ∧
    (∀ s t, s ≠ t → commutingInvolutionProj Q s * commutingInvolutionProj Q t = 0) ∧
    (∑ s : Fin r → ZMod 2, commutingInvolutionProj Q s = 1) ∧
    (∀ s (a : Fin r), Q a * commutingInvolutionProj Q s =
      (if s a = 0 then (1 : ℂ) else -1) • commutingInvolutionProj Q s) ∧
    (∀ s (A : Matrix d d ℂ), (∀ a, A * Q a = Q a * A) →
      A * commutingInvolutionProj Q s = commutingInvolutionProj Q s * A) := by
  have hfac_H : ∀ (a : Fin r) (b : ZMod 2),
      (((1 / 2 : ℂ) • (1 + (if b = 0 then (1 : ℂ) else -1) • Q a))).IsHermitian := by
    intro a b
    show ((1 / 2 : ℂ) • (1 + (if b = 0 then (1 : ℂ) else -1) • Q a))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hH a]
    have hc1 : star (1 / 2 : ℂ) = 1 / 2 := by simp
    have hc2 : star (if b = 0 then (1 : ℂ) else -1) = if b = 0 then (1 : ℂ) else -1 := by
      split_ifs <;> simp
    rw [hc1, hc2]
  have hfac_comm : ∀ (a₁ a₂ : Fin r) (b₁ b₂ : ZMod 2),
      ((1 / 2 : ℂ) • (1 + (if b₁ = 0 then (1 : ℂ) else -1) • Q a₁)) *
        ((1 / 2 : ℂ) • (1 + (if b₂ = 0 then (1 : ℂ) else -1) • Q a₂)) =
      ((1 / 2 : ℂ) • (1 + (if b₂ = 0 then (1 : ℂ) else -1) • Q a₂)) *
        ((1 / 2 : ℂ) • (1 + (if b₁ = 0 then (1 : ℂ) else -1) • Q a₁)) := by
    intro a₁ a₂ b₁ b₂
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hcomm a₁ a₂]
    ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hfac_idem : ∀ (a : Fin r) (b : ZMod 2),
      ((1 / 2 : ℂ) • (1 + (if b = 0 then (1 : ℂ) else -1) • Q a)) *
        ((1 / 2 : ℂ) • (1 + (if b = 0 then (1 : ℂ) else -1) • Q a)) =
      (1 / 2 : ℂ) • (1 + (if b = 0 then (1 : ℂ) else -1) • Q a) := by
    intro a b
    by_cases hb : b = 0 <;>
      simp only [hb, ↓reduceIte, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hsq a] <;>
      (ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring)
  have hfac_orth : ∀ (a : Fin r) {b₁ b₂ : ZMod 2}, b₁ ≠ b₂ →
      ((1 / 2 : ℂ) • (1 + (if b₁ = 0 then (1 : ℂ) else -1) • Q a)) *
        ((1 / 2 : ℂ) • (1 + (if b₂ = 0 then (1 : ℂ) else -1) • Q a)) = 0 := by
    intro a b₁ b₂ hne
    have hcases : (b₁ = 0 ∧ b₂ = 1) ∨ (b₁ = 1 ∧ b₂ = 0) := by revert b₁ b₂ hne; decide
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hsq a]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul,
        ite_true, ite_false, one_ne_zero]; ring)
  have hfac_eig : ∀ (a : Fin r) (b : ZMod 2),
      Q a * ((1 / 2 : ℂ) • (1 + (if b = 0 then (1 : ℂ) else -1) • Q a)) =
        (if b = 0 then (1 : ℂ) else -1) • ((1 / 2 : ℂ) • (1 + (if b = 0 then (1 : ℂ) else -1) • Q a)) := by
    intro a b
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hsq a, smul_smul]
    by_cases hb : b = 0
    · simp only [hb, ↓reduceIte, one_mul, one_smul, add_comm]
    · simp only [hb, ↓reduceIte]; ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hcomm_aux : ∀ (k : ℕ) (hk : k ≤ r) (s : Fin r → ZMod 2) (A : Matrix d d ℂ),
      (∀ a, A * Q a = Q a * A) →
      A * commutingInvolutionProjAux Q s k hk = commutingInvolutionProjAux Q s k hk * A := by
    intro k
    induction k with
    | zero => intro _ _ A _; simp [commutingInvolutionProjAux]
    | succ m ih =>
      intro hm s A hA
      simp only [commutingInvolutionProjAux]
      have hfac_A : A * ((1 / 2 : ℂ) • (1 + (if s ⟨m, hm⟩ = 0 then (1 : ℂ) else -1) • Q ⟨m, hm⟩)) =
          ((1 / 2 : ℂ) • (1 + (if s ⟨m, hm⟩ = 0 then (1 : ℂ) else -1) • Q ⟨m, hm⟩)) * A := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hA ⟨m, hm⟩]
      rw [← Matrix.mul_assoc, ih (Nat.le_of_succ_le hm) s A hA, Matrix.mul_assoc, hfac_A, ← Matrix.mul_assoc]
  have hH_aux : ∀ (k : ℕ) (hk : k ≤ r) (s : Fin r → ZMod 2),
      (commutingInvolutionProjAux Q s k hk).IsHermitian := by
    intro k
    induction k with
    | zero => intro _ _; exact Matrix.isHermitian_one
    | succ m ih =>
      intro hm s
      show (commutingInvolutionProjAux Q s m (Nat.le_of_succ_le hm) *
        ((1 / 2 : ℂ) • (1 + (if s ⟨m, hm⟩ = 0 then (1 : ℂ) else -1) • Q ⟨m, hm⟩)))ᴴ = _
      rw [Matrix.conjTranspose_mul, ih (Nat.le_of_succ_le hm) s, hfac_H ⟨m, hm⟩ (s ⟨m, hm⟩)]
      exact hcomm_aux m (Nat.le_of_succ_le hm) s _ fun a => by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
          Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hcomm ⟨m, hm⟩ a]
  have hmul_aux : ∀ (k : ℕ) (hk : k ≤ r) (s t : Fin r → ZMod 2),
      commutingInvolutionProjAux Q s k hk * commutingInvolutionProjAux Q t k hk =
        if ∀ a : Fin k, s ⟨a.val, by omega⟩ = t ⟨a.val, by omega⟩ then
          commutingInvolutionProjAux Q s k hk
        else 0 := by
    intro k
    induction k with
    | zero => intro _ s t; simp [commutingInvolutionProjAux]
    | succ m ih =>
      intro hm s t
      simp only [commutingInvolutionProjAux]
      have hswap : ((1 / 2 : ℂ) • (1 + (if s ⟨m, hm⟩ = 0 then (1 : ℂ) else -1) • Q ⟨m, hm⟩)) *
          commutingInvolutionProjAux Q t m (Nat.le_of_succ_le hm) =
          commutingInvolutionProjAux Q t m (Nat.le_of_succ_le hm) *
            ((1 / 2 : ℂ) • (1 + (if s ⟨m, hm⟩ = 0 then (1 : ℂ) else -1) • Q ⟨m, hm⟩)) :=
        hcomm_aux m (Nat.le_of_succ_le hm) t _ fun a => by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
            Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hcomm ⟨m, hm⟩ a]
      calc (commutingInvolutionProjAux Q s m (Nat.le_of_succ_le hm) *
            ((1 / 2 : ℂ) • (1 + (if s ⟨m, hm⟩ = 0 then (1 : ℂ) else -1) • Q ⟨m, hm⟩))) *
            (commutingInvolutionProjAux Q t m (Nat.le_of_succ_le hm) *
            ((1 / 2 : ℂ) • (1 + (if t ⟨m, hm⟩ = 0 then (1 : ℂ) else -1) • Q ⟨m, hm⟩)))
          = (commutingInvolutionProjAux Q s m (Nat.le_of_succ_le hm) *
              commutingInvolutionProjAux Q t m (Nat.le_of_succ_le hm)) *
            (((1 / 2 : ℂ) • (1 + (if s ⟨m, hm⟩ = 0 then (1 : ℂ) else -1) • Q ⟨m, hm⟩)) *
              ((1 / 2 : ℂ) • (1 + (if t ⟨m, hm⟩ = 0 then (1 : ℂ) else -1) • Q ⟨m, hm⟩))) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc ((1 / 2 : ℂ) • _), hswap, Matrix.mul_assoc]
        _ = _ := by
              rw [ih (Nat.le_of_succ_le hm) s t]
              by_cases hall : ∀ a : Fin (m + 1), s ⟨a.val, by omega⟩ = t ⟨a.val, by omega⟩
              · have hprev : ∀ a : Fin m, s ⟨a.val, by omega⟩ = t ⟨a.val, by omega⟩ :=
                  fun a => hall ⟨a.val, by omega⟩
                have hlast : s ⟨m, hm⟩ = t ⟨m, hm⟩ := hall ⟨m, Nat.lt_succ_self m⟩
                rw [ite_eq_left hall, ite_eq_left hprev, hlast, hfac_idem]
              · rw [ite_eq_right hall]
                by_cases hprev : ∀ a : Fin m, s ⟨a.val, by omega⟩ = t ⟨a.val, by omega⟩
                · have hne : s ⟨m, hm⟩ ≠ t ⟨m, hm⟩ := by
                    intro heq; apply hall; intro a
                    by_cases ha : a.val < m
                    · exact hprev ⟨a.val, ha⟩
                    · have hlast : a.val = m := by omega
                      simpa [hlast] using heq
                  rw [ite_eq_left hprev, hfac_orth ⟨m, hm⟩ hne, Matrix.mul_zero]
                · rw [ite_eq_right hprev, Matrix.zero_mul]
  have hsum_aux : ∀ (k : ℕ) (hk : k ≤ r),
      ∑ s : Fin k → ZMod 2,
        commutingInvolutionProjAux Q (fun a : Fin r => if h : a.val < k then s ⟨a.val, h⟩ else 0) k hk = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hcard : (Finset.univ : Finset (Fin 0 → ZMod 2)) = {Fin.elim0} := by
        ext f; simp [eq_iff_true_of_subsingleton]
      rw [hcard, Finset.sum_singleton]; rfl
    | succ m ih =>
      intro hm
      let e : (Fin (m + 1) → ZMod 2) ≃ (Fin m → ZMod 2) × ZMod 2 :=
        { toFun := fun s => (fun a => s a.castSucc, s (Fin.last m))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun s => by
            funext a; refine Fin.lastCases ?_ (fun i => ?_) a <;> simp
          right_inv := fun ⟨u, b⟩ => Prod.ext (by funext a; simp) (by simp) }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hinner : ∀ u : Fin m → ZMod 2,
          (∑ b : ZMod 2,
            commutingInvolutionProjAux Q
              (fun a : Fin r => if h : a.val < m + 1 then (e.symm (u, b)) ⟨a.val, h⟩ else 0) (m + 1) hm) =
          commutingInvolutionProjAux Q
            (fun a : Fin r => if h : a.val < m then u ⟨a.val, h⟩ else 0) m (Nat.le_of_succ_le hm) := by
        intro u
        have hstep : ∀ b : ZMod 2,
            commutingInvolutionProjAux Q
              (fun a : Fin r => if h : a.val < m + 1 then (e.symm (u, b)) ⟨a.val, h⟩ else 0) (m + 1) hm =
            commutingInvolutionProjAux Q
              (fun a : Fin r => if h : a.val < m then u ⟨a.val, h⟩ else 0) m (Nat.le_of_succ_le hm) *
              ((1 / 2 : ℂ) • (1 + (if b = 0 then (1 : ℂ) else -1) • Q ⟨m, hm⟩)) := by
          intro b
          simp only [commutingInvolutionProjAux]
          have hlast : (if h : m < m + 1 then (e.symm (u, b)) ⟨m, h⟩ else 0) = b := by
            simp only [Nat.lt_succ_self, ↓reduceDIte, e, Equiv.coe_fn_symm_mk]
            exact Fin.snoc_last (α := fun _ => ZMod 2) b u
          have hpre : ∀ (j : ℕ) (hj : j ≤ m),
              commutingInvolutionProjAux Q
                (fun a : Fin r => if h : a.val < m + 1 then (e.symm (u, b)) ⟨a.val, h⟩ else 0) j (hj.trans (Nat.le_of_succ_le hm)) =
              commutingInvolutionProjAux Q
                (fun a : Fin r => if h : a.val < m then u ⟨a.val, h⟩ else 0) j (hj.trans (Nat.le_of_succ_le hm)) := by
            intro j
            induction j with
            | zero => intro _; rfl
            | succ t iht =>
              intro ht
              simp only [commutingInvolutionProjAux]
              rw [iht (Nat.le_of_succ_le ht)]
              have ht1 : t < m := ht
              have ht2 : t < m + 1 := by omega
              have hval : (e.symm (u, b)) ⟨t, ht2⟩ = u ⟨t, ht1⟩ := by
                exact Fin.snoc_castSucc (α := fun _ => ZMod 2) b u ⟨t, ht1⟩
              simp only [ht1, ht2, ↓reduceDIte, hval]
          rw [hlast, hpre m le_rfl]
        simp_rw [hstep, ← Matrix.mul_sum]
        have hsum2 : (∑ b : ZMod 2, (1 / 2 : ℂ) • (1 + (if b = 0 then (1 : ℂ) else -1) • Q ⟨m, hm⟩)) = 1 := by
          have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
          rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
          ext x y; simp [Matrix.add_apply, Matrix.smul_apply]; ring
        rw [hsum2, Matrix.mul_one]
      simp_rw [hinner]
      exact ih (Nat.le_of_succ_le hm)
  have heig_aux : ∀ (k : ℕ) (hk : k ≤ r) (s : Fin r → ZMod 2) (a : Fin r), a.val < k →
      Q a * commutingInvolutionProjAux Q s k hk =
        (if s a = 0 then (1 : ℂ) else -1) • commutingInvolutionProjAux Q s k hk := by
    intro k
    induction k with
    | zero => intro _ _ _ ha; omega
    | succ m ih =>
      intro hm s a ha
      simp only [commutingInvolutionProjAux]
      by_cases ham : a.val = m
      · have ha_eq : a = ⟨m, hm⟩ := Fin.ext ham
        subst ha_eq
        rw [← Matrix.mul_assoc, hcomm_aux m (Nat.le_of_succ_le hm) s (Q ⟨m, hm⟩) (fun b => hcomm ⟨m, hm⟩ b),
          Matrix.mul_assoc, hfac_eig ⟨m, hm⟩ (s ⟨m, hm⟩), Matrix.mul_smul]
      · rw [← Matrix.mul_assoc, ih (Nat.le_of_succ_le hm) s a (by omega), Matrix.smul_mul]
  refine ⟨fun s => hH_aux r le_rfl s, ?_, ?_, ?_, fun s a => heig_aux r le_rfl s a a.isLt,
    fun s A hA => hcomm_aux r le_rfl s A hA⟩
  · intro s
    have h := hmul_aux r le_rfl s s
    simpa [commutingInvolutionProj] using h
  · intro s t hst
    have h := hmul_aux r le_rfl s t
    have hnot : ¬ ∀ a : Fin r, s a = t a := fun hall => hst (funext hall)
    simpa [commutingInvolutionProj, hnot] using h
  · have h := hsum_aux r le_rfl
    convert h using 1
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1; funext a; simp [a.isLt]

/-- Convex mixture of a finite ensemble of mixed states `mstateMix p σ = ∑_y p_y σ_y`. -/
def mstateMix {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (p : ProbDistribution ι) (σ : ι → MState d) : MState d where
  M := ∑ y : ι, (p y : ℝ) • (σ y).M
  nonneg := by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_finset_sum]
    exact Finset.sum_induction _ (fun M : Matrix d d ℂ => M.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun y _ => by
        rw [HermitianMat.mat_smul]
        change ((p y : ℝ) • (σ y).m).PosSemidef
        have hsc : (p y : ℝ) • (σ y).m = ((p y : ℝ) : ℂ) • (σ y).m := by ext a b; simp [Complex.real_smul]
        rw [hsc]
        exact (HermitianMat.zero_le_iff.mp (σ y).nonneg).smul (by exact_mod_cast (p y).zero_le)
  tr := by
    change Complex.re (∑ y : ι, (p y : ℝ) • (σ y).M).mat.trace = 1
    rw [HermitianMat.mat_finset_sum, Matrix.trace_sum, Complex.re_sum]
    have hterm : ∀ y : ι, Complex.re ((p y : ℝ) • (σ y).M).mat.trace = (p y : ℝ) := fun y => by
      rw [HermitianMat.mat_smul, Matrix.trace_smul]
      change Complex.re (((p y : ℝ) : ℂ) * (σ y).m.trace) = (p y : ℝ)
      rw [Complex.re_ofReal_mul]
      have htr : Complex.re (σ y).m.trace = 1 := (σ y).tr
      rw [htr, mul_one]
    simp_rw [hterm]
    exact p.normalized

/-- Holevo information `χ(p, σ) = S(∑_y p_y σ_y) - ∑_y p_y S(σ_y)` in nats (`Sᵥₙ`). -/
def holevoInfo {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (p : ProbDistribution ι) (σ : ι → MState d) : ℝ :=
  Sᵥₙ (mstateMix p σ) - ∑ y : ι, (p y : ℝ) * Sᵥₙ (σ y)

/-- Unitary invariance of von Neumann entropy `Sᵥₙ (U ρ U†) = Sᵥₙ ρ`. -/
lemma Sᵥₙ_mstateConj {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (ρ : MState d) :
    Sᵥₙ (mstateConj U hU ρ) = Sᵥₙ ρ := by
  rw [Sᵥₙ_eq_trace_cfc_negMulLog, Sᵥₙ_eq_trace_cfc_negMulLog]
  have hconj : (mstateConj U hU ρ).M = ρ.M.conj (⟨U, hU⟩ : Matrix.unitaryGroup d ℂ).val := by
    apply Subtype.ext; rfl
  rw [hconj, HermitianMat.cfc_conj_unitary ρ.M Real.negMulLog ⟨U, hU⟩]
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  change Complex.re (U * (ρ.M.cfc Real.negMulLog).mat * Uᴴ).trace =
    Complex.re (ρ.M.cfc Real.negMulLog).mat.trace
  rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]

/-- Functional calculus distributes over sums of mutually orthogonal Hermitian matrices when `f 0 = 0`. -/
lemma cfc_add_of_mul_eq_zero {d : Type*} [Fintype d] [DecidableEq d]
    (A B : HermitianMat d ℂ) (hAB : A.mat * B.mat = 0) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    (A + B).cfc f = A.cfc f + B.cfc f := by
  have hBA : B.mat * A.mat = 0 := by
    have h := congrArg Matrix.conjTranspose hAB
    rw [Matrix.conjTranspose_mul, A.H, B.H, Matrix.conjTranspose_zero] at h
    exact h
  have hcomm : Commute A.mat B.mat := by change A.mat * B.mat = B.mat * A.mat; rw [hAB, hBA]
  obtain ⟨C, ⟨g₁, rfl⟩, ⟨g₂, rfl⟩⟩ := hcomm.exists_HermitianMat_cfc
  have hprod0 : C.cfc (fun x => g₁ x * g₂ x) = 0 := by
    apply Subtype.ext
    change (C.cfc (fun x => g₁ x * g₂ x)).mat = (0 : HermitianMat d ℂ).mat
    rw [HermitianMat.mat_cfc_mul_apply, hAB]; rfl
  have hzero_on : ∀ x ∈ spectrum ℝ C.mat, g₁ x * g₂ x = 0 := by
    have h0 : C.cfc (fun x => g₁ x * g₂ x) = C.cfc (fun _ => (0 : ℝ)) := by
      rw [hprod0, HermitianMat.cfc_const, zero_smul]
    exact (HermitianMat.cfc_eq_cfc_iff_eqOn (A := C) _ _).mp h0
  rw [← HermitianMat.cfc_add_apply, ← HermitianMat.cfc_comp_apply,
    ← HermitianMat.cfc_comp_apply, ← HermitianMat.cfc_comp_apply, ← HermitianMat.cfc_add_apply]
  refine HermitianMat.cfc_congr fun x hx => ?_
  rcases mul_eq_zero.mp (hzero_on x hx) with h1 | h2
  · simp [h1, hf0]
  · simp [h2, hf0]

lemma cfc_finset_sum_orthogonal {ι d : Type*} [Fintype d] [DecidableEq d]
    (s : Finset ι) (B : ι → HermitianMat d ℂ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (B i).mat * (B j).mat = 0)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    (∑ i ∈ s, B i).cfc f = ∑ i ∈ s, (B i).cfc f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [HermitianMat.cfc_apply_zero, hf0]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hmul0 : (B a).mat * (∑ i ∈ t, B i).mat = 0 := by
      rw [HermitianMat.mat_finset_sum, Matrix.mul_sum]
      exact Finset.sum_eq_zero fun i hi =>
        horth a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    rw [cfc_add_of_mul_eq_zero (B a) (∑ i ∈ t, B i) hmul0 hf0,
      ih fun i hi j hj hij => horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij]

/-- Scaling rule for `negMulLog` functional calculus on a positive-weighted density matrix:
    `Tr(negMulLog(w ρ)) = negMulLog(w) + w Sᵥₙ(ρ)`. -/
lemma trace_cfc_smul_negMulLog {d : Type*} [Fintype d] [DecidableEq d]
    {w : ℝ} (hw : 0 ≤ w) (ρ : MState d) :
    ((w • ρ.M).cfc Real.negMulLog).trace = Real.negMulLog w + w * Sᵥₙ ρ := by
  by_cases hw0 : w = 0
  · subst hw0
    simp [HermitianMat.cfc_apply_zero, Real.negMulLog]
  · have hw_pos : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
    have hsmul : w • ρ.M = ρ.M.cfc (fun x => w * x) := (HermitianMat.cfc_const_mul_id ρ.M w).symm
    rw [hsmul, ← HermitianMat.cfc_comp_apply]
    have heq : ρ.M.cfc (fun x => Real.negMulLog (w * x)) =
        ρ.M.cfc (fun x => Real.negMulLog w * x + w * Real.negMulLog x) := by
      refine HermitianMat.cfc_congr_of_nonneg ρ.nonneg fun x hx => ?_
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hx_pos
      · simp [Real.negMulLog]
      · simp only [Real.negMulLog, Real.log_mul hw_pos.ne' hx_pos.ne']; ring
    rw [heq, HermitianMat.cfc_add_apply, HermitianMat.cfc_const_mul_id, HermitianMat.cfc_const_mul]
    change Complex.re (Real.negMulLog w • ρ.M + w • ρ.M.cfc Real.negMulLog).mat.trace = _
    rw [HermitianMat.mat_add, Matrix.trace_add, Complex.add_re]
    have h1 : Complex.re (Real.negMulLog w • ρ.M).mat.trace = Real.negMulLog w := by
      rw [HermitianMat.mat_smul, Matrix.trace_smul]
      change Complex.re ((Real.negMulLog w : ℂ) * ρ.m.trace) = Real.negMulLog w
      rw [Complex.re_ofReal_mul, show Complex.re ρ.m.trace = 1 from ρ.tr, mul_one]
    have h2 : Complex.re (w • ρ.M.cfc Real.negMulLog).mat.trace = w * Sᵥₙ ρ := by
      rw [HermitianMat.mat_smul, Matrix.trace_smul]
      change Complex.re ((w : ℂ) * (ρ.M.cfc Real.negMulLog).mat.trace) = w * Sᵥₙ ρ
      rw [Complex.re_ofReal_mul]
      congr 1
      exact (Sᵥₙ_eq_trace_cfc_negMulLog ρ).symm
    rw [h1, h2]

/-- **Block-diagonal von Neumann entropy identity:**
    For mutually orthogonal Hermitian projectors `Π_s` summing to `1` and any block-diagonal
    state `ρ = ∑_s w_s ρ_s` (`Π_s ρ_s Π_s = ρ_s`),
    `Sᵥₙ(ρ) = ∑_s negMulLog(w_s) + ∑_s w_s Sᵥₙ(ρ_s)`. -/
lemma Sᵥₙ_block_sum {S d : Type*} [Fintype S] [Fintype d] [DecidableEq d]
    (ρ : MState d) (w : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (ρ_blk : S → MState d)
    (hdecomp : ρ.M = ∑ s : S, w s • (ρ_blk s).M)
    (horth : ∀ s t : S, s ≠ t → (ρ_blk s).m * (ρ_blk t).m = 0) :
    Sᵥₙ ρ = (∑ s : S, Real.negMulLog (w s)) + ∑ s : S, w s * Sᵥₙ (ρ_blk s) := by
  rw [Sᵥₙ_eq_trace_cfc_negMulLog, hdecomp]
  have horth_w : ∀ s ∈ (Finset.univ : Finset S), ∀ t ∈ (Finset.univ : Finset S), s ≠ t →
      (w s • (ρ_blk s).M).mat * (w t • (ρ_blk t).M).mat = 0 := by
    intro s _ t _ hst
    rw [HermitianMat.mat_smul, HermitianMat.mat_smul, Matrix.smul_mul, Matrix.mul_smul,
      show (ρ_blk s).M.mat * (ρ_blk t).M.mat = 0 from horth s t hst,
      smul_zero, smul_zero]
  rw [cfc_finset_sum_orthogonal Finset.univ (fun s => w s • (ρ_blk s).M) horth_w
    (by simp [Real.negMulLog])]
  have htr_sum : (∑ s : S, (w s • (ρ_blk s).M).cfc Real.negMulLog).trace =
      ∑ s : S, ((w s • (ρ_blk s).M).cfc Real.negMulLog).trace := by
    change Complex.re (∑ s : S, (w s • (ρ_blk s).M).cfc Real.negMulLog).mat.trace = _
    rw [HermitianMat.mat_finset_sum, Matrix.trace_sum, Complex.re_sum]; rfl
  rw [htr_sum]
  simp_rw [trace_cfc_smul_negMulLog (hw _), Finset.sum_add_distrib]

/-- **Entropy-rank bound via `log x ≤ x - 1`:**
    If `Ω : MState D` has matrix range of `ℂ`-dimension at most `K` (`1 ≤ K`),
    then `Sᵥₙ Ω ≤ Real.log K`. -/
lemma Sᵥₙ_le_log_of_finrank_range {D : Type*} [Fintype D] [DecidableEq D]
    (Ω : MState D) {K : ℕ} (_hK : 1 ≤ K)
    (hrank : Module.finrank ℂ (LinearMap.range Ω.m.mulVecLin) ≤ K) :
    Sᵥₙ Ω ≤ Real.log (K : ℝ) := by
  rw [Sᵥₙ_eq_trace_cfc_negMulLog]
  have htr : (Ω.M.cfc Real.negMulLog).trace = ∑ i : D, Real.negMulLog (Ω.M.H.eigenvalues i) := by
    rw [HermitianMat.trace_cfc_eq]
  rw [htr]
  let S_nz : Finset D := Finset.univ.filter fun i => Ω.M.H.eigenvalues i ≠ 0
  have heig_nn : ∀ i : D, 0 ≤ Ω.M.H.eigenvalues i := fun i =>
    (HermitianMat.zero_le_iff.mp Ω.nonneg).eigenvalues_nonneg i
  have hsum_eig : ∑ i ∈ S_nz, Ω.M.H.eigenvalues i = 1 := by
    have hall : ∑ i : D, Ω.M.H.eigenvalues i = 1 := by
      have h1 := Ω.M.sum_eigenvalues_eq_trace
      rw [Ω.tr] at h1; exact h1
    rw [← hall]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  have hsum_ent : ∑ i : D, Real.negMulLog (Ω.M.H.eigenvalues i) =
      ∑ i ∈ S_nz, Real.negMulLog (Ω.M.H.eigenvalues i) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    rw [hi]; simp [Real.negMulLog]
  rw [hsum_ent]
  have hS_ne : S_nz.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum_eig
    norm_num at hsum_eig
  -- Each eigenvector `v_i` for `i ∈ S_nz` lies in `range Ω.m.mulVecLin`, and they are linearly independent
  have hcard_le : S_nz.card ≤ K := by
    let b := Ω.M.H.eigenvectorBasis
    let f : S_nz → LinearMap.range Ω.m.mulVecLin := fun ⟨i, hi⟩ =>
      ⟨(b i).ofLp, by
        have hne : Ω.M.H.eigenvalues i ≠ 0 := (Finset.mem_filter.mp hi).2
        refine ⟨(((Ω.M.H.eigenvalues i)⁻¹ : ℝ) : ℂ) • (b i).ofLp, ?_⟩
        change Ω.M.mat *ᵥ ((((Ω.M.H.eigenvalues i)⁻¹ : ℝ) : ℂ) • (b i).ofLp) = (b i).ofLp
        rw [Matrix.mulVec_smul, Ω.M.H.mulVec_eigenvectorBasis i]
        have h1 : (((Ω.M.H.eigenvalues i)⁻¹ : ℝ) : ℂ) * (Ω.M.H.eigenvalues i : ℂ) = 1 := by
          exact_mod_cast inv_mul_cancel₀ hne
        ext x
        simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
        rw [← mul_assoc, h1, one_mul]⟩
    have hli : LinearIndependent ℂ f := by
      have hli_b : LinearIndependent ℂ (fun i : S_nz => (b i.1).ofLp) := by
        have h1 : LinearIndependent ℂ (fun i : D => (b i).ofLp) := by
          have hb := b.orthonormal.linearIndependent
          exact hb.map' (WithLp.linearEquiv 2 ℂ (D → ℂ)).toLinearMap
            (LinearEquiv.ker (WithLp.linearEquiv 2 ℂ (D → ℂ)))
        exact h1.comp (fun i : S_nz => i.1) Subtype.val_injective
      refine LinearIndependent.of_comp (LinearMap.range Ω.m.mulVecLin).subtype ?_
      exact hli_b
    have hcard_fin : Fintype.card S_nz ≤ Module.finrank ℂ (LinearMap.range Ω.m.mulVecLin) :=
      hli.fintype_card_le_finrank
    rw [Fintype.card_coe] at hcard_fin
    exact hcard_fin.trans hrank
  have hS_pos : (0 : ℝ) < (S_nz.card : ℝ) := by exact_mod_cast hS_ne.card_pos
  have hlog_le : ∑ i ∈ S_nz, Real.negMulLog (Ω.M.H.eigenvalues i) ≤ Real.log (S_nz.card : ℝ) := by
    have hpt : ∀ i ∈ S_nz,
        Real.negMulLog (Ω.M.H.eigenvalues i) - Ω.M.H.eigenvalues i * Real.log (S_nz.card : ℝ) ≤
          (1 : ℝ) / (S_nz.card : ℝ) - Ω.M.H.eigenvalues i := by
      intro i hi
      have hne : Ω.M.H.eigenvalues i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hpos : 0 < Ω.M.H.eigenvalues i := lt_of_le_of_ne (heig_nn i) (Ne.symm hne)
      have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hS_pos hpos))
      rw [Real.log_div one_ne_zero (mul_pos hS_pos hpos).ne', Real.log_one, zero_sub,
        Real.log_mul hS_pos.ne' hpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hsimp : Ω.M.H.eigenvalues i * (1 / ((S_nz.card : ℝ) * Ω.M.H.eigenvalues i) - 1) =
          1 / (S_nz.card : ℝ) - Ω.M.H.eigenvalues i := by
        rw [mul_sub, mul_one, mul_comm (S_nz.card : ℝ), mul_one_div, div_mul_eq_div_div, div_self hpos.ne']
      rw [hsimp] at hmul
      unfold Real.negMulLog
      linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_eig, one_mul,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_eig,
      mul_one_div_cancel hS_pos.ne', sub_self] at hsum
    linarith
  have hcard_r : (S_nz.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcard_le
  exact hlog_le.trans (Real.log_le_log hS_pos hcard_r)

/-- **Sector unitary-mixture entropy increase bound via purification & Araki–Lieb (`sec_pauli_core.tex:133–136`):**
    If `ρ_s : MState D` is supported on a Hermitian projector `P_s` (`P_s * ρ_s.m * P_s = ρ_s.m`),
    and a finite ensemble of unitaries `U_y` satisfies `finrank_ℂ (span {U_y * P_s}) ≤ K` (`1 ≤ K`),
    then `Sᵥₙ (∑_y p_y U_y ρ_s U_y†) - Sᵥₙ ρ_s ≤ Real.log K`. -/
lemma sector_unitary_mixture_entropy_le {ι : Type*} {D : Type} [Fintype ι] [Fintype D] [DecidableEq D]
    (ρ_s : MState D) (P_s : Matrix D D ℂ) (hP_H : P_s.IsHermitian) (hP_sq : P_s * P_s = P_s)
    (hsupp : P_s * ρ_s.m * P_s = ρ_s.m)
    (p : ProbDistribution ι)
    (U : ι → Matrix D D ℂ) (hU : ∀ y, U y ∈ Matrix.unitaryGroup D ℂ)
    {K : ℕ} (hK : 1 ≤ K)
    (hspan : Module.finrank ℂ (Submodule.span ℂ (Set.range fun y : ι => U y * P_s)) ≤ K) :
    Sᵥₙ (mstateMix p (fun y => mstateConj (U y) (hU y) ρ_s)) - Sᵥₙ ρ_s ≤ Real.log (K : ℝ) := by
  let Φ : Ket (D × D) := ρ_s.purify
  -- Show `(P_s ⊗ₖ 1) *ᵥ Φ.vec = Φ.vec` from `P_s * ρ_s.m * P_s = ρ_s.m`
  have hP_fix_Φ : (P_s ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ Φ.vec = Φ.vec := by
    have hnorm0 : ‖WithLp.toLp 2 ((((1 : Matrix D D ℂ) - P_s) ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ Φ.vec)‖ ^ 2 = 0 := by
      have h1 : (((1 : Matrix D D ℂ) - P_s) ⊗ₖ (1 : Matrix D D ℂ))ᴴ *
          (((1 : Matrix D D ℂ) - P_s) ⊗ₖ (1 : Matrix D D ℂ)) =
          ((1 : Matrix D D ℂ) - P_s) ⊗ₖ (1 : Matrix D D ℂ) := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_H,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        congr 1
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP_sq]
        abel
      have hv := congrArg Complex.re (vecExpVal_conjTranspose_mul_self (WithLp.toLp 2 Φ.vec)
        (((1 : Matrix D D ℂ) - P_s) ⊗ₖ (1 : Matrix D D ℂ)))
      rw [Complex.ofReal_re, h1] at hv
      rw [← hv]
      have htr_eq : vecExpVal (WithLp.toLp 2 Φ.vec) (((1 : Matrix D D ℂ) - P_s) ⊗ₖ (1 : Matrix D D ℂ)) =
          (((MState.pure Φ).traceRight).m * ((1 : Matrix D D ℂ) - P_s)).trace := by
        have hvec_tr : vecExpVal (WithLp.toLp 2 Φ.vec) (((1 : Matrix D D ℂ) - P_s) ⊗ₖ (1 : Matrix D D ℂ)) =
            ((MState.pure Φ).m * (((1 : Matrix D D ℂ) - P_s) ⊗ₖ (1 : Matrix D D ℂ))).trace := by
          simp only [vecExpVal, dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          change star (Φ.vec b) * _ = (Φ.vec a * star (Φ.vec b)) * _
          ring
        rw [hvec_tr]
        change ∑ p : D × D, ∑ q : D × D, (MState.pure Φ).m p q * ((((1 : Matrix D D ℂ) - P_s) ⊗ₖ (1 : Matrix D D ℂ)) q p) =
          ∑ a : D, ∑ b : D, (∑ k : D, (MState.pure Φ).m (a, k) (b, k)) * ((1 : Matrix D D ℂ) - P_s) b a
        simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'; simp [hk']
        · simp
      rw [htr_eq, ρ_s.purify_spec]
      have htr0 : (ρ_s.m * ((1 : Matrix D D ℂ) - P_s)).trace = 0 := by
        rw [← hsupp, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc (P_s * ρ_s.m), hP_sq, sub_self,
          Matrix.trace_zero]
      rw [htr0, Complex.zero_re]
    have hzero : WithLp.toLp 2 ((((1 : Matrix D D ℂ) - P_s) ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ Φ.vec) = 0 := by
      have h0 : ‖WithLp.toLp 2 ((((1 : Matrix D D ℂ) - P_s) ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ Φ.vec)‖ = 0 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ((((1 : Matrix D D ℂ) - P_s) ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ Φ.vec))]
      exact norm_eq_zero.mp h0
    have hsub_kron : (((1 : Matrix D D ℂ) - P_s) ⊗ₖ (1 : Matrix D D ℂ)) =
        (1 : Matrix (D × D) (D × D) ℂ) - (P_s ⊗ₖ (1 : Matrix D D ℂ)) := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]
    ext p
    have hp := congrFun (congrArg WithLp.ofLp hzero) p
    rw [hsub_kron, Matrix.sub_mulVec, Matrix.one_mulVec] at hp
    exact (sub_eq_zero.mp hp).symm
  -- Define rotated purified kets `Φ_y = (U_y ⊗ 1) Φ` and joint mixture `Ω = ∑_y p_y |Φ_y⟩⟨Φ_y|`
  have hUkron_u : ∀ y : ι, (U y ⊗ₖ (1 : Matrix D D ℂ)) ∈ Matrix.unitaryGroup (D × D) ℂ := fun y => by
    rw [Matrix.mem_unitaryGroup_iff']
    change (U y ⊗ₖ (1 : Matrix D D ℂ))ᴴ * (U y ⊗ₖ (1 : Matrix D D ℂ)) = 1
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      show (U y)ᴴ * U y = 1 from (Matrix.mem_unitaryGroup_iff').mp (hU y),
      Matrix.one_kronecker_one]
  let Φ_y : ι → Ket (D × D) := fun y =>
    { vec := (U y ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ Φ.vec
      normalized' := by
        let v0 : EuclideanSpace ℂ (D × D) := WithLp.toLp 2 Φ.vec
        have hv0 : ‖v0‖ = 1 := by
          have hsq : ‖v0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; exact Φ.normalized'
          nlinarith [norm_nonneg v0]
        have hn := norm_toEuclideanCLM_unitary (hUkron_u y) v0
        rw [hv0] at hn
        have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U y ⊗ₖ (1 : Matrix D D ℂ)) v0‖ ^ 2 = 1 := by
          rw [hn, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [Matrix.ofLp_toEuclideanCLM, v0] using hsq }
  let Ω : MState (D × D) := mstateMix p (fun y => MState.pure (Φ_y y))
  -- (1) Right partial trace `Ω.traceRight = mstateMix p (fun y => mstateConj (U y) (hU y) ρ_s)`
  have htrR : Ω.traceRight = mstateMix p (fun y => mstateConj (U y) (hU y) ρ_s) := by
    apply MState.ext
    apply Subtype.ext
    ext i j
    have hsingle : ∀ y : ι, (MState.pure (Φ_y y)).traceRight.m = U y * ρ_s.m * (U y)ᴴ := by
      intro y
      have hpure_mat : (MState.pure (Φ_y y)).m =
          (U y ⊗ₖ (1 : Matrix D D ℂ)) * (MState.pure Φ).m * (U y ⊗ₖ (1 : Matrix D D ℂ))ᴴ := by
        ext a b
        change ((U y ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ Φ.vec) a * star (((U y ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ Φ.vec) b) = _
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
          Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        change (U y ⊗ₖ (1 : Matrix D D ℂ)) a d * Φ.vec d *
            (star ((U y ⊗ₖ (1 : Matrix D D ℂ)) b c) * star (Φ.vec c)) =
          (U y ⊗ₖ (1 : Matrix D D ℂ)) a d * (Φ.vec d * star (Φ.vec c)) *
            star ((U y ⊗ₖ (1 : Matrix D D ℂ)) b c)
        ring
      ext a b
      change ∑ k : D, (MState.pure (Φ_y y)).m (a, k) (b, k) = (U y * ρ_s.m * (U y)ᴴ) a b
      rw [hpure_mat, ← ρ_s.purify_spec]
      change ∑ k : D, ((U y ⊗ₖ (1 : Matrix D D ℂ)) * (MState.pure Φ).m * (U y ⊗ₖ (1 : Matrix D D ℂ))ᴴ) (a, k) (b, k) =
        ∑ c : D, (∑ d : D, U y a d * (∑ k : D, (MState.pure Φ).m (d, k) (c, k))) * star (U y b c)
      have hcol : ∀ k : D,
          ((U y ⊗ₖ (1 : Matrix D D ℂ)) * (MState.pure Φ).m * (U y ⊗ₖ (1 : Matrix D D ℂ))ᴴ) (a, k) (b, k) =
          ∑ c : D, ∑ d : D, U y a d * (MState.pure Φ).m (d, k) (c, k) * star (U y b c) := by
        intro k
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
          Matrix.kroneckerMap_apply, Matrix.one_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, mul_one, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_eq_single k]
          · simp
          · intro k'' _ hk''; simp [Ne.symm hk'']
          · simp
        · intro k' _ hk'; simp [Ne.symm hk']
        · simp
      simp_rw [hcol]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    change ∑ k : D, (∑ y : ι, (p y : ℝ) • (MState.pure (Φ_y y)).M).mat (i, k) (j, k) =
      (∑ y : ι, (p y : ℝ) • (mstateConj (U y) (hU y) ρ_s).M).mat i j
    simp only [HermitianMat.mat_finset_sum, HermitianMat.mat_smul, Matrix.sum_apply,
      Matrix.smul_apply, Complex.real_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact congrFun (congrFun (hsingle y) i) j
  -- (2) Left partial trace `Ω.traceLeft = (MState.pure Φ).traceLeft`, so `Sᵥₙ Ω.traceLeft = Sᵥₙ ρ_s`
  have htrL : Ω.traceLeft = (MState.pure Φ).traceLeft := by
    apply MState.ext
    apply Subtype.ext
    ext i j
    have hsingle : ∀ y : ι, (MState.pure (Φ_y y)).traceLeft.m = (MState.pure Φ).traceLeft.m := by
      intro y
      have hU'U : (U y)ᴴ * U y = 1 := (Matrix.mem_unitaryGroup_iff').mp (hU y)
      ext a b
      change ∑ k : D, ((U y ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ Φ.vec) (k, a) *
          star (((U y ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ Φ.vec) (k, b)) =
        ∑ k : D, Φ.vec (k, a) * star (Φ.vec (k, b))
      have hmulv : ∀ (k r : D), ((U y ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ Φ.vec) (k, r) =
          ∑ c : D, U y k c * Φ.vec (c, r) := by
        intro k r
        simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hr'; simp [Ne.symm hr']
        · simp
      simp_rw [hmulv, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ c : D, ∑ d : D, (∑ k : D, star (U y k d) * U y k c) * (Φ.vec (c, a) * star (Φ.vec (d, b)))
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single c]
        · have h1 := congrFun (congrFun hU'U c) c
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
          rw [h1, one_mul]
        · intro d _ hdc
          have h0 := congrFun (congrFun hU'U d) c
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_eq_right hdc] at h0
          rw [h0, zero_mul]
        · simp
    change ∑ k : D, (∑ y : ι, (p y : ℝ) • (MState.pure (Φ_y y)).M).mat (k, i) (k, j) =
      (MState.pure Φ).traceLeft.m i j
    simp only [HermitianMat.mat_finset_sum, HermitianMat.mat_smul, Matrix.sum_apply,
      Matrix.smul_apply, Complex.real_smul]
    rw [Finset.sum_comm]
    have hterm : ∀ y : ι, ∑ k : D, (p y : ℂ) * (MState.pure (Φ_y y)).M.mat (k, i) (k, j) =
        (p y : ℂ) * (MState.pure Φ).traceLeft.m i j := fun y => by
      rw [← Finset.mul_sum]
      congr 1
      exact congrFun (congrFun (hsingle y) i) j
    simp_rw [hterm, ← Finset.sum_mul]
    have hnorm : (∑ y : ι, ((p y : ℝ) : ℂ)) = 1 := by exact_mod_cast p.normalized
    rw [hnorm, one_mul]
  -- (3) `finrank ℂ (range Ω.m.mulVecLin) ≤ K`, hence `Sᵥₙ Ω ≤ Real.log K`
  have hrank_Ω : Module.finrank ℂ (LinearMap.range Ω.m.mulVecLin) ≤ K := by
    let T_map : Matrix D D ℂ →ₗ[ℂ] (D × D → ℂ) :=
      { toFun := fun A => (A ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ Φ.vec
        map_add' := fun A B => by rw [Matrix.add_kronecker, Matrix.add_mulVec]
        map_smul' := fun c A => by rw [Matrix.smul_kronecker, Matrix.smul_mulVec]; rfl }
    have hrange_le : LinearMap.range Ω.m.mulVecLin ≤
        Submodule.map T_map (Submodule.span ℂ (Set.range fun y : ι => U y * P_s)) := by
      rintro _ ⟨v, rfl⟩
      change (∑ y : ι, (p y : ℝ) • (MState.pure (Φ_y y)).M).mat *ᵥ v ∈ _
      rw [HermitianMat.mat_finset_sum, Matrix.sum_mulVec]
      refine Submodule.sum_mem _ fun y _ => ?_
      rw [HermitianMat.mat_smul]
      have hmul : (((p y : ℝ) • (MState.pure (Φ_y y)).M.mat) *ᵥ v) =
          (((p y : ℝ) : ℂ) * (star (Φ_y y).vec ⬝ᵥ v)) • (Φ_y y).vec := by
        ext a
        simp only [Matrix.mulVec, Matrix.smul_apply, Complex.real_smul, dotProduct, Pi.smul_apply,
          Pi.star_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        change ((p y : ℝ) : ℂ) * ((Φ_y y).vec a * star ((Φ_y y).vec b)) * v b = _
        ring
      rw [hmul]
      refine Submodule.smul_mem _ _ ?_
      refine ⟨U y * P_s, Submodule.subset_span ⟨y, rfl⟩, ?_⟩
      change ((U y * P_s) ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ Φ.vec = (U y ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ Φ.vec
      rw [show (U y * P_s) ⊗ₖ (1 : Matrix D D ℂ) = (U y ⊗ₖ (1 : Matrix D D ℂ)) * (P_s ⊗ₖ (1 : Matrix D D ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one], ← Matrix.mulVec_mulVec, hP_fix_Φ]
    calc Module.finrank ℂ (LinearMap.range Ω.m.mulVecLin)
        ≤ Module.finrank ℂ (Submodule.map T_map (Submodule.span ℂ (Set.range fun y : ι => U y * P_s))) :=
          Submodule.finrank_mono hrange_le
      _ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range fun y : ι => U y * P_s)) :=
          Submodule.finrank_map_le T_map _
      _ ≤ K := hspan
  have hS_Ω : Sᵥₙ Ω ≤ Real.log (K : ℝ) := Sᵥₙ_le_log_of_finrank_range Ω hK hrank_Ω
  -- (4) Araki–Lieb triangle inequality `Sᵥₙ Ω.traceRight ≤ Sᵥₙ Ω.traceLeft + Sᵥₙ Ω`
  have htri := Sᵥₙ_triangle_ineq_one_way Ω
  rw [htrR, htrL, Sᵥₙ_of_partial_eq Φ, ρ_s.purify_spec] at htri
  linarith

/-- **Central-Pauli sector dephasing map `𝒟(ρ) = ∑_s Π_s ρ Π_s`** (`sec_pauli_core.tex:128–137`). -/
def dephaseCentral {n M : ℕ} (P : Fin M → PauliString n) (ρ : MState (QubitVec n)) :
    MState (QubitVec n) :=
  let K := LinearMap.ker (pauliCommMatrix P).mulVecLin
  let b := Module.finBasis (ZMod 2) K
  let Q : Fin (Module.finrank (ZMod 2) K) → Matrix (QubitVec n) (QubitVec n) ℂ :=
    fun a => pauliMat (pauliProdStr P (b a).1)
  let Psec : (Fin (Module.finrank (ZMod 2) K) → ZMod 2) → Matrix (QubitVec n) (QubitVec n) ℂ :=
    fun s => commutingInvolutionProj Q s
  have hQ_H : ∀ a, (Q a).IsHermitian := fun a => pauliMat_hermitian _
  have hQ_sq : ∀ a, Q a * Q a = 1 := fun a => pauliMat_sq_one _
  have hQ_comm : ∀ a c, Q a * Q c = Q c * Q a := fun a c => pauliProdStr_comm_ker P (b a).2
  have hPsec := commutingInvolutionProj_props Q hQ_H hQ_sq hQ_comm
  have hPsecH : ∀ s, (Psec s)ᴴ = Psec s := fun s => (hPsec.1 s).eq
  have hρH : ρ.mᴴ = ρ.m := ρ.M.H.eq
  { M := ⟨∑ s, Psec s * ρ.m * Psec s, by
      rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPsecH s, hρH, Matrix.mul_assoc]⟩
    nonneg := HermitianMat.zero_le_iff.mpr <|
      Finset.sum_induction _ (fun X : Matrix _ _ ℂ => X.PosSemidef)
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun s _ => by
          have h1 : Psec s * ρ.m * Psec s = Psec s * ρ.m * (Psec s)ᴴ := by rw [hPsecH s]
          rw [h1]
          exact (HermitianMat.zero_le_iff.mp ρ.nonneg).mul_mul_conjTranspose_same (Psec s)
    tr := by
      change Complex.re (∑ s, Psec s * ρ.m * Psec s).trace = 1
      rw [Matrix.trace_sum]
      have hterm : ∀ s, (Psec s * ρ.m * Psec s).trace = (Psec s * ρ.m).trace := fun s => by
        rw [Matrix.trace_mul_cycle, hPsec.2.1 s]
      simp_rw [hterm]
      rw [← Matrix.trace_sum, ← Finset.sum_mul, show ∑ s, Psec s = 1 from hPsec.2.2.2.1, Matrix.one_mul]
      exact ρ.tr }

/-- **Central-Pauli sector dephasing Holevo bound (`sec_pauli_core.tex:125–137`):**
    For any Pauli list `P : Fin M → PauliString n` with binary anticommutation matrix `Γ` of
    even rank `2 d ≤ min (2 n) M`, the central-sector dephased state `ρ_dep = dephaseCentral P ρ`:
    1. Preserves every tested Pauli expectation `Tr(ρ_dep P_i) = Tr(ρ P_i)`;
    2. For any finite unitary ensemble `(p, U)` with every `U_y ∈ pauliAlg P`, satisfies
       `holevoInfo p (fun y => mstateConj (U y) (hU y) ρ_dep) ≤ 2 * d * Real.log 2`
       (and `= 0` when all `P_i` pairwise commute, `d = 0`). -/
theorem central_pauli_dephasing_holevo {n M ι : ℕ}
    (P : Fin M → PauliString n) (ρ : MState (QubitVec n))
    (p : ProbDistribution (Fin ι))
    (U : Fin ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : ∀ y, U y ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hU_alg : ∀ y, U y ∈ pauliAlg P) :
    ∃ d : ℕ,
      (pauliCommMatrix P).rank = 2 * d ∧
      2 * d ≤ min (2 * n) M ∧
      (∀ i : Fin M, (dephaseCentral P ρ).exp_val (pauliHerm (P i)) = ρ.exp_val (pauliHerm (P i))) ∧
      holevoInfo p (fun y => mstateConj (U y) (hU y) (dephaseCentral P ρ)) ≤ 2 * (d : ℝ) * Real.log 2 := by
  obtain ⟨d, hrank2d, hrank_le⟩ := pauliCommMatrix_rank_spec P
  refine ⟨d, hrank2d, hrank_le, ?_, ?_⟩
  · -- (1) Dephasing preserves every tested Pauli mean
    intro i
    let K := LinearMap.ker (pauliCommMatrix P).mulVecLin
    let b := Module.finBasis (ZMod 2) K
    let Q : Fin (Module.finrank (ZMod 2) K) → Matrix (QubitVec n) (QubitVec n) ℂ :=
      fun a => pauliMat (pauliProdStr P (b a).1)
    let Psec : (Fin (Module.finrank (ZMod 2) K) → ZMod 2) → Matrix (QubitVec n) (QubitVec n) ℂ :=
      fun s => commutingInvolutionProj Q s
    have hPsec := commutingInvolutionProj_props Q (fun a => pauliMat_hermitian _)
      (fun a => pauliMat_sq_one _) (fun a c => pauliProdStr_comm_ker P (b a).2)
    have hcomm_P : ∀ s, pauliMat (P i) * Psec s = Psec s * pauliMat (P i) := fun s =>
      hPsec.2.2.2.2.2 s (pauliMat (P i)) (fun a => (pauliProdStr_comm_of_mem_ker P (b a).2 i).symm)
    change Complex.re ((∑ s, Psec s * ρ.m * Psec s) * pauliMat (P i)).trace =
      Complex.re (ρ.m * pauliMat (P i)).trace
    rw [Finset.sum_mul, Matrix.trace_sum]
    have hterm : ∀ s, (Psec s * ρ.m * Psec s * pauliMat (P i)).trace = (Psec s * ρ.m * pauliMat (P i)).trace := fun s => by
      rw [Matrix.mul_assoc (Psec s * ρ.m), ← hcomm_P s, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm _ (Psec s), ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPsec.2.1 s]
    simp_rw [hterm]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.sum_mul,
      show ∑ s, Psec s = 1 from hPsec.2.2.2.1, Matrix.one_mul]
  · -- (2) Holevo bound `≤ 2 d ln 2`
    let K := LinearMap.ker (pauliCommMatrix P).mulVecLin
    let b := Module.finBasis (ZMod 2) K
    let rK := Module.finrank (ZMod 2) K
    let Q : Fin rK → Matrix (QubitVec n) (QubitVec n) ℂ := fun a => pauliMat (pauliProdStr P (b a).1)
    let Psec : (Fin rK → ZMod 2) → Matrix (QubitVec n) (QubitVec n) ℂ := fun s => commutingInvolutionProj Q s
    have hPsec := commutingInvolutionProj_props Q (fun a => pauliMat_hermitian _)
      (fun a => pauliMat_sq_one _) (fun a c => pauliProdStr_comm_ker P (b a).2)
    -- Every `A ∈ pauliAlg P` commutes with every `Π s`
    have hcomm_alg : ∀ s (A : Matrix (QubitVec n) (QubitVec n) ℂ), A ∈ pauliAlg P → A * Psec s = Psec s * A := by
      intro s A hA
      have hA_span := pauliAlg_le_span_pauliProdStr P hA
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hA_span
      · rintro _ ⟨v, rfl⟩
        exact hPsec.2.2.2.2.2 s _ (fun a => (pauliProdStr_comm_ker P (b a).2).symm)
      · simp
      · intro X Y _ _ hX hY; rw [Matrix.add_mul, Matrix.mul_add, hX, hY]
      · intro c X _ hX; rw [Matrix.smul_mul, Matrix.mul_smul, hX]
    -- Every central product `v ∈ K` acts as a scalar on sector `s`
    have hker_scalar : ∀ (s : Fin rK → ZMod 2) (v : Fin M → ZMod 2), v ∈ K →
        ∃ c : ℂ, pauliMat (pauliProdStr P v) * Psec s = c • Psec s := by
      intro s v hv
      -- Expand `⟨v, hv⟩` in basis `b`
      have hv_repr : (⟨v, hv⟩ : K) = ∑ a : Fin rK, b.repr ⟨v, hv⟩ a • b a := (b.sum_repr ⟨v, hv⟩).symm
      have hv_eq : v = ∑ a : Fin rK, b.repr ⟨v, hv⟩ a • (b a).1 := by
        have h := congrArg K.subtype hv_repr
        rw [map_sum] at h
        simp only [LinearMap.map_smul] at h
        exact h
      rw [hv_eq]
      suffices ∀ (t : Finset (Fin rK)),
          ∃ c : ℂ, pauliMat (pauliProdStr P (∑ a ∈ t, b.repr ⟨v, hv⟩ a • (b a).1)) * Psec s = c • Psec s from
        this Finset.univ
      intro t
      induction t using Finset.induction_on with
      | empty =>
        refine ⟨1, ?_⟩
        simp [pauliProdStr_zero, pauliMat_pauliId]
      | insert a t' ha ih =>
        obtain ⟨c', hc'⟩ := ih
        rw [Finset.sum_insert ha, pauliProdStr_add]
        set Pa := pauliProdStr P (b.repr ⟨v, hv⟩ a • (b a).1)
        set Pt := pauliProdStr P (∑ x ∈ t', b.repr ⟨v, hv⟩ x • (b x).1)
        have hmul := pauliMat_mul_eq Pa Pt
        have hne := pauliMulPhase_ne_zero Pa Pt
        have hsingle : ∃ ca : ℂ, pauliMat Pa * Psec s = ca • Psec s := by
          have hz : b.repr ⟨v, hv⟩ a = 0 ∨ b.repr ⟨v, hv⟩ a = 1 := by
            generalize b.repr ⟨v, hv⟩ a = x; revert x; decide
          rcases hz with h0 | h1
          · refine ⟨1, ?_⟩; simp [Pa, h0, pauliProdStr_zero, pauliMat_pauliId]
          · refine ⟨if s a = 0 then 1 else -1, ?_⟩
            simpa [Pa, h1] using hPsec.2.2.2.2.1 s a
        obtain ⟨ca, hca⟩ := hsingle
        refine ⟨(pauliMulPhase Pa Pt)⁻¹ * (ca * c'), ?_⟩
        have h1 : pauliMat (pauliMul Pa Pt) =
            (pauliMulPhase Pa Pt)⁻¹ • (pauliMat Pa * pauliMat Pt) := by
          rw [hmul, smul_smul, inv_mul_cancel₀ hne, one_smul]
        rw [h1, Matrix.smul_mul, Matrix.mul_assoc, hc', Matrix.mul_smul, hca, smul_smul, smul_smul]
        congr 1; ring
    -- On sector `s`, `{U_y * Π_s}` lies in a subspace of dimension `≤ 2^(2 d)` (one per coset of `K`)
    have hspan_sector : ∀ s : Fin rK → ZMod 2,
        Module.finrank ℂ (Submodule.span ℂ (Set.range fun y : Fin ι => U y * Psec s)) ≤ 2 ^ (2 * d) := by
      intro s
      -- Pick a coset representative `rep q` for each `q : (Fin M → ZMod 2) ⧸ K`
      let Q_quot := (Fin M → ZMod 2) ⧸ K
      have hcard_quot : Fintype.card Q_quot = 2 ^ (2 * d) := by
        have hfr_quot : Module.finrank (ZMod 2) Q_quot = 2 * d := by
          have h2 : Module.finrank (ZMod 2) (Fin M → ZMod 2) = M := by simp
          have h1 : Module.finrank (ZMod 2) Q_quot + Module.finrank (ZMod 2) K = M := by
            have := Submodule.finrank_quotient_add_finrank K
            rwa [h2] at this
          have h3 : Module.finrank (ZMod 2) (LinearMap.range (pauliCommMatrix P).mulVecLin) = 2 * d := by
            simpa [Matrix.rank] using hrank2d
          have h4 : Module.finrank (ZMod 2) (LinearMap.range (pauliCommMatrix P).mulVecLin) +
              Module.finrank (ZMod 2) K = M := by
            have := LinearMap.finrank_range_add_finrank_ker (pauliCommMatrix P).mulVecLin
            rwa [h2] at this
          omega
        have hcard_base : Fintype.card Q_quot = Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) Q_quot :=
          Module.card_eq_pow_finrank (K := ZMod 2) (V := Q_quot)
        rw [hcard_base, hfr_quot, ZMod.card 2]
      let rep : Q_quot → (Fin M → ZMod 2) := fun q => Quotient.out q
      let span_rep : Submodule ℂ (Matrix (QubitVec n) (QubitVec n) ℂ) :=
        Submodule.span ℂ (Set.range fun q : Q_quot => pauliMat (pauliProdStr P (rep q)) * Psec s)
      have hle_span : Submodule.span ℂ (Set.range fun y : Fin ι => U y * Psec s) ≤ span_rep := by
        rw [Submodule.span_le]
        rintro _ ⟨y, rfl⟩
        have hU_sp := pauliAlg_le_span_pauliProdStr P (hU_alg y)
        suffices ∀ A ∈ Submodule.span ℂ (Set.range fun v => pauliMat (pauliProdStr P v)),
            A * Psec s ∈ span_rep from this (U y) hU_sp
        intro A hA
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
        · rintro _ ⟨v, rfl⟩
          dsimp only
          let q : Q_quot := Submodule.Quotient.mk v
          have hdiff : v - rep q ∈ K := by
            have hmk : (Submodule.Quotient.mk (rep q) : Q_quot) = Submodule.Quotient.mk v :=
              Quotient.out_eq q
            exact (Submodule.Quotient.eq K).mp hmk.symm
          obtain ⟨c, hc⟩ := hker_scalar s (v - rep q) hdiff
          have hv_eq : v = rep q + (v - rep q) := by abel
          rw [hv_eq, pauliProdStr_add]
          set Pq := pauliProdStr P (rep q)
          set Pd := pauliProdStr P (v - rep q)
          have hmul := pauliMat_mul_eq Pq Pd
          have hne := pauliMulPhase_ne_zero Pq Pd
          have hrew : pauliMat (pauliMul Pq Pd) * Psec s =
              ((pauliMulPhase Pq Pd)⁻¹ * c) • (pauliMat Pq * Psec s) := by
            have h1 : pauliMat (pauliMul Pq Pd) =
                (pauliMulPhase Pq Pd)⁻¹ • (pauliMat Pq * pauliMat Pd) := by
              rw [hmul, smul_smul, inv_mul_cancel₀ hne, one_smul]
            rw [h1, Matrix.smul_mul, Matrix.mul_assoc, hc, Matrix.mul_smul, smul_smul]
          rw [hrew]
          exact span_rep.smul_mem _ (Submodule.subset_span ⟨q, rfl⟩)
        · rw [Matrix.zero_mul]; exact span_rep.zero_mem
        · intro A B _ _ hA hB; rw [Matrix.add_mul]; exact span_rep.add_mem hA hB
        · intro c A _ hA; rw [Matrix.smul_mul]; exact span_rep.smul_mem c hA
      have hfin_rep : Module.finrank ℂ span_rep ≤ 2 ^ (2 * d) := by
        calc Module.finrank ℂ span_rep
            ≤ (Set.range fun q : Q_quot => pauliMat (pauliProdStr P (rep q)) * Psec s).toFinset.card :=
              finrank_span_le_card _
          _ ≤ Fintype.card Q_quot := by rw [Set.toFinset_range]; exact Finset.card_image_le
          _ = 2 ^ (2 * d) := hcard_quot
      exact (Submodule.finrank_mono hle_span).trans hfin_rep
    -- Decompose `dephaseCentral P ρ` into sectors `(w s, ρ_blk s)`
    let w : (Fin rK → ZMod 2) → ℝ := fun s => Complex.re (Psec s * ρ.m * Psec s).trace
    have hw_nn : ∀ s, 0 ≤ w s := fun s => by
      have hpsd : (Psec s * ρ.m * Psec s).PosSemidef := by
        have h1 : Psec s * ρ.m * Psec s = Psec s * ρ.m * (Psec s)ᴴ := by rw [hPsec.1 s]
        rw [h1]; exact (HermitianMat.zero_le_iff.mp ρ.nonneg).mul_mul_conjTranspose_same (Psec s)
      exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
    have hw_sum : ∑ s, w s = 1 := by
      dsimp [w]
      rw [← Complex.re_sum, ← Matrix.trace_sum]
      exact (dephaseCentral P ρ).tr
    have hPsecH : ∀ s, (Psec s)ᴴ = Psec s := fun s => (hPsec.1 s).eq
    have hρH : ρ.mᴴ = ρ.m := ρ.M.H.eq
    let ρ_blk : (Fin rK → ZMod 2) → MState (QubitVec n) := fun s =>
      if hpos : 0 < w s then
        { M := ⟨((w s)⁻¹ : ℂ) • (Psec s * ρ.m * Psec s), by
            rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
              Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              hPsecH s, hρH, Matrix.mul_assoc, star_inv₀,
              Complex.star_def, Complex.conj_ofReal]⟩
          nonneg := HermitianMat.zero_le_iff.mpr (by
            have hpsd : (Psec s * ρ.m * Psec s).PosSemidef := by
              have h1 : Psec s * ρ.m * Psec s = Psec s * ρ.m * (Psec s)ᴴ := by rw [hPsecH s]
              rw [h1]; exact (HermitianMat.zero_le_iff.mp ρ.nonneg).mul_mul_conjTranspose_same (Psec s)
            exact hpsd.smul (by exact_mod_cast inv_nonneg.mpr hpos.le))
          tr := by
            change Complex.re (((w s)⁻¹ : ℂ) • (Psec s * ρ.m * Psec s)).trace = 1
            rw [Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
            exact inv_mul_cancel₀ hpos.ne' }
      else ρ
    have hblock_zero : ∀ s, ¬ 0 < w s → Psec s * ρ.m * Psec s = 0 := by
      intro s hnot
      have hw0 : w s = 0 := le_antisymm (not_lt.mp hnot) (hw_nn s)
      have hpsd : (Psec s * ρ.m * Psec s).PosSemidef := by
        have h1 : Psec s * ρ.m * Psec s = Psec s * ρ.m * (Psec s)ᴴ := by rw [hPsecH s]
        rw [h1]; exact (HermitianMat.zero_le_iff.mp ρ.nonneg).mul_mul_conjTranspose_same (Psec s)
      have htr0 : (Psec s * ρ.m * Psec s).trace = 0 := by
        have him : (Psec s * ρ.m * Psec s).trace.im = 0 := (Complex.nonneg_iff.mp hpsd.trace_nonneg).2.symm
        exact Complex.ext hw0 him
      exact hpsd.trace_eq_zero_iff.mp htr0
    have hρ_dep_decomp : (dephaseCentral P ρ).M = ∑ s, w s • (ρ_blk s).M := by
      apply Subtype.ext
      change (∑ s, Psec s * ρ.m * Psec s) = (∑ s, w s • (ρ_blk s).M).mat
      rw [HermitianMat.mat_finset_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [HermitianMat.mat_smul]
      by_cases hpos : 0 < w s
      · dsimp [ρ_blk]; rw [dite_eq_left hpos]
        change Psec s * ρ.m * Psec s = w s • (((w s)⁻¹ : ℂ) • (Psec s * ρ.m * Psec s))
        have hwne : ((w s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        ext a b
        simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hwne, one_mul]
      · rw [hblock_zero s hpos]
        have hw0 : w s = 0 := le_antisymm (not_lt.mp hpos) (hw_nn s)
        rw [hw0, zero_smul]
    have hsupp_blk : ∀ s, 0 < w s → Psec s * (ρ_blk s).m * Psec s = (ρ_blk s).m := by
      intro s hpos
      dsimp [ρ_blk]; rw [dite_eq_left hpos]
      change Psec s * (((w s)⁻¹ : ℂ) • (Psec s * ρ.m * Psec s)) * Psec s = _
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      have hPsq : Psec s * Psec s = Psec s := hPsec.2.1 s
      calc Psec s * (Psec s * ρ.m * Psec s) * Psec s
          = (Psec s * Psec s) * ρ.m * (Psec s * Psec s) := by simp only [Matrix.mul_assoc]
        _ = Psec s * ρ.m * Psec s := by rw [hPsq]
    -- Mixture `σ_bar = ∑_y p_y U_y ρ_dep U_y†` has exact same sector weights `w s` and sector mixtures `σ_bar_s`
    let σ_bar_blk : (Fin rK → ZMod 2) → MState (QubitVec n) :=
      fun s => mstateMix p (fun y => mstateConj (U y) (hU y) (ρ_blk s))
    have hσ_decomp : (mstateMix p (fun y => mstateConj (U y) (hU y) (dephaseCentral P ρ))).M =
        ∑ s, w s • (σ_bar_blk s).M := by
      apply Subtype.ext
      change (∑ y : Fin ι, (p y : ℝ) • (mstateConj (U y) (hU y) (dephaseCentral P ρ)).M).mat =
        (∑ s, w s • (σ_bar_blk s).M).mat
      simp only [HermitianMat.mat_finset_sum, HermitianMat.mat_smul]
      have hterm : ∀ y : Fin ι,
          (mstateConj (U y) (hU y) (dephaseCentral P ρ)).M.mat =
            ∑ s, w s • (mstateConj (U y) (hU y) (ρ_blk s)).M.mat := fun y => by
        change U y * (dephaseCentral P ρ).M.mat * (U y)ᴴ = _
        have hmat := congrArg HermitianMat.mat hρ_dep_decomp
        rw [hmat, HermitianMat.mat_finset_sum, Matrix.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [HermitianMat.mat_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
      simp_rw [hterm, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      change (∑ y : Fin ι, (p y : ℝ) • (w s • (mstateConj (U y) (hU y) (ρ_blk s)).M.mat)) =
        w s • (∑ y : Fin ι, (p y : ℝ) • (mstateConj (U y) (hU y) (ρ_blk s)).M).mat
      rw [HermitianMat.mat_finset_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ => by rw [HermitianMat.mat_smul, smul_comm]
    -- Orthogonality across sectors (restricting to active sectors `w s > 0`, or keeping zero-weight terms `0`)
    let S_act : Finset (Fin rK → ZMod 2) := Finset.univ.filter fun s => 0 < w s
    have hS_dep : Sᵥₙ (dephaseCentral P ρ) =
        (∑ s ∈ S_act, Real.negMulLog (w s)) + ∑ s ∈ S_act, w s * Sᵥₙ (ρ_blk s) := by
      have hsub : (dephaseCentral P ρ).M = ∑ s : S_act, w s.1 • (ρ_blk s.1).M := by
        rw [hρ_dep_decomp, Finset.sum_coe_sort S_act (fun s => w s • (ρ_blk s).M)]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_
        simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hw0 : w s = 0 := le_antisymm (not_lt.mp hs) (hw_nn s)
        rw [hw0, zero_smul]
      have horth : ∀ s t : S_act, s ≠ t → (ρ_blk s.1).m * (ρ_blk t.1).m = 0 := by
        intro ⟨s, hs⟩ ⟨t, ht⟩ hst
        have hne : s ≠ t := fun h => hst (Subtype.ext h)
        have hs_pos : 0 < w s := (Finset.mem_filter.mp hs).2
        have ht_pos : 0 < w t := (Finset.mem_filter.mp ht).2
        rw [← hsupp_blk s hs_pos, ← hsupp_blk t ht_pos]
        calc (Psec s * (ρ_blk s).m * Psec s) * (Psec t * (ρ_blk t).m * Psec t)
            = Psec s * (ρ_blk s).m * (Psec s * Psec t) * (ρ_blk t).m * Psec t := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hPsec.2.2.1 s t hne, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
      have h := Sᵥₙ_block_sum (dephaseCentral P ρ) (fun s : S_act => w s.1) (fun s => hw_nn s.1)
        (fun s : S_act => ρ_blk s.1) hsub horth
      rw [Finset.sum_coe_sort S_act (fun s => Real.negMulLog (w s)),
        Finset.sum_coe_sort S_act (fun s => w s * Sᵥₙ (ρ_blk s))] at h
      exact h
    have hS_mix : Sᵥₙ (mstateMix p (fun y => mstateConj (U y) (hU y) (dephaseCentral P ρ))) =
        (∑ s ∈ S_act, Real.negMulLog (w s)) + ∑ s ∈ S_act, w s * Sᵥₙ (σ_bar_blk s) := by
      have hsub : (mstateMix p (fun y => mstateConj (U y) (hU y) (dephaseCentral P ρ))).M =
          ∑ s : S_act, w s.1 • (σ_bar_blk s.1).M := by
        rw [hσ_decomp, Finset.sum_coe_sort S_act (fun s => w s • (σ_bar_blk s).M)]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_
        simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hw0 : w s = 0 := le_antisymm (not_lt.mp hs) (hw_nn s)
        rw [hw0, zero_smul]
      have hsupp_σ : ∀ s, 0 < w s → Psec s * (σ_bar_blk s).m * Psec s = (σ_bar_blk s).m := by
        intro s hs
        change Psec s * (∑ y : Fin ι, (p y : ℝ) • (mstateConj (U y) (hU y) (ρ_blk s)).M).mat * Psec s =
          (∑ y : Fin ι, (p y : ℝ) • (mstateConj (U y) (hU y) (ρ_blk s)).M).mat
        rw [HermitianMat.mat_finset_sum, Matrix.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [HermitianMat.mat_smul, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        change Psec s * (U y * (ρ_blk s).m * (U y)ᴴ) * Psec s = U y * (ρ_blk s).m * (U y)ᴴ
        have hcU := hcomm_alg s (U y) (hU_alg y)
        have hcU' : (U y)ᴴ * Psec s = Psec s * (U y)ᴴ := by
          have h := congrArg Matrix.conjTranspose hcU
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPsec.1 s] at h
          exact h.symm
        calc Psec s * (U y * (ρ_blk s).m * (U y)ᴴ) * Psec s
            = (Psec s * U y) * (ρ_blk s).m * ((U y)ᴴ * Psec s) := by simp only [Matrix.mul_assoc]
          _ = (U y * Psec s) * (ρ_blk s).m * (Psec s * (U y)ᴴ) := by rw [← hcU, hcU']
          _ = U y * (Psec s * (ρ_blk s).m * Psec s) * (U y)ᴴ := by simp only [Matrix.mul_assoc]
          _ = U y * (ρ_blk s).m * (U y)ᴴ := by rw [hsupp_blk s hs]
      have horth : ∀ s t : S_act, s ≠ t → (σ_bar_blk s.1).m * (σ_bar_blk t.1).m = 0 := by
        intro ⟨s, hs⟩ ⟨t, ht⟩ hst
        have hne : s ≠ t := fun h => hst (Subtype.ext h)
        have hs_pos : 0 < w s := (Finset.mem_filter.mp hs).2
        have ht_pos : 0 < w t := (Finset.mem_filter.mp ht).2
        rw [← hsupp_σ s hs_pos, ← hsupp_σ t ht_pos]
        calc (Psec s * (σ_bar_blk s).m * Psec s) * (Psec t * (σ_bar_blk t).m * Psec t)
            = Psec s * (σ_bar_blk s).m * (Psec s * Psec t) * (σ_bar_blk t).m * Psec t := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hPsec.2.2.1 s t hne, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
      have h := Sᵥₙ_block_sum (mstateMix p (fun y => mstateConj (U y) (hU y) (dephaseCentral P ρ)))
        (fun s : S_act => w s.1) (fun s => hw_nn s.1) (fun s : S_act => σ_bar_blk s.1) hsub horth
      rw [Finset.sum_coe_sort S_act (fun s => Real.negMulLog (w s)),
        Finset.sum_coe_sort S_act (fun s => w s * Sᵥₙ (σ_bar_blk s))] at h
      exact h
    -- Combine: Holevo = ∑_{s ∈ S_act} w_s (Sᵥₙ(σ_bar_blk s) - Sᵥₙ(ρ_blk s)) ≤ ∑_{s ∈ S_act} w_s (2 d ln 2) = 2 d ln 2
    unfold holevoInfo
    have havg_S : ∑ y : Fin ι, (p y : ℝ) * Sᵥₙ (mstateConj (U y) (hU y) (dephaseCentral P ρ)) =
        Sᵥₙ (dephaseCentral P ρ) := by
      simp_rw [Sᵥₙ_mstateConj, ← Finset.sum_mul, p.normalized, one_mul]
    rw [havg_S, hS_mix, hS_dep]
    have hdiff : ((∑ s ∈ S_act, Real.negMulLog (w s)) + ∑ s ∈ S_act, w s * Sᵥₙ (σ_bar_blk s)) -
        ((∑ s ∈ S_act, Real.negMulLog (w s)) + ∑ s ∈ S_act, w s * Sᵥₙ (ρ_blk s)) =
        ∑ s ∈ S_act, w s * (Sᵥₙ (σ_bar_blk s) - Sᵥₙ (ρ_blk s)) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hdiff]
    have hlog2d : Real.log ((2 ^ (2 * d) : ℕ) : ℝ) = 2 * (d : ℝ) * Real.log 2 := by
      push_cast; rw [Real.log_pow]; push_cast; ring
    have hw_act_sum : ∑ s ∈ S_act, w s = 1 := by
      rw [← hw_sum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_
      simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact le_antisymm (not_lt.mp hs) (hw_nn s)
    calc ∑ s ∈ S_act, w s * (Sᵥₙ (σ_bar_blk s) - Sᵥₙ (ρ_blk s))
        ≤ ∑ s ∈ S_act, w s * (2 * (d : ℝ) * Real.log 2) := by
          refine Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (hw_nn s)
          have hsec := sector_unitary_mixture_entropy_le (ρ_blk s) (Psec s) (hPsec.1 s) (hPsec.2.1 s)
            (hsupp_blk s (Finset.mem_filter.mp hs).2) p U hU
            (Nat.one_le_pow (2 * d) 2 (by norm_num)) (hspan_sector s)
          rwa [hlog2d] at hsec
      _ = (∑ s ∈ S_act, w s) * (2 * (d : ℝ) * Real.log 2) := (Finset.sum_mul ..).symm
      _ = 2 * (d : ℝ) * Real.log 2 := by rw [hw_act_sum, one_mul]

/-- Two-register Pauli subalgebra generated by `{P_i ⊗ I, I ⊗ P_i | i : Fin M}`
    (which contains `R_i = (P_i ⊗ I + I ⊗ P_i)/4` and `R_i^2 = (I + P_i ⊗ P_i)/8`). -/
def pauliAlgTwoReg {n M : ℕ} (P : Fin M → PauliString n) :
    Subalgebra ℂ (Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ) :=
  Algebra.adjoin ℂ
    ((Set.range fun i : Fin M => pauliMat (P i) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) ∪
     (Set.range fun i : Fin M => (1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ pauliMat (P i)))

/-- Two-register central-Pauli sector dephasing `𝒟₂(ρ₂) = ∑_{s₁, s₂} (Π_{s₁} ⊗ Π_{s₂}) ρ₂ (Π_{s₁} ⊗ Π_{s₂})`
    (`app_full_pair.tex:28–30`). -/
def dephaseCentralTwoReg {n M : ℕ} (P : Fin M → PauliString n)
    (ρ₂ : MState (QubitVec n × QubitVec n)) : MState (QubitVec n × QubitVec n) :=
  let K := LinearMap.ker (pauliCommMatrix P).mulVecLin
  let b := Module.finBasis (ZMod 2) K
  let rK := Module.finrank (ZMod 2) K
  let Q : Fin rK → Matrix (QubitVec n) (QubitVec n) ℂ := fun a => pauliMat (pauliProdStr P (b a).1)
  let Psec : (Fin rK → ZMod 2) → Matrix (QubitVec n) (QubitVec n) ℂ := fun s => commutingInvolutionProj Q s
  have hPsec := commutingInvolutionProj_props Q (fun a => pauliMat_hermitian _)
    (fun a => pauliMat_sq_one _) (fun a c => pauliProdStr_comm_ker P (b a).2)
  let Psec2 : (Fin rK → ZMod 2) × (Fin rK → ZMod 2) →
      Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ :=
    fun s => Psec s.1 ⊗ₖ Psec s.2
  have hPsec2_H : ∀ s, (Psec2 s)ᴴ = Psec2 s := fun s => by
    dsimp [Psec2]; rw [Matrix.conjTranspose_kronecker, hPsec.1 s.1, hPsec.1 s.2]
  have hPsec2_sq : ∀ s, Psec2 s * Psec2 s = Psec2 s := fun s => by
    dsimp [Psec2]; rw [← Matrix.mul_kronecker_mul, hPsec.2.1 s.1, hPsec.2.1 s.2]
  have hPsec2_sum : ∑ s, Psec2 s = 1 := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    dsimp [Psec2]
    rw [Matrix.sum_apply, Fintype.sum_prod_type]
    simp_rw [Matrix.kroneckerMap_apply, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Matrix.sum_apply, show ∑ s, Psec s = 1 from hPsec.2.2.2.1]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2]
  have hρ₂H : ρ₂.mᴴ = ρ₂.m := ρ₂.M.H.eq
  { M := ⟨∑ s, Psec2 s * ρ₂.m * Psec2 s, by
      rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPsec2_H s,
        hρ₂H, Matrix.mul_assoc]⟩
    nonneg := HermitianMat.zero_le_iff.mpr <|
      Finset.sum_induction _ (fun X : Matrix _ _ ℂ => X.PosSemidef)
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun s _ => by
          have h1 : Psec2 s * ρ₂.m * Psec2 s = Psec2 s * ρ₂.m * (Psec2 s)ᴴ := by rw [hPsec2_H s]
          rw [h1]
          exact (HermitianMat.zero_le_iff.mp ρ₂.nonneg).mul_mul_conjTranspose_same (Psec2 s)
    tr := by
      change Complex.re (∑ s, Psec2 s * ρ₂.m * Psec2 s).trace = 1
      rw [Matrix.trace_sum]
      have hterm : ∀ s, (Psec2 s * ρ₂.m * Psec2 s).trace = (Psec2 s * ρ₂.m).trace := fun s => by
        rw [Matrix.trace_mul_cycle, hPsec2_sq s]
      simp_rw [hterm]
      rw [← Matrix.trace_sum, ← Finset.sum_mul, hPsec2_sum, Matrix.one_mul]
      exact ρ₂.tr }

/-- Exact two-copy empirical square identity `R_i^2 = (I + P_i ⊗ P_i) / 8` (`app_full_pair.tex:22`). -/
lemma pairEmpiricalSquare_eq {n : ℕ} (P : PauliString n) :
    let R : HermitianMat (QubitVec n × QubitVec n) ℂ :=
      (1 / 4 : ℝ) • (hermitianKron (pauliHerm P) (1 : HermitianMat (QubitVec n) ℂ) +
        hermitianKron (1 : HermitianMat (QubitVec n) ℂ) (pauliHerm P))
    R ^ 2 = (1 / 8 : ℝ) • ((1 : HermitianMat (QubitVec n × QubitVec n) ℂ) +
      hermitianKron (pauliHerm P) (pauliHerm P)) := by
  intro R
  apply Subtype.ext
  change (R ^ 2).mat = ((1 / 8 : ℝ) • ((1 : HermitianMat (QubitVec n × QubitVec n) ℂ) +
    hermitianKron (pauliHerm P) (pauliHerm P))).mat
  rw [HermitianMat.mat_pow, sq]
  dsimp [R]
  rw [HermitianMat.mat_smul, HermitianMat.mat_add, hermitianKron_mat, hermitianKron_mat,
    HermitianMat.mat_one, pauliHerm_mat, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [pauliMat_sq_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one,
    HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_one, hermitianKron_mat, pauliHerm_mat]
  ext a b
  simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul]
  push_cast; ring

/-- **Two-register central-Pauli sector dephasing Holevo bound (`app_full_pair.tex:28–30`):**
    Dephasing both registers independently in central-Pauli sectors preserves all pair-test
    means `(P_i ⊗ I + I ⊗ P_i)/4` and `P_i ⊗ P_i`, and bounds the Holevo information of any
    unitary ensemble in `pauliAlgTwoReg P` by `4 * d * Real.log 2` (`0` when commuting). -/
theorem central_pauli_dephasing_holevo_two_reg {n M ι : ℕ}
    (P : Fin M → PauliString n) (ρ₂ : MState (QubitVec n × QubitVec n))
    (p : ProbDistribution (Fin ι))
    (U : Fin ι → Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ)
    (hU : ∀ y, U y ∈ Matrix.unitaryGroup (QubitVec n × QubitVec n) ℂ)
    (hU_alg : ∀ y, U y ∈ pauliAlgTwoReg P) :
    ∃ d : ℕ,
      (pauliCommMatrix P).rank = 2 * d ∧
      2 * d ≤ min (2 * n) M ∧
      (∀ i : Fin M,
        (dephaseCentralTwoReg P ρ₂).exp_val
          ((1 / 4 : ℝ) • (hermitianKron (pauliHerm (P i)) 1 + hermitianKron 1 (pauliHerm (P i)))) =
          ρ₂.exp_val ((1 / 4 : ℝ) • (hermitianKron (pauliHerm (P i)) 1 + hermitianKron 1 (pauliHerm (P i)))) ∧
        (dephaseCentralTwoReg P ρ₂).exp_val (hermitianKron (pauliHerm (P i)) (pauliHerm (P i))) =
          ρ₂.exp_val (hermitianKron (pauliHerm (P i)) (pauliHerm (P i)))) ∧
      holevoInfo p (fun y => mstateConj (U y) (hU y) (dephaseCentralTwoReg P ρ₂)) ≤
        4 * (d : ℝ) * Real.log 2 := by
  obtain ⟨d, hrank2d, hrank_le⟩ := pauliCommMatrix_rank_spec P
  let K := LinearMap.ker (pauliCommMatrix P).mulVecLin
  let b := Module.finBasis (ZMod 2) K
  let rK := Module.finrank (ZMod 2) K
  let Q : Fin rK → Matrix (QubitVec n) (QubitVec n) ℂ := fun a => pauliMat (pauliProdStr P (b a).1)
  let Psec : (Fin rK → ZMod 2) → Matrix (QubitVec n) (QubitVec n) ℂ := fun s => commutingInvolutionProj Q s
  have hPsec := commutingInvolutionProj_props Q (fun a => pauliMat_hermitian _)
    (fun a => pauliMat_sq_one _) (fun a c => pauliProdStr_comm_ker P (b a).2)
  let Psec2 : (Fin rK → ZMod 2) × (Fin rK → ZMod 2) →
      Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ :=
    fun s => Psec s.1 ⊗ₖ Psec s.2
  have hPsec2_H : ∀ s, (Psec2 s)ᴴ = Psec2 s := fun s => by
    dsimp [Psec2]; rw [Matrix.conjTranspose_kronecker, hPsec.1 s.1, hPsec.1 s.2]
  have hPsec2_sq : ∀ s, Psec2 s * Psec2 s = Psec2 s := fun s => by
    dsimp [Psec2]; rw [← Matrix.mul_kronecker_mul, hPsec.2.1 s.1, hPsec.2.1 s.2]
  have hPsec2_orth : ∀ s t, s ≠ t → Psec2 s * Psec2 t = 0 := by
    intro s t hst
    dsimp [Psec2]; rw [← Matrix.mul_kronecker_mul]
    by_cases h1 : s.1 = t.1
    · have h2 : s.2 ≠ t.2 := fun h => hst (Prod.ext h1 h)
      rw [hPsec.2.2.1 s.2 t.2 h2, Matrix.kronecker_zero]
    · rw [hPsec.2.2.1 s.1 t.1 h1, Matrix.zero_kronecker]
  have hPsec2_sum : ∑ s, Psec2 s = 1 := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    dsimp [Psec2]
    rw [Matrix.sum_apply, Fintype.sum_prod_type]
    simp_rw [Matrix.kroneckerMap_apply, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Matrix.sum_apply, show ∑ s, Psec s = 1 from hPsec.2.2.2.1]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2]
  -- `pauliAlgTwoReg P` is spanned by `{pauliProdStr P u ⊗ pauliProdStr P v}`
  have halg2_span : (pauliAlgTwoReg P).toSubmodule ≤
      Submodule.span ℂ (Set.range fun uv : (Fin M → ZMod 2) × (Fin M → ZMod 2) =>
        pauliMat (pauliProdStr P uv.1) ⊗ₖ pauliMat (pauliProdStr P uv.2)) := by
    let S2 : Submodule ℂ (Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ) :=
      Submodule.span ℂ (Set.range fun uv : (Fin M → ZMod 2) × (Fin M → ZMod 2) =>
        pauliMat (pauliProdStr P uv.1) ⊗ₖ pauliMat (pauliProdStr P uv.2))
    have h1 : (1 : Matrix (QubitVec n × QubitVec n) _ ℂ) ∈ S2 := by
      rw [← Matrix.one_kronecker_one, ← pauliMat_pauliId, ← pauliProdStr_zero P]
      exact Submodule.subset_span ⟨(0, 0), rfl⟩
    have hmul : ∀ X ∈ S2, ∀ Y ∈ S2, X * Y ∈ S2 := by
      intro X hX
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
      · rintro _ ⟨⟨u₁, u₂⟩, rfl⟩ Y hY
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
        · rintro _ ⟨⟨v₁, v₂⟩, rfl⟩
          rw [← Matrix.mul_kronecker_mul, pauliMat_mul_eq, pauliMat_mul_eq,
            ← pauliProdStr_add, ← pauliProdStr_add, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
          exact S2.smul_mem _ (Submodule.subset_span ⟨(u₁ + v₁, u₂ + v₂), rfl⟩)
        · rw [Matrix.mul_zero]; exact S2.zero_mem
        · intro A B _ _ hA hB; rw [Matrix.mul_add]; exact S2.add_mem hA hB
        · intro c A _ hA; rw [Matrix.mul_smul]; exact S2.smul_mem c hA
      · intro Y _; rw [Matrix.zero_mul]; exact S2.zero_mem
      · intro A B _ _ hA hB Y hY; rw [Matrix.add_mul]; exact S2.add_mem (hA Y hY) (hB Y hY)
      · intro c A _ hA Y hY; rw [Matrix.smul_mul]; exact S2.smul_mem c (hA Y hY)
    let S2_alg : Subalgebra ℂ (Matrix (QubitVec n × QubitVec n) _ ℂ) :=
      { S2 with
        one_mem' := h1
        mul_mem' := fun {a b} ha hb => hmul a ha b hb
        algebraMap_mem' := fun c => by rw [Algebra.algebraMap_eq_smul_one]; exact S2.smul_mem c h1 }
    have hle : pauliAlgTwoReg P ≤ S2_alg := by
      refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
      · rintro _ ⟨i, rfl⟩
        dsimp only
        rw [← pauliProdStr_single P i, ← pauliMat_pauliId, ← pauliProdStr_zero P]
        exact Submodule.subset_span ⟨(Pi.single i 1, 0), rfl⟩
      · rintro _ ⟨i, rfl⟩
        dsimp only
        rw [← pauliProdStr_single P i, ← pauliMat_pauliId, ← pauliProdStr_zero P]
        exact Submodule.subset_span ⟨(0, Pi.single i 1), rfl⟩
    exact fun x hx => hle hx
  have hcomm_2 : ∀ s (A : Matrix (QubitVec n × QubitVec n) _ ℂ), A ∈ pauliAlgTwoReg P → A * Psec2 s = Psec2 s * A := by
    intro s A hA
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (halg2_span hA)
    · rintro _ ⟨⟨u, v⟩, rfl⟩
      dsimp [Psec2]; rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        hPsec.2.2.2.2.2 s.1 _ (fun a => (pauliProdStr_comm_ker P (b a).2).symm),
        hPsec.2.2.2.2.2 s.2 _ (fun a => (pauliProdStr_comm_ker P (b a).2).symm)]
    · simp
    · intro X Y _ _ hX hY; rw [Matrix.add_mul, Matrix.mul_add, hX, hY]
    · intro c X _ hX; rw [Matrix.smul_mul, Matrix.mul_smul, hX]
  refine ⟨d, hrank2d, hrank_le, ?_, ?_⟩
  · -- (1) Preserves both `(P_i ⊗ I + I ⊗ P_i)/4` and `P_i ⊗ P_i`
    intro i
    have hpres : ∀ A : HermitianMat (QubitVec n × QubitVec n) ℂ,
        (∀ s, A.mat * Psec2 s = Psec2 s * A.mat) →
        (dephaseCentralTwoReg P ρ₂).exp_val A = ρ₂.exp_val A := by
      intro A hA
      change Complex.re ((∑ s, Psec2 s * ρ₂.m * Psec2 s) * A.mat).trace = Complex.re (ρ₂.m * A.mat).trace
      rw [Finset.sum_mul, Matrix.trace_sum]
      have hterm : ∀ s, (Psec2 s * ρ₂.m * Psec2 s * A.mat).trace = (Psec2 s * ρ₂.m * A.mat).trace := fun s => by
        rw [Matrix.mul_assoc (Psec2 s * ρ₂.m), ← hA s, ← Matrix.mul_assoc,
          Matrix.trace_mul_comm _ (Psec2 s), ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPsec2_sq s]
      simp_rw [hterm]
      rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.sum_mul, hPsec2_sum, Matrix.one_mul]
    have hP1 : (pauliMat (P i) ⊗ₖ (1 : Matrix (QubitVec n) _ ℂ)) ∈ pauliAlgTwoReg P :=
      Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
    have hP2 : ((1 : Matrix (QubitVec n) _ ℂ) ⊗ₖ pauliMat (P i)) ∈ pauliAlgTwoReg P :=
      Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
    constructor
    · refine hpres _ fun s => ?_
      refine hcomm_2 s _ ?_
      rw [HermitianMat.mat_smul, HermitianMat.mat_add, hermitianKron_mat, hermitianKron_mat,
        HermitianMat.mat_one, pauliHerm_mat]
      have hsc : (1 / 4 : ℝ) • (pauliMat (P i) ⊗ₖ (1 : Matrix (QubitVec n) _ ℂ) +
          (1 : Matrix (QubitVec n) _ ℂ) ⊗ₖ pauliMat (P i)) =
          ((1 / 4 : ℝ) : ℂ) • (pauliMat (P i) ⊗ₖ 1 + 1 ⊗ₖ pauliMat (P i)) := by
        ext x y; simp [Complex.real_smul]; ring
      rw [hsc]
      exact Subalgebra.smul_mem _ (Subalgebra.add_mem _ hP1 hP2) _
    · refine hpres _ fun s => ?_
      refine hcomm_2 s _ ?_
      rw [hermitianKron_mat, pauliHerm_mat]
      have hmul : pauliMat (P i) ⊗ₖ pauliMat (P i) =
          (pauliMat (P i) ⊗ₖ (1 : Matrix (QubitVec n) _ ℂ)) * ((1 : Matrix (QubitVec n) _ ℂ) ⊗ₖ pauliMat (P i)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      rw [hmul]
      exact Subalgebra.mul_mem _ hP1 hP2
  · -- (2) Two-register Holevo bound `≤ 4 d ln 2`
    have hker_scalar : ∀ (s : Fin rK → ZMod 2) (v : Fin M → ZMod 2), v ∈ K →
        ∃ c : ℂ, pauliMat (pauliProdStr P v) * Psec s = c • Psec s := by
      intro s v hv
      have hv_repr : (⟨v, hv⟩ : K) = ∑ a : Fin rK, b.repr ⟨v, hv⟩ a • b a := (b.sum_repr ⟨v, hv⟩).symm
      have hv_eq : v = ∑ a : Fin rK, b.repr ⟨v, hv⟩ a • (b a).1 := by
        have h := congrArg K.subtype hv_repr
        rw [map_sum] at h
        simp only [LinearMap.map_smul] at h
        exact h
      rw [hv_eq]
      suffices ∀ (t : Finset (Fin rK)),
          ∃ c : ℂ, pauliMat (pauliProdStr P (∑ a ∈ t, b.repr ⟨v, hv⟩ a • (b a).1)) * Psec s = c • Psec s from
        this Finset.univ
      intro t
      induction t using Finset.induction_on with
      | empty => refine ⟨1, ?_⟩; simp [pauliProdStr_zero, pauliMat_pauliId]
      | insert a t' ha ih =>
        obtain ⟨c', hc'⟩ := ih
        rw [Finset.sum_insert ha, pauliProdStr_add]
        set Pa := pauliProdStr P (b.repr ⟨v, hv⟩ a • (b a).1)
        set Pt := pauliProdStr P (∑ x ∈ t', b.repr ⟨v, hv⟩ x • (b x).1)
        have hmul := pauliMat_mul_eq Pa Pt
        have hne := pauliMulPhase_ne_zero Pa Pt
        have hsingle : ∃ ca : ℂ, pauliMat Pa * Psec s = ca • Psec s := by
          have hz : b.repr ⟨v, hv⟩ a = 0 ∨ b.repr ⟨v, hv⟩ a = 1 := by
            generalize b.repr ⟨v, hv⟩ a = x; revert x; decide
          rcases hz with h0 | h1
          · refine ⟨1, ?_⟩; simp [Pa, h0, pauliProdStr_zero, pauliMat_pauliId]
          · refine ⟨if s a = 0 then 1 else -1, ?_⟩; simpa [Pa, h1] using hPsec.2.2.2.2.1 s a
        obtain ⟨ca, hca⟩ := hsingle
        refine ⟨(pauliMulPhase Pa Pt)⁻¹ * (ca * c'), ?_⟩
        have h1 : pauliMat (pauliMul Pa Pt) =
            (pauliMulPhase Pa Pt)⁻¹ • (pauliMat Pa * pauliMat Pt) := by
          rw [hmul, smul_smul, inv_mul_cancel₀ hne, one_smul]
        rw [h1, Matrix.smul_mul, Matrix.mul_assoc, hc', Matrix.mul_smul, hca, smul_smul, smul_smul]
        congr 1; ring
    have hspan_sector2 : ∀ s : (Fin rK → ZMod 2) × (Fin rK → ZMod 2),
        Module.finrank ℂ (Submodule.span ℂ (Set.range fun y : Fin ι => U y * Psec2 s)) ≤ 2 ^ (4 * d) := by
      intro s
      let Q_quot := (Fin M → ZMod 2) ⧸ K
      have hcard_quot : Fintype.card Q_quot = 2 ^ (2 * d) := by
        have hfr_quot : Module.finrank (ZMod 2) Q_quot = 2 * d := by
          have h2 : Module.finrank (ZMod 2) (Fin M → ZMod 2) = M := by simp
          have h1 : Module.finrank (ZMod 2) Q_quot + Module.finrank (ZMod 2) K = M := by
            have := Submodule.finrank_quotient_add_finrank K
            rwa [h2] at this
          have h3 : Module.finrank (ZMod 2) (LinearMap.range (pauliCommMatrix P).mulVecLin) = 2 * d := by
            simpa [Matrix.rank] using hrank2d
          have h4 : Module.finrank (ZMod 2) (LinearMap.range (pauliCommMatrix P).mulVecLin) +
              Module.finrank (ZMod 2) K = M := by
            have := LinearMap.finrank_range_add_finrank_ker (pauliCommMatrix P).mulVecLin
            rwa [h2] at this
          omega
        have hcb := Module.card_eq_pow_finrank (K := ZMod 2) (V := Q_quot)
        rw [hcb, hfr_quot, ZMod.card 2]
      let rep : Q_quot → (Fin M → ZMod 2) := fun q => Quotient.out q
      let span_rep : Submodule ℂ (Matrix (QubitVec n × QubitVec n) _ ℂ) :=
        Submodule.span ℂ (Set.range fun qq : Q_quot × Q_quot =>
          (pauliMat (pauliProdStr P (rep qq.1)) * Psec s.1) ⊗ₖ (pauliMat (pauliProdStr P (rep qq.2)) * Psec s.2))
      have hle_span : Submodule.span ℂ (Set.range fun y : Fin ι => U y * Psec2 s) ≤ span_rep := by
        rw [Submodule.span_le]
        rintro _ ⟨y, rfl⟩
        suffices ∀ A ∈ Submodule.span ℂ (Set.range fun uv : (Fin M → ZMod 2) × (Fin M → ZMod 2) =>
            pauliMat (pauliProdStr P uv.1) ⊗ₖ pauliMat (pauliProdStr P uv.2)),
            A * Psec2 s ∈ span_rep from this (U y) (halg2_span (hU_alg y))
        intro A hA
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
        · rintro _ ⟨⟨u, v⟩, rfl⟩
          let q₁ : Q_quot := Submodule.Quotient.mk u
          let q₂ : Q_quot := Submodule.Quotient.mk v
          have hdu : u - rep q₁ ∈ K := (Submodule.Quotient.eq K).mp (Quotient.out_eq q₁).symm
          have hdv : v - rep q₂ ∈ K := (Submodule.Quotient.eq K).mp (Quotient.out_eq q₂).symm
          obtain ⟨c₁, hc₁⟩ := hker_scalar s.1 (u - rep q₁) hdu
          obtain ⟨c₂, hc₂⟩ := hker_scalar s.2 (v - rep q₂) hdv
          have hfactor : ∀ (w : Fin M → ZMod 2) (q : Q_quot) (s0 : Fin rK → ZMod 2) (c : ℂ),
              pauliMat (pauliProdStr P (w - rep q)) * Psec s0 = c • Psec s0 →
              ∃ c' : ℂ, pauliMat (pauliProdStr P w) * Psec s0 = c' • (pauliMat (pauliProdStr P (rep q)) * Psec s0) := by
            intro w q s0 c hc
            have hw_eq : w = rep q + (w - rep q) := by abel
            rw [hw_eq, pauliProdStr_add]
            set Pq := pauliProdStr P (rep q)
            set Pd := pauliProdStr P (w - rep q)
            have hmul := pauliMat_mul_eq Pq Pd
            have hne := pauliMulPhase_ne_zero Pq Pd
            refine ⟨(pauliMulPhase Pq Pd)⁻¹ * c, ?_⟩
            have h1 : pauliMat (pauliMul Pq Pd) =
                (pauliMulPhase Pq Pd)⁻¹ • (pauliMat Pq * pauliMat Pd) := by
              rw [hmul, smul_smul, inv_mul_cancel₀ hne, one_smul]
            rw [h1, Matrix.smul_mul, Matrix.mul_assoc, hc, Matrix.mul_smul, smul_smul]
          obtain ⟨c₁', hc₁'⟩ := hfactor u q₁ s.1 c₁ hc₁
          obtain ⟨c₂', hc₂'⟩ := hfactor v q₂ s.2 c₂ hc₂
          dsimp [Psec2]
          rw [← Matrix.mul_kronecker_mul, hc₁', hc₂', Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
          exact span_rep.smul_mem _ (Submodule.subset_span ⟨(q₁, q₂), rfl⟩)
        · rw [Matrix.zero_mul]; exact span_rep.zero_mem
        · intro A B _ _ hA hB; rw [Matrix.add_mul]; exact span_rep.add_mem hA hB
        · intro c A _ hA; rw [Matrix.smul_mul]; exact span_rep.smul_mem c hA
      calc Module.finrank ℂ (Submodule.span ℂ (Set.range fun y : Fin ι => U y * Psec2 s))
          ≤ Module.finrank ℂ span_rep := Submodule.finrank_mono hle_span
        _ ≤ (Set.range fun qq : Q_quot × Q_quot =>
              (pauliMat (pauliProdStr P (rep qq.1)) * Psec s.1) ⊗ₖ
                (pauliMat (pauliProdStr P (rep qq.2)) * Psec s.2)).toFinset.card :=
            finrank_span_le_card _
        _ ≤ Fintype.card (Q_quot × Q_quot) := by rw [Set.toFinset_range]; exact Finset.card_image_le
        _ = 2 ^ (4 * d) := by
            rw [Fintype.card_prod, hcard_quot, ← pow_add]; congr 1; omega
    -- Same sector decomposition & Araki-Lieb argument as 1-register case
    let w : (Fin rK → ZMod 2) × (Fin rK → ZMod 2) → ℝ := fun s => Complex.re (Psec2 s * ρ₂.m * Psec2 s).trace
    have hw_nn : ∀ s, 0 ≤ w s := fun s => by
      have hpsd : (Psec2 s * ρ₂.m * Psec2 s).PosSemidef := by
        have h1 : Psec2 s * ρ₂.m * Psec2 s = Psec2 s * ρ₂.m * (Psec2 s)ᴴ := by rw [hPsec2_H s]
        rw [h1]; exact (HermitianMat.zero_le_iff.mp ρ₂.nonneg).mul_mul_conjTranspose_same (Psec2 s)
      exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
    have hw_sum : ∑ s, w s = 1 := by
      dsimp [w]; rw [← Complex.re_sum, ← Matrix.trace_sum]; exact (dephaseCentralTwoReg P ρ₂).tr
    have hρ₂H : ρ₂.mᴴ = ρ₂.m := ρ₂.M.H.eq
    let ρ_blk : (Fin rK → ZMod 2) × (Fin rK → ZMod 2) → MState (QubitVec n × QubitVec n) := fun s =>
      if hpos : 0 < w s then
        { M := ⟨((w s)⁻¹ : ℂ) • (Psec2 s * ρ₂.m * Psec2 s), by
            rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
              Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              hPsec2_H s, hρ₂H, Matrix.mul_assoc, star_inv₀,
              Complex.star_def, Complex.conj_ofReal]⟩
          nonneg := HermitianMat.zero_le_iff.mpr (by
            have hpsd : (Psec2 s * ρ₂.m * Psec2 s).PosSemidef := by
              have h1 : Psec2 s * ρ₂.m * Psec2 s = Psec2 s * ρ₂.m * (Psec2 s)ᴴ := by rw [hPsec2_H s]
              rw [h1]; exact (HermitianMat.zero_le_iff.mp ρ₂.nonneg).mul_mul_conjTranspose_same (Psec2 s)
            exact hpsd.smul (by exact_mod_cast inv_nonneg.mpr hpos.le))
          tr := by
            change Complex.re (((w s)⁻¹ : ℂ) • (Psec2 s * ρ₂.m * Psec2 s)).trace = 1
            rw [Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
            exact inv_mul_cancel₀ hpos.ne' }
      else ρ₂
    have hblock_zero : ∀ s, ¬ 0 < w s → Psec2 s * ρ₂.m * Psec2 s = 0 := by
      intro s hnot
      have hw0 : w s = 0 := le_antisymm (not_lt.mp hnot) (hw_nn s)
      have hpsd : (Psec2 s * ρ₂.m * Psec2 s).PosSemidef := by
        have h1 : Psec2 s * ρ₂.m * Psec2 s = Psec2 s * ρ₂.m * (Psec2 s)ᴴ := by rw [hPsec2_H s]
        rw [h1]; exact (HermitianMat.zero_le_iff.mp ρ₂.nonneg).mul_mul_conjTranspose_same (Psec2 s)
      exact hpsd.trace_eq_zero_iff.mp (Complex.ext hw0 (Complex.nonneg_iff.mp hpsd.trace_nonneg).2.symm)
    have hρ_dep_decomp : (dephaseCentralTwoReg P ρ₂).M = ∑ s, w s • (ρ_blk s).M := by
      apply Subtype.ext
      change (∑ s, Psec2 s * ρ₂.m * Psec2 s) = (∑ s, w s • (ρ_blk s).M).mat
      rw [HermitianMat.mat_finset_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [HermitianMat.mat_smul]
      by_cases hpos : 0 < w s
      · dsimp [ρ_blk]; rw [dite_eq_left hpos]
        change Psec2 s * ρ₂.m * Psec2 s = w s • (((w s)⁻¹ : ℂ) • (Psec2 s * ρ₂.m * Psec2 s))
        have hwne : ((w s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        ext a b
        simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hwne, one_mul]
      · rw [hblock_zero s hpos]
        rw [le_antisymm (not_lt.mp hpos) (hw_nn s), zero_smul]
    have hsupp_blk : ∀ s, 0 < w s → Psec2 s * (ρ_blk s).m * Psec2 s = (ρ_blk s).m := by
      intro s hpos
      dsimp [ρ_blk]; rw [dite_eq_left hpos]
      change Psec2 s * (((w s)⁻¹ : ℂ) • (Psec2 s * ρ₂.m * Psec2 s)) * Psec2 s = _
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1; simp only [Matrix.mul_assoc, hPsec2_sq s]; rw [← Matrix.mul_assoc, hPsec2_sq s]
    let σ_bar_blk : (Fin rK → ZMod 2) × (Fin rK → ZMod 2) → MState (QubitVec n × QubitVec n) :=
      fun s => mstateMix p (fun y => mstateConj (U y) (hU y) (ρ_blk s))
    have hσ_decomp : (mstateMix p (fun y => mstateConj (U y) (hU y) (dephaseCentralTwoReg P ρ₂))).M =
        ∑ s, w s • (σ_bar_blk s).M := by
      apply Subtype.ext
      change (∑ y : Fin ι, (p y : ℝ) • (mstateConj (U y) (hU y) (dephaseCentralTwoReg P ρ₂)).M).mat =
        (∑ s, w s • (σ_bar_blk s).M).mat
      simp only [HermitianMat.mat_finset_sum, HermitianMat.mat_smul]
      have hterm : ∀ y : Fin ι,
          (mstateConj (U y) (hU y) (dephaseCentralTwoReg P ρ₂)).M.mat =
            ∑ s, w s • (mstateConj (U y) (hU y) (ρ_blk s)).M.mat := fun y => by
        change U y * (dephaseCentralTwoReg P ρ₂).M.mat * (U y)ᴴ = _
        have hmat := congrArg HermitianMat.mat hρ_dep_decomp
        rw [hmat, HermitianMat.mat_finset_sum, Matrix.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [HermitianMat.mat_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
      simp_rw [hterm, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      change (∑ y : Fin ι, (p y : ℝ) • (w s • (mstateConj (U y) (hU y) (ρ_blk s)).M.mat)) =
        w s • (∑ y : Fin ι, (p y : ℝ) • (mstateConj (U y) (hU y) (ρ_blk s)).M).mat
      rw [HermitianMat.mat_finset_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ => by rw [HermitianMat.mat_smul, smul_comm]
    let S_act := Finset.univ.filter fun s : (Fin rK → ZMod 2) × (Fin rK → ZMod 2) => 0 < w s
    have hS_dep : Sᵥₙ (dephaseCentralTwoReg P ρ₂) =
        (∑ s ∈ S_act, Real.negMulLog (w s)) + ∑ s ∈ S_act, w s * Sᵥₙ (ρ_blk s) := by
      have hsub : (dephaseCentralTwoReg P ρ₂).M = ∑ s : S_act, w s.1 • (ρ_blk s.1).M := by
        rw [hρ_dep_decomp, Finset.sum_coe_sort S_act (fun s => w s • (ρ_blk s).M)]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_
        simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        rw [le_antisymm (not_lt.mp hs) (hw_nn s), zero_smul]
      have horth : ∀ s t : S_act, s ≠ t → (ρ_blk s.1).m * (ρ_blk t.1).m = 0 := by
        intro ⟨s, hs⟩ ⟨t, ht⟩ hst
        rw [← hsupp_blk s (Finset.mem_filter.mp hs).2, ← hsupp_blk t (Finset.mem_filter.mp ht).2]
        calc (Psec2 s * (ρ_blk s).m * Psec2 s) * (Psec2 t * (ρ_blk t).m * Psec2 t)
            = Psec2 s * (ρ_blk s).m * (Psec2 s * Psec2 t) * (ρ_blk t).m * Psec2 t := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hPsec2_orth s t (fun h => hst (Subtype.ext h)), Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
      have h := Sᵥₙ_block_sum (dephaseCentralTwoReg P ρ₂) (fun s : S_act => w s.1) (fun s => hw_nn s.1)
        (fun s : S_act => ρ_blk s.1) hsub horth
      rw [Finset.sum_coe_sort S_act (fun s => Real.negMulLog (w s)),
        Finset.sum_coe_sort S_act (fun s => w s * Sᵥₙ (ρ_blk s))] at h
      exact h
    have hS_mix : Sᵥₙ (mstateMix p (fun y => mstateConj (U y) (hU y) (dephaseCentralTwoReg P ρ₂))) =
        (∑ s ∈ S_act, Real.negMulLog (w s)) + ∑ s ∈ S_act, w s * Sᵥₙ (σ_bar_blk s) := by
      have hsub : (mstateMix p (fun y => mstateConj (U y) (hU y) (dephaseCentralTwoReg P ρ₂))).M =
          ∑ s : S_act, w s.1 • (σ_bar_blk s.1).M := by
        rw [hσ_decomp, Finset.sum_coe_sort S_act (fun s => w s • (σ_bar_blk s).M)]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_
        simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        rw [le_antisymm (not_lt.mp hs) (hw_nn s), zero_smul]
      have hsupp_σ : ∀ s, 0 < w s → Psec2 s * (σ_bar_blk s).m * Psec2 s = (σ_bar_blk s).m := by
        intro s hs
        change Psec2 s * (∑ y : Fin ι, (p y : ℝ) • (mstateConj (U y) (hU y) (ρ_blk s)).M).mat * Psec2 s =
          (∑ y : Fin ι, (p y : ℝ) • (mstateConj (U y) (hU y) (ρ_blk s)).M).mat
        rw [HermitianMat.mat_finset_sum, Matrix.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [HermitianMat.mat_smul, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        change Psec2 s * (U y * (ρ_blk s).m * (U y)ᴴ) * Psec2 s = U y * (ρ_blk s).m * (U y)ᴴ
        have hcU := hcomm_2 s (U y) (hU_alg y)
        have hcU' : (U y)ᴴ * Psec2 s = Psec2 s * (U y)ᴴ := by
          have h := congrArg Matrix.conjTranspose hcU
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPsec2_H s] at h
          exact h.symm
        calc Psec2 s * (U y * (ρ_blk s).m * (U y)ᴴ) * Psec2 s
            = (Psec2 s * U y) * (ρ_blk s).m * ((U y)ᴴ * Psec2 s) := by simp only [Matrix.mul_assoc]
          _ = (U y * Psec2 s) * (ρ_blk s).m * (Psec2 s * (U y)ᴴ) := by rw [← hcU, hcU']
          _ = U y * (Psec2 s * (ρ_blk s).m * Psec2 s) * (U y)ᴴ := by simp only [Matrix.mul_assoc]
          _ = U y * (ρ_blk s).m * (U y)ᴴ := by rw [hsupp_blk s hs]
      have horth : ∀ s t : S_act, s ≠ t → (σ_bar_blk s.1).m * (σ_bar_blk t.1).m = 0 := by
        intro ⟨s, hs⟩ ⟨t, ht⟩ hst
        rw [← hsupp_σ s (Finset.mem_filter.mp hs).2, ← hsupp_σ t (Finset.mem_filter.mp ht).2]
        calc (Psec2 s * (σ_bar_blk s).m * Psec2 s) * (Psec2 t * (σ_bar_blk t).m * Psec2 t)
            = Psec2 s * (σ_bar_blk s).m * (Psec2 s * Psec2 t) * (σ_bar_blk t).m * Psec2 t := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hPsec2_orth s t (fun h => hst (Subtype.ext h)), Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
      have h := Sᵥₙ_block_sum (mstateMix p (fun y => mstateConj (U y) (hU y) (dephaseCentralTwoReg P ρ₂)))
        (fun s : S_act => w s.1) (fun s => hw_nn s.1) (fun s : S_act => σ_bar_blk s.1) hsub horth
      rw [Finset.sum_coe_sort S_act (fun s => Real.negMulLog (w s)),
        Finset.sum_coe_sort S_act (fun s => w s * Sᵥₙ (σ_bar_blk s))] at h
      exact h
    unfold holevoInfo
    have havg_S : ∑ y : Fin ι, (p y : ℝ) * Sᵥₙ (mstateConj (U y) (hU y) (dephaseCentralTwoReg P ρ₂)) =
        Sᵥₙ (dephaseCentralTwoReg P ρ₂) := by
      simp_rw [Sᵥₙ_mstateConj, ← Finset.sum_mul, p.normalized, one_mul]
    rw [havg_S, hS_mix, hS_dep]
    have hdiff : ((∑ s ∈ S_act, Real.negMulLog (w s)) + ∑ s ∈ S_act, w s * Sᵥₙ (σ_bar_blk s)) -
        ((∑ s ∈ S_act, Real.negMulLog (w s)) + ∑ s ∈ S_act, w s * Sᵥₙ (ρ_blk s)) =
        ∑ s ∈ S_act, w s * (Sᵥₙ (σ_bar_blk s) - Sᵥₙ (ρ_blk s)) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hdiff]
    have hlog4d : Real.log ((2 ^ (4 * d) : ℕ) : ℝ) = 4 * (d : ℝ) * Real.log 2 := by
      push_cast; rw [Real.log_pow]; push_cast; ring
    have hw_act_sum : ∑ s ∈ S_act, w s = 1 := by
      rw [← hw_sum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_
      simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact le_antisymm (not_lt.mp hs) (hw_nn s)
    calc ∑ s ∈ S_act, w s * (Sᵥₙ (σ_bar_blk s) - Sᵥₙ (ρ_blk s))
        ≤ ∑ s ∈ S_act, w s * (4 * (d : ℝ) * Real.log 2) := by
          refine Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (hw_nn s)
          have hsec := sector_unitary_mixture_entropy_le (ρ_blk s) (Psec2 s) (hPsec2_H s) (hPsec2_sq s)
            (hsupp_blk s (Finset.mem_filter.mp hs).2) p U hU
            (Nat.one_le_pow (4 * d) 2 (by norm_num)) (hspan_sector2 s)
          rwa [hlog4d] at hsec
      _ = (∑ s ∈ S_act, w s) * (4 * (d : ℝ) * Real.log 2) := (Finset.sum_mul ..).symm
      _ = 4 * (d : ℝ) * Real.log 2 := by rw [hw_act_sum, one_mul]

/-! ## 3. Cold-Start Zero-Field Step & 4-Quarter Retry Tree (`sec_pauli_core.tex:157–230`, `app_full_pair.tex:52–55`) -/

/-- Pauli conjugation of a single Pauli string `P` by `Q` gives `(-1)^{symp(Q, P)} P`. -/
lemma pauliMat_conj_pauliMat {n : ℕ} (Q P : PauliString n) :
    pauliMat Q * pauliMat P * pauliMat Q =
      ((-1 : ℂ) ^ (pauliSymplectic Q P).val) • pauliMat P := by
  rw [pauliMat_comm_or_anticomm Q P, Matrix.smul_mul, Matrix.mul_assoc, pauliMat_sq_one, Matrix.mul_one]

/-- Trace orthogonality of distinct `n`-qubit Pauli strings: `Tr(P * Q) = 2^n` if `P = Q`, else `0`. -/
lemma pauliMat_trace_mul {n : ℕ} (P Q : PauliString n) :
    (pauliMat P * pauliMat Q).trace = if P = Q then ((2 ^ n : ℕ) : ℂ) else 0 := by
  by_cases hPQ : P = Q
  · subst hPQ
    rw [ite_eq_left rfl, pauliMat_sq_one, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  · rw [ite_eq_right hPQ, pauliMat_mul_eq, Matrix.trace_smul]
    have hne_id : pauliMul P Q ≠ pauliId n := by
      intro hid; apply hPQ; funext k
      have hk := congrFun hid k
      dsimp [pauliMul, pauliId] at hk
      cases h1 : P k <;> cases h2 : Q k <;> simp [h1, h2, pauli1Mul] at hk ⊢
    have htr0 : (pauliMat (pauliMul P Q)).trace = 0 := by
      rw [pauliMat_trace]; exact ite_eq_right (show pauliMul P Q ≠ fun _ => Pauli1.I from hne_id)
    rw [htr0, smul_zero]

/-- Any two distinct `n`-qubit Pauli strings `P ≠ R` are separated by some Pauli string `Q`
    satisfying `symp(Q, P) ≠ symp(Q, R)`. -/
lemma exists_pauli_separating {n : ℕ} {P R : PauliString n} (hPR : P ≠ R) :
    ∃ Q : PauliString n, pauliSymplectic Q P ≠ pauliSymplectic Q R := by
  have hex : ∃ k : Fin n, P k ≠ R k := by
    by_contra hall; push Not at hall; exact hPR (funext hall)
  obtain ⟨k, hk⟩ := hex
  have h1 : ∃ q : Pauli1, pauli1Symplectic q (P k) ≠ pauli1Symplectic q (R k) := by
    cases h1' : P k <;> cases h2' : R k <;> simp [h1', h2'] at hk
    · exact ⟨.Z, by decide⟩
    · exact ⟨.X, by decide⟩
    · exact ⟨.X, by decide⟩
    · exact ⟨.Z, by decide⟩
    · exact ⟨.X, by decide⟩
    · exact ⟨.Z, by decide⟩
    · exact ⟨.X, by decide⟩
    · exact ⟨.X, by decide⟩
    · exact ⟨.Z, by decide⟩
    · exact ⟨.X, by decide⟩
    · exact ⟨.Z, by decide⟩
    · exact ⟨.Z, by decide⟩
  obtain ⟨q, hq⟩ := h1
  refine ⟨fun j => if j = k then q else .I, ?_⟩
  have heval : ∀ S : PauliString n,
      pauliSymplectic (fun j => if j = k then q else .I) S = pauli1Symplectic q (S k) := fun S => by
    unfold pauliSymplectic
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]; cases S j <;> decide
    · simp
  rw [heval P, heval R]
  exact hq

/-- Pauli basis expansion of any `n`-qubit matrix:
    `X = 2^{-n} ∑_R Tr(P_R * X) • P_R`. -/
lemma pauliMat_basis_expansion {n : ℕ} (X : Matrix (QubitVec n) (QubitVec n) ℂ) :
    X = (((2 ^ n : ℕ) : ℂ)⁻¹) • ∑ R : PauliString n, (pauliMat R * X).trace • pauliMat R := by
  -- Show both sides have equal inner product `Tr(P_S * ·)` for all Pauli strings `S`,
  -- and use the 1-qubit Pauli completeness relation `∑_p (pauli1Mat p)_{a,b} (pauli1Mat p)_{c,d} = 2 δ_{a,d} δ_{b,c}`
  have h1_comp : ∀ a b c d : Qubit,
      ∑ p : Pauli1, pauli1Mat p a b * pauli1Mat p c d =
        if a = d ∧ b = c then (2 : ℂ) else 0 := by
    intro a b c d
    have huniv : (Finset.univ : Finset Pauli1) = {.I, .X, .Y, .Z} := by decide
    rw [huniv]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z] <;> ring
  have hn_comp : ∀ x y z w : QubitVec n,
      ∑ R : PauliString n, pauliMat R x y * pauliMat R z w =
        if x = w ∧ y = z then ((2 ^ n : ℕ) : ℂ) else 0 := by
    intro x y z w
    simp_rw [pauliMat_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (k : Fin n) (p : Pauli1) => pauli1Mat p (x k) (y k) * pauli1Mat p (z k) (w k))]
    simp_rw [h1_comp]
    by_cases h : x = w ∧ y = z
    · rcases h with ⟨rfl, rfl⟩
      simp
    · rw [ite_eq_right h]
      have hex : ∃ k : Fin n, ¬ (x k = w k ∧ y k = z k) := by
        by_contra hall; push Not at hall; apply h
        exact ⟨funext fun k => (hall k).1, funext fun k => (hall k).2⟩
      obtain ⟨k, hk⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ z : QubitVec n,
      (∑ R : PauliString n, ∑ w : QubitVec n, pauliMat R z w * X w z * pauliMat R x y) =
      ∑ w : QubitVec n, X w z * ∑ R : PauliString n, pauliMat R x y * pauliMat R z w := by
    intro z
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => by ring
  simp_rw [hinner, hn_comp]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · simp only [and_self, ↓reduceIte]
      have h2ne : (((2 ^ n : ℕ) : ℂ)) ≠ 0 := by positivity
      rw [mul_comm (X x y), ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
    · intro w _ hwx; simp [Ne.symm hwx]
    · simp
  · intro z _ hzy
    refine Finset.sum_eq_zero fun w _ => by simp [Ne.symm hzy]
  · simp

open scoped Matrix.Norms.L2Operator in
/-- **Cold-start zero-field Pauli step (`sec_pauli_core.tex:168–178` via `lem_start_pulse`):**
    For `m₀` positions labeled by `P : Fin m₀ → PauliString n` with `A_j = (1/2) P_j`,
    independent fair signs `g : Fin m₀ → Qubit`, and generator `G(g) = ∑_j (±1) A_j`:
    1. `E_g[G(g)^2] = (m₀ / 4) I`.
    2. For every slot strength `lam : ℝ`, the averaged zero-field Heisenberg channel
       `Φ_lam(X) = 2^{-m₀} ∑_g heis (lam • G g) 1 X` is **Pauli diagonal**: for every
       Pauli string `Q`, `Φ_lam(P_Q) = α(Q, lam) • P_Q` with real eigenvalue `|α(Q, lam)| ≤ 1`
       and `|α(Q, lam) - 1| ≤ (1 / 2) * m₀ * lam^2` (hence `≤ 2 m₀ t₀^2 / L` when `|lam| ≤ 2 t₀ / √L`).
    3. Over `L` sequential zero-field slots with `m₀ * t₀^2 ≤ c₁^2` and `c₁ ≤ 1 / 4`,
       the cumulative Pauli damping `α_tot = ∏_{s < L} α_s` satisfies `|α_tot - 1| ≤ 2 c₁^2 < 1 / 3`,
       hence `|α_tot * b_i - b_i| ≤ 2 c₁^2 |b_i| < |b_i| / 3`, so every zero-charge position passes! -/
theorem cold_start_pauli_zero_field {n m₀ : ℕ}
    (P : Fin m₀ → PauliString n) :
    let p_g : (Fin m₀ → Qubit) → ℝ := fun _ => ((2 ^ m₀ : ℝ)⁻¹)
    let G : (Fin m₀ → Qubit) → HermitianMat (QubitVec n) ℂ := fun g =>
      ∑ j : Fin m₀, (if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • pauliHerm (P j)
    let Φ : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ → Matrix (QubitVec n) (QubitVec n) ℂ :=
      fun lam X => ∑ g : Fin m₀ → Qubit, (p_g g : ℂ) • heis (lam • G g) 1 X
    -- (1) Second moment `E[G^2] = (m₀ / 4) I`
    (∑ g : Fin m₀ → Qubit, (p_g g : ℂ) • (G g ^ 2).mat = (((m₀ : ℝ) / 4 : ℝ) : ℂ) • 1) ∧
    -- (2) Pauli-diagonal averaged channel & `lem_start_pulse` eigenvalue bound
    (∀ (Q : PauliString n) (lam : ℝ),
      ∃ α : ℝ,
        Φ lam (pauliMat Q) = (α : ℂ) • pauliMat Q ∧
        |α| ≤ 1 ∧
        |α - 1| ≤ (1 / 2 : ℝ) * (m₀ : ℝ) * lam ^ 2) ∧
    -- (3) Multi-slot product bound `|m̄_i - b_i| ≤ 2 c₁^2 |b_i| < |b_i| / 3` and zero-charge pass
    (∀ (L : ℕ), 1 ≤ L → ∀ (lams : Fin L → ℝ) (t₀ c₁ : ℝ),
      0 ≤ t₀ → 0 < c₁ → c₁ ≤ 1 / 4 →
      (∀ s : Fin L, |lams s| ≤ 2 * t₀ / Real.sqrt (L : ℝ)) →
      (m₀ : ℝ) * t₀ ^ 2 ≤ c₁ ^ 2 →
      ∀ (Q : PauliString n) (αs : Fin L → ℝ),
      (∀ s : Fin L, Φ (lams s) (pauliMat Q) = (αs s : ℂ) • pauliMat Q) →
      ∀ (b : ℝ),
      |(∏ s : Fin L, αs s) * b - b| ≤ 2 * c₁ ^ 2 * |b| ∧
      (b ≠ 0 → |(∏ s : Fin L, αs s) * b - b| < |b| / 3)) := by
  intro p_g G Φ
  have hp_nn : ∀ g, 0 ≤ p_g g := fun _ => by dsimp [p_g]; positivity
  have hcard_g : Fintype.card (Fin m₀ → Qubit) = 2 ^ m₀ := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hp_sum : ∑ g : Fin m₀ → Qubit, p_g g = 1 := by
    dsimp [p_g]
    rw [Finset.sum_const, Finset.card_univ, hcard_g, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  -- (1) Exact second moment `E[G^2] = (m₀ / 4) I`
  have hEG2 : ∑ g : Fin m₀ → Qubit, (p_g g : ℂ) • (G g ^ 2).mat = (((m₀ : ℝ) / 4 : ℝ) : ℂ) • 1 := by
    have hGsq : ∀ g : Fin m₀ → Qubit, (G g ^ 2).mat =
        ∑ j : Fin m₀, ∑ k : Fin m₀,
          ((((if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
             (if g k = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) •
            (pauliMat (P j) * pauliMat (P k))) := by
      intro g
      rw [HermitianMat.mat_pow, sq]
      dsimp [G]
      rw [HermitianMat.mat_finset_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [HermitianMat.mat_smul, HermitianMat.mat_smul, pauliHerm_mat, pauliHerm_mat]
      ext a b
      simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul,
        Complex.ofReal_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hGsq, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin m₀,
        (∑ g : Fin m₀ → Qubit, ∑ k : Fin m₀,
          ((p_g g : ℂ) * (((if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
            (if g k = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ)) •
            (pauliMat (P j) * pauliMat (P k))) =
        ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
      intro j
      rw [Finset.sum_comm, Finset.sum_eq_single j]
      · rw [pauliMat_sq_one, ← Finset.sum_smul]
        congr 1
        have hsq : ∀ g : Fin m₀ → Qubit,
            (if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
              (if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) = 1 / 4 := fun g => by
          split_ifs <;> norm_num
        simp_rw [hsq, ← Finset.sum_mul]
        have hsum_c : ∑ g : Fin m₀ → Qubit, (p_g g : ℂ) = 1 := by exact_mod_cast hp_sum
        rw [hsum_c, one_mul]
      · intro k _ hkj
        rw [← Finset.sum_smul]
        -- Involution flipping coordinate `k` negates the sum
        let flip_k : Equiv.Perm (Fin m₀ → Qubit) :=
          { toFun := fun g => Function.update g k (1 - g k)
            invFun := fun g => Function.update g k (1 - g k)
            left_inv := fun g => by
              funext a; by_cases ha : a = k
              · subst ha; simp only [Function.update_self]; generalize g a = b; fin_cases b <;> rfl
              · simp [Function.update_of_ne ha]
            right_inv := fun g => by
              funext a; by_cases ha : a = k
              · subst ha; simp only [Function.update_self]; generalize g a = b; fin_cases b <;> rfl
              · simp [Function.update_of_ne ha] }
        have hneg : ∀ g : Fin m₀ → Qubit,
            (p_g (flip_k g) : ℂ) * (((if flip_k g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
              (if flip_k g k = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) =
            -((p_g g : ℂ) * (((if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
              (if g k = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ)) := by
          intro g
          have hj_eq : flip_k g j = g j := Function.update_of_ne (Ne.symm hkj) _ _
          have hk_eq : flip_k g k = 1 - g k := Function.update_self k _ g
          rw [hj_eq, hk_eq]
          have hfk : (if (1 : Qubit) - g k = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
              -(if g k = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
            generalize g k = b; fin_cases b <;> norm_num
          rw [hfk]; dsimp [p_g]; push_cast; ring
        have hsum_eq : ∑ g : Fin m₀ → Qubit,
            (p_g g : ℂ) * (((if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
              (if g k = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) =
            -(∑ g : Fin m₀ → Qubit,
              (p_g g : ℂ) * (((if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
                (if g k = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ)) := by
          conv_lhs => rw [← Equiv.sum_comp flip_k]
          simp_rw [hneg, Finset.sum_neg_distrib]
        have h0 : ∑ g : Fin m₀ → Qubit,
            (p_g g : ℂ) * (((if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
              (if g k = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) = 0 := by
          have h2 : (2 : ℂ) * (∑ g : Fin m₀ → Qubit,
              (p_g g : ℂ) * (((if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
                (if g k = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ)) = 0 := by
            rw [two_mul]; nth_rw 2 [hsum_eq]; exact add_neg_cancel _
          exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
        rw [h0, zero_smul]
      · simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul]
    congr 1; push_cast; ring
  -- Helper: `‖pauliMat Q‖ = 1`
  have hpauli_norm : ∀ Q : PauliString n, ‖pauliMat Q‖ = 1 := by
    intro Q
    have h1 : ‖pauliMat Q‖ ≤ 1 := unitary_l2_opNorm_le_one (pauliMat_unitary Q)
    have hsq : ‖pauliMat Q‖ * ‖pauliMat Q‖ = ‖(pauliMat Q)ᴴ * pauliMat Q‖ :=
      (Matrix.l2_opNorm_conjTranspose_mul_self _).symm
    rw [show (pauliMat Q)ᴴ = pauliMat Q from pauliMat_hermitian Q, pauliMat_sq_one] at hsq
    have h1n : ‖(1 : Matrix (QubitVec n) (QubitVec n) ℂ)‖ = 1 := by
      rw [show (1 : Matrix (QubitVec n) (QubitVec n) ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) from
        Matrix.diagonal_one.symm, Matrix.l2_opNorm_diagonal, Pi.norm_def]
      simp [Finset.sup_const Finset.univ_nonempty]
    rw [h1n] at hsq
    nlinarith [norm_nonneg (pauliMat Q)]
  -- (2) Pauli-diagonal channel + `lem_start_pulse`
  have hdiag : ∀ (Q : PauliString n) (lam : ℝ),
      ∃ α : ℝ, Φ lam (pauliMat Q) = (α : ℂ) • pauliMat Q ∧
        |α| ≤ 1 ∧ |α - 1| ≤ (1 / 2 : ℝ) * (m₀ : ℝ) * lam ^ 2 := by
    intro Q lam
    -- Show `Φ lam` commutes with conjugation by any Pauli string `S`
    have hcov : ∀ (S : PauliString n) (X : Matrix (QubitVec n) (QubitVec n) ℂ),
        pauliMat S * Φ lam X * pauliMat S = Φ lam (pauliMat S * X * pauliMat S) := by
      intro S X
      let flipS : Equiv.Perm (Fin m₀ → Qubit) :=
        { toFun := fun g j => if pauliSymplectic S (P j) = 0 then g j else 1 - g j
          invFun := fun g j => if pauliSymplectic S (P j) = 0 then g j else 1 - g j
          left_inv := fun g => funext fun j => by
            dsimp only
            split_ifs
            · rfl
            · generalize g j = b; fin_cases b <;> rfl
          right_inv := fun g => funext fun j => by
            dsimp only
            split_ifs
            · rfl
            · generalize g j = b; fin_cases b <;> rfl }
      have hconj_G : ∀ g : Fin m₀ → Qubit,
          pauliMat S * (lam • G g).mat * pauliMat S = (lam • G (flipS g)).mat := by
        intro g
        rw [HermitianMat.mat_smul, HermitianMat.mat_smul, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        dsimp [G]
        rw [HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum, Matrix.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [HermitianMat.mat_smul, HermitianMat.mat_smul, pauliHerm_mat,
          Matrix.mul_smul, Matrix.smul_mul, pauliMat_conj_pauliMat S (P j)]
        have hsymp : pauliSymplectic S (P j) = 0 ∨ pauliSymplectic S (P j) = 1 := by
          generalize pauliSymplectic S (P j) = z; revert z; decide
        rcases hsymp with h0 | h1
        · simp [flipS, h0]
        · have hfg : flipS g j = 1 - g j := by
            dsimp [flipS]; rw [h1, ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)]
          have hflip : (if (1 : Qubit) - g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
              -(if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
            generalize g j = b; fin_cases b <;> norm_num
          simp only [hfg, h1, ZMod.val_one, pow_one, hflip]
          ext a b; simp only [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_neg]; ring
      have hconj_heis : ∀ g : Fin m₀ → Qubit,
          pauliMat S * heis (lam • G g) 1 X * pauliMat S =
            heis (lam • G (flipS g)) 1 (pauliMat S * X * pauliMat S) := by
        intro g
        have hS_H : (pauliMat S)ᴴ = pauliMat S := pauliMat_hermitian S
        have hS_sq : pauliMat S * pauliMat S = 1 := pauliMat_sq_one S
        have hG_eq : lam • G (flipS g) = ⟨pauliMat S * (lam • G g).mat * (pauliMat S)ᴴ, by
          rw [hS_H, hconj_G g]; exact (lam • G (flipS g)).H⟩ := by
          apply Subtype.ext; change (lam • G (flipS g)).mat = pauliMat S * (lam • G g).mat * (pauliMat S)ᴴ
          rw [hS_H, hconj_G g]
        have hU : unitaryEvol (lam • G (flipS g)) 1 = pauliMat S * unitaryEvol (lam • G g) 1 * pauliMat S := by
          rw [hG_eq, unitaryEvol_conj_unitary (lam • G g) (pauliMat S) (pauliMat_unitary S) 1, hS_H]
        unfold heis
        rw [hU, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS_H]
        calc pauliMat S * ((unitaryEvol (lam • G g) 1)ᴴ * X * unitaryEvol (lam • G g) 1) * pauliMat S
            = (pauliMat S * (unitaryEvol (lam • G g) 1)ᴴ * (pauliMat S * pauliMat S)) * X *
                ((pauliMat S * pauliMat S) * unitaryEvol (lam • G g) 1 * pauliMat S) := by
                rw [hS_sq, Matrix.mul_one, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      dsimp [Φ]
      rw [Matrix.mul_sum, Finset.sum_mul]
      simp_rw [Matrix.mul_smul, Matrix.smul_mul, hconj_heis]
      exact Equiv.sum_comp flipS (fun g => (p_g g : ℂ) • heis (lam • G g) 1 (pauliMat S * X * pauliMat S))
    -- Expand `Φ lam (pauliMat Q)` in the Pauli basis: every `R ≠ Q` coefficient vanishes!
    have hcoeff_zero : ∀ R : PauliString n, R ≠ Q → (pauliMat R * Φ lam (pauliMat Q)).trace = 0 := by
      intro R hRQ
      obtain ⟨S, hS⟩ := exists_pauli_separating hRQ
      have h1 : (pauliMat R * Φ lam (pauliMat Q)).trace =
          ((pauliMat S * pauliMat R * pauliMat S) * (pauliMat S * Φ lam (pauliMat Q) * pauliMat S)).trace := by
        calc (pauliMat R * Φ lam (pauliMat Q)).trace
            = ((pauliMat S * pauliMat S) * pauliMat R * (pauliMat S * pauliMat S) * Φ lam (pauliMat Q)).trace := by
                rw [pauliMat_sq_one, Matrix.one_mul, Matrix.mul_one]
          _ = (pauliMat S * (pauliMat S * (pauliMat R * (pauliMat S * (pauliMat S * Φ lam (pauliMat Q)))))).trace := by
                simp only [Matrix.mul_assoc]
          _ = (pauliMat S * (pauliMat R * (pauliMat S * (pauliMat S * Φ lam (pauliMat Q)))) * pauliMat S).trace := by
                rw [Matrix.trace_mul_comm (pauliMat S)]
          _ = ((pauliMat S * pauliMat R * pauliMat S) * (pauliMat S * Φ lam (pauliMat Q) * pauliMat S)).trace := by
                simp only [Matrix.mul_assoc]
      rw [hcov S (pauliMat Q), pauliMat_conj_pauliMat S R, pauliMat_conj_pauliMat S Q] at h1
      have hPhi_smul : Φ lam (((-1 : ℂ) ^ (pauliSymplectic S Q).val) • pauliMat Q) =
          ((-1 : ℂ) ^ (pauliSymplectic S Q).val) • Φ lam (pauliMat Q) := by
        dsimp [Φ, heis]; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun g _ => by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]
      rw [hPhi_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul] at h1
      have hsign_neg : (-1 : ℂ) ^ (pauliSymplectic S R).val * (-1 : ℂ) ^ (pauliSymplectic S Q).val = -1 := by
        generalize pauliSymplectic S R = a at hS
        generalize pauliSymplectic S Q = b at hS
        have hcases : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by revert a b hS; decide
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ZMod.val_one]
      rw [hsign_neg] at h1
      have h2 : (2 : ℂ) * (pauliMat R * Φ lam (pauliMat Q)).trace = 0 := by
        rw [two_mul]; nth_rw 2 [h1]; ring
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    -- Extract the single surviving coefficient `α` and prove it is real
    let cQ : ℂ := (((2 ^ n : ℕ) : ℂ)⁻¹) * (pauliMat Q * Φ lam (pauliMat Q)).trace
    have hΦ_eq_cQ : Φ lam (pauliMat Q) = cQ • pauliMat Q := by
      conv_lhs => rw [pauliMat_basis_expansion (Φ lam (pauliMat Q))]
      rw [Finset.sum_eq_single Q]
      · rw [smul_smul]
      · intro R _ hRQ; rw [hcoeff_zero R hRQ, zero_smul]
      · simp
    have hΦ_herm : (Φ lam (pauliMat Q)).IsHermitian := by
      show (∑ g : Fin m₀ → Qubit, (p_g g : ℂ) • heis (lam • G g) 1 (pauliMat Q))ᴴ = _
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
      congr 1
      unfold heis
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        pauliMat_hermitian Q, Matrix.mul_assoc]
    have hcQ_real : cQ.im = 0 := by
      have hH := hΦ_herm
      rw [hΦ_eq_cQ] at hH
      change (cQ • pauliMat Q)ᴴ = cQ • pauliMat Q at hH
      have h1 : (cQ • pauliMat Q)ᴴ = star cQ • pauliMat Q := by
        rw [Matrix.conjTranspose_smul, pauliMat_hermitian Q]
      rw [h1] at hH
      have hmul : (star cQ • pauliMat Q) * pauliMat Q = (cQ • pauliMat Q) * pauliMat Q :=
        congrArg (· * pauliMat Q) hH
      rw [Matrix.smul_mul, Matrix.smul_mul, pauliMat_sq_one] at hmul
      have h00 := congrFun (congrFun hmul (fun _ => 0)) (fun _ => 0)
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
      have him := congrArg Complex.im h00
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    let α : ℝ := cQ.re
    have hcQ_eq : cQ = (α : ℂ) := Complex.ext rfl (by simp [hcQ_real])
    have hΦ_α : Φ lam (pauliMat Q) = (α : ℂ) • pauliMat Q := by rwa [hcQ_eq] at hΦ_eq_cQ
    -- `|α| = ‖Φ lam (pauliMat Q)‖ ≤ 1`
    have hα_le1 : |α| ≤ 1 := by
      have hn : ‖Φ lam (pauliMat Q)‖ = |α| := by
        rw [hΦ_α, norm_smul, hpauli_norm Q, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [← hn]
      dsimp [Φ]
      calc ‖∑ g : Fin m₀ → Qubit, (p_g g : ℂ) • heis (lam • G g) 1 (pauliMat Q)‖
          ≤ ∑ g : Fin m₀ → Qubit, ‖(p_g g : ℂ) • heis (lam • G g) 1 (pauliMat Q)‖ := norm_sum_le _ _
        _ ≤ ∑ g : Fin m₀ → Qubit, p_g g := by
            refine Finset.sum_le_sum fun g _ => ?_
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hp_nn g)]
            have hheis_le : ‖heis (lam • G g) 1 (pauliMat Q)‖ ≤ 1 := by
              unfold heis
              have hU1 := unitaryEvol_norm_le_one (lam • G g) 1
              have hU2 : ‖(unitaryEvol (lam • G g) 1)ᴴ‖ ≤ 1 := by
                rw [unitaryEvol_conjTranspose]; exact unitaryEvol_norm_le_one (lam • G g) (-1)
              calc ‖(unitaryEvol (lam • G g) 1)ᴴ * pauliMat Q * unitaryEvol (lam • G g) 1‖
                  ≤ ‖(unitaryEvol (lam • G g) 1)ᴴ * pauliMat Q‖ * ‖unitaryEvol (lam • G g) 1‖ :=
                    Matrix.l2_opNorm_mul _ _
                _ ≤ (‖(unitaryEvol (lam • G g) 1)ᴴ‖ * ‖pauliMat Q‖) * ‖unitaryEvol (lam • G g) 1‖ :=
                    mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
                _ ≤ (1 * 1) * 1 := by
                    rw [hpauli_norm Q]; nlinarith [norm_nonneg (unitaryEvol (lam • G g) 1),
                      norm_nonneg (unitaryEvol (lam • G g) 1)ᴴ]
                _ = 1 := by norm_num
            nlinarith [hp_nn g]
        _ = 1 := hp_sum
    -- `|α - 1| ≤ (1 / 2) * m₀ * lam^2` from `lem_start_pulse`
    have hα_err : |α - 1| ≤ (1 / 2 : ℝ) * (m₀ : ℝ) * lam ^ 2 := by
      let flipAll : Equiv.Perm (Fin m₀ → Qubit) :=
        { toFun := fun g j => 1 - g j
          invFun := fun g j => 1 - g j
          left_inv := fun g => funext fun j => by dsimp only; generalize g j = b; fin_cases b <;> rfl
          right_inv := fun g => funext fun j => by dsimp only; generalize g j = b; fin_cases b <;> rfl }
      have hsym : ∃ σ : Equiv.Perm (Fin m₀ → Qubit), (∀ g, p_g (σ g) = p_g g) ∧ (∀ g, G (σ g) = -G g) := by
        refine ⟨flipAll, fun _ => rfl, fun g => ?_⟩
        apply Subtype.ext
        change (G (flipAll g)).mat = (-G g).mat
        dsimp [G, flipAll]
        rw [HermitianMat.mat_neg, HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hfl : (if (1 : Qubit) - g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
            -(if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
          generalize g j = b; fin_cases b <;> norm_num
        rw [hfl, HermitianMat.mat_smul, HermitianMat.mat_smul, neg_smul]
      have hsp := lem_start_pulse p_g G hp_nn hp_sum hsym 0 (pauliHerm Q) lam zero_le_one le_rfl
      simp only [smul_zero, add_zero, HermitianMat.mat_zero, norm_zero, pauliHerm_mat,
        hpauli_norm Q, mul_one] at hsp
      have hnorm_G2 : ‖∑ g : Fin m₀ → Qubit, (p_g g : ℂ) • (G g ^ 2).mat‖ = (m₀ : ℝ) / 4 := by
        rw [hEG2, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have h1n : ‖(1 : Matrix (QubitVec n) (QubitVec n) ℂ)‖ = 1 := by
          rw [show (1 : Matrix (QubitVec n) (QubitVec n) ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) from
            Matrix.diagonal_one.symm, Matrix.l2_opNorm_diagonal, Pi.norm_def]
          simp [Finset.sup_const Finset.univ_nonempty]
        rw [h1n, mul_one]
      rw [hnorm_G2] at hsp
      have hnorm_lhs : ‖Φ lam (pauliMat Q) - pauliMat Q‖ = |α - 1| := by
        rw [hΦ_α, show (α : ℂ) • pauliMat Q - pauliMat Q = ((α - 1 : ℝ) : ℂ) • pauliMat Q by
          ext a b; simp; ring, norm_smul, hpauli_norm Q, mul_one, Complex.norm_real, Real.norm_eq_abs]
      change ‖Φ lam (pauliMat Q) - pauliMat Q‖ ≤ 2 * lam ^ 2 * ((m₀ : ℝ) / 4) at hsp
      rw [hnorm_lhs] at hsp
      linarith
    exact ⟨α, hΦ_α, hα_le1, hα_err⟩
  -- (3) Multi-slot product bound
  refine ⟨hEG2, hdiag, ?_⟩
  intro L hL lams t₀ c₁ ht₀ hc₁_pos hc₁_le hlam_bd hm0_t0 Q αs hα_eq b
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hα_props : ∀ s : Fin L, |αs s| ≤ 1 ∧ |αs s - 1| ≤ 2 * c₁ ^ 2 / (L : ℝ) := by
    intro s
    obtain ⟨α', hα', hle1, herr⟩ := hdiag Q (lams s)
    have heq : αs s = α' := by
      have hmat : ((αs s : ℂ) • pauliMat Q) * pauliMat Q = ((α' : ℂ) • pauliMat Q) * pauliMat Q := by
        rw [← hα_eq s, ← hα']
      rw [Matrix.smul_mul, Matrix.smul_mul, pauliMat_sq_one] at hmat
      have h00 := congrFun (congrFun hmat (fun _ => 0)) (fun _ => 0)
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
      exact_mod_cast h00
    rw [heq]
    refine ⟨hle1, ?_⟩
    have hlam2 : (lams s) ^ 2 ≤ 4 * t₀ ^ 2 / (L : ℝ) := by
      have h1 : (lams s) ^ 2 ≤ (2 * t₀ / Real.sqrt (L : ℝ)) ^ 2 := by
        rw [← sq_abs (lams s)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hlam_bd s) 2
      rw [div_pow, mul_pow, Real.sq_sqrt hL_pos.le] at h1
      linarith
    calc |α' - 1|
        ≤ (1 / 2 : ℝ) * (m₀ : ℝ) * (lams s) ^ 2 := herr
      _ ≤ (1 / 2 : ℝ) * (m₀ : ℝ) * (4 * t₀ ^ 2 / (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hlam2 (by positivity)
      _ = 2 * ((m₀ : ℝ) * t₀ ^ 2) / (L : ℝ) := by ring
      _ ≤ 2 * c₁ ^ 2 / (L : ℝ) := div_le_div_of_nonneg_right (by linarith) hL_pos.le
  -- Telescope product error: `|∏_{s ∈ S} α_s - 1| ≤ ∑_{s ∈ S} |α_s - 1|` when `|α_s| ≤ 1`
  have hprod_err : ∀ (S : Finset (Fin L)), |∏ s ∈ S, αs s - 1| ≤ ∑ s ∈ S, |αs s - 1| := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hsplit : αs a * (∏ s ∈ t, αs s) - 1 = αs a * ((∏ s ∈ t, αs s) - 1) + (αs a - 1) := by ring
      rw [hsplit]
      calc |αs a * ((∏ s ∈ t, αs s) - 1) + (αs a - 1)|
          ≤ |αs a * ((∏ s ∈ t, αs s) - 1)| + |αs a - 1| := abs_add_le _ _
        _ = |αs a| * |∏ s ∈ t, αs s - 1| + |αs a - 1| := by rw [abs_mul]
        _ ≤ 1 * |∏ s ∈ t, αs s - 1| + |αs a - 1| :=
            add_le_add (mul_le_mul_of_nonneg_right (hα_props a).1 (abs_nonneg _)) le_rfl
        _ ≤ |αs a - 1| + ∑ s ∈ t, |αs s - 1| := by linarith
  have htot_err : |∏ s : Fin L, αs s - 1| ≤ 2 * c₁ ^ 2 := by
    calc |∏ s : Fin L, αs s - 1|
        ≤ ∑ s : Fin L, |αs s - 1| := hprod_err Finset.univ
      _ ≤ ∑ _s : Fin L, (2 * c₁ ^ 2 / (L : ℝ)) := Finset.sum_le_sum fun s _ => (hα_props s).2
      _ = (L : ℝ) * (2 * c₁ ^ 2 / (L : ℝ)) := by simp [Finset.sum_const]
      _ = 2 * c₁ ^ 2 := mul_div_cancel₀ _ hL_pos.ne'
  have hbias : |(∏ s : Fin L, αs s) * b - b| ≤ 2 * c₁ ^ 2 * |b| := by
    rw [show (∏ s : Fin L, αs s) * b - b = (∏ s : Fin L, αs s - 1) * b by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right htot_err (abs_nonneg b)
  refine ⟨hbias, fun hb => ?_⟩
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  have hc2_lt : 2 * c₁ ^ 2 < 1 / 3 := by nlinarith
  nlinarith

/-- **Retry-schedule jump threshold (`sec_pauli_core.tex:159–166`):**
    If `H = ν^2` (`H ≥ 1`), `1 + d ≤ 2^H`, `t_0` is the largest power of `2` at most
    `c_1 min(a 2^{-H}, 1 / √m_0)` (so `c_1 min(a 2^{-H}, 1 / √m_0) < 2 t_0`), and the final
    transition strictly jumps beyond doubling (`2 * (2^H * t_0) ≤ c_1 * a`, which is automatic
    when `a, c_1, t_0` are powers of `2` and `2^H t_0 < c_1 a`), then `t_0 > c_1 / (2 √m_0)`
    and every `m ≥ τ = 2^{-H} m_0` satisfies
    `m * t_{H-1}^2 ≥ c_1^2 * 2^H / 16 ≥ c_1^2 * d / 16`. -/
theorem retry_schedule_jump_threshold {d H : ℕ} {m₀ m a c₁ t₀ : ℝ}
    (hH : 1 ≤ H) (h2H : (1 + (d : ℝ)) ≤ (2 : ℝ) ^ H)
    (hm₀ : 0 < m₀) (hc₁ : 0 < c₁)
    (ht₀_max : c₁ * min (a * (2 : ℝ) ^ (-(H : ℤ))) (1 / Real.sqrt m₀) < 2 * t₀)
    (hjump : 2 * ((2 : ℝ) ^ H * t₀) ≤ c₁ * a)
    (hm_ge : (2 : ℝ) ^ (-(H : ℤ)) * m₀ ≤ m) :
    c₁ / (2 * Real.sqrt m₀) < t₀ ∧
    c₁ ^ 2 * (2 : ℝ) ^ H / 16 ≤ m * ((2 : ℝ) ^ (H - 1) * t₀) ^ 2 ∧
    c₁ ^ 2 * (d : ℝ) / 16 ≤ m * ((2 : ℝ) ^ (H - 1) * t₀) ^ 2 := by
  have h2H_pos : (0 : ℝ) < (2 : ℝ) ^ H := by positivity
  have hsqrt_pos : 0 < Real.sqrt m₀ := Real.sqrt_pos.mpr hm₀
  have h2t0_le : 2 * t₀ ≤ c₁ * (a * (2 : ℝ) ^ (-(H : ℤ))) := by
    rw [_root_.zpow_neg, _root_.zpow_natCast, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ h2H_pos]
    linarith
  have hmin_eq : min (a * (2 : ℝ) ^ (-(H : ℤ))) (1 / Real.sqrt m₀) = 1 / Real.sqrt m₀ := by
    apply min_eq_right
    by_contra hlt; push Not at hlt
    have h1 : min (a * (2 : ℝ) ^ (-(H : ℤ))) (1 / Real.sqrt m₀) = a * (2 : ℝ) ^ (-(H : ℤ)) :=
      min_eq_left hlt.le
    rw [h1] at ht₀_max
    linarith
  rw [hmin_eq] at ht₀_max
  have ht0_gt : c₁ / (2 * Real.sqrt m₀) < t₀ := by
    have h1 : c₁ / Real.sqrt m₀ < 2 * t₀ := by
      rw [div_eq_mul_inv]; simpa [one_div] using ht₀_max
    rw [div_lt_iff₀ (by positivity)]
    have h2 : c₁ < 2 * t₀ * Real.sqrt m₀ := by
      have := (div_lt_iff₀ hsqrt_pos).mp h1; linarith
    linarith
  have ht0_pos : 0 < t₀ := lt_trans (by positivity) ht0_gt
  have hpow_H1 : ((2 : ℝ) ^ (H - 1)) ^ 2 = (2 : ℝ) ^ (2 * H) / 4 := by
    have hsplit : 2 * (H - 1) + 2 = 2 * H := by omega
    rw [← pow_mul, mul_comm (H - 1) 2]
    have h22 : (2 : ℝ) ^ (2 * H) = (2 : ℝ) ^ (2 * (H - 1)) * 4 := by
      rw [← hsplit, pow_add]; norm_num
    rw [h22]; ring
  have hmain : c₁ ^ 2 * (2 : ℝ) ^ H / 16 ≤ m * ((2 : ℝ) ^ (H - 1) * t₀) ^ 2 := by
    have ht0_sq : c₁ ^ 2 / (4 * m₀) ≤ t₀ ^ 2 := by
      have hsq : (c₁ / (2 * Real.sqrt m₀)) ^ 2 ≤ t₀ ^ 2 :=
        pow_le_pow_left₀ (by positivity) ht0_gt.le 2
      rw [div_pow, mul_pow, Real.sq_sqrt hm₀.le] at hsq
      linarith [show (2 : ℝ) ^ 2 * m₀ = 4 * m₀ by ring]
    have hprod_le : ((2 : ℝ) ^ (-(H : ℤ)) * m₀) * (((2 : ℝ) ^ (H - 1)) ^ 2 * (c₁ ^ 2 / (4 * m₀))) ≤
        m * ((2 : ℝ) ^ (H - 1) * t₀) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul hm_ge (mul_le_mul_of_nonneg_left ht0_sq (by positivity)) (by positivity)
        (le_trans (by positivity) hm_ge)
    have hsimp : ((2 : ℝ) ^ (-(H : ℤ)) * m₀) * (((2 : ℝ) ^ (H - 1)) ^ 2 * (c₁ ^ 2 / (4 * m₀))) =
        c₁ ^ 2 * (2 : ℝ) ^ H / 16 := by
      rw [hpow_H1, _root_.zpow_neg, _root_.zpow_natCast,
        show (2 : ℝ) ^ (2 * H) = (2 : ℝ) ^ H * (2 : ℝ) ^ H by rw [two_mul, pow_add]]
      calc (((2 : ℝ) ^ H)⁻¹ * m₀) * (((2 : ℝ) ^ H * (2 : ℝ) ^ H / 4) * (c₁ ^ 2 / (4 * m₀)))
          = (((2 : ℝ) ^ H)⁻¹ * (2 : ℝ) ^ H) * (m₀ * m₀⁻¹) * (c₁ ^ 2 * (2 : ℝ) ^ H / 16) := by
              rw [div_eq_mul_inv (c₁ ^ 2), mul_inv]; ring
        _ = c₁ ^ 2 * (2 : ℝ) ^ H / 16 := by
              rw [inv_mul_cancel₀ h2H_pos.ne', mul_inv_cancel₀ hm₀.ne', one_mul, one_mul]
    linarith
  have hd_le : c₁ ^ 2 * (d : ℝ) / 16 ≤ c₁ ^ 2 * (2 : ℝ) ^ H / 16 := by
    have h1 : (d : ℝ) ≤ (2 : ℝ) ^ H := by linarith
    have hnn : 0 ≤ c₁ ^ 2 / 16 := by positivity
    nlinarith
  exact ⟨ht0_gt, hmain, hd_le.trans hmain⟩

/-- Target miss coefficient `f_k = 4^{-k} / 8` in the 4-quarter retry tree (`sec_pauli_core.tex:197`). -/
def retryMissCoeff (k : ℕ) : ℝ := (4 : ℝ) ^ (-(k : ℤ)) / 8

lemma retryMissCoeff_one : retryMissCoeff 1 = 1 / 32 := by
  unfold retryMissCoeff; norm_num

lemma retryMissCoeff_double_sq (k : ℕ) :
    4 * (retryMissCoeff k) ^ 2 = retryMissCoeff (2 * k) / 2 := by
  unfold retryMissCoeff
  have hpow : ((4 : ℝ) ^ (-(k : ℤ))) ^ 2 = (4 : ℝ) ^ (-((2 * k : ℕ) : ℤ)) := by
    rw [← _root_.zpow_natCast _ 2, ← _root_.zpow_mul]
    congr 1; push_cast; ring
  rw [div_pow, hpow]; ring

lemma retryMissCoeff_le_one (k : ℕ) : retryMissCoeff k ≤ 1 := by
  unfold retryMissCoeff
  have h1 : (4 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
    rw [_root_.zpow_neg, _root_.zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
  linarith

/-- Numeric step `4 f_{k/2}^2 + 3 k^2 2^{-100 k} ≤ f_k` for all even `k = 2 * h ≥ 2`
    (`sec_pauli_core.tex:209`). -/
lemma retry_quarter_coeff_step {h : ℕ} (hh : 1 ≤ h) :
    let k : ℕ := 2 * h
    4 * (retryMissCoeff h) ^ 2 + 3 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (-(100 * (k : ℤ))) ≤
      retryMissCoeff k := by
  intro k
  have hk2 : 2 ≤ k := by dsimp [k]; omega
  rw [retryMissCoeff_double_sq h]
  -- Need `3 k^2 * 2^(-100 k) ≤ 4^(-k) / 16 = 2^(-2 k - 4)`, i.e., `48 * k^2 ≤ 2^(98 k)`
  have hpoly : ∀ n : ℕ, 2 ≤ n → (48 : ℝ) * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (98 * n) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < 2
      · have hm1 : m = 1 := by omega
        subst hm1
        have h1 : (48 : ℝ) * ((1 + 1 : ℕ) : ℝ) ^ 2 = 192 := by norm_num
        have h2 : (192 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
        have h3 : (2 : ℝ) ^ 8 ≤ (2 : ℝ) ^ (98 * (1 + 1)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      · push Not at hm
        have hprev := ih hm
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hsq : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by push_cast; nlinarith
        have hpow : (2 : ℝ) ^ (98 * (m + 1)) = (2 : ℝ) ^ (98 * m) * (2 : ℝ) ^ 98 := by
          rw [mul_add, mul_one, pow_add]
        have h298 : (4 : ℝ) ≤ (2 : ℝ) ^ 98 :=
          (show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) (by omega)
        rw [hpow]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (98 * m)]
  have h4eq : (4 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (-(2 * (k : ℤ))) := by
    rw [_root_.zpow_neg, _root_.zpow_neg, _root_.zpow_natCast,
      show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring,
      _root_.zpow_natCast,
      show (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) by rw [pow_mul (2 : ℝ) 2 k, show (2 : ℝ) ^ 2 = 4 by norm_num]]
  have hterm : 3 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (-(100 * (k : ℤ))) ≤ retryMissCoeff k / 2 := by
    unfold retryMissCoeff
    rw [h4eq]
    have hsplit : (2 : ℝ) ^ (-(100 * (k : ℤ))) = (2 : ℝ) ^ (-(2 * (k : ℤ))) * ((2 : ℝ) ^ (98 * k))⁻¹ := by
      rw [← _root_.zpow_natCast (2 : ℝ) (98 * k), ← _root_.zpow_neg, ← _root_.zpow_add₀ (by norm_num)]
      congr 1; push_cast; ring
    rw [hsplit]
    have hfrac : 3 * (k : ℝ) ^ 2 * ((2 : ℝ) ^ (98 * k))⁻¹ ≤ 1 / 16 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have hp := hpoly k hk2
      linarith
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * (k : ℤ))) := by positivity
    nlinarith
  linarith

/-- Numeric full-round miss fraction bound `f_ν + (1 + ν) 2^{-100 ν} + ν 2^{-ν^2} ≤ 2^{-2 ν}`
    for every `ν ≥ 4` (`sec_pauli_core.tex:211`). -/
lemma retry_round_miss_frac_le {ν : ℕ} (hν : 4 ≤ ν) :
    retryMissCoeff ν + ((1 : ℝ) + (ν : ℝ)) * (2 : ℝ) ^ (-(100 * (ν : ℤ))) +
      (ν : ℝ) * (2 : ℝ) ^ (-((ν ^ 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(2 * (ν : ℤ))) := by
  have hν4 : (4 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  -- (a) `f_ν = 4^(-ν) / 8 = (1/8) * 2^(-2 ν)`
  have hf : retryMissCoeff ν = (1 / 8 : ℝ) * (2 : ℝ) ^ (-(2 * (ν : ℤ))) := by
    unfold retryMissCoeff
    rw [_root_.zpow_neg, _root_.zpow_neg, _root_.zpow_natCast,
      show (2 * (ν : ℤ)) = ((2 * ν : ℕ) : ℤ) by push_cast; ring,
      _root_.zpow_natCast, show (4 : ℝ) ^ ν = (2 : ℝ) ^ (2 * ν) by rw [pow_mul]; norm_num]
    ring
  -- (b) `(1 + ν) * 2^(-100 ν) ≤ (1/8) * 2^(-2 ν)` since `8 * (1 + ν) ≤ 2^(98 ν)`
  have hch : ((1 : ℝ) + (ν : ℝ)) * (2 : ℝ) ^ (-(100 * (ν : ℤ))) ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ (-(2 * (ν : ℤ))) := by
    have hsplit : (2 : ℝ) ^ (-(100 * (ν : ℤ))) = (2 : ℝ) ^ (-(2 * (ν : ℤ))) * ((2 : ℝ) ^ (98 * ν))⁻¹ := by
      rw [← _root_.zpow_natCast (2 : ℝ) (98 * ν), ← _root_.zpow_neg, ← _root_.zpow_add₀ (by norm_num)]
      congr 1; push_cast; ring
    rw [hsplit]
    have hlin : ∀ n : ℕ, 1 ≤ n → 8 * (1 + (n : ℝ)) ≤ (2 : ℝ) ^ (98 * n) := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm; norm_num
        · have hprev := ih (by omega)
          have hpow : (2 : ℝ) ^ (98 * (m + 1)) = (2 : ℝ) ^ (98 * m) * (2 : ℝ) ^ 98 := by
            rw [mul_add, mul_one, pow_add]
          have h298 : (2 : ℝ) ≤ (2 : ℝ) ^ 98 := by norm_num
          rw [hpow]; push_cast; nlinarith
    have hfrac : (1 + (ν : ℝ)) * ((2 : ℝ) ^ (98 * ν))⁻¹ ≤ 1 / 8 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith [hlin ν (by omega)]
    have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * (ν : ℤ))) := by positivity
    nlinarith
  -- (c) `ν * 2^(-ν^2) ≤ (1/2) * 2^(-2 ν)` since `2 * ν ≤ 2^(ν^2 - 2 ν)` for `ν ≥ 4`
  have htau : (ν : ℝ) * (2 : ℝ) ^ (-((ν ^ 2 : ℕ) : ℤ)) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * (ν : ℤ))) := by
    have hle_exp : 2 * ν ≤ ν ^ 2 := by nlinarith
    have hsplit : (2 : ℝ) ^ (-((ν ^ 2 : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-(2 * (ν : ℤ))) * ((2 : ℝ) ^ (ν ^ 2 - 2 * ν))⁻¹ := by
      rw [← _root_.zpow_natCast (2 : ℝ) (ν ^ 2 - 2 * ν), ← _root_.zpow_neg, ← _root_.zpow_add₀ (by norm_num)]
      congr 1
      have hcast : ((ν ^ 2 - 2 * ν : ℕ) : ℤ) = (ν ^ 2 : ℤ) - 2 * (ν : ℤ) := by
        have := Nat.cast_sub (R := ℤ) hle_exp; push_cast at this ⊢; exact this
      rw [hcast]; push_cast; ring
    rw [hsplit]
    have hdom : (2 : ℝ) * (ν : ℝ) ≤ (2 : ℝ) ^ (ν ^ 2 - 2 * ν) := by
      have h1 : 2 * ν ≤ 2 ^ (2 * ν) := by
        have hlt : 2 * ν < 2 ^ (2 * ν) := Nat.lt_two_pow_self
        omega
      have h4ν : 4 * ν ≤ ν ^ 2 := by nlinarith
      have hexp : 2 * ν ≤ ν ^ 2 - 2 * ν := by omega
      have hnat : 2 * ν ≤ 2 ^ (ν ^ 2 - 2 * ν) := h1.trans (Nat.pow_le_pow_right (by norm_num) hexp)
      exact_mod_cast hnat
    have hfrac : (ν : ℝ) * ((2 : ℝ) ^ (ν ^ 2 - 2 * ν))⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * (ν : ℤ))) := by positivity
    nlinarith
  have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * (ν : ℤ))) := by positivity
  linarith

/-- Specification of a 4-quarter retry-tree execution with `ν = 2^R` (`R ≥ 2`),
    base single-transition attempt (`prop:one-transition`), and interior boundary comparisons
    (`sec_pauli_core.tex:180–222`). -/
structure TransitionAttemptSpec (R : ℕ) where
  /-- Entrant count `m₀` at the start of the round. -/
  m₀ : ℝ
  hm₀_nn : 0 ≤ m₀
  /-- Copy budget per leaf attempt `N` and per confidence-1 Bell comparison `V₁` (`2 V₁ ≤ N`). -/
  N : ℕ
  V₁ : ℕ
  h2V₁_le_N : 2 * V₁ ≤ N
  /-- Expected misses `miss r isFinal m D` of a scale-`k = 2^r` call on `m` entrants with
      incoming charge `D` (where `isFinal = true` iff the call ends the round). -/
  miss : ℕ → Bool → ℝ → ℝ → ℝ
  hmiss_nn : ∀ r isFinal m D, 0 ≤ m → 0 ≤ D → 0 ≤ miss r isFinal m D
  /-- Base case `k = 1` (`r = 0`): `prop:one-transition` gives `≤ (m + D)/32 ≤ m/32 + D`
      when `m ≥ τ`, and the trivial bound `m < τ` gives `≤ τ` when `isFinal = true`. -/
  hbase : ∀ isFinal m D, 0 ≤ m → 0 ≤ D →
    miss 0 isFinal m D ≤
      (1 / 32 : ℝ) * m + D + (if isFinal then (2 : ℝ) ^ (-(((2 ^ R) ^ 2 : ℕ) : ℤ)) * m₀ else 0)
  /-- Recursive 4-quarter transition bound (`sec_pauli_core.tex:201–209`):
      For `r ≥ 1` (`k = 2^r`, half-scale `h = 2^(r - 1)`), conditioning on each quarter's first-try
      misses (which retain charge `≤ D'`) and bounding the 3 interior boundary charges by
      `k m 2^{-100 k}` via `bell_comparison_charge_tail` gives: -/
  hrec : ∀ r isFinal m D, 0 ≤ m → 0 ≤ D →
    let k : ℕ := 2 ^ (r + 1)
    let D_bdry : ℝ := (k : ℝ) * m * (2 : ℝ) ^ (-(100 * (k : ℤ)))
    miss (r + 1) isFinal m D ≤
      miss r false (miss r false m D) D +
      miss r false (miss r false m D_bdry) D_bdry +
      miss r false (miss r false m D_bdry) D_bdry +
      miss r isFinal (miss r isFinal m D_bdry) D_bdry
  /-- Full-round expected misses including the initial cold-start comparison at confidence `ν = 2^R`
      (`m₀ 2^{-100 ν}` initial misses and `D₀ ≤ m₀ 2^{-100 ν}` initial charge). -/
  roundMisses : ℝ
  hroundMisses :
    let ν : ℕ := 2 ^ R
    roundMisses ≤
      m₀ * (2 : ℝ) ^ (-(100 * (ν : ℤ))) +
      miss R true m₀ (m₀ * (2 : ℝ) ^ (-(100 * (ν : ℤ))))

/-- Recursive count of attempts touching an endpoint of a scale-`2^r` retry-tree call. -/
def retryTreeTouches : ℕ → ℕ
  | 0 => 1
  | r + 1 => 2 * retryTreeTouches r

lemma retryTreeTouches_eq (r : ℕ) : retryTreeTouches r = 2 ^ r := by
  induction r with
  | zero => rfl
  | succ k ih => rw [retryTreeTouches, ih, pow_succ']

/-- Exact copy count of the 4-quarter retry tree at scale `ν = 2^R` (`sec_pauli_core.tex:213–221`):
    leaves (`N ν^3`) + interior boundaries (`3 ∑_{r=1}^R (ν / 2^r)^3 (2 (2^r)^2 V₁ + (2^r)^2 N)`)
    + initial comparison, starts, and final groups (`2 ν V₁ + ν N + 3 ν (ν V₁)`). -/
def retryTreeCopies (R N V₁ : ℕ) : ℕ :=
  let ν := 2 ^ R
  N * ν ^ 3 +
  (3 * ∑ r ∈ Finset.range R, 8 ^ (R - (r + 1)) * (2 * (2 ^ (r + 1)) * (2 ^ (r + 1) * V₁) + (2 ^ (r + 1)) ^ 2 * N)) +
  (2 * (ν * V₁) + ν * N + 3 * ν * (ν * V₁))

/-- Exact copy count for the two-copy empirical-square variant (`app_full_pair.tex:38–39, 51–54`):
    `3 N` per leaf, `5 V(ν)` terminal comparison + final readings (`2 V(ν)` comparison +
    `2 V(ν)` training pairs + `1 V(ν)` verification single copies) per attempt, plus initial
    and interior boundaries. -/
def pairNocapRetryCopies (R N V₁ : ℕ) : ℕ :=
  let ν := 2 ^ R
  3 * N * ν ^ 3 +
  (3 * ∑ r ∈ Finset.range R, 8 ^ (R - (r + 1)) * (2 * (2 ^ (r + 1)) * (2 ^ (r + 1) * V₁) + (2 ^ (r + 1)) ^ 2 * N)) +
  (2 * (ν * V₁) + ν * N + 5 * ν * (ν * V₁))

/-- **Lemma E.1 (`lem:retry-tree`, `sec_pauli_core.tex:188–222` & `app_full_pair.tex:51–54`):**
    For `ν = 2^R ≥ 4` (`R ≥ 2`), `Q = 2^ν`, and any `spec : TransitionAttemptSpec R`:
    1. **Endpoint touches:** at most `2^r` attempts touch each endpoint of a scale-`2^r` call.
    2. **Scale-`2^r` inductive miss bound:**
       `spec.miss r isFinal m D ≤ f_{2^r} m + 2^r (D + if isFinal then τ else 0)`.
    3. **Full-round miss bound:** `spec.roundMisses ≤ Q^{-2} m₀`.
    4. **Copy budget (`≤ 11 N ν^3`):** `retryTreeCopies R N V₁ ≤ 11 * N * ν^3`.
    5. **Two-copy empirical-square copy budget (`< 9 N ν^3`, `prop:pair-nocap`):**
       for `N ≥ 1`, `pairNocapRetryCopies R N V₁ < 9 * N * ν^3`. -/
theorem lem_retry_tree_of_attempt {R : ℕ} (hR : 2 ≤ R) (spec : TransitionAttemptSpec R) :
    let ν : ℕ := 2 ^ R
    let τ : ℝ := (2 : ℝ) ^ (-((ν ^ 2 : ℕ) : ℤ)) * spec.m₀
    -- (1) Endpoint touches
    (∀ r : ℕ, retryTreeTouches r = 2 ^ r) ∧
    -- (2) Inductive scale-`2^r` miss bound
    (∀ (r : ℕ) (isFinal : Bool) (m D : ℝ), 0 ≤ m → 0 ≤ D →
      spec.miss r isFinal m D ≤
        retryMissCoeff (2 ^ r) * m + ((2 ^ r : ℕ) : ℝ) * (D + if isFinal then τ else 0)) ∧
    -- (3) Full-round miss bound `≤ Q^{-2} m₀`
    (spec.roundMisses ≤ (2 : ℝ) ^ (-(2 * (ν : ℤ))) * spec.m₀) ∧
    -- (4) Total round copies `≤ 11 N ν^3`
    (retryTreeCopies R spec.N spec.V₁ ≤ 11 * spec.N * ν ^ 3) ∧
    -- (5) Two-copy empirical-square round copies `< 9 N ν^3` (`prop:pair-nocap`)
    (1 ≤ spec.N → pairNocapRetryCopies R spec.N spec.V₁ < 9 * spec.N * ν ^ 3) := by
  intro ν τ
  have hν4 : 4 ≤ ν := by
    dsimp [ν]
    exact (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hR
  have hτ_nn : 0 ≤ τ := mul_nonneg (by positivity) spec.hm₀_nn
  -- (2) Inductive scale-`2^r` miss bound
  have hind : ∀ (r : ℕ) (isFinal : Bool) (m D : ℝ), 0 ≤ m → 0 ≤ D →
      spec.miss r isFinal m D ≤
        retryMissCoeff (2 ^ r) * m + ((2 ^ r : ℕ) : ℝ) * (D + if isFinal then τ else 0) := by
    intro r
    induction r with
    | zero =>
      intro isFinal m D hm hD
      have hb := spec.hbase isFinal m D hm hD
      rw [pow_zero, retryMissCoeff_one]
      simp only [Nat.cast_one, one_mul]
      simpa [τ, ν, add_assoc] using hb
    | succ r ih =>
      intro isFinal m D hm hD
      set h : ℕ := 2 ^ r
      set k : ℕ := 2 ^ (r + 1)
      have hk_eq : k = 2 * h := by dsimp [k, h]; rw [pow_succ']
      have hh1 : 1 ≤ h := Nat.one_le_pow r 2 (by norm_num)
      -- Helper for a single quarter + its retry: `miss r f (miss r f m D') D' ≤ q^2 m + k (D' + τ_f)`
      have hq_pair : ∀ (f : Bool) (D' : ℝ), 0 ≤ D' →
          spec.miss r f (spec.miss r f m D') D' ≤
            (retryMissCoeff h) ^ 2 * m + (k : ℝ) * (D' + if f then τ else 0) := by
        intro f D' hD'
        have hm1_nn : 0 ≤ spec.miss r f m D' := spec.hmiss_nn r f m D' hm hD'
        have h1 := ih f m D' hm hD'
        have h2 := ih f (spec.miss r f m D') D' hm1_nn hD'
        have hq_nn : 0 ≤ retryMissCoeff h := by unfold retryMissCoeff; positivity
        have hq_le1 : retryMissCoeff h ≤ 1 := retryMissCoeff_le_one h
        have hsub : retryMissCoeff h * spec.miss r f m D' ≤
            (retryMissCoeff h) ^ 2 * m +
              retryMissCoeff h * ((h : ℝ) * (D' + if f then τ else 0)) := by
          have := mul_le_mul_of_nonneg_left h1 hq_nn
          nlinarith
        have hDτ_nn : 0 ≤ (h : ℝ) * (D' + if f then τ else 0) :=
          mul_nonneg (Nat.cast_nonneg h) (add_nonneg hD' (by split_ifs <;> linarith))
        have hq_mul : retryMissCoeff h * ((h : ℝ) * (D' + if f then τ else 0)) ≤
            (h : ℝ) * (D' + if f then τ else 0) := mul_le_of_le_one_left hDτ_nn hq_le1
        have h2h : (k : ℝ) = 2 * (h : ℝ) := by exact_mod_cast hk_eq
        have hmul_k : (k : ℝ) * (D' + if f then τ else 0) = 2 * ((h : ℝ) * (D' + if f then τ else 0)) := by
          rw [h2h]; ring
        linarith [h2, hsub, hq_mul, hmul_k]
      set D_bdry : ℝ := (k : ℝ) * m * (2 : ℝ) ^ (-(100 * (k : ℤ)))
      have hDb_nn : 0 ≤ D_bdry := mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hm) (by positivity)
      have hrec := spec.hrec r isFinal m D hm hD
      have hq1 := hq_pair false D hD
      have hq2 := hq_pair false D_bdry hDb_nn
      have hq4 := hq_pair isFinal D_bdry hDb_nn
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hq1 hq2
      have hcoeff := retry_quarter_coeff_step hh1
      rw [← hk_eq] at hcoeff
      have htot : spec.miss (r + 1) isFinal m D ≤
          (4 * (retryMissCoeff h) ^ 2 + 3 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (-(100 * (k : ℤ)))) * m +
            (k : ℝ) * (D + if isFinal then τ else 0) := by
        dsimp [D_bdry] at hq2 hq4
        linarith [hrec, hq1, hq2, hq4]
      have hmul := mul_le_mul_of_nonneg_right hcoeff hm
      linarith
  -- (3) Full-round miss bound `≤ Q^{-2} m₀`
  have hround : spec.roundMisses ≤ (2 : ℝ) ^ (-(2 * (ν : ℤ))) * spec.m₀ := by
    have hr := spec.hroundMisses
    have hD0_nn : 0 ≤ spec.m₀ * (2 : ℝ) ^ (-(100 * (ν : ℤ))) := mul_nonneg spec.hm₀_nn (by positivity)
    have hcall := hind R true spec.m₀ (spec.m₀ * (2 : ℝ) ^ (-(100 * (ν : ℤ)))) spec.hm₀_nn hD0_nn
    simp only [↓reduceIte] at hcall
    have hfrac := retry_round_miss_frac_le hν4
    have hmul := mul_le_mul_of_nonneg_right hfrac spec.hm₀_nn
    dsimp [ν, τ] at hr hcall hmul ⊢
    linarith
  -- Common boundary sum bound: `3 * ∑_{r < R} 8^(R - (r+1)) * (2 k^2 V₁ + k^2 N) ≤ 6 * N * ν^3 - 6 * N * ν^2`
  have hbdry_sum :
      3 * ∑ r ∈ Finset.range R,
          8 ^ (R - (r + 1)) * (2 * (2 ^ (r + 1)) * (2 ^ (r + 1) * spec.V₁) + (2 ^ (r + 1)) ^ 2 * spec.N) ≤
        6 * spec.N * ν ^ 3 - 6 * spec.N * ν ^ 2 := by
    have hterm_le : ∀ r ∈ Finset.range R,
        8 ^ (R - (r + 1)) * (2 * (2 ^ (r + 1)) * (2 ^ (r + 1) * spec.V₁) + (2 ^ (r + 1)) ^ 2 * spec.N) ≤
        2 * spec.N * 2 ^ (3 * R - (r + 1)) := by
      intro r hr
      have hr_lt : r < R := Finset.mem_range.mp hr
      have hinner : 2 * (2 ^ (r + 1)) * (2 ^ (r + 1) * spec.V₁) + (2 ^ (r + 1)) ^ 2 * spec.N ≤
          2 * (2 ^ (r + 1)) ^ 2 * spec.N := by
        have h1 : 2 * (2 ^ (r + 1)) * (2 ^ (r + 1) * spec.V₁) = (2 ^ (r + 1)) ^ 2 * (2 * spec.V₁) := by ring
        rw [h1]
        have h2 := Nat.mul_le_mul_left ((2 ^ (r + 1)) ^ 2) spec.h2V₁_le_N
        have h3 : (2 ^ (r + 1)) ^ 2 * spec.N + (2 ^ (r + 1)) ^ 2 * spec.N = 2 * (2 ^ (r + 1)) ^ 2 * spec.N := by ring
        omega
      have hpow_eq : 8 ^ (R - (r + 1)) * (2 ^ (r + 1)) ^ 2 = 2 ^ (3 * R - (r + 1)) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1; omega
      calc 8 ^ (R - (r + 1)) * (2 * (2 ^ (r + 1)) * (2 ^ (r + 1) * spec.V₁) + (2 ^ (r + 1)) ^ 2 * spec.N)
          ≤ 8 ^ (R - (r + 1)) * (2 * (2 ^ (r + 1)) ^ 2 * spec.N) := Nat.mul_le_mul_left _ hinner
        _ = 2 * spec.N * (8 ^ (R - (r + 1)) * (2 ^ (r + 1)) ^ 2) := by ring
        _ = 2 * spec.N * 2 ^ (3 * R - (r + 1)) := by rw [hpow_eq]
    have hgeom : ∑ r ∈ Finset.range R, 2 ^ (3 * R - (r + 1)) = ν ^ 3 - ν ^ 2 := by
      have hrev : ∑ r ∈ Finset.range R, 2 ^ (3 * R - (r + 1)) =
          ∑ j ∈ Finset.range R, 2 ^ (2 * R + j) := by
        refine Finset.sum_bij (fun r _ => R - 1 - r) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
        · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_range] at hr₁ hr₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          refine ⟨R - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro r hr; rw [Finset.mem_range] at hr; congr 1; omega
      rw [hrev]
      have hfac : ∑ j ∈ Finset.range R, 2 ^ (2 * R + j) = 2 ^ (2 * R) * ∑ j ∈ Finset.range R, 2 ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => pow_add 2 (2 * R) j
      rw [hfac]
      have hsum2_all : ∀ n : ℕ, ∑ j ∈ Finset.range n, 2 ^ j = 2 ^ n - 1 := fun n => by
        induction n with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, pow_succ']
          have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
          omega
      rw [hsum2_all R, Nat.mul_sub_left_distrib, mul_one, ← pow_add]
      have hν3 : ν ^ 3 = 2 ^ (2 * R + R) := by dsimp [ν]; rw [← pow_mul]; congr 1; omega
      have hν2 : ν ^ 2 = 2 ^ (2 * R) := by dsimp [ν]; rw [← pow_mul]; congr 1; omega
      rw [hν3, hν2]
    have hsum_le : ∑ r ∈ Finset.range R,
        8 ^ (R - (r + 1)) * (2 * (2 ^ (r + 1)) * (2 ^ (r + 1) * spec.V₁) + (2 ^ (r + 1)) ^ 2 * spec.N) ≤
        2 * spec.N * (ν ^ 3 - ν ^ 2) := by
      calc _ ≤ ∑ r ∈ Finset.range R, (2 * spec.N * 2 ^ (3 * R - (r + 1))) := Finset.sum_le_sum hterm_le
        _ = 2 * spec.N * ∑ r ∈ Finset.range R, 2 ^ (3 * R - (r + 1)) := (Finset.mul_sum ..).symm
        _ = 2 * spec.N * (ν ^ 3 - ν ^ 2) := by rw [hgeom]
    have hmul3 := Nat.mul_le_mul_left 3 hsum_le
    have hsub_eq : 3 * (2 * spec.N * (ν ^ 3 - ν ^ 2)) = 6 * spec.N * ν ^ 3 - 6 * spec.N * ν ^ 2 := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; congr 1 <;> ring
    omega
  have htail_copies : 2 * (ν * spec.V₁) + ν * spec.N + 3 * ν * (ν * spec.V₁) ≤
      2 * spec.N * ν + 2 * spec.N * ν ^ 2 := by
    have h1 : 2 * (ν * spec.V₁) ≤ spec.N * ν := by
      calc 2 * (ν * spec.V₁) = (2 * spec.V₁) * ν := by ring
        _ ≤ spec.N * ν := Nat.mul_le_mul_right ν spec.h2V₁_le_N
    have h2 : 3 * ν * (ν * spec.V₁) ≤ 2 * spec.N * ν ^ 2 := by
      have h3 : 2 * (3 * ν * (ν * spec.V₁)) = 3 * (2 * spec.V₁) * ν ^ 2 := by ring
      have h4 : 3 * (2 * spec.V₁) * ν ^ 2 ≤ 3 * spec.N * ν ^ 2 :=
        Nat.mul_le_mul_right (ν ^ 2) (Nat.mul_le_mul_left 3 spec.h2V₁_le_N)
      have h5 : 3 * spec.N * ν ^ 2 ≤ 2 * (2 * spec.N * ν ^ 2) := by nlinarith
      omega
    have hsum12 : spec.N * ν + ν * spec.N = 2 * spec.N * ν := by ring
    omega
  have hν2_le_ν3 : 6 * spec.N * ν ^ 2 ≤ 6 * spec.N * ν ^ 3 := by
    have : ν ^ 2 ≤ ν ^ 3 := by nlinarith
    exact Nat.mul_le_mul_left (6 * spec.N) this
  have h2ν_le_ν2 : 2 * spec.N * ν ≤ spec.N * ν ^ 2 := by
    have : 2 * ν ≤ ν ^ 2 := by nlinarith
    calc 2 * spec.N * ν = spec.N * (2 * ν) := by ring
      _ ≤ spec.N * ν ^ 2 := Nat.mul_le_mul_left spec.N this
  have hbdry_plus_tail :
      (3 * ∑ r ∈ Finset.range R,
          8 ^ (R - (r + 1)) * (2 * (2 ^ (r + 1)) * (2 ^ (r + 1) * spec.V₁) + (2 ^ (r + 1)) ^ 2 * spec.N)) +
      (2 * (ν * spec.V₁) + ν * spec.N + 3 * ν * (ν * spec.V₁)) ≤
        6 * spec.N * ν ^ 3 - 3 * spec.N * ν ^ 2 := by
    have h1 : 6 * spec.N * ν ^ 3 - 6 * spec.N * ν ^ 2 + (2 * spec.N * ν + 2 * spec.N * ν ^ 2) ≤
        6 * spec.N * ν ^ 3 - 3 * spec.N * ν ^ 2 := by
      have h32 : 3 * spec.N * ν ^ 2 + 3 * spec.N * ν ^ 2 = 6 * spec.N * ν ^ 2 := by ring
      have h21 : 2 * spec.N * ν ^ 2 + spec.N * ν ^ 2 = 3 * spec.N * ν ^ 2 := by ring
      omega
    exact le_trans (Nat.add_le_add hbdry_sum htail_copies) h1
  refine ⟨retryTreeTouches_eq, hind, hround, ?_, ?_⟩
  · -- (4) `retryTreeCopies R N V₁ ≤ 11 N ν^3`
    unfold retryTreeCopies
    change spec.N * ν ^ 3 +
      (3 * ∑ r ∈ Finset.range R,
        8 ^ (R - (r + 1)) * (2 * (2 ^ (r + 1)) * (2 ^ (r + 1) * spec.V₁) + (2 ^ (r + 1)) ^ 2 * spec.N)) +
      (2 * (ν * spec.V₁) + ν * spec.N + 3 * ν * (ν * spec.V₁)) ≤ 11 * spec.N * ν ^ 3
    have hle : spec.N * ν ^ 3 + (6 * spec.N * ν ^ 3 - 3 * spec.N * ν ^ 2) ≤ 11 * spec.N * ν ^ 3 := by
      have h7 : spec.N * ν ^ 3 + 6 * spec.N * ν ^ 3 = 7 * spec.N * ν ^ 3 := by ring
      have h11 : 7 * spec.N * ν ^ 3 ≤ 11 * spec.N * ν ^ 3 := by nlinarith
      omega
    omega
  · -- (5) `pairNocapRetryCopies R N V₁ < 9 N ν^3` (`prop:pair-nocap`)
    intro hN1
    unfold pairNocapRetryCopies
    change 3 * spec.N * ν ^ 3 +
      (3 * ∑ r ∈ Finset.range R,
        8 ^ (R - (r + 1)) * (2 * (2 ^ (r + 1)) * (2 ^ (r + 1) * spec.V₁) + (2 ^ (r + 1)) ^ 2 * spec.N)) +
      (2 * (ν * spec.V₁) + ν * spec.N + 5 * ν * (ν * spec.V₁)) < 9 * spec.N * ν ^ 3
    have htail_pair : 2 * (ν * spec.V₁) + ν * spec.N + 5 * ν * (ν * spec.V₁) ≤ 3 * spec.N * ν ^ 2 := by
      have h1 : 2 * (ν * spec.V₁) ≤ spec.N * ν := by
        calc 2 * (ν * spec.V₁) = (2 * spec.V₁) * ν := by ring
          _ ≤ spec.N * ν := Nat.mul_le_mul_right ν spec.h2V₁_le_N
      have h2 : 2 * (5 * ν * (ν * spec.V₁)) ≤ 5 * spec.N * ν ^ 2 := by
        calc 2 * (5 * ν * (ν * spec.V₁)) = 5 * (2 * spec.V₁) * ν ^ 2 := by ring
          _ ≤ 5 * spec.N * ν ^ 2 := Nat.mul_le_mul_right (ν ^ 2) (Nat.mul_le_mul_left 5 spec.h2V₁_le_N)
      have h4ν : 4 * spec.N * ν ≤ spec.N * ν ^ 2 := by
        have : 4 * ν ≤ ν ^ 2 := by nlinarith
        calc 4 * spec.N * ν = spec.N * (4 * ν) := by ring
          _ ≤ spec.N * ν ^ 2 := Nat.mul_le_mul_left spec.N this
      have hsum : 2 * (spec.N * ν + ν * spec.N) = 4 * spec.N * ν := by ring
      have h6 : spec.N * ν ^ 2 + 5 * spec.N * ν ^ 2 = 2 * (3 * spec.N * ν ^ 2) := by ring
      omega
    have hbdry_pair :
        (3 * ∑ r ∈ Finset.range R,
            8 ^ (R - (r + 1)) * (2 * (2 ^ (r + 1)) * (2 ^ (r + 1) * spec.V₁) + (2 ^ (r + 1)) ^ 2 * spec.N)) +
        (2 * (ν * spec.V₁) + ν * spec.N + 5 * ν * (ν * spec.V₁)) ≤
          6 * spec.N * ν ^ 3 - 3 * spec.N * ν ^ 2 := by
      have h32 : 3 * spec.N * ν ^ 2 + 3 * spec.N * ν ^ 2 = 6 * spec.N * ν ^ 2 := by ring
      have hadd := Nat.add_le_add hbdry_sum htail_pair
      omega
    have hstrict : 0 < 3 * spec.N * ν ^ 2 := by nlinarith
    have hle3 : 3 * spec.N * ν ^ 2 ≤ 6 * spec.N * ν ^ 3 := by
      have h32 : 3 * spec.N * ν ^ 2 ≤ 6 * spec.N * ν ^ 2 := by nlinarith
      exact h32.trans hν2_le_ν3
    have h9 : 3 * spec.N * ν ^ 3 + 6 * spec.N * ν ^ 3 = 9 * spec.N * ν ^ 3 := by ring
    omega

/-! ## 4. Weighted-Voting Run (`prop:pauli-run`, `sec_pauli_core.tex:233–279`) -/

/-- Position allocation `r_i = ⌈M₀ w_i / W⌉` (`eq:pauli-positions`, `sec_pauli_core.tex:240`). -/
def pauliPositionCount (M₀ : ℕ) (w : Fin M₀ → ℝ) (i : Fin M₀) : ℕ :=
  Nat.ceil ((M₀ : ℝ) * w i / (∑ j : Fin M₀, w j))

lemma pauliPositionCount_spec {M₀ : ℕ} (hM₀ : 1 ≤ M₀) (w : Fin M₀ → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hW_pos : 0 < ∑ j : Fin M₀, w j) :
    let W := ∑ j : Fin M₀, w j
    (∀ i : Fin M₀, w i ≤ (pauliPositionCount M₀ w i : ℝ) * W / (M₀ : ℝ)) ∧
    ∑ i : Fin M₀, pauliPositionCount M₀ w i ≤ 2 * M₀ := by
  intro W
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (show 0 < M₀ by omega)
  constructor
  · intro i
    have hceil := Nat.le_ceil ((M₀ : ℝ) * w i / W)
    have h1 : (M₀ : ℝ) * w i ≤ (pauliPositionCount M₀ w i : ℝ) * W :=
      (div_le_iff₀ hW_pos).mp hceil
    rw [le_div_iff₀ hM₀_pos]
    linarith
  · have hlt : ((∑ i : Fin M₀, pauliPositionCount M₀ w i : ℕ) : ℝ) < (2 * M₀ : ℝ) := by
      rw [Nat.cast_sum]
      have hterm : ∀ i : Fin M₀, (pauliPositionCount M₀ w i : ℝ) < (M₀ : ℝ) * w i / W + 1 :=
        fun i => Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hM₀_pos.le (hw_nn i)) hW_pos.le)
      have hsum_lt : ∑ i : Fin M₀, (pauliPositionCount M₀ w i : ℝ) <
          ∑ i : Fin M₀, ((M₀ : ℝ) * w i / W + 1) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun i _ => hterm i)
      have heval : ∑ i : Fin M₀, ((M₀ : ℝ) * w i / W + 1) = (2 * M₀ : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        simp_rw [mul_div_assoc]
        rw [← Finset.mul_sum, ← Finset.sum_div, div_self hW_pos.ne', mul_one]
        ring
      linarith
    have hnat_lt : ∑ i : Fin M₀, pauliPositionCount M₀ w i < 2 * M₀ := by exact_mod_cast hlt
    omega

/-- Single-label wrong-vote conditional probability bound (`sec_pauli_core.tex:256` & `app_full_pair.tex:51`):
    `(2 ν + 1) exp(-128 ν) ≤ 6 ν exp(-128 ν) ≤ 2^{-100 ν} = Q^{-100}` for all `ν ≥ 1`. -/
lemma single_label_wrong_vote_le_Q_neg_100 {ν : ℕ} (hν : 1 ≤ ν) :
    (2 * (ν : ℝ) + 1) * Real.exp (-128 * (ν : ℝ)) ≤ (2 : ℝ) ^ (-(100 * (ν : ℤ))) ∧
    (6 * (ν : ℝ)) * Real.exp (-128 * (ν : ℝ)) ≤ (2 : ℝ) ^ (-(100 * (ν : ℤ))) := by
  have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  have hlog2 := log_two_lt_seven_tenths
  have h6ν : 6 * (ν : ℝ) ≤ Real.exp (6 * (ν : ℝ)) := by
    have := Real.add_one_le_exp (6 * (ν : ℝ)); linarith
  have hmain : (6 * (ν : ℝ)) * Real.exp (-128 * (ν : ℝ)) ≤ (2 : ℝ) ^ (-(100 * (ν : ℤ))) := by
    rw [_root_.zpow_neg, show (100 * (ν : ℤ)) = ((100 * ν : ℕ) : ℤ) by push_cast; ring, _root_.zpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc (6 * (ν : ℝ)) * Real.exp (-128 * (ν : ℝ))
        ≤ Real.exp (6 * (ν : ℝ)) * Real.exp (-128 * (ν : ℝ)) :=
          mul_le_mul_of_nonneg_right h6ν (Real.exp_pos _).le
      _ = Real.exp (-122 * (ν : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (Real.log 2 * -((100 * ν : ℕ) : ℝ)) := by
          apply Real.exp_le_exp.mpr
          push_cast; nlinarith
  have hle : (2 * (ν : ℝ) + 1) * Real.exp (-128 * (ν : ℝ)) ≤ (6 * (ν : ℝ)) * Real.exp (-128 * (ν : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  exact ⟨hle.trans hmain, hmain⟩

/-- Specification of a `T`-round weighted-voting run on a finite probability space `(Ω, μ)`
    (`prop:pauli-run`, `sec_pauli_core.tex:233–279`). -/
structure RoundSpec (Ω : Type*) [Fintype Ω] (M₀ J ν T : ℕ) where
  μ : ProbDistribution Ω
  /-- Whether label `i` casts a vote (passes the round) in round `t`. -/
  voted : Ω → Fin T → Fin M₀ → Bool
  /-- Whether label `i` casts a wrong vote in round `t` (necessarily implies `voted = true`). -/
  wrongVote : Ω → Fin T → Fin M₀ → Bool
  hwrong_implies_voted : ∀ ω t i, wrongVote ω t i = true → voted ω t i = true
  /-- Expected total weight contraction per round from `lem_retry_tree_of_attempt` +
      `pauliPositionCount_spec`: `E[W_{t+1}] ≤ 3 Q^{-2} E[W_t]`. -/
  hweight_step : ∀ (t : Fin T),
    let Q_inv2 : ℝ := (2 : ℝ) ^ (-(2 * (ν : ℤ)))
    let w : Ω → ℕ → Fin M₀ → ℝ := fun ω k i =>
      (Q_inv2) ^ (Finset.univ.filter fun s : Fin T => s.val < k ∧ voted ω s i = true).card
    probExpect μ (fun ω => ∑ i : Fin M₀, w ω (t.val + 1) i) ≤
      3 * Q_inv2 * probExpect μ (fun ω => ∑ i : Fin M₀, w ω t.val i)
  /-- Sequential wrong-vote conditioning bound: for every label `i` and any fixed subset
      `S ⊆ Fin T` of size `T / 4`, `Pr[∀ t ∈ S, wrongVote t i] ≤ Q^{-100 * |S|}`. -/
  hwrong_subset : ∀ (i : Fin M₀) (S : Finset (Fin T)), S.card = T / 4 →
    probEvent μ (fun ω => ∀ t ∈ S, wrongVote ω t i = true) ≤
      ((2 : ℝ) ^ (-(100 * (ν : ℤ)))) ^ (T / 4)

/-- Copy cap `B_run` (`eq:pauli-copy-cap`, `sec_pauli_core.tex:272–278`). -/
def pauliRunCopyCap (M₀ J ν T N V_J : ℕ) (a : ℝ) : ℝ :=
  if (M₀ : ℝ) ≤ a⁻¹ ^ 2 then
    40 * (M₀ : ℝ) * a⁻¹ ^ 2 * (J : ℝ)
  else
    2 * (V_J : ℝ) + 11 * (N : ℝ) * (T : ℝ) * (ν : ℝ) ^ 3

private lemma pauliRunCopyCap_bound {M₀ J ν T N V_J d : ℕ} {ε a C_N C_V : ℝ}
    (hνT : ν * T = 16 * J)
    (hε : 0 < ε) (ha : ε / 8 ≤ a) (hCN : 0 ≤ C_N) (hCV : 0 ≤ C_V)
    (hN_bd : (N : ℝ) ≤ C_N * a⁻¹ ^ 4) (hV_bd : (V_J : ℝ) ≤ C_V * (J : ℝ) * a⁻¹ ^ 4)
    (hν2_bd : ((ν ^ 2 : ℕ) : ℝ) ≤ 64 + 4 * Real.logb 2 (2 + (d : ℝ))) :
    pauliRunCopyCap M₀ J ν T N V_J a ≤
      (max 40 (2 * C_V + 176 * C_N)) * 4096 * ε⁻¹ ^ 4 * (J : ℝ) *
        (64 + 4 * Real.logb 2 (2 + (d : ℝ))) := by
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha
  have ha_inv : a⁻¹ ≤ 8 * ε⁻¹ := by
    have h2 : a⁻¹ ≤ (ε / 8)⁻¹ := inv_anti₀ (by positivity) ha
    rwa [inv_div, div_eq_mul_inv] at h2
  have ha_inv4 : a⁻¹ ^ 4 ≤ 4096 * ε⁻¹ ^ 4 := by
    have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv 4
    rw [mul_pow, show (8 : ℝ) ^ 4 = 4096 by norm_num] at h1
    exact h1
  let Llog : ℝ := 64 + 4 * Real.logb 2 (2 + (d : ℝ))
  have hlog_ge1 : (1 : ℝ) ≤ Llog := by
    have h2d : (2 : ℝ) ≤ 2 + (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hl : 1 ≤ Real.logb 2 (2 + (d : ℝ)) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2d
    dsimp [Llog]; linarith
  have hLlog_nn : 0 ≤ Llog := by linarith
  have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
  let Cmax : ℝ := max 40 (2 * C_V + 176 * C_N)
  have hCmax_nn : 0 ≤ Cmax := le_trans (by norm_num) (le_max_left 40 _)
  change pauliRunCopyCap M₀ J ν T N V_J a ≤ Cmax * 4096 * ε⁻¹ ^ 4 * (J : ℝ) * Llog
  unfold pauliRunCopyCap
  split_ifs with hsmall
  · have hM_mul : (M₀ : ℝ) * a⁻¹ ^ 2 ≤ a⁻¹ ^ 4 := by
      calc (M₀ : ℝ) * a⁻¹ ^ 2 ≤ a⁻¹ ^ 2 * a⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
        _ = a⁻¹ ^ 4 := by ring
    calc 40 * (M₀ : ℝ) * a⁻¹ ^ 2 * (J : ℝ)
        = 40 * ((M₀ : ℝ) * a⁻¹ ^ 2) * (J : ℝ) := by ring
      _ ≤ 40 * a⁻¹ ^ 4 * (J : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_mul (by norm_num)) hJ_nn
      _ ≤ 40 * (4096 * ε⁻¹ ^ 4) * (J : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_inv4 (by norm_num)) hJ_nn
      _ = 40 * (4096 * ε⁻¹ ^ 4 * (J : ℝ)) := by ring
      _ ≤ Cmax * (4096 * ε⁻¹ ^ 4 * (J : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left 40 _) (by positivity)
      _ = (Cmax * 4096 * ε⁻¹ ^ 4 * (J : ℝ)) * 1 := by ring
      _ ≤ (Cmax * 4096 * ε⁻¹ ^ 4 * (J : ℝ)) * Llog :=
          mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
  · have hTν3 : (T : ℝ) * (ν : ℝ) ^ 3 = 16 * (J : ℝ) * ((ν ^ 2 : ℕ) : ℝ) := by
      have hcast : (ν : ℝ) * (T : ℝ) = 16 * (J : ℝ) := by exact_mod_cast hνT
      push_cast
      calc (T : ℝ) * (ν : ℝ) ^ 3 = ((ν : ℝ) * (T : ℝ)) * (ν : ℝ) ^ 2 := by ring
        _ = 16 * (J : ℝ) * (ν : ℝ) ^ 2 := by rw [hcast]
    have hterm1 : 2 * (V_J : ℝ) ≤ 2 * C_V * a⁻¹ ^ 4 * (J : ℝ) * Llog := by
      calc 2 * (V_J : ℝ) ≤ 2 * (C_V * (J : ℝ) * a⁻¹ ^ 4) := mul_le_mul_of_nonneg_left hV_bd (by norm_num)
        _ = (2 * C_V * a⁻¹ ^ 4 * (J : ℝ)) * 1 := by ring
        _ ≤ (2 * C_V * a⁻¹ ^ 4 * (J : ℝ)) * Llog := mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
    have hterm2 : 11 * (N : ℝ) * (T : ℝ) * (ν : ℝ) ^ 3 ≤ 176 * C_N * a⁻¹ ^ 4 * (J : ℝ) * Llog := by
      calc 11 * (N : ℝ) * (T : ℝ) * (ν : ℝ) ^ 3
          = 11 * (N : ℝ) * ((T : ℝ) * (ν : ℝ) ^ 3) := by ring
        _ = 11 * (N : ℝ) * (16 * (J : ℝ) * ((ν ^ 2 : ℕ) : ℝ)) := by rw [hTν3]
        _ = (N : ℝ) * (176 * (J : ℝ) * ((ν ^ 2 : ℕ) : ℝ)) := by ring
        _ ≤ (C_N * a⁻¹ ^ 4) * (176 * (J : ℝ) * ((ν ^ 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hN_bd (by positivity)
        _ = (176 * C_N * a⁻¹ ^ 4 * (J : ℝ)) * ((ν ^ 2 : ℕ) : ℝ) := by ring
        _ ≤ (176 * C_N * a⁻¹ ^ 4 * (J : ℝ)) * Llog :=
            mul_le_mul_of_nonneg_left hν2_bd (by positivity)
    calc 2 * (V_J : ℝ) + 11 * (N : ℝ) * (T : ℝ) * (ν : ℝ) ^ 3
        ≤ 2 * C_V * a⁻¹ ^ 4 * (J : ℝ) * Llog + 176 * C_N * a⁻¹ ^ 4 * (J : ℝ) * Llog :=
          add_le_add hterm1 hterm2
      _ = (2 * C_V + 176 * C_N) * a⁻¹ ^ 4 * ((J : ℝ) * Llog) := by ring
      _ ≤ (2 * C_V + 176 * C_N) * (4096 * ε⁻¹ ^ 4) * ((J : ℝ) * Llog) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ha_inv4 (by linarith)) (mul_nonneg hJ_nn hLlog_nn)
      _ = (2 * C_V + 176 * C_N) * (4096 * ε⁻¹ ^ 4 * (J : ℝ) * Llog) := by ring
      _ ≤ Cmax * (4096 * ε⁻¹ ^ 4 * (J : ℝ) * Llog) :=
          mul_le_mul_of_nonneg_right (le_max_right 40 _) (by positivity)
      _ = Cmax * 4096 * ε⁻¹ ^ 4 * (J : ℝ) * Llog := by ring

/-- **Proposition E.2 (`prop:pauli-run`, `sec_pauli_core.tex:233–279`):**
    For `M₀ ≥ 1`, `J ≥ 1`, `ν ≥ 4`, `2 M₀ + 2 ≤ 2^J`, `ν * T = 16 * J` with `4 ∣ T`, and any
    `spec : RoundSpec Ω M₀ J ν T`:
    1. **Low-vote Markov bound:** `Pr[∃ i, 2 * voteCount i < T] ≤ M₀ (3 / Q)^T ≤ (1 / 2) * 2^{-8 J}`.
    2. **Wrong-majority union bound:** `Pr[∃ i, 2 * voteCount i ≥ T ∧ 2 * wrongCount i ≥ voteCount i] ≤ M₀ 2^T Q^{-25 T} ≤ (1 / 2) * 2^{-8 J}`.
    3. **Combined conditioned failure probability:**
       `Pr[∃ i, 2 * voteCount i < T ∨ 2 * wrongCount i ≥ voteCount i] ≤ 2^{-8 J}`,
       and adding pilot + direct-branch failure budgets (`< 2^{-8 J}` each) yields `≤ 4 * 2^{-8 J}`.
    4. **Copy cap (`eq:pauli-copy-cap`):** with `a ≥ ε / 8`, `H = ν^2 ≤ max(64, 4 log₂(2 + d))`,
       `N ≤ C_N a^{-4}`, `V_J ≤ C_V J a^{-4}`, `pauliRunCopyCap` is `O(ε^{-4} J log(2 + d))`. -/
theorem prop_pauli_run_of_round {Ω : Type*} [Fintype Ω] {M₀ J ν T : ℕ}
    (hM₀ : 1 ≤ M₀) (hJ : 1 ≤ J) (hν : 4 ≤ ν)
    (hMJ : 2 * M₀ + 2 ≤ 2 ^ J)
    (hνT : ν * T = 16 * J) (h4T : 4 ∣ T)
    (spec : RoundSpec Ω M₀ J ν T) :
    let voteCount : Ω → Fin M₀ → ℕ := fun ω i =>
      (Finset.univ.filter fun t : Fin T => spec.voted ω t i = true).card
    let wrongCount : Ω → Fin M₀ → ℕ := fun ω i =>
      (Finset.univ.filter fun t : Fin T => spec.wrongVote ω t i = true).card
    -- (1) Low-vote probability `≤ (1 / 2) * 2^{-8 J}`
    (probEvent spec.μ (fun ω => ∃ i : Fin M₀, 2 * voteCount ω i < T) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(8 * (J : ℝ)))) ∧
    -- (2) Wrong-majority probability given `≥ T/2` votes `≤ (1 / 2) * 2^{-8 J}`
    (probEvent spec.μ (fun ω => ∃ i : Fin M₀, T ≤ 2 * voteCount ω i ∧ voteCount ω i ≤ 2 * wrongCount ω i) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(8 * (J : ℝ)))) ∧
    -- (3) Total majority failure probability `≤ 2^{-8 J}` (and `+ 3 * 2^{-8 J} = 4 * 2^{-8 J}`)
    (probEvent spec.μ (fun ω => ∃ i : Fin M₀, 2 * voteCount ω i < T ∨ voteCount ω i ≤ 2 * wrongCount ω i) ≤
      (2 : ℝ) ^ (-(8 * (J : ℝ)))) ∧
    -- (4) Copy cap `eq:pauli-copy-cap` scaling `O(ε^{-4} J log(2 + d))`
    (∀ (N V_J : ℕ) (ε a C_N C_V : ℝ) (d : ℕ),
      0 < ε → ε / 8 ≤ a → 0 ≤ C_N → 0 ≤ C_V →
      (N : ℝ) ≤ C_N * a⁻¹ ^ 4 → (V_J : ℝ) ≤ C_V * (J : ℝ) * a⁻¹ ^ 4 →
      ((ν ^ 2 : ℕ) : ℝ) ≤ 64 + 4 * Real.logb 2 (2 + (d : ℝ)) →
      pauliRunCopyCap M₀ J ν T N V_J a ≤
        (max 40 (2 * C_V + 176 * C_N)) * 4096 * ε⁻¹ ^ 4 * (J : ℝ) *
          (64 + 4 * Real.logb 2 (2 + (d : ℝ)))) := by
  intro voteCount wrongCount
  have _ := hM₀
  have _ := hJ
  have hQ_inv2_pos : (0 : ℝ) < (2 : ℝ) ^ (-(2 * (ν : ℤ))) := by positivity
  have hQ_inv_pos : (0 : ℝ) < (2 : ℝ) ^ (-(ν : ℤ)) := by positivity
  have hM₀_lt : (M₀ : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ J := by
    have hnat : 2 * M₀ < 2 ^ J := by omega
    have hr : (2 * M₀ : ℝ) < (2 : ℝ) ^ J := by exact_mod_cast hnat
    linarith
  have h2pow_eq : ∀ n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ (-(n : ℝ)) := fun n => by
    rw [_root_.zpow_neg, _root_.zpow_natCast, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  -- (1) Low-vote Markov bound via `E[W_T] ≤ M₀ * (3 Q^{-2})^T`
  have hlow : probEvent spec.μ (fun ω => ∃ i : Fin M₀, 2 * voteCount ω i < T) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(8 * (J : ℝ))) := by
    let Q_inv2 : ℝ := (2 : ℝ) ^ (-(2 * (ν : ℤ)))
    let w : Ω → ℕ → Fin M₀ → ℝ := fun ω k i =>
      Q_inv2 ^ (Finset.univ.filter fun s : Fin T => s.val < k ∧ spec.voted ω s i = true).card
    have hWT_exp : ∀ k : ℕ, k ≤ T →
        probExpect spec.μ (fun ω => ∑ i : Fin M₀, w ω k i) ≤ (3 * Q_inv2) ^ k * (M₀ : ℝ) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hw0 : ∀ ω, (∑ i : Fin M₀, w ω 0 i) = (M₀ : ℝ) := fun ω => by
          simp [w]
        simp_rw [hw0, probExpect_const]; simp
      | succ n ih =>
        intro hn
        have hstep := spec.hweight_step ⟨n, hn⟩
        have hprev := ih (Nat.le_of_succ_le hn)
        have hmul := mul_le_mul_of_nonneg_left hprev (show (0 : ℝ) ≤ 3 * Q_inv2 by positivity)
        rw [pow_succ', mul_assoc]
        exact hstep.trans hmul
    have hWT_final := hWT_exp T le_rfl
    -- If `∃ i, 2 * voteCount ω i < T`, then `W_T(ω) ≥ Q^{-T}`
    have hmarkov_pt : ∀ ω : Ω,
        (if ∃ i : Fin M₀, 2 * voteCount ω i < T then (1 : ℝ) else 0) * ((2 : ℝ) ^ (-(ν : ℤ))) ^ T ≤
          ∑ i : Fin M₀, w ω T i := by
      intro ω
      by_cases hex : ∃ i : Fin M₀, 2 * voteCount ω i < T
      · rw [ite_eq_left hex, one_mul]
        obtain ⟨i₀, hi₀⟩ := hex
        have hw_nn : ∀ i : Fin M₀, 0 ≤ w ω T i := fun i => pow_nonneg hQ_inv2_pos.le _
        have hsingle : w ω T i₀ ≤ ∑ i : Fin M₀, w ω T i :=
          Finset.single_le_sum (fun i _ => hw_nn i) (Finset.mem_univ i₀)
        have hcard_eq : (Finset.univ.filter fun s : Fin T => s.val < T ∧ spec.voted ω s i₀ = true).card =
            voteCount ω i₀ := by
          dsimp [voteCount]; congr 1; ext s; simp
        have hQ_le : ((2 : ℝ) ^ (-(ν : ℤ))) ^ T ≤ w ω T i₀ := by
          dsimp [w]; rw [hcard_eq]
          have h1 : ((2 : ℝ) ^ (-(ν : ℤ))) ^ T = (2 : ℝ) ^ (-((ν * T : ℕ) : ℤ)) := by
            rw [← _root_.zpow_natCast, ← _root_.zpow_mul]; congr 1; push_cast; ring
          have h2 : Q_inv2 ^ voteCount ω i₀ = (2 : ℝ) ^ (-((2 * ν * voteCount ω i₀ : ℕ) : ℤ)) := by
            dsimp only [Q_inv2]
            rw [← _root_.zpow_natCast, ← _root_.zpow_mul,
              show -(2 * (ν : ℤ)) * (voteCount ω i₀ : ℤ) = -((2 * ν * voteCount ω i₀ : ℕ) : ℤ) by
                rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; ring]
          rw [h1, h2]
          have hexp : -((ν * T : ℕ) : ℤ) ≤ -((2 * ν * voteCount ω i₀ : ℕ) : ℤ) := by
            have hlt : 2 * ν * voteCount ω i₀ ≤ ν * T := by
              calc 2 * ν * voteCount ω i₀ = ν * (2 * voteCount ω i₀) := by ring
                _ ≤ ν * T := Nat.mul_le_mul_left ν hi₀.le
            exact neg_le_neg (by exact_mod_cast hlt)
          exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
        exact hQ_le.trans hsingle
      · rw [ite_eq_right hex, zero_mul]
        exact Finset.sum_nonneg fun i _ => pow_nonneg hQ_inv2_pos.le _
    have hmarkov : probEvent spec.μ (fun ω => ∃ i : Fin M₀, 2 * voteCount ω i < T) *
          ((2 : ℝ) ^ (-(ν : ℤ))) ^ T ≤
        (3 * Q_inv2) ^ T * (M₀ : ℝ) := by
      have hexp := probExpect_mono spec.μ hmarkov_pt
      have hlhs : probExpect spec.μ (fun ω =>
          (if ∃ i : Fin M₀, 2 * voteCount ω i < T then (1 : ℝ) else 0) * ((2 : ℝ) ^ (-(ν : ℤ))) ^ T) =
          probEvent spec.μ (fun ω => ∃ i : Fin M₀, 2 * voteCount ω i < T) * ((2 : ℝ) ^ (-(ν : ℤ))) ^ T := by
        rw [probEvent_eq_expect]
        unfold probExpect
        simp_rw [← mul_assoc]
        exact (Finset.sum_mul ..).symm
      rw [hlhs] at hexp
      exact hexp.trans hWT_final
    have hprob_le : probEvent spec.μ (fun ω => ∃ i : Fin M₀, 2 * voteCount ω i < T) ≤
        (M₀ : ℝ) * (3 * (2 : ℝ) ^ (-(ν : ℤ))) ^ T := by
      have hQT_pos : (0 : ℝ) < ((2 : ℝ) ^ (-(ν : ℤ))) ^ T := pow_pos hQ_inv_pos T
      refine le_of_mul_le_mul_right ?_ hQT_pos
      have hrhs : (M₀ : ℝ) * (3 * (2 : ℝ) ^ (-(ν : ℤ))) ^ T * ((2 : ℝ) ^ (-(ν : ℤ))) ^ T =
          (3 * Q_inv2) ^ T * (M₀ : ℝ) := by
        rw [mul_assoc, ← mul_pow, mul_comm (M₀ : ℝ)]
        congr 1; congr 1
        dsimp [Q_inv2]
        rw [mul_assoc, ← _root_.zpow_add₀ (by norm_num)]
        congr 2; ring
      rw [hrhs]; exact hmarkov
    -- Numeric bound: `(3 * 2^(-ν))^T ≤ 2^(-9 J)` since `ν ≥ 4` (`3^4 = 81 < 128 = 2^7`) and `ν * T = 16 J`
    have h3Q_le : (3 * (2 : ℝ) ^ (-(ν : ℤ))) ^ T ≤ (2 : ℝ) ^ (-(9 * (J : ℝ))) := by
      have h3pow : (3 : ℝ) ^ T ≤ (2 : ℝ) ^ (7 * J) := by
        have hT_le : T ≤ 4 * J := by nlinarith
        have h1 : (3 : ℝ) ^ T ≤ (3 : ℝ) ^ (4 * J) := pow_le_pow_right₀ (by norm_num) hT_le
        have h2 : (3 : ℝ) ^ (4 * J) = ((3 : ℝ) ^ 4) ^ J := by rw [pow_mul]
        have h3 : ((3 : ℝ) ^ 4) ^ J ≤ ((2 : ℝ) ^ 7) ^ J :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) J
        have h4 : ((2 : ℝ) ^ 7) ^ J = (2 : ℝ) ^ (7 * J) := by rw [← pow_mul]
        linarith
      have h2Q : ((2 : ℝ) ^ (-(ν : ℤ))) ^ T = (2 : ℝ) ^ (-((16 * J : ℕ) : ℤ)) := by
        rw [← _root_.zpow_natCast, ← _root_.zpow_mul,
          show -(ν : ℤ) * (T : ℤ) = -((ν * T : ℕ) : ℤ) by push_cast; ring, hνT]
      rw [mul_pow, h2Q]
      calc (3 : ℝ) ^ T * (2 : ℝ) ^ (-((16 * J : ℕ) : ℤ))
          ≤ (2 : ℝ) ^ (7 * J) * (2 : ℝ) ^ (-((16 * J : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_right h3pow (by positivity)
        _ = (2 : ℝ) ^ (-((9 * J : ℕ) : ℤ)) := by
            rw [← _root_.zpow_natCast (2 : ℝ) (7 * J), ← _root_.zpow_add₀ (by norm_num)]
            congr 1; push_cast; ring
        _ = (2 : ℝ) ^ (-(9 * (J : ℝ))) := by rw [h2pow_eq (9 * J)]; push_cast; rfl
    have hM_mul : (M₀ : ℝ) * (2 : ℝ) ^ (-(9 * (J : ℝ))) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(8 * (J : ℝ))) := by
      calc (M₀ : ℝ) * (2 : ℝ) ^ (-(9 * (J : ℝ)))
          ≤ ((1 / 2 : ℝ) * (2 : ℝ) ^ J) * (2 : ℝ) ^ (-(9 * (J : ℝ))) :=
            mul_le_mul_of_nonneg_right hM₀_lt.le (by positivity)
        _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (J : ℝ) * (2 : ℝ) ^ (-(9 * (J : ℝ)))) := by
            rw [Real.rpow_natCast]; ring
        _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(8 * (J : ℝ))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
    exact hprob_le.trans ((mul_le_mul_of_nonneg_left h3Q_le (Nat.cast_nonneg M₀)).trans hM_mul)
  -- (2) Wrong-majority subset union bound: `M₀ * 2^T * Q^{-25 T} ≤ (1/2) * 2^{-8 J}`
  have hwrong : probEvent spec.μ (fun ω =>
      ∃ i : Fin M₀, T ≤ 2 * voteCount ω i ∧ voteCount ω i ≤ 2 * wrongCount ω i) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(8 * (J : ℝ))) := by
    -- If `T ≤ 2 * voteCount` and `voteCount ≤ 2 * wrongCount`, then `T / 4 ≤ wrongCount`,
    -- so there exists a subset `S ⊆ Fin T` of size `T / 4` on which label `i` errs every round
    let sub4 : Finset (Finset (Fin T)) := Finset.univ.powersetCard (T / 4)
    have hsub_ev : probEvent spec.μ (fun ω =>
        ∃ i : Fin M₀, T ≤ 2 * voteCount ω i ∧ voteCount ω i ≤ 2 * wrongCount ω i) ≤
        probEvent spec.μ (fun ω => ∃ p ∈ (Finset.univ : Finset (Fin M₀)).product sub4,
          ∀ t ∈ p.2, spec.wrongVote ω t p.1 = true) := by
      refine probEvent_mono spec.μ fun ω ⟨i, hv, hw⟩ => ?_
      have hw_ge : T / 4 ≤ wrongCount ω i := by
        rcases h4T with ⟨q, hq⟩
        omega
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hw_ge
      refine ⟨(i, S), Finset.mem_product.mpr ⟨Finset.mem_univ i,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩⟩, ?_⟩
      intro t ht
      exact (Finset.mem_filter.mp (hS_sub ht)).2
    have hunion := probEvent_biUnion_le spec.μ ((Finset.univ : Finset (Fin M₀)).product sub4)
      (fun (p : Fin M₀ × Finset (Fin T)) (ω : Ω) => ∀ t ∈ p.2, spec.wrongVote ω t p.1 = true)
    have hcard_sub4 : sub4.card ≤ 2 ^ T := by
      have hsub : sub4 ⊆ (Finset.univ : Finset (Fin T)).powerset := fun S hS =>
        Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1
      calc sub4.card ≤ (Finset.univ : Finset (Fin T)).powerset.card := Finset.card_le_card hsub
        _ = 2 ^ T := by simp
    have hsum_le : ∑ p ∈ (Finset.univ : Finset (Fin M₀)).product sub4,
          probEvent spec.μ (fun ω => ∀ t ∈ p.2, spec.wrongVote ω t p.1 = true) ≤
        (M₀ : ℝ) * (2 : ℝ) ^ T * ((2 : ℝ) ^ (-(100 * (ν : ℤ)))) ^ (T / 4) := by
      calc ∑ p ∈ (Finset.univ : Finset (Fin M₀)).product sub4,
            probEvent spec.μ (fun ω => ∀ t ∈ p.2, spec.wrongVote ω t p.1 = true)
          ≤ ∑ _p ∈ (Finset.univ : Finset (Fin M₀)).product sub4,
              ((2 : ℝ) ^ (-(100 * (ν : ℤ)))) ^ (T / 4) := by
            refine Finset.sum_le_sum fun ⟨i, S⟩ hp => ?_
            have hS_card : S.card = T / 4 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
            exact spec.hwrong_subset i S hS_card
        _ = ((M₀ * sub4.card : ℕ) : ℝ) * ((2 : ℝ) ^ (-(100 * (ν : ℤ)))) ^ (T / 4) := by
            simp [Finset.sum_const, Finset.card_product]
        _ ≤ (M₀ : ℝ) * (2 : ℝ) ^ T * ((2 : ℝ) ^ (-(100 * (ν : ℤ)))) ^ (T / 4) := by
            have h1 : ((M₀ * sub4.card : ℕ) : ℝ) ≤ (M₀ : ℝ) * (2 : ℝ) ^ T := by
              push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_sub4) (Nat.cast_nonneg M₀)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
    -- Numeric: `M₀ * 2^T * 2^(-100 ν (T/4)) ≤ (1/2) * 2^J * 2^(4 J) * 2^(-400 J) ≤ (1/2) * 2^(-8 J)`
    have hnum : (M₀ : ℝ) * (2 : ℝ) ^ T * ((2 : ℝ) ^ (-(100 * (ν : ℤ)))) ^ (T / 4) ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(8 * (J : ℝ))) := by
      have hT_le : T ≤ 4 * J := by nlinarith
      have hνT4 : 100 * ν * (T / 4) = 400 * J := by
        rcases h4T with ⟨q, hq⟩
        have hq_div : T / 4 = q := by rw [hq]; omega
        rw [hq_div]; rw [hq] at hνT; linarith
      have h2T : (2 : ℝ) ^ T ≤ (2 : ℝ) ^ (4 * J) := pow_le_pow_right₀ (by norm_num) hT_le
      have hQpow : ((2 : ℝ) ^ (-(100 * (ν : ℤ)))) ^ (T / 4) = (2 : ℝ) ^ (-((400 * J : ℕ) : ℤ)) := by
        rw [← _root_.zpow_natCast, ← _root_.zpow_mul,
          show -(100 * (ν : ℤ)) * ((T / 4 : ℕ) : ℤ) = -((100 * ν * (T / 4) : ℕ) : ℤ) by push_cast; ring, hνT4]
      rw [hQpow]
      calc (M₀ : ℝ) * (2 : ℝ) ^ T * (2 : ℝ) ^ (-((400 * J : ℕ) : ℤ))
          ≤ ((1 / 2 : ℝ) * (2 : ℝ) ^ J) * (2 : ℝ) ^ (4 * J) * (2 : ℝ) ^ (-((400 * J : ℕ) : ℤ)) := by
            have h1 : (M₀ : ℝ) * (2 : ℝ) ^ T ≤ ((1 / 2 : ℝ) * (2 : ℝ) ^ J) * (2 : ℝ) ^ (4 * J) :=
              mul_le_mul hM₀_lt.le h2T (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-((395 * J : ℕ) : ℤ)) := by
            rw [mul_assoc, mul_assoc]
            congr 1
            rw [← mul_assoc, ← pow_add, ← _root_.zpow_natCast (2 : ℝ) (J + 4 * J), ← _root_.zpow_add₀ (by norm_num)]
            congr 1; push_cast; ring
        _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(8 * (J : ℝ))) := by
            rw [h2pow_eq (395 * J)]
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by norm_num)
            push_cast; linarith [show (1 : ℝ) ≤ (J : ℝ) by exact_mod_cast hJ]
    exact hsub_ev.trans (hunion.trans (hsum_le.trans hnum))
  -- (3) Combined conditioned majority failure `≤ 2^{-8 J}`
  have hcomb : probEvent spec.μ (fun ω =>
      ∃ i : Fin M₀, 2 * voteCount ω i < T ∨ voteCount ω i ≤ 2 * wrongCount ω i) ≤
      (2 : ℝ) ^ (-(8 * (J : ℝ))) := by
    have hsplit : probEvent spec.μ (fun ω =>
        ∃ i : Fin M₀, 2 * voteCount ω i < T ∨ voteCount ω i ≤ 2 * wrongCount ω i) ≤
        probEvent spec.μ (fun ω => (∃ i : Fin M₀, 2 * voteCount ω i < T) ∨
          (∃ i : Fin M₀, T ≤ 2 * voteCount ω i ∧ voteCount ω i ≤ 2 * wrongCount ω i)) := by
      refine probEvent_mono spec.μ fun ω ⟨i, hi⟩ => ?_
      by_cases hlt : 2 * voteCount ω i < T
      · exact Or.inl ⟨i, hlt⟩
      · rcases hi with h1 | h2
        · exact Or.inl ⟨i, h1⟩
        · exact Or.inr ⟨i, not_lt.mp hlt, h2⟩
    have hu := probEvent_union_le spec.μ
      (fun ω => ∃ i : Fin M₀, 2 * voteCount ω i < T)
      (fun ω => ∃ i : Fin M₀, T ≤ 2 * voteCount ω i ∧ voteCount ω i ≤ 2 * wrongCount ω i)
    linarith [hsplit, hu, hlow, hwrong]
  -- (4) Explicit `O(ε^{-4} J log(2 + d))` copy cap bound
  exact ⟨hlow, hwrong, hcomb, fun _N _V_J _ε _a _C_N _C_V _d hε ha hCN hCV hN_bd hV_bd hν2_bd =>
    pauliRunCopyCap_bound hνT hε ha hCN hCV hN_bd hV_bd hν2_bd⟩

end WUP.PauliTomography
