import WUP.ADAPTGradients.StructuralPathSamples

/-! Finite signed coefficients for the path estimator. Each nonzero entry is
    ±3/K. Its dyadic numerator uses a single integer division. -/
namespace WUP.ADAPTGradients
noncomputable section
open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000

variable {n M K w : ℕ} {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
    {r : Fin M → ℝ} {δ_a : ℝ} (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (b : ℕ) (draws : PathSamples M K)

lemma pathSign_exact (j : Fin M) (bc : (Fin (M - 1 - j.val) → Fin 4) × Bool) :
    finitePathSign4 ap hr_lo hr_hi b j bc = 1 ∨ finitePathSign4 ap hr_lo hr_hi b j bc = -1 := by
  have hs : ∀ (k : ℕ) (hk : j.val + 1 + k ≤ M) (a : Fin k → Fin 4),
      let st := finitePathEval4 ap hr_lo hr_hi b j k hk a
      st.sign = 1 ∨ st.sign = -1 := by
    intro k
    induction k with
    | zero => intro hk a; exact Or.inl rfl
    | succ k ih =>
      intro hk a
      let ℓ : Fin M := ⟨j.val + 1 + k, by omega⟩
      let a' : Fin k → Fin 4 := fun i => a ⟨i.val, by omega⟩
      let st := finitePathEval4 ap hr_lo hr_hi b j k (by omega) a'
      have hs : st.sign = 1 ∨ st.sign = -1 := ih _ a'
      change (finitePathStep4 ap hr_lo hr_hi b ℓ (a ⟨k, by omega⟩) st).sign = 1 ∨
        (finitePathStep4 ap hr_lo hr_hi b ℓ (a ⟨k, by omega⟩) st).sign = -1
      unfold finitePathStep4
      by_cases hcomm : pauliSymplectic (Q ℓ) st.pauli = 0
      · simpa [hcomm] using hs
      · simp only [hcomm, ↓reduceIte]
        have hanti : pauliSymplectic (Q ℓ) st.pauli = 1 := by
          generalize hz : pauliSymplectic (Q ℓ) st.pauli = z at hcomm ⊢
          fin_cases z
          · exact (hcomm rfl).elim
          · rfl
        have has := (pauliAntiSign_spec hanti).1
        generalize hd : a ⟨k, by omega⟩ = d
        fin_cases d
        · rcases hs with h1' | h1' <;> simp [h1']
        · rcases hs with h1' | h1' <;> simp [h1']
        · rcases hs with h1' | h1' <;> rcases has with h2' | h2'
          · left; change _ * _ = 1; rw [h1', h2']; norm_num
          · right; change _ * _ = -1; rw [h1', h2']; norm_num
          · right; change _ * _ = -1; rw [h1', h2']; norm_num
          · left; change _ * _ = 1; rw [h1', h2']; norm_num
        · rcases hs with h1' | h1' <;> rcases has with h2' | h2'
          · right; change -(_ * _) = -1; rw [h1', h2']; norm_num
          · left; change -(_ * _) = 1; rw [h1', h2']; norm_num
          · left; change -(_ * _) = 1; rw [h1', h2']; norm_num
          · right; change -(_ * _) = -1; rw [h1', h2']; norm_num
  have hsg := hs (M - 1 - j.val) (by omega) bc.1
  unfold finitePathSign4
  rcases hsg with hp | hp <;> cases bc.2 <;> simp [hp]

def pathRoundedCoeff (p : ℕ) (j : Fin M) (idx : Fin (M * K)) : ℤ :=
  let jq := (finProdFinEquiv : (Fin M × Fin K) ≃ Fin (M * K)).symm idx
  let z : ℤ := ((3 * 2 ^ p / K : ℕ) : ℤ)
  if jq.1 = j then
    if finitePathSign4 ap hr_lo hr_hi b jq.1 (draws jq.1 jq.2) = 1 then z else -z
  else 0

lemma pathRoundedCoeff_err (hK : 1 ≤ K) (p : ℕ) (j : Fin M) (idx : Fin (M * K)) :
    |(pathRoundedCoeff ap hr_lo hr_hi b draws p j idx : ℝ) / 2 ^ p -
      pathSampleCoeffs ap hr_lo hr_hi b draws j idx| ≤ 1 / (2 : ℝ) ^ p := by
  let z : ℕ := 3 * 2 ^ p / K
  have hlo : (z : ℝ) * K ≤ 3 * 2 ^ p := by
    exact_mod_cast Nat.div_mul_le_self (3 * 2 ^ p) K
  have hhi : 3 * (2 : ℝ) ^ p < ((z : ℝ) + 1) * K := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self z)
  have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have he : |(z : ℝ) / 2 ^ p - (K : ℝ)⁻¹ * 3| ≤ 1 / (2 : ℝ) ^ p := by
    rw [abs_le]
    constructor <;> field_simp <;> linarith
  let jq := (finProdFinEquiv : (Fin M × Fin K) ≃ Fin (M * K)).symm idx
  change |((if jq.1 = j then
      if finitePathSign4 ap hr_lo hr_hi b jq.1 (draws jq.1 jq.2) = 1 then (z : ℤ) else -(z : ℤ)
      else 0 : ℤ) : ℝ) / 2 ^ p -
    (if jq.1 = j then (K : ℝ)⁻¹ * (3 * finitePathSign4 ap hr_lo hr_hi b jq.1 (draws jq.1 jq.2)) else 0)| ≤ _
  by_cases hj : jq.1 = j
  · rw [ite_eq_left hj, ite_eq_left hj]
    rcases pathSign_exact ap hr_lo hr_hi b jq.1 (draws jq.1 jq.2) with hs | hs
    · simpa [hs] using he
    · rw [hs]
      norm_num
      rw [← abs_neg] at he
      convert he using 2 <;> ring
  · simp [hj]


/-- Only the scalar data and the normalization oracle are read from the
    template. Path signs and the integer divisor determine every tied row.
    The cost allowance adds quadratic long division on the numerator width. -/
def pathInput (base : GradApproxOracleInput 0 0 w) : GradApproxOracleInput (M * K) M w where
  lam := base.lam
  betaMat := pathSampleCoeffs ap hr_lo hr_hi b draws
  T_w := base.T_w
  eps_w := base.eps_w
  beta_w := base.beta_w
  kappa_w := base.kappa_w
  delta_w := base.delta_w
  lamApprox := base.lamApprox
  betaApprox := pathRoundedCoeff ap hr_lo hr_hi b draws
  oracleBitOps := fun p => base.oracleBitOps p + 64 * (w + p + 1)^2

lemma pathInput_valid (base : GradApproxOracleInput 0 0 w)
    (hv : base.Valid) (hb : 6 ≤ base.beta) (hK : 1 ≤ K)
    (hrow : ∀ j, ∑ i, |pathSampleCoeffs ap hr_lo hr_hi b draws j i| ≤ 6) :
    (pathInput ap hr_lo hr_hi b draws base).Valid := by
  refine ⟨hv.lam_pos, hv.lam_le_pow, hv.T_num_pos, hv.T_den_pos, hv.eps_num_pos,
    hv.eps_den_pos, hv.beta_num_pos, hv.beta_den_pos, hv.kappa_num_pos, hv.kappa_den_pos,
    hv.delta_num_pos, hv.delta_den_pos, hv.beta_ge1, hv.delta_lt_half,
    fun j => (hrow j).trans hb, hv.lamApprox_err, pathRoundedCoeff_err ap hr_lo hr_hi b draws hK, ?_⟩
  obtain ⟨C,d,hC,hop⟩ := hv.oracle_poly
  refine ⟨C + 64, max d 2, by positivity, fun p => ?_⟩
  let a : ℝ := ((w + p + 1 : ℕ) : ℝ)
  have ha : 1 ≤ a := by unfold a; exact_mod_cast (show 1 ≤ w + p + 1 by omega)
  change ((base.oracleBitOps p + 64 * (w + p + 1)^2 : ℕ) : ℝ) ≤ (C + 64) * a ^ max d 2
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, add_mul]
  exact add_le_add ((hop p).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ha (le_max_left _ _)) hC.le))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (le_max_right _ _)) (by norm_num))

end
end WUP.ADAPTGradients
