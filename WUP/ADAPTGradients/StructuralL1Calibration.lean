import WUP.ADAPTGradients.StructuralL1Core

/-! Calibration reads only scalar fields. Zero rows keep the original norm
bound valid. Grid accuracy below uses the original real rows. -/

namespace WUP.ADAPTGradients
open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

variable {M B_tied w_in : ℕ}

def l1Finite (inp : GradApproxOracleInput M B_tied w_in) :
    GradFiniteInput M B_tied (approxInputFiniteWidth inp) :=
  { approxInputToFinite inp with
    beta_mat_w := fun _ _ => { num := natToWord _ 0, den := natToWord _ 1 } }

noncomputable section

def sL1CalibBits {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in) : ℕ :=
  Nat.clog 2 (Nat.ceil (8192 * inp.A))

def sL1MedReps {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in) : ℕ :=
  Nat.clog 2 (Nat.ceil (4 / inp.delta))

def sL1QftPrec {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in) : ℕ :=
  max 1 (Nat.clog 2 (Nat.ceil (8 * (((2 * sL1MedReps inp + 1) * sL1CalibBits inp + 1 : ℕ) : ℝ) / inp.delta)))

def sL1R (inp : GradApproxOracleInput M B_tied w_in)
    (d : BitWord (sL1CalibBits (l1Finite inp) + 1)) :=
  wordToNat (ramLeastOddAmp (sL1CalibBits (l1Finite inp)) d).val

def sL1ScaleY (inp : GradApproxOracleInput M B_tied w_in)
    (d : BitWord (sL1CalibBits (l1Finite inp) + 1)) :=
  (ramComputeClampedScaleAndY (l1Finite inp) (sL1CalibBits (l1Finite inp)) d (2 * sL1R inp d + 1)
    (calibTrigPrec (sL1CalibBits (l1Finite inp)))).val

def sL1Base (n a_H : ℕ) (inp : GradApproxOracleInput M B_tied w_in) : ℝ :=
  ((n + a_H + M + B_tied + w_in + 10 : ℕ) : ℝ) + inp.beta * inp.L + paperLog (1 / inp.delta)

theorem l1Finite_fields {M B_tied w_in : ℕ}
    (inp : GradApproxOracleInput M B_tied w_in) (hV : inp.Valid) :
    (l1Finite inp).lam = inp.upperLam ∧
    (l1Finite inp).T = inp.T ∧
    (l1Finite inp).eps = inp.eps ∧
    (l1Finite inp).beta = inp.beta ∧
    (l1Finite inp).kappa = inp.kappa ∧
    (l1Finite inp).delta = inp.delta ∧
    (l1Finite inp).tau = inp.tau ∧
    (l1Finite inp).A = inp.A ∧
    (l1Finite inp).L = inp.upperLam * inp.T / inp.eps := by
  obtain ⟨hl, ht, he, hb, hk, hd, hτ, ha, _⟩ := approxInputToFinite_fields inp hV
  exact ⟨hl, ht, he, hb, hk, hd, hτ, ha, by
    change (approxInputToFinite inp).lam * (approxInputToFinite inp).T / (approxInputToFinite inp).eps = _
    rw [hl, ht, he]⟩

lemma l1Finite_valid (inp : GradApproxOracleInput M B_tied w_in) (hV : inp.Valid) :
    (l1Finite inp).Valid := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hn, hd, _⟩ := approxInputToFinite_fields inp hV
  obtain ⟨_, _, _, hb, _, hδ, _⟩ := l1Finite_fields inp hV
  let wf := approxInputFiniteWidth inp
  have hle : w_in ≤ wf := by unfold wf approxInputFiniteWidth; omega
  have hp : ∀ r : RatWord (w_in + 1), 0 < intWordToInt r.num → 0 < wordToNat r.den →
      0 < intWordToInt (resizeRatWord wf r).num ∧ 0 < wordToNat (resizeRatWord wf r).den := by
    intro r hr hs
    exact ⟨(intWordToInt_wireSignExtend hle r.num).symm ▸ hr,
      (wordToNat_wireResize_of_le (show w_in + 1 ≤ wf + 1 by omega) r.den).symm ▸ hs⟩
  have hT := hp inp.T_w hV.T_num_pos hV.T_den_pos
  have heps := hp inp.eps_w hV.eps_num_pos hV.eps_den_pos
  have hbeta := hp inp.beta_w hV.beta_num_pos hV.beta_den_pos
  have hkappa := hp inp.kappa_w hV.kappa_num_pos hV.kappa_den_pos
  have hdelta := hp inp.delta_w hV.delta_num_pos hV.delta_den_pos
  have h1 : wordToNat (natToWord (wf + 1) 1) = 1 :=
    wordToNat_natToWord_of_lt (by rw [pow_succ]; have := Nat.two_pow_pos wf; omega)
  refine ⟨hn, hd, hT.1, hT.2, heps.1, heps.2, hbeta.1, hbeta.2, hkappa.1, hkappa.2,
    hdelta.1, hdelta.2, fun _ _ => Nat.zero_lt_one.trans_le h1.ge, by rw [hb]; exact hV.beta_ge1,
    by rw [hδ]; exact hV.delta_lt_half, ?_⟩
  intro b
  have h0 : intWordToInt (natToWord (wf + 1) 0) = 0 := by
    have hz : wordToNat (natToWord (wf + 1) 0) = 0 := wordToNat_natToWord_of_lt (Nat.two_pow_pos _)
    rw [intWordToInt_eq_nat_of_lt_half (w := wf) _ (by rw [hz]; exact Nat.two_pow_pos _), hz]
    rfl
  have he : ∀ j, (l1Finite inp).betaMat b j = 0 := by
    intro j
    change (intWordToInt (natToWord (wf + 1) 0) : ℝ) / _ = 0
    simp [h0]
  simp only [he, abs_zero, Finset.sum_const_zero, hb]
  exact hV.beta_pos.le

theorem l1Finite_cont_tied_grid_bias_le {n M B_tied w_in : ℕ}
    (inp : GradApproxOracleInput M B_tied w_in) (hV : inp.Valid)
    (H H₀ : HermitianMat (QubitVec n) ℂ) (hH₀ : ‖H₀.mat‖ ≤ inp.kappa)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (ψ : Ket (QubitVec n))
    (hΔ_le : vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) ≤ inp.lam)
    (b : Fin B_tied) :
    |contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ) b -
      contGridTiedTarget H H₀ Q inp.betaMat inp.T (contGridBits (l1Finite inp)) (MState.pure ψ) b| ≤
      inp.eps / 8 := by
  let m_grid := contGridBits (l1Finite inp)
  let N := 2 ^ m_grid
  have hN : 0 < N := Nat.two_pow_pos m_grid
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hΛ := (approx_upperLam_bounds inp hV).1
  have hΛp := lt_of_lt_of_le hV.lam_pos hΛ
  have hΔ' := hΔ_le.trans hΛ
  have hN_def : N = 2 ^ Nat.clog 2 (max 1 (Nat.ceil (16 * inp.beta * inp.T ^ 2 * inp.upperLam * inp.kappa / inp.eps))) := by
    obtain ⟨hl, ht, he, hb, hk, _⟩ := l1Finite_fields inp hV
    unfold N m_grid contGridBits
    rw [hl, ht, he, hb, hk]
  have hN_ge : 16 * inp.beta * inp.T ^ 2 * inp.upperLam * inp.kappa / inp.eps ≤ (N : ℝ) := by
    have hpow : max 1 (Nat.ceil (16 * inp.beta * inp.T ^ 2 * inp.upperLam * inp.kappa / inp.eps)) ≤ N :=
      by rw [hN_def]; exact Nat.le_pow_clog (by norm_num) _
    have h1 : (Nat.ceil (16 * inp.beta * inp.T ^ 2 * inp.upperLam * inp.kappa / inp.eps) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (le_max_right 1 _).trans hpow
    exact (Nat.le_ceil _).trans h1
  unfold contTiedTarget contGridTiedTarget
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin M,
      |inp.betaMat b j *
          (∫ s in (0 : ℝ)..inp.T, gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (inp.T - s)) (Q j))) -
        inp.betaMat b j *
          (inp.T * probExpect (finUniformDist N hN)
            (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (contGridSuffix H₀ inp.T m_grid i) (Q j))))| ≤
      |inp.betaMat b j| * (2 * inp.T ^ 2 * inp.upperLam * inp.kappa / (N : ℝ)) := by
    intro j
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hgb := continuous_suffix_grid_bias_le H H₀ (Q j) (hQ j) ψ hV.T_pos hN
    refine hgb.trans ?_
    refine div_le_div_of_nonneg_right ?_ hNR.le
    have hΔ0 := vecNorm_nonneg ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)
    have hT2 : 0 ≤ 2 * inp.T ^ 2 := by have := hV.T_pos; positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΔ' hT2) hH₀ (norm_nonneg _)
      (mul_nonneg hT2 hΛp.le)
  calc |∑ j : Fin M, (inp.betaMat b j *
          (∫ s in (0 : ℝ)..inp.T, gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (inp.T - s)) (Q j))) -
        inp.betaMat b j *
          (inp.T * probExpect (finUniformDist N hN)
            (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (contGridSuffix H₀ inp.T m_grid i) (Q j)))))|
      ≤ ∑ j : Fin M, |inp.betaMat b j *
          (∫ s in (0 : ℝ)..inp.T, gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (inp.T - s)) (Q j))) -
        inp.betaMat b j *
          (inp.T * probExpect (finUniformDist N hN)
            (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (contGridSuffix H₀ inp.T m_grid i) (Q j))))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin M, |inp.betaMat b j| * (2 * inp.T ^ 2 * inp.upperLam * inp.kappa / (N : ℝ)) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j : Fin M, |inp.betaMat b j|) * (2 * inp.T ^ 2 * inp.upperLam * inp.kappa / (N : ℝ)) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ inp.beta * (2 * inp.T ^ 2 * inp.upperLam * inp.kappa / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (hV.beta_row b)
          (by have := hV.T_pos; have := hΛp; have := hV.kappa_pos; positivity)
    _ ≤ inp.eps / 8 := by
        rw [← mul_div_assoc, div_le_div_iff₀ hNR (by norm_num : (0 : ℝ) < 8)]
        have hmul := (div_le_iff₀ hV.eps_pos).mp hN_ge
        linarith

namespace L1Calibration

private lemma nat_le_two_pow (k : ℕ) : k ≤ 2 ^ k := (Nat.lt_two_pow_self (n := k)).le

private lemma real_le_two_pow_ceil (x : ℝ) : x ≤ (2 : ℝ) ^ (Nat.ceil x) := by
  refine (Nat.le_ceil x).trans ?_
  exact_mod_cast nat_le_two_pow (Nat.ceil x)

private lemma clog_max_ceil_le_of_le_pow {a : ℕ} {u : ℝ} {K : ℕ}
    (ha : a ≤ 2 ^ K) (hu : u ≤ (2 : ℝ) ^ K) :
    Nat.clog 2 (max a (Nat.ceil u)) ≤ K := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  refine max_le ha (Nat.ceil_le.mpr ?_)
  exact_mod_cast hu

private lemma clog_nat_le_self (k : ℕ) : Nat.clog 2 k ≤ k := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  exact nat_le_two_pow k

/-- Unified parameter & Stage 1 bounds in terms of `S_base` (`4 ≤ S_base`). -/
lemma param_bounds {M B_tied w_in : ℕ}
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid)
    {S_base : ℝ} (hS_ge4 : 4 ≤ S_base)
    (hw_S : (w_in : ℝ) ≤ S_base) (hM_S : (M : ℝ) ≤ S_base)
    (h1βL_S : 1 + inp.beta * inp.L ≤ S_base)
    (hδ_S : paperLog (1 / inp.delta) ≤ S_base) :
    let m_grid := contGridBits inp
    let s_out := contOutPrec inp
    let m_bits := Nat.clog 2 (Nat.ceil (8192 * inp.A))
    let k_med := Nat.clog 2 (Nat.ceil (4 / inp.delta))
    let p_qft := max 1 (Nat.clog 2 (Nat.ceil (8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / inp.delta)))
    (m_grid : ℝ) ≤ 5 * S_base ∧
    (s_out : ℝ) ≤ 5 * S_base ∧
    (m_bits : ℝ) ≤ 5 * S_base ∧
    ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * S_base ∧
    (p_qft : ℝ) ≤ 6 * S_base ∧
    (((2 * k_med + 1) * m_bits : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) ≤ inp.delta / 8 := by
  intro m_grid s_out m_bits k_med p_qft
  have hS0 : 0 ≤ S_base := by linarith
  have hS1 : 1 ≤ S_base := by linarith
  have hS_pow : S_base ≤ (2 : ℝ) ^ (Nat.ceil S_base) := real_le_two_pow_ceil S_base
  have hSc_le : (Nat.ceil S_base : ℝ) ≤ S_base + 1 := (Nat.ceil_lt_add_one hS0).le
  have hA_le2S : inp.A ≤ 2 * S_base := by rw [hV.A_eq]; linarith
  have h1δ_pow : 1 / inp.delta ≤ (2 : ℝ) ^ (Nat.ceil S_base) := by
    have hpos : (0 : ℝ) < 1 / inp.delta := by have := hV.delta_pos; positivity
    have h1 : 1 / inp.delta = (2 : ℝ) ^ (Real.logb 2 (1 / inp.delta)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
    have h2 : (2 : ℝ) ^ (Real.logb 2 (1 / inp.delta)) ≤ (2 : ℝ) ^ (Nat.ceil S_base : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((logb_two_le_paperLog (1 / inp.delta)).trans (hδ_S.trans (Nat.le_ceil S_base)))
    rw [Real.rpow_natCast] at h2
    exact h1.le.trans h2
  -- 1. `contGridBits inp ≤ 5 * S_base`
  have hmg : (m_grid : ℝ) ≤ 5 * S_base := by
    have hval : 16 * inp.beta * inp.T ^ 2 * inp.lam * inp.kappa / inp.eps ≤
        (2 : ℝ) ^ (4 + Nat.ceil S_base + 2 * w_in) := by
      have heq : 16 * inp.beta * inp.T ^ 2 * inp.lam * inp.kappa / inp.eps =
          8 * inp.A * inp.T * inp.kappa := by
        rw [hV.A_eq]; unfold GradFiniteInput.L; field_simp [hV.eps_pos.ne']; ring
      rw [heq]
      calc 8 * inp.A * inp.T * inp.kappa
          ≤ 8 * (2 * S_base) * (2 : ℝ) ^ w_in * (2 : ℝ) ^ w_in := by
            have hT := hV.T_lt_pow.le
            have hκ := hV.kappa_lt_pow.le
            have := hV.A_pos.le; have := hV.T_pos.le; have := hV.kappa_pos.le
            gcongr
        _ = (2 : ℝ) ^ 4 * S_base * (2 : ℝ) ^ (2 * w_in) := by
            rw [show (2 : ℝ) ^ (2 * w_in) = (2 : ℝ) ^ w_in * (2 : ℝ) ^ w_in by rw [two_mul, pow_add]]; ring
        _ ≤ (2 : ℝ) ^ 4 * (2 : ℝ) ^ (Nat.ceil S_base) * (2 : ℝ) ^ (2 * w_in) := by gcongr
        _ = (2 : ℝ) ^ (4 + Nat.ceil S_base + 2 * w_in) := by rw [pow_add, pow_add]
    have hcl : m_grid ≤ 4 + Nat.ceil S_base + 2 * w_in :=
      clog_max_ceil_le_of_le_pow (Nat.one_le_pow _ 2 (by norm_num)) hval
    have hclR : (m_grid : ℝ) ≤ 4 + (Nat.ceil S_base : ℝ) + 2 * (w_in : ℝ) := by exact_mod_cast hcl
    linarith
  -- 2. `contOutPrec inp ≤ 5 * S_base`
  have hsout : (s_out : ℝ) ≤ 5 * S_base := by
    have hval : 8 * (M : ℝ) * (2 * inp.beta * inp.T * inp.lam + 2) / inp.eps ≤
        (2 : ℝ) ^ (6 + 2 * Nat.ceil S_base + w_in) := by
      have heq : 8 * (M : ℝ) * (2 * inp.beta * inp.T * inp.lam + 2) / inp.eps =
          8 * (M : ℝ) * (inp.A + 2 * inp.eps⁻¹) := by
        rw [hV.A_eq]; unfold GradFiniteInput.L; field_simp [hV.eps_pos.ne']
      rw [heq]
      have hA_pow : inp.A ≤ 2 * (2 : ℝ) ^ (Nat.ceil S_base) := by linarith
      have he_pow : 2 * inp.eps⁻¹ ≤ 4 * (2 : ℝ) ^ w_in := by
        have h1 := hV.inv_eps_lt_pow.le; rw [pow_succ'] at h1; linarith
      have hsum : inp.A + 2 * inp.eps⁻¹ ≤ 6 * (2 : ℝ) ^ (Nat.ceil S_base + w_in) := by
        have h1 : (2 : ℝ) ^ (Nat.ceil S_base) ≤ (2 : ℝ) ^ (Nat.ceil S_base + w_in) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (2 : ℝ) ^ w_in ≤ (2 : ℝ) ^ (Nat.ceil S_base + w_in) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      calc 8 * (M : ℝ) * (inp.A + 2 * inp.eps⁻¹)
          ≤ 8 * (2 : ℝ) ^ (Nat.ceil S_base) * (6 * (2 : ℝ) ^ (Nat.ceil S_base + w_in)) := by
            have hMp : (M : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil S_base) := hM_S.trans hS_pow
            have := hV.A_pos.le; have := hV.eps_pos.le
            gcongr
        _ = 48 * (2 : ℝ) ^ (2 * Nat.ceil S_base + w_in) := by
            rw [show 2 * Nat.ceil S_base + w_in = Nat.ceil S_base + (Nat.ceil S_base + w_in) by omega,
              pow_add]; ring
        _ ≤ (2 : ℝ) ^ 6 * (2 : ℝ) ^ (2 * Nat.ceil S_base + w_in) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (6 + 2 * Nat.ceil S_base + w_in) := by
            rw [← pow_add]; congr 1; omega
    have hcl : s_out ≤ 6 + 2 * Nat.ceil S_base + w_in :=
      clog_max_ceil_le_of_le_pow
        ((by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) (by omega))) hval
    have hclR : (s_out : ℝ) ≤ 6 + 2 * (Nat.ceil S_base : ℝ) + (w_in : ℝ) := by exact_mod_cast hcl
    linarith
  -- 3. `m_bits ≤ 5 * S_base`
  have hmb : (m_bits : ℝ) ≤ 5 * S_base := by
    have hval : 8192 * inp.A ≤ (2 : ℝ) ^ (14 + Nat.ceil S_base) := by
      rw [pow_add]; norm_num; linarith
    have hcl : m_bits ≤ 14 + Nat.ceil S_base := by
      rw [Nat.clog_le_iff_le_pow (by norm_num)]
      exact Nat.ceil_le.mpr (by exact_mod_cast hval)
    have hclR : (m_bits : ℝ) ≤ 14 + (Nat.ceil S_base : ℝ) := by exact_mod_cast hcl
    linarith
  -- 4. `2 * k_med + 1 ≤ 11 * S_base` (and sharper `≤ 4 * S_base` for `p_qft`)
  have hkmed_4 : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 4 * S_base := by
    have hval : 4 / inp.delta ≤ (2 : ℝ) ^ (2 + Nat.ceil S_base) := by
      rw [pow_add]; norm_num; rw [show 4 / inp.delta = 4 * (1 / inp.delta) by ring]; linarith
    have hcl : k_med ≤ 2 + Nat.ceil S_base := by
      rw [Nat.clog_le_iff_le_pow (by norm_num)]
      exact Nat.ceil_le.mpr (by exact_mod_cast hval)
    have hclR : (k_med : ℝ) ≤ 2 + (Nat.ceil S_base : ℝ) := by exact_mod_cast hcl
    push_cast; linarith
  have hkmed : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * S_base := by linarith
  -- 5. `p_qft ≤ 6 * S_base`
  have hpq : (p_qft : ℝ) ≤ 6 * S_base := by
    have hval : 8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / inp.delta ≤
        (2 : ℝ) ^ (8 + 3 * Nat.ceil S_base) := by
      have hprod : (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) ≤ 21 * S_base ^ 2 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        have h1 := mul_le_mul hkmed_4 hmb (Nat.cast_nonneg _) (by positivity)
        nlinarith
      have hS2 : S_base ^ 2 ≤ (2 : ℝ) ^ (2 * Nat.ceil S_base) := by
        rw [two_mul, pow_add, sq]; exact mul_le_mul hS_pow hS_pow hS0 (by positivity)
      calc 8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / inp.delta
          = 8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) * (1 / inp.delta) := by ring
        _ ≤ 8 * (21 * (2 : ℝ) ^ (2 * Nat.ceil S_base)) * (2 : ℝ) ^ (Nat.ceil S_base) := by
            have := hV.delta_pos.le
            have h21 : (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) ≤ 21 * (2 : ℝ) ^ (2 * Nat.ceil S_base) :=
              hprod.trans (by linarith)
            gcongr
        _ = 168 * (2 : ℝ) ^ (3 * Nat.ceil S_base) := by
            rw [show 3 * Nat.ceil S_base = 2 * Nat.ceil S_base + Nat.ceil S_base by omega, pow_add]; ring
        _ ≤ (2 : ℝ) ^ 8 * (2 : ℝ) ^ (3 * Nat.ceil S_base) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (8 + 3 * Nat.ceil S_base) := by rw [pow_add]
    have hcl : p_qft ≤ 8 + 3 * Nat.ceil S_base := by
      dsimp only [p_qft]
      refine max_le (by omega) ?_
      rw [Nat.clog_le_iff_le_pow (by norm_num)]
      exact Nat.ceil_le.mpr (by exact_mod_cast hval)
    have hclR : (p_qft : ℝ) ≤ 8 + 3 * (Nat.ceil S_base : ℝ) := by exact_mod_cast hcl
    linarith
  -- 6. Stage 1 SK TV error `≤ δ / 8`
  have htv : (((2 * k_med + 1) * m_bits : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) ≤ inp.delta / 8 := by
    have hpow_le : (Nat.ceil (8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / inp.delta) : ℝ) ≤ (2 : ℝ) ^ p_qft := by
      have h1 : Nat.ceil (8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / inp.delta) ≤ 2 ^ p_qft :=
        (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))
      exact_mod_cast h1
    have hge : 8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / inp.delta ≤ (2 : ℝ) ^ p_qft :=
      (Nat.le_ceil _).trans hpow_le
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
    have hmul := (div_le_iff₀ hV.delta_pos).mp hge
    have hlt : (((2 * k_med + 1) * m_bits : ℕ) : ℝ) ≤ (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    nlinarith [hV.delta_pos]
  exact ⟨hmg, hsout, hmb, hkmed, hpq, htv⟩

lemma beta_prec (inp : GradApproxOracleInput M B_tied w_in) (hV : inp.Valid) :
    approxInputBetaPrec inp ≤ 6 * w_in + Nat.clog 2 (max 2 M) + 28 := by
  have hp_lam_le := (approx_upperLam_bounds inp hV).2.2.2
  set p_lam := approxInputLamPrec inp
  set q_Λ := approxInputUpperLamNum inp
  let num := 32 * M * wordToNat inp.T_w.num * q_Λ * wordToNat inp.eps_w.den
  let den := max 1 (wordToNat inp.T_w.den * 2 ^ p_lam * wordToNat inp.eps_w.num)
  have hden_pos : 0 < den := le_max_left 1 _
  have hqΛ_le : q_Λ ≤ 2 ^ (w_in + p_lam + 2) := by
    have herr := (abs_le.mp (hV.lamApprox_err p_lam)).2
    have h1 : (inp.lamApprox p_lam : ℝ) ≤ inp.lam * (2 : ℝ) ^ p_lam + 1 := by
      have h2p : (0 : ℝ) < (2 : ℝ) ^ p_lam := by positivity
      have := (sub_le_iff_le_add.mp herr)
      have hmul := mul_le_mul_of_nonneg_right this h2p.le
      rw [div_mul_cancel₀ _ h2p.ne', add_mul, one_div, inv_mul_cancel₀ h2p.ne'] at hmul
      linarith
    have h2 : (q_Λ : ℝ) ≤ (2 : ℝ) ^ w_in * (2 : ℝ) ^ p_lam + 2 := by
      dsimp only [q_Λ, approxInputUpperLamNum]; push_cast
      have hmul := mul_le_mul_of_nonneg_right hV.lam_le_pow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ p_lam)
      linarith
    have h3 : (2 : ℝ) ^ w_in * (2 : ℝ) ^ p_lam + 2 ≤ (2 : ℝ) ^ (w_in + p_lam + 2) := by
      rw [← pow_add]
      have hpow4 : (2 : ℝ) ^ (w_in + p_lam + 2) = 4 * (2 : ℝ) ^ (w_in + p_lam) := by
        rw [pow_add]; norm_num; ring
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (w_in + p_lam) := one_le_pow₀ (by norm_num)
      linarith
    have h4 : (q_Λ : ℝ) ≤ ((2 ^ (w_in + p_lam + 2) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h4
  have hM_le : M ≤ 2 ^ Nat.clog 2 (max 2 M) :=
    (le_max_right 2 M).trans (Nat.le_pow_clog (by norm_num) (max 2 M))
  have ht_lt : wordToNat inp.T_w.num < 2 ^ (w_in + 1) := wordToNat_lt _
  have he_lt : wordToNat inp.eps_w.den < 2 ^ (w_in + 1) := wordToNat_lt _
  have hnum_le : num ≤ 2 ^ (6 * w_in + Nat.clog 2 (max 2 M) + 27) := by
    have h1 : M * wordToNat inp.T_w.num * q_Λ * wordToNat inp.eps_w.den ≤
        2 ^ Nat.clog 2 (max 2 M) * 2 ^ (w_in + 1) * 2 ^ (w_in + p_lam + 2) * 2 ^ (w_in + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_le ht_lt.le) hqΛ_le) he_lt.le
    calc num = 32 * (M * wordToNat inp.T_w.num * q_Λ * wordToNat inp.eps_w.den) := by dsimp only [num]; ring
      _ ≤ 2 ^ 5 * (2 ^ Nat.clog 2 (max 2 M) * 2 ^ (w_in + 1) * 2 ^ (w_in + p_lam + 2) * 2 ^ (w_in + 1)) :=
          Nat.mul_le_mul_left 32 h1
      _ = 2 ^ (5 + Nat.clog 2 (max 2 M) + (w_in + 1) + (w_in + p_lam + 2) + (w_in + 1)) := by
          simp only [← pow_add, Nat.add_assoc]
      _ ≤ 2 ^ (6 * w_in + Nat.clog 2 (max 2 M) + 27) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdiv_le : (num + den - 1) / den ≤ num := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hden_pos).mpr
    rw [Nat.succ_mul]
    have h := Nat.mul_le_mul_left num hden_pos
    omega
  refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
  change max 4 ((num + den - 1) / den) ≤ 2 ^ (6 * w_in + Nat.clog 2 (max 2 M) + 28)
  refine max_le (by calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (6 * w_in + Nat.clog 2 (max 2 M) + 28) := Nat.pow_le_pow_right (by norm_num) (by omega)) ?_
  exact hdiv_le.trans (hnum_le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
end L1Calibration

lemma sL1Base_spec (n a_H : ℕ) (inp : GradApproxOracleInput M B_tied w_in) (hV : inp.Valid) :
    let S := 64 * sL1Base n a_H inp
    4 ≤ S ∧ ((n + a_H : ℕ) : ℝ) ≤ S ∧ (approxInputFiniteWidth inp : ℝ) ≤ S ∧
      (M : ℝ) ≤ S ∧ (B_tied : ℝ) ≤ S ∧ 1 + (l1Finite inp).beta * (l1Finite inp).L ≤ S ∧
      paperLog (1 / inp.delta) ≤ S := by
  have hw : approxInputFiniteWidth inp ≤ 10 * w_in + M + 48 := by
    unfold approxInputFiniteWidth
    have := (approx_upperLam_bounds inp hV).2.2.2
    have := L1Calibration.beta_prec inp hV
    have := L1Calibration.clog_nat_le_self (max 2 M)
    omega
  have hw' : (approxInputFiniteWidth inp : ℝ) ≤ 10 * w_in + M + 48 := by exact_mod_cast hw
  have hlog := paperLog_pos (1 / inp.delta)
  have hL : 0 < inp.beta * inp.L := mul_pos hV.beta_pos (div_pos (mul_pos hV.lam_pos hV.T_pos) hV.eps_pos)
  have hbd : (l1Finite inp).beta * (l1Finite inp).L ≤ 2 * (inp.beta * inp.L) + 1 := by
    have he := (l1Finite_valid inp hV).A_eq
    rw [(l1Finite_fields inp hV).2.2.2.2.2.2.2.1] at he
    by_cases hg : 1 < inp.A
    · linarith [(approx_A_le_four_beta_L inp hV hg).2]
    · linarith
  dsimp only [sL1Base]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [Nat.cast_nonneg (α := ℝ) n,
    Nat.cast_nonneg (α := ℝ) a_H, Nat.cast_nonneg (α := ℝ) M,
    Nat.cast_nonneg (α := ℝ) B_tied, Nat.cast_nonneg (α := ℝ) w_in]

theorem sL1_params (n a_H : ℕ) (inp : GradApproxOracleInput M B_tied w_in) (hV : inp.Valid) :
    let S := 64 * sL1Base n a_H inp
    let f := l1Finite inp
    let m := sL1CalibBits f
    let k := sL1MedReps f
    let p := sL1QftPrec f
    (contGridBits f : ℝ) ≤ 5 * S ∧ (contOutPrec f : ℝ) ≤ 5 * S ∧ (m : ℝ) ≤ 5 * S ∧
    ((2 * k + 1 : ℕ) : ℝ) ≤ 11 * S ∧ (p : ℝ) ≤ 6 * S ∧
    (((2 * k + 1) * m : ℕ) : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) ≤ inp.delta / 8 := by
  obtain ⟨h4, _, hw, hM, _, hL, hd⟩ := sL1Base_spec n a_H inp hV
  have hδ := (l1Finite_fields inp hV).2.2.2.2.2.1
  rw [← hδ] at hd ⊢
  exact L1Calibration.param_bounds _ (l1Finite_valid inp hV) h4 hw hM hL hd

theorem sL1R_le (n a_H : ℕ) (inp : GradApproxOracleInput M B_tied w_in) (hV : inp.Valid)
    (d : BitWord (sL1CalibBits (l1Finite inp) + 1)) :
    (sL1R inp d : ℝ) ≤ 1100000 * (64 * sL1Base n a_H inp) := by
  let m_bits := sL1CalibBits (l1Finite inp)
  let S_base := 64 * sL1Base n a_H inp
  have hS_ge4 : 4 ≤ S_base := (sL1Base_spec n a_H inp hV).1
  have hA_le2S : (l1Finite inp).A ≤ 2 * S_base := by
    rw [(l1Finite_valid inp hV).A_eq]
    linarith [(sL1Base_spec n a_H inp hV).2.2.2.2.2.1]
  have hV' := l1Finite_valid inp hV
  have hle : 2 ^ m_bits ≤ 2 * Nat.ceil (8192 * (l1Finite inp).A) := by
      unfold m_bits sL1CalibBits
      by_cases h1 : Nat.ceil (8192 * (l1Finite inp).A) = 1
      · rw [h1]; norm_num
      · have hpos : 1 ≤ Nat.ceil (8192 * (l1Finite inp).A) := Nat.one_le_iff_ne_zero.mpr
          (Nat.ceil_pos.mpr (by have := hV'.A_pos; positivity)).ne'
        have hgt : 1 < Nat.ceil (8192 * (l1Finite inp).A) := by omega
        have hc_pos : 1 ≤ Nat.clog 2 (Nat.ceil (8192 * (l1Finite inp).A)) := Nat.clog_pos (by norm_num) hgt
        have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hgt
        rw [Nat.pred_eq_sub_one] at hlt
        have heq : 2 ^ Nat.clog 2 (Nat.ceil (8192 * (l1Finite inp).A)) =
            2 * 2 ^ (Nat.clog 2 (Nat.ceil (8192 * (l1Finite inp).A)) - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
  have hleR : ((2 ^ m_bits : ℕ) : ℝ) ≤ 2 * (Nat.ceil (8192 * (l1Finite inp).A) : ℝ) := by exact_mod_cast hle
  have hcl : (Nat.ceil (8192 * (l1Finite inp).A) : ℝ) ≤ 8192 * (l1Finite inp).A + 1 := (Nat.ceil_lt_add_one (by have := hV'.A_pos; positivity)).le

  have hr : sL1R inp d < 2 ^ (m_bits + 5) := wordToNat_lt _
  rw [pow_add] at hr
  have hr' : (sL1R inp d : ℝ) ≤ ((2 ^ m_bits : ℕ) : ℝ) * 32 := by exact_mod_cast hr.le
  change _ ≤ 1100000 * S_base
  linarith

lemma L1Calibration.widths {m_bits w k : ℕ} {S_base : ℝ} (hS_ge4 : 4 ≤ S_base)
    (hw_S : (w : ℝ) ≤ S_base) (hm_bd : (m_bits : ℝ) ≤ 5 * S_base)
    (hk : k + 1 ≤ 2 ^ (m_bits + 6)) :
    let S_trig := calibTrigPrec m_bits
    let W_f := calibScaleWidthPred w m_bits k S_trig
    (W_f : ℝ) ≤ 77 * S_base ∧ (calibYWidth w m_bits k S_trig : ℝ) ≤ 83 * S_base := by
  intro S_trig W_f
  have hStrig_bd : (S_trig : ℝ) ≤ 16 * S_base := by
    dsimp only [S_trig, calibTrigPrec]; push_cast; linarith
  have hWcr_bd : (calibRatioWidth m_bits k S_trig : ℝ) ≤ 54 * S_base := by
    unfold calibRatioWidth
    have hcl : (Nat.clog 2 (k + 1) : ℝ) ≤ 7 * S_base := by
      have h1 : Nat.clog 2 (k + 1) ≤ m_bits + 6 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hk
      have h2 : (Nat.clog 2 (k + 1) : ℝ) ≤ (m_bits : ℝ) + 6 := by exact_mod_cast h1
      linarith
    have htW : (trigWordWidth S_trig S_trig : ℝ) ≤ 54 * S_base := by
      unfold trigWordWidth; push_cast; linarith
    have hsW : ((sinWordWidth S_trig S_trig + 2 : ℕ) : ℝ) ≤ 54 * S_base := by
      unfold sinWordWidth; push_cast; linarith
    rw [Nat.cast_max, Nat.cast_max]
    exact max_le htW (max_le hsW (by push_cast; linarith))
  have hWfp_bd : (W_f : ℝ) ≤ 77 * S_base := by
    dsimp only [W_f, calibScaleWidthPred]; push_cast; linarith
  have hWy_bd : (calibYWidth w m_bits k S_trig : ℝ) ≤ 83 * S_base := by
    unfold calibYWidth calibScaleWidth
    have hWfp' : (calibScaleWidthPred w m_bits k S_trig : ℝ) ≤ 77 * S_base := hWfp_bd
    push_cast; linarith
  exact ⟨hWfp_bd, hWy_bd⟩

theorem sL1ScaleWidth_le (n a_H : ℕ) (inp : GradApproxOracleInput M B_tied w_in) (hV : inp.Valid)
    (d : BitWord (sL1CalibBits (l1Finite inp) + 1)) :
    let m := sL1CalibBits (l1Finite inp)
    (calibScaleWidthPred (approxInputFiniteWidth inp) m (2 * sL1R inp d + 1) (calibTrigPrec m) : ℝ)
      ≤ 10000000 * (64 * sL1Base n a_H inp) := by
  intro m
  obtain ⟨h4, _, hw, _⟩ := sL1Base_spec n a_H inp hV
  have hm := (sL1_params n a_H inp hV).2.2.1
  have hr : sL1R inp d < 2 ^ (m + 5) := wordToNat_lt _
  have hk : 2 * sL1R inp d + 1 + 1 ≤ 2 ^ (m + 6) := by rw [pow_succ]; omega
  exact (L1Calibration.widths h4 hw hm hk).1.trans (by linarith)

end
end WUP.ADAPTGradients
