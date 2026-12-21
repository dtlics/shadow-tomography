import WUP.LowerBounds.FullScopeClosures

/-! The last implication of I.4 for stopped measurable protocols, uniformly
in the failure probability. The growth estimates adapt GeneralWeyl's
finite-protocol argument, using the smaller pure-state constant throughout. -/

noncomputable section

namespace WUP.LowerBounds
open WUP.Foundations WUP.ADAPTGradients WUP.FermionicPool
open scoped Matrix ComplexOrder BigOperators Matrix.Norms.L2Operator

local instance (l : ℕ) : DecidableEq (GaloisField 2 l) := Classical.decEq _

set_option maxHeartbeats 1600000 in
theorem prop_weyl_polylog_batch_lb_measurable {ν C : ℝ} (hν0 : 0 < ν) (_hν1 : ν < 1)
    (hC : 0 < C) (p : ℕ) :
    ∃ M₀ : ℕ, ∀ (M : ℕ) (ε : ℝ), M₀ ≤ M →
      (M : ℝ) ^ (-((1 - ν) / 2)) ≤ ε → ε ≤ 1 / 4 →
      let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
      let l := Nat.clog 2 (M ^ 6)
      let B := Nat.floor (Real.log R / (360 * ε ^ 2))
      let k := 2 * B
      letI : Nonempty (GaloisField 2 l) := ⟨0⟩
      Real.exp 100 ≤ R ∧
      (ν / 960 : ℝ) * ε⁻¹ ^ 2 * Real.log (M : ℝ) ≤ (B : ℝ) ∧
      ∃ (hl : 0 < l) (cs : Fin M → Fin (4 * k) → GaloisField 2 l),
        (l : ℝ) ≤ 10 * Real.log (M : ℝ) ∧ M ^ 6 ≤ 2 ^ l ∧
        (∀ i : Fin M,
          (realInvolution hl (cs i)).mat = (realInvolution hl (cs i)).matᵀ ∧
          (realInvolution hl (cs i)).mat * (realInvolution hl (cs i)).mat = 1 ∧
          (realInvolution hl (cs i)).trace = 0 ∧
          (∀ x y, ((realInvolution hl (cs i)).mat x y).im = 0) ∧
          ((realInvolutionCircuit hl (cs i)).length : ℝ) ≤ 40 * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ 3 ∧
          (∀ x s', evalRealCircuit (realInvolutionCircuit hl (cs i)) s' (embedClean hl x) =
            if (∀ q : Fin (hornerQubits l k), l ≤ q.val → s' q = false) then
              (realInvolution hl (cs i)).mat ((galoisToBits hl).symm (fun r => s' (hqData l k r))) x
            else 0)) ∧
        (∀ (δ : ℝ), 0 < δ → δ < 1 / 2 →
          ∀ (P : MeasurableAdaptiveProtocol (GaloisField 2 l) (Fin M → ℝ) B),
            (∀ ρ : MState (GaloisField 2 l), P.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ)) →
            (∀ ρ : MState (GaloisField 2 l), P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ)) →
            (∀ ρ : MState (GaloisField 2 l),
              1 - δ ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply ρ)
                {v | ∀ i : Fin M, |v i - ρ.exp_val (realInvolution hl (cs i))| ≤ ε}) →
            C * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ p <
              P.expectedCopies (MState.uniform (d := GaloisField 2 l))) ∧
        (∀ (δ : ℝ), 1 / (M : ℝ) ≤ δ → δ ≤ 1 / 3 →
          ∀ (P : MeasurableAdaptiveProtocol (GaloisField 2 l) (Fin M → ℝ) B),
            (∀ ψ : Ket (GaloisField 2 l), IsRealKet ψ → P.terminatesAS (AdaptiveBatchProtocol.iidSupply (MState.pure ψ))) →
            (∀ ψ : Ket (GaloisField 2 l), IsRealKet ψ → P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply (MState.pure ψ))) →
            (∀ ψ : Ket (GaloisField 2 l), IsRealKet ψ →
              1 - δ ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply (MState.pure ψ))
                {v | ∀ i : Fin M, |v i - (MState.pure ψ).exp_val (realInvolution hl (cs i))| ≤ ε}) →
            C * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ p <
              probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
                (fun s => P.expectedCopies (MState.pure (realNullKet hl s))) ∧
            ∃ ψ : Ket (GaloisField 2 l), IsRealKet ψ ∧
              C * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ p <
                P.expectedCopies (MState.pure ψ)) := by
  have hlogδ_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let T_log : ℝ :=
    max (200 / ν)
      (max (8 / ν ^ 2)
        ((120000000 * C / Real.log 2) * ((Nat.factorial (p + 1) : ℝ) / (ν / 5) ^ (p + 1)) + 1))
  refine ⟨Nat.ceil (Real.exp T_log) + 3, ?_⟩
  intro M ε hM_ge hε_lo hε_hi R l B k
  have hM_ge3 : 3 ≤ M := by omega
  have hM_posR : (0 : ℝ) < M := by positivity
  have hε0 : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos hM_posR _) hε_lo
  have hlogM_ge_T : T_log ≤ Real.log (M : ℝ) := by
    have h1 : Real.exp T_log ≤ (M : ℝ) := by
      have hceil : Real.exp T_log ≤ (Nat.ceil (Real.exp T_log) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp T_log) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show Nat.ceil (Real.exp T_log) ≤ M by omega)
      exact hceil.trans h2
    have hlog := Real.log_le_log (Real.exp_pos T_log) h1
    rwa [Real.log_exp] at hlog
  have hx_ge1 : 200 / ν ≤ Real.log (M : ℝ) := (le_max_left _ _).trans hlogM_ge_T
  have hx_ge2 : 8 / ν ^ 2 ≤ Real.log (M : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hlogM_ge_T
  have hx_ge3 : (120000000 * C / Real.log 2) * ((Nat.factorial (p + 1) : ℝ) / (ν / 5) ^ (p + 1)) <
      Real.log (M : ℝ) := by
    have hle := ((le_max_right _ _).trans (le_max_right _ _)).trans hlogM_ge_T
    linarith only [hle]
  have hlogM_pos : 0 < Real.log (M : ℝ) := lt_of_lt_of_le (by positivity) hx_ge1
  -- Show `R ≥ (M : ℝ) ^ (ν / 2) = Real.exp ((ν / 2) * Real.log M)`:
  have hMε2_ge : (M : ℝ) ^ ν ≤ (M : ℝ) * ε ^ 2 := by
    have hsq : ((M : ℝ) ^ (-((1 - ν) / 2))) ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hM_posR.le _) hε_lo 2
    have hpow : (M : ℝ) * ((M : ℝ) ^ (-((1 - ν) / 2))) ^ 2 = (M : ℝ) ^ ν := by
      rw [Real.rpow_def_of_pos hM_posR, Real.rpow_def_of_pos hM_posR, sq, ← Real.exp_add]
      nth_rw 1 [← Real.exp_log hM_posR]
      rw [← Real.exp_add]; congr 1; ring
    nlinarith only [hsq, hpow, hM_posR]
  have hlog_le_Mnu2 : Real.log (M : ℝ) ≤ (M : ℝ) ^ (ν / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hM_posR]
    have hpow2 := Real.pow_div_factorial_le_exp (Real.log (M : ℝ) * (ν / 2)) (by positivity) 2
    have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [hfac2] at hpow2
    have hsq_ge : Real.log (M : ℝ) ≤ (Real.log (M : ℝ) * (ν / 2)) ^ 2 / 2 := by
      have h1 : (8 : ℝ) ≤ ν ^ 2 * Real.log (M : ℝ) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < ν ^ 2)).mp hx_ge2
        linarith only [this]
      nlinarith only [h1, hlogM_pos]
    exact hsq_ge.trans hpow2
  have hR_ge_exp : Real.exp ((ν / 2) * Real.log (M : ℝ)) ≤ R := by
    have hMnu_eq : (M : ℝ) ^ ν / (M : ℝ) ^ (ν / 2 : ℝ) = Real.exp ((ν / 2) * Real.log (M : ℝ)) := by
      rw [Real.rpow_def_of_pos hM_posR, Real.rpow_def_of_pos hM_posR, ← Real.exp_sub]; congr 1; ring
    rw [← hMnu_eq]
    dsimp only [R]
    exact div_le_div₀ (by positivity) hMε2_ge hlogM_pos hlog_le_Mnu2
  have hR_ge100 : Real.exp 100 ≤ R := by
    have h1 : (100 : ℝ) ≤ (ν / 2) * Real.log (M : ℝ) := by
      have := (div_le_iff₀ hν0).mp hx_ge1
      linarith only [this]
    exact (Real.exp_le_exp.mpr h1).trans hR_ge_exp
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.exp_pos 100) hR_ge100
  have wp := weylParams_bounds hε0 hε_hi hR_ge100
  have hlogR_ge : (ν / 2) * Real.log (M : ℝ) ≤ Real.log R := by
    have hlog := Real.log_le_log (Real.exp_pos _) hR_ge_exp
    rwa [Real.log_exp] at hlog
  have hB_ge : (ν / 960 : ℝ) * ε⁻¹ ^ 2 * Real.log (M : ℝ) ≤ (B : ℝ) := by
    have h1 := wp.B_bounds.1
    have h2 : ((ν / 2) * Real.log (M : ℝ)) / (480 * ε ^ 2) ≤ Real.log R / (480 * ε ^ 2) :=
      div_le_div_of_nonneg_right hlogR_ge (by positivity)
    have h3 : ((ν / 2) * Real.log (M : ℝ)) / (480 * ε ^ 2) = (ν / 960 : ℝ) * ε⁻¹ ^ 2 * Real.log (M : ℝ) := by
      rw [inv_pow]; field_simp [hε0.ne']; ring
    linarith only [h1, h2, h3]
  -- Show `C * (ln M)^p < (1 / 120000000) * R^{2/5} * ln(1 / δ)`:
  have hR25_ge : ((ν / 5) * Real.log (M : ℝ)) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) ≤ R ^ (2 / 5 : ℝ) := by
    have h1 : Real.exp ((ν / 5) * Real.log (M : ℝ)) ≤ R ^ (2 / 5 : ℝ) := by
      rw [Real.rpow_def_of_pos hR_pos]
      exact Real.exp_le_exp.mpr (by linarith only [hlogR_ge])
    exact (Real.pow_div_factorial_le_exp ((ν / 5) * Real.log (M : ℝ)) (by positivity) (p + 1)).trans h1
  have hstrict : C * (Real.log (M : ℝ)) ^ p < (1 / 120000000 : ℝ) * R ^ (2 / 5 : ℝ) * Real.log 2 := by
    have hfac_pos : (0 : ℝ) < (Nat.factorial (p + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hν5_pos : (0 : ℝ) < (ν / 5) ^ (p + 1) := by positivity
    have hstep1 : 120000000 * C / Real.log 2 <
        ((ν / 5) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) * Real.log (M : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hx_ge3 (div_pos hν5_pos hfac_pos)
      have hlhs : ((ν / 5) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) *
          ((120000000 * C / Real.log 2) * ((Nat.factorial (p + 1) : ℝ) / (ν / 5) ^ (p + 1))) =
          120000000 * C / Real.log 2 := by
        field_simp [hfac_pos.ne', hν5_pos.ne']
      rwa [hlhs] at hmul
    have hstep2 : (120000000 * C / Real.log 2) * (Real.log (M : ℝ)) ^ p <
        ((ν / 5) * Real.log (M : ℝ)) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hstep1 (pow_pos hlogM_pos p)
      have hrhs : ((ν / 5) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) * Real.log (M : ℝ) *
          (Real.log (M : ℝ)) ^ p =
          ((ν / 5) * Real.log (M : ℝ)) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) := by
        rw [mul_pow, pow_succ']; ring
      rwa [hrhs] at hmul
    have hstep3 : (120000000 * C / Real.log 2) * (Real.log (M : ℝ)) ^ p < R ^ (2 / 5 : ℝ) :=
      lt_of_lt_of_le hstep2 hR25_ge
    have hmul := mul_lt_mul_of_pos_left hstep3 (by positivity : (0 : ℝ) < (1 / 120000000 : ℝ) * Real.log 2)
    have hlhs : ((1 / 120000000 : ℝ) * Real.log 2) *
        ((120000000 * C / Real.log 2) * (Real.log (M : ℝ)) ^ p) =
        C * (Real.log (M : ℝ)) ^ p := by
      field_simp [hlogδ_pos.ne']
    linarith only [hmul, hlhs]
  have hmul_ε := mul_lt_mul_of_pos_left hstrict (by positivity : (0 : ℝ) < ε⁻¹ ^ 2)
  have hl1 : ε⁻¹ ^ 2 * (C * (Real.log (M : ℝ)) ^ p) = C * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ p := by ring
  have hr1 : ε⁻¹ ^ 2 * ((1 / 120000000 : ℝ) * R ^ (2 / 5 : ℝ) * Real.log 2) =
      (1 / 120000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log 2 := by ring

  have hgap (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1/2) :
      C * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ p <
      (1 / 120000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) := by
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ 1 / δ by rw [le_div_iff₀ hd]; linarith)
    rw [hl1, hr1] at hmul_ε
    exact lt_of_lt_of_le hmul_ε
      (mul_le_mul_of_nonneg_left hlog (by positivity))
  obtain ⟨hl, cs, hw, hsize, hc, hmixed, hpure⟩ := prop_weyl_measurable hε0 hε_hi hR_ge100
  refine ⟨hR_ge100, hB_ge, hl, cs, hw, hsize, hc, ?_, ?_⟩
  · intro δ hd hd' P ht hf hs
    apply (hgap δ hd hd').trans_le
    apply le_trans _ (hmixed δ hd hd' P ht hf hs)
    have hlog : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hd]; linarith)
    gcongr
    norm_num
  · intro δ hd hd' P ht hf hs
    have h := hgap δ (lt_of_lt_of_le (by positivity) hd) (by linarith)
    obtain ⟨havg, ψ, hψ, hwit⟩ := hpure δ hd hd' P ht hf hs
    exact ⟨h.trans_le havg, ψ, hψ, h.trans_le hwit⟩


open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! The small-parameter estimate of I.3 for the entire stopped transcript. -/
private lemma small_parameter_tv {x t : ℝ} (hx : 0 ≤ x) (hs : x ≤ 2)
    (hb : t ≤ x / 2 + (Real.exp (x / 2) - 1)) : t ≤ 3 / 2 * x := by
  have h := exp_sub_one_le_two_mul (u := x / 2) (by positivity) (by linarith)
  linarith

theorem lem_sym_transfer_stopped_transcript_measurable_linear {d Out : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] {B m : ℕ}
    (ρ : MState d)
    (P : MeasurableAdaptiveProtocol d Out B)
    (hterm_sym : P.terminatesAS (symSupply ρ))
    (hterm_pure : ∀ s : d → Bool,
      P.terminatesAS (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)))
    (hcap : ∀ ω : Path P.Ω, P.totalCopies ω ≤ (m : ENNReal))
    (hsmall : (m : ℝ) ^ 2 * ‖ρ.m‖ ≤ 2) :
    sSup {r : ℝ | ∃ E : Set (StoppedTranscript P.Ω), MeasurableStoppedTranscriptSet P E ∧
      r = |probExpect (ProbDistribution.uniform (α := d → Bool))
            (fun s => P.stoppedTranscriptProb (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)) E) -
          P.stoppedTranscriptProb (symSupply ρ) E|} ≤
      3 / 2 * ((m : ℝ) ^ 2 * ‖ρ.m‖) := by
  have hb := (lem_sym_transfer_stopped_transcript_measurable ρ P hterm_sym hterm_pure hcap).2.2
  apply small_parameter_tv (by positivity) hsmall
  exact hb.trans (by apply le_of_eq; ring)

theorem lem_sym_transfer_real_stopped_transcript_measurable_linear {d Out : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] {B m : ℕ}
    (ρ : MState d) (hreal : IsRealMatrix ρ.m)
    (P : MeasurableAdaptiveProtocol d Out B)
    (hterm_sym : P.terminatesAS (symSupply ρ))
    (hterm_pure : ∀ s : d → Bool,
      P.terminatesAS (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))))
    (hcap : ∀ ω : Path P.Ω, P.totalCopies ω ≤ (m : ENNReal))
    (hsmall : (m : ℝ) ^ 2 * ‖ρ.m‖ ≤ 2) :
    sSup {r : ℝ | ∃ E : Set (StoppedTranscript P.Ω), MeasurableStoppedTranscriptSet P E ∧
      r = |probExpect (ProbDistribution.uniform (α := d → Bool))
            (fun s => P.stoppedTranscriptProb (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))) E) -
          P.stoppedTranscriptProb (symSupply ρ) E|} ≤
      3 / 2 * ((m : ℝ) ^ 2 * ‖ρ.m‖) := by
  have hb := (lem_sym_transfer_real_stopped_transcript_measurable ρ hreal P hterm_sym hterm_pure hcap).2.2.2
  apply small_parameter_tv (by positivity) hsmall
  exact hb.trans (by apply le_of_eq; ring)

end WUP.LowerBounds
