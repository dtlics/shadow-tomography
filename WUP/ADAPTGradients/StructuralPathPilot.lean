import WUP.ADAPTGradients.StructuralL1Bound

/-! A calibration pilot for choosing the signed path budget. The classical
selector of the table size is separate from the charged calibration run. -/
namespace WUP.ADAPTGradients.L1
noncomputable section
open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 1300000
set_option maxRecDepth 4000

variable {n a w : ℕ} {inp : GradApproxOracleInput 0 0 w}

lemma pilot_lower (hv : inp.Valid) :
    2 * inp.beta * inp.L ≤ inp.A := by
  have h := (approx_upperLam_bounds inp hv).1
  rw [GradApproxOracleInput.A, le_div_iff₀ hv.tau_pos]
  refine le_trans (le_of_eq ?_) h
  unfold GradApproxOracleInput.L GradApproxOracleInput.tau
  field_simp [hv.eps_pos.ne', hv.T_pos.ne', hv.beta_pos.ne']

lemma pilot_scale (hv : inp.Valid) (hb : 6 ≤ inp.beta) (ha : 1 < inp.A)
    {Δ u : ℝ} (hd : 0 ≤ Δ) (hd' : Δ ≤ inp.lam) (_hu : 0 ≤ u)
    (hg : |u - Real.arcsin (Δ / inp.lam) / Real.pi| ≤ 1 / (1024 * inp.A)) :
    let x := max 1 (Δ * inp.T / inp.eps)
    let y := 1 + 2 * inp.A * u / inp.beta
    x ≤ max 1 y ∧ max 1 y ≤ 6*x := by
  intro x y
  have hp := zero_lt_one.trans ha
  have hβ := hv.beta_pos
  let t := Real.arcsin (Δ / inp.lam) / Real.pi
  have h0 := div_nonneg hd hv.lam_pos.le
  have h1 := (div_le_one hv.lam_pos).mpr hd'
  have hθ := Real.arcsin_nonneg.mpr h0
  have ht : 0 ≤ t := div_nonneg hθ Real.pi_pos.le
  have hs := Real.sin_arcsin (show -1 ≤ Δ/inp.lam by linarith) h1
  have hat : Real.pi * t = Real.arcsin (Δ / inp.lam) := mul_div_cancel₀ _ Real.pi_pos.ne'
  have hlo : Δ / inp.lam ≤ 4*t := by
    rw [← hs, ← hat]
    exact (Real.sin_le (mul_nonneg Real.pi_pos.le ht)).trans
      (mul_le_mul_of_nonneg_right Real.pi_lt_four.le ht)
  have hhi : 2*t ≤ Δ / inp.lam := by
    have h := Real.mul_le_sin hθ (Real.arcsin_le_pi_div_two _)
    rw [hs] at h
    refine le_trans (le_of_eq ?_) h
    unfold t
    ring
  have he : |inp.A * (u-t)| ≤ 1 / 1024 := by
    rw [abs_mul, abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_left hg hp.le).trans ?_
    field_simp; exact le_rfl
  have hL := hv.L_pos
  have hx : 1 ≤ x := le_max_left _ _
  have heq : inp.L * (Δ / inp.lam) = Δ * inp.T / inp.eps := by
    unfold GradApproxOracleInput.L
    field_simp [hv.lam_pos.ne']
  have hw := mul_le_mul_of_nonneg_left hlo hL.le
  have hz := mul_le_mul_of_nonneg_left hhi hL.le
  rw [heq] at hw hz
  refine ⟨max_le_max le_rfl ?_, max_le (by linarith) ?_⟩
  · unfold y
    rw [← sub_le_iff_le_add', le_div_iff₀ hβ]
    linarith only [hb, (abs_le.mp he).1, mul_le_mul_of_nonneg_right (pilot_lower hv) ht,
      mul_le_mul_of_nonneg_left hw hβ.le]
  · unfold y
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hβ]
    have hh : Δ * inp.T / inp.eps ≤ x := le_max_right _ _
    linarith only [hb, (abs_le.mp he).2,
      mul_le_mul_of_nonneg_right (approx_A_le_four_beta_L inp hv ha).2 ht,
      mul_le_mul_of_nonneg_left (hz.trans hh) hβ.le,
      mul_le_mul_of_nonneg_left hx hβ.le]

abbrev Pilot (n a : ℕ) :=
  StructuralTwoStageProtocol WUP.GeneralTomography.unconditionalFiniteSynthSpec n a ℝ

def pilotActive (n a : ℕ) (inp : GradApproxOracleInput 0 0 w) : Pilot n a where
  m_bits := sL1CalibBits (l1Finite inp)
  k_med := sL1MedReps (l1Finite inp)
  p_qft := sL1QftPrec (l1Finite inp)
  hp_qft := le_max_left _ _
  runStage1 := true
  isAppend := false
  hrunStage1_false := by simp
  stage1BitOps := sL1Stage1Bits inp
  rOf := fun _ => 0
  batchOf := fun _ => 0
  prepBitOpsPerCopyOf := fun _ => 0
  stage2CostedOf := fun runs =>
    .halt (1 + 2 * inp.A * uMed inp (median inp runs) / inp.beta) 0 0

def pilot (n a : ℕ) (inp : GradApproxOracleInput 0 0 w) : Pilot n a :=
  if 1 < inp.A then pilotActive n a inp else
    StructuralTwoStageProtocol.constZero _ n a false 1 (sL1Stage1Bits inp)

def pilotRate (inp : GradApproxOracleInput 0 0 w) : ℝ :=
  4400000 * inp.beta * inp.L * paperLog (2 / inp.delta)

theorem pilot_worst (n a : ℕ) (hv : inp.Valid) :
    let q := pilot n a inp
    ∀ τ : q.Transcript, (q.actualOracleCalls τ : ℝ) ≤ pilotRate inp ∧
      q.peakLiveQubits τ ≤ 2*(n+1)+a ∧
      (q.actualWork τ : ℝ) ≤ sL1Stage1Const * (64 * sL1Base n a inp)^sL1Stage1Deg +
        (sL1OracleBits inp : ℝ) := by
  unfold pilot
  split
  · rename_i ha
    intro q τ
    have hc : (q.stage2CostedOf τ.1).transcriptCopies τ.2 = 0 := rfl
    have ho : (q.stage2CostedOf τ.1).transcriptOracleCalls τ.2 = 0 := rfl
    have hg : (q.stage2CostedOf τ.1).transcriptGates τ.2 = 0 := rfl
    have hb : (q.stage2CostedOf τ.1).transcriptBitOps τ.2 = 0 := rfl
    have hor : q.actualOracleCalls τ = q.stage1OracleCalls := by
      unfold StructuralTwoStageProtocol.actualOracleCalls
      rw [hc,ho,mul_zero,add_zero,add_zero]
    have hw : q.actualWork τ = q.stage1Gates + q.stage1OracleCalls + q.stage1BitOps := by
      unfold StructuralTwoStageProtocol.actualWork StructuralTwoStageProtocol.actualGates
        StructuralTwoStageProtocol.actualBitOps
      rw [hc,hg,hb,hor,mul_zero,mul_zero,add_zero,add_zero,add_zero,add_zero]
    rw [hor, hw]
    refine ⟨?_, q.peakLiveQubits_le_pair_cap τ (Nat.zero_le _), ?_⟩
    swap
    · exact sL1Stage1Work_le n a inp hv
    obtain ⟨_,_,_,_,_,hδ,_,hA,_⟩ := l1Finite_fields inp hv
    change (((2*sL1MedReps (l1Finite inp) + 1) *
      (2 + 6 * (2^sL1CalibBits (l1Finite inp) - 1)) : ℕ) : ℝ) ≤ _
    dsimp only [sL1CalibBits, sL1MedReps]
    rw [hA,hδ]
    have h := recycled_stage1_oracles_le (M := 2) le_rfl (β := 1) (L := inp.A/2) ha (by ring)
      hv.delta_pos hv.delta_lt_half
    rw [Nat.cast_ofNat] at h
    unfold pilotRate
    exact h.trans (mul_le_mul_of_nonneg_right
      (by linarith only [(approx_A_le_four_beta_L inp hv ha).2]) (paperLog_pos _).le)
  · intro q τ
    refine ⟨?_, q.peakLiveQubits_le_pair_cap τ (Nat.zero_le _), ?_⟩
    · have hb := hv.beta_pos
      have hl := hv.L_pos
      have hh := paperLog_pos (2/inp.delta)
      change ((0 : ℕ) : ℝ) ≤ _
      rw [Nat.cast_zero]
      unfold pilotRate
      positivity
    · unfold q
      rw [StructuralTwoStageProtocol.constZero_actualWork]
      exact (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans (sL1Stage1Work_le n a inp hv)

open scoped Classical in
theorem pilot_active_joint (a : ℕ) (hv : inp.Valid) (hb : 6 ≤ inp.beta) (ha : 1 < inp.A)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : HermitianMat (QubitVec n) ℂ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hBE : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (p : ProbDistribution ι)
    (V : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    let q := pilotActive n a inp
    let ψ := unitaryMulKet U hU (zeroQubitKet n)
    let x := max 1 (residual H ψ * inp.T / inp.eps)
    1 - inp.delta ≤ probEvent (q.runLaw U hU U_H hBE.1 p V hV)
      (fun τ => x ≤ max 1 (q.output τ) ∧ max 1 (q.output τ) ≤ 6*x) := by
  intro q ψ x
  let Δ := residual H ψ
  have hΔ : Δ ≤ inp.lam := (grover_residual_aa_identity H hv.lam_pos U_H hBE ψ).2.1.2.2.1
  let t := Real.arcsin (Δ / inp.lam) / Real.pi
  let Good : Runs inp → Prop := fun runs =>
    |uMed inp (median inp runs) - t| ≤ 1 / (1024 * inp.A)
  obtain ⟨_,_,_,_,_,hδ,_,hA,_⟩ := l1Finite_fields inp hv
  have hvf := l1Finite_valid inp hv
  have haf : 1 < (l1Finite inp).A := by rwa [hA]
  have hp := grover_qpe_calibration H hv.lam_pos haf hvf.delta_pos U_H hBE ψ
  have hfail : probEvent (qpeCalDist U_H hBE.1 q.m_bits q.k_med ψ) (fun runs => ¬ Good runs)
      ≤ inp.delta / 4 := by
    rw [← hδ]
    refine (probEvent_mono _ fun runs hng => ?_).trans hp.2.1
    have hmed_eq := (ramFoldedMedian_val q.m_bits q.k_med runs).2
    change ¬ |(wordToNat (ramFoldedMedian q.m_bits q.k_med runs).val : ℝ) /
      (2 : ℝ) ^ q.m_bits - t| ≤ 1 / (1024 * inp.A) at hng
    rw [hmed_eq, ← hA] at hng
    exact lt_of_not_ge hng
  have hpq := precision hvf
  refine recycled_runLaw_probEvent_ge q U hU U_H hBE.1 p V hV _ hv.delta_pos ?_ (by rw [← hδ]; exact hpq)
  refine recycled_idealLaw_probEvent_ge q rfl U hU U_H hBE.1 p V hV Good _ hfail ?_
  intro runs hg
  rw [probEvent_eq_one_of_forall _ (fun τ => ?_)]
  · linarith [hv.delta_pos]
  · exact pilot_scale hv hb ha (vecNorm_nonneg _) hΔ
      (by unfold uMed; positivity) hg

open scoped Classical in
theorem pilot_joint (a : ℕ) (hv : inp.Valid) (hb : 6 ≤ inp.beta)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : HermitianMat (QubitVec n) ℂ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hBE : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (p : ProbDistribution ι)
    (V : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    let q := pilot n a inp
    let ψ := unitaryMulKet U hU (zeroQubitKet n)
    let x := max 1 (residual H ψ * inp.T / inp.eps)
    1 - inp.delta ≤ probEvent (q.runLaw U hU U_H hBE.1 p V hV)
      (fun τ => x ≤ max 1 (q.output τ) ∧ max 1 (q.output τ) ≤ 6*x) := by
  intro q ψ x
  let Δ := residual H ψ
  have hΔ : Δ ≤ inp.lam := (grover_residual_aa_identity H hv.lam_pos U_H hBE ψ).2.1.2.2.1
  by_cases ha : 1 < inp.A
  · have hq : q = pilotActive n a inp := ite_eq_left ha
    rw [hq]
    exact pilot_active_joint a hv hb ha H U hU U_H hBE p V hV
  · have hq : q = StructuralTwoStageProtocol.constZero _ n a false 1 (sL1Stage1Bits inp) := ite_eq_right ha
    rw [hq]
    have hl : inp.L ≤ 1 := by nlinarith [pilot_lower hv, hv.L_pos]
    have hx : x = 1 := max_eq_left ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hΔ hv.T_pos.le) hv.eps_pos.le).trans hl)
    rw [probEvent_eq_one_of_forall _ (fun τ => ?_)]
    · linarith [hv.delta_pos]
    · rw [StructuralTwoStageProtocol.constZero_output, hx]
      norm_num

end
end WUP.ADAPTGradients.L1
