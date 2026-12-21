import WUP.ADAPTGradients.StructuralSweepProtocol
import WUP.ADAPTGradients.StructuralSweepShift

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations WUP.GeneralTomography WUP.BlockEncoding
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator
open WUP.Foundations.CostedBatchProtocol
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024

private lemma sweep_b_runs_bound {m : ℕ} {δ : ℝ} (hm : 2 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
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
private lemma sweep_row_err_le {m : ℕ} (β_row : Fin m → ℝ) (est truev g : Fin m → ℝ)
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

/-- Structural retained run with its actual work, plus exact shifted-state
pullback and median amplification. The outer layer claims quantum gates only. -/
def SweepGradientResult {R m n T_H B_tied : ℕ} (fsk : FiniteSynthSpec) (S : ℕ)
    (W : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|)
    (β_mat : Fin B_tied → Fin m → ℝ) (β ε δ : ℝ) : Prop :=
  let H : HermitianMat (QubitVec n) ℂ := h0 • 1 + ∑ l : Fin T_H, c l • pauliHerm (P_H l)
  let lamH : ℝ := ∑ l : Fin T_H, |c l|
  let η := min 1 (1 / (2 * β * (lamH / ε)))
  let k := Nat.ceil (4 * Real.logb 2 (1 / (δ / 2)) / paperLog (m : ℝ))
  let b_runs := 2*k+1
  let cap := sweepRunWork fsk (n+1) m S η
  SweepShiftCost c P_H ∧ ∃ (B : ℕ) (P : CostedBatchProtocol (QubitVec (n+1)) (Fin (peelingLevels η) → PeelingSigns m) B),
    StructuralRetainedRun (ε := η) P ∧
    (∀ t : P.Transcript, (transcriptWork t : ℝ) ≤ cap) ∧
    (B : ℝ) ≤ retainedBatchCoeff * paperLog m ^ 4 / η ^ 2 ∧
    (b_runs : ℝ) ≤ 11 + 8 * Real.logb 2 (1 / δ) / paperLog (m : ℝ) ∧
    let A := costedMedianAmp k P (medianPostBitOps m (peelingLevels η) b_runs)
    let post := fun (raw : Fin m → ℝ) (b : Fin B_tied) => ∑ l : Fin m, β_mat b l * (lamH * raw l)
    let F := costedPullbackProtocol (revShiftJointDist c hlam) (revShiftFlagIso c P_H)
      (revShiftFlagIso_isometry c P_H) post (8 * n + 5) 0 0 0 A
    (∀ τ : F.Transcript, (transcriptCopies τ : ℝ) ≤
      (b_runs : ℝ) * (retainedCopyCoeff * paperLog m ^ 5 / η ^ 2)) ∧
    (∀ τ : F.Transcript, (transcriptGates τ : ℝ) ≤
      (b_runs : ℝ) * cap + (transcriptCopies τ : ℝ) * ((8 * n + 5 : ℕ) : ℝ)) ∧
    ∀ ρ : MState (QubitVec n),
      1 - δ / 2 ≤ probEvent (F.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
        ∀ b : Fin B_tied, |transcriptOut τ b -
          ∑ l : Fin m, β_mat b l * gradDir H ρ (unitaryConjHerm (W (gap l)) (pauliHerm (Q l)))| ≤ ε)

theorem sweepGradientResult_of_run {R m n T_H B_tied : ℕ} (fsk : FiniteSynthSpec) (S : ℕ)
    (hm : 2 ≤ m) (W : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|)
    (β_mat : Fin B_tied → Fin m → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ l : Fin m, |β_mat b l| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hrun : let η := min 1 (1 / (2 * β * ((∑ l : Fin T_H, |c l|) / ε)))
            RetainedOneBounds fsk S (fun l => liftFlagHerm (negYFlagOp
              (unitaryConjHerm (W (gap l)) (pauliHerm (Q l))))) η
              (fun _ P => StructuralRetainedRun (ε := η) P ∧
                ∀ τ : P.Transcript, (transcriptWork τ : ℝ) ≤ sweepRunWork fsk (n+1) m S η ∧
                  (transcriptGates τ : ℝ) ≤ sweepRunWork fsk (n+1) m S η)) :
    SweepGradientResult fsk S W gap Q h0 c P_H hlam β_mat β ε δ := by
  unfold SweepGradientResult
  intro H lamH ε_eff k_med b_runs W_one_cap
  obtain ⟨B_r, _, _, P_one, hB_r, hC_one, _, _, _, _, _, _, hfail_one, hphys, hcap⟩ := hrun
  let J := peelingLevels ε_eff
  let O : Fin m → HermitianMat (QubitVec (n + 1)) ℂ := fun l =>
    liftFlagHerm (negYFlagOp (unitaryConjHerm (W (gap l)) (pauliHerm (Q l))))
  let P_amp : CostedBatchProtocol (QubitVec (n + 1)) (Fin m → ℝ) B_r :=
    costedMedianAmp k_med P_one (medianPostBitOps m J b_runs)
  let postTied : (Fin m → ℝ) → Fin B_tied → ℝ := fun raw b =>
    ∑ l : Fin m, β_mat b l * (lamH * raw l)
  let P_final : CostedBatchProtocol (QubitVec n) (Fin B_tied → ℝ) B_r :=
    costedPullbackProtocol (revShiftJointDist c hlam) (revShiftFlagIso c P_H)
      (revShiftFlagIso_isometry c P_H) postTied (8 * n + 5) 0 0 0 P_amp
  refine ⟨sweepShiftCost c P_H, B_r, P_one, hphys, fun t => (hcap t).1, hB_r, (sweep_b_runs_bound hm hδ0 hδ1).1, ?_, ?_, ?_⟩
  · intro τ
    obtain ⟨τ₀, hcp, _, _, _, _⟩ := costedPullbackProtocol_resources _ _ _ _ _ _ _ _ P_amp τ
    rw [hcp]
    exact costedMedianAmp_copies_real_le k_med P_one (medianPostBitOps m J b_runs) hC_one τ₀
  · -- Executed Clifford+T gates `≤ b_runs * singleRunGatesCap + N(τ) * (8 n + 5)`
    intro τ
    obtain ⟨τ₀, hcp, hgt, _, _, _⟩ := costedPullbackProtocol_resources _ _ _ _ _ _ _ _ P_amp τ
    rw [hgt, ← hcp, Nat.cast_add, Nat.cast_mul]
    have hg1 : ∀ t : P_one.Transcript, (transcriptGates t : ℝ) ≤ W_one_cap := fun t => (hcap t).2
    have hg_amp := costedMedianAmp_gates_real_le k_med P_one (medianPostBitOps m J b_runs) hg1 τ₀
    linarith only [hg_amp]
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
      (fun l => σ.exp_val (O l)) (P_one.protocolLaw σ) (hfail_one σ)
      (by simp only [tvDist, sub_self, abs_zero, Finset.sum_const_zero, mul_zero]; positivity)
    have hgood := probEvent_compl_of_fail_le _ (fun τ => CostedBatchProtocol.transcriptOut τ)
      (fun l => σ.exp_val (O l)) hfail
    refine hgood.trans (probEvent_mono _ fun τ hτ b => ?_)
    have hexp_eq : ∀ l : Fin m, lamH * σ.exp_val (O l) =
        gradDir H ρ (unitaryConjHerm (W (gap l)) (pauliHerm (Q l))) := fun l => by
      dsimp only [σ, O, H, lamH]
      rw [liftFlagState_exp_val, (direct_reverse_shift_identity h0 c P_H hlam ρ).2.1]
      field_simp [hlam.ne']
    exact sweep_row_err_le (β_mat b) (CostedBatchProtocol.transcriptOut τ)
      (fun l => σ.exp_val (O l)) (fun l => gradDir H ρ (unitaryConjHerm (W (gap l)) (pauliHerm (Q l))))
      hlam hβ hε (hβ_row b) hexp_eq (fun l => (hτ l).trans (min_le_right _ _))

end WUP.ADAPTGradients
end


