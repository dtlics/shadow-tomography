import WUP.ADAPTGradients.StructuralPathCount
import WUP.GeneralTomography.CompiledFresh

/-! Even calibration failure yields a bounded, polynomial length list. -/
namespace WUP.ADAPTGradients.PathCount
open L1 WUP.Foundations WUP.GeneralTomography
noncomputable section
set_option maxHeartbeats 1000000
variable {w M n b : ℕ} {a : GradApproxOracleInput 0 0 w}

def decode (a : GradApproxOracleInput 0 0 w) (q : Pilot n b) (τ : q.Transcript) : Med a :=
  if q.runStage1 then natToWord _ (wordToNat (ramFoldedMedian q.m_bits q.k_med τ.1).val)
  else zeroWord _

theorem decode_eq (hv : a.Valid) {δ : ℝ} (hδ : a.delta = δ / 4) (M : ℕ) :
    ∀ τ : (pilot n b a).Transcript,
      (select a M (decode a (pilot n b a) τ)).val = target M δ (max 1 ((pilot n b a).output τ)) := by
  unfold pilot
  by_cases ha : 1 < a.A
  · rw [ite_eq_left ha]
    intro τ
    have he : decode a (pilotActive n b a) τ = median a τ.1 := by
      change natToWord _ (wordToNat (median a τ.1)) = _
      exact natToWord_wordToNat _
    rw [he]
    exact select_eq hv M hδ _
  · rw [ite_eq_right ha]
    intro τ
    rw [select_eq hv M hδ,StructuralTwoStageProtocol.constZero_output]
    change target M δ (max 1 (1 + 2 * a.A * uMed a (zeroWord _) / a.beta)) = _
    simp [uMed,wordToNat_zeroWord]

theorem pilot_cap (hv : a.Valid) :
    ∀ τ : (pilot n b a).Transcript, max 1 ((pilot n b a).output τ) ≤ 1+16*a.L := by
  have hl := hv.L_pos
  unfold pilot
  by_cases ha : 1 < a.A
  · rw [ite_eq_left ha]
    intro τ
    let d := median a τ.1
    have hu : uMed a d ≤ 2 := by
      rw [uMed,div_le_iff₀ (by positivity),mul_comm,← pow_succ]
      exact_mod_cast (wordToNat_lt d).le
    have hb := hv.beta_pos
    change max 1 (1 + 2*a.A*uMed a d / a.beta) ≤ _
    refine max_le (by linarith) (add_le_add le_rfl ((div_le_iff₀ hb).mpr ?_))
    linarith only [(approx_A_le_four_beta_L a hv ha).2,
      mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ a.A)]
  · rw [ite_eq_right ha]
    intro τ
    rw [StructuralTwoStageProtocol.constZero_output,max_self]
    linarith

def budget (M : ℕ) (δ y : ℝ) :=
  1 + 6912*y^2*paperLog (4*(M:ℝ)/(δ/2))

lemma target_bound (hM : 2 ≤ M) {δ y : ℝ} (hd : 0 < δ) (hu : δ < 1/2) :
    (target M δ y : ℝ) ≤ budget M δ y := by
  have h : 2 ≤ 4*(M:ℝ)/(δ/2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [show (2:ℝ) ≤ M by exact_mod_cast hM]
  have hlog := nat_clog2_ceil_le_three_paperLog h
  unfold target budget
  rw [Nat.cast_max,Nat.cast_one]
  have hp := paperLog_pos (4*(M:ℝ)/(δ/2))
  refine max_le (le_add_of_nonneg_right (by positivity)) ?_
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hlog (sq_nonneg y)]

lemma pilot_budget (hv : a.Valid) (hM : 2 ≤ M) {δ : ℝ} (hδ : a.delta = δ / 4)
    (hu : δ < 1/2) (τ : (pilot n b a).Transcript) :
    (target M δ (max 1 ((pilot n b a).output τ)) : ℝ) ≤ budget M δ (1+16*a.L) := by
  have h : 0 < δ := by linarith [hv.delta_pos]
  refine le_trans ?_ (target_bound hM h hu)
  apply Nat.cast_le.mpr
  unfold target
  have hx := pilot_cap hv τ
  gcongr

end
end WUP.ADAPTGradients.PathCount
