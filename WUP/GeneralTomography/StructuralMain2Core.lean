import WUP.GeneralTomography.StructuralAmplification
import WUP.GeneralTomography.CliffordTGadgets

/-!
# Resource conversion for the retained branch of Theorem 2

The one-run certificate is kept as a predicate on the very protocol being
repeated. In particular the batch parameter cannot change at amplification.
-/

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations CostedBatchProtocol

def retainedRunCost (fsk : FiniteSynthSpec) (n M S : ℕ) (η : ℝ) : ℝ :=
  (2 : ℝ)^540 * max 1 fsk.constC * (2 : ℝ)^(100*fsk.polyDeg) *
    ((M : ℝ)^2 * S / η + (M : ℝ) * n / η^2) *
    paperLog (max 2 ((M : ℝ) * ((n+1 : ℕ) : ℝ) * S / η)) ^ (fsk.polyDeg + 54)

def retainedBatchCoeff : ℝ := 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4
def retainedCopyCoeff : ℝ := 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5

def RetainedOneBounds {n M : ℕ} (fsk : FiniteSynthSpec) (S : ℕ)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (η : ℝ)
    (R : ∀ B, CostedBatchProtocol (QubitVec n) (Fin (peelingLevels η) → PeelingSigns M) B → Prop) : Prop :=
  ∃ (B d a : ℕ) (P : CostedBatchProtocol (QubitVec n) (Fin (peelingLevels η) → PeelingSigns M) B),
    (B : ℝ) ≤ retainedBatchCoeff * paperLog M ^ 4 / η ^ 2 ∧
    (∀ τ : P.Transcript, (transcriptCopies τ : ℝ) ≤ retainedCopyCoeff * paperLog M ^ 5 / η ^ 2) ∧
    (∀ τ : P.Transcript, transcriptPeakQubits τ ≤ d + a) ∧
    (d : ℝ) ≤ 2 ^ 87 * ((n : ℝ) * paperLog M ^ 4 / η ^ 2) ∧
    (a : ℝ) ≤ 2 ^ 181 * ((S : ℝ) + M + paperLog ((M : ℝ) / η)) ∧
    (∀ τ : P.Transcript, (transcriptGates τ : ℝ) ≤ retainedRunCost fsk n M S η) ∧
    (∀ τ : P.Transcript, (transcriptWork τ : ℝ) ≤ retainedRunCost fsk n M S η) ∧
    (∀ τ : P.Transcript, transcriptOracleCalls τ = 0) ∧
    (∀ ρ : MState (QubitVec n), probEvent (P.protocolLaw ρ)
      (fun traj => ∃ i : Fin M, η < |peelingMidAt (peelingLevels η) traj i - ρ.exp_val (O i)|) ≤
        1 / (10 * (M : ℝ)^2)) ∧ R B P

def StructuralRetainedResult {n M : ℕ} (fsk : FiniteSynthSpec) (S : ℕ)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (ε δ : ℝ)
    (R : ∀ B, CostedBatchProtocol (QubitVec n) (Fin (peelingLevels (min ε (1/2))) → PeelingSigns M) B → Prop) :
    Prop :=
  let η := min ε (1/2)
  let G := 11 * paperLog ((M : ℝ) / δ) * retainedRunCost fsk n M S η
  ∃ (B d a : ℕ) (P : CostedBatchProtocol (QubitVec n) (Fin (peelingLevels η) → PeelingSigns M) B),
    R B P ∧
    (B : ℝ) ≤ 4 * retainedBatchCoeff * paperLog M ^ 4 / ε ^ 2 ∧
    (d : ℝ) ≤ 2 ^ 89 * ((n : ℝ) * paperLog M ^ 4 / ε ^ 2) ∧
    (a : ℝ) ≤ 2 ^ 181 * ((S : ℝ) + M + paperLog ((M : ℝ) / η)) ∧
    StructuralAmpResult P O ε δ
      (44 * retainedCopyCoeff * paperLog M ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2)
      G (G + structuralAmpPost M (8 * paperLog ((M : ℝ) / ε)) δ) ((d+a : ℕ) : ℝ)

lemma structural_clamp_sq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    x / min ε (1/2) ^ 2 ≤ 4 * x / ε ^ 2 := by
  have he : 0 < min ε (1/2) := lt_min hε0 (by norm_num)
  have h : ε ≤ 2 * min ε (1/2) := by
    rcases min_choice ε (1/2) with e|e <;> rw [e] <;> linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ x * (2 * min ε (1/2)) ^ 2 := by gcongr
    _ = _ := by ring

theorem structural_retained_amplified {n M S : ℕ} {ε δ : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (fsk : FiniteSynthSpec) (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (R : ∀ B, CostedBatchProtocol (QubitVec n) (Fin (peelingLevels (min ε (1/2))) → PeelingSigns M) B → Prop)
    (hr : RetainedOneBounds fsk S O (min ε (1/2)) R) :
    StructuralRetainedResult fsk S O ε δ R := by
  obtain ⟨B,d,a,P,hb,hc,hq,hd,ha,hg,hw,ho,hf,hR⟩ := hr
  have hL : 0 < paperLog M := zero_lt_one.trans_le (paperLog_ge_one _)
  have hD : 0 < paperLog ((M : ℝ) / δ) := zero_lt_one.trans_le (paperLog_ge_one _)
  have hc' : 0 ≤ retainedCopyCoeff := by unfold retainedCopyCoeff; positivity
  have hb' : 0 ≤ retainedBatchCoeff := by unfold retainedBatchCoeff; positivity
  have hp := structural_amplify hM hδ0 hδ1 (min_le_left ε (1/2)) P O hc hg hw
    (fun τ => Nat.cast_le.mpr (hq τ)) ho (fun ρ => (hf ρ).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [sq_nonneg (M : ℝ)])))
  refine ⟨B,d,a,P,hR,hb.trans ?_,hd.trans ?_,ha,hp.mono ?_ le_rfl
    (add_le_add le_rfl (structuralAmpPost_le hM hε0 hε1)) le_rfl⟩
  · rw [mul_assoc (4 : ℝ)]
    exact structural_clamp_sq hε0 hε1 (by positivity)
  · refine (mul_le_mul_of_nonneg_left (structural_clamp_sq hε0 hε1 (by positivity)) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  · refine (mul_le_mul_of_nonneg_left (structural_clamp_sq hε0 hε1 (by positivity)) (by positivity)).trans ?_
    exact le_of_eq (by field_simp; ring)

end WUP.GeneralTomography
