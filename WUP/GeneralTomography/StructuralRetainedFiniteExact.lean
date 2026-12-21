import WUP.GeneralTomography.StructuralRetainedDurationRAM
import WUP.GeneralTomography.StructuralRetainedCounts
import WUP.GeneralTomography.StructuralFiniteRetainedInput

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

def KeepDuration.PulseOperands (N q B h p_bits : ℕ) {T : ℕ} (c : Fin (2^(T*p_bits)))
    (_j : Fin T) (i num den : ℕ) : Prop :=
  ∃ t : Fin T, t.val = i ∧ num = KeepDuration.values N q B h (gridTupleEquiv T p_bits c) t 4 ∧
    den = KeepDuration.values N q B h (gridTupleEquiv T p_bits c) t 5

theorem h3FiniteRetainedSimInput_exact {n K M B h T P N q a G p_bits p w : ℕ} {Lξ δ b_star : ℝ}
    (Rbar : Fin M → HermitianMat (Fin h → Fin K → QubitVec n) ℂ)
    (hM : 1 ≤ M) (hT : 1 ≤ T) (hq : 2^q ≤ 2*M) (hN : 0 < N) (hNmax : (N:ℝ) ≤ 2^49 * Lξ)
    (hL : 1 ≤ Lξ) (hb : b_star = 32768)
    (hB : 1 ≤ B) (hh : 1 ≤ h) (hw : h3OperandBits T p_bits N q B h ≤ w)
    (hBE : ∀ (ret : Bool) (X Y : ℕ), 0 < X → 0 < Y →
      h3Linear X Y (retainedQ N) B h + h3Quadratic X B h < 2^w →
      FiniteRetainedBE p w a G δ
        ((- (h3ExactAlpha q (retainedQ N) B h ((X:ℝ)/Y) : ℂ)⁻¹) •
          reindexMat (retainedDataEquiv (retainedBatchEquiv B h K n) M P).symm
            (twoBankPulseH B (P := P) (N := N) Rbar ret ((X:ℝ)/Y)).mat))
    (c : Fin (2 ^ (T * p_bits))) (j : Fin T) (i : Fin (j.val+1)) :
    retainedPulse B P N Rbar b_star p_bits c j i = 1 ∨
      ∃ num den : ℕ, KeepDuration.PulseOperands N q B h p_bits c j i.val num den ∧ 0 < num ∧ 0 < den ∧ num < 2^w ∧ den < 2^w ∧ FiniteRetainedSimInput (retainedDataEquiv (retainedBatchEquiv B h K n) M P)
        (retainedPulse B P N Rbar b_star p_bits c j i) (h3Taylor Lξ) a (h3Seg M Lξ) G δ num den p w := by
  have hi : i.val < T := by omega
  unfold retainedPulse
  simp only [dite_eq_left hi]
  let u := gridVec T p_bits c
  let t : Fin T := ⟨i.val,hi⟩
  by_cases hact : keepActive T b_star u t
  · right
    have hu : ∀ l, 0 < u l := fun _ => gridMid_pos p_bits _
    have hu' : ∀ l, u l < 1 := fun _ => gridMid_lt_one p_bits _
    let β := keepBetaRaw T u t.castSucc
    have hβ : 0 < β := keepBetaRaw_pos hu _
    have hβ' : β ≤ 32768 := (keepActive_lt_bstar hT (by linarith : 1 ≤ b_star) hact).le.trans hb.le
    obtain ⟨hcA,hcD⟩ := h3Coeff_lower hB hh
    let α := h3ExactAlpha q (retainedQ N) B h β
    have hα : 0 < α := by
      have : 0 < h3CoeffA B h := by linarith
      have : 0 < h3CoeffD B h := by linarith
      unfold α h3ExactAlpha
      positivity
    have ht : 2 * |keepEffTime T b_star u t * α| ≤ (h3Seg M Lξ:ℝ) := by
      refine le_trans ?_ (h3ExactAlpha_upper hq hNmax hL hβ hβ' hcA hcD)
      unfold keepEffTime
      rw [ite_eq_left hact, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left hα.le (by nlinarith [hu t, hu' t])) (by norm_num)

    let agrid := gridTupleEquiv T p_bits c
    let X := keepBetaNum T p_bits agrid i.val hi.le
    let Y := keepBetaDen T p_bits i.val
    have hX : 0 < X := keepBetaNum_pos _ _ _ _ _
    have hY : 0 < Y := keepBetaDen_pos _ _ _
    have he : β = (X : ℝ)/Y := keepBetaRaw_gridVec_eq_div T p_bits c i.val hi.le
    obtain ⟨hcap,hn,hd⟩ := h3Operands_bound hw hN (agrid t)
      (keepBetaNum_lt_pow T p_bits agrid i.val hi.le) (keepBetaDen_lt_pow T p_bits i.val hi.le)
    have henc := hBE (decide (0 < i.val)) X Y hX hY hcap
    rw [← he] at henc
    obtain ⟨U, hU, hz⟩ := henc
    have hnum : 0 < h3DurationNum (agrid t).val q X Y (retainedQ N) B h := by
      unfold h3DurationNum h3Quadratic
      positivity
    have hden : 0 < h3DurationDen p_bits Y B h := by
      unfold h3DurationDen h3Common
      positivity
    refine ⟨_,_,⟨t,rfl,rfl,rfl⟩,hnum,hden,hn,hd, finiteSimInput_of_encoding _ _ α _ _ _ _ _ _ _ _ _ _
      hnum hden ?_ hα (h3Seg_pos hM hL) ht U hU.unitary ?_ hU⟩
    · change keepEffTime T b_star u t * α = _
      unfold keepEffTime α
      rw [ite_eq_left hact, he]
      exact h3Duration_eq q X (retainedQ N) hY hB hh (agrid t)
    · ext x y
      exact hz x y
  · left
    have hz : keepEffTime T b_star u t = 0 := ite_eq_right hact
    rw [hz, unitaryEvol_zero]

end WUP.GeneralTomography


