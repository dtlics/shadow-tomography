import WUP.GeneralTomography.StructuralPiApprox
import WUP.GeneralTomography.StructuralFiniteScales
import WUP.GeneralTomography.StructuralFinitePhaseCoupling
import WUP.GeneralTomography.StructuralFiniteSamplerSpec

open WUP.Foundations WUP.BlockEncoding
namespace WUP.GeneralTomography

def phaseOffset {D : ℕ} (y : Fin D) : ℕ := if 2*y.val < D then 0 else D
def phaseU (K : ℕ) {D : ℕ} (y : Fin D) := 2*piNum (16*K)*y.val
def phaseV (K : ℕ) {D : ℕ} (y : Fin D) := 2*piNum (16*K)*phaseOffset y
def phaseDen (K D : ℕ) := piDen (16*K)*D
noncomputable def finitePhase (K D : ℕ) (y : Fin D) : ℝ :=
  ((phaseU K y : ℝ) - phaseV K y) / phaseDen K D

set_option maxHeartbeats 1500000 in
lemma finitePhase_close {K D : ℕ} (hK : 0 < K) (y : Fin D) :
    |finitePhase K D y - wrapAngle (2 * Real.pi * (y.val : ℝ) / (D : ℝ))| ≤
      1 / (4 * Real.sqrt (K : ℝ)) := by
  have hD : 0 < D := Nat.zero_lt_of_lt y.isLt
  have hd : 0 < (D:ℝ) := by positivity
  have hp := Real.pi_pos
  have hy : (y.val:ℝ) < D := by exact_mod_cast y.isLt
  let x := ((y.val:ℝ) - phaseOffset y) / D
  have hx : |x| ≤ 1 := by
    unfold x phaseOffset
    rw [abs_le,le_div_iff₀ hd,div_le_iff₀ hd]
    split <;> push_cast <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) y.val]
  have he : wrapAngle (2 * Real.pi * (y.val:ℝ) / D) = 2 * Real.pi * x := by
    have hlt : 2 * Real.pi * (y.val:ℝ) / D < 2 * Real.pi := by
      rw [div_lt_iff₀ hd]; gcongr
    unfold x phaseOffset
    split
    · rename_i h
      have h' : 2*(y.val:ℝ) < D := by exact_mod_cast h
      rw [wrapAngle_eq_self (by exact le_trans (by linarith : -Real.pi ≤ 0) (by positivity)) (by
        rw [div_lt_iff₀ hd]; nlinarith)]
      push_cast; ring
    · rename_i h
      have h' : (D:ℝ) ≤ 2*y.val := by exact_mod_cast le_of_not_gt h
      have hg : Real.pi ≤ 2 * Real.pi * (y.val:ℝ) / D := by
        rw [le_div_iff₀ hd]; nlinarith
      have hfl : ⌊(2 * Real.pi * (y.val:ℝ) / D + Real.pi) / (2 * Real.pi)⌋ = (1:ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        rw [le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
        constructor <;> linarith
      rw [wrapAngle,hfl]
      push_cast; field_simp
  have hf : finitePhase K D y = 2 * ((piNum (16*K):ℝ) / piDen (16*K)) * x := by
    unfold finitePhase phaseU phaseV phaseDen x
    generalize piNum (16*K) = n
    generalize piDen (16*K) = d
    push_cast; rw [div_mul_eq_div_div]; ring
  rw [he,hf,← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (piApprox_err (16*K) (by positivity)) (by norm_num))
    hx (by positivity) (by positivity)).trans ?_
  have hs : Real.sqrt (K:ℝ) ≤ (K:ℝ) := by
    have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  push_cast; field_simp; linarith

end WUP.GeneralTomography
