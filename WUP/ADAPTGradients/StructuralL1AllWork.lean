import WUP.ADAPTGradients.StructuralL1AllWorkCore
import WUP.ADAPTGradients.StructuralL1Branch
import WUP.ADAPTGradients.StructuralL1Stage1Work

/-! Worst-case polynomial work, including branches with inaccurate calibration. -/
namespace WUP.ADAPTGradients.L1
noncomputable section
open WUP.Foundations
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {M B w : ℕ}

def l1AllConst : ℝ := sL1Stage1Const + Work.branchC l1RawWorkC l1RawDeg
def l1AllDeg : ℕ := max sL1Stage1Deg (Work.branchDeg l1RawDeg)

lemma l1AllConst_ge_one : 1 ≤ l1AllConst :=
  (Work.branchC_ge_one _ l1RawWorkC_ge_one).trans (le_add_of_nonneg_left sL1Stage1Const_nonneg)

private lemma combine {A B U V T O : ℝ} {p q : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 1 ≤ U) (hUV : U ≤ V) (hT : T ≤ B*V^q) :
    A*U^p + O + T ≤ (A+B)*V^(max p q) + O := by
  have hV := hU.trans hUV
  have h₁ : A*U^p ≤ A*V^(max p q) :=
    mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (zero_le_one.trans hU) hUV p).trans
      (pow_le_pow_right₀ hV (le_max_left _ _))) hA
  have h₂ := hT.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hV (le_max_right p q)) hB)
  rw [add_mul]
  linarith

lemma l1AllWork_le (n a : ℕ) (inp : GradApproxOracleInput M B w) (hv : inp.Valid)
    (ha : 1 < inp.A) (d : Med inp) (prepBits : ℕ) :
    let S := 64*sL1Base n a inp + (prepBits : ℝ)
    sL1Stage1Const * (64*sL1Base n a inp)^sL1Stage1Deg + (sL1OracleBits inp : ℝ) +
      (((1 + sL1R inp d * (400 * (1+a+n)+60) + (6*sL1R inp d + 3) + prepBits + 1 : ℕ):ℝ) *
        branchBudget n inp d) ≤ l1AllConst * S ^ l1AllDeg + (sL1OracleBits inp : ℝ) := by
  intro S
  have hU : 1 ≤ 64*sL1Base n a inp := le_trans (by norm_num : (1:ℝ) ≤ 4) (sL1Base_spec n a inp hv).1
  have hUV : 64*sL1Base n a inp ≤ S := le_add_of_nonneg_right (Nat.cast_nonneg _)
  obtain ⟨hx, hz, hf⟩ := Work.input_bounds n a inp hv d (stageY inp d) (stageW inp d) prepBits
    (stage_spec hv ha d).2.2.2.2.2.2 (sL1ScaleWidth_le n a inp hv d)
  have hb := zero_le_one.trans (Work.branchC_ge_one l1RawDeg l1RawWorkC_ge_one)
  refine combine sL1Stage1Const_nonneg hb hU hUV ?_
  have hl := paperLog_pos (1/inp.delta)
  exact Work.cost_le l1RawDeg (hU.trans hUV) l1RawWorkC_ge_one (by positivity) hx
    (by positivity) hz hf

lemma l1EarlyWork_le (n a : ℕ) (inp : GradApproxOracleInput M B w) (hv : inp.Valid)
    (prepBits : ℕ) :
    (sL1Stage1Bits inp : ℝ) ≤ l1AllConst * (64*sL1Base n a inp + (prepBits : ℝ)) ^ l1AllDeg +
      (sL1OracleBits inp : ℝ) := by
  have hU : 1 ≤ 64*sL1Base n a inp := le_trans (by norm_num : (1:ℝ) ≤ 4) (sL1Base_spec n a inp hv).1
  have hUV := le_add_of_nonneg_right (a := 64*sL1Base n a inp) (Nat.cast_nonneg (α := ℝ) prepBits)
  have hb := zero_le_one.trans (Work.branchC_ge_one l1RawDeg l1RawWorkC_ge_one)
  refine le_trans (le_trans (Nat.cast_le.mpr (Nat.le_add_left _ _)) (sL1Stage1Work_le n a inp hv)) ?_
  rw [← add_zero (sL1Stage1Const * _ + _)]
  exact combine sL1Stage1Const_nonneg hb hU hUV
    (mul_nonneg hb (pow_nonneg (zero_le_one.trans (hU.trans hUV)) (Work.branchDeg l1RawDeg)))

end
end WUP.ADAPTGradients.L1
