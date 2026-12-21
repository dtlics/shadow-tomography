import WUP.GeneralTomography.StructuralSynthesisWork
noncomputable section
namespace WUP.GeneralTomography.RetainedSynth
open WUP.Foundations WUP.BlockEncoding
def skCap (T : ℕ) :=
  ⌈(skSramOverhead:ℝ)*finiteConstC*(16:ℝ)^finitePolyDeg⌉₊ * T^finitePolyDeg


theorem skCap_le {q p T : ℕ} (hq : q ≤ 4) (hp : 1 ≤ p) (hpT : p ≤ T) :
    structuralSKBitOps q p ≤ skCap T := by
  have hq' : (2:ℝ)^q ≤ 16 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hq).trans (by norm_num)
  have hC := finiteConstC_pos
  unfold skCap
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_pow]
  refine (structuralSKBitOps_poly q p hp).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · refine le_trans ?_ (Nat.le_ceil _)
    gcongr
  · gcongr


end WUP.GeneralTomography.RetainedSynth
