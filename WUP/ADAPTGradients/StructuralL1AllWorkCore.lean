import WUP.ADAPTGradients.StructuralL1Calibration
import WUP.ADAPTGradients.StructuralL1Controller

/-! Uniform bounds on the common input size, time-grid sampling, and
the cost of a calibrated branch. No success event is needed. -/
namespace WUP.ADAPTGradients.L1
noncomputable section
open WUP.Foundations

set_option maxHeartbeats 1000000
variable {M B w : ℕ}

lemma l1GridBits_le (n a : ℕ) (inp : GradApproxOracleInput M B w) (hv : inp.Valid) :
    (sramDyadicTimeGridBitOps (contGridBits (l1Finite inp)) : ℝ) ≤
      256 * (64 * sL1Base n a inp) ^ 2 := by
  let m := contGridBits (l1Finite inp)
  let S := 64 * sL1Base n a inp
  have hS : 4 ≤ S := (sL1Base_spec n a inp hv).1
  have hm : (m : ℝ) ≤ 5*S := (sL1_params n a inp hv).1
  have hm' : (max 1 m : ℝ) ≤ 5*S := max_le (by linarith) hm
  calc
    _ ≤ (((8*m+4)*max 1 m+m : ℕ) : ℝ) := Nat.cast_le.mpr (sramDyadicTimeGridProg_spec m).2.1
    _ ≤ (8*(5*S)+4)*(5*S)+5*S := by
      push_cast
      have : 0 ≤ S := by linarith
      gcongr
    _ ≤ 256*S^2 := by nlinarith

namespace Work

def branchC (c : ℝ) (d : ℕ) : ℝ :=
  1000000000 * (1000001 * (10000006 + c * 16^d)^4)

def branchDeg (d : ℕ) : ℕ := 2 + (d+1)*4

lemma branchC_ge_one {c : ℝ} (d : ℕ) (hc : 1 ≤ c) : 1 ≤ branchC c d := by
  have h : 1 ≤ 10000006 + c * 16^d := by
    have := mul_nonneg (zero_le_one.trans hc) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) d)
    linarith
  unfold branchC
  linarith [one_le_pow₀ h (n := 4)]

lemma cost_le {S c x z f : ℝ} (d : ℕ)
    (hS : 1 ≤ S) (hc : 1 ≤ c) (hx : 0 ≤ x) (hx' : x ≤ 16*S)
    (hz : 0 ≤ z) (hz' : z ≤ 10000006*S)
    (hf' : f ≤ 1000000000*S^2) :
    f * (c*x^d + 1000000*(z + c*x^d)^4) ≤ branchC c d * S^branchDeg d := by
  let C := 10000006 + c * 16^d
  have hS0 := zero_le_one.trans hS
  have hc0 := zero_le_one.trans hc
  have hC : 1 ≤ C := by
    have := mul_nonneg hc0 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) d)
    unfold C
    linarith
  have hr : c*x^d ≤ c*16^d * S^(d+1) := by
    calc
      _ ≤ c*(16*S)^d := by gcongr
      _ = c*16^d*S^d := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by gcongr; omega
  have htotal : z + c*x^d ≤ C * S^(d+1) := by
    unfold C
    rw [add_mul]
    refine add_le_add (hz'.trans ?_) hr
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hS (by omega)) (by norm_num)
  have h1 : 1 ≤ C * S^(d+1) := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hS)
  have hr4 := (le_add_of_nonneg_left hz).trans (htotal.trans (le_self_pow₀ h1 (by decide : (4:ℕ) ≠ 0)))
  calc
    _ ≤ (1000000000*S^2) * ((C*S^(d+1))^4 + 1000000*(C*S^(d+1))^4) := by gcongr
    _ = branchC c d * S^branchDeg d := by
      unfold branchC branchDeg C
      rw [pow_add S 2 ((d+1)*4), pow_mul S (d+1) 4]
      ring

lemma input_bounds (n a : ℕ) (inp : GradApproxOracleInput M B w)
    (hv : inp.Valid) (d : BitWord (sL1CalibBits (l1Finite inp) + 1)) (y W prep : ℕ)
    (hy : (y : ℝ) ≤ 2 * inp.A + 1)
    (hW : (W : ℝ) ≤ 10000000 * (64 * sL1Base n a inp)) :
    let S := 64 * sL1Base n a inp + (prep : ℝ)
    (((n + M + y + 10 : ℕ):ℝ) + paperLog (1/inp.delta)) ≤ 16 * S ∧
    ((M+B+w+W+10 : ℕ):ℝ) ≤ 10000006 * S ∧
    ((1 + sL1R inp d * (400 * (1+a+n)+60) + (6*sL1R inp d + 3) + prep + 1 : ℕ):ℝ) ≤
      1000000000 * S^2 := by
  intro S
  obtain ⟨h4, hn, hw, hM, hB, hL, hl⟩ := sL1Base_spec n a inp hv
  have he := (l1Finite_valid inp hv).A_eq
  rw [(l1Finite_fields inp hv).2.2.2.2.2.2.2.1] at he
  have hw' : (w : ℝ) ≤ approxInputFiniteWidth inp := Nat.cast_le.mpr (by
    unfold approxInputFiniteWidth
    omega)
  have hp := Nat.cast_nonneg (α := ℝ) prep
  have hS : 4 ≤ S := h4.trans (le_add_of_nonneg_right hp)
  have hbase : 64 * sL1Base n a inp ≤ S := le_add_of_nonneg_right hp
  push_cast at hn ⊢
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) a], by linarith, ?_⟩
  have hR : (sL1R inp d : ℝ) ≤ 1100000*S := (sL1R_le n a inp hv d).trans
    (mul_le_mul_of_nonneg_left hbase (by norm_num))
  have hF : 400*(1+(a:ℝ)+n)+60 ≤ 600*S := by linarith
  have hprod := mul_le_mul hR hF (by positivity) (by linarith)
  have hprep : (prep : ℝ) ≤ S := by unfold S; linarith
  nlinarith only [hS, hR, hprod, hprep]

end Work
end
end WUP.ADAPTGradients.L1
