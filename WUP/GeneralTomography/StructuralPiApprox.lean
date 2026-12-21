import WUP.ADAPTGradients.RecycledCalTrig

/-! A dyadic approximation to π with accuracy 1/k. The numerator is obtained
from the verified fixed-point Machin evaluator. The denominator is a binary
shift by the public precision, so neither integer depends on real arithmetic. -/

namespace WUP.GeneralTomography

open WUP.Foundations WUP.ADAPTGradients

def piPrecision (k : ℕ) : ℕ := 12 + 2 * Nat.clog 2 k

def piApproxRAM (k : ℕ) :
    RAMComp (BitWord (trigWordWidth (piPrecision k) (piPrecision k))) :=
  ramApproxPi (piPrecision k) (piPrecision k)

def piNum (k : ℕ) : ℕ := wordToNat (piApproxRAM k).val

def piDen (k : ℕ) : ℕ := 2 ^ piPrecision k

lemma piDen_pos (k : ℕ) (_hk : 0 < k) : 0 < piDen k := Nat.two_pow_pos _

lemma piApprox_width (k : ℕ) :
    trigWordWidth (piPrecision k) (piPrecision k) = 56 + 6 * Nat.clog 2 k := by
  unfold trigWordWidth piPrecision
  omega

lemma piApprox_totalOps_le (k : ℕ) :
    (piApproxRAM k).cost.totalOps ≤
      210 * (13 + 2 * Nat.clog 2 k) * (56 + 6 * Nat.clog 2 k) ^ 2 := by
  have h := ramApproxPi_totalOps_le (piPrecision k) (piPrecision k)
  refine h.trans_eq ?_
  rw [piApprox_width, show piPrecision k + 1 = 13 + 2 * Nat.clog 2 k by unfold piPrecision; omega]

lemma piApprox_ramZero (k : ℕ) :
    (piApproxRAM k).cost.ramReads = 0 ∧ (piApproxRAM k).cost.ramWrites = 0 ∧
      (piApproxRAM k).cost.ramBitCost = 0 :=
  ramApproxPi_ramZero _ _

private lemma piDen_eq (k : ℕ) : piDen k = 4096 * (2 ^ Nat.clog 2 k) ^ 2 := by
  unfold piDen piPrecision
  rw [pow_add, Nat.mul_comm 2, pow_mul]
  rfl

lemma piDen_le_sq (k : ℕ) (hk : 0 < k) : piDen k ≤ 16384 * k ^ 2 := by
  have hc : 2 ^ Nat.clog 2 k ≤ 2 * k := by
    by_cases h : 1 < k
    · have hlt := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h
      rw [Nat.pred_eq_sub_one] at hlt
      have hh : Nat.clog 2 k ≤ Nat.clog 2 k - 1 + 1 := by omega
      have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) hh
      rw [pow_succ] at hpow
      omega
    · have hk1 : k = 1 := by omega
      subst k
      norm_num
  rw [piDen_eq]
  exact (Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left hc 2)).trans_eq (by ring)

lemma piNum_le_sq (k : ℕ) (hk : 0 < k) : piNum k ≤ 65536 * k ^ 2 := by
  have h : piNum k ≤ 4 * piDen k :=
    (ramApproxPi_spec (piPrecision k) (by unfold piPrecision; omega)).1
  exact h.trans ((Nat.mul_le_mul_left 4 (piDen_le_sq k hk)).trans_eq (by ring))

lemma piNum_le (k : ℕ) (hk : 0 < k) : piNum k ≤ 2^64 * k^10 :=
  (piNum_le_sq k hk).trans (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hk (by omega)))

lemma piDen_le (k : ℕ) (hk : 0 < k) : piDen k ≤ 2^64 * k^10 :=
  (piDen_le_sq k hk).trans (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hk (by omega)))

theorem piApprox_err (k : ℕ) (hk : 0 < k) :
    |(piNum k : ℝ) / piDen k - Real.pi| ≤ 1 / (k : ℝ) := by
  have h := (ramApproxPi_spec (piPrecision k) (by unfold piPrecision; omega)).2
  have hden : (piDen k : ℝ) = 2 ^ piPrecision k := by unfold piDen; push_cast; rfl
  rw [← hden] at h
  refine h.trans ?_
  rw [div_le_div_iff₀ (by exact_mod_cast piDen_pos k hk) (by exact_mod_cast hk), one_mul]
  have hcl : Nat.clog 2 k ≤ k :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr Nat.lt_two_pow_self.le
  have hscale : 60 * piPrecision k + 20 ≤ 4096 * k := by unfold piPrecision; omega
  have hlog : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by norm_num) _
  have hprod : (60 * piPrecision k + 20) * k ≤ piDen k := by
    rw [piDen_eq, sq, ← mul_assoc]
    exact Nat.mul_le_mul (hscale.trans (Nat.mul_le_mul_left _ hlog)) hlog
  exact_mod_cast hprod

end WUP.GeneralTomography
