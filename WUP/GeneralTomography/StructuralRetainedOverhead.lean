import WUP.GeneralTomography.StructuralRetainedAssembly
import WUP.Foundations.StructuralCostModel

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024

def h3Word (M w : ℕ) (Lξ : ℝ) : ℕ := 54 + Nat.clog 2 M + ⌈Lξ⌉₊ + 2*w

def h3Post (M P W : ℕ) : ℕ :=
  (M+P+M+1) * (64 * (sramAluCost W + sramMemOpCost (M+P+M) W)) +
    16 * (sramMulCost W + sramAluCost W)

lemma h3Word_ok {M P N w : ℕ} {Lξ : ℝ}
    (hP : (P : ℝ) ≤ (2 : ℝ) ^ 49 * ((M : ℝ) + Lξ))
    (hN : N < 2 ^ w) :
    M + P + M + M + N + 2 < 2 ^ h3Word M w Lξ := by
  have hp : P ≤ 2 ^ 49 * (M + ⌈Lξ⌉₊) := by
    have hh : (P : ℝ) ≤ 2 ^ 49 * ((M : ℝ) + (⌈Lξ⌉₊ : ℝ)) :=
      hP.trans (by gcongr; exact Nat.le_ceil _)
    exact_mod_cast hh
  let A := 2 ^ (Nat.clog 2 M + ⌈Lξ⌉₊ + 2*w)
  have hm : M ≤ A := (Nat.le_pow_clog (by norm_num : 1 < 2) M).trans
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hL : ⌈Lξ⌉₊ < A := (Nat.lt_two_pow_self (n := ⌈Lξ⌉₊)).trans_le
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hn : N < A := hN.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h : 2 ^ h3Word M w Lξ = 2 ^ 54 * A := by
    unfold h3Word A
    rw [← pow_add]; ring_nf
  rw [h]
  omega

def h3Dispatch (M P T p W : ℕ) : ℕ :=
  (T*p+1) * (64 * (sramAluCost W + sramMemOpCost (M+P+M) W))

lemma h3Post_le {M P N T p w : ℕ} {L Lξ : ℝ}
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hξ : Lξ ≤ 50 * L)
    (hclog : (Nat.clog 2 M : ℝ) ≤ 2 * L)
    (hP : (P : ℝ) ≤ (2 : ℝ) ^ 49 * ((M : ℝ) + Lξ))
    (hN : N < 2 ^ w) (hw : (w : ℝ) ≤ 2200 * Lξ * Lξ)
    (hξ0 : 0 ≤ Lξ)
    (hT : (T : ℝ) ≤ 5 * Lξ) (hp : (p : ℝ) ≤ 200 * Lξ) :
    let W := h3Word M w Lξ
    ((T*p + h3Dispatch M P T p W + h3Post M P W : ℕ) : ℝ) ≤
      2 ^ 100 * ((M : ℝ) + L) * L ^ 4 := by
  intro W
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hL0 : 0 ≤ L := by linarith
  have hW1 : 1 ≤ W := by unfold W h3Word; omega
  have ha : sramAddrWidth (M+P+M) ≤ W := by
    have ht : M+P+M ≤ 2^W := by have := h3Word_ok hP hN; unfold W; omega
    exact max_le hW1 ((Nat.clog_le_iff_le_pow (by norm_num)).mpr ht)
  have hW : (W : ℝ) ≤ 2^24 * L^2 := by
    have h1 := Nat.ceil_lt_add_one hξ0
    have h2 : (w : ℝ) ≤ 2200 * (50 * L) * (50 * L) := hw.trans (by gcongr)
    unfold W h3Word
    push_cast
    nlinarith
  have hwc : ((sramAluCost W + sramMemOpCost (M+P+M) W : ℕ) : ℝ) ≤ 2^27 * L^2 := by
    have hk : sramAluCost W + sramMemOpCost (M+P+M) W ≤ 6 * W := by
      unfold sramAluCost sramMemOpCost sramWordWidth
      omega
    have ht := (Nat.cast_le (α := ℝ)).mpr hk
    push_cast at ht ⊢
    nlinarith [sq_nonneg L]
  have hlen : ((M+P+M+1 : ℕ) : ℝ) ≤ 2^56 * ((M : ℝ) + L) := by
    push_cast
    linarith
  have htp : ((T*p : ℕ) : ℝ) ≤ 2^22 * L^2 := by
    rw [Nat.cast_mul]
    calc _ ≤ (5*(50*L)) * (200*(50*L)) := by gcongr <;> linarith
         _ ≤ _ := by nlinarith [sq_nonneg L]
  have htp' : ((T*p+1 : ℕ) : ℝ) ≤ 2^23 * L^2 := by
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith
  let A := (M : ℝ) + L
  have ha1 : 1 ≤ A := by unfold A; linarith
  have ha2 : 1 ≤ A * L ^ 2 := one_le_mul_of_one_le_of_one_le ha1 (one_le_pow₀ hL)
  have h1 : ((T*p : ℕ) : ℝ) ≤ 2^22 * L^2 * (A * L^2) :=
    htp.trans (le_mul_of_one_le_right (by positivity) ha2)
  have h2 : ((T*p+1 : ℕ) : ℝ) ≤ 2^23 * L^2 * A :=
    htp'.trans (le_mul_of_one_le_right (by positivity) ha1)
  have h3 : ((M+P+M+1 : ℕ) : ℝ) ≤ 2^56 * A * L^2 :=
    hlen.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))
  have hv : (sramMulCost W : ℝ) ≤ 2^52 * L^4 := by
    unfold sramMulCost sramWordWidth
    rw [max_eq_right hW1]
    push_cast
    calc
      _ ≤ 16 * (2^24 * L^2)^2 := by gcongr
      _ = _ := by ring
  have hv' : (sramAluCost W : ℝ) ≤ 2^27 * L^4 := by
    have hh : L^2 ≤ L^4 := pow_le_pow_right₀ hL (by decide)
    rw [Nat.cast_add] at hwc
    linarith [Nat.cast_nonneg (α := ℝ) (sramMemOpCost (M+P+M) W)]
  have hx : ((16 * (sramMulCost W + sramAluCost W) : ℕ) : ℝ) ≤ 2^58*A*L^4 := by
    push_cast
    linarith [mul_le_mul_of_nonneg_right ha1 (show 0 ≤ L^4 by positivity)]
  unfold h3Dispatch h3Post
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add ((M+P+M+1)*_), Nat.cast_mul (T*p+1), Nat.cast_mul (M+P+M+1), Nat.cast_mul 64,
    Nat.cast_ofNat]
  calc _ ≤ 2^22 * L^2 * (A * L^2) + (2^23 * L^2 * A) * (64 * (2^27 * L^2)) +
        ((2^56 * A * L^2) * (64 * (2^27 * L^2)) + 2^58*A*L^4) := by gcongr
       _ ≤ 2^100 * A * L^4 := by nlinarith [show 0 ≤ A * L^4 by positivity]


end WUP.GeneralTomography
end

