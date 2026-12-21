import WUP.Foundations.StructuralSK

/-! Deterministic trigonometric subroutine used by the product-path controller.
The 1/8 slack in the fixed-point Taylor estimate pays for uncertainty in
the angle, so the output words can be used without a second rounding. -/
namespace WUP.ADAPTGradients.PathAngle
open WUP.Foundations
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem trig_error (num : ℤ) (den p : ℕ) (hd : 1 ≤ den) (x : ℝ)
    (hx : |(num:ℝ)/den - x| ≤ 1/8 * (1/(2:ℝ)^p)) :
    let z := fixedCosSin num den p
    |(z.1:ℝ)/2^p - Real.cos x| ≤ 1/(2:ℝ)^p ∧
    |(z.2:ℝ)/2^p - Real.sin x| ≤ 1/(2:ℝ)^p := by
  intro z
  have he := fixedCosSin_err num den p hd
  rw [mul_comm Complex.I _, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast] at he
  have hc := (Complex.abs_re_le_norm _).trans he
  have hs := (Complex.abs_im_le_norm _).trans he
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re] at hc
  rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im] at hs
  change |dyadic p z.1 - _| ≤ _ at hc
  change |dyadic p z.2 - _| ≤ _ at hs
  simp only [dyadic, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast,
    ← div_eq_mul_inv] at hc hs
  constructor
  · refine (abs_sub_le _ (Real.cos ((num:ℝ)/den)) _).trans ?_
    have h := (Real.abs_cos_sub_cos_le _ _).trans hx
    simp only [div_eq_mul_inv] at hc h ⊢
    linarith
  · refine (abs_sub_le _ (Real.sin ((num:ℝ)/den)) _).trans ?_
    have h := (Real.abs_sin_sub_sin_le _ _).trans hx
    simp only [div_eq_mul_inv] at hs h ⊢
    linarith

def blank (B : ℕ) : SRamState 24 16 (skWordWidth B) :=
  ⟨fun _ => sramZero _, fun _ => sramZero _, 0⟩

theorem trig_run (num : ℤ) (den p L : ℕ) (hd : 1 ≤ den)
    (hn : num.natAbs ≤ 2^L) (hd' : den ≤ 2^L) (hp : p + 100 ≤ L) :
    let B := cosSinWorkBits num den p
    let prog := sramFixedCosSinProg num den p
    let st := sramFinalState prog (fun _ => false) (blank B)
    sramMaxCoins prog = 0 ∧ sramWorstBitOps prog ≤ 50000000 * L^3 ∧
      ∃ env : Fin 8 → ℤ, SRamEncodesFPEnv (B := B) (S_fp := 8) st.mem env ∧
        (env 2,env 3) = fixedCosSin num den p ∧ st.coinIdx = 0 := by
  intro B prog st
  have h := sramFixedCosSinProg_spec num den p hd (fun _ => false) (blank B) (fun _ => 0)
    (by intro i; simp only [blank, sramZero, sramSignedVal, ↓reduceIte, Nat.zero_le, Int.ofNat_zero, and_self])
  refine ⟨h.1,h.2.1.trans ?_,h.2.2⟩
  have h1 : 1 ≤ 2^L := Nat.two_pow_pos _
  have hk : cosSinShift num den ≤ 2 + (L+1) := by
    apply Nat.add_le_add_left
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have := Nat.div_le_self num.natAbs den
    omega
  have hm : Nat.clog 2 (num.natAbs + den + 2) ≤ L+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ,pow_succ]
    omega
  have hc : Nat.clog 2 (p + 2*cosSinShift num den + 64) ≤ p + 2*cosSinShift num den + 64 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hb : cosSinWorkBits num den p + 16 ≤ 10*L := by
    simp only [cosSinWorkBits]
    omega
  calc
    _ ≤ 128 * (200 * (5*L)) * (10*L)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
        (Nat.pow_le_pow_left hb _)
    _ = 12800000 * L^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end WUP.ADAPTGradients.PathAngle

