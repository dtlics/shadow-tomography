import WUP.Paper.PointerBins
import WUP.ADAPTGradients.StructuralPathAngleTrig
import WUP.GeneralTomography.StructuralPiApprox
import Mathlib.Tactic

/-!
# Executable dyadic coefficients for the noisy-averages pointer

The trigonometric calls use rational multiples of a computed Machin approximation.
Division of the component integral by the radius takes place before the square
root, so even the error in the subtraction for the sine channel is uniform in r.
-/

namespace WUP.NoisyAverages
open WUP.Foundations WUP.GeneralTomography WUP.ADAPTGradients.PathAngle

set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

def piIndex (B : ℕ) : ℕ := 2 ^ (B + 3)

private theorem piIndex_pos (B : ℕ) : 0 < piIndex B := Nat.two_pow_pos _

private theorem pi_error (B : ℕ) :
    |(piNum (piIndex B) : ℝ) / piDen (piIndex B) - Real.pi| ≤
      1 / 8 * (1 / (2 : ℝ) ^ B) := by
  refine (piApprox_err _ (piIndex_pos B)).trans_eq ?_
  unfold piIndex
  push_cast
  rw [pow_add]
  ring

def angleInt (B : ℕ) (n : ℤ) (d : ℕ) (q : Bool) : ℤ :=
  let z := fixedCosSin (n * piNum (piIndex B)) (d * piDen (piIndex B)) B
  if q then z.2 else z.1

theorem angleInt_spec (B : ℕ) (n : ℤ) (d : ℕ) (q : Bool) (hd : 0 < d)
    (hn : |n| ≤ (d : ℤ)) :
    |dyadic B (angleInt B n d q) -
        (if q then Real.sin (Real.pi * n / d) else Real.cos (Real.pi * n / d))| ≤
      (2 : ℝ) ^ (-(B : ℝ)) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hn' : |(n : ℝ)| ≤ d := by exact_mod_cast hn
  have hden : 1 ≤ d * piDen (piIndex B) := Nat.mul_pos hd (piDen_pos _ (piIndex_pos _))
  have hx : |((n * (piNum (piIndex B) : ℤ) : ℤ) : ℝ) /
      ((d * piDen (piIndex B) : ℕ) : ℝ) - Real.pi * n / d| ≤
      1 / 8 * (1 / (2 : ℝ) ^ B) := by
    push_cast
    rw [show (n : ℝ) * piNum (piIndex B) / (d * (piDen (piIndex B) : ℝ)) -
        Real.pi * n / d = ((n : ℝ) / d) *
        ((piNum (piIndex B) : ℝ) / piDen (piIndex B) - Real.pi) by ring, abs_mul]
    have hnd : |(n : ℝ) / d| ≤ 1 := by
      rw [abs_div, abs_of_pos hd', div_le_iff₀ hd', one_mul]
      exact hn'
    exact (mul_le_of_le_one_left (abs_nonneg _) hnd).trans (pi_error _)
  have ht := trig_error _ _ B hden _ hx
  cases q
  · simpa only [angleInt, Bool.false_eq_true, ite_false, dyadic, two_rpow_neg_eq_inv,
      div_eq_mul_inv, one_mul] using ht.1
  · simpa only [angleInt, ite_true, dyadic, two_rpow_neg_eq_inv,
      div_eq_mul_inv, one_mul] using ht.2

private lemma fpDiv_spec (B : ℕ) (a b : ℤ) (hb : b ≠ 0) :
    |dyadic B (fpDivC B a b).val - (a : ℝ) / b| ≤ (2 : ℝ) ^ (-(B : ℝ)) := by
  have h := dyadic_div_err B a b hb
  have he : dyadic B a / dyadic B b = (a : ℝ) / b :=
    mul_div_mul_right _ _ (two_rpow_neg_pos B).ne'
  rw [he] at h
  simpa only [fpDivC, ite_eq_right hb] using h

def piInt (B : ℕ) : ℤ :=
  (fpDivC B (piNum (piIndex B)) (piDen (piIndex B))).val

private lemma piInt_spec (B : ℕ) :
    |dyadic B (piInt B) - Real.pi| ≤ 2 * (2 : ℝ) ^ (-(B : ℝ)) ∧
    1 ≤ dyadic B (piInt B) := by
  have hd : (piDen (piIndex B) : ℤ) ≠ 0 := by
    exact_mod_cast (piDen_pos _ (piIndex_pos B)).ne'
  have h := fpDiv_spec B (piNum (piIndex B)) _ hd
  change |dyadic B (piInt B) - _| ≤ _ at h
  push_cast at h
  have hp := pi_error B
  rw [one_div (2 ^ B : ℝ), ← two_rpow_neg_eq_inv] at hp
  have hi := abs_sub_le (dyadic B (piInt B))
    ((piNum (piIndex B) : ℝ) / piDen (piIndex B)) Real.pi
  have herr : |dyadic B (piInt B) - Real.pi| ≤ 2 * (2 : ℝ) ^ (-(B : ℝ)) := by
    linarith [two_rpow_neg_pos B]
  exact ⟨herr, by linarith [(abs_le.mp herr).1, Real.pi_gt_three, two_rpow_neg_le_one B]⟩

def corrInt (B r : ℕ) : ℤ :=
  (fpDivC B (angleInt B 1 (2*r) true) (piInt B)).val

private lemma corrInt_spec (B r : ℕ) (hr : 0 < r) :
    |dyadic B (corrInt B r) - Real.sin (Real.pi / (2 * (r : ℝ))) / Real.pi| ≤
      4 * (2 : ℝ) ^ (-(B : ℝ)) := by
  obtain ⟨hp, h₁⟩ := piInt_spec B
  have hpos : 0 < dyadic B (piInt B) := by linarith
  have hn : piInt B ≠ 0 := by
    intro e
    rw [e, dyadic_zero] at hpos
    exact lt_irrefl _ hpos
  have hx := angleInt_spec B 1 (2*r) true (by omega) (by simp; omega)
  simp only [ite_true, Int.cast_one, mul_one, Nat.cast_mul, Nat.cast_ofNat] at hx
  let a := angleInt B 1 (2*r) true
  let y := Real.sin (Real.pi / (2 * (r : ℝ)))
  have hy : |y| ≤ 1 := Real.abs_sin_le_one _
  have hd := dyadic_div_err B a _ hn
  have he : corrInt B r = (a * (2 : ℤ) ^ B) / piInt B := by
    simp only [corrInt, fpDivC, ite_eq_right hn, a]
  rw [he]
  refine (abs_sub_le _ (dyadic B a / dyadic B (piInt B)) _).trans
    ((add_le_add hd (abs_div_sub_div_le (x := dyadic B a) (y := y)
      hpos Real.pi_pos)).trans ?_)
  have hπ : 1 ≤ dyadic B (piInt B) * Real.pi :=
    one_le_mul_of_one_le_of_one_le h₁ (by linarith [Real.pi_gt_three])
  have e₁ := (div_le_self (abs_nonneg (dyadic B a - y)) h₁).trans hx
  have e₂ := (div_le_self (mul_nonneg (abs_nonneg y) (abs_nonneg
    (dyadic B (piInt B) - Real.pi))) hπ).trans
    ((mul_le_of_le_one_left (abs_nonneg _) hy).trans hp)
  linarith only [e₁, e₂]

/-- Component integral after division by the radius. -/
noncomputable def rad (r : ℕ) (q : Bool) : ℝ :=
  1 / (2 * (r : ℝ)) + (if q then -1 else 1) *
    (Real.sin (Real.pi / (2 * (r : ℝ))) / Real.pi)

def radInt (B r : ℕ) (q : Bool) : ℤ :=
  let c := (fpDivC B 1 (2*r)).val
  let t := corrInt B r
  if q then (fpSubC B c t).val else (fpAddC B c t).val

private theorem radInt_spec (B r : ℕ) (q : Bool) (hr : 0 < r) :
    |dyadic B (radInt B r q) - rad r q| ≤ 5 * (2 : ℝ) ^ (-(B : ℝ)) := by
  have hc := fpDiv_spec B 1 (2*r) (by omega)
  push_cast at hc
  have ht := corrInt_spec B r hr
  cases q <;> simp only [radInt, fpSubC_val, fpAddC_val, dyadic_sub, dyadic_add,
    rad, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul] <;>
    apply abs_le.mpr <;> constructor <;>
    linarith only [(abs_le.mp hc).1, (abs_le.mp hc).2, (abs_le.mp ht).1, (abs_le.mp ht).2]

private theorem rad_le (r : ℕ) (q : Bool) (hr : 0 < r) : rad r q ≤ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h₁ : 1 / (2 * (r : ℝ)) ≤ 1 := div_le_self (by norm_num) (by linarith)
  have h₂ : |Real.sin (Real.pi / (2 * (r : ℝ))) / Real.pi| ≤ 1 := by
    rw [abs_div, abs_of_pos Real.pi_pos]
    exact (div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans
      (Real.abs_sin_le_one _)
  cases q <;> simp only [rad, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul] <;>
    linarith only [h₁, (abs_le.mp h₂).1, (abs_le.mp h₂).2]

private theorem sqrt_stable {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (h : |x - y| ≤ t^2) : |Real.sqrt x - Real.sqrt y| ≤ t := by
  have h₁ := Real.sqrt_nonneg x
  have h₂ := Real.sqrt_nonneg y
  have h₃ := Real.sq_sqrt hx
  have h₄ := Real.sq_sqrt hy
  apply abs_le.mpr
  constructor
  · by_contra! hf
    have hp : 0 ≤ Real.sqrt x + t := by positivity
    nlinarith only [(abs_le.mp h).1, h₃, h₄, mul_nonneg h₁ ht,
      pow_lt_pow_left₀ (show Real.sqrt x + t < Real.sqrt y by linarith) hp (by decide : 2 ≠ 0)]
  · by_contra! hf
    have hp : 0 ≤ Real.sqrt y + t := by positivity
    nlinarith only [(abs_le.mp h).2, h₃, h₄, mul_nonneg h₂ ht,
      pow_lt_pow_left₀ (show Real.sqrt y + t < Real.sqrt x by linarith) hp (by decide : 2 ≠ 0)]

def rootInt (B r : ℕ) (q : Bool) : ℤ :=
  (fpSqrtC B (max 0 (radInt B r q))).val

private theorem rootInt_spec (B r : ℕ) (q : Bool) (hr : 0 < r) (hy : 0 ≤ rad r q)
    {ε : ℝ} (hε : 0 < ε) (hδ : (2 : ℝ) ^ (-(B : ℝ)) ≤ ε^2 / 256) :
    |dyadic B (rootInt B r q) - Real.sqrt (rad r q)| ≤
      (2 : ℝ) ^ (-(B : ℝ)) + ε / 4 := by
  let z := max 0 (radInt B r q)
  have hz : 0 ≤ z := le_max_left _ _
  have hs := dyadic_sqrt_err B z hz
  have he : |dyadic B z - rad r q| ≤ (ε / 4)^2 := by
    have h := radInt_spec B r q hr
    by_cases hp : 0 ≤ radInt B r q
    · unfold z
      rw [max_eq_right hp]
      linarith [sq_nonneg ε]
    · have hn : dyadic B (radInt B r q) ≤ 0 := by
        rw [← dyadic_zero B, dyadic_le_iff]
        exact le_of_not_ge hp
      unfold z
      rw [max_eq_left (le_of_not_ge hp), dyadic_zero, zero_sub, abs_neg, abs_of_nonneg hy]
      linarith [(abs_le.mp h).1, sq_nonneg ε]
  exact (abs_sub_le _ (Real.sqrt (dyadic B z)) _).trans
    (add_le_add hs (sqrt_stable ((dyadic_nonneg_iff _ _).mpr hz) hy (by positivity) he))

/-- Working precision. The eight guard bits cover all arithmetic errors. -/
def coeffBits (p : ℕ) := 2*p + 8

def productInt (B r : ℕ) (n : ℤ) (q : Bool) : ℤ :=
  (fpMulC B (angleInt B n (4*r) q) (rootInt B r q)).val

private theorem productInt_spec (r : ℕ) (hr : 0 < r) (n : ℤ) (q : Bool)
    (hn : |n| ≤ ((4*r : ℕ) : ℤ)) (hy : 0 ≤ rad r q) (p : ℕ) :
    |dyadic (coeffBits p) (productInt (coeffBits p) r n q) -
      (if q then Real.sin (Real.pi * n / (4*(r : ℝ)))
        else Real.cos (Real.pi * n / (4*(r : ℝ)))) * Real.sqrt (rad r q)| ≤
      (2 : ℝ) ^ (-(p : ℝ)) := by
  let B := coeffBits p
  let δ := (2 : ℝ) ^ (-(B : ℝ))
  let ε := (2 : ℝ) ^ (-(p : ℝ))
  have hε : 0 < ε := two_rpow_neg_pos _
  have hε' : ε ≤ 1 := two_rpow_neg_le_one _
  have hδ : δ ≤ ε^2 / 256 := by
    unfold δ B coeffBits ε
    rw [two_rpow_neg_eq_inv, two_rpow_neg_eq_inv, pow_add, Nat.mul_comm 2 p, pow_mul]
    norm_num
    ring_nf
    exact le_rfl
  have hd : δ ≤ ε / 256 := by nlinarith
  let a := angleInt B n (4*r) q
  let c := rootInt B r q
  let x := if q then Real.sin (Real.pi * n / (4*(r : ℝ)))
           else Real.cos (Real.pi * n / (4*(r : ℝ)))
  let y := Real.sqrt (rad r q)
  have ha : |dyadic B a - x| ≤ δ := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using angleInt_spec B n (4*r) q (by omega) hn
  have hc : |dyadic B c - y| ≤ δ + ε / 4 := rootInt_spec B r q hr hy hε hδ
  have hx : |x| ≤ 1 := by
    unfold x
    split
    · exact Real.abs_sin_le_one _
    · exact Real.abs_cos_le_one _
  have hy' : |y| ≤ 2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt hy, rad_le r q hr]
  have ha' : |dyadic B a| ≤ 2 := by
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp ha).1, (abs_le.mp ha).2,
      (abs_le.mp hx).1, (abs_le.mp hx).2]
  have he : |dyadic B a * dyadic B c - x * y| ≤ 2 * (δ + ε/4) + δ * 2 := by
    rw [show dyadic B a * dyadic B c - x * y = dyadic B a * (dyadic B c - y) +
        (dyadic B a - x) * y by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul ha' hc (abs_nonneg _) (by norm_num))
      (mul_le_mul ha hy' (abs_nonneg _) (two_rpow_neg_pos _).le)
  have hm : |dyadic B (productInt B r n q) - dyadic B a * dyadic B c| ≤ δ :=
    dyadic_mul_err B a c
  refine (abs_sub_le _ (dyadic B a * dyadic B c) _).trans ((add_le_add hm he).trans ?_)
  change δ + _ ≤ ε
  linarith

/-- Integer numerator of the signed coefficient. -/
def hatInt (r k : ℕ) (b : ℤ) (q : Bool) (p : ℕ) : ℤ :=
  if (k : ℤ) - r ≤ b ∧ b + 1 ≤ (k : ℤ) + r then
    productInt (coeffBits p) r (2 * ((k : ℤ) - b) - 1) q
  else 0

/-- Executable dyadic coefficient, including the support test. -/
def hat (r k : ℕ) (b : ℤ) (q : Bool) (p : ℕ) : ℚ :=
  (hatInt r k b q p : ℚ) / (2 : ℚ) ^ coeffBits p

theorem hat_dyadic (r k : ℕ) (b : ℤ) (q : Bool) (p : ℕ) :
    (hat r k b q p : ℝ) = dyadic (coeffBits p) (hatInt r k b q p) := by
  unfold hat dyadic
  push_cast
  rw [two_rpow_neg_eq_inv, div_eq_mul_inv]

theorem hat_spec {r : ℕ} (hr : 0 < r) (k : ℕ) (b : ℤ) (q : Bool) (p : ℕ) :
    |(hat r k b q p : ℝ) - coeff r k b q| ≤ (2 : ℝ) ^ (-(p : ℝ)) := by
  rw [hat_dyadic, hatInt, coeff, amplitude]
  by_cases h : (k : ℤ) - r ≤ b ∧ b + 1 ≤ (k : ℤ) + r
  · rw [ite_eq_left h, ite_eq_left h]
    let n := 2 * ((k : ℤ) - b) - 1
    have hn : |n| ≤ ((4*r : ℕ) : ℤ) := by
      unfold n
      rw [abs_le]
      omega
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have hrad : rad r q =
        (∫ x in (b : ℝ)..((b : ℝ) + 1), component r b q x ^ 2) / (r : ℝ) := by
      rw [component_integral hr]
      unfold rad
      have hp := Real.pi_pos
      field_simp
    have hi : 0 ≤ ∫ x in (b : ℝ)..((b : ℝ) + 1), component r b q x ^ 2 :=
      (component_integral_pos hr b q).le
    have hy : 0 ≤ rad r q := hrad.symm ▸ div_nonneg hi hr'.le
    have he : binPhase r b k = Real.pi * n / (4 * (r : ℝ)) := by
      unfold binPhase n
      push_cast
      ring
    have ha := productInt_spec r hr n q hn hy p
    rw [hrad, Real.sqrt_div hi] at ha
    rw [component, he, mul_comm (Real.sqrt r)⁻¹, mul_assoc, mul_comm (Real.sqrt r)⁻¹,
      ← div_eq_mul_inv]
    exact ha
  · rw [ite_eq_right h, ite_eq_right h, dyadic_zero, zero_mul, sub_zero, abs_zero]
    exact (two_rpow_neg_pos _).le

/-! ## Widths and operation counts -/

/-- One upper bound on the log size of both angle descriptions. -/
def angleBits (B r : ℕ) := 2 * B + 110 + Nat.clog 2 (4*r)

def angleOps (B : ℕ) (n : ℤ) (d : ℕ) : ℕ :=
  sramWorstBitOps (sramFixedCosSinProg
    (n * piNum (piIndex B)) (d * piDen (piIndex B)) B)

private lemma scaled_angle_size (B r v z : ℕ) (hv : v ≤ 4*r)
    (hz : z ≤ 65536 * (piIndex B)^2) :
    v*z ≤ 2 ^ angleBits B r := by
  have hv' : v ≤ 2 ^ Nat.clog 2 (4*r) := hv.trans (Nat.le_pow_clog (by norm_num) _)
  refine (Nat.mul_le_mul hv' hz).trans ?_
  unfold piIndex
  rw [← pow_mul, show (65536 : ℕ) = 2^16 by decide, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold angleBits; omega)

theorem angleOps_bound (B r : ℕ) (n : ℤ) (d : ℕ)
    (hd : 0 < d) (hd' : d ≤ 4*r) (hn : |n| ≤ (d : ℤ)) :
    angleOps B n d ≤ 50000000 * angleBits B r ^ 3 := by
  have hn' : n.natAbs ≤ 4*r := by rw [abs_le] at hn; omega
  have hp : (n * (piNum (piIndex B) : ℤ)).natAbs ≤ 2 ^ angleBits B r := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact scaled_angle_size _ _ _ _ hn' (piNum_le_sq _ (piIndex_pos _))
  have hdp : d * piDen (piIndex B) ≤ 2 ^ angleBits B r :=
    scaled_angle_size _ _ _ _ hd' ((piDen_le_sq _ (piIndex_pos _)).trans
      (Nat.mul_le_mul_right _ (by norm_num)))
  have hpos : 1 ≤ d * piDen (piIndex B) := Nat.mul_pos hd (piDen_pos _ (piIndex_pos _))
  exact (trig_run _ _ B _ hpos hp hdp (by unfold angleBits; omega)).2.1

/-- The scalar postprocessing of the computed π and two trigonometric
words, in the same step-counted model used for synthesis. -/
def finishC (B r : ℕ) (q : Bool) (num den s a : ℤ) : SynthComp ℤ :=
  (fpDivC B num den).bind fun pi =>
  (fpDivC B s pi).bind fun t =>
  (fpDivC B 1 (2*r)).bind fun c =>
  (if q then fpSubC B c t else fpAddC B c t).bind fun x =>
  (fpCmpLeC B x 0).bind fun neg =>
  (fpSqrtC B (if neg then 0 else x)).bind fun y =>
  fpMulC B a y

def finishAngleC (B r : ℕ) (n : ℤ) (q : Bool) : SynthComp ℤ :=
  finishC B r q (piNum (piIndex B)) (piDen (piIndex B))
    (angleInt B 1 (2*r) true) (angleInt B n (4*r) q)

theorem finishAngleC_val (B r : ℕ) (n : ℤ) (q : Bool) :
    (finishAngleC B r n q).val = productInt B r n q := by
  have hmax : ∀ x : ℤ, (if decide (x ≤ 0) then 0 else x) = max 0 x := by
    intro x
    by_cases h : x ≤ 0
    · simp [h]
    · simp [h, max_eq_right (le_of_not_ge h)]
  cases q <;> simp only [finishAngleC, finishC, SynthComp.bind_val, fpCmpLeC,
    hmax, productInt, rootInt, radInt, corrInt, piInt, Bool.false_eq_true, ite_false, ite_true]

private theorem finishC_steps (B r : ℕ) (q : Bool) (num den s a : ℤ) :
    (finishC B r q num den s a).steps = 160 * (B+16)^2 + 16 * (B+16) := by
  cases q <;> simp only [finishC, SynthComp.bind_steps, fpDivC, fpCmpLeC, fpSqrtC, fpMulC,
    fpSubC, fpAddC, Bool.false_eq_true, ite_false, ite_true] <;> ring

/-- Cost of a supported coefficient from its signed midpoint numerator.
One shared π evaluation supplies both angles and the integral correction. -/
def coefficientOps (B r : ℕ) (n : ℤ) (q : Bool) : ℕ :=
  (piApproxRAM (piIndex B)).cost.totalOps +
  angleOps B n (4*r) + angleOps B 1 (2*r) + (finishAngleC B r n q).steps

theorem coefficientOps_bound (B r : ℕ) (n : ℤ) (q : Bool)
    (hr : 0 < r) (hn : |n| ≤ ((4*r : ℕ) : ℤ)) :
    coefficientOps B r n q ≤
      210 * (13 + 2 * (B+3)) * (56 + 6 * (B+3))^2 +
      100000000 * (angleBits B r)^3 + 160 * (B+16)^2 + 16 * (B+16) := by
  have hlog : Nat.clog 2 (piIndex B) ≤ B + 3 := Nat.clog_le_of_le_pow le_rfl
  have hp : (piApproxRAM (piIndex B)).cost.totalOps ≤
      210 * (13 + 2 * (B+3)) * (56 + 6 * (B+3))^2 := by
    refine (piApprox_totalOps_le _).trans ?_
    gcongr
  have ha := angleOps_bound B r n (4*r) (by omega) le_rfl hn
  have hb := angleOps_bound B r 1 (2*r) (by omega) (by omega) (by simp; omega)
  unfold coefficientOps finishAngleC
  rw [finishC_steps]
  omega

/-- Specialization to an actual support bin, including the equality of the
step-counted result and the numerator of the executable rational output. -/
theorem supported_hat_cost {r : ℕ} (hr : 0 < r) (k : ℕ) (b : ℤ) (q : Bool) (p : ℕ)
    (h : (k : ℤ) - r ≤ b ∧ b + 1 ≤ (k : ℤ) + r) :
    let n := 2 * ((k : ℤ) - b) - 1
    let B := coeffBits p
    (finishAngleC B r n q).val = hatInt r k b q p ∧
    coefficientOps B r n q ≤
      210 * (13 + 2 * (B+3)) * (56 + 6 * (B+3))^2 +
      100000000 * (angleBits B r)^3 + 160 * (B+16)^2 + 16 * (B+16) := by
  intro n B
  constructor
  · rw [finishAngleC_val, hatInt, ite_eq_left h]
  · apply coefficientOps_bound _ _ _ _ hr
    unfold n
    rw [abs_le]
    omega

/-- The products forming the two integer arguments to the trigonometric
program can themselves be obtained by bit circuits. Two guard bits permit
signed inputs of magnitude up to and including 2^L. -/
def angleMul (L : ℕ) (a b : ℤ) :=
  intMul (L+2) (intToWord (L+2) a) (intToWord (L+2) b)

private theorem angleMul_val (L : ℕ) (a b : ℤ)
    (ha : |a| ≤ (2 : ℤ)^L) (hb : |b| ≤ (2 : ℤ)^L) :
    intWordToInt (angleMul L a b).val = a * b := by
  have hpow : (2 : ℤ)^L < (2 : ℤ)^(L+1) := by
    rw [pow_succ]
    linarith [show (0 : ℤ) < 2^L by positivity]
  have e (x : ℤ) (hx : |x| ≤ (2 : ℤ)^L) : intWordToInt (intToWord (L+2) x) = x :=
    intWordToInt_intToWord (w := L+1) (by linarith [(abs_le.mp hx).1])
      (by linarith [(abs_le.mp hx).2])
  rw [angleMul, intMul_spec, e a ha, e b hb]

def angleEncodingOps (B r : ℕ) (n : ℤ) (d : ℕ) : ℕ :=
  (angleMul (angleBits B r) n (piNum (piIndex B))).steps +
  (angleMul (angleBits B r) d (piDen (piIndex B))).steps

theorem angle_encoding_spec (B r : ℕ) (n : ℤ) (d : ℕ)
    (hd : 0 < d) (hd' : d ≤ 4*r) (hn : |n| ≤ (d : ℤ)) :
    let L := angleBits B r
    intWordToInt (angleMul L n (piNum (piIndex B))).val = n * piNum (piIndex B) ∧
    intWordToInt (angleMul L d (piDen (piIndex B))).val = ((d * piDen (piIndex B) : ℕ) : ℤ) ∧
    angleEncodingOps B r n d ≤ 64 * (L+2)^2 + 64 * (L+2) := by
  intro L
  have h₁ : d ≤ 2^L := hd'.trans ((Nat.le_pow_clog (by norm_num : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (by unfold L angleBits; omega)))
  have h₂ : piNum (piIndex B) ≤ 2^L := by
    simpa only [one_mul] using scaled_angle_size B r 1 _ (by omega)
      (piNum_le_sq _ (piIndex_pos _))
  have h₃ : piDen (piIndex B) ≤ 2^L := by
    simpa only [one_mul] using scaled_angle_size B r 1 _ (by omega)
      ((piDen_le_sq _ (piIndex_pos _)).trans (Nat.mul_le_mul_right _ (by norm_num)))
  have h₄ : (d : ℤ) ≤ 2^L := by exact_mod_cast h₁
  refine ⟨angleMul_val L _ _ (hn.trans h₄) ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast h₂
  · rw [Nat.cast_mul]
    apply angleMul_val L
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact h₄
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast h₃
  · unfold angleEncodingOps angleMul
    refine (Nat.add_le_add (intMul_steps_le _ _ _) (intMul_steps_le _ _ _)).trans_eq ?_
    unfold L
    ring

/-- Arithmetic budget from the supported midpoint numerator, including
the bit circuits for both rational argument pairs. -/
theorem coefficient_total_bound (B r : ℕ) (n : ℤ) (q : Bool)
    (hr : 0 < r) (hn : |n| ≤ ((4*r : ℕ) : ℤ)) :
    let L := angleBits B r
    coefficientOps B r n q + angleEncodingOps B r n (4*r) + angleEncodingOps B r 1 (2*r) ≤
      210 * (13 + 2 * (B+3)) * (56 + 6 * (B+3))^2 +
      100000000 * L^3 + 160 * (B+16)^2 + 16 * (B+16) +
      128 * (L+2)^2 + 128 * (L+2) := by
  intro L
  have ha := (angle_encoding_spec B r n (4*r) (by omega) le_rfl hn).2.2
  have hb := (angle_encoding_spec B r 1 (2*r) (by omega) (by omega) (by simp; omega)).2.2
  have hc := coefficientOps_bound B r n q hr hn
  unfold L
  omega

end WUP.NoisyAverages
