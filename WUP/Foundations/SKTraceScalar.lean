import Mathlib.Data.Nat.Size
import WUP.Foundations.SKTraceBase

namespace WUP.Foundations.SKTrace

def tAddC (B : ℕ) (a b : ℤ) : Calc ℤ :=
  Calc.scalar (.add B a b)

@[simp] lemma tAddC_raw (B : ℕ) (a b : ℤ) : (tAddC B a b).raw = fpAddC B a b := rfl

def tSubC (B : ℕ) (a b : ℤ) : Calc ℤ :=
  Calc.scalar (.sub B a b)

@[simp] lemma tSubC_raw (B : ℕ) (a b : ℤ) : (tSubC B a b).raw = fpSubC B a b := rfl

def tNegC (B : ℕ) (a : ℤ) : Calc ℤ :=
  Calc.scalar (.neg B a)

@[simp] lemma tNegC_raw (B : ℕ) (a : ℤ) : (tNegC B a).raw = fpNegC B a := rfl

def tCmpLeC (B : ℕ) (a b : ℤ) : Calc Bool :=
  Calc.scalar (.cmpLe B a b)

@[simp] lemma tCmpLeC_raw (B : ℕ) (a b : ℤ) : (tCmpLeC B a b).raw = fpCmpLeC B a b := rfl

def tHalfC (B : ℕ) (a : ℤ) : Calc ℤ :=
  Calc.scalar (.half B a)

@[simp] lemma tHalfC_raw (B : ℕ) (a : ℤ) : (tHalfC B a).raw = fpHalfC B a := rfl

def tDoubleC (B : ℕ) (a : ℤ) : Calc ℤ :=
  Calc.scalar (.double B a)

@[simp] lemma tDoubleC_raw (B : ℕ) (a : ℤ) : (tDoubleC B a).raw = fpDoubleC B a := rfl

def tMulC (B : ℕ) (a b : ℤ) : Calc ℤ :=
  Calc.scalar (.mul B a b)

@[simp] lemma tMulC_raw (B : ℕ) (a b : ℤ) : (tMulC B a b).raw = fpMulC B a b := rfl

def tDivC (B : ℕ) (a b : ℤ) : Calc ℤ :=
  Calc.scalar (.div B a b)

@[simp] lemma tDivC_raw (B : ℕ) (a b : ℤ) : (tDivC B a b).raw = fpDivC B a b := rfl

def tSqrtC (B : ℕ) (a : ℤ) : Calc ℤ :=
  Calc.scalar (.sqrt B a)

@[simp] lemma tSqrtC_raw (B : ℕ) (a : ℤ) : (tSqrtC B a).raw = fpSqrtC B a := rfl

def tClampShiftC (b B : ℕ) (a : ℤ) : Calc ℤ :=
  Calc.scalar (.clampShift b B a)

@[simp] lemma tClampShiftC_raw (b B : ℕ) (a : ℤ) : (tClampShiftC b B a).raw = fpClampShiftC b B a := rfl

private lemma scalar_size {w : ℕ} {a : ℤ} (ha : ZFit w a) : a.natAbs.size ≤ w :=
  Nat.size_le.mpr ha

private lemma scalar_add {w : ℕ} {a b : ℤ} (ha : ZFit w a) (hb : ZFit w b) :
    ZFit (w + 1) (a + b) := by
  unfold ZFit at *
  rw [pow_succ]
  have := Int.natAbs_add_le a b
  omega

private lemma scalar_mul {w : ℕ} {a b : ℤ} (ha : ZFit w a) (hb : ZFit w b) :
    ZFit (w + w) (a * b) := by
  unfold ZFit at *
  rw [Int.natAbs_mul, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt ha hb

private lemma scalar_div {w : ℕ} {a b : ℤ} (ha : ZFit w a) (hb : ZFit w b) :
    ZFit (w + 1) (a / b) := by
  by_cases h : b = 0
  · rw [h, Int.ediv_zero]
    exact ZFit.zero _
  have hm := Int.emod_lt a h
  have hm' := Int.emod_nonneg a h
  have h1 : (a / b).natAbs ≤ (b * (a / b)).natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr h)
  have h2 : b * (a / b) = a + -(a % b) := by
    have he := Int.mul_ediv_add_emod a b
    omega
  rw [h2] at h1
  have h3 := Int.natAbs_add_le a (-(a % b))
  unfold ZFit at *
  rw [pow_succ]
  omega

lemma tAddC_bound {B w : ℕ} {a b : ℤ} (hw : B < w)
    (ha : ZFit w a) (hb : ZFit w b) :
    (tAddC B a b).price ≤ 4 * w ∧ ZFit (4 * w) (fpAddC B a b).val := by
  constructor
  · change B + a.natAbs.size + b.natAbs.size + 1 ≤ 4 * w
    have := scalar_size ha
    have := scalar_size hb
    omega
  · exact (scalar_add ha hb).mono (by omega)

lemma tSubC_bound {B w : ℕ} {a b : ℤ} (hw : B < w)
    (ha : ZFit w a) (hb : ZFit w b) :
    (tSubC B a b).price ≤ 4 * w ∧ ZFit (4 * w) (fpSubC B a b).val := by
  constructor
  · change B + a.natAbs.size + b.natAbs.size + 1 ≤ 4 * w
    have := scalar_size ha
    have := scalar_size hb
    omega
  · change ZFit _ (a - b)
    rw [sub_eq_add_neg]
    have hn : ZFit w (-b) := by simpa [ZFit] using hb
    exact (scalar_add ha hn).mono (by omega)

lemma tNegC_bound {B w : ℕ} {a : ℤ} (hw : B < w)
    (ha : ZFit w a) :
    (tNegC B a).price ≤ 4 * w ∧ ZFit (4 * w) (fpNegC B a).val := by
  constructor
  · change B + a.natAbs.size + 1 ≤ 4 * w
    have := scalar_size ha
    omega
  · change ZFit _ (-a)
    simpa [ZFit] using ha.mono (show w ≤ 4 * w by omega)

lemma tCmpLeC_bound {B w : ℕ} {a b : ℤ} (hw : B < w)
    (ha : ZFit w a) (hb : ZFit w b) :
    (tCmpLeC B a b).price ≤ 4 * w := by
  change B + a.natAbs.size + b.natAbs.size + 1 ≤ 4 * w
  have := scalar_size ha
  have := scalar_size hb
  omega

lemma tHalfC_bound {B w : ℕ} {a : ℤ} (hw : B < w)
    (ha : ZFit w a) :
    (tHalfC B a).price ≤ 4 * w ∧ ZFit (4 * w) (fpHalfC B a).val := by
  constructor
  · change B + a.natAbs.size + 1 ≤ 4 * w
    have := scalar_size ha
    omega
  · have ht : ZFit (w + 1) 2 := ZFit.one (w := w + 1) (B := 1) (by omega)
    exact (scalar_div (ha.mono (Nat.le_succ w)) ht).mono (by omega)

lemma tDoubleC_bound {B w : ℕ} {a : ℤ} (hw : B < w)
    (ha : ZFit w a) :
    (tDoubleC B a).price ≤ 4 * w ∧ ZFit (4 * w) (fpDoubleC B a).val := by
  constructor
  · change B + a.natAbs.size + 1 ≤ 4 * w
    have := scalar_size ha
    omega
  · change ZFit _ (2 * a)
    rw [two_mul]
    exact (scalar_add ha ha).mono (by omega)

lemma tMulC_bound {B w : ℕ} {a b : ℤ} (hw : B < w)
    (ha : ZFit w a) (hb : ZFit w b) :
    (tMulC B a b).price ≤ 4 * w ∧ ZFit (4 * w) (fpMulC B a b).val := by
  constructor
  · change B + a.natAbs.size + b.natAbs.size + 1 ≤ 4 * w
    have := scalar_size ha
    have := scalar_size hb
    omega
  · exact (scalar_div (scalar_mul ha hb) ((ZFit.one hw).mono (by omega))).mono (by omega)

lemma tDivC_bound {B w : ℕ} {a b : ℤ} (hw : B < w)
    (ha : ZFit w a) (hb : ZFit w b) :
    (tDivC B a b).price ≤ 4 * w ∧ ZFit (4 * w) (fpDivC B a b).val := by
  constructor
  · change B + a.natAbs.size + b.natAbs.size + 1 ≤ 4 * w
    have := scalar_size ha
    have := scalar_size hb
    omega
  · simp only [fpDivC]
    split
    · exact ZFit.zero _
    · exact (scalar_div (scalar_mul ha (ZFit.one hw)) (hb.mono (by omega))).mono (by omega)

lemma tSqrtC_bound {B w : ℕ} {a : ℤ} (hw : B < w)
    (ha : ZFit w a) :
    (tSqrtC B a).price ≤ 4 * w ∧ ZFit (4 * w) (fpSqrtC B a).val := by
  constructor
  · change B + a.natAbs.size + 1 ≤ 4 * w
    have := scalar_size ha
    omega
  · simp only [fpSqrtC]
    split
    · exact ZFit.zero _
    · apply ZFit.mono (a := w + w) _ (by omega)
      change Nat.sqrt (a.toNat * 2 ^ B) < 2 ^ (w + w)
      rw [pow_add]
      apply lt_of_le_of_lt (Nat.sqrt_le_self _)
      unfold ZFit at ha
      exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (Nat.pow_lt_pow_right (by decide) hw)

lemma tClampShiftC_bound {b B w : ℕ} {a : ℤ} (hw : B < w) (hb : b < w)
    (ha : ZFit w a) :
    (tClampShiftC b B a).price ≤ 4 * w ∧ ZFit (4 * w) (fpClampShiftC b B a).val := by
  constructor
  · change b + B + a.natAbs.size + 1 ≤ 4 * w
    have := scalar_size ha
    omega
  · let cap : ℤ := 2 * 2 ^ b
    have hc : 0 ≤ cap := by unfold cap; positivity
    have hf : ZFit w (max (-cap) (min cap a)) := by
      unfold ZFit at *
      omega
    exact (scalar_mul hf (ZFit.one (B := B - b) (by omega))).mono (by omega)

end WUP.Foundations.SKTrace
