import WUP.ADAPTGradients.StructuralPathArithmetic
import WUP.Foundations.BitCost

/-! Unsigned arithmetic for path sampling. Naturals denote little-endian registers.
All conversions between natural values and words are wiring, with sufficient
width certified at each use. Table entries use sign-magnitude representation. -/
namespace WUP.ADAPTGradients.PathReg
open WUP.Foundations

def prod (q : ℕ) (x y : BitComp ℕ) : BitComp ℕ :=
  x.bind fun a => y.bind fun b =>
    (shiftAddMul (q+1) (natToWord _ a) (natToWord _ b)).map wordToNat

def plus (q : ℕ) (x y : BitComp ℕ) : BitComp ℕ :=
  x.bind fun a => y.bind fun b =>
    (rippleAdd (q+1) (natToWord _ a) (natToWord _ b) false).map fun z => wordToNat z.1

def quot (q : ℕ) (x y : BitComp ℕ) : BitComp ℕ :=
  x.bind fun a => y.bind fun b =>
    (binDivMod (q+1) (natToWord _ a) (natToWord _ b)).map fun z => wordToNat z.1

def charge (q : ℕ) := 32*(q+1)^2

variable {q r : ℕ} {x y : BitComp ℕ}

lemma prod_steps (q : ℕ) (x y : BitComp ℕ) :
    (prod q x y).steps ≤ x.steps + y.steps + charge q := by
  simp only [prod, BitComp.bind_steps, BitComp.map_steps, charge]
  have := shiftAddMul_steps_le (q+1) (natToWord _ x.val) (natToWord _ y.val)
  omega

lemma plus_steps (q : ℕ) (x y : BitComp ℕ) :
    (plus q x y).steps ≤ x.steps + y.steps + charge q := by
  simp only [plus, BitComp.bind_steps, BitComp.map_steps, charge, rippleAdd_steps]
  nlinarith

lemma quot_steps (q : ℕ) (x y : BitComp ℕ) :
    (quot q x y).steps ≤ x.steps + y.steps + charge q := by
  simp only [quot, BitComp.bind_steps, BitComp.map_steps, charge]
  have := binDivMod_steps_le (q+1) (natToWord _ x.val) (natToWord _ y.val)
  omega

def Fits (q : ℕ) (x : BitComp ℕ) := x.val ≤ 2^q

lemma Fits.mono (hx : Fits q x) (h : q ≤ r) : Fits r x :=
  le_trans hx (Nat.pow_le_pow_right (by decide : 0 < 2) h)

lemma Fits.lt (hx : Fits q x) : x.val < 2^(q+1) :=
  lt_of_le_of_lt hx (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self q))

lemma prod_val (hx : Fits q x) (hy : Fits q y) :
    (prod q x y).val = x.val * y.val := by
  simp only [prod, BitComp.bind_val, BitComp.map_val, shiftAddMul_spec,
    wordToNat_natToWord_of_lt hx.lt, wordToNat_natToWord_of_lt hy.lt]

lemma Fits.prod' (hx : Fits q x) (hy : Fits r y) :
    Fits (q+r) (prod (q+r) x y) := by
  unfold Fits
  rw [prod_val (hx.mono (Nat.le_add_right _ _)) (hy.mono (Nat.le_add_left _ _)), pow_add]
  exact Nat.mul_le_mul hx hy

lemma plus_val (hx : Fits q x) (hy : Fits q y) :
    (plus (q+1) x y).val = x.val + y.val := by
  have h := rippleAdd_spec (q+1+1) (natToWord _ x.val) (natToWord _ y.val) false
  rw [wordToNat_natToWord_of_lt (hx.mono (Nat.le_succ _)).lt,
    wordToNat_natToWord_of_lt (hy.mono (Nat.le_succ _)).lt] at h
  simp only [plus, BitComp.bind_val, BitComp.map_val]
  cases he : (rippleAdd (q+1+1) (natToWord _ x.val) (natToWord _ y.val) false).val.2 <;>
    rw [he] at h <;> simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one,
      add_zero, pow_succ] at h
  · exact h
  · unfold Fits at hx hy
    have := Nat.two_pow_pos q
    omega

lemma Fits.plus' (hx : Fits q x) (hy : Fits q y) :
    Fits (q+1) (plus (q+1) x y) := by
  unfold Fits at *
  rw [plus_val hx hy, pow_succ]
  omega

def threshold (q b : ℕ) (x y : BitComp ℕ) :=
  quot (q+b) (prod (q+b) x (BitComp.pure (2^b))) y

lemma threshold_steps (q b : ℕ) (x y : BitComp ℕ) :
    (threshold q b x y).steps ≤ x.steps + y.steps + 2*charge (q+b) := by
  unfold threshold
  have h := prod_steps (q+b) x (BitComp.pure (2^b))
  rw [BitComp.pure_steps] at h
  have := quot_steps (q+b) (prod (q+b) x (BitComp.pure (2^b))) y
  omega

lemma threshold_val (hx : Fits q x) (hy : Fits q y) (h : 0 < (y.val : ℝ)) (b : ℕ) :
    (threshold q b x y).val = Nat.floor (((x.val:ℝ)/y.val)*((2^b:ℕ):ℝ)) := by
  have hp : Fits b (BitComp.pure (2^b)) := le_rfl
  have h₁ := wordToNat_natToWord_of_lt (hx.prod' hp).lt
  have h₂ := wordToNat_natToWord_of_lt (hy.mono (Nat.le_add_right q b)).lt
  have h₃ : 0 < y.val := by exact_mod_cast h
  have hh := (binDivMod_spec (q+b+1) (natToWord _ (prod (q+b) x (BitComp.pure (2^b))).val)
    (natToWord _ y.val) (by rw [h₂]; exact h₃)).1
  unfold threshold quot
  simp only [BitComp.bind_val, BitComp.map_val]
  rw [hh,h₁,h₂,prod_val (hx.mono (Nat.le_add_right q b)) (hp.mono (Nat.le_add_left b q)),
    div_mul_eq_mul_div, ← Nat.cast_mul, PathFraction.floor_ratio _ _ h₃]
  rfl

end WUP.ADAPTGradients.PathReg
