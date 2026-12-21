import WUP.GeneralTomography.CompiledSpaceCore


noncomputable section
namespace WUP.GeneralTomography.PublicSchedule
open WUP.Foundations WUP.BlockEncoding
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

/-- Integer straight-line schedule. Each primitive is charged at quadratic cost
in a conservative operand width, with a further linear factor for scans
such as the ceiling binary logarithm. Repeated subexpressions are charged
on every use. -/
structure PrecCalc where
  val : ℕ
  work : ℕ

namespace PrecCalc

def lit (n : ℕ) : PrecCalc := ⟨n,n+1⟩

def op (x y : PrecCalc) (z : ℕ) : PrecCalc :=
  ⟨z, x.work + y.work + 32*(x.val+y.val+16)^3⟩

def plus (x y : PrecCalc) := op x y (x.val + y.val)
def times (x y : PrecCalc) := op x y (x.val * y.val)
def twicePow (x : PrecCalc) := op x (lit 0) (x.val ^ 2)
def log (x : PrecCalc) := op x (lit 0) (Nat.clog 2 x.val)
def round (x : PrecCalc) := op x (lit 0) (2 ^ Nat.clog 2 x.val)
def positive (x : PrecCalc) := op x (lit 0) (max 1 x.val)
def widthPow (a : ℕ) := op (lit a) (lit 0) (2 ^ (a+1))

def Fits (R : ℝ) (x : PrecCalc) (i : ℕ) : Prop :=
  (x.val:ℝ) ≤ R^i ∧ (x.work:ℝ) ≤ R^i

variable {R : ℝ} {x y : PrecCalc} {i j : ℕ}

lemma Fits.literal {n : ℕ} (h : 1024 ≤ R) (hn : (n:ℝ) ≤ R^i) : Fits R (lit n) (i+1) := by
  have hr : 1 ≤ R := by linarith
  have hu := one_le_pow₀ hr (n := i)
  have hm := mul_le_mul_of_nonneg_left (show 2 ≤ R by linarith) (show 0 ≤ R^i by positivity)
  unfold Fits lit
  simp only [Nat.cast_add, Nat.cast_one, pow_succ]
  constructor <;> linarith

lemma Fits.binary {z : ℕ} (h : 1024 ≤ R) (hx : Fits R x i) (hy : Fits R y j)
    (hz : z ≤ (x.val+y.val+16)^3) :
    Fits R (op x y z) (3*(max i j+1)+1) := by
  have hr : 1 ≤ R := by linarith
  let d := max i j
  have hp : 1 ≤ R^d := one_le_pow₀ hr
  have hi := pow_le_pow_right₀ hr (le_max_left i j)
  have hj := pow_le_pow_right₀ hr (le_max_right i j)
  have hs : (x.val:ℝ)+y.val+16 ≤ R^(d+1) := by
    rw [pow_succ]
    have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ R^d by positivity)
    linarith only [hmul, hp, hx.1.trans hi, hy.1.trans hj]
  have hc : (((x.val+y.val+16)^3:ℕ):ℝ) ≤ R^(3*(d+1)) := by
    rw [Nat.mul_comm, pow_mul]
    push_cast
    gcongr
  have hd := pow_le_pow_right₀ hr (by omega : d ≤ 3*(d+1))
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ R^(3*(d+1)) by positivity)
  change (z:ℝ) ≤ R^(3*(d+1)+1) ∧ ((x.work+y.work+32*(x.val+y.val+16)^3:ℕ):ℝ) ≤ R^(3*(d+1)+1)
  rw [pow_succ, Nat.cast_add, Nat.cast_add x.work y.work, Nat.cast_mul, Nat.cast_ofNat]
  constructor
  · exact ((Nat.cast_le.mpr hz).trans hc).trans (by nlinarith)
  · linarith only [hm,hc,(hx.2.trans hi).trans hd,(hy.2.trans hj).trans hd,
      zero_le_one.trans (one_le_pow₀ hr (n:=3*(d+1)))]

lemma Fits.plus (h : 1024 ≤ R) (hx : Fits R x i) (hy : Fits R y j) :
    Fits R (PrecCalc.plus x y) (3*(max i j+1)+1) :=
  binary h hx hy ((show x.val+y.val ≤ x.val+y.val+16 by omega).trans
    (Nat.le_self_pow (by decide) _))

lemma Fits.times (h : 1024 ≤ R) (hx : Fits R x i) (hy : Fits R y j) :
    Fits R (PrecCalc.times x y) (3*(max i j+1)+1) := by
  apply binary h hx hy
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 1 ≤ x.val+y.val+16) (by decide : 2 ≤ 3))
  rw [sq]
  gcongr <;> omega

lemma Fits.zero (_h : 1024 ≤ R) : Fits R (lit 0) 0 := by simp [Fits, lit]

lemma Fits.twicePow (h : 1024 ≤ R) (hx : Fits R x i) :
    Fits R x.twicePow (3*(max i 0+1)+1) := by
  apply binary h hx (zero h)
  gcongr <;> omega

lemma Fits.log (h : 1024 ≤ R) (hx : Fits R x i) :
    Fits R x.log (3*(max i 0+1)+1) := by
  apply binary h hx (zero h)
  exact (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=x.val)).le).trans
    ((show x.val ≤ x.val+(lit 0).val+16 by omega).trans (Nat.le_self_pow (by decide) _))

lemma Fits.round (h : 1024 ≤ R) (hx : Fits R x i) :
    Fits R x.round (3*(max i 0+1)+1) := by
  apply binary h hx (zero h)
  by_cases hz : x.val = 0
  · rw [hz]
    decide
  have hb := pow_clog_two_le_two_mul (N:=x.val) (by omega)
  refine hb.trans ?_
  change 2*x.val ≤ (x.val+0+16)^3
  nlinarith [Nat.zero_le (x.val^3)]

lemma Fits.positive (h : 1024 ≤ R) (hx : Fits R x i) :
    Fits R x.positive (3*(max i 0+1)+1) := by
  apply binary h hx (zero h)
  exact (show max 1 x.val ≤ x.val+(lit 0).val+16 by omega).trans (Nat.le_self_pow (by decide) _)

lemma Fits.widthPow {a : ℕ} (h : 1024 ≤ R) (ha : (2:ℝ)^a ≤ R) :
    Fits R (PrecCalc.widthPow a) 10 := by
  have hn : (a:ℝ) ≤ R := le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=a)).le) ha
  have hh := (literal (i:=1) h (by simpa using hn : (a:ℝ) ≤ R^1))
  have hw := (binary (z:=0) h hh (zero h) (Nat.zero_le _)).2
  refine ⟨?_,hw⟩
  change ((2^(a+1):ℕ):ℝ) ≤ R^10
  push_cast
  rw [pow_succ]
  exact (mul_le_mul ha (by linarith : 2 ≤ R) (by norm_num) (by linarith)).trans
    (by rw [← sq]; exact pow_le_pow_right₀ (by linarith) (by decide))

end PrecCalc
end WUP.GeneralTomography.PublicSchedule


