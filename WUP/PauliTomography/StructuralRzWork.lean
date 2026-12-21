import WUP.PauliTomography.StructuralMain1AndE4Core

/-! Integer expression programs for the exact Euler and Taylor recurrences
in `rzFiniteEntryMat`. The tree deliberately recomputes shared subexpressions.
Powers use repeated multiplication and sums use repeated signed addition. -/

namespace WUP.PauliTomography

open WUP.Foundations WUP.GeneralTomography

namespace RzWork

inductive Op where
  | add | sub | mul | quot | clamp | alt | even | odd

/-- The last three nodes inspect a low bit, selecting a sign or zero.
The quotient is Euclidean, including the negative angle case. -/
def Op.eval : Op → ℤ → ℤ → ℤ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .quot, a, b => a / b
  | .clamp, a, _ => (a.toNat : ℤ)
  | .alt, a, b => (if a.toNat % 2 = 0 then (1 : ℤ) else -1) * b
  | .even, a, b => if a.toNat % 2 = 0 then b else 0
  | .odd, a, b => if a.toNat % 2 = 1 then b else 0

inductive Expr where
  | lit (n : ℤ)
  | bin (op : Op) (a b : Expr)

namespace Expr

def eval : Expr → ℤ
  | .lit n => n
  | .bin op a b => op.eval a.eval b.eval

/-- Total source size in nodes plus the magnitude bits of all literals. -/
def size : Expr → ℕ
  | .lit n => Nat.clog 2 (n.natAbs + 1) + 1
  | .bin _ a b => a.size + b.size + 1

def steps : Expr → ℕ
  | .lit _ => 1
  | .bin _ a b => a.steps + b.steps + 1

/-- Largest absolute operand or result produced anywhere in the program. -/
def peak : Expr → ℕ
  | .lit n => n.natAbs
  | .bin op a b => max (max a.peak b.peak) (op.eval a.eval b.eval).natAbs

lemma steps_le (e : Expr) : e.steps ≤ e.size := by
  induction e <;> simp only [steps, size] <;> omega

lemma eval_le (e : Expr) : e.eval.natAbs ≤ e.peak := by
  cases e with
  | lit => exact le_rfl
  | bin => exact le_max_right _ _

private lemma quot_bound (a b : ℤ) : (a / b).natAbs ≤ a.natAbs + b.natAbs := by
  by_cases h : b = 0
  · simp [h]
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
  omega

private lemma op_bound (op : Op) (a b : ℤ) :
    (op.eval a b).natAbs ≤ max (a.natAbs + b.natAbs) (a.natAbs * b.natAbs) := by
  cases op with
  | mul => simp [Op.eval, Int.natAbs_mul]
  | add => exact (Int.natAbs_add_le a b).trans (le_max_left _ _)
  | sub =>
    rw [Op.eval, sub_eq_add_neg]
    exact (Int.natAbs_add_le a (-b)).trans (by simp)
  | quot => exact (quot_bound a b).trans (le_max_left _ _)
  | clamp => simp only [Op.eval]; omega
  | alt | even | odd => simp only [Op.eval]; split <;> simp

theorem peak_lt (e : Expr) : e.peak < 2 ^ e.size := by
  induction e with
  | lit n =>
    have h := Nat.le_pow_clog (by decide : 1 < 2) (n.natAbs + 1)
    simp only [peak, size, pow_succ]
    omega
  | bin op a b ha hb =>
    have ha' := a.eval_le.trans_lt ha
    have hb' := b.eval_le.trans_lt hb
    have h₁ : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by decide) (by omega)
    have h₂ : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by decide) (by omega)
    have hp : a.eval.natAbs * b.eval.natAbs ≤ 2 ^ (a.size + b.size) := by
      rw [pow_add]
      exact Nat.mul_le_mul ha'.le hb'.le
    have := op_bound op a.eval b.eval
    simp only [peak, size, pow_succ]
    omega

lemma lit_le (z : ℤ) {w : ℕ} (h : z.natAbs < 2 ^ w) : (lit z).size ≤ w + 1 :=
  Nat.add_le_add_right ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h) _

lemma index_le (k : ℕ) : (lit k).size ≤ k + 1 :=
  lit_le _ (by simpa using (Nat.lt_two_pow_self (n := k)))

def power (x : ℕ) : ℕ → Expr
  | 0 => lit 1
  | k + 1 => bin .mul (power x k) (lit x)

@[simp] lemma power_eval (x k : ℕ) : (power x k).eval = ((x ^ k : ℕ) : ℤ) := by
  induction k <;> simp_all [power, eval, Op.eval, pow_succ]

lemma power_le (x k : ℕ) (hx : x ≤ 3) : (power x k).size ≤ 5 * k + 2 := by
  induction k with
  | zero => exact lit_le _ (w := 1) (by decide)
  | succ k ih =>
    simp only [power, size] at *
    have h := index_le x
    unfold size at h
    omega

def sum (f : ℕ → Expr) : ℕ → Expr
  | 0 => lit 0
  | n+1 => bin .add (sum f n) (f n)

lemma sum_eval (f : ℕ → Expr) (n : ℕ) :
    (sum f n).eval = ∑ k ∈ Finset.range n, (f k).eval := by
  induction n <;> simp_all [sum, eval, Op.eval, Finset.sum_range_succ]

lemma sum_le (f : ℕ → Expr) (n K : ℕ) (h : ∀ k < n, (f k).size ≤ K) :
    (sum f n).size ≤ 1 + n * (K + 1) := by
  induction n with
  | zero => simpa only [sum, zero_mul, add_zero] using lit_le 0 (w := 0) (by decide)
  | succ n ih =>
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h n (by omega)
    rw [sum, size, Nat.succ_mul]
    omega

end Expr
open Expr


def piTerm (u k : ℕ) : Expr :=
  let t := 2 * k + 1
  let a := bin .mul (lit 4) (power 2 (2 * u + 10))
  let q := fun x => bin .quot a (bin .mul (lit t) (power x t))
  bin .alt (lit k) (bin .add (q 2) (q 3))

def piProg (u : ℕ) := Expr.sum (piTerm u) (u+4)

theorem piProg_eval (u : ℕ) : (piProg u).eval = piApproxFixed u := by
  rw [piProg, sum_eval]
  unfold piApproxFixed
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [piTerm, eval, Op.eval, power_eval, Int.toNat_natCast, Int.natCast_ediv,
    Nat.cast_mul, Nat.cast_ofNat]
  rfl

def piPrec (θ : RatPair) (b : ℕ) := b + (Nat.clog 2 (θ.num.natAbs + 1) + 4) + 10

def reduced (θ : RatPair) (b : ℕ) : Expr :=
  let u := piPrec θ b
  let f := power 2 (2 * u + 10)
  let p := bin .mul (lit θ.den) (bin .mul (lit 2) (piProg u))
  let n := bin .mul (lit θ.num) f
  let r := bin .sub n (bin .mul (bin .quot n p) p)
  bin .clamp (bin .quot (bin .mul r (power 2 (2 * b + 40))) (bin .mul (lit θ.den) f)) (lit 0)

def taylor (B : ℕ) (x : Expr) : ℕ → Expr
  | 0 => power 2 B
  | k+1 => bin .quot (bin .mul (taylor B x k) x) (bin .mul (lit (k+1 : ℕ)) (power 2 B))

lemma taylor_eval (B : ℕ) (x : Expr) (h : 0 ≤ x.eval) (k : ℕ) :
    (taylor B x k).eval = (taylorTermFixed B x.eval.toNat k : ℤ) := by
  induction k with
  | zero => exact power_eval _ _
  | succ k ih =>
    rw [taylor, taylorTermFixed]
    simp only [eval, Op.eval, ih, power_eval, Int.natCast_ediv, Nat.cast_mul, Int.toNat_of_nonneg h]

def component (B : ℕ) (x : Expr) (sinPart : Bool) (k : ℕ) : Expr :=
  let t := bin .alt (bin .quot (lit k) (lit 2)) (taylor B x k)
  bin (if sinPart then .odd else .even) (lit k) t

def trig (θ : RatPair) (b : ℕ) (sinPart : Bool) :=
  Expr.sum (component (2 * b + 40) (reduced θ b) sinPart) (20 + b)

private lemma divGuard (a b : ℤ) : (if b = 0 then 0 else a / b) = a / b := by
  split <;> simp_all

set_option maxHeartbeats 1200000 in
theorem trig_eval (θ : RatPair) (b : ℕ) :
    ((trig θ b false).eval, (trig θ b true).eval) = rzApproxFixed θ b := by
  have h : 0 ≤ (reduced θ b).eval := by
    rw [reduced, eval, Op.eval]
    positivity
  have hx : (reduced θ b).eval.toNat =
      let u := piPrec θ b
      let n := θ.num * ((2 ^ (2*u+10) : ℕ) : ℤ)
      let d := (θ.den : ℤ) * (2 * piApproxFixed u)
      let q := if d = 0 then 0 else n / d
      ((n - q * d) * ((2 ^ (2*b+40) : ℕ) : ℤ) / ((θ.den : ℤ) * ((2 ^ (2*u+10) : ℕ) : ℤ))).toNat := by
    simp only [reduced, eval, Op.eval, piProg_eval, power_eval, Int.toNat_natCast]
    rw [divGuard]
  unfold trig rzApproxFixed
  rw [sum_eval, sum_eval]
  have hk : ∀ k : ℕ, ((k : ℤ) / 2).toNat = k / 2 := fun k => by
    simpa only [Int.natCast_ediv, Nat.cast_ofNat] using Int.toNat_natCast (k/2)
  apply Prod.ext <;> dsimp only <;> refine Finset.sum_congr rfl fun k _ => ?_ <;>
    simp only [component, eval, Op.eval, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast,
      taylor_eval _ _ h, hx, piPrec, hk] <;> rfl

def rounded (θ : RatPair) (b : ℕ) (sinPart : Bool) :=
  bin .quot (bin .add (trig θ b sinPart) (power 2 (b+39))) (power 2 (b+40))

def entry (θ : RatPair) (b : ℕ) (x y : QubitVec 1) : Expr × Expr :=
  if x = y then
    (rounded θ b false, if x 0 = 0 then bin .sub (lit 0) (rounded θ b true) else rounded θ b true)
  else (lit 0, lit 0)

theorem entry_eval (θ : RatPair) (b : ℕ) (x y : QubitVec 1) :
    ((entry θ b x y).1.eval, (entry θ b x y).2.eval) = rzFiniteEntryMat θ b x y := by
  dsimp only [rzFiniteEntryMat, Matrix.of_apply]
  rw [← trig_eval]
  unfold entry
  split_ifs <;> simp only [rounded, eval, Op.eval, power_eval, zero_sub]

lemma size_bin (op : Op) (a b : Expr) :
    (bin op a b).size = a.size + b.size + 1 := rfl

private lemma h0 : (lit 0).size ≤ 1 := lit_le 0 (w := 0) (by decide)
private lemma h2 : (lit 2).size ≤ 3 := lit_le 2 (w := 2) (by decide)
private lemma h4 : (lit 4).size ≤ 4 := lit_le 4 (w := 3) (by decide)

lemma piTerm_le (u k : ℕ) :
    (piTerm u k).size ≤ 20 * u + 32 * k + 160 := by
  simp only [piTerm, size_bin]
  have := power_le 2 (2 * u + 10) (by decide)
  have := power_le 2 (2 * k + 1) (by decide)
  have := power_le 3 (2 * k + 1) (by decide)
  have := index_le (2 * k + 1)
  have := index_le k
  have := h4
  omega

lemma piProg_le {u X : ℕ} (hu : u + 4 ≤ X) (hx : 64 ≤ X) :
    (piProg u).size ≤ 64 * X ^ 2 := by
  have h := Expr.sum_le (piTerm u) (u + 4) (60 * X)
    (fun k hk => (piTerm_le u k).trans (by omega))
  unfold piProg
  apply h.trans
  have := Nat.mul_le_mul_right (60 * X + 1) hu
  nlinarith

lemma reduced_le (θ : RatPair) (b : ℕ) {w : ℕ}
    (hn : θ.num.natAbs < 2 ^ w) (hd : θ.den < 2 ^ w) :
    (reduced θ b).size ≤ 150 * (w+b+64) ^ 2 := by
  have hc : Nat.clog 2 (θ.num.natAbs + 1) ≤ w :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hn
  have hu : piPrec θ b + 4 ≤ w+b+64 := by unfold piPrec; omega
  have := piProg_le hu (by omega)
  have := power_le 2 (2 * piPrec θ b + 10) (by decide)
  have := power_le 2 (2 * b + 40) (by decide)
  have := lit_le _ hn
  have := lit_le (θ.den : ℤ) (w := w) (by simpa using hd)
  have := h2
  have := h0
  have hX : 64 * (w+b+64) ≤ (w+b+64)^2 := by nlinarith
  simp only [reduced, size_bin]
  omega

lemma taylor_le (B : ℕ) (x : Expr) (k : ℕ) :
    (taylor B x k).size ≤ 5*B + 2 + k * (x.size + k + 5*B + 7) := by
  induction k with
  | zero => simpa [taylor] using power_le 2 B (by decide)
  | succ k ih =>
    rw [taylor]
    simp only [size_bin]
    have := index_le (k+1)
    have := power_le 2 B (by decide)
    nlinarith

lemma component_le (B : ℕ) (x : Expr) (sp : Bool) (k : ℕ) :
    (component B x sp k).size ≤ 5*B + 2 + k * (x.size + k + 5*B + 7) + 2*k + 10 := by
  simp only [component, size_bin]
  have := taylor_le B x k
  have := index_le k
  have := h2
  omega

lemma trig_le (θ : RatPair) (b : ℕ) (sp : Bool) {w : ℕ}
    (hn : θ.num.natAbs < 2 ^ w) (hd : θ.den < 2 ^ w) :
    (trig θ b sp).size ≤ 200 * (w+b+64) ^ 4 := by
  let X := w+b+64
  have hX : 64 ≤ X := by unfold X; omega
  have hb : 20 + b ≤ X := by unfold X; omega
  have hr : (reduced θ b).size ≤ 150 * X ^ 2 := reduced_le θ b hn hd
  have hl : 64 * X ≤ X ^ 2 := by nlinarith
  have hm : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h : ∀ k < 20 + b, (component (2*b+40) (reduced θ b) sp k).size ≤ 180 * X^3 := by
    intro k hk
    apply (component_le _ _ _ _).trans
    have hu : (reduced θ b).size + k + 5*(2*b+40) + 7 ≤ 160 * X^2 := by omega
    have ht := Nat.mul_le_mul (show k ≤ X by omega) hu
    rw [show X * (160 * X ^ 2) = 160 * X ^ 3 by ring] at ht
    omega
  apply (Expr.sum_le _ _ _ h).trans
  change _ ≤ 200 * X ^ 4
  have ht := Nat.mul_le_mul_right (180 * X ^ 3 + 1) hb
  have hu : X ^ 3 ≤ X ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [show X * (180 * X ^ 3 + 1) = 180 * X ^ 4 + X by ring] at ht
  omega

lemma rounded_le (θ : RatPair) (b : ℕ) (sp : Bool) {w : ℕ}
    (hn : θ.num.natAbs < 2 ^ w) (hd : θ.den < 2 ^ w) :
    (rounded θ b sp).size ≤ 220 * (w+b+64) ^ 4 := by
  have := trig_le θ b sp hn hd
  have := power_le 2 (b+39) (by decide)
  have := power_le 2 (b+40) (by decide)
  have h : w+b+64 ≤ (w+b+64)^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < w+b+64 by omega) (show 1 ≤ 4 by decide)
  simp only [rounded, size_bin]
  omega

/-- A common signed word width at every node, including one sign bit. -/
def word (θ : RatPair) (b : ℕ) :=
  (rounded θ b false).size + (rounded θ b true).size + piPrec θ b + b + 16

/-- Count both integer channels, all four entries, and the index and diagonal tests.
The extra precision term reserves a linear scan of the numerator bits. -/
def instructions (θ : RatPair) (b : ℕ) :=
  4 * ((rounded θ b false).steps + (rounded θ b true).steps + 6) + piPrec θ b + b + 8

theorem entry_resources (θ : RatPair) (b : ℕ) (x y : QubitVec 1) :
    let e := entry θ b x y
    (e.1.eval, e.2.eval) = rzFiniteEntryMat θ b x y ∧
    max e.1.peak e.2.peak < 2 ^ (word θ b - 1) ∧
    4 * (e.1.steps + e.2.steps + 2) + piPrec θ b + b ≤ instructions θ b := by
  intro e
  refine ⟨entry_eval _ _ _ _, ?_, ?_⟩
  · have hs : max e.1.size e.2.size ≤ word θ b - 1 := by
      have := h0
      unfold e entry word
      split_ifs <;> simp only [size_bin] <;> omega
    exact max_lt (e.1.peak_lt.trans_le (Nat.pow_le_pow_right (by decide) ((le_max_left _ _).trans hs)))
      (e.2.peak_lt.trans_le (Nat.pow_le_pow_right (by decide) ((le_max_right _ _).trans hs)))
  · unfold instructions e entry
    split_ifs <;> simp only [steps] <;> omega

theorem resources_le (θ : RatPair) (b : ℕ) {w : ℕ}
    (hn : θ.num.natAbs < 2 ^ w) (hd : θ.den < 2 ^ w) :
    word θ b ≤ 10000 * (w+b+64)^4 ∧ instructions θ b ≤ 10000 * (w+b+64)^4 := by
  have := rounded_le θ b false hn hd
  have := rounded_le θ b true hn hd
  have := (rounded θ b true).steps_le
  have := (rounded θ b false).steps_le
  have hc : Nat.clog 2 (θ.num.natAbs + 1) ≤ w :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hn
  have h : w+b+64 ≤ (w+b+64)^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < w+b+64 by omega) (show 1 ≤ 4 by decide)
  unfold word instructions piPrec
  omega

end RzWork

/-- Quadratic elementary integer cost model, charged at the common signed width. -/
def rzEntryWork (θ : RatPair) (b : ℕ) : ℕ :=
  128 * RzWork.word θ b ^ 2 * RzWork.instructions θ b

/-- Both channels of the very same matrix consumed by synthesis, with a
per-entry maximum charged four times. `peak` includes every internal node. -/
theorem rzEntryWork_spec (θ : RatPair) (b : ℕ) (x y : QubitVec 1) :
    let e := RzWork.entry θ b x y
    let W := RzWork.word θ b
    (e.1.eval, e.2.eval) = rzFiniteEntryMat θ b x y ∧
    max e.1.peak e.2.peak < 2^(W-1) ∧
    128 * W^2 * (4 * (e.1.steps + e.2.steps + 2) + RzWork.piPrec θ b + b) ≤ rzEntryWork θ b := by
  obtain ⟨he, hw, hs⟩ := RzWork.entry_resources θ b x y
  exact ⟨he, hw, Nat.mul_le_mul_left _ hs⟩

def rzEntryBudget (w b : ℕ) : ℕ :=
  128 * (10000 * (w+b+64)^4)^3

theorem rzEntryWork_le (θ : RatPair) (b : ℕ) {w : ℕ}
    (hn : θ.num.natAbs < 2^w) (hd : θ.den < 2^w) :
    rzEntryWork θ b ≤ rzEntryBudget w b := by
  obtain ⟨hw, hi⟩ := RzWork.resources_le θ b hn hd
  unfold rzEntryWork rzEntryBudget
  rw [pow_succ _ 2, ← mul_assoc]
  gcongr

theorem rzEntryBudget_mono {w b w' b' : ℕ} (hw : w ≤ w') (hb : b ≤ b') :
    rzEntryBudget w b ≤ rzEntryBudget w' b' := by
  unfold rzEntryBudget
  gcongr

end WUP.PauliTomography
