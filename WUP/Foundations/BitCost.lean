import WUP.Foundations

/-!
# Executable Bit-Level Classical Cost Model (`WUP.Foundations.BitCost`)

Provides a **100% computable** (ZERO `noncomputable` anywhere in the file!)
bit-circuit classical computation model `BitComp α` built strictly from 1-bit Boolean
gate primitives (`bNot`, `bAnd`, `bOr`, `bXor`, `bMux` = 1 bit-op each), together with
verified fixed-width arithmetic, sorting, median, order statistics, Pauli deduplication
and `GF(2)` Gaussian elimination, dyadic CDF sampling, and all six domain classical
controllers used in Main Theorems 1 & 2, Proposition E.4, Theorem H.8, and Corollary L.1.

Imports ONLY `WUP.Foundations` (acyclic base layer).
-/

namespace WUP.Foundations

open BigOperators Matrix

/-! ## Section 1: `BitComp` Monad & 1-Bit Logic Gate Primitives -/

section BitCompCore

/-- Explicit executable classical computation carrying both its computed value `val`
    and its exact structural 1-bit gate count `steps`. -/
structure BitComp (α : Type) where
  val : α
  steps : ℕ

namespace BitComp

/-- Zero-cost pure value. -/
def pure {α : Type} (a : α) : BitComp α := ⟨a, 0⟩

/-- Sequential composition adding step counts. -/
def bind {α β : Type} (c : BitComp α) (f : α → BitComp β) : BitComp β :=
  let r := f c.val
  ⟨r.val, c.steps + r.steps⟩

/-- Zero-cost structural rewiring / output projection. -/
def map {α β : Type} (f : α → β) (c : BitComp α) : BitComp β :=
  ⟨f c.val, c.steps⟩

@[simp] lemma pure_val {α : Type} (a : α) : (pure a).val = a := rfl
@[simp] lemma pure_steps {α : Type} (a : α) : (pure a).steps = 0 := rfl
@[simp] lemma bind_val {α β : Type} (c : BitComp α) (f : α → BitComp β) :
    (c.bind f).val = (f c.val).val := rfl
@[simp] lemma bind_steps {α β : Type} (c : BitComp α) (f : α → BitComp β) :
    (c.bind f).steps = c.steps + (f c.val).steps := rfl
@[simp] lemma map_val {α β : Type} (f : α → β) (c : BitComp α) :
    (c.map f).val = f c.val := rfl
@[simp] lemma map_steps {α β : Type} (f : α → β) (c : BitComp α) :
    (c.map f).steps = c.steps := rfl

/-- Bounded `n`-step iteration summing bit-ops across `0, 1, ..., n - 1`. -/
def iter {α : Type} : (n : ℕ) → α → (Fin n → α → BitComp α) → BitComp α
  | 0, init, _ => pure init
  | n + 1, init, step =>
      (iter n init (fun i => step i.castSucc)).bind (fun acc => step (Fin.last n) acc)

lemma iter_steps_le {α : Type} :
    ∀ (n : ℕ) (init : α) (step : Fin n → α → BitComp α) (C : ℕ),
      (∀ i a, (step i a).steps ≤ C) → (iter n init step).steps ≤ n * C
  | 0, _, _, _, _ => by simp [iter]
  | n + 1, init, step, C, hC => by
      simp only [iter, bind_steps]
      have ih := iter_steps_le n init (fun i => step i.castSucc) C (fun i a => hC i.castSucc a)
      have hlast := hC (Fin.last n) (iter n init (fun i => step i.castSucc)).val
      calc (iter n init (fun i => step i.castSucc)).steps + (step (Fin.last n) _).steps
          ≤ n * C + C := Nat.add_le_add ih hlast
        _ = (n + 1) * C := by rw [Nat.succ_mul]

/-- Evaluate a `Fin n`-indexed family of computations and sum their step counts. -/
def mapFin {α : Type} : (n : ℕ) → (Fin n → BitComp α) → BitComp (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, f =>
      (mapFin n (fun i => f i.castSucc)).bind fun rest =>
        (f (Fin.last n)).map fun lastVal => Fin.snoc rest lastVal

lemma mapFin_val {α : Type} :
    ∀ (n : ℕ) (f : Fin n → BitComp α) (i : Fin n), (mapFin n f).val i = (f i).val
  | 0, _, i => i.elim0
  | n + 1, f, i => by
      refine Fin.lastCases ?_ ?_ i
      · simp [mapFin]
      · intro j
        simp only [mapFin, bind_val, map_val, Fin.snoc_castSucc]
        exact mapFin_val n (fun k => f k.castSucc) j

lemma mapFin_steps_eq {α : Type} :
    ∀ (n : ℕ) (f : Fin n → BitComp α), (mapFin n f).steps = ∑ i : Fin n, (f i).steps
  | 0, _ => by simp [mapFin]
  | n + 1, f => by
      simp only [mapFin, bind_steps, map_steps, Fin.sum_univ_castSucc]
      rw [mapFin_steps_eq n (fun k => f k.castSucc)]

lemma mapFin_steps_le {α : Type} (n : ℕ) (f : Fin n → BitComp α) (C : ℕ)
    (hC : ∀ i, (f i).steps ≤ C) : (mapFin n f).steps ≤ n * C := by
  rw [mapFin_steps_eq]
  calc ∑ i : Fin n, (f i).steps ≤ ∑ _i : Fin n, C := Finset.sum_le_sum fun i _ => hC i
    _ = n * C := by simp [Finset.sum_const, Fintype.card_fin]

end BitComp

/-! ### Verified 1-Bit Logic Gate Primitives (1 step each) -/

/-- 1-bit NOT gate (1 bit-op). -/
def bNot (a : Bool) : BitComp Bool := ⟨!a, 1⟩

/-- 1-bit AND gate (1 bit-op). -/
def bAnd (a b : Bool) : BitComp Bool := ⟨a && b, 1⟩

/-- 1-bit OR gate (1 bit-op). -/
def bOr (a b : Bool) : BitComp Bool := ⟨a || b, 1⟩

/-- 1-bit XOR gate (1 bit-op). -/
def bXor (a b : Bool) : BitComp Bool := ⟨xor a b, 1⟩

/-- 1-bit 2-to-1 MUX gate (1 bit-op). -/
def bMux (sel a b : Bool) : BitComp Bool := ⟨if sel then a else b, 1⟩

/-- 1-bit equality gate built from `bXor` + `bNot` (2 bit-ops). -/
def bEq (a b : Bool) : BitComp Bool := (bXor a b).bind bNot

lemma bEq_val (a b : Bool) : (bEq a b).val = decide (a = b) := by
  cases a <;> cases b <;> rfl

lemma bEq_steps (a b : Bool) : (bEq a b).steps = 2 := rfl

/-- 1-bit full adder built strictly from 2 `bXor`, 2 `bAnd`, 1 `bOr` (5 bit-ops). -/
def fullAdder (a b cin : Bool) : BitComp (Bool × Bool) :=
  (bXor a b).bind fun ab =>
    (bXor ab cin).bind fun s =>
      (bAnd a b).bind fun c1 =>
        (bAnd ab cin).bind fun c2 =>
          (bOr c1 c2).map fun cout => (s, cout)

lemma fullAdder_steps (a b cin : Bool) : (fullAdder a b cin).steps = 5 := rfl

lemma fullAdder_spec (a b cin : Bool) :
    (fullAdder a b cin).val.1.toNat + 2 * (fullAdder a b cin).val.2.toNat =
      a.toNat + b.toNat + cin.toNat := by
  cases a <;> cases b <;> cases cin <;> rfl

/-- 1-bit full subtractor (`a - b - bin = diff - 2 * bout`) built from 7 1-bit gates. -/
def fullSubtractor (a b bin : Bool) : BitComp (Bool × Bool) :=
  (bXor a b).bind fun ab =>
    (bXor ab bin).bind fun d =>
      (bNot a).bind fun na =>
        (bAnd na b).bind fun b1 =>
          (bNot ab).bind fun nab =>
            (bAnd nab bin).bind fun b2 =>
              (bOr b1 b2).map fun bout => (d, bout)

lemma fullSubtractor_steps (a b bin : Bool) : (fullSubtractor a b bin).steps = 7 := rfl

lemma fullSubtractor_spec (a b bin : Bool) :
    a.toNat + 2 * (fullSubtractor a b bin).val.2.toNat =
      b.toNat + bin.toNat + (fullSubtractor a b bin).val.1.toNat := by
  cases a <;> cases b <;> cases bin <;> rfl

end BitCompCore

/-! ## Section 2: Fixed-Width `BitWord w` Unsigned & Signed Two's-Complement Arithmetic -/

section FixedWidthArithmetic

/-- Fixed-width `w`-bit binary word (LSB at index `0`, MSB at index `w - 1`). -/
abbrev BitWord (w : ℕ) : Type := Fin w → Bool

/-- All-zero `w`-bit word. -/
def zeroWord (w : ℕ) : BitWord w := fun _ => false

/-- Prepend LSB `b` to a `w`-bit word. -/
def consBit {w : ℕ} (b : Bool) (x : BitWord w) : BitWord (w + 1) :=
  Fin.cons (α := fun _ => Bool) b x

/-- Append MSB `b` to a `w`-bit word. -/
def snocBit {w : ℕ} (x : BitWord w) (b : Bool) : BitWord (w + 1) :=
  Fin.snoc (α := fun _ => Bool) x b

/-- Unsigned integer value of a `w`-bit word (`< 2^w`). -/
def wordToNat : {w : ℕ} → BitWord w → ℕ
  | 0, _ => 0
  | _ + 1, x => (x 0).toNat + 2 * wordToNat (fun i => x i.succ)

/-- Encode a natural number into a `w`-bit unsigned word (mod `2^w`). -/
def natToWord : (w : ℕ) → ℕ → BitWord w
  | 0, _ => Fin.elim0
  | w + 1, n => consBit (decide (n % 2 = 1)) (natToWord w (n / 2))

lemma wordToNat_cast {w₁ w₂ : ℕ} (h : w₁ = w₂) (x : BitWord w₁) :
    wordToNat (fun i : Fin w₂ => x ⟨i.val, by omega⟩) = wordToNat x := by
  subst h; rfl

lemma wordToNat_zeroWord : ∀ w : ℕ, wordToNat (zeroWord w) = 0
  | 0 => rfl
  | w + 1 => by
      change (false).toNat + 2 * wordToNat (zeroWord w) = 0
      rw [wordToNat_zeroWord w]; rfl

lemma wordToNat_consBit {w : ℕ} (b : Bool) (x : BitWord w) :
    wordToNat (consBit b x) = b.toNat + 2 * wordToNat x := by
  change (consBit b x 0).toNat + 2 * wordToNat (fun i => consBit b x i.succ) = _
  simp only [consBit, Fin.cons_zero, Fin.cons_succ]

lemma wordToNat_lt : ∀ {w : ℕ} (x : BitWord w), wordToNat x < 2 ^ w
  | 0, _ => by simp [wordToNat]
  | w + 1, x => by
      have ih := wordToNat_lt (fun i : Fin w => x i.succ)
      have hb : (x 0).toNat ≤ 1 := by cases x 0 <;> decide
      change (x 0).toNat + 2 * wordToNat (fun i : Fin w => x i.succ) < 2 ^ (w + 1)
      rw [pow_succ']
      omega

lemma wordToNat_snocBit : ∀ {w : ℕ} (x : BitWord w) (b : Bool),
    wordToNat (snocBit x b) = wordToNat x + 2 ^ w * b.toNat
  | 0, x, b => by
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      change (snocBit x b 0).toNat + 2 * 0 = 0 + 1 * b.toNat
      rw [h0]; simp only [snocBit, Fin.snoc_last]; omega
  | w + 1, x, b => by
      have h0 : (0 : Fin (w + 2)) = (0 : Fin (w + 1)).castSucc := rfl
      have htail : (fun i : Fin (w + 1) => snocBit x b i.succ) =
          snocBit (fun i : Fin w => x i.succ) b := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · have : (Fin.last w).succ = Fin.last (w + 1) := rfl
          rw [this]; simp only [snocBit, Fin.snoc_last]
        · intro j
          have : j.castSucc.succ = j.succ.castSucc := rfl
          rw [this]; simp only [snocBit, Fin.snoc_castSucc]
      change (snocBit x b 0).toNat + 2 * wordToNat (fun i => snocBit x b i.succ) = _
      rw [h0, htail, wordToNat_snocBit (fun i => x i.succ) b]
      simp only [snocBit, Fin.snoc_castSucc]
      change (x 0).toNat + 2 * (wordToNat (fun i => x i.succ) + 2 ^ w * b.toNat) =
        (x 0).toNat + 2 * wordToNat (fun i => x i.succ) + 2 ^ (w + 1) * b.toNat
      rw [pow_succ']; ring

lemma snocBit_init_self {w : ℕ} (x : BitWord (w + 1)) :
    snocBit (fun i : Fin w => x i.castSucc) (x (Fin.last w)) = x := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [snocBit]
  · intro j; simp [snocBit]

lemma wordToNat_natToWord : ∀ (w n : ℕ), wordToNat (natToWord w n) = n % 2 ^ w
  | 0, n => by simp [wordToNat, Nat.mod_one]
  | w + 1, n => by
      simp only [natToWord, wordToNat_consBit]
      rw [wordToNat_natToWord w (n / 2)]
      have hmod : (decide (n % 2 = 1)).toNat = n % 2 := by
        by_cases h : n % 2 = 1
        · simp [h]
        · simp [h]; omega
      rw [hmod, pow_succ']
      have hdiv := Nat.mod_mul_right_div_self n 2 (2 ^ w)
      have hrem : n % (2 * 2 ^ w) % 2 = n % 2 := Nat.mod_mul_right_mod n 2 (2 ^ w)
      have hdm := Nat.div_add_mod (n % (2 * 2 ^ w)) 2
      omega

lemma wordToNat_natToWord_of_lt {w n : ℕ} (hn : n < 2 ^ w) :
    wordToNat (natToWord w n) = n := by
  rw [wordToNat_natToWord, Nat.mod_eq_of_lt hn]

lemma natToWord_wordToNat : ∀ {w : ℕ} (x : BitWord w), natToWord w (wordToNat x) = x
  | 0, x => funext fun i => i.elim0
  | w + 1, x => by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp only [natToWord, consBit, Fin.cons_zero]
        change decide (((x 0).toNat + 2 * wordToNat (fun j => x j.succ)) % 2 = 1) = x 0
        cases x 0 <;> simp
      · intro j
        simp only [natToWord, consBit, Fin.cons_succ]
        have hdiv : ((x 0).toNat + 2 * wordToNat (fun k => x k.succ)) / 2 =
            wordToNat (fun k => x k.succ) := by
          cases x 0
          · simp
          · simp; omega
        change natToWord w (((x 0).toNat + 2 * wordToNat (fun k => x k.succ)) / 2) j = x j.succ
        rw [hdiv, natToWord_wordToNat (fun k => x k.succ)]

lemma wordToNat_inj {w : ℕ} {x y : BitWord w} (h : wordToNat x = wordToNat y) : x = y := by
  rw [← natToWord_wordToNat x, ← natToWord_wordToNat y, h]

/-- Bitwise `w`-bit MUX (`w` steps). -/
def wordMux (w : ℕ) (sel : Bool) (x y : BitWord w) : BitComp (BitWord w) :=
  BitComp.mapFin w fun i => bMux sel (x i) (y i)

lemma wordMux_val (w : ℕ) (sel : Bool) (x y : BitWord w) :
    (wordMux w sel x y).val = if sel then x else y := by
  funext i
  rw [wordMux, BitComp.mapFin_val]
  cases sel <;> rfl

lemma wordMux_steps (w : ℕ) (sel : Bool) (x y : BitWord w) :
    (wordMux w sel x y).steps = w := by
  rw [wordMux, BitComp.mapFin_steps_eq]
  simp [bMux]

/-- Bitwise `w`-bit NOT (`w` steps). -/
def wordNot (w : ℕ) (x : BitWord w) : BitComp (BitWord w) :=
  BitComp.mapFin w fun i => bNot (x i)

lemma wordNot_val (w : ℕ) (x : BitWord w) (i : Fin w) :
    (wordNot w x).val i = !(x i) := by
  rw [wordNot, BitComp.mapFin_val]; rfl

lemma wordNot_steps (w : ℕ) (x : BitWord w) : (wordNot w x).steps = w := by
  rw [wordNot, BitComp.mapFin_steps_eq]; simp [bNot]

lemma wordToNat_wordNot : ∀ (w : ℕ) (x : BitWord w),
    wordToNat (wordNot w x).val + wordToNat x = 2 ^ w - 1
  | 0, _ => rfl
  | w + 1, x => by
      have h0 : (wordNot (w + 1) x).val 0 = !(x 0) := wordNot_val (w + 1) x 0
      have htl : (fun i : Fin w => (wordNot (w + 1) x).val i.succ) =
          (wordNot w (fun i => x i.succ)).val := by
        funext i; rw [wordNot_val, wordNot_val]
      have ih := wordToNat_wordNot w (fun i => x i.succ)
      have hpow : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by norm_num)
      change ((wordNot (w + 1) x).val 0).toNat + 2 * wordToNat (fun i => (wordNot (w + 1) x).val i.succ) +
        ((x 0).toNat + 2 * wordToNat (fun i => x i.succ)) = 2 ^ (w + 1) - 1
      rw [h0, htl, pow_succ']
      cases x 0 <;> simp <;> omega

/-- Bitwise `w`-bit equality check (`3 * w` steps). -/
def wordEq (w : ℕ) (x y : BitWord w) : BitComp Bool :=
  BitComp.iter w true fun i acc => (bEq (x i) (y i)).bind fun eqi => bAnd acc eqi

lemma wordEq_val : ∀ (w : ℕ) (x y : BitWord w), (wordEq w x y).val = decide (x = y)
  | 0, x, y => by
      have hxy : x = y := funext fun i => i.elim0
      simp [wordEq, BitComp.iter, hxy]
  | w + 1, x, y => by
      simp only [wordEq, BitComp.iter, BitComp.bind_val]
      have ih := wordEq_val w (fun i => x i.castSucc) (fun i => y i.castSucc)
      change ((wordEq w (fun i => x i.castSucc) (fun i => y i.castSucc)).val &&
        (bEq (x (Fin.last w)) (y (Fin.last w))).val) = decide (x = y)
      rw [ih, bEq_val]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [hxy, decide_false]
        by_contra h
        have h1 : (fun i : Fin w => x i.castSucc) = (fun i : Fin w => y i.castSucc) := by
          simpa using (Bool.and_eq_true _ _).mp (Bool.eq_true_of_not_eq_false h) |>.1
        have h2 : x (Fin.last w) = y (Fin.last w) := by
          simpa using (Bool.and_eq_true _ _).mp (Bool.eq_true_of_not_eq_false h) |>.2
        exact hxy (funext fun i => Fin.lastCases h2 (fun j => congrFun h1 j) i)

lemma wordEq_steps_le (w : ℕ) (x y : BitWord w) : (wordEq w x y).steps ≤ 3 * w := by
  have h := BitComp.iter_steps_le w true
    (fun i acc => (bEq (x i) (y i)).bind fun eqi => bAnd acc eqi) 3 (fun _ _ => by rfl)
  exact h.trans_eq (Nat.mul_comm w 3)

/-- `w`-bit ripple-carry adder (`5 * w ≤ 8 * w` bit-ops). -/
def rippleAdd : (w : ℕ) → BitWord w → BitWord w → Bool → BitComp (BitWord w × Bool)
  | 0, _, _, cin => BitComp.pure (Fin.elim0, cin)
  | w + 1, x, y, cin =>
      (fullAdder (x 0) (y 0) cin).bind fun r0 =>
        (rippleAdd w (fun i => x i.succ) (fun i => y i.succ) r0.2).map fun rest =>
          (consBit r0.1 rest.1, rest.2)

lemma rippleAdd_steps : ∀ (w : ℕ) (x y : BitWord w) (cin : Bool),
    (rippleAdd w x y cin).steps = 5 * w
  | 0, _, _, _ => rfl
  | w + 1, x, y, cin => by
      simp only [rippleAdd, BitComp.bind_steps, BitComp.map_steps, fullAdder_steps]
      rw [rippleAdd_steps w]; omega

lemma rippleAdd_steps_le (w : ℕ) (x y : BitWord w) (cin : Bool) :
    (rippleAdd w x y cin).steps ≤ 8 * w := by
  rw [rippleAdd_steps]; omega

lemma rippleAdd_spec : ∀ (w : ℕ) (x y : BitWord w) (cin : Bool),
    wordToNat (rippleAdd w x y cin).val.1 + 2 ^ w * (rippleAdd w x y cin).val.2.toNat =
      wordToNat x + wordToNat y + cin.toNat
  | 0, _, _, cin => by simp [rippleAdd, wordToNat]
  | w + 1, x, y, cin => by
      simp only [rippleAdd, BitComp.bind_val, BitComp.map_val, wordToNat_consBit]
      have h0 := fullAdder_spec (x 0) (y 0) cin
      have ih := rippleAdd_spec w (fun i => x i.succ) (fun i => y i.succ) (fullAdder (x 0) (y 0) cin).val.2
      change (fullAdder (x 0) (y 0) cin).val.1.toNat +
          2 * wordToNat (rippleAdd w (fun i => x i.succ) (fun i => y i.succ) (fullAdder (x 0) (y 0) cin).val.2).val.1 +
          2 ^ (w + 1) * (rippleAdd w (fun i => x i.succ) (fun i => y i.succ) (fullAdder (x 0) (y 0) cin).val.2).val.2.toNat =
        (x 0).toNat + 2 * wordToNat (fun i => x i.succ) +
          ((y 0).toNat + 2 * wordToNat (fun i => y i.succ)) + cin.toNat
      rw [pow_succ', mul_assoc]; omega

/-- `w`-bit ripple-borrow subtractor (`7 * w ≤ 8 * w` bit-ops). -/
def rippleSub : (w : ℕ) → BitWord w → BitWord w → Bool → BitComp (BitWord w × Bool)
  | 0, _, _, bin => BitComp.pure (Fin.elim0, bin)
  | w + 1, x, y, bin =>
      (fullSubtractor (x 0) (y 0) bin).bind fun r0 =>
        (rippleSub w (fun i => x i.succ) (fun i => y i.succ) r0.2).map fun rest =>
          (consBit r0.1 rest.1, rest.2)

lemma rippleSub_steps : ∀ (w : ℕ) (x y : BitWord w) (bin : Bool),
    (rippleSub w x y bin).steps = 7 * w
  | 0, _, _, _ => rfl
  | w + 1, x, y, bin => by
      simp only [rippleSub, BitComp.bind_steps, BitComp.map_steps, fullSubtractor_steps]
      rw [rippleSub_steps w]; omega

lemma rippleSub_steps_le (w : ℕ) (x y : BitWord w) (bin : Bool) :
    (rippleSub w x y bin).steps ≤ 8 * w := by
  rw [rippleSub_steps]; omega

lemma rippleSub_spec : ∀ (w : ℕ) (x y : BitWord w) (bin : Bool),
    wordToNat x + 2 ^ w * (rippleSub w x y bin).val.2.toNat =
      wordToNat y + bin.toNat + wordToNat (rippleSub w x y bin).val.1
  | 0, _, _, bin => by simp [rippleSub, wordToNat]
  | w + 1, x, y, bin => by
      simp only [rippleSub, BitComp.bind_val, BitComp.map_val, wordToNat_consBit]
      have h0 := fullSubtractor_spec (x 0) (y 0) bin
      have ih := rippleSub_spec w (fun i => x i.succ) (fun i => y i.succ) (fullSubtractor (x 0) (y 0) bin).val.2
      change (x 0).toNat + 2 * wordToNat (fun i => x i.succ) +
          2 ^ (w + 1) * (rippleSub w (fun i => x i.succ) (fun i => y i.succ) (fullSubtractor (x 0) (y 0) bin).val.2).val.2.toNat =
        (y 0).toNat + 2 * wordToNat (fun i => y i.succ) + bin.toNat +
          ((fullSubtractor (x 0) (y 0) bin).val.1.toNat +
            2 * wordToNat (rippleSub w (fun i => x i.succ) (fun i => y i.succ) (fullSubtractor (x 0) (y 0) bin).val.2).val.1)
      rw [pow_succ', mul_assoc]; omega

/-- Unsigned strict comparison `wordToNat x < wordToNat y` (`7 * w ≤ 8 * w` bit-ops). -/
def bitLt (w : ℕ) (x y : BitWord w) : BitComp Bool :=
  (rippleSub w x y false).map Prod.snd

lemma bitLt_steps_le (w : ℕ) (x y : BitWord w) : (bitLt w x y).steps ≤ 8 * w :=
  rippleSub_steps_le w x y false

lemma bitLt_val (w : ℕ) (x y : BitWord w) :
    (bitLt w x y).val = decide (wordToNat x < wordToNat y) := by
  have hspec := rippleSub_spec w x y false
  have hlt_x := wordToNat_lt x
  have hlt_y := wordToNat_lt y
  have hlt_d := wordToNat_lt (rippleSub w x y false).val.1
  change (rippleSub w x y false).val.2 = decide (wordToNat x < wordToNat y)
  cases hb : (rippleSub w x y false).val.2
  · rw [hb] at hspec; simp only [Bool.toNat_false, mul_zero, add_zero] at hspec
    have : ¬ wordToNat x < wordToNat y := by omega
    simp [this]
  · rw [hb] at hspec; simp only [Bool.toNat_true, mul_one, Bool.toNat_false, add_zero] at hspec
    have : wordToNat x < wordToNat y := by omega
    simp [this]

/-- Unsigned comparison `wordToNat x ≤ wordToNat y` (`≤ 8 * w` bit-ops for all `w`). -/
def bitCmp : (w : ℕ) → BitWord w → BitWord w → BitComp Bool
  | 0, _, _ => BitComp.pure true
  | w + 1, x, y => (bitLt (w + 1) y x).bind bNot

lemma bitCmp_steps_le_tight : ∀ (w : ℕ) (x y : BitWord w), (bitCmp w x y).steps ≤ 7 * w + 1
  | 0, _, _ => by simp [bitCmp]
  | w + 1, x, y => by
      simp only [bitCmp, BitComp.bind_steps, bitLt, BitComp.map_steps, rippleSub_steps, bNot]
      omega

lemma bitCmp_steps_le : ∀ (w : ℕ) (x y : BitWord w), (bitCmp w x y).steps ≤ 8 * w
  | 0, _, _ => by simp [bitCmp]
  | w + 1, x, y => by
      simp only [bitCmp, BitComp.bind_steps, bitLt, BitComp.map_steps, rippleSub_steps, bNot]
      omega

lemma bitCmp_val : ∀ (w : ℕ) (x y : BitWord w),
    (bitCmp w x y).val = decide (wordToNat x ≤ wordToNat y)
  | 0, _, _ => rfl
  | w + 1, x, y => by
      simp only [bitCmp, BitComp.bind_val, bitLt_val, bNot]
      by_cases h : wordToNat x ≤ wordToNat y
      · have h' : ¬ wordToNat y < wordToNat x := by omega
        simp [h, h']
      · have h' : wordToNat y < wordToNat x := by omega
        simp [h, h']

/-- `w`-bit ripple incrementer by a 1-bit carry (`2 * w` bit-ops). -/
def rippleInc : (w : ℕ) → BitWord w → Bool → BitComp (BitWord w × Bool)
  | 0, _, cin => BitComp.pure (Fin.elim0, cin)
  | w + 1, x, cin =>
      (bXor (x 0) cin).bind fun s =>
        (bAnd (x 0) cin).bind fun c =>
          (rippleInc w (fun i => x i.succ) c).map fun rest =>
            (consBit s rest.1, rest.2)

lemma rippleInc_steps : ∀ (w : ℕ) (x : BitWord w) (cin : Bool),
    (rippleInc w x cin).steps = 2 * w
  | 0, _, _ => rfl
  | w + 1, x, cin => by
      simp only [rippleInc, BitComp.bind_steps, BitComp.map_steps, bXor, bAnd]
      rw [rippleInc_steps w]; omega

lemma rippleInc_spec : ∀ (w : ℕ) (x : BitWord w) (cin : Bool),
    wordToNat (rippleInc w x cin).val.1 + 2 ^ w * (rippleInc w x cin).val.2.toNat =
      wordToNat x + cin.toNat
  | 0, _, cin => by simp [rippleInc, wordToNat]
  | w + 1, x, cin => by
      simp only [rippleInc, BitComp.bind_val, BitComp.map_val, wordToNat_consBit]
      have ih := rippleInc_spec w (fun i => x i.succ) (x 0 && cin)
      have h0 : (xor (x 0) cin).toNat + 2 * (x 0 && cin).toNat = (x 0).toNat + cin.toNat := by
        cases x 0 <;> cases cin <;> rfl
      change (xor (x 0) cin).toNat +
          2 * wordToNat (rippleInc w (fun i => x i.succ) (x 0 && cin)).val.1 +
          2 ^ (w + 1) * (rippleInc w (fun i => x i.succ) (x 0 && cin)).val.2.toNat =
        (x 0).toNat + 2 * wordToNat (fun i => x i.succ) + cin.toNat
      rw [pow_succ', mul_assoc]; omega

/-- Split a `(w + k)`-bit word into low `w` bits and high `k` bits. -/
def wordLow (w k : ℕ) (x : BitWord (w + k)) : BitWord w :=
  fun i => x ⟨i.val, by omega⟩

def wordHigh (w k : ℕ) (x : BitWord (w + k)) : BitWord k :=
  fun i => x ⟨w + i.val, by omega⟩

/-- Concatenate low `w` bits and high `k` bits into a `(w + k)`-bit word. -/
def wordConcat (w k : ℕ) (lo : BitWord w) (hi : BitWord k) : BitWord (w + k) :=
  fun i => if h : i.val < w then lo ⟨i.val, h⟩ else hi ⟨i.val - w, by omega⟩

lemma wordToNat_concat : ∀ (w k : ℕ) (lo : BitWord w) (hi : BitWord k),
    wordToNat (wordConcat w k lo hi) = wordToNat lo + 2 ^ w * wordToNat hi
  | 0, k, lo, hi => by
      have heq : wordConcat 0 k lo hi = fun i : Fin (0 + k) => hi ⟨i.val, by omega⟩ := by
        funext i; simp [wordConcat]
      rw [heq, wordToNat_cast (Nat.zero_add k).symm]
      simp [wordToNat]
  | w + 1, k, lo, hi => by
      have heq : wordConcat (w + 1) k lo hi =
          fun i : Fin (w + 1 + k) =>
            (consBit (lo 0) (wordConcat w k (fun j => lo j.succ) hi)) ⟨i.val, by omega⟩ := by
        funext i
        simp only [wordConcat, consBit]
        rcases i with ⟨iv, hiv⟩
        cases iv with
        | zero => simp [Fin.cons]
        | succ m =>
            have hlt : m + 1 < w + 1 ↔ m < w := by omega
            have hsucc : (⟨m + 1, by omega⟩ : Fin (w + k + 1)) = (⟨m, by omega⟩ : Fin (w + k)).succ := rfl
            rw [hsucc, Fin.cons_succ]
            by_cases hm : m < w
            · have hm1 : m + 1 < w + 1 := by omega
              simp only [wordConcat, hm, hm1, ↓reduceDIte]; rfl
            · have hm1 : ¬ (m + 1 < w + 1) := by omega
              simp only [wordConcat, hm, hm1, ↓reduceDIte]
              exact congrArg hi (Fin.ext (by dsimp only; omega))
      rw [heq, wordToNat_cast (show w + k + 1 = w + 1 + k by omega), wordToNat_consBit,
        wordToNat_concat w k]
      change (lo 0).toNat + 2 * (wordToNat (fun j => lo j.succ) + 2 ^ w * wordToNat hi) =
        (lo 0).toNat + 2 * wordToNat (fun j => lo j.succ) + 2 ^ (w + 1) * wordToNat hi
      rw [pow_succ']; ring

lemma wordConcat_low_high (w k : ℕ) (x : BitWord (w + k)) :
    wordConcat w k (wordLow w k x) (wordHigh w k x) = x := by
  funext i
  simp only [wordConcat, wordLow, wordHigh]
  by_cases h : i.val < w
  · simp [h]
  · simp only [h, ↓reduceDIte]
    congr 1; ext; dsimp only; omega

lemma wordToNat_split (w k : ℕ) (x : BitWord (w + k)) :
    wordToNat x = wordToNat (wordLow w k x) + 2 ^ w * wordToNat (wordHigh w k x) := by
  conv_lhs => rw [← wordConcat_low_high w k x]
  exact wordToNat_concat w k _ _

/-- Auxiliary shift-and-add multiplier: multiplies `x : BitWord k` by `y : BitWord w`
    into a `(w + k)`-bit word with exact product and `≤ k * (6 * w + 2 * k + 2)` steps. -/
def shiftAddMulAux (w : ℕ) : (k : ℕ) → BitWord k → BitWord w → BitComp (BitWord (w + k))
  | 0, _, _ => BitComp.pure (zeroWord (w + 0))
  | k + 1, x, y =>
      (shiftAddMulAux w k (fun i => x i.succ) y).bind fun p =>
        let pShift : BitWord (w + (k + 1)) := consBit false p
        (wordMux w (x 0) y (zeroWord w)).bind fun addend =>
          (rippleAdd w (wordLow w (k + 1) pShift) addend false).bind fun loRes =>
            (rippleInc (k + 1) (wordHigh w (k + 1) pShift) loRes.2).map fun hiRes =>
              wordConcat w (k + 1) loRes.1 hiRes.1

lemma shiftAddMulAux_steps_le (w : ℕ) : ∀ (k : ℕ) (x : BitWord k) (y : BitWord w),
    (shiftAddMulAux w k x y).steps ≤ k * (6 * w + 2 * k + 2)
  | 0, _, _ => by simp [shiftAddMulAux]
  | k + 1, x, y => by
      simp only [shiftAddMulAux, BitComp.bind_steps, BitComp.map_steps,
        wordMux_steps, rippleAdd_steps, rippleInc_steps]
      have ih := shiftAddMulAux_steps_le w k (fun i => x i.succ) y
      have h1 : k * (6 * w + 2 * k + 2) ≤ k * (6 * w + 2 * (k + 1) + 2) :=
        Nat.mul_le_mul_left k (by omega)
      calc (shiftAddMulAux w k _ y).steps + (w + (5 * w + 2 * (k + 1)))
          ≤ k * (6 * w + 2 * (k + 1) + 2) + (6 * w + 2 * (k + 1) + 2) := by omega
        _ = (k + 1) * (6 * w + 2 * (k + 1) + 2) := by ring

lemma shiftAddMulAux_spec (w : ℕ) : ∀ (k : ℕ) (x : BitWord k) (y : BitWord w),
    wordToNat (shiftAddMulAux w k x y).val = wordToNat x * wordToNat y
  | 0, _, _ => by simp [shiftAddMulAux, wordToNat_zeroWord, wordToNat]
  | k + 1, x, y => by
      simp only [shiftAddMulAux, BitComp.bind_val, BitComp.map_val, wordToNat_concat]
      set p := (shiftAddMulAux w k (fun i => x i.succ) y).val
      have ih : wordToNat p = wordToNat (fun i => x i.succ) * wordToNat y :=
        shiftAddMulAux_spec w k (fun i => x i.succ) y
      set pShift : BitWord (w + (k + 1)) := consBit false p
      have hpShift : wordToNat pShift = 2 * wordToNat p := by
        dsimp only [pShift]; rw [wordToNat_consBit]; simp
      have hsplit := wordToNat_split w (k + 1) pShift
      set addend := (wordMux w (x 0) y (zeroWord w)).val
      have hadd : wordToNat addend = (x 0).toNat * wordToNat y := by
        dsimp only [addend]; rw [wordMux_val]
        cases x 0 <;> simp [wordToNat_zeroWord]
      have hlo := rippleAdd_spec w (wordLow w (k + 1) pShift) addend false
      set loRes := (rippleAdd w (wordLow w (k + 1) pShift) addend false).val
      have hhi := rippleInc_spec (k + 1) (wordHigh w (k + 1) pShift) loRes.2
      set hiRes := (rippleInc (k + 1) (wordHigh w (k + 1) pShift) loRes.2).val
      have htotal : wordToNat loRes.1 + 2 ^ w * wordToNat hiRes.1 + 2 ^ (w + (k + 1)) * hiRes.2.toNat =
          wordToNat x * wordToNat y := by
        have hx : wordToNat x = (x 0).toNat + 2 * wordToNat (fun i => x i.succ) := rfl
        rw [pow_add, hx]
        have h1 : wordToNat loRes.1 + 2 ^ w * (wordToNat hiRes.1 + 2 ^ (k + 1) * hiRes.2.toNat) =
            wordToNat loRes.1 + 2 ^ w * wordToNat hiRes.1 + 2 ^ w * 2 ^ (k + 1) * hiRes.2.toNat := by ring
        rw [← h1, hhi]
        have h2 : wordToNat loRes.1 + 2 ^ w * (wordToNat (wordHigh w (k + 1) pShift) + loRes.2.toNat) =
            (wordToNat loRes.1 + 2 ^ w * loRes.2.toNat) + 2 ^ w * wordToNat (wordHigh w (k + 1) pShift) := by ring
        rw [h2, hlo]
        simp only [Bool.toNat_false, add_zero]
        have h3 : wordToNat (wordLow w (k + 1) pShift) + wordToNat addend +
              2 ^ w * wordToNat (wordHigh w (k + 1) pShift) =
            wordToNat pShift + wordToNat addend := by omega
        rw [h3, hpShift, ih, hadd]; ring
      have hbound : wordToNat x * wordToNat y < 2 ^ (w + (k + 1)) := by
        have h1 : wordToNat x < 2 ^ (k + 1) := wordToNat_lt x
        have h2 : wordToNat y < 2 ^ w := wordToNat_lt y
        calc wordToNat x * wordToNat y < 2 ^ (k + 1) * 2 ^ w :=
              Nat.mul_lt_mul_of_lt_of_lt h1 h2
          _ = 2 ^ (w + (k + 1)) := by rw [Nat.mul_comm, ← pow_add]
      have hcout0 : hiRes.2.toNat = 0 := by
        cases hc : hiRes.2
        · rfl
        · rw [hc] at htotal; simp only [Bool.toNat_true, mul_one] at htotal; omega
      rw [hcout0, mul_zero, add_zero] at htotal
      exact htotal

/-- Exact `w`-bit × `w`-bit unsigned multiplier (`≤ 16 * w^2` bit-ops). -/
def shiftAddMul (w : ℕ) (x y : BitWord w) : BitComp (BitWord (2 * w)) :=
  (shiftAddMulAux w w x y).map fun z => fun i => z ⟨i.val, by omega⟩

lemma shiftAddMul_steps_le (w : ℕ) (x y : BitWord w) :
    (shiftAddMul w x y).steps ≤ 16 * w ^ 2 := by
  have h := shiftAddMulAux_steps_le w w x y
  change (shiftAddMulAux w w x y).steps ≤ 16 * w ^ 2
  rcases w with _ | w'
  · simp [shiftAddMulAux]
  · calc (shiftAddMulAux (w' + 1) (w' + 1) x y).steps
        ≤ (w' + 1) * (6 * (w' + 1) + 2 * (w' + 1) + 2) := h
      _ ≤ (w' + 1) * (16 * (w' + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 16 * (w' + 1) ^ 2 := by ring

lemma shiftAddMul_spec (w : ℕ) (x y : BitWord w) :
    wordToNat (shiftAddMul w x y).val = wordToNat x * wordToNat y := by
  simp only [shiftAddMul, BitComp.map_val]
  rw [wordToNat_cast (show w + w = 2 * w by omega), shiftAddMulAux_spec]

/-- Auxiliary restoring binary long division (`k`-bit dividend, `w`-bit divisor). -/
def binDivModAux (w : ℕ) : (k : ℕ) → BitWord k → BitWord w → BitComp (BitWord k × BitWord w)
  | 0, _, _ => BitComp.pure (Fin.elim0, zeroWord w)
  | k + 1, a, b =>
      (binDivModAux w k (fun i => a i.succ) b).bind fun qr =>
        let rCand : BitWord (w + 1) := consBit (a 0) qr.2
        let bExt : BitWord (w + 1) := snocBit b false
        (rippleSub (w + 1) rCand bExt false).bind fun subRes =>
          (bNot subRes.2).bind fun qBit =>
            (wordMux w qBit (fun i => subRes.1 i.castSucc) (fun i => rCand i.castSucc)).map fun rNext =>
              (consBit qBit qr.1, rNext)

lemma binDivModAux_steps_le (w : ℕ) : ∀ (k : ℕ) (a : BitWord k) (b : BitWord w),
    (binDivModAux w k a b).steps ≤ k * (8 * w + 8)
  | 0, _, _ => by simp [binDivModAux]
  | k + 1, a, b => by
      simp only [binDivModAux, BitComp.bind_steps, BitComp.map_steps,
        rippleSub_steps, bNot, wordMux_steps]
      have ih := binDivModAux_steps_le w k (fun i => a i.succ) b
      calc (binDivModAux w k _ b).steps + (7 * (w + 1) + (1 + w))
          ≤ k * (8 * w + 8) + (8 * w + 8) := by omega
        _ = (k + 1) * (8 * w + 8) := by ring

lemma binDivModAux_spec (w : ℕ) : ∀ (k : ℕ) (a : BitWord k) (b : BitWord w),
    0 < wordToNat b →
    wordToNat a = wordToNat (binDivModAux w k a b).val.1 * wordToNat b +
      wordToNat (binDivModAux w k a b).val.2 ∧
    wordToNat (binDivModAux w k a b).val.2 < wordToNat b
  | 0, _, b, hb => by
      simp [binDivModAux, wordToNat, wordToNat_zeroWord, hb]
  | k + 1, a, b, hb => by
      simp only [binDivModAux, BitComp.bind_val, BitComp.map_val, wordToNat_consBit]
      have ⟨ihEq, ihLt⟩ := binDivModAux_spec w k (fun i => a i.succ) b hb
      set qr := (binDivModAux w k (fun i => a i.succ) b).val
      set rCand : BitWord (w + 1) := consBit (a 0) qr.2
      set bExt : BitWord (w + 1) := snocBit b false
      have hrCand : wordToNat rCand = (a 0).toNat + 2 * wordToNat qr.2 := wordToNat_consBit (a 0) qr.2
      have hbExt : wordToNat bExt = wordToNat b := by
        dsimp only [bExt]; rw [wordToNat_snocBit]; simp
      have hsub := rippleSub_spec (w + 1) rCand bExt false
      set subRes := (rippleSub (w + 1) rCand bExt false).val
      have hbLt : wordToNat b < 2 ^ w := wordToNat_lt b
      have ha0 : (a 0).toNat ≤ 1 := by cases a 0 <;> decide
      have hrCandLt : wordToNat rCand < 2 * wordToNat b := by omega
      have hsubLt : wordToNat subRes.1 < 2 ^ (w + 1) := wordToNat_lt subRes.1
      have hsub_snoc : wordToNat subRes.1 = wordToNat (fun i : Fin w => subRes.1 i.castSucc) +
          2 ^ w * (subRes.1 (Fin.last w)).toNat := by
        conv_lhs => rw [← snocBit_init_self subRes.1]
        exact wordToNat_snocBit _ _
      have hrCand_snoc : wordToNat rCand = wordToNat (fun i : Fin w => rCand i.castSucc) +
          2 ^ w * (rCand (Fin.last w)).toNat := by
        conv_lhs => rw [← snocBit_init_self rCand]
        exact wordToNat_snocBit _ _
      rw [wordMux_val]
      have ha_eq : wordToNat a = (a 0).toNat + 2 * wordToNat (fun i => a i.succ) := rfl
      cases hbr : subRes.2
      · rw [hbr] at hsub; simp only [Bool.toNat_false, mul_zero, add_zero, hbExt] at hsub
        change wordToNat a = ((!(false)).toNat + 2 * wordToNat qr.1) * wordToNat b +
            wordToNat (if !false then (fun i : Fin w => subRes.1 i.castSucc) else (fun i : Fin w => rCand i.castSucc)) ∧
          wordToNat (if !false then (fun i : Fin w => subRes.1 i.castSucc) else (fun i : Fin w => rCand i.castSucc)) < wordToNat b
        simp only [Bool.not_false, Bool.toNat_true, ↓reduceIte]
        have hrem_lt : wordToNat subRes.1 < 2 ^ w := by omega
        have hmsb0 : (subRes.1 (Fin.last w)).toNat = 0 := by
          cases hbit : subRes.1 (Fin.last w)
          · rfl
          · rw [hbit] at hsub_snoc; simp at hsub_snoc; omega
        rw [hmsb0, mul_zero, add_zero] at hsub_snoc
        have hlow : wordToNat (fun i : Fin w => subRes.1 i.castSucc) = wordToNat subRes.1 := hsub_snoc.symm
        rw [hlow]
        have hmul : (1 + 2 * wordToNat qr.1) * wordToNat b = wordToNat b + 2 * (wordToNat qr.1 * wordToNat b) := by ring
        rw [hmul]
        constructor <;> omega
      · rw [hbr] at hsub; simp only [Bool.toNat_true, mul_one, Bool.toNat_false, add_zero, hbExt] at hsub
        change wordToNat a = ((!(true)).toNat + 2 * wordToNat qr.1) * wordToNat b +
            wordToNat (if !true then (fun i : Fin w => subRes.1 i.castSucc) else (fun i : Fin w => rCand i.castSucc)) ∧
          wordToNat (if !true then (fun i : Fin w => subRes.1 i.castSucc) else (fun i : Fin w => rCand i.castSucc)) < wordToNat b
        simp only [Bool.not_true, Bool.toNat_false, Bool.false_eq_true, ↓reduceIte]
        have hrc_lt_b : wordToNat rCand < wordToNat b := by omega
        have hrc_lt_2w : wordToNat rCand < 2 ^ w := by omega
        have hmsb0 : (rCand (Fin.last w)).toNat = 0 := by
          cases hbit : rCand (Fin.last w)
          · rfl
          · rw [hbit] at hrCand_snoc; simp at hrCand_snoc; omega
        rw [hmsb0, mul_zero, add_zero] at hrCand_snoc
        have hlow : wordToNat (fun i : Fin w => rCand i.castSucc) = wordToNat rCand := hrCand_snoc.symm
        rw [hlow]
        have hmul : (0 + 2 * wordToNat qr.1) * wordToNat b = 2 * (wordToNat qr.1 * wordToNat b) := by ring
        rw [hmul]
        constructor <;> omega

/-- Exact `w`-bit unsigned binary division & remainder (`≤ 32 * w^2` bit-ops). -/
def binDivMod (w : ℕ) (a b : BitWord w) : BitComp (BitWord w × BitWord w) :=
  binDivModAux w w a b

lemma binDivMod_steps_le (w : ℕ) (a b : BitWord w) :
    (binDivMod w a b).steps ≤ 32 * w ^ 2 := by
  have h := binDivModAux_steps_le w w a b
  change (binDivModAux w w a b).steps ≤ 32 * w ^ 2
  rcases w with _ | w'
  · simp [binDivModAux]
  · calc (binDivModAux (w' + 1) (w' + 1) a b).steps
        ≤ (w' + 1) * (8 * (w' + 1) + 8) := h
      _ ≤ (w' + 1) * (32 * (w' + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 32 * (w' + 1) ^ 2 := by ring

lemma binDivMod_spec (w : ℕ) (a b : BitWord w) (hb : 0 < wordToNat b) :
    wordToNat (binDivMod w a b).val.1 = wordToNat a / wordToNat b ∧
    wordToNat (binDivMod w a b).val.2 = wordToNat a % wordToNat b := by
  unfold binDivMod
  obtain ⟨heq, hlt⟩ := binDivModAux_spec w w a b hb
  have h1 : wordToNat a = wordToNat (binDivModAux w w a b).val.2 +
      wordToNat b * wordToNat (binDivModAux w w a b).val.1 := by
    rw [Nat.mul_comm]; omega
  constructor
  · rw [h1, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hlt, zero_add]
  · rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-! ### Signed Two's-Complement Arithmetic on `BitWord w` -/

/-- Two's-complement signed integer interpretation of `BitWord w` (range `[-2^(w-1), 2^(w-1))`). -/
def intWordToInt : {w : ℕ} → BitWord w → ℤ
  | 0, _ => 0
  | w + 1, x => (wordToNat (fun i : Fin w => x i.castSucc) : ℤ) -
      if x (Fin.last w) then (2 ^ w : ℤ) else 0

/-- Encode any signed integer into `w`-bit two's complement (exact on `[-2^(w-1), 2^(w-1))`). -/
def intToWord : (w : ℕ) → ℤ → BitWord w
  | 0, _ => Fin.elim0
  | w + 1, z => natToWord (w + 1) (Int.toNat (z % (2 ^ (w + 1) : ℤ)))

lemma intWordToInt_cast {w₁ w₂ : ℕ} (h : w₁ = w₂) (x : BitWord w₁) :
    intWordToInt (fun i : Fin w₂ => x ⟨i.val, by omega⟩) = intWordToInt x := by
  subst h; rfl

lemma intWordToInt_zeroWord : ∀ w : ℕ, intWordToInt (zeroWord w) = 0
  | 0 => rfl
  | w + 1 => by
      simp only [intWordToInt, zeroWord, Bool.false_eq_true, ↓reduceIte, sub_zero]
      change (wordToNat (zeroWord w) : ℤ) = 0
      rw [wordToNat_zeroWord]; rfl

lemma intWordToInt_eq_sub {w : ℕ} (x : BitWord (w + 1)) :
    intWordToInt x = (wordToNat x : ℤ) - if x (Fin.last w) then (2 ^ (w + 1) : ℤ) else 0 := by
  have hsnoc : wordToNat x = wordToNat (fun i : Fin w => x i.castSucc) +
      2 ^ w * (x (Fin.last w)).toNat := by
    conv_lhs => rw [← snocBit_init_self x]
    exact wordToNat_snocBit _ _
  simp only [intWordToInt, hsnoc, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  cases x (Fin.last w)
  · simp
  · simp only [Bool.toNat_true, Nat.cast_one, mul_one, ↓reduceIte]
    rw [pow_succ']; ring

lemma intWordToInt_bounds {w : ℕ} (x : BitWord (w + 1)) :
    -(2 ^ w : ℤ) ≤ intWordToInt x ∧ intWordToInt x < (2 ^ w : ℤ) := by
  have hlt : (wordToNat (fun i : Fin w => x i.castSucc) : ℤ) < (2 ^ w : ℤ) := by
    exact_mod_cast wordToNat_lt (fun i : Fin w => x i.castSucc)
  have hnn : (0 : ℤ) ≤ (wordToNat (fun i : Fin w => x i.castSucc) : ℤ) := Nat.cast_nonneg _
  simp only [intWordToInt]
  cases x (Fin.last w) <;> simp <;> omega

lemma intWordToInt_intToWord {w : ℕ} {z : ℤ}
    (hlo : -(2 ^ w : ℤ) ≤ z) (hhi : z < (2 ^ w : ℤ)) :
    intWordToInt (intToWord (w + 1) z) = z := by
  have hpos : (0 : ℤ) < (2 ^ (w + 1) : ℤ) := by positivity
  have hmod_nn : 0 ≤ z % (2 ^ (w + 1) : ℤ) := Int.emod_nonneg z hpos.ne'
  have hmod_lt : z % (2 ^ (w + 1) : ℤ) < (2 ^ (w + 1) : ℤ) := Int.emod_lt_of_pos z hpos
  have htoNat_lt : (z % (2 ^ (w + 1) : ℤ)).toNat < 2 ^ (w + 1) := by
    have h1 : ((z % (2 ^ (w + 1) : ℤ)).toNat : ℤ) < ((2 ^ (w + 1) : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hmod_nn]; exact_mod_cast hmod_lt
    exact_mod_cast h1
  set x : BitWord (w + 1) := natToWord (w + 1) (z % (2 ^ (w + 1) : ℤ)).toNat
  have hwx : (wordToNat x : ℤ) = z % (2 ^ (w + 1) : ℤ) := by
    dsimp only [x]; rw [wordToNat_natToWord_of_lt htoNat_lt, Int.toNat_of_nonneg hmod_nn]
  have hmod_eq : z % (2 ^ (w + 1) : ℤ) = if z < 0 then z + 2 ^ (w + 1) else z := by
    split_ifs with hz
    · have h1 : 0 ≤ z + (2 ^ (w + 1) : ℤ) := by rw [pow_succ']; omega
      have h2 : z + (2 ^ (w + 1) : ℤ) < (2 ^ (w + 1) : ℤ) := by omega
      have h3 : (z + (2 ^ (w + 1) : ℤ)) % (2 ^ (w + 1) : ℤ) = z % (2 ^ (w + 1) : ℤ) := by
        rw [Int.add_emod, Int.emod_self, add_zero, Int.emod_emod]
      rw [← h3, Int.emod_eq_of_lt h1 h2]
    · exact Int.emod_eq_of_lt (by omega) (by rw [pow_succ']; omega)
  have hsnoc : (wordToNat x : ℤ) = (wordToNat (fun i : Fin w => x i.castSucc) : ℤ) +
      (2 ^ w : ℤ) * ((x (Fin.last w)).toNat : ℤ) := by
    have h1 : wordToNat x = wordToNat (fun i : Fin w => x i.castSucc) + 2 ^ w * (x (Fin.last w)).toNat := by
      conv_lhs => rw [← snocBit_init_self x]
      exact wordToNat_snocBit _ _
    exact_mod_cast h1
  have hinit_lt : (wordToNat (fun i : Fin w => x i.castSucc) : ℤ) < (2 ^ w : ℤ) := by
    exact_mod_cast wordToNat_lt (fun i : Fin w => x i.castSucc)
  have hinit_nn : (0 : ℤ) ≤ (wordToNat (fun i : Fin w => x i.castSucc) : ℤ) := Nat.cast_nonneg _
  change intWordToInt x = z
  rw [intWordToInt_eq_sub, hwx, hmod_eq]
  rw [hwx, hmod_eq] at hsnoc
  cases hmsb : x (Fin.last w)
  · rw [hmsb] at hsnoc
    simp only [Bool.toNat_false, Nat.cast_zero, mul_zero, add_zero, Bool.false_eq_true, ↓reduceIte, sub_zero] at hsnoc ⊢
    split_ifs with hz
    · exfalso; rw [pow_succ'] at hsnoc; omega
    · rfl
  · rw [hmsb] at hsnoc
    simp only [Bool.toNat_true, Nat.cast_one, mul_one, ↓reduceIte] at hsnoc ⊢
    split_ifs with hz
    · ring
    · exfalso; omega

/-- Sign-extend a `(w + 1)`-bit two's-complement word by 1 bit (0 gate steps). -/
def signExtend {w : ℕ} (x : BitWord (w + 1)) : BitWord (w + 2) :=
  snocBit x (x (Fin.last w))

lemma intWordToInt_signExtend {w : ℕ} (x : BitWord (w + 1)) :
    intWordToInt (signExtend x) = intWordToInt x := by
  rw [intWordToInt_eq_sub (signExtend x), intWordToInt_eq_sub x]
  have hlast : signExtend x (Fin.last (w + 1)) = x (Fin.last w) := by simp [signExtend, snocBit]
  have hwn : wordToNat (signExtend x) = wordToNat x + 2 ^ (w + 1) * (x (Fin.last w)).toNat :=
    wordToNat_snocBit x (x (Fin.last w))
  rw [hwn]
  simp only [hlast, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  cases x (Fin.last w)
  · simp
  · simp only [Bool.toNat_true, Nat.cast_one, mul_one, ↓reduceIte]
    rw [pow_succ']; ring

/-- Flip the MSB of a `(w + 1)`-bit word (`1` bit-op). -/
def flipMSB (w : ℕ) (x : BitWord (w + 1)) : BitComp (BitWord (w + 1)) :=
  (bNot (x (Fin.last w))).map fun b => snocBit (fun i : Fin w => x i.castSucc) b

lemma flipMSB_steps (w : ℕ) (x : BitWord (w + 1)) : (flipMSB w x).steps = 1 := rfl

lemma wordToNat_flipMSB (w : ℕ) (x : BitWord (w + 1)) :
    (wordToNat (flipMSB w x).val : ℤ) = intWordToInt x + (2 ^ w : ℤ) := by
  simp only [flipMSB, BitComp.map_val, bNot, wordToNat_snocBit, intWordToInt]
  cases x (Fin.last w) <;> simp

/-- Signed two's-complement comparison `intWordToInt x ≤ intWordToInt y` (`≤ 8 * w + 2` bit-ops). -/
def intCmp : (w : ℕ) → BitWord w → BitWord w → BitComp Bool
  | 0, _, _ => BitComp.pure true
  | w + 1, x, y =>
      (flipMSB w x).bind fun fx =>
        (flipMSB w y).bind fun fy =>
          bitCmp (w + 1) fx fy

lemma intCmp_steps_le : ∀ (w : ℕ) (x y : BitWord w), (intCmp w x y).steps ≤ 8 * w + 2
  | 0, _, _ => by simp [intCmp]
  | w + 1, x, y => by
      simp only [intCmp, BitComp.bind_steps, flipMSB_steps]
      have h := bitCmp_steps_le (w + 1) (flipMSB w x).val (flipMSB w y).val
      omega

lemma intCmp_val : ∀ (w : ℕ) (x y : BitWord w),
    (intCmp w x y).val = decide (intWordToInt x ≤ intWordToInt y)
  | 0, _, _ => rfl
  | w + 1, x, y => by
      simp only [intCmp, BitComp.bind_val, bitCmp_val]
      have hx := wordToNat_flipMSB w x
      have hy := wordToNat_flipMSB w y
      have hiff : wordToNat (flipMSB w x).val ≤ wordToNat (flipMSB w y).val ↔
          intWordToInt x ≤ intWordToInt y := by omega
      simp [hiff]

/-- Helper: two two's-complement integers in `[-2^w, 2^w)` that agree mod `2^(w + 1)` are equal. -/
private lemma intWordToInt_eq_of_mod {w : ℕ} (x : BitWord (w + 1)) (z : ℤ)
    (hlo : -(2 ^ w : ℤ) ≤ z) (hhi : z < (2 ^ w : ℤ))
    (hmod : (wordToNat x : ℤ) ≡ z [ZMOD (2 ^ (w + 1) : ℤ)]) :
    intWordToInt x = z := by
  have hx := intWordToInt_bounds x
  have hsub := intWordToInt_eq_sub x
  have hdiff_mod : intWordToInt x ≡ z [ZMOD (2 ^ (w + 1) : ℤ)] := by
    rw [hsub]
    cases x (Fin.last w)
    · simpa using hmod
    · simp only [↓reduceIte]
      have h0 : (wordToNat x : ℤ) - (2 ^ (w + 1) : ℤ) ≡ (wordToNat x : ℤ) [ZMOD (2 ^ (w + 1) : ℤ)] := by
        rw [Int.modEq_iff_dvd]; simp
      exact h0.trans hmod
  rw [Int.modEq_iff_dvd] at hdiff_mod
  rcases hdiff_mod with ⟨q, hq⟩
  have hrange : -(2 ^ (w + 1) : ℤ) < z - intWordToInt x ∧ z - intWordToInt x < (2 ^ (w + 1) : ℤ) := by
    rw [pow_succ']; omega
  have hq0 : q = 0 := by
    by_contra hne
    have hpow : (0 : ℤ) < (2 ^ (w + 1) : ℤ) := by positivity
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : q ≤ -1 := by omega
      have : (2 ^ (w + 1) : ℤ) * q ≤ -(2 ^ (w + 1) : ℤ) := by nlinarith
      omega
    · have : 1 ≤ q := by omega
      have : (2 ^ (w + 1) : ℤ) ≤ (2 ^ (w + 1) : ℤ) * q := by nlinarith
      omega
  rw [hq0, mul_zero] at hq; omega

/-- Exact non-overflowing signed two's-complement addition (`w` bits → `w + 1` bits, `≤ 8 * (w + 1)` steps). -/
def intAdd : (w : ℕ) → BitWord w → BitWord w → BitComp (BitWord (w + 1))
  | 0, _, _ => BitComp.pure (zeroWord 1)
  | w + 1, x, y => (rippleAdd (w + 2) (signExtend x) (signExtend y) false).map Prod.fst

lemma intAdd_steps_le : ∀ (w : ℕ) (x y : BitWord w), (intAdd w x y).steps ≤ 8 * (w + 1)
  | 0, _, _ => by simp [intAdd]
  | w + 1, x, y => by
      simp only [intAdd, BitComp.map_steps, rippleAdd_steps]; omega

lemma intAdd_spec : ∀ (w : ℕ) (x y : BitWord w),
    intWordToInt (intAdd w x y).val = intWordToInt x + intWordToInt y
  | 0, _, _ => by
      rw [intAdd, BitComp.pure_val, intWordToInt_zeroWord]; rfl
  | w + 1, x, y => by
      simp only [intAdd, BitComp.map_val]
      have hx := intWordToInt_bounds x
      have hy := intWordToInt_bounds y
      have hadd := rippleAdd_spec (w + 2) (signExtend x) (signExtend y) false
      have hlo : -(2 ^ (w + 1) : ℤ) ≤ intWordToInt x + intWordToInt y := by rw [pow_succ']; omega
      have hhi : intWordToInt x + intWordToInt y < (2 ^ (w + 1) : ℤ) := by rw [pow_succ']; omega
      refine intWordToInt_eq_of_mod _ _ hlo hhi ?_
      have hx' := intWordToInt_eq_sub (signExtend x)
      have hy' := intWordToInt_eq_sub (signExtend y)
      rw [intWordToInt_signExtend] at hx' hy'
      rw [Int.modEq_iff_dvd]
      have hcast : (wordToNat (rippleAdd (w + 2) (signExtend x) (signExtend y) false).val.1 : ℤ) +
          (2 ^ (w + 2) : ℤ) * ((rippleAdd (w + 2) (signExtend x) (signExtend y) false).val.2.toNat : ℤ) =
          (wordToNat (signExtend x) : ℤ) + (wordToNat (signExtend y) : ℤ) := by
        exact_mod_cast (by simpa using hadd)
      have h2pow : (2 ^ (w + 1 + 1) : ℤ) = (2 ^ (w + 2) : ℤ) := rfl
      rw [h2pow] at hx' hy' ⊢
      set sx : ℤ := if (signExtend x) (Fin.last (w + 1)) then 1 else 0
      set sy : ℤ := if (signExtend y) (Fin.last (w + 1)) then 1 else 0
      have hx_s : intWordToInt x = (wordToNat (signExtend x) : ℤ) - (2 ^ (w + 2) : ℤ) * sx := by
        dsimp only [sx]; rw [hx']; split_ifs <;> ring
      have hy_s : intWordToInt y = (wordToNat (signExtend y) : ℤ) - (2 ^ (w + 2) : ℤ) * sy := by
        dsimp only [sy]; rw [hy']; split_ifs <;> ring
      refine ⟨(rippleAdd (w + 2) (signExtend x) (signExtend y) false).val.2.toNat - sx - sy, ?_⟩
      rw [hx_s, hy_s, mul_sub, mul_sub]; linarith

/-- Exact non-overflowing signed two's-complement subtraction (`w` bits → `w + 1` bits, `≤ 16 * (w + 1)` steps). -/
def intSub : (w : ℕ) → BitWord w → BitWord w → BitComp (BitWord (w + 1))
  | 0, _, _ => BitComp.pure (zeroWord 1)
  | w + 1, x, y =>
      (wordNot (w + 2) (signExtend y)).bind fun ny =>
        (rippleAdd (w + 2) (signExtend x) ny true).map Prod.fst

lemma intSub_steps_le : ∀ (w : ℕ) (x y : BitWord w), (intSub w x y).steps ≤ 16 * (w + 1)
  | 0, _, _ => by simp [intSub]
  | w + 1, x, y => by
      simp only [intSub, BitComp.bind_steps, BitComp.map_steps, wordNot_steps, rippleAdd_steps]; omega

lemma intSub_spec : ∀ (w : ℕ) (x y : BitWord w),
    intWordToInt (intSub w x y).val = intWordToInt x - intWordToInt y
  | 0, _, _ => by
      rw [intSub, BitComp.pure_val, intWordToInt_zeroWord]; rfl
  | w + 1, x, y => by
      simp only [intSub, BitComp.bind_val, BitComp.map_val]
      have hx := intWordToInt_bounds x
      have hy := intWordToInt_bounds y
      have hadd := rippleAdd_spec (w + 2) (signExtend x) (wordNot (w + 2) (signExtend y)).val true
      have hnot := wordToNat_wordNot (w + 2) (signExtend y)
      have hlo : -(2 ^ (w + 1) : ℤ) ≤ intWordToInt x - intWordToInt y := by rw [pow_succ']; omega
      have hhi : intWordToInt x - intWordToInt y < (2 ^ (w + 1) : ℤ) := by rw [pow_succ']; omega
      refine intWordToInt_eq_of_mod _ _ hlo hhi ?_
      have hx' := intWordToInt_eq_sub (signExtend x)
      have hy' := intWordToInt_eq_sub (signExtend y)
      rw [intWordToInt_signExtend] at hx' hy'
      have hpow1 : 1 ≤ 2 ^ (w + 2) := Nat.one_le_pow _ 2 (by norm_num)
      have hnot_nat : wordToNat (wordNot (w + 2) (signExtend y)).val + wordToNat (signExtend y) + 1 = 2 ^ (w + 2) := by
        omega
      have hnotZ : (wordToNat (wordNot (w + 2) (signExtend y)).val : ℤ) + (wordToNat (signExtend y) : ℤ) + 1 =
          (2 ^ (w + 2) : ℤ) := by exact_mod_cast hnot_nat
      have haddZ : (wordToNat (rippleAdd (w + 2) (signExtend x) (wordNot (w + 2) (signExtend y)).val true).val.1 : ℤ) +
          (2 ^ (w + 2) : ℤ) * ((rippleAdd (w + 2) (signExtend x) (wordNot (w + 2) (signExtend y)).val true).val.2.toNat : ℤ) =
          (wordToNat (signExtend x) : ℤ) + (wordToNat (wordNot (w + 2) (signExtend y)).val : ℤ) + 1 := by
        exact_mod_cast (by simpa using hadd)
      have h2pow : (2 ^ (w + 1 + 1) : ℤ) = (2 ^ (w + 2) : ℤ) := rfl
      rw [Int.modEq_iff_dvd]
      rw [h2pow] at hx' hy' ⊢
      set sx : ℤ := if (signExtend x) (Fin.last (w + 1)) then 1 else 0
      set sy : ℤ := if (signExtend y) (Fin.last (w + 1)) then 1 else 0
      have hx_s : intWordToInt x = (wordToNat (signExtend x) : ℤ) - (2 ^ (w + 2) : ℤ) * sx := by
        dsimp only [sx]; rw [hx']; split_ifs <;> ring
      have hy_s : intWordToInt y = (wordToNat (signExtend y) : ℤ) - (2 ^ (w + 2) : ℤ) * sy := by
        dsimp only [sy]; rw [hy']; split_ifs <;> ring
      refine ⟨(rippleAdd (w + 2) (signExtend x) (wordNot (w + 2) (signExtend y)).val true).val.2.toNat - 1 - sx + sy, ?_⟩
      rw [hx_s, hy_s, mul_add, mul_sub, mul_sub]; linarith

/-- Exact `w`-bit two's-complement negation mod `2^w` (`6 * w` bit-ops). -/
def twoCompNeg (w : ℕ) (x : BitWord w) : BitComp (BitWord w) :=
  (wordNot w x).bind fun nx => (rippleAdd w nx (zeroWord w) true).map Prod.fst

lemma twoCompNeg_steps (w : ℕ) (x : BitWord w) : (twoCompNeg w x).steps = 6 * w := by
  simp only [twoCompNeg, BitComp.bind_steps, BitComp.map_steps, wordNot_steps, rippleAdd_steps]; omega

lemma wordToNat_twoCompNeg_add (w : ℕ) (x : BitWord w) :
    (wordToNat (twoCompNeg w x).val : ℤ) ≡ -(wordToNat x : ℤ) [ZMOD (2 ^ w : ℤ)] := by
  simp only [twoCompNeg, BitComp.bind_val, BitComp.map_val]
  have hadd := rippleAdd_spec w (wordNot w x).val (zeroWord w) true
  rw [wordToNat_zeroWord] at hadd
  have hnot := wordToNat_wordNot w x
  have hpow1 : 1 ≤ 2 ^ w := Nat.one_le_pow _ 2 (by norm_num)
  have hnot_nat : wordToNat (wordNot w x).val + wordToNat x + 1 = 2 ^ w := by omega
  have hnotZ : (wordToNat (wordNot w x).val : ℤ) + (wordToNat x : ℤ) + 1 = (2 ^ w : ℤ) := by
    exact_mod_cast hnot_nat
  have haddZ : (wordToNat (rippleAdd w (wordNot w x).val (zeroWord w) true).val.1 : ℤ) +
      (2 ^ w : ℤ) * ((rippleAdd w (wordNot w x).val (zeroWord w) true).val.2.toNat : ℤ) =
      (wordToNat (wordNot w x).val : ℤ) + 1 := by
    exact_mod_cast (by simpa using hadd)
  rw [Int.modEq_iff_dvd]
  refine ⟨(rippleAdd w (wordNot w x).val (zeroWord w) true).val.2.toNat - 1, ?_⟩
  linarith

/-- Unsigned magnitude `|intWordToInt x|` in `w + 1` bits (`7 * (w + 1)` bit-ops, zero overflow!). -/
def intAbsWord (w : ℕ) (x : BitWord (w + 1)) : BitComp (BitWord (w + 1)) :=
  (twoCompNeg (w + 1) x).bind fun nx => wordMux (w + 1) (x (Fin.last w)) nx x

lemma intAbsWord_steps (w : ℕ) (x : BitWord (w + 1)) :
    (intAbsWord w x).steps = 7 * (w + 1) := by
  simp only [intAbsWord, BitComp.bind_steps, twoCompNeg_steps, wordMux_steps]; omega

lemma wordToNat_intAbsWord (w : ℕ) (x : BitWord (w + 1)) :
    (wordToNat (intAbsWord w x).val : ℤ) = |intWordToInt x| := by
  simp only [intAbsWord, BitComp.bind_val, wordMux_val]
  have hsub := intWordToInt_eq_sub x
  have hbd := intWordToInt_bounds x
  have hlt : (wordToNat x : ℤ) < (2 ^ (w + 1) : ℤ) := by exact_mod_cast wordToNat_lt x
  cases hmsb : x (Fin.last w)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hmsb] at hsub; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hsub
    rw [hsub, abs_of_nonneg (Nat.cast_nonneg _)]
  · simp only [↓reduceIte]
    rw [hmsb] at hsub; simp only [↓reduceIte] at hsub
    have hinit : (wordToNat (fun i : Fin w => x i.castSucc) : ℤ) < (2 ^ w : ℤ) := by
      exact_mod_cast wordToNat_lt (fun i : Fin w => x i.castSucc)
    have hneg : intWordToInt x < 0 := by
      simp only [intWordToInt, hmsb, ↓reduceIte]; omega
    rw [abs_of_neg hneg]
    have hmod := wordToNat_twoCompNeg_add (w + 1) x
    have hlt_n : (wordToNat (twoCompNeg (w + 1) x).val : ℤ) < (2 ^ (w + 1) : ℤ) := by
      exact_mod_cast wordToNat_lt (twoCompNeg (w + 1) x).val
    have hnn_n : (0 : ℤ) ≤ (wordToNat (twoCompNeg (w + 1) x).val : ℤ) := Nat.cast_nonneg _
    rw [Int.modEq_iff_dvd] at hmod
    rcases hmod with ⟨q, hq⟩
    have hxpos : (2 ^ w : ℤ) ≤ (wordToNat x : ℤ) := by rw [pow_succ'] at hsub; omega
    have hpow : (0 : ℤ) < (2 ^ (w + 1) : ℤ) := by positivity
    have h1 : -(2 ^ (w + 1) : ℤ) * 2 < -(wordToNat x : ℤ) - (wordToNat (twoCompNeg (w + 1) x).val : ℤ) := by omega
    have h2 : -(wordToNat x : ℤ) - (wordToNat (twoCompNeg (w + 1) x).val : ℤ) < 0 := by
      have : (0 : ℤ) < (2 ^ w : ℤ) := by positivity
      omega
    have hq_eq : q = -1 := by nlinarith
    rw [hq_eq] at hq; omega

/-- Exact non-overflowing signed two's-complement multiplication (`w` bits × `w` bits → `2 * w` bits). -/
def intMul : (w : ℕ) → BitWord w → BitWord w → BitComp (BitWord (2 * w))
  | 0, _, _ => BitComp.pure Fin.elim0
  | w + 1, x, y =>
      (intAbsWord w x).bind fun ax =>
        (intAbsWord w y).bind fun ay =>
          (shiftAddMul (w + 1) ax ay).bind fun prod =>
            (bXor (x (Fin.last w)) (y (Fin.last w))).bind fun negSign =>
              (twoCompNeg (2 * (w + 1)) prod).bind fun negProd =>
                wordMux (2 * (w + 1)) negSign negProd prod

lemma intMul_steps_le : ∀ (w : ℕ) (x y : BitWord w),
    (intMul w x y).steps ≤ 32 * w ^ 2 + 32 * w
  | 0, _, _ => by simp [intMul]
  | w + 1, x, y => by
      simp only [intMul, BitComp.bind_steps, intAbsWord_steps, bXor, twoCompNeg_steps, wordMux_steps]
      have hmul := shiftAddMul_steps_le (w + 1) (intAbsWord w x).val (intAbsWord w y).val
      omega

lemma intMul_spec : ∀ (w : ℕ) (x y : BitWord w),
    intWordToInt (intMul w x y).val = intWordToInt x * intWordToInt y
  | 0, _, _ => by simp [intWordToInt]
  | w + 1, x, y => by
      simp only [intMul, BitComp.bind_val, wordMux_val, bXor]
      set ax := (intAbsWord w x).val
      set ay := (intAbsWord w y).val
      set prod := (shiftAddMul (w + 1) ax ay).val
      have hax : (wordToNat ax : ℤ) = |intWordToInt x| := wordToNat_intAbsWord w x
      have hay : (wordToNat ay : ℤ) = |intWordToInt y| := wordToNat_intAbsWord w y
      have hprod : (wordToNat prod : ℤ) = |intWordToInt x| * |intWordToInt y| := by
        have hs := shiftAddMul_spec (w + 1) ax ay
        calc (wordToNat prod : ℤ) = ((wordToNat ax * wordToNat ay : ℕ) : ℤ) := by rw [hs]
          _ = (wordToNat ax : ℤ) * (wordToNat ay : ℤ) := by push_cast; rfl
          _ = |intWordToInt x| * |intWordToInt y| := by rw [hax, hay]
      have hxbd := intWordToInt_bounds x
      have hybd := intWordToInt_bounds y
      have hax_le : |intWordToInt x| ≤ (2 ^ w : ℤ) := abs_le.mpr ⟨hxbd.1, hxbd.2.le⟩
      have hay_le : |intWordToInt y| ≤ (2 ^ w : ℤ) := abs_le.mpr ⟨hybd.1, hybd.2.le⟩
      have hmul_abs : |intWordToInt x * intWordToInt y| ≤ (2 ^ (2 * w) : ℤ) := by
        rw [abs_mul, show (2 ^ (2 * w) : ℤ) = (2 ^ w : ℤ) * (2 ^ w : ℤ) by rw [two_mul, pow_add]]
        exact mul_le_mul hax_le hay_le (abs_nonneg _) (by positivity)
      have hlo : -(2 ^ (2 * w + 1) : ℤ) ≤ intWordToInt x * intWordToInt y := by
        have h1 := (abs_le.mp hmul_abs).1
        have h2 : (2 ^ (2 * w) : ℤ) ≤ (2 ^ (2 * w + 1) : ℤ) := by
          rw [pow_succ]; linarith [show (0 : ℤ) ≤ 2 ^ (2 * w) by positivity]
        linarith
      have hhi : intWordToInt x * intWordToInt y < (2 ^ (2 * w + 1) : ℤ) := by
        have h1 := (abs_le.mp hmul_abs).2
        have h2 : (2 ^ (2 * w) : ℤ) < (2 ^ (2 * w + 1) : ℤ) := by
          rw [pow_succ]; linarith [show (0 : ℤ) < 2 ^ (2 * w) by positivity]
        linarith
      have hxsign : x (Fin.last w) = true ↔ intWordToInt x < 0 := by
        have hlt : (wordToNat (fun i : Fin w => x i.castSucc) : ℤ) < (2 ^ w : ℤ) := by
          exact_mod_cast wordToNat_lt (fun i : Fin w => x i.castSucc)
        have hnn : (0 : ℤ) ≤ (wordToNat (fun i : Fin w => x i.castSucc) : ℤ) := Nat.cast_nonneg _
        simp only [intWordToInt]
        cases x (Fin.last w)
        · simp
        · simp; omega
      have hysign : y (Fin.last w) = true ↔ intWordToInt y < 0 := by
        have hlt : (wordToNat (fun i : Fin w => y i.castSucc) : ℤ) < (2 ^ w : ℤ) := by
          exact_mod_cast wordToNat_lt (fun i : Fin w => y i.castSucc)
        have hnn : (0 : ℤ) ≤ (wordToNat (fun i : Fin w => y i.castSucc) : ℤ) := Nat.cast_nonneg _
        simp only [intWordToInt]
        cases y (Fin.last w)
        · simp
        · simp; omega
      have h2w : 2 * (w + 1) = (2 * w + 1) + 1 := by omega
      set outW : BitWord (2 * (w + 1)) :=
        if xor (x (Fin.last w)) (y (Fin.last w)) then (twoCompNeg (2 * (w + 1)) prod).val else prod
      rw [← intWordToInt_cast h2w outW]
      refine intWordToInt_eq_of_mod _ (intWordToInt x * intWordToInt y) hlo hhi ?_
      rw [wordToNat_cast h2w outW]
      have h2wpow : (2 ^ (2 * (w + 1)) : ℤ) = (2 ^ ((2 * w + 1) + 1) : ℤ) := by rw [h2w]
      dsimp only [outW]
      cases hxs : x (Fin.last w) <;> cases hys : y (Fin.last w)
      · have hx0 : 0 ≤ intWordToInt x := le_of_not_gt fun h => by
          rw [hxsign.mpr h] at hxs; exact Bool.noConfusion hxs
        have hy0 : 0 ≤ intWordToInt y := le_of_not_gt fun h => by
          rw [hysign.mpr h] at hys; exact Bool.noConfusion hys
        simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
        rw [hprod, abs_of_nonneg hx0, abs_of_nonneg hy0]
      · have hx0 : 0 ≤ intWordToInt x := le_of_not_gt fun h => by
          rw [hxsign.mpr h] at hxs; exact Bool.noConfusion hxs
        have hy0 : intWordToInt y < 0 := hysign.mp hys
        simp only [Bool.xor_true, Bool.not_false, ↓reduceIte]
        have hmod := wordToNat_twoCompNeg_add (2 * (w + 1)) prod
        rw [h2wpow, hprod, abs_of_nonneg hx0, abs_of_neg hy0] at hmod
        simpa [mul_neg, neg_neg] using hmod
      · have hx0 : intWordToInt x < 0 := hxsign.mp hxs
        have hy0 : 0 ≤ intWordToInt y := le_of_not_gt fun h => by
          rw [hysign.mpr h] at hys; exact Bool.noConfusion hys
        simp only [Bool.xor_false, ↓reduceIte]
        have hmod := wordToNat_twoCompNeg_add (2 * (w + 1)) prod
        rw [h2wpow, hprod, abs_of_neg hx0, abs_of_nonneg hy0] at hmod
        simpa [neg_mul, neg_neg] using hmod
      · have hx0 : intWordToInt x < 0 := hxsign.mp hxs
        have hy0 : intWordToInt y < 0 := hysign.mp hys
        simp only [Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hprod, abs_of_neg hx0, abs_of_neg hy0, neg_mul_neg]

end FixedWidthArithmetic

/-! ## Section 3: Data-Oblivious `bitInsertionSort`, `bitMedian` & `bitOrderStat` -/

section SortingMedianOrderStat

/-- Generic data-oblivious compare-exchange insertion step for `BitWord w`. -/
def bitInsertCore (w : ℕ) (cmp : BitWord w → BitWord w → BitComp Bool)
    (x : BitWord w) : List (BitWord w) → BitComp (List (BitWord w))
  | [] => BitComp.pure [x]
  | y :: ys =>
      (cmp x y).bind fun le =>
        (wordMux w le x y).bind fun lo =>
          (wordMux w le y x).bind fun hi =>
            (bitInsertCore w cmp hi ys).map (lo :: ·)

lemma bitInsertCore_steps_le (w : ℕ) (cmp : BitWord w → BitWord w → BitComp Bool)
    (C_cmp : ℕ) (hC : ∀ a b, (cmp a b).steps ≤ C_cmp) :
    ∀ (x : BitWord w) (ys : List (BitWord w)),
      (bitInsertCore w cmp x ys).steps ≤ ys.length * (C_cmp + 2 * w)
  | _, [] => by simp [bitInsertCore]
  | x, y :: ys => by
      simp only [bitInsertCore, BitComp.bind_steps, BitComp.map_steps, wordMux_steps, List.length_cons]
      have h1 := hC x y
      have ih := bitInsertCore_steps_le w cmp C_cmp hC (wordMux w (cmp x y).val y x).val ys
      calc (cmp x y).steps + (w + (w + (bitInsertCore w cmp (wordMux w (cmp x y).val y x).val ys).steps))
          ≤ C_cmp + 2 * w + ys.length * (C_cmp + 2 * w) := by omega
        _ = (ys.length + 1) * (C_cmp + 2 * w) := by ring

lemma bitInsertCore_perm (w : ℕ) (cmp : BitWord w → BitWord w → BitComp Bool) :
    ∀ (x : BitWord w) (ys : List (BitWord w)),
      (bitInsertCore w cmp x ys).val.Perm (x :: ys)
  | x, [] => by simp [bitInsertCore]
  | x, y :: ys => by
      simp only [bitInsertCore, BitComp.bind_val, BitComp.map_val, wordMux_val]
      cases hle : (cmp x y).val
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ih := bitInsertCore_perm w cmp x ys
        exact (ih.cons y).trans (List.Perm.swap x y ys)
      · simp only [↓reduceIte]
        exact (bitInsertCore_perm w cmp y ys).cons x

lemma bitInsertCore_pairwise {α : Type} [LinearOrder α] (w : ℕ) (key : BitWord w → α)
    (cmp : BitWord w → BitWord w → BitComp Bool)
    (hcmp : ∀ a b, (cmp a b).val = decide (key a ≤ key b)) :
    ∀ (x : BitWord w) (ys : List (BitWord w)),
      ys.Pairwise (fun a b => key a ≤ key b) →
      (bitInsertCore w cmp x ys).val.Pairwise (fun a b => key a ≤ key b)
  | x, [], _ => by simp [bitInsertCore]
  | x, y :: ys, hsort => by
      simp only [bitInsertCore, BitComp.bind_val, BitComp.map_val, wordMux_val, hcmp]
      have ⟨hy_all, hys_sort⟩ := List.pairwise_cons.mp hsort
      by_cases hxy : key x ≤ key y
      · simp only [hxy, decide_true, ↓reduceIte]
        rw [List.pairwise_cons]
        refine ⟨?_, bitInsertCore_pairwise w key cmp hcmp y ys hys_sort⟩
        intro z hz
        have hmem := (bitInsertCore_perm w cmp y ys).subset hz
        rcases List.mem_cons.mp hmem with rfl | hz'
        · exact hxy
        · exact hxy.trans (hy_all z hz')
      · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hyx : key y ≤ key x := le_of_not_ge hxy
        rw [List.pairwise_cons]
        refine ⟨?_, bitInsertCore_pairwise w key cmp hcmp x ys hys_sort⟩
        intro z hz
        have hmem := (bitInsertCore_perm w cmp x ys).subset hz
        rcases List.mem_cons.mp hmem with rfl | hz'
        · exact hyx
        · exact hy_all z hz'

/-- Generic data-oblivious insertion sort on `List (BitWord w)`. -/
def bitInsertSortList (w : ℕ) (cmp : BitWord w → BitWord w → BitComp Bool) :
    List (BitWord w) → BitComp (List (BitWord w))
  | [] => BitComp.pure []
  | x :: xs => (bitInsertSortList w cmp xs).bind fun sorted => bitInsertCore w cmp x sorted

lemma bitInsertSortList_perm (w : ℕ) (cmp : BitWord w → BitWord w → BitComp Bool) :
    ∀ l : List (BitWord w), (bitInsertSortList w cmp l).val.Perm l
  | [] => by simp [bitInsertSortList]
  | x :: xs => by
      simp only [bitInsertSortList, BitComp.bind_val]
      exact (bitInsertCore_perm w cmp x _).trans ((bitInsertSortList_perm w cmp xs).cons x)

lemma bitInsertSortList_pairwise {α : Type} [LinearOrder α] (w : ℕ) (key : BitWord w → α)
    (cmp : BitWord w → BitWord w → BitComp Bool)
    (hcmp : ∀ a b, (cmp a b).val = decide (key a ≤ key b)) :
    ∀ l : List (BitWord w), (bitInsertSortList w cmp l).val.Pairwise (fun a b => key a ≤ key b)
  | [] => by simp [bitInsertSortList]
  | x :: xs => by
      simp only [bitInsertSortList, BitComp.bind_val]
      exact bitInsertCore_pairwise w key cmp hcmp x _ (bitInsertSortList_pairwise w key cmp hcmp xs)

lemma bitInsertSortList_steps_le (w : ℕ) (cmp : BitWord w → BitWord w → BitComp Bool)
    (C_cmp : ℕ) (hC : ∀ a b, (cmp a b).steps ≤ C_cmp) :
    ∀ l : List (BitWord w),
      (bitInsertSortList w cmp l).steps ≤ l.length * l.length * (C_cmp + 2 * w)
  | [] => by simp [bitInsertSortList]
  | x :: xs => by
      simp only [bitInsertSortList, BitComp.bind_steps, List.length_cons]
      have ih := bitInsertSortList_steps_le w cmp C_cmp hC xs
      have hins := bitInsertCore_steps_le w cmp C_cmp hC x (bitInsertSortList w cmp xs).val
      have hlen : (bitInsertSortList w cmp xs).val.length = xs.length :=
        (bitInsertSortList_perm w cmp xs).length_eq
      rw [hlen] at hins
      have hsq : xs.length * xs.length + xs.length ≤ (xs.length + 1) * (xs.length + 1) := by nlinarith
      calc (bitInsertSortList w cmp xs).steps + (bitInsertCore w cmp x _).steps
          ≤ xs.length * xs.length * (C_cmp + 2 * w) + xs.length * (C_cmp + 2 * w) := Nat.add_le_add ih hins
        _ = (xs.length * xs.length + xs.length) * (C_cmp + 2 * w) := by rw [Nat.add_mul]
        _ ≤ (xs.length + 1) * (xs.length + 1) * (C_cmp + 2 * w) := Nat.mul_le_mul_right _ hsq

/-- Self-contained uniqueness of sorted permutations over any `LinearOrder`. -/
private lemma list_eq_of_perm_pairwise_le {α : Type} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hperm, _, _ => absurd hperm.length_eq (by simp)
  | _ :: _, [], hperm, _, _ => absurd hperm.length_eq (by simp)
  | a :: t₁, b :: t₂, hperm, hs₁, hs₂ => by
      have ⟨ha_all, ht₁⟩ := List.pairwise_cons.mp hs₁
      have ⟨hb_all, ht₂⟩ := List.pairwise_cons.mp hs₂
      have hab : a ≤ b := by
        have hmem : b ∈ a :: t₁ := hperm.symm.subset (List.mem_cons_self ..)
        rcases List.mem_cons.mp hmem with rfl | hb'
        · exact le_rfl
        · exact ha_all b hb'
      have hba : b ≤ a := by
        have hmem : a ∈ b :: t₂ := hperm.subset (List.mem_cons_self ..)
        rcases List.mem_cons.mp hmem with rfl | ha'
        · exact le_rfl
        · exact hb_all a ha'
      have heq : a = b := le_antisymm hab hba
      subst heq
      congr 1
      exact list_eq_of_perm_pairwise_le ((List.perm_cons a).mp hperm) ht₁ ht₂

/-- Unsigned `bitInsertionSort N w` (`steps ≤ 16 * N^2 * w`). -/
def bitInsertionSort (N w : ℕ) (v : Fin N → BitWord w) : BitComp (List (BitWord w)) :=
  bitInsertSortList w (bitCmp w) (List.ofFn v)

lemma bitInsertionSort_steps_le (N w : ℕ) (v : Fin N → BitWord w) :
    (bitInsertionSort N w v).steps ≤ 16 * N ^ 2 * w := by
  have h := bitInsertSortList_steps_le w (bitCmp w) (8 * w) (bitCmp_steps_le w) (List.ofFn v)
  rw [List.length_ofFn] at h
  calc (bitInsertionSort N w v).steps ≤ N * N * (8 * w + 2 * w) := h
    _ = 10 * N ^ 2 * w := by ring
    _ ≤ 16 * N ^ 2 * w := by nlinarith

lemma bitInsertionSort_perm (N w : ℕ) (v : Fin N → BitWord w) :
    (bitInsertionSort N w v).val.Perm (List.ofFn v) :=
  bitInsertSortList_perm w (bitCmp w) (List.ofFn v)

lemma bitInsertionSort_sorted (N w : ℕ) (v : Fin N → BitWord w) :
    (bitInsertionSort N w v).val.Pairwise (fun a b => wordToNat a ≤ wordToNat b) :=
  bitInsertSortList_pairwise w wordToNat (bitCmp w) (bitCmp_val w) (List.ofFn v)

/-- Signed two's-complement `bitInsertionSortInt N w` (`steps ≤ 16 * N^2 * w`). -/
def bitInsertionSortInt (N w : ℕ) (v : Fin N → BitWord w) : BitComp (List (BitWord w)) :=
  bitInsertSortList w (intCmp w) (List.ofFn v)

lemma bitInsertionSortInt_steps_le (N w : ℕ) (v : Fin N → BitWord w) :
    (bitInsertionSortInt N w v).steps ≤ 16 * N ^ 2 * w := by
  rcases w with _ | w'
  · have h := bitInsertSortList_steps_le 0 (intCmp 0) 0 (fun _ _ => by simp [intCmp]) (List.ofFn v)
    simpa [bitInsertionSortInt] using h
  · have h := bitInsertSortList_steps_le (w' + 1) (intCmp (w' + 1)) (8 * (w' + 1) + 2)
      (intCmp_steps_le (w' + 1)) (List.ofFn v)
    rw [List.length_ofFn] at h
    have hlin : 8 * (w' + 1) + 2 + 2 * (w' + 1) ≤ 16 * (w' + 1) := by omega
    calc (bitInsertionSortInt N (w' + 1) v).steps
        ≤ N * N * (8 * (w' + 1) + 2 + 2 * (w' + 1)) := h
      _ ≤ N * N * (16 * (w' + 1)) := Nat.mul_le_mul_left _ hlin
      _ = 16 * N ^ 2 * (w' + 1) := by ring

lemma bitInsertionSortInt_perm (N w : ℕ) (v : Fin N → BitWord w) :
    (bitInsertionSortInt N w v).val.Perm (List.ofFn v) :=
  bitInsertSortList_perm w (intCmp w) (List.ofFn v)

lemma bitInsertionSortInt_sorted (N w : ℕ) (v : Fin N → BitWord w) :
    (bitInsertionSortInt N w v).val.Pairwise (fun a b => intWordToInt a ≤ intWordToInt b) :=
  bitInsertSortList_pairwise w intWordToInt (intCmp w) (intCmp_val w) (List.ofFn v)

/-- Computable signed dyadic median over `2 * k + 1` words (`steps ≤ 16 * (2 * k + 1)^2 * w`). -/
def bitMedian (k w : ℕ) (v : Fin (2 * k + 1) → BitWord w) : BitComp (BitWord w) :=
  (bitInsertionSortInt (2 * k + 1) w v).map fun sorted => sorted.getD k (zeroWord w)

lemma bitMedian_steps_le (k w : ℕ) (v : Fin (2 * k + 1) → BitWord w) :
    (bitMedian k w v).steps ≤ 16 * (2 * k + 1) ^ 2 * w :=
  bitInsertionSortInt_steps_le (2 * k + 1) w v

/-- Exact agreement of computable `bitMedian` with `WUP.Foundations.realMedian` on
    ANY signed dyadic scaling `2^(-s)`! -/
theorem bitMedian_eq_realMedian (k w s : ℕ) (v : Fin (2 * k + 1) → BitWord w) :
    (intWordToInt (bitMedian k w v).val : ℝ) / (2 : ℝ) ^ s =
      realMedian (fun r => (intWordToInt (v r) : ℝ) / (2 : ℝ) ^ s) := by
  let f : BitWord w → ℝ := fun x => (intWordToInt x : ℝ) / (2 : ℝ) ^ s
  set L := (bitInsertionSortInt (2 * k + 1) w v).val
  have hpermL : L.Perm (List.ofFn v) := bitInsertionSortInt_perm (2 * k + 1) w v
  have hperm : (L.map f).Perm ((List.ofFn (fun r => f (v r))).mergeSort (· ≤ ·)) := by
    have h1 : (L.map f).Perm ((List.ofFn v).map f) := hpermL.map f
    rw [List.map_ofFn] at h1
    exact h1.trans (List.mergeSort_perm _ _).symm
  have hs1 : (L.map f).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    refine (bitInsertionSortInt_sorted (2 * k + 1) w v).imp fun {a b} hab => ?_
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr hab) (by positivity)
  have hs2 : ((List.ofFn (fun r => f (v r))).mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort' (· ≤ ·) (List.ofFn (fun r => f (v r)))
  have hlist_eq : L.map f = (List.ofFn (fun r => f (v r))).mergeSort (· ≤ ·) :=
    list_eq_of_perm_pairwise_le hperm hs1 hs2
  have hlen : k < L.length := by
    have h1 := hpermL.length_eq
    rw [List.length_ofFn] at h1; omega
  have hgetD : f (L.getD k (zeroWord w)) = (L.map f).getD k 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
      Option.map_some, Option.getD_some]
  change f (L.getD k (zeroWord w)) = ((List.ofFn (fun r => f (v r))).mergeSort (· ≤ ·)).getD k 0
  rw [hgetD, hlist_eq]

/-- Computable unsigned dyadic median over `2 * k + 1` words (`steps ≤ 16 * (2 * k + 1)^2 * w`). -/
def bitMedianNat (k w : ℕ) (v : Fin (2 * k + 1) → BitWord w) : BitComp (BitWord w) :=
  (bitInsertionSort (2 * k + 1) w v).map fun sorted => sorted.getD k (zeroWord w)

lemma bitMedianNat_steps_le (k w : ℕ) (v : Fin (2 * k + 1) → BitWord w) :
    (bitMedianNat k w v).steps ≤ 16 * (2 * k + 1) ^ 2 * w :=
  bitInsertionSort_steps_le (2 * k + 1) w v

theorem bitMedianNat_eq_realMedian (k w s : ℕ) (v : Fin (2 * k + 1) → BitWord w) :
    (wordToNat (bitMedianNat k w v).val : ℝ) / (2 : ℝ) ^ s =
      realMedian (fun r => (wordToNat (v r) : ℝ) / (2 : ℝ) ^ s) := by
  let f : BitWord w → ℝ := fun x => (wordToNat x : ℝ) / (2 : ℝ) ^ s
  set L := (bitInsertionSort (2 * k + 1) w v).val
  have hpermL : L.Perm (List.ofFn v) := bitInsertionSort_perm (2 * k + 1) w v
  have hperm : (L.map f).Perm ((List.ofFn (fun r => f (v r))).mergeSort (· ≤ ·)) := by
    have h1 : (L.map f).Perm ((List.ofFn v).map f) := hpermL.map f
    rw [List.map_ofFn] at h1
    exact h1.trans (List.mergeSort_perm _ _).symm
  have hs1 : (L.map f).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    refine (bitInsertionSort_sorted (2 * k + 1) w v).imp fun {a b} hab => ?_
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity)
  have hs2 : ((List.ofFn (fun r => f (v r))).mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort' (· ≤ ·) (List.ofFn (fun r => f (v r)))
  have hlist_eq : L.map f = (List.ofFn (fun r => f (v r))).mergeSort (· ≤ ·) :=
    list_eq_of_perm_pairwise_le hperm hs1 hs2
  have hlen : k < L.length := by
    have h1 := hpermL.length_eq
    rw [List.length_ofFn] at h1; omega
  have hgetD : f (L.getD k (zeroWord w)) = (L.map f).getD k 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
      Option.map_some, Option.getD_some]
  change f (L.getD k (zeroWord w)) = ((List.ofFn (fun r => f (v r))).mergeSort (· ≤ ·)).getD k 0
  rw [hgetD, hlist_eq]

/-- Computable `k`-th order statistic (1-indexed, `1 ≤ k ≤ H`) via `bitInsertionSort`
    (`steps ≤ 16 * H^2 * w`). -/
def bitOrderStat (H w k : ℕ) (x : Fin H → BitWord w) : BitComp (BitWord w) :=
  (bitInsertionSort H w x).map fun sorted => sorted.getD (k - 1) (zeroWord w)

lemma bitOrderStat_steps_le (H w k : ℕ) (x : Fin H → BitWord w) :
    (bitOrderStat H w k x).steps ≤ 16 * H ^ 2 * w :=
  bitInsertionSort_steps_le H w x

private lemma finset_filter_card_eq_ofFn_countP {H : ℕ} {α : Type} (x : Fin H → α) (p : α → Bool) :
    (Finset.univ.filter (fun r : Fin H => p (x r) = true)).card = (List.ofFn x).countP p := by
  induction H with
  | zero => simp
  | succ H ih =>
      rw [List.ofFn_succ, List.countP_cons]
      have hsplit : (Finset.univ.filter (fun r : Fin (H + 1) => p (x r) = true)).card =
          (if p (x 0) = true then 1 else 0) +
          (Finset.univ.filter (fun r : Fin H => p (x r.succ) = true)).card := by
        rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
      rw [hsplit, ih (fun r => x r.succ)]
      cases p (x 0) <;> simp; omega

private lemma list_countP_lt_of_sorted_ge {w : ℕ} {L : List (BitWord w)} {m t : ℕ}
    (hsort : L.Pairwise (fun a b => wordToNat a ≤ wordToNat b)) (hm : m < L.length)
    (hle : t ≤ wordToNat L[m]) :
    L.countP (fun a => decide (wordToNat a < t)) ≤ m := by
  induction L generalizing m with
  | nil => simp at hm
  | cons a tl ih =>
      have ⟨ha_all, htl⟩ := List.pairwise_cons.mp hsort
      cases m with
      | zero =>
          simp only [List.getElem_cons_zero] at hle
          have h0 : decide (wordToNat a < t) = false := by simp; omega
          have htl0 : tl.countP (fun b => decide (wordToNat b < t)) = 0 := by
            rw [List.countP_eq_zero]
            intro b hb
            have := ha_all b hb
            simp; omega
          simp [h0, htl0]
      | succ m' =>
          simp only [List.length_cons] at hm
          simp only [List.getElem_cons_succ] at hle
          have ih' := ih htl (by omega) hle
          rw [List.countP_cons]
          cases decide (wordToNat a < t) <;> simp <;> omega

private lemma list_countP_ge_of_sorted_lt {w : ℕ} {L : List (BitWord w)} {m t : ℕ}
    (hsort : L.Pairwise (fun a b => wordToNat a ≤ wordToNat b)) (hm : m < L.length)
    (hlt : wordToNat L[m] < t) :
    m + 1 ≤ L.countP (fun a => decide (wordToNat a < t)) := by
  induction L generalizing m with
  | nil => simp at hm
  | cons a tl ih =>
      have ⟨ha_all, htl⟩ := List.pairwise_cons.mp hsort
      cases m with
      | zero =>
          simp only [List.getElem_cons_zero] at hlt
          have h0 : decide (wordToNat a < t) = true := by simp [hlt]
          rw [List.countP_cons, h0]; simp
      | succ m' =>
          simp only [List.length_cons] at hm
          simp only [List.getElem_cons_succ] at hlt
          have ha_le : wordToNat a ≤ wordToNat tl[m'] := ha_all _ (List.getElem_mem _)
          have h0 : decide (wordToNat a < t) = true := by simp; omega
          have ih' := ih htl (by omega) hlt
          rw [List.countP_cons, h0]; simp; omega

/-- Exact threshold characterization matching `kthOrderStat_ge_iff` character-for-character! -/
theorem bitOrderStat_ge_iff {H w k : ℕ} (hk1 : 1 ≤ k) (hkH : k ≤ H)
    (x : Fin H → BitWord w) (t : ℕ) :
    t ≤ wordToNat (bitOrderStat H w k x).val ↔
      (Finset.univ.filter (fun r : Fin H => wordToNat (x r) < t)).card < k := by
  set L := (bitInsertionSort H w x).val
  have hperm : L.Perm (List.ofFn x) := bitInsertionSort_perm H w x
  have hsort : L.Pairwise (fun a b => wordToNat a ≤ wordToNat b) := bitInsertionSort_sorted H w x
  have hlen : k - 1 < L.length := by
    have h1 := hperm.length_eq
    rw [List.length_ofFn] at h1; omega
  have hval : (bitOrderStat H w k x).val = L[k - 1] := by
    change L.getD (k - 1) (zeroWord w) = L[k - 1]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  have hcard : (Finset.univ.filter (fun r : Fin H => wordToNat (x r) < t)).card =
      L.countP (fun a => decide (wordToNat a < t)) := by
    have h1 := finset_filter_card_eq_ofFn_countP x (fun a => decide (wordToNat a < t))
    simp only [decide_eq_true_eq] at h1
    rw [h1, hperm.countP_eq]
  rw [hval, hcard]
  constructor
  · intro hle
    have h1 := list_countP_lt_of_sorted_ge hsort hlen hle
    omega
  · intro hlt_card
    by_contra hnot
    have hlt : wordToNat L[k - 1] < t := by omega
    have h1 := list_countP_ge_of_sorted_lt hsort hlen hlt
    omega

end SortingMedianOrderStat

/-! ## Section 4: Computable Pauli Deduplication & Exact `GF(2)` Gaussian Elimination -/

section PauliDedupAndRank

/-- Exact 2-bit encoding of `Pauli1` (`I ↦ (0,0)`, `X ↦ (1,0)`, `Z ↦ (0,1)`, `Y ↦ (1,1)`). -/
def pauli1XBool : Pauli1 → Bool
  | .I => false
  | .X => true
  | .Y => true
  | .Z => false

def pauli1ZBool : Pauli1 → Bool
  | .I => false
  | .X => false
  | .Y => true
  | .Z => true

/-- Conversion `Bool → ZMod 2`. -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

lemma boolToZMod2_pauli1X (p : Pauli1) : boolToZMod2 (pauli1XBool p) = pauli1X p := by
  cases p <;> rfl

lemma boolToZMod2_pauli1Z (p : Pauli1) : boolToZMod2 (pauli1ZBool p) = pauli1Z p := by
  cases p <;> rfl

lemma boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

lemma boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- 1-qubit Pauli equality circuit (5 bit-ops). -/
def pauli1EqBit (p q : Pauli1) : BitComp Bool :=
  (bEq (pauli1XBool p) (pauli1XBool q)).bind fun ex =>
    (bEq (pauli1ZBool p) (pauli1ZBool q)).bind fun ez => bAnd ex ez

lemma pauli1EqBit_val (p q : Pauli1) : (pauli1EqBit p q).val = decide (p = q) := by
  cases p <;> cases q <;> rfl

lemma pauli1EqBit_steps (p q : Pauli1) : (pauli1EqBit p q).steps = 5 := rfl

/-- 1-qubit symplectic inner product bit (3 bit-ops). -/
def pauli1SympBit (p q : Pauli1) : BitComp Bool :=
  (bAnd (pauli1XBool p) (pauli1ZBool q)).bind fun a =>
    (bAnd (pauli1ZBool p) (pauli1XBool q)).bind fun b => bXor a b

lemma pauli1SympBit_val (p q : Pauli1) :
    boolToZMod2 (pauli1SympBit p q).val = pauli1Symplectic p q := by
  cases p <;> cases q <;> decide

lemma pauli1SympBit_steps (p q : Pauli1) : (pauli1SympBit p q).steps = 3 := rfl

/-- `n`-qubit Pauli string equality circuit (`6 * n` bit-ops). -/
def pauliStrEqBit (n : ℕ) (P Q : PauliString n) : BitComp Bool :=
  BitComp.iter n true fun i acc => (pauli1EqBit (P i) (Q i)).bind fun eqi => bAnd acc eqi

lemma pauliStrEqBit_val : ∀ (n : ℕ) (P Q : PauliString n),
    (pauliStrEqBit n P Q).val = decide (P = Q)
  | 0, P, Q => by
      have h : P = Q := funext fun i => i.elim0
      simp [pauliStrEqBit, BitComp.iter, h]
  | n + 1, P, Q => by
      simp only [pauliStrEqBit, BitComp.iter, BitComp.bind_val]
      have ih := pauliStrEqBit_val n (fun i => P i.castSucc) (fun i => Q i.castSucc)
      change ((pauliStrEqBit n (fun i => P i.castSucc) (fun i => Q i.castSucc)).val &&
        (pauli1EqBit (P (Fin.last n)) (Q (Fin.last n))).val) = decide (P = Q)
      rw [ih, pauli1EqBit_val]
      by_cases hPQ : P = Q
      · subst hPQ; simp
      · simp only [hPQ, decide_false]
        by_contra h
        have h1 : (fun i : Fin n => P i.castSucc) = (fun i : Fin n => Q i.castSucc) := by
          simpa using (Bool.and_eq_true _ _).mp (Bool.eq_true_of_not_eq_false h) |>.1
        have h2 : P (Fin.last n) = Q (Fin.last n) := by
          simpa using (Bool.and_eq_true _ _).mp (Bool.eq_true_of_not_eq_false h) |>.2
        exact hPQ (funext fun i => Fin.lastCases h2 (fun j => congrFun h1 j) i)

lemma pauliStrEqBit_steps_le (n : ℕ) (P Q : PauliString n) :
    (pauliStrEqBit n P Q).steps ≤ 6 * n := by
  have h := BitComp.iter_steps_le n true
    (fun i acc => (pauli1EqBit (P i) (Q i)).bind fun eqi => bAnd acc eqi) 6 (fun _ _ => by rfl)
  exact h.trans_eq (Nat.mul_comm n 6)

/-- `n`-qubit Pauli symplectic bit (`4 * n` bit-ops). -/
def pauliStrSympBit (n : ℕ) (P Q : PauliString n) : BitComp Bool :=
  BitComp.iter n false fun i acc => (pauli1SympBit (P i) (Q i)).bind fun s => bXor acc s

lemma pauliStrSympBit_val : ∀ (n : ℕ) (P Q : PauliString n),
    boolToZMod2 (pauliStrSympBit n P Q).val = pauliSymplectic P Q
  | 0, _, _ => by simp [pauliStrSympBit, BitComp.iter, boolToZMod2, pauliSymplectic]
  | n + 1, P, Q => by
      simp only [pauliStrSympBit, BitComp.iter, BitComp.bind_val, bXor]
      rw [boolToZMod2_xor, pauli1SympBit_val]
      have ih := pauliStrSympBit_val n (fun i => P i.castSucc) (fun i => Q i.castSucc)
      change boolToZMod2 (pauliStrSympBit n (fun i => P i.castSucc) (fun i => Q i.castSucc)).val +
        pauli1Symplectic (P (Fin.last n)) (Q (Fin.last n)) = pauliSymplectic P Q
      rw [ih]; unfold pauliSymplectic; rw [Fin.sum_univ_castSucc]

lemma pauliStrSympBit_steps_le (n : ℕ) (P Q : PauliString n) :
    (pauliStrSympBit n P Q).steps ≤ 4 * n := by
  have h := BitComp.iter_steps_le n false
    (fun i acc => (pauli1SympBit (P i) (Q i)).bind fun s => bXor acc s) 4 (fun _ _ => by rfl)
  exact h.trans_eq (Nat.mul_comm n 4)

/-- Single comparison step for deduplicating `P i` against `P j`. -/
def bitPauliFreshStep (n M : ℕ) (P : Fin M → PauliString n) (i : Fin M)
    (j : Fin M) (acc : Bool) : BitComp Bool :=
  (pauliStrEqBit n (P j) (P i)).bind fun eqj =>
    (bNot eqj).bind fun neqj => bAnd acc neqj

lemma bitPauliFreshStep_steps_le (n M : ℕ) (P : Fin M → PauliString n) (i j : Fin M) (acc : Bool) :
    (bitPauliFreshStep n M P i j acc).steps ≤ 6 * n + 2 := by
  simp only [bitPauliFreshStep, BitComp.bind_steps, bNot, bAnd]
  have := pauliStrEqBit_steps_le n (P j) (P i); omega

lemma bitPauliFreshStep_val (n M : ℕ) (P : Fin M → PauliString n) (i j : Fin M) (acc : Bool) :
    (bitPauliFreshStep n M P i j acc).val = (acc && !decide (P j = P i)) := by
  simp only [bitPauliFreshStep, BitComp.bind_val, bNot, bAnd, pauliStrEqBit_val]

/-- Computable check whether `P i` is non-identity and distinct from all earlier `P j` (`j < i`). -/
def bitPauliIsFreshNonId (n M : ℕ) (P : Fin M → PauliString n) (i : Fin M) : BitComp Bool :=
  (pauliStrEqBit n (P i) (fun _ => Pauli1.I)).bind fun isId =>
    (bNot isId).bind fun nonId =>
      BitComp.iter i.val nonId fun j acc =>
        bitPauliFreshStep n M P i ⟨j.val, by omega⟩ acc

lemma bitPauliIsFreshNonId_steps_le (n M : ℕ) (P : Fin M → PauliString n) (i : Fin M) :
    (bitPauliIsFreshNonId n M P i).steps ≤ (i.val + 1) * (6 * n + 2) := by
  simp only [bitPauliIsFreshNonId, BitComp.bind_steps, bNot]
  have h1 := pauliStrEqBit_steps_le n (P i) (fun _ => Pauli1.I)
  have h2 := BitComp.iter_steps_le i.val (!(pauliStrEqBit n (P i) (fun _ => Pauli1.I)).val)
    (fun j acc => bitPauliFreshStep n M P i ⟨j.val, by omega⟩ acc) (6 * n + 2)
    (fun j acc => bitPauliFreshStep_steps_le n M P i ⟨j.val, by omega⟩ acc)
  calc (pauliStrEqBit n (P i) _).steps + (1 + (BitComp.iter i.val _ _).steps)
      ≤ (6 * n + 2) + i.val * (6 * n + 2) := by omega
    _ = (i.val + 1) * (6 * n + 2) := by ring

private lemma bitPauliIsFreshNonId_iter_val (n M : ℕ) (P : Fin M → PauliString n) (i : Fin M)
    (init : Bool) : ∀ (k : ℕ) (hk : k ≤ i.val),
    (BitComp.iter k init fun j acc => bitPauliFreshStep n M P i ⟨j.val, by omega⟩ acc).val =
      (init && decide (∀ j : Fin M, j.val < k → P j ≠ P i))
  | 0, _ => by simp [BitComp.iter]
  | k + 1, hk => by
      simp only [BitComp.iter, BitComp.bind_val]
      rw [bitPauliFreshStep_val]
      have ih := bitPauliIsFreshNonId_iter_val n M P i init k (by omega)
      change ((BitComp.iter k init fun j acc => bitPauliFreshStep n M P i ⟨j.val, by omega⟩ acc).val &&
        !decide (P ⟨k, by omega⟩ = P i)) = _
      rw [ih]
      cases init
      · simp
      · simp only [Bool.true_and]
        by_cases h1 : ∀ j : Fin M, j.val < k → P j ≠ P i
        · by_cases h2 : P ⟨k, by omega⟩ = P i
          · have hnot : ¬ ∀ j : Fin M, j.val < k + 1 → P j ≠ P i := fun hall =>
              hall ⟨k, by omega⟩ (Nat.lt_succ_self k) h2
            rw [decide_eq_true h1, decide_eq_true h2, decide_eq_false hnot]; rfl
          · have hall : ∀ j : Fin M, j.val < k + 1 → P j ≠ P i := fun j hj => by
              by_cases hjk : j.val < k
              · exact h1 j hjk
              · have heq : j = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [heq]; exact h2
            rw [decide_eq_true h1, decide_eq_false h2, decide_eq_true hall]; rfl
        · have hnot : ¬ ∀ j : Fin M, j.val < k + 1 → P j ≠ P i := fun hall =>
            h1 (fun j hj => hall j (Nat.lt_succ_of_lt hj))
          rw [decide_eq_false h1, decide_eq_false hnot]; rfl

lemma bitPauliIsFreshNonId_val (n M : ℕ) (P : Fin M → PauliString n) (i : Fin M) :
    (bitPauliIsFreshNonId n M P i).val =
      decide (P i ≠ (fun _ => Pauli1.I) ∧ ∀ j : Fin M, j.val < i.val → P j ≠ P i) := by
  simp only [bitPauliIsFreshNonId, BitComp.bind_val, bNot]
  rw [bitPauliIsFreshNonId_iter_val n M P i _ i.val le_rfl, pauliStrEqBit_val]
  by_cases hid : P i = fun _ => Pauli1.I
  · simp [hid]
  · by_cases hprev : ∀ j : Fin M, j.val < i.val → P j ≠ P i
    · rw [decide_eq_false hid, decide_eq_true hprev, decide_eq_true ⟨hid, hprev⟩]; rfl
    · rw [decide_eq_false hid, decide_eq_false hprev, decide_eq_false (fun h => hprev h.2)]; rfl

/-- Little-endian binary list to natural number (zero-cost representation projection). -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsToNat bs

/-- Number of set bits in a little-endian binary list (amortized potential). -/
def bitsPop : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + bitsPop bs

/-- Gate-level `+1` increment on a little-endian binary counter (`bNot` per flipped bit). -/
def bitIncBits : List Bool → BitComp (List Bool)
  | [] => (bNot false).map fun b => [b]
  | b :: bs =>
      (bNot b).bind fun nb =>
        if b then (bitIncBits bs).map (nb :: ·)
        else BitComp.pure (nb :: bs)

lemma bitsToNat_bitIncBits : ∀ xs : List Bool,
    bitsToNat (bitIncBits xs).val = bitsToNat xs + 1
  | [] => rfl
  | false :: bs => by simp [bitIncBits, bNot, bitsToNat]; omega
  | true :: bs => by
      simp only [bitIncBits, BitComp.bind_val, bNot, Bool.not_true, ↓reduceIte,
        BitComp.map_val, bitsToNat, Bool.toNat_false, Bool.toNat_true, zero_add]
      rw [bitsToNat_bitIncBits bs]; omega

lemma bitIncBits_amortized : ∀ xs : List Bool,
    (bitIncBits xs).steps + bitsPop (bitIncBits xs).val = bitsPop xs + 2
  | [] => rfl
  | false :: bs => by simp [bitIncBits, bNot, bitsPop]; omega
  | true :: bs => by
      simp only [bitIncBits, BitComp.bind_steps, BitComp.bind_val, bNot, Bool.not_true,
        ↓reduceIte, BitComp.map_steps, BitComp.map_val, bitsPop, Bool.toNat_false,
        Bool.toNat_true, zero_add]
      have ih := bitIncBits_amortized bs
      omega

/-- Single conditional-increment step of the binary popcount circuit. -/
def bitPopcountStep (flag : Bool) (acc : List Bool) : BitComp (List Bool) :=
  (bOr flag false).bind fun f =>
    if f then bitIncBits acc else BitComp.pure acc

/-- Gate-level amortized binary-counter popcount of `n` Boolean flags (`steps ≤ 3 * n`,
    exact value `bitsToNat (bitPopcount n flags).val = ∑ i : Fin n, (flags i).toNat`). -/
def bitPopcount (n : ℕ) (flags : Fin n → Bool) : BitComp (List Bool) :=
  BitComp.iter n [] fun i acc => bitPopcountStep (flags i) acc

lemma bitsToNat_bitPopcount : ∀ (n : ℕ) (flags : Fin n → Bool),
    bitsToNat (bitPopcount n flags).val = ∑ i : Fin n, (flags i).toNat
  | 0, _ => rfl
  | n + 1, flags => by
      have ih := bitsToNat_bitPopcount n (fun i => flags i.castSucc)
      change bitsToNat ((bitPopcount n (fun i => flags i.castSucc)).bind
        (bitPopcountStep (flags (Fin.last n)))).val = ∑ i : Fin (n + 1), (flags i).toNat
      rw [Fin.sum_univ_castSucc, BitComp.bind_val]
      simp only [bitPopcountStep, BitComp.bind_val, bOr, Bool.or_false]
      cases flags (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte, BitComp.pure_val, Bool.toNat_false, add_zero]
        exact ih
      · simp only [↓reduceIte, Bool.toNat_true]
        rw [bitsToNat_bitIncBits, ih]

lemma bitPopcount_amortized : ∀ (n : ℕ) (flags : Fin n → Bool),
    (bitPopcount n flags).steps + bitsPop (bitPopcount n flags).val ≤ 3 * n
  | 0, _ => le_rfl
  | n + 1, flags => by
      have ih := bitPopcount_amortized n (fun i => flags i.castSucc)
      change ((bitPopcount n (fun i => flags i.castSucc)).bind
        (bitPopcountStep (flags (Fin.last n)))).steps +
        bitsPop ((bitPopcount n (fun i => flags i.castSucc)).bind
          (bitPopcountStep (flags (Fin.last n)))).val ≤ 3 * (n + 1)
      rw [BitComp.bind_steps, BitComp.bind_val]
      simp only [bitPopcountStep, BitComp.bind_steps, BitComp.bind_val, bOr, Bool.or_false]
      cases flags (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte, BitComp.pure_steps, BitComp.pure_val]
        omega
      · simp only [↓reduceIte]
        have hinc := bitIncBits_amortized (bitPopcount n (fun i => flags i.castSucc)).val
        omega

lemma bitPopcount_steps_le (n : ℕ) (flags : Fin n → Bool) :
    (bitPopcount n flags).steps ≤ 3 * n := by
  have h := bitPopcount_amortized n flags
  omega

/-- Computable exact count of distinct non-identity Pauli strings (`≤ 7 * M^2 * (n + 1)` bit-ops),
    charging both pairwise Pauli comparisons and the amortized binary-counter popcount. -/
def bitPauliDedup (n M : ℕ) (P : Fin M → PauliString n) : BitComp ℕ :=
  (BitComp.mapFin M (bitPauliIsFreshNonId n M P)).bind fun flags =>
    (bitPopcount M flags).map bitsToNat

lemma bitPauliDedup_steps_le (n M : ℕ) (P : Fin M → PauliString n) :
    (bitPauliDedup n M P).steps ≤ 7 * M ^ 2 * (n + 1) := by
  simp only [bitPauliDedup, BitComp.bind_steps, BitComp.map_steps]
  have h1 := BitComp.mapFin_steps_le M (bitPauliIsFreshNonId n M P) (M * (6 * n + 2)) fun i =>
    (bitPauliIsFreshNonId_steps_le n M P i).trans (Nat.mul_le_mul_right _ (by omega))
  have h2 := bitPopcount_steps_le M (BitComp.mapFin M (bitPauliIsFreshNonId n M P)).val
  have hMle : M ≤ M ^ 2 := by nlinarith
  calc (BitComp.mapFin M (bitPauliIsFreshNonId n M P)).steps + (bitPopcount M _).steps
      ≤ M * (M * (6 * n + 2)) + 3 * M := Nat.add_le_add h1 h2
    _ ≤ M ^ 2 * (6 * n + 2) + 3 * M ^ 2 := by nlinarith
    _ = M ^ 2 * (6 * n + 5) := by ring
    _ ≤ M ^ 2 * (7 * (n + 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 7 * M ^ 2 * (n + 1) := by ring

lemma bitPauliDedup_val (n M : ℕ) (P : Fin M → PauliString n) :
    (bitPauliDedup n M P).val = ((Finset.univ.image P).erase (fun _ => Pauli1.I)).card := by
  simp only [bitPauliDedup, BitComp.bind_val, BitComp.map_val, bitsToNat_bitPopcount,
    BitComp.mapFin_val, bitPauliIsFreshNonId_val]
  let S : Finset (Fin M) := Finset.univ.filter fun i =>
    P i ≠ (fun _ => Pauli1.I) ∧ ∀ j : Fin M, j.val < i.val → P j ≠ P i
  have hsum : (∑ i : Fin M, (decide (P i ≠ (fun _ => Pauli1.I) ∧ ∀ j : Fin M, j.val < i.val → P j ≠ P i)).toNat) =
      S.card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [decide_eq_true h]; rfl
    · rw [decide_eq_false h]; rfl
  rw [hsum]
  symm
  refine (Finset.card_bij (fun (i : Fin M) _ => P i) ?_ ?_ ?_).symm
  · intro i hi
    have ⟨hne, _⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩
  · intro i hi j hj hij
    have ⟨_, hmin_i⟩ := (Finset.mem_filter.mp hi).2
    have ⟨_, hmin_j⟩ := (Finset.mem_filter.mp hj).2
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact absurd hij (hmin_j i hlt)
    · exact Fin.ext heq
    · exact absurd hij.symm (hmin_i j hgt)
  · intro Q hQ
    have ⟨hQne, hQimg⟩ := Finset.mem_erase.mp hQ
    have hex : ∃ k : ℕ, ∃ hk : k < M, P ⟨k, hk⟩ = Q := by
      rcases Finset.mem_image.mp hQimg with ⟨i, _, hi⟩
      exact ⟨i.val, i.isLt, hi⟩
    classical
    let k₀ := Nat.find hex
    have hk₀_spec := Nat.find_spec hex
    rcases hk₀_spec with ⟨hk₀_lt, hk₀_eq⟩
    refine ⟨⟨k₀, hk₀_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hk₀_eq⟩
    · rw [hk₀_eq]; exact hQne
    · intro j hj hjeq
      rw [hk₀_eq] at hjeq
      exact Nat.find_min hex hj ⟨j.isLt, hjeq⟩

/-- Build the `M × M` Boolean commutation matrix (`≤ 4 * M^2 * n` bit-ops). -/
def bitBuildCommMat (n M : ℕ) (P : Fin M → PauliString n) :
    BitComp (Fin M → Fin M → Bool) :=
  BitComp.mapFin M fun i => BitComp.mapFin M fun j => pauliStrSympBit n (P i) (P j)

lemma bitBuildCommMat_steps_le (n M : ℕ) (P : Fin M → PauliString n) :
    (bitBuildCommMat n M P).steps ≤ 4 * M ^ 2 * n := by
  have h := BitComp.mapFin_steps_le M (fun i => BitComp.mapFin M fun j => pauliStrSympBit n (P i) (P j))
    (M * (4 * n)) fun i => BitComp.mapFin_steps_le M _ (4 * n) (fun j => pauliStrSympBit_steps_le n (P i) (P j))
  calc (bitBuildCommMat n M P).steps ≤ M * (M * (4 * n)) := h
    _ = 4 * M ^ 2 * n := by ring

lemma bitBuildCommMat_val (n M : ℕ) (P : Fin M → PauliString n) (i j : Fin M) :
    boolToZMod2 ((bitBuildCommMat n M P).val i j) = pauliCommMatrix P i j := by
  simp only [bitBuildCommMat, BitComp.mapFin_val]
  exact pauliStrSympBit_val n (P i) (P j)

/-- Convert an `M × M` Boolean matrix to `Matrix (Fin M) (Fin M) (ZMod 2)`. -/
def boolMatToZMod2 {M : ℕ} (B : Fin M → Fin M → Bool) : Matrix (Fin M) (Fin M) (ZMod 2) :=
  Matrix.of fun i j => boolToZMod2 (B i j)

/-- Single row-check step for pivot search (`1` bit-op). -/
def bitFindPivotStep (M : ℕ) (B : Fin M → Fin M → Bool) (r : ℕ) (c i : Fin M)
    (acc : Option (Fin M)) : BitComp (Option (Fin M)) :=
  (bAnd (decide (r ≤ i.val)) (B i c)).map fun ok =>
    match acc with
    | some p => some p
    | none => if ok then some i else none

lemma bitFindPivotStep_steps (M : ℕ) (B : Fin M → Fin M → Bool) (r : ℕ) (c i : Fin M)
    (acc : Option (Fin M)) : (bitFindPivotStep M B r c i acc).steps = 1 := rfl

/-- Find the first pivot row `p ≥ r` with `B p c = true` (`M` bit-ops). -/
def bitFindPivotRow (M : ℕ) (B : Fin M → Fin M → Bool) (r : ℕ) (c : Fin M) :
    BitComp (Option (Fin M)) :=
  BitComp.iter M none fun i acc => bitFindPivotStep M B r c i acc

lemma bitFindPivotRow_steps_le (M : ℕ) (B : Fin M → Fin M → Bool) (r : ℕ) (c : Fin M) :
    (bitFindPivotRow M B r c).steps ≤ M := by
  unfold bitFindPivotRow
  have h := BitComp.iter_steps_le M none (fun i acc => bitFindPivotStep M B r c i acc) 1
    (fun i acc => le_of_eq (bitFindPivotStep_steps M B r c i acc))
  simpa using h

private lemma bitFindPivotRow_iter_spec (M : ℕ) (B : Fin M → Fin M → Bool) (r : ℕ) (c : Fin M) :
    ∀ (k : ℕ) (hk : k ≤ M),
      match (BitComp.iter k none fun i acc => bitFindPivotStep M B r c ⟨i.val, by omega⟩ acc).val with
      | some p => r ≤ p.val ∧ B p c = true
      | none => ∀ i : Fin M, i.val < k → r ≤ i.val → B i c = false
  | 0, _ => by simp [BitComp.iter]
  | k + 1, hk => by
      simp only [BitComp.iter, BitComp.bind_val]
      have ih := bitFindPivotRow_iter_spec M B r c k (by omega)
      set prev : Option (Fin M) :=
        (BitComp.iter k none fun i acc => bitFindPivotStep M B r c ⟨i.val, by omega⟩ acc).val
      change match (bitFindPivotStep M B r c ⟨k, by omega⟩ prev).val with
        | some p => r ≤ p.val ∧ B p c = true
        | none => ∀ i : Fin M, i.val < k + 1 → r ≤ i.val → B i c = false
      simp only [bitFindPivotStep, BitComp.map_val, bAnd]
      cases hprev : prev with
      | some p =>
          rw [hprev] at ih; exact ih
      | none =>
          rw [hprev] at ih
          by_cases hok : (decide (r ≤ k) && B ⟨k, by omega⟩ c) = true
          · simp only [hok, ↓reduceIte]
            have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hok
            exact ⟨of_decide_eq_true h1, h2⟩
          · simp only [hok]
            intro i hik hri
            by_cases hik' : i.val < k
            · exact ih i hik' hri
            · have hi_eq : i = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hi_eq]
              have hrk : decide (r ≤ k) = true := decide_eq_true (by omega)
              cases hbc : B ⟨k, by omega⟩ c
              · rfl
              · exact absurd (by simp [hrk, hbc]) hok

lemma bitFindPivotRow_spec (M : ℕ) (B : Fin M → Fin M → Bool) (r : ℕ) (c : Fin M) :
    match (bitFindPivotRow M B r c).val with
    | some p => r ≤ p.val ∧ B p c = true
    | none => ∀ i : Fin M, r ≤ i.val → B i c = false := by
  have h := bitFindPivotRow_iter_spec M B r c M le_rfl
  cases hres : (bitFindPivotRow M B r c).val with
  | some p =>
      change match (bitFindPivotRow M B r c).val with | some p => r ≤ p.val ∧ B p c = true | none => _ at h
      rw [hres] at h; exact h
  | none =>
      change match (bitFindPivotRow M B r c).val with | some p => r ≤ p.val ∧ B p c = true | none => _ at h
      rw [hres] at h; exact fun i hri => h i i.isLt hri

/-- Swap rows `r` and `p` of a Boolean `M × M` matrix (`0` gate steps: index permutation). -/
def bitRowSwap {M : ℕ} (B : Fin M → Fin M → Bool) (r p : Fin M) : Fin M → Fin M → Bool :=
  fun i => B (Equiv.swap r p i)

/-- Eliminate column `c` in ALL rows `i ≠ r` using pivot row `r` (`2 * M^2` bit-ops). -/
def bitElimCol (M : ℕ) (B : Fin M → Fin M → Bool) (r c : Fin M) :
    BitComp (Fin M → Fin M → Bool) :=
  BitComp.mapFin M fun i =>
    if i = r then BitComp.pure (B r)
    else
      BitComp.mapFin M fun j =>
        (bAnd (B i c) (B r j)).bind fun prod => bXor (B i j) prod

lemma bitElimCol_steps_le (M : ℕ) (B : Fin M → Fin M → Bool) (r c : Fin M) :
    (bitElimCol M B r c).steps ≤ 2 * M ^ 2 := by
  unfold bitElimCol
  refine (BitComp.mapFin_steps_le M _ (2 * M) fun i => ?_).trans (by ring_nf; exact le_rfl)
  split_ifs
  · simp
  · exact (BitComp.mapFin_steps_le M _ 2 fun _ => by rfl).trans_eq (Nat.mul_comm M 2)

lemma bitElimCol_val_eq (M : ℕ) (B : Fin M → Fin M → Bool) (r c i j : Fin M) :
    (bitElimCol M B r c).val i j =
      if i = r then B r j else xor (B i j) (B i c && B r j) := by
  simp only [bitElimCol, BitComp.mapFin_val]
  split_ifs with hir
  · rfl
  · simp only [BitComp.mapFin_val, BitComp.bind_val, bAnd, bXor]

/-- Single column step of computable RREF `GF(2)` Gaussian elimination. -/
def bitGF2ColStep (M : ℕ) (c : Fin M) (st : (Fin M → Fin M → Bool) × ℕ) :
    BitComp ((Fin M → Fin M → Bool) × ℕ) :=
  (bitFindPivotRow M st.1 st.2 c).bind fun opt =>
    match opt with
    | none => BitComp.pure st
    | some p =>
        if hr : st.2 < M then
          let rFin : Fin M := ⟨st.2, hr⟩
          let B1 := bitRowSwap st.1 rFin p
          (bitElimCol M B1 rFin c).map fun B2 => (B2, st.2 + 1)
        else BitComp.pure st

lemma bitGF2ColStep_steps_le (M : ℕ) (c : Fin M) (st : (Fin M → Fin M → Bool) × ℕ) :
    (bitGF2ColStep M c st).steps ≤ M + 2 * M ^ 2 := by
  simp only [bitGF2ColStep, BitComp.bind_steps]
  have h1 := bitFindPivotRow_steps_le M st.1 st.2 c
  cases (bitFindPivotRow M st.1 st.2 c).val with
  | none => simp; omega
  | some p =>
      split_ifs with hr
      · simp only [BitComp.map_steps]
        have h2 := bitElimCol_steps_le M (bitRowSwap st.1 ⟨st.2, hr⟩ p) ⟨st.2, hr⟩ c
        omega
      · simp; omega

/-- Full computable `GF(2)` Gaussian elimination rank (`≤ 2 * M^3 + M^2` bit-ops). -/
def bitGF2Rank (M : ℕ) (A : Fin M → Fin M → Bool) : BitComp ℕ :=
  (BitComp.iter M (A, 0) (bitGF2ColStep M)).map Prod.snd

lemma bitGF2Rank_steps_le (M : ℕ) (A : Fin M → Fin M → Bool) :
    (bitGF2Rank M A).steps ≤ 2 * M ^ 3 + M ^ 2 := by
  have h := BitComp.iter_steps_le M (A, 0) (bitGF2ColStep M) (M + 2 * M ^ 2)
    (fun c st => bitGF2ColStep_steps_le M c st)
  calc (bitGF2Rank M A).steps ≤ M * (M + 2 * M ^ 2) := h
    _ = 2 * M ^ 3 + M ^ 2 := by ring

private lemma rowSpan_bitRowSwap {M : ℕ} (B : Fin M → Fin M → Bool) (r p : Fin M) :
    Submodule.span (ZMod 2) (Set.range (boolMatToZMod2 (bitRowSwap B r p))) =
      Submodule.span (ZMod 2) (Set.range (boolMatToZMod2 B)) := by
  apply congrArg (Submodule.span (ZMod 2))
  apply Set.ext
  intro v
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Equiv.swap r p i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Equiv.swap r p i, by ext j; simp [boolMatToZMod2, bitRowSwap]⟩

private lemma rowSpan_bitElimCol {M : ℕ} (B : Fin M → Fin M → Bool) (r c : Fin M) :
    Submodule.span (ZMod 2) (Set.range (boolMatToZMod2 (bitElimCol M B r c).val)) =
      Submodule.span (ZMod 2) (Set.range (boolMatToZMod2 B)) := by
  have hrow : ∀ i : Fin M, boolMatToZMod2 (bitElimCol M B r c).val i =
      if i = r then boolMatToZMod2 B r
      else boolMatToZMod2 B i + boolToZMod2 (B i c) • boolMatToZMod2 B r := fun i => by
    ext j
    simp only [boolMatToZMod2, Matrix.of_apply, bitElimCol_val_eq]
    split_ifs with hir
    · rfl
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, boolToZMod2_xor, boolToZMod2_and, Matrix.of_apply]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [hrow i]
    split_ifs
    · exact Submodule.subset_span ⟨r, rfl⟩
    · exact Submodule.add_mem _ (Submodule.subset_span ⟨i, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hir : i = r
    · subst hir
      have : boolMatToZMod2 (bitElimCol M B i c).val i = boolMatToZMod2 B i := by rw [hrow i]; simp
      rw [← this]; exact Submodule.subset_span ⟨i, rfl⟩
    · have hr_mem : boolMatToZMod2 B r ∈
          Submodule.span (ZMod 2) (Set.range (boolMatToZMod2 (bitElimCol M B r c).val)) := by
        have : boolMatToZMod2 (bitElimCol M B r c).val r = boolMatToZMod2 B r := by rw [hrow r]; simp
        rw [← this]; exact Submodule.subset_span ⟨r, rfl⟩
      have hi_mem : boolMatToZMod2 B i + boolToZMod2 (B i c) • boolMatToZMod2 B r ∈
          Submodule.span (ZMod 2) (Set.range (boolMatToZMod2 (bitElimCol M B r c).val)) := by
        have : boolMatToZMod2 (bitElimCol M B r c).val i =
            boolMatToZMod2 B i + boolToZMod2 (B i c) • boolMatToZMod2 B r := by rw [hrow i]; simp [hir]
        rw [← this]; exact Submodule.subset_span ⟨i, rfl⟩
      have hsub := Submodule.sub_mem _ hi_mem (Submodule.smul_mem _ (boolToZMod2 (B i c)) hr_mem)
      rw [add_sub_cancel_right] at hsub
      exact hsub

private lemma bitGF2Rank_iter_invariant (M : ℕ) (A : Fin M → Fin M → Bool) :
    ∀ (t : ℕ) (ht : t ≤ M),
      let st := (BitComp.iter t (A, 0) (fun i => bitGF2ColStep M ⟨i.val, by omega⟩)).val
      ∃ (hr_M : st.2 ≤ M),
        st.2 ≤ t ∧
        Submodule.span (ZMod 2) (Set.range (boolMatToZMod2 st.1)) =
          Submodule.span (ZMod 2) (Set.range (boolMatToZMod2 A)) ∧
        (∃ piv : Fin st.2 → Fin M,
          (∀ k : Fin st.2, (piv k).val < t) ∧
          (∀ k : Fin st.2, st.1 ⟨k.val, lt_of_lt_of_le k.isLt hr_M⟩ (piv k) = true) ∧
          (∀ k : Fin st.2, ∀ i : Fin M, i.val ≠ k.val → st.1 i (piv k) = false)) ∧
        (∀ i : Fin M, st.2 ≤ i.val → ∀ c : Fin M, c.val < t → st.1 i c = false)
  | 0, _ => by
      refine ⟨Nat.zero_le M, le_rfl, rfl, ⟨Fin.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩,
        fun _ _ _ hc => absurd hc (Nat.not_lt_zero _)⟩
  | t + 1, ht => by
      dsimp only
      have hinv := bitGF2Rank_iter_invariant M A t (by omega)
      dsimp only at hinv
      set st₀ := (BitComp.iter t (A, 0) (fun i => bitGF2ColStep M ⟨i.val, by omega⟩)).val
      obtain ⟨hr_M, hr_t, hspan₀, ⟨piv₀, hpiv_lt, hpiv_one, hpiv_zero⟩, htail₀⟩ := hinv
      have hstep_eq : (BitComp.iter (t + 1) (A, 0) (fun i => bitGF2ColStep M ⟨i.val, by omega⟩)).val =
          (bitGF2ColStep M ⟨t, by omega⟩ st₀).val := rfl
      have hfind := bitFindPivotRow_spec M st₀.1 st₀.2 ⟨t, by omega⟩
      cases hopt : (bitFindPivotRow M st₀.1 st₀.2 ⟨t, by omega⟩).val with
      | none =>
          rw [hopt] at hfind
          have hstep_none :
              (BitComp.iter (t + 1) (A, 0) (fun i => bitGF2ColStep M ⟨i.val, by omega⟩)).val = st₀ := by
            rw [hstep_eq]
            simp only [bitGF2ColStep, BitComp.bind_val, hopt, BitComp.pure_val]
          rw [hstep_none]
          refine ⟨hr_M, by omega, hspan₀,
            ⟨piv₀, fun k => Nat.lt_succ_of_lt (hpiv_lt k), hpiv_one, hpiv_zero⟩, ?_⟩
          intro i hi c hc
          by_cases hct : c.val < t
          · exact htail₀ i hi c hct
          · have hc_eq : c = ⟨t, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hc_eq]; exact hfind i hi
      | some p =>
          rw [hopt] at hfind
          have hr_lt : st₀.2 < M := lt_of_le_of_lt hfind.1 p.isLt
          let rFin : Fin M := ⟨st₀.2, hr_lt⟩
          let B1 := bitRowSwap st₀.1 rFin p
          let B2 := (bitElimCol M B1 rFin ⟨t, by omega⟩).val
          have hstep_some :
              (BitComp.iter (t + 1) (A, 0) (fun i => bitGF2ColStep M ⟨i.val, by omega⟩)).val =
                (B2, st₀.2 + 1) := by
            rw [hstep_eq]
            simp only [bitGF2ColStep, BitComp.bind_val, hopt, hr_lt, ↓reduceDIte, BitComp.map_val, B2, B1, rFin]
          rw [hstep_some]
          have hB1_low : ∀ i : Fin M, i.val < st₀.2 → B1 i = st₀.1 i := fun i hi => by
            dsimp only [B1, bitRowSwap]
            have hne1 : i ≠ rFin := fun h => by have := congrArg Fin.val h; dsimp [rFin] at this; omega
            have hne2 : i ≠ p := fun h => by have := congrArg Fin.val h; omega
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          have hB1_r_t : B1 rFin ⟨t, by omega⟩ = true := by
            dsimp only [B1, bitRowSwap]; rw [Equiv.swap_apply_left]; exact hfind.2
          have hB1_tail : ∀ i : Fin M, st₀.2 ≤ i.val → ∀ c : Fin M, c.val < t → B1 i c = false := by
            intro i hi c hc
            dsimp only [B1, bitRowSwap]
            have hsw : st₀.2 ≤ (Equiv.swap rFin p i).val := by
              by_cases h1 : i = rFin
              · rw [h1, Equiv.swap_apply_left]; exact hfind.1
              · by_cases h2 : i = p
                · rw [h2, Equiv.swap_apply_right]
                · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi
            exact htail₀ _ hsw c hc
          refine ⟨by omega, by omega, ?_, ?_, ?_⟩
          · dsimp only [B2, B1]; rw [rowSpan_bitElimCol, rowSpan_bitRowSwap]; exact hspan₀
          · refine ⟨Fin.snoc piv₀ ⟨t, by omega⟩, ?_, ?_, ?_⟩
            · intro k
              refine Fin.lastCases ?_ ?_ k
              · simp
              · intro k'; simp [Nat.lt_succ_of_lt (hpiv_lt k')]
            · intro k
              refine Fin.lastCases ?_ ?_ k
              · simp only [Fin.snoc_last, Fin.val_last]
                change B2 rFin ⟨t, by omega⟩ = true
                dsimp only [B2]; rw [bitElimCol_val_eq]; simp [hB1_r_t]
              · intro k'
                simp only [Fin.snoc_castSucc, Fin.val_castSucc]
                dsimp only [B2]; rw [bitElimCol_val_eq]
                have hne : (⟨k'.val, by omega⟩ : Fin M) ≠ rFin := fun h => by
                  have := congrArg Fin.val h; dsimp [rFin] at this; omega
                simp only [hne, ↓reduceIte]
                have h0 : B1 rFin (piv₀ k') = false := hB1_tail rFin le_rfl (piv₀ k') (hpiv_lt k')
                rw [h0, Bool.and_false, Bool.xor_false]
                have hlow := congrFun (hB1_low ⟨k'.val, by omega⟩ k'.isLt) (piv₀ k')
                rw [hlow]; exact hpiv_one k'
            · intro k
              refine Fin.lastCases ?_ ?_ k
              · intro i hik
                simp only [Fin.snoc_last]
                have hne : i ≠ rFin := fun h => hik (congrArg Fin.val h)
                dsimp only [B2]; rw [bitElimCol_val_eq]
                simp only [hne, ↓reduceIte, hB1_r_t, Bool.and_true, Bool.xor_self]
              · intro k' i hik
                simp only [Fin.snoc_castSucc]
                have hik' : i.val ≠ k'.val := hik
                dsimp only [B2]; rw [bitElimCol_val_eq]
                have h0 : B1 rFin (piv₀ k') = false := hB1_tail rFin le_rfl (piv₀ k') (hpiv_lt k')
                split_ifs with hir
                · exact h0
                · rw [h0, Bool.and_false, Bool.xor_false]
                  by_cases hlt : i.val < st₀.2
                  · rw [congrFun (hB1_low i hlt) (piv₀ k')]; exact hpiv_zero k' i hik'
                  · exact hB1_tail i (by omega) (piv₀ k') (hpiv_lt k')
          · intro i hi c hc
            have hne : i ≠ rFin := fun h => by have := congrArg Fin.val h; dsimp [rFin] at this; omega
            dsimp only [B2]; rw [bitElimCol_val_eq]
            simp only [hne, ↓reduceIte]
            by_cases hct : c.val < t
            · rw [hB1_tail i (by omega) c hct, hB1_tail rFin le_rfl c hct, Bool.and_false, Bool.xor_false]
            · have hc_eq : c = ⟨t, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hc_eq, hB1_r_t, Bool.and_true, Bool.xor_self]

theorem bitGF2Rank_eq_rank (M : ℕ) (A : Fin M → Fin M → Bool) :
    (bitGF2Rank M A).val = (boolMatToZMod2 A).rank := by
  set st := (BitComp.iter M (A, 0) (fun i => bitGF2ColStep M ⟨i.val, by omega⟩)).val
  obtain ⟨hr_M, _, hspan, ⟨piv, _, hpiv_one, hpiv_zero⟩, htail⟩ :=
    bitGF2Rank_iter_invariant M A M le_rfl
  have hval : (bitGF2Rank M A).val = st.2 := rfl
  rw [hval]
  have hrange : LinearMap.range (boolMatToZMod2 A)ᵀ.mulVecLin =
      Submodule.span (ZMod 2) (Set.range (boolMatToZMod2 A)) := by
    rw [Matrix.range_mulVecLin]; rfl
  have hrank_span : (boolMatToZMod2 A).rank =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (boolMatToZMod2 A))) := by
    rw [← Matrix.rank_transpose, Matrix.rank, hrange]
  rw [hrank_span, ← hspan]
  let rows : Fin st.2 → (Fin M → ZMod 2) := fun k => boolMatToZMod2 st.1 ⟨k.val, lt_of_lt_of_le k.isLt hr_M⟩
  have hspan_eq : Submodule.span (ZMod 2) (Set.range (boolMatToZMod2 st.1)) =
      Submodule.span (ZMod 2) (Set.range rows) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i.val < st.2
      · exact Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩
      · have hzero : boolMatToZMod2 st.1 i = 0 := by
          ext c
          simp only [boolMatToZMod2, Matrix.of_apply, Pi.zero_apply]
          rw [htail i (by dsimp only [st] at hi; omega) c c.isLt]; rfl
        rw [hzero]; exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨⟨k.val, lt_of_lt_of_le k.isLt hr_M⟩, rfl⟩
  have hli : LinearIndependent (ZMod 2) rows := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hcoord := congrFun hg (piv k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
    rw [Finset.sum_eq_single k] at hcoord
    · have h1 : rows k (piv k) = 1 := by
        dsimp only [rows, boolMatToZMod2]
        rw [Matrix.of_apply, hpiv_one k]; rfl
      rw [h1, mul_one] at hcoord; exact hcoord
    · intro j _ hjk
      have h0 : rows j (piv k) = 0 := by
        dsimp only [rows, boolMatToZMod2]
        have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
        rw [Matrix.of_apply, hpiv_zero k ⟨j.val, lt_of_lt_of_le j.isLt hr_M⟩ hne]; rfl
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hspan_eq, finrank_span_eq_card hli, Fintype.card_fin]

/-- Combined computable Pauli deduplication + `GF(2)` commutation matrix rank
    (`steps ≤ 16 * M^2 * (n + M + 1)`). -/
def bitPauliDedupAndRank (n M : ℕ) (P : Fin M → PauliString n) : BitComp (ℕ × ℕ) :=
  (bitPauliDedup n M P).bind fun dedupCard =>
    (bitBuildCommMat n M P).bind fun commMat =>
      (bitGF2Rank M commMat).map fun rk => (dedupCard, rk)

lemma bitPauliDedupAndRank_steps_le (n M : ℕ) (P : Fin M → PauliString n) :
    (bitPauliDedupAndRank n M P).steps ≤ 16 * M ^ 2 * (n + M + 1) := by
  simp only [bitPauliDedupAndRank, BitComp.bind_steps, BitComp.map_steps]
  have h1 := bitPauliDedup_steps_le n M P
  have h2 := bitBuildCommMat_steps_le n M P
  have h3 := bitGF2Rank_steps_le M (bitBuildCommMat n M P).val
  calc (bitPauliDedup n M P).steps + ((bitBuildCommMat n M P).steps + (bitGF2Rank M _).steps)
      ≤ 7 * M ^ 2 * (n + 1) + (4 * M ^ 2 * n + (2 * M ^ 3 + M ^ 2)) := by omega
    _ = 11 * M ^ 2 * n + 2 * M ^ 3 + 8 * M ^ 2 := by ring
    _ ≤ 16 * M ^ 2 * (n + M + 1) := by nlinarith

theorem bitPauliDedupAndRank_spec (n M : ℕ) (P : Fin M → PauliString n) :
    (bitPauliDedupAndRank n M P).val.1 = ((Finset.univ.image P).erase (fun _ => Pauli1.I)).card ∧
    (bitPauliDedupAndRank n M P).val.2 = (pauliCommMatrix P).rank := by
  simp only [bitPauliDedupAndRank, BitComp.bind_val, BitComp.map_val]
  refine ⟨bitPauliDedup_val n M P, ?_⟩
  rw [bitGF2Rank_eq_rank]
  congr 1
  ext i j
  exact bitBuildCommMat_val n M P i j

end PauliDedupAndRank

/-! ## Section 5: Computable `p_bits`-Bit Dyadic CDF Sampler (`bitCumSample`) -/

section DyadicCumSample

/-- Single-entry CDF comparison `wordToNat x ≤ wordToNat coin` for `(p_bits + 1)`-bit `x`
    against `p_bits`-bit `coin` (`≤ 7 * p_bits + 3` bit-ops). -/
def bitCumSampleEntry (p_bits : ℕ) (x : BitWord (p_bits + 1)) (coin : BitWord p_bits) : BitComp Bool :=
  (bNot (x (Fin.last p_bits))).bind fun hiOk =>
    (bitCmp p_bits (fun i => x i.castSucc) coin).bind fun loOk =>
      bAnd hiOk loOk

lemma bitCumSampleEntry_steps_le (p_bits : ℕ) (x : BitWord (p_bits + 1))
    (coin : BitWord p_bits) :
    (bitCumSampleEntry p_bits x coin).steps ≤ 7 * p_bits + 3 := by
  simp only [bitCumSampleEntry, BitComp.bind_steps, bNot, bAnd]
  have h := bitCmp_steps_le_tight p_bits (fun i => x i.castSucc) coin
  omega

lemma bitCumSampleEntry_val (p_bits : ℕ) (x : BitWord (p_bits + 1))
    (coin : BitWord p_bits) :
    (bitCumSampleEntry p_bits x coin).val = decide (wordToNat x ≤ wordToNat coin) := by
  simp only [bitCumSampleEntry, BitComp.bind_val, bNot, bAnd, bitCmp_val]
  have hsplit : wordToNat x = wordToNat (fun i : Fin p_bits => x i.castSucc) +
      2 ^ p_bits * (x (Fin.last p_bits)).toNat := by
    conv_lhs => rw [← snocBit_init_self x]
    exact wordToNat_snocBit _ _
  have hcoin : wordToNat coin < 2 ^ p_bits := wordToNat_lt coin
  cases hmsb : x (Fin.last p_bits)
  · simp only [Bool.not_false, Bool.true_and]
    rw [hsplit, hmsb, Bool.toNat_false, mul_zero, add_zero]
  · simp only [Bool.not_true, Bool.false_and]
    have hnot : ¬ wordToNat x ≤ wordToNat coin := by
      rw [hsplit, hmsb, Bool.toNat_true, mul_one]; omega
    rw [decide_eq_false hnot]

/-- Computable `p_bits`-bit dyadic CDF sampler scanning monotone integer table
    `F_nat : Fin (D + 1) → BitWord (p_bits + 1)` against `p_bits`-bit coin `coin`,
    charging every comparison and the amortized binary-counter popcount in 1-bit gates. -/
def bitCumSample (D p_bits : ℕ) (hD : 0 < D)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1)) (coin : BitWord p_bits) : BitComp (Fin D) :=
  (BitComp.mapFin D fun j => bitCumSampleEntry p_bits (F_nat j.succ) coin).bind fun flags =>
    (bitPopcount D flags).map fun cntBits =>
      let cnt : ℕ := bitsToNat cntBits
      if h : cnt < D then ⟨cnt, h⟩ else ⟨D - 1, by omega⟩

lemma bitCumSample_steps_le_add_one (D p_bits : ℕ) (hD : 0 < D)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1)) (coin : BitWord p_bits) :
    (bitCumSample D p_bits hD F_nat coin).steps ≤ 16 * D * (p_bits + 1) := by
  simp only [bitCumSample, BitComp.bind_steps, BitComp.map_steps]
  have h1 := BitComp.mapFin_steps_le D _ (7 * p_bits + 3) fun j =>
    bitCumSampleEntry_steps_le p_bits (F_nat j.succ) coin
  calc _ ≤ D * (7 * p_bits + 3) + 3 * D := Nat.add_le_add h1 (bitPopcount_steps_le D _)
    _ = D * (7 * p_bits + 6) := by ring
    _ ≤ D * (16 * (p_bits + 1)) := Nat.mul_le_mul_left D (by omega)
    _ = 16 * D * (p_bits + 1) := by ring

lemma bitCumSample_steps_le (D p_bits : ℕ) (hD : 0 < D) (hp : 1 ≤ p_bits)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1)) (coin : BitWord p_bits) :
    (bitCumSample D p_bits hD F_nat coin).steps ≤ 16 * D * p_bits := by
  simp only [bitCumSample, BitComp.bind_steps, BitComp.map_steps]
  have h1 := BitComp.mapFin_steps_le D _ (7 * p_bits + 3) fun j =>
    bitCumSampleEntry_steps_le p_bits (F_nat j.succ) coin
  calc _ ≤ D * (7 * p_bits + 3) + 3 * D := Nat.add_le_add h1 (bitPopcount_steps_le D _)
    _ = D * (7 * p_bits + 6) := by ring
    _ ≤ D * (16 * p_bits) := Nat.mul_le_mul_left D (by omega)
    _ = 16 * D * p_bits := by ring

private lemma card_fin_filter_lt {D m : ℕ} (hm : m ≤ D) :
    (Finset.univ.filter (fun j : Fin D => j.val < m)).card = m := by
  let emb : Fin m → Fin D := fun k => ⟨k.val, lt_of_lt_of_le k.isLt hm⟩
  have hfilt : Finset.univ.filter (fun j : Fin D => j.val < m) = Finset.image emb Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
    constructor
    · intro h; exact ⟨⟨j.val, h⟩, rfl⟩
    · rintro ⟨k, rfl⟩; exact k.isLt
  have hinj : Function.Injective emb := fun a b h => Fin.ext (congrArg (Fin.val : Fin D → ℕ) h)
  rw [hfilt, Finset.card_image_of_injective Finset.univ hinj,
    Finset.card_univ, Fintype.card_fin]

lemma bitCumSample_val_eq_iff {D p_bits : ℕ} (hD : 0 < D)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1))
    (h0 : wordToNat (F_nat 0) = 0)
    (h1 : wordToNat (F_nat (Fin.last D)) = 2 ^ p_bits)
    (hmono : ∀ j : Fin D, wordToNat (F_nat j.castSucc) ≤ wordToNat (F_nat j.succ))
    (coin : BitWord p_bits) (i : Fin D) :
    (bitCumSample D p_bits hD F_nat coin).val = i ↔
      wordToNat (F_nat i.castSucc) ≤ wordToNat coin ∧ wordToNat coin < wordToNat (F_nat i.succ) := by
  have hmono_le : ∀ a b : Fin (D + 1), a.val ≤ b.val → wordToNat (F_nat a) ≤ wordToNat (F_nat b) := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing b with
    | zero =>
        have : a = b := Fin.ext (by omega)
        rw [this]
    | succ d ih =>
        have hlt : a.val + d < D := by omega
        let mid : Fin D := ⟨a.val + d, hlt⟩
        have h1' : wordToNat (F_nat a) ≤ wordToNat (F_nat mid.castSucc) :=
          ih mid.castSucc (by dsimp [mid]; omega) (by dsimp [mid])
        have h2' : mid.succ = b := Fin.ext (by dsimp [mid]; omega)
        rw [← h2']
        exact h1'.trans (hmono mid)
  have hcoinLt : wordToNat coin < 2 ^ p_bits := wordToNat_lt coin
  set cnt := ∑ j : Fin D, (decide (wordToNat (F_nat j.succ) ≤ wordToNat coin)).toNat
  have hval_cnt : (bitCumSample D p_bits hD F_nat coin).val =
      if h : cnt < D then ⟨cnt, h⟩ else ⟨D - 1, by omega⟩ := by
    simp only [bitCumSample, BitComp.bind_val, BitComp.map_val, bitsToNat_bitPopcount,
      BitComp.mapFin_val, bitCumSampleEntry_val]
    rfl
  have hcnt_lt : cnt < D := by
    have hbound : cnt ≤ ∑ _j ∈ Finset.univ.erase (⟨D - 1, by omega⟩ : Fin D), 1 := by
      dsimp only [cnt]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨D - 1, by omega⟩ : Fin D))]
      have hterm0 : (decide (wordToNat (F_nat (⟨D - 1, by omega⟩ : Fin D).succ) ≤ wordToNat coin)).toNat = 0 := by
        have hfl : (⟨D - 1, by omega⟩ : Fin D).succ = Fin.last D := Fin.ext (by simp; omega)
        rw [hfl, h1]; simp [Nat.not_le.mpr hcoinLt]
      rw [hterm0, zero_add]
      exact Finset.sum_le_sum fun j _ => by cases decide (wordToNat (F_nat j.succ) ≤ wordToNat coin) <;> decide
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hbound
    simp only [smul_eq_mul, mul_one] at hbound
    omega
  rw [hval_cnt, dite_eq_left hcnt_lt]
  have hcnt_card : cnt = (Finset.univ.filter (fun j : Fin D => wordToNat (F_nat j.succ) ≤ wordToNat coin)).card := by
    rw [Finset.card_filter]; dsimp only [cnt]
    refine Finset.sum_congr rfl fun j _ => by by_cases h : wordToNat (F_nat j.succ) ≤ wordToNat coin <;> simp [h]
  constructor
  · intro heq
    have hi_eq : cnt = i.val := congrArg Fin.val heq
    constructor
    · by_cases hi0 : i.val = 0
      · have : i.castSucc = 0 := Fin.ext hi0
        rw [this, h0]; exact Nat.zero_le _
      · by_contra hnot
        have hsub : Finset.univ.filter (fun j : Fin D => wordToNat (F_nat j.succ) ≤ wordToNat coin) ⊆
            Finset.univ.filter (fun j : Fin D => j.val < i.val - 1) := by
          intro j hj
          have hj_le := (Finset.mem_filter.mp hj).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hge
          have hle_j : wordToNat (F_nat i.castSucc) ≤ wordToNat (F_nat j.succ) :=
            hmono_le i.castSucc j.succ (by simp; omega)
          omega
        have hcard_le := Finset.card_le_card hsub
        rw [card_fin_filter_lt (by omega)] at hcard_le
        omega
    · by_contra hnot
      have hsup : Finset.univ.filter (fun j : Fin D => j.val < i.val + 1) ⊆
          Finset.univ.filter (fun j : Fin D => wordToNat (F_nat j.succ) ≤ wordToNat coin) := by
        intro j hj
        have hj_lt := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (hmono_le j.succ i.succ (by simp; omega)).trans (by omega)
      have hcard_ge := Finset.card_le_card hsup
      rw [card_fin_filter_lt (by omega)] at hcard_ge
      omega
  · rintro ⟨hlo, hhi⟩
    apply Fin.ext
    dsimp only
    rw [hcnt_card]
    have hfilt : Finset.univ.filter (fun j : Fin D => wordToNat (F_nat j.succ) ≤ wordToNat coin) =
        Finset.univ.filter (fun j : Fin D => j.val < i.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hle
        by_contra hge
        have := hmono_le i.succ j.succ (by simp; omega)
        omega
      · intro hlt
        exact (hmono_le j.succ i.castSucc (by simp; omega)).trans hlo
    rw [hfilt, card_fin_filter_lt (le_of_lt i.isLt)]

/-- Exact coin-count theorem matching `roundCumProbDist` (`distOfCumTable`) for every outcome `i`. -/
theorem bitCumSample_count_eq {D p_bits : ℕ} (hD : 0 < D)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1))
    (h0 : wordToNat (F_nat 0) = 0)
    (h1 : wordToNat (F_nat (Fin.last D)) = 2 ^ p_bits)
    (hmono : ∀ j : Fin D, wordToNat (F_nat j.castSucc) ≤ wordToNat (F_nat j.succ))
    (i : Fin D) :
    (Finset.univ.filter (fun coin : BitWord p_bits =>
        (bitCumSample D p_bits hD F_nat coin).val = i)).card =
      wordToNat (F_nat i.succ) - wordToNat (F_nat i.castSucc) := by
  have hmono_le : ∀ a b : Fin (D + 1), a.val ≤ b.val → wordToNat (F_nat a) ≤ wordToNat (F_nat b) := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing b with
    | zero => have : a = b := Fin.ext (by omega); rw [this]
    | succ d ih =>
        let mid : Fin D := ⟨a.val + d, by omega⟩
        have h1' := ih mid.castSucc (by dsimp [mid]; omega) (by dsimp [mid])
        have h2' : mid.succ = b := Fin.ext (by dsimp [mid]; omega)
        rw [← h2']; exact h1'.trans (hmono mid)
  have hhi_le : wordToNat (F_nat i.succ) ≤ 2 ^ p_bits := by
    rw [← h1]; exact hmono_le i.succ (Fin.last D) (Nat.le_of_lt_succ i.succ.isLt)
  have hlo_le : wordToNat (F_nat i.castSucc) ≤ wordToNat (F_nat i.succ) := hmono i
  let a := wordToNat (F_nat i.castSucc)
  let b := wordToNat (F_nat i.succ)
  let emb : Fin (b - a) → BitWord p_bits := fun m => natToWord p_bits (a + m.val)
  have hfilt_eq : Finset.univ.filter (fun coin : BitWord p_bits =>
        (bitCumSample D p_bits hD F_nat coin).val = i) =
      Finset.image emb Finset.univ := by
    ext coin
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
      bitCumSample_val_eq_iff hD F_nat h0 h1 hmono]
    constructor
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨wordToNat coin - a, by omega⟩, ?_⟩
      have heq : a + (wordToNat coin - a) = wordToNat coin := by omega
      rw [heq, natToWord_wordToNat]
    · rintro ⟨m, rfl⟩
      have hlt : a + m.val < 2 ^ p_bits := by omega
      rw [wordToNat_natToWord_of_lt hlt]
      omega
  rw [hfilt_eq, Finset.card_image_of_injective Finset.univ ?_, Finset.card_univ, Fintype.card_fin]
  intro m₁ m₂ hm
  have h1' := congrArg wordToNat hm
  dsimp only [emb] at h1'
  rw [wordToNat_natToWord_of_lt (by omega), wordToNat_natToWord_of_lt (by omega)] at h1'
  exact Fin.ext (by omega)

end DyadicCumSample

/-! ## Section 6: Computable Domain Classical Controllers -/

section DomainControllers

/-- 1. Computable CountSketch logical sign decoding `z_i = g_i ⊕ z_bin(b(i))` (`steps = M`). -/
def bitCountSketchDecode (M k : ℕ) (b : Fin M → Fin (4 * k))
    (g : Fin M → Bool) (z_bin : Fin (4 * k) → Bool) : BitComp (Fin M → Bool) :=
  BitComp.mapFin M fun i => bXor (g i) (z_bin (b i))

lemma bitCountSketchDecode_steps (M k : ℕ) (b : Fin M → Fin (4 * k))
    (g : Fin M → Bool) (z_bin : Fin (4 * k) → Bool) :
    (bitCountSketchDecode M k b g z_bin).steps = M := by
  rw [bitCountSketchDecode, BitComp.mapFin_steps_eq]; simp [bXor]

lemma bitCountSketchDecode_val (M k : ℕ) (b : Fin M → Fin (4 * k))
    (g : Fin M → Bool) (z_bin : Fin (4 * k) → Bool) (i : Fin M) :
    (bitCountSketchDecode M k b g z_bin).val i = xor (g i) (z_bin (b i)) := by
  rw [bitCountSketchDecode, BitComp.mapFin_val]; rfl

/-- Exact agreement with `Qubit` (`ZMod 2`) addition `effectiveZ`! -/
lemma bitCountSketchDecode_zmod2 (M k : ℕ) (b : Fin M → Fin (4 * k))
    (g : Fin M → Bool) (z_bin : Fin (4 * k) → Bool) (i : Fin M) :
    boolToZMod2 ((bitCountSketchDecode M k b g z_bin).val i) =
      boolToZMod2 (g i) + boolToZMod2 (z_bin (b i)) := by
  rw [bitCountSketchDecode_val, boolToZMod2_xor]

/-- Helper: sign-extend a `(w + 1)`-bit word by `k` extra sign bits to width `w + k + 1` (0 gate steps). -/
def signExtendBy (w : ℕ) : (k : ℕ) → BitWord (w + 1) → BitWord (w + k + 1)
  | 0, x => x
  | k + 1, x => signExtend (signExtendBy w k x)

lemma intWordToInt_signExtendBy (w : ℕ) : ∀ (k : ℕ) (x : BitWord (w + 1)),
    intWordToInt (signExtendBy w k x) = intWordToInt x
  | 0, _ => rfl
  | k + 1, x => by
      change intWordToInt (signExtend (signExtendBy w k x)) = intWordToInt x
      rw [intWordToInt_signExtend, intWordToInt_signExtendBy w k x]

/-- Auxiliary signed dot-product accumulator across `t` steps (output width `2 * w + t`). -/
def bitSignedDotAux (w : ℕ) : (t : ℕ) → (Fin t → BitWord w) → (Fin t → BitWord w) →
    BitComp (BitWord (2 * w + t))
  | 0, _, _ => BitComp.pure (zeroWord (2 * w + 0))
  | t + 1, c, v =>
      (bitSignedDotAux w t (fun j => c j.castSucc) (fun j => v j.castSucc)).bind fun acc =>
        (intMul w (c (Fin.last t)) (v (Fin.last t))).bind fun prod =>
          match w with
          | 0 => BitComp.pure (zeroWord (2 * 0 + (t + 1)))
          | w' + 1 =>
              let prodExt : BitWord (2 * (w' + 1) + t) :=
                fun i => signExtendBy (2 * w' + 1) t (fun j => prod ⟨j.val, by omega⟩) ⟨i.val, by omega⟩
              intAdd (2 * (w' + 1) + t) (fun i => acc ⟨i.val, by omega⟩) prodExt

lemma bitSignedDotAux_steps_le (w : ℕ) : ∀ (t : ℕ) (c v : Fin t → BitWord w),
    (bitSignedDotAux w t c v).steps ≤ 32 * t * (w + t + 1) ^ 2
  | 0, _, _ => by simp [bitSignedDotAux]
  | t + 1, c, v => by
      simp only [bitSignedDotAux, BitComp.bind_steps]
      have ih := bitSignedDotAux_steps_le w t (fun j => c j.castSucc) (fun j => v j.castSucc)
      have hmul := intMul_steps_le w (c (Fin.last t)) (v (Fin.last t))
      have ih' : (bitSignedDotAux w t (fun j => c j.castSucc) (fun j => v j.castSucc)).steps ≤
          32 * t * (w + (t + 1) + 1) ^ 2 :=
        ih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
      cases w with
      | zero =>
          simp only [BitComp.pure_steps]
          have : (intMul 0 (c (Fin.last t)) (v (Fin.last t))).steps = 0 := rfl
          nlinarith
      | succ w' =>
          set acc := (bitSignedDotAux (w' + 1) t (fun j => c j.castSucc) (fun j => v j.castSucc)).val
          set prod := (intMul (w' + 1) (c (Fin.last t)) (v (Fin.last t))).val
          set prodExt : BitWord (2 * (w' + 1) + t) :=
            fun i => signExtendBy (2 * w' + 1) t (fun j => prod ⟨j.val, by omega⟩) ⟨i.val, by omega⟩
          have hadd := intAdd_steps_le (2 * (w' + 1) + t) (fun i => acc ⟨i.val, by omega⟩) prodExt
          have hstep : (32 * (w' + 1) ^ 2 + 32 * (w' + 1)) + 8 * (2 * (w' + 1) + t + 1) ≤
              32 * ((w' + 1) + (t + 1) + 1) ^ 2 := by nlinarith
          calc (bitSignedDotAux (w' + 1) t _ _).steps +
                ((intMul (w' + 1) _ _).steps + (intAdd (2 * (w' + 1) + t) (fun i => acc ⟨i.val, by omega⟩) prodExt).steps)
              ≤ 32 * t * ((w' + 1) + (t + 1) + 1) ^ 2 + 32 * ((w' + 1) + (t + 1) + 1) ^ 2 := by omega
            _ = 32 * (t + 1) * ((w' + 1) + (t + 1) + 1) ^ 2 := by ring

lemma bitSignedDotAux_spec (w : ℕ) : ∀ (t : ℕ) (c v : Fin t → BitWord w),
    intWordToInt (bitSignedDotAux w t c v).val = ∑ j : Fin t, intWordToInt (c j) * intWordToInt (v j)
  | 0, _, _ => by simp [bitSignedDotAux, intWordToInt_zeroWord]
  | t + 1, c, v => by
      simp only [bitSignedDotAux, BitComp.bind_val, Fin.sum_univ_castSucc]
      have ih := bitSignedDotAux_spec w t (fun j => c j.castSucc) (fun j => v j.castSucc)
      cases w with
      | zero =>
          simp only [BitComp.pure_val]
          rw [intWordToInt_zeroWord]
          simp [intWordToInt]
      | succ w' =>
          rw [intAdd_spec, intWordToInt_cast rfl, ih]
          rw [intWordToInt_cast (by omega : (2 * w' + 1) + t + 1 = 2 * (w' + 1) + t)]
          rw [intWordToInt_signExtendBy, intWordToInt_cast (by omega : 2 * (w' + 1) = (2 * w' + 1) + 1)]
          rw [intMul_spec]

/-- 2. Computable feedback linear combination `∑_{t : Fin T} coeffs t i * vals t i` across
    all `M` observables (`steps ≤ 32 * M * T * (w + T + 1)^2`). -/
def bitFeedbackLinearComb (M T w : ℕ) (coeffs : Fin T → Fin M → BitWord w)
    (vals : Fin T → Fin M → BitWord w) : BitComp (Fin M → BitWord (2 * w + T)) :=
  BitComp.mapFin M fun i => bitSignedDotAux w T (fun t => coeffs t i) (fun t => vals t i)

lemma bitFeedbackLinearComb_steps_le (M T w : ℕ) (coeffs vals : Fin T → Fin M → BitWord w) :
    (bitFeedbackLinearComb M T w coeffs vals).steps ≤ 32 * M * T * (w + T + 1) ^ 2 := by
  have h := BitComp.mapFin_steps_le M _ (32 * T * (w + T + 1) ^ 2) fun i =>
    bitSignedDotAux_steps_le w T (fun t => coeffs t i) (fun t => vals t i)
  calc (bitFeedbackLinearComb M T w coeffs vals).steps
      ≤ M * (32 * T * (w + T + 1) ^ 2) := h
    _ = 32 * M * T * (w + T + 1) ^ 2 := by ring

theorem bitFeedbackLinearComb_spec (M T w : ℕ) (coeffs vals : Fin T → Fin M → BitWord w) (i : Fin M) :
    intWordToInt ((bitFeedbackLinearComb M T w coeffs vals).val i) =
      ∑ t : Fin T, intWordToInt (coeffs t i) * intWordToInt (vals t i) := by
  rw [bitFeedbackLinearComb, BitComp.mapFin_val]
  exact bitSignedDotAux_spec w T (fun t => coeffs t i) (fun t => vals t i)

/-- 3. Computable Pauli weighted-voting update step (`counts i + votes i`, threshold check `thresh ≤ nextCount`,
    `steps ≤ 16 * L * (w + 1)`). -/
def bitVotingStep (L w : ℕ) (counts : Fin L → BitWord w) (votes : Fin L → Bool)
    (thresh : BitWord w) : BitComp ((Fin L → BitWord w) × (Fin L → Bool)) :=
  (BitComp.mapFin L fun i =>
    (rippleInc w (counts i) (votes i)).bind fun incRes =>
      (bitCmp w thresh incRes.1).map fun ok => (incRes.1, ok)).map fun arr =>
    (fun i => (arr i).1, fun i => (arr i).2)

lemma bitVotingStep_steps_le (L w : ℕ) (counts : Fin L → BitWord w) (votes : Fin L → Bool)
    (thresh : BitWord w) :
    (bitVotingStep L w counts votes thresh).steps ≤ 16 * L * (w + 1) := by
  unfold bitVotingStep
  rw [BitComp.map_steps]
  refine (BitComp.mapFin_steps_le L _ (10 * w) fun i => ?_).trans (by nlinarith)
  simp only [BitComp.bind_steps, BitComp.map_steps, rippleInc_steps]
  have := bitCmp_steps_le w thresh (rippleInc w (counts i) (votes i)).val.1
  omega

theorem bitVotingStep_spec (L w : ℕ) (counts : Fin L → BitWord w) (votes : Fin L → Bool)
    (thresh : BitWord w) (i : Fin L) (hno : wordToNat (counts i) + (votes i).toNat < 2 ^ w) :
    wordToNat ((bitVotingStep L w counts votes thresh).val.1 i) =
      wordToNat (counts i) + (votes i).toNat ∧
    (bitVotingStep L w counts votes thresh).val.2 i =
      decide (wordToNat thresh ≤ wordToNat (counts i) + (votes i).toNat) := by
  simp only [bitVotingStep, BitComp.map_val, BitComp.mapFin_val, BitComp.bind_val, bitCmp_val]
  have hinc := rippleInc_spec w (counts i) (votes i)
  have hcout0 : (rippleInc w (counts i) (votes i)).val.2.toNat = 0 := by
    cases h : (rippleInc w (counts i) (votes i)).val.2
    · rfl
    · rw [h] at hinc; simp at hinc; omega
  rw [hcout0, mul_zero, add_zero] at hinc
  exact ⟨hinc, by rw [hinc]⟩

/-- 4. Computable peeling sign update (`if quarter < h_hat i then !(σ i) else σ i`,
    `steps ≤ 8 * M * (w + 1)`). -/
def bitPeelingUpdate (M w : ℕ) (σ : Fin M → Bool) (h_hat : Fin M → BitWord w)
    (quarter : BitWord w) : BitComp (Fin M → Bool) :=
  BitComp.mapFin M fun i =>
    (bitLt w quarter (h_hat i)).bind fun flip => bXor (σ i) flip

lemma bitPeelingUpdate_steps_le (M w : ℕ) (σ : Fin M → Bool) (h_hat : Fin M → BitWord w)
    (quarter : BitWord w) :
    (bitPeelingUpdate M w σ h_hat quarter).steps ≤ 8 * M * (w + 1) := by
  unfold bitPeelingUpdate
  refine (BitComp.mapFin_steps_le M _ (7 * w + 1) fun i => ?_).trans (by nlinarith)
  simp only [BitComp.bind_steps, bitLt, BitComp.map_steps, rippleSub_steps, bXor]; omega

theorem bitPeelingUpdate_spec (M w : ℕ) (σ : Fin M → Bool) (h_hat : Fin M → BitWord w)
    (quarter : BitWord w) (i : Fin M) :
    (bitPeelingUpdate M w σ h_hat quarter).val i =
      if wordToNat quarter < wordToNat (h_hat i) then !(σ i) else σ i := by
  simp only [bitPeelingUpdate, BitComp.mapFin_val, BitComp.bind_val, bitLt_val, bXor]
  by_cases h : wordToNat quarter < wordToNat (h_hat i) <;> cases σ i <;> simp [h]

/-- Auxiliary single-coordinate midpoint grid accumulator (output width `w + j + 1`). -/
def bitMidpointCoord (w : ℕ) : (j : ℕ) → (Fin j → Bool) → (Fin j → BitWord w) →
    BitComp (BitWord (w + j + 1))
  | 0, _, _ => BitComp.pure (zeroWord (w + 0 + 1))
  | j + 1, hist, stepVal =>
      (bitMidpointCoord w j (fun t => hist t.castSucc) (fun t => stepVal t.castSucc)).bind fun acc =>
        let stepPos : BitWord (w + 1) := snocBit (stepVal (Fin.last j)) false
        let stepExt : BitWord (w + j + 1) := signExtendBy w j stepPos
        if hist (Fin.last j) then
          intSub (w + j + 1) acc stepExt
        else
          intAdd (w + j + 1) acc stepExt

lemma bitMidpointCoord_steps_le (w : ℕ) : ∀ (j : ℕ) (hist : Fin j → Bool) (stepVal : Fin j → BitWord w),
    (bitMidpointCoord w j hist stepVal).steps ≤ 16 * j * (w + j + 1)
  | 0, _, _ => by simp [bitMidpointCoord]
  | j + 1, hist, stepVal => by
      simp only [bitMidpointCoord, BitComp.bind_steps]
      have ih := bitMidpointCoord_steps_le w j (fun t => hist t.castSucc) (fun t => stepVal t.castSucc)
      set acc := (bitMidpointCoord w j (fun t => hist t.castSucc) (fun t => stepVal t.castSucc)).val
      set stepExt := signExtendBy w j (snocBit (stepVal (Fin.last j)) false)
      have h1 : 16 * j * (w + j + 1) ≤ 16 * j * (w + (j + 1) + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hstep : (if hist (Fin.last j) then intSub (w + j + 1) acc stepExt
          else intAdd (w + j + 1) acc stepExt).steps ≤ 16 * (w + (j + 1) + 1) := by
        cases hist (Fin.last j)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have := intAdd_steps_le (w + j + 1) acc stepExt; omega
        · simp only [↓reduceIte]
          have := intSub_steps_le (w + j + 1) acc stepExt; omega
      calc (bitMidpointCoord w j _ _).steps +
            (if hist (Fin.last j) then intSub (w + j + 1) acc stepExt
              else intAdd (w + j + 1) acc stepExt).steps
          ≤ 16 * j * (w + (j + 1) + 1) + 16 * (w + (j + 1) + 1) := by omega
        _ = 16 * (j + 1) * (w + (j + 1) + 1) := by ring

lemma bitMidpointCoord_spec (w : ℕ) : ∀ (j : ℕ) (hist : Fin j → Bool) (stepVal : Fin j → BitWord w),
    intWordToInt (bitMidpointCoord w j hist stepVal).val =
      ∑ t : Fin j, -(if hist t then (1 : ℤ) else -1) * (wordToNat (stepVal t) : ℤ)
  | 0, _, _ => by simp [bitMidpointCoord, intWordToInt_zeroWord]
  | j + 1, hist, stepVal => by
      simp only [bitMidpointCoord, BitComp.bind_val, Fin.sum_univ_castSucc]
      have ih := bitMidpointCoord_spec w j (fun t => hist t.castSucc) (fun t => stepVal t.castSucc)
      have hpos : intWordToInt (snocBit (stepVal (Fin.last j)) false) =
          (wordToNat (stepVal (Fin.last j)) : ℤ) := by
        rw [intWordToInt_eq_sub, wordToNat_snocBit]
        have hlast : snocBit (stepVal (Fin.last j)) false (Fin.last w) = false := by simp [snocBit]
        simp [hlast]
      cases hb : hist (Fin.last j)
      · simp only [Bool.false_eq_true, ↓reduceIte, intAdd_spec, intWordToInt_signExtendBy, hpos, ih]
        ring
      · simp only [↓reduceIte, intSub_spec, intWordToInt_signExtendBy, hpos, ih]
        ring

/-- 5. Computable exact peeling midpoint grid reconstruction across all `M` observables
    and `J` peeling levels (`steps ≤ 16 * M * J * (w + J + 1)`). -/
def bitMidpointGrid (M J w : ℕ) (hist : Fin J → Fin M → Bool)
    (stepVal : Fin J → BitWord w) : BitComp (Fin M → BitWord (w + J + 1)) :=
  BitComp.mapFin M fun i => bitMidpointCoord w J (fun t => hist t i) stepVal

lemma bitMidpointGrid_steps_le (M J w : ℕ) (hist : Fin J → Fin M → Bool)
    (stepVal : Fin J → BitWord w) :
    (bitMidpointGrid M J w hist stepVal).steps ≤ 16 * M * J * (w + J + 1) := by
  have h := BitComp.mapFin_steps_le M _ (16 * J * (w + J + 1)) fun i =>
    bitMidpointCoord_steps_le w J (fun t => hist t i) stepVal
  calc (bitMidpointGrid M J w hist stepVal).steps
      ≤ M * (16 * J * (w + J + 1)) := h
    _ = 16 * M * J * (w + J + 1) := by ring

theorem bitMidpointGrid_spec (M J w : ℕ) (hist : Fin J → Fin M → Bool)
    (stepVal : Fin J → BitWord w) (i : Fin M) :
    intWordToInt ((bitMidpointGrid M J w hist stepVal).val i) =
      ∑ t : Fin J, -(if hist t i then (1 : ℤ) else -1) * (wordToNat (stepVal t) : ℤ) := by
  rw [bitMidpointGrid, BitComp.mapFin_val]
  exact bitMidpointCoord_spec w J (fun t => hist t i) stepVal

/-- 6. Computable Stage-2 tied gradient rescaling `scale * est i` across all `M` pool operators
    (`steps ≤ 32 * M * (w + 1)^2`). -/
def bitTiedGradCombine (M w : ℕ) (scale : BitWord w) (est : Fin M → BitWord w) :
    BitComp (Fin M → BitWord (2 * w)) :=
  BitComp.mapFin M fun i => intMul w scale (est i)

lemma bitTiedGradCombine_steps_le (M w : ℕ) (scale : BitWord w) (est : Fin M → BitWord w) :
    (bitTiedGradCombine M w scale est).steps ≤ 32 * M * (w + 1) ^ 2 := by
  have h := BitComp.mapFin_steps_le M _ (32 * w ^ 2 + 32 * w) fun i =>
    intMul_steps_le w scale (est i)
  have h1 : 32 * w ^ 2 + 32 * w ≤ 32 * (w + 1) ^ 2 := by nlinarith
  calc (bitTiedGradCombine M w scale est).steps ≤ M * (32 * w ^ 2 + 32 * w) := h
    _ ≤ M * (32 * (w + 1) ^ 2) := Nat.mul_le_mul_left M h1
    _ = 32 * M * (w + 1) ^ 2 := by ring

theorem bitTiedGradCombine_spec (M w : ℕ) (scale : BitWord w) (est : Fin M → BitWord w) (i : Fin M) :
    intWordToInt ((bitTiedGradCombine M w scale est).val i) =
      intWordToInt scale * intWordToInt (est i) := by
  rw [bitTiedGradCombine, BitComp.mapFin_val]
  exact intMul_spec w scale (est i)

end DomainControllers

end WUP.Foundations
