import WUP.Foundations.SolovayKitaev

/-!
# Finite-Precision Single-Qubit Solovay–Kitaev Core (`WUP.Foundations.FiniteSolovayKitaevCore`)

Step-counted, deterministic fixed-point arithmetic and single-qubit `U(2)` Dawson–Nielsen
Solovay–Kitaev synthesis operating **strictly on finite integer representations** (never
reading exact complex/real entries of the target unitary `U`):

1. **Section 1 — Explicit Step-Counted Fixed-Point Model (`SynthComp`, `FiniteEntryMat`, `FPC`, `FPQ`):**
   - `FiniteEntryMat q b := Matrix (Fin q → Qubit) (Fin q → Qubit) (ℤ × ℤ)` encoding `b`-bit
     dyadic complex entries `2^{-b}(re + i·im)`,
   - 100% computable step-counted monad `SynthComp α` (`pure`, `bind`, explicit arithmetic/gate
     primitives — zero uncharged arbitrary `map`),
   - Fixed-point integer arithmetic (`fpAddC`, `fpSubC`, `fpNegC`, `fpCmpLeC`, `fpMulC`,
     `fpDivC`, `fpSqrtC`, `fpShiftScaleC`) with proved `≤ 2^{-B}` rounding bounds,
   - Fixed-point complex (`FPC`) and quaternion (`FPQ`) operations + algebraic Lipschitz lemmas.
2. **Section 2 — Zero-Trig Fixed-Point `U(2) → SU(2)` & Word Evaluation (`fpUnitSqrtC`, `fpU2ToQuatC`, `fpEval1QWordC`):**
   - Overlapping-branch algebraic unit complex square root (`re ≥ 0` vs `re < 0`, denominator `≥ 1/2`),
   - Algebraic determinant-phase extraction `fpU2ToQuatC` (zero trig, zero `Complex.arg`),
   - Fixed-point Clifford+T word quaternion evaluation `fpEval1QWordC` using only `fpSqrtC`.
3. **Section 3 — Fixed-Point Group Commutator & Dawson–Nielsen Recursion (`fpGroupCommutatorC`, `fpSynthSU2C`, `fpSynthU2C`):**
   - Overlapping-branch bisector conjugation (`fpGroupCommutatorC`, denominators always `≥ d/4`),
   - Parametric computable recursion `fpSynthSU2C net k B q_hat` with exact geometric-series
     linear precision schedule `η(k) = 2^{-120·(3/2)^k}` and `skEps' k = (1/36)·2^{-2·(3/2)^k}`,
   - Universal fixed constant `1/512`-net `skBaseNet` extracted once from `sk_su2_synth_mat`
     (independent of `q, p, U_hat`), yielding uniform `U(2)` synthesis `fpSynthU2C` with
     polynomial deterministic bit-op bound `O(p^6)` and `O(p^4)` gate length.
-/

namespace WUP.Foundations

open BigOperators Matrix
open scoped Matrix.Norms.L2Operator

/-! ## Section 1: Explicit Step-Counted Computation Model & Fixed-Point Arithmetic -/

section FixedPointCore

/-- Discrete `b`-bit dyadic complex matrix on `q` qubits: entry `(re, im) : ℤ × ℤ`
    encodes `2^{-b} (re + i · im)`. -/
abbrev FiniteEntryMat (q _b : ℕ) : Type :=
  Matrix (Fin q → Qubit) (Fin q → Qubit) (ℤ × ℤ)

/-- Decode a `B`-bit fixed-point integer `a : ℤ` to the real number `a · 2^{-B}`. -/
noncomputable def dyadic (B : ℕ) (a : ℤ) : ℝ :=
  (a : ℝ) * (2 : ℝ) ^ (-(B : ℝ))

/-- Fixed-point complex number `(re, im) : ℤ × ℤ` at fractional scale `2^{-B}`. -/
abbrev FPC : Type := ℤ × ℤ

/-- Fixed-point quaternion `(w, x, y, z)` at fractional scale `2^{-B}`. -/
structure FPQ where
  w : ℤ
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

/-- Decode a `b`-bit fixed-point complex pair `(re, im)` into `ℂ`. -/
noncomputable def decodeFiniteEntry (b : ℕ) (z : FPC) : ℂ :=
  ⟨dyadic b z.1, dyadic b z.2⟩

/-- Decode a `FiniteEntryMat q b` into a complex matrix on `Fin q → Qubit`. -/
noncomputable def decodeFiniteMat (q b : ℕ) (U_hat : FiniteEntryMat q b) :
    Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ :=
  fun x y => decodeFiniteEntry b (U_hat x y)

/-- Explicit step-counted deterministic computation returning a value of type `α`
    together with its accumulated elementary bit-operation count `steps`. -/
structure SynthComp (α : Type) where
  val : α
  steps : ℕ

/-- Zero-cost structural return (wire bundling / constant tuple). -/
def SynthComp.pure {α : Type} (a : α) : SynthComp α :=
  ⟨a, 0⟩

/-- Sequential composition summing bit-operation counts.
    Using `match` instead of `let r := f c.val; ⟨r.val, c.steps + r.steps⟩` avoids
    exponential kernel-reduction blowup when nested `bind`s are unfolded. -/
def SynthComp.bind {α β : Type} (c : SynthComp α) (f : α → SynthComp β) : SynthComp β :=
  match c with
  | ⟨a, s1⟩ =>
    match f a with
    | ⟨b, s2⟩ => ⟨b, s1 + s2⟩

@[simp] lemma SynthComp.pure_val {α : Type} (a : α) : (SynthComp.pure a).val = a := rfl
@[simp] lemma SynthComp.pure_steps {α : Type} (a : α) : (SynthComp.pure a).steps = 0 := rfl
@[simp] lemma SynthComp.bind_val {α β : Type} (c : SynthComp α) (f : α → SynthComp β) :
    (c.bind f).val = (f c.val).val := by
  cases c with
  | mk a s1 => rfl
@[simp] lemma SynthComp.bind_steps {α β : Type} (c : SynthComp α) (f : α → SynthComp β) :
    (c.bind f).steps = c.steps + (f c.val).steps := by
  cases c with
  | mk a s1 => rfl

/-- Exact fixed-point representation of `1` at scale `2^B`. -/
def fpOne (B : ℕ) : ℤ := (2 : ℤ) ^ B

/-- Exact fixed-point representation of `1/2` at scale `2^B` (for `B ≥ 1`). -/
def fpHalf (B : ℕ) : ℤ := (2 : ℤ) ^ (B - 1)

/-- Step-counted fixed-point addition (`O(B)` bit ops, exact). -/
def fpAddC (B : ℕ) (a b : ℤ) : SynthComp ℤ :=
  ⟨a + b, 8 * (B + 16)⟩

/-- Step-counted fixed-point subtraction (`O(B)` bit ops, exact). -/
def fpSubC (B : ℕ) (a b : ℤ) : SynthComp ℤ :=
  ⟨a - b, 8 * (B + 16)⟩

/-- Step-counted fixed-point negation (`O(B)` bit ops, exact). -/
def fpNegC (B : ℕ) (a : ℤ) : SynthComp ℤ :=
  ⟨-a, 4 * (B + 16)⟩

/-- Step-counted integer comparison `a ≤ b` (`O(B)` bit ops, exact). -/
def fpCmpLeC (B : ℕ) (a b : ℤ) : SynthComp Bool :=
  ⟨decide (a ≤ b), 8 * (B + 16)⟩

/-- Step-counted fixed-point halving `⌊a / 2⌋` (`O(B)` bit ops). -/
def fpHalfC (B : ℕ) (a : ℤ) : SynthComp ℤ :=
  ⟨a / 2, 4 * (B + 16)⟩

/-- Step-counted fixed-point doubling `2 * a` (`O(B)` bit ops, exact). -/
def fpDoubleC (B : ℕ) (a : ℤ) : SynthComp ℤ :=
  ⟨2 * a, 4 * (B + 16)⟩

/-- Step-counted fixed-point multiplication `⌊(a * b) / 2^B⌋` (`O(B^2)` bit ops). -/
def fpMulC (B : ℕ) (a b : ℤ) : SynthComp ℤ :=
  ⟨(a * b) / (2 : ℤ) ^ B, 32 * (B + 16) ^ 2⟩

/-- Step-counted fixed-point division `⌊(a * 2^B) / b⌋` (`O(B^2)` bit ops, safe `0` if `b = 0`). -/
def fpDivC (B : ℕ) (a b : ℤ) : SynthComp ℤ :=
  ⟨if b = 0 then 0 else (a * (2 : ℤ) ^ B) / b, 32 * (B + 16) ^ 2⟩

/-- Step-counted fixed-point square root `⌊√(a · 2^B)⌋` (`O(B^2)` bit ops, safe `0` if `a ≤ 0`). -/
def fpSqrtC (B : ℕ) (a : ℤ) : SynthComp ℤ :=
  ⟨if a ≤ 0 then 0 else Int.ofNat (Nat.sqrt (a.toNat * 2 ^ B)), 32 * (B + 16) ^ 2⟩

/-- Clamp a `b`-bit integer to `[-2 · 2^b, 2 · 2^b]` and rescale to `B`-bit fixed-point (`b ≤ B`). -/
def fpClampShiftC (b B : ℕ) (a : ℤ) : SynthComp ℤ :=
  let cap : ℤ := 2 * (2 : ℤ) ^ b
  let clamped : ℤ := max (-cap) (min cap a)
  ⟨clamped * (2 : ℤ) ^ (B - b), 16 * (B + 16)⟩

/-- Step-counted single Clifford+T gate emission (1 step). -/
def fpEmitGateC {q : ℕ} (g : CliffordTGate q) : SynthComp (List (CliffordTGate q)) :=
  ⟨[g], 1⟩

/-- Step-counted Clifford+T word emission (`w.length` steps). -/
def fpEmitWordC {q : ℕ} (w : List (CliffordTGate q)) : SynthComp (List (CliffordTGate q)) :=
  ⟨w, w.length⟩

/-- Step-counted Clifford+T word concatenation (`w₁.length + w₂.length + 1` steps). -/
def fpAppendC {q : ℕ} (w₁ w₂ : List (CliffordTGate q)) : SynthComp (List (CliffordTGate q)) :=
  ⟨w₁ ++ w₂, w₁.length + w₂.length + 1⟩

/-- Computable single-qubit gate inverse on `CliffordTGate 1`. -/
def fpGateInv1Q : CliffordTGate 1 → CliffordTGate 1
  | .H i => .H i
  | .T i => .Tdag i
  | .Tdag i => .T i
  | .CNOT ctrl tgt hne => .CNOT ctrl tgt hne

/-- Computable single-qubit word inverse on `List (CliffordTGate 1)`. -/
def fpWordInv1Q (w : List (CliffordTGate 1)) : List (CliffordTGate 1) :=
  (w.map fpGateInv1Q).reverse

/-- Step-counted single-qubit word inversion (`w.length + 1` steps). -/
def fpWordInv1QC (w : List (CliffordTGate 1)) : SynthComp (List (CliffordTGate 1)) :=
  ⟨fpWordInv1Q w, w.length + 1⟩

/-- Step-counted lifting of a 1-qubit Clifford+T word to qubit `i : Fin q` (`w.length + 1` steps). -/
def fpLiftWordC {q : ℕ} (i : Fin q) (w : List (CliffordTGate 1)) : SynthComp (List (CliffordTGate q)) :=
  ⟨liftCliffordTWord i w, w.length + 1⟩

@[simp] lemma fpWordInv1Q_length (w : List (CliffordTGate 1)) :
    (fpWordInv1Q w).length = w.length := by
  simp [fpWordInv1Q]

lemma fpAddC_val (B : ℕ) (a b : ℤ) : (fpAddC B a b).val = a + b := rfl
lemma fpSubC_val (B : ℕ) (a b : ℤ) : (fpSubC B a b).val = a - b := rfl
lemma fpNegC_val (B : ℕ) (a : ℤ) : (fpNegC B a).val = -a := rfl
lemma fpCmpLeC_val (B : ℕ) (a b : ℤ) : (fpCmpLeC B a b).val = decide (a ≤ b) := rfl
lemma fpHalfC_val (B : ℕ) (a : ℤ) : (fpHalfC B a).val = a / 2 := rfl
lemma fpDoubleC_val (B : ℕ) (a : ℤ) : (fpDoubleC B a).val = 2 * a := rfl
lemma fpMulC_val (B : ℕ) (a b : ℤ) : (fpMulC B a b).val = (a * b) / (2 : ℤ) ^ B := rfl

/-! ### Exact Rounding Lemmas for Fixed-Point Integer Arithmetic -/

lemma two_rpow_neg_pos (B : ℕ) : (0 : ℝ) < (2 : ℝ) ^ (-(B : ℝ)) := by
  positivity

lemma two_rpow_neg_eq_inv (B : ℕ) : (2 : ℝ) ^ (-(B : ℝ)) = ((2 : ℝ) ^ B)⁻¹ := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

lemma two_rpow_neg_mul_two_pow (B : ℕ) :
    ((2 : ℝ) ^ B) * (2 : ℝ) ^ (-(B : ℝ)) = 1 := by
  rw [two_rpow_neg_eq_inv, mul_inv_cancel₀ (by positivity)]

lemma two_rpow_neg_le_one (B : ℕ) : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 := by
  rw [two_rpow_neg_eq_inv]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

lemma two_rpow_neg_antitone {a b : ℕ} (h : a ≤ b) :
    (2 : ℝ) ^ (-(b : ℝ)) ≤ (2 : ℝ) ^ (-(a : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
  linarith

lemma dyadic_zero (B : ℕ) : dyadic B 0 = 0 := by
  simp [dyadic]

lemma dyadic_one (B : ℕ) : dyadic B (fpOne B) = 1 := by
  dsimp only [dyadic, fpOne]
  push_cast
  exact two_rpow_neg_mul_two_pow B

lemma dyadic_add (B : ℕ) (a b : ℤ) : dyadic B (a + b) = dyadic B a + dyadic B b := by
  dsimp only [dyadic]; push_cast; ring

lemma dyadic_sub (B : ℕ) (a b : ℤ) : dyadic B (a - b) = dyadic B a - dyadic B b := by
  dsimp only [dyadic]; push_cast; ring

lemma dyadic_neg (B : ℕ) (a : ℤ) : dyadic B (-a) = -dyadic B a := by
  dsimp only [dyadic]; push_cast; ring

lemma dyadic_double (B : ℕ) (a : ℤ) : dyadic B (2 * a) = 2 * dyadic B a := by
  dsimp only [dyadic]; push_cast; ring

lemma dyadic_nonneg_iff (B : ℕ) (a : ℤ) : 0 ≤ dyadic B a ↔ 0 ≤ a := by
  dsimp only [dyadic]
  constructor
  · intro h
    have hpos := two_rpow_neg_pos B
    have ha : (0 : ℝ) ≤ (a : ℝ) := by nlinarith only [h, hpos]
    exact_mod_cast ha
  · intro h
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
    exact mul_nonneg ha (two_rpow_neg_pos B).le

lemma dyadic_le_iff (B : ℕ) (a b : ℤ) : dyadic B a ≤ dyadic B b ↔ a ≤ b := by
  dsimp only [dyadic]
  rw [mul_le_mul_iff_left₀ (two_rpow_neg_pos B)]
  exact_mod_cast Iff.rfl

private lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le _ _).trans (by linarith only [abs_add_le a b])

private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| :=
  (abs_add_le _ _).trans (by linarith only [abs_add3_le a b c])

lemma dyadic_half_err (B : ℕ) (a : ℤ) :
    |dyadic B (a / 2) - dyadic B a / 2| ≤ (2 : ℝ) ^ (-(B : ℝ)) := by
  have hmod := Int.mul_ediv_add_emod a 2
  have h0 : (0 : ℤ) ≤ a % 2 := Int.emod_nonneg a (by norm_num)
  have hlt : a % 2 < 2 := Int.emod_lt_of_pos a (by norm_num)
  have hrem : |((a % 2 : ℤ) : ℝ)| ≤ 2 := by
    have hr0 : (0 : ℝ) ≤ ((a % 2 : ℤ) : ℝ) := by exact_mod_cast h0
    have hr2 : ((a % 2 : ℤ) : ℝ) < 2 := by exact_mod_cast hlt
    rw [abs_of_nonneg hr0]; linarith
  have hdiff : dyadic B (a / 2) - dyadic B a / 2 = -(((a % 2 : ℤ) : ℝ) / 2) * (2 : ℝ) ^ (-(B : ℝ)) := by
    have hcast : (2 : ℝ) * ((a / 2 : ℤ) : ℝ) + ((a % 2 : ℤ) : ℝ) = (a : ℝ) := by
      exact_mod_cast hmod
    dsimp only [dyadic]
    linear_combination ((2 : ℝ) ^ (-(B : ℝ)) / 2) * hcast
  rw [hdiff, abs_mul, abs_neg, abs_div, abs_of_pos (two_rpow_neg_pos B),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : |((a % 2 : ℤ) : ℝ)| / 2 ≤ 1 := by linarith
  nlinarith only [h1, two_rpow_neg_pos B]

lemma dyadic_mul_err (B : ℕ) (a b : ℤ) :
    |dyadic B ((a * b) / (2 : ℤ) ^ B) - dyadic B a * dyadic B b| ≤ (2 : ℝ) ^ (-(B : ℝ)) := by
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ B := by positivity
  have hmod := Int.mul_ediv_add_emod (a * b) ((2 : ℤ) ^ B)
  have h0 : (0 : ℤ) ≤ (a * b) % (2 : ℤ) ^ B := Int.emod_nonneg _ h2pos.ne'
  have hlt : (a * b) % (2 : ℤ) ^ B < (2 : ℤ) ^ B := Int.emod_lt_of_pos _ h2pos
  have hcast : ((2 : ℝ) ^ B) * (((a * b) / (2 : ℤ) ^ B : ℤ) : ℝ) +
      (((a * b) % (2 : ℤ) ^ B : ℤ) : ℝ) = (a : ℝ) * (b : ℝ) := by
    exact_mod_cast hmod
  have hdiff : dyadic B ((a * b) / (2 : ℤ) ^ B) - dyadic B a * dyadic B b =
      -(((a * b) % (2 : ℤ) ^ B : ℤ) : ℝ) * ((2 : ℝ) ^ (-(B : ℝ))) ^ 2 := by
    dsimp only [dyadic]
    have hinv := two_rpow_neg_mul_two_pow B
    linear_combination ((2 : ℝ) ^ (-(B : ℝ))) ^ 2 * hcast -
      (((a * b) / (2 : ℤ) ^ B : ℤ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) * hinv
  have hr0 : (0 : ℝ) ≤ (((a * b) % (2 : ℤ) ^ B : ℤ) : ℝ) := by exact_mod_cast h0
  have hrlt : (((a * b) % (2 : ℤ) ^ B : ℤ) : ℝ) ≤ (2 : ℝ) ^ B := by
    have : (((a * b) % (2 : ℤ) ^ B : ℤ) : ℝ) < (2 : ℝ) ^ B := by exact_mod_cast hlt
    linarith
  rw [hdiff, abs_mul, abs_neg, abs_of_nonneg hr0, abs_of_nonneg (sq_nonneg _)]
  calc (((a * b) % (2 : ℤ) ^ B : ℤ) : ℝ) * ((2 : ℝ) ^ (-(B : ℝ))) ^ 2
      ≤ ((2 : ℝ) ^ B) * ((2 : ℝ) ^ (-(B : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_right hrlt (sq_nonneg _)
    _ = ((2 : ℝ) ^ B * (2 : ℝ) ^ (-(B : ℝ))) * (2 : ℝ) ^ (-(B : ℝ)) := by ring
    _ = (2 : ℝ) ^ (-(B : ℝ)) := by rw [two_rpow_neg_mul_two_pow, one_mul]

lemma dyadic_div_err (B : ℕ) (a b : ℤ) (hb : b ≠ 0) :
    |dyadic B ((a * (2 : ℤ) ^ B) / b) - dyadic B a / dyadic B b| ≤ (2 : ℝ) ^ (-(B : ℝ)) := by
  have hmod := Int.mul_ediv_add_emod (a * (2 : ℤ) ^ B) b
  have h0 : (0 : ℤ) ≤ (a * (2 : ℤ) ^ B) % b := Int.emod_nonneg _ hb
  have hlt_nat : (a * (2 : ℤ) ^ B) % b < (b.natAbs : ℤ) := Int.emod_lt _ hb
  have hna : (b.natAbs : ℤ) = |b| := by
    rcases le_total 0 b with hb0 | hb0
    · rw [abs_of_nonneg hb0]; omega
    · rw [abs_of_nonpos hb0]; omega
  have hlt : (a * (2 : ℤ) ^ B) % b < |b| := hna ▸ hlt_nat
  have hbr : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hcast : (b : ℝ) * (((a * (2 : ℤ) ^ B) / b : ℤ) : ℝ) +
      (((a * (2 : ℤ) ^ B) % b : ℤ) : ℝ) = (a : ℝ) * (2 : ℝ) ^ B := by
    exact_mod_cast hmod
  have hratio : dyadic B a / dyadic B b = (a : ℝ) / (b : ℝ) := by
    dsimp only [dyadic]
    exact mul_div_mul_right _ _ (two_rpow_neg_pos B).ne'
  have hdiff : dyadic B ((a * (2 : ℤ) ^ B) / b) - dyadic B a / dyadic B b =
      -((((a * (2 : ℤ) ^ B) % b : ℤ) : ℝ) / (b : ℝ)) * (2 : ℝ) ^ (-(B : ℝ)) := by
    rw [hratio]
    dsimp only [dyadic]
    have hinv := two_rpow_neg_mul_two_pow B
    field_simp [hbr]
    linear_combination (2 : ℝ) ^ (-(B : ℝ)) * hcast + (a : ℝ) * hinv
  have hr0 : (0 : ℝ) ≤ (((a * (2 : ℤ) ^ B) % b : ℤ) : ℝ) := by exact_mod_cast h0
  have hrlt : (((a * (2 : ℤ) ^ B) % b : ℤ) : ℝ) ≤ |(b : ℝ)| := by
    have : (((a * (2 : ℤ) ^ B) % b : ℤ) : ℝ) < |(b : ℝ)| := by exact_mod_cast hlt
    linarith
  rw [hdiff, abs_mul, abs_neg, abs_div, abs_of_nonneg hr0, abs_of_pos (two_rpow_neg_pos B)]
  have hfrac : (((a * (2 : ℤ) ^ B) % b : ℤ) : ℝ) / |(b : ℝ)| ≤ 1 := by
    rw [div_le_one (abs_pos.mpr hbr)]; exact hrlt
  nlinarith only [hfrac, two_rpow_neg_pos B]

lemma dyadic_sqrt_err (B : ℕ) (a : ℤ) (ha : 0 ≤ a) :
    |dyadic B (fpSqrtC B a).val - Real.sqrt (dyadic B a)| ≤ (2 : ℝ) ^ (-(B : ℝ)) := by
  by_cases ha0 : a ≤ 0
  · have haeq : a = 0 := le_antisymm ha0 ha
    subst haeq
    simp [fpSqrtC, dyadic]
  · have ha_pos : 0 < a := lt_of_not_ge ha0
    have hval : (fpSqrtC B a).val = Int.ofNat (Nat.sqrt (a.toNat * 2 ^ B)) := by
      simp [fpSqrtC, ha0]
    rw [hval]
    set m : ℕ := a.toNat * 2 ^ B
    set n : ℕ := Nat.sqrt m
    have hlo : n * n ≤ m := Nat.sqrt_le m
    have hhi : m < (n + 1) * (n + 1) := Nat.lt_succ_sqrt m
    have hm_real : (m : ℝ) = (a : ℝ) * (2 : ℝ) ^ B := by
      dsimp only [m]
      push_cast
      have hto : (a.toNat : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha
      rw [hto]
    have hsqrt_m : Real.sqrt (m : ℝ) = Real.sqrt (dyadic B a) * (2 : ℝ) ^ B := by
      have h1 : (m : ℝ) = dyadic B a * ((2 : ℝ) ^ B) ^ 2 := by
        rw [hm_real]; dsimp only [dyadic]
        have hinv := two_rpow_neg_mul_two_pow B
        calc (a : ℝ) * (2 : ℝ) ^ B = (a : ℝ) * ((2 : ℝ) ^ B * (2 : ℝ) ^ (-(B : ℝ))) * (2 : ℝ) ^ B := by
                rw [hinv, mul_one]
          _ = (a : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) * ((2 : ℝ) ^ B) ^ 2 := by ring
      rw [h1, Real.sqrt_mul ((dyadic_nonneg_iff B a).mpr ha), Real.sqrt_sq (by positivity)]
    have hlo_r : (n : ℝ) ≤ Real.sqrt (m : ℝ) := by
      have hsq : (n : ℝ) ^ 2 ≤ (m : ℝ) := by
        have : ((n * n : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlo
        push_cast at this; linarith [sq (n : ℝ)]
      calc (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg n)).symm
        _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hsq
    have hhi_r : Real.sqrt (m : ℝ) < (n : ℝ) + 1 := by
      have hsq : (m : ℝ) < ((n : ℝ) + 1) ^ 2 := by
        have : (m : ℝ) < (((n + 1) * (n + 1) : ℕ) : ℝ) := by exact_mod_cast hhi
        push_cast at this; linarith
      calc Real.sqrt (m : ℝ) < Real.sqrt (((n : ℝ) + 1) ^ 2) :=
            Real.sqrt_lt_sqrt (Nat.cast_nonneg m) hsq
        _ = (n : ℝ) + 1 := Real.sqrt_sq (by positivity)
    rw [hsqrt_m] at hlo_r hhi_r
    have hinv := two_rpow_neg_mul_two_pow B
    have hpos := two_rpow_neg_pos B
    have hval_r : dyadic B (Int.ofNat n) = (n : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) := by
      dsimp only [dyadic]; rfl
    rw [hval_r]
    have h1 : (n : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) ≤ Real.sqrt (dyadic B a) := by
      calc (n : ℝ) * (2 : ℝ) ^ (-(B : ℝ))
          ≤ (Real.sqrt (dyadic B a) * (2 : ℝ) ^ B) * (2 : ℝ) ^ (-(B : ℝ)) :=
            mul_le_mul_of_nonneg_right hlo_r hpos.le
        _ = Real.sqrt (dyadic B a) * ((2 : ℝ) ^ B * (2 : ℝ) ^ (-(B : ℝ))) := by ring
        _ = Real.sqrt (dyadic B a) := by rw [hinv, mul_one]
    have h2 : Real.sqrt (dyadic B a) < ((n : ℝ) + 1) * (2 : ℝ) ^ (-(B : ℝ)) := by
      calc Real.sqrt (dyadic B a)
          = (Real.sqrt (dyadic B a) * (2 : ℝ) ^ B) * (2 : ℝ) ^ (-(B : ℝ)) := by
            rw [mul_assoc, hinv, mul_one]
        _ < ((n : ℝ) + 1) * (2 : ℝ) ^ (-(B : ℝ)) := mul_lt_mul_of_pos_right hhi_r hpos
    rw [abs_le]
    constructor <;> linarith

lemma dyadic_clampShift_eq {b B : ℕ} (hbB : b ≤ B) (a : ℤ) (hbound : |dyadic b a| ≤ 2) :
    dyadic B (fpClampShiftC b B a).val = dyadic b a := by
  have hab : |a| ≤ 2 * (2 : ℤ) ^ b := by
    have h1 : |(a : ℝ)| * (2 : ℝ) ^ (-(b : ℝ)) ≤ 2 := by
      dsimp only [dyadic] at hbound
      rwa [abs_mul, abs_of_pos (two_rpow_neg_pos b)] at hbound
    have h2 : |(a : ℝ)| ≤ 2 * (2 : ℝ) ^ b := by
      have hinv := two_rpow_neg_mul_two_pow b
      calc |(a : ℝ)| = |(a : ℝ)| * ((2 : ℝ) ^ (-(b : ℝ)) * (2 : ℝ) ^ b) := by
              rw [mul_comm _ ((2 : ℝ) ^ b), hinv, mul_one]
        _ = (|(a : ℝ)| * (2 : ℝ) ^ (-(b : ℝ))) * (2 : ℝ) ^ b := by ring
        _ ≤ 2 * (2 : ℝ) ^ b := mul_le_mul_of_nonneg_right h1 (by positivity)
    exact_mod_cast h2
  have hlo : -(2 * (2 : ℤ) ^ b) ≤ a := (abs_le.mp hab).1
  have hhi : a ≤ 2 * (2 : ℤ) ^ b := (abs_le.mp hab).2
  have hcl : max (-(2 * (2 : ℤ) ^ b)) (min (2 * (2 : ℤ) ^ b) a) = a := by
    rw [min_eq_right hhi, max_eq_right hlo]
  dsimp only [fpClampShiftC, dyadic]
  rw [hcl]
  push_cast
  have hpow : (2 : ℝ) ^ (B - b) * (2 : ℝ) ^ (-(B : ℝ)) = (2 : ℝ) ^ (-(b : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (B - b), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    have hcast : ((B - b : ℕ) : ℝ) = (B : ℝ) - (b : ℝ) := Nat.cast_sub hbB
    linarith
  rw [mul_assoc, hpow]

/-! ### Fixed-Point Complex Operations (`FPC`) -/

/-- Step-counted complex addition (`16 * (B + 16)` steps, exact). -/
def fpcAddC (B : ℕ) (z w : FPC) : SynthComp FPC :=
  (fpAddC B z.1 w.1).bind fun r =>
  (fpAddC B z.2 w.2).bind fun i =>
  SynthComp.pure (r, i)

/-- Step-counted complex subtraction (`16 * (B + 16)` steps, exact). -/
def fpcSubC (B : ℕ) (z w : FPC) : SynthComp FPC :=
  (fpSubC B z.1 w.1).bind fun r =>
  (fpSubC B z.2 w.2).bind fun i =>
  SynthComp.pure (r, i)

/-- Step-counted complex negation (`8 * (B + 16)` steps, exact). -/
def fpcNegC (B : ℕ) (z : FPC) : SynthComp FPC :=
  (fpNegC B z.1).bind fun r =>
  (fpNegC B z.2).bind fun i =>
  SynthComp.pure (r, i)

/-- Step-counted complex conjugate (`4 * (B + 16)` steps, exact). -/
def fpcConjC (B : ℕ) (z : FPC) : SynthComp FPC :=
  (fpNegC B z.2).bind fun i =>
  SynthComp.pure (z.1, i)

/-- Step-counted complex multiplication (`4` muls + `2` adds). -/
def fpcMulC (B : ℕ) (z w : FPC) : SynthComp FPC :=
  (fpMulC B z.1 w.1).bind fun ac =>
  (fpMulC B z.2 w.2).bind fun bd =>
  (fpMulC B z.1 w.2).bind fun ad =>
  (fpMulC B z.2 w.1).bind fun bc =>
  (fpSubC B ac bd).bind fun re =>
  (fpAddC B ad bc).bind fun im =>
  SynthComp.pure (re, im)

/-- Step-counted complex squared modulus `re² + im²`. -/
def fpcNormSqC (B : ℕ) (z : FPC) : SynthComp ℤ :=
  (fpMulC B z.1 z.1).bind fun x2 =>
  (fpMulC B z.2 z.2).bind fun y2 =>
  fpAddC B x2 y2

/-- Step-counted complex division by a fixed-point real `r : ℤ`. -/
def fpcDivRealC (B : ℕ) (z : FPC) (r : ℤ) : SynthComp FPC :=
  (fpDivC B z.1 r).bind fun re =>
  (fpDivC B z.2 r).bind fun im =>
  SynthComp.pure (re, im)

/-- Step-counted multiplication of a complex number by a fixed-point real `r : ℤ`. -/
def fpcMulRealC (B : ℕ) (r : ℤ) (z : FPC) : SynthComp FPC :=
  (fpMulC B r z.1).bind fun re =>
  (fpMulC B r z.2).bind fun im =>
  SynthComp.pure (re, im)

/-- Exact fixed-point complex `0` and `1` at scale `2^B`. -/
def fpcZero : FPC := (0, 0)
def fpcOne (B : ℕ) : FPC := (fpOne B, 0)

lemma complex_norm_le_abs_add (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have hsq : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [sq_abs z.re, sq_abs z.im, abs_nonneg z.re, abs_nonneg z.im]
  nlinarith only [hsq, norm_nonneg z, abs_nonneg z.re, abs_nonneg z.im]

lemma decodeFiniteEntry_zero (B : ℕ) : decodeFiniteEntry B fpcZero = 0 := by
  apply Complex.ext <;> simp [decodeFiniteEntry, fpcZero, dyadic]

lemma decodeFiniteEntry_one (B : ℕ) : decodeFiniteEntry B (fpcOne B) = 1 := by
  apply Complex.ext
  · exact dyadic_one B
  · exact dyadic_zero B

lemma decodeFiniteEntry_add (B : ℕ) (z w : FPC) :
    decodeFiniteEntry B (fpcAddC B z w).val = decodeFiniteEntry B z + decodeFiniteEntry B w := by
  apply Complex.ext <;> simp [fpcAddC, fpAddC, decodeFiniteEntry, dyadic_add]

lemma decodeFiniteEntry_sub (B : ℕ) (z w : FPC) :
    decodeFiniteEntry B (fpcSubC B z w).val = decodeFiniteEntry B z - decodeFiniteEntry B w := by
  apply Complex.ext <;> simp [fpcSubC, fpSubC, decodeFiniteEntry, dyadic_sub]

lemma decodeFiniteEntry_neg (B : ℕ) (z : FPC) :
    decodeFiniteEntry B (fpcNegC B z).val = -decodeFiniteEntry B z := by
  apply Complex.ext <;> simp [fpcNegC, fpNegC, decodeFiniteEntry, dyadic_neg]

lemma decodeFiniteEntry_conj (B : ℕ) (z : FPC) :
    decodeFiniteEntry B (fpcConjC B z).val = star (decodeFiniteEntry B z) := by
  apply Complex.ext <;> simp [fpcConjC, fpNegC, decodeFiniteEntry, dyadic_neg]

lemma decodeFiniteEntry_mul_err (B : ℕ) (z w : FPC) :
    ‖decodeFiniteEntry B (fpcMulC B z w).val -
      decodeFiniteEntry B z * decodeFiniteEntry B w‖ ≤ 4 * (2 : ℝ) ^ (-(B : ℝ)) := by
  set d := decodeFiniteEntry B (fpcMulC B z w).val - decodeFiniteEntry B z * decodeFiniteEntry B w
  have hre : |d.re| ≤ 2 * (2 : ℝ) ^ (-(B : ℝ)) := by
    have h1 := dyadic_mul_err B z.1 w.1
    have h2 := dyadic_mul_err B z.2 w.2
    have hdeq : d.re = (dyadic B ((z.1 * w.1) / (2 : ℤ) ^ B) - dyadic B z.1 * dyadic B w.1) -
        (dyadic B ((z.2 * w.2) / (2 : ℤ) ^ B) - dyadic B z.2 * dyadic B w.2) := by
      simp only [d, fpcMulC, fpMulC, fpSubC, fpAddC, SynthComp.bind_val, SynthComp.pure_val,
        decodeFiniteEntry, Complex.sub_re, Complex.mul_re, dyadic_sub]
      ring
    rw [hdeq]
    exact (abs_sub _ _).trans (by linarith only [h1, h2])
  have him : |d.im| ≤ 2 * (2 : ℝ) ^ (-(B : ℝ)) := by
    have h1 := dyadic_mul_err B z.1 w.2
    have h2 := dyadic_mul_err B z.2 w.1
    have hdeq : d.im = (dyadic B ((z.1 * w.2) / (2 : ℤ) ^ B) - dyadic B z.1 * dyadic B w.2) +
        (dyadic B ((z.2 * w.1) / (2 : ℤ) ^ B) - dyadic B z.2 * dyadic B w.1) := by
      simp only [d, fpcMulC, fpMulC, fpSubC, fpAddC, SynthComp.bind_val, SynthComp.pure_val,
        decodeFiniteEntry, Complex.sub_im, Complex.mul_im, dyadic_add]
      ring
    rw [hdeq]
    exact (abs_add_le _ _).trans (by linarith only [h1, h2])
  exact (complex_norm_le_abs_add d).trans (by linarith only [hre, him])

lemma decodeFiniteEntry_normSq_err (B : ℕ) (z : FPC) :
    |dyadic B (fpcNormSqC B z).val - ‖decodeFiniteEntry B z‖ ^ 2| ≤ 2 * (2 : ℝ) ^ (-(B : ℝ)) := by
  have h1 := dyadic_mul_err B z.1 z.1
  have h2 := dyadic_mul_err B z.2 z.2
  have hnsq : ‖decodeFiniteEntry B z‖ ^ 2 = dyadic B z.1 * dyadic B z.1 + dyadic B z.2 * dyadic B z.2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; rfl
  have hval : dyadic B (fpcNormSqC B z).val =
      dyadic B ((z.1 * z.1) / (2 : ℤ) ^ B) + dyadic B ((z.2 * z.2) / (2 : ℤ) ^ B) := by
    simp only [fpcNormSqC, fpMulC, fpAddC, SynthComp.bind_val, dyadic_add]
  rw [hval, hnsq]
  have hsplit : (dyadic B ((z.1 * z.1) / (2 : ℤ) ^ B) + dyadic B ((z.2 * z.2) / (2 : ℤ) ^ B)) -
      (dyadic B z.1 * dyadic B z.1 + dyadic B z.2 * dyadic B z.2) =
      (dyadic B ((z.1 * z.1) / (2 : ℤ) ^ B) - dyadic B z.1 * dyadic B z.1) +
      (dyadic B ((z.2 * z.2) / (2 : ℤ) ^ B) - dyadic B z.2 * dyadic B z.2) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith only [h1, h2])

lemma decodeFiniteEntry_divReal_err (B : ℕ) (z : FPC) (r : ℤ) (hr : r ≠ 0) :
    ‖decodeFiniteEntry B (fpcDivRealC B z r).val -
      decodeFiniteEntry B z / (dyadic B r : ℂ)‖ ≤ 2 * (2 : ℝ) ^ (-(B : ℝ)) := by
  have h1 := dyadic_div_err B z.1 r hr
  have h2 := dyadic_div_err B z.2 r hr
  set d := decodeFiniteEntry B (fpcDivRealC B z r).val - decodeFiniteEntry B z / (dyadic B r : ℂ)
  have hre : d.re = dyadic B ((z.1 * (2 : ℤ) ^ B) / r) - dyadic B z.1 / dyadic B r := by
    simp [d, fpcDivRealC, fpDivC, hr, decodeFiniteEntry, Complex.div_ofReal_re]
  have him : d.im = dyadic B ((z.2 * (2 : ℤ) ^ B) / r) - dyadic B z.2 / dyadic B r := by
    simp [d, fpcDivRealC, fpDivC, hr, decodeFiniteEntry, Complex.div_ofReal_im]
  exact (complex_norm_le_abs_add d).trans (by rw [hre, him]; linarith only [h1, h2])

lemma decodeFiniteEntry_mulReal_err (B : ℕ) (r : ℤ) (z : FPC) :
    ‖decodeFiniteEntry B (fpcMulRealC B r z).val -
      (dyadic B r : ℂ) * decodeFiniteEntry B z‖ ≤ 2 * (2 : ℝ) ^ (-(B : ℝ)) := by
  have h1 := dyadic_mul_err B r z.1
  have h2 := dyadic_mul_err B r z.2
  set d := decodeFiniteEntry B (fpcMulRealC B r z).val - (dyadic B r : ℂ) * decodeFiniteEntry B z
  have hre : d.re = dyadic B ((r * z.1) / (2 : ℤ) ^ B) - dyadic B r * dyadic B z.1 := by
    simp [d, fpcMulRealC, fpMulC, decodeFiniteEntry]
  have him : d.im = dyadic B ((r * z.2) / (2 : ℤ) ^ B) - dyadic B r * dyadic B z.2 := by
    simp [d, fpcMulRealC, fpMulC, decodeFiniteEntry]
  exact (complex_norm_le_abs_add d).trans (by rw [hre, him]; linarith only [h1, h2])

/-! ### Exact Quaternion Algebra (`FQuat`) & Fixed-Point Quaternion Ops (`FPQ`) -/

/-- Exact real quaternion `(w, x, y, z)` representing `w I - i (x X + y Y + z Z)`. -/
@[ext]
structure FQuat where
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def fqOne : FQuat := ⟨1, 0, 0, 0⟩
def fqAdd (a b : FQuat) : FQuat := ⟨a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z⟩
def fqSub (a b : FQuat) : FQuat := ⟨a.w - b.w, a.x - b.x, a.y - b.y, a.z - b.z⟩
def fqNeg (a : FQuat) : FQuat := ⟨-a.w, -a.x, -a.y, -a.z⟩
def fqConj (a : FQuat) : FQuat := ⟨a.w, -a.x, -a.y, -a.z⟩

def fqMul (a b : FQuat) : FQuat :=
  ⟨a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
   a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
   a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w⟩

def fqComm (a b : FQuat) : FQuat := fqMul (fqMul a b) (fqMul (fqConj a) (fqConj b))
def fqNormSq (a : FQuat) : ℝ := a.w ^ 2 + a.x ^ 2 + a.y ^ 2 + a.z ^ 2
noncomputable def fqNorm (a : FQuat) : ℝ := Real.sqrt (fqNormSq a)
noncomputable def fqDist (a b : FQuat) : ℝ := fqNorm (fqSub a b)

noncomputable def decodeFPQ (B : ℕ) (q : FPQ) : FQuat :=
  ⟨dyadic B q.w, dyadic B q.x, dyadic B q.y, dyadic B q.z⟩

/-- Exact matrix embedding `w I - i (x X + y Y + z Z)` on `Qubit`. -/
noncomputable def fqMat (q : FQuat) : Matrix Qubit Qubit ℂ :=
  !![(q.w : ℂ) - Complex.I * (q.z : ℂ), -(q.y : ℂ) - Complex.I * (q.x : ℂ);
     (q.y : ℂ) - Complex.I * (q.x : ℂ), (q.w : ℂ) + Complex.I * (q.z : ℂ)]

/-- `FQRep w q`: the 1-qubit Clifford+T word `w` implements `fqMat q` up to global phase. -/
def FQRep (w : List (CliffordTGate 1)) (q : FQuat) : Prop :=
  fqNormSq q = 1 ∧ ∃ φ : ℝ, Complex.exp (Complex.I * φ) • eval1QWord w = fqMat q

lemma fqNormSq_nonneg (a : FQuat) : 0 ≤ fqNormSq a := by dsimp only [fqNormSq]; positivity
lemma fqNorm_nonneg (a : FQuat) : 0 ≤ fqNorm a := Real.sqrt_nonneg _
lemma fqDist_nonneg (a b : FQuat) : 0 ≤ fqDist a b := fqNorm_nonneg _
lemma fqNorm_sq (a : FQuat) : fqNorm a ^ 2 = fqNormSq a := Real.sq_sqrt (fqNormSq_nonneg a)

lemma fqNorm_le_sum_abs (a : FQuat) : fqNorm a ≤ |a.w| + |a.x| + |a.y| + |a.z| := by
  have hsq : fqNormSq a ≤ (|a.w| + |a.x| + |a.y| + |a.z|) ^ 2 := by
    dsimp only [fqNormSq]
    nlinarith only [sq_abs a.w, sq_abs a.x, sq_abs a.y, sq_abs a.z,
      abs_nonneg a.w, abs_nonneg a.x, abs_nonneg a.y, abs_nonneg a.z]
  calc fqNorm a = Real.sqrt (fqNormSq a) := rfl
    _ ≤ Real.sqrt ((|a.w| + |a.x| + |a.y| + |a.z|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = |a.w| + |a.x| + |a.y| + |a.z| := Real.sqrt_sq (by positivity)

lemma fqMul_assoc (a b c : FQuat) : fqMul (fqMul a b) c = fqMul a (fqMul b c) := by
  ext <;> dsimp only [fqMul] <;> ring

lemma fqMul_one (a : FQuat) : fqMul a fqOne = a := by
  ext <;> dsimp only [fqMul, fqOne] <;> ring

lemma fqOne_mul (a : FQuat) : fqMul fqOne a = a := by
  ext <;> dsimp only [fqMul, fqOne] <;> ring

lemma fqConj_conj (a : FQuat) : fqConj (fqConj a) = a := by
  ext <;> simp [fqConj]

lemma fqConj_mul_rev (a b : FQuat) : fqConj (fqMul a b) = fqMul (fqConj b) (fqConj a) := by
  ext <;> dsimp only [fqConj, fqMul] <;> ring

lemma fqNormSq_one : fqNormSq fqOne = 1 := by simp [fqNormSq, fqOne]
lemma fqNormSq_conj (a : FQuat) : fqNormSq (fqConj a) = fqNormSq a := by dsimp only [fqNormSq, fqConj]; ring
lemma fqNormSq_neg (a : FQuat) : fqNormSq (fqNeg a) = fqNormSq a := by dsimp only [fqNormSq, fqNeg]; ring
lemma fqNormSq_mul (a b : FQuat) : fqNormSq (fqMul a b) = fqNormSq a * fqNormSq b := by
  dsimp only [fqNormSq, fqMul]; ring

lemma fqNorm_mul (a b : FQuat) : fqNorm (fqMul a b) = fqNorm a * fqNorm b := by
  dsimp only [fqNorm]; rw [fqNormSq_mul, Real.sqrt_mul (fqNormSq_nonneg a)]

lemma fqNorm_conj (a : FQuat) : fqNorm (fqConj a) = fqNorm a := by
  dsimp only [fqNorm]; rw [fqNormSq_conj]

lemma fqNorm_of_sq_one {a : FQuat} (ha : fqNormSq a = 1) : fqNorm a = 1 := by
  dsimp only [fqNorm]; rw [ha, Real.sqrt_one]

lemma fqMul_conj {a : FQuat} (ha : fqNormSq a = 1) : fqMul a (fqConj a) = fqOne := by
  dsimp only [fqNormSq] at ha
  ext <;> dsimp only [fqMul, fqConj, fqOne] <;> linarith

lemma fqConj_mul {a : FQuat} (ha : fqNormSq a = 1) : fqMul (fqConj a) a = fqOne := by
  dsimp only [fqNormSq] at ha
  ext <;> dsimp only [fqMul, fqConj, fqOne] <;> linarith

lemma fqSub_mul (a b c : FQuat) : fqMul (fqSub a b) c = fqSub (fqMul a c) (fqMul b c) := by
  ext <;> dsimp only [fqMul, fqSub] <;> ring

lemma fqMul_sub (a b c : FQuat) : fqMul a (fqSub b c) = fqSub (fqMul a b) (fqMul a c) := by
  ext <;> dsimp only [fqMul, fqSub] <;> ring

lemma fqAdd_mul (a b c : FQuat) : fqMul (fqAdd a b) c = fqAdd (fqMul a c) (fqMul b c) := by
  ext <;> dsimp only [fqMul, fqAdd] <;> ring

lemma fqMul_add (a b c : FQuat) : fqMul a (fqAdd b c) = fqAdd (fqMul a b) (fqMul a c) := by
  ext <;> dsimp only [fqMul, fqAdd] <;> ring

lemma fqConj_sub (a b : FQuat) : fqConj (fqSub a b) = fqSub (fqConj a) (fqConj b) := by
  ext <;> dsimp only [fqConj, fqSub] <;> ring

lemma fqNorm_add_le (a b : FQuat) : fqNorm (fqAdd a b) ≤ fqNorm a + fqNorm b := by
  have hcs : (a.w * b.w + a.x * b.x + a.y * b.y + a.z * b.z) ^ 2 ≤ fqNormSq a * fqNormSq b := by
    dsimp only [fqNormSq]
    nlinarith only [sq_nonneg (a.w * b.x - a.x * b.w), sq_nonneg (a.w * b.y - a.y * b.w),
      sq_nonneg (a.w * b.z - a.z * b.w), sq_nonneg (a.x * b.y - a.y * b.x),
      sq_nonneg (a.x * b.z - a.z * b.x), sq_nonneg (a.y * b.z - a.z * b.y)]
  have hdot : a.w * b.w + a.x * b.x + a.y * b.y + a.z * b.z ≤ fqNorm a * fqNorm b := by
    have hnn : 0 ≤ fqNorm a * fqNorm b := mul_nonneg (fqNorm_nonneg a) (fqNorm_nonneg b)
    have hsq : (fqNorm a * fqNorm b) ^ 2 = fqNormSq a * fqNormSq b := by
      rw [mul_pow, fqNorm_sq, fqNorm_sq]
    nlinarith only [hcs, hsq, hnn]
  have hsq_le : fqNormSq (fqAdd a b) ≤ (fqNorm a + fqNorm b) ^ 2 := by
    have ha := fqNorm_sq a
    have hb := fqNorm_sq b
    dsimp only [fqNormSq, fqAdd] at ha hb ⊢
    nlinarith only [hdot, ha, hb]
  calc fqNorm (fqAdd a b) = Real.sqrt (fqNormSq (fqAdd a b)) := rfl
    _ ≤ Real.sqrt ((fqNorm a + fqNorm b) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = fqNorm a + fqNorm b := Real.sqrt_sq (add_nonneg (fqNorm_nonneg a) (fqNorm_nonneg b))

lemma fqNorm_sub_le (a b : FQuat) : fqNorm (fqSub a b) ≤ fqNorm a + fqNorm b := by
  have h := fqNorm_add_le a (fqNeg b)
  have h1 : fqAdd a (fqNeg b) = fqSub a b := by ext <;> dsimp only [fqAdd, fqNeg, fqSub] <;> ring
  have h2 : fqNorm (fqNeg b) = fqNorm b := by dsimp only [fqNorm]; rw [fqNormSq_neg]
  rw [h1, h2] at h; exact h

lemma fqDist_comm (a b : FQuat) : fqDist a b = fqDist b a := by
  dsimp only [fqDist, fqNorm, fqNormSq, fqSub]; congr 1; ring

lemma fqDist_triangle (a b c : FQuat) : fqDist a c ≤ fqDist a b + fqDist b c := by
  have h : fqSub a c = fqAdd (fqSub a b) (fqSub b c) := by ext <;> dsimp only [fqSub, fqAdd] <;> ring
  dsimp only [fqDist]; rw [h]; exact fqNorm_add_le _ _

lemma fqDist_conj (a b : FQuat) : fqDist (fqConj a) (fqConj b) = fqDist a b := by
  dsimp only [fqDist]; rw [← fqConj_sub, fqNorm_conj]

lemma fqDist_mul_left {u : FQuat} (hu : fqNormSq u = 1) (a b : FQuat) :
    fqDist (fqMul u a) (fqMul u b) = fqDist a b := by
  dsimp only [fqDist]; rw [← fqMul_sub, fqNorm_mul, fqNorm_of_sq_one hu, one_mul]

lemma fqDist_mul_right {u : FQuat} (hu : fqNormSq u = 1) (a b : FQuat) :
    fqDist (fqMul a u) (fqMul b u) = fqDist a b := by
  dsimp only [fqDist]; rw [← fqSub_mul, fqNorm_mul, fqNorm_of_sq_one hu, mul_one]

lemma fqDist_mul_le_general (a a' b b' : FQuat) :
    fqDist (fqMul a' b') (fqMul a b) ≤ fqNorm a' * fqDist b' b + fqNorm b * fqDist a' a := by
  calc fqDist (fqMul a' b') (fqMul a b)
      ≤ fqDist (fqMul a' b') (fqMul a' b) + fqDist (fqMul a' b) (fqMul a b) := fqDist_triangle _ _ _
    _ = fqNorm a' * fqDist b' b + fqNorm b * fqDist a' a := by
          dsimp only [fqDist]
          rw [← fqMul_sub, ← fqSub_mul, fqNorm_mul, fqNorm_mul]
          ring

lemma fqDist_one_sq {q : FQuat} (hq : fqNormSq q = 1) :
    fqDist q fqOne ^ 2 = 2 * (1 - q.w) := by
  rw [fqDist, fqNorm_sq]
  dsimp only [fqNormSq, fqSub, fqOne] at hq ⊢
  linarith

lemma fqNorm_sub_abs_le (a b : FQuat) : |fqNorm a - fqNorm b| ≤ fqDist a b := by
  have h1 : fqNorm a ≤ fqNorm b + fqDist a b := by
    have heq : a = fqAdd b (fqSub a b) := by ext <;> dsimp only [fqAdd, fqSub] <;> ring
    conv_lhs => rw [heq]
    exact fqNorm_add_le b (fqSub a b)
  have h2 : fqNorm b ≤ fqNorm a + fqDist a b := by
    have heq : b = fqAdd a (fqSub b a) := by ext <;> dsimp only [fqAdd, fqSub] <;> ring
    conv_lhs => rw [heq]
    rw [fqDist_comm]
    exact fqNorm_add_le a (fqSub b a)
  rw [abs_le]; constructor <;> linarith

lemma fqMat_one : fqMat fqOne = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fqMat, fqOne]

lemma fqMat_neg (a : FQuat) : fqMat (fqNeg a) = -fqMat a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fqMat, fqNeg] <;> ring

lemma fqMat_sub (a b : FQuat) : fqMat (fqSub a b) = fqMat a - fqMat b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fqMat, fqSub] <;> ring

lemma fqMat_mul (a b : FQuat) : fqMat (fqMul a b) = fqMat a * fqMat b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fqMat, fqMul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

lemma fqMat_conj (a : FQuat) : fqMat (fqConj a) = (fqMat a)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fqMat, fqConj, Matrix.conjTranspose_apply]

lemma fqMat_conjTranspose_mul_self (a : FQuat) :
    (fqMat a)ᴴ * fqMat a = (fqNormSq a : ℂ) • (1 : Matrix Qubit Qubit ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fqMat, fqNormSq, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

lemma fqMat_mem_unitary {a : FQuat} (ha : fqNormSq a = 1) :
    fqMat a ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, fqMat_conjTranspose_mul_self, ha]
  simp

private lemma l2_opNorm_one_qubit' : ‖(1 : Matrix Qubit Qubit ℂ)‖ = 1 := by
  have h1 : (1 : Matrix Qubit Qubit ℂ) = Matrix.diagonal (fun _ : Qubit => (1 : ℂ)) :=
    Matrix.diagonal_one.symm
  rw [h1, Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hne : (Finset.univ : Finset Qubit).Nonempty := Finset.univ_nonempty
  simp [Finset.sup_const hne]

lemma l2_opNorm_fqMat (a : FQuat) : ‖fqMat a‖ = fqNorm a := by
  have hsq : ‖fqMat a‖ * ‖fqMat a‖ = fqNormSq a := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self (fqMat a), fqMat_conjTranspose_mul_self,
      norm_smul, l2_opNorm_one_qubit', mul_one, Complex.norm_real,
      Real.norm_of_nonneg (fqNormSq_nonneg a)]
  have hnn : 0 ≤ ‖fqMat a‖ := norm_nonneg _
  dsimp only [fqNorm]
  rw [← Real.sqrt_sq hnn, sq, hsq]

lemma l2_opNorm_fqMat_sub (a b : FQuat) : ‖fqMat a - fqMat b‖ = fqDist a b := by
  rw [← fqMat_sub, l2_opNorm_fqMat]; rfl

/-! ### Fixed-Point Quaternion Operations (`FPQ`) -/

def fpQOne (B : ℕ) : FPQ := ⟨fpOne B, 0, 0, 0⟩

def fpqNegC (B : ℕ) (a : FPQ) : SynthComp FPQ :=
  (fpNegC B a.w).bind fun w =>
  (fpNegC B a.x).bind fun x =>
  (fpNegC B a.y).bind fun y =>
  (fpNegC B a.z).bind fun z =>
  SynthComp.pure ⟨w, x, y, z⟩

def fpqConjC (B : ℕ) (a : FPQ) : SynthComp FPQ :=
  (fpNegC B a.x).bind fun x =>
  (fpNegC B a.y).bind fun y =>
  (fpNegC B a.z).bind fun z =>
  SynthComp.pure ⟨a.w, x, y, z⟩

def fpqSubC (B : ℕ) (a b : FPQ) : SynthComp FPQ :=
  (fpSubC B a.w b.w).bind fun w =>
  (fpSubC B a.x b.x).bind fun x =>
  (fpSubC B a.y b.y).bind fun y =>
  (fpSubC B a.z b.z).bind fun z =>
  SynthComp.pure ⟨w, x, y, z⟩

def fpqNormSqC (B : ℕ) (a : FPQ) : SynthComp ℤ :=
  (fpMulC B a.w a.w).bind fun w2 =>
  (fpMulC B a.x a.x).bind fun x2 =>
  (fpMulC B a.y a.y).bind fun y2 =>
  (fpMulC B a.z a.z).bind fun z2 =>
  (fpAddC B w2 x2).bind fun s1 =>
  (fpAddC B y2 z2).bind fun s2 =>
  fpAddC B s1 s2

def fpqDistSqC (B : ℕ) (a b : FPQ) : SynthComp ℤ :=
  (fpqSubC B a b).bind fun d => fpqNormSqC B d

def fpqMulC (B : ℕ) (a b : FPQ) : SynthComp FPQ :=
  (fpMulC B a.w b.w).bind fun ww =>
  (fpMulC B a.x b.x).bind fun xx =>
  (fpMulC B a.y b.y).bind fun yy =>
  (fpMulC B a.z b.z).bind fun zz =>
  (fpSubC B ww xx).bind fun w1 =>
  (fpSubC B w1 yy).bind fun w2 =>
  (fpSubC B w2 zz).bind fun w =>
  (fpMulC B a.w b.x).bind fun wx =>
  (fpMulC B a.x b.w).bind fun xw =>
  (fpMulC B a.y b.z).bind fun yz =>
  (fpMulC B a.z b.y).bind fun zy =>
  (fpAddC B wx xw).bind fun x1 =>
  (fpAddC B x1 yz).bind fun x2 =>
  (fpSubC B x2 zy).bind fun x =>
  (fpMulC B a.w b.y).bind fun wy =>
  (fpMulC B a.x b.z).bind fun xz =>
  (fpMulC B a.y b.w).bind fun yw =>
  (fpMulC B a.z b.x).bind fun zx =>
  (fpSubC B wy xz).bind fun y1 =>
  (fpAddC B y1 yw).bind fun y2 =>
  (fpAddC B y2 zx).bind fun y =>
  (fpMulC B a.w b.z).bind fun wz =>
  (fpMulC B a.x b.y).bind fun xy =>
  (fpMulC B a.y b.x).bind fun yx =>
  (fpMulC B a.z b.w).bind fun zw =>
  (fpAddC B wz xy).bind fun z1 =>
  (fpSubC B z1 yx).bind fun z2 =>
  (fpAddC B z2 zw).bind fun z =>
  SynthComp.pure ⟨w, x, y, z⟩

def fpqCommC (B : ℕ) (a b : FPQ) : SynthComp FPQ :=
  (fpqMulC B a b).bind fun ab =>
  (fpqConjC B a).bind fun ac =>
  (fpqConjC B b).bind fun bc =>
  (fpqMulC B ac bc).bind fun ab_inv =>
  fpqMulC B ab ab_inv

lemma decodeFPQ_one (B : ℕ) : decodeFPQ B (fpQOne B) = fqOne := by
  ext <;> simp [decodeFPQ, fpQOne, fqOne, dyadic_one, dyadic_zero]

lemma decodeFPQ_neg (B : ℕ) (a : FPQ) : decodeFPQ B (fpqNegC B a).val = fqNeg (decodeFPQ B a) := by
  ext <;> simp [decodeFPQ, fpqNegC, fpNegC, fqNeg, dyadic_neg]

lemma decodeFPQ_conj (B : ℕ) (a : FPQ) : decodeFPQ B (fpqConjC B a).val = fqConj (decodeFPQ B a) := by
  ext <;> simp [decodeFPQ, fpqConjC, fpNegC, fqConj, dyadic_neg]

lemma decodeFPQ_sub (B : ℕ) (a b : FPQ) :
    decodeFPQ B (fpqSubC B a b).val = fqSub (decodeFPQ B a) (decodeFPQ B b) := by
  ext <;> simp [decodeFPQ, fpqSubC, fpSubC, fqSub, dyadic_sub]

lemma decodeFPQ_normSq_err (B : ℕ) (a : FPQ) :
    |dyadic B (fpqNormSqC B a).val - fqNormSq (decodeFPQ B a)| ≤ 4 * (2 : ℝ) ^ (-(B : ℝ)) := by
  have hw := dyadic_mul_err B a.w a.w
  have hx := dyadic_mul_err B a.x a.x
  have hy := dyadic_mul_err B a.y a.y
  have hz := dyadic_mul_err B a.z a.z
  have hval : dyadic B (fpqNormSqC B a).val - fqNormSq (decodeFPQ B a) =
      (dyadic B ((a.w * a.w) / (2 : ℤ) ^ B) - dyadic B a.w * dyadic B a.w) +
      (dyadic B ((a.x * a.x) / (2 : ℤ) ^ B) - dyadic B a.x * dyadic B a.x) +
      (dyadic B ((a.y * a.y) / (2 : ℤ) ^ B) - dyadic B a.y * dyadic B a.y) +
      (dyadic B ((a.z * a.z) / (2 : ℤ) ^ B) - dyadic B a.z * dyadic B a.z) := by
    simp only [fpqNormSqC, fpMulC, fpAddC, SynthComp.bind_val, fqNormSq, decodeFPQ, dyadic_add]
    ring
  rw [hval]
  exact (abs_add4_le _ _ _ _).trans (by linarith only [hw, hx, hy, hz])

lemma decodeFPQ_distSq_err (B : ℕ) (a b : FPQ) :
    |dyadic B (fpqDistSqC B a b).val - fqDist (decodeFPQ B a) (decodeFPQ B b) ^ 2| ≤
      4 * (2 : ℝ) ^ (-(B : ℝ)) := by
  have h := decodeFPQ_normSq_err B (fpqSubC B a b).val
  rw [decodeFPQ_sub] at h
  simpa only [fpqDistSqC, SynthComp.bind_val, fqDist, fqNorm_sq] using h

lemma decodeFPQ_mul_err (B : ℕ) (a b : FPQ) :
    fqDist (decodeFPQ B (fpqMulC B a b).val) (fqMul (decodeFPQ B a) (decodeFPQ B b)) ≤
      16 * (2 : ℝ) ^ (-(B : ℝ)) := by
  set d := fqSub (decodeFPQ B (fpqMulC B a b).val) (fqMul (decodeFPQ B a) (decodeFPQ B b))
  have hcomp4 : ∀ (u₁ u₂ u₃ u₄ : ℝ), |u₁| ≤ (2 : ℝ) ^ (-(B : ℝ)) → |u₂| ≤ (2 : ℝ) ^ (-(B : ℝ)) →
      |u₃| ≤ (2 : ℝ) ^ (-(B : ℝ)) → |u₄| ≤ (2 : ℝ) ^ (-(B : ℝ)) →
      ∀ s₁ s₂ s₃ s₄ : ℝ, |s₁| = 1 → |s₂| = 1 → |s₃| = 1 → |s₄| = 1 →
      |s₁ * u₁ + s₂ * u₂ + s₃ * u₃ + s₄ * u₄| ≤ 4 * (2 : ℝ) ^ (-(B : ℝ)) := by
    intro u₁ u₂ u₃ u₄ h1 h2 h3 h4 s₁ s₂ s₃ s₄ hs1 hs2 hs3 hs4
    refine (abs_add4_le _ _ _ _).trans ?_
    simp only [abs_mul, hs1, hs2, hs3, hs4, one_mul]
    linarith only [h1, h2, h3, h4]
  have hw : |d.w| ≤ 4 * (2 : ℝ) ^ (-(B : ℝ)) := by
    have hdeq : d.w =
        1 * (dyadic B ((a.w * b.w) / (2 : ℤ) ^ B) - dyadic B a.w * dyadic B b.w) +
        (-1) * (dyadic B ((a.x * b.x) / (2 : ℤ) ^ B) - dyadic B a.x * dyadic B b.x) +
        (-1) * (dyadic B ((a.y * b.y) / (2 : ℤ) ^ B) - dyadic B a.y * dyadic B b.y) +
        (-1) * (dyadic B ((a.z * b.z) / (2 : ℤ) ^ B) - dyadic B a.z * dyadic B b.z) := by
      simp only [d, fqSub, fqMul, decodeFPQ, fpqMulC, fpMulC, fpAddC, fpSubC, SynthComp.bind_val,
        SynthComp.pure_val, dyadic_add, dyadic_sub]; ring
    rw [hdeq]
    exact hcomp4 _ _ _ _ (dyadic_mul_err B a.w b.w) (dyadic_mul_err B a.x b.x)
      (dyadic_mul_err B a.y b.y) (dyadic_mul_err B a.z b.z) 1 (-1) (-1) (-1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx : |d.x| ≤ 4 * (2 : ℝ) ^ (-(B : ℝ)) := by
    have hdeq : d.x =
        1 * (dyadic B ((a.w * b.x) / (2 : ℤ) ^ B) - dyadic B a.w * dyadic B b.x) +
        1 * (dyadic B ((a.x * b.w) / (2 : ℤ) ^ B) - dyadic B a.x * dyadic B b.w) +
        1 * (dyadic B ((a.y * b.z) / (2 : ℤ) ^ B) - dyadic B a.y * dyadic B b.z) +
        (-1) * (dyadic B ((a.z * b.y) / (2 : ℤ) ^ B) - dyadic B a.z * dyadic B b.y) := by
      simp only [d, fqSub, fqMul, decodeFPQ, fpqMulC, fpMulC, fpAddC, fpSubC, SynthComp.bind_val,
        SynthComp.pure_val, dyadic_add, dyadic_sub]; ring
    rw [hdeq]
    exact hcomp4 _ _ _ _ (dyadic_mul_err B a.w b.x) (dyadic_mul_err B a.x b.w)
      (dyadic_mul_err B a.y b.z) (dyadic_mul_err B a.z b.y) 1 1 1 (-1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hy : |d.y| ≤ 4 * (2 : ℝ) ^ (-(B : ℝ)) := by
    have hdeq : d.y =
        1 * (dyadic B ((a.w * b.y) / (2 : ℤ) ^ B) - dyadic B a.w * dyadic B b.y) +
        (-1) * (dyadic B ((a.x * b.z) / (2 : ℤ) ^ B) - dyadic B a.x * dyadic B b.z) +
        1 * (dyadic B ((a.y * b.w) / (2 : ℤ) ^ B) - dyadic B a.y * dyadic B b.w) +
        1 * (dyadic B ((a.z * b.x) / (2 : ℤ) ^ B) - dyadic B a.z * dyadic B b.x) := by
      simp only [d, fqSub, fqMul, decodeFPQ, fpqMulC, fpMulC, fpAddC, fpSubC, SynthComp.bind_val,
        SynthComp.pure_val, dyadic_add, dyadic_sub]; ring
    rw [hdeq]
    exact hcomp4 _ _ _ _ (dyadic_mul_err B a.w b.y) (dyadic_mul_err B a.x b.z)
      (dyadic_mul_err B a.y b.w) (dyadic_mul_err B a.z b.x) 1 (-1) 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hz : |d.z| ≤ 4 * (2 : ℝ) ^ (-(B : ℝ)) := by
    have hdeq : d.z =
        1 * (dyadic B ((a.w * b.z) / (2 : ℤ) ^ B) - dyadic B a.w * dyadic B b.z) +
        1 * (dyadic B ((a.x * b.y) / (2 : ℤ) ^ B) - dyadic B a.x * dyadic B b.y) +
        (-1) * (dyadic B ((a.y * b.x) / (2 : ℤ) ^ B) - dyadic B a.y * dyadic B b.x) +
        1 * (dyadic B ((a.z * b.w) / (2 : ℤ) ^ B) - dyadic B a.z * dyadic B b.w) := by
      simp only [d, fqSub, fqMul, decodeFPQ, fpqMulC, fpMulC, fpAddC, fpSubC, SynthComp.bind_val,
        SynthComp.pure_val, dyadic_add, dyadic_sub]; ring
    rw [hdeq]
    exact hcomp4 _ _ _ _ (dyadic_mul_err B a.w b.z) (dyadic_mul_err B a.x b.y)
      (dyadic_mul_err B a.y b.x) (dyadic_mul_err B a.z b.w) 1 1 (-1) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (fqNorm_le_sum_abs d).trans (by linarith only [hw, hx, hy, hz])

lemma fpqMulC_steps (B : ℕ) (a b : FPQ) :
    (fpqMulC B a b).steps ≤ 608 * (B + 16) ^ 2 := by
  simp only [fpqMulC, fpMulC, fpAddC, fpSubC, SynthComp.bind_steps, SynthComp.pure_steps]
  nlinarith only

private lemma fpqConjC_steps (B : ℕ) (a : FPQ) :
    (fpqConjC B a).steps = 12 * (B + 16) := by
  simp only [fpqConjC, fpNegC, SynthComp.bind_steps, SynthComp.pure_steps]
  ring

private lemma fpqCommC_val (B : ℕ) (a b : FPQ) :
    (fpqCommC B a b).val =
      (fpqMulC B (fpqMulC B a b).val
        (fpqMulC B (fpqConjC B a).val (fpqConjC B b).val).val).val := by
  unfold fpqCommC
  simp only [SynthComp.bind_val]

lemma fpqCommC_steps (B : ℕ) (a b : FPQ) :
    (fpqCommC B a b).steps ≤ 1900 * (B + 16) ^ 2 := by
  unfold fpqCommC
  simp only [SynthComp.bind_steps]
  have h1 := fpqMulC_steps B a b
  have h2 := fpqMulC_steps B (fpqConjC B a).val (fpqConjC B b).val
  have h3 := fpqMulC_steps B (fpqMulC B a b).val (fpqMulC B (fpqConjC B a).val (fpqConjC B b).val).val
  have hc1 := fpqConjC_steps B a
  have hc2 := fpqConjC_steps B b
  nlinarith only [h1, h2, h3, hc1, hc2]

/-! ### Elementary Algebraic Lipschitz Lemmas -/

lemma abs_sqrt_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| / Real.sqrt a := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  have hsum_pos : 0 < Real.sqrt a + Real.sqrt b := by linarith only [hsa, hsb]
  have hprod : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
    have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have h2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
    linear_combination h1 - h2
  have habs : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul, hprod]
  rw [le_div_iff₀ hsa]
  calc |Real.sqrt a - Real.sqrt b| * Real.sqrt a
      ≤ |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) :=
        mul_le_mul_of_nonneg_left (by linarith only [hsb]) (abs_nonneg _)
    _ = |a - b| := habs

lemma abs_div_sub_div_le {x y r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    |x / r - y / s| ≤ |x - y| / r + |y| * |r - s| / (r * s) := by
  have heq : x / r - y / s = (x - y) / r + y * (s - r) / (r * s) := by
    field_simp [hr.ne', hs.ne']; ring
  rw [heq]
  calc |(x - y) / r + y * (s - r) / (r * s)|
      ≤ |(x - y) / r| + |y * (s - r) / (r * s)| := abs_add_le _ _
    _ = |x - y| / r + |y| * |r - s| / (r * s) := by
        rw [abs_div, abs_div, abs_mul, abs_of_pos hr, abs_of_pos (mul_pos hr hs), abs_sub_comm s r]

lemma complex_div_real_sub_le {z w : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ‖z / (r : ℂ) - w / (s : ℂ)‖ ≤ ‖z - w‖ / r + ‖w‖ * |r - s| / (r * s) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have heq : z / (r : ℂ) - w / (s : ℂ) =
      (z - w) / (r : ℂ) + w * (((s - r : ℝ) : ℂ)) / ((r * s : ℝ) : ℂ) := by
    push_cast; field_simp [hrC, hsC]; ring
  rw [heq]
  calc ‖(z - w) / (r : ℂ) + w * (((s - r : ℝ) : ℂ)) / ((r * s : ℝ) : ℂ)‖
      ≤ ‖(z - w) / (r : ℂ)‖ + ‖w * (((s - r : ℝ) : ℂ)) / ((r * s : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = ‖z - w‖ / r + ‖w‖ * |r - s| / (r * s) := by
        rw [norm_div, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (mul_pos hr hs).le,
          Real.norm_eq_abs, abs_sub_comm s r]

lemma complex_mul_sub_le (a' a b' b : ℂ) :
    ‖a' * b' - a * b‖ ≤ ‖a'‖ * ‖b' - b‖ + ‖b‖ * ‖a' - a‖ := by
  have heq : a' * b' - a * b = a' * (b' - b) + (a' - a) * b := by ring
  rw [heq]
  calc ‖a' * (b' - b) + (a' - a) * b‖
      ≤ ‖a' * (b' - b)‖ + ‖(a' - a) * b‖ := norm_add_le _ _
    _ = ‖a'‖ * ‖b' - b‖ + ‖b‖ * ‖a' - a‖ := by rw [norm_mul, norm_mul]; ring

end FixedPointCore

/-! ## Section 2: Zero-Trig Fixed-Point `U(2) → SU(2)` Extraction & Word Evaluation -/

section FixedPointU2

/-- Overlapping-branch algebraic fixed-point square root of a unit complex number `z : FPC`.
    Uses ONLY `+, -, *, /, √` with denominator guaranteed `≥ 1/2` on both branches. -/
def fpUnitSqrtC (B : ℕ) (z : FPC) : SynthComp FPC :=
  (fpCmpLeC B 0 z.1).bind fun hge =>
  if hge then
    (fpAddC B (fpOne B) z.1).bind fun s =>
    (fpHalfC B s).bind fun h =>
    (fpSqrtC B h).bind fun r =>
    (fpDoubleC B r).bind fun r2 =>
    (fpDivC B z.2 r2).bind fun im =>
    SynthComp.pure (r, im)
  else
    (fpSubC B (fpOne B) z.1).bind fun s =>
    (fpHalfC B s).bind fun h =>
    (fpSqrtC B h).bind fun r =>
    (fpDoubleC B r).bind fun r2 =>
    (fpDivC B z.2 r2).bind fun re =>
    SynthComp.pure (re, r)

lemma fpUnitSqrtC_steps (B : ℕ) (z : FPC) :
    (fpUnitSqrtC B z).steps ≤ 128 * (B + 16) ^ 2 := by
  unfold fpUnitSqrtC
  simp only [SynthComp.bind_steps, fpCmpLeC]
  split_ifs <;>
    simp only [SynthComp.bind_steps, SynthComp.pure_steps, fpAddC, fpSubC,
      fpHalfC, fpSqrtC, fpDoubleC, fpDivC] <;>
    nlinarith only

/-- Exact accuracy of `fpUnitSqrtC`: for ANY exact unit complex number `u` (`‖u‖ = 1`)
    within `δ ≤ 1/8` of `decodeFiniteEntry B z`, there exists an exact unit square root
    `ζ` (`‖ζ‖ = 1`, `ζ^2 = u`) within `32 * (δ + 2^{-B})` of `(fpUnitSqrtC B z).val`. -/
lemma fpUnitSqrtC_spec {B : ℕ} {z : FPC} {u : ℂ} {δ : ℝ}
    (hu : ‖u‖ = 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hB : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 64)
    (happrox : ‖decodeFiniteEntry B z - u‖ ≤ δ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ ^ 2 = u ∧
      ‖decodeFiniteEntry B (fpUnitSqrtC B z).val - ζ‖ ≤
        32 * (δ + (2 : ℝ) ^ (-(B : ℝ))) := by
  set εB : ℝ := (2 : ℝ) ^ (-(B : ℝ))
  have hB' : εB ≤ 1 / 64 := hB
  have hεB0 : 0 < εB := two_rpow_neg_pos B
  have hre_diff : |dyadic B z.1 - u.re| ≤ δ := by
    have := Complex.abs_re_le_norm (decodeFiniteEntry B z - u)
    simpa [decodeFiniteEntry] using this.trans happrox
  have him_diff : |dyadic B z.2 - u.im| ≤ δ := by
    have := Complex.abs_im_le_norm (decodeFiniteEntry B z - u)
    simpa [decodeFiniteEntry] using this.trans happrox
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h1 := Complex.sq_norm u
    rw [hu, one_pow, Complex.normSq_apply] at h1
    linarith [sq u.re, sq u.im]
  have hu_re_le : |u.re| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith only [hu_sq, sq_nonneg u.im]
  have hu_im_le : |u.im| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith only [hu_sq, sq_nonneg u.re]
  by_cases hge : 0 ≤ z.1
  · have hz1_nn : 0 ≤ dyadic B z.1 := (dyadic_nonneg_iff B z.1).mpr hge
    have hu_re_lo : -(1 / 8 : ℝ) ≤ u.re := by linarith only [hz1_nn, (abs_le.mp hre_diff).2, hδ]
    have h1pu_pos : (3 / 8 : ℝ) ≤ (1 + u.re) / 2 := by linarith only [hu_re_lo]
    set r : ℝ := Real.sqrt ((1 + u.re) / 2)
    have hr_lo : (1 / 2 : ℝ) ≤ r := by
      have : (1 / 2 : ℝ) ^ 2 ≤ (1 + u.re) / 2 := by linarith only [h1pu_pos]
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt ((1 + u.re) / 2) := Real.sqrt_le_sqrt this
    have hr_sq : r ^ 2 = (1 + u.re) / 2 := Real.sq_sqrt (by linarith only [h1pu_pos])
    let ζ : ℂ := ⟨r, u.im / (2 * r)⟩
    have hζ_norm : ‖ζ‖ = 1 := by
      have hsq : ‖ζ‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [ζ]
        have hr0 : r ≠ 0 := by linarith only [hr_lo]
        field_simp [hr0]
        have h2r : 2 * r ^ 2 = 1 + u.re := by linarith only [hr_sq]
        nlinarith only [hu_sq, h2r]
      nlinarith only [hsq, norm_nonneg ζ]
    have hζ_sq : ζ ^ 2 = u := by
      have hr0 : r ≠ 0 := by linarith only [hr_lo]
      apply Complex.ext
      · simp only [sq, Complex.mul_re, ζ]
        field_simp [hr0]
        have h2r : 2 * r ^ 2 = 1 + u.re := by linarith only [hr_sq]
        nlinarith only [hu_sq, h2r]
      · simp only [sq, Complex.mul_im, ζ]
        field_simp [hr0]; ring
    refine ⟨ζ, hζ_norm, hζ_sq, ?_⟩
    set sI : ℤ := fpOne B + z.1
    set hI : ℤ := sI / 2
    set rI : ℤ := (fpSqrtC B hI).val
    have h_hI_nn : 0 ≤ hI := by
      have hsI : 0 ≤ sI := by dsimp only [sI, fpOne]; positivity
      exact Int.ediv_nonneg hsI (by norm_num)
    have h_val : (fpUnitSqrtC B z).val = (rI, (fpDivC B z.2 (2 * rI)).val) := by
      simp [fpUnitSqrtC, fpCmpLeC, fpAddC, fpHalfC, fpDoubleC, hge, sI, hI, rI]
    rw [h_val]
    have hh_err : |dyadic B hI - (1 + u.re) / 2| ≤ δ / 2 + εB := by
      have h1 : |dyadic B (sI / 2) - dyadic B sI / 2| ≤ εB := dyadic_half_err B sI
      have hs_eq : dyadic B sI = 1 + dyadic B z.1 := by
        dsimp only [sI]; rw [dyadic_add, dyadic_one]
      have hsplit : dyadic B hI - (1 + u.re) / 2 =
          (dyadic B (sI / 2) - dyadic B sI / 2) + (dyadic B z.1 - u.re) / 2 := by
        dsimp only [hI]; rw [hs_eq]; ring
      rw [hsplit]
      calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
        _ ≤ εB + |dyadic B z.1 - u.re| / 2 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [h1]
        _ ≤ δ / 2 + εB := by linarith only [hre_diff]
    have hrI_err : |dyadic B rI - r| ≤ δ + 3 * εB := by
      have hsq1 : |dyadic B rI - Real.sqrt (dyadic B hI)| ≤ εB := dyadic_sqrt_err B hI h_hI_nn
      have hlip := abs_sqrt_sub_le (a := (1 + u.re) / 2) (b := dyadic B hI)
        (by linarith only [h1pu_pos]) ((dyadic_nonneg_iff B hI).mpr h_hI_nn)
      have htri : |dyadic B rI - r| ≤ |dyadic B rI - Real.sqrt (dyadic B hI)| +
          |Real.sqrt (dyadic B hI) - r| := by
        have : dyadic B rI - r = (dyadic B rI - Real.sqrt (dyadic B hI)) +
            (Real.sqrt (dyadic B hI) - r) := by ring
        rw [this]; exact abs_add_le _ _
      rw [abs_sub_comm (Real.sqrt (dyadic B hI)) r] at htri
      have hdiv : |((1 + u.re) / 2) - dyadic B hI| / r ≤ 2 * (δ / 2 + εB) := by
        rw [abs_sub_comm]
        calc |dyadic B hI - (1 + u.re) / 2| / r
            ≤ (δ / 2 + εB) / (1 / 2) := div_le_div₀ (by positivity) hh_err (by norm_num) hr_lo
          _ = 2 * (δ / 2 + εB) := by ring
      linarith only [htri, hsq1, hlip, hdiv]
    have hrI_lo : (1 / 4 : ℝ) ≤ dyadic B rI := by
      linarith only [hr_lo, (abs_le.mp hrI_err).1, hδ, hB']
    have hr2_ne : (2 * rI : ℤ) ≠ 0 := by
      intro h0
      have h0d : dyadic B (2 * rI) = 0 := by rw [h0, dyadic_zero]
      rw [dyadic_double] at h0d
      linarith only [hrI_lo, h0d]
    have him_err : |dyadic B (fpDivC B z.2 (2 * rI)).val - u.im / (2 * r)| ≤
        12 * δ + 25 * εB := by
      have hdiv0 : (fpDivC B z.2 (2 * rI)).val = (z.2 * (2 : ℤ) ^ B) / (2 * rI) := by
        simp [fpDivC, hr2_ne]
      rw [hdiv0]
      have hd1 : |dyadic B ((z.2 * (2 : ℤ) ^ B) / (2 * rI)) - dyadic B z.2 / dyadic B (2 * rI)| ≤ εB :=
        dyadic_div_err B z.2 (2 * rI) hr2_ne
      rw [dyadic_double] at hd1
      have hd2 := abs_div_sub_div_le (x := dyadic B z.2) (y := u.im)
        (r := 2 * dyadic B rI) (s := 2 * r) (by linarith only [hrI_lo]) (by linarith only [hr_lo])
      have htri : |dyadic B ((z.2 * (2 : ℤ) ^ B) / (2 * rI)) - u.im / (2 * r)| ≤
          |dyadic B ((z.2 * (2 : ℤ) ^ B) / (2 * rI)) - dyadic B z.2 / (2 * dyadic B rI)| +
          |dyadic B z.2 / (2 * dyadic B rI) - u.im / (2 * r)| := by
        have : dyadic B ((z.2 * (2 : ℤ) ^ B) / (2 * rI)) - u.im / (2 * r) =
            (dyadic B ((z.2 * (2 : ℤ) ^ B) / (2 * rI)) - dyadic B z.2 / (2 * dyadic B rI)) +
            (dyadic B z.2 / (2 * dyadic B rI) - u.im / (2 * r)) := by ring
        rw [this]; exact abs_add_le _ _
      have ht1 : |dyadic B z.2 - u.im| / (2 * dyadic B rI) ≤ 2 * δ := by
        calc |dyadic B z.2 - u.im| / (2 * dyadic B rI)
            ≤ δ / (1 / 2) := div_le_div₀ hδ0 him_diff (by norm_num) (by linarith only [hrI_lo])
          _ = 2 * δ := by ring
      have ht2 : |u.im| * |2 * dyadic B rI - 2 * r| / (2 * dyadic B rI * (2 * r)) ≤
          4 * (δ + 3 * εB) := by
        have hnum : |u.im| * |2 * dyadic B rI - 2 * r| ≤ 2 * (δ + 3 * εB) := by
          have h2r : |2 * dyadic B rI - 2 * r| = 2 * |dyadic B rI - r| := by
            rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [h2r]
          have hprod := mul_le_mul hu_im_le (by linarith only [hrI_err] : 2 * |dyadic B rI - r| ≤ 2 * (δ + 3 * εB))
            (by positivity) (by norm_num)
          linarith only [hprod]
        have hden : (1 / 2 : ℝ) ≤ 2 * dyadic B rI * (2 * r) := by
          nlinarith only [hrI_lo, hr_lo]
        calc |u.im| * |2 * dyadic B rI - 2 * r| / (2 * dyadic B rI * (2 * r))
            ≤ (2 * (δ + 3 * εB)) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hden
          _ = 4 * (δ + 3 * εB) := by ring
      linarith only [htri, hd1, hd2, ht1, ht2, hδ0, hεB0]
    refine (complex_norm_le_abs_add _).trans ?_
    simp only [decodeFiniteEntry, Complex.sub_re, Complex.sub_im, ζ]
    change |dyadic B rI - r| + |dyadic B (fpDivC B z.2 (2 * rI)).val - u.im / (2 * r)| ≤ 32 * (δ + εB)
    linarith only [hrI_err, him_err, hδ0, hεB0]
  · have hz1_lt : dyadic B z.1 < 0 := by
      have : ¬(0 ≤ dyadic B z.1) := fun h => hge ((dyadic_nonneg_iff B z.1).mp h)
      linarith
    have hu_re_hi : u.re ≤ 1 / 8 := by linarith only [hz1_lt, (abs_le.mp hre_diff).1, hδ]
    have h1mu_pos : (3 / 8 : ℝ) ≤ (1 - u.re) / 2 := by linarith only [hu_re_hi]
    set r : ℝ := Real.sqrt ((1 - u.re) / 2)
    have hr_lo : (1 / 2 : ℝ) ≤ r := by
      have : (1 / 2 : ℝ) ^ 2 ≤ (1 - u.re) / 2 := by linarith only [h1mu_pos]
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt ((1 - u.re) / 2) := Real.sqrt_le_sqrt this
    have hr_sq : r ^ 2 = (1 - u.re) / 2 := Real.sq_sqrt (by linarith only [h1mu_pos])
    let ζ : ℂ := ⟨u.im / (2 * r), r⟩
    have hζ_norm : ‖ζ‖ = 1 := by
      have hsq : ‖ζ‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [ζ]
        have hr0 : r ≠ 0 := by linarith only [hr_lo]
        field_simp [hr0]
        have h2r : 2 * r ^ 2 = 1 - u.re := by linarith only [hr_sq]
        nlinarith only [hu_sq, h2r]
      nlinarith only [hsq, norm_nonneg ζ]
    have hζ_sq : ζ ^ 2 = u := by
      have hr0 : r ≠ 0 := by linarith only [hr_lo]
      apply Complex.ext
      · simp only [sq, Complex.mul_re, ζ]
        field_simp [hr0]
        have h2r : 2 * r ^ 2 = 1 - u.re := by linarith only [hr_sq]
        nlinarith only [hu_sq, h2r]
      · simp only [sq, Complex.mul_im, ζ]
        field_simp [hr0]; ring
    refine ⟨ζ, hζ_norm, hζ_sq, ?_⟩
    set sI : ℤ := fpOne B - z.1
    set hI : ℤ := sI / 2
    set rI : ℤ := (fpSqrtC B hI).val
    have h_hI_nn : 0 ≤ hI := by
      have hsI : 0 ≤ sI := by
        dsimp only [sI, fpOne]
        have h1 : (0 : ℤ) ≤ (2 : ℤ) ^ B := by positivity
        omega
      exact Int.ediv_nonneg hsI (by norm_num)
    have h_val : (fpUnitSqrtC B z).val = ((fpDivC B z.2 (2 * rI)).val, rI) := by
      simp [fpUnitSqrtC, fpCmpLeC, fpSubC, fpHalfC, fpDoubleC, hge, sI, hI, rI]
    rw [h_val]
    have hh_err : |dyadic B hI - (1 - u.re) / 2| ≤ δ / 2 + εB := by
      have h1 : |dyadic B (sI / 2) - dyadic B sI / 2| ≤ εB := dyadic_half_err B sI
      have hs_eq : dyadic B sI = 1 - dyadic B z.1 := by
        dsimp only [sI]; rw [dyadic_sub, dyadic_one]
      have hsplit : dyadic B hI - (1 - u.re) / 2 =
          (dyadic B (sI / 2) - dyadic B sI / 2) - (dyadic B z.1 - u.re) / 2 := by
        dsimp only [hI]; rw [hs_eq]; ring
      rw [hsplit]
      calc |_ - _| ≤ |_| + |_| := abs_sub _ _
        _ ≤ εB + |dyadic B z.1 - u.re| / 2 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [h1]
        _ ≤ δ / 2 + εB := by linarith only [hre_diff]
    have hrI_err : |dyadic B rI - r| ≤ δ + 3 * εB := by
      have hsq1 : |dyadic B rI - Real.sqrt (dyadic B hI)| ≤ εB := dyadic_sqrt_err B hI h_hI_nn
      have hlip := abs_sqrt_sub_le (a := (1 - u.re) / 2) (b := dyadic B hI)
        (by linarith only [h1mu_pos]) ((dyadic_nonneg_iff B hI).mpr h_hI_nn)
      have htri : |dyadic B rI - r| ≤ |dyadic B rI - Real.sqrt (dyadic B hI)| +
          |Real.sqrt (dyadic B hI) - r| := by
        have : dyadic B rI - r = (dyadic B rI - Real.sqrt (dyadic B hI)) +
            (Real.sqrt (dyadic B hI) - r) := by ring
        rw [this]; exact abs_add_le _ _
      rw [abs_sub_comm (Real.sqrt (dyadic B hI)) r] at htri
      have hdiv : |((1 - u.re) / 2) - dyadic B hI| / r ≤ 2 * (δ / 2 + εB) := by
        rw [abs_sub_comm]
        calc |dyadic B hI - (1 - u.re) / 2| / r
            ≤ (δ / 2 + εB) / (1 / 2) := div_le_div₀ (by positivity) hh_err (by norm_num) hr_lo
          _ = 2 * (δ / 2 + εB) := by ring
      linarith only [htri, hsq1, hlip, hdiv]
    have hrI_lo : (1 / 4 : ℝ) ≤ dyadic B rI := by
      linarith only [hr_lo, (abs_le.mp hrI_err).1, hδ, hB']
    have hr2_ne : (2 * rI : ℤ) ≠ 0 := by
      intro h0
      have h0d : dyadic B (2 * rI) = 0 := by rw [h0, dyadic_zero]
      rw [dyadic_double] at h0d
      linarith only [hrI_lo, h0d]
    have hre_err : |dyadic B (fpDivC B z.2 (2 * rI)).val - u.im / (2 * r)| ≤
        12 * δ + 25 * εB := by
      have hdiv0 : (fpDivC B z.2 (2 * rI)).val = (z.2 * (2 : ℤ) ^ B) / (2 * rI) := by
        simp [fpDivC, hr2_ne]
      rw [hdiv0]
      have hd1 : |dyadic B ((z.2 * (2 : ℤ) ^ B) / (2 * rI)) - dyadic B z.2 / dyadic B (2 * rI)| ≤ εB :=
        dyadic_div_err B z.2 (2 * rI) hr2_ne
      rw [dyadic_double] at hd1
      have hd2 := abs_div_sub_div_le (x := dyadic B z.2) (y := u.im)
        (r := 2 * dyadic B rI) (s := 2 * r) (by linarith only [hrI_lo]) (by linarith only [hr_lo])
      have htri : |dyadic B ((z.2 * (2 : ℤ) ^ B) / (2 * rI)) - u.im / (2 * r)| ≤
          |dyadic B ((z.2 * (2 : ℤ) ^ B) / (2 * rI)) - dyadic B z.2 / (2 * dyadic B rI)| +
          |dyadic B z.2 / (2 * dyadic B rI) - u.im / (2 * r)| := by
        have : dyadic B ((z.2 * (2 : ℤ) ^ B) / (2 * rI)) - u.im / (2 * r) =
            (dyadic B ((z.2 * (2 : ℤ) ^ B) / (2 * rI)) - dyadic B z.2 / (2 * dyadic B rI)) +
            (dyadic B z.2 / (2 * dyadic B rI) - u.im / (2 * r)) := by ring
        rw [this]; exact abs_add_le _ _
      have ht1 : |dyadic B z.2 - u.im| / (2 * dyadic B rI) ≤ 2 * δ := by
        calc |dyadic B z.2 - u.im| / (2 * dyadic B rI)
            ≤ δ / (1 / 2) := div_le_div₀ hδ0 him_diff (by norm_num) (by linarith only [hrI_lo])
          _ = 2 * δ := by ring
      have ht2 : |u.im| * |2 * dyadic B rI - 2 * r| / (2 * dyadic B rI * (2 * r)) ≤
          4 * (δ + 3 * εB) := by
        have hnum : |u.im| * |2 * dyadic B rI - 2 * r| ≤ 2 * (δ + 3 * εB) := by
          have h2r : |2 * dyadic B rI - 2 * r| = 2 * |dyadic B rI - r| := by
            rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [h2r]
          have hprod := mul_le_mul hu_im_le (by linarith only [hrI_err] : 2 * |dyadic B rI - r| ≤ 2 * (δ + 3 * εB))
            (by positivity) (by norm_num)
          linarith only [hprod]
        have hden : (1 / 2 : ℝ) ≤ 2 * dyadic B rI * (2 * r) := by
          nlinarith only [hrI_lo, hr_lo]
        calc |u.im| * |2 * dyadic B rI - 2 * r| / (2 * dyadic B rI * (2 * r))
            ≤ (2 * (δ + 3 * εB)) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hden
          _ = 4 * (δ + 3 * εB) := by ring
      linarith only [htri, hd1, hd2, ht1, ht2, hδ0, hεB0]
    refine (complex_norm_le_abs_add _).trans ?_
    simp only [decodeFiniteEntry, Complex.sub_re, Complex.sub_im, ζ]
    change |dyadic B (fpDivC B z.2 (2 * rI)).val - u.im / (2 * r)| + |dyadic B rI - r| ≤ 32 * (δ + εB)
    linarith only [hrI_err, hre_err, hδ0, hεB0]

/-- Step-counted fixed-point extraction of unit quaternion `q_hat` and phase factor `ζ_hat`
    (`ζ_hat • V_hat ≈ su2Mat q`) from a `2 × 2` approximate unitary `V_hat`. Zero trig! -/
def fpU2FactorC (B : ℕ) (V_hat : Matrix Qubit Qubit FPC) : SynthComp (FPC × FPQ) :=
  (fpcMulC B (V_hat 0 0) (V_hat 1 1)).bind fun ad =>
  (fpcMulC B (V_hat 0 1) (V_hat 1 0)).bind fun bc =>
  (fpcSubC B ad bc).bind fun det_hat =>
  (fpcNormSqC B det_hat).bind fun dsq =>
  (fpSqrtC B dsq).bind fun r =>
  (fpcConjC B det_hat).bind fun det_conj =>
  (fpcDivRealC B det_conj r).bind fun u_hat =>
  (fpUnitSqrtC B u_hat).bind fun zeta_hat =>
  (fpcMulC B zeta_hat (V_hat 0 0)).bind fun a0 =>
  (fpcMulC B zeta_hat (V_hat 0 1)).bind fun b0 =>
  (fpNegC B b0.2).bind fun qx =>
  (fpNegC B b0.1).bind fun qy =>
  (fpNegC B a0.2).bind fun qz =>
  SynthComp.pure (zeta_hat, ⟨a0.1, qx, qy, qz⟩)

lemma fpU2FactorC_steps (B : ℕ) (V_hat : Matrix Qubit Qubit FPC) :
    (fpU2FactorC B V_hat).steps ≤ 1200 * (B + 16) ^ 2 := by
  unfold fpU2FactorC
  simp only [SynthComp.bind_steps, SynthComp.pure_steps]
  set u_hat := (fpcDivRealC B (fpcConjC B (fpcSubC B (fpcMulC B (V_hat 0 0) (V_hat 1 1)).val
    (fpcMulC B (V_hat 0 1) (V_hat 1 0)).val).val).val
    (fpSqrtC B (fpcNormSqC B (fpcSubC B (fpcMulC B (V_hat 0 0) (V_hat 1 1)).val
      (fpcMulC B (V_hat 0 1) (V_hat 1 0)).val).val).val).val).val
  have h1 := fpUnitSqrtC_steps B u_hat
  simp only [fpcMulC, fpcSubC, fpcNormSqC, fpcConjC, fpcDivRealC, fpMulC, fpSubC, fpAddC,
    fpNegC, fpSqrtC, fpDivC, SynthComp.bind_steps, SynthComp.pure_steps]
  nlinarith only [h1]

/-- Exact accuracy of `fpU2FactorC`: for ANY exact `V ∈ U(2)` within entrywise `δ ≤ 1/256`
    of `V_hat` (and `2^{-B} ≤ 1/1024`), there exist exact `ζ : ℂ` (`‖ζ‖ = 1`), `φ : ℝ`
    (`exp(i φ) = star ζ`), and `q : FQuat` (`fqNormSq q = 1`, `V = exp(i φ) • fqMat q`)
    approximated by `(fpU2FactorC B V_hat).val` to error `≤ 2048 * (δ + 2^{-B})`. -/
lemma fpU2FactorC_spec {B : ℕ} {V_hat : Matrix Qubit Qubit FPC}
    {V : Matrix Qubit Qubit ℂ} {δ : ℝ}
    (hV : V ∈ Matrix.unitaryGroup Qubit ℂ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 256)
    (hB : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 1024)
    (happrox : ∀ a b : Qubit, ‖decodeFiniteEntry B (V_hat a b) - V a b‖ ≤ δ) :
    ∃ (ζ : ℂ) (φ : ℝ) (q : FQuat),
      ‖ζ‖ = 1 ∧ Complex.exp (Complex.I * (φ : ℂ)) = star ζ ∧
      fqNormSq q = 1 ∧ V = Complex.exp (Complex.I * (φ : ℂ)) • fqMat q ∧
      ‖decodeFiniteEntry B (fpU2FactorC B V_hat).val.1 - ζ‖ ≤
        1024 * (δ + (2 : ℝ) ^ (-(B : ℝ))) ∧
      fqDist (decodeFPQ B (fpU2FactorC B V_hat).val.2) q ≤
        4096 * (δ + (2 : ℝ) ^ (-(B : ℝ))) := by
  set εB : ℝ := (2 : ℝ) ^ (-(B : ℝ))
  have hB' : εB ≤ 1 / 1024 := hB
  have hεB0 : 0 < εB := two_rpow_neg_pos B
  have hUhU : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hV_le1 : ∀ a b : Qubit, ‖V a b‖ ≤ 1 := fun a b => by
    have hbb : (Vᴴ * V) b b = 1 := by rw [hUhU, Matrix.one_apply_eq]
    have hsum : ∑ c : Qubit, ‖V c b‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hbb
      rw [Matrix.mul_apply, Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hterm : ‖V a b‖ ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun c _ => sq_nonneg ‖V c b‖) (Finset.mem_univ a)
    nlinarith only [hterm, norm_nonneg (V a b)]
  have hVh_le : ∀ a b : Qubit, ‖decodeFiniteEntry B (V_hat a b)‖ ≤ 2 := fun a b => by
    have := norm_sub_norm_le (decodeFiniteEntry B (V_hat a b)) (V a b)
    linarith only [this, happrox a b, hV_le1 a b, hδ]
  have hdet_norm : ‖V.det‖ = 1 := by
    have hd : (Vᴴ * V).det = 1 := by rw [hUhU, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_conjTranspose] at hd
    have h1 : ‖star V.det * V.det‖ = 1 := by rw [hd, norm_one]
    rw [norm_mul, norm_star] at h1
    nlinarith only [h1, norm_nonneg V.det]
  set ad := (fpcMulC B (V_hat 0 0) (V_hat 1 1)).val
  set bc := (fpcMulC B (V_hat 0 1) (V_hat 1 0)).val
  set det_hat := (fpcSubC B ad bc).val
  have hdet_err : ‖decodeFiniteEntry B det_hat - V.det‖ ≤ 6 * δ + 8 * εB := by
    rw [Matrix.det_fin_two]
    dsimp only [det_hat]
    rw [decodeFiniteEntry_sub]
    have had : ‖decodeFiniteEntry B ad - V 0 0 * V 1 1‖ ≤ 3 * δ + 4 * εB := by
      have h1 := decodeFiniteEntry_mul_err B (V_hat 0 0) (V_hat 1 1)
      have h2 := complex_mul_sub_le (decodeFiniteEntry B (V_hat 0 0)) (V 0 0)
        (decodeFiniteEntry B (V_hat 1 1)) (V 1 1)
      have h3 : ‖decodeFiniteEntry B (V_hat 0 0)‖ * ‖decodeFiniteEntry B (V_hat 1 1) - V 1 1‖ +
          ‖V 1 1‖ * ‖decodeFiniteEntry B (V_hat 0 0) - V 0 0‖ ≤ 3 * δ := by
        nlinarith only [hVh_le 0 0, hV_le1 1 1, happrox 0 0, happrox 1 1, norm_nonneg (decodeFiniteEntry B (V_hat 0 0) - V 0 0), norm_nonneg (decodeFiniteEntry B (V_hat 1 1) - V 1 1)]
      calc ‖decodeFiniteEntry B ad - V 0 0 * V 1 1‖
          = ‖(decodeFiniteEntry B ad - decodeFiniteEntry B (V_hat 0 0) * decodeFiniteEntry B (V_hat 1 1)) +
              (decodeFiniteEntry B (V_hat 0 0) * decodeFiniteEntry B (V_hat 1 1) - V 0 0 * V 1 1)‖ := by ring_nf
        _ ≤ _ + _ := norm_add_le _ _
        _ ≤ 4 * εB + 3 * δ := add_le_add h1 (h2.trans h3)
        _ = 3 * δ + 4 * εB := by ring
    have hbc : ‖decodeFiniteEntry B bc - V 0 1 * V 1 0‖ ≤ 3 * δ + 4 * εB := by
      have h1 := decodeFiniteEntry_mul_err B (V_hat 0 1) (V_hat 1 0)
      have h2 := complex_mul_sub_le (decodeFiniteEntry B (V_hat 0 1)) (V 0 1)
        (decodeFiniteEntry B (V_hat 1 0)) (V 1 0)
      have h3 : ‖decodeFiniteEntry B (V_hat 0 1)‖ * ‖decodeFiniteEntry B (V_hat 1 0) - V 1 0‖ +
          ‖V 1 0‖ * ‖decodeFiniteEntry B (V_hat 0 1) - V 0 1‖ ≤ 3 * δ := by
        nlinarith only [hVh_le 0 1, hV_le1 1 0, happrox 0 1, happrox 1 0, norm_nonneg (decodeFiniteEntry B (V_hat 0 1) - V 0 1), norm_nonneg (decodeFiniteEntry B (V_hat 1 0) - V 1 0)]
      calc ‖decodeFiniteEntry B bc - V 0 1 * V 1 0‖
          = ‖(decodeFiniteEntry B bc - decodeFiniteEntry B (V_hat 0 1) * decodeFiniteEntry B (V_hat 1 0)) +
              (decodeFiniteEntry B (V_hat 0 1) * decodeFiniteEntry B (V_hat 1 0) - V 0 1 * V 1 0)‖ := by ring_nf
        _ ≤ _ + _ := norm_add_le _ _
        _ ≤ 4 * εB + 3 * δ := add_le_add h1 (h2.trans h3)
        _ = 3 * δ + 4 * εB := by ring
    calc ‖decodeFiniteEntry B ad - decodeFiniteEntry B bc - (V 0 0 * V 1 1 - V 0 1 * V 1 0)‖
        = ‖(decodeFiniteEntry B ad - V 0 0 * V 1 1) - (decodeFiniteEntry B bc - V 0 1 * V 1 0)‖ := by ring_nf
      _ ≤ _ + _ := norm_sub_le _ _
      _ ≤ 6 * δ + 8 * εB := by linarith only [had, hbc]
  set dsq := (fpcNormSqC B det_hat).val
  set rI := (fpSqrtC B dsq).val
  have hdsq_nn : 0 ≤ dsq := by
    simp only [dsq, fpcNormSqC, fpMulC_val, fpAddC_val, SynthComp.bind_val]
    have h1 : 0 ≤ (det_hat.1 * det_hat.1) / (2 : ℤ) ^ B :=
      Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
    have h2 : 0 ≤ (det_hat.2 * det_hat.2) / (2 : ℤ) ^ B :=
      Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
    omega
  have hrI_err_tight : |dyadic B rI - 1| ≤ 6 * δ + 13 * εB := by
    have hnorm_diff : |‖decodeFiniteEntry B det_hat‖ - 1| ≤ 6 * δ + 8 * εB := by
      rw [← hdet_norm]; exact (abs_norm_sub_norm_le _ _).trans hdet_err
    have hnorm_lo : (1 / 2 : ℝ) ≤ ‖decodeFiniteEntry B det_hat‖ := by
      linarith only [(abs_le.mp hnorm_diff).1, hδ, hB']
    have hns : |dyadic B dsq - ‖decodeFiniteEntry B det_hat‖ ^ 2| ≤ 2 * εB :=
      decodeFiniteEntry_normSq_err B det_hat
    have hlip := abs_sqrt_sub_le (a := ‖decodeFiniteEntry B det_hat‖ ^ 2) (b := dyadic B dsq)
      (by nlinarith only [hnorm_lo]) ((dyadic_nonneg_iff B dsq).mpr hdsq_nn)
    rw [Real.sqrt_sq (norm_nonneg _), abs_sub_comm (‖decodeFiniteEntry B det_hat‖ ^ 2)] at hlip
    have hdiv : |dyadic B dsq - ‖decodeFiniteEntry B det_hat‖ ^ 2| / ‖decodeFiniteEntry B det_hat‖ ≤ 4 * εB := by
      calc _ ≤ (2 * εB) / (1 / 2) := div_le_div₀ (by positivity) hns (by norm_num) hnorm_lo
        _ = 4 * εB := by ring
    have hsqrt1 : |dyadic B rI - Real.sqrt (dyadic B dsq)| ≤ εB := dyadic_sqrt_err B dsq hdsq_nn
    have htri : dyadic B rI - 1 = (dyadic B rI - Real.sqrt (dyadic B dsq)) +
        (Real.sqrt (dyadic B dsq) - ‖decodeFiniteEntry B det_hat‖) +
        (‖decodeFiniteEntry B det_hat‖ - 1) := by ring
    rw [htri]
    refine (abs_add3_le _ _ _).trans ?_
    rw [abs_sub_comm (Real.sqrt (dyadic B dsq))]
    linarith only [hsqrt1, hlip, hdiv, hnorm_diff]
  have hrI_lo34 : (3 / 4 : ℝ) ≤ dyadic B rI := by
    linarith only [(abs_le.mp hrI_err_tight).1, hδ, hB']
  have hrI_ne : rI ≠ 0 := by
    intro h0; rw [h0, dyadic_zero] at hrI_lo34; linarith
  set u_hat := (fpcDivRealC B (fpcConjC B det_hat).val rI).val
  have hu_err_tight : ‖decodeFiniteEntry B u_hat - star V.det‖ ≤ 16 * δ + 30 * εB := by
    have hd1 : ‖decodeFiniteEntry B u_hat - decodeFiniteEntry B (fpcConjC B det_hat).val / (dyadic B rI : ℂ)‖ ≤ 2 * εB :=
      decodeFiniteEntry_divReal_err B (fpcConjC B det_hat).val rI hrI_ne
    rw [decodeFiniteEntry_conj] at hd1
    have hd2 := complex_div_real_sub_le (z := star (decodeFiniteEntry B det_hat)) (w := star V.det)
      (r := dyadic B rI) (s := 1) (by linarith only [hrI_lo34]) (by norm_num)
    rw [Complex.ofReal_one, div_one, norm_star, hdet_norm, one_mul, mul_one] at hd2
    have hconj_err : ‖star (decodeFiniteEntry B det_hat) - star V.det‖ ≤ 6 * δ + 8 * εB := by
      rw [← star_sub, norm_star]; exact hdet_err
    have htri : decodeFiniteEntry B u_hat - star V.det =
        (decodeFiniteEntry B u_hat - star (decodeFiniteEntry B det_hat) / (dyadic B rI : ℂ)) +
        (star (decodeFiniteEntry B det_hat) / (dyadic B rI : ℂ) - star V.det) := by ring
    rw [htri]
    have ht1 : ‖star (decodeFiniteEntry B det_hat) - star V.det‖ / dyadic B rI ≤ (4 / 3) * (6 * δ + 8 * εB) := by
      calc _ ≤ (6 * δ + 8 * εB) / (3 / 4) := div_le_div₀ (by positivity) hconj_err (by norm_num) hrI_lo34
        _ = (4 / 3) * (6 * δ + 8 * εB) := by ring
    have ht2 : |dyadic B rI - 1| / dyadic B rI ≤ (4 / 3) * (6 * δ + 13 * εB) := by
      calc _ ≤ (6 * δ + 13 * εB) / (3 / 4) := div_le_div₀ (by positivity) hrI_err_tight (by norm_num) hrI_lo34
        _ = (4 / 3) * (6 * δ + 13 * εB) := by ring
    exact (norm_add_le _ _).trans (by linarith only [hd1, hd2, ht1, ht2])
  obtain ⟨ζ, hζ_norm, hζ_sq, hζ_err⟩ := fpUnitSqrtC_spec (B := B) (z := u_hat) (u := star V.det)
    (δ := 16 * δ + 30 * εB) (by rw [norm_star]; exact hdet_norm) (by positivity)
    (by linarith only [hδ, hB']) (by linarith only [hB']) hu_err_tight
  -- Now `V₀ := ζ • V ∈ SU(2)`, and `V = star ζ • V₀ = exp(i φ) • fqMat q`
  let V₀ : Matrix Qubit Qubit ℂ := ζ • V
  have hζ_mul : star ζ * ζ = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_norm]; simp
  have hV₀_u : V₀ ∈ Matrix.unitaryGroup Qubit ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    dsimp only [V₀]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hζ_mul, one_smul, hUhU]
  have hV₀_det : V₀.det = 1 := by
    dsimp only [V₀]
    rw [Matrix.det_smul, Fintype.card_fin, hζ_sq, mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hdet_norm]; simp
  obtain ⟨h01, h11, hnorm0⟩ := su2_entries hV₀_u hV₀_det
  let q : FQuat := ⟨(V₀ 0 0).re, -(V₀ 0 1).im, -(V₀ 0 1).re, -(V₀ 0 0).im⟩
  have hq_norm : fqNormSq q = 1 := by
    have h01_norm : ‖V₀ 0 1‖ = ‖V₀ 1 0‖ := by rw [h01, norm_neg, norm_star]
    rw [← h01_norm] at hnorm0
    have h1 := Complex.sq_norm (V₀ 0 0)
    have h2 := Complex.sq_norm (V₀ 0 1)
    rw [Complex.normSq_apply] at h1 h2
    dsimp only [fqNormSq, q]
    linarith only [hnorm0, h1, h2, sq (V₀ 0 0).re, sq (V₀ 0 0).im, sq (V₀ 0 1).re, sq (V₀ 0 1).im]
  have hV₀_eq : V₀ = fqMat q := by
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp only
    · apply Complex.ext <;> simp [fqMat, q]
    · apply Complex.ext <;> simp [fqMat, q]
    · have h10 : V₀ 1 0 = -star (V₀ 0 1) := by rw [h01, star_neg, star_star, neg_neg]
      change V₀ 1 0 = fqMat q 1 0
      rw [h10]; apply Complex.ext <;> simp [fqMat, q]
    · change V₀ 1 1 = fqMat q 1 1
      rw [h11]; apply Complex.ext <;> simp [fqMat, q]
  let φ : ℝ := Complex.arg (star ζ)
  have hφ : Complex.exp (Complex.I * (φ : ℂ)) = star ζ := by
    have harg := Complex.norm_mul_exp_arg_mul_I (star ζ)
    rw [norm_star, hζ_norm, Complex.ofReal_one, one_mul, mul_comm] at harg
    exact harg
  have hV_eq : V = Complex.exp (Complex.I * (φ : ℂ)) • fqMat q := by
    rw [hφ, ← hV₀_eq]; dsimp only [V₀]; rw [smul_smul, hζ_mul, one_smul]
  change ‖decodeFiniteEntry B (fpUnitSqrtC B u_hat).val - ζ‖ ≤ 32 * (16 * δ + 30 * εB + εB) at hζ_err
  refine ⟨ζ, φ, q, hζ_norm, hφ, hq_norm, hV_eq, ?_, ?_⟩
  · have hval1 : (fpU2FactorC B V_hat).val.1 = (fpUnitSqrtC B u_hat).val := by
      unfold fpU2FactorC
      simp only [SynthComp.bind_val, SynthComp.pure_val]
      rfl
    rw [hval1]
    change ‖decodeFiniteEntry B (fpUnitSqrtC B u_hat).val - ζ‖ ≤ 1024 * (δ + εB)
    linarith only [hζ_err, hδ0, hεB0]
  · set zeta_hat := (fpUnitSqrtC B u_hat).val
    set a0 := (fpcMulC B zeta_hat (V_hat 0 0)).val
    set b0 := (fpcMulC B zeta_hat (V_hat 0 1)).val
    have hval2 : (fpU2FactorC B V_hat).val.2 = ⟨a0.1, -b0.2, -b0.1, -a0.2⟩ := by
      unfold fpU2FactorC
      simp only [SynthComp.bind_val, SynthComp.pure_val, fpNegC_val]
      rfl
    rw [hval2]
    have hζ_le4 : ‖decodeFiniteEntry B zeta_hat‖ ≤ 4 := by
      have := norm_sub_norm_le (decodeFiniteEntry B zeta_hat) ζ
      linarith only [this, hζ_err, hζ_norm, hδ, hB']
    have hmul_entry : ∀ (j : Qubit),
        ‖decodeFiniteEntry B (fpcMulC B zeta_hat (V_hat 0 j)).val - V₀ 0 j‖ ≤
          1024 * (δ + εB) := fun j => by
      have hm1 : ‖decodeFiniteEntry B (fpcMulC B zeta_hat (V_hat 0 j)).val -
          decodeFiniteEntry B zeta_hat * decodeFiniteEntry B (V_hat 0 j)‖ ≤ 4 * εB :=
        decodeFiniteEntry_mul_err B zeta_hat (V_hat 0 j)
      have hm2 := complex_mul_sub_le (decodeFiniteEntry B zeta_hat) ζ
        (decodeFiniteEntry B (V_hat 0 j)) (V 0 j)
      have htri : decodeFiniteEntry B (fpcMulC B zeta_hat (V_hat 0 j)).val - ζ * V 0 j =
          (decodeFiniteEntry B (fpcMulC B zeta_hat (V_hat 0 j)).val -
            decodeFiniteEntry B zeta_hat * decodeFiniteEntry B (V_hat 0 j)) +
          (decodeFiniteEntry B zeta_hat * decodeFiniteEntry B (V_hat 0 j) - ζ * V 0 j) := by ring
      change ‖decodeFiniteEntry B (fpcMulC B zeta_hat (V_hat 0 j)).val - ζ * V 0 j‖ ≤ _
      rw [htri]
      have hpart : ‖decodeFiniteEntry B zeta_hat‖ * ‖decodeFiniteEntry B (V_hat 0 j) - V 0 j‖ +
          ‖V 0 j‖ * ‖decodeFiniteEntry B zeta_hat - ζ‖ ≤ 4 * δ + 32 * (16 * δ + 30 * εB + εB) := by
        have hA := mul_le_mul hζ_le4 (happrox 0 j) (norm_nonneg _) (by norm_num)
        have hB2 := mul_le_mul (hV_le1 0 j) hζ_err (norm_nonneg _) (by norm_num)
        linarith only [hA, hB2]
      exact (norm_add_le _ _).trans (by linarith only [hm1, hm2, hpart, hδ0, hεB0])
    have ha0_err := hmul_entry 0
    have hb0_err := hmul_entry 1
    refine (fqNorm_le_sum_abs _).trans ?_
    have hw : |dyadic B a0.1 - (V₀ 0 0).re| ≤ 1024 * (δ + εB) := by
      have := Complex.abs_re_le_norm (decodeFiniteEntry B a0 - V₀ 0 0)
      simpa [decodeFiniteEntry] using this.trans ha0_err
    have hz : |-dyadic B a0.2 - -(V₀ 0 0).im| ≤ 1024 * (δ + εB) := by
      have := Complex.abs_im_le_norm (decodeFiniteEntry B a0 - V₀ 0 0)
      have h1 : |-dyadic B a0.2 - -(V₀ 0 0).im| = |dyadic B a0.2 - (V₀ 0 0).im| := by
        rw [show -dyadic B a0.2 - -(V₀ 0 0).im = -(dyadic B a0.2 - (V₀ 0 0).im) by ring, abs_neg]
      rw [h1]; simpa [decodeFiniteEntry] using this.trans ha0_err
    have hy : |-dyadic B b0.1 - -(V₀ 0 1).re| ≤ 1024 * (δ + εB) := by
      have := Complex.abs_re_le_norm (decodeFiniteEntry B b0 - V₀ 0 1)
      have h1 : |-dyadic B b0.1 - -(V₀ 0 1).re| = |dyadic B b0.1 - (V₀ 0 1).re| := by
        rw [show -dyadic B b0.1 - -(V₀ 0 1).re = -(dyadic B b0.1 - (V₀ 0 1).re) by ring, abs_neg]
      rw [h1]; simpa [decodeFiniteEntry] using this.trans hb0_err
    have hx : |-dyadic B b0.2 - -(V₀ 0 1).im| ≤ 1024 * (δ + εB) := by
      have := Complex.abs_im_le_norm (decodeFiniteEntry B b0 - V₀ 0 1)
      have h1 : |-dyadic B b0.2 - -(V₀ 0 1).im| = |dyadic B b0.2 - (V₀ 0 1).im| := by
        rw [show -dyadic B b0.2 - -(V₀ 0 1).im = -(dyadic B b0.2 - (V₀ 0 1).im) by ring, abs_neg]
      rw [h1]; simpa [decodeFiniteEntry] using this.trans hb0_err
    simp only [fqSub, decodeFPQ, dyadic_neg, q]
    linarith only [hw, hx, hy, hz]

/-! ### Fixed-Point Evaluation of Single-Qubit Clifford+T Words (Zero Trig!) -/

/-- Exact quaternions for `H`, `T`, `T†`. -/
noncomputable def fqH : FQuat := ⟨0, (Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹⟩
noncomputable def fqT : FQuat := ⟨Real.cos (Real.pi / 8), 0, 0, Real.sin (Real.pi / 8)⟩
noncomputable def fqTdag : FQuat := fqConj fqT

/-- Fixed-point `H` quaternion `(0, 1/√2, 0, 1/√2)` computed via a single `fpSqrtC`. -/
def fpQH_C (B : ℕ) : SynthComp FPQ :=
  (fpDoubleC B (fpOne B)).bind fun two =>
  (fpSqrtC B two).bind fun s2 =>
  (fpDivC B (fpOne B) s2).bind fun inv_s2 =>
  SynthComp.pure ⟨0, inv_s2, 0, inv_s2⟩

/-- Fixed-point `T` quaternion `(√(2+√2)/2, 0, 0, √(2-√2)/2)` computed via three `fpSqrtC`s. -/
def fpQT_C (B : ℕ) : SynthComp FPQ :=
  (fpDoubleC B (fpOne B)).bind fun two =>
  (fpSqrtC B two).bind fun s2 =>
  (fpAddC B two s2).bind fun p2 =>
  (fpSubC B two s2).bind fun m2 =>
  (fpSqrtC B p2).bind fun sp =>
  (fpSqrtC B m2).bind fun sm =>
  (fpHalfC B sp).bind fun c =>
  (fpHalfC B sm).bind fun s =>
  SynthComp.pure ⟨c, 0, 0, s⟩

/-- Fixed-point `T†` quaternion. -/
def fpQTdag_C (B : ℕ) : SynthComp FPQ :=
  (fpQT_C B).bind fun qt => fpqConjC B qt

/-- Fixed-point quaternion of a single `CliffordTGate 1`. -/
def fpEval1QGateC (B : ℕ) : CliffordTGate 1 → SynthComp FPQ
  | .H _ => fpQH_C B
  | .T _ => fpQT_C B
  | .Tdag _ => fpQTdag_C B
  | .CNOT ctrl tgt hne => False.elim (hne (Subsingleton.elim ctrl tgt))

/-- Fixed-point quaternion evaluation of a `List (CliffordTGate 1)` word. -/
def fpEval1QWordC (B : ℕ) : List (CliffordTGate 1) → SynthComp FPQ
  | [] => SynthComp.pure (fpQOne B)
  | g :: gs =>
      (fpEval1QGateC B g).bind fun qg =>
      (fpEval1QWordC B gs).bind fun qgs =>
      fpqMulC B qg qgs

lemma fpEval1QGateC_steps (B : ℕ) (g : CliffordTGate 1) :
    (fpEval1QGateC B g).steps ≤ 200 * (B + 16) ^ 2 := by
  cases g with
  | H _ =>
    simp only [fpEval1QGateC, fpQH_C, fpDoubleC, fpSqrtC, fpDivC, SynthComp.bind_steps,
      SynthComp.pure_steps]
    nlinarith only
  | T _ =>
    simp only [fpEval1QGateC, fpQT_C, fpDoubleC, fpSqrtC, fpAddC, fpSubC, fpHalfC,
      SynthComp.bind_steps, SynthComp.pure_steps]
    nlinarith only
  | Tdag _ =>
    simp only [fpEval1QGateC, fpQTdag_C, fpQT_C, fpqConjC, fpDoubleC, fpSqrtC, fpAddC, fpSubC,
      fpHalfC, fpNegC, SynthComp.bind_steps, SynthComp.pure_steps]
    nlinarith only
  | CNOT ctrl tgt hne => exact False.elim (hne (Subsingleton.elim ctrl tgt))

lemma fpEval1QWordC_steps (B : ℕ) (w : List (CliffordTGate 1)) :
    (fpEval1QWordC B w).steps ≤ 900 * w.length * (B + 16) ^ 2 := by
  induction w with
  | nil => simp [fpEval1QWordC]
  | cons g gs ih =>
    simp only [fpEval1QWordC, SynthComp.bind_steps, List.length_cons]
    have hg := fpEval1QGateC_steps B g
    have hm := fpqMulC_steps B (fpEval1QGateC B g).val (fpEval1QWordC B gs).val
    nlinarith only [ih, hg, hm]

lemma FQRep_one : FQRep [] fqOne :=
  ⟨fqNormSq_one, 0, by simp [eval1QWord, fqMat_one]⟩

lemma FQRep_neg {w : List (CliffordTGate 1)} {q : FQuat} (h : FQRep w q) :
    FQRep w (fqNeg q) := by
  refine ⟨by rw [fqNormSq_neg]; exact h.1, ?_⟩
  obtain ⟨φ, hφ⟩ := h.2
  refine ⟨φ + Real.pi, ?_⟩
  have hexp : Complex.exp (Complex.I * ((φ + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * (φ : ℂ)) := by
    have h1 : Complex.I * ((φ + Real.pi : ℝ) : ℂ) = Complex.I * (φ : ℂ) + (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [hexp, neg_smul, hφ, fqMat_neg]

private lemma eval1QWord_append' (w₁ w₂ : List (CliffordTGate 1)) :
    eval1QWord (w₁ ++ w₂) = eval1QWord w₁ * eval1QWord w₂ := by
  induction w₁ with
  | nil => simp [eval1QWord]
  | cons g gs ih => simp [eval1QWord, ih, Matrix.mul_assoc]

private lemma eval1QGate_inv' (g : CliffordTGate 1) :
    eval1QGate (fpGateInv1Q g) = (eval1QGate g)ᴴ := by
  cases g with
  | H i =>
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [eval1QGate, fpGateInv1Q, hadamard1Mat, Matrix.conjTranspose_apply]
  | T i =>
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [eval1QGate, fpGateInv1Q, tGate1Mat, tDagGate1Mat, Matrix.conjTranspose_apply,
        ← Complex.exp_conj]
    congr 1; simp [neg_div, map_ofNat]
  | Tdag i =>
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [eval1QGate, fpGateInv1Q, tGate1Mat, tDagGate1Mat, Matrix.conjTranspose_apply,
        ← Complex.exp_conj]
    congr 1; simp [map_ofNat]
  | CNOT ctrl tgt hne => exact False.elim (hne (Subsingleton.elim ctrl tgt))

private lemma eval1QWord_inv' (w : List (CliffordTGate 1)) :
    eval1QWord (fpWordInv1Q w) = (eval1QWord w)ᴴ := by
  induction w with
  | nil => simp [fpWordInv1Q, eval1QWord]
  | cons g gs ih =>
    simp only [fpWordInv1Q, List.map_cons, List.reverse_cons, eval1QWord_append', eval1QWord,
      Matrix.mul_one, Matrix.conjTranspose_mul]
    rw [show eval1QWord (gs.map fpGateInv1Q).reverse = eval1QWord (fpWordInv1Q gs) from rfl,
      ih, eval1QGate_inv']

lemma FQRep_append {w₁ w₂ : List (CliffordTGate 1)} {q₁ q₂ : FQuat}
    (h₁ : FQRep w₁ q₁) (h₂ : FQRep w₂ q₂) : FQRep (w₁ ++ w₂) (fqMul q₁ q₂) := by
  refine ⟨by rw [fqNormSq_mul, h₁.1, h₂.1, mul_one], ?_⟩
  obtain ⟨φ₁, hφ₁⟩ := h₁.2
  obtain ⟨φ₂, hφ₂⟩ := h₂.2
  refine ⟨φ₁ + φ₂, ?_⟩
  rw [eval1QWord_append', fqMat_mul, ← hφ₁, ← hφ₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Complex.exp_add]
  congr 2; push_cast; ring

lemma FQRep_inv {w : List (CliffordTGate 1)} {q : FQuat} (h : FQRep w q) :
    FQRep (fpWordInv1Q w) (fqConj q) := by
  refine ⟨by rw [fqNormSq_conj]; exact h.1, ?_⟩
  obtain ⟨φ, hφ⟩ := h.2
  refine ⟨-φ, ?_⟩
  rw [eval1QWord_inv', fqMat_conj, ← hφ, Matrix.conjTranspose_smul]
  congr 1
  rw [RCLike.star_def, ← Complex.exp_conj]
  congr 1; simp

private lemma FQRep_H' : FQRep [.H 0] fqH := by
  have hnorm : fqNormSq fqH = 1 := by
    dsimp only [fqNormSq, fqH]
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  refine ⟨hnorm, -Real.pi / 2, ?_⟩
  have hexp : Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    have hcos : Complex.cos ((-Real.pi / 2 : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_cos, neg_div, Real.cos_neg, Real.cos_pi_div_two]; simp
    have hsin : Complex.sin ((-Real.pi / 2 : ℝ) : ℂ) = -1 := by
      rw [← Complex.ofReal_sin, neg_div, Real.sin_neg, Real.sin_pi_div_two]; simp
    rw [hcos, hsin]; ring
  rw [hexp]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eval1QWord, eval1QGate, hadamard1Mat, fqMat, fqH]

private lemma FQRep_T' : FQRep [.T 0] fqT := by
  have hnorm : fqNormSq fqT = 1 := by
    dsimp only [fqNormSq, fqT]; linarith [Real.cos_sq_add_sin_sq (Real.pi / 8)]
  refine ⟨hnorm, -Real.pi / 8, ?_⟩
  have hexp_neg : Complex.exp (Complex.I * ((-Real.pi / 8 : ℝ) : ℂ)) =
      (Real.cos (Real.pi / 8) : ℂ) - Complex.I * (Real.sin (Real.pi / 8) : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [neg_div, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hexp_pos : Complex.exp (Complex.I * ((-Real.pi / 8 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * Real.pi / 4) =
      (Real.cos (Real.pi / 8) : ℂ) + Complex.I * (Real.sin (Real.pi / 8) : ℂ) := by
    rw [← Complex.exp_add]
    have harg : Complex.I * ((-Real.pi / 8 : ℝ) : ℂ) + Complex.I * Real.pi / 4 =
        ((Real.pi / 8 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have h1 : eval1QWord [.T 0] = tGate1Mat := by simp [eval1QWord, eval1QGate]
  rw [h1]
  ext i j; fin_cases i <;> fin_cases j
  · change Complex.exp (Complex.I * ((-Real.pi / 8 : ℝ) : ℂ)) * 1 =
      (Real.cos (Real.pi / 8) : ℂ) - Complex.I * (Real.sin (Real.pi / 8) : ℂ)
    rw [mul_one]; exact hexp_neg
  · change Complex.exp (Complex.I * ((-Real.pi / 8 : ℝ) : ℂ)) * 0 = -(0 : ℂ) - Complex.I * 0; simp
  · change Complex.exp (Complex.I * ((-Real.pi / 8 : ℝ) : ℂ)) * 0 = (0 : ℂ) - Complex.I * 0; simp
  · change Complex.exp (Complex.I * ((-Real.pi / 8 : ℝ) : ℂ)) * Complex.exp (Complex.I * Real.pi / 4) =
      (Real.cos (Real.pi / 8) : ℂ) + Complex.I * (Real.sin (Real.pi / 8) : ℂ)
    exact hexp_pos

private lemma FQRep_Tdag' : FQRep [.Tdag 0] fqTdag := by
  have h := FQRep_inv FQRep_T'
  simpa [fpWordInv1Q, fpGateInv1Q, fqTdag] using h

private lemma cos_pi_div_eight_eq : Real.cos (Real.pi / 8) = Real.sqrt (2 + Real.sqrt 2) / 2 := by
  have hsq : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
    have h2 := Real.cos_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at h2
    linarith
  have hpos : 0 ≤ Real.cos (Real.pi / 8) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  calc Real.cos (Real.pi / 8) = Real.sqrt (Real.cos (Real.pi / 8) ^ 2) := (Real.sqrt_sq hpos).symm
    _ = Real.sqrt ((2 + Real.sqrt 2) / 4) := by rw [hsq]
    _ = Real.sqrt (2 + Real.sqrt 2) / 2 := by
        rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]

private lemma sin_pi_div_eight_eq : Real.sin (Real.pi / 8) = Real.sqrt (2 - Real.sqrt 2) / 2 := by
  have hsq : Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
    have h2 := Real.cos_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at h2
    linarith [Real.cos_sq_add_sin_sq (Real.pi / 8)]
  have hpos : 0 ≤ Real.sin (Real.pi / 8) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h2m : 0 ≤ 2 - Real.sqrt 2 := by
    have : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  calc Real.sin (Real.pi / 8) = Real.sqrt (Real.sin (Real.pi / 8) ^ 2) := (Real.sqrt_sq hpos).symm
    _ = Real.sqrt ((2 - Real.sqrt 2) / 4) := by rw [hsq]
    _ = Real.sqrt (2 - Real.sqrt 2) / 2 := by
        rw [Real.sqrt_div h2m, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma fpQT_C_spec {B : ℕ} (hB : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 64) :
    fqDist (decodeFPQ B (fpQT_C B).val) fqT ≤ 16 * (2 : ℝ) ^ (-(B : ℝ)) := by
  set εB : ℝ := (2 : ℝ) ^ (-(B : ℝ))
  have hB' : εB ≤ 1 / 64 := hB
  have hεB0 : 0 < εB := two_rpow_neg_pos B
  have hsq2_lo : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2_hi15 : Real.sqrt 2 < 3 / 2 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt (9 / 4) by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have htwo_eq : dyadic B (2 * fpOne B) = 2 := by rw [dyadic_double, dyadic_one]; ring
  have htwo_nn : (0 : ℤ) ≤ 2 * fpOne B := by dsimp only [fpOne]; positivity
  set s2I : ℤ := (fpSqrtC B (2 * fpOne B)).val
  have hs2_err : |dyadic B s2I - Real.sqrt 2| ≤ εB := by
    have := dyadic_sqrt_err B (2 * fpOne B) htwo_nn
    rwa [htwo_eq] at this
  have hs2_lo : (1 / 2 : ℝ) ≤ dyadic B s2I := by linarith only [hsq2_lo, (abs_le.mp hs2_err).1, hB']
  set p2I : ℤ := 2 * fpOne B + s2I
  set m2I : ℤ := 2 * fpOne B - s2I
  have hp2_nn : 0 ≤ p2I := by
    have : 0 ≤ dyadic B p2I := by
      dsimp only [p2I]; rw [dyadic_add, htwo_eq]; linarith only [hs2_lo]
    exact (dyadic_nonneg_iff B p2I).mp this
  have hm2_nn : 0 ≤ m2I := by
    have : 0 ≤ dyadic B m2I := by
      dsimp only [m2I]; rw [dyadic_sub, htwo_eq]
      linarith only [hsq2_hi15, (abs_le.mp hs2_err).2, hB']
    exact (dyadic_nonneg_iff B m2I).mp this
  have hsp_err : |dyadic B ((fpSqrtC B p2I).val / 2) - Real.cos (Real.pi / 8)| ≤ 4 * εB := by
    rw [cos_pi_div_eight_eq]
    have h1 : |dyadic B ((fpSqrtC B p2I).val / 2) - dyadic B (fpSqrtC B p2I).val / 2| ≤ εB :=
      dyadic_half_err B (fpSqrtC B p2I).val
    have h2 : |dyadic B (fpSqrtC B p2I).val - Real.sqrt (dyadic B p2I)| ≤ εB :=
      dyadic_sqrt_err B p2I hp2_nn
    have h3 := abs_sqrt_sub_le (a := 2 + Real.sqrt 2) (b := dyadic B p2I)
      (by linarith only [hsq2_lo]) ((dyadic_nonneg_iff B p2I).mpr hp2_nn)
    have hsp_lo : (1 : ℝ) ≤ Real.sqrt (2 + Real.sqrt 2) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith only [hsq2_lo])
    have hdiff_p : |2 + Real.sqrt 2 - dyadic B p2I| ≤ εB := by
      dsimp only [p2I]; rw [dyadic_add, htwo_eq]
      have : 2 + Real.sqrt 2 - (2 + dyadic B s2I) = -(dyadic B s2I - Real.sqrt 2) := by ring
      rw [this, abs_neg]; exact hs2_err
    have h3' : |Real.sqrt (dyadic B p2I) - Real.sqrt (2 + Real.sqrt 2)| ≤ εB := by
      rw [abs_sub_comm]
      exact h3.trans (by calc _ ≤ εB / 1 := div_le_div₀ hεB0.le hdiff_p (by norm_num) hsp_lo
                            _ = εB := div_one _)
    have htri : dyadic B ((fpSqrtC B p2I).val / 2) - Real.sqrt (2 + Real.sqrt 2) / 2 =
        (dyadic B ((fpSqrtC B p2I).val / 2) - dyadic B (fpSqrtC B p2I).val / 2) +
        (dyadic B (fpSqrtC B p2I).val - Real.sqrt (dyadic B p2I)) / 2 +
        (Real.sqrt (dyadic B p2I) - Real.sqrt (2 + Real.sqrt 2)) / 2 := by ring
    rw [htri]
    refine (abs_add3_le _ _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1, h2, h3', hεB0]
  have hsm_err : |dyadic B ((fpSqrtC B m2I).val / 2) - Real.sin (Real.pi / 8)| ≤ 4 * εB := by
    rw [sin_pi_div_eight_eq]
    have h1 : |dyadic B ((fpSqrtC B m2I).val / 2) - dyadic B (fpSqrtC B m2I).val / 2| ≤ εB :=
      dyadic_half_err B (fpSqrtC B m2I).val
    have h2 : |dyadic B (fpSqrtC B m2I).val - Real.sqrt (dyadic B m2I)| ≤ εB :=
      dyadic_sqrt_err B m2I hm2_nn
    have h3 := abs_sqrt_sub_le (a := 2 - Real.sqrt 2) (b := dyadic B m2I)
      (by linarith only [hsq2_hi15]) ((dyadic_nonneg_iff B m2I).mpr hm2_nn)
    have hsm_lo : (1 / 2 : ℝ) ≤ Real.sqrt (2 - Real.sqrt 2) := by
      have : (1 / 2 : ℝ) ^ 2 ≤ 2 - Real.sqrt 2 := by linarith only [hsq2_hi15]
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (2 - Real.sqrt 2) := Real.sqrt_le_sqrt this
    have hdiff_m : |2 - Real.sqrt 2 - dyadic B m2I| ≤ εB := by
      dsimp only [m2I]; rw [dyadic_sub, htwo_eq]
      have : 2 - Real.sqrt 2 - (2 - dyadic B s2I) = dyadic B s2I - Real.sqrt 2 := by ring
      rw [this]; exact hs2_err
    have h3' : |Real.sqrt (dyadic B m2I) - Real.sqrt (2 - Real.sqrt 2)| ≤ 2 * εB := by
      rw [abs_sub_comm]
      exact h3.trans (by calc _ ≤ εB / (1 / 2) := div_le_div₀ hεB0.le hdiff_m (by norm_num) hsm_lo
                            _ = 2 * εB := by ring)
    have htri : dyadic B ((fpSqrtC B m2I).val / 2) - Real.sqrt (2 - Real.sqrt 2) / 2 =
        (dyadic B ((fpSqrtC B m2I).val / 2) - dyadic B (fpSqrtC B m2I).val / 2) +
        (dyadic B (fpSqrtC B m2I).val - Real.sqrt (dyadic B m2I)) / 2 +
        (Real.sqrt (dyadic B m2I) - Real.sqrt (2 - Real.sqrt 2)) / 2 := by ring
    rw [htri]
    refine (abs_add3_le _ _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1, h2, h3', hεB0]
  refine (fqNorm_le_sum_abs _).trans ?_
  simp only [fpQT_C, fpDoubleC, fpAddC, fpSubC, fpHalfC, SynthComp.bind_val,
    SynthComp.pure_val, fqSub, decodeFPQ, fqT, dyadic_zero, sub_self, abs_zero, add_zero]
  change |dyadic B ((fpSqrtC B p2I).val / 2) - Real.cos (Real.pi / 8)| +
    |dyadic B ((fpSqrtC B m2I).val / 2) - Real.sin (Real.pi / 8)| ≤ 16 * εB
  linarith only [hsp_err, hsm_err, hεB0]

lemma fpEval1QGateC_spec {B : ℕ} (hB : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 64) (g : CliffordTGate 1) :
    ∃ q : FQuat, FQRep [g] q ∧
      fqDist (decodeFPQ B (fpEval1QGateC B g).val) q ≤ 16 * (2 : ℝ) ^ (-(B : ℝ)) := by
  set εB : ℝ := (2 : ℝ) ^ (-(B : ℝ))
  have hB' : εB ≤ 1 / 64 := hB
  have hεB0 : 0 < εB := two_rpow_neg_pos B
  have hsq2_lo : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have htwo_eq : dyadic B (2 * fpOne B) = 2 := by rw [dyadic_double, dyadic_one]; ring
  have htwo_nn : (0 : ℤ) ≤ 2 * fpOne B := by dsimp only [fpOne]; positivity
  set s2I : ℤ := (fpSqrtC B (2 * fpOne B)).val
  have hs2_err : |dyadic B s2I - Real.sqrt 2| ≤ εB := by
    have := dyadic_sqrt_err B (2 * fpOne B) htwo_nn
    rwa [htwo_eq] at this
  have hs2_lo : (1 / 2 : ℝ) ≤ dyadic B s2I := by linarith only [hsq2_lo, (abs_le.mp hs2_err).1, hB']
  have hs2_ne : s2I ≠ 0 := by intro h0; rw [h0, dyadic_zero] at hs2_lo; linarith
  cases g with
  | H i =>
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    refine ⟨fqH, FQRep_H', ?_⟩
    set invI : ℤ := (fpDivC B (fpOne B) s2I).val
    have hinv_err : |dyadic B invI - (Real.sqrt 2)⁻¹| ≤ 4 * εB := by
      have hdiv0 : invI = (fpOne B * (2 : ℤ) ^ B) / s2I := by simp [invI, fpDivC, hs2_ne]
      rw [hdiv0]
      have hd1 : |dyadic B ((fpOne B * (2 : ℤ) ^ B) / s2I) - dyadic B (fpOne B) / dyadic B s2I| ≤ εB :=
        dyadic_div_err B (fpOne B) s2I hs2_ne
      rw [dyadic_one] at hd1
      have hd2 := abs_div_sub_div_le (x := 1) (y := 1) (r := dyadic B s2I) (s := Real.sqrt 2)
        (by linarith only [hs2_lo]) (by positivity)
      rw [sub_self, abs_zero, zero_div, zero_add, abs_one, one_mul, one_div (Real.sqrt 2)] at hd2
      have hden : (1 / 2 : ℝ) ≤ dyadic B s2I * Real.sqrt 2 := by nlinarith only [hs2_lo, hsq2_lo]
      have hfrac : |dyadic B s2I - Real.sqrt 2| / (dyadic B s2I * Real.sqrt 2) ≤ 2 * εB := by
        calc _ ≤ εB / (1 / 2) := div_le_div₀ hεB0.le hs2_err (by norm_num) hden
          _ = 2 * εB := by ring
      have htri : dyadic B ((fpOne B * (2 : ℤ) ^ B) / s2I) - (Real.sqrt 2)⁻¹ =
          (dyadic B ((fpOne B * (2 : ℤ) ^ B) / s2I) - 1 / dyadic B s2I) +
          (1 / dyadic B s2I - (Real.sqrt 2)⁻¹) := by ring
      rw [htri]
      exact (abs_add_le _ _).trans (by linarith only [hd1, hd2, hfrac, hεB0])
    refine (fqNorm_le_sum_abs _).trans ?_
    simp only [fpEval1QGateC, fpQH_C, fpDoubleC, SynthComp.bind_val, SynthComp.pure_val,
      fqSub, decodeFPQ, fqH, dyadic_zero, sub_self, abs_zero, zero_add, add_zero]
    change |dyadic B invI - (Real.sqrt 2)⁻¹| + |dyadic B invI - (Real.sqrt 2)⁻¹| ≤ 16 * εB
    linarith only [hinv_err, hεB0]
  | T i =>
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact ⟨fqT, FQRep_T', fpQT_C_spec hB⟩
  | Tdag i =>
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hrep_tdag : FQRep [.Tdag 0] (fqConj fqT) := by
      have h := FQRep_inv FQRep_T'
      simpa [fpWordInv1Q, fpGateInv1Q] using h
    refine ⟨fqConj fqT, hrep_tdag, ?_⟩
    have hval : decodeFPQ B (fpEval1QGateC B (.Tdag 0)).val =
        fqConj (decodeFPQ B (fpQT_C B).val) := by
      simp only [fpEval1QGateC, fpQTdag_C, SynthComp.bind_val, decodeFPQ_conj]
    rw [hval, fqDist_conj]
    exact fpQT_C_spec hB
  | CNOT ctrl tgt hne => exact False.elim (hne (Subsingleton.elim ctrl tgt))

private lemma fpEval1QWordC_cons_val (B : ℕ) (g : CliffordTGate 1) (gs : List (CliffordTGate 1)) :
    (fpEval1QWordC B (g :: gs)).val =
      (fpqMulC B (fpEval1QGateC B g).val (fpEval1QWordC B gs).val).val := by
  rw [fpEval1QWordC]
  simp only [SynthComp.bind_val]

lemma fpEval1QWordC_spec {B : ℕ} (hB : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 64)
    (w : List (CliffordTGate 1))
    (hsmall : 64 * (w.length : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 2) :
    ∃ q : FQuat, FQRep w q ∧
      fqDist (decodeFPQ B (fpEval1QWordC B w).val) q ≤
        64 * (w.length : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) := by
  induction w with
  | nil =>
    refine ⟨fqOne, FQRep_one, ?_⟩
    simp [fpEval1QWordC, decodeFPQ_one, fqDist, fqSub, fqNorm, fqNormSq]
  | cons g gs ih =>
    have hsmall_gs : 64 * (gs.length : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 2 := by
      have : (gs.length : ℝ) ≤ ((g :: gs).length : ℝ) := by simp
      have hpos := two_rpow_neg_pos B
      nlinarith only [hsmall, this, hpos]
    obtain ⟨q_g, hrep_g, herr_g⟩ := fpEval1QGateC_spec hB g
    obtain ⟨q_gs, hrep_gs, herr_gs⟩ := ih hsmall_gs
    refine ⟨fqMul q_g q_gs, ?_, ?_⟩
    · have := FQRep_append hrep_g hrep_gs
      simpa using this
    · rw [fpEval1QWordC_cons_val]
      set qgH := (fpEval1QGateC B g).val
      set qgsH := (fpEval1QWordC B gs).val
      have hqgH_norm : fqNorm (decodeFPQ B qgH) ≤ 2 := by
        have h1 := fqNorm_sub_abs_le (decodeFPQ B qgH) q_g
        rw [fqNorm_of_sq_one hrep_g.1] at h1
        linarith only [(abs_le.mp h1).2, herr_g, hB]
      have hm1 := decodeFPQ_mul_err B qgH qgsH
      have hm2 := fqDist_mul_le_general q_g (decodeFPQ B qgH) q_gs (decodeFPQ B qgsH)
      rw [fqNorm_of_sq_one hrep_gs.1, one_mul] at hm2
      have htri := fqDist_triangle (decodeFPQ B (fpqMulC B qgH qgsH).val)
        (fqMul (decodeFPQ B qgH) (decodeFPQ B qgsH)) (fqMul q_g q_gs)
      have hstep : fqNorm (decodeFPQ B qgH) * fqDist (decodeFPQ B qgsH) q_gs ≤
          fqDist (decodeFPQ B qgsH) q_gs + 16 * (2 : ℝ) ^ (-(B : ℝ)) := by
        have h1 := fqNorm_sub_abs_le (decodeFPQ B qgH) q_g
        rw [fqNorm_of_sq_one hrep_g.1] at h1
        have hle : fqNorm (decodeFPQ B qgH) ≤ 1 + 16 * (2 : ℝ) ^ (-(B : ℝ)) := by
          linarith only [(abs_le.mp h1).2, herr_g]
        have hd_le : fqDist (decodeFPQ B qgsH) q_gs ≤ 1 / 2 := herr_gs.trans hsmall_gs
        nlinarith only [hle, hd_le, fqDist_nonneg (decodeFPQ B qgsH) q_gs, two_rpow_neg_pos B]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith only [htri, hm1, hm2, hstep, herr_g, herr_gs, two_rpow_neg_pos B]

end FixedPointU2

/-! ## Section 3: Fixed-Point Group Commutator & Dawson–Nielsen Recursion -/

section FixedPointDawsonNielsen

/-- Fixed-point 3-vector `(x, y, z) : ℤ × ℤ × ℤ`. -/
abbrev FP3 : Type := ℤ × ℤ × ℤ

private def fp3DotC (B : ℕ) (u v : FP3) : SynthComp ℤ :=
  (fpMulC B u.1 v.1).bind fun x =>
  (fpMulC B u.2.1 v.2.1).bind fun y =>
  (fpMulC B u.2.2 v.2.2).bind fun z =>
  (fpAddC B x y).bind fun xy =>
  fpAddC B xy z

private def fp3NormSqC (B : ℕ) (u : FP3) : SynthComp ℤ := fp3DotC B u u

private def fp3AddC (B : ℕ) (u v : FP3) : SynthComp FP3 :=
  (fpAddC B u.1 v.1).bind fun x =>
  (fpAddC B u.2.1 v.2.1).bind fun y =>
  (fpAddC B u.2.2 v.2.2).bind fun z =>
  SynthComp.pure (x, y, z)

private def fp3SubC (B : ℕ) (u v : FP3) : SynthComp FP3 :=
  (fpSubC B u.1 v.1).bind fun x =>
  (fpSubC B u.2.1 v.2.1).bind fun y =>
  (fpSubC B u.2.2 v.2.2).bind fun z =>
  SynthComp.pure (x, y, z)

private def fp3NormalizeQuatC (B : ℕ) (u : FP3) : SynthComp FPQ :=
  (fp3NormSqC B u).bind fun nsq =>
  (fpSqrtC B nsq).bind fun r =>
  (fpDivC B u.1 r).bind fun x =>
  (fpDivC B u.2.1 r).bind fun y =>
  (fpDivC B u.2.2 r).bind fun z =>
  SynthComp.pure ⟨0, x, y, z⟩

/-- Fixed-point pure-imaginary conjugation quaternion `S` mapping `u` to `v` (`|u| = |v| > 0`),
    using overlapping smooth branches:
    - If `|u + v|² ≥ |u|²`: single bisector `S = (0, (u + v) / |u + v|)`.
    - Else: pick coordinate axis `e_i` minimizing `u_i²` (`|u × e_i|² ≥ (2/3)|u|²`), flip `u` to `-u`
      via `S₁ = (0, (u × e_i) / |u × e_i|)`, then bisect `(-u, v)` via `S₂ = (0, (v - u) / |v - u|)`,
      and return `S = S₂ * S₁`. All denominators are `≥ |u| / 2`! -/
def fpBisectorConjC (B : ℕ) (u v : FP3) : SynthComp FPQ :=
  (fp3AddC B u v).bind fun s =>
  (fp3NormSqC B u).bind fun uSq =>
  (fp3NormSqC B s).bind fun sSq =>
  (fpCmpLeC B uSq sSq).bind fun hdir =>
  if hdir then
    fp3NormalizeQuatC B s
  else
    -- Pick coordinate axis with smallest `u_i²`, so `u × e_i` has norm² ≥ (2/3)|u|²
    (fpMulC B u.1 u.1).bind fun ux2 =>
    (fpMulC B u.2.1 u.2.1).bind fun uy2 =>
    (fpMulC B u.2.2 u.2.2).bind fun uz2 =>
    (fpCmpLeC B ux2 uy2).bind fun hxy =>
    (fpCmpLeC B ux2 uz2).bind fun hxz =>
    (fpCmpLeC B uy2 uz2).bind fun hyz =>
    (if hxy && hxz then
      -- `e_x = (1, 0, 0)`, `u × e_x = (0, u.z, -u.y)`
      (fpNegC B u.2.1).bind fun ny => SynthComp.pure ((0 : ℤ), u.2.2, ny)
    else if hyz then
      -- `e_y = (0, 1, 0)`, `u × e_y = (-u.z, 0, u.x)`
      (fpNegC B u.2.2).bind fun nz => SynthComp.pure (nz, (0 : ℤ), u.1)
    else
      -- `e_z = (0, 0, 1)`, `u × e_z = (u.y, -u.x, 0)`
      (fpNegC B u.1).bind fun nx => SynthComp.pure (u.2.1, nx, (0 : ℤ))).bind fun w1 =>
    (fp3NormalizeQuatC B w1).bind fun S1 =>
    (fp3SubC B v u).bind fun w2 =>
    (fp3NormalizeQuatC B w2).bind fun S2 =>
    fpqMulC B S2 S1

/-- Step-counted fixed-point `SU(2)` group-commutator factorization `Δ_hat ↦ (V_hat, W_hat)`. -/
def fpGroupCommutatorC (B : ℕ) (Δ_hat : FPQ) : SynthComp (FPQ × FPQ) :=
  (fpqDistSqC B Δ_hat (fpQOne B)).bind fun dSq =>
  (fpSqrtC B dSq).bind fun d =>
  (fpHalfC B d).bind fun dHalf =>
  (fpSqrtC B dHalf).bind fun s =>
  (fpMulC B s s).bind fun s2 =>
  (fpSubC B (fpOne B) s2).bind fun oms2 =>
  (fpSqrtC B oms2).bind fun c =>
  let V0 : FPQ := ⟨c, s, 0, 0⟩
  let W0 : FPQ := ⟨c, 0, s, 0⟩
  (fpqCommC B V0 W0).bind fun C0 =>
  (fpBisectorConjC B (C0.x, C0.y, C0.z) (Δ_hat.x, Δ_hat.y, Δ_hat.z)).bind fun S =>
  (fpqConjC B S).bind fun Sc =>
  (fpqMulC B S V0).bind fun SV0 =>
  (fpqMulC B SV0 Sc).bind fun V =>
  (fpqMulC B S W0).bind fun SW0 =>
  (fpqMulC B SW0 Sc).bind fun W =>
  SynthComp.pure (V, W)

private lemma fp3NormalizeQuatC_steps (B : ℕ) (u : FP3) :
    (fp3NormalizeQuatC B u).steps ≤ 300 * (B + 16) ^ 2 := by
  unfold fp3NormalizeQuatC fp3NormSqC fp3DotC
  simp only [SynthComp.bind_steps, SynthComp.pure_steps, fpMulC, fpAddC, fpSqrtC, fpDivC]
  nlinarith only

private lemma fp3NormSqC_steps (B : ℕ) (u : FP3) :
    (fp3NormSqC B u).steps ≤ 120 * (B + 16) ^ 2 := by
  unfold fp3NormSqC fp3DotC
  simp only [SynthComp.bind_steps, fpMulC, fpAddC]
  nlinarith only

private lemma fp3AddC_steps (B : ℕ) (u v : FP3) :
    (fp3AddC B u v).steps = 24 * (B + 16) := by
  simp only [fp3AddC, fpAddC, SynthComp.bind_steps, SynthComp.pure_steps]; ring

private lemma fp3SubC_steps (B : ℕ) (u v : FP3) :
    (fp3SubC B u v).steps = 24 * (B + 16) := by
  simp only [fp3SubC, fpSubC, SynthComp.bind_steps, SynthComp.pure_steps]; ring

lemma fpBisectorConjC_steps (B : ℕ) (u v : FP3) :
    (fpBisectorConjC B u v).steps ≤ 1600 * (B + 16) ^ 2 := by
  unfold fpBisectorConjC
  simp only [SynthComp.bind_steps]
  have ha := fp3AddC_steps B u v
  have hu := fp3NormSqC_steps B u
  have hs := fp3NormSqC_steps B (fp3AddC B u v).val
  have hcmp : (fpCmpLeC B (fp3NormSqC B u).val (fp3NormSqC B (fp3AddC B u v).val).val).steps = 8 * (B + 16) := rfl
  split_ifs
  · have hn := fp3NormalizeQuatC_steps B (fp3AddC B u v).val
    nlinarith only [ha, hu, hs, hcmp, hn]
  · simp only [SynthComp.bind_steps]
    set w1C : SynthComp FP3 :=
      if ((fpCmpLeC B (fpMulC B u.1 u.1).val (fpMulC B u.2.1 u.2.1).val).val &&
          (fpCmpLeC B (fpMulC B u.1 u.1).val (fpMulC B u.2.2 u.2.2).val).val) = true then
        (fpNegC B u.2.1).bind fun ny => SynthComp.pure ((0 : ℤ), u.2.2, ny)
      else if (fpCmpLeC B (fpMulC B u.2.1 u.2.1).val (fpMulC B u.2.2 u.2.2).val).val = true then
        (fpNegC B u.2.2).bind fun nz => SynthComp.pure (nz, (0 : ℤ), u.1)
      else
        (fpNegC B u.1).bind fun nx => SynthComp.pure (u.2.1, nx, (0 : ℤ))
    have hsub := fp3SubC_steps B v u
    have hn2 := fp3NormalizeQuatC_steps B (fp3SubC B v u).val
    have hn1 := fp3NormalizeQuatC_steps B w1C.val
    have hm := fpqMulC_steps B (fp3NormalizeQuatC B (fp3SubC B v u).val).val
      (fp3NormalizeQuatC B w1C.val).val
    have hw1 : w1C.steps ≤ 8 * (B + 16) := by
      dsimp only [w1C]
      split_ifs <;> simp only [SynthComp.bind_steps, SynthComp.pure_steps, fpNegC] <;> omega
    have hm1 : (fpMulC B u.1 u.1).steps = 32 * (B + 16) ^ 2 := rfl
    have hm2 : (fpMulC B u.2.1 u.2.1).steps = 32 * (B + 16) ^ 2 := rfl
    have hm3 : (fpMulC B u.2.2 u.2.2).steps = 32 * (B + 16) ^ 2 := rfl
    have hc1 : (fpCmpLeC B (fpMulC B u.1 u.1).val (fpMulC B u.2.1 u.2.1).val).steps = 8 * (B + 16) := rfl
    have hc2 : (fpCmpLeC B (fpMulC B u.1 u.1).val (fpMulC B u.2.2 u.2.2).val).steps = 8 * (B + 16) := rfl
    have hc3 : (fpCmpLeC B (fpMulC B u.2.1 u.2.1).val (fpMulC B u.2.2 u.2.2).val).steps = 8 * (B + 16) := rfl
    nlinarith only [ha, hu, hs, hcmp, hsub, hn1, hn2, hm, hw1, hm1, hm2, hm3, hc1, hc2, hc3]

private lemma fpqDistSqC_steps (B : ℕ) (a b : FPQ) :
    (fpqDistSqC B a b).steps ≤ 200 * (B + 16) ^ 2 := by
  unfold fpqDistSqC fpqSubC fpqNormSqC
  simp only [SynthComp.bind_steps, SynthComp.pure_steps, fpSubC, fpMulC, fpAddC]
  nlinarith only

lemma fpGroupCommutatorC_steps (B : ℕ) (Δ_hat : FPQ) :
    (fpGroupCommutatorC B Δ_hat).steps ≤ 6500 * (B + 16) ^ 2 := by
  unfold fpGroupCommutatorC
  simp only [SynthComp.bind_steps, SynthComp.pure_steps]
  set dSq := (fpqDistSqC B Δ_hat (fpQOne B)).val
  set d := (fpSqrtC B dSq).val
  set dHalf := (fpHalfC B d).val
  set s := (fpSqrtC B dHalf).val
  set s2 := (fpMulC B s s).val
  set oms2 := (fpSubC B (fpOne B) s2).val
  set c := (fpSqrtC B oms2).val
  set V0 : FPQ := ⟨c, s, 0, 0⟩
  set W0 : FPQ := ⟨c, 0, s, 0⟩
  set C0 := (fpqCommC B V0 W0).val
  set S := (fpBisectorConjC B (C0.x, C0.y, C0.z) (Δ_hat.x, Δ_hat.y, Δ_hat.z)).val
  set Sc := (fpqConjC B S).val
  set SV0 := (fpqMulC B S V0).val
  set SW0 := (fpqMulC B S W0).val
  have hds := fpqDistSqC_steps B Δ_hat (fpQOne B)
  have hc0 := fpqCommC_steps B V0 W0
  have hbis := fpBisectorConjC_steps B (C0.x, C0.y, C0.z) (Δ_hat.x, Δ_hat.y, Δ_hat.z)
  have hsc := fpqConjC_steps B S
  have hm1 := fpqMulC_steps B S V0
  have hm2 := fpqMulC_steps B SV0 Sc
  have hm3 := fpqMulC_steps B S W0
  have hm4 := fpqMulC_steps B SW0 Sc
  simp only [fpSqrtC, fpHalfC, fpMulC, fpSubC]
  nlinarith only [hds, hc0, hbis, hsc, hm1, hm2, hm3, hm4]

private lemma decodeFP3_norm_normalize_err {B : ℕ} {uH : FP3} {ux uy uz r0 δ : ℝ}
    (hr0 : 0 < r0) (hr0_le1 : r0 ≤ 1) (hδ0 : 0 ≤ δ)
    (hnorm : r0 ≤ Real.sqrt (ux ^ 2 + uy ^ 2 + uz ^ 2))
    (hbound : Real.sqrt (ux ^ 2 + uy ^ 2 + uz ^ 2) ≤ 4)
    (herr : Real.sqrt ((dyadic B uH.1 - ux) ^ 2 + (dyadic B uH.2.1 - uy) ^ 2 +
        (dyadic B uH.2.2 - uz) ^ 2) ≤ δ)
    (hsmall : δ + (2 : ℝ) ^ (-(B : ℝ)) ≤ r0 ^ 2 / 64) :
    let r := Real.sqrt (ux ^ 2 + uy ^ 2 + uz ^ 2)
    let S : FQuat := ⟨0, ux / r, uy / r, uz / r⟩
    fqNormSq S = 1 ∧
    fqDist (decodeFPQ B (fp3NormalizeQuatC B uH).val) S ≤
      128 * (δ + (2 : ℝ) ^ (-(B : ℝ))) / r0 ^ 2 := by
  set εB : ℝ := (2 : ℝ) ^ (-(B : ℝ))
  have hsmall' : δ + εB ≤ r0 ^ 2 / 64 := hsmall
  have hεB0 : 0 < εB := two_rpow_neg_pos B
  set r := Real.sqrt (ux ^ 2 + uy ^ 2 + uz ^ 2)
  have hnorm' : r0 ≤ r := hnorm
  have hbound' : r ≤ 4 := hbound
  have hr_pos : 0 < r := lt_of_lt_of_le hr0 hnorm
  have hr_sq : r ^ 2 = ux ^ 2 + uy ^ 2 + uz ^ 2 := Real.sq_sqrt (by positivity)
  let S : FQuat := ⟨0, ux / r, uy / r, uz / r⟩
  have hS_norm : fqNormSq S = 1 := by
    dsimp only [fqNormSq, S]
    field_simp [hr_pos.ne']; linarith only [hr_sq]
  refine ⟨hS_norm, ?_⟩
  have hcx : |dyadic B uH.1 - ux| ≤ δ := by
    have : (dyadic B uH.1 - ux) ^ 2 ≤ δ ^ 2 := by
      have h1 := Real.sq_sqrt (by positivity : 0 ≤ (dyadic B uH.1 - ux) ^ 2 + (dyadic B uH.2.1 - uy) ^ 2 + (dyadic B uH.2.2 - uz) ^ 2)
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) herr 2
      nlinarith only [h1, h2, sq_nonneg (dyadic B uH.2.1 - uy), sq_nonneg (dyadic B uH.2.2 - uz)]
    rw [← sq_abs] at this; nlinarith only [this, abs_nonneg (dyadic B uH.1 - ux), hδ0]
  have hcy : |dyadic B uH.2.1 - uy| ≤ δ := by
    have : (dyadic B uH.2.1 - uy) ^ 2 ≤ δ ^ 2 := by
      have h1 := Real.sq_sqrt (by positivity : 0 ≤ (dyadic B uH.1 - ux) ^ 2 + (dyadic B uH.2.1 - uy) ^ 2 + (dyadic B uH.2.2 - uz) ^ 2)
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) herr 2
      nlinarith only [h1, h2, sq_nonneg (dyadic B uH.1 - ux), sq_nonneg (dyadic B uH.2.2 - uz)]
    rw [← sq_abs] at this; nlinarith only [this, abs_nonneg (dyadic B uH.2.1 - uy), hδ0]
  have hcz : |dyadic B uH.2.2 - uz| ≤ δ := by
    have : (dyadic B uH.2.2 - uz) ^ 2 ≤ δ ^ 2 := by
      have h1 := Real.sq_sqrt (by positivity : 0 ≤ (dyadic B uH.1 - ux) ^ 2 + (dyadic B uH.2.1 - uy) ^ 2 + (dyadic B uH.2.2 - uz) ^ 2)
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) herr 2
      nlinarith only [h1, h2, sq_nonneg (dyadic B uH.1 - ux), sq_nonneg (dyadic B uH.2.1 - uy)]
    rw [← sq_abs] at this; nlinarith only [this, abs_nonneg (dyadic B uH.2.2 - uz), hδ0]
  have hux_le : |ux| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg uy, sq_nonneg uz])
  have huy_le : |uy| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg ux, sq_nonneg uz])
  have huz_le : |uz| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg ux, sq_nonneg uy])
  set nsqI := (fp3NormSqC B uH).val
  set rI := (fpSqrtC B nsqI).val
  have hnsq_nn : 0 ≤ nsqI := by
    simp only [nsqI, fp3NormSqC, fp3DotC, fpMulC_val, fpAddC_val, SynthComp.bind_val]
    have h1 : 0 ≤ (uH.1 * uH.1) / (2 : ℤ) ^ B := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
    have h2 : 0 ≤ (uH.2.1 * uH.2.1) / (2 : ℤ) ^ B := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
    have h3 : 0 ≤ (uH.2.2 * uH.2.2) / (2 : ℤ) ^ B := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
    omega
  have hr0_sq_le_r0 : r0 ^ 2 ≤ r0 := by nlinarith only [hr0, hr0_le1]
  have hδ_le_r : δ ≤ r := by linarith only [hsmall', hr0_sq_le_r0, hnorm', hεB0, hδ0]
  have hnsq_err : |dyadic B nsqI - r ^ 2| ≤ 3 * εB + 9 * r * δ := by
    have h1 : |dyadic B ((uH.1 * uH.1) / (2 : ℤ) ^ B) - dyadic B uH.1 * dyadic B uH.1| ≤ εB :=
      dyadic_mul_err B uH.1 uH.1
    have h2 : |dyadic B ((uH.2.1 * uH.2.1) / (2 : ℤ) ^ B) - dyadic B uH.2.1 * dyadic B uH.2.1| ≤ εB :=
      dyadic_mul_err B uH.2.1 uH.2.1
    have h3 : |dyadic B ((uH.2.2 * uH.2.2) / (2 : ℤ) ^ B) - dyadic B uH.2.2 * dyadic B uH.2.2| ≤ εB :=
      dyadic_mul_err B uH.2.2 uH.2.2
    have hnsq_fp : |dyadic B nsqI - (dyadic B uH.1 ^ 2 + dyadic B uH.2.1 ^ 2 + dyadic B uH.2.2 ^ 2)| ≤ 3 * εB := by
      have hdeq : dyadic B nsqI - (dyadic B uH.1 ^ 2 + dyadic B uH.2.1 ^ 2 + dyadic B uH.2.2 ^ 2) =
          (dyadic B ((uH.1 * uH.1) / (2 : ℤ) ^ B) - dyadic B uH.1 * dyadic B uH.1) +
          (dyadic B ((uH.2.1 * uH.2.1) / (2 : ℤ) ^ B) - dyadic B uH.2.1 * dyadic B uH.2.1) +
          (dyadic B ((uH.2.2 * uH.2.2) / (2 : ℤ) ^ B) - dyadic B uH.2.2 * dyadic B uH.2.2) := by
        simp only [nsqI, fp3NormSqC, fp3DotC, fpMulC, fpAddC, SynthComp.bind_val, dyadic_add]; ring
      rw [hdeq]
      exact (abs_add3_le _ _ _).trans (by linarith only [h1, h2, h3])
    have hsq_comp : ∀ (a b : ℝ), |a - b| ≤ δ → |b| ≤ r → |a ^ 2 - b ^ 2| ≤ 3 * r * δ := fun a b hab hb => by
      have hfac : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
      have hab_sum : |a + b| ≤ 3 * r := by
        have : a + b = (a - b) + 2 * b := by ring
        rw [this]
        exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hab, hb, hδ_le_r])
      rw [hfac, abs_mul]
      have hprod := mul_le_mul hab hab_sum (abs_nonneg _) hδ0
      linarith only [hprod]
    have hsq_diff : |(dyadic B uH.1 ^ 2 + dyadic B uH.2.1 ^ 2 + dyadic B uH.2.2 ^ 2) - r ^ 2| ≤ 9 * r * δ := by
      rw [hr_sq]
      have hsplit : (dyadic B uH.1 ^ 2 + dyadic B uH.2.1 ^ 2 + dyadic B uH.2.2 ^ 2) -
          (ux ^ 2 + uy ^ 2 + uz ^ 2) =
          (dyadic B uH.1 ^ 2 - ux ^ 2) + (dyadic B uH.2.1 ^ 2 - uy ^ 2) + (dyadic B uH.2.2 ^ 2 - uz ^ 2) := by ring
      rw [hsplit]
      exact (abs_add3_le _ _ _).trans (by
        linarith only [hsq_comp _ _ hcx hux_le, hsq_comp _ _ hcy huy_le, hsq_comp _ _ hcz huz_le])
    have htri : dyadic B nsqI - r ^ 2 =
        (dyadic B nsqI - (dyadic B uH.1 ^ 2 + dyadic B uH.2.1 ^ 2 + dyadic B uH.2.2 ^ 2)) +
        ((dyadic B uH.1 ^ 2 + dyadic B uH.2.1 ^ 2 + dyadic B uH.2.2 ^ 2) - r ^ 2) := by ring
    rw [htri]; exact (abs_add_le _ _).trans (by linarith only [hnsq_fp, hsq_diff])
  have hrI_err : |dyadic B rI - r| ≤ 9 * δ + 7 * εB / r := by
    have hsq1 : |dyadic B rI - Real.sqrt (dyadic B nsqI)| ≤ εB := dyadic_sqrt_err B nsqI hnsq_nn
    have hlip := abs_sqrt_sub_le (a := r ^ 2) (b := dyadic B nsqI) (by positivity)
      ((dyadic_nonneg_iff B nsqI).mpr hnsq_nn)
    rw [Real.sqrt_sq hr_pos.le, abs_sub_comm (r ^ 2)] at hlip
    have hdiv : |dyadic B nsqI - r ^ 2| / r ≤ 9 * δ + 3 * εB / r := by
      calc |dyadic B nsqI - r ^ 2| / r ≤ (3 * εB + 9 * r * δ) / r :=
            div_le_div_of_nonneg_right hnsq_err hr_pos.le
        _ = 9 * δ + 3 * εB / r := by field_simp [hr_pos.ne']; ring
    have h1_le : εB ≤ 4 * εB / r := by
      rw [le_div_iff₀ hr_pos]; nlinarith only [hbound', hεB0]
    have htri : dyadic B rI - r = (dyadic B rI - Real.sqrt (dyadic B nsqI)) +
        (Real.sqrt (dyadic B nsqI) - r) := by ring
    rw [htri]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm (Real.sqrt (dyadic B nsqI)) r]
    have h7 : 4 * εB / r + 3 * εB / r = 7 * εB / r := by ring
    linarith only [hsq1, hlip, hdiv, h1_le, h7]
  have hrI_lo : r / 2 ≤ dyadic B rI := by
    have h9 : 9 * δ ≤ r / 4 := by linarith only [hsmall', hr0_sq_le_r0, hnorm', hεB0, hδ0]
    have h7 : 7 * εB / r ≤ r / 4 := by
      rw [div_le_iff₀ hr_pos]
      have hr2 : r0 ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr0.le hnorm' 2
      nlinarith only [hsmall', hr2, hδ0]
    linarith only [(abs_le.mp hrI_err).1, h9, h7]
  have hrI_pos : 0 < dyadic B rI := by linarith only [hrI_lo, hr_pos]
  have hrI_ne : rI ≠ 0 := by intro h0; rw [h0, dyadic_zero] at hrI_pos; linarith
  have hcomp_err : ∀ (aI : ℤ) (a : ℝ), |dyadic B aI - a| ≤ δ → |a| ≤ r →
      |dyadic B (fpDivC B aI rI).val - a / r| ≤ 32 * (δ + εB) / r0 ^ 2 := fun aI a ha har => by
    have hdiv0 : (fpDivC B aI rI).val = (aI * (2 : ℤ) ^ B) / rI := by simp [fpDivC, hrI_ne]
    rw [hdiv0]
    have hd1 : |dyadic B ((aI * (2 : ℤ) ^ B) / rI) - dyadic B aI / dyadic B rI| ≤ εB :=
      dyadic_div_err B aI rI hrI_ne
    have hd2 := abs_div_sub_div_le (x := dyadic B aI) (y := a) (r := dyadic B rI) (s := r) hrI_pos hr_pos
    have htri : dyadic B ((aI * (2 : ℤ) ^ B) / rI) - a / r =
        (dyadic B ((aI * (2 : ℤ) ^ B) / rI) - dyadic B aI / dyadic B rI) +
        (dyadic B aI / dyadic B rI - a / r) := by ring
    rw [htri]
    have ht1 : |dyadic B aI - a| / dyadic B rI ≤ 2 * δ / r := by
      calc _ ≤ δ / (r / 2) := div_le_div₀ hδ0 ha (by linarith only [hr_pos]) hrI_lo
        _ = 2 * δ / r := by ring
    have ht2 : |a| * |dyadic B rI - r| / (dyadic B rI * r) ≤ 18 * δ / r + 14 * εB / r ^ 2 := by
      have hnum : |a| * |dyadic B rI - r| ≤ r * (9 * δ + 7 * εB / r) :=
        mul_le_mul har hrI_err (abs_nonneg _) hr_pos.le
      have hden : r ^ 2 / 2 ≤ dyadic B rI * r := by nlinarith only [hrI_lo, hr_pos]
      calc |a| * |dyadic B rI - r| / (dyadic B rI * r)
          ≤ (r * (9 * δ + 7 * εB / r)) / (r ^ 2 / 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 18 * δ / r + 14 * εB / r ^ 2 := by field_simp [hr_pos.ne']; ring
    have hr0_r : r0 ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr0.le hnorm' 2
    have hr0_sq_le1 : r0 ^ 2 ≤ 1 := by nlinarith only [hr0, hr0_le1]
    have hinv_r : 1 / r ≤ 1 / r0 ^ 2 := by
      rw [div_le_div_iff₀ hr_pos (by positivity)]; nlinarith only [hnorm', hr0, hr0_le1]
    have hinv_r2 : 1 / r ^ 2 ≤ 1 / r0 ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hr0_r
    have h_εB : εB ≤ εB / r0 ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hr0_sq_le1, hεB0]
    have h_δr : 20 * δ / r ≤ 20 * (δ / r0 ^ 2) := by
      have : 20 * δ * (1 / r) ≤ 20 * δ * (1 / r0 ^ 2) :=
        mul_le_mul_of_nonneg_left hinv_r (by linarith only [hδ0])
      calc 20 * δ / r = 20 * δ * (1 / r) := by ring
        _ ≤ 20 * δ * (1 / r0 ^ 2) := this
        _ = 20 * (δ / r0 ^ 2) := by ring
    have h_εr2 : 14 * εB / r ^ 2 ≤ 14 * (εB / r0 ^ 2) := by
      have : 14 * εB * (1 / r ^ 2) ≤ 14 * εB * (1 / r0 ^ 2) :=
        mul_le_mul_of_nonneg_left hinv_r2 (by positivity)
      calc 14 * εB / r ^ 2 = 14 * εB * (1 / r ^ 2) := by ring
        _ ≤ 14 * εB * (1 / r0 ^ 2) := this
        _ = 14 * (εB / r0 ^ 2) := by ring
    refine (abs_add_le _ _).trans ?_
    have hsum : εB + (2 * δ / r + (18 * δ / r + 14 * εB / r ^ 2)) ≤ 32 * (δ + εB) / r0 ^ 2 := by
      have h20 : 2 * δ / r + 18 * δ / r = 20 * δ / r := by ring
      have h32 : 32 * (δ + εB) / r0 ^ 2 = 32 * (δ / r0 ^ 2) + 32 * (εB / r0 ^ 2) := by ring
      have hδpos : 0 ≤ δ / r0 ^ 2 := div_nonneg hδ0 (by positivity)
      have hεpos : 0 ≤ εB / r0 ^ 2 := div_nonneg hεB0.le (by positivity)
      linarith only [h20, h32, h_εB, h_δr, h_εr2, hδpos, hεpos]
    linarith only [hd1, hd2, ht1, ht2, hsum]
  refine (fqNorm_le_sum_abs _).trans ?_
  have hx := hcomp_err uH.1 ux hcx hux_le
  have hy := hcomp_err uH.2.1 uy hcy huy_le
  have hz := hcomp_err uH.2.2 uz hcz huz_le
  simp only [fp3NormalizeQuatC, SynthComp.bind_val, SynthComp.pure_val, fqSub, decodeFPQ,
    dyadic_zero, sub_self, abs_zero, zero_add]
  have hnn : 0 ≤ (δ + εB) / r0 ^ 2 := div_nonneg (by linarith only [hδ0, hεB0]) (by positivity)
  have h32 : 32 * (δ + εB) / r0 ^ 2 = 32 * ((δ + εB) / r0 ^ 2) := by ring
  have h128 : 128 * (δ + εB) / r0 ^ 2 = 128 * ((δ + εB) / r0 ^ 2) := by ring
  change |dyadic B (fpDivC B uH.1 rI).val - ux / r| +
    |dyadic B (fpDivC B uH.2.1 rI).val - uy / r| +
    |dyadic B (fpDivC B uH.2.2 rI).val - uz / r| ≤ 128 * (δ + εB) / r0 ^ 2
  linarith only [hx, hy, hz, hnn, h32, h128]

private lemma quat_conj_bisector_exact (ux uy uz vx vy vz : ℝ)
    (hlen : ux ^ 2 + uy ^ 2 + uz ^ 2 = vx ^ 2 + vy ^ 2 + vz ^ 2)
    (hpos : 0 < (ux + vx) ^ 2 + (uy + vy) ^ 2 + (uz + vz) ^ 2) :
    let r := Real.sqrt ((ux + vx) ^ 2 + (uy + vy) ^ 2 + (uz + vz) ^ 2)
    let S : FQuat := ⟨0, (ux + vx) / r, (uy + vy) / r, (uz + vz) / r⟩
    fqNormSq S = 1 ∧ fqMul (fqMul S ⟨0, ux, uy, uz⟩) (fqConj S) = ⟨0, vx, vy, vz⟩ := by
  set r := Real.sqrt ((ux + vx) ^ 2 + (uy + vy) ^ 2 + (uz + vz) ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = (ux + vx) ^ 2 + (uy + vy) ^ 2 + (uz + vz) ^ 2 := Real.sq_sqrt hpos.le
  refine ⟨by dsimp only [fqNormSq]; field_simp [hr_pos.ne']; linarith only [hr2], ?_⟩
  ext <;> dsimp only [fqMul, fqConj] <;> field_simp [hr_pos.ne']
  · ring
  · linear_combination -vx * hr2 + (ux + vx) * hlen
  · linear_combination -vy * hr2 + (uy + vy) * hlen
  · linear_combination -vz * hr2 + (uz + vz) * hlen

private lemma quat_conj_orth_flip (ux uy uz wx wy wz : ℝ)
    (horth : ux * wx + uy * wy + uz * wz = 0)
    (hpos : 0 < wx ^ 2 + wy ^ 2 + wz ^ 2) :
    let r := Real.sqrt (wx ^ 2 + wy ^ 2 + wz ^ 2)
    let S : FQuat := ⟨0, wx / r, wy / r, wz / r⟩
    fqNormSq S = 1 ∧ fqMul (fqMul S ⟨0, ux, uy, uz⟩) (fqConj S) = ⟨0, -ux, -uy, -uz⟩ := by
  set r := Real.sqrt (wx ^ 2 + wy ^ 2 + wz ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = wx ^ 2 + wy ^ 2 + wz ^ 2 := Real.sq_sqrt hpos.le
  refine ⟨by dsimp only [fqNormSq]; field_simp [hr_pos.ne']; linarith only [hr2], ?_⟩
  ext <;> dsimp only [fqMul, fqConj] <;> field_simp [hr_pos.ne']
  · ring
  · linear_combination ux * hr2 + 2 * wx * horth
  · linear_combination uy * hr2 + 2 * wy * horth
  · linear_combination uz * hr2 + 2 * wz * horth

private lemma fpBisectorConjC_val_dir (B : ℕ) (u v : FP3)
    (h : (fp3NormSqC B u).val ≤ (fp3NormSqC B (fp3AddC B u v).val).val) :
    (fpBisectorConjC B u v).val = (fp3NormalizeQuatC B (fp3AddC B u v).val).val := by
  unfold fpBisectorConjC
  simp only [SynthComp.bind_val, fpCmpLeC_val, decide_eq_true h, ↓reduceIte]

private lemma fpBisectorConjC_val_x (B : ℕ) (u v : FP3)
    (hdir : ¬((fp3NormSqC B u).val ≤ (fp3NormSqC B (fp3AddC B u v).val).val))
    (hxy : (fpMulC B u.1 u.1).val ≤ (fpMulC B u.2.1 u.2.1).val)
    (hxz : (fpMulC B u.1 u.1).val ≤ (fpMulC B u.2.2 u.2.2).val) :
    (fpBisectorConjC B u v).val =
      (fpqMulC B (fp3NormalizeQuatC B (fp3SubC B v u).val).val
        (fp3NormalizeQuatC B ((0 : ℤ), u.2.2, -u.2.1)).val).val := by
  unfold fpBisectorConjC
  simp only [SynthComp.bind_val, SynthComp.pure_val, fpCmpLeC_val, fpNegC_val,
    decide_eq_false hdir, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true hxy, decide_eq_true hxz, Bool.and_self]

private lemma fpBisectorConjC_val_y (B : ℕ) (u v : FP3)
    (hdir : ¬((fp3NormSqC B u).val ≤ (fp3NormSqC B (fp3AddC B u v).val).val))
    (hnotx : ¬((fpMulC B u.1 u.1).val ≤ (fpMulC B u.2.1 u.2.1).val ∧
      (fpMulC B u.1 u.1).val ≤ (fpMulC B u.2.2 u.2.2).val))
    (hyz : (fpMulC B u.2.1 u.2.1).val ≤ (fpMulC B u.2.2 u.2.2).val) :
    (fpBisectorConjC B u v).val =
      (fpqMulC B (fp3NormalizeQuatC B (fp3SubC B v u).val).val
        (fp3NormalizeQuatC B (-u.2.2, (0 : ℤ), u.1)).val).val := by
  have hcond : (decide ((fpMulC B u.1 u.1).val ≤ (fpMulC B u.2.1 u.2.1).val) &&
      decide ((fpMulC B u.1 u.1).val ≤ (fpMulC B u.2.2 u.2.2).val)) = false := by
    rw [Bool.and_eq_false_iff]; by_cases h1 : (fpMulC B u.1 u.1).val ≤ (fpMulC B u.2.1 u.2.1).val
    · right; exact decide_eq_false (fun h2 => hnotx ⟨h1, h2⟩)
    · left; exact decide_eq_false h1
  unfold fpBisectorConjC
  simp only [SynthComp.bind_val, SynthComp.pure_val, fpCmpLeC_val, fpNegC_val,
    decide_eq_false hdir, Bool.false_eq_true, ↓reduceIte, hcond, decide_eq_true hyz]

private lemma fpBisectorConjC_val_z (B : ℕ) (u v : FP3)
    (hdir : ¬((fp3NormSqC B u).val ≤ (fp3NormSqC B (fp3AddC B u v).val).val))
    (hnotx : ¬((fpMulC B u.1 u.1).val ≤ (fpMulC B u.2.1 u.2.1).val ∧
      (fpMulC B u.1 u.1).val ≤ (fpMulC B u.2.2 u.2.2).val))
    (hnoty : ¬((fpMulC B u.2.1 u.2.1).val ≤ (fpMulC B u.2.2 u.2.2).val)) :
    (fpBisectorConjC B u v).val =
      (fpqMulC B (fp3NormalizeQuatC B (fp3SubC B v u).val).val
        (fp3NormalizeQuatC B (u.2.1, -u.1, (0 : ℤ))).val).val := by
  have hcond : (decide ((fpMulC B u.1 u.1).val ≤ (fpMulC B u.2.1 u.2.1).val) &&
      decide ((fpMulC B u.1 u.1).val ≤ (fpMulC B u.2.2 u.2.2).val)) = false := by
    rw [Bool.and_eq_false_iff]; by_cases h1 : (fpMulC B u.1 u.1).val ≤ (fpMulC B u.2.1 u.2.1).val
    · right; exact decide_eq_false (fun h2 => hnotx ⟨h1, h2⟩)
    · left; exact decide_eq_false h1
  unfold fpBisectorConjC
  simp only [SynthComp.bind_val, SynthComp.pure_val, fpCmpLeC_val, fpNegC_val,
    decide_eq_false hdir, Bool.false_eq_true, ↓reduceIte, hcond, decide_eq_false hnoty]

private lemma fpBisectorConjC_spec {B : ℕ} {uH vH : FP3} {ux uy uz vx vy vz r0 δ : ℝ}
    (hr0 : 0 < r0) (hr0_le1 : r0 ≤ 1) (hδ0 : 0 ≤ δ)
    (hlen : ux ^ 2 + uy ^ 2 + uz ^ 2 = vx ^ 2 + vy ^ 2 + vz ^ 2)
    (hnorm : r0 ≤ Real.sqrt (ux ^ 2 + uy ^ 2 + uz ^ 2))
    (hbound : Real.sqrt (ux ^ 2 + uy ^ 2 + uz ^ 2) ≤ 2)
    (hu_err : Real.sqrt ((dyadic B uH.1 - ux) ^ 2 + (dyadic B uH.2.1 - uy) ^ 2 +
        (dyadic B uH.2.2 - uz) ^ 2) ≤ δ)
    (hv_err : Real.sqrt ((dyadic B vH.1 - vx) ^ 2 + (dyadic B vH.2.1 - vy) ^ 2 +
        (dyadic B vH.2.2 - vz) ^ 2) ≤ δ)
    (hsmall : δ + (2 : ℝ) ^ (-(B : ℝ)) ≤ r0 ^ 2 / 1024) :
    ∃ S : FQuat,
      fqNormSq S = 1 ∧
      fqMul (fqMul S ⟨0, ux, uy, uz⟩) (fqConj S) = ⟨0, vx, vy, vz⟩ ∧
      fqDist (decodeFPQ B (fpBisectorConjC B uH vH).val) S ≤
        4096 * (δ + (2 : ℝ) ^ (-(B : ℝ))) / r0 ^ 2 := by
  set εB : ℝ := (2 : ℝ) ^ (-(B : ℝ))
  have hsmall' : δ + εB ≤ r0 ^ 2 / 1024 := hsmall
  have hεB0 : 0 < εB := two_rpow_neg_pos B
  set r := Real.sqrt (ux ^ 2 + uy ^ 2 + uz ^ 2)
  have hnorm' : r0 ≤ r := hnorm
  have hbound' : r ≤ 2 := hbound
  have hr_pos : 0 < r := lt_of_lt_of_le hr0 hnorm'
  have hr_sq : r ^ 2 = ux ^ 2 + uy ^ 2 + uz ^ 2 := Real.sq_sqrt (by positivity)
  have hr0_sq_le1 : r0 ^ 2 ≤ 1 := by nlinarith only [hr0, hr0_le1]
  have hcomp_err : ∀ (pH : FP3) (px py pz : ℝ),
      Real.sqrt ((dyadic B pH.1 - px) ^ 2 + (dyadic B pH.2.1 - py) ^ 2 + (dyadic B pH.2.2 - pz) ^ 2) ≤ δ →
      |dyadic B pH.1 - px| ≤ δ ∧ |dyadic B pH.2.1 - py| ≤ δ ∧ |dyadic B pH.2.2 - pz| ≤ δ := by
    intro pH px py pz h
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    refine ⟨?_, ?_, ?_⟩ <;>
      · rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt (by nlinarith only [hsq, sq_nonneg (dyadic B pH.1 - px), sq_nonneg (dyadic B pH.2.1 - py), sq_nonneg (dyadic B pH.2.2 - pz)])).trans_eq (Real.sqrt_sq hδ0)
  have huc := hcomp_err uH ux uy uz hu_err
  have hvc := hcomp_err vH vx vy vz hv_err
  have hfp3_normSq_err : ∀ (pH : FP3) (px py pz ρ : ℝ),
      |dyadic B pH.1 - px| ≤ ρ → |dyadic B pH.2.1 - py| ≤ ρ → |dyadic B pH.2.2 - pz| ≤ ρ →
      0 ≤ ρ → ρ ≤ 1 → |px| ≤ 4 → |py| ≤ 4 → |pz| ≤ 4 →
      |dyadic B (fp3NormSqC B pH).val - (px ^ 2 + py ^ 2 + pz ^ 2)| ≤ 3 * εB + 27 * ρ := by
    intro pH px py pz ρ h1 h2 h3 hρ0 hρ1 hx4 hy4 hz4
    have hm1 : |dyadic B ((pH.1 * pH.1) / (2 : ℤ) ^ B) - dyadic B pH.1 * dyadic B pH.1| ≤ εB :=
      dyadic_mul_err B pH.1 pH.1
    have hm2 : |dyadic B ((pH.2.1 * pH.2.1) / (2 : ℤ) ^ B) - dyadic B pH.2.1 * dyadic B pH.2.1| ≤ εB :=
      dyadic_mul_err B pH.2.1 pH.2.1
    have hm3 : |dyadic B ((pH.2.2 * pH.2.2) / (2 : ℤ) ^ B) - dyadic B pH.2.2 * dyadic B pH.2.2| ≤ εB :=
      dyadic_mul_err B pH.2.2 pH.2.2
    have hfp : |dyadic B (fp3NormSqC B pH).val - (dyadic B pH.1 ^ 2 + dyadic B pH.2.1 ^ 2 + dyadic B pH.2.2 ^ 2)| ≤ 3 * εB := by
      have hdeq : dyadic B (fp3NormSqC B pH).val - (dyadic B pH.1 ^ 2 + dyadic B pH.2.1 ^ 2 + dyadic B pH.2.2 ^ 2) =
          (dyadic B ((pH.1 * pH.1) / (2 : ℤ) ^ B) - dyadic B pH.1 * dyadic B pH.1) +
          (dyadic B ((pH.2.1 * pH.2.1) / (2 : ℤ) ^ B) - dyadic B pH.2.1 * dyadic B pH.2.1) +
          (dyadic B ((pH.2.2 * pH.2.2) / (2 : ℤ) ^ B) - dyadic B pH.2.2 * dyadic B pH.2.2) := by
        simp only [fp3NormSqC, fp3DotC, fpMulC, fpAddC, SynthComp.bind_val, dyadic_add]; ring
      rw [hdeq]
      exact (abs_add3_le _ _ _).trans (by linarith only [hm1, hm2, hm3])
    have hsq_c : ∀ (a b : ℝ), |a - b| ≤ ρ → |b| ≤ 4 → |a ^ 2 - b ^ 2| ≤ 9 * ρ := fun a b hab hb => by
      have hfac : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
      have hsum : |a + b| ≤ 9 := by
        have : a + b = (a - b) + 2 * b := by ring
        rw [this]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hab, hb, hρ1])
      rw [hfac, abs_mul]
      have hprod := mul_le_mul hab hsum (abs_nonneg _) hρ0
      linarith only [hprod]
    have hdiff : |(dyadic B pH.1 ^ 2 + dyadic B pH.2.1 ^ 2 + dyadic B pH.2.2 ^ 2) - (px ^ 2 + py ^ 2 + pz ^ 2)| ≤ 27 * ρ := by
      have hsp : (dyadic B pH.1 ^ 2 + dyadic B pH.2.1 ^ 2 + dyadic B pH.2.2 ^ 2) - (px ^ 2 + py ^ 2 + pz ^ 2) =
          (dyadic B pH.1 ^ 2 - px ^ 2) + (dyadic B pH.2.1 ^ 2 - py ^ 2) + (dyadic B pH.2.2 ^ 2 - pz ^ 2) := by ring
      rw [hsp]
      exact (abs_add3_le _ _ _).trans (by linarith only [hsq_c _ _ h1 hx4, hsq_c _ _ h2 hy4, hsq_c _ _ h3 hz4])
    have htri : dyadic B (fp3NormSqC B pH).val - (px ^ 2 + py ^ 2 + pz ^ 2) =
        (dyadic B (fp3NormSqC B pH).val - (dyadic B pH.1 ^ 2 + dyadic B pH.2.1 ^ 2 + dyadic B pH.2.2 ^ 2)) +
        ((dyadic B pH.1 ^ 2 + dyadic B pH.2.1 ^ 2 + dyadic B pH.2.2 ^ 2) - (px ^ 2 + py ^ 2 + pz ^ 2)) := by ring
    rw [htri]; exact (abs_add_le _ _).trans (by linarith only [hfp, hdiff])
  have hr2_le : ux ^ 2 + uy ^ 2 + uz ^ 2 ≤ 4 := by nlinarith only [hr_sq, hbound', hr_pos]
  have hu_abs : |ux| ≤ 2 ∧ |uy| ≤ 2 ∧ |uz| ≤ 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> · rw [abs_le]; constructor <;> nlinarith only [hr2_le, sq_nonneg ux, sq_nonneg uy, sq_nonneg uz]
  have hv_abs : |vx| ≤ 2 ∧ |vy| ≤ 2 ∧ |vz| ≤ 2 := by
    have hsq2 : vx ^ 2 + vy ^ 2 + vz ^ 2 ≤ 4 := by linarith only [hr2_le, hlen]
    refine ⟨?_, ?_, ?_⟩ <;> · rw [abs_le]; constructor <;> nlinarith only [hsq2, sq_nonneg vx, sq_nonneg vy, sq_nonneg vz]
  set sH : FP3 := (fp3AddC B uH vH).val
  set uSqI : ℤ := (fp3NormSqC B uH).val
  set sSqI : ℤ := (fp3NormSqC B sH).val
  have hs_comp : |dyadic B sH.1 - (ux + vx)| ≤ 2 * δ ∧ |dyadic B sH.2.1 - (uy + vy)| ≤ 2 * δ ∧
      |dyadic B sH.2.2 - (uz + vz)| ≤ 2 * δ := by
    simp only [sH, fp3AddC, fpAddC, SynthComp.bind_val, SynthComp.pure_val, dyadic_add]
    refine ⟨?_, ?_, ?_⟩
    · rw [show dyadic B uH.1 + dyadic B vH.1 - (ux + vx) = (dyadic B uH.1 - ux) + (dyadic B vH.1 - vx) by ring]
      exact (abs_add_le _ _).trans (by linarith only [huc.1, hvc.1])
    · rw [show dyadic B uH.2.1 + dyadic B vH.2.1 - (uy + vy) = (dyadic B uH.2.1 - uy) + (dyadic B vH.2.1 - vy) by ring]
      exact (abs_add_le _ _).trans (by linarith only [huc.2.1, hvc.2.1])
    · rw [show dyadic B uH.2.2 + dyadic B vH.2.2 - (uz + vz) = (dyadic B uH.2.2 - uz) + (dyadic B vH.2.2 - vz) by ring]
      exact (abs_add_le _ _).trans (by linarith only [huc.2.2, hvc.2.2])
  have hs_err3 : Real.sqrt ((dyadic B sH.1 - (ux + vx)) ^ 2 + (dyadic B sH.2.1 - (uy + vy)) ^ 2 +
      (dyadic B sH.2.2 - (uz + vz)) ^ 2) ≤ 4 * δ := by
    have hsq : (dyadic B sH.1 - (ux + vx)) ^ 2 + (dyadic B sH.2.1 - (uy + vy)) ^ 2 +
        (dyadic B sH.2.2 - (uz + vz)) ^ 2 ≤ (4 * δ) ^ 2 := by
      have h1 : (dyadic B sH.1 - (ux + vx)) ^ 2 ≤ (2 * δ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs_comp.1 2
      have h2 : (dyadic B sH.2.1 - (uy + vy)) ^ 2 ≤ (2 * δ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs_comp.2.1 2
      have h3 : (dyadic B sH.2.2 - (uz + vz)) ^ 2 ≤ (2 * δ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs_comp.2.2 2
      nlinarith only [h1, h2, h3, sq_nonneg δ]
    calc _ ≤ Real.sqrt ((4 * δ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 4 * δ := Real.sqrt_sq (by linarith only [hδ0])
  have huSq_err := hfp3_normSq_err uH ux uy uz δ huc.1 huc.2.1 huc.2.2 hδ0
    (by linarith only [hsmall', hr0_sq_le1, hεB0]) (by linarith only [hu_abs.1])
    (by linarith only [hu_abs.2.1]) (by linarith only [hu_abs.2.2])
  have hsSq_err := hfp3_normSq_err sH (ux + vx) (uy + vy) (uz + vz) (2 * δ) hs_comp.1 hs_comp.2.1 hs_comp.2.2
    (by linarith only [hδ0]) (by linarith only [hsmall', hr0_sq_le1, hεB0])
    (by exact (abs_add_le _ _).trans (by linarith only [hu_abs.1, hv_abs.1]))
    (by exact (abs_add_le _ _).trans (by linarith only [hu_abs.2.1, hv_abs.2.1]))
    (by exact (abs_add_le _ _).trans (by linarith only [hu_abs.2.2, hv_abs.2.2]))
  by_cases hdir : uSqI ≤ sSqI
  · have hle_d : dyadic B uSqI ≤ dyadic B sSqI := (dyadic_le_iff B uSqI sSqI).mpr hdir
    have hsum_sq_lo : (r0 / 2) ^ 2 ≤ (ux + vx) ^ 2 + (uy + vy) ^ 2 + (uz + vz) ^ 2 := by
      have hr2 : r0 ^ 2 ≤ ux ^ 2 + uy ^ 2 + uz ^ 2 := by
        rw [← hr_sq]; exact pow_le_pow_left₀ hr0.le hnorm' 2
      have hsub : (r0 / 2) ^ 2 = r0 ^ 2 / 4 := by ring
      linarith only [hle_d, (abs_le.mp huSq_err).1, (abs_le.mp hsSq_err).2, hr2, hsmall', hsub, hδ0, hεB0]
    have hsum_pos : 0 < (ux + vx) ^ 2 + (uy + vy) ^ 2 + (uz + vz) ^ 2 := by
      have : (0 : ℝ) < (r0 / 2) ^ 2 := by positivity
      linarith only [this, hsum_sq_lo]
    have hsum_lo : r0 / 2 ≤ Real.sqrt ((ux + vx) ^ 2 + (uy + vy) ^ 2 + (uz + vz) ^ 2) := by
      calc r0 / 2 = Real.sqrt ((r0 / 2) ^ 2) := (Real.sqrt_sq (by linarith only [hr0])).symm
        _ ≤ _ := Real.sqrt_le_sqrt hsum_sq_lo
    have hsum_hi : Real.sqrt ((ux + vx) ^ 2 + (uy + vy) ^ 2 + (uz + vz) ^ 2) ≤ 4 := by
      have hsq : (ux + vx) ^ 2 + (uy + vy) ^ 2 + (uz + vz) ^ 2 ≤ 16 := by
        have h2 : vx ^ 2 + vy ^ 2 + vz ^ 2 ≤ 4 := by linarith only [hr2_le, hlen]
        nlinarith only [hr2_le, h2, sq_nonneg (ux - vx), sq_nonneg (uy - vy), sq_nonneg (uz - vz)]
      calc _ ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt (by linarith only [hsq])
        _ = 4 := Real.sqrt_sq (by norm_num)
    have hnorm_res := decodeFP3_norm_normalize_err (B := B) (uH := sH) (ux := ux + vx)
      (uy := uy + vy) (uz := uz + vz) (r0 := r0 / 2) (δ := 4 * δ)
      (by linarith only [hr0]) (by linarith only [hr0_le1]) (by linarith only [hδ0])
      hsum_lo hsum_hi hs_err3 (by nlinarith only [hsmall', hδ0, hεB0])
    have hexact := quat_conj_bisector_exact ux uy uz vx vy vz hlen hsum_pos
    refine ⟨_, hexact.1, hexact.2, ?_⟩
    rw [fpBisectorConjC_val_dir B uH vH hdir]
    refine hnorm_res.2.trans ?_
    have h1 : 128 * (4 * δ + εB) / (r0 / 2) ^ 2 = (2048 * δ + 512 * εB) / r0 ^ 2 := by
      field_simp [hr0.ne']; ring
    change 128 * (4 * δ + εB) / (r0 / 2) ^ 2 ≤ 4096 * (δ + εB) / r0 ^ 2
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith only [hδ0, hεB0]) (by positivity)
  · have hlt_d : dyadic B sSqI < dyadic B uSqI := by
      have : ¬(dyadic B uSqI ≤ dyadic B sSqI) := fun h => hdir ((dyadic_le_iff B uSqI sSqI).mp h)
      linarith
    have hdiff_sq_lo : r0 ^ 2 ≤ (vx - ux) ^ 2 + (vy - uy) ^ 2 + (vz - uz) ^ 2 := by
      have hr2 : r0 ^ 2 ≤ ux ^ 2 + uy ^ 2 + uz ^ 2 := by
        rw [← hr_sq]; exact pow_le_pow_left₀ hr0.le hnorm' 2
      have hpar : (ux + vx) ^ 2 + (uy + vy) ^ 2 + (uz + vz) ^ 2 +
          ((vx - ux) ^ 2 + (vy - uy) ^ 2 + (vz - uz) ^ 2) =
          2 * (ux ^ 2 + uy ^ 2 + uz ^ 2) + 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2) := by ring
      linarith only [hlt_d, (abs_le.mp huSq_err).2, (abs_le.mp hsSq_err).1, hr2, hlen, hpar, hsmall', hδ0, hεB0]
    have hdiff_pos : 0 < (-ux + vx) ^ 2 + (-uy + vy) ^ 2 + (-uz + vz) ^ 2 := by
      have : (-ux + vx) ^ 2 + (-uy + vy) ^ 2 + (-uz + vz) ^ 2 =
          (vx - ux) ^ 2 + (vy - uy) ^ 2 + (vz - uz) ^ 2 := by ring
      rw [this]; nlinarith only [hdiff_sq_lo, hr0]
    have hdiff_lo : r0 ≤ Real.sqrt ((-ux + vx) ^ 2 + (-uy + vy) ^ 2 + (-uz + vz) ^ 2) := by
      have : (-ux + vx) ^ 2 + (-uy + vy) ^ 2 + (-uz + vz) ^ 2 =
          (vx - ux) ^ 2 + (vy - uy) ^ 2 + (vz - uz) ^ 2 := by ring
      rw [this]
      calc r0 = Real.sqrt (r0 ^ 2) := (Real.sqrt_sq hr0.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt hdiff_sq_lo
    have hdiff_hi : Real.sqrt ((-ux + vx) ^ 2 + (-uy + vy) ^ 2 + (-uz + vz) ^ 2) ≤ 4 := by
      have hsq : (-ux + vx) ^ 2 + (-uy + vy) ^ 2 + (-uz + vz) ^ 2 ≤ 16 := by
        have h2 : vx ^ 2 + vy ^ 2 + vz ^ 2 ≤ 4 := by linarith only [hr2_le, hlen]
        nlinarith only [hr2_le, h2, sq_nonneg (ux + vx), sq_nonneg (uy + vy), sq_nonneg (uz + vz)]
      calc _ ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt (by linarith only [hsq])
        _ = 4 := Real.sqrt_sq (by norm_num)
    set w2H : FP3 := (fp3SubC B vH uH).val
    have hw2_err3 : Real.sqrt ((dyadic B w2H.1 - (-ux + vx)) ^ 2 +
        (dyadic B w2H.2.1 - (-uy + vy)) ^ 2 + (dyadic B w2H.2.2 - (-uz + vz)) ^ 2) ≤ 4 * δ := by
      have h1 : |dyadic B w2H.1 - (-ux + vx)| ≤ 2 * δ := by
        simp only [w2H, fp3SubC, fpSubC, SynthComp.bind_val, SynthComp.pure_val, dyadic_sub]
        rw [show dyadic B vH.1 - dyadic B uH.1 - (-ux + vx) = (dyadic B vH.1 - vx) - (dyadic B uH.1 - ux) by ring]
        exact (abs_sub _ _).trans (by linarith only [hvc.1, huc.1])
      have h2 : |dyadic B w2H.2.1 - (-uy + vy)| ≤ 2 * δ := by
        simp only [w2H, fp3SubC, fpSubC, SynthComp.bind_val, SynthComp.pure_val, dyadic_sub]
        rw [show dyadic B vH.2.1 - dyadic B uH.2.1 - (-uy + vy) = (dyadic B vH.2.1 - vy) - (dyadic B uH.2.1 - uy) by ring]
        exact (abs_sub _ _).trans (by linarith only [hvc.2.1, huc.2.1])
      have h3 : |dyadic B w2H.2.2 - (-uz + vz)| ≤ 2 * δ := by
        simp only [w2H, fp3SubC, fpSubC, SynthComp.bind_val, SynthComp.pure_val, dyadic_sub]
        rw [show dyadic B vH.2.2 - dyadic B uH.2.2 - (-uz + vz) = (dyadic B vH.2.2 - vz) - (dyadic B uH.2.2 - uz) by ring]
        exact (abs_sub _ _).trans (by linarith only [hvc.2.2, huc.2.2])
      have hsq : (dyadic B w2H.1 - (-ux + vx)) ^ 2 + (dyadic B w2H.2.1 - (-uy + vy)) ^ 2 +
          (dyadic B w2H.2.2 - (-uz + vz)) ^ 2 ≤ (4 * δ) ^ 2 := by
        have s1 : (dyadic B w2H.1 - (-ux + vx)) ^ 2 ≤ (2 * δ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have s2 : (dyadic B w2H.2.1 - (-uy + vy)) ^ 2 ≤ (2 * δ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        have s3 : (dyadic B w2H.2.2 - (-uz + vz)) ^ 2 ≤ (2 * δ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
        nlinarith only [s1, s2, s3, sq_nonneg δ]
      calc _ ≤ Real.sqrt ((4 * δ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 4 * δ := Real.sqrt_sq (by linarith only [hδ0])
    have hS2_norm := decodeFP3_norm_normalize_err (B := B) (uH := w2H) (ux := -ux + vx)
      (uy := -uy + vy) (uz := -uz + vz) (r0 := r0) (δ := 4 * δ)
      hr0 hr0_le1 (by linarith only [hδ0]) hdiff_lo hdiff_hi hw2_err3
      (by nlinarith only [hsmall', hδ0, hεB0])
    have hS2_exact := quat_conj_bisector_exact (-ux) (-uy) (-uz) vx vy vz
      (by linarith only [hlen]) hdiff_pos
    set r2 := Real.sqrt ((-ux + vx) ^ 2 + (-uy + vy) ^ 2 + (-uz + vz) ^ 2)
    let S2 : FQuat := ⟨0, (-ux + vx) / r2, (-uy + vy) / r2, (-uz + vz) / r2⟩
    set ux2 := (fpMulC B uH.1 uH.1).val
    set uy2 := (fpMulC B uH.2.1 uH.2.1).val
    set uz2 := (fpMulC B uH.2.2 uH.2.2).val
    have hsq_coord : ∀ (aI : ℤ) (a : ℝ), |dyadic B aI - a| ≤ δ → |a| ≤ 2 →
        |dyadic B (fpMulC B aI aI).val - a ^ 2| ≤ εB + 5 * δ := fun aI a ha ha2 => by
      have hm : |dyadic B ((aI * aI) / (2 : ℤ) ^ B) - dyadic B aI * dyadic B aI| ≤ εB :=
        dyadic_mul_err B aI aI
      have hfac : dyadic B aI ^ 2 - a ^ 2 = (dyadic B aI - a) * (dyadic B aI + a) := by ring
      have hsum : |dyadic B aI + a| ≤ 5 := by
        have : dyadic B aI + a = (dyadic B aI - a) + 2 * a := by ring
        rw [this]
        have hδ1 : δ ≤ 1 := by linarith only [hsmall', hr0_sq_le1, hεB0]
        exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [ha, ha2, hδ1])
      have hdiff : |dyadic B aI ^ 2 - a ^ 2| ≤ 5 * δ := by
        rw [hfac, abs_mul]; have := mul_le_mul ha hsum (abs_nonneg _) hδ0; linarith only [this]
      have htri : dyadic B (fpMulC B aI aI).val - a ^ 2 =
          (dyadic B ((aI * aI) / (2 : ℤ) ^ B) - dyadic B aI * dyadic B aI) + (dyadic B aI ^ 2 - a ^ 2) := by
        simp only [fpMulC]; ring
      rw [htri]; exact (abs_add_le _ _).trans (by linarith only [hm, hdiff])
    have hux2_err := hsq_coord uH.1 ux huc.1 hu_abs.1
    have huy2_err := hsq_coord uH.2.1 uy huc.2.1 hu_abs.2.1
    have huz2_err := hsq_coord uH.2.2 uz huc.2.2 hu_abs.2.2
    have hfinish : ∀ (w1H : FP3) (wx wy wz : ℝ),
        (fpBisectorConjC B uH vH).val =
          (fpqMulC B (fp3NormalizeQuatC B w2H).val (fp3NormalizeQuatC B w1H).val).val →
        ux * wx + uy * wy + uz * wz = 0 →
        (r0 / 2) ^ 2 ≤ wx ^ 2 + wy ^ 2 + wz ^ 2 →
        wx ^ 2 + wy ^ 2 + wz ^ 2 ≤ 4 →
        Real.sqrt ((dyadic B w1H.1 - wx) ^ 2 + (dyadic B w1H.2.1 - wy) ^ 2 +
          (dyadic B w1H.2.2 - wz) ^ 2) ≤ δ →
        ∃ S : FQuat, fqNormSq S = 1 ∧
          fqMul (fqMul S ⟨0, ux, uy, uz⟩) (fqConj S) = ⟨0, vx, vy, vz⟩ ∧
          fqDist (decodeFPQ B (fpBisectorConjC B uH vH).val) S ≤
            4096 * (δ + εB) / r0 ^ 2 := by
      intro w1H wx wy wz hval_eq horth hw_lo hw_hi hw_err
      have hw_pos : 0 < wx ^ 2 + wy ^ 2 + wz ^ 2 := by
        have hpos2 : (0 : ℝ) < (r0 / 2) ^ 2 := by positivity
        linarith only [hpos2, hw_lo]
      have hw_rlo : r0 / 2 ≤ Real.sqrt (wx ^ 2 + wy ^ 2 + wz ^ 2) := by
        calc r0 / 2 = Real.sqrt ((r0 / 2) ^ 2) := (Real.sqrt_sq (by linarith only [hr0])).symm
          _ ≤ _ := Real.sqrt_le_sqrt hw_lo
      have hw_rhi : Real.sqrt (wx ^ 2 + wy ^ 2 + wz ^ 2) ≤ 4 := by
        calc _ ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt (by linarith only [hw_hi])
          _ = 4 := Real.sqrt_sq (by norm_num)
      have hS1_norm := decodeFP3_norm_normalize_err (B := B) (uH := w1H) (ux := wx) (uy := wy)
        (uz := wz) (r0 := r0 / 2) (δ := δ) (by linarith only [hr0]) (by linarith only [hr0_le1])
        hδ0 hw_rlo hw_rhi hw_err (by nlinarith only [hsmall', hδ0, hεB0])
      have hS1_exact := quat_conj_orth_flip ux uy uz wx wy wz horth hw_pos
      set r1 := Real.sqrt (wx ^ 2 + wy ^ 2 + wz ^ 2)
      let S1 : FQuat := ⟨0, wx / r1, wy / r1, wz / r1⟩
      refine ⟨fqMul S2 S1, ?_, ?_, ?_⟩
      · rw [fqNormSq_mul, hS2_exact.1, hS1_exact.1, mul_one]
      · rw [fqConj_mul_rev]
        simp only [fqMul_assoc]
        rw [← fqMul_assoc ⟨0, ux, uy, uz⟩ (fqConj S1) (fqConj S2),
          ← fqMul_assoc S1 _ (fqConj S2), ← fqMul_assoc S1 ⟨0, ux, uy, uz⟩ (fqConj S1),
          hS1_exact.2, ← fqMul_assoc]
        exact hS2_exact.2
      · rw [hval_eq]
        set S2H := (fp3NormalizeQuatC B w2H).val
        set S1H := (fp3NormalizeQuatC B w1H).val
        have hm1 : fqDist (decodeFPQ B (fpqMulC B S2H S1H).val)
            (fqMul (decodeFPQ B S2H) (decodeFPQ B S1H)) ≤ 16 * εB :=
          decodeFPQ_mul_err B S2H S1H
        have hm2 := fqDist_mul_le_general S2 (decodeFPQ B S2H) S1 (decodeFPQ B S1H)
        rw [fqNorm_of_sq_one hS1_exact.1, one_mul] at hm2
        have hS2H_norm : fqNorm (decodeFPQ B S2H) ≤ 2 := by
          have h1 := fqNorm_sub_abs_le (decodeFPQ B S2H) S2
          rw [fqNorm_of_sq_one hS2_exact.1] at h1
          have h2 : 128 * (4 * δ + εB) / r0 ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith only [hsmall', hδ0, hεB0]
          have hS2_n : fqDist (decodeFPQ B S2H) S2 ≤ 128 * (4 * δ + εB) / r0 ^ 2 := hS2_norm.2
          linarith only [(abs_le.mp h1).2, hS2_n, h2]
        have htri := fqDist_triangle (decodeFPQ B (fpqMulC B S2H S1H).val)
          (fqMul (decodeFPQ B S2H) (decodeFPQ B S1H)) (fqMul S2 S1)
        have hS1_e : fqDist (decodeFPQ B S1H) S1 ≤ 512 * ((δ + εB) / r0 ^ 2) := by
          refine hS1_norm.2.trans ?_
          change 128 * (δ + εB) / (r0 / 2) ^ 2 ≤ _
          have : 128 * (δ + εB) / (r0 / 2) ^ 2 = 512 * ((δ + εB) / r0 ^ 2) := by
            field_simp [hr0.ne']; ring
          rw [this]
        have hS2_e : fqDist (decodeFPQ B S2H) S2 ≤ 512 * ((δ + εB) / r0 ^ 2) := by
          refine hS2_norm.2.trans ?_
          change 128 * (4 * δ + εB) / r0 ^ 2 ≤ 512 * ((δ + εB) / r0 ^ 2)
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by linarith only [hδ0, hεB0]) (by positivity)
        have hprod1 : fqNorm (decodeFPQ B S2H) * fqDist (decodeFPQ B S1H) S1 ≤
            2 * (512 * ((δ + εB) / r0 ^ 2)) :=
          mul_le_mul hS2H_norm hS1_e (fqDist_nonneg _ _) (by norm_num)
        have h16 : 16 * εB ≤ 16 * ((δ + εB) / r0 ^ 2) := by
          rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
          nlinarith only [hr0_sq_le1, hδ0, hεB0]
        have hnn : 0 ≤ (δ + εB) / r0 ^ 2 := div_nonneg (by linarith only [hδ0, hεB0]) (by positivity)
        have h4096 : 4096 * (δ + εB) / r0 ^ 2 = 4096 * ((δ + εB) / r0 ^ 2) := by ring
        rw [h4096]
        linarith only [htri, hm1, hm2, hprod1, hS2_e, h16, hnn]
    have hr2_ge : r0 ^ 2 ≤ ux ^ 2 + uy ^ 2 + uz ^ 2 := by
      rw [← hr_sq]; exact pow_le_pow_left₀ hr0.le hnorm' 2
    by_cases h1 : ux2 ≤ uy2 ∧ ux2 ≤ uz2
    · refine hfinish (0, uH.2.2, -uH.2.1) 0 uz (-uy)
        (fpBisectorConjC_val_x B uH vH hdir h1.1 h1.2)
        (by ring) ?_ (by nlinarith only [hr2_le, sq_nonneg ux]) ?_
      · have hxy : dyadic B ux2 ≤ dyadic B uy2 := (dyadic_le_iff B ux2 uy2).mpr h1.1
        have hxz : dyadic B ux2 ≤ dyadic B uz2 := (dyadic_le_iff B ux2 uz2).mpr h1.2
        have hux_le_y : ux ^ 2 ≤ uy ^ 2 + 2 * εB + 10 * δ := by
          linarith only [hxy, (abs_le.mp hux2_err).1, (abs_le.mp huy2_err).2]
        have hux_le_z : ux ^ 2 ≤ uz ^ 2 + 2 * εB + 10 * δ := by
          linarith only [hxz, (abs_le.mp hux2_err).1, (abs_le.mp huz2_err).2]
        nlinarith only [hr2_ge, hux_le_y, hux_le_z, hsmall', hδ0, hεB0]
      · refine (Real.sqrt_le_sqrt ?_).trans hu_err
        simp only [dyadic_zero, dyadic_neg, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_add]
        have : (-dyadic B uH.2.1 - -uy) ^ 2 = (dyadic B uH.2.1 - uy) ^ 2 := by ring
        rw [this]; nlinarith only [sq_nonneg (dyadic B uH.1 - ux)]
    · by_cases h2 : uy2 ≤ uz2
      · have hyx : uy2 ≤ ux2 := by omega
        refine hfinish (-uH.2.2, 0, uH.1) (-uz) 0 ux
          (fpBisectorConjC_val_y B uH vH hdir h1 h2)
          (by ring) ?_ (by nlinarith only [hr2_le, sq_nonneg uy]) ?_
        · have hyx_d : dyadic B uy2 ≤ dyadic B ux2 := (dyadic_le_iff B uy2 ux2).mpr hyx
          have hyz_d : dyadic B uy2 ≤ dyadic B uz2 := (dyadic_le_iff B uy2 uz2).mpr h2
          have huy_le_x : uy ^ 2 ≤ ux ^ 2 + 2 * εB + 10 * δ := by
            linarith only [hyx_d, (abs_le.mp huy2_err).1, (abs_le.mp hux2_err).2]
          have huy_le_z : uy ^ 2 ≤ uz ^ 2 + 2 * εB + 10 * δ := by
            linarith only [hyz_d, (abs_le.mp huy2_err).1, (abs_le.mp huz2_err).2]
          nlinarith only [hr2_ge, huy_le_x, huy_le_z, hsmall', hδ0, hεB0]
        · refine (Real.sqrt_le_sqrt ?_).trans hu_err
          simp only [dyadic_zero, dyadic_neg, sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero]
          have : (-dyadic B uH.2.2 - -uz) ^ 2 = (dyadic B uH.2.2 - uz) ^ 2 := by ring
          rw [this]; nlinarith only [sq_nonneg (dyadic B uH.2.1 - uy)]
      · have hzx : uz2 ≤ ux2 := by omega
        have hzy : uz2 ≤ uy2 := by omega
        refine hfinish (uH.2.1, -uH.1, 0) uy (-ux) 0
          (fpBisectorConjC_val_z B uH vH hdir h1 h2)
          (by ring) ?_ (by nlinarith only [hr2_le, sq_nonneg uz]) ?_
        · have hzx_d : dyadic B uz2 ≤ dyadic B ux2 := (dyadic_le_iff B uz2 ux2).mpr hzx
          have hzy_d : dyadic B uz2 ≤ dyadic B uy2 := (dyadic_le_iff B uz2 uy2).mpr hzy
          have huz_le_x : uz ^ 2 ≤ ux ^ 2 + 2 * εB + 10 * δ := by
            linarith only [hzx_d, (abs_le.mp huz2_err).1, (abs_le.mp hux2_err).2]
          have huz_le_y : uz ^ 2 ≤ uy ^ 2 + 2 * εB + 10 * δ := by
            linarith only [hzy_d, (abs_le.mp huz2_err).1, (abs_le.mp huy2_err).2]
          nlinarith only [hr2_ge, huz_le_x, huz_le_y, hsmall', hδ0, hεB0]
        · refine (Real.sqrt_le_sqrt ?_).trans hu_err
          simp only [dyadic_zero, dyadic_neg, sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero]
          have : (-dyadic B uH.1 - -ux) ^ 2 = (dyadic B uH.1 - ux) ^ 2 := by ring
          rw [this]; nlinarith only [sq_nonneg (dyadic B uH.2.2 - uz)]

private lemma fpqCommC_err {B : ℕ} {aH bH : FPQ} {a b : FQuat} {ε : ℝ}
    (ha : fqNormSq a = 1) (hb : fqNormSq b = 1) (hε0 : 0 ≤ ε)
    (haH : fqDist (decodeFPQ B aH) a ≤ ε) (hbH : fqDist (decodeFPQ B bH) b ≤ ε)
    (hsmall : ε + (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 64) :
    fqDist (decodeFPQ B (fpqCommC B aH bH).val) (fqComm a b) ≤
      12 * ε + 128 * (2 : ℝ) ^ (-(B : ℝ)) := by
  set εB : ℝ := (2 : ℝ) ^ (-(B : ℝ))
  have hsmall' : ε + εB ≤ 1 / 64 := hsmall
  have hεB0 : 0 < εB := two_rpow_neg_pos B
  have hmul_unit : ∀ (xH yH : FPQ) (x y : FQuat) (ex ey : ℝ),
      fqNormSq x = 1 → fqNormSq y = 1 → 0 ≤ ex → 0 ≤ ey → ex ≤ 1 / 4 →
      fqDist (decodeFPQ B xH) x ≤ ex → fqDist (decodeFPQ B yH) y ≤ ey →
      fqDist (decodeFPQ B (fpqMulC B xH yH).val) (fqMul x y) ≤
        ex + 2 * ey + 16 * εB := by
    intro xH yH x y ex ey hx hy hex0 hey0 hex4 hxH hyH
    have hm1 : fqDist (decodeFPQ B (fpqMulC B xH yH).val)
        (fqMul (decodeFPQ B xH) (decodeFPQ B yH)) ≤ 16 * εB := decodeFPQ_mul_err B xH yH
    have hm2 := fqDist_mul_le_general x (decodeFPQ B xH) y (decodeFPQ B yH)
    rw [fqNorm_of_sq_one hy, one_mul] at hm2
    have hxn : fqNorm (decodeFPQ B xH) ≤ 2 := by
      have h1 := fqNorm_sub_abs_le (decodeFPQ B xH) x
      rw [fqNorm_of_sq_one hx] at h1; linarith only [(abs_le.mp h1).2, hxH, hex4]
    have htri := fqDist_triangle (decodeFPQ B (fpqMulC B xH yH).val)
      (fqMul (decodeFPQ B xH) (decodeFPQ B yH)) (fqMul x y)
    have hp := mul_le_mul hxn hyH (fqDist_nonneg _ _) (by norm_num)
    linarith only [htri, hm1, hm2, hp, hxH]
  set abH := (fpqMulC B aH bH).val
  set acH := (fpqConjC B aH).val
  set bcH := (fpqConjC B bH).val
  set invH := (fpqMulC B acH bcH).val
  have hab_e : fqDist (decodeFPQ B abH) (fqMul a b) ≤ 3 * ε + 16 * εB := by
    have := hmul_unit aH bH a b ε ε ha hb hε0 hε0 (by linarith only [hsmall', hεB0]) haH hbH
    linarith only [this]
  have hac_e : fqDist (decodeFPQ B acH) (fqConj a) ≤ ε := by
    dsimp only [acH]; rw [decodeFPQ_conj, fqDist_conj]; exact haH
  have hbc_e : fqDist (decodeFPQ B bcH) (fqConj b) ≤ ε := by
    dsimp only [bcH]; rw [decodeFPQ_conj, fqDist_conj]; exact hbH
  have hinv_e : fqDist (decodeFPQ B invH) (fqMul (fqConj a) (fqConj b)) ≤ 3 * ε + 16 * εB := by
    have := hmul_unit acH bcH (fqConj a) (fqConj b) ε ε (by rw [fqNormSq_conj]; exact ha)
      (by rw [fqNormSq_conj]; exact hb) hε0 hε0 (by linarith only [hsmall', hεB0]) hac_e hbc_e
    linarith only [this]
  have htot := hmul_unit abH invH (fqMul a b) (fqMul (fqConj a) (fqConj b))
    (3 * ε + 16 * εB) (3 * ε + 16 * εB)
    (by rw [fqNormSq_mul, ha, hb, mul_one])
    (by rw [fqNormSq_mul, fqNormSq_conj, fqNormSq_conj, ha, hb, mul_one])
    (by positivity) (by positivity) (by linarith only [hsmall', hε0, hεB0]) hab_e hinv_e
  rw [fpqCommC_val]
  exact htot.trans (by linarith only [hε0, hεB0])

private lemma fpGroupCommutatorC_val_eq (B : ℕ) (Δ_hat : FPQ) :
    let dSqI := (fpqDistSqC B Δ_hat (fpQOne B)).val
    let dI := (fpSqrtC B dSqI).val
    let dHalfI := (fpHalfC B dI).val
    let sI := (fpSqrtC B dHalfI).val
    let s2I := (fpMulC B sI sI).val
    let oms2I := (fpSubC B (fpOne B) s2I).val
    let cI := (fpSqrtC B oms2I).val
    let V0H : FPQ := ⟨cI, sI, 0, 0⟩
    let W0H : FPQ := ⟨cI, 0, sI, 0⟩
    let C0H := (fpqCommC B V0H W0H).val
    let SH := (fpBisectorConjC B (C0H.x, C0H.y, C0H.z) (Δ_hat.x, Δ_hat.y, Δ_hat.z)).val
    (fpGroupCommutatorC B Δ_hat).val =
      ((fpqMulC B (fpqMulC B SH V0H).val (fpqConjC B SH).val).val,
       (fpqMulC B (fpqMulC B SH W0H).val (fpqConjC B SH).val).val) := by
  unfold fpGroupCommutatorC
  simp only [SynthComp.bind_val, SynthComp.pure_val]

/-- Exact accuracy of `fpGroupCommutatorC`: given any exact `Δ ∈ S³` with `d₀ ≤ fqDist Δ 1 ≤ 1/2`
    approximated within `δ` by `Δ_hat`, `(fpGroupCommutatorC B Δ_hat).val` approximates an exact
    group-commutator factorization `fqComm V W = Δ` with `fqDist V 1, fqDist W 1 ≤ √(fqDist Δ 1)`
    to quaternion error `≤ 2 ^ 30 * (δ + 2^{-B}) / d₀ ^ 4`. -/
lemma fpGroupCommutatorC_spec {B : ℕ} {Δ_hat : FPQ} {Δ : FQuat} {d₀ δ : ℝ}
    (hΔ : fqNormSq Δ = 1) (hd₀_pos : 0 < d₀) (hd₀_le : d₀ ≤ fqDist Δ fqOne)
    (hΔ_small : fqDist Δ fqOne ≤ 1 / 2) (hδ0 : 0 ≤ δ)
    (happrox : fqDist (decodeFPQ B Δ_hat) Δ ≤ δ)
    (hsmall : δ + (2 : ℝ) ^ (-(B : ℝ)) ≤ d₀ ^ 4 / 2 ^ 32) :
    ∃ V W : FQuat,
      fqNormSq V = 1 ∧ fqNormSq W = 1 ∧
      fqComm V W = Δ ∧
      fqDist V fqOne ≤ Real.sqrt (fqDist Δ fqOne) ∧
      fqDist W fqOne ≤ Real.sqrt (fqDist Δ fqOne) ∧
      fqDist (decodeFPQ B (fpGroupCommutatorC B Δ_hat).val.1) V ≤
        (2 : ℝ) ^ (30 : ℕ) * (δ + (2 : ℝ) ^ (-(B : ℝ))) / d₀ ^ 4 ∧
      fqDist (decodeFPQ B (fpGroupCommutatorC B Δ_hat).val.2) W ≤
        (2 : ℝ) ^ (30 : ℕ) * (δ + (2 : ℝ) ^ (-(B : ℝ))) / d₀ ^ 4 := by
  set εB : ℝ := (2 : ℝ) ^ (-(B : ℝ))
  have hsmall' : δ + εB ≤ d₀ ^ 4 / 2 ^ 32 := hsmall
  have hεB0 : 0 < εB := two_rpow_neg_pos B
  set d := fqDist Δ fqOne
  have hd₀_le' : d₀ ≤ d := hd₀_le
  have hΔ_small' : d ≤ 1 / 2 := hΔ_small
  have hd₀_le_half : d₀ ≤ 1 / 2 := hd₀_le'.trans hΔ_small'
  have hd_pos : 0 < d := lt_of_lt_of_le hd₀_pos hd₀_le'
  set s := Real.sqrt (d / 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = d / 2 := Real.sq_sqrt (by linarith only [hd_pos])
  have hs_lo : Real.sqrt (d₀ / 2) ≤ s := Real.sqrt_le_sqrt (by linarith only [hd₀_le])
  have hs_le_half : s ≤ 1 / 2 := by
    have : d / 2 ≤ (1 / 2) ^ 2 := by linarith only [hΔ_small]
    calc s = Real.sqrt (d / 2) := rfl
      _ ≤ Real.sqrt ((1 / 2) ^ 2) := Real.sqrt_le_sqrt this
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  set c := Real.sqrt (1 - s ^ 2)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith only [hs2, hΔ_small])
  have hc_lo : (1 / 2 : ℝ) ≤ c := by
    have : (1 / 2 : ℝ) ^ 2 ≤ 1 - s ^ 2 := by linarith only [hs2, hΔ_small]
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 - s ^ 2) := Real.sqrt_le_sqrt this
  have hcs1 : c ^ 2 + s ^ 2 = 1 := by linarith only [hc2]
  let V₀ : FQuat := ⟨c, s, 0, 0⟩
  let W₀ : FQuat := ⟨c, 0, s, 0⟩
  have hV₀ : fqNormSq V₀ = 1 := by dsimp only [fqNormSq, V₀]; linarith only [hcs1]
  have hW₀ : fqNormSq W₀ = 1 := by dsimp only [fqNormSq, W₀]; linarith only [hcs1]
  let C₀ := fqComm V₀ W₀
  have hC₀_norm : fqNormSq C₀ = 1 := by
    dsimp only [C₀, fqComm]
    rw [fqNormSq_mul, fqNormSq_mul, fqNormSq_mul, fqNormSq_conj, fqNormSq_conj, hV₀, hW₀]; norm_num
  have hC₀_w : C₀.w = 1 - 2 * s ^ 4 := by
    dsimp only [C₀, fqComm, fqMul, fqConj, V₀, W₀]
    nlinarith only [hcs1]
  have hΔ_w : Δ.w = 1 - d ^ 2 / 2 := by linarith only [fqDist_one_sq hΔ]
  have hw_eq : C₀.w = Δ.w := by
    rw [hC₀_w, hΔ_w]
    have hs4 : s ^ 4 = d ^ 2 / 4 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; ring
    linarith only [hs4]
  have him_len : C₀.x ^ 2 + C₀.y ^ 2 + C₀.z ^ 2 = Δ.x ^ 2 + Δ.y ^ 2 + Δ.z ^ 2 := by
    dsimp only [fqNormSq] at hC₀_norm hΔ; rw [hw_eq] at hC₀_norm; linarith only [hC₀_norm, hΔ]
  have him_norm_lo : d₀ / 2 ≤ Real.sqrt (C₀.x ^ 2 + C₀.y ^ 2 + C₀.z ^ 2) := by
    have hsq : (d₀ / 2) ^ 2 ≤ C₀.x ^ 2 + C₀.y ^ 2 + C₀.z ^ 2 := by
      rw [him_len]
      have h1 : Δ.x ^ 2 + Δ.y ^ 2 + Δ.z ^ 2 = 1 - Δ.w ^ 2 := by dsimp only [fqNormSq] at hΔ; linarith only [hΔ]
      rw [h1, hΔ_w]
      have hd2 : d₀ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hd₀_pos.le hd₀_le 2
      have h4 : d ^ 4 ≤ d ^ 2 / 4 := by
        have : d ^ 2 ≤ 1 / 4 := by nlinarith only [hΔ_small, hd_pos]
        nlinarith only [this, sq_nonneg d]
      nlinarith only [hd2, h4]
    calc d₀ / 2 = Real.sqrt ((d₀ / 2) ^ 2) := (Real.sqrt_sq (by linarith only [hd₀_pos])).symm
      _ ≤ _ := Real.sqrt_le_sqrt hsq
  have him_norm_hi : Real.sqrt (C₀.x ^ 2 + C₀.y ^ 2 + C₀.z ^ 2) ≤ 2 := by
    have hsq : C₀.x ^ 2 + C₀.y ^ 2 + C₀.z ^ 2 ≤ 4 := by
      dsimp only [fqNormSq] at hC₀_norm; nlinarith only [hC₀_norm, sq_nonneg C₀.w]
    calc _ ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith only [hsq])
      _ = 2 := Real.sqrt_sq (by norm_num)
  -- Fixed-point intermediates
  set dSqI := (fpqDistSqC B Δ_hat (fpQOne B)).val with hdSqI_def
  set dI := (fpSqrtC B dSqI).val with hdI_def
  set dHalfI := (fpHalfC B dI).val with hdHalfI_def
  set sI := (fpSqrtC B dHalfI).val with hsI_def
  set s2I := (fpMulC B sI sI).val with hs2I_def
  set oms2I := (fpSubC B (fpOne B) s2I).val with homs2I_def
  set cI := (fpSqrtC B oms2I).val with hcI_def
  set V₀H : FPQ := ⟨cI, sI, 0, 0⟩ with hV₀H_def
  set W₀H : FPQ := ⟨cI, 0, sI, 0⟩ with hW₀H_def
  set C₀H := (fpqCommC B V₀H W₀H).val with hC₀H_def
  have hdSqI_nn : 0 ≤ dSqI := by
    simp only [dSqI, fpqDistSqC, fpqNormSqC, fpMulC_val, fpAddC_val, SynthComp.bind_val]
    set q := (fpqSubC B Δ_hat (fpQOne B)).val
    have h1 : 0 ≤ (q.w * q.w) / (2 : ℤ) ^ B := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
    have h2 : 0 ≤ (q.x * q.x) / (2 : ℤ) ^ B := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
    have h3 : 0 ≤ (q.y * q.y) / (2 : ℤ) ^ B := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
    have h4 : 0 ≤ (q.z * q.z) / (2 : ℤ) ^ B := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
    omega
  have hdI_nn : 0 ≤ dI := by
    dsimp only [dI, fpSqrtC]
    split_ifs
    · exact le_refl 0
    · exact Int.natCast_nonneg _
  have hdHalfI_nn : 0 ≤ dHalfI := Int.ediv_nonneg hdI_nn (by norm_num)
  have hdI_err : |dyadic B dI - d| ≤ δ + 9 * εB / d₀ := by
    have hdsq_fp : |dyadic B dSqI - fqDist (decodeFPQ B Δ_hat) (decodeFPQ B (fpQOne B)) ^ 2| ≤ 4 * εB :=
      decodeFPQ_distSq_err B Δ_hat (fpQOne B)
    rw [decodeFPQ_one] at hdsq_fp
    set dH := fqDist (decodeFPQ B Δ_hat) fqOne
    have hdH_diff : |dH - d| ≤ δ := by
      have h1 : dH ≤ d + δ := (fqDist_triangle (decodeFPQ B Δ_hat) Δ fqOne).trans (by linarith only [happrox])
      have h2 : d ≤ dH + δ := by
        have := fqDist_triangle Δ (decodeFPQ B Δ_hat) fqOne
        rw [fqDist_comm Δ (decodeFPQ B Δ_hat)] at this; linarith only [this, happrox]
      rw [abs_le]; constructor <;> linarith only [h1, h2]
    have hdH_lo : d₀ / 2 ≤ dH := by
      have hd4 : d₀ ^ 4 ≤ d₀ := by
        have h2 : d₀ ^ 2 ≤ d₀ := by nlinarith only [hd₀_pos, hd₀_le_half]
        have h3 : d₀ ^ 3 ≤ d₀ := by nlinarith only [hd₀_pos, hd₀_le_half, h2]
        nlinarith only [hd₀_pos, hd₀_le_half, h3]
      linarith only [(abs_le.mp hdH_diff).1, hd₀_le', hsmall', hd4, hεB0, hd₀_pos]
    have hlip := abs_sqrt_sub_le (a := dH ^ 2) (b := dyadic B dSqI) (by nlinarith only [hdH_lo, hd₀_pos])
      ((dyadic_nonneg_iff B dSqI).mpr hdSqI_nn)
    rw [Real.sqrt_sq (fqDist_nonneg _ _), abs_sub_comm (dH ^ 2)] at hlip
    have hdiv : |dyadic B dSqI - dH ^ 2| / dH ≤ 8 * εB / d₀ := by
      calc _ ≤ (4 * εB) / (d₀ / 2) := div_le_div₀ (by positivity) hdsq_fp (by linarith only [hd₀_pos]) hdH_lo
        _ = 8 * εB / d₀ := by ring
    have hsqrt1 : |dyadic B dI - Real.sqrt (dyadic B dSqI)| ≤ εB := dyadic_sqrt_err B dSqI hdSqI_nn
    have hε_div : εB ≤ εB / d₀ := by rw [le_div_iff₀ hd₀_pos]; nlinarith only [hd₀_le_half, hεB0]
    have htri : dyadic B dI - d = (dyadic B dI - Real.sqrt (dyadic B dSqI)) +
        (Real.sqrt (dyadic B dSqI) - dH) + (dH - d) := by ring
    rw [htri]
    refine (abs_add3_le _ _ _).trans ?_
    rw [abs_sub_comm (Real.sqrt (dyadic B dSqI)) dH]
    have h9 : εB / d₀ + 8 * εB / d₀ = 9 * εB / d₀ := by ring
    linarith only [hsqrt1, hlip, hdiv, hdH_diff, hε_div, h9]
  have hd0_pow_le : d₀ ^ 4 ≤ d₀ ^ 2 ∧ d₀ ^ 2 ≤ d₀ ∧ d₀ ≤ 1 := by
    have h2 : d₀ ^ 2 ≤ d₀ := by nlinarith only [hd₀_pos, hd₀_le_half]
    have h4 : d₀ ^ 4 ≤ d₀ ^ 2 := by nlinarith only [hd₀_pos, hd₀_le_half, h2, sq_nonneg d₀]
    exact ⟨h4, h2, by linarith only [hd₀_le_half]⟩
  have hsI_err : |dyadic B sI - s| ≤ 12 * (δ + εB) / d₀ ^ 2 := by
    have hh1 : |dyadic B (dI / 2) - dyadic B dI / 2| ≤ εB := dyadic_half_err B dI
    have hh_err : |dyadic B dHalfI - d / 2| ≤ δ / 2 + 11 * εB / (2 * d₀) := by
      have hε_d : εB ≤ εB / d₀ := by rw [le_div_iff₀ hd₀_pos]; nlinarith only [hd₀_le_half, hεB0]
      have htri : dyadic B dHalfI - d / 2 = (dyadic B (dI / 2) - dyadic B dI / 2) + (dyadic B dI - d) / 2 := by
        dsimp only [dHalfI, fpHalfC]; ring
      rw [htri]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h11 : εB / d₀ + (9 * εB / d₀) / 2 = 11 * εB / (2 * d₀) := by ring
      linarith only [hh1, hdI_err, hε_d, h11]
    have hsq1 : |dyadic B sI - Real.sqrt (dyadic B dHalfI)| ≤ εB := dyadic_sqrt_err B dHalfI hdHalfI_nn
    have hlip := abs_sqrt_sub_le (a := d / 2) (b := dyadic B dHalfI) (by linarith only [hd_pos])
      ((dyadic_nonneg_iff B dHalfI).mpr hdHalfI_nn)
    rw [abs_sub_comm (d / 2)] at hlip
    have hs_ge_d0 : d₀ ≤ s := by
      have : d₀ ^ 2 ≤ d / 2 := by nlinarith only [hd₀_le', hd₀_le_half, hd₀_pos]
      calc d₀ = Real.sqrt (d₀ ^ 2) := (Real.sqrt_sq hd₀_pos.le).symm
        _ ≤ Real.sqrt (d / 2) := Real.sqrt_le_sqrt this
    have hdiv : |dyadic B dHalfI - d / 2| / s ≤ (δ / 2 + 11 * εB / (2 * d₀)) / d₀ :=
      div_le_div₀ (by positivity) hh_err hd₀_pos hs_ge_d0
    have hrew : (δ / 2 + 11 * εB / (2 * d₀)) / d₀ = δ / (2 * d₀) + 11 * εB / (2 * d₀ ^ 2) := by
      field_simp [hd₀_pos.ne']
    have hδ_d : δ / (2 * d₀) ≤ δ / d₀ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2d : d₀ ^ 2 ≤ 2 * d₀ := by nlinarith only [hd₀_pos, hd₀_le_half]
      nlinarith only [h2d, hδ0]
    have hε_d2 : εB ≤ εB / d₀ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hd0_pow_le.2.1, hd0_pow_le.2.2, hεB0]
    have htri : dyadic B sI - s = (dyadic B sI - Real.sqrt (dyadic B dHalfI)) +
        (Real.sqrt (dyadic B dHalfI) - s) := by ring
    rw [htri]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm (Real.sqrt (dyadic B dHalfI)) s]
    have hsum : εB + (δ / (2 * d₀) + 11 * εB / (2 * d₀ ^ 2)) ≤ 12 * (δ + εB) / d₀ ^ 2 := by
      have hsp : 12 * (δ + εB) / d₀ ^ 2 = 12 * (δ / d₀ ^ 2) + 12 * (εB / d₀ ^ 2) := by ring
      have h11 : 11 * εB / (2 * d₀ ^ 2) = (11 / 2) * (εB / d₀ ^ 2) := by ring
      have hδnn : 0 ≤ δ / d₀ ^ 2 := div_nonneg hδ0 (by positivity)
      have hεnn : 0 ≤ εB / d₀ ^ 2 := div_nonneg hεB0.le (by positivity)
      linarith only [hsp, h11, hδ_d, hε_d2, hδnn, hεnn]
    linarith only [hsq1, hlip, hdiv, hrew, hsum]
  have hsI_le1 : |dyadic B sI| ≤ 1 := by
    have h12 : 12 * (δ + εB) / d₀ ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hsmall', hd0_pow_le.1, hd0_pow_le.2.2, hδ0, hεB0]
    rw [abs_le]; constructor <;> linarith only [(abs_le.mp hsI_err).1, (abs_le.mp hsI_err).2, hs0, hs_le_half, h12]
  have homs2_err : |dyadic B oms2I - (1 - s ^ 2)| ≤ 25 * (δ + εB) / d₀ ^ 2 := by
    have hm : |dyadic B ((sI * sI) / (2 : ℤ) ^ B) - dyadic B sI * dyadic B sI| ≤ εB :=
      dyadic_mul_err B sI sI
    have hsq_diff : |dyadic B sI ^ 2 - s ^ 2| ≤ 2 * |dyadic B sI - s| := by
      have hfac : dyadic B sI ^ 2 - s ^ 2 = (dyadic B sI - s) * (dyadic B sI + s) := by ring
      have hsum : |dyadic B sI + s| ≤ 2 := by
        exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hs0]; linarith only [hsI_le1, hs_le_half])
      rw [hfac, abs_mul]; have := mul_le_mul_of_nonneg_left hsum (abs_nonneg (dyadic B sI - s)); linarith only [this]
    have hε_d2 : εB ≤ εB / d₀ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hd0_pow_le.2.1, hd0_pow_le.2.2, hεB0]
    have hdeq : dyadic B oms2I - (1 - s ^ 2) =
        -(dyadic B ((sI * sI) / (2 : ℤ) ^ B) - dyadic B sI * dyadic B sI) -
        (dyadic B sI ^ 2 - s ^ 2) := by
      dsimp only [oms2I, s2I, fpSubC, fpMulC]; rw [dyadic_sub, dyadic_one]; ring
    rw [hdeq]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    have h25 : 25 * (δ + εB) / d₀ ^ 2 = 24 * (δ + εB) / d₀ ^ 2 + δ / d₀ ^ 2 + εB / d₀ ^ 2 := by ring
    have h24 : 2 * (12 * (δ + εB) / d₀ ^ 2) = 24 * (δ + εB) / d₀ ^ 2 := by ring
    have hδnn : 0 ≤ δ / d₀ ^ 2 := div_nonneg hδ0 (by positivity)
    linarith only [hm, hsq_diff, hsI_err, h25, h24, hε_d2, hδnn]
  have homs2_nn : 0 ≤ oms2I := by
    have h25 : 25 * (δ + εB) / d₀ ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hsmall', hd0_pow_le.1, hd0_pow_le.2.2, hδ0, hεB0]
    have : 0 ≤ dyadic B oms2I := by nlinarith only [(abs_le.mp homs2_err).1, hc2, hc_lo, h25]
    exact (dyadic_nonneg_iff B oms2I).mp this
  have hcI_err : |dyadic B cI - c| ≤ 51 * (δ + εB) / d₀ ^ 2 := by
    have hsq1 : |dyadic B cI - Real.sqrt (dyadic B oms2I)| ≤ εB := dyadic_sqrt_err B oms2I homs2_nn
    have hlip := abs_sqrt_sub_le (a := 1 - s ^ 2) (b := dyadic B oms2I) (by nlinarith only [hc2, hc_lo])
      ((dyadic_nonneg_iff B oms2I).mpr homs2_nn)
    rw [abs_sub_comm (1 - s ^ 2)] at hlip
    have hdiv : |dyadic B oms2I - (1 - s ^ 2)| / c ≤ 50 * (δ + εB) / d₀ ^ 2 := by
      calc _ ≤ (25 * (δ + εB) / d₀ ^ 2) / (1 / 2) :=
            div_le_div₀ (by positivity) homs2_err (by norm_num) hc_lo
        _ = 50 * (δ + εB) / d₀ ^ 2 := by ring
    have hε_d2 : εB ≤ εB / d₀ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hd0_pow_le.2.1, hd0_pow_le.2.2, hεB0]
    have htri : dyadic B cI - c = (dyadic B cI - Real.sqrt (dyadic B oms2I)) +
        (Real.sqrt (dyadic B oms2I) - c) := by ring
    rw [htri]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm (Real.sqrt (dyadic B oms2I)) c]
    have hsum : εB + 50 * (δ + εB) / d₀ ^ 2 ≤ 51 * (δ + εB) / d₀ ^ 2 := by
      have : 51 * (δ + εB) / d₀ ^ 2 = 50 * (δ + εB) / d₀ ^ 2 + δ / d₀ ^ 2 + εB / d₀ ^ 2 := by ring
      have hδnn : 0 ≤ δ / d₀ ^ 2 := div_nonneg hδ0 (by positivity)
      linarith only [this, hε_d2, hδnn]
    linarith only [hsq1, hlip, hdiv, hsum]
  have hV₀_err : fqDist (decodeFPQ B V₀H) V₀ ≤ 64 * (δ + εB) / d₀ ^ 2 := by
    refine (fqNorm_le_sum_abs _).trans ?_
    simp only [fqSub, decodeFPQ, V₀H, V₀, dyadic_zero, sub_self, abs_zero, add_zero]
    have hnn : 0 ≤ (δ + εB) / d₀ ^ 2 := div_nonneg (by linarith only [hδ0, hεB0]) (by positivity)
    have hsp : ∀ a : ℝ, a * (δ + εB) / d₀ ^ 2 = a * ((δ + εB) / d₀ ^ 2) := fun a => by ring
    rw [hsp 64]; rw [hsp 51] at hcI_err; rw [hsp 12] at hsI_err
    linarith only [hcI_err, hsI_err, hnn]
  have hW₀_err : fqDist (decodeFPQ B W₀H) W₀ ≤ 64 * (δ + εB) / d₀ ^ 2 := by
    refine (fqNorm_le_sum_abs _).trans ?_
    simp only [fqSub, decodeFPQ, W₀H, W₀, dyadic_zero, sub_self, abs_zero, add_zero]
    have hnn : 0 ≤ (δ + εB) / d₀ ^ 2 := div_nonneg (by linarith only [hδ0, hεB0]) (by positivity)
    have hsp : ∀ a : ℝ, a * (δ + εB) / d₀ ^ 2 = a * ((δ + εB) / d₀ ^ 2) := fun a => by ring
    rw [hsp 64]; rw [hsp 51] at hcI_err; rw [hsp 12] at hsI_err
    linarith only [hcI_err, hsI_err, hnn]
  have hC₀_err : fqDist (decodeFPQ B C₀H) C₀ ≤ 1024 * (δ + εB) / d₀ ^ 2 := by
    have hsmall64 : 64 * (δ + εB) / d₀ ^ 2 + εB ≤ 1 / 64 := by
      have h1 : 64 * (δ + εB) / d₀ ^ 2 ≤ 1 / 128 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hsmall', hd0_pow_le.1, hd0_pow_le.2.2, hδ0, hεB0]
      have h2 : εB ≤ 1 / 128 := by nlinarith only [hsmall', hd0_pow_le.1, hd0_pow_le.2.1, hd0_pow_le.2.2, hδ0, hεB0]
      linarith only [h1, h2]
    have hc : fqDist (decodeFPQ B C₀H) C₀ ≤ 12 * (64 * (δ + εB) / d₀ ^ 2) + 128 * εB :=
      fpqCommC_err (B := B) (aH := V₀H) (bH := W₀H) (a := V₀) (b := W₀)
        (ε := 64 * (δ + εB) / d₀ ^ 2) hV₀ hW₀ (by positivity) hV₀_err hW₀_err hsmall64
    have hε_d2 : εB ≤ (δ + εB) / d₀ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hd0_pow_le.2.1, hd0_pow_le.2.2, hδ0, hεB0]
    have hnn : 0 ≤ (δ + εB) / d₀ ^ 2 := div_nonneg (by linarith only [hδ0, hεB0]) (by positivity)
    have hsp : ∀ a : ℝ, a * (δ + εB) / d₀ ^ 2 = a * ((δ + εB) / d₀ ^ 2) := fun a => by ring
    rw [hsp 1024]; rw [hsp 64] at hc
    linarith only [hc, hε_d2, hnn]
  -- Apply `fpBisectorConjC_spec` to `im C₀H` and `im Δ_hat`
  have him_err_of_q : ∀ (qH : FPQ) (q : FQuat) (ρ : ℝ), fqDist (decodeFPQ B qH) q ≤ ρ →
      Real.sqrt ((dyadic B qH.x - q.x) ^ 2 + (dyadic B qH.y - q.y) ^ 2 + (dyadic B qH.z - q.z) ^ 2) ≤ ρ := by
    intro qH q ρ hq
    refine (Real.sqrt_le_sqrt ?_).trans hq
    dsimp only [fqNormSq, fqSub, decodeFPQ]
    nlinarith only [sq_nonneg (dyadic B qH.w - q.w)]
  have hδ_le_C0 : δ ≤ 1024 * (δ + εB) / d₀ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hd0_pow_le.2.1, hd0_pow_le.2.2, hδ0, hεB0]
  have hbis_small : 1024 * (δ + εB) / d₀ ^ 2 + εB ≤ (d₀ / 2) ^ 2 / 1024 := by
    have hε_d2 : εB ≤ (δ + εB) / d₀ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hd0_pow_le.2.1, hd0_pow_le.2.2, hδ0, hεB0]
    have hmain : 1025 * (δ + εB) / d₀ ^ 2 ≤ (d₀ / 2) ^ 2 / 1024 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hsmall', hδ0, hεB0]
    have h1025 : 1024 * (δ + εB) / d₀ ^ 2 + (δ + εB) / d₀ ^ 2 = 1025 * (δ + εB) / d₀ ^ 2 := by ring
    linarith only [hε_d2, hmain, h1025]
  obtain ⟨S, hS_norm, hS_conj, hS_err⟩ := fpBisectorConjC_spec (B := B)
    (uH := (C₀H.x, C₀H.y, C₀H.z)) (vH := (Δ_hat.x, Δ_hat.y, Δ_hat.z))
    (ux := C₀.x) (uy := C₀.y) (uz := C₀.z) (vx := Δ.x) (vy := Δ.y) (vz := Δ.z)
    (r0 := d₀ / 2) (δ := 1024 * (δ + εB) / d₀ ^ 2)
    (by linarith only [hd₀_pos]) (by linarith only [hd₀_le_half]) (by positivity)
    him_len him_norm_lo him_norm_hi
    (him_err_of_q C₀H C₀ _ hC₀_err)
    (him_err_of_q Δ_hat Δ _ (happrox.trans hδ_le_C0))
    hbis_small
  -- Exact algebraic identities for `V = S V₀ S⁻¹`, `W = S W₀ S⁻¹`
  have hSC₀ : fqMul (fqMul S C₀) (fqConj S) = Δ := by
    have hsplit : ∀ q : FQuat, q = fqAdd ⟨q.w, 0, 0, 0⟩ ⟨0, q.x, q.y, q.z⟩ := fun q => by
      ext <;> dsimp only [fqAdd] <;> ring
    have hreal : ∀ r : ℝ, fqMul (fqMul S ⟨r, 0, 0, 0⟩) (fqConj S) = ⟨r, 0, 0, 0⟩ := fun r => by
      dsimp only [fqNormSq] at hS_norm
      ext <;> dsimp only [fqMul, fqConj]
      · linear_combination r * hS_norm
      · ring
      · ring
      · ring
    rw [hsplit C₀, fqMul_add, fqAdd_mul, hreal C₀.w, hS_conj, hw_eq]
    exact (hsplit Δ).symm
  let V := fqMul (fqMul S V₀) (fqConj S)
  let W := fqMul (fqMul S W₀) (fqConj S)
  have hV_norm : fqNormSq V = 1 := by
    dsimp only [V]; rw [fqNormSq_mul, fqNormSq_mul, fqNormSq_conj, hS_norm, hV₀]; norm_num
  have hW_norm : fqNormSq W = 1 := by
    dsimp only [W]; rw [fqNormSq_mul, fqNormSq_mul, fqNormSq_conj, hS_norm, hW₀]; norm_num
  have hcomm_conj : fqComm V W = fqMul (fqMul S C₀) (fqConj S) := by
    dsimp only [fqComm, V, W, C₀]
    rw [fqConj_mul_rev, fqConj_mul_rev, fqConj_conj, fqConj_mul_rev, fqConj_mul_rev, fqConj_conj]
    simp only [fqMul_assoc]
    have hSS : fqMul (fqConj S) S = fqOne := fqConj_mul hS_norm
    rw [← fqMul_assoc (fqConj S) S, hSS, fqOne_mul]
    rw [← fqMul_assoc (fqConj S) S, hSS, fqOne_mul]
    rw [← fqMul_assoc (fqConj S) S, hSS, fqOne_mul]
  have hV₀_dist : fqDist V₀ fqOne ≤ Real.sqrt d := by
    have hsq : fqDist V₀ fqOne ^ 2 ≤ d := by
      rw [fqDist_one_sq hV₀]
      have hc_le1 : c ≤ 1 := by nlinarith only [hc2, hc0, sq_nonneg s]
      have h2c : 2 * (1 - c) ≤ 2 * (1 - c ^ 2) := by nlinarith only [hc0, hc_le1]
      dsimp only [V₀]; linarith only [h2c, hc2, hs2]
    calc fqDist V₀ fqOne = Real.sqrt (fqDist V₀ fqOne ^ 2) := (Real.sqrt_sq (fqDist_nonneg _ _)).symm
      _ ≤ Real.sqrt d := Real.sqrt_le_sqrt hsq
  have hW₀_dist : fqDist W₀ fqOne ≤ Real.sqrt d := by
    have hsq : fqDist W₀ fqOne ^ 2 ≤ d := by
      rw [fqDist_one_sq hW₀]
      have hc_le1 : c ≤ 1 := by nlinarith only [hc2, hc0, sq_nonneg s]
      have h2c : 2 * (1 - c) ≤ 2 * (1 - c ^ 2) := by nlinarith only [hc0, hc_le1]
      dsimp only [W₀]; linarith only [h2c, hc2, hs2]
    calc fqDist W₀ fqOne = Real.sqrt (fqDist W₀ fqOne ^ 2) := (Real.sqrt_sq (fqDist_nonneg _ _)).symm
      _ ≤ Real.sqrt d := Real.sqrt_le_sqrt hsq
  have hdist_conj : ∀ U : FQuat, fqDist (fqMul (fqMul S U) (fqConj S)) fqOne = fqDist U fqOne := fun U => by
    have h1 : fqOne = fqMul (fqMul S fqOne) (fqConj S) := by rw [fqMul_one, fqMul_conj hS_norm]
    conv_lhs => rw [h1]
    rw [fqDist_mul_right (by rw [fqNormSq_conj]; exact hS_norm), fqDist_mul_left hS_norm]
  -- Conjugation rounding error for `V` and `W`
  set SH := (fpBisectorConjC B (C₀H.x, C₀H.y, C₀H.z) (Δ_hat.x, Δ_hat.y, Δ_hat.z)).val with hSH_def
  have hS_e : fqDist (decodeFPQ B SH) S ≤ (2 : ℝ) ^ (25 : ℕ) * (δ + εB) / d₀ ^ 4 := by
    refine hS_err.trans ?_
    change 4096 * (1024 * (δ + εB) / d₀ ^ 2 + εB) / (d₀ / 2) ^ 2 ≤ _
    have hε_d2 : εB ≤ (δ + εB) / d₀ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hd0_pow_le.2.1, hd0_pow_le.2.2, hδ0, hεB0]
    have hnum : 4096 * (1024 * (δ + εB) / d₀ ^ 2 + εB) ≤ 4096 * (1025 * (δ + εB) / d₀ ^ 2) := by
      have h1025 : 1024 * (δ + εB) / d₀ ^ 2 + (δ + εB) / d₀ ^ 2 = 1025 * (δ + εB) / d₀ ^ 2 := by ring
      linarith only [hε_d2, h1025]
    calc 4096 * (1024 * (δ + εB) / d₀ ^ 2 + εB) / (d₀ / 2) ^ 2
        ≤ (4096 * (1025 * (δ + εB) / d₀ ^ 2)) / (d₀ / 2) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (4096 * 1025 * 4) * (δ + εB) / d₀ ^ 4 := by field_simp [hd₀_pos.ne']; ring
      _ ≤ (2 : ℝ) ^ (25 : ℕ) * (δ + εB) / d₀ ^ 4 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hnn : 0 ≤ δ + εB := by linarith only [hδ0, hεB0]
          nlinarith only [hnn]
  have hconj_err : ∀ (UH : FPQ) (U : FQuat), fqNormSq U = 1 →
      fqDist (decodeFPQ B UH) U ≤ 64 * (δ + εB) / d₀ ^ 2 →
      fqDist (decodeFPQ B (fpqMulC B (fpqMulC B SH UH).val (fpqConjC B SH).val).val)
        (fqMul (fqMul S U) (fqConj S)) ≤ (2 : ℝ) ^ (30 : ℕ) * (δ + εB) / d₀ ^ 4 := by
    intro UH U hU hUH
    have hsp4 : ∀ a : ℝ, a * (δ + εB) / d₀ ^ 4 = a * ((δ + εB) / d₀ ^ 4) := fun a => by ring
    have hsp2 : ∀ a : ℝ, a * (δ + εB) / d₀ ^ 2 = a * ((δ + εB) / d₀ ^ 2) := fun a => by ring
    have hSH_norm : fqNorm (decodeFPQ B SH) ≤ 2 := by
      have h1 := fqNorm_sub_abs_le (decodeFPQ B SH) S
      rw [fqNorm_of_sq_one hS_norm] at h1
      have h2 : (2 : ℝ) ^ (25 : ℕ) * (δ + εB) / d₀ ^ 4 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith only [hsmall', hδ0, hεB0]
      linarith only [(abs_le.mp h1).2, hS_e, h2]
    set SUH := (fpqMulC B SH UH).val
    have hSU_e : fqDist (decodeFPQ B SUH) (fqMul S U) ≤
        2 * (64 * (δ + εB) / d₀ ^ 2) + (2 : ℝ) ^ (25 : ℕ) * (δ + εB) / d₀ ^ 4 + 16 * εB := by
      have hm1 : fqDist (decodeFPQ B SUH) (fqMul (decodeFPQ B SH) (decodeFPQ B UH)) ≤ 16 * εB :=
        decodeFPQ_mul_err B SH UH
      have hm2 := fqDist_mul_le_general S (decodeFPQ B SH) U (decodeFPQ B UH)
      rw [fqNorm_of_sq_one hU, one_mul] at hm2
      have htri := fqDist_triangle (decodeFPQ B SUH) (fqMul (decodeFPQ B SH) (decodeFPQ B UH)) (fqMul S U)
      have hp := mul_le_mul hSH_norm hUH (fqDist_nonneg _ _) (by norm_num)
      linarith only [htri, hm1, hm2, hp, hS_e]
    have ha : (δ + εB) / d₀ ^ 2 ≤ (δ + εB) / d₀ ^ 4 :=
      div_le_div_of_nonneg_left (by linarith only [hδ0, hεB0]) (by positivity) hd0_pow_le.1
    have hb : εB ≤ (δ + εB) / d₀ ^ 4 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hd0_pow_le.1, hd0_pow_le.2.1, hd0_pow_le.2.2, hδ0, hεB0]
    have hnn : 0 ≤ (δ + εB) / d₀ ^ 4 := div_nonneg (by linarith only [hδ0, hεB0]) (by positivity)
    have hSUH_norm : fqNorm (decodeFPQ B SUH) ≤ 2 := by
      have h1 := fqNorm_sub_abs_le (decodeFPQ B SUH) (fqMul S U)
      rw [fqNorm_of_sq_one (a := fqMul S U) (by rw [fqNormSq_mul, hS_norm, hU, mul_one])] at h1
      have h2 : 2 * (64 * (δ + εB) / d₀ ^ 2) + (2 : ℝ) ^ (25 : ℕ) * (δ + εB) / d₀ ^ 4 + 16 * εB ≤ 1 := by
        have hc : (2 : ℝ) ^ (26 : ℕ) * ((δ + εB) / d₀ ^ 4) ≤ 1 := by
          rw [← hsp4, div_le_one (by positivity)]; nlinarith only [hsmall', hδ0, hεB0]
        rw [hsp2 64, hsp4 ((2 : ℝ) ^ (25 : ℕ))]
        linarith only [ha, hb, hc, hnn]
      linarith only [(abs_le.mp h1).2, hSU_e, h2]
    have hm1 : fqDist (decodeFPQ B (fpqMulC B SUH (fpqConjC B SH).val).val)
        (fqMul (decodeFPQ B SUH) (decodeFPQ B (fpqConjC B SH).val)) ≤ 16 * εB :=
      decodeFPQ_mul_err B SUH (fpqConjC B SH).val
    have hm2 := fqDist_mul_le_general (fqMul S U) (decodeFPQ B SUH) (fqConj S) (decodeFPQ B (fpqConjC B SH).val)
    rw [fqNorm_of_sq_one (a := fqConj S) (by rw [fqNormSq_conj]; exact hS_norm), one_mul, decodeFPQ_conj, fqDist_conj] at hm2
    have htri := fqDist_triangle (decodeFPQ B (fpqMulC B SUH (fpqConjC B SH).val).val)
      (fqMul (decodeFPQ B SUH) (decodeFPQ B (fpqConjC B SH).val)) (fqMul (fqMul S U) (fqConj S))
    rw [decodeFPQ_conj] at hm1 htri
    have hp := mul_le_mul hSUH_norm hS_e (fqDist_nonneg _ _) (by norm_num)
    rw [hsp4 ((2 : ℝ) ^ (30 : ℕ))]
    rw [hsp2 64, hsp4 ((2 : ℝ) ^ (25 : ℕ))] at hSU_e
    rw [hsp4 ((2 : ℝ) ^ (25 : ℕ))] at hp
    linarith only [htri, hm1, hm2, hp, hSU_e, ha, hb, hnn]
  have hval_gc : (fpGroupCommutatorC B Δ_hat).val =
      ((fpqMulC B (fpqMulC B SH V₀H).val (fpqConjC B SH).val).val,
       (fpqMulC B (fpqMulC B SH W₀H).val (fpqConjC B SH).val).val) := by
    unfold fpGroupCommutatorC
    simp only [SynthComp.bind_val, SynthComp.pure_val]
    rw [← hdSqI_def, ← hdI_def, ← hdHalfI_def, ← hsI_def, ← hs2I_def, ← homs2I_def, ← hcI_def,
      ← hV₀H_def, ← hW₀H_def, ← hC₀H_def, ← hSH_def]
  refine ⟨V, W, hV_norm, hW_norm, hcomm_conj.trans hSC₀,
    (hdist_conj V₀).trans_le hV₀_dist, (hdist_conj W₀).trans_le hW₀_dist, ?_, ?_⟩
  · have h1 := congrArg Prod.fst hval_gc
    rw [h1]; exact hconj_err V₀H V₀ hV₀ hV₀_err
  · have h2 := congrArg Prod.snd hval_gc
    rw [h2]; exact hconj_err W₀H W₀ hW₀ hW₀_err

end FixedPointDawsonNielsen

end WUP.Foundations
