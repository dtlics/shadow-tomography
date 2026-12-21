import WUP.Foundations.SolovayKitaev
import WUP.BlockEncoding

/-!
# Exact Reversible & Finite-Precision Synthesized Clifford+T Gadgets (`WUP.GeneralTomography.CliffordTGadgets`)

Shared ancilla-aware Clifford+T circuit-compilation primitives for *What Uncertainty Protects*
(Item 05, Appendix H `app_general_circuits.tex` L10–117):

1. **Section 1 — Finite-Precision Dyadic Matrices & Uniform `FiniteSynthSpec`:**
   - `DyadicMat q`, `decodeDyadicEntry`, `decodeDyadicMat`, `roundComplexDyadic`, `roundMatDyadic`,
     `ctrlDyadicMat` (`≤ 2^{-b}` entry accuracy preserved under adding a control wire),
   - `FiniteSynthSpec` (uniform deterministic synthesis `synth q p U_hat` taking ONLY `(q, p, U_hat)`
     — never `U` — plus explicit deterministic step counter `synthSteps q p U_hat ≤ bitOps q p`).
2. **Section 2 — Wire Embedding, Exact Adjoints, & Unitary Telescoping:**
   - `embedCliffordTGate`, `embedCliffordTWord`, `liftSubsetMat` (exact unitary semantics and
     operator-norm preservation `‖liftSubsetMat f A‖ ≤ ‖A‖`),
   - `adjointCliffordTWord` (exact `evalCliffordTWord (adjointCliffordTWord w) = (evalCliffordTWord w)ᴴ`),
   - Unitary telescoping over lists of synthesized words (`phase_word_mul_sub_le`,
     `list_word_compile_telescope`).
3. **Section 3 — Exact Zero-Error Clifford+T Reversible Primitives:**
   - `pauliXWord` (6 gates), `pauliZWord` (4 gates), `swapWord` (3 gates),
   - `toffoli3Word` (exact 15-gate Clifford+T Toffoli, zero ancillas, zero error, global phase `1`),
   - `toffoliWord` (15 gates), `cswapWord` (17 gates, exact Fredkin controlled-SWAP),
   - `mcxPatternWord` (exact multi-controlled `X` matching any `k`-bit pattern, `≤ 54 * k + 6` gates,
     `k` clean ancillas returned to `0`),
   - `mczAllZeroWord` (exact reflection `I - 2 |0^w⟩⟨0^w|`, `≤ 108 * w + 16` gates, `w + 1` clean ancillas),
   - `anyNonZeroWord` (`flag ⊕= 1_{anc ≠ 0}`, `≤ 54 * a + 12` gates, `a` clean ancillas),
   - `incModWord` (controlled `w`-bit modular incrementer `c ↦ (c + en) mod 2^w`, `≤ 31 * w + 2` gates,
     `w` clean ancillas),
   - `ltCmpWord` (exact `w`-bit unsigned comparator `out ⊕= 1_{x < y}`, `≤ 48 * w + 1` gates,
     `w + 3` clean ancillas),
   - `routeWord` (exact controlled `2^r`-slot tree router, `17 * (2^r - 1) * n` gates, 0 extra ancillas).
4. **Section 4 — Finite-Precision Synthesized State Preparation & Inverse QFT:**
   - `binaryTreePrepWord` (depth-first binary traversal state preparation of any nonneg unit vector
     on `q` qubits using `≤ 2^q * (gateCount 2 p + 108 * q + 12)` gates and `q + 1` clean ancillas),
   - `compiledInvQFTWord` (compiled inverse QFT on `q` qubits matching `(qftMat (2^q))ᴴ` using
     `≤ q^2 * gateCount 2 p + 3 * q` gates and 0 extra ancillas).
-/

noncomputable section

namespace WUP.GeneralTomography

open BigOperators Matrix WUP.Foundations WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

/-! ## Section 1: Finite-Precision Dyadic Matrices & Uniform `FiniteSynthSpec` -/

section FiniteDyadic

private lemma ite_of_pos {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma ite_of_neg {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl

private lemma dite_of_pos {α : Type} {p : Prop} [Decidable p] (h : p) (f : p → α) (g : ¬p → α) :
    (if h' : p then f h' else g h') = f h := by
  split_ifs; rfl

private lemma dite_of_neg {α : Type} {p : Prop} [Decidable p] (h : ¬p) (f : p → α) (g : ¬p → α) :
    (if h' : p then f h' else g h') = g h := by
  split_ifs; rfl

private lemma qubit_cases (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma evalCliffordTGate_cnot {N : ℕ} (c t : Fin N) (hne : c ≠ t) :
    evalCliffordTGate (.CNOT c t hne) = permMat (cnotEquiv c t hne) :=
  cnotQubitGate_eq_permMat c t hne

/-- A `b`-bit finite-precision dyadic complex matrix on `q` qubits: entry `(x, y)` encodes
    `2^{-b} * (re + i * im)` with integer coordinates `(re, im) : ℤ × ℤ`. -/
abbrev DyadicMat (q : ℕ) := Matrix (QubitVec q) (QubitVec q) (ℤ × ℤ)

/-- Decode a single `b`-bit dyadic complex entry `(re, im) ↦ 2^{-b} (re + i · im)`. -/
def decodeDyadicEntry (b : ℕ) (z : ℤ × ℤ) : ℂ :=
  (((z.1 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) : ℝ) : ℂ) +
    Complex.I * (((z.2 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) : ℝ) : ℂ)

/-- Decode a `b`-bit dyadic matrix to `Matrix (QubitVec q) (QubitVec q) ℂ`. -/
def decodeDyadicMat {q : ℕ} (b : ℕ) (M : DyadicMat q) : Matrix (QubitVec q) (QubitVec q) ℂ :=
  fun x y => decodeDyadicEntry b (M x y)

/-- Round a real number `r` to a `b`-bit dyadic integer `⌊r * 2^b⌋`. -/
def roundRealDyadic (b : ℕ) (r : ℝ) : ℤ :=
  Int.floor (r * (2 : ℝ) ^ b)

/-- Round a complex number `z` to a `b`-bit dyadic integer pair (using `b + 1` rounding bits
    internally? Here we expose exact `b`-bit rounding and prove error `≤ √2 * 2^{-b} ≤ 2 * 2^{-b}`,
    so `roundComplexDyadic (b + 1)` achieves `≤ 2^{-b}`). -/
def roundComplexDyadic (b : ℕ) (z : ℂ) : ℤ × ℤ :=
  (roundRealDyadic b z.re, roundRealDyadic b z.im)

/-- Round every entry of a `q`-qubit complex matrix to `b` fractional bits. -/
def roundMatDyadic {q : ℕ} (b : ℕ) (M : Matrix (QubitVec q) (QubitVec q) ℂ) : DyadicMat q :=
  fun x y => roundComplexDyadic b (M x y)

lemma abs_roundRealDyadic_sub_le (b : ℕ) (r : ℝ) :
    |(roundRealDyadic b r : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - r| ≤ (2 : ℝ) ^ (-(b : ℝ)) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hpow : (2 : ℝ) ^ (-(b : ℝ)) = ((2 : ℝ) ^ b)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [hpow]
  have h1 : (roundRealDyadic b r : ℝ) ≤ r * (2 : ℝ) ^ b := Int.floor_le _
  have h2 : r * (2 : ℝ) ^ b - 1 < (roundRealDyadic b r : ℝ) := by
    have := Int.lt_floor_add_one (r * (2 : ℝ) ^ b)
    dsimp only [roundRealDyadic]; linarith
  have hdiff : |(roundRealDyadic b r : ℝ) - r * (2 : ℝ) ^ b| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hmul : (roundRealDyadic b r : ℝ) * ((2 : ℝ) ^ b)⁻¹ - r =
      ((roundRealDyadic b r : ℝ) - r * (2 : ℝ) ^ b) * ((2 : ℝ) ^ b)⁻¹ := by
    field_simp [hpos.ne']
  rw [hmul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  calc |(roundRealDyadic b r : ℝ) - r * (2 : ℝ) ^ b| * ((2 : ℝ) ^ b)⁻¹
      ≤ 1 * ((2 : ℝ) ^ b)⁻¹ := mul_le_mul_of_nonneg_right hdiff (by positivity)
    _ = ((2 : ℝ) ^ b)⁻¹ := one_mul _

lemma norm_decodeDyadicEntry_round_le (b : ℕ) (z : ℂ) :
    ‖decodeDyadicEntry b (roundComplexDyadic b z) - z‖ ≤ 2 * (2 : ℝ) ^ (-(b : ℝ)) := by
  have hre := abs_roundRealDyadic_sub_le b z.re
  have him := abs_roundRealDyadic_sub_le b z.im
  have hsplit : decodeDyadicEntry b (roundComplexDyadic b z) - z =
      (((roundRealDyadic b z.re : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - z.re : ℝ) : ℂ) +
      Complex.I * (((roundRealDyadic b z.im : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - z.im : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp only [decodeDyadicEntry, roundComplexDyadic, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
      ring
  rw [hsplit]
  calc ‖(((roundRealDyadic b z.re : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - z.re : ℝ) : ℂ) +
          Complex.I * (((roundRealDyadic b z.im : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - z.im : ℝ) : ℂ)‖
      ≤ ‖(((roundRealDyadic b z.re : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - z.re : ℝ) : ℂ)‖ +
        ‖Complex.I * (((roundRealDyadic b z.im : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - z.im : ℝ) : ℂ)‖ :=
          norm_add_le _ _
    _ = |(roundRealDyadic b z.re : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - z.re| +
        |(roundRealDyadic b z.im : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - z.im| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (2 : ℝ) ^ (-(b : ℝ)) + (2 : ℝ) ^ (-(b : ℝ)) := add_le_add hre him
    _ = 2 * (2 : ℝ) ^ (-(b : ℝ)) := by ring

lemma decodeDyadicEntry_one (b : ℕ) :
    decodeDyadicEntry b ((2 ^ b : ℕ), 0) = 1 := by
  have hreal : ((((2 ^ b : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℝ))) = 1 := by
    rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_neg (by norm_num),
      Real.rpow_natCast, mul_inv_cancel₀ (by positivity)]
  simp only [decodeDyadicEntry, Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, add_zero,
    hreal, Complex.ofReal_one]

lemma decodeDyadicEntry_zero (b : ℕ) :
    decodeDyadicEntry b (0, 0) = 0 := by
  simp [decodeDyadicEntry]

/-- Add 1 control wire (qubit `0`) to a `b`-bit `q`-qubit dyadic matrix:
    identity `(2^b, 0)` on the `ctrl = 0` block, `M` on the `ctrl = 1` block. -/
def ctrl1DyadicMat {q : ℕ} (b : ℕ) (M : DyadicMat q) : DyadicMat (q + 1) :=
  fun x y =>
    if x 0 = 1 ∧ y 0 = 1 then M (fun j => x j.succ) (fun j => y j.succ)
    else if x = y then ((2 ^ b : ℕ), 0)
    else (0, 0)

/-- Exact 1-controlled unitary matrix on `QubitVec (q + 1)` with control on qubit `0`. -/
def ctrl1Mat {q : ℕ} (U : Matrix (QubitVec q) (QubitVec q) ℂ) :
    Matrix (QubitVec (q + 1)) (QubitVec (q + 1)) ℂ :=
  fun x y =>
    if x 0 = 1 ∧ y 0 = 1 then U (fun j => x j.succ) (fun j => y j.succ)
    else if x = y then 1
    else 0

lemma ctrl1Mat_mem_unitary {q : ℕ} {U : Matrix (QubitVec q) (QubitVec q) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (QubitVec q) ℂ) :
    ctrl1Mat U ∈ Matrix.unitaryGroup (QubitVec (q + 1)) ℂ := by
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  by_cases hxy0 : x 0 = 1 ∧ y 0 = 1
  · let f : QubitVec q → QubitVec (q + 1) := fun v => Fin.cons 1 v
    have hf_inj : Function.Injective f := by
      intro v₁ v₂ h
      funext k
      have hk := congrFun h k.succ
      simpa [f, Fin.cons_succ] using hk
    have hsum : ∑ z : QubitVec (q + 1), star (ctrl1Mat U z x) * ctrl1Mat U z y =
        ∑ v : QubitVec q, star (U v (fun j => x j.succ)) * U v (fun j => y j.succ) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · rw [Finset.sum_image (fun a _ b _ hab => hf_inj hab)]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hf0 : f v 0 = 1 := by simp [f]
        have hfs : (fun j : Fin q => f v j.succ) = v := funext fun j => by simp [f]
        simp [ctrl1Mat, hf0, hxy0.1, hxy0.2, hfs]
      · intro z _ hz
        by_cases hz0 : z 0 = 1
        · exfalso; apply hz; rw [Finset.mem_image]
          refine ⟨fun j => z j.succ, Finset.mem_univ _, funext fun j => ?_⟩
          cases j using Fin.cases with
          | zero => simp [f, hz0]
          | succ k => simp [f]
        · simp [ctrl1Mat, hz0, hxy0.1, hxy0.2,
            show z ≠ x from fun h => hz0 (h ▸ hxy0.1)]
    rw [hsum]
    have h1 := congrFun (congrFun hU' (fun j => x j.succ)) (fun j => y j.succ)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
    rw [h1]
    have hiff : (fun j : Fin q => x j.succ) = (fun j : Fin q => y j.succ) ↔ x = y := by
      constructor
      · intro h; funext j; cases j using Fin.cases with
        | zero => exact hxy0.1.trans hxy0.2.symm
        | succ k => exact congrFun h k
      · intro h; subst h; rfl
    simp only [hiff]
  · by_cases hx0 : x 0 = 1
    · have hy0 : y 0 ≠ 1 := fun h => hxy0 ⟨hx0, h⟩
      have hne : x ≠ y := fun h => hy0 (h ▸ hx0)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz0 : z 0 = 1
      · have hzy : z ≠ y := fun h => hy0 (h ▸ hz0)
        simp [ctrl1Mat, hz0, hy0, hzy]
      · have hzx : z ≠ x := fun h => hz0 (h ▸ hx0)
        simp [ctrl1Mat, hz0, hx0, hzx]
    · rw [Finset.sum_eq_single x]
      · by_cases hxy : x = y
        · subst hxy; simp [ctrl1Mat, hx0]
        · simp [ctrl1Mat, hx0, hxy]
      · intro z _ hzx
        simp [ctrl1Mat, hx0, hzx]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma decodeDyadicMat_ctrl1_err {q : ℕ} {b : ℕ} {M : DyadicMat q}
    {U : Matrix (QubitVec q) (QubitVec q) ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (happrox : ∀ x y, ‖decodeDyadicMat b M x y - U x y‖ ≤ δ) :
    ∀ x y : QubitVec (q + 1),
      ‖decodeDyadicMat b (ctrl1DyadicMat b M) x y - ctrl1Mat U x y‖ ≤ δ := by
  intro x y
  simp only [decodeDyadicMat, ctrl1DyadicMat, ctrl1Mat]
  split_ifs
  · exact happrox _ _
  · rw [decodeDyadicEntry_one, sub_self, norm_zero]; exact hδ
  · rw [decodeDyadicEntry_zero, sub_self, norm_zero]; exact hδ

/-- **Uniform finite-precision Clifford+T synthesis specification (`app_pauli_gates.tex:14-24`):**
    `synth q p U_hat` is a deterministic function of ONLY `(q, p, U_hat)` (NEVER the exact target
    matrix `U`!), with an explicit step-count function `synthSteps q p U_hat ≤ bitOps q p`.
    For EVERY exact unitary `U ∈ U(2^q)` within `2^{-entryBits q p}` entrywise of `decode U_hat`,
    the SAME Clifford+T word `synth q p U_hat` approximates `U` to L2 operator norm `≤ 2^{-p}` up
    to global phase with ZERO extra ancillas. -/
structure FiniteSynthSpec where
  polyDeg : ℕ
  constC : ℝ
  constC_pos : 0 < constC
  entryBits : ℕ → ℕ → ℕ
  gateCount : ℕ → ℕ → ℕ
  bitOps : ℕ → ℕ → ℕ
  synth : (q : ℕ) → ℕ → DyadicMat q → List (CliffordTGate q)
  synthSteps : (q : ℕ) → ℕ → DyadicMat q → ℕ
  entryBits_linear : ∀ q p, 1 ≤ p → (entryBits q p : ℝ) ≤ constC * ((2 : ℝ) ^ q) ^ polyDeg * (p : ℝ)
  gateCount_poly : ∀ q p, 1 ≤ p → (gateCount q p : ℝ) ≤ constC * ((2 : ℝ) ^ q) ^ polyDeg * (p : ℝ) ^ polyDeg
  bitOps_poly : ∀ q p, 1 ≤ p → (bitOps q p : ℝ) ≤ constC * ((2 : ℝ) ^ q) ^ polyDeg * (p : ℝ) ^ polyDeg
  synth_length_le : ∀ q p U_hat, 1 ≤ p → (synth q p U_hat).length ≤ gateCount q p
  synth_steps_le : ∀ q p U_hat, 1 ≤ p → synthSteps q p U_hat ≤ bitOps q p
  synth_uniform_approx : ∀ (q p : ℕ) (U_hat : DyadicMat q), 1 ≤ p →
    ∀ (U : Matrix (QubitVec q) (QubitVec q) ℂ), U ∈ Matrix.unitaryGroup (QubitVec q) ℂ →
      (∀ x y, ‖decodeDyadicMat (entryBits q p) U_hat x y - U x y‖ ≤ (2 : ℝ) ^ (-(entryBits q p : ℝ))) →
      ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (synth q p U_hat) - U‖ ≤
        (2 : ℝ) ^ (-(p : ℝ))

/-- Round an exact `q`-qubit matrix to `b` bits with error `≤ 2^{-b}` (implemented via
    `roundMatDyadic (b + 1)` scaled back, or simply rounding at `b + 1` bits). -/
lemma norm_decodeDyadicEntry_round_succ_le (b : ℕ) (z : ℂ) :
    ‖decodeDyadicEntry (b + 1) (roundComplexDyadic (b + 1) z) - z‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := by
  have h := norm_decodeDyadicEntry_round_le (b + 1) z
  have heq : 2 * (2 : ℝ) ^ (-((b + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(b : ℝ)) := by
    rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_neg_one]
    ring
  linarith

end FiniteDyadic

/-! ## Section 2: Wire Embedding, Exact Adjoints, & Unitary Telescoping -/

section WireEmbedding

/-- Embed a `k`-qubit Clifford+T gate into an `N`-qubit register along wire injection `f : Fin k ↪ Fin N`. -/
def embedCliffordTGate {k N : ℕ} (f : Fin k ↪ Fin N) : CliffordTGate k → CliffordTGate N
  | .H i => .H (f i)
  | .T i => .T (f i)
  | .Tdag i => .Tdag (f i)
  | .CNOT c t hne => .CNOT (f c) (f t) (f.injective.ne hne)

/-- Embed a `k`-qubit Clifford+T word into an `N`-qubit register along `f : Fin k ↪ Fin N`. -/
def embedCliffordTWord {k N : ℕ} (f : Fin k ↪ Fin N) (w : List (CliffordTGate k)) :
    List (CliffordTGate N) :=
  w.map (embedCliffordTGate f)

lemma embedCliffordTWord_length {k N : ℕ} (f : Fin k ↪ Fin N) (w : List (CliffordTGate k)) :
    (embedCliffordTWord f w).length = w.length :=
  List.length_map _

lemma embedCliffordTWord_append {k N : ℕ} (f : Fin k ↪ Fin N) (w₁ w₂ : List (CliffordTGate k)) :
    embedCliffordTWord f (w₁ ++ w₂) = embedCliffordTWord f w₁ ++ embedCliffordTWord f w₂ :=
  List.map_append

/-- Lift a `k`-qubit matrix `A` to the wire subset `f : Fin k ↪ Fin N` (identity on wires outside `range f`). -/
def liftSubsetMat {k N : ℕ} (f : Fin k ↪ Fin N) (A : Matrix (QubitVec k) (QubitVec k) ℂ) :
    Matrix (QubitVec N) (QubitVec N) ℂ :=
  fun x y =>
    if ∀ j : Fin N, j ∉ Set.range f → x j = y j then A (fun i => x (f i)) (fun i => y (f i)) else 0

/-- Wire-splitting equivalence separating `range f` from its complement. -/
private def splitSubsetEquiv {k N : ℕ} (f : Fin k ↪ Fin N) :
    ({j : Fin N // j ∉ Set.range f} → Qubit) × QubitVec k ≃ QubitVec N where
  toFun := fun p j =>
    if h : j ∈ Set.range f then p.2 (Classical.choose h) else p.1 ⟨j, h⟩
  invFun := fun x => (fun j => x j.1, fun i => x (f i))
  left_inv := fun ⟨r, u⟩ => by
    apply Prod.ext
    · funext ⟨j, hj⟩; simp [hj]
    · funext i
      have hi : f i ∈ Set.range f := ⟨i, rfl⟩
      simp only [hi, ↓reduceDIte]
      have hch : Classical.choose hi = i := f.injective (Classical.choose_spec hi)
      rw [hch]
  right_inv := fun x => by
    funext j
    by_cases h : j ∈ Set.range f
    · simp only [h, ↓reduceDIte, Classical.choose_spec h]
    · simp [h]

private lemma splitSubsetEquiv_apply_mem {k N : ℕ} (f : Fin k ↪ Fin N)
    (r : {j : Fin N // j ∉ Set.range f} → Qubit) (u : QubitVec k) (i : Fin k) :
    splitSubsetEquiv f (r, u) (f i) = u i := by
  have hi : f i ∈ Set.range f := ⟨i, rfl⟩
  simp only [splitSubsetEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte]
  have hch : Classical.choose hi = i := f.injective (Classical.choose_spec hi)
  rw [hch]

private lemma splitSubsetEquiv_apply_not_mem {k N : ℕ} (f : Fin k ↪ Fin N)
    (r : {j : Fin N // j ∉ Set.range f} → Qubit) (u : QubitVec k) {j : Fin N} (hj : j ∉ Set.range f) :
    splitSubsetEquiv f (r, u) j = r ⟨j, hj⟩ := by
  simp only [splitSubsetEquiv, Equiv.coe_fn_mk, dite_of_neg hj]

lemma liftSubsetMat_one {k N : ℕ} (f : Fin k ↪ Fin N) :
    liftSubsetMat f (1 : Matrix (QubitVec k) (QubitVec k) ℂ) = 1 := by
  ext x y
  simp only [liftSubsetMat, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases ho : ∀ j : Fin N, j ∉ Set.range f → x j = y j
    · have hne : (fun i => x (f i)) ≠ (fun i => y (f i)) := by
        intro h
        apply hxy
        funext j
        by_cases hj : j ∈ Set.range f
        · obtain ⟨i, rfl⟩ := hj; exact congrFun h i
        · exact ho j hj
      rw [ite_of_pos ho]; simp [hne, hxy]
    · rw [ite_of_neg ho]; simp [hxy]

lemma liftSubsetMat_mul {k N : ℕ} (f : Fin k ↪ Fin N)
    (A B : Matrix (QubitVec k) (QubitVec k) ℂ) :
    liftSubsetMat f A * liftSubsetMat f B = liftSubsetMat f (A * B) := by
  ext x y
  let e := splitSubsetEquiv f
  rw [Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  set rx := (e.symm x).1
  set ux := (e.symm x).2
  set ry := (e.symm y).1
  set uy := (e.symm y).2
  have hfx : (fun i => x (f i)) = ux := rfl
  have hfy : (fun i => y (f i)) = uy := rfl
  by_cases hrr : rx = ry
  · have ho_xy : ∀ j : Fin N, j ∉ Set.range f → x j = y j := fun j hj => by
      have h1 := congrFun hrr ⟨j, hj⟩
      exact h1
    rw [liftSubsetMat, ite_of_pos ho_xy, hfx, hfy, Matrix.mul_apply]
    rw [Finset.sum_eq_single rx]
    · refine Finset.sum_congr rfl fun v _ => ?_
      have ho1 : ∀ j : Fin N, j ∉ Set.range f → x j = e (rx, v) j := fun j hj => by
        rw [splitSubsetEquiv_apply_not_mem f rx v hj]; rfl
      have ho2 : ∀ j : Fin N, j ∉ Set.range f → e (rx, v) j = y j := fun j hj => by
        rw [splitSubsetEquiv_apply_not_mem f rx v hj, hrr]; rfl
      have hv : (fun i => e (rx, v) (f i)) = v := funext (splitSubsetEquiv_apply_mem f rx v)
      simp only [liftSubsetMat, ite_of_pos ho1, ite_of_pos ho2, hfx, hfy, hv]
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun v _ => ?_
      have hnot : ¬ ∀ j : Fin N, j ∉ Set.range f → x j = e (r', v) j := by
        intro hall
        apply hr'
        funext ⟨j, hj⟩
        have := hall j hj
        rw [splitSubsetEquiv_apply_not_mem f r' v hj] at this
        exact this.symm
      simp only [liftSubsetMat, ite_of_neg hnot, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · have hnot_xy : ¬ ∀ j : Fin N, j ∉ Set.range f → x j = y j := by
      intro hall
      apply hrr
      funext ⟨j, hj⟩
      exact hall j hj
    rw [liftSubsetMat, ite_of_neg hnot_xy]
    refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun v _ => ?_
    by_cases h1 : ∀ j : Fin N, j ∉ Set.range f → x j = e (r', v) j
    · have h2 : ¬ ∀ j : Fin N, j ∉ Set.range f → e (r', v) j = y j := fun h =>
        hnot_xy (fun j hj => (h1 j hj).trans (h j hj))
      simp only [liftSubsetMat, ite_of_neg h2, mul_zero]
    · simp only [liftSubsetMat, ite_of_neg h1, zero_mul]

lemma liftSubsetMat_conjTranspose {k N : ℕ} (f : Fin k ↪ Fin N)
    (A : Matrix (QubitVec k) (QubitVec k) ℂ) :
    (liftSubsetMat f A)ᴴ = liftSubsetMat f Aᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, liftSubsetMat]
  by_cases ho : ∀ j : Fin N, j ∉ Set.range f → x j = y j
  · have ho' : ∀ j : Fin N, j ∉ Set.range f → y j = x j := fun j hj => (ho j hj).symm
    rw [ite_of_pos ho', ite_of_pos ho]
  · have ho' : ¬ ∀ j : Fin N, j ∉ Set.range f → y j = x j := fun h =>
      ho (fun j hj => (h j hj).symm)
    rw [ite_of_neg ho', ite_of_neg ho, star_zero]

lemma liftSubsetMat_mem_unitary {k N : ℕ} (f : Fin k ↪ Fin N)
    {A : Matrix (QubitVec k) (QubitVec k) ℂ} (hA : A ∈ Matrix.unitaryGroup (QubitVec k) ℂ) :
    liftSubsetMat f A ∈ Matrix.unitaryGroup (QubitVec N) ℂ := by
  have hA' : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, liftSubsetMat_conjTranspose,
    liftSubsetMat_mul, hA', liftSubsetMat_one]

lemma liftSubsetMat_sub {k N : ℕ} (f : Fin k ↪ Fin N)
    (A B : Matrix (QubitVec k) (QubitVec k) ℂ) :
    liftSubsetMat f A - liftSubsetMat f B = liftSubsetMat f (A - B) := by
  ext x y
  simp only [Matrix.sub_apply, liftSubsetMat]
  split_ifs <;> simp

lemma liftSubsetMat_smul {k N : ℕ} (f : Fin k ↪ Fin N) (c : ℂ)
    (A : Matrix (QubitVec k) (QubitVec k) ℂ) :
    c • liftSubsetMat f A = liftSubsetMat f (c • A) := by
  ext x y
  simp only [Matrix.smul_apply, liftSubsetMat, smul_eq_mul]
  split_ifs <;> simp

/-- Lifting a `k`-qubit matrix to any `k`-wire subset of `N` qubits preserves L2 operator norm. -/
lemma liftSubsetMat_l2_opNorm_le {k N : ℕ} (f : Fin k ↪ Fin N)
    (A : Matrix (QubitVec k) (QubitVec k) ℂ) :
    ‖liftSubsetMat f A‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftSubsetMat f A) v‖ ≤
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖v‖
  let e := splitSubsetEquiv f
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftSubsetMat f A) v‖ ^ 2 ≤
      (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Equiv.sum_comp e, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    let vr : EuclideanSpace ℂ (QubitVec k) := WithLp.toLp 2 (fun u => v.ofLp (e (r, u)))
    have hvr : ∑ u : QubitVec k, ‖v.ofLp (e (r, u))‖ ^ 2 = ‖vr‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    have hslice : ∑ u : QubitVec k,
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (liftSubsetMat f A) v).ofLp (e (r, u))‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A vr‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 2
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, vr]
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_eq_single r]
      · refine Finset.sum_congr rfl fun u' _ => ?_
        have ho : ∀ j : Fin N, j ∉ Set.range f → e (r, u) j = e (r, u') j := fun j hj => by
          rw [splitSubsetEquiv_apply_not_mem f r u hj, splitSubsetEquiv_apply_not_mem f r u' hj]
        have hu1 : (fun i => e (r, u) (f i)) = u := funext (splitSubsetEquiv_apply_mem f r u)
        have hu2 : (fun i => e (r, u') (f i)) = u' := funext (splitSubsetEquiv_apply_mem f r u')
        simp only [liftSubsetMat, ite_of_pos ho, hu1, hu2]
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun u' _ => ?_
        have hnot : ¬ ∀ j : Fin N, j ∉ Set.range f → e (r, u) j = e (r', u') j := by
          intro hall
          apply hr'
          funext ⟨j, hj⟩
          have := hall j hj
          rw [splitSubsetEquiv_apply_not_mem f r u hj, splitSubsetEquiv_apply_not_mem f r' u' hj] at this
          exact this.symm
        simp only [liftSubsetMat, ite_of_neg hnot, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hslice, hvr, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ vr) 2
  have hnn1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftSubsetMat f A) v‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith only [hsq, hnn1, hnn2]

lemma liftSubsetMat_single {k N : ℕ} (f : Fin k ↪ Fin N) (i : Fin k)
    (G : Matrix Qubit Qubit ℂ) :
    liftSubsetMat f (liftSingleQubitGate i G) = liftSingleQubitGate (f i) G := by
  ext x y
  simp only [liftSubsetMat, liftSingleQubitGate]
  by_cases h1 : ∀ j : Fin N, j ≠ f i → x j = y j
  · have ho : ∀ j : Fin N, j ∉ Set.range f → x j = y j := fun j hj =>
      h1 j (fun h => hj ⟨i, h.symm⟩)
    have hsub : ∀ j : Fin k, j ≠ i → x (f j) = y (f j) := fun j hj =>
      h1 (f j) (f.injective.ne hj)
    rw [ite_of_pos ho, ite_of_pos hsub, ite_of_pos h1]
  · rw [ite_of_neg h1]
    by_cases ho : ∀ j : Fin N, j ∉ Set.range f → x j = y j
    · rw [ite_of_pos ho]
      have hnot : ¬ ∀ j : Fin k, j ≠ i → x (f j) = y (f j) := by
        intro hall
        apply h1
        intro j hji
        by_cases hj : j ∈ Set.range f
        · obtain ⟨u, rfl⟩ := hj
          exact hall u (fun h => hji (congrArg f h))
        · exact ho j hj
      rw [ite_of_neg hnot]
    · rw [ite_of_neg ho]

lemma liftSubsetMat_cnot {k N : ℕ} (f : Fin k ↪ Fin N) (c t : Fin k) :
    liftSubsetMat f (cnotQubitGate c t) = cnotQubitGate (f c) (f t) := by
  ext x y
  simp only [liftSubsetMat, cnotQubitGate]
  by_cases h1 : (∀ j : Fin N, j ≠ f t → x j = y j) ∧
      x (f t) = (if y (f c) = 1 then 1 - y (f t) else y (f t))
  · have ho : ∀ j : Fin N, j ∉ Set.range f → x j = y j := fun j hj =>
      h1.1 j (fun h => hj ⟨t, h.symm⟩)
    have hsub : (∀ j : Fin k, j ≠ t → x (f j) = y (f j)) ∧
        x (f t) = (if y (f c) = 1 then 1 - y (f t) else y (f t)) :=
      ⟨fun j hj => h1.1 (f j) (f.injective.ne hj), h1.2⟩
    rw [ite_of_pos ho, ite_of_pos hsub, ite_of_pos h1]
  · rw [ite_of_neg h1]
    by_cases ho : ∀ j : Fin N, j ∉ Set.range f → x j = y j
    · rw [ite_of_pos ho]
      have hnot : ¬ ((∀ j : Fin k, j ≠ t → x (f j) = y (f j)) ∧
          x (f t) = (if y (f c) = 1 then 1 - y (f t) else y (f t))) := by
        rintro ⟨hall, hft⟩
        apply h1
        refine ⟨fun j hjt => ?_, hft⟩
        by_cases hj : j ∈ Set.range f
        · obtain ⟨u, rfl⟩ := hj
          exact hall u (fun h => hjt (congrArg f h))
        · exact ho j hj
      rw [ite_of_neg hnot]
    · rw [ite_of_neg ho]

lemma evalCliffordTGate_embed {k N : ℕ} (f : Fin k ↪ Fin N) (g : CliffordTGate k) :
    evalCliffordTGate (embedCliffordTGate f g) = liftSubsetMat f (evalCliffordTGate g) := by
  cases g with
  | H i => exact (liftSubsetMat_single f i hadamard1Mat).symm
  | T i => exact (liftSubsetMat_single f i tGate1Mat).symm
  | Tdag i => exact (liftSubsetMat_single f i tDagGate1Mat).symm
  | CNOT c t hne => exact (liftSubsetMat_cnot f c t).symm

lemma evalCliffordTWord_embed {k N : ℕ} (f : Fin k ↪ Fin N) (w : List (CliffordTGate k)) :
    evalCliffordTWord (embedCliffordTWord f w) = liftSubsetMat f (evalCliffordTWord w) := by
  induction w with
  | nil => simp [embedCliffordTWord, evalCliffordTWord, liftSubsetMat_one]
  | cons g gs ih =>
      simp only [embedCliffordTWord, List.map_cons, evalCliffordTWord]
      rw [show List.map (embedCliffordTGate f) gs = embedCliffordTWord f gs from rfl, ih,
        evalCliffordTGate_embed, liftSubsetMat_mul]

/-- Exact gate-level adjoint of a Clifford+T gate. -/
def adjointCliffordTGate {N : ℕ} : CliffordTGate N → CliffordTGate N
  | .H i => .H i
  | .T i => .Tdag i
  | .Tdag i => .T i
  | .CNOT c t hne => .CNOT c t hne

/-- Exact word-level adjoint of a Clifford+T word (reverses order and takes gate adjoints). -/
def adjointCliffordTWord {N : ℕ} (w : List (CliffordTGate N)) : List (CliffordTGate N) :=
  (w.map adjointCliffordTGate).reverse

lemma adjointCliffordTWord_length {N : ℕ} (w : List (CliffordTGate N)) :
    (adjointCliffordTWord w).length = w.length := by
  simp [adjointCliffordTWord]

lemma liftSingleQubitGate_conjTranspose {N : ℕ} (i : Fin N) (G : Matrix Qubit Qubit ℂ) :
    (liftSingleQubitGate i G)ᴴ = liftSingleQubitGate i Gᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, liftSingleQubitGate]
  by_cases ho : ∀ j : Fin N, j ≠ i → x j = y j
  · have ho' : ∀ j : Fin N, j ≠ i → y j = x j := fun j hj => (ho j hj).symm
    rw [ite_of_pos ho', ite_of_pos ho]
  · have ho' : ¬ ∀ j : Fin N, j ≠ i → y j = x j := fun h => ho (fun j hj => (h j hj).symm)
    rw [ite_of_neg ho', ite_of_neg ho, star_zero]

lemma evalCliffordTGate_adjoint {N : ℕ} (g : CliffordTGate N) :
    evalCliffordTGate (adjointCliffordTGate g) = (evalCliffordTGate g)ᴴ := by
  cases g with
  | H i =>
      simp only [adjointCliffordTGate, evalCliffordTGate, liftSingleQubitGate_conjTranspose]
      congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp [hadamard1Mat]
  | T i =>
      simp only [adjointCliffordTGate, evalCliffordTGate, liftSingleQubitGate_conjTranspose]
      congr 1; ext a b; fin_cases a <;> fin_cases b <;>
        simp [tGate1Mat, tDagGate1Mat, ← Complex.exp_conj, map_ofNat]
  | Tdag i =>
      simp only [adjointCliffordTGate, evalCliffordTGate, liftSingleQubitGate_conjTranspose]
      congr 1; ext a b; fin_cases a <;> fin_cases b <;>
        simp [tGate1Mat, tDagGate1Mat, ← Complex.exp_conj, map_ofNat]
  | CNOT c t hne =>
      simp only [adjointCliffordTGate, evalCliffordTGate]
      rw [cnotQubitGate_eq_permMat c t hne, permMat_conjTranspose]
      rfl

lemma evalCliffordTWord_adjoint {N : ℕ} (w : List (CliffordTGate N)) :
    evalCliffordTWord (adjointCliffordTWord w) = (evalCliffordTWord w)ᴴ := by
  induction w with
  | nil => simp [adjointCliffordTWord, evalCliffordTWord]
  | cons g gs ih =>
      simp only [adjointCliffordTWord, List.map_cons, List.reverse_cons, evalCliffordTWord_append,
        evalCliffordTWord, Matrix.mul_one, Matrix.conjTranspose_mul, evalCliffordTGate_adjoint]
      simpa [adjointCliffordTWord] using congrArg (fun X => X * (evalCliffordTGate g)ᴴ) ih

lemma phase_word_mul_sub_le {N : ℕ} (w₁ w₂ : List (CliffordTGate N)) (φ₁ φ₂ : ℝ)
    {U₁ U₂ : Matrix (QubitVec N) (QubitVec N) ℂ}
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (QubitVec N) ℂ) :
    ‖Complex.exp (Complex.I * ((φ₁ + φ₂ : ℝ) : ℂ)) • evalCliffordTWord (w₁ ++ w₂) - U₁ * U₂‖ ≤
      ‖Complex.exp (Complex.I * (φ₁ : ℂ)) • evalCliffordTWord w₁ - U₁‖ +
      ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • evalCliffordTWord w₂ - U₂‖ := by
  rw [evalCliffordTWord_append]
  have hmul : Complex.exp (Complex.I * ((φ₁ + φ₂ : ℝ) : ℂ)) •
      (evalCliffordTWord w₁ * evalCliffordTWord w₂) =
      (Complex.exp (Complex.I * (φ₁ : ℂ)) • evalCliffordTWord w₁) *
      (Complex.exp (Complex.I * (φ₂ : ℂ)) • evalCliffordTWord w₂) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hmul]
  have hW₁ : Complex.exp (Complex.I * (φ₁ : ℂ)) • evalCliffordTWord w₁ ∈
      Matrix.unitaryGroup (QubitVec N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, ← Complex.exp_conj,
      ← Complex.exp_add]
    have h0 : (starRingEnd ℂ) (Complex.I * (φ₁ : ℂ)) + Complex.I * (φ₁ : ℂ) = 0 := by
      simp [Complex.conj_ofReal]
    have h1 : (evalCliffordTWord w₁)ᴴ * evalCliffordTWord w₁ = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (evalCliffordTWord_mem_unitary w₁)
    rw [h0, Complex.exp_zero, one_smul, h1]
  exact unitary_mul_sub_l2_opNorm_le hW₁ hU₂

lemma phase_word_adjoint_sub_le {N : ℕ} (w : List (CliffordTGate N)) (φ : ℝ)
    (U : Matrix (QubitVec N) (QubitVec N) ℂ) :
    ‖Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) • evalCliffordTWord (adjointCliffordTWord w) - Uᴴ‖ =
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w - U‖ := by
  have hconj : Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) • evalCliffordTWord (adjointCliffordTWord w) - Uᴴ =
      (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w - U)ᴴ := by
    rw [evalCliffordTWord_adjoint, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Complex.star_def, ← Complex.exp_conj]
    congr 3; simp [Complex.conj_ofReal]
  rw [hconj, Matrix.l2_opNorm_conjTranspose]

/-- Embed a single-gate finite-precision synthesis call into `N` wires with exact error transfer. -/
lemma embed_finiteSynth_spec (fsk : FiniteSynthSpec) {k N : ℕ} (f : Fin k ↪ Fin N)
    (p : ℕ) (hp : 1 ≤ p) (U_hat : DyadicMat k)
    {U : Matrix (QubitVec k) (QubitVec k) ℂ} (hU : U ∈ Matrix.unitaryGroup (QubitVec k) ℂ)
    (happrox : ∀ x y, ‖decodeDyadicMat (fsk.entryBits k p) U_hat x y - U x y‖ ≤
      (2 : ℝ) ^ (-(fsk.entryBits k p : ℝ))) :
    (embedCliffordTWord f (fsk.synth k p U_hat)).length ≤ fsk.gateCount k p ∧
    ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (embedCliffordTWord f (fsk.synth k p U_hat)) -
        liftSubsetMat f U‖ ≤ (2 : ℝ) ^ (-(p : ℝ)) := by
  refine ⟨by rw [embedCliffordTWord_length]; exact fsk.synth_length_le k p U_hat hp, ?_⟩
  obtain ⟨φ, herr⟩ := fsk.synth_uniform_approx k p U_hat hp U hU happrox
  refine ⟨φ, ?_⟩
  rw [evalCliffordTWord_embed, liftSubsetMat_smul, liftSubsetMat_sub]
  exact (liftSubsetMat_l2_opNorm_le f _).trans herr

end WireEmbedding

/-! ## Section 3: Exact Zero-Error Clifford+T Reversible Primitives -/

section ExactReversibleGadgets

/-- Exact 6-gate Clifford+T Pauli-`X` word on qubit `i`. -/
def pauliXWord {N : ℕ} (i : Fin N) : List (CliffordTGate N) :=
  [.H i, .T i, .T i, .T i, .T i, .H i]

lemma pauliXWord_length {N : ℕ} (i : Fin N) : (pauliXWord i).length = 6 := rfl

lemma evalCliffordTWord_pauliX {N : ℕ} (i : Fin N) :
    evalCliffordTWord (pauliXWord i) = permMat (flipBitEquiv i) := by
  rw [← liftSingleQubitGate_X_eq_permMat, ← hadamard_tPow4_hadamard]
  simp only [pauliXWord, evalCliffordTWord, evalCliffordTGate, Matrix.mul_one,
    liftSingleQubitGate_mul, Matrix.mul_assoc]

/-- Exact 4-gate Clifford+T Pauli-`Z` word on qubit `i` (`Z = T^4 = diag(1, -1)`). -/
def pauliZWord {N : ℕ} (i : Fin N) : List (CliffordTGate N) :=
  [.T i, .T i, .T i, .T i]

lemma pauliZWord_length {N : ℕ} (i : Fin N) : (pauliZWord i).length = 4 := rfl

lemma evalCliffordTWord_pauliZ {N : ℕ} (i : Fin N) :
    evalCliffordTWord (pauliZWord i) =
      Matrix.diagonal (fun x : QubitVec N => if x i = 1 then (-1 : ℂ) else 1) := by
  have ht4 : tGate1Mat * tGate1Mat * tGate1Mat * tGate1Mat = Matrix.diagonal ![(1 : ℂ), -1] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [tGate1Mat, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
    have hpi : Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 +
        Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 = ↑Real.pi * Complex.I := by ring
    rw [hpi, Complex.exp_pi_mul_I]
  have h1 : evalCliffordTWord (pauliZWord i) = liftSingleQubitGate i (Matrix.diagonal ![(1 : ℂ), -1]) := by
    rw [← ht4]
    simp only [pauliZWord, evalCliffordTWord, evalCliffordTGate, Matrix.mul_one,
      liftSingleQubitGate_mul, Matrix.mul_assoc]
  rw [h1]
  ext x y
  simp only [liftSingleQubitGate, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    have htriv : ∀ j : Fin N, j ≠ i → x j = x j := fun _ _ => rfl
    rw [ite_of_pos htriv, ite_of_pos rfl]
    rcases qubit_cases (x i) with hxi | hxi <;> simp [hxi]
  · rw [ite_of_neg hxy]
    by_cases ho : ∀ j : Fin N, j ≠ i → x j = y j
    · have hne : x i ≠ y i := fun h => hxy (funext fun j => if hj : j = i then hj ▸ h else ho j hj)
      rw [ite_of_pos ho, ite_of_neg hne]
    · rw [ite_of_neg ho]

/-- Involutive bit-swap permutation on wires `i, j`. -/
def swapBitsEquiv {N : ℕ} (i j : Fin N) : QubitVec N ≃ QubitVec N where
  toFun := fun x u => if u = i then x j else if u = j then x i else x u
  invFun := fun x u => if u = i then x j else if u = j then x i else x u
  left_inv := fun x => funext fun u => by
    by_cases hui : u = i
    · subst hui; by_cases hij : u = j <;> simp [hij, Ne.symm]
    · by_cases huj : u = j
      · subst huj; simp [hui]
      · simp [hui, huj]
  right_inv := fun x => funext fun u => by
    by_cases hui : u = i
    · subst hui; by_cases hij : u = j <;> simp [hij, Ne.symm]
    · by_cases huj : u = j
      · subst huj; simp [hui]
      · simp [hui, huj]

/-- Exact 3-gate Clifford+T SWAP word between distinct qubits `i, j`. -/
def swapWord {N : ℕ} (i j : Fin N) (hne : i ≠ j) : List (CliffordTGate N) :=
  [.CNOT i j hne, .CNOT j i hne.symm, .CNOT i j hne]

lemma swapWord_length {N : ℕ} (i j : Fin N) (hne : i ≠ j) : (swapWord i j hne).length = 3 := rfl

lemma evalCliffordTWord_swap {N : ℕ} (i j : Fin N) (hne : i ≠ j) :
    evalCliffordTWord (swapWord i j hne) = permMat (swapBitsEquiv i j) := by
  simp only [swapWord, evalCliffordTWord, evalCliffordTGate_cnot, Matrix.mul_one, permMat_mul]
  congr 1
  ext x u
  simp only [Equiv.trans_apply, cnotEquiv, swapBitsEquiv, Equiv.coe_fn_mk]
  by_cases hui : u = i
  · subst hui
    have h1 : ¬ (u = j) := hne
    simp only [h1, ↓reduceIte]
    have hxi := qubit_cases (x u)
    have hxj := qubit_cases (x j)
    rcases hxi with hxi | hxi <;> rcases hxj with hxj | hxj <;> simp [hxi, hxj]
  · by_cases huj : u = j
    · subst huj
      simp only [hne, hne.symm, ↓reduceIte]
      have hxi := qubit_cases (x i)
      have hxj := qubit_cases (x u)
      rcases hxi with hxi | hxi <;> rcases hxj with hxj | hxj <;> simp [hxi, hxj]
    · simp [hui, huj]

/-- Exact 3-qubit Toffoli permutation `|a, b, t⟩ ↦ |a, b, t ⊕ (a ∧ b)⟩`. -/
def toffoli3Equiv : QubitVec 3 ≃ QubitVec 3 where
  toFun := fun x j => if j = 2 then (if x 0 = 1 ∧ x 1 = 1 then 1 - x 2 else x 2) else x j
  invFun := fun x j => if j = 2 then (if x 0 = 1 ∧ x 1 = 1 then 1 - x 2 else x 2) else x j
  left_inv := fun x => funext fun j => by
    fin_cases j <;> simp
    by_cases h01 : x 0 = 1 ∧ x 1 = 1
    · simp only [h01, and_self, ↓reduceIte]
      rcases qubit_cases (x 2) with h2 | h2 <;> simp [h2]
    · simp [h01]
  right_inv := fun x => funext fun j => by
    fin_cases j <;> simp
    by_cases h01 : x 0 = 1 ∧ x 1 = 1
    · simp only [h01, and_self, ↓reduceIte]
      rcases qubit_cases (x 2) with h2 | h2 <;> simp [h2]
    · simp [h01]

/-- Exact 15-gate Clifford+T Toffoli word on 3 qubits `(ctrl0 = 0, ctrl1 = 1, tgt = 2)`,
    with ZERO ancillas, ZERO error, and global phase `1`!
    Decomposed as `CS_{0,1} * (H_2 * CC(-i Z)_{0,1,2} * H_2)`. -/
def toffoli3Word : List (CliffordTGate 3) :=
  -- `CS_{0,1}` (5 gates): `T 0, T 1, CNOT 0 1, T† 1, CNOT 0 1`
  [.CNOT 0 1 (by decide), .Tdag 1, .CNOT 0 1 (by decide), .T 1, .T 0,
   -- `H_2 * CC(-i Z)_{0,1,2} * H_2` (10 gates)
   .H 2, .CNOT 1 2 (by decide), .Tdag 2, .CNOT 0 2 (by decide), .T 2,
   .CNOT 1 2 (by decide), .Tdag 2, .CNOT 0 2 (by decide), .T 2, .H 2]

lemma toffoli3Word_length : toffoli3Word.length = 15 := rfl

private lemma evalCliffordTWord_toffoli3_cs :
    evalCliffordTWord
      ([.CNOT 0 1 (by decide), .Tdag 1, .CNOT 0 1 (by decide), .T 1, .T 0] : List (CliffordTGate 3)) =
    Matrix.diagonal (fun x : QubitVec 3 => if x 0 = 1 ∧ x 1 = 1 then Complex.I else 1) := by
  have hT : ∀ (i : Fin 3), evalCliffordTGate (.T i) =
      Matrix.diagonal (fun x : QubitVec 3 => if x i = 1 then Complex.exp (Complex.I * Real.pi / 4) else 1) := by
    intro i; ext x y
    simp only [evalCliffordTGate, liftSingleQubitGate, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      have htriv : ∀ j : Fin 3, j ≠ i → x j = x j := fun _ _ => rfl
      rw [ite_of_pos htriv, ite_of_pos rfl]
      rcases qubit_cases (x i) with h | h <;> simp [h, tGate1Mat]
    · rw [ite_of_neg hxy]
      by_cases ho : ∀ j : Fin 3, j ≠ i → x j = y j
      · have hne : x i ≠ y i := fun h => hxy (funext fun j => if hj : j = i then hj ▸ h else ho j hj)
        rw [ite_of_pos ho]; simp [tGate1Mat, hne]
      · rw [ite_of_neg ho]
  have hTd : ∀ (i : Fin 3), evalCliffordTGate (.Tdag i) =
      Matrix.diagonal (fun x : QubitVec 3 => if x i = 1 then Complex.exp (-Complex.I * Real.pi / 4) else 1) := by
    intro i; ext x y
    simp only [evalCliffordTGate, liftSingleQubitGate, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      have htriv : ∀ j : Fin 3, j ≠ i → x j = x j := fun _ _ => rfl
      rw [ite_of_pos htriv, ite_of_pos rfl]
      rcases qubit_cases (x i) with h | h <;> simp [h, tDagGate1Mat]
    · rw [ite_of_neg hxy]
      by_cases ho : ∀ j : Fin 3, j ≠ i → x j = y j
      · have hne : x i ≠ y i := fun h => hxy (funext fun j => if hj : j = i then hj ▸ h else ho j hj)
        rw [ite_of_pos ho]; simp [tDagGate1Mat, hne]
      · rw [ite_of_neg ho]
  have hconj : ∀ (π : QubitVec 3 ≃ QubitVec 3) (f : QubitVec 3 → ℂ),
      permMat π * Matrix.diagonal f * permMat π.symm = Matrix.diagonal (fun x => f (π.symm x)) := by
    intro π f; ext x y
    simp only [Matrix.mul_apply, permMat, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (π.symm y)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (π.symm y)]
      · by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy]
      · intro z _ hz; simp [hz]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro z _ hz; simp [hz]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  simp only [evalCliffordTWord, Matrix.mul_one, evalCliffordTGate_cnot, hT, hTd]
  have hsymm : (cnotEquiv (0 : Fin 3) 1 (by decide)).symm = cnotEquiv 0 1 (by decide) := rfl
  have hmid : permMat (cnotEquiv (0 : Fin 3) 1 (by decide)) *
      Matrix.diagonal (fun x : QubitVec 3 => if x 1 = 1 then Complex.exp (-Complex.I * Real.pi / 4) else 1) *
      permMat (cnotEquiv (0 : Fin 3) 1 (by decide)) =
      Matrix.diagonal (fun x : QubitVec 3 =>
        if (if x 0 = 1 then 1 - x 1 else x 1) = 1 then Complex.exp (-Complex.I * Real.pi / 4) else 1) := by
    simpa [hsymm, cnotEquiv] using
      hconj (cnotEquiv (0 : Fin 3) 1 (by decide))
        (fun x => if x 1 = 1 then Complex.exp (-Complex.I * Real.pi / 4) else 1)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hmid, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext x
  rcases qubit_cases (x 0) with h0 | h0 <;> rcases qubit_cases (x 1) with h1 | h1
  · simp [h0, h1]
  · simp only [h0, h1, show (0 : Qubit) ≠ 1 by decide, false_and, ↓reduceIte, mul_one,
      ← Complex.exp_add]
    have h0e : -Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 = 0 := by ring
    rw [h0e, Complex.exp_zero]
  · simp only [h0, h1, show (0 : Qubit) ≠ 1 by decide, and_false, ↓reduceIte, one_mul,
      show (1 : Qubit) - 0 = 1 by decide, ← Complex.exp_add]
    have h0e : -Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 = 0 := by ring
    rw [h0e, Complex.exp_zero]
  · simp only [h0, h1, show (1 : Qubit) - 1 = 0 by decide, show (0 : Qubit) ≠ 1 by decide,
      and_self, ↓reduceIte, one_mul, ← Complex.exp_add]
    have hpi : Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 = ↑Real.pi / 2 * Complex.I := by ring
    rw [hpi, Complex.exp_pi_div_two_mul_I]

private lemma evalCliffordTWord_toffoli3_cciz :
    evalCliffordTWord
      ([.CNOT 1 2 (by decide), .Tdag 2, .CNOT 0 2 (by decide), .T 2,
        .CNOT 1 2 (by decide), .Tdag 2, .CNOT 0 2 (by decide), .T 2] : List (CliffordTGate 3)) =
    Matrix.diagonal (fun x : QubitVec 3 =>
      if x 0 = 1 ∧ x 1 = 1 then (if x 2 = 1 then Complex.I else -Complex.I) else 1) := by
  -- Evaluate the 8-gate alternating CNOT/T product as a single diagonal phase!
  have hT2 : evalCliffordTGate (.T (2 : Fin 3)) =
      Matrix.diagonal (fun x : QubitVec 3 => if x 2 = 1 then Complex.exp (Complex.I * Real.pi / 4) else 1) := by
    ext x y
    simp only [evalCliffordTGate, liftSingleQubitGate, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      have htriv : ∀ j : Fin 3, j ≠ 2 → x j = x j := fun _ _ => rfl
      rw [ite_of_pos htriv, ite_of_pos rfl]
      rcases qubit_cases (x 2) with h | h <;> simp [h, tGate1Mat]
    · rw [ite_of_neg hxy]
      by_cases ho : ∀ j : Fin 3, j ≠ 2 → x j = y j
      · have hne : x 2 ≠ y 2 := fun h => hxy (funext fun j => if hj : j = 2 then hj ▸ h else ho j hj)
        rw [ite_of_pos ho]; simp [tGate1Mat, hne]
      · rw [ite_of_neg ho]
  have hTd2 : evalCliffordTGate (.Tdag (2 : Fin 3)) =
      Matrix.diagonal (fun x : QubitVec 3 => if x 2 = 1 then Complex.exp (-Complex.I * Real.pi / 4) else 1) := by
    ext x y
    simp only [evalCliffordTGate, liftSingleQubitGate, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      have htriv : ∀ j : Fin 3, j ≠ 2 → x j = x j := fun _ _ => rfl
      rw [ite_of_pos htriv, ite_of_pos rfl]
      rcases qubit_cases (x 2) with h | h <;> simp [h, tDagGate1Mat]
    · rw [ite_of_neg hxy]
      by_cases ho : ∀ j : Fin 3, j ≠ 2 → x j = y j
      · have hne : x 2 ≠ y 2 := fun h => hxy (funext fun j => if hj : j = 2 then hj ▸ h else ho j hj)
        rw [ite_of_pos ho]; simp [tDagGate1Mat, hne]
      · rw [ite_of_neg ho]
  have hperm_diag : ∀ (π : QubitVec 3 ≃ QubitVec 3) (f : QubitVec 3 → ℂ),
      permMat π * Matrix.diagonal f = Matrix.diagonal (fun x => f (π.symm x)) * permMat π := by
    intro π f; ext x y
    simp only [Matrix.mul_apply, permMat, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
    · by_cases h : x = π y
      · subst h; simp
      · simp [h]
    · intro z _ hz; simp [hz.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro z _ hz; simp [hz]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  let π0 := cnotEquiv (0 : Fin 3) 2 (by decide)
  let π1 := cnotEquiv (1 : Fin 3) 2 (by decide)
  let dT : QubitVec 3 → ℂ := fun x => if x 2 = 1 then Complex.exp (Complex.I * Real.pi / 4) else 1
  let dTd : QubitVec 3 → ℂ := fun x => if x 2 = 1 then Complex.exp (-Complex.I * Real.pi / 4) else 1
  have hπ0_symm : π0.symm = π0 := rfl
  have hπ1_symm : π1.symm = π1 := rfl
  have hcomm_π : π0.trans π1 = π1.trans π0 := by
    ext x j; fin_cases j <;> simp [π0, π1, cnotEquiv]
    rcases qubit_cases (x 0) with h0 | h0 <;>
      rcases qubit_cases (x 1) with h1 | h1 <;>
      rcases qubit_cases (x 2) with h2 | h2 <;> simp [h0, h1, h2]
  have hprod_id : permMat π1 * permMat π0 * permMat π1 * permMat π0 = 1 := by
    rw [permMat_mul, permMat_mul, permMat_mul, ← permMat_one]
    congr 1; ext x j
    fin_cases j <;> simp [π0, π1, cnotEquiv]
    rcases qubit_cases (x 0) with h0 | h0 <;>
      rcases qubit_cases (x 1) with h1 | h1 <;>
      rcases qubit_cases (x 2) with h2 | h2 <;> simp [h0, h1, h2]
  -- Push all 4 permutations to the right using `hperm_diag`
  have hstep :
      permMat π1 * Matrix.diagonal dTd * (permMat π0 * Matrix.diagonal dT *
        (permMat π1 * Matrix.diagonal dTd * (permMat π0 * Matrix.diagonal dT))) =
      Matrix.diagonal (fun x => dTd (π1 x) * dT (π0 (π1 x)) * dTd (π1 (π0 (π1 x))) * dT (π0 (π1 (π0 (π1 x))))) *
        (permMat π1 * permMat π0 * permMat π1 * permMat π0) := by
    have h1 : permMat π1 * Matrix.diagonal dTd = Matrix.diagonal (fun x => dTd (π1 x)) * permMat π1 :=
      hperm_diag π1 dTd
    have h2 : permMat π0 * Matrix.diagonal dT = Matrix.diagonal (fun x => dT (π0 x)) * permMat π0 :=
      hperm_diag π0 dT
    have h3 : permMat π1 * Matrix.diagonal (fun x => dT (π0 x)) =
        Matrix.diagonal (fun x => dT (π0 (π1 x))) * permMat π1 := hperm_diag π1 _
    have h4 : permMat π0 * Matrix.diagonal (fun x => dTd (π1 x)) =
        Matrix.diagonal (fun x => dTd (π1 (π0 x))) * permMat π0 := hperm_diag π0 _
    have h5 : permMat π1 * Matrix.diagonal (fun x => dTd (π1 (π0 x))) =
        Matrix.diagonal (fun x => dTd (π1 (π0 (π1 x)))) * permMat π1 := hperm_diag π1 _
    have h6 : permMat π1 * Matrix.diagonal (fun x => dT (π0 x)) =
        Matrix.diagonal (fun x => dT (π0 (π1 x))) * permMat π1 := h3
    have h7 : permMat π0 * Matrix.diagonal (fun x => dT (π0 (π1 x))) =
        Matrix.diagonal (fun x => dT (π0 (π1 (π0 x)))) * permMat π0 := hperm_diag π0 _
    have h8 : permMat π1 * Matrix.diagonal (fun x => dT (π0 (π1 (π0 x)))) =
        Matrix.diagonal (fun x => dT (π0 (π1 (π0 (π1 x))))) * permMat π1 := hperm_diag π1 _
    calc permMat π1 * Matrix.diagonal dTd * (permMat π0 * Matrix.diagonal dT *
            (permMat π1 * Matrix.diagonal dTd * (permMat π0 * Matrix.diagonal dT)))
        = (Matrix.diagonal (fun x => dTd (π1 x)) * permMat π1) *
          ((Matrix.diagonal (fun x => dT (π0 x)) * permMat π0) *
            ((Matrix.diagonal (fun x => dTd (π1 x)) * permMat π1) *
              (Matrix.diagonal (fun x => dT (π0 x)) * permMat π0))) := by rw [h1, h2]
      _ = Matrix.diagonal (fun x => dTd (π1 x)) *
          ((permMat π1 * Matrix.diagonal (fun x => dT (π0 x))) *
            ((permMat π0 * Matrix.diagonal (fun x => dTd (π1 x))) *
              ((permMat π1 * Matrix.diagonal (fun x => dT (π0 x))) * permMat π0))) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun x => dTd (π1 x)) *
          (Matrix.diagonal (fun x => dT (π0 (π1 x))) *
            ((permMat π1 * Matrix.diagonal (fun x => dTd (π1 (π0 x)))) *
              ((permMat π0 * Matrix.diagonal (fun x => dT (π0 (π1 x)))) *
                (permMat π1 * permMat π0)))) := by
            rw [h3, h4]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun x => dTd (π1 x)) *
          (Matrix.diagonal (fun x => dT (π0 (π1 x))) *
            (Matrix.diagonal (fun x => dTd (π1 (π0 (π1 x)))) *
              ((permMat π1 * Matrix.diagonal (fun x => dT (π0 (π1 (π0 x))))) *
                (permMat π0 * (permMat π1 * permMat π0))))) := by
            rw [h5, h7]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun x => dTd (π1 x)) *
          Matrix.diagonal (fun x => dT (π0 (π1 x))) *
          Matrix.diagonal (fun x => dTd (π1 (π0 (π1 x)))) *
          Matrix.diagonal (fun x => dT (π0 (π1 (π0 (π1 x))))) *
          (permMat π1 * permMat π0 * permMat π1 * permMat π0) := by
            rw [h8]; simp only [Matrix.mul_assoc]
      _ = _ := by
            simp only [Matrix.diagonal_mul_diagonal]
  have hword : evalCliffordTWord
      ([.CNOT 1 2 (by decide), .Tdag 2, .CNOT 0 2 (by decide), .T 2,
        .CNOT 1 2 (by decide), .Tdag 2, .CNOT 0 2 (by decide), .T 2] : List (CliffordTGate 3)) =
      permMat π1 * Matrix.diagonal dTd * (permMat π0 * Matrix.diagonal dT *
        (permMat π1 * Matrix.diagonal dTd * (permMat π0 * Matrix.diagonal dT))) := by
    simp only [evalCliffordTWord, Matrix.mul_one, evalCliffordTGate_cnot, hT2, hTd2, Matrix.mul_assoc]
    rfl
  rw [hword, hstep, hprod_id, Matrix.mul_one]
  congr 1; funext x
  rcases qubit_cases (x 0) with h0 | h0 <;>
    rcases qubit_cases (x 1) with h1 | h1 <;>
    rcases qubit_cases (x 2) with h2 | h2
  · simp [π0, π1, cnotEquiv, dT, dTd, h0, h1, h2]
  · simp only [π0, π1, cnotEquiv, dT, dTd, h0, h1, h2, Equiv.coe_fn_mk,
      show (0 : Qubit) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, false_and, ↓reduceIte, ← Complex.exp_add]
    have h0e : -Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 +
        -Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 = 0 := by ring
    rw [h0e, Complex.exp_zero]
  · simp only [π0, π1, cnotEquiv, dT, dTd, h0, h1, h2, Equiv.coe_fn_mk,
      show (0 : Qubit) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (1 : Qubit) - 0 = 1 by decide,
      show (1 : Qubit) - 1 = 0 by decide, false_and, ↓reduceIte, mul_one, ← Complex.exp_add]
    have h0e : -Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 = 0 := by ring
    rw [h0e, Complex.exp_zero]
  · simp only [π0, π1, cnotEquiv, dT, dTd, h0, h1, h2, Equiv.coe_fn_mk,
      show (0 : Qubit) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (1 : Qubit) - 0 = 1 by decide,
      show (1 : Qubit) - 1 = 0 by decide, false_and, ↓reduceIte, one_mul, mul_one, ← Complex.exp_add]
    have h0e : -Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 = 0 := by ring
    rw [h0e, Complex.exp_zero]
  · simp only [π0, π1, cnotEquiv, dT, dTd, h0, h1, h2, Equiv.coe_fn_mk,
      show (0 : Qubit) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (1 : Qubit) - 0 = 1 by decide,
      show (1 : Qubit) - 1 = 0 by decide, and_false, ↓reduceIte, one_mul, mul_one, ← Complex.exp_add]
    have h0e : Complex.I * ↑Real.pi / 4 + -Complex.I * ↑Real.pi / 4 = 0 := by ring
    rw [h0e, Complex.exp_zero]
  · simp only [π0, π1, cnotEquiv, dT, dTd, h0, h1, h2, Equiv.coe_fn_mk,
      show (0 : Qubit) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (1 : Qubit) - 0 = 1 by decide,
      show (1 : Qubit) - 1 = 0 by decide, and_false, ↓reduceIte, mul_one, ← Complex.exp_add]
    have h0e : -Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 = 0 := by ring
    rw [h0e, Complex.exp_zero]
  · simp only [π0, π1, cnotEquiv, dT, dTd, h0, h1, h2, Equiv.coe_fn_mk,
      show (0 : Qubit) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (1 : Qubit) - 0 = 1 by decide,
      show (1 : Qubit) - 1 = 0 by decide, and_self, ↓reduceIte, mul_one, ← Complex.exp_add]
    have hpi : -Complex.I * ↑Real.pi / 4 + -Complex.I * ↑Real.pi / 4 =
        -(↑Real.pi / 2 * Complex.I) := by ring
    rw [hpi, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  · simp only [π0, π1, cnotEquiv, dT, dTd, h0, h1, h2, Equiv.coe_fn_mk,
      show (0 : Qubit) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (1 : Qubit) - 0 = 1 by decide,
      show (1 : Qubit) - 1 = 0 by decide, and_self, ↓reduceIte, one_mul, mul_one, ← Complex.exp_add]
    have hpi : Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 =
        ↑Real.pi / 2 * Complex.I := by ring
    rw [hpi, Complex.exp_pi_div_two_mul_I]

/-- **Exact 15-gate Clifford+T Toffoli theorem:** `evalCliffordTWord toffoli3Word = permMat toffoli3Equiv`. -/
theorem evalCliffordTWord_toffoli3 :
    evalCliffordTWord toffoli3Word = permMat toffoli3Equiv := by
  have hsplit : toffoli3Word =
      [.CNOT 0 1 (by decide), .Tdag 1, .CNOT 0 1 (by decide), .T 1, .T 0] ++
      ([.H 2] ++
        ([.CNOT 1 2 (by decide), .Tdag 2, .CNOT 0 2 (by decide), .T 2,
          .CNOT 1 2 (by decide), .Tdag 2, .CNOT 0 2 (by decide), .T 2] ++ [.H 2])) := rfl
  rw [hsplit, evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_append,
    evalCliffordTWord_toffoli3_cs, evalCliffordTWord_toffoli3_cciz]
  simp only [evalCliffordTWord, evalCliffordTGate, Matrix.mul_one]
  -- Now evaluate `(CS) * (H_2 * CC(-i Z) * H_2)` entrywise!
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext x y
  rw [Matrix.diagonal_mul, liftSingleQubitGate_mul_left]
  simp only [Matrix.diagonal_mul, liftSingleQubitGate]
  by_cases ho : ∀ j : Fin 3, j ≠ 2 → x j = y j
  · have h0 : ∀ j : Fin 3, j ≠ 2 → Function.update x 2 0 j = y j := fun j hj => by simp [hj, ho j hj]
    have h1 : ∀ j : Fin 3, j ≠ 2 → Function.update x 2 1 j = y j := fun j hj => by simp [hj, ho j hj]
    have h00 : Function.update x 2 0 0 = x 0 := Function.update_of_ne (by decide) _ _
    have h01 : Function.update x 2 0 1 = x 1 := Function.update_of_ne (by decide) _ _
    have h10 : Function.update x 2 1 0 = x 0 := Function.update_of_ne (by decide) _ _
    have h11 : Function.update x 2 1 1 = x 1 := Function.update_of_ne (by decide) _ _
    simp only [ite_of_pos h0, ite_of_pos h1, h00, h01, h10, h11, Function.update_self]
    have hxy_iff : x = toffoli3Equiv y ↔ x 2 = (if x 0 = 1 ∧ x 1 = 1 then 1 - y 2 else y 2) := by
      have hx0y : x 0 = y 0 := ho 0 (by decide)
      have hx1y : x 1 = y 1 := ho 1 (by decide)
      constructor
      · intro h; have := congrFun h 2; simpa [toffoli3Equiv, hx0y, hx1y] using this
      · intro h; funext j; fin_cases j
        · exact hx0y
        · exact hx1y
        · simpa [toffoli3Equiv, hx0y, hx1y] using h
    simp only [permMat, hxy_iff]
    have hsq2' : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by rw [sq]; exact hsq2
    by_cases h01c : x 0 = 1 ∧ x 1 = 1
    · simp only [h01c, ↓reduceIte]
      rcases qubit_cases (x 2) with hx2 | hx2 <;>
        rcases qubit_cases (y 2) with hy2 | hy2 <;>
        (simp [hx2, hy2, hadamard1Mat]; try (ring_nf; rw [Complex.I_sq, hsq2']; norm_num))
    · simp only [h01c, ↓reduceIte, one_mul]
      rcases qubit_cases (x 2) with hx2 | hx2 <;>
        rcases qubit_cases (y 2) with hy2 | hy2 <;>
        (simp [hx2, hy2, hadamard1Mat]; try (ring_nf; rw [hsq2']; norm_num))
  · have h0 : ¬ ∀ j : Fin 3, j ≠ 2 → Function.update x 2 0 j = y j := fun h =>
      ho (fun j hj => by simpa [hj] using h j hj)
    have h1 : ¬ ∀ j : Fin 3, j ≠ 2 → Function.update x 2 1 j = y j := fun h =>
      ho (fun j hj => by simpa [hj] using h j hj)
    have hne : x ≠ toffoli3Equiv y := fun h =>
      ho (fun j hj => by simpa [toffoli3Equiv, hj] using congrFun h j)
    simp [ite_of_neg h0, ite_of_neg h1, permMat, hne]

/-- Embedded 3-wire injection `(a, b, t) ↪ Fin N`. -/
def tripleEmb {N : ℕ} (a b t : Fin N) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) : Fin 3 ↪ Fin N where
  toFun := ![a, b, t]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]

/-- Involutive Toffoli permutation on wires `(a, b, t)` of an `N`-qubit register. -/
def toffoliEquiv {N : ℕ} (a b t : Fin N) (hat : a ≠ t) (hbt : b ≠ t) : QubitVec N ≃ QubitVec N where
  toFun := fun x j => if j = t then (if x a = 1 ∧ x b = 1 then 1 - x t else x t) else x j
  invFun := fun x j => if j = t then (if x a = 1 ∧ x b = 1 then 1 - x t else x t) else x j
  left_inv := fun x => funext fun j => by
    by_cases hjt : j = t
    · subst hjt; simp only [hat, hbt, ↓reduceIte]
      by_cases hab : x a = 1 ∧ x b = 1
      · simp only [hab, and_self, ↓reduceIte]
        rcases qubit_cases (x j) with h | h <;> simp [h]
      · simp [hab]
    · simp [hjt]
  right_inv := fun x => funext fun j => by
    by_cases hjt : j = t
    · subst hjt; simp only [hat, hbt, ↓reduceIte]
      by_cases hab : x a = 1 ∧ x b = 1
      · simp only [hab, and_self, ↓reduceIte]
        rcases qubit_cases (x j) with h | h <;> simp [h]
      · simp [hab]
    · simp [hjt]

/-- Exact 15-gate Clifford+T Toffoli word on arbitrary distinct wires `(a, b, t)` of `Fin N`. -/
def toffoliWord {N : ℕ} (a b t : Fin N) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    List (CliffordTGate N) :=
  embedCliffordTWord (tripleEmb a b t hab hat hbt) toffoli3Word

lemma toffoliWord_length {N : ℕ} (a b t : Fin N) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (toffoliWord a b t hab hat hbt).length = 15 := by
  simp [toffoliWord, embedCliffordTWord_length, toffoli3Word_length]

lemma evalCliffordTWord_toffoli {N : ℕ} (a b t : Fin N) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    evalCliffordTWord (toffoliWord a b t hab hat hbt) = permMat (toffoliEquiv a b t hat hbt) := by
  rw [toffoliWord, evalCliffordTWord_embed, evalCliffordTWord_toffoli3]
  ext x y
  simp only [liftSubsetMat, permMat]
  let f := tripleEmb a b t hab hat hbt
  have hf0 : f 0 = a := rfl
  have hf1 : f 1 = b := rfl
  have hf2 : f 2 = t := rfl
  have hiff : ((∀ j : Fin N, j ∉ Set.range f → x j = y j) ∧
      (fun i => x (f i)) = toffoli3Equiv (fun i => y (f i))) ↔
      x = toffoliEquiv a b t hat hbt y := by
    constructor
    · rintro ⟨ho, hsub⟩
      funext j
      by_cases hj : j ∈ Set.range f
      · obtain ⟨i, rfl⟩ := hj
        have hi := congrFun hsub i
        fin_cases i
        · simpa [hf0, toffoli3Equiv, toffoliEquiv, hat] using hi
        · simpa [hf1, toffoli3Equiv, toffoliEquiv, hbt] using hi
        · simpa [hf0, hf1, hf2, toffoli3Equiv, toffoliEquiv] using hi
      · have hjt : j ≠ t := fun h => hj ⟨2, h ▸ hf2⟩
        simpa [toffoliEquiv, hjt] using ho j hj
    · rintro rfl
      refine ⟨fun j hj => ?_, funext fun i => ?_⟩
      · have hjt : j ≠ t := fun h => hj ⟨2, h ▸ hf2⟩
        simp [toffoliEquiv, hjt]
      · fin_cases i
        · simp [hf0, toffoli3Equiv, toffoliEquiv, hat]
        · simp [hf1, toffoli3Equiv, toffoliEquiv, hbt]
        · simp [hf0, hf1, hf2, toffoli3Equiv, toffoliEquiv]
  by_cases h : x = toffoliEquiv a b t hat hbt y
  · rw [ite_of_pos h, ite_of_pos (hiff.mpr h).1, ite_of_pos (hiff.mpr h).2]
  · rw [ite_of_neg h]
    by_cases ho : ∀ j : Fin N, j ∉ Set.range f → x j = y j
    · rw [ite_of_pos ho]
      have hne : (fun i => x (f i)) ≠ toffoli3Equiv (fun i => y (f i)) := fun hs =>
        h (hiff.mp ⟨ho, hs⟩)
      rw [ite_of_neg hne]
    · rw [ite_of_neg ho]

/-- Involutive Fredkin (controlled-SWAP) permutation on wires `(c, i, j)`. -/
def cswapEquiv {N : ℕ} (c i j : Fin N) (hci : c ≠ i) (hcj : c ≠ j) : QubitVec N ≃ QubitVec N where
  toFun := fun x u =>
    if x c = 1 then (if u = i then x j else if u = j then x i else x u) else x u
  invFun := fun x u =>
    if x c = 1 then (if u = i then x j else if u = j then x i else x u) else x u
  left_inv := fun x => funext fun u => by
    by_cases hc : x c = 1
    · have hcc' : (if c = i then x j else if c = j then x i else (1 : Qubit)) = 1 := by
        simp [hci, hcj]
      simp only [hc, ↓reduceIte, hcc']
      by_cases hui : u = i
      · subst hui; by_cases hij : u = j <;> simp [hij, Ne.symm]
      · by_cases huj : u = j
        · subst huj; simp [hui]
        · simp [hui, huj]
    · simp [hc]
  right_inv := fun x => funext fun u => by
    by_cases hc : x c = 1
    · have hcc' : (if c = i then x j else if c = j then x i else (1 : Qubit)) = 1 := by
        simp [hci, hcj]
      simp only [hc, ↓reduceIte, hcc']
      by_cases hui : u = i
      · subst hui; by_cases hij : u = j <;> simp [hij, Ne.symm]
      · by_cases huj : u = j
        · subst huj; simp [hui]
        · simp [hui, huj]
    · simp [hc]

/-- Exact 17-gate Clifford+T Fredkin (controlled-SWAP) word on distinct wires `(c, i, j)`. -/
def cswapWord {N : ℕ} (c i j : Fin N) (hci : c ≠ i) (hcj : c ≠ j) (hij : i ≠ j) :
    List (CliffordTGate N) :=
  [.CNOT j i hij.symm] ++ toffoliWord c i j hci hcj hij ++ [.CNOT j i hij.symm]

lemma cswapWord_length {N : ℕ} (c i j : Fin N) (hci : c ≠ i) (hcj : c ≠ j) (hij : i ≠ j) :
    (cswapWord c i j hci hcj hij).length = 17 := by
  simp [cswapWord, toffoliWord_length]

lemma evalCliffordTWord_cswap {N : ℕ} (c i j : Fin N) (hci : c ≠ i) (hcj : c ≠ j) (hij : i ≠ j) :
    evalCliffordTWord (cswapWord c i j hci hcj hij) = permMat (cswapEquiv c i j hci hcj) := by
  simp only [cswapWord, evalCliffordTWord_append, evalCliffordTWord, evalCliffordTGate_cnot,
    Matrix.mul_one, evalCliffordTWord_toffoli, permMat_mul]
  congr 1
  ext x u
  simp only [Equiv.trans_apply, cnotEquiv, toffoliEquiv, cswapEquiv, Equiv.coe_fn_mk]
  by_cases huc : u = c
  · subst huc; simp [hci, hcj]
  · by_cases hui : u = i
    · subst hui
      rcases qubit_cases (x c) with hc | hc <;>
        rcases qubit_cases (x u) with hi | hi <;>
        rcases qubit_cases (x j) with hj | hj <;>
        simp [hc, hi, hj, hij, hij.symm, hci]
    · by_cases huj : u = j
      · subst huj
        rcases qubit_cases (x c) with hc | hc <;>
          rcases qubit_cases (x i) with hi | hi <;>
          rcases qubit_cases (x u) with hj | hj <;>
          simp [hc, hi, hj, hij.symm, hci]
      · simp [hui, huj]

/-- Generic compute-act-uncompute theorem for permutation words:
    if `w_c` computes `π_c` and `w_a` applies `π_a`, then `adjoint w_c ++ w_a ++ w_c`
    applies `π_c⁻¹ ∘ π_a ∘ π_c`. -/
lemma evalCliffordTWord_compute_act_uncompute {N : ℕ}
    (w_c w_a : List (CliffordTGate N)) (π_c π_a : QubitVec N ≃ QubitVec N)
    (hc : evalCliffordTWord w_c = permMat π_c) (ha : evalCliffordTWord w_a = permMat π_a) :
    evalCliffordTWord (adjointCliffordTWord w_c ++ w_a ++ w_c) =
      permMat ((π_c.trans π_a).trans π_c.symm) := by
  rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_adjoint, hc, ha,
    permMat_conjTranspose, permMat_mul, permMat_mul]
  rfl

/-- Prefix-AND compute circuit for `k` pattern-matched control wires `ctrls` onto `k` clean ancillas `ancs`:
    after running on `x` with `∀ r, x (ancs r) = 0`, we have `x' (ancs r) = 1` iff
    `∀ s ≤ r, x (ctrls s) = pat s`, while all non-ancilla wires are completely unchanged. -/
def prefixMatchCompute {N : ℕ} :
    ∀ (k : ℕ) (ctrls ancs : Fin k → Fin N)
      (_hdisj : ∀ r s, ctrls r ≠ ancs s)
      (_hanc_inj : Function.Injective ancs)
      (_pat : QubitVec k),
      List (CliffordTGate N)
  | 0, _, _, _, _, _ => []
  | 1, ctrls, ancs, hdisj, _, pat =>
      let c0 := ctrls 0
      let a0 := ancs 0
      let flipX : List (CliffordTGate N) := if pat 0 = 0 then pauliXWord c0 else []
      flipX ++ [.CNOT c0 a0 (hdisj 0 0)] ++ flipX
  | k' + 2, ctrls, ancs, hdisj, hanc_inj, pat =>
      let prev := prefixMatchCompute (k' + 1) (fun i => ctrls i.castSucc) (fun i => ancs i.castSucc)
        (fun r s => hdisj r.castSucc s.castSucc)
        (fun _ _ h => Fin.castSucc_injective (k' + 1) (hanc_inj h))
        (fun i => pat i.castSucc)
      let cLast := ctrls (Fin.last (k' + 1))
      let aLast := ancs (Fin.last (k' + 1))
      let aPrev := ancs (Fin.last k').castSucc
      let hne1 : aPrev ≠ cLast := (hdisj (Fin.last (k' + 1)) (Fin.last k').castSucc).symm
      let hne2 : aPrev ≠ aLast := hanc_inj.ne (Fin.castSucc_ne_last (Fin.last k'))
      let hne3 : cLast ≠ aLast := hdisj (Fin.last (k' + 1)) (Fin.last (k' + 1))
      let flipX : List (CliffordTGate N) := if pat (Fin.last (k' + 1)) = 0 then pauliXWord cLast else []
      flipX ++ toffoliWord aPrev cLast aLast hne1 hne2 hne3 ++ flipX ++ prev

lemma prefixMatchCompute_length_le {N : ℕ} :
    ∀ (k : ℕ) (ctrls ancs : Fin k → Fin N)
      (hdisj : ∀ r s, ctrls r ≠ ancs s)
      (hanc_inj : Function.Injective ancs)
      (pat : QubitVec k),
      (prefixMatchCompute k ctrls ancs hdisj hanc_inj pat).length ≤ 27 * k
  | 0, _, _, _, _, _ => by simp [prefixMatchCompute]
  | 1, ctrls, ancs, hdisj, hanc_inj, pat => by
      simp only [prefixMatchCompute, List.length_append, List.length_singleton]
      split_ifs <;> simp [pauliXWord_length]
  | k' + 2, ctrls, ancs, hdisj, hanc_inj, pat => by
      have ih := prefixMatchCompute_length_le (k' + 1)
        (fun i => ctrls i.castSucc) (fun i => ancs i.castSucc)
        (fun r s => hdisj r.castSucc s.castSucc)
        (fun i j h => Fin.castSucc_injective (k' + 1) (hanc_inj h))
        (fun i => pat i.castSucc)
      simp only [prefixMatchCompute, List.length_append, toffoliWord_length]
      split_ifs <;> simp only [pauliXWord_length, List.length_nil] <;> omega

lemma prefixMatchCompute_perm {N : ℕ} :
    ∀ (k : ℕ) (ctrls ancs : Fin k → Fin N)
      (hdisj : ∀ r s, ctrls r ≠ ancs s)
      (hanc_inj : Function.Injective ancs)
      (pat : QubitVec k),
      ∃ π : QubitVec N ≃ QubitVec N,
        evalCliffordTWord (prefixMatchCompute k ctrls ancs hdisj hanc_inj pat) = permMat π ∧
        (∀ x u, u ∉ Set.range ancs → π x u = x u) ∧
        (∀ x, (∀ r : Fin k, x (ancs r) = 0) →
          ∀ r : Fin k, π x (ancs r) = if ∀ s : Fin k, s ≤ r → x (ctrls s) = pat s then 1 else 0)
  | 0, _, _, _, _, _ =>
      ⟨Equiv.refl _, by simp [prefixMatchCompute, evalCliffordTWord, permMat_one],
        fun _ _ _ => rfl, fun _ _ r => Fin.elim0 r⟩
  | 1, ctrls, ancs, hdisj, hanc_inj, pat => by
      let c0 := ctrls 0
      let a0 := ancs 0
      let hca : c0 ≠ a0 := hdisj 0 0
      let π_x : QubitVec N ≃ QubitVec N :=
        if pat 0 = 0 then flipBitEquiv c0 else Equiv.refl _
      let π : QubitVec N ≃ QubitVec N := (π_x.trans (cnotEquiv c0 a0 hca)).trans π_x
      refine ⟨π, ?_, ?_, ?_⟩
      · simp only [prefixMatchCompute, evalCliffordTWord_append, evalCliffordTWord,
          evalCliffordTGate_cnot, Matrix.mul_one]
        have hfx : evalCliffordTWord (if pat 0 = 0 then pauliXWord c0 else []) = permMat π_x := by
          dsimp only [π_x]; split_ifs
          · exact evalCliffordTWord_pauliX c0
          · simp [evalCliffordTWord, permMat_one]
        rw [hfx, Matrix.mul_assoc, permMat_mul, permMat_mul]
      · intro x u hu
        have hua : u ≠ a0 := fun h => hu ⟨0, h.symm⟩
        dsimp only [π, π_x, Equiv.trans_apply]
        split_ifs with hp
        · simp only [flipBitEquiv, cnotEquiv, Equiv.coe_fn_mk]
          by_cases huc : u = c0
          · subst huc; simp only [Function.update_self, ite_of_neg hua]
            rcases qubit_cases (x c0) with h | h <;> simp [h]
          · simp [huc, hua]
        · simp [cnotEquiv, hua]
      · intro x hzero r
        have hr0 : r = 0 := Subsingleton.elim r 0
        subst hr0
        have ha0 : x a0 = 0 := hzero 0
        have hfin1 : (∀ s : Fin 1, s ≤ 0 → x (ctrls s) = pat s) ↔ x c0 = pat 0 :=
          ⟨fun h => h 0 le_rfl, fun h s _ => by simpa [Subsingleton.elim s 0, c0] using h⟩
        have hite : (if ∀ s : Fin 1, s ≤ 0 → x (ctrls s) = pat s then (1 : Qubit) else 0) =
            if x c0 = pat 0 then 1 else 0 := by
          by_cases h : x c0 = pat 0
          · rw [ite_of_pos (hfin1.mpr h), ite_of_pos h]
          · rw [ite_of_neg (mt hfin1.mp h), ite_of_neg h]
        rw [hite]
        change π x a0 = _
        dsimp only [π, π_x, Equiv.trans_apply]
        by_cases hp : pat 0 = 0
        · simp only [hp, ↓reduceIte, flipBitEquiv, cnotEquiv, Equiv.coe_fn_mk,
            Function.update_of_ne hca.symm, Function.update_self, ha0]
          rcases qubit_cases (x c0) with hc | hc <;> simp [hc]
        · have hp1 : pat 0 = 1 := by rcases qubit_cases (pat 0) with h | h <;> simp_all
          simp only [hp, ↓reduceIte, Equiv.refl_apply, cnotEquiv, Equiv.coe_fn_mk, ha0]
          rcases qubit_cases (x c0) with hc | hc <;> simp [hc, hp1]
  | k' + 2, ctrls, ancs, hdisj, hanc_inj, pat => by
      obtain ⟨π_prev, heval_prev, hout_prev, hclean_prev⟩ :=
        prefixMatchCompute_perm (k' + 1) (fun i => ctrls i.castSucc) (fun i => ancs i.castSucc)
          (fun r s => hdisj r.castSucc s.castSucc)
          (fun i j h => Fin.castSucc_injective (k' + 1) (hanc_inj h))
          (fun i => pat i.castSucc)
      let cLast := ctrls (Fin.last (k' + 1))
      let aLast := ancs (Fin.last (k' + 1))
      let aPrev := ancs (Fin.last k').castSucc
      have hne1 : aPrev ≠ cLast := (hdisj (Fin.last (k' + 1)) (Fin.last k').castSucc).symm
      have hne2 : aPrev ≠ aLast := hanc_inj.ne (by simp [Fin.ext_iff])
      have hne3 : cLast ≠ aLast := hdisj (Fin.last (k' + 1)) (Fin.last (k' + 1))
      let π_x : QubitVec N ≃ QubitVec N :=
        if pat (Fin.last (k' + 1)) = 0 then flipBitEquiv cLast else Equiv.refl _
      let π_step : QubitVec N ≃ QubitVec N :=
        (π_x.trans (toffoliEquiv aPrev cLast aLast hne2 hne3)).trans π_x
      let π : QubitVec N ≃ QubitVec N := π_prev.trans π_step
      have hstep_out : ∀ z u, u ≠ aLast → π_step z u = z u := fun z u hu => by
        dsimp only [π_step, π_x, Equiv.trans_apply]
        split_ifs with hp
        · simp only [flipBitEquiv, toffoliEquiv, Equiv.coe_fn_mk]
          by_cases huc : u = cLast
          · subst huc; simp only [Function.update_self, ite_of_neg hu]
            rcases qubit_cases (z cLast) with h | h <;> simp [h]
          · simp [huc, hu]
        · simp [toffoliEquiv, hu]
      refine ⟨π, ?_, ?_, ?_⟩
      · simp only [prefixMatchCompute, evalCliffordTWord_append, evalCliffordTWord_toffoli, heval_prev]
        have hfx : evalCliffordTWord (if pat (Fin.last (k' + 1)) = 0 then pauliXWord cLast else []) =
            permMat π_x := by
          dsimp only [π_x]; split_ifs
          · exact evalCliffordTWord_pauliX cLast
          · simp [evalCliffordTWord, permMat_one]
        rw [hfx, Matrix.mul_assoc, Matrix.mul_assoc, permMat_mul, permMat_mul, permMat_mul]
        rfl
      · intro x u hu
        have hua : u ≠ aLast := fun h => hu ⟨Fin.last (k' + 1), h.symm⟩
        have hup : u ∉ Set.range (fun i : Fin (k' + 1) => ancs i.castSucc) := by
          rintro ⟨i, rfl⟩; exact hu ⟨i.castSucc, rfl⟩
        dsimp only [π, Equiv.trans_apply]
        rw [hstep_out _ u hua, hout_prev x u hup]
      · intro x hzero r
        dsimp only [π, Equiv.trans_apply]
        cases r using Fin.lastCases with
        | cast r' =>
            have hne_r : ancs r'.castSucc ≠ aLast := hanc_inj.ne (Fin.castSucc_ne_last r')
            rw [hstep_out _ _ hne_r,
              hclean_prev x (fun i => hzero i.castSucc) r']
            congr 1
            exact propext ⟨fun h s hs => by
                have hlt : s.val < k' + 1 := lt_of_le_of_lt hs r'.isLt
                exact h ⟨s.val, hlt⟩ (by exact hs),
              fun h s hs => h s.castSucc hs⟩
        | last =>
            have hc_eq : π_prev x cLast = x cLast :=
              hout_prev x cLast (fun ⟨i, hi⟩ => hdisj (Fin.last (k' + 1)) i.castSucc hi.symm)
            have ha_eq : π_prev x aLast = 0 := by
              rw [hout_prev x aLast (fun ⟨i, hi⟩ => hanc_inj.ne (Fin.castSucc_ne_last i) hi)]
              exact hzero (Fin.last (k' + 1))
            have hp_eq : π_prev x aPrev =
                if ∀ s : Fin (k' + 1), s ≤ Fin.last k' → x (ctrls s.castSucc) = pat s.castSucc then 1 else 0 :=
              hclean_prev x (fun i => hzero i.castSucc) (Fin.last k')
            have hall_iff : (∀ s : Fin (k' + 2), s ≤ Fin.last (k' + 1) → x (ctrls s) = pat s) ↔
                ((∀ s : Fin (k' + 1), s ≤ Fin.last k' → x (ctrls s.castSucc) = pat s.castSucc) ∧
                  x cLast = pat (Fin.last (k' + 1))) := by
              constructor
              · intro h; exact ⟨fun s _ => h s.castSucc (Fin.le_last _), h (Fin.last _) le_rfl⟩
              · rintro ⟨h1, h2⟩ s _
                cases s using Fin.lastCases with
                | cast s' => exact h1 s' (Fin.le_last _)
                | last => exact h2
            have hite : (if ∀ s : Fin (k' + 2), s ≤ Fin.last (k' + 1) → x (ctrls s) = pat s then (1 : Qubit) else 0) =
                if (∀ s : Fin (k' + 1), s ≤ Fin.last k' → x (ctrls s.castSucc) = pat s.castSucc) ∧
                  x cLast = pat (Fin.last (k' + 1)) then 1 else 0 := by
              by_cases h : (∀ s : Fin (k' + 1), s ≤ Fin.last k' → x (ctrls s.castSucc) = pat s.castSucc) ∧
                  x cLast = pat (Fin.last (k' + 1))
              · rw [ite_of_pos (hall_iff.mpr h), ite_of_pos h]
              · rw [ite_of_neg (mt hall_iff.mp h), ite_of_neg h]
            rw [hite]
            change π_step (π_prev x) aLast = _
            dsimp only [π_step, π_x, Equiv.trans_apply]
            by_cases hp : pat (Fin.last (k' + 1)) = 0
            · simp only [hp, ↓reduceIte, flipBitEquiv, toffoliEquiv, Equiv.coe_fn_mk,
                Function.update_of_ne hne3.symm, Function.update_of_ne hne1,
                Function.update_self, hc_eq, ha_eq, hp_eq]
              by_cases hprev_ok : ∀ s : Fin (k' + 1), s ≤ Fin.last k' → x (ctrls s.castSucc) = pat s.castSucc
              · rw [ite_of_pos hprev_ok]
                rcases qubit_cases (x cLast) with hcl | hcl <;> (simp [hcl]; try exact hprev_ok)
              · simp [hprev_ok]
            · have hp1 : pat (Fin.last (k' + 1)) = 1 := by
                rcases qubit_cases (pat (Fin.last (k' + 1))) with h | h <;> simp_all
              simp only [hp, ↓reduceIte, Equiv.refl_apply, toffoliEquiv, Equiv.coe_fn_mk,
                hc_eq, ha_eq, hp_eq]
              by_cases hprev_ok : ∀ s : Fin (k' + 1), s ≤ Fin.last k' → x (ctrls s.castSucc) = pat s.castSucc
              · rw [ite_of_pos hprev_ok]
                rcases qubit_cases (x cLast) with hcl | hcl <;> (simp [hcl, hp1]; try exact hprev_ok)
              · simp [hprev_ok]

/-- **Exact multi-controlled `X` matching any `k`-bit pattern (`mcxPatternWord`):**
    Flips `tgt` iff `∀ r, x (ctrls r) = pat r`, using `k` clean ancillas (all returned to `0`)
    and `≤ 54 * k + 6` Clifford+T gates with ZERO error and global phase `1`! -/
def mcxPatternWord {N : ℕ} (k : ℕ) (ctrls ancs : Fin k → Fin N) (tgt : Fin N)
    (hdisj : ∀ r s, ctrls r ≠ ancs s)
    (hanc_inj : Function.Injective ancs)
    (ht_anc : ∀ s, tgt ≠ ancs s)
    (pat : QubitVec k) : List (CliffordTGate N) :=
  match k with
  | 0 => pauliXWord tgt
  | k' + 1 =>
      let w_c := prefixMatchCompute (k' + 1) ctrls ancs hdisj hanc_inj pat
      let aTop := ancs (Fin.last k')
      adjointCliffordTWord w_c ++ [.CNOT aTop tgt (ht_anc (Fin.last k')).symm] ++ w_c

lemma mcxPatternWord_length_le {N : ℕ} (k : ℕ) (ctrls ancs : Fin k → Fin N) (tgt : Fin N)
    (hdisj : ∀ r s, ctrls r ≠ ancs s) (hanc_inj : Function.Injective ancs)
    (ht_anc : ∀ s, tgt ≠ ancs s) (pat : QubitVec k) :
    (mcxPatternWord k ctrls ancs tgt hdisj hanc_inj ht_anc pat).length ≤ 54 * k + 6 := by
  cases k with
  | zero => simp [mcxPatternWord, pauliXWord_length]
  | succ k' =>
      have hc := prefixMatchCompute_length_le (k' + 1) ctrls ancs hdisj hanc_inj pat
      simp only [mcxPatternWord, List.length_append, adjointCliffordTWord_length, List.length_singleton]
      omega

/-- Exact specification of `mcxPatternWord` on every state with clean ancillas `0`. -/
theorem evalCliffordTWord_mcxPattern {N : ℕ} (k : ℕ) (ctrls ancs : Fin k → Fin N) (tgt : Fin N)
    (hdisj : ∀ r s, ctrls r ≠ ancs s) (hanc_inj : Function.Injective ancs)
    (ht_anc : ∀ s, tgt ≠ ancs s) (ht_ctrl : ∀ r, tgt ≠ ctrls r) (pat : QubitVec k) :
    ∃ π : QubitVec N ≃ QubitVec N,
      evalCliffordTWord (mcxPatternWord k ctrls ancs tgt hdisj hanc_inj ht_anc pat) = permMat π ∧
      ∀ x : QubitVec N, (∀ r : Fin k, x (ancs r) = 0) →
        π x = Function.update x tgt
          (if ∀ r : Fin k, x (ctrls r) = pat r then 1 - x tgt else x tgt) := by
  cases k with
  | zero =>
      refine ⟨flipBitEquiv tgt, evalCliffordTWord_pauliX tgt, fun x _ => ?_⟩
      funext j
      by_cases hj : j = tgt
      · subst hj; simp [flipBitEquiv]
      · simp [flipBitEquiv, hj]
  | succ k' =>
      obtain ⟨π_c, heval_c, hout_c, hclean_c⟩ :=
        prefixMatchCompute_perm (k' + 1) ctrls ancs hdisj hanc_inj pat
      let aTop := ancs (Fin.last k')
      let π_a := cnotEquiv aTop tgt (ht_anc (Fin.last k')).symm
      refine ⟨(π_c.trans π_a).trans π_c.symm, ?_, ?_⟩
      · dsimp only [mcxPatternWord]
        exact evalCliffordTWord_compute_act_uncompute _ _ π_c π_a heval_c
          (by simp [evalCliffordTWord, evalCliffordTGate_cnot, π_a, aTop])
      · intro x hzero
        let x' : QubitVec N := Function.update x tgt
          (if ∀ r : Fin (k' + 1), x (ctrls r) = pat r then 1 - x tgt else x tgt)
        have hx'_zero : ∀ r : Fin (k' + 1), x' (ancs r) = 0 := fun r => by
          simp [x', (ht_anc r).symm, hzero r]
        have hx'_ctrl : ∀ r : Fin (k' + 1), x' (ctrls r) = x (ctrls r) := fun r => by
          simp [x', (ht_ctrl r).symm]
        have hπ_eq : π_c x' = π_a (π_c x) := by
          funext u
          by_cases hu : u ∈ Set.range ancs
          · obtain ⟨r, rfl⟩ := hu
            have hne_t : ancs r ≠ tgt := (ht_anc r).symm
            rw [hclean_c x' hx'_zero r]
            simp only [π_a, cnotEquiv, Equiv.coe_fn_mk, hne_t, ↓reduceIte]
            rw [hclean_c x hzero r]
            congr 1; exact propext ⟨fun h s hs => by simpa [hx'_ctrl s] using h s hs,
              fun h s hs => by simpa [hx'_ctrl s] using h s hs⟩
          · rw [hout_c x' u hu]
            by_cases hut : u = tgt
            · subst hut
              have htop : π_c x aTop = if ∀ r : Fin (k' + 1), x (ctrls r) = pat r then 1 else 0 := by
                have := hclean_c x hzero (Fin.last k')
                simpa [aTop, Fin.le_last] using this
              have ht_out : π_c x u = x u := hout_c x u hu
              simp only [x', Function.update_self, π_a, cnotEquiv, Equiv.coe_fn_mk, ↓reduceIte,
                htop, ht_out]
              by_cases hall : ∀ r : Fin (k' + 1), x (ctrls r) = pat r <;> simp [hall]
            · simp only [x', Function.update_of_ne hut, π_a, cnotEquiv, Equiv.coe_fn_mk,
                hut, ↓reduceIte, hout_c x u hu]
        change π_c.symm (π_a (π_c x)) = x'
        rw [← hπ_eq, Equiv.symm_apply_apply]

/-- **Exact multi-controlled reflection `I - 2 |0^w⟩⟨0^w|` (`mczAllZeroWord`):**
    Uses `w` prefix ancillas + 1 clean flag bit (`w + 1` clean ancillas total, all returned to `0`)
    and `≤ 108 * w + 16` Clifford+T gates with ZERO error! -/
def mczAllZeroWord {N : ℕ} (w : ℕ) (wires ancs : Fin w → Fin N) (flag : Fin N)
    (hdisj : ∀ r s, wires r ≠ ancs s)
    (hanc_inj : Function.Injective ancs)
    (hf_anc : ∀ s, flag ≠ ancs s) : List (CliffordTGate N) :=
  let w_mcx := mcxPatternWord w wires ancs flag hdisj hanc_inj hf_anc (fun _ => 0)
  adjointCliffordTWord w_mcx ++ pauliZWord flag ++ w_mcx

lemma mczAllZeroWord_length_le {N : ℕ} (w : ℕ) (wires ancs : Fin w → Fin N) (flag : Fin N)
    (hdisj : ∀ r s, wires r ≠ ancs s) (hanc_inj : Function.Injective ancs)
    (hf_anc : ∀ s, flag ≠ ancs s) :
    (mczAllZeroWord w wires ancs flag hdisj hanc_inj hf_anc).length ≤ 108 * w + 16 := by
  have hm := mcxPatternWord_length_le w wires ancs flag hdisj hanc_inj hf_anc (fun _ => 0)
  simp only [mczAllZeroWord, List.length_append, adjointCliffordTWord_length, pauliZWord_length]
  omega

theorem evalCliffordTWord_mczAllZero {N : ℕ} (w : ℕ) (wires ancs : Fin w → Fin N) (flag : Fin N)
    (hdisj : ∀ r s, wires r ≠ ancs s) (hanc_inj : Function.Injective ancs)
    (hf_anc : ∀ s, flag ≠ ancs s) (hf_w : ∀ r, flag ≠ wires r) :
    ∀ x y : QubitVec N, (∀ r, x (ancs r) = 0) → x flag = 0 →
      evalCliffordTWord (mczAllZeroWord w wires ancs flag hdisj hanc_inj hf_anc) y x =
        if y = x then (if ∀ r : Fin w, x (wires r) = 0 then (-1 : ℂ) else 1) else 0 := by
  obtain ⟨π, heval, hclean⟩ :=
    evalCliffordTWord_mcxPattern w wires ancs flag hdisj hanc_inj hf_anc hf_w (fun _ => 0)
  intro x y hanc_x hflag_x
  simp only [mczAllZeroWord, evalCliffordTWord_append, evalCliffordTWord_adjoint, heval,
    evalCliffordTWord_pauliZ, permMat_conjTranspose]
  -- `(permMat π.symm * diagonal f * permMat π) y x = if y = x then f (π x) else 0`
  rw [Matrix.mul_apply, Finset.sum_eq_single (π x)]
  · simp only [permMat, ↓reduceIte, mul_one, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (π x)]
    · simp only [↓reduceIte, Equiv.symm_apply_apply]
      by_cases hyx : y = x
      · rcases hyx with rfl
        simp only [↓reduceIte, one_mul]
        rw [hclean y hanc_x, Function.update_self, hflag_x]
        by_cases hall : ∀ r : Fin w, y (wires r) = 0 <;> simp [hall]
      · simp [hyx]
    · intro z _ hz; simp [hz]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · intro z _ hz; simp [permMat, hz]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Exact non-zero check `flag ⊕= 1_{∃ r, wires r ≠ 0}` in `≤ 54 * a + 12` Clifford+T gates. -/
def anyNonZeroWord {N : ℕ} (a : ℕ) (wires ancs : Fin a → Fin N) (flag : Fin N)
    (hdisj : ∀ r s, wires r ≠ ancs s) (hanc_inj : Function.Injective ancs)
    (hf_anc : ∀ s, flag ≠ ancs s) : List (CliffordTGate N) :=
  pauliXWord flag ++ mcxPatternWord a wires ancs flag hdisj hanc_inj hf_anc (fun _ => 0)

lemma anyNonZeroWord_length_le {N : ℕ} (a : ℕ) (wires ancs : Fin a → Fin N) (flag : Fin N)
    (hdisj : ∀ r s, wires r ≠ ancs s) (hanc_inj : Function.Injective ancs)
    (hf_anc : ∀ s, flag ≠ ancs s) :
    (anyNonZeroWord a wires ancs flag hdisj hanc_inj hf_anc).length ≤ 54 * a + 12 := by
  have hm := mcxPatternWord_length_le a wires ancs flag hdisj hanc_inj hf_anc (fun _ => 0)
  simp only [anyNonZeroWord, List.length_append, pauliXWord_length]; omega

theorem evalCliffordTWord_anyNonZero {N : ℕ} (a : ℕ) (wires ancs : Fin a → Fin N) (flag : Fin N)
    (hdisj : ∀ r s, wires r ≠ ancs s) (hanc_inj : Function.Injective ancs)
    (hf_anc : ∀ s, flag ≠ ancs s) (hf_w : ∀ r, flag ≠ wires r) :
    ∃ π : QubitVec N ≃ QubitVec N,
      evalCliffordTWord (anyNonZeroWord a wires ancs flag hdisj hanc_inj hf_anc) = permMat π ∧
      ∀ x : QubitVec N, (∀ r, x (ancs r) = 0) →
        π x = Function.update x flag
          (if ¬ (∀ r : Fin a, x (wires r) = 0) then 1 - x flag else x flag) := by
  obtain ⟨π_m, heval_m, hclean_m⟩ :=
    evalCliffordTWord_mcxPattern a wires ancs flag hdisj hanc_inj hf_anc hf_w (fun _ => 0)
  refine ⟨π_m.trans (flipBitEquiv flag), ?_, ?_⟩
  · rw [anyNonZeroWord, evalCliffordTWord_append, evalCliffordTWord_pauliX, heval_m, permMat_mul]
  · intro x hzero
    simp only [Equiv.trans_apply, hclean_m x hzero, flipBitEquiv, Equiv.coe_fn_mk,
      Function.update_idem, Function.update_self]
    congr 1
    by_cases hall : ∀ r : Fin a, x (wires r) = 0
    · rw [ite_of_pos hall, ite_of_neg (not_not.mpr hall)]
      rcases qubit_cases (x flag) with h | h <;> simp [h]
    · simp [hall]

/-- Little-endian natural-number value of a `w`-qubit bit vector `x : QubitVec w`. -/
def qubitVecToNat : ∀ {w : ℕ}, QubitVec w → ℕ
  | 0, _ => 0
  | w + 1, x => (x 0).val + 2 * qubitVecToNat (fun i : Fin w => x i.succ)

lemma qubitVecToNat_lt {w : ℕ} (x : QubitVec w) : qubitVecToNat x < 2 ^ w := by
  induction w with
  | zero => simp [qubitVecToNat]
  | succ w ih =>
      simp only [qubitVecToNat, pow_succ]
      have h0 : (x 0).val ≤ 1 := Nat.le_of_lt_succ (x 0).isLt
      have h1 := ih (fun i : Fin w => x i.succ)
      omega

/-- Little-endian binary encoding of `n : ℕ` into `QubitVec w`. -/
def natToQubitVec : ∀ (w : ℕ), ℕ → QubitVec w
  | 0, _ => Fin.elim0
  | w + 1, n => Fin.cons ⟨n % 2, Nat.mod_lt n (by norm_num)⟩ (natToQubitVec w (n / 2))

lemma qubitVecToNat_natToQubitVec (w n : ℕ) :
    qubitVecToNat (natToQubitVec w n) = n % 2 ^ w := by
  induction w generalizing n with
  | zero => simp [qubitVecToNat, Nat.mod_one]
  | succ w ih =>
      simp only [natToQubitVec, qubitVecToNat, Fin.cons_zero, Fin.cons_succ, ih, pow_succ]
      have h1 : n % (2 ^ w * 2) / 2 = n / 2 % 2 ^ w := Nat.mod_mul_left_div_self n 2 (2 ^ w)
      have h2 : n % (2 ^ w * 2) % 2 = n % 2 := Nat.mod_mul_left_mod n (2 ^ w) 2
      omega

lemma natToQubitVec_qubitVecToNat {w : ℕ} (x : QubitVec w) :
    natToQubitVec w (qubitVecToNat x) = x := by
  induction w with
  | zero => funext i; exact Fin.elim0 i
  | succ w ih =>
      funext j
      cases j using Fin.cases with
      | zero =>
          simp only [natToQubitVec, qubitVecToNat, Fin.cons_zero]
          apply Fin.ext
          have h0 : (x 0).val < 2 := (x 0).isLt
          change ((x 0).val + 2 * qubitVecToNat (fun i : Fin w => x i.succ)) % 2 = (x 0).val
          omega
      | succ i =>
          simp only [natToQubitVec, qubitVecToNat, Fin.cons_succ]
          have hdiv : ((x 0).val + 2 * qubitVecToNat (fun k : Fin w => x k.succ)) / 2 =
              qubitVecToNat (fun k : Fin w => x k.succ) := by
            have h0 : (x 0).val < 2 := (x 0).isLt
            omega
          rw [hdiv]
          exact congrFun (ih (fun k : Fin w => x k.succ)) i

/-- Canonical bijection `QubitVec w ≃ Fin (2 ^ w)` via little-endian `qubitVecToNat`. -/
def qubitVecEquivFin (w : ℕ) : QubitVec w ≃ Fin (2 ^ w) where
  toFun := fun x => ⟨qubitVecToNat x, qubitVecToNat_lt x⟩
  invFun := fun k => natToQubitVec w k.val
  left_inv := fun x => natToQubitVec_qubitVecToNat x
  right_inv := fun k => Fin.ext (by dsimp only; rw [qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt k.isLt])

lemma qubitVecEquivFin_zero (w : ℕ) : qubitVecEquivFin w 0 = 0 := by
  apply Fin.ext
  induction w with
  | zero => rfl
  | succ w ih =>
      simp only [qubitVecEquivFin, Equiv.coe_fn_mk, qubitVecToNat, Pi.zero_apply, Fin.val_zero,
        zero_add] at ih ⊢
      have h0 : (fun _ : Fin w => (0 : Qubit)) = 0 := rfl
      rw [h0, ih, mul_zero]

/-- Exact controlled `w`-bit modular incrementer `incModWord`:
    adds `en ∈ {0, 1}` modulo `2^w` to little-endian counter `cnt : Fin w → Fin N`
    using `w` clean carry ancillas (all returned to `0`) and `≤ 31 * w + 2` Clifford+T gates! -/
def incModWord {N : ℕ} :
    ∀ (w : ℕ) (en : Fin N) (cnt carries : Fin w → Fin N)
      (_hcnt_inj : Function.Injective cnt)
      (_hcar_inj : Function.Injective carries)
      (_he_cnt : ∀ r, en ≠ cnt r)
      (_he_car : ∀ r, en ≠ carries r)
      (_hcc : ∀ r s, cnt r ≠ carries s),
      List (CliffordTGate N)
  | 0, _, _, _, _, _, _, _, _ => []
  | 1, en, cnt, _, _, _, he_cnt, _, _ => [.CNOT en (cnt 0) (he_cnt 0)]
  | w' + 2, en, cnt, carries, hcnt_inj, hcar_inj, he_cnt, he_car, hcc =>
      let c0 := cnt 0
      let k0 := carries 0
      let hne1 : en ≠ c0 := he_cnt 0
      let hne2 : en ≠ k0 := he_car 0
      let hne3 : c0 ≠ k0 := hcc 0 0
      let rec_w := incModWord (w' + 1) k0 (fun i => cnt i.succ) (fun i => carries i.succ)
        (fun _ _ h => Fin.succ_injective _ (hcnt_inj h))
        (fun _ _ h => Fin.succ_injective _ (hcar_inj h))
        (fun r => (hcc r.succ 0).symm)
        (fun r => hcar_inj.ne (Fin.succ_ne_zero r).symm)
        (fun r s => hcc r.succ s.succ)
      -- 1. Compute carry `k0 := en ∧ c0` (Toffoli)
      -- 2. Recursively increment upper `w' + 1` bits controlled on `k0`
      -- 3. Uncompute carry `k0 := en ∧ c0` (BEFORE flipping `c0`!)
      -- 4. Flip LSB `c0 := c0 ⊕ en` (CNOT)
      ([CliffordTGate.CNOT en c0 hne1]) ++ toffoliWord en c0 k0 hne1 hne2 hne3 ++ rec_w ++
        toffoliWord en c0 k0 hne1 hne2 hne3

lemma incModWord_length_le {N : ℕ} :
    ∀ (w : ℕ) (en : Fin N) (cnt carries : Fin w → Fin N)
      (hcnt_inj : Function.Injective cnt) (hcar_inj : Function.Injective carries)
      (he_cnt : ∀ r, en ≠ cnt r) (he_car : ∀ r, en ≠ carries r)
      (hcc : ∀ r s, cnt r ≠ carries s),
      (incModWord w en cnt carries hcnt_inj hcar_inj he_cnt he_car hcc).length ≤ 31 * w
  | 0, _, _, _, _, _, _, _, _ => by simp [incModWord]
  | 1, _, _, _, _, _, _, _, _ => by simp [incModWord]
  | w' + 2, en, cnt, carries, hcnt_inj, hcar_inj, he_cnt, he_car, hcc => by
      have ih := incModWord_length_le (w' + 1) (carries 0) (fun i => cnt i.succ) (fun i => carries i.succ)
        (fun i j h => Fin.succ_injective _ (hcnt_inj h))
        (fun i j h => Fin.succ_injective _ (hcar_inj h))
        (fun r => (hcc r.succ 0).symm)
        (fun r => hcar_inj.ne (Fin.succ_ne_zero r).symm)
        (fun r s => hcc r.succ s.succ)
      simp only [incModWord, List.length_append, List.length_singleton, toffoliWord_length]
      omega

/-- Exact modular-increment specification of `incModWord` on every state with clean carries `0`. -/
theorem evalCliffordTWord_incMod {N : ℕ} :
    ∀ (w : ℕ) (en : Fin N) (cnt carries : Fin w → Fin N)
      (hcnt_inj : Function.Injective cnt) (hcar_inj : Function.Injective carries)
      (he_cnt : ∀ r, en ≠ cnt r) (he_car : ∀ r, en ≠ carries r)
      (hcc : ∀ r s, cnt r ≠ carries s),
      ∃ π : QubitVec N ≃ QubitVec N,
        evalCliffordTWord (incModWord w en cnt carries hcnt_inj hcar_inj he_cnt he_car hcc) = permMat π ∧
        (∀ x, (∀ r, x (carries r) = 0) →
          (∀ u, u ∉ Set.range cnt → π x u = x u) ∧
          qubitVecToNat (fun r => π x (cnt r)) =
            (qubitVecToNat (fun r => x (cnt r)) + (x en).val) % 2 ^ w)
  | 0, _, _, _, _, _, _, _, _ =>
      ⟨Equiv.refl _, by simp [incModWord, evalCliffordTWord, permMat_one],
        fun _ _ => ⟨fun _ _ => rfl, by simp [qubitVecToNat, Nat.mod_one]⟩⟩
  | 1, en, cnt, carries, hcnt_inj, hcar_inj, he_cnt, he_car, hcc => by
      refine ⟨cnotEquiv en (cnt 0) (he_cnt 0),
        by simp [incModWord, evalCliffordTWord, evalCliffordTGate_cnot], ?_⟩
      intro x _
      refine ⟨fun u hu => ?_, ?_⟩
      · have hne : u ≠ cnt 0 := fun h => hu ⟨0, h.symm⟩
        simp [cnotEquiv, hne]
      · simp only [qubitVecToNat, cnotEquiv, Equiv.coe_fn_mk, ↓reduceIte, mul_zero, add_zero, pow_one]
        rcases qubit_cases (x en) with he | he <;>
          rcases qubit_cases (x (cnt 0)) with hc | hc <;> simp [he, hc]
  | w' + 2, en, cnt, carries, hcnt_inj, hcar_inj, he_cnt, he_car, hcc => by
      let c0 := cnt 0
      let k0 := carries 0
      have hne1 : en ≠ c0 := he_cnt 0
      have hne2 : en ≠ k0 := he_car 0
      have hne3 : c0 ≠ k0 := hcc 0 0
      obtain ⟨π_rec, heval_rec, hspec_rec⟩ :=
        evalCliffordTWord_incMod (w' + 1) k0 (fun i => cnt i.succ) (fun i => carries i.succ)
          (fun i j h => Fin.succ_injective _ (hcnt_inj h))
          (fun i j h => Fin.succ_injective _ (hcar_inj h))
          (fun r => (hcc r.succ 0).symm)
          (fun r => hcar_inj.ne (Fin.succ_ne_zero r).symm)
          (fun r s => hcc r.succ s.succ)
      let π_t := toffoliEquiv en c0 k0 hne2 hne3
      let π_c := cnotEquiv en c0 hne1
      let π := ((π_t.trans π_rec).trans π_t).trans π_c
      refine ⟨π, ?_, ?_⟩
      · simp only [incModWord, evalCliffordTWord_append, evalCliffordTWord, evalCliffordTGate_cnot,
          Matrix.mul_one, evalCliffordTWord_toffoli]
        dsimp only [k0] at heval_rec
        rw [heval_rec, Matrix.mul_assoc, Matrix.mul_assoc, permMat_mul, permMat_mul, permMat_mul]
      · intro x hzero
        let x1 := π_t x
        have hx1_car : ∀ r : Fin (w' + 1), x1 (carries r.succ) = 0 := fun r => by
          have hne : carries r.succ ≠ k0 := hcar_inj.ne (Fin.succ_ne_zero r)
          simp [x1, π_t, toffoliEquiv, hne, hzero r.succ]
        have hx1_en : x1 en = x en := by simp [x1, π_t, toffoliEquiv, hne2]
        have hx1_c0 : x1 c0 = x c0 := by simp [x1, π_t, toffoliEquiv, hne3]
        have hx1_k0 : x1 k0 = if x en = 1 ∧ x c0 = 1 then 1 else 0 := by
          have hk0 : x k0 = 0 := hzero 0
          simp only [x1, π_t, toffoliEquiv, Equiv.coe_fn_mk, hk0, ↓reduceIte]
          by_cases h : x en = 1 ∧ x c0 = 1 <;> simp [h]
        have hrec := hspec_rec x1 hx1_car
        let x2 := π_rec x1
        have hx2_en : x2 en = x en := by
          dsimp only [x2]; rw [hrec.1 en (fun ⟨r, hr⟩ => he_cnt r.succ hr.symm), hx1_en]
        have hx2_c0 : x2 c0 = x c0 := by
          dsimp only [x2]; rw [hrec.1 c0 (fun ⟨r, hr⟩ => hcnt_inj.ne (Fin.succ_ne_zero r) hr), hx1_c0]
        have hx2_k0 : x2 k0 = x1 k0 := hrec.1 k0 (fun ⟨r, hr⟩ => hcc r.succ 0 hr)
        let x3 := π_t x2
        have hx3_k0 : x3 k0 = 0 := by
          simp only [x3, π_t, toffoliEquiv, Equiv.coe_fn_mk, ↓reduceIte, hx2_en, hx2_c0, hx2_k0, hx1_k0]
          by_cases h11 : x en = 1 ∧ x c0 = 1 <;> simp [h11]
        have hπ_out : ∀ u, u ∉ Set.range cnt → π x u = x u := fun u hu => by
          have huc0 : u ≠ c0 := fun h => hu ⟨0, h.symm⟩
          have hu_hi : u ∉ Set.range (fun i : Fin (w' + 1) => cnt i.succ) := fun ⟨i, hi⟩ => hu ⟨i.succ, hi⟩
          change π_c x3 u = x u
          simp only [π_c, cnotEquiv, Equiv.coe_fn_mk, huc0, ↓reduceIte]
          by_cases huk0 : u = k0
          · subst huk0; rw [hx3_k0, hzero 0]
          · simp only [x3, π_t, toffoliEquiv, Equiv.coe_fn_mk, huk0, ↓reduceIte]
            dsimp only [x2]; rw [hrec.1 u hu_hi]
            simp [x1, π_t, toffoliEquiv, huk0]
        refine ⟨hπ_out, ?_⟩
        have hlsb : π x c0 = if x en = 1 then 1 - x c0 else x c0 := by
          change π_c x3 c0 = _
          have hx3_en : x3 en = x en := by simp [x3, π_t, toffoliEquiv, hne2, hx2_en]
          have hx3_c0 : x3 c0 = x c0 := by simp [x3, π_t, toffoliEquiv, hne3, hx2_c0]
          simp [π_c, cnotEquiv, hx3_en, hx3_c0]
        have hhi : (fun r : Fin (w' + 1) => π x (cnt r.succ)) = (fun r : Fin (w' + 1) => x2 (cnt r.succ)) := by
          funext r
          have hrc0 : cnt r.succ ≠ c0 := hcnt_inj.ne (Fin.succ_ne_zero r)
          have hrk0 : cnt r.succ ≠ k0 := hcc r.succ 0
          change π_c x3 (cnt r.succ) = x2 (cnt r.succ)
          simp [π_c, cnotEquiv, hrc0, x3, π_t, toffoliEquiv, hrk0]
        have hx1_hi : (fun r : Fin (w' + 1) => x1 (cnt r.succ)) = (fun r : Fin (w' + 1) => x (cnt r.succ)) := by
          funext r
          have hrk0 : cnt r.succ ≠ k0 := hcc r.succ 0
          simp [x1, π_t, toffoliEquiv, hrk0]
        have hstep_nat : qubitVecToNat (fun r : Fin (w' + 2) => π x (cnt r)) =
            (π x c0).val + 2 * qubitVecToNat (fun r : Fin (w' + 1) => π x (cnt r.succ)) := rfl
        have hsrc_nat : qubitVecToNat (fun r : Fin (w' + 2) => x (cnt r)) =
            (x c0).val + 2 * qubitVecToNat (fun r : Fin (w' + 1) => x (cnt r.succ)) := rfl
        rw [hstep_nat, hsrc_nat, hhi, hrec.2, hx1_hi, hx1_k0, hlsb]
        set hi_val := qubitVecToNat (fun r : Fin (w' + 1) => x (cnt r.succ))
        set P := 2 ^ (w' + 1)
        have hP2 : 2 ^ (w' + 2) = 2 * P := by dsimp only [P]; ring
        rw [hP2]
        have hP : 0 < P := Nat.pow_pos (by norm_num)
        rcases qubit_cases (x en) with he | he <;>
          rcases qubit_cases (x c0) with hc | hc <;>
          simp only [he, hc, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) - 0 = 1 by decide,
            show (1 : Qubit) - 1 = 0 by decide, Fin.val_zero, Fin.val_one, and_self, and_false,
            false_and, ↓reduceIte, add_zero, zero_add]
        · have hlt : hi_val < P := qubitVecToNat_lt _
          rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
        · have hlt : hi_val < P := qubitVecToNat_lt _
          rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
        · have hlt : hi_val < P := qubitVecToNat_lt _
          rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
        · have h2 : 2 * ((hi_val + 1) % P) = (2 * (hi_val + 1)) % (2 * P) := (Nat.mul_mod_mul_left 2 (hi_val + 1) P).symm
          rw [h2]; congr 1; omega

/-- Borrow-chain compute circuit for `w`-bit unsigned comparison `x < y`:
    uses `w + 1` clean borrow ancillas `bor : Fin (w + 1) → Fin N` (`bor 0` stays `0`)
    and 2 reusable clean scratch bits `s1, s2`, with `24 * w` Clifford+T gates! -/
def ltBorrowCompute {N : ℕ} :
    ∀ (w : ℕ) (xs ys : Fin w → Fin N) (bor : Fin (w + 1) → Fin N) (s1 s2 : Fin N)
      (_hbor_inj : Function.Injective bor)
      (_hx_b : ∀ r s, xs r ≠ bor s) (_hy_b : ∀ r s, ys r ≠ bor s)
      (_hs1_x : ∀ r, s1 ≠ xs r) (_hs1_y : ∀ r, s1 ≠ ys r) (_hs1_b : ∀ s, s1 ≠ bor s)
      (_hs2_x : ∀ r, s2 ≠ xs r) (_hs2_y : ∀ r, s2 ≠ ys r) (_hs2_b : ∀ s, s2 ≠ bor s)
      (_hs12 : s1 ≠ s2),
      List (CliffordTGate N)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => []
  | w + 1, xs, ys, bor, s1, s2, hbor_inj, hx_b, hy_b, hs1_x, hs1_y, hs1_b, hs2_x, hs2_y, hs2_b, hs12 =>
      let prev := ltBorrowCompute w (fun i => xs i.castSucc) (fun i => ys i.castSucc)
        (fun i => bor i.castSucc) s1 s2
        (fun _ _ h => Fin.castSucc_injective _ (hbor_inj h))
        (fun r s => hx_b r.castSucc s.castSucc) (fun r s => hy_b r.castSucc s.castSucc)
        (fun r => hs1_x r.castSucc) (fun r => hs1_y r.castSucc) (fun s => hs1_b s.castSucc)
        (fun r => hs2_x r.castSucc) (fun r => hs2_y r.castSucc) (fun s => hs2_b s.castSucc)
        hs12
      let xb := xs (Fin.last w)
      let yb := ys (Fin.last w)
      let b0 := bor (Fin.last w).castSucc
      let b1 := bor (Fin.last (w + 1))
      -- Right-to-left: run `prev`, compute `s1 = xb ⊕ yb`, `s2 = b0 ⊕ yb`,
      -- `b1 = b0 ⊕ (s1 ∧ s2)`, uncompute `s2, s1`.
      ([CliffordTGate.CNOT xb s1 (hs1_x (Fin.last w)).symm, CliffordTGate.CNOT yb s1 (hs1_y (Fin.last w)).symm,
       CliffordTGate.CNOT b0 s2 (hs2_b (Fin.last w).castSucc).symm, CliffordTGate.CNOT yb s2 (hs2_y (Fin.last w)).symm]) ++
      toffoliWord s1 s2 b1 hs12 (hs1_b (Fin.last (w + 1))) (hs2_b (Fin.last (w + 1))) ++
      ([CliffordTGate.CNOT b0 b1 (hbor_inj.ne (Fin.castSucc_ne_last (Fin.last w))),
       CliffordTGate.CNOT yb s2 (hs2_y (Fin.last w)).symm, CliffordTGate.CNOT b0 s2 (hs2_b (Fin.last w).castSucc).symm,
       CliffordTGate.CNOT yb s1 (hs1_y (Fin.last w)).symm, CliffordTGate.CNOT xb s1 (hs1_x (Fin.last w)).symm]) ++
      prev

lemma ltBorrowCompute_length {N : ℕ} :
    ∀ (w : ℕ) (xs ys : Fin w → Fin N) (bor : Fin (w + 1) → Fin N) (s1 s2 : Fin N)
      (hbor_inj : Function.Injective bor)
      (hx_b : ∀ r s, xs r ≠ bor s) (hy_b : ∀ r s, ys r ≠ bor s)
      (hs1_x : ∀ r, s1 ≠ xs r) (hs1_y : ∀ r, s1 ≠ ys r) (hs1_b : ∀ s, s1 ≠ bor s)
      (hs2_x : ∀ r, s2 ≠ xs r) (hs2_y : ∀ r, s2 ≠ ys r) (hs2_b : ∀ s, s2 ≠ bor s)
      (hs12 : s1 ≠ s2),
      (ltBorrowCompute w xs ys bor s1 s2 hbor_inj hx_b hy_b hs1_x hs1_y hs1_b hs2_x hs2_y hs2_b hs12).length =
        24 * w
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | w + 1, xs, ys, bor, s1, s2, hbor_inj, hx_b, hy_b, hs1_x, hs1_y, hs1_b, hs2_x, hs2_y, hs2_b, hs12 => by
      have ih := ltBorrowCompute_length w (fun i => xs i.castSucc) (fun i => ys i.castSucc)
        (fun i => bor i.castSucc) s1 s2
        (fun i j h => Fin.castSucc_injective _ (hbor_inj h))
        (fun r s => hx_b r.castSucc s.castSucc) (fun r s => hy_b r.castSucc s.castSucc)
        (fun r => hs1_x r.castSucc) (fun r => hs1_y r.castSucc) (fun s => hs1_b s.castSucc)
        (fun r => hs2_x r.castSucc) (fun r => hs2_y r.castSucc) (fun s => hs2_b s.castSucc)
        hs12
      simp only [ltBorrowCompute, List.length_append, List.length_cons, List.length_nil,
        toffoliWord_length, ih]
      omega

private lemma qubitVecToNat_snoc {w : ℕ} (v : QubitVec (w + 1)) :
    qubitVecToNat v = qubitVecToNat (fun i : Fin w => v i.castSucc) + (v (Fin.last w)).val * 2 ^ w := by
  induction w with
  | zero => simp [qubitVecToNat]
  | succ w ih =>
      have hlhs : qubitVecToNat v = (v 0).val + 2 * qubitVecToNat (fun i : Fin (w + 1) => v i.succ) := rfl
      have hrhs : qubitVecToNat (fun i : Fin (w + 1) => v i.castSucc) =
          (v 0).val + 2 * qubitVecToNat (fun i : Fin w => v i.succ.castSucc) := rfl
      have hlast : (v (Fin.last w).succ).val = (v (Fin.last (w + 1))).val := by
        rw [Fin.succ_last]
      have hcs : (fun i : Fin w => v i.succ.castSucc) = (fun i : Fin w => v i.castSucc.succ) := rfl
      rw [hlhs, hrhs, ih (fun i : Fin (w + 1) => v i.succ), hlast, hcs, pow_succ']
      ring

private lemma cnotEquiv_update_of_ne {N : ℕ} (c t : Fin N) (hct : c ≠ t)
    (x : QubitVec N) (u : Fin N) (huc : u ≠ c) (hut : u ≠ t) (v : Qubit) :
    cnotEquiv c t hct (Function.update x u v) = Function.update (cnotEquiv c t hct x) u v := by
  funext j
  by_cases hju : j = u
  · subst hju; simp [cnotEquiv, hut]
  · simp [cnotEquiv, hju, huc.symm, hut.symm]

private lemma toffoliEquiv_update_of_ne {N : ℕ} (a b t : Fin N) (hat : a ≠ t) (hbt : b ≠ t)
    (x : QubitVec N) (u : Fin N) (hua : u ≠ a) (hub : u ≠ b) (hut : u ≠ t) (v : Qubit) :
    toffoliEquiv a b t hat hbt (Function.update x u v) =
      Function.update (toffoliEquiv a b t hat hbt x) u v := by
  funext j
  by_cases hju : j = u
  · subst hju; simp [toffoliEquiv, hut]
  · simp [toffoliEquiv, hju, hua.symm, hub.symm, hut.symm]

private lemma equiv_symm_update_comm {N : ℕ} (π : QubitVec N ≃ QubitVec N) (u : Fin N)
    (h : ∀ x v, π (Function.update x u v) = Function.update (π x) u v) :
    ∀ x v, π.symm (Function.update x u v) = Function.update (π.symm x) u v := by
  intro x v
  apply π.injective
  rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]

lemma ltBorrowCompute_perm {N : ℕ} :
    ∀ (w : ℕ) (xs ys : Fin w → Fin N) (bor : Fin (w + 1) → Fin N) (s1 s2 : Fin N)
      (hbor_inj : Function.Injective bor)
      (hx_b : ∀ r s, xs r ≠ bor s) (hy_b : ∀ r s, ys r ≠ bor s)
      (hs1_x : ∀ r, s1 ≠ xs r) (hs1_y : ∀ r, s1 ≠ ys r) (hs1_b : ∀ s, s1 ≠ bor s)
      (hs2_x : ∀ r, s2 ≠ xs r) (hs2_y : ∀ r, s2 ≠ ys r) (hs2_b : ∀ s, s2 ≠ bor s)
      (hs12 : s1 ≠ s2),
      ∃ π : QubitVec N ≃ QubitVec N,
        evalCliffordTWord (ltBorrowCompute w xs ys bor s1 s2 hbor_inj hx_b hy_b hs1_x hs1_y hs1_b
          hs2_x hs2_y hs2_b hs12) = permMat π ∧
        (∀ x u, u ∉ Set.range bor → u ≠ s1 → u ≠ s2 → π x u = x u) ∧
        (∀ x u, (∀ r, u ≠ xs r) → (∀ r, u ≠ ys r) → (∀ s, u ≠ bor s) → u ≠ s1 → u ≠ s2 →
          ∀ v, π (Function.update x u v) = Function.update (π x) u v) ∧
        (∀ x, (∀ s, x (bor s) = 0) → x s1 = 0 → x s2 = 0 →
          π x s1 = 0 ∧ π x s2 = 0 ∧
          π x (bor (Fin.last w)) =
            if qubitVecToNat (fun i => x (xs i)) < qubitVecToNat (fun i => x (ys i)) then 1 else 0)
  | 0, _, _, bor, s1, s2, _, _, _, _, _, _, _, _, _, _ =>
      ⟨Equiv.refl _, by simp [ltBorrowCompute, evalCliffordTWord, permMat_one],
        fun _ _ _ _ _ => rfl,
        fun _ _ _ _ _ _ _ _ => rfl,
        fun x hb hs1 hs2 => ⟨hs1, hs2, by simp [qubitVecToNat, hb 0]⟩⟩
  | w + 1, xs, ys, bor, s1, s2, hbor_inj, hx_b, hy_b, hs1_x, hs1_y, hs1_b, hs2_x, hs2_y, hs2_b, hs12 => by
      obtain ⟨π_prev, heval_prev, hout_prev, hupd_prev, hclean_prev⟩ :=
        ltBorrowCompute_perm w (fun i => xs i.castSucc) (fun i => ys i.castSucc)
          (fun i => bor i.castSucc) s1 s2
          (fun i j h => Fin.castSucc_injective _ (hbor_inj h))
          (fun r s => hx_b r.castSucc s.castSucc) (fun r s => hy_b r.castSucc s.castSucc)
          (fun r => hs1_x r.castSucc) (fun r => hs1_y r.castSucc) (fun s => hs1_b s.castSucc)
          (fun r => hs2_x r.castSucc) (fun r => hs2_y r.castSucc) (fun s => hs2_b s.castSucc)
          hs12
      let xb := xs (Fin.last w)
      let yb := ys (Fin.last w)
      let b0 := bor (Fin.last w).castSucc
      let b1 := bor (Fin.last (w + 1))
      let π_c1 := cnotEquiv xb s1 (hs1_x (Fin.last w)).symm
      let π_c2 := cnotEquiv yb s1 (hs1_y (Fin.last w)).symm
      let π_c3 := cnotEquiv b0 s2 (hs2_b (Fin.last w).castSucc).symm
      let π_c4 := cnotEquiv yb s2 (hs2_y (Fin.last w)).symm
      let π_c5 := cnotEquiv b0 b1 (hbor_inj.ne (Fin.castSucc_ne_last (Fin.last w)))
      let π_tof := toffoliEquiv s1 s2 b1 (hs1_b (Fin.last (w + 1))) (hs2_b (Fin.last (w + 1)))
      let π_prep := ((π_c1.trans π_c2).trans π_c3).trans π_c4
      let π_step := ((π_prep.trans π_c5).trans π_tof).trans π_prep.symm
      let π := π_prev.trans π_step
      have hprep_eval : evalCliffordTWord
          ([.CNOT yb s2 (hs2_y (Fin.last w)).symm, .CNOT b0 s2 (hs2_b (Fin.last w).castSucc).symm,
            .CNOT yb s1 (hs1_y (Fin.last w)).symm, .CNOT xb s1 (hs1_x (Fin.last w)).symm] :
            List (CliffordTGate N)) = permMat π_prep := by
        simp only [evalCliffordTWord, evalCliffordTGate_cnot, Matrix.mul_one,
          permMat_mul, π_prep, π_c1, π_c2, π_c3, π_c4]
      have hprep_inv : evalCliffordTWord
          ([.CNOT xb s1 (hs1_x (Fin.last w)).symm, .CNOT yb s1 (hs1_y (Fin.last w)).symm,
            .CNOT b0 s2 (hs2_b (Fin.last w).castSucc).symm, .CNOT yb s2 (hs2_y (Fin.last w)).symm] :
            List (CliffordTGate N)) = permMat π_prep.symm := by
        have hadj : ([.CNOT xb s1 (hs1_x (Fin.last w)).symm, .CNOT yb s1 (hs1_y (Fin.last w)).symm,
            .CNOT b0 s2 (hs2_b (Fin.last w).castSucc).symm, .CNOT yb s2 (hs2_y (Fin.last w)).symm] :
            List (CliffordTGate N)) =
            adjointCliffordTWord
              [.CNOT yb s2 (hs2_y (Fin.last w)).symm, .CNOT b0 s2 (hs2_b (Fin.last w).castSucc).symm,
               .CNOT yb s1 (hs1_y (Fin.last w)).symm, .CNOT xb s1 (hs1_x (Fin.last w)).symm] := rfl
        rw [hadj, evalCliffordTWord_adjoint, hprep_eval, permMat_conjTranspose]
      have hprep_out : ∀ z u, u ≠ s1 → u ≠ s2 → π_prep z u = z u := fun z u hus1 hus2 => by
        have h4 : ∀ y, π_c4 y u = y u := fun y => by simp [π_c4, cnotEquiv, hus2]
        have h3 : ∀ y, π_c3 y u = y u := fun y => by simp [π_c3, cnotEquiv, hus2]
        have h2 : ∀ y, π_c2 y u = y u := fun y => by simp [π_c2, cnotEquiv, hus1]
        have h1 : ∀ y, π_c1 y u = y u := fun y => by simp [π_c1, cnotEquiv, hus1]
        dsimp only [π_prep, Equiv.trans_apply]
        rw [h4, h3, h2, h1]
      have hprep_symm_out : ∀ z u, u ≠ s1 → u ≠ s2 → π_prep.symm z u = z u := fun z u hus1 hus2 => by
        have h := hprep_out (π_prep.symm z) u hus1 hus2
        rw [Equiv.apply_symm_apply] at h
        exact h.symm
      have hstep_out : ∀ z u, u ≠ b1 → u ≠ s1 → u ≠ s2 → π_step z u = z u := fun z u hub1 hus1 hus2 => by
        dsimp only [π_step, Equiv.trans_apply]
        rw [hprep_symm_out _ u hus1 hus2]
        have htof : ∀ y, π_tof y u = y u := fun y => by simp [π_tof, toffoliEquiv, hub1]
        have hc5 : ∀ y, π_c5 y u = y u := fun y => by simp [π_c5, cnotEquiv, hub1]
        rw [htof, hc5, hprep_out z u hus1 hus2]
      refine ⟨π, ?_, ?_, ?_, ?_⟩
      · have hsplit : ltBorrowCompute (w + 1) xs ys bor s1 s2 hbor_inj hx_b hy_b hs1_x hs1_y hs1_b
            hs2_x hs2_y hs2_b hs12 =
            ([CliffordTGate.CNOT xb s1 (hs1_x (Fin.last w)).symm, CliffordTGate.CNOT yb s1 (hs1_y (Fin.last w)).symm,
              CliffordTGate.CNOT b0 s2 (hs2_b (Fin.last w).castSucc).symm, CliffordTGate.CNOT yb s2 (hs2_y (Fin.last w)).symm]) ++
            toffoliWord s1 s2 b1 hs12 (hs1_b (Fin.last (w + 1))) (hs2_b (Fin.last (w + 1))) ++
            ([CliffordTGate.CNOT b0 b1 (hbor_inj.ne (Fin.castSucc_ne_last (Fin.last w)))]) ++
            (([CliffordTGate.CNOT yb s2 (hs2_y (Fin.last w)).symm, CliffordTGate.CNOT b0 s2 (hs2_b (Fin.last w).castSucc).symm,
               CliffordTGate.CNOT yb s1 (hs1_y (Fin.last w)).symm, CliffordTGate.CNOT xb s1 (hs1_x (Fin.last w)).symm]) ++
              ltBorrowCompute w (fun i => xs i.castSucc) (fun i => ys i.castSucc)
                (fun i => bor i.castSucc) s1 s2
                (fun _ _ h => Fin.castSucc_injective _ (hbor_inj h))
                (fun r s => hx_b r.castSucc s.castSucc) (fun r s => hy_b r.castSucc s.castSucc)
                (fun r => hs1_x r.castSucc) (fun r => hs1_y r.castSucc) (fun s => hs1_b s.castSucc)
                (fun r => hs2_x r.castSucc) (fun r => hs2_y r.castSucc) (fun s => hs2_b s.castSucc)
                hs12) := by
          simp only [ltBorrowCompute, List.append_assoc, List.cons_append, List.nil_append]
          rfl
        rw [hsplit, evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_append,
          evalCliffordTWord_append, hprep_inv, evalCliffordTWord_toffoli, hprep_eval, heval_prev]
        simp only [evalCliffordTWord, evalCliffordTGate_cnot, Matrix.mul_one, permMat_mul]
        congr 1
      · intro x u hub hus1 hus2
        have hub1 : u ≠ b1 := fun h => hub ⟨Fin.last (w + 1), h.symm⟩
        have hubp : u ∉ Set.range (fun i : Fin (w + 1) => bor i.castSucc) := fun ⟨i, hi⟩ =>
          hub ⟨i.castSucc, hi⟩
        dsimp only [π, Equiv.trans_apply]
        rw [hstep_out _ u hub1 hus1 hus2, hout_prev x u hubp hus1 hus2]
      · intro x u hux huy hub hus1 hus2 v
        have huxb : u ≠ xb := hux (Fin.last w)
        have huyb : u ≠ yb := huy (Fin.last w)
        have hub0 : u ≠ b0 := hub (Fin.last w).castSucc
        have hub1 : u ≠ b1 := hub (Fin.last (w + 1))
        have hprep_upd : ∀ z v', π_prep (Function.update z u v') = Function.update (π_prep z) u v' := by
          intro z v'
          simp only [π_prep, π_c1, π_c2, π_c3, π_c4, Equiv.trans_apply]
          rw [cnotEquiv_update_of_ne xb s1 _ z u huxb hus1 v',
            cnotEquiv_update_of_ne yb s1 _ _ u huyb hus1 v',
            cnotEquiv_update_of_ne b0 s2 _ _ u hub0 hus2 v',
            cnotEquiv_update_of_ne yb s2 _ _ u huyb hus2 v']
        have hprep_symm_upd := equiv_symm_update_comm π_prep u hprep_upd
        dsimp only [π, π_step, Equiv.trans_apply]
        rw [hupd_prev x u (fun r => hux r.castSucc) (fun r => huy r.castSucc)
          (fun s => hub s.castSucc) hus1 hus2 v,
          hprep_upd, cnotEquiv_update_of_ne b0 b1 _ _ u hub0 hub1 v,
          toffoliEquiv_update_of_ne s1 s2 b1 _ _ _ u hus1 hus2 hub1 v, hprep_symm_upd]
      · intro x hb hs1 hs2
        have hprev := hclean_prev x (fun i => hb i.castSucc) hs1 hs2
        set z := π_prev x
        have hz_xb : z xb = x xb := hout_prev x xb
          (fun ⟨i, hi⟩ => hx_b (Fin.last w) i.castSucc hi.symm) (hs1_x (Fin.last w)).symm
          (hs2_x (Fin.last w)).symm
        have hz_yb : z yb = x yb := hout_prev x yb
          (fun ⟨i, hi⟩ => hy_b (Fin.last w) i.castSucc hi.symm) (hs1_y (Fin.last w)).symm
          (hs2_y (Fin.last w)).symm
        have hz_b1 : z b1 = 0 := by
          dsimp only [z]
          rw [hout_prev x b1 (fun ⟨i, hi⟩ => hbor_inj.ne (Fin.castSucc_ne_last i) hi)
            (hs1_b (Fin.last (w + 1))).symm (hs2_b (Fin.last (w + 1))).symm]
          exact hb (Fin.last (w + 1))
        have hne_s1_b1 : s1 ≠ b1 := hs1_b (Fin.last (w + 1))
        have hne_s2_b1 : s2 ≠ b1 := hs2_b (Fin.last (w + 1))
        have hne_b0_b1 : b0 ≠ b1 := hbor_inj.ne (Fin.castSucc_ne_last (Fin.last w))
        have hne_xb_s1 : xb ≠ s1 := (hs1_x (Fin.last w)).symm
        have hne_yb_s1 : yb ≠ s1 := (hs1_y (Fin.last w)).symm
        have hne_b0_s1 : b0 ≠ s1 := (hs1_b (Fin.last w).castSucc).symm
        have hne_xb_s2 : xb ≠ s2 := (hs2_x (Fin.last w)).symm
        have hne_yb_s2 : yb ≠ s2 := (hs2_y (Fin.last w)).symm
        have hne_b0_s2 : b0 ≠ s2 := (hs2_b (Fin.last w).castSucc).symm
        have hne_xb_b1 : xb ≠ b1 := hx_b (Fin.last w) (Fin.last (w + 1))
        have hne_yb_b1 : yb ≠ b1 := hy_b (Fin.last w) (Fin.last (w + 1))
        have hstep_z : ∀ u, π_step z u = if u = b1 then
            (if z xb = z yb then z b0 else z yb) else z u := by
          intro u
          have hz_s1 : z s1 = 0 := hprev.1
          have hz_s2 : z s2 = 0 := hprev.2.1
          -- Evaluate `π_prep z` sequentially (O(1) per gate, ZERO nested `if` blowup!)
          let z1 := π_c1 z
          let z2 := π_c2 z1
          let z3 := π_c3 z2
          let z4 := π_c4 z3
          have hz4_eq : π_prep z = z4 := rfl
          have hz1_s1 : z1 s1 = z xb := by
            simp only [z1, π_c1, cnotEquiv, Equiv.coe_fn_mk, hz_s1, ↓reduceIte]
            rcases qubit_cases (z xb) with h | h <;> simp [h]
          have hz1_yb : z1 yb = z yb := by simp [z1, π_c1, cnotEquiv, hne_yb_s1]
          have hz1_b0 : z1 b0 = z b0 := by simp [z1, π_c1, cnotEquiv, hne_b0_s1]
          have hz1_s2 : z1 s2 = 0 := by simp [z1, π_c1, cnotEquiv, hs12.symm, hz_s2]
          have hz2_s1 : z2 s1 = if z xb = z yb then 0 else 1 := by
            simp only [z2, π_c2, cnotEquiv, Equiv.coe_fn_mk, hz1_s1, hz1_yb, ↓reduceIte]
            rcases qubit_cases (z xb) with h1 | h1 <;> rcases qubit_cases (z yb) with h2 | h2 <;> simp [h1, h2]
          have hz2_yb : z2 yb = z yb := by simp [z2, π_c2, cnotEquiv, hne_yb_s1, hz1_yb]
          have hz2_b0 : z2 b0 = z b0 := by simp [z2, π_c2, cnotEquiv, hne_b0_s1, hz1_b0]
          have hz2_s2 : z2 s2 = 0 := by simp [z2, π_c2, cnotEquiv, hs12.symm, hz1_s2]
          have hz3_s1 : z3 s1 = z2 s1 := by simp [z3, π_c3, cnotEquiv, hs12]
          have hz3_yb : z3 yb = z yb := by simp [z3, π_c3, cnotEquiv, hne_yb_s2, hz2_yb]
          have hz3_s2 : z3 s2 = z b0 := by
            simp only [z3, π_c3, cnotEquiv, Equiv.coe_fn_mk, hz2_b0, hz2_s2, ↓reduceIte]
            rcases qubit_cases (z b0) with h | h <;> simp [h]
          have hz4_s1 : z4 s1 = if z xb = z yb then 0 else 1 := by
            simp [z4, π_c4, cnotEquiv, hs12, hz3_s1, hz2_s1]
          have hz4_s2 : z4 s2 = if z b0 = z yb then 0 else 1 := by
            simp only [z4, π_c4, cnotEquiv, Equiv.coe_fn_mk, hz3_yb, hz3_s2, ↓reduceIte]
            rcases qubit_cases (z b0) with h1 | h1 <;> rcases qubit_cases (z yb) with h2 | h2 <;> simp [h1, h2]
          have hz4_b0 : z4 b0 = z b0 := hprep_out z b0 hne_b0_s1 hne_b0_s2
          have hz4_b1 : z4 b1 = 0 := by rw [← hz4_eq, hprep_out z b1 hne_s1_b1.symm hne_s2_b1.symm, hz_b1]
          have hprep_upd_b1 : ∀ v', π_prep (Function.update z b1 v') = Function.update z4 b1 v' := by
            intro v'
            simp only [π_prep, π_c1, π_c2, π_c3, π_c4, Equiv.trans_apply]
            rw [cnotEquiv_update_of_ne xb s1 _ z b1 hne_xb_b1.symm hne_s1_b1.symm v',
              cnotEquiv_update_of_ne yb s1 _ _ b1 hne_yb_b1.symm hne_s1_b1.symm v',
              cnotEquiv_update_of_ne b0 s2 _ _ b1 hne_b0_b1.symm hne_s2_b1.symm v',
              cnotEquiv_update_of_ne yb s2 _ _ b1 hne_yb_b1.symm hne_s2_b1.symm v']
          have hact : π_tof (π_c5 (π_prep z)) =
              π_prep (Function.update z b1 (if z xb = z yb then z b0 else z yb)) := by
            rw [hprep_upd_b1, hz4_eq]
            let z5 := π_c5 z4
            have hz5_s1 : z5 s1 = z4 s1 := by simp [z5, π_c5, cnotEquiv, hne_s1_b1]
            have hz5_s2 : z5 s2 = z4 s2 := by simp [z5, π_c5, cnotEquiv, hne_s2_b1]
            have hz5_b1 : z5 b1 = z b0 := by
              simp only [z5, π_c5, cnotEquiv, Equiv.coe_fn_mk, hz4_b0, hz4_b1, ↓reduceIte]
              rcases qubit_cases (z b0) with h | h <;> simp [h]
            funext j
            by_cases hjb1 : j = b1
            · subst hjb1
              change π_tof z5 b1 = _
              simp only [π_tof, toffoliEquiv, Equiv.coe_fn_mk, Function.update_self, ↓reduceIte,
                hz5_s1, hz5_s2, hz5_b1, hz4_s1, hz4_s2]
              rcases qubit_cases (z xb) with h1 | h1 <;>
                rcases qubit_cases (z yb) with h2 | h2 <;>
                rcases qubit_cases (z b0) with h3 | h3 <;> simp [h1, h2, h3]
            · simp [π_tof, toffoliEquiv, π_c5, cnotEquiv, hjb1]
          have hprep_eq : π_prep.symm (π_tof (π_c5 (π_prep z))) =
              Function.update z b1 (if z xb = z yb then z b0 else z yb) := by
            rw [hact, Equiv.symm_apply_apply]
          have := congrFun hprep_eq u
          change π_step z u = _
          dsimp only [π_step, Equiv.trans_apply]
          rw [this]
          by_cases hu : u = b1 <;> simp [hu]
        refine ⟨by rw [show π x s1 = π_step z s1 from rfl, hstep_z s1, ite_of_neg hne_s1_b1, hprev.1],
          by rw [show π x s2 = π_step z s2 from rfl, hstep_z s2, ite_of_neg hne_s2_b1, hprev.2.1], ?_⟩
        rw [show π x b1 = π_step z b1 from rfl, hstep_z b1, ite_of_pos rfl, hz_xb, hz_yb, hprev.2.2]
        rw [qubitVecToNat_snoc (fun i => x (xs i)), qubitVecToNat_snoc (fun i => x (ys i))]
        have hlt_x := qubitVecToNat_lt (fun i : Fin w => x (xs i.castSucc))
        have hlt_y := qubitVecToNat_lt (fun i : Fin w => x (ys i.castSucc))
        rcases qubit_cases (x xb) with h1 | h1 <;>
          rcases qubit_cases (x yb) with h2 | h2
        · simp only [xb, yb, h1, h2, Fin.val_zero, zero_mul, add_zero, ↓reduceIte]
        · simp only [xb, yb, h1, h2, Fin.val_zero, Fin.val_one, zero_mul, one_mul, add_zero,
            show (0 : Qubit) ≠ 1 by decide, ↓reduceIte]
          rw [ite_of_pos (by omega)]
        · simp only [xb, yb, h1, h2, Fin.val_zero, Fin.val_one, zero_mul, one_mul, add_zero,
            show (1 : Qubit) ≠ 0 by decide, ↓reduceIte]
          rw [ite_of_neg (by omega)]
        · simp only [xb, yb, h1, h2, Fin.val_one, one_mul, ↓reduceIte]
          by_cases hlt : qubitVecToNat (fun i : Fin w => x (xs i.castSucc)) <
              qubitVecToNat (fun i : Fin w => x (ys i.castSucc))
          · rw [ite_of_pos hlt, ite_of_pos (by omega)]
          · rw [ite_of_neg hlt, ite_of_neg (by omega)]

/-- **Exact reversible `w`-bit unsigned comparator `ltCmpWord` (`out ⊕= 1_{x < y}`):**
    Uses `w + 3` clean ancillas (`bor : Fin (w + 1)` + `s1, s2`, all returned to `0`)
    and `48 * w + 1` Clifford+T gates with ZERO error! -/
def ltCmpWord {N : ℕ} (w : ℕ) (xs ys : Fin w → Fin N) (out : Fin N)
    (bor : Fin (w + 1) → Fin N) (s1 s2 : Fin N)
    (hbor_inj : Function.Injective bor)
    (hx_b : ∀ r s, xs r ≠ bor s) (hy_b : ∀ r s, ys r ≠ bor s)
    (hs1_x : ∀ r, s1 ≠ xs r) (hs1_y : ∀ r, s1 ≠ ys r) (hs1_b : ∀ s, s1 ≠ bor s)
    (hs2_x : ∀ r, s2 ≠ xs r) (hs2_y : ∀ r, s2 ≠ ys r) (hs2_b : ∀ s, s2 ≠ bor s)
    (hs12 : s1 ≠ s2)
    (ho_b : ∀ s, out ≠ bor s) : List (CliffordTGate N) :=
  let w_c := ltBorrowCompute w xs ys bor s1 s2 hbor_inj hx_b hy_b hs1_x hs1_y hs1_b hs2_x hs2_y hs2_b hs12
  adjointCliffordTWord w_c ++ [.CNOT (bor (Fin.last w)) out (ho_b (Fin.last w)).symm] ++ w_c

lemma ltCmpWord_length {N : ℕ} (w : ℕ) (xs ys : Fin w → Fin N) (out : Fin N)
    (bor : Fin (w + 1) → Fin N) (s1 s2 : Fin N)
    (hbor_inj : Function.Injective bor)
    (hx_b : ∀ r s, xs r ≠ bor s) (hy_b : ∀ r s, ys r ≠ bor s)
    (hs1_x : ∀ r, s1 ≠ xs r) (hs1_y : ∀ r, s1 ≠ ys r) (hs1_b : ∀ s, s1 ≠ bor s)
    (hs2_x : ∀ r, s2 ≠ xs r) (hs2_y : ∀ r, s2 ≠ ys r) (hs2_b : ∀ s, s2 ≠ bor s)
    (hs12 : s1 ≠ s2) (ho_b : ∀ s, out ≠ bor s) :
    (ltCmpWord w xs ys out bor s1 s2 hbor_inj hx_b hy_b hs1_x hs1_y hs1_b hs2_x hs2_y hs2_b hs12 ho_b).length =
      48 * w + 1 := by
  simp only [ltCmpWord, List.length_append, adjointCliffordTWord_length, List.length_singleton,
    ltBorrowCompute_length]
  omega

/-- Exact specification of `ltCmpWord` on every state with clean ancillas `0`. -/
theorem evalCliffordTWord_ltCmp {N : ℕ} (w : ℕ) (xs ys : Fin w → Fin N) (out : Fin N)
    (bor : Fin (w + 1) → Fin N) (s1 s2 : Fin N)
    (hbor_inj : Function.Injective bor)
    (hx_b : ∀ r s, xs r ≠ bor s) (hy_b : ∀ r s, ys r ≠ bor s)
    (hs1_x : ∀ r, s1 ≠ xs r) (hs1_y : ∀ r, s1 ≠ ys r) (hs1_b : ∀ s, s1 ≠ bor s)
    (hs2_x : ∀ r, s2 ≠ xs r) (hs2_y : ∀ r, s2 ≠ ys r) (hs2_b : ∀ s, s2 ≠ bor s)
    (hs12 : s1 ≠ s2) (ho_b : ∀ s, out ≠ bor s)
    (ho_x : ∀ r, out ≠ xs r) (ho_y : ∀ r, out ≠ ys r) (ho_s1 : out ≠ s1) (ho_s2 : out ≠ s2) :
    ∃ π : QubitVec N ≃ QubitVec N,
      evalCliffordTWord (ltCmpWord w xs ys out bor s1 s2 hbor_inj hx_b hy_b hs1_x hs1_y hs1_b
        hs2_x hs2_y hs2_b hs12 ho_b) = permMat π ∧
      ∀ x : QubitVec N, (∀ s, x (bor s) = 0) → x s1 = 0 → x s2 = 0 →
        π x = Function.update x out
          (if qubitVecToNat (fun i => x (xs i)) < qubitVecToNat (fun i => x (ys i)) then
            1 - x out else x out) := by
  obtain ⟨π_c, heval_c, hout_c, hupd_c, hclean_c⟩ :=
    ltBorrowCompute_perm w xs ys bor s1 s2 hbor_inj hx_b hy_b hs1_x hs1_y hs1_b hs2_x hs2_y hs2_b hs12
  let π_a := cnotEquiv (bor (Fin.last w)) out (ho_b (Fin.last w)).symm
  refine ⟨(π_c.trans π_a).trans π_c.symm, ?_, ?_⟩
  · exact evalCliffordTWord_compute_act_uncompute _ _ π_c π_a heval_c
      (by simp [evalCliffordTWord, evalCliffordTGate_cnot, π_a])
  · intro x hb hs1 hs2
    let bval := if qubitVecToNat (fun i => x (xs i)) < qubitVecToNat (fun i => x (ys i)) then
      1 - x out else x out
    let x' := Function.update x out bval
    have hout_eq : π_c x out = x out := hout_c x out (fun ⟨s, hs⟩ => ho_b s hs.symm) ho_s1 ho_s2
    have hbor_eq : π_c x (bor (Fin.last w)) =
        if qubitVecToNat (fun i => x (xs i)) < qubitVecToNat (fun i => x (ys i)) then 1 else 0 :=
      (hclean_c x hb hs1 hs2).2.2
    have hact : π_a (π_c x) = π_c x' := by
      rw [hupd_c x out ho_x ho_y ho_b ho_s1 ho_s2 bval]
      funext u
      by_cases hu : u = out
      · subst hu
        simp only [π_a, cnotEquiv, Equiv.coe_fn_mk, Function.update_self, hout_eq, hbor_eq, bval,
          ↓reduceIte]
        by_cases hlt : qubitVecToNat (fun i => x (xs i)) < qubitVecToNat (fun i => x (ys i)) <;>
          simp [hlt]
      · simp [π_a, cnotEquiv, hu]
    dsimp only [Equiv.trans_apply]
    rw [hact, Equiv.symm_apply_apply]

/-! ### Exact Controlled `2^r`-Slot Tree Router (`routeWord`) -/

/-- Exact bit-0 conditional flip on `QubitVec (r + 1)`. -/
def routeSwap0Equiv (r : ℕ) (b : Qubit) : QubitVec (r + 1) ≃ QubitVec (r + 1) where
  toFun := fun s => if b = 1 then Function.update s 0 (1 - s 0) else s
  invFun := fun s => if b = 1 then Function.update s 0 (1 - s 0) else s
  left_inv := fun s => by
    split_ifs
    · funext j
      by_cases hj : j = 0
      · subst hj; simp only [Function.update_self]
        rcases qubit_cases (s 0) with h | h <;> simp [h]
      · simp [hj]
    · rfl
  right_inv := fun s => by
    split_ifs
    · funext j
      by_cases hj : j = 0
      · subst hj; simp only [Function.update_self]
        rcases qubit_cases (s 0) with h | h <;> simp [h]
      · simp [hj]
    · rfl

/-- Exact slot-index permutation realized by `routeWord` when address bits equal `a : QubitVec r`.
    Satisfies `routeSlotPerm r a 0 = a`! -/
def routeSlotPerm : ∀ (r : ℕ), QubitVec r → (QubitVec r ≃ QubitVec r)
  | 0, _ => Equiv.refl _
  | r + 1, a =>
      let recP := routeSlotPerm r (fun i => a i.succ)
      let liftRec : QubitVec (r + 1) ≃ QubitVec (r + 1) :=
        { toFun := fun s => if s 0 = 0 then Fin.cons 0 (recP (fun i => s i.succ)) else s
          invFun := fun s => if s 0 = 0 then Fin.cons 0 (recP.symm (fun i => s i.succ)) else s
          left_inv := fun s => by
            by_cases hs : s 0 = 0
            · simp only [hs, ↓reduceIte, Fin.cons_zero]
              funext j; cases j using Fin.cases with
              | zero => simpa using hs.symm
              | succ i => simp [Fin.cons_succ]
            · simp [hs]
          right_inv := fun s => by
            by_cases hs : s 0 = 0
            · simp only [hs, ↓reduceIte, Fin.cons_zero]
              funext j; cases j using Fin.cases with
              | zero => simpa using hs.symm
              | succ i => simp [Fin.cons_succ]
            · simp [hs] }
      liftRec.trans (routeSwap0Equiv r (a 0))

lemma routeSlotPerm_zero : ∀ (r : ℕ) (a : QubitVec r), routeSlotPerm r a 0 = a
  | 0, a => by funext i; exact Fin.elim0 i
  | r + 1, a => by
      have ih := routeSlotPerm_zero r (fun i => a i.succ)
      have h0 : (0 : QubitVec (r + 1)) 0 = 0 := rfl
      have htail : (fun i : Fin r => (0 : QubitVec (r + 1)) i.succ) = 0 := rfl
      simp only [routeSlotPerm, Equiv.trans_apply, Equiv.coe_fn_mk, h0, htail, ih, ↓reduceIte,
        routeSwap0Equiv]
      funext j
      cases j using Fin.cases with
      | zero =>
          rcases qubit_cases (a 0) with h | h <;> simp [h]
      | succ i =>
          by_cases h : a 0 = 1 <;> simp [h, Fin.cons_succ]

/-- Swap `n` parallel qubit pairs `(p i, q i)` controlled on `c`, in `17 * n` Clifford+T gates. -/
def cswapRegWord {N : ℕ} :
    ∀ (n : ℕ) (c : Fin N) (p q : Fin n → Fin N)
      (_hcp : ∀ i, c ≠ p i) (_hcq : ∀ i, c ≠ q i) (_hpq : ∀ i, p i ≠ q i),
      List (CliffordTGate N)
  | 0, _, _, _, _, _, _ => []
  | n + 1, c, p, q, hcp, hcq, hpq =>
      cswapWord c (p (Fin.last n)) (q (Fin.last n)) (hcp (Fin.last n)) (hcq (Fin.last n))
        (hpq (Fin.last n)) ++
      cswapRegWord n c (fun i => p i.castSucc) (fun i => q i.castSucc)
        (fun i => hcp i.castSucc) (fun i => hcq i.castSucc) (fun i => hpq i.castSucc)

lemma cswapRegWord_length {N : ℕ} :
    ∀ (n : ℕ) (c : Fin N) (p q : Fin n → Fin N)
      (hcp : ∀ i, c ≠ p i) (hcq : ∀ i, c ≠ q i) (hpq : ∀ i, p i ≠ q i),
      (cswapRegWord n c p q hcp hcq hpq).length = 17 * n
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, c, p, q, hcp, hcq, hpq => by
      have ih := cswapRegWord_length n c (fun i => p i.castSucc) (fun i => q i.castSucc)
        (fun i => hcp i.castSucc) (fun i => hcq i.castSucc) (fun i => hpq i.castSucc)
      simp only [cswapRegWord, List.length_append, cswapWord_length, ih]; omega

/-- Controlled-SWAP of a pair of `n`-qubit registers permutation. -/
def cswapRegEquiv {N : ℕ} (n : ℕ) (c : Fin N) (p q : Fin n → Fin N)
    (hp_inj : Function.Injective p) (hq_inj : Function.Injective q)
    (hcp : ∀ i, c ≠ p i) (hcq : ∀ i, c ≠ q i) (hpq : ∀ i j, p i ≠ q j) :
    QubitVec N ≃ QubitVec N where
  toFun := fun x u =>
    if x c = 1 then
      if h1 : ∃ i, u = p i then x (q h1.choose)
      else if h2 : ∃ i, u = q i then x (p h2.choose)
      else x u
    else x u
  invFun := fun x u =>
    if x c = 1 then
      if h1 : ∃ i, u = p i then x (q h1.choose)
      else if h2 : ∃ i, u = q i then x (p h2.choose)
      else x u
    else x u
  left_inv := fun x => funext fun u => by
    have hnc_p : ¬ ∃ i, c = p i := fun ⟨i, hi⟩ => hcp i hi
    have hnc_q : ¬ ∃ i, c = q i := fun ⟨i, hi⟩ => hcq i hi
    by_cases hc : x c = 1
    · dsimp only
      simp only [hc, ↓reduceIte, dite_of_neg hnc_p, dite_of_neg hnc_q]
      by_cases h1 : ∃ i, u = p i
      · rcases h1 with ⟨i, rfl⟩
        have hp_ex : ∃ k, p i = p k := ⟨i, rfl⟩
        have hq_ex : ∃ k, q i = q k := ⟨i, rfl⟩
        have hp_c : hp_ex.choose = i := hp_inj hp_ex.choose_spec.symm
        have hq_not_p : ¬ ∃ k, q i = p k := fun ⟨k, hk⟩ => hpq k i hk.symm
        have hq_c : hq_ex.choose = i := hq_inj hq_ex.choose_spec.symm
        simp only [dite_of_pos hp_ex, dite_of_neg hq_not_p, dite_of_pos hq_ex, hp_c, hq_c]
      · by_cases h2 : ∃ i, u = q i
        · rcases h2 with ⟨i, rfl⟩
          have hq_ex : ∃ k, q i = q k := ⟨i, rfl⟩
          have hp_ex : ∃ k, p i = p k := ⟨i, rfl⟩
          have hq_c : hq_ex.choose = i := hq_inj hq_ex.choose_spec.symm
          have hp_c : hp_ex.choose = i := hp_inj hp_ex.choose_spec.symm
          simp only [dite_of_neg h1, dite_of_pos hq_ex, dite_of_pos hp_ex, hq_c, hp_c]
        · simp [h1, h2]
    · simp [hc]
  right_inv := fun x => funext fun u => by
    have hnc_p : ¬ ∃ i, c = p i := fun ⟨i, hi⟩ => hcp i hi
    have hnc_q : ¬ ∃ i, c = q i := fun ⟨i, hi⟩ => hcq i hi
    by_cases hc : x c = 1
    · dsimp only
      simp only [hc, ↓reduceIte, dite_of_neg hnc_p, dite_of_neg hnc_q]
      by_cases h1 : ∃ i, u = p i
      · rcases h1 with ⟨i, rfl⟩
        have hp_ex : ∃ k, p i = p k := ⟨i, rfl⟩
        have hq_ex : ∃ k, q i = q k := ⟨i, rfl⟩
        have hp_c : hp_ex.choose = i := hp_inj hp_ex.choose_spec.symm
        have hq_not_p : ¬ ∃ k, q i = p k := fun ⟨k, hk⟩ => hpq k i hk.symm
        have hq_c : hq_ex.choose = i := hq_inj hq_ex.choose_spec.symm
        simp only [dite_of_pos hp_ex, dite_of_neg hq_not_p, dite_of_pos hq_ex, hp_c, hq_c]
      · by_cases h2 : ∃ i, u = q i
        · rcases h2 with ⟨i, rfl⟩
          have hq_ex : ∃ k, q i = q k := ⟨i, rfl⟩
          have hp_ex : ∃ k, p i = p k := ⟨i, rfl⟩
          have hq_c : hq_ex.choose = i := hq_inj hq_ex.choose_spec.symm
          have hp_c : hp_ex.choose = i := hp_inj hp_ex.choose_spec.symm
          simp only [dite_of_neg h1, dite_of_pos hq_ex, dite_of_pos hp_ex, hq_c, hp_c]
        · simp [h1, h2]
    · simp [hc]

lemma evalCliffordTWord_cswapReg {N : ℕ} :
    ∀ (n : ℕ) (c : Fin N) (p q : Fin n → Fin N)
      (hp_inj : Function.Injective p) (hq_inj : Function.Injective q)
      (hcp : ∀ i, c ≠ p i) (hcq : ∀ i, c ≠ q i) (hpq : ∀ i j, p i ≠ q j),
      evalCliffordTWord (cswapRegWord n c p q hcp hcq (fun i => hpq i i)) =
        permMat (cswapRegEquiv n c p q hp_inj hq_inj hcp hcq hpq)
  | 0, c, p, q, hp_inj, hq_inj, hcp, hcq, hpq => by
      rw [cswapRegWord, evalCliffordTWord, ← permMat_one]
      congr 1; ext x u
      simp [cswapRegEquiv]
  | n + 1, c, p, q, hp_inj, hq_inj, hcp, hcq, hpq => by
      have ih := evalCliffordTWord_cswapReg n c (fun i => p i.castSucc) (fun i => q i.castSucc)
        (fun i j h => Fin.castSucc_injective _ (hp_inj h))
        (fun i j h => Fin.castSucc_injective _ (hq_inj h))
        (fun i => hcp i.castSucc) (fun i => hcq i.castSucc)
        (fun i j => hpq i.castSucc j.castSucc)
      rw [cswapRegWord, evalCliffordTWord_append, evalCliffordTWord_cswap, ih, permMat_mul]
      congr 1; ext x u
      simp only [Equiv.trans_apply, cswapEquiv, cswapRegEquiv, Equiv.coe_fn_mk]
      have hcc : (if x c = 1 then
          if h1 : ∃ i : Fin n, c = p i.castSucc then x (q h1.choose.castSucc)
          else if h2 : ∃ i : Fin n, c = q i.castSucc then x (p h2.choose.castSucc)
          else x c
        else x c) = x c := by
        have h1 : ¬ ∃ i : Fin n, c = p i.castSucc := fun ⟨i, hi⟩ => hcp i.castSucc hi
        have h2 : ¬ ∃ i : Fin n, c = q i.castSucc := fun ⟨i, hi⟩ => hcq i.castSucc hi
        simp [h1, h2]
      rw [hcc]
      by_cases hc : x c = 1
      · simp only [hc, ↓reduceIte]
        by_cases hup : u = p (Fin.last n)
        · subst hup
          have h1 : ¬ ∃ i : Fin n, q (Fin.last n) = p i.castSucc := fun ⟨i, hi⟩ => hpq i.castSucc (Fin.last n) hi.symm
          have h2 : ¬ ∃ i : Fin n, q (Fin.last n) = q i.castSucc := fun ⟨i, hi⟩ => hq_inj.ne (Fin.castSucc_ne_last i).symm hi
          have hp_c : (⟨Fin.last n, rfl⟩ : ∃ k, p (Fin.last n) = p k).choose = Fin.last n :=
            hp_inj (⟨Fin.last n, rfl⟩ : ∃ k, p (Fin.last n) = p k).choose_spec.symm
          simp [h1, h2, hp_c]
        · by_cases huq : u = q (Fin.last n)
          · subst huq
            have h1 : ¬ ∃ i : Fin n, p (Fin.last n) = p i.castSucc := fun ⟨i, hi⟩ => hp_inj.ne (Fin.castSucc_ne_last i).symm hi
            have h2 : ¬ ∃ i : Fin n, p (Fin.last n) = q i.castSucc := fun ⟨i, hi⟩ => hpq (Fin.last n) i.castSucc hi
            have hnp : ¬ ∃ k, q (Fin.last n) = p k := fun ⟨k, hk⟩ => hpq k (Fin.last n) hk.symm
            have hq_c : (⟨Fin.last n, rfl⟩ : ∃ k, q (Fin.last n) = q k).choose = Fin.last n :=
              hq_inj (⟨Fin.last n, rfl⟩ : ∃ k, q (Fin.last n) = q k).choose_spec.symm
            simp [hup, h1, h2, hnp, hq_c]
          · simp only [hup, huq, ↓reduceIte]
            by_cases h1 : ∃ i : Fin n, u = p i.castSucc
            · rcases h1 with ⟨i, rfl⟩
              have he1 : ∃ k : Fin n, p i.castSucc = p k.castSucc := ⟨i, rfl⟩
              have he2 : ∃ k : Fin (n + 1), p i.castSucc = p k := ⟨i.castSucc, rfl⟩
              have hc1 : he1.choose = i := Fin.castSucc_injective _ (hp_inj he1.choose_spec.symm)
              have hc2 : he2.choose = i.castSucc := hp_inj he2.choose_spec.symm
              simp only [dite_of_pos he1, dite_of_pos he2, hc1, hc2]
            · have h1' : ¬ ∃ k : Fin (n + 1), u = p k := by
                rintro ⟨k, rfl⟩
                cases k using Fin.lastCases with
                | cast i => exact h1 ⟨i, rfl⟩
                | last => exact hup rfl
              by_cases h2 : ∃ i : Fin n, u = q i.castSucc
              · rcases h2 with ⟨i, rfl⟩
                have he1 : ∃ k : Fin n, q i.castSucc = q k.castSucc := ⟨i, rfl⟩
                have he2 : ∃ k : Fin (n + 1), q i.castSucc = q k := ⟨i.castSucc, rfl⟩
                have hc1 : he1.choose = i := Fin.castSucc_injective _ (hq_inj he1.choose_spec.symm)
                have hc2 : he2.choose = i.castSucc := hq_inj he2.choose_spec.symm
                simp only [dite_of_neg h1, dite_of_neg h1', dite_of_pos he1, dite_of_pos he2, hc1, hc2]
              · have h2' : ¬ ∃ k : Fin (n + 1), u = q k := by
                  rintro ⟨k, rfl⟩
                  cases k using Fin.lastCases with
                  | cast i => exact h2 ⟨i, rfl⟩
                  | last => exact huq rfl
                simp [h1, h1', h2, h2']
      · simp [hc]

/-- Swap all `2^r` pairs `(Fin.cons 0 s, Fin.cons 1 s)` of `n`-qubit slots controlled on `c`. -/
def cswapHalvesWord {N : ℕ} (r n : ℕ) (c : Fin N) (slots : QubitVec (r + 1) → Fin n → Fin N)
    (hcs : ∀ s q, c ≠ slots s q)
    (hslots_inj : ∀ s1 q1 s2 q2, slots s1 q1 = slots s2 q2 → s1 = s2 ∧ q1 = q2) :
    List (CliffordTGate N) :=
  (List.finRange (2 ^ r)).flatMap fun k =>
    let s := natToQubitVec r k.val
    cswapRegWord n c (slots (Fin.cons 0 s)) (slots (Fin.cons 1 s))
      (fun q => hcs _ q) (fun q => hcs _ q)
      (fun q h => by
        have h01 := (hslots_inj _ q _ q h).1
        have := congrFun h01 0
        simp at this)

lemma cswapHalvesWord_length {N : ℕ} (r n : ℕ) (c : Fin N) (slots : QubitVec (r + 1) → Fin n → Fin N)
    (hcs : ∀ s q, c ≠ slots s q)
    (hslots_inj : ∀ s1 q1 s2 q2, slots s1 q1 = slots s2 q2 → s1 = s2 ∧ q1 = q2) :
    (cswapHalvesWord r n c slots hcs hslots_inj).length = 17 * 2 ^ r * n := by
  simp only [cswapHalvesWord, List.length_flatMap, cswapRegWord_length, List.map_const',
    List.length_finRange, List.sum_replicate, smul_eq_mul]
  ring

/-- **Exact controlled `2^r`-slot tree router (`routeWord`):**
    Routes slot `a = (fun k => x (addr k))` into slot `0` in `17 * (2^r - 1) * n` Clifford+T gates
    with **ZERO** extra ancillas and **ZERO** error! -/
def routeWord {N : ℕ} :
    ∀ (r n : ℕ) (addr : Fin r → Fin N) (slots : QubitVec r → Fin n → Fin N)
      (_has : ∀ k s q, addr k ≠ slots s q)
      (_hslots_inj : ∀ s1 q1 s2 q2, slots s1 q1 = slots s2 q2 → s1 = s2 ∧ q1 = q2),
      List (CliffordTGate N)
  | 0, _, _, _, _, _ => []
  | r + 1, n, addr, slots, has, hslots_inj =>
      routeWord r n (fun i => addr i.succ) (fun s q => slots (Fin.cons 0 s) q)
        (fun i s q => has i.succ (Fin.cons 0 s) q)
        (fun s1 q1 s2 q2 h =>
          let ⟨hs, hq⟩ := hslots_inj _ q1 _ q2 h
          ⟨funext fun i => by simpa [Fin.cons_succ] using congrFun hs i.succ, hq⟩) ++
      cswapHalvesWord r n (addr 0) slots (fun s q => has 0 s q) hslots_inj

lemma routeWord_length {N : ℕ} :
    ∀ (r n : ℕ) (addr : Fin r → Fin N) (slots : QubitVec r → Fin n → Fin N)
      (has : ∀ k s q, addr k ≠ slots s q)
      (hslots_inj : ∀ s1 q1 s2 q2, slots s1 q1 = slots s2 q2 → s1 = s2 ∧ q1 = q2),
      (routeWord r n addr slots has hslots_inj).length = 17 * (2 ^ r - 1) * n
  | 0, _, _, _, _, _ => by simp [routeWord]
  | r + 1, n, addr, slots, has, hslots_inj => by
      have ih := routeWord_length r n (fun i => addr i.succ) (fun s q => slots (Fin.cons 0 s) q)
        (fun i s q => has i.succ (Fin.cons 0 s) q)
        (fun s1 q1 s2 q2 h =>
          let ⟨hs, hq⟩ := hslots_inj _ q1 _ q2 h
          ⟨funext fun i => by simpa [Fin.cons_succ] using congrFun hs i.succ, hq⟩)
      simp only [routeWord, List.length_append, ih, cswapHalvesWord_length]
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      have h2 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow (r + 1) 2 (by norm_num)
      zify [h1, h2]
      have h3 : (2 : ℤ) ^ (r + 1) = (2 : ℤ) ^ r + (2 : ℤ) ^ r := by ring
      rw [h3]; ring

/-- Exact permutation induced by `cswapHalvesWord`: swaps `Fin.cons 0 s` and `Fin.cons 1 s` when `x c = 1`. -/
def cswapHalvesEquiv {N : ℕ} (r n : ℕ) (c : Fin N) (slots : QubitVec (r + 1) → Fin n → Fin N)
    (hcs : ∀ s q, c ≠ slots s q)
    (hslots_inj : ∀ s1 q1 s2 q2, slots s1 q1 = slots s2 q2 → s1 = s2 ∧ q1 = q2) :
    QubitVec N ≃ QubitVec N where
  toFun := fun x u =>
    if h : ∃ p : QubitVec (r + 1) × Fin n, u = slots p.1 p.2 then
      x (slots (routeSwap0Equiv r (x c) h.choose.1) h.choose.2)
    else x u
  invFun := fun x u =>
    if h : ∃ p : QubitVec (r + 1) × Fin n, u = slots p.1 p.2 then
      x (slots (routeSwap0Equiv r (x c) h.choose.1) h.choose.2)
    else x u
  left_inv := fun x => funext fun u => by
    have hnc : ¬ ∃ p : QubitVec (r + 1) × Fin n, c = slots p.1 p.2 := fun ⟨p, hp⟩ => hcs p.1 p.2 hp
    have hcc : (if h : ∃ p : QubitVec (r + 1) × Fin n, c = slots p.1 p.2 then
        x (slots (routeSwap0Equiv r (x c) h.choose.1) h.choose.2) else x c) = x c := by simp [hnc]
    by_cases h : ∃ p : QubitVec (r + 1) × Fin n, u = slots p.1 p.2
    · rcases h with ⟨⟨s, q⟩, rfl⟩
      have he1 : ∃ p : QubitVec (r + 1) × Fin n, slots s q = slots p.1 p.2 := ⟨(s, q), rfl⟩
      have hch1 : he1.choose = (s, q) := by
        have ⟨hs, hq⟩ := hslots_inj _ _ _ _ he1.choose_spec
        exact Prod.ext hs.symm hq.symm
      set s' := routeSwap0Equiv r (x c) s
      have he2 : ∃ p : QubitVec (r + 1) × Fin n, slots s' q = slots p.1 p.2 := ⟨(s', q), rfl⟩
      have hch2 : he2.choose = (s', q) := by
        have ⟨hs, hq⟩ := hslots_inj _ _ _ _ he2.choose_spec
        exact Prod.ext hs.symm hq.symm
      have hinv : routeSwap0Equiv r (x c) s' = s := (routeSwap0Equiv r (x c)).left_inv s
      dsimp only
      rw [dite_of_pos he1, hch1, hcc]
      change (if h : ∃ p : QubitVec (r + 1) × Fin n, slots s' q = slots p.1 p.2 then
        x (slots (routeSwap0Equiv r (x c) h.choose.1) h.choose.2) else x (slots s' q)) = x (slots s q)
      rw [dite_of_pos he2, hch2, hinv]
    · simp [h]
  right_inv := fun x => funext fun u => by
    have hnc : ¬ ∃ p : QubitVec (r + 1) × Fin n, c = slots p.1 p.2 := fun ⟨p, hp⟩ => hcs p.1 p.2 hp
    have hcc : (if h : ∃ p : QubitVec (r + 1) × Fin n, c = slots p.1 p.2 then
        x (slots (routeSwap0Equiv r (x c) h.choose.1) h.choose.2) else x c) = x c := by simp [hnc]
    by_cases h : ∃ p : QubitVec (r + 1) × Fin n, u = slots p.1 p.2
    · rcases h with ⟨⟨s, q⟩, rfl⟩
      have he1 : ∃ p : QubitVec (r + 1) × Fin n, slots s q = slots p.1 p.2 := ⟨(s, q), rfl⟩
      have hch1 : he1.choose = (s, q) := by
        have ⟨hs, hq⟩ := hslots_inj _ _ _ _ he1.choose_spec
        exact Prod.ext hs.symm hq.symm
      set s' := routeSwap0Equiv r (x c) s
      have he2 : ∃ p : QubitVec (r + 1) × Fin n, slots s' q = slots p.1 p.2 := ⟨(s', q), rfl⟩
      have hch2 : he2.choose = (s', q) := by
        have ⟨hs, hq⟩ := hslots_inj _ _ _ _ he2.choose_spec
        exact Prod.ext hs.symm hq.symm
      have hinv : routeSwap0Equiv r (x c) s' = s := (routeSwap0Equiv r (x c)).left_inv s
      dsimp only
      rw [dite_of_pos he1, hch1, hcc]
      change (if h : ∃ p : QubitVec (r + 1) × Fin n, slots s' q = slots p.1 p.2 then
        x (slots (routeSwap0Equiv r (x c) h.choose.1) h.choose.2) else x (slots s' q)) = x (slots s q)
      rw [dite_of_pos he2, hch2, hinv]
    · simp [h]

private lemma evalCliffordTWord_cswapHalves_list {N : ℕ} (r n : ℕ) (c : Fin N)
    (slots : QubitVec (r + 1) → Fin n → Fin N)
    (hcs : ∀ s q, c ≠ slots s q)
    (hslots_inj : ∀ s1 q1 s2 q2, slots s1 q1 = slots s2 q2 → s1 = s2 ∧ q1 = q2)
    (L : List (Fin (2 ^ r))) (hnd : L.Nodup) :
    ∃ π : QubitVec N ≃ QubitVec N,
      evalCliffordTWord (L.flatMap fun k =>
        let s := natToQubitVec r k.val
        cswapRegWord n c (slots (Fin.cons 0 s)) (slots (Fin.cons 1 s))
          (fun q => hcs _ q) (fun q => hcs _ q)
          (fun q h => by have := congrFun (hslots_inj _ q _ q h).1 0; simp at this)) = permMat π ∧
      (∀ x u, (∀ k ∈ L, ∀ b : Qubit, ∀ q, u ≠ slots (Fin.cons b (natToQubitVec r k.val)) q) → π x u = x u) ∧
      (∀ x k, k ∈ L → ∀ b : Qubit, ∀ q,
        π x (slots (Fin.cons b (natToQubitVec r k.val)) q) =
          x (slots (routeSwap0Equiv r (x c) (Fin.cons b (natToQubitVec r k.val))) q)) := by
  induction L with
  | nil =>
      exact ⟨Equiv.refl _, by simp [evalCliffordTWord, permMat_one], fun _ _ _ => rfl,
        fun _ _ h => nomatch h⟩
  | cons k0 rest ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨π_r, heval_r, hout_r, hin_r⟩ := ih hnd.2
      let s0 := natToQubitVec r k0.val
      have hp_inj : Function.Injective (slots (Fin.cons 0 s0)) := fun q1 q2 h => (hslots_inj _ q1 _ q2 h).2
      have hq_inj : Function.Injective (slots (Fin.cons 1 s0)) := fun q1 q2 h => (hslots_inj _ q1 _ q2 h).2
      have hpq : ∀ q1 q2, slots (Fin.cons 0 s0) q1 ≠ slots (Fin.cons 1 s0) q2 := fun q1 q2 h => by
        have := congrFun (hslots_inj _ q1 _ q2 h).1 0; simp at this
      let π_0 := cswapRegEquiv n c (slots (Fin.cons 0 s0)) (slots (Fin.cons 1 s0))
        hp_inj hq_inj (fun q => hcs _ q) (fun q => hcs _ q) hpq
      refine ⟨π_r.trans π_0, ?_, ?_, ?_⟩
      · simp only [List.flatMap_cons, evalCliffordTWord_append, heval_r]
        rw [evalCliffordTWord_cswapReg n c _ _ hp_inj hq_inj (fun q => hcs _ q) (fun q => hcs _ q) hpq,
          permMat_mul]
      · intro x u hu
        have hu_r : π_r x u = x u := hout_r x u (fun k hk => hu k (List.mem_cons_of_mem _ hk))
        have hnp : ¬ ∃ q, u = slots (Fin.cons 0 s0) q := fun ⟨q, hq⟩ => hu k0 List.mem_cons_self 0 q hq
        have hnq : ¬ ∃ q, u = slots (Fin.cons 1 s0) q := fun ⟨q, hq⟩ => hu k0 List.mem_cons_self 1 q hq
        dsimp only [Equiv.trans_apply, π_0, cswapRegEquiv, Equiv.coe_fn_mk]
        simp [hnp, hnq, hu_r]
      · intro x k hk b q
        have hxc : π_r x c = x c := hout_r x c (fun _ _ _ _ => hcs _ _)
        rcases List.mem_cons.mp hk with rfl | hk_rest
        · have hu_r : ∀ b' : Qubit, π_r x (slots (Fin.cons b' s0) q) = x (slots (Fin.cons b' s0) q) := fun b' =>
            hout_r x _ (fun k' hk' b'' q' h => by
              have hs_eq := (hslots_inj _ q _ q' h).1
              have htail : natToQubitVec r k.val = natToQubitVec r k'.val :=
                funext fun i => by simpa [Fin.cons_succ] using congrFun hs_eq i.succ
              have hk_eq : k = k' := (qubitVecEquivFin r).symm.injective htail
              exact hnd.1 (hk_eq ▸ hk'))
          dsimp only [Equiv.trans_apply, π_0, cswapRegEquiv, Equiv.coe_fn_mk]
          rw [hxc]
          change (if x c = 1 then
              if h1 : ∃ i, slots (Fin.cons b s0) q = slots (Fin.cons 0 s0) i then
                π_r x (slots (Fin.cons 1 s0) h1.choose)
              else if h2 : ∃ i, slots (Fin.cons b s0) q = slots (Fin.cons 1 s0) i then
                π_r x (slots (Fin.cons 0 s0) h2.choose)
              else π_r x (slots (Fin.cons b s0) q)
            else π_r x (slots (Fin.cons b s0) q)) =
            x (slots (routeSwap0Equiv r (x c) (Fin.cons b s0)) q)
          rcases qubit_cases b with rfl | rfl
          · have heq0 : ∃ q', slots (Fin.cons 0 s0) q = slots (Fin.cons 0 s0) q' := ⟨q, rfl⟩
            have hch : heq0.choose = q := hp_inj heq0.choose_spec.symm
            rcases qubit_cases (x c) with hc | hc
            · simp only [hc, show (0 : Qubit) ≠ 1 by decide, ↓reduceIte, routeSwap0Equiv, Equiv.coe_fn_mk]
              exact hu_r 0
            · simp only [hc, ↓reduceIte, routeSwap0Equiv, Equiv.coe_fn_mk]
              rw [dite_of_pos heq0, hch, hu_r 1]
              congr 2; funext j; cases j using Fin.cases with
              | zero => simp
              | succ i => simp [Fin.cons_succ]
          · have hnp : ¬ ∃ q', slots (Fin.cons 1 s0) q = slots (Fin.cons 0 s0) q' :=
              fun ⟨q', hq'⟩ => hpq q' q hq'.symm
            have heq1 : ∃ q', slots (Fin.cons 1 s0) q = slots (Fin.cons 1 s0) q' := ⟨q, rfl⟩
            have hch : heq1.choose = q := hq_inj heq1.choose_spec.symm
            rcases qubit_cases (x c) with hc | hc
            · simp only [hc, show (0 : Qubit) ≠ 1 by decide, ↓reduceIte, routeSwap0Equiv, Equiv.coe_fn_mk]
              exact hu_r 1
            · simp only [hc, ↓reduceIte, routeSwap0Equiv, Equiv.coe_fn_mk]
              rw [dite_of_neg hnp, dite_of_pos heq1, hch, hu_r 0]
              congr 2; funext j; cases j using Fin.cases with
              | zero => simp
              | succ i => simp [Fin.cons_succ]
        · have hnp : ¬ ∃ q', slots (Fin.cons b (natToQubitVec r k.val)) q = slots (Fin.cons 0 s0) q' := fun ⟨q', h⟩ => by
            have htail : natToQubitVec r k.val = natToQubitVec r k0.val :=
              funext fun i => by simpa [Fin.cons_succ] using congrFun (hslots_inj _ q _ q' h).1 i.succ
            exact hnd.1 (((qubitVecEquivFin r).symm.injective htail) ▸ hk_rest)
          have hnq : ¬ ∃ q', slots (Fin.cons b (natToQubitVec r k.val)) q = slots (Fin.cons 1 s0) q' := fun ⟨q', h⟩ => by
            have htail : natToQubitVec r k.val = natToQubitVec r k0.val :=
              funext fun i => by simpa [Fin.cons_succ] using congrFun (hslots_inj _ q _ q' h).1 i.succ
            exact hnd.1 (((qubitVecEquivFin r).symm.injective htail) ▸ hk_rest)
          dsimp only [Equiv.trans_apply, π_0, cswapRegEquiv, Equiv.coe_fn_mk]
          simp [hnp, hnq, hin_r x k hk_rest b q]

lemma evalCliffordTWord_cswapHalves {N : ℕ} (r n : ℕ) (c : Fin N)
    (slots : QubitVec (r + 1) → Fin n → Fin N)
    (hcs : ∀ s q, c ≠ slots s q)
    (hslots_inj : ∀ s1 q1 s2 q2, slots s1 q1 = slots s2 q2 → s1 = s2 ∧ q1 = q2) :
    evalCliffordTWord (cswapHalvesWord r n c slots hcs hslots_inj) =
      permMat (cswapHalvesEquiv r n c slots hcs hslots_inj) := by
  obtain ⟨π, heval, hout, hin⟩ :=
    evalCliffordTWord_cswapHalves_list r n c slots hcs hslots_inj
      (List.finRange (2 ^ r)) (List.nodup_finRange (2 ^ r))
  rw [cswapHalvesWord, heval]
  congr 1; apply Equiv.ext; intro x; funext u
  by_cases h : ∃ p : QubitVec (r + 1) × Fin n, u = slots p.1 p.2
  · rcases h with ⟨⟨s, q⟩, rfl⟩
    have he1 : ∃ p : QubitVec (r + 1) × Fin n, slots s q = slots p.1 p.2 := ⟨(s, q), rfl⟩
    have hch : he1.choose = (s, q) := by
      have ⟨hs, hq⟩ := hslots_inj _ _ _ _ he1.choose_spec
      exact Prod.ext hs.symm hq.symm
    let t : QubitVec r := fun i => s i.succ
    let k : Fin (2 ^ r) := qubitVecEquivFin r t
    have hk_nat : natToQubitVec r k.val = t := (qubitVecEquivFin r).left_inv t
    have hs_eq : s = Fin.cons (s 0) (natToQubitVec r k.val) := by
      rw [hk_nat]; funext j; cases j using Fin.cases with
      | zero => simp
      | succ i => simp [t]
    dsimp only [cswapHalvesEquiv, Equiv.coe_fn_mk]
    rw [dite_of_pos he1, hch, hs_eq]
    exact hin x k (List.mem_finRange k) (s 0) q
  · dsimp only [cswapHalvesEquiv, Equiv.coe_fn_mk]
    rw [dite_of_neg h]
    exact hout x u (fun k _ b q hu => h ⟨(Fin.cons b (natToQubitVec r k.val), q), hu⟩)

/-- **Exact specification of `routeWord`:**
    `evalCliffordTWord (routeWord ...) = permMat π` where `π` fixes all non-slot wires
    and maps every slot wire `slots s q` to `x (slots (routeSlotPerm r (fun k => x (addr k)) s) q)`,
    in particular routing `slots a q` into `slots 0 q`! -/
theorem evalCliffordTWord_route {N : ℕ} :
    ∀ (r n : ℕ) (addr : Fin r → Fin N) (slots : QubitVec r → Fin n → Fin N)
      (has : ∀ k s q, addr k ≠ slots s q)
      (hslots_inj : ∀ s1 q1 s2 q2, slots s1 q1 = slots s2 q2 → s1 = s2 ∧ q1 = q2),
      ∃ π : QubitVec N ≃ QubitVec N,
        evalCliffordTWord (routeWord r n addr slots has hslots_inj) = permMat π ∧
        (∀ x u, (∀ s q, u ≠ slots s q) → π x u = x u) ∧
        (∀ x s q, π x (slots s q) = x (slots (routeSlotPerm r (fun k => x (addr k)) s) q))
  | 0, _, _, _, _, _ =>
      ⟨Equiv.refl _, by simp [routeWord, evalCliffordTWord, permMat_one],
        fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | r + 1, n, addr, slots, has, hslots_inj => by
      have hslots0_inj : ∀ s1 q1 s2 q2, slots (Fin.cons 0 s1) q1 = slots (Fin.cons 0 s2) q2 → s1 = s2 ∧ q1 = q2 :=
        fun s1 q1 s2 q2 h =>
          let ⟨hs, hq⟩ := hslots_inj _ q1 _ q2 h
          ⟨funext fun i => by simpa [Fin.cons_succ] using congrFun hs i.succ, hq⟩
      obtain ⟨π_rec, heval_rec, hout_rec, hin_rec⟩ :=
        evalCliffordTWord_route r n (fun i => addr i.succ) (fun s q => slots (Fin.cons 0 s) q)
          (fun i s q => has i.succ (Fin.cons 0 s) q) hslots0_inj
      let π_sw := cswapHalvesEquiv r n (addr 0) slots (fun s q => has 0 s q) hslots_inj
      refine ⟨π_sw.trans π_rec, ?_, ?_, ?_⟩
      · rw [routeWord, evalCliffordTWord_append, heval_rec, evalCliffordTWord_cswapHalves, permMat_mul]
      · intro x u hu
        dsimp only [Equiv.trans_apply]
        rw [hout_rec _ u (fun s q => hu (Fin.cons 0 s) q)]
        have hns : ¬ ∃ p : QubitVec (r + 1) × Fin n, u = slots p.1 p.2 := fun ⟨p, hp⟩ => hu p.1 p.2 hp
        dsimp only [π_sw, cswapHalvesEquiv, Equiv.coe_fn_mk]
        rw [dite_of_neg hns]
      · intro x s q
        dsimp only [Equiv.trans_apply]
        have hsw_addr : ∀ i : Fin r, π_sw x (addr i.succ) = x (addr i.succ) := fun i => by
          have hns : ¬ ∃ p : QubitVec (r + 1) × Fin n, addr i.succ = slots p.1 p.2 :=
            fun ⟨p, hp⟩ => has i.succ p.1 p.2 hp
          dsimp only [π_sw, cswapHalvesEquiv, Equiv.coe_fn_mk]
          rw [dite_of_neg hns]
        have hsw_slot : ∀ s' : QubitVec (r + 1),
            π_sw x (slots s' q) = x (slots (routeSwap0Equiv r (x (addr 0)) s') q) := fun s' => by
          have he1 : ∃ p : QubitVec (r + 1) × Fin n, slots s' q = slots p.1 p.2 := ⟨(s', q), rfl⟩
          have hch : he1.choose = (s', q) := by
            have ⟨hs, hq⟩ := hslots_inj _ _ _ _ he1.choose_spec
            exact Prod.ext hs.symm hq.symm
          dsimp only [π_sw, cswapHalvesEquiv, Equiv.coe_fn_mk]
          rw [dite_of_pos he1, hch]
        by_cases hs0 : s 0 = 0
        · have hs_eq : s = Fin.cons 0 (fun i => s i.succ) := by
            funext j; cases j using Fin.cases with
            | zero => simpa using hs0
            | succ i => simp
          conv_lhs => rw [hs_eq]
          rw [hin_rec (π_sw x) (fun i => s i.succ) q]
          have ha_eq : (fun i : Fin r => π_sw x (addr i.succ)) = fun i => x (addr i.succ) := funext hsw_addr
          rw [ha_eq, hsw_slot]
          simp [routeSlotPerm, hs0]
        · have hnot0 : ∀ t q', slots s q ≠ slots (Fin.cons 0 t) q' := fun t q' h => by
            have := congrFun (hslots_inj _ q _ q' h).1 0
            exact hs0 (by simpa using this)
          rw [hout_rec (π_sw x) (slots s q) hnot0, hsw_slot]
          simp [routeSlotPerm, hs0]

end ExactReversibleGadgets

end WUP.GeneralTomography

end