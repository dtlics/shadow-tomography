import WUP.ADAPTGradients.StructuralL1Stage1Work

/-!
# Finite programs for the approximation access in L.1

An oracle is given by finite register code, independent of the requested precision.
The prologue loads the precision and its power of two. One fixed step is iterated
a polynomial number of times, with register tests available inside the step.
The program has no access to real inputs or functions of the requested precision.
A single format and clock are used by all the scalar programs of one instance.

The semantic promise is dyadic approximation of the specified real numbers.
The polynomial price follows from the syntax, even on malformed numerical inputs.
-/

namespace WUP.ADAPTGradients
open WUP.Foundations

namespace L1Oracle

/-- One deterministic step. Constants and shift distances are fixed in the source. -/
inductive Code (R : ℕ) where
  | skip
  | const (dst : Fin R) (n : ℕ)
  | mov (dst src : Fin R)
  | add (dst a b : Fin R)
  | sub (dst a b : Fin R)
  | mul (dst a b : Fin R)
  | divMod (q r a b : Fin R)
  | sqrt (dst a : Fin R)
  | lt (dst a b : Fin R)
  | shl (dst a : Fin R) (k : ℕ)
  | shr (dst a : Fin R) (k : ℕ)
  | seq (x y : Code R)
  | ifNz (test : Fin R) (yes no : Code R)

variable {R M B w : ℕ}

def Code.emit (W : ℕ) : Code R → SRamProg R 0 W
  | .skip => .nop
  | .const i n => .instr (.loadConst i (sramWrap W n))
  | .mov i j => .instr (.mov i j)
  | .add i a b => .instr (.addMod i a b)
  | .sub i a b => .instr (.subMod i a b)
  | .mul i a b => .instr (.mulLo i a b)
  | .divMod q r a b => .instr (.divMod q r a b)
  | .sqrt i a => .instr (.sqrtWord i a)
  | .lt i a b => .instr (.cmpLt i a b)
  | .shl i a k => .instr (.shl i a k)
  | .shr i a k => .instr (.shr i a k)
  | .seq x y => .seq (x.emit W) (y.emit W)
  | .ifNz i x y => .ifNz i (x.emit W) (y.emit W)

def Code.size : Code R → ℕ
  | .seq x y => x.size + y.size
  | .ifNz _ x y => 1 + max x.size y.size
  | _ => 1

theorem Code.zeroCoins (x : Code R) (W : ℕ) : sramMaxCoins (x.emit W) = 0 := by
  induction x <;> simp_all [emit, sramMaxCoins, sramInstrCoins]

theorem Code.cost (x : Code R) {W : ℕ} (hw : 1 ≤ W) :
    sramWorstBitOps (x.emit W) ≤ x.size * (16 * W ^ 2) := by
  have h : 4 * W ≤ 16 * W ^ 2 := by nlinarith
  induction x with
  | seq x y hx hy =>
      simp only [emit, sramWorstBitOps, size, add_mul]
      exact Nat.add_le_add hx hy
  | ifNz i x y hx hy =>
      simp only [emit, sramWorstBitOps, size, add_mul, one_mul, sramWordWidth, max_eq_right hw]
      refine Nat.add_le_add (by omega) (max_le ?_ ?_)
      · exact hx.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
      · exact hy.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  | _ => simp [emit, size, sramWorstBitOps, sramInstrCost, sramAluCost, sramMulCost,
      sramWordWidth, max_eq_right hw, h]

/-- Base two at precision zero lets the fixed program choose enough bits
    for the integer part, as well as polynomial workspace at every precision. -/
def width (d p : ℕ) := 2 * (p + 2) ^ (d + 1)

lemma width_ge (d p : ℕ) : 2 * (p + 1) ≤ width d p := by
  unfold width
  refine Nat.mul_le_mul_left _ ((Nat.le_succ _).trans ?_)
  simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < p + 2 by omega) (show 1 ≤ d + 1 by omega)

/-- Register 0 holds p, register 1 initially holds 2^p and returns magnitude,
register 2 returns the sign (nonzero means negative). -/
def program (d t p : ℕ) (x : Code (R + 3)) : SRamProg (R + 3) 0 (width d p) :=
  .seq (.instr (.loadConst 0 (sramWrap _ p)))
    (.seq (.instr (.loadConst 1 (sramWrap _ 1)))
      (.seq (.instr (.shl 1 1 p))
        (.repeatN ((p + 2) ^ t) (x.emit _))))

def initial (R W : ℕ) := sramInitState (R + 3) 0 W (fun _ => sramZero W)

def run (d t p : ℕ) (x : Code (R + 3)) :=
  sramFinalState (program d t p x) (fun _ => false) (initial R _)

def magnitude (d t p : ℕ) (x : Code (R + 3)) : ℕ := ((run d t p x).regs 1).val

def signed (d t p : ℕ) (x : Code (R + 3)) : ℤ :=
  if ((run d t p x).regs 2).val = 0 then magnitude d t p x else -(magnitude d t p x : ℤ)

theorem program_spec (d t p : ℕ) (x : Code (R + 3)) :
    sramMaxCoins (program d t p x) = 0 ∧
    sramWorstBitOps (program d t p x) ≤
      (x.size + 3) * 64 * 2 ^ (t + 2 * (d + 1)) * (p + 1) ^ (t + 2 * (d + 1)) := by
  have hw : 1 ≤ width d p := by have := width_ge d p; omega
  refine ⟨by simp [program, sramMaxCoins, sramInstrCoins, Code.zeroCoins], ?_⟩
  simp only [program, sramWorstBitOps, sramInstrCost, sramAluCost, sramWordWidth, max_eq_right hw]
  have hc := Nat.mul_le_mul_left ((p + 2) ^ t) (x.cost hw)
  have hu : 4 * width d p ≤ (p + 2) ^ t * (16 * width d p ^ 2) :=
    (show 4 * width d p ≤ 16 * width d p ^ 2 by nlinarith).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  calc
    _ ≤ ((p + 2) ^ t * (16 * width d p ^ 2)) +
          (((p + 2) ^ t * (16 * width d p ^ 2)) +
          (((p + 2) ^ t * (16 * width d p ^ 2)) + (p + 2) ^ t * (x.size * (16 * width d p ^ 2)))) :=
      Nat.add_le_add hu (Nat.add_le_add hu (Nat.add_le_add hu hc))
    _ = (x.size + 3) * 64 * (p + 2) ^ (t + 2 * (d + 1)) := by
      unfold width
      rw [pow_add _ t, mul_comm 2 (d + 1), pow_mul]
      ring
    _ ≤ _ := by
      rw [mul_assoc _ (2^_) ((p+1)^_), ← mul_pow]
      gcongr
      omega


/-- All precision-dependent computations come from the finite programs in this bundle. -/
structure Sources (M B w : ℕ) where
  T_w : RatWord (w + 1)
  eps_w : RatWord (w + 1)
  beta_w : RatWord (w + 1)
  kappa_w : RatWord (w + 1)
  delta_w : RatWord (w + 1)
  extraRegs : ℕ
  widthDegree : ℕ
  clockDegree : ℕ
  lambdaCode : Code (extraRegs + 3)
  rowCode : Fin B → Fin M → Code (extraRegs + 3)

namespace Sources

variable (s : Sources M B w)

def numLam (p : ℕ) := magnitude s.widthDegree s.clockDegree p s.lambdaCode
def numBeta (p : ℕ) (b : Fin B) (j : Fin M) := signed s.widthDegree s.clockDegree p (s.rowCode b j)

def price (p : ℕ) :=
  let work := fun c : Code (s.extraRegs + 3) => sramWorstBitOps (program s.widthDegree s.clockDegree p c)
  max (work s.lambdaCode) (Finset.univ.sup fun bj : Fin B × Fin M => work (s.rowCode bj.1 bj.2))

def maxSteps :=
  max s.lambdaCode.size (Finset.univ.sup fun bj : Fin B × Fin M => (s.rowCode bj.1 bj.2).size)

def degree := s.clockDegree + 2 * (s.widthDegree + 1)

/-- A uniform price coefficient after converting the clock and register
    bounds to powers of p+1, including the p=0 query. -/
def maxSize := (s.maxSteps + 3) * 2^s.degree

lemma price_le (p : ℕ) :
    s.price p ≤ (s.maxSize + 3) * 64 * (p + 1) ^ s.degree := by
  have aux : ∀ x : Code (s.extraRegs + 3), x.size ≤ s.maxSteps →
      sramWorstBitOps (program s.widthDegree s.clockDegree p x) ≤
        (s.maxSize + 3) * 64 * (p + 1) ^ s.degree := by
    intro x hx
    apply (program_spec _ _ _ _).2.trans
    rw [mul_right_comm (x.size+3) 64]
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right hx 3)).trans (Nat.le_add_right _ _)
  refine max_le (aux _ (le_max_left _ _)) (Finset.sup_le fun bj hbj => aux _ ?_)
  exact (Finset.le_sup (f := fun z : Fin B × Fin M => (s.rowCode z.1 z.2).size) hbj).trans
    (le_max_right _ _)

theorem price_poly (p : ℕ) :
    (s.price p : ℝ) ≤ (((s.maxSize + 3) * 64 : ℕ) : ℝ) * ((w + p + 1 : ℕ) : ℝ) ^ s.degree := by
  exact_mod_cast (s.price_le p).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show p + 1 ≤ w + p + 1 by omega) s.degree))

/-- The real parameters are semantic labels. No program inspects them. -/
def input (lam : ℝ) (rows : Fin B → Fin M → ℝ) : GradApproxOracleInput M B w where
  lam := lam
  betaMat := rows
  T_w := s.T_w
  eps_w := s.eps_w
  beta_w := s.beta_w
  kappa_w := s.kappa_w
  delta_w := s.delta_w
  lamApprox := s.numLam
  betaApprox := s.numBeta
  oracleBitOps := s.price

/-- Promises on the scalar data and approximation errors. No resource premise. -/
structure Represents (s : Sources M B w) (lam : ℝ) (rows : Fin B → Fin M → ℝ) : Prop where
  lam_pos : 0 < lam
  lam_le_pow : lam ≤ (2 : ℝ) ^ w
  T_num_pos : 0 < intWordToInt s.T_w.num
  T_den_pos : 0 < wordToNat s.T_w.den
  eps_num_pos : 0 < intWordToInt s.eps_w.num
  eps_den_pos : 0 < wordToNat s.eps_w.den
  beta_num_pos : 0 < intWordToInt s.beta_w.num
  beta_den_pos : 0 < wordToNat s.beta_w.den
  kappa_num_pos : 0 < intWordToInt s.kappa_w.num
  kappa_den_pos : 0 < wordToNat s.kappa_w.den
  delta_num_pos : 0 < intWordToInt s.delta_w.num
  delta_den_pos : 0 < wordToNat s.delta_w.den

  beta_ge1 : 1 ≤ ratWordToReal s.beta_w
  delta_lt_half : ratWordToReal s.delta_w < 1 / 2
  beta_row : ∀ b, ∑ j, |rows b j| ≤ ratWordToReal s.beta_w
  lam_err : ∀ p, |(s.numLam p : ℝ) / (2 : ℝ) ^ p - lam| ≤ 1 / (2 : ℝ) ^ p
  beta_err : ∀ p b j, |(s.numBeta p b j : ℝ) / (2 : ℝ) ^ p - rows b j| ≤ 1 / (2 : ℝ) ^ p

variable {lam : ℝ} {rows : Fin B → Fin M → ℝ}

theorem valid (h : s.Represents lam rows) : (s.input lam rows).Valid :=
  ⟨h.lam_pos, h.lam_le_pow, h.T_num_pos, h.T_den_pos, h.eps_num_pos, h.eps_den_pos,
    h.beta_num_pos, h.beta_den_pos, h.kappa_num_pos, h.kappa_den_pos, h.delta_num_pos,
    h.delta_den_pos, h.beta_ge1, h.delta_lt_half, h.beta_row, h.lam_err, h.beta_err,
    ⟨(((s.maxSize + 3) * 64 : ℕ) : ℝ), s.degree, by positivity, s.price_poly⟩⟩

def actualCost (p : ℕ) (x : Code (s.extraRegs + 3)) :=
  sramBitOps (program s.widthDegree s.clockDegree p x) (fun _ => false) (initial s.extraRegs _)

theorem execution_le (lam : ℝ) (rows : Fin B → Fin M → ℝ) :
    let i := s.input lam rows
    s.actualCost (approxInputLamPrec i) s.lambdaCode +
      (∑ b, ∑ j, s.actualCost (approxInputBetaPrec i) (s.rowCode b j)) ≤ sL1OracleBits i := by
  intro i
  apply Nat.add_le_add
  · exact (sramBitOps_le_worst _ _ _).trans (le_max_left _ _)
  let p := approxInputBetaPrec i
  calc
    _ ≤ ∑ _b : Fin B, ∑ _j : Fin M, s.price p := by
      refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun j _ => ?_
      apply (sramBitOps_le_worst _ _ _).trans
      refine le_trans ?_ (le_max_right _ _)
      exact Finset.le_sup (f := fun z : Fin B × Fin M =>
        sramWorstBitOps (program s.widthDegree s.clockDegree p (s.rowCode z.1 z.2))) (Finset.mem_univ (b,j))
    _ = M * B * s.price p := by simp; ring

theorem oracle_work (n a : ℕ) (h : s.Represents lam rows) :
    (sL1OracleBits (s.input lam rows) : ℝ) ≤
      2 * (((s.maxSize + 3) * 64 : ℕ) : ℝ) *
        (64 * sL1Base n a (s.input lam rows)) ^ (s.degree + 2) :=
  sL1OracleBits_le n a _ (s.valid h) _ _ (by positivity) s.price_poly

end Sources

/-! The D5 programs square 2^p and shift once before taking the integer square root.
The inverse-square-root approximation returns 1 at precision zero. -/

def d5 : Sources 2 1 8 where
  T_w := d5RatWord 1 1
  eps_w := d5RatWord 1 4
  beta_w := d5RatWord 1 1
  kappa_w := d5RatWord 1 16
  delta_w := d5RatWord 1 4
  extraRegs := 0
  widthDegree := 0
  clockDegree := 0
  lambdaCode := .seq (.mul 1 1 1) (.seq (.shl 1 1 1) (.sqrt 1 1))
  rowCode := fun _ j => if j = 0 then
      .ifNz 0 (.seq (.mul 1 1 1) (.seq (.shr 1 1 1) (.sqrt 1 1))) .skip
    else .const 1 0

private lemma d5_bounds (p : ℕ) :
    1 < 2 ^ width 0 p ∧ p < 2 ^ width 0 p ∧ 2 ^ p < 2 ^ width 0 p ∧
    2 ^ p * 2 ^ p < 2 ^ width 0 p ∧ (2 ^ p * 2 ^ p) * 2 < 2 ^ width 0 p := by
  have h := width_ge 0 p
  have hpow : 2 ^ p < 2 ^ width 0 p := Nat.pow_lt_pow_right (by decide) (by omega)
  have hp : p < 2 ^ p := Nat.lt_two_pow_self
  rw [← pow_add, ← pow_succ]
  refine ⟨?_, by omega, hpow, Nat.pow_lt_pow_right (by decide) (by omega),
    Nat.pow_lt_pow_right (by decide) (by omega)⟩
  simpa using Nat.pow_lt_pow_right (show 1 < 2 by decide) (show 0 < width 0 p by omega)

private lemma one_iter {W : ℕ} (c : SRamProg R 0 W) (tape : ℕ → Bool) (st : SRamState R 0 W) :
    (execSRam (.repeatN 1 c) tape st).1 = (execSRam c tape st).1 := rfl

theorem d5_numLam (p : ℕ) : d5.numLam p = sqrt2Approx p := by
  obtain ⟨h1, _, h2, h3, h4⟩ := d5_bounds p
  have hw := width_ge 0 p
  have he : 2 * 4 ^ p = (2 ^ p * 2 ^ p) * 2 := by rw [← mul_pow]; ring
  change magnitude 0 0 p (R := 0) (.seq (.mul 1 1 1) (.seq (.shl 1 1 1) (.sqrt 1 1))) = _
  unfold sqrt2Approx
  rw [he]
  simp only [magnitude, run, sramFinalState, program, Code.emit, pow_zero,
    execSRam_seq, one_iter, execSRam_instr,
    execSRamInstr, SRamState.setReg, Function.update_self,
    sramWrap_val_of_lt h1, min_eq_right (show p ≤ width 0 p by omega), one_mul,
    sramWrap_val_of_lt h2, sramWrap_val_of_lt h3, min_eq_right (show 1 ≤ width 0 p by omega),
    pow_one, sramWrap_val_of_lt h4, sramWrap_val_of_lt ((Nat.sqrt_le_self _).trans_lt h4)]

theorem d5_numBeta (p : ℕ) (b : Fin 1) (j : Fin 2) :
    d5.numBeta p b j = if j = 0 then invSqrt2Approx p else 0 := by
  obtain ⟨h1, hp, h2, h3, _⟩ := d5_bounds p
  have hw := width_ge 0 p
  have h4 := (Nat.div_le_self (2 ^ p * 2 ^ p) 2).trans_lt h3
  dsimp only [Sources.numBeta, d5]
  split
  · cases p with
    | zero => rfl
    | succ p =>
      have he : (2 ^ (p+1) * 2 ^ (p+1)) / 2 = 2 ^ (2 * (p+1) - 1) := by
        rw [← pow_add, show p + 1 + (p + 1) = (2 * (p+1) - 1) + 1 by omega, pow_succ,
          Nat.mul_div_cancel _ (by decide : 0 < 2)]
      rw [invSqrt2Approx, ite_eq_right (Nat.succ_ne_zero _), ← he]
      simp only [signed, magnitude, run, sramFinalState, program, Code.emit, pow_zero,
        execSRam_seq, one_iter, execSRam_instr]
      simp only [execSRam, execSRamInstr, SRamState.setReg, Function.update_self,
        Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
        Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide),
        Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide),
        sramWrap_val_of_lt hp, ite_eq_left (Nat.succ_ne_zero p),
        sramWrap_val_of_lt h1, min_eq_right (show p+1 ≤ width 0 (p+1) by omega), one_mul,
        sramWrap_val_of_lt h2, sramWrap_val_of_lt h3, min_eq_right (show 1 ≤ width 0 (p+1) by omega),
        pow_one, sramWrap_val_of_lt h4, sramWrap_val_of_lt ((Nat.sqrt_le_self _).trans_lt h4),
        initial, sramInitState, sramZero_val, ↓reduceIte]
  · simp only [signed, magnitude, run, sramFinalState, program, Code.emit, pow_zero,
      execSRam_seq, one_iter, execSRam_instr,
      execSRamInstr, SRamState.setReg, Function.update_self,
      sramWrap_val_of_lt (Nat.two_pow_pos (width 0 p)), Nat.cast_zero, neg_zero, ite_self]


theorem d5_represents : d5.Represents d5ApproxInput.lam d5ApproxInput.betaMat := by
  have h := d5ApproxInput_valid
  refine ⟨h.lam_pos, h.lam_le_pow, h.T_num_pos, h.T_den_pos, h.eps_num_pos, h.eps_den_pos,
    h.beta_num_pos, h.beta_den_pos, h.kappa_num_pos, h.kappa_den_pos, h.delta_num_pos,
    h.delta_den_pos, h.beta_ge1, h.delta_lt_half, h.beta_row, ?_, ?_⟩
  · intro p
    rw [d5_numLam]
    exact h.lamApprox_err p
  · intro p b j
    rw [d5_numBeta]
    exact h.betaApprox_err p b j

noncomputable def d5Input := d5.input d5ApproxInput.lam d5ApproxInput.betaMat

theorem d5_valid : d5Input.Valid := d5.valid d5_represents

theorem d5_equiv :
    d5Input = { d5ApproxInput with oracleBitOps := d5.price } := by
  have h1 : d5.numLam = sqrt2Approx := funext d5_numLam
  have h2 : d5.numBeta = d5ApproxInput.betaApprox :=
    funext fun p => funext fun b => funext fun j => d5_numBeta p b j
  unfold d5Input Sources.input
  rw [h1, h2]
  rfl

end L1Oracle
end WUP.ADAPTGradients
