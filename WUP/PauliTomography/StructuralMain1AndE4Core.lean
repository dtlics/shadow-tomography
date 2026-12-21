import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import WUP.PauliTomography.ExactRealization

/-!
# Structural Main Theorem 1 & Proposition E.4 — Exact Rational Core, Coin Generators,
  Diagnostics D2/D3/D6, & Deterministic Finite-Input Pauli-Pulse Compilation
  (`WUP.PauliTomography.StructuralMain1AndE4Core`)

Provides the 100% finite, exact-rational & pure-integer foundations closing **`PAULI`**,
**`PAIR`**, **`BITS`**, and Diagnostics **`D2`, `D3`, `D6`** from the v26 correspondence review:

1. **Section 1 (`RatPair` Exact Rational Engine & Exact CDF Table Generators):**
   - Computable exact rationals `RatPair = (num : ℤ, den : ℕ, 0 < den)` with exact `.toReal`
     homomorphisms, explicit `bitLen` bounds, exact integer order checks, exact dyadic floor
     `floorDyadic`, and exact cumulative table generators matching `roundCumProbTable` and
     `ramSampleCDF_RAM`.
2. **Section 2 (Exact Rational Circular Rotation Schedule & Mixture CDFs):**
   - Exact rational mirrors `rotPRat`, `rotpRat`, `pathGramRat`, `pathWeightRat`, `pathCoeffRat`
     proved equal to `InfoGain.Core`'s `rotP`, `rotp`, `pathGram`, `pathWeight`, `pathCoeff`,
     plus telescoping `O(log r)`-bit cumulative table generators `wPiCumTableNat`,
     `wTrCumTableNat`, `wVCumTableNat`, `unifCumTableNat` matching `roundCumProbDist` identically.
3. **Section 3 (Exact Rational `ψ`-Coin Generator & Diagnostic `D6`):**
   - Exact integer recurrence `psiNumDen k j` (common denominator `fallingFactNat k j` dividing
     `k!`), `psiCoinProbRatPair k J'` (denominator `6 * fallingFactNat k J'`), and exact CDF
     generator `psiCoinCumTableNat` matching `roundCumProbDist (psiCoinDist k J') p_bits`.
   - `diagnostic_D6_psi_coin_table_check`: proves that for `J' = 0` (`ψ = 1`) and every `p ≥ 2`
     (including `p ∈ {2, 3, 17, 6296}`), the generated table gives `⌊5 * 2^p / 6⌋ / 2^p ≥ 3/4`,
     strictly distinguishing it from the degenerate valid table `[0, 0, 2^p]` giving probability `0`.
4. **Section 4 (Exact Integer/Rational Schedule, Readout, Feedback, & Diagnostics `D2`, `D3`):**
   - Pure-integer `pauliStartStrengthExp`, `pauliSlotCountExp` (proving `pauliSlotCount` is
     always `4^e` with exact integer square root `2^e`), `pauliPosCountInt` (exact integer
     weights with denominator `2^(2 ν T)`), exact common-denominator `pilotRatioRat`,
     `readoutStepRat`, `pathPredRat`, `fieldCoeffsRat`, `pairReadoutStepRat`, `pairVerifC0Rat`,
     and `pairVerifCFRat`.
   - `diagnostic_D2_offset_cells_check`: exact `R3` count (`m₀ = 37`, `L₀ = 2^6132`, first step
     draws `37 * 2^6132` offset cells per shot vs `C_loop / N = 45,056`, and `S_fn k' ≤ m_max * L_max`).
   - `diagnostic_D3_odd_denominator_ratio_check`: exact `D2` pilot + `ZIII` with `V_ν = 2^58`,
     `1/8` flips (`p = 1/4, z = 3/16`, `p/2 ≤ |z|` passes, `p/z = 4/3`), `M_cell = 2^3101 ≤ 2^6296`,
     and incrementing one cell changes `readoutStepRat.toReal` by `4 / (3 * N * L₀)` (non-dyadic!).
5. **Section 5 (Pure-Integer `2π`-Reduction, Fixed-Point Taylor `R_z(θ)`, & Deterministic
   Uniform-Synth Pauli-Pulse Compiler — `BITS` Foundation):**
   - Pure-integer Euler approximation `piApproxFixed b` (`π/4 = arctan(1/2) + arctan(1/3)`) with
     proved error `≤ 2^(-(b + 4))`, zero `Real.pi` oracle.
   - Pure-integer `rzApproxFixed θ b` (fixed-point `2π`-reduction + Taylor recurrence in `O(b)`-bit
     integers) approximating `rzMat θ.toReal` entrywise to `2^(-b)`.
   - Deterministic zero-`.choose` Clifford+T Pauli-pulse compiler `detPauliPulseWord` parameterized
     by any `UniformFiniteSynth1` (instantiated canonically by `FiniteSolovayKitaev.finiteSynth`),
     with proved spectral, TV (`≤ α`), and gate-length bounds.
-/

namespace WUP.PauliTomography

open BigOperators Set WUP.Foundations WUP.WeakMeasurement WUP.InfoGain
open WUP.GeneralTomography
open scoped Matrix ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: Exact Rational Representation (`RatPair`) & Exact CDF Table Generators -/

section ExactRatPair

/-- Computable exact rational `(num : ℤ) / (den : ℕ)` with strictly positive denominator.
    All arithmetic in the Pauli & Pair controllers uses exact `RatPair` values with proved
    polynomial bit-length bounds (`app_pauli_gates.tex:41–53`, Diagnostic `D3`). -/
structure RatPair where
  num : ℤ
  den : ℕ
  hden : 0 < den

/-- Real value represented by a `RatPair`. -/
noncomputable def RatPair.toReal (x : RatPair) : ℝ :=
  (x.num : ℝ) / (x.den : ℝ)

/-- Bit length of a `RatPair` representation `(num, den)`. -/
def RatPair.bitLen (x : RatPair) : ℕ :=
  Nat.clog 2 (x.num.natAbs + 1) + Nat.clog 2 (x.den + 1) + 2

/-- Embed a natural number as a `RatPair`. -/
def RatPair.ofNat (k : ℕ) : RatPair := ⟨(k : ℤ), 1, Nat.zero_lt_one⟩

/-- Embed an integer as a `RatPair`. -/
def RatPair.ofInt (z : ℤ) : RatPair := ⟨z, 1, Nat.zero_lt_one⟩

/-- Exact dyadic fraction `z / 2^e` as a `RatPair`. -/
def RatPair.ofDyadic (z : ℤ) (e : ℕ) : RatPair :=
  ⟨z, 2 ^ e, pow_pos (by norm_num) e⟩

/-- Exact negative power of two `2^(-e)` as a `RatPair`. -/
def RatPair.ofPow2Neg (e : ℕ) : RatPair :=
  ⟨1, 2 ^ e, pow_pos (by norm_num) e⟩

/-- Negation of a `RatPair`. -/
def RatPair.neg (x : RatPair) : RatPair := ⟨-x.num, x.den, x.hden⟩

/-- Absolute value of a `RatPair`. -/
def RatPair.abs (x : RatPair) : RatPair := ⟨(x.num.natAbs : ℤ), x.den, x.hden⟩

/-- Exact unreduced sum of two `RatPair`s. -/
def RatPair.add (x y : RatPair) : RatPair :=
  ⟨x.num * (y.den : ℤ) + y.num * (x.den : ℤ), x.den * y.den, Nat.mul_pos x.hden y.hden⟩

/-- Exact unreduced difference of two `RatPair`s. -/
def RatPair.sub (x y : RatPair) : RatPair :=
  x.add y.neg

/-- Exact unreduced product of two `RatPair`s. -/
def RatPair.mul (x y : RatPair) : RatPair :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.hden y.hden⟩

/-- Exact square of a `RatPair`. -/
def RatPair.sq (x : RatPair) : RatPair :=
  x.mul x

/-- Exact safe division of two `RatPair`s (returns `0` when `y.num = 0`; exact whenever `y.num ≠ 0`). -/
def RatPair.divSafe (x y : RatPair) : RatPair :=
  if h : y.num = 0 then
    RatPair.ofNat 0
  else if 0 < y.num then
    ⟨x.num * (y.den : ℤ), x.den * y.num.natAbs, Nat.mul_pos x.hden (Int.natAbs_pos.mpr h)⟩
  else
    ⟨-(x.num * (y.den : ℤ)), x.den * y.num.natAbs, Nat.mul_pos x.hden (Int.natAbs_pos.mpr h)⟩

/-- Exact finite sum of `RatPair`s indexed by `Fin m`. -/
def RatPair.sumFin : {m : ℕ} → (Fin m → RatPair) → RatPair
  | 0, _ => RatPair.ofNat 0
  | m + 1, f => (RatPair.sumFin (fun j : Fin m => f j.castSucc)).add (f (Fin.last m))

/-- Exact integer cross-multiplied comparison `x ≤ y`. -/
def RatPair.leCheck (x y : RatPair) : Bool :=
  decide (x.num * (y.den : ℤ) ≤ y.num * (x.den : ℤ))

/-- Exact integer cross-multiplied strict comparison `x < y`. -/
def RatPair.ltCheck (x y : RatPair) : Bool :=
  decide (x.num * (y.den : ℤ) < y.num * (x.den : ℤ))

/-- Exact nonnegative `p`-bit dyadic floor `⌊x * 2^p⌋` via a single natural division. -/
def RatPair.floorDyadic (x : RatPair) (p : ℕ) : ℕ :=
  (x.num.toNat * 2 ^ p) / x.den

/-- Exact `p`-bit rounded cumulative table entries `Fin (D + 1) → ℕ` built from a finite list
    of `RatPair` cumulative probabilities `cum : Fin (D + 1) → RatPair`. -/
def ratCumTableFromPrefix {D : ℕ} (cum : Fin (D + 1) → RatPair) (p : ℕ) : Fin (D + 1) → ℕ :=
  fun k => if k = Fin.last D then 2 ^ p else (cum k).floorDyadic p

/-- Convert a `Fin (D + 1) → ℕ` cumulative table with entries `≤ 2^p` into `BitWord (p + 1)`s
    ready for `ramSampleCDF_RAM`. -/
def cumTableNatToWords {D : ℕ} (T : Fin (D + 1) → ℕ) (p : ℕ) : Fin (D + 1) → BitWord (p + 1) :=
  fun k => natToWord (p + 1) (T k)

lemma RatPair.den_pos_real (x : RatPair) : (0 : ℝ) < (x.den : ℝ) :=
  Nat.cast_pos.mpr x.hden

lemma RatPair.toReal_ofNat (k : ℕ) : (RatPair.ofNat k).toReal = (k : ℝ) := by
  simp [RatPair.ofNat, RatPair.toReal]

lemma RatPair.toReal_ofInt (z : ℤ) : (RatPair.ofInt z).toReal = (z : ℝ) := by
  simp [RatPair.ofInt, RatPair.toReal]

lemma RatPair.toReal_ofDyadic (z : ℤ) (e : ℕ) :
    (RatPair.ofDyadic z e).toReal = (z : ℝ) / ((2 ^ e : ℕ) : ℝ) := rfl

lemma RatPair.toReal_ofPow2Neg (e : ℕ) :
    (RatPair.ofPow2Neg e).toReal = (2 : ℝ) ^ (-(e : ℤ)) := by
  simp [RatPair.ofPow2Neg, RatPair.toReal, _root_.zpow_neg, zpow_natCast, one_div]

lemma RatPair.toReal_neg (x : RatPair) : x.neg.toReal = -x.toReal := by
  simp [RatPair.neg, RatPair.toReal, neg_div]

lemma RatPair.toReal_abs (x : RatPair) : x.abs.toReal = |x.toReal| := by
  have hd : (0 : ℝ) < (x.den : ℝ) := x.den_pos_real
  simp only [RatPair.abs, RatPair.toReal, abs_div, abs_of_pos hd]
  congr 1
  exact_mod_cast (Int.natCast_natAbs x.num).symm

lemma RatPair.toReal_add (x y : RatPair) : (x.add y).toReal = x.toReal + y.toReal := by
  have hx : (x.den : ℝ) ≠ 0 := x.den_pos_real.ne'
  have hy : (y.den : ℝ) ≠ 0 := y.den_pos_real.ne'
  simp only [RatPair.add, RatPair.toReal]
  push_cast
  field_simp [hx, hy]

lemma RatPair.toReal_sub (x y : RatPair) : (x.sub y).toReal = x.toReal - y.toReal := by
  rw [RatPair.sub, RatPair.toReal_add, RatPair.toReal_neg, sub_eq_add_neg]

lemma RatPair.toReal_mul (x y : RatPair) : (x.mul y).toReal = x.toReal * y.toReal := by
  simp only [RatPair.mul, RatPair.toReal]
  push_cast
  ring

lemma RatPair.toReal_sq (x : RatPair) : x.sq.toReal = x.toReal ^ 2 := by
  rw [RatPair.sq, RatPair.toReal_mul, pow_two]

lemma RatPair.toReal_divSafe (x y : RatPair) (hy : y.num ≠ 0) :
    (x.divSafe y).toReal = x.toReal / y.toReal := by
  have hx : (x.den : ℝ) ≠ 0 := x.den_pos_real.ne'
  have hyd : (y.den : ℝ) ≠ 0 := y.den_pos_real.ne'
  have hyn : (y.num : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy
  unfold RatPair.divSafe
  rw [dite_eq_right hy]
  split_ifs with hpos
  · have habs : ((y.num.natAbs : ℕ) : ℝ) = (y.num : ℝ) := by
      have h1 : (y.num.natAbs : ℤ) = y.num := Int.natAbs_of_nonneg (le_of_lt hpos)
      rw [← Int.cast_natCast, h1]
    simp only [RatPair.toReal]
    push_cast
    rw [habs]
    field_simp [hx, hyd, hyn]
  · have hneg : y.num < 0 := lt_of_le_of_ne (not_lt.mp hpos) hy
    have habs : ((y.num.natAbs : ℕ) : ℝ) = -(y.num : ℝ) := by
      have h1 : (y.num.natAbs : ℤ) = -y.num := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
      rw [← Int.cast_natCast, h1, Int.cast_neg]
    simp only [RatPair.toReal]
    push_cast
    rw [habs]
    field_simp [hx, hyd, hyn]

lemma RatPair.toReal_sumFin :
    ∀ {m : ℕ} (f : Fin m → RatPair), (RatPair.sumFin f).toReal = ∑ j : Fin m, (f j).toReal
  | 0, _ => by simp [RatPair.sumFin, RatPair.toReal_ofNat]
  | m + 1, f => by
      simp only [RatPair.sumFin, RatPair.toReal_add, Fin.sum_univ_castSucc]
      rw [RatPair.toReal_sumFin]

lemma RatPair.leCheck_eq_decide (x y : RatPair) :
    x.leCheck y = decide (x.toReal ≤ y.toReal) := by
  have hx : (0 : ℝ) < (x.den : ℝ) := x.den_pos_real
  have hy : (0 : ℝ) < (y.den : ℝ) := y.den_pos_real
  have hiff : x.num * (y.den : ℤ) ≤ y.num * (x.den : ℤ) ↔ x.toReal ≤ y.toReal := by
    unfold RatPair.toReal
    rw [div_le_div_iff₀ hx hy]
    exact_mod_cast Iff.rfl
  unfold RatPair.leCheck
  by_cases h : x.num * (y.den : ℤ) ≤ y.num * (x.den : ℤ)
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

lemma RatPair.ltCheck_eq_decide (x y : RatPair) :
    x.ltCheck y = decide (x.toReal < y.toReal) := by
  have hx : (0 : ℝ) < (x.den : ℝ) := x.den_pos_real
  have hy : (0 : ℝ) < (y.den : ℝ) := y.den_pos_real
  have hiff : x.num * (y.den : ℤ) < y.num * (x.den : ℤ) ↔ x.toReal < y.toReal := by
    unfold RatPair.toReal
    rw [div_lt_div_iff₀ hx hy]
    exact_mod_cast Iff.rfl
  unfold RatPair.ltCheck
  by_cases h : x.num * (y.den : ℤ) < y.num * (x.den : ℤ)
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

lemma RatPair.floorDyadic_eq_floor (x : RatPair) (hx : 0 ≤ x.num) (p : ℕ) :
    ((x.floorDyadic p : ℕ) : ℤ) = Int.floor (x.toReal * (2 : ℝ) ^ p) := by
  have hd : (0 : ℝ) < (x.den : ℝ) := x.den_pos_real
  have hnum : ((x.num.toNat : ℕ) : ℤ) = x.num := Int.toNat_of_nonneg hx
  have hnumR : ((x.num.toNat : ℕ) : ℝ) = (x.num : ℝ) := by exact_mod_cast hnum
  have hlo : (x.floorDyadic p : ℕ) * x.den ≤ x.num.toNat * 2 ^ p :=
    Nat.div_mul_le_self (x.num.toNat * 2 ^ p) x.den
  have hhi : x.num.toNat * 2 ^ p < ((x.floorDyadic p : ℕ) + 1) * x.den := by
    unfold RatPair.floorDyadic
    have hmod := Nat.div_add_mod (x.num.toNat * 2 ^ p) x.den
    have hlt := Nat.mod_lt (x.num.toNat * 2 ^ p) x.hden
    nlinarith only [hmod, hlt]
  have hloR : (x.floorDyadic p : ℝ) ≤ x.toReal * (2 : ℝ) ^ p := by
    unfold RatPair.toReal
    rw [div_mul_eq_mul_div, le_div_iff₀ hd, ← hnumR]
    exact_mod_cast hlo
  have hhiR : x.toReal * (2 : ℝ) ^ p < (x.floorDyadic p : ℝ) + 1 := by
    unfold RatPair.toReal
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd, ← hnumR]
    have hhi' : ((x.num.toNat * 2 ^ p : ℕ) : ℝ) < (((x.floorDyadic p + 1) * x.den : ℕ) : ℝ) := by
      exact_mod_cast hhi
    push_cast at hhi'
    linarith only [hhi']
  symm
  rw [Int.floor_eq_iff]
  exact ⟨by exact_mod_cast hloR, by exact_mod_cast hhiR⟩

lemma ratCumTableFromPrefix_eq_roundCumProbTable {D : ℕ} (q : ProbDistribution (Fin D))
    (cum : Fin (D + 1) → RatPair) (p : ℕ)
    (hnn : ∀ k : Fin (D + 1), 0 ≤ (cum k).num)
    (heq : ∀ k : Fin (D + 1), (cum k).toReal = cumProb q k) (k : Fin (D + 1)) :
    ((ratCumTableFromPrefix cum p k : ℕ) : ℝ) / (2 : ℝ) ^ p = roundCumProbTable q p k := by
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  unfold ratCumTableFromPrefix roundCumProbTable
  split_ifs with hk
  · push_cast; exact div_self h2p.ne'
  · congr 1
    have hfl := (cum k).floorDyadic_eq_floor (hnn k) p
    rw [heq k] at hfl
    exact_mod_cast hfl

lemma ratCumTableFromPrefix_valid {D : ℕ} (hD : 0 < D) (q : ProbDistribution (Fin D))
    (cum : Fin (D + 1) → RatPair) (p : ℕ)
    (hnn : ∀ k : Fin (D + 1), 0 ≤ (cum k).num)
    (heq : ∀ k : Fin (D + 1), (cum k).toReal = cumProb q k) :
    ratCumTableFromPrefix cum p 0 = 0 ∧
    ratCumTableFromPrefix cum p (Fin.last D) = 2 ^ p ∧
    (∀ k : Fin D, ratCumTableFromPrefix cum p k.castSucc ≤ ratCumTableFromPrefix cum p k.succ) ∧
    (∀ k : Fin (D + 1), ratCumTableFromPrefix cum p k ≤ 2 ^ p) := by
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h0ne : (0 : Fin (D + 1)) ≠ Fin.last D := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have h0 : ratCumTableFromPrefix cum p 0 = 0 := by
    have hr := ratCumTableFromPrefix_eq_roundCumProbTable q cum p hnn heq 0
    simp only [roundCumProbTable, h0ne, ↓reduceIte, cumProb_zero, zero_mul, Int.floor_zero,
      Int.cast_zero, zero_div] at hr
    have h0R : (ratCumTableFromPrefix cum p 0 : ℝ) = 0 := by
      exact (div_eq_zero_iff.mp hr).resolve_right h2p.ne'
    exact_mod_cast h0R
  have hlast : ratCumTableFromPrefix cum p (Fin.last D) = 2 ^ p := by
    simp [ratCumTableFromPrefix]
  have hle2p : ∀ k : Fin (D + 1), ratCumTableFromPrefix cum p k ≤ 2 ^ p := by
    intro k
    have hr := ratCumTableFromPrefix_eq_roundCumProbTable q cum p hnn heq k
    have hle1 : roundCumProbTable q p k ≤ 1 := by
      unfold roundCumProbTable
      split_ifs
      · exact le_rfl
      · rw [div_le_one h2p]
        have hcp : cumProb q k ≤ 1 := by rw [← cumProb_last q]; exact cumProb_mono q (Fin.le_last k)
        have hfl : (Int.floor (cumProb q k * (2 : ℝ) ^ p) : ℝ) ≤ cumProb q k * (2 : ℝ) ^ p :=
          Int.floor_le _
        nlinarith
    rw [← hr, div_le_one h2p] at hle1
    exact_mod_cast hle1
  have hmono : ∀ k : Fin D, ratCumTableFromPrefix cum p k.castSucc ≤ ratCumTableFromPrefix cum p k.succ := by
    intro k
    have hr1 := ratCumTableFromPrefix_eq_roundCumProbTable q cum p hnn heq k.castSucc
    have hr2 := ratCumTableFromPrefix_eq_roundCumProbTable q cum p hnn heq k.succ
    have hleR : roundCumProbTable q p k.castSucc ≤ roundCumProbTable q p k.succ := by
      unfold roundCumProbTable
      have hne1 : k.castSucc ≠ Fin.last D := (Fin.castSucc_lt_last k).ne
      simp only [hne1, ↓reduceIte]
      split_ifs with h2
      · rw [div_le_one h2p]
        have hcp : cumProb q k.castSucc ≤ 1 := by
          rw [← cumProb_last q]; exact cumProb_mono q (Fin.le_last _)
        have hfl : (Int.floor (cumProb q k.castSucc * (2 : ℝ) ^ p) : ℝ) ≤ cumProb q k.castSucc * (2 : ℝ) ^ p :=
          Int.floor_le _
        nlinarith
      · refine div_le_div_of_nonneg_right ?_ h2p.le
        exact_mod_cast Int.floor_mono (mul_le_mul_of_nonneg_right
          (cumProb_mono q (Fin.castSucc_le_succ k)) h2p.le)
    rw [← hr1, ← hr2, div_le_div_iff_of_pos_right h2p] at hleR
    exact_mod_cast hleR
  exact ⟨h0, hlast, hmono, hle2p⟩

/-- Exact end-to-end connection: passing `cumTableNatToWords (ratCumTableFromPrefix cum p) p` to
    `ramSampleCDF_RAM` reproduces `roundCumProbDist q p` with ZERO rounding error! -/
theorem ramSampleCDF_RAM_ratCumTable_eq_roundCumProbDist {D : ℕ} (hD : 0 < D)
    (q : ProbDistribution (Fin D)) (cum : Fin (D + 1) → RatPair) (p : ℕ)
    (hnn : ∀ k : Fin (D + 1), 0 ≤ (cum k).num)
    (heq : ∀ k : Fin (D + 1), (cum k).toReal = cumProb q k) :
    probMap (fun u : BitWord p =>
        (ramSampleCDF_RAM D p hD (cumTableNatToWords (ratCumTableFromPrefix cum p) p) u).val)
      (ramUnifBitWordDist p) =
      roundCumProbDist q p := by
  obtain ⟨h0, hlast, hmono, hle2p⟩ := ratCumTableFromPrefix_valid hD q cum p hnn heq
  have hlt : ∀ k : Fin (D + 1), ratCumTableFromPrefix cum p k < 2 ^ (p + 1) := fun k => by
    have h1 := hle2p k
    have h2 : 2 ^ p < 2 ^ (p + 1) := by rw [pow_succ]; have : 0 < 2 ^ p := pow_pos (by norm_num) p; omega
    omega
  have hw : ∀ k : Fin (D + 1),
      wordToNat (cumTableNatToWords (ratCumTableFromPrefix cum p) p k) =
        ratCumTableFromPrefix cum p k := fun k => wordToNat_natToWord_of_lt (hlt k)
  ext j
  have hprob := ramSampleCDF_RAM_prob_eq hD
    (cumTableNatToWords (ratCumTableFromPrefix cum p) p)
    (by rw [hw 0, h0])
    (by rw [hw (Fin.last D), hlast])
    (fun k => by rw [hw k.castSucc, hw k.succ]; exact hmono k) j
  have h1 := ratCumTableFromPrefix_eq_roundCumProbTable q cum p hnn heq j.succ
  have h2 := ratCumTableFromPrefix_eq_roundCumProbTable q cum p hnn heq j.castSucc
  have hm : ratCumTableFromPrefix cum p j.castSucc ≤ ratCumTableFromPrefix cum p j.succ := hmono j
  change (probMap (fun u : BitWord p =>
      (ramSampleCDF_RAM D p hD (cumTableNatToWords (ratCumTableFromPrefix cum p) p) u).val)
    (ramUnifBitWordDist p) j : ℝ) = (roundCumProbDist q p j : ℝ)
  rw [hprob, hw j.succ, hw j.castSucc, Nat.cast_sub hm, sub_div, h1, h2]
  rfl

/-- Exact `p`-bit uniform cumulative table generator `F[k] = ⌊k * 2^p / D⌋` (`F[D] = 2^p`). -/
def unifCumTableNat (D p : ℕ) : Fin (D + 1) → ℕ :=
  fun k => if k = Fin.last D then 2 ^ p else (k.val * 2 ^ p) / D

lemma unifCumTableNat_eq_roundCumProbTable {D : ℕ} (hD : 0 < D) (p : ℕ) (k : Fin (D + 1)) :
    let _ : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
    ((unifCumTableNat D p k : ℕ) : ℝ) / (2 : ℝ) ^ p =
      roundCumProbTable (unifProb (α := Fin D)) p k := by
  intro _
  let cum : Fin (D + 1) → RatPair := fun j => ⟨(j.val : ℤ), D, hD⟩
  have hnn : ∀ j : Fin (D + 1), 0 ≤ (cum j).num := fun j => Int.natCast_nonneg j.val
  have heq : ∀ j : Fin (D + 1), (cum j).toReal = cumProb (unifProb (α := Fin D)) j := fun j => by
    unfold cum RatPair.toReal cumProb
    have hcard : (Finset.univ.filter (fun i : Fin D => i.val < j.val)).card = j.val := by
      have h1 : (Finset.univ.filter (fun i : Fin D => i.val < j.val)).image Fin.val = Finset.range j.val := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          have hlt : x < D := lt_of_lt_of_le hx (Nat.lt_succ_iff.mp j.isLt)
          exact ⟨⟨x, hlt⟩, hx, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, h1, Finset.card_range]
    have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin D => i.val < j.val),
        (unifProb (α := Fin D) i : ℝ) = ((j.val : ℕ) : ℝ) / (D : ℝ) := by
      have hpt : ∀ i : Fin D, (unifProb (α := Fin D) i : ℝ) = 1 / (D : ℝ) := fun _ => by
        simp [unifProb, ProbDistribution.mk', one_div]
      simp_rw [hpt]
      rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_one_div]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    simpa only [Int.cast_natCast] using hsum.symm
  have htab : unifCumTableNat D p k = ratCumTableFromPrefix cum p k := by
    unfold unifCumTableNat ratCumTableFromPrefix RatPair.floorDyadic cum
    split_ifs <;> simp
  rw [htab]
  exact ratCumTableFromPrefix_eq_roundCumProbTable (unifProb (α := Fin D)) cum p hnn heq k

theorem ramSampleCDF_RAM_unifCumTable_eq_roundCumProbDist {D : ℕ} (hD : 0 < D) (p : ℕ) :
    let _ : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
    probMap (fun u : BitWord p =>
        (ramSampleCDF_RAM D p hD (cumTableNatToWords (unifCumTableNat D p) p) u).val)
      (ramUnifBitWordDist p) =
      roundCumProbDist (unifProb (α := Fin D)) p := by
  intro _
  let cum : Fin (D + 1) → RatPair := fun j => ⟨(j.val : ℤ), D, hD⟩
  have hnn : ∀ j : Fin (D + 1), 0 ≤ (cum j).num := fun j => Int.natCast_nonneg j.val
  have heq : ∀ j : Fin (D + 1), (cum j).toReal = cumProb (unifProb (α := Fin D)) j := fun j => by
    unfold cum RatPair.toReal cumProb
    have hcard : (Finset.univ.filter (fun i : Fin D => i.val < j.val)).card = j.val := by
      have h1 : (Finset.univ.filter (fun i : Fin D => i.val < j.val)).image Fin.val = Finset.range j.val := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          have hlt : x < D := lt_of_lt_of_le hx (Nat.lt_succ_iff.mp j.isLt)
          exact ⟨⟨x, hlt⟩, hx, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, h1, Finset.card_range]
    have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin D => i.val < j.val),
        (unifProb (α := Fin D) i : ℝ) = ((j.val : ℕ) : ℝ) / (D : ℝ) := by
      have hpt : ∀ i : Fin D, (unifProb (α := Fin D) i : ℝ) = 1 / (D : ℝ) := fun _ => by
        simp [unifProb, ProbDistribution.mk', one_div]
      simp_rw [hpt]
      rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_one_div]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    simpa only [Int.cast_natCast] using hsum.symm
  have htab : unifCumTableNat D p = ratCumTableFromPrefix cum p := by
    funext k; unfold unifCumTableNat ratCumTableFromPrefix RatPair.floorDyadic cum
    split_ifs <;> simp
  rw [htab]
  exact ramSampleCDF_RAM_ratCumTable_eq_roundCumProbDist hD (unifProb (α := Fin D)) cum p hnn heq

end ExactRatPair

/-! ## Section 2: Exact Rational Circular Rotation Schedule & Telescoping Mixture CDFs -/

section ExactRotationRat

/-- Exact rational circle arc `v₁(R, t) = ((1 - t^2)(R - 1) - 2t) / (1 + t^2)` for integer `R`. -/
def arcV1Rat (R : ℤ) (t : RatPair) : RatPair :=
  let num : ℤ := ((t.den : ℤ) ^ 2 - t.num ^ 2) * (R - 1) - 2 * t.num * (t.den : ℤ)
  let den : ℕ := t.den ^ 2 + t.num.natAbs ^ 2
  have hden : 0 < den := Nat.add_pos_left (pow_pos t.hden 2) _
  ⟨num, den, hden⟩

/-- Exact rational circle arc `v₂(R, t) = (2t(R - 1) + (1 - t^2)) / (1 + t^2)` for integer `R`. -/
def arcV2Rat (R : ℤ) (t : RatPair) : RatPair :=
  let num : ℤ := 2 * t.num * (t.den : ℤ) * (R - 1) + ((t.den : ℤ) ^ 2 - t.num ^ 2)
  let den : ℕ := t.den ^ 2 + t.num.natAbs ^ 2
  have hden : 0 < den := Nat.add_pos_left (pow_pos t.hden 2) _
  ⟨num, den, hden⟩

lemma arcV1Rat_toReal (R : ℤ) (t : RatPair) :
    (arcV1Rat R t).toReal = arcV1 (R : ℝ) t.toReal := by
  have hd : (t.den : ℝ) ≠ 0 := t.den_pos_real.ne'
  have hden : (1 : ℝ) + t.toReal ^ 2 ≠ 0 := by positivity
  have hsq : ((t.num.natAbs : ℕ) : ℝ) ^ 2 = (t.num : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  unfold arcV1Rat RatPair.toReal arcV1
  push_cast
  rw [hsq]
  field_simp [hd, hden]

lemma arcV2Rat_toReal (R : ℤ) (t : RatPair) :
    (arcV2Rat R t).toReal = arcV2 (R : ℝ) t.toReal := by
  have hd : (t.den : ℝ) ≠ 0 := t.den_pos_real.ne'
  have hden : (1 : ℝ) + t.toReal ^ 2 ≠ 0 := by positivity
  have hsq : ((t.num.natAbs : ℕ) : ℝ) ^ 2 = (t.num : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  unfold arcV2Rat RatPair.toReal arcV2
  push_cast
  rw [hsq]
  field_simp [hd, hden]

lemma rotStep_one_eq (r : ℕ) : rotStep r 1 = 256 * r := by
  simp [rotStep]

private lemma mul_rotStep_one (g r : ℕ) : g * rotStep r 1 = g * (256 * r) := by
  rw [rotStep_one_eq]

/-- Exact computable rational cumulative vector `rotPRat r g j coord` for `γ = 1` (`r ≥ g ≥ 1`),
    matching `InfoGain.Core.rotP r g 1` identically via `rotStep r 1 = 256 * r`. -/
def rotPRat (r g : ℕ) (j : Fin (g * (256 * r) + 1)) (coord : Fin (g + 1)) : RatPair :=
  if j.val = 0 then
    if coord.val = 0 then RatPair.ofNat (4 * r) else RatPair.ofNat 0
  else
    let s := 256 * r
    let q := (j.val - 1) / s
    let step := (j.val - 1) % s + 1
    let R : ℤ := (4 * r : ℤ) - 2 * (q : ℤ)
    let t : RatPair :=
      if h : 0 < R * (s : ℤ) then
        ⟨(R - 2) * (step : ℤ), (R * (s : ℤ)).toNat, by omega⟩
      else
        RatPair.ofNat 0
    if coord.val < q then RatPair.ofNat 2
    else if coord.val = q then (RatPair.ofNat 1).add (arcV1Rat R t)
    else if coord.val = q + 1 then (RatPair.ofInt (-1)).add (arcV2Rat R t)
    else RatPair.ofNat 0

lemma rotPRat_toReal {r g : ℕ} (hg : 1 ≤ g) (hgr : g ≤ r)
    (j : Fin (g * rotStep r 1 + 1)) (coord : Fin (g + 1)) :
    (rotPRat r g ⟨j.val, by have := j.isLt; have := mul_rotStep_one g r; omega⟩ coord).toReal =
      rotP r g 1 j coord := by
  have hs : rotStep r 1 = 256 * r := rotStep_one_eq r
  have hjv : j.val < g * (256 * r) + 1 := by have := j.isLt; have := mul_rotStep_one g r; omega
  unfold rotPRat rotP
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte]
    split_ifs <;> simp [RatPair.toReal_ofNat]
  · simp only [hj0, ↓reduceIte]
    have hs_pos : 0 < 256 * r := by omega
    have hj_lt : j.val - 1 < g * (256 * r) := by omega
    set q : ℕ := (j.val - 1) / (256 * r)
    set st : ℕ := (j.val - 1) % (256 * r) + 1
    have hq_lt : q < g := Nat.div_lt_of_lt_mul (by nlinarith)
    have hq_eq : (j.val - 1) / rotStep r 1 = q := congrArg (fun x => (j.val - 1) / x) hs
    have hstep_eq : (j.val - 1) % rotStep r 1 + 1 = st := congrArg (fun x => (j.val - 1) % x + 1) hs
    have hR_ge4 : 4 ≤ (4 * r : ℤ) - 2 * (q : ℤ) := by omega
    have hRs_pos : 0 < ((4 * r : ℤ) - 2 * (q : ℤ)) * ((256 * r : ℕ) : ℤ) :=
      mul_pos (by omega) (by exact_mod_cast hs_pos)
    have hR_eq : (((4 * r : ℤ) - 2 * (q : ℤ) : ℤ) : ℝ) = rotRadius r q := by
      unfold rotRadius; push_cast; ring
    have hsR : (rotStep r 1 : ℝ) = ((256 * r : ℕ) : ℝ) := by exact_mod_cast hs
    have ht_eq : ∀ (hpos : 0 < ((4 * r : ℤ) - 2 * (q : ℤ)) * ((256 * r : ℕ) : ℤ)),
        (RatPair.mk ((((4 * r : ℤ) - 2 * (q : ℤ)) - 2) * (st : ℤ))
          ((((4 * r : ℤ) - 2 * (q : ℤ)) * ((256 * r : ℕ) : ℤ)).toNat)
          (by omega)).toReal =
        ((rotRadius r q - 2) / rotRadius r q) * ((st : ℝ) / (rotStep r 1 : ℝ)) := fun _ => by
      unfold RatPair.toReal
      have hto : (((((4 * r : ℤ) - 2 * (q : ℤ)) * ((256 * r : ℕ) : ℤ)).toNat : ℕ) : ℤ) =
          ((4 * r : ℤ) - 2 * (q : ℤ)) * ((256 * r : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (le_of_lt hRs_pos)
      have hden_eq : ((((4 * r : ℤ) - 2 * (q : ℤ)) * ((256 * r : ℕ) : ℤ)).toNat : ℝ) =
          rotRadius r q * (rotStep r 1 : ℝ) := by
        have htoR : (((((4 * r : ℤ) - 2 * (q : ℤ)) * ((256 * r : ℕ) : ℤ)).toNat : ℕ) : ℝ) =
            ((((4 * r : ℤ) - 2 * (q : ℤ)) : ℤ) : ℝ) * ((256 * r : ℕ) : ℝ) := by
          exact_mod_cast hto
        rw [htoR, hR_eq, ← hsR]
      rw [hden_eq]
      have hnum : ((((4 * r : ℤ) - 2 * (q : ℤ) - 2) * (st : ℤ) : ℤ) : ℝ) =
          (rotRadius r q - 2) * (st : ℝ) := by
        rw [Int.cast_mul, Int.cast_sub, hR_eq, Int.cast_ofNat, Int.cast_natCast]
      change ((((4 * r : ℤ) - 2 * (q : ℤ) - 2) * (st : ℤ) : ℤ) : ℝ) / (rotRadius r q * (rotStep r 1 : ℝ)) = _
      rw [hnum]; ring
    rw [hq_eq, hstep_eq]
    have hq_def : (j.val - 1) / (256 * r) = q := rfl
    simp only [hq_def]
    rw [dite_eq_left hRs_pos]
    split_ifs with hc1 hc2 hc3
    · simp [RatPair.toReal_ofNat]
    · rw [RatPair.toReal_add, RatPair.toReal_ofNat, arcV1Rat_toReal]
      simp only [Nat.cast_one]
      rw [hR_eq, ht_eq hRs_pos]
    · rw [RatPair.toReal_add, RatPair.toReal_ofInt, arcV2Rat_toReal]
      simp only [Int.cast_neg, Int.cast_one]
      rw [hR_eq, ht_eq hRs_pos]
    · simp [RatPair.toReal_ofNat]

/-- Exact computable rational step vector `rotpRat r g j coord = rotPRat j - rotPRat (j - 1)`. -/
def rotpRat (r g : ℕ) (j : Fin (g * (256 * r) + 1)) (coord : Fin (g + 1)) : RatPair :=
  if hj : j.val = 0 then rotPRat r g j coord
  else (rotPRat r g j coord).sub (rotPRat r g ⟨j.val - 1, by omega⟩ coord)

lemma rotpRat_toReal {r g : ℕ} (hg : 1 ≤ g) (hgr : g ≤ r)
    (j : Fin (g * rotStep r 1 + 1)) (coord : Fin (g + 1)) :
    (rotpRat r g ⟨j.val, by have := j.isLt; have := mul_rotStep_one g r; omega⟩ coord).toReal =
      rotp r g 1 j coord := by
  unfold rotpRat rotp
  split_ifs with hj
  · exact rotPRat_toReal hg hgr j coord
  · rw [RatPair.toReal_sub, rotPRat_toReal hg hgr j coord,
      rotPRat_toReal hg hgr ⟨j.val - 1, by omega⟩ coord]

/-- Exact computable rational Gram entry `pathGramRat r g j k = ∑_q p_j(q) p_k(q)`. -/
def pathGramRat (r g : ℕ) (j k : Fin (g * (256 * r) + 1)) : RatPair :=
  RatPair.sumFin fun q : Fin (g + 1) => (rotpRat r g j q).mul (rotpRat r g k q)

lemma pathGramRat_toReal {r g : ℕ} (hg : 1 ≤ g) (hgr : g ≤ r)
    (j k : Fin (g * rotStep r 1 + 1)) :
    (pathGramRat r g
      ⟨j.val, by have := j.isLt; have := mul_rotStep_one g r; omega⟩
      ⟨k.val, by have := k.isLt; have := mul_rotStep_one g r; omega⟩).toReal =
      pathGram (rotp r g 1) j k := by
  unfold pathGramRat pathGram vecDot
  rw [RatPair.toReal_sumFin]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [RatPair.toReal_mul, rotpRat_toReal hg hgr j q, rotpRat_toReal hg hgr k q]

/-- Exact computable rational step weight `pathWeightRat r g j = - ∑_q p_j(q) P_{j-1}(q)` (`j > 0`). -/
def pathWeightRat (r g : ℕ) (j : Fin (g * (256 * r) + 1)) : RatPair :=
  if hj : j.val = 0 then RatPair.ofNat 0
  else (RatPair.sumFin fun q : Fin (g + 1) =>
      (rotpRat r g j q).mul (rotPRat r g ⟨j.val - 1, by omega⟩ q)).neg

lemma pathWeightRat_toReal {r g : ℕ} (hg : 1 ≤ g) (hgr : g ≤ r)
    (j : Fin (g * rotStep r 1 + 1)) :
    (pathWeightRat r g ⟨j.val, by have := j.isLt; have := mul_rotStep_one g r; omega⟩).toReal =
      pathWeight (rotp r g 1) j := by
  unfold pathWeightRat pathWeight
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceDIte, RatPair.toReal_ofNat]
    have hempty : Finset.univ.filter (fun k : Fin (g * rotStep r 1 + 1) => k < j) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hlt; have : k.val < j.val := hlt; omega
    simp [hempty]
  · simp only [hj, ↓reduceDIte, RatPair.toReal_neg, RatPair.toReal_sumFin]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [RatPair.toReal_mul, rotpRat_toReal hg hgr j q,
      rotPRat_toReal hg hgr ⟨j.val - 1, by omega⟩ q]
    congr 1
    have hcum := congrFun (rotP_eq_cumWeight r g 1 ⟨j.val - 1, by omega⟩) q
    rw [← hcum]
    unfold cumWeight
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def]
    omega

/-- Exact computable rational prediction coefficient `pathCoeffRat r g j k = -K_{jk} / w_j`. -/
def pathCoeffRat (r g : ℕ) (j k : Fin (g * (256 * r) + 1)) : RatPair :=
  (pathGramRat r g j k).neg.divSafe (pathWeightRat r g j)

lemma pathCoeffRat_toReal {r g : ℕ} (hg : 1 ≤ g) (hgr : g ≤ r)
    (j k : Fin (g * rotStep r 1 + 1)) (hj : 0 < j.val) :
    (pathCoeffRat r g
      ⟨j.val, by have := j.isLt; have := mul_rotStep_one g r; omega⟩
      ⟨k.val, by have := k.isLt; have := mul_rotStep_one g r; omega⟩).toReal =
      pathCoeff (rotp r g 1) j k := by
  have hw_pos : 0 < pathWeight (rotp r g 1) j := by
    have hsch := (circular_rotation_schedule r g 1 hg hgr zero_lt_one le_rfl).2.1 j hj
    linarith [hsch.2.2.2.2.1]
  have hwnum : (pathWeightRat r g ⟨j.val, by have := j.isLt; have := mul_rotStep_one g r; omega⟩).num ≠ 0 := by
    intro h0
    have hr := pathWeightRat_toReal hg hgr j
    rw [RatPair.toReal, h0, Int.cast_zero, zero_div] at hr
    linarith
  unfold pathCoeffRat pathCoeff
  rw [RatPair.toReal_divSafe _ _ hwnum, RatPair.toReal_neg,
    pathGramRat_toReal hg hgr j k, pathWeightRat_toReal hg hgr j]

/-- Telescoping computable exact rational cumulative probability `rotP r 1 1 k 1 / (4 r - 2)`
    for the Main-1 / E.4-training mixture distribution `wPi` on `Fin (256 * r)`. -/
def wPiCumRat (r : ℕ) (hr : 1 ≤ r) (k : Fin (256 * r + 1)) : RatPair :=
  (rotPRat r 1 ⟨k.val, by have := k.isLt; omega⟩ ⟨1, by omega⟩).mul
    ⟨1, 4 * r - 2, by omega⟩

/-- Computable `p`-bit cumulative table generator for `wPi` (`wTr`) on `Fin (256 * r)` (NO sum!). -/
def wPiCumTableNat (r : ℕ) (hr : 1 ≤ r) (p : ℕ) : Fin (256 * r + 1) → ℕ :=
  ratCumTableFromPrefix (wPiCumRat r hr) p

lemma wPiCumRat_spec {r : ℕ} (hr : 1 ≤ r) :
    let s := 256 * r
    have hs_eq : rotStep r 1 = s := rotStep_one_eq r
    let hpi := piWeight_nonneg_and_sum (r := r) (g := 1) (γ := 1) le_rfl hr zero_lt_one le_rfl
    let wPi : ProbDistribution (Fin s) :=
      ProbDistribution.mk'
        (fun j : Fin s =>
          rotp r 1 1 ⟨j.val + 1, by have := j.isLt; omega⟩ ⟨1, by omega⟩ /
          rotP r 1 1 ⟨1 * rotStep r 1, Nat.lt_succ_self _⟩ ⟨1, by omega⟩)
        (fun j => hpi.2.1 ⟨j.val, by have := j.isLt; omega⟩)
        (by
          refine (Finset.sum_bij (fun j _ => (⟨j.val, by have := j.isLt; omega⟩ : Fin (1 * rotStep r 1)))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, by have := j.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)).trans hpi.2.2)
    (∀ k : Fin (s + 1), 0 ≤ (wPiCumRat r hr k).num) ∧
    (∀ k : Fin (s + 1), (wPiCumRat r hr k).toReal = cumProb wPi k) := by
  intro s hs_eq hpi wPi
  have hL_eq : rotP r 1 1 ⟨1 * rotStep r 1, Nat.lt_succ_self _⟩ ⟨1, by omega⟩ = ((4 * r - 2 : ℕ) : ℝ) := by
    have hsch := (circular_rotation_schedule r 1 1 le_rfl hr zero_lt_one le_rfl).2.2.1
    have hnat : ((4 * r - 2 : ℕ) : ℝ) = (4 * r : ℝ) - 2 * ((1 : ℕ) : ℝ) := by
      have : 2 ≤ 4 * r := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    rw [hnat]; exact hsch
  have heq : ∀ k : Fin (s + 1), (wPiCumRat r hr k).toReal = cumProb wPi k := by
    intro k
    unfold wPiCumRat
    rw [RatPair.toReal_mul, rotPRat_toReal le_rfl hr ⟨k.val, by have := k.isLt; omega⟩ ⟨1, by omega⟩]
    have h1 : (⟨1, 4 * r - 2, by omega⟩ : RatPair).toReal = 1 / ((4 * r - 2 : ℕ) : ℝ) := by
      simp [RatPair.toReal]
    rw [h1, mul_one_div]
    unfold cumProb
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hpt : ∀ i : Fin s, (wPi i : ℝ) =
        rotp r 1 1 ⟨i.val + 1, by have := i.isLt; omega⟩ ⟨1, by omega⟩ / ((4 * r - 2 : ℕ) : ℝ) := fun i => by
      change rotp r 1 1 ⟨i.val + 1, _⟩ ⟨1, _⟩ / rotP r 1 1 ⟨1 * rotStep r 1, _⟩ ⟨1, _⟩ = _
      rw [hL_eq]
    simp_rw [hpt]
    rw [← Finset.sum_div]
    congr 1
    have hcum := congrFun (rotP_eq_cumWeight r 1 1 ⟨k.val, by have := k.isLt; omega⟩) ⟨1, by omega⟩
    rw [← hcum]
    unfold cumWeight
    have h0 : rotp r 1 1 ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by simp [rotp, rotP]
    have hsplit : ∑ j ∈ Finset.univ.filter (fun j : Fin (1 * rotStep r 1 + 1) => j ≤ ⟨k.val, by have := k.isLt; omega⟩),
          rotp r 1 1 j ⟨1, by omega⟩ =
        rotp r 1 1 ⟨0, by omega⟩ ⟨1, by omega⟩ +
        ∑ j ∈ (Finset.univ.filter (fun j : Fin (1 * rotStep r 1 + 1) => j ≤ ⟨k.val, by have := k.isLt; omega⟩)).erase ⟨0, by omega⟩,
          rotp r 1 1 j ⟨1, by omega⟩ :=
      (Finset.add_sum_erase
        (Finset.univ.filter (fun j : Fin (1 * rotStep r 1 + 1) => j ≤ ⟨k.val, by have := k.isLt; omega⟩))
        (fun j => rotp r 1 1 j ⟨1, by omega⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨0, by omega⟩ : Fin (1 * rotStep r 1 + 1)),
          Fin.mk_le_mk.mpr (Nat.zero_le _)⟩)).symm
    rw [hsplit, h0, zero_add]
    refine Finset.sum_bij (fun j hj => (⟨j.val - 1, by
      have hlt : j.val ≤ k.val := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
      have hne : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
      have hpos : 0 < j.val := Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz)
      have hk : k.val ≤ s := Nat.lt_succ_iff.mp k.isLt
      omega⟩ : Fin s))
      (fun j hj => by
        have hlt : j.val ≤ k.val := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
        have hne : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
        have hpos : 0 < j.val := Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
      (fun a ha b hb hab => by
        have ha0 : a ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp ha).1
        have hb0 : b ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hb).1
        have hap : 0 < a.val := Nat.pos_of_ne_zero fun hz => ha0 (Fin.ext hz)
        have hbp : 0 < b.val := Nat.pos_of_ne_zero fun hz => hb0 (Fin.ext hz)
        have hv := congrArg Fin.val hab; dsimp only at hv
        exact Fin.ext (by omega))
      (fun i hi => by
        have hik : i.val < k.val := (Finset.mem_filter.mp hi).2
        refine ⟨⟨i.val + 1, by have := i.isLt; omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        exact Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.val + 1 ≤ k.val; omega⟩⟩)
      (fun j hj => by
        have hne : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
        have hpos : 0 < j.val := Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz)
        congr 1; exact Fin.ext (by dsimp only; omega))
  refine ⟨fun k => ?_, heq⟩
  have hcp_nn : 0 ≤ cumProb wPi k := by
    unfold cumProb; refine Finset.sum_nonneg fun i _ => ?_; split_ifs
    · exact prob_nonneg wPi i
    · exact le_rfl
  rw [← heq k, RatPair.toReal, div_nonneg_iff] at hcp_nn
  rcases hcp_nn with ⟨hn, _⟩ | ⟨_, hd⟩
  · exact_mod_cast hn
  · exfalso; linarith [(wPiCumRat r hr k).den_pos_real]

/-- Exact end-to-end `ramSampleCDF_RAM` law for `wPiCumTableNat` (Main-1 & E.4-training mixture!). -/
theorem ramSampleCDF_RAM_wPiCumTable_eq_roundCumProbDist {r : ℕ} (hr : 1 ≤ r) (p : ℕ) :
    let s := 256 * r
    have hs : 0 < s := by omega
    let hpi := piWeight_nonneg_and_sum (r := r) (g := 1) (γ := 1) le_rfl hr zero_lt_one le_rfl
    let wPi : ProbDistribution (Fin s) :=
      ProbDistribution.mk'
        (fun j : Fin s =>
          rotp r 1 1 ⟨j.val + 1, by have := j.isLt; have := rotStep_one_eq r; omega⟩ ⟨1, by omega⟩ /
          rotP r 1 1 ⟨1 * rotStep r 1, Nat.lt_succ_self _⟩ ⟨1, by omega⟩)
        (fun j => hpi.2.1 ⟨j.val, by have := j.isLt; have := rotStep_one_eq r; omega⟩)
        (by
          refine (Finset.sum_bij (fun j _ => (⟨j.val, by have := j.isLt; have := rotStep_one_eq r; omega⟩ : Fin (1 * rotStep r 1)))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, by have := j.isLt; have := rotStep_one_eq r; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)).trans hpi.2.2)
    probMap (fun u : BitWord p =>
        (ramSampleCDF_RAM s p hs (cumTableNatToWords (wPiCumTableNat r hr p) p) u).val)
      (ramUnifBitWordDist p) =
      roundCumProbDist wPi p := by
  intro s hs hpi wPi
  have hspec := wPiCumRat_spec hr
  exact ramSampleCDF_RAM_ratCumTable_eq_roundCumProbDist hs wPi (wPiCumRat r hr) p hspec.1 hspec.2

/-- Telescoping computable exact rational cumulative probability `rotP r 2 1 (s + k) 2 / (4 r - 4)`
    for the E.4 verification mixture distribution `wV` on `Fin (256 * r)` (`r ≥ 2`). -/
def wVCumRat (r : ℕ) (hr : 2 ≤ r) (k : Fin (256 * r + 1)) : RatPair :=
  (rotPRat r 2 ⟨256 * r + k.val, by have := k.isLt; omega⟩ ⟨2, by omega⟩).mul
    ⟨1, 4 * r - 4, by omega⟩

/-- Computable `p`-bit cumulative table generator for E.4 verification mixture `wV` (NO sum!). -/
def wVCumTableNat (r : ℕ) (hr : 2 ≤ r) (p : ℕ) : Fin (256 * r + 1) → ℕ :=
  ratCumTableFromPrefix (wVCumRat r hr) p

lemma wVCumRat_spec {r : ℕ} (hr : 2 ≤ r) :
    let s := 256 * r
    have hs_eq : rotStep r 1 = s := rotStep_one_eq r
    let hpi2 := piWeight_nonneg_and_sum (r := r) (g := 2) (γ := 1) (by omega) hr zero_lt_one le_rfl
    let wV : ProbDistribution (Fin s) :=
      ProbDistribution.mk'
        (fun j : Fin s =>
          rotp r 2 1 ⟨rotStep r 1 + j.val + 1, by have := j.isLt; omega⟩ ⟨2, by omega⟩ /
          rotP r 2 1 ⟨2 * rotStep r 1, Nat.lt_succ_self _⟩ ⟨2, by omega⟩)
        (fun j => hpi2.2.1 ⟨rotStep r 1 + j.val, by have := j.isLt; omega⟩)
        (by
          have hsum := hpi2.2.2
          have hzero : ∀ j' : Fin (2 * rotStep r 1), j'.val < rotStep r 1 →
              rotp r 2 1 j'.succ ⟨2, by omega⟩ / rotP r 2 1 ⟨2 * rotStep r 1, Nat.lt_succ_self _⟩ ⟨2, by omega⟩ = 0 := fun j' hj' => by
            have h0 := (rotp_prefix_one_two r 1 ⟨j'.val + 1, by omega⟩).2
            change rotp r 2 1 ⟨j'.val + 1, by omega⟩ ⟨2, by omega⟩ / _ = 0
            rw [h0, zero_div]
          refine Eq.trans ?_ hsum
          have hsplit : ∑ j' : Fin (2 * rotStep r 1),
                rotp r 2 1 j'.succ ⟨2, by omega⟩ / rotP r 2 1 ⟨2 * rotStep r 1, Nat.lt_succ_self _⟩ ⟨2, by omega⟩ =
              (∑ j' ∈ Finset.univ.filter (fun j' : Fin (2 * rotStep r 1) => j'.val < rotStep r 1), _) +
              (∑ j' ∈ Finset.univ.filter (fun j' : Fin (2 * rotStep r 1) => ¬ j'.val < rotStep r 1), _) :=
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
          rw [hsplit, Finset.sum_eq_zero (fun j' hj' => hzero j' (Finset.mem_filter.mp hj').2), zero_add]
          refine Finset.sum_bij (fun j _ => (⟨rotStep r 1 + j.val, by have := j.isLt; omega⟩ : Fin (2 * rotStep r 1)))
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
            (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun j' hj' => ⟨⟨j'.val - rotStep r 1, by have := (Finset.mem_filter.mp hj').2; omega⟩, Finset.mem_univ _,
              Fin.ext (by have := (Finset.mem_filter.mp hj').2; dsimp; omega)⟩)
            (fun j _ => rfl))
    (∀ k : Fin (s + 1), 0 ≤ (wVCumRat r hr k).num) ∧
    (∀ k : Fin (s + 1), (wVCumRat r hr k).toReal = cumProb wV k) := by
  intro s hs_eq hpi2 wV
  have hL_eq : rotP r 2 1 ⟨2 * rotStep r 1, Nat.lt_succ_self _⟩ ⟨2, by omega⟩ = ((4 * r - 4 : ℕ) : ℝ) := by
    have hsch := (circular_rotation_schedule r 2 1 (by omega) hr zero_lt_one le_rfl).2.2.1
    have hnat : ((4 * r - 4 : ℕ) : ℝ) = (4 * r : ℝ) - 2 * ((2 : ℕ) : ℝ) := by
      have : 4 ≤ 4 * r := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    rw [hnat]; exact hsch
  have heq : ∀ k : Fin (s + 1), (wVCumRat r hr k).toReal = cumProb wV k := by
    intro k
    unfold wVCumRat
    rw [RatPair.toReal_mul, rotPRat_toReal (by omega) hr ⟨256 * r + k.val, by have := k.isLt; omega⟩ ⟨2, by omega⟩]
    have h1 : (⟨1, 4 * r - 4, by omega⟩ : RatPair).toReal = 1 / ((4 * r - 4 : ℕ) : ℝ) := by
      simp [RatPair.toReal]
    rw [h1, mul_one_div]
    unfold cumProb
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hpt : ∀ i : Fin s, (wV i : ℝ) =
        rotp r 2 1 ⟨rotStep r 1 + i.val + 1, by have := i.isLt; omega⟩ ⟨2, by omega⟩ / ((4 * r - 4 : ℕ) : ℝ) := fun i => by
      change rotp r 2 1 ⟨rotStep r 1 + i.val + 1, _⟩ ⟨2, _⟩ / rotP r 2 1 ⟨2 * rotStep r 1, _⟩ ⟨2, _⟩ = _
      rw [hL_eq]
    simp_rw [hpt]
    rw [← Finset.sum_div]
    congr 1
    have hcum := congrFun (rotP_eq_cumWeight r 2 1 ⟨256 * r + k.val, by have := k.isLt; omega⟩) ⟨2, by omega⟩
    rw [← hcum]
    unfold cumWeight
    have hsplit : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * rotStep r 1 + 1) => j ≤ ⟨256 * r + k.val, by have := k.isLt; omega⟩),
          rotp r 2 1 j ⟨2, by omega⟩ =
        (∑ j ∈ (Finset.univ.filter (fun j : Fin (2 * rotStep r 1 + 1) => j ≤ ⟨256 * r + k.val, by have := k.isLt; omega⟩)).filter (fun j => j.val ≤ rotStep r 1),
          rotp r 2 1 j ⟨2, by omega⟩) +
        (∑ j ∈ (Finset.univ.filter (fun j : Fin (2 * rotStep r 1 + 1) => j ≤ ⟨256 * r + k.val, by have := k.isLt; omega⟩)).filter (fun j => ¬ j.val ≤ rotStep r 1),
          rotp r 2 1 j ⟨2, by omega⟩) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hpref0 : ∑ j ∈ (Finset.univ.filter (fun j : Fin (2 * rotStep r 1 + 1) => j ≤ ⟨256 * r + k.val, by have := k.isLt; omega⟩)).filter (fun j => j.val ≤ rotStep r 1),
          rotp r 2 1 j ⟨2, by omega⟩ = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjs : j.val ≤ rotStep r 1 := (Finset.mem_filter.mp hj).2
      have := (rotp_prefix_one_two r 1 ⟨j.val, by omega⟩).2
      exact this
    rw [hsplit, hpref0, zero_add]
    refine Finset.sum_bij (fun j hj => (⟨j.val - (rotStep r 1 + 1), by
      have h1 := Finset.mem_filter.mp hj
      have hle : j.val ≤ 256 * r + k.val := (Finset.mem_filter.mp h1.1).2
      have hgt : rotStep r 1 < j.val := not_le.mp h1.2
      have hk : k.val ≤ s := Nat.lt_succ_iff.mp k.isLt
      omega⟩ : Fin s))
      (fun j hj => by
        have h1 := Finset.mem_filter.mp hj
        have hle : j.val ≤ 256 * r + k.val := (Finset.mem_filter.mp h1.1).2
        have hgt : rotStep r 1 < j.val := not_le.mp h1.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
      (fun a ha b hb hab => by
        have hag : rotStep r 1 < a.val := not_le.mp (Finset.mem_filter.mp ha).2
        have hbg : rotStep r 1 < b.val := not_le.mp (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val hab; dsimp only at hv
        exact Fin.ext (by omega))
      (fun i hi => by
        have hik : i.val < k.val := (Finset.mem_filter.mp hi).2
        refine ⟨⟨rotStep r 1 + i.val + 1, by have := i.isLt; omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change rotStep r 1 + i.val + 1 ≤ 256 * r + k.val; omega⟩,
          by dsimp only; omega⟩)
      (fun j hj => by
        have hgt : rotStep r 1 < j.val := not_le.mp (Finset.mem_filter.mp hj).2
        congr 1; exact Fin.ext (by dsimp only; omega))
  refine ⟨fun k => ?_, heq⟩
  have hcp_nn : 0 ≤ cumProb wV k := by
    unfold cumProb; refine Finset.sum_nonneg fun i _ => ?_; split_ifs
    · exact prob_nonneg wV i
    · exact le_rfl
  rw [← heq k, RatPair.toReal, div_nonneg_iff] at hcp_nn
  rcases hcp_nn with ⟨hn, _⟩ | ⟨_, hd⟩
  · exact_mod_cast hn
  · exfalso; linarith [(wVCumRat r hr k).den_pos_real]

end ExactRotationRat

/-! ## Section 3: Exact Rational `ψ`-Coin Generator & Diagnostic `D6` -/

section ExactPsiCoinAndD6

/-- Computable falling factorial `P(k, j) = k * (k - 1) * ... * (k + 1 - j)` clearing all
    denominators of `psiRat k j` (`app_pauli_gates.tex:51–52`, `CountSketch.lean:74`). -/
def fallingFactNat (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => (k + 1 - (j + 1)) * fallingFactNat k j

/-- Exact integer numerator `N(k, j) = P(k, j) * psiRat k j` for `j < psiCutoff k`. -/
def psiNumNat (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 =>
      if j + 1 < psiCutoff k then
        (k + 1) * fallingFactNat k j + (j + 1) * psiNumNat k j
      else
        0

private lemma fallingFactNat_pos {k j : ℕ} (hj : j < psiCutoff k) : 0 < fallingFactNat k j := by
  induction j with
  | zero => simp [fallingFactNat]
  | succ j ih =>
      unfold fallingFactNat
      have hj_lt : j < psiCutoff k := by omega
      have h6 : 6 * (j + 1) ≤ k + 1 := by
        unfold psiCutoff at hj
        have h1 : j + 1 ≤ (k + 1) / 6 := by omega
        have h2 := Nat.mul_div_le (k + 1) 6
        omega
      exact Nat.mul_pos (by omega) (ih hj_lt)

/-- Exact rational `RatPair` for `psi k j` using exact integer numerator `psiNumNat k j` and
    denominator `fallingFactNat k j` (`0` for `j ≥ psiCutoff k`). -/
def psiRatPair (k j : ℕ) : RatPair :=
  if hj : j < psiCutoff k then
    ⟨(psiNumNat k j : ℤ), fallingFactNat k j, fallingFactNat_pos hj⟩
  else
    RatPair.ofNat 0

lemma psiRatPair_toReal (k j : ℕ) : (psiRatPair k j).toReal = psi k j := by
  unfold psi
  have hrat : ∀ j' : ℕ, (psiRatPair k j').toReal = (psiRat k j' : ℝ) := by
    intro j'
    induction j' with
    | zero =>
        have h0 : 0 < psiCutoff k := by unfold psiCutoff; omega
        simp [psiRatPair, h0, psiNumNat, fallingFactNat, RatPair.toReal, psiRat]
    | succ j' ih =>
        by_cases hj : j' + 1 < psiCutoff k
        · have hj_prev : j' < psiCutoff k := by omega
          have hpos_ff : 0 < fallingFactNat k j' := fallingFactNat_pos hj_prev
          have h6 : 6 * (j' + 1) ≤ k + 1 := by
            unfold psiCutoff at hj
            have h1 : j' + 1 ≤ (k + 1) / 6 := by omega
            have h2 := Nat.mul_div_le (k + 1) 6
            omega
          have hsub_pos : 0 < k + 1 - (j' + 1) := by omega
          have hih : ((psiNumNat k j' : ℕ) : ℝ) / ((fallingFactNat k j' : ℕ) : ℝ) = (psiRat k j' : ℝ) := by
            simpa [psiRatPair, hj_prev, RatPair.toReal] using ih
          have hffR : ((fallingFactNat k j' : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos_ff.ne'
          have hsubR : ((k + 1 - (j' + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsub_pos.ne'
          simp only [psiRatPair, hj, ↓reduceDIte, RatPair.toReal, psiNumNat, ↓reduceIte, fallingFactNat, psiRat]
          push_cast
          rw [← hih]
          field_simp [hffR, hsubR]
        · simp [psiRatPair, hj, RatPair.toReal_ofNat, psiRat]
  exact hrat j

/-- Exact rational `RatPair` for `psiCoinProbRat k J' = (1 + (2/3) ψ_k(J')) / 2`,
    with exact integer denominator `6 * fallingFactNat k J'` (`app_pauli_gates.tex:51–52`). -/
def psiCoinProbRatPair (k J' : ℕ) : RatPair :=
  if hJ : J' < psiCutoff k then
    ⟨(3 * fallingFactNat k J' + 2 * psiNumNat k J' : ℤ), 6 * fallingFactNat k J',
      Nat.mul_pos (by norm_num) (fallingFactNat_pos hJ)⟩
  else
    ⟨1, 2, by norm_num⟩

lemma psiCoinProbRatPair_num_nonneg (k J' : ℕ) : 0 ≤ (psiCoinProbRatPair k J').num := by
  unfold psiCoinProbRatPair
  split_ifs <;> positivity

lemma psiCoinProbRatPair_toReal (k J' : ℕ) :
    (psiCoinProbRatPair k J').toReal = (psiCoinProbRat k J' : ℝ) := by
  have hpsi := psiRatPair_toReal k J'
  unfold psiCoinProbRatPair psiCoinProbRat
  by_cases hJ : J' < psiCutoff k
  · rw [dite_eq_left hJ]
    have hff : ((fallingFactNat k J' : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fallingFactNat_pos hJ).ne'
    have hpsi' : ((psiNumNat k J' : ℕ) : ℝ) / ((fallingFactNat k J' : ℕ) : ℝ) = (psiRat k J' : ℝ) := by
      simpa [psiRatPair, hJ, RatPair.toReal, psi] using hpsi
    simp only [RatPair.toReal]
    push_cast
    rw [← hpsi']
    field_simp [hff]
    ring
  · rw [dite_eq_right hJ]
    have hpsi0 : (psiRat k J' : ℝ) = 0 := by
      have : (psiRatPair k J').toReal = 0 := by simp [psiRatPair, hJ, RatPair.toReal_ofNat]
      simpa [psi] using hpsi.symm.trans this
    simp only [RatPair.toReal]
    push_cast
    rw [hpsi0]
    ring

/-- Exact `p`-bit cumulative table generator for the `ψ`-coin `psiCoinDist k J'` on `Fin 2`:
    `F[0] = 0`, `F[1] = ⌊psiCoinProbRatPair k J' * 2^p⌋`, `F[2] = 2^p` (**closes Diagnostic `D6`**). -/
def psiCoinCumTableNat (k J' p : ℕ) : Fin 3 → ℕ :=
  ratCumTableFromPrefix
    (fun i : Fin 3 =>
      if i.val = 0 then RatPair.ofNat 0
      else if i.val = 1 then psiCoinProbRatPair k J'
      else RatPair.ofNat 1)
    p

lemma psiCoinCumTableNat_eq_roundCumProbTable (k J' p : ℕ) (i : Fin 3) :
    ((psiCoinCumTableNat k J' p i : ℕ) : ℝ) / (2 : ℝ) ^ p =
      roundCumProbTable (psiCoinDist k J') p i := by
  let cum : Fin 3 → RatPair := fun i =>
    if i.val = 0 then RatPair.ofNat 0
    else if i.val = 1 then psiCoinProbRatPair k J'
    else RatPair.ofNat 1
  have hnn : ∀ j : Fin 3, 0 ≤ (cum j).num := fun j => by
    fin_cases j
    · simp [cum, RatPair.ofNat]
    · exact psiCoinProbRatPair_num_nonneg k J'
    · simp [cum, RatPair.ofNat]
  have heq : ∀ j : Fin 3, (cum j).toReal = cumProb (psiCoinDist k J') j := fun j => by
    fin_cases j
    · simp [cum, RatPair.toReal_ofNat, cumProb]
    · simp only [cum, one_ne_zero, ↓reduceIte, psiCoinProbRatPair_toReal]
      unfold cumProb
      rw [Fin.sum_univ_two]
      change (psiCoinProbRat k J' : ℝ) =
        (if (0 : ℕ) < 1 then (psiCoinDist k J' 0 : ℝ) else 0) +
        (if (1 : ℕ) < 1 then (psiCoinDist k J' 1 : ℝ) else 0)
      simp only [Nat.zero_lt_one, ↓reduceIte, lt_self_iff_false, add_zero]
      rfl
    · simp only [cum, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, RatPair.toReal_ofNat,
        Nat.cast_one]
      exact (cumProb_last (psiCoinDist k J')).symm
  exact ratCumTableFromPrefix_eq_roundCumProbTable (psiCoinDist k J') cum p hnn heq i

/-- Exact `ramSampleCDF_RAM` law of our generated `psiCoinCumTableNat` equals
    `roundCumProbDist (psiCoinDist k J') p` identically (**closes Diagnostic `D6`**). -/
theorem ramSampleCDF_RAM_psiCoinCumTable_eq_roundCumProbDist (k J' p : ℕ) :
    probMap (fun u : BitWord p =>
        (ramSampleCDF_RAM 2 p (by norm_num) (cumTableNatToWords (psiCoinCumTableNat k J' p) p) u).val)
      (ramUnifBitWordDist p) =
      roundCumProbDist (psiCoinDist k J') p := by
  let cum : Fin 3 → RatPair := fun i =>
    if i.val = 0 then RatPair.ofNat 0
    else if i.val = 1 then psiCoinProbRatPair k J'
    else RatPair.ofNat 1
  have hnn : ∀ j : Fin 3, 0 ≤ (cum j).num := fun j => by
    fin_cases j
    · simp [cum, RatPair.ofNat]
    · exact psiCoinProbRatPair_num_nonneg k J'
    · simp [cum, RatPair.ofNat]
  have heq : ∀ j : Fin 3, (cum j).toReal = cumProb (psiCoinDist k J') j := fun j => by
    fin_cases j
    · simp [cum, RatPair.toReal_ofNat, cumProb]
    · simp only [cum, one_ne_zero, ↓reduceIte, psiCoinProbRatPair_toReal]
      unfold cumProb
      rw [Fin.sum_univ_two]
      change (psiCoinProbRat k J' : ℝ) =
        (if (0 : ℕ) < 1 then (psiCoinDist k J' 0 : ℝ) else 0) +
        (if (1 : ℕ) < 1 then (psiCoinDist k J' 1 : ℝ) else 0)
      simp only [Nat.zero_lt_one, ↓reduceIte, lt_self_iff_false, add_zero]
      rfl
    · simp only [cum, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, RatPair.toReal_ofNat,
        Nat.cast_one]
      exact (cumProb_last (psiCoinDist k J')).symm
  exact ramSampleCDF_RAM_ratCumTable_eq_roundCumProbDist (by norm_num) (psiCoinDist k J') cum p hnn heq

/-- **Diagnostic `D6` (the paper correspondence review):**
    For a qualifying bin and `J' = 0` (`ψ = 1`), our actual finite weight-to-table generator
    `psiCoinCumTableNat k 0 p` produces the exact table `[0, (5 * 2^p) / 6, 2^p]` whose sampled
    outcome-`0` probability under `ramSampleCDF_RAM` is `⌊5 * 2^p / 6⌋ / 2^p ≥ 3/4` for EVERY
    `p ≥ 2` (and explicitly for `p ∈ {2, 3, 17, 6296}`), strictly distinguishing it from the
    degenerate monotone table `[0, 0, 2^p]` (which satisfies generic monotonicity/endpoint
    assumptions yet yields probability `0 < 3/4`). -/
theorem diagnostic_D6_psi_coin_table_check (k p : ℕ) (hp : 2 ≤ p) :
    psi k 0 = 1 ∧
    psiCoinCumTableNat k 0 p 0 = 0 ∧
    psiCoinCumTableNat k 0 p 1 = (5 * 2 ^ p) / 6 ∧
    psiCoinCumTableNat k 0 p 2 = 2 ^ p ∧
    (3 / 4 : ℝ) ≤
      (probMap (fun u : BitWord p =>
          (ramSampleCDF_RAM 2 p (by norm_num) (cumTableNatToWords (psiCoinCumTableNat k 0 p) p) u).val)
        (ramUnifBitWordDist p) (0 : Fin 2) : ℝ) ∧
    (let badTable : Fin 3 → BitWord (p + 1) :=
        fun i => if i = Fin.last 2 then natToWord (p + 1) (2 ^ p) else zeroWord (p + 1);
      wordToNat (badTable 0) = 0 ∧
      wordToNat (badTable (Fin.last 2)) = 2 ^ p ∧
      (∀ i : Fin 2, wordToNat (badTable i.castSucc) ≤ wordToNat (badTable i.succ)) ∧
      (probMap (fun u : BitWord p => (ramSampleCDF_RAM 2 p (by norm_num) badTable u).val)
        (ramUnifBitWordDist p) (0 : Fin 2) : ℝ) = 0) := by
  have hcut : 0 < psiCutoff k := by unfold psiCutoff; omega
  have hpsi0 : psi k 0 = 1 := by simp [psi, psiRat]
  have ht0 : psiCoinCumTableNat k 0 p 0 = 0 := by
    simp [psiCoinCumTableNat, ratCumTableFromPrefix, RatPair.floorDyadic, RatPair.ofNat]
  have ht1 : psiCoinCumTableNat k 0 p 1 = (5 * 2 ^ p) / 6 := by
    have hne : (1 : Fin 3) ≠ Fin.last 2 := by decide
    simp only [psiCoinCumTableNat, ratCumTableFromPrefix, hne, ↓reduceIte, Fin.val_one, one_ne_zero,
      psiCoinProbRatPair, hcut, ↓reduceDIte, fallingFactNat, psiNumNat, RatPair.floorDyadic]
    norm_num
  have ht2 : psiCoinCumTableNat k 0 p 2 = 2 ^ p := by
    have hlast : (2 : Fin 3) = Fin.last 2 := by decide
    simp [psiCoinCumTableNat, ratCumTableFromPrefix, hlast]
  have hprob_ge : (3 / 4 : ℝ) ≤
      (probMap (fun u : BitWord p =>
          (ramSampleCDF_RAM 2 p (by norm_num) (cumTableNatToWords (psiCoinCumTableNat k 0 p) p) u).val)
        (ramUnifBitWordDist p) (0 : Fin 2) : ℝ) := by
    rw [ramSampleCDF_RAM_psiCoinCumTable_eq_roundCumProbDist k 0 p]
    have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    have h0eq := psiCoinCumTableNat_eq_roundCumProbTable k 0 p 0
    have h1eq := psiCoinCumTableNat_eq_roundCumProbTable k 0 p 1
    change (3 / 4 : ℝ) ≤ roundCumProbTable (psiCoinDist k 0) p 1 - roundCumProbTable (psiCoinDist k 0) p 0
    rw [← h0eq, ← h1eq, ht0, ht1, Nat.cast_zero, zero_div, sub_zero]
    have hnat : 3 * 2 ^ p ≤ ((5 * 2 ^ p) / 6) * 4 := by
      by_cases hp4 : 4 ≤ p
      · have hpow16 : 16 ≤ 2 ^ p :=
          (show 16 = 2 ^ 4 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hp4
        set P := 2 ^ p
        have hdiv := Nat.div_add_mod (5 * P) 6
        have hmod := Nat.mod_lt (5 * P) (by norm_num : 0 < 6)
        omega
      · have hcase : p = 2 ∨ p = 3 := by omega
        rcases hcase with rfl | rfl <;> norm_num
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) h2p]
    exact_mod_cast hnat
  have hbad : let badTable : Fin 3 → BitWord (p + 1) :=
      fun i => if i = Fin.last 2 then natToWord (p + 1) (2 ^ p) else zeroWord (p + 1);
      wordToNat (badTable 0) = 0 ∧
      wordToNat (badTable (Fin.last 2)) = 2 ^ p ∧
      (∀ i : Fin 2, wordToNat (badTable i.castSucc) ≤ wordToNat (badTable i.succ)) ∧
      (probMap (fun u : BitWord p => (ramSampleCDF_RAM 2 p (by norm_num) badTable u).val)
        (ramUnifBitWordDist p) (0 : Fin 2) : ℝ) = 0 := by
    intro badTable
    have h2lt : 2 ^ p < 2 ^ (p + 1) := by rw [pow_succ]; have : 0 < 2 ^ p := pow_pos (by norm_num) p; omega
    have hb0 : wordToNat (badTable 0) = 0 := by
      simp [badTable, wordToNat_zeroWord]
    have hb1 : wordToNat (badTable 1) = 0 := by
      simp [badTable, wordToNat_zeroWord]
    have hb2 : wordToNat (badTable (Fin.last 2)) = 2 ^ p := by
      simp [badTable, wordToNat_natToWord_of_lt h2lt]
    have hmono : ∀ i : Fin 2, wordToNat (badTable i.castSucc) ≤ wordToNat (badTable i.succ) := by
      intro i; fin_cases i
      · change wordToNat (badTable 0) ≤ wordToNat (badTable 1); rw [hb0, hb1]
      · change wordToNat (badTable 1) ≤ wordToNat (badTable (Fin.last 2)); rw [hb1, hb2]; exact Nat.zero_le _
    refine ⟨hb0, hb2, hmono, ?_⟩
    rw [ramSampleCDF_RAM_prob_eq (by norm_num) badTable hb0 hb2 hmono 0]
    change ((wordToNat (badTable 1) - wordToNat (badTable 0) : ℕ) : ℝ) / (2 : ℝ) ^ p = 0
    rw [hb1, hb0]; simp
  exact ⟨hpsi0, ht0, ht1, ht2, hprob_ge, hbad⟩

end ExactPsiCoinAndD6

/-! ## Section 4: Exact Integer/Rational Schedule, Readout, Feedback, & Diagnostics `D2`, `D3` -/

section ExactScheduleAndD2D3

/-- Pure-integer closed form for the exponent `e` of `pauliStartStrength H m₀ (2^(-aExp))`:
    compares squares via `Nat.clog 2 m₀` (`app_pauli_gates.tex:41`) with zero `Real.sqrt`! -/
def pauliStartStrengthExp (H m₀ aExp : ℕ) : ℕ :=
  max (16 + aExp + H) (16 + (Nat.clog 2 m₀ + 1) / 2)

lemma pauliStartStrength_eq_pow_neg_exp {H m₀ aExp : ℕ} (hm₀ : 1 ≤ m₀) :
    pauliStartStrength H m₀ ((2 : ℝ) ^ (-(aExp : ℤ))) =
      (2 : ℝ) ^ (-(pauliStartStrengthExp H m₀ aExp : ℤ)) := by
  have ha : (0 : ℝ) < (2 : ℝ) ^ (-(aExp : ℤ)) := by positivity
  have hm_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
  have hcond : (0 : ℝ) < (2 : ℝ) ^ (-(aExp : ℤ)) ∧ 1 ≤ m₀ := ⟨ha, hm₀⟩
  have hiff : ∀ e : ℕ,
      (2 : ℝ) ^ (-(e : ℤ)) ≤ pauliC1 * min ((2 : ℝ) ^ (-(aExp : ℤ)) * (2 : ℝ) ^ (-(H : ℤ)))
        (1 / Real.sqrt (m₀ : ℝ)) ↔
      pauliStartStrengthExp H m₀ aExp ≤ e := by
    intro e
    have hc1 : pauliC1 = (2 : ℝ) ^ (-16 : ℤ) := by unfold pauliC1; norm_num
    rw [hc1, mul_min_of_nonneg _ _ (by positivity), le_min_iff]
    have hleft : (2 : ℝ) ^ (-(e : ℤ)) ≤ (2 : ℝ) ^ (-16 : ℤ) * ((2 : ℝ) ^ (-(aExp : ℤ)) * (2 : ℝ) ^ (-(H : ℤ))) ↔
        16 + aExp + H ≤ e := by
      have hmul : (2 : ℝ) ^ (-16 : ℤ) * ((2 : ℝ) ^ (-(aExp : ℤ)) * (2 : ℝ) ^ (-(H : ℤ))) =
          (2 : ℝ) ^ (-((16 + aExp + H : ℕ) : ℤ)) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      rw [hmul]
      constructor
      · intro hle
        by_contra hlt; push Not at hlt
        have hgt : (2 : ℝ) ^ (-((16 + aExp + H : ℕ) : ℤ)) < (2 : ℝ) ^ (-(e : ℤ)) :=
          zpow_lt_zpow_right₀ (by norm_num) (by omega)
        linarith
      · intro hle; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hright : (2 : ℝ) ^ (-(e : ℤ)) ≤ (2 : ℝ) ^ (-16 : ℤ) * (1 / Real.sqrt (m₀ : ℝ)) ↔
        16 + (Nat.clog 2 m₀ + 1) / 2 ≤ e := by
      have h1 : (2 : ℝ) ^ (-(e : ℤ)) ≤ (2 : ℝ) ^ (-16 : ℤ) * (1 / Real.sqrt (m₀ : ℝ)) ↔
          (m₀ : ℝ) * ((2 : ℝ) ^ 32) ≤ ((2 : ℝ) ^ (2 * e)) := by
        have hsq_pos : 0 < Real.sqrt (m₀ : ℝ) := Real.sqrt_pos.mpr hm_pos
        have h216 : (2 : ℝ) ^ (-16 : ℤ) = 1 / (2 : ℝ) ^ 16 := by norm_num
        rw [h216, _root_.zpow_neg, zpow_natCast, one_div_mul_one_div, inv_eq_one_div,
          one_div_le_one_div (by positivity) (by positivity)]
        constructor
        · intro hle
          have hsq := pow_le_pow_left₀ (by positivity) hle 2
          rw [mul_pow, Real.sq_sqrt hm_pos.le, ← pow_mul, ← pow_mul] at hsq
          have h32 : (2 : ℝ) ^ (16 * 2) = (2 : ℝ) ^ 32 := by norm_num
          have h2e : (2 : ℝ) ^ (e * 2) = (2 : ℝ) ^ (2 * e) := by rw [mul_comm]
          rw [h32, h2e] at hsq; linarith
        · intro hle
          have hsq : ((2 : ℝ) ^ 16 * Real.sqrt (m₀ : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ e) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hm_pos.le, ← pow_mul, ← pow_mul]
            have h32 : (2 : ℝ) ^ (16 * 2) = (2 : ℝ) ^ 32 := by norm_num
            have h2e : (2 : ℝ) ^ (e * 2) = (2 : ℝ) ^ (2 * e) := by rw [mul_comm]
            rw [h32, h2e]; linarith
          nlinarith [sq_nonneg ((2 : ℝ) ^ e - (2 : ℝ) ^ 16 * Real.sqrt (m₀ : ℝ)),
            show (0 : ℝ) < (2 : ℝ) ^ e by positivity,
            show (0 : ℝ) < (2 : ℝ) ^ 16 * Real.sqrt (m₀ : ℝ) by positivity]
      rw [h1]
      have hnat : (m₀ : ℝ) * ((2 : ℝ) ^ 32) ≤ ((2 : ℝ) ^ (2 * e)) ↔ m₀ * 2 ^ 32 ≤ 2 ^ (2 * e) := by
        exact_mod_cast Iff.rfl
      rw [hnat]
      constructor
      · intro hle
        have he16 : 16 ≤ e := by
          by_contra hlt; push Not at hlt
          have hpow : 2 ^ (2 * e) < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
          have hm1 : 2 ^ 32 ≤ m₀ * 2 ^ 32 := Nat.le_mul_of_pos_left _ hm₀
          omega
        have hdiv : m₀ ≤ 2 ^ (2 * (e - 16)) := by
          have hsplit : 2 ^ (2 * e) = 2 ^ (2 * (e - 16)) * 2 ^ 32 := by
            rw [← pow_add]; congr 1; omega
          rw [hsplit] at hle
          exact Nat.le_of_mul_le_mul_right hle (by positivity)
        have hclog : Nat.clog 2 m₀ ≤ 2 * (e - 16) := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hdiv
        omega
      · intro hle
        have hclog : Nat.clog 2 m₀ ≤ 2 * (e - 16) := by omega
        have hdiv : m₀ ≤ 2 ^ (2 * (e - 16)) := (Nat.clog_le_iff_le_pow (by norm_num)).mp hclog
        have hsplit : 2 ^ (2 * e) = 2 ^ (2 * (e - 16)) * 2 ^ 32 := by
          rw [← pow_add]; congr 1; omega
        rw [hsplit]
        exact Nat.mul_le_mul_right (2 ^ 32) hdiv
    rw [hleft, hright]
    unfold pauliStartStrengthExp
    exact max_le_iff.symm
  unfold pauliStartStrength
  rw [dite_eq_left hcond]
  dsimp only
  congr 1; congr 1; congr 1
  refine le_antisymm (Nat.find_le ((hiff _).mpr le_rfl)) ?_
  exact (hiff _).mp (Nat.find_spec (p := fun e =>
    (2 : ℝ) ^ (-(e : ℤ)) ≤ pauliC1 * min ((2 : ℝ) ^ (-(aExp : ℤ)) * (2 : ℝ) ^ (-(H : ℤ))) (1 / Real.sqrt (m₀ : ℝ))) _)

/-- Pure-integer closed form for the base-4 exponent `e` of `pauliSlotCount m k (2^(-uExp))` (`k ≥ 1`),
    so `pauliSlotCount m k (2^(-uExp)) = 4 ^ e` and `Real.sqrt (L : ℝ) = (2 ^ e : ℕ)`! -/
def pauliSlotCountExp (m k uExp : ℕ) : ℕ :=
  if k = 0 then 0
  else (Nat.clog 2 ((m * 2 ^ 6195 + k - 1) / k) + 1) / 2 - uExp

lemma pauliSlotCount_eq_pow_four_exp {m k uExp : ℕ} (hk : 1 ≤ k) :
    pauliSlotCount m k ((2 : ℝ) ^ (-(uExp : ℤ))) = 4 ^ (pauliSlotCountExp m k uExp) := by
  have hk_ne : k ≠ 0 := by omega
  have hiff : ∀ e : ℕ,
      (m : ℝ) * ((2 : ℝ) ^ (-(uExp : ℤ))) ^ 2 / ((4 ^ e : ℕ) : ℝ) ≤ 32 * pauliZeta * (k : ℝ) ↔
      pauliSlotCountExp m k uExp ≤ e := by
    intro e
    have h4pos : (0 : ℝ) < ((4 ^ e : ℕ) : ℝ) := by positivity
    have h4u : ((2 : ℝ) ^ (-(uExp : ℤ))) ^ 2 = ((4 ^ uExp : ℕ) : ℝ)⁻¹ := by
      rw [← zpow_natCast ((2 : ℝ) ^ (-(uExp : ℤ))) 2, ← _root_.zpow_mul, neg_mul, _root_.zpow_neg]
      have h3 : ((uExp : ℤ) * ((2 : ℕ) : ℤ)) = ((2 * uExp : ℕ) : ℤ) := by push_cast; ring
      rw [h3, zpow_natCast]
      have h1 : (2 : ℝ) ^ (2 * uExp) = ((4 ^ uExp : ℕ) : ℝ) := by
        rw [pow_mul]; norm_num
      rw [h1]
    have hzeta : (32 : ℝ) * pauliZeta = ((2 ^ 6195 : ℕ) : ℝ)⁻¹ := by
      unfold pauliZeta
      have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℤ) := by norm_num
      rw [h32, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have h6195 : (5 : ℤ) + (-6200 : ℤ) = -((6195 : ℕ) : ℤ) := by omega
      rw [h6195, _root_.zpow_neg, zpow_natCast]
      norm_cast
    rw [div_le_iff₀ h4pos, h4u, hzeta]
    have h2_6195_pos : (0 : ℝ) < ((2 ^ 6195 : ℕ) : ℝ) := by positivity
    have h4u_pos : (0 : ℝ) < ((4 ^ uExp : ℕ) : ℝ) := by positivity
    have hnat_iff :
        (m : ℝ) * ((4 ^ uExp : ℕ) : ℝ)⁻¹ ≤ ((2 ^ 6195 : ℕ) : ℝ)⁻¹ * (k : ℝ) * ((4 ^ e : ℕ) : ℝ) ↔
        m * 2 ^ 6195 ≤ k * 4 ^ (e + uExp) := by
      have hR : (m : ℝ) * ((4 ^ uExp : ℕ) : ℝ)⁻¹ ≤ ((2 ^ 6195 : ℕ) : ℝ)⁻¹ * (k : ℝ) * ((4 ^ e : ℕ) : ℝ) ↔
          (m : ℝ) * ((2 ^ 6195 : ℕ) : ℝ) ≤ (k : ℝ) * ((4 ^ (e + uExp) : ℕ) : ℝ) := by
        have h4add : ((4 ^ (e + uExp) : ℕ) : ℝ) = ((4 ^ e : ℕ) : ℝ) * ((4 ^ uExp : ℕ) : ℝ) := by
          rw [pow_add]; push_cast; rfl
        rw [h4add]
        constructor
        · intro h
          have h1 := mul_le_mul_of_nonneg_right h (mul_pos h2_6195_pos h4u_pos).le
          have hl : (m : ℝ) * ((4 ^ uExp : ℕ) : ℝ)⁻¹ * (((2 ^ 6195 : ℕ) : ℝ) * ((4 ^ uExp : ℕ) : ℝ)) =
              (m : ℝ) * ((2 ^ 6195 : ℕ) : ℝ) := by field_simp [h4u_pos.ne']
          have hr : ((2 ^ 6195 : ℕ) : ℝ)⁻¹ * (k : ℝ) * ((4 ^ e : ℕ) : ℝ) * (((2 ^ 6195 : ℕ) : ℝ) * ((4 ^ uExp : ℕ) : ℝ)) =
              (k : ℝ) * (((4 ^ e : ℕ) : ℝ) * ((4 ^ uExp : ℕ) : ℝ)) := by field_simp [h2_6195_pos.ne']
          linarith
        · intro h
          have h1 := mul_le_mul_of_nonneg_right h (mul_pos (inv_pos.mpr h2_6195_pos) (inv_pos.mpr h4u_pos)).le
          have hl : (m : ℝ) * ((2 ^ 6195 : ℕ) : ℝ) * (((2 ^ 6195 : ℕ) : ℝ)⁻¹ * ((4 ^ uExp : ℕ) : ℝ)⁻¹) =
              (m : ℝ) * ((4 ^ uExp : ℕ) : ℝ)⁻¹ := by field_simp [h2_6195_pos.ne']
          have hr : (k : ℝ) * (((4 ^ e : ℕ) : ℝ) * ((4 ^ uExp : ℕ) : ℝ)) *
                (((2 ^ 6195 : ℕ) : ℝ)⁻¹ * ((4 ^ uExp : ℕ) : ℝ)⁻¹) =
              ((2 ^ 6195 : ℕ) : ℝ)⁻¹ * (k : ℝ) * ((4 ^ e : ℕ) : ℝ) := by field_simp [h4u_pos.ne', h2_6195_pos.ne']
          linarith
      rw [hR]
      exact_mod_cast Iff.rfl
    rw [hnat_iff]
    have hceil_iff : m * 2 ^ 6195 ≤ k * 4 ^ (e + uExp) ↔
        (m * 2 ^ 6195 + k - 1) / k ≤ 4 ^ (e + uExp) := by
      have hkpos : 0 < k := by omega
      constructor
      · intro h
        rw [Nat.div_le_iff_le_mul_add_pred hkpos]
        rw [mul_comm] at h; omega
      · intro h
        have h1 := (Nat.div_le_iff_le_mul_add_pred hkpos).mp h
        rw [mul_comm] at h1; omega
    have h4pow : 4 ^ (e + uExp) = 2 ^ (2 * (e + uExp)) := by
      rw [pow_mul]; norm_num
    rw [hceil_iff, h4pow, ← Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
    unfold pauliSlotCountExp
    rw [ite_eq_right hk_ne]
    omega
  unfold pauliSlotCount
  rw [dite_eq_left hk]
  dsimp only
  congr 1
  refine le_antisymm (Nat.find_le ((hiff _).mpr le_rfl)) ?_
  exact (hiff _).mp (Nat.find_spec (p := fun e =>
    (m : ℝ) * ((2 : ℝ) ^ (-(uExp : ℤ))) ^ 2 / ((4 ^ e : ℕ) : ℝ) ≤ 32 * pauliZeta * (k : ℝ)) _)

lemma pauliSlotCount_sqrt_exact {m k uExp : ℕ} (hk : 1 ≤ k) :
    Real.sqrt ((pauliSlotCount m k ((2 : ℝ) ^ (-(uExp : ℤ))) : ℕ) : ℝ) =
      ((2 ^ (pauliSlotCountExp m k uExp) : ℕ) : ℝ) := by
  rw [pauliSlotCount_eq_pow_four_exp hk]
  have hsq : ((4 ^ pauliSlotCountExp m k uExp : ℕ) : ℝ) =
      ((2 ^ pauliSlotCountExp m k uExp : ℕ) : ℝ) ^ 2 := by
    have : 4 ^ pauliSlotCountExp m k uExp = (2 ^ pauliSlotCountExp m k uExp) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    exact_mod_cast this
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Pure-integer position allocation `r_i = ⌈M₀ * wInt i / ∑ wInt⌉` using common denominator
    `2^(2 ν T)` (`app_pauli_gates.tex:43`) — ZERO real powers or real ceilings! -/
def pauliPosCountInt (M₀ ν T : ℕ) (voteCounts : Fin M₀ → ℕ) (i : Fin M₀) : ℕ :=
  let wInt : Fin M₀ → ℕ := fun j => 2 ^ (2 * ν * (T - voteCounts j))
  let WInt : ℕ := ∑ j : Fin M₀, wInt j
  if WInt = 0 then 0 else (M₀ * wInt i + WInt - 1) / WInt

lemma pauliPosCountInt_eq_pauliPositionCount {M₀ ν T : ℕ} (hM₀ : 1 ≤ M₀)
    (voteCounts : Fin M₀ → ℕ) (hvc : ∀ j : Fin M₀, voteCounts j ≤ T) (i : Fin M₀) :
    pauliPosCountInt M₀ ν T voteCounts i =
      pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (ν : ℤ)))) ^ (voteCounts j)) i := by
  let wInt : Fin M₀ → ℕ := fun j => 2 ^ (2 * ν * (T - voteCounts j))
  let WInt : ℕ := ∑ j : Fin M₀, wInt j
  have hWpos : 0 < WInt := by
    have h0 : 0 < wInt ⟨0, by omega⟩ := pow_pos (by norm_num) _
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ _))
  have hscale : ∀ j : Fin M₀,
      ((2 : ℝ) ^ (-(2 * (ν : ℤ)))) ^ (voteCounts j) =
        (wInt j : ℝ) * ((2 : ℝ) ^ (-(2 * ((ν * T : ℕ) : ℤ)))) := by
    intro j
    rw [← zpow_natCast, ← _root_.zpow_mul]
    have hwi : (wInt j : ℝ) = (2 : ℝ) ^ ((2 * ν * (T - voteCounts j) : ℕ) : ℤ) := by
      dsimp only [wInt]; rw [zpow_natCast]; norm_cast
    rw [hwi, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    have hle := hvc j
    have hsub : ((T - voteCounts j : ℕ) : ℤ) = (T : ℤ) - (voteCounts j : ℤ) := Int.ofNat_sub hle
    push_cast; rw [hsub]; ring
  have hratio :
      (M₀ : ℝ) * (((2 : ℝ) ^ (-(2 * (ν : ℤ)))) ^ (voteCounts i)) /
        (∑ j : Fin M₀, ((2 : ℝ) ^ (-(2 * (ν : ℤ)))) ^ (voteCounts j)) =
      ((M₀ * wInt i : ℕ) : ℝ) / (WInt : ℝ) := by
    simp_rw [hscale]
    rw [← Finset.sum_mul]
    have hfac : (2 : ℝ) ^ (-(2 * ((ν * T : ℕ) : ℤ))) ≠ 0 := by positivity
    have hWR : (WInt : ℝ) = ∑ j : Fin M₀, (wInt j : ℝ) := by dsimp only [WInt]; push_cast; rfl
    rw [← hWR, ← mul_assoc, mul_div_mul_right _ _ hfac]
    push_cast; rfl
  unfold pauliPosCountInt pauliPositionCount
  dsimp only
  change (if WInt = 0 then 0 else (M₀ * wInt i + WInt - 1) / WInt) = _
  rw [ite_eq_right hWpos.ne', hratio]
  symm
  have hnum_pos : 0 < M₀ * wInt i := Nat.mul_pos (by omega) (pow_pos (by norm_num) _)
  set q := (M₀ * wInt i + WInt - 1) / WInt
  have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hWpos).mpr (by omega)
  rw [Nat.ceil_eq_iff (by omega)]
  have hWR_pos : (0 : ℝ) < (WInt : ℝ) := Nat.cast_pos.mpr hWpos
  have hdiv : WInt * q + (M₀ * wInt i + WInt - 1) % WInt = M₀ * wInt i + WInt - 1 :=
    Nat.div_add_mod (M₀ * wInt i + WInt - 1) WInt
  have hmod : (M₀ * wInt i + WInt - 1) % WInt < WInt :=
    Nat.mod_lt (M₀ * wInt i + WInt - 1) hWpos
  have hsub : (q - 1) * WInt + WInt = WInt * q := by
    have hqeq : q = (q - 1) + 1 := by omega
    conv_rhs => rw [hqeq]
    ring
  have hcomm : q * WInt = WInt * q := Nat.mul_comm q WInt
  have hq_lo : (q - 1) * WInt < M₀ * wInt i := by omega
  have hq_hi : M₀ * wInt i ≤ q * WInt := by omega
  constructor
  · rw [lt_div_iff₀ hWR_pos]
    have h1 : (((q - 1) * WInt : ℕ) : ℝ) < ((M₀ * wInt i : ℕ) : ℝ) := by exact_mod_cast hq_lo
    rwa [Nat.cast_mul] at h1
  · rw [div_le_iff₀ hWR_pos]
    exact_mod_cast hq_hi

/-- Exact rational cell midpoint `cellMidpointRat M_cell c = (2 c + 1 - M_cell) / M_cell`. -/
def cellMidpointRat (M_cell : ℕ) (hM : 0 < M_cell) (c : Fin M_cell) : RatPair :=
  ⟨2 * (c.val : ℤ) + 1 - (M_cell : ℤ), M_cell, hM⟩

lemma cellMidpointRat_toReal (M_cell : ℕ) (hM : 0 < M_cell) (c : Fin M_cell) :
    (cellMidpointRat M_cell hM c).toReal = cellMidpoint M_cell c := by
  have hMR : (M_cell : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  unfold cellMidpointRat RatPair.toReal cellMidpoint
  push_cast
  field_simp [hMR]
  ring

/-- Exact common-denominator multiplier `p / z = (S_pilot * V_E) / (S_cmp * V_J)` for integer
    Bell tallies `S_pilot` (`p = S_pilot / (4 V_J)`) and `S_cmp` (`z = S_cmp / (4 V_E)`).
    Handles arbitrary odd denominators such as `4/3` (**Diagnostic `D3`**) with ZERO rounding loss! -/
def pilotRatioRat (S_pilot S_cmp : ℤ) (V_J V_E : ℕ) (hVJ : 0 < V_J) (hVE : 0 < V_E) : RatPair :=
  (⟨S_pilot, 4 * V_J, Nat.mul_pos (by norm_num) hVJ⟩ : RatPair).divSafe
    ⟨S_cmp, 4 * V_E, Nat.mul_pos (by norm_num) hVE⟩

lemma pilotRatioRat_toReal (S_pilot S_cmp : ℤ) (V_J V_E : ℕ) (hVJ : 0 < V_J) (hVE : 0 < V_E)
    (hScmp : S_cmp ≠ 0) :
    (pilotRatioRat S_pilot S_cmp V_J V_E hVJ hVE).toReal =
      ((S_pilot : ℝ) / ((4 * V_J : ℕ) : ℝ)) / ((S_cmp : ℝ) / ((4 * V_E : ℕ) : ℝ)) := by
  unfold pilotRatioRat
  exact RatPair.toReal_divSafe _ _ hScmp

/-- Exact rational Main-1 step reading `readoutStepRat` mirroring `CompiledRuntime.lean:979–985`
    for ANY `d_ki : RatPair` (e.g. `pilotRatioRat = 4/3` at `k' = 0` or `1` at `k' > 0`),
    power-of-two strength `u_k = 2^(-uExp)`, power-of-four slot count `N_i = 4^slotExp`
    (exact integer square root `2^slotExp`), shot count `B_k > 0`, and cell count `M_cell > 0`.
    All `B_k * N_i` terms share common denominator `M_cell`, yielding ONE exact rational of
    logarithmic bit length (**closes `D3` & `D2`**)! -/
def readoutStepRat (d_ki : RatPair) (uExp slotExp B_k M_cell : ℕ)
    (hB : 0 < B_k) (hM : 0 < M_cell)
    (shots : Fin B_k → Fin (4 ^ slotExp) → Bool × Fin M_cell) : RatPair :=
  let sumInt : ℤ :=
    ∑ l : Fin B_k, ∑ s : Fin (4 ^ slotExp),
      ((if (shots l s).1 then (M_cell : ℤ) else -(M_cell : ℤ)) +
        (2 * ((shots l s).2.val : ℤ) + 1 - (M_cell : ℤ)))
  let raw : RatPair :=
    ⟨sumInt * ((2 ^ uExp : ℕ) : ℤ), 2 * B_k * 2 ^ slotExp * M_cell,
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hB) (pow_pos (by norm_num) _)) hM⟩
  d_ki.mul raw

lemma readoutStepRat_toReal (d_ki : RatPair) (uExp slotExp B_k M_cell : ℕ)
    (hB : 0 < B_k) (hM : 0 < M_cell)
    (shots : Fin B_k → Fin (4 ^ slotExp) → Bool × Fin M_cell) :
    (readoutStepRat d_ki uExp slotExp B_k M_cell hB hM shots).toReal =
      (d_ki.toReal / (2 * (2 : ℝ) ^ (-(uExp : ℤ)) * (B_k : ℝ))) *
        ∑ l : Fin B_k, (1 / Real.sqrt ((4 ^ slotExp : ℕ) : ℝ)) *
          ∑ s : Fin (4 ^ slotExp),
            (signVal (shots l s).1 + cellMidpoint M_cell (shots l s).2) := by
  have hMR : (M_cell : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hBR : (B_k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have h2s : ((2 ^ slotExp : ℕ) : ℝ) ≠ 0 := by positivity
  have h2u : ((2 ^ uExp : ℕ) : ℝ) ≠ 0 := by positivity
  have hsqrt : Real.sqrt ((4 ^ slotExp : ℕ) : ℝ) = ((2 ^ slotExp : ℕ) : ℝ) := by
    have hsq : ((4 ^ slotExp : ℕ) : ℝ) = ((2 ^ slotExp : ℕ) : ℝ) ^ 2 := by
      have : 4 ^ slotExp = (2 ^ slotExp) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      exact_mod_cast this
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hterm : ∀ (b : Bool) (c : Fin M_cell),
      signVal b + cellMidpoint M_cell c =
        (((if b then (M_cell : ℤ) else -(M_cell : ℤ)) +
          (2 * (c.val : ℤ) + 1 - (M_cell : ℤ)) : ℤ) : ℝ) / (M_cell : ℝ) := by
    intro b c
    cases b <;> simp only [signVal, cellMidpoint, ↓reduceIte, Bool.false_eq_true] <;> push_cast <;>
      field_simp [hMR] <;> ring
  rw [hsqrt]
  simp_rw [hterm, ← Finset.sum_div, one_div_mul_eq_div, div_div, ← Finset.sum_div]
  unfold readoutStepRat
  rw [RatPair.toReal_mul]
  simp only [RatPair.toReal, Int.cast_mul, Int.cast_sum, Nat.cast_mul,
    _root_.zpow_neg, zpow_natCast]
  rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [hMR, hBR, h2s, h2u]

/-- Exact computable rational affine prediction `pathPredRat r g y_rat j = ∑_{k < j} pathCoeffRat r g j k * y_rat k`
    matching `InfoGain.Core.pathPred (rotp r g 1) y j` identically with ZERO rounding loss! -/
def pathPredRat (r g : ℕ) (y_rat : Fin (g * (256 * r) + 1) → RatPair)
    (j : Fin (g * (256 * r) + 1)) : RatPair :=
  RatPair.sumFin fun k : Fin j.val =>
    (pathCoeffRat r g j ⟨k.val, lt_trans k.isLt j.isLt⟩).mul
      (y_rat ⟨k.val, lt_trans k.isLt j.isLt⟩)

lemma pathPredRat_toReal {r g : ℕ} (hg : 1 ≤ g) (hgr : g ≤ r)
    (y_rat : Fin (g * (256 * r) + 1) → RatPair)
    (j : Fin (g * rotStep r 1 + 1)) (hj : 0 < j.val) :
    (pathPredRat r g y_rat ⟨j.val, by have := j.isLt; have := mul_rotStep_one g r; omega⟩).toReal =
      ∑ k ∈ Finset.univ.filter (· < j),
        pathCoeff (rotp r g 1) j k * (y_rat ⟨k.val, by have := k.isLt; have := mul_rotStep_one g r; omega⟩).toReal := by
  have hmul := mul_rotStep_one g r
  unfold pathPredRat
  rw [RatPair.toReal_sumFin]
  refine Finset.sum_bij (fun k _ => (⟨k.val, lt_trans k.isLt j.isLt⟩ : Fin (g * rotStep r 1 + 1)))
    (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
    (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
    (fun k hk => ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun k _ => ?_)
  rw [RatPair.toReal_mul, pathCoeffRat_toReal hg hgr j ⟨k.val, lt_trans k.isLt j.isLt⟩ hj]

/-- Exact rational Main-1 feedback field coefficient `16 * u^2 * cHat` for `u = 2^(-uExp)`. -/
def fieldCoeffRat (uExp : ℕ) (cHat : RatPair) : RatPair :=
  (RatPair.ofNat 16).mul ((RatPair.ofPow2Neg uExp).sq.mul cHat)

lemma fieldCoeffRat_toReal (uExp : ℕ) (cHat : RatPair) :
    (fieldCoeffRat uExp cHat).toReal = 16 * ((2 : ℝ) ^ (-(uExp : ℤ))) ^ 2 * cHat.toReal := by
  unfold fieldCoeffRat
  rw [RatPair.toReal_mul, RatPair.toReal_mul, RatPair.toReal_ofNat, RatPair.toReal_sq,
    RatPair.toReal_ofPow2Neg]
  ring

/-- Exact rational E.4 step reading `pairReadoutStepRat` mirroring `PairNoCapCore.lean` /
    `PairCompiledCore.lean` (`N_i = 1` probe per position!). -/
def pairReadoutStepRat (d_ki : RatPair) (uExp B_k M_cell : ℕ) (hB : 0 < B_k) (hM : 0 < M_cell)
    (shots : Fin B_k → Bool × Fin M_cell) : RatPair :=
  readoutStepRat d_ki uExp 0 B_k M_cell hB hM (fun l _ => shots l)

lemma pairReadoutStepRat_toReal (d_ki : RatPair) (uExp B_k M_cell : ℕ)
    (hB : 0 < B_k) (hM : 0 < M_cell) (shots : Fin B_k → Bool × Fin M_cell) :
    (pairReadoutStepRat d_ki uExp B_k M_cell hB hM shots).toReal =
      (d_ki.toReal / (2 * (2 : ℝ) ^ (-(uExp : ℤ)) * (B_k : ℝ))) *
        ∑ l : Fin B_k, (signVal (shots l).1 + cellMidpoint M_cell (shots l).2) := by
  unfold pairReadoutStepRat
  rw [readoutStepRat_toReal]
  simp

/-- Exact rational E.4 verification field constant `c0 = -(4 u^2 m + 16 u^2 ∑ cHat_i^2)`. -/
def pairVerifC0Rat {m : ℕ} (uExp : ℕ) (cHat : Fin m → RatPair) : RatPair :=
  let u2 := (RatPair.ofPow2Neg uExp).sq
  let s1 := (RatPair.ofNat (4 * m)).mul u2
  let s2 := (RatPair.ofNat 16).mul (u2.mul (RatPair.sumFin fun i => (cHat i).sq))
  (s1.add s2).neg

lemma pairVerifC0Rat_toReal {m : ℕ} (uExp : ℕ) (cHat : Fin m → RatPair) :
    (pairVerifC0Rat uExp cHat).toReal =
      -(4 * ((2 : ℝ) ^ (-(uExp : ℤ))) ^ 2 * (m : ℝ) +
        16 * ((2 : ℝ) ^ (-(uExp : ℤ))) ^ 2 * ∑ i : Fin m, (cHat i).toReal ^ 2) := by
  unfold pairVerifC0Rat
  simp only [RatPair.toReal_neg, RatPair.toReal_add, RatPair.toReal_mul, RatPair.toReal_ofNat,
    RatPair.toReal_sq, RatPair.toReal_ofPow2Neg, RatPair.toReal_sumFin, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Helper: on all-zero Bell outcomes, `bellPauliSign P (fun _ => (0, 0)) = (-1)^(Y-count of P)`. -/
lemma bellPauliSign_allZero {n : ℕ} (P : PauliString n) :
    bellPauliSign P (fun _ => (0, 0)) =
      if (Finset.univ.filter fun j : Fin n => P j = .Y).card % 2 = 0 then (1 : ℝ) else -1 := by
  unfold bellPauliSign
  have hterm : ∀ j : Fin n, bellPauli1Sign (P j) (0, 0) = if P j = .Y then (-1 : ℝ) else 1 := fun j => by
    cases h : P j <;> simp [bellPauli1Sign]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rcases Nat.even_or_odd' (Finset.univ.filter fun j : Fin n => P j = .Y).card with ⟨k, hk | hk⟩
  · rw [hk, Nat.mul_mod_right]; simp [pow_mul]
  · rw [hk, show (2 * k + 1) % 2 = 1 by omega]; simp [pow_succ, pow_mul]

/-- Exact count of words in `pauliList_R3` (`n = 4, M = 65`) with even Y-count: exactly `37`! -/
lemma pauliList_R3_evenY_card :
    (Finset.univ.filter fun i : Fin 65 =>
      (Finset.univ.filter fun j : Fin 4 => pauliList_R3 i j = .Y).card % 2 = 0).card = 37 := by
  decide

private lemma nat_clog_two_mul_pow (a b : ℕ) (ha1 : 32 < a) (ha2 : a ≤ 64) :
    Nat.clog 2 (a * 2 ^ b) = b + 6 := by
  have hp : 0 < 2 ^ b := pow_pos (by decide) b
  have h1 : 2 ^ (b + 5) = 32 * 2 ^ b := by rw [pow_add, mul_comm]; norm_num
  have h2 : 2 ^ (b + 6) = 64 * 2 ^ b := by rw [pow_add, mul_comm]; norm_num
  have hle : Nat.clog 2 (a * 2 ^ b) ≤ b + 6 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by rw [h2]; exact Nat.mul_le_mul_right _ ha2)
  have hgt : b + 5 < Nat.clog 2 (a * 2 ^ b) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by rw [h1]; exact Nat.mul_lt_mul_of_pos_right ha1 hp)
  omega

/-- **Diagnostic `D2` (the paper correspondence review):**
    On `pauliList_R3` (`n = 4, M = 65`), `ε = 1/2, δ = 1/4`, and all-zero Bell pilot outcomes:
    1. Exactly `m₀ = 37` words meet the pilot threshold `2 a^2 ≤ p_pilot l` (`a = 1/8`),
    2. Cold start has `H = 16, a = 1/8, k = 1, t₀ = 2^(-35)` (computed by `pauliStartStrengthExp`),
    3. The least power of 4 is `L₀ = pauliSlotCount 37 1 (2^(-35)) = 2^6132` (computed by
       `pauliSlotCountExp 37 1 35 = 3066`),
    4. At the first `k' = 0` step, each shot draws `S_fn 0 = 37 * L₀ = 37 * 2^6132` offset cells
       (strictly exceeding `2 * C_per_N = 2 * 45056`, confirming every shot MUST account for
       `m * L` offset cells rather than a single draw per outer loop step!), and
    5. `S_fn 0 = 37 * L₀ ≤ m_max * L_max` fits cleanly inside the polynomial `W_off` per-shot
       offset-cell loop budget! -/
private lemma two_pow_le_two_pow {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

theorem diagnostic_D2_offset_cells_check :
    let a : ℝ := (2 : ℝ) ^ (-(3 : ℤ))
    let m₀ : ℕ := (Finset.univ.filter fun i : Fin 65 =>
      2 * a ^ 2 ≤ bellPauliSign (pauliList_R3 i) (fun _ => (0, 0)) / 4).card
    let t₀ : ℝ := pauliStartStrength 16 m₀ a
    let L₀ : ℕ := pauliSlotCount m₀ 1 t₀
    let C_per_N : ℕ := 64 * 11 * 4 ^ 3
    m₀ = 37 ∧
    pauliStartStrengthExp 16 m₀ 3 = 35 ∧
    t₀ = (2 : ℝ) ^ (-(35 : ℤ)) ∧
    pauliSlotCountExp m₀ 1 35 = 3066 ∧
    L₀ = 2 ^ 6132 ∧
    C_per_N = 45056 ∧
    2 * C_per_N < m₀ * L₀ ∧
    m₀ * L₀ ≤ 130 * pauliSlotCount 130 1 (pauliC1 * a) := by
  intro a m₀ t₀ L₀ C_per_N
  have hm₀_eq : m₀ = 37 := by
    have hfilt : (Finset.univ.filter fun i : Fin 65 =>
        2 * a ^ 2 ≤ bellPauliSign (pauliList_R3 i) (fun _ => (0, 0)) / 4) =
      (Finset.univ.filter fun i : Fin 65 =>
        (Finset.univ.filter fun j : Fin 4 => pauliList_R3 i j = .Y).card % 2 = 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bellPauliSign_allZero, a]
      split_ifs with h
      · exact iff_of_true (by norm_num) h
      · exact iff_of_false (by norm_num) h
    dsimp only [m₀]
    rw [hfilt, pauliList_R3_evenY_card]
  have hexp_t0 : pauliStartStrengthExp 16 m₀ 3 = 35 := by
    rw [hm₀_eq]
    unfold pauliStartStrengthExp
    have hclog : Nat.clog 2 37 = 6 := by decide
    rw [hclog]; norm_num
  have ht0_eq : t₀ = (2 : ℝ) ^ (-(35 : ℤ)) := by
    dsimp only [t₀, a]
    have ha3 : (2 : ℝ) ^ (-(3 : ℤ)) = (2 : ℝ) ^ (-((3 : ℕ) : ℤ)) := rfl
    rw [ha3, pauliStartStrength_eq_pow_neg_exp (by omega : 1 ≤ m₀), hexp_t0]
    rfl
  have hexp_L0 : pauliSlotCountExp m₀ 1 35 = 3066 := by
    rw [hm₀_eq]
    unfold pauliSlotCountExp
    simp only [one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.div_one]
    have hclog : Nat.clog 2 (37 * 2 ^ 6195) = 6201 :=
      nat_clog_two_mul_pow 37 6195 (by decide) (by decide)
    rw [hclog]
  have hL0_eq : L₀ = 2 ^ 6132 := by
    dsimp only [L₀]
    rw [ht0_eq]
    have h35 : (2 : ℝ) ^ (-(35 : ℤ)) = (2 : ℝ) ^ (-((35 : ℕ) : ℤ)) := rfl
    rw [h35, pauliSlotCount_eq_pow_four_exp (by norm_num : 1 ≤ 1), hexp_L0]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hC : C_per_N = 45056 := by norm_num [C_per_N]
  have hgt : 2 * C_per_N < m₀ * L₀ := by
    rw [hC, hm₀_eq, hL0_eq]
    have h1 : 131072 ≤ 2 ^ 6132 :=
      le_trans (by decide : 131072 ≤ 2 ^ 17) (two_pow_le_two_pow (by decide : 17 ≤ 6132))
    set Q := 2 ^ 6132
    omega
  have hle_max : m₀ * L₀ ≤ 130 * pauliSlotCount 130 1 (pauliC1 * a) := by
    have ht0_le : t₀ ≤ pauliC1 * a := by
      rw [ht0_eq]; unfold pauliC1 a; norm_num
    have hL_le : L₀ ≤ pauliSlotCount 130 1 (pauliC1 * a) :=
      pauliSlotCount_mono (by norm_num : 1 ≤ 1) (by omega : m₀ ≤ 130) (by rw [ht0_eq]; positivity) ht0_le
    exact Nat.mul_le_mul (by omega : m₀ ≤ 130) hL_le
  exact ⟨hm₀_eq, hexp_t0, ht0_eq, hexp_L0, hL0_eq, hC, hgt, hle_max⟩

private lemma four_pow_eq_two_pow_sq (k : ℕ) : 4 ^ k = (2 ^ k) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma one_lt_two_pow_of_pos {k : ℕ} (hk : 1 ≤ k) : 1 < 2 ^ k :=
  lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (two_pow_le_two_pow hk)

/-- **Diagnostic `D3` (the paper correspondence review):**
    On the `D2` pilot (`p = 1/4` on `ZIII`, `a = 1/8`, `ν = 4`, `t₀ = 2^(-35)`, `L₀ = 2^6132`),
    when `1/8` of the `V_ν = 2^58` comparison Bell outcomes flip the relevant bit:
    1. `V_ν = 2^58` and `8 ∣ V_ν`,
    2. `z = 3/16` passes `p/2 ≤ |z|` with exact common-denominator ratio `pilotRatioRat = 4/3`,
    3. Grid cell count `M_cell = √L₀ / t₀ = 2^3101 ≤ 2^6296`,
    4. Incrementing ONE offset cell from `0` to `1` changes `readoutStepRat.toReal` by
       **EXACTLY `4 / (3 * N * L₀)`** (for EVERY shot count `N ≥ 1`), so `N * Δy = 4 / (3 * L₀)`
       is provably **NON-DYADIC** (no `num : ℤ, e : ℕ` satisfies `4 / (3 * 2^6132) = num / 2^e`),
       while our exact common-denominator `readoutStepRat` represents BOTH values identically! -/
theorem diagnostic_D3_odd_denominator_ratio_check (N : ℕ) (hN : 1 ≤ N) :
    let a : ℝ := (2 : ℝ) ^ (-(3 : ℤ))
    let V_ν : ℕ := pauliV a 4
    let S_pilot : ℤ := (V_ν : ℤ)
    let S_cmp : ℤ := (3 * (V_ν / 4) : ℤ)
    let p : ℝ := (S_pilot : ℝ) / ((4 * V_ν : ℕ) : ℝ)
    let z : ℝ := (S_cmp : ℝ) / ((4 * V_ν : ℕ) : ℝ)
    let d0_rat : RatPair := pilotRatioRat S_pilot S_cmp V_ν V_ν (by unfold V_ν pauliV; omega) (by unfold V_ν pauliV; omega)
    let M_cell : ℕ := 2 ^ 3101
    let shots₀ : Fin N → Fin (4 ^ 3066) → Bool × Fin M_cell :=
      fun _ _ => (true, ⟨0, pow_pos (by norm_num) 3101⟩)
    let shots₁ : Fin N → Fin (4 ^ 3066) → Bool × Fin M_cell :=
      fun l s => if l.val = 0 ∧ s.val = 0 then
        (true, ⟨1, one_lt_two_pow_of_pos (by decide : 1 ≤ 3101)⟩)
      else shots₀ l s
    let y₀ := readoutStepRat d0_rat 35 3066 N M_cell hN (pow_pos (by norm_num) 3101) shots₀
    let y₁ := readoutStepRat d0_rat 35 3066 N M_cell hN (pow_pos (by norm_num) 3101) shots₁
    V_ν = 2 ^ 58 ∧
    8 ∣ V_ν ∧
    p = 1 / 4 ∧
    z = 3 / 16 ∧
    p / 2 ≤ |z| ∧
    d0_rat.toReal = 4 / 3 ∧
    M_cell = 2 ^ 3066 * 2 ^ 35 ∧
    M_cell ≤ 2 ^ 6296 ∧
    y₁.toReal - y₀.toReal = 4 / (3 * (N : ℝ) * ((2 ^ 6132 : ℕ) : ℝ)) ∧
    (¬ ∃ (num : ℤ) (e : ℕ), (N : ℝ) * (y₁.toReal - y₀.toReal) = (num : ℝ) / ((2 ^ e : ℕ) : ℝ)) := by
  intro a V_ν S_pilot S_cmp p z d0_rat M_cell shots₀ shots₁ y₀ y₁
  have hV : V_ν = 2 ^ 58 := by
    dsimp only [V_ν]; unfold pauliV pauliC1 a
    have hval : (4096 : ℝ) * ((4 : ℕ) : ℝ) / (1 / 65536 * (2 : ℝ) ^ (-3 : ℤ) * (2 : ℝ) ^ (-3 : ℤ)) ^ 2 =
        ((2 ^ 58 : ℕ) : ℝ) := by norm_num
    rw [hval, Nat.ceil_natCast]
    exact max_eq_right (Nat.one_le_pow 58 2 (by norm_num))
  have h8 : 8 ∣ V_ν := by
    rw [hV]
    exact ⟨2 ^ 55, by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]⟩
  have hVpos : 0 < V_ν := by rw [hV]; positivity
  have hVR : (V_ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hVpos.ne'
  have hp : p = 1 / 4 := by
    dsimp only [p, S_pilot]; push_cast; field_simp [hVR]
  have hz : z = 3 / 16 := by
    dsimp only [z, S_cmp]
    have hdiv_int : ((V_ν : ℤ) / 4 : ℤ) = ((V_ν / 4 : ℕ) : ℤ) := rfl
    have hdiv : ((V_ν / 4 : ℕ) : ℝ) = (V_ν : ℝ) / 4 := by
      have hd : 4 * (V_ν / 4) = V_ν := Nat.mul_div_cancel' (dvd_trans (by norm_num : 4 ∣ 8) h8)
      have : (4 : ℝ) * ((V_ν / 4 : ℕ) : ℝ) = (V_ν : ℝ) := by exact_mod_cast hd
      linarith
    rw [Int.cast_mul, hdiv_int, Int.cast_natCast, Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, hdiv]
    field_simp [hVR]; ring
  have hpass : p / 2 ≤ |z| := by rw [hp, hz]; norm_num
  have hScmp_ne : S_cmp ≠ 0 := by
    dsimp only [S_cmp]; rw [hV]; norm_num
  have hd0 : d0_rat.toReal = 4 / 3 := by
    dsimp only [d0_rat]
    rw [pilotRatioRat_toReal _ _ _ _ hVpos hVpos hScmp_ne]
    change p / z = 4 / 3
    rw [hp, hz]; norm_num
  have hM_eq : M_cell = 2 ^ 3066 * 2 ^ 35 := by dsimp only [M_cell]; rw [← pow_add]
  have hM_le : M_cell ≤ 2 ^ 6296 := by
    dsimp only [M_cell]
    exact two_pow_le_two_pow (by decide : 3101 ≤ 6296)
  have hdiff : y₁.toReal - y₀.toReal = 4 / (3 * (N : ℝ) * ((2 ^ 6132 : ℕ) : ℝ)) := by
    dsimp only [y₀, y₁]
    rw [readoutStepRat_toReal, readoutStepRat_toReal, hd0]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have h0l : (⟨0, hN⟩ : Fin N) ∈ Finset.univ := Finset.mem_univ _
    have h0s : (⟨0, pow_pos (by norm_num) 3066⟩ : Fin (4 ^ 3066)) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
    · rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single (⟨0, pow_pos (by norm_num) 3066⟩ : Fin (4 ^ 3066))]
      · have hsh1 : shots₁ ⟨0, hN⟩ ⟨0, pow_pos (by norm_num) 3066⟩ =
            (true, ⟨1, one_lt_two_pow_of_pos (by decide : 1 ≤ 3101)⟩) := by
          dsimp only [shots₁]; rw [ite_eq_left ⟨rfl, rfl⟩]
        have hsh0 : shots₀ ⟨0, hN⟩ ⟨0, pow_pos (by norm_num) 3066⟩ = (true, ⟨0, pow_pos (by norm_num) 3101⟩) := rfl
        rw [hsh1, hsh0]
        simp only [signVal, cellMidpoint, ↓reduceIte]
        have hsqrt : Real.sqrt ((4 ^ 3066 : ℕ) : ℝ) = ((2 ^ 3066 : ℕ) : ℝ) := by
          have h4 : ((4 ^ 3066 : ℕ) : ℝ) = ((2 ^ 3066 : ℕ) : ℝ) ^ 2 := by
            rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
              show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 3066]
          rw [h4, Real.sqrt_sq (by positivity)]
        rw [hsqrt]
        have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2_35 : (2 : ℝ) ^ (-((35 : ℕ) : ℤ)) = 1 / ((2 ^ 35 : ℕ) : ℝ) := by
          rw [_root_.zpow_neg, zpow_natCast, one_div, Nat.cast_pow, Nat.cast_ofNat]
        have hM_cast : (M_cell : ℝ) = ((2 ^ 3066 : ℕ) : ℝ) * ((2 ^ 35 : ℕ) : ℝ) := by
          rw [hM_eq, Nat.cast_mul]
        have h6132 : ((2 ^ 6132 : ℕ) : ℝ) = ((2 ^ 3066 : ℕ) : ℝ) * ((2 ^ 3066 : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
        have h2a : ((2 ^ 3066 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2b : ((2 ^ 35 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [h2_35, hM_cast, h6132]
        field_simp [hNR, h2a, h2b]
        ring
      · intro s _ hs
        have hne : ¬ ((0 : ℕ) = 0 ∧ s.val = 0) := fun h => hs (Fin.ext h.2)
        have hEq : shots₁ ⟨0, hN⟩ s = shots₀ ⟨0, hN⟩ s := by
          dsimp only [shots₁]; exact ite_eq_right hne
        rw [hEq, sub_self]
      · intro h; exact False.elim (h h0s)
    · intro l _ hl
      have hne : ∀ s : Fin (4 ^ 3066), shots₁ l s = shots₀ l s := fun s => by
        have hl0 : ¬ (l.val = 0 ∧ s.val = 0) := fun h => hl (Fin.ext h.1)
        dsimp only [shots₁]; exact ite_eq_right hl0
      simp_rw [hne, sub_self]
    · intro h; exact False.elim (h h0l)
  have hnot_dyadic : ¬ ∃ (num : ℤ) (e : ℕ), (N : ℝ) * (y₁.toReal - y₀.toReal) = (num : ℝ) / ((2 ^ e : ℕ) : ℝ) := by
    rintro ⟨num, e, heq⟩
    rw [hdiff] at heq
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hLpos : ((2 ^ 6132 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2e : ((2 ^ e : ℕ) : ℝ) ≠ 0 := by positivity
    have hsimp : (N : ℝ) * (4 / (3 * (N : ℝ) * ((2 ^ 6132 : ℕ) : ℝ))) = 4 / (3 * ((2 ^ 6132 : ℕ) : ℝ)) := by
      field_simp [hNR, hLpos]
    rw [hsimp] at heq
    have hcross : (4 : ℝ) * ((2 ^ e : ℕ) : ℝ) = (num : ℝ) * (3 * ((2 ^ 6132 : ℕ) : ℝ)) := by
      have := (div_eq_div_iff (by positivity : 3 * ((2 ^ 6132 : ℕ) : ℝ) ≠ 0) h2e).mp heq
      linarith
    have hint : (4 : ℤ) * ((2 ^ e : ℕ) : ℤ) = num * (3 * ((2 ^ 6132 : ℕ) : ℤ)) := by
      apply Int.cast_injective (α := ℝ)
      simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hcross
    have h3dvd : (3 : ℤ) ∣ (4 : ℤ) * ((2 ^ e : ℕ) : ℤ) :=
      ⟨num * ((2 ^ 6132 : ℕ) : ℤ), by linarith⟩
    have h3nat : 3 ∣ 4 * 2 ^ e := by
      have h1 : ((3 : ℕ) : ℤ) ∣ ((4 * 2 ^ e : ℕ) : ℤ) := by push_cast; exact h3dvd
      exact Int.ofNat_dvd.mp h1
    have h3not : ¬ (3 ∣ 2 ^ (e + 2)) := by
      have hcop : Nat.Coprime 3 (2 ^ (e + 2)) := (by decide : Nat.Coprime 3 2).pow_right (e + 2)
      intro hd
      have := Nat.dvd_gcd (dvd_refl 3) hd
      rw [hcop.gcd_eq_one] at this
      omega
    apply h3not
    have hpow : 2 ^ (e + 2) = 4 * 2 ^ e := by rw [pow_add]; ring
    rw [hpow]; exact h3nat
  exact ⟨hV, h8, hp, hz, hpass, hd0, hM_eq, hM_le, hdiff, hnot_dyadic⟩

end ExactScheduleAndD2D3

/-! ## Section 5: Pure-Integer `2π`-Reduction, Fixed-Point Taylor `R_z(θ)` & Deterministic Pauli-Pulse Compiler (`BITS`) -/

section DeterministicRzAndPulse

/-- Canonical equivalence `QubitVec 1 ≃ Qubit`. -/
def q1Equiv : QubitVec 1 ≃ Qubit where
  toFun := fun x => x 0
  invFun := fun b _ => b
  left_inv := fun x => funext fun i => by fin_cases i; rfl
  right_inv := fun _ => rfl

/-- Elementary integral remainder bound for `arctan x` (`0 ≤ x ≤ 1/2`):
    `|arctan x - ∑_{k < N} (-1)^k x^(2k+1) / (2k+1)| ≤ x^(2N+1)`. -/
private lemma arctan_taylor_err {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (N : ℕ) :
    |Real.arctan x - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)| ≤
      x ^ (2 * N + 1) := by
  have hgeom : ∀ t : ℝ, (1 : ℝ) / (1 + t ^ 2) - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) =
      (-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2) := by
    intro t
    have hden : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    have hsum : (∑ k ∈ Finset.range N, (-(t ^ 2)) ^ k) * (1 - (-(t ^ 2))) = 1 - (-(t ^ 2)) ^ N :=
      geom_sum_mul_neg (-(t ^ 2)) N
    have hterm : ∀ k : ℕ, (-(t ^ 2)) ^ k = (-1 : ℝ) ^ k * t ^ (2 * k) := fun k => by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    simp_rw [hterm] at hsum
    have h1 : (1 : ℝ) - -(t ^ 2) = 1 + t ^ 2 := by ring
    rw [h1] at hsum
    rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden, hsum]
    ring
  have hcont_den : Continuous (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)
  have hint_atan : ∫ t in (0 : ℝ)..x, (1 : ℝ) / (1 + t ^ 2) = Real.arctan x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x)
      (f := Real.arctan) (f' := fun t => (1 : ℝ) / (1 + t ^ 2))
      (fun t _ => Real.hasDerivAt_arctan t)
      (hcont_den.intervalIntegrable _ _)
    simp only [Real.arctan_zero, sub_zero] at h
    exact h
  have hint_sum : ∫ t in (0 : ℝ)..x, ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) =
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
    rw [intervalIntegral.integral_finsetSum (fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast; ring
  have hsub_int : Real.arctan x - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) =
      ∫ t in (0 : ℝ)..x, (-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2) := by
    rw [← hint_atan, ← hint_sum, ← intervalIntegral.integral_sub
      (hcont_den.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact intervalIntegral.integral_congr fun t _ => hgeom t
  rw [hsub_int]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) x, ‖(-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2)‖ ≤ t ^ (2 * N) := by
    intro t ht
    have ht0 : 0 ≤ t := by
      rw [Set.uIoc_of_le hx0] at ht; exact le_of_lt ht.1
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg ht0 _), abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2)]
    exact div_le_self (pow_nonneg ht0 _) (by nlinarith [sq_nonneg t])
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hx0
    (Filter.Eventually.of_forall fun t ht => hbound t (by rwa [Set.uIoc_of_le hx0]))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [Real.norm_eq_abs, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero] at hle
  have h1 : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (2 * N)]
  have hdiv : x ^ (2 * N + 1) / (((2 * N : ℕ) : ℝ) + 1) ≤ x ^ (2 * N + 1) :=
    div_le_self (pow_nonneg hx0 _) h1
  have _ := hx1
  linarith

/-- Euler's exact identity `π = 4 * (arctan(1/2) + arctan(1/3))` proved directly from `Real.arctan_add`. -/
private lemma pi_eq_four_arctan_half_third :
    Real.pi = 4 * (Real.arctan (1 / 2) + Real.arctan (1 / 3)) := by
  have hmul : (1 / 2 : ℝ) * (1 / 3 : ℝ) < 1 := by norm_num
  have hadd := Real.arctan_add hmul
  have harg : ((1 / 2 : ℝ) + 1 / 3) / (1 - (1 / 2 : ℝ) * (1 / 3)) = 1 := by norm_num
  rw [harg, Real.arctan_one] at hadd
  linarith

/-- Pure-integer Euler approximation of `π` at fixed-point scale `2^(2 * b + 10)`
    using `N = b + 4` terms of `4 * (arctan(1/2) + arctan(1/3))` (ZERO `Real.pi` oracle!). -/
def piApproxFixed (b : ℕ) : ℤ :=
  let B := 2 * b + 10
  let N := b + 4
  ∑ k ∈ Finset.range N,
    let q2 : ℕ := (4 * 2 ^ B) / ((2 * k + 1) * 2 ^ (2 * k + 1))
    let q3 : ℕ := (4 * 2 ^ B) / ((2 * k + 1) * 3 ^ (2 * k + 1))
    (if k % 2 = 0 then (1 : ℤ) else -1) * ((q2 : ℤ) + (q3 : ℤ))

private lemma nat_add_four_le_pow_two (b : ℕ) : b + 4 ≤ 2 ^ (b + 2) := by
  induction b with
  | zero => norm_num
  | succ b ih =>
      have : 2 ^ (b + 1 + 2) = 2 * 2 ^ (b + 2) := by rw [show b + 1 + 2 = (b + 2) + 1 by omega, pow_succ]; ring
      omega

/-- Exact approximation guarantee for pure-integer `piApproxFixed b`:
    `|(piApproxFixed b) / 2^(2*b+10) - π| ≤ 2^(-(b + 4))`. -/
theorem piApproxFixed_err (b : ℕ) :
    |(piApproxFixed b : ℝ) / (2 : ℝ) ^ (2 * b + 10) - Real.pi| ≤
      (2 : ℝ) ^ (-((b + 4 : ℕ) : ℤ)) := by
  let B := 2 * b + 10
  let N := b + 4
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hdiv_err : ∀ (d : ℕ), 0 < d →
      |(((4 * 2 ^ B) / d : ℕ) : ℝ) / (2 : ℝ) ^ B - 4 / (d : ℝ)| ≤ 1 / (2 : ℝ) ^ B := by
    intro d hd
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hlo : ((4 * 2 ^ B) / d) * d ≤ 4 * 2 ^ B := Nat.div_mul_le_self _ _
    have hhi : 4 * 2 ^ B < ((4 * 2 ^ B) / d + 1) * d := by
      have h1 := Nat.div_add_mod (4 * 2 ^ B) d
      have h2 := Nat.mod_lt (4 * 2 ^ B) hd
      nlinarith only [h1, h2]
    have hloR : (((4 * 2 ^ B) / d : ℕ) : ℝ) / (2 : ℝ) ^ B ≤ 4 / (d : ℝ) := by
      rw [div_le_div_iff₀ h2B hdR]
      have : ((((4 * 2 ^ B) / d) * d : ℕ) : ℝ) ≤ ((4 * 2 ^ B : ℕ) : ℝ) := by exact_mod_cast hlo
      push_cast at this; linarith
    have hhiR : 4 / (d : ℝ) < (((4 * 2 ^ B) / d : ℕ) : ℝ) / (2 : ℝ) ^ B + 1 / (2 : ℝ) ^ B := by
      rw [← add_div, div_lt_div_iff₀ hdR h2B]
      have : ((4 * 2 ^ B : ℕ) : ℝ) < ((((4 * 2 ^ B) / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast hhi
      push_cast at this; linarith
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  let S_exact : ℝ := ∑ k ∈ Finset.range N,
    (-1 : ℝ) ^ k * (4 / (((2 * k + 1) * 2 ^ (2 * k + 1) : ℕ) : ℝ) +
                    4 / (((2 * k + 1) * 3 ^ (2 * k + 1) : ℕ) : ℝ))
  have hround : |(piApproxFixed b : ℝ) / (2 : ℝ) ^ B - S_exact| ≤ 2 * (N : ℝ) / (2 : ℝ) ^ B := by
    unfold piApproxFixed
    dsimp only [B, N, S_exact]
    rw [Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range N,
        |(((if k % 2 = 0 then (1 : ℤ) else -1) *
            ((((4 * 2 ^ B) / ((2 * k + 1) * 2 ^ (2 * k + 1)) : ℕ) : ℤ) +
             (((4 * 2 ^ B) / ((2 * k + 1) * 3 ^ (2 * k + 1)) : ℕ) : ℤ)) : ℤ) : ℝ) / (2 : ℝ) ^ B -
          (-1 : ℝ) ^ k * (4 / (((2 * k + 1) * 2 ^ (2 * k + 1) : ℕ) : ℝ) +
                          4 / (((2 * k + 1) * 3 ^ (2 * k + 1) : ℕ) : ℝ))| ≤
          2 / (2 : ℝ) ^ B := by
      intro k _
      have hsgn : (if k % 2 = 0 then (1 : ℝ) else -1) = (-1 : ℝ) ^ k := by
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · rw [Nat.mul_mod_right]; simp [pow_mul]
        · rw [show (2 * m + 1) % 2 = 1 by omega]; simp [pow_succ, pow_mul]
      rw [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_natCast]
      have hiteR : (((if k % 2 = 0 then (1 : ℤ) else -1) : ℤ) : ℝ) = (-1 : ℝ) ^ k := by
        split_ifs with h <;> simp [h, ← hsgn]
      rw [hiteR, mul_div_assoc, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, add_div]
      have hre : (((4 * 2 ^ B) / ((2 * k + 1) * 2 ^ (2 * k + 1)) : ℕ) : ℝ) / (2 : ℝ) ^ B +
          (((4 * 2 ^ B) / ((2 * k + 1) * 3 ^ (2 * k + 1)) : ℕ) : ℝ) / (2 : ℝ) ^ B -
          (4 / (((2 * k + 1) * 2 ^ (2 * k + 1) : ℕ) : ℝ) + 4 / (((2 * k + 1) * 3 ^ (2 * k + 1) : ℕ) : ℝ)) =
          ((((4 * 2 ^ B) / ((2 * k + 1) * 2 ^ (2 * k + 1)) : ℕ) : ℝ) / (2 : ℝ) ^ B -
            4 / (((2 * k + 1) * 2 ^ (2 * k + 1) : ℕ) : ℝ)) +
          ((((4 * 2 ^ B) / ((2 * k + 1) * 3 ^ (2 * k + 1)) : ℕ) : ℝ) / (2 : ℝ) ^ B -
            4 / (((2 * k + 1) * 3 ^ (2 * k + 1) : ℕ) : ℝ)) := by ring
      rw [hre]
      have h1 := hdiv_err ((2 * k + 1) * 2 ^ (2 * k + 1)) (Nat.mul_pos (by omega) (pow_pos (by norm_num) _))
      have h2 := hdiv_err ((2 * k + 1) * 3 ^ (2 * k + 1)) (Nat.mul_pos (by omega) (pow_pos (by norm_num) _))
      calc |(_ - _) + (_ - _)| ≤ |_ - _| + |_ - _| := abs_add_le _ _
        _ ≤ 1 / (2 : ℝ) ^ B + 1 / (2 : ℝ) ^ B := add_le_add h1 h2
        _ = 2 / (2 : ℝ) ^ B := by ring
    calc ∑ k ∈ Finset.range N, |_ - _|
        ≤ ∑ _k ∈ Finset.range N, (2 / (2 : ℝ) ^ B) := Finset.sum_le_sum hterm
      _ = (N : ℝ) * (2 / (2 : ℝ) ^ B) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * (N : ℝ) / (2 : ℝ) ^ B := by ring
  have htrunc : |S_exact - Real.pi| ≤ 8 * ((1 / 2 : ℝ) ^ (2 * N + 1)) := by
    have hS_eq : S_exact =
        4 * (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) +
        4 * (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (1 / 3 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) := by
      dsimp only [S_exact]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2k : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
      have h3k : (3 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
      have hk1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      push_cast; rw [_root_.one_div_pow, _root_.one_div_pow]
      field_simp [h2k, h3k, hk1]
    rw [hS_eq, pi_eq_four_arctan_half_third]
    set e2 : ℝ := Real.arctan (1 / 2) - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)
    set e3 : ℝ := Real.arctan (1 / 3) - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (1 / 3 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)
    have hsplit : 4 * (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) +
        4 * (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (1 / 3 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) -
        4 * (Real.arctan (1 / 2) + Real.arctan (1 / 3)) = (-4 : ℝ) * e2 + (-4 : ℝ) * e3 := by
      dsimp only [e2, e3]; ring
    rw [hsplit]
    have h2 : |e2| ≤ (1 / 2 : ℝ) ^ (2 * N + 1) := arctan_taylor_err (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl N
    have h3 : |e3| ≤ (1 / 3 : ℝ) ^ (2 * N + 1) := arctan_taylor_err (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num) N
    have h32 : (1 / 3 : ℝ) ^ (2 * N + 1) ≤ (1 / 2 : ℝ) ^ (2 * N + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc |(-4 : ℝ) * e2 + (-4 : ℝ) * e3|
        ≤ |(-4 : ℝ) * e2| + |(-4 : ℝ) * e3| := abs_add_le _ _
      _ = 4 * |e2| + 4 * |e3| := by rw [abs_mul, abs_mul]; norm_num
      _ ≤ 4 * (1 / 2 : ℝ) ^ (2 * N + 1) + 4 * (1 / 3 : ℝ) ^ (2 * N + 1) := by linarith
      _ ≤ 8 * (1 / 2 : ℝ) ^ (2 * N + 1) := by linarith
  have h1 : 2 * (N : ℝ) / (2 : ℝ) ^ B ≤ (2 : ℝ) ^ (-((b + 5 : ℕ) : ℤ)) := by
    have hNle : (N : ℝ) ≤ (2 : ℝ) ^ (b + 2) := by exact_mod_cast nat_add_four_le_pow_two b
    have hpow : 2 * (2 : ℝ) ^ (b + 2) / (2 : ℝ) ^ B = (2 : ℝ) ^ (-((b + 7 : ℕ) : ℤ)) := by
      dsimp only [B]
      rw [_root_.zpow_neg, zpow_natCast, div_eq_iff h2B.ne']
      have : (2 : ℝ) * (2 : ℝ) ^ (b + 2) * (2 : ℝ) ^ (b + 7) = (2 : ℝ) ^ (2 * b + 10) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [inv_mul_eq_div, eq_div_iff (by positivity : (2 : ℝ) ^ (b + 7) ≠ 0)]
      exact this
    have hmon : (2 : ℝ) ^ (-((b + 7 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((b + 5 : ℕ) : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    calc 2 * (N : ℝ) / (2 : ℝ) ^ B ≤ 2 * (2 : ℝ) ^ (b + 2) / (2 : ℝ) ^ B := by gcongr
      _ = (2 : ℝ) ^ (-((b + 7 : ℕ) : ℤ)) := hpow
      _ ≤ (2 : ℝ) ^ (-((b + 5 : ℕ) : ℤ)) := hmon
  have h2 : 8 * (1 / 2 : ℝ) ^ (2 * N + 1) ≤ (2 : ℝ) ^ (-((b + 5 : ℕ) : ℤ)) := by
    have hpow : 8 * (1 / 2 : ℝ) ^ (2 * N + 1) = (2 : ℝ) ^ (-((2 * b + 6 : ℕ) : ℤ)) := by
      dsimp only [N]
      rw [_root_.one_div_pow, _root_.zpow_neg, zpow_natCast]
      have h1 : (2 : ℝ) ^ (2 * (b + 4) + 1) = 8 * (2 : ℝ) ^ (2 * b + 6) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add]; congr 1; omega
      rw [h1, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (8 : ℝ) ≠ 0), one_mul]
    rw [hpow]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hsum : (2 : ℝ) ^ (-((b + 5 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((b + 5 : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-((b + 4 : ℕ) : ℤ)) := by
    have : (2 : ℝ) ^ (-((b + 4 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (-((b + 5 : ℕ) : ℤ)) := by
      have he : -((b + 4 : ℕ) : ℤ) = 1 + -((b + 5 : ℕ) : ℤ) := by omega
      rw [he, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    linarith
  calc |(piApproxFixed b : ℝ) / (2 : ℝ) ^ B - Real.pi|
      = |((piApproxFixed b : ℝ) / (2 : ℝ) ^ B - S_exact) + (S_exact - Real.pi)| := by ring_nf
    _ ≤ |(piApproxFixed b : ℝ) / (2 : ℝ) ^ B - S_exact| + |S_exact - Real.pi| := abs_add_le _ _
    _ ≤ 2 * (N : ℝ) / (2 : ℝ) ^ B + 8 * (1 / 2 : ℝ) ^ (2 * N + 1) := add_le_add hround htrunc
    _ ≤ (2 : ℝ) ^ (-((b + 5 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((b + 5 : ℕ) : ℤ)) := add_le_add h1 h2
    _ = (2 : ℝ) ^ (-((b + 4 : ℕ) : ℤ)) := hsum

/-- Pure-integer fixed-point Taylor term sequence `term_k ≈ θ₀^k / k! * 2^B_cs` (`0 ≤ θ₀_fixed ≤ 7 * 2^B_cs`). -/
def taylorTermFixed (B_cs : ℕ) (θ₀_fixed : ℕ) : ℕ → ℕ
  | 0 => 2 ^ B_cs
  | k + 1 => (taylorTermFixed B_cs θ₀_fixed k * θ₀_fixed) / ((k + 1) * 2 ^ B_cs)

private lemma taylorTermFixed_err (B_cs : ℕ) (θ₀_fixed : ℕ) (hθ : θ₀_fixed ≤ 7 * 2 ^ B_cs) :
    ∀ k : ℕ,
      |((taylorTermFixed B_cs θ₀_fixed k : ℕ) : ℝ) / (2 : ℝ) ^ B_cs -
        ((θ₀_fixed : ℝ) / (2 : ℝ) ^ B_cs) ^ k / (k.factorial : ℝ)| ≤
      ((if k ≤ 7 then 8 ^ k else 8 ^ 7 * (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ B_cs := by
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B_cs := by positivity
  set θ₀ : ℝ := (θ₀_fixed : ℝ) / (2 : ℝ) ^ B_cs
  have hθ0 : 0 ≤ θ₀ := by positivity
  have hθ7 : θ₀ ≤ 7 := by
    dsimp only [θ₀]; rw [div_le_iff₀ h2B]; exact_mod_cast hθ
  intro k
  induction k with
  | zero =>
      simp [taylorTermFixed]
  | succ k ih =>
      have hden_pos : 0 < (k + 1) * 2 ^ B_cs := Nat.mul_pos (Nat.succ_pos k) (pow_pos (by norm_num) B_cs)
      set tk := taylorTermFixed B_cs θ₀_fixed k
      have htk_succ : taylorTermFixed B_cs θ₀_fixed (k + 1) = (tk * θ₀_fixed) / ((k + 1) * 2 ^ B_cs) := rfl
      have hdiv_le : ((tk * θ₀_fixed) / ((k + 1) * 2 ^ B_cs)) *
          ((k + 1) * 2 ^ B_cs) ≤ tk * θ₀_fixed :=
        Nat.div_mul_le_self _ _
      have hdiv_lt : tk * θ₀_fixed <
          ((tk * θ₀_fixed) / ((k + 1) * 2 ^ B_cs) + 1) * ((k + 1) * 2 ^ B_cs) := by
        have h1 := Nat.div_add_mod (tk * θ₀_fixed) ((k + 1) * 2 ^ B_cs)
        have h2 := Nat.mod_lt (tk * θ₀_fixed) hden_pos
        nlinarith only [h1, h2]
      have hstep_round :
          |((taylorTermFixed B_cs θ₀_fixed (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ B_cs -
            ((tk : ℝ) / (2 : ℝ) ^ B_cs) * (θ₀ / ((k + 1 : ℕ) : ℝ))| ≤
          1 / (2 : ℝ) ^ B_cs := by
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        have hloR : ((taylorTermFixed B_cs θ₀_fixed (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ B_cs ≤
            ((tk : ℝ) / (2 : ℝ) ^ B_cs) * (θ₀ / ((k + 1 : ℕ) : ℝ)) := by
          rw [htk_succ]
          dsimp only [θ₀]
          have h1 : ((((tk * θ₀_fixed) / ((k + 1) * 2 ^ B_cs) * ((k + 1) * 2 ^ B_cs) : ℕ) : ℝ)) ≤
              ((tk * θ₀_fixed : ℕ) : ℝ) := by exact_mod_cast hdiv_le
          push_cast at h1
          have hmul_rhs : ((tk : ℝ) / (2 : ℝ) ^ B_cs) * ((θ₀_fixed : ℝ) / (2 : ℝ) ^ B_cs / ((k + 1 : ℕ) : ℝ)) =
              ((tk : ℝ) * (θ₀_fixed : ℝ)) / ((2 : ℝ) ^ B_cs * (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ B_cs)) := by
            field_simp [h2B.ne', hk1.ne']
          rw [hmul_rhs, div_le_div_iff₀ h2B (mul_pos h2B (mul_pos hk1 h2B))]
          push_cast; nlinarith [h2B, h1]
        have hhiR : ((tk : ℝ) / (2 : ℝ) ^ B_cs) * (θ₀ / ((k + 1 : ℕ) : ℝ)) <
            ((taylorTermFixed B_cs θ₀_fixed (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ B_cs + 1 / (2 : ℝ) ^ B_cs := by
          rw [htk_succ]
          dsimp only [θ₀]
          have h1 : ((tk * θ₀_fixed : ℕ) : ℝ) <
              ((((tk * θ₀_fixed) / ((k + 1) * 2 ^ B_cs) + 1) * ((k + 1) * 2 ^ B_cs) : ℕ) : ℝ) := by
            exact_mod_cast hdiv_lt
          push_cast at h1
          have hmul_lhs : ((tk : ℝ) / (2 : ℝ) ^ B_cs) * ((θ₀_fixed : ℝ) / (2 : ℝ) ^ B_cs / ((k + 1 : ℕ) : ℝ)) =
              ((tk : ℝ) * (θ₀_fixed : ℝ)) / ((2 : ℝ) ^ B_cs * (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ B_cs)) := by
            field_simp [h2B.ne', hk1.ne']
          rw [← add_div, hmul_lhs, div_lt_div_iff₀ (mul_pos h2B (mul_pos hk1 h2B)) h2B]
          push_cast; nlinarith [h2B, h1]
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      have hexact : θ₀ ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ) =
          (θ₀ ^ k / (k.factorial : ℝ)) * (θ₀ / ((k + 1 : ℕ) : ℝ)) := by
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        rw [pow_succ, Nat.factorial_succ]; push_cast; field_simp [hkf, hk1]
      have htri : |((taylorTermFixed B_cs θ₀_fixed (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ B_cs -
            θ₀ ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ)| ≤
          1 / (2 : ℝ) ^ B_cs +
          |((tk : ℝ) / (2 : ℝ) ^ B_cs) - θ₀ ^ k / (k.factorial : ℝ)| *
            (θ₀ / ((k + 1 : ℕ) : ℝ)) := by
        rw [hexact]
        have hrew : ((taylorTermFixed B_cs θ₀_fixed (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ B_cs -
            (θ₀ ^ k / (k.factorial : ℝ)) * (θ₀ / ((k + 1 : ℕ) : ℝ)) =
            (((taylorTermFixed B_cs θ₀_fixed (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ B_cs -
              ((tk : ℝ) / (2 : ℝ) ^ B_cs) * (θ₀ / ((k + 1 : ℕ) : ℝ))) +
            (((tk : ℝ) / (2 : ℝ) ^ B_cs) - θ₀ ^ k / (k.factorial : ℝ)) *
              (θ₀ / ((k + 1 : ℕ) : ℝ)) := by ring
        rw [hrew]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (div_nonneg hθ0 (by positivity))]
        linarith [hstep_round]
      refine htri.trans ?_
      by_cases hk7 : k + 1 ≤ 7
      · have hk7' : k ≤ 7 := by omega
        simp only [hk7, hk7', ↓reduceIte] at ih ⊢
        have hfac : θ₀ / ((k + 1 : ℕ) : ℝ) ≤ 7 := by
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          exact (div_le_self hθ0 hk1).trans hθ7
        have hmul := mul_le_mul ih hfac (div_nonneg hθ0 (by positivity)) (by positivity)
        have h8 : (1 : ℝ) + ((8 ^ k : ℕ) : ℝ) * 7 ≤ ((8 ^ (k + 1) : ℕ) : ℝ) := by
          have hnat : 1 + 8 ^ k * 7 ≤ 8 ^ (k + 1) := by
            have hp : 1 ≤ 8 ^ k := Nat.one_le_pow k 8 (by norm_num)
            rw [pow_succ]; omega
          exact_mod_cast hnat
        have hcomb : 1 / (2 : ℝ) ^ B_cs + ((8 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ B_cs * 7 =
            (1 + ((8 ^ k : ℕ) : ℝ) * 7) / (2 : ℝ) ^ B_cs := by ring
        calc 1 / (2 : ℝ) ^ B_cs + _ * (θ₀ / ((k + 1 : ℕ) : ℝ))
            ≤ 1 / (2 : ℝ) ^ B_cs + ((8 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ B_cs * 7 := by linarith
          _ = (1 + ((8 ^ k : ℕ) : ℝ) * 7) / (2 : ℝ) ^ B_cs := hcomb
          _ ≤ ((8 ^ (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ B_cs := div_le_div_of_nonneg_right h8 h2B.le
      · have hk1_ge8 : (8 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 8 ≤ k + 1 by omega)
        have hfac : θ₀ / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        simp only [hk7, ↓reduceIte]
        by_cases hk_eq7 : k = 7
        · subst hk_eq7
          simp only [le_refl, ↓reduceIte] at ih
          have hmul := mul_le_mul ih hfac (div_nonneg hθ0 (by positivity)) (by positivity)
          have hnat : 1 + 8 ^ 7 ≤ 8 ^ 7 * (7 + 1 + 1) := by norm_num
          have hR : (1 : ℝ) + ((8 ^ 7 : ℕ) : ℝ) ≤ ((8 ^ 7 * (7 + 1 + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
          calc 1 / (2 : ℝ) ^ B_cs + _ * (θ₀ / ((7 + 1 : ℕ) : ℝ))
              ≤ 1 / (2 : ℝ) ^ B_cs + ((8 ^ 7 : ℕ) : ℝ) / (2 : ℝ) ^ B_cs * 1 := by linarith
            _ = (1 + ((8 ^ 7 : ℕ) : ℝ)) / (2 : ℝ) ^ B_cs := by ring
            _ ≤ ((8 ^ 7 * (7 + 1 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ B_cs := div_le_div_of_nonneg_right hR h2B.le
        · have hk_gt7 : ¬ k ≤ 7 := by omega
          simp only [hk_gt7, ↓reduceIte] at ih
          have hmul := mul_le_mul ih hfac (div_nonneg hθ0 (by positivity)) (by positivity)
          have hnat : 1 + 8 ^ 7 * (k + 1) ≤ 8 ^ 7 * (k + 1 + 1) := by
            set E := 8 ^ 7
            have hE : 1 ≤ E := Nat.one_le_pow 7 8 (by norm_num)
            rw [Nat.mul_succ]; omega
          have hR : (1 : ℝ) + ((8 ^ 7 * (k + 1) : ℕ) : ℝ) ≤ ((8 ^ 7 * (k + 1 + 1) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          calc 1 / (2 : ℝ) ^ B_cs + _ * (θ₀ / ((k + 1 : ℕ) : ℝ))
              ≤ 1 / (2 : ℝ) ^ B_cs + ((8 ^ 7 * (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ B_cs * 1 := by linarith
            _ = (1 + ((8 ^ 7 * (k + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ B_cs := by ring
            _ ≤ ((8 ^ 7 * (k + 1 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ B_cs := div_le_div_of_nonneg_right hR h2B.le

/-- Pure-integer fixed-point `e^(i θ)` approximation `(cosInt, sinInt)` at scale `2^(2 * b + 40)`
    computed from ANY exact rational `θ : RatPair` using `piApproxFixed` + `taylorTermFixed`
    (ZERO `Real.pi`, `Real.cos`, `Real.sin`, or `Real.floor` oracle!). -/
def rzApproxFixed (θ : RatPair) (b : ℕ) : ℤ × ℤ :=
  let k_bits := Nat.clog 2 (θ.num.natAbs + 1) + 4
  let b_pi := b + k_bits + 10
  let B_pi := 2 * b_pi + 10
  let twoPiInt : ℤ := 2 * piApproxFixed b_pi
  let B_cs := 2 * b + 40
  let denPer : ℤ := (θ.den : ℤ) * twoPiInt
  let q_per : ℤ := if denPer = 0 then 0 else (θ.num * ((2 ^ B_pi : ℕ) : ℤ)) / denPer
  let r_num : ℤ := θ.num * ((2 ^ B_pi : ℕ) : ℤ) - q_per * denPer
  let θ₀_fixed : ℕ := ((r_num * ((2 ^ B_cs : ℕ) : ℤ)) / ((θ.den : ℤ) * ((2 ^ B_pi : ℕ) : ℤ))).toNat
  let N_cs := 20 + b
  let cosInt : ℤ := ∑ k ∈ Finset.range N_cs,
    if k % 2 = 0 then
      (if (k / 2) % 2 = 0 then (1 : ℤ) else -1) * (taylorTermFixed B_cs θ₀_fixed k : ℤ)
    else 0
  let sinInt : ℤ := ∑ k ∈ Finset.range N_cs,
    if k % 2 = 1 then
      (if (k / 2) % 2 = 0 then (1 : ℤ) else -1) * (taylorTermFixed B_cs θ₀_fixed k : ℤ)
    else 0
  (cosInt, sinInt)

/-- Round a `2^(2 * b + 40)` fixed-point integer to the nearest `2^b` fixed-point integer
    (error `≤ 2^(-(b + 1))`), building a `FiniteEntryMat 1 b` directly for `finiteSynth`! -/
def rzFiniteEntryMat (θ : RatPair) (b : ℕ) : FiniteEntryMat 1 b :=
  let cs := rzApproxFixed θ b
  let H : ℤ := ((2 ^ (b + 39) : ℕ) : ℤ)
  let D : ℤ := ((2 ^ (b + 40) : ℕ) : ℤ)
  let c_b : ℤ := (cs.1 + H) / D
  let s_b : ℤ := (cs.2 + H) / D
  Matrix.of fun x y =>
    if x = y then
      if x 0 = 0 then (c_b, -s_b) else (c_b, s_b)
    else (0, 0)

private lemma roundToNearest_err (x : ℤ) (b : ℕ) :
    |((((x + ((2 ^ (b + 39) : ℕ) : ℤ)) / ((2 ^ (b + 40) : ℕ) : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℝ))) -
      (x : ℝ) / (2 : ℝ) ^ (2 * b + 40)| ≤ (2 : ℝ) ^ (-(b : ℝ)) / 2 := by
  let H : ℤ := ((2 ^ (b + 39) : ℕ) : ℤ)
  let D : ℤ := ((2 ^ (b + 40) : ℕ) : ℤ)
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have hD2H : D = 2 * H := by
    dsimp only [D, H]
    have : 2 ^ (b + 40) = 2 * 2 ^ (b + 39) := by rw [show b + 40 = (b + 39) + 1 by omega, pow_succ]; ring
    exact_mod_cast this
  set q : ℤ := (x + H) / D
  set rem : ℤ := (x + H) % D
  have hmod0 : 0 ≤ rem := Int.emod_nonneg _ hDpos.ne'
  have hmodD : rem < D := Int.emod_lt_of_pos _ hDpos
  have hdiv : D * q + rem = x + H := Int.mul_ediv_add_emod (x + H) D
  have habsI : |((q * D - x : ℤ) : ℝ)| ≤ (H : ℝ) := by
    have h1 : q * D - x = H - rem := by linarith
    rw [h1, Int.cast_sub, abs_le]
    have h0R : (0 : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hmod0
    have hDR : (rem : ℝ) ≤ (2 : ℝ) * (H : ℝ) := by
      have : rem ≤ 2 * H := by omega
      exact_mod_cast this
    exact ⟨by linarith, by linarith⟩
  have h2b : (2 : ℝ) ^ (-(b : ℝ)) = 1 / (2 : ℝ) ^ b := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
  have hpow : (2 : ℝ) ^ (2 * b + 40) = (2 : ℝ) ^ b * (D : ℝ) := by
    dsimp only [D]
    have : 2 ^ (2 * b + 40) = 2 ^ b * 2 ^ (b + 40) := by rw [← pow_add]; congr 1; omega
    exact_mod_cast this
  have hpowH : (H : ℝ) / (2 : ℝ) ^ (2 * b + 40) = (2 : ℝ) ^ (-(b : ℝ)) / 2 := by
    rw [h2b, hpow, hD2H]; push_cast
    have hHne : (H : ℝ) ≠ 0 := by dsimp only [H]; positivity
    have h2bne : (2 : ℝ) ^ b ≠ 0 := by positivity
    field_simp [hHne, h2bne]
  have hrew : (q : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - (x : ℝ) / (2 : ℝ) ^ (2 * b + 40) =
      ((q * D - x : ℤ) : ℝ) / (2 : ℝ) ^ (2 * b + 40) := by
    rw [h2b, hpow]; push_cast
    have hDne : (D : ℝ) ≠ 0 := by dsimp only [D]; positivity
    have h2bne : (2 : ℝ) ^ b ≠ 0 := by positivity
    field_simp [hDne, h2bne]
  rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * b + 40)), ← hpowH]
  exact div_le_div_of_nonneg_right habsI (by positivity)

private lemma nat_twenty_add_sq_le_pow (b : ℕ) : (20 + b) ^ 2 ≤ 2 ^ (b + 9) := by
  induction b with
  | zero => norm_num
  | succ b ih =>
      have hpow : 2 ^ (b + 1 + 9) = 2 * 2 ^ (b + 9) := by
        rw [show b + 1 + 9 = (b + 9) + 1 by omega, pow_succ]; ring
      have hlin : (20 + (b + 1)) ^ 2 ≤ 2 * (20 + b) ^ 2 := by
        zify; have hb : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b; nlinarith
      omega

/-- Helper: fixed-point `2π`-reduction bounds with opaque integer `piInt` (keeps `whnf` instant!). -/
private lemma rzApproxFixed_reduction_aux (θ : RatPair) (b : ℕ) (piInt : ℤ)
    (hpi_err : |(piInt : ℝ) / (2 : ℝ) ^ (2 * (b + (Nat.clog 2 (θ.num.natAbs + 1) + 4) + 10) + 10) - Real.pi| ≤
      (2 : ℝ) ^ (-((b + (Nat.clog 2 (θ.num.natAbs + 1) + 4) + 10 + 4 : ℕ) : ℤ))) :
    let k_bits := Nat.clog 2 (θ.num.natAbs + 1) + 4
    let b_pi := b + k_bits + 10
    let B_pi := 2 * b_pi + 10
    let twoPiInt : ℤ := 2 * piInt
    let B_cs := 2 * b + 40
    let denPer : ℤ := (θ.den : ℤ) * twoPiInt
    let q_per : ℤ := (θ.num * ((2 ^ B_pi : ℕ) : ℤ)) / denPer
    let r_num : ℤ := θ.num * ((2 ^ B_pi : ℕ) : ℤ) - q_per * denPer
    let θ₀_fixed : ℕ := ((r_num * ((2 ^ B_cs : ℕ) : ℤ)) / ((θ.den : ℤ) * ((2 ^ B_pi : ℕ) : ℤ))).toNat
    denPer ≠ 0 ∧
    θ₀_fixed ≤ 7 * 2 ^ B_cs ∧
    |(θ.toReal - (q_per : ℝ) * (2 * Real.pi)) - (θ₀_fixed : ℝ) / (2 : ℝ) ^ B_cs| ≤
      (2 : ℝ) ^ (-(b : ℝ)) / 64 := by
  intro k_bits b_pi B_pi twoPiInt B_cs denPer q_per r_num θ₀_fixed
  have h2Bpi : (0 : ℝ) < (2 : ℝ) ^ B_pi := by positivity
  have h2Bcs : (0 : ℝ) < (2 : ℝ) ^ B_cs := by positivity
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_approx_lo : (3 : ℝ) < (piInt : ℝ) / (2 : ℝ) ^ B_pi := by
    have h1 : (2 : ℝ) ^ (-((b_pi + 4 : ℕ) : ℤ)) ≤ (1 / 16 : ℝ) := by
      calc (2 : ℝ) ^ (-((b_pi + 4 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-4 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 16 := by norm_num
    have h2 := (abs_le.mp hpi_err).1
    have h3 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    linarith
  have hpi_approx_hi : (piInt : ℝ) / (2 : ℝ) ^ B_pi < (3.25 : ℝ) := by
    have h1 : (2 : ℝ) ^ (-((b_pi + 4 : ℕ) : ℤ)) ≤ (1 / 16 : ℝ) := by
      calc (2 : ℝ) ^ (-((b_pi + 4 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-4 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 16 := by norm_num
    have h2 := (abs_le.mp hpi_err).2
    linarith
  have htwoPi_pos : 0 < twoPiInt := by
    have hposR : (0 : ℝ) < (piInt : ℝ) := by
      have := (lt_div_iff₀ h2Bpi).mp hpi_approx_lo; linarith
    have hposI : 0 < piInt := by exact_mod_cast hposR
    dsimp only [twoPiInt]; omega
  have hdenPer_pos : 0 < denPer := mul_pos (by exact_mod_cast θ.hden) htwoPi_pos
  have htwoPi_ge6 : (6 : ℝ) < (twoPiInt : ℝ) / (2 : ℝ) ^ B_pi := by
    dsimp only [twoPiInt]; push_cast; rw [mul_div_assoc]; linarith
  have htwoPi_le7 : (twoPiInt : ℝ) / (2 : ℝ) ^ B_pi < (7 : ℝ) := by
    dsimp only [twoPiInt]; push_cast; rw [mul_div_assoc]; linarith
  have hr_nn : 0 ≤ r_num := by
    have h1 : r_num = (θ.num * ((2 ^ B_pi : ℕ) : ℤ)) % denPer := by
      have hdiv := Int.mul_ediv_add_emod (θ.num * ((2 ^ B_pi : ℕ) : ℤ)) denPer
      dsimp only [r_num, q_per]; linarith
    rw [h1]; exact Int.emod_nonneg _ hdenPer_pos.ne'
  have hr_lt : r_num < denPer := by
    have h1 : r_num = (θ.num * ((2 ^ B_pi : ℕ) : ℤ)) % denPer := by
      have hdiv := Int.mul_ediv_add_emod (θ.num * ((2 ^ B_pi : ℕ) : ℤ)) denPer
      dsimp only [r_num, q_per]; linarith
    rw [h1]; exact Int.emod_lt_of_pos _ hdenPer_pos
  have hq_abs : |(q_per : ℝ)| ≤ ((θ.num.natAbs + 1 : ℕ) : ℝ) := by
    have hden_ge : ((θ.den : ℕ) : ℝ) * (2 : ℝ) ^ B_pi ≤ (denPer : ℝ) := by
      have h1 : (6 : ℝ) * (2 : ℝ) ^ B_pi < (twoPiInt : ℝ) := (lt_div_iff₀ h2Bpi).mp htwoPi_ge6
      dsimp only [denPer]; push_cast
      have hd1 : (0 : ℝ) < (θ.den : ℝ) := θ.den_pos_real
      nlinarith
    have hrew : (q_per : ℝ) * (denPer : ℝ) = (θ.num : ℝ) * (2 : ℝ) ^ B_pi - (r_num : ℝ) := by
      have h1 : q_per * denPer = θ.num * ((2 ^ B_pi : ℕ) : ℤ) - r_num := by dsimp only [r_num]; ring
      have h1R : ((q_per * denPer : ℤ) : ℝ) = ((θ.num * ((2 ^ B_pi : ℕ) : ℤ) - r_num : ℤ) : ℝ) := by
        exact_mod_cast h1
      push_cast at h1R; exact h1R
    have hnum_le : |(θ.num : ℝ)| ≤ (θ.num.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hdenPer_posR : (0 : ℝ) < (denPer : ℝ) := by exact_mod_cast hdenPer_pos
    have hr0R : (0 : ℝ) ≤ (r_num : ℝ) := by exact_mod_cast hr_nn
    have hrltR : (r_num : ℝ) < (denPer : ℝ) := by exact_mod_cast hr_lt
    have habs_q : |(q_per : ℝ)| * (denPer : ℝ) ≤ |(θ.num : ℝ)| * (2 : ℝ) ^ B_pi + (denPer : ℝ) := by
      calc |(q_per : ℝ)| * (denPer : ℝ)
          = |(q_per : ℝ) * (denPer : ℝ)| := by rw [abs_mul, abs_of_pos hdenPer_posR]
        _ = |(θ.num : ℝ) * (2 : ℝ) ^ B_pi - (r_num : ℝ)| := by rw [hrew]
        _ ≤ |(θ.num : ℝ) * (2 : ℝ) ^ B_pi| + |(r_num : ℝ)| := abs_sub _ _
        _ = |(θ.num : ℝ)| * (2 : ℝ) ^ B_pi + (r_num : ℝ) := by
            rw [abs_mul, abs_of_pos h2Bpi, abs_of_nonneg hr0R]
        _ ≤ |(θ.num : ℝ)| * (2 : ℝ) ^ B_pi + (denPer : ℝ) := by linarith
    have hd1 : (1 : ℝ) ≤ (θ.den : ℝ) := by exact_mod_cast θ.hden
    have h2le : (2 : ℝ) ^ B_pi ≤ (denPer : ℝ) := by nlinarith
    have hmul : |(q_per : ℝ)| * (denPer : ℝ) ≤ ((θ.num.natAbs : ℝ) + 1) * (denPer : ℝ) := by
      have : |(θ.num : ℝ)| * (2 : ℝ) ^ B_pi ≤ (θ.num.natAbs : ℝ) * (denPer : ℝ) :=
        mul_le_mul hnum_le h2le h2Bpi.le (Nat.cast_nonneg _)
      linarith
    have hres := le_of_mul_le_mul_right hmul hdenPer_posR
    push_cast; linarith
  have hden2_pos : 0 < (θ.den : ℤ) * ((2 ^ B_pi : ℕ) : ℤ) :=
    mul_pos (by exact_mod_cast θ.hden) (by positivity)
  have hquot_nn : 0 ≤ (r_num * ((2 ^ B_cs : ℕ) : ℤ)) / ((θ.den : ℤ) * ((2 ^ B_pi : ℕ) : ℤ)) :=
    Int.ediv_nonneg (mul_nonneg hr_nn (by positivity)) hden2_pos.le
  have hθ₀_cast : (θ₀_fixed : ℤ) = (r_num * ((2 ^ B_cs : ℕ) : ℤ)) / ((θ.den : ℤ) * ((2 ^ B_pi : ℕ) : ℤ)) :=
    Int.toNat_of_nonneg hquot_nn
  have hθ₀_le7 : θ₀_fixed ≤ 7 * 2 ^ B_cs := by
    have hmul_le : (θ₀_fixed : ℤ) * ((θ.den : ℤ) * ((2 ^ B_pi : ℕ) : ℤ)) ≤ r_num * ((2 ^ B_cs : ℕ) : ℤ) := by
      rw [hθ₀_cast]; exact Int.ediv_mul_le _ hden2_pos.ne'
    have hR : (θ₀_fixed : ℝ) * ((θ.den : ℝ) * (2 : ℝ) ^ B_pi) ≤ (r_num : ℝ) * (2 : ℝ) ^ B_cs := by
      have : ((θ₀_fixed * ((θ.den : ℤ) * ((2 ^ B_pi : ℕ) : ℤ)) : ℤ) : ℝ) ≤
          ((r_num * ((2 ^ B_cs : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast hmul_le
      push_cast at this; exact this
    have hr_lt7 : (r_num : ℝ) < 7 * ((θ.den : ℝ) * (2 : ℝ) ^ B_pi) := by
      have h1 : (twoPiInt : ℝ) < 7 * (2 : ℝ) ^ B_pi := (div_lt_iff₀ h2Bpi).mp htwoPi_le7
      have h2 : (r_num : ℝ) < (denPer : ℝ) := by exact_mod_cast hr_lt
      have h3 : (denPer : ℝ) = (θ.den : ℝ) * (twoPiInt : ℝ) := by dsimp only [denPer]; push_cast; rfl
      have h4 : (θ.den : ℝ) * (twoPiInt : ℝ) < (θ.den : ℝ) * (7 * (2 : ℝ) ^ B_pi) :=
        mul_lt_mul_of_pos_left h1 θ.den_pos_real
      linarith
    have hpos : (0 : ℝ) < (θ.den : ℝ) * (2 : ℝ) ^ B_pi := mul_pos θ.den_pos_real h2Bpi
    have hlt_mul : (θ₀_fixed : ℝ) * ((θ.den : ℝ) * (2 : ℝ) ^ B_pi) <
        (7 * (2 : ℝ) ^ B_cs) * ((θ.den : ℝ) * (2 : ℝ) ^ B_pi) := by
      have h1 := mul_lt_mul_of_pos_right hr_lt7 h2Bcs
      linarith
    have hltR : (θ₀_fixed : ℝ) < 7 * (2 : ℝ) ^ B_cs := lt_of_mul_lt_mul_right hlt_mul hpos.le
    have hleR : (θ₀_fixed : ℝ) ≤ ((7 * 2 ^ B_cs : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]; exact hltR.le
    exact_mod_cast hleR
  set θ₀ : ℝ := (θ₀_fixed : ℝ) / (2 : ℝ) ^ B_cs
  have hθ_red_err : |(θ.toReal - (q_per : ℝ) * (2 * Real.pi)) - θ₀| ≤ (2 : ℝ) ^ (-(b : ℝ)) / 64 := by
    have hr_real : (r_num : ℝ) / ((θ.den : ℝ) * (2 : ℝ) ^ B_pi) =
        θ.toReal - (q_per : ℝ) * ((twoPiInt : ℝ) / (2 : ℝ) ^ B_pi) := by
      have hdne : (θ.den : ℝ) ≠ 0 := θ.den_pos_real.ne'
      have h1 : (r_num : ℝ) = (θ.num : ℝ) * (2 : ℝ) ^ B_pi - (q_per : ℝ) * ((θ.den : ℝ) * (twoPiInt : ℝ)) := by
        dsimp only [r_num, denPer]; push_cast; ring
      rw [h1]; unfold RatPair.toReal; field_simp [hdne, h2Bpi.ne']
    have hθ₀_round : |(r_num : ℝ) / ((θ.den : ℝ) * (2 : ℝ) ^ B_pi) - θ₀| ≤ 1 / (2 : ℝ) ^ B_cs := by
      set D2 : ℤ := (θ.den : ℤ) * ((2 ^ B_pi : ℕ) : ℤ)
      have hlo : (θ₀_fixed : ℤ) * D2 ≤ r_num * ((2 ^ B_cs : ℕ) : ℤ) := by
        rw [hθ₀_cast]; exact Int.ediv_mul_le _ hden2_pos.ne'
      have hhi : r_num * ((2 ^ B_cs : ℕ) : ℤ) < ((θ₀_fixed : ℤ) + 1) * D2 := by
        have h1 := Int.mul_ediv_add_emod (r_num * ((2 ^ B_cs : ℕ) : ℤ)) D2
        have h2 := Int.emod_lt_of_pos (r_num * ((2 ^ B_cs : ℕ) : ℤ)) hden2_pos
        rw [← hθ₀_cast] at h1; linarith only [h1, h2]
      have hD2R : (D2 : ℝ) = (θ.den : ℝ) * (2 : ℝ) ^ B_pi := by dsimp only [D2]; push_cast; rfl
      have hloR : θ₀ ≤ (r_num : ℝ) / ((θ.den : ℝ) * (2 : ℝ) ^ B_pi) := by
        dsimp only [θ₀]
        rw [div_le_div_iff₀ h2Bcs (mul_pos θ.den_pos_real h2Bpi), ← hD2R]
        have : (((θ₀_fixed : ℤ) * D2 : ℤ) : ℝ) ≤ ((r_num * ((2 ^ B_cs : ℕ) : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast hlo
        push_cast at this; exact this
      have hhiR : (r_num : ℝ) / ((θ.den : ℝ) * (2 : ℝ) ^ B_pi) < θ₀ + 1 / (2 : ℝ) ^ B_cs := by
        dsimp only [θ₀]
        rw [← add_div, div_lt_div_iff₀ (mul_pos θ.den_pos_real h2Bpi) h2Bcs, ← hD2R]
        have : ((r_num * ((2 ^ B_cs : ℕ) : ℤ) : ℤ) : ℝ) < ((((θ₀_fixed : ℤ) + 1) * D2 : ℤ) : ℝ) := by
          exact_mod_cast hhi
        push_cast at this; linarith
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hpi2_err : |(twoPiInt : ℝ) / (2 : ℝ) ^ B_pi - 2 * Real.pi| ≤ 2 * (2 : ℝ) ^ (-((b_pi + 4 : ℕ) : ℤ)) := by
      have hrew : (twoPiInt : ℝ) / (2 : ℝ) ^ B_pi - 2 * Real.pi =
          2 * ((piInt : ℝ) / (2 : ℝ) ^ B_pi - Real.pi) := by
        dsimp only [twoPiInt]; push_cast; ring
      rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hpi_err (by norm_num)
    have hq_pi : |(q_per : ℝ)| * |(twoPiInt : ℝ) / (2 : ℝ) ^ B_pi - 2 * Real.pi| ≤ (2 : ℝ) ^ (-(b : ℝ)) / 128 := by
      have hclog : ((θ.num.natAbs + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (θ.num.natAbs + 1)) := by
        exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (θ.num.natAbs + 1)
      have hq_pow : |(q_per : ℝ)| ≤ (2 : ℝ) ^ k_bits := by
        refine hq_abs.trans (hclog.trans ?_)
        exact pow_le_pow_right₀ (by norm_num) (by dsimp only [k_bits]; omega)
      have hprod : (2 : ℝ) ^ k_bits * (2 * (2 : ℝ) ^ (-((b_pi + 4 : ℕ) : ℤ))) =
          (2 : ℝ) ^ (-((b + 13 : ℕ) : ℤ)) := by
        have h1 : (2 : ℝ) ^ k_bits * (2 * (2 : ℝ) ^ (-((b_pi + 4 : ℕ) : ℤ))) =
            (2 : ℝ) ^ (k_bits : ℤ) * ((2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-((b_pi + 4 : ℕ) : ℤ))) := by
          simp only [zpow_natCast, zpow_one]
        rw [h1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; dsimp only [b_pi]; omega
      have h128 : (2 : ℝ) ^ (-((b + 13 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(b : ℝ)) / 128 := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, _root_.zpow_neg, zpow_natCast]
        have h1 : (2 : ℝ) ^ (b + 13) = 8192 * (2 : ℝ) ^ b := by
          rw [show (8192 : ℝ) = (2 : ℝ) ^ 13 by norm_num, ← pow_add]; congr 1; omega
        rw [h1, mul_inv, div_eq_mul_inv]
        have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ b)⁻¹ := by positivity
        have hcmp : (8192 : ℝ)⁻¹ ≤ (128 : ℝ)⁻¹ := by norm_num
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hcmp hpos
      calc |(q_per : ℝ)| * |(twoPiInt : ℝ) / (2 : ℝ) ^ B_pi - 2 * Real.pi|
          ≤ (2 : ℝ) ^ k_bits * (2 * (2 : ℝ) ^ (-((b_pi + 4 : ℕ) : ℤ))) :=
            mul_le_mul hq_pow hpi2_err (abs_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (-((b + 13 : ℕ) : ℤ)) := hprod
        _ ≤ (2 : ℝ) ^ (-(b : ℝ)) / 128 := h128
    have hcs_128 : 1 / (2 : ℝ) ^ B_cs ≤ (2 : ℝ) ^ (-(b : ℝ)) / 128 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, div_eq_mul_inv]
      have h1 : (128 : ℝ) * (2 : ℝ) ^ b ≤ (2 : ℝ) ^ B_cs := by
        have h128 : (128 : ℝ) * (2 : ℝ) ^ b = (2 : ℝ) ^ (b + 7) := by
          rw [show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num, ← pow_add]; congr 1; omega
        rw [h128]; exact pow_le_pow_right₀ (by norm_num) (by dsimp only [B_cs]; omega)
      set A : ℝ := (2 : ℝ) ^ B_cs
      set B : ℝ := (2 : ℝ) ^ b
      have hApos : 0 < A := by dsimp only [A]; positivity
      have hBpos : 0 < B := by dsimp only [B]; positivity
      rw [one_mul, div_eq_mul_inv, inv_le_iff_one_le_mul₀ hApos]
      have h3 : B⁻¹ * 128⁻¹ * A = A / (128 * B) := by ring
      rw [h3, one_le_div (by positivity)]
      exact h1
    have hsplit : (θ.toReal - (q_per : ℝ) * (2 * Real.pi)) - θ₀ =
        (q_per : ℝ) * ((twoPiInt : ℝ) / (2 : ℝ) ^ B_pi - 2 * Real.pi) +
        ((r_num : ℝ) / ((θ.den : ℝ) * (2 : ℝ) ^ B_pi) - θ₀) := by
      rw [hr_real]; ring
    rw [hsplit]
    calc |(q_per : ℝ) * _ + _|
        ≤ |(q_per : ℝ) * _| + |_| := abs_add_le _ _
      _ = |(q_per : ℝ)| * |_| + |_| := by rw [abs_mul]
      _ ≤ (2 : ℝ) ^ (-(b : ℝ)) / 128 + 1 / (2 : ℝ) ^ B_cs := add_le_add hq_pi hθ₀_round
      _ ≤ (2 : ℝ) ^ (-(b : ℝ)) / 128 + (2 : ℝ) ^ (-(b : ℝ)) / 128 := by linarith
      _ = (2 : ℝ) ^ (-(b : ℝ)) / 64 := by ring
  exact ⟨hdenPer_pos.ne', hθ₀_le7, hθ_red_err⟩

private lemma rzApproxFixed_eq_sums (θ : RatPair) (b : ℕ)
    (hden_ne : (θ.den : ℤ) * (2 * piApproxFixed (b + (Nat.clog 2 (θ.num.natAbs + 1) + 4) + 10)) ≠ 0) :
    let k_bits := Nat.clog 2 (θ.num.natAbs + 1) + 4
    let b_pi := b + k_bits + 10
    let B_pi := 2 * b_pi + 10
    let twoPiInt : ℤ := 2 * piApproxFixed b_pi
    let B_cs := 2 * b + 40
    let denPer : ℤ := (θ.den : ℤ) * twoPiInt
    let q_per : ℤ := (θ.num * ((2 ^ B_pi : ℕ) : ℤ)) / denPer
    let r_num : ℤ := θ.num * ((2 ^ B_pi : ℕ) : ℤ) - q_per * denPer
    let θ₀_fixed : ℕ := ((r_num * ((2 ^ B_cs : ℕ) : ℤ)) / ((θ.den : ℤ) * ((2 ^ B_pi : ℕ) : ℤ))).toNat
    let N_cs := 20 + b
    (((rzApproxFixed θ b).1 : ℝ) / (2 : ℝ) ^ B_cs =
      ∑ k ∈ Finset.range N_cs,
        if k % 2 = 0 then (-1 : ℝ) ^ (k / 2) * (((taylorTermFixed B_cs θ₀_fixed k : ℕ) : ℝ) / (2 : ℝ) ^ B_cs) else 0) ∧
    (((rzApproxFixed θ b).2 : ℝ) / (2 : ℝ) ^ B_cs =
      ∑ k ∈ Finset.range N_cs,
        if k % 2 = 1 then (-1 : ℝ) ^ (k / 2) * (((taylorTermFixed B_cs θ₀_fixed k : ℕ) : ℝ) / (2 : ℝ) ^ B_cs) else 0) := by
  intro k_bits b_pi B_pi twoPiInt B_cs denPer q_per r_num θ₀_fixed N_cs
  have hsgn : ∀ m : ℕ, (((if m % 2 = 0 then (1 : ℤ) else -1) : ℤ) : ℝ) = (-1 : ℝ) ^ m := fun m => by
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [Nat.mul_mod_right]; simp [pow_mul]
    · rw [show (2 * j + 1) % 2 = 1 by omega]; simp [pow_succ, pow_mul]
  have h1_def : (rzApproxFixed θ b).1 =
      ∑ k ∈ Finset.range N_cs,
        if k % 2 = 0 then
          (if (k / 2) % 2 = 0 then (1 : ℤ) else -1) * (taylorTermFixed B_cs θ₀_fixed k : ℤ)
        else 0 := by
    unfold rzApproxFixed
    dsimp only
    rw [ite_eq_right hden_ne]
  have h2_def : (rzApproxFixed θ b).2 =
      ∑ k ∈ Finset.range N_cs,
        if k % 2 = 1 then
          (if (k / 2) % 2 = 0 then (1 : ℤ) else -1) * (taylorTermFixed B_cs θ₀_fixed k : ℤ)
        else 0 := by
    unfold rzApproxFixed
    dsimp only
    rw [ite_eq_right hden_ne]
  constructor
  · rw [h1_def, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k % 2 = 0
    · rw [ite_eq_left hk, ite_eq_left hk, Int.cast_mul, Int.cast_natCast, hsgn (k / 2), mul_div_assoc]
    · rw [ite_eq_right hk, ite_eq_right hk, Int.cast_zero, zero_div]
  · rw [h2_def, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k % 2 = 1
    · rw [ite_eq_left hk, ite_eq_left hk, Int.cast_mul, Int.cast_natCast, hsgn (k / 2), mul_div_assoc]
    · rw [ite_eq_right hk, ite_eq_right hk, Int.cast_zero, zero_div]

private lemma rzApproxFixed_taylor_aux (θ : RatPair) (b : ℕ) (q_per : ℤ) (θ₀_fixed : ℕ)
    (hθ₀_le7 : θ₀_fixed ≤ 7 * 2 ^ (2 * b + 40))
    (hθ_red_err : |(θ.toReal - (q_per : ℝ) * (2 * Real.pi)) - (θ₀_fixed : ℝ) / (2 : ℝ) ^ (2 * b + 40)| ≤
      (2 : ℝ) ^ (-(b : ℝ)) / 64) :
    let B_cs := 2 * b + 40
    let N_cs := 20 + b
    |(∑ k ∈ Finset.range N_cs,
        if k % 2 = 0 then (-1 : ℝ) ^ (k / 2) * (((taylorTermFixed B_cs θ₀_fixed k : ℕ) : ℝ) / (2 : ℝ) ^ B_cs) else 0) -
      Real.cos θ.toReal| ≤ (2 : ℝ) ^ (-(b : ℝ)) / 8 ∧
    |(∑ k ∈ Finset.range N_cs,
        if k % 2 = 1 then (-1 : ℝ) ^ (k / 2) * (((taylorTermFixed B_cs θ₀_fixed k : ℕ) : ℝ) / (2 : ℝ) ^ B_cs) else 0) -
      Real.sin θ.toReal| ≤ (2 : ℝ) ^ (-(b : ℝ)) / 8 := by
  intro B_cs N_cs
  have h2Bcs : (0 : ℝ) < (2 : ℝ) ^ B_cs := by positivity
  set θ₀ : ℝ := (θ₀_fixed : ℝ) / (2 : ℝ) ^ B_cs
  have hθ₀_nn : 0 ≤ θ₀ := by positivity
  have hθ₀_le7R : θ₀ ≤ 7 := by dsimp only [θ₀]; rw [div_le_iff₀ h2Bcs]; exact_mod_cast hθ₀_le7
  have hcexp_tay : ‖Complex.exp (Complex.I * (θ₀ : ℂ)) -
      ∑ k ∈ Finset.range N_cs, (Complex.I * (θ₀ : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤
      (2 : ℝ) ^ (-(b : ℝ)) / 16 := by
    have ht := cexp_I_taylor_bound N_cs θ₀ 1 zero_le_one
    simp only [one_mul, one_pow] at ht
    have h7 : |θ₀| ^ N_cs / (N_cs.factorial : ℝ) ≤ (7 : ℝ) ^ N_cs / (N_cs.factorial : ℝ) := by
      rw [abs_of_nonneg hθ₀_nn]; gcongr
    have htail16 : (7 : ℝ) ^ N_cs / (N_cs.factorial : ℝ) ≤ (2 : ℝ) ^ (-(b : ℝ)) / 16 := by
      have hfac19 : ∀ m : ℕ, (7 : ℝ) ^ (20 + m) / ((20 + m).factorial : ℝ) ≤ (1 / 16 : ℝ) * ((1 / 2 : ℝ) ^ m) := by
        intro m
        induction m with
        | zero => norm_num [Nat.factorial]
        | succ m ih =>
            have h1 : 20 + (m + 1) = (20 + m) + 1 := by omega
            rw [h1, pow_succ, Nat.factorial_succ]; push_cast
            have hstep : (7 : ℝ) / (20 + (m : ℝ) + 1) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
              have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
            calc (7 : ℝ) ^ (20 + m) * 7 / ((20 + (m : ℝ) + 1) * ((20 + m).factorial : ℝ))
                = ((7 : ℝ) ^ (20 + m) / ((20 + m).factorial : ℝ)) * (7 / (20 + (m : ℝ) + 1)) := by
                  rw [mul_comm (20 + (m : ℝ) + 1), mul_div_mul_comm]
              _ ≤ ((1 / 16 : ℝ) * (1 / 2 : ℝ) ^ m) * (1 / 2) := mul_le_mul ih hstep (by positivity) (by positivity)
              _ = (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
      have h16 := hfac19 b
      have hrhs : (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ b = (2 : ℝ) ^ (-(b : ℝ)) / 16 := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, _root_.one_div_pow]; ring
      dsimp only [N_cs]; linarith
    exact ht.trans (h7.trans htail16)
  have hcexp_sum_re : (∑ k ∈ Finset.range N_cs, (Complex.I * (θ₀ : ℂ)) ^ k / (k.factorial : ℂ)).re =
      ∑ k ∈ Finset.range N_cs,
        if k % 2 = 0 then (-1 : ℝ) ^ (k / 2) * (θ₀ ^ k / (k.factorial : ℝ)) else 0 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, mul_div_assoc, ← Complex.ofReal_div]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hmod : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
      have hdiv : (2 * m) / 2 = m := Nat.mul_div_right m (by norm_num)
      have hI : Complex.I ^ (2 * m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
        rw [pow_mul, Complex.I_sq, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
      rw [ite_eq_left hmod, hdiv, hI, ← Complex.ofReal_mul, Complex.ofReal_re]
    · have hmod : ¬ (2 * m + 1) % 2 = 0 := by omega
      have hI : Complex.I ^ (2 * m + 1) = Complex.I * (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
        rw [pow_succ, pow_mul, Complex.I_sq, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]; ring
      rw [ite_eq_right hmod, hI, mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hcexp_sum_im : (∑ k ∈ Finset.range N_cs, (Complex.I * (θ₀ : ℂ)) ^ k / (k.factorial : ℂ)).im =
      ∑ k ∈ Finset.range N_cs,
        if k % 2 = 1 then (-1 : ℝ) ^ (k / 2) * (θ₀ ^ k / (k.factorial : ℝ)) else 0 := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, mul_div_assoc, ← Complex.ofReal_div]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hmod : ¬ (2 * m) % 2 = 1 := by omega
      have hI : Complex.I ^ (2 * m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
        rw [pow_mul, Complex.I_sq, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
      rw [ite_eq_right hmod, hI, ← Complex.ofReal_mul, Complex.ofReal_im]
    · have hmod : (2 * m + 1) % 2 = 1 := by omega
      have hdiv : (2 * m + 1) / 2 = m := by omega
      have hI : Complex.I ^ (2 * m + 1) = Complex.I * (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
        rw [pow_succ, pow_mul, Complex.I_sq, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]; ring
      rw [ite_eq_left hmod, hdiv, hI, mul_assoc, ← Complex.ofReal_mul, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hcos_tay : |Real.cos θ₀ - ∑ k ∈ Finset.range N_cs,
      if k % 2 = 0 then (-1 : ℝ) ^ (k / 2) * (θ₀ ^ k / (k.factorial : ℝ)) else 0| ≤
      (2 : ℝ) ^ (-(b : ℝ)) / 16 := by
    have hre_eq : Real.cos θ₀ = (Complex.exp (Complex.I * (θ₀ : ℂ))).re := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hre_eq, ← hcexp_sum_re, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hcexp_tay
  have hsin_tay : |Real.sin θ₀ - ∑ k ∈ Finset.range N_cs,
      if k % 2 = 1 then (-1 : ℝ) ^ (k / 2) * (θ₀ ^ k / (k.factorial : ℝ)) else 0| ≤
      (2 : ℝ) ^ (-(b : ℝ)) / 16 := by
    have him_eq : Real.sin θ₀ = (Complex.exp (Complex.I * (θ₀ : ℂ))).im := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, zero_add, add_zero]
    rw [him_eq, ← hcexp_sum_im, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans hcexp_tay
  have hcos_per : |Real.cos θ.toReal - Real.cos θ₀| ≤ (2 : ℝ) ^ (-(b : ℝ)) / 64 := by
    have hper : Real.cos θ.toReal = Real.cos (θ.toReal - (q_per : ℝ) * (2 * Real.pi)) := by
      have h1 : θ.toReal = (θ.toReal - (q_per : ℝ) * (2 * Real.pi)) + (q_per : ℝ) * (2 * Real.pi) := by ring
      conv_lhs => rw [h1]
      exact Real.cos_add_int_mul_two_pi _ q_per
    rw [hper]
    exact (Real.abs_cos_sub_cos_le _ _).trans hθ_red_err
  have hsin_per : |Real.sin θ.toReal - Real.sin θ₀| ≤ (2 : ℝ) ^ (-(b : ℝ)) / 64 := by
    have hper : Real.sin θ.toReal = Real.sin (θ.toReal - (q_per : ℝ) * (2 * Real.pi)) := by
      have h1 : θ.toReal = (θ.toReal - (q_per : ℝ) * (2 * Real.pi)) + (q_per : ℝ) * (2 * Real.pi) := by ring
      conv_lhs => rw [h1]
      exact Real.sin_add_int_mul_two_pi _ q_per
    rw [hper]
    exact (Real.abs_sin_sub_sin_le _ _).trans hθ_red_err
  have hsum_fp_err : ∀ (pred : ℕ → Prop) [DecidablePred pred],
      |(∑ k ∈ Finset.range N_cs,
          if pred k then (-1 : ℝ) ^ (k / 2) * (((taylorTermFixed B_cs θ₀_fixed k : ℕ) : ℝ) / (2 : ℝ) ^ B_cs) else 0) -
        (∑ k ∈ Finset.range N_cs,
          if pred k then (-1 : ℝ) ^ (k / 2) * (θ₀ ^ k / (k.factorial : ℝ)) else 0)| ≤
      (2 : ℝ) ^ (-(b : ℝ)) / 64 := by
    intro pred _
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range N_cs,
        |(if pred k then (-1 : ℝ) ^ (k / 2) * (((taylorTermFixed B_cs θ₀_fixed k : ℕ) : ℝ) / (2 : ℝ) ^ B_cs) else 0) -
         (if pred k then (-1 : ℝ) ^ (k / 2) * (θ₀ ^ k / (k.factorial : ℝ)) else 0)| ≤
        ((8 ^ 7 * N_cs : ℕ) : ℝ) / (2 : ℝ) ^ B_cs := by
      intro k hk
      have hk_lt : k < N_cs := Finset.mem_range.mp hk
      split_ifs
      · rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        refine (taylorTermFixed_err B_cs θ₀_fixed hθ₀_le7 k).trans ?_
        refine div_le_div_of_nonneg_right ?_ h2Bcs.le
        have hnat : (if k ≤ 7 then 8 ^ k else 8 ^ 7 * (k + 1)) ≤ 8 ^ 7 * N_cs := by
          split_ifs with h7
          · have h1 : 8 ^ k ≤ 8 ^ 7 := Nat.pow_le_pow_right (by norm_num) h7
            have h2 : 1 ≤ N_cs := by dsimp only [N_cs]; omega
            nlinarith
          · exact Nat.mul_le_mul_left _ (by omega)
        exact_mod_cast hnat
      · simp; positivity
    have hsum1 : ∑ k ∈ Finset.range N_cs,
          |(if pred k then (-1 : ℝ) ^ (k / 2) * (((taylorTermFixed B_cs θ₀_fixed k : ℕ) : ℝ) / (2 : ℝ) ^ B_cs) else 0) -
           (if pred k then (-1 : ℝ) ^ (k / 2) * (θ₀ ^ k / (k.factorial : ℝ)) else 0)| ≤
        (N_cs : ℝ) * (((8 ^ 7 * N_cs : ℕ) : ℝ) / (2 : ℝ) ^ B_cs) := by
      calc ∑ k ∈ Finset.range N_cs,
              |(if pred k then (-1 : ℝ) ^ (k / 2) * (((taylorTermFixed B_cs θ₀_fixed k : ℕ) : ℝ) / (2 : ℝ) ^ B_cs) else 0) -
               (if pred k then (-1 : ℝ) ^ (k / 2) * (θ₀ ^ k / (k.factorial : ℝ)) else 0)|
          ≤ ∑ _k ∈ Finset.range N_cs, ((8 ^ 7 * N_cs : ℕ) : ℝ) / (2 : ℝ) ^ B_cs := Finset.sum_le_sum hterm
        _ = (N_cs : ℝ) * (((8 ^ 7 * N_cs : ℕ) : ℝ) / (2 : ℝ) ^ B_cs) := by simp [Finset.sum_const, nsmul_eq_mul]
    refine hsum1.trans ?_
    have hsq : ((N_cs : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (b + 9) := by exact_mod_cast nat_twenty_add_sq_le_pow b
    have hrhs : (2 : ℝ) ^ (-(b : ℝ)) / 64 = (2 : ℝ) ^ (b + 34) / (2 : ℝ) ^ B_cs := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      dsimp only [B_cs]
      have h1 : (2 : ℝ) ^ (2 * b + 40) = (2 : ℝ) ^ (b + 34) * ((2 : ℝ) ^ b * 64) := by
        rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
      rw [h1]; field_simp
    rw [hrhs]
    have hlhs : (N_cs : ℝ) * (((8 ^ 7 * N_cs : ℕ) : ℝ) / (2 : ℝ) ^ B_cs) =
        ((2 : ℝ) ^ 21 * (N_cs : ℝ) ^ 2) / (2 : ℝ) ^ B_cs := by
      push_cast; ring
    rw [hlhs]
    refine div_le_div_of_nonneg_right ?_ h2Bcs.le
    calc (2 : ℝ) ^ 21 * (N_cs : ℝ) ^ 2 ≤ (2 : ℝ) ^ 21 * (2 : ℝ) ^ (b + 9) := by gcongr
      _ = (2 : ℝ) ^ (b + 30) := by rw [← pow_add]; congr 1; omega
      _ ≤ (2 : ℝ) ^ (b + 34) := pow_le_pow_right₀ (by norm_num) (by omega)
  have htri4 : ∀ {a' b' c' d' e1 e2 e3 : ℝ},
      |a' - b'| ≤ e1 → |c' - b'| ≤ e2 → |d' - c'| ≤ e3 → |a' - d'| ≤ e1 + e2 + e3 := by
    intro a' b' c' d' e1 e2 e3 h1 h2 h3
    calc |a' - d'| = |(a' - b') + ((b' - c') + (c' - d'))| := by ring_nf
      _ ≤ |a' - b'| + |(b' - c') + (c' - d')| := abs_add_le _ _
      _ ≤ |a' - b'| + (|b' - c'| + |c' - d'|) := by linarith [abs_add_le (b' - c') (c' - d')]
      _ = |a' - b'| + |c' - b'| + |d' - c'| := by rw [abs_sub_comm b' c', abs_sub_comm c' d']; ring
      _ ≤ e1 + e2 + e3 := by linarith
  have hb_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(b : ℝ)) := by positivity
  constructor
  · exact (htri4 (hsum_fp_err (fun k => k % 2 = 0)) hcos_tay hcos_per).trans (by linarith)
  · exact (htri4 (hsum_fp_err (fun k => k % 2 = 1)) hsin_tay hsin_per).trans (by linarith)

/-- **Exact Fixed-Point `R_z(θ)` Approximation Theorem (`rzApproxFixed_err`):**
    For EVERY exact rational `θ : RatPair` and precision `b : ℕ`, our pure-integer fixed-point
    computation `rzApproxFixed θ b` approximates `cos(θ)` and `sin(θ)` within `(2^(-b)) / 8`! -/
theorem rzApproxFixed_err (θ : RatPair) (b : ℕ) :
    let cs := rzApproxFixed θ b
    let B_cs := 2 * b + 40
    |(cs.1 : ℝ) / (2 : ℝ) ^ B_cs - Real.cos θ.toReal| ≤ (2 : ℝ) ^ (-(b : ℝ)) / 8 ∧
    |(cs.2 : ℝ) / (2 : ℝ) ^ B_cs - Real.sin θ.toReal| ≤ (2 : ℝ) ^ (-(b : ℝ)) / 8 := by
  intro cs B_cs
  obtain ⟨hden_ne, hθ₀_le7, hθ_red_err⟩ :=
    rzApproxFixed_reduction_aux θ b (piApproxFixed (b + (Nat.clog 2 (θ.num.natAbs + 1) + 4) + 10))
      (piApproxFixed_err _)
  obtain ⟨hcs1, hcs2⟩ := rzApproxFixed_eq_sums θ b hden_ne
  obtain ⟨h1, h2⟩ := rzApproxFixed_taylor_aux θ b _ _ hθ₀_le7 hθ_red_err
  exact ⟨hcs1.symm ▸ h1, hcs2.symm ▸ h2⟩

/-- **Pure-Integer `FiniteEntryMat` Entrywise Approximation of `rzMat θ.toReal` (`BITS`):**
    `decodeFiniteMat 1 b (rzFiniteEntryMat θ b)` approximates `(rzMat θ.toReal).submatrix q1Equiv q1Equiv`
    entrywise within `2^(-b)` for EVERY rational `θ : RatPair` and precision `b : ℕ`! -/
theorem rzFiniteEntryMat_approx (θ : RatPair) (b : ℕ) (x y : QubitVec 1) :
    ‖decodeFiniteMat 1 b (rzFiniteEntryMat θ b) x y -
      (rzMat θ.toReal).submatrix q1Equiv q1Equiv x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := by
  have herr := rzApproxFixed_err θ b
  set cs := rzApproxFixed θ b
  have hrc := roundToNearest_err cs.1 b
  have hrs := roundToNearest_err cs.2 b
  set c_b : ℤ := (cs.1 + ((2 ^ (b + 39) : ℕ) : ℤ)) / ((2 ^ (b + 40) : ℕ) : ℤ)
  set s_b : ℤ := (cs.2 + ((2 ^ (b + 39) : ℕ) : ℤ)) / ((2 ^ (b + 40) : ℕ) : ℤ)
  have hc_tot : |dyadic b c_b - Real.cos θ.toReal| ≤ (5 / 8 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
    unfold dyadic
    have htri : |(c_b : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - Real.cos θ.toReal| ≤
        |(c_b : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - (cs.1 : ℝ) / (2 : ℝ) ^ (2 * b + 40)| +
        |(cs.1 : ℝ) / (2 : ℝ) ^ (2 * b + 40) - Real.cos θ.toReal| := by
      calc |_ - _| = |(_ - _) + (_ - _)| := by ring_nf
        _ ≤ |_| + |_| := abs_add_le _ _
    linarith [htri, hrc, herr.1]
  have hs_tot : |dyadic b s_b - Real.sin θ.toReal| ≤ (5 / 8 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
    unfold dyadic
    have htri : |(s_b : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - Real.sin θ.toReal| ≤
        |(s_b : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - (cs.2 : ℝ) / (2 : ℝ) ^ (2 * b + 40)| +
        |(cs.2 : ℝ) / (2 : ℝ) ^ (2 * b + 40) - Real.sin θ.toReal| := by
      calc |_ - _| = |(_ - _) + (_ - _)| := by ring_nf
        _ ≤ |_| + |_| := abs_add_le _ _
    linarith [htri, hrs, herr.2]
  have hnorm_pair : ∀ (dr di : ℝ), |dr| ≤ (5 / 8 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) →
      |di| ≤ (5 / 8 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) →
      ‖(⟨dr, di⟩ : ℂ)‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := by
    intro dr di hdr hdi
    have hsq : ‖(⟨dr, di⟩ : ℂ)‖ ^ 2 ≤ ((2 : ℝ) ^ (-(b : ℝ))) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      have h1 : dr * dr ≤ ((5 / 8 : ℝ) * (2 : ℝ) ^ (-(b : ℝ))) ^ 2 := by
        rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdr 2
      have h2 : di * di ≤ ((5 / 8 : ℝ) * (2 : ℝ) ^ (-(b : ℝ))) ^ 2 := by
        rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdi 2
      have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ (-(b : ℝ))) ^ 2 := by positivity
      nlinarith
    nlinarith [norm_nonneg (⟨dr, di⟩ : ℂ), show (0 : ℝ) < (2 : ℝ) ^ (-(b : ℝ)) by positivity]
  by_cases hxy : x = y
  · subst hxy
    have hq0 : x 0 = 0 ∨ x 0 = 1 := by generalize hx : x 0 = v; fin_cases v <;> simp
    rcases hq0 with h0 | h1
    · have hsub : (rzMat θ.toReal).submatrix q1Equiv q1Equiv x x = Complex.exp (-Complex.I * (θ.toReal : ℂ)) := by
        simp [rzMat, q1Equiv, h0]
      have hdec : decodeFiniteMat 1 b (rzFiniteEntryMat θ b) x x = ⟨dyadic b c_b, -dyadic b s_b⟩ := by
        unfold decodeFiniteMat decodeFiniteEntry rzFiniteEntryMat
        simp only [Matrix.of_apply, ↓reduceIte, h0]
        change (⟨dyadic b c_b, dyadic b (-s_b)⟩ : ℂ) = ⟨dyadic b c_b, -dyadic b s_b⟩
        simp [dyadic]
      rw [hdec, hsub]
      have hexp : Complex.exp (-Complex.I * (θ.toReal : ℂ)) = ⟨Real.cos θ.toReal, -Real.sin θ.toReal⟩ := by
        have hrew : -Complex.I * (θ.toReal : ℂ) = ((-θ.toReal : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]; ring
        · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hexp]
      have hdiff : (⟨dyadic b c_b, -dyadic b s_b⟩ : ℂ) - ⟨Real.cos θ.toReal, -Real.sin θ.toReal⟩ =
          ⟨dyadic b c_b - Real.cos θ.toReal, -(dyadic b s_b - Real.sin θ.toReal)⟩ := by
        apply Complex.ext <;> simp [sub_eq_add_neg, add_comm]
      rw [hdiff]
      exact hnorm_pair _ _ hc_tot (by rwa [abs_neg])
    · have hne0 : x 0 ≠ 0 := by rw [h1]; decide
      have hsub : (rzMat θ.toReal).submatrix q1Equiv q1Equiv x x = Complex.exp (Complex.I * (θ.toReal : ℂ)) := by
        simp [rzMat, q1Equiv, h1]
      have hdec : decodeFiniteMat 1 b (rzFiniteEntryMat θ b) x x = ⟨dyadic b c_b, dyadic b s_b⟩ := by
        unfold decodeFiniteMat decodeFiniteEntry rzFiniteEntryMat
        simp only [Matrix.of_apply, ↓reduceIte, hne0]
        rfl
      rw [hdec, hsub]
      have hexp : Complex.exp (Complex.I * (θ.toReal : ℂ)) = ⟨Real.cos θ.toReal, Real.sin θ.toReal⟩ := by
        rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]; ring
        · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hexp]
      have hdiff : (⟨dyadic b c_b, dyadic b s_b⟩ : ℂ) - ⟨Real.cos θ.toReal, Real.sin θ.toReal⟩ =
          ⟨dyadic b c_b - Real.cos θ.toReal, dyadic b s_b - Real.sin θ.toReal⟩ := by
        apply Complex.ext <;> simp
      rw [hdiff]
      exact hnorm_pair _ _ hc_tot hs_tot
  · have hqne : q1Equiv x ≠ q1Equiv y := fun h => hxy (q1Equiv.injective h)
    have hsub : (rzMat θ.toReal).submatrix q1Equiv q1Equiv x y = 0 := by
      simp [rzMat, Matrix.diagonal_apply_ne _ hqne]
    have hdec : decodeFiniteMat 1 b (rzFiniteEntryMat θ b) x y = 0 := by
      unfold decodeFiniteMat decodeFiniteEntry rzFiniteEntryMat
      simp only [Matrix.of_apply, hxy, ↓reduceIte, dyadic, Int.cast_zero, zero_mul]
      apply Complex.ext <;> simp
    rw [hdec, hsub, sub_zero, norm_zero]
    positivity

/-- Uniform deterministic finite-input single-qubit Clifford+T synthesizer contract (`BITS`):
    maps `(p, U_hat : FiniteEntryMat 1 (entryBits p))` **deterministically** (ZERO `.choose`)
    to a concrete `List (CliffordTGate 1)` with uniform polynomial gate length and spectral
    error `≤ 2^(-p)` for EVERY compatible exact 1-qubit unitary `U ∈ U(2)`! -/
structure UniformFiniteSynth1 where
  entryBits : ℕ → ℕ
  gateCount : ℕ → ℕ
  constC : ℝ
  polyDeg : ℕ
  constC_pos : 0 < constC
  entryBits_poly : ∀ p : ℕ, 1 ≤ p → (entryBits p : ℝ) ≤ constC * (p : ℝ) ^ polyDeg
  gateCount_poly : ∀ p : ℕ, 1 ≤ p → (gateCount p : ℝ) ≤ constC * (p : ℝ) ^ polyDeg
  synth : (p : ℕ) → FiniteEntryMat 1 (entryBits p) → List (CliffordTGate 1)
  synth_length_le : ∀ (p : ℕ) (_hp : 1 ≤ p) (U_hat : FiniteEntryMat 1 (entryBits p)),
    (synth p U_hat).length ≤ gateCount p
  synth_approx : ∀ (p : ℕ) (_hp : 1 ≤ p) (U_hat : FiniteEntryMat 1 (entryBits p))
    (U : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ),
    U ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ →
    (∀ x y, ‖decodeFiniteMat 1 (entryBits p) U_hat x y - U x y‖ ≤ (2 : ℝ) ^ (-(entryBits p : ℝ))) →
    ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (synth p U_hat) - U‖ ≤
      (2 : ℝ) ^ (-(p : ℝ))

/-- Canonical `UniformFiniteSynth1` directly backed by the certified finite-input Solovay–Kitaev
    compiler `WUP.Foundations.finiteSynth` (ZERO `.choose`!). -/
noncomputable def uniformFiniteSynth1_of_finiteSK : UniformFiniteSynth1 where
  entryBits := fun p => finiteEntryBits 1 p
  gateCount := fun p => finiteGateCount 1 p
  constC := finiteConstC * (2 : ℝ) ^ finitePolyDeg
  polyDeg := finitePolyDeg
  constC_pos := mul_pos finiteConstC_pos (by positivity)
  entryBits_poly := fun p hp => by
    have h := finiteEntryBits_linear 1 p hp
    simp only [pow_one] at h
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hpp : (p : ℝ) ≤ (p : ℝ) ^ finitePolyDeg := by
      calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℝ) ^ finitePolyDeg := pow_le_pow_right₀ hp1 (by dsimp only [finitePolyDeg]; omega)
    have hmul : finiteConstC * (2 : ℝ) ^ finitePolyDeg * (p : ℝ) ≤
        finiteConstC * (2 : ℝ) ^ finitePolyDeg * (p : ℝ) ^ finitePolyDeg :=
      mul_le_mul_of_nonneg_left hpp (mul_nonneg finiteConstC_pos.le (by positivity))
    exact (h.trans hmul).trans_eq (by ring)
  gateCount_poly := fun p hp => by
    have h := finiteGateCount_poly 1 p hp
    simpa [pow_one, mul_assoc] using h
  synth := fun p U_hat => finiteSynth 1 p U_hat
  synth_length_le := fun p hp U_hat => (finiteSynth_uniform_spec 1 p hp U_hat).1
  synth_approx := fun p hp U_hat U hU happrox =>
    (finiteSynth_uniform_spec 1 p hp U_hat).2.2.2.2 U hU happrox

/-- Deterministic first non-identity support index of a Pauli string `P : PauliString q` (if any). -/
def firstSupportQubit : {q : ℕ} → PauliString q → Option (Fin q)
  | 0, _ => none
  | q + 1, P =>
      if P 0 ≠ .I then some 0
      else (firstSupportQubit (fun i : Fin q => P i.succ)).map Fin.succ

lemma firstSupportQubit_spec :
    ∀ {q : ℕ} (P : PauliString q),
      (∀ p₀, firstSupportQubit P = some p₀ → P p₀ ≠ .I) ∧
      (firstSupportQubit P = none → P = pauliId q)
  | 0, P => ⟨fun _ h => by simp [firstSupportQubit] at h, fun _ => funext fun i => Fin.elim0 i⟩
  | q + 1, P => by
      dsimp only [firstSupportQubit]
      by_cases h0 : P 0 ≠ .I
      · rw [ite_eq_left h0]
        exact ⟨fun p₀ hp => by cases hp; exact h0, fun h => by cases h⟩
      · rw [ite_eq_right h0]
        have hP0 : P 0 = .I := not_ne_iff.mp h0
        have ih := firstSupportQubit_spec (fun i : Fin q => P i.succ)
        constructor
        · intro p₀ hp
          rcases Option.map_eq_some_iff.mp hp with ⟨p', hp', rfl⟩
          exact ih.1 p' hp'
        · intro hnone
          have htail : firstSupportQubit (fun i : Fin q => P i.succ) = none := by
            cases h : firstSupportQubit (fun i : Fin q => P i.succ) with
            | none => rfl
            | some p' => rw [h] at hnone; cases hnone
          have hPt := ih.2 htail
          funext i
          refine Fin.cases hP0 (fun j => ?_) i
          exact congrFun hPt j

/-- **100% Deterministic Single-Pauli Exponential Clifford+T Word (`detPauliExpWord`):**
    Computes `w_rz := synth.synth p (rzFiniteEntryMat θ (synth.entryBits p))` from the pure-integer
    rational angle `θ : RatPair` (ZERO `.choose`, ZERO `Real.pi` oracle!) and wraps it with the
    exact Clifford basis change and CNOT parity ladder (`≤ 8 * q + synth.gateCount p` gates). -/
def detPauliExpWord (synth : UniformFiniteSynth1) {q : ℕ} (P : PauliString q)
    (θ : RatPair) (p : ℕ) : List (CliffordTGate q) :=
  match firstSupportQubit P with
  | none => []
  | some p₀ =>
      let wC := pauliBasisWord P ++ cnotLadderWord P p₀
      let w_rz := synth.synth p (rzFiniteEntryMat θ (synth.entryBits p))
      wC ++ liftCliffordTWord p₀ w_rz ++ cliffordTInvWord wC

lemma detPauliExpWord_spec (synth : UniformFiniteSynth1) {q : ℕ} (P : PauliString q)
    (θ : RatPair) (p : ℕ) (hp : 1 ≤ p) :
    let w := detPauliExpWord synth P θ p
    w.length ≤ 8 * q + synth.gateCount p ∧
    ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w -
        unitaryEvol (θ.toReal • pauliHerm P) 1‖ ≤ (2 : ℝ) ^ (-(p : ℝ)) := by
  intro w
  dsimp only [w, detPauliExpWord]
  cases hsupp : firstSupportQubit P with
  | none =>
      have hId : P = pauliId q := (firstSupportQubit_spec P).2 hsupp
      subst hId
      refine ⟨Nat.zero_le _, -θ.toReal, ?_⟩
      have hmat : unitaryEvol (θ.toReal • pauliHerm (pauliId q)) 1 =
          Complex.exp (Complex.I * (-θ.toReal : ℂ)) • (1 : Matrix (QubitVec q) (QubitVec q) ℂ) := by
        rw [unitaryEvol_pauliHerm_eq_cos_sin]
        have hI : pauliMat (pauliId q) = 1 := pauliMat_pauliId q
        rw [hI, ← sub_smul]
        congr 1
        have hrew : Complex.I * (-θ.toReal : ℂ) = ((-θ.toReal : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.exp_mul_I]
        apply Complex.ext <;> simp
      rw [hmat, evalCliffordTWord]
      have hcast : ((-θ.toReal : ℝ) : ℂ) = -(θ.toReal : ℂ) := by push_cast; ring
      rw [hcast, sub_self, norm_zero]
      positivity
  | some p₀ =>
      have hp₀ : P p₀ ≠ .I := (firstSupportQubit_spec P).1 p₀ hsupp
      let wC := pauliBasisWord P ++ cnotLadderWord P p₀
      let w_rz := synth.synth p (rzFiniteEntryMat θ (synth.entryBits p))
      have hlenC : wC.length ≤ 4 * q := by
        dsimp only [wC]
        rw [List.length_append]
        have h1 := pauliBasisWord_length P
        have h2 := cnotLadderWord_length P p₀
        omega
      have hlen_rz : w_rz.length ≤ synth.gateCount p := synth.synth_length_le p hp _
      have hlen_tot : (wC ++ liftCliffordTWord p₀ w_rz ++ cliffordTInvWord wC).length ≤
          8 * q + synth.gateCount p := by
        rw [List.length_append, List.length_append, liftCliffordTWord_length, cliffordTInvWord_length]
        omega
      -- Apply `synth.synth_approx` to `(rzMat θ.toReal).submatrix q1Equiv q1Equiv`
      let U1 : Matrix (QubitVec 1) (QubitVec 1) ℂ := (rzMat θ.toReal).submatrix q1Equiv q1Equiv
      have hU1_mem : U1 ∈ Matrix.unitaryGroup (QubitVec 1) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]
        ext x y
        change ∑ k : QubitVec 1, rzMat θ.toReal (q1Equiv x) (q1Equiv k) *
              star (rzMat θ.toReal (q1Equiv y) (q1Equiv k)) = if x = y then 1 else 0
        have hsum : ∑ k : QubitVec 1, rzMat θ.toReal (q1Equiv x) (q1Equiv k) *
              star (rzMat θ.toReal (q1Equiv y) (q1Equiv k)) =
            ∑ b : Qubit, rzMat θ.toReal (q1Equiv x) b * star (rzMat θ.toReal (q1Equiv y) b) :=
          Equiv.sum_comp q1Equiv (fun b => rzMat θ.toReal (q1Equiv x) b * star (rzMat θ.toReal (q1Equiv y) b))
        rw [hsum]
        have hrzU : rzMat θ.toReal * (rzMat θ.toReal)ᴴ = 1 := by
          ext a b
          fin_cases a <;> fin_cases b <;>
            simp [rzMat, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_conj, ← Complex.exp_add]
        have hpt := congrFun₂ hrzU (q1Equiv x) (q1Equiv y)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, q1Equiv.injective.eq_iff] using hpt
      obtain ⟨φ, hφ⟩ := synth.synth_approx p hp (rzFiniteEntryMat θ (synth.entryBits p)) U1 hU1_mem
        (rzFiniteEntryMat_approx θ (synth.entryBits p))
      refine ⟨hlen_tot, φ, ?_⟩
      have hexact2 := (pauli_rotation_exact_clifford_rz P p₀ hp₀ θ.toReal).2
      rw [evalCliffordTWord_inv] at hexact2
      have heval_w : evalCliffordTWord (wC ++ liftCliffordTWord p₀ w_rz ++ cliffordTInvWord wC) =
          evalCliffordTWord wC * evalCliffordTWord (liftCliffordTWord p₀ w_rz) * (evalCliffordTWord wC)ᴴ := by
        rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_inv]
      have hlift_eq : evalCliffordTWord (liftCliffordTWord p₀ w_rz) =
          liftSingleQubitGate p₀ ((evalCliffordTWord w_rz).submatrix q1Equiv.symm q1Equiv.symm) :=
        evalCliffordTWord_lift p₀ w_rz
      have hdiff_mat : Complex.exp (Complex.I * (φ : ℂ)) •
            evalCliffordTWord (wC ++ liftCliffordTWord p₀ w_rz ++ cliffordTInvWord wC) -
          unitaryEvol (θ.toReal • pauliHerm P) 1 =
          evalCliffordTWord wC *
            liftSingleQubitGate p₀
              ((Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_rz - U1).submatrix
                q1Equiv.symm q1Equiv.symm) *
            (evalCliffordTWord wC)ᴴ := by
        rw [heval_w, hexact2, hlift_eq]
        have hrz_sub : U1.submatrix q1Equiv.symm q1Equiv.symm = rzMat θ.toReal := by
          ext a b; simp [U1, q1Equiv]
        have hlin_lift : ∀ A B : Matrix Qubit Qubit ℂ,
            liftSingleQubitGate p₀ (A - B) = liftSingleQubitGate p₀ A - liftSingleQubitGate p₀ B := fun A B => by
          ext x y
          simp only [Matrix.sub_apply, liftSingleQubitGate]
          split_ifs <;> simp
        have hsmul_lift : ∀ (c : ℂ) (A : Matrix Qubit Qubit ℂ),
            liftSingleQubitGate p₀ (c • A) = c • liftSingleQubitGate p₀ A := fun c A => by
          ext x y
          simp only [Matrix.smul_apply, smul_eq_mul, liftSingleQubitGate]
          split_ifs <;> simp
        have hsub_sub : (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_rz - U1).submatrix
              q1Equiv.symm q1Equiv.symm =
            Complex.exp (Complex.I * (φ : ℂ)) • ((evalCliffordTWord w_rz).submatrix q1Equiv.symm q1Equiv.symm) -
            rzMat θ.toReal := by
          rw [← hrz_sub]; ext a b; simp
        rw [hsub_sub, hlin_lift, hsmul_lift, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hdiff_mat]
      have hUc1 : ‖evalCliffordTWord wC‖ ≤ 1 := unitary_l2_opNorm_le_one (evalCliffordTWord_mem_unitary wC)
      have hUc2 : ‖(evalCliffordTWord wC)ᴴ‖ ≤ 1 := by
        have hmem : (evalCliffordTWord wC)ᴴ ∈ Matrix.unitaryGroup (QubitVec q) ℂ := by
          rw [← evalCliffordTWord_inv]; exact evalCliffordTWord_mem_unitary _
        exact unitary_l2_opNorm_le_one hmem
      have hsub_norm : ‖(Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_rz - U1).submatrix
            q1Equiv.symm q1Equiv.symm‖ ≤ ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_rz - U1‖ := by
        set A := Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_rz - U1
        rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
        let y : EuclideanSpace ℂ (QubitVec 1) := WithLp.toLp 2 fun z => x.ofLp (q1Equiv z)
        have hny : ‖y‖ = ‖x‖ := by
          have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            exact Equiv.sum_comp q1Equiv (fun b => ‖x.ofLp b‖ ^ 2)
          nlinarith [norm_nonneg y, norm_nonneg x]
        have hmv : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A.submatrix q1Equiv.symm q1Equiv.symm) x‖ =
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A y‖ := by
          have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A.submatrix q1Equiv.symm q1Equiv.symm) x‖ ^ 2 =
              ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A y‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            rw [← Equiv.sum_comp q1Equiv (fun b => ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (A.submatrix q1Equiv.symm q1Equiv.symm) x).ofLp b‖ ^ 2)]
            refine Finset.sum_congr rfl fun z _ => ?_
            congr 2
            simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, y]
            rw [← Equiv.sum_comp q1Equiv (fun b => A (q1Equiv.symm (q1Equiv z)) (q1Equiv.symm b) * x.ofLp b)]
            refine Finset.sum_congr rfl fun w' _ => by simp
          nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (A.submatrix q1Equiv.symm q1Equiv.symm) x),
            norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A y)]
        change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A.submatrix q1Equiv.symm q1Equiv.symm) x‖ ≤ ‖A‖ * ‖x‖
        rw [hmv, ← hny]
        have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) A) y
        rwa [Matrix.l2_opNorm_def]
      set M_lift := liftSingleQubitGate p₀
        ((Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_rz - U1).submatrix
          q1Equiv.symm q1Equiv.symm)
      calc ‖evalCliffordTWord wC * M_lift * (evalCliffordTWord wC)ᴴ‖
          ≤ ‖evalCliffordTWord wC * M_lift‖ * ‖(evalCliffordTWord wC)ᴴ‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ (‖evalCliffordTWord wC‖ * ‖M_lift‖) * ‖(evalCliffordTWord wC)ᴴ‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (1 * ‖M_lift‖) * 1 := by
            have h1 := mul_le_mul_of_nonneg_right hUc1 (norm_nonneg M_lift)
            exact mul_le_mul h1 hUc2 (norm_nonneg _) (by positivity)
        _ = ‖M_lift‖ := by ring
        _ ≤ ‖(Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_rz - U1).submatrix
              q1Equiv.symm q1Equiv.symm‖ := liftSingleQubitGate_opNorm_le p₀ _
        _ ≤ ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_rz - U1‖ := hsub_norm
        _ ≤ (2 : ℝ) ^ (-(p : ℝ)) := hφ

/-- Deterministic concatenation of `s'` Pauli exponential words for one first-order Trotter slice. -/
def detPauliSliceWord (synth : UniformFiniteSynth1) {q : ℕ} :
    {s' : ℕ} → (Fin s' → PauliString q) → (Fin s' → RatPair) → (R p : ℕ) → List (CliffordTGate q)
  | 0, _, _, _, _ => []
  | s' + 1, P, c, R, p =>
      detPauliExpWord synth (P (Fin.last s')) ((c (Fin.last s')).divSafe (RatPair.ofNat R)) p ++
      detPauliSliceWord synth (fun j => P j.castSucc) (fun j => c j.castSucc) R p

/-- **100% Deterministic Pauli-Pulse Clifford+T Compiler (`detPauliPulseWord`, `BITS`):**
    Computes `R` first-order Trotter slices using ONLY `synth.synth` on pure-integer
    `rzFiniteEntryMat` approximations of exact rational angles `c_j / R` (ZERO `.choose`!). -/
def detPauliPulseWord (synth : UniformFiniteSynth1) {q s' : ℕ}
    (P : Fin s' → PauliString q) (c : Fin s' → RatPair) (R p : ℕ) : List (CliffordTGate q) :=
  repeatCliffordTWord R (detPauliSliceWord synth P c R p)

private lemma unitaryEvol_smul_div_eq {q : ℕ} (P : PauliString q) (c r : ℝ) :
    unitaryEvol ((c / r) • pauliHerm P) 1 = unitaryEvol (c • pauliHerm P) (1 / r) := by
  unfold unitaryEvol; congr 1
  ext a b
  simp only [Matrix.smul_apply, HermitianMat.mat_smul, pauliHerm_mat, Complex.real_smul,
    Complex.ofReal_one, Complex.ofReal_div, mul_one, smul_eq_mul]
  ring

private lemma detPauliSliceWord_spec (synth : UniformFiniteSynth1) {q : ℕ} :
    ∀ {s' : ℕ} (P : Fin s' → PauliString q) (c : Fin s' → RatPair) (R p : ℕ)
      (_hR : 1 ≤ R) (_hp : 1 ≤ p),
      (detPauliSliceWord synth P c R p).length ≤ s' * (8 * q + synth.gateCount p) ∧
      ∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (detPauliSliceWord synth P c R p) -
          BlockEncoding.matFinProd s' (fun j => unitaryEvol ((c j).toReal • pauliHerm (P j)) (1 / (R : ℝ)))‖ ≤
          (s' : ℝ) * (2 : ℝ) ^ (-(p : ℝ))
  | 0, _, _, _, _, _, _ =>
      ⟨Nat.zero_le _, 0, by simp [detPauliSliceWord, evalCliffordTWord, BlockEncoding.matFinProd]⟩
  | s' + 1, P, c, R, p, hR, hp => by
      obtain ⟨hlen_r, φ_r, herr_r⟩ := detPauliSliceWord_spec synth
        (fun j => P j.castSucc) (fun j => c j.castSucc) R p hR hp
      obtain ⟨hlen_l, φ_l, herr_l⟩ := detPauliExpWord_spec synth
        (P (Fin.last s')) ((c (Fin.last s')).divSafe (RatPair.ofNat R)) p hp
      have hRne : (RatPair.ofNat R).num ≠ 0 := by simp [RatPair.ofNat]; omega
      have hdiv : ((c (Fin.last s')).divSafe (RatPair.ofNat R)).toReal = (c (Fin.last s')).toReal / (R : ℝ) := by
        rw [RatPair.toReal_divSafe _ _ hRne, RatPair.toReal_ofNat]
      rw [hdiv, unitaryEvol_smul_div_eq] at herr_l
      refine ⟨?_, φ_l + φ_r, ?_⟩
      · dsimp only [detPauliSliceWord]
        rw [List.length_append]
        have hmul : (s' + 1) * (8 * q + synth.gateCount p) =
            (8 * q + synth.gateCount p) + s' * (8 * q + synth.gateCount p) := by ring
        omega
      · dsimp only [detPauliSliceWord, BlockEncoding.matFinProd]
        rw [evalCliffordTWord_append]
        set wL := detPauliExpWord synth (P (Fin.last s')) ((c (Fin.last s')).divSafe (RatPair.ofNat R)) p
        set wR := detPauliSliceWord synth (fun j => P j.castSucc) (fun j => c j.castSucc) R p
        set UL := unitaryEvol ((c (Fin.last s')).toReal • pauliHerm (P (Fin.last s'))) (1 / (R : ℝ))
        set UR := BlockEncoding.matFinProd s' (fun j => unitaryEvol ((c j.castSucc).toReal • pauliHerm (P j.castSucc)) (1 / (R : ℝ)))
        have hphase : Complex.exp (Complex.I * ((φ_l + φ_r : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (φ_l : ℂ)) * Complex.exp (Complex.I * (φ_r : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hsplit : Complex.exp (Complex.I * ((φ_l + φ_r : ℝ) : ℂ)) • (evalCliffordTWord wL * evalCliffordTWord wR) -
            UL * UR =
            (Complex.exp (Complex.I * (φ_l : ℂ)) • evalCliffordTWord wL - UL) *
              (Complex.exp (Complex.I * (φ_r : ℂ)) • evalCliffordTWord wR) +
            UL * (Complex.exp (Complex.I * (φ_r : ℂ)) • evalCliffordTWord wR - UR) := by
          rw [hphase, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; abel
        rw [hsplit]
        have hnormR : ‖Complex.exp (Complex.I * (φ_r : ℂ)) • evalCliffordTWord wR‖ ≤ 1 := by
          rw [norm_smul]
          have hre : (Complex.I * (φ_r : ℂ)).re = 0 := by simp
          rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]
          exact unitary_l2_opNorm_le_one (evalCliffordTWord_mem_unitary wR)
        have hnormL : ‖UL‖ ≤ 1 := unitary_l2_opNorm_le_one (unitaryEvol_unitary _ _)
        calc ‖_ + _‖
            ≤ ‖(Complex.exp (Complex.I * (φ_l : ℂ)) • evalCliffordTWord wL - UL) *
                (Complex.exp (Complex.I * (φ_r : ℂ)) • evalCliffordTWord wR)‖ +
              ‖UL * (Complex.exp (Complex.I * (φ_r : ℂ)) • evalCliffordTWord wR - UR)‖ :=
              norm_add_le _ _
          _ ≤ ‖Complex.exp (Complex.I * (φ_l : ℂ)) • evalCliffordTWord wL - UL‖ *
                ‖Complex.exp (Complex.I * (φ_r : ℂ)) • evalCliffordTWord wR‖ +
              ‖UL‖ * ‖Complex.exp (Complex.I * (φ_r : ℂ)) • evalCliffordTWord wR - UR‖ :=
              add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
          _ ≤ (2 : ℝ) ^ (-(p : ℝ)) * 1 + 1 * ((s' : ℝ) * (2 : ℝ) ^ (-(p : ℝ))) :=
              add_le_add (mul_le_mul herr_l hnormR (norm_nonneg _) (by positivity))
                (mul_le_mul hnormL herr_r (norm_nonneg _) zero_le_one)
          _ = ((s' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) := by push_cast; ring

private lemma phase_smul_unitary_mem {q : ℕ} (φ : ℝ) {U : Matrix (QubitVec q) (QubitVec q) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (QubitVec q) ℂ) :
    Complex.exp (Complex.I * (φ : ℂ)) • U ∈ Matrix.unitaryGroup (QubitVec q) ℂ := by
  have hw_u : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hw_u]
  have h1 : star (Complex.exp (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf; simp
  rw [h1, one_smul]

private lemma repeat_slice_trotter_norm {q s' : ℕ}
    (P : Fin s' → PauliString q) (c : Fin s' → ℝ)
    (w_tot w_sl : List (CliffordTGate q)) (R : ℕ) (hw_eq : w_tot = repeatCliffordTWord R w_sl)
    (hR : 1 ≤ R) (φ_sl : ℝ) {δ_sl α : ℝ}
    (herr_sl : ‖Complex.exp (Complex.I * (φ_sl : ℂ)) • evalCliffordTWord w_sl -
      BlockEncoding.matFinProd s' (fun j => unitaryEvol (c j • pauliHerm (P j)) (1 / (R : ℝ)))‖ ≤ δ_sl)
    (hD2 : (∑ j : Fin s', |c j|) ^ 2 / (2 * (R : ℝ)) ≤ α / 2)
    (hsyn : (R : ℝ) * δ_sl ≤ α / 2) :
    ‖Complex.exp (Complex.I * ((((R : ℝ) * φ_sl : ℝ) : ℂ))) • evalCliffordTWord w_tot -
      unitaryEvol (∑ j : Fin s', c j • pauliHerm (P j)) 1‖ ≤ α := by
  subst hw_eq
  set U_sl := BlockEncoding.matFinProd s' (fun j => unitaryEvol (c j • pauliHerm (P j)) (1 / (R : ℝ)))
  have hU_sl_u : U_sl ∈ Matrix.unitaryGroup (QubitVec q) ℂ :=
    BlockEncoding.matFinProd_unitary _ (fun j => unitaryEvol_unitary _ _)
  have hW_sl_u : Complex.exp (Complex.I * (φ_sl : ℂ)) • evalCliffordTWord w_sl ∈
      Matrix.unitaryGroup (QubitVec q) ℂ :=
    phase_smul_unitary_mem φ_sl (evalCliffordTWord_mem_unitary w_sl)
  have hrep : ‖(Complex.exp (Complex.I * (φ_sl : ℂ)) • evalCliffordTWord w_sl) ^ R - U_sl ^ R‖ ≤ α / 2 := by
    calc ‖_ ^ R - U_sl ^ R‖
        ≤ (R : ℝ) * ‖Complex.exp (Complex.I * (φ_sl : ℂ)) • evalCliffordTWord w_sl - U_sl‖ :=
          unitary_pow_sub_norm_le hW_sl_u hU_sl_u R
      _ ≤ (R : ℝ) * δ_sl := mul_le_mul_of_nonneg_left herr_sl (Nat.cast_nonneg R)
      _ ≤ α / 2 := hsyn
  have hpow_eq : (Complex.exp (Complex.I * (φ_sl : ℂ)) • evalCliffordTWord w_sl) ^ R =
      Complex.exp (Complex.I * ((((R : ℝ) * φ_sl : ℝ) : ℂ))) • evalCliffordTWord (repeatCliffordTWord R w_sl) := by
    rw [smul_pow, ← Complex.exp_nat_mul, evalCliffordTWord_repeat]
    congr 2; push_cast; ring
  have htrot : ‖U_sl ^ R - unitaryEvol (∑ j : Fin s', c j • pauliHerm (P j)) 1‖ ≤ α / 2 := by
    rw [norm_sub_rev]
    exact (first_order_trotter_pauli_bound hR P c).trans hD2
  calc ‖Complex.exp (Complex.I * ((((R : ℝ) * φ_sl : ℝ) : ℂ))) • evalCliffordTWord (repeatCliffordTWord R w_sl) -
        unitaryEvol (∑ j : Fin s', c j • pauliHerm (P j)) 1‖
      = ‖(Complex.exp (Complex.I * ((((R : ℝ) * φ_sl : ℝ) : ℂ))) • evalCliffordTWord (repeatCliffordTWord R w_sl) - U_sl ^ R) +
          (U_sl ^ R - unitaryEvol (∑ j : Fin s', c j • pauliHerm (P j)) 1)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖Complex.exp (Complex.I * ((((R : ℝ) * φ_sl : ℝ) : ℂ))) • evalCliffordTWord (repeatCliffordTWord R w_sl) - U_sl ^ R‖ +
        ‖U_sl ^ R - unitaryEvol (∑ j : Fin s', c j • pauliHerm (P j)) 1‖ := norm_add_le _ _
    _ ≤ α / 2 + α / 2 := by rw [← hpow_eq]; exact add_le_add hrep htrot
    _ = α := by ring

private lemma detPauliPulseWord_eq (synth : UniformFiniteSynth1) {q s' : ℕ}
    (P : Fin s' → PauliString q) (c : Fin s' → RatPair) (R p : ℕ) :
    detPauliPulseWord synth P c R p = repeatCliffordTWord R (detPauliSliceWord synth P c R p) := rfl

/-- Deterministic gate-count bound for `detPauliPulseWord`. -/
theorem detPauliPulseWord_length_le (synth : UniformFiniteSynth1) {q s' : ℕ}
    (P : Fin s' → PauliString q) (c : Fin s' → RatPair) (R p : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p) :
    (detPauliPulseWord synth P c R p).length ≤ R * s' * (8 * q + synth.gateCount p) := by
  rw [detPauliPulseWord_eq, repeatCliffordTWord_length, mul_assoc]
  exact Nat.mul_le_mul_left R (detPauliSliceWord_spec synth P c R p hR hp).1

/-- Deterministic operator-norm error bound for `detPauliPulseWord`. -/
theorem detPauliPulseWord_norm (synth : UniformFiniteSynth1) {q s' : ℕ}
    (P : Fin s' → PauliString q) (c : Fin s' → RatPair) (R p : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p)
    {α : ℝ} (hD2 : (∑ j : Fin s', |(c j).toReal|) ^ 2 / (2 * (R : ℝ)) ≤ α / 2)
    (hsyn : (R : ℝ) * (s' : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) ≤ α / 2) :
    ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (detPauliPulseWord synth P c R p) -
      unitaryEvol (∑ j : Fin s', (c j).toReal • pauliHerm (P j)) 1‖ ≤ α :=
  let ⟨φ_sl, herr_sl⟩ := (detPauliSliceWord_spec synth P c R p hR hp).2
  ⟨(R : ℝ) * φ_sl,
    repeat_slice_trotter_norm P (fun j => (c j).toReal)
      (detPauliPulseWord synth P c R p) (detPauliSliceWord synth P c R p)
      R (detPauliPulseWord_eq synth P c R p) hR φ_sl herr_sl hD2
      ((mul_assoc (R : ℝ) (s' : ℝ) ((2 : ℝ) ^ (-(p : ℝ)))) ▸ hsyn)⟩

/-- **Master Deterministic Pauli-Pulse Theorem (`detPauliPulseWord_spec`, `BITS`):**
    For any `q`-qubit Pauli-sum Hamiltonian `H = ∑_{j : Fin s'} (c j).toReal • pauliHerm (P j)`
    with exact rational coefficients `c : Fin s' → RatPair`, Trotter slice count `R ≥ 1`
    with `D^2 / (2 R) ≤ α / 2`, and synthesis precision `p ≥ 1` with `R * s' * 2^(-p) ≤ α / 2`,
    our deterministic word `w := detPauliPulseWord synth P c R p` (ZERO `.choose`!) satisfies:
    1. `w.length ≤ R * s' * (8 * q + synth.gateCount p)`,
    2. `∃ φ, ‖exp(i φ) • evalCliffordTWord w - unitaryEvol H 1‖ ≤ α`. -/
theorem detPauliPulseWord_spec (synth : UniformFiniteSynth1) {q s' : ℕ}
    (P : Fin s' → PauliString q) (c : Fin s' → RatPair) (R p : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p)
    {α : ℝ} (hD2 : (∑ j : Fin s', |(c j).toReal|) ^ 2 / (2 * (R : ℝ)) ≤ α / 2)
    (hsyn : (R : ℝ) * (s' : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) ≤ α / 2) :
    (detPauliPulseWord synth P c R p).length ≤ R * s' * (8 * q + synth.gateCount p) ∧
    ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (detPauliPulseWord synth P c R p) -
      unitaryEvol (∑ j : Fin s', (c j).toReal • pauliHerm (P j)) 1‖ ≤ α :=
  ⟨detPauliPulseWord_length_le synth P c R p hR hp,
   detPauliPulseWord_norm synth P c R p hR hp hD2 hsyn⟩

/-- **Deterministic Pauli-Pulse Born-Rule TV Bound (`detPauliPulseWord_tvDist`, `BITS`):**
    On EVERY mixed state `ρ : MState (QubitVec q)` and EVERY `POVM Y (QubitVec q)`, the
    deterministic compiled pulse `detPauliPulseWord synth P c R p` induces measurement statistics
    within total variation `≤ α` of the ideal pulse `unitaryEvol H 1`. -/
theorem detPauliPulseWord_tvDist (synth : UniformFiniteSynth1) {q s' : ℕ}
    (P : Fin s' → PauliString q) (c : Fin s' → RatPair) (R p : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p)
    {α : ℝ} (hD2 : (∑ j : Fin s', |(c j).toReal|) ^ 2 / (2 * (R : ℝ)) ≤ α / 2)
    (hsyn : (R : ℝ) * (s' : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) ≤ α / 2)
    {Y : Type} [Fintype Y] (M : POVM Y (QubitVec q)) (ρ : MState (QubitVec q)) :
    tvDist
      (M.measure (mstateConj (evalCliffordTWord (detPauliPulseWord synth P c R p))
        (evalCliffordTWord_mem_unitary _) ρ))
      (M.measure (mstateConj (unitaryEvol (∑ j : Fin s', (c j).toReal • pauliHerm (P j)) 1)
        (unitaryEvol_unitary _ 1) ρ)) ≤ α := by
  obtain ⟨_, φ, hspec⟩ := detPauliPulseWord_spec synth P c R p hR hp hD2 hsyn
  exact (povm_tvDist_le_opNorm_up_to_phase M (evalCliffordTWord_mem_unitary _)
    (unitaryEvol_unitary _ 1) φ ρ).trans hspec

end DeterministicRzAndPulse

end WUP.PauliTomography
