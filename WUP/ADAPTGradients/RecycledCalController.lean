import WUP.ADAPTGradients.RecycledCalCore
import WUP.ADAPTGradients.RecycledCalTrig

/-!
# Computable `RAMComp` Gradient Controller, Exact Specifications & Independent Per-Copy Sampling (`WUP.ADAPTGradients.RecycledCalController`)

Supporting module for `WUP.ADAPTGradients.RecycledCalAndL1` (**Items 09 + 10 + R6**):

1. **Section 1 (100% Computable `GradFiniteInput` & Executable `RAMComp` Controller — BEFORE `noncomputable section`):**
   - Finite-word `RAMBitModel.RatWord` input record `GradFiniteInput M B_tied w_in` representing
     all parameters `(λ, T, ε, β, κ, δ, β_{b, j})` (including non-dyadic rationals like `1/3`).
   - Exact zero-RAM-op helpers `ramMulTrunc`, `ramIntMulTrunc`, `ramTwoCompNeg`, `wireSignExtend`.
   - Exact early-exit check `ramCheckEarlyA` (`A ≤ 1`, exact on tie `A = 1`, `0` RAM ops).
   - Folded QPE phase & linear-time median `ramFoldedMedian` (reusing `RAMBitModel.ramRadixOrderStat`).
   - Exact Stage 1 stopping test `ramCheckStage1Stop` (`A * t̂ ≤ 1/4`, exact on tie `A * t̂ = 1/4`, `0` RAM ops).
   - Exact least odd amplification order `ramLeastOddAmp` (`r = ⌈(1/(4 t̂) - 1)/2⌉`, safe on `d = 0`, `0` RAM ops).
   - Computable rational scale & precision index `ramComputeClampedScaleAndY` (reusing
     `ramApproxCalibRatio` from `RecycledCalTrig` and `RAMBitModel.ramRatCmp` — **NO exact real `sin`**!,
     safe on ALL branches including failing calibration records, `0` RAM ops).
   - Computable clipping + tied row-sum post-processor `ramClipAndTiedOutput` (reusing
     `RAMBitModel.ramRatRoundToDyadic` and `RAMBitModel.ramRoundedLinearComb`!).
   - Zero-table dyadic time grid sampler `ramDyadicTimeGridSample` (reusing `RAMBitModel.ramUnifGridSample`,
     `0` RAM reads/writes, `m_grid` bit-ops).
2. **Section 2 (Exact Specifications, All-Branch Costs, Independent Copies & Bell-Parity Separation):**
   - Exactness, tie preservation, accuracy, and polynomial all-branch `totalOps` bounds for every
     controller routine above (including early stop and failing calibration records).
   - Exact independent-copy equivalence `independent_grid_copies_eq_iidSupply` and concrete 2-copy
     Bell-parity separation `shared_vs_independent_suffix_bell_separation` (`app_extensions.tex:241–245`).
-/

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: 100% Computable `GradFiniteInput` & Executable `RAMComp` Controller -/

section ComputableController

/-- Zero-cost wire sign-extension from `w₁ + 1` bits to `w₂ + 1` bits (copies the MSB). -/
def wireSignExtend (w₁ w₂ : ℕ) (x : BitWord (w₁ + 1)) : BitWord (w₂ + 1) := fun i =>
  if h : i.val < w₁ + 1 then x ⟨i.val, h⟩ else x (Fin.last w₁)

/-- Computable `W`-bit truncated unsigned multiply (`0` RAM accesses, `≤ 48 * W^2` bit ops). -/
def ramMulTrunc (W : ℕ) (a b : BitWord W) : RAMComp (BitWord W) :=
  (RAMComp.ramShiftAddMul W a b).bind fun p => RAMComp.pure (wireResizeWord W p)

/-- Computable `(W + 1)`-bit truncated signed multiply (`0` RAM accesses, `≤ 64 * (W + 1)^2` bit ops). -/
def ramIntMulTrunc (W : ℕ) (a b : BitWord (W + 1)) : RAMComp (BitWord (W + 1)) :=
  (RAMComp.ramIntMul (W + 1) a b).bind fun p => RAMComp.pure (wireResizeWord (W + 1) p)

/-- Computable `W`-bit two's-complement negation using public `RAMComp` primitives (`0` RAM ops,
    `6 * W` bit ops, `.val = (twoCompNeg W x).val` identically). -/
def ramTwoCompNeg (W : ℕ) (x : BitWord W) : RAMComp (BitWord W) :=
  (RAMComp.ramWordNot W x).bind fun nx =>
    (RAMComp.ramRippleAdd W nx (zeroWord W) true).bind fun r =>
      RAMComp.pure r.1

/-- Exact finite-word input record for Corollary L.1 (continuous-evolution tied gradients):
    every scalar parameter `(λ, T, ε, β, κ, δ)` and every tied-row coefficient `β_{b, j}` is
    supplied as a finite signed `(w_in + 1)`-bit `RAMBitModel.RatWord` (exact on non-dyadic
    rationals such as `1/3`, `1/100`, etc.). -/
structure GradFiniteInput (M B_tied w_in : ℕ) where
  lam_w      : RatWord (w_in + 1)
  T_w        : RatWord (w_in + 1)
  eps_w      : RatWord (w_in + 1)
  beta_w     : RatWord (w_in + 1)
  kappa_w    : RatWord (w_in + 1)
  delta_w    : RatWord (w_in + 1)
  beta_mat_w : Fin B_tied → Fin M → RatWord (w_in + 1)

/-- Unsigned word width for exact cross-multiplication of `2 * β * T * λ ≤ ε`. -/
def earlyCheckWidth (w_in : ℕ) : ℕ := 4 * (w_in + 1) + 4

/-- **Exact Early-Exit Check (`ramCheckEarlyA`, `A ≤ 1`, i.e. `2 * β * T * λ ≤ ε`):**
    exact unsigned cross-multiplication with ZERO rounding error (exact on the tie `A = 1`!),
    `0` RAM accesses, and `O(w_in^2)` bit-ops. -/
def ramCheckEarlyA {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in) : RAMComp Bool :=
  let W := earlyCheckWidth w_in
  let bNum := wireResizeWord W inp.beta_w.num
  let tNum := wireResizeWord W inp.T_w.num
  let lNum := wireResizeWord W inp.lam_w.num
  let eDen := wireResizeWord W inp.eps_w.den
  let eNum := wireResizeWord W inp.eps_w.num
  let bDen := wireResizeWord W inp.beta_w.den
  let tDen := wireResizeWord W inp.T_w.den
  let lDen := wireResizeWord W inp.lam_w.den
  (ramMulTrunc W bNum tNum).bind fun bt =>
    (ramMulTrunc W bt lNum).bind fun btl =>
      (ramMulTrunc W btl eDen).bind fun btle =>
        let lhs := wireShiftLeft W 1 btle
        (ramMulTrunc W eNum bDen).bind fun eb =>
          (ramMulTrunc W eb tDen).bind fun ebt =>
            (ramMulTrunc W ebt lDen).bind fun ebtl =>
              RAMComp.ramBitCmp W lhs ebtl

/-- Fold one `m_bits`-bit QPE outcome `y ∈ Fin (2 ^ m_bits)` to `min(y, 2^m_bits - y)` as an
    `(m_bits + 1)`-bit unsigned word (`0` RAM ops, exact at midpoint `y = 2^(m_bits - 1)`). -/
def ramFoldQpeRun (m_bits : ℕ) (y : Fin (2 ^ m_bits)) : RAMComp (BitWord (m_bits + 1)) :=
  let w := m_bits + 1
  let yw := natToWord w y.val
  let full := natToWord w (2 ^ m_bits)
  (RAMComp.ramRippleSub w full yw false).bind fun comp =>
    (RAMComp.ramBitCmp w yw comp.1).bind fun leHalf =>
      RAMComp.ramWordMux w leHalf yw comp.1

/-- **Linear-Time Computable Folded Median (`ramFoldedMedian`):**
    folds all `2 * k_med + 1` QPE outcomes and computes the exact median via
    `RAMBitModel.ramRadixOrderStat` (linear in `2 * k_med + 1`, exact including ties!). -/
def ramFoldedMedian (m_bits k_med : ℕ)
    (runs : Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) : RAMComp (BitWord (m_bits + 1)) :=
  let H := 2 * k_med + 1
  let addrH := Nat.clog 2 (max 2 H)
  (RAMComp.buildArray H addrH (m_bits + 1) fun i => ramFoldQpeRun m_bits (runs i)).bind fun folded =>
    ramRadixOrderStat H (m_bits + 1) (k_med + 1) folded

/-- Unsigned word width for exact Stage 1 stopping test `A * t̂ ≤ 1 / 4`. -/
def stage1StopWidth (w_in m_bits : ℕ) : ℕ := 4 * (w_in + 1) + m_bits + 8

/-- **Exact Stage 1 Stopping Test (`ramCheckStage1Stop`, `A * t̂ ≤ 1 / 4`):**
    checks `8 * β * T * λ * d_med ≤ ε * 2^m_bits` by exact unsigned cross-multiplication
    (ZERO rounding error, exact on the tie `A * t̂ = 1 / 4` where it returns `true` = stop!),
    `0` RAM accesses. -/
def ramCheckStage1Stop {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in)
    (m_bits : ℕ) (d_med : BitWord (m_bits + 1)) : RAMComp Bool :=
  let W := stage1StopWidth w_in m_bits
  let bNum := wireResizeWord W inp.beta_w.num
  let tNum := wireResizeWord W inp.T_w.num
  let lNum := wireResizeWord W inp.lam_w.num
  let eDen := wireResizeWord W inp.eps_w.den
  let dExt := wireResizeWord W d_med
  let eNum := wireResizeWord W inp.eps_w.num
  let bDen := wireResizeWord W inp.beta_w.den
  let tDen := wireResizeWord W inp.T_w.den
  let lDen := wireResizeWord W inp.lam_w.den
  (ramMulTrunc W bNum tNum).bind fun bt =>
    (ramMulTrunc W bt lNum).bind fun btl =>
      (ramMulTrunc W btl eDen).bind fun btle =>
        (ramMulTrunc W btle dExt).bind fun btled =>
          let lhs := wireShiftLeft W 3 btled
          (ramMulTrunc W eNum bDen).bind fun eb =>
            (ramMulTrunc W eb tDen).bind fun ebt =>
              (ramMulTrunc W ebt lDen).bind fun ebtl =>
                let rhs := wireShiftLeft W m_bits ebtl
                RAMComp.ramBitCmp W lhs rhs

/-- **Exact Least Odd Amplification Order (`ramLeastOddAmp`):**
    computes `r = Nat.ceil ((1 / (4 * t̂) - 1) / 2)` as an `(m_bits + 5)`-bit unsigned word
    (`0` when `d_med = 0` or `4 * d_med ≥ 2^m_bits`; exact `(2^m_bits + 4 * d_med - 1) / (8 * d_med)`
    otherwise, exact on EVERY integer tie, safe against division-by-zero on failing records,
    `0` RAM accesses). -/
def ramLeastOddAmp (m_bits : ℕ) (d_med : BitWord (m_bits + 1)) : RAMComp (BitWord (m_bits + 5)) :=
  let W := m_bits + 5
  let d := wireResizeWord W d_med
  let d4 := wireShiftLeft W 2 d
  let d8 := wireShiftLeft W 3 d
  let twoM := natToWord W (2 ^ m_bits)
  (RAMComp.ramBitCmp W d (zeroWord W)).bind fun isZero =>
    (RAMComp.ramBitCmp W twoM d4).bind fun geQuarter =>
      (RAMComp.ramBOr isZero geQuarter).bind fun useZero =>
        (RAMComp.ramRippleAdd W twoM d4 false).bind fun sum1 =>
          (RAMComp.ramRippleSub W sum1.1 (natToWord W 1) false).bind fun num =>
            (RAMComp.ramWordMux W isZero (natToWord W 1) d8).bind fun denSafe =>
              (RAMComp.ramBinDivMod W num.1 denSafe).bind fun qRes =>
                RAMComp.ramWordMux W useZero (zeroWord W) qRes.1

/-- Precision bits for `ramApproxCalibRatio`: linear in `m_bits` (`2 * m_bits + 24 ≥ 24`),
    guaranteeing `2048 * S / 2^S ≤ 1 / (64 * A)` whenever `8192 * A ≤ 2^m_bits`. -/
def calibTrigPrec (m_bits : ℕ) : ℕ := 2 * m_bits + 24

/-- Predecessor word width (`W_f - 1`) for clamped rational scale `f_clamped : RatWord (W_f_pred + 1)`. -/
def calibScaleWidthPred (w_in m_bits k S_trig : ℕ) : ℕ :=
  calibRatioWidth m_bits k S_trig + 3 * w_in + S_trig + 15

/-- Word width for clamped rational scale `f_clamped : RatWord W_f` (`= calibScaleWidthPred + 1`). -/
abbrev calibScaleWidth (w_in m_bits k S_trig : ℕ) : ℕ :=
  calibScaleWidthPred w_in m_bits k S_trig + 1

/-- Word width for exact integer ceiling `y = ⌈f_clamped / τ⌉`. -/
def calibYWidth (w_in m_bits k S_trig : ℕ) : ℕ :=
  calibScaleWidth w_in m_bits k S_trig + 3 * w_in + 10

/-- Computable `W`-bit rational clamp `max f_lo (min f_hi f_raw)` via TWO `ramRatCmp` + `ramWordMux`
    (`0` RAM accesses, `≤ 100 * (W + 1)^2` bit ops). -/
def ramRatClamp (W : ℕ) (f_lo f_hi f_raw : RatWord W) : RAMComp (RatWord W) :=
  (ramRatCmp W f_raw f_hi).bind fun leHi =>
    (RAMComp.ramWordMux W leHi f_raw.num f_hi.num).bind fun capNum =>
      (RAMComp.ramWordMux W leHi f_raw.den f_hi.den).bind fun capDen =>
        let f_cap : RatWord W := { num := capNum, den := capDen }
        (ramRatCmp W f_lo f_cap).bind fun geLo =>
          (RAMComp.ramWordMux W geLo f_cap.num f_lo.num).bind fun clNum =>
            (RAMComp.ramWordMux W geLo f_cap.den f_lo.den).bind fun clDen =>
              RAMComp.pure { num := clNum, den := clDen }

/-- Computable `Wy`-bit integer ceiling division `⌈yNum / yDen⌉ = (yNum + yDen - 1) / yDen`
    (`0` RAM accesses, `≤ 64 * Wy^2` bit ops for `1 ≤ Wy`). -/
def ramRatCeilDiv (Wy : ℕ) (yNum yDen : BitWord Wy) : RAMComp (BitWord Wy) :=
  (RAMComp.ramRippleAdd Wy yNum yDen false).bind fun ySum =>
    (RAMComp.ramRippleSub Wy ySum.1 (natToWord Wy 1) false).bind fun yNumCeil =>
      (RAMComp.ramBinDivMod Wy yNumCeil.1 yDen).bind fun yRes =>
        RAMComp.pure yRes.1

/-- Computable `f_raw = λ * r̂ / 2^S_trig` (`0` RAM ops, 1 `ramMulTrunc`). -/
def ramCalibFRaw {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in)
    (m_bits k S_trig : ℕ) (rHat : BitWord (calibRatioWidth m_bits k S_trig)) :
    RAMComp (RatWord (calibScaleWidth w_in m_bits k S_trig)) :=
  let Wf := calibScaleWidth w_in m_bits k S_trig
  (ramMulTrunc Wf (wireResizeWord Wf inp.lam_w.num) (wireResizeWord Wf rHat)).bind fun rawNumW =>
    RAMComp.pure { num := rawNumW, den := wireShiftLeft Wf S_trig inp.lam_w.den }

/-- Computable `(loNumW, loDenW)` for `f_lo = τ / 4` (`0` RAM ops, 4 `ramMulTrunc`s). -/
def ramCalibFLo {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in) (Wf : ℕ) :
    RAMComp (BitWord Wf × BitWord Wf) :=
  (ramMulTrunc Wf (wireResizeWord Wf inp.eps_w.num) (wireResizeWord Wf inp.beta_w.den)).bind fun ebD =>
    (ramMulTrunc Wf ebD (wireResizeWord Wf inp.T_w.den)).bind fun loNumW =>
      (ramMulTrunc Wf (wireResizeWord Wf inp.eps_w.den) (wireResizeWord Wf inp.beta_w.num)).bind fun edBn =>
        (ramMulTrunc Wf edBn (wireResizeWord Wf inp.T_w.num)).bind fun loDenW =>
          RAMComp.pure (loNumW, loDenW)

/-- Computable `y = ⌈f_clamped / τ⌉` tail given `f_clamped`, `loNumW`, `loDenW` (`0` RAM ops). -/
def ramCalibYComp (Wf Wy : ℕ) (f_clamped : RatWord Wf) (loNumW loDenW : BitWord Wf) :
    RAMComp (BitWord Wy) :=
  (ramMulTrunc Wy (wireResizeWord Wy f_clamped.num) (wireShiftLeft Wy 1 loDenW)).bind fun yNum =>
    (ramMulTrunc Wy (wireResizeWord Wy f_clamped.den) (wireResizeWord Wy loNumW)).bind fun yDen =>
      ramRatCeilDiv Wy yNum yDen

/-- Helper body of `ramComputeClampedScaleAndY` taking `rHat` as an explicit word (keeps the
    value/clamping kernel proof completely modular and instantaneous). -/
def ramComputeClampedScaleAndYOfRHat {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in)
    (m_bits k S_trig : ℕ) (rHat : BitWord (calibRatioWidth m_bits k S_trig)) :
    RAMComp (RatWord (calibScaleWidth w_in m_bits k S_trig) ×
             BitWord (calibYWidth w_in m_bits k S_trig)) :=
  let Wf := calibScaleWidth w_in m_bits k S_trig
  let Wy := calibYWidth w_in m_bits k S_trig
  (ramCalibFRaw inp m_bits k S_trig rHat).bind fun f_raw =>
    (ramCalibFLo inp Wf).bind fun loPair =>
      let f_lo : RatWord Wf :=
        { num := loPair.1
          den := wireShiftLeft Wf 3 loPair.2 }
      let f_hi : RatWord Wf :=
        { num := wireShiftLeft Wf 1 inp.lam_w.num
          den := wireResizeWord Wf inp.lam_w.den }
      (ramRatClamp Wf f_lo f_hi f_raw).bind fun f_clamped =>
        (ramCalibYComp Wf Wy f_clamped loPair.1 loPair.2).bind fun yVal =>
          RAMComp.pure (f_clamped, yVal)

/-- **Computable Rational Scale & Precision Index (`ramComputeClampedScaleAndY`, NO exact real `sin`!):**
    1. Evaluates `r̂ ≈ calibRatio k t̂` via `ramApproxCalibRatio m_bits d_med k S_trig` (`RecycledCalTrig`);
    2. Forms exact `RatWord W_f` representations of `f_raw = λ * r̂ / 2^S_trig`, `f_lo = τ / 4`,
       and `f_hi = 2 * λ`;
    3. Clamps `f_raw` to `[τ / 4, 2 * λ]` via `ramRatClamp` (`RAMBitModel.ramRatCmp` + `ramWordMux`);
    4. Computes exact `y = ⌈f_clamped / τ⌉` via `ramRatCeilDiv` (`RAMComp.ramBinDivMod`).
    Safe on ALL branches (including failing calibration records!), `0` RAM accesses! -/
def ramComputeClampedScaleAndY {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in)
    (m_bits : ℕ) (d_med : BitWord (m_bits + 1)) (k S_trig : ℕ) :
    RAMComp (RatWord (calibScaleWidth w_in m_bits k S_trig) ×
             BitWord (calibYWidth w_in m_bits k S_trig)) :=
  (ramApproxCalibRatio m_bits d_med k S_trig).bind fun rHat =>
    ramComputeClampedScaleAndYOfRHat inp m_bits k S_trig rHat

/-- **Computable Fixed-Point Negation & Clipping to `[-1, 1]` (`ramClipRawEst`):**
    given an `(s_out + 3)`-bit signed fixed-point raw estimate `raw_w` (scaled by `2^s_out`),
    optionally negates (`negFlag = true` on Pauli branch) and clips to `[-2^s_out, +2^s_out]`
    using `ramTwoCompNeg`, `ramIntCmp`, and `ramWordMux` (`0` RAM accesses). -/
def ramClipRawEst (s_out : ℕ) (negFlag : Bool) (raw_w : BitWord (s_out + 3)) :
    RAMComp (BitWord (s_out + 3)) :=
  let W := s_out + 3
  let pos1 := natToWord W (2 ^ s_out)
  (ramTwoCompNeg W raw_w).bind fun negRaw =>
    (RAMComp.ramWordMux W negFlag negRaw raw_w).bind fun signedRaw =>
      (ramTwoCompNeg W pos1).bind fun neg1 =>
        (RAMComp.ramIntCmp W signedRaw pos1).bind fun le1 =>
          (RAMComp.ramWordMux W le1 signedRaw pos1).bind fun capHi =>
            (RAMComp.ramIntCmp W neg1 capHi).bind fun geNeg1 =>
              RAMComp.ramWordMux W geNeg1 capHi neg1

/-- Word width (minus 1) for exact signed rational coefficient `T * f_clamped * β_{b, j}`. -/
def scaleCoeffWidth (w_in W_f : ℕ) : ℕ := W_f + 2 * (w_in + 1) + 4

/-- Exact signed rational product `T * f_clamped * β_{b, j}` as a `RatWord (scaleCoeffWidth w_in W_f + 1)`
    (`0` RAM accesses, ZERO rounding error!). -/
def ramScaleCoeffRat (w_in W_f : ℕ) (T_w : RatWord (w_in + 1)) (f_clamped : RatWord (W_f + 1))
    (beta_bj : RatWord (w_in + 1)) : RAMComp (RatWord (scaleCoeffWidth w_in W_f + 1)) :=
  let Wc := scaleCoeffWidth w_in W_f
  let W1 := Wc + 1
  let tNumS := wireSignExtend w_in Wc T_w.num
  let fNumS := wireSignExtend W_f Wc f_clamped.num
  let bNumS := wireSignExtend w_in Wc beta_bj.num
  let tDenU := wireResizeWord W1 T_w.den
  let fDenU := wireResizeWord W1 f_clamped.den
  let bDenU := wireResizeWord W1 beta_bj.den
  (ramIntMulTrunc Wc tNumS fNumS).bind fun tfNum =>
    (ramIntMulTrunc Wc tfNum bNumS).bind fun tfbNum =>
      (ramMulTrunc W1 tDenU fDenU).bind fun tfDen =>
        (ramMulTrunc W1 tfDen bDenU).bind fun tfbDen =>
          RAMComp.pure { num := tfbNum, den := tfbDen }

/-- Output word width of `ramClipAndTiedOutput` (`2 * (scaleCoeffWidth w_in W_f + s_out + 2) + M`). -/
abbrev tiedOutWordWidth (M w_in W_f s_out : ℕ) : ℕ :=
  2 * (scaleCoeffWidth w_in W_f + s_out + 2) + M

/-- **Computable Clipping, Rational-Coefficient Rounding & Tied Row Sums (`ramClipAndTiedOutput`):**
    1. Clips all `M` signed fixed-point raw estimates to `[-1, 1]` via `ramClipRawEst`;
    2. For each tied row `b : Fin B_tied` and coordinate `j : Fin M`, forms exact rational
       `T * f_clamped * β_{b, j}` via `ramScaleCoeffRat` and rounds to `s_out`-bit dyadic fixed-point
       via `RAMBitModel.ramRatRoundToDyadic` (handles arbitrary non-dyadic `β_{b, j}` such as `1/3`!);
    3. Evaluates all `B_tied` tied row sums via `RAMBitModel.ramRoundedLinearComb`! -/
def ramClipAndTiedOutput {M B_tied w_in : ℕ} (W_f s_out : ℕ)
    (inp : GradFiniteInput M B_tied w_in) (f_clamped : RatWord (W_f + 1))
    (negFlag : Bool) (raw_fp : Fin M → BitWord (s_out + 3)) :
    RAMComp (Fin B_tied → BitWord (tiedOutWordWidth M w_in W_f s_out)) :=
  let Wc := scaleCoeffWidth w_in W_f
  let Wdot := Wc + s_out + 2
  let addrM := Nat.clog 2 (max 2 M)
  let addrB := Nat.clog 2 (max 2 B_tied)
  let Wout := tiedOutWordWidth M w_in W_f s_out
  (RAMComp.buildArray M addrM Wdot fun j =>
    (ramClipRawEst s_out negFlag (raw_fp j)).bind fun cl =>
      RAMComp.pure (wireSignExtend (s_out + 2) (Wc + s_out + 1) cl)).bind fun vHat =>
    RAMComp.buildArray B_tied addrB Wout fun b =>
      (RAMComp.buildArray M addrM Wdot fun j =>
        (ramScaleCoeffRat w_in W_f inp.T_w f_clamped (inp.beta_mat_w b j)).bind fun cRat =>
          ramRatRoundToDyadic Wc s_out cRat).bind fun aHat =>
        ramRoundedLinearComb M Wdot aHat vHat

/-- **Direct Zero-Table Dyadic Time Grid Sampler (`ramDyadicTimeGridSample`):**
    directly reuses `RAMBitModel.ramUnifGridSample`: `m_grid` 1-bit buffer ops,
    **`0` RAM reads**, **`0` RAM writes**, and **`0` TV error** on `Fin (2^m_grid)`. -/
def ramDyadicTimeGridSample (m_grid : ℕ) (coin : BitWord m_grid) : RAMComp (Fin (2 ^ m_grid)) :=
  ramUnifGridSample m_grid coin

end ComputableController

/-! ## Section 2: Exact Specifications, All-Branch Costs, Independent Copies & Bell Separation -/

noncomputable section

section ControllerSpecsAndIndependentCopies

/-! ### 2A. Local `RAMComp` Bridge Lemmas, Wire Sign-Extension & `GradFiniteInput` Accessors -/

private lemma ctrl_ramShiftAddMul_val (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramShiftAddMul w a b).val = (shiftAddMul w a b).val := rfl

private lemma ctrl_ramShiftAddMul_cost (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramShiftAddMul w a b).cost = RAMCost.ofBits (shiftAddMul w a b).steps := rfl

private lemma ctrl_ramBinDivMod_val (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramBinDivMod w a b).val = (binDivMod w a b).val := rfl

private lemma ctrl_ramBinDivMod_cost (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramBinDivMod w a b).cost = RAMCost.ofBits (binDivMod w a b).steps := rfl

private lemma ctrl_ramRippleAdd_val (w : ℕ) (a b : BitWord w) (c : Bool) :
    (RAMComp.ramRippleAdd w a b c).val = (rippleAdd w a b c).val := rfl

private lemma ctrl_ramRippleAdd_cost (w : ℕ) (a b : BitWord w) (c : Bool) :
    (RAMComp.ramRippleAdd w a b c).cost = RAMCost.ofBits (rippleAdd w a b c).steps := rfl

private lemma ctrl_ramRippleSub_val (w : ℕ) (a b : BitWord w) (c : Bool) :
    (RAMComp.ramRippleSub w a b c).val = (rippleSub w a b c).val := rfl

private lemma ctrl_ramRippleSub_cost (w : ℕ) (a b : BitWord w) (c : Bool) :
    (RAMComp.ramRippleSub w a b c).cost = RAMCost.ofBits (rippleSub w a b c).steps := rfl

private lemma ctrl_ramWordMux_val (w : ℕ) (s : Bool) (a b : BitWord w) :
    (RAMComp.ramWordMux w s a b).val = (wordMux w s a b).val := rfl

private lemma ctrl_ramWordMux_cost (w : ℕ) (s : Bool) (a b : BitWord w) :
    (RAMComp.ramWordMux w s a b).cost = RAMCost.ofBits (wordMux w s a b).steps := rfl

private lemma ctrl_ramWordNot_cost (w : ℕ) (a : BitWord w) :
    (RAMComp.ramWordNot w a).cost = RAMCost.ofBits (wordNot w a).steps := rfl

private lemma ctrl_ramBitCmp_val (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramBitCmp w a b).val = (bitCmp w a b).val := rfl

private lemma ctrl_ramBitCmp_cost (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramBitCmp w a b).cost = RAMCost.ofBits (bitCmp w a b).steps := rfl

private lemma ctrl_ramIntCmp_val (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramIntCmp w a b).val = (intCmp w a b).val := rfl

private lemma ctrl_ramIntCmp_cost (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramIntCmp w a b).cost = RAMCost.ofBits (intCmp w a b).steps := rfl

private lemma ctrl_ramIntMul_val (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramIntMul w a b).val = (intMul w a b).val := rfl

private lemma ctrl_ramIntMul_cost (w : ℕ) (a b : BitWord w) :
    (RAMComp.ramIntMul w a b).cost = RAMCost.ofBits (intMul w a b).steps := rfl

private lemma ctrl_ramBOr_val (a b : Bool) : (RAMComp.ramBOr a b).val = (a || b) := rfl

private lemma ctrl_ramBOr_cost (a b : Bool) : (RAMComp.ramBOr a b).cost = RAMCost.ofBits 1 := rfl

private lemma ctrl_ramRatCmp_ramReads (w : ℕ) (q₁ q₂ : RatWord w) :
    (ramRatCmp w q₁ q₂).cost.ramReads = 0 := by
  simp only [ramRatCmp, RAMComp.bind_cost, ctrl_ramIntMul_cost, ctrl_ramIntCmp_cost,
    RAMCost.add_ramReads, RAMCost.ofBits_ramReads]

private lemma ctrl_ramRatCmp_ramWrites (w : ℕ) (q₁ q₂ : RatWord w) :
    (ramRatCmp w q₁ q₂).cost.ramWrites = 0 := by
  simp only [ramRatCmp, RAMComp.bind_cost, ctrl_ramIntMul_cost, ctrl_ramIntCmp_cost,
    RAMCost.add_ramWrites, RAMCost.ofBits_ramWrites]

private lemma ctrl_ramRatCmp_ramBitCost (w : ℕ) (q₁ q₂ : RatWord w) :
    (ramRatCmp w q₁ q₂).cost.ramBitCost = 0 := by
  simp only [ramRatCmp, RAMComp.bind_cost, ctrl_ramIntMul_cost, ctrl_ramIntCmp_cost,
    RAMCost.add_ramBitCost, RAMCost.ofBits_ramBitCost]

private lemma ctrl_bit_true_pow_le_wordToNat :
    ∀ {w : ℕ} (x : BitWord w) (i : Fin w), x i = true → 2 ^ i.val ≤ wordToNat x
  | 0, _, i, _ => i.elim0
  | w + 1, x, i, hi => by
      have hsplit : wordToNat x = wordToNat (fun j : Fin w => x j.castSucc) +
          2 ^ w * (x (Fin.last w)).toNat := by
        conv_lhs => rw [← snocBit_init_self x]
        exact wordToNat_snocBit _ _
      refine Fin.lastCases ?_ ?_ i hi
      · intro hlast
        rw [hsplit, hlast]; simp
      · intro j hj
        have ih := ctrl_bit_true_pow_le_wordToNat (fun k : Fin w => x k.castSucc) j hj
        rw [hsplit]; simp only [Fin.val_castSucc]; omega

lemma ramMulTrunc_ramReads (W : ℕ) (a b : BitWord W) :
    (ramMulTrunc W a b).cost.ramReads = 0 := by
  simp only [ramMulTrunc, RAMComp.bind_cost, RAMComp.pure_cost, ctrl_ramShiftAddMul_cost,
    RAMCost.add_ramReads, RAMCost.zero_ramReads, RAMCost.ofBits_ramReads]

lemma ramMulTrunc_ramWrites (W : ℕ) (a b : BitWord W) :
    (ramMulTrunc W a b).cost.ramWrites = 0 := by
  simp only [ramMulTrunc, RAMComp.bind_cost, RAMComp.pure_cost, ctrl_ramShiftAddMul_cost,
    RAMCost.add_ramWrites, RAMCost.zero_ramWrites, RAMCost.ofBits_ramWrites]

lemma ramMulTrunc_ramBitCost (W : ℕ) (a b : BitWord W) :
    (ramMulTrunc W a b).cost.ramBitCost = 0 := by
  simp only [ramMulTrunc, RAMComp.bind_cost, RAMComp.pure_cost, ctrl_ramShiftAddMul_cost,
    RAMCost.add_ramBitCost, RAMCost.zero_ramBitCost, RAMCost.ofBits_ramBitCost]

lemma ramMulTrunc_totalOps_le (W : ℕ) (a b : BitWord W) :
    (ramMulTrunc W a b).cost.totalOps ≤ 48 * W ^ 2 := by
  simp only [ramMulTrunc, RAMComp.bind_cost, RAMComp.pure_cost, ctrl_ramShiftAddMul_cost,
    RAMCost.add_totalOps, RAMCost.zero_totalOps, RAMCost.ofBits_totalOps, add_zero]
  have h := shiftAddMul_steps_le W a b
  have hW : W ≤ W ^ 2 := by
    cases W with
    | zero => simp
    | succ k => rw [sq]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  omega

lemma wordToNat_ramMulTrunc {W : ℕ} (a b : BitWord W)
    (hlt : wordToNat a * wordToNat b < 2 ^ W) :
    wordToNat (ramMulTrunc W a b).val = wordToNat a * wordToNat b := by
  simp only [ramMulTrunc, RAMComp.bind_val, RAMComp.pure_val, ctrl_ramShiftAddMul_val]
  rw [wordToNat_wireResize_of_lt _ (by rw [shiftAddMul_spec]; exact hlt), shiftAddMul_spec]

lemma ramTwoCompNeg_val (W : ℕ) (x : BitWord W) :
    (ramTwoCompNeg W x).val = (twoCompNeg W x).val := rfl

lemma ramTwoCompNeg_totalOps (W : ℕ) (x : BitWord W) :
    (ramTwoCompNeg W x).cost.totalOps = 6 * W := by
  simp only [ramTwoCompNeg, RAMComp.bind_cost, RAMComp.pure_cost, ctrl_ramWordNot_cost,
    ctrl_ramRippleAdd_cost, RAMCost.add_totalOps, RAMCost.zero_totalOps, RAMCost.ofBits_totalOps,
    wordNot_steps, rippleAdd_steps]
  omega

private lemma wireSignExtend_add_succ (w₁ d : ℕ) (x : BitWord (w₁ + 1)) :
    wireSignExtend w₁ (w₁ + (d + 1)) x = signExtend (wireSignExtend w₁ (w₁ + d) x) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · change wireSignExtend w₁ (w₁ + (d + 1)) x (Fin.last (w₁ + d + 1)) =
      snocBit (wireSignExtend w₁ (w₁ + d) x) (wireSignExtend w₁ (w₁ + d) x (Fin.last (w₁ + d)))
        (Fin.last (w₁ + d + 1))
    rw [snocBit, Fin.snoc_last]
    simp only [wireSignExtend, Fin.val_last]
    have h1 : ¬ (w₁ + d + 1 < w₁ + 1) := by omega
    rw [dite_eq_right h1]
    by_cases h2 : w₁ + d < w₁ + 1
    · rw [dite_eq_left h2]
      have hd0 : w₁ + d = w₁ := by omega
      exact congrArg x (Fin.ext (by simp [hd0]))
    · rw [dite_eq_right h2]
  · intro j
    change wireSignExtend w₁ (w₁ + (d + 1)) x j.castSucc =
      snocBit (wireSignExtend w₁ (w₁ + d) x) (wireSignExtend w₁ (w₁ + d) x (Fin.last (w₁ + d)))
        j.castSucc
    rw [snocBit, Fin.snoc_castSucc]
    simp only [wireSignExtend, Fin.val_castSucc]

lemma intWordToInt_wireSignExtend {w₁ w₂ : ℕ} (hle : w₁ ≤ w₂) (x : BitWord (w₁ + 1)) :
    intWordToInt (wireSignExtend w₁ w₂ x) = intWordToInt x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero =>
      have heq : wireSignExtend w₁ (w₁ + 0) x = x := by
        funext i; simp only [wireSignExtend, i.isLt, ↓reduceDIte]
      rw [heq]
  | succ d ih =>
      rw [wireSignExtend_add_succ w₁ d x, intWordToInt_signExtend, ih]

lemma wordToNat_eq_intWordToInt_of_nonneg {w : ℕ} (x : BitWord (w + 1))
    (h0 : 0 ≤ intWordToInt x) : (wordToNat x : ℤ) = intWordToInt x := by
  have hsub := intWordToInt_eq_sub x
  by_cases hmsb : x (Fin.last w) = true
  · exfalso
    rw [ite_eq_left hmsb] at hsub
    have hlt : (wordToNat x : ℤ) < (2 : ℤ) ^ (w + 1) := by exact_mod_cast wordToNat_lt x
    omega
  · rw [ite_eq_right hmsb, sub_zero] at hsub; exact hsub.symm

lemma wordToNat_lt_half_of_nonneg {w : ℕ} (x : BitWord (w + 1))
    (h0 : 0 ≤ intWordToInt x) : wordToNat x < 2 ^ w := by
  have hbd := intWordToInt_bounds x
  have heq := wordToNat_eq_intWordToInt_of_nonneg x h0
  exact_mod_cast (show (wordToNat x : ℤ) < (2 : ℤ) ^ w by omega)

lemma intWordToInt_wireResize_of_lt_half {w₁ w₂ : ℕ} (x : BitWord w₁)
    (hx : wordToNat x < 2 ^ w₂) :
    intWordToInt (wireResizeWord (w₂ + 1) x) = (wordToNat x : ℤ) := by
  have hnat : wordToNat (wireResizeWord (w₂ + 1) x) = wordToNat x :=
    wordToNat_wireResize_of_lt x (lt_trans hx (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self w₂)))
  have hmsb : wireResizeWord (w₂ + 1) x (Fin.last w₂) = false := by
    by_contra hne
    have htrue : wireResizeWord (w₂ + 1) x (Fin.last w₂) = true := by
      cases h : wireResizeWord (w₂ + 1) x (Fin.last w₂) <;> simp_all
    have hge := ctrl_bit_true_pow_le_wordToNat (wireResizeWord (w₂ + 1) x) (Fin.last w₂) htrue
    simp only [Fin.val_last, hnat] at hge
    omega
  rw [intWordToInt_eq_sub, hmsb]
  simp [hnat]

lemma intWordToInt_eq_nat_of_lt_half {w : ℕ} (x : BitWord (w + 1))
    (hx : wordToNat x < 2 ^ w) :
    intWordToInt x = (wordToNat x : ℤ) := by
  have heq : x = wireResizeWord (w + 1) x := by
    funext i; simp only [wireResizeWord, i.isLt, ↓reduceDIte]
  conv_lhs => rw [heq]
  exact intWordToInt_wireResize_of_lt_half x hx

private lemma wordToNat_wireResize_mod_add (w₂ : ℕ) :
    ∀ (d : ℕ) (x : BitWord (w₂ + d)), wordToNat (wireResizeWord w₂ x) = wordToNat x % 2 ^ w₂
  | 0, x => by
      have heq : wireResizeWord w₂ x = x := by
        funext i
        change (if h : i.val < w₂ then x ⟨i.val, h⟩ else false) = x i
        rw [dite_eq_left i.isLt]; rfl
      rw [heq]
      exact (Nat.mod_eq_of_lt (wordToNat_lt x)).symm
  | d + 1, x => by
      let initX : BitWord (w₂ + d) := fun i => x i.castSucc
      have hsplit : wordToNat x = wordToNat initX + 2 ^ (w₂ + d) * (x (Fin.last (w₂ + d))).toNat := by
        conv_lhs => rw [← snocBit_init_self x]
        exact wordToNat_snocBit initX (x (Fin.last (w₂ + d)))
      have hresize_eq : wireResizeWord w₂ x = wireResizeWord w₂ initX := by
        funext i
        have hlt1 : i.val < w₂ + (d + 1) := by omega
        have hlt2 : i.val < w₂ + d := by omega
        change (if h : i.val < w₂ + (d + 1) then x ⟨i.val, h⟩ else false) =
          (if h : i.val < w₂ + d then initX ⟨i.val, h⟩ else false)
        rw [dite_eq_left hlt1, dite_eq_left hlt2]
        rfl
      rw [hresize_eq, wordToNat_wireResize_mod_add w₂ d initX, hsplit]
      have hdvd : 2 ^ w₂ ∣ 2 ^ (w₂ + d) * (x (Fin.last (w₂ + d))).toNat := by
        rw [pow_add]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Nat.add_mul_mod_self_left]

private lemma wordToNat_wireResize_mod {w₁ w₂ : ℕ} (hle : w₂ ≤ w₁) (x : BitWord w₁) :
    wordToNat (wireResizeWord w₂ x) = wordToNat x % 2 ^ w₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact wordToNat_wireResize_mod_add w₂ d x

private lemma l1_intWordToInt_eq_of_mod {w : ℕ} (x : BitWord (w + 1)) (z : ℤ)
    (hlo : -(2 ^ w : ℤ) ≤ z) (hhi : z < (2 ^ w : ℤ))
    (hmod : (wordToNat x : ℤ) ≡ z [ZMOD (2 ^ (w + 1) : ℤ)]) :
    intWordToInt x = z := by
  have hx_bd := intWordToInt_bounds x
  have hx_sub := intWordToInt_eq_sub x
  have hmod2 : intWordToInt x ≡ z [ZMOD (2 ^ (w + 1) : ℤ)] := by
    rw [Int.modEq_iff_dvd] at hmod ⊢
    rcases hmod with ⟨k, hk⟩
    refine ⟨k + if x (Fin.last w) then 1 else 0, ?_⟩
    rw [hx_sub]; split_ifs <;> linarith
  rw [Int.modEq_iff_dvd] at hmod2
  rcases hmod2 with ⟨q, hq⟩
  have hpow_pos : (0 : ℤ) < (2 ^ (w + 1) : ℤ) := by positivity
  have h2w : (2 ^ (w + 1) : ℤ) = 2 * (2 ^ w : ℤ) := by rw [pow_succ']
  have hlt1 : -(2 ^ (w + 1) : ℤ) < z - intWordToInt x := by omega
  have hlt2 : z - intWordToInt x < (2 ^ (w + 1) : ℤ) := by omega
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  omega

lemma intWordToInt_wireResize_signed_of_bounds {w₁ w₂ : ℕ} (hle : w₂ ≤ w₁) (x : BitWord (w₁ + 1))
    (hlo : -(2 ^ w₂ : ℤ) ≤ intWordToInt x) (hhi : intWordToInt x < (2 ^ w₂ : ℤ)) :
    intWordToInt (wireResizeWord (w₂ + 1) x) = intWordToInt x := by
  refine l1_intWordToInt_eq_of_mod (wireResizeWord (w₂ + 1) x) (intWordToInt x) hlo hhi ?_
  rw [wordToNat_wireResize_mod (by omega : w₂ + 1 ≤ w₁ + 1)]
  have hmod1 : ((wordToNat x % 2 ^ (w₂ + 1) : ℕ) : ℤ) ≡ (wordToNat x : ℤ) [ZMOD (2 ^ (w₂ + 1) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hdm := Nat.div_add_mod (wordToNat x) (2 ^ (w₂ + 1))
    have hdmZ : (2 : ℤ) ^ (w₂ + 1) * ((wordToNat x / 2 ^ (w₂ + 1) : ℕ) : ℤ) +
        ((wordToNat x % 2 ^ (w₂ + 1) : ℕ) : ℤ) = (wordToNat x : ℤ) := by exact_mod_cast hdm
    exact ⟨((wordToNat x / 2 ^ (w₂ + 1) : ℕ) : ℤ), by linarith⟩
  have hmod2 : (wordToNat x : ℤ) ≡ intWordToInt x [ZMOD (2 ^ (w₂ + 1) : ℤ)] := by
    rw [intWordToInt_eq_sub, Int.modEq_iff_dvd]
    by_cases hmsb : x (Fin.last w₁) = true
    · rw [ite_eq_left hmsb]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      refine ⟨-((2 : ℤ) ^ d), ?_⟩
      have hpow : (2 : ℤ) ^ (w₁ + 1) = (2 : ℤ) ^ (w₂ + 1) * (2 : ℤ) ^ d := by
        rw [← pow_add]; congr 1; omega
      linarith
    · rw [ite_eq_right hmsb]; exact ⟨0, by ring⟩
  exact hmod1.trans hmod2

lemma ramIntMulTrunc_totalOps_le (W : ℕ) (a b : BitWord (W + 1)) :
    (ramIntMulTrunc W a b).cost.totalOps ≤ 64 * (W + 1) ^ 2 := by
  simp only [ramIntMulTrunc, RAMComp.bind_cost, RAMComp.pure_cost, ctrl_ramIntMul_cost,
    RAMCost.add_totalOps, RAMCost.zero_totalOps, RAMCost.ofBits_totalOps, add_zero]
  have h := intMul_steps_le (W + 1) a b
  have hW : W + 1 ≤ (W + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos W)
  omega

lemma intWordToInt_ramIntMulTrunc {W : ℕ} (a b : BitWord (W + 1))
    (hlo : -(2 ^ W : ℤ) ≤ intWordToInt a * intWordToInt b)
    (hhi : intWordToInt a * intWordToInt b < (2 ^ W : ℤ)) :
    intWordToInt (ramIntMulTrunc W a b).val = intWordToInt a * intWordToInt b := by
  simp only [ramIntMulTrunc, RAMComp.bind_val, RAMComp.pure_val, ctrl_ramIntMul_val]
  have hmul : intWordToInt (intMul (W + 1) a b).val = intWordToInt a * intWordToInt b :=
    intMul_spec (W + 1) a b
  have htr := intWordToInt_wireResize_signed_of_bounds (w₁ := 2 * W + 1) (w₂ := W) (by omega)
    (intMul (W + 1) a b).val (by rw [hmul]; exact hlo) (by rw [hmul]; exact hhi)
  rw [htr, hmul]

lemma intWordToInt_twoCompNeg_of_gt {w : ℕ} (x : BitWord (w + 1))
    (hgt : -(2 ^ w : ℤ) < intWordToInt x) :
    intWordToInt (twoCompNeg (w + 1) x).val = -intWordToInt x := by
  have hbd := intWordToInt_bounds x
  refine l1_intWordToInt_eq_of_mod (twoCompNeg (w + 1) x).val (-intWordToInt x)
    (by omega) (by omega) ?_
  have h1 := wordToNat_twoCompNeg_add (w + 1) x
  have h2 : -(wordToNat x : ℤ) ≡ -intWordToInt x [ZMOD (2 ^ (w + 1) : ℤ)] := by
    rw [intWordToInt_eq_sub, Int.modEq_iff_dvd]
    split_ifs
    · exact ⟨1, by ring⟩
    · exact ⟨0, by ring⟩
  exact h1.trans h2

-- Exact real parameter accessors and validity predicate for `GradFiniteInput`.
namespace GradFiniteInput

variable {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in)

def lam : ℝ := ratWordToReal inp.lam_w
def T : ℝ := ratWordToReal inp.T_w
def eps : ℝ := ratWordToReal inp.eps_w
def beta : ℝ := ratWordToReal inp.beta_w
def kappa : ℝ := ratWordToReal inp.kappa_w
def delta : ℝ := ratWordToReal inp.delta_w
def betaMat (b : Fin B_tied) (j : Fin M) : ℝ := ratWordToReal (inp.beta_mat_w b j)
def tau : ℝ := inp.eps / (2 * inp.beta * inp.T)
def L : ℝ := inp.lam * inp.T / inp.eps
def A : ℝ := inp.lam / inp.tau

/-- Well-formedness of a finite-word `GradFiniteInput`: every positive parameter has positive
    numerator and positive denominator in `RatWord (w_in + 1)`, every tied weight has positive
    denominator, `1 ≤ β`, `δ < 1/2`, and each tied row has `ℓ₁` norm `≤ β`. -/
structure Valid (inp : GradFiniteInput M B_tied w_in) : Prop where
  lam_num_pos : 0 < intWordToInt inp.lam_w.num
  lam_den_pos : 0 < wordToNat inp.lam_w.den
  T_num_pos : 0 < intWordToInt inp.T_w.num
  T_den_pos : 0 < wordToNat inp.T_w.den
  eps_num_pos : 0 < intWordToInt inp.eps_w.num
  eps_den_pos : 0 < wordToNat inp.eps_w.den
  beta_num_pos : 0 < intWordToInt inp.beta_w.num
  beta_den_pos : 0 < wordToNat inp.beta_w.den
  kappa_num_pos : 0 < intWordToInt inp.kappa_w.num
  kappa_den_pos : 0 < wordToNat inp.kappa_w.den
  delta_num_pos : 0 < intWordToInt inp.delta_w.num
  delta_den_pos : 0 < wordToNat inp.delta_w.den
  betaMat_den_pos : ∀ b j, 0 < wordToNat (inp.beta_mat_w b j).den
  beta_ge1 : 1 ≤ inp.beta
  delta_lt_half : inp.delta < 1 / 2
  beta_row : ∀ b : Fin B_tied, ∑ j : Fin M, |inp.betaMat b j| ≤ inp.beta

lemma Valid.lam_pos {inp : GradFiniteInput M B_tied w_in} (hV : inp.Valid) : 0 < inp.lam := by
  unfold lam ratWordToReal; exact div_pos (by exact_mod_cast hV.lam_num_pos) (Nat.cast_pos.mpr hV.lam_den_pos)

lemma Valid.T_pos {inp : GradFiniteInput M B_tied w_in} (hV : inp.Valid) : 0 < inp.T := by
  unfold T ratWordToReal; exact div_pos (by exact_mod_cast hV.T_num_pos) (Nat.cast_pos.mpr hV.T_den_pos)

lemma Valid.eps_pos {inp : GradFiniteInput M B_tied w_in} (hV : inp.Valid) : 0 < inp.eps := by
  unfold eps ratWordToReal; exact div_pos (by exact_mod_cast hV.eps_num_pos) (Nat.cast_pos.mpr hV.eps_den_pos)

lemma Valid.beta_pos {inp : GradFiniteInput M B_tied w_in} (hV : inp.Valid) : 0 < inp.beta :=
  lt_of_lt_of_le zero_lt_one hV.beta_ge1

lemma Valid.kappa_pos {inp : GradFiniteInput M B_tied w_in} (hV : inp.Valid) : 0 < inp.kappa := by
  unfold kappa ratWordToReal; exact div_pos (by exact_mod_cast hV.kappa_num_pos) (Nat.cast_pos.mpr hV.kappa_den_pos)

lemma Valid.delta_pos {inp : GradFiniteInput M B_tied w_in} (hV : inp.Valid) : 0 < inp.delta := by
  unfold delta ratWordToReal; exact div_pos (by exact_mod_cast hV.delta_num_pos) (Nat.cast_pos.mpr hV.delta_den_pos)

lemma Valid.tau_pos {inp : GradFiniteInput M B_tied w_in} (hV : inp.Valid) : 0 < inp.tau := by
  unfold tau; have := hV.eps_pos; have := hV.beta_pos; have := hV.T_pos; positivity

lemma Valid.L_pos {inp : GradFiniteInput M B_tied w_in} (hV : inp.Valid) : 0 < inp.L := by
  unfold L; have := hV.lam_pos; have := hV.T_pos; have := hV.eps_pos; positivity

lemma Valid.A_pos {inp : GradFiniteInput M B_tied w_in} (hV : inp.Valid) : 0 < inp.A := by
  unfold A; exact div_pos hV.lam_pos hV.tau_pos

lemma Valid.A_eq {inp : GradFiniteInput M B_tied w_in} (hV : inp.Valid) :
    inp.A = 2 * inp.beta * inp.L := by
  unfold A tau L
  have hβ := hV.beta_pos.ne'
  have hT := hV.T_pos.ne'
  have hε := hV.eps_pos.ne'
  field_simp [hβ, hT, hε]

private lemma ratWord_lt_pow {w : ℕ} {q : RatWord (w + 1)} (hn : 0 < intWordToInt q.num)
    (hd : 0 < wordToNat q.den) : ratWordToReal q < (2 : ℝ) ^ w := by
  unfold ratWordToReal
  have hbd : intWordToInt q.num < (2 : ℤ) ^ w := (intWordToInt_bounds q.num).2
  have hnum : (intWordToInt q.num : ℝ) < (2 : ℝ) ^ w := by exact_mod_cast hbd
  have hden : (1 : ℝ) ≤ (wordToNat q.den : ℝ) := by exact_mod_cast hd
  calc (intWordToInt q.num : ℝ) / (wordToNat q.den : ℝ)
      ≤ (intWordToInt q.num : ℝ) / 1 :=
        div_le_div_of_nonneg_left (by exact_mod_cast hn.le) zero_lt_one hden
    _ = (intWordToInt q.num : ℝ) := div_one _
    _ < (2 : ℝ) ^ w := hnum

private lemma inv_ratWord_lt_pow {w : ℕ} {q : RatWord (w + 1)} (hn : 0 < intWordToInt q.num)
    (_hd : 0 < wordToNat q.den) : (ratWordToReal q)⁻¹ < (2 : ℝ) ^ (w + 1) := by
  unfold ratWordToReal
  rw [inv_div]
  have hnum1 : (1 : ℝ) ≤ (intWordToInt q.num : ℝ) := by exact_mod_cast hn
  have hden : (wordToNat q.den : ℝ) < (2 : ℝ) ^ (w + 1) := by exact_mod_cast wordToNat_lt q.den
  calc (wordToNat q.den : ℝ) / (intWordToInt q.num : ℝ)
      ≤ (wordToNat q.den : ℝ) / 1 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one hnum1
    _ = (wordToNat q.den : ℝ) := div_one _
    _ < (2 : ℝ) ^ (w + 1) := hden

lemma Valid.T_lt_pow {inp : GradFiniteInput M B_tied w_in} (hV : inp.Valid) :
    inp.T < (2 : ℝ) ^ w_in := ratWord_lt_pow hV.T_num_pos hV.T_den_pos

lemma Valid.kappa_lt_pow {inp : GradFiniteInput M B_tied w_in} (hV : inp.Valid) :
    inp.kappa < (2 : ℝ) ^ w_in := ratWord_lt_pow hV.kappa_num_pos hV.kappa_den_pos

lemma Valid.inv_eps_lt_pow {inp : GradFiniteInput M B_tied w_in} (hV : inp.Valid) :
    inp.eps⁻¹ < (2 : ℝ) ^ (w_in + 1) := inv_ratWord_lt_pow hV.eps_num_pos hV.eps_den_pos

lemma Valid.betaMat_abs_le {inp : GradFiniteInput M B_tied w_in} (hV : inp.Valid)
    (b : Fin B_tied) (j : Fin M) : |inp.betaMat b j| ≤ inp.beta :=
  (Finset.single_le_sum (fun i _ => abs_nonneg (inp.betaMat b i)) (Finset.mem_univ j)).trans (hV.beta_row b)

end GradFiniteInput

/-! ### 2B. Exact Specs & All-Branch Costs of `ramCheckEarlyA`, `ramFoldedMedian`, `ramCheckStage1Stop`, `ramLeastOddAmp` -/

lemma ramCheckEarlyA_ramZero {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in) :
    (ramCheckEarlyA inp).cost.ramReads = 0 ∧
    (ramCheckEarlyA inp).cost.ramWrites = 0 ∧
    (ramCheckEarlyA inp).cost.ramBitCost = 0 := by
  simp only [ramCheckEarlyA, RAMComp.bind_cost, ctrl_ramBitCmp_cost,
    RAMCost.add_ramReads, RAMCost.add_ramWrites, RAMCost.add_ramBitCost,
    RAMCost.ofBits_ramReads, RAMCost.ofBits_ramWrites, RAMCost.ofBits_ramBitCost,
    ramMulTrunc_ramReads, ramMulTrunc_ramWrites, ramMulTrunc_ramBitCost, and_self]

lemma ramCheckEarlyA_totalOps_le {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in) :
    (ramCheckEarlyA inp).cost.totalOps ≤ 300 * (earlyCheckWidth w_in) ^ 2 := by
  simp only [ramCheckEarlyA, RAMComp.bind_cost, ctrl_ramBitCmp_cost,
    RAMCost.add_totalOps, RAMCost.ofBits_totalOps]
  set W := earlyCheckWidth w_in
  refine (Nat.add_le_add (ramMulTrunc_totalOps_le W _ _)
    (Nat.add_le_add (ramMulTrunc_totalOps_le W _ _)
    (Nat.add_le_add (ramMulTrunc_totalOps_le W _ _)
    (Nat.add_le_add (ramMulTrunc_totalOps_le W _ _)
    (Nat.add_le_add (ramMulTrunc_totalOps_le W _ _)
    (Nat.add_le_add (ramMulTrunc_totalOps_le W _ _)
      (bitCmp_steps_le W _ _))))))).trans ?_
  have hW4 : 4 ≤ W := by dsimp only [W, earlyCheckWidth]; omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W (by omega)
  omega

/-- Exactness of `ramCheckEarlyA` (ZERO rounding error, exact on tie `A = 1`!). -/
theorem ramCheckEarlyA_val {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in)
    (hV : inp.Valid) :
    (ramCheckEarlyA inp).val = decide (inp.A ≤ 1) := by
  simp only [ramCheckEarlyA, RAMComp.bind_val, ctrl_ramBitCmp_val, bitCmp_val]
  set W := earlyCheckWidth w_in
  have hW_ge : w_in + 1 ≤ W := by dsimp only [W, earlyCheckWidth]; omega
  have hbN_lt : wordToNat inp.beta_w.num < 2 ^ w_in := wordToNat_lt_half_of_nonneg _ hV.beta_num_pos.le
  have htN_lt : wordToNat inp.T_w.num < 2 ^ w_in := wordToNat_lt_half_of_nonneg _ hV.T_num_pos.le
  have hlN_lt : wordToNat inp.lam_w.num < 2 ^ w_in := wordToNat_lt_half_of_nonneg _ hV.lam_num_pos.le
  have heN_lt : wordToNat inp.eps_w.num < 2 ^ w_in := wordToNat_lt_half_of_nonneg _ hV.eps_num_pos.le
  have heD_lt : wordToNat inp.eps_w.den < 2 ^ (w_in + 1) := wordToNat_lt _
  have hbD_lt : wordToNat inp.beta_w.den < 2 ^ (w_in + 1) := wordToNat_lt _
  have htD_lt : wordToNat inp.T_w.den < 2 ^ (w_in + 1) := wordToNat_lt _
  have hlD_lt : wordToNat inp.lam_w.den < 2 ^ (w_in + 1) := wordToNat_lt _
  have hr_bN : wordToNat (wireResizeWord W inp.beta_w.num) = wordToNat inp.beta_w.num := wordToNat_wireResize_of_le hW_ge _
  have hr_tN : wordToNat (wireResizeWord W inp.T_w.num) = wordToNat inp.T_w.num := wordToNat_wireResize_of_le hW_ge _
  have hr_lN : wordToNat (wireResizeWord W inp.lam_w.num) = wordToNat inp.lam_w.num := wordToNat_wireResize_of_le hW_ge _
  have hr_eD : wordToNat (wireResizeWord W inp.eps_w.den) = wordToNat inp.eps_w.den := wordToNat_wireResize_of_le hW_ge _
  have hr_eN : wordToNat (wireResizeWord W inp.eps_w.num) = wordToNat inp.eps_w.num := wordToNat_wireResize_of_le hW_ge _
  have hr_bD : wordToNat (wireResizeWord W inp.beta_w.den) = wordToNat inp.beta_w.den := wordToNat_wireResize_of_le hW_ge _
  have hr_tD : wordToNat (wireResizeWord W inp.T_w.den) = wordToNat inp.T_w.den := wordToNat_wireResize_of_le hW_ge _
  have hr_lD : wordToNat (wireResizeWord W inp.lam_w.den) = wordToNat inp.lam_w.den := wordToNat_wireResize_of_le hW_ge _
  have h2_lhs : wordToNat inp.beta_w.num * wordToNat inp.T_w.num < 2 ^ (2 * w_in) := by
    rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' hbN_lt htN_lt
  have h3_lhs : wordToNat inp.beta_w.num * wordToNat inp.T_w.num * wordToNat inp.lam_w.num < 2 ^ (3 * w_in) := by
    rw [show 3 * w_in = 2 * w_in + w_in by omega, pow_add]; exact Nat.mul_lt_mul'' h2_lhs hlN_lt
  have h4_lhs : wordToNat inp.beta_w.num * wordToNat inp.T_w.num * wordToNat inp.lam_w.num * wordToNat inp.eps_w.den <
      2 ^ (4 * w_in + 1) := by
    rw [show 4 * w_in + 1 = 3 * w_in + (w_in + 1) by omega, pow_add]; exact Nat.mul_lt_mul'' h3_lhs heD_lt
  have hW_pow2 : 2 ^ (2 * w_in) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, earlyCheckWidth]; omega)
  have hW_pow3 : 2 ^ (3 * w_in) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, earlyCheckWidth]; omega)
  have hW_pow41 : 2 ^ (4 * w_in + 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, earlyCheckWidth]; omega)
  set bt := (ramMulTrunc W (wireResizeWord W inp.beta_w.num) (wireResizeWord W inp.T_w.num)).val
  have hbt : wordToNat bt = wordToNat inp.beta_w.num * wordToNat inp.T_w.num := by
    dsimp only [bt]
    rw [wordToNat_ramMulTrunc _ _ (by rw [hr_bN, hr_tN]; exact lt_of_lt_of_le h2_lhs hW_pow2), hr_bN, hr_tN]
  set btl := (ramMulTrunc W bt (wireResizeWord W inp.lam_w.num)).val
  have hbtl : wordToNat btl = wordToNat inp.beta_w.num * wordToNat inp.T_w.num * wordToNat inp.lam_w.num := by
    dsimp only [btl]
    rw [wordToNat_ramMulTrunc _ _ (by rw [hbt, hr_lN]; exact lt_of_lt_of_le h3_lhs hW_pow3), hbt, hr_lN]
  set btle := (ramMulTrunc W btl (wireResizeWord W inp.eps_w.den)).val
  have hbtle : wordToNat btle = wordToNat inp.beta_w.num * wordToNat inp.T_w.num * wordToNat inp.lam_w.num * wordToNat inp.eps_w.den := by
    dsimp only [btle]
    rw [wordToNat_ramMulTrunc _ _ (by rw [hbtl, hr_eD]; exact lt_of_lt_of_le h4_lhs hW_pow41), hbtl, hr_eD]
  have hlhs : wordToNat (wireShiftLeft W 1 btle) =
      2 * (wordToNat inp.beta_w.num * wordToNat inp.T_w.num * wordToNat inp.lam_w.num * wordToNat inp.eps_w.den) := by
    rw [wordToNat_wireShiftLeft_of_lt btle (by rw [hbtle]; exact h4_lhs) (by dsimp only [W, earlyCheckWidth]; omega),
      hbtle, pow_one]
  -- RHS product
  have h2_rhs : wordToNat inp.eps_w.num * wordToNat inp.beta_w.den < 2 ^ (2 * w_in + 1) := by
    rw [show 2 * w_in + 1 = w_in + (w_in + 1) by omega, pow_add]; exact Nat.mul_lt_mul'' heN_lt hbD_lt
  have h3_rhs : wordToNat inp.eps_w.num * wordToNat inp.beta_w.den * wordToNat inp.T_w.den < 2 ^ (3 * w_in + 2) := by
    rw [show 3 * w_in + 2 = (2 * w_in + 1) + (w_in + 1) by omega, pow_add]; exact Nat.mul_lt_mul'' h2_rhs htD_lt
  have h4_rhs : wordToNat inp.eps_w.num * wordToNat inp.beta_w.den * wordToNat inp.T_w.den * wordToNat inp.lam_w.den <
      2 ^ (4 * w_in + 3) := by
    rw [show 4 * w_in + 3 = (3 * w_in + 2) + (w_in + 1) by omega, pow_add]; exact Nat.mul_lt_mul'' h3_rhs hlD_lt
  have hW_pow21 : 2 ^ (2 * w_in + 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, earlyCheckWidth]; omega)
  have hW_pow32 : 2 ^ (3 * w_in + 2) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, earlyCheckWidth]; omega)
  have hW_pow43 : 2 ^ (4 * w_in + 3) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, earlyCheckWidth]; omega)
  set eb := (ramMulTrunc W (wireResizeWord W inp.eps_w.num) (wireResizeWord W inp.beta_w.den)).val
  have heb : wordToNat eb = wordToNat inp.eps_w.num * wordToNat inp.beta_w.den := by
    dsimp only [eb]
    rw [wordToNat_ramMulTrunc _ _ (by rw [hr_eN, hr_bD]; exact lt_of_lt_of_le h2_rhs hW_pow21), hr_eN, hr_bD]
  set ebt := (ramMulTrunc W eb (wireResizeWord W inp.T_w.den)).val
  have hebt : wordToNat ebt = wordToNat inp.eps_w.num * wordToNat inp.beta_w.den * wordToNat inp.T_w.den := by
    dsimp only [ebt]
    rw [wordToNat_ramMulTrunc _ _ (by rw [heb, hr_tD]; exact lt_of_lt_of_le h3_rhs hW_pow32), heb, hr_tD]
  set ebtl := (ramMulTrunc W ebt (wireResizeWord W inp.lam_w.den)).val
  have hrhs : wordToNat ebtl = wordToNat inp.eps_w.num * wordToNat inp.beta_w.den * wordToNat inp.T_w.den * wordToNat inp.lam_w.den := by
    dsimp only [ebtl]
    rw [wordToNat_ramMulTrunc _ _ (by rw [hebt, hr_lD]; exact lt_of_lt_of_le h4_rhs hW_pow43), hebt, hr_lD]
  rw [hlhs, hrhs]
  have hiff : 2 * (wordToNat inp.beta_w.num * wordToNat inp.T_w.num * wordToNat inp.lam_w.num * wordToNat inp.eps_w.den) ≤
      wordToNat inp.eps_w.num * wordToNat inp.beta_w.den * wordToNat inp.T_w.den * wordToNat inp.lam_w.den ↔
      inp.A ≤ 1 := by
    rw [hV.A_eq]
    unfold GradFiniteInput.beta GradFiniteInput.L GradFiniteInput.lam GradFiniteInput.T GradFiniteInput.eps ratWordToReal
    have hbN : (intWordToInt inp.beta_w.num : ℝ) = (wordToNat inp.beta_w.num : ℝ) := by
      exact_mod_cast (wordToNat_eq_intWordToInt_of_nonneg _ hV.beta_num_pos.le).symm
    have htN : (intWordToInt inp.T_w.num : ℝ) = (wordToNat inp.T_w.num : ℝ) := by
      exact_mod_cast (wordToNat_eq_intWordToInt_of_nonneg _ hV.T_num_pos.le).symm
    have hlN : (intWordToInt inp.lam_w.num : ℝ) = (wordToNat inp.lam_w.num : ℝ) := by
      exact_mod_cast (wordToNat_eq_intWordToInt_of_nonneg _ hV.lam_num_pos.le).symm
    have heN : (intWordToInt inp.eps_w.num : ℝ) = (wordToNat inp.eps_w.num : ℝ) := by
      exact_mod_cast (wordToNat_eq_intWordToInt_of_nonneg _ hV.eps_num_pos.le).symm
    rw [hbN, htN, hlN, heN]
    have hbD : (0 : ℝ) < (wordToNat inp.beta_w.den : ℝ) := Nat.cast_pos.mpr hV.beta_den_pos
    have htD : (0 : ℝ) < (wordToNat inp.T_w.den : ℝ) := Nat.cast_pos.mpr hV.T_den_pos
    have hlD : (0 : ℝ) < (wordToNat inp.lam_w.den : ℝ) := Nat.cast_pos.mpr hV.lam_den_pos
    have heD : (0 : ℝ) < (wordToNat inp.eps_w.den : ℝ) := Nat.cast_pos.mpr hV.eps_den_pos
    have heNpos : (0 : ℝ) < (wordToNat inp.eps_w.num : ℝ) := by rw [← heN]; exact_mod_cast hV.eps_num_pos
    have hrew : 2 * ((wordToNat inp.beta_w.num : ℝ) / (wordToNat inp.beta_w.den : ℝ)) *
        (((wordToNat inp.lam_w.num : ℝ) / (wordToNat inp.lam_w.den : ℝ)) *
         ((wordToNat inp.T_w.num : ℝ) / (wordToNat inp.T_w.den : ℝ)) /
         ((wordToNat inp.eps_w.num : ℝ) / (wordToNat inp.eps_w.den : ℝ))) =
        (2 * ((wordToNat inp.beta_w.num : ℝ) * (wordToNat inp.T_w.num : ℝ) *
          (wordToNat inp.lam_w.num : ℝ) * (wordToNat inp.eps_w.den : ℝ))) /
        ((wordToNat inp.eps_w.num : ℝ) * (wordToNat inp.beta_w.den : ℝ) *
          (wordToNat inp.T_w.den : ℝ) * (wordToNat inp.lam_w.den : ℝ)) := by
      field_simp [hbD.ne', htD.ne', hlD.ne', heD.ne', heNpos.ne']
    rw [hrew, div_le_one (by positivity)]
    exact_mod_cast Iff.rfl
  by_cases h : inp.A ≤ 1
  · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
  · rw [decide_eq_false (mt hiff.mp h), decide_eq_false h]

lemma ramFoldQpeRun_val (m_bits : ℕ) (y : Fin (2 ^ m_bits)) :
    wordToNat (ramFoldQpeRun m_bits y).val = min y.val (2 ^ m_bits - y.val) ∧
    (wordToNat (ramFoldQpeRun m_bits y).val : ℝ) / (2 : ℝ) ^ m_bits = circTurnDist y := by
  simp only [ramFoldQpeRun, RAMComp.bind_val, ctrl_ramRippleSub_val, ctrl_ramBitCmp_val,
    ctrl_ramWordMux_val, wordMux_val, bitCmp_val]
  have hy_lt : y.val < 2 ^ (m_bits + 1) :=
    lt_trans y.isLt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m_bits))
  have hfull_lt : 2 ^ m_bits < 2 ^ (m_bits + 1) :=
    Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m_bits)
  have hyw : wordToNat (natToWord (m_bits + 1) y.val) = y.val := wordToNat_natToWord_of_lt hy_lt
  have hfw : wordToNat (natToWord (m_bits + 1) (2 ^ m_bits)) = 2 ^ m_bits := wordToNat_natToWord_of_lt hfull_lt
  have hsub := rippleSub_spec (m_bits + 1) (natToWord (m_bits + 1) (2 ^ m_bits))
    (natToWord (m_bits + 1) y.val) false
  rw [hfw, hyw] at hsub
  have hbout0 : (rippleSub (m_bits + 1) (natToWord (m_bits + 1) (2 ^ m_bits))
      (natToWord (m_bits + 1) y.val) false).val.2.toNat = 0 := by
    cases hb : (rippleSub (m_bits + 1) (natToWord (m_bits + 1) (2 ^ m_bits))
      (natToWord (m_bits + 1) y.val) false).val.2
    · rfl
    · rw [hb] at hsub; simp only [Bool.toNat_true, mul_one, Bool.toNat_false, add_zero] at hsub
      have hlt := wordToNat_lt (rippleSub (m_bits + 1) (natToWord (m_bits + 1) (2 ^ m_bits))
        (natToWord (m_bits + 1) y.val) false).val.1
      have := y.isLt; omega
  have hcomp : wordToNat (rippleSub (m_bits + 1) (natToWord (m_bits + 1) (2 ^ m_bits))
      (natToWord (m_bits + 1) y.val) false).val.1 = 2 ^ m_bits - y.val := by
    rw [hbout0, mul_zero, add_zero] at hsub; simp only [Bool.toNat_false, add_zero] at hsub; omega
  have hmin : wordToNat (if decide (wordToNat (natToWord (m_bits + 1) y.val) ≤
      wordToNat (rippleSub (m_bits + 1) (natToWord (m_bits + 1) (2 ^ m_bits))
        (natToWord (m_bits + 1) y.val) false).val.1) = true then
      natToWord (m_bits + 1) y.val
    else (rippleSub (m_bits + 1) (natToWord (m_bits + 1) (2 ^ m_bits))
      (natToWord (m_bits + 1) y.val) false).val.1) = min y.val (2 ^ m_bits - y.val) := by
    rw [hyw, hcomp]
    by_cases hle : y.val ≤ 2 ^ m_bits - y.val
    · rw [decide_eq_true hle, ite_eq_left rfl, hyw, min_eq_left hle]
    · rw [decide_eq_false hle, ite_eq_right Bool.false_ne_true, hcomp, min_eq_right (by omega)]
  refine ⟨hmin, ?_⟩
  rw [hmin]
  unfold circTurnDist
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m_bits := by positivity
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  by_cases hle : y.val ≤ 2 ^ m_bits - y.val
  · rw [min_eq_left hle]
    have hR : (y.val : ℝ) / (2 : ℝ) ^ m_bits ≤ 1 - (y.val : ℝ) / (2 : ℝ) ^ m_bits := by
      have hnat : (y.val : ℝ) + (y.val : ℝ) ≤ (2 : ℝ) ^ m_bits := by
        exact_mod_cast (show y.val + y.val ≤ 2 ^ m_bits by omega)
      rw [le_sub_iff_add_le, ← add_div, div_le_one h2m]; exact hnat
    rw [min_eq_left hR]
  · rw [min_eq_right (by omega), Nat.cast_sub y.isLt.le, Nat.cast_pow, Nat.cast_ofNat,
      sub_div, div_self h2m.ne']
    have hR : 1 - (y.val : ℝ) / (2 : ℝ) ^ m_bits ≤ (y.val : ℝ) / (2 : ℝ) ^ m_bits := by
      have hnat : (2 : ℝ) ^ m_bits ≤ (y.val : ℝ) + (y.val : ℝ) := by
        exact_mod_cast (show 2 ^ m_bits ≤ y.val + y.val by omega)
      rw [sub_le_iff_le_add, ← add_div, one_le_div h2m]; exact hnat
    rw [min_eq_right hR]

lemma ramFoldQpeRun_totalOps_le (m_bits : ℕ) (y : Fin (2 ^ m_bits)) :
    (ramFoldQpeRun m_bits y).cost.totalOps ≤ 16 * (m_bits + 1) := by
  simp only [ramFoldQpeRun, RAMComp.bind_cost, ctrl_ramRippleSub_cost, ctrl_ramBitCmp_cost,
    ctrl_ramWordMux_cost, RAMCost.add_totalOps, RAMCost.ofBits_totalOps, rippleSub_steps, wordMux_steps]
  refine (Nat.add_le_add le_rfl (Nat.add_le_add (bitCmp_steps_le (m_bits + 1) _ _) le_rfl)).trans ?_
  omega

/-- Exact value of `ramFoldedMedian` (matches `realMedian (circTurnDist ∘ runs)` identically
    including ALL ties, via `RAMBitModel.ramRadixOrderStat`!). -/
theorem ramFoldedMedian_val (m_bits k_med : ℕ)
    (runs : Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) :
    wordToNat (ramFoldedMedian m_bits k_med runs).val ≤ 2 ^ m_bits ∧
    (wordToNat (ramFoldedMedian m_bits k_med runs).val : ℝ) / (2 : ℝ) ^ m_bits =
      realMedian (fun i => circTurnDist (runs i)) := by
  simp only [ramFoldedMedian, RAMComp.bind_val]
  let folded : Fin (2 * k_med + 1) → BitWord (m_bits + 1) := fun i => (ramFoldQpeRun m_bits (runs i)).val
  have hbuild : (RAMComp.buildArray (2 * k_med + 1) (Nat.clog 2 (max 2 (2 * k_med + 1))) (m_bits + 1)
      fun i => ramFoldQpeRun m_bits (runs i)).val = folded :=
    funext fun i => RAMComp.buildArray_val _ _ _ _ i
  rw [hbuild]
  have heq_ord : (ramRadixOrderStat (2 * k_med + 1) (m_bits + 1) (k_med + 1) folded).val =
      (bitMedianNat k_med (m_bits + 1) folded).val :=
    ramRadixOrderStat_eq_bitOrderStat folded (by omega) (by omega)
  rw [heq_ord]
  have hmed := bitMedianNat_eq_realMedian k_med (m_bits + 1) m_bits folded
  have hfn : (fun r => (wordToNat (folded r) : ℝ) / (2 : ℝ) ^ m_bits) =
      (fun i => circTurnDist (runs i)) := funext fun i => (ramFoldQpeRun_val m_bits (runs i)).2
  rw [hfn] at hmed
  refine ⟨?_, hmed⟩
  have hhalf : (wordToNat (bitMedianNat k_med (m_bits + 1) folded).val : ℝ) / (2 : ℝ) ^ m_bits ≤ 1 / 2 := by
    rw [hmed]
    have hall : ∀ i, circTurnDist (runs i) ≤ 1 / 2 := fun i => by
      unfold circTurnDist
      rcases le_total ((runs i).val / ((2 ^ m_bits : ℕ) : ℝ)) (1 / 2) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    unfold realMedian
    set L := (List.ofFn (fun i => circTurnDist (runs i))).mergeSort (· ≤ ·)
    have hlen : k_med < L.length := by
      have : L.length = 2 * k_med + 1 := by rw [List.length_mergeSort, List.length_ofFn]
      omega
    rw [List.getD_eq_getElem L 0 hlen]
    have hmem : L[k_med] ∈ List.ofFn (fun i => circTurnDist (runs i)) :=
      (List.mergeSort_perm _ _).subset (List.getElem_mem hlen)
    rcases List.mem_ofFn.mp hmem with ⟨i, hi⟩
    rw [← hi]; exact hall i
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m_bits := by positivity
  have hR : (wordToNat (bitMedianNat k_med (m_bits + 1) folded).val : ℝ) ≤ (2 : ℝ) ^ m_bits := by
    have := (div_le_iff₀ h2m).mp hhalf; linarith
  exact_mod_cast hR

lemma ramFoldedMedian_totalOps_le (m_bits k_med : ℕ)
    (runs : Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) :
    (ramFoldedMedian m_bits k_med runs).cost.totalOps ≤
      (2 * k_med + 1) * (16 * (m_bits + 1) + max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + (m_bits + 1))) +
      (m_bits + 1) * ((2 * k_med + 1) *
        (12 + 4 * max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + (m_bits + 1)) +
              4 * max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + 1)) +
        18 * (Nat.clog 2 ((2 * k_med + 1) + 1) + 1) + 1) := by
  simp only [ramFoldedMedian, RAMComp.bind_cost, RAMCost.add_totalOps]
  exact Nat.add_le_add
    (RAMComp.buildArray_totalOps_le (2 * k_med + 1) (Nat.clog 2 (max 2 (2 * k_med + 1)))
      (m_bits + 1) (fun i => ramFoldQpeRun m_bits (runs i)) (16 * (m_bits + 1))
      (fun i => ramFoldQpeRun_totalOps_le m_bits (runs i)))
    (ramRadixOrderStat_totalOps_le (2 * k_med + 1) (m_bits + 1) (k_med + 1) _)

lemma ramCheckStage1Stop_ramZero {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in)
    (m_bits : ℕ) (d_med : BitWord (m_bits + 1)) :
    (ramCheckStage1Stop inp m_bits d_med).cost.ramReads = 0 ∧
    (ramCheckStage1Stop inp m_bits d_med).cost.ramWrites = 0 ∧
    (ramCheckStage1Stop inp m_bits d_med).cost.ramBitCost = 0 := by
  simp only [ramCheckStage1Stop, RAMComp.bind_cost, ctrl_ramBitCmp_cost,
    RAMCost.add_ramReads, RAMCost.add_ramWrites, RAMCost.add_ramBitCost,
    RAMCost.ofBits_ramReads, RAMCost.ofBits_ramWrites, RAMCost.ofBits_ramBitCost,
    ramMulTrunc_ramReads, ramMulTrunc_ramWrites, ramMulTrunc_ramBitCost, and_self]

lemma ramCheckStage1Stop_totalOps_le {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in)
    (m_bits : ℕ) (d_med : BitWord (m_bits + 1)) :
    (ramCheckStage1Stop inp m_bits d_med).cost.totalOps ≤ 400 * (stage1StopWidth w_in m_bits) ^ 2 := by
  simp only [ramCheckStage1Stop, RAMComp.bind_cost, ctrl_ramBitCmp_cost,
    RAMCost.add_totalOps, RAMCost.ofBits_totalOps]
  set W := stage1StopWidth w_in m_bits
  refine (Nat.add_le_add (ramMulTrunc_totalOps_le W _ _)
    (Nat.add_le_add (ramMulTrunc_totalOps_le W _ _)
    (Nat.add_le_add (ramMulTrunc_totalOps_le W _ _)
    (Nat.add_le_add (ramMulTrunc_totalOps_le W _ _)
    (Nat.add_le_add (ramMulTrunc_totalOps_le W _ _)
    (Nat.add_le_add (ramMulTrunc_totalOps_le W _ _)
    (Nat.add_le_add (ramMulTrunc_totalOps_le W _ _)
      (bitCmp_steps_le W _ _)))))))).trans ?_
  have hW8 : 8 ≤ W := by dsimp only [W, stage1StopWidth]; omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W (by omega)
  omega

/-- Exactness of `ramCheckStage1Stop` (ZERO rounding error, exact on tie `A * t̂ = 1/4`!). -/
theorem ramCheckStage1Stop_val {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in)
    (hV : inp.Valid) (m_bits : ℕ) (d_med : BitWord (m_bits + 1)) :
    (ramCheckStage1Stop inp m_bits d_med).val =
      decide (inp.A * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits) ≤ 1 / 4) := by
  simp only [ramCheckStage1Stop, RAMComp.bind_val, ctrl_ramBitCmp_val, bitCmp_val]
  set W := stage1StopWidth w_in m_bits
  have hW_in : w_in + 1 ≤ W := by dsimp only [W, stage1StopWidth]; omega
  have hW_m : m_bits + 1 ≤ W := by dsimp only [W, stage1StopWidth]; omega
  have hbN_lt : wordToNat inp.beta_w.num < 2 ^ w_in := wordToNat_lt_half_of_nonneg _ hV.beta_num_pos.le
  have htN_lt : wordToNat inp.T_w.num < 2 ^ w_in := wordToNat_lt_half_of_nonneg _ hV.T_num_pos.le
  have hlN_lt : wordToNat inp.lam_w.num < 2 ^ w_in := wordToNat_lt_half_of_nonneg _ hV.lam_num_pos.le
  have heN_lt : wordToNat inp.eps_w.num < 2 ^ w_in := wordToNat_lt_half_of_nonneg _ hV.eps_num_pos.le
  have heD_lt : wordToNat inp.eps_w.den < 2 ^ (w_in + 1) := wordToNat_lt _
  have hbD_lt : wordToNat inp.beta_w.den < 2 ^ (w_in + 1) := wordToNat_lt _
  have htD_lt : wordToNat inp.T_w.den < 2 ^ (w_in + 1) := wordToNat_lt _
  have hlD_lt : wordToNat inp.lam_w.den < 2 ^ (w_in + 1) := wordToNat_lt _
  have hd_lt : wordToNat d_med < 2 ^ (m_bits + 1) := wordToNat_lt _
  have hr_bN : wordToNat (wireResizeWord W inp.beta_w.num) = wordToNat inp.beta_w.num := wordToNat_wireResize_of_le hW_in _
  have hr_tN : wordToNat (wireResizeWord W inp.T_w.num) = wordToNat inp.T_w.num := wordToNat_wireResize_of_le hW_in _
  have hr_lN : wordToNat (wireResizeWord W inp.lam_w.num) = wordToNat inp.lam_w.num := wordToNat_wireResize_of_le hW_in _
  have hr_eD : wordToNat (wireResizeWord W inp.eps_w.den) = wordToNat inp.eps_w.den := wordToNat_wireResize_of_le hW_in _
  have hr_d : wordToNat (wireResizeWord W d_med) = wordToNat d_med := wordToNat_wireResize_of_le hW_m _
  have hr_eN : wordToNat (wireResizeWord W inp.eps_w.num) = wordToNat inp.eps_w.num := wordToNat_wireResize_of_le hW_in _
  have hr_bD : wordToNat (wireResizeWord W inp.beta_w.den) = wordToNat inp.beta_w.den := wordToNat_wireResize_of_le hW_in _
  have hr_tD : wordToNat (wireResizeWord W inp.T_w.den) = wordToNat inp.T_w.den := wordToNat_wireResize_of_le hW_in _
  have hr_lD : wordToNat (wireResizeWord W inp.lam_w.den) = wordToNat inp.lam_w.den := wordToNat_wireResize_of_le hW_in _
  have h2_lhs : wordToNat inp.beta_w.num * wordToNat inp.T_w.num < 2 ^ (2 * w_in) := by
    rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' hbN_lt htN_lt
  have h3_lhs : wordToNat inp.beta_w.num * wordToNat inp.T_w.num * wordToNat inp.lam_w.num < 2 ^ (3 * w_in) := by
    rw [show 3 * w_in = 2 * w_in + w_in by omega, pow_add]; exact Nat.mul_lt_mul'' h2_lhs hlN_lt
  have h4_lhs : wordToNat inp.beta_w.num * wordToNat inp.T_w.num * wordToNat inp.lam_w.num * wordToNat inp.eps_w.den <
      2 ^ (4 * w_in + 1) := by
    rw [show 4 * w_in + 1 = 3 * w_in + (w_in + 1) by omega, pow_add]; exact Nat.mul_lt_mul'' h3_lhs heD_lt
  have h5_lhs : wordToNat inp.beta_w.num * wordToNat inp.T_w.num * wordToNat inp.lam_w.num *
      wordToNat inp.eps_w.den * wordToNat d_med < 2 ^ (4 * w_in + m_bits + 2) := by
    rw [show 4 * w_in + m_bits + 2 = (4 * w_in + 1) + (m_bits + 1) by omega, pow_add]
    exact Nat.mul_lt_mul'' h4_lhs hd_lt
  have hWp2 : 2 ^ (2 * w_in) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, stage1StopWidth]; omega)
  have hWp3 : 2 ^ (3 * w_in) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, stage1StopWidth]; omega)
  have hWp41 : 2 ^ (4 * w_in + 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, stage1StopWidth]; omega)
  have hWp5 : 2 ^ (4 * w_in + m_bits + 2) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, stage1StopWidth]; omega)
  set bt := (ramMulTrunc W (wireResizeWord W inp.beta_w.num) (wireResizeWord W inp.T_w.num)).val
  have hbt : wordToNat bt = wordToNat inp.beta_w.num * wordToNat inp.T_w.num := by
    dsimp only [bt]
    rw [wordToNat_ramMulTrunc _ _ (by rw [hr_bN, hr_tN]; exact lt_of_lt_of_le h2_lhs hWp2), hr_bN, hr_tN]
  set btl := (ramMulTrunc W bt (wireResizeWord W inp.lam_w.num)).val
  have hbtl : wordToNat btl = wordToNat inp.beta_w.num * wordToNat inp.T_w.num * wordToNat inp.lam_w.num := by
    dsimp only [btl]
    rw [wordToNat_ramMulTrunc _ _ (by rw [hbt, hr_lN]; exact lt_of_lt_of_le h3_lhs hWp3), hbt, hr_lN]
  set btle := (ramMulTrunc W btl (wireResizeWord W inp.eps_w.den)).val
  have hbtle : wordToNat btle = wordToNat inp.beta_w.num * wordToNat inp.T_w.num * wordToNat inp.lam_w.num * wordToNat inp.eps_w.den := by
    dsimp only [btle]
    rw [wordToNat_ramMulTrunc _ _ (by rw [hbtl, hr_eD]; exact lt_of_lt_of_le h4_lhs hWp41), hbtl, hr_eD]
  set btled := (ramMulTrunc W btle (wireResizeWord W d_med)).val
  have hbtled : wordToNat btled = wordToNat inp.beta_w.num * wordToNat inp.T_w.num * wordToNat inp.lam_w.num *
      wordToNat inp.eps_w.den * wordToNat d_med := by
    dsimp only [btled]
    rw [wordToNat_ramMulTrunc _ _ (by rw [hbtle, hr_d]; exact lt_of_lt_of_le h5_lhs hWp5), hbtle, hr_d]
  have hlhs : wordToNat (wireShiftLeft W 3 btled) =
      8 * (wordToNat inp.beta_w.num * wordToNat inp.T_w.num * wordToNat inp.lam_w.num *
        wordToNat inp.eps_w.den * wordToNat d_med) := by
    rw [wordToNat_wireShiftLeft_of_lt btled (by rw [hbtled]; exact h5_lhs) (by dsimp only [W, stage1StopWidth]; omega),
      hbtled]; norm_num
  -- RHS product
  have h2_rhs : wordToNat inp.eps_w.num * wordToNat inp.beta_w.den < 2 ^ (2 * w_in + 1) := by
    rw [show 2 * w_in + 1 = w_in + (w_in + 1) by omega, pow_add]; exact Nat.mul_lt_mul'' heN_lt hbD_lt
  have h3_rhs : wordToNat inp.eps_w.num * wordToNat inp.beta_w.den * wordToNat inp.T_w.den < 2 ^ (3 * w_in + 2) := by
    rw [show 3 * w_in + 2 = (2 * w_in + 1) + (w_in + 1) by omega, pow_add]; exact Nat.mul_lt_mul'' h2_rhs htD_lt
  have h4_rhs : wordToNat inp.eps_w.num * wordToNat inp.beta_w.den * wordToNat inp.T_w.den * wordToNat inp.lam_w.den <
      2 ^ (4 * w_in + 3) := by
    rw [show 4 * w_in + 3 = (3 * w_in + 2) + (w_in + 1) by omega, pow_add]; exact Nat.mul_lt_mul'' h3_rhs hlD_lt
  have hWp21 : 2 ^ (2 * w_in + 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, stage1StopWidth]; omega)
  have hWp32 : 2 ^ (3 * w_in + 2) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, stage1StopWidth]; omega)
  have hWp43 : 2 ^ (4 * w_in + 3) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by dsimp only [W, stage1StopWidth]; omega)
  set eb := (ramMulTrunc W (wireResizeWord W inp.eps_w.num) (wireResizeWord W inp.beta_w.den)).val
  have heb : wordToNat eb = wordToNat inp.eps_w.num * wordToNat inp.beta_w.den := by
    dsimp only [eb]
    rw [wordToNat_ramMulTrunc _ _ (by rw [hr_eN, hr_bD]; exact lt_of_lt_of_le h2_rhs hWp21), hr_eN, hr_bD]
  set ebt := (ramMulTrunc W eb (wireResizeWord W inp.T_w.den)).val
  have hebt : wordToNat ebt = wordToNat inp.eps_w.num * wordToNat inp.beta_w.den * wordToNat inp.T_w.den := by
    dsimp only [ebt]
    rw [wordToNat_ramMulTrunc _ _ (by rw [heb, hr_tD]; exact lt_of_lt_of_le h3_rhs hWp32), heb, hr_tD]
  set ebtl := (ramMulTrunc W ebt (wireResizeWord W inp.lam_w.den)).val
  have hebtl : wordToNat ebtl = wordToNat inp.eps_w.num * wordToNat inp.beta_w.den * wordToNat inp.T_w.den * wordToNat inp.lam_w.den := by
    dsimp only [ebtl]
    rw [wordToNat_ramMulTrunc _ _ (by rw [hebt, hr_lD]; exact lt_of_lt_of_le h4_rhs hWp43), hebt, hr_lD]
  have hrhs : wordToNat (wireShiftLeft W m_bits ebtl) =
      2 ^ m_bits * (wordToNat inp.eps_w.num * wordToNat inp.beta_w.den * wordToNat inp.T_w.den * wordToNat inp.lam_w.den) := by
    rw [wordToNat_wireShiftLeft_of_lt ebtl (by rw [hebtl]; exact h4_rhs) (by dsimp only [W, stage1StopWidth]; omega), hebtl]
  rw [hlhs, hrhs]
  have hiff : 8 * (wordToNat inp.beta_w.num * wordToNat inp.T_w.num * wordToNat inp.lam_w.num *
      wordToNat inp.eps_w.den * wordToNat d_med) ≤
      2 ^ m_bits * (wordToNat inp.eps_w.num * wordToNat inp.beta_w.den * wordToNat inp.T_w.den * wordToNat inp.lam_w.den) ↔
      inp.A * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits) ≤ 1 / 4 := by
    rw [hV.A_eq]
    unfold GradFiniteInput.beta GradFiniteInput.L GradFiniteInput.lam GradFiniteInput.T GradFiniteInput.eps ratWordToReal
    have hbN : (intWordToInt inp.beta_w.num : ℝ) = (wordToNat inp.beta_w.num : ℝ) := by
      exact_mod_cast (wordToNat_eq_intWordToInt_of_nonneg _ hV.beta_num_pos.le).symm
    have htN : (intWordToInt inp.T_w.num : ℝ) = (wordToNat inp.T_w.num : ℝ) := by
      exact_mod_cast (wordToNat_eq_intWordToInt_of_nonneg _ hV.T_num_pos.le).symm
    have hlN : (intWordToInt inp.lam_w.num : ℝ) = (wordToNat inp.lam_w.num : ℝ) := by
      exact_mod_cast (wordToNat_eq_intWordToInt_of_nonneg _ hV.lam_num_pos.le).symm
    have heN : (intWordToInt inp.eps_w.num : ℝ) = (wordToNat inp.eps_w.num : ℝ) := by
      exact_mod_cast (wordToNat_eq_intWordToInt_of_nonneg _ hV.eps_num_pos.le).symm
    rw [hbN, htN, hlN, heN]
    have hbD : (0 : ℝ) < (wordToNat inp.beta_w.den : ℝ) := Nat.cast_pos.mpr hV.beta_den_pos
    have htD : (0 : ℝ) < (wordToNat inp.T_w.den : ℝ) := Nat.cast_pos.mpr hV.T_den_pos
    have hlD : (0 : ℝ) < (wordToNat inp.lam_w.den : ℝ) := Nat.cast_pos.mpr hV.lam_den_pos
    have heD : (0 : ℝ) < (wordToNat inp.eps_w.den : ℝ) := Nat.cast_pos.mpr hV.eps_den_pos
    have heNpos : (0 : ℝ) < (wordToNat inp.eps_w.num : ℝ) := by rw [← heN]; exact_mod_cast hV.eps_num_pos
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m_bits := by positivity
    have hrew : 2 * ((wordToNat inp.beta_w.num : ℝ) / (wordToNat inp.beta_w.den : ℝ)) *
        (((wordToNat inp.lam_w.num : ℝ) / (wordToNat inp.lam_w.den : ℝ)) *
         ((wordToNat inp.T_w.num : ℝ) / (wordToNat inp.T_w.den : ℝ)) /
         ((wordToNat inp.eps_w.num : ℝ) / (wordToNat inp.eps_w.den : ℝ))) *
        ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits) ≤ 1 / 4 ↔
        8 * ((wordToNat inp.beta_w.num : ℝ) * (wordToNat inp.T_w.num : ℝ) * (wordToNat inp.lam_w.num : ℝ) *
          (wordToNat inp.eps_w.den : ℝ) * (wordToNat d_med : ℝ)) ≤
        (2 : ℝ) ^ m_bits * ((wordToNat inp.eps_w.num : ℝ) * (wordToNat inp.beta_w.den : ℝ) *
          (wordToNat inp.T_w.den : ℝ) * (wordToNat inp.lam_w.den : ℝ)) := by
      have hlhs_eq : 2 * ((wordToNat inp.beta_w.num : ℝ) / (wordToNat inp.beta_w.den : ℝ)) *
          (((wordToNat inp.lam_w.num : ℝ) / (wordToNat inp.lam_w.den : ℝ)) *
           ((wordToNat inp.T_w.num : ℝ) / (wordToNat inp.T_w.den : ℝ)) /
           ((wordToNat inp.eps_w.num : ℝ) / (wordToNat inp.eps_w.den : ℝ))) *
          ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits) =
          (2 * ((wordToNat inp.beta_w.num : ℝ) * (wordToNat inp.T_w.num : ℝ) * (wordToNat inp.lam_w.num : ℝ) *
            (wordToNat inp.eps_w.den : ℝ) * (wordToNat d_med : ℝ))) /
          ((2 : ℝ) ^ m_bits * ((wordToNat inp.eps_w.num : ℝ) * (wordToNat inp.beta_w.den : ℝ) *
            (wordToNat inp.T_w.den : ℝ) * (wordToNat inp.lam_w.den : ℝ))) := by
        field_simp [hbD.ne', htD.ne', hlD.ne', heD.ne', heNpos.ne', h2m.ne']
      rw [hlhs_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
      constructor <;> intro h <;> linarith
    rw [hrew]
    exact_mod_cast Iff.rfl
  by_cases h : inp.A * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits) ≤ 1 / 4
  · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
  · rw [decide_eq_false (mt hiff.mp h), decide_eq_false h]

lemma ramLeastOddAmp_ramZero (m_bits : ℕ) (d_med : BitWord (m_bits + 1)) :
    (ramLeastOddAmp m_bits d_med).cost.ramReads = 0 ∧
    (ramLeastOddAmp m_bits d_med).cost.ramWrites = 0 ∧
    (ramLeastOddAmp m_bits d_med).cost.ramBitCost = 0 := by
  simp only [ramLeastOddAmp, RAMComp.bind_cost, ctrl_ramBitCmp_cost, ctrl_ramBOr_cost,
    ctrl_ramRippleAdd_cost, ctrl_ramRippleSub_cost, ctrl_ramWordMux_cost, ctrl_ramBinDivMod_cost,
    RAMCost.add_ramReads, RAMCost.add_ramWrites, RAMCost.add_ramBitCost,
    RAMCost.ofBits_ramReads, RAMCost.ofBits_ramWrites, RAMCost.ofBits_ramBitCost, and_self]

lemma ramLeastOddAmp_totalOps_le (m_bits : ℕ) (d_med : BitWord (m_bits + 1)) :
    (ramLeastOddAmp m_bits d_med).cost.totalOps ≤ 96 * (m_bits + 5) ^ 2 := by
  unfold ramLeastOddAmp
  let W := m_bits + 5
  have hstep : ∀ {α β : Type} (m : RAMComp α) (f : α → RAMComp β) {c₁ c₂ : ℕ},
      m.cost.totalOps ≤ c₁ → (∀ x, (f x).cost.totalOps ≤ c₂) → (m.bind f).cost.totalOps ≤ c₁ + c₂ :=
    fun {_ _} m f {_ _} h1 h2 => by
      simp only [RAMComp.bind_cost, RAMCost.add_totalOps]
      exact Nat.add_le_add h1 (h2 m.val)
  refine (hstep _ _ (by simpa [ctrl_ramBitCmp_cost] using bitCmp_steps_le W _ _) fun _ =>
    hstep _ _ (by simpa [ctrl_ramBitCmp_cost] using bitCmp_steps_le W _ _) fun _ =>
    hstep _ _ (by simp [ctrl_ramBOr_cost] : _ ≤ 1) fun _ =>
    hstep _ _ (by simp [ctrl_ramRippleAdd_cost, rippleAdd_steps]; dsimp only [W]; omega : _ ≤ 5 * W) fun _ =>
    hstep _ _ (by simp [ctrl_ramRippleSub_cost, rippleSub_steps]; dsimp only [W]; omega : _ ≤ 7 * W) fun _ =>
    hstep _ _ (by simp [ctrl_ramWordMux_cost, wordMux_steps]; dsimp only [W]; omega : _ ≤ 3 * W) fun _ =>
    hstep _ _ (by simpa [ctrl_ramBinDivMod_cost] using binDivMod_steps_le W _ _) fun _ =>
      (by simp [ctrl_ramWordMux_cost, wordMux_steps]; dsimp only [W]; omega : _ ≤ 3 * W)).trans ?_
  change _ ≤ 96 * W ^ 2
  have hW5 : 5 ≤ W := by dsimp only [W]; omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W (by omega)
  dsimp only [W] at hW5 hWsq ⊢
  omega

private lemma ramLeastOddAmp_ceil_eq (m_bits d : ℕ) (hd_pos : 0 < d) :
    (if d = 0 ∨ 2 ^ m_bits ≤ 4 * d then 0 else (2 ^ m_bits + 4 * d - 1) / (8 * d)) =
      Nat.ceil ((1 / (4 * ((d : ℝ) / (2 : ℝ) ^ m_bits)) - 1) / 2) := by
  have h2mR : (0 : ℝ) < (2 : ℝ) ^ m_bits := by positivity
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hval_eq : (1 / (4 * ((d : ℝ) / (2 : ℝ) ^ m_bits)) - 1) / 2 =
      ((2 : ℝ) ^ m_bits - 4 * (d : ℝ)) / (8 * (d : ℝ)) := by
    field_simp [h2mR.ne', hdR.ne']; ring
  rw [hval_eq]
  by_cases h4 : 2 ^ m_bits ≤ 4 * d
  · rw [ite_eq_left (Or.inr h4)]
    symm
    apply Nat.ceil_eq_zero.mpr
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have h4R : (2 : ℝ) ^ m_bits ≤ 4 * (d : ℝ) := by exact_mod_cast h4
    linarith
  · rw [ite_eq_right (by omega)]
    symm
    refine le_antisymm ?_ ?_
    · rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
      have hdm : 8 * d * ((2 ^ m_bits + 4 * d - 1) / (8 * d)) + (2 ^ m_bits + 4 * d - 1) % (8 * d) =
          2 ^ m_bits + 4 * d - 1 := Nat.div_add_mod _ _
      have hmod : (2 ^ m_bits + 4 * d - 1) % (8 * d) ≤ 8 * d - 1 :=
        Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))
      have hnat : 2 ^ m_bits - 4 * d ≤ ((2 ^ m_bits + 4 * d - 1) / (8 * d)) * (8 * d) := by
        rw [mul_comm ((2 ^ m_bits + 4 * d - 1) / (8 * d)) (8 * d)]; omega
      have hR : ((2 ^ m_bits - 4 * d : ℕ) : ℝ) ≤
          (((2 ^ m_bits + 4 * d - 1) / (8 * d) : ℕ) : ℝ) * (8 * (d : ℝ)) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] at hR
      linarith
    · by_contra hlt
      push Not at hlt
      have hle_sub : Nat.ceil (((2 : ℝ) ^ m_bits - 4 * (d : ℝ)) / (8 * (d : ℝ))) + 1 ≤
          (2 ^ m_bits + 4 * d - 1) / (8 * d) := by omega
      have hmul : (Nat.ceil (((2 : ℝ) ^ m_bits - 4 * (d : ℝ)) / (8 * (d : ℝ))) + 1) * (8 * d) ≤
          2 ^ m_bits + 4 * d - 1 :=
        (Nat.mul_le_mul_right (8 * d) hle_sub).trans (by rw [mul_comm]; exact Nat.mul_div_le _ _)
      have hceil_ge := Nat.le_ceil (((2 : ℝ) ^ m_bits - 4 * (d : ℝ)) / (8 * (d : ℝ)))
      have hceil_mul : (2 : ℝ) ^ m_bits - 4 * (d : ℝ) ≤
          (Nat.ceil (((2 : ℝ) ^ m_bits - 4 * (d : ℝ)) / (8 * (d : ℝ))) : ℝ) * (8 * (d : ℝ)) :=
        (div_le_iff₀ (by positivity)).mp hceil_ge
      have hmulR : ((Nat.ceil (((2 : ℝ) ^ m_bits - 4 * (d : ℝ)) / (8 * (d : ℝ))) + 1 : ℕ) : ℝ) * (8 * (d : ℝ)) ≤
          ((2 ^ m_bits + 4 * d - 1 : ℕ) : ℝ) := by exact_mod_cast hmul
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hmulR
      linarith

/-- Exact specification of `ramLeastOddAmp` (exact on EVERY integer tie AND safe `0` on `d_med = 0`). -/
theorem ramLeastOddAmp_val (m_bits : ℕ) (d_med : BitWord (m_bits + 1)) :
    let d := wordToNat d_med
    wordToNat (ramLeastOddAmp m_bits d_med).val =
      (if d = 0 ∨ 2 ^ m_bits ≤ 4 * d then 0 else (2 ^ m_bits + 4 * d - 1) / (8 * d)) ∧
    (0 < d → wordToNat (ramLeastOddAmp m_bits d_med).val =
      Nat.ceil ((1 / (4 * ((d : ℝ) / (2 : ℝ) ^ m_bits)) - 1) / 2)) := by
  intro d
  let W := m_bits + 5
  let dW := wireResizeWord W d_med
  let d4 := wireShiftLeft W 2 dW
  let d8 := wireShiftLeft W 3 dW
  let twoM := natToWord W (2 ^ m_bits)
  have hd_lt : d < 2 ^ (m_bits + 1) := wordToNat_lt d_med
  have hdW : wordToNat dW = d := wordToNat_wireResize_of_le (by omega) d_med
  have hd4 : wordToNat d4 = 4 * d := by
    dsimp only [d4]; rw [wordToNat_wireShiftLeft_of_lt _ (by rw [hdW]; exact hd_lt) (by omega), hdW]; norm_num
  have hd8 : wordToNat d8 = 8 * d := by
    dsimp only [d8]; rw [wordToNat_wireShiftLeft_of_lt _ (by rw [hdW]; exact hd_lt) (by omega), hdW]; norm_num
  have h2mW : wordToNat twoM = 2 ^ m_bits :=
    wordToNat_natToWord_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  have h1W : wordToNat (natToWord W 1) = 1 :=
    wordToNat_natToWord_of_lt (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ W)))
  have h0W : wordToNat (zeroWord W) = 0 := wordToNat_zeroWord W
  let sum1 := (RAMComp.ramRippleAdd W twoM d4 false).val
  have hsum1 : wordToNat sum1.1 = 2 ^ m_bits + 4 * d := by
    dsimp only [sum1]; rw [ctrl_ramRippleAdd_val]
    have hadd := rippleAdd_spec W twoM d4 false
    rw [h2mW, hd4] at hadd
    have hltW : 2 ^ m_bits + 4 * d < 2 ^ W := by
      have hpow : 2 ^ W = 32 * 2 ^ m_bits := by dsimp only [W]; rw [pow_add]; ring
      have hd_le : d < 2 * 2 ^ m_bits := by rw [pow_succ'] at hd_lt; exact hd_lt
      omega
    have hc0 : (rippleAdd W twoM d4 false).val.2.toNat = 0 := by
      cases hc : (rippleAdd W twoM d4 false).val.2
      · rfl
      · rw [hc] at hadd; simp only [Bool.toNat_true, mul_one, Bool.toNat_false, add_zero] at hadd; omega
    rw [hc0, mul_zero, add_zero] at hadd; simp only [Bool.toNat_false, add_zero] at hadd; exact hadd
  let num := (RAMComp.ramRippleSub W sum1.1 (natToWord W 1) false).val
  have hnum : wordToNat num.1 = 2 ^ m_bits + 4 * d - 1 := by
    dsimp only [num]; rw [ctrl_ramRippleSub_val]
    have hsub := rippleSub_spec W sum1.1 (natToWord W 1) false
    rw [hsum1, h1W] at hsub
    have hpos : 1 ≤ 2 ^ m_bits := Nat.one_le_pow m_bits 2 (by norm_num)
    have hb0 : (rippleSub W sum1.1 (natToWord W 1) false).val.2.toNat = 0 := by
      cases hb : (rippleSub W sum1.1 (natToWord W 1) false).val.2
      · rfl
      · rw [hb] at hsub; simp only [Bool.toNat_true, mul_one, Bool.toNat_false, add_zero] at hsub
        have hlt := wordToNat_lt (rippleSub W sum1.1 (natToWord W 1) false).val.1
        omega
    rw [hb0, mul_zero, add_zero] at hsub; simp only [Bool.toNat_false, add_zero] at hsub; omega
  let isZero := (RAMComp.ramBitCmp W dW (zeroWord W)).val
  let geQuarter := (RAMComp.ramBitCmp W twoM d4).val
  let useZero := (RAMComp.ramBOr isZero geQuarter).val
  let denSafe := (RAMComp.ramWordMux W isZero (natToWord W 1) d8).val
  let qRes := (RAMComp.ramBinDivMod W num.1 denSafe).val
  have hisZ : isZero = decide (d ≤ 0) := by dsimp only [isZero]; rw [ctrl_ramBitCmp_val, bitCmp_val, hdW, h0W]
  have hgeQ : geQuarter = decide (2 ^ m_bits ≤ 4 * d) := by
    dsimp only [geQuarter]; rw [ctrl_ramBitCmp_val, bitCmp_val, h2mW, hd4]
  have huseZ : useZero = (isZero || geQuarter) := rfl
  have hout : (ramLeastOddAmp m_bits d_med).val = (RAMComp.ramWordMux W useZero (zeroWord W) qRes.1).val := rfl
  have hmain : wordToNat (ramLeastOddAmp m_bits d_med).val =
      if d = 0 ∨ 2 ^ m_bits ≤ 4 * d then 0 else (2 ^ m_bits + 4 * d - 1) / (8 * d) := by
    rw [hout, ctrl_ramWordMux_val, wordMux_val, huseZ, hisZ, hgeQ]
    by_cases hcond : d = 0 ∨ 2 ^ m_bits ≤ 4 * d
    · have htrue : (decide (d ≤ 0) || decide (2 ^ m_bits ≤ 4 * d)) = true := by
        rcases hcond with h0 | h4
        · simp [h0]
        · simp [h4]
      rw [htrue, ite_eq_left rfl, ite_eq_left hcond, h0W]
    · push Not at hcond
      have hfalse1 : decide (d ≤ 0) = false := decide_eq_false (by omega)
      have hfalse2 : decide (2 ^ m_bits ≤ 4 * d) = false := decide_eq_false (by omega)
      rw [hfalse1, hfalse2, Bool.false_or, ite_eq_right Bool.false_ne_true, ite_eq_right (by omega)]
      have hden_eq : denSafe = d8 := by
        dsimp only [denSafe]; rw [ctrl_ramWordMux_val, wordMux_val, hisZ, hfalse1, ite_eq_right Bool.false_ne_true]
      dsimp only [qRes]
      rw [ctrl_ramBinDivMod_val, hden_eq]
      have hdiv := binDivMod_spec W num.1 d8 (by rw [hd8]; omega)
      rw [hdiv.1, hnum, hd8]
  exact ⟨hmain, fun hd_pos => hmain.trans (ramLeastOddAmp_ceil_eq m_bits d hd_pos)⟩

/-! ### 2C. Computable Scale & `y` (`ramComputeClampedScaleAndY`, NO exact real `sin`!) -/

private lemma two_mul_add_24_le_two_pow (m : ℕ) : 2 * m + 24 ≤ 2 ^ (m + 20) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      have hpos : 2 ≤ 2 ^ (m + 20) :=
        (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [show m + 1 + 20 = (m + 20) + 1 by omega, pow_succ']
      omega

/-- Precision lemma for `calibTrigPrec m_bits = 2 * m_bits + 24`: whenever `8192 * A ≤ 2 ^ m_bits`,
    `2048 * S / 2 ^ S ≤ 1 / (64 * A)` (so `lam * (2048 * S / 2^S) ≤ τ / 64`!). -/
theorem calibTrigPrec_err_le (m_bits : ℕ) {A : ℝ} (hA : 0 < A)
    (hm : 8192 * A ≤ (2 : ℝ) ^ m_bits) :
    let S := calibTrigPrec m_bits
    2048 * (S : ℝ) / (2 : ℝ) ^ S ≤ 1 / (64 * A) := by
  intro S
  have h2S : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  rw [div_le_div_iff₀ h2S (by positivity)]
  have h1 : 131072 * A ≤ (2 : ℝ) ^ (m_bits + 4) := by
    rw [pow_add, show (2 : ℝ) ^ 4 = 16 by norm_num]; linarith
  have h2 : (S : ℝ) ≤ (2 : ℝ) ^ (m_bits + 20) := by exact_mod_cast two_mul_add_24_le_two_pow m_bits
  calc 2048 * (S : ℝ) * (64 * A)
      = (131072 * A) * (S : ℝ) := by ring
    _ ≤ (2 : ℝ) ^ (m_bits + 4) * (2 : ℝ) ^ (m_bits + 20) :=
        mul_le_mul h1 h2 (Nat.cast_nonneg S) (by positivity)
    _ = (2 : ℝ) ^ S := by rw [← pow_add]; congr 1; dsimp only [S, calibTrigPrec]; omega
    _ = 1 * (2 : ℝ) ^ S := (one_mul _).symm

lemma abs_clamp_sub_le {a b u v : ℝ} (hv_lo : a ≤ v) (hv_hi : v ≤ b) :
    |max a (min b u) - v| ≤ |u - v| := by
  by_cases hu_hi : u ≤ b
  · rw [min_eq_right hu_hi]
    by_cases hu_lo : a ≤ u
    · rw [max_eq_right hu_lo]
    · push Not at hu_lo
      rw [max_eq_left hu_lo.le, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · push Not at hu_hi
    rw [min_eq_left hu_hi.le, max_eq_right (le_trans hv_lo hv_hi),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

private lemma ramBind_ramZero {α β : Type} (m : RAMComp α) (f : α → RAMComp β)
    (h1 : m.cost.ramReads = 0 ∧ m.cost.ramWrites = 0 ∧ m.cost.ramBitCost = 0)
    (h2 : ∀ x, (f x).cost.ramReads = 0 ∧ (f x).cost.ramWrites = 0 ∧ (f x).cost.ramBitCost = 0) :
    (m.bind f).cost.ramReads = 0 ∧ (m.bind f).cost.ramWrites = 0 ∧ (m.bind f).cost.ramBitCost = 0 := by
  have hx := h2 m.val
  simp only [RAMComp.bind_cost, RAMCost.add_ramReads, RAMCost.add_ramWrites, RAMCost.add_ramBitCost,
    h1.1, h1.2.1, h1.2.2, hx.1, hx.2.1, hx.2.2, add_zero, and_self]

private lemma ramPure_ramZero {α : Type} (x : α) :
    (RAMComp.pure x).cost.ramReads = 0 ∧ (RAMComp.pure x).cost.ramWrites = 0 ∧
      (RAMComp.pure x).cost.ramBitCost = 0 := ⟨rfl, rfl, rfl⟩

private lemma ramBind_totalOps_le {α β : Type} (m : RAMComp α) (f : α → RAMComp β) {c₁ c₂ : ℕ}
    (h1 : m.cost.totalOps ≤ c₁) (h2 : ∀ x, (f x).cost.totalOps ≤ c₂) :
    (m.bind f).cost.totalOps ≤ c₁ + c₂ := by
  simp only [RAMComp.bind_cost, RAMCost.add_totalOps]
  exact Nat.add_le_add h1 (h2 m.val)

private lemma ramMulTrunc_ramZero_all (W : ℕ) (a b : BitWord W) :
    (ramMulTrunc W a b).cost.ramReads = 0 ∧ (ramMulTrunc W a b).cost.ramWrites = 0 ∧
      (ramMulTrunc W a b).cost.ramBitCost = 0 :=
  ⟨ramMulTrunc_ramReads W a b, ramMulTrunc_ramWrites W a b, ramMulTrunc_ramBitCost W a b⟩

private lemma ctrl_ramRatCmp_ramZero (W : ℕ) (q₁ q₂ : RatWord W) :
    (ramRatCmp W q₁ q₂).cost.ramReads = 0 ∧ (ramRatCmp W q₁ q₂).cost.ramWrites = 0 ∧
      (ramRatCmp W q₁ q₂).cost.ramBitCost = 0 :=
  ⟨ctrl_ramRatCmp_ramReads W q₁ q₂, ctrl_ramRatCmp_ramWrites W q₁ q₂, ctrl_ramRatCmp_ramBitCost W q₁ q₂⟩

lemma ramRatClamp_ramZero (W : ℕ) (f_lo f_hi f_raw : RatWord W) :
    (ramRatClamp W f_lo f_hi f_raw).cost.ramReads = 0 ∧
    (ramRatClamp W f_lo f_hi f_raw).cost.ramWrites = 0 ∧
    (ramRatClamp W f_lo f_hi f_raw).cost.ramBitCost = 0 := by
  unfold ramRatClamp
  refine ramBind_ramZero _ _ (ctrl_ramRatCmp_ramZero W _ _) fun _ => ?_
  refine ramBind_ramZero _ _ ⟨rfl, rfl, rfl⟩ fun _ => ?_
  refine ramBind_ramZero _ _ ⟨rfl, rfl, rfl⟩ fun _ => ?_
  refine ramBind_ramZero _ _ (ctrl_ramRatCmp_ramZero W _ _) fun _ => ?_
  refine ramBind_ramZero _ _ ⟨rfl, rfl, rfl⟩ fun _ => ?_
  refine ramBind_ramZero _ _ ⟨rfl, rfl, rfl⟩ fun _ => ramPure_ramZero _

lemma ramRatClamp_totalOps_le (W : ℕ) (f_lo f_hi f_raw : RatWord W) :
    (ramRatClamp W f_lo f_hi f_raw).cost.totalOps ≤ 340 * (W + 1) ^ 2 := by
  unfold ramRatClamp
  refine (ramBind_totalOps_le _ _ (ramRatCmp_totalOps_le W _ _) fun _ =>
    ramBind_totalOps_le _ _ (by simp [ctrl_ramWordMux_cost, wordMux_steps]; omega : _ ≤ 3 * W) fun _ =>
    ramBind_totalOps_le _ _ (by simp [ctrl_ramWordMux_cost, wordMux_steps]; omega : _ ≤ 3 * W) fun _ =>
    ramBind_totalOps_le _ _ (ramRatCmp_totalOps_le W _ _) fun _ =>
    ramBind_totalOps_le _ _ (by simp [ctrl_ramWordMux_cost, wordMux_steps]; omega : _ ≤ 3 * W) fun _ =>
    ramBind_totalOps_le _ _ (by simp [ctrl_ramWordMux_cost, wordMux_steps]; omega : _ ≤ 3 * W) fun _ =>
      (by simp : (RAMComp.pure _).cost.totalOps ≤ 0)).trans ?_
  have h1 : W + 1 ≤ (W + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos W)
  omega

lemma ramRatClamp_val (W : ℕ) (f_lo f_hi f_raw : RatWord W)
    (hlo_d : 0 < wordToNat f_lo.den) (hhi_d : 0 < wordToNat f_hi.den) (hraw_d : 0 < wordToNat f_raw.den) :
    0 < wordToNat (ramRatClamp W f_lo f_hi f_raw).val.den ∧
    ratWordToReal (ramRatClamp W f_lo f_hi f_raw).val =
      max (ratWordToReal f_lo) (min (ratWordToReal f_hi) (ratWordToReal f_raw)) := by
  have hle1 : (ramRatCmp W f_raw f_hi).val = decide (ratWordToReal f_raw ≤ ratWordToReal f_hi) :=
    ramRatCmp_val W f_raw f_hi hraw_d hhi_d
  let f_cap : RatWord W :=
    { num := (RAMComp.ramWordMux W (ramRatCmp W f_raw f_hi).val f_raw.num f_hi.num).val
      den := (RAMComp.ramWordMux W (ramRatCmp W f_raw f_hi).val f_raw.den f_hi.den).val }
  have hfcap_eq : f_cap = if ratWordToReal f_raw ≤ ratWordToReal f_hi then f_raw else f_hi := by
    dsimp only [f_cap]
    rw [ctrl_ramWordMux_val, ctrl_ramWordMux_val, hle1, wordMux_val, wordMux_val]
    by_cases h : ratWordToReal f_raw ≤ ratWordToReal f_hi <;> simp [h]
  have hfcap_d : 0 < wordToNat f_cap.den := by rw [hfcap_eq]; split_ifs <;> assumption
  have hfcap_R : ratWordToReal f_cap = min (ratWordToReal f_hi) (ratWordToReal f_raw) := by
    rw [hfcap_eq]; split_ifs with h
    · rw [min_eq_right h]
    · push Not at h; rw [min_eq_left h.le]
  have hle2 : (ramRatCmp W f_lo f_cap).val = decide (ratWordToReal f_lo ≤ ratWordToReal f_cap) :=
    ramRatCmp_val W f_lo f_cap hlo_d hfcap_d
  have hres_eq : (ramRatClamp W f_lo f_hi f_raw).val =
      if ratWordToReal f_lo ≤ ratWordToReal f_cap then f_cap else f_lo := by
    change ({ num := (RAMComp.ramWordMux W (ramRatCmp W f_lo f_cap).val f_cap.num f_lo.num).val,
              den := (RAMComp.ramWordMux W (ramRatCmp W f_lo f_cap).val f_cap.den f_lo.den).val } : RatWord W) = _
    rw [ctrl_ramWordMux_val, ctrl_ramWordMux_val, hle2, wordMux_val, wordMux_val]
    by_cases h : ratWordToReal f_lo ≤ ratWordToReal f_cap <;> simp [h]
  rw [hres_eq]
  split_ifs with h
  · exact ⟨hfcap_d, by rw [hfcap_R] at h ⊢; rw [max_eq_right h]⟩
  · push Not at h; exact ⟨hlo_d, by rw [hfcap_R] at h; rw [max_eq_left h.le]⟩

lemma ramRatCeilDiv_ramZero (Wy : ℕ) (yNum yDen : BitWord Wy) :
    (ramRatCeilDiv Wy yNum yDen).cost.ramReads = 0 ∧
    (ramRatCeilDiv Wy yNum yDen).cost.ramWrites = 0 ∧
    (ramRatCeilDiv Wy yNum yDen).cost.ramBitCost = 0 := by
  unfold ramRatCeilDiv
  refine ramBind_ramZero _ _ ⟨rfl, rfl, rfl⟩ fun _ => ?_
  refine ramBind_ramZero _ _ ⟨rfl, rfl, rfl⟩ fun _ => ?_
  refine ramBind_ramZero _ _ ⟨rfl, rfl, rfl⟩ fun _ => ramPure_ramZero _

lemma ramRatCeilDiv_totalOps_le (Wy : ℕ) (hWy : 1 ≤ Wy) (yNum yDen : BitWord Wy) :
    (ramRatCeilDiv Wy yNum yDen).cost.totalOps ≤ 76 * Wy ^ 2 := by
  unfold ramRatCeilDiv
  refine (ramBind_totalOps_le _ _ (by simp [ctrl_ramRippleAdd_cost, rippleAdd_steps] : _ ≤ 5 * Wy) fun _ =>
    ramBind_totalOps_le _ _ (by simp [ctrl_ramRippleSub_cost, rippleSub_steps] : _ ≤ 7 * Wy) fun _ =>
    ramBind_totalOps_le _ _ (by simpa [ctrl_ramBinDivMod_cost] using binDivMod_steps_le Wy _ _) fun _ =>
      (by simp : (RAMComp.pure _).cost.totalOps ≤ 0)).trans ?_
  have h1 : Wy ≤ Wy ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left Wy hWy
  omega

lemma ramRatCeilDiv_val (Wy : ℕ) (hWy : 1 ≤ Wy) (yNum yDen : BitWord Wy)
    (hyDen_pos : 0 < wordToNat yDen) (hsum_lt : wordToNat yNum + wordToNat yDen < 2 ^ Wy) :
    wordToNat (ramRatCeilDiv Wy yNum yDen).val =
      (wordToNat yNum + wordToNat yDen - 1) / wordToNat yDen := by
  have hySum_nat : wordToNat (rippleAdd Wy yNum yDen false).val.1 = wordToNat yNum + wordToNat yDen := by
    have hadd := rippleAdd_spec Wy yNum yDen false
    have hc0 : (rippleAdd Wy yNum yDen false).val.2.toNat = 0 := by
      cases hc : (rippleAdd Wy yNum yDen false).val.2
      · rfl
      · rw [hc] at hadd; simp only [Bool.toNat_true, mul_one, Bool.toNat_false, add_zero] at hadd; omega
    rw [hc0, mul_zero, add_zero] at hadd; simp only [Bool.toNat_false, add_zero] at hadd; exact hadd
  have hy1W : wordToNat (natToWord Wy 1) = 1 :=
    wordToNat_natToWord_of_lt (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hWy))
  have hyCeil_nat : wordToNat (rippleSub Wy (rippleAdd Wy yNum yDen false).val.1 (natToWord Wy 1) false).val.1 =
      wordToNat yNum + wordToNat yDen - 1 := by
    have hsub := rippleSub_spec Wy (rippleAdd Wy yNum yDen false).val.1 (natToWord Wy 1) false
    rw [hySum_nat, hy1W] at hsub
    have hb0 : (rippleSub Wy (rippleAdd Wy yNum yDen false).val.1 (natToWord Wy 1) false).val.2.toNat = 0 := by
      cases hb : (rippleSub Wy (rippleAdd Wy yNum yDen false).val.1 (natToWord Wy 1) false).val.2
      · rfl
      · rw [hb] at hsub; simp only [Bool.toNat_true, mul_one, Bool.toNat_false, add_zero] at hsub
        have hlt := wordToNat_lt (rippleSub Wy (rippleAdd Wy yNum yDen false).val.1 (natToWord Wy 1) false).val.1
        omega
    rw [hb0, mul_zero, add_zero] at hsub; simp only [Bool.toNat_false, add_zero] at hsub; omega
  have hdiv := binDivMod_spec Wy
    (rippleSub Wy (rippleAdd Wy yNum yDen false).val.1 (natToWord Wy 1) false).val.1 yDen hyDen_pos
  change wordToNat (binDivMod Wy
    (rippleSub Wy (rippleAdd Wy yNum yDen false).val.1 (natToWord Wy 1) false).val.1 yDen).val.1 = _
  rw [hdiv.1, hyCeil_nat]

lemma ramComputeClampedScaleAndY_ramZero {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in)
    (m_bits : ℕ) (d_med : BitWord (m_bits + 1)) (k S_trig : ℕ) :
    (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).cost.ramReads = 0 ∧
    (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).cost.ramWrites = 0 ∧
    (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).cost.ramBitCost = 0 := by
  unfold ramComputeClampedScaleAndY
  refine ramBind_ramZero _ _ (ramApproxCalibRatio_ramZero m_bits d_med k S_trig) fun _ => ?_
  unfold ramComputeClampedScaleAndYOfRHat
  refine ramBind_ramZero _ _ (by
    unfold ramCalibFRaw
    exact ramBind_ramZero _ _ (ramMulTrunc_ramZero_all _ _ _) fun _ => ramPure_ramZero _) fun _ => ?_
  refine ramBind_ramZero _ _ (by
    unfold ramCalibFLo
    refine ramBind_ramZero _ _ (ramMulTrunc_ramZero_all _ _ _) fun _ => ?_
    refine ramBind_ramZero _ _ (ramMulTrunc_ramZero_all _ _ _) fun _ => ?_
    refine ramBind_ramZero _ _ (ramMulTrunc_ramZero_all _ _ _) fun _ => ?_
    exact ramBind_ramZero _ _ (ramMulTrunc_ramZero_all _ _ _) fun _ => ramPure_ramZero _) fun _ => ?_
  refine ramBind_ramZero _ _ (ramRatClamp_ramZero _ _ _ _) fun _ => ?_
  refine ramBind_ramZero _ _ ?_ fun _ => ramPure_ramZero _
  unfold ramCalibYComp
  refine ramBind_ramZero _ _ (ramMulTrunc_ramZero_all _ _ _) fun _ => ?_
  refine ramBind_ramZero _ _ (ramMulTrunc_ramZero_all _ _ _) fun _ => ramRatCeilDiv_ramZero _ _ _

/-- All-branch `totalOps` bound for `ramComputeClampedScaleAndY` (including failing records!). -/
lemma ramComputeClampedScaleAndY_totalOps_le {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in)
    (m_bits : ℕ) (d_med : BitWord (m_bits + 1)) (k S_trig : ℕ) :
    (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).cost.totalOps ≤
      1400 * (S_trig + 1) * (calibYWidth w_in m_bits k S_trig) ^ 2 := by
  unfold ramComputeClampedScaleAndY
  let Wf := calibScaleWidth w_in m_bits k S_trig
  let Wy := calibYWidth w_in m_bits k S_trig
  have hWy_ge : 20 ≤ Wy := by
    dsimp only [Wy, calibYWidth, Wf, calibScaleWidth, calibScaleWidthPred]; omega
  refine (ramBind_totalOps_le _ _ (ramApproxCalibRatio_totalOps_le m_bits d_med k S_trig) fun _ => by
    unfold ramComputeClampedScaleAndYOfRHat
    exact ramBind_totalOps_le _ _ (by
        unfold ramCalibFRaw
        exact ramBind_totalOps_le _ _ (ramMulTrunc_totalOps_le Wf _ _) fun _ =>
          (by simp : (RAMComp.pure _).cost.totalOps ≤ 0)) fun _ =>
      ramBind_totalOps_le _ _ (by
        unfold ramCalibFLo
        exact ramBind_totalOps_le _ _ (ramMulTrunc_totalOps_le Wf _ _) fun _ =>
          ramBind_totalOps_le _ _ (ramMulTrunc_totalOps_le Wf _ _) fun _ =>
          ramBind_totalOps_le _ _ (ramMulTrunc_totalOps_le Wf _ _) fun _ =>
          ramBind_totalOps_le _ _ (ramMulTrunc_totalOps_le Wf _ _) fun _ =>
            (by simp : (RAMComp.pure _).cost.totalOps ≤ 0)) fun _ =>
      ramBind_totalOps_le _ _ (ramRatClamp_totalOps_le Wf _ _ _) fun _ =>
      ramBind_totalOps_le _ _ (by
        unfold ramCalibYComp
        exact ramBind_totalOps_le _ _ (ramMulTrunc_totalOps_le Wy _ _) fun _ =>
          ramBind_totalOps_le _ _ (ramMulTrunc_totalOps_le Wy _ _) fun _ =>
            ramRatCeilDiv_totalOps_le Wy (by omega) _ _) fun _ =>
        (by simp : (RAMComp.pure _).cost.totalOps ≤ 0)).trans ?_
  have hcr_le : calibRatioWidth m_bits k S_trig ≤ Wy := by
    dsimp only [Wy, calibYWidth, Wf, calibScaleWidth, calibScaleWidthPred]; omega
  have hWf_le : Wf + 1 ≤ Wy := by
    dsimp only [Wy, calibYWidth, Wf, calibScaleWidth, calibScaleWidthPred]; omega
  have hcr_sq : (calibRatioWidth m_bits k S_trig) ^ 2 ≤ Wy ^ 2 := Nat.pow_le_pow_left hcr_le 2
  have hcr_m : 600 * (S_trig + 1) * (calibRatioWidth m_bits k S_trig) ^ 2 ≤ 600 * (S_trig + 1) * Wy ^ 2 :=
    Nat.mul_le_mul_left _ hcr_sq
  have hWf_sq : Wf ^ 2 ≤ Wy ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hWf1_sq : (Wf + 1) ^ 2 ≤ Wy ^ 2 := Nat.pow_le_pow_left hWf_le 2
  have hS1 : Wy ^ 2 ≤ (S_trig + 1) * Wy ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos S_trig)
  have hstep : 600 * (S_trig + 1) * Wy ^ 2 + 800 * Wy ^ 2 ≤ 1400 * (S_trig + 1) * Wy ^ 2 := by
    have : 800 * Wy ^ 2 ≤ 800 * ((S_trig + 1) * Wy ^ 2) := Nat.mul_le_mul_left 800 hS1
    linarith
  change _ ≤ 1400 * (S_trig + 1) * Wy ^ 2
  omega

private lemma ceil_div_eq_nat_div (a b : ℕ) (hb : 0 < b) :
    (a + b - 1) / b = Nat.ceil ((a : ℝ) / (b : ℝ)) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  symm
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ hbR]
    have hdm : b * ((a + b - 1) / b) + (a + b - 1) % b = a + b - 1 := Nat.div_add_mod _ _
    have hmod := Nat.mod_lt (a + b - 1) hb
    have hnat : a ≤ ((a + b - 1) / b) * b := by
      rw [mul_comm ((a + b - 1) / b) b]; omega
    exact_mod_cast hnat
  · by_contra hlt
    push Not at hlt
    have hle_sub : Nat.ceil ((a : ℝ) / (b : ℝ)) + 1 ≤ (a + b - 1) / b := by omega
    have hmul : (Nat.ceil ((a : ℝ) / (b : ℝ)) + 1) * b ≤ a + b - 1 :=
      (Nat.mul_le_mul_right _ hle_sub).trans (by rw [mul_comm]; exact Nat.mul_div_le _ _)
    have hceil_mul : (a : ℝ) ≤ (Nat.ceil ((a : ℝ) / (b : ℝ)) : ℝ) * (b : ℝ) :=
      (div_le_iff₀ hbR).mp (Nat.le_ceil _)
    have hmulR : ((Nat.ceil ((a : ℝ) / (b : ℝ)) + 1 : ℕ) : ℝ) * (b : ℝ) ≤ ((a + b - 1 : ℕ) : ℝ) := by
      exact_mod_cast hmul
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hmulR
    linarith

/-- Decoupled `y = ⌈f_clamped / τ⌉` specification on opaque `(f_clamped, loNumW, loDenW)` words
    (keeps kernel checking `< 0.1s`!). -/
private lemma ramCalibYComp_spec {M B_tied w_in : ℕ}
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid)
    (Wf Wy : ℕ) (hWf_pos : 1 ≤ Wf) (hWy_ge : Wf + 3 * w_in + 4 ≤ Wy)
    (f_clamped : RatWord Wf) (loNumW loDenW : BitWord Wf)
    (hcl_den_pos : 0 < wordToNat f_clamped.den)
    (hcl_num_pos : 0 < intWordToInt f_clamped.num)
    (hcl_bounds : inp.tau / 4 ≤ ratWordToReal f_clamped ∧ ratWordToReal f_clamped ≤ 2 * inp.lam)
    (hloN_nat : wordToNat loNumW = wordToNat inp.eps_w.num * wordToNat inp.beta_w.den * wordToNat inp.T_w.den)
    (hloD_nat : wordToNat loDenW = wordToNat inp.eps_w.den * wordToNat inp.beta_w.num * wordToNat inp.T_w.num)
    (hloN_lt3 : wordToNat loNumW < 2 ^ (3 * w_in + 2))
    (hloD_lt3 : wordToNat loDenW < 2 ^ (3 * w_in + 1)) :
    wordToNat (ramCalibYComp Wf Wy f_clamped loNumW loDenW).val =
      Nat.ceil (ratWordToReal f_clamped / inp.tau) ∧
    (1 ≤ wordToNat (ramCalibYComp Wf Wy f_clamped loNumW loDenW).val ∧
      (wordToNat (ramCalibYComp Wf Wy f_clamped loNumW loDenW).val : ℝ) ≤ 2 * inp.A + 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : Wf ≠ 0) with ⟨Wfp, rfl⟩
  let Wf := Wfp + 1
  have heN_pos : 0 < wordToNat inp.eps_w.num := by
    have h1 := hV.eps_num_pos; have h2 := wordToNat_eq_intWordToInt_of_nonneg _ h1.le; omega
  have hcl_num_lt : wordToNat f_clamped.num < 2 ^ Wfp :=
    wordToNat_lt_half_of_nonneg f_clamped.num hcl_num_pos.le
  have hcl_den_lt : wordToNat f_clamped.den < 2 ^ Wf := wordToNat_lt f_clamped.den
  have hWy_Wf : Wf ≤ Wy := by dsimp only [Wf]; omega
  have hloD2_nat : wordToNat (wireShiftLeft Wy 1 loDenW) = 2 * wordToNat loDenW := by
    rw [wordToNat_wireShiftLeft_of_lt loDenW hloD_lt3 (by omega), pow_one]
  have hloD2_lt : 2 * wordToNat loDenW < 2 ^ (3 * w_in + 2) := by
    rw [show 3 * w_in + 2 = (3 * w_in + 1) + 1 by omega, pow_succ']; omega
  have hloN_Y : wordToNat (wireResizeWord Wy loNumW) = wordToNat loNumW :=
    wordToNat_wireResize_of_lt loNumW (lt_of_lt_of_le hloN_lt3 (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hr_clN : wordToNat (wireResizeWord Wy f_clamped.num) = wordToNat f_clamped.num :=
    wordToNat_wireResize_of_le hWy_Wf _
  have hr_clD : wordToNat (wireResizeWord Wy f_clamped.den) = wordToNat f_clamped.den :=
    wordToNat_wireResize_of_le hWy_Wf _
  have hyNum_bd : wordToNat f_clamped.num * (2 * wordToNat loDenW) < 2 ^ (Wf + 3 * w_in + 2) := by
    calc _ < 2 ^ Wfp * 2 ^ (3 * w_in + 2) := Nat.mul_lt_mul'' hcl_num_lt hloD2_lt
      _ = 2 ^ (Wfp + 3 * w_in + 2) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (Wf + 3 * w_in + 2) := Nat.pow_le_pow_right (by norm_num) (by dsimp only [Wf]; omega)
  have hyDen_bd : wordToNat f_clamped.den * wordToNat loNumW < 2 ^ (Wf + 3 * w_in + 2) := by
    calc _ < 2 ^ Wf * 2 ^ (3 * w_in + 2) := Nat.mul_lt_mul'' hcl_den_lt hloN_lt3
      _ = 2 ^ (Wf + 3 * w_in + 2) := (pow_add _ _ _).symm
  have hWy_pow : 2 ^ (Wf + 3 * w_in + 2) ≤ 2 ^ Wy :=
    Nat.pow_le_pow_right (by norm_num) (by dsimp only [Wf]; omega)
  let yNum := (ramMulTrunc Wy (wireResizeWord Wy f_clamped.num) (wireShiftLeft Wy 1 loDenW)).val
  let yDen := (ramMulTrunc Wy (wireResizeWord Wy f_clamped.den) (wireResizeWord Wy loNumW)).val
  have hyNum_nat : wordToNat yNum = wordToNat f_clamped.num * (2 * wordToNat loDenW) := by
    dsimp only [yNum]
    rw [wordToNat_ramMulTrunc _ _ (by rw [hr_clN, hloD2_nat]; exact lt_of_lt_of_le hyNum_bd hWy_pow), hr_clN, hloD2_nat]
  have hyDen_nat : wordToNat yDen = wordToNat f_clamped.den * wordToNat loNumW := by
    dsimp only [yDen]
    rw [wordToNat_ramMulTrunc _ _ (by rw [hr_clD, hloN_Y]; exact lt_of_lt_of_le hyDen_bd hWy_pow), hr_clD, hloN_Y]
  have hyDen_pos : 0 < wordToNat yDen := by
    rw [hyDen_nat, hloN_nat]
    exact Nat.mul_pos hcl_den_pos (Nat.mul_pos (Nat.mul_pos heN_pos hV.beta_den_pos) hV.T_den_pos)
  have hySum_ltW : wordToNat yNum + wordToNat yDen < 2 ^ Wy := by
    have h1 : 2 ^ (Wf + 3 * w_in + 2) + 2 ^ (Wf + 3 * w_in + 2) = 2 ^ (Wf + 3 * w_in + 3) := by
      rw [show Wf + 3 * w_in + 3 = (Wf + 3 * w_in + 2) + 1 by omega, pow_succ']; ring
    have h2 : 2 ^ (Wf + 3 * w_in + 3) ≤ 2 ^ Wy :=
      Nat.pow_le_pow_right (by norm_num) (by dsimp only [Wf]; omega)
    omega
  have hy_nat : wordToNat (ramCalibYComp (Wfp + 1) Wy f_clamped loNumW loDenW).val =
      (wordToNat yNum + wordToNat yDen - 1) / wordToNat yDen := by
    have heq : (ramCalibYComp (Wfp + 1) Wy f_clamped loNumW loDenW).val =
        (ramRatCeilDiv Wy yNum yDen).val := by
      unfold ramCalibYComp
      simp only [RAMComp.bind_val]
      rfl
    rw [heq]
    exact ramRatCeilDiv_val Wy (by omega) yNum yDen hyDen_pos hySum_ltW
  have hrat_eq : ratWordToReal f_clamped / inp.tau = (wordToNat yNum : ℝ) / (wordToNat yDen : ℝ) := by
    rw [hyNum_nat, hyDen_nat, hloD_nat, hloN_nat]
    unfold ratWordToReal GradFiniteInput.tau GradFiniteInput.eps GradFiniteInput.beta GradFiniteInput.T ratWordToReal
    have hclN : (intWordToInt f_clamped.num : ℝ) = (wordToNat f_clamped.num : ℝ) := by
      exact_mod_cast (wordToNat_eq_intWordToInt_of_nonneg _ hcl_num_pos.le).symm
    have heN : (intWordToInt inp.eps_w.num : ℝ) = (wordToNat inp.eps_w.num : ℝ) := by
      exact_mod_cast (wordToNat_eq_intWordToInt_of_nonneg _ hV.eps_num_pos.le).symm
    have hbN : (intWordToInt inp.beta_w.num : ℝ) = (wordToNat inp.beta_w.num : ℝ) := by
      exact_mod_cast (wordToNat_eq_intWordToInt_of_nonneg _ hV.beta_num_pos.le).symm
    have htN : (intWordToInt inp.T_w.num : ℝ) = (wordToNat inp.T_w.num : ℝ) := by
      exact_mod_cast (wordToNat_eq_intWordToInt_of_nonneg _ hV.T_num_pos.le).symm
    rw [hclN, heN, hbN, htN]
    have h1 : (wordToNat f_clamped.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hcl_den_pos).ne'
    have h2 : (wordToNat inp.eps_w.num : ℝ) ≠ 0 := (Nat.cast_pos.mpr heN_pos).ne'
    have h3 : (wordToNat inp.eps_w.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hV.eps_den_pos).ne'
    have h4 : (wordToNat inp.beta_w.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hV.beta_den_pos).ne'
    have h5 : (wordToNat inp.T_w.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hV.T_den_pos).ne'
    push_cast; field_simp [h1, h2, h3, h4, h5]
  have hy_ceil : wordToNat (ramCalibYComp (Wfp + 1) Wy f_clamped loNumW loDenW).val =
      Nat.ceil (ratWordToReal f_clamped / inp.tau) := by
    rw [hy_nat, hrat_eq]
    exact ceil_div_eq_nat_div (wordToNat yNum) (wordToNat yDen) hyDen_pos
  have hy_ge1 : 1 ≤ wordToNat (ramCalibYComp (Wfp + 1) Wy f_clamped loNumW loDenW).val := by
    rw [hy_ceil]
    have hpos : (0 : ℝ) < ratWordToReal f_clamped / inp.tau :=
      div_pos (lt_of_lt_of_le (div_pos hV.tau_pos (by norm_num)) hcl_bounds.1) hV.tau_pos
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  have hy_le : (wordToNat (ramCalibYComp (Wfp + 1) Wy f_clamped loNumW loDenW).val : ℝ) ≤ 2 * inp.A + 1 := by
    rw [hy_ceil]
    have hdiv_le : ratWordToReal f_clamped / inp.tau ≤ 2 * inp.A := by
      unfold GradFiniteInput.A
      rw [show 2 * (inp.lam / inp.tau) = (2 * inp.lam) / inp.tau by ring]
      exact div_le_div_of_nonneg_right hcl_bounds.2 hV.tau_pos.le
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ ratWordToReal f_clamped / inp.tau by
      exact div_nonneg (le_trans (by have := hV.tau_pos; positivity) hcl_bounds.1) hV.tau_pos.le)
    linarith
  exact ⟨hy_ceil, hy_ge1, hy_le⟩

/-- Decoupled `f_raw = λ * r̂ / 2^S_trig` specification. -/
private lemma ramCalibFRaw_spec {M B_tied w_in : ℕ}
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid)
    (m_bits k S_trig : ℕ) (rHat : BitWord (calibRatioWidth m_bits k S_trig)) :
    let f_raw := (ramCalibFRaw inp m_bits k S_trig rHat).val
    0 < wordToNat f_raw.den ∧
    ratWordToReal f_raw = inp.lam * ((wordToNat rHat : ℝ) / (2 : ℝ) ^ S_trig) := by
  intro f_raw
  let Wcr := calibRatioWidth m_bits k S_trig
  let Wfp := calibScaleWidthPred w_in m_bits k S_trig
  let Wf := Wfp + 1
  have hWf_in : w_in + 1 ≤ Wf := by dsimp only [Wf, Wfp, calibScaleWidthPred]; omega
  have hWf_cr : Wcr ≤ Wf := by dsimp only [Wf, Wfp, calibScaleWidthPred, Wcr]; omega
  have hlN_lt : wordToNat inp.lam_w.num < 2 ^ w_in := wordToNat_lt_half_of_nonneg _ hV.lam_num_pos.le
  have hlD_lt : wordToNat inp.lam_w.den < 2 ^ (w_in + 1) := wordToNat_lt _
  have hr_lt : wordToNat rHat < 2 ^ Wcr := wordToNat_lt _
  have hr_lN : wordToNat (wireResizeWord Wf inp.lam_w.num) = wordToNat inp.lam_w.num := wordToNat_wireResize_of_le hWf_in _
  have hr_rH : wordToNat (wireResizeWord Wf rHat) = wordToNat rHat := wordToNat_wireResize_of_le hWf_cr _
  have hrawN_bd : wordToNat inp.lam_w.num * wordToNat rHat < 2 ^ Wfp := by
    calc _ < 2 ^ w_in * 2 ^ Wcr := Nat.mul_lt_mul'' hlN_lt hr_lt
      _ = 2 ^ (w_in + Wcr) := (pow_add _ _ _).symm
      _ ≤ 2 ^ Wfp := Nat.pow_le_pow_right (by norm_num) (by dsimp only [Wfp, calibScaleWidthPred, Wcr]; omega)
  have hWfp_lt_Wf : 2 ^ Wfp < 2 ^ Wf := Nat.pow_lt_pow_right (by omega) (by dsimp only [Wf]; omega)
  let rawNumW := (ramMulTrunc Wf (wireResizeWord Wf inp.lam_w.num) (wireResizeWord Wf rHat)).val
  have hrawN_nat : wordToNat rawNumW = wordToNat inp.lam_w.num * wordToNat rHat := by
    dsimp only [rawNumW]
    rw [wordToNat_ramMulTrunc _ _ (by rw [hr_lN, hr_rH]; exact lt_trans hrawN_bd hWfp_lt_Wf), hr_lN, hr_rH]
  have hf_eq : f_raw = { num := rawNumW, den := wireShiftLeft Wf S_trig inp.lam_w.den } := rfl
  have hfraw_num : intWordToInt f_raw.num = (wordToNat inp.lam_w.num * wordToNat rHat : ℤ) := by
    rw [hf_eq]
    exact (intWordToInt_eq_nat_of_lt_half (w := Wfp) rawNumW (by rw [hrawN_nat]; exact hrawN_bd)).trans
      (by rw [hrawN_nat]; push_cast; rfl)
  have hfraw_den : wordToNat f_raw.den = 2 ^ S_trig * wordToNat inp.lam_w.den := by
    rw [hf_eq]
    exact wordToNat_wireShiftLeft_of_lt inp.lam_w.den hlD_lt (by dsimp only [calibScaleWidth, calibScaleWidthPred]; omega)
  refine ⟨by rw [hfraw_den]; exact Nat.mul_pos (Nat.two_pow_pos S_trig) hV.lam_den_pos, ?_⟩
  unfold ratWordToReal; rw [hfraw_num, hfraw_den]
  unfold GradFiniteInput.lam ratWordToReal
  have hlN : (intWordToInt inp.lam_w.num : ℝ) = (wordToNat inp.lam_w.num : ℝ) := by
    exact_mod_cast (wordToNat_eq_intWordToInt_of_nonneg _ hV.lam_num_pos.le).symm
  rw [hlN]; push_cast; ring

/-- Decoupled `f_lo = τ / 4` specification. -/
private lemma ramCalibFLo_spec {M B_tied w_in : ℕ}
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid)
    (Wf : ℕ) (hWf : 3 * w_in + 6 ≤ Wf) :
    let loPair := (ramCalibFLo inp Wf).val
    let f_lo : RatWord Wf := { num := loPair.1, den := wireShiftLeft Wf 3 loPair.2 }
    wordToNat loPair.1 = wordToNat inp.eps_w.num * wordToNat inp.beta_w.den * wordToNat inp.T_w.den ∧
    wordToNat loPair.2 = wordToNat inp.eps_w.den * wordToNat inp.beta_w.num * wordToNat inp.T_w.num ∧
    wordToNat loPair.1 < 2 ^ (3 * w_in + 2) ∧
    wordToNat loPair.2 < 2 ^ (3 * w_in + 1) ∧
    0 < wordToNat f_lo.den ∧
    ratWordToReal f_lo = inp.tau / 4 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : Wf ≠ 0) with ⟨Wfp, rfl⟩
  have hWfp : 3 * w_in + 5 ≤ Wfp := by omega
  let Wf := Wfp + 1
  intro loPair f_lo
  have hWf_in : w_in + 1 ≤ Wf := by dsimp only [Wf]; omega
  have heN_lt : wordToNat inp.eps_w.num < 2 ^ w_in := wordToNat_lt_half_of_nonneg _ hV.eps_num_pos.le
  have hbN_lt : wordToNat inp.beta_w.num < 2 ^ w_in := wordToNat_lt_half_of_nonneg _ hV.beta_num_pos.le
  have htN_lt : wordToNat inp.T_w.num < 2 ^ w_in := wordToNat_lt_half_of_nonneg _ hV.T_num_pos.le
  have heD_lt : wordToNat inp.eps_w.den < 2 ^ (w_in + 1) := wordToNat_lt _
  have hbD_lt : wordToNat inp.beta_w.den < 2 ^ (w_in + 1) := wordToNat_lt _
  have htD_lt : wordToNat inp.T_w.den < 2 ^ (w_in + 1) := wordToNat_lt _
  have hbN_pos : 0 < wordToNat inp.beta_w.num := by
    have h1 := hV.beta_num_pos; have h2 := wordToNat_eq_intWordToInt_of_nonneg _ h1.le; omega
  have htN_pos : 0 < wordToNat inp.T_w.num := by
    have h1 := hV.T_num_pos; have h2 := wordToNat_eq_intWordToInt_of_nonneg _ h1.le; omega
  have hr_eN : wordToNat (wireResizeWord Wf inp.eps_w.num) = wordToNat inp.eps_w.num := wordToNat_wireResize_of_le hWf_in _
  have hr_bD : wordToNat (wireResizeWord Wf inp.beta_w.den) = wordToNat inp.beta_w.den := wordToNat_wireResize_of_le hWf_in _
  have hr_tD : wordToNat (wireResizeWord Wf inp.T_w.den) = wordToNat inp.T_w.den := wordToNat_wireResize_of_le hWf_in _
  have hr_eD : wordToNat (wireResizeWord Wf inp.eps_w.den) = wordToNat inp.eps_w.den := wordToNat_wireResize_of_le hWf_in _
  have hr_bN : wordToNat (wireResizeWord Wf inp.beta_w.num) = wordToNat inp.beta_w.num := wordToNat_wireResize_of_le hWf_in _
  have hr_tN : wordToNat (wireResizeWord Wf inp.T_w.num) = wordToNat inp.T_w.num := wordToNat_wireResize_of_le hWf_in _
  have h2_ebD : wordToNat inp.eps_w.num * wordToNat inp.beta_w.den < 2 ^ (2 * w_in + 1) := by
    rw [show 2 * w_in + 1 = w_in + (w_in + 1) by omega, pow_add]; exact Nat.mul_lt_mul'' heN_lt hbD_lt
  have h3_loN : wordToNat inp.eps_w.num * wordToNat inp.beta_w.den * wordToNat inp.T_w.den < 2 ^ (3 * w_in + 2) := by
    rw [show 3 * w_in + 2 = (2 * w_in + 1) + (w_in + 1) by omega, pow_add]; exact Nat.mul_lt_mul'' h2_ebD htD_lt
  have h2_edBn : wordToNat inp.eps_w.den * wordToNat inp.beta_w.num < 2 ^ (2 * w_in + 1) := by
    rw [show 2 * w_in + 1 = (w_in + 1) + w_in by omega, pow_add]; exact Nat.mul_lt_mul'' heD_lt hbN_lt
  have h3_loD : wordToNat inp.eps_w.den * wordToNat inp.beta_w.num * wordToNat inp.T_w.num < 2 ^ (3 * w_in + 1) := by
    rw [show 3 * w_in + 1 = (2 * w_in + 1) + w_in by omega, pow_add]; exact Nat.mul_lt_mul'' h2_edBn htN_lt
  have hWf_p21 : 2 ^ (2 * w_in + 1) ≤ 2 ^ Wf := Nat.pow_le_pow_right (by norm_num) (by dsimp only [Wf]; omega)
  have hWf_p32 : 2 ^ (3 * w_in + 2) ≤ 2 ^ Wf := Nat.pow_le_pow_right (by norm_num) (by dsimp only [Wf]; omega)
  have hWf_p31 : 2 ^ (3 * w_in + 1) ≤ 2 ^ Wf := Nat.pow_le_pow_right (by norm_num) (by dsimp only [Wf]; omega)
  let ebD := (ramMulTrunc Wf (wireResizeWord Wf inp.eps_w.num) (wireResizeWord Wf inp.beta_w.den)).val
  have hebD : wordToNat ebD = wordToNat inp.eps_w.num * wordToNat inp.beta_w.den := by
    dsimp only [ebD]
    rw [wordToNat_ramMulTrunc _ _ (by rw [hr_eN, hr_bD]; exact lt_of_lt_of_le h2_ebD hWf_p21), hr_eN, hr_bD]
  have hloN_nat : wordToNat loPair.1 = wordToNat inp.eps_w.num * wordToNat inp.beta_w.den * wordToNat inp.T_w.den := by
    change wordToNat (ramMulTrunc Wf ebD (wireResizeWord Wf inp.T_w.den)).val = _
    rw [wordToNat_ramMulTrunc _ _ (by rw [hebD, hr_tD]; exact lt_of_lt_of_le h3_loN hWf_p32), hebD, hr_tD]
  let edBn := (ramMulTrunc Wf (wireResizeWord Wf inp.eps_w.den) (wireResizeWord Wf inp.beta_w.num)).val
  have hedBn : wordToNat edBn = wordToNat inp.eps_w.den * wordToNat inp.beta_w.num := by
    dsimp only [edBn]
    rw [wordToNat_ramMulTrunc _ _ (by rw [hr_eD, hr_bN]; exact lt_of_lt_of_le h2_edBn hWf_p21), hr_eD, hr_bN]
  have hloD_nat : wordToNat loPair.2 = wordToNat inp.eps_w.den * wordToNat inp.beta_w.num * wordToNat inp.T_w.num := by
    change wordToNat (ramMulTrunc Wf edBn (wireResizeWord Wf inp.T_w.num)).val = _
    rw [wordToNat_ramMulTrunc _ _ (by rw [hedBn, hr_tN]; exact lt_of_lt_of_le h3_loD hWf_p31), hedBn, hr_tN]
  have hloN_lt3 : wordToNat loPair.1 < 2 ^ (3 * w_in + 2) := by rw [hloN_nat]; exact h3_loN
  have hloD_lt3 : wordToNat loPair.2 < 2 ^ (3 * w_in + 1) := by rw [hloD_nat]; exact h3_loD
  have hflo_num : intWordToInt f_lo.num = (wordToNat inp.eps_w.num * wordToNat inp.beta_w.den * wordToNat inp.T_w.den : ℤ) :=
    (intWordToInt_eq_nat_of_lt_half (w := Wfp) loPair.1 (lt_of_lt_of_le hloN_lt3
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).trans (by rw [hloN_nat]; push_cast; rfl)
  have hflo_den : wordToNat f_lo.den = 8 * (wordToNat inp.eps_w.den * wordToNat inp.beta_w.num * wordToNat inp.T_w.num) := by
    dsimp only [f_lo]
    rw [wordToNat_wireShiftLeft_of_lt loPair.2 hloD_lt3 (by omega), hloD_nat]; norm_num
  have hflo_den_pos : 0 < wordToNat f_lo.den := by
    rw [hflo_den]; exact Nat.mul_pos (by norm_num) (Nat.mul_pos (Nat.mul_pos hV.eps_den_pos hbN_pos) htN_pos)
  have hflo_R : ratWordToReal f_lo = inp.tau / 4 := by
    unfold ratWordToReal; rw [hflo_num, hflo_den]
    unfold GradFiniteInput.tau GradFiniteInput.eps GradFiniteInput.beta GradFiniteInput.T ratWordToReal
    have heN : (intWordToInt inp.eps_w.num : ℝ) = (wordToNat inp.eps_w.num : ℝ) := by
      exact_mod_cast (wordToNat_eq_intWordToInt_of_nonneg _ hV.eps_num_pos.le).symm
    have hbN : (intWordToInt inp.beta_w.num : ℝ) = (wordToNat inp.beta_w.num : ℝ) := by
      exact_mod_cast (wordToNat_eq_intWordToInt_of_nonneg _ hV.beta_num_pos.le).symm
    have htN : (intWordToInt inp.T_w.num : ℝ) = (wordToNat inp.T_w.num : ℝ) := by
      exact_mod_cast (wordToNat_eq_intWordToInt_of_nonneg _ hV.T_num_pos.le).symm
    rw [heN, hbN, htN]
    have h1 : (wordToNat inp.eps_w.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hV.eps_den_pos).ne'
    have h2 : (wordToNat inp.beta_w.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hV.beta_den_pos).ne'
    have h3 : (wordToNat inp.T_w.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hV.T_den_pos).ne'
    have h4 : (wordToNat inp.beta_w.num : ℝ) ≠ 0 := (Nat.cast_pos.mpr hbN_pos).ne'
    have h5 : (wordToNat inp.T_w.num : ℝ) ≠ 0 := (Nat.cast_pos.mpr htN_pos).ne'
    push_cast; field_simp [h1, h2, h3, h4, h5]; ring
  exact ⟨hloN_nat, hloD_nat, hloN_lt3, hloD_lt3, hflo_den_pos, hflo_R⟩

private lemma pair_eq_fst_snd_dep {α β : Type} {p : α × β} {a : α} {f : α → β}
    (h : p = (a, f a)) : p.1 = a ∧ p.2 = f p.1 := by
  cases h; exact ⟨rfl, rfl⟩

/-- Direct 1-step reduction of `(ramComputeClampedScaleAndYOfRHat ...).val` with zero unfolding
    of `ramCalibFRaw`, `ramCalibFLo`, `ramRatClamp`, or `ramCalibYComp`. -/
private lemma ramComputeClampedScaleAndYOfRHat_val_eq {M B_tied w_in : ℕ}
    (inp : GradFiniteInput M B_tied w_in) (m_bits k S_trig : ℕ)
    (rHat : BitWord (calibRatioWidth m_bits k S_trig)) :
    let Wf := calibScaleWidth w_in m_bits k S_trig
    let Wy := calibYWidth w_in m_bits k S_trig
    let f_raw : RatWord Wf := (ramCalibFRaw inp m_bits k S_trig rHat).val
    let loPair : BitWord Wf × BitWord Wf := (ramCalibFLo inp Wf).val
    let f_lo : RatWord Wf := { num := loPair.1, den := wireShiftLeft Wf 3 loPair.2 }
    let f_hi : RatWord Wf := { num := wireShiftLeft Wf 1 inp.lam_w.num, den := wireResizeWord Wf inp.lam_w.den }
    let res := (ramComputeClampedScaleAndYOfRHat inp m_bits k S_trig rHat).val
    res.1 = (ramRatClamp Wf f_lo f_hi f_raw).val ∧
    res.2 = (ramCalibYComp Wf Wy res.1 loPair.1 loPair.2).val := by
  intro Wf Wy f_raw loPair f_lo f_hi res
  have h : res = ((ramRatClamp Wf f_lo f_hi f_raw).val,
      (ramCalibYComp Wf Wy (ramRatClamp Wf f_lo f_hi f_raw).val loPair.1 loPair.2).val) := by
    dsimp only [res, Wf, Wy, f_raw, loPair, f_lo, f_hi]
    unfold ramComputeClampedScaleAndYOfRHat
    simp only [RAMComp.bind_val, RAMComp.pure_val]
  exact pair_eq_fst_snd_dep (f := fun x => (ramCalibYComp Wf Wy x loPair.1 loPair.2).val) h

/-- Assemble clamp + ceiling-`y` specs on completely opaque `(f_raw, loPair, res1, res2)` words! -/
private lemma ramCalibAssemble_spec {M B_tied w_in : ℕ}
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid) (hA : 1 < inp.A)
    (Wf Wy : ℕ) (hWf : 3 * w_in + 6 ≤ Wf) (hWy_bd : Wf + 3 * w_in + 4 ≤ Wy)
    (f_raw : RatWord Wf) (loPair : BitWord Wf × BitWord Wf)
    (res1 : RatWord Wf) (res2 : BitWord Wy)
    (hres1 : res1 = (ramRatClamp Wf
      { num := loPair.1, den := wireShiftLeft Wf 3 loPair.2 }
      { num := wireShiftLeft Wf 1 inp.lam_w.num, den := wireResizeWord Wf inp.lam_w.den }
      f_raw).val)
    (hres2 : res2 = (ramCalibYComp Wf Wy res1 loPair.1 loPair.2).val)
    (f_raw_R : ℝ)
    (hfraw_d : 0 < wordToNat f_raw.den) (hfraw_R : ratWordToReal f_raw = f_raw_R)
    (hloN_nat : wordToNat loPair.1 = wordToNat inp.eps_w.num * wordToNat inp.beta_w.den * wordToNat inp.T_w.den)
    (hloD_nat : wordToNat loPair.2 = wordToNat inp.eps_w.den * wordToNat inp.beta_w.num * wordToNat inp.T_w.num)
    (hloN_lt3 : wordToNat loPair.1 < 2 ^ (3 * w_in + 2))
    (hloD_lt3 : wordToNat loPair.2 < 2 ^ (3 * w_in + 1))
    (hflo_d : 0 < wordToNat (wireShiftLeft Wf 3 loPair.2))
    (hflo_R : ratWordToReal ({ num := loPair.1, den := wireShiftLeft Wf 3 loPair.2 } : RatWord Wf) = inp.tau / 4) :
    0 < wordToNat res1.den ∧
    0 < intWordToInt res1.num ∧
    ratWordToReal res1 = max (inp.tau / 4) (min (2 * inp.lam) f_raw_R) ∧
    (inp.tau / 4 ≤ ratWordToReal res1 ∧ ratWordToReal res1 ≤ 2 * inp.lam) ∧
    wordToNat res2 = Nat.ceil (ratWordToReal res1 / inp.tau) ∧
    (1 ≤ wordToNat res2 ∧ (wordToNat res2 : ℝ) ≤ 2 * inp.A + 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : Wf ≠ 0) with ⟨Wfp, rfl⟩
  have hWfp : 3 * w_in + 5 ≤ Wfp := by omega
  let Wf := Wfp + 1
  let f_lo : RatWord Wf := { num := loPair.1, den := wireShiftLeft Wf 3 loPair.2 }
  let f_hi : RatWord Wf := { num := wireShiftLeft Wf 1 inp.lam_w.num, den := wireResizeWord Wf inp.lam_w.den }
  have hWf_in : w_in + 1 ≤ Wf := by dsimp only [Wf]; omega
  have hlN_lt : wordToNat inp.lam_w.num < 2 ^ w_in := wordToNat_lt_half_of_nonneg _ hV.lam_num_pos.le
  have hfhi_num_nat : wordToNat f_hi.num = 2 * wordToNat inp.lam_w.num := by
    rw [wordToNat_wireShiftLeft_of_lt inp.lam_w.num hlN_lt (by dsimp only [Wf]; omega), pow_one]
  have hfhi_num : intWordToInt f_hi.num = (2 * wordToNat inp.lam_w.num : ℤ) := by
    have hlt : wordToNat f_hi.num < 2 ^ Wfp := by
      rw [hfhi_num_nat]
      have : 2 * wordToNat inp.lam_w.num < 2 ^ (w_in + 1) := by rw [pow_succ']; omega
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact (intWordToInt_eq_nat_of_lt_half (w := Wfp) f_hi.num hlt).trans (by rw [hfhi_num_nat]; push_cast; rfl)
  have hfhi_den : wordToNat f_hi.den = wordToNat inp.lam_w.den := wordToNat_wireResize_of_le hWf_in _
  have hfhi_den_pos : 0 < wordToNat f_hi.den := by rw [hfhi_den]; exact hV.lam_den_pos
  have hfhi_R : ratWordToReal f_hi = 2 * inp.lam := by
    unfold ratWordToReal; rw [hfhi_num, hfhi_den]
    unfold GradFiniteInput.lam ratWordToReal
    have hlN : (intWordToInt inp.lam_w.num : ℝ) = (wordToNat inp.lam_w.num : ℝ) := by
      exact_mod_cast (wordToNat_eq_intWordToInt_of_nonneg _ hV.lam_num_pos.le).symm
    rw [hlN]; push_cast; ring
  have hcl_spec := ramRatClamp_val Wf f_lo f_hi f_raw hflo_d hfhi_den_pos hfraw_d
  have hcl_den_pos : 0 < wordToNat res1.den := by rw [hres1]; exact hcl_spec.1
  have hcl_R : ratWordToReal res1 = max (inp.tau / 4) (min (2 * inp.lam) f_raw_R) := by
    rw [hres1, hcl_spec.2, hflo_R, hfhi_R, hfraw_R]
  have hlo_le_hi : inp.tau / 4 ≤ 2 * inp.lam := by
    have hτ := hV.tau_pos
    have hlt : inp.tau < inp.lam := (one_lt_div hτ).mp hA
    linarith
  have hcl_bounds : inp.tau / 4 ≤ ratWordToReal res1 ∧ ratWordToReal res1 ≤ 2 * inp.lam := by
    rw [hcl_R]
    exact ⟨le_max_left _ _, max_le hlo_le_hi (min_le_left _ _)⟩
  have hcl_num_pos : 0 < intWordToInt res1.num := by
    have hpos : 0 < ratWordToReal res1 := lt_of_lt_of_le (div_pos hV.tau_pos (by norm_num)) hcl_bounds.1
    unfold ratWordToReal at hpos
    have hdenR : (0 : ℝ) < (wordToNat res1.den : ℝ) := Nat.cast_pos.mpr hcl_den_pos
    have hnumR : (0 : ℝ) < (intWordToInt res1.num : ℝ) := (div_pos_iff_of_pos_right hdenR).mp hpos
    exact_mod_cast hnumR
  have hY := ramCalibYComp_spec inp hV Wf Wy (by dsimp only [Wf]; omega) hWy_bd
    res1 loPair.1 loPair.2 hcl_den_pos hcl_num_pos hcl_bounds hloN_nat hloD_nat hloN_lt3 hloD_lt3
  rw [hres2]
  exact ⟨hcl_den_pos, hcl_num_pos, hcl_R, hcl_bounds, hY.1, hY.2⟩

/-- Value/clamping specification of `ramComputeClampedScaleAndYOfRHat` assembling the 4 decoupled
    sub-specs (`ramCalibFRaw_spec`, `ramCalibFLo_spec`, `ramRatClamp_val`, `ramCalibYComp_spec`). -/
private lemma ramComputeClampedScaleAndYOfRHat_all_branches {M B_tied w_in : ℕ}
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid) (hA : 1 < inp.A)
    (m_bits k S_trig : ℕ) (rHat : BitWord (calibRatioWidth m_bits k S_trig)) :
    let res := (ramComputeClampedScaleAndYOfRHat inp m_bits k S_trig rHat).val
    let f_raw_R : ℝ := inp.lam * ((wordToNat rHat : ℝ) / (2 : ℝ) ^ S_trig)
    0 < wordToNat res.1.den ∧
    0 < intWordToInt res.1.num ∧
    ratWordToReal res.1 = max (inp.tau / 4) (min (2 * inp.lam) f_raw_R) ∧
    (inp.tau / 4 ≤ ratWordToReal res.1 ∧ ratWordToReal res.1 ≤ 2 * inp.lam) ∧
    wordToNat res.2 = Nat.ceil (ratWordToReal res.1 / inp.tau) ∧
    (1 ≤ wordToNat res.2 ∧ (wordToNat res.2 : ℝ) ≤ 2 * inp.A + 1) := by
  intro res f_raw_R
  have hWf : 3 * w_in + 6 ≤ calibScaleWidth w_in m_bits k S_trig := by
    unfold calibScaleWidth calibScaleWidthPred; omega
  have hWy_bd : calibScaleWidth w_in m_bits k S_trig + 3 * w_in + 4 ≤
      calibYWidth w_in m_bits k S_trig := by
    unfold calibYWidth calibScaleWidth calibScaleWidthPred; omega
  have hfraw := ramCalibFRaw_spec inp hV m_bits k S_trig rHat
  have hflo := ramCalibFLo_spec inp hV (calibScaleWidth w_in m_bits k S_trig) hWf
  have hres_eq := ramComputeClampedScaleAndYOfRHat_val_eq inp m_bits k S_trig rHat
  exact ramCalibAssemble_spec inp hV hA (calibScaleWidth w_in m_bits k S_trig)
    (calibYWidth w_in m_bits k S_trig) hWf hWy_bd
    (ramCalibFRaw inp m_bits k S_trig rHat).val
    (ramCalibFLo inp (calibScaleWidth w_in m_bits k S_trig)).val
    res.1 res.2 hres_eq.1 hres_eq.2
    f_raw_R hfraw.1 hfraw.2 hflo.1 hflo.2.1 hflo.2.2.1 hflo.2.2.2.1 hflo.2.2.2.2.1 hflo.2.2.2.2.2

/-- **All-Branch Value & Clamping Specification of `ramComputeClampedScaleAndY`:**
    holds unconditionally for EVERY `d_med, k, S_trig` (EVEN on failing Stage 1 calibration records!)
    whenever `1 < inp.A`:
    1. `f_clamped` has strictly positive denominator and strictly positive numerator `< 2 ^ (W_f - 1)`;
    2. `ratWordToReal f_clamped = max (τ / 4) (min (2 * λ) (λ * r̂ / 2 ^ S_trig))`, so
       `τ / 4 ≤ ratWordToReal f_clamped ≤ 2 * λ` ALWAYS;
    3. `wordToNat y = Nat.ceil (ratWordToReal f_clamped / τ)` EXACTLY, so `1 ≤ y ≤ 2 * A + 1` ALWAYS! -/
theorem ramComputeClampedScaleAndY_all_branches {M B_tied w_in : ℕ}
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid) (hA : 1 < inp.A)
    (m_bits : ℕ) (d_med : BitWord (m_bits + 1)) (k S_trig : ℕ) :
    let res := (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).val
    let rHat := (ramApproxCalibRatio m_bits d_med k S_trig).val
    let f_raw_R : ℝ := inp.lam * ((wordToNat rHat : ℝ) / (2 : ℝ) ^ S_trig)
    0 < wordToNat res.1.den ∧
    0 < intWordToInt res.1.num ∧
    ratWordToReal res.1 = max (inp.tau / 4) (min (2 * inp.lam) f_raw_R) ∧
    (inp.tau / 4 ≤ ratWordToReal res.1 ∧ ratWordToReal res.1 ≤ 2 * inp.lam) ∧
    wordToNat res.2 = Nat.ceil (ratWordToReal res.1 / inp.tau) ∧
    (1 ≤ wordToNat res.2 ∧ (wordToNat res.2 : ℝ) ≤ 2 * inp.A + 1) :=
  ramComputeClampedScaleAndYOfRHat_all_branches inp hV hA m_bits k S_trig
    (ramApproxCalibRatio m_bits d_med k S_trig).val

/-- **Good-Calibration Accuracy Theorem for `ramComputeClampedScaleAndY` (NO exact real `sin`!):**
    On the good calibration event (`1 / 4 < A * t̂`, `|t̂ - t| ≤ 1 / (1024 * A)`), with
    `S_trig = calibTrigPrec m_bits` (`8192 * A ≤ 2^m_bits`), the computable rational scale
    `f_clamped` and ceiling `y` satisfy:
    - `|ratWordToReal f_clamped - inp.lam * calibRatio k t| ≤ inp.tau / 16`!
    - `(wordToNat y : ℝ) ≤ 6 * inp.beta * x`! -/
theorem ramComputeClampedScaleAndY_good_err {M B_tied w_in : ℕ}
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid) (hA : 1 < inp.A)
    (m_bits : ℕ) (hm : 8192 * inp.A ≤ (2 : ℝ) ^ m_bits)
    (d_med : BitWord (m_bits + 1)) (hd_le : (wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits ≤ 1 / 2)
    (hbig : 1 / 4 < inp.A * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits))
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ_le : Δ ≤ inp.lam)
    (hgood : |(wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits - Real.arcsin (Δ / inp.lam) / Real.pi| ≤
      1 / (1024 * inp.A)) :
    let t : ℝ := Real.arcsin (Δ / inp.lam) / Real.pi
    let r : ℕ := wordToNat (ramLeastOddAmp m_bits d_med).val
    let k : ℕ := 2 * r + 1
    let S_trig : ℕ := calibTrigPrec m_bits
    let res := (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).val
    let x : ℝ := max 1 (Δ * inp.T / inp.eps)
    |ratWordToReal res.1 - inp.lam * calibRatio k t| ≤ inp.tau / 16 ∧
    (wordToNat res.2 : ℝ) ≤ 6 * inp.beta * x := by
  intro t r k S_trig res x
  let t_hat : ℝ := (wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits
  have hτ := hV.tau_pos
  have hlam := hV.lam_pos
  have hA_pos := hV.A_pos
  have hd_pos : 0 < wordToNat d_med := by
    by_contra h0
    have hd0 : wordToNat d_med = 0 := by omega
    have hmul : inp.A * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits) = 0 := by rw [hd0]; simp
    linarith [hbig]
  have hr_eq : r = Nat.ceil ((1 / (4 * t_hat) - 1) / 2) := (ramLeastOddAmp_val m_bits d_med).2 hd_pos
  have hprops := calib_least_odd_props hV.eps_pos hV.T_pos hV.beta_ge1 hlam hΔ0 hΔ_le hA
    (by positivity : 0 ≤ (wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits) hd_le hbig
  have hk_eq : k = 2 * Nat.ceil ((1 / (4 * t_hat) - 1) / 2) + 1 := by dsimp only [k]; rw [hr_eq]
  have hkt_lo : 1 / 4 ≤ (k : ℝ) * t_hat := by rw [hk_eq]; exact hprops.1.1.1
  have hkt_hi : (k : ℝ) * t_hat ≤ 3 / 4 := by rw [hk_eq]; exact hprops.1.1.2
  have hcal := (calibration_ratio_deriv_bound hτ hlam le_rfl (by linarith) hA hΔ0 hΔ_le hgood).2 hbig
  obtain ⟨hΔ_ge, h2lt, r', hr'_min, _, _, hf_range, hf_err_of⟩ := hcal
  have hr'_eq : r' = r := by
    rw [hr_eq]
    refine le_antisymm ?_ ?_
    · by_contra hgt; push Not at hgt
      have hlt := hr'_min.2 (Nat.ceil ((1 / (4 * t_hat) - 1) / 2)) hgt
      have hge := hprops.1.1.1
      have : (((2 * Nat.ceil ((1 / (4 * t_hat) - 1) / 2) + 1 : ℕ) : ℝ) * t_hat) < 1 / 4 := hlt
      linarith
    · rw [Nat.ceil_le]
      have ht_pos : 0 < t_hat := by
        have : 0 < (wordToNat d_med : ℝ) := Nat.cast_pos.mpr hd_pos
        dsimp only [t_hat]; positivity
      have h1 : 1 / (4 * t_hat) ≤ ((2 * r' + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; linarith [hr'_min.1]
      push_cast at h1; linarith
  subst hr'_eq
  have hS16 : 16 ≤ S_trig := by dsimp only [S_trig, calibTrigPrec]; omega
  have hcr_err := ramApproxCalibRatio_spec m_bits d_med k S_trig hS16 hd_le hkt_lo hkt_hi
  have hS_err := calibTrigPrec_err_le m_bits hA_pos hm
  set f_raw_R : ℝ := inp.lam * ((wordToNat (ramApproxCalibRatio m_bits d_med k S_trig).val : ℝ) / (2 : ℝ) ^ S_trig)
  have hfraw_err : |f_raw_R - inp.lam * calibRatio k t_hat| ≤ inp.tau / 64 := by
    dsimp only [f_raw_R]
    rw [← mul_sub, abs_mul, abs_of_pos hlam]
    calc inp.lam * |(wordToNat (ramApproxCalibRatio m_bits d_med k S_trig).val : ℝ) / (2 : ℝ) ^ S_trig -
            calibRatio k t_hat|
        ≤ inp.lam * (2048 * (S_trig : ℝ) / (2 : ℝ) ^ S_trig) :=
          mul_le_mul_of_nonneg_left hcr_err hlam.le
      _ ≤ inp.lam * (1 / (64 * inp.A)) :=
          mul_le_mul_of_nonneg_left hS_err hlam.le
      _ = inp.tau / 64 := by unfold GradFiniteInput.A; field_simp [hlam.ne', hτ.ne']
  have hfraw_t : |f_raw_R - inp.lam * calibRatio k t| ≤ inp.tau / 16 := hf_err_of f_raw_R hfraw_err
  have hall := ramComputeClampedScaleAndY_all_branches inp hV hA m_bits d_med k S_trig
  have htrue_lo : inp.tau / 4 ≤ inp.lam * calibRatio k t := by linarith [hf_range.1, hΔ_ge, h2lt]
  have htrue_hi : inp.lam * calibRatio k t ≤ 2 * inp.lam := by linarith [hf_range.2, hΔ_le]
  have hcl_err : |ratWordToReal res.1 - inp.lam * calibRatio k t| ≤ inp.tau / 16 := by
    rw [hall.2.2.1]
    exact (abs_clamp_sub_le htrue_lo htrue_hi).trans hfraw_t
  refine ⟨hcl_err, ?_⟩
  rw [hall.2.2.2.2.1]
  have hft_le : ratWordToReal res.1 ≤ 2 * Δ + inp.tau / 16 := by
    linarith [(abs_le.mp hcl_err).2, hf_range.2]
  have hdiv_le : ratWordToReal res.1 / inp.tau ≤ 4 * inp.beta * x + 1 / 16 := by
    have h1 : (2 * Δ) / inp.tau = 4 * inp.beta * (Δ * inp.T / inp.eps) := by
      unfold GradFiniteInput.tau
      have hβ := hV.beta_pos.ne'; have hT := hV.T_pos.ne'; have hε := hV.eps_pos.ne'
      field_simp [hβ, hT, hε]; ring
    have h2 : Δ * inp.T / inp.eps ≤ x := le_max_right _ _
    have h3 : 4 * inp.beta * (Δ * inp.T / inp.eps) ≤ 4 * inp.beta * x :=
      mul_le_mul_of_nonneg_left h2 (by have := hV.beta_pos; positivity)
    have h4 : (2 * Δ + inp.tau / 16) / inp.tau = (2 * Δ) / inp.tau + 1 / 16 := by
      rw [add_div, div_right_comm, div_self hτ.ne']
    calc ratWordToReal res.1 / inp.tau
        ≤ (2 * Δ + inp.tau / 16) / inp.tau := div_le_div_of_nonneg_right hft_le hτ.le
      _ = (2 * Δ) / inp.tau + 1 / 16 := h4
      _ ≤ 4 * inp.beta * x + 1 / 16 := by linarith
  have hlt := Nat.ceil_lt_add_one (show 0 ≤ ratWordToReal res.1 / inp.tau by
    exact div_nonneg (le_trans (by positivity) hall.2.2.2.1.1) hτ.le)
  have hbx : 1 ≤ inp.beta * x := one_le_mul_of_one_le_of_one_le hV.beta_ge1 (le_max_left _ _)
  linarith

/-! ### 2D. Exact Clipping, Rational-Coefficient Rounding & Tied Row-Sum Error & Cost Bounds -/

/-- Exact signed fixed-point encoding of an arbitrary real `x : ℝ` for `ramClipRawEst`:
    clamps `⌊x * 2^s_out⌋` to `[-(2^(s_out+1)), +(2^(s_out+1))]` so it ALWAYS fits in
    `(s_out + 3)`-bit two's complement and preserves `max (-1) (min 1 x)` within `2^(-s_out)`! -/
def encodeRawForClip (s_out : ℕ) (x : ℝ) : BitWord (s_out + 3) :=
  let cap : ℤ := (2 : ℤ) ^ (s_out + 1)
  let q : ℤ := max (-cap) (min cap ⌊x * (2 : ℝ) ^ s_out⌋)
  intToWord (s_out + 3) q

lemma encodeRawForClip_spec (s_out : ℕ) (x : ℝ) :
    let z := intWordToInt (encodeRawForClip s_out x)
    |z| ≤ (2 : ℤ) ^ (s_out + 1) ∧
    |max (-1 : ℝ) (min 1 ((z : ℝ) / (2 : ℝ) ^ s_out)) - max (-1 : ℝ) (min 1 x)| ≤
      (1 : ℝ) / (2 : ℝ) ^ s_out := by
  intro z
  set cap : ℤ := (2 : ℤ) ^ (s_out + 1)
  set q : ℤ := max (-cap) (min cap ⌊x * (2 : ℝ) ^ s_out⌋)
  have hcap_pos : (0 : ℤ) < cap := by dsimp only [cap]; positivity
  have hq_lo : -cap ≤ q := le_max_left _ _
  have hq_hi : q ≤ cap := max_le (by omega) (min_le_left _ _)
  have hcap_lt : cap < (2 : ℤ) ^ (s_out + 2) := by
    dsimp only [cap]; rw [show s_out + 2 = (s_out + 1) + 1 by omega, pow_succ']; omega
  have hz_eq : z = q := intWordToInt_intToWord (w := s_out + 2) (by omega) (by omega)
  refine ⟨by rw [hz_eq]; exact abs_le.mpr ⟨hq_lo, hq_hi⟩, ?_⟩
  rw [hz_eq]
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s_out := by positivity
  have hcapR : (cap : ℝ) / (2 : ℝ) ^ s_out = 2 := by
    dsimp only [cap]; push_cast; rw [pow_succ']; field_simp [h2s.ne']
  by_cases hx_hi : 2 ≤ x
  · have hfl_ge : cap ≤ ⌊x * (2 : ℝ) ^ s_out⌋ := by
      rw [Int.le_floor]
      have : (cap : ℝ) = 2 * (2 : ℝ) ^ s_out := by dsimp only [cap]; push_cast; rw [pow_succ']
      rw [this]; nlinarith
    have hq_eq : q = cap := by dsimp only [q]; rw [min_eq_left hfl_ge, max_eq_right (by omega)]
    rw [hq_eq, hcapR, min_eq_left (by norm_num : (1 : ℝ) ≤ 2), min_eq_left (by linarith : (1 : ℝ) ≤ x),
      sub_self, abs_zero]
    positivity
  · by_cases hx_lo : x ≤ -2
    · have hfl_le : ⌊x * (2 : ℝ) ^ s_out⌋ ≤ -cap := by
        have hlt : x * (2 : ℝ) ^ s_out ≤ -(cap : ℝ) := by
          have : (cap : ℝ) = 2 * (2 : ℝ) ^ s_out := by dsimp only [cap]; push_cast; rw [pow_succ']
          rw [this]; nlinarith
        exact Int.floor_le_iff.mpr (by push_cast; linarith)
      have hq_eq : q = -cap := by dsimp only [q]; rw [min_eq_right (by omega), max_eq_left hfl_le]
      rw [hq_eq, Int.cast_neg, neg_div, hcapR, min_eq_right (by norm_num : (-2 : ℝ) ≤ 1),
        max_eq_left (by norm_num : (-2 : ℝ) ≤ -1), min_eq_right (by linarith : x ≤ 1),
        max_eq_left (by linarith : x ≤ -1), sub_self, abs_zero]
      positivity
    · push Not at hx_hi hx_lo
      have hfl_lt : ⌊x * (2 : ℝ) ^ s_out⌋ < cap := by
        rw [Int.floor_lt]
        have : (cap : ℝ) = 2 * (2 : ℝ) ^ s_out := by dsimp only [cap]; push_cast; rw [pow_succ']
        rw [this]; nlinarith
      have hfl_ge : -cap ≤ ⌊x * (2 : ℝ) ^ s_out⌋ := by
        rw [Int.le_floor]
        have : (-(cap : ℝ)) = (-2) * (2 : ℝ) ^ s_out := by dsimp only [cap]; push_cast; rw [pow_succ']; ring
        push_cast; rw [this]; nlinarith
      have hq_eq : q = ⌊x * (2 : ℝ) ^ s_out⌋ := by
        dsimp only [q]; rw [min_eq_right hfl_lt.le, max_eq_right hfl_ge]
      rw [hq_eq]
      have hfl_err : |(⌊x * (2 : ℝ) ^ s_out⌋ : ℝ) / (2 : ℝ) ^ s_out - x| ≤ 1 / (2 : ℝ) ^ s_out := by
        have h1 := Int.floor_le (x * (2 : ℝ) ^ s_out)
        have h2 := Int.lt_floor_add_one (x * (2 : ℝ) ^ s_out)
        rw [abs_le]
        constructor
        · rw [le_sub_iff_add_le]
          have hsub : -(1 / (2 : ℝ) ^ s_out) + x = (x * (2 : ℝ) ^ s_out - 1) / (2 : ℝ) ^ s_out := by
            field_simp [h2s.ne']; ring
          rw [hsub, div_le_div_iff_of_pos_right h2s]; linarith
        · have hsub : (⌊x * (2 : ℝ) ^ s_out⌋ : ℝ) / (2 : ℝ) ^ s_out - x ≤ 0 := by
            rw [sub_nonpos, div_le_iff₀ h2s]; exact h1
          linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ s_out by positivity]
      have hclip_lip : ∀ a b : ℝ, |max (-1 : ℝ) (min 1 a) - max (-1 : ℝ) (min 1 b)| ≤ |a - b| := by
        intro a b
        have hmin : |min 1 a - min 1 b| ≤ |a - b| := by
          rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
          · simp [min_eq_left ha, min_eq_left hb]
          · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
          · rw [min_eq_right ha, min_eq_right hb]
        have hmax : ∀ u v : ℝ, |max (-1 : ℝ) u - max (-1 : ℝ) v| ≤ |u - v| := fun u v => by
          rcases le_total (-1) u with hu | hu <;> rcases le_total (-1) v with hv | hv
          · rw [max_eq_right hu, max_eq_right hv]
          · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
          · simp [max_eq_left hu, max_eq_left hv]
        exact (hmax _ _).trans hmin
      exact (hclip_lip _ _).trans hfl_err

lemma ramClipRawEst_totalOps_le (s_out : ℕ) (negFlag : Bool) (raw_w : BitWord (s_out + 3)) :
    (ramClipRawEst s_out negFlag raw_w).cost.totalOps ≤ 40 * (s_out + 3) := by
  unfold ramClipRawEst
  let W := s_out + 3
  refine (ramBind_totalOps_le _ _ (by rw [ramTwoCompNeg_totalOps] : _ ≤ 6 * W) fun _ =>
    ramBind_totalOps_le _ _ (by simp [ctrl_ramWordMux_cost, wordMux_steps]; dsimp only [W]; omega : _ ≤ 3 * W) fun _ =>
    ramBind_totalOps_le _ _ (by rw [ramTwoCompNeg_totalOps] : _ ≤ 6 * W) fun _ =>
    ramBind_totalOps_le _ _ (by simpa [ctrl_ramIntCmp_cost] using intCmp_steps_le W _ _) fun _ =>
    ramBind_totalOps_le _ _ (by simp [ctrl_ramWordMux_cost, wordMux_steps]; dsimp only [W]; omega : _ ≤ 3 * W) fun _ =>
    ramBind_totalOps_le _ _ (by simpa [ctrl_ramIntCmp_cost] using intCmp_steps_le W _ _) fun _ =>
      (by simp [ctrl_ramWordMux_cost, wordMux_steps]; dsimp only [W]; omega : _ ≤ 3 * W)).trans ?_
  change _ ≤ 40 * W
  omega

theorem ramClipRawEst_val (s_out : ℕ) (negFlag : Bool) (raw_w : BitWord (s_out + 3))
    (hbd : |intWordToInt raw_w| ≤ (2 : ℤ) ^ (s_out + 1)) :
    intWordToInt (ramClipRawEst s_out negFlag raw_w).val =
      max (-(2 : ℤ) ^ s_out) (min ((2 : ℤ) ^ s_out)
        (if negFlag then -intWordToInt raw_w else intWordToInt raw_w)) := by
  let W := s_out + 3
  let pos1 := natToWord W (2 ^ s_out)
  let negRaw := (ramTwoCompNeg W raw_w).val
  let signedW := (RAMComp.ramWordMux W negFlag negRaw raw_w).val
  let neg1 := (ramTwoCompNeg W pos1).val
  let le1 := (RAMComp.ramIntCmp W signedW pos1).val
  let capHi := (RAMComp.ramWordMux W le1 signedW pos1).val
  let geNeg1 := (RAMComp.ramIntCmp W neg1 capHi).val
  have hout : (ramClipRawEst s_out negFlag raw_w).val = (RAMComp.ramWordMux W geNeg1 capHi neg1).val := rfl
  have h2s_lt : 2 ^ s_out < 2 ^ (s_out + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpos1_nat : wordToNat pos1 = 2 ^ s_out :=
    wordToNat_natToWord_of_lt (lt_trans h2s_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
  have hpos1 : intWordToInt pos1 = (2 : ℤ) ^ s_out := by
    have heq : pos1 = wireResizeWord ((s_out + 2) + 1) pos1 := by
      funext i; simp only [wireResizeWord, i.isLt, ↓reduceDIte]
    rw [heq, intWordToInt_wireResize_of_lt_half _ (by rw [hpos1_nat]; exact h2s_lt), hpos1_nat]
    push_cast; rfl
  have h2sZ_pos : (0 : ℤ) < (2 : ℤ) ^ s_out := by positivity
  have h2s2Z_pos : (0 : ℤ) < (2 : ℤ) ^ (s_out + 2) := by positivity
  have hneg1 : intWordToInt neg1 = -(2 : ℤ) ^ s_out := by
    dsimp only [neg1]; rw [ramTwoCompNeg_val]
    have hgt : -(2 ^ (s_out + 2) : ℤ) < intWordToInt pos1 := by rw [hpos1]; omega
    rw [intWordToInt_twoCompNeg_of_gt (w := s_out + 2) pos1 hgt, hpos1]
  have hgt_raw : -(2 ^ (s_out + 2) : ℤ) < intWordToInt raw_w := by
    have hlo := (abs_le.mp hbd).1
    have h2s1_pos : (0 : ℤ) < (2 : ℤ) ^ (s_out + 1) := by positivity
    have hpow : (2 : ℤ) ^ (s_out + 2) = 2 * (2 : ℤ) ^ (s_out + 1) := by
      rw [show s_out + 2 = (s_out + 1) + 1 by omega, pow_succ']
    omega
  have hneg_raw : intWordToInt negRaw = -intWordToInt raw_w := by
    dsimp only [negRaw]; rw [ramTwoCompNeg_val]
    exact intWordToInt_twoCompNeg_of_gt (w := s_out + 2) raw_w hgt_raw
  have hsigned_int : intWordToInt signedW = if negFlag then -intWordToInt raw_w else intWordToInt raw_w := by
    dsimp only [signedW]; rw [ctrl_ramWordMux_val, wordMux_val]
    cases negFlag <;> simp [hneg_raw]
  have hcapHi : intWordToInt capHi = min ((2 : ℤ) ^ s_out) (intWordToInt signedW) := by
    dsimp only [capHi, le1]; rw [ctrl_ramWordMux_val, wordMux_val, ctrl_ramIntCmp_val, intCmp_val, hpos1]
    by_cases h : intWordToInt signedW ≤ (2 : ℤ) ^ s_out
    · rw [decide_eq_true h, ite_eq_left rfl, min_eq_right h]
    · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, hpos1, min_eq_left (by omega)]
  rw [hout, ctrl_ramWordMux_val, wordMux_val]
  have hge_eq : geNeg1 = decide (-(2 : ℤ) ^ s_out ≤ min ((2 : ℤ) ^ s_out)
      (if negFlag then -intWordToInt raw_w else intWordToInt raw_w)) := by
    dsimp only [geNeg1]; rw [ctrl_ramIntCmp_val, intCmp_val, hneg1, hcapHi, hsigned_int]
  rw [hge_eq]
  by_cases h : -(2 : ℤ) ^ s_out ≤ min ((2 : ℤ) ^ s_out) (if negFlag then -intWordToInt raw_w else intWordToInt raw_w)
  · rw [decide_eq_true h, ite_eq_left rfl, hcapHi, hsigned_int, max_eq_right h]
  · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, hneg1, max_eq_left (by omega)]

lemma ramClipRawEst_err_le (s_out : ℕ) (negFlag : Bool) (x : ℝ) :
    |(intWordToInt (ramClipRawEst s_out negFlag (encodeRawForClip s_out x)).val : ℝ) / (2 : ℝ) ^ s_out -
      max (-1 : ℝ) (min 1 (if negFlag then -x else x))| ≤ (1 : ℝ) / (2 : ℝ) ^ s_out := by
  have henc := encodeRawForClip_spec s_out x
  rw [ramClipRawEst_val s_out negFlag _ henc.1]
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s_out := by positivity
  have h2sZ_pos : (0 : ℤ) < (2 : ℤ) ^ s_out := by positivity
  set zS : ℤ := if negFlag then -intWordToInt (encodeRawForClip s_out x) else intWordToInt (encodeRawForClip s_out x)
  have hcast : ((max (-(2 : ℤ) ^ s_out) (min ((2 : ℤ) ^ s_out) zS) : ℤ) : ℝ) / (2 : ℝ) ^ s_out =
      max (-1 : ℝ) (min 1 ((zS : ℝ) / (2 : ℝ) ^ s_out)) := by
    rcases le_total zS (-(2 : ℤ) ^ s_out) with hlo | hlo
    · have hmin : min ((2 : ℤ) ^ s_out) zS = zS := min_eq_right (by omega)
      have hmax : max (-(2 : ℤ) ^ s_out) zS = -(2 : ℤ) ^ s_out := max_eq_left hlo
      rw [hmin, hmax]; push_cast; rw [neg_div, div_self h2s.ne']
      have hloR : (zS : ℝ) / (2 : ℝ) ^ s_out ≤ -1 := by
        rw [div_le_iff₀ h2s]
        have hlo' : (zS : ℝ) ≤ -((2 : ℝ) ^ s_out) := by exact_mod_cast hlo
        linarith
      rw [min_eq_right (by linarith), max_eq_left hloR]
    · rcases le_total zS ((2 : ℤ) ^ s_out) with hhi | hhi
      · rw [min_eq_right hhi, max_eq_right hlo]
        have hloR : -1 ≤ (zS : ℝ) / (2 : ℝ) ^ s_out := by
          rw [le_div_iff₀ h2s]
          have hlo' : -((2 : ℝ) ^ s_out) ≤ (zS : ℝ) := by exact_mod_cast hlo
          linarith
        have hhiR : (zS : ℝ) / (2 : ℝ) ^ s_out ≤ 1 := by
          rw [div_le_iff₀ h2s]
          have hhi' : (zS : ℝ) ≤ (2 : ℝ) ^ s_out := by exact_mod_cast hhi
          linarith
        rw [min_eq_right hhiR, max_eq_right hloR]
      · rw [min_eq_left hhi, max_eq_right (by omega)]; push_cast; rw [div_self h2s.ne']
        have hhiR : 1 ≤ (zS : ℝ) / (2 : ℝ) ^ s_out := by
          rw [le_div_iff₀ h2s]
          have hhi' : (2 : ℝ) ^ s_out ≤ (zS : ℝ) := by exact_mod_cast hhi
          linarith
        rw [min_eq_left hhiR, max_eq_right (by norm_num)]
  rw [hcast]
  cases negFlag
  · simp only [zS, Bool.false_eq_true, ↓reduceIte]; exact henc.2
  · simp only [zS, ↓reduceIte, Int.cast_neg, neg_div]
    have hneg_clip : ∀ u : ℝ, max (-1 : ℝ) (min 1 (-u)) = -max (-1 : ℝ) (min 1 u) := fun u => by
      rcases le_total u (-1) with h1 | h1
      · rw [min_eq_left (by linarith : (1 : ℝ) ≤ -u), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
          min_eq_right (by linarith : u ≤ 1), max_eq_left h1]; ring
      · rcases le_total u 1 with h2 | h2
        · rw [min_eq_right (by linarith : -u ≤ 1), max_eq_right (by linarith : -1 ≤ -u),
            min_eq_right h2, max_eq_right h1]
        · rw [min_eq_right (by linarith : -u ≤ 1), max_eq_left (by linarith : -u ≤ -1),
            min_eq_left h2, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [hneg_clip, hneg_clip,
      show -max (-1 : ℝ) (min 1 ((intWordToInt (encodeRawForClip s_out x) : ℝ) / (2 : ℝ) ^ s_out)) -
        -max (-1 : ℝ) (min 1 x) =
        -(max (-1 : ℝ) (min 1 ((intWordToInt (encodeRawForClip s_out x) : ℝ) / (2 : ℝ) ^ s_out)) -
          max (-1 : ℝ) (min 1 x)) by ring, abs_neg]
    exact henc.2

lemma ramScaleCoeffRat_totalOps_le (w_in W_f : ℕ) (T_w : RatWord (w_in + 1))
    (f_clamped : RatWord (W_f + 1)) (beta_bj : RatWord (w_in + 1)) :
    (ramScaleCoeffRat w_in W_f T_w f_clamped beta_bj).cost.totalOps ≤
      240 * (scaleCoeffWidth w_in W_f + 1) ^ 2 := by
  simp only [ramScaleCoeffRat, RAMComp.bind_cost, RAMComp.pure_cost,
    RAMCost.add_totalOps, RAMCost.zero_totalOps, add_zero]
  set Wc := scaleCoeffWidth w_in W_f
  refine (Nat.add_le_add (ramIntMulTrunc_totalOps_le Wc _ _)
    (Nat.add_le_add (ramIntMulTrunc_totalOps_le Wc _ _)
    (Nat.add_le_add (ramMulTrunc_totalOps_le (Wc + 1) _ _)
      (ramMulTrunc_totalOps_le (Wc + 1) _ _)))).trans ?_
  omega

theorem ramScaleCoeffRat_val (w_in W_f : ℕ) (T_w : RatWord (w_in + 1))
    (f_clamped : RatWord (W_f + 1)) (beta_bj : RatWord (w_in + 1))
    (hTd : 0 < wordToNat T_w.den) (hfd : 0 < wordToNat f_clamped.den) (hbd : 0 < wordToNat beta_bj.den) :
    0 < wordToNat (ramScaleCoeffRat w_in W_f T_w f_clamped beta_bj).val.den ∧
    ratWordToReal (ramScaleCoeffRat w_in W_f T_w f_clamped beta_bj).val =
      ratWordToReal T_w * ratWordToReal f_clamped * ratWordToReal beta_bj := by
  simp only [ramScaleCoeffRat, RAMComp.bind_val, RAMComp.pure_val]
  let Wc := scaleCoeffWidth w_in W_f
  let W1 := Wc + 1
  have hT_bd := intWordToInt_bounds T_w.num
  have hf_bd := intWordToInt_bounds f_clamped.num
  have hb_bd := intWordToInt_bounds beta_bj.num
  have hTs : intWordToInt (wireSignExtend w_in Wc T_w.num) = intWordToInt T_w.num :=
    intWordToInt_wireSignExtend (by dsimp only [Wc, scaleCoeffWidth]; omega) T_w.num
  have hfs : intWordToInt (wireSignExtend W_f Wc f_clamped.num) = intWordToInt f_clamped.num :=
    intWordToInt_wireSignExtend (by dsimp only [Wc, scaleCoeffWidth]; omega) f_clamped.num
  have hbs : intWordToInt (wireSignExtend w_in Wc beta_bj.num) = intWordToInt beta_bj.num :=
    intWordToInt_wireSignExtend (by dsimp only [Wc, scaleCoeffWidth]; omega) beta_bj.num
  have htf_abs : |intWordToInt T_w.num * intWordToInt f_clamped.num| ≤ (2 : ℤ) ^ (w_in + W_f) := by
    rw [abs_mul, pow_add]
    exact mul_le_mul (abs_le.mpr ⟨hT_bd.1, hT_bd.2.le⟩) (abs_le.mpr ⟨hf_bd.1, hf_bd.2.le⟩)
      (abs_nonneg _) (by positivity)
  have hpow_tf : (2 : ℤ) ^ (w_in + W_f) < (2 : ℤ) ^ Wc :=
    pow_lt_pow_right₀ (by norm_num) (by dsimp only [Wc, scaleCoeffWidth]; omega)
  set tfNum := (ramIntMulTrunc Wc (wireSignExtend w_in Wc T_w.num) (wireSignExtend W_f Wc f_clamped.num)).val
  have htf_val : intWordToInt tfNum = intWordToInt T_w.num * intWordToInt f_clamped.num := by
    dsimp only [tfNum]
    rw [intWordToInt_ramIntMulTrunc _ _
      (by rw [hTs, hfs]; have := (abs_le.mp htf_abs).1; omega)
      (by rw [hTs, hfs]; have := (abs_le.mp htf_abs).2; omega), hTs, hfs]
  have htfb_abs : |intWordToInt T_w.num * intWordToInt f_clamped.num * intWordToInt beta_bj.num| ≤
      (2 : ℤ) ^ (2 * w_in + W_f) := by
    rw [abs_mul, show 2 * w_in + W_f = (w_in + W_f) + w_in by omega, pow_add]
    exact mul_le_mul htf_abs (abs_le.mpr ⟨hb_bd.1, hb_bd.2.le⟩) (abs_nonneg _) (by positivity)
  have hpow_tfb : (2 : ℤ) ^ (2 * w_in + W_f) < (2 : ℤ) ^ Wc :=
    pow_lt_pow_right₀ (by norm_num) (by dsimp only [Wc, scaleCoeffWidth]; omega)
  set tfbNum := (ramIntMulTrunc Wc tfNum (wireSignExtend w_in Wc beta_bj.num)).val
  have hnum_final : intWordToInt tfbNum = intWordToInt T_w.num * intWordToInt f_clamped.num * intWordToInt beta_bj.num := by
    dsimp only [tfbNum]
    rw [intWordToInt_ramIntMulTrunc _ _
      (by rw [htf_val, hbs]; have := (abs_le.mp htfb_abs).1; omega)
      (by rw [htf_val, hbs]; have := (abs_le.mp htfb_abs).2; omega), htf_val, hbs]
  -- Unsigned denominators
  have hTd_lt : wordToNat T_w.den < 2 ^ (w_in + 1) := wordToNat_lt _
  have hfd_lt : wordToNat f_clamped.den < 2 ^ (W_f + 1) := wordToNat_lt _
  have hbd_lt : wordToNat beta_bj.den < 2 ^ (w_in + 1) := wordToNat_lt _
  have hr_Td : wordToNat (wireResizeWord W1 T_w.den) = wordToNat T_w.den :=
    wordToNat_wireResize_of_le (by dsimp only [W1, Wc, scaleCoeffWidth]; omega) _
  have hr_fd : wordToNat (wireResizeWord W1 f_clamped.den) = wordToNat f_clamped.den :=
    wordToNat_wireResize_of_le (by dsimp only [W1, Wc, scaleCoeffWidth]; omega) _
  have hr_bd : wordToNat (wireResizeWord W1 beta_bj.den) = wordToNat beta_bj.den :=
    wordToNat_wireResize_of_le (by dsimp only [W1, Wc, scaleCoeffWidth]; omega) _
  have h2_D : wordToNat T_w.den * wordToNat f_clamped.den < 2 ^ (w_in + W_f + 2) := by
    rw [show w_in + W_f + 2 = (w_in + 1) + (W_f + 1) by omega, pow_add]; exact Nat.mul_lt_mul'' hTd_lt hfd_lt
  have h3_D : wordToNat T_w.den * wordToNat f_clamped.den * wordToNat beta_bj.den < 2 ^ (2 * w_in + W_f + 3) := by
    rw [show 2 * w_in + W_f + 3 = (w_in + W_f + 2) + (w_in + 1) by omega, pow_add]; exact Nat.mul_lt_mul'' h2_D hbd_lt
  have hW1_p2 : 2 ^ (w_in + W_f + 2) ≤ 2 ^ W1 := Nat.pow_le_pow_right (by norm_num) (by dsimp only [W1, Wc, scaleCoeffWidth]; omega)
  have hW1_p3 : 2 ^ (2 * w_in + W_f + 3) ≤ 2 ^ W1 := Nat.pow_le_pow_right (by norm_num) (by dsimp only [W1, Wc, scaleCoeffWidth]; omega)
  set tfDen := (ramMulTrunc W1 (wireResizeWord W1 T_w.den) (wireResizeWord W1 f_clamped.den)).val
  have htfD : wordToNat tfDen = wordToNat T_w.den * wordToNat f_clamped.den := by
    dsimp only [tfDen]
    rw [wordToNat_ramMulTrunc _ _ (by rw [hr_Td, hr_fd]; exact lt_of_lt_of_le h2_D hW1_p2), hr_Td, hr_fd]
  set tfbDen := (ramMulTrunc W1 tfDen (wireResizeWord W1 beta_bj.den)).val
  have hden_final : wordToNat tfbDen = wordToNat T_w.den * wordToNat f_clamped.den * wordToNat beta_bj.den := by
    dsimp only [tfbDen]
    rw [wordToNat_ramMulTrunc _ _ (by rw [htfD, hr_bd]; exact lt_of_lt_of_le h3_D hW1_p3), htfD, hr_bd]
  refine ⟨by rw [hden_final]; exact Nat.mul_pos (Nat.mul_pos hTd hfd) hbd, ?_⟩
  unfold ratWordToReal
  rw [hnum_final, hden_final]
  push_cast; ring

/-- All-branch `totalOps` bound for `ramClipAndTiedOutput` (valid on EVERY branch including failing records!). -/
lemma ramClipAndTiedOutput_totalOps_le {M B_tied w_in : ℕ} (W_f s_out : ℕ)
    (inp : GradFiniteInput M B_tied w_in) (f_clamped : RatWord (W_f + 1))
    (negFlag : Bool) (raw_fp : Fin M → BitWord (s_out + 3)) :
    let Wc := scaleCoeffWidth w_in W_f
    let Wdot := Wc + s_out + 2
    (ramClipAndTiedOutput W_f s_out inp f_clamped negFlag raw_fp).cost.totalOps ≤
      M * (40 * (s_out + 3) + max 1 (Nat.clog 2 (max 2 M) + Wdot)) +
      B_tied * (M * (288 * Wdot ^ 2 + max 1 (Nat.clog 2 (max 2 M) + Wdot)) +
        32 * M * (Wdot + M + 1) ^ 2 + 4 * M * max 1 (Nat.clog 2 (max 2 M) + Wdot) +
        max 1 (Nat.clog 2 (max 2 B_tied) + tiedOutWordWidth M w_in W_f s_out)) := by
  intro Wc Wdot
  simp only [ramClipAndTiedOutput, RAMComp.bind_cost, RAMCost.add_totalOps]
  refine Nat.add_le_add ?_ ?_
  · refine RAMComp.buildArray_totalOps_le M (Nat.clog 2 (max 2 M)) Wdot _ (40 * (s_out + 3)) fun j => ?_
    simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps, RAMCost.zero_totalOps, add_zero]
    exact ramClipRawEst_totalOps_le s_out negFlag (raw_fp j)
  · refine (RAMComp.buildArray_totalOps_le B_tied (Nat.clog 2 (max 2 B_tied))
        (tiedOutWordWidth M w_in W_f s_out) _
        (M * (288 * Wdot ^ 2 + max 1 (Nat.clog 2 (max 2 M) + Wdot)) +
          32 * M * (Wdot + M + 1) ^ 2 + 4 * M * max 1 (Nat.clog 2 (max 2 M) + Wdot)) fun b => ?_).trans (by omega)
    simp only [RAMComp.bind_cost, RAMCost.add_totalOps]
    have ha := RAMComp.buildArray_totalOps_le M (Nat.clog 2 (max 2 M)) Wdot
      (fun j => (ramScaleCoeffRat w_in W_f inp.T_w f_clamped (inp.beta_mat_w b j)).bind fun cRat =>
        ramRatRoundToDyadic Wc s_out cRat)
      (288 * Wdot ^ 2) (fun j => by
        simp only [RAMComp.bind_cost, RAMCost.add_totalOps]
        have h1 := ramScaleCoeffRat_totalOps_le w_in W_f inp.T_w f_clamped (inp.beta_mat_w b j)
        have h2 := ramRatRoundToDyadic_totalOps_le Wc s_out
          (ramScaleCoeffRat w_in W_f inp.T_w f_clamped (inp.beta_mat_w b j)).val
        have hle : (Wc + 1) ^ 2 ≤ Wdot ^ 2 := Nat.pow_le_pow_left (by dsimp only [Wdot]; omega) 2
        dsimp only [Wdot, Wc] at h1 h2 hle ⊢
        omega)
    have hl := ramRoundedLinearComb_totalOps_le M Wdot
      (RAMComp.buildArray M (Nat.clog 2 (max 2 M)) Wdot fun j =>
        (ramScaleCoeffRat w_in W_f inp.T_w f_clamped (inp.beta_mat_w b j)).bind fun cRat =>
          ramRatRoundToDyadic Wc s_out cRat).val
      (RAMComp.buildArray M (Nat.clog 2 (max 2 M)) Wdot fun j =>
        (ramClipRawEst s_out negFlag (raw_fp j)).bind fun cl =>
          RAMComp.pure (wireSignExtend (s_out + 2) (Wc + s_out + 1) cl)).val
    exact (Nat.add_le_add ha hl).trans (by omega)

/-- **Exact Rounding & Tied Row-Sum Error Bound for `ramClipAndTiedOutput`:**
    for ANY `f_clamped` with `0 < wordToNat f_clamped.den` and `0 ≤ ratWordToReal f_clamped ≤ 2 * inp.lam`,
    and ANY raw estimates `raw : Fin M → ℝ`, the computable fixed-point output approximates the
    exact clipped tied sum `∑ j, β_{b, j} * (T * f_clamped * max (-1) (min 1 (±raw j)))` within
    `M * (2 * β * T * λ + 2) / 2 ^ s_out`! -/
theorem ramClipAndTiedOutput_err_le {M B_tied w_in : ℕ} (W_f s_out : ℕ)
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid)
    (f_clamped : RatWord (W_f + 1)) (hfd : 0 < wordToNat f_clamped.den)
    (hf0 : 0 ≤ ratWordToReal f_clamped) (hf_le : ratWordToReal f_clamped ≤ 2 * inp.lam)
    (negFlag : Bool) (raw : Fin M → ℝ) (b : Fin B_tied) :
    let out := (ramClipAndTiedOutput W_f s_out inp f_clamped negFlag
      (fun j => encodeRawForClip s_out (raw j))).val b
    |(intWordToInt out : ℝ) / (2 : ℝ) ^ (2 * s_out) -
      ∑ j : Fin M, inp.betaMat b j *
        (inp.T * ratWordToReal f_clamped * max (-1 : ℝ) (min 1 (if negFlag then -raw j else raw j)))| ≤
      (M : ℝ) * (2 * inp.beta * inp.T * inp.lam + 2) / (2 : ℝ) ^ s_out := by
  intro out
  let Wc := scaleCoeffWidth w_in W_f
  let Wdot := Wc + s_out + 2
  have hout_eq : out =
      (ramRoundedLinearComb M Wdot
        (fun j => (ramRatRoundToDyadic Wc s_out (ramScaleCoeffRat w_in W_f inp.T_w f_clamped (inp.beta_mat_w b j)).val).val)
        (fun j => wireSignExtend (s_out + 2) (Wc + s_out + 1)
          (ramClipRawEst s_out negFlag (encodeRawForClip s_out (raw j))).val)).val := by
    dsimp only [out, ramClipAndTiedOutput]
    rw [RAMComp.bind_val, RAMComp.buildArray_val, RAMComp.bind_val]
    congr 1; congr 1
    · funext j; rw [RAMComp.buildArray_val, RAMComp.bind_val]
    · funext j; rw [RAMComp.buildArray_val, RAMComp.bind_val, RAMComp.pure_val]
  rw [hout_eq]
  let a : Fin M → ℝ := fun j => inp.T * ratWordToReal f_clamped * inp.betaMat b j
  let v : Fin M → ℝ := fun j => max (-1 : ℝ) (min 1 (if negFlag then -raw j else raw j))
  have hsum_eq : ∑ j : Fin M, inp.betaMat b j *
      (inp.T * ratWordToReal f_clamped * max (-1 : ℝ) (min 1 (if negFlag then -raw j else raw j))) =
      ∑ j : Fin M, a j * v j := by
    refine Finset.sum_congr rfl fun j _ => by dsimp only [a, v]; ring
  rw [hsum_eq]
  have hA : ∀ j : Fin M, |a j| ≤ 2 * inp.beta * inp.T * inp.lam := fun j => by
    dsimp only [a]
    rw [abs_mul, abs_mul, abs_of_pos hV.T_pos, abs_of_nonneg hf0]
    have h1 := hV.betaMat_abs_le b j
    calc inp.T * ratWordToReal f_clamped * |inp.betaMat b j|
        ≤ inp.T * (2 * inp.lam) * inp.beta :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf_le hV.T_pos.le) h1 (abs_nonneg _)
            (by have := hV.T_pos; have := hV.lam_pos; positivity)
      _ = 2 * inp.beta * inp.T * inp.lam := by ring
  have hV_bd : ∀ j : Fin M, |v j| ≤ 1 := fun j => by
    dsimp only [v]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have herrA : ∀ j : Fin M,
      |(intWordToInt (ramRatRoundToDyadic Wc s_out
          (ramScaleCoeffRat w_in W_f inp.T_w f_clamped (inp.beta_mat_w b j)).val).val : ℝ) / (2 : ℝ) ^ s_out - a j| ≤
        (1 : ℝ) / (2 : ℝ) ^ s_out := fun j => by
    have hs := ramScaleCoeffRat_val w_in W_f inp.T_w f_clamped (inp.beta_mat_w b j)
      hV.T_den_pos hfd (hV.betaMat_den_pos b j)
    have hr := ramRatRoundToDyadic_spec Wc s_out _ hs.1
    rwa [hs.2] at hr
  have herrV : ∀ j : Fin M,
      |(intWordToInt (wireSignExtend (s_out + 2) (Wc + s_out + 1)
          (ramClipRawEst s_out negFlag (encodeRawForClip s_out (raw j))).val) : ℝ) / (2 : ℝ) ^ s_out - v j| ≤
        (1 : ℝ) / (2 : ℝ) ^ s_out := fun j => by
    rw [intWordToInt_wireSignExtend (by dsimp only [Wc, scaleCoeffWidth]; omega)]
    exact ramClipRawEst_err_le s_out negFlag (raw j)
  have hcomb := ramRoundedLinearComb_err_le M Wdot s_out
    (fun j => (ramRatRoundToDyadic Wc s_out (ramScaleCoeffRat w_in W_f inp.T_w f_clamped (inp.beta_mat_w b j)).val).val)
    (fun j => wireSignExtend (s_out + 2) (Wc + s_out + 1)
      (ramClipRawEst s_out negFlag (encodeRawForClip s_out (raw j))).val)
    a v (2 * inp.beta * inp.T * inp.lam) 1 hA hV_bd herrA herrV
  exact hcomb.trans_eq (by ring)

/-! ### 2E. Zero-Table Dyadic Sampler, Independent Per-Copy Draws & Bell-Parity Separation -/

lemma ramUnifFinDist_eq_finUniformDist (N : ℕ) (hN : 0 < N) :
    ramUnifFinDist N hN = finUniformDist N hN := by
  ext i
  simp [ramUnifFinDist, finUniformDist, ProbDistribution.mk', one_div]

/-- Zero-table dyadic grid sampler produces the EXACT `finUniformDist (2^m_grid)` with
    `tvDist = 0`, `totalOps = m_grid`, `0` RAM reads, and `0` RAM writes! -/
theorem ramDyadicTimeGridSample_spec (m_grid : ℕ) :
    probMap (fun coin => (ramDyadicTimeGridSample m_grid coin).val) (ramUnifBitWordDist m_grid) =
      finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid) ∧
    tvDist (probMap (fun coin => (ramDyadicTimeGridSample m_grid coin).val) (ramUnifBitWordDist m_grid))
           (finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid)) = 0 ∧
    (∀ coin : BitWord m_grid,
      (ramDyadicTimeGridSample m_grid coin).cost.totalOps = m_grid ∧
      (ramDyadicTimeGridSample m_grid coin).cost.ramReads = 0 ∧
      (ramDyadicTimeGridSample m_grid coin).cost.ramWrites = 0) := by
  have hlaw : probMap (fun coin => (ramDyadicTimeGridSample m_grid coin).val) (ramUnifBitWordDist m_grid) =
      finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid) := by
    unfold ramDyadicTimeGridSample
    rw [ramUnifGridSample_probMap_eq, ramUnifFinDist_eq_finUniformDist]
  refine ⟨hlaw, by rw [hlaw]; simp [tvDist], fun coin => ?_⟩
  unfold ramDyadicTimeGridSample
  have hc := ramUnifGridSample_cost m_grid coin
  exact ⟨ramUnifGridSample_totalOps m_grid coin, by rw [hc]; rfl, by rw [hc]; rfl⟩

/-- **Independent Sampling on Every Prepared Copy (`independent_grid_copies_eq_iidSupply`):**
    Drawing `k` INDEPENDENT `m_grid`-bit unbiased coin words `coins ~ probProdPi (fun _ => ramUnifBitWordDist m_grid)`,
    running zero-table `ramDyadicTimeGridSample m_grid (coins j)` separately on each copy `j : Fin k`,
    preparing `stage2CopyPrepKet ... r (s j)`, tracing out the `a_H` block-encoding ancillas, and
    lifting the flag qubit yields the EXACT `k`-copy product state
    `(ampSuffixState ... (finUniformDist (2^m_grid)) V_grid r ψ) ⊗ᴹ^ k`! -/
theorem independent_grid_copies_eq_iidSupply {n a_H : ℕ}
    (m_grid r k : ℕ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_grid : Fin (2 ^ m_grid) → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_grid : ∀ s, V_grid s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (x y : Fin k → QubitVec (n + 1)) :
    let ρ_single : Fin (2 ^ m_grid) → MState (QubitVec (n + 1)) := fun s =>
      liftFlagState (partialTraceAncilla (MState.pure
        (stage2CopyPrepKet U hU U_H hU_H V_grid hV_grid r s)))
    ∑ coins : Fin k → BitWord m_grid,
      ((probProdPi (fun _ : Fin k => ramUnifBitWordDist m_grid) coins : ℝ) : ℂ) *
        ∏ j : Fin k, (ρ_single (ramDyadicTimeGridSample m_grid (coins j)).val).m (x j) (y j) =
      ((ampSuffixState U_H hU_H (finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid)) V_grid hV_grid r
          (unitaryMulKet U hU (zeroQubitKet n))) ⊗ᴹ^ k).m x y := by
  intro ρ_single
  have hsingle_avg :
      ∀ (a b : QubitVec (n + 1)),
        ∑ coin : BitWord m_grid,
          ((ramUnifBitWordDist m_grid coin : ℝ) : ℂ) *
            (ρ_single (ramDyadicTimeGridSample m_grid coin).val).m a b =
        (ampSuffixState U_H hU_H (finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid)) V_grid hV_grid r
            (unitaryMulKet U hU (zeroQubitKet n))).m a b := by
    intro a b
    have hbij := ramUnifGridSample_bijective m_grid
    let e : BitWord m_grid ≃ Fin (2 ^ m_grid) := Equiv.ofBijective _ hbij
    have he_apply : ∀ c, e c = (ramDyadicTimeGridSample m_grid c).val := fun _ => rfl
    have hprob_eq : ∀ c : BitWord m_grid,
        (ramUnifBitWordDist m_grid c : ℝ) = (finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid) (e c) : ℝ) := by
      intro c
      change (1 : ℝ) / (2 : ℝ) ^ m_grid = (((2 ^ m_grid : ℕ) : ℝ))⁻¹
      rw [Nat.cast_pow, Nat.cast_ofNat, one_div]
    simp_rw [← he_apply, hprob_eq]
    rw [Equiv.sum_comp e (fun s =>
      ((finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid) s : ℝ) : ℂ) * (ρ_single s).m a b)]
    rw [← stage2CopyPrep_mix_eq_ampSuffixState U hU U_H hU_H
      (finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid)) V_grid hV_grid r]
    dsimp only [ρ_single, liftFlagState]
    rw [MState.relabel_m, Matrix.submatrix_apply]
    simp_rw [MState.relabel_m, Matrix.submatrix_apply]
    change ∑ s : Fin (2 ^ m_grid),
        ((finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid) s : ℝ) : ℂ) *
          (partialTraceAncilla (MState.pure
            (stage2CopyPrepKet U hU U_H hU_H V_grid hV_grid r s))).m
            ((qubitProdEquiv n).symm a) ((qubitProdEquiv n).symm b) =
      (mixMState (finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid)) (fun s =>
        partialTraceAncilla (MState.pure
          (stage2CopyPrepKet U hU U_H hU_H V_grid hV_grid r s)))).m
        ((qubitProdEquiv n).symm a) ((qubitProdEquiv n).symm b)
    simp only [mixMState, MState.m, HermitianMat.mat_finset_sum, HermitianMat.mat_smul,
      Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
  have hprod_expand :
      ∑ coins : Fin k → BitWord m_grid,
        ((probProdPi (fun _ : Fin k => ramUnifBitWordDist m_grid) coins : ℝ) : ℂ) *
          ∏ j : Fin k, (ρ_single (ramDyadicTimeGridSample m_grid (coins j)).val).m (x j) (y j) =
      ∏ j : Fin k, ∑ coin : BitWord m_grid,
        ((ramUnifBitWordDist m_grid coin : ℝ) : ℂ) *
          (ρ_single (ramDyadicTimeGridSample m_grid coin).val).m (x j) (y j) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun coins _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    change (((∏ j : Fin k, (ramUnifBitWordDist m_grid (coins j) : ℝ)) : ℝ) : ℂ) = _
    push_cast; rfl
  rw [hprod_expand]
  simp_rw [hsingle_avg]
  rfl

/-- **2-Copy Bell-Parity Separation (`shared_vs_independent_suffix_bell_separation`, `app_extensions.tex:241–245`):**
    On 1-qubit `|+⟩` with uniform `{V_0 = I, V_1 = Z}` (`ramDyadicTimeGridSample 1`), measuring
    the 2-copy Bell-parity observable `X ⊗ X`:
    - Under **independent** suffix sampling on each copy (`ρ_avg ⊗ ρ_avg`): expectation `= 0`;
    - Under a **shared** single suffix draw across both copies (`(1/2) (ρ_0 ⊗ ρ_0) + (1/2) (ρ_1 ⊗ ρ_1)`):
      expectation `= 1 ≠ 0`! -/
theorem shared_vs_independent_suffix_bell_separation :
    let ketPlus : Ket (QubitVec 1) :=
      ⟨fun _ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ), by
        have h2 : Fintype.card (QubitVec 1) = 2 := by simp [QubitVec, Qubit]
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Finset.sum_const, Finset.card_univ, h2,
          nsmul_eq_mul]
        norm_num⟩
    let V : Fin 2 → Matrix (QubitVec 1) (QubitVec 1) ℂ := ![1, pauliZ1QubitHerm.mat]
    let hV : ∀ s : Fin 2, V s ∈ Matrix.unitaryGroup (QubitVec 1) ℂ := fun s => by
      fin_cases s
      · exact Submonoid.one_mem _
      · exact pauliMat_unitary _
    let ρ_s : Fin 2 → MState (QubitVec 1) := fun s =>
      unitaryConjState (V s) (hV s) (MState.pure ketPlus)
    let p_unif := probMap (fun c => (ramDyadicTimeGridSample 1 c).val) (ramUnifBitWordDist 1)
    let ρ_indep : MState (QubitVec 1 × QubitVec 1) :=
      (mixMState p_unif ρ_s) ⊗ᴹ (mixMState p_unif ρ_s)
    let ρ_shared : MState (QubitVec 1 × QubitVec 1) :=
      mixMState p_unif (fun s => (ρ_s s) ⊗ᴹ (ρ_s s))
    let XX : HermitianMat (QubitVec 1 × QubitVec 1) ℂ :=
      (pauliHerm (fun _ : Fin 1 => Pauli1.X)).kronecker (pauliHerm (fun _ : Fin 1 => Pauli1.X))
    ρ_indep.exp_val XX = 0 ∧ ρ_shared.exp_val XX = 1 ∧ ρ_indep.exp_val XX ≠ ρ_shared.exp_val XX := by
  intro ketPlus V hV ρ_s p_unif ρ_indep ρ_shared XX
  let X1 : HermitianMat (QubitVec 1) ℂ := pauliHerm (fun _ : Fin 1 => Pauli1.X)
  have hp_eq : p_unif = finUniformDist 2 (by norm_num) := (ramDyadicTimeGridSample_spec 1).1
  have hX_s : ∀ s : Fin 2, (ρ_s s).exp_val X1 = if s = 0 then 1 else -1 := by
    intro s
    have hV_ket : ∀ (u : Matrix (QubitVec 1) (QubitVec 1) ℂ)
        (hu : u ∈ Matrix.unitaryGroup (QubitVec 1) ℂ),
        (unitaryConjState u hu (MState.pure ketPlus)).exp_val X1 =
          (vecInner (u *ᵥ ketPlus.vec) (X1.mat *ᵥ (u *ᵥ ketPlus.vec))).re := fun u hu => by
      rw [unitaryConjState_pure u hu ketPlus, pure_exp_val_eq_vecInner_re]; rfl
    rw [hV_ket (V s) (hV s)]
    let e : QubitVec 1 ≃ Qubit := Equiv.funUnique (Fin 1) Qubit
    fin_cases s
    · change (vecInner ((1 : Matrix (QubitVec 1) (QubitVec 1) ℂ) *ᵥ ketPlus.vec)
          (X1.mat *ᵥ ((1 : Matrix (QubitVec 1) (QubitVec 1) ℂ) *ᵥ ketPlus.vec))).re = 1
      rw [Matrix.one_mulVec]
      have heq_f : ∀ a : QubitVec 1, (X1.mat *ᵥ ketPlus.vec) a = ketPlus.vec a := fun a => by
        change ∑ b : QubitVec 1, (∏ i : Fin 1, pauli1Mat Pauli1.X (a i) (b i)) * ketPlus.vec b = ketPlus.vec a
        rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]
        simp only [Fin.prod_univ_one, e, Equiv.funUnique_symm_apply, pauli1Mat, Qubit.X, ketPlus,
          Matrix.of_apply]
        generalize a 0 = q; fin_cases q <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
      unfold vecInner
      simp_rw [heq_f]
      have h1 : ∑ a : QubitVec 1, star (ketPlus.vec a) * ketPlus.vec a = (1 : ℂ) := by
        have h := vecNormSq_ket ketPlus
        rw [← Complex.ofReal_one, ← h]
        unfold vecNormSq; push_cast
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.star_def, Complex.conj_mul']
      rw [h1, Complex.one_re]
    · change (vecInner (pauliZ1QubitHerm.mat *ᵥ ketPlus.vec)
          (X1.mat *ᵥ (pauliZ1QubitHerm.mat *ᵥ ketPlus.vec))).re = -1
      have hZ_ket : ∀ a : QubitVec 1,
          (pauliZ1QubitHerm.mat *ᵥ ketPlus.vec) a =
            (if a 0 = 0 then (1 : ℂ) else -1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := fun a => by
        change ∑ b : QubitVec 1, (∏ i : Fin 1, pauli1Mat Pauli1.Z (a i) (b i)) * ketPlus.vec b = _
        rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]
        simp only [Fin.prod_univ_one, e, Equiv.funUnique_symm_apply, pauli1Mat, Qubit.Z, ketPlus,
          Matrix.of_apply]
        generalize a 0 = q; fin_cases q <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hXZ_ket : ∀ a : QubitVec 1,
          (X1.mat *ᵥ (pauliZ1QubitHerm.mat *ᵥ ketPlus.vec)) a =
            -(pauliZ1QubitHerm.mat *ᵥ ketPlus.vec) a := fun a => by
        change ∑ b : QubitVec 1, (∏ i : Fin 1, pauli1Mat Pauli1.X (a i) (b i)) *
            (pauliZ1QubitHerm.mat *ᵥ ketPlus.vec) b = -(pauliZ1QubitHerm.mat *ᵥ ketPlus.vec) a
        rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]
        simp only [Fin.prod_univ_one, e, Equiv.funUnique_symm_apply, pauli1Mat, Qubit.X, hZ_ket,
          Matrix.of_apply]
        generalize a 0 = q; fin_cases q <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
      unfold vecInner
      simp_rw [hXZ_ket, mul_neg, Finset.sum_neg_distrib, Complex.neg_re]
      have h1 : (∑ a : QubitVec 1,
          star ((pauliZ1QubitHerm.mat *ᵥ ketPlus.vec) a) * (pauliZ1QubitHerm.mat *ᵥ ketPlus.vec) a).re = 1 := by
        have hunit := pauliMat_unitary (fun _ : Fin 1 => Pauli1.Z)
        have hnorm : vecNormSq (pauliZ1QubitHerm.mat *ᵥ ketPlus.vec) = 1 := by
          change vecNormSq (pauliMat (fun _ : Fin 1 => Pauli1.Z) *ᵥ ketPlus.vec) = 1
          rw [vecNormSq_unitary_mulVec hunit, vecNormSq_ket]
        rw [← hnorm]; unfold vecNormSq
        have heq : ∑ a : QubitVec 1,
            star ((pauliZ1QubitHerm.mat *ᵥ ketPlus.vec) a) * (pauliZ1QubitHerm.mat *ᵥ ketPlus.vec) a =
            ((∑ a : QubitVec 1, ‖(pauliZ1QubitHerm.mat *ᵥ ketPlus.vec) a‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Complex.star_def, Complex.conj_mul']
        rw [heq, Complex.ofReal_re]
      rw [h1]
  have hprod_exp : ∀ (σ₁ σ₂ : MState (QubitVec 1)),
      (σ₁ ⊗ᴹ σ₂).exp_val XX = σ₁.exp_val X1 * σ₂.exp_val X1 := fun σ₁ σ₂ => by
    dsimp only [XX]
    rw [MState.exp_val, MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace,
      HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex,
      RCLike.re_to_complex, RCLike.re_to_complex, MState.mat_M, MState.mat_M, MState.mat_M]
    have hmul : (σ₁ ⊗ᴹ σ₂).m * (X1.kronecker X1).mat = (σ₁.m * X1.mat) ⊗ₖ (σ₂.m * X1.mat) := by
      change (σ₁.m ⊗ₖ σ₂.m) * (X1.mat ⊗ₖ X1.mat) = _
      exact (Matrix.mul_kronecker_mul σ₁.m X1.mat σ₂.m X1.mat).symm
    rw [hmul, Matrix.trace_kronecker, Complex.mul_re]
    have him : ∀ σ : MState (QubitVec 1), (σ.m * X1.mat).trace.im = 0 := fun σ => by
      have hconj : star (σ.m * X1.mat).trace = (σ.m * X1.mat).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, X1.H.eq,
          show σ.mᴴ = σ.m from σ.M.H.eq, Matrix.trace_mul_comm]
      have him0 := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him0; linarith
    rw [him σ₁, him σ₂, mul_zero, sub_zero]
  have havg_X : (mixMState p_unif ρ_s).exp_val X1 = 0 := by
    rw [mixMState_exp_val, hp_eq]
    change ∑ i : Fin 2, (finUniformDist 2 (by norm_num) i : ℝ) * (ρ_s i).exp_val X1 = 0
    rw [Fin.sum_univ_two]
    simp only [finUniformDist_apply, hX_s, ↓reduceIte, Fin.one_eq_zero_iff]
    norm_num
  have hind : ρ_indep.exp_val XX = 0 := by
    dsimp only [ρ_indep]; rw [hprod_exp, havg_X, mul_zero]
  have hsh : ρ_shared.exp_val XX = 1 := by
    dsimp only [ρ_shared]
    rw [mixMState_exp_val, hp_eq]
    change ∑ i : Fin 2, (finUniformDist 2 (by norm_num) i : ℝ) * ((ρ_s i) ⊗ᴹ (ρ_s i)).exp_val XX = 1
    rw [Fin.sum_univ_two]
    simp only [finUniformDist_apply, hprod_exp, hX_s, ↓reduceIte, Fin.one_eq_zero_iff]
    norm_num
  exact ⟨hind, hsh, by rw [hind, hsh]; norm_num⟩

end ControllerSpecsAndIndependentCopies

end

end WUP.ADAPTGradients
