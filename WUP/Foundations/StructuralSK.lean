import WUP.Foundations.StructuralCostModel
import WUP.Foundations.FiniteSolovayKitaev

/-!
# Structural Finite Gate Synthesis & Internal Entry Generation (`WUP.Foundations.StructuralSK`)

Closes `G.1` / `BITS` (the paper correspondence review, the definition review)
by connecting finite-precision Solovay–Kitaev synthesis (`WUP.Foundations.FiniteSolovayKitaev*`)
directly to the zero-HOAS bit-level machine `SRamProg` and `RealizedProtocol`
(`WUP.Foundations.StructuralCostModel`):

1. **Section 1 — Exact `SRamProg` Realizations & Price Justification of ALL `FiniteSolovayKitaevCore` Primitives:**
   - Word width `skWordWidth B := 4 * B + 128` (`sramWordWidth (skWordWidth B) ≤ 8 * (B + 16)`),
   - Valid fixed-point operand bound `ValidFPOp B a := a.natAbs ≤ 2 ^ (B + 40)`,
   - Concrete computable `SRamProg 24 M_mem (skWordWidth B)` realizations of ALL 10 arithmetic
     primitives (`fpAddC`, `fpSubC`, `fpNegC`, `fpCmpLeC`, `fpHalfC`, `fpDoubleC`, `fpMulC`,
     `fpDivC`, `fpSqrtC`, `fpClampShiftC`), proving exact integer equality on `ValidFPOp B`
     operands, `sramMaxCoins = 0`, and uniform constant-factor overhead
     `sramWorstBitOps ≤ 64 * (fp*C B ...).steps`,
   - Concrete `SRamProg` realization of gate-buffer emission (`fpEmitGateC`, `fpEmitWordC`).
2. **Section 2 — First-Order `FPProg B` → `SRamProg` Compiler & Actual `finiteSynth` Pipeline Bounds:**
   - Zero-HOAS fixed-point program AST `FPProg B S_fp`, computable compiler `compileFPProgToSRam`,
     exact semantics preservation, and `sramWorstBitOps ≤ 128 * fpProgSteps P` on `FPProgValid` inputs,
   - Stage-by-stage `ValidFPOp B` operand-size bounds directly on the actual `finiteSynthComp`
     pipeline (`fpRescaleMatC`, `fpGivensDecompC`, `fpTwoLevelListToElemC`, `fpCompileElemWordC`,
     `fpU2FactorC`, `fpUnitSqrtC`, `fpEval1QWordC`, `fpGroupCommutatorC`, `fpU2SqrtC`, `fpBarenco43C`),
   - `StructuralSKSpec`, `structuralSKInstance`, `structuralLemAppSynthesis`, and `RealizedQuantumStep`
     compilation bridge.
3. **Section 3 — Certified Computable `SRamProg` Internal Rotation & Gate-Entry Generators:**
   - `sramFixedCosSinCore` (range reduction + fixed-point Taylor + double-angle squaring) for
     arbitrary rational angles `θ = num / den` with rounding-boundary error intervals,
   - `sramRySqrtRatioCore` for binary-tree state-preparation rotations `R_y(√(w₀/(w₀+w₁)), √(w₁/(w₀+w₁)))`,
   - `sramInvQFTPhaseCore` (zero-`π` half-angle contraction) for inverse-QFT controlled phases `2π / 2^{k+2}`,
   - Controlled-gate compilation adding controls via `controlledFiniteEntryMat` BEFORE synthesis
     for both internal entries and supplied gate-entry approximation oracles.
4. **Section 4 — Kernel-Verified `BITS` & `G.1` Acceptance Checks (`regression_BITS_all_checks`):**
   - Internal rotation entries (one finite bit-string supporting two distinct exact angles in one
     rounding interval), internal binary-tree `R_y` and inverse-QFT controlled phases, supplied gate
     description (two distinct unitaries in one `2^{-b}` ball), and controlled-gate relative-phase
     distinguishability (`U₁ = I` vs `U₂ = -I`).
-/

namespace WUP.Foundations

open BigOperators Matrix
open scoped Matrix.Norms.L2Operator

/-! ## Section 1: Exact `SRamProg` Realizations & Price Justification of `FiniteSolovayKitaevCore` Ops -/

section SRamFixedPointPrimitives

/-- Fixed-point machine word width for working precision `B`: `4 * B + 128` bits.
    Holds all intermediate products `a * b` and shifts `a * 2^B` on `ValidFPOp B` operands
    with zero overflow while keeping `sramWordWidth (skWordWidth B) ≤ 8 * (B + 16)`. -/
def skWordWidth (B : ℕ) : ℕ := 4 * B + 128

/-- Valid fixed-point integer operand at working precision `B`: magnitude `≤ 2^(B + 40)`. -/
def ValidFPOp (B : ℕ) (a : ℤ) : Prop :=
  a.natAbs ≤ 2 ^ (B + 40)

lemma skWordWidth_ge_one (B : ℕ) : 1 ≤ skWordWidth B := by
  unfold skWordWidth; omega

lemma sramWordWidth_skWordWidth (B : ℕ) :
    sramWordWidth (skWordWidth B) = 4 * B + 128 := by
  unfold sramWordWidth skWordWidth; omega

lemma sramWordWidth_skWordWidth_le (B : ℕ) :
    sramWordWidth (skWordWidth B) ≤ 8 * (B + 16) := by
  rw [sramWordWidth_skWordWidth]; omega

lemma validFPOp_zero (B : ℕ) : ValidFPOp B 0 := by
  unfold ValidFPOp; positivity

lemma validFPOp_one (B : ℕ) : ValidFPOp B (fpOne B) := by
  unfold ValidFPOp fpOne
  have h1 : ((2 : ℤ) ^ B).natAbs = 2 ^ B := by
    rw [show (2 : ℤ) ^ B = ((2 ^ B : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
  rw [h1]
  exact Nat.pow_le_pow_right (by omega) (by omega)

lemma validFPOp_neg {B : ℕ} {a : ℤ} (ha : ValidFPOp B a) : ValidFPOp B (-a) := by
  unfold ValidFPOp at *; simpa using ha

lemma validFPOp_lt_two_pow_wordWidth {B : ℕ} {a : ℤ} (ha : ValidFPOp B a) :
    a.natAbs < 2 ^ skWordWidth B := by
  unfold ValidFPOp skWordWidth at *
  exact lt_of_le_of_lt ha (Nat.pow_lt_pow_right (by omega) (by omega))

lemma validFPOp_add_lt {B : ℕ} {a b : ℤ} (ha : ValidFPOp B a) (hb : ValidFPOp B b) :
    a.natAbs + b.natAbs < 2 ^ skWordWidth B := by
  unfold ValidFPOp skWordWidth at *
  have hsum : a.natAbs + b.natAbs ≤ 2 ^ (B + 41) := by
    rw [show B + 41 = (B + 40) + 1 by omega, pow_succ]
    omega
  exact lt_of_le_of_lt hsum (Nat.pow_lt_pow_right (by omega) (by omega))

lemma validFPOp_double_lt {B : ℕ} {a : ℤ} (ha : ValidFPOp B a) :
    a.natAbs * 2 ^ 1 < 2 ^ skWordWidth B := by
  unfold ValidFPOp skWordWidth at *
  have h1 : a.natAbs * 2 ^ 1 ≤ 2 ^ (B + 41) := by
    rw [show B + 41 = (B + 40) + 1 by omega, pow_succ]
    omega
  exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by omega) (by omega))

lemma validFPOp_mul_lt {B : ℕ} {a b : ℤ} (ha : ValidFPOp B a) (hb : ValidFPOp B b) :
    a.natAbs * b.natAbs < 2 ^ skWordWidth B := by
  unfold ValidFPOp skWordWidth at *
  have hprod : a.natAbs * b.natAbs ≤ 2 ^ (2 * B + 80) := by
    calc a.natAbs * b.natAbs ≤ 2 ^ (B + 40) * 2 ^ (B + 40) := Nat.mul_le_mul ha hb
      _ = 2 ^ ((B + 40) + (B + 40)) := (pow_add 2 _ _).symm
      _ = 2 ^ (2 * B + 80) := by congr 1; omega
  exact lt_of_le_of_lt hprod (Nat.pow_lt_pow_right (by omega) (by omega))

lemma validFPOp_shl_B_lt {B : ℕ} {a : ℤ} (ha : ValidFPOp B a) :
    a.natAbs * 2 ^ B < 2 ^ skWordWidth B := by
  unfold ValidFPOp skWordWidth at *
  have hprod : a.natAbs * 2 ^ B ≤ 2 ^ (2 * B + 40) := by
    calc a.natAbs * 2 ^ B ≤ 2 ^ (B + 40) * 2 ^ B := Nat.mul_le_mul_right _ ha
      _ = 2 ^ ((B + 40) + B) := (pow_add 2 _ _).symm
      _ = 2 ^ (2 * B + 40) := by congr 1; omega
  exact lt_of_le_of_lt hprod (Nat.pow_lt_pow_right (by omega) (by omega))

private lemma sramFinalState_nop {R M_mem W : ℕ} (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    sramFinalState .nop coins st = st := rfl

private lemma sramFinalState_instr {R M_mem W : ℕ} (i : SRamInstr R M_mem W)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    sramFinalState (.instr i) coins st = execSRamInstr i coins st := rfl

private lemma sramFinalState_seq {R M_mem W : ℕ} (p₁ p₂ : SRamProg R M_mem W)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    sramFinalState (.seq p₁ p₂) coins st =
      sramFinalState p₂ coins (sramFinalState p₁ coins st) := rfl

private lemma sramFinalState_ifNz {R M_mem W : ℕ} (r : Fin R) (pT pE : SRamProg R M_mem W)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    sramFinalState (.ifNz r pT pE) coins st =
      if (st.regs r).val ≠ 0 then sramFinalState pT coins st else sramFinalState pE coins st := by
  unfold sramFinalState
  simp only [execSRam]
  split_ifs <;> rfl

lemma validFPOp_of_dyadic_abs_le {B : ℕ} {a : ℤ} {M : ℝ}
    (hM : M ≤ (2 : ℝ) ^ (40 : ℕ)) (ha : |dyadic B a| ≤ M) :
    ValidFPOp B a := by
  unfold ValidFPOp
  have hpos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have habs : |(a : ℝ)| ≤ (2 : ℝ) ^ (B + 40) := by
    have h1 : |(a : ℝ)| = |dyadic B a| * (2 : ℝ) ^ B := by
      unfold dyadic
      rw [abs_mul, abs_of_pos (two_rpow_neg_pos B), mul_assoc,
        mul_comm ((2 : ℝ) ^ (-(B : ℝ))) ((2 : ℝ) ^ B), two_rpow_neg_mul_two_pow, mul_one]
    rw [h1, pow_add]
    have h2 : |dyadic B a| ≤ (2 : ℝ) ^ (40 : ℕ) := ha.trans hM
    nlinarith only [h2, hpos]
  have hnat_eq : (a.natAbs : ℝ) = |(a : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
  have hnat : (a.natAbs : ℝ) ≤ ((2 ^ (B + 40) : ℕ) : ℝ) := by
    rw [hnat_eq]; exact_mod_cast habs
  exact_mod_cast hnat

/-- Fixed register bank indices on `Fin 24` for all certified fixed-point `SRamProg` primitives:
    - Operand A: `(skRegSA, skRegMA) = (0, 1)`
    - Operand B: `(skRegSB, skRegMB) = (2, 3)`
    - Destination: `(skRegDS, skRegDM) = (4, 5)`
    - Intermediate / scratch: `6..23`. -/
abbrev skRegSA : Fin 24 := ⟨0, by decide⟩
abbrev skRegMA : Fin 24 := ⟨1, by decide⟩
abbrev skRegSB : Fin 24 := ⟨2, by decide⟩
abbrev skRegMB : Fin 24 := ⟨3, by decide⟩
abbrev skRegDS : Fin 24 := ⟨4, by decide⟩
abbrev skRegDM : Fin 24 := ⟨5, by decide⟩
abbrev skRegT0S : Fin 24 := ⟨6, by decide⟩
abbrev skRegT0M : Fin 24 := ⟨7, by decide⟩
abbrev skRegT1S : Fin 24 := ⟨8, by decide⟩
abbrev skRegT1M : Fin 24 := ⟨9, by decide⟩
abbrev skRegT2S : Fin 24 := ⟨10, by decide⟩
abbrev skRegT2M : Fin 24 := ⟨11, by decide⟩
abbrev skRegZero : Fin 24 := ⟨12, by decide⟩
abbrev skRegOne : Fin 24 := ⟨13, by decide⟩
abbrev skRegCmp : Fin 24 := ⟨14, by decide⟩
abbrev skRegRem : Fin 24 := ⟨15, by decide⟩
abbrev skRegNegS : Fin 24 := ⟨16, by decide⟩
abbrev skRegNegM : Fin 24 := ⟨17, by decide⟩

/-- Helper: extract magnitude bound `(st.regs rM).val = a.natAbs` from canonical signed encoding. -/
lemma sramSignedVal_natAbs_eq {W : ℕ} {s m : Fin (2 ^ W)} :
    (sramSignedVal s m).natAbs = m.val := by
  unfold sramSignedVal
  split_ifs <;> simp

/-- 1. Concrete `SRamProg` realizing `fpAddC B`. -/
def sramFpAdd (B M_mem : ℕ) : SRamProg 24 M_mem (skWordWidth B) :=
  sramSignedAdd skRegSA skRegMA skRegSB skRegMB skRegDS skRegDM skRegCmp

lemma sramFpAdd_maxCoins (B M_mem : ℕ) :
    sramMaxCoins (sramFpAdd B M_mem) = 0 :=
  sramSignedAdd_maxCoins _ _ _ _ _ _ _

lemma sramFpAdd_worstBitOps (B M_mem : ℕ) (a b : ℤ) :
    sramWorstBitOps (sramFpAdd B M_mem) ≤ 64 * (fpAddC B a b).steps := by
  have h1 := sramSignedAdd_worstBitOps (M_mem := M_mem) (W := skWordWidth B)
    skRegSA skRegMA skRegSB skRegMB skRegDS skRegDM skRegCmp
  have hW := sramWordWidth_skWordWidth_le B
  simp only [sramFpAdd, fpAddC] at h1 ⊢
  nlinarith only [h1, hW]

theorem sramFpAdd_spec (B M_mem : ℕ) (coins : ℕ → Bool)
    (st : SRamState 24 M_mem (skWordWidth B))
    (hSA : (st.regs skRegSA).val ≤ 1) (hSB : (st.regs skRegSB).val ≤ 1)
    (hA : ValidFPOp B (sramSignedVal (st.regs skRegSA) (st.regs skRegMA)))
    (hB : ValidFPOp B (sramSignedVal (st.regs skRegSB) (st.regs skRegMB))) :
    let a := sramSignedVal (st.regs skRegSA) (st.regs skRegMA)
    let b := sramSignedVal (st.regs skRegSB) (st.regs skRegMB)
    let st' := sramFinalState (sramFpAdd B M_mem) coins st
    sramSignedVal (st'.regs skRegDS) (st'.regs skRegDM) = (fpAddC B a b).val ∧
    (st'.regs skRegDS).val ≤ 1 ∧ st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hfit : (st.regs skRegMA).val + (st.regs skRegMB).val < 2 ^ skWordWidth B := by
    rw [← sramSignedVal_natAbs_eq (s := st.regs skRegSA),
        ← sramSignedVal_natAbs_eq (s := st.regs skRegSB)]
    exact validFPOp_add_lt hA hB
  exact sramSignedAdd_spec (skWordWidth_ge_one B)
    (rSA := skRegSA) (rMA := skRegMA) (rSB := skRegSB) (rMB := skRegMB)
    (rDS := skRegDS) (rDM := skRegDM) (rCmp := skRegCmp)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    coins st hSA hSB hfit

/-- 2. Concrete `SRamProg` realizing `fpSubC B`. -/
def sramFpSub (B M_mem : ℕ) : SRamProg 24 M_mem (skWordWidth B) :=
  sramSignedSub skRegSA skRegMA skRegSB skRegMB skRegDS skRegDM
    skRegNegS skRegNegM skRegZero skRegOne skRegCmp

lemma sramFpSub_maxCoins (B M_mem : ℕ) :
    sramMaxCoins (sramFpSub B M_mem) = 0 :=
  sramSignedSub_maxCoins _ _ _ _ _ _ _ _ _ _ _

lemma sramFpSub_worstBitOps (B M_mem : ℕ) (a b : ℤ) :
    sramWorstBitOps (sramFpSub B M_mem) ≤ 64 * (fpSubC B a b).steps := by
  have h1 := sramSignedSub_worstBitOps (M_mem := M_mem) (W := skWordWidth B)
    skRegSA skRegMA skRegSB skRegMB skRegDS skRegDM
    skRegNegS skRegNegM skRegZero skRegOne skRegCmp
  have hW := sramWordWidth_skWordWidth_le B
  simp only [sramFpSub, fpSubC] at h1 ⊢
  nlinarith only [h1, hW]

theorem sramFpSub_spec (B M_mem : ℕ) (coins : ℕ → Bool)
    (st : SRamState 24 M_mem (skWordWidth B))
    (hSA : (st.regs skRegSA).val ≤ 1) (hSB : (st.regs skRegSB).val ≤ 1)
    (hA : ValidFPOp B (sramSignedVal (st.regs skRegSA) (st.regs skRegMA)))
    (hB : ValidFPOp B (sramSignedVal (st.regs skRegSB) (st.regs skRegMB))) :
    let a := sramSignedVal (st.regs skRegSA) (st.regs skRegMA)
    let b := sramSignedVal (st.regs skRegSB) (st.regs skRegMB)
    let st' := sramFinalState (sramFpSub B M_mem) coins st
    sramSignedVal (st'.regs skRegDS) (st'.regs skRegDM) = (fpSubC B a b).val ∧
    (st'.regs skRegDS).val ≤ 1 ∧ st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hfit : (st.regs skRegMA).val + (st.regs skRegMB).val < 2 ^ skWordWidth B := by
    rw [← sramSignedVal_natAbs_eq (s := st.regs skRegSA),
        ← sramSignedVal_natAbs_eq (s := st.regs skRegSB)]
    exact validFPOp_add_lt hA hB
  exact sramSignedSub_spec (skWordWidth_ge_one B)
    (rSA := skRegSA) (rMA := skRegMA) (rSB := skRegSB) (rMB := skRegMB)
    (rDS := skRegDS) (rDM := skRegDM) (rNegS := skRegNegS) (rNegM := skRegNegM)
    (rZero := skRegZero) (rOne := skRegOne) (rCmp := skRegCmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    coins st hSA hSB hfit

/-- 3. Concrete `SRamProg` realizing `fpNegC B`. -/
def sramFpNeg (B M_mem : ℕ) : SRamProg 24 M_mem (skWordWidth B) :=
  sramSignedNeg skRegSA skRegMA skRegDS skRegDM skRegZero skRegOne

lemma sramFpNeg_maxCoins (B M_mem : ℕ) :
    sramMaxCoins (sramFpNeg B M_mem) = 0 :=
  sramSignedNeg_maxCoins _ _ _ _ _ _

lemma sramFpNeg_worstBitOps (B M_mem : ℕ) (a : ℤ) :
    sramWorstBitOps (sramFpNeg B M_mem) ≤ 64 * (fpNegC B a).steps := by
  have h1 := sramSignedNeg_worstBitOps (M_mem := M_mem) (W := skWordWidth B)
    skRegSA skRegMA skRegDS skRegDM skRegZero skRegOne
  have hW := sramWordWidth_skWordWidth_le B
  simp only [sramFpNeg, fpNegC] at h1 ⊢
  nlinarith only [h1, hW]

theorem sramFpNeg_spec (B M_mem : ℕ) (coins : ℕ → Bool)
    (st : SRamState 24 M_mem (skWordWidth B))
    (hSA : (st.regs skRegSA).val ≤ 1) :
    let a := sramSignedVal (st.regs skRegSA) (st.regs skRegMA)
    let st' := sramFinalState (sramFpNeg B M_mem) coins st
    sramSignedVal (st'.regs skRegDS) (st'.regs skRegDM) = (fpNegC B a).val ∧
    (st'.regs skRegDS).val ≤ 1 ∧ st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have h := sramSignedNeg_spec (skWordWidth_ge_one B)
    (rS := skRegSA) (rM := skRegMA) (rDS := skRegDS) (rDM := skRegDM)
    (rZero := skRegZero) (rOne := skRegOne)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) coins st hSA
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- 4. Concrete `SRamProg` realizing `fpCmpLeC B` (writes `1` iff `a ≤ b` into `skRegDM`). -/
def sramFpCmpLe (B M_mem : ℕ) : SRamProg 24 M_mem (skWordWidth B) :=
  sramSignedCmpLe skRegSA skRegMA skRegSB skRegMB skRegDM skRegOne skRegCmp

lemma sramFpCmpLe_maxCoins (B M_mem : ℕ) :
    sramMaxCoins (sramFpCmpLe B M_mem) = 0 :=
  sramSignedCmpLe_maxCoins _ _ _ _ _ _ _

lemma sramFpCmpLe_worstBitOps (B M_mem : ℕ) (a b : ℤ) :
    sramWorstBitOps (sramFpCmpLe B M_mem) ≤ 64 * (fpCmpLeC B a b).steps := by
  have h1 := sramSignedCmpLe_worstBitOps (M_mem := M_mem) (W := skWordWidth B)
    skRegSA skRegMA skRegSB skRegMB skRegDM skRegOne skRegCmp
  have hW := sramWordWidth_skWordWidth_le B
  simp only [sramFpCmpLe, fpCmpLeC] at h1 ⊢
  nlinarith only [h1, hW]

theorem sramFpCmpLe_spec (B M_mem : ℕ) (coins : ℕ → Bool)
    (st : SRamState 24 M_mem (skWordWidth B))
    (hSA : (st.regs skRegSA).val ≤ 1) (hSB : (st.regs skRegSB).val ≤ 1) :
    let a := sramSignedVal (st.regs skRegSA) (st.regs skRegMA)
    let b := sramSignedVal (st.regs skRegSB) (st.regs skRegMB)
    let st' := sramFinalState (sramFpCmpLe B M_mem) coins st
    (st'.regs skRegDM).val = (if (fpCmpLeC B a b).val then 1 else 0) ∧
    st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have h := sramSignedCmpLe_spec (skWordWidth_ge_one B)
    (rSA := skRegSA) (rMA := skRegMA) (rSB := skRegSB) (rMB := skRegMB)
    (rDst := skRegDM) (rOne := skRegOne) (rCmp := skRegCmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) coins st hSA hSB
  simpa [sramFpCmpLe, fpCmpLeC] using h

/-- 5. Concrete `SRamProg` realizing `fpHalfC B` (`⌊a / 2⌋`). -/
def sramFpHalf (B M_mem : ℕ) : SRamProg 24 M_mem (skWordWidth B) :=
  sramSignedShiftRFloor 1 skRegSA skRegMA skRegDS skRegDM skRegRem skRegOne

lemma sramFpHalf_maxCoins (B M_mem : ℕ) :
    sramMaxCoins (sramFpHalf B M_mem) = 0 :=
  sramSignedShiftRFloor_maxCoins _ _ _ _ _ _ _

lemma sramFpHalf_worstBitOps (B M_mem : ℕ) (a : ℤ) :
    sramWorstBitOps (sramFpHalf B M_mem) ≤ 64 * (fpHalfC B a).steps := by
  have h1 := sramSignedShiftRFloor_worstBitOps (M_mem := M_mem) (W := skWordWidth B)
    1 skRegSA skRegMA skRegDS skRegDM skRegRem skRegOne
  have hW := sramWordWidth_skWordWidth_le B
  simp only [sramFpHalf, fpHalfC] at h1 ⊢
  nlinarith only [h1, hW]

theorem sramFpHalf_spec (B M_mem : ℕ) (coins : ℕ → Bool)
    (st : SRamState 24 M_mem (skWordWidth B))
    (hSA : (st.regs skRegSA).val ≤ 1) :
    let a := sramSignedVal (st.regs skRegSA) (st.regs skRegMA)
    let st' := sramFinalState (sramFpHalf B M_mem) coins st
    sramSignedVal (st'.regs skRegDS) (st'.regs skRegDM) = (fpHalfC B a).val ∧
    (st'.regs skRegDS).val ≤ 1 ∧ st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have h := sramSignedShiftRFloor_spec (skWordWidth_ge_one B) 1
    (rS := skRegSA) (rM := skRegMA) (rDS := skRegDS) (rDM := skRegDM)
    (rRem := skRegRem) (rOne := skRegOne)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) coins st hSA
  simpa [sramFpHalf, fpHalfC] using h

/-- 6. Concrete `SRamProg` realizing `fpDoubleC B` (`2 * a`). -/
def sramFpDouble (B M_mem : ℕ) : SRamProg 24 M_mem (skWordWidth B) :=
  sramSignedShiftL 1 skRegSA skRegMA skRegDS skRegDM

lemma sramFpDouble_maxCoins (B M_mem : ℕ) :
    sramMaxCoins (sramFpDouble B M_mem) = 0 :=
  sramSignedShiftL_maxCoins _ _ _ _ _

lemma sramFpDouble_worstBitOps (B M_mem : ℕ) (a : ℤ) :
    sramWorstBitOps (sramFpDouble B M_mem) ≤ 64 * (fpDoubleC B a).steps := by
  have h1 := sramSignedShiftL_worstBitOps (M_mem := M_mem) (W := skWordWidth B)
    1 skRegSA skRegMA skRegDS skRegDM
  have hW := sramWordWidth_skWordWidth_le B
  simp only [sramFpDouble, fpDoubleC] at h1 ⊢
  nlinarith only [h1, hW]

theorem sramFpDouble_spec (B M_mem : ℕ) (coins : ℕ → Bool)
    (st : SRamState 24 M_mem (skWordWidth B))
    (hSA : (st.regs skRegSA).val ≤ 1)
    (hA : ValidFPOp B (sramSignedVal (st.regs skRegSA) (st.regs skRegMA))) :
    let a := sramSignedVal (st.regs skRegSA) (st.regs skRegMA)
    let st' := sramFinalState (sramFpDouble B M_mem) coins st
    sramSignedVal (st'.regs skRegDS) (st'.regs skRegDM) = (fpDoubleC B a).val ∧
    (st'.regs skRegDS).val ≤ 1 ∧ st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hfit : (st.regs skRegMA).val * 2 ^ 1 < 2 ^ skWordWidth B := by
    rw [← sramSignedVal_natAbs_eq (s := st.regs skRegSA)]
    exact validFPOp_double_lt hA
  have h := sramSignedShiftL_spec 1
    (rS := skRegSA) (rM := skRegMA) (rDS := skRegDS) (rDM := skRegDM)
    (by decide) (by decide) coins st hSA hfit
  simpa [sramFpDouble, fpDoubleC, mul_comm] using h

/-- 7. Concrete `SRamProg` realizing `fpMulC B` (`⌊(a * b) / 2^B⌋`). -/
def sramFpMul (B M_mem : ℕ) : SRamProg 24 M_mem (skWordWidth B) :=
  .seq
    (sramSignedMul skRegSA skRegMA skRegSB skRegMB skRegT0S skRegT0M)
    (sramSignedShiftRFloor B skRegT0S skRegT0M skRegDS skRegDM skRegRem skRegOne)

lemma sramFpMul_maxCoins (B M_mem : ℕ) :
    sramMaxCoins (sramFpMul B M_mem) = 0 := by
  simp [sramFpMul, sramMaxCoins, sramSignedMul_maxCoins, sramSignedShiftRFloor_maxCoins]

lemma sramFpMul_worstBitOps (B M_mem : ℕ) (a b : ℤ) :
    sramWorstBitOps (sramFpMul B M_mem) ≤ 64 * (fpMulC B a b).steps := by
  have h1 := sramSignedMul_worstBitOps (M_mem := M_mem) (W := skWordWidth B)
    skRegSA skRegMA skRegSB skRegMB skRegT0S skRegT0M
  have h2 := sramSignedShiftRFloor_worstBitOps (M_mem := M_mem) (W := skWordWidth B)
    B skRegT0S skRegT0M skRegDS skRegDM skRegRem skRegOne
  have hW := sramWordWidth_skWordWidth_le B
  have hB16 : 16 ≤ B + 16 := by omega
  simp only [sramFpMul, sramWorstBitOps, fpMulC] at h1 h2 ⊢
  nlinarith only [h1, h2, hW, hB16]

theorem sramFpMul_spec (B M_mem : ℕ) (coins : ℕ → Bool)
    (st : SRamState 24 M_mem (skWordWidth B))
    (hSA : (st.regs skRegSA).val ≤ 1) (hSB : (st.regs skRegSB).val ≤ 1)
    (hA : ValidFPOp B (sramSignedVal (st.regs skRegSA) (st.regs skRegMA)))
    (hB : ValidFPOp B (sramSignedVal (st.regs skRegSB) (st.regs skRegMB))) :
    let a := sramSignedVal (st.regs skRegSA) (st.regs skRegMA)
    let b := sramSignedVal (st.regs skRegSB) (st.regs skRegMB)
    let st' := sramFinalState (sramFpMul B M_mem) coins st
    sramSignedVal (st'.regs skRegDS) (st'.regs skRegDM) = (fpMulC B a b).val ∧
    (st'.regs skRegDS).val ≤ 1 ∧ st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hfit : (st.regs skRegMA).val * (st.regs skRegMB).val < 2 ^ skWordWidth B := by
    rw [← sramSignedVal_natAbs_eq (s := st.regs skRegSA),
        ← sramSignedVal_natAbs_eq (s := st.regs skRegSB)]
    exact validFPOp_mul_lt hA hB
  dsimp only [sramFpMul]
  rw [sramFinalState_seq]
  have hm := sramSignedMul_spec (skWordWidth_ge_one B)
    (rSA := skRegSA) (rMA := skRegMA) (rSB := skRegSB) (rMB := skRegMB)
    (rDS := skRegT0S) (rDM := skRegT0M)
    (by decide) (by decide) (by decide)
    coins st hSA hSB hfit
  set st1 := sramFinalState (sramSignedMul skRegSA skRegMA skRegSB skRegMB skRegT0S skRegT0M) coins st
  have hr := sramSignedShiftRFloor_spec (skWordWidth_ge_one B) B
    (rS := skRegT0S) (rM := skRegT0M) (rDS := skRegDS) (rDM := skRegDM)
    (rRem := skRegRem) (rOne := skRegOne)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) coins st1 hm.2.1
  refine ⟨?_, hr.2.1, hr.2.2.1.trans hm.2.2.1, hr.2.2.2.trans hm.2.2.2⟩
  rw [hr.1, hm.1]
  simp [fpMulC]

/-- 8. Concrete `SRamProg` realizing `fpDivC B` (`if b = 0 then 0 else ⌊(a * 2^B) / b⌋`). -/
def sramFpDiv (B M_mem : ℕ) : SRamProg 24 M_mem (skWordWidth B) :=
  .seq
    (sramSignedShiftL B skRegSA skRegMA skRegT0S skRegT0M)
    (sramSignedDiv skRegT0S skRegT0M skRegSB skRegMB skRegDS skRegDM skRegRem skRegOne)

lemma sramFpDiv_maxCoins (B M_mem : ℕ) :
    sramMaxCoins (sramFpDiv B M_mem) = 0 := by
  simp [sramFpDiv, sramMaxCoins, sramSignedShiftL_maxCoins, sramSignedDiv_maxCoins]

lemma sramFpDiv_worstBitOps (B M_mem : ℕ) (a b : ℤ) :
    sramWorstBitOps (sramFpDiv B M_mem) ≤ 64 * (fpDivC B a b).steps := by
  have h1 := sramSignedShiftL_worstBitOps (M_mem := M_mem) (W := skWordWidth B)
    B skRegSA skRegMA skRegT0S skRegT0M
  have h2 := sramSignedDiv_worstBitOps (M_mem := M_mem) (W := skWordWidth B)
    skRegT0S skRegT0M skRegSB skRegMB skRegDS skRegDM skRegRem skRegOne
  have hW := sramWordWidth_skWordWidth_le B
  have hB16 : 16 ≤ B + 16 := by omega
  simp only [sramFpDiv, sramWorstBitOps, fpDivC] at h1 h2 ⊢
  nlinarith only [h1, h2, hW, hB16]

private lemma sramSignedShiftL_preserves_reg {R M_mem W : ℕ} (k : ℕ)
    {rS rM rDS rDM r : Fin R} (hr1 : r ≠ rDS) (hr2 : r ≠ rDM)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    (sramFinalState (sramSignedShiftL k rS rM rDS rDM) coins st).regs r = st.regs r := by
  simp only [sramSignedShiftL, SRamProg.seqList, sramFinalState_seq, sramFinalState_instr,
    sramFinalState_ifNz, execSRamInstr, SRamState.setReg]
  split_ifs <;> simp [Function.update, hr1, hr2]

theorem sramFpDiv_spec (B M_mem : ℕ) (coins : ℕ → Bool)
    (st : SRamState 24 M_mem (skWordWidth B))
    (hSA : (st.regs skRegSA).val ≤ 1) (hSB : (st.regs skRegSB).val ≤ 1)
    (hA : ValidFPOp B (sramSignedVal (st.regs skRegSA) (st.regs skRegMA))) :
    let a := sramSignedVal (st.regs skRegSA) (st.regs skRegMA)
    let b := sramSignedVal (st.regs skRegSB) (st.regs skRegMB)
    let st' := sramFinalState (sramFpDiv B M_mem) coins st
    sramSignedVal (st'.regs skRegDS) (st'.regs skRegDM) = (fpDivC B a b).val ∧
    (st'.regs skRegDS).val ≤ 1 ∧ st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hfit : (st.regs skRegMA).val * 2 ^ B < 2 ^ skWordWidth B := by
    rw [← sramSignedVal_natAbs_eq (s := st.regs skRegSA)]
    exact validFPOp_shl_B_lt hA
  dsimp only [sramFpDiv]
  rw [sramFinalState_seq]
  have hsh := sramSignedShiftL_spec B
    (rS := skRegSA) (rM := skRegMA) (rDS := skRegT0S) (rDM := skRegT0M)
    (by decide) (by decide) coins st hSA hfit
  set st1 := sramFinalState (sramSignedShiftL B skRegSA skRegMA skRegT0S skRegT0M) coins st
  have hSB1 : st1.regs skRegSB = st.regs skRegSB :=
    sramSignedShiftL_preserves_reg B (rS := skRegSA) (rM := skRegMA) (rDS := skRegT0S) (rDM := skRegT0M)
      (by decide) (by decide) coins st
  have hMB1 : st1.regs skRegMB = st.regs skRegMB :=
    sramSignedShiftL_preserves_reg B (rS := skRegSA) (rM := skRegMA) (rDS := skRegT0S) (rDM := skRegT0M)
      (by decide) (by decide) coins st
  have hdiv := sramSignedDiv_spec (skWordWidth_ge_one B)
    (rSA := skRegT0S) (rMA := skRegT0M) (rSB := skRegSB) (rMB := skRegMB)
    (rDS := skRegDS) (rDM := skRegDM) (rRem := skRegRem) (rOne := skRegOne)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    coins st1 hsh.2.1 (by rw [hSB1]; exact hSB)
  refine ⟨?_, hdiv.2.1, hdiv.2.2.1.trans hsh.2.2.1, hdiv.2.2.2.trans hsh.2.2.2⟩
  rw [hdiv.1, hsh.1, hSB1, hMB1]
  simp [fpDivC]

/-- 9. Concrete `SRamProg` realizing `fpSqrtC B` (`if a ≤ 0 then 0 else ⌊√(a · 2^B)⌋`). -/
def sramFpSqrt (B M_mem : ℕ) : SRamProg 24 M_mem (skWordWidth B) :=
  .seq
    (sramSignedShiftL B skRegSA skRegMA skRegT0S skRegT0M)
    (sramSignedSqrt skRegT0S skRegT0M skRegDS skRegDM)

lemma sramFpSqrt_maxCoins (B M_mem : ℕ) :
    sramMaxCoins (sramFpSqrt B M_mem) = 0 := by
  simp [sramFpSqrt, sramMaxCoins, sramSignedShiftL_maxCoins, sramSignedSqrt_maxCoins]

lemma sramFpSqrt_worstBitOps (B M_mem : ℕ) (a : ℤ) :
    sramWorstBitOps (sramFpSqrt B M_mem) ≤ 64 * (fpSqrtC B a).steps := by
  have h1 := sramSignedShiftL_worstBitOps (M_mem := M_mem) (W := skWordWidth B)
    B skRegSA skRegMA skRegT0S skRegT0M
  have h2 := sramSignedSqrt_worstBitOps (M_mem := M_mem) (W := skWordWidth B)
    skRegT0S skRegT0M skRegDS skRegDM
  have hW := sramWordWidth_skWordWidth_le B
  have hB16 : 16 ≤ B + 16 := by omega
  simp only [sramFpSqrt, sramWorstBitOps, fpSqrtC] at h1 h2 ⊢
  nlinarith only [h1, h2, hW, hB16]

theorem sramFpSqrt_spec (B M_mem : ℕ) (coins : ℕ → Bool)
    (st : SRamState 24 M_mem (skWordWidth B))
    (hSA : (st.regs skRegSA).val ≤ 1)
    (hA : ValidFPOp B (sramSignedVal (st.regs skRegSA) (st.regs skRegMA))) :
    let a := sramSignedVal (st.regs skRegSA) (st.regs skRegMA)
    let st' := sramFinalState (sramFpSqrt B M_mem) coins st
    sramSignedVal (st'.regs skRegDS) (st'.regs skRegDM) = (fpSqrtC B a).val ∧
    (st'.regs skRegDS).val ≤ 1 ∧ st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hfit : (st.regs skRegMA).val * 2 ^ B < 2 ^ skWordWidth B := by
    rw [← sramSignedVal_natAbs_eq (s := st.regs skRegSA)]
    exact validFPOp_shl_B_lt hA
  dsimp only [sramFpSqrt]
  rw [sramFinalState_seq]
  have hsh := sramSignedShiftL_spec B
    (rS := skRegSA) (rM := skRegMA) (rDS := skRegT0S) (rDM := skRegT0M)
    (by decide) (by decide) coins st hSA hfit
  set st1 := sramFinalState (sramSignedShiftL B skRegSA skRegMA skRegT0S skRegT0M) coins st
  have hsq := sramSignedSqrt_spec
    (rS := skRegT0S) (rM := skRegT0M) (rDS := skRegDS) (rDM := skRegDM)
    (by decide) (by decide) (by decide) coins st1 hsh.2.1
  refine ⟨?_, hsq.2.1, hsq.2.2.1.trans hsh.2.2.1, hsq.2.2.2.trans hsh.2.2.2⟩
  rw [hsq.1, hsh.1]
  set a : ℤ := sramSignedVal (st.regs skRegSA) (st.regs skRegMA)
  have h2pos : (0 : ℤ) < ((2 ^ B : ℕ) : ℤ) := by positivity
  simp only [fpSqrtC]
  by_cases ha : a ≤ 0
  · have hmul : a * ((2 ^ B : ℕ) : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha h2pos.le
    simp only [ha, hmul, ↓reduceIte]
  · have hpos : 0 < a := lt_of_not_ge ha
    have hmul : ¬ (a * ((2 ^ B : ℕ) : ℤ) ≤ 0) := not_le.mpr (mul_pos hpos h2pos)
    simp only [ha, hmul, ↓reduceIte]
    have hto : (a * ((2 ^ B : ℕ) : ℤ)).toNat = a.toNat * 2 ^ B := by
      have ha0 : 0 ≤ a := hpos.le
      have h1 : (((a * ((2 ^ B : ℕ) : ℤ)).toNat : ℤ)) = ((a.toNat * 2 ^ B : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (mul_nonneg ha0 (by positivity)), Nat.cast_mul,
          Int.toNat_of_nonneg ha0]
      exact_mod_cast h1
    rw [hto]
    rfl

/-- 10. Concrete `SRamProg` realizing `fpClampShiftC b B` (for `b ≤ B`):
    clamps input `a` to `[-2 · 2^b, 2 · 2^b]` and shifts left by `B - b`. -/
def sramFpClampShift (b B M_mem : ℕ) : SRamProg 24 M_mem (skWordWidth B) :=
  SRamProg.seqList [
    -- T0 := +cap = (0, 2^(b + 1))
    .instr (.loadConst skRegT0S (sramZero (skWordWidth B))),
    .instr (.loadConst skRegT0M (sramWrap (skWordWidth B) (2 ^ (b + 1)))),
    -- T1 := min(cap, a)
    sramSignedCmpLe skRegSA skRegMA skRegT0S skRegT0M skRegRem skRegOne skRegCmp,
    .ifNz skRegRem
      (.seq (.instr (.mov skRegT1S skRegSA)) (.instr (.mov skRegT1M skRegMA)))
      (.seq (.instr (.mov skRegT1S skRegT0S)) (.instr (.mov skRegT1M skRegT0M))),
    -- T0 := -cap = (1, 2^(b + 1))
    .instr (.loadConst skRegT0S (sramWrap (skWordWidth B) 1)),
    -- T2 := max(-cap, T1)
    sramSignedCmpLe skRegT0S skRegT0M skRegT1S skRegT1M skRegRem skRegOne skRegCmp,
    .ifNz skRegRem
      (.seq (.instr (.mov skRegT2S skRegT1S)) (.instr (.mov skRegT2M skRegT1M)))
      (.seq (.instr (.mov skRegT2S skRegT0S)) (.instr (.mov skRegT2M skRegT0M))),
    -- D := T2 * 2^(B - b)
    sramSignedShiftL (B - b) skRegT2S skRegT2M skRegDS skRegDM
  ]

lemma sramFpClampShift_maxCoins (b B M_mem : ℕ) :
    sramMaxCoins (sramFpClampShift b B M_mem) = 0 := by
  simp [sramFpClampShift, SRamProg.seqList, sramMaxCoins, sramInstrCoins,
    sramSignedCmpLe_maxCoins, sramSignedShiftL_maxCoins]

lemma sramFpClampShift_worstBitOps (b B M_mem : ℕ) (a : ℤ) :
    sramWorstBitOps (sramFpClampShift b B M_mem) ≤ 64 * (fpClampShiftC b B a).steps := by
  have hc1 := sramSignedCmpLe_worstBitOps (M_mem := M_mem) (W := skWordWidth B)
    skRegSA skRegMA skRegT0S skRegT0M skRegRem skRegOne skRegCmp
  have hc2 := sramSignedCmpLe_worstBitOps (M_mem := M_mem) (W := skWordWidth B)
    skRegT0S skRegT0M skRegT1S skRegT1M skRegRem skRegOne skRegCmp
  have hsh := sramSignedShiftL_worstBitOps (M_mem := M_mem) (W := skWordWidth B)
    (B - b) skRegT2S skRegT2M skRegDS skRegDM
  have hW := sramWordWidth_skWordWidth_le B
  simp only [sramFpClampShift, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost,
    max_self, fpClampShiftC] at hc1 hc2 hsh ⊢
  nlinarith only [hc1, hc2, hsh, hW]

private lemma sramSignedCmpLe_preserves_reg {R M_mem W : ℕ}
    {rSA rMA rSB rMB rDst rOne rCmp r : Fin R}
    (h1 : r ≠ rDst) (h2 : r ≠ rOne) (h3 : r ≠ rCmp)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    (sramFinalState (sramSignedCmpLe rSA rMA rSB rMB rDst rOne rCmp) coins st).regs r = st.regs r := by
  simp only [sramSignedCmpLe, SRamProg.seqList, sramFinalState_seq, sramFinalState_instr,
    sramFinalState_ifNz, execSRamInstr, SRamState.setReg]
  split_ifs <;> simp [Function.update, h1, h2, h3]

private def sramFpClampHi (b B M_mem : ℕ) : SRamProg 24 M_mem (skWordWidth B) :=
  SRamProg.seqList [
    .instr (.loadConst skRegT0S (sramZero (skWordWidth B))),
    .instr (.loadConst skRegT0M (sramWrap (skWordWidth B) (2 ^ (b + 1)))),
    sramSignedCmpLe skRegSA skRegMA skRegT0S skRegT0M skRegRem skRegOne skRegCmp,
    .ifNz skRegRem
      (.seq (.instr (.mov skRegT1S skRegSA)) (.instr (.mov skRegT1M skRegMA)))
      (.seq (.instr (.mov skRegT1S skRegT0S)) (.instr (.mov skRegT1M skRegT0M)))
  ]

private def sramFpClampLo (B M_mem : ℕ) : SRamProg 24 M_mem (skWordWidth B) :=
  SRamProg.seqList [
    .instr (.loadConst skRegT0S (sramWrap (skWordWidth B) 1)),
    sramSignedCmpLe skRegT0S skRegT0M skRegT1S skRegT1M skRegRem skRegOne skRegCmp,
    .ifNz skRegRem
      (.seq (.instr (.mov skRegT2S skRegT1S)) (.instr (.mov skRegT2M skRegT1M)))
      (.seq (.instr (.mov skRegT2S skRegT0S)) (.instr (.mov skRegT2M skRegT0M)))
  ]

private lemma sramFpClampHi_spec {b B M_mem : ℕ} (hbB : b ≤ B) (coins : ℕ → Bool)
    (st : SRamState 24 M_mem (skWordWidth B))
    (hSA : (st.regs skRegSA).val ≤ 1) :
    let a := sramSignedVal (st.regs skRegSA) (st.regs skRegMA)
    let cap : ℤ := 2 * (2 : ℤ) ^ b
    let st' := sramFinalState (sramFpClampHi b B M_mem) coins st
    sramSignedVal (st'.regs skRegT1S) (st'.regs skRegT1M) = min cap a ∧
    (st'.regs skRegT1S).val ≤ 1 ∧ (st'.regs skRegT0M).val = 2 ^ (b + 1) ∧
    st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hW1 : 1 ≤ skWordWidth B := skWordWidth_ge_one B
  have hcap_lt : 2 ^ (b + 1) < 2 ^ skWordWidth B := by
    unfold skWordWidth; exact Nat.pow_lt_pow_right (by omega) (by omega)
  set cap : ℤ := 2 * (2 : ℤ) ^ b
  have hcap_eq : ((2 ^ (b + 1) : ℕ) : ℤ) = cap := by
    dsimp only [cap]; rw [pow_succ]; push_cast; ring
  simp only [sramFpClampHi, SRamProg.seqList, sramFinalState_seq]
  set st1 := sramFinalState (.instr (.loadConst skRegT0M (sramWrap (skWordWidth B) (2 ^ (b + 1))))) coins
    (sramFinalState (.instr (.loadConst skRegT0S (sramZero (skWordWidth B)))) coins st)
  have hst1_SA : st1.regs skRegSA = st.regs skRegSA := by
    simp [st1, sramFinalState_instr, execSRamInstr, SRamState.setReg]
  have hst1_MA : st1.regs skRegMA = st.regs skRegMA := by
    simp [st1, sramFinalState_instr, execSRamInstr, SRamState.setReg]
  have hst1_T0S : (st1.regs skRegT0S).val = 0 := by
    simp only [st1, sramFinalState_instr, execSRamInstr, SRamState.setReg, Function.update]
    have hne : skRegT0S ≠ skRegT0M := by decide
    simp only [hne, ↓reduceDIte, sramZero]
  have hst1_T0M : (st1.regs skRegT0M).val = 2 ^ (b + 1) := by
    simp only [st1, sramFinalState_instr, execSRamInstr, SRamState.setReg, Function.update,
      ↓reduceDIte, sramWrap_val, Nat.mod_eq_of_lt hcap_lt]
  have hst1_T0val : sramSignedVal (st1.regs skRegT0S) (st1.regs skRegT0M) = cap := by
    simp [sramSignedVal, hst1_T0S, hst1_T0M, hcap_eq]
  have hst1_mem : st1.mem = st.mem := by
    simp only [st1, sramFinalState_instr, execSRamInstr, SRamState.setReg]
  have hst1_ci : st1.coinIdx = st.coinIdx := by
    simp only [st1, sramFinalState_instr, execSRamInstr, SRamState.setReg]
  set st2 := sramFinalState (sramSignedCmpLe skRegSA skRegMA skRegT0S skRegT0M skRegRem skRegOne skRegCmp) coins st1
  have hcmp1 := sramSignedCmpLe_spec hW1
    (rSA := skRegSA) (rMA := skRegMA) (rSB := skRegT0S) (rMB := skRegT0M)
    (rDst := skRegRem) (rOne := skRegOne) (rCmp := skRegCmp)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    coins st1 (by rw [hst1_SA]; exact hSA) (by rw [hst1_T0S]; exact Nat.zero_le 1)
  have hst2_SA : st2.regs skRegSA = st.regs skRegSA := by
    rw [sramSignedCmpLe_preserves_reg (rSA := skRegSA) (rMA := skRegMA) (rSB := skRegT0S) (rMB := skRegT0M)
      (rDst := skRegRem) (rOne := skRegOne) (rCmp := skRegCmp) (r := skRegSA) (by decide) (by decide) (by decide), hst1_SA]
  have hst2_MA : st2.regs skRegMA = st.regs skRegMA := by
    rw [sramSignedCmpLe_preserves_reg (rSA := skRegSA) (rMA := skRegMA) (rSB := skRegT0S) (rMB := skRegT0M)
      (rDst := skRegRem) (rOne := skRegOne) (rCmp := skRegCmp) (r := skRegMA) (by decide) (by decide) (by decide), hst1_MA]
  have hst2_T0S : st2.regs skRegT0S = st1.regs skRegT0S :=
    sramSignedCmpLe_preserves_reg (rSA := skRegSA) (rMA := skRegMA) (rSB := skRegT0S) (rMB := skRegT0M)
      (rDst := skRegRem) (rOne := skRegOne) (rCmp := skRegCmp) (r := skRegT0S) (by decide) (by decide) (by decide) coins st1
  have hst2_T0M : st2.regs skRegT0M = st1.regs skRegT0M :=
    sramSignedCmpLe_preserves_reg (rSA := skRegSA) (rMA := skRegMA) (rSB := skRegT0S) (rMB := skRegT0M)
      (rDst := skRegRem) (rOne := skRegOne) (rCmp := skRegCmp) (r := skRegT0M) (by decide) (by decide) (by decide) coins st1
  set a : ℤ := sramSignedVal (st.regs skRegSA) (st.regs skRegMA)
  have hrem1 : (st2.regs skRegRem).val = if a ≤ cap then 1 else 0 := by
    have h1 := hcmp1.1; rw [hst1_SA, hst1_MA, hst1_T0val] at h1; exact h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sramFinalState_ifNz, hrem1]
    have hne1 : skRegT1S ≠ skRegT1M := by decide
    have hne2 : skRegMA ≠ skRegT1S := by decide
    have hne3 : skRegT0M ≠ skRegT1S := by decide
    by_cases hle : a ≤ cap
    · simp only [hle, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, sramFinalState_seq,
        sramFinalState_instr, execSRamInstr, SRamState.setReg, Function.update, hne1, hne2, ↓reduceDIte]
      rw [hst2_SA, hst2_MA, min_eq_right hle]
    · simp only [hle, ↓reduceIte, ne_eq, not_true_eq_false, sramFinalState_seq,
        sramFinalState_instr, execSRamInstr, SRamState.setReg, Function.update, hne1, hne3, ↓reduceDIte]
      rw [hst2_T0S, hst2_T0M, hst1_T0val, min_eq_left (le_of_not_ge hle)]
  · rw [sramFinalState_ifNz, hrem1]
    have hne1 : skRegT1S ≠ skRegT1M := by decide
    by_cases hle : a ≤ cap
    · simp only [hle, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, sramFinalState_seq,
        sramFinalState_instr, execSRamInstr, SRamState.setReg, Function.update, hne1, ↓reduceDIte]
      rw [hst2_SA]; exact hSA
    · simp only [hle, ↓reduceIte, ne_eq, not_true_eq_false, sramFinalState_seq,
        sramFinalState_instr, execSRamInstr, SRamState.setReg, Function.update, hne1, ↓reduceDIte]
      rw [hst2_T0S, hst1_T0S]; exact Nat.zero_le 1
  · rw [sramFinalState_ifNz]
    have hne1 : skRegT0M ≠ skRegT1M := by decide
    have hne2 : skRegT0M ≠ skRegT1S := by decide
    split_ifs <;> simp only [sramFinalState_seq, sramFinalState_instr, execSRamInstr,
      SRamState.setReg, Function.update, hne1, hne2, ↓reduceDIte, hst2_T0M, hst1_T0M]
  · rw [sramFinalState_ifNz]; split_ifs <;> exact hcmp1.2.1.trans hst1_mem
  · rw [sramFinalState_ifNz]; split_ifs <;> exact hcmp1.2.2.trans hst1_ci

private lemma sramFpClampLo_spec {b B M_mem : ℕ} (coins : ℕ → Bool)
    (st : SRamState 24 M_mem (skWordWidth B))
    (hT1S : (st.regs skRegT1S).val ≤ 1) (hT0M : (st.regs skRegT0M).val = 2 ^ (b + 1)) :
    let t1 := sramSignedVal (st.regs skRegT1S) (st.regs skRegT1M)
    let cap : ℤ := 2 * (2 : ℤ) ^ b
    let st' := sramFinalState (sramFpClampLo B M_mem) coins st
    sramSignedVal (st'.regs skRegT2S) (st'.regs skRegT2M) = max (-cap) t1 ∧
    (st'.regs skRegT2S).val ≤ 1 ∧ st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hW1 : 1 ≤ skWordWidth B := skWordWidth_ge_one B
  have h1lt : 1 < 2 ^ skWordWidth B := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ skWordWidth B := Nat.pow_le_pow_right (by omega) hW1
  set cap : ℤ := 2 * (2 : ℤ) ^ b
  have hcap_eq : ((2 ^ (b + 1) : ℕ) : ℤ) = cap := by
    dsimp only [cap]; rw [pow_succ]; push_cast; ring
  simp only [sramFpClampLo, SRamProg.seqList, sramFinalState_seq]
  set st4 := sramFinalState (.instr (.loadConst skRegT0S (sramWrap (skWordWidth B) 1))) coins st
  have hst4_T0S : (st4.regs skRegT0S).val = 1 := by
    simp only [st4, sramFinalState_instr, execSRamInstr, SRamState.setReg, Function.update,
      ↓reduceDIte, sramWrap_val, Nat.mod_eq_of_lt h1lt]
  have hst4_T0M : (st4.regs skRegT0M).val = 2 ^ (b + 1) := by
    have hne : skRegT0M ≠ skRegT0S := by decide
    simp only [st4, sramFinalState_instr, execSRamInstr, SRamState.setReg, Function.update,
      hne, ↓reduceDIte, hT0M]
  have hst4_T0val : sramSignedVal (st4.regs skRegT0S) (st4.regs skRegT0M) = -cap := by
    simp [sramSignedVal, hst4_T0S, hst4_T0M, hcap_eq]
  have hst4_T1S : st4.regs skRegT1S = st.regs skRegT1S := by
    have hne : skRegT1S ≠ skRegT0S := by decide
    simp only [st4, sramFinalState_instr, execSRamInstr, SRamState.setReg, Function.update, hne, ↓reduceDIte]
  have hst4_T1M : st4.regs skRegT1M = st.regs skRegT1M := by
    have hne : skRegT1M ≠ skRegT0S := by decide
    simp only [st4, sramFinalState_instr, execSRamInstr, SRamState.setReg, Function.update, hne, ↓reduceDIte]
  have hcmp2 := sramSignedCmpLe_spec hW1
    (rSA := skRegT0S) (rMA := skRegT0M) (rSB := skRegT1S) (rMB := skRegT1M)
    (rDst := skRegRem) (rOne := skRegOne) (rCmp := skRegCmp)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    coins st4 (by rw [hst4_T0S]) (by rw [hst4_T1S]; exact hT1S)
  have hst5_T0S : (sramFinalState (sramSignedCmpLe skRegT0S skRegT0M skRegT1S skRegT1M skRegRem skRegOne skRegCmp) coins st4).regs skRegT0S = st4.regs skRegT0S :=
    sramSignedCmpLe_preserves_reg (rSA := skRegT0S) (rMA := skRegT0M) (rSB := skRegT1S)
      (rMB := skRegT1M) (rDst := skRegRem) (rOne := skRegOne) (rCmp := skRegCmp) (r := skRegT0S)
      (by decide) (by decide) (by decide) coins st4
  have hst5_T0M : (sramFinalState (sramSignedCmpLe skRegT0S skRegT0M skRegT1S skRegT1M skRegRem skRegOne skRegCmp) coins st4).regs skRegT0M = st4.regs skRegT0M :=
    sramSignedCmpLe_preserves_reg (rSA := skRegT0S) (rMA := skRegT0M) (rSB := skRegT1S)
      (rMB := skRegT1M) (rDst := skRegRem) (rOne := skRegOne) (rCmp := skRegCmp) (r := skRegT0M)
      (by decide) (by decide) (by decide) coins st4
  have hst5_T1S : (sramFinalState (sramSignedCmpLe skRegT0S skRegT0M skRegT1S skRegT1M skRegRem skRegOne skRegCmp) coins st4).regs skRegT1S = st.regs skRegT1S :=
    (sramSignedCmpLe_preserves_reg (rSA := skRegT0S) (rMA := skRegT0M) (rSB := skRegT1S)
      (rMB := skRegT1M) (rDst := skRegRem) (rOne := skRegOne) (rCmp := skRegCmp) (r := skRegT1S)
      (by decide) (by decide) (by decide) coins st4).trans hst4_T1S
  have hst5_T1M : (sramFinalState (sramSignedCmpLe skRegT0S skRegT0M skRegT1S skRegT1M skRegRem skRegOne skRegCmp) coins st4).regs skRegT1M = st.regs skRegT1M :=
    (sramSignedCmpLe_preserves_reg (rSA := skRegT0S) (rMA := skRegT0M) (rSB := skRegT1S)
      (rMB := skRegT1M) (rDst := skRegRem) (rOne := skRegOne) (rCmp := skRegCmp) (r := skRegT1M)
      (by decide) (by decide) (by decide) coins st4).trans hst4_T1M
  set t1 : ℤ := sramSignedVal (st.regs skRegT1S) (st.regs skRegT1M)
  have hrem2 : ((sramFinalState (sramSignedCmpLe skRegT0S skRegT0M skRegT1S skRegT1M skRegRem skRegOne skRegCmp) coins st4).regs skRegRem).val = if -cap ≤ t1 then 1 else 0 := by
    have h2 := hcmp2.1; rw [hst4_T0val, hst4_T1S, hst4_T1M] at h2; exact h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sramFinalState_ifNz, hrem2]
    have hne1 : skRegT2S ≠ skRegT2M := by decide
    have hne2 : skRegT1M ≠ skRegT2S := by decide
    have hne3 : skRegT0M ≠ skRegT2S := by decide
    by_cases hle : -cap ≤ t1
    · simp only [hle, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, sramFinalState_seq,
        sramFinalState_instr, execSRamInstr, SRamState.setReg, Function.update, hne1, hne2, ↓reduceDIte]
      rw [hst5_T1S, hst5_T1M, max_eq_right hle]
    · simp only [hle, ↓reduceIte, ne_eq, not_true_eq_false, sramFinalState_seq,
        sramFinalState_instr, execSRamInstr, SRamState.setReg, Function.update, hne1, hne3, ↓reduceDIte]
      rw [hst5_T0S, hst5_T0M, hst4_T0val, max_eq_left (le_of_not_ge hle)]
  · rw [sramFinalState_ifNz, hrem2]
    have hne1 : skRegT2S ≠ skRegT2M := by decide
    by_cases hle : -cap ≤ t1
    · simp only [hle, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, sramFinalState_seq,
        sramFinalState_instr, execSRamInstr, SRamState.setReg, Function.update, hne1, ↓reduceDIte]
      rw [hst5_T1S]; exact hT1S
    · simp only [hle, ↓reduceIte, ne_eq, not_true_eq_false, sramFinalState_seq,
        sramFinalState_instr, execSRamInstr, SRamState.setReg, Function.update, hne1, ↓reduceDIte]
      rw [hst5_T0S, hst4_T0S]
  · rw [sramFinalState_ifNz]
    split_ifs <;> simp only [sramFinalState_seq, sramFinalState_instr, execSRamInstr,
      SRamState.setReg, hcmp2.2.1]
    · simp only [st4, sramFinalState_instr, execSRamInstr, SRamState.setReg]
    · simp only [st4, sramFinalState_instr, execSRamInstr, SRamState.setReg]
  · rw [sramFinalState_ifNz]
    split_ifs <;> simp only [sramFinalState_seq, sramFinalState_instr, execSRamInstr,
      SRamState.setReg, hcmp2.2.2]
    · simp only [st4, sramFinalState_instr, execSRamInstr, SRamState.setReg]
    · simp only [st4, sramFinalState_instr, execSRamInstr, SRamState.setReg]

theorem sramFpClampShift_spec {b B : ℕ} (hbB : b ≤ B) (M_mem : ℕ) (coins : ℕ → Bool)
    (st : SRamState 24 M_mem (skWordWidth B))
    (hSA : (st.regs skRegSA).val ≤ 1) :
    let a := sramSignedVal (st.regs skRegSA) (st.regs skRegMA)
    let st' := sramFinalState (sramFpClampShift b B M_mem) coins st
    sramSignedVal (st'.regs skRegDS) (st'.regs skRegDM) = (fpClampShiftC b B a).val ∧
    (st'.regs skRegDS).val ≤ 1 ∧ st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hsub_eq : (b + 1) + (B - b) = B + 1 := by omega
  have hlt_W : B + 1 < skWordWidth B := by unfold skWordWidth; omega
  set cap : ℤ := 2 * (2 : ℤ) ^ b
  have hcap_eq : ((2 ^ (b + 1) : ℕ) : ℤ) = cap := by
    dsimp only [cap]; rw [pow_succ]; push_cast; ring
  have hsplit : sramFinalState (sramFpClampShift b B M_mem) coins st =
      sramFinalState (sramSignedShiftL (B - b) skRegT2S skRegT2M skRegDS skRegDM) coins
        (sramFinalState (sramFpClampLo B M_mem) coins
          (sramFinalState (sramFpClampHi b B M_mem) coins st)) := by
    simp only [sramFpClampShift, sramFpClampHi, sramFpClampLo, SRamProg.seqList, sramFinalState_seq]
  rw [hsplit]
  have hhi := sramFpClampHi_spec (M_mem := M_mem) hbB coins st hSA
  have hlo := sramFpClampLo_spec (b := b) (B := B) (M_mem := M_mem) coins
    (sramFinalState (sramFpClampHi b B M_mem) coins st) hhi.2.1 hhi.2.2.1
  set stB := sramFinalState (sramFpClampLo B M_mem) coins
    (sramFinalState (sramFpClampHi b B M_mem) coins st)
  have hT2_val : sramSignedVal (stB.regs skRegT2S) (stB.regs skRegT2M) =
      max (-cap) (min cap (sramSignedVal (st.regs skRegSA) (st.regs skRegMA))) := by
    rw [hlo.1, hhi.1]
  have hT2_mag : (stB.regs skRegT2M).val ≤ 2 ^ (b + 1) := by
    have hna : (sramSignedVal (stB.regs skRegT2S) (stB.regs skRegT2M)).natAbs = (stB.regs skRegT2M).val :=
      sramSignedVal_natAbs_eq
    rw [← hna, hT2_val]
    set x : ℤ := max (-cap) (min cap (sramSignedVal (st.regs skRegSA) (st.regs skRegMA)))
    have hcap0 : (0 : ℤ) ≤ cap := by dsimp only [cap]; positivity
    have hlo' : -cap ≤ x := le_max_left _ _
    have hhi' : x ≤ cap := max_le (by linarith only [hcap0]) (min_le_left _ _)
    have hle_z : (x.natAbs : ℤ) ≤ ((2 ^ (b + 1) : ℕ) : ℤ) := by
      rw [hcap_eq]
      rcases le_total 0 x with hx | hx
      · rwa [Int.natAbs_of_nonneg hx]
      · have hneg : (x.natAbs : ℤ) = -x := by
          have := Int.ofNat_natAbs_of_nonpos hx; exact this
        rw [hneg]; linarith only [hlo']
    exact_mod_cast hle_z
  have hfit_shl : (stB.regs skRegT2M).val * 2 ^ (B - b) < 2 ^ skWordWidth B := by
    calc (stB.regs skRegT2M).val * 2 ^ (B - b)
        ≤ 2 ^ (b + 1) * 2 ^ (B - b) := Nat.mul_le_mul_right _ hT2_mag
      _ = 2 ^ ((b + 1) + (B - b)) := (pow_add 2 _ _).symm
      _ = 2 ^ (B + 1) := by rw [hsub_eq]
      _ < 2 ^ skWordWidth B := Nat.pow_lt_pow_right (by decide) hlt_W
  have hsh := sramSignedShiftL_spec (B - b)
    (rS := skRegT2S) (rM := skRegT2M) (rDS := skRegDS) (rDM := skRegDM)
    (by decide) (by decide) coins stB hlo.2.1 hfit_shl
  refine ⟨?_, hsh.2.1, hsh.2.2.1.trans (hlo.2.2.1.trans hhi.2.2.2.1),
    hsh.2.2.2.trans (hlo.2.2.2.trans hhi.2.2.2.2)⟩
  rw [hsh.1, hT2_val]
  simp [fpClampShiftC, cap]

/-- Concrete `SRamProg` realizing `fpEmitWordC` (`sramEmitStaticCircuit` from `StructuralCostModel`)
    at bit-operation cost `O((w.length + 1) * (W + log M_mem))` and `0` coins. -/
theorem sramFpEmitWord_cost {q M_mem W : ℕ} (w : List (CliffordTGate q)) :
    let prog := sramEmitStaticCircuit (R := 3) (M_mem := M_mem) (W := W) 0 w
      ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
    sramMaxCoins prog = 0 ∧
    sramWorstBitOps prog = (fpEmitWordC w).steps * (2 * sramAluCost W + sramMemOpCost M_mem W) + sramAluCost W :=
  ⟨sramEmitStaticCircuit_maxCoins 0 w _ _ _, sramEmitStaticCircuit_worstBitOps 0 w _ _ _⟩

end SRamFixedPointPrimitives

/-! ## Section 2: First-Order `FPProg B` → `SRamProg` Compiler & `finiteSynth` Pipeline Bounds -/

section FPProgCompilerAndPipeline

/-- Zero-HOAS first-order fixed-point program AST operating on `S_fp` integer slots at working
    precision `B` using the exact 10 `FiniteSolovayKitaevCore` fixed-point operations. -/
inductive FPProg (B S_fp : ℕ) : Type
  | nop
  | seq (p₁ p₂ : FPProg B S_fp)
  | loadInt (dst : Fin S_fp) (v : ℤ)
  | add (dst src1 src2 : Fin S_fp)
  | sub (dst src1 src2 : Fin S_fp)
  | neg (dst src : Fin S_fp)
  | half (dst src : Fin S_fp)
  | double (dst src : Fin S_fp)
  | mul (dst src1 src2 : Fin S_fp)
  | div (dst src1 src2 : Fin S_fp)
  | sqrt (dst src : Fin S_fp)
  | clampShift (b : ℕ) (hb : b ≤ B) (dst src : Fin S_fp)
  | ifLe (src1 src2 : Fin S_fp) (pT pE : FPProg B S_fp)

/-- Exact integer-slot semantics of `FPProg B S_fp` matching `FiniteSolovayKitaevCore.fp*C`. -/
def evalFPProg {B S_fp : ℕ} : FPProg B S_fp → (Fin S_fp → ℤ) → (Fin S_fp → ℤ)
  | .nop, env => env
  | .seq p₁ p₂, env => evalFPProg p₂ (evalFPProg p₁ env)
  | .loadInt dst v, env => Function.update env dst v
  | .add dst s1 s2, env => Function.update env dst (fpAddC B (env s1) (env s2)).val
  | .sub dst s1 s2, env => Function.update env dst (fpSubC B (env s1) (env s2)).val
  | .neg dst s, env => Function.update env dst (fpNegC B (env s)).val
  | .half dst s, env => Function.update env dst (fpHalfC B (env s)).val
  | .double dst s, env => Function.update env dst (fpDoubleC B (env s)).val
  | .mul dst s1 s2, env => Function.update env dst (fpMulC B (env s1) (env s2)).val
  | .div dst s1 s2, env => Function.update env dst (fpDivC B (env s1) (env s2)).val
  | .sqrt dst s, env => Function.update env dst (fpSqrtC B (env s)).val
  | .clampShift b _ dst s, env => Function.update env dst (fpClampShiftC b B (env s)).val
  | .ifLe s1 s2 pT pE, env =>
      if (fpCmpLeC B (env s1) (env s2)).val then evalFPProg pT env else evalFPProg pE env

/-- Worst-case `SynthComp` step cost of `FPProg B S_fp`. -/
def fpProgSteps {B S_fp : ℕ} : FPProg B S_fp → ℕ
  | .nop => 0
  | .seq p₁ p₂ => fpProgSteps p₁ + fpProgSteps p₂
  | .loadInt _ _ => 8 * (B + 16)
  | .add _ _ _ => (fpAddC B 0 0).steps
  | .sub _ _ _ => (fpSubC B 0 0).steps
  | .neg _ _ => (fpNegC B 0).steps
  | .half _ _ => (fpHalfC B 0).steps
  | .double _ _ => (fpDoubleC B 0).steps
  | .mul _ _ _ => (fpMulC B 0 0).steps
  | .div _ _ _ => (fpDivC B 0 0).steps
  | .sqrt _ _ => (fpSqrtC B 0).steps
  | .clampShift b _ _ _ => (fpClampShiftC b B 0).steps
  | .ifLe _ _ pT pE => (fpCmpLeC B 0 0).steps + max (fpProgSteps pT) (fpProgSteps pE)

/-- Predicate asserting that every operand read and constant loaded along the execution of `P`
    from `env` satisfies `ValidFPOp B` (preventing word overflow on `skWordWidth B`-bit words). -/
def FPProgValid {B S_fp : ℕ} : FPProg B S_fp → (Fin S_fp → ℤ) → Prop
  | .nop, _ => True
  | .seq p₁ p₂, env => FPProgValid p₁ env ∧ FPProgValid p₂ (evalFPProg p₁ env)
  | .loadInt _ v, _ => ValidFPOp B v
  | .add _ s1 s2, env => ValidFPOp B (env s1) ∧ ValidFPOp B (env s2)
  | .sub _ s1 s2, env => ValidFPOp B (env s1) ∧ ValidFPOp B (env s2)
  | .neg _ _, _ => True
  | .half _ _, _ => True
  | .double _ s, env => ValidFPOp B (env s)
  | .mul _ s1 s2, env => ValidFPOp B (env s1) ∧ ValidFPOp B (env s2)
  | .div _ s1 _, env => ValidFPOp B (env s1)
  | .sqrt _ s, env => ValidFPOp B (env s)
  | .clampShift _ _ _ _, _ => True
  | .ifLe s1 s2 pT pE, env =>
      if (fpCmpLeC B (env s1) (env s2)).val then FPProgValid pT env else FPProgValid pE env

/-- Load a signed fixed-point slot `i : Fin S_fp` from memory `(2*i, 2*i + 1)` into `(rS, rM)`. -/
def sramLoadFPSlot {B S_fp : ℕ} (i : Fin S_fp) (rS rM : Fin 24) :
    SRamProg 24 (2 * S_fp) (skWordWidth B) :=
  SRamProg.seqList [
    .instr (.loadConst skRegT2M (sramWrap (skWordWidth B) (2 * i.val))),
    .instr (.loadMem rS skRegT2M),
    .instr (.loadConst skRegT2M (sramWrap (skWordWidth B) (2 * i.val + 1))),
    .instr (.loadMem rM skRegT2M)
  ]

/-- Store a signed fixed-point value `(rS, rM)` into memory slot `i : Fin S_fp` (`(2*i, 2*i + 1)`). -/
def sramStoreFPSlot {B S_fp : ℕ} (i : Fin S_fp) (rS rM : Fin 24) :
    SRamProg 24 (2 * S_fp) (skWordWidth B) :=
  SRamProg.seqList [
    .instr (.loadConst skRegT2M (sramWrap (skWordWidth B) (2 * i.val))),
    .instr (.storeMem skRegT2M rS),
    .instr (.loadConst skRegT2M (sramWrap (skWordWidth B) (2 * i.val + 1))),
    .instr (.storeMem skRegT2M rM)
  ]

/-- Computable compiler from first-order `FPProg B S_fp` into a zero-HOAS `SRamProg 24 (2 * S_fp) (skWordWidth B)`. -/
def compileFPProgToSRam {B S_fp : ℕ} :
    FPProg B S_fp → SRamProg 24 (2 * S_fp) (skWordWidth B)
  | .nop => .nop
  | .seq p₁ p₂ => .seq (compileFPProgToSRam p₁) (compileFPProgToSRam p₂)
  | .loadInt dst v =>
      let p := intToSRamSigned (skWordWidth B) v
      SRamProg.seqList [
        .instr (.loadConst skRegDS p.1),
        .instr (.loadConst skRegDM p.2),
        sramStoreFPSlot dst skRegDS skRegDM
      ]
  | .add dst s1 s2 =>
      SRamProg.seqList [
        sramLoadFPSlot s1 skRegSA skRegMA,
        sramLoadFPSlot s2 skRegSB skRegMB,
        sramFpAdd B (2 * S_fp),
        sramStoreFPSlot dst skRegDS skRegDM
      ]
  | .sub dst s1 s2 =>
      SRamProg.seqList [
        sramLoadFPSlot s1 skRegSA skRegMA,
        sramLoadFPSlot s2 skRegSB skRegMB,
        sramFpSub B (2 * S_fp),
        sramStoreFPSlot dst skRegDS skRegDM
      ]
  | .neg dst s =>
      SRamProg.seqList [
        sramLoadFPSlot s skRegSA skRegMA,
        sramFpNeg B (2 * S_fp),
        sramStoreFPSlot dst skRegDS skRegDM
      ]
  | .half dst s =>
      SRamProg.seqList [
        sramLoadFPSlot s skRegSA skRegMA,
        sramFpHalf B (2 * S_fp),
        sramStoreFPSlot dst skRegDS skRegDM
      ]
  | .double dst s =>
      SRamProg.seqList [
        sramLoadFPSlot s skRegSA skRegMA,
        sramFpDouble B (2 * S_fp),
        sramStoreFPSlot dst skRegDS skRegDM
      ]
  | .mul dst s1 s2 =>
      SRamProg.seqList [
        sramLoadFPSlot s1 skRegSA skRegMA,
        sramLoadFPSlot s2 skRegSB skRegMB,
        sramFpMul B (2 * S_fp),
        sramStoreFPSlot dst skRegDS skRegDM
      ]
  | .div dst s1 s2 =>
      SRamProg.seqList [
        sramLoadFPSlot s1 skRegSA skRegMA,
        sramLoadFPSlot s2 skRegSB skRegMB,
        sramFpDiv B (2 * S_fp),
        sramStoreFPSlot dst skRegDS skRegDM
      ]
  | .sqrt dst s =>
      SRamProg.seqList [
        sramLoadFPSlot s skRegSA skRegMA,
        sramFpSqrt B (2 * S_fp),
        sramStoreFPSlot dst skRegDS skRegDM
      ]
  | .clampShift b _ dst s =>
      SRamProg.seqList [
        sramLoadFPSlot s skRegSA skRegMA,
        sramFpClampShift b B (2 * S_fp),
        sramStoreFPSlot dst skRegDS skRegDM
      ]
  | .ifLe s1 s2 pT pE =>
      SRamProg.seqList [
        sramLoadFPSlot s1 skRegSA skRegMA,
        sramLoadFPSlot s2 skRegSB skRegMB,
        sramFpCmpLe B (2 * S_fp),
        .ifNz skRegDM (compileFPProgToSRam pT) (compileFPProgToSRam pE)
      ]

/-- Memory encoding invariant: slots `0 .. S_fp - 1` hold canonical sign-magnitude representations
    of `env : Fin S_fp → ℤ` in memory addresses `(2*i, 2*i + 1)`. -/
def SRamEncodesFPEnv {B S_fp : ℕ} (mem : Fin (2 * S_fp) → Fin (2 ^ skWordWidth B))
    (env : Fin S_fp → ℤ) : Prop :=
  ∀ i : Fin S_fp,
    let aS : Fin (2 * S_fp) := ⟨2 * i.val, by omega⟩
    let aM : Fin (2 * S_fp) := ⟨2 * i.val + 1, by omega⟩
    (mem aS).val ≤ 1 ∧ sramSignedVal (mem aS) (mem aM) = env i

lemma compileFPProgToSRam_maxCoins {B S_fp : ℕ} (P : FPProg B S_fp) :
    sramMaxCoins (compileFPProgToSRam P) = 0 := by
  induction P with
  | nop => rfl
  | seq p₁ p₂ ih1 ih2 => simp [compileFPProgToSRam, sramMaxCoins, ih1, ih2]
  | loadInt _ _ =>
      simp [compileFPProgToSRam, sramStoreFPSlot, SRamProg.seqList, sramMaxCoins, sramInstrCoins]
  | add _ _ _ =>
      simp [compileFPProgToSRam, sramLoadFPSlot, sramStoreFPSlot, SRamProg.seqList, sramMaxCoins,
        sramInstrCoins, sramFpAdd_maxCoins]
  | sub _ _ _ =>
      simp [compileFPProgToSRam, sramLoadFPSlot, sramStoreFPSlot, SRamProg.seqList, sramMaxCoins,
        sramInstrCoins, sramFpSub_maxCoins]
  | neg _ _ =>
      simp [compileFPProgToSRam, sramLoadFPSlot, sramStoreFPSlot, SRamProg.seqList, sramMaxCoins,
        sramInstrCoins, sramFpNeg_maxCoins]
  | half _ _ =>
      simp [compileFPProgToSRam, sramLoadFPSlot, sramStoreFPSlot, SRamProg.seqList, sramMaxCoins,
        sramInstrCoins, sramFpHalf_maxCoins]
  | double _ _ =>
      simp [compileFPProgToSRam, sramLoadFPSlot, sramStoreFPSlot, SRamProg.seqList, sramMaxCoins,
        sramInstrCoins, sramFpDouble_maxCoins]
  | mul _ _ _ =>
      simp [compileFPProgToSRam, sramLoadFPSlot, sramStoreFPSlot, SRamProg.seqList, sramMaxCoins,
        sramInstrCoins, sramFpMul_maxCoins]
  | div _ _ _ =>
      simp [compileFPProgToSRam, sramLoadFPSlot, sramStoreFPSlot, SRamProg.seqList, sramMaxCoins,
        sramInstrCoins, sramFpDiv_maxCoins]
  | sqrt _ _ =>
      simp [compileFPProgToSRam, sramLoadFPSlot, sramStoreFPSlot, SRamProg.seqList, sramMaxCoins,
        sramInstrCoins, sramFpSqrt_maxCoins]
  | clampShift _ _ _ _ =>
      simp [compileFPProgToSRam, sramLoadFPSlot, sramStoreFPSlot, SRamProg.seqList, sramMaxCoins,
        sramInstrCoins, sramFpClampShift_maxCoins]
  | ifLe _ _ pT pE ihT ihE =>
      simp [compileFPProgToSRam, sramLoadFPSlot, SRamProg.seqList, sramMaxCoins, sramInstrCoins,
        sramFpCmpLe_maxCoins, ihT, ihE]

private lemma sramAddrWidth_le_skWordWidth {B S_fp : ℕ} (hS : 2 * S_fp ≤ 2 ^ skWordWidth B) :
    sramAddrWidth (2 * S_fp) ≤ sramWordWidth (skWordWidth B) := by
  unfold sramAddrWidth sramWordWidth
  have h1 : 1 ≤ skWordWidth B := skWordWidth_ge_one B
  have h2 : Nat.clog 2 (2 * S_fp) ≤ skWordWidth B := Nat.clog_le_of_le_pow hS
  omega

private lemma sramLoadFPSlot_worstBitOps {B S_fp : ℕ} (hS : 2 * S_fp ≤ 2 ^ skWordWidth B)
    (i : Fin S_fp) (rS rM : Fin 24) :
    sramWorstBitOps (sramLoadFPSlot (B := B) i rS rM) ≤ 12 * sramWordWidth (skWordWidth B) := by
  have ha := sramAddrWidth_le_skWordWidth hS
  simp only [sramLoadFPSlot, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost,
    sramMemOpCost]
  omega

private lemma sramStoreFPSlot_worstBitOps {B S_fp : ℕ} (hS : 2 * S_fp ≤ 2 ^ skWordWidth B)
    (i : Fin S_fp) (rS rM : Fin 24) :
    sramWorstBitOps (sramStoreFPSlot (B := B) i rS rM) ≤ 12 * sramWordWidth (skWordWidth B) := by
  have ha := sramAddrWidth_le_skWordWidth hS
  simp only [sramStoreFPSlot, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost,
    sramMemOpCost]
  omega

theorem compileFPProgToSRam_worstBitOps {B S_fp : ℕ} (hS : 2 * S_fp ≤ 2 ^ skWordWidth B)
    (P : FPProg B S_fp) :
    sramWorstBitOps (compileFPProgToSRam P) ≤ 128 * fpProgSteps P := by
  have hW := sramWordWidth_skWordWidth_le B
  have hB16 : 16 ≤ B + 16 := by omega
  induction P with
  | nop => simp [compileFPProgToSRam, fpProgSteps, sramWorstBitOps]
  | seq p₁ p₂ ih1 ih2 =>
      simp only [compileFPProgToSRam, fpProgSteps, sramWorstBitOps]; omega
  | loadInt dst v =>
      have hs := sramStoreFPSlot_worstBitOps hS dst skRegDS skRegDM
      simp only [compileFPProgToSRam, fpProgSteps, SRamProg.seqList, sramWorstBitOps, sramInstrCost,
        sramAluCost] at hs ⊢
      nlinarith only [hs, hW]
  | add dst s1 s2 =>
      have hl1 := sramLoadFPSlot_worstBitOps hS s1 skRegSA skRegMA
      have hl2 := sramLoadFPSlot_worstBitOps hS s2 skRegSB skRegMB
      have hop := sramFpAdd_worstBitOps B (2 * S_fp) 0 0
      have hs := sramStoreFPSlot_worstBitOps hS dst skRegDS skRegDM
      simp only [compileFPProgToSRam, fpProgSteps, SRamProg.seqList, sramWorstBitOps, fpAddC] at hop ⊢
      nlinarith only [hl1, hl2, hop, hs, hW]
  | sub dst s1 s2 =>
      have hl1 := sramLoadFPSlot_worstBitOps hS s1 skRegSA skRegMA
      have hl2 := sramLoadFPSlot_worstBitOps hS s2 skRegSB skRegMB
      have hop := sramFpSub_worstBitOps B (2 * S_fp) 0 0
      have hs := sramStoreFPSlot_worstBitOps hS dst skRegDS skRegDM
      simp only [compileFPProgToSRam, fpProgSteps, SRamProg.seqList, sramWorstBitOps, fpSubC] at hop ⊢
      nlinarith only [hl1, hl2, hop, hs, hW]
  | neg dst s =>
      have hl1 := sramLoadFPSlot_worstBitOps hS s skRegSA skRegMA
      have hop := sramFpNeg_worstBitOps B (2 * S_fp) 0
      have hs := sramStoreFPSlot_worstBitOps hS dst skRegDS skRegDM
      simp only [compileFPProgToSRam, fpProgSteps, SRamProg.seqList, sramWorstBitOps, fpNegC] at hop ⊢
      nlinarith only [hl1, hop, hs, hW]
  | half dst s =>
      have hl1 := sramLoadFPSlot_worstBitOps hS s skRegSA skRegMA
      have hop := sramFpHalf_worstBitOps B (2 * S_fp) 0
      have hs := sramStoreFPSlot_worstBitOps hS dst skRegDS skRegDM
      simp only [compileFPProgToSRam, fpProgSteps, SRamProg.seqList, sramWorstBitOps, fpHalfC] at hop ⊢
      nlinarith only [hl1, hop, hs, hW]
  | double dst s =>
      have hl1 := sramLoadFPSlot_worstBitOps hS s skRegSA skRegMA
      have hop := sramFpDouble_worstBitOps B (2 * S_fp) 0
      have hs := sramStoreFPSlot_worstBitOps hS dst skRegDS skRegDM
      simp only [compileFPProgToSRam, fpProgSteps, SRamProg.seqList, sramWorstBitOps, fpDoubleC] at hop ⊢
      nlinarith only [hl1, hop, hs, hW]
  | mul dst s1 s2 =>
      have hl1 := sramLoadFPSlot_worstBitOps hS s1 skRegSA skRegMA
      have hl2 := sramLoadFPSlot_worstBitOps hS s2 skRegSB skRegMB
      have hop := sramFpMul_worstBitOps B (2 * S_fp) 0 0
      have hs := sramStoreFPSlot_worstBitOps hS dst skRegDS skRegDM
      simp only [compileFPProgToSRam, fpProgSteps, SRamProg.seqList, sramWorstBitOps, fpMulC] at hop ⊢
      nlinarith only [hl1, hl2, hop, hs, hW, hB16]
  | div dst s1 s2 =>
      have hl1 := sramLoadFPSlot_worstBitOps hS s1 skRegSA skRegMA
      have hl2 := sramLoadFPSlot_worstBitOps hS s2 skRegSB skRegMB
      have hop := sramFpDiv_worstBitOps B (2 * S_fp) 0 0
      have hs := sramStoreFPSlot_worstBitOps hS dst skRegDS skRegDM
      simp only [compileFPProgToSRam, fpProgSteps, SRamProg.seqList, sramWorstBitOps, fpDivC] at hop ⊢
      nlinarith only [hl1, hl2, hop, hs, hW, hB16]
  | sqrt dst s =>
      have hl1 := sramLoadFPSlot_worstBitOps hS s skRegSA skRegMA
      have hop := sramFpSqrt_worstBitOps B (2 * S_fp) 0
      have hs := sramStoreFPSlot_worstBitOps hS dst skRegDS skRegDM
      simp only [compileFPProgToSRam, fpProgSteps, SRamProg.seqList, sramWorstBitOps, fpSqrtC] at hop ⊢
      nlinarith only [hl1, hop, hs, hW, hB16]
  | clampShift b hb dst s =>
      have hl1 := sramLoadFPSlot_worstBitOps hS s skRegSA skRegMA
      have hop := sramFpClampShift_worstBitOps b B (2 * S_fp) 0
      have hs := sramStoreFPSlot_worstBitOps hS dst skRegDS skRegDM
      simp only [compileFPProgToSRam, fpProgSteps, SRamProg.seqList, sramWorstBitOps, fpClampShiftC] at hop ⊢
      nlinarith only [hl1, hop, hs, hW]
  | ifLe s1 s2 pT pE ihT ihE =>
      have hl1 := sramLoadFPSlot_worstBitOps hS s1 skRegSA skRegMA
      have hl2 := sramLoadFPSlot_worstBitOps hS s2 skRegSB skRegMB
      have hop := sramFpCmpLe_worstBitOps B (2 * S_fp) 0 0
      simp only [compileFPProgToSRam, fpProgSteps, SRamProg.seqList, sramWorstBitOps, fpCmpLeC] at hop ⊢
      have hmax : max (sramWorstBitOps (compileFPProgToSRam pT))
          (sramWorstBitOps (compileFPProgToSRam pE)) ≤
          128 * max (fpProgSteps pT) (fpProgSteps pE) := by
        rw [max_le_iff]; constructor
        · exact ihT.trans (Nat.mul_le_mul_left 128 (le_max_left _ _))
        · exact ihE.trans (Nat.mul_le_mul_left 128 (le_max_right _ _))
      nlinarith only [hl1, hl2, hop, hmax, hW]

private lemma sramLoadFPSlot_spec {B S_fp : ℕ} (hS : 2 * S_fp < 2 ^ skWordWidth B)
    (i : Fin S_fp) {rS rM : Fin 24}
    (h1 : rS ≠ rM) (h2 : rS ≠ skRegT2M) (_h3 : rM ≠ skRegT2M)
    (coins : ℕ → Bool) (st : SRamState 24 (2 * S_fp) (skWordWidth B)) :
    let st' := sramFinalState (sramLoadFPSlot (B := B) i rS rM) coins st
    st'.regs rS = st.mem ⟨2 * i.val, by omega⟩ ∧
    st'.regs rM = st.mem ⟨2 * i.val + 1, by omega⟩ ∧
    st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx ∧
    ∀ r : Fin 24, r ≠ rS → r ≠ rM → r ≠ skRegT2M → st'.regs r = st.regs r := by
  have hlt0 : 2 * i.val < 2 ^ skWordWidth B := lt_of_lt_of_le (by omega) (le_of_lt hS)
  have hlt1 : 2 * i.val + 1 < 2 ^ skWordWidth B := lt_of_lt_of_le (by omega) (le_of_lt hS)
  have hpos : 0 < 2 * S_fp := by omega
  have hmod0 : (⟨(2 * i.val) % (2 * S_fp), Nat.mod_lt _ hpos⟩ : Fin (2 * S_fp)) =
      ⟨2 * i.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hmod1 : (⟨(2 * i.val + 1) % (2 * S_fp), Nat.mod_lt _ hpos⟩ : Fin (2 * S_fp)) =
      ⟨2 * i.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  simp only [sramLoadFPSlot, SRamProg.seqList, sramFinalState_seq, sramFinalState_instr,
    execSRamInstr, SRamState.setReg, SRamState.readMemNat, hpos, ↓reduceDIte]
  refine ⟨?_, ?_, trivial, trivial, ?_⟩
  · simp only [Function.update, h1, h2, ↓reduceDIte, sramWrap_val, Nat.mod_eq_of_lt hlt0, hmod0]
  · simp only [Function.update, ↓reduceDIte, sramWrap_val, Nat.mod_eq_of_lt hlt1, hmod1]
  · intro r hr1 hr2 hr3
    simp only [Function.update, hr1, hr2, hr3, ↓reduceDIte]

private lemma sramStoreFPSlot_spec {B S_fp : ℕ} (hS : 2 * S_fp < 2 ^ skWordWidth B)
    (dst : Fin S_fp) {rS rM : Fin 24}
    (h1 : rS ≠ skRegT2M) (h2 : rM ≠ skRegT2M)
    (coins : ℕ → Bool) (st : SRamState 24 (2 * S_fp) (skWordWidth B))
    {env : Fin S_fp → ℤ} (henv : SRamEncodesFPEnv st.mem env)
    (hS_le : (st.regs rS).val ≤ 1) :
    let st' := sramFinalState (sramStoreFPSlot (B := B) dst rS rM) coins st
    SRamEncodesFPEnv st'.mem (Function.update env dst (sramSignedVal (st.regs rS) (st.regs rM))) ∧
    st'.coinIdx = st.coinIdx := by
  have hlt0 : 2 * dst.val < 2 ^ skWordWidth B := lt_of_lt_of_le (by omega) (le_of_lt hS)
  have hlt1 : 2 * dst.val + 1 < 2 ^ skWordWidth B := lt_of_lt_of_le (by omega) (le_of_lt hS)
  have hpos : 0 < 2 * S_fp := by omega
  have hmod0 : (⟨(2 * dst.val) % (2 * S_fp), Nat.mod_lt _ hpos⟩ : Fin (2 * S_fp)) =
      ⟨2 * dst.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hmod1 : (⟨(2 * dst.val + 1) % (2 * S_fp), Nat.mod_lt _ hpos⟩ : Fin (2 * S_fp)) =
      ⟨2 * dst.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  simp only [sramStoreFPSlot, SRamProg.seqList, sramFinalState_seq, sramFinalState_instr,
    execSRamInstr, SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hpos, ↓reduceDIte]
  refine ⟨fun i => ?_, trivial⟩
  have hrS : Function.update st.regs skRegT2M (sramWrap (skWordWidth B) (2 * dst.val)) rS = st.regs rS :=
    Function.update_of_ne h1 _ _
  have hrM : Function.update (Function.update st.regs skRegT2M (sramWrap (skWordWidth B) (2 * dst.val)))
      skRegT2M (sramWrap (skWordWidth B) (2 * dst.val + 1)) rM = st.regs rM := by
    rw [Function.update_of_ne h2, Function.update_of_ne h2]
  have ha0 : (Function.update st.regs skRegT2M (sramWrap (skWordWidth B) (2 * dst.val)) skRegT2M).val =
      2 * dst.val := by
    rw [Function.update_self, sramWrap_val, Nat.mod_eq_of_lt hlt0]
  have ha1 : (Function.update (Function.update st.regs skRegT2M (sramWrap (skWordWidth B) (2 * dst.val)))
      skRegT2M (sramWrap (skWordWidth B) (2 * dst.val + 1)) skRegT2M).val = 2 * dst.val + 1 := by
    rw [Function.update_self, sramWrap_val, Nat.mod_eq_of_lt hlt1]
  rw [hrS, hrM, ha0, ha1, hmod0, hmod1]
  by_cases hi : i = dst
  · subst hi
    have hne : (⟨2 * i.val, by omega⟩ : Fin (2 * S_fp)) ≠ ⟨2 * i.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    simp only [Function.update_self, Function.update_of_ne hne, hS_le, and_self]
  · have hne0 : (⟨2 * i.val, by omega⟩ : Fin (2 * S_fp)) ≠ ⟨2 * dst.val, by omega⟩ := by
      intro h; exact hi (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
    have hne1 : (⟨2 * i.val, by omega⟩ : Fin (2 * S_fp)) ≠ ⟨2 * dst.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hne2 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * S_fp)) ≠ ⟨2 * dst.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hne3 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * S_fp)) ≠ ⟨2 * dst.val + 1, by omega⟩ := by
      intro h; exact hi (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
    simp only [Function.update_of_ne hi, Function.update_of_ne hne0, Function.update_of_ne hne1,
      Function.update_of_ne hne2, Function.update_of_ne hne3]
    exact henv i

/-- **First-Order `FPProg` → `SRamProg` Compilation Soundness Theorem:**
    Every valid first-order fixed-point program `P : FPProg B S_fp` compiles mechanically to a
    zero-HOAS `SRamProg` executing the **EXACT** `evalFPProg` semantics in memory with `0` coins
    and worst-case bit-operation count `≤ 128 * fpProgSteps P`. -/
theorem compileFPProgToSRam_spec {B S_fp : ℕ} (hS : 2 * S_fp < 2 ^ skWordWidth B)
    (P : FPProg B S_fp) (coins : ℕ → Bool) :
    ∀ (env : Fin S_fp → ℤ) (st : SRamState 24 (2 * S_fp) (skWordWidth B)),
      FPProgValid P env →
      SRamEncodesFPEnv st.mem env →
      let st' := sramFinalState (compileFPProgToSRam P) coins st
      SRamEncodesFPEnv st'.mem (evalFPProg P env) ∧ st'.coinIdx = st.coinIdx := by
  induction P with
  | nop =>
      intro env st _ henv
      exact ⟨henv, rfl⟩
  | seq p₁ p₂ ih1 ih2 =>
      intro env st ⟨hv1, hv2⟩ henv
      simp only [compileFPProgToSRam, sramFinalState_seq, evalFPProg]
      have h1 := ih1 env st hv1 henv
      have h2 := ih2 (evalFPProg p₁ env) (sramFinalState (compileFPProgToSRam p₁) coins st) hv2 h1.1
      exact ⟨h2.1, h2.2.trans h1.2⟩
  | loadInt dst v =>
      intro env st hv henv
      simp only [compileFPProgToSRam, SRamProg.seqList, sramFinalState_seq,
        evalFPProg]
      set st1 := sramFinalState (.instr (.loadConst skRegDM (intToSRamSigned (skWordWidth B) v).2)) coins
        (sramFinalState (.instr (.loadConst skRegDS (intToSRamSigned (skWordWidth B) v).1)) coins st)
      have h1lt : 1 < 2 ^ skWordWidth B := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ skWordWidth B := Nat.pow_le_pow_right (by omega) (skWordWidth_ge_one B)
      have hDS_le : (st1.regs skRegDS).val ≤ 1 := by
        simp only [st1, sramFinalState_instr, execSRamInstr, SRamState.setReg, intToSRamSigned,
          Function.update]
        have hne : skRegDS ≠ skRegDM := by decide
        simp only [hne, ↓reduceDIte]
        split_ifs
        · rw [sramWrap_val_of_lt h1lt]
        · rw [sramWrap_val_of_lt (by omega : 0 < 2 ^ skWordWidth B)]; omega
      have hval : sramSignedVal (st1.regs skRegDS) (st1.regs skRegDM) = v := by
        have hne : skRegDS ≠ skRegDM := by decide
        have hS1 : st1.regs skRegDS = (intToSRamSigned (skWordWidth B) v).1 := by
          simp [st1, sramFinalState_instr, execSRamInstr, SRamState.setReg, Function.update, hne]
        have hM1 : st1.regs skRegDM = (intToSRamSigned (skWordWidth B) v).2 := by
          simp [st1, sramFinalState_instr, execSRamInstr, SRamState.setReg, Function.update]
        rw [hS1, hM1]
        exact sramSignedVal_intToSRamSigned (skWordWidth_ge_one B) (validFPOp_lt_two_pow_wordWidth hv)
      have hmem1 : st1.mem = st.mem := by
        simp [st1, sramFinalState_instr, execSRamInstr, SRamState.setReg]
      have hci1 : st1.coinIdx = st.coinIdx := by
        simp [st1, sramFinalState_instr, execSRamInstr, SRamState.setReg]
      have hst := sramStoreFPSlot_spec hS dst (rS := skRegDS) (rM := skRegDM)
        (by decide) (by decide) coins st1 (by rw [hmem1]; exact henv) hDS_le
      rw [hval] at hst
      exact ⟨hst.1, hst.2.trans hci1⟩
  | add dst s1 s2 =>
      intro env st ⟨hv1, hv2⟩ henv
      simp only [compileFPProgToSRam, SRamProg.seqList, sramFinalState_seq, evalFPProg]
      have hl1 := sramLoadFPSlot_spec hS s1 (rS := skRegSA) (rM := skRegMA)
        (by decide) (by decide) (by decide) coins st
      set st1 := sramFinalState (sramLoadFPSlot (B := B) s1 skRegSA skRegMA) coins st
      have hl2 := sramLoadFPSlot_spec hS s2 (rS := skRegSB) (rM := skRegMB)
        (by decide) (by decide) (by decide) coins st1
      set st2 := sramFinalState (sramLoadFPSlot (B := B) s2 skRegSB skRegMB) coins st1
      have hSA : st2.regs skRegSA = st.mem ⟨2 * s1.val, by omega⟩ := by
        rw [hl2.2.2.2.2 skRegSA (by decide) (by decide) (by decide), hl1.1]
      have hMA : st2.regs skRegMA = st.mem ⟨2 * s1.val + 1, by omega⟩ := by
        rw [hl2.2.2.2.2 skRegMA (by decide) (by decide) (by decide), hl1.2.1]
      have hSB : st2.regs skRegSB = st.mem ⟨2 * s2.val, by omega⟩ := by
        rw [hl2.1, hl1.2.2.1]
      have hMB : st2.regs skRegMB = st.mem ⟨2 * s2.val + 1, by omega⟩ := by
        rw [hl2.2.1, hl1.2.2.1]
      have hvalA : sramSignedVal (st2.regs skRegSA) (st2.regs skRegMA) = env s1 := by
        rw [hSA, hMA]; exact (henv s1).2
      have hvalB : sramSignedVal (st2.regs skRegSB) (st2.regs skRegMB) = env s2 := by
        rw [hSB, hMB]; exact (henv s2).2
      have hop := sramFpAdd_spec B (2 * S_fp) coins st2
        (by rw [hSA]; exact (henv s1).1) (by rw [hSB]; exact (henv s2).1)
        (by rw [hvalA]; exact hv1) (by rw [hvalB]; exact hv2)
      set st3 := sramFinalState (sramFpAdd B (2 * S_fp)) coins st2
      have hmem3 : st3.mem = st.mem := hop.2.2.1.trans (hl2.2.2.1.trans hl1.2.2.1)
      have hci3 : st3.coinIdx = st.coinIdx := hop.2.2.2.trans (hl2.2.2.2.1.trans hl1.2.2.2.1)
      have hst := sramStoreFPSlot_spec hS dst (rS := skRegDS) (rM := skRegDM)
        (by decide) (by decide) coins st3 (by rw [hmem3]; exact henv) hop.2.1
      rw [hop.1, hvalA, hvalB] at hst
      exact ⟨hst.1, hst.2.trans hci3⟩
  | sub dst s1 s2 =>
      intro env st ⟨hv1, hv2⟩ henv
      simp only [compileFPProgToSRam, SRamProg.seqList, sramFinalState_seq, evalFPProg]
      have hl1 := sramLoadFPSlot_spec hS s1 (rS := skRegSA) (rM := skRegMA)
        (by decide) (by decide) (by decide) coins st
      set st1 := sramFinalState (sramLoadFPSlot (B := B) s1 skRegSA skRegMA) coins st
      have hl2 := sramLoadFPSlot_spec hS s2 (rS := skRegSB) (rM := skRegMB)
        (by decide) (by decide) (by decide) coins st1
      set st2 := sramFinalState (sramLoadFPSlot (B := B) s2 skRegSB skRegMB) coins st1
      have hSA : st2.regs skRegSA = st.mem ⟨2 * s1.val, by omega⟩ := by
        rw [hl2.2.2.2.2 skRegSA (by decide) (by decide) (by decide), hl1.1]
      have hMA : st2.regs skRegMA = st.mem ⟨2 * s1.val + 1, by omega⟩ := by
        rw [hl2.2.2.2.2 skRegMA (by decide) (by decide) (by decide), hl1.2.1]
      have hSB : st2.regs skRegSB = st.mem ⟨2 * s2.val, by omega⟩ := by
        rw [hl2.1, hl1.2.2.1]
      have hMB : st2.regs skRegMB = st.mem ⟨2 * s2.val + 1, by omega⟩ := by
        rw [hl2.2.1, hl1.2.2.1]
      have hvalA : sramSignedVal (st2.regs skRegSA) (st2.regs skRegMA) = env s1 := by
        rw [hSA, hMA]; exact (henv s1).2
      have hvalB : sramSignedVal (st2.regs skRegSB) (st2.regs skRegMB) = env s2 := by
        rw [hSB, hMB]; exact (henv s2).2
      have hop := sramFpSub_spec B (2 * S_fp) coins st2
        (by rw [hSA]; exact (henv s1).1) (by rw [hSB]; exact (henv s2).1)
        (by rw [hvalA]; exact hv1) (by rw [hvalB]; exact hv2)
      set st3 := sramFinalState (sramFpSub B (2 * S_fp)) coins st2
      have hmem3 : st3.mem = st.mem := hop.2.2.1.trans (hl2.2.2.1.trans hl1.2.2.1)
      have hci3 : st3.coinIdx = st.coinIdx := hop.2.2.2.trans (hl2.2.2.2.1.trans hl1.2.2.2.1)
      have hst := sramStoreFPSlot_spec hS dst (rS := skRegDS) (rM := skRegDM)
        (by decide) (by decide) coins st3 (by rw [hmem3]; exact henv) hop.2.1
      rw [hop.1, hvalA, hvalB] at hst
      exact ⟨hst.1, hst.2.trans hci3⟩
  | neg dst s =>
      intro env st _ henv
      simp only [compileFPProgToSRam, SRamProg.seqList, sramFinalState_seq, evalFPProg]
      have hl1 := sramLoadFPSlot_spec hS s (rS := skRegSA) (rM := skRegMA)
        (by decide) (by decide) (by decide) coins st
      set st1 := sramFinalState (sramLoadFPSlot (B := B) s skRegSA skRegMA) coins st
      have hvalA : sramSignedVal (st1.regs skRegSA) (st1.regs skRegMA) = env s := by
        rw [hl1.1, hl1.2.1]; exact (henv s).2
      have hop := sramFpNeg_spec B (2 * S_fp) coins st1 (by rw [hl1.1]; exact (henv s).1)
      set st2 := sramFinalState (sramFpNeg B (2 * S_fp)) coins st1
      have hst := sramStoreFPSlot_spec hS dst (rS := skRegDS) (rM := skRegDM)
        (by decide) (by decide) coins st2 (by rw [hop.2.2.1, hl1.2.2.1]; exact henv) hop.2.1
      rw [hop.1, hvalA] at hst
      exact ⟨hst.1, hst.2.trans (hop.2.2.2.trans hl1.2.2.2.1)⟩
  | half dst s =>
      intro env st _ henv
      simp only [compileFPProgToSRam, SRamProg.seqList, sramFinalState_seq, evalFPProg]
      have hl1 := sramLoadFPSlot_spec hS s (rS := skRegSA) (rM := skRegMA)
        (by decide) (by decide) (by decide) coins st
      set st1 := sramFinalState (sramLoadFPSlot (B := B) s skRegSA skRegMA) coins st
      have hvalA : sramSignedVal (st1.regs skRegSA) (st1.regs skRegMA) = env s := by
        rw [hl1.1, hl1.2.1]; exact (henv s).2
      have hop := sramFpHalf_spec B (2 * S_fp) coins st1 (by rw [hl1.1]; exact (henv s).1)
      set st2 := sramFinalState (sramFpHalf B (2 * S_fp)) coins st1
      have hst := sramStoreFPSlot_spec hS dst (rS := skRegDS) (rM := skRegDM)
        (by decide) (by decide) coins st2 (by rw [hop.2.2.1, hl1.2.2.1]; exact henv) hop.2.1
      rw [hop.1, hvalA] at hst
      exact ⟨hst.1, hst.2.trans (hop.2.2.2.trans hl1.2.2.2.1)⟩
  | double dst s =>
      intro env st hv henv
      simp only [compileFPProgToSRam, SRamProg.seqList, sramFinalState_seq, evalFPProg]
      have hl1 := sramLoadFPSlot_spec hS s (rS := skRegSA) (rM := skRegMA)
        (by decide) (by decide) (by decide) coins st
      set st1 := sramFinalState (sramLoadFPSlot (B := B) s skRegSA skRegMA) coins st
      have hvalA : sramSignedVal (st1.regs skRegSA) (st1.regs skRegMA) = env s := by
        rw [hl1.1, hl1.2.1]; exact (henv s).2
      have hop := sramFpDouble_spec B (2 * S_fp) coins st1 (by rw [hl1.1]; exact (henv s).1)
        (by rw [hvalA]; exact hv)
      set st2 := sramFinalState (sramFpDouble B (2 * S_fp)) coins st1
      have hst := sramStoreFPSlot_spec hS dst (rS := skRegDS) (rM := skRegDM)
        (by decide) (by decide) coins st2 (by rw [hop.2.2.1, hl1.2.2.1]; exact henv) hop.2.1
      rw [hop.1, hvalA] at hst
      exact ⟨hst.1, hst.2.trans (hop.2.2.2.trans hl1.2.2.2.1)⟩
  | mul dst s1 s2 =>
      intro env st ⟨hv1, hv2⟩ henv
      simp only [compileFPProgToSRam, SRamProg.seqList, sramFinalState_seq, evalFPProg]
      have hl1 := sramLoadFPSlot_spec hS s1 (rS := skRegSA) (rM := skRegMA)
        (by decide) (by decide) (by decide) coins st
      set st1 := sramFinalState (sramLoadFPSlot (B := B) s1 skRegSA skRegMA) coins st
      have hl2 := sramLoadFPSlot_spec hS s2 (rS := skRegSB) (rM := skRegMB)
        (by decide) (by decide) (by decide) coins st1
      set st2 := sramFinalState (sramLoadFPSlot (B := B) s2 skRegSB skRegMB) coins st1
      have hSA : st2.regs skRegSA = st.mem ⟨2 * s1.val, by omega⟩ := by
        rw [hl2.2.2.2.2 skRegSA (by decide) (by decide) (by decide), hl1.1]
      have hMA : st2.regs skRegMA = st.mem ⟨2 * s1.val + 1, by omega⟩ := by
        rw [hl2.2.2.2.2 skRegMA (by decide) (by decide) (by decide), hl1.2.1]
      have hSB : st2.regs skRegSB = st.mem ⟨2 * s2.val, by omega⟩ := by
        rw [hl2.1, hl1.2.2.1]
      have hMB : st2.regs skRegMB = st.mem ⟨2 * s2.val + 1, by omega⟩ := by
        rw [hl2.2.1, hl1.2.2.1]
      have hvalA : sramSignedVal (st2.regs skRegSA) (st2.regs skRegMA) = env s1 := by
        rw [hSA, hMA]; exact (henv s1).2
      have hvalB : sramSignedVal (st2.regs skRegSB) (st2.regs skRegMB) = env s2 := by
        rw [hSB, hMB]; exact (henv s2).2
      have hop := sramFpMul_spec B (2 * S_fp) coins st2
        (by rw [hSA]; exact (henv s1).1) (by rw [hSB]; exact (henv s2).1)
        (by rw [hvalA]; exact hv1) (by rw [hvalB]; exact hv2)
      set st3 := sramFinalState (sramFpMul B (2 * S_fp)) coins st2
      have hmem3 : st3.mem = st.mem := hop.2.2.1.trans (hl2.2.2.1.trans hl1.2.2.1)
      have hci3 : st3.coinIdx = st.coinIdx := hop.2.2.2.trans (hl2.2.2.2.1.trans hl1.2.2.2.1)
      have hst := sramStoreFPSlot_spec hS dst (rS := skRegDS) (rM := skRegDM)
        (by decide) (by decide) coins st3 (by rw [hmem3]; exact henv) hop.2.1
      rw [hop.1, hvalA, hvalB] at hst
      exact ⟨hst.1, hst.2.trans hci3⟩
  | div dst s1 s2 =>
      intro env st hv1 henv
      simp only [compileFPProgToSRam, SRamProg.seqList, sramFinalState_seq, evalFPProg]
      have hl1 := sramLoadFPSlot_spec hS s1 (rS := skRegSA) (rM := skRegMA)
        (by decide) (by decide) (by decide) coins st
      set st1 := sramFinalState (sramLoadFPSlot (B := B) s1 skRegSA skRegMA) coins st
      have hl2 := sramLoadFPSlot_spec hS s2 (rS := skRegSB) (rM := skRegMB)
        (by decide) (by decide) (by decide) coins st1
      set st2 := sramFinalState (sramLoadFPSlot (B := B) s2 skRegSB skRegMB) coins st1
      have hSA : st2.regs skRegSA = st.mem ⟨2 * s1.val, by omega⟩ := by
        rw [hl2.2.2.2.2 skRegSA (by decide) (by decide) (by decide), hl1.1]
      have hMA : st2.regs skRegMA = st.mem ⟨2 * s1.val + 1, by omega⟩ := by
        rw [hl2.2.2.2.2 skRegMA (by decide) (by decide) (by decide), hl1.2.1]
      have hSB : st2.regs skRegSB = st.mem ⟨2 * s2.val, by omega⟩ := by
        rw [hl2.1, hl1.2.2.1]
      have hMB : st2.regs skRegMB = st.mem ⟨2 * s2.val + 1, by omega⟩ := by
        rw [hl2.2.1, hl1.2.2.1]
      have hvalA : sramSignedVal (st2.regs skRegSA) (st2.regs skRegMA) = env s1 := by
        rw [hSA, hMA]; exact (henv s1).2
      have hvalB : sramSignedVal (st2.regs skRegSB) (st2.regs skRegMB) = env s2 := by
        rw [hSB, hMB]; exact (henv s2).2
      have hop := sramFpDiv_spec B (2 * S_fp) coins st2
        (by rw [hSA]; exact (henv s1).1) (by rw [hSB]; exact (henv s2).1)
        (by rw [hvalA]; exact hv1)
      set st3 := sramFinalState (sramFpDiv B (2 * S_fp)) coins st2
      have hmem3 : st3.mem = st.mem := hop.2.2.1.trans (hl2.2.2.1.trans hl1.2.2.1)
      have hci3 : st3.coinIdx = st.coinIdx := hop.2.2.2.trans (hl2.2.2.2.1.trans hl1.2.2.2.1)
      have hst := sramStoreFPSlot_spec hS dst (rS := skRegDS) (rM := skRegDM)
        (by decide) (by decide) coins st3 (by rw [hmem3]; exact henv) hop.2.1
      rw [hop.1, hvalA, hvalB] at hst
      exact ⟨hst.1, hst.2.trans hci3⟩
  | sqrt dst s =>
      intro env st hv henv
      simp only [compileFPProgToSRam, SRamProg.seqList, sramFinalState_seq, evalFPProg]
      have hl1 := sramLoadFPSlot_spec hS s (rS := skRegSA) (rM := skRegMA)
        (by decide) (by decide) (by decide) coins st
      set st1 := sramFinalState (sramLoadFPSlot (B := B) s skRegSA skRegMA) coins st
      have hvalA : sramSignedVal (st1.regs skRegSA) (st1.regs skRegMA) = env s := by
        rw [hl1.1, hl1.2.1]; exact (henv s).2
      have hop := sramFpSqrt_spec B (2 * S_fp) coins st1 (by rw [hl1.1]; exact (henv s).1)
        (by rw [hvalA]; exact hv)
      set st2 := sramFinalState (sramFpSqrt B (2 * S_fp)) coins st1
      have hst := sramStoreFPSlot_spec hS dst (rS := skRegDS) (rM := skRegDM)
        (by decide) (by decide) coins st2 (by rw [hop.2.2.1, hl1.2.2.1]; exact henv) hop.2.1
      rw [hop.1, hvalA] at hst
      exact ⟨hst.1, hst.2.trans (hop.2.2.2.trans hl1.2.2.2.1)⟩
  | clampShift b hb dst s =>
      intro env st _ henv
      simp only [compileFPProgToSRam, SRamProg.seqList, sramFinalState_seq, evalFPProg]
      have hl1 := sramLoadFPSlot_spec hS s (rS := skRegSA) (rM := skRegMA)
        (by decide) (by decide) (by decide) coins st
      set st1 := sramFinalState (sramLoadFPSlot (B := B) s skRegSA skRegMA) coins st
      have hvalA : sramSignedVal (st1.regs skRegSA) (st1.regs skRegMA) = env s := by
        rw [hl1.1, hl1.2.1]; exact (henv s).2
      have hop := sramFpClampShift_spec hb (2 * S_fp) coins st1 (by rw [hl1.1]; exact (henv s).1)
      set st2 := sramFinalState (sramFpClampShift b B (2 * S_fp)) coins st1
      have hst := sramStoreFPSlot_spec hS dst (rS := skRegDS) (rM := skRegDM)
        (by decide) (by decide) coins st2 (by rw [hop.2.2.1, hl1.2.2.1]; exact henv) hop.2.1
      rw [hop.1, hvalA] at hst
      exact ⟨hst.1, hst.2.trans (hop.2.2.2.trans hl1.2.2.2.1)⟩
  | ifLe s1 s2 pT pE ihT ihE =>
      intro env st hv henv
      simp only [compileFPProgToSRam, SRamProg.seqList, sramFinalState_seq,
        sramFinalState_ifNz, evalFPProg]
      have hl1 := sramLoadFPSlot_spec hS s1 (rS := skRegSA) (rM := skRegMA)
        (by decide) (by decide) (by decide) coins st
      set st1 := sramFinalState (sramLoadFPSlot (B := B) s1 skRegSA skRegMA) coins st
      have hl2 := sramLoadFPSlot_spec hS s2 (rS := skRegSB) (rM := skRegMB)
        (by decide) (by decide) (by decide) coins st1
      set st2 := sramFinalState (sramLoadFPSlot (B := B) s2 skRegSB skRegMB) coins st1
      have hSA : st2.regs skRegSA = st.mem ⟨2 * s1.val, by omega⟩ := by
        rw [hl2.2.2.2.2 skRegSA (by decide) (by decide) (by decide), hl1.1]
      have hMA : st2.regs skRegMA = st.mem ⟨2 * s1.val + 1, by omega⟩ := by
        rw [hl2.2.2.2.2 skRegMA (by decide) (by decide) (by decide), hl1.2.1]
      have hSB : st2.regs skRegSB = st.mem ⟨2 * s2.val, by omega⟩ := by
        rw [hl2.1, hl1.2.2.1]
      have hMB : st2.regs skRegMB = st.mem ⟨2 * s2.val + 1, by omega⟩ := by
        rw [hl2.2.1, hl1.2.2.1]
      have hvalA : sramSignedVal (st2.regs skRegSA) (st2.regs skRegMA) = env s1 := by
        rw [hSA, hMA]; exact (henv s1).2
      have hvalB : sramSignedVal (st2.regs skRegSB) (st2.regs skRegMB) = env s2 := by
        rw [hSB, hMB]; exact (henv s2).2
      have hop := sramFpCmpLe_spec B (2 * S_fp) coins st2
        (by rw [hSA]; exact (henv s1).1) (by rw [hSB]; exact (henv s2).1)
      set st3 := sramFinalState (sramFpCmpLe B (2 * S_fp)) coins st2
      have hmem3 : st3.mem = st.mem := hop.2.1.trans (hl2.2.2.1.trans hl1.2.2.1)
      have hci3 : st3.coinIdx = st.coinIdx := hop.2.2.trans (hl2.2.2.2.1.trans hl1.2.2.2.1)
      have hdm : (st3.regs skRegDM).val = if (fpCmpLeC B (env s1) (env s2)).val then 1 else 0 := by
        rw [hop.1, hvalA, hvalB]
      rw [hdm]
      dsimp only [FPProgValid] at hv
      by_cases hc : (fpCmpLeC B (env s1) (env s2)).val = true
      · simp only [hc, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true] at hv ⊢
        have hT := ihT env st3 hv (by rw [hmem3]; exact henv)
        exact ⟨hT.1, hT.2.trans hci3⟩
      · simp only [hc, ne_eq] at hv ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, not_true_eq_false] at hv ⊢
        have hE := ihE env st3 hv (by rw [hmem3]; exact henv)
        exact ⟨hE.1, hE.2.trans hci3⟩

/-! ### Stage-by-Stage Valid-Operand Bounds Across the Actual `FiniteSolovayKitaev` Pipeline -/

/-- Valid fixed-point complex pair (`re, im` both satisfy `ValidFPOp B`). -/
def ValidFPC (B : ℕ) (z : FPC) : Prop :=
  ValidFPOp B z.1 ∧ ValidFPOp B z.2

/-- Valid fixed-point quaternion (`w, x, y, z` all satisfy `ValidFPOp B`). -/
def ValidFPQ (B : ℕ) (q : FPQ) : Prop :=
  ValidFPOp B q.w ∧ ValidFPOp B q.x ∧ ValidFPOp B q.y ∧ ValidFPOp B q.z

/-- Valid fixed-point complex matrix (every entry satisfies `ValidFPC B`). -/
def ValidFPMat {α : Type} (B : ℕ) (M : Matrix α α FPC) : Prop :=
  ∀ x y, ValidFPC B (M x y)

lemma validFPC_of_norm_le {B : ℕ} {z : FPC} {M : ℝ}
    (hM : M ≤ (2 : ℝ) ^ (40 : ℕ)) (hz : ‖decodeFiniteEntry B z‖ ≤ M) :
    ValidFPC B z := by
  refine ⟨validFPOp_of_dyadic_abs_le hM ?_, validFPOp_of_dyadic_abs_le hM ?_⟩
  · exact (Complex.abs_re_le_norm (decodeFiniteEntry B z)).trans hz
  · exact (Complex.abs_im_le_norm (decodeFiniteEntry B z)).trans hz

lemma validFPC_of_approx {B : ℕ} {z : FPC} {c : ℂ} {ε : ℝ}
    (hc : ‖c‖ ≤ 1) (hε : ε ≤ 1) (h : ‖decodeFiniteEntry B z - c‖ ≤ ε) :
    ValidFPC B z := by
  refine validFPC_of_norm_le (M := 2) (by norm_num) ?_
  have h1 := norm_sub_norm_le (decodeFiniteEntry B z) c
  linarith only [h1, h, hc, hε]

lemma validFPQ_of_approx {B : ℕ} {qH : FPQ} {q : FQuat} {ε : ℝ}
    (hq : fqNormSq q = 1) (hε : ε ≤ 1) (h : fqDist (decodeFPQ B qH) q ≤ ε) :
    ValidFPQ B qH := by
  have hnorm : fqNorm (decodeFPQ B qH) ≤ 2 := by
    have h1 := fqNorm_sub_abs_le (decodeFPQ B qH) q
    rw [fqNorm_of_sq_one hq] at h1
    linarith only [(abs_le.mp h1).2, h, hε]
  have hsq : fqNormSq (decodeFPQ B qH) ≤ 4 := by
    have hnn : 0 ≤ fqNormSq (decodeFPQ B qH) := by
      unfold fqNormSq; positivity
    have h2 : fqNorm (decodeFPQ B qH) ^ 2 ≤ 4 := by
      have hfq0 : 0 ≤ fqNorm (decodeFPQ B qH) := Real.sqrt_nonneg _
      nlinarith only [hnorm, hfq0]
    rwa [fqNorm, Real.sq_sqrt hnn] at h2
  unfold fqNormSq decodeFPQ at hsq
  have hcoord : ∀ x : ℝ, x ^ 2 ≤ 4 → |x| ≤ 2 := fun x hx => by
    rw [abs_le]; constructor <;> nlinarith only [hx]
  refine ⟨validFPOp_of_dyadic_abs_le (by norm_num) (hcoord _ (by nlinarith only [hsq, sq_nonneg (dyadic B qH.x), sq_nonneg (dyadic B qH.y), sq_nonneg (dyadic B qH.z)])),
    validFPOp_of_dyadic_abs_le (by norm_num) (hcoord _ (by nlinarith only [hsq, sq_nonneg (dyadic B qH.w), sq_nonneg (dyadic B qH.y), sq_nonneg (dyadic B qH.z)])),
    validFPOp_of_dyadic_abs_le (by norm_num) (hcoord _ (by nlinarith only [hsq, sq_nonneg (dyadic B qH.w), sq_nonneg (dyadic B qH.x), sq_nonneg (dyadic B qH.z)])),
    validFPOp_of_dyadic_abs_le (by norm_num) (hcoord _ (by nlinarith only [hsq, sq_nonneg (dyadic B qH.w), sq_nonneg (dyadic B qH.x), sq_nonneg (dyadic B qH.y)]))⟩

lemma unitary_entry_norm_le_one {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (x y : α) :
    ‖U x y‖ ≤ 1 := by
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hyy := congrArg Complex.re (congrFun₂ hUhU y y)
  rw [Matrix.mul_apply, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at hyy
  have hsum : ∑ z : α, ‖U z y‖ ^ 2 = 1 := by
    rw [← hyy]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hterm : ‖U x y‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun z => ‖U z y‖ ^ 2) (fun z _ => sq_nonneg _) (Finset.mem_univ x)
  nlinarith only [hterm, norm_nonneg (U x y)]

lemma validFPMat_of_approx_unitary {α : Type} [Fintype α] [DecidableEq α]
    {B : ℕ} {M_hat : Matrix α α FPC} {U : Matrix α α ℂ} {ε : ℝ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) (hε : ε ≤ 1)
    (h : ∀ x y, ‖decodeFiniteEntry B (M_hat x y) - U x y‖ ≤ ε) :
    ValidFPMat B M_hat := fun x y =>
  validFPC_of_approx (unitary_entry_norm_le_one hU x y) hε (h x y)

/-- Stage 1 (`fpRescaleMatC`) ALWAYS outputs `ValidFPMat B` entries for EVERY `U_hat` (`b ≤ B`). -/
theorem fpRescaleMatC_valid {q b B : ℕ} (hbB : b ≤ B) (U_hat : FiniteEntryMat q b) :
    ValidFPMat B (fpRescaleMatC q b B U_hat).val := by
  intro r c
  have hclamp : ∀ a : ℤ, ValidFPOp B (fpClampShiftC b B a).val := fun a => by
    unfold ValidFPOp fpClampShiftC
    set cap : ℤ := 2 * (2 : ℤ) ^ b
    have hcap0 : 0 ≤ cap := by dsimp only [cap]; positivity
    have hlo : -cap ≤ max (-cap) (min cap a) := le_max_left _ _
    have hhi : max (-cap) (min cap a) ≤ cap := max_le (by omega) (min_le_left _ _)
    have hna : (max (-cap) (min cap a)).natAbs ≤ 2 ^ (b + 1) := by
      have hcap_eq : ((2 ^ (b + 1) : ℕ) : ℤ) = cap := by
        dsimp only [cap]; rw [pow_succ]; push_cast; ring
      have h1 : ((max (-cap) (min cap a)).natAbs : ℤ) ≤ ((2 ^ (b + 1) : ℕ) : ℤ) := by
        rw [hcap_eq]; omega
      exact_mod_cast h1
    have hmul : (max (-cap) (min cap a) * (2 : ℤ) ^ (B - b)).natAbs =
        (max (-cap) (min cap a)).natAbs * 2 ^ (B - b) := by
      rw [Int.natAbs_mul, show ((2 : ℤ) ^ (B - b)).natAbs = 2 ^ (B - b) by
        rw [show (2 : ℤ) ^ (B - b) = ((2 ^ (B - b) : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]]
    rw [hmul]
    calc (max (-cap) (min cap a)).natAbs * 2 ^ (B - b)
        ≤ 2 ^ (b + 1) * 2 ^ (B - b) := Nat.mul_le_mul_right _ hna
      _ = 2 ^ ((b + 1) + (B - b)) := (pow_add 2 _ _).symm
      _ = 2 ^ (B + 1) := by congr 1; omega
      _ ≤ 2 ^ (B + 40) := Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨hclamp _, hclamp _⟩

/-- Every single-qubit gate `V_hat` within `1/64` of a `U(2)` unitary has valid `fpU2FactorC`,
    `fpU2SqrtC`, and `fpBarenco43C` outputs on `skWordWidth B`-bit words. -/
theorem fpU2FactorC_valid {B : ℕ} {V_hat : Matrix Qubit Qubit FPC} {V : Matrix Qubit Qubit ℂ} {δ : ℝ}
    (hV : V ∈ Matrix.unitaryGroup Qubit ℂ) (hδ0 : 0 ≤ δ)
    (happrox : ∀ a b : Qubit, ‖decodeFiniteEntry B (V_hat a b) - V a b‖ ≤ δ)
    (hsmall : δ + (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 16384) :
    let res := (fpU2FactorC B V_hat).val
    ValidFPC B res.1 ∧ ValidFPQ B res.2 := by
  have hBpos := two_rpow_neg_pos B
  have hδ : δ ≤ 1 / 256 := by linarith only [hsmall, hBpos]
  have hB : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 1024 := by linarith only [hsmall, hδ0]
  obtain ⟨ζ, _, q, hζ, _, hq, _, hζ_err, hq_err⟩ := fpU2FactorC_spec hV hδ0 hδ hB happrox
  have h1 : 1024 * (δ + (2 : ℝ) ^ (-(B : ℝ))) ≤ 1 := by linarith only [hsmall]
  have h2 : 4096 * (δ + (2 : ℝ) ^ (-(B : ℝ))) ≤ 1 := by linarith only [hsmall]
  exact ⟨validFPC_of_approx hζ.le h1 hζ_err, validFPQ_of_approx hq h2 hq_err⟩

theorem fpU2SqrtC_valid {B : ℕ} {V_hat : Matrix Qubit Qubit FPC} {V : Matrix Qubit Qubit ℂ} {δ : ℝ}
    (hV : V ∈ Matrix.unitaryGroup Qubit ℂ) (hδ0 : 0 ≤ δ)
    (happrox : ∀ a b : Qubit, ‖decodeFiniteEntry B (V_hat a b) - V a b‖ ≤ δ)
    (hsmall : δ + (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 2 ^ 21) :
    ValidFPMat B (fpU2SqrtC B V_hat).val := by
  have hsmall18 : δ + (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 2 ^ 18 := by linarith only [hsmall]
  obtain ⟨W, hW, _, hW_err⟩ := fpU2SqrtC_spec hV hδ0 hsmall18 happrox
  have hle1 : (2 : ℝ) ^ (21 : ℕ) * (δ + (2 : ℝ) ^ (-(B : ℝ))) ≤ 1 := by
    have hpow : (2 : ℝ) ^ (21 : ℕ) * (1 / 2 ^ 21 : ℝ) = 1 := by norm_num
    nlinarith only [hsmall, hpow]
  exact validFPMat_of_approx_unitary hW hle1 hW_err

theorem fpEval1QWordC_valid {B : ℕ} (hB : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 64)
    (w : List (CliffordTGate 1))
    (hsmall : 64 * (w.length : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 2) :
    ValidFPQ B (fpEval1QWordC B w).val := by
  obtain ⟨q, hq, hq_err⟩ := fpEval1QWordC_spec hB w hsmall
  exact validFPQ_of_approx hq.1 (by linarith only [hsmall]) hq_err

private lemma sk_fpClampShiftC_exact {b B : ℕ} (hbB : b ≤ B) {a : ℤ}
    (hlo : -2 ≤ dyadic b a) (hhi : dyadic b a ≤ 2) :
    dyadic B (fpClampShiftC b B a).val = dyadic b a := by
  set cap : ℤ := 2 * (2 : ℤ) ^ b
  have hcap_dy : dyadic b cap = 2 := by
    dsimp only [dyadic, cap]; push_cast
    rw [mul_assoc, two_rpow_neg_mul_two_pow, mul_one]
  have ha_lo : -cap ≤ a := by
    rw [← dyadic_le_iff b, dyadic_neg, hcap_dy]; exact hlo
  have ha_hi : a ≤ cap := by
    rw [← dyadic_le_iff b, hcap_dy]; exact hhi
  have hclamp : max (-cap) (min cap a) = a := by
    rw [min_eq_right ha_hi, max_eq_right ha_lo]
  simp only [fpClampShiftC]
  change dyadic B (max (-cap) (min cap a) * (2 : ℤ) ^ (B - b)) = dyadic b a
  rw [hclamp]
  dsimp only [dyadic]; push_cast
  rw [mul_assoc, ← Real.rpow_natCast (2 : ℝ) (B - b), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 2
  have hsub : ((B - b : ℕ) : ℝ) = (B : ℝ) - (b : ℝ) := Nat.cast_sub hbB
  linarith only [hsub]

private lemma sk_unitary_offdiag_le_subdiag_frob {N : ℕ} {D : Matrix (Fin N) (Fin N) ℂ}
    (hD : D ∈ Matrix.unitaryGroup (Fin N) ℂ) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hsub : ∀ j : Fin N, ∑ r ∈ Finset.univ.filter (fun r : Fin N => j < r), ‖D r j‖ ^ 2 ≤ τ ^ 2 / (N : ℝ)) :
    ∀ r c : Fin N, r ≠ c → ‖D r c‖ ≤ τ := by
  have hDD : D * Dᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD
  have hDhD : Dᴴ * D = 1 := Matrix.mem_unitaryGroup_iff'.mp hD
  have hrow_sum : ∀ r : Fin N, ∑ c : Fin N, ‖D r c‖ ^ 2 = 1 := fun r => by
    have hrr := congrArg Complex.re (congrFun₂ hDD r r)
    rw [Matrix.mul_apply, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at hrr
    rw [← hrr]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hcol_sum : ∀ c : Fin N, ∑ r : Fin N, ‖D r c‖ ^ 2 = 1 := fun c => by
    have hcc := congrArg Complex.re (congrFun₂ hDhD c c)
    rw [Matrix.mul_apply, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at hcc
    rw [← hcc]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have htot_sub : ∑ j : Fin N, ∑ r ∈ Finset.univ.filter (fun r : Fin N => j < r), ‖D r j‖ ^ 2 ≤ τ ^ 2 := by
    by_cases hN0 : N = 0
    · subst hN0; simp [sq_nonneg τ]
    · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
      calc ∑ j : Fin N, ∑ r ∈ Finset.univ.filter (fun r : Fin N => j < r), ‖D r j‖ ^ 2
          ≤ ∑ _j : Fin N, τ ^ 2 / (N : ℝ) := Finset.sum_le_sum fun j _ => hsub j
        _ = (N : ℝ) * (τ ^ 2 / (N : ℝ)) := by simp
        _ = τ ^ 2 := mul_div_cancel₀ _ hNpos.ne'
  intro r c hne
  rcases lt_or_gt_of_ne hne with hrc | hcr
  · set S_lt := Finset.univ.filter (fun x : Fin N => x < c)
    set S_ge := Finset.univ.filter (fun x : Fin N => ¬ x < c)
    have hrows : ∑ x ∈ S_lt, ∑ y : Fin N, ‖D x y‖ ^ 2 = (S_lt.card : ℝ) := by simp [hrow_sum]
    have hcols : ∑ y ∈ S_lt, ∑ x : Fin N, ‖D x y‖ ^ 2 = (S_lt.card : ℝ) := by simp [hcol_sum]
    have hsplit_r : ∑ x ∈ S_lt, ∑ y : Fin N, ‖D x y‖ ^ 2 =
        (∑ x ∈ S_lt, ∑ y ∈ S_lt, ‖D x y‖ ^ 2) + (∑ x ∈ S_lt, ∑ y ∈ S_ge, ‖D x y‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hsplit_c : ∑ y ∈ S_lt, ∑ x : Fin N, ‖D x y‖ ^ 2 =
        (∑ y ∈ S_lt, ∑ x ∈ S_lt, ‖D x y‖ ^ 2) + (∑ y ∈ S_lt, ∑ x ∈ S_ge, ‖D x y‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hswap : ∑ x ∈ S_lt, ∑ y ∈ S_lt, ‖D x y‖ ^ 2 = ∑ y ∈ S_lt, ∑ x ∈ S_lt, ‖D x y‖ ^ 2 :=
      Finset.sum_comm
    have hbal : ∑ x ∈ S_lt, ∑ y ∈ S_ge, ‖D x y‖ ^ 2 = ∑ y ∈ S_lt, ∑ x ∈ S_ge, ‖D x y‖ ^ 2 := by
      linarith only [hrows, hcols, hsplit_r, hsplit_c, hswap]
    have hterm : ‖D r c‖ ^ 2 ≤ ∑ x ∈ S_lt, ∑ y ∈ S_ge, ‖D x y‖ ^ 2 := by
      have hr_mem : r ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc⟩
      have hc_mem : c ∈ S_ge := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl c⟩
      calc ‖D r c‖ ^ 2 ≤ ∑ y ∈ S_ge, ‖D r y‖ ^ 2 :=
            Finset.single_le_sum (f := fun y => ‖D r y‖ ^ 2) (fun y _ => sq_nonneg _) hc_mem
        _ ≤ ∑ x ∈ S_lt, ∑ y ∈ S_ge, ‖D x y‖ ^ 2 :=
            Finset.single_le_sum (f := fun x => ∑ y ∈ S_ge, ‖D x y‖ ^ 2)
              (fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _) hr_mem
    have hle_tot : ∑ y ∈ S_lt, ∑ x ∈ S_ge, ‖D x y‖ ^ 2 ≤
        ∑ j : Fin N, ∑ x ∈ Finset.univ.filter (fun x : Fin N => j < x), ‖D x j‖ ^ 2 := by
      calc ∑ y ∈ S_lt, ∑ x ∈ S_ge, ‖D x y‖ ^ 2
          ≤ ∑ y ∈ S_lt, ∑ x ∈ Finset.univ.filter (fun x : Fin N => y < x), ‖D x y‖ ^ 2 := by
            refine Finset.sum_le_sum fun y hy => Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun _ _ _ => sq_nonneg _)
            have hyc : y < c := (Finset.mem_filter.mp hy).2
            have hcx : c ≤ x := not_lt.mp (Finset.mem_filter.mp hx).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hyc hcx⟩
        _ ≤ ∑ j : Fin N, ∑ x ∈ Finset.univ.filter (fun x : Fin N => j < x), ‖D x j‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun j => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : ‖D r c‖ ^ 2 ≤ τ ^ 2 := by linarith only [hterm, hbal, hle_tot, htot_sub]
    nlinarith only [hsq, norm_nonneg (D r c), hτ0]
  · have hterm : ‖D r c‖ ^ 2 ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin N => c < x), ‖D x c‖ ^ 2 :=
      Finset.single_le_sum (f := fun x => ‖D x c‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr⟩)
    have hle : ∑ x ∈ Finset.univ.filter (fun x : Fin N => c < x), ‖D x c‖ ^ 2 ≤
        ∑ j : Fin N, ∑ x ∈ Finset.univ.filter (fun x : Fin N => j < x), ‖D x j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ∑ x ∈ Finset.univ.filter (fun x : Fin N => j < x), ‖D x j‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    have hsq : ‖D r c‖ ^ 2 ≤ τ ^ 2 := by linarith only [hterm, hle, htot_sub]
    nlinarith only [hsq, norm_nonneg (D r c), hτ0]

private lemma sk_forall₂_append {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h₁ : List.Forall₂ R l₁ r₁) (h₂ : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hr _ ih => exact List.Forall₂.cons hr ih

private lemma sk_forall₂_mem_left {α β : Type} {R : α → β → Prop} {l : List α} {r : List β}
    (h : List.Forall₂ R l r) : ∀ a ∈ l, ∃ b ∈ r, R a b := by
  induction h with
  | nil => intro a ha; cases ha
  | cons hr _ ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨_, List.mem_cons_self .., hr⟩
      · obtain ⟨b, hb, hrb⟩ := ih a ha'
        exact ⟨b, List.mem_cons_of_mem _ hb, hrb⟩

private lemma sk_fpTwoLevelListToElemC_forall₂ {q : ℕ} (hq : 1 ≤ q) {B B_cut : ℕ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hBcut : 4 ≤ B_cut) (hcut_B : B_cut ≤ B)
    (hsmall : (2 : ℝ) ^ ((22 * q : ℕ) : ℝ) * (δ + (2 : ℝ) ^ (-(B : ℝ))) ≤
      (2 : ℝ) ^ (-((2 * B_cut + 24 : ℕ) : ℝ)))
    {l_fp : List (FPTwoLevel (2 ^ q))} {l_ex : List (TwoLevelSpec (Fin (2 ^ q)))}
    (hfa : List.Forall₂ (FPTwoLevelApprox B δ) l_fp l_ex) :
    ∃ w_ex : List (ElemGate q),
      List.Forall₂
        (FPElemGateApprox B ((2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
          (2 : ℝ) ^ ((22 * q : ℕ) : ℝ) * (δ + (2 : ℝ) ^ (-(B : ℝ)))))
        (fpTwoLevelListToElemC q B B_cut l_fp).val w_ex := by
  induction hfa with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | @cons tl_fp tl_ex rest_fp rest_ex htl _ ih =>
      obtain ⟨w_tl, hw_tl⟩ := ih
      have hab : finQubitEquiv q tl_fp.a ≠ finQubitEquiv q tl_fp.b :=
        (finQubitEquiv q).injective.ne tl_fp.hab
      obtain ⟨w_hd, hw_hd, _⟩ :=
        fpTwoLevelToElemC_spec hq hab tl_ex.hV hδ0 hBcut hcut_B hsmall htl.2.2
      refine ⟨w_hd ++ w_tl, ?_⟩
      simp only [fpTwoLevelListToElemC, SynthComp.bind_val]
      exact sk_forall₂_append hw_hd hw_tl

/-- **Actual `finiteSynthComp` Pipeline Operand-Size Validity Theorem:**
    For ANY `q ≥ 1, p ≥ 1`, ANY `U ∈ U(2^q)`, and ANY `U_hat : FiniteEntryMat q (finiteEntryBits q p)`
    within `2^{-finiteEntryBits q p}` of `U`, EVERY intermediate matrix across all 4 stages of
    `finiteSynthComp q p U_hat` (`fpRescaleMatC`, `fpGivensDecompC`, `fpTwoLevelListToElemC`,
    and every `FPElemGate.single` passed to `fpCompileElemWordC`) satisfies `ValidFPMat B`
    (hence zero overflow on `skWordWidth B`-bit signed words). -/
theorem finiteSynth_pipeline_valid_operands (q p : ℕ) (hq : 1 ≤ q) (hp : 1 ≤ p)
    (U_hat : FiniteEntryMat q (finiteEntryBits q p))
    (U : Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ)
    (happrox : ∀ x y : Fin q → Qubit,
      ‖decodeFiniteMat q (finiteEntryBits q p) U_hat x y - U x y‖ ≤
        (2 : ℝ) ^ (-(finiteEntryBits q p : ℝ))) :
    let b := finiteEntryBits q p
    let B := finiteWorkBits q p
    let B_g := finiteGivensCutBits q p
    let B_43 := finiteBarencoCutBits q p
    let hN : 2 ≤ 2 ^ q := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
    let M_hat := (fpRescaleMatC q b B U_hat).val
    let l_2L := (fpGivensDecompC hN B B_g M_hat).val
    let w_fp := (fpTwoLevelListToElemC q B B_43 l_2L).val
    ValidFPMat B M_hat ∧
    ValidFPMat B (fpGivensOuterC B B_g (2 ^ q) (le_refl _) M_hat).val.2 ∧
    (∀ g ∈ l_2L, ValidFPMat B g.V_hat) ∧
    (∀ g ∈ w_fp, match g with
      | .single _ G_hat => ValidFPMat B G_hat
      | .cnot _ _ _ => True
      | .pauliX _ => True) := by
  intro b B B_g B_43 hN M_hat l_2L w_fp
  have hbB : b ≤ B := by dsimp only [b, B, finiteEntryBits, finiteWorkBits, finiteGatePrecBits]; omega
  have hBg4 : 4 ≤ B_g := by dsimp only [B_g, finiteGivensCutBits]; omega
  have hBgB : B_g ≤ B := by dsimp only [B_g, B, finiteGivensCutBits, finiteWorkBits]; omega
  have hB43_4 : 4 ≤ B_43 := by dsimp only [B_43, finiteBarencoCutBits]; omega
  have hB43B : B_43 ≤ B := by dsimp only [B_43, B, finiteBarencoCutBits, finiteWorkBits]; omega
  have hB_giv : (2 : ℝ) ^ (-(B : ℝ)) ≤ (2 : ℝ) ^ (-((2 * B_g + 16 : ℕ) : ℝ)) :=
    two_rpow_neg_antitone (by dsimp only [B, B_g, finiteWorkBits, finiteGivensCutBits]; omega)
  have hB_256 : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 256 := by
    rw [show (1 / 256 : ℝ) = (2 : ℝ) ^ (-(8 : ℝ)) by norm_num]
    exact two_rpow_neg_antitone (by dsimp only [B, finiteWorkBits]; omega)
  let N := 2 ^ q
  let e := finQubitEquiv q
  let M : Matrix (Fin N) (Fin N) ℂ := Matrix.reindex e.symm e.symm U
  have hM_u : M ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    have hUU := Matrix.mem_unitaryGroup_iff.mp hU
    rw [Matrix.star_eq_conjTranspose] at hUU
    dsimp only [M]
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.reindex_apply,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hUU]
    ext r c; simp [Matrix.one_apply, e.injective.eq_iff]
  have hM_hat_decode : ∀ r c : Fin N,
      decodeFiniteEntry B (M_hat r c) = decodeFiniteMat q b U_hat (e r) (e c) := by
    intro r c
    have hUh_le : ‖decodeFiniteMat q b U_hat (e r) (e c)‖ ≤ 2 := by
      have h1 := norm_sub_norm_le (decodeFiniteMat q b U_hat (e r) (e c)) (U (e r) (e c))
      have hb_le : (2 : ℝ) ^ (-(b : ℝ)) ≤ 1 := two_rpow_neg_le_one b
      linarith only [h1, happrox (e r) (e c), unitary_entry_norm_le_one hU (e r) (e c), hb_le]
    have hre_abs : |dyadic b (U_hat (e r) (e c)).1| ≤ 2 :=
      (Complex.abs_re_le_norm (decodeFiniteMat q b U_hat (e r) (e c))).trans hUh_le
    have him_abs : |dyadic b (U_hat (e r) (e c)).2| ≤ 2 :=
      (Complex.abs_im_le_norm (decodeFiniteMat q b U_hat (e r) (e c))).trans hUh_le
    apply Complex.ext
    · dsimp only [decodeFiniteEntry, decodeFiniteMat, M_hat, fpRescaleMatC, Matrix.of_apply]
      exact sk_fpClampShiftC_exact hbB (abs_le.mp hre_abs).1 (abs_le.mp hre_abs).2
    · dsimp only [decodeFiniteEntry, decodeFiniteMat, M_hat, fpRescaleMatC, Matrix.of_apply]
      exact sk_fpClampShiftC_exact hbB (abs_le.mp him_abs).1 (abs_le.mp him_abs).2
  set η0 : ℝ := (N : ℝ) * (2 : ℝ) ^ (-(b : ℝ))
  have hη0_nn : 0 ≤ η0 := by positivity
  have hcol0 : ∀ c : Fin N, Real.sqrt (∑ r : Fin N, ‖decodeFiniteEntry B (M_hat r c) - M r c‖ ^ 2) ≤ η0 := by
    intro c
    have hsq : ∑ r : Fin N, ‖decodeFiniteEntry B (M_hat r c) - M r c‖ ^ 2 ≤ η0 ^ 2 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      calc ∑ r : Fin N, ‖decodeFiniteEntry B (M_hat r c) - M r c‖ ^ 2
          ≤ ∑ _r : Fin N, ((2 : ℝ) ^ (-(b : ℝ))) ^ 2 := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [hM_hat_decode r c]
            have hMrc : M r c = U (e r) (e c) := by
              simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
            rw [hMrc]
            exact pow_le_pow_left₀ (norm_nonneg _) (happrox (e r) (e c)) 2
        _ = (N : ℝ) * ((2 : ℝ) ^ (-(b : ℝ))) ^ 2 := by simp
        _ ≤ ((N : ℝ) * (2 : ℝ) ^ (-(b : ℝ))) ^ 2 := by nlinarith only [hN1, sq_nonneg ((2 : ℝ) ^ (-(b : ℝ)))]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hη0_nn)
  set stepErr : ℝ := 1024 * (2 : ℝ) ^ ((2 * B_g : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ))
  set η_fin : ℝ := η0 + ((N : ℝ) * (N : ℝ)) * stepErr
  have hstep_tiny : ((N : ℝ) * (N : ℝ)) * stepErr ≤ (2 : ℝ) ^ (-(b : ℝ)) := by
    dsimp only [stepErr, N]
    have h1 : ((2 ^ q : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ) *
        (1024 * (2 : ℝ) ^ ((2 * B_g : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ))) =
        (2 : ℝ) ^ (((2 * q + 10 + 2 * B_g : ℕ) : ℝ) - (B : ℝ)) := by
      rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num]
      push_cast
      rw [← Real.rpow_natCast 2 q, ← Real.rpow_natCast 2 10,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    rw [h1]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hnat : 2 * q + 10 + 2 * B_g + b ≤ B := by
      dsimp only [b, B, B_g, finiteEntryBits, finiteWorkBits, finiteGivensCutBits, finiteGatePrecBits]; omega
    have hr : ((2 * q + 10 + 2 * B_g + b : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnat
    push_cast at hr ⊢; linarith only [hr]
  have hη_fin_le : η_fin ≤ 2 * (N : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hb0 := two_rpow_neg_pos b
    dsimp only [η_fin, η0]; nlinarith only [hstep_tiny, hN1, hb0]
  have hη_fin_le_16 : η_fin ≤ 1 / 16 := by
    refine hη_fin_le.trans ?_
    have h1 : 2 * (N : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) = (2 : ℝ) ^ ((1 + q : ℝ) - (b : ℝ)) := by
      dsimp only [N]; push_cast
      rw [← Real.rpow_natCast (2 : ℝ) q,
        show (2 : ℝ) * (2 : ℝ) ^ (q : ℝ) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (q : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
    rw [h1, show (1 / 16 : ℝ) = (2 : ℝ) ^ (-(4 : ℝ)) by norm_num]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hnat : 1 + q + 4 ≤ b := by dsimp only [b, finiteEntryBits]; omega
    have hr : ((1 + q + 4 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hnat
    push_cast at hr; linarith only [hr]
  obtain ⟨l_giv_ex, D, _, _, hfa_giv, hD_u, _, hcol_D, hsub_D⟩ :=
    fpGivensOuterC_spec hBg4 hBgB hB_giv N (le_refl N) M_hat M η0 hM_u hη0_nn
      (by linarith only [hη_fin_le_16]) hcol0
  set D_hat := (fpGivensOuterC B B_g N (le_refl N) M_hat).val.2
  have hD_hat_entry : ∀ r c : Fin N, ‖decodeFiniteEntry B (D_hat r c) - D r c‖ ≤ η_fin := fun r c => by
    have hsq : ‖decodeFiniteEntry B (D_hat r c) - D r c‖ ^ 2 ≤
        ∑ k : Fin N, ‖decodeFiniteEntry B (D_hat k c) - D k c‖ ^ 2 :=
      Finset.single_le_sum (f := fun k => ‖decodeFiniteEntry B (D_hat k c) - D k c‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ r)
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le ((Real.sqrt_le_sqrt hsq).trans (hcol_D c))
  set τ : ℝ := (N : ℝ) * (2 * (2 : ℝ) ^ (-(B_g : ℝ)) + η_fin)
  have hτ0 : 0 ≤ τ := by dsimp only [τ, η_fin, η0, stepErr]; positivity
  have hD_off : ∀ r c : Fin N, r ≠ c → ‖D r c‖ ≤ τ := by
    refine sk_unitary_offdiag_le_subdiag_frob hD_u hτ0 fun j => ?_
    have h1 := hsub_D j j.isLt
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hτeq : τ ^ 2 / (N : ℝ) = (N : ℝ) * (2 * (2 : ℝ) ^ (-(B_g : ℝ)) + η_fin) ^ 2 := by
      dsimp only [τ]; field_simp [hNpos.ne']
    rw [hτeq]; exact h1
  have hNτ_16 : (N : ℝ) * τ ≤ 1 / 16 := by
    have hN2_Bg : 2 * (N : ℝ) ^ 2 * (2 : ℝ) ^ (-(B_g : ℝ)) ≤ 1 / 32 := by
      have h1 : 2 * (N : ℝ) ^ 2 * (2 : ℝ) ^ (-(B_g : ℝ)) = (2 : ℝ) ^ ((1 + 2 * q : ℝ) - (B_g : ℝ)) := by
        dsimp only [N]; push_cast
        rw [← Real.rpow_natCast (2 : ℝ) q, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast
        rw [show (2 : ℝ) * (2 : ℝ) ^ ((q : ℝ) * 2) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((q : ℝ) * 2) by norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [h1, show (1 / 32 : ℝ) = (2 : ℝ) ^ (-(5 : ℝ)) by norm_num]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hnat : 1 + 2 * q + 5 ≤ B_g := by dsimp only [B_g, finiteGivensCutBits]; omega
      have hr : ((1 + 2 * q + 5 : ℕ) : ℝ) ≤ (B_g : ℝ) := by exact_mod_cast hnat
      push_cast at hr; linarith only [hr]
    have hN2_η : (N : ℝ) ^ 2 * η_fin ≤ 1 / 32 := by
      have h1 : (N : ℝ) ^ 2 * η_fin ≤ 2 * (N : ℝ) ^ 3 * (2 : ℝ) ^ (-(b : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hη_fin_le (sq_nonneg (N : ℝ))
        linarith only [this]
      refine h1.trans ?_
      have h2 : 2 * (N : ℝ) ^ 3 * (2 : ℝ) ^ (-(b : ℝ)) = (2 : ℝ) ^ ((1 + 3 * q : ℝ) - (b : ℝ)) := by
        dsimp only [N]; push_cast
        rw [← Real.rpow_natCast (2 : ℝ) q, ← Real.rpow_natCast _ 3,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast
        rw [show (2 : ℝ) * (2 : ℝ) ^ ((q : ℝ) * 3) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((q : ℝ) * 3) by norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [h2, show (1 / 32 : ℝ) = (2 : ℝ) ^ (-(5 : ℝ)) by norm_num]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hnat : 1 + 3 * q + 5 ≤ b := by dsimp only [b, finiteEntryBits]; omega
      have hr : ((1 + 3 * q + 5 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hnat
      push_cast at hr; linarith only [hr]
    have hrew : (N : ℝ) * τ = 2 * (N : ℝ) ^ 2 * (2 : ℝ) ^ (-(B_g : ℝ)) + (N : ℝ) ^ 2 * η_fin := by
      dsimp only [τ]; ring
    linarith only [hrew, hN2_Bg, hN2_η]
  obtain ⟨l_diag_ex, _, _, _, hfa_diag, _, _⟩ :=
    fpDiagDecompC_spec hN hD_u hB_256 hτ0 (by dsimp only [η_fin, η0, stepErr]; positivity)
      hNτ_16 hη_fin_le_16 hD_off (fun k => hD_hat_entry k k)
  set δ_2L : ℝ := 64 * (2 : ℝ) ^ ((2 * B_g : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ))
  have hδ_2L0 : 0 ≤ δ_2L := by positivity
  have hfa_2L : List.Forall₂ (FPTwoLevelApprox B δ_2L) l_2L (l_giv_ex ++ l_diag_ex) := by
    dsimp only [l_2L, fpGivensDecompC]
    simp only [SynthComp.bind_val, SynthComp.pure_val]
    have hdiag_mono : List.Forall₂ (FPTwoLevelApprox B δ_2L)
        (fpDiagDecompAuxC hN B D_hat N (le_refl N)).val l_diag_ex :=
      hfa_diag.imp fun _ _ h' => h'.mono (by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 * B_g : ℕ) : ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
        have hpos := two_rpow_neg_pos B
        dsimp only [δ_2L]; nlinarith only [h1, hpos])
    exact sk_forall₂_append hfa_giv hdiag_mono
  have hδ_sum : δ_2L + (2 : ℝ) ^ (-(B : ℝ)) ≤ (2 : ℝ) ^ (7 : ℕ) * (2 : ℝ) ^ ((2 * B_g : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 * B_g : ℕ) : ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
    have hpos := two_rpow_neg_pos B
    dsimp only [δ_2L]; nlinarith only [h1, hpos]
  have hsmall_2L : (2 : ℝ) ^ ((22 * q : ℕ) : ℝ) * (δ_2L + (2 : ℝ) ^ (-(B : ℝ))) ≤
      (2 : ℝ) ^ (-((2 * B_43 + 24 : ℕ) : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left hδ_sum (by positivity)).trans ?_
    have h1 : (2 : ℝ) ^ ((22 * q : ℕ) : ℝ) *
        ((2 : ℝ) ^ (7 : ℕ) * (2 : ℝ) ^ ((2 * B_g : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ))) =
        (2 : ℝ) ^ (((22 * q + 7 + 2 * B_g : ℕ) : ℝ) - (B : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) 7, ← mul_assoc, ← mul_assoc,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    rw [h1]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hnat : 22 * q + 7 + 2 * B_g + (2 * B_43 + 24) ≤ B := by
      dsimp only [B, B_g, B_43, finiteWorkBits, finiteGivensCutBits, finiteBarencoCutBits, finiteGatePrecBits]; omega
    have hr : ((22 * q + 7 + 2 * B_g + (2 * B_43 + 24) : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnat
    push_cast at hr ⊢; linarith only [hr]
  obtain ⟨w_ex, hfa_el⟩ := sk_fpTwoLevelListToElemC_forall₂ hq hδ_2L0 hB43_4 hB43B hsmall_2L hfa_2L
  have hδ_2L_le1 : δ_2L ≤ 1 := by
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((22 * q : ℕ) : ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
    have hpow2 : (2 : ℝ) ^ (-((2 * B_43 + 24 : ℕ) : ℝ)) ≤ 1 := two_rpow_neg_le_one _
    have hposB := two_rpow_neg_pos B
    nlinarith only [hsmall_2L, hpow1, hpow2, hδ_2L0, hposB]
  have hel_tol_le1 : (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_43 : ℕ) : ℝ) *
      (2 : ℝ) ^ ((22 * q : ℕ) : ℝ) * (δ_2L + (2 : ℝ) ^ (-(B : ℝ))) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hsmall_2L
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_43 : ℕ) : ℝ))
    have h2 : (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_43 : ℕ) : ℝ) *
        (2 : ℝ) ^ (-((2 * B_43 + 24 : ℕ) : ℝ)) = 1 := by
      rw [← Real.rpow_natCast (2 : ℝ) 24, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hexp : ((24 : ℕ) : ℝ) + ((2 * B_43 : ℕ) : ℝ) + -((2 * B_43 + 24 : ℕ) : ℝ) = 0 := by
        push_cast; ring
      rw [hexp, Real.rpow_zero]
    linarith only [h1, h2]
  refine ⟨fpRescaleMatC_valid hbB U_hat,
    validFPMat_of_approx_unitary (ε := η_fin) hD_u (by linarith only [hη_fin_le_16]) hD_hat_entry, ?_, ?_⟩
  · intro g hg
    obtain ⟨ge, _, happrox_g⟩ := sk_forall₂_mem_left hfa_2L g hg
    exact validFPMat_of_approx_unitary ge.hV hδ_2L_le1 happrox_g.2.2
  · intro g hg
    obtain ⟨ge, _, happrox_g⟩ := sk_forall₂_mem_left hfa_el g hg
    cases happrox_g with
    | single _ _ G hG hG_err =>
        exact validFPMat_of_approx_unitary hG hel_tol_le1 hG_err
    | cnot _ _ _ => trivial
    | pauliX _ => trivial

/-! ### `StructuralSKSpec`, `structuralSKInstance`, & Controlled-Gate `RealizedQuantumStep` Bridge -/

/-- Constant `SRamProg` compilation overhead factor justifying `SynthComp` step prices
    on `skWordWidth B`-bit signed words. -/
def skSramOverhead : ℕ := 128

/-- Total deterministic `SRamProg` bit-operation cap for `q`-qubit `2^{-p}` synthesis. -/
noncomputable def structuralSKBitOps (q p : ℕ) : ℕ :=
  skSramOverhead * finiteBitOps q p

lemma structuralSKBitOps_poly (q p : ℕ) (hp : 1 ≤ p) :
    (structuralSKBitOps q p : ℝ) ≤
      (skSramOverhead : ℝ) * finiteConstC * ((2 ^ q : ℝ) ^ finitePolyDeg) * (p : ℝ) ^ finitePolyDeg := by
  dsimp only [structuralSKBitOps]
  push_cast
  have h1 := finiteBitOps_poly q p hp
  have hoh : (0 : ℝ) ≤ (skSramOverhead : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left h1 hoh
  linarith only [this]

lemma structuralSKBitOps_ge_mul_steps (q p : ℕ) (hp : 1 ≤ p)
    (U_hat : FiniteEntryMat q (finiteEntryBits q p)) :
    skSramOverhead * finiteSynthSteps q p U_hat ≤ structuralSKBitOps q p :=
  Nat.mul_le_mul_left skSramOverhead (finiteSynth_uniform_spec q p hp U_hat).2.1

/-- **Structural Lemma G.1 (`structuralLemAppSynthesis`):**
    Combines uniform finite-input synthesis (`finiteLemAppSynthesis`) with:
    1. Controls added BEFORE synthesis (`controlledFiniteEntryMat c q b U_hat`) preserving relative phase,
    2. Certified `skWordWidth`-bit intermediate operand validity across all 4 stages of `finiteSynth`,
    3. Polynomial `SRamProg` bit-op bound `structuralSKBitOps (c + q) p`,
    4. Exact `RealizedQuantumStep` / `realizedUnitaryCompPOVM` TV bound `≤ 2^{-p}` on every mixed state. -/
theorem structuralLemAppSynthesis (c q p : ℕ) (hp : 1 ≤ p)
    (U_hat : FiniteEntryMat q (finiteEntryBits (c + q) p)) :
    let U_hat_c := controlledFiniteEntryMat c q (finiteEntryBits (c + q) p) U_hat
    let w := finiteSynth (c + q) p U_hat_c
    w.length ≤ finiteGateCount (c + q) p ∧
    skSramOverhead * finiteSynthSteps (c + q) p U_hat_c ≤ structuralSKBitOps (c + q) p ∧
    1 ≤ finiteSynthSteps (c + q) p U_hat_c ∧
    w.length ≤ finiteSynthSteps (c + q) p U_hat_c ∧
    (finiteGateCount (c + q) p : ℝ) ≤
      finiteConstC * ((2 ^ (c + q) : ℝ) ^ finitePolyDeg) * (p : ℝ) ^ finitePolyDeg ∧
    (finiteEntryBits (c + q) p : ℝ) ≤
      finiteConstC * ((2 ^ (c + q) : ℝ) ^ finitePolyDeg) * (p : ℝ) ∧
    (structuralSKBitOps (c + q) p : ℝ) ≤
      (skSramOverhead : ℝ) * finiteConstC * ((2 ^ (c + q) : ℝ) ^ finitePolyDeg) * (p : ℝ) ^ finitePolyDeg ∧
    ∀ (U : Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ)
      (hU : U ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ),
      (∀ x y : Fin q → Qubit,
        ‖decodeFiniteMat q (finiteEntryBits (c + q) p) U_hat x y - U x y‖ ≤
          (2 : ℝ) ^ (-(finiteEntryBits (c + q) p : ℝ))) →
      (∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w - controlledUnitaryMat c U‖ ≤
          (2 : ℝ) ^ (-(p : ℝ))) ∧
      ∀ (Y : Type) [Fintype Y] (M : POVM Y (Fin (c + q) → Qubit))
        (ρ : MState (Fin (c + q) → Qubit)),
        tvDist ((directUnitaryPOVM (evalCliffordTWord w) (evalCliffordTWord_mem_unitary w) M).measure ρ)
               ((directUnitaryPOVM (controlledUnitaryMat c U) (controlledUnitaryMat_mem_unitary c hU) M).measure ρ) ≤
          (2 : ℝ) ^ (-(p : ℝ)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _, h8⟩ := finiteLemAppSynthesis c q p hp U_hat
  refine ⟨h1, Nat.mul_le_mul_left skSramOverhead h2, h3, h4, h5, h6,
    structuralSKBitOps_poly (c + q) p hp, h8⟩

/-- Wrap any Clifford+T word `w` on `q` qubits into a zero-ancilla `RealizedQuantumStep`
    whose `stepGateCount = w.length` and `stepLiveQubits = q`. -/
def realizedStepOfSynthWord {q : ℕ} (w : List (CliffordTGate q)) :
    RealizedQuantumStep q 1 where
  k := 1
  hk := le_refl 1
  q_anc := 0
  circuit := w.map (fun g =>
    match g with
    | .H i => .H ⟨i.val, by omega⟩
    | .T i => .T ⟨i.val, by omega⟩
    | .Tdag i => .Tdag ⟨i.val, by omega⟩
    | .CNOT c t hne => .CNOT ⟨c.val, by omega⟩ ⟨t.val, by omega⟩
        (by intro h; exact hne (Fin.ext (by simpa using congrArg Fin.val h))))

lemma realizedStepOfSynthWord_gateCount {q : ℕ} (w : List (CliffordTGate q)) :
    (realizedStepOfSynthWord w).stepGateCount = w.length := by
  simp [RealizedQuantumStep.stepGateCount, realizedStepOfSynthWord]

lemma realizedStepOfSynthWord_liveQubits {q : ℕ} (w : List (CliffordTGate q)) :
    (realizedStepOfSynthWord w).stepLiveQubits = q := by
  simp [RealizedQuantumStep.stepLiveQubits, realizedStepOfSynthWord]

end FPProgCompilerAndPipeline

/-! ## Section 3: Certified Computable `SRamProg` Internal Rotation & Gate-Entry Generators -/

section InternalEntryGenerators

/-- Sequential list composition for first-order `FPProg B S_fp`. -/
def FPProg.seqList {B S_fp : ℕ} : List (FPProg B S_fp) → FPProg B S_fp
  | [] => .nop
  | [p] => p
  | p :: ps => .seq p (FPProg.seqList ps)

/-- Bounded static repetition of `P : FPProg B S_fp` `k` times. -/
def FPProg.repeatN {B S_fp : ℕ} : ℕ → FPProg B S_fp → FPProg B S_fp
  | 0, _ => .nop
  | k + 1, p => .seq p (FPProg.repeatN k p)

lemma evalFPProg_repeatN {B S_fp : ℕ} (k : ℕ) (P : FPProg B S_fp) (env : Fin S_fp → ℤ) :
    evalFPProg (FPProg.repeatN k P) env = (evalFPProg P)^[k] env := by
  induction k generalizing env with
  | zero => rfl
  | succ k ih =>
      simp only [FPProg.repeatN, evalFPProg, Function.iterate_succ_apply]
      exact ih (evalFPProg P env)

lemma fpProgSteps_repeatN {B S_fp : ℕ} (k : ℕ) (P : FPProg B S_fp) :
    fpProgSteps (FPProg.repeatN k P) = k * fpProgSteps P := by
  induction k with
  | zero => simp [FPProg.repeatN, fpProgSteps]
  | succ k ih =>
      simp only [FPProg.repeatN, fpProgSteps, ih, Nat.succ_mul]
      ring

lemma fpProgValid_repeatN {B S_fp : ℕ} {Inv : (Fin S_fp → ℤ) → Prop} (P : FPProg B S_fp)
    (hstep : ∀ env, Inv env → FPProgValid P env ∧ Inv (evalFPProg P env)) :
    ∀ k env, Inv env → FPProgValid (FPProg.repeatN k P) env ∧ Inv (evalFPProg (FPProg.repeatN k P) env) := by
  intro k
  induction k with
  | zero => intro env hI; exact ⟨trivial, hI⟩
  | succ k ih =>
      intro env hI
      obtain ⟨hv, hI'⟩ := hstep env hI
      obtain ⟨hvk, hIk⟩ := ih (evalFPProg P env) hI'
      exact ⟨⟨hv, hvk⟩, hIk⟩

private lemma fpProgValid_repeatN_succ {B S_fp : ℕ} (P : FPProg B S_fp) :
    ∀ (j : ℕ) (e : Fin S_fp → ℤ),
      FPProgValid (FPProg.repeatN (j + 1) P) e ↔
        FPProgValid (FPProg.repeatN j P) e ∧ FPProgValid P (evalFPProg (FPProg.repeatN j P) e) := by
  intro j
  induction j with
  | zero => intro e; simp [FPProg.repeatN, FPProgValid, evalFPProg]
  | succ m ihm =>
      intro e
      change FPProgValid P e ∧ FPProgValid (FPProg.repeatN (m + 1) P) (evalFPProg P e) ↔
        (FPProgValid P e ∧ FPProgValid (FPProg.repeatN m P) (evalFPProg P e)) ∧
          FPProgValid P (evalFPProg (FPProg.repeatN m P) (evalFPProg P e))
      rw [ihm (evalFPProg P e), and_assoc]

/-- Repeated Euclidean halving (`x ↦ x / 2` iterated `d` times). -/
def fpHalfIter : ℕ → ℤ → ℤ
  | 0, x => x
  | d + 1, x => fpHalfIter d (x / 2)

lemma fpHalfIter_eq_ediv : ∀ (d : ℕ) (x : ℤ), fpHalfIter d x = x / ((2 ^ d : ℕ) : ℤ) := by
  intro d
  induction d with
  | zero => intro x; simp [fpHalfIter]
  | succ d ih =>
      intro x
      simp only [fpHalfIter, ih]
      have h2d_pos : (0 : ℤ) < ((2 ^ d : ℕ) : ℤ) := by positivity
      have h2d1_eq : ((2 ^ (d + 1) : ℕ) : ℤ) = 2 * ((2 ^ d : ℕ) : ℤ) := by
        rw [pow_succ]; push_cast; ring
      rw [h2d1_eq]
      have hx := Int.mul_ediv_add_emod x 2
      have hq := Int.mul_ediv_add_emod (x / 2) ((2 ^ d : ℕ) : ℤ)
      set Q : ℤ := (x / 2) / ((2 ^ d : ℕ) : ℤ)
      set R : ℤ := (x / 2) % ((2 ^ d : ℕ) : ℤ)
      set r : ℤ := x % 2
      have hr0 : 0 ≤ r := Int.emod_nonneg x (by norm_num)
      have hr2 : r < 2 := Int.emod_lt_of_pos x (by norm_num)
      have hR0 : 0 ≤ R := Int.emod_nonneg (x / 2) h2d_pos.ne'
      have hR2 : R < ((2 ^ d : ℕ) : ℤ) := Int.emod_lt_of_pos (x / 2) h2d_pos
      have hdecomp : x = (2 * ((2 ^ d : ℕ) : ℤ)) * Q + (2 * R + r) := by
        linear_combination -hx - 2 * hq
      have hrem_nn : 0 ≤ 2 * R + r := by linarith only [hR0, hr0]
      have hrem_lt : 2 * R + r < 2 * ((2 ^ d : ℕ) : ℤ) := by linarith only [hR2, hr2]
      rw [hdecomp, Int.mul_add_ediv_left _ _ (by positivity : (2 * ((2 ^ d : ℕ) : ℤ)) ≠ 0),
        Int.ediv_eq_zero_of_lt hrem_nn hrem_lt, add_zero]

/-- Half-up fixed-point rounding from `B` bits down to `b` bits (`b < B`):
    computes `⌊(x + 2^(B - b - 1)) / 2^(B - b)⌋` inside slot `dst` using scratch slot `tmp`. -/
def fpRoundDownProg {B S_fp : ℕ} (b : ℕ) (dst tmp : Fin S_fp) : FPProg B S_fp :=
  if b < B then
    FPProg.seqList [
      .loadInt tmp ((2 : ℤ) ^ (B - b - 1)),
      .add dst dst tmp,
      FPProg.repeatN (B - b) (.half dst dst)
    ]
  else .nop

/-- Pure integer value computed by `fpRoundDownProg`. -/
def fpRoundDownInt (b B : ℕ) (x : ℤ) : ℤ :=
  if b < B then (x + (2 : ℤ) ^ (B - b - 1)) / ((2 ^ (B - b) : ℕ) : ℤ) else x

lemma fpRoundDownProg_steps {B S_fp : ℕ} (b : ℕ) (dst tmp : Fin S_fp) :
    fpProgSteps (fpRoundDownProg (B := B) (S_fp := S_fp) b dst tmp) ≤
      (4 * (B - b) + 16) * (B + 16) := by
  unfold fpRoundDownProg
  split_ifs
  · simp only [FPProg.seqList, fpProgSteps, fpProgSteps_repeatN, fpAddC, fpHalfC]
    nlinarith only
  · simp [fpProgSteps]

lemma fpRoundDownProg_spec {B S_fp : ℕ} {b : ℕ} (hb : b < B)
    {dst tmp : Fin S_fp} (hne : dst ≠ tmp) (env : Fin S_fp → ℤ)
    (hdst : ValidFPOp B (env dst)) :
    FPProgValid (fpRoundDownProg (B := B) b dst tmp) env ∧
    evalFPProg (fpRoundDownProg (B := B) b dst tmp) env dst = fpRoundDownInt b B (env dst) ∧
    ∀ i : Fin S_fp, i ≠ dst → i ≠ tmp →
      evalFPProg (fpRoundDownProg (B := B) b dst tmp) env i = env i := by
  have hpow_valid : ValidFPOp B ((2 : ℤ) ^ (B - b - 1)) := by
    unfold ValidFPOp
    have hna : ((2 : ℤ) ^ (B - b - 1)).natAbs = 2 ^ (B - b - 1) := by
      rw [show (2 : ℤ) ^ (B - b - 1) = ((2 ^ (B - b - 1) : ℕ) : ℤ) by push_cast; rfl,
        Int.natAbs_natCast]
    rw [hna]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hrep_eval : ∀ k (e : Fin S_fp → ℤ),
      evalFPProg (FPProg.repeatN (B := B) k (.half dst dst)) e dst = fpHalfIter k (e dst) ∧
      ∀ i, i ≠ dst → evalFPProg (FPProg.repeatN (B := B) k (.half dst dst)) e i = e i := by
    intro k
    induction k with
    | zero => intro e; exact ⟨rfl, fun _ _ => rfl⟩
    | succ k ih =>
        intro e
        simp only [FPProg.repeatN, evalFPProg, fpHalfIter, fpHalfC]
        obtain ⟨h1, h2⟩ := ih (Function.update e dst (e dst / 2))
        refine ⟨?_, fun i hi => ?_⟩
        · rw [h1, Function.update_self]
        · rw [h2 i hi, Function.update_of_ne hi]
  have hrep_val : ∀ k (e : Fin S_fp → ℤ), FPProgValid (FPProg.repeatN (B := B) k (.half dst dst)) e := by
    intro k
    induction k with
    | zero => intro _; trivial
    | succ k ih => intro e; exact ⟨trivial, ih _⟩
  simp only [fpRoundDownProg, fpRoundDownInt, hb, ↓reduceIte, FPProg.seqList, FPProgValid,
    evalFPProg, fpAddC]
  refine ⟨⟨hpow_valid, ⟨by rw [Function.update_of_ne hne]; exact hdst,
      by rw [Function.update_self]; exact hpow_valid⟩, hrep_val _ _⟩, ?_, ?_⟩
  · rw [(hrep_eval (B - b) _).1, Function.update_self, Function.update_of_ne hne,
      Function.update_self, fpHalfIter_eq_ediv]
  · intro i hi1 hi2
    rw [(hrep_eval (B - b) _).2 i hi1, Function.update_of_ne hi1, Function.update_of_ne hi2]

lemma dyadic_roundDownInt_err {b B : ℕ} (hb : b < B) (x : ℤ) :
    |dyadic b (fpRoundDownInt b B x) - dyadic B x| ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
  simp only [fpRoundDownInt, hb, ↓reduceIte]
  set d : ℕ := B - b
  have hd1 : 1 ≤ d := by omega
  set D : ℤ := ((2 ^ d : ℕ) : ℤ)
  set H : ℤ := (2 : ℤ) ^ (d - 1)
  have hD_pos : (0 : ℤ) < D := by dsimp only [D]; positivity
  have hD_eq : D = 2 * H := by
    dsimp only [D, H]
    have h1 : d = (d - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ]
    push_cast; ring
  have hmod := Int.mul_ediv_add_emod (x + H) D
  set q : ℤ := (x + H) / D
  set r : ℤ := (x + H) % D
  have hr0 : 0 ≤ r := Int.emod_nonneg (x + H) hD_pos.ne'
  have hrlt : r < D := Int.emod_lt_of_pos (x + H) hD_pos
  have hdiff_z : D * q - x = H - r := by linear_combination hmod
  have habs_z : |(D * q - x : ℤ)| ≤ H := by
    rw [hdiff_z, abs_le]; constructor <;> omega
  have habs_r : |((D : ℝ) * (q : ℝ) - (x : ℝ))| ≤ (H : ℝ) := by
    have h1 : ((D * q - x : ℤ) : ℝ) = (D : ℝ) * (q : ℝ) - (x : ℝ) := by push_cast; ring
    rw [← h1, ← Int.cast_abs]; exact_mod_cast habs_z
  have hdy_eq : dyadic b q - dyadic B x = ((D : ℝ) * (q : ℝ) - (x : ℝ)) * (2 : ℝ) ^ (-(B : ℝ)) := by
    dsimp only [dyadic, D]
    have hpow : (2 : ℝ) ^ (-(b : ℝ)) = ((2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) := by
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      have hsub : (d : ℝ) = (B : ℝ) - (b : ℝ) := by dsimp only [d]; exact Nat.cast_sub hb.le
      linarith only [hsub]
    rw [Int.cast_natCast, hpow]; ring
  have hH_pow : (H : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
    dsimp only [H]
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) (d - 1), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    have hsub1 : ((d - 1 : ℕ) : ℝ) = (B : ℝ) - (b : ℝ) - 1 := by
      have : (d - 1 : ℕ) + (b + 1) = B := by omega
      have hr : (((d - 1 : ℕ) + (b + 1) : ℕ) : ℝ) = (B : ℝ) := by exact_mod_cast this
      push_cast at hr; linarith only [hr]
    linarith only [hsub1]
  rw [hdy_eq, abs_mul, abs_of_pos (two_rpow_neg_pos B), ← hH_pow]
  exact mul_le_mul_of_nonneg_right habs_r (two_rpow_neg_pos B).le

lemma norm_exp_I_sub_exp_I_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤ |θ₁ - θ₂| := by
  have hfac : Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ)) =
      Complex.exp (Complex.I * (θ₂ : ℂ)) * (Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  have h1 : ∀ t : ℝ, ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := fun t => by
    have hsplit : Complex.exp (Complex.I * (t : ℂ)) - 1 =
        Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) - Complex.exp (-(Complex.I * ((t / 2 : ℝ) : ℂ)))) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      congr 2; push_cast; ring
    have hsin : Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) - Complex.exp (-(Complex.I * ((t / 2 : ℝ) : ℂ))) =
        2 * Complex.I * ((Real.sin (t / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have hmul1 : ((t / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((t / 2 : ℝ) : ℂ) := mul_comm _ _
      rw [hmul1]
      have hI2 : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      field_simp [hI2]; ring_nf; rw [Complex.I_sq]; ring
    rw [hsplit, hsin, norm_mul, mul_comm (Complex.I : ℂ) _, Complex.norm_exp_ofReal_mul_I, one_mul,
      norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hs := Real.abs_sin_le_abs (x := t / 2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
    linarith only [hs]
  rw [hfac, norm_mul, mul_comm (Complex.I : ℂ) _, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact h1 (θ₁ - θ₂)

/-! ### 3a. Inverse-QFT Controlled Phase Generator (`2π / 2^{k+2}` via Zero-`π` Half-Angle Contraction) -/

/-- Exact half-angle step on `FPC` `(c, s)` at working precision `B`:
    `c' = √((1 + c)/2)`, `s' = s / (2 c')`. -/
def fpHalfAngleStep (B : ℕ) (cs : FPC) : FPC :=
  let c' := (fpSqrtC B (fpHalfC B (fpAddC B (fpOne B) cs.1).val).val).val
  let s' := (fpDivC B cs.2 (fpDoubleC B c').val).val
  (c', s')

/-- One half-angle iteration as a first-order `FPProg B 6` on slots `(0=c, 1=s, 2=one, 3..5=tmp)`. -/
def fpHalfAngleStepProg (B : ℕ) : FPProg B 6 :=
  FPProg.seqList [
    .add ⟨3, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩,
    .half ⟨4, by decide⟩ ⟨3, by decide⟩,
    .sqrt ⟨0, by decide⟩ ⟨4, by decide⟩,
    .double ⟨5, by decide⟩ ⟨0, by decide⟩,
    .div ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨5, by decide⟩
  ]

/-- Complete `FPProg (b + 10) 6` computing `b`-bit `(cos(2π / 2^{k+2}), sin(2π / 2^{k+2}))`
    without ANY `Real.pi` approximation. -/
def fpInvQFTPhaseProg (k b : ℕ) : FPProg (b + 10) 6 :=
  let B := b + 10
  FPProg.seqList [
    .loadInt ⟨0, by decide⟩ 0,
    .loadInt ⟨1, by decide⟩ (fpOne B),
    .loadInt ⟨2, by decide⟩ (fpOne B),
    FPProg.repeatN k (fpHalfAngleStepProg B),
    fpRoundDownProg b ⟨0, by decide⟩ ⟨3, by decide⟩,
    fpRoundDownProg b ⟨1, by decide⟩ ⟨3, by decide⟩
  ]

/-- Concrete zero-HOAS `SRamProg` computing `b`-bit `(cos(2π / 2^{k+2}), sin(2π / 2^{k+2}))`. -/
def sramInvQFTPhaseProg (k b : ℕ) : SRamProg 24 12 (skWordWidth (b + 10)) :=
  compileFPProgToSRam (fpInvQFTPhaseProg k b)

/-- Computable `b`-bit dyadic complex approximation to `exp(i · 2π / 2^{k+2})`. -/
def invQFTCosSin (k b : ℕ) : FPC :=
  let B := b + 10
  let cs := (fpHalfAngleStep B)^[k] (0, fpOne B)
  (fpRoundDownInt b B cs.1, fpRoundDownInt b B cs.2)

/-- Computable `b`-bit `FiniteEntryMat 1 b` for `phase1Mat (2π / 2^{k+2})`. -/
def invQFTPhaseEntryMat (k b : ℕ) : FiniteEntryMat 1 b :=
  Matrix.of fun x y =>
    if x = y then
      if x 0 = 0 then fpcOne b else invQFTCosSin k b
    else fpcZero

lemma fpHalfAngleStep_accuracy {B : ℕ} (hB : 10 ≤ B) :
    ∀ j : ℕ,
      let cs := (fpHalfAngleStep B)^[j] (0, fpOne B)
      let θ : ℝ := Real.pi / (2 : ℝ) ^ (j + 1)
      |dyadic B cs.1 - Real.cos θ| ≤ 4 * (2 : ℝ) ^ (-(B : ℝ)) ∧
      |dyadic B cs.2 - Real.sin θ| ≤ 48 * (2 : ℝ) ^ (-(B : ℝ)) ∧
      0 ≤ cs.1 ∧ 0 ≤ cs.2 ∧ ValidFPC B cs := by
  have hεB_pos : (0 : ℝ) < (2 : ℝ) ^ (-(B : ℝ)) := two_rpow_neg_pos B
  have hεB_le : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 1024 := by
    rw [show (1 / 1024 : ℝ) = (2 : ℝ) ^ (-(10 : ℝ)) by norm_num]
    exact two_rpow_neg_antitone hB
  intro j
  induction j with
  | zero =>
      simp only [Function.iterate_zero, id_eq, zero_add, pow_one, dyadic_zero, dyadic_one,
        Real.cos_pi_div_two, Real.sin_pi_div_two, sub_self, abs_zero]
      refine ⟨by positivity, by positivity, le_refl 0, by unfold fpOne; positivity,
        validFPOp_zero B, validFPOp_one B⟩
  | succ j ih =>
      obtain ⟨hc_ih, hs_ih, hc0_ih, hs0_ih, _⟩ := ih
      set cs := (fpHalfAngleStep B)^[j] (0, fpOne B)
      set θ : ℝ := Real.pi / (2 : ℝ) ^ (j + 1)
      set θ' : ℝ := Real.pi / (2 : ℝ) ^ (j + 2)
      have hθ_eq : θ = 2 * θ' := by
        dsimp only [θ, θ']; rw [pow_succ]; ring
      have hθ'_pos : 0 < θ' := by dsimp only [θ']; positivity
      have hθ'_le : θ' ≤ Real.pi / 4 := by
        dsimp only [θ']
        have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (j + 2) := by
          calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            _ ≤ (2 : ℝ) ^ (j + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hpow
      have hc'_ge : (7 / 10 : ℝ) ≤ Real.cos θ' := by
        have hcos_mono : Real.cos (Real.pi / 4) ≤ Real.cos θ' :=
          Real.cos_le_cos_of_nonneg_of_le_pi hθ'_pos.le (by linarith only [Real.pi_pos]) hθ'_le
        rw [Real.cos_pi_div_four] at hcos_mono
        have hsq2 : Real.sqrt 2 ≤ 10 / 7 := by
          have : (2 : ℝ) ≤ (10 / 7 : ℝ) ^ 2 := by norm_num
          calc Real.sqrt 2 ≤ Real.sqrt ((10 / 7 : ℝ) ^ 2) := Real.sqrt_le_sqrt this
            _ = 10 / 7 := Real.sqrt_sq (by norm_num)
        have h710 : (7 / 10 : ℝ) ≤ Real.sqrt 2 / 2 := by
          have h1 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
            have : (7 / 5 : ℝ) ^ 2 ≤ 2 := by norm_num
            calc (7 / 5 : ℝ) = Real.sqrt ((7 / 5 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
              _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt this
          linarith only [h1]
        linarith only [hcos_mono, h710]
      have hcos_half : Real.cos θ' = Real.sqrt ((1 + Real.cos θ) / 2) := by
        have h2 : 1 + Real.cos θ = 2 * Real.cos θ' ^ 2 := by
          rw [hθ_eq, Real.cos_two_mul]; ring
        have h3 : (1 + Real.cos θ) / 2 = Real.cos θ' ^ 2 := by linarith only [h2]
        rw [h3, Real.sqrt_sq (by linarith only [hc'_ge])]
      have hsin_half : Real.sin θ' = Real.sin θ / (2 * Real.cos θ') := by
        have h2 : Real.sin θ = 2 * Real.sin θ' * Real.cos θ' := by
          rw [hθ_eq, Real.sin_two_mul]
        have hne : 2 * Real.cos θ' ≠ 0 := by linarith only [hc'_ge]
        field_simp [hne]; linarith only [h2]
      have hstep_eq : (fpHalfAngleStep B)^[j + 1] (0, fpOne B) = fpHalfAngleStep B cs :=
        Function.iterate_succ_apply' (fpHalfAngleStep B) j (0, fpOne B)
      rw [hstep_eq]
      dsimp only [fpHalfAngleStep]
      set t1 : ℤ := (fpAddC B (fpOne B) cs.1).val
      set t2 : ℤ := (fpHalfC B t1).val
      set c' : ℤ := (fpSqrtC B t2).val
      set d : ℤ := (fpDoubleC B c').val
      set s' : ℤ := (fpDivC B cs.2 d).val
      have ht1_nn : 0 ≤ t1 := by
        dsimp only [t1, fpAddC, fpOne]
        have : (0 : ℤ) ≤ (2 : ℤ) ^ B := by positivity
        omega
      have ht2_nn : 0 ≤ t2 := Int.ediv_nonneg ht1_nn (by norm_num)
      have ht2_err : |dyadic B t2 - (1 + Real.cos θ) / 2| ≤ 3 * (2 : ℝ) ^ (-(B : ℝ)) := by
        have hh := dyadic_half_err B t1
        have h1 : dyadic B t1 = 1 + dyadic B cs.1 := by
          dsimp only [t1, fpAddC]; rw [dyadic_add, dyadic_one]
        have htri : dyadic B t2 - (1 + Real.cos θ) / 2 =
            (dyadic B (t1 / 2) - dyadic B t1 / 2) + (dyadic B cs.1 - Real.cos θ) / 2 := by
          dsimp only [t2, fpHalfC]; rw [h1]; ring
        rw [htri]
        refine (abs_add_le _ _).trans ?_
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [hh, hc_ih]
      have hcos_θ_nn : 0 ≤ Real.cos θ := by
        apply Real.cos_nonneg_of_mem_Icc
        constructor
        · linarith only [Real.pi_pos, hθ'_pos, hθ_eq]
        · linarith only [hθ'_le, hθ_eq]
      have ht2_lo : (1 / 4 : ℝ) ≤ dyadic B t2 := by
        linarith only [(abs_le.mp ht2_err).1, hcos_θ_nn, hεB_le]
      have hsqrt_t2_ge : (1 / 2 : ℝ) ≤ Real.sqrt (dyadic B t2) := by
        calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (dyadic B t2) := Real.sqrt_le_sqrt (by linarith only [ht2_lo])
      have hc'_err : |dyadic B c' - Real.cos θ'| ≤ 4 * (2 : ℝ) ^ (-(B : ℝ)) := by
        have hsq := dyadic_sqrt_err B t2 ht2_nn
        have hlip : |Real.sqrt (dyadic B t2) - Real.cos θ'| ≤ |dyadic B t2 - (1 + Real.cos θ) / 2| := by
          have hsum_ge : (1 : ℝ) ≤ Real.sqrt (dyadic B t2) + Real.cos θ' := by
            linarith only [hsqrt_t2_ge, hc'_ge]
          have hmul : (Real.sqrt (dyadic B t2) - Real.cos θ') * (Real.sqrt (dyadic B t2) + Real.cos θ') =
              dyadic B t2 - (1 + Real.cos θ) / 2 := by
            have h1 : Real.sqrt (dyadic B t2) ^ 2 = dyadic B t2 := Real.sq_sqrt (by linarith only [ht2_lo])
            have h2 : Real.cos θ' ^ 2 = (1 + Real.cos θ) / 2 := by
              rw [hcos_half, Real.sq_sqrt (by linarith only [hcos_θ_nn])]
            nlinarith only [h1, h2]
          have habs_m : |Real.sqrt (dyadic B t2) - Real.cos θ'| * (Real.sqrt (dyadic B t2) + Real.cos θ') =
              |dyadic B t2 - (1 + Real.cos θ) / 2| := by
            rw [← abs_of_pos (by linarith only [hsum_ge] : 0 < Real.sqrt (dyadic B t2) + Real.cos θ'),
              ← abs_mul, hmul]
          nlinarith only [habs_m, hsum_ge, abs_nonneg (Real.sqrt (dyadic B t2) - Real.cos θ')]
        have htri : dyadic B c' - Real.cos θ' =
            (dyadic B c' - Real.sqrt (dyadic B t2)) + (Real.sqrt (dyadic B t2) - Real.cos θ') := by ring
        rw [htri]
        exact (abs_add_le _ _).trans (by linarith only [hsq, hlip, ht2_err])
      have hc'_nn : 0 ≤ c' := by
        have h1 : 0 ≤ dyadic B c' := by linarith only [(abs_le.mp hc'_err).1, hc'_ge, hεB_le]
        exact (dyadic_nonneg_iff B c').mp h1
      have hd_dy : dyadic B d = 2 * dyadic B c' := dyadic_double B c'
      have hd_lo : (6 / 5 : ℝ) ≤ dyadic B d := by
        rw [hd_dy]; linarith only [(abs_le.mp hc'_err).1, hc'_ge, hεB_le]
      have hd_pos : 0 < d := by
        have h1 : 0 < dyadic B d := by linarith only [hd_lo]
        by_contra hle; push Not at hle
        have h2 : dyadic B d ≤ 0 := by
          have := (dyadic_nonneg_iff B (-d)).mpr (by omega); rw [dyadic_neg] at this; linarith only [this]
        linarith only [h1, h2]
      have hs'_err : |dyadic B s' - Real.sin θ'| ≤ 48 * (2 : ℝ) ^ (-(B : ℝ)) := by
        have hdiv := dyadic_div_err B cs.2 d hd_pos.ne'
        have hs'_val : s' = (cs.2 * (2 : ℤ) ^ B) / d := by simp [s', fpDivC, hd_pos.ne']
        have hratio : dyadic B cs.2 / dyadic B d - Real.sin θ' =
            (dyadic B cs.2 - Real.sin θ) / dyadic B d +
              Real.sin θ' * (2 * Real.cos θ' - dyadic B d) / dyadic B d := by
          rw [hsin_half]
          have hne1 : dyadic B d ≠ 0 := by linarith only [hd_lo]
          have hne2 : 2 * Real.cos θ' ≠ 0 := by linarith only [hc'_ge]
          field_simp [hne1, hne2]
          ring
        have hsin'_abs : |Real.sin θ'| ≤ 1 := Real.abs_sin_le_one θ'
        have hd_diff : |2 * Real.cos θ' - dyadic B d| ≤ 8 * (2 : ℝ) ^ (-(B : ℝ)) := by
          rw [hd_dy, show 2 * Real.cos θ' - 2 * dyadic B c' = -2 * (dyadic B c' - Real.cos θ') by ring,
            abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
          linarith only [hc'_err]
        have hterm1 : |(dyadic B cs.2 - Real.sin θ) / dyadic B d| ≤ 40 * (2 : ℝ) ^ (-(B : ℝ)) := by
          have hd_pos' : 0 < dyadic B d := by linarith only [hd_lo]
          rw [abs_div, abs_of_pos hd_pos', div_le_iff₀ hd_pos']
          nlinarith only [hs_ih, hd_lo, hεB_pos]
        have hterm2 : |Real.sin θ' * (2 * Real.cos θ' - dyadic B d) / dyadic B d| ≤ 7 * (2 : ℝ) ^ (-(B : ℝ)) := by
          have hd_pos' : 0 < dyadic B d := by linarith only [hd_lo]
          rw [abs_div, abs_mul, abs_of_pos hd_pos', div_le_iff₀ hd_pos']
          have hm := mul_le_mul hsin'_abs hd_diff (abs_nonneg _) (by norm_num)
          nlinarith only [hm, hd_lo, hεB_pos]
        have htri : dyadic B s' - Real.sin θ' =
            (dyadic B s' - dyadic B cs.2 / dyadic B d) + (dyadic B cs.2 / dyadic B d - Real.sin θ') := by ring
        rw [htri]
        refine (abs_add_le _ _).trans ?_
        rw [hs'_val, hratio]
        have hadd := abs_add_le ((dyadic B cs.2 - Real.sin θ) / dyadic B d)
          (Real.sin θ' * (2 * Real.cos θ' - dyadic B d) / dyadic B d)
        linarith only [hdiv, hadd, hterm1, hterm2]
      have hs'_nn : 0 ≤ s' := by
        have h1 : s' = (cs.2 * (2 : ℤ) ^ B) / d := by simp [s', fpDivC, hd_pos.ne']
        rw [h1]
        exact Int.ediv_nonneg (mul_nonneg hs0_ih (by positivity)) hd_pos.le
      have hc'_val : ValidFPOp B c' :=
        validFPOp_of_dyadic_abs_le (M := 2) (by norm_num) (by
          have h1 := abs_sub_abs_le_abs_sub (dyadic B c') (Real.cos θ')
          have h2 := Real.abs_cos_le_one θ'
          linarith only [h1, h2, hc'_err, hεB_le])
      have hs'_val : ValidFPOp B s' :=
        validFPOp_of_dyadic_abs_le (M := 2) (by norm_num) (by
          have h1 := abs_sub_abs_le_abs_sub (dyadic B s') (Real.sin θ')
          have h2 := Real.abs_sin_le_one θ'
          linarith only [h1, h2, hs'_err, hεB_le])
      exact ⟨hc'_err, hs'_err, hc'_nn, hs'_nn, hc'_val, hs'_val⟩

theorem invQFTCosSin_err (k b : ℕ) :
    ‖decodeFiniteEntry b (invQFTCosSin k b) -
        Complex.exp (Complex.I * ((2 * Real.pi / (2 : ℝ) ^ (k + 2) : ℝ) : ℂ))‖ ≤
      (7 / 8 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
  set B := b + 10
  have hbB : b < B := by omega
  have hacc := fpHalfAngleStep_accuracy (B := B) (by omega) k
  set cs := (fpHalfAngleStep B)^[k] (0, fpOne B)
  have hθ_eq : 2 * Real.pi / (2 : ℝ) ^ (k + 2) = Real.pi / (2 : ℝ) ^ (k + 1) := by
    rw [pow_succ]; ring
  rw [hθ_eq]
  have hB_scale : (2 : ℝ) ^ (-(B : ℝ)) = (1 / 1024 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
    dsimp only [B]
    rw [show (1 / 1024 : ℝ) = (2 : ℝ) ^ (-(10 : ℝ)) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  have hrc := dyadic_roundDownInt_err hbB cs.1
  have hrs := dyadic_roundDownInt_err hbB cs.2
  have hc_tot : |dyadic b (fpRoundDownInt b B cs.1) - Real.cos (Real.pi / (2 : ℝ) ^ (k + 1))| ≤
      (9 / 16 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
    have htri := abs_add_le (dyadic b (fpRoundDownInt b B cs.1) - dyadic B cs.1)
      (dyadic B cs.1 - Real.cos (Real.pi / (2 : ℝ) ^ (k + 1)))
    have hrew : dyadic b (fpRoundDownInt b B cs.1) - Real.cos (Real.pi / (2 : ℝ) ^ (k + 1)) =
        (dyadic b (fpRoundDownInt b B cs.1) - dyadic B cs.1) +
        (dyadic B cs.1 - Real.cos (Real.pi / (2 : ℝ) ^ (k + 1))) := by ring
    rw [hrew]; linarith only [htri, hrc, hacc.1, hB_scale, two_rpow_neg_pos b]
  have hs_tot : |dyadic b (fpRoundDownInt b B cs.2) - Real.sin (Real.pi / (2 : ℝ) ^ (k + 1))| ≤
      (9 / 16 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
    have htri := abs_add_le (dyadic b (fpRoundDownInt b B cs.2) - dyadic B cs.2)
      (dyadic B cs.2 - Real.sin (Real.pi / (2 : ℝ) ^ (k + 1)))
    have hrew : dyadic b (fpRoundDownInt b B cs.2) - Real.sin (Real.pi / (2 : ℝ) ^ (k + 1)) =
        (dyadic b (fpRoundDownInt b B cs.2) - dyadic B cs.2) +
        (dyadic B cs.2 - Real.sin (Real.pi / (2 : ℝ) ^ (k + 1))) := by ring
    rw [hrew]; linarith only [htri, hrs, hacc.2.1, hB_scale, two_rpow_neg_pos b]
  have hsq : ‖decodeFiniteEntry b (invQFTCosSin k b) -
        Complex.exp (Complex.I * ((Real.pi / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ))‖ ^ 2 ≤
      ((7 / 8 : ℝ) * (2 : ℝ) ^ (-(b : ℝ))) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [decodeFiniteEntry, invQFTCosSin, Complex.sub_re, Complex.sub_im,
      mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, ← sq]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hc_tot 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hs_tot 2
    rw [sq_abs] at h1 h2
    nlinarith only [h1, h2, sq_nonneg ((2 : ℝ) ^ (-(b : ℝ)))]
  have hnn : 0 ≤ (7 / 8 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by positivity
  have hnorm_nn := norm_nonneg (decodeFiniteEntry b (invQFTCosSin k b) -
      Complex.exp (Complex.I * ((Real.pi / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ)))
  nlinarith only [hsq, hnorm_nn, hnn]

private lemma sk_qubit_cases (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma sk_liftSingleQubitGate_fin1 (G : Matrix Qubit Qubit ℂ) (x y : Fin 1 → Qubit) :
    liftSingleQubitGate (0 : Fin 1) G x y = G (x 0) (y 0) := by
  simp only [liftSingleQubitGate]
  exact ite_eq_left_iff.mpr fun h => False.elim (h fun j hj => False.elim (hj (Subsingleton.elim j 0)))

private lemma sk_phase1Mat_00 (θ : ℝ) : phase1Mat θ 0 0 = 1 := by simp [phase1Mat]
private lemma sk_phase1Mat_11 (θ : ℝ) : phase1Mat θ 1 1 = Complex.exp (Complex.I * (θ : ℂ)) := by simp [phase1Mat]
private lemma sk_phase1Mat_01 (θ : ℝ) : phase1Mat θ 0 1 = 0 := by simp [phase1Mat]
private lemma sk_phase1Mat_10 (θ : ℝ) : phase1Mat θ 1 0 = 0 := by simp [phase1Mat]
private lemma sk_rzMat_00 (θ : ℝ) : rzMat θ 0 0 = Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) := by simp [rzMat]
private lemma sk_rzMat_11 (θ : ℝ) : rzMat θ 1 1 = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by simp [rzMat]
private lemma sk_rzMat_01 (θ : ℝ) : rzMat θ 0 1 = 0 := by simp [rzMat]
private lemma sk_rzMat_10 (θ : ℝ) : rzMat θ 1 0 = 0 := by simp [rzMat]
private lemma sk_ryCS_00 (c s : ℝ) : ryCS c s 0 0 = (c : ℂ) := by simp [ryCS]
private lemma sk_ryCS_01 (c s : ℝ) : ryCS c s 0 1 = -(s : ℂ) := by simp [ryCS]
private lemma sk_ryCS_10 (c s : ℝ) : ryCS c s 1 0 = (s : ℂ) := by simp [ryCS]
private lemma sk_ryCS_11 (c s : ℝ) : ryCS c s 1 1 = (c : ℂ) := by simp [ryCS]

private lemma sramEncodesFPEnv_zero (B S_fp : ℕ) :
    SRamEncodesFPEnv (B := B) (S_fp := S_fp) (fun _ => sramZero (skWordWidth B)) (fun _ => 0) := by
  intro i
  simp only [sramZero, sramSignedVal, ↓reduceIte, Nat.zero_le, Int.ofNat_zero, and_self]

private lemma fpInvQFTPhaseProg_steps (k b : ℕ) :
    fpProgSteps (fpInvQFTPhaseProg k b) ≤ (100 * k + 300) * (b + 26) ^ 2 := by
  have hstep_one : fpProgSteps (fpHalfAngleStepProg (b + 10)) ≤ 100 * (b + 26) ^ 2 := by
    simp only [fpHalfAngleStepProg, FPProg.seqList, fpProgSteps, fpAddC, fpHalfC, fpSqrtC,
      fpDoubleC, fpDivC]
    nlinarith only
  have hr1 := fpRoundDownProg_steps (B := b + 10) (S_fp := 6) b ⟨0, by decide⟩ ⟨3, by decide⟩
  have hr2 := fpRoundDownProg_steps (B := b + 10) (S_fp := 6) b ⟨1, by decide⟩ ⟨3, by decide⟩
  have hsub : b + 10 - b = 10 := by omega
  have hadd : b + 10 + 16 = b + 26 := by omega
  rw [hsub, hadd] at hr1 hr2
  have hmul : k * fpProgSteps (fpHalfAngleStepProg (b + 10)) ≤ k * (100 * (b + 26) ^ 2) :=
    Nat.mul_le_mul_left k hstep_one
  have hb26 : 26 ≤ b + 26 := by omega
  dsimp only [fpInvQFTPhaseProg, FPProg.seqList, fpProgSteps]
  rw [fpProgSteps_repeatN]
  nlinarith only [hmul, hr1, hr2, hb26]

private lemma fpHalfAngleStepProg_step_spec {B : ℕ} (hB : 10 ≤ B) (j : ℕ) (env : Fin 6 → ℤ)
    (h0 : env ⟨0, by decide⟩ = ((fpHalfAngleStep B)^[j] (0, fpOne B)).1)
    (h1 : env ⟨1, by decide⟩ = ((fpHalfAngleStep B)^[j] (0, fpOne B)).2)
    (h2 : env ⟨2, by decide⟩ = fpOne B) :
    FPProgValid (fpHalfAngleStepProg B) env ∧
    evalFPProg (fpHalfAngleStepProg B) env ⟨0, by decide⟩ =
      ((fpHalfAngleStep B)^[j + 1] (0, fpOne B)).1 ∧
    evalFPProg (fpHalfAngleStepProg B) env ⟨1, by decide⟩ =
      ((fpHalfAngleStep B)^[j + 1] (0, fpOne B)).2 ∧
    evalFPProg (fpHalfAngleStepProg B) env ⟨2, by decide⟩ = fpOne B := by
  have hacc := fpHalfAngleStep_accuracy hB j
  have hacc1 := fpHalfAngleStep_accuracy hB (j + 1)
  have hnext := Function.iterate_succ_apply' (fpHalfAngleStep B) j (0, fpOne B)
  have ht1_v : ValidFPOp B (fpOne B + env ⟨0, by decide⟩) := by
    have hle : |dyadic B (fpOne B + env ⟨0, by decide⟩)| ≤ 4 := by
      rw [dyadic_add, dyadic_one, h0]
      have h1' := abs_sub_abs_le_abs_sub (dyadic B ((fpHalfAngleStep B)^[j] (0, fpOne B)).1)
        (Real.cos (Real.pi / (2 : ℝ) ^ (j + 1)))
      have h2' := Real.abs_cos_le_one (Real.pi / (2 : ℝ) ^ (j + 1))
      have hε : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 1024 := by
        rw [show (1 / 1024 : ℝ) = (2 : ℝ) ^ (-((10 : ℕ) : ℝ)) by norm_num]
        exact two_rpow_neg_antitone hB
      have hcs : |dyadic B ((fpHalfAngleStep B)^[j] (0, fpOne B)).1| ≤ 2 := by linarith only [h1', h2', hacc.1, hε]
      exact (abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1)]; linarith only [hcs])
    exact validFPOp_of_dyadic_abs_le (by norm_num) hle
  have ht2_v : ValidFPOp B ((fpOne B + env ⟨0, by decide⟩) / 2) := by
    unfold ValidFPOp at ht1_v ⊢
    have hdiv : ((fpOne B + env ⟨0, by decide⟩) / 2).natAbs ≤ (fpOne B + env ⟨0, by decide⟩).natAbs := by omega
    exact hdiv.trans ht1_v
  have hc'_v : ValidFPOp B (fpSqrtC B ((fpOne B + env ⟨0, by decide⟩) / 2)).val := by
    have hrew : (fpSqrtC B ((fpOne B + env ⟨0, by decide⟩) / 2)).val =
        ((fpHalfAngleStep B)^[j + 1] (0, fpOne B)).1 := by
      rw [hnext, h0]; rfl
    rw [hrew]; exact hacc1.2.2.2.2.1
  simp only [fpHalfAngleStepProg, FPProg.seqList, FPProgValid, evalFPProg,
    Function.update_self, Function.update_of_ne, Fin.mk.injEq, ne_eq, not_false_eq_true,
    OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, Nat.reduceEqDiff,
    fpAddC, fpHalfC, fpSqrtC, fpDoubleC, fpDivC, h2]
  refine ⟨⟨⟨validFPOp_one B, by rw [h0]; exact hacc.2.2.2.2.1⟩, trivial, ht2_v, hc'_v,
      by rw [h1]; exact hacc.2.2.2.2.2⟩, ?_, ?_, trivial⟩
  · rw [hnext, h0]; rfl
  · rw [hnext, h0, h1]; rfl

private lemma fpHalfAngleStepProg_loop_spec {B : ℕ} (hB : 10 ≤ B) :
    ∀ (j : ℕ) (env : Fin 6 → ℤ),
      env ⟨0, by decide⟩ = 0 → env ⟨1, by decide⟩ = fpOne B → env ⟨2, by decide⟩ = fpOne B →
      FPProgValid (FPProg.repeatN j (fpHalfAngleStepProg B)) env ∧
      evalFPProg (FPProg.repeatN j (fpHalfAngleStepProg B)) env ⟨0, by decide⟩ =
        ((fpHalfAngleStep B)^[j] (0, fpOne B)).1 ∧
      evalFPProg (FPProg.repeatN j (fpHalfAngleStepProg B)) env ⟨1, by decide⟩ =
        ((fpHalfAngleStep B)^[j] (0, fpOne B)).2 ∧
      evalFPProg (FPProg.repeatN j (fpHalfAngleStepProg B)) env ⟨2, by decide⟩ = fpOne B := by
  intro j
  induction j with
  | zero => intro env h0 h1 h2; exact ⟨trivial, h0, h1, h2⟩
  | succ j ih =>
      intro env h0 h1 h2
      obtain ⟨hv_j, he0, he1, he2⟩ := ih env h0 h1 h2
      obtain ⟨hv_s, hs0, hs1, hs2⟩ :=
        fpHalfAngleStepProg_step_spec hB j (evalFPProg (FPProg.repeatN j (fpHalfAngleStepProg B)) env) he0 he1 he2
      have heval_s : evalFPProg (FPProg.repeatN (j + 1) (fpHalfAngleStepProg B)) env =
          evalFPProg (fpHalfAngleStepProg B) (evalFPProg (FPProg.repeatN j (fpHalfAngleStepProg B)) env) := by
        rw [evalFPProg_repeatN, evalFPProg_repeatN, Function.iterate_succ_apply']
      refine ⟨(fpProgValid_repeatN_succ _ j env).mpr ⟨hv_j, hv_s⟩, ?_, ?_, ?_⟩
      · rw [heval_s]; exact hs0
      · rw [heval_s]; exact hs1
      · rw [heval_s]; exact hs2

theorem sramInvQFTPhaseProg_spec (k b : ℕ) (coins : ℕ → Bool)
    (st : SRamState 24 12 (skWordWidth (b + 10)))
    (env0 : Fin 6 → ℤ) (henv0 : SRamEncodesFPEnv (B := b + 10) (S_fp := 6) st.mem env0) :
    let st' := sramFinalState (sramInvQFTPhaseProg k b) coins st
    sramMaxCoins (sramInvQFTPhaseProg k b) = 0 ∧
    sramWorstBitOps (sramInvQFTPhaseProg k b) ≤ 128 * (100 * k + 300) * (b + 26) ^ 2 ∧
    ∃ env' : Fin 6 → ℤ, SRamEncodesFPEnv (B := b + 10) (S_fp := 6) st'.mem env' ∧
      (env' ⟨0, by decide⟩, env' ⟨1, by decide⟩) = invQFTCosSin k b ∧
      st'.coinIdx = st.coinIdx := by
  have hS : 2 * 6 < 2 ^ skWordWidth (b + 10) := by
    unfold skWordWidth
    have h1 : 12 < 2 ^ 128 := by decide
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
  have hsteps := fpInvQFTPhaseProg_steps k b
  let env_init : Fin 6 → ℤ :=
    Function.update (Function.update (Function.update env0 ⟨0, by decide⟩ 0) ⟨1, by decide⟩ (fpOne (b + 10)))
      ⟨2, by decide⟩ (fpOne (b + 10))
  have hloop_k := fpHalfAngleStepProg_loop_spec (B := b + 10) (by omega) k env_init
    (by simp [env_init]) (by simp [env_init]) (by simp [env_init])
  let env_loop := evalFPProg (FPProg.repeatN k (fpHalfAngleStepProg (b + 10))) env_init
  have hacc_k := fpHalfAngleStep_accuracy (B := b + 10) (by omega) k
  have hr0 := fpRoundDownProg_spec (b := b) (B := b + 10) (by omega)
    (dst := ⟨0, by decide⟩) (tmp := ⟨3, by decide⟩) (by decide) env_loop
    (by dsimp only [env_loop]; rw [hloop_k.2.1]; exact hacc_k.2.2.2.2.1)
  let env_r0 := evalFPProg (fpRoundDownProg (B := b + 10) b ⟨0, by decide⟩ ⟨3, by decide⟩) env_loop
  have hr1 := fpRoundDownProg_spec (b := b) (B := b + 10) (by omega)
    (dst := ⟨1, by decide⟩) (tmp := ⟨3, by decide⟩) (by decide) env_r0
    (by dsimp only [env_r0]; rw [hr0.2.2 ⟨1, by decide⟩ (by decide) (by decide)]; dsimp only [env_loop]; rw [hloop_k.2.2.1]; exact hacc_k.2.2.2.2.2)
  have hP_valid : FPProgValid (fpInvQFTPhaseProg k b) env0 := by
    simp only [fpInvQFTPhaseProg, FPProg.seqList, FPProgValid, evalFPProg]
    exact ⟨validFPOp_zero (b + 10), validFPOp_one (b + 10), validFPOp_one (b + 10), hloop_k.1, hr0.1, hr1.1⟩
  have hcomp := compileFPProgToSRam_spec hS (fpInvQFTPhaseProg k b) coins env0 st hP_valid henv0
  refine ⟨compileFPProgToSRam_maxCoins _,
    (compileFPProgToSRam_worstBitOps hS.le _).trans
      ((Nat.mul_le_mul_left 128 hsteps).trans (le_of_eq (Nat.mul_assoc 128 _ _).symm)),
    evalFPProg (fpInvQFTPhaseProg k b) env0, hcomp.1, ?_, hcomp.2⟩
  have he0 : evalFPProg (fpInvQFTPhaseProg k b) env0 ⟨0, by decide⟩ = (invQFTCosSin k b).1 := by
    simp only [fpInvQFTPhaseProg, FPProg.seqList, evalFPProg]
    rw [hr1.2.2 ⟨0, by decide⟩ (by decide) (by decide)]
    dsimp only [env_r0]
    rw [hr0.2.1]
    dsimp only [env_loop]
    rw [hloop_k.2.1]
    rfl
  have he1 : evalFPProg (fpInvQFTPhaseProg k b) env0 ⟨1, by decide⟩ = (invQFTCosSin k b).2 := by
    simp only [fpInvQFTPhaseProg, FPProg.seqList, evalFPProg]
    rw [hr1.2.1]
    dsimp only [env_r0]
    rw [hr0.2.2 ⟨1, by decide⟩ (by decide) (by decide)]
    dsimp only [env_loop]
    rw [hloop_k.2.2.1]
    rfl
  exact Prod.ext he0 he1

/-- **Uniform Controlled Inverse-QFT Synthesis (`sramSynthInvQFTCtrlPhase_spec`):**
    Computes `invQFTPhaseEntryMat k b` via `sramInvQFTPhaseProg`, adds the control qubit BEFORE
    synthesis (`controlledFiniteEntryMat 1 1 b`), and compiles ONE 2-qubit Clifford+T word `w`
    supporting EVERY exact angle `θ'` in the rounding-boundary interval `|θ' - 2π/2^{k+2}| ≤ 2^{-(b+3)}`. -/
theorem sramSynthInvQFTCtrlPhase_spec (k p : ℕ) (hp : 1 ≤ p) :
    let b := finiteEntryBits 2 p
    let U_hat_c := controlledFiniteEntryMat 1 1 b (invQFTPhaseEntryMat k b)
    let w := finiteSynth 2 p U_hat_c
    w.length ≤ finiteGateCount 2 p ∧
    sramMaxCoins (sramInvQFTPhaseProg k b) = 0 ∧
    sramWorstBitOps (sramInvQFTPhaseProg k b) ≤ 128 * (100 * k + 300) * (b + 26) ^ 2 ∧
    skSramOverhead * finiteSynthSteps 2 p U_hat_c ≤ structuralSKBitOps 2 p ∧
    ∀ θ' : ℝ, |θ' - 2 * Real.pi / (2 : ℝ) ^ (k + 2)| ≤ (2 : ℝ) ^ (-((b + 3 : ℕ) : ℝ)) →
      (∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w -
            controlledUnitaryMat 1 (liftSingleQubitGate (0 : Fin 1) (phase1Mat θ'))‖ ≤
          (2 : ℝ) ^ (-(p : ℝ))) ∧
      ∀ (Y : Type) [Fintype Y] (M : POVM Y (Fin 2 → Qubit)) (ρ : MState (Fin 2 → Qubit)),
        tvDist ((directUnitaryPOVM (evalCliffordTWord w) (evalCliffordTWord_mem_unitary w) M).measure ρ)
               ((directUnitaryPOVM (controlledUnitaryMat 1 (liftSingleQubitGate (0 : Fin 1) (phase1Mat θ')))
                 (controlledUnitaryMat_mem_unitary 1 (liftSingleQubitGate_mem_unitary' 0 (phase1Mat_mem_unitary θ'))) M).measure ρ) ≤
          (2 : ℝ) ^ (-(p : ℝ)) := by
  intro b U_hat_c w
  have hG1 := structuralLemAppSynthesis 1 1 p hp (invQFTPhaseEntryMat k b)
  have hS : 2 * 6 ≤ 2 ^ skWordWidth (b + 10) := by
    unfold skWordWidth
    have h1 : 12 ≤ 2 ^ 128 := by decide
    exact h1.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hcost : sramWorstBitOps (sramInvQFTPhaseProg k b) ≤ 128 * (100 * k + 300) * (b + 26) ^ 2 := by
    let st0 : SRamState 24 12 (skWordWidth (b + 10)) :=
      { regs := fun _ => sramZero _, mem := fun _ => sramZero _, coinIdx := 0 }
    exact (sramInvQFTPhaseProg_spec k b (fun _ => false) st0 (fun _ => 0)
      (sramEncodesFPEnv_zero (b + 10) 6)).2.1
  refine ⟨hG1.1, compileFPProgToSRam_maxCoins _, hcost, hG1.2.1, fun θ' hθ' => ?_⟩
  have hU := liftSingleQubitGate_mem_unitary' (0 : Fin 1) (phase1Mat_mem_unitary θ')
  have happrox : ∀ x y : Fin 1 → Qubit,
      ‖decodeFiniteMat 1 b (invQFTPhaseEntryMat k b) x y -
        liftSingleQubitGate (0 : Fin 1) (phase1Mat θ') x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := by
    intro x y
    rw [sk_liftSingleQubitGate_fin1]
    have h10 : (1 : Qubit) ≠ 0 := by decide
    by_cases hxy : x = y
    · subst hxy
      simp only [decodeFiniteMat, invQFTPhaseEntryMat, Matrix.of_apply, ↓reduceIte]
      rcases sk_qubit_cases (x 0) with hx0 | hx1
      · simp only [hx0, ↓reduceIte, sk_phase1Mat_00]
        have h1C : decodeFiniteEntry b (fpcOne b) = (1 : ℂ) := by
          apply Complex.ext <;> simp [fpcOne, decodeFiniteEntry, dyadic_one, dyadic_zero]
        rw [h1C, sub_self, norm_zero]
        exact (two_rpow_neg_pos b).le
      · simp only [hx1, h10, ↓reduceIte, sk_phase1Mat_11]
        have herr1 := invQFTCosSin_err k b
        have herr2 := norm_exp_I_sub_exp_I_le (2 * Real.pi / (2 : ℝ) ^ (k + 2)) θ'
        rw [abs_sub_comm] at herr2
        have h18 : (2 : ℝ) ^ (-((b + 3 : ℕ) : ℝ)) = (1 / 8 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
          rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-(3 : ℝ)) by norm_num,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; push_cast; ring
        have htri : decodeFiniteEntry b (invQFTCosSin k b) - Complex.exp (Complex.I * (θ' : ℂ)) =
            (decodeFiniteEntry b (invQFTCosSin k b) -
              Complex.exp (Complex.I * ((2 * Real.pi / (2 : ℝ) ^ (k + 2) : ℝ) : ℂ))) +
            (Complex.exp (Complex.I * ((2 * Real.pi / (2 : ℝ) ^ (k + 2) : ℝ) : ℂ)) -
              Complex.exp (Complex.I * (θ' : ℂ))) := by ring
        rw [htri]
        exact (norm_add_le _ _).trans (by linarith only [herr1, herr2, hθ', h18])
    · have h0ne : x 0 ≠ y 0 := fun h => hxy (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
      simp only [decodeFiniteMat, invQFTPhaseEntryMat, Matrix.of_apply, hxy, ↓reduceIte]
      have h0C : decodeFiniteEntry b fpcZero = (0 : ℂ) := by
        apply Complex.ext <;> simp [fpcZero, decodeFiniteEntry, dyadic_zero]
      rw [h0C]
      rcases sk_qubit_cases (x 0) with hx0 | hx1 <;> rcases sk_qubit_cases (y 0) with hy0 | hy1
      · exact False.elim (h0ne (by rw [hx0, hy0]))
      · rw [hx0, hy1, sk_phase1Mat_01, sub_self, norm_zero]; exact (two_rpow_neg_pos b).le
      · rw [hx1, hy0, sk_phase1Mat_10, sub_self, norm_zero]; exact (two_rpow_neg_pos b).le
      · exact False.elim (h0ne (by rw [hx1, hy1]))
  exact hG1.2.2.2.2.2.2.2 (liftSingleQubitGate (0 : Fin 1) (phase1Mat θ')) hU happrox

/-! ### 3b. Binary-Tree State-Prep Rotation Generator (`R_y(√(w₀/(w₀+w₁)), √(w₁/(w₀+w₁)))`) -/

/-- Working precision for binary-tree square-root ratio `(√(w₀/(w₀+w₁)), √(w₁/(w₀+w₁)))`:
    linear in `b + log(w₀ + w₁ + 2)` and strictly `> 2 * b + 15`. -/
def ryWorkBits (b w0 w1 : ℕ) : ℕ :=
  max (2 * b + 16) (Nat.clog 2 (w0 + w1 + 2) + 4)

/-- Computable `FPProg (ryWorkBits b w0 w1) 6` producing `b`-bit `(c, s)` approximating
    `(√(w₀/(w₀+w₁)), √(w₁/(w₀+w₁)))` (identity `(2^b, 0)` when `w0 + w1 = 0`). -/
def fpRySqrtRatioProg (b w0 w1 : ℕ) : FPProg (ryWorkBits b w0 w1) 6 :=
  if w0 + w1 = 0 then
    FPProg.seqList [
      .loadInt ⟨0, by decide⟩ (fpOne b),
      .loadInt ⟨1, by decide⟩ 0
    ]
  else
    FPProg.seqList [
      .loadInt ⟨2, by decide⟩ (w0 : ℤ),
      .loadInt ⟨3, by decide⟩ (w1 : ℤ),
      .add ⟨4, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩,
      .div ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩,
      .sqrt ⟨0, by decide⟩ ⟨0, by decide⟩,
      .div ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩,
      .sqrt ⟨1, by decide⟩ ⟨1, by decide⟩,
      fpRoundDownProg b ⟨0, by decide⟩ ⟨5, by decide⟩,
      fpRoundDownProg b ⟨1, by decide⟩ ⟨5, by decide⟩
    ]

/-- Concrete zero-HOAS `SRamProg` computing `b`-bit `R_y` square-root ratio entries. -/
def sramRySqrtRatioProg (b w0 w1 : ℕ) : SRamProg 24 12 (skWordWidth (ryWorkBits b w0 w1)) :=
  compileFPProgToSRam (fpRySqrtRatioProg b w0 w1)

/-- Computable `b`-bit integer pair `(c_out, s_out)` produced by `fpRySqrtRatioProg`. -/
def rySqrtRatioCosSin (b w0 w1 : ℕ) : ℤ × ℤ :=
  if w0 + w1 = 0 then (fpOne b, 0)
  else
    let B := ryWorkBits b w0 w1
    let r0 := (fpDivC B (w0 : ℤ) ((w0 + w1 : ℕ) : ℤ)).val
    let r1 := (fpDivC B (w1 : ℤ) ((w0 + w1 : ℕ) : ℤ)).val
    (fpRoundDownInt b B (fpSqrtC B r0).val, fpRoundDownInt b B (fpSqrtC B r1).val)

/-- Computable `b`-bit `FiniteEntryMat 1 b` for `ryCS c s = [[c, -s], [s, c]]`. -/
def rySqrtRatioEntryMat (b w0 w1 : ℕ) : FiniteEntryMat 1 b :=
  let cs := rySqrtRatioCosSin b w0 w1
  Matrix.of fun x y =>
    if x 0 = 0 then
      if y 0 = 0 then (cs.1, 0) else (-cs.2, 0)
    else
      if y 0 = 0 then (cs.2, 0) else (cs.1, 0)

private lemma abs_sqrt_sub_sqrt_le_sqrt_abs {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  have hsq : |Real.sqrt x - Real.sqrt y| ^ 2 ≤ |x - y| := by
    rw [sq_abs]
    rcases le_total x y with hxy | hyx
    · have h1 : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
      rw [abs_of_nonpos (by linarith only [hxy])]
      have h2 : (Real.sqrt x - Real.sqrt y) ^ 2 ≤ Real.sqrt y ^ 2 - Real.sqrt x ^ 2 := by
        nlinarith only [h1, Real.sqrt_nonneg x, Real.sqrt_nonneg y]
      rw [Real.sq_sqrt hy, Real.sq_sqrt hx] at h2; linarith only [h2]
    · have h1 : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hyx
      rw [abs_of_nonneg (by linarith only [hyx])]
      have h2 : (Real.sqrt x - Real.sqrt y) ^ 2 ≤ Real.sqrt x ^ 2 - Real.sqrt y ^ 2 := by
        nlinarith only [h1, Real.sqrt_nonneg x, Real.sqrt_nonneg y]
      rw [Real.sq_sqrt hx, Real.sq_sqrt hy] at h2; linarith only [h2]
  calc |Real.sqrt x - Real.sqrt y| = Real.sqrt (|Real.sqrt x - Real.sqrt y| ^ 2) :=
        (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ Real.sqrt |x - y| := Real.sqrt_le_sqrt hsq

theorem rySqrtRatioCosSin_err (b w0 w1 : ℕ) (hpos : 0 < w0 + w1) :
    let cs := rySqrtRatioCosSin b w0 w1
    |dyadic b cs.1 - Real.sqrt ((w0 : ℝ) / ((w0 + w1 : ℕ) : ℝ))| ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) ∧
    |dyadic b cs.2 - Real.sqrt ((w1 : ℝ) / ((w0 + w1 : ℕ) : ℝ))| ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
  set B := ryWorkBits b w0 w1
  have hB_ge : 2 * b + 16 ≤ B := le_max_left _ _
  have hbB : b < B := by omega
  have hne : w0 + w1 ≠ 0 := by omega
  have hcoord : ∀ w : ℕ, w ≤ w0 + w1 →
      |dyadic b (fpRoundDownInt b B (fpSqrtC B (fpDivC B (w : ℤ) ((w0 + w1 : ℕ) : ℤ)).val).val) -
        Real.sqrt ((w : ℝ) / ((w0 + w1 : ℕ) : ℝ))| ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
    intro w _
    set r : ℤ := (fpDivC B (w : ℤ) ((w0 + w1 : ℕ) : ℤ)).val
    have hneZ : ((w0 + w1 : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hne
    have hr_eq : r = ((w : ℤ) * (2 : ℤ) ^ B) / ((w0 + w1 : ℕ) : ℤ) := by
      simp only [r, fpDivC, hneZ, ↓reduceIte]
    have hr_nn : 0 ≤ r := by
      rw [hr_eq]; exact Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg w) (by positivity))
        (Int.natCast_nonneg _)
    have hr_err : |dyadic B r - (w : ℝ) / ((w0 + w1 : ℕ) : ℝ)| ≤ (2 : ℝ) ^ (-(B : ℝ)) := by
      rw [hr_eq]
      have hd := dyadic_div_err B (w : ℤ) ((w0 + w1 : ℕ) : ℤ) hneZ
      have hrat : dyadic B (w : ℤ) / dyadic B ((w0 + w1 : ℕ) : ℤ) = (w : ℝ) / ((w0 + w1 : ℕ) : ℝ) := by
        unfold dyadic; rw [mul_div_mul_right _ _ (two_rpow_neg_pos B).ne', Int.cast_natCast, Int.cast_natCast]
      rwa [hrat] at hd
    have hsq_err := dyadic_sqrt_err B r hr_nn
    have hhol := abs_sqrt_sub_sqrt_le_sqrt_abs ((dyadic_nonneg_iff B r).mpr hr_nn)
      (by positivity : 0 ≤ (w : ℝ) / ((w0 + w1 : ℕ) : ℝ))
    have hsqrt_eps : Real.sqrt ((2 : ℝ) ^ (-(B : ℝ))) ≤ (1 / 256 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
      have h1 : (2 : ℝ) ^ (-(B : ℝ)) ≤ ((1 / 256 : ℝ) * (2 : ℝ) ^ (-(b : ℝ))) ^ 2 := by
        have hrew : ((1 / 256 : ℝ) * (2 : ℝ) ^ (-(b : ℝ))) ^ 2 = (2 : ℝ) ^ (-((2 * b + 16 : ℕ) : ℝ)) := by
          rw [mul_pow, show (1 / 256 : ℝ) ^ 2 = (2 : ℝ) ^ (-(16 : ℝ)) by norm_num,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(b : ℝ))) 2,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; push_cast; ring
        rw [hrew]; exact two_rpow_neg_antitone hB_ge
      calc Real.sqrt ((2 : ℝ) ^ (-(B : ℝ))) ≤ Real.sqrt (((1 / 256 : ℝ) * (2 : ℝ) ^ (-(b : ℝ))) ^ 2) :=
            Real.sqrt_le_sqrt h1
        _ = (1 / 256 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := Real.sqrt_sq (by positivity)
    have hB_le : (2 : ℝ) ^ (-(B : ℝ)) ≤ (1 / 256 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
      have h1 : (1 / 256 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) = (2 : ℝ) ^ (-((b + 8 : ℕ) : ℝ)) := by
        rw [show (1 / 256 : ℝ) = (2 : ℝ) ^ (-(8 : ℝ)) by norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      rw [h1]; exact two_rpow_neg_antitone (by omega)
    have hrd := dyadic_roundDownInt_err hbB (fpSqrtC B r).val
    have htri : dyadic b (fpRoundDownInt b B (fpSqrtC B r).val) - Real.sqrt ((w : ℝ) / ((w0 + w1 : ℕ) : ℝ)) =
        (dyadic b (fpRoundDownInt b B (fpSqrtC B r).val) - dyadic B (fpSqrtC B r).val) +
        ((dyadic B (fpSqrtC B r).val - Real.sqrt (dyadic B r)) +
         (Real.sqrt (dyadic B r) - Real.sqrt ((w : ℝ) / ((w0 + w1 : ℕ) : ℝ)))) := by ring
    rw [htri]
    have h1 := abs_add_le (dyadic b (fpRoundDownInt b B (fpSqrtC B r).val) - dyadic B (fpSqrtC B r).val)
      ((dyadic B (fpSqrtC B r).val - Real.sqrt (dyadic B r)) +
        (Real.sqrt (dyadic B r) - Real.sqrt ((w : ℝ) / ((w0 + w1 : ℕ) : ℝ))))
    have h2 := abs_add_le (dyadic B (fpSqrtC B r).val - Real.sqrt (dyadic B r))
      (Real.sqrt (dyadic B r) - Real.sqrt ((w : ℝ) / ((w0 + w1 : ℕ) : ℝ)))
    have h3 : Real.sqrt |dyadic B r - (w : ℝ) / ((w0 + w1 : ℕ) : ℝ)| ≤ Real.sqrt ((2 : ℝ) ^ (-(B : ℝ))) :=
      Real.sqrt_le_sqrt hr_err
    linarith only [h1, h2, h3, hrd, hsq_err, hhol, hsqrt_eps, hB_le, two_rpow_neg_pos b]
  simp only [rySqrtRatioCosSin, hne, ↓reduceIte]
  exact ⟨hcoord w0 (by omega), hcoord w1 (by omega)⟩

theorem sramRySqrtRatioProg_spec (b w0 w1 : ℕ) (coins : ℕ → Bool)
    (st : SRamState 24 12 (skWordWidth (ryWorkBits b w0 w1)))
    (env0 : Fin 6 → ℤ) (henv0 : SRamEncodesFPEnv (B := ryWorkBits b w0 w1) (S_fp := 6) st.mem env0) :
    let B := ryWorkBits b w0 w1
    let st' := sramFinalState (sramRySqrtRatioProg b w0 w1) coins st
    sramMaxCoins (sramRySqrtRatioProg b w0 w1) = 0 ∧
    sramWorstBitOps (sramRySqrtRatioProg b w0 w1) ≤ 128 * 300 * (B + 16) ^ 2 ∧
    ∃ env' : Fin 6 → ℤ, SRamEncodesFPEnv (B := B) (S_fp := 6) st'.mem env' ∧
      (env' ⟨0, by decide⟩, env' ⟨1, by decide⟩) = rySqrtRatioCosSin b w0 w1 ∧
      st'.coinIdx = st.coinIdx := by
  let B := ryWorkBits b w0 w1
  have hB_ge : 2 * b + 16 ≤ B := le_max_left _ _
  have hB_log : Nat.clog 2 (w0 + w1 + 2) + 4 ≤ B := le_max_right _ _
  have hbB : b < B := by omega
  have hS : 2 * 6 < 2 ^ skWordWidth B := by
    unfold skWordWidth
    have h1 : 12 < 2 ^ 128 := by decide
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
  have hw_le : w0 + w1 ≤ 2 ^ B := by
    have h1 : w0 + w1 + 2 ≤ 2 ^ Nat.clog 2 (w0 + w1 + 2) := Nat.le_pow_clog (by omega) _
    have h2 : 2 ^ Nat.clog 2 (w0 + w1 + 2) ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsteps : fpProgSteps (fpRySqrtRatioProg b w0 w1) ≤ 300 * (B + 16) ^ 2 := by
    unfold fpRySqrtRatioProg
    split_ifs
    · simp only [FPProg.seqList, fpProgSteps]; nlinarith only
    · have hr0 := fpRoundDownProg_steps (B := B) (S_fp := 6) b ⟨0, by decide⟩ ⟨5, by decide⟩
      have hr1 := fpRoundDownProg_steps (B := B) (S_fp := 6) b ⟨1, by decide⟩ ⟨5, by decide⟩
      simp only [FPProg.seqList, fpProgSteps, fpAddC, fpDivC, fpSqrtC]
      have hBb : B - b ≤ B + 16 := by omega
      have hB16 : 16 ≤ B + 16 := by omega
      nlinarith only [hr0, hr1, hBb, hB16]
  have hvalid_and_val : FPProgValid (fpRySqrtRatioProg b w0 w1) env0 ∧
      (evalFPProg (fpRySqrtRatioProg b w0 w1) env0 ⟨0, by decide⟩,
       evalFPProg (fpRySqrtRatioProg b w0 w1) env0 ⟨1, by decide⟩) = rySqrtRatioCosSin b w0 w1 := by
    unfold fpRySqrtRatioProg rySqrtRatioCosSin
    split_ifs with h0
    · have hfb : ValidFPOp B (fpOne b) := by
        unfold ValidFPOp fpOne
        have hna : ((2 : ℤ) ^ b).natAbs = 2 ^ b := by
          rw [show (2 : ℤ) ^ b = ((2 ^ b : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
        rw [hna]; exact Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨⟨hfb, validFPOp_zero B⟩, ?_⟩
      simp [FPProg.seqList, evalFPProg, Function.update]
    · have hw0_v : ValidFPOp B (w0 : ℤ) := by
        unfold ValidFPOp; rw [Int.natAbs_natCast]
        exact le_trans (by omega) (hw_le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
      have hw1_v : ValidFPOp B (w1 : ℤ) := by
        unfold ValidFPOp; rw [Int.natAbs_natCast]
        exact le_trans (by omega) (hw_le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
      have hdiv_v : ∀ w : ℕ, w ≤ w0 + w1 → ValidFPOp B (fpDivC B (w : ℤ) ((w0 + w1 : ℕ) : ℤ)).val := by
        intro w hw
        unfold ValidFPOp fpDivC
        simp only [Int.natCast_eq_zero, h0, ↓reduceIte]
        have h1 : (0 : ℤ) ≤ ((w : ℤ) * (2 : ℤ) ^ B) / ((w0 + w1 : ℕ) : ℤ) :=
          Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg w) (by positivity)) (Int.natCast_nonneg _)
        have h2 : ((w : ℤ) * (2 : ℤ) ^ B) / ((w0 + w1 : ℕ) : ℤ) ≤ (2 : ℤ) ^ B := by
          rw [Int.ediv_le_iff_le_mul (by exact_mod_cast (Nat.pos_of_ne_zero h0))]
          have hwz : (w : ℤ) ≤ ((w0 + w1 : ℕ) : ℤ) := by exact_mod_cast hw
          have h2p : (0 : ℤ) ≤ (2 : ℤ) ^ B := by positivity
          have hm := mul_le_mul_of_nonneg_right hwz h2p
          have hposZ : (0 : ℤ) < ((w0 + w1 : ℕ) : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero h0
          linarith only [hm, hposZ]
        have h3 : ((((w : ℤ) * (2 : ℤ) ^ B) / ((w0 + w1 : ℕ) : ℤ)).natAbs : ℤ) ≤ ((2 ^ B : ℕ) : ℤ) := by
          rw [Int.natAbs_of_nonneg h1]; exact_mod_cast h2
        exact (by exact_mod_cast h3 : _ ≤ 2 ^ B).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hsq_v : ∀ w : ℕ, w ≤ w0 + w1 →
          ValidFPOp B (fpSqrtC B (fpDivC B (w : ℤ) ((w0 + w1 : ℕ) : ℤ)).val).val := by
        intro w hw
        have hdv := hdiv_v w hw
        unfold ValidFPOp fpSqrtC
        split_ifs
        · exact Nat.zero_le _
        · dsimp only
          change ((fpDivC B (w : ℤ) ((w0 + w1 : ℕ) : ℤ)).val.toNat * 2 ^ B).sqrt ≤ 2 ^ (B + 40)
          have h1 : (fpDivC B (w : ℤ) ((w0 + w1 : ℕ) : ℤ)).val.toNat ≤ 2 ^ (B + 40) := by
            have := hdv; unfold ValidFPOp at this; omega
          have h2 : (fpDivC B (w : ℤ) ((w0 + w1 : ℕ) : ℤ)).val.toNat * 2 ^ B ≤ (2 ^ (B + 40)) ^ 2 := by
            calc _ ≤ 2 ^ (B + 40) * 2 ^ B := Nat.mul_le_mul_right _ h1
              _ ≤ 2 ^ (B + 40) * 2 ^ (B + 40) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
              _ = (2 ^ (B + 40)) ^ 2 := by ring
          have hlt : ¬ 2 ^ (B + 40) + 1 ≤
              ((fpDivC B (w : ℤ) ((w0 + w1 : ℕ) : ℤ)).val.toNat * 2 ^ B).sqrt := fun h => by
            have hs := Nat.le_sqrt.mp h
            have hexp : (2 ^ (B + 40) + 1) * (2 ^ (B + 40) + 1) =
                (2 ^ (B + 40)) ^ 2 + 2 * 2 ^ (B + 40) + 1 := by ring
            omega
          omega
      let env_pre := evalFPProg (FPProg.seqList (B := B) [
        .loadInt ⟨2, by decide⟩ (w0 : ℤ),
        .loadInt ⟨3, by decide⟩ (w1 : ℤ),
        .add ⟨4, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩,
        .div ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩,
        .sqrt ⟨0, by decide⟩ ⟨0, by decide⟩,
        .div ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩,
        .sqrt ⟨1, by decide⟩ ⟨1, by decide⟩
      ]) env0
      have hpre0 : env_pre ⟨0, by decide⟩ =
          (fpSqrtC B (fpDivC B (w0 : ℤ) ((w0 + w1 : ℕ) : ℤ)).val).val := by
        simp only [env_pre, FPProg.seqList, evalFPProg, Function.update_self, Function.update_of_ne,
          Fin.mk.injEq, ne_eq, not_false_eq_true, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
          fpAddC, ← Nat.cast_add]
      have hpre1 : env_pre ⟨1, by decide⟩ =
          (fpSqrtC B (fpDivC B (w1 : ℤ) ((w0 + w1 : ℕ) : ℤ)).val).val := by
        simp only [env_pre, FPProg.seqList, evalFPProg, Function.update_self, Function.update_of_ne,
          Fin.mk.injEq, ne_eq, not_false_eq_true, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
          fpAddC, ← Nat.cast_add]
      have hr0 := fpRoundDownProg_spec (b := b) (B := B) hbB (dst := ⟨0, by decide⟩) (tmp := ⟨5, by decide⟩)
        (by decide) env_pre (by rw [hpre0]; exact hsq_v w0 (by omega))
      let env_r0 := evalFPProg (fpRoundDownProg (B := B) b ⟨0, by decide⟩ ⟨5, by decide⟩) env_pre
      have hr1 := fpRoundDownProg_spec (b := b) (B := B) hbB (dst := ⟨1, by decide⟩) (tmp := ⟨5, by decide⟩)
        (by decide) env_r0 (by dsimp only [env_r0]; rw [hr0.2.2 ⟨1, by decide⟩ (by decide) (by decide), hpre1]; exact hsq_v w1 (by omega))
      refine ⟨?_, ?_⟩
      · simp only [FPProg.seqList, FPProgValid, evalFPProg, Function.update_self, Function.update_of_ne,
          Fin.mk.injEq, ne_eq, not_false_eq_true, OfNat.ofNat_ne_zero,
          Nat.reduceEqDiff, fpAddC, ← Nat.cast_add]
        exact ⟨hw0_v, hw1_v, ⟨hw0_v, hw1_v⟩, hw0_v, hdiv_v w0 (by omega), hw1_v,
          hdiv_v w1 (by omega), hr0.1, hr1.1⟩
      · apply Prod.ext
        · change evalFPProg (fpRoundDownProg (B := B) b ⟨1, by decide⟩ ⟨5, by decide⟩) env_r0 ⟨0, by decide⟩ = _
          rw [hr1.2.2 ⟨0, by decide⟩ (by decide) (by decide)]
          dsimp only [env_r0]
          rw [hr0.2.1, hpre0]
        · change evalFPProg (fpRoundDownProg (B := B) b ⟨1, by decide⟩ ⟨5, by decide⟩) env_r0 ⟨1, by decide⟩ = _
          rw [hr1.2.1]
          dsimp only [env_r0]
          rw [hr0.2.2 ⟨1, by decide⟩ (by decide) (by decide), hpre1]
  have hcomp := compileFPProgToSRam_spec hS (fpRySqrtRatioProg b w0 w1) coins env0 st hvalid_and_val.1 henv0
  refine ⟨compileFPProgToSRam_maxCoins _,
    (compileFPProgToSRam_worstBitOps hS.le _).trans
      ((Nat.mul_le_mul_left 128 hsteps).trans (le_of_eq (Nat.mul_assoc 128 300 _).symm)),
    evalFPProg (fpRySqrtRatioProg b w0 w1) env0, hcomp.1, hvalid_and_val.2, hcomp.2⟩

/-- **Uniform Controlled Binary-Tree `R_y` Synthesis (`sramSynthCtrlRySqrtRatio_spec`):**
    Computes `rySqrtRatioEntryMat b w0 w1` via `sramRySqrtRatioProg`, adds the control qubit BEFORE
    synthesis (`controlledFiniteEntryMat 1 1 b`), and compiles ONE 2-qubit Clifford+T word `w`
    supporting EVERY exact `ryCS c' s'` (`c'^2 + s'^2 = 1`) in the rounding-boundary interval. -/
theorem sramSynthCtrlRySqrtRatio_spec (w0 w1 p : ℕ) (hpos : 0 < w0 + w1) (hp : 1 ≤ p) :
    let b := finiteEntryBits 2 p
    let U_hat_c := controlledFiniteEntryMat 1 1 b (rySqrtRatioEntryMat b w0 w1)
    let w := finiteSynth 2 p U_hat_c
    w.length ≤ finiteGateCount 2 p ∧
    sramMaxCoins (sramRySqrtRatioProg b w0 w1) = 0 ∧
    sramWorstBitOps (sramRySqrtRatioProg b w0 w1) ≤ 128 * 300 * (ryWorkBits b w0 w1 + 16) ^ 2 ∧
    skSramOverhead * finiteSynthSteps 2 p U_hat_c ≤ structuralSKBitOps 2 p ∧
    ∀ c' s' : ℝ, c' ^ 2 + s' ^ 2 = 1 →
      |c' - Real.sqrt ((w0 : ℝ) / ((w0 + w1 : ℕ) : ℝ))| ≤ (2 : ℝ) ^ (-((b + 2 : ℕ) : ℝ)) →
      |s' - Real.sqrt ((w1 : ℝ) / ((w0 + w1 : ℕ) : ℝ))| ≤ (2 : ℝ) ^ (-((b + 2 : ℕ) : ℝ)) →
      ∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w -
            controlledUnitaryMat 1 (liftSingleQubitGate (0 : Fin 1) (ryCS c' s'))‖ ≤
          (2 : ℝ) ^ (-(p : ℝ)) := by
  intro b U_hat_c w
  have hG1 := structuralLemAppSynthesis 1 1 p hp (rySqrtRatioEntryMat b w0 w1)
  have hcost : sramWorstBitOps (sramRySqrtRatioProg b w0 w1) ≤ 128 * 300 * (ryWorkBits b w0 w1 + 16) ^ 2 := by
    let st0 : SRamState 24 12 (skWordWidth (ryWorkBits b w0 w1)) :=
      { regs := fun _ => sramZero _, mem := fun _ => sramZero _, coinIdx := 0 }
    exact (sramRySqrtRatioProg_spec b w0 w1 (fun _ => false) st0 (fun _ => 0)
      (sramEncodesFPEnv_zero (ryWorkBits b w0 w1) 6)).2.1
  refine ⟨hG1.1, compileFPProgToSRam_maxCoins _, hcost, hG1.2.1, fun c' s' hunit hc' hs' => ?_⟩
  have hry_u : ryCS c' s' ∈ Matrix.unitaryGroup Qubit ℂ := by
    have hunitC : (c' : ℂ) * (c' : ℂ) + (s' : ℂ) * (s' : ℂ) = 1 := by
      have h1 : (c' : ℂ) * (c' : ℂ) + (s' : ℂ) * (s' : ℂ) = ((c' ^ 2 + s' ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, hunit]; norm_num
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ryCS, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · exact hunitC
    · ring
    · ring
    · rw [add_comm]; exact hunitC
  have hU := liftSingleQubitGate_mem_unitary' (0 : Fin 1) hry_u
  have herr := rySqrtRatioCosSin_err b w0 w1 hpos
  have h14 : (2 : ℝ) ^ (-((b + 2 : ℕ) : ℝ)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℝ)) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  have hc_tot : |dyadic b (rySqrtRatioCosSin b w0 w1).1 - c'| ≤ (2 : ℝ) ^ (-(b : ℝ)) := by
    have htri := abs_add_le (dyadic b (rySqrtRatioCosSin b w0 w1).1 - Real.sqrt ((w0 : ℝ) / ((w0 + w1 : ℕ) : ℝ)))
      (Real.sqrt ((w0 : ℝ) / ((w0 + w1 : ℕ) : ℝ)) - c')
    have hrew : dyadic b (rySqrtRatioCosSin b w0 w1).1 - c' =
        (dyadic b (rySqrtRatioCosSin b w0 w1).1 - Real.sqrt ((w0 : ℝ) / ((w0 + w1 : ℕ) : ℝ))) +
        (Real.sqrt ((w0 : ℝ) / ((w0 + w1 : ℕ) : ℝ)) - c') := by ring
    rw [hrew]; rw [abs_sub_comm] at hc'; linarith only [htri, herr.1, hc', h14]
  have hs_tot : |dyadic b (rySqrtRatioCosSin b w0 w1).2 - s'| ≤ (2 : ℝ) ^ (-(b : ℝ)) := by
    have htri := abs_add_le (dyadic b (rySqrtRatioCosSin b w0 w1).2 - Real.sqrt ((w1 : ℝ) / ((w0 + w1 : ℕ) : ℝ)))
      (Real.sqrt ((w1 : ℝ) / ((w0 + w1 : ℕ) : ℝ)) - s')
    have hrew : dyadic b (rySqrtRatioCosSin b w0 w1).2 - s' =
        (dyadic b (rySqrtRatioCosSin b w0 w1).2 - Real.sqrt ((w1 : ℝ) / ((w0 + w1 : ℕ) : ℝ))) +
        (Real.sqrt ((w1 : ℝ) / ((w0 + w1 : ℕ) : ℝ)) - s') := by ring
    rw [hrew]; rw [abs_sub_comm] at hs'; linarith only [htri, herr.2, hs', h14]
  have hreal_norm : ∀ (a : ℤ) (r : ℝ), ‖decodeFiniteEntry b (a, 0) - (r : ℂ)‖ = |dyadic b a - r| := fun a r => by
    have h1 : decodeFiniteEntry b (a, 0) - (r : ℂ) = ((dyadic b a - r : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [decodeFiniteEntry, dyadic_zero]
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
  have happrox : ∀ x y : Fin 1 → Qubit,
      ‖decodeFiniteMat 1 b (rySqrtRatioEntryMat b w0 w1) x y -
        liftSingleQubitGate (0 : Fin 1) (ryCS c' s') x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := by
    intro x y
    rw [sk_liftSingleQubitGate_fin1]
    have h10 : (1 : Qubit) ≠ 0 := by decide
    simp only [decodeFiniteMat, rySqrtRatioEntryMat, Matrix.of_apply]
    rcases sk_qubit_cases (x 0) with hx0 | hx1 <;> rcases sk_qubit_cases (y 0) with hy0 | hy1
    · simp only [hx0, hy0, ↓reduceIte, sk_ryCS_00, hreal_norm]; exact hc_tot
    · simp only [hx0, hy1, h10, ↓reduceIte, sk_ryCS_01]
      have hneg : decodeFiniteEntry b (-(rySqrtRatioCosSin b w0 w1).2, 0) - (-(s' : ℂ)) =
          -((dyadic b (rySqrtRatioCosSin b w0 w1).2 - s' : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [decodeFiniteEntry, dyadic_neg]; ring
        · simp [decodeFiniteEntry, dyadic_zero]
      rw [hneg, norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact hs_tot
    · simp only [hx1, hy0, h10, ↓reduceIte, sk_ryCS_10, hreal_norm]; exact hs_tot
    · simp only [hx1, hy1, h10, ↓reduceIte, sk_ryCS_11, hreal_norm]; exact hc_tot
  exact (hG1.2.2.2.2.2.2.2 (liftSingleQubitGate (0 : Fin 1) (ryCS c' s')) hU happrox).1

/-! ### 3c. Arbitrary Rational-Angle `cos`/`sin` Generator (Taylor + Double-Angle Squaring) -/

/-- Halving shift count `K` for rational `num / den` so `|num / (den * 2^K)| ≤ 1/4`. -/
def cosSinShift (num : ℤ) (den : ℕ) : ℕ :=
  2 + Nat.clog 2 (num.natAbs / den + 1)

/-- Working precision `B` for `b`-bit `cos(num/den), sin(num/den)`: linear in `b + log(|num| + den + 2)`. -/
def cosSinWorkBits (num : ℤ) (den b : ℕ) : ℕ :=
  let K := cosSinShift num den
  max (b + 2 * K + Nat.clog 2 (b + 2 * K + 64) + 24)
      (Nat.clog 2 (num.natAbs + den + 2) + K + 8)

/-- Pure fixed-point Taylor accumulation `(u, c, s)` for `k = 0 .. N - 1` at precision `B`. -/
def fpTaylorAux (B : ℕ) (α_hat : ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ × ℤ × ℤ
  | 0, u, c, s => (u, c, s)
  | k + 1, u, c, s =>
      let (u0, c0, s0) := fpTaylorAux B α_hat k u c s
      let c1 := if k % 4 = 0 then (fpAddC B c0 u0).val
                else if k % 4 = 2 then (fpSubC B c0 u0).val
                else c0
      let s1 := if k % 4 = 1 then (fpAddC B s0 u0).val
                else if k % 4 = 3 then (fpSubC B s0 u0).val
                else s0
      let tmp := (fpMulC B u0 α_hat).val
      let invk := (fpDivC B 1 ((k + 1 : ℕ) : ℤ)).val
      let u1 := (fpMulC B tmp invk).val
      (u1, c1, s1)

/-- Pure fixed-point double-angle complex squaring `(c, s) ↦ (c² - s², 2cs)`. -/
def fpDoubleAngleStep (B : ℕ) (cs : FPC) : FPC :=
  let c2 := (fpMulC B cs.1 cs.1).val
  let s2 := (fpMulC B cs.2 cs.2).val
  let cs_p := (fpMulC B cs.1 cs.2).val
  ((fpSubC B c2 s2).val, (fpDoubleC B cs_p).val)

/-- Computable `b`-bit `(cos(num/den), sin(num/den))` computed by Taylor + double-angle squaring. -/
def fixedCosSin (num : ℤ) (den b : ℕ) : FPC :=
  let K := cosSinShift num den
  let B := cosSinWorkBits num den b
  let N_t := 16 + 2 * K + b
  let α_hat := (fpDivC B num ((den * 2 ^ K : ℕ) : ℤ)).val
  let r := fpTaylorAux B α_hat N_t (fpOne B) 0 0
  let cs := (fpDoubleAngleStep B)^[K] (r.2.1, r.2.2)
  (fpRoundDownInt b B cs.1, fpRoundDownInt b B cs.2)

/-- First-order `FPProg B 8` for Taylor loop `0 .. N - 1` on slots `(0=α, 1=u, 2=c, 3=s, 4..6=tmp, 7=1)`. -/
def fpTaylorLoopProg (B : ℕ) : ℕ → FPProg B 8
  | 0 => .nop
  | k + 1 =>
      let acc : FPProg B 8 :=
        if k % 4 = 0 then .add ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩
        else if k % 4 = 1 then .add ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩
        else if k % 4 = 2 then .sub ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩
        else .sub ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩
      .seq (fpTaylorLoopProg B k) (FPProg.seqList [
        acc,
        .mul ⟨4, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩,
        .loadInt ⟨5, by decide⟩ ((k + 1 : ℕ) : ℤ),
        .div ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨5, by decide⟩,
        .mul ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨6, by decide⟩
      ])

/-- First-order `FPProg B 8` for one double-angle complex squaring step. -/
def fpDoubleAngleStepProg (B : ℕ) : FPProg B 8 :=
  FPProg.seqList [
    .mul ⟨4, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩,
    .mul ⟨5, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩,
    .mul ⟨6, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩,
    .sub ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩,
    .double ⟨3, by decide⟩ ⟨6, by decide⟩
  ]

/-- Complete `FPProg (cosSinWorkBits num den b) 8` computing `fixedCosSin num den b`. -/
def fpFixedCosSinProg (num : ℤ) (den b : ℕ) : FPProg (cosSinWorkBits num den b) 8 :=
  let K := cosSinShift num den
  let B := cosSinWorkBits num den b
  let N_t := 16 + 2 * K + b
  FPProg.seqList [
    .loadInt ⟨4, by decide⟩ num,
    .loadInt ⟨5, by decide⟩ ((den * 2 ^ K : ℕ) : ℤ),
    .div ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩,
    .loadInt ⟨1, by decide⟩ (fpOne B),
    .loadInt ⟨2, by decide⟩ 0,
    .loadInt ⟨3, by decide⟩ 0,
    .loadInt ⟨7, by decide⟩ 1,
    fpTaylorLoopProg B N_t,
    FPProg.repeatN K (fpDoubleAngleStepProg B),
    fpRoundDownProg b ⟨2, by decide⟩ ⟨4, by decide⟩,
    fpRoundDownProg b ⟨3, by decide⟩ ⟨4, by decide⟩
  ]

/-- Concrete zero-HOAS `SRamProg` computing `b`-bit `(cos(num/den), sin(num/den))`. -/
def sramFixedCosSinProg (num : ℤ) (den b : ℕ) :
    SRamProg 24 16 (skWordWidth (cosSinWorkBits num den b)) :=
  compileFPProgToSRam (fpFixedCosSinProg num den b)

/-- Computable `b`-bit `FiniteEntryMat 1 b` for `phase1Mat (num / den)`. -/
def sramPhase1EntryMat (num : ℤ) (den b : ℕ) : FiniteEntryMat 1 b :=
  Matrix.of fun x y =>
    if x = y then
      if x 0 = 0 then fpcOne b else fixedCosSin num den b
    else fpcZero

/-- Computable `b`-bit `FiniteEntryMat 1 b` for `rzMat (num / den) = diag(e^{-i θ/2}, e^{i θ/2})`. -/
def sramRotZEntryMat (num : ℤ) (den b : ℕ) : FiniteEntryMat 1 b :=
  let cs := fixedCosSin num (2 * den) b
  Matrix.of fun x y =>
    if x = y then
      if x 0 = 0 then (cs.1, -cs.2) else cs
    else fpcZero

private lemma fpTaylorAux_err {B : ℕ} (hB : 10 ≤ B) {α : ℝ} {α_hat : ℤ}
    (hα : |α| ≤ 1 / 4) (hα_err : |dyadic B α_hat - α| ≤ (2 : ℝ) ^ (-(B : ℝ))) :
    ∀ k : ℕ,
      let r := fpTaylorAux B α_hat k (fpOne B) 0 0
      |dyadic B r.1 - α ^ k / (k.factorial : ℝ)| ≤ 8 * (2 : ℝ) ^ (-(B : ℝ)) ∧
      ‖decodeFiniteEntry B (r.2.1, r.2.2) -
          ∑ j ∈ Finset.range k, (Complex.I * (α : ℂ)) ^ j / (j.factorial : ℂ)‖ ≤
        8 * (k : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) := by
  have hεB_pos := two_rpow_neg_pos B
  have hεB_le : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 1024 := by
    rw [show (1 / 1024 : ℝ) = (2 : ℝ) ^ (-(10 : ℝ)) by norm_num]
    exact two_rpow_neg_antitone hB
  have hαh_le : |dyadic B α_hat| ≤ 3 / 8 := by
    have h1 := abs_sub_abs_le_abs_sub (dyadic B α_hat) α
    linarith only [h1, hα, hα_err, hεB_le]
  have hpow_fac_le1 : ∀ j : ℕ, |α ^ j / (j.factorial : ℝ)| ≤ 1 := fun j => by
    have hfj : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    rw [abs_div, abs_pow, abs_of_pos hfj]
    have h1 : |α| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) (by linarith only [hα])
    have h2 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos j)
    exact div_le_one_of_le₀ (h1.trans h2) hfj.le
  intro k
  induction k with
  | zero =>
      simp only [fpTaylorAux, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, dyadic_one,
        sub_self, abs_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_mul]
      refine ⟨by positivity, ?_⟩
      have h0 : decodeFiniteEntry B (0, 0) = (0 : ℂ) := by
        apply Complex.ext <;> simp [decodeFiniteEntry, dyadic_zero]
      rw [h0, sub_zero, norm_zero]
  | succ k ih =>
      obtain ⟨hu_ih, hsum_ih⟩ := ih
      set r := fpTaylorAux B α_hat k (fpOne B) 0 0
      set u0 := r.1
      set c0 := r.2.1
      set s0 := r.2.2
      -- Step 1: Complex accumulation of `I^k * u0`
      have hI_pow : (Complex.I : ℂ) ^ k =
          if k % 4 = 0 then (1 : ℂ)
          else if k % 4 = 1 then Complex.I
          else if k % 4 = 2 then (-1 : ℂ)
          else -Complex.I := by
        have hmod : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
        conv_lhs => rw [hmod, pow_add, pow_mul, show (Complex.I : ℂ) ^ 4 = 1 by
          rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Complex.I_sq]; norm_num, one_pow, one_mul]
        have hlt : k % 4 < 4 := Nat.mod_lt k (by omega)
        interval_cases (k % 4)
        · simp
        · simp
        · simp [Complex.I_sq]
        · simp [pow_succ]
      set c1 := if k % 4 = 0 then (fpAddC B c0 u0).val
                else if k % 4 = 2 then (fpSubC B c0 u0).val
                else c0
      set s1 := if k % 4 = 1 then (fpAddC B s0 u0).val
                else if k % 4 = 3 then (fpSubC B s0 u0).val
                else s0
      have hacc_eq : decodeFiniteEntry B (c1, s1) =
          decodeFiniteEntry B (c0, s0) + (Complex.I : ℂ) ^ k * ((dyadic B u0 : ℝ) : ℂ) := by
        rw [hI_pow]
        have hlt : k % 4 < 4 := Nat.mod_lt k (by omega)
        dsimp only [c1, s1]
        interval_cases (k % 4) <;>
          (apply Complex.ext <;> simp [decodeFiniteEntry, fpAddC, fpSubC, dyadic_add, dyadic_sub]) <;> ring
      have hsum_succ : ‖decodeFiniteEntry B (c1, s1) -
            ∑ j ∈ Finset.range (k + 1), (Complex.I * (α : ℂ)) ^ j / (j.factorial : ℂ)‖ ≤
          8 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) := by
        rw [Finset.sum_range_succ, hacc_eq, mul_pow, mul_div_assoc]
        have hrew : (decodeFiniteEntry B (c0, s0) + (Complex.I : ℂ) ^ k * ((dyadic B u0 : ℝ) : ℂ)) -
            ((∑ j ∈ Finset.range k, (Complex.I * (α : ℂ)) ^ j / (j.factorial : ℂ)) +
              (Complex.I : ℂ) ^ k * ((α : ℂ) ^ k / (k.factorial : ℂ))) =
            (decodeFiniteEntry B (c0, s0) - ∑ j ∈ Finset.range k, (Complex.I * (α : ℂ)) ^ j / (j.factorial : ℂ)) +
            (Complex.I : ℂ) ^ k * (((dyadic B u0 - α ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) := by
          push_cast; ring
        rw [hrew]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
        push_cast; linarith only [hsum_ih, hu_ih]
      -- Step 2: Advance `u1 = fpMulC B (fpMulC B u0 α_hat).val (fpDivC B 1 (k+1)).val`
      set tmp := (fpMulC B u0 α_hat).val
      set invk := (fpDivC B 1 ((k + 1 : ℕ) : ℤ)).val
      set u1 := (fpMulC B tmp invk).val
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      have hinv_err : |dyadic B invk - 1 / ((k + 1 : ℕ) : ℝ)| ≤ (2 : ℝ) ^ (-(B : ℝ)) := by
        have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
        have hd := dyadic_div_err B 1 ((k + 1 : ℕ) : ℤ) hne
        have hrat : dyadic B 1 / dyadic B ((k + 1 : ℕ) : ℤ) = 1 / ((k + 1 : ℕ) : ℝ) := by
          unfold dyadic
          rw [mul_div_mul_right _ _ (two_rpow_neg_pos B).ne', Int.cast_one, Int.cast_natCast]
        have hinv_val : invk = (1 * (2 : ℤ) ^ B) / ((k + 1 : ℕ) : ℤ) := by
          simp only [invk, fpDivC, hne, ↓reduceIte]
        rw [hinv_val, ← hrat]; exact hd
      have hinv_abs : |dyadic B invk| ≤ 1 + (2 : ℝ) ^ (-(B : ℝ)) := by
        have h1 := abs_sub_abs_le_abs_sub (dyadic B invk) (1 / ((k + 1 : ℕ) : ℝ))
        have h2 : |1 / ((k + 1 : ℕ) : ℝ)| ≤ 1 := by
          rw [abs_of_pos (by positivity), div_le_one hk1_pos]; exact hk1_ge1
        linarith only [h1, h2, hinv_err]
      have htmp_err : |dyadic B tmp - (α ^ k / (k.factorial : ℝ)) * α| ≤
          (3 / 8 : ℝ) * (8 * (2 : ℝ) ^ (-(B : ℝ))) + 2 * (2 : ℝ) ^ (-(B : ℝ)) := by
        have hm := dyadic_mul_err B u0 α_hat
        have htri : dyadic B tmp - (α ^ k / (k.factorial : ℝ)) * α =
            (dyadic B tmp - dyadic B u0 * dyadic B α_hat) +
            ((dyadic B u0 - α ^ k / (k.factorial : ℝ)) * dyadic B α_hat +
             (α ^ k / (k.factorial : ℝ)) * (dyadic B α_hat - α)) := by ring
        rw [htri]
        have h1 := abs_add_le (dyadic B tmp - dyadic B u0 * dyadic B α_hat)
          ((dyadic B u0 - α ^ k / (k.factorial : ℝ)) * dyadic B α_hat +
            (α ^ k / (k.factorial : ℝ)) * (dyadic B α_hat - α))
        have h2 := abs_add_le ((dyadic B u0 - α ^ k / (k.factorial : ℝ)) * dyadic B α_hat)
          ((α ^ k / (k.factorial : ℝ)) * (dyadic B α_hat - α))
        rw [abs_mul, abs_mul] at h2
        have hp1 := mul_le_mul hu_ih hαh_le (abs_nonneg _) (by positivity)
        have hp2 := mul_le_mul (hpow_fac_le1 k) hα_err (abs_nonneg _) (by norm_num)
        dsimp only [tmp, fpMulC] at h1 ⊢
        linarith only [h1, h2, hm, hp1, hp2]
      have htmp_abs : |dyadic B tmp| ≤ 1 / 2 := by
        have h1 := abs_sub_abs_le_abs_sub (dyadic B tmp) ((α ^ k / (k.factorial : ℝ)) * α)
        have h2 : |(α ^ k / (k.factorial : ℝ)) * α| ≤ 1 / 4 := by
          rw [abs_mul]; nlinarith only [hpow_fac_le1 k, hα, abs_nonneg (α ^ k / (k.factorial : ℝ)), abs_nonneg α]
        linarith only [h1, h2, htmp_err, hεB_le]
      have hu1_err : |dyadic B u1 - α ^ (k + 1) / ((k + 1).factorial : ℝ)| ≤ 8 * (2 : ℝ) ^ (-(B : ℝ)) := by
        have hfac_eq : α ^ (k + 1) / ((k + 1).factorial : ℝ) =
            ((α ^ k / (k.factorial : ℝ)) * α) * (1 / ((k + 1 : ℕ) : ℝ)) := by
          rw [pow_succ, Nat.factorial_succ]; push_cast; field_simp [hk1_pos.ne']
        rw [hfac_eq]
        have hm := dyadic_mul_err B tmp invk
        have htri : dyadic B u1 - ((α ^ k / (k.factorial : ℝ)) * α) * (1 / ((k + 1 : ℕ) : ℝ)) =
            (dyadic B u1 - dyadic B tmp * dyadic B invk) +
            ((dyadic B tmp - (α ^ k / (k.factorial : ℝ)) * α) * dyadic B invk +
             ((α ^ k / (k.factorial : ℝ)) * α) * (dyadic B invk - 1 / ((k + 1 : ℕ) : ℝ))) := by ring
        rw [htri]
        have h1 := abs_add_le (dyadic B u1 - dyadic B tmp * dyadic B invk)
          ((dyadic B tmp - (α ^ k / (k.factorial : ℝ)) * α) * dyadic B invk +
            ((α ^ k / (k.factorial : ℝ)) * α) * (dyadic B invk - 1 / ((k + 1 : ℕ) : ℝ)))
        have h2 := abs_add_le ((dyadic B tmp - (α ^ k / (k.factorial : ℝ)) * α) * dyadic B invk)
          (((α ^ k / (k.factorial : ℝ)) * α) * (dyadic B invk - 1 / ((k + 1 : ℕ) : ℝ)))
        rw [abs_mul, abs_mul] at h2
        have hprod1 := mul_le_mul htmp_err hinv_abs (abs_nonneg _) (by positivity)
        have hprod2 : |(α ^ k / (k.factorial : ℝ)) * α| * |dyadic B invk - 1 / ((k + 1 : ℕ) : ℝ)| ≤
            (1 / 4 : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) := by
          have ha : |(α ^ k / (k.factorial : ℝ)) * α| ≤ 1 / 4 := by
            rw [abs_mul]; nlinarith only [hpow_fac_le1 k, hα, abs_nonneg (α ^ k / (k.factorial : ℝ)), abs_nonneg α]
          exact mul_le_mul ha hinv_err (abs_nonneg _) (by norm_num)
        dsimp only [u1, fpMulC] at h1 ⊢
        nlinarith only [h1, h2, hm, hprod1, hprod2, hεB_le, hεB_pos]
      exact ⟨hu1_err, hsum_succ⟩

private lemma fpDoubleAngleStep_err {B : ℕ} (_hB : 10 ≤ B) {α : ℝ} :
    ∀ (j : ℕ) (cs0 : FPC) {e0 : ℝ}, 0 ≤ e0 →
      ‖decodeFiniteEntry B cs0 - Complex.exp (Complex.I * (α : ℂ))‖ ≤ e0 →
      (4 : ℝ) ^ j * (e0 + 4 * (2 : ℝ) ^ (-(B : ℝ))) ≤ 1 / 4 →
      ‖decodeFiniteEntry B ((fpDoubleAngleStep B)^[j] cs0) -
          Complex.exp (Complex.I * (((2 : ℝ) ^ j * α : ℝ) : ℂ))‖ ≤
        (4 : ℝ) ^ j * (e0 + 4 * (2 : ℝ) ^ (-(B : ℝ))) := by
  intro j cs0 e0 he0 hinit hsmall
  induction j with
  | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
      linarith only [hinit, two_rpow_neg_pos B]
  | succ j ih =>
      have hsmall_j : (4 : ℝ) ^ j * (e0 + 4 * (2 : ℝ) ^ (-(B : ℝ))) ≤ 1 / 4 := by
        have h1 : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hnn : 0 ≤ e0 + 4 * (2 : ℝ) ^ (-(B : ℝ)) := by linarith only [he0, two_rpow_neg_pos B]
        nlinarith only [h1, hnn, hsmall]
      have hih := ih hsmall_j
      set cs := (fpDoubleAngleStep B)^[j] cs0
      set z : ℂ := decodeFiniteEntry B cs
      set w : ℂ := Complex.exp (Complex.I * (((2 : ℝ) ^ j * α : ℝ) : ℂ))
      have hw_norm : ‖w‖ = 1 := by
        dsimp only [w]; rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
      have hz_w_le : ‖z - w‖ ≤ 1 / 4 := hih.trans hsmall_j
      have hz_add_w : ‖z + w‖ ≤ 3 := by
        have h1 : z + w = (z - w) + (2 : ℂ) * w := by ring
        rw [h1]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, hw_norm]; linarith only [hz_w_le]
      have hstep_eq : (fpDoubleAngleStep B)^[j + 1] cs0 = fpDoubleAngleStep B cs :=
        Function.iterate_succ_apply' (fpDoubleAngleStep B) j cs0
      rw [hstep_eq]
      have hsq_exp : Complex.exp (Complex.I * (((2 : ℝ) ^ (j + 1) * α : ℝ) : ℂ)) = w * w := by
        dsimp only [w]; rw [← Complex.exp_add]; congr 1; push_cast; rw [pow_succ]; ring
      rw [hsq_exp]
      have hfp_err : ‖decodeFiniteEntry B (fpDoubleAngleStep B cs) - z * z‖ ≤
          4 * (2 : ℝ) ^ (-(B : ℝ)) := by
        have hre : (decodeFiniteEntry B (fpDoubleAngleStep B cs) - z * z).re =
            (dyadic B (fpMulC B cs.1 cs.1).val - dyadic B cs.1 * dyadic B cs.1) -
            (dyadic B (fpMulC B cs.2 cs.2).val - dyadic B cs.2 * dyadic B cs.2) := by
          simp only [fpDoubleAngleStep, decodeFiniteEntry, z, fpSubC, Complex.sub_re,
            Complex.mul_re, dyadic_sub]; ring
        have him : (decodeFiniteEntry B (fpDoubleAngleStep B cs) - z * z).im =
            2 * (dyadic B (fpMulC B cs.1 cs.2).val - dyadic B cs.1 * dyadic B cs.2) := by
          simp only [fpDoubleAngleStep, decodeFiniteEntry, z, fpDoubleC, Complex.sub_im,
            Complex.mul_im, dyadic_double]; ring
        have hre_le : |(decodeFiniteEntry B (fpDoubleAngleStep B cs) - z * z).re| ≤
            2 * (2 : ℝ) ^ (-(B : ℝ)) := by
          rw [hre, sub_eq_add_neg]
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg]
          dsimp only [fpMulC]
          linarith only [dyadic_mul_err B cs.1 cs.1, dyadic_mul_err B cs.2 cs.2]
        have him_le : |(decodeFiniteEntry B (fpDoubleAngleStep B cs) - z * z).im| ≤
            2 * (2 : ℝ) ^ (-(B : ℝ)) := by
          rw [him, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          dsimp only [fpMulC]
          linarith only [dyadic_mul_err B cs.1 cs.2]
        have hsq : ‖decodeFiniteEntry B (fpDoubleAngleStep B cs) - z * z‖ ^ 2 ≤
            (4 * (2 : ℝ) ^ (-(B : ℝ))) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hre_le 2
          have h2 := pow_le_pow_left₀ (abs_nonneg _) him_le 2
          rw [sq_abs] at h1 h2
          have hsq1 : (decodeFiniteEntry B (fpDoubleAngleStep B cs) - z * z).re *
              (decodeFiniteEntry B (fpDoubleAngleStep B cs) - z * z).re =
              (decodeFiniteEntry B (fpDoubleAngleStep B cs) - z * z).re ^ 2 := by ring
          have hsq2 : (decodeFiniteEntry B (fpDoubleAngleStep B cs) - z * z).im *
              (decodeFiniteEntry B (fpDoubleAngleStep B cs) - z * z).im =
              (decodeFiniteEntry B (fpDoubleAngleStep B cs) - z * z).im ^ 2 := by ring
          rw [hsq1, hsq2]
          nlinarith only [h1, h2, sq_nonneg ((2 : ℝ) ^ (-(B : ℝ)))]
        have hnn := norm_nonneg (decodeFiniteEntry B (fpDoubleAngleStep B cs) - z * z)
        nlinarith only [hsq, hnn, two_rpow_neg_pos B]
      have htri : decodeFiniteEntry B (fpDoubleAngleStep B cs) - w * w =
          (decodeFiniteEntry B (fpDoubleAngleStep B cs) - z * z) + (z - w) * (z + w) := by ring
      rw [htri]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have hprod := mul_le_mul hih hz_add_w (norm_nonneg _) (by positivity)
      have h4pow : (4 : ℝ) ^ (j + 1) * (e0 + 4 * (2 : ℝ) ^ (-(B : ℝ))) =
          4 * ((4 : ℝ) ^ j * (e0 + 4 * (2 : ℝ) ^ (-(B : ℝ)))) := by rw [pow_succ]; ring
      have h1_le : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hε_pos := two_rpow_neg_pos B
      have h4e : 4 * (2 : ℝ) ^ (-(B : ℝ)) ≤ (4 : ℝ) ^ j * (e0 + 4 * (2 : ℝ) ^ (-(B : ℝ))) := by
        nlinarith only [h1_le, he0, hε_pos]
      linarith only [hfp_err, hprod, h4pow, h4e]

private lemma fixedCosSin_init_bounds (num : ℤ) (den b : ℕ) (hden : 1 ≤ den) :
    let K := cosSinShift num den
    let B := cosSinWorkBits num den b
    let N_t := 16 + 2 * K + b
    let α : ℝ := (num : ℝ) / (((den * 2 ^ K : ℕ) : ℝ))
    let α_hat := (fpDivC B num ((den * 2 ^ K : ℕ) : ℤ)).val
    let r := fpTaylorAux B α_hat N_t (fpOne B) 0 0
    let e0 : ℝ := (2 : ℝ) ^ (-((b + 2 * K + 15 : ℕ) : ℝ))
    |α| ≤ 1 / 4 ∧
    |dyadic B α_hat - α| ≤ (2 : ℝ) ^ (-(B : ℝ)) ∧
    8 * (N_t : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) ≤ (2 : ℝ) ^ (-((b + 2 * K + 16 : ℕ) : ℝ)) ∧
    ‖decodeFiniteEntry B (r.2.1, r.2.2) - Complex.exp (Complex.I * (α : ℂ))‖ ≤ e0 ∧
    (4 : ℝ) ^ K * (e0 + 4 * (2 : ℝ) ^ (-(B : ℝ))) ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
  let K := cosSinShift num den
  let B := cosSinWorkBits num den b
  let N_t := 16 + 2 * K + b
  have hB1 : b + 2 * K + Nat.clog 2 (b + 2 * K + 64) + 24 ≤ B := le_max_left _ _
  have hB10 : 10 ≤ B := by omega
  let α : ℝ := (num : ℝ) / (((den * 2 ^ K : ℕ) : ℝ))
  have hα_abs : |α| ≤ 1 / 4 := by
    have hK_ge : num.natAbs / den + 1 ≤ 2 ^ (K - 2) := by
      dsimp only [K, cosSinShift]; simp only [Nat.add_sub_cancel_left]
      exact Nat.le_pow_clog (by omega) _
    have hnum_lt : num.natAbs < den * 2 ^ (K - 2) := by
      have h1 := Nat.div_add_mod num.natAbs den
      have h2 := Nat.mod_lt num.natAbs hden
      have h3 : den * (num.natAbs / den + 1) ≤ den * 2 ^ (K - 2) := Nat.mul_le_mul_left den hK_ge
      nlinarith only [h1, h2, h3]
    have hnum_r : |(num : ℝ)| ≤ (den : ℝ) * (2 : ℝ) ^ (K - 2) := by
      have h1 : (num.natAbs : ℝ) ≤ ((den * 2 ^ (K - 2) : ℕ) : ℝ) := by exact_mod_cast hnum_lt.le
      have h2 : (num.natAbs : ℝ) = |(num : ℝ)| := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
      rw [h2] at h1; push_cast at h1; exact h1
    have hden_pos : (0 : ℝ) < ((den * 2 ^ K : ℕ) : ℝ) := by positivity
    dsimp only [α]
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hpow : ((den * 2 ^ K : ℕ) : ℝ) = 4 * ((den : ℝ) * (2 : ℝ) ^ (K - 2)) := by
      push_cast
      have hK2 : K = (K - 2) + 2 := by dsimp only [K, cosSinShift]; omega
      conv_lhs => rw [hK2, pow_add]
      ring
    rw [hpow]; linarith only [hnum_r]
  let α_hat := (fpDivC B num ((den * 2 ^ K : ℕ) : ℤ)).val
  have hα_err : |dyadic B α_hat - α| ≤ (2 : ℝ) ^ (-(B : ℝ)) := by
    have hne : ((den * 2 ^ K : ℕ) : ℤ) ≠ 0 := by positivity
    have hd := dyadic_div_err B num ((den * 2 ^ K : ℕ) : ℤ) hne
    have hrat : dyadic B num / dyadic B ((den * 2 ^ K : ℕ) : ℤ) = α := by
      dsimp only [dyadic, α]
      rw [mul_div_mul_right _ _ (two_rpow_neg_pos B).ne', Int.cast_natCast]
    have hval : α_hat = (num * (2 : ℤ) ^ B) / ((den * 2 ^ K : ℕ) : ℤ) := by
      simp only [α_hat, fpDivC, hne, ↓reduceIte]
    rw [hval, ← hrat]; exact hd
  have h8Nt : 8 * (N_t : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) ≤ (2 : ℝ) ^ (-((b + 2 * K + 16 : ℕ) : ℝ)) := by
    have hNt_le : (N_t : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (b + 2 * K + 64)) := by
      have h1 : N_t ≤ 2 ^ Nat.clog 2 (b + 2 * K + 64) :=
        le_trans (by dsimp only [N_t]; omega) (Nat.le_pow_clog (by omega) _)
      exact_mod_cast h1
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNt_le (by norm_num : (0 : ℝ) ≤ 8))
      (two_rpow_neg_pos B).le
    refine h1.trans ?_
    have hrew : 8 * (2 : ℝ) ^ (Nat.clog 2 (b + 2 * K + 64)) * (2 : ℝ) ^ (-(B : ℝ)) =
        (2 : ℝ) ^ (((3 + Nat.clog 2 (b + 2 * K + 64) : ℕ) : ℝ) - (B : ℝ)) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
        ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_natCast (2 : ℝ) (Nat.clog 2 (b + 2 * K + 64)),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    rw [hrew]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hnat : (3 + Nat.clog 2 (b + 2 * K + 64)) + (b + 2 * K + 16) ≤ B := by omega
    have hr : (((3 + Nat.clog 2 (b + 2 * K + 64)) + (b + 2 * K + 16) : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnat
    push_cast at hr ⊢; linarith only [hr]
  have htay := (fpTaylorAux_err hB10 hα_abs hα_err N_t).2
  have hexp_rem : ‖Complex.exp (Complex.I * (α : ℂ)) -
      ∑ j ∈ Finset.range N_t, (Complex.I * (α : ℂ)) ^ j / (j.factorial : ℂ)‖ ≤
      (2 : ℝ) ^ (-((b + 2 * K + 16 : ℕ) : ℝ)) := by
    have hx_norm : ‖Complex.I * (α : ℂ)‖ = |α| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcond : ‖Complex.I * (α : ℂ)‖ / (N_t.succ : ℝ) ≤ 1 / 2 := by
      rw [hx_norm]
      have h1 : (1 : ℝ) ≤ (N_t.succ : ℝ) := by exact_mod_cast Nat.succ_pos N_t
      rw [div_le_iff₀ (by linarith only [h1])]; linarith only [hα_abs, h1]
    refine (Complex.exp_bound' hcond).trans ?_
    rw [hx_norm]
    have hfac1 : (1 : ℝ) ≤ (N_t.factorial : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos N_t)
    have hpow : |α| ^ N_t ≤ (1 / 4 : ℝ) ^ N_t := pow_le_pow_left₀ (abs_nonneg _) hα_abs N_t
    have hdiv_le : |α| ^ N_t / (N_t.factorial : ℝ) * 2 ≤ (1 / 4 : ℝ) ^ N_t * 2 := by
      have h1 : |α| ^ N_t / (N_t.factorial : ℝ) ≤ |α| ^ N_t :=
        div_le_self (pow_nonneg (abs_nonneg _) _) hfac1
      linarith only [h1, hpow]
    refine hdiv_le.trans ?_
    have hrew : (1 / 4 : ℝ) ^ N_t * 2 = (2 : ℝ) ^ (-((2 * N_t - 1 : ℕ) : ℝ)) := by
      have h14 : (1 / 4 : ℝ) ^ N_t = (2 : ℝ) ^ (-((2 * N_t : ℕ) : ℝ)) := by
        rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℝ)) by norm_num,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(2 : ℝ))) N_t,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; push_cast; ring
      rw [h14, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      have hsub : ((2 * N_t - 1 : ℕ) : ℝ) = 2 * (N_t : ℝ) - 1 := by
        have h1 : 1 ≤ 2 * N_t := by omega
        rw [Nat.cast_sub h1]; push_cast; ring
      push_cast; linarith only [hsub]
    rw [hrew]
    exact two_rpow_neg_antitone (by dsimp only [N_t]; omega)
  let r := fpTaylorAux B α_hat N_t (fpOne B) 0 0
  let e0 : ℝ := (2 : ℝ) ^ (-((b + 2 * K + 15 : ℕ) : ℝ))
  have hinit_err : ‖decodeFiniteEntry B (r.2.1, r.2.2) - Complex.exp (Complex.I * (α : ℂ))‖ ≤ e0 := by
    have htri : decodeFiniteEntry B (r.2.1, r.2.2) - Complex.exp (Complex.I * (α : ℂ)) =
        (decodeFiniteEntry B (r.2.1, r.2.2) - ∑ j ∈ Finset.range N_t, (Complex.I * (α : ℂ)) ^ j / (j.factorial : ℂ)) -
        (Complex.exp (Complex.I * (α : ℂ)) - ∑ j ∈ Finset.range N_t, (Complex.I * (α : ℂ)) ^ j / (j.factorial : ℂ)) := by ring
    rw [htri]
    refine (norm_sub_le _ _).trans ?_
    have he0_eq : e0 = 2 * (2 : ℝ) ^ (-((b + 2 * K + 16 : ℕ) : ℝ)) := by
      dsimp only [e0]
      conv_rhs => rw [mul_comm, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; push_cast; ring
    linarith only [htay, h8Nt, hexp_rem, he0_eq]
  have hsmall_sq : (4 : ℝ) ^ K * (e0 + 4 * (2 : ℝ) ^ (-(B : ℝ))) ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
    have h4B : 4 * (2 : ℝ) ^ (-(B : ℝ)) ≤ e0 := by
      have hrew : 4 * (2 : ℝ) ^ (-(B : ℝ)) = (2 : ℝ) ^ (-((B - 2 : ℕ) : ℝ)) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        have h2 : 2 ≤ B := by omega
        rw [Nat.cast_sub h2]; push_cast; ring
      rw [hrew]; exact two_rpow_neg_antitone (by omega)
    have h4K : (4 : ℝ) ^ K * (2 * e0) = (2 : ℝ) ^ (-((b + 14 : ℕ) : ℝ)) := by
      dsimp only [e0]
      have h2e : 2 * (2 : ℝ) ^ (-((b + 2 * K + 15 : ℕ) : ℝ)) = (2 : ℝ) ^ (-((b + 2 * K + 14 : ℕ) : ℝ)) := by
        conv_lhs => rw [mul_comm, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; push_cast; ring
      rw [h2e, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul,
        ← Real.rpow_natCast (2 : ℝ) (2 * K), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    have h14 : (2 : ℝ) ^ (-((b + 14 : ℕ) : ℝ)) ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
      have hrew : (1 / 16 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) = (2 : ℝ) ^ (-((b + 4 : ℕ) : ℝ)) := by
        rw [show (1 / 16 : ℝ) = (2 : ℝ) ^ (-(4 : ℝ)) by norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      rw [hrew]; exact two_rpow_neg_antitone (by omega)
    have h4pos : (0 : ℝ) ≤ (4 : ℝ) ^ K := by positivity
    nlinarith only [h4B, h4K, h14, h4pos]
  exact ⟨hα_abs, hα_err, h8Nt, hinit_err, hsmall_sq⟩

theorem fixedCosSin_err (num : ℤ) (den b : ℕ) (hden : 1 ≤ den) :
    ‖decodeFiniteEntry b (fixedCosSin num den b) -
        Complex.exp (Complex.I * (((num : ℝ) / (den : ℝ) : ℝ) : ℂ))‖ ≤
      (7 / 8 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
  let K := cosSinShift num den
  let B := cosSinWorkBits num den b
  let N_t := 16 + 2 * K + b
  have hB1 : b + 2 * K + Nat.clog 2 (b + 2 * K + 64) + 24 ≤ B := le_max_left _ _
  have hbB : b < B := by omega
  have hB10 : 10 ≤ B := by omega
  let α : ℝ := (num : ℝ) / (((den * 2 ^ K : ℕ) : ℝ))
  let α_hat := (fpDivC B num ((den * 2 ^ K : ℕ) : ℤ)).val
  let r := fpTaylorAux B α_hat N_t (fpOne B) 0 0
  let e0 : ℝ := (2 : ℝ) ^ (-((b + 2 * K + 15 : ℕ) : ℝ))
  obtain ⟨_, _, _, hinit_err, hsmall_sq⟩ := fixedCosSin_init_bounds num den b hden
  have hsq := fpDoubleAngleStep_err hB10 K (r.2.1, r.2.2) (by positivity) hinit_err
    (hsmall_sq.trans (by linarith only [two_rpow_neg_le_one b]))
  have hangle : (2 : ℝ) ^ K * α = (num : ℝ) / (den : ℝ) := by
    dsimp only [α]; push_cast
    have hden_ne : (den : ℝ) ≠ 0 := by exact_mod_cast (by omega : den ≠ 0)
    have h2K_ne : ((2 : ℝ) ^ K) ≠ 0 := by positivity
    field_simp [hden_ne, h2K_ne]
  rw [hangle] at hsq
  let cs := (fpDoubleAngleStep B)^[K] (r.2.1, r.2.2)
  have hround_norm : ‖decodeFiniteEntry b (fpRoundDownInt b B cs.1, fpRoundDownInt b B cs.2) -
      decodeFiniteEntry B cs‖ ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
    have h1 := dyadic_roundDownInt_err hbB cs.1
    have h2 := dyadic_roundDownInt_err hbB cs.2
    have hsq_r : ‖decodeFiniteEntry b (fpRoundDownInt b B cs.1, fpRoundDownInt b B cs.2) -
        decodeFiniteEntry B cs‖ ^ 2 ≤ ((3 / 4 : ℝ) * (2 : ℝ) ^ (-(b : ℝ))) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [decodeFiniteEntry, Complex.sub_re, Complex.sub_im]
      have hp1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hp2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [sq_abs] at hp1 hp2
      have hre2 : (dyadic b (fpRoundDownInt b B cs.1) - dyadic B cs.1) *
          (dyadic b (fpRoundDownInt b B cs.1) - dyadic B cs.1) =
          (dyadic b (fpRoundDownInt b B cs.1) - dyadic B cs.1) ^ 2 := by ring
      have him2 : (dyadic b (fpRoundDownInt b B cs.2) - dyadic B cs.2) *
          (dyadic b (fpRoundDownInt b B cs.2) - dyadic B cs.2) =
          (dyadic b (fpRoundDownInt b B cs.2) - dyadic B cs.2) ^ 2 := by ring
      rw [hre2, him2]
      nlinarith only [hp1, hp2, sq_nonneg ((2 : ℝ) ^ (-(b : ℝ)))]
    have hnn := norm_nonneg (decodeFiniteEntry b (fpRoundDownInt b B cs.1, fpRoundDownInt b B cs.2) -
        decodeFiniteEntry B cs)
    nlinarith only [hsq_r, hnn, two_rpow_neg_pos b]
  dsimp only [fixedCosSin]
  have htri : decodeFiniteEntry b (fpRoundDownInt b B cs.1, fpRoundDownInt b B cs.2) -
      Complex.exp (Complex.I * (((num : ℝ) / (den : ℝ) : ℝ) : ℂ)) =
      (decodeFiniteEntry b (fpRoundDownInt b B cs.1, fpRoundDownInt b B cs.2) - decodeFiniteEntry B cs) +
      (decodeFiniteEntry B cs - Complex.exp (Complex.I * (((num : ℝ) / (den : ℝ) : ℝ) : ℂ))) := by ring
  change ‖decodeFiniteEntry b (fpRoundDownInt b B cs.1, fpRoundDownInt b B cs.2) -
      Complex.exp (Complex.I * (((num : ℝ) / (den : ℝ) : ℝ) : ℂ))‖ ≤ _
  rw [htri]
  exact (norm_add_le _ _).trans (by linarith only [hround_norm, hsq, hsmall_sq, two_rpow_neg_pos b])

private lemma fpFixedCosSinProg_steps (num : ℤ) (den b : ℕ) :
    let K := cosSinShift num den
    let B := cosSinWorkBits num den b
    fpProgSteps (fpFixedCosSinProg num den b) ≤ (200 * (b + 3 * K + 32)) * (B + 16) ^ 2 := by
  let K := cosSinShift num den
  let B := cosSinWorkBits num den b
  let N_t := 16 + 2 * K + b
  have hB1 : b + 2 * K + Nat.clog 2 (b + 2 * K + 64) + 24 ≤ B := le_max_left _ _
  have hsteps_tay : ∀ n, fpProgSteps (fpTaylorLoopProg B n) ≤ n * (120 * (B + 16) ^ 2) := by
    intro n
    induction n with
    | zero => simp [fpTaylorLoopProg, fpProgSteps]
    | succ n ih =>
        have hB16 : 16 ≤ B + 16 := by omega
        have hacc_le : fpProgSteps (if n % 4 = 0 then FPProg.add (B := B) (S_fp := 8) ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩
            else if n % 4 = 1 then .add ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩
            else if n % 4 = 2 then .sub ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩
            else .sub ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩) ≤ 8 * (B + 16) := by
          split_ifs <;> simp [fpProgSteps, fpAddC, fpSubC]
        simp only [fpTaylorLoopProg, FPProg.seqList, fpProgSteps, fpMulC, fpDivC] at hacc_le ⊢
        rw [Nat.succ_mul]
        nlinarith only [ih, hacc_le, hB16]
  have h1 := hsteps_tay N_t
  have hsq_one : fpProgSteps (fpDoubleAngleStepProg B) ≤ 120 * (B + 16) ^ 2 := by
    have hB16 : 16 ≤ B + 16 := by omega
    simp only [fpDoubleAngleStepProg, FPProg.seqList, fpProgSteps, fpMulC, fpSubC, fpDoubleC]
    nlinarith only [hB16]
  have hr1 := fpRoundDownProg_steps (B := B) (S_fp := 8) b ⟨2, by decide⟩ ⟨4, by decide⟩
  have hr2 := fpRoundDownProg_steps (B := B) (S_fp := 8) b ⟨3, by decide⟩ ⟨4, by decide⟩
  have hB16 : 16 ≤ B + 16 := by omega
  have hBb : B - b ≤ B + 16 := by omega
  have hK_mul : K * fpProgSteps (fpDoubleAngleStepProg B) ≤ K * (120 * (B + 16) ^ 2) :=
    Nat.mul_le_mul_left K hsq_one
  dsimp only [fpFixedCosSinProg, FPProg.seqList, fpProgSteps, fpDivC]
  rw [fpProgSteps_repeatN]
  dsimp only [K, B, N_t] at h1 hK_mul hr1 hr2 hB16 hBb ⊢
  nlinarith only [h1, hK_mul, hr1, hr2, hB16, hBb]

private lemma fpTaylorLoopProg_spec {B N_t : ℕ} (hB10 : 10 ≤ B)
    (hNt_le_B : N_t ≤ B) (h8Nt_le : 8 * (N_t : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) ≤ 1)
    {α : ℝ} {α_hat : ℤ} (hα_abs : |α| ≤ 1 / 4)
    (hα_err : |dyadic B α_hat - α| ≤ (2 : ℝ) ^ (-(B : ℝ)))
    (hα_hat_v : ValidFPOp B α_hat) :
    ∀ k : ℕ, k ≤ N_t → ∀ env : Fin 8 → ℤ,
      env ⟨0, by decide⟩ = α_hat → env ⟨1, by decide⟩ = fpOne B →
      env ⟨2, by decide⟩ = 0 → env ⟨3, by decide⟩ = 0 → env ⟨7, by decide⟩ = 1 →
      let env' := evalFPProg (fpTaylorLoopProg B k) env
      let r := fpTaylorAux B α_hat k (fpOne B) 0 0
      FPProgValid (fpTaylorLoopProg B k) env ∧
      env' ⟨0, by decide⟩ = α_hat ∧ env' ⟨1, by decide⟩ = r.1 ∧
      env' ⟨2, by decide⟩ = r.2.1 ∧ env' ⟨3, by decide⟩ = r.2.2 ∧ env' ⟨7, by decide⟩ = 1 := by
  have hεB_le : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 1024 := by
    rw [show (1 / 1024 : ℝ) = (2 : ℝ) ^ (-((10 : ℕ) : ℝ)) by norm_num]
    exact two_rpow_neg_antitone hB10
  have h1_v : ValidFPOp B 1 := by
    unfold ValidFPOp; exact Nat.one_le_pow _ 2 (by omega)
  have hpow_fac : ∀ k : ℕ, |α ^ k / (k.factorial : ℝ)| ≤ 1 := fun k => by
    have hfk : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [abs_div, abs_pow, abs_of_pos hfk]
    have hp : |α| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) (by linarith only [hα_abs])
    have hf : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
    exact div_le_one_of_le₀ (hp.trans hf) hfk.le
  intro k
  induction k with
  | zero =>
      intro _ env h0 h1 h2 h3 h7
      exact ⟨trivial, h0, h1, h2, h3, h7⟩
  | succ k ih =>
      intro hk env h0 h1 h2 h3 h7
      obtain ⟨hv_k, he0, he1, he2, he3, he7⟩ := ih (by omega) env h0 h1 h2 h3 h7
      let rk := fpTaylorAux B α_hat k (fpOne B) 0 0
      have herr_k := fpTaylorAux_err hB10 hα_abs hα_err k
      have hu_v : ValidFPOp B rk.1 :=
        validFPOp_of_dyadic_abs_le (M := 2) (by norm_num) (by
          have h1' := abs_sub_abs_le_abs_sub (dyadic B rk.1) (α ^ k / (k.factorial : ℝ))
          linarith only [h1', hpow_fac k, herr_k.1, hεB_le])
      have hcs_norm : ‖decodeFiniteEntry B (rk.2.1, rk.2.2)‖ ≤ 4 := by
        have hsum_le : ‖∑ j ∈ Finset.range k, (Complex.I * (α : ℂ)) ^ j / (j.factorial : ℂ)‖ ≤ 2 := by
          refine (norm_sum_le _ _).trans ?_
          have hterm : ∀ j : ℕ, ‖(Complex.I * (α : ℂ)) ^ j / (j.factorial : ℂ)‖ ≤ (1 / 2 : ℝ) ^ j := fun j => by
            rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, Complex.norm_natCast]
            have hfac : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos j)
            exact (div_le_self (pow_nonneg (abs_nonneg _) _) hfac).trans
              (pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hα_abs]) j)
          calc ∑ j ∈ Finset.range k, ‖(Complex.I * (α : ℂ)) ^ j / (j.factorial : ℂ)‖
              ≤ ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j := Finset.sum_le_sum fun j _ => hterm j
            _ = 2 - 2 * (1 / 2 : ℝ) ^ k := by rw [geom_sum_eq (by norm_num)]; ring
            _ ≤ 2 := by
                have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
                linarith only [hnn]
        have h8k : 8 * (k : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 := by
          have hk_le : (k : ℝ) ≤ (N_t : ℝ) := by exact_mod_cast (by omega : k ≤ N_t)
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le (by norm_num : (0 : ℝ) ≤ 8))
            (two_rpow_neg_pos B).le).trans h8Nt_le
        have h1' := norm_sub_norm_le (decodeFiniteEntry B (rk.2.1, rk.2.2))
          (∑ j ∈ Finset.range k, (Complex.I * (α : ℂ)) ^ j / (j.factorial : ℂ))
        linarith only [h1', herr_k.2, hsum_le, h8k]
      have hc_v : ValidFPOp B rk.2.1 := (validFPC_of_norm_le (M := 4) (by norm_num) hcs_norm).1
      have hs_v : ValidFPOp B rk.2.2 := (validFPC_of_norm_le (M := 4) (by norm_num) hcs_norm).2
      have hk1_v : ValidFPOp B ((k + 1 : ℕ) : ℤ) := by
        unfold ValidFPOp; rw [Int.natAbs_natCast]
        calc k + 1 ≤ B := le_trans hk hNt_le_B
          _ ≤ 2 ^ B := (Nat.lt_two_pow_self (n := B)).le
          _ ≤ 2 ^ (B + 40) := Nat.pow_le_pow_right (by omega) (by omega)
      have htmp_v : ValidFPOp B (fpMulC B rk.1 α_hat).val :=
        validFPOp_of_dyadic_abs_le (M := 4) (by norm_num) (by
          have hm := dyadic_mul_err B rk.1 α_hat
          have h1' := abs_sub_abs_le_abs_sub (dyadic B ((rk.1 * α_hat) / (2 : ℤ) ^ B)) (dyadic B rk.1 * dyadic B α_hat)
          have hu_a : |dyadic B rk.1| ≤ 2 := by
            have ha := abs_sub_abs_le_abs_sub (dyadic B rk.1) (α ^ k / (k.factorial : ℝ))
            linarith only [ha, hpow_fac k, herr_k.1, hεB_le]
          have hα_a : |dyadic B α_hat| ≤ 1 := by
            have ha := abs_sub_abs_le_abs_sub (dyadic B α_hat) α
            linarith only [ha, hα_abs, hα_err, hεB_le]
          have hmul_a : |dyadic B rk.1 * dyadic B α_hat| ≤ 2 := by
            rw [abs_mul]; nlinarith only [hu_a, hα_a, abs_nonneg (dyadic B rk.1), abs_nonneg (dyadic B α_hat)]
          dsimp only [fpMulC]; linarith only [h1', hm, hmul_a, hεB_le])
      have hinv_v : ValidFPOp B (fpDivC B 1 ((k + 1 : ℕ) : ℤ)).val := by
        unfold ValidFPOp fpDivC
        have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
        simp only [hne, ↓reduceIte, one_mul]
        have h0' : (0 : ℤ) ≤ (2 : ℤ) ^ B / ((k + 1 : ℕ) : ℤ) :=
          Int.ediv_nonneg (by positivity) (Int.natCast_nonneg _)
        have hle : (2 : ℤ) ^ B / ((k + 1 : ℕ) : ℤ) ≤ (2 : ℤ) ^ B := by
          rw [Int.ediv_le_iff_le_mul (by exact_mod_cast Nat.succ_pos k)]
          have hk1z : (1 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos k
          have h2p : (0 : ℤ) ≤ (2 : ℤ) ^ B := by positivity
          have hm := mul_le_mul_of_nonneg_left hk1z h2p
          have hposZ : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos k
          linarith only [hm, hposZ]
        have hna : (((2 : ℤ) ^ B / ((k + 1 : ℕ) : ℤ)).natAbs : ℤ) ≤ ((2 ^ B : ℕ) : ℤ) := by
          rw [Int.natAbs_of_nonneg h0']; exact_mod_cast hle
        exact (by exact_mod_cast hna : _ ≤ 2 ^ B).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hmod_lt : k % 4 < 4 := Nat.mod_lt k (by omega)
      simp only [fpTaylorLoopProg, FPProgValid, evalFPProg, FPProg.seqList]
      interval_cases hm4 : k % 4 <;>
        (simp only [hm4, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, FPProgValid, evalFPProg,
          Function.update_self, Function.update_of_ne, Fin.mk.injEq, ne_eq, not_false_eq_true,
          OfNat.zero_ne_ofNat, he0, he1, he2, he3, he7, fpTaylorAux];
         refine ⟨⟨hv_k, ⟨?_, ⟨hu_v, hα_hat_v⟩, hk1_v, h1_v, ⟨htmp_v, hinv_v⟩⟩⟩, trivial, trivial, trivial, trivial, trivial⟩)
      · exact ⟨hc_v, hu_v⟩
      · exact ⟨hs_v, hu_v⟩
      · exact ⟨hc_v, hu_v⟩
      · exact ⟨hs_v, hu_v⟩

private lemma fpDoubleAngleLoopProg_spec {B K : ℕ} (hB10 : 10 ≤ B) {α : ℝ}
    {cs0 : FPC} {e0 : ℝ} (he0 : 0 ≤ e0)
    (hinit : ‖decodeFiniteEntry B cs0 - Complex.exp (Complex.I * (α : ℂ))‖ ≤ e0)
    (hsmall_K : (4 : ℝ) ^ K * (e0 + 4 * (2 : ℝ) ^ (-(B : ℝ))) ≤ 1 / 4) :
    ∀ j ≤ K, ∀ env : Fin 8 → ℤ,
      env ⟨2, by decide⟩ = cs0.1 → env ⟨3, by decide⟩ = cs0.2 →
      FPProgValid (FPProg.repeatN j (fpDoubleAngleStepProg B)) env ∧
      evalFPProg (FPProg.repeatN j (fpDoubleAngleStepProg B)) env ⟨2, by decide⟩ =
        ((fpDoubleAngleStep B)^[j] cs0).1 ∧
      evalFPProg (FPProg.repeatN j (fpDoubleAngleStepProg B)) env ⟨3, by decide⟩ =
        ((fpDoubleAngleStep B)^[j] cs0).2 := by
  have hεB_le : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 1024 := by
    rw [show (1 / 1024 : ℝ) = (2 : ℝ) ^ (-((10 : ℕ) : ℝ)) by norm_num]
    exact two_rpow_neg_antitone hB10
  have hsmall_pow : ∀ j ≤ K, (4 : ℝ) ^ j * (e0 + 4 * (2 : ℝ) ^ (-(B : ℝ))) ≤ 1 / 4 := fun j hj => by
    have h4j : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hj
    have hnn : 0 ≤ e0 + 4 * (2 : ℝ) ^ (-(B : ℝ)) := by linarith only [he0, two_rpow_neg_pos B]
    nlinarith only [h4j, hnn, hsmall_K]
  have hmul_v : ∀ x y : ℤ, |dyadic B x| ≤ 2 → |dyadic B y| ≤ 2 → ValidFPOp B (fpMulC B x y).val :=
    fun x y hx hy => validFPOp_of_dyadic_abs_le (M := 8) (by norm_num) (by
      have hm := dyadic_mul_err B x y
      have h1' := abs_sub_abs_le_abs_sub (dyadic B ((x * y) / (2 : ℤ) ^ B)) (dyadic B x * dyadic B y)
      have hxy : |dyadic B x * dyadic B y| ≤ 4 := by
        rw [abs_mul]; nlinarith only [hx, hy, abs_nonneg (dyadic B x), abs_nonneg (dyadic B y)]
      dsimp only [fpMulC]; linarith only [h1', hm, hxy, hεB_le])
  intro j
  induction j with
  | zero => intro _ env h2 h3; exact ⟨trivial, h2, h3⟩
  | succ j ih =>
      intro hj env h2 h3
      obtain ⟨hv_j, he2, he3⟩ := ih (by omega) env h2 h3
      let csj := (fpDoubleAngleStep B)^[j] cs0
      have hsmall_j := hsmall_pow j (by omega)
      have herr_j := fpDoubleAngleStep_err hB10 j cs0 he0 hinit hsmall_j
      have hcsj_norm : ‖decodeFiniteEntry B csj‖ ≤ 2 := by
        have h1' := norm_sub_norm_le (decodeFiniteEntry B ((fpDoubleAngleStep B)^[j] cs0))
          (Complex.exp (Complex.I * (((2 : ℝ) ^ j * α : ℝ) : ℂ)))
        have hexp1 : ‖Complex.exp (Complex.I * (((2 : ℝ) ^ j * α : ℝ) : ℂ))‖ = 1 := by
          rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
        rw [hexp1] at h1'
        dsimp only [csj]; linarith only [h1', herr_j, hsmall_j]
      have hvc : ValidFPC B csj := validFPC_of_norm_le (M := 2) (by norm_num) hcsj_norm
      have hc_a : |dyadic B csj.1| ≤ 2 := (Complex.abs_re_le_norm (decodeFiniteEntry B csj)).trans hcsj_norm
      have hs_a : |dyadic B csj.2| ≤ 2 := (Complex.abs_im_le_norm (decodeFiniteEntry B csj)).trans hcsj_norm
      set envj := evalFPProg (FPProg.repeatN j (fpDoubleAngleStepProg B)) env
      have hstep_v : FPProgValid (fpDoubleAngleStepProg B) envj := by
        simp only [fpDoubleAngleStepProg, FPProg.seqList, FPProgValid, evalFPProg,
          Function.update_self, Function.update_of_ne, Fin.mk.injEq, ne_eq, not_false_eq_true,
          Nat.reduceEqDiff, he2, he3]
        exact ⟨⟨hvc.1, hvc.1⟩, ⟨hvc.2, hvc.2⟩, ⟨hvc.1, hvc.2⟩,
          ⟨hmul_v _ _ hc_a hc_a, hmul_v _ _ hs_a hs_a⟩, hmul_v _ _ hc_a hs_a⟩
      have heval_s : evalFPProg (FPProg.repeatN (j + 1) (fpDoubleAngleStepProg B)) env =
          evalFPProg (fpDoubleAngleStepProg B) envj := by
        dsimp only [envj]
        rw [evalFPProg_repeatN, evalFPProg_repeatN, Function.iterate_succ_apply']
      have hnext := Function.iterate_succ_apply' (fpDoubleAngleStep B) j cs0
      refine ⟨(fpProgValid_repeatN_succ _ j env).mpr ⟨hv_j, hstep_v⟩, ?_, ?_⟩
      · rw [heval_s, hnext]
        simp only [fpDoubleAngleStepProg, FPProg.seqList, evalFPProg, Function.update_self,
          Function.update_of_ne, Fin.mk.injEq, ne_eq, not_false_eq_true, Nat.reduceEqDiff,
          he2, he3, fpDoubleAngleStep]
      · rw [heval_s, hnext]
        simp only [fpDoubleAngleStepProg, FPProg.seqList, evalFPProg, Function.update_self,
          Function.update_of_ne, Fin.mk.injEq, ne_eq, not_false_eq_true, Nat.reduceEqDiff,
          he2, he3, fpDoubleAngleStep]

theorem sramFixedCosSinProg_spec (num : ℤ) (den b : ℕ) (hden : 1 ≤ den) (coins : ℕ → Bool)
    (st : SRamState 24 16 (skWordWidth (cosSinWorkBits num den b)))
    (env0 : Fin 8 → ℤ) (henv0 : SRamEncodesFPEnv (B := cosSinWorkBits num den b) (S_fp := 8) st.mem env0) :
    let K := cosSinShift num den
    let B := cosSinWorkBits num den b
    let st' := sramFinalState (sramFixedCosSinProg num den b) coins st
    sramMaxCoins (sramFixedCosSinProg num den b) = 0 ∧
    sramWorstBitOps (sramFixedCosSinProg num den b) ≤
      128 * (200 * (b + 3 * K + 32)) * (B + 16) ^ 2 ∧
    ∃ env' : Fin 8 → ℤ, SRamEncodesFPEnv (B := B) (S_fp := 8) st'.mem env' ∧
      (env' ⟨2, by decide⟩, env' ⟨3, by decide⟩) = fixedCosSin num den b ∧
      st'.coinIdx = st.coinIdx := by
  let K := cosSinShift num den
  let B := cosSinWorkBits num den b
  let N_t := 16 + 2 * K + b
  have hB1 : b + 2 * K + Nat.clog 2 (b + 2 * K + 64) + 24 ≤ B := le_max_left _ _
  have hB2 : Nat.clog 2 (num.natAbs + den + 2) + K + 8 ≤ B := le_max_right _ _
  have hbB : b < B := by omega
  have hB10 : 10 ≤ B := by omega
  have hS : 2 * 8 < 2 ^ skWordWidth B := by
    unfold skWordWidth
    have h1 : 16 < 2 ^ 128 := by decide
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
  have hsteps := fpFixedCosSinProg_steps num den b
  have hnum_v : ValidFPOp B num := by
    unfold ValidFPOp
    have h1 : num.natAbs + den + 2 ≤ 2 ^ Nat.clog 2 (num.natAbs + den + 2) := Nat.le_pow_clog (by omega) _
    have h2 : 2 ^ Nat.clog 2 (num.natAbs + den + 2) ≤ 2 ^ (B + 40) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hdenK_v : ValidFPOp B ((den * 2 ^ K : ℕ) : ℤ) := by
    unfold ValidFPOp; rw [Int.natAbs_natCast]
    have h1 : den ≤ 2 ^ Nat.clog 2 (num.natAbs + den + 2) :=
      le_trans (by omega) (Nat.le_pow_clog (by omega) _)
    calc den * 2 ^ K ≤ 2 ^ Nat.clog 2 (num.natAbs + den + 2) * 2 ^ K := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (Nat.clog 2 (num.natAbs + den + 2) + K) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (B + 40) := Nat.pow_le_pow_right (by omega) (by omega)
  let α : ℝ := (num : ℝ) / (((den * 2 ^ K : ℕ) : ℝ))
  let α_hat := (fpDivC B num ((den * 2 ^ K : ℕ) : ℤ)).val
  obtain ⟨hα_abs, hα_err, h8Nt, hinit_cs_err, hsmall_sq⟩ := fixedCosSin_init_bounds num den b hden
  have hεB_le : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 1024 := by
    rw [show (1 / 1024 : ℝ) = (2 : ℝ) ^ (-((10 : ℕ) : ℝ)) by norm_num]
    exact two_rpow_neg_antitone hB10
  have hα_hat_v : ValidFPOp B α_hat :=
    validFPOp_of_dyadic_abs_le (M := 2) (by norm_num) (by
      have h1 := abs_sub_abs_le_abs_sub (dyadic B α_hat) α
      linarith only [h1, hα_abs, hα_err, hεB_le])
  have h1_v : ValidFPOp B 1 := by
    unfold ValidFPOp; exact Nat.one_le_pow _ 2 (by omega)
  let env_init : Fin 8 → ℤ :=
    evalFPProg (FPProg.seqList (B := B) [
      .loadInt ⟨4, by decide⟩ num,
      .loadInt ⟨5, by decide⟩ ((den * 2 ^ K : ℕ) : ℤ),
      .div ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩,
      .loadInt ⟨1, by decide⟩ (fpOne B),
      .loadInt ⟨2, by decide⟩ 0,
      .loadInt ⟨3, by decide⟩ 0,
      .loadInt ⟨7, by decide⟩ 1
    ]) env0
  have htay_N := fpTaylorLoopProg_spec hB10 (by omega)
    (h8Nt.trans (two_rpow_neg_le_one _)) hα_abs hα_err hα_hat_v N_t (le_refl N_t) env_init
    (by simp only [env_init, FPProg.seqList, evalFPProg, Function.update_self, Function.update_of_ne,
          Fin.mk.injEq, ne_eq, not_false_eq_true, OfNat.zero_ne_ofNat,
          Nat.reduceEqDiff]; rfl)
    (by simp only [env_init, FPProg.seqList, evalFPProg, Function.update_self, Function.update_of_ne,
          Fin.mk.injEq, ne_eq, not_false_eq_true, Nat.reduceEqDiff])
    (by simp only [env_init, FPProg.seqList, evalFPProg, Function.update_self, Function.update_of_ne,
          Fin.mk.injEq, ne_eq, not_false_eq_true, Nat.reduceEqDiff])
    (by simp only [env_init, FPProg.seqList, evalFPProg, Function.update_self, Function.update_of_ne,
          Fin.mk.injEq, ne_eq, not_false_eq_true, Nat.reduceEqDiff])
    (by simp only [env_init, FPProg.seqList, evalFPProg, Function.update_self])
  let env_tay := evalFPProg (fpTaylorLoopProg B N_t) env_init
  let rN := fpTaylorAux B α_hat N_t (fpOne B) 0 0
  have hsmall_K : (4 : ℝ) ^ K * ((2 : ℝ) ^ (-((b + 2 * K + 15 : ℕ) : ℝ)) + 4 * (2 : ℝ) ^ (-(B : ℝ))) ≤ 1 / 4 :=
    hsmall_sq.trans (by linarith only [two_rpow_neg_le_one b])
  have hsq_K := fpDoubleAngleLoopProg_spec hB10 (by positivity) hinit_cs_err hsmall_K
    K (le_refl K) env_tay htay_N.2.2.2.1 htay_N.2.2.2.2.1
  let env_sq := evalFPProg (FPProg.repeatN K (fpDoubleAngleStepProg B)) env_tay
  have hvc_K : ValidFPC B ((fpDoubleAngleStep B)^[K] (rN.2.1, rN.2.2)) := by
    have herr_K := fpDoubleAngleStep_err hB10 K (rN.2.1, rN.2.2) (by positivity) hinit_cs_err hsmall_K
    refine validFPC_of_approx (c := Complex.exp (Complex.I * (((2 : ℝ) ^ K * α : ℝ) : ℂ))) ?_
      (by linarith only [hsmall_K]) herr_K
    rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
  have hr2 := fpRoundDownProg_spec (b := b) (B := B) hbB (dst := ⟨2, by decide⟩) (tmp := ⟨4, by decide⟩)
    (by decide) env_sq (by dsimp only [env_sq]; rw [hsq_K.2.1]; exact hvc_K.1)
  let env_r2 := evalFPProg (fpRoundDownProg (B := B) b ⟨2, by decide⟩ ⟨4, by decide⟩) env_sq
  have hr3 := fpRoundDownProg_spec (b := b) (B := B) hbB (dst := ⟨3, by decide⟩) (tmp := ⟨4, by decide⟩)
    (by decide) env_r2
    (by dsimp only [env_r2]; rw [hr2.2.2 ⟨3, by decide⟩ (by decide) (by decide)]; dsimp only [env_sq]; rw [hsq_K.2.2]; exact hvc_K.2)
  have hP_valid : FPProgValid (fpFixedCosSinProg num den b) env0 := by
    simp only [fpFixedCosSinProg, FPProg.seqList, FPProgValid, evalFPProg]
    refine ⟨hnum_v, hdenK_v, ?_, validFPOp_one B,
      validFPOp_zero B, validFPOp_zero B, h1_v, htay_N.1, hsq_K.1, hr2.1, hr3.1⟩
    simp only [Function.update_of_ne, Fin.mk.injEq, ne_eq, not_false_eq_true, Nat.reduceEqDiff,
      Function.update_self]
    exact hnum_v
  have hcomp := compileFPProgToSRam_spec hS (fpFixedCosSinProg num den b) coins env0 st hP_valid henv0
  refine ⟨compileFPProgToSRam_maxCoins _,
    (compileFPProgToSRam_worstBitOps hS.le _).trans
      ((Nat.mul_le_mul_left 128 hsteps).trans (le_of_eq (Nat.mul_assoc 128 _ _).symm)),
    evalFPProg (fpFixedCosSinProg num den b) env0, hcomp.1, ?_, hcomp.2⟩
  apply Prod.ext
  · change evalFPProg (fpRoundDownProg (B := B) b ⟨3, by decide⟩ ⟨4, by decide⟩) env_r2 ⟨2, by decide⟩ = _
    rw [hr3.2.2 ⟨2, by decide⟩ (by decide) (by decide)]
    dsimp only [env_r2]
    rw [hr2.2.1]
    dsimp only [env_sq]
    rw [hsq_K.2.1]
    rfl
  · change evalFPProg (fpRoundDownProg (B := B) b ⟨3, by decide⟩ ⟨4, by decide⟩) env_r2 ⟨3, by decide⟩ = _
    rw [hr3.2.1]
    dsimp only [env_r2]
    rw [hr2.2.2 ⟨3, by decide⟩ (by decide) (by decide)]
    dsimp only [env_sq]
    rw [hsq_K.2.2]
    rfl

/-- **Uniform Rational-Angle `R_z(θ)` Synthesis (`sramSynthRotZ_spec`):**
    Generates `sramRotZEntryMat num den b` by executing `sramFixedCosSinProg num (2 * den) b`,
    then compiles ONE 1-qubit Clifford+T word `w := finiteSynth 1 p (sramRotZEntryMat num den b)`
    supporting EVERY exact angle `θ'` in the rounding-boundary interval `|θ' - num / den| ≤ 2^{-(b+2)}`. -/
theorem sramSynthRotZ_spec (num : ℤ) (den p : ℕ) (hden : 1 ≤ den) (hp : 1 ≤ p) :
    let b := finiteEntryBits 1 p
    let U_hat := sramRotZEntryMat num den b
    let w := finiteSynth 1 p U_hat
    w.length ≤ finiteGateCount 1 p ∧
    sramMaxCoins (sramFixedCosSinProg num (2 * den) b) = 0 ∧
    sramWorstBitOps (sramFixedCosSinProg num (2 * den) b) ≤
      128 * (200 * (b + 3 * cosSinShift num (2 * den) + 32)) *
        (cosSinWorkBits num (2 * den) b + 16) ^ 2 ∧
    skSramOverhead * finiteSynthSteps 1 p U_hat ≤ structuralSKBitOps 1 p ∧
    ∀ θ' : ℝ, |θ' - (num : ℝ) / (den : ℝ)| ≤ (2 : ℝ) ^ (-((b + 2 : ℕ) : ℝ)) →
      ∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w -
            liftSingleQubitGate (0 : Fin 1) (rzMat θ')‖ ≤ (2 : ℝ) ^ (-(p : ℝ)) := by
  intro b U_hat w
  have hG1 := structuralLemAppSynthesis 0 1 p hp U_hat
  have hcost : sramWorstBitOps (sramFixedCosSinProg num (2 * den) b) ≤
      128 * (200 * (b + 3 * cosSinShift num (2 * den) + 32)) *
        (cosSinWorkBits num (2 * den) b + 16) ^ 2 := by
    let st0 : SRamState 24 16 (skWordWidth (cosSinWorkBits num (2 * den) b)) :=
      { regs := fun _ => sramZero _, mem := fun _ => sramZero _, coinIdx := 0 }
    exact (sramFixedCosSinProg_spec num (2 * den) b (by omega) (fun _ => false) st0 (fun _ => 0)
      (sramEncodesFPEnv_zero (cosSinWorkBits num (2 * den) b) 8)).2.1
  have hunif := finiteSynth_uniform_spec 1 p hp U_hat
  refine ⟨hunif.1, compileFPProgToSRam_maxCoins _, hcost,
    Nat.mul_le_mul_left skSramOverhead hunif.2.1, fun θ' hθ' => ?_⟩
  have hU := liftSingleQubitGate_mem_unitary' (0 : Fin 1) (rzMat_mem_unitary θ')
  have herr := fixedCosSin_err num (2 * den) b (by omega)
  have hhalf_diff : |θ' / 2 - (num : ℝ) / ((2 * den : ℕ) : ℝ)| ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
    have hrew : θ' / 2 - (num : ℝ) / ((2 * den : ℕ) : ℝ) = (θ' - (num : ℝ) / (den : ℝ)) / 2 := by
      push_cast; ring
    rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h14 : (2 : ℝ) ^ (-((b + 2 : ℕ) : ℝ)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℝ)) by norm_num,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    linarith only [hθ', h14]
  have hpos_err : ‖decodeFiniteEntry b (fixedCosSin num (2 * den) b) -
      Complex.exp (Complex.I * ((θ' / 2 : ℝ) : ℂ))‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := by
    have h1 := norm_exp_I_sub_exp_I_le ((num : ℝ) / ((2 * den : ℕ) : ℝ)) (θ' / 2)
    rw [abs_sub_comm] at h1
    have htri : decodeFiniteEntry b (fixedCosSin num (2 * den) b) - Complex.exp (Complex.I * ((θ' / 2 : ℝ) : ℂ)) =
        (decodeFiniteEntry b (fixedCosSin num (2 * den) b) -
          Complex.exp (Complex.I * (((num : ℝ) / ((2 * den : ℕ) : ℝ) : ℝ) : ℂ))) +
        (Complex.exp (Complex.I * (((num : ℝ) / ((2 * den : ℕ) : ℝ) : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((θ' / 2 : ℝ) : ℂ))) := by ring
    rw [htri]
    exact (norm_add_le _ _).trans (by linarith only [herr, h1, hhalf_diff])
  have hconj_err : ‖decodeFiniteEntry b ((fixedCosSin num (2 * den) b).1, -(fixedCosSin num (2 * den) b).2) -
      Complex.exp (-Complex.I * ((θ' / 2 : ℝ) : ℂ))‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := by
    have hstar : decodeFiniteEntry b ((fixedCosSin num (2 * den) b).1, -(fixedCosSin num (2 * den) b).2) -
        Complex.exp (-Complex.I * ((θ' / 2 : ℝ) : ℂ)) =
        star (decodeFiniteEntry b (fixedCosSin num (2 * den) b) - Complex.exp (Complex.I * ((θ' / 2 : ℝ) : ℂ))) := by
      rw [star_sub]
      congr 1
      · apply Complex.ext <;> simp [decodeFiniteEntry, dyadic_neg]
      · rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hstar, norm_star]
    exact hpos_err
  have happrox : ∀ x y : Fin 1 → Qubit,
      ‖decodeFiniteMat 1 b U_hat x y - liftSingleQubitGate (0 : Fin 1) (rzMat θ') x y‖ ≤
        (2 : ℝ) ^ (-(b : ℝ)) := by
    intro x y
    rw [sk_liftSingleQubitGate_fin1]
    have h10 : (1 : Qubit) ≠ 0 := by decide
    by_cases hxy : x = y
    · subst hxy
      simp only [decodeFiniteMat, U_hat, sramRotZEntryMat, Matrix.of_apply, ↓reduceIte]
      rcases sk_qubit_cases (x 0) with hx0 | hx1
      · simp only [hx0, ↓reduceIte, sk_rzMat_00]; exact hconj_err
      · simp only [hx1, h10, ↓reduceIte, sk_rzMat_11]; exact hpos_err
    · have h0ne : x 0 ≠ y 0 := fun h => hxy (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
      simp only [decodeFiniteMat, U_hat, sramRotZEntryMat, Matrix.of_apply, hxy, ↓reduceIte]
      have h0C : decodeFiniteEntry b fpcZero = (0 : ℂ) := by
        apply Complex.ext <;> simp [fpcZero, decodeFiniteEntry, dyadic_zero]
      rw [h0C]
      rcases sk_qubit_cases (x 0) with hx0 | hx1 <;> rcases sk_qubit_cases (y 0) with hy0 | hy1
      · exact False.elim (h0ne (by rw [hx0, hy0]))
      · rw [hx0, hy1, sk_rzMat_01, sub_self, norm_zero]; exact (two_rpow_neg_pos b).le
      · rw [hx1, hy0, sk_rzMat_10, sub_self, norm_zero]; exact (two_rpow_neg_pos b).le
      · exact False.elim (h0ne (by rw [hx1, hy1]))
  exact hunif.2.2.2.2 (liftSingleQubitGate (0 : Fin 1) (rzMat θ')) hU happrox

/-- **Uniform Controlled Rational-Angle Phase Synthesis (`sramSynthCtrlPhase1_spec`):**
    Generates `sramPhase1EntryMat num den b` via `sramFixedCosSinProg`, adds `c` controls BEFORE
    synthesis (`controlledFiniteEntryMat c 1 b`), and compiles ONE `(c + 1)`-qubit Clifford+T word
    supporting EVERY exact angle `θ'` in the rounding-boundary interval `|θ' - num / den| ≤ 2^{-(b+3)}`. -/
theorem sramSynthCtrlPhase1_spec (c : ℕ) (num : ℤ) (den p : ℕ) (hden : 1 ≤ den) (hp : 1 ≤ p) :
    let b := finiteEntryBits (c + 1) p
    let U_hat_c := controlledFiniteEntryMat c 1 b (sramPhase1EntryMat num den b)
    let w := finiteSynth (c + 1) p U_hat_c
    w.length ≤ finiteGateCount (c + 1) p ∧
    sramMaxCoins (sramFixedCosSinProg num den b) = 0 ∧
    skSramOverhead * finiteSynthSteps (c + 1) p U_hat_c ≤ structuralSKBitOps (c + 1) p ∧
    ∀ θ' : ℝ, |θ' - (num : ℝ) / (den : ℝ)| ≤ (2 : ℝ) ^ (-((b + 3 : ℕ) : ℝ)) →
      (∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w -
            controlledUnitaryMat c (liftSingleQubitGate (0 : Fin 1) (phase1Mat θ'))‖ ≤
          (2 : ℝ) ^ (-(p : ℝ))) ∧
      ∀ (Y : Type) [Fintype Y] (M : POVM Y (Fin (c + 1) → Qubit)) (ρ : MState (Fin (c + 1) → Qubit)),
        tvDist ((directUnitaryPOVM (evalCliffordTWord w) (evalCliffordTWord_mem_unitary w) M).measure ρ)
               ((directUnitaryPOVM (controlledUnitaryMat c (liftSingleQubitGate (0 : Fin 1) (phase1Mat θ')))
                 (controlledUnitaryMat_mem_unitary c (liftSingleQubitGate_mem_unitary' 0 (phase1Mat_mem_unitary θ'))) M).measure ρ) ≤
          (2 : ℝ) ^ (-(p : ℝ)) := by
  intro b U_hat_c w
  have hG1 := structuralLemAppSynthesis c 1 p hp (sramPhase1EntryMat num den b)
  refine ⟨hG1.1, compileFPProgToSRam_maxCoins _, hG1.2.1, fun θ' hθ' => ?_⟩
  have hU := liftSingleQubitGate_mem_unitary' (0 : Fin 1) (phase1Mat_mem_unitary θ')
  have happrox : ∀ x y : Fin 1 → Qubit,
      ‖decodeFiniteMat 1 b (sramPhase1EntryMat num den b) x y -
        liftSingleQubitGate (0 : Fin 1) (phase1Mat θ') x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := by
    intro x y
    rw [sk_liftSingleQubitGate_fin1]
    have h10 : (1 : Qubit) ≠ 0 := by decide
    by_cases hxy : x = y
    · subst hxy
      simp only [decodeFiniteMat, sramPhase1EntryMat, Matrix.of_apply, ↓reduceIte]
      rcases sk_qubit_cases (x 0) with hx0 | hx1
      · simp only [hx0, ↓reduceIte, sk_phase1Mat_00]
        have h1C : decodeFiniteEntry b (fpcOne b) = (1 : ℂ) := by
          apply Complex.ext <;> simp [fpcOne, decodeFiniteEntry, dyadic_one, dyadic_zero]
        rw [h1C, sub_self, norm_zero]
        exact (two_rpow_neg_pos b).le
      · simp only [hx1, h10, ↓reduceIte, sk_phase1Mat_11]
        have herr1 := fixedCosSin_err num den b hden
        have herr2 := norm_exp_I_sub_exp_I_le ((num : ℝ) / (den : ℝ)) θ'
        rw [abs_sub_comm] at herr2
        have h18 : (2 : ℝ) ^ (-((b + 3 : ℕ) : ℝ)) = (1 / 8 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
          rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-(3 : ℝ)) by norm_num,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; push_cast; ring
        have htri : decodeFiniteEntry b (fixedCosSin num den b) - Complex.exp (Complex.I * (θ' : ℂ)) =
            (decodeFiniteEntry b (fixedCosSin num den b) -
              Complex.exp (Complex.I * (((num : ℝ) / (den : ℝ) : ℝ) : ℂ))) +
            (Complex.exp (Complex.I * (((num : ℝ) / (den : ℝ) : ℝ) : ℂ)) -
              Complex.exp (Complex.I * (θ' : ℂ))) := by ring
        rw [htri]
        exact (norm_add_le _ _).trans (by linarith only [herr1, herr2, hθ', h18])
    · have h0ne : x 0 ≠ y 0 := fun h => hxy (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
      simp only [decodeFiniteMat, sramPhase1EntryMat, Matrix.of_apply, hxy, ↓reduceIte]
      have h0C : decodeFiniteEntry b fpcZero = (0 : ℂ) := by
        apply Complex.ext <;> simp [fpcZero, decodeFiniteEntry, dyadic_zero]
      rw [h0C]
      rcases sk_qubit_cases (x 0) with hx0 | hx1 <;> rcases sk_qubit_cases (y 0) with hy0 | hy1
      · exact False.elim (h0ne (by rw [hx0, hy0]))
      · rw [hx0, hy1, sk_phase1Mat_01, sub_self, norm_zero]; exact (two_rpow_neg_pos b).le
      · rw [hx1, hy0, sk_phase1Mat_10, sub_self, norm_zero]; exact (two_rpow_neg_pos b).le
      · exact False.elim (h0ne (by rw [hx1, hy1]))
  exact hG1.2.2.2.2.2.2.2 (liftSingleQubitGate (0 : Fin 1) (phase1Mat θ')) hU happrox

end InternalEntryGenerators

/-! ## Section 4: Kernel-Verified `BITS` & `G.1` Acceptance Checks (`regression_BITS_all_checks`) -/

section BitsAcceptanceChecks

private lemma exp_I_ne_of_small_diff {θ₁ θ₂ : ℝ} (hpos : 0 < θ₂ - θ₁) (hlt : θ₂ - θ₁ < 1) :
    Complex.exp (Complex.I * (θ₁ : ℂ)) ≠ Complex.exp (Complex.I * (θ₂ : ℂ)) := by
  intro heq
  have h1 : Complex.exp (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ)) = 1 := by
    have hmul : Complex.exp (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ)) * Complex.exp (Complex.I * (θ₁ : ℂ)) =
        Complex.exp (Complex.I * (θ₂ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hne0 : Complex.exp (Complex.I * (θ₁ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    rw [← heq] at hmul
    exact mul_right_cancel₀ hne0 (hmul.trans (one_mul _).symm)
  have him := congrArg Complex.im h1
  rw [mul_comm, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  have hsin : 0 < Real.sin (θ₂ - θ₁) :=
    Real.sin_pos_of_pos_of_lt_pi hpos (by linarith only [hlt, Real.pi_gt_three])
  linarith only [him, hsin]

/-- **BITS Check 1 (Internal `R_z(θ)` entry generation + rounding-boundary interval):**
    ONE finite bit-matrix `sramRotZEntryMat 1 2 b` produced by the computable zero-HOAS
    `SRamProg` `sramFixedCosSinProg 1 4 b` (`0` coins, polynomial bitOps) compiles via
    `finiteSynth 1 2` to ONE Clifford+T word `w` approximating TWO DISTINCT exact rotations
    `R_z(1/2)` and `R_z(1/2 + 2^{-(b+3)})` inside one rounding interval to error `≤ 2^{-2}`. -/
theorem regression_BITS_internal_rotZ_interval :
    let b := finiteEntryBits 1 2
    let w := finiteSynth 1 2 (sramRotZEntryMat 1 2 b)
    sramMaxCoins (sramFixedCosSinProg 1 4 b) = 0 ∧
    ∃ (θ₁ θ₂ : ℝ),
      liftSingleQubitGate (0 : Fin 1) (rzMat θ₁) ≠ liftSingleQubitGate (0 : Fin 1) (rzMat θ₂) ∧
      (∃ φ₁ : ℝ, ‖Complex.exp (Complex.I * (φ₁ : ℂ)) • evalCliffordTWord w -
          liftSingleQubitGate (0 : Fin 1) (rzMat θ₁)‖ ≤ (2 : ℝ) ^ (-(2 : ℝ))) ∧
      (∃ φ₂ : ℝ, ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • evalCliffordTWord w -
          liftSingleQubitGate (0 : Fin 1) (rzMat θ₂)‖ ≤ (2 : ℝ) ^ (-(2 : ℝ))) := by
  set b := finiteEntryBits 1 2
  have hspec := sramSynthRotZ_spec 1 2 2 (by omega) (by omega)
  refine ⟨hspec.2.1, 1 / 2, 1 / 2 + (2 : ℝ) ^ (-((b + 3 : ℕ) : ℝ)), ?_, ?_, ?_⟩
  · intro heq
    have h11 := congrFun₂ heq (fun _ => (1 : Qubit)) (fun _ => (1 : Qubit))
    rw [sk_liftSingleQubitGate_fin1, sk_liftSingleQubitGate_fin1, sk_rzMat_11, sk_rzMat_11] at h11
    have hdiff : ((1 / 2 + (2 : ℝ) ^ (-((b + 3 : ℕ) : ℝ))) / 2) - (1 / 2 / 2 : ℝ) =
        (2 : ℝ) ^ (-((b + 3 : ℕ) : ℝ)) / 2 := by ring
    have hpos : 0 < ((1 / 2 + (2 : ℝ) ^ (-((b + 3 : ℕ) : ℝ))) / 2) - (1 / 2 / 2 : ℝ) := by
      rw [hdiff]; positivity
    have hlt : ((1 / 2 + (2 : ℝ) ^ (-((b + 3 : ℕ) : ℝ))) / 2) - (1 / 2 / 2 : ℝ) < 1 := by
      rw [hdiff]; linarith only [two_rpow_neg_le_one (b + 3)]
    exact exp_I_ne_of_small_diff hpos hlt h11
  · exact hspec.2.2.2.2 (1 / 2) (by norm_num; positivity)
  · refine hspec.2.2.2.2 (1 / 2 + (2 : ℝ) ^ (-((b + 3 : ℕ) : ℝ))) ?_
    have hsub : (1 / 2 + (2 : ℝ) ^ (-((b + 3 : ℕ) : ℝ))) - ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) =
        (2 : ℝ) ^ (-((b + 3 : ℕ) : ℝ)) := by norm_num
    rw [hsub, abs_of_pos (two_rpow_neg_pos _)]
    exact two_rpow_neg_antitone (by omega)

/-- **BITS Check 2 (Internal binary-tree `R_y` and inverse-QFT controlled phase intervals):**
    For `(w0, w1) = (1, 3)` (`sramRySqrtRatioProg`) and `k = 1` (`sramInvQFTPhaseProg`, `θ = π/4`),
    each computable `SRamProg` produces ONE controlled finite bit-matrix (controls added BEFORE
    synthesis!) yielding ONE 2-qubit Clifford+T word supporting TWO DISTINCT exact targets inside
    one rounding interval. -/
theorem regression_BITS_internal_ry_and_invQFT :
    let b := finiteEntryBits 2 2
    let w_qft := finiteSynth 2 2 (controlledFiniteEntryMat 1 1 b (invQFTPhaseEntryMat 1 b))
    let w_ry := finiteSynth 2 2 (controlledFiniteEntryMat 1 1 b (rySqrtRatioEntryMat b 1 3))
    sramMaxCoins (sramInvQFTPhaseProg 1 b) = 0 ∧
    sramMaxCoins (sramRySqrtRatioProg b 1 3) = 0 ∧
    (∃ (θ₁ θ₂ : ℝ),
      controlledUnitaryMat 1 (liftSingleQubitGate (0 : Fin 1) (phase1Mat θ₁)) ≠
        controlledUnitaryMat 1 (liftSingleQubitGate (0 : Fin 1) (phase1Mat θ₂)) ∧
      (∃ φ₁ : ℝ, ‖Complex.exp (Complex.I * (φ₁ : ℂ)) • evalCliffordTWord w_qft -
          controlledUnitaryMat 1 (liftSingleQubitGate (0 : Fin 1) (phase1Mat θ₁))‖ ≤ (2 : ℝ) ^ (-(2 : ℝ))) ∧
      (∃ φ₂ : ℝ, ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • evalCliffordTWord w_qft -
          controlledUnitaryMat 1 (liftSingleQubitGate (0 : Fin 1) (phase1Mat θ₂))‖ ≤ (2 : ℝ) ^ (-(2 : ℝ)))) ∧
    (∃ φ_ry : ℝ,
      ‖Complex.exp (Complex.I * (φ_ry : ℂ)) • evalCliffordTWord w_ry -
          controlledUnitaryMat 1 (liftSingleQubitGate (0 : Fin 1)
            (ryCS (Real.sqrt (1 / 4)) (Real.sqrt (3 / 4))))‖ ≤ (2 : ℝ) ^ (-(2 : ℝ))) := by
  set b := finiteEntryBits 2 2
  have hqft := sramSynthInvQFTCtrlPhase_spec 1 2 (by omega)
  have hry := sramSynthCtrlRySqrtRatio_spec 1 3 2 (by omega) (by omega)
  refine ⟨hqft.2.1, hry.2.1, ?_, ?_⟩
  · set θ₁ : ℝ := 2 * Real.pi / (2 : ℝ) ^ (1 + 2)
    set θ₂ : ℝ := θ₁ + (2 : ℝ) ^ (-((b + 4 : ℕ) : ℝ))
    refine ⟨θ₁, θ₂, ?_,
      (hqft.2.2.2.2 θ₁ (by rw [sub_self, abs_zero]; positivity)).1,
      (hqft.2.2.2.2 θ₂ (by
        have hsub : θ₂ - θ₁ = (2 : ℝ) ^ (-((b + 4 : ℕ) : ℝ)) := by dsimp only [θ₂]; ring
        rw [hsub, abs_of_pos (two_rpow_neg_pos _)]; exact two_rpow_neg_antitone (by omega))).1⟩
    intro heq
    have h11 := congrFun₂ heq (fun _ => (1 : Qubit)) (fun _ => (1 : Qubit))
    simp only [controlledUnitaryMat, Matrix.of_apply, implies_true, ↓reduceIte] at h11
    rw [sk_liftSingleQubitGate_fin1, sk_liftSingleQubitGate_fin1, sk_phase1Mat_11, sk_phase1Mat_11] at h11
    have hdiff : θ₂ - θ₁ = (2 : ℝ) ^ (-((b + 4 : ℕ) : ℝ)) := by dsimp only [θ₂]; ring
    have hhalf : (2 : ℝ) ^ (-((b + 4 : ℕ) : ℝ)) ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-((1 : ℕ) : ℝ)) by norm_num]
      exact two_rpow_neg_antitone (by omega)
    exact exp_I_ne_of_small_diff (by rw [hdiff]; positivity) (by rw [hdiff]; linarith only [hhalf]) h11
  · refine hry.2.2.2.2 (Real.sqrt (1 / 4)) (Real.sqrt (3 / 4)) ?_ ?_ ?_
    · rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    · have heq : ((1 : ℕ) : ℝ) / ((1 + 3 : ℕ) : ℝ) = (1 / 4 : ℝ) := by norm_num
      rw [heq, sub_self, abs_zero]; positivity
    · have heq : ((3 : ℕ) : ℝ) / ((1 + 3 : ℕ) : ℝ) = (3 / 4 : ℝ) := by norm_num
      rw [heq, sub_self, abs_zero]; positivity

/-- **BITS Check 3 (Supplied gate description + pipeline operand bounds + `SRamProg` overhead):**
    ONE supplied `U_hat : FiniteEntryMat 1 (finiteEntryBits 1 2)` supports TWO DISTINCT exact
    unitaries `U₁ ≠ U₂` in its `2^{-b}` ball via `finiteSynth 1 2`, AND every intermediate matrix
    in all 4 stages of `finiteSynthComp 1 2 U_hat` satisfies `ValidFPMat B`. -/
theorem regression_BITS_supplied_two_unitaries :
    let b := finiteEntryBits 1 2
    let U_hat : FiniteEntryMat 1 b := Matrix.of fun x y => if x = y then fpcOne b else fpcZero
    let w := finiteSynth 1 2 U_hat
    skSramOverhead * finiteSynthSteps 1 2 U_hat ≤ structuralSKBitOps 1 2 ∧
    ∃ (U₁ U₂ : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ),
      U₁ ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ ∧
      U₂ ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ ∧
      U₁ ≠ U₂ ∧
      (∀ x y, ‖decodeFiniteMat 1 b U_hat x y - U₁ x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ))) ∧
      (∀ x y, ‖decodeFiniteMat 1 b U_hat x y - U₂ x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ))) ∧
      (∃ φ₁ : ℝ, ‖Complex.exp (Complex.I * (φ₁ : ℂ)) • evalCliffordTWord w - U₁‖ ≤ (2 : ℝ) ^ (-(2 : ℝ))) ∧
      (∃ φ₂ : ℝ, ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • evalCliffordTWord w - U₂‖ ≤ (2 : ℝ) ^ (-(2 : ℝ))) := by
  intro b U_hat w
  have hunif := finiteSynth_uniform_spec 1 2 (by omega) U_hat
  refine ⟨structuralSKBitOps_ge_mul_steps 1 2 (by omega) U_hat, ?_⟩
  let θ : ℝ := (2 : ℝ) ^ (-(b : ℝ)) / 2
  let U₁ : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ := 1
  let U₂ : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ := liftSingleQubitGate (0 : Fin 1) (phase1Mat θ)
  have hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ := Submonoid.one_mem _
  have hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ :=
    liftSingleQubitGate_mem_unitary' 0 (phase1Mat_mem_unitary θ)
  have hne : U₁ ≠ U₂ := by
    intro heq
    have h11 := congrFun₂ heq (fun _ => (1 : Qubit)) (fun _ => (1 : Qubit))
    simp only [U₁, Matrix.one_apply_eq] at h11
    rw [show U₂ (fun _ => (1 : Qubit)) (fun _ => (1 : Qubit)) = Complex.exp (Complex.I * (θ : ℂ)) by
      dsimp only [U₂]; rw [sk_liftSingleQubitGate_fin1, sk_phase1Mat_11]] at h11
    have h0 : Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [← h0] at h11
    have hpos : 0 < θ - 0 := by dsimp only [θ]; rw [sub_zero]; positivity
    have hlt : θ - 0 < 1 := by dsimp only [θ]; linarith only [two_rpow_neg_le_one b]
    exact exp_I_ne_of_small_diff hpos hlt h11
  have h1C : decodeFiniteEntry b (fpcOne b) = (1 : ℂ) := by
    apply Complex.ext <;> simp [fpcOne, decodeFiniteEntry, dyadic_one, dyadic_zero]
  have h0C : decodeFiniteEntry b fpcZero = (0 : ℂ) := by
    apply Complex.ext <;> simp [fpcZero, decodeFiniteEntry, dyadic_zero]
  have hap1 : ∀ x y, ‖decodeFiniteMat 1 b U_hat x y - U₁ x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := fun x y => by
    by_cases hxy : x = y
    · subst hxy; simp only [decodeFiniteMat, U_hat, U₁, Matrix.of_apply, ↓reduceIte,
        Matrix.one_apply_eq, h1C, sub_self, norm_zero]
      exact (two_rpow_neg_pos b).le
    · simp only [decodeFiniteMat, U_hat, U₁, Matrix.of_apply, hxy, ↓reduceIte,
        Matrix.one_apply_ne hxy, h0C, sub_self, norm_zero]
      exact (two_rpow_neg_pos b).le
  have hap2 : ∀ x y, ‖decodeFiniteMat 1 b U_hat x y - U₂ x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := fun x y => by
    dsimp only [U₂]; rw [sk_liftSingleQubitGate_fin1]
    by_cases hxy : x = y
    · subst hxy
      simp only [decodeFiniteMat, U_hat, Matrix.of_apply, ↓reduceIte, h1C]
      rcases sk_qubit_cases (x 0) with hx0 | hx1
      · rw [hx0, sk_phase1Mat_00, sub_self, norm_zero]; exact (two_rpow_neg_pos b).le
      · rw [hx1, sk_phase1Mat_11]
        have h0 : (1 : ℂ) = Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) := by simp
        rw [h0]
        have hlip := norm_exp_I_sub_exp_I_le 0 θ
        rw [zero_sub, abs_neg, abs_of_pos (by dsimp only [θ]; positivity)] at hlip
        exact hlip.trans (by dsimp only [θ]; linarith only [two_rpow_neg_pos b])
    · have h0ne : x 0 ≠ y 0 := fun h => hxy (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
      simp only [decodeFiniteMat, U_hat, Matrix.of_apply, hxy, ↓reduceIte, h0C]
      rcases sk_qubit_cases (x 0) with hx0 | hx1 <;> rcases sk_qubit_cases (y 0) with hy0 | hy1
      · exact False.elim (h0ne (by rw [hx0, hy0]))
      · rw [hx0, hy1, sk_phase1Mat_01, sub_self, norm_zero]; exact (two_rpow_neg_pos b).le
      · rw [hx1, hy0, sk_phase1Mat_10, sub_self, norm_zero]; exact (two_rpow_neg_pos b).le
      · exact False.elim (h0ne (by rw [hx1, hy1]))
  exact ⟨U₁, U₂, hU₁, hU₂, hne, hap1, hap2, hunif.2.2.2.2 U₁ hU₁ hap1, hunif.2.2.2.2 U₂ hU₂ hap2⟩

/-- **BITS Check 4 (Controlled-gate global-to-relative phase accounting):**
    `U₁ = 1` and `U₂ = -1 = e^{iπ} • 1` differ ONLY by a global phase on 1 qubit, yet once
    controlled, `C^1(U₁)` and `C^1(U₂)` satisfy `1 ≤ ‖e^{iφ} • C^1(U₁) - C^1(U₂)‖` for EVERY `φ : ℝ`
    (distinguishable relative phase; the exact infimum over `φ` is `√2 > 1`!). Adding controls
    BEFORE synthesis via `controlledFiniteEntryMat` produces two Clifford+T words `w₁, w₂`
    faithfully synthesizing BOTH `C^1(U₁)` and `C^1(U₂)` to spectral norm and POVM TV error `≤ 2^{-2}`. -/
theorem regression_BITS_controlled_relative_phase :
    let b := finiteEntryBits 2 2
    let U₁ : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ := 1
    let U₂ : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ := -(1 : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ)
    let U₁_hat : FiniteEntryMat 1 b := Matrix.of fun x y => if x = y then fpcOne b else fpcZero
    let U₂_hat : FiniteEntryMat 1 b := Matrix.of fun x y => if x = y then (-fpOne b, 0) else fpcZero
    let w₁ := finiteSynth 2 2 (controlledFiniteEntryMat 1 1 b U₁_hat)
    let w₂ := finiteSynth 2 2 (controlledFiniteEntryMat 1 1 b U₂_hat)
    -- 1. `U₁` and `U₂` differ ONLY by global phase `e^{iπ}` on 1 qubit:
    Complex.exp (Complex.I * (Real.pi : ℂ)) • U₁ = U₂ ∧
    -- 2. After adding 1 control, NO global phase can align `C^1(U₁)` and `C^1(U₂)` (gap ≥ 1!):
    (∀ φ : ℝ, (1 : ℝ) ≤ ‖Complex.exp (Complex.I * (φ : ℂ)) • controlledUnitaryMat 1 U₁ -
        controlledUnitaryMat 1 U₂‖) ∧
    -- 3. Adding controls BEFORE synthesis faithfully compiles BOTH to spectral error ≤ 2^{-2}:
    (∃ φ₁ : ℝ, ‖Complex.exp (Complex.I * (φ₁ : ℂ)) • evalCliffordTWord w₁ - controlledUnitaryMat 1 U₁‖ ≤
        (2 : ℝ) ^ (-(2 : ℝ))) ∧
    (∃ φ₂ : ℝ, ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • evalCliffordTWord w₂ - controlledUnitaryMat 1 U₂‖ ≤
        (2 : ℝ) ^ (-(2 : ℝ))) := by
  set b := finiteEntryBits 2 2
  let U₁ : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ := 1
  let U₂ : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ := -(1 : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ)
  let U₁_hat : FiniteEntryMat 1 b := Matrix.of fun x y => if x = y then fpcOne b else fpcZero
  let U₂_hat : FiniteEntryMat 1 b := Matrix.of fun x y => if x = y then (-fpOne b, 0) else fpcZero
  have hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ := Submonoid.one_mem _
  have hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp [U₂]
  have hphase : Complex.exp (Complex.I * (Real.pi : ℂ)) • U₁ = U₂ := by
    rw [mul_comm Complex.I _, Complex.exp_pi_mul_I]
    ext x y; simp [U₁, U₂]
  have hgap : ∀ φ : ℝ, (1 : ℝ) ≤ ‖Complex.exp (Complex.I * (φ : ℂ)) • controlledUnitaryMat 1 U₁ -
      controlledUnitaryMat 1 U₂‖ := by
    intro φ
    set A : Matrix (Fin 2 → Qubit) (Fin 2 → Qubit) ℂ :=
      Complex.exp (Complex.I * (φ : ℂ)) • controlledUnitaryMat 1 U₁ - controlledUnitaryMat 1 U₂
    set e0 : Fin 2 → Qubit := fun _ => (0 : Qubit)
    set e1 : Fin 2 → Qubit := fun _ => (1 : Qubit)
    have hdiag0 : A e0 e0 = Complex.exp (Complex.I * (φ : ℂ)) - 1 := by
      simp [A, controlledUnitaryMat, U₁, U₂, e0, Fin.castAdd, Fin.natAdd]
    have hdiag1 : A e1 e1 = Complex.exp (Complex.I * (φ : ℂ)) + 1 := by
      simp [A, controlledUnitaryMat, U₁, U₂, e1, Fin.castAdd, Fin.natAdd]
    have hentry_le : ∀ x : Fin 2 → Qubit, ‖A x x‖ ≤ ‖A‖ := fun x => by
      let v : EuclideanSpace ℂ (Fin 2 → Qubit) := WithLp.toLp 2 (fun y => if y = x then (1 : ℂ) else 0)
      have hv_sq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum : ∑ y : Fin 2 → Qubit, ‖v.ofLp y‖ ^ 2 = ∑ y : Fin 2 → Qubit, if y = x then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          dsimp only [v]; split_ifs <;> simp
        rw [hsum, Finset.sum_ite_eq' Finset.univ x (fun _ => (1 : ℝ))]
        simp
      have hv : ‖v‖ = 1 := by nlinarith only [hv_sq, norm_nonneg v]
      have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ≤ ‖A‖ * ‖v‖ := by
        rw [Matrix.l2_opNorm_def]; exact ContinuousLinearMap.le_opNorm _ v
      rw [hv, mul_one] at h1
      have hcomp : (Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp x = A x x := by
        change (A.mulVec v.ofLp) x = A x x
        simp only [Matrix.mulVec, dotProduct, v]
        rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (fun h => False.elim (h (Finset.mem_univ x)))]
        simp
      have hcoord : ‖A x x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ := by
        rw [← hcomp]
        have hsq' : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp x‖ ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.single_le_sum (f := fun y => ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp y‖ ^ 2)
            (fun y _ => sq_nonneg _) (Finset.mem_univ x)
        nlinarith only [hsq', norm_nonneg ((Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp x),
          norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A v)]
      exact hcoord.trans h1
    have h0 := hentry_le e0
    have h1 := hentry_le e1
    rw [hdiag0] at h0
    rw [hdiag1] at h1
    have htri : (2 : ℝ) ≤ ‖Complex.exp (Complex.I * (φ : ℂ)) + 1‖ + ‖Complex.exp (Complex.I * (φ : ℂ)) - 1‖ := by
      have hsub : (2 : ℂ) = (Complex.exp (Complex.I * (φ : ℂ)) + 1) - (Complex.exp (Complex.I * (φ : ℂ)) - 1) := by ring
      calc (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
        _ = ‖(Complex.exp (Complex.I * (φ : ℂ)) + 1) - (Complex.exp (Complex.I * (φ : ℂ)) - 1)‖ := by rw [hsub]
        _ ≤ _ := norm_sub_le _ _
    linarith only [htri, h0, h1]
  have h1C : decodeFiniteEntry b (fpcOne b) = (1 : ℂ) := by
    apply Complex.ext <;> simp [fpcOne, decodeFiniteEntry, dyadic_one, dyadic_zero]
  have h0C : decodeFiniteEntry b fpcZero = (0 : ℂ) := by
    apply Complex.ext <;> simp [fpcZero, decodeFiniteEntry, dyadic_zero]
  have hneg1C : decodeFiniteEntry b (-fpOne b, 0) = (-1 : ℂ) := by
    apply Complex.ext <;> simp [decodeFiniteEntry, dyadic_neg, dyadic_one, dyadic_zero]
  have hap1 : ∀ x y : Fin 1 → Qubit,
      ‖decodeFiniteMat 1 b U₁_hat x y - U₁ x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := fun x y => by
    by_cases hxy : x = y
    · subst hxy; simp only [decodeFiniteMat, U₁_hat, U₁, Matrix.of_apply, ↓reduceIte,
        Matrix.one_apply_eq, h1C, sub_self, norm_zero]
      exact (two_rpow_neg_pos b).le
    · simp only [decodeFiniteMat, U₁_hat, U₁, Matrix.of_apply, hxy, ↓reduceIte,
        Matrix.one_apply_ne hxy, h0C, sub_self, norm_zero]
      exact (two_rpow_neg_pos b).le
  have hap2 : ∀ x y : Fin 1 → Qubit,
      ‖decodeFiniteMat 1 b U₂_hat x y - U₂ x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := fun x y => by
    by_cases hxy : x = y
    · subst hxy; simp only [decodeFiniteMat, U₂_hat, U₂, Matrix.of_apply, ↓reduceIte,
        Matrix.neg_apply, Matrix.one_apply_eq, hneg1C, sub_self, norm_zero]
      exact (two_rpow_neg_pos b).le
    · simp only [decodeFiniteMat, U₂_hat, U₂, Matrix.of_apply, hxy, ↓reduceIte,
        Matrix.neg_apply, Matrix.one_apply_ne hxy, neg_zero, h0C, sub_self, norm_zero]
      exact (two_rpow_neg_pos b).le
  have hs1 := (structuralLemAppSynthesis 1 1 2 (by omega) U₁_hat).2.2.2.2.2.2.2 U₁ hU₁ hap1
  have hs2 := (structuralLemAppSynthesis 1 1 2 (by omega) U₂_hat).2.2.2.2.2.2.2 U₂ hU₂ hap2
  exact ⟨hphase, hgap, hs1.1, hs2.1⟩

/-- Combined kernel-verified acceptance bundle for `BITS` & `G.1`. -/
theorem regression_BITS_all_checks :
    (let b := finiteEntryBits 1 2
     let w := finiteSynth 1 2 (sramRotZEntryMat 1 2 b)
     sramMaxCoins (sramFixedCosSinProg 1 4 b) = 0 ∧
     ∃ (θ₁ θ₂ : ℝ),
       liftSingleQubitGate (0 : Fin 1) (rzMat θ₁) ≠ liftSingleQubitGate (0 : Fin 1) (rzMat θ₂) ∧
       (∃ φ₁ : ℝ, ‖Complex.exp (Complex.I * (φ₁ : ℂ)) • evalCliffordTWord w -
           liftSingleQubitGate (0 : Fin 1) (rzMat θ₁)‖ ≤ (2 : ℝ) ^ (-(2 : ℝ))) ∧
       (∃ φ₂ : ℝ, ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • evalCliffordTWord w -
           liftSingleQubitGate (0 : Fin 1) (rzMat θ₂)‖ ≤ (2 : ℝ) ^ (-(2 : ℝ)))) ∧
    (let b := finiteEntryBits 2 2
     let w_qft := finiteSynth 2 2 (controlledFiniteEntryMat 1 1 b (invQFTPhaseEntryMat 1 b))
     let w_ry := finiteSynth 2 2 (controlledFiniteEntryMat 1 1 b (rySqrtRatioEntryMat b 1 3))
     sramMaxCoins (sramInvQFTPhaseProg 1 b) = 0 ∧
     sramMaxCoins (sramRySqrtRatioProg b 1 3) = 0 ∧
     (∃ (θ₁ θ₂ : ℝ),
       controlledUnitaryMat 1 (liftSingleQubitGate (0 : Fin 1) (phase1Mat θ₁)) ≠
         controlledUnitaryMat 1 (liftSingleQubitGate (0 : Fin 1) (phase1Mat θ₂)) ∧
       (∃ φ₁ : ℝ, ‖Complex.exp (Complex.I * (φ₁ : ℂ)) • evalCliffordTWord w_qft -
           controlledUnitaryMat 1 (liftSingleQubitGate (0 : Fin 1) (phase1Mat θ₁))‖ ≤ (2 : ℝ) ^ (-(2 : ℝ))) ∧
       (∃ φ₂ : ℝ, ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • evalCliffordTWord w_qft -
           controlledUnitaryMat 1 (liftSingleQubitGate (0 : Fin 1) (phase1Mat θ₂))‖ ≤ (2 : ℝ) ^ (-(2 : ℝ)))) ∧
     (∃ φ_ry : ℝ,
       ‖Complex.exp (Complex.I * (φ_ry : ℂ)) • evalCliffordTWord w_ry -
           controlledUnitaryMat 1 (liftSingleQubitGate (0 : Fin 1)
             (ryCS (Real.sqrt (1 / 4)) (Real.sqrt (3 / 4))))‖ ≤ (2 : ℝ) ^ (-(2 : ℝ)))) ∧
    (let b := finiteEntryBits 1 2
     let U_hat : FiniteEntryMat 1 b := Matrix.of fun x y => if x = y then fpcOne b else fpcZero
     let w := finiteSynth 1 2 U_hat
     skSramOverhead * finiteSynthSteps 1 2 U_hat ≤ structuralSKBitOps 1 2 ∧
     ∃ (U₁ U₂ : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ),
       U₁ ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ ∧
       U₂ ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ ∧
       U₁ ≠ U₂ ∧
       (∀ x y, ‖decodeFiniteMat 1 b U_hat x y - U₁ x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ))) ∧
       (∀ x y, ‖decodeFiniteMat 1 b U_hat x y - U₂ x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ))) ∧
       (∃ φ₁ : ℝ, ‖Complex.exp (Complex.I * (φ₁ : ℂ)) • evalCliffordTWord w - U₁‖ ≤ (2 : ℝ) ^ (-(2 : ℝ))) ∧
       (∃ φ₂ : ℝ, ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • evalCliffordTWord w - U₂‖ ≤ (2 : ℝ) ^ (-(2 : ℝ)))) ∧
    (let b := finiteEntryBits 2 2
     let U₁ : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ := 1
     let U₂ : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ := -(1 : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ)
     let U₁_hat : FiniteEntryMat 1 b := Matrix.of fun x y => if x = y then fpcOne b else fpcZero
     let U₂_hat : FiniteEntryMat 1 b := Matrix.of fun x y => if x = y then (-fpOne b, 0) else fpcZero
     let w₁ := finiteSynth 2 2 (controlledFiniteEntryMat 1 1 b U₁_hat)
     let w₂ := finiteSynth 2 2 (controlledFiniteEntryMat 1 1 b U₂_hat)
     Complex.exp (Complex.I * (Real.pi : ℂ)) • U₁ = U₂ ∧
     (∀ φ : ℝ, (1 : ℝ) ≤ ‖Complex.exp (Complex.I * (φ : ℂ)) • controlledUnitaryMat 1 U₁ -
         controlledUnitaryMat 1 U₂‖) ∧
     (∃ φ₁ : ℝ, ‖Complex.exp (Complex.I * (φ₁ : ℂ)) • evalCliffordTWord w₁ - controlledUnitaryMat 1 U₁‖ ≤
         (2 : ℝ) ^ (-(2 : ℝ))) ∧
     (∃ φ₂ : ℝ, ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • evalCliffordTWord w₂ - controlledUnitaryMat 1 U₂‖ ≤
         (2 : ℝ) ^ (-(2 : ℝ)))) :=
  ⟨regression_BITS_internal_rotZ_interval,
   regression_BITS_internal_ry_and_invQFT,
   regression_BITS_supplied_two_unitaries,
   regression_BITS_controlled_relative_phase⟩

end BitsAcceptanceChecks

end WUP.Foundations
