import WUP.Foundations.StructuralSK
import WUP.Foundations.SKTraceScalar

/-! Fixed-point kernels with separate fractional precision B and operand bound L.
The shift amount affects values but does not enter instruction costs. -/
namespace WUP.Foundations.SKTrace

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

private lemma shiftFits {B L : ℕ} (hBL : B ≤ L) {a : ℤ} (ha : ValidFPOp L a) :
    a.natAbs * 2 ^ B < 2 ^ skWordWidth L :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hBL))
    (validFPOp_shl_B_lt ha)

def wideMul (B L M_mem : ℕ) : SRamProg 24 M_mem (skWordWidth L) :=
  .seq
    (sramSignedMul skRegSA skRegMA skRegSB skRegMB skRegT0S skRegT0M)
    (sramSignedShiftRFloor B skRegT0S skRegT0M skRegDS skRegDM skRegRem skRegOne)

lemma wideMul_maxCoins (B L M_mem : ℕ) :
    sramMaxCoins (wideMul B L M_mem) = 0 := by
  simp [wideMul, sramMaxCoins, sramSignedMul_maxCoins, sramSignedShiftRFloor_maxCoins]

lemma wideMul_worstBitOps (B L M_mem : ℕ) :
    sramWorstBitOps (wideMul B L M_mem) ≤ 4096 * (L + 16) ^ 2 := by
  change sramWorstBitOps (sramFpMul L M_mem) ≤ _
  apply (sramFpMul_worstBitOps L M_mem 0 0).trans
  simp only [fpMulC]
  omega

theorem wideMul_spec {B L : ℕ} (hBL : B ≤ L) (M_mem : ℕ) (coins : ℕ → Bool)
    (st : SRamState 24 M_mem (skWordWidth L))
    (hSA : (st.regs skRegSA).val ≤ 1) (hSB : (st.regs skRegSB).val ≤ 1)
    (hA : ValidFPOp L (sramSignedVal (st.regs skRegSA) (st.regs skRegMA)))
    (hB : ValidFPOp L (sramSignedVal (st.regs skRegSB) (st.regs skRegMB))) :
    let a := sramSignedVal (st.regs skRegSA) (st.regs skRegMA)
    let b := sramSignedVal (st.regs skRegSB) (st.regs skRegMB)
    let st' := sramFinalState (wideMul B L M_mem) coins st
    sramSignedVal (st'.regs skRegDS) (st'.regs skRegDM) = (fpMulC B a b).val ∧
    (st'.regs skRegDS).val ≤ 1 ∧ st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hfit : (st.regs skRegMA).val * (st.regs skRegMB).val < 2 ^ skWordWidth L := by
    rw [← sramSignedVal_natAbs_eq (s := st.regs skRegSA),
        ← sramSignedVal_natAbs_eq (s := st.regs skRegSB)]
    exact validFPOp_mul_lt hA hB
  dsimp only [wideMul]
  rw [sramFinalState_seq]
  have hm := sramSignedMul_spec (skWordWidth_ge_one L)
    (rSA := skRegSA) (rMA := skRegMA) (rSB := skRegSB) (rMB := skRegMB)
    (rDS := skRegT0S) (rDM := skRegT0M)
    (by decide) (by decide) (by decide)
    coins st hSA hSB hfit
  set st1 := sramFinalState (sramSignedMul skRegSA skRegMA skRegSB skRegMB skRegT0S skRegT0M) coins st
  have hr := sramSignedShiftRFloor_spec (skWordWidth_ge_one L) B
    (rS := skRegT0S) (rM := skRegT0M) (rDS := skRegDS) (rDM := skRegDM)
    (rRem := skRegRem) (rOne := skRegOne)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) coins st1 hm.2.1
  refine ⟨?_, hr.2.1, hr.2.2.1.trans hm.2.2.1, hr.2.2.2.trans hm.2.2.2⟩
  rw [hr.1, hm.1]
  simp [fpMulC]

def wideDiv (B L M_mem : ℕ) : SRamProg 24 M_mem (skWordWidth L) :=
  .seq
    (sramSignedShiftL B skRegSA skRegMA skRegT0S skRegT0M)
    (sramSignedDiv skRegT0S skRegT0M skRegSB skRegMB skRegDS skRegDM skRegRem skRegOne)

lemma wideDiv_maxCoins (B L M_mem : ℕ) :
    sramMaxCoins (wideDiv B L M_mem) = 0 := by
  simp [wideDiv, sramMaxCoins, sramSignedShiftL_maxCoins, sramSignedDiv_maxCoins]

lemma wideDiv_worstBitOps (B L M_mem : ℕ) :
    sramWorstBitOps (wideDiv B L M_mem) ≤ 4096 * (L + 16) ^ 2 := by
  change sramWorstBitOps (sramFpDiv L M_mem) ≤ _
  apply (sramFpDiv_worstBitOps L M_mem 0 0).trans
  simp only [fpDivC]
  omega

private lemma sramSignedShiftL_preserves_reg {R M_mem W : ℕ} (k : ℕ)
    {rS rM rDS rDM r : Fin R} (hr1 : r ≠ rDS) (hr2 : r ≠ rDM)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    (sramFinalState (sramSignedShiftL k rS rM rDS rDM) coins st).regs r = st.regs r := by
  simp only [sramSignedShiftL, SRamProg.seqList, sramFinalState_seq, sramFinalState_instr,
    sramFinalState_ifNz, execSRamInstr, SRamState.setReg]
  split_ifs <;> simp [Function.update, hr1, hr2]

theorem wideDiv_spec {B L : ℕ} (hBL : B ≤ L) (M_mem : ℕ) (coins : ℕ → Bool)
    (st : SRamState 24 M_mem (skWordWidth L))
    (hSA : (st.regs skRegSA).val ≤ 1) (hSB : (st.regs skRegSB).val ≤ 1)
    (hA : ValidFPOp L (sramSignedVal (st.regs skRegSA) (st.regs skRegMA))) :
    let a := sramSignedVal (st.regs skRegSA) (st.regs skRegMA)
    let b := sramSignedVal (st.regs skRegSB) (st.regs skRegMB)
    let st' := sramFinalState (wideDiv B L M_mem) coins st
    sramSignedVal (st'.regs skRegDS) (st'.regs skRegDM) = (fpDivC B a b).val ∧
    (st'.regs skRegDS).val ≤ 1 ∧ st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hfit : (st.regs skRegMA).val * 2 ^ B < 2 ^ skWordWidth L := by
    rw [← sramSignedVal_natAbs_eq (s := st.regs skRegSA)]
    exact shiftFits hBL hA
  dsimp only [wideDiv]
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
  have hdiv := sramSignedDiv_spec (skWordWidth_ge_one L)
    (rSA := skRegT0S) (rMA := skRegT0M) (rSB := skRegSB) (rMB := skRegMB)
    (rDS := skRegDS) (rDM := skRegDM) (rRem := skRegRem) (rOne := skRegOne)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    coins st1 hsh.2.1 (by rw [hSB1]; exact hSB)
  refine ⟨?_, hdiv.2.1, hdiv.2.2.1.trans hsh.2.2.1, hdiv.2.2.2.trans hsh.2.2.2⟩
  rw [hdiv.1, hsh.1, hSB1, hMB1]
  simp [fpDivC]

def wideSqrt (B L M_mem : ℕ) : SRamProg 24 M_mem (skWordWidth L) :=
  .seq
    (sramSignedShiftL B skRegSA skRegMA skRegT0S skRegT0M)
    (sramSignedSqrt skRegT0S skRegT0M skRegDS skRegDM)

lemma wideSqrt_maxCoins (B L M_mem : ℕ) :
    sramMaxCoins (wideSqrt B L M_mem) = 0 := by
  simp [wideSqrt, sramMaxCoins, sramSignedShiftL_maxCoins, sramSignedSqrt_maxCoins]

lemma wideSqrt_worstBitOps (B L M_mem : ℕ) :
    sramWorstBitOps (wideSqrt B L M_mem) ≤ 4096 * (L + 16) ^ 2 := by
  change sramWorstBitOps (sramFpSqrt L M_mem) ≤ _
  apply (sramFpSqrt_worstBitOps L M_mem 0).trans
  simp only [fpSqrtC]
  omega

theorem wideSqrt_spec {B L : ℕ} (hBL : B ≤ L) (M_mem : ℕ) (coins : ℕ → Bool)
    (st : SRamState 24 M_mem (skWordWidth L))
    (hSA : (st.regs skRegSA).val ≤ 1)
    (hA : ValidFPOp L (sramSignedVal (st.regs skRegSA) (st.regs skRegMA))) :
    let a := sramSignedVal (st.regs skRegSA) (st.regs skRegMA)
    let st' := sramFinalState (wideSqrt B L M_mem) coins st
    sramSignedVal (st'.regs skRegDS) (st'.regs skRegDM) = (fpSqrtC B a).val ∧
    (st'.regs skRegDS).val ≤ 1 ∧ st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hfit : (st.regs skRegMA).val * 2 ^ B < 2 ^ skWordWidth L := by
    rw [← sramSignedVal_natAbs_eq (s := st.regs skRegSA)]
    exact shiftFits hBL hA
  dsimp only [wideSqrt]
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

end WUP.Foundations.SKTrace
