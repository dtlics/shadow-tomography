import WUP.Foundations.StructuralSK
import WUP.Foundations.SKTraceScalar

namespace WUP.Foundations.SKTrace

/-- Clamp at machine precision, then remove exactly the excess shift bits. -/
def wideClamp (b B L M_mem : ℕ) : SRamProg 24 M_mem (skWordWidth L) :=
  .seq (sramFpClampShift b L M_mem)
    (.seq (.instr (.mov skRegMA skRegDM))
      (sramSignedShiftRFloor (L - b - (B - b)) skRegDS skRegMA skRegDS skRegDM skRegRem skRegOne))

lemma wideClamp_maxCoins (b B L M_mem : ℕ) :
    sramMaxCoins (wideClamp b B L M_mem) = 0 := by
  simp [wideClamp, sramMaxCoins, sramInstrCoins, sramFpClampShift_maxCoins,
    sramSignedShiftRFloor_maxCoins]

lemma wideClamp_worstBitOps (b B L M_mem : ℕ) :
    sramWorstBitOps (wideClamp b B L M_mem) ≤ 4096 * (L + 16)^2 := by
  have hc := sramFpClampShift_worstBitOps b L M_mem 0
  have hs := sramSignedShiftRFloor_worstBitOps (M_mem := M_mem) (W := skWordWidth L)
    (L - b - (B - b)) skRegDS skRegMA skRegDS skRegDM skRegRem skRegOne
  simp only [wideClamp, sramWorstBitOps, sramInstrCost, sramAluCost, fpClampShiftC] at hc ⊢
  nlinarith only [hc, hs, sramWordWidth_skWordWidth_le L]

private lemma remove_excess {b B L : ℕ} (hBL : B ≤ L) (a : ℤ) :
    (fpClampShiftC b L a).val / ((2 ^ (L - b - (B - b)) : ℕ) : ℤ) =
      (fpClampShiftC b B a).val := by
  simp only [fpClampShiftC, Nat.cast_pow, Nat.cast_ofNat]
  have he : (2 : ℤ) ^ (L - b) = 2 ^ (B - b) * 2 ^ (L - b - (B - b)) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.sub_le_sub_right hBL b)]
  rw [he, ← mul_assoc, Int.mul_ediv_cancel _ (by positivity)]

theorem wideClamp_spec {b B L : ℕ} (hbL : b ≤ L) (hBL : B ≤ L) (M_mem : ℕ)
    (coins : ℕ → Bool) (st : SRamState 24 M_mem (skWordWidth L))
    (hSA : (st.regs skRegSA).val ≤ 1) :
    let a := sramSignedVal (st.regs skRegSA) (st.regs skRegMA)
    let st' := sramFinalState (wideClamp b B L M_mem) coins st
    sramSignedVal (st'.regs skRegDS) (st'.regs skRegDM) = (fpClampShiftC b B a).val ∧
    (st'.regs skRegDS).val ≤ 1 ∧ st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hc := sramFpClampShift_spec hbL M_mem coins st hSA
  let u := sramFinalState (sramFpClampShift b L M_mem) coins st
  let v := execSRamInstr (.mov skRegMA skRegDM) coins u
  have hS : v.regs skRegDS = u.regs skRegDS := by
    simp [v, execSRamInstr, SRamState.setReg, show skRegDS ≠ skRegMA by decide]
  have hM : v.regs skRegMA = u.regs skRegDM := by
    simp [v, execSRamInstr, SRamState.setReg]
  have hs := sramSignedShiftRFloor_spec (skWordWidth_ge_one L) (L - b - (B - b))
    (rS := skRegDS) (rM := skRegMA) (rDS := skRegDS) (rDM := skRegDM)
    (rRem := skRegRem) (rOne := skRegOne)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) coins v
    (by rw [hS]; exact hc.2.1)
  refine ⟨hs.1.trans ?_, hs.2.1, hs.2.2.1.trans hc.2.2.1, hs.2.2.2.trans hc.2.2.2⟩
  rw [hS, hM, show sramSignedVal (u.regs skRegDS) (u.regs skRegDM) = _ from hc.1]
  exact remove_excess hBL _

end WUP.Foundations.SKTrace
