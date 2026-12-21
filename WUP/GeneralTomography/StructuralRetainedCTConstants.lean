import WUP.GeneralTomography.StructuralRetainedCTEntries
import WUP.Foundations.StructuralCostModel

namespace WUP.GeneralTomography
open WUP.Foundations

/-- Generate both nonzero unsigned magnitudes needed for the three constant
    dyadic matrices. Registers 0 and 1 hold 2^b and the nearest integer to
    2^b / √2 respectively. One execution suffices for every gate at that precision. -/
def retainedCTConstants (b : ℕ) : SRamProg 3 0 (2*b+3) :=
  .seqList [
    .instr (.loadConst 2 (sramWrap _ 1)),
    .instr (.shl 0 2 b),
    .instr (.shl 1 2 (2*b+1)),
    .instr (.sqrtWord 1 1),
    .instr (.addMod 1 1 2),
    .instr (.shr 1 1 1)]

theorem retainedCTConstants_spec (b : ℕ) :
    sramMaxCoins (retainedCTConstants b) = 0 ∧
    sramWorstBitOps (retainedCTConstants b) =
      5 * sramAluCost (2*b+3) + sramMulCost (2*b+3) ∧
    ∀ cs st, let t := sramFinalState (retainedCTConstants b) cs st
      (t.regs 0).val = 2^b ∧ (t.regs 1).val = retainedHalfRoot b := by
  refine ⟨?_, ?_, ?_⟩
  · simp [retainedCTConstants, SRamProg.seqList, sramMaxCoins, sramInstrCoins]
  · simp only [retainedCTConstants, SRamProg.seqList, sramWorstBitOps, sramInstrCost]
    ring
  intro cs st
  have hpow : 2^(2*b+1) = 2*((2:ℕ)^b)^2 := by rw [pow_succ, Nat.mul_comm 2 b, pow_mul]; ring
  have hbig : 2^(2*b+3) = 4 * (2*((2:ℕ)^b)^2) := by
    rw [show 2*b+3 = 2*b+1+2 by omega, pow_add, hpow]; ring
  have h1 : 1 < 2^(2*b+3) := Nat.one_lt_two_pow (by omega)
  have hb : 2^b < 2^(2*b+3) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hp : 2*((2:ℕ)^b)^2 < 2^(2*b+3) := by omega
  have hs := Nat.sqrt_le_self (2*((2:ℕ)^b)^2)
  have hx : Nat.sqrt (2*((2:ℕ)^b)^2) < 2^(2*b+3) := by omega
  have hy : Nat.sqrt (2*((2:ℕ)^b)^2)+1 < 2^(2*b+3) := by omega
  have hz : (Nat.sqrt (2*((2:ℕ)^b)^2)+1)/2 < 2^(2*b+3) := by omega
  simp [retainedCTConstants, SRamProg.seqList, sramFinalState, execSRam, execSRamInstr,
    SRamState.setReg, min_eq_right (show b ≤ 2*b+3 by omega),
    hpow, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hy,
    Nat.mod_eq_of_lt hz, retainedHalfRoot]

end WUP.GeneralTomography
