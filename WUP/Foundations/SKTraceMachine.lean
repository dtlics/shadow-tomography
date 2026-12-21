import WUP.Foundations.SKTraceWide
import WUP.Foundations.SKTraceClamp

/-!
# Executing the recorded arithmetic

The scale in an instruction is independent of the precision of the machine. We implement
each scalar on the same machine throughout a run. A single upper bound on trace volume
suffices to choose the machine width **before** we take any data-dependent branches.
-/
namespace WUP.Foundations.SKTrace

namespace Op

def first : Op → ℤ
  | .add _ a _ => a
  | .sub _ a _ => a
  | .neg _ a => a
  | .cmpLe _ a _ => a
  | .half _ a => a
  | .double _ a => a
  | .mul _ a _ => a
  | .div _ a _ => a
  | .sqrt _ a => a
  | .clampShift _ _ a => a

def second : Op → ℤ
  | .add _ _ b => b
  | .sub _ _ b => b
  | .cmpLe _ _ b => b
  | .mul _ _ b => b
  | .div _ _ b => b
  | _ => 0

lemma operands {o : Op} {L : ℕ} (h : o.width ≤ L) :
    ValidFPOp L o.first ∧ ValidFPOp L o.second := by
  have aux (x : ℤ) (h : x.natAbs.size ≤ L) : ValidFPOp L x :=
    Nat.le_of_lt (Nat.size_le.mp (show x.natAbs.size ≤ L+40 by omega))
  cases o <;> simp only [width, first, second] at h ⊢ <;>
    constructor <;> first | exact validFPOp_zero _ | apply aux; omega

/-- The compiled instruction depends on the opcode and scales, never the operand values. -/
def program (L M : ℕ) : Op → SRamProg 24 M (skWordWidth L)
  | .add _ _ _ => sramFpAdd L M
  | .sub _ _ _ => sramFpSub L M
  | .neg _ _ => sramFpNeg L M
  | .cmpLe _ _ _ => sramFpCmpLe L M
  | .half _ _ => sramFpHalf L M
  | .double _ _ => sramFpDouble L M
  | .mul B _ _ => wideMul B L M
  | .div B _ _ => wideDiv B L M
  | .sqrt B _ => wideSqrt B L M
  | .clampShift b B _ => wideClamp b B L M

theorem program_deterministic (L M : ℕ) (o : Op) :
    sramMaxCoins (program L M o) = 0 := by
  cases o with
  | add B a b => exact sramFpAdd_maxCoins L M
  | sub B a b => exact sramFpSub_maxCoins L M
  | neg B a => exact sramFpNeg_maxCoins L M
  | cmpLe B a b => exact sramFpCmpLe_maxCoins L M
  | half B a => exact sramFpHalf_maxCoins L M
  | double B a => exact sramFpDouble_maxCoins L M
  | mul B a b => exact wideMul_maxCoins B L M
  | div B a b => exact wideDiv_maxCoins B L M
  | sqrt B a => exact wideSqrt_maxCoins B L M
  | clampShift b B a => exact wideClamp_maxCoins b B L M

theorem program_price (L M : ℕ) (o : Op) :
    sramWorstBitOps (program L M o) ≤ 4096 * (L + 16)^2 := by
  cases o with
  | add B a b =>
    refine (sramFpAdd_worstBitOps L M a b).trans ?_
    simp only [fpAddC]
    nlinarith
  | sub B a b =>
    refine (sramFpSub_worstBitOps L M a b).trans ?_
    simp only [fpSubC]
    nlinarith
  | neg B a =>
    refine (sramFpNeg_worstBitOps L M a).trans ?_
    simp only [fpNegC]
    nlinarith
  | cmpLe B a b =>
    refine (sramFpCmpLe_worstBitOps L M a b).trans ?_
    simp only [fpCmpLeC]
    nlinarith
  | half B a =>
    refine (sramFpHalf_worstBitOps L M a).trans ?_
    simp only [fpHalfC]
    nlinarith
  | double B a =>
    refine (sramFpDouble_worstBitOps L M a).trans ?_
    simp only [fpDoubleC]
    nlinarith
  | mul B a b => exact wideMul_worstBitOps B L M
  | div B a b => exact wideDiv_worstBitOps B L M
  | sqrt B a => exact wideSqrt_worstBitOps B L M
  | clampShift b B a => exact wideClamp_worstBitOps b B L M

variable {L M : ℕ}

/-- The ordinary four input registers, with no restriction on the rest of the machine. -/
def Loaded (o : Op) (s : SRamState 24 M (skWordWidth L)) : Prop :=
  (s.regs skRegSA).val ≤ 1 ∧ (s.regs skRegSB).val ≤ 1 ∧
  sramSignedVal (s.regs skRegSA) (s.regs skRegMA) = o.first ∧
  sramSignedVal (s.regs skRegSB) (s.regs skRegMB) = o.second

private lemma sign_le (W : ℕ) (a : ℤ) :
    (intToSRamSigned W a).1.val ≤ 1 := by
  simp only [intToSRamSigned, sramWrap]
  split <;> exact (Nat.mod_le _ _).trans (by decide)

/-- The trace bound suffices to encode both operands, for any pre-existing memory. -/
theorem can_load (o : Op) (h : o.width ≤ L) (st : SRamState 24 M (skWordWidth L)) :
    ∃ s : SRamState 24 M (skWordWidth L), o.Loaded s ∧
      s.mem = st.mem ∧ s.coinIdx = st.coinIdx := by
  let a := intToSRamSigned (skWordWidth L) o.first
  let b := intToSRamSigned (skWordWidth L) o.second
  let r : Fin 24 → Fin (2 ^ skWordWidth L) := fun i =>
    if i = skRegSA then a.1 else if i = skRegMA then a.2
    else if i = skRegSB then b.1 else if i = skRegMB then b.2 else st.regs i
  have hab := operands h
  refine ⟨⟨r, st.mem, st.coinIdx⟩, ⟨?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · exact sign_le _ o.first
  · exact sign_le _ o.second
  · exact sramSignedVal_intToSRamSigned (skWordWidth_ge_one L)
      (validFPOp_lt_two_pow_wordWidth hab.1)
  · exact sramSignedVal_intToSRamSigned (skWordWidth_ge_one L)
      (validFPOp_lt_two_pow_wordWidth hab.2)

/-- Boolean instructions write one bit. The remaining instructions write sign and magnitude. -/
def Writes (s : SRamState 24 M (skWordWidth L)) : (o : Op) → o.result → Prop
  | .add _ _ _, v => sramSignedVal (s.regs skRegDS) (s.regs skRegDM) = v ∧ (s.regs skRegDS).val ≤ 1
  | .sub _ _ _, v => sramSignedVal (s.regs skRegDS) (s.regs skRegDM) = v ∧ (s.regs skRegDS).val ≤ 1
  | .neg _ _, v => sramSignedVal (s.regs skRegDS) (s.regs skRegDM) = v ∧ (s.regs skRegDS).val ≤ 1
  | .cmpLe _ _ _, v => (s.regs skRegDM).val = (if v then 1 else 0)
  | .half _ _, v => sramSignedVal (s.regs skRegDS) (s.regs skRegDM) = v ∧ (s.regs skRegDS).val ≤ 1
  | .double _ _, v => sramSignedVal (s.regs skRegDS) (s.regs skRegDM) = v ∧ (s.regs skRegDS).val ≤ 1
  | .mul _ _ _, v => sramSignedVal (s.regs skRegDS) (s.regs skRegDM) = v ∧ (s.regs skRegDS).val ≤ 1
  | .div _ _ _, v => sramSignedVal (s.regs skRegDS) (s.regs skRegDM) = v ∧ (s.regs skRegDS).val ≤ 1
  | .sqrt _ _, v => sramSignedVal (s.regs skRegDS) (s.regs skRegDM) = v ∧ (s.regs skRegDS).val ≤ 1
  | .clampShift _ _ _, v => sramSignedVal (s.regs skRegDS) (s.regs skRegDM) = v ∧ (s.regs skRegDS).val ≤ 1

theorem program_spec (o : Op) (h : o.width ≤ L) (coins : ℕ → Bool)
    (st : SRamState 24 M (skWordWidth L)) (hs : o.Loaded st) :
    let t := sramFinalState (program L M o) coins st
    Writes t o o.run.val ∧ t.mem = st.mem ∧ t.coinIdx = st.coinIdx := by
  rcases hs with ⟨hsa, hsb, ha, hb⟩
  have ⟨hva, hvb⟩ := operands h
  rw [← ha] at hva
  rw [← hb] at hvb
  cases o with
  | add B a b =>
    simp only [width, first, second] at h ha hb
    have hs := sramFpAdd_spec L M coins st hsa hsb hva hvb
    dsimp only at hs
    rw [ha, hb] at hs
    exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩
  | sub B a b =>
    simp only [width, first, second] at h ha hb
    have hs := sramFpSub_spec L M coins st hsa hsb hva hvb
    dsimp only at hs
    rw [ha, hb] at hs
    exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩
  | neg B a =>
    simp only [width, first, second] at h ha hb
    have hs := sramFpNeg_spec L M coins st hsa
    dsimp only at hs
    rw [ha] at hs
    exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩
  | cmpLe B a b =>
    simp only [width, first, second] at h ha hb
    have hs := sramFpCmpLe_spec L M coins st hsa hsb
    dsimp only at hs
    rw [ha, hb] at hs
    exact hs
  | half B a =>
    simp only [width, first, second] at h ha hb
    have hs := sramFpHalf_spec L M coins st hsa
    dsimp only at hs
    rw [ha] at hs
    exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩
  | double B a =>
    simp only [width, first, second] at h ha hb
    have hs := sramFpDouble_spec L M coins st hsa hva
    dsimp only at hs
    rw [ha] at hs
    exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩
  | mul B a b =>
    simp only [width, first, second] at h ha hb
    have hs := wideMul_spec (show B ≤ L by omega) M coins st hsa hsb hva hvb
    dsimp only at hs
    rw [ha, hb] at hs
    exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩
  | div B a b =>
    simp only [width, first, second] at h ha hb
    have hs := wideDiv_spec (show B ≤ L by omega) M coins st hsa hsb hva
    dsimp only at hs
    rw [ha, hb] at hs
    exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩
  | sqrt B a =>
    simp only [width, first, second] at h ha hb
    have hs := wideSqrt_spec (show B ≤ L by omega) M coins st hsa hva
    dsimp only at hs
    rw [ha] at hs
    exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩
  | clampShift b B a =>
    simp only [width, first, second] at h ha hb
    have hs := wideClamp_spec (show b ≤ L by omega) (show B ≤ L by omega) M coins st hsa
    dsimp only at hs
    rw [ha] at hs
    exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩

end Op

end WUP.Foundations.SKTrace
