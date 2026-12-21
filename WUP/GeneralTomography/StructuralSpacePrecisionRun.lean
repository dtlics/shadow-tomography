import WUP.GeneralTomography.StructuralSpacePrecision
import WUP.GeneralTomography.StructuralSpaceSlotParams
import WUP.GeneralTomography.StructuralSpaceCost

noncomputable section
namespace WUP.GeneralTomography.PublicSchedule
open WUP.Foundations WUP.BlockEncoding PrecCalc
set_option maxRecDepth 4096
set_option maxHeartbeats 6500000

local infixl:65 " ⊞ " => PrecCalc.plus
local infixl:70 " ⊠ " => PrecCalc.times

def fourth (x : PrecCalc) : PrecCalc := ⟨x.val^4, x.twicePow.twicePow.work⟩

/-- Compute the selector precision before evaluating the size of the
controlled Hamiltonian. The output pair supplies selector and control
precision. The Taylor preparation reuses the selector precision. -/
def precisionRun (M q X den q_M a_C j_t G_C G_E : ℕ) : PrecCalc × PrecCalc :=
  let g := (lit X).twicePow.log
  let s := lit 512 ⊠ (lit (18*2^20) ⊠ lit q ⊠ g)
  let T := (g ⊞ lit 1) ⊠ s ⊠ (lit (2^100) ⊠ s)
  let r := positive (lit 2 ⊠ (lit (2^87) ⊠ (lit M).twicePow ⊠ (lit q).twicePow ⊠ fourth (lit X)))
  let inv := lit 16 ⊠ lit den ⊠ (lit 3 ⊠ T ⊠ (lit (2^56) ⊠ lit M))
  let m := (lit 4 ⊠ r ⊠ inv).twicePow.log
  let p := lit 3 ⊠ r ⊠ (m ⊠ (lit 2 ⊠ widthPow q_M) ⊞ lit 2 ⊠ (m ⊞ lit 2).round) ⊠ inv ⊞ lit 1
  let gate := lit 1800 ⊠ (lit fpSU2BaseConst ⊠ fourth (p ⊞ lit 12 ⊞ lit 16) ⊞ lit 6)
  let j := lit 2 ⊠ lit j_t
  let a := lit q_M ⊞ lit 1
  let H := j ⊠ lit G_C ⊞ lit G_E ⊞
    (j ⊞ lit 1) ⊠ (lit 108 ⊠ lit a_C ⊞ lit 31 ⊠ (j ⊞ lit 1 ⊞ lit 1).log ⊞ lit 24) ⊞
    lit M ⊠ (lit 324 ⊠ a ⊞ lit 47) ⊞
    lit 2 ⊠ (widthPow q_M ⊠ (gate ⊞ lit 108 ⊠ a ⊞ lit 12))
  (p, lit 3 ⊠ r ⊠ m ⊠ H ⊠ inv ⊞ lit 1)

def publicPrecisions (M q X den q_M a_C j_t G_C G_E : ℕ) : ℕ × ℕ :=
  let out := precisionRun M q X den q_M a_C j_t G_C G_E
  (out.1.val, out.2.val)

def precisionWork (M q X den q_M a_C j_t G_C G_E : ℕ) : ℕ :=
  let out := precisionRun M q X den q_M a_C j_t G_C G_E
  out.1.work + out.2.work

def precisionInv (M q X den : ℕ) := 16*den*(3*total q X*(2^56*M))

theorem precision_formula (M q X den q_M a_C j_t G_C G_E : ℕ) :
    let r := rSlot M q X
    let m := mSlot M q X (16*den)
    let p := 3*r*(m*(2*2^(q_M+1))+2*2^h7QLen m)*precisionInv M q X den + 1
    let H := 2 * j_t * G_C + G_E +
      (2 * j_t + 1) * (108 * a_C + 31 * counterBits (2 * j_t + 1) + 24) +
      M * (324 * (q_M + 1) + 47) +
      2 * (2 ^ (q_M + 1) * (unconditionalFiniteSynthSpec.gateCount 2 p + 108 * (q_M + 1) + 12))
    publicPrecisions M q X den q_M a_C j_t G_C G_E =
      (p, 3*r*m*H*precisionInv M q X den + 1) := by rfl

end WUP.GeneralTomography.PublicSchedule

namespace WUP.GeneralTomography.PublicSchedule

private lemma ceilP (r m a b k : ℕ) :
    ⌈3*(r:ℝ)*((m:ℝ)*(2*(2:ℝ)^a)+2*(2:ℝ)^b)*k⌉₊ =
      3*r*(m*(2*2^a)+2*2^b)*k := by
  have e : 3*(r:ℝ)*((m:ℝ)*(2*(2:ℝ)^a)+2*(2:ℝ)^b)*k =
      ((3*r*(m*(2*2^a)+2*2^b)*k:ℕ):ℝ) := by push_cast; rfl
  rw [e, Nat.ceil_natCast]

private lemma ceilC (r m H k : ℕ) :
    ⌈3*(r:ℝ)*m*H*k⌉₊ = 3*r*m*H*k := by
  have e : 3*(r:ℝ)*m*H*k = ((3*r*m*H*k:ℕ):ℝ) := by push_cast; rfl
  rw [e, Nat.ceil_natCast]

theorem publicPrecisions_eq (n K M q X den q_M a_C j_t G_C G_E : ℕ) (W : ℝ) :
    slotPrecisions unconditionalFiniteSynthSpec M q X q_M a_C j_t G_C G_E
      (hashedMSlot n K M q X W (1 / (den:ℝ) / 4 / 4))
      (hashedXiSlot n K M q X W (1 / (den:ℝ) / 4 / 4)) =
    publicPrecisions M q X den q_M a_C j_t G_C G_E := by
  have e : 1 / (den:ℝ) / 4 / 4 = 1 / ((16*den:ℕ):ℝ) := by
    push_cast
    simp [div_eq_mul_inv]
    ring
  have hi : 1 / hashedXiSlot n K M q X W (1 / ((16*den:ℕ):ℝ)) =
      (precisionInv M q X den:ℝ) := by
    rw [hashedXiSlot, total_eq]
    unfold precisionInv
    push_cast
    simp [div_eq_mul_inv]
    ring
  rw [e, mSlot_eq, precision_formula, slotPrecisions, rSlot_eq]
  simp only [hi, ceilP, ceilC]

end WUP.GeneralTomography.PublicSchedule


