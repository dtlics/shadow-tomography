import WUP.GeneralTomography.StructuralRetainedRatio


namespace WUP.GeneralTomography
open WUP.Foundations

lemma retainedZeroEnv (B S_fp : ℕ) :
    SRamEncodesFPEnv (B := B) (S_fp := S_fp) (fun _ => sramZero (skWordWidth B)) (fun _ => 0) := by
  intro i
  simp only [sramZero, sramSignedVal, ↓reduceIte, Nat.zero_le, Int.ofNat_zero, and_self]

/-- Uniform word-RAM cost of preparing the two signed dyadic coefficients. -/
theorem retainedRatioCap {p B u v q : ℕ} (hq : q ≤ 4) (huv : u+v < 2^B) :
    sramWorstBitOps (sramRySqrtRatioProg (finiteEntryBits q p) u v) ≤
      128 * 300 * (2*(p+64)+B+40)^2 := by
  let b := finiteEntryBits q p
  let st : SRamState 24 12 (skWordWidth (ryWorkBits b u v)) :=
    {regs := fun _ => sramZero _, mem := fun _ => sramZero _, coinIdx := 0}
  have hc := (sramRySqrtRatioProg_spec b u v (fun _ => false) st (fun _ => 0)
    (retainedZeroEnv (ryWorkBits b u v) 6)).2.1
  have hlog : Nat.clog 2 (u+v+2) ≤ B+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    omega
  refine hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
  unfold ryWorkBits b finiteEntryBits
  omega

end WUP.GeneralTomography


