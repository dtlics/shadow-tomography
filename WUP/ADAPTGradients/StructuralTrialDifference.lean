import WUP.ADAPTGradients.StructuralTrialPost
import WUP.ADAPTGradients.StructuralL1Stage1Work

namespace WUP.ADAPTGradients.Trial
noncomputable section
open WUP.Foundations WUP.PauliTomography

variable {N W M B w : ℕ}

def clipProg (W den : ℕ) : SRamProg 11 0 (W+1) :=
  SRamProg.seqList [
    .instr (.loadConst 8 (sramWrap (W+1) (2*den))),
    .instr (.cmpLt 10 8 1),
    .ifNz 10 (.instr (.mov 1 8)) .nop,
    .instr (.cmpLt 10 8 3),
    .ifNz 10 (.instr (.mov 3 8)) .nop]

def diffProg (W den : ℕ) : SRamProg 11 0 (W+1) :=
  .seq (clipProg W den) (sramSignedSub 0 1 2 3 4 5 6 7 8 9 10)

def diffStart (x y : Fin (2^W)) : SRamState 11 0 (W+1) where
  regs := fun i => if i = 1 then sramWrap _ x.val else if i = 3 then sramWrap _ y.val else sramZero _
  mem := Fin.elim0
  coinIdx := 0

lemma diffProg_cost (W den : ℕ) :
    sramWorstBitOps (diffProg W den) ≤ 63 * sramWordWidth (W+1) := by
  have h := sramSignedSub_worstBitOps (M_mem := 0) (W := W+1) (R := 11) 0 1 2 3 4 5 6 7 8 9 10
  simp only [diffProg, clipProg, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
  omega

set_option maxHeartbeats 1000000 in
lemma clipProg_exact (x y : Fin (2^W)) (den : ℕ) (hd : 2*den < 2^W) :
    let u := sramFinalState (clipProg W den) (fun _ => false) (diffStart x y)
    (u.regs 0).val = 0 ∧ (u.regs 2).val = 0 ∧
    (u.regs 1).val = min x.val (2*den) ∧ (u.regs 3).val = min y.val (2*den) := by
  have h := Nat.two_pow_pos W
  have h1 : 1 < 2^(W+1) := by rw [pow_succ]; omega
  have hx : x.val < 2^(W+1) := by rw [pow_succ]; omega
  have hy : y.val < 2^(W+1) := by rw [pow_succ]; omega
  have ht : 2*den < 2^(W+1) := by rw [pow_succ]; omega
  by_cases hdx : 2*den < x.val <;> by_cases hdy : 2*den < y.val <;>
    simp [sramFinalState, clipProg, SRamProg.seqList, execSRam, execSRamInstr, diffStart,
      SRamState.setReg, sramWrap_val, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt h1, hdx, hdy] <;> omega

set_option maxHeartbeats 1800000 in
theorem diffProg_exact (M depth den : ℕ) (s t : SRamState 8 N W) (i : Fin M)
    (hd : 2*den < 2^W) :
    let x := s.readMemNat (depth+i.val)
    let y := t.readMemNat (depth+i.val)
    let v := sramFinalState (diffProg W den) (fun _ => false) (diffStart x y)
    sramSignedVal (v.regs 4) (v.regs 5) = difference M depth den s t i := by
  intro x y v
  let u := sramFinalState (clipProg W den) (fun _ => false) (diffStart x y)
  obtain ⟨ha,hb,hx,hy⟩ := clipProg_exact x y den hd
  have hsum : (u.regs 1).val + (u.regs 3).val < 2^(W+1) := by
    dsimp only [u]
    rw [hx,hy,pow_succ]
    omega
  have h := sramSignedSub_spec (R := 11) (W := W+1)
    (rSA := 0) (rMA := 1) (rSB := 2) (rMB := 3) (rDS := 4) (rDM := 5)
    (rNegS := 6) (rNegM := 7) (rZero := 8) (rOne := 9) (rCmp := 10)
    (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (fun _ => false) u (by rw [show (u.regs 0).val = 0 from ha]; omega)
      (by rw [show (u.regs 2).val = 0 from hb]; omega) hsum
  refine h.1.trans ?_
  simp only [sramSignedVal, u, ha, hb, hx, hy, ↓reduceIte]
  rfl

def postCost (u : GradApproxOracleInput M B w) (N W den : ℕ) :=
  sL1OracleBits u + l1PostBits u (approxInputFiniteWidth u) (2*den) +
    M * (2*sramMemOpCost N W + sramWorstBitOps (diffProg W den) +
      2*sramMemOpCost (tiedPostMemSize M B)
        (l1PostWidth M B w (approxInputFiniteWidth u) (2*den)))

end
end WUP.ADAPTGradients.Trial
