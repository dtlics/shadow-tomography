import WUP.GeneralTomography.StructuralSpaceSlotWork
import WUP.GeneralTomography.StructuralSpaceFiniteControl

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement SynthesisWork
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- The exact common radical and the three controlled gate compilations all fit
within the control allocation as soon as four gate slots are available. -/
lemma slotControlCache_le {p G : ℕ} (hp : 1 ≤ p) (hG : 4 ≤ G) :
    pilotControlCacheWork p ≤ G * structuralSKBitOps 2 p := by
  let w := 2 * finiteEntryBits 2 p + 4
  let B := finiteWorkBits 2 p + 16
  have hw : sramWordWidth w ≤ B := by
    unfold sramWordWidth w B finiteEntryBits finiteWorkBits finiteGivensCutBits
    omega
  have hw2 := Nat.pow_le_pow_left hw 2
  have hB : B ≤ B^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have hu : B^2 ≤ finiteBitOps 2 p := by
    unfold finiteBitOps
    dsimp only
    unfold B
    omega
  have hroot : 4*sramAluCost w + 2*sramMulCost w ≤ structuralSKBitOps 2 p := by
    unfold sramAluCost sramMulCost structuralSKBitOps skSramOverhead
    omega
  have hcc : pilotControlCacheWork p ≤ 4*sramAluCost w + 2*sramMulCost w +
      3*structuralSKBitOps 2 p := pilotControlCacheWork_le p hp
  exact hcc.trans (le_trans (by omega : _ ≤ 4 * structuralSKBitOps 2 p) (Nat.mul_le_mul_right _ hG))

def finiteSlotCacheWork {M : ℕ} (ps pc pg r m q : ℕ) (weights : Fin M → ℤ) (l f : ℕ) :=
  prepWork ps (finiteSlotMass q weights l) + pilotControlCacheWork pc +
    prepWork pg (taylorPrepWeight m (∑ i, ((weights i).natAbs + l)) (2*2^f*r))

lemma finiteSlotCacheWork_le {M pc G : ℕ} (ps pg r m q : ℕ) (weights : Fin M → ℤ) (l f : ℕ)
    (hp : 1 ≤ pc) (hG : 4 ≤ G) :
    finiteSlotCacheWork ps pc pg r m q weights l f ≤ finiteSlotWork ps pc pg r m q G weights l f :=
  Nat.add_le_add (Nat.add_le_add le_rfl (slotControlCache_le hp hG)) le_rfl

/-- The slot's controlled word reads the same finite H/T/T† cache as the pilot.
The remaining two PREPARE operations use integer masses from the rounded feedback. -/
theorem finiteSlotWord_from_cache {M a_qeq q_M k d : ℕ}
    (ps pc pg r m : ℕ) (hqM : M ≤ 2^q_M)
    (weights : Fin M → ℤ) (l f : ℕ) (b : Fin M → Fin (4*k)) (g : QubitVec M)
    (w_qeq : List (CliffordTGate (a_qeq + (q_M + d)))) :
    let a := slotHamAncWidth a_qeq q_M
    let w := finiteCompiledSlotHamEncWord ps hqM weights l b g w_qeq
    let ctrl := w.flatMap (finiteCtrlGate pc (h6En (h7QLen m) m a (4*k+d))
      (h6ShDataEmb (h7QLen m) m a (4*k+d))
      (h6En_ne_shData (h7QLen m) m a (4*k+d)))
    finiteCompiledSlotCleanSimWord ps pc pg r m hqM weights l (2^f) b g w_qeq =
      embedCliffordTWord (h7CanonWireEquiv m a (4*k+d)).symm.toEmbedding
        (adjointCliffordTWord (finiteSim pg (∑ i, ((weights i).natAbs + l)) (2*2^f) r ctrl)) := by
  dsimp only [finiteCompiledSlotCleanSimWord, compiledCtrlCliffordTWord]
  rw [finiteCtrlGate_eq]

end WUP.GeneralTomography
