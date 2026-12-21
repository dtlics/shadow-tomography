import WUP.PauliTomography.UniformMainTheorem
import WUP.PauliTomography.UniformStageBounds
import WUP.PauliTomography.UniformPathCharge

/-! # End-to-end per-transcript cost on the released word controller -/
noncomputable section
namespace WUP.PauliTomography.UniformPublic
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement AdaptiveBatchProtocol Schedule
variable {n M : ℕ}
set_option maxHeartbeats 2500000

def ramFootprint {R N W : ℕ} (p : SRamProg R N W) :=
  NatExpr.syntaxNodes p + sramWorstBitOps p + (R+N)*W

def transcriptCost (P : Fin M → PauliString n) (E F : ℕ)
    (τ : (algorithm P E F).Transcript) :=
  let st := memory P E F
  let k := repeatFromMemory n M st / 2
  let D := wordDen n M st
  let run := runFromMemoryWords uniformFiniteSynth1_of_finiteSK n M st
  let t := mapInput (fun rows i => rowDecode D (UniformMedian.aggregate D rows i))
    (protoRepeat (2*k+1) run) τ
  ramFootprint (compiled n M E F (Nat.ceil pauliLambda)) +
    repeated run (runCharge (stageBudget (envelope P E F)) n M st) (2*k+1) t +
    ramFootprint (UniformMedian.machine k M D)

theorem transcriptCost_le (P : Fin M → PauliString n) (E F : ℕ)
    (τ : (algorithm P E F).Transcript) :
    transcriptCost P E F τ ≤ controllerBudget P E F := by
  let st := memory P E F
  let z := fun i => st (schedAt n M + i)
  let H := stageBudget (envelope P E F)
  let L := st (M*n)
  let b := repeatFromMemory n M st
  let k := b/2
  let D := wordDen n M st
  have hb : 2*k+1 = b := by
    have hb : b = Schedule.repetitions (Schedule.ofInput P E F).J F :=
      (memory_ready P E F).values 20
    unfold k
    rw [hb]
    unfold Schedule.repetitions
    omega
  have hrun (t : (runFromMemoryWords uniformFiniteSynth1_of_finiteSK n M st).Transcript) :
      runCharge H n M st t ≤ ownCost n M L (z 0) (z 22) (z 14) (z 21) +
        UniformRetry.outerBudget L (z 3) (z 14) H :=
    rowCharge_le H uniformFiniteSynth1_of_finiteSK M st (readLabels n M L st)
      (z 0) (z 3) (z 5) (z 14) (z 16) (z 17) (z 18) (z 21) (z 22) (z 19) t
  refine Nat.add_le_add (Nat.add_le_add (overhead_bound n M E F (Nat.ceil pauliLambda)) ?_)
    (UniformMedian.overhead_bound k M D)
  exact (repeated_bound (runFromMemoryWords uniformFiniteSynth1_of_finiteSK n M st)
    (runCharge H n M st) hrun (2*k+1) _).trans (Nat.mul_le_mul_right _ hb.le)

theorem main_uniform_accounted :
    ∃ (K A B : ℝ) (d e : ℕ), 0 < K ∧ 0 < A ∧ 0 < B ∧
    ∀ {n M : ℕ}, 2 ≤ M → ∀ (P : Fin M → PauliString n) (ε δ : ℝ),
      0 < ε → ε < 1 → 0 < δ → δ < 1/2 →
      let st := memory P (bitsFor ε) (bitsFor δ)
      let Q := algorithm P (bitsFor ε) (bitsFor δ)
      let b := repeatFromMemory n M st
      let den := wordDen n M st
      let rank := (pauliCommMatrix P).rank / 2
      ∃ C G D : ℕ,
        ResetTreeCert Q C (b*G) (2*n) (b*D) ∧
        (C : ℝ) ≤ K*ε⁻¹^4*paperLog (2+(rank:ℝ))*paperLog ((M:ℝ)/δ) ∧
        (b : ℝ) ≤ 12 * paperLog (1/δ) ∧
        0 < den ∧
        ((G+D+den : ℕ) : ℝ) ≤ A * ((n:ℝ) + (M:ℝ) + 2*ε⁻¹)^d ∧
        Dispatch (envelope P (bitsFor ε) (bitsFor δ)) (ofInput P (bitsFor ε) (bitsFor δ)) ∧
        (∀ τ : Q.Transcript, (transcriptCost P (bitsFor ε) (bitsFor δ) τ : ℝ) ≤
          B * (sizeReal n M ε δ)^e) ∧
        (∀ τ : Q.Transcript, ∀ i, ∃ z : ℤ, z.natAbs ≤ den ∧ transcriptOut τ i = (z:ℝ)/(den:ℝ)) ∧
        ∀ ρ, 1 - δ ≤ probEvent (Q.transcriptLaw (iidSupply ρ))
          (fun τ => ∀ i, |transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by

  obtain ⟨K,A,B,d,e,hK,hA,hB,h⟩ := main_uniform
  refine ⟨K,A,B,d,e,hK,hA,hB,?_⟩
  intro n M hM P ε δ hε hε1 hδ hδ1 st Q b den rank
  obtain ⟨C,G,D,cert,hc,hb,hd,hw,hs,hcost,grid,ha⟩ := h hM P ε δ hε hε1 hδ hδ1
  exact ⟨C,G,D,cert,hc,hb,hd,hw,hs,
    fun τ => (Nat.cast_le.mpr (transcriptCost_le P _ _ τ)).trans hcost,grid,ha⟩

end WUP.PauliTomography.UniformPublic

