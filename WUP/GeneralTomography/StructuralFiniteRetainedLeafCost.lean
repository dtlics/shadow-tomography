import WUP.GeneralTomography.StructuralFiniteRetainedRatioCap
import WUP.GeneralTomography.StructuralFiniteRetainedBE

/-! Concrete integer generation work for the local leaves of a retained synthesis trace. -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations

/-- The signed coefficients are read from the output of the deterministic SRAM program,
starting with zero memory. The entry wiring (transpose, signs, column phases and control)
uses these two coefficients directly, with no real-valued rotation oracle. -/
def RetainedCoeffs (b u v t : ℕ) : Prop :=
  let B := ryWorkBits b u v
  let prog := sramRySqrtRatioProg b u v
  let st : SRamState 24 12 (skWordWidth B) :=
    { regs := fun _ => sramZero _, mem := fun _ => sramZero _, coinIdx := 0 }
  t = sramWorstBitOps prog ∧ sramMaxCoins prog = 0 ∧
    ∀ cs, ∃ env : Fin 6 → ℤ,
      SRamEncodesFPEnv (B := B) (S_fp := 6) (sramFinalState prog cs st).mem env ∧
      (env 0,env 1) = rySqrtRatioCosSin b u v

lemma retainedCoeffs_run (b u v : ℕ) :
    RetainedCoeffs b u v (sramWorstBitOps (sramRySqrtRatioProg b u v)) := by
  let st : SRamState 24 12 (skWordWidth (ryWorkBits b u v)) :=
    { regs := fun _ => sramZero _, mem := fun _ => sramZero _, coinIdx := 0 }
  have hs := fun cs => sramRySqrtRatioProg_spec b u v cs st (fun _ => 0)
    (retainedZeroEnv (ryWorkBits b u v) 6)
  refine ⟨rfl,(hs (fun _ => false)).1,fun cs => ?_⟩
  obtain ⟨env,h₁,h₂,_⟩ := (hs cs).2.2
  exact ⟨env,h₁,h₂⟩

/-- Each generator is tied to the entry function supplied to the compiler. The output
selector uses the *swapped* masses. A controlled two-wire rotation uses precision for
three wires. X uses the fixed binary constants directly. -/
inductive RetainedEntryRun (p : ℕ) {d : ℕ} : LocalGate d → ℕ → Prop where
  | ratio (u v : ℕ) {i U hu he t} (h : RetainedCoeffs (finiteEntryBits 2 p) u v t) :
      RetainedEntryRun p (.one i U hu (fun b => rySqrtRatioEntryMat b u v) he) t
  | out (u v : ℕ) (z₀ z₁ : RetainedPhase) {i U hu he t}
      (h : RetainedCoeffs (finiteEntryBits 2 p) v u t) :
      RetainedEntryRun p (.one i U hu (retainedOutEntry u v z₀ z₁) he) t
  | flip {i U hu he} : RetainedEntryRun p (.one i U hu retainedXEntry he) 0
  | scaled (Q m : ℕ) {i j hij U hu he t}
      (h : RetainedCoeffs (finiteEntryBits 3 p) (Q^2-m) m t) :
      RetainedEntryRun p (.two i j hij U hu (retainedScaledRotEntry Q m) he) t

set_option maxHeartbeats 1000000 in
theorem RetainedLeaf.accounting {p B d : ℕ} {g : LocalGate d} (hg : RetainedLeaf B g)
    (hp : 1 ≤ p) :
    ∃ t, RetainedEntryRun p g t ∧
      t + skSramOverhead * compiledCtrlLocalGateSteps unconditionalFiniteSynthSpec p g ≤
        retainedUnitCap p B := by
  have hs {q : ℕ} (hq : q ≤ 4) (m : DyadicMat q) :
      skSramOverhead * unconditionalFiniteSynthSpec.synthSteps q p m ≤ RetainedSynth.skCap p :=
    (structuralSKBitOps_ge_mul_steps q p hp m).trans (RetainedSynth.skCap_le hq hp le_rfl)
  have hstep : skSramOverhead * compiledCtrlLocalGateSteps unconditionalFiniteSynthSpec p g ≤
      RetainedSynth.skCap p := by
    cases g <;> simp only [compiledCtrlLocalGateSteps]
    · exact hs (by decide : 2 ≤ 4) _
    · exact hs (by decide : 3 ≤ 4) _
  suffices he : ∃ t, RetainedEntryRun p g t ∧ t ≤ 128 * 300 * (2*(p+64)+B+40)^2 by
    obtain ⟨t,hr,ht⟩ := he
    refine ⟨t,hr,?_⟩
    unfold retainedUnitCap
    omega
  cases hg with
  | ratio u v h =>
    exact ⟨_,.ratio u v (retainedCoeffs_run _ _ _),
      retainedRatioCap (p:=p) (by decide : 2 ≤ 4) h⟩
  | out u v z₀ z₁ h =>
    have hv : v+u < 2^B := by omega
    exact ⟨_,.out u v z₀ z₁ (retainedCoeffs_run _ _ _),
      retainedRatioCap (p:=p) (by decide : 2 ≤ 4) hv⟩
  | flip => exact ⟨_,.flip,Nat.zero_le _⟩
  | scaled Q m h hm =>
    have hv : Q^2-m+m < 2^B := by omega
    exact ⟨_,.scaled Q m (retainedCoeffs_run _ _ _),
      retainedRatioCap (p:=p) (by decide : 3 ≤ 4) hv⟩

end WUP.GeneralTomography

