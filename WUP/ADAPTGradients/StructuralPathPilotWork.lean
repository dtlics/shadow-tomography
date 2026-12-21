import WUP.ADAPTGradients.StructuralPathPilot
import WUP.ADAPTGradients.StructuralL1UniformExecution

/-! Feedback synthesis and calibrated classical work of the pilot. -/
namespace WUP.ADAPTGradients.L1
open WUP.Foundations WUP.GeneralTomography WUP.PauliTomography L1Calibration
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
variable {w n a : ℕ}

def pilotInitial (inp : GradApproxOracleInput 0 0 w) (q : Pilot n a)
    (runs : q.CalRuns) (h : Histories q.m_bits q.k_med) : ℕ :=
  let f := l1Finite inp
  (ramCheckEarlyA f).cost.totalOps + sL1OracleBits inp +
    if q.runStage1 then
      ctrlOps f q.m_bits q.k_med runs +
      ∑ i, repetitionWork n a q.m_bits q.p_qft (h i)
    else 0

theorem pilotInitial_le (n a : ℕ) (inp : GradApproxOracleInput 0 0 w) :
    let q := pilot n a inp
    ∀ (runs : q.CalRuns) (h : Histories q.m_bits q.k_med),
      pilotInitial inp q runs h ≤ q.stage1Gates + q.stage1OracleCalls + q.stage1BitOps := by
  unfold pilot
  split
  · intro q runs h
    let f := l1Finite inp
    let m := sL1CalibBits f
    let k := sL1MedReps f
    let p := sL1QftPrec f
    let g := m * (2 + finiteGateCount 1 p) + (2^m-1) * (400 * (1+a+n)+60)
    let c := 2 + 6 * (2^m-1)
    let b := phaseOps unconditionalFiniteSynthSpec m p
    have hsum : (∑ i, repetitionWork n a m p (h i)) ≤
        (2*k+1) * (g + c + m * (b + finiteBitOps 1 p)) := by
      have he := Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => repetitionWork_le n a m p (le_max_left _ _) (h i))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at he
      exact he
    change (ramCheckEarlyA f).cost.totalOps + sL1OracleBits inp +
      (ctrlOps f m k runs + ∑ i, repetitionWork n a m p (h i)) ≤
        (2*k+1)*g + (2*k+1)*c +
          ((ramCheckEarlyA f).cost.totalOps + (2*k+1)*m*finiteBitOps 1 p +
           (2*k+1)*m*b + ctrlMax f m k + sL1OracleBits inp)
    exact (Nat.add_le_add_left (Nat.add_le_add (ctrlOps_le f m k runs) hsum) _).trans
      (le_of_eq (by ring))
  · intro q runs h
    change (ramCheckEarlyA (l1Finite inp)).cost.totalOps + sL1OracleBits inp + 0 ≤
      0 + 0 + sL1Stage1Bits inp
    unfold sL1Stage1Bits
    dsimp only
    omega

def pilotSynthesis (q : Pilot n a) (h : Histories q.m_bits q.k_med) : ℕ :=
  if q.runStage1 then
    ∑ i, ∑ j : Fin q.m_bits, finiteSynthWork q.p_qft
      (feedbackPhaseDyadicMat j.val (h i j) (finiteEntryBits 1 q.p_qft))
  else 0

lemma pilotSynthesis_le (inp : GradApproxOracleInput 0 0 w)
    (q : Pilot n a) (τ : q.Transcript) (h : Histories q.m_bits q.k_med) :
    pilotSynthesis q h ≤ skSramOverhead * pilotInitial inp q τ.1 h := by
  unfold pilotSynthesis pilotInitial
  split
  · refine le_trans ?_ (Nat.mul_le_mul_left skSramOverhead (Nat.le_add_left _ _))
    refine le_trans ?_ (Nat.mul_le_mul_left skSramOverhead (Nat.le_add_left _ _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold repetitionWork
    refine le_trans ?_ (Nat.mul_le_mul_left skSramOverhead (Nat.le_add_left _ _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold roundBits finiteSynthWork
    exact Nat.mul_le_mul_left _
      ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  · exact Nat.zero_le _

theorem pilot_generated (n a : ℕ) {inp : GradApproxOracleInput 0 0 w} (hv : inp.Valid) :
    let q := pilot n a inp
    ∀ (τ : q.Transcript) (h : Histories q.m_bits q.k_med),
      pilotInitial inp q τ.1 h ≤ q.actualWork τ ∧
      ((q.actualWork τ + pilotSynthesis q h : ℕ) : ℝ) ≤ (1+(skSramOverhead:ℝ)) *
        (sL1Stage1Const * (64 * sL1Base n a inp)^sL1Stage1Deg + (sL1OracleBits inp : ℝ)) := by
  intro q τ h
  have hi : pilotInitial inp q τ.1 h ≤ q.actualWork τ := by
    refine (pilotInitial_le n a inp τ.1 h).trans ?_
    unfold StructuralTwoStageProtocol.actualWork StructuralTwoStageProtocol.actualGates
      StructuralTwoStageProtocol.actualBitOps StructuralTwoStageProtocol.actualOracleCalls
    dsimp only [q]
    omega
  have hs := (pilotSynthesis_le inp q τ h).trans (Nat.mul_le_mul_left _ hi)
  have hw := (pilot_worst n a hv τ).2.2
  refine ⟨hi,?_⟩
  rw [Nat.cast_add,add_mul,one_mul]
  refine add_le_add hw ((Nat.cast_le.mpr hs).trans ?_)
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
end
end WUP.ADAPTGradients.L1
