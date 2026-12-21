import WUP.ADAPTGradients.StructuralL1Bound
import WUP.PauliTomography.StructuralSynthWork

/-! Worst-case execution cost for the selected gradient procedure.
Every feedback history is allowed, including histories of probability zero. -/
namespace WUP.ADAPTGradients.L1

open WUP.Foundations WUP.GeneralTomography WUP.PauliTomography L1Calibration
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

variable {M B w n a : ℕ}

/-- The two sine calls use the arguments in the feedback entry generator.
The remaining terms pay for the multiply-shifts and final rounding. -/
def feedbackOps (s j b : ℕ) : ℕ :=
  if s = 0 then 16 * (feedbackTrigPrec b + 8) else
  let S := feedbackTrigPrec b
  let h := 2 ^ (s-1)
  let πw := ramApproxPi S S
  let call := fun k => (ramApproxSin S S
    (natToWord (S+4) ((wordToNat πw.val * k) / 2 ^ s))).cost.totalOps
  πw.cost.totalOps + 2 * (48 * (S+s+16)^2) +
    (call (if j ≤ h then j else 2*h-j) + call (if j ≤ h then h-j else j-h)) +
    16 * (S+8)

lemma feedbackOps_le (s j b : ℕ) : feedbackOps s j b ≤ feedbackPhasePrepBitOps s b := by
  unfold feedbackOps feedbackPhasePrepBitOps
  split
  · exact Nat.le_add_left _ _
  · dsimp only
    apply Nat.add_le_add_right
    apply Nat.add_le_add_left
    rw [two_mul (100 * (feedbackTrigPrec b + 1) * (sinWordWidth (feedbackTrigPrec b) (feedbackTrigPrec b))^2)]
    apply Nat.add_le_add
    · apply ramApproxSin_totalOps_le
    · apply ramApproxSin_totalOps_le

abbrev Histories (m k : ℕ) := Fin (2*k+1) → (s : Fin m) → QubitVec s.val

def roundBits (s p : ℕ) (h : QubitVec s) :=
  let b := finiteEntryBits 1 p
  feedbackOps s (bitVal h) b + finiteSynthSteps 1 p (feedbackPhaseDyadicMat s h b)

def roundProgram (n a m s p : ℕ) (h : QubitVec s) :=
  sRecycledQpeRoundProg n a PUnit m s (sCompiledPhase1Word unconditionalFiniteSynthSpec s h p)

theorem roundBits_le {m s p : ℕ} (hp : 1 ≤ p) (hs : s < m) (h : QubitVec s) :
    roundBits s p h ≤ phaseOps unconditionalFiniteSynthSpec m p + finiteBitOps 1 p :=
  (Nat.add_le_add_right (feedbackOps_le s (bitVal h) (finiteEntryBits 1 p))
    (finiteSynthSteps 1 p (feedbackPhaseDyadicMat s h (finiteEntryBits 1 p)))).trans
    (phaseOps_spec unconditionalFiniteSynthSpec m p s hp hs h)

theorem feedback_operands (s p : ℕ) (hp : 1 ≤ p) (h : QubitVec s) :
    FiniteSynthOperands p (feedbackPhaseDyadicMat s h (finiteEntryBits 1 p)) :=
  finiteSynthOperands_valid p _ hp (vec1OfMat (phase1Mat (recycledFeedbackAngle s h)))
    (vec1OfMat_mem_unitary (phase1Mat_mem_unitary _))
    (fun x y => by
      rw [decodeFiniteMat_eq_decodeDyadicMat]
      exact feedbackPhaseDyadicMat_approx s h _ x y)

def programWork {n a : ℕ} (g : List (StructuralGradOracleStep n a PUnit)) : ℕ :=
  sGradProgGateCount g + sGradProgOracleCalls g

def repetitionWork (n a m p : ℕ) (h : (s : Fin m) → QubitVec s.val) : ℕ :=
  programWork (sPrepWProg n a PUnit) +
    ∑ s : Fin m, (programWork (roundProgram n a m s.val p (h s)) + roundBits s.val p (h s))

lemma repetitionWork_le (n a m p : ℕ) (hp : 1 ≤ p) (h : (s : Fin m) → QubitVec s.val) :
    repetitionWork n a m p h ≤
      (m * (2 + finiteGateCount 1 p) + (2^m-1) * (400 * (1+a+n)+60)) +
      (2 + 6 * (2^m-1)) + m * (phaseOps unconditionalFiniteSynthSpec m p + finiteBitOps 1 p) := by
  let b := phaseOps unconditionalFiniteSynthSpec m p + finiteBitOps 1 p
  let g := 400 * (1+a+n)+60
  have hprep : programWork (sPrepWProg n a PUnit) = 2 := rfl
  unfold repetitionWork
  rw [hprep]
  calc
    _ ≤ 2 + ∑ s : Fin m, ((2 + finiteGateCount 1 p + 2^(m-1-s.val)*g) +
        6 * 2^(m-1-s.val) + b) := by
      apply Nat.add_le_add_left
      apply Finset.sum_le_sum
      intro s _
      obtain ⟨hc,hg,_⟩ := sRecycledQpeRoundProg_spec n a PUnit m s.val
        (sCompiledPhase1Word unconditionalFiniteSynthSpec s.val (h s) p) 1 1 (fun _ => 1)
      have hl := (sCompiledPhase1Word_spec unconditionalFiniteSynthSpec s.val (h s) p hp).1
      unfold programWork roundProgram
      exact Nat.add_le_add (Nat.add_le_add
        (hg.trans (Nat.add_le_add_right (Nat.add_le_add_left hl _) _)) hc.le)
        (roundBits_le hp s.isLt (h s))
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_two_pow_rev,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      unfold b g
      ring

def initialExecution (inp : GradApproxOracleInput M B w) (q : Proc n a B)
    (runs : q.CalRuns) (h : Histories q.m_bits q.k_med) : ℕ :=
  let f := l1Finite inp
  (ramCheckEarlyA f).cost.totalOps + sL1OracleBits inp +
    if q.runStage1 then
      ctrlOps f q.m_bits q.k_med runs +
      ∑ i, repetitionWork n a q.m_bits q.p_qft (h i)
    else 0

theorem initialExecution_le (a : ℕ) {inp : GradApproxOracleInput M B w} (hv : inp.Valid)
    (hM : 2 ≤ M) (fresh append : Bool) (P : Fin M → PauliString n) (bits : ℕ) :
    let q := procedure a inp hv hM fresh append P bits
    ∀ (runs : q.CalRuns) (h : Histories q.m_bits q.k_med),
      initialExecution inp q runs h ≤ q.stage1Gates + q.stage1OracleCalls + q.stage1BitOps := by
  unfold procedure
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

def prepProgram (n a r : ℕ) (append : Bool) :=
  if append then sStage2AppendPrepProg n a PUnit r else sStage2CopyPrepProg n a r PUnit.unit

lemma prepProgram_le (q : Proc n a B) (runs : q.CalRuns) :
    programWork (prepProgram n a (q.rOf runs) q.isAppend) ≤
      q.prepGatesPerCopyOf runs + q.prepOraclesPerCopyOf runs := by
  unfold programWork prepProgram StructuralTwoStageProtocol.prepOraclesPerCopyOf
  split
  · obtain ⟨hc,hg,_⟩ := sStage2AppendPrepProg_spec n a (q.rOf runs) 1 1
    exact Nat.add_le_add hg hc.le
  · obtain ⟨hc,hg,_⟩ := sStage2CopyPrepProg_spec n a (q.rOf runs) PUnit.unit 1 1 (fun _ => 1)
    exact Nat.add_le_add hg hc.le

def executionWork (inp : GradApproxOracleInput M B w) (q : Proc n a B)
    (τ : q.Transcript) (h : Histories q.m_bits q.k_med) : ℕ :=
  initialExecution inp q τ.1 h +
    (programWork (prepProgram n a (q.rOf τ.1) q.isAppend) + q.prepBitOpsPerCopyOf τ.1) *
    (q.stage2CostedOf τ.1).transcriptCopies τ.2 +
    (q.stage2CostedOf τ.1).transcriptWork τ.2

theorem executionWork_le (a : ℕ) {inp : GradApproxOracleInput M B w} (hv : inp.Valid)
    (hM : 2 ≤ M) (fresh append : Bool) (P : Fin M → PauliString n) (bits : ℕ) :
    let q := procedure a inp hv hM fresh append P bits
    ∀ (τ : q.Transcript) (h : Histories q.m_bits q.k_med),
      executionWork inp q τ h ≤ q.actualWork τ ∧ (q.actualWork τ : ℝ) ≤ workRate n a inp bits := by
  intro q τ h
  refine ⟨?_, (procedure_worst a hv hM fresh append P bits τ).2.2⟩
  unfold executionWork
  refine (Nat.add_le_add_right (Nat.add_le_add
    (initialExecution_le a hv hM fresh append P bits τ.1 h)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (prepProgram_le q τ.1) _))) _).trans ?_
  unfold StructuralTwoStageProtocol.actualWork StructuralTwoStageProtocol.actualGates
    StructuralTwoStageProtocol.actualOracleCalls StructuralTwoStageProtocol.actualBitOps
    CostedBatchProtocol.transcriptWork
  exact le_of_eq (by ring)

end
end WUP.ADAPTGradients.L1
