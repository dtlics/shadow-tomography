import WUP.ADAPTGradients.StructuralL1Procedure
import WUP.ADAPTGradients.StructuralL1AllWork

/-! Global work and pair-width guarantees, including transcripts where calibration fails. -/
namespace WUP.ADAPTGradients.L1
noncomputable section
open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {n M B w a : ℕ} {inp : GradApproxOracleInput M B w} {P : Fin M → PauliString n}
  {fresh : Bool}

def workRate (n a : ℕ) (inp : GradApproxOracleInput M B w) (prepBits : ℕ) :=
  l1AllConst * (64 * sL1Base n a inp + (prepBits : ℝ)) ^ l1AllDeg + (sL1OracleBits inp : ℝ)

def Worst (q : Proc n a B) (inp : GradApproxOracleInput M B w) (fresh : Bool)
    (prepBits : ℕ) : Prop :=
  ∀ τ : q.Transcript,
    (q.stage2CostedOf τ.1).transcriptOracleCalls τ.2 = 0 ∧
    (fresh = false → q.batchSize τ ≤ 2 ∧ q.peakLiveQubits τ ≤ 2*(n+1)+a) ∧
    (q.actualWork τ : ℝ) ≤ workRate n a inp prepBits

private lemma charge (q : Proc n a B) (τ : q.Transcript) :
    q.actualWork τ ≤ q.stage1Gates + q.stage1OracleCalls + q.stage1BitOps +
      (q.prepGatesPerCopyOf τ.1 + (6*q.rOf τ.1 + 3) + q.prepBitOpsPerCopyOf τ.1 + 1) *
      ((q.stage2CostedOf τ.1).transcriptWork τ.2 + (q.stage2CostedOf τ.1).transcriptCopies τ.2) := by
  have hp : q.prepOraclesPerCopyOf τ.1 ≤ 6*q.rOf τ.1 + 3 := by
    unfold StructuralTwoStageProtocol.prepOraclesPerCopyOf
    split <;> omega
  let P := q.stage2CostedOf τ.1
  let c := P.transcriptCopies τ.2
  let w := P.transcriptWork τ.2
  let g := q.prepGatesPerCopyOf τ.1
  let b := q.prepBitOpsPerCopyOf τ.1
  let o := q.prepOraclesPerCopyOf τ.1
  calc
    _ = q.stage1Gates + q.stage1OracleCalls + q.stage1BitOps + ((g + o + b) * c + w) := by
      unfold StructuralTwoStageProtocol.actualWork StructuralTwoStageProtocol.actualGates
        StructuralTwoStageProtocol.actualOracleCalls StructuralTwoStageProtocol.actualBitOps
      dsimp only [w, c, g, b, o, P, CostedBatchProtocol.transcriptWork]
      ring
    _ ≤ q.stage1Gates + q.stage1OracleCalls + q.stage1BitOps +
        ((g + (6*q.rOf τ.1 + 3) + b) * (w+c) + (w+c)) := by
      have hc : c ≤ w+c := by omega
      have hw : w ≤ w+c := by omega
      gcongr
    _ = _ := by rw [add_mul _ 1, one_mul]

lemma compiled_worst (a : ℕ) (hv : inp.Valid) (ha : 1 < inp.A)
    (fresh append : Bool) (prepBits : ℕ) (family : ∀ d, Raw inp fresh P d) :
    Worst (compiled a inp fresh append P (sL1Stage1Bits inp) prepBits family) inp fresh prepBits := by
  let q := compiled a inp fresh append P (sL1Stage1Bits inp) prepBits family
  intro τ
  let d := median inp τ.1
  have hr := resources hv d (family d)
  obtain ⟨h0, hp, hw⟩ := hr.2 τ.2
  refine ⟨h0, fun h => ⟨hr.1 h, q.peakLiveQubits_le_pair_cap τ (hp h)⟩, ?_⟩
  refine (Nat.cast_le.mpr (charge q τ)).trans ?_
  rw [Nat.cast_add, Nat.cast_mul]
  exact le_trans (add_le_add (sL1Stage1Work_le n a inp hv)
    (mul_le_mul_of_nonneg_left hw (by positivity))) (l1AllWork_le n a inp hv ha d prepBits)

def early (a n : ℕ) (inp : GradApproxOracleInput M B w) (append : Bool) : Proc n a B :=
  StructuralTwoStageProtocol.constZero _ n a append (fun _ => 0) (sL1Stage1Bits inp)

open scoped Classical in
def procedure (a : ℕ) (inp : GradApproxOracleInput M B w) (hv : inp.Valid) (hM : 2 ≤ M)
    (fresh append : Bool) (P : Fin M → PauliString n) (prepBits : ℕ) : Proc n a B :=
  if ha : 1 < inp.A then
    compiled a inp fresh append P (sL1Stage1Bits inp) prepBits (rawFamily inp hv ha fresh P hM)
  else early a n inp append

lemma procedure_stage1 (a : ℕ) (hv : inp.Valid) (hM : 2 ≤ M)
    (fresh append : Bool) (P : Fin M → PauliString n) (prepBits : ℕ) :
    (procedure a inp hv hM fresh append P prepBits).runStage1 =
      !(ramCheckEarlyA (l1Finite inp)).val := by
  rw [ramCheckEarlyA_val _ (l1Finite_valid inp hv), (l1Finite_fields inp hv).2.2.2.2.2.2.2.1]
  unfold procedure
  split
  · rename_i h
    rw [decide_eq_false (not_le.mpr h)]
    rfl
  · rename_i h
    rw [decide_eq_true (le_of_not_gt h)]
    rfl

lemma procedure_worst (a : ℕ) (hv : inp.Valid) (hM : 2 ≤ M)
    (fresh append : Bool) (P : Fin M → PauliString n) (prepBits : ℕ) :
    Worst (procedure a inp hv hM fresh append P prepBits) inp fresh prepBits := by
  unfold procedure
  split
  · exact compiled_worst a hv ‹1 < inp.A› fresh append prepBits _
  · intro τ
    unfold early at *
    refine ⟨rfl, fun _ => ⟨Nat.zero_le _, ?_⟩, ?_⟩
    · rw [StructuralTwoStageProtocol.constZero_peakLiveQubits]
      omega
    · rw [StructuralTwoStageProtocol.constZero_actualWork]
      exact l1EarlyWork_le n a inp hv prepBits

open scoped Classical in
theorem procedure_jointFor (sharp : Bool) (a : ℕ) (hv : inp.Valid) (hM : 2 ≤ M)
    (fresh append : Bool) (P : Fin M → PauliString n) (prepBits : ℕ)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : HermitianMat (QubitVec n) ℂ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hBE : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (p : ProbDistribution ι)
    (V : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (target : Fin B → ℝ)
    (_happend : append = true → ∀ i, V i = 1) :
    let q := procedure a inp hv hM fresh append P prepBits
    let ψ := unitaryMulKet U hU (zeroQubitKet n)
    let Δ := residual H ψ
    Transfer inp P Δ (fun r => ampSuffixState U_H hBE.1 p V hV r ψ) target →
    1 - inp.delta ≤ probEvent (q.runLaw U hU U_H hBE.1 p V hV)
      (JointFor q inp fresh P sharp (max 1 (Δ * inp.T / inp.eps)) target) := by
  unfold procedure
  split
  · exact compiled_jointFor sharp a hM hv ‹1 < inp.A› fresh append (sL1Stage1Bits inp) prepBits _
      H U hU U_H hBE p V hV target
  · rename_i h
    intro q ψ Δ ht
    have hzero := ht.1 (le_of_not_gt h)
    rw [probEvent_eq_one_of_forall _ (fun τ => ?_)]
    · linarith only [hv.delta_pos]
    · obtain ⟨hs,hb⟩ := nonneg_ratesFor hv fresh P sharp (le_max_left 1 (Δ * inp.T / inp.eps))
      have hc : 0 ≤ calibrationRate inp := by
        have hL := hv.L_pos
        have hb' := hv.beta_pos
        have hh := paperLog_ge_one ((M:ℝ)/inp.delta)
        unfold calibrationRate
        positivity
      unfold JointFor
      have hz : q.actualOracleCalls τ = 0 :=
        StructuralTwoStageProtocol.constZero_actualOracleCalls
          WUP.GeneralTomography.unconditionalFiniteSynthSpec n a append (fun _ : Fin B => (0 : ℝ))
          (sL1Stage1Bits inp) τ
      have hout : q.output τ = (fun _ => 0) :=
        StructuralTwoStageProtocol.constZero_output
          WUP.GeneralTomography.unconditionalFiniteSynthSpec n a append (fun _ : Fin B => (0 : ℝ))
          (sL1Stage1Bits inp) τ
      rw [hz, hout, Nat.cast_zero]
      refine ⟨add_nonneg hc hs, fun _ => ?_, hzero⟩
      change ((0 : ℕ) : ℝ) ≤ _
      rw [Nat.cast_zero]
      exact hb

open scoped Classical in
theorem procedure_joint (a : ℕ) (hv : inp.Valid) (hM : 2 ≤ M)
    (fresh append : Bool) (P : Fin M → PauliString n) (prepBits : ℕ)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : HermitianMat (QubitVec n) ℂ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hBE : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (p : ProbDistribution ι)
    (V : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (target : Fin B → ℝ)
    (_happend : append = true → ∀ i, V i = 1) :
    let q := procedure a inp hv hM fresh append P prepBits
    let ψ := unitaryMulKet U hU (zeroQubitKet n)
    let Δ := residual H ψ
    Transfer inp P Δ (fun r => ampSuffixState U_H hBE.1 p V hV r ψ) target →
    1 - inp.delta ≤ probEvent (q.runLaw U hU U_H hBE.1 p V hV)
      (Joint q inp fresh (max 1 (Δ * inp.T / inp.eps)) target) :=
  procedure_jointFor false a hv hM fresh append P prepBits H U hU U_H hBE p V hV target _happend

open scoped Classical in
theorem procedure_rankJoint (a : ℕ) (hv : inp.Valid) (hM : 2 ≤ M)
    (fresh append : Bool) (P : Fin M → PauliString n) (prepBits : ℕ)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : HermitianMat (QubitVec n) ℂ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hBE : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (p : ProbDistribution ι)
    (V : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (target : Fin B → ℝ)
    (_happend : append = true → ∀ i, V i = 1) :
    let q := procedure a inp hv hM fresh append P prepBits
    let ψ := unitaryMulKet U hU (zeroQubitKet n)
    let Δ := residual H ψ
    Transfer inp P Δ (fun r => ampSuffixState U_H hBE.1 p V hV r ψ) target →
    1 - inp.delta ≤ probEvent (q.runLaw U hU U_H hBE.1 p V hV)
      (RankJoint q inp fresh P (max 1 (Δ * inp.T / inp.eps)) target) :=
  procedure_jointFor true a hv hM fresh append P prepBits H U hU U_H hBE p V hV target _happend

end
end WUP.ADAPTGradients.L1
