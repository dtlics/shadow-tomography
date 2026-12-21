import WUP.ADAPTGradients.StructuralL1Scale
import WUP.ADAPTGradients.StructuralL1Calibration
import WUP.ADAPTGradients.StructuralL1Post
import WUP.ADAPTGradients.StructuralL1Raw

/-! A branch is chosen only from the folded calibration record and public data. -/
namespace WUP.ADAPTGradients.L1
noncomputable section
open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {n M B w a : ℕ} {inp : GradApproxOracleInput M B w} {P : Fin M → PauliString n}
  {fresh : Bool}

abbrev Med (inp : GradApproxOracleInput M B w) := BitWord (sL1CalibBits (l1Finite inp) + 1)

def stageY (inp : GradApproxOracleInput M B w) (d : Med inp) :=
  wordToNat (sL1ScaleY inp d).2

def stageW (inp : GradApproxOracleInput M B w) (d : Med inp) :=
  calibScaleWidthPred (approxInputFiniteWidth inp) (sL1CalibBits (l1Finite inp))
    (2 * sL1R inp d + 1) (calibTrigPrec (sL1CalibBits (l1Finite inp)))

def stop (inp : GradApproxOracleInput M B w) (d : Med inp) : Bool :=
  (ramCheckStage1Stop (l1Finite inp) (sL1CalibBits (l1Finite inp)) d).val

def uMed (inp : GradApproxOracleInput M B w) (d : Med inp) : ℝ :=
  (wordToNat d : ℝ) / (2 : ℝ) ^ sL1CalibBits (l1Finite inp)

lemma stage_spec (hv : inp.Valid) (ha : 1 < inp.A) (d : Med inp) :
    let f := (sL1ScaleY inp d).1
    let m := sL1CalibBits (l1Finite inp)
    let R := (wordToNat (ramApproxCalibRatio m d (2 * sL1R inp d + 1) (calibTrigPrec m)).val : ℝ) /
      (2 : ℝ) ^ calibTrigPrec m
    0 < wordToNat f.den ∧ 0 < intWordToInt f.num ∧
    ratWordToReal f = max (inp.tau / 4) (min (2 * inp.upperLam) (inp.upperLam * R)) ∧
    (inp.tau / 4 ≤ ratWordToReal f ∧ ratWordToReal f ≤ 2 * inp.upperLam) ∧
    stageY inp d = Nat.ceil (ratWordToReal f / inp.tau) ∧
    (1 ≤ stageY inp d ∧ (stageY inp d : ℝ) ≤ 2 * inp.A + 1) := by
  obtain ⟨hl, _, _, _, _, _, ht, hA, _⟩ := l1Finite_fields inp hv
  rw [← hl, ← ht, ← hA]
  exact ramComputeClampedScaleAndY_all_branches (l1Finite inp) (l1Finite_valid inp hv)
    (hA.symm ▸ ha) _ d (2 * sL1R inp d + 1) (calibTrigPrec _)

structure Branch (n B : ℕ) where
  batch : ℕ
  p : CostedBatchProtocol (QubitVec (n+1)) (Fin B → ℝ) batch

def halted (n B : ℕ) : Branch n B :=
  ⟨0, .halt (fun _ => 0) 0 0⟩

abbrev Raw (inp : GradApproxOracleInput M B w) (fresh : Bool)
    (P : Fin M → PauliString n) (d : Med inp) :=
  L1Raw n M fresh P (stageY inp d) inp.delta

def active (d : Med inp) (R : Raw inp fresh P d) : Branch n B :=
  ⟨R.B, CostedBatchProtocol.costedMap (l1Post inp (sL1ScaleY inp d).1 R.D)
    (l1PostBits inp (stageW inp d) R.D) 0 R.p⟩

def branch (d : Med inp) (R : Raw inp fresh P d) : Branch n B :=
  if stop inp d then halted n B else active d R

def rawFamily (inp : GradApproxOracleInput M B w) (hv : inp.Valid) (ha : 1 < inp.A)
    (fresh : Bool) (P : Fin M → PauliString n) (hM : 2 ≤ M) (d : Med inp) :
    Raw inp fresh P d :=
  Classical.choice (l1Raw_nonempty fresh P hM (stage_spec hv ha d).2.2.2.2.2.1
    hv.delta_pos hv.delta_lt_half)

def Branch.Resources (q : Branch n B) (fresh : Bool) (budget : ℝ) : Prop :=
  (fresh = false → q.batch ≤ 2) ∧ ∀ t : q.p.Transcript,
    q.p.transcriptOracleCalls t = 0 ∧
    (fresh = false → q.p.transcriptPeakQubits t ≤ 2 * (n+1)) ∧
    ((q.p.transcriptWork t + q.p.transcriptCopies t : ℕ) : ℝ) ≤ budget

def rawBudget (n : ℕ) (inp : GradApproxOracleInput M B w) (d : Med inp) : ℝ :=
  l1RawWorkC * (((n + M + stageY inp d + 10 : ℕ):ℝ) + paperLog (1/inp.delta))^l1RawDeg

def branchBudget (n : ℕ) (inp : GradApproxOracleInput M B w) (d : Med inp) : ℝ :=
  rawBudget n inp d + 1000000 *
    (((M+B+w+stageW inp d+10 : ℕ):ℝ) + rawBudget n inp d) ^ 4

lemma resources (hv : inp.Valid) (d : Med inp) (R : Raw inp fresh P d) :
    (branch d R).Resources fresh (branchBudget n inp d) := by
  unfold branch
  split
  · refine ⟨fun _ => Nat.zero_le _, fun t => ⟨rfl, fun _ => Nat.zero_le _, ?_⟩⟩
    change ((0 : ℕ) : ℝ) ≤ _
    have hc := l1RawWorkC_ge_one
    have hl := paperLog_ge_one (1/inp.delta)
    rw [Nat.cast_zero]
    unfold branchBudget rawBudget
    positivity
  · refine ⟨R.hpair, ?_⟩
    unfold active
    dsimp only
    intro t
    rw [costedMap_transcriptOracleCalls_eq, costedMap_transcriptPeakQubits_eq,
      costedMap_transcriptWork_eq, costedMap_transcriptCopies_eq]
    refine ⟨R.hzero _, fun h => R.hpeak h _, ?_⟩
    let s := (CostedBatchProtocol.costedBindTranscriptEquiv R.p
      (fun z => CostedBatchProtocol.halt (l1Post inp (sL1ScaleY inp d).1 R.D z)
        (l1PostBits inp (stageW inp d) R.D) 0) t).1
    have hw : ((R.p.transcriptWork s + R.p.transcriptCopies s + Nat.clog 2 R.D : ℕ) : ℝ)
        ≤ rawBudget n inp d := R.hwork s
    have hp := l1PostBits_le inp hv (stageW inp d) R.D
    push_cast at hw hp ⊢
    have hW : (R.p.transcriptWork s : ℝ) + R.p.transcriptCopies s ≤ rawBudget n inp d :=
      le_trans (le_add_of_nonneg_right (by positivity)) hw
    have hD : (Nat.clog 2 R.D : ℝ) ≤ rawBudget n inp d :=
      le_trans (le_add_of_nonneg_left (by positivity)) hw
    rw [add_right_comm]
    refine add_le_add hW (hp.trans ?_)
    push_cast
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 4) (by norm_num)
    linarith only [hD]

end
end WUP.ADAPTGradients.L1


