import WUP.FermionicPool.Table3AdaptiveController
import WUP.FermionicPool.Table3JointDecision

/-! End-to-end resource accounting for the mixed controller. Branches use
the actual preceding output. Each classical program is charged for the
executed branch, even when its worst case is larger. -/
noncomputable section
namespace WUP.FermionicPool.Table3Controller
open WUP.Foundations CostedBatchProtocol
open scoped Classical
set_option maxHeartbeats 1000000

variable {n B N : ℕ} {A : Type}

/-- Output, copies, gates, bit operations, queries and peak, in that order. -/
inductive Run {n B : ℕ} :
    {X : Type} → Table3Controller n B X → X → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | raw {X : Type} {P : CostedBatchProtocol (QubitVec n) X B}
      (h : IsExecutedShotTree P) (τ : P.Transcript) :
      Run (.raw P h) (transcriptOut τ) (transcriptCopies τ) (transcriptGates τ)
        (transcriptBitOps τ) (transcriptOracleCalls τ) (transcriptPeakQubits τ)
  | bits {X : Type} (c : BitComp X) :
      Run (.bits c) c.val 0 0 c.steps 0 0
  | ram {R L W : ℕ} (p : SRamProg R L W) (hp : sramMaxCoins p = 0)
      (s : SRamState R L W) :
      Run (.ram p hp s) (sramFinalState p (fun _ => false) s)
        0 0 (sramBitOps p (fun _ => false) s) 0 0
  | bind {X Y : Type} {P : Table3Controller n B X} {K : X → Table3Controller n B Y}
      {a : X} {b : Y} {c g r o q c' g' r' o' q' : ℕ}
      (h : Run P a c g r o q) (k : Run (K a) b c' g' r' o' q') :
      Run (.bind P K) b (c+c') (g+g') (r+r') (o+o') (max q q')

theorem run_exact (P : Table3Controller n B A) (τ : P.erase.Transcript) :
    Run P (transcriptOut τ) (transcriptCopies τ) (transcriptGates τ)
      (transcriptBitOps τ) (transcriptOracleCalls τ) (transcriptPeakQubits τ) := by
  induction P with
  | raw Q h => exact .raw h τ
  | bits c => exact .bits c
  | ram p hp s =>
    obtain ⟨_,_,_,_,_,_,h⟩ := realizedDetRAM_spec n B p hp
    revert τ
    simp only [erase]
    rw [h s]
    intro τ
    exact .ram p hp s
  | bind P K ih ik =>
    revert τ
    simp only [erase]
    intro τ
    rw [costedBind_transcriptOut, costedBind_transcriptCopies, costedBind_transcriptGates,
      costedBind_transcriptBitOps, costedBind_transcriptOracleCalls, costedBind_transcriptPeakQubits]
    exact .bind (ih _) (ik _ _)

variable {C W : ℕ} {isOcc : Fin n → Bool}

def finishJoint (P : Table3Controller n B (Rows12Scores N n))
    (H : FermionicObjective n) (ε : ℝ) (mode : Bool)
    (e : Fin C ≃ ExcitationCandidate n isOcc) (hC : 0 < C)
    (layout : Fin (42*C) → Option (PreloadWord n))
    (p : SRamProg 15 (42*C) W) (hp : sramMaxCoins p = 0) :
    Table3Controller n B (Rows12Answer isOcc) :=
  .bind (.bind P (fun s => .bits (jointInput H ε mode W layout s))) (fun st =>
    .bind (.ram p hp st) (fun out => .bits (.pure (jointOutput H ε e hC out))))

theorem erase_finishJoint (P : Table3Controller n B (Rows12Scores N n))
    (H : FermionicObjective n) (ε : ℝ) (mode : Bool)
    (e : Fin C ≃ ExcitationCandidate n isOcc) (hC : 0 < C)
    (layout : Fin (42*C) → Option (PreloadWord n))
    (p : SRamProg 15 (42*C) W) (hp : sramMaxCoins p = 0) :
    (P.finishJoint H ε mode e hC layout p hp).erase =
      jointRun H ε mode e hC layout p P.erase := by rfl

end WUP.FermionicPool.Table3Controller
