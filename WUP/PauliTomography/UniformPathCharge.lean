import WUP.PauliTomography.UniformRunWords
import WUP.PauliTomography.UniformRunCost
import WUP.PauliTomography.UniformRetryPath

/-! Per-transcript charges on the word-producing protocol. The inner retry
schedule reserves a full node for each possible position in the depth-first
traversal, including skipped nodes. Vote counters use the actual votes. -/
noncomputable section
namespace WUP.PauliTomography.UniformPublic
open WUP.Foundations WUP.WeakMeasurement WUP.InfoGain AdaptiveBatchProtocol
variable {n M L : ℕ} {α β : Type} {d : Type} [Fintype d] [DecidableEq d]

def mapInput (g : α → β) (P : AdaptiveBatchProtocol d α 2)
    (τ : (protoMap g P).Transcript) : P.Transcript :=
  (protoBindTranscriptEquiv P (fun a => .halt (g a)) τ).1

def repeated (P : AdaptiveBatchProtocol d α 2) (price : P.Transcript → ℕ) :
    (b : ℕ) → (protoRepeat b P).Transcript → ℕ
  | 0, _ => 0
  | b+1, τ =>
    let g : (Fin b → α) → α → Fin (b+1) → α := fun v a => Fin.snoc v a
    let t := protoBindTranscriptEquiv (protoRepeat b P)
      (fun v => protoMap (g v) P) τ
    repeated P price b t.1 + price (mapInput (g (transcriptOut t.1)) P t.2)

theorem repeated_bound (P : AdaptiveBatchProtocol d α 2) (price : P.Transcript → ℕ)
    {C : ℕ} (h : ∀ τ, price τ ≤ C) (b : ℕ) (τ : (protoRepeat b P).Transcript) :
    repeated P price b τ ≤ b*C := by
  induction b with
  | zero => simp [repeated]
  | succ b ih =>
    rw [repeated,Nat.succ_mul]
    exact Nat.add_le_add (ih _) (h _)

def largeCharge (H : ℕ) (synth : UniformFiniteSynth1) (labels : Fin L → PauliString n)
    (e R k T Rt sk bits V : ℕ) (hk : 1 ≤ k) (hV : 0 < V)
    (τ : (largeWords synth labels e R k T Rt sk bits V hk hV).Transcript) : ℕ :=
  let drive := fun outs => UniformRetry.drive synth labels R e k hk
    (UniformPilot.params labels outs hV) (UniformPilot.mask labels outs e)
    Rt sk bits T T (fun _ => 0)
  let t := protoBindTranscriptEquiv (protoRepeat V (bellPilotStep n))
    (fun outs => protoMap (UniformPilot.answers labels outs e) (drive outs)) τ
  let outs := transcriptOut t.1
  let votes := transcriptOut (mapInput (UniformPilot.answers labels outs e) (drive outs) t.2)
  UniformRetry.pathOps R T (UniformPilot.mask labels outs e) T (fun _ => 0) votes +
    T*(H+UniformRetry.childOps H R)


def pricedRow (H : ℕ) (synth : UniformFiniteSynth1) (M : ℕ) (m : ℕ → ℕ)
    (labels : Fin L → PauliString n) (e R k T Rt sk bits K V flag : ℕ) :
    (runWordsOnRows synth M m labels e R k T Rt sk bits K V flag).Transcript →
      {x : ℕ // x ≤ ownCost n M L e V T K + UniformRetry.outerBudget L R T H} := by
  unfold runWordsOnRows
  split
  · exact fun _ => ⟨directCost n L K + restoreCost M L K, by unfold ownCost; omega⟩
  · split
    · split
      · rename_i hv
        exact fun τ => ⟨pilotCost n L e V + finishCost n L e V T + restoreCost M L (2^e) +
          largeCharge H synth labels e R k T Rt sk bits V hv.1 hv.2
            (mapInput (restore n M L (2^e) m)
              (largeWords synth labels e R k T Rt sk bits V hv.1 hv.2) τ),
          Nat.add_le_add (by unfold ownCost; omega) (UniformRetry.outerBudget_le R T H _ _)⟩
      · exact fun _ => ⟨0,Nat.zero_le _⟩
    · exact fun _ => ⟨0,Nat.zero_le _⟩

def rowCharge (H : ℕ) (synth : UniformFiniteSynth1) (M : ℕ) (m : ℕ → ℕ)
    (labels : Fin L → PauliString n) (e R k T Rt sk bits K V flag : ℕ)
    (τ : (runWordsOnRows synth M m labels e R k T Rt sk bits K V flag).Transcript) :=
  (pricedRow H synth M m labels e R k T Rt sk bits K V flag τ).val

set_option maxHeartbeats 1400000 in
theorem rowCharge_le (H : ℕ) (synth : UniformFiniteSynth1) (M : ℕ) (m : ℕ → ℕ)
    (labels : Fin L → PauliString n) (e R k T Rt sk bits K V flag : ℕ)
    (τ : (runWordsOnRows synth M m labels e R k T Rt sk bits K V flag).Transcript) :
    rowCharge H synth M m labels e R k T Rt sk bits K V flag τ ≤
      ownCost n M L e V T K + UniformRetry.outerBudget L R T H := by
  exact (pricedRow H synth M m labels e R k T Rt sk bits K V flag τ).property

def runCharge (H n M : ℕ) (m : ℕ → ℕ) :
    (runFromMemoryWords uniformFiniteSynth1_of_finiteSK n M m).Transcript → ℕ :=
  let z := fun i => m (schedAt n M + i)
  rowCharge H uniformFiniteSynth1_of_finiteSK M m (readLabels n M (m (M*n)) m)
    (z 0) (z 3) (z 5) (z 14) (z 16) (z 17) (z 18) (z 21) (z 22) (z 19)

end WUP.PauliTomography.UniformPublic

