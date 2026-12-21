import WUP.PauliTomography.UniformPairOuter

/-! # Single controller for paired dyadic Pauli tomography

The RAM holding the packed Pauli list is the only label input. No rank, mask,
vote or angle is supplied to the machine. Repetition uses the integer records
from the controller, with just the final RAM outputs interpreted as estimates.
-/
noncomputable section
namespace WUP.PauliTomography.UniformPair
open WUP.PauliTomography.UniformPublic
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement WUP.FeedbackInfo
  WUP.GeneralTomography AdaptiveBatchProtocol
variable {n M E F : ℕ} {P : Fin M → PauliString n} {m : ℕ → ℕ}
set_option maxHeartbeats 2000000

def publicMemory (P : Fin M → PauliString n) (E F : ℕ) :=
  final P E F (Nat.ceil pairLambda) (fun _ => false)

def controller (n M : ℕ) (m : ℕ → ℕ) :=
  UniformMedian.amplified (repeatFromMemory n M m / 2) (wordDen n M m)
    (runFromMemoryWords n M m)

def algorithm (P : Fin M → PauliString n) (E F : ℕ) :=
  controller n M (publicMemory P E F)

theorem memory_ready (P : Fin M → PauliString n) (E F : ℕ) :
    Ready P E F (Nat.ceil pairLambda) (publicMemory P E F) :=
  (compiled_spec P E F (Nat.ceil pairLambda) (fun _ => false)).1

def fromPublic (n M : ℕ) (m : ℕ → ℕ) : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2 :=
  let k := repeatFromMemory n M m / 2
  let Q := runFromMemory pulseSK n M m
  protoMap (fun (rows : Fin (2*k+1) → Fin M → ℝ) i =>
    realMedian (fun r => rows r i)) (protoRepeat (2*k+1) Q)

lemma direct_pos (hd : 0 < wordDen n M m) (hf : m (schedAt n M + 19) = 1) :
    0 < m (schedAt n M + 21) := by
  simpa [wordDen,hf] using hd

theorem controller_eq (hr : Ready P E F (Nat.ceil pairLambda) m) (hd : 0 < wordDen n M m) :
    controller n M m = fromPublic n M m := by
  unfold controller
  rw [UniformMedian.amplified_eq (show 0 < wordDen n M m from hd)]
  have h := runFromMemoryWords_eq n M m
    (direct_pos hd) (route_codes hr)
  unfold decodeWords at h
  unfold UniformMedian.decode
  rw [h]
  rfl

theorem words_fit (hr : Ready P E F (Nat.ceil pairLambda) m) (hd : 0 < wordDen n M m)
    (τ : (runFromMemoryWords n M m).Transcript) (i : Fin M) :
    transcriptOut τ i ≤ 2*wordDen n M m :=
  runFromMemoryWords_bound n M m (direct_pos hd) (route_codes hr) τ i

end WUP.PauliTomography.UniformPair
