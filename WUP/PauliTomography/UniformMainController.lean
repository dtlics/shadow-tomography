import WUP.PauliTomography.UniformMainAccuracy
import WUP.PauliTomography.UniformRunWords

/-! # Single controller for dyadic Pauli tomography

The RAM holding the packed Pauli list is the only label input. No rank, mask,
vote or angle is supplied to the machine. Repetition uses the integer records
from the controller, with just the final RAM outputs interpreted as estimates.
-/
noncomputable section
namespace WUP.PauliTomography.UniformPublic
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement WUP.FeedbackInfo
  WUP.GeneralTomography AdaptiveBatchProtocol
variable {n M E F : ℕ} {P : Fin M → PauliString n} {m : ℕ → ℕ}
set_option maxHeartbeats 2000000

def memory (P : Fin M → PauliString n) (E F : ℕ) :=
  final P E F (Nat.ceil pauliLambda) (fun _ => false)

def controller (n M : ℕ) (m : ℕ → ℕ) :=
  UniformMedian.amplified (repeatFromMemory n M m / 2) (wordDen n M m)
    (runFromMemoryWords uniformFiniteSynth1_of_finiteSK n M m)

def algorithm (P : Fin M → PauliString n) (E F : ℕ) :=
  controller n M (memory P E F)

theorem memory_ready (P : Fin M → PauliString n) (E F : ℕ) :
    Ready P E F (Nat.ceil pauliLambda) (memory P E F) :=
  (compiled_spec P E F (Nat.ceil pauliLambda) (fun _ => false)).1

lemma direct_pos (hd : 0 < outputDen n M m) (hf : m (schedAt n M + 19) = 1) :
    0 < m (schedAt n M + 21) := by
  simpa [outputDen,hf] using hd

theorem controller_eq (hr : Ready P E F (Nat.ceil pauliLambda) m) (hd : 0 < outputDen n M m) :
    controller n M m = fromPublic n M m := by
  unfold controller
  rw [UniformMedian.amplified_eq (show 0 < wordDen n M m from hd)]
  have h := runFromMemoryWords_eq uniformFiniteSynth1_of_finiteSK n M m
    (direct_pos hd) (route_codes hr)
  unfold decodeWords at h
  unfold UniformMedian.decode
  rw [h]
  rfl

theorem words_fit (hr : Ready P E F (Nat.ceil pauliLambda) m) (hd : 0 < outputDen n M m)
    (τ : (runFromMemoryWords uniformFiniteSynth1_of_finiteSK n M m).Transcript) (i : Fin M) :
    transcriptOut τ i ≤ 2*outputDen n M m :=
  runFromMemoryWords_bound _ n M m (direct_pos hd) (route_codes hr) τ i

/-- Accuracy, copy, gate, and reset bounds for the compiled execution. The
bounds on the public and intermediate classical stages are accounted separately. -/
theorem algorithm_spec :
    ∃ (K A : ℝ) (d : ℕ), 0 < K ∧ 0 < A ∧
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
        ∀ ρ, 1 - δ ≤ probEvent (Q.transcriptLaw (iidSupply ρ))
          (fun τ => ∀ i, |transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  obtain ⟨K,A,d,hK,hA,hs⟩ := thm_main_pauli_tree_selected
  refine ⟨1664*K,A,d,by positivity,hA,?_⟩
  intro n M hM P ε δ hε hε1 hδ hδ1 st Q b den rank
  have hr := memory_ready P (bitsFor ε) (bitsFor δ)
  obtain ⟨C,G,D,hcert,hc,hb,hd,hw,ha⟩ := fromPublic_real hs hK hA hM hε hε1 hδ hδ1 hr
  have h : Q = fromPublic n M st := controller_eq hr hd
  rw [h]
  exact ⟨C,G,D,hcert,hc,hb,hd,hw,ha⟩

end WUP.PauliTomography.UniformPublic
