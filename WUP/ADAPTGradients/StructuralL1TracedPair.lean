import WUP.ADAPTGradients.StructuralL1Generation
import WUP.PauliTomography.UniformPulseTracedCalls

/-! The paired L.1 branch pays the one-qubit synthesis trace on every
transcript of the public amplified Pauli algorithm. -/
noncomputable section
namespace WUP.ADAPTGradients.L1
open WUP.Foundations WUP.PauliTomography UniformPublic

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def pairRate (x : ℝ) :=
  x * (1 + (PulseTrace.factor : ℝ) * (x+1)^PulseTrace.degree)

theorem pairRate_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    pairRate x ≤ pairRate y := by
  have hy := hx.trans h
  unfold pairRate
  gcongr

variable {n M : ℕ}

def PairTrace (L : Fin M → PauliString n) (ε δ total : ℝ) : Prop :=
  ∀ t : (algorithm L (bitsFor ε) (bitsFor δ)).Transcript,
    (PulseTrace.charge (transcriptCost L (bitsFor ε) (bitsFor δ) t) : ℝ) ≤ pairRate total

theorem GenerationCharge.pair {L : Fin M → PauliString n} {ε δ base total : ℝ}
    (h : GenerationCharge false L ε δ base total) (hb : 0 ≤ base) :
    base ≤ total ∧ PairTrace L ε δ total := by
  simp only [GenerationCharge, Bool.false_eq_true, if_false] at h
  obtain ⟨C,G,D,_,_,_,_,_,ht⟩ := h
  constructor
  · obtain ⟨t⟩ := protocol_transcript_nonempty (algorithm L (bitsFor ε) (bitsFor δ))
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (ht t)
  · intro t
    let w := transcriptCost L (bitsFor ε) (bitsFor δ) t
    have hw : (w : ℝ) ≤ total :=
      (Nat.cast_le.mpr (Nat.le_add_left w (G+D+wordDen n M
        (memory L (bitsFor ε) (bitsFor δ))))).trans ((le_add_of_nonneg_left hb).trans (ht t))
    change (PulseTrace.charge w : ℝ) ≤ pairRate total
    simpa only [PulseTrace.charge, PulseTrace.rate, pairRate, Nat.cast_mul,
      Nat.cast_add, Nat.cast_pow, Nat.cast_one] using pairRate_mono (Nat.cast_nonneg w) hw

/-- A collection of pulse calls may vary in width, precision and term count.
The remaining transcript overhead is retained in full. -/
theorem PairTrace.pulses {L : Fin M → PauliString n} {ε δ total : ℝ}
    (h : PairTrace L ε δ total)
    (t : (algorithm L (bitsFor ε) (bitsFor δ)).Transcript)
    {ι : Type*} (calls : Finset ι) {s q : ι → ℕ}
    (U : ∀ i, Fin (s i) → PulseTerm (q i)) (R p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    (hw : (∑ i ∈ calls, PulseTerm.pulseWork (U i) (R i) (p i)) ≤
      transcriptCost L (bitsFor ε) (bitsFor δ) t) :
    ((transcriptCost L (bitsFor ε) (bitsFor δ) t +
      ∑ i ∈ calls, PulseTrace.surcharge (U i) (R i) (p i) : ℕ) : ℝ) ≤ pairRate total := by
  refine le_trans (Nat.cast_le.mpr ?_) (h t)
  exact PulseTrace.reserve hw (PulseTrace.combine calls
    (fun i => PulseTrace.pulse_le (U i) (R i) (hp i)))

end WUP.ADAPTGradients.L1

