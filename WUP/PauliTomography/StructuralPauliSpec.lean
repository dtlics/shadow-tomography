import WUP.Foundations.StructuralResetCost
import WUP.PauliTomography.StructuralOutputRows
namespace WUP.PauliTomography
open WUP.Foundations
noncomputable section

def readPauliEstimate {N W : ℕ} (M base D : ℕ) (st : SRamState 8 N W) (i : Fin M) : ℝ :=
  (((min (st.readMemNat (base+i.val)).val (2*D) : ℕ) : ℝ) - (D : ℝ)) / (D : ℝ)

/-- Costs are structural maxima along execution paths of the same program.
This specification does not bound the size of its whole branching description. -/
def PauliResetGuarantee (live : ℕ → ℕ → ℕ) : Prop :=
  ∃ (C : ℝ) (d : ℕ) (A : ℝ), 0 < C ∧ 0 < A ∧
    ∀ (n M : ℕ) (_ : 2 ≤ M) (P : Fin M → PauliString n)
      (ε δ : ℝ) (_ : 0 < ε) (_ : ε < 1) (_ : 0 < δ) (_ : δ < 1 / 2),
      let rankHalf := (pauliCommMatrix P).rank / 2
      ∃ (N W base D : ℕ) (p : RealizedResetProtocol n 2 8 N W),
        0 < D ∧ 2*D < 2^W ∧ base+M ≤ N ∧ N ≤ 2^W ∧
        (p.worstCopies : ℝ) ≤ C * ε⁻¹ ^ 4 * paperLog (2 + (rankHalf : ℝ)) * paperLog ((M : ℝ) / δ) ∧
        p.worstPeakQubits ≤ live n M ∧
        ((p.worstGates + p.worstBitOps + W : ℕ) : ℝ) ≤
          A * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ d ∧
        ∀ ρ : MState (QubitVec n), 1 - δ ≤ probEvent
          ((p.toAdaptive (sramInitState 8 N W (fun _ => sramZero W))).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |readPauliEstimate M base D (AdaptiveBatchProtocol.transcriptOut τ) i -
              ρ.exp_val (pauliHerm (P i))| ≤ ε)

end
end WUP.PauliTomography
