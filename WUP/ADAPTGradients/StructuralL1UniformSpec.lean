import WUP.ADAPTGradients.StructuralL1Transport
import WUP.GeneralTomography.StructuralAmplification

namespace WUP.ADAPTGradients.L1
open WUP.Foundations WUP.GeneralTomography
noncomputable section

def UniformPairBounds (source : ∀ {n M : ℕ}, (Fin M → PauliString n) → ℝ → ℝ → ℕ →
    CostedBatchProtocol (QubitVec n) (Fin M → ℝ) 2 → Prop) (C A : ℝ) (d : ℕ) : Prop :=
  ∀ {n M : ℕ} {ε δ : ℝ}, 1 ≤ n → 2 ≤ M → ∀ (L : Fin M → PauliString n),
    0 < ε → ε < 1 → 0 < δ → δ < 1 / 2 →
    ∃ (D : ℕ) (q : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) 2),
      source L ε δ D q ∧ 0 < D ∧ (∀ τ j, ∃ z : ℤ, z.natAbs ≤ D ∧ q.transcriptOut τ j = (z:ℝ) / D) ∧
      (∀ τ, q.transcriptOracleCalls τ = 0) ∧
      (∀ τ, q.transcriptPeakQubits τ ≤ 2*n) ∧
      (∀ τ, (q.transcriptCopies τ:ℝ) ≤ C * ε⁻¹ ^ 4 *
        paperLog (2 + (((pauliCommMatrix L).rank / 2 : ℕ) : ℝ)) * paperLog ((M:ℝ) / δ)) ∧
      (∀ τ, (q.transcriptWork τ:ℝ) ≤ A * ((n:ℝ) + (M:ℝ) + ε⁻¹ + paperLog (1/δ)) ^ d) ∧
      (Nat.clog 2 D:ℝ) ≤ A * ((n:ℝ) + (M:ℝ) + ε⁻¹ + paperLog (1/δ)) ^ d ∧
      ∀ ρ, 1 - δ ≤ probEvent (q.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∀ i, |q.transcriptOut τ i - ρ.exp_val (pauliHerm (L i))| ≤ ε)

def UniformFreshBounds (source : ∀ {n M : ℕ}, (Fin M → PauliString n) → (ε δ : ℝ) → (B : ℕ) →
    CostedBatchProtocol (QubitVec n) (Fin (peelingLevels (min ε (1/2))) → PeelingSigns M) B → Prop) (C A : ℝ) (d : ℕ) : Prop :=
  ∀ {n M : ℕ} {ε δ : ℝ}, 1 ≤ n → 2 ≤ M → ∀ (L : Fin M → PauliString n),
    0 < ε → ε ≤ 1/2 → 0 < δ → δ < 1 / 2 →
    let J := peelingLevels (min ε (1/2))
    let k := structuralAmpIndex M δ
    ∃ (B : ℕ) (p : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B),
      let q := costedMedianAmp k p (structuralMedianCost M J k)
      source L ε δ B p ∧
      (∀ τ, q.transcriptOracleCalls τ = 0) ∧
      (B:ℝ) ≤ C * paperLog (M:ℝ)^2 / ε^2 ∧
      (∀ τ, (q.transcriptCopies τ:ℝ) ≤ C * paperLog (M:ℝ)^5 * paperLog ((M:ℝ)/δ) / ε^2) ∧
      (∀ τ, (q.transcriptWork τ:ℝ) ≤ A * ((n:ℝ) + (M:ℝ) + ε⁻¹ + paperLog (1/δ)) ^ d) ∧
      ∀ ρ, 1 - δ ≤ probEvent (q.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∀ i, |q.transcriptOut τ i - ρ.exp_val (pauliHerm (L i))| ≤ ε)
end
end WUP.ADAPTGradients.L1
