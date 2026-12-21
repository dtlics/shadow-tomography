import WUP.ADAPTGradients.StructuralSweepFiniteInputs
import WUP.ADAPTGradients.StructuralSweepFiniteRun

noncomputable section
namespace WUP.ADAPTGradients
open BigOperators Matrix WUP.Foundations WUP.GeneralTomography WUP.BlockEncoding
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator
open WUP.Foundations.CostedBatchProtocol SweepFinite
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

/-- Shared suffix gradients with finite inputs. Each Hamiltonian draw uses one
fair flag bit and exactly `bits` independent bits for the rational CDF table.
There is no rejection tail. The change of the measured means is charged before
amplification, and the output uses the rational estimator on actual sign histories.
The tied row can itself be a product of scalar programs by `Scalar.mul_spec`. -/
theorem structuralSweepFinite :
    ∃ (C : ℝ) (d : ℕ), 1 ≤ C ∧
    ∀ {R m n a T K : ℕ} (_hm : 2 ≤ m)
      (L : Fin R → List (LocalGate (n+a)))
      (G : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
      (_hu : ∀ r : Fin R, G r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
      (_hi : ∀ r, LayerMatrixImplements ((L r).map evalLocalGate).prod (G r))
      (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
      (h0 : ℝ) (c : Fin T → ℝ) (P : Fin T → PauliString n) (_hc : 0 < ∑ i, |c i|)
      (r : Fin K → Fin m → ℝ) {β : ℝ} (_hb : 0 < β) (_hr : ∀ b, ∑ i, |r b i| ≤ β)
      {ε δ : ℝ} (_hε : 0 < ε) (_hd : 0 < δ) (_hd1 : δ < 1/2),
    let lam := ∑ i, |c i|
    let η := min 1 (1 / (2 * β * (lam / ε)))
    let Ξ := phaseSweepSize L Q
    let W := fun j : Fin R => ((List.ofFn G).take j.val).prod
    let H : HermitianMat (QubitVec n) ℂ := h0 • 1 + ∑ i, c i • pauliHerm (P i)
    let k := repeats m δ
    let b := 2*k+1
    let bits := Trial.termPrecision T (η/2)
    sweepTotalQubits m n a ≤ n + Ξ ∧
    (b : ℝ) ≤ 11 + 8 * Real.logb 2 (1 / δ) / paperLog (m : ℝ) ∧
    ∃ (S B : ℕ) (run : CostedBatchProtocol (QubitVec (n+1))
        (Fin (peelingLevels η) → PeelingSigns m) B) (hT : 0 < T),
      (S:ℝ) ≤ Ξ*C*(paperLog (max 2 ((m:ℝ) * (n+2) * Ξ / η)))^d ∧
      (B:ℝ) ≤ retainedBatchCoeff * paperLog m ^ 4 / η ^ 2 ∧
      StructuralRetainedRun (ε := η) run ∧
      let cap := sweepRunWork unconditionalFiniteSynthSpec (n+1) m S η
      (∀ t : run.Transcript, (transcriptWork t : ℝ) ≤ cap) ∧
      ∀ (obj : Fin T → Scalar) (scale : Scalar) (rows : Fin K → Fin m → Scalar),
      (∀ i, (obj i).Represents (c i / lam)) → scale.Represents lam →
      (∀ j i, (rows j i).Represents (r j i)) →
      let q := fun i => (obj i).read bits
      let w := fun j i => ((rows j i).mul scale).read (Trial.termPrecision m (ε/2))
      let F := protocol hT P q w k bits run
      (∀ coin, (ctrlCumSampleBin T bits hT (table q bits) coin).steps + (bits + 1) ≤ drawOps T bits) ∧
      (∀ bl, let u := WUP.FermionicPool.revShiftFlagWord (signData q) P bl
             u.length ≤ 8*n+5 ∧
             ∃ φ : ℝ, ∀ (v : QubitVec (n+1)) (y : QubitVec n),
               Complex.exp (Complex.I * (φ : ℂ)) * evalCliffordTWord u v (Fin.cons 0 y) =
                 revShiftFlagIso (fun i => (q i : ℝ)) P bl v y) ∧
      (∀ τ : F.Transcript, (transcriptCopies τ : ℝ) ≤
        (b : ℝ) * (retainedCopyCoeff * paperLog m ^ 5 / η ^ 2) ∧
        ∀ sTrial : ℕ, (transcriptGates τ : ℝ) + (transcriptCopies τ : ℝ) * sTrial ≤
          (b : ℝ) * cap + (transcriptCopies τ : ℝ) * ((8*n+5+sTrial : ℕ) : ℝ)) ∧
      ∀ ρ : MState (QubitVec n), 1 - δ/2 ≤
        probEvent (F.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          ∀ j, |(transcriptOut τ j : ℝ) -
            ∑ i, r j i * gradDir H ρ (unitaryConjHerm (W (gap i)) (pauliHerm (Q i)))| ≤ ε) := by
  obtain ⟨C,d,hC,hrun⟩ := structuralSweepPhaseRun
  refine ⟨C,d,hC,?_⟩
  intro R m n a T K hm L G hu hi gap Q h0 c P hc r β hb hr ε δ hε hd hd1 lam η Ξ W H k b bits
  have he : 0 < η := lt_min zero_lt_one (by unfold lam; positivity)
  have he1 : η ≤ 1 := min_le_left _ _
  have hT : 0 < T := by
    by_contra! hz
    have : T = 0 := by omega
    subst T
    simp at hc
  obtain ⟨S,hs,ho,h⟩ := hrun hm L G hu hi gap Q η he he1
  obtain ⟨B, _, _, run, hB, hN, _, _, _, _, _, _, hf, hphys, hcap⟩ := h
  refine ⟨phaseSweepSpace L Q, repeats_bound m hd hd1, S, B, run, hT, hs, hB, hphys, ?_⟩
  intro cap
  refine ⟨fun t => (hcap t).1, ?_⟩
  intro obj scale rows hobj hscale hrows q w F
  refine ⟨?_, word q P, ?_, ?_⟩
  · intro coin
    unfold drawOps
    rw [add_comm]
    exact Nat.add_le_add_left (ctrlCumSampleBin_steps_le _ _ _ _ _) _
  · intro τ
    obtain ⟨hcop,hgat⟩ := protocol_resources hT P q w k bits run hN (fun t => (hcap t).2) τ
    refine ⟨hcop, fun sTrial => ?_⟩
    rw [Nat.cast_add (8*n+5) sTrial, mul_add, ← add_assoc]
    exact add_le_add_left hgat _
  · exact protocol_success hm hT P h0 c hc _ ho r hb hr hε hd hd1 he he1 (min_le_right _ _) run hf
      q w (Scalar.row_spec hT hobj he)
      (fun j => Scalar.row_spec (by omega : 0 < m)
        (fun i => Scalar.mul_spec (hrows j i) hscale) hε)

end WUP.ADAPTGradients
end