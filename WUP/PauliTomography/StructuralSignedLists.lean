import WUP.PauliTomography.StructuralMain1AndE4

/-!
A single execution handles all choices of external signs, with the same
rational estimates read in the appropriate sign convention. Both copy
bounds hold on every path of that execution. As in PauliResetGuarantee,
controller generation is outside the charged work.
-/

namespace WUP.PauliTomography

open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement WUP.FeedbackInfo WUP.GeneralTomography
open scoped HermitianMat Classical

theorem PauliResetGuarantee.signedLists {live : ℕ → ℕ → ℕ}
    (h : PauliResetGuarantee live) :
  ∃ (C : ℝ) (e : ℕ) (A : ℝ), 0 < C ∧ 0 < A ∧
    ∀ (n M : ℕ) (_ : 2 ≤ M) (P : Fin M → PauliString n)
      (ε δ : ℝ) (_ : 0 < ε) (_ : ε < 1) (_ : 0 < δ) (_ : δ < 1 / 2),
      ∃ (d N W base D : ℕ) (p : RealizedResetProtocol n 2 8 N W),
        let q := p.toCosted (sramInitState 8 N W (fun _ => sramZero W))
        (pauliCommMatrix P).rank = 2*d ∧ 2*d ≤ min (2*n) M ∧
        0 < D ∧ 2*D < 2^W ∧ base+M ≤ N ∧ N ≤ 2^W ∧
        (∀ τ : q.Transcript,
          (q.transcriptCopies τ : ℝ) ≤ C * ε⁻¹ ^ 4 * paperLog (2 + (d : ℝ)) * paperLog ((M : ℝ) / δ) ∧
          (q.transcriptCopies τ : ℝ) ≤ 2*C * ε⁻¹ ^ 4 * paperLog M * paperLog ((M : ℝ) / δ) ∧
          q.transcriptOracleCalls τ = 0 ∧
          q.transcriptPeakQubits τ ≤ live n M ∧
          ((q.transcriptWork τ + W : ℕ) : ℝ) ≤
            A * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ e) ∧
        ∀ ρ : MState (QubitVec n), 1 - δ ≤ probEvent
          (q.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ σ : Fin M → ℝ, (∀ i, |σ i| = 1) → ∀ i : Fin M,
              |σ i * readPauliEstimate M base D (AdaptiveBatchProtocol.transcriptOut τ) i -
                ρ.exp_val (σ i • pauliHerm (P i))| ≤ ε) := by
  obtain ⟨C,e,A,hC,hA,hs⟩ := h.transcripts
  refine ⟨C,e,A,hC,hA,?_⟩
  intro n M hM P ε δ he he' hd hd'
  obtain ⟨d,hr,hlim⟩ := pauliCommMatrix_rank_spec P
  obtain ⟨N,W,b,D,p,hD,hDW,hmem,hN,hcost,hacc⟩ := hs n M hM P ε δ he he' hd hd'
  refine ⟨d,N,W,b,D,p,hr,hlim,hD,hDW,hmem,hN,?_,?_⟩
  · intro τ
    obtain ⟨hc,hz,hq,hw⟩ := hcost τ
    have hr' : (pauliCommMatrix P).rank / 2 = d := by omega
    rw [hr'] at hc
    refine ⟨hc,hc.trans ?_,hz,hq,hw⟩
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    have hb : (2 : ℝ) + d ≤ (M : ℝ) * M := by
      have hm' : (2 : ℝ) ≤ M := by exact_mod_cast hM
      have hdm : (d : ℝ) ≤ M := by exact_mod_cast (show d ≤ M by omega)
      nlinarith
    have hl := (paperLog_mono (by positivity) hb).trans (paperLog_mul_le hm hm)
    apply mul_le_mul_of_nonneg_right _ (paperLog_pos _).le
    convert mul_le_mul_of_nonneg_left hl (show 0 ≤ C * ε⁻¹ ^ 4 by positivity) using 1 <;> ring
  · intro ρ
    refine (hacc ρ).trans (probEvent_mono _ fun τ hτ σ hσ i => ?_)
    rw [MState.exp_val_smul, ← mul_sub, abs_mul, hσ i, one_mul]
    exact hτ i

end WUP.PauliTomography

