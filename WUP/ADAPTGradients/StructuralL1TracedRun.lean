import WUP.ADAPTGradients.StructuralL1TracedFresh
import WUP.ADAPTGradients.StructuralL1TracedPair

namespace WUP.ADAPTGradients.L1
open WUP.Foundations WUP.GeneralTomography
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {n M a B w bits : ℕ} {inp : GradApproxOracleInput M B w}
    {fresh : Bool} {P : Fin M → PauliString n} {q : Proc n a B}

def TracedCharge (c : CacheTrace) (fresh : Bool) (L : Fin M → PauliString n)
    (ε δ base total : ℝ) : Prop :=
  GenerationCharge fresh L ε δ base total ∧
    if fresh then FreshTrace c L ε δ total else PairTrace L ε δ total

def TracedRun (c : CacheTrace) (inp : GradApproxOracleInput M B w)
    (fresh : Bool) (P : Fin M → PauliString n) (q : Proc n a B)
    (τ : q.Transcript) (h : Histories q.m_bits q.k_med) (total : ℝ) : Prop :=
  let base := ((q.actualWork τ + calibrationGeneration q h : ℕ) : ℝ)
  (q.batchOf τ.1 = 0 ∧ HEq (q.stage2CostedOf τ.1) (halted n B).p ∧
    base ≤ total) ∨
  ∃ (d : Med inp) (R : Raw inp fresh P d),
    ¬ stop inp d = true ∧ q.rOf τ.1 = sL1R inp d ∧ q.batchOf τ.1 = R.B ∧
    HEq (q.stage2CostedOf τ.1) (active d R).p ∧
    (∃ (ops : ℕ) (Q : CostedBatchProtocol (QubitVec (n+1)) (Fin M → ℝ) R.B),
      RawOrigin fresh P (stageY inp d) inp.delta R.D ops Q ∧
      R.p = CostedBatchProtocol.costedMap (fun v j => signedNum R.D (v j)) ops 0 Q) ∧
    TracedCharge c fresh (fun i => Fin.cons Pauli1.Y (P i))
      (1 / (8 * (stageY inp d : ℝ))) (inp.delta/4) base total


theorem GeneratedRun.trace (c : CacheTrace) {τ : q.Transcript} {h : Histories q.m_bits q.k_med}
    {total : ℝ} (g : GeneratedRun inp fresh P q τ h total) :
    TracedRun c inp fresh P q τ h total := by
  rcases g with hh | ⟨d,R,hs,hr,hb,he,ho,hc⟩
  · exact Or.inl hh
  refine Or.inr ⟨d,R,hs,hr,hb,he,ho,hc,?_⟩
  cases fresh
  · exact (GenerationCharge.pair hc (Nat.cast_nonneg _)).2
  · exact GenerationCharge.fresh_trace c hc (Nat.cast_nonneg _) (by positivity)

def FeedbackPaid (q : Proc n a B) (prev : ℝ) : Prop :=
  FeedbackCertified q.p_qft ∧ ∀ (τ : q.Transcript) (h : Histories q.m_bits q.k_med),
    ((q.actualWork τ + calibrationGeneration q h +
        feedbackBits q.runStage1 q.p_qft h : ℕ) : ℝ) ≤
      feedbackRate ((1 + (skSramOverhead : ℝ)) * prev)

theorem UniformExecution.feedback (hu : UniformExecution q inp fresh P bits)
    {prev : ℝ} (hw : ∀ τ : q.Transcript, (q.actualWork τ : ℝ) ≤ prev) :
    FeedbackPaid q prev := by
  refine ⟨feedbackCertified q.hp_qft,?_⟩
  intro τ h
  refine feedback_upgrade q.runStage1 q.hp_qft h (work := q.actualWork τ) ?_
  have hc := (calibrationGeneration_le inp q τ h).trans (Nat.mul_le_mul_left _ (hu.2.2.2 τ h))
  rw [Nat.cast_add, add_mul, one_mul]
  refine add_le_add (hw τ) ((Nat.cast_le.mpr hc).trans ?_)
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (hw τ) (Nat.cast_nonneg _)

end
end WUP.ADAPTGradients.L1
