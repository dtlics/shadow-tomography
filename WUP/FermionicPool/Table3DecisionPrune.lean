import WUP.FermionicPool.Table3DecisionController
import WUP.FermionicPool.Table3DecisionGrid
import WUP.FermionicPool.Table3ExecutedController
import WUP.FermionicPool.Table3Structural

/-! # Implementing a pruning step on a measured transcript

The comparison controller sees signed counts. The projection of the existing
partition estimator onto these records is exact on its entire ideal support.
The event transfer therefore spends only the sampling slack.
-/
namespace WUP.FermionicPool
open WUP.Foundations CostedBatchProtocol
open scoped Classical
noncomputable section

variable {n B R M W : ℕ} {A Out : Type}

theorem Table3Schedule.ShotTreeSound.finishDecision
    {D p N J Post b : ℕ} {P : CostedBatchProtocol (QubitVec n) A B}
    {I : AdaptiveBatchProtocol (QubitVec n) A B}
    (h : Table3Schedule.ShotTreeSound D p N J Post P I)
    (q : SRamProg R M W) (hq : sramMaxCoins q = 0) (hb : sramWorstBitOps q ≤ b)
    (init : A → SRamState R M W) (decode : SRamState R M W → Out) (f : A → Out)
    (he : ∀ t : I.Transcript, let a := AdaptiveBatchProtocol.transcriptOut t
      decode (sramFinalState q (fun _ => false) (init a)) = f a) :
    Table3Schedule.ShotTreeSound D p N J (Post+b)
      (WUP.FermionicPool.finishDecision P q init decode) (protocolMap f I) := by
  obtain ⟨ht, hc, hpk, ho, hw, htv⟩ := h
  have hh := finishDecision_resources P q hq init decode
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [finishDecision_exact P q hq]; exact terminal_pure ht _ _
  · intro τ; obtain ⟨t,_,heq,_⟩ := hh τ; rw [heq]; exact hc t
  · intro τ; obtain ⟨t,_,_,_,_,heq,_⟩ := hh τ; rw [heq]; exact hpk t
  · intro τ; obtain ⟨t,_,_,_,heq,_⟩ := hh τ; rw [heq]; exact ho t
  · intro τ
    obtain ⟨t,_,_,_,_,_,_,heq⟩ := hh τ
    rw [heq, ← Nat.add_assoc]
    exact Nat.add_le_add (hw t) ((sramBitOps_le_worst q _ _).trans hb)
  · intro ρ E inst
    rw [finishDecision_event P q hq, probEvent_protocolMap]
    let F := fun a => E (decode (sramFinalState q (fun _ => false) (init a)))
    have hEq :
        probEvent (I.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => F (AdaptiveBatchProtocol.transcriptOut t)) =
        probEvent (I.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => E (f (AdaptiveBatchProtocol.transcriptOut t))) := by
      apply le_antisymm
      · exact probEvent_mono _ (fun t h => by unfold F at h; rw [he t] at h; exact h)
      · exact probEvent_mono _ (fun t h => by unfold F; rw [he t]; exact h)
    rw [← hEq]
    exact htv ρ F


def pruneDecisionWidth (K shots : ℕ) := decisionWidth K (Nat.clog 2 shots)

def pruneDecisionState (S : Finset (Finset (Fin (2*n)))) (shots : ℕ)
    (est : Finset (Fin (2*n)) → ℝ) :=
  decisionState (pruneDecisionWidth S.toList.length shots) S
    (fun e => ⌊(shots : ℝ) * est e⌋)

/-- The successful pair-cap test branch of the paper's pruning step.
Its terminal decision is a fixed RAM program charged on the actual transcript. -/
theorem realizedPruneStep_active (H : FermionicObjective n) (i : Fin (2*n))
    (hi : 0 < H.commonWeight i) (S : Finset (Finset (Fin (2*n)))) (Δ shots : ℕ)
    (hs : 0 < shots) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 2)
    (h : S ⊆ triplesAt n i ∧ pairCapOk S Δ) (p : ℕ) (hp : 1 ≤ p) :
    let P := (pairCapPartition S (fun _e he => (triplesAt_mem_iff.mp (h.1 he)).1) Δ h.2).1
    let K := S.toList.length
    let W := pruneDecisionWidth K shots
    let Q := (measurePartitionSched H i hi h.1 P shots hs).toPureCliffordRealized p
    ∃ q : SRamProg 11 (3*K) W, sramMaxCoins q = 0 ∧ sramWorstBitOps q ≤ decisionWork K W ∧
      Table3Schedule.ShotTreeSound (Fintype.card H.ι) p (P.numGroups * shots)
        ((2*n)^3+1) (P.numGroups * (8 * (2*n)^3 * (shots+1)) + 8 * (2*n)^3 + decisionWork K W)
        (finishDecision Q q (pruneDecisionState S shots) (fun t => (decisionActive S t, false)))
        (pruneStepProtocol H i hi S Δ shots hs η) := by
  intro P K W Q
  let cut := decisionCut (η / 2) (shots : ℝ)⁻¹
  have hr : 0 ≤ η / 2 := by positivity
  have hscale : 0 < (shots : ℝ)⁻¹ := by positivity
  have hcut : cut ≤ shots+1 := by
    apply (decisionCut_spec hr hscale _).mpr
    rw [← div_eq_inv_mul, lt_div_iff₀ (by positivity : 0 < (shots : ℝ))]
    push_cast
    nlinarith
  obtain ⟨hm, hw, hbig⟩ := decisionWidth_spec K (Nat.clog 2 shots)
  have hb : shots ≤ 2^(Nat.clog 2 shots) :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  have hfit : cut < 2^W := by unfold W pruneDecisionWidth; omega
  obtain ⟨q, hq, hcost, hspec⟩ := decisionController S hm hw hfit
  refine ⟨q, hq, hcost, ?_⟩
  have hh := Table3Schedule.toPureCliffordRealized_sound _ p hp
    (measurePartitionSched_bounded H i hi h.1 P shots hs)
  rw [measurePartitionSched_toIdeal] at hh
  rw [pruneStepProtocol, dite_eq_left h]
  refine hh.finishDecision q hq hcost (pruneDecisionState S shots)
    (fun t => (decisionActive S t, false))
    (fun est => (S.filter (fun e => η/2 < |est e|), false)) ?_
  intro t
  let est := AdaptiveBatchProtocol.transcriptOut t
  let z := fun e => ⌊(shots : ℝ) * est e⌋
  have he (e : Finset (Fin (2*n))) :=
    (measurePartitionProtocol_signedCount H i hi h.1 P shots hs t e).recover hs
  have hz (e) (_ : e ∈ S) : 32*(z e).natAbs < 2^W :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ ((he e).1.trans hb)) hbig
  have hout := hspec z hz (fun _ => false) _ (decisionState_spec W S z)
  exact Prod.ext (hout.exact hr hscale est (fun e _ => (he e).2)).1 rfl

end
end WUP.FermionicPool
