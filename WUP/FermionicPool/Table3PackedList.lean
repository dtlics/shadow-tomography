import WUP.FermionicPool.Table3AdaptiveRows
import WUP.FermionicPool.Table3TraceComplete

/-! The terminal signed list and winning position have finite representations
on every run, including runs outside the success event. Unpacking only uses
a public scale, the sign and magnitude registers, and the candidate layout. -/
namespace WUP.FermionicPool
open WUP.Foundations CostedBatchProtocol
noncomputable section
set_option maxHeartbeats 1600000

variable {n B : ℕ} {isOcc : Fin n → Bool}

def PackedListController (H : FermionicObjective n) (ε copies : ℝ)
    (Q : Table3Controller n B (Rows12Answer isOcc)) : Prop :=
  let C := Fintype.card (ExcitationCandidate n isOcc)
  let W := normWidth C (H.lambdaH/ε)
  ∃ (N : ℕ) (mode : Bool) (P : Table3Controller n B (Rows12Scores (2*N) n))
    (e : Fin C ≃ ExcitationCandidate n isOcc) (hC : 0 < C)
    (layout : Fin (42*C) → Option (PreloadWord n))
    (p : SRamProg 15 (42*C) W) (hp : sramMaxCoins p = 0),
    (N : ℝ) ≤ copies ∧ IsPackedWordList layout ∧
    Q = P.finishJoint H ε mode e hC layout p hp ∧
    ∀ x c g r o q, Q.Run x c g r o q →
      ∃ s r₀, P.Run s c g r₀ o q ∧
        let input := jointInput H ε mode W layout s
        let st := sramFinalState p (fun _ => false) input.val
        r = r₀ + input.steps + sramBitOps p (fun _ => false) input.val ∧
        x.2 = e ⟨(st.regs 0).val % C, Nat.mod_lt _ hC⟩ ∧
        ∀ i : Fin C, (signedArgmaxOut st i).natAbs < 2^W ∧
          x.1 (e i) = H.lambdaH * ((signedArgmaxOut st i : ℝ) /
            (4 * 2^normBits (H.lambdaH/ε)))

private theorem magnitudeFits {C W : ℕ} (st : SRamState 15 (42*C) W) (i : Fin C) :
    (signedArgmaxOut st i).natAbs < 2^W := by
  unfold signedArgmaxOut sramSignedVal
  split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> exact Fin.isLt _

theorem AdaptiveJointRows12.packed {H : FermionicObjective n} {ε δ copies : ℝ}
    {post : ℕ → ℕ} (h : AdaptiveJointRows12 B isOcc H ε δ copies post) :
    ∃ P : Table3Controller n B (Rows12Answer isOcc),
      PackedListController H ε copies P ∧
      Rows12Spec P.erase copies
        (adaptiveWork n (Fintype.card H.ι) (H.lambdaH/ε) δ copies post +
          jointDecisionWork n (H.lambdaH / ε) copies) δ (Rows12Good H ε) := by
  obtain ⟨N,mode,_,P,hN,_,_,e,hC,layout,p,hl,hp,hout⟩ := h
  refine ⟨P.finishJoint H ε mode e hC layout p hp, ?_,hout⟩
  refine ⟨N,mode,P,e,hC,layout,p,hp,hN,hl,rfl,?_⟩
  intro x c g r o q hr
  obtain ⟨τ,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hr.toTranscript
  clear hr
  revert τ
  rw [Table3Controller.erase_finishJoint]
  intro τ
  obtain ⟨t,hx,hc,hg,ho,hq,hb,_⟩ := jointRun_exact H ε mode e hC layout p hp P.erase τ
  refine ⟨transcriptOut t, transcriptBitOps t, ?_,hb,?_,?_⟩
  · rw [hc,hg,ho,hq]
    exact P.run_exact t
  · exact congrArg Prod.snd hx
  · intro i
    refine ⟨magnitudeFits _ i, ?_⟩
    rw [hx]
    simp only [jointOutput, Equiv.symm_apply_apply]

end
end WUP.FermionicPool
