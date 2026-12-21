import WUP.FermionicPool.Table3AdaptiveJoint
import WUP.FermionicPool.Table3AdaptiveTrace
import WUP.FermionicPool.Table3MatchingExecuted
import WUP.FermionicPool.Table3Row1Executed
import WUP.FermionicPool.Table3Row2Executed

/-! Full-list controllers with signed gradients and maximizing candidate.
    Input tables include finite objective numerators and the candidate layout.
    The adaptive controller path charges the actual sign processing, matching,
    RAM decisions and gradient decoding. -/
noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations CostedBatchProtocol
open scoped Classical

variable {n B : ℕ} {isOcc : Fin n → Bool}

theorem AdaptiveJointRows12.output {H : FermionicObjective n} {ε δ copies : ℝ}
    {post : ℕ → ℕ} (h : AdaptiveJointRows12 B isOcc H ε δ copies post) :
    ∃ P : Table3Controller n B (Rows12Answer isOcc),
      Rows12Spec P.erase copies
        (adaptiveWork n (Fintype.card H.ι) (H.lambdaH/ε) δ copies post +
          jointDecisionWork n (H.lambdaH / ε) copies) δ (Rows12Good H ε) ∧
      ∀ τ : P.erase.Transcript, P.Run (transcriptOut τ) (transcriptCopies τ)
        (transcriptGates τ) (transcriptBitOps τ) (transcriptOracleCalls τ) (transcriptPeakQubits τ) := by
  obtain ⟨_,mode,_,P,_,_,_,e,hC,layout,p,_,hp,hout⟩ := h
  exact ⟨P.finishJoint H ε mode e hC layout p hp, hout, Table3Controller.run_exact _⟩

private theorem matchingAdaptive_exists (hn : 2 ≤ n) (H : FermionicObjective n)
    (hlam : 0 < H.lambdaH) {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε)
    (hd : 0 < δ) (hd' : δ < 1) :
    MatchingAdaptive H (ε/8) (δ/2) (matchingPost n (Fintype.card H.ι)) := by
  have ht : H.lambdaH / (ε/8) = 8 * (H.lambdaH / ε) := by ring
  exact randomMatchingExecuted_ub hn H hlam (by positivity) (by rw [ht]; linarith)
    (by positivity) (by linarith)

theorem table3_row1_adaptive
    {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hd : 0 < δ) (hd' : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    AdaptiveJointRows12 1 isOcc H ε δ ((32768 * 10 ^ 9) * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ))
      (fun N => 2*n*row1FixedPost n (Fintype.card H.ι) N + matchingPost n (Fintype.card H.ι) N) := by
  refine row1_adaptive_of_fixed hn hne H hlam hε hL hd hd'
    (row1FixedPost n (Fintype.card H.ι)) (matchingPost n (Fintype.card H.ι))
    (fun _ _ h => row1FixedPost_mono le_rfl le_rfl h) ?_ ?_
    (matchingAdaptive_exists hn H hlam hε hL hd hd')
  · intro a b hab
    unfold matchingPost
    gcongr
  · intro i hi η ξ hη0 hη1 hξ0 hξ1
    exact row1FixedIndexExecuted_exists hn H i hi hη0 hη1 hξ0 hξ1

theorem table3_row2_adaptive
    {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hd : 0 < δ) (hd' : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    AdaptiveJointRows12 2 isOcc H ε δ ((32768 * (3 * 10 ^ 8)) * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ))
      (fun N => 2*n*row2FixedPost n (Fintype.card H.ι) N + matchingPost n (Fintype.card H.ι) N) := by
  refine row2_adaptive_of_fixed hn hne H hlam hε hL hd hd'
    (row2FixedPost n (Fintype.card H.ι)) (matchingPost n (Fintype.card H.ι))
    (fun _ _ h => row2FixedPost_mono le_rfl le_rfl h) ?_ ?_
    (matchingAdaptive_exists hn H hlam hε hL hd hd')
  · intro a b hab
    unfold matchingPost
    gcongr
  · intro i hi η ξ hη0 hη1 hξ0 hξ1
    exact row2FixedIndexExecuted_exists hn H i hi hη0 hη1 hξ0 hξ1

end WUP.FermionicPool
