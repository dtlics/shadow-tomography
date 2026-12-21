import WUP.FermionicPool.Table3MatchingProgram
import WUP.FermionicPool.Table3MatchingDigits

namespace WUP.FermionicPool
open WUP.Foundations Table3Schedule

theorem randomMatchingExecuted_ub {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    ∃ (N : ℕ) (S : Table3Schedule H (Rows12Scores (2 * N) n) 1),
      (N : ℝ) ≤ 256 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) ∧
      (∀ p : ℕ, 1 ≤ p → S.Executed p N ((2 * n) ^ 3 + 1) (matchingPost n (Fintype.card H.ι) N)) ∧
      (∀ p : ℕ, 1 ≤ p → (schedLiftBatch (by omega : 1 ≤ 2) S).Executed p N ((2 * n) ^ 3 + 1) (matchingPost n (Fintype.card H.ι) N)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : PreloadWord n,
            |scoreEstimate H true (AdaptiveBatchProtocol.transcriptOut t) T -
              gradVal H.mat ρ (majoranaWordHerm n T.val)| ≤ ε / 2) ≥ 1 - δ := by
  exact randomMatchingProgram_ub hn
    MatchPack.shotRoute MatchPack.shotRoute_spec
    (fun _ _ _ _ => MatchPack.digitRoute_steps _ _ _ _) H hlam hε hL hδ0 hδ1

end WUP.FermionicPool
