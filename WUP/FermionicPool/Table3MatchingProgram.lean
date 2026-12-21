import WUP.FermionicPool.Table3MatchingDecoder
import WUP.FermionicPool.Table3AdaptiveController

/-! Matching postprocessing at schedule level. The shot sequence is unchanged.
The result uses one executed map, with no dependence on the unknown state. -/
noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations Table3Schedule
set_option maxHeartbeats 1400000

private lemma matchMap_lift {n b d : ℕ} {H : FermionicObjective n} {A B : Type} (cost : ℕ) (f : A → B) (h : b ≤ d) :
    ∀ (S : Table3Schedule H A b), schedMap f cost (schedLiftBatch h S) = schedLiftBatch h (schedMap f cost S)
  | .halt _ _ => rfl
  | .groupStep _ _ _ _ _ next => by
      simp only [schedMap, schedBind, schedLiftBatch]
      congr 1; funext y; exact matchMap_lift cost f h (next y)
  | .bellStep _ _ _ _ next => by
      simp only [schedMap, schedBind, schedLiftBatch]
      congr 1; funext y; exact matchMap_lift cost f h (next y)
  | .matchStep _ _ next => by
      simp only [schedMap, schedBind, schedLiftBatch]
      congr 1; funext y; exact matchMap_lift cost f h (next y)

theorem randomMatchingProgram_ub {n : ℕ} (hn : 2 ≤ n)
    (R : MatchPack.Route n)
    (hr : ∀ π T (b : Bool) y, (R π T b y).val =
      (decide (permCovers π T), decide ((if b then (1:ℝ) else -1) * matchingReadout π T y = 1)))
    (hs : ∀ π T b y, (R π T b y).steps ≤ 512*(2*n+1)^8)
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
  intro L
  obtain ⟨N, hN, _, hgood⟩ := randomMatchingSched_explicit_ub hn H hlam hε hL hδ0 hδ1
  let raw := Table3Schedule.schedSeqMatchSteps H hlam N
  let cost := matchingPost n (Fintype.card H.ι) N
  let g := fun a : MatchPack.MatchOutcomes H N => (MatchPack.decode R H a).val
  refine ⟨N, schedMap g cost raw, hN, ?_, ?_, ?_⟩
  · intro p hp
    have hraw := Executed.raw hp (schedSeqMatchSteps_bounded H hlam N)
    have hmap : (schedMap g cost raw).Executed p N n (0 + matchingPost n (Fintype.card H.ι) N) :=
      hraw.map (MatchPack.decode R H) (fun _ => rfl) (MatchPack.decode_steps R hs H) cost
    have hn3 : 2 * n ≤ (2 * n) ^ 3 := by
      calc 2 * n = (2 * n) * 1 := by ring
        _ ≤ (2 * n) * (2 * n) ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 (2 * n) (by omega))
        _ = (2 * n) ^ 3 := by ring
    exact hmap.mono le_rfl (by omega) (by omega)
  · intro p hp
    rw [← matchMap_lift]
    have hraw := Executed.raw hp (schedLiftBatch_bounded (by omega : 1 ≤ 2) (schedSeqMatchSteps_bounded H hlam N))
    have hmap : (schedMap g cost (schedLiftBatch (by omega : 1 ≤ 2) raw)).Executed p N n (0 + matchingPost n (Fintype.card H.ι) N) :=
      hraw.map (MatchPack.decode R H) (fun _ => rfl) (MatchPack.decode_steps R hs H) cost
    have hn3 : 2 * n ≤ (2 * n) ^ 3 := by
      calc 2 * n = (2 * n) * 1 := by ring
        _ ≤ (2 * n) * (2 * n) ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 (2 * n) (by omega))
        _ = (2 * n) ^ 3 := by ring
    exact hmap.mono le_rfl (by omega) (by omega)
  intro ρ
  specialize hgood ρ
  unfold randomMatchingSched at hgood
  dsimp only at hgood
  rw [probEvent_protocol_eq (Table3Schedule.schedMap_toIdeal _ _ _) _
      (fun est : Finset (Fin (2 * n)) → ℝ =>
        ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
          |est T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2),
    probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ =>
        ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
          |est T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2)] at hgood
  rw [probEvent_protocol_eq (Table3Schedule.schedMap_toIdeal _ _ _) _
      (fun s : Rows12Scores (2 * N) n => ∀ T : PreloadWord n,
        |scoreEstimate H true s T - gradVal H.mat ρ (majoranaWordHerm n T.val)| ≤ ε / 2),
    probEvent_protocolMap (E := fun s : Rows12Scores (2 * N) n => ∀ T : PreloadWord n,
        |scoreEstimate H true s T - gradVal H.mat ρ (majoranaWordHerm n T.val)| ≤ ε / 2)]
  refine hgood.trans (probEvent_mono _ fun t ht T => ?_)
  unfold g
  rw [MatchPack.decode_eq R hr]
  exact ht T.val T.property

end WUP.FermionicPool
