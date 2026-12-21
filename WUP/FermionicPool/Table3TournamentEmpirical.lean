import WUP.FermionicPool.Table3DecisionIndices
import WUP.FermionicPool.Table3Row1Routing

/-! Executed sign streams for the active indices of the dedicated tournament.
Only nonempty groups require capacity for the chosen shot count. -/
namespace WUP.FermionicPool.DecisionRound
open WUP.Foundations Table3Schedule Row1Run
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n N : ℕ} {H : FermionicObjective n} {isOcc : Fin n → Bool}

private lemma subsetLift (i : Fin (2*n)) (hi : 0 < H.commonWeight i)
    (S : Finset (Finset (Fin (2*n)))) (shots : ℕ) (hle : S.card*shots ≤ N) :
    Row1Run.Lift (means N) (measureSubSingletonsSched H i hi S shots)
      (S.card*shots) (S.card*shots*row1RouteUnit n (Fintype.card H.ι)) := by
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  unfold measureSubSingletonsSched
  dsimp only
  rw [Nat.mul_assoc]
  refine liftWire (liftSeq (f := EmpiricalScore.mean (N := 2*N)) ?_)
    (fun v T => if h : T ∈ S then v (e.symm ⟨T,h⟩) else emptyScore) ?_
  · intro j
    have hshots := (Nat.le_mul_of_pos_left shots (Nat.zero_lt_of_lt j.isLt)).trans hle
    refine grouped i hi (fun _ : Fin 1 => (e j).1) (fun _ _ => rfl) (by omega)
      hshots _ _ (fun v => v 0) ?_
    intro o
    simp [shiftScore_mean, e]
  · intro v
    funext T
    simp only [means,e]
    split_ifs <;> simp

private lemma partitionLift (i : Fin (2*n)) (hi : 0 < H.commonWeight i)
    {S : Finset (Finset (Fin (2*n)))} (hS : S ⊆ triplesAt n i) (P : TriplePartition n S)
    (shots : ℕ) (hs : 0 < shots) (hle : P.numGroups*shots ≤ N) :
    Row1Run.Lift (means N) (measurePartitionSched H i hi hS P shots hs)
      (P.numGroups*shots) (P.numGroups*shots*row1RouteUnit n (Fintype.card H.ι)) := by
  by_cases hp : 0 < P.numGroups
  · exact partLift i hi hS P shots hs ((Nat.le_mul_of_pos_left shots hp).trans hle)
  unfold measurePartitionSched
  rw [Nat.mul_assoc P.numGroups shots]
  refine liftWire (liftSeq (f := means N) ?_) (fun v e =>
    if h : ∃ g, e ∈ P.group g then v (Classical.choose h) e else emptyScore) ?_
  · intro j
    exact False.elim (hp (Nat.zero_lt_of_lt j.isLt))
  · intro v
    funext e
    simp only [means]
    split_ifs <;> simp


theorem tournIndexLift (hn1 : 1 ≤ n) (H : FermionicObjective n) (I : Finset (Fin (2*n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p_comp : ℝ) (i : Fin (2*n)) {N : ℕ}
    (hle : tournIndexCopies hn1 H I C ε a p_comp i ≤ N) :
    let Ni := tournIndexCopies hn1 H I C ε a p_comp i
    Row1Run.Lift (means N) (tournIndexSched hn1 H I C ε a p_comp i)
      Ni (Ni * row1RouteUnit n (Fintype.card H.ι)) := by
  dsimp only
  unfold tournIndexCopies at hle ⊢
  unfold tournIndexSched
  split_ifs with hact
  · rw [dite_eq_left hact] at hle
    dsimp only at hle ⊢
    let Sing := (C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 2 ∧ i ∈ T)
    let Trip := ((C.biUnion ExcitationCandidate.wordSet).filter
      (fun T => T.card = 4 ∧ i ∈ T)).image (·.erase i)
    rw [Nat.add_mul]
    refine liftBind (subsetLift i hact.2.1 _ _ ((Nat.le_add_right _ _).trans hle)) ?_
    intro est
    refine liftWire (partitionLift i hact.2.1 _ _ _ _ ((Nat.le_add_left _ _).trans hle))
      (fun est' T => if T ∈ Sing then est T
        else if T.erase i ∈ Trip ∧ T = insert i (T.erase i) then est' (T.erase i)
        else emptyScore) ?_
    intro est'
    funext T
    simp only [means,Sing,Trip]
    split_ifs <;> simp
  · refine ⟨.halt (fun _ => emptyScore) 0,?_,fun p _ => Executed.halt _ _⟩
    change Table3Schedule.halt (means N (fun _ => emptyScore)) 0 = _
    unfold means
    simp

end
end WUP.FermionicPool.DecisionRound
