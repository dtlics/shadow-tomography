import WUP.FermionicPool.Table3Row1Routing
import WUP.FermionicPool.Table3PartitionExecuted

noncomputable section
namespace WUP.FermionicPool.Row1Run
open WUP.Foundations Table3Schedule
open scoped Classical
set_option maxHeartbeats 2000000
variable {n N : ℕ} {H : FermionicObjective n}

lemma pairLift (i : Fin (2*n)) (hi : 0 < H.commonWeight i)
    {S : Finset (Finset (Fin (2*n)))} (hS : S ⊆ triplesAt n i)
    (h3 : ∀ e ∈ S, e.card = 3) (Δ : ℕ) (hcap : pairCapOk S Δ)
    (shots : ℕ) (hs : 0 < shots) (hle : shots ≤ N) :
    let P := (pairCapPartition S h3 Δ hcap).1
    Lift (means N) (measurePartitionSched H i hi hS P shots hs)
      (P.numGroups*shots) (partitionWork n Δ + P.numGroups*shots*row1RouteUnit n (Fintype.card H.ι)) := by
  intro P
  have hp : P.numGroups = 4*n*Δ := (pairCapPartition S h3 Δ hcap).2
  have h := fun Q : TriplePartition n S => partLift i hi hS Q shots hs hle
  unfold Lift at h
  choose V hV ex using h
  refine ⟨V P,hV P,fun p hprec => ?_⟩
  refine Executed.prependPairPartition i S h3 Δ hcap hS V (fun _ => emptyScore) ?_
  intro Q hq
  rw [← hp] at hq
  simpa only [hq] using ex Q p hprec
lemma markedLift (i : Fin (2*n)) (hi : 0 < H.commonWeight i)
    {S : Finset (Finset (Fin (2*n)))} (hS : S ⊆ triplesAt n i)
    (h3 : ∀ e ∈ S, e.card = 3) (M : Finset (Fin (2*n))) (hM : ∀ e ∈ S, (e ∩ M).Nonempty)
    (shots : ℕ) (hs : 0 < shots) (hle : shots ≤ N) :
    let P := (markedVertexPartition M S h3 hM).1
    Lift (means N) (measurePartitionSched H i hi hS P shots hs)
      (P.numGroups*shots) (partitionWork n (2*n) + P.numGroups*shots*row1RouteUnit n (Fintype.card H.ι)) := by
  intro P
  have hp : P.numGroups = 4*n*M.card := (markedVertexPartition M S h3 hM).2
  have h := fun Q : TriplePartition n S => partLift i hi hS Q shots hs hle
  unfold Lift at h
  choose V hV ex using h
  refine ⟨V P,hV P,fun p hprec => ?_⟩
  refine Executed.prependMarkedPartition i M S h3 hM hS V (fun _ => emptyScore) ?_
  intro Q hq
  rw [← hp] at hq
  simpa only [hq] using ex Q p hprec

end WUP.FermionicPool.Row1Run
