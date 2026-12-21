import WUP.FermionicPool.Table3TournamentGeneratedPlan
import WUP.FermionicPool.Table3TournamentEmpirical
import WUP.FermionicPool.Table3PartitionExecuted

/-! # Executing a deterministic plan before empirical sampling -/
namespace WUP.FermionicPool.Tournament
open WUP.Foundations Table3Schedule Row1Run LinkTable DecisionRound
open scoped Classical
noncomputable section

variable {n b c w : ℕ} {A B X : Type} {H : FermionicObjective n}

lemma Plan.prependLift {P : Table3Controller n 1 A} {x : A} (hp : Plan P b x)
    {f : B → X} (V : A → Table3Schedule H X 1) (hv : ∀ a, Lift f (V a) c w) :
    Lift f (V x) c (b+w) := by
  unfold Lift at hv
  choose U he hu using hv
  refine ⟨U x, he x, ?_⟩
  intro p hpos
  have hh := fun a => hu a p hpos
  unfold Executed at hh
  choose Q hQ using hh
  refine ⟨.bind P Q, ?_⟩
  have hraw : ShotTreeSound (Fintype.card H.ι) p 0 ((2*n)^3+1) b P.erase (.halt x) := by
    obtain ⟨d,hd,h⟩ := hp
    rw [h]
    exact shotTreeSound_halt x hd
  have h := hraw.bind (K := fun a => (Q a).erase)
    (J := fun a => (U a).toIdeal) hQ
  rw [zero_add, max_self, protocolBind] at h
  exact h

structure IndexData (n : ℕ) where
  sing : Finset (Edge n)
  trip : Finset (Edge n)
  groups : GroupData n

def IndexData.Valid (D : IndexData n) (i : Fin (2*n)) (shots copies : ℕ) :=
  D.trip ⊆ triplesAt n i ∧ D.groups.Valid D.trip D.groups.count ∧
    D.sing.card * shots + D.groups.count * shots = copies

def fromData (i : Fin (2*n)) (hi : 0 < H.commonWeight i) (shots copies : ℕ)
    (hs : 0 < shots) (D : IndexData n) :
    Table3Schedule H (Finset (Fin (2*n)) → ℝ) 1 :=
  if h : D.Valid i shots copies then
    schedBind (measureSubSingletonsSched H i hi D.sing shots) fun est =>
      schedMap (fun est' T => if T ∈ D.sing then est T
        else if T.erase i ∈ D.trip ∧ T = insert i (T.erase i) then est' (T.erase i)
        else 0) (8*(2*n)^3)
        (measurePartitionSched H i hi h.1 (D.groups.asPartition h.2.1) shots hs)
  else .halt (fun _ => 0) 0

variable {N : ℕ}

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



theorem fromData_lift (i : Fin (2*n)) (hi : 0 < H.commonWeight i)
    (shots copies : ℕ) (hs : 0 < shots) (hle : copies ≤ N) (D : IndexData n) :
    Row1Run.Lift (means N) (fromData i hi shots copies hs D)
      copies (copies * row1RouteUnit n (Fintype.card H.ι)) := by
  unfold fromData
  split_ifs with hd
  · have he := hd.2.2
    subst copies
    rw [Nat.add_mul]
    refine liftBind (subsetLift i hi _ _ ((Nat.le_add_right _ _).trans hle)) ?_
    intro est
    refine liftWire (partitionLift i hi _ _ _ _ ((Nat.le_add_left _ _).trans hle))
      (fun est' T => if T ∈ D.sing then est T
        else if T.erase i ∈ D.trip ∧ T = insert i (T.erase i) then est' (T.erase i)
        else emptyScore) ?_
    intro est'
    funext T
    simp only [means]
    split_ifs <;> simp
  · refine ⟨.halt (fun _ => emptyScore) 0,?_,fun p _ => Executed.halt _ _⟩
    change Table3Schedule.halt (means N (fun _ => emptyScore)) 0 = _
    unfold means
    simp

end
end WUP.FermionicPool.Tournament

