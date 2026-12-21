import WUP.FermionicPool.Table3AdaptiveController
import WUP.FermionicPool.Table3GroupRouting
import WUP.FermionicPool.Table3ScoreFusion

noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations Table3Schedule
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def row1RouteUnit (n D : ℕ) := ((2*n)^3+1) * (2 * (2*n*(D*(3*D+2)+8)+8))

namespace Row1Run
variable {n N B c d w u : ℕ} {H : FermionicObjective n} {A C D E : Type}

def Lift (f : A → C) (S : Table3Schedule H C B) (copies work : ℕ) : Prop :=
  ∃ U : Table3Schedule H A B, schedMap f 0 U = S ∧
    ∀ p : ℕ, 1 ≤ p → U.Executed p copies ((2*n)^3+1) work

lemma Lift.mono {f : A → C} {S : Table3Schedule H C B} (h : Lift f S c w)
    (hc : c ≤ d) (hw : w ≤ u) : Lift f S d u := by
  obtain ⟨U,hU,e⟩ := h
  exact ⟨U,hU,fun p hp => (e p hp).mono hc le_rfl hw⟩

lemma liftWire {f : A → C} {g : D → E} {S : Table3Schedule H C B}
    {F : C → E} {p : ℕ} (hS : Lift f S c w)
    (G : A → D) (heq : ∀ a, g (G a) = F (f a)) :
    Lift g (schedMap F p S) c w := by
  obtain ⟨U,rfl,ex⟩ := hS
  refine ⟨schedMap G p U, ?_, fun q hq => (ex q hq).mapWire G p⟩
  rw [scoreMap_map]
  exact (congrArg (fun L => schedMap L p U) (funext heq)).trans
    (scoreBind_map f U (fun a => .halt (F a) p)).symm

lemma liftBind {f : A → C} {g : D → E} {S : Table3Schedule H C B}
    {K : C → Table3Schedule H E B} (hS : Lift f S c w)
    (hK : ∀ a, Lift g (K (f a)) d u) : Lift g (schedBind S K) (c+d) (w+u) := by
  obtain ⟨U,rfl,ex⟩ := hS
  choose V hv ev using hK
  refine ⟨schedBind U V, ?_, fun p hp => ?_⟩
  · rw [scoreMap_bind, scoreBind_map]; exact congrArg (schedBind U) (funext hv)
  · simpa only [max_self] using (ex p hp).bind (K := V) (fun a => ev a p hp)

lemma liftSeq {r : ℕ} {f : A → C} {S : Fin r → Table3Schedule H C B}
    (hS : ∀ j, Lift f (S j) c w) :
    Lift (fun (x : Fin r → A) j => f (x j)) (schedSeqFin S) (r*c) (r*w) := by
  choose V hv ev using hS
  refine ⟨schedSeqFin V, ?_, fun p hp => Executed.seqFin (fun j => ev j p hp)⟩
  rw [scoreMap_seqFin]; exact congrArg schedSeqFin (funext hv)

def means (N : ℕ) (x : Finset (Fin (2*n)) → EmpiricalScore (2*N)) :=
  fun T => (x T).mean

open GroupRouting

lemma grouped {k shots : ℕ} (i : Fin (2*n)) (hi : 0 < H.commonWeight i)
    (G : Fin k → Finset (Fin (2*n)))
    (hc : ∀ r s, majoranaWord n (G r) * majoranaWord n (G s) =
        majoranaWord n (G s) * majoranaWord n (G r))
    (hk : k ≤ (2*n)^3+1) (hle : shots ≤ N)
    {g : D → E} (F : (Fin shots → Fin (Fintype.card (H.ι × (Fin k → Bool)))) → E)
    (b : ℕ) (wire : (Fin k → EmpiricalScore (2*N)) → D)
    (he : ∀ o, g (wire (fun r => shiftScore H i G r o
      (by rw [Fintype.card_fin]; omega))) = F o) :
    Lift g (schedMap F b (schedSeqGroupSteps H i hi (fun _ => k) (fun _ => G) (fun _ => hc)))
      shots (shots * row1RouteUnit n (Fintype.card H.ι)) := by
  let raw := schedSeqGroupSteps H i hi (T := shots) (fun _ => k) (fun _ => G) (fun _ => hc)
  let G' := fun o : Fin shots → Fin (Fintype.card (H.ι × (Fin k → Bool))) =>
    wire (fun r => shiftScore H i G r o (by rw [Fintype.card_fin]; omega))
  refine ⟨schedMap G' b raw, ?_, ?_⟩
  · rw [scoreMap_map]
    exact congrArg (fun L => schedMap L b raw) (funext he)
  intro p hp
  have hraw : raw.Executed p shots ((2*n)^3+1) 0 :=
    Executed.raw hp (schedSeqGroupSteps_bounded H i hi _ _ _ (fun _ => hk))
  let f := fun o : Fin shots → Fin (Fintype.card (H.ι × (Fin k → Bool))) =>
    (BitComp.mapFin k fun r =>
      score i (supports H) (mask (G r)) r (outputs H (k:=k) o) (show 2*shots ≤ 2*N by omega)).map wire
  have hf : ∀ o, (f o).val = G' o := by
    intro o
    simp only [f,G',BitComp.map_val]
    apply congrArg wire
    funext r
    rw [BitComp.mapFin_val]
    exact score_eq H i G r o _
  have hb : ∀ o, (f o).steps ≤ shots * row1RouteUnit n (Fintype.card H.ι) := by
    intro o
    simp only [f,BitComp.map_steps]
    refine (BitComp.mapFin_steps_le _ _ _ (fun r => score_steps _ _ _ _ _ _)).trans ?_
    refine (Nat.mul_le_mul_right _ hk).trans ?_
    unfold row1RouteUnit
    exact le_of_eq (by ring)
  simpa only [Nat.zero_add] using hraw.map f hf hb b

lemma singleLift (i : Fin (2*n)) (hi : 0 < H.commonWeight i)
    (shots : ℕ) (hs : 0 < shots) (hle : shots ≤ N) :
    Lift (means N) (measureSingletonsSched H i hi shots hs)
      (2*n*shots) (2*n*shots*row1RouteUnit n (Fintype.card H.ι)) := by
  classical
  let S := singletonsAt n i
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  unfold measureSingletonsSched
  dsimp only
  have hl := Nat.mul_le_mul_right shots (card_singletonsAt_le n i)
  refine Lift.mono (c := S.card*shots) (w := S.card*(shots*row1RouteUnit n (Fintype.card H.ι)))
    ?_ hl (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hl)
  refine liftWire (liftSeq (f := EmpiricalScore.mean (N := 2*N)) ?_)
    (fun v T => if h : T ∈ S then v (e.symm ⟨T,h⟩) else emptyScore) ?_
  · intro j
    refine grouped i hi (fun _ : Fin 1 => (e j).1) (fun _ _ => rfl) (by omega)
      hle _ _ (fun v => v 0) ?_
    intro o
    simp [shiftScore_mean, e, S]
  · intro v
    funext T
    simp only [means, S, e]
    split_ifs <;> simp

lemma partLift (i : Fin (2*n)) (hi : 0 < H.commonWeight i)
    {S : Finset (Finset (Fin (2*n)))} (hS : S ⊆ triplesAt n i) (P : TriplePartition n S)
    (shots : ℕ) (hs : 0 < shots) (hle : shots ≤ N) :
    Lift (means N) (measurePartitionSched H i hi hS P shots hs)
      (P.numGroups*shots) (P.numGroups*shots*row1RouteUnit n (Fintype.card H.ι)) := by
  classical
  unfold measurePartitionSched
  rw [Nat.mul_assoc P.numGroups shots]
  refine liftWire (liftSeq (f := means N) ?_) (fun v e =>
    if h : ∃ g, e ∈ P.group g then v (Classical.choose h) e else emptyScore) ?_
  · intro j
    let G := P.group j
    let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
    let L : Fin G.card → Finset (Fin (2*n)) := fun r => insert i (eG r).1
    dsimp only
    have hk : G.card ≤ (2*n)^3+1 :=
      ((Finset.card_le_card ((P.group_sub j).trans hS)).trans (card_triplesAt_le n i)).trans (Nat.le_succ _)
    refine grouped i hi L (P.group_comm hS j) hk hle _ _
      (fun v e => if hm : e ∈ G then v (eG.symm ⟨e,hm⟩) else emptyScore) ?_
    intro o
    funext e
    simp only [means, L, eG, G]
    split_ifs <;> simp [shiftScore_mean]
  · intro v
    funext e
    simp only [means]
    split_ifs <;> simp

end Row1Run
end WUP.FermionicPool
