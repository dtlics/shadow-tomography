import WUP.FermionicPool.Table3Row1Partitions
import WUP.FermionicPool.Table3EmpiricalPrune
import WUP.FermionicPool.Table3Recovery

noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations Table3Schedule
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def row1Unit (n D N : ℕ) :=
  row1RouteUnit n D + pairCapWork n + empiricalPruneWork n N + recoveryGuardWork n +
    (partitionWork n (2*n+N) + partitionWork n (2*n+N))

def row1FixedPost (n D N : ℕ) := N * row1Unit n D N

theorem row1FixedPost_mono {n D N n' D' N' : ℕ}
    (hn : n ≤ n') (hd : D ≤ D') (hN : N ≤ N') :
    row1FixedPost n D N ≤ row1FixedPost n' D' N' := by
  have hpr : empiricalPruneWork n N ≤ empiricalPruneWork n' N' := by
    refine (empiricalPruneWork_mono n hN).trans ?_
    unfold empiricalPruneWork
    gcongr
  unfold row1FixedPost row1Unit recoveryGuardWork pairCapWork row1RouteUnit partitionWork
  gcongr

namespace Row1Run
variable {n N p : ℕ} {H : FermionicObjective n}

lemma stepActive (i : Fin (2*n)) (hi : 0 < H.commonWeight i)
    {S : Finset (Finset (Fin (2*n)))} {Δ shots : ℕ}
    (hs : 0 < shots) {η : ℝ} (he : 0 < η) (he' : η < 1)
    (h : S ⊆ triplesAt n i ∧ pairCapOk S Δ) (hp : 1 ≤ p) :
    (pruneStepSched H i hi S Δ shots hs η).Executed p (4*n*Δ*shots) ((2*n)^3+1)
      (partitionWork n Δ + 4*n*Δ*shots*row1RouteUnit n (Fintype.card H.ι) + empiricalPruneWork n shots) := by
  let P := (pairCapPartition S (fun _e he => (triplesAt_mem_iff.mp (h.1 he)).1) Δ h.2).1
  have hn : P.numGroups = 4*n*Δ :=
    (pairCapPartition S (fun _e he => (triplesAt_mem_iff.mp (h.1 he)).1) Δ h.2).2
  obtain ⟨U,hU,e⟩ := pairLift i hi h.1 (fun _e he => (triplesAt_mem_iff.mp (h.1 he)).1) Δ h.2 shots hs le_rfl
  have ex := e p hp
  unfold P at hn
  rw [hn] at ex
  have hcard := (Finset.card_le_card h.1).trans (card_triplesAt_le n i)
  rw [pruneStepSched, dite_eq_left h]
  dsimp only
  rw [← hU, schedMap, scoreBind_map]
  exact ex.map (empiricalPrune S shots η)
    (fun x => empiricalPrune_val S shots η x hs he he')
    (fun x => empiricalPrune_steps S shots η x hcard) _

lemma step (i : Fin (2*n)) (hi : 0 < H.commonWeight i)
    (S : Finset (Finset (Fin (2*n)))) {Δ shots : ℕ} (hΔ : 0 < Δ)
    (hs : 0 < shots) (hd : Δ ≤ N) (hle : shots ≤ N) {η : ℝ} (he : 0 < η) (he' : η < 1) (hp : 1 ≤ p) :
    (pruneStepSched H i hi S Δ shots hs η).Executed p (4*n*Δ*shots) ((2*n)^3+1)
      (4*n*Δ*shots*row1Unit n (Fintype.card H.ι) N) := by
  by_cases hS : S ⊆ triplesAt n i
  · let U := pruneStepSched H i hi S Δ shots hs η
    have hz : ¬ pairCapOk S Δ → U = .halt (∅,true) 0 := by
      intro h
      simp [U,pruneStepSched,h]
    obtain ⟨R,W,q,init,read,hq,hb,hspec⟩ := pairCapController n i
    let next := fun b : Bool => if b then U else .halt (∅,true) 0
    have hctrl : U.Executed p (4*n*Δ*shots) ((2*n)^3+1) (pairCapWork n +
        (partitionWork n Δ + 4*n*Δ*shots*row1RouteUnit n (Fintype.card H.ι) + empiricalPruneWork n shots)) := by
      refine Executed.prependRAM U q hq (init S Δ) read next ?_ hb ?_
      · unfold next

        split
        · rfl
        · rename_i hn
          exact (hz (fun h => hn ((hspec S Δ hS (fun _ => false)).mpr h))).symm
      · intro b
        unfold next
        split
        · by_cases h : pairCapOk S Δ
          · exact stepActive i hi hs he he' ⟨hS,h⟩ hp
          · rw [hz h]; exact .halt _ _
        · exact .halt _ _
    refine hctrl.mono le_rfl le_rfl ?_
    have hn : 0 < n := by have := i.isLt; omega
    have hpos : 0 < 4*n*Δ*shots := by positivity
    have ha := Nat.le_mul_of_pos_left (pairCapWork n) hpos
    have hc := (empiricalPruneWork_mono n hle).trans
      (Nat.le_mul_of_pos_left (empiricalPruneWork n N) hpos)
    have hg : partitionWork n Δ ≤ partitionWork n (2*n+N) := by
      unfold partitionWork
      gcongr
      omega
    have ha' := hg.trans (Nat.le_mul_of_pos_left _ hpos)
    unfold row1Unit
    simp only [Nat.mul_add]
    omega
  · rw [pruneStepSched, dite_eq_right (fun h => hS h.1)]
    exact .halt _ _

lemma rounds (i : Fin (2*n)) (hi : 0 < H.commonWeight i)
    (Δ shots : ℕ → ℕ) (hs : ∀ s, 0 < shots s) (hΔ : ∀ s, 0 < Δ s)
    {η : ℝ} (he : 0 < η) (he' : η < 1) (hp : 1 ≤ p) (J : ℕ)
    (hle : (∑ s ∈ Finset.range J, 4*n*Δ s*shots s) ≤ N) :
    let c := ∑ s ∈ Finset.range J, 4*n*Δ s*shots s
    (pruneRoundsSched H i hi Δ shots hs η J).Executed p c ((2*n)^3+1)
      (c*row1Unit n (Fintype.card H.ι) N) := by
  induction J with
  | zero => rw [pruneRoundsSched]; exact .halt _ _
  | succ j ih =>
    rw [Finset.sum_range_succ] at hle
    have hj := ih (by omega)
    have hn : 0 < n := by have := i.isLt; omega
    have hs' : shots j ≤ N :=
      (Nat.le_mul_of_pos_left _ (show 0 < 4*n*Δ j by have := hΔ j; positivity)).trans (by omega)
    have hd : Δ j ≤ N := by
      have ht := Nat.le_mul_of_pos_right (4*n*Δ j) (hs j)
      have hl := Nat.le_mul_of_pos_left (Δ j) (by positivity : 0 < 4*n)
      omega
    let K : Finset (Finset (Fin (2*n))) × Bool →
        Table3Schedule H (Finset (Finset (Fin (2*n))) × Bool) 1 := fun st =>
      if st.2 then .halt (∅,true) 0 else pruneStepSched H i hi st.1 (Δ j) (shots j) (hs j) η
    have hk : ∀ st, (K st).Executed p (4*n*Δ j*shots j) ((2*n)^3+1)
        (4*n*Δ j*shots j*row1Unit n (Fintype.card H.ι) N) := by
      intro st
      unfold K
      split
      · exact .halt _ _
      · exact step i hi _ (hΔ j) (hs j) hd hs' he he' hp
    simp only [Finset.sum_range_succ, pruneRoundsSched, Nat.add_mul]
    simpa only [max_self] using hj.bind (K := K) hk

lemma recLift (i : Fin (2*n)) (hi : 0 < H.commonWeight i)
    (S : Finset (Finset (Fin (2*n)))) (m shots : ℕ) (hm : 0 < m) (hbudget : 16*n*m*shots ≤ N) (hs : 0 < shots) (hle : shots ≤ N) :
    Lift (means N) (recoveryTriplesSched H i hi S m shots hs)
      (16*n*m*shots) (16*n*m*shots*row1Unit n (Fintype.card H.ι) N) := by
  classical
  let M := Finset.univ.filter (fun v : Fin (2*n) => 3 * m ^ 2 < (S.filter (fun e => v ∈ e)).card)
  let Sm := (triplesAt n i).filter (fun e => (e ∩ M).Nonempty)
  let R (W : Finset (Finset (Fin (2*n)))) : Table3Schedule H (Finset (Fin (2*n)) → ℝ) 1 :=
    if h : S ⊆ triplesAt n i ∧ pairCapOk S m ∧ M.card ≤ 3*m then
      let P1 := (pairCapPartition S (fun _e he => (triplesAt_mem_iff.mp (h.1 he)).1) m h.2.1).1
      have hW : Sm ⊆ triplesAt n i := Finset.filter_subset _ _
      let P2 := (markedVertexPartition M Sm (fun _e he => (triplesAt_mem_iff.mp (hW he)).1)
        (fun _e he => (Finset.mem_filter.mp he).2)).1
      schedBind (measurePartitionSched H i hi h.1 P1 shots hs) fun est1 =>
        schedMap (fun est2 T =>
          let e := T.erase i
          if T = insert i e then
            if e ∈ S then est1 e else if e ∈ W then est2 e else 0
          else 0) (8*(2*n)^3) (measurePartitionSched H i hi hW P2 shots hs)
    else .halt (fun _ => 0) 0
  change Lift (means N) (R Sm) _ _
  let zero := fun _ : Finset (Fin (2*n)) => emptyScore (N := 2*N)
  let c := 16*n*m*shots
  let t := partitionWork n m + partitionWork n (2*n) + c * row1RouteUnit n (Fintype.card H.ι)
  have fail (W : Finset (Finset (Fin (2*n)))) (h : ¬ (S ⊆ triplesAt n i ∧ pairCapOk S m ∧ M.card ≤ 3*m)) :
      schedMap (means N) 0 (Table3Schedule.halt zero 0 : Table3Schedule H _ 1) = R W := by
    change Table3Schedule.halt (means N zero) 0 = _
    unfold R
    rw [dite_eq_right h]
    unfold means; simp [zero]
  by_cases hS : S ⊆ triplesAt n i
  case neg =>
    exact ⟨.halt zero 0, fail Sm (fun h => hS h.1), fun _ _ => .halt _ _⟩
  have act (W : Finset (Finset (Fin (2*n)))) (h : S ⊆ triplesAt n i ∧ pairCapOk S m ∧ M.card ≤ 3*m) :
      Lift (means N) (R W) c t := by
    unfold R
    rw [dite_eq_left h]
    let P1 := (pairCapPartition S (fun _e he => (triplesAt_mem_iff.mp (h.1 he)).1) m h.2.1).1
    have hSm_sub : Sm ⊆ triplesAt n i := Finset.filter_subset _ _
    let P2 := (markedVertexPartition M Sm (fun _e he => (triplesAt_mem_iff.mp (hSm_sub he)).1)
      (fun _e he => (Finset.mem_filter.mp he).2)).1
    have hP1 : P1.numGroups ≤ 4 * n * m :=
      (pairCapPartition S (fun _e he => (triplesAt_mem_iff.mp (h.1 he)).1) m h.2.1).2.le
    have hP2_raw : P2.numGroups ≤ 4 * n * M.card :=
      (markedVertexPartition M Sm (fun _e he => (triplesAt_mem_iff.mp (hSm_sub he)).1)
        (fun _e he => (Finset.mem_filter.mp he).2)).2.le
    have hP2 : P2.numGroups ≤ 12 * n * m := by
      have hm_le : M.card ≤ 3 * m := h.2.2
      calc P2.numGroups ≤ 4 * n * M.card := hP2_raw
        _ ≤ 4 * n * (3 * m) := Nat.mul_le_mul_left _ hm_le
        _ = 12 * n * m := by ring
    have hc : P1.numGroups*shots + P2.numGroups*shots ≤ c := by
      rw [← Nat.add_mul]
      apply Nat.mul_le_mul_right
      calc _ ≤ 4*n*m + 12*n*m := Nat.add_le_add hP1 hP2
           _ = _ := by ring
    refine Lift.mono (w := (partitionWork n m + P1.numGroups*shots*row1RouteUnit n (Fintype.card H.ι)) +
      (partitionWork n (2*n) + P2.numGroups*shots*row1RouteUnit n (Fintype.card H.ι)))
      ?_ hc (by
        have hw := Nat.mul_le_mul_right (row1RouteUnit n (Fintype.card H.ι)) hc
        rw [Nat.add_mul] at hw
        unfold t
        omega)
    refine liftBind (pairLift i hi h.1 (fun _e he => (triplesAt_mem_iff.mp (h.1 he)).1) m h.2.1
      shots hs hle) ?_
    intro est
    refine liftWire (markedLift i hi hSm_sub (fun _e he => (triplesAt_mem_iff.mp (hSm_sub he)).1)
      M (fun _e he => (Finset.mem_filter.mp he).2) shots hs hle) (fun est2 T =>
      let e := T.erase i
      if T = insert i e then
        if e ∈ S then est e else if e ∈ W then est2 e else emptyScore
      else emptyScore) ?_
    intro est2
    funext T
    simp only [means]
    split_ifs <;> simp
  have both (W : Finset (Finset (Fin (2*n)))) : ∃ U : Table3Schedule H (Finset (Fin (2*n)) → EmpiricalScore (2*N)) 1,
      schedMap (means N) 0 U = R W ∧
      (∀ p, 1 ≤ p → U.Executed p c ((2*n)^3+1) t) ∧
      (¬ (pairCapOk S m ∧ M.card ≤ 3*m) → U = .halt zero 0) := by
    by_cases h : pairCapOk S m ∧ M.card ≤ 3*m
    · obtain ⟨U,hU,ex⟩ := act W ⟨hS,h⟩
      exact ⟨U,hU,ex,fun hn => (hn h).elim⟩
    · exact ⟨.halt zero 0, fail W (fun ha => h ha.2),fun _ _ => .halt _ _,fun _ => rfl⟩
  choose U hU ex hfail using both
  refine ⟨U Sm,hU Sm,fun p hp => ?_⟩
  have hf := realizedRecoveryGuardWithMask i S m hS U zero (fun _ W => ex W p hp)
    (fun h W => hfail W h)
  refine hf.mono le_rfl le_rfl ?_
  have hn : 0 < n := by have := i.isLt; omega
  have hpos : 0 < c := by unfold c; positivity
  have hr := Nat.le_mul_of_pos_left (recoveryGuardWork n) hpos
  have hmN : m ≤ N := by
    have hl := Nat.le_mul_of_pos_left m (by positivity : 0 < 16*n)
    have ht := Nat.le_mul_of_pos_right (16*n*m) hs
    -- The recovery call is within the global shot budget.
    omega
  have hx : partitionWork n m ≤ partitionWork n (2*n+N) := by
    unfold partitionWork
    gcongr
    omega
  have hy : partitionWork n (2*n) ≤ partitionWork n (2*n+N) := by
    unfold partitionWork
    gcongr; omega
  have hg := Nat.le_mul_of_pos_left (partitionWork n (2*n+N)) hpos
  unfold t c row1Unit
  unfold c at hr hg
  simp only [Nat.mul_add]
  omega

end Row1Run
end WUP.FermionicPool


