import WUP.FermionicPool.Table3BellScreen
import WUP.FermionicPool.Table3GroupPlan
import WUP.FermionicPool.Table3Stage2Controller

noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations BellRouting Table3Schedule
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def row2FixedPost (n D N : ℕ) := bellScreenPost n D N + row2SignedPost n D N

theorem row2FixedPost_mono {n D N n' D' N' : ℕ} (hn : n ≤ n') (hd : D ≤ D') (hN : N ≤ N') :
    row2FixedPost n D N ≤ row2FixedPost n' D' N' := by
  unfold row2FixedPost bellScreenPost row2SignedPost signedPost bellFilterSteps
    halvingCost GreedyScan.scanCost halvingWidth bellCapSteps lowCost
  dsimp only
  gcongr

variable {n k m : ℕ}

/-- Attach a proof to the same Boolean output wires, preserving their exact gate count. -/
private def proofWires {A : Type} (c : BitComp A) (P : A → Prop) (h : P c.val) :
    BitComp {x // P x} := ⟨⟨c.val,h⟩,c.steps⟩

theorem bellContinuation (hn : 1 ≤ n) (H : FermionicObjective n) (i : Fin (2*n))
    (hi : 0 < H.commonWeight i)
    (L : Fin k → Finset (Fin (2*n))) (r : ↥(poolDomain n i) → Fin k)
    (out : Fin m → Outcome H k) (η : ℝ) (sc s T N : ℕ) (hm : 0 < m)
    (hk : k ≤ 2*(2*n)^3) (hmN : m ≤ N) (hs : s ≤ N) (ht : T ≤ N)
    {p : ℕ} (hp : 1 ≤ p) :
    let est := fun x => if h : x ∈ poolDomain n i then
      (m : ℝ)⁻¹ * ∑ j, shiftedBellSample H i L (r ⟨x,h⟩) (out j) else 0
    let A := (singletonsAt n i).filter (fun x => η^2/2 < est x)
    let E := (triplesAt n i).filter (fun x => η^2/2 < est (insert i x))
    let pick := pickHeavyExplicit hn (triplesAt n i) E
    let cont : Table3Schedule H (Finset (Fin (2*n)) → EmpiricalScore (2*N)) 2 :=
      if _ : A.card ≤ sc ∧ ∀ e ∈ E, s ≤ (Finset.univ.filter
          (fun t : Fin T => e ∈ halvingGroup pick t.val)).card then
        pairsStage2Scores hn H i hi A E (Finset.filter_subset _ _) s T N hs ht
      else .halt (fun _ => emptyScore) 0
    cont.Executed p (sc*s+T) (2*(2*n)^3+1) (row2FixedPost n (Fintype.card H.ι) N) := by
  intro est A E pick cont
  let c := bellScreen hn H i L r out η sc s T
  let valid := fun z : BellBranch n T =>
    z.sing ⊆ singletonsAt n i ∧ z.trip ⊆ triplesAt n i ∧
    z.groups = (fun t => halvingGroup (pickHeavyExplicit hn (triplesAt n i) z.trip) t.val) ∧
    (z.ok = true → z.sing.card ≤ sc)
  obtain ⟨ha,he,hg,hc⟩ := bellScreen_spec hn H i L r out η sc s T hm
  have hv : valid c.val := by
    unfold valid c
    rw [ha,he]
    exact ⟨Finset.filter_subset _ _,Finset.filter_subset _ _,hg,fun h => (hc.mp h).1⟩
  let K := fun z : {x // valid x} =>
    if z.val.ok then
      groupedScores H i hi z.val.sing z.val.trip s T N hs ht z.val.groups (by
        rw [z.property.2.2.1]
        exact fun t => halvingGroup_pickHeavyExplicit_comm hn i z.val.trip z.property.2.1 t.val)
    else Table3Schedule.halt (fun _ => emptyScore) 0
  have heq (z : {x // valid x}) : K z =
      if z.val.ok then
        pairsStage2Scores hn H i hi z.val.sing z.val.trip z.property.2.1 s T N hs ht
      else Table3Schedule.halt (fun _ => emptyScore) 0 := by
    unfold K
    rw [groupedScores_eq hn H i hi z.val.sing z.val.trip z.property.2.1 s T N hs ht
      z.val.groups z.property.2.2.1]
  refine Executed.prependBits cont (proofWires c valid hv) K ?_
    (bellScreen_steps hn H i L r out η sc s T N hk hmN ht)
    (T:=row2SignedPost n (Fintype.card H.ι) N) ?_
  · rw [heq]
    dsimp only [proofWires, c, cont]
    have he' : (bellScreen hn H i L r out η sc s T).val.trip = E := he
    have ha' : (bellScreen hn H i L r out η sc s T).val.sing = A := ha
    have hc' : (bellScreen hn H i L r out η sc s T).val.ok = true ↔ A.card ≤ sc ∧
        ∀ e ∈ E, s ≤ (Finset.univ.filter (fun t : Fin T => e ∈ halvingGroup pick t.val)).card := hc
    by_cases h : (bellScreen hn H i L r out η sc s T).val.ok = true
    · erw [ite_eq_left h, dite_eq_left (hc'.mp h)]
      congr 1
    · erw [ite_eq_right h, dite_eq_right (mt hc'.mpr h)]
  · intro z
    rw [heq z]
    split_ifs with h
    · exact (pairsStage2Executed hn H i hi z.val.sing z.val.trip z.property.2.1 s T N hs ht
        z.property.1 hp).mono (Nat.add_le_add (Nat.mul_le_mul_right s (z.property.2.2.2 h)) le_rfl)
        le_rfl le_rfl
    · exact Executed.halt _ _
end WUP.FermionicPool
end

