import WUP.FermionicPool.Table3ExplicitLaw
import WUP.FermionicPool.Table3AdaptiveController
import WUP.FermionicPool.Table3LiftScore
import WUP.FermionicPool.Table3GroupRouting

noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations Table3Schedule GroupRouting
set_option maxHeartbeats 1800000

/-- Parallel gates for a fixed domain, restoring the original wire labels. -/
def wireFamily {A B : Type} [Fintype A] (f : A → BitComp B) : BitComp (A → B) :=
  (BitComp.mapFin (Fintype.card A) (fun j => f ((Fintype.equivFin A).symm j))).map
    fun xs x => xs (Fintype.equivFin A x)

lemma wireFamily_val {A B : Type} [Fintype A] (f : A → BitComp B) (x : A) :
    (wireFamily f).val x = (f x).val := by
  simp [wireFamily, BitComp.mapFin_val]

lemma wireFamily_steps {A B : Type} [Fintype A] (f : A → BitComp B) (C : ℕ)
    (h : ∀ a, (f a).steps ≤ C) : (wireFamily f).steps ≤ Fintype.card A * C :=
  BitComp.mapFin_steps_le _ _ _ (fun j => h ((Fintype.equivFin A).symm j))

def signedPost (n D N : ℕ) := 2*N*(2*n*(D*(3*D+2)+8)+8)

def readoutGate {n N : ℕ} {α : Type} [Fintype α] (H : FermionicObjective n) (i : Fin (2*n))
    (K : α → ℕ) (G : ∀ j, Fin (K j) → Finset (Fin (2*n))) (r : ∀ j, Fin (K j))
    (out : ∀ j, Fin (Fintype.card (H.ι × (Fin (K j) → Bool)))) (h : 2*Fintype.card α ≤ 2*N) :=
  scoreDep i (supports H) (fun j => mask (G j (r j))) K r (outputsDep H K out) h

lemma readoutGate_steps {n N : ℕ} {α : Type} [Fintype α] (H : FermionicObjective n) (i : Fin (2*n))
    (K : α → ℕ) (G : ∀ j, Fin (K j) → Finset (Fin (2*n))) (r : ∀ j, Fin (K j))
    (out : ∀ j, Fin (Fintype.card (H.ι × (Fin (K j) → Bool)))) (h : 2*Fintype.card α ≤ 2*N) :
    (readoutGate H i K G r out h).steps ≤ signedPost n (Fintype.card H.ι) N :=
  (scoreDep_steps _ _ _ _ _ _ _).trans (Nat.mul_le_mul_right _ h)

def row2SignedPost (n D N : ℕ) := (2*n)^3*signedPost n D N + (2*n)^3*signedPost n D N

theorem pairsStage2Executed {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    (sShots Tcap N : ℕ) (hs : sShots ≤ N) (ht : Tcap ≤ N)
    (hS : Ssing ⊆ singletonsAt n i) {p : ℕ} (hp : 1 ≤ p) :
    (pairsStage2Scores hn1 H i hi Ssing Strip hStrip sShots Tcap N hs ht).Executed p
      (Ssing.card * sShots + Tcap) (2*(2*n)^3+1) (row2SignedPost n (Fintype.card H.ι) N) := by
  let pick := pickHeavyExplicit hn1 (triplesAt n i) Strip
  let eSing : Fin Ssing.card ≃ Ssing := (Fintype.equivFinOfCardEq (Fintype.card_coe Ssing)).symm
  let Psing : Table3Schedule H (Fin Ssing.card → EmpiricalScore (2 * N)) 2 :=
    Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2)
      (Table3Schedule.schedSeqFin fun idx : Fin Ssing.card =>
        let T := (eSing idx).1
        let G1 : Fin 1 → Finset (Fin (2 * n)) := fun _ => T
        Table3Schedule.schedMap
          (fun outs => shiftScore (α := Fin sShots) H i G1 0 outs (by simpa using hs))
          (8 * (sShots + 1))
          (Table3Schedule.schedSeqGroupSteps H i hi (fun _ => 1) (fun _ => G1) (fun _ _ _ => rfl)))
  let grpFn (step : Fin Tcap) : Fin (halvingGroup pick step.val).card → Finset (Fin (2 * n)) :=
    fun r => insert i (((Fintype.equivFinOfCardEq
      (Fintype.card_coe (halvingGroup pick step.val))).symm r).1)
  let Ptrip : Table3Schedule H (Finset (Fin (2 * n)) → EmpiricalScore (2 * N)) 2 :=
    Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2)
      (Table3Schedule.schedMap
        (fun outcomes e =>
          if e ∈ Strip then
            let hits := Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)
            shiftScoreDep (α := ↥hits) H i
              (fun s => (halvingGroup pick s.val.val).card)
              (fun s => grpFn s.val)
              (fun s => (Fintype.equivFinOfCardEq (Fintype.card_coe
                (halvingGroup pick s.val.val))) ⟨e, (Finset.mem_filter.mp s.property).2⟩)
              (fun s => outcomes s.val)
              (by
                have hc : hits.card ≤ Tcap := by
                  simpa using (Finset.card_le_univ hits)
                simpa using hc.trans ht)
          else emptyScore)
        (8 * (2 * n) ^ 3 * (Tcap + 1))
        (Table3Schedule.schedSeqGroupSteps H i hi
          (fun s => (halvingGroup pick s.val).card) grpFn
          (fun s => halvingGroup_pickHeavyExplicit_comm hn1 i Strip hStrip s.val)))
  let M := 2*(2*n)^3+1
  let C := signedPost n (Fintype.card H.ι) N
  have hsing : Psing.Executed p (Ssing.card*sShots) M (Ssing.card*C) := by
    unfold Psing
    rw [liftSeq]
    apply Executed.seqFin
    intro idx
    dsimp only
    rw [liftMap]
    let G : Fin 1 → Finset (Fin (2*n)) := fun _ => (eSing idx).1
    have hb := schedSeqGroupSteps_bounded H i hi (fun _ : Fin sShots => 1)
      (fun _ => G) (fun _ _ _ => rfl) (M:=M) (fun _ => by unfold M; omega)
    have hraw := Executed.raw hp (schedLiftBatch_bounded (by omega : 1 ≤ 2) hb)
    have he := hraw.map (g := fun outs => shiftScore H i G 0 outs (N := 2*N) (by simpa using hs))
      (fun outs => score i (supports H) (mask (G 0)) 0 (outputs H (k:=1) outs)
        (Nat.mul_le_mul_left 2 hs))
      (fun outs => score_eq H i G 0 outs (Nat.mul_le_mul_left 2 hs))
      (T':=C) (fun _ => (score_steps _ _ _ _ _ _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hs)))
      (8*(sShots+1))
    rw [zero_add] at he
    exact he
  have htrip : Ptrip.Executed p Tcap M ((2*n)^3*C) := by
    unfold Ptrip
    rw [liftMap]
    have hc : Strip.card ≤ (2*n)^3 := (Finset.card_le_card hStrip).trans (card_triplesAt_le n i)
    have hm : ∀ s : Fin Tcap, (halvingGroup pick s.val).card ≤ M := by
      intro s
      have h := (Finset.card_le_card (pickHeavyExplicit_subset hn1 (triplesAt n i) Strip
        (halvingWeights pick s.val))).trans hc
      change (halvingGroup pick s.val).card ≤ (2*n)^3 at h
      unfold M
      omega
    have hb := schedSeqGroupSteps_bounded H i hi _ grpFn
      (fun s => halvingGroup_pickHeavyExplicit_comm hn1 i Strip hStrip s.val) hm
    have hraw := Executed.raw hp (schedLiftBatch_bounded (by omega : 1 ≤ 2) hb)
    let gate := fun (outcomes : ∀ s : Fin Tcap,
        Fin (Fintype.card (H.ι × (Fin (halvingGroup pick s.val).card → Bool)))) (x : ↥Strip) =>
      let e := x.val
      let hits := Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)
      readoutGate (N := N) (α := ↥hits) H i
        (fun s => (halvingGroup pick s.val.val).card)
        (fun s => grpFn s.val)
        (fun s => (Fintype.equivFinOfCardEq (Fintype.card_coe
          (halvingGroup pick s.val.val))) ⟨e, (Finset.mem_filter.mp s.property).2⟩)
        (fun s => outcomes s.val)
        (by
          have hc : hits.card ≤ Tcap := by
            simpa using (Finset.card_le_univ hits)
          simpa using hc.trans ht)
    refine Executed.mono (Executed.map hraw (T':=Strip.card*C)
      (fun outs => (wireFamily (gate outs)).map fun xs e =>
        if h : e ∈ Strip then xs ⟨e,h⟩ else emptyScore) ?_ ?_ _) le_rfl le_rfl ?_
    · intro outs
      funext e
      simp only [BitComp.map_val]
      split_ifs with he
      · rw [wireFamily_val]
        exact scoreDep_eq _ _ _ _ _ _ _
      · rfl
    · intro outs
      simpa only [BitComp.map_steps,Fintype.card_coe] using
        wireFamily_steps (gate outs) C (fun _ => readoutGate_steps _ _ _ _ _ _ _)
    · rw [zero_add]
      exact Nat.mul_le_mul_right _ hc
  have hsc : Ssing.card ≤ (2*n)^3 := by
    have h := (Finset.card_le_card hS).trans (card_singletonsAt_le n i)
    exact h.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  unfold pairsStage2Scores
  refine Executed.mono (Executed.bind hsing (N':=Tcap) (M':=M) (T':=(2*n)^3*C) ?_) le_rfl
    (max_le le_rfl le_rfl) (Nat.add_le_add (Nat.mul_le_mul_right C hsc) le_rfl)
  intro sing
  exact Executed.mapWire htrip _ _

end WUP.FermionicPool
end
