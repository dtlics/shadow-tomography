import WUP.FermionicPool.Table3ExplicitLaw
namespace WUP.FermionicPool
noncomputable section
open WUP.Foundations Table3Schedule
/- The controller consumes the actual masks returned by the greedy circuit. -/
def groupedScores {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) 
    (sShots Tcap N : ℕ) (hs : sShots ≤ N) (ht : Tcap ≤ N)
    (groups : Fin Tcap → Finset (Finset (Fin (2*n))))
    (comm : ∀ step : Fin Tcap,
      let G := groups step
      let eG := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
      ∀ r s : Fin G.card,
        majoranaWord n (insert i (eG r).1) * majoranaWord n (insert i (eG s).1) =
        majoranaWord n (insert i (eG s).1) * majoranaWord n (insert i (eG r).1)) :
    Table3Schedule H (Finset (Fin (2 * n)) → EmpiricalScore (2 * N)) 2 :=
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
  let grpFn (step : Fin Tcap) : Fin (groups step).card → Finset (Fin (2 * n)) :=
    fun r => insert i (((Fintype.equivFinOfCardEq
      (Fintype.card_coe (groups step))).symm r).1)
  let Ptrip : Table3Schedule H (Finset (Fin (2 * n)) → EmpiricalScore (2 * N)) 2 :=
    Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2)
      (Table3Schedule.schedMap
        (fun outcomes e =>
          if e ∈ Strip then
            let hits := Finset.univ.filter (fun s : Fin Tcap => e ∈ groups s)
            shiftScoreDep (α := ↥hits) H i
              (fun s => (groups s.val).card)
              (fun s => grpFn s.val)
              (fun s => (Fintype.equivFinOfCardEq (Fintype.card_coe
                (groups s.val))) ⟨e, (Finset.mem_filter.mp s.property).2⟩)
              (fun s => outcomes s.val)
              (by
                have hc : hits.card ≤ Tcap := by
                  simpa using (Finset.card_le_univ hits)
                simpa using hc.trans ht)
          else emptyScore)
        (8 * (2 * n) ^ 3 * (Tcap + 1))
        (Table3Schedule.schedSeqGroupSteps H i hi
          (fun s => (groups s).card) grpFn
          (fun s => comm s)))
  Table3Schedule.schedBind Psing fun singEst =>
    Table3Schedule.schedMap
      (fun tripEst T =>
        if hS : T ∈ Ssing then singEst (eSing.symm ⟨T, hS⟩)
        else if (T.erase i) ∈ Strip ∧ T = insert i (T.erase i) then tripEst (T.erase i)
        else emptyScore)
      (8 * (2 * n) ^ 3) Ptrip



theorem groupedScores_eq {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    (sShots Tcap N : ℕ) (hs : sShots ≤ N) (ht : Tcap ≤ N)
    (groups : Fin Tcap → Finset (Finset (Fin (2*n))))
    (hg : groups = fun s => halvingGroup (pickHeavyExplicit hn1 (triplesAt n i) Strip) s.val) :
    groupedScores H i hi Ssing Strip sShots Tcap N hs ht groups
      (by subst groups; exact fun s => halvingGroup_pickHeavyExplicit_comm hn1 i Strip hStrip s.val) =
      pairsStage2Scores hn1 H i hi Ssing Strip hStrip sShots Tcap N hs ht := by
  subst groups
  rfl
end
end WUP.FermionicPool
