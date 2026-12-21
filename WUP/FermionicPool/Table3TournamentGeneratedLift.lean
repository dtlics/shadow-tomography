import WUP.FermionicPool.Table3TournamentGeneratedLibrary

/-! # Running the generated plan in each adaptive index measurement -/
namespace WUP.FermionicPool.Tournament
open WUP.Foundations LinkTable Table3Schedule DecisionRound Row1Run
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem PlanLibrary.indexLift (L : PlanLibrary) {n : ℕ} (hn : 1 ≤ n)
    (H : FermionicObjective n) (I : Finset (Fin (2*n))) {isOcc : Fin n → Bool}
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p : ℝ) (i : Fin (2*n)) {N : ℕ}
    (hle : tournIndexCopies hn H I C ε a p i ≤ N) :
    let Ni := tournIndexCopies hn H I C ε a p i
    Row1Run.Lift (means N) (tournIndexSched hn H I C ε a p i)
      Ni (L.indexWork n + Ni * row1RouteUnit n (Fintype.card H.ι)) := by
  intro Ni
  unfold tournIndexSched
  split_ifs with hact
  · let η := a * ε / (8 * H.commonWeight i)
    let shots : ℕ := Nat.ceil (2 * η ^ (-2 : ℤ) * Real.log (2 / p))
    have hs : 0 < shots := by
      have hη : 0 < η := div_pos (mul_pos hact.2.2.2.1 hact.2.2.2.2.1)
        (mul_pos (by norm_num) hact.2.1)
      have hlog : 0 < Real.log (2 / p) := Real.log_pos (by
        rw [one_lt_div hact.2.2.2.2.2.1]; linarith [hact.2.2.2.2.2.2])
      exact Nat.ceil_pos.mpr (mul_pos (mul_pos zero_lt_two (zpow_pos hη _)) hlog)
    have ht : triples i C ⊆ triplesAt n i := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨T,hT,rfl⟩
      rcases Finset.mem_filter.mp hT with ⟨_,hT4,hiT⟩
      rw [triplesAt_mem_iff]
      exact ⟨by rw [Finset.card_erase_of_mem hiT,hT4],Finset.notMem_erase i T⟩
    let P := (finiteSqrtPartition hn (triples i C)
      (fun _ he => (triplesAt_mem_iff.mp (ht he)).1)).1
    let D := IndexData.mk (singles i C) (triples i C) (data P)
    obtain ⟨Q,hQ⟩ := L.generate hn i C ht
    have hv : D.Valid i shots Ni := by
      refine ⟨ht,valid_data P rfl,?_⟩
      unfold Ni tournIndexCopies
      rw [dite_eq_left hact]
      rfl
    have hh := hQ.prependLift (fromData i hact.2.1 shots Ni hs)
      (fromData_lift i hact.2.1 shots Ni hs hle)
    change Row1Run.Lift (means N) (fromData i hact.2.1 shots Ni hs D) _ _ at hh
    rw [fromData,dite_eq_left hv] at hh
    exact hh
  · refine ⟨.halt (fun _ => emptyScore) 0,?_,fun p _ => Executed.halt _ _⟩
    change Table3Schedule.halt (means N (fun _ => emptyScore)) 0 = _
    unfold means
    simp

theorem PlanLibrary.seqLift (L : PlanLibrary) {n : ℕ} (hn : 1 ≤ n)
    (H : FermionicObjective n) (I : Finset (Fin (2*n))) {isOcc : Fin n → Bool}
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p : ℝ) (N : ℕ)
    (hle : ∀ i, tournIndexCopies hn H I C ε a p i ≤ N) :
    let Ns := tournIndexCopies hn H I C ε a p
    Row1Run.Lift (fun (x : Fin (2*n) → Finset (Fin (2*n)) → EmpiricalScore (2*N)) i => means N (x i))
      (schedSeqFin (tournIndexSched hn H I C ε a p))
      (∑ i, Ns i) (2*n * L.indexWork n + (∑ i, Ns i) * row1RouteUnit n (Fintype.card H.ι)) := by
  intro Ns
  choose V hv ev using fun i => L.indexLift hn H I C ε a p i (hle i)
  refine ⟨schedSeqFin V, ?_, ?_⟩
  · rw [scoreMap_seqFin]
    exact congrArg schedSeqFin (funext hv)
  · intro bits hb
    let D := Fintype.card H.ι
    have h := Executed.seqFinSum V Ns
      (fun i => L.indexWork n + Ns i * row1RouteUnit n D) (fun i => ev i bits hb)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.sum_mul] at h
    exact h

end
end WUP.FermionicPool.Tournament
