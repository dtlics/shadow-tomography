import WUP.FermionicPool.Table3MatchingLaw

namespace WUP.FermionicPool
open WUP.Foundations

set_option maxHeartbeats 1200000

noncomputable abbrev matchingBraidStep {n B : ℕ} (H : FermionicObjective n) (h1 : 1 ≤ B)
    (tup : FisherYatesTuple (2 * n)) (a : H.ι) (b : Bool) : RealizedQuantumStep n B :=
  let sgn := if b then FermionicObjective.coeffSign (H.coeff a) else -FermionicObjective.coeffSign (H.coeff a)
  ⟨1, h1, 0, reindexCliffordTWord (by omega : n = 1 * n + 0)
    (majoranaBraidWord n tup ++ majoranaShiftWord n (H.supp a) sgn)⟩

theorem matchingQuantum {n B : ℕ} (H : FermionicObjective n) (h1 : 1 ≤ B)
    (ρ : MState (QubitVec n)) (tup : FisherYatesTuple (2 * n)) (a : H.ι) (b : Bool) (x : QubitVec n) :
    (((matchingBraidStep H h1 tup a b).stepPOVM.measure (ρ ⊗ᴹ^ 1))
      (qubitVecCongr (by omega : n = 1 * n + 0) x) : ℝ) =
    ((directUnitaryPOVM (evalCliffordTWord (majoranaBraidWord n tup))
      (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec n))).measure
      (matchingShift H ρ (a, b)) x : ℝ) := by
  let sgn := if b then FermionicObjective.coeffSign (H.coeff a) else -FermionicObjective.coeffSign (H.coeff a)
  let w := majoranaBraidWord n tup
  let v := majoranaShiftWord n (H.supp a) sgn
  have h1n : n = 1 * n + 0 := by omega
  have h := realizedUnitaryCompPOVM_one_zero_measure (w ++ v) ρ (qubitVecCongr h1n x)
  simp only [Equiv.symm_apply_apply] at h
  refine h.trans ?_
  have hc := directUnitaryPOVM_uConj_compose _ _ (evalCliffordTWord_mem_unitary v)
    (evalCliffordTWord_mem_unitary w) (stdBasisPOVM (QubitVec n)) ρ x
  have hs : sgn = 1 ∨ sgn = -1 := by
    unfold sgn
    cases b <;> rcases FermionicObjective.coeffSign_cases (H.coeff a) with h | h <;> simp [h]
  obtain ⟨φ, hφ⟩ := majoranaShiftWord_spec n (H.supp a) hs
  have hst := mstate_uConj_phase_eq
    ⟨evalCliffordTWord v, evalCliffordTWord_mem_unitary _⟩
    ⟨reversedShiftUnitary (majoranaWordHerm n (H.supp a)) sgn, unitaryEvol_unitary _ _⟩ φ hφ ρ
  rw [hst] at hc
  simpa only [evalCliffordTWord_append] using! hc

theorem matchingBraidStep_readout_expect {n B : ℕ} (H : FermionicObjective n) (h1 : 1 ≤ B)
    (ρ : MState (QubitVec n)) (tup : FisherYatesTuple (2 * n)) (a : H.ι) (b : Bool)
    (g : (Fin n → Bool) → ℝ) :
    let h1n : n = 1 * n + 0 := by omega
    let ro : QubitVec n → Fin n → Bool := fun x j =>
      maskParityReadout (majoranaBraidPairFlip n tup j) (fun k => decide (k = j)) x
    probExpect ((matchingBraidStep H h1 tup a b).stepPOVM.measure (ρ ⊗ᴹ^ 1))
      (fun y => g (ro ((qubitVecCongr h1n).symm y))) =
    probExpect ((matchingPOVM n (fisherYatesEquiv (2 * n) tup)).measure (matchingShift H ρ (a, b))) g := by
  intro h1n ro
  let μ := (directUnitaryPOVM (evalCliffordTWord (majoranaBraidWord n tup))
    (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec n))).measure (matchingShift H ρ (a, b))
  refine Eq.trans (b := probExpect (probMap ro μ) g) ?_ ?_
  · rw [probExpect_map]
    unfold probExpect
    rw [← Equiv.sum_comp (qubitVecCongr h1n)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [matchingQuantum H h1 ρ tup a b x, Equiv.symm_apply_apply]
    all_goals rfl
  · unfold probExpect
    refine Finset.sum_congr rfl fun y _ => ?_
    exact congrArg (fun p : ℝ => p * g y)
      (majoranaBraidWord_realizes_matchingPOVM n tup (matchingShift H ρ (a, b)) y)

end WUP.FermionicPool
