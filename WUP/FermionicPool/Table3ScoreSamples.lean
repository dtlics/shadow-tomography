import WUP.FermionicPool.Table3ScoreBase

/-! Exact encoding of the three-valued assigned-term observations as pairs of signs.
An unassigned term contributes a cancelling pair. Empty measurement sets have mean zero. -/
namespace WUP.FermionicPool
noncomputable section
open WUP.Foundations

def emptyScore {N : ℕ} : EmpiricalScore N := ⟨0, Nat.zero_le _, Fin.elim0⟩

@[simp] lemma emptyScore_mean (N : ℕ) : (emptyScore (N := N)).mean = 0 := by
  simp [emptyScore, EmpiricalScore.mean]

def shiftScoreDep {n N : ℕ} {α : Type} [Fintype α] (H : FermionicObjective n) (i : Fin (2*n))
    (k : α → ℕ) (G : ∀ t, Fin (k t) → Finset (Fin (2*n))) (r : ∀ t, Fin (k t))
    (out : ∀ t, Fin (Fintype.card (H.ι × (Fin (k t) → Bool)))) (h : 2 * Fintype.card α ≤ N) : EmpiricalScore N := by
  classical
  exact ⟨Fintype.card (Bool × α), by simpa using h, fun j =>
    let bt := (Fintype.equivFin (Bool × α)).symm j
    let ay := (Fintype.equivFin (H.ι × (Fin (k bt.2) → Bool))).symm (out bt.2)
    if H.assignedTo i (G bt.2 (r bt.2)) ay.1 then ay.2 (r bt.2) else bt.1⟩

lemma shiftScoreDep_mean {n N : ℕ} {α : Type} [Fintype α] (H : FermionicObjective n) (i : Fin (2*n))
    (k : α → ℕ) (G : ∀ t, Fin (k t) → Finset (Fin (2*n))) (r : ∀ t, Fin (k t))
    (out : ∀ t, Fin (Fintype.card (H.ι × (Fin (k t) → Bool)))) (h : 2 * Fintype.card α ≤ N) :
    (shiftScoreDep H i k G r out h).mean =
    (Fintype.card α : ℝ)⁻¹ * ∑ t, shiftedGroupSample H i (G t) (r t) (out t) := by
  classical
  let pos : Bool × α → Bool := fun bt =>
    let ay := (Fintype.equivFin (H.ι × (Fin (k bt.2) → Bool))).symm (out bt.2)
    if H.assignedTo i (G bt.2 (r bt.2)) ay.1 then ay.2 (r bt.2) else bt.1
  change (Fintype.card (Bool × α) : ℝ)⁻¹ *
    (∑ j : Fin (Fintype.card (Bool × α)),
      if pos ((Fintype.equivFin (Bool × α)).symm j) then (1 : ℝ) else -1) = _
  rw [← Equiv.sum_comp (Fintype.equivFin (Bool × α)), Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.card_prod, Fintype.card_bool]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [pos, shiftedGroupSample, mul_inv_rev]
  split_ifs <;> first | contradiction | (norm_num <;> ring)

def shiftScore {n k N : ℕ} {α : Type} [Fintype α] (H : FermionicObjective n) (i : Fin (2*n))
    (G : Fin k → Finset (Fin (2*n))) (r : Fin k)
    (out : α → Fin (Fintype.card (H.ι × (Fin k → Bool)))) (h : 2 * Fintype.card α ≤ N) : EmpiricalScore N :=
  shiftScoreDep H i (fun _ : α => k) (fun _ => G) (fun _ => r) out h

lemma shiftScore_mean {n k N : ℕ} {α : Type} [Fintype α] (H : FermionicObjective n) (i : Fin (2*n))
    (G : Fin k → Finset (Fin (2*n))) (r : Fin k)
    (out : α → Fin (Fintype.card (H.ι × (Fin k → Bool)))) (h : 2 * Fintype.card α ≤ N) :
    (shiftScore H i G r out h).mean =
    (Fintype.card α : ℝ)⁻¹ * ∑ t, shiftedGroupSample H i G r (out t) :=
  shiftScoreDep_mean H i (fun _ : α => k) (fun _ => G) (fun _ => r) out h

end
end WUP.FermionicPool

