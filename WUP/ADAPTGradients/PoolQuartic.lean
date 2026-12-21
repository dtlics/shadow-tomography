import WUP.ADAPTGradients.PoolQuarticCore
import WUP.ADAPTGradients.UnifiedPropL2

namespace WUP.ADAPTGradients

/-- Relabel virtual positions by subtracting the occupied block's width. -/
def occVirtSplitEquiv (n : ℕ) : OccVirtPool n ≃ SplitExcPool (n/2) (n-n/2) := by
  refine Equiv.sumCongr ?_ ?_
  · refine {
      toFun := fun ⟨⟨(i,a),_⟩,hi,ha⟩ =>
        (⟨i.val,hi⟩, ⟨a.val - n/2,by omega⟩)
      invFun := fun (i,a) =>
        ⟨⟨(⟨i.val,by omega⟩, ⟨a.val + n/2,by omega⟩), by simp only [Fin.lt_def]; omega⟩,
          by simp only; omega, by simp only; omega⟩
      left_inv := ?_
      right_inv := ?_ }
    · rintro ⟨⟨⟨i,a⟩,_⟩,hi,ha⟩
      change n/2 ≤ a.val at ha
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext <;> dsimp at *; omega
    · rintro ⟨i,a⟩
      apply Prod.ext <;> apply Fin.ext <;> dsimp; omega
  · refine {
      toFun := fun ⟨⟨((i,j),(a,b)),hij,hab,_⟩,hj,ha⟩ =>
        (⟨(⟨i.val,by change i.val < j.val at hij; change j.val < n/2 at hj; omega⟩, ⟨j.val,hj⟩), by exact hij⟩,
         ⟨(⟨a.val - n/2,by omega⟩, ⟨b.val - n/2,by omega⟩), by
           change a.val < b.val at hab; change n/2 ≤ a.val at ha
           simp only [Fin.lt_def]; omega⟩)
      invFun := fun ⟨⟨(i,j),hij⟩,⟨(a,b),hab⟩⟩ =>
        ⟨⟨((⟨i.val,by omega⟩,⟨j.val,by omega⟩),
           (⟨a.val+n/2,by omega⟩,⟨b.val+n/2,by omega⟩)), by
            simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at *; omega⟩,
          by simp only; omega, by simp only; omega⟩
      left_inv := ?_
      right_inv := ?_ }
    · rintro ⟨⟨⟨⟨i,j⟩,⟨a,b⟩⟩,hij,hab,_⟩,hj,ha⟩
      change n/2 ≤ a.val at ha
      change a.val < b.val at hab
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext <;> apply Prod.ext <;> apply Fin.ext <;> dsimp at * <;> omega
    · rintro ⟨⟨⟨i,j⟩,_⟩,⟨⟨a,b⟩,_⟩⟩
      apply Prod.ext <;> apply Subtype.ext <;> apply Prod.ext <;> apply Fin.ext <;>
        dsimp <;> omega

theorem card_occVirtPool_quartic (n : ℕ) (hn : 4 ≤ n) :
    n^4 ≤ 1296 * Fintype.card (OccVirtPool n) ∧
    Fintype.card (OccVirtPool n) ≤ 2 * n^4 := by
  rw [Fintype.card_congr (occVirtSplitEquiv n)]
  have h := card_splitExcPool_quartic (n/2) (n-n/2) 3 (by omega) (by omega)
    (by omega) (by omega)
  rw [show n/2 + (n-n/2) = n by omega] at h
  exact h

end WUP.ADAPTGradients
