import WUP.Foundations.StructuralResetModel

/-! Transport the input indexing and the physical wire layout simultaneously. -/

noncomputable section
namespace WUP.Foundations
open Matrix

variable {Y d d₁ : Type} [Fintype Y] [Fintype d] [DecidableEq d]
  [Fintype d₁] [DecidableEq d₁] {q G Q D : ℕ}
  {e : d ≃ QubitVec q} {P : Y → Matrix d d ℂ}

theorem ResetEffects.reindex (p : ResetEffects e P G Q D) (r : d₁ ≃ d) :
    ResetEffects (r.trans e) (fun y => (P y).submatrix r r) G Q D := by
  induction p with
  | readout e P g h =>
    refine .readout _ _ (g ∘ r) (fun y x z => ?_)
    simp only [Matrix.submatrix_apply, h, Function.comp_apply]
    have hr : r x = r z ↔ x = z := r.injective.eq_iff
    split_ifs <;> tauto
  | mono _ hg hq hd ih => exact .mono (ih r) hg hq hd
  | coin child _ h ih =>
    refine .coin (fun b y => (child b y).submatrix r r) (fun b => ih b r) ?_
    intro y
    ext x z
    simp only [h, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sum_apply]
  | pullback input output eA eA' hz hi ho word child sub h _ =>
    refine .pullback ((Equiv.prodCongr r (Equiv.refl _)).trans input) output
      eA eA' hz ?_ ho word child sub ?_
    · obtain ⟨σ,hl,hr⟩ := hi
      exact ⟨σ, fun x z i => hl (r x) z i, fun x z i => hr (r x) z i⟩
    · intro y
      ext x z
      simp only [h, Matrix.submatrix_apply, Matrix.sum_apply]
      rfl

theorem ResetEffects.castWidth (p : ResetEffects e P G Q D) {w : ℕ} (hw : q = w) :
    ResetEffects (e.trans (Equiv.piCongrLeft' (fun _ => Qubit) (finCongr hw))) P G Q D := by
  subst w
  exact p

theorem batchFlat_wires {k n : ℕ} (e : (Fin k → QubitVec n) ≃ QubitVec (k*n))
    (h : ∀ v i j, e.symm v i j = ((batchAncEquiv k n 0).symm v).1 i j) :
    ∃ σ : Fin k × Fin n ≃ Fin (k*n), ∀ x i j, e x (σ (i,j)) = x i j := by
  refine ⟨finProdFinEquiv, fun x i j => ?_⟩
  have H := h (e x) i j
  rw [Equiv.symm_apply_apply] at H
  have hlt : i.val * n + j.val < k*n := by
    have hm := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at hm
    omega
  have he : finProdFinEquiv (i,j) = (⟨i.val * n + j.val,hlt⟩ : Fin (k*n)) := by
    apply Fin.ext
    change j.val + n * i.val = i.val * n + j.val
    ring
  exact (congrArg (e x) he).trans H.symm

end WUP.Foundations
end

