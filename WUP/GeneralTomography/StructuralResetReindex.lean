import WUP.GeneralTomography.CompiledProtoCore
import WUP.PauliTomography.MainCore
import WUP.Foundations.StructuralResetLift

/-! Invariance of a sequential CountSketch measurement under a change of basis indexing. -/

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.WeakMeasurement
open scoped Matrix Matrix.Norms.L2Operator

variable {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
  {M k : ℕ} (e : d ≃ d') (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ)
  (lam : ℝ) (b : Fin M → Fin (4*k)) (g : QubitVec M)

private theorem branch_flat (z : QubitVec (4*k)) :
    (hashedBranchH (F.reindex e) (fun i => (R i).reindex e) lam b g z).mat =
      (hashedBranchH F R lam b g z).mat.submatrix e.symm e.symm := by
  ext i j
  simp only [hashedBranchH, branchH, HermitianMat.mat_add, HermitianMat.mat_finset_sum,
    HermitianMat.mat_smul, HermitianMat.mat_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]

theorem slotHam_flat (w : Fin M → ℝ) (QEQ : Fin M → HermitianMat d ℂ) (c_glob : ℝ)
    (h : hashedSlotHam F R lam b g = hashedSlotShiftedHam w lam b g QEQ + c_glob • 1) :
    hashedSlotHam (F.reindex e) (fun i => (R i).reindex e) lam b g =
      hashedSlotShiftedHam w lam b g (fun i => (QEQ i).reindex e) + c_glob • 1 := by
  let r := Equiv.prodCongr (Equiv.refl (QubitVec (4*k))) e
  have h₁ : hashedSlotHam (F.reindex e) (fun i => (R i).reindex e) lam b g =
      (hashedSlotHam F R lam b g).reindex r := by
    apply Subtype.ext
    change (hashedSlotHam _ _ _ _ _).mat = (_ : HermitianMat _ ℂ).mat
    rw [HermitianMat.mat_reindex]
    ext ⟨z,x⟩ ⟨z',x'⟩
    simp only [hashedSlotHam, WUP.WeakMeasurement.blockDiag, Matrix.of_apply, branch_flat,
      Matrix.reindex_apply, Matrix.submatrix_apply, r, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Equiv.refl_symm, Prod.map_apply, Equiv.refl_apply, HermitianMat.mat_mk]
  rw [h₁, h, ← HermitianMat.reindex_add, HermitianMat.reindex_smul, HermitianMat.reindex_one]
  congr 1
  · apply Subtype.ext
    change ((_ : HermitianMat _ ℂ).reindex r).mat = (hashedSlotShiftedHam _ _ _ _ _).mat
    rw [HermitianMat.mat_reindex]
    ext ⟨z,x⟩ ⟨z',x'⟩
    simp only [hashedSlotShiftedHam, HermitianMat.mat_reindex, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, r, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Prod.map_apply, Equiv.refl_apply, HermitianMat.mat_mk]

private theorem slot_flat (o : QubitVec (4*k)) :
    slotKraus (F.reindex e) (fun i => (R i).reindex e) lam b g o =
      Matrix.reindexAlgEquiv ℂ ℂ e (slotKraus F R lam b g o) := by
  let _ : NormedAlgebra ℚ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix d d ℂ)
  have hc : Continuous (Matrix.reindexAlgEquiv ℂ ℂ e) :=
    (Matrix.reindexAlgEquiv ℂ ℂ e).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  unfold slotKraus
  rw [map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, unitaryEvol, unitaryEvol, NormedSpace.map_exp _ hc, map_smul,
    Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, branch_flat]

private theorem traj_flat (L : ℕ) (t : Fin L → SlotOutcome M k) :
    trajKraus (F.reindex e) (fun i => (R i).reindex e) lam L t =
      (trajKraus F R lam L t).submatrix e.symm e.symm := by
  change _ = Matrix.reindexAlgEquiv ℂ ℂ e (trajKraus F R lam L t)
  induction L with
  | zero => simp only [trajKraus, map_one]
  | succ L ih => simp only [trajKraus, slot_flat, ih, map_mul]

abbrev slotUnflatten {Y : Type} [Fintype Y] (P : POVM Y d') : POVM Y d :=
  WUP.PauliTomography.pullbackPOVM_equiv e P

theorem slotUnflatten_tv (hk : 1 ≤ k) (L : ℕ) (P : POVM (Fin L → SlotOutcome M k) d')
    (δ : ℝ) (h : ∀ ω, tvDist (P.measure ω)
      ((multiSlotPOVM (F.reindex e) (fun i => (R i).reindex e) lam hk L).measure ω) ≤ δ)
    (ω : MState d) :
    tvDist ((slotUnflatten e P).measure ω) ((multiSlotPOVM F R lam hk L).measure ω) ≤ δ := by
  let ω' := ω.relabel e.symm
  have hω : ∀ x y, ω.m x y = ω'.m (e x) (e y) := by
    intro x y
    simp only [ω', MState.relabel_m, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  let N := multiSlotPOVM (F.reindex e) (fun i => (R i).reindex e) lam hk L
  have hN : (multiSlotPOVM F R lam hk L).measure ω = (slotUnflatten e N).measure ω := by
    ext t
    change Complex.re (((multiSlotPOVM F R lam hk L).mats t).mat * ω.m).trace =
      Complex.re (((N.mats t).mat.submatrix e e) * ω.m).trace
    have ht : (N.mats t).mat.submatrix e e = ((multiSlotPOVM F R lam hk L).mats t).mat := by
      ext x y
      change ((trajWeight t : ℂ) • ((trajKraus (F.reindex e) (fun i => (R i).reindex e) lam L t)ᴴ * trajKraus (F.reindex e) (fun i => (R i).reindex e) lam L t)) (e x) (e y) =
        ((trajWeight t : ℂ) • ((trajKraus F R lam L t)ᴴ * trajKraus F R lam L t)) x y
      rw [traj_flat e F R lam L t, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
      simp only [Matrix.smul_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [ht]
  rw [hN, slotUnflatten, slotUnflatten, WUP.PauliTomography.pullbackPOVM_equiv_measure e P ω ω' hω,
    WUP.PauliTomography.pullbackPOVM_equiv_measure e N ω ω' hω]
  exact h ω'

end WUP.GeneralTomography
end
