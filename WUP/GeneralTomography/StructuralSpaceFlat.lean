import WUP.GeneralTomography.StructuralSpaceH8Slot

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator ComplexOrder
set_option maxHeartbeats 1600000

variable {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
  (e : d ≃ d')

omit [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d'] in
lemma shotFlat0 {A : HermitianMat d ℂ} (h : 0 ≤ A) : 0 ≤ A.reindex e := by
  rw [HermitianMat.zero_le_iff, HermitianMat.mat_reindex]
  exact (HermitianMat.zero_le_iff.mp h).submatrix e.symm

omit [Fintype d] [Fintype d'] in
lemma shotFlat1 {A : HermitianMat d ℂ} (h : A ≤ 1) : A.reindex e ≤ 1 := by
  have h' := (HermitianMat.le_iff.mp h).submatrix e.symm
  rw [HermitianMat.le_iff, HermitianMat.mat_sub, HermitianMat.mat_reindex, HermitianMat.mat_one]
  rw [HermitianMat.mat_sub, HermitianMat.mat_one, Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, Matrix.submatrix_one_equiv] at h'
  exact h'

lemma shotFlatQEQ {C A Q : HermitianMat d ℂ} {j : ℕ}
    (h : Q.mat = (hermPow C j).mat * A.mat * (hermPow C j).mat) :
    (Q.reindex e).mat = (hermPow (C.reindex e) j).mat * (A.reindex e).mat *
      (hermPow (C.reindex e) j).mat := by
  have hp : ∀ n : ℕ, (C.mat ^ n).submatrix e.symm e.symm =
      (C.mat.submatrix e.symm e.symm)^n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, Matrix.submatrix_one_equiv]
    | succ n ih => rw [pow_succ, ← Matrix.submatrix_mul_equiv (e₂ := e.symm), ih, pow_succ]
  rw [HermitianMat.mat_reindex, Matrix.reindex_apply, h]
  change (C.mat ^ j * A.mat * C.mat ^ j).submatrix e.symm e.symm =
    (C.mat.submatrix e.symm e.symm)^j * A.mat.submatrix e.symm e.symm * (C.mat.submatrix e.symm e.symm)^j
  rw [← hp, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

lemma shotFlatC {a : ℕ} (A : Matrix (QubitVec a × d') (QubitVec a × d') ℂ)
    (C : HermitianMat d ℂ) {δ : ℝ}
    (hh : (zeroBlock (reindexMat (Equiv.prodCongr (Equiv.refl _) e) A)).IsHermitian)
    (he : ‖zeroBlock (reindexMat (Equiv.prodCongr (Equiv.refl _) e) A) - C.mat‖ ≤ δ) :
    (zeroBlock A).IsHermitian ∧ ‖zeroBlock A - (C.reindex e).mat‖ ≤ δ := by
  let T := zeroBlock (reindexMat (Equiv.prodCongr (Equiv.refl _) e) A)
  have ht : reindexMat e.symm T = zeroBlock A := by
    ext x y
    change A (0, e (e.symm x)) (0, e (e.symm y)) = A (0,x) (0,y)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [← ht]
  exact ⟨hh.submatrix e.symm, (reindexMat_l2_opNorm_le e.symm (T - C.mat)).trans he⟩

omit [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d'] in
lemma shotFlatE {M q : ℕ} (hq : M ≤ 2 ^ q) (E : Fin M → HermitianMat d ℂ)
    (A : Matrix (Fin (2 ^ q) × d') (Fin (2 ^ q) × d') ℂ)
    (h : reindexMat (Equiv.prodCongr (Equiv.refl _) e) A =
      paddedIndexedBlockDiag M hq (fun i => (E i).mat) 0) :
    A = paddedIndexedBlockDiag M hq (fun i => ((E i).reindex e).mat) 0 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  have h' := congrFun₂ h (i,e.symm x) (j,e.symm y)
  simpa only [reindexMat, paddedIndexedBlockDiag, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    Equiv.apply_symm_apply, HermitianMat.mat_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.zero_apply] using h'

lemma shotWorkPoly {R : ℝ} {D L M k d H p : ℕ} (hR : 1024 ≤ R)
    (hL : (L:ℝ) ≤ R) (hM : (M:ℝ) ≤ R) (hk : (k:ℝ) ≤ R) (hd : (d:ℝ) ≤ R)
    (hH : (H:ℝ) ≤ R^D + d) (hp : (p:ℝ) ≤ R) :
    (((L*(M*(Nat.clog 2 k + 4) + 4*k) + H : ℕ) : ℝ) + ((M*L*p+1:ℕ):ℝ)) ≤ R^(D+4) := by
  have hR1 : 1 ≤ R := by linarith
  have hR0 := zero_le_one.trans hR1
  have hc : (Nat.clog 2 k:ℝ) ≤ R := by
    refine le_trans ?_ hk
    exact_mod_cast (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := k)).le)
  push_cast
  calc
    _ ≤ R*(R*(R+4) + 4*R) + (R^D + R) + (R*R*R+1) := by
      have hh := hH.trans (add_le_add le_rfl hd)
      gcongr
    _ ≤ R^D * R^4 := by
      have hD := one_le_pow₀ hR1 (n := D)
      have h2 : R ≤ R^2 := by nlinarith
      have h3 : R^2 ≤ R^3 := by nlinarith
      have h4 : 1024*R^3 ≤ R^4 := by
        rw [pow_succ R 3, mul_comm]
        gcongr
      nlinarith only [h2,h3,h4,hR1,mul_le_mul_of_nonneg_left hD
        (show 0 ≤ R^4 - 1 by linarith)]
    _ = _ := (pow_add _ _ _).symm

end WUP.GeneralTomography
