import WUP.GeneralTomography.StructuralRetainedLCU
import WUP.GeneralTomography.StructuralRetainedDec

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations Matrix
set_option maxHeartbeats 1500000
variable {M P N q : ℕ}

lemma retainedCounter_sum (hq : M ≤ 2 ^ q) (u v : ℂ) :
    ((((1/2 : ℝ) : ℂ) * u) • retainedDecMat P N hq +
      (((1-1/2 : ℝ) : ℂ) * v) • (retainedDecMat P N hq)ᴴ) =
    retainedIndexed q (retainedBankEquiv M P) hq (fun i =>
      ((2 * Real.sqrt (4096 * (N : ℝ)) : ℝ)⁻¹ : ℂ) •
      (u • compAnnih M P N 4096 i + v • compCreate M P N 4096 i)) := by
  ext x y
  obtain ⟨⟨a,b⟩,rfl⟩ := (retainedLabel M P q).surjective x
  obtain ⟨⟨a',b'⟩,rfl⟩ := (retainedLabel M P q).surjective y
  simp only [retainedDecMat, retainedIndexed, reindexMat, retainedLabel, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.conjTranspose_apply, paddedIndexedBlockDiag, smul_eq_mul]
  by_cases h : a = a'
  · subst a'
    by_cases hi : a.val < M
    · simp [hi, compCreate, Matrix.conjTranspose_apply, Complex.real_smul, _root_.mul_inv_rev]
      ring
    · simp [hi]
  · simp [h, Ne.symm h]

theorem retainedCounterZ (fsk : FiniteSynthSpec) (p : ℕ) (hp : 1 ≤ p)
    (_hN : 0 < N) (hq : M ≤ 2^q) (flag : RetainedFlag M P N q) :
    RetainedBE (retainedCounterAnc M P N q) (retainedCounterCost fsk p M P N q)
      (retainedCounterErr p M P N q)
      (retainedIndexed q (retainedBankEquiv M P) hq (fun i =>
        ((2 * Real.sqrt (4096 * (N : ℝ)) : ℝ)⁻¹ : ℂ) • compZ M P N 4096 i)) := by
  have hd := retainedCounterDec fsk p hp hq flag
  have h := hd.lcu hd.adjoint fsk p hp (1/2) (by norm_num) (by norm_num)
    1 1 norm_one norm_one
  rw [retainedCounter_sum] at h
  simpa only [one_smul, compZ, retainedCounterAnc, retainedCounterCost, retainedCounterErr] using h

theorem retainedCounterY (fsk : FiniteSynthSpec) (p : ℕ) (hp : 1 ≤ p)
    (_hN : 0 < N) (hq : M ≤ 2^q) (flag : RetainedFlag M P N q) :
    RetainedBE (retainedCounterAnc M P N q) (retainedCounterCost fsk p M P N q)
      (retainedCounterErr p M P N q)
      (retainedIndexed q (retainedBankEquiv M P) hq (fun i =>
        ((2 * Real.sqrt (4096 * (N : ℝ)) : ℝ)⁻¹ : ℂ) • compY M P N 4096 i)) := by
  have hd := retainedCounterDec fsk p hp hq flag
  have h := hd.lcu hd.adjoint fsk p hp (1/2) (by norm_num) (by norm_num)
    Complex.I (-Complex.I) Complex.norm_I (by simp)
  rw [retainedCounter_sum] at h
  simpa only [neg_smul, compY, smul_add, smul_neg, sub_eq_add_neg,
    retainedCounterAnc, retainedCounterCost, retainedCounterErr] using h

end WUP.GeneralTomography


