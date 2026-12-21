import WUP.GeneralTomography.StructuralRetainedControl
import WUP.GeneralTomography.StructuralRetainedMean
import WUP.GeneralTomography.StructuralRetainedSelector

/-! Exact binary averaging with shared workspace. -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations Matrix
open scoped Matrix.Norms.L2Operator

variable {a d G : ℕ} {A B : Matrix (QubitVec d) (QubitVec d) ℂ}

private lemma flip_cons (b : Qubit) (x : QubitVec d) :
    flipBitEquiv (retainedHead d) (retainedCons d (b,x)) =
      retainedCons d (1-b,x) := by
  funext i
  rcases retainedHead_or_tail i with rfl | ⟨k,rfl⟩
  · simp [flipBitEquiv]
  · simp [flipBitEquiv, (retainedHead_ne_tail k).symm]

private lemma half_entry (U V : Matrix (QubitVec d) (QubitVec d) ℂ) (x y : QubitVec d) :
    let X := evalCliffordTWord (pauliXWord (retainedHead d))
    (∑ i : QubitVec 1, ∑ j : QubitVec 1,
      (retainedSelect U * (Xᴴ * retainedSelect V * X))
      (splitAddEquiv 1 d (i,x)) (splitAddEquiv 1 d (j,y))) = U x y + V x y := by
  intro X
  rw [← Equiv.sum_comp retainedOne]
  simp_rw [← Equiv.sum_comp retainedOne]
  change (∑ i : Qubit, ∑ j : Qubit,
      (retainedSelect U * (Xᴴ * retainedSelect V * X))
      (retainedCons d (i,x)) (retainedCons d (j,y))) = _
  simp only [X, evalCliffordTWord_pauliX, Fin.sum_univ_two, retainedCons_mul
    (retainedSelect U), permMat_conj_apply, flip_cons]
  simp only [retainedSelect, retainedCons_ctrl]
  simp [Matrix.one_apply, mul_ite, ite_mul, add_comm]

lemma RetainedBE.half (hA : RetainedBE a G 0 A) (hB : RetainedBE a G 0 B) :
    RetainedBE (a+3) (4*G+1000) 0 ((2:ℝ)⁻¹ • (A+B)) := by
  obtain ⟨U,hU,hu⟩ := hA
  obtain ⟨V,hV,hv⟩ := hB
  have h := ((RetainedBE.of_ctrl hU).control.mul
    ((RetainedBE.of_ctrl hV).control.conjWord (pauliXWord (retainedHead (a+d))))).mean.drop
  rw [pauliXWord_length, mul_zero, add_zero (0:ℝ), show 1+0+(1+0)+1+a = a+3 by omega] at h
  obtain ⟨W,hW,hw⟩ := h
  refine ⟨W, ⟨hW.unitary, ?_⟩, ?_⟩
  · intro N c e hd
    obtain ⟨w,hl,hφ⟩ := hW.word c e hd
    exact ⟨w, by omega, hφ⟩
  · intro x y
    refine (hw x y).trans ?_
    refine (congrArg (fun z : ℂ => (2 ^ 1 : ℂ)⁻¹ * z)
      (half_entry U V (splitAddEquiv a d (0,x)) (splitAddEquiv a d (0,y)))).trans ?_
    rw [hu, hv]
    simp [Matrix.smul_apply, Complex.real_smul, mul_add]


private lemma ctrl_flip_exact (i : Fin d) :
    RetainedCtrl 100 0 (permMat (flipBitEquiv i)) where
  unitary := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, permMat_conjTranspose,
      permMat_mul, Equiv.self_trans_symm, permMat_one]
  word := by
    intro N c e hd
    refine ⟨[.CNOT c (e i) (hd i)], by simp, 0, ?_⟩
    have hl : liftSubsetMat e (permMat (flipBitEquiv i)) =
        permMat (flipBitEquiv (e i)) := by
      rw [← evalCliffordTWord_pauliX, ← evalCliffordTWord_embed, ← evalCliffordTWord_pauliX]
      rfl
    have he : cnotQubitGate c (e i) = ctrlEmbeddedMat c e (permMat (flipBitEquiv i)) := by
      rw [cnotQubitGate_eq_permMat c (e i) (hd i)]
      ext x y
      simp only [ctrlEmbeddedMat, hl, permMat]
      by_cases hy : y c = 1
      · have hf : cnotEquiv c (e i) (hd i) y = flipBitEquiv (e i) y := by
          funext j
          by_cases h : j = e i <;> simp [cnotEquiv, flipBitEquiv, h, hy]
        rw [hf]
        by_cases hx : x c = 1
        · simp [hx, hy]
        · have hn : x ≠ flipBitEquiv (e i) y := by
            intro h
            apply hx
            simpa [flipBitEquiv, hd i, hy] using congrFun h c
          have hn' : x ≠ y := fun h => hx (h ▸ hy)
          simp [hx,hn,hn']
      · have hf : cnotEquiv c (e i) (hd i) y = y := by
          funext j
          by_cases h : j = e i <;> simp [cnotEquiv, h, hy]
        simp [hy, hf]
    simp [evalCliffordTWord, evalCliffordTGate, he]

lemma RetainedBE.zero : RetainedBE (a+1) 100 0
    (0 : Matrix (QubitVec d) (QubitVec d) ℂ) := by
  let i := Fin.castAdd d (Fin.last a)
  refine ⟨_,ctrl_flip_exact i, ?_⟩
  intro x y
  have hn : splitAddEquiv (a+1) d (0,x) ≠ flipBitEquiv i (splitAddEquiv (a+1) d (0,y)) := by
    intro h
    have hh := congrFun h i
    simp [flipBitEquiv, i, retained_split_left] at hh
  simp [permMat, hn]

end WUP.GeneralTomography



