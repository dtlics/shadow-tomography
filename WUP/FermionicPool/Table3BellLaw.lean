import WUP.FermionicPool.Table3ShotsBase

namespace WUP.FermionicPool
open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

private lemma bellRaw_probability {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (pBits : ℕ) (ρ : MState (QubitVec n)) (a b : H.ι) (x : QubitVec (2 * n)) : ((compiledShiftedBellRawPOVM H i hi pBits).measure (ρ ⊗ᴹ^ 2)
            (Fintype.equivFin ((H.ι × H.ι) × QubitVec (2 * n)) ((a, b), x)) : ℝ) =
          ((dyadicRoundDist (H.indexTermDist i hi) pBits a : ℝ) *
            (dyadicRoundDist (H.indexTermDist i hi) pBits b : ℝ)) *
          ((directUnitaryPOVM (evalCliffordTWord (pureCliffordBellWord H a b))
            (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec (2 * n)))).measure
            ((ρ ⊗ᴹ ρ).relabel (splitTwoCopiesEquiv n)) x : ℝ) := by
    classical
    let eSplit := splitTwoCopiesEquiv n
    let j := Fintype.equivFin ((H.ι × H.ι) × QubitVec (2 * n)) ((a, b), x)
    let wTot := pureCliffordBellWord H a b
    -- Reindex `(ρ ⊗ᴹ^ 2).m` to `((ρ ⊗ᴹ ρ).relabel eSplit).m`
    have h2m : (ρ ⊗ᴹ^ 2).m = (ρ ⊗ᴹ ρ).m.submatrix (equivFin2 (QubitVec n)) (equivFin2 (QubitVec n)) := by
      ext f g; simp [MState.npow, MState.piProd, Matrix.piProd, MState.prod, Fin.prod_univ_two, equivFin2]; rfl
    change RCLike.re (((compiledShiftedBellRawPOVM H i hi pBits).mats j).mat * (ρ ⊗ᴹ^ 2).m).trace = _
    simp only [compiledShiftedBellRawPOVM, j, Equiv.symm_apply_apply]
    rw [HermitianMat.mat_smul, Matrix.smul_mul, Matrix.trace_smul]
    simp only [Complex.real_smul, RCLike.re_to_complex, Complex.re_ofReal_mul]
    congr 1
    rw [h2m]
    have hsub_mul : ∀ {α β : Type} [Fintype α] [Fintype β] (eqv : α ≃ β) (A B : Matrix β β ℂ),
        (A.submatrix eqv eqv * B.submatrix eqv eqv) = (A * B).submatrix eqv eqv := fun eqv A B => by
      ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp eqv (fun k => A (eqv i) k * B k (eqv j))
    have hsub_tr : ∀ {α β : Type} [Fintype α] [Fintype β] (eqv : α ≃ β) (A : Matrix β β ℂ),
        (A.submatrix eqv eqv).trace = A.trace := fun eqv A => by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp eqv (fun k => A k k)
    have hsub_conj : ∀ {α β : Type} [Fintype α] [Fintype β] (eqv : α ≃ β) (A : Matrix β β ℂ),
        (A.submatrix eqv eqv)ᴴ = Aᴴ.submatrix eqv eqv := fun _ _ => rfl
    have htr1 :
        (((reindexHerm (equivFin2 (QubitVec n))
            (uConjHerm ((evalCliffordTWord wTot).submatrix eSplit.symm eSplit.symm)
              (reindexHerm eSplit.symm ((stdBasisPOVM (QubitVec (2 * n))).mats x))
              (reindexHerm_nonneg eSplit.symm ((stdBasisPOVM (QubitVec (2 * n))).nonneg x)))).mat) *
          (ρ ⊗ᴹ ρ).m.submatrix (equivFin2 (QubitVec n)) (equivFin2 (QubitVec n))).trace =
        (((evalCliffordTWord wTot)ᴴ * ((stdBasisPOVM (QubitVec (2 * n))).mats x).mat *
          evalCliffordTWord wTot) * ((ρ ⊗ᴹ ρ).relabel eSplit).m).trace := by
      have hmat_eq : (reindexHerm (equivFin2 (QubitVec n))
            (uConjHerm ((evalCliffordTWord wTot).submatrix eSplit.symm eSplit.symm)
              (reindexHerm eSplit.symm ((stdBasisPOVM (QubitVec (2 * n))).mats x))
              (reindexHerm_nonneg eSplit.symm ((stdBasisPOVM (QubitVec (2 * n))).nonneg x)))).mat =
          (((evalCliffordTWord wTot)ᴴ * ((stdBasisPOVM (QubitVec (2 * n))).mats x).mat *
            evalCliffordTWord wTot).submatrix eSplit.symm eSplit.symm).submatrix
            (equivFin2 (QubitVec n)) (equivFin2 (QubitVec n)) := by
        change (((evalCliffordTWord wTot).submatrix eSplit.symm eSplit.symm)ᴴ *
            (((stdBasisPOVM (QubitVec (2 * n))).mats x).mat.submatrix eSplit.symm eSplit.symm) *
            ((evalCliffordTWord wTot).submatrix eSplit.symm eSplit.symm)).submatrix
            (equivFin2 (QubitVec n)) (equivFin2 (QubitVec n)) = _
        rw [hsub_conj, hsub_mul, hsub_mul]
      rw [hmat_eq, hsub_mul, hsub_tr, ← hsub_tr eSplit, ← hsub_mul eSplit]
      congr 1
      ext u v
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, MState.relabel_m, Equiv.symm_apply_apply]
    change Complex.re _ = _
    exact congrArg Complex.re htr1

theorem bellLaw_expect {n m : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (L : Fin m → Finset (Fin (2 * n))) (pBits : ℕ)
    (ρ : MState (QubitVec n)) (g : Fin (Fintype.card ((H.ι × H.ι) × (Fin m → Bool))) → ℝ) :
      let D := Fintype.card H.ι
      let eι := Fintype.equivFin H.ι
      let qD := ProbDistribution.congr eι (H.indexTermDist i hi)
      let qVal : Fin D → Fin D → ℝ := fun aFin bFin =>
        probExpect
          ((directUnitaryPOVM (evalCliffordTWord (pureCliffordBellWord H (eι.symm aFin) (eι.symm bFin)))
            (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec (2 * n)))).measure
            ((ρ ⊗ᴹ ρ).relabel (splitTwoCopiesEquiv n)))
          (fun x => g (Fintype.equivFin ((H.ι × H.ι) × (Fin m → Bool))
            ((eι.symm aFin, eι.symm bFin), bellMajoranaReadout L x)))
      probExpect (WUP.GeneralTomography.roundCumProbDist qD pBits) (fun aFin =>
        probExpect (WUP.GeneralTomography.roundCumProbDist qD pBits) (fun bFin => qVal aFin bFin)) =
        probExpect (probMap (compiledShiftedBellDecode H L)
          ((compiledShiftedBellRawPOVM H i hi pBits).measure (ρ ⊗ᴹ^ 2))) g := by
      intro D eι qD qVal
      rw [probExpect_map]
      simp only [qVal, probExpect]
      rw [← Equiv.sum_comp (Fintype.equivFin ((H.ι × H.ι) × QubitVec (2 * n))),
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [← Equiv.sum_comp eι]
      refine Finset.sum_congr rfl fun a _ => ?_
      try dsimp only
      rw [← Equiv.sum_comp eι, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      try dsimp only
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hdpA : (WUP.GeneralTomography.roundCumProbDist qD pBits (eι a) : ℝ) =
          (dyadicRoundDist (H.indexTermDist i hi) pBits a : ℝ) := by
        simpa [eι, qD] using dyadicRoundDist_fin_eq (H.indexTermDist i hi) pBits (eι a)
      have hdpB : (WUP.GeneralTomography.roundCumProbDist qD pBits (eι b) : ℝ) =
          (dyadicRoundDist (H.indexTermDist i hi) pBits b : ℝ) := by
        simpa [eι, qD] using dyadicRoundDist_fin_eq (H.indexTermDist i hi) pBits (eι b)
      have hraw := bellRaw_probability H i hi pBits ρ a b x
      have hdec : compiledShiftedBellDecode H L
            (Fintype.equivFin ((H.ι × H.ι) × QubitVec (2 * n)) ((a, b), x)) =
          Fintype.equivFin ((H.ι × H.ι) × (Fin m → Bool)) ((a, b), bellMajoranaReadout L x) := by
        simp [compiledShiftedBellDecode]
      try dsimp only
      rw [hdpA, hdpB, hraw, hdec, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; ring

end WUP.FermionicPool
