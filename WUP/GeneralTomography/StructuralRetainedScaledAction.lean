import WUP.GeneralTomography.StructuralRetainedScaledMux

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations Matrix
set_option maxHeartbeats 1500000
variable {M P N q Q : ℕ}

abbrev retainedScaledDecMat (P N Q : ℕ) (hq : M ≤ 2 ^ q) :=
  retainedIndexed q (retainedBankEquiv M P) hq
    (fun i => ((64 * (Q : ℝ))⁻¹ : ℝ) • compAnnih M P N 4096 i)

lemma retainedScaledDec_entry (hq : M ≤ 2^q) (a a' : Fin (2^q)) (b b' : BankBits M P) :
    retainedScaledDecMat P N Q hq (retainedLabel M P q (a',b')) (retainedLabel M P q (a,b)) =
      match retainedDecr M P N q a b with
      | some (c,m) => if a' = a ∧ b' = c then
          (((64 * (Q : ℝ))⁻¹ : ℝ) : ℂ) * (Real.sqrt (4096 * (m : ℝ)) : ℂ)
          else 0
      | none => 0 := by
  simp only [retainedScaledDecMat, retainedIndexed, reindexMat, retainedLabel, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    paddedIndexedBlockDiag, retainedDecr]
  by_cases h : a' = a
  · subst a'
    by_cases ha : a.val < M
    · simp only [ha, ↓reduceDIte, ↓reduceIte, Matrix.smul_apply, Complex.real_smul,
        compAnnih, Matrix.of_apply]
      cases runDecrement M P N b ⟨a.val,ha⟩ with
      | none => simp
      | some v => obtain ⟨c,m⟩ := v; by_cases hc : b' = c <;> simp [hc]
    · simp [ha]
  · simp only [h, ↓reduceIte]
    split <;> simp



lemma retainedScaledCounter_sum (hq : M ≤ 2 ^ q) (u v : ℂ) :
    ((((1/2 : ℝ) : ℂ) * u) • retainedScaledDecMat P N Q hq +
      (((1-1/2 : ℝ) : ℂ) * v) • (retainedScaledDecMat P N Q hq)ᴴ) =
    retainedIndexed q (retainedBankEquiv M P) hq (fun i =>
      ((128 * (Q : ℝ) : ℝ)⁻¹ : ℂ) •
      (u • compAnnih M P N 4096 i + v • compCreate M P N 4096 i)) := by
  ext x y
  obtain ⟨⟨a,b⟩,rfl⟩ := (retainedLabel M P q).surjective x
  obtain ⟨⟨a',b'⟩,rfl⟩ := (retainedLabel M P q).surjective y
  simp only [retainedScaledDecMat, retainedIndexed, reindexMat, retainedLabel, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.conjTranspose_apply, paddedIndexedBlockDiag, smul_eq_mul]
  by_cases h : a = a'
  · subst a'
    by_cases hi : a.val < M
    · simp [hi, compCreate, Matrix.conjTranspose_apply, Complex.real_smul, _root_.mul_inv_rev]
      ring
    · simp [hi]
  · simp [h, Ne.symm h]

/-- The bank scanner still checks levels against N. Only the rotation denominator
changes to Q². The mapped list contains exactly N rotations. -/
lemma retainedScaledBlock (hN : 0 < N) (hQ : N ≤ Q^2) (hq : M ≤ 2^q)
    (π σ : Equiv.Perm (QubitVec (retainedFlagWidth M P N q)))
    (hflag : ∀ a b, ∃ g f,
      π (retainedFlagPack M P N q 0 0 a b) = retainedFlagPack M P N q g f a b ∧
      ((retainedDecr M P N q a b = none ∧ f = 0) ∨
        ∃ (b' : BankBits M P) (k : Fin N), retainedDecr M P N q a b = some (b', k.val + 1) ∧
          f = (fun j => if j = k then 1 else 0) ∧
          σ (retainedFlagPack M P N q g f a b) = retainedFlagPack M P N q 0 0 a b')) :
    let d := retainedFlagWidth M P N q
    let f := retainedScaledWire M P N q Q hN
    let U := liftSubsetMat (retainedTail d) (permMat σ) *
      (retainedMux f (retainedScaledList hQ) * liftSubsetMat (retainedTail d) (permMat π))
    let pack (x : QubitVec (q+(M+P))) := retainedCons d (0,
      splitAddEquiv (retainedFlagWork M P N q) _ (0, splitAddEquiv N _ (0,x)))
    (fun x y => U (pack x) (pack y)) = retainedScaledDecMat P N Q hq := by
  intro d f U pack
  ext x y
  obtain ⟨⟨a',b'⟩,rfl⟩ := (retainedLabel M P q).surjective x
  obtain ⟨⟨a,b⟩,rfl⟩ := (retainedLabel M P q).surjective y
  change (liftSubsetMat (retainedTail d) (permMat σ) *
    (retainedMux f (retainedScaledList hQ) * liftSubsetMat (retainedTail d) (permMat π)))
    (retainedCons d (0,retainedFlagPack M P N q 0 0 a' b'))
    (retainedCons d (0,retainedFlagPack M P N q 0 0 a b)) = _
  rw [retainedMux_first, retainedScaledDec_entry]
  obtain ⟨g,flags,hπ,hcase⟩ := hflag a b
  rw [hπ]
  rcases hcase with ⟨hn,rfl⟩ | ⟨c,k,hs,rfl,hσ⟩
  · rw [hn, retainedScaledMux_zero hN hQ g a b]
    simp [pauliX1Mat]
  · rw [hs, hσ, retainedScaledMux_one hN hQ g a b k]
    simp only [retainedRot_amp, retainedScaledAmp_eq,Fin.val_castLE]
    have hi := retainedFlagPack_zero_inj (N := N) a' a b' c
    by_cases he : a' = a ∧ b' = c
    · rw [ite_eq_left (hi.mpr he), ite_eq_left he]
    · rw [ite_eq_right (mt hi.mp he), ite_eq_right he]

end WUP.GeneralTomography

