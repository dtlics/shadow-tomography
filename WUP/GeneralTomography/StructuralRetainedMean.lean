import WUP.GeneralTomography.StructuralRetainedBE
import WUP.GeneralTomography.StructuralFreshH5Core

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

variable {a b d q G : ℕ} {δ : ℝ} {U : Matrix (QubitVec d) (QubitVec d) ℂ}

lemma RetainedCtrl.conjWord (h : RetainedCtrl G δ U) (w : List (CliffordTGate d)) :
    RetainedCtrl (G + w.length + w.length) δ
      ((evalCliffordTWord w)ᴴ * U * evalCliffordTWord w) where
  unitary := by
    have hw := evalCliffordTWord_mem_unitary w
    have ha := evalCliffordTWord_mem_unitary (adjointCliffordTWord w)
    rw [evalCliffordTWord_adjoint] at ha
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ ha h.unitary) hw
  word := by
    intro N c e hd
    obtain ⟨v,hv,φ,hp⟩ := h.word c e hd
    let s := embedCliffordTWord e w
    refine ⟨(adjointCliffordTWord s ++ v) ++ s, ?_, (0 + φ) + 0, ?_⟩
    · simp only [List.length_append, adjointCliffordTWord_length, s, embedCliffordTWord_length]
      omega
    rw [← ctrlEmbeddedMat_conj_liftSubset c e hd (evalCliffordTWord_mem_unitary w),
      ← evalCliffordTWord_embed]
    apply (phase_word_mul_sub_le _ _ _ _ (evalCliffordTWord_mem_unitary s)).trans
    have h₁ := phase_word_mul_sub_le (adjointCliffordTWord s) v 0 φ
      (U₁ := (evalCliffordTWord s)ᴴ) (ctrlEmbeddedMat_mem_unitary c e hd h.unitary)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, sub_self,
      norm_zero, evalCliffordTWord_adjoint, zero_add] at h₁
    simpa [s] using (h₁.trans hp)

lemma retained_lift_right_apply (x y : QubitVec a) (v w : QubitVec d) :
    liftSubsetMat (retainedRight a d) U (splitAddEquiv a d (x,v)) (splitAddEquiv a d (y,w)) =
      if x = y then U v w else 0 := by
  unfold liftSubsetMat
  apply if_congr
  · exact retainedOut_right x y v w
  · change U (splitAddEquiv a d (x,v) ∘ retainedRight a d) (splitAddEquiv a d (y,w) ∘ retainedRight a d) = _
    rw [retained_right_comp, retained_right_comp]
  · rfl

lemma RetainedBE.conjWord (h : RetainedBE a G δ U) (w : List (CliffordTGate d)) :
    RetainedBE a (G + w.length + w.length) δ
      ((evalCliffordTWord w)ᴴ * U * evalCliffordTWord w) := by
  obtain ⟨W,hW,hz⟩ := h
  have hc := hW.conjWord (embedCliffordTWord (retainedRight a d) w)
  rw [embedCliffordTWord_length, evalCliffordTWord_embed, liftSubsetMat_conjTranspose] at hc
  refine ⟨_,hc,?_⟩
  intro x y
  have he (f : QubitVec (a+d) → ℂ) :
      ∑ i, f i = ∑ u, ∑ v, f (splitAddEquiv a d (u,v)) := by
    rw [← Equiv.sum_comp (splitAddEquiv a d), Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, he, retained_lift_right_apply]
  simp [ite_mul, mul_ite, hz]

lemma retained_had_apply (i : QubitVec q) (x y : QubitVec d) :
    evalCliffordTWord (hadamardLayerWord (retainedLeft q d))
      (splitAddEquiv q d (i,x)) (splitAddEquiv q d (0,y)) =
      if x = y then (((Real.sqrt ((2 ^ q : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
  rw [evalCliffordTWord_hadamardLayer _ (retainedLeft q d).injective]
  apply if_congr
  · exact retainedOut_left i 0 x y
  · have h (r : Fin q) : splitAddEquiv q d (0,y) (retainedLeft q d r) = 0 :=
      retained_split_left _ _ _
    simp [h]
  · rfl

lemma RetainedBE.mean {A : Matrix (QubitVec (q+d)) (QubitVec (q+d)) ℂ}
    (h : RetainedBE a G δ A) :
    RetainedBE (a+q) (G+q+q) δ
      (fun x y : QubitVec d => (2 ^ q : ℂ)⁻¹ *
        ∑ i : QubitVec q, ∑ j : QubitVec q,
          A (splitAddEquiv q d (i,x)) (splitAddEquiv q d (j,y))) := by
  have hc := (h.conjWord (hadamardLayerWord (retainedLeft q d))).drop
  rw [hadamardLayerWord_length] at hc
  convert hc using 1
  apply Iff.of_eq
  congr 1
  ext x y
  have he (f : QubitVec (q+d) → ℂ) :
      ∑ i, f i = ∑ u, ∑ v, f (splitAddEquiv q d (u,v)) := by
    rw [← Equiv.sum_comp (splitAddEquiv q d), Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, he, Matrix.conjTranspose_apply, retained_had_apply]
  simp [ite_mul, mul_ite, apply_ite (starRingEnd ℂ)]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hs : (Real.sqrt (2 ^ q) : ℂ) ^ 2 = 2 ^ q := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ q)
  rw [← hs, ← inv_pow]
  ring

variable {M : ℕ} {X : Type} (e : X ≃ QubitVec d) (hq : M ≤ 2 ^ q)
    (A : Fin M → Matrix X X ℂ)

lemma retainedIndexed_apply (i j : QubitVec q) (x y : QubitVec d) :
    retainedIndexed q e hq A (splitAddEquiv q d (i,x)) (splitAddEquiv q d (j,y)) =
      if i = j then if h : (qubitVecEquivFin q i).val < M then
        A ⟨_,h⟩ (e.symm x) (e.symm y) else 0 else 0 := by
  simp [retainedIndexed, reindexMat, paddedIndexedBlockDiag]

lemma RetainedBE.meanIndexed [Fintype X] (h : RetainedBE a G δ (retainedIndexed q e hq A)) :
    RetainedBE (a+q) (G+q+q) δ
      ((2 ^ q : ℂ)⁻¹ • reindexMat e.symm (∑ i, A i)) := by
  convert h.mean using 1
  apply Iff.of_eq
  congr 1
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul, reindexMat, Matrix.sum_apply, retainedIndexed_apply,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  rw [← Equiv.sum_comp (qubitVecEquivFin q).symm]
  simp only [Equiv.apply_symm_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k => if hk : k < M then A ⟨k,hk⟩ (e.symm x) (e.symm y) else 0)]
  rw [← Finset.sum_subset (Finset.range_mono hq) (fun k _ hk => by
    simp [show ¬ k < M from fun h => hk (Finset.mem_range.mpr h)]), ← Fin.sum_univ_eq_sum_range]
  simp


open scoped Kronecker
variable {Y : Type} (f : Y ≃ QubitVec b)

def retainedPair (e : X ≃ QubitVec d) (f : Y ≃ QubitVec b) : X × Y ≃ QubitVec (d+b) :=
  (Equiv.prodCongr e f).trans (splitAddEquiv d b)

lemma retainedIndexed_lift (l : Fin d ↪ Fin b) (B : Fin M → Matrix Y Y ℂ)
    (hl : ∀ i, liftSubsetMat l (reindexMat e.symm (A i)) = reindexMat f.symm (B i)) :
    liftSubsetMat (retainedSumEmb (Function.Embedding.refl _) l) (retainedIndexed q e hq A) =
      retainedIndexed q f hq B := by
  ext x y
  obtain ⟨⟨i,u⟩,rfl⟩ := (splitAddEquiv q b).surjective x
  obtain ⟨⟨j,v⟩,rfl⟩ := (splitAddEquiv q b).surjective y
  have hout := (retainedOut_sum (Function.Embedding.refl _) l i j u v).trans
    (and_iff_right (retainedOut_refl i j))
  simp only [liftSubsetMat, retained_split_restrict, retained_refl_comp, retainedIndexed_apply]
  by_cases hi : i = j
  · subst j
    simp only [↓reduceIte]
    by_cases hk : (qubitVecEquivFin q i).val < M
    · simp only [dite_eq_left hk]
      have hr := congrFun (congrFun (hl ⟨_,hk⟩) u) v
      refine Eq.trans ?_ hr
      exact if_congr hout rfl rfl
    · simp only [dite_eq_right hk, ite_self]
  · simp [hi]

lemma retained_lift_left_apply (x y : QubitVec a) (v w : QubitVec d)
    (T : Matrix (QubitVec a) (QubitVec a) ℂ) :
    liftSubsetMat (retainedLeft a d) T (splitAddEquiv a d (x,v)) (splitAddEquiv a d (y,w)) =
      if v = w then T x y else 0 := by
  unfold liftSubsetMat
  apply if_congr
  · exact retainedOut_left x y v w
  · change T (splitAddEquiv a d (x,v) ∘ retainedLeft a d)
      (splitAddEquiv a d (y,w) ∘ retainedLeft a d) = _
    rw [retained_left_comp, retained_left_comp]
  · rfl

lemma RetainedBE.tensorLeft [DecidableEq Y] (h : RetainedBE a G δ (retainedIndexed q e hq A)) :
    RetainedBE a G δ (retainedIndexed q (retainedPair e f) hq
      (fun i => A i ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  rw [← retainedIndexed_lift e hq A _ (retainedLeft d b)]
  · exact h.lift _
  intro i
  ext x y
  obtain ⟨⟨u,v⟩,rfl⟩ := (splitAddEquiv d b).surjective x
  obtain ⟨⟨s,t⟩,rfl⟩ := (splitAddEquiv d b).surjective y
  rw [retained_lift_left_apply]
  simp [reindexMat, retainedPair, Matrix.one_apply]

lemma RetainedBE.tensorRight [DecidableEq Y] (h : RetainedBE a G δ (retainedIndexed q e hq A)) :
    RetainedBE a G δ (retainedIndexed q (retainedPair f e) hq
      (fun i => (1 : Matrix Y Y ℂ) ⊗ₖ A i)) := by
  rw [← retainedIndexed_lift e hq A _ (retainedRight b d)]
  · exact h.lift _
  intro i
  ext x y
  obtain ⟨⟨u,v⟩,rfl⟩ := (splitAddEquiv b d).surjective x
  obtain ⟨⟨s,t⟩,rfl⟩ := (splitAddEquiv b d).surjective y
  rw [retained_lift_right_apply]
  simp [reindexMat, retainedPair, Matrix.one_apply]




lemma retainedIndexed_lin (B : Fin M → Matrix X X ℂ) (u v : ℂ) :
    u • retainedIndexed q e hq A + v • retainedIndexed q e hq B =
      retainedIndexed q e hq (fun i => u • A i + v • B i) := by
  ext x y
  obtain ⟨⟨i,s⟩,rfl⟩ := (splitAddEquiv q d).surjective x
  obtain ⟨⟨j,t⟩,rfl⟩ := (splitAddEquiv q d).surjective y
  simp only [Matrix.add_apply, Matrix.smul_apply, retainedIndexed_apply]
  split_ifs <;> simp

lemma retainedIndexed_mul [Fintype X] (B : Fin M → Matrix X X ℂ) :
    retainedIndexed q e hq A * retainedIndexed q e hq B =
      retainedIndexed q e hq (fun i => A i * B i) := by
  ext x y
  obtain ⟨⟨i,s⟩,rfl⟩ := (splitAddEquiv q d).surjective x
  obtain ⟨⟨j,t⟩,rfl⟩ := (splitAddEquiv q d).surjective y
  rw [Matrix.mul_apply, ← Equiv.sum_comp (splitAddEquiv q d), Fintype.sum_prod_type]
  simp only [retainedIndexed_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst j
      simp only [↓reduceIte]
      split_ifs
      · rw [Matrix.mul_apply, ← Equiv.sum_comp e.symm]
      · simp
    · simp [hij]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp


