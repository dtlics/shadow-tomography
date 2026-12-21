import WUP.GeneralTomography.StructuralFiniteRetainedHalf
import WUP.GeneralTomography.StructuralRetainedLayout

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
set_option maxHeartbeats 2000000

variable {p bw : ℕ}
section
variable {B M q d D a G : ℕ} {X : Type} [DecidableEq X]
    {e : X ≃ QubitVec d} {hq : M ≤ 2^q}

private def finiteRBSlot (w : Fin B × Fin d ≃ Fin D) (k : Fin B) : Fin d ↪ Fin D :=
  ⟨fun j => w (k,j), fun _ _ h => (Prod.mk.inj (w.injective h)).2⟩

omit [DecidableEq X] in
private lemma finiteRBOut (w : Fin B × Fin d ≃ Fin D)
    (f : (Fin B → X) ≃ QubitVec D) (hw : ∀ x k j, f x (w (k,j)) = e (x k) j)
    (k : Fin B) (x y : Fin B → X) :
    retainedOut (finiteRBSlot w k) (f x) (f y) ↔ ∀ i, i ≠ k → x i = y i := by
  constructor
  · intro h i hi
    apply e.injective
    funext j
    rw [← hw, ← hw]
    exact h _ (by
      rintro ⟨t,ht⟩
      exact hi (Prod.mk.inj (w.injective ht)).1.symm)
  · intro h r hr
    obtain ⟨⟨i,j⟩,rfl⟩ := w.surjective r
    rw [hw, hw, h i (by rintro rfl; exact hr ⟨j,rfl⟩)]

private lemma finiteRBLift {E : Fin M → Matrix X X ℂ}
    (hE : FiniteRetainedBE p bw a G 0 (retainedIndexed q e hq E))
    (w : Fin B × Fin d ≃ Fin D) (f : (Fin B → X) ≃ QubitVec D)
    (hw : ∀ x k j, f x (w (k,j)) = e (x k) j) (k : Fin B) :
    FiniteRetainedBE p bw a G 0 (retainedIndexed q f hq (fun i => regOp k (E i))) := by
  have he : liftSubsetMat (retainedSumEmb (Function.Embedding.refl (Fin q)) (finiteRBSlot w k))
      (retainedIndexed q e hq E) = retainedIndexed q f hq (fun i => regOp k (E i)) := by
    ext u v
    obtain ⟨⟨i,x⟩,rfl⟩ := (splitAddEquiv q D).surjective u
    obtain ⟨⟨j,y⟩,rfl⟩ := (splitAddEquiv q D).surjective v
    obtain ⟨x,rfl⟩ := f.surjective x
    obtain ⟨y,rfl⟩ := f.surjective y
    have hc (x) : f x ∘ finiteRBSlot w k = e (x k) := funext (hw x k)
    simp only [liftSubsetMat, retainedOut_iff, retainedOut_sum, retainedOut_refl,
      true_and, finiteRBOut w f hw, retained_split_restrict, retained_refl_comp, hc,
      retainedIndexed, reindexMat, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
      Equiv.symm_apply_apply, paddedIndexedBlockDiag, Matrix.zero_apply, regOp_apply]
    split_ifs <;> rfl
  rw [← he]
  exact hE.lift _

omit [DecidableEq X] in
private lemma finiteRBLinear (A : Fin B → Fin M → Matrix X X ℂ) (c : ℝ) :
    c • ∑ k, retainedIndexed q e hq (A k) =
      retainedIndexed q e hq (fun i => c • ∑ k, A k i) := by
  ext u v
  simp only [Matrix.smul_apply, Matrix.sum_apply, retainedIndexed, reindexMat,
    paddedIndexedBlockDiag, Matrix.zero_apply, Finset.sum_ite_irrel, Finset.sum_const_zero]
  split_ifs <;> simp

end

section
variable {a G H d : ℕ} {A : Matrix (QubitVec d) (QubitVec d) ℂ}

private lemma finiteRBWeaken (h : FiniteRetainedBE p bw a G 0 A) (hle : G ≤ H) : FiniteRetainedBE p bw a H 0 A := by
  exact h.mono hle le_rfl

private lemma finiteRBPad (h : FiniteRetainedBE p bw a G 0 A) : FiniteRetainedBE p bw (a+1) G 0 A := by
  have h' := (h.lift (retainedRight 1 d)).drop
  have he (x : QubitVec d) :
      (fun i => splitAddEquiv 1 d (0,x) (retainedRight 1 d i)) = x := retained_right_comp 0 x
  simpa only [liftSubsetMat, retainedOut_iff, retainedOut_right, he, ite_true] using h'

private lemma finiteRBRange (q : ℕ)
    (A : ℕ → Matrix (QubitVec d) (QubitVec d) ℂ) (hA : ∀ i, FiniteRetainedBE p bw a (G+1000) 0 (A i)) :
    FiniteRetainedBE p bw (a+3*q) (8^q*(G+1000)) 0 (((2:ℝ)^q)⁻¹ • ∑ i ∈ Finset.range (2^q), A i) := by
  induction q generalizing A with
  | zero => simpa using hA 0
  | succ q ih =>
    have h := FiniteRetainedBE.half (ih A hA) (ih (fun i => A (2^q+i)) (fun i => hA _))
    rw [← smul_add, smul_smul, ← mul_inv, ← pow_succ', ← Finset.sum_range_add,
      ← Nat.mul_two, ← pow_succ, show a+3*q+3 = a+3*(q+1) by omega] at h
    apply finiteRBWeaken h
    have hmin : 1 ≤ 8 ^ q := one_le_pow₀ (by norm_num)
    rw [pow_succ, mul_comm (8^q) 8, mul_assoc 8]
    have hmin' : 1000 ≤ 8 ^ q * (G+1000) :=
      le_trans (by omega : 1000 ≤ G+1000) (Nat.le_mul_of_pos_left _ hmin)
    omega

private lemma finiteRBMean {B : ℕ}
    (A : Fin B → Matrix (QubitVec d) (QubitVec d) ℂ)
    (hA : ∀ i, FiniteRetainedBE p bw a G 0 (A i)) :
    let q := Nat.clog 2 B
    FiniteRetainedBE p bw (a+1+3*q) (8^q*(G+1000)) 0 (((2:ℝ)^q)⁻¹ • ∑ i, A i) := by
  intro q
  let F := fun i : ℕ => if h : i < B then A ⟨i,h⟩ else 0
  have hF : ∀ i, FiniteRetainedBE p bw (a+1) (G+1000) 0 (F i) := by
    intro i
    unfold F
    split
    · exact finiteRBWeaken (finiteRBPad (hA _)) (by omega)
    · exact finiteRBWeaken FiniteRetainedBE.zero (by omega)
  have he : (∑ i ∈ Finset.range (2^q), F i) = ∑ i, A i := by
    rw [← Finset.sum_subset (Finset.range_mono (show B ≤ 2 ^ q from Nat.le_pow_clog (by norm_num) _))
      (f := F) (by intro i _ hi; simp [F, show ¬ i < B by simpa using hi]),
      ← Fin.sum_univ_eq_sum_range]
    simp [F]
  rw [← he]
  exact finiteRBRange q F hF
end

section
variable {B M q d D a G : ℕ} {X : Type} [DecidableEq X]
    {e : X ≃ QubitVec d} {hq : M ≤ 2^q}

private lemma finiteRBAvg
    {E : Fin M → HermitianMat X ℂ} {c : ℝ}
    (hE : FiniteRetainedBE p bw a G 0 (retainedIndexed q e hq (fun i => (c:ℂ) • (E i).mat)))
    (w : Fin B × Fin d ≃ Fin D) (f : (Fin B → X) ≃ QubitVec D)
    (hw : ∀ x k j, f x (w (k,j)) = e (x k) j) (hB : 1 ≤ B) :
    let t := Nat.clog 2 B
    FiniteRetainedBE p bw (a+1+3*t) (8^t*(G+1000)) 0 (retainedIndexed q f hq
      (fun i => (((B:ℝ)/2^t*c:ℝ):ℂ) • (batchAvgA B E i).mat)) := by
  intro t
  have h := finiteRBMean _ (finiteRBLift hE w f hw)
  dsimp only at h
  rw [finiteRBLinear (fun k : Fin B => fun i => regOp k ((c:ℂ) • (E i).mat))] at h
  refine Eq.mp (congrArg (FiniteRetainedBE p bw _ _ 0) (congrArg (retainedIndexed q f hq) ?_)) h
  funext i
  unfold batchAvgA
  rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Finset.smul_sum, Finset.smul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ext x y
  simp only [regHerm_mat, Matrix.smul_apply, regOp_apply, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_ofNat]
  split
  · have hb : (B:ℂ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
    unfold t
    field_simp
  · simp

private def finiteRBOuter (B h d : ℕ) : Fin B × Fin (h*d) ≃ Fin (B*h*d) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv))

omit [DecidableEq X] in
private lemma finiteRBOuter_apply (B h K n : ℕ) (x : Fin B → Fin h → Fin K → QubitVec n)
    (k : Fin B) (j : Fin (h*(K*n))) :
    retainedBatchEquiv B h K n x (finiteRBOuter B h (K*n) (k,j)) =
      retainedFlatEquiv h (K*n) (fun t => retainedFlatEquiv K n (x k t)) j := by
  obtain ⟨⟨i,l⟩,rfl⟩ := finProdFinEquiv.surjective j
  simp only [retainedBatchEquiv, retainedFlatEquiv, retainedDomEquiv, finiteRBOuter,
    Equiv.trans_apply, Equiv.coe_fn_symm_mk, Equiv.prodCongr_apply, Prod.map,
    Equiv.symm_apply_apply, Equiv.refl_apply, Equiv.prodAssoc_symm_apply, Equiv.piCongrRight_apply, Pi.map]

private def finiteRBInner (h K n : ℕ) : (Fin h → Fin K → QubitVec n) ≃ QubitVec (h*(K*n)) :=
  (Equiv.piCongrRight fun _ => retainedFlatEquiv K n).trans (retainedFlatEquiv h (K*n))

private lemma finiteRBInner_apply (h K n : ℕ) (x : Fin h → Fin K → QubitVec n)
    (k : Fin h) (j : Fin (K*n)) :
    finiteRBInner h K n x (finProdFinEquiv (k,j)) = retainedFlatEquiv K n (x k) j := by
  simp only [finiteRBInner, retainedFlatEquiv, retainedDomEquiv, Equiv.trans_apply,
    Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply, Equiv.piCongrRight_apply, Pi.map]
end


/-- Route the coherent effect to each register and form both collective moments.
Unused binary addresses have zero block, giving the stated dyadic normalizations. -/
lemma FiniteRetainedBE.batch
    {a G q M K n : ℕ} {hqM : M ≤ 2 ^ q}
    {E : Fin M → HermitianMat (Fin K → QubitVec n) ℂ}
    (hE : FiniteRetainedBE p bw a G 0 (retainedIndexed q (retainedFlatEquiv K n) hqM (fun i => (E i).mat)))
    (B h : ℕ) (hB : 1 ≤ B) (hh : 1 ≤ h) :
    let qB := Nat.clog 2 B
    let qh := Nat.clog 2 h
    let ai := a+1+3*qh
    let Gi := 8^qh*(G+1000)
    let S := fun i => avgRegisterOp h ((1/2:ℝ) • E i)
    let cA : ℝ := ((B:ℝ)/2^qB)*(2*h/2^qh)
    let cD : ℝ := ((B:ℝ)/2^qB)*(2*h/2^qh)^2
    FiniteRetainedBE p bw (ai+1+3*qB) (8^qB*(Gi+1000)) 0
      (retainedIndexed q (retainedBatchEquiv B h K n) hqM
        (fun i => (cA:ℂ) • (batchAvgA B S i).mat)) ∧
    FiniteRetainedBE p bw (ai+ai+1+3*qB) (8^qB*(Gi+Gi+1000)) 0
      (retainedIndexed q (retainedBatchEquiv B h K n) hqM
        (fun i => (cD:ℂ) • (batchAvgD B S i).mat)) := by
  intro qB qh ai Gi S cA cD
  let R := fun i => (1/2:ℝ) • E i
  have hR : FiniteRetainedBE p bw a G 0 (retainedIndexed q (retainedFlatEquiv K n) hqM
      (fun i => ((2:ℝ):ℂ) • (R i).mat)) := by
    have he (i) : ((2:ℝ):ℂ) • (R i).mat = (E i).mat := by
      ext x y
      simp [R, HermitianMat.mat_smul, Complex.real_smul]
    simp only [he]
    exact hE
  let c := 2*(h:ℝ)/2^qh
  have hS : FiniteRetainedBE p bw ai Gi 0 (retainedIndexed q (finiteRBInner h K n) hqM
      (fun i => (c:ℂ) • (S i).mat)) := by
    have hi := finiteRBAvg hR finProdFinEquiv (finiteRBInner h K n) (finiteRBInner_apply h K n) hh
    dsimp only at hi
    rw [show (h:ℝ)/2^(Nat.clog 2 h)*2 = c by unfold c qh; ring] at hi
    exact hi
  refine ⟨finiteRBAvg hS (finiteRBOuter B h (K*n)) (retainedBatchEquiv B h K n)
    (finiteRBOuter_apply B h K n) hB, ?_⟩
  have hD := hS.mul hS
  rw [zero_add, retainedIndexed_mul] at hD
  have hD' : FiniteRetainedBE p bw (ai+ai) (Gi+Gi) 0 (retainedIndexed q (finiteRBInner h K n) hqM
      (fun i => ((c^2:ℝ):ℂ) • (S i ^ 2).mat)) := by
    simp only [HermitianMat.mat_pow, Complex.ofReal_mul, sq, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul] at hD ⊢
    exact hD
  exact finiteRBAvg hD' (finiteRBOuter B h (K*n)) (retainedBatchEquiv B h K n)
    (finiteRBOuter_apply B h K n) hB

end WUP.GeneralTomography
