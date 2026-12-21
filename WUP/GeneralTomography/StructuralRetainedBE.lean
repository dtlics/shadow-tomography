import WUP.GeneralTomography.IndexedCoherentEffect

/-! Compositional controlled block encodings for the two-bank pulse. -/
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

/-- One controlled use, including the full dirty-input operator estimate. -/
structure RetainedCtrl {d : ℕ} (G : ℕ) (δ : ℝ)
    (U : Matrix (QubitVec d) (QubitVec d) ℂ) : Prop where
  unitary : U ∈ Matrix.unitaryGroup (QubitVec d) ℂ
  word : ∀ {N : ℕ} (ctrl : Fin N) (emb : Fin d ↪ Fin N) (_hd : ∀ i, ctrl ≠ emb i),
    ∃ w : List (CliffordTGate N), w.length ≤ G ∧ ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w -
        ctrlEmbeddedMat ctrl emb U‖ ≤ δ

/-- Exact zero-block semantics with an approximate controlled implementation. -/
def RetainedBE {d : ℕ} (a G : ℕ) (δ : ℝ)
    (A : Matrix (QubitVec d) (QubitVec d) ℂ) : Prop :=
  ∃ U : Matrix (QubitVec (a + d)) (QubitVec (a + d)) ℂ,
    RetainedCtrl G δ U ∧
    ∀ x y, U (splitAddEquiv a d (0, x)) (splitAddEquiv a d (0, y)) = A x y

def retainedIndexed (q : ℕ) {M d : ℕ} {X : Type} (e : X ≃ QubitVec d)
    (hq : M ≤ 2 ^ q) (A : Fin M → Matrix X X ℂ) :
    Matrix (QubitVec (q + d)) (QubitVec (q + d)) ℂ :=
  reindexMat ((splitAddEquiv q d).symm.trans (Equiv.prodCongr (qubitVecEquivFin q) e.symm))
    (paddedIndexedBlockDiag M hq A 0)

namespace RetainedCtrl
variable {a b d D G H : ℕ} {δ ε : ℝ} {U V : Matrix (QubitVec d) (QubitVec d) ℂ}

lemma mul (hU : RetainedCtrl G δ U) (hV : RetainedCtrl H ε V) :
    RetainedCtrl (G + H) (δ + ε) (U * V) where
  unitary := Submonoid.mul_mem _ hU.unitary hV.unitary
  word := by
    intro N c e hd
    obtain ⟨w, hw, φ, hp⟩ := hU.word c e hd
    obtain ⟨v, hv, ψ, hq⟩ := hV.word c e hd
    refine ⟨w ++ v, by simpa only [List.length_append] using Nat.add_le_add hw hv, φ + ψ, ?_⟩
    rw [ctrlEmbeddedMat_mul c e hd]
    exact (phase_word_mul_sub_le w v φ ψ (ctrlEmbeddedMat_mem_unitary c e hd hV.unitary)).trans
      (add_le_add hp hq)

lemma lift (hU : RetainedCtrl G δ U) (f : Fin d ↪ Fin D) :
    RetainedCtrl G δ (liftSubsetMat f U) where
  unitary := liftSubsetMat_mem_unitary f hU.unitary
  word := by
    intro N ctrl emb hd
    have he : ctrlEmbeddedMat ctrl (f.trans emb) U =
        ctrlEmbeddedMat ctrl emb (liftSubsetMat f U) := by
      ext y x
      simp only [ctrlEmbeddedMat, liftSubsetMat]
      have hiff : (∀ j, j ∉ Set.range (f.trans emb) → y j = x j) ↔
            ((∀ j, j ∉ Set.range emb → y j = x j) ∧
             (∀ i, i ∉ Set.range f → y (emb i) = x (emb i))) := by
          constructor
          · intro h
            refine ⟨fun j hj => h j (fun ⟨r, hr⟩ => hj ⟨f r, hr⟩),
              fun i hi => h (emb i) (fun ⟨r, hr⟩ => hi ⟨r, emb.injective hr⟩)⟩
          · rintro ⟨h_out, h_in⟩ j hj
            by_cases hj' : j ∈ Set.range emb
            · obtain ⟨i, rfl⟩ := hj'
              exact h_in i (fun ⟨r, hr⟩ => hj ⟨r, by simpa using congrArg emb hr⟩)
            · exact h_out j hj'
  

      simp only [hiff, ite_and]
      rfl
    rw [← he]
    exact hU.word ctrl (f.trans emb) (fun i => hd (f i))
end RetainedCtrl

variable {a b d D G H : ℕ} {δ ε : ℝ} {U V : Matrix (QubitVec d) (QubitVec d) ℂ}

lemma RetainedCtrl.adjoint (h : RetainedCtrl G δ U) : RetainedCtrl G δ Uᴴ where
  unitary := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp h.unitary
  word := by
    intro N c e hd
    obtain ⟨w, hw, φ, hp⟩ := h.word c e hd
    refine ⟨adjointCliffordTWord w, by rwa [adjointCliffordTWord_length], -φ, ?_⟩
    have he : ctrlEmbeddedMat c e Uᴴ = (ctrlEmbeddedMat c e U)ᴴ := by
      ext x y
      simp only [ctrlEmbeddedMat, ← liftSubsetMat_conjTranspose, Matrix.conjTranspose_apply]
      simp [and_comm, eq_comm, apply_ite (starRingEnd ℂ)]
    rw [he, phase_word_adjoint_sub_le]
    exact hp

lemma RetainedBE.adjoint (h : RetainedBE a G δ U) : RetainedBE a G δ Uᴴ := by
  obtain ⟨W,hW,hz⟩ := h
  exact ⟨Wᴴ,hW.adjoint, fun x y => congrArg star (hz y x)⟩

lemma retained_split_left (x : QubitVec a) (y : QubitVec b) (i : Fin a) :
    splitAddEquiv a b (x,y) (Fin.castAdd b i) = x i := by
  simp [splitAddEquiv, i.isLt]

lemma retained_split_right (x : QubitVec a) (y : QubitVec b) (j : Fin b) :
    splitAddEquiv a b (x,y) (Fin.natAdd a j) = y j := by
  simp [splitAddEquiv]

lemma retained_split_zero (u v : ℕ) : splitAddEquiv u v (0,0) = 0 := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j; rw [retained_split_left]; rfl
  · intro j; rw [retained_split_right]; rfl

lemma RetainedCtrl.cast (h : RetainedCtrl G δ U) (he : D = d) :
    RetainedCtrl G δ (fun x y : QubitVec D =>
      U (fun i => x (Fin.cast he.symm i)) (fun i => y (Fin.cast he.symm i))) := by
  subst D
  exact h

lemma RetainedBE.of_ctrl (h : RetainedCtrl G δ U) : RetainedBE 0 G δ U := by
  refine ⟨_,h.cast (Nat.zero_add d), ?_⟩
  intro x y
  have he (v : QubitVec d) :
      (fun i => splitAddEquiv 0 d (0,v) (Fin.cast (Nat.zero_add d).symm i)) = v := by
    funext i
    simp [splitAddEquiv]
  rw [he, he]

lemma RetainedBE.drop {A : Matrix (QubitVec (b+d)) (QubitVec (b+d)) ℂ}
    (h : RetainedBE a G δ A) :
    RetainedBE (a+b) G δ (fun x y : QubitVec d =>
      A (splitAddEquiv b d (0,x)) (splitAddEquiv b d (0,y))) := by
  obtain ⟨W,hW,hz⟩ := h
  refine ⟨_,hW.cast (Nat.add_assoc a b d), ?_⟩
  intro x y
  have he (v : QubitVec d) :
      (fun i => splitAddEquiv (a+b) d (0,v) (Fin.cast (Nat.add_assoc a b d).symm i)) =
        splitAddEquiv a (b+d) (0,splitAddEquiv b d (0,v)) := by
    funext i
    simp only [splitAddEquiv, Equiv.coe_fn_mk, Fin.val_cast, Pi.zero_apply]
    split_ifs <;> first | rfl | omega | congr 1; apply Fin.ext; simp; omega
  rw [he,he,hz]

def retainedSumEmb (f : Fin a ↪ Fin b) (g : Fin d ↪ Fin D) :
    Fin (a+d) ↪ Fin (b+D) where
  toFun := Fin.addCases (fun i => Fin.castAdd D (f i)) (fun j => Fin.natAdd b (g j))
  inj' := by
    intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp [Fin.ext_iff] <;> intro h
    all_goals first
      | exact congrArg Fin.val (f.injective (Fin.ext h))
      | exact congrArg Fin.val (g.injective (Fin.ext h))
      | omega

lemma retainedSumEmb_apply (f : Fin a ↪ Fin b) (g : Fin d ↪ Fin D) (i : Fin (a+d)) :
    retainedSumEmb f g i = Fin.addCases (fun j => Fin.castAdd D (f j)) (fun j => Fin.natAdd b (g j)) i :=
  rfl

lemma retained_split_restrict (f : Fin a ↪ Fin b) (g : Fin d ↪ Fin D)
    (x : QubitVec b) (y : QubitVec D) :
    (fun i => splitAddEquiv b D (x,y) (retainedSumEmb f g i)) =
      splitAddEquiv a d (x ∘ f, y ∘ g) := by
  funext i
  cases i using Fin.addCases <;>
    simp [retainedSumEmb_apply, retained_split_left, retained_split_right]

def retainedOut (f : Fin a ↪ Fin b) (x y : QubitVec b) : Prop :=
  ∀ j, j ∉ Set.range f → x j = y j

lemma retainedOut_sum (f : Fin a ↪ Fin b) (g : Fin d ↪ Fin D)
    (x x' : QubitVec b) (y y' : QubitVec D) :
    retainedOut (retainedSumEmb f g) (splitAddEquiv b D (x,y)) (splitAddEquiv b D (x',y')) ↔
      retainedOut f x x' ∧ retainedOut g y y' := by
  constructor
  · intro h
    constructor
    · intro j hj
      simpa only [retained_split_left] using h (Fin.castAdd D j) (by
        rintro ⟨i, hi⟩
        cases i using Fin.addCases <;> simp [retainedSumEmb_apply, Fin.ext_iff] at hi
        · exact hj ⟨_, Fin.ext hi⟩
        · omega)
    · intro j hj
      simpa only [retained_split_right] using h (Fin.natAdd b j) (by
        rintro ⟨i, hi⟩
        cases i using Fin.addCases <;> simp [retainedSumEmb_apply, Fin.ext_iff] at hi
        · omega
        · exact hj ⟨_, Fin.ext hi⟩)
  · rintro ⟨hl, hr⟩ j hj
    cases j using Fin.addCases with
    | left i =>
      rw [retained_split_left, retained_split_left]
      apply hl i
      rintro ⟨k, rfl⟩
      exact hj ⟨Fin.castAdd d k, by simp [retainedSumEmb_apply]⟩
    | right i =>
      rw [retained_split_right, retained_split_right]
      apply hr i
      rintro ⟨k, rfl⟩
      exact hj ⟨Fin.natAdd a k, by simp [retainedSumEmb_apply]⟩


lemma retainedOut_refl (x y : QubitVec d) :
    retainedOut (Function.Embedding.refl _) x y := by
  intro j hj
  exact (hj ⟨j,rfl⟩).elim

lemma retainedOut_iff {m n} (g : Fin m ↪ Fin n) (z w : QubitVec n) :
    (∀ j, j ∉ Set.range g → z j = w j) ↔ retainedOut g z w := Iff.rfl

lemma RetainedBE.lift (h : RetainedBE a G δ U) (f : Fin d ↪ Fin D) :
    RetainedBE a G δ (liftSubsetMat f U) := by
  obtain ⟨W,hW,hz⟩ := h
  refine ⟨_,hW.lift (retainedSumEmb (Function.Embedding.refl _) f), ?_⟩
  intro x y
  simp only [liftSubsetMat, retained_split_restrict]
  apply if_congr
  · exact (retainedOut_sum (Function.Embedding.refl (Fin a)) f 0 0 x y).trans (and_iff_right (retainedOut_refl _ _))
  · exact hz _ _
  · rfl

def retainedLeft (u v : ℕ) : Fin u ↪ Fin (u+v) :=
  ⟨Fin.castAdd v, by intro i j hij; exact Fin.ext (congrArg (@Fin.val (u+v)) hij)⟩

def retainedRight (u v : ℕ) : Fin v ↪ Fin (u+v) :=
  ⟨Fin.natAdd u, by intro i j hij; exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hij))⟩

lemma retainedOut_left (x x' : QubitVec a) (y y' : QubitVec b) :
    retainedOut (retainedLeft a b) (splitAddEquiv a b (x,y)) (splitAddEquiv a b (x',y')) ↔
      y = y' := by
  constructor
  · intro h
    funext i
    simpa only [retained_split_right] using h (Fin.natAdd a i) (by
      rintro ⟨j,hj⟩
      change Fin.castAdd b j = Fin.natAdd a i at hj
      simp [Fin.ext_iff] at hj
      omega)
  · rintro rfl i hi
    cases i using Fin.addCases with
    | left j => exact (hi ⟨j,rfl⟩).elim
    | right j => simp only [retained_split_right]

lemma retainedOut_right (x x' : QubitVec a) (y y' : QubitVec b) :
    retainedOut (retainedRight a b) (splitAddEquiv a b (x,y)) (splitAddEquiv a b (x',y')) ↔
      x = x' := by
  constructor
  · intro h
    funext i
    simpa only [retained_split_left] using h (Fin.castAdd b i) (by
      rintro ⟨j,hj⟩
      change Fin.natAdd a j = Fin.castAdd b i at hj
      simp [Fin.ext_iff] at hj
      omega)
  · rintro rfl i hi
    cases i using Fin.addCases with
    | left j => simp only [retained_split_left]
    | right j => exact (hi ⟨j,rfl⟩).elim

lemma retained_left_comp (x : QubitVec a) (y : QubitVec b) :
    splitAddEquiv a b (x,y) ∘ retainedLeft a b = x := funext (retained_split_left x y)

lemma retained_right_comp (x : QubitVec a) (y : QubitVec b) :
    splitAddEquiv a b (x,y) ∘ retainedRight a b = y := funext (retained_split_right x y)

lemma retained_refl_comp (x : QubitVec d) : x ∘ Function.Embedding.refl _ = x := rfl

lemma RetainedBE.mul (h : RetainedBE a G δ U) (k : RetainedBE b H ε V) :
    RetainedBE (a+b) (G+H) (δ+ε) (U * V) := by
  obtain ⟨W,hW,hz⟩ := h
  obtain ⟨T,hT,ht⟩ := k
  refine ⟨_, (hW.lift (retainedSumEmb (retainedLeft a b) (Function.Embedding.refl _))).mul
    (hT.lift (retainedSumEmb (retainedRight a b) (Function.Embedding.refl _))), ?_⟩
  intro x y
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (splitAddEquiv (a+b) d),
    Fintype.sum_prod_type, ← Equiv.sum_comp (splitAddEquiv a b), Fintype.sum_prod_type,
    ← retained_split_zero a b]
  simp only [liftSubsetMat, retainedOut_iff, retainedOut_sum, retainedOut_left,
    retainedOut_right, retainedOut_refl, and_true, retained_split_restrict, retained_left_comp,
    retained_right_comp, retained_refl_comp]
  simp [ite_mul, mul_ite, hz, ht]





