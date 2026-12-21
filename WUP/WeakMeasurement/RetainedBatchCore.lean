import WUP.Foundations
import WUP.WeakMeasurement.Core
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Retained-Batch Weak Measurement Core (`WUP.WeakMeasurement.RetainedBatchCore`)

Core building blocks for Appendix B (`app_keep.tex`) and the Retained-Data half of
Theorem A.1 (`thm:keep`, `app_measurement.tex`):
1. Multi-register tensor operators & Lemma B.1 (`lem_spread_floor`).
2. Retained-batch engine lemmas (`counter_commutator`, `counter_occupation_tail`,
   `keep_split_bound`, `register_work_bound`, `keep_step_ineq`, `keep_step_ineq_start`,
   `count_operator_bound`, `beta_neg_quarter_moment`, `keep_displacement_bound`,
   `count_risk_bound`).
-/

noncomputable section

namespace WUP.WeakMeasurement

open BigOperators Matrix MeasureTheory Set WUP.Foundations
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

/-! ## 1. Multi-Register Tensor Operators & Lemma B.1 (`lem_spread_floor`) -/

/-- Operator `X` acting on register `k : Fin B` and identity on all registers `a ≠ k`. -/
def regOp {B : ℕ} {d : Type} [DecidableEq d] (k : Fin B) (X : Matrix d d ℂ) :
    Matrix (Fin B → d) (Fin B → d) ℂ :=
  Matrix.of fun x y => if ∀ a : Fin B, a ≠ k → x a = y a then X (x k) (y k) else 0

lemma regOp_apply {B : ℕ} {d : Type} [DecidableEq d] (k : Fin B) (X : Matrix d d ℂ)
    (x y : Fin B → d) :
    regOp k X x y = if ∀ a : Fin B, a ≠ k → x a = y a then X (x k) (y k) else 0 := rfl

lemma regOp_conjTranspose {B : ℕ} {d : Type} [DecidableEq d] (k : Fin B) (X : Matrix d d ℂ) :
    (regOp k X)ᴴ = regOp k Xᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, regOp_apply]
  have hiff : (∀ a : Fin B, a ≠ k → y a = x a) ↔ (∀ a : Fin B, a ≠ k → x a = y a) :=
    ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩
  by_cases h : ∀ a : Fin B, a ≠ k → x a = y a
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · have h' : ¬ ∀ a : Fin B, a ≠ k → y a = x a := fun hy => h (hiff.mp hy)
    rw [ite_eq_right h', ite_eq_right h, star_zero]

lemma regOp_hermitian {B : ℕ} {d : Type} [DecidableEq d] (k : Fin B) {X : Matrix d d ℂ}
    (hX : X.IsHermitian) : (regOp k X).IsHermitian := by
  show (regOp k X)ᴴ = regOp k X
  rw [regOp_conjTranspose, show Xᴴ = X from hX]

/-- Hermitian operator `S` embedded on register `k : Fin B` of a `B`-register batch. -/
def regHerm {B : ℕ} {d : Type} [DecidableEq d] (k : Fin B) (S : HermitianMat d ℂ) :
    HermitianMat (Fin B → d) ℂ :=
  ⟨regOp k S.mat, regOp_hermitian k S.H⟩

@[simp]
lemma regHerm_mat {B : ℕ} {d : Type} [DecidableEq d] (k : Fin B) (S : HermitianMat d ℂ) :
    (regHerm k S).mat = regOp k S.mat := rfl

lemma regOp_one {B : ℕ} {d : Type} [DecidableEq d] (k : Fin B) :
    regOp k (1 : Matrix d d ℂ) = 1 := by
  ext x y
  simp only [regOp_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : ¬ ((∀ a : Fin B, a ≠ k → x a = y a) ∧ x k = y k) := by
      rintro ⟨h1, h2⟩
      apply hxy; funext a
      by_cases ha : a = k
      · subst ha; exact h2
      · exact h1 a ha
    by_cases h1 : ∀ a : Fin B, a ≠ k → x a = y a
    · have hk : x k ≠ y k := fun hk => hne ⟨h1, hk⟩
      simp [hxy, hk]
    · simp [hxy, h1]

lemma regOp_add {B : ℕ} {d : Type} [DecidableEq d] (k : Fin B) (X Y : Matrix d d ℂ) :
    regOp k (X + Y) = regOp k X + regOp k Y := by
  ext x y; simp only [regOp_apply, Matrix.add_apply]; split_ifs <;> simp

lemma regOp_smul {B : ℕ} {d : Type} [DecidableEq d] (k : Fin B) (c : ℂ) (X : Matrix d d ℂ) :
    regOp k (c • X) = c • regOp k X := by
  ext x y; simp only [regOp_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma regOp_mul_same {B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (k : Fin B) (X Y : Matrix d d ℂ) :
    regOp k X * regOp k Y = regOp k (X * Y) := by
  ext x y
  simp only [Matrix.mul_apply, regOp_apply]
  by_cases hxy : ∀ a : Fin B, a ≠ k → x a = y a
  · rw [ite_eq_left hxy]
    have hsum : (∑ z : Fin B → d,
        (if ∀ a, a ≠ k → x a = z a then X (x k) (z k) else 0) *
        (if ∀ a, a ≠ k → z a = y a then Y (z k) (y k) else 0)) =
        ∑ u : d, X (x k) u * Y u (y k) := by
      rw [← Finset.sum_subset (s₁ := Finset.image (Function.update x k) Finset.univ)
        (Finset.subset_univ _)]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun u _ => ?_
          have h1 : ∀ a, a ≠ k → x a = Function.update x k u a := fun a ha => by
            simp [Function.update, ha]
          have h2 : ∀ a, a ≠ k → Function.update x k u a = y a := fun a ha => by
            simp [Function.update, ha, hxy a ha]
          rw [ite_eq_left h1, ite_eq_left h2, Function.update_self]
        · intro u₁ _ u₂ _ heq
          have := congrFun heq k
          simpa using this
      · intro z _ hz
        by_cases hxz : ∀ a, a ≠ k → x a = z a
        · exfalso; apply hz
          refine Finset.mem_image.mpr ⟨z k, Finset.mem_univ _, ?_⟩
          funext a
          by_cases ha : a = k
          · subst ha; simp
          · simp [Function.update, ha, hxz a ha]
        · rw [ite_eq_right hxz, zero_mul]
    exact hsum
  · rw [ite_eq_right hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hxz : ∀ a, a ≠ k → x a = z a
    · have hzy : ¬ ∀ a, a ≠ k → z a = y a := fun hzy =>
        hxy fun a ha => (hxz a ha).trans (hzy a ha)
      rw [ite_eq_right hzy, mul_zero]
    · rw [ite_eq_right hxz, zero_mul]

lemma regOp_mul_diff {B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    {k l : Fin B} (hkl : k ≠ l) (X Y : Matrix d d ℂ) (x y : Fin B → d) :
    (regOp k X * regOp l Y) x y =
      if ∀ a : Fin B, a ≠ k → a ≠ l → x a = y a then X (x k) (y k) * Y (x l) (y l) else 0 := by
  simp only [Matrix.mul_apply, regOp_apply]
  by_cases hxy : ∀ a : Fin B, a ≠ k → a ≠ l → x a = y a
  · rw [ite_eq_left hxy]
    let z0 : Fin B → d := Function.update x k (y k)
    rw [Finset.sum_eq_single z0]
    · have h1 : ∀ a, a ≠ k → x a = z0 a := fun a ha => by simp [z0, ha]
      have h2 : ∀ a, a ≠ l → z0 a = y a := by
        intro a hal
        by_cases hak : a = k
        · subst hak; simp [z0]
        · simp [z0, hak, hxy a hak hal]
      have hzk : z0 k = y k := by simp [z0]
      have hzl : z0 l = x l := by simp [z0, Ne.symm hkl]
      rw [ite_eq_left h1, ite_eq_left h2, hzk, hzl]
    · intro z _ hzne
      by_cases h1 : ∀ a, a ≠ k → x a = z a
      · have h2 : ¬ ∀ a, a ≠ l → z a = y a := by
          intro h2; apply hzne; funext a
          by_cases hak : a = k
          · subst hak; simp [z0, h2 a hkl]
          · simp [z0, hak, (h1 a hak).symm]
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · simp
  · rw [ite_eq_right hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ a, a ≠ k → x a = z a
    · have h2 : ¬ ∀ a, a ≠ l → z a = y a := fun h2 =>
        hxy fun a hak hal => (h1 a hak).trans (h2 a hal)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

lemma regOp_comm_diff {B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    {k l : Fin B} (hkl : k ≠ l) (X Y : Matrix d d ℂ) :
    regOp k X * regOp l Y = regOp l Y * regOp k X := by
  ext x y
  rw [regOp_mul_diff hkl, regOp_mul_diff (Ne.symm hkl)]
  have hiff : (∀ a : Fin B, a ≠ k → a ≠ l → x a = y a) ↔
      (∀ a : Fin B, a ≠ l → a ≠ k → x a = y a) :=
    ⟨fun h a hal hak => h a hak hal, fun h a hak hal => h a hal hak⟩
  by_cases h : ∀ a : Fin B, a ≠ k → a ≠ l → x a = y a
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), mul_comm]
  · have h' : ¬ ∀ a : Fin B, a ≠ l → a ≠ k → x a = y a := fun hy => h (hiff.mpr hy)
    rw [ite_eq_right h, ite_eq_right h']

/-- Collective register average `A_i = B⁻¹ ∑_k S_i^{(k)}` on `B` registers. -/
def batchAvgA (B : ℕ) {ι : Type} {d : Type} [DecidableEq d]
    (S : ι → HermitianMat d ℂ) (i : ι) : HermitianMat (Fin B → d) ℂ :=
  ((B : ℝ)⁻¹) • ∑ k : Fin B, regHerm k (S i)

/-- Collective average of squares `D_i = B⁻¹ ∑_k (S_i^2)^{(k)}` on `B` registers. -/
def batchAvgD (B : ℕ) {ι : Type} {d : Type} [Fintype d] [DecidableEq d]
    (S : ι → HermitianMat d ℂ) (i : ι) : HermitianMat (Fin B → d) ℂ :=
  ((B : ℝ)⁻¹) • ∑ k : Fin B, regHerm k (S i ^ 2)

/-- Cross-register disagreement operator `J = ∑_i (D_i - A_i^2)` on `B` registers. -/
def spreadOpJ (B : ℕ) {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (S : Fin M → HermitianMat d ℂ) : HermitianMat (Fin B → d) ℂ :=
  ∑ i : Fin M, (batchAvgD B S i - batchAvgA B S i ^ 2)

/-- Product vector `⨂_{a : Fin B} φ_a` in `EuclideanSpace ℂ (Fin B → d)`. -/
def prodVec {B : ℕ} {d : Type} [Fintype d] (φ : Fin B → EuclideanSpace ℂ d) :
    EuclideanSpace ℂ (Fin B → d) :=
  WithLp.toLp 2 fun x : Fin B → d => ∏ a : Fin B, (φ a).ofLp (x a)

lemma prodVec_inner {B : ℕ} {d : Type} [Fintype d]
    (φ χ : Fin B → EuclideanSpace ℂ d) :
    inner ℂ (prodVec φ) (prodVec χ) = ∏ a : Fin B, inner ℂ (φ a) (χ a) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, prodVec, Pi.star_apply,
    star_prod]
  have hrew : ∀ x : Fin B → d,
      (∏ a : Fin B, (χ a).ofLp (x a)) * (∏ a : Fin B, star ((φ a).ofLp (x a))) =
      ∏ a : Fin B, (χ a).ofLp (x a) * star ((φ a).ofLp (x a)) :=
    fun x => (Finset.prod_mul_distrib).symm
  simp_rw [hrew]
  simpa [Fintype.piFinset_univ] using
    (Fintype.prod_sum (fun (a : Fin B) (u : d) => (χ a).ofLp u * star ((φ a).ofLp u))).symm

lemma prodVec_norm_sq {B : ℕ} {d : Type} [Fintype d]
    (φ : Fin B → EuclideanSpace ℂ d) :
    ‖prodVec φ‖ ^ 2 = ∏ a : Fin B, ‖φ a‖ ^ 2 := by
  have h1 : ((‖prodVec φ‖ ^ 2 : ℝ) : ℂ) = inner ℂ (prodVec φ) (prodVec φ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have h2 : ∀ a : Fin B, ((‖φ a‖ ^ 2 : ℝ) : ℂ) = inner ℂ (φ a) (φ a) := fun a => by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hc : ((‖prodVec φ‖ ^ 2 : ℝ) : ℂ) = ((∏ a : Fin B, ‖φ a‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1, prodVec_inner, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun a _ => (h2 a).symm
  exact_mod_cast hc

lemma regOp_mulVec_prodVec {B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (k : Fin B) (X : Matrix d d ℂ) (φ : Fin B → EuclideanSpace ℂ d) :
    regOp k X *ᵥ (prodVec φ).ofLp =
      (prodVec (Function.update φ k (WithLp.toLp 2 (X *ᵥ (φ k).ofLp)))).ofLp := by
  ext x
  simp only [Matrix.mulVec, dotProduct, regOp_apply, prodVec]
  rw [← Finset.sum_subset (s₁ := Finset.image (Function.update x k) Finset.univ)
    (Finset.subset_univ _)]
  · rw [Finset.sum_image]
    · have h1 : ∀ u : d, (∀ a : Fin B, a ≠ k → x a = Function.update x k u a) :=
        fun u a ha => by simp [Function.update, ha]
      have hrew : ∀ u : d,
          (if ∀ a : Fin B, a ≠ k → x a = Function.update x k u a then
            X (x k) (Function.update x k u k) else 0) *
          (∏ a : Fin B, (φ a).ofLp (Function.update x k u a)) =
          X (x k) u * (∏ a : Fin B, (φ a).ofLp (Function.update x k u a)) := fun u => by
        rw [ite_eq_left (h1 u), Function.update_self]
      simp_rw [hrew]
      have hfactor : ∀ u : d,
          X (x k) u * (∏ a : Fin B, (φ a).ofLp (Function.update x k u a)) =
          (X (x k) u * (φ k).ofLp u) * ∏ a ∈ Finset.univ.erase k, (φ a).ofLp (x a) := by
        intro u
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        have herase : (∏ a ∈ Finset.univ.erase k, (φ a).ofLp (Function.update x k u a)) =
            ∏ a ∈ Finset.univ.erase k, (φ a).ofLp (x a) :=
          Finset.prod_congr rfl fun a ha => by
            simp [Function.update, (Finset.mem_erase.mp ha).1]
        rw [herase]; simp [mul_assoc]
      simp_rw [hfactor, ← Finset.sum_mul]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      congr 1
      · simp [Function.update, Matrix.mulVec, dotProduct]
      · refine Finset.prod_congr rfl fun a ha => by
          simp [Function.update, (Finset.mem_erase.mp ha).1]
    · intro u₁ _ u₂ _ heq
      have := congrFun heq k
      simpa using this
  · intro y _ hy
    by_cases hxy : ∀ a, a ≠ k → x a = y a
    · exfalso; apply hy
      refine Finset.mem_image.mpr ⟨y k, Finset.mem_univ _, ?_⟩
      funext a
      by_cases ha : a = k
      · subst ha; simp
      · simp [Function.update, ha, hxy a ha]
    · simp [hxy]

lemma vecExpVal_prodVec_regOp {B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (φ : Fin B → EuclideanSpace ℂ d) (hφ : ∀ a, ‖φ a‖ = 1)
    (k : Fin B) (X : Matrix d d ℂ) :
    vecExpVal (prodVec φ) (regOp k X) = vecExpVal (φ k) X := by
  unfold vecExpVal
  rw [regOp_mulVec_prodVec]
  have hinner : star (prodVec φ).ofLp ⬝ᵥ
      (prodVec (Function.update φ k (WithLp.toLp 2 (X *ᵥ (φ k).ofLp)))).ofLp =
      inner ℂ (prodVec φ) (prodVec (Function.update φ k (WithLp.toLp 2 (X *ᵥ (φ k).ofLp)))) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hinner, prodVec_inner, Finset.prod_eq_single k]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  · intro a _ hak
    have hnorm : inner ℂ (φ a) (φ a) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hφ a]; simp
    rw [Function.update_of_ne hak, hnorm]
  · simp

lemma vecExpVal_prodVec_regOp_mul_diff {B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (φ : Fin B → EuclideanSpace ℂ d) (hφ : ∀ a, ‖φ a‖ = 1)
    {k l : Fin B} (hkl : k ≠ l) (X Y : Matrix d d ℂ) :
    vecExpVal (prodVec φ) (regOp k X * regOp l Y) =
      vecExpVal (φ k) X * vecExpVal (φ l) Y := by
  unfold vecExpVal
  rw [← Matrix.mulVec_mulVec, regOp_mulVec_prodVec, regOp_mulVec_prodVec]
  set φ1 := Function.update φ l (WithLp.toLp 2 (Y *ᵥ (φ l).ofLp))
  set φ2 := Function.update φ1 k (WithLp.toLp 2 (X *ᵥ (φ1 k).ofLp))
  have hinner : star (prodVec φ).ofLp ⬝ᵥ (prodVec φ2).ofLp = inner ℂ (prodVec φ) (prodVec φ2) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hinner, prodVec_inner, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩)]
  have hrest : (∏ a ∈ (Finset.univ.erase k).erase l, inner ℂ (φ a) (φ2 a)) = 1 := by
    refine Finset.prod_eq_one fun a ha => ?_
    have hal : a ≠ l := (Finset.mem_erase.mp ha).1
    have hak : a ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    have hφ2a : φ2 a = φ a := by simp [φ2, φ1, Function.update, hak, hal]
    rw [hφ2a, inner_self_eq_norm_sq_to_K, hφ a]; simp
  rw [hrest, mul_one]
  have hφ1k : φ1 k = φ k := by simp [φ1, hkl]
  have hφ2k : φ2 k = WithLp.toLp 2 (X *ᵥ (φ k).ofLp) := by simp [φ2, hφ1k]
  have hφ2l : φ2 l = WithLp.toLp 2 (Y *ᵥ (φ l).ofLp) := by
    simp [φ2, φ1, Function.update, Ne.symm hkl]
  rw [hφ2k, hφ2l, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm, dotProduct_comm (star (φ l).ofLp)]

/-- Genuine `B`-copy tensor-product mixed state `τ^{⊗ B}` as an `MState (Fin B → d)`. -/
def productMState {d : Type} [Fintype d] [DecidableEq d]
    (τ : MState d) (B : ℕ) : MState (Fin B → d) where
  M := ⟨Matrix.of fun x y => ∏ a : Fin B, τ.M.mat (x a) (y a), by
    show (Matrix.of fun (x y : Fin B → d) => ∏ a : Fin B, τ.M.mat (x a) (y a))ᴴ =
      Matrix.of fun (x y : Fin B → d) => ∏ a : Fin B, τ.M.mat (x a) (y a)
    ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    exact congrFun₂ τ.M.H (x a) (y a)⟩
  nonneg := by
    refine HermitianMat.zero_le_iff.mpr ?_
    obtain ⟨p, φ, hp_nn, _, hτ_decomp⟩ := mstate_spectral_decomp τ
    have hmat : (Matrix.of fun (x y : Fin B → d) => ∏ a : Fin B, τ.M.mat (x a) (y a)) =
        ∑ f : Fin B → d, ((∏ a : Fin B, p (f a) : ℝ) : ℂ) •
          (MState.pure (⟨(prodVec (fun a => WithLp.toLp 2 (φ (f a)).vec)).ofLp, by
            have h1 := prodVec_norm_sq (fun a : Fin B => WithLp.toLp 2 (φ (f a)).vec)
            have h2 : ∀ a : Fin B, ‖WithLp.toLp 2 (φ (f a)).vec‖ ^ 2 = 1 := fun a => by
              rw [EuclideanSpace.norm_sq_eq]; exact (φ (f a)).normalized'
            simp_rw [h2, Finset.prod_const_one] at h1
            rw [← EuclideanSpace.norm_sq_eq]; exact h1⟩ : Ket (Fin B → d))).m := by
      ext x y
      simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, MState.pure_apply,
        smul_eq_mul, prodVec, Complex.ofReal_prod]
      have hτe : ∀ a : Fin B, τ.M.mat (x a) (y a) =
          ∑ k : d, (p k : ℂ) * ((φ k).vec (x a) * star ((φ k).vec (y a))) := fun a => by
        have h := congrFun₂ hτ_decomp (x a) (y a)
        change τ.M.mat (x a) (y a) = _ at h
        rw [h, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.smul_apply, MState.pure_apply, smul_eq_mul]
        rfl
      simp_rw [hτe]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      change _ = (∏ a : Fin B, (p (f a) : ℂ)) * ((∏ a : Fin B, (φ (f a)).vec (x a)) *
        (starRingEnd ℂ) (∏ a : Fin B, (φ (f a)).vec (y a)))
      simp only [Finset.prod_mul_distrib, map_prod, Complex.star_def]
    change (Matrix.of fun (x y : Fin B → d) => ∏ a : Fin B, τ.M.mat (x a) (y a)).PosSemidef
    rw [hmat]
    refine Finset.sum_induction _ (fun M : Matrix (Fin B → d) (Fin B → d) ℂ => M.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun f _ => ?_
    have hnn : (0 : ℂ) ≤ ((∏ a : Fin B, p (f a) : ℝ) : ℂ) := by
      exact_mod_cast Finset.prod_nonneg fun a _ => hp_nn (f a)
    exact (HermitianMat.zero_le_iff.mp (MState.pure _).nonneg).smul hnn
  tr := by
    change Complex.re (∑ x : Fin B → d, ∏ a : Fin B, τ.M.mat (x a) (x a)) = 1
    have hprod : (∑ x : Fin B → d, ∏ a : Fin B, τ.M.mat (x a) (x a)) =
        ∏ _a : Fin B, ∑ u : d, τ.M.mat u u := by
      simpa [Fintype.piFinset_univ] using
        (Fintype.prod_sum (fun (_ : Fin B) (u : d) => τ.M.mat u u)).symm
    have htr1 : ∑ u : d, τ.M.mat u u = 1 := by
      have heq : (τ.M.trace : ℂ) = τ.m.trace := by simp
      change τ.m.trace = 1
      rw [← heq, τ.tr]; simp
    rw [hprod, htr1, Finset.prod_const_one, Complex.one_re]

lemma productMState_exp_val_regHerm {B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (τ : MState d) (k : Fin B) (S : HermitianMat d ℂ) :
    (productMState τ B).exp_val (regHerm k S) = τ.exp_val S := by
  change Complex.re ((productMState τ B).m * regOp k S.mat).trace = Complex.re (τ.m * S.mat).trace
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, productMState, MState.m,
    HermitianMat.mat_mk, Matrix.of_apply, regOp_apply]
  have htr1 : ∑ u : d, τ.M.mat u u = 1 := by
    have heq : (τ.M.trace : ℂ) = τ.m.trace := by simp
    change τ.m.trace = 1
    rw [← heq, τ.tr]; simp
  have hinner : ∀ x : Fin B → d,
      (∑ y : Fin B → d, (∏ a : Fin B, τ.M.mat (x a) (y a)) *
        (if ∀ a, a ≠ k → y a = x a then S.mat (y k) (x k) else 0)) =
      (∑ u : d, τ.M.mat (x k) u * S.mat u (x k)) *
        ∏ a ∈ Finset.univ.erase k, τ.M.mat (x a) (x a) := by
    intro x
    rw [← Finset.sum_subset (s₁ := Finset.image (Function.update x k) Finset.univ)
      (Finset.subset_univ _)]
    · rw [Finset.sum_image]
      · have hcond : ∀ u : d, ∀ a : Fin B, a ≠ k → Function.update x k u a = x a :=
          fun u a ha => by simp [Function.update, ha]
        have hrew_u : ∀ u : d,
            (∏ a : Fin B, τ.M.mat (x a) (Function.update x k u a)) *
              (if ∀ a : Fin B, a ≠ k → Function.update x k u a = x a then
                S.mat (Function.update x k u k) (x k) else 0) =
            (∏ a : Fin B, τ.M.mat (x a) (Function.update x k u a)) * S.mat u (x k) := fun u => by
          rw [ite_eq_left (hcond u), Function.update_self]
        simp_rw [hrew_u]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        have herase : (∏ a ∈ Finset.univ.erase k, τ.M.mat (x a) (Function.update x k u a)) =
            ∏ a ∈ Finset.univ.erase k, τ.M.mat (x a) (x a) :=
          Finset.prod_congr rfl fun a ha => by simp [Function.update, (Finset.mem_erase.mp ha).1]
        rw [herase, Function.update_self]; ring
      · intro u₁ _ u₂ _ heq; exact by simpa using congrFun heq k
    · intro y _ hy
      by_cases hcond : ∀ a, a ≠ k → y a = x a
      · exfalso; apply hy
        refine Finset.mem_image.mpr ⟨y k, Finset.mem_univ _, ?_⟩
        funext a
        by_cases ha : a = k
        · subst ha; simp
        · simp [Function.update, ha, (hcond a ha).symm]
      · rw [ite_eq_right hcond, mul_zero]
  simp_rw [hinner]
  have hsplit : (∑ x : Fin B → d, (∑ u : d, τ.M.mat (x k) u * S.mat u (x k)) *
      ∏ a ∈ Finset.univ.erase k, τ.M.mat (x a) (x a)) =
      ∏ a : Fin B, if a = k then (∑ v : d, ∑ u : d, τ.M.mat v u * S.mat u v)
        else ∑ v : d, τ.M.mat v v := by
    have hrew : ∀ x : Fin B → d,
        (∑ u : d, τ.M.mat (x k) u * S.mat u (x k)) *
          ∏ a ∈ Finset.univ.erase k, τ.M.mat (x a) (x a) =
        ∏ a : Fin B, if a = k then ∑ u : d, τ.M.mat (x a) u * S.mat u (x a)
          else τ.M.mat (x a) (x a) := by
      intro x
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun a ha => by simp [(Finset.mem_erase.mp ha).1]
    simp_rw [hrew]
    rw [show (∑ x : Fin B → d, ∏ a : Fin B, if a = k then ∑ u : d, τ.M.mat (x a) u * S.mat u (x a)
        else τ.M.mat (x a) (x a)) =
      ∏ a : Fin B, ∑ v : d, if a = k then ∑ u : d, τ.M.mat v u * S.mat u v
        else τ.M.mat v v from by
      simpa [Fintype.piFinset_univ] using
        (Fintype.prod_sum (fun (a : Fin B) (v : d) =>
          if a = k then ∑ u : d, τ.M.mat v u * S.mat u v else τ.M.mat v v)).symm]
    refine Finset.prod_congr rfl fun a _ => ?_
    by_cases ha : a = k <;> simp [ha]
  rw [hsplit, Finset.prod_eq_single k]
  · simp
  · intro a _ hak
    rw [ite_eq_right hak]
    exact htr1
  · simp

lemma productMState_trace_regOp_mul_diff {B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (τ : MState d) {k l : Fin B} (hkl : k ≠ l) (X Y : Matrix d d ℂ) :
    ((productMState τ B).m * (regOp k X * regOp l Y)).trace =
      (τ.m * X).trace * (τ.m * Y).trace := by
  have htr1 : ∑ u : d, τ.M.mat u u = 1 := by
    have heq : (τ.M.trace : ℂ) = τ.m.trace := by simp
    change τ.m.trace = 1
    rw [← heq, τ.tr]; simp
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, productMState, MState.m,
    HermitianMat.mat_mk, Matrix.of_apply, regOp_mul_diff hkl]
  have hinner : ∀ x : Fin B → d,
      (∑ y : Fin B → d, (∏ a : Fin B, τ.M.mat (x a) (y a)) *
        (if ∀ a, a ≠ k → a ≠ l → y a = x a then X (y k) (x k) * Y (y l) (x l) else 0)) =
      (∑ u : d, τ.M.mat (x k) u * X u (x k)) * (∑ v : d, τ.M.mat (x l) v * Y v (x l)) *
        ∏ a ∈ (Finset.univ.erase k).erase l, τ.M.mat (x a) (x a) := by
    intro x
    let g : d × d → (Fin B → d) := fun uv => Function.update (Function.update x k uv.1) l uv.2
    have hg_inj : Function.Injective g := by
      intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
      have h1 := congrFun heq k
      have h2 := congrFun heq l
      simp [g, Function.update, hkl] at h1 h2
      exact Prod.ext h1 h2
    rw [← Finset.sum_subset (s₁ := Finset.image g Finset.univ) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun a _ b _ h => hg_inj h), Fintype.sum_prod_type]
      have hcond : ∀ u v : d, ∀ a : Fin B, a ≠ k → a ≠ l → g (u, v) a = x a :=
        fun u v a hak hal => by simp [g, Function.update, hak, hal]
      have hgk : ∀ u v : d, g (u, v) k = u := fun u v => by simp [g, Function.update, hkl]
      have hgl : ∀ u v : d, g (u, v) l = v := fun u v => by simp [g]
      have hrew_uv : ∀ u v : d,
          (∏ a : Fin B, τ.M.mat (x a) (g (u, v) a)) *
            (if ∀ a : Fin B, a ≠ k → a ≠ l → g (u, v) a = x a then
              X (g (u, v) k) (x k) * Y (g (u, v) l) (x l) else 0) =
          (∏ a : Fin B, τ.M.mat (x a) (g (u, v) a)) * (X u (x k) * Y v (x l)) := fun u v => by
        rw [ite_eq_left (hcond u v), hgk, hgl]
      simp_rw [hrew_uv]
      have hterm : ∀ u v : d,
          (∏ a : Fin B, τ.M.mat (x a) (g (u, v) a)) * (X u (x k) * Y v (x l)) =
          (τ.M.mat (x k) u * X u (x k)) * (τ.M.mat (x l) v * Y v (x l)) *
            ∏ a ∈ (Finset.univ.erase k).erase l, τ.M.mat (x a) (x a) := by
        intro u v
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩),
          hgk, hgl]
        have herase : (∏ a ∈ (Finset.univ.erase k).erase l, τ.M.mat (x a) (g (u, v) a)) =
            ∏ a ∈ (Finset.univ.erase k).erase l, τ.M.mat (x a) (x a) :=
          Finset.prod_congr rfl fun a ha => by
            have hal := (Finset.mem_erase.mp ha).1
            have hak := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
            rw [hcond u v a hak hal]
        rw [herase]; ring
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    · intro y _ hy
      by_cases hcond : ∀ a, a ≠ k → a ≠ l → y a = x a
      · exfalso; apply hy
        refine Finset.mem_image.mpr ⟨(y k, y l), Finset.mem_univ _, ?_⟩
        funext a
        by_cases hal : a = l
        · subst hal; simp [g]
        · by_cases hak : a = k
          · subst hak; simp [g, Function.update, hkl]
          · simp [g, Function.update, hak, hal, (hcond a hak hal).symm]
      · rw [ite_eq_right hcond, mul_zero]
  simp_rw [hinner]
  have hrew : ∀ x : Fin B → d,
      (∑ u : d, τ.M.mat (x k) u * X u (x k)) * (∑ v : d, τ.M.mat (x l) v * Y v (x l)) *
        ∏ a ∈ (Finset.univ.erase k).erase l, τ.M.mat (x a) (x a) =
      ∏ a : Fin B,
        if a = k then ∑ u : d, τ.M.mat (x a) u * X u (x a)
        else if a = l then ∑ v : d, τ.M.mat (x a) v * Y v (x a)
        else τ.M.mat (x a) (x a) := by
    intro x
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩)]
    simp only [↓reduceIte, Ne.symm hkl]
    rw [mul_assoc]
    congr 1; congr 1
    refine Finset.prod_congr rfl fun a ha => by
      have hal := (Finset.mem_erase.mp ha).1
      have hak := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      simp [hak, hal]
  simp_rw [hrew]
  have hprod := (Fintype.prod_sum (fun (a : Fin B) (w : d) =>
    if a = k then ∑ u : d, τ.M.mat w u * X u w
    else if a = l then ∑ v : d, τ.M.mat w v * Y v w
    else τ.M.mat w w)).symm
  rw [hprod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩)]
  have hrest : (∏ a ∈ (Finset.univ.erase k).erase l, ∑ w : d,
      if a = k then ∑ u : d, τ.M.mat w u * X u w
      else if a = l then ∑ v : d, τ.M.mat w v * Y v w
      else τ.M.mat w w) = 1 := by
    refine Finset.prod_eq_one fun a ha => ?_
    have hal := (Finset.mem_erase.mp ha).1
    have hak := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    simp only [hak, hal, ↓reduceIte]
    exact htr1
  rw [hrest, mul_one]
  simp only [↓reduceIte, Ne.symm hkl]

/-- Single-register total variance `∑_i Var_τ(S_i) = ∑_i (Tr(τ S_i^2) - Tr(τ S_i)^2)`. -/
def regVarSum {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (S : Fin M → HermitianMat d ℂ) (τ : MState d) : ℝ :=
  ∑ i : Fin M, (τ.exp_val (S i ^ 2) - (τ.exp_val (S i)) ^ 2)

/-- Minimum one-register total variance `v = inf_τ ∑_i Var_τ(S_i)`. -/
def minRegVar {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (S : Fin M → HermitianMat d ℂ) : ℝ :=
  sInf (Set.range (regVarSum S))

lemma regVarSum_term_nonneg {d : Type} [Fintype d] [DecidableEq d]
    (S : HermitianMat d ℂ) (τ : MState d) :
    0 ≤ τ.exp_val (S ^ 2) - (τ.exp_val S) ^ 2 := by
  set m : ℝ := τ.exp_val S
  have hsq : (S - m • (1 : HermitianMat d ℂ)) ^ 2 =
      S ^ 2 - (2 * m) • S + (m ^ 2) • (1 : HermitianMat d ℂ) := by
    ext x y
    simp only [HermitianMat.mat_pow, sq, HermitianMat.mat_sub, HermitianMat.mat_add,
      HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hnn : 0 ≤ τ.exp_val ((S - m • (1 : HermitianMat d ℂ)) ^ 2) := by
    refine MState.exp_val_nonneg τ ?_
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
    nth_rw 1 [← (S - m • (1 : HermitianMat d ℂ)).H]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  rw [hsq] at hnn
  change 0 ≤ ⟪τ.M, S ^ 2 - (2 * m) • S + (m ^ 2) • 1⟫ at hnn
  rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right] at hnn
  have h1 : ⟪τ.M, (1 : HermitianMat d ℂ)⟫ = 1 := by simp
  rw [h1] at hnn
  change 0 ≤ τ.exp_val (S ^ 2) - 2 * m * m + m ^ 2 * 1 at hnn
  linarith

lemma regVarSum_nonneg {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (S : Fin M → HermitianMat d ℂ) (τ : MState d) :
    0 ≤ regVarSum S τ :=
  Finset.sum_nonneg fun i _ => regVarSum_term_nonneg (S i) τ

lemma minRegVar_le {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (S : Fin M → HermitianMat d ℂ) (τ : MState d) :
    minRegVar S ≤ regVarSum S τ :=
  csInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact regVarSum_nonneg S σ⟩ ⟨τ, rfl⟩

lemma minRegVar_nonneg {M : ℕ} {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (S : Fin M → HermitianMat d ℂ) :
    0 ≤ minRegVar S := by
  have hne : (Set.range (regVarSum S)).Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty d›
    let φ : Ket d := ⟨fun x => if x = x₀ then 1 else 0, by
      rw [Finset.sum_eq_single x₀]
      · simp
      · intro x _ hx; simp [hx]
      · simp⟩
    exact ⟨regVarSum S (MState.pure φ), MState.pure φ, rfl⟩
  exact le_csInf hne (by rintro _ ⟨σ, rfl⟩; exact regVarSum_nonneg S σ)

lemma productMState_exp_val_spreadOpJ {B M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hB : 0 < B) (S : Fin M → HermitianMat d ℂ) (τ : MState d) :
    (productMState τ B).exp_val (spreadOpJ B S) =
      (1 - 1 / (B : ℝ)) * regVarSum S τ := by
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hBcne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  unfold spreadOpJ regVarSum
  rw [Finset.mul_sum]
  change Complex.re ((productMState τ B).m * (∑ i : Fin M, (batchAvgD B S i - batchAvgA B S i ^ 2)).mat).trace = _
  rw [HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HermitianMat.mat_sub, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have hD : ((productMState τ B).m * (batchAvgD B S i).mat).trace.re = τ.exp_val (S i ^ 2) := by
    unfold batchAvgD
    rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Matrix.mul_smul, Matrix.trace_smul,
      Complex.real_smul, Complex.re_ofReal_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    have hterm : ∀ k : Fin B, ((productMState τ B).m * (regHerm k (S i ^ 2)).mat).trace.re =
        τ.exp_val (S i ^ 2) := fun k => productMState_exp_val_regHerm τ k (S i ^ 2)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hBne]
  have hA2 : ((productMState τ B).m * (batchAvgA B S i ^ 2).mat).trace.re =
      (1 / (B : ℝ)) * τ.exp_val (S i ^ 2) + (1 - 1 / (B : ℝ)) * (τ.exp_val (S i)) ^ 2 := by
    have hmat : (batchAvgA B S i ^ 2).mat =
        (((B : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) •
          ∑ k : Fin B, ∑ l : Fin B, regOp k (S i).mat * regOp l (S i).mat := by
      unfold batchAvgA
      rw [HermitianMat.mat_pow, sq, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have hsc : ∀ (X : Matrix (Fin B → d) (Fin B → d) ℂ),
          ((B : ℝ)⁻¹ * (B : ℝ)⁻¹) • X = (((B : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) • X := fun X => by
        ext a b; simp [sq, Complex.real_smul]
      rw [hsc]; congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => Matrix.mul_sum _ _ _
    rw [hmat, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    have hterm : ∀ k l : Fin B,
        ((productMState τ B).m * (regOp k (S i).mat * regOp l (S i).mat)).trace.re =
        if k = l then τ.exp_val (S i ^ 2) else (τ.exp_val (S i)) ^ 2 := by
      intro k l
      by_cases hkl : k = l
      · subst hkl
        rw [regOp_mul_same, ite_eq_left rfl]
        have h1 := productMState_exp_val_regHerm τ k (S i ^ 2)
        change ((productMState τ B).m * regOp k (S i ^ 2).mat).trace.re = _ at h1
        rw [HermitianMat.mat_pow, sq] at h1
        exact h1
      · simp only [hkl, ↓reduceIte]
        rw [productMState_trace_regOp_mul_diff τ hkl]
        have him : (τ.m * (S i).mat).trace.im = 0 := by
          have hconj : star (τ.m * (S i).mat).trace = (τ.m * (S i).mat).trace := by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (S i).H,
              show τ.mᴴ = τ.m from τ.M.H, Matrix.trace_mul_comm]
          have h := congrArg Complex.im hconj
          simp at h
          linarith
        rw [Complex.mul_re, him, mul_zero, sub_zero, sq]
        rfl
    simp_rw [hterm]
    have hsplit : ∀ k : Fin B,
        (∑ l : Fin B, if k = l then τ.exp_val (S i ^ 2) else (τ.exp_val (S i)) ^ 2) =
        τ.exp_val (S i ^ 2) + ((B : ℝ) - 1) * (τ.exp_val (S i)) ^ 2 := by
      intro k
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [↓reduceIte]
      have herase : (∑ l ∈ Finset.univ.erase k,
          if k = l then τ.exp_val (S i ^ 2) else (τ.exp_val (S i)) ^ 2) =
          ((B : ℝ) - 1) * (τ.exp_val (S i)) ^ 2 := by
        have hcongr : (∑ l ∈ Finset.univ.erase k,
            if k = l then τ.exp_val (S i ^ 2) else (τ.exp_val (S i)) ^ 2) =
            ∑ _l ∈ Finset.univ.erase k, (τ.exp_val (S i)) ^ 2 :=
          Finset.sum_congr rfl fun l hl => by simp [Ne.symm (Finset.mem_erase.mp hl).1]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hB, Nat.cast_one]
      rw [herase]
    simp_rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hBne]
  rw [hD, hA2]
  field_simp [hBne]
  ring

/-- Second-order polynomial product expansion lemma (zero derivatives needed). -/
private lemma finset_prod_poly2 {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c0 c1 c2 : ι → ℂ) (r : ι → ℝ → ℂ) (hr : ∀ a ∈ s, Continuous (r a)) :
    ∃ R : ℝ → ℂ, Continuous R ∧ ∀ t : ℝ,
      (∏ a ∈ s, (c0 a + (t : ℂ) * c1 a + ((t ^ 2 / 2 : ℝ) : ℂ) * c2 a + ((t ^ 3 : ℝ) : ℂ) * r a t)) =
        (∏ a ∈ s, c0 a) +
        (t : ℂ) * (∑ a ∈ s, c1 a * ∏ b ∈ s.erase a, c0 b) +
        ((t ^ 2 / 2 : ℝ) : ℂ) *
          (∑ a ∈ s, c2 a * ∏ b ∈ s.erase a, c0 b +
           ∑ a ∈ s, ∑ b ∈ s.erase a, c1 a * c1 b * ∏ c ∈ (s.erase a).erase b, c0 c) +
        ((t ^ 3 : ℝ) : ℂ) * R t := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, continuous_const, fun t => by simp⟩
  | @insert a s has ih =>
    obtain ⟨R, hR_cont, hR_eq⟩ := ih (fun b hb => hr b (Finset.mem_insert_of_mem hb))
    set P0 : ℂ := ∏ b ∈ s, c0 b
    set P1 : ℂ := ∑ b ∈ s, c1 b * ∏ c ∈ s.erase b, c0 c
    set P2 : ℂ := ∑ b ∈ s, c2 b * ∏ c ∈ s.erase b, c0 c +
      ∑ b ∈ s, ∑ c ∈ s.erase b, c1 b * c1 c * ∏ e ∈ (s.erase b).erase c, c0 e
    let R' : ℝ → ℂ := fun t =>
      r a t * (P0 + (t : ℂ) * P1 + ((t ^ 2 / 2 : ℝ) : ℂ) * P2 + ((t ^ 3 : ℝ) : ℂ) * R t) +
      (c0 a + (t : ℂ) * c1 a + ((t ^ 2 / 2 : ℝ) : ℂ) * c2 a) * R t +
      ((1 / 2 : ℝ) : ℂ) * (c1 a * P2 + c2 a * P1) +
      ((t / 4 : ℝ) : ℂ) * (c2 a * P2)
    have hR'_cont : Continuous R' := by
      have hra : Continuous (r a) := hr a (Finset.mem_insert_self a s)
      dsimp [R']
      fun_prop
    refine ⟨R', hR'_cont, fun t => ?_⟩
    rw [Finset.prod_insert has, hR_eq t]
    have hP0_ins : (∏ b ∈ insert a s, c0 b) = c0 a * P0 := Finset.prod_insert has
    have hP1_ins : (∑ b ∈ insert a s, c1 b * ∏ c ∈ (insert a s).erase b, c0 c) =
        c1 a * P0 + c0 a * P1 := by
      rw [Finset.sum_insert has, Finset.erase_insert has]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hba : b ≠ a := fun h => has (h ▸ hb)
      rw [Finset.erase_insert_of_ne hba.symm, Finset.prod_insert (by simp [has])]
      ring
    have hP2_ins :
        (∑ b ∈ insert a s, c2 b * ∏ c ∈ (insert a s).erase b, c0 c +
         ∑ b ∈ insert a s, ∑ c ∈ (insert a s).erase b,
           c1 b * c1 c * ∏ e ∈ ((insert a s).erase b).erase c, c0 e) =
        c2 a * P0 + 2 * c1 a * P1 + c0 a * P2 := by
      have h1 : (∑ b ∈ insert a s, c2 b * ∏ c ∈ (insert a s).erase b, c0 c) =
          c2 a * P0 + c0 a * ∑ b ∈ s, c2 b * ∏ c ∈ s.erase b, c0 c := by
        rw [Finset.sum_insert has, Finset.erase_insert has]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hba : b ≠ a := fun h => has (h ▸ hb)
        rw [Finset.erase_insert_of_ne hba.symm, Finset.prod_insert (by simp [has])]; ring
      have h2 : (∑ b ∈ insert a s, ∑ c ∈ (insert a s).erase b,
            c1 b * c1 c * ∏ e ∈ ((insert a s).erase b).erase c, c0 e) =
          2 * c1 a * P1 + c0 a * ∑ b ∈ s, ∑ c ∈ s.erase b,
            c1 b * c1 c * ∏ e ∈ (s.erase b).erase c, c0 e := by
        rw [Finset.sum_insert has, Finset.erase_insert has]
        have hfirst : (∑ c ∈ s, c1 a * c1 c * ∏ e ∈ s.erase c, c0 e) = c1 a * P1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
        have hrest : (∑ b ∈ s, ∑ c ∈ (insert a s).erase b,
              c1 b * c1 c * ∏ e ∈ ((insert a s).erase b).erase c, c0 e) =
            c1 a * P1 + c0 a * ∑ b ∈ s, ∑ c ∈ s.erase b,
              c1 b * c1 c * ∏ e ∈ (s.erase b).erase c, c0 e := by
          have hterm : ∀ b ∈ s,
              (∑ c ∈ (insert a s).erase b,
                c1 b * c1 c * ∏ e ∈ ((insert a s).erase b).erase c, c0 e) =
              c1 a * (c1 b * ∏ e ∈ s.erase b, c0 e) +
              c0 a * ∑ c ∈ s.erase b, c1 b * c1 c * ∏ e ∈ (s.erase b).erase c, c0 e := by
            intro b hb
            have hba : b ≠ a := fun h => has (h ▸ hb)
            rw [Finset.erase_insert_of_ne hba.symm, Finset.sum_insert (by simp [has]),
              Finset.erase_insert (by simp [has])]
            congr 1
            · ring
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c hc => ?_
              have hca : c ≠ a := fun h => has (h ▸ Finset.mem_of_mem_erase hc)
              rw [Finset.erase_insert_of_ne hca.symm, Finset.prod_insert (by simp [has])]; ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [hfirst, hrest]; ring
      rw [h1, h2]; dsimp [P2]; ring
    rw [hP0_ins, hP1_ins, hP2_ins]
    dsimp [R']
    push_cast
    ring

/-- Local positivity of a smooth cubic remainder `q1 t + q2 t^2 + t^3 R(t) ≥ 0` near `0`
    forces `q1 = 0` and `q2 ≥ 0`. -/
private lemma local_nonneg_poly2 {q1 q2 : ℝ} {R : ℝ → ℝ} (hR : Continuous R)
    {ε : ℝ} (hε : 0 < ε) (hpos : ∀ t : ℝ, |t| < ε → 0 ≤ q1 * t + q2 * t ^ 2 + t ^ 3 * R t) :
    q1 = 0 ∧ 0 ≤ q2 := by
  have hcomp : IsCompact (Icc (-ε / 2) (ε / 2)) := isCompact_Icc
  have hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (-ε / 2) (ε / 2), |R t| ≤ M := by
    have hne : (Icc (-ε / 2) (ε / 2)).Nonempty := ⟨0, by constructor <;> linarith⟩
    obtain ⟨t₀, _, ht₀⟩ := hcomp.exists_isMaxOn hne hR.abs.continuousOn
    exact ⟨|R t₀|, abs_nonneg _, fun t ht => ht₀ ht⟩
  obtain ⟨M, hM_nn, hM⟩ := hbd
  have hq1 : q1 = 0 := by
    by_contra hne
    set δ : ℝ := min (ε / 2) (min 1 (|q1| / (2 * (|q2| + M + 1))))
    have hdenom_pos : 0 < |q2| + M + 1 := by positivity
    have hδ_pos : 0 < δ := by
      refine lt_min (by linarith) (lt_min one_pos (div_pos (abs_pos.mpr hne) (by linarith)))
    have hδ_le_half : δ ≤ ε / 2 := min_le_left _ _
    have hδ_le_one : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le_ratio : δ ≤ |q1| / (2 * (|q2| + M + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    set t : ℝ := if q1 < 0 then δ else -δ
    have ht_abs : |t| = δ := by
      dsimp [t]; split_ifs <;> simp [abs_of_pos hδ_pos]
    have ht_lt : |t| < ε := by rw [ht_abs]; linarith
    have ht_mem : t ∈ Icc (-ε / 2) (ε / 2) := by
      have h := abs_le.mp (show |t| ≤ ε / 2 by rw [ht_abs]; exact hδ_le_half)
      exact ⟨by linarith [h.1], h.2⟩
    have hq1t : q1 * t = -(|q1| * δ) := by
      dsimp [t]; split_ifs with hlt
      · rw [abs_of_neg hlt]; ring
      · rw [abs_of_nonneg (not_lt.mp hlt)]; ring
    have hrem : q2 * t ^ 2 + t ^ 3 * R t ≤ (|q2| + M) * δ ^ 2 := by
      have h1 : q2 * t ^ 2 ≤ |q2| * δ ^ 2 := by
        have ht2 : t ^ 2 = δ ^ 2 := by rw [← sq_abs, ht_abs]
        rw [ht2]
        exact mul_le_mul_of_nonneg_right (le_abs_self q2) (sq_nonneg δ)
      have h2 : t ^ 3 * R t ≤ M * δ ^ 2 := by
        have ha : |t ^ 3 * R t| ≤ M * δ ^ 2 := by
          rw [abs_mul, abs_pow, ht_abs]
          have hδ3 : δ ^ 3 ≤ δ ^ 2 := by nlinarith [hδ_pos, hδ_le_one]
          calc δ ^ 3 * |R t| ≤ δ ^ 3 * M := mul_le_mul_of_nonneg_left (hM t ht_mem) (by positivity)
            _ ≤ δ ^ 2 * M := mul_le_mul_of_nonneg_right hδ3 hM_nn
            _ = M * δ ^ 2 := mul_comm _ _
        exact (le_abs_self _).trans ha
      linarith
    have hstep := hpos t ht_lt
    have hlt_zero : q1 * t + q2 * t ^ 2 + t ^ 3 * R t < 0 := by
      have h1 : (|q2| + M + 1) * δ ≤ |q1| / 2 := by
        have := (le_div_iff₀ (show (0 : ℝ) < 2 * (|q2| + M + 1) by linarith)).mp hδ_le_ratio
        linarith
      have h2 : (|q2| + M) * δ ^ 2 < |q1| * δ := by
        have : (|q2| + M) * δ < |q1| := by nlinarith [hδ_pos, abs_pos.mpr hne]
        nlinarith [hδ_pos]
      linarith
    linarith
  refine ⟨hq1, ?_⟩
  by_contra hlt
  push Not at hlt
  set t : ℝ := min (ε / 2) ((-q2) / (2 * (M + 1)))
  have ht_pos : 0 < t := lt_min (by linarith) (div_pos (by linarith) (by linarith))
  have ht_le_half : t ≤ ε / 2 := min_le_left _ _
  have ht_le_ratio : t ≤ (-q2) / (2 * (M + 1)) := min_le_right _ _
  have ht_lt : |t| < ε := by rw [abs_of_pos ht_pos]; linarith
  have ht_mem : t ∈ Icc (-ε / 2) (ε / 2) := ⟨by linarith, ht_le_half⟩
  have hstep := hpos t ht_lt
  rw [hq1, zero_mul, zero_add] at hstep
  have hRt : t * R t ≤ M * t := by
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM t ht_mem)) ht_pos.le
    linarith
  have hMt : M * t ≤ (-q2) / 2 := by
    have h1 := (le_div_iff₀ (show (0 : ℝ) < 2 * (M + 1) by linarith)).mp ht_le_ratio
    nlinarith [ht_pos]
  have hdiv : 0 ≤ q2 + t * R t := by
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have hfac : q2 * t ^ 2 + t ^ 3 * R t = t ^ 2 * (q2 + t * R t) := by ring
    rw [hfac] at hstep
    exact nonneg_of_mul_nonneg_right hstep ht2
  linarith

/-- Argmax product-vector derivative inequalities for `1`-local Hermitian sums (`app_keep.tex:155–163`):
    If `Φ = ⨂_a φ_a` maximizes `c = Re ⟨Φ, ψ⟩ > 0` over unit product vectors and
    `H = ∑_a H_a^{(a)}`, then `L(H) = ⟨H⟩_Φ` and `L(H^2) ≤ ⟨H^2⟩_Φ + Var_Φ(H)`. -/
private lemma argmax_prodVec_moment_bounds {B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (ψ : EuclideanSpace ℂ (Fin B → d))
    (φ : Fin B → EuclideanSpace ℂ d) (hφ_unit : ∀ a, ‖φ a‖ = 1)
    {c : ℝ} (hc_pos : 0 < c) (hc_eq : (inner ℂ (prodVec φ) ψ).re = c)
    (hmax : ∀ χ : Fin B → EuclideanSpace ℂ d, (∀ a, ‖χ a‖ = 1) → (inner ℂ (prodVec χ) ψ).re ≤ c)
    (H_a : Fin B → HermitianMat d ℂ) :
    let H : Matrix (Fin B → d) (Fin B → d) ℂ := ∑ a : Fin B, regOp a (H_a a).mat
    let L : Matrix (Fin B → d) (Fin B → d) ℂ → ℝ := fun K =>
      (inner ℂ (prodVec φ) (WithLp.toLp 2 (K *ᵥ ψ.ofLp))).re / c
    L H = (vecExpVal (prodVec φ) H).re ∧
    L (H * H) ≤ (vecExpVal (prodVec φ) (H * H)).re +
      ((vecExpVal (prodVec φ) (H * H)).re - ((vecExpVal (prodVec φ) H).re) ^ 2) := by
  intro H L
  have hH_herm : H.IsHermitian := by
    show (∑ a : Fin B, regOp a (H_a a).mat)ᴴ = ∑ a : Fin B, regOp a (H_a a).mat
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => regOp_hermitian a (H_a a).H
  -- Quadratic perturbation on each register: `φ_a(t) = (I + t H_a + (t^2/2) H_a^2) φ_a`.
  let φt : ℝ → Fin B → EuclideanSpace ℂ d := fun t a =>
    WithLp.toLp 2 ((φ a).ofLp + (t : ℂ) • ((H_a a).mat *ᵥ (φ a).ofLp) +
      ((t ^ 2 / 2 : ℝ) : ℂ) • (((H_a a).mat * (H_a a).mat) *ᵥ (φ a).ofLp))
  let Φt : ℝ → EuclideanSpace ℂ (Fin B → d) := fun t => prodVec (φt t)
  let u : ℝ → ℝ := fun t => (inner ℂ (Φt t) ψ).re / c
  let N : ℝ → ℝ := fun t => ‖Φt t‖ ^ 2
  -- Expand `u(t) = 1 + L(H) t + (t^2 / 2) L(H^2) + t^3 R_u(t)`
  have hu_exp : ∃ Ru : ℝ → ℝ, Continuous Ru ∧ ∀ t : ℝ,
      u t = 1 + L H * t + (t ^ 2 / 2) * L (H * H) + t ^ 3 * Ru t := by
    have hcoord : ∀ x : Fin B → d, ∃ Rx : ℝ → ℂ, Continuous Rx ∧ ∀ t : ℝ,
        (Φt t).ofLp x =
          (prodVec φ).ofLp x +
          (t : ℂ) * (H *ᵥ (prodVec φ).ofLp) x +
          ((t ^ 2 / 2 : ℝ) : ℂ) * ((H * H) *ᵥ (prodVec φ).ofLp) x +
          ((t ^ 3 : ℝ) : ℂ) * Rx t := by
      intro x
      obtain ⟨Rx, hRx_cont, hRx⟩ := finset_prod_poly2 Finset.univ
        (fun a => (φ a).ofLp (x a))
        (fun a => ((H_a a).mat *ᵥ (φ a).ofLp) (x a))
        (fun a => (((H_a a).mat * (H_a a).mat) *ᵥ (φ a).ofLp) (x a))
        (fun _ _ => 0) (fun _ _ => continuous_const)
      refine ⟨Rx, hRx_cont, fun t => ?_⟩
      have hlhs : (Φt t).ofLp x =
          ∏ a : Fin B, ((φ a).ofLp (x a) + (t : ℂ) * ((H_a a).mat *ᵥ (φ a).ofLp) (x a) +
            ((t ^ 2 / 2 : ℝ) : ℂ) * (((H_a a).mat * (H_a a).mat) *ᵥ (φ a).ofLp) (x a) +
            ((t ^ 3 : ℝ) : ℂ) * 0) := by
        simp only [Φt, prodVec, φt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]
      have hterm1 : (∑ a : Fin B, ((H_a a).mat *ᵥ (φ a).ofLp) (x a) *
            ∏ b ∈ Finset.univ.erase a, (φ b).ofLp (x b)) = (H *ᵥ (prodVec φ).ofLp) x := by
        symm
        simp only [H, Matrix.sum_mulVec, Finset.sum_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [regOp_mulVec_prodVec]
        simp only [prodVec]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
        congr 1
        · simp [Function.update]
        · refine Finset.prod_congr rfl fun b hb => by
            simp [Function.update, (Finset.mem_erase.mp hb).1]
      have hterm2 : (∑ a : Fin B, (((H_a a).mat * (H_a a).mat) *ᵥ (φ a).ofLp) (x a) *
              ∏ b ∈ Finset.univ.erase a, (φ b).ofLp (x b) +
            ∑ a : Fin B, ∑ b ∈ Finset.univ.erase a,
              ((H_a a).mat *ᵥ (φ a).ofLp) (x a) * ((H_a b).mat *ᵥ (φ b).ofLp) (x b) *
                ∏ c ∈ (Finset.univ.erase a).erase b, (φ c).ofLp (x c)) =
          ((H * H) *ᵥ (prodVec φ).ofLp) x := by
        symm
        have hHH : (H * H) *ᵥ (prodVec φ).ofLp =
            (∑ a : Fin B, regOp a ((H_a a).mat * (H_a a).mat) *ᵥ (prodVec φ).ofLp) +
            ∑ a : Fin B, ∑ b ∈ Finset.univ.erase a,
              (regOp a (H_a a).mat * regOp b (H_a b).mat) *ᵥ (prodVec φ).ofLp := by
          dsimp [H]
          rw [Finset.sum_mul, Matrix.sum_mulVec, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mulVec, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            regOp_mul_same]
        rw [hHH, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
        congr 1
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [regOp_mulVec_prodVec]; simp only [prodVec]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
          congr 1
          · simp [Function.update]
          · refine Finset.prod_congr rfl fun b hb => by
              simp [Function.update, (Finset.mem_erase.mp hb).1]
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_apply]
          refine Finset.sum_congr rfl fun b hb => ?_
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          rw [← Matrix.mulVec_mulVec, regOp_mulVec_prodVec, regOp_mulVec_prodVec]
          simp only [prodVec]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
            ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)]
          let vb : EuclideanSpace ℂ d := WithLp.toLp 2 ((H_a b).mat *ᵥ (φ b).ofLp)
          let φb : Fin B → EuclideanSpace ℂ d := Function.update φ b vb
          let va : EuclideanSpace ℂ d := WithLp.toLp 2 ((H_a a).mat *ᵥ (φb a).ofLp)
          have hfa : Function.update φb a va a = WithLp.toLp 2 ((H_a a).mat *ᵥ (φ a).ofLp) := by
            simp [va, φb, Function.update, Ne.symm hba]
          have hfb : Function.update φb a va b = vb := by
            simp [φb, Function.update, hba]
          have hrest : (∏ e ∈ (Finset.univ.erase a).erase b,
              (Function.update φb a va e).ofLp (x e)) =
              ∏ e ∈ (Finset.univ.erase a).erase b, (φ e).ofLp (x e) :=
            Finset.prod_congr rfl fun e he => by
              have heb := (Finset.mem_erase.mp he).1
              have hea := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
              simp [φb, Function.update, hea, heb]
          change (Function.update φb a va a).ofLp (x a) *
              ((Function.update φb a va b).ofLp (x b) *
                ∏ e ∈ (Finset.univ.erase a).erase b, (Function.update φb a va e).ofLp (x e)) = _
          rw [hfa, hfb, hrest]; dsimp [vb]; ring
      rw [hlhs, hRx t, hterm1, hterm2]
      rfl
    choose Rx hRx_cont hRx_eq using hcoord
    let Ru : ℝ → ℝ := fun t =>
      ((∑ x : Fin B → d, ψ.ofLp x * star (Rx x t)).re) / c
    have hRu_cont : Continuous Ru :=
      (Complex.continuous_re.comp (continuous_finsetSum _ fun x _ =>
        continuous_const.mul (continuous_star.comp (hRx_cont x)))).div_const c
    refine ⟨Ru, hRu_cont, fun t => ?_⟩
    have hinner : inner ℂ (Φt t) ψ =
        inner ℂ (prodVec φ) ψ +
        (t : ℂ) * inner ℂ (prodVec φ) (WithLp.toLp 2 (H *ᵥ ψ.ofLp)) +
        ((t ^ 2 / 2 : ℝ) : ℂ) * inner ℂ (prodVec φ) (WithLp.toLp 2 ((H * H) *ᵥ ψ.ofLp)) +
        ((t ^ 3 : ℝ) : ℂ) * ∑ x : Fin B → d, ψ.ofLp x * star (Rx x t) := by
      have hH_adj : inner ℂ (WithLp.toLp 2 (H *ᵥ (prodVec φ).ofLp)) ψ =
          inner ℂ (prodVec φ) (WithLp.toLp 2 (H *ᵥ ψ.ofLp)) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec,
          Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have hxy : star (H y x) = H x y := by
          simpa [Matrix.conjTranspose_apply] using congrFun₂ hH_herm x y
        rw [hxy]; ring
      have hH2_adj : inner ℂ (WithLp.toLp 2 ((H * H) *ᵥ (prodVec φ).ofLp)) ψ =
          inner ℂ (prodVec φ) (WithLp.toLp 2 ((H * H) *ᵥ ψ.ofLp)) := by
        have hH2 : (H * H).IsHermitian := by
          show (H * H)ᴴ = H * H
          rw [Matrix.conjTranspose_mul, hH_herm]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec,
          Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have hxy : star ((H * H) y x) = (H * H) x y := by
          simpa [Matrix.conjTranspose_apply] using congrFun₂ hH2 x y
        rw [hxy]; ring
      rw [← hH_adj, ← hH2_adj]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
      have hterm_x : ∀ x : Fin B → d,
          ψ.ofLp x * star ((Φt t).ofLp x) =
            ψ.ofLp x * star ((prodVec φ).ofLp x) +
            (t : ℂ) * (ψ.ofLp x * star ((H *ᵥ (prodVec φ).ofLp) x)) +
            ((t ^ 2 / 2 : ℝ) : ℂ) * (ψ.ofLp x * star (((H * H) *ᵥ (prodVec φ).ofLp) x)) +
            ((t ^ 3 : ℝ) : ℂ) * (ψ.ofLp x * star (Rx x t)) := fun x => by
        rw [hRx_eq x t]
        simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      simp_rw [hterm_x, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp [u, L, Ru]
    rw [hinner]
    simp only [Complex.add_re, Complex.re_ofReal_mul, hc_eq, Complex.star_def]
    field_simp [hc_pos.ne']
  -- Expand `N(t) = 1 + 2 ⟨H⟩_Φ t + 2 ⟨H^2⟩_Φ t^2 + t^3 R_N(t)`
  have hN_exp : ∃ RN : ℝ → ℝ, Continuous RN ∧ ∀ t : ℝ,
      N t = 1 + 2 * (vecExpVal (prodVec φ) H).re * t +
        2 * (vecExpVal (prodVec φ) (H * H)).re * t ^ 2 + t ^ 3 * RN t := by
    have hfac : ∀ a : Fin B, ∃ ra : ℝ → ℂ, Continuous ra ∧ ∀ t : ℝ,
        ((‖φt t a‖ ^ 2 : ℝ) : ℂ) =
          1 + (t : ℂ) * (2 * ((vecExpVal (φ a) (H_a a).mat).re : ℂ)) +
          ((t ^ 2 / 2 : ℝ) : ℂ) * (4 * ((vecExpVal (φ a) ((H_a a).mat * (H_a a).mat)).re : ℂ)) +
          ((t ^ 3 : ℝ) : ℂ) * ra t := by
      intro a
      let M1 := (H_a a).mat
      let M2 := M1 * M1
      have hM1H : M1ᴴ = M1 := (H_a a).H
      have hM2H : M2ᴴ = M2 := by rw [Matrix.conjTranspose_mul, hM1H]
      let ra : ℝ → ℂ := fun t =>
        vecExpVal (φ a) (M1 * M2) + ((t / 4 : ℝ) : ℂ) * vecExpVal (φ a) (M2 * M2)
      have hra_cont : Continuous ra :=
        continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.div_const 4)).mul continuous_const)
      refine ⟨ra, hra_cont, fun t => ?_⟩
      have hnsq : ((‖φt t a‖ ^ 2 : ℝ) : ℂ) = inner ℂ (φt t a) (φt t a) := by
        rw [inner_self_eq_norm_sq_to_K]; simp
      rw [hnsq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      have h00 : star (φ a).ofLp ⬝ᵥ (φ a).ofLp = 1 := by
        have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (φ a)
        rw [hφ_unit a, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
        simpa using this
      have h01 : star (φ a).ofLp ⬝ᵥ (M1 *ᵥ (φ a).ofLp) = ((vecExpVal (φ a) M1).re : ℂ) :=
        Complex.ext rfl (vecExpVal_hermitian_im (φ a) hM1H)
      have h10 : star (M1 *ᵥ (φ a).ofLp) ⬝ᵥ (φ a).ofLp = ((vecExpVal (φ a) M1).re : ℂ) := by
        have h := vecExpVal_mul (φ a) M1 1
        rw [hM1H, Matrix.mul_one, Matrix.one_mulVec] at h
        rw [← h]
        exact Complex.ext rfl (vecExpVal_hermitian_im (φ a) hM1H)
      have h11 : star (M1 *ᵥ (φ a).ofLp) ⬝ᵥ (M1 *ᵥ (φ a).ofLp) =
          ((vecExpVal (φ a) M2).re : ℂ) := by
        have := vecExpVal_mul (φ a) M1 M1
        rw [hM1H] at this
        rw [← this]
        exact Complex.ext rfl (vecExpVal_hermitian_im (φ a) hM2H)
      have h02 : star (φ a).ofLp ⬝ᵥ (M2 *ᵥ (φ a).ofLp) = ((vecExpVal (φ a) M2).re : ℂ) :=
        Complex.ext rfl (vecExpVal_hermitian_im (φ a) hM2H)
      have h20 : star (M2 *ᵥ (φ a).ofLp) ⬝ᵥ (φ a).ofLp = ((vecExpVal (φ a) M2).re : ℂ) := by
        have := vecExpVal_mul (φ a) M2 1
        rw [hM2H, Matrix.mul_one, Matrix.one_mulVec] at this
        rw [← this]
        exact Complex.ext rfl (vecExpVal_hermitian_im (φ a) hM2H)
      have h12 : star (M1 *ᵥ (φ a).ofLp) ⬝ᵥ (M2 *ᵥ (φ a).ofLp) = vecExpVal (φ a) (M1 * M2) := by
        have := vecExpVal_mul (φ a) M1 M2; rw [hM1H] at this; exact this.symm
      have h21 : star (M2 *ᵥ (φ a).ofLp) ⬝ᵥ (M1 *ᵥ (φ a).ofLp) = vecExpVal (φ a) (M1 * M2) := by
        have := vecExpVal_mul (φ a) M2 M1
        rw [hM2H, show M2 * M1 = M1 * M2 from by simp [M2, Matrix.mul_assoc]] at this
        exact this.symm
      have h22 : star (M2 *ᵥ (φ a).ofLp) ⬝ᵥ (M2 *ᵥ (φ a).ofLp) = vecExpVal (φ a) (M2 * M2) := by
        have := vecExpVal_mul (φ a) M2 M2; rw [hM2H] at this; exact this.symm
      change star ((φ a).ofLp + (t : ℂ) • (M1 *ᵥ (φ a).ofLp) + ((t ^ 2 / 2 : ℝ) : ℂ) • (M2 *ᵥ (φ a).ofLp)) ⬝ᵥ
          ((φ a).ofLp + (t : ℂ) • (M1 *ᵥ (φ a).ofLp) + ((t ^ 2 / 2 : ℝ) : ℂ) • (M2 *ᵥ (φ a).ofLp)) = _
      simp only [star_add, star_smul, Complex.star_def, Complex.conj_ofReal,
        add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        h00, h01, h10, h11, h02, h20, h12, h21, h22]
      dsimp [ra]
      push_cast
      ring
    choose ra hra_cont hra_eq using hfac
    obtain ⟨RNc, hRNc_cont, hRNc_eq⟩ := finset_prod_poly2 Finset.univ
      (fun _ : Fin B => (1 : ℂ))
      (fun a => 2 * ((vecExpVal (φ a) (H_a a).mat).re : ℂ))
      (fun a => 4 * ((vecExpVal (φ a) ((H_a a).mat * (H_a a).mat)).re : ℂ))
      ra (fun a _ => hra_cont a)
    refine ⟨fun t => (RNc t).re, Complex.continuous_re.comp hRNc_cont, fun t => ?_⟩
    have hNc : ((N t : ℝ) : ℂ) = ∏ a : Fin B, ((‖φt t a‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [N, Φt]
      rw [prodVec_norm_sq, Complex.ofReal_prod]
    have hsum1 : (vecExpVal (prodVec φ) H).re = ∑ a : Fin B, (vecExpVal (φ a) (H_a a).mat).re := by
      have hlin : vecExpVal (prodVec φ) H = ∑ a : Fin B, vecExpVal (prodVec φ) (regOp a (H_a a).mat) := by
        simp only [H, vecExpVal, Matrix.sum_mulVec, dotProduct_sum]
      rw [hlin, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => by rw [vecExpVal_prodVec_regOp φ hφ_unit]
    have hsum2 : (vecExpVal (prodVec φ) (H * H)).re =
        (∑ a : Fin B, (vecExpVal (φ a) ((H_a a).mat * (H_a a).mat)).re) +
        ∑ a : Fin B, ∑ b ∈ Finset.univ.erase a,
          (vecExpVal (φ a) (H_a a).mat).re * (vecExpVal (φ b) (H_a b).mat).re := by
      have hHH : H * H = (∑ a : Fin B, regOp a ((H_a a).mat * (H_a a).mat)) +
          ∑ a : Fin B, ∑ b ∈ Finset.univ.erase a, regOp a (H_a a).mat * regOp b (H_a b).mat := by
        dsimp [H]
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), regOp_mul_same]
      rw [hHH, vecExpVal_add, Complex.add_re]
      congr 1
      · have hlin : vecExpVal (prodVec φ) (∑ a : Fin B, regOp a ((H_a a).mat * (H_a a).mat)) =
            ∑ a : Fin B, vecExpVal (prodVec φ) (regOp a ((H_a a).mat * (H_a a).mat)) := by
          simp only [vecExpVal, Matrix.sum_mulVec, dotProduct_sum]
        rw [hlin, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => by rw [vecExpVal_prodVec_regOp φ hφ_unit]
      · have hlin : vecExpVal (prodVec φ) (∑ a : Fin B, ∑ b ∈ Finset.univ.erase a,
              regOp a (H_a a).mat * regOp b (H_a b).mat) =
            ∑ a : Fin B, ∑ b ∈ Finset.univ.erase a,
              vecExpVal (prodVec φ) (regOp a (H_a a).mat * regOp b (H_a b).mat) := by
          simp only [vecExpVal, Matrix.sum_mulVec, dotProduct_sum]
        rw [hlin, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hba : b ≠ a := (Finset.mem_erase.mp hb).1
        rw [vecExpVal_prodVec_regOp_mul_diff φ hφ_unit (Ne.symm hba), Complex.mul_re,
          vecExpVal_hermitian_im (φ a) (H_a a).H, vecExpVal_hermitian_im (φ b) (H_a b).H]
        ring
    have hprod_eq : (∏ a : Fin B, ((‖φt t a‖ ^ 2 : ℝ) : ℂ)) =
        1 + (t : ℂ) * (2 * ((vecExpVal (prodVec φ) H).re : ℂ)) +
        ((t ^ 2 / 2 : ℝ) : ℂ) * (4 * ((vecExpVal (prodVec φ) (H * H)).re : ℂ)) +
        ((t ^ 3 : ℝ) : ℂ) * RNc t := by
      simp_rw [fun a => hra_eq a t]
      rw [hRNc_eq t]
      simp only [Finset.prod_const_one, mul_one, ← Finset.mul_sum]
      congr 1; congr 1
      · congr 1; rw [hsum1, Complex.ofReal_sum]
      · congr 1; rw [hsum2, Complex.ofReal_add, Complex.ofReal_sum, mul_add]
        congr 1
        simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hre := congrArg Complex.re (hNc.trans hprod_eq)
    simp only [Complex.ofReal_re, Complex.add_re, Complex.re_ofReal_mul, Complex.one_re,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num] at hre
    linarith
  -- Show `N(t) - u(t)^2 ≥ 0` on a neighborhood of `0`
  obtain ⟨Ru, hRu_cont, hRu_eq⟩ := hu_exp
  obtain ⟨RN, hRN_cont, hRN_eq⟩ := hN_exp
  have hu_cont : Continuous u := by
    have hfun : u = fun t => 1 + L H * t + (t ^ 2 / 2) * L (H * H) + t ^ 3 * Ru t := funext hRu_eq
    rw [hfun]; fun_prop
  have hφt_cont : ∀ a : Fin B, Continuous (fun t : ℝ => ‖φt t a‖) := by
    intro a
    refine Continuous.norm ?_
    refine (PiLp.continuous_toLp 2 (fun _ : d => ℂ)).comp (continuous_pi fun x => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hc1 : Continuous (fun t : ℝ => (t : ℂ)) := Complex.continuous_ofReal
    have hc2 : Continuous (fun t : ℝ => ((t ^ 2 / 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_pow 2).div_const 2)
    exact (continuous_const.add (hc1.mul continuous_const)).add (hc2.mul continuous_const)
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → 0 ≤ u t ∧ ∀ a : Fin B, 0 < ‖φt t a‖ := by
    have hu0 : 0 < u 0 := by rw [hRu_eq 0]; norm_num
    have hopen_u : IsOpen {t : ℝ | 0 < u t} := isOpen_lt continuous_const hu_cont
    have hopen_a : ∀ a : Fin B, IsOpen {t : ℝ | 0 < ‖φt t a‖} :=
      fun a => isOpen_lt continuous_const (hφt_cont a)
    have h0_a : ∀ a : Fin B, 0 < ‖φt 0 a‖ := fun a => by
      have h0 : φt 0 a = φ a := by ext x; simp [φt]
      rw [h0, hφ_unit a]; exact zero_lt_one
    have hopen : IsOpen ({t : ℝ | 0 < u t} ∩ ⋂ a : Fin B, {t : ℝ | 0 < ‖φt t a‖}) :=
      hopen_u.inter (isOpen_iInter_of_finite hopen_a)
    have hmem : (0 : ℝ) ∈ ({t : ℝ | 0 < u t} ∩ ⋂ a : Fin B, {t : ℝ | 0 < ‖φt t a‖}) :=
      ⟨hu0, mem_iInter.mpr h0_a⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem
    refine ⟨ε, hε, fun t ht => ?_⟩
    have hmt : t ∈ Metric.ball (0 : ℝ) ε := by simpa [Real.dist_eq] using ht
    have hres := hball hmt
    exact ⟨hres.1.le, fun a => mem_iInter.mp hres.2 a⟩
  obtain ⟨ε, hε, hlocal⟩ := hε_exists
  have hq_nonneg : ∀ t : ℝ, |t| < ε → 0 ≤ N t - u t ^ 2 := by
    intro t ht
    obtain ⟨hu_nn, hnorm_pos⟩ := hlocal t ht
    let χ : Fin B → EuclideanSpace ℂ d := fun a => ((‖φt t a‖⁻¹ : ℝ) : ℂ) • φt t a
    have hχ_unit : ∀ a, ‖χ a‖ = 1 := fun a => by
      dsimp [χ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hnorm_pos a)),
        inv_mul_cancel₀ (hnorm_pos a).ne']
    have hprod_scale : prodVec χ = (((∏ a : Fin B, ‖φt t a‖)⁻¹ : ℝ) : ℂ) • Φt t := by
      ext x
      simp only [prodVec, χ, Φt, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Finset.prod_mul_distrib, Complex.ofReal_inv, Complex.ofReal_prod, Finset.prod_inv_distrib]
    have hprod_pos : 0 < ∏ a : Fin B, ‖φt t a‖ := Finset.prod_pos fun a _ => hnorm_pos a
    have hle_c := hmax χ hχ_unit
    rw [hprod_scale, inner_smul_left] at hle_c
    simp only [Complex.conj_ofReal, Complex.re_ofReal_mul] at hle_c
    have hu_le : u t ≤ ∏ a : Fin B, ‖φt t a‖ := by
      dsimp [u]
      rw [div_le_iff₀ hc_pos]
      have := mul_le_mul_of_nonneg_left hle_c hprod_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hprod_pos.ne', one_mul] at this
      linarith
    have hN_eq : N t = (∏ a : Fin B, ‖φt t a‖) ^ 2 := by
      dsimp [N, Φt]
      rw [prodVec_norm_sq, Finset.prod_pow]
    rw [hN_eq]
    nlinarith [hu_nn, hu_le]
  -- Write `N t - u t ^ 2 = q1 t + q2 t^2 + t^3 Rq(t)` and apply `local_nonneg_poly2`
  let q1 : ℝ := 2 * (vecExpVal (prodVec φ) H).re - 2 * L H
  let q2 : ℝ := 2 * (vecExpVal (prodVec φ) (H * H)).re - (L H) ^ 2 - L (H * H)
  let Rq : ℝ → ℝ := fun t =>
    RN t - 2 * Ru t - L H * L (H * H) - (L (H * H) ^ 2 / 4) * t -
    2 * L H * Ru t * t - L (H * H) * Ru t * t ^ 2 - Ru t ^ 2 * t ^ 3
  have hRq_cont : Continuous Rq := by dsimp [Rq]; fun_prop
  have hq_form : ∀ t : ℝ, N t - u t ^ 2 = q1 * t + q2 * t ^ 2 + t ^ 3 * Rq t := fun t => by
    rw [hRN_eq t, hRu_eq t]; dsimp [q1, q2, Rq]; ring
  have hloc := local_nonneg_poly2 (q1 := q1) (q2 := q2) hRq_cont hε
    (fun t ht => by rw [← hq_form t]; exact hq_nonneg t ht)
  obtain ⟨hq1, hq2⟩ := hloc
  have hL1 : L H = (vecExpVal (prodVec φ) H).re := by dsimp [q1] at hq1; linarith
  refine ⟨hL1, ?_⟩
  dsimp [q2] at hq2
  rw [hL1] at hq2
  linarith

/-- **Lemma B.1 (`lem:spread-floor`, `app_keep.tex:141` — Uncertainty across registers):**
    For any Hermitian observables `S_1, ..., S_M` on one nonempty finite-dimensional register
    and `B ≥ 2` registers, with `v = min_τ ∑_i Var_τ(S_i)` and `J = ∑_i (D_i - A_i^2)`:
    1. `(1 - 2 / B) v I ≤ J` in Loewner order,
    2. `λ_min(J) ≤ (1 - 1 / B) v` (both as a unit-vector Rayleigh upper bound and as the
       exact minimum eigenvalue of `J`). -/
theorem lem_spread_floor {B M : ℕ} {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (hB : 2 ≤ B) (S : Fin M → HermitianMat d ℂ) :
    let v := minRegVar S
    let J := spreadOpJ B S
    ((1 - 2 / (B : ℝ)) * v) • (1 : HermitianMat (Fin B → d) ℂ) ≤ J ∧
    (∃ k : Fin B → d, J.H.eigenvalues k ≤ (1 - 1 / (B : ℝ)) * v) := by
  intro v J
  have hBpos : (0 : ℕ) < B := by omega
  have hBreal_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hBpos
  have hBne : (B : ℝ) ≠ 0 := hBreal_pos.ne'
  -- Choose a ground state `ψ` of `J` achieving `λ_min = min_k J.H.eigenvalues k`
  obtain ⟨k₀, _, hk₀_min⟩ := Finset.univ.exists_min_image (J.H.eigenvalues) Finset.univ_nonempty
  set lam_min : ℝ := J.H.eigenvalues k₀
  let ψ : EuclideanSpace ℂ (Fin B → d) := J.H.eigenvectorBasis k₀
  have hψ_unit : ‖ψ‖ = 1 := J.H.eigenvectorBasis.orthonormal.1 k₀
  have hJψ : J.mat *ᵥ ψ.ofLp = (lam_min : ℂ) • ψ.ofLp := by
    simpa [ψ, lam_min] using J.H.mulVec_eigenvectorBasis k₀
  -- Part 1: Lower bound `lam_min ≥ (1 - 2 / B) * v` via argmax product vector
  have hlam_ge : (1 - 2 / (B : ℝ)) * v ≤ lam_min := by
    let K : Set (Fin B → EuclideanSpace ℂ d) :=
      Set.pi Set.univ fun _ => Metric.sphere (0 : EuclideanSpace ℂ d) 1
    have hK_comp : IsCompact K := isCompact_univ_pi fun _ => isCompact_sphere 0 1
    obtain ⟨x₀⟩ := ‹Nonempty d›
    let e0 : EuclideanSpace ℂ d := WithLp.toLp 2 fun x => if x = x₀ then 1 else 0
    have he0_unit : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single x₀]
        · simp [e0]
        · intro x _ hx; simp [e0, hx]
        · simp
      nlinarith [norm_nonneg e0]
    have hK_ne : K.Nonempty := ⟨fun _ => e0, fun _ _ => by simpa [Metric.mem_sphere] using he0_unit⟩
    let obj : (Fin B → EuclideanSpace ℂ d) → ℝ := fun φ => (inner ℂ (prodVec φ) ψ).re
    have hobj_cont : Continuous obj := by
      refine Complex.continuous_re.comp (Continuous.inner ?_ continuous_const)
      refine (PiLp.continuous_toLp 2 (fun _ : Fin B → d => ℂ)).comp (continuous_pi fun x => ?_)
      refine continuous_finsetProd _ fun a _ => ?_
      exact ((PiLp.continuous_apply 2 (fun _ : d => ℂ) (x a)).comp (continuous_apply a))
    obtain ⟨φ, hφ_mem, hφ_max⟩ := hK_comp.exists_isMaxOn hK_ne hobj_cont.continuousOn
    have hφ_unit : ∀ a : Fin B, ‖φ a‖ = 1 := fun a => by
      simpa [K, Metric.mem_sphere] using hφ_mem a (Set.mem_univ a)
    set c : ℝ := (inner ℂ (prodVec φ) ψ).re
    -- Show `c > 0` by constructing a product basis vector with positive overlap with `ψ`
    have hc_pos : 0 < c := by
      have hnz : ∃ x : Fin B → d, ψ.ofLp x ≠ 0 := by
        by_contra hall; push Not at hall
        have hψ0 : ψ = 0 := by ext x; exact hall x
        rw [hψ0, norm_zero] at hψ_unit; norm_num at hψ_unit
      obtain ⟨x, hx⟩ := hnz
      have hnorm_pos : 0 < ‖ψ.ofLp x‖ := norm_pos_iff.mpr hx
      let ζ : ℂ := ψ.ofLp x / (‖ψ.ofLp x‖ : ℂ)
      have hζ_norm : ‖ζ‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self hnorm_pos.ne']
      let χ : Fin B → EuclideanSpace ℂ d := fun a =>
        WithLp.toLp 2 fun u => if u = x a then (if a = ⟨0, hBpos⟩ then ζ else 1) else 0
      have hχ_mem : χ ∈ K := by
        intro a _
        simp only [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖χ a‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          rw [Finset.sum_eq_single (x a)]
          · dsimp [χ]; rw [ite_eq_left rfl]; split_ifs <;> simp [hζ_norm]
          · intro u _ hu; simp [χ, hu]
          · simp
        nlinarith [norm_nonneg (χ a)]
      have hoverlap : obj χ = ‖ψ.ofLp x‖ := by
        have hprod_x : ∀ y : Fin B → d, (prodVec χ).ofLp y = if y = x then ζ else 0 := by
          intro y
          simp only [prodVec, χ]
          by_cases hyx : y = x
          · subst hyx
            simp only [↓reduceIte]
            rw [Finset.prod_eq_single ⟨0, hBpos⟩]
            · simp
            · intro a _ ha; simp [ha]
            · simp
          · simp only [hyx, ↓reduceIte]
            have hex : ∃ a : Fin B, y a ≠ x a := by
              by_contra hall; push Not at hall; exact hyx (funext hall)
            obtain ⟨a, ha⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
        dsimp [obj]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, hprod_x]
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte, ζ, Complex.star_def, map_div₀, Complex.conj_ofReal]
          have hmul : ψ.ofLp x * ((starRingEnd ℂ) (ψ.ofLp x) / (‖ψ.ofLp x‖ : ℂ)) =
              (‖ψ.ofLp x‖ : ℂ) := by
            rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
            push_cast
            field_simp [show (‖ψ.ofLp x‖ : ℂ) ≠ 0 from by exact_mod_cast hnorm_pos.ne']
          rw [hmul, Complex.ofReal_re]
        · intro y _ hy; simp [hy]
        · simp
      have hle : obj χ ≤ c := hφ_max hχ_mem
      linarith
    have hmax : ∀ χ : Fin B → EuclideanSpace ℂ d, (∀ a, ‖χ a‖ = 1) →
        (inner ℂ (prodVec χ) ψ).re ≤ c := fun χ hχ =>
      hφ_max (fun a _ => by simpa [K, Metric.mem_sphere] using hχ a)
    let L : Matrix (Fin B → d) (Fin B → d) ℂ → ℝ := fun X =>
      (inner ℂ (prodVec φ) (WithLp.toLp 2 (X *ᵥ ψ.ofLp))).re / c
    have hLJ : L J.mat = lam_min := by
      dsimp [L]
      rw [hJψ]
      have hsmul : WithLp.toLp 2 ((lam_min : ℂ) • ψ.ofLp) = (lam_min : ℂ) • ψ := by ext x; rfl
      rw [hsmul, inner_smul_right, Complex.re_ofReal_mul, show (inner ℂ (prodVec φ) ψ).re = c from rfl,
        mul_div_cancel_right₀ _ hc_pos.ne']
    have hL_sum : L J.mat = ∑ i : Fin M, (L (batchAvgD B S i).mat - L (batchAvgA B S i ^ 2).mat) := by
      dsimp [L, J, spreadOpJ]
      rw [HermitianMat.mat_finset_sum, Matrix.sum_mulVec]
      have htoLp : WithLp.toLp 2 (∑ i : Fin M, (batchAvgD B S i - batchAvgA B S i ^ 2).mat *ᵥ ψ.ofLp) =
          ∑ i : Fin M, WithLp.toLp 2 ((batchAvgD B S i - batchAvgA B S i ^ 2).mat *ᵥ ψ.ofLp) := by
        ext x; simp
      rw [htoLp, inner_sum, Complex.re_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [HermitianMat.mat_sub, Matrix.sub_mulVec]
      have hsub : WithLp.toLp 2 ((batchAvgD B S i).mat *ᵥ ψ.ofLp - (batchAvgA B S i ^ 2).mat *ᵥ ψ.ofLp) =
          WithLp.toLp 2 ((batchAvgD B S i).mat *ᵥ ψ.ofLp) -
          WithLp.toLp 2 ((batchAvgA B S i ^ 2).mat *ᵥ ψ.ofLp) := by ext x; rfl
      rw [hsub, inner_sub_right, Complex.sub_re, sub_div]
    -- Apply `argmax_prodVec_moment_bounds` to `D_i` and `A_i` for each `i`
    have hterm : ∀ i : Fin M,
        L (batchAvgD B S i).mat - L (batchAvgA B S i ^ 2).mat ≥
          ((B : ℝ) - 2) / (B : ℝ) ^ 2 * ∑ a : Fin B,
            ((vecExpVal (φ a) (S i ^ 2).mat).re - ((vecExpVal (φ a) (S i).mat).re) ^ 2) := by
      intro i
      have hD_form : (batchAvgD B S i).mat = ∑ a : Fin B, regOp a (((B : ℝ)⁻¹ • (S i ^ 2)).mat) := by
        unfold batchAvgD
        rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ext x y
        simp only [regHerm_mat, HermitianMat.mat_smul, Matrix.smul_apply, regOp_apply, Complex.real_smul]
        split_ifs <;> ring
      have hA_form : (batchAvgA B S i).mat = ∑ a : Fin B, regOp a (((B : ℝ)⁻¹ • S i).mat) := by
        unfold batchAvgA
        rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ext x y
        simp only [regHerm_mat, HermitianMat.mat_smul, Matrix.smul_apply, regOp_apply, Complex.real_smul]
        split_ifs <;> ring
      have hLD := (argmax_prodVec_moment_bounds ψ φ hφ_unit hc_pos rfl hmax
        (fun _ => (B : ℝ)⁻¹ • (S i ^ 2))).1
      have hLA2 := (argmax_prodVec_moment_bounds ψ φ hφ_unit hc_pos rfl hmax
        (fun _ => (B : ℝ)⁻¹ • S i)).2
      rw [← hD_form] at hLD
      rw [← hA_form, ← sq, ← HermitianMat.mat_pow] at hLA2
      -- Evaluate `⟨D_i⟩_Φ`, `⟨A_i⟩_Φ`, `⟨A_i^2⟩_Φ` explicitly in terms of `s_{ai}` and `q_{ai}`
      let s : Fin B → ℝ := fun a => (vecExpVal (φ a) (S i).mat).re
      let q : Fin B → ℝ := fun a => (vecExpVal (φ a) (S i ^ 2).mat).re
      have hD_val : (vecExpVal (prodVec φ) (batchAvgD B S i).mat).re = (B : ℝ)⁻¹ * ∑ a : Fin B, q a := by
        rw [hD_form]
        have hlin : vecExpVal (prodVec φ) (∑ a : Fin B, regOp a (((B : ℝ)⁻¹ • (S i ^ 2)).mat)) =
            ∑ a : Fin B, vecExpVal (prodVec φ) (regOp a (((B : ℝ)⁻¹ • (S i ^ 2)).mat)) := by
          simp only [vecExpVal, Matrix.sum_mulVec, dotProduct_sum]
        rw [hlin, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [vecExpVal_prodVec_regOp φ hφ_unit, HermitianMat.mat_smul]
        have hsm : ((B : ℝ)⁻¹ • (S i ^ 2).mat) = (((B : ℝ)⁻¹ : ℝ) : ℂ) • (S i ^ 2).mat := by
          ext x y; simp [Complex.real_smul]
        rw [hsm, vecExpVal_smul, Complex.re_ofReal_mul]
      have hA_val : (vecExpVal (prodVec φ) (batchAvgA B S i).mat).re = (B : ℝ)⁻¹ * ∑ a : Fin B, s a := by
        rw [hA_form]
        have hlin : vecExpVal (prodVec φ) (∑ a : Fin B, regOp a (((B : ℝ)⁻¹ • S i).mat)) =
            ∑ a : Fin B, vecExpVal (prodVec φ) (regOp a (((B : ℝ)⁻¹ • S i).mat)) := by
          simp only [vecExpVal, Matrix.sum_mulVec, dotProduct_sum]
        rw [hlin, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [vecExpVal_prodVec_regOp φ hφ_unit, HermitianMat.mat_smul]
        have hsm : ((B : ℝ)⁻¹ • (S i).mat) = (((B : ℝ)⁻¹ : ℝ) : ℂ) • (S i).mat := by
          ext x y; simp [Complex.real_smul]
        rw [hsm, vecExpVal_smul, Complex.re_ofReal_mul]
      have hA2_val : (vecExpVal (prodVec φ) (batchAvgA B S i ^ 2).mat).re =
          (B : ℝ)⁻¹ ^ 2 * ∑ a : Fin B, (q a - s a ^ 2) + ((B : ℝ)⁻¹ * ∑ a : Fin B, s a) ^ 2 := by
        have hmat : (batchAvgA B S i ^ 2).mat =
            (((B : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) •
              ((∑ a : Fin B, regOp a (S i ^ 2).mat) +
               ∑ a : Fin B, ∑ b ∈ Finset.univ.erase a, regOp a (S i).mat * regOp b (S i).mat) := by
          unfold batchAvgA
          rw [HermitianMat.mat_pow, sq, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
            Matrix.mul_smul, Matrix.smul_mul, smul_smul]
          have hsc : ∀ (X : Matrix (Fin B → d) (Fin B → d) ℂ),
              ((B : ℝ)⁻¹ * (B : ℝ)⁻¹) • X = (((B : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) • X := fun X => by
            ext x y; simp [sq, Complex.real_smul]
          rw [hsc]; congr 1
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          simp only [regHerm_mat, regOp_mul_same, HermitianMat.mat_pow, sq]
        rw [hmat, vecExpVal_smul, Complex.re_ofReal_mul, vecExpVal_add, Complex.add_re]
        have hdiag : (vecExpVal (prodVec φ) (∑ a : Fin B, regOp a (S i ^ 2).mat)).re = ∑ a : Fin B, q a := by
          have hlin : vecExpVal (prodVec φ) (∑ a : Fin B, regOp a (S i ^ 2).mat) =
              ∑ a : Fin B, vecExpVal (prodVec φ) (regOp a (S i ^ 2).mat) := by
            simp only [vecExpVal, Matrix.sum_mulVec, dotProduct_sum]
          rw [hlin, Complex.re_sum]
          refine Finset.sum_congr rfl fun a _ => by rw [vecExpVal_prodVec_regOp φ hφ_unit]
        have hoff : (vecExpVal (prodVec φ) (∑ a : Fin B, ∑ b ∈ Finset.univ.erase a,
              regOp a (S i).mat * regOp b (S i).mat)).re =
            (∑ a : Fin B, s a) ^ 2 - ∑ a : Fin B, s a ^ 2 := by
          have hlin : vecExpVal (prodVec φ) (∑ a : Fin B, ∑ b ∈ Finset.univ.erase a,
                regOp a (S i).mat * regOp b (S i).mat) =
              ∑ a : Fin B, ∑ b ∈ Finset.univ.erase a,
                vecExpVal (prodVec φ) (regOp a (S i).mat * regOp b (S i).mat) := by
            simp only [vecExpVal, Matrix.sum_mulVec, dotProduct_sum]
          rw [hlin, Complex.re_sum]
          have hinner : ∀ a : Fin B,
              (∑ b ∈ Finset.univ.erase a,
                vecExpVal (prodVec φ) (regOp a (S i).mat * regOp b (S i).mat)).re =
              s a * (∑ b : Fin B, s b) - s a ^ 2 := by
            intro a
            rw [Complex.re_sum]
            have heq : (∑ b ∈ Finset.univ.erase a,
                (vecExpVal (prodVec φ) (regOp a (S i).mat * regOp b (S i).mat)).re) =
                ∑ b ∈ Finset.univ.erase a, s a * s b := by
              refine Finset.sum_congr rfl fun b hb => ?_
              have hba : b ≠ a := (Finset.mem_erase.mp hb).1
              rw [vecExpVal_prodVec_regOp_mul_diff φ hφ_unit (Ne.symm hba), Complex.mul_re,
                vecExpVal_hermitian_im (φ a) (S i).H, vecExpVal_hermitian_im (φ b) (S i).H]
              ring
            rw [heq, ← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ a)]
            ring
          simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
        rw [hdiag, hoff, Finset.sum_sub_distrib]
        ring
      -- Nonnegativity of `∑_a (s_a - s_bar)^2` gives the exact relative floor
      set sbar : ℝ := (B : ℝ)⁻¹ * ∑ a : Fin B, s a
      have hspread_nn : 0 ≤ (B : ℝ)⁻¹ * ∑ a : Fin B, (s a - sbar) ^ 2 :=
        mul_nonneg (inv_nonneg.mpr hBreal_pos.le) (Finset.sum_nonneg fun a _ => sq_nonneg _)
      have hspread_id : (B : ℝ)⁻¹ * ∑ a : Fin B, (s a - sbar) ^ 2 =
          (B : ℝ)⁻¹ * (∑ a : Fin B, s a ^ 2) - sbar ^ 2 := by
        have hexp : ∀ a : Fin B, (s a - sbar) ^ 2 = s a ^ 2 - 2 * sbar * s a + sbar ^ 2 :=
          fun a => by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [sbar]
        field_simp [hBne]
        ring
      dsimp only [L] at *
      rw [hLD, hD_val]
      rw [hA2_val, hA_val] at hLA2
      have halg : (B : ℝ)⁻¹ * ∑ a : Fin B, q a -
          (2 * ((B : ℝ)⁻¹ ^ 2 * ∑ a : Fin B, (q a - s a ^ 2) + sbar ^ 2) - sbar ^ 2) =
          ((B : ℝ) - 2) / (B : ℝ) ^ 2 * ∑ a : Fin B, (q a - s a ^ 2) +
          ((B : ℝ)⁻¹ * ∑ a : Fin B, s a ^ 2 - sbar ^ 2) := by
        rw [Finset.sum_sub_distrib]
        field_simp [hBne]
        ring
      linarith [hLA2, hspread_nn, hspread_id, halg]
    -- Sum `hterm` over `i` and use `∑_i Var_{φ_a}(S_i) ≥ v` for each `a`
    have hvar_ge : ∀ a : Fin B,
        v ≤ ∑ i : Fin M, ((vecExpVal (φ a) (S i ^ 2).mat).re - ((vecExpVal (φ a) (S i).mat).re) ^ 2) := by
      intro a
      let ket_a : Ket d := ⟨(φ a).ofLp, by
        rw [← EuclideanSpace.norm_sq_eq, hφ_unit a, one_pow]⟩
      have hle := minRegVar_le S (MState.pure ket_a)
      refine hle.trans (le_of_eq ?_)
      unfold regVarSum
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (MState.pure ket_a).exp_val (S i ^ 2) = (vecExpVal (φ a) (S i ^ 2).mat).re := by
        change Complex.re ((MState.pure ket_a).m * (S i ^ 2).mat).trace = _
        rw [trace_pure_mul]
      have h2 : (MState.pure ket_a).exp_val (S i) = (vecExpVal (φ a) (S i).mat).re := by
        change Complex.re ((MState.pure ket_a).m * (S i).mat).trace = _
        rw [trace_pure_mul]
      rw [h1, h2]
    have hcoeff_nn : 0 ≤ ((B : ℝ) - 2) / (B : ℝ) ^ 2 := by
      have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      exact div_nonneg (by linarith) (sq_nonneg _)
    calc (1 - 2 / (B : ℝ)) * v
        = ((B : ℝ) - 2) / (B : ℝ) ^ 2 * ∑ _a : Fin B, v := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hBne]
      _ ≤ ((B : ℝ) - 2) / (B : ℝ) ^ 2 * ∑ a : Fin B, ∑ i : Fin M,
            ((vecExpVal (φ a) (S i ^ 2).mat).re - ((vecExpVal (φ a) (S i).mat).re) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hvar_ge a) hcoeff_nn
      _ = ∑ i : Fin M, ((B : ℝ) - 2) / (B : ℝ) ^ 2 * ∑ a : Fin B,
            ((vecExpVal (φ a) (S i ^ 2).mat).re - ((vecExpVal (φ a) (S i).mat).re) ^ 2) := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ i : Fin M, (L (batchAvgD B S i).mat - L (batchAvgA B S i ^ 2).mat) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = lam_min := by rw [← hL_sum, hLJ]
  constructor
  · -- Loewner order `((1 - 2/B) v) • 1 ≤ J` from `∀ k, (1 - 2/B) v ≤ J.H.eigenvalues k`
    rw [HermitianMat.le_iff]
    set U := (J.H.eigenvectorUnitary : Matrix (Fin B → d) (Fin B → d) ℂ)
    have hspec : J.mat = U * Matrix.diagonal (fun k => (J.H.eigenvalues k : ℂ)) * Uᴴ := by
      have h1 : J.mat = U * Matrix.diagonal (fun k => (J.H.eigenvalues k : ℂ)) * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using J.H.spectral_theorem
      exact h1
    have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp J.H.eigenvectorUnitary.prop
    have hdiff : (J - ((1 - 2 / (B : ℝ)) * v) • (1 : HermitianMat (Fin B → d) ℂ)).mat =
        U * Matrix.diagonal (fun k => ((J.H.eigenvalues k - (1 - 2 / (B : ℝ)) * v : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one, hspec]
      have h1 : (((1 - 2 / (B : ℝ)) * v) • (1 : Matrix (Fin B → d) (Fin B → d) ℂ)) =
          U * Matrix.diagonal (fun _ => (((1 - 2 / (B : ℝ)) * v : ℝ) : ℂ)) * Uᴴ := by
        have hd : Matrix.diagonal (fun _ : Fin B → d => (((1 - 2 / (B : ℝ)) * v : ℝ) : ℂ)) =
            (((1 - 2 / (B : ℝ)) * v : ℝ) : ℂ) • (1 : Matrix (Fin B → d) (Fin B → d) ℂ) := by
          ext x y; by_cases h : x = y <;> simp [h]
        rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
        ext x y; simp [Complex.real_smul]
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 1; congr 1
      ext x y; by_cases h : x = y <;> simp [h]
    rw [hdiff]
    have hdiag : (Matrix.diagonal (fun k => ((J.H.eigenvalues k - (1 - 2 / (B : ℝ)) * v : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro k
      have hk : (1 - 2 / (B : ℝ)) * v ≤ J.H.eigenvalues k :=
        hlam_ge.trans (hk₀_min k (Finset.mem_univ k))
      exact_mod_cast sub_nonneg.mpr hk
    exact hdiag.mul_mul_conjTranspose_same U
  · -- Part 2: Upper bound `lam_min ≤ (1 - 1 / B) * v` via `productMState τ B`
    refine ⟨k₀, ?_⟩
    have h1B_pos : (0 : ℝ) < 1 - 1 / (B : ℝ) := by
      have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      have : 1 / (B : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hBreal_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      linarith
    have hlb : ∀ τ : MState d, lam_min / (1 - 1 / (B : ℝ)) ≤ regVarSum S τ := by
      intro τ
      rw [div_le_iff₀ h1B_pos]
      have hprod := productMState_exp_val_spreadOpJ hBpos S τ
      have hlam_le_exp : lam_min ≤ (productMState τ B).exp_val J := by
        -- `lam_min • 1 ≤ J` implies `lam_min ≤ Tr(ρ J)` for any state `ρ`
        have hlo : lam_min • (1 : HermitianMat (Fin B → d) ℂ) ≤ J := by
          rw [HermitianMat.le_iff]
          set U := (J.H.eigenvectorUnitary : Matrix (Fin B → d) (Fin B → d) ℂ)
          have hspec : J.mat = U * Matrix.diagonal (fun k => (J.H.eigenvalues k : ℂ)) * Uᴴ := by
            have h1 : J.mat = U * Matrix.diagonal (fun k => (J.H.eigenvalues k : ℂ)) * star U := by
              simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using J.H.spectral_theorem
            exact h1
          have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp J.H.eigenvectorUnitary.prop
          have hdiff : (J - lam_min • (1 : HermitianMat (Fin B → d) ℂ)).mat =
              U * Matrix.diagonal (fun k => ((J.H.eigenvalues k - lam_min : ℝ) : ℂ)) * Uᴴ := by
            conv_lhs => rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one, hspec]
            have h1 : (lam_min • (1 : Matrix (Fin B → d) (Fin B → d) ℂ)) =
                U * Matrix.diagonal (fun _ => (lam_min : ℂ)) * Uᴴ := by
              have hd : Matrix.diagonal (fun _ : Fin B → d => (lam_min : ℂ)) =
                  (lam_min : ℂ) • (1 : Matrix (Fin B → d) (Fin B → d) ℂ) := by
                ext x y; by_cases h : x = y <;> simp [h]
              rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
              ext x y; simp [Complex.real_smul]
            rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
            congr 1; congr 1; ext x y; by_cases h : x = y <;> simp [h]
          rw [hdiff]
          have hdiag : (Matrix.diagonal (fun k => ((J.H.eigenvalues k - lam_min : ℝ) : ℂ))).PosSemidef := by
            rw [Matrix.posSemidef_diagonal_iff]
            intro k
            exact_mod_cast sub_nonneg.mpr (hk₀_min k (Finset.mem_univ k))
          exact hdiag.mul_mul_conjTranspose_same U
        have h0 := MState.exp_val_nonneg (productMState τ B) (sub_nonneg.mpr hlo)
        change 0 ≤ ⟪(productMState τ B).M, J - lam_min • 1⟫ at h0
        rw [inner_sub_right, real_inner_smul_right] at h0
        have h1 : ⟪(productMState τ B).M, (1 : HermitianMat (Fin B → d) ℂ)⟫ = 1 := by simp
        rw [h1] at h0
        change 0 ≤ (productMState τ B).exp_val J - lam_min * 1 at h0
        linarith
      linarith
    have hne : (Set.range (regVarSum S)).Nonempty := by
      obtain ⟨x₀⟩ := ‹Nonempty d›
      let φ : Ket d := ⟨fun x => if x = x₀ then 1 else 0, by
      rw [Finset.sum_eq_single x₀]
      · simp
      · intro x _ hx; simp [hx]
      · simp⟩
      exact ⟨regVarSum S (MState.pure φ), MState.pure φ, rfl⟩
    have hinf : lam_min / (1 - 1 / (B : ℝ)) ≤ v :=
      le_csInf hne (by rintro _ ⟨τ, rfl⟩; exact hlb τ)
    exact (div_le_iff₀ h1B_pos).mp hinf |>.trans (le_of_eq (mul_comm _ _))

/-! ## 2. Truncated Bosonic Counters & Retained-Batch Engine Lemmas (`app_keep.tex:18–204`) -/

/-- Truncated bosonic annihilation operator `a |m⟩ = √(r m) |m - 1⟩` (`m > 0`), `a |0⟩ = 0`
    on levels `0, ..., N` (`Fin (N + 1)`). -/
def counterAnn (N : ℕ) (r : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun m' m =>
    if m'.val + 1 = m.val then (Real.sqrt (r * (m.val : ℝ)) : ℂ) else 0

/-- Position quadrature `Z = a + a†` on `Fin (N + 1)`. -/
def counterZ (N : ℕ) (r : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  counterAnn N r + (counterAnn N r)ᴴ

/-- Momentum quadrature `Y = i (a - a†)` on `Fin (N + 1)`. -/
def counterY (N : ℕ) (r : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Complex.I • (counterAnn N r - (counterAnn N r)ᴴ)

/-- Annihilator combination `calY = Y + i Z = 2 i a` on `Fin (N + 1)`. -/
def counterCalY (N : ℕ) (r : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  counterY N r + Complex.I • counterZ N r

/-- Top-level boundary projector `Π = (N + 1) |N⟩⟨N|` on `Fin (N + 1)`. -/
def counterPi (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal fun m : Fin (N + 1) => if m.val = N then ((N + 1 : ℝ) : ℂ) else 0

/-- Vacuum state `|0⟩` of the truncated bosonic counter `Fin (N + 1)`. -/
def counterKet0 (N : ℕ) : EuclideanSpace ℂ (Fin (N + 1)) :=
  WithLp.toLp 2 fun m : Fin (N + 1) => if m.val = 0 then 1 else 0

/-- Count-parity involution `P = diag((-1)^m)` on `Fin (N + 1)`. -/
def counterParity (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal fun m : Fin (N + 1) => ((-1 : ℂ) ^ m.val)

lemma counterZ_hermitian (N : ℕ) (r : ℝ) : (counterZ N r).IsHermitian := by
  show (counterAnn N r + (counterAnn N r)ᴴ)ᴴ = counterAnn N r + (counterAnn N r)ᴴ
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm (counterAnn N r)ᴴ]

lemma counterY_hermitian (N : ℕ) (r : ℝ) : (counterY N r).IsHermitian := by
  show (Complex.I • (counterAnn N r - (counterAnn N r)ᴴ))ᴴ =
    Complex.I • (counterAnn N r - (counterAnn N r)ᴴ)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_I]
  ext a b; simp; ring

def counterZHerm (N : ℕ) (r : ℝ) : HermitianMat (Fin (N + 1)) ℂ :=
  ⟨counterZ N r, counterZ_hermitian N r⟩

def counterYHerm (N : ℕ) (r : ℝ) : HermitianMat (Fin (N + 1)) ℂ :=
  ⟨counterY N r, counterY_hermitian N r⟩

lemma counterCalY_eq (N : ℕ) (r : ℝ) :
    counterCalY N r = (2 * Complex.I) • counterAnn N r := by
  ext a b
  simp only [counterCalY, counterY, counterZ, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

lemma counterKet0_norm (N : ℕ) : ‖counterKet0 N‖ = 1 := by
  have hsq : ‖counterKet0 N‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single (⟨0, Nat.succ_pos N⟩ : Fin (N + 1))]
    · simp [counterKet0]
    · intro m _ hm
      have hne : m.val ≠ 0 := fun h => hm (Fin.ext h)
      simp only [counterKet0, ite_eq_right hne, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
    · simp
  nlinarith [norm_nonneg (counterKet0 N)]

lemma counterAnn_mulVec_ket0 (N : ℕ) (r : ℝ) :
    counterAnn N r *ᵥ (counterKet0 N).ofLp = 0 := by
  ext m'
  simp only [Matrix.mulVec, dotProduct, counterAnn, counterKet0, Matrix.of_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : m.val = 0
  · simp [hm]
  · simp [hm]

lemma counterCalY_mulVec_ket0 (N : ℕ) (r : ℝ) :
    counterCalY N r *ᵥ (counterKet0 N).ofLp = 0 := by
  rw [counterCalY_eq, Matrix.smul_mulVec, counterAnn_mulVec_ket0, smul_zero]

lemma counter_num_eq (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (counterAnn N r)ᴴ * counterAnn N r =
      Matrix.diagonal fun m : Fin (N + 1) => ((r * (m.val : ℝ) : ℝ) : ℂ) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, counterAnn, Matrix.of_apply,
    Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    by_cases ha0 : a.val = 0
    · simp only [ha0, Nat.cast_zero, mul_zero, Complex.ofReal_zero]
      refine Finset.sum_eq_zero fun k _ => by
        have hne : k.val + 1 ≠ 0 := by omega
        rw [ite_eq_right hne, star_zero, zero_mul]
    · have hlt : a.val - 1 < N + 1 := by omega
      let k0 : Fin (N + 1) := ⟨a.val - 1, hlt⟩
      rw [Finset.sum_eq_single k0]
      · have hk0 : k0.val + 1 = a.val := by dsimp [k0]; omega
        simp only [hk0, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        norm_cast
        exact Real.mul_self_sqrt (mul_nonneg hr (Nat.cast_nonneg a.val))
      · intro k _ hk
        have hne : k.val + 1 ≠ a.val := fun h => hk (Fin.ext (by dsimp [k0]; omega))
        simp [hne]
      · simp
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : k.val + 1 = a.val
    · have h2 : k.val + 1 ≠ b.val := fun h2 => hab (Fin.ext (by omega))
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, star_zero, zero_mul]

lemma counter_ann_mul_adj (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    counterAnn N r * (counterAnn N r)ᴴ =
      Matrix.diagonal fun m : Fin (N + 1) =>
        if m.val < N then ((r * ((m.val + 1 : ℕ) : ℝ) : ℝ) : ℂ) else 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, counterAnn, Matrix.of_apply,
    Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    by_cases hlt : a.val < N
    · simp only [hlt, ↓reduceIte]
      let k0 : Fin (N + 1) := ⟨a.val + 1, by omega⟩
      rw [Finset.sum_eq_single k0]
      · simp only [k0, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        norm_cast
        exact Real.mul_self_sqrt (mul_nonneg hr (Nat.cast_nonneg _))
      · intro k _ hk
        have hne : a.val + 1 ≠ k.val := fun h => hk (Fin.ext (by dsimp [k0]; omega))
        simp [hne]
      · simp
    · simp only [hlt, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : a.val + 1 ≠ k.val := by omega
      simp [hne]
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : a.val + 1 = k.val
    · have h2 : b.val + 1 ≠ k.val := fun h2 => hab (Fin.ext (by omega))
      simp [h1, h2]
    · simp [h1]

/-- **Truncated bosonic counter commutator (`app_keep.tex:27`):**
    `[Y, Z] = 2 i r (I - Π)` where `Π = (N + 1) |N⟩⟨N|`. -/
theorem counter_commutator (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    counterY N r * counterZ N r - counterZ N r * counterY N r =
      (2 * Complex.I * (r : ℂ)) • (1 - counterPi N) := by
  have haa : counterAnn N r * (counterAnn N r)ᴴ - (counterAnn N r)ᴴ * counterAnn N r =
      (r : ℂ) • ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) - counterPi N) := by
    rw [counter_ann_mul_adj N hr, counter_num_eq N hr]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply,
      counterPi, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      by_cases hN : a.val = N
      · have hlt : ¬ a.val < N := by omega
        rw [ite_eq_right hlt, ite_eq_left hN, hN, zero_sub]
        push_cast; ring
      · have hlt : a.val < N := by omega
        rw [ite_eq_left hlt, ite_eq_right hN, sub_zero, mul_one]
        push_cast; ring
    · simp [hab]
  have halg : counterY N r * counterZ N r - counterZ N r * counterY N r =
      (2 * Complex.I) • (counterAnn N r * (counterAnn N r)ᴴ - (counterAnn N r)ᴴ * counterAnn N r) := by
    unfold counterY counterZ
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add]
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [halg, haa, smul_smul]

lemma counter_calY_sq (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (counterCalY N r)ᴴ * counterCalY N r =
      (4 : ℂ) • Matrix.diagonal (fun m : Fin (N + 1) => ((r * (m.val : ℝ) : ℝ) : ℂ)) := by
  rw [counterCalY_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    counter_num_eq N hr]
  congr 1
  simp only [star_mul', Complex.star_def, Complex.conj_I, map_ofNat]
  linear_combination -(4 : ℂ) * Complex.I_sq

lemma counterParity_unitary (N : ℕ) :
    counterParity N * counterParity N = 1 ∧ (counterParity N)ᴴ = counterParity N := by
  constructor
  · ext a b
    by_cases hab : a = b
    · subst hab
      simp only [counterParity, Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    · simp [counterParity, Matrix.mul_diagonal, hab]
  · ext a b
    by_cases hab : a = b
    · subst hab; simp [counterParity, Matrix.conjTranspose_apply]
    · simp [counterParity, Matrix.conjTranspose_apply, hab, Ne.symm hab]

lemma counterParity_conj_Z (N : ℕ) (r : ℝ) :
    counterParity N * counterZ N r * counterParity N = -counterZ N r := by
  ext a b
  simp only [counterParity, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
    counterZ, Matrix.add_apply, Matrix.conjTranspose_apply, counterAnn, Matrix.of_apply]
  by_cases h1 : a.val + 1 = b.val
  · have h2 : b.val + 1 ≠ a.val := by omega
    rw [ite_eq_left h1, ite_eq_right h2, star_zero, add_zero, ← h1, pow_succ]
    have hsq : (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ a.val = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (Real.sqrt (r * ((a.val + 1 : ℕ) : ℝ)) : ℂ) * (-1) * hsq
  · by_cases h2 : b.val + 1 = a.val
    · rw [ite_eq_right h1, ite_eq_left h2, zero_add, ← h2, pow_succ]
      have hsq : (-1 : ℂ) ^ b.val * (-1 : ℂ) ^ b.val = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      linear_combination star (Real.sqrt (r * ((b.val + 1 : ℕ) : ℝ)) : ℂ) * (-1) * hsq
    · rw [ite_eq_right h1, ite_eq_right h2, star_zero]; ring

lemma counterZ_ket0_sq (N : ℕ) (hN : 1 ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    vecExpVal (counterKet0 N) (counterZ N r * counterZ N r) = (r : ℂ) := by
  have hZ0 : counterZ N r *ᵥ (counterKet0 N).ofLp =
      (Real.sqrt r : ℂ) • (fun m : Fin (N + 1) => if m.val = 1 then (1 : ℂ) else 0) := by
    ext m
    rw [counterZ, Matrix.add_mulVec, counterAnn_mulVec_ket0, zero_add]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      counterAnn, counterKet0, Matrix.of_apply]
    rw [Finset.sum_eq_single (⟨0, Nat.succ_pos N⟩ : Fin (N + 1))]
    · by_cases hm : m.val = 1
      · have h01 : (0 : ℕ) + 1 = m.val := by omega
        rw [ite_eq_left h01, ite_eq_left rfl, ite_eq_left hm, hm]
        simp [Complex.conj_ofReal]
      · have h01 : (0 : ℕ) + 1 ≠ m.val := by omega
        rw [ite_eq_right h01, ite_eq_right hm, star_zero, zero_mul, mul_zero]
    · intro k _ hk
      have hne : k.val ≠ 0 := fun h => hk (Fin.ext h)
      rw [ite_eq_right hne, mul_zero]
    · simp
  rw [vecExpVal_mul, show (counterZ N r)ᴴ = counterZ N r from counterZ_hermitian N r, hZ0]
  simp only [star_smul, Complex.star_def, Complex.conj_ofReal, dotProduct, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (N + 1))]
  · simp only [Pi.star_apply, ↓reduceIte, star_one, mul_one]
    norm_cast
    exact Real.mul_self_sqrt hr
  · intro m _ hm
    have hne : m.val ≠ 1 := fun h => hm (Fin.ext h)
    simp [hne]
  · simp

/-- Factorial lower bound `m! ≥ (m / e)^m` (3 lines from `Real.sum_le_exp_of_nonneg`). -/
lemma nat_factorial_ge_div_exp_pow (m : ℕ) :
    ((m : ℝ) / Real.exp 1) ^ m ≤ (Nat.factorial m : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1)
  have hsingle : (m : ℝ) ^ m / (Nat.factorial m : ℝ) ≤
      ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (f := fun i => (m : ℝ) ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hle : (m : ℝ) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (m : ℝ) := hsingle.trans hsum
  have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hexp_pos : (0 : ℝ) < Real.exp (m : ℝ) := Real.exp_pos _
  rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ hexp_pos]
  have := (div_le_iff₀ hfact_pos).mp hle
  linarith

/-- Elementary growth inequality: `2 * k + 1 ≤ 2 ^ k` for every `k ≥ 3`. -/
lemma two_mul_add_one_le_two_pow {k : ℕ} (hk : 3 ≤ k) : 2 * k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases hn : 3 ≤ n
    · have hih := ih hn
      have h2 : 2 ≤ 2 ^ n := by
        calc 2 ≤ 2 * n + 1 := by omega
          _ ≤ 2 ^ n := hih
      rw [pow_succ]; omega
    · have hn2 : n = 2 := by omega
      subst hn2; norm_num

open scoped Matrix.Norms.L2Operator in
/-- **Counter occupation tail bound (`app_keep.tex:69–77` via `lem_occupation`):**
    When `d` counters evolve for time `t ∈ [0, 2]` with raising-block norm `≤ b_* √(r m d)`
    from level `0`, for `m ≥ 64 r b_*^2 d`:
    1. `D_m(t) ≤ (2 b_* √(r d))^m / √(m!) ≤ (1 / 2)^m`,
    2. If also `m ≥ 16 T` and `T ≥ 1`, then `(m + 1) * D_m(t) ≤ (1 / 256)^T = 256^(-T)`. -/
theorem counter_occupation_tail {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : HermitianMat ι ℂ) (level : ι → ℕ) (ψ : EuclideanSpace ℂ ι)
    (hψ_norm : ‖ψ‖ ≤ 1)
    (hψ_zero : ∀ x : ι, level x ≠ 0 → ψ.ofLp x = 0)
    (hH_tridiag : ∀ x y : ι, level x + 1 < level y ∨ level y + 1 < level x → H.mat x y = 0)
    {r b_star : ℝ} (hr : 0 < r) (hb : 0 < b_star) {d_cnt : ℕ} (hd : 1 ≤ d_cnt)
    (hH_block : ∀ m : ℕ, 1 ≤ m →
      ‖projEq level m * H.mat * projEq level (m - 1)‖ ≤ b_star * Real.sqrt (r * (d_cnt : ℝ)) * Real.sqrt m)
    {m T : ℕ} (hm_rb : (64 : ℝ) * r * b_star ^ 2 * (d_cnt : ℝ) ≤ (m : ℝ))
    (hm_T : 16 * T ≤ m) (hT : 1 ≤ T)
    {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    occNorm level m (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ) ≤ (1 / 2 : ℝ) ^ m ∧
    ((m + 1 : ℝ) * occNorm level m (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ) ≤
      (1 / 256 : ℝ) ^ T) := by
  set a : ℝ := b_star * Real.sqrt (r * (d_cnt : ℝ))
  have ha : 0 ≤ a := mul_nonneg hb.le (Real.sqrt_nonneg _)
  have hocc := lem_occupation H level ψ hψ_norm hψ_zero hH_tridiag ha hH_block m ht0
  have hat_le : (a * t) ^ m ≤ (2 * a) ^ m := by
    refine pow_le_pow_left₀ (mul_nonneg ha ht0) ?_ m
    nlinarith [ha, ht2]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have hd_pos : (0 : ℝ) < (d_cnt : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hd
    have : (0 : ℝ) < 64 * r * b_star ^ 2 * (d_cnt : ℝ) := by positivity
    linarith
  have hfact_ge := nat_factorial_ge_div_exp_pow m
  have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have ha2 : (2 * a) ^ 2 = 4 * r * b_star ^ 2 * (d_cnt : ℝ) := by
    dsimp [a]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hexp_lt4 : Real.exp 1 < 4 := by
    have h1 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3 : ℝ) := by
      have := Real.add_one_le_exp (-1 / 3 : ℝ); linarith
    have h2 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
      have hprod : Real.exp (1 / 3 : ℝ) * Real.exp (-1 / 3 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      have hpos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
      nlinarith
    have h3 : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have hpos : 0 ≤ Real.exp (1 / 3 : ℝ) := (Real.exp_pos _).le
    have hpow : (Real.exp (1 / 3 : ℝ)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hpos h2 3
    linarith [show (3 / 2 : ℝ) ^ 3 = 27 / 8 by norm_num]
  have hratio : (2 * a) ^ 2 * Real.exp 1 / (m : ℝ) ≤ 1 / 4 := by
    rw [ha2, div_le_iff₀ hm_pos]
    have h1 : 4 * r * b_star ^ 2 * (d_cnt : ℝ) * Real.exp 1 ≤ 4 * r * b_star ^ 2 * (d_cnt : ℝ) * 4 := by
      have hnn : 0 ≤ 4 * r * b_star ^ 2 * (d_cnt : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left hexp_lt4.le hnn
    linarith
  have hsq_bound : ((2 * a) ^ m / Real.sqrt (Nat.factorial m : ℝ)) ^ 2 ≤ ((1 / 2 : ℝ) ^ m) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hfact_pos.le, ← pow_mul, mul_comm m 2, pow_mul]
    have hdiv_pos : (0 : ℝ) < ((m : ℝ) / Real.exp 1) ^ m := by positivity
    calc ((2 * a) ^ 2) ^ m / (Nat.factorial m : ℝ)
        ≤ ((2 * a) ^ 2) ^ m / ((m : ℝ) / Real.exp 1) ^ m :=
          div_le_div_of_nonneg_left (by positivity) hdiv_pos hfact_ge
      _ = ((2 * a) ^ 2 * Real.exp 1 / (m : ℝ)) ^ m := by
          rw [← div_pow]; congr 1; field_simp [(Real.exp_pos 1).ne', hm_pos.ne']
      _ ≤ (1 / 4 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hratio m
      _ = ((1 / 2 : ℝ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
  have h2m : (2 * a) ^ m / Real.sqrt (Nat.factorial m : ℝ) ≤ (1 / 2 : ℝ) ^ m := by
    have hnn1 : 0 ≤ (2 * a) ^ m / Real.sqrt (Nat.factorial m : ℝ) := by positivity
    have hnn2 : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    nlinarith [sq_nonneg ((2 * a) ^ m / Real.sqrt (Nat.factorial m : ℝ) - (1 / 2 : ℝ) ^ m)]
  have hfirst : occNorm level m (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ) ≤ (1 / 2 : ℝ) ^ m :=
    hocc.trans ((div_le_div_of_nonneg_right hat_le (Real.sqrt_nonneg _)).trans h2m)
  refine ⟨hfirst, ?_⟩
  have hnat_bound : m + 1 ≤ 2 ^ (m - 8 * T) := by
    set k : ℕ := m - 8 * T
    have hk3 : 3 ≤ k := by omega
    have h2k : 2 * k + 1 ≤ 2 ^ k := two_mul_add_one_le_two_pow hk3
    have hmk : m + 1 ≤ 2 * k + 1 := by omega
    exact hmk.trans h2k
  have hreal_bound : (m + 1 : ℝ) * (1 / 2 : ℝ) ^ m ≤ (1 / 256 : ℝ) ^ T := by
    have hsplit : m = (m - 8 * T) + 8 * T := by omega
    have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 8 * T) * (256 : ℝ) ^ T := by
      conv_lhs => rw [hsplit]
      rw [pow_add, pow_mul]
      norm_num
    have hm1_le : (m + 1 : ℝ) ≤ (2 : ℝ) ^ (m - 8 * T) := by exact_mod_cast hnat_bound
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h256_pos : (0 : ℝ) < (256 : ℝ) ^ T := by positivity
    rw [_root_.one_div_pow, _root_.one_div_pow, mul_one_div, div_le_iff₀ h2m_pos]
    rw [hpow, mul_comm ((2 : ℝ) ^ (m - 8 * T)), ← mul_assoc, one_div_mul_cancel h256_pos.ne', one_mul]
    exact hm1_le
  exact (mul_le_mul_of_nonneg_left hfirst (by positivity)).trans hreal_bound

/-- **Heisenberg counter split (`eq:keep-split`, `app_keep.tex:78–84`):**
    If a counter `(Y_i, Z_i, Π_i)` satisfies `[Y_i, Z_i] = 2 i r (I - Π_i)`,
    `calY_i ψ = (Y_i + i Z_i) ψ = 0`, `[H, Z_i] = 0`, and
    `i [H, Y_i] = 2 r β (I - Π_i) A_i` (with `β_next = r t β > 0`), then
    `z_i ψ = (y_i + e_i) ψ` where `y_i = t⁻¹ ∫_0^t A_i(s) ds`, `e_i = -t⁻¹ ∫_0^t Π_i(s) A_i(s) ds`,
    and if `‖(Π_i A_i)(s) ψ‖ ≤ δ` on `[0, t]`, then `‖e_i ψ‖ ≤ δ` (hence `∑_i ‖e_i ψ‖^2 ≤ M δ^2`). -/
theorem keep_split_bound {M : ℕ} {d_tot : Type} [Fintype d_tot] [DecidableEq d_tot]
    (H : HermitianMat d_tot ℂ)
    (Y Z Pi A : Fin M → Matrix d_tot d_tot ℂ)
    {r β t δ : ℝ} (hr : 0 < r) (hβ : 0 < β) (ht : 0 < t) (_hδ : 0 ≤ δ)
    (ψ : EuclideanSpace ℂ d_tot)
    (hcalY0 : ∀ i : Fin M, (Y i + Complex.I • Z i) *ᵥ ψ.ofLp = 0)
    (hZ_comm : ∀ i : Fin M, H.mat * Z i = Z i * H.mat)
    (hY_comm : ∀ i : Fin M, Complex.I • (H.mat * Y i - Y i * H.mat) =
      ((2 * r * β : ℝ) : ℂ) • ((1 - Pi i) * A i))
    (htail : ∀ i : Fin M, ∀ s ∈ Icc (0 : ℝ) t,
      ‖WithLp.toLp 2 (heis H s (Pi i * A i) *ᵥ ψ.ofLp)‖ ≤ δ) :
    let β_next : ℝ := r * t * β
    let z : Fin M → Matrix d_tot d_tot ℂ := fun i =>
      (((2 * β_next)⁻¹ : ℝ) : ℂ) • (heis H t (Y i) + Complex.I • Z i)
    let y : Fin M → Matrix d_tot d_tot ℂ := fun i =>
      Matrix.of fun a b => (t⁻¹ : ℂ) * ∫ s in (0 : ℝ)..t, heis H s (A i) a b
    let e : Fin M → Matrix d_tot d_tot ℂ := fun i =>
      Matrix.of fun a b => -(t⁻¹ : ℂ) * ∫ s in (0 : ℝ)..t, heis H s (Pi i * A i) a b
    (∀ i : Fin M, z i *ᵥ ψ.ofLp = (y i + e i) *ᵥ ψ.ofLp) ∧
    (∀ i : Fin M, ‖WithLp.toLp 2 (e i *ᵥ ψ.ofLp)‖ ≤ δ) ∧
    (∑ i : Fin M, ‖WithLp.toLp 2 (e i *ᵥ ψ.ofLp)‖ ^ 2 ≤ (M : ℝ) * δ ^ 2) := by
  intro β_next z y e
  have hβn_pos : 0 < β_next := mul_pos (mul_pos hr ht) hβ
  have hvec_eq : ∀ i : Fin M, z i *ᵥ ψ.ofLp = (y i + e i) *ᵥ ψ.ofLp := by
    intro i
    -- Prove `heis H t (Y i + i Z i) = (Y i + i Z i) + 2 r β ∫_0^t heis H s ((1 - Pi i) A i) ds`
    have hZ_heis : heis H t (Z i) = Z i := by
      have hderiv : ∀ s : ℝ,
          let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d_tot)
          let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d_tot)
          let _ : NormedAlgebra ℝ (Matrix d_tot d_tot ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
          HasDerivAt (fun r => heis H r (Z i)) 0 s := fun s => by
        let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d_tot)
        let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d_tot)
        let _ : NormedAlgebra ℝ (Matrix d_tot d_tot ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
        have hd := heis_deriv H s (Z i)
        rw [heis_comm_H, hZ_comm i, sub_self, smul_zero,
          show heis H s (0 : Matrix d_tot d_tot ℂ) = 0 from by unfold heis; simp] at hd
        exact hd
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d_tot)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d_tot)
      let _ : NormedAlgebra ℝ (Matrix d_tot d_tot ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv s) (continuous_const.intervalIntegrable 0 t)
      simp only [intervalIntegral.integral_zero, heis_zero] at hftc
      exact sub_eq_zero.mp hftc.symm
    have hY_entry : ∀ a b : d_tot,
        heis H t (Y i) a b - Y i a b =
          ((2 * r * β : ℝ) : ℂ) * ∫ s in (0 : ℝ)..t, heis H s ((1 - Pi i) * A i) a b := by
      intro a b
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d_tot)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d_tot)
      let _ : NormedAlgebra ℝ (Matrix d_tot d_tot ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
      let eval_lin : Matrix d_tot d_tot ℂ →ₗ[ℝ] ℂ :=
        { toFun := fun X => X a b
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let eval_clm : Matrix d_tot d_tot ℂ →L[ℝ] ℂ := eval_lin.toContinuousLinearMap
      have hd : ∀ s : ℝ, HasDerivAt (fun u => heis H u (Y i) a b)
          (((2 * r * β : ℝ) : ℂ) * heis H s ((1 - Pi i) * A i) a b) s := by
        intro s
        have h1 := heis_deriv H s (Y i)
        have hcomm : Complex.I • (H.mat * heis H s (Y i) - heis H s (Y i) * H.mat) =
            ((2 * r * β : ℝ) : ℂ) • heis H s ((1 - Pi i) * A i) := by
          rw [heis_comm_H, hY_comm i]; unfold heis; simp only [Matrix.mul_smul, Matrix.smul_mul]
        rw [hcomm] at h1
        exact eval_clm.hasFDerivAt.comp_hasDerivAt s h1
      have hcont : Continuous (fun s => ((2 * r * β : ℝ) : ℂ) * heis H s ((1 - Pi i) * A i) a b) :=
        continuous_const.mul ((continuous_apply b).comp ((continuous_apply a).comp
          (continuous_heis H ((1 - Pi i) * A i))))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hd s) (hcont.intervalIntegrable 0 t)
      rw [heis_zero, intervalIntegral.integral_const_mul] at hftc
      exact hftc.symm
    have hsplit_mat : heis H t (Y i) + Complex.I • Z i =
        (Y i + Complex.I • Z i) + ((2 * β_next : ℝ) : ℂ) • (y i + e i) := by
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, y, e, Matrix.of_apply]
      have hdiff := hY_entry a b
      have hsub : ∀ s : ℝ, heis H s ((1 - Pi i) * A i) a b =
          heis H s (A i) a b - heis H s (Pi i * A i) a b := fun s => by
        unfold heis
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
      have hint_A : IntervalIntegrable (fun s => heis H s (A i) a b) volume 0 t :=
        ((continuous_apply b).comp ((continuous_apply a).comp (continuous_heis H (A i)))).intervalIntegrable 0 t
      have hint_PA : IntervalIntegrable (fun s => heis H s (Pi i * A i) a b) volume 0 t :=
        ((continuous_apply b).comp ((continuous_apply a).comp
          (continuous_heis H (Pi i * A i)))).intervalIntegrable 0 t
      have hint_split : ∫ s in (0 : ℝ)..t, heis H s ((1 - Pi i) * A i) a b =
          (∫ s in (0 : ℝ)..t, heis H s (A i) a b) - ∫ s in (0 : ℝ)..t, heis H s (Pi i * A i) a b := by
        simp_rw [hsub]
        exact intervalIntegral.integral_sub hint_A hint_PA
      rw [hint_split] at hdiff
      have ht_cne : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      have hcoef : ((2 * β_next : ℝ) : ℂ) * (t : ℂ)⁻¹ = ((2 * r * β : ℝ) : ℂ) := by
        dsimp [β_next]; push_cast; field_simp [ht_cne]
      have hmul : ((2 * β_next : ℝ) : ℂ) *
          ((t : ℂ)⁻¹ * (∫ s in (0 : ℝ)..t, heis H s (A i) a b) +
            -(t : ℂ)⁻¹ * (∫ s in (0 : ℝ)..t, heis H s (Pi i * A i) a b)) =
          ((2 * r * β : ℝ) : ℂ) *
            ((∫ s in (0 : ℝ)..t, heis H s (A i) a b) -
              ∫ s in (0 : ℝ)..t, heis H s (Pi i * A i) a b) := by
        calc _ = (((2 * β_next : ℝ) : ℂ) * (t : ℂ)⁻¹) *
              ((∫ s in (0 : ℝ)..t, heis H s (A i) a b) -
                ∫ s in (0 : ℝ)..t, heis H s (Pi i * A i) a b) := by ring
          _ = _ := by rw [hcoef]
      rw [hmul, ← hdiff]
      ring
    dsimp [z]
    rw [hsplit_mat, Matrix.smul_mulVec, Matrix.add_mulVec, hcalY0 i, zero_add,
      Matrix.smul_mulVec]
    have hinv : (((2 * β_next)⁻¹ : ℝ) : ℂ) * ((2 * β_next : ℝ) : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ (show (2 * β_next : ℝ) ≠ 0 by linarith)
    ext a
    simp only [_root_.Pi.smul_apply, smul_eq_mul, Complex.real_smul, ← mul_assoc, hinv, one_mul]
  have he_norm : ∀ i : Fin M, ‖WithLp.toLp 2 (e i *ᵥ ψ.ofLp)‖ ≤ δ := by
    intro i
    let g : ℝ → EuclideanSpace ℂ d_tot := fun s =>
      WithLp.toLp 2 (heis H s (Pi i * A i) *ᵥ ψ.ofLp)
    have hg_cont : Continuous g := by
      refine (PiLp.continuous_toLp 2 (fun _ : d_tot => ℂ)).comp (continuous_pi fun a => ?_)
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun b _ =>
        ((continuous_apply b).comp ((continuous_apply a).comp
          (continuous_heis H (Pi i * A i)))).mul continuous_const
    have he_eq : WithLp.toLp 2 (e i *ᵥ ψ.ofLp) = (-(t⁻¹ : ℂ)) • ∫ s in (0 : ℝ)..t, g s := by
      ext a
      have hcomm := (EuclideanSpace.proj (𝕜 := ℂ) a).intervalIntegral_comp_comm
        (hg_cont.intervalIntegrable (μ := volume) 0 t)
      have hga : (∫ s in (0 : ℝ)..t, g s).ofLp a =
          ∫ s in (0 : ℝ)..t, (heis H s (Pi i * A i) *ᵥ ψ.ofLp) a := by
        change (EuclideanSpace.proj (𝕜 := ℂ) a) (∫ s in (0 : ℝ)..t, g s) =
          ∫ s in (0 : ℝ)..t, (EuclideanSpace.proj (𝕜 := ℂ) a) (g s)
        exact hcomm.symm
      rw [WithLp.ofLp_smul, _root_.Pi.smul_apply, smul_eq_mul, hga]
      simp only [e, Matrix.mulVec, dotProduct, Matrix.of_apply]
      have hint_b : ∀ b : d_tot,
          IntervalIntegrable (fun s => heis H s (Pi i * A i) a b * ψ.ofLp b) volume 0 t :=
        fun b => (((continuous_apply b).comp ((continuous_apply a).comp
          (continuous_heis H (Pi i * A i)))).mul continuous_const).intervalIntegrable 0 t
      rw [intervalIntegral.integral_finsetSum (fun b _ => hint_b b), Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [intervalIntegral.integral_mul_const]
      ring
    rw [he_eq, norm_smul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have hnorm_int : ‖∫ s in (0 : ℝ)..t, g s‖ ≤ ∫ s in (0 : ℝ)..t, ‖g s‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.le
    have hmono : ∫ s in (0 : ℝ)..t, ‖g s‖ ≤ ∫ _s in (0 : ℝ)..t, δ :=
      intervalIntegral.integral_mono_on ht.le (hg_cont.norm.intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t) (fun s hs => htail i s hs)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    calc t⁻¹ * ‖∫ s in (0 : ℝ)..t, g s‖
        ≤ t⁻¹ * (t * δ) := mul_le_mul_of_nonneg_left (hnorm_int.trans hmono) (inv_nonneg.mpr ht.le)
      _ = δ := by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  refine ⟨hvec_eq, he_norm, ?_⟩
  calc ∑ i : Fin M, ‖WithLp.toLp 2 (e i *ᵥ ψ.ofLp)‖ ^ 2
      ≤ ∑ _i : Fin M, δ ^ 2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (he_norm i) 2
    _ = (M : ℝ) * δ ^ 2 := by simp

/-- Register-separable unitary evolution factors across registers:
    `unitaryEvol (regHerm k H_loc) t = regOp k (unitaryEvol H_loc t)`. -/
lemma unitaryEvol_regHerm {B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (k : Fin B) (H_loc : HermitianMat d ℂ) (t : ℝ) :
    unitaryEvol (regHerm k H_loc) t = regOp k (unitaryEvol H_loc t) := by
  symm
  refine unitaryEvol_unique_of_hasDerivAt (regHerm k H_loc)
    (g := fun r => regOp k (unitaryEvol H_loc r))
    (by rw [unitaryEvol_zero, regOp_one]) ?_ t
  intro s
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := Fin B → d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := Fin B → d)
  let _ : NormedAlgebra ℝ (Matrix (Fin B → d) (Fin B → d) ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  let emb_lin : Matrix d d ℂ →ₗ[ℝ] Matrix (Fin B → d) (Fin B → d) ℂ :=
    { toFun := regOp k
      map_add' := regOp_add k
      map_smul' := fun r X => by
        simp only [RingHom.id_apply]
        ext x y; simp only [regOp_apply, Matrix.smul_apply, Complex.real_smul]; split_ifs <;> simp }
  let emb : Matrix d d ℂ →L[ℝ] Matrix (Fin B → d) (Fin B → d) ℂ := emb_lin.toContinuousLinearMap
  have hd := emb.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_unitaryEvol H_loc s)
  refine hd.congr_deriv ?_
  change regOp k (((-Complex.I) • H_loc.mat) * unitaryEvol H_loc s) =
    ((-Complex.I) • regOp k H_loc.mat) * regOp k (unitaryEvol H_loc s)
  rw [← regOp_mul_same, ← regOp_smul]

/-- Cross-register commutation inside a register-separable pulse (`app_keep.tex:106–109`):
    If `H = ∑_a regHerm a (H_loc a)` on `B` registers (fixed controls), then even after
    arbitrary past conjugation by a unitary `U_past`, `x_{k}(u)` and `x_{l}(t)` commute
    for `k ≠ l`. -/
lemma heis_regOp_comm_diff {B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (H_loc : Fin B → HermitianMat d ℂ)
    (U_past : Matrix (Fin B → d) (Fin B → d) ℂ) (hU : U_past ∈ Matrix.unitaryGroup (Fin B → d) ℂ)
    {k l : Fin B} (hkl : k ≠ l) (X Y : Matrix d d ℂ) (u t : ℝ) :
    let H : HermitianMat (Fin B → d) ℂ := ∑ a : Fin B, regHerm a (H_loc a)
    (U_pastᴴ * heis H u (regOp k X) * U_past) * (U_pastᴴ * heis H t (regOp l Y) * U_past) =
      (U_pastᴴ * heis H t (regOp l Y) * U_past) * (U_pastᴴ * heis H u (regOp k X) * U_past) := by
  intro H
  have hheis_reg : ∀ (a : Fin B) (Z : Matrix d d ℂ) (s : ℝ),
      heis H s (regOp a Z) = regOp a (heis (H_loc a) s Z) := by
    intro a Z s
    have hH_split : H = regHerm a (H_loc a) + ∑ b ∈ Finset.univ.erase a, regHerm b (H_loc b) := by
      dsimp [H]; exact (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
    have hcomm_rest : (regHerm a (H_loc a)).mat * (∑ b ∈ Finset.univ.erase a, regHerm b (H_loc b)).mat =
        (∑ b ∈ Finset.univ.erase a, regHerm b (H_loc b)).mat * (regHerm a (H_loc a)).mat := by
      rw [HermitianMat.mat_finset_sum, Matrix.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b hb =>
        regOp_comm_diff (Ne.symm (Finset.mem_erase.mp hb).1) _ _
    have hU_fac : unitaryEvol H s =
        unitaryEvol (regHerm a (H_loc a)) s *
          unitaryEvol (∑ b ∈ Finset.univ.erase a, regHerm b (H_loc b)) s := by
      rw [hH_split]; exact unitaryEvol_add_of_commute _ _ hcomm_rest s
    set H_rest : HermitianMat (Fin B → d) ℂ := ∑ b ∈ Finset.univ.erase a, regHerm b (H_loc b)
    have hZ_comm_rest : H_rest.mat * regOp a Z = regOp a Z * H_rest.mat := by
      dsimp [H_rest]
      rw [HermitianMat.mat_finset_sum, Finset.sum_mul, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun b hb => regOp_comm_diff (Finset.mem_erase.mp hb).1 _ _
    have hZ_heis_rest : heis H_rest s (regOp a Z) = regOp a Z := by
      have hd : ∀ r : ℝ,
          let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := Fin B → d)
          let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := Fin B → d)
          let _ : NormedAlgebra ℝ (Matrix (Fin B → d) (Fin B → d) ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
          HasDerivAt (fun τ => heis H_rest τ (regOp a Z)) 0 r := fun r => by
        let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := Fin B → d)
        let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := Fin B → d)
        let _ : NormedAlgebra ℝ (Matrix (Fin B → d) (Fin B → d) ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
        have h1 := heis_deriv H_rest r (regOp a Z)
        rw [heis_comm_H, hZ_comm_rest, sub_self, smul_zero,
          show heis H_rest r (0 : Matrix (Fin B → d) (Fin B → d) ℂ) = 0 from by unfold heis; simp] at h1
        exact h1
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := Fin B → d)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := Fin B → d)
      let _ : NormedAlgebra ℝ (Matrix (Fin B → d) (Fin B → d) ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => hd r) (continuous_const.intervalIntegrable 0 s)
      simp only [intervalIntegral.integral_zero, heis_zero] at hftc
      exact sub_eq_zero.mp hftc.symm
    have hU_rest_comm : unitaryEvol H_rest s * regOp a Z = regOp a Z * unitaryEvol H_rest s := by
      have hu : unitaryEvol H_rest s * (unitaryEvol H_rest s)ᴴ = 1 :=
        (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H_rest s)
      calc unitaryEvol H_rest s * regOp a Z
          = unitaryEvol H_rest s * heis H_rest s (regOp a Z) := by rw [hZ_heis_rest]
        _ = (unitaryEvol H_rest s * (unitaryEvol H_rest s)ᴴ) * regOp a Z * unitaryEvol H_rest s := by
            unfold heis; simp only [Matrix.mul_assoc]
        _ = regOp a Z * unitaryEvol H_rest s := by rw [hu, Matrix.one_mul]
    have hUa : unitaryEvol (regHerm a (H_loc a)) s = regOp a (unitaryEvol (H_loc a) s) :=
      unitaryEvol_regHerm a (H_loc a) s
    have hUa_comm : unitaryEvol H_rest s * regOp a (heis (H_loc a) s Z) =
        regOp a (heis (H_loc a) s Z) * unitaryEvol H_rest s := by
      -- Same proof applied to `heis (H_loc a) s Z`
      have hcomm' : H_rest.mat * regOp a (heis (H_loc a) s Z) =
          regOp a (heis (H_loc a) s Z) * H_rest.mat := by
        dsimp [H_rest]
        rw [HermitianMat.mat_finset_sum, Finset.sum_mul, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun b hb => regOp_comm_diff (Finset.mem_erase.mp hb).1 _ _
      have hheis' : heis H_rest s (regOp a (heis (H_loc a) s Z)) = regOp a (heis (H_loc a) s Z) := by
        have hd : ∀ r : ℝ,
            let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := Fin B → d)
            let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := Fin B → d)
            let _ : NormedAlgebra ℝ (Matrix (Fin B → d) (Fin B → d) ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
            HasDerivAt (fun τ => heis H_rest τ (regOp a (heis (H_loc a) s Z))) 0 r := fun r => by
          let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := Fin B → d)
          let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := Fin B → d)
          let _ : NormedAlgebra ℝ (Matrix (Fin B → d) (Fin B → d) ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
          have h1 := heis_deriv H_rest r (regOp a (heis (H_loc a) s Z))
          rw [heis_comm_H, hcomm', sub_self, smul_zero,
            show heis H_rest r (0 : Matrix (Fin B → d) (Fin B → d) ℂ) = 0 from by unfold heis; simp] at h1
          exact h1
        let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := Fin B → d)
        let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := Fin B → d)
        let _ : NormedAlgebra ℝ (Matrix (Fin B → d) (Fin B → d) ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ => hd r) (continuous_const.intervalIntegrable 0 s)
        simp only [intervalIntegral.integral_zero, heis_zero] at hftc
        exact sub_eq_zero.mp hftc.symm
      have hu : unitaryEvol H_rest s * (unitaryEvol H_rest s)ᴴ = 1 :=
        (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H_rest s)
      calc unitaryEvol H_rest s * regOp a (heis (H_loc a) s Z)
          = unitaryEvol H_rest s * heis H_rest s (regOp a (heis (H_loc a) s Z)) := by rw [hheis']
        _ = (unitaryEvol H_rest s * (unitaryEvol H_rest s)ᴴ) * regOp a (heis (H_loc a) s Z) *
            unitaryEvol H_rest s := by unfold heis; simp only [Matrix.mul_assoc]
        _ = regOp a (heis (H_loc a) s Z) * unitaryEvol H_rest s := by rw [hu, Matrix.one_mul]
    have hu_rest : (unitaryEvol H_rest s)ᴴ * unitaryEvol H_rest s = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary H_rest s)
    unfold heis at hUa_comm ⊢
    rw [hU_fac, Matrix.conjTranspose_mul, hUa, regOp_conjTranspose]
    calc (unitaryEvol H_rest s)ᴴ * regOp a (unitaryEvol (H_loc a) s)ᴴ * regOp a Z *
          (regOp a (unitaryEvol (H_loc a) s) * unitaryEvol H_rest s)
        = (unitaryEvol H_rest s)ᴴ *
          (regOp a ((unitaryEvol (H_loc a) s)ᴴ * Z * unitaryEvol (H_loc a) s) * unitaryEvol H_rest s) := by
          simp only [Matrix.mul_assoc, ← regOp_mul_same]
      _ = ((unitaryEvol H_rest s)ᴴ * unitaryEvol H_rest s) *
          regOp a ((unitaryEvol (H_loc a) s)ᴴ * Z * unitaryEvol (H_loc a) s) := by
          rw [← hUa_comm]; simp only [Matrix.mul_assoc]
      _ = regOp a ((unitaryEvol (H_loc a) s)ᴴ * Z * unitaryEvol (H_loc a) s) := by
          rw [hu_rest, Matrix.one_mul]
  rw [hheis_reg k X u, hheis_reg l Y t]
  have hUU : U_past * U_pastᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  calc (U_pastᴴ * regOp k (heis (H_loc k) u X) * U_past) *
        (U_pastᴴ * regOp l (heis (H_loc l) t Y) * U_past)
      = U_pastᴴ * regOp k (heis (H_loc k) u X) * (U_past * U_pastᴴ) *
        regOp l (heis (H_loc l) t Y) * U_past := by simp only [Matrix.mul_assoc]
    _ = U_pastᴴ * (regOp k (heis (H_loc k) u X) * regOp l (heis (H_loc l) t Y)) * U_past := by
        rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U_pastᴴ * (regOp l (heis (H_loc l) t Y) * regOp k (heis (H_loc k) u X)) * U_past := by
        rw [regOp_comm_diff hkl]
    _ = U_pastᴴ * regOp l (heis (H_loc l) t Y) * (U_past * U_pastᴴ) *
        regOp k (heis (H_loc k) u X) * U_past := by
        rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (U_pastᴴ * regOp l (heis (H_loc l) t Y) * U_past) *
        (U_pastᴴ * regOp k (heis (H_loc k) u X) * U_past) := by simp only [Matrix.mul_assoc]

/-- **Cross-register work bound (`eq:register-work`, `app_keep.tex:112–117`):**
    If Hermitian register operators `x_{k,i}(u), x_{k,i}(t)` commute across distinct registers
    `k ≠ l`, then with averages `A_i(s) = B⁻¹ ∑_k x_{k,i}(s)` and disagreement
    `J(s) = B⁻¹ ∑_{k,i} ‖(x_{k,i}(s) - A_i(s)) ψ‖^2`:
    `(B - 1) |∑_i Im ⟨A_i(u) A_i(t)⟩| = |B⁻¹ ∑_{k,i} Im ⟨(x_{k,i}(u) - A_i(u))(x_{k,i}(t) - A_i(t))⟩| ≤ √(J(u) J(t))`. -/
theorem register_work_bound {B M : ℕ} {d_tot : Type} [Fintype d_tot] [DecidableEq d_tot]
    (hB : 2 ≤ B) (ψ : EuclideanSpace ℂ d_tot)
    (xu xt : Fin B → Fin M → Matrix d_tot d_tot ℂ)
    (hxuH : ∀ k i, (xu k i).IsHermitian) (hxtH : ∀ k i, (xt k i).IsHermitian)
    (hcomm : ∀ (i : Fin M) {k l : Fin B}, k ≠ l → xu k i * xt l i = xt l i * xu k i) :
    let Au : Fin M → Matrix d_tot d_tot ℂ := fun i => (((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, xu k i
    let At : Fin M → Matrix d_tot d_tot ℂ := fun i => (((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, xt k i
    let Ju : ℝ := (B : ℝ)⁻¹ * ∑ k : Fin B, ∑ i : Fin M,
      ‖WithLp.toLp 2 ((xu k i - Au i) *ᵥ ψ.ofLp)‖ ^ 2
    let Jt : ℝ := (B : ℝ)⁻¹ * ∑ k : Fin B, ∑ i : Fin M,
      ‖WithLp.toLp 2 ((xt k i - At i) *ᵥ ψ.ofLp)‖ ^ 2
    ((B : ℝ) - 1) * |∑ i : Fin M, (vecExpVal ψ (Au i * At i)).im| =
      |(B : ℝ)⁻¹ * ∑ k : Fin B, ∑ i : Fin M,
        (vecExpVal ψ ((xu k i - Au i) * (xt k i - At i))).im| ∧
    ((B : ℝ) - 1) * |∑ i : Fin M, (vecExpVal ψ (Au i * At i)).im| ≤
      Real.sqrt (Ju * Jt) := by
  intro Au At Ju Jt
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hBne : (B : ℝ) ≠ 0 := hBpos.ne'
  have hB1_nn : (0 : ℝ) ≤ (B : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith
  have hAuH : ∀ i, (Au i)ᴴ = Au i := fun i => by
    dsimp [Au]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have hsm : ∀ X : Matrix d_tot d_tot ℂ, star (B : ℝ)⁻¹ • X = (((B : ℝ)⁻¹ : ℝ) : ℂ) • X := fun X => by
      ext a b; simp [Complex.real_smul]
    rw [hsm]
    congr 1; refine Finset.sum_congr rfl fun k _ => hxuH k i
  -- Step 1: Exact algebraic identity `(B - 1) ∑_i Im ⟨Au_i At_i⟩ = B⁻¹ ∑_{k, i} Im ⟨(xu_{k,i} - Au_i)(xt_{k,i} - At_i)⟩`
  have hid_i : ∀ i : Fin M,
      ((B : ℝ) - 1) * (vecExpVal ψ (Au i * At i)).im =
        (B : ℝ)⁻¹ * ∑ k : Fin B, (vecExpVal ψ ((xu k i - Au i) * (xt k i - At i))).im := by
    intro i
    -- Cross terms `k ≠ l` are Hermitian so their imaginary part is 0
    have hdiag : (vecExpVal ψ (Au i * At i)).im =
        (B : ℝ)⁻¹ ^ 2 * ∑ k : Fin B, (vecExpVal ψ (xu k i * xt k i)).im := by
      have hprod : Au i * At i =
          ((((B : ℝ)⁻¹ ^ 2 : ℝ) : ℂ)) • ∑ k : Fin B, ∑ l : Fin B, xu k i * xt l i := by
        dsimp [Au, At]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun k _ => Matrix.mul_sum _ _ _
      rw [hprod, vecExpVal_smul, Complex.im_ofReal_mul]
      have hlin : vecExpVal ψ (∑ k : Fin B, ∑ l : Fin B, xu k i * xt l i) =
          ∑ k : Fin B, ∑ l : Fin B, vecExpVal ψ (xu k i * xt l i) := by
        simp only [vecExpVal, Matrix.sum_mulVec, dotProduct_sum]
      rw [hlin, Complex.im_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.im_sum, Finset.sum_eq_single k]
      · intro l _ hlk
        have hH : (xu k i * xt l i).IsHermitian := by
          show (xu k i * xt l i)ᴴ = xu k i * xt l i
          rw [Matrix.conjTranspose_mul, hxuH k i, hxtH l i, ← hcomm i (Ne.symm hlk)]
        exact vecExpVal_hermitian_im ψ hH
      · simp
    -- Expand `∑_k Im ⟨(xu_{k,i} - Au_i)(xt_{k,i} - At_i)⟩`
    have hexp : ∑ k : Fin B, (vecExpVal ψ ((xu k i - Au i) * (xt k i - At i))).im =
        (∑ k : Fin B, (vecExpVal ψ (xu k i * xt k i)).im) - (B : ℝ) * (vecExpVal ψ (Au i * At i)).im := by
      have hterm : ∀ k : Fin B,
          (vecExpVal ψ ((xu k i - Au i) * (xt k i - At i))).im =
          (vecExpVal ψ (xu k i * xt k i)).im - (vecExpVal ψ (xu k i * At i)).im -
          (vecExpVal ψ (Au i * xt k i)).im + (vecExpVal ψ (Au i * At i)).im := fun k => by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
        have hsub : ∀ X Y : Matrix d_tot d_tot ℂ, vecExpVal ψ (X - Y) = vecExpVal ψ X - vecExpVal ψ Y :=
          fun X Y => by simp [vecExpVal, Matrix.sub_mulVec, dotProduct_sub]
        rw [hsub, hsub, hsub]
        simp only [Complex.sub_im]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hs1 : ∑ k : Fin B, (vecExpVal ψ (xu k i * At i)).im =
          (B : ℝ) * (vecExpVal ψ (Au i * At i)).im := by
        have hlin : (B : ℂ) • (Au i * At i) = ∑ k : Fin B, xu k i * At i := by
          dsimp [Au]; rw [Matrix.smul_mul, Finset.sum_mul]
          have h1 : (B : ℂ) * (((B : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hBne
          ext a b
          simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, ← mul_assoc, h1, one_mul]
        have hsum : vecExpVal ψ (∑ k : Fin B, xu k i * At i) =
            ∑ k : Fin B, vecExpVal ψ (xu k i * At i) := by
          simp only [vecExpVal, Matrix.sum_mulVec, dotProduct_sum]
        rw [← Complex.im_sum, ← hsum, ← hlin, vecExpVal_smul]
        have hBc : (B : ℂ) = ((B : ℝ) : ℂ) := by simp
        rw [hBc, Complex.im_ofReal_mul]
      have hs2 : ∑ k : Fin B, (vecExpVal ψ (Au i * xt k i)).im =
          (B : ℝ) * (vecExpVal ψ (Au i * At i)).im := by
        have hlin : (B : ℂ) • (Au i * At i) = ∑ k : Fin B, Au i * xt k i := by
          dsimp [At]; rw [Matrix.mul_smul, Matrix.mul_sum]
          have h1 : (B : ℂ) * (((B : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hBne
          ext a b
          simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, ← mul_assoc, h1, one_mul]
        have hsum : vecExpVal ψ (∑ k : Fin B, Au i * xt k i) =
            ∑ k : Fin B, vecExpVal ψ (Au i * xt k i) := by
          simp only [vecExpVal, Matrix.sum_mulVec, dotProduct_sum]
        rw [← Complex.im_sum, ← hsum, ← hlin, vecExpVal_smul]
        have hBc : (B : ℂ) = ((B : ℝ) : ℂ) := by simp
        rw [hBc, Complex.im_ofReal_mul]
      rw [hs1, hs2]; ring
    rw [hexp, hdiag]
    field_simp [hBne]
  have hid : ((B : ℝ) - 1) * |∑ i : Fin M, (vecExpVal ψ (Au i * At i)).im| =
      |(B : ℝ)⁻¹ * ∑ k : Fin B, ∑ i : Fin M,
        (vecExpVal ψ ((xu k i - Au i) * (xt k i - At i))).im| := by
    rw [← abs_of_nonneg hB1_nn, ← abs_mul, Finset.mul_sum]
    congr 1
    simp_rw [hid_i, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  refine ⟨hid, ?_⟩
  rw [hid, abs_mul, abs_of_nonneg (inv_nonneg.mpr hBpos.le)]
  have hterm_cs : ∀ (k : Fin B) (i : Fin M),
      |(vecExpVal ψ ((xu k i - Au i) * (xt k i - At i))).im| ≤
        ‖WithLp.toLp 2 ((xu k i - Au i) *ᵥ ψ.ofLp)‖ *
        ‖WithLp.toLp 2 ((xt k i - At i) *ᵥ ψ.ofLp)‖ := by
    intro k i
    have hH : (xu k i - Au i)ᴴ = xu k i - Au i := by
      rw [Matrix.conjTranspose_sub, hxuH k i, hAuH i]
    have hinner : vecExpVal ψ ((xu k i - Au i) * (xt k i - At i)) =
        inner ℂ (WithLp.toLp 2 ((xu k i - Au i) *ᵥ ψ.ofLp))
          (WithLp.toLp 2 ((xt k i - At i) *ᵥ ψ.ofLp)) := by
      rw [vecExpVal_mul, hH, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hinner]
    exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
  have hsum_le : |∑ k : Fin B, ∑ i : Fin M,
        (vecExpVal ψ ((xu k i - Au i) * (xt k i - At i))).im| ≤
      ∑ p : Fin B × Fin M,
        ‖WithLp.toLp 2 ((xu p.1 p.2 - Au p.2) *ᵥ ψ.ofLp)‖ *
        ‖WithLp.toLp 2 ((xt p.1 p.2 - At p.2) *ᵥ ψ.ofLp)‖ := by
    rw [← Fintype.sum_prod_type']
    calc |∑ p : Fin B × Fin M, (vecExpVal ψ ((xu p.1 p.2 - Au p.2) * (xt p.1 p.2 - At p.2))).im|
        ≤ ∑ p : Fin B × Fin M, |(vecExpVal ψ ((xu p.1 p.2 - Au p.2) * (xt p.1 p.2 - At p.2))).im| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun p _ => hterm_cs p.1 p.2
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun p : Fin B × Fin M => ‖WithLp.toLp 2 ((xu p.1 p.2 - Au p.2) *ᵥ ψ.ofLp)‖)
    (fun p : Fin B × Fin M => ‖WithLp.toLp 2 ((xt p.1 p.2 - At p.2) *ᵥ ψ.ofLp)‖)
  have hJu_nn : 0 ≤ Ju := mul_nonneg (inv_nonneg.mpr hBpos.le)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hJt_nn : 0 ≤ Jt := mul_nonneg (inv_nonneg.mpr hBpos.le)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hprod_sqrt :
      (B : ℝ)⁻¹ * (Real.sqrt (∑ p : Fin B × Fin M, ‖WithLp.toLp 2 ((xu p.1 p.2 - Au p.2) *ᵥ ψ.ofLp)‖ ^ 2) *
        Real.sqrt (∑ p : Fin B × Fin M, ‖WithLp.toLp 2 ((xt p.1 p.2 - At p.2) *ᵥ ψ.ofLp)‖ ^ 2)) =
      Real.sqrt (Ju * Jt) := by
    have h1 : ∑ p : Fin B × Fin M, ‖WithLp.toLp 2 ((xu p.1 p.2 - Au p.2) *ᵥ ψ.ofLp)‖ ^ 2 =
        (B : ℝ) * Ju := by
      dsimp [Ju]; rw [Fintype.sum_prod_type, ← mul_assoc, mul_inv_cancel₀ hBne, one_mul]
    have h2 : ∑ p : Fin B × Fin M, ‖WithLp.toLp 2 ((xt p.1 p.2 - At p.2) *ᵥ ψ.ofLp)‖ ^ 2 =
        (B : ℝ) * Jt := by
      dsimp [Jt]; rw [Fintype.sum_prod_type, ← mul_assoc, mul_inv_cancel₀ hBne, one_mul]
    rw [h1, h2, Real.sqrt_mul hBpos.le, Real.sqrt_mul hBpos.le, Real.sqrt_mul hJu_nn]
    have hsqB : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) := Real.mul_self_sqrt hBpos.le
    calc (B : ℝ)⁻¹ * (Real.sqrt (B : ℝ) * Real.sqrt Ju * (Real.sqrt (B : ℝ) * Real.sqrt Jt))
        = ((B : ℝ)⁻¹ * (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ))) * (Real.sqrt Ju * Real.sqrt Jt) := by ring
      _ = Real.sqrt Ju * Real.sqrt Jt := by rw [hsqB, inv_mul_cancel₀ hBne, one_mul]
  calc (B : ℝ)⁻¹ * |∑ k : Fin B, ∑ i : Fin M, (vecExpVal ψ ((xu k i - Au i) * (xt k i - At i))).im|
      ≤ (B : ℝ)⁻¹ * (Real.sqrt (∑ p : Fin B × Fin M, ‖WithLp.toLp 2 ((xu p.1 p.2 - Au p.2) *ᵥ ψ.ofLp)‖ ^ 2) *
          Real.sqrt (∑ p : Fin B × Fin M, ‖WithLp.toLp 2 ((xt p.1 p.2 - At p.2) *ᵥ ψ.ofLp)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hsum_le.trans hcs) (inv_nonneg.mpr hBpos.le)
    _ = Real.sqrt (Ju * Jt) := hprod_sqrt

/-- **Retained-batch feedback step inequality (`eq:keep-step`, `app_keep.tex:86–123`, `j ≥ 2`):**
    Combines `lem_update_operator` (`λ = 1/2`), `cov_identity_conserve`, `register_work_bound`,
    and `nonincreasing_stop_work_sq` to prove:
    `θ * E[L(u^2, y_{j+1})] + (1/2) * E[‖y_{j+1} - y_j‖^2] ≤ L(0, y_j) + 4 (1 + r) M δ`
    for `θ = 1 - 2 r / (B - 1)`. -/
theorem keep_step_ineq {B M : ℕ} {d_tot : Type} [Fintype d_tot] [DecidableEq d_tot]
    (hB : 2 ≤ B) (H : HermitianMat d_tot ℂ)
    (X_reg : Fin B → Fin M → HermitianMat d_tot ℂ)
    (C P : Fin M → HermitianMat d_tot ℂ)
    (Pi_cur Pi_prev y e : Fin M → Matrix d_tot d_tot ℂ)
    {r β δ : ℝ} (hr : 0 ≤ r) (hβ : β ≠ 0) (hδ : 0 ≤ δ)
    (ψ : Ket d_tot)
    (hPi_herm : ∀ i : Fin M,
      let A_i : Matrix d_tot d_tot ℂ := (((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, (X_reg k i).mat
      ((Pi_cur i + Pi_prev i) * A_i).IsHermitian)
    (hH_form :
      let A : Fin M → HermitianMat d_tot ℂ := fun i => ((B : ℝ)⁻¹) • ∑ k : Fin B, X_reg k i
      let D : Fin M → HermitianMat d_tot ℂ := fun i => ((B : ℝ)⁻¹) • ∑ k : Fin B, (X_reg k i ^ 2)
      H.mat = ((β ^ 2 : ℝ) : ℂ) • ∑ i : Fin M, ((C i).mat * (A i).mat + (A i).mat * (C i).mat - (D i).mat))
    (hC_comm : ∀ i : Fin M, (C i).mat * H.mat = H.mat * (C i).mat)
    (hP_comm_A : ∀ i : Fin M,
      let A_i : Matrix d_tot d_tot ℂ := (((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, (X_reg k i).mat
      (P i).mat * A_i = A_i * (P i).mat)
    (hP_deriv : ∀ i : Fin M,
      let A_i : Matrix d_tot d_tot ℂ := (((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, (X_reg k i).mat
      Complex.I • (H.mat * (P i).mat - (P i).mat * H.mat) =
        (r : ℂ) • ((2 : ℂ) • A_i - (Pi_cur i + Pi_prev i) * A_i))
    (hy_herm : ∀ i : Fin M, (y i).IsHermitian)
    (he_herm : ∀ i : Fin M, (e i).IsHermitian)
    (hvec_rel : ∀ i : Fin M,
      ((C i).mat - y i - e i) *ᵥ ψ.vec = Complex.I • ((P i).mat *ᵥ ψ.vec))
    (hreg_comm : ∀ (i : Fin M) {k l : Fin B} (u t : ℝ), k ≠ l →
      heis H u (X_reg k i).mat * heis H t (X_reg l i).mat =
        heis H t (X_reg l i).mat * heis H u (X_reg k i).mat)
    (hA_norm : ∀ (i : Fin M) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      ‖WithLp.toLp 2 (heis H s ((((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, (X_reg k i).mat) *ᵥ ψ.vec)‖ ≤ 1)
    (he_norm : ∀ i : Fin M, ‖WithLp.toLp 2 (e i *ᵥ ψ.vec)‖ ≤ δ)
    (hPi_norm : ∀ (i : Fin M) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      ‖WithLp.toLp 2 (heis H s ((Pi_cur i + Pi_prev i) *
        ((((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, (X_reg k i).mat)) *ᵥ ψ.vec)‖ ≤ 2 * δ) :
    let A : Fin M → HermitianMat d_tot ℂ := fun i => ((B : ℝ)⁻¹) • ∑ k : Fin B, X_reg k i
    let D : Fin M → HermitianMat d_tot ℂ := fun i => ((B : ℝ)⁻¹) • ∑ k : Fin B, (X_reg k i ^ 2)
    let x : ℝ → Fin M → Matrix d_tot d_tot ℂ := fun s i => heis H s (A i).mat
    let θ : ℝ := 1 - 2 * r / ((B : ℝ) - 1)
    θ * (∫ u in (0 : ℝ)..1, registerLoss H A D (MState.pure ψ) (u ^ 2) (runningAvg x (u ^ 2))) +
      (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..1,
        opNormSq (MState.pure ψ) (fun i => runningAvg x (u ^ 2) i - y i)) ≤
      registerLoss H A D (MState.pure ψ) 0 y + 4 * (1 + r) * (M : ℝ) * δ := by
  intro A D x θ
  let ψe : EuclideanSpace ℂ d_tot := WithLp.toLp 2 ψ.vec
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hBne : (B : ℝ) ≠ 0 := hBpos.ne'
  have hB1_pos : (0 : ℝ) < (B : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith
  have hA_mat : ∀ i : Fin M, (A i).mat = (((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, (X_reg k i).mat := by
    intro i; dsimp [A]; rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
  -- Apply `lem_update_operator` at `lam = 1/2` (so `u ^ (1 / lam) = u ^ 2`)
  have hH_upd : H.mat = ((β ^ 2 : ℝ) : ℂ) •
      ((∑ i : Fin M, ((C i).mat * (A i).mat + (A i).mat * (C i).mat)) - ∑ i : Fin M, (D i).mat) := by
    rw [hH_form, Finset.sum_sub_distrib]
  have hupd := lem_update_operator H A D C (κ := β ^ 2) (α := 0) (lam := 1 / 2)
    (pow_ne_zero 2 hβ) (by norm_num) (by simpa [zero_smul, add_zero] using hH_upd) hC_comm (MState.pure ψ) y
  have hpow2 : ∀ u : ℝ, u ^ (1 / (1 / 2 : ℝ)) = u ^ 2 := fun u => by
    rw [show (1 / (1 / 2 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_two]
  simp_rw [hpow2] at hupd
  -- Relate `registerJ H A D (MState.pure ψ) s` to the register disagreement `J(s)`
  have hJ_eq : ∀ s : ℝ,
      registerJ H A D (MState.pure ψ) s =
        (B : ℝ)⁻¹ * ∑ k : Fin B, ∑ i : Fin M,
          ‖WithLp.toLp 2 ((heis H s (X_reg k i).mat - heis H s (A i).mat) *ᵥ ψe.ofLp)‖ ^ 2 := by
    intro s
    unfold registerJ
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsum_x : (B : ℝ)⁻¹ * ∑ k : Fin B,
        ‖WithLp.toLp 2 ((heis H s (X_reg k i).mat - heis H s (A i).mat) *ᵥ ψe.ofLp)‖ ^ 2 =
        ((MState.pure ψ).m * (heis H s (D i).mat - heis H s (A i).mat * heis H s (A i).mat)).trace.re := by
      have hterm : ∀ k : Fin B,
          ‖WithLp.toLp 2 ((heis H s (X_reg k i).mat - heis H s (A i).mat) *ᵥ ψe.ofLp)‖ ^ 2 =
          (vecExpVal ψe ((heis H s (X_reg k i).mat - heis H s (A i).mat) *
            (heis H s (X_reg k i).mat - heis H s (A i).mat))).re := by
        intro k
        have hH : (heis H s (X_reg k i).mat - heis H s (A i).mat)ᴴ =
            heis H s (X_reg k i).mat - heis H s (A i).mat := by
          rw [Matrix.conjTranspose_sub]
          have h1 : (heis H s (X_reg k i).mat)ᴴ = heis H s (X_reg k i).mat := by
            unfold heis; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, (X_reg k i).H, Matrix.mul_assoc]
          have h2 : (heis H s (A i).mat)ᴴ = heis H s (A i).mat := by
            unfold heis; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, (A i).H, Matrix.mul_assoc]
          rw [h1, h2]
        have hv := congrArg Complex.re (vecExpVal_conjTranspose_mul_self ψe
          (heis H s (X_reg k i).mat - heis H s (A i).mat))
        rw [Complex.ofReal_re, hH] at hv
        exact hv.symm
      simp_rw [hterm]
      rw [← Complex.re_sum, ← Complex.re_ofReal_mul]
      rw [trace_pure_mul]
      congr 1
      have hsum_mat : (((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B,
            (heis H s (X_reg k i).mat - heis H s (A i).mat) *
            (heis H s (X_reg k i).mat - heis H s (A i).mat) =
          heis H s (D i).mat - heis H s (A i).mat * heis H s (A i).mat := by
        have hheis_D : heis H s (D i).mat =
            (((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, heis H s (X_reg k i).mat * heis H s (X_reg k i).mat := by
          have hD_mat : (D i).mat = (((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, (X_reg k i).mat * (X_reg k i).mat := by
            dsimp [D]; rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
            ext a b; simp [Complex.real_smul, HermitianMat.mat_pow, sq]
          rw [hD_mat]
          unfold heis
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          have hu : unitaryEvol H s * (unitaryEvol H s)ᴴ = 1 :=
            (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H s)
          calc (unitaryEvol H s)ᴴ * ((X_reg k i).mat * (X_reg k i).mat) * unitaryEvol H s
              = (unitaryEvol H s)ᴴ * (X_reg k i).mat * (unitaryEvol H s * (unitaryEvol H s)ᴴ) *
                (X_reg k i).mat * unitaryEvol H s := by rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
        have hheis_A : heis H s (A i).mat = (((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, heis H s (X_reg k i).mat := by
          rw [hA_mat i]; unfold heis; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul]
        have hsum_eq : ∑ k : Fin B, heis H s (X_reg k i).mat = (B : ℂ) • heis H s (A i).mat := by
          rw [hheis_A]
          have h1 : (B : ℂ) * (((B : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hBne
          ext a b
          simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, h1, one_mul]
        rw [hheis_D]
        have hexp : ∀ k : Fin B,
            (heis H s (X_reg k i).mat - heis H s (A i).mat) *
            (heis H s (X_reg k i).mat - heis H s (A i).mat) =
            heis H s (X_reg k i).mat * heis H s (X_reg k i).mat -
            heis H s (X_reg k i).mat * heis H s (A i).mat -
            heis H s (A i).mat * heis H s (X_reg k i).mat +
            heis H s (A i).mat * heis H s (A i).mat := fun k => by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Matrix.mul_sum, hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℂ]
        have h1 : (((B : ℝ)⁻¹ : ℝ) : ℂ) * (B : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hBne
        ext a b
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_mul,
          Matrix.mul_smul, smul_eq_mul]
        calc (((B : ℝ)⁻¹ : ℝ) : ℂ) *
              ((∑ x : Fin B, heis H s (X_reg x i).mat * heis H s (X_reg x i).mat) a b -
                (B : ℂ) * (heis H s (A i).mat * heis H s (A i).mat) a b -
                (B : ℂ) * (heis H s (A i).mat * heis H s (A i).mat) a b +
                (B : ℂ) * (heis H s (A i).mat * heis H s (A i).mat) a b)
            = (((B : ℝ)⁻¹ : ℝ) : ℂ) * (∑ x : Fin B, heis H s (X_reg x i).mat * heis H s (X_reg x i).mat) a b -
              ((((B : ℝ)⁻¹ : ℝ) : ℂ) * (B : ℂ)) * (heis H s (A i).mat * heis H s (A i).mat) a b := by ring
          _ = (((B : ℝ)⁻¹ : ℝ) : ℂ) * (∑ x : Fin B, heis H s (X_reg x i).mat * heis H s (X_reg x i).mat) a b -
              (heis H s (A i).mat * heis H s (A i).mat) a b := by rw [h1, one_mul]
      rw [← hsum_mat, vecExpVal_smul]
      congr 1
      simp only [vecExpVal, Matrix.sum_mulVec, dotProduct_sum]
      rfl
    exact hsum_x.symm
  have hJ_nn : ∀ s : ℝ, 0 ≤ registerJ H A D (MState.pure ψ) s := fun s => by
    rw [hJ_eq s]
    exact mul_nonneg (inv_nonneg.mpr hBpos.le)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let a_fn : ℝ → ℝ := fun s => Real.sqrt (registerJ H A D (MState.pure ψ) s)
  have ha_cont : Continuous a_fn := by
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ?_)
    refine Complex.continuous_re.comp ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
    refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
      continuous_const.mul ((continuous_apply p |>.comp (continuous_apply q |>.comp
        (continuous_heis H (D i).mat))).sub (continuous_finsetSum _ fun w _ =>
          (continuous_apply w |>.comp (continuous_apply q |>.comp (continuous_heis H (A i).mat))).mul
          (continuous_apply p |>.comp (continuous_apply w |>.comp (continuous_heis H (A i).mat)))))
  -- Pointwise bound on `2 * opInner (MState.pure ψ) (C - y) (A(t) - A(0))` for `t ∈ [0, 1]`
  have hwork_pt : ∀ t ∈ Icc (0 : ℝ) 1,
      2 * opInner (MState.pure ψ) (fun i => (C i).mat - y i) (fun i => heis H t (A i).mat - (A i).mat) ≤
        (4 * r / ((B : ℝ) - 1)) * (a_fn t * ∫ s in (0 : ℝ)..t, a_fn s) + 4 * (1 + r) * (M : ℝ) * δ := by
    intro t ht
    -- Split `C - y = (C - y - e) + e` and apply `cov_identity_conserve` to `ν_i = C_i - y_i - e_i`
    have hsplit_op : ∀ i : Fin M,
        ((MState.pure ψ).m * ((C i).mat - y i)ᴴ * (heis H t (A i).mat - (A i).mat)).trace.re =
        (vecExpVal ψe (((C i).mat - y i - e i) * heis H t (A i).mat)).re -
        (vecExpVal ψe (((C i).mat - y i - e i) * (A i).mat)).re +
        (vecExpVal ψe (e i * (heis H t (A i).mat - (A i).mat))).re := by
      intro i
      rw [Matrix.mul_assoc, trace_pure_mul, Matrix.conjTranspose_sub, (C i).H, hy_herm i]
      have hdecomp : ((C i).mat - y i) * (heis H t (A i).mat - (A i).mat) =
          ((C i).mat - y i - e i) * heis H t (A i).mat -
          ((C i).mat - y i - e i) * (A i).mat +
          e i * (heis H t (A i).mat - (A i).mat) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [hdecomp, vecExpVal_add, Complex.add_re]
      have hsub : vecExpVal ψe (((C i).mat - y i - e i) * heis H t (A i).mat -
          ((C i).mat - y i - e i) * (A i).mat) =
          vecExpVal ψe (((C i).mat - y i - e i) * heis H t (A i).mat) -
          vecExpVal ψe (((C i).mat - y i - e i) * (A i).mat) := by
        simp [vecExpVal, Matrix.sub_mulVec, dotProduct_sub]
      rw [hsub, Complex.sub_re]
    have hcov_i : ∀ i : Fin M, ∀ s_end : ℝ,
        (vecExpVal ψe (((C i).mat - y i - e i) * heis H s_end (A i).mat)).re =
        -∫ s in (0 : ℝ)..s_end,
          (2 * r * (vecExpVal ψe (heis H s (A i).mat * heis H s_end (A i).mat)).im -
            r * (vecExpVal ψe (heis H s ((Pi_cur i + Pi_prev i) * (A i).mat) *
              heis H s_end (A i).mat)).im) := by
      intro i s_end
      have hνH : ((C i).mat - y i - e i).IsHermitian := by
        show ((C i).mat - y i - e i)ᴴ = (C i).mat - y i - e i
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, (C i).H, hy_herm i, he_herm i]
      have hcommPA : (P i).mat * (A i).mat = (A i).mat * (P i).mat := by
        rw [hA_mat i]; exact hP_comm_A i
      have hc := cov_identity_conserve H ψe hνH (P i).H (A i).H (hvec_rel i) hcommPA s_end
      rw [hc.1, hc.2]
      congr 1
      refine intervalIntegral.integral_congr fun s _ => ?_
      have hpull : Complex.I • (H.mat * heis H s (P i).mat - heis H s (P i).mat * H.mat) =
          ((2 * r : ℝ) : ℂ) • heis H s (A i).mat -
          (r : ℂ) • heis H s ((Pi_cur i + Pi_prev i) * (A i).mat) := by
        rw [heis_comm_H, show Complex.I • (H.mat * (P i).mat - (P i).mat * H.mat) =
            (r : ℂ) • ((2 : ℂ) • (A i).mat - (Pi_cur i + Pi_prev i) * (A i).mat) from by
          rw [hA_mat i]; exact hP_deriv i]
        unfold heis
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, smul_sub, smul_smul]
        congr 1
        congr 1
        push_cast; ring
      rw [hpull, Matrix.sub_mul]
      have hsub : ∀ X Y : Matrix d_tot d_tot ℂ, vecExpVal ψe (X - Y) = vecExpVal ψe X - vecExpVal ψe Y :=
        fun X Y => by simp [vecExpVal, Matrix.sub_mulVec, dotProduct_sub]
      rw [hsub, Matrix.smul_mul, Matrix.smul_mul, vecExpVal_smul, vecExpVal_smul,
        Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    have hcov0 : ∀ i : Fin M, (vecExpVal ψe (((C i).mat - y i - e i) * (A i).mat)).re = 0 := by
      intro i
      have h0 := hcov_i i 0
      simp only [heis_zero, intervalIntegral.integral_same, neg_zero] at h0
      exact h0
    have he_err : ∀ i : Fin M,
        (vecExpVal ψe (e i * (heis H t (A i).mat - (A i).mat))).re ≤ 2 * δ := by
      intro i
      have hinner : vecExpVal ψe (e i * (heis H t (A i).mat - (A i).mat)) =
          inner ℂ (WithLp.toLp 2 (e i *ᵥ ψe.ofLp))
            (WithLp.toLp 2 ((heis H t (A i).mat - (A i).mat) *ᵥ ψe.ofLp)) := by
        rw [vecExpVal_mul, he_herm i, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [hinner]
      have h1 : (inner ℂ (WithLp.toLp 2 (e i *ᵥ ψe.ofLp))
          (WithLp.toLp 2 ((heis H t (A i).mat - (A i).mat) *ᵥ ψe.ofLp))).re ≤
          ‖WithLp.toLp 2 (e i *ᵥ ψe.ofLp)‖ *
          ‖WithLp.toLp 2 ((heis H t (A i).mat - (A i).mat) *ᵥ ψe.ofLp)‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have h2 : ‖WithLp.toLp 2 ((heis H t (A i).mat - (A i).mat) *ᵥ ψe.ofLp)‖ ≤ 2 := by
        have hsub : WithLp.toLp 2 ((heis H t (A i).mat - (A i).mat) *ᵥ ψe.ofLp) =
            WithLp.toLp 2 (heis H t (A i).mat *ᵥ ψe.ofLp) -
            WithLp.toLp 2 (heis H 0 (A i).mat *ᵥ ψe.ofLp) := by
          ext p; simp [heis_zero, Matrix.sub_mulVec]
        rw [hsub]
        have htA : ‖WithLp.toLp 2 (heis H t (A i).mat *ᵥ ψe.ofLp)‖ ≤ 1 := by
          rw [hA_mat i]; exact hA_norm i t ht
        have h0A : ‖WithLp.toLp 2 (heis H 0 (A i).mat *ᵥ ψe.ofLp)‖ ≤ 1 := by
          rw [hA_mat i]; exact hA_norm i 0 ⟨le_rfl, zero_le_one⟩
        exact (norm_sub_le _ _).trans (by linarith)
      have h3 := he_norm i
      calc _ ≤ ‖WithLp.toLp 2 (e i *ᵥ ψe.ofLp)‖ * 2 :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ ≤ δ * 2 := mul_le_mul_of_nonneg_right h3 (by norm_num)
        _ = 2 * δ := mul_comm _ _
    -- Continuity of integrands on `[0, t]`
    have hcont_AA : ∀ i : Fin M, Continuous (fun s : ℝ =>
        (vecExpVal ψe (heis H s (A i).mat * heis H t (A i).mat)).im) := fun i => by
      refine Complex.continuous_im.comp ?_
      simp only [vecExpVal, dotProduct, Matrix.mulVec, Matrix.mul_apply]
      exact continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_finsetSum _ fun q _ =>
        (continuous_finsetSum _ fun w _ =>
          ((continuous_apply w).comp ((continuous_apply p).comp (continuous_heis H (A i).mat))).mul
            continuous_const).mul continuous_const)
    have hcont_PiA : ∀ i : Fin M, Continuous (fun s : ℝ =>
        (vecExpVal ψe (heis H s ((Pi_cur i + Pi_prev i) * (A i).mat) * heis H t (A i).mat)).im) := fun i => by
      refine Complex.continuous_im.comp ?_
      simp only [vecExpVal, dotProduct, Matrix.mulVec, Matrix.mul_apply]
      exact continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_finsetSum _ fun q _ =>
        (continuous_finsetSum _ fun w _ =>
          ((continuous_apply w).comp ((continuous_apply p).comp
            (continuous_heis H ((Pi_cur i + Pi_prev i) * (A i).mat)))).mul
            continuous_const).mul continuous_const)
    -- Bound the sum of integrals over `i`
    have hsum_op :
        opInner (MState.pure ψ) (fun i => (C i).mat - y i) (fun i => heis H t (A i).mat - (A i).mat) ≤
        (-2 * r * ∫ s in (0 : ℝ)..t, ∑ i : Fin M, (vecExpVal ψe (heis H s (A i).mat * heis H t (A i).mat)).im) +
        (r * ∫ s in (0 : ℝ)..t, ∑ i : Fin M,
          (vecExpVal ψe (heis H s ((Pi_cur i + Pi_prev i) * (A i).mat) * heis H t (A i).mat)).im) +
        2 * (M : ℝ) * δ := by
      unfold opInner
      simp_rw [hsplit_op, hcov0, sub_zero, hcov_i _ t, Finset.sum_add_distrib]
      have hsum_e : ∑ i : Fin M, (vecExpVal ψe (e i * (heis H t (A i).mat - (A i).mat))).re ≤ 2 * (M : ℝ) * δ := by
        calc _ ≤ ∑ _i : Fin M, (2 * δ) := Finset.sum_le_sum fun i _ => he_err i
          _ = 2 * (M : ℝ) * δ := by simp; ring
      have hsum_int :
          ∑ i : Fin M, -∫ s in (0 : ℝ)..t,
            (2 * r * (vecExpVal ψe (heis H s (A i).mat * heis H t (A i).mat)).im -
              r * (vecExpVal ψe (heis H s ((Pi_cur i + Pi_prev i) * (A i).mat) * heis H t (A i).mat)).im) =
          (-2 * r * ∫ s in (0 : ℝ)..t, ∑ i : Fin M, (vecExpVal ψe (heis H s (A i).mat * heis H t (A i).mat)).im) +
          (r * ∫ s in (0 : ℝ)..t, ∑ i : Fin M,
            (vecExpVal ψe (heis H s ((Pi_cur i + Pi_prev i) * (A i).mat) * heis H t (A i).mat)).im) := by
        have h1 : ∀ i : Fin M,
            -∫ s in (0 : ℝ)..t,
              (2 * r * (vecExpVal ψe (heis H s (A i).mat * heis H t (A i).mat)).im -
                r * (vecExpVal ψe (heis H s ((Pi_cur i + Pi_prev i) * (A i).mat) * heis H t (A i).mat)).im) =
            (-2 * r) * (∫ s in (0 : ℝ)..t, (vecExpVal ψe (heis H s (A i).mat * heis H t (A i).mat)).im) +
            r * (∫ s in (0 : ℝ)..t,
              (vecExpVal ψe (heis H s ((Pi_cur i + Pi_prev i) * (A i).mat) * heis H t (A i).mat)).im) := by
          intro i
          have hint1 : IntervalIntegrable
              (fun s => 2 * r * (vecExpVal ψe (heis H s (A i).mat * heis H t (A i).mat)).im) volume 0 t :=
            (continuous_const.mul (hcont_AA i)).intervalIntegrable 0 t
          have hint2 : IntervalIntegrable
              (fun s => r * (vecExpVal ψe (heis H s ((Pi_cur i + Pi_prev i) * (A i).mat) * heis H t (A i).mat)).im) volume 0 t :=
            (continuous_const.mul (hcont_PiA i)).intervalIntegrable 0 t
          rw [intervalIntegral.integral_sub hint1 hint2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [intervalIntegral.integral_finsetSum (fun i _ => (hcont_AA i).intervalIntegrable 0 t),
          intervalIntegral.integral_finsetSum (fun i _ => (hcont_PiA i).intervalIntegrable 0 t)]
      rw [hsum_int]
      linarith
    -- Apply `register_work_bound` pointwise in `s ∈ [0, t]`
    have hreg_pt : ∀ s ∈ Icc (0 : ℝ) t,
        -(∑ i : Fin M, (vecExpVal ψe (heis H s (A i).mat * heis H t (A i).mat)).im) ≤
          (1 / ((B : ℝ) - 1)) * (a_fn s * a_fn t) := by
      intro s _
      have hrb := (register_work_bound hB ψe
        (fun k i => heis H s (X_reg k i).mat) (fun k i => heis H t (X_reg k i).mat)
        (fun k i => by
          show (heis H s (X_reg k i).mat)ᴴ = heis H s (X_reg k i).mat
          unfold heis; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, (X_reg k i).H, Matrix.mul_assoc])
        (fun k i => by
          show (heis H t (X_reg k i).mat)ᴴ = heis H t (X_reg k i).mat
          unfold heis; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, (X_reg k i).H, Matrix.mul_assoc])
        (fun i k l hkl => hreg_comm i s t hkl)).2
      have hheis_A_s : ∀ i : Fin M,
          (((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, heis H s (X_reg k i).mat = heis H s (A i).mat := fun i => by
        rw [hA_mat i]; unfold heis; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul]
      have hheis_A_t : ∀ i : Fin M,
          (((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, heis H t (X_reg k i).mat = heis H t (A i).mat := fun i => by
        rw [hA_mat i]; unfold heis; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul]
      simp_rw [hheis_A_s, hheis_A_t, ← hJ_eq] at hrb
      have hsqrt_eq : Real.sqrt (registerJ H A D (MState.pure ψ) s * registerJ H A D (MState.pure ψ) t) =
          a_fn s * a_fn t := Real.sqrt_mul (hJ_nn s) _
      rw [hsqrt_eq] at hrb
      have hneg : -(∑ i : Fin M, (vecExpVal ψe (heis H s (A i).mat * heis H t (A i).mat)).im) ≤
          |∑ i : Fin M, (vecExpVal ψe (heis H s (A i).mat * heis H t (A i).mat)).im| := neg_le_abs _
      have hdiv := (le_div_iff₀' hB1_pos).mpr hrb
      rw [one_div_mul_eq_div]
      exact hneg.trans hdiv
    -- Bound the `Pi` remainder integral `≤ 2 * M * δ`
    have hPi_int : ∫ s in (0 : ℝ)..t, ∑ i : Fin M,
        (vecExpVal ψe (heis H s ((Pi_cur i + Pi_prev i) * (A i).mat) * heis H t (A i).mat)).im ≤
        2 * (M : ℝ) * δ := by
      have hpt_Pi : ∀ s ∈ Icc (0 : ℝ) t,
          ∑ i : Fin M, (vecExpVal ψe (heis H s ((Pi_cur i + Pi_prev i) * (A i).mat) * heis H t (A i).mat)).im ≤
            2 * (M : ℝ) * δ := by
        intro s hs
        have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        have hti : ∀ i : Fin M,
            (vecExpVal ψe (heis H s ((Pi_cur i + Pi_prev i) * (A i).mat) * heis H t (A i).mat)).im ≤ 2 * δ := by
          intro i
          have hXH : (heis H s ((Pi_cur i + Pi_prev i) * (A i).mat))ᴴ =
              heis H s ((Pi_cur i + Pi_prev i) * (A i).mat) := by
            have h0 : ((Pi_cur i + Pi_prev i) * (A i).mat).IsHermitian := by
              rw [hA_mat i]; exact hPi_herm i
            unfold heis
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, show ((Pi_cur i + Pi_prev i) * (A i).mat)ᴴ = _ from h0]
            simp only [Matrix.mul_assoc]
          have hinner : vecExpVal ψe (heis H s ((Pi_cur i + Pi_prev i) * (A i).mat) * heis H t (A i).mat) =
              inner ℂ (WithLp.toLp 2 (heis H s ((Pi_cur i + Pi_prev i) * (A i).mat) *ᵥ ψe.ofLp))
                (WithLp.toLp 2 (heis H t (A i).mat *ᵥ ψe.ofLp)) := by
            rw [vecExpVal_mul, hXH, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
          rw [hinner]
          have h1 : (inner ℂ (WithLp.toLp 2 (heis H s ((Pi_cur i + Pi_prev i) * (A i).mat) *ᵥ ψe.ofLp))
              (WithLp.toLp 2 (heis H t (A i).mat *ᵥ ψe.ofLp))).im ≤
              ‖WithLp.toLp 2 (heis H s ((Pi_cur i + Pi_prev i) * (A i).mat) *ᵥ ψe.ofLp)‖ *
              ‖WithLp.toLp 2 (heis H t (A i).mat *ᵥ ψe.ofLp)‖ :=
            (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _))
          have h2 : ‖WithLp.toLp 2 (heis H s ((Pi_cur i + Pi_prev i) * (A i).mat) *ᵥ ψe.ofLp)‖ ≤ 2 * δ := by
            rw [hA_mat i]; exact hPi_norm i s hs1
          have h3 : ‖WithLp.toLp 2 (heis H t (A i).mat *ᵥ ψe.ofLp)‖ ≤ 1 := by
            rw [hA_mat i]; exact hA_norm i t ht
          calc _ ≤ (2 * δ) * 1 := h1.trans (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
            _ = 2 * δ := mul_one _
        calc _ ≤ ∑ _i : Fin M, (2 * δ) := Finset.sum_le_sum fun i _ => hti i
          _ = 2 * (M : ℝ) * δ := by simp; ring
      have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.1
        ((continuous_finsetSum _ fun i _ => hcont_PiA i).intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t) hpt_Pi
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      calc _ ≤ t * (2 * (M : ℝ) * δ) := hmono
        _ ≤ 1 * (2 * (M : ℝ) * δ) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
        _ = 2 * (M : ℝ) * δ := one_mul _
    -- Combine the integral of `-∑_i Im ⟨A_i(s) A_i(t)⟩` via `hreg_pt`
    have hmain_int :
        -(∫ s in (0 : ℝ)..t, ∑ i : Fin M, (vecExpVal ψe (heis H s (A i).mat * heis H t (A i).mat)).im) ≤
        (1 / ((B : ℝ) - 1)) * (a_fn t * ∫ s in (0 : ℝ)..t, a_fn s) := by
      rw [← intervalIntegral.integral_neg]
      have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.1
        (((continuous_finsetSum _ fun i _ => hcont_AA i).neg).intervalIntegrable 0 t)
        ((continuous_const.mul (ha_cont.mul continuous_const)).intervalIntegrable 0 t) hreg_pt
      simp only [Pi.neg_apply, Pi.mul_apply] at hmono
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const] at hmono
      linarith
    have h2r_nn : 0 ≤ 2 * r := by positivity
    have h1 := mul_le_mul_of_nonneg_left hmain_int h2r_nn
    have h2 := mul_le_mul_of_nonneg_left hPi_int hr
    have hsign : 2 * r * -(∫ s in (0 : ℝ)..t, ∑ i : Fin M, (vecExpVal ψe (heis H s (A i).mat * heis H t (A i).mat)).im) =
        (-2 * r) * ∫ s in (0 : ℝ)..t, ∑ i : Fin M, (vecExpVal ψe (heis H s (A i).mat * heis H t (A i).mat)).im := by ring
    rw [hsign] at h1
    have hcoeff : 2 * r * (1 / ((B : ℝ) - 1) * (a_fn t * ∫ s in (0 : ℝ)..t, a_fn s)) =
        (2 * r / ((B : ℝ) - 1)) * (a_fn t * ∫ s in (0 : ℝ)..t, a_fn s) := by ring
    rw [hcoeff] at h1
    have h4a : 2 * ((2 * r / ((B : ℝ) - 1)) * (a_fn t * ∫ s in (0 : ℝ)..t, a_fn s)) =
        (4 * r / ((B : ℝ) - 1)) * (a_fn t * ∫ s in (0 : ℝ)..t, a_fn s) := by ring
    have h4b : 2 * (r * (2 * (M : ℝ) * δ) + 2 * (M : ℝ) * δ) = 4 * (1 + r) * (M : ℝ) * δ := by ring
    linarith [hsum_op, h1, h2, h4a, h4b]
  -- Integrate `hwork_pt` over `t = u^2` (`u ∈ [0, 1]`) and apply `nonincreasing_stop_work_sq`!
  have hwork_cont : Continuous (fun u : ℝ =>
      opInner (MState.pure ψ) (fun i => (C i).mat - y i) (fun i => heis H (u ^ 2) (A i).mat - (A i).mat)) := by
    unfold opInner
    refine continuous_finsetSum _ fun i _ => Complex.continuous_re.comp ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
    exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
      continuous_const.mul (((continuous_apply p).comp ((continuous_apply q).comp
        ((continuous_heis H (A i).mat).comp (continuous_pow 2)))).sub continuous_const)
  have hA_int_cont : Continuous (fun u : ℝ => ∫ s in (0 : ℝ)..(u ^ 2), a_fn s) :=
    (intervalIntegral.continuous_primitive (fun a' b' => ha_cont.intervalIntegrable a' b') 0).comp
      (continuous_pow 2)
  have hwork_int :
      2 * (∫ u in (0 : ℝ)..1,
        opInner (MState.pure ψ) (fun i => (C i).mat - y i) (fun i => heis H (u ^ 2) (A i).mat - (A i).mat)) ≤
      (2 * r / ((B : ℝ) - 1)) * (∫ u in (0 : ℝ)..1, registerJ H A D (MState.pure ψ) (u ^ 2)) +
        4 * (1 + r) * (M : ℝ) * δ := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((continuous_const.mul hwork_cont).intervalIntegrable 0 1)
      (((continuous_const.mul ((ha_cont.comp (continuous_pow 2)).mul hA_int_cont)).add
        continuous_const).intervalIntegrable 0 1)
      (fun u hu => hwork_pt (u ^ 2) ⟨sq_nonneg u, by nlinarith [hu.1, hu.2]⟩)
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply] at hmono
    have hint_lhs : IntervalIntegrable
        (fun u : ℝ => 4 * r / ((B : ℝ) - 1) * (a_fn (u ^ 2) * ∫ s in (0 : ℝ)..(u ^ 2), a_fn s)) volume 0 1 :=
      (continuous_const.mul ((ha_cont.comp (continuous_pow 2)).mul hA_int_cont)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hint_lhs (continuous_const.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      one_mul] at hmono
    have hstop := nonincreasing_stop_work_sq ha_cont.continuousOn (fun _ _ => Real.sqrt_nonneg _)
    have ha_sq : ∫ u in (0 : ℝ)..1, a_fn (u ^ 2) ^ 2 =
        ∫ u in (0 : ℝ)..1, registerJ H A D (MState.pure ψ) (u ^ 2) :=
      intervalIntegral.integral_congr fun u _ => Real.sq_sqrt (hJ_nn (u ^ 2))
    rw [ha_sq] at hstop
    have hcoeff_nn : 0 ≤ 2 * r / ((B : ℝ) - 1) := div_nonneg (by positivity) hB1_pos.le
    have hscaled : (4 * r / ((B : ℝ) - 1)) *
        ∫ u in (0 : ℝ)..1, a_fn (u ^ 2) * ∫ s in (0 : ℝ)..(u ^ 2), a_fn s ≤
        (2 * r / ((B : ℝ) - 1)) * ∫ u in (0 : ℝ)..1, registerJ H A D (MState.pure ψ) (u ^ 2) := by
      have : 4 * r / ((B : ℝ) - 1) = (2 * r / ((B : ℝ) - 1)) * 2 := by ring
      rw [this, mul_assoc]
      exact mul_le_mul_of_nonneg_left hstop hcoeff_nn
    exact hmono.trans (add_le_add hscaled le_rfl)
  -- Use `J(u^2) ≤ L(u^2, runningAvg x (u^2))` and `opNormSq ≥ 0`
  have hJ_le_L : ∫ u in (0 : ℝ)..1, registerJ H A D (MState.pure ψ) (u ^ 2) ≤
      ∫ u in (0 : ℝ)..1, registerLoss H A D (MState.pure ψ) (u ^ 2) (runningAvg x (u ^ 2)) := by
    have hJ_cont : Continuous (fun u : ℝ => registerJ H A D (MState.pure ψ) (u ^ 2)) := by
      have h : (fun u : ℝ => registerJ H A D (MState.pure ψ) (u ^ 2)) = fun u => a_fn (u ^ 2) ^ 2 :=
        funext fun u => (Real.sq_sqrt (hJ_nn (u ^ 2))).symm
      rw [h]; exact (ha_cont.comp (continuous_pow 2)).pow 2
    have hN_cont : Continuous (fun u : ℝ =>
        opNormSq (MState.pure ψ) (fun i => heis H (u ^ 2) (A i).mat - runningAvg x (u ^ 2) i)) := by
      have hdiff_cont : ∀ i p q, Continuous (fun u : ℝ => (heis H (u ^ 2) (A i).mat - runningAvg x (u ^ 2) i) p q) := by
        intro i p q
        have h1 : Continuous (fun u : ℝ => heis H (u ^ 2) (A i).mat p q) :=
          (continuous_apply q).comp ((continuous_apply p).comp ((continuous_heis H (A i).mat).comp (continuous_pow 2)))
        have h2 : Continuous (fun u : ℝ => runningAvg x (u ^ 2) i p q) :=
          (continuous_avgScalar ((continuous_apply q).comp ((continuous_apply p).comp
            (continuous_heis H (A i).mat)))).comp (continuous_pow 2)
        exact h1.sub h2
      unfold opNormSq opInner
      refine continuous_finsetSum _ fun i _ => Complex.continuous_re.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
        (continuous_finsetSum _ fun w _ =>
          continuous_const.mul (continuous_star.comp (hdiff_cont i q w))).mul (hdiff_cont i q p)
    have hL_cont : Continuous (fun u : ℝ =>
        registerLoss H A D (MState.pure ψ) (u ^ 2) (runningAvg x (u ^ 2))) := hJ_cont.add hN_cont
    refine intervalIntegral.integral_mono_on zero_le_one
      (hJ_cont.intervalIntegrable 0 1) (hL_cont.intervalIntegrable 0 1) fun u _ => ?_
    unfold registerLoss
    linarith [opNormSq_nonneg (MState.pure ψ) (fun i => heis H (u ^ 2) (A i).mat - runningAvg x (u ^ 2) i)]
  have h1_nn : 0 ≤ (1 / 2 : ℝ) * opNormSq (MState.pure ψ) (fun i => runningAvg x 1 i - y i) :=
    mul_nonneg (by norm_num) (opNormSq_nonneg _ _)
  have hcoeff_nn : 0 ≤ 2 * r / ((B : ℝ) - 1) := div_nonneg (by positivity) hB1_pos.le
  have hJL_scaled := mul_le_mul_of_nonneg_left hJ_le_L hcoeff_nn
  have h1_le : (∫ u in (0 : ℝ)..1, registerLoss H A D (MState.pure ψ) (u ^ 2) (runningAvg x (u ^ 2))) +
        (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, opNormSq (MState.pure ψ) (fun i => runningAvg x (u ^ 2) i - y i) ≤
      registerLoss H A D (MState.pure ψ) 0 y +
        2 * ∫ u in (0 : ℝ)..1,
          opInner (MState.pure ψ) (fun i => (C i).mat - y i) (fun i => heis H (u ^ 2) (A i).mat - (A i).mat) := by
    have hupd' : ((∫ u in (0 : ℝ)..1, registerLoss H A D (MState.pure ψ) (u ^ 2) (runningAvg x (u ^ 2))) +
          (1 / 2 : ℝ) * opNormSq (MState.pure ψ) (fun i => runningAvg x 1 i - y i)) +
        (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, opNormSq (MState.pure ψ) (fun i => runningAvg x (u ^ 2) i - y i) =
      registerLoss H A D (MState.pure ψ) 0 y +
        2 * ∫ u in (0 : ℝ)..1,
          opInner (MState.pure ψ) (fun i => (C i).mat - y i) (fun i => heis H (u ^ 2) (A i).mat - (A i).mat) := by
      have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [hhalf] at hupd
      exact hupd
    linarith [hupd', h1_nn]
  have h2_le : 2 * (∫ u in (0 : ℝ)..1,
        opInner (MState.pure ψ) (fun i => (C i).mat - y i) (fun i => heis H (u ^ 2) (A i).mat - (A i).mat)) ≤
      (2 * r / ((B : ℝ) - 1)) * (∫ u in (0 : ℝ)..1, registerLoss H A D (MState.pure ψ) (u ^ 2) (runningAvg x (u ^ 2))) +
        4 * (1 + r) * (M : ℝ) * δ :=
    hwork_int.trans (add_le_add hJL_scaled le_rfl)
  have h3_le : (∫ u in (0 : ℝ)..1, registerLoss H A D (MState.pure ψ) (u ^ 2) (runningAvg x (u ^ 2))) +
        (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..1, opNormSq (MState.pure ψ) (fun i => runningAvg x (u ^ 2) i - y i)) ≤
      registerLoss H A D (MState.pure ψ) 0 y +
        ((2 * r / ((B : ℝ) - 1)) * (∫ u in (0 : ℝ)..1, registerLoss H A D (MState.pure ψ) (u ^ 2) (runningAvg x (u ^ 2))) +
          4 * (1 + r) * (M : ℝ) * δ) :=
    h1_le.trans (add_le_add le_rfl h2_le)
  have hθ_expand : θ * ∫ u in (0 : ℝ)..1, registerLoss H A D (MState.pure ψ) (u ^ 2) (runningAvg x (u ^ 2)) =
      (∫ u in (0 : ℝ)..1, registerLoss H A D (MState.pure ψ) (u ^ 2) (runningAvg x (u ^ 2))) -
      (2 * r / ((B : ℝ) - 1)) *
        ∫ u in (0 : ℝ)..1, registerLoss H A D (MState.pure ψ) (u ^ 2) (runningAvg x (u ^ 2)) := by
    dsimp [θ]; ring
  rw [hθ_expand]
  linarith [h3_le]

open scoped Matrix.Norms.L2Operator in
/-- **Cold-start first-pulse inequality (`app_keep.tex:124–131`, `j = 1`):**
    Under a finite symmetric distribution `(p, G)` (`G =_d -G`, e.g., count-parity symmetry
    of `G = ∑_i Z_i ⊗ A_i`) with `β_1^2 = δ`, `F = -∑_i D_i`, and loss observable
    `Q(s) = ∑_i (D_i - 2 s_i A_i + s_i^2 I)`, `lem_start_pulse` + `lem_update_operator`
    (`λ = 1/2`) give the same step inequality at `j = 1` with error `2 (‖E G^2‖ + ‖F‖) ‖Q(s)‖ δ`. -/
theorem keep_step_ineq_start {ι M : ℕ} {d_tot : Type} [Fintype d_tot] [DecidableEq d_tot]
    (p : Fin ι → ℝ) (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1)
    (A D : Fin M → HermitianMat d_tot ℂ)
    (C_br : Fin ι → Fin M → HermitianMat d_tot ℂ)
    {β₁ θ : ℝ} (hβ₁ : β₁ ≠ 0) (_hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hsym : ∃ σ : Equiv.Perm (Fin ι), (∀ a, p (σ a) = p a) ∧
      ∀ a, (∑ i : Fin M, ((C_br (σ a) i).mat * (A i).mat + (A i).mat * (C_br (σ a) i).mat)) =
        -(∑ i : Fin M, ((C_br a i).mat * (A i).mat + (A i).mat * (C_br a i).mat)))
    (hC_comm : ∀ (a : Fin ι) (i : Fin M),
      let H_a : Matrix d_tot d_tot ℂ :=
        ((β₁ ^ 2 : ℝ) : ℂ) • ∑ j : Fin M, ((C_br a j).mat * (A j).mat + (A j).mat * (C_br a j).mat - (D j).mat)
      (C_br a i).mat * H_a = H_a * (C_br a i).mat)
    (hD_ge_A2 : ∀ i : Fin M, A i ^ 2 ≤ D i)
    (ρ : MState d_tot) (s : Fin M → ℝ) :
    let F : HermitianMat d_tot ℂ := -∑ i : Fin M, D i
    let G : Fin ι → HermitianMat d_tot ℂ := fun a =>
      ⟨((β₁ : ℝ) : ℂ) • ∑ i : Fin M, ((C_br a i).mat * (A i).mat + (A i).mat * (C_br a i).mat), by
        show (((β₁ : ℝ) : ℂ) • ∑ i : Fin M, ((C_br a i).mat * (A i).mat + (A i).mat * (C_br a i).mat))ᴴ = _
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Complex.star_def, Complex.conj_ofReal]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          (C_br a i).H, (A i).H, add_comm]⟩
    let H_br : Fin ι → HermitianMat d_tot ℂ := fun a => β₁ • G a + (β₁ ^ 2) • F
    let Q_s : HermitianMat d_tot ℂ :=
      ∑ i : Fin M, (D i - (2 * s i) • A i + (s i ^ 2) • (1 : HermitianMat d_tot ℂ))
    let y₁ : Fin M → Matrix d_tot d_tot ℂ := fun i => (s i : ℂ) • (1 : Matrix d_tot d_tot ℂ)
    θ * (∑ a : Fin ι, p a *
        ∫ u in (0 : ℝ)..1,
          registerLoss (H_br a) A D ρ (u ^ 2) (runningAvg (fun t i => heis (H_br a) t (A i).mat) (u ^ 2))) +
      (1 / 2 : ℝ) * (∑ a : Fin ι, p a *
        ∫ u in (0 : ℝ)..1,
          opNormSq ρ (fun i => runningAvg (fun t i => heis (H_br a) t (A i).mat) (u ^ 2) i - y₁ i)) ≤
      ρ.exp_val Q_s +
        2 * β₁ ^ 2 * (‖∑ a : Fin ι, (p a : ℂ) • (G a ^ 2).mat‖ + ‖F.mat‖) * ‖Q_s.mat‖ := by
  intro F G H_br Q_s y₁
  -- Express `registerLoss (H_br a) A D ρ t y₁` as `Re Tr(ρ * heis (H_br a) t Q_s)`
  have hloss_Qs : ∀ (a : Fin ι) (t : ℝ),
      registerLoss (H_br a) A D ρ t y₁ = (ρ.m * heis (H_br a) t Q_s.mat).trace.re := by
    intro a t
    unfold registerLoss registerJ opNormSq opInner
    rw [← Finset.sum_add_distrib]
    have hheis_Q : heis (H_br a) t Q_s.mat =
        ∑ i : Fin M, (heis (H_br a) t (D i).mat - ((2 * s i : ℝ) : ℂ) • heis (H_br a) t (A i).mat +
          ((s i ^ 2 : ℝ) : ℂ) • (1 : Matrix d_tot d_tot ℂ)) := by
      dsimp [Q_s]
      rw [HermitianMat.mat_finset_sum]
      unfold heis
      rw [Matrix.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hu : (unitaryEvol (H_br a) t)ᴴ * unitaryEvol (H_br a) t = 1 :=
        (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary (H_br a) t)
      rw [HermitianMat.mat_add, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_smul,
        HermitianMat.mat_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hu]
    rw [hheis_Q, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hAH : (heis (H_br a) t (A i).mat)ᴴ = heis (H_br a) t (A i).mat := by
      unfold heis; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, (A i).H, Matrix.mul_assoc]
    have hy1H : (y₁ i)ᴴ = y₁ i := by
      dsimp [y₁]; simp
    rw [Matrix.conjTranspose_sub, hAH, hy1H, Matrix.mul_assoc]
    have halg : (heis (H_br a) t (D i).mat - heis (H_br a) t (A i).mat * heis (H_br a) t (A i).mat) +
        (heis (H_br a) t (A i).mat - y₁ i) * (heis (H_br a) t (A i).mat - y₁ i) =
        heis (H_br a) t (D i).mat - ((2 * s i : ℝ) : ℂ) • heis (H_br a) t (A i).mat +
          ((s i ^ 2 : ℝ) : ℂ) • (1 : Matrix d_tot d_tot ℂ) := by
      dsimp [y₁]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, halg]
  -- Apply `lem_update_operator` (`lam = 1/2`) and `control_work_identity` on each branch `a`
  have hbranch : ∀ a : Fin ι,
      θ * (∫ u in (0 : ℝ)..1,
          registerLoss (H_br a) A D ρ (u ^ 2) (runningAvg (fun t i => heis (H_br a) t (A i).mat) (u ^ 2))) +
        (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..1,
          opNormSq ρ (fun i => runningAvg (fun t i => heis (H_br a) t (A i).mat) (u ^ 2) i - y₁ i)) ≤
      ∫ u in (0 : ℝ)..1, (ρ.m * heis (H_br a) (u ^ 2) Q_s.mat).trace.re := by
    intro a
    have hH_form : (H_br a).mat =
        ((β₁ ^ 2 : ℝ) : ℂ) • ∑ i : Fin M, ((C_br a i).mat * (A i).mat + (A i).mat * (C_br a i).mat - (D i).mat) +
        ((0 : ℝ) : ℂ) • (1 : Matrix d_tot d_tot ℂ) := by
      have hGa : (G a).mat = ((β₁ : ℝ) : ℂ) • ∑ i : Fin M, ((C_br a i).mat * (A i).mat + (A i).mat * (C_br a i).mat) := rfl
      have hF : F.mat = -∑ i : Fin M, (D i).mat := by
        dsimp [F]; rw [HermitianMat.mat_neg, HermitianMat.mat_finset_sum]
      change (β₁ • G a + (β₁ ^ 2) • F).mat = _
      rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul, hGa, hF]
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.sum_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_zero, zero_mul, add_zero,
        Finset.sum_sub_distrib, sq]
      push_cast; ring
    have hCa_comm : ∀ i : Fin M, (C_br a i).mat * (H_br a).mat = (H_br a).mat * (C_br a i).mat := by
      intro i
      rw [hH_form]
      simpa using hC_comm a i
    have hupd := lem_update_operator (H_br a) A D (C_br a) (κ := β₁ ^ 2) (α := 0) (lam := 1 / 2)
      (pow_ne_zero 2 hβ₁) (by norm_num) hH_form hCa_comm ρ y₁
    have hpow2 : ∀ u : ℝ, u ^ (1 / (1 / 2 : ℝ)) = u ^ 2 := fun u => by
      rw [show (1 / (1 / 2 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_two]
    simp_rw [hpow2] at hupd
    have hcw : ∀ u : ℝ,
        2 * opInner ρ (fun i => (C_br a i).mat - y₁ i) (fun i => heis (H_br a) (u ^ 2) (A i).mat - (A i).mat) =
        registerLoss (H_br a) A D ρ (u ^ 2) y₁ - registerLoss (H_br a) A D ρ 0 y₁ := fun u =>
      (control_work_identity (H_br a) A D (C_br a) (pow_ne_zero 2 hβ₁) hH_form hCa_comm ρ y₁ (u ^ 2)).symm
    have hcont_Q : Continuous (fun u : ℝ => (ρ.m * heis (H_br a) (u ^ 2) Q_s.mat).trace.re) := by
      refine Complex.continuous_re.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
        continuous_const.mul ((continuous_apply p).comp ((continuous_apply q).comp
          ((continuous_heis (H_br a) Q_s.mat).comp (continuous_pow 2))))
    have hrhs_eq :
        registerLoss (H_br a) A D ρ 0 y₁ +
          2 * ∫ u in (0 : ℝ)..1,
            opInner ρ (fun i => (C_br a i).mat - y₁ i) (fun i => heis (H_br a) (u ^ 2) (A i).mat - (A i).mat) =
        ∫ u in (0 : ℝ)..1, (ρ.m * heis (H_br a) (u ^ 2) Q_s.mat).trace.re := by
      rw [← intervalIntegral.integral_const_mul]
      simp_rw [hcw, hloss_Qs]
      rw [intervalIntegral.integral_sub (hcont_Q.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      ring
    -- Also `registerLoss (H_br a) A D ρ (u^2) _ ≥ 0` since `D i ≥ A i ^ 2`
    have hL_nn : 0 ≤ ∫ u in (0 : ℝ)..1,
        registerLoss (H_br a) A D ρ (u ^ 2) (runningAvg (fun t i => heis (H_br a) t (A i).mat) (u ^ 2)) := by
      refine intervalIntegral.integral_nonneg zero_le_one fun u _ => ?_
      unfold registerLoss
      have hJ_nn : 0 ≤ registerJ (H_br a) A D ρ (u ^ 2) := by
        unfold registerJ
        refine Finset.sum_nonneg fun i _ => ?_
        have hpsd : (heis (H_br a) (u ^ 2) (D i).mat -
            heis (H_br a) (u ^ 2) (A i).mat * heis (H_br a) (u ^ 2) (A i).mat).PosSemidef := by
          have hsub_eq : heis (H_br a) (u ^ 2) (D i).mat -
              heis (H_br a) (u ^ 2) (A i).mat * heis (H_br a) (u ^ 2) (A i).mat =
              (unitaryEvol (H_br a) (u ^ 2))ᴴ * (D i - A i ^ 2).mat * unitaryEvol (H_br a) (u ^ 2) := by
            unfold heis
            have hu : unitaryEvol (H_br a) (u ^ 2) * (unitaryEvol (H_br a) (u ^ 2))ᴴ = 1 :=
              (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary (H_br a) (u ^ 2))
            rw [HermitianMat.mat_sub, HermitianMat.mat_pow, sq (A i).mat, Matrix.mul_sub, Matrix.sub_mul]
            congr 1
            calc (unitaryEvol (H_br a) (u ^ 2))ᴴ * (A i).mat * unitaryEvol (H_br a) (u ^ 2) *
                  ((unitaryEvol (H_br a) (u ^ 2))ᴴ * (A i).mat * unitaryEvol (H_br a) (u ^ 2))
                = (unitaryEvol (H_br a) (u ^ 2))ᴴ * (A i).mat *
                  (unitaryEvol (H_br a) (u ^ 2) * (unitaryEvol (H_br a) (u ^ 2))ᴴ) *
                  (A i).mat * unitaryEvol (H_br a) (u ^ 2) := by simp only [Matrix.mul_assoc]
              _ = _ := by rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          rw [hsub_eq]
          exact (HermitianMat.le_iff.mp (hD_ge_A2 i)).conjTranspose_mul_mul_same _
        let M_i : HermitianMat d_tot ℂ := ⟨_, hpsd.isHermitian⟩
        exact MState.exp_val_nonneg ρ (T := M_i) (HermitianMat.zero_le_iff.mpr hpsd)
      linarith [opNormSq_nonneg ρ (fun i => heis (H_br a) (u ^ 2) (A i).mat -
        runningAvg (fun t i => heis (H_br a) t (A i).mat) (u ^ 2) i)]
    have h1_nn : 0 ≤ (1 / 2 : ℝ) * opNormSq ρ
        (fun i => runningAvg (fun t i => heis (H_br a) t (A i).mat) 1 i - y₁ i) :=
      mul_nonneg (by norm_num) (opNormSq_nonneg _ _)
    have hθL : θ * ∫ u in (0 : ℝ)..1,
        registerLoss (H_br a) A D ρ (u ^ 2) (runningAvg (fun t i => heis (H_br a) t (A i).mat) (u ^ 2)) ≤
        ∫ u in (0 : ℝ)..1,
          registerLoss (H_br a) A D ρ (u ^ 2) (runningAvg (fun t i => heis (H_br a) t (A i).mat) (u ^ 2)) := by
      nlinarith
    linarith [hupd, hrhs_eq, h1_nn, hθL]
  -- Average `hbranch` over `a` with weights `p a`, and bound via `lem_start_pulse`!
  have havg_le :
      θ * (∑ a : Fin ι, p a * ∫ u in (0 : ℝ)..1,
          registerLoss (H_br a) A D ρ (u ^ 2) (runningAvg (fun t i => heis (H_br a) t (A i).mat) (u ^ 2))) +
        (1 / 2 : ℝ) * (∑ a : Fin ι, p a * ∫ u in (0 : ℝ)..1,
          opNormSq ρ (fun i => runningAvg (fun t i => heis (H_br a) t (A i).mat) (u ^ 2) i - y₁ i)) ≤
      ∫ u in (0 : ℝ)..1, ∑ a : Fin ι, p a * (ρ.m * heis (H_br a) (u ^ 2) Q_s.mat).trace.re := by
    have hcont_a : ∀ a : Fin ι, Continuous (fun u : ℝ => p a * (ρ.m * heis (H_br a) (u ^ 2) Q_s.mat).trace.re) := by
      intro a; refine continuous_const.mul (Complex.continuous_re.comp ?_)
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
        continuous_const.mul ((continuous_apply x).comp ((continuous_apply y).comp
          ((continuous_heis (H_br a) Q_s.mat).comp (continuous_pow 2))))
    rw [intervalIntegral.integral_finsetSum (fun a _ => (hcont_a a).intervalIntegrable 0 1)]
    simp_rw [intervalIntegral.integral_const_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have h := mul_le_mul_of_nonneg_left (hbranch a) (hp_nn a)
    linarith
  -- Apply `lem_start_pulse` pointwise at `t = u^2 ∈ [0, 1]`
  have hsym_G : ∃ σ : Equiv.Perm (Fin ι), (∀ a, p (σ a) = p a) ∧ (∀ a, G (σ a) = -G a) := by
    obtain ⟨σ, hσp, hσG⟩ := hsym
    refine ⟨σ, hσp, fun a => ?_⟩
    apply Subtype.ext
    change ((β₁ : ℝ) : ℂ) • ∑ i : Fin M, ((C_br (σ a) i).mat * (A i).mat + (A i).mat * (C_br (σ a) i).mat) =
      -(((β₁ : ℝ) : ℂ) • ∑ i : Fin M, ((C_br a i).mat * (A i).mat + (A i).mat * (C_br a i).mat))
    rw [hσG a, smul_neg]
  have hpt_start : ∀ u ∈ Icc (0 : ℝ) 1,
      (∑ a : Fin ι, p a * (ρ.m * heis (H_br a) (u ^ 2) Q_s.mat).trace.re) ≤
        ρ.exp_val Q_s +
          2 * β₁ ^ 2 * (‖∑ a : Fin ι, (p a : ℂ) • (G a ^ 2).mat‖ + ‖F.mat‖) * ‖Q_s.mat‖ := by
    intro u hu
    have ht0 : 0 ≤ u ^ 2 := sq_nonneg u
    have ht1 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    have hsp := lem_start_pulse p G hp_nn hp_sum hsym_G F Q_s β₁ ht0 ht1
    let Δ : HermitianMat d_tot ℂ :=
      ⟨(∑ a : Fin ι, (p a : ℂ) • heis (H_br a) (u ^ 2) Q_s.mat) - Q_s.mat, by
        show ((∑ a : Fin ι, (p a : ℂ) • heis (H_br a) (u ^ 2) Q_s.mat) - Q_s.mat)ᴴ = _
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sum, Q_s.H]
        congr 1; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
        congr 1; unfold heis; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Q_s.H, Matrix.mul_assoc]⟩
    have hΔ_exp : ρ.exp_val Δ =
        (∑ a : Fin ι, p a * (ρ.m * heis (H_br a) (u ^ 2) Q_s.mat).trace.re) - ρ.exp_val Q_s := by
      change Complex.re (ρ.m * ((∑ a : Fin ι, (p a : ℂ) • heis (H_br a) (u ^ 2) Q_s.mat) - Q_s.mat)).trace = _
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hΔ_bd : ρ.exp_val Δ ≤ ‖Δ.mat‖ := by
      have hhi := (hermitian_bounds_of_l2_opNorm Δ).2
      have h0 := MState.exp_val_nonneg ρ (sub_nonneg.mpr hhi)
      change 0 ≤ ⟪ρ.M, ‖Δ.mat‖ • (1 : HermitianMat d_tot ℂ) - Δ⟫ at h0
      rw [inner_sub_right, real_inner_smul_right] at h0
      have h1 : ⟪ρ.M, (1 : HermitianMat d_tot ℂ)⟫ = 1 := by simp
      rw [h1] at h0
      change 0 ≤ ‖Δ.mat‖ * 1 - ρ.exp_val Δ at h0
      linarith
    have hΔ_norm : ‖Δ.mat‖ ≤ 2 * β₁ ^ 2 * (‖∑ a : Fin ι, (p a : ℂ) • (G a ^ 2).mat‖ + ‖F.mat‖) * ‖Q_s.mat‖ := hsp
    linarith [hΔ_norm, hΔ_exp, hΔ_bd]
  have hcont_sum : Continuous (fun u : ℝ => ∑ a : Fin ι, p a * (ρ.m * heis (H_br a) (u ^ 2) Q_s.mat).trace.re) := by
    refine continuous_finsetSum _ fun a _ => continuous_const.mul (Complex.continuous_re.comp ?_)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      continuous_const.mul ((continuous_apply x).comp ((continuous_apply y).comp
        ((continuous_heis (H_br a) Q_s.mat).comp (continuous_pow 2))))
  have hint_le := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hcont_sum.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1) hpt_start
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint_le
  exact havg_le.trans hint_le

/-- Count-readout magnitude operator `|z| = diag(√(r m) / β)` on `Fin (N + 1)`. -/
def counterAbsZ (N : ℕ) (r β : ℝ) : HermitianMat (Fin (N + 1)) ℂ :=
  ⟨Matrix.diagonal fun m : Fin (N + 1) => ((Real.sqrt (r * (m.val : ℝ)) / β : ℝ) : ℂ), by
    show (Matrix.diagonal fun m : Fin (N + 1) => ((Real.sqrt (r * (m.val : ℝ)) / β : ℝ) : ℂ))ᴴ = _
    ext a b; by_cases h : a = b
    · subst h; simp
    · simp [Matrix.conjTranspose_apply, h, Ne.symm h]⟩

/-- **Count-operator Loewner bound (`app_keep.tex:189–193`):**
    For `z = (i / β) a` on `Fin (N + 1)` (`r ≥ 0`, `β > 0`):
    1. `z† z = |z|^2`,
    2. `z + z† ≤ 2 |z| + (√r / β) I` in Loewner order (PSD difference). -/
theorem count_operator_bound (N : ℕ) {r β : ℝ} (hr : 0 ≤ r) (hβ : 0 < β) :
    let z : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := (Complex.I / (β : ℂ)) • counterAnn N r
    let zHerm : HermitianMat (Fin (N + 1)) ℂ := ⟨z + zᴴ, by
      show (z + zᴴ)ᴴ = z + zᴴ
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm zᴴ]⟩
    zᴴ * z = (counterAbsZ N r β ^ 2).mat ∧
    zHerm ≤ (2 : ℝ) • counterAbsZ N r β + (Real.sqrt r / β) • (1 : HermitianMat (Fin (N + 1)) ℂ) := by
  intro z zHerm
  constructor
  · dsimp [z]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      counter_num_eq N hr]
    have hcoeff : star (Complex.I / (β : ℂ)) * (Complex.I / (β : ℂ)) = ((β ^ 2)⁻¹ : ℂ) := by
      simp only [Complex.star_def, map_div₀, Complex.conj_I, Complex.conj_ofReal]
      have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      field_simp [hβc]; simp [sq]
    have habs : (counterAbsZ N r β).mat =
        Matrix.diagonal (fun m : Fin (N + 1) => ((Real.sqrt (r * (m.val : ℝ)) / β : ℝ) : ℂ)) := rfl
    rw [hcoeff, HermitianMat.mat_pow, sq (counterAbsZ N r β).mat, habs, Matrix.diagonal_mul_diagonal]
    ext a b
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      have hsq : Real.sqrt (r * (a.val : ℝ)) * Real.sqrt (r * (a.val : ℝ)) = r * (a.val : ℝ) :=
        Real.mul_self_sqrt (mul_nonneg hr (Nat.cast_nonneg a.val))
      have hsq_c : (Real.sqrt (r * (a.val : ℝ)) : ℂ) * (Real.sqrt (r * (a.val : ℝ)) : ℂ) =
          ((r * (a.val : ℝ) : ℝ) : ℂ) := by exact_mod_cast hsq
      have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      push_cast; field_simp [hβc]
      rw [sq]
      simpa [Complex.ofReal_mul] using hsq_c.symm
    · simp [hab]
  · rw [HermitianMat.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨((2 : ℝ) • counterAbsZ N r β + (Real.sqrt r / β) • (1 : HermitianMat (Fin (N + 1)) ℂ) - zHerm).H, ?_⟩
    intro v
    -- Compute `Re (v† (z + z†) v) ≤ ∑_{m=0}^{N-1} (√(r (m+1)) / β) (‖v_m‖^2 + ‖v_{m+1}‖^2)`
    have hHerm_quad : ∀ (Q : HermitianMat (Fin (N + 1)) ℂ),
        (star v ⬝ᵥ (Q.mat *ᵥ v)).im = 0 := fun Q =>
      vecExpVal_hermitian_im (WithLp.toLp 2 v) Q.H
    rw [Complex.nonneg_iff]
    refine ⟨?_, (hHerm_quad _).symm⟩
    have hdiag_val : (star v ⬝ᵥ (((2 : ℝ) • counterAbsZ N r β +
          (Real.sqrt r / β) • (1 : HermitianMat (Fin (N + 1)) ℂ)).mat *ᵥ v)).re =
        ∑ m : Fin (N + 1), (2 * Real.sqrt (r * (m.val : ℝ)) / β + Real.sqrt r / β) * ‖v m‖ ^ 2 := by
      have habs : (counterAbsZ N r β).mat =
          Matrix.diagonal (fun m : Fin (N + 1) => ((Real.sqrt (r * (m.val : ℝ)) / β : ℝ) : ℂ)) := rfl
      rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_one, habs]
      simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, Matrix.one_apply, Complex.real_smul, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte, mul_one]
        have hvv : star (v m) * (((2 : ℂ) * ((Real.sqrt (r * (m.val : ℝ)) / β : ℝ) : ℂ) +
              ((Real.sqrt r / β : ℝ) : ℂ)) * v m) =
            ((2 * Real.sqrt (r * (m.val : ℝ)) / β + Real.sqrt r / β : ℝ) : ℂ) *
              ((‖v m‖ ^ 2 : ℝ) : ℂ) := by
          have hnorm : v m * star (v m) = ((‖v m‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc _ = ((2 * Real.sqrt (r * (m.val : ℝ)) / β + Real.sqrt r / β : ℝ) : ℂ) * (v m * star (v m)) := by
                push_cast; ring
            _ = _ := by rw [hnorm]
        have h2c : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
        rw [h2c, hvv, Complex.re_ofReal_mul, Complex.ofReal_re]
      · intro k _ hkm; simp [Ne.symm hkm]
      · simp
    have hz_val : (star v ⬝ᵥ (zHerm.mat *ᵥ v)).re =
        ∑ m : Fin (N + 1),
          if h : m.val < N then
            2 * ((Complex.I / (β : ℂ)) * (Real.sqrt (r * ((m.val + 1 : ℕ) : ℝ)) : ℂ) *
              star (v m) * v ⟨m.val + 1, by omega⟩).re
          else 0 := by
      have hz_sym : star v ⬝ᵥ (zHerm.mat *ᵥ v) =
          star v ⬝ᵥ (z *ᵥ v) + star (star v ⬝ᵥ (z *ᵥ v)) := by
        have hzH : zHerm.mat = z + zᴴ := rfl
        rw [hzH, Matrix.add_mulVec, dotProduct_add]
        congr 1
        have h1 : star v ⬝ᵥ (zᴴ *ᵥ v) = star (star v ⬝ᵥ (z *ᵥ v)) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, star_sum, star_mul',
            star_star, Pi.star_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        exact h1
      rw [hz_sym, Complex.add_re, Complex.star_def, Complex.conj_re]
      have hzv : (star v ⬝ᵥ (z *ᵥ v)).re =
          ∑ m : Fin (N + 1),
            if h : m.val < N then
              ((Complex.I / (β : ℂ)) * (Real.sqrt (r * ((m.val + 1 : ℕ) : ℝ)) : ℂ) *
                star (v m) * v ⟨m.val + 1, by omega⟩).re
            else 0 := by
        simp only [z, dotProduct, Matrix.mulVec, Matrix.smul_apply, counterAnn, Matrix.of_apply,
          Pi.star_apply, smul_eq_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : m.val < N
        · simp only [hm, ↓reduceDIte]
          let k0 : Fin (N + 1) := ⟨m.val + 1, by omega⟩
          rw [Finset.sum_eq_single k0]
          · simp only [k0, ↓reduceIte]
            congr 1; ring
          · intro k _ hk
            have hne : m.val + 1 ≠ k.val := fun h => hk (Fin.ext (by dsimp [k0]; omega))
            simp [hne]
          · simp
        · simp only [hm, ↓reduceDIte]
          have h0 : ∑ x : Fin (N + 1),
              (Complex.I / (β : ℂ)) * (if m.val + 1 = x.val then (Real.sqrt (r * (x.val : ℝ)) : ℂ) else 0) *
                v x = 0 := Finset.sum_eq_zero fun x _ => by
            have hne : m.val + 1 ≠ x.val := by omega
            simp [hne]
          rw [h0, mul_zero, Complex.zero_re]
      rw [← two_mul, hzv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by
        split_ifs
        · simp only [Complex.star_def]
        · ring
    have hedge_le : (star v ⬝ᵥ (zHerm.mat *ᵥ v)).re ≤
        ∑ m : Fin (N + 1),
          if h : m.val < N then
            (Real.sqrt (r * ((m.val + 1 : ℕ) : ℝ)) / β) *
              (‖v m‖ ^ 2 + ‖v ⟨m.val + 1, by omega⟩‖ ^ 2)
          else 0 := by
      rw [hz_val]
      refine Finset.sum_le_sum fun m _ => ?_
      split_ifs with hm
      · set c : ℝ := Real.sqrt (r * ((m.val + 1 : ℕ) : ℝ)) / β
        have hc_nn : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _) hβ.le
        have hre_le : ((Complex.I / (β : ℂ)) * (Real.sqrt (r * ((m.val + 1 : ℕ) : ℝ)) : ℂ) *
            star (v m) * v ⟨m.val + 1, by omega⟩).re ≤ c * (‖v m‖ * ‖v ⟨m.val + 1, by omega⟩‖) := by
          have h1 := Complex.re_le_norm ((Complex.I / (β : ℂ)) *
            (Real.sqrt (r * ((m.val + 1 : ℕ) : ℝ)) : ℂ) * star (v m) * v ⟨m.val + 1, by omega⟩)
          have hnorm : ‖(Complex.I / (β : ℂ)) * (Real.sqrt (r * ((m.val + 1 : ℕ) : ℝ)) : ℂ) *
              star (v m) * v ⟨m.val + 1, by omega⟩‖ =
              c * (‖v m‖ * ‖v ⟨m.val + 1, by omega⟩‖) := by
            simp only [norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
              Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_star, c]
            ring
          rwa [hnorm] at h1
        have hamgm : 2 * (‖v m‖ * ‖v ⟨m.val + 1, by omega⟩‖) ≤
            ‖v m‖ ^ 2 + ‖v ⟨m.val + 1, by omega⟩‖ ^ 2 := by
          nlinarith [sq_nonneg (‖v m‖ - ‖v ⟨m.val + 1, by omega⟩‖)]
        nlinarith [hre_le, hamgm, hc_nn]
      · exact le_rfl
    -- Re-index the shifted sum `∑_{m < N} c_{m+1} ‖v_{m+1}‖^2 = ∑_{m > 0} c_m ‖v_m‖^2`
    have hshift :
        (∑ m : Fin (N + 1),
          if h : m.val < N then
            (Real.sqrt (r * ((m.val + 1 : ℕ) : ℝ)) / β) *
              (‖v m‖ ^ 2 + ‖v ⟨m.val + 1, by omega⟩‖ ^ 2)
          else 0) =
        ∑ m : Fin (N + 1),
          ((if m.val < N then Real.sqrt (r * ((m.val + 1 : ℕ) : ℝ)) / β else 0) +
           (if 0 < m.val then Real.sqrt (r * (m.val : ℝ)) / β else 0)) * ‖v m‖ ^ 2 := by
      have hsplit : (∑ m : Fin (N + 1),
          if h : m.val < N then
            (Real.sqrt (r * ((m.val + 1 : ℕ) : ℝ)) / β) *
              (‖v m‖ ^ 2 + ‖v ⟨m.val + 1, by omega⟩‖ ^ 2)
          else 0) =
        (∑ m : Fin (N + 1), if m.val < N then (Real.sqrt (r * ((m.val + 1 : ℕ) : ℝ)) / β) * ‖v m‖ ^ 2 else 0) +
        (∑ m : Fin (N + 1), if h : m.val < N then
          (Real.sqrt (r * ((m.val + 1 : ℕ) : ℝ)) / β) * ‖v ⟨m.val + 1, by omega⟩‖ ^ 2 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
      have h2 : (∑ m : Fin (N + 1), if h : m.val < N then
            (Real.sqrt (r * ((m.val + 1 : ℕ) : ℝ)) / β) * ‖v ⟨m.val + 1, by omega⟩‖ ^ 2 else 0) =
          ∑ m : Fin (N + 1), if 0 < m.val then (Real.sqrt (r * (m.val : ℝ)) / β) * ‖v m‖ ^ 2 else 0 := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
        simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
          add_zero, Fin.val_zero, Fin.val_succ, Nat.succ_pos, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun m _ => rfl
      rw [hsplit, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    have hcoeff_le : ∀ m : Fin (N + 1),
        (if m.val < N then Real.sqrt (r * ((m.val + 1 : ℕ) : ℝ)) / β else 0) +
        (if 0 < m.val then Real.sqrt (r * (m.val : ℝ)) / β else 0) ≤
        2 * Real.sqrt (r * (m.val : ℝ)) / β + Real.sqrt r / β := by
      intro m
      have hsqrt_step : Real.sqrt (r * ((m.val + 1 : ℕ) : ℝ)) ≤
          Real.sqrt (r * (m.val : ℝ)) + Real.sqrt r := by
        rw [Real.sqrt_mul hr, Real.sqrt_mul hr]
        have hrhs : Real.sqrt r * Real.sqrt (m.val : ℝ) + Real.sqrt r =
            Real.sqrt r * (Real.sqrt (m.val : ℝ) + 1) := by ring
        rw [hrhs]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg r)
        have hsq : ((m.val + 1 : ℕ) : ℝ) ≤ (Real.sqrt (m.val : ℝ) + 1) ^ 2 := by
          rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg m.val)]
          push_cast; linarith [Real.sqrt_nonneg (m.val : ℝ)]
        have h1 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at h1
      have h1 : Real.sqrt (r * ((m.val + 1 : ℕ) : ℝ)) / β ≤
          Real.sqrt (r * (m.val : ℝ)) / β + Real.sqrt r / β := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hsqrt_step hβ.le
      have hnn1 : 0 ≤ Real.sqrt (r * (m.val : ℝ)) / β := div_nonneg (Real.sqrt_nonneg _) hβ.le
      have hnn2 : 0 ≤ Real.sqrt r / β := div_nonneg (Real.sqrt_nonneg _) hβ.le
      have h2a : 2 * Real.sqrt (r * (m.val : ℝ)) / β =
          Real.sqrt (r * (m.val : ℝ)) / β + Real.sqrt (r * (m.val : ℝ)) / β := by ring
      split_ifs <;> linarith
    have hsub : (star v ⬝ᵥ (((2 : ℝ) • counterAbsZ N r β +
          (Real.sqrt r / β) • (1 : HermitianMat (Fin (N + 1)) ℂ) - zHerm).mat *ᵥ v)).re =
        (star v ⬝ᵥ (((2 : ℝ) • counterAbsZ N r β +
          (Real.sqrt r / β) • (1 : HermitianMat (Fin (N + 1)) ℂ)).mat *ᵥ v)).re -
        (star v ⬝ᵥ (zHerm.mat *ᵥ v)).re := by
      rw [HermitianMat.mat_sub, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    rw [hsub, hdiag_val]
    have hsum_le : (star v ⬝ᵥ (zHerm.mat *ᵥ v)).re ≤
        ∑ m : Fin (N + 1), (2 * Real.sqrt (r * (m.val : ℝ)) / β + Real.sqrt r / β) * ‖v m‖ ^ 2 := by
      refine hedge_le.trans ?_
      rw [hshift]
      exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hcoeff_le m) (sq_nonneg _)
    linarith

/-- **Count readout squared-error bound (`app_keep.tex:194–198`):**
    Replacing non-Hermitian `z = (i / β) a` by count readout `|z| = √(a† a) / β`
    preserves `z† z` and costs at most `s * √r / β` in expected squared error for `s ≥ 0`. -/
theorem count_readout_sq_error (N : ℕ) {r β s : ℝ} (hr : 0 ≤ r) (hβ : 0 < β) (hs : 0 ≤ s)
    (ψ : EuclideanSpace ℂ (Fin (N + 1))) (hψ : ‖ψ‖ = 1) :
    let z : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := (Complex.I / (β : ℂ)) • counterAnn N r
    ‖WithLp.toLp 2 (((counterAbsZ N r β).mat - (s : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) *ᵥ ψ.ofLp)‖ ^ 2 ≤
      ‖WithLp.toLp 2 ((z - (s : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) *ᵥ ψ.ofLp)‖ ^ 2 +
        s * (Real.sqrt r / β) := by
  intro z
  have ⟨hzz, hloew⟩ := count_operator_bound N hr hβ
  have h1 : ‖WithLp.toLp 2 (((counterAbsZ N r β).mat - (s : ℂ) • 1) *ᵥ ψ.ofLp)‖ ^ 2 =
      (vecExpVal ψ ((counterAbsZ N r β ^ 2).mat - ((2 * s : ℝ) : ℂ) • (counterAbsZ N r β).mat +
        ((s ^ 2 : ℝ) : ℂ) • 1)).re := by
    have hv := congrArg Complex.re (vecExpVal_conjTranspose_mul_self ψ ((counterAbsZ N r β).mat - (s : ℂ) • 1))
    rw [Complex.ofReal_re] at hv
    rw [← hv]; congr 1; congr 1
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      (counterAbsZ N r β).H, Complex.star_def, Complex.conj_ofReal,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, HermitianMat.mat_pow, sq]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, smul_eq_mul]
    push_cast; ring
  have h2 : ‖WithLp.toLp 2 ((z - (s : ℂ) • 1) *ᵥ ψ.ofLp)‖ ^ 2 =
      (vecExpVal ψ (zᴴ * z - (s : ℂ) • (z + zᴴ) + ((s ^ 2 : ℝ) : ℂ) • 1)).re := by
    have hv := congrArg Complex.re (vecExpVal_conjTranspose_mul_self ψ (z - (s : ℂ) • 1))
    rw [Complex.ofReal_re] at hv
    rw [← hv]; congr 1; congr 1
    have h1H : ((s : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ))ᴴ = (s : ℂ) • 1 := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    have hmul1 : zᴴ * ((s : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) = (s : ℂ) • zᴴ := by
      rw [Matrix.mul_smul, Matrix.mul_one]
    have h1mul : ((s : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) * z = (s : ℂ) • z := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    have h11 : ((s : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) * ((s : ℂ) • 1) =
        ((s ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; congr 1; push_cast; ring
    rw [Matrix.conjTranspose_sub, h1H, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hmul1, h1mul, h11]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hdiff_nn : 0 ≤ (vecExpVal ψ (((2 : ℝ) • counterAbsZ N r β +
      (Real.sqrt r / β) • (1 : HermitianMat (Fin (N + 1)) ℂ)).mat - (z + zᴴ))).re := by
    have hpsd := HermitianMat.le_iff.mp hloew
    have h0 := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg ψ.ofLp)).1
    exact h0
  have hψ1 : (vecExpVal ψ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)).re = 1 := by
    have hv := congrArg Complex.re (vecExpVal_conjTranspose_mul_self ψ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ))
    have h1v : WithLp.toLp 2 ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) *ᵥ ψ.ofLp) = ψ := by ext x; simp
    rw [Complex.ofReal_re, Matrix.conjTranspose_one, Matrix.one_mul, h1v, hψ, one_pow] at hv
    exact hv
  have hsub_val :
      ‖WithLp.toLp 2 ((z - (s : ℂ) • 1) *ᵥ ψ.ofLp)‖ ^ 2 + s * (Real.sqrt r / β) -
        ‖WithLp.toLp 2 (((counterAbsZ N r β).mat - (s : ℂ) • 1) *ᵥ ψ.ofLp)‖ ^ 2 =
      s * (vecExpVal ψ (((2 : ℝ) • counterAbsZ N r β +
        (Real.sqrt r / β) • (1 : HermitianMat (Fin (N + 1)) ℂ)).mat - (z + zᴴ))).re := by
    rw [h1, h2, hzz]
    have hsub_v : ∀ X Y : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ,
        vecExpVal ψ (X - Y) = vecExpVal ψ X - vecExpVal ψ Y :=
      fun X Y => by simp [vecExpVal, Matrix.sub_mulVec, dotProduct_sub]
    have hsc1 : ((2 : ℝ) • counterAbsZ N r β).mat = ((2 : ℝ) : ℂ) • (counterAbsZ N r β).mat := by
      rw [HermitianMat.mat_smul]; ext a b; simp [Complex.real_smul]
    have hsc2 : ((Real.sqrt r / β) • (1 : HermitianMat (Fin (N + 1)) ℂ)).mat =
        ((Real.sqrt r / β : ℝ) : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) := by
      rw [HermitianMat.mat_smul, HermitianMat.mat_one]; ext a b; simp [Complex.real_smul]
    rw [HermitianMat.mat_add, hsc1, hsc2]
    simp only [vecExpVal_add, hsub_v, vecExpVal_smul, Complex.add_re, Complex.sub_re,
      Complex.re_ofReal_mul, hψ1]
    ring
  have hprod_nn : 0 ≤ s * (vecExpVal ψ (((2 : ℝ) • counterAbsZ N r β +
      (Real.sqrt r / β) • (1 : HermitianMat (Fin (N + 1)) ℂ)).mat - (z + zᴴ))).re :=
    mul_nonneg hs hdiff_nn
  linarith

/-- Clipping to `[0, 1]` cannot increase squared error to any `s ∈ [0, 1]`. -/
def clip01 (x : ℝ) : ℝ := max 0 (min 1 x)

lemma clip01_sq_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x : ℝ) :
    (clip01 x - s) ^ 2 ≤ (x - s) ^ 2 := by
  dsimp [clip01]
  by_cases h1 : x ≤ 0
  · rw [min_eq_right (by linarith), max_eq_left h1]; nlinarith
  · push Not at h1
    by_cases h2 : x ≤ 1
    · rw [min_eq_right h2, max_eq_right h1.le]
    · push Not at h2
      rw [min_eq_left h2.le, max_eq_right zero_le_one]; nlinarith

/-- Iterated uniform expectation over `[0, 1]^n` (Lebesgue product average). -/
def avgBox : (n : ℕ) → ((Fin n → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | n + 1, f => avgBox n fun u => ∫ x in (0 : ℝ)..1, f (Fin.snoc u x)

lemma avgBox_const (n : ℕ) (c : ℝ) : avgBox n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [avgBox, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    exact ih

lemma avgBox_const_mul (n : ℕ) (c : ℝ) (f : (Fin n → ℝ) → ℝ) :
    avgBox n (fun u => c * f u) = c * avgBox n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [avgBox, intervalIntegral.integral_const_mul]
    exact ih _

lemma avgBox_prod (n : ℕ) (g : ℝ → ℝ) :
    avgBox n (fun u => ∏ j : Fin n, g (u j)) = (∫ x in (0 : ℝ)..1, g x) ^ n := by
  induction n with
  | zero => simp [avgBox]
  | succ k ih =>
    simp only [avgBox]
    have hstep : ∀ u : Fin k → ℝ,
        (∫ x in (0 : ℝ)..1, ∏ j : Fin (k + 1), g (Fin.snoc (α := fun _ => ℝ) u x j)) =
        (∫ x in (0 : ℝ)..1, g x) * ∏ j : Fin k, g (u j) := by
      intro u
      have hfac : ∀ x : ℝ, (∏ j : Fin (k + 1), g (Fin.snoc (α := fun _ => ℝ) u x j)) =
          (∏ j : Fin k, g (u j)) * g x := fun x => by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      simp_rw [hfac, intervalIntegral.integral_const_mul, mul_comm]
    simp_rw [hstep, avgBox_const_mul, ih, pow_succ']

/-- Final coupling strength `β_{T+1}(u) = 16^(-T) ∏_{j < T} (4096 u_j^2)` without stopping
    (`app_keep.tex:43,49,200`). -/
def betaFinal (T : ℕ) (u : Fin T → ℝ) : ℝ :=
  (16 : ℝ) ^ (-(T : ℤ)) * ∏ j : Fin T, (4096 * (u j) ^ 2)

/-- **Inverse fourth-root moment of `β_{T+1}` (`app_keep.tex:200`):**
    With `r = 4096`, `β_1 = 16^(-T)`, and independent uniform `U_j ∈ (0, 1)`:
    `E[β_{T+1}^(-1/4)] = 2^T * (2 * 4096^(-1/4))^T = 2^(-T)`,
    and for any `b_* > 0`, `1_{β_{T+1} < b_*} ≤ b_*^(1/4) β_{T+1}^(-1/4)` pointwise
    on `(0, 1]^T` (Markov no-crossing tail `≤ b_*^(1/4) 2^(-T)`). -/
theorem beta_neg_quarter_moment (T : ℕ) :
    avgBox T (fun u => (betaFinal T u) ^ (-(1 / 4 : ℝ))) = (1 / 2 : ℝ) ^ T ∧
    ∀ {b_star : ℝ}, 0 < b_star → ∀ u : Fin T → ℝ, (∀ j, 0 < u j) →
      (if betaFinal T u < b_star then (1 : ℝ) else 0) ≤
        b_star ^ (1 / 4 : ℝ) * (betaFinal T u) ^ (-(1 / 4 : ℝ)) := by
  have hrpow_id : ∀ u : Fin T → ℝ, (∀ j, 0 ≤ u j) →
      (betaFinal T u) ^ (-(1 / 4 : ℝ)) =
        (2 : ℝ) ^ T * ∏ j : Fin T, ((1 / 8 : ℝ) * (u j) ^ (-(1 / 2 : ℝ))) := by
    intro u hu
    by_cases hzero : ∃ j : Fin T, u j = 0
    · obtain ⟨j₀, hj₀⟩ := hzero
      have hbf0 : betaFinal T u = 0 := by
        unfold betaFinal
        have hp0 : ∏ j : Fin T, (4096 * u j ^ 2) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
        rw [hp0, mul_zero]
      have hrhs0 : ∏ j : Fin T, ((1 / 8 : ℝ) * u j ^ (-(1 / 2 : ℝ))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hj₀, Real.zero_rpow (by norm_num), mul_zero])
      rw [hbf0, hrhs0, Real.zero_rpow (by norm_num), mul_zero]
    · push Not at hzero
      have hu_pos : ∀ j : Fin T, 0 < u j := fun j => lt_of_le_of_ne (hu j) (Ne.symm (hzero j))
      unfold betaFinal
      rw [Real.mul_rpow (by positivity) (Finset.prod_nonneg fun j _ => by positivity)]
      have h16 : ((16 : ℝ) ^ (-(T : ℤ))) ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ T := by
        have h16_eq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
        rw [← Real.rpow_intCast, h16_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp : (4 : ℝ) * (((-(T : ℤ)) : ℤ) : ℝ) * (-(1 / 4 : ℝ)) = (T : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_natCast]
      have hprod_rpow : (∏ j : Fin T, (4096 * u j ^ 2)) ^ (-(1 / 4 : ℝ)) =
          ∏ j : Fin T, ((1 / 8 : ℝ) * u j ^ (-(1 / 2 : ℝ))) := by
        rw [← Real.finsetProd_rpow _ _ (fun j _ => mul_nonneg (by norm_num) (sq_nonneg _))]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _)]
        have h4096 : (4096 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 8 := by
          have h8 : (4096 : ℝ) = (8 : ℝ) ^ (4 : ℝ) := by norm_num
          rw [h8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
          norm_num
        have hu2 : (u j ^ 2) ^ (-(1 / 4 : ℝ)) = u j ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast (u j) 2, ← Real.rpow_mul (hu j)]
          norm_num
        rw [h4096, hu2]
      rw [h16, hprod_rpow]
  -- Agreeing on `[0, 1]^T` gives equal `avgBox`
  have havg_eq : ∀ (n : ℕ) (f g : (Fin n → ℝ) → ℝ),
      (∀ u : Fin n → ℝ, (∀ j, u j ∈ Icc (0 : ℝ) 1) → f u = g u) →
      avgBox n f = avgBox n g := by
    intro n
    induction n with
    | zero =>
      intro f g hfg
      exact hfg Fin.elim0 (fun j => j.elim0)
    | succ k ih =>
      intro f g hfg
      simp only [avgBox]
      refine ih _ _ fun u hu => ?_
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      refine hfg (Fin.snoc u x) fun j => ?_
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using hx
      · simpa using hu i
  have hsingle : ∫ x in (0 : ℝ)..1, ((1 / 8 : ℝ) * x ^ (-(1 / 2 : ℝ))) = 1 / 4 := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    norm_num
  constructor
  · rw [havg_eq T _ _ (fun u hu => hrpow_id u (fun j => (hu j).1)), avgBox_const_mul,
      avgBox_prod T (fun x => (1 / 8 : ℝ) * x ^ (-(1 / 2 : ℝ))), hsingle, ← mul_pow]
    norm_num
  · intro b_star hb u hu
    split_ifs with hlt
    · have hbf_pos : 0 < betaFinal T u := by
        unfold betaFinal
        exact mul_pos (by positivity) (Finset.prod_pos fun j _ => mul_pos (by norm_num) (sq_pos_of_pos (hu j)))
      have h1 : (betaFinal T u) ^ (1 / 4 : ℝ) ≤ b_star ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hbf_pos.le hlt.le (by norm_num)
      have h2 : (betaFinal T u) ^ (1 / 4 : ℝ) * (betaFinal T u) ^ (-(1 / 4 : ℝ)) = 1 := by
        rw [← Real.rpow_add hbf_pos]; norm_num
      calc (1 : ℝ) = (betaFinal T u) ^ (1 / 4 : ℝ) * (betaFinal T u) ^ (-(1 / 4 : ℝ)) := h2.symm
        _ ≤ b_star ^ (1 / 4 : ℝ) * (betaFinal T u) ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hbf_pos.le _)
    · exact mul_nonneg (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg (by
        unfold betaFinal; exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => by positivity)) _)

/-! ## 3. Theorem A.1 Retained-Data Half (`thm_keep`, `eq:count-risk`, `eq:keep-risk`, `eq:fast-positive`) -/

/-- Average of `h` copies of a single-copy observable `R` on one `h`-copy register `Fin h → d`. -/
def avgRegisterOp (h : ℕ) {d : Type} [DecidableEq d] (R : HermitianMat d ℂ) :
    HermitianMat (Fin h → d) ℂ :=
  ((h : ℝ)⁻¹) • ∑ k : Fin h, regHerm k R

/-- Exact variance scaling `W = V / h` for `h`-copy register averages on `ω^{⊗ h}` (`app_keep.tex:12`). -/
theorem var_avgRegisterOp {h M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hh : 0 < h) (R : Fin M → HermitianMat d ℂ) (ω : MState d) :
    regVarSum (fun i => avgRegisterOp h (R i)) (productMState ω h) =
      regVarSum R ω / (h : ℝ) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hh_ne : (h : ℝ) ≠ 0 := hh_pos.ne'
  unfold regVarSum
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmean : (productMState ω h).exp_val (avgRegisterOp h (R i)) = ω.exp_val (R i) := by
    unfold avgRegisterOp
    change Complex.re ((productMState ω h).m * (((h : ℝ)⁻¹) • ∑ k : Fin h, regHerm k (R i)).mat).trace = _
    rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Matrix.mul_smul, Matrix.trace_smul,
      Complex.real_smul, Complex.re_ofReal_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    have hterm : ∀ k : Fin h, ((productMState ω h).m * (regHerm k (R i)).mat).trace.re = ω.exp_val (R i) :=
      fun k => productMState_exp_val_regHerm ω k (R i)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hh_ne]
  have hsq : (productMState ω h).exp_val (avgRegisterOp h (R i) ^ 2) =
      (1 / (h : ℝ)) * ω.exp_val (R i ^ 2) + (1 - 1 / (h : ℝ)) * (ω.exp_val (R i)) ^ 2 := by
    -- Same expansion as `batchAvgA`
    have hmat : (avgRegisterOp h (R i) ^ 2).mat =
        (((h : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) •
          ∑ k : Fin h, ∑ l : Fin h, regOp k (R i).mat * regOp l (R i).mat := by
      unfold avgRegisterOp
      rw [HermitianMat.mat_pow, sq, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have hsc : ∀ X : Matrix (Fin h → d) (Fin h → d) ℂ,
          ((h : ℝ)⁻¹ * (h : ℝ)⁻¹) • X = (((h : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) • X := fun X => by
        ext x y; simp [sq, Complex.real_smul]
      rw [hsc]; congr 1; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => Matrix.mul_sum _ _ _
    change Complex.re ((productMState ω h).m * (avgRegisterOp h (R i) ^ 2).mat).trace = _
    rw [hmat, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    have hterm : ∀ k l : Fin h,
        ((productMState ω h).m * (regOp k (R i).mat * regOp l (R i).mat)).trace.re =
        if k = l then ω.exp_val (R i ^ 2) else (ω.exp_val (R i)) ^ 2 := by
      intro k l
      by_cases hkl : k = l
      · subst hkl; rw [regOp_mul_same, ite_eq_left rfl]
        have h1 := productMState_exp_val_regHerm ω k (R i ^ 2)
        change ((productMState ω h).m * regOp k (R i ^ 2).mat).trace.re = _ at h1
        rw [HermitianMat.mat_pow, sq] at h1
        exact h1
      · simp only [hkl, ↓reduceIte]
        rw [productMState_trace_regOp_mul_diff ω hkl]
        have him : (ω.m * (R i).mat).trace.im = 0 := by
          have hconj : star (ω.m * (R i).mat).trace = (ω.m * (R i).mat).trace := by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (R i).H,
              show ω.mᴴ = ω.m from ω.M.H, Matrix.trace_mul_comm]
          have h := congrArg Complex.im hconj; simp at h; linarith
        rw [Complex.mul_re, him, mul_zero, sub_zero, sq]; rfl
    simp_rw [hterm]
    have hsplit : ∀ k : Fin h,
        (∑ l : Fin h, if k = l then ω.exp_val (R i ^ 2) else (ω.exp_val (R i)) ^ 2) =
        ω.exp_val (R i ^ 2) + ((h : ℝ) - 1) * (ω.exp_val (R i)) ^ 2 := by
      intro k
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ite_eq_left rfl]
      have he : (∑ l ∈ Finset.univ.erase k,
          if k = l then ω.exp_val (R i ^ 2) else (ω.exp_val (R i)) ^ 2) =
          ((h : ℝ) - 1) * (ω.exp_val (R i)) ^ 2 := by
        have hc : (∑ l ∈ Finset.univ.erase k,
            if k = l then ω.exp_val (R i ^ 2) else (ω.exp_val (R i)) ^ 2) =
            ∑ _l ∈ Finset.univ.erase k, (ω.exp_val (R i)) ^ 2 :=
          Finset.sum_congr rfl fun l hl => by simp [Ne.symm (Finset.mem_erase.mp hl).1]
        rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hh, Nat.cast_one]
      rw [he]
    simp_rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hh_ne]
  rw [hmean, hsq]
  field_simp [hh_ne]; ring

/-- Shifting `S_i = R_i + c_i I` preserves `regVarSum`, `minRegVar`, and maps `‖R_i‖ ≤ 1/2`
    to `0 ≤ S_i ≤ I` when `c_i = 1/2`. -/
lemma shift_preserves_regVarSum {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (R : Fin M → HermitianMat d ℂ) (c : Fin M → ℝ) (τ : MState d) :
    regVarSum (fun i => R i + c i • (1 : HermitianMat d ℂ)) τ = regVarSum R τ := by
  unfold regVarSum
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : τ.exp_val (R i + c i • (1 : HermitianMat d ℂ)) = τ.exp_val (R i) + c i := by
    change ⟪τ.M, R i + c i • 1⟫ = _
    rw [inner_add_right, real_inner_smul_right]
    have htr : ⟪τ.M, (1 : HermitianMat d ℂ)⟫ = 1 := by simp
    rw [htr, mul_one]; rfl
  have h2 : (R i + c i • (1 : HermitianMat d ℂ)) ^ 2 =
      R i ^ 2 + (2 * c i) • R i + (c i ^ 2) • (1 : HermitianMat d ℂ) := by
    ext x y
    simp only [HermitianMat.mat_pow, sq, HermitianMat.mat_add, HermitianMat.mat_smul,
      HermitianMat.mat_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have h3 : τ.exp_val ((R i + c i • (1 : HermitianMat d ℂ)) ^ 2) =
      τ.exp_val (R i ^ 2) + 2 * c i * τ.exp_val (R i) + c i ^ 2 := by
    rw [h2]
    change ⟪τ.M, R i ^ 2 + (2 * c i) • R i + (c i ^ 2) • 1⟫ = _
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have htr : ⟪τ.M, (1 : HermitianMat d ℂ)⟫ = 1 := by simp
    rw [htr, mul_one]; rfl
  rw [h1, h3]; ring

lemma shift_preserves_minRegVar {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (R : Fin M → HermitianMat d ℂ) (c : Fin M → ℝ) :
    minRegVar (fun i => R i + c i • (1 : HermitianMat d ℂ)) = minRegVar R := by
  have hfun : regVarSum (fun i => R i + c i • (1 : HermitianMat d ℂ)) = regVarSum R :=
    funext (shift_preserves_regVarSum R c)
  unfold minRegVar
  rw [hfun]

private lemma regHerm_nonneg {h : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (k : Fin h) {X : HermitianMat d ℂ} (hX : 0 ≤ X) : 0 ≤ regHerm k X := by
  rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(regHerm k X).H, fun v => ?_⟩
  have hXpsd := HermitianMat.zero_le_iff.mp hX
  have hquad : star v ⬝ᵥ (regOp k X.mat *ᵥ v) =
      ∑ y_rest : {a : Fin h // a ≠ k} → d,
        star (fun u : d => v (fun a => if h : a = k then u else y_rest ⟨a, h⟩)) ⬝ᵥ
          (X.mat *ᵥ fun u : d => v (fun a => if h : a = k then u else y_rest ⟨a, h⟩)) := by
    simp only [dotProduct, Matrix.mulVec, regOp_apply, Pi.star_apply]
    let e : (Fin h → d) ≃ d × ({a : Fin h // a ≠ k} → d) :=
      { toFun := fun x => (x k, fun a => x a.1)
        invFun := fun p a => if h : a = k then p.1 else p.2 ⟨a, h⟩
        left_inv := fun x => by funext a; by_cases h : a = k <;> simp [h]
        right_inv := fun ⟨u, r⟩ => Prod.ext (by simp) (by funext ⟨a, ha⟩; simp [ha]) }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => ?_
    congr 1
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun u' _ => ?_
      have hcond : ∀ a : Fin h, a ≠ k → e.symm (u, r) a = e.symm (u', r) a :=
        fun a ha => by simp [e, ha]
      rw [ite_eq_left hcond]
      simp [e]
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun u' _ => ?_
      have hnot : ¬ ∀ a : Fin h, a ≠ k → e.symm (u, r) a = e.symm (u', r') a := by
        intro hall; apply hr'; funext ⟨a, ha⟩
        simpa [e, ha] using (hall a ha).symm
      rw [ite_eq_right hnot, zero_mul]
    · simp
  change 0 ≤ star v ⬝ᵥ (regOp k X.mat *ᵥ v)
  rw [hquad]
  exact Finset.sum_nonneg fun r _ => hXpsd.dotProduct_mulVec_nonneg _

open scoped Matrix.Norms.L2Operator in
lemma avgRegisterOp_bounds_of_norm {h : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hh : 0 < h) (R : HermitianMat d ℂ) (hR : ‖R.mat‖ ≤ 1 / 2) :
    (0 : HermitianMat (Fin h → d) ℂ) ≤ avgRegisterOp h R + (1 / 2 : ℝ) • 1 ∧
    avgRegisterOp h R + (1 / 2 : ℝ) • 1 ≤ 1 := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hh_ne : (h : ℝ) ≠ 0 := hh_pos.ne'
  have ⟨hR_lo, hR_hi⟩ := hermitian_bounds_of_l2_opNorm R
  have hR_lo' : -(1 / 2 : ℝ) • (1 : HermitianMat d ℂ) ≤ R := by
    have h1 : -(1 / 2 : ℝ) • (1 : HermitianMat d ℂ) ≤ -‖R.mat‖ • (1 : HermitianMat d ℂ) := by
      rw [HermitianMat.le_iff]
      have hmat : (-‖R.mat‖ • (1 : HermitianMat d ℂ) - -(1 / 2 : ℝ) • (1 : HermitianMat d ℂ)).mat =
          (((1 / 2 - ‖R.mat‖ : ℝ) : ℂ)) • (1 : Matrix d d ℂ) := by
        ext x y
        simp only [HermitianMat.mat_sub, HermitianMat.mat_smul,
          HermitianMat.mat_one, Matrix.sub_apply, Matrix.smul_apply,
          Complex.real_smul]
        push_cast; ring
      rw [hmat]
      exact Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr hR)
    exact h1.trans hR_lo
  have hR_hi' : R ≤ (1 / 2 : ℝ) • (1 : HermitianMat d ℂ) := by
    have h1 : ‖R.mat‖ • (1 : HermitianMat d ℂ) ≤ (1 / 2 : ℝ) • (1 : HermitianMat d ℂ) := by
      rw [HermitianMat.le_iff]
      have hmat : ((1 / 2 : ℝ) • (1 : HermitianMat d ℂ) - ‖R.mat‖ • (1 : HermitianMat d ℂ)).mat =
          (((1 / 2 - ‖R.mat‖ : ℝ) : ℂ)) • (1 : Matrix d d ℂ) := by
        ext x y
        simp only [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
          Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
        push_cast; ring
      rw [hmat]
      exact Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr hR)
    exact hR_hi.trans h1
  have h1_sum : ∑ k : Fin h, regOp k (1 : Matrix d d ℂ) = (h : ℂ) • (1 : Matrix (Fin h → d) (Fin h → d) ℂ) := by
    simp_rw [regOp_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  have hhc : (((h : ℝ)⁻¹ : ℝ) : ℂ) * (h : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hh_ne
  constructor
  · have hmat : avgRegisterOp h R + (1 / 2 : ℝ) • (1 : HermitianMat (Fin h → d) ℂ) =
        ((h : ℝ)⁻¹) • ∑ k : Fin h, regHerm k (R + (1 / 2 : ℝ) • 1) := by
      refine Subtype.ext ?_
      change (avgRegisterOp h R + (1 / 2 : ℝ) • (1 : HermitianMat (Fin h → d) ℂ)).mat =
        (((h : ℝ)⁻¹) • ∑ k : Fin h, regHerm k (R + (1 / 2 : ℝ) • 1)).mat
      simp only [avgRegisterOp, HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one,
        HermitianMat.mat_finset_sum, regHerm_mat]
      have hreg : ∀ k : Fin h, regOp k (R.mat + (1 / 2 : ℝ) • (1 : Matrix d d ℂ)) =
          regOp k R.mat + ((1 / 2 : ℝ) : ℂ) • regOp k (1 : Matrix d d ℂ) := fun k => by
        have hsc : (1 / 2 : ℝ) • (1 : Matrix d d ℂ) = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
          ext a b; simp [Complex.real_smul]
        rw [hsc, regOp_add, regOp_smul]
      simp_rw [hreg, Finset.sum_add_distrib, ← Finset.smul_sum, h1_sum]
      ext x y
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      calc (((h : ℝ)⁻¹ : ℝ) : ℂ) * (∑ k : Fin h, regOp k R.mat) x y + ((1 / 2 : ℝ) : ℂ) * (1 : Matrix _ _ ℂ) x y
          = (((h : ℝ)⁻¹ : ℝ) : ℂ) * (∑ k : Fin h, regOp k R.mat) x y +
            ((((h : ℝ)⁻¹ : ℝ) : ℂ) * (h : ℂ)) * (((1 / 2 : ℝ) : ℂ) * (1 : Matrix _ _ ℂ) x y) := by
            rw [hhc, one_mul]
        _ = _ := by ring
    rw [hmat]
    have hnn : 0 ≤ R + (1 / 2 : ℝ) • (1 : HermitianMat d ℂ) := by
      have : R + (1 / 2 : ℝ) • (1 : HermitianMat d ℂ) = R - -(1 / 2 : ℝ) • (1 : HermitianMat d ℂ) := by
        ext x y; simp
      rw [this]; exact sub_nonneg.mpr hR_lo'
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
    have hsum_psd : (∑ k : Fin h, (regHerm k (R + (1 / 2 : ℝ) • 1)).mat).PosSemidef :=
      Finset.sum_induction _ (fun M : Matrix (Fin h → d) (Fin h → d) ℂ => M.PosSemidef)
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun k _ =>
        HermitianMat.zero_le_iff.mp (regHerm_nonneg k hnn)
    have hsc : ((h : ℝ)⁻¹) • (∑ k : Fin h, (regHerm k (R + (1 / 2 : ℝ) • 1)).mat) =
        (((h : ℝ)⁻¹ : ℝ) : ℂ) • (∑ k : Fin h, (regHerm k (R + (1 / 2 : ℝ) • 1)).mat) := by
      ext x y; simp [Complex.real_smul]
    rw [hsc]
    exact hsum_psd.smul (by exact_mod_cast inv_nonneg.mpr hh_pos.le)
  · have hmat : (1 : HermitianMat (Fin h → d) ℂ) - (avgRegisterOp h R + (1 / 2 : ℝ) • 1) =
        ((h : ℝ)⁻¹) • ∑ k : Fin h, regHerm k ((1 / 2 : ℝ) • 1 - R) := by
      refine Subtype.ext ?_
      change ((1 : HermitianMat (Fin h → d) ℂ) - (avgRegisterOp h R + (1 / 2 : ℝ) • 1)).mat =
        (((h : ℝ)⁻¹) • ∑ k : Fin h, regHerm k ((1 / 2 : ℝ) • 1 - R)).mat
      simp only [avgRegisterOp, HermitianMat.mat_sub, HermitianMat.mat_add, HermitianMat.mat_smul,
        HermitianMat.mat_one, HermitianMat.mat_finset_sum, regHerm_mat]
      have hreg : ∀ k : Fin h, regOp k ((1 / 2 : ℝ) • (1 : Matrix d d ℂ) - R.mat) =
          ((1 / 2 : ℝ) : ℂ) • regOp k (1 : Matrix d d ℂ) - regOp k R.mat := fun k => by
        have hsub : (1 / 2 : ℝ) • (1 : Matrix d d ℂ) - R.mat =
            ((1 / 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) + (-1 : ℂ) • R.mat := by
          ext a b; simp [Complex.real_smul]; ring
        rw [hsub, regOp_add, regOp_smul, regOp_smul]
        ext a b; simp; ring
      simp_rw [hreg, Finset.sum_sub_distrib, ← Finset.smul_sum, h1_sum]
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      calc (1 : Matrix _ _ ℂ) x y -
            ((((h : ℝ)⁻¹ : ℝ) : ℂ) * (∑ k : Fin h, regOp k R.mat) x y + ((1 / 2 : ℝ) : ℂ) * (1 : Matrix _ _ ℂ) x y)
          = ((((h : ℝ)⁻¹ : ℝ) : ℂ) * (h : ℂ)) * (((1 / 2 : ℝ) : ℂ) * (1 : Matrix _ _ ℂ) x y) -
            (((h : ℝ)⁻¹ : ℝ) : ℂ) * (∑ k : Fin h, regOp k R.mat) x y := by
            rw [hhc]; push_cast; ring
        _ = _ := by ring
    rw [← sub_nonneg, hmat]
    have hnn : 0 ≤ (1 / 2 : ℝ) • (1 : HermitianMat d ℂ) - R := sub_nonneg.mpr hR_hi'
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
    have hsum_psd : (∑ k : Fin h, (regHerm k ((1 / 2 : ℝ) • 1 - R)).mat).PosSemidef :=
      Finset.sum_induction _ (fun M : Matrix (Fin h → d) (Fin h → d) ℂ => M.PosSemidef)
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun k _ =>
        HermitianMat.zero_le_iff.mp (regHerm_nonneg k hnn)
    have hsc : ((h : ℝ)⁻¹) • (∑ k : Fin h, (regHerm k ((1 / 2 : ℝ) • 1 - R)).mat) =
        (((h : ℝ)⁻¹ : ℝ) : ℂ) • (∑ k : Fin h, (regHerm k ((1 / 2 : ℝ) • 1 - R)).mat) := by
      ext x y; simp [Complex.real_smul]
    rw [hsc]
    exact hsum_psd.smul (by exact_mod_cast inv_nonneg.mpr hh_pos.le)

/-- **Telescoping displacement bound (`eq:keep-displacement`, `app_keep.tex:177–184`):**
    Weighted telescoping of `keep_step_ineq` with weights `θ^j` using `lem_spread_floor`
    (`v_floor = (1 - 2 / B) * v`) and Bernoulli's inequality `θ^T ≥ 1 - γ / 8 ≥ 7 / 8`. -/
theorem keep_displacement_bound {T B : ℕ} {r γ W v err : ℝ}
    (hT : 1 ≤ T) (hB : 2 ≤ B) (hr : 0 < r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hB_large : 1 + 16 * r * (T : ℝ) / γ ≤ (B : ℝ))
    (hv : 0 ≤ v) (herr : 0 ≤ err)
    (L : Fin (T + 1) → ℝ) (D : Fin T → ℝ)
    (hL0 : L 0 ≤ W)
    (hL_floor : ∀ j : Fin (T + 1), (1 - 2 / (B : ℝ)) * v ≤ L j)
    (hD_nn : ∀ j : Fin T, 0 ≤ D j)
    (hstep : ∀ j : Fin T, (1 - 2 * r / ((B : ℝ) - 1)) * L j.succ + (1 / 2 : ℝ) * D j ≤ L j.castSucc + err) :
    let θ : ℝ := 1 - 2 * r / ((B : ℝ) - 1)
    (7 / 8 : ℝ) ≤ θ ^ T ∧
    (7 / 16 : ℝ) * ∑ j : Fin T, D j ≤ W - (1 - γ / 8) * (1 - 2 / (B : ℝ)) * v + (T : ℝ) * err := by
  intro θ
  have hB1_pos : (0 : ℝ) < (B : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hstep_small : 2 * r / ((B : ℝ) - 1) ≤ γ / (8 * (T : ℝ)) := by
    rw [div_le_div_iff₀ hB1_pos (by positivity)]
    have h1 : 16 * r * (T : ℝ) ≤ γ * ((B : ℝ) - 1) := by
      have := (div_le_iff₀ hγ0).mp (show 16 * r * (T : ℝ) / γ ≤ (B : ℝ) - 1 by linarith)
      linarith
    linarith
  have hθ_nn : 0 ≤ θ := by
    dsimp [θ]
    have h1 : γ / (8 * (T : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      nlinarith
    linarith
  have hθ_le1 : θ ≤ 1 := by
    dsimp [θ]; have : 0 ≤ 2 * r / ((B : ℝ) - 1) := div_nonneg (by positivity) hB1_pos.le; linarith
  -- Bernoulli's inequality: `(1 - x)^T ≥ 1 - T * x` for `0 ≤ x ≤ 1`
  have hbernoulli : ∀ (n : ℕ) {x : ℝ}, 0 ≤ x → x ≤ 1 → 1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
    intro n x hx0 hx1
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have h1x : 0 ≤ 1 - x := by linarith
      have hmul := mul_le_mul_of_nonneg_right ih h1x
      nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)]
  have hθT_ge_γ : 1 - γ / 8 ≤ θ ^ T := by
    have hb := hbernoulli T (x := 2 * r / ((B : ℝ) - 1))
      (div_nonneg (by positivity) hB1_pos.le) (by dsimp [θ] at hθ_nn; linarith)
    have hTx : (T : ℝ) * (2 * r / ((B : ℝ) - 1)) ≤ γ / 8 := by
      have h := mul_le_mul_of_nonneg_left hstep_small hT_pos.le
      calc (T : ℝ) * (2 * r / ((B : ℝ) - 1)) ≤ (T : ℝ) * (γ / (8 * (T : ℝ))) := h
        _ = γ / 8 := by field_simp [hT_pos.ne']
    dsimp [θ]
    linarith
  have hθT_ge_78 : (7 / 8 : ℝ) ≤ θ ^ T := by linarith
  -- Weighted telescoping sum: `θ^T L T + (1/2) ∑_j θ^j D j ≤ L 0 + ∑_j θ^j err`
  have htelescope : ∀ (k : ℕ) (hk : k ≤ T),
      θ ^ k * L ⟨k, by omega⟩ + (1 / 2 : ℝ) * ∑ j : Fin k, θ ^ j.val * D ⟨j.val, by omega⟩ ≤
        L 0 + (k : ℝ) * err := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      let jn : Fin T := ⟨n, by omega⟩
      have hst := mul_le_mul_of_nonneg_left (hstep jn) (pow_nonneg hθ_nn n)
      have hθn_le1 : θ ^ n ≤ 1 := pow_le_one₀ hθ_nn hθ_le1
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, pow_succ', Nat.cast_add, Nat.cast_one]
      have hcast : (⟨n, by omega⟩ : Fin (T + 1)) = jn.castSucc := rfl
      have hsucc : (⟨n + 1, by omega⟩ : Fin (T + 1)) = jn.succ := rfl
      rw [hcast] at hprev
      rw [hsucc]
      nlinarith [hst, hprev, herr, hθn_le1]
  have hfull := htelescope T le_rfl
  have hLT : (1 - 2 / (B : ℝ)) * v ≤ L (Fin.last T) := hL_floor (Fin.last T)
  have h12B_nn : 0 ≤ (1 - 2 / (B : ℝ)) * v := by
    have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hBpos : (0 : ℝ) < (B : ℝ) := by linarith
    have : 2 / (B : ℝ) ≤ 1 := (div_le_one hBpos).mpr hB2
    exact mul_nonneg (by linarith) hv
  have hfloor_term : (1 - γ / 8) * ((1 - 2 / (B : ℝ)) * v) ≤ θ ^ T * L (Fin.last T) := by
    calc (1 - γ / 8) * ((1 - 2 / (B : ℝ)) * v)
        ≤ θ ^ T * ((1 - 2 / (B : ℝ)) * v) := mul_le_mul_of_nonneg_right hθT_ge_γ h12B_nn
      _ ≤ θ ^ T * L (Fin.last T) := mul_le_mul_of_nonneg_left hLT (pow_nonneg hθ_nn T)
  have hsum_D : (7 / 8 : ℝ) * ∑ j : Fin T, D j ≤ ∑ j : Fin T, θ ^ j.val * D j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpow : θ ^ T ≤ θ ^ j.val := pow_le_pow_of_le_one hθ_nn hθ_le1 j.isLt.le
    exact mul_le_mul_of_nonneg_right (hθT_ge_78.trans hpow) (hD_nn j)
  refine ⟨hθT_ge_78, ?_⟩
  have hfin_eq : (⟨T, by omega⟩ : Fin (T + 1)) = Fin.last T := rfl
  rw [hfin_eq] at hfull
  linarith [hfull, hL0, hfloor_term, hsum_D]

/-- **Count-readout risk bound (`eq:count-risk`, `app_keep.tex:205–208`):**
    Combines `keep_displacement_bound`, `keep_split_bound` (`‖e‖ ≤ √M δ`),
    `count_readout_sq_error` (`s_i √r / b_*`), and `beta_neg_quarter_moment`
    (`M b_*^(1/4) 2^(-T)`). -/
theorem count_risk_bound {M T B : ℕ} {r γ W v b_star X δ : ℝ}
    (hT : 1 ≤ T) (hB : 2 ≤ B)
    (hr : 1 ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hδ : 0 ≤ δ)
    (hB_large : 1 + 16 * r * (T : ℝ) / γ ≤ (B : ℝ))
    (hv_nn : 0 ≤ v) (hv_le : v ≤ W)
    (s : Fin M → ℝ)
    -- Step-wise displacement & loss bounds (from `keep_step_ineq` + `lem_spread_floor`)
    (L : Fin (T + 1) → ℝ) (D : Fin T → ℝ)
    (hL0 : L 0 ≤ W)
    (hL_floor : ∀ j : Fin (T + 1), (1 - 2 / (B : ℝ)) * v ≤ L j)
    (hD_nn : ∀ j : Fin T, 0 ≤ D j)
    (hstep : ∀ j : Fin T,
      (1 - 2 * r / ((B : ℝ) - 1)) * L j.succ + (1 / 2 : ℝ) * D j ≤
        L j.castSucc + 4 * (1 + r) * (M : ℝ) ^ 2 * δ)
    -- Final readout risk decomposed into crossing + no-crossing events (from `count_readout_sq_error` + `keep_split_bound`)
    (risk disp_final : ℝ)
    (hdisp_cs : disp_final ≤ (T : ℝ) * ∑ j : Fin T, D j)
    (hrisk_decomp : risk ≤ 2 * disp_final + 2 * (M : ℝ) * δ ^ 2 +
      (Real.sqrt r / b_star) * (∑ i : Fin M, s i) +
      (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ T)
    -- Tail budgets for `T = ⌈c log X⌉` (`δ = 256^(-T)`)
    (htail_budget : 5 * (T : ℝ) ^ 2 * (4 * (1 + r) * (M : ℝ) ^ 2 * δ) +
      2 * (M : ℝ) * δ ^ 2 + (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ T ≤ 1 / (2 * X)) :
    risk ≤ 5 * (T : ℝ) * (W - v + γ * W) +
      (Real.sqrt r / b_star) * (∑ i : Fin M, s i) + 1 / (2 * X) := by
  have hr_pos : 0 < r := by linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have h2B_le : 2 / (B : ℝ) ≤ γ / 8 := by
    rw [div_le_div_iff₀ hBpos (by norm_num : (0 : ℝ) < 8)]
    have h1 : 16 * r * (T : ℝ) ≤ (B : ℝ) * γ :=
      (div_le_iff₀ hγ0).mp (show 16 * r * (T : ℝ) / γ ≤ (B : ℝ) by linarith)
    nlinarith
  have herr_nn : 0 ≤ 4 * (1 + r) * (M : ℝ) ^ 2 * δ := by positivity
  have hdisp := (keep_displacement_bound hT hB hr_pos hγ0 hγ1 hB_large hv_nn herr_nn
    L D hL0 hL_floor hD_nn hstep).2
  have hprod_ge : 1 - γ / 4 ≤ (1 - γ / 8) * (1 - 2 / (B : ℝ)) := by
    have h2B_nn : 0 ≤ 2 / (B : ℝ) := by positivity
    nlinarith [mul_nonneg (show 0 ≤ γ / 8 by linarith) h2B_nn]
  have hW_step : W - (1 - γ / 8) * (1 - 2 / (B : ℝ)) * v ≤ W - v + (γ / 4) * W := by
    have h1 : (1 - γ / 4) * v ≤ (1 - γ / 8) * (1 - 2 / (B : ℝ)) * v :=
      mul_le_mul_of_nonneg_right hprod_ge hv_nn
    have h2 : (γ / 4) * v ≤ (γ / 4) * W := mul_le_mul_of_nonneg_left hv_le (by linarith)
    linarith
  have hsumD_le : ∑ j : Fin T, D j ≤
      (16 / 7 : ℝ) * (W - v + (γ / 4) * W) + (16 / 7 : ℝ) * (T : ℝ) * (4 * (1 + r) * (M : ℝ) ^ 2 * δ) := by
    linarith
  have hdisp2 : 2 * disp_final ≤
      5 * (T : ℝ) * (W - v + γ * W) +
        5 * (T : ℝ) ^ 2 * (4 * (1 + r) * (M : ℝ) ^ 2 * δ) := by
    have hmul := mul_le_mul_of_nonneg_left hsumD_le (show (0 : ℝ) ≤ 2 * (T : ℝ) by linarith)
    have hW_nn : 0 ≤ W := hv_nn.trans hv_le
    have hWv_nn : 0 ≤ W - v := sub_nonneg.mpr hv_le
    have hγW_nn : 0 ≤ γ * W := mul_nonneg hγ0.le hW_nn
    have hT2_err : 0 ≤ (T : ℝ) ^ 2 * (4 * (1 + r) * (M : ℝ) ^ 2 * δ) := by positivity
    nlinarith [hdisp_cs, hmul, mul_nonneg hT_pos.le hWv_nn, mul_nonneg hT_pos.le hγW_nn, hT2_err]
  linarith [hrisk_decomp, hdisp2, htail_budget]


end WUP.WeakMeasurement
