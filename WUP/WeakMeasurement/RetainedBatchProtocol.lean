import WUP.WeakMeasurement.RetainedBatchCore
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Retained-Batch Weak Measurement Protocol (`WUP.WeakMeasurement.RetainedBatchProtocol`)

Concrete `T`-step retained-batch weak-measurement quantum protocol (`eq:keep-pulse`,
`app_keep.tex:42–53`), iterated box integrability (`BoxInt`), two-pulse occupation tail
bound, Heisenberg commutator/counter-block reductions, `keepCountPOVM`, `retainedBatchRisk`,
measurability (`keep_measurability`), and uniform bounds (`keep_uniform_bounds`).
-/

noncomputable section

namespace WUP.WeakMeasurement

open BigOperators Matrix MeasureTheory Set WUP.Foundations
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

/-! ### 3.1 Iterated Box Integrability (`BoxInt`) & Two-Pulse Occupation Bound -/

/-- Iterated interval-integrability predicate for `avgBox n` over `(0, 1]^n`. -/
def BoxInt : (n : ℕ) → ((Fin n → ℝ) → ℝ) → Prop
  | 0, _ => True
  | n + 1, f =>
      (∀ u : Fin n → ℝ, (∀ j, u j ∈ Ioc (0 : ℝ) 1) →
        IntervalIntegrable (fun x => f (Fin.snoc u x)) volume 0 1) ∧
      BoxInt n (fun u => ∫ x in (0 : ℝ)..1, f (Fin.snoc u x))

lemma boxInt_const (n : ℕ) (c : ℝ) : BoxInt n (fun _ => c) := by
  induction n with
  | zero => trivial
  | succ k ih =>
    refine ⟨fun _ _ => intervalIntegrable_const, ?_⟩
    simpa [intervalIntegral.integral_const] using ih

lemma boxInt_const_mul {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ} (hf : BoxInt n f) :
    BoxInt n (fun u => c * f u) := by
  induction n with
  | zero => trivial
  | succ k ih =>
    refine ⟨fun u hu => (hf.1 u hu).const_mul c, ?_⟩
    have hfun : (fun u : Fin k → ℝ => ∫ x in (0 : ℝ)..1, c * f (Fin.snoc u x)) =
        fun u => c * ∫ x in (0 : ℝ)..1, f (Fin.snoc u x) := by
      funext u; exact intervalIntegral.integral_const_mul c _
    rw [hfun]
    exact ih hf.2

lemma boxInt_congr_Ioc {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : BoxInt n f)
    (hfg : ∀ u : Fin n → ℝ, (∀ j, u j ∈ Ioc (0 : ℝ) 1) → f u = g u) :
    BoxInt n g := by
  induction n with
  | zero => trivial
  | succ k ih =>
    have hae : ∀ u : Fin k → ℝ, (∀ j, u j ∈ Ioc (0 : ℝ) 1) →
        ∀ x ∈ uIoc (0 : ℝ) 1, f (Fin.snoc u x) = g (Fin.snoc u x) := by
      intro u hu x hx
      rw [uIoc_of_le zero_le_one] at hx
      refine hfg (Fin.snoc u x) fun j => ?_
      refine Fin.lastCases ?_ (fun a => ?_) j
      · simpa using hx
      · simpa using hu a
    refine ⟨fun u hu => (hf.1 u hu).congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc (hae u hu)), ?_⟩
    refine ih hf.2 fun u hu => ?_
    exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => hae u hu x hx)

lemma boxInt_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : BoxInt n f) (hg : BoxInt n g) :
    BoxInt n (fun u => f u + g u) := by
  induction n with
  | zero => trivial
  | succ k ih =>
    refine ⟨fun u hu => (hf.1 u hu).add (hg.1 u hu), ?_⟩
    refine boxInt_congr_Ioc (ih hf.2 hg.2) fun u hu => ?_
    exact (intervalIntegral.integral_add (hf.1 u hu) (hg.1 u hu)).symm

lemma boxInt_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℝ) → ℝ)
    (hf : ∀ i ∈ s, BoxInt n (f i)) :
    BoxInt n (fun u => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boxInt_const n 0
  | insert a t ha ih =>
    have hfun : (fun u => ∑ i ∈ insert a t, f i u) = fun u => f a u + ∑ i ∈ t, f i u := by
      funext u; exact Finset.sum_insert ha
    rw [hfun]
    exact boxInt_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma boxInt_of_measurable_bounded {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ u : Fin n → ℝ, (∀ j, u j ∈ Ioc (0 : ℝ) 1) → ‖f u‖ ≤ C) :
    BoxInt n f := by
  induction n generalizing C with
  | zero => trivial
  | succ k ih =>
    have hsnoc_cont : Continuous (fun p : (Fin k → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2) := by
      refine continuous_pi fun j => ?_
      refine Fin.lastCases ?_ (fun a => ?_) j
      · simpa using continuous_snd
      · simp only [Fin.snoc_castSucc]; exact (continuous_apply a).comp continuous_fst
    have hsnoc_single : ∀ u : Fin k → ℝ,
        Continuous (fun x : ℝ => Fin.snoc (α := fun _ => ℝ) u x) := fun u =>
      hsnoc_cont.comp (continuous_const.prodMk continuous_id)
    have hint1 : ∀ u : Fin k → ℝ, (∀ j, u j ∈ Ioc (0 : ℝ) 1) →
        IntervalIntegrable (fun x => f (Fin.snoc u x)) volume 0 1 := by
      intro u hu
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have hmeas : AEStronglyMeasurable (fun x => f (Fin.snoc u x)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
        (hf.comp (hsnoc_single u).measurable).aestronglyMeasurable
      have hconst_int : Integrable (fun _ : ℝ => C) (volume.restrict (Ioc (0 : ℝ) 1)) :=
        integrable_const C
      refine hconst_int.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      refine hbd (Fin.snoc u x) fun j => ?_
      refine Fin.lastCases ?_ (fun a => ?_) j
      · simpa using hx
      · simpa using hu a
    refine ⟨hint1, ?_⟩
    have hmeas_g : Measurable (fun u : Fin k → ℝ => ∫ x in (0 : ℝ)..1, f (Fin.snoc u x)) := by
      have heq : (fun u : Fin k → ℝ => ∫ x in (0 : ℝ)..1, f (Fin.snoc u x)) =
          fun u => ∫ x, f (Fin.snoc u x) ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
        funext u; exact intervalIntegral.integral_of_le zero_le_one
      rw [heq]
      have hprod_sm : StronglyMeasurable
          (fun p : (Fin k → ℝ) × ℝ => f (Fin.snoc p.1 p.2)) :=
        (hf.comp hsnoc_cont.measurable).stronglyMeasurable
      exact (MeasureTheory.StronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioc (0 : ℝ) 1)) hprod_sm).measurable
    refine ih hmeas_g hC fun u hu => ?_
    calc ‖∫ x in (0 : ℝ)..1, f (Fin.snoc u x)‖
        ≤ ∫ x in (0 : ℝ)..1, ‖f (Fin.snoc u x)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _x in (0 : ℝ)..1, C := by
          rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
          refine MeasureTheory.integral_mono_ae (hint1 u hu).norm.1 (integrable_const C) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          refine hbd (Fin.snoc u x) fun j => ?_
          refine Fin.lastCases ?_ (fun a => ?_) j
          · simpa using hx
          · simpa using hu a
      _ = C := by simp [intervalIntegral.integral_const]

lemma avgBox_congr_Ioc {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hfg : ∀ u : Fin n → ℝ, (∀ j, u j ∈ Ioc (0 : ℝ) 1) → f u = g u) :
    avgBox n f = avgBox n g := by
  induction n with
  | zero => exact hfg Fin.elim0 (fun j => j.elim0)
  | succ k ih =>
    simp only [avgBox]
    refine ih fun u hu => ?_
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    refine hfg (Fin.snoc u x) fun j => ?_
    refine Fin.lastCases ?_ (fun a => ?_) j
    · simpa using hx
    · simpa using hu a

lemma avgBox_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : BoxInt n f) (hg : BoxInt n g) :
    avgBox n (fun u => f u + g u) = avgBox n f + avgBox n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [avgBox]
    rw [avgBox_congr_Ioc (g := fun u => (∫ x in (0 : ℝ)..1, f (Fin.snoc u x)) +
        (∫ x in (0 : ℝ)..1, g (Fin.snoc u x))) (fun u hu =>
          intervalIntegral.integral_add (hf.1 u hu) (hg.1 u hu))]
    exact ih hf.2 hg.2

lemma avgBox_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℝ) → ℝ)
    (hf : ∀ i ∈ s, BoxInt n (f i)) :
    avgBox n (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, avgBox n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avgBox_const]
  | insert a t ha ih =>
    have hfun : (fun u => ∑ i ∈ insert a t, f i u) = fun u => f a u + ∑ i ∈ t, f i u := by
      funext u; exact Finset.sum_insert ha
    rw [hfun, avgBox_add (hf a (Finset.mem_insert_self a t))
      (boxInt_finset_sum t f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

lemma avgBox_mono_Ioc {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : BoxInt n f) (hg : BoxInt n g)
    (hfg : ∀ u : Fin n → ℝ, (∀ j, u j ∈ Ioc (0 : ℝ) 1) → f u ≤ g u) :
    avgBox n f ≤ avgBox n g := by
  induction n with
  | zero => exact hfg Fin.elim0 (fun j => j.elim0)
  | succ k ih =>
    simp only [avgBox]
    refine ih hf.2 hg.2 fun u hu => ?_
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.integral_mono_ae (hf.1 u hu).1 (hg.1 u hu).1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    refine hfg (Fin.snoc u x) fun j => ?_
    refine Fin.lastCases ?_ (fun a => ?_) j
    · simpa using hx
    · simpa using hu a

lemma avgBox_prefix_eq {T : ℕ} : ∀ (k : ℕ) (hk : k ≤ T)
    (f : (Fin T → ℝ) → ℝ) (g : (Fin k → ℝ) → ℝ),
    (∀ u : Fin T → ℝ, (∀ j, u j ∈ Ioc (0 : ℝ) 1) →
      f u = g (fun a : Fin k => u ⟨a.val, by omega⟩)) →
    avgBox T f = avgBox k g := by
  induction T with
  | zero =>
    intro k hk f g hdep
    have hk0 : k = 0 := by omega
    subst hk0
    exact avgBox_congr_Ioc fun u hu => by
      simpa using hdep u hu
  | succ n ih =>
    intro k hk f g hdep
    by_cases hkn : k = n + 1
    · subst hkn
      exact avgBox_congr_Ioc fun u hu => by
        simpa using hdep u hu
    · have hk_le : k ≤ n := by omega
      simp only [avgBox]
      refine ih k hk_le _ g fun u hu => ?_
      have hcongr : ∀ x ∈ uIoc (0 : ℝ) 1,
          f (Fin.snoc u x) = g (fun a : Fin k => u ⟨a.val, by omega⟩) := by
        intro x hx
        rw [uIoc_of_le zero_le_one] at hx
        have hu' : ∀ j : Fin (n + 1), Fin.snoc (α := fun _ => ℝ) u x j ∈ Ioc (0 : ℝ) 1 := by
          intro j
          refine Fin.lastCases ?_ (fun a => ?_) j
          · simpa using hx
          · simpa using hu a
        rw [hdep (Fin.snoc u x) hu']
        congr 1; funext a
        have hlt : a.val < n := by omega
        have heq : (⟨a.val, by omega⟩ : Fin (n + 1)) = (⟨a.val, hlt⟩ : Fin n).castSucc := rfl
        rw [heq, Fin.snoc_castSucc]
      rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hcongr)]
      simp [intervalIntegral.integral_const]

lemma boxInt_betaFinal_neg_quarter (T : ℕ) :
    BoxInt T (fun u => (betaFinal T u) ^ (-(1 / 4 : ℝ))) := by
  have hprod_int : ∀ (n : ℕ),
      BoxInt n (fun u => ∏ j : Fin n, ((1 / 8 : ℝ) * (u j) ^ (-(1 / 2 : ℝ)))) := by
    intro n
    induction n with
    | zero => trivial
    | succ k ih =>
      have h1d : IntervalIntegrable (fun x : ℝ => (1 / 8 : ℝ) * x ^ (-(1 / 2 : ℝ))) volume 0 1 :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul _
      have hfac : ∀ (u : Fin k → ℝ) (x : ℝ),
          (∏ j : Fin (k + 1), ((1 / 8 : ℝ) * (Fin.snoc (α := fun _ => ℝ) u x j) ^ (-(1 / 2 : ℝ)))) =
          (∏ j : Fin k, ((1 / 8 : ℝ) * (u j) ^ (-(1 / 2 : ℝ)))) * ((1 / 8 : ℝ) * x ^ (-(1 / 2 : ℝ))) := by
        intro u x
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      refine ⟨fun u _ => by simp_rw [hfac]; exact h1d.const_mul _, ?_⟩
      have hfun : (fun u : Fin k → ℝ =>
          ∫ x in (0 : ℝ)..1, ∏ j : Fin (k + 1),
            ((1 / 8 : ℝ) * (Fin.snoc (α := fun _ => ℝ) u x j) ^ (-(1 / 2 : ℝ)))) =
          fun u => (∫ x in (0 : ℝ)..1, (1 / 8 : ℝ) * x ^ (-(1 / 2 : ℝ))) *
            ∏ j : Fin k, ((1 / 8 : ℝ) * (u j) ^ (-(1 / 2 : ℝ))) := by
        funext u
        simp_rw [hfac, intervalIntegral.integral_const_mul, mul_comm]
      rw [hfun]
      exact boxInt_const_mul _ ih
  refine boxInt_congr_Ioc (boxInt_const_mul ((2 : ℝ) ^ T) (hprod_int T)) fun u hu => ?_
  have hu_pos : ∀ j : Fin T, 0 < u j := fun j => (hu j).1
  symm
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
      rw [h8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]; norm_num
    have hu2 : (u j ^ 2) ^ (-(1 / 4 : ℝ)) = u j ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (u j) 2, ← Real.rpow_mul (hu_pos j).le]; norm_num
    rw [h4096, hu2]
  rw [h16, hprod_rpow]

open scoped Matrix.Norms.L2Operator in
/-- Duhamel occupation step for an arbitrary initial vector `ψ` (without requiring `ψ`
    to start at level `0`). Used for the second pulse touching a retained counter. -/
theorem occupation_duhamel_step_general {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (level : d → ℕ) (ψ : EuclideanSpace ℂ d)
    (hH_tridiag : ∀ x y : d, level x + 1 < level y ∨ level y + 1 < level x → H.mat x y = 0)
    {m : ℕ} (hm : 1 ≤ m) {a t : ℝ} (_ha : 0 ≤ a) (ht : 0 ≤ t)
    (hblock : ‖projEq level m * H.mat * projEq level (m - 1)‖ ≤ a * Real.sqrt m) :
    occNorm level m (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ) ≤
      occNorm level m ψ +
        a * Real.sqrt m *
          ∫ s in (0 : ℝ)..t, occNorm level (m - 1) (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ) := by
  let P : Matrix d d ℂ := projGe level m
  let Q : Matrix d d ℂ := projEq level m
  let R : Matrix d d ℂ := projEq level (m - 1)
  let Pprev : Matrix d d ℂ := projGe level (m - 1)
  let Hge : HermitianMat d ℂ := ⟨P * H.mat * P, by
    show (P * H.mat * P)ᴴ = P * H.mat * P
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      projGe_hermitian, H.H, Matrix.mul_assoc]⟩
  have hsource : P * H.mat - Hge.mat * P = (Q * H.mat * R) * Pprev := by
    ext x y
    simp only [P, Q, R, Pprev, Hge, projGe, projEq, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    by_cases hx : m ≤ level x
    · by_cases hy : m ≤ level y
      · have hne : ¬ (level y = m - 1) := by omega
        simp [hx, hy, hne]
      · simp only [hx, hy, ↓reduceIte, one_mul, mul_zero, sub_zero]
        by_cases hxm : level x = m
        · by_cases hym : level y = m - 1
          · simp [hxm, hym]
          · have hfar : level y + 1 < level x := by omega
            have h0 : H.mat x y = 0 := hH_tridiag x y (Or.inr hfar)
            simp only [hxm, hym, ↓reduceIte, mul_zero, zero_mul]
            exact h0
        · have hfar : level y + 1 < level x := by omega
          have h0 : H.mat x y = 0 := hH_tridiag x y (Or.inr hfar)
          simp only [hxm, ↓reduceIte, zero_mul]
          exact h0
    · have hxm : ¬ (level x = m) := by omega
      simp [hx, hxm]
  let φ : ℝ → EuclideanSpace ℂ d := fun s =>
    WithLp.toLp 2 (((unitaryEvol Hge s)ᴴ * P * unitaryEvol H s) *ᵥ ψ.ofLp)
  let φ' : ℝ → EuclideanSpace ℂ d := fun s =>
    WithLp.toLp 2 (((-Complex.I) • ((unitaryEvol Hge s)ᴴ * ((Q * H.mat * R) * Pprev) * unitaryEvol H s)) *ᵥ ψ.ofLp)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := by
    intro s
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
    let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
    let applyΨ_lin : Matrix d d ℂ →ₗ[ℝ] EuclideanSpace ℂ d :=
      { toFun := fun M => WithLp.toLp 2 (M *ᵥ ψ.ofLp)
        map_add' := fun M₁ M₂ => by ext x; simp [Matrix.add_mulVec]
        map_smul' := fun r M => by ext x; simp [Matrix.smul_mulVec, Complex.real_smul] }
    let applyΨ : Matrix d d ℂ →L[ℝ] EuclideanSpace ℂ d := applyΨ_lin.toContinuousLinearMap
    have h1 := (hasDerivAt_unitaryEvol_conjTranspose Hge s).mul_const P
    have h2 := hasDerivAt_unitaryEvol H s
    have hM := (h1.mul h2).congr_deriv (by
      have halg : (unitaryEvol Hge s)ᴴ * (Complex.I • Hge.mat) * P * unitaryEvol H s +
          (unitaryEvol Hge s)ᴴ * P * (((-Complex.I) • H.mat) * unitaryEvol H s) =
          (-Complex.I) • ((unitaryEvol Hge s)ᴴ * (P * H.mat - Hge.mat * P) * unitaryEvol H s) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          neg_smul, Matrix.neg_mul, Matrix.mul_neg, smul_sub, Matrix.mul_assoc]
        abel
      rw [halg, hsource])
    exact applyΨ.hasFDerivAt.comp_hasDerivAt s hM
  have hcont_mulVec : ∀ {g : ℝ → Matrix d d ℂ}, Continuous g →
      Continuous (fun s : ℝ => WithLp.toLp 2 (g s *ᵥ ψ.ofLp)) := by
    intro g hg
    refine (PiLp.continuous_toLp 2 (fun _ : d => ℂ)).comp (continuous_pi fun x => ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun y _ =>
      ((continuous_apply y).comp ((continuous_apply x).comp hg)).mul continuous_const
  have hφ'_cont : Continuous φ' := by
    have hc1 : Continuous (fun s : ℝ => (unitaryEvol Hge s)ᴴ) := by
      simp_rw [unitaryEvol_conjTranspose]
      exact (continuous_unitaryEvol Hge).comp continuous_neg
    exact hcont_mulVec ((continuous_const_smul (-Complex.I)).comp
      ((hc1.mul continuous_const).mul (continuous_unitaryEvol H)))
  have hφ0_norm : ‖φ 0‖ = occNorm level m ψ := by
    have h0 : φ 0 = Matrix.toEuclideanCLM (𝕜 := ℂ) P ψ := by
      ext x
      simp [φ, unitaryEvol_zero, Matrix.ofLp_toEuclideanCLM]
    rw [h0]; rfl
  have hφt_norm : ‖φ t‖ = occNorm level m (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ) := by
    have ht_eq : φ t = Matrix.toEuclideanCLM (𝕜 := ℂ) ((unitaryEvol Hge t)ᴴ * P * unitaryEvol H t) ψ := by
      ext x; simp [φ, Matrix.ofLp_toEuclideanCLM, Matrix.mul_assoc]
    rw [ht_eq]
    dsimp [occNorm]
    rw [Matrix.mul_assoc, toEuclideanCLM_mul, toEuclideanCLM_mul]
    have hU : (unitaryEvol Hge t)ᴴ ∈ Matrix.unitaryGroup d ℂ := by
      rw [unitaryEvol_conjTranspose]; exact unitaryEvol_unitary Hge (-t)
    exact norm_toEuclideanCLM_unitary hU _
  have hφ'_bound : ∀ s : ℝ,
      ‖φ' s‖ ≤ a * Real.sqrt m *
        occNorm level (m - 1) (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ) := by
    intro s
    have hrew : φ' s = (-Complex.I) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol Hge s)ᴴ
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * R)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) Pprev (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ))) := by
      rw [← toEuclideanCLM_mul, ← toEuclideanCLM_mul, ← toEuclideanCLM_mul]
      ext x
      simp only [φ', WithLp.ofLp_smul, Pi.smul_apply, Matrix.ofLp_toEuclideanCLM,
        Matrix.smul_mulVec, Matrix.mul_assoc]
    rw [hrew, norm_smul, norm_neg, Complex.norm_I, one_mul]
    have hU : (unitaryEvol Hge s)ᴴ ∈ Matrix.unitaryGroup d ℂ := by
      rw [unitaryEvol_conjTranspose]; exact unitaryEvol_unitary Hge (-s)
    rw [norm_toEuclideanCLM_unitary hU]
    have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * R))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) Pprev (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ))
    rw [Matrix.l2_opNorm_toEuclideanCLM] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right hblock (norm_nonneg _))
  have hocc_cont : Continuous (fun s : ℝ =>
      occNorm level (m - 1) (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ)) := by
    have hfun : (fun s : ℝ => occNorm level (m - 1) (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ)) =
        fun s => ‖WithLp.toLp 2 ((Pprev * unitaryEvol H s) *ᵥ ψ.ofLp)‖ := by
      funext s; unfold occNorm; rw [← toEuclideanCLM_mul]; rfl
    rw [hfun]
    exact (hcont_mulVec (continuous_const.mul (continuous_unitaryEvol H))).norm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hφ_deriv s) (hφ'_cont.intervalIntegrable 0 t)
  have hφt_eq : φ t = φ 0 + ∫ s in (0 : ℝ)..t, φ' s := by
    rw [hftc]; abel
  calc occNorm level m (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ)
      = ‖φ t‖ := hφt_norm.symm
    _ = ‖φ 0 + ∫ s in (0 : ℝ)..t, φ' s‖ := by rw [hφt_eq]
    _ ≤ ‖φ 0‖ + ‖∫ s in (0 : ℝ)..t, φ' s‖ := norm_add_le _ _
    _ ≤ occNorm level m ψ + ∫ s in (0 : ℝ)..t, ‖φ' s‖ := by
        rw [hφ0_norm]
        exact add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht)
    _ ≤ occNorm level m ψ + ∫ s in (0 : ℝ)..t, a * Real.sqrt m *
          occNorm level (m - 1) (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ) :=
        add_le_add le_rfl (intervalIntegral.integral_mono_on ht (hφ'_cont.norm.intervalIntegrable 0 t)
          ((continuous_const.mul hocc_cont).intervalIntegrable 0 t)
          (fun s _ => hφ'_bound s))
    _ = occNorm level m ψ + a * Real.sqrt m *
          ∫ s in (0 : ℝ)..t, occNorm level (m - 1) (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ) := by
        rw [intervalIntegral.integral_const_mul]

open scoped Matrix.Norms.L2Operator in
/-- **Two-pulse occupation bound (`app_keep.tex:69–77`):**
    Under two successive tridiagonal pulses `H₁` (for time `t₁ ≥ 0`) and `H₂` (for time `t₂ ≥ 0`),
    each with `(m - 1) → m` transition block norm `≤ a √m`, a state starting at level `0` satisfies
    `D_m(U₂(t₂) U₁(t₁) ψ) ≤ (a (t₁ + t₂))^m / √(m!)`. -/
theorem two_pulse_occupation {d : Type} [Fintype d] [DecidableEq d]
    (H₁ H₂ : HermitianMat d ℂ) (level : d → ℕ) (ψ : EuclideanSpace ℂ d)
    (hψ_norm : ‖ψ‖ ≤ 1)
    (hψ_zero : ∀ x : d, level x ≠ 0 → ψ.ofLp x = 0)
    (hH₁_tridiag : ∀ x y : d, level x + 1 < level y ∨ level y + 1 < level x → H₁.mat x y = 0)
    (hH₂_tridiag : ∀ x y : d, level x + 1 < level y ∨ level y + 1 < level x → H₂.mat x y = 0)
    {a : ℝ} (ha : 0 ≤ a)
    (hH₁_block : ∀ m : ℕ, 1 ≤ m → ‖projEq level m * H₁.mat * projEq level (m - 1)‖ ≤ a * Real.sqrt m)
    (hH₂_block : ∀ m : ℕ, 1 ≤ m → ‖projEq level m * H₂.mat * projEq level (m - 1)‖ ≤ a * Real.sqrt m)
    (m : ℕ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    occNorm level m
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H₂ t₂)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H₁ t₁) ψ)) ≤
      (a * (t₁ + t₂)) ^ m / Real.sqrt (Nat.factorial m) := by
  let ψ₁ : EuclideanSpace ℂ d := Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H₁ t₁) ψ
  induction m generalizing t₂ with
  | zero =>
    unfold occNorm
    rw [projGe_zero]
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix d d ℂ)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H₂ t₂) ψ₁) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H₂ t₂) ψ₁ := by
      ext x; simp [Matrix.ofLp_toEuclideanCLM]
    rw [h1, norm_toEuclideanCLM_unitary (unitaryEvol_unitary H₂ t₂),
      norm_toEuclideanCLM_unitary (unitaryEvol_unitary H₁ t₁)]
    simpa using hψ_norm
  | succ k ih =>
    have hstep := occupation_duhamel_step_general H₂ level ψ₁ hH₂_tridiag (Nat.succ_pos k) ha ht₂
      (hH₂_block (k + 1) (Nat.succ_pos k))
    have hψ₁_bd := lem_occupation H₁ level ψ hψ_norm hψ_zero hH₁_tridiag ha hH₁_block (k + 1) ht₁
    have hcont_occ : Continuous (fun s : ℝ =>
        occNorm level k (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H₂ s) ψ₁)) := by
      have hfun : (fun s : ℝ => occNorm level k (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H₂ s) ψ₁)) =
          fun s => ‖WithLp.toLp 2 ((projGe level k * unitaryEvol H₂ s) *ᵥ ψ₁.ofLp)‖ := by
        funext s; unfold occNorm; rw [← toEuclideanCLM_mul]; rfl
      rw [hfun]
      refine ((PiLp.continuous_toLp 2 (fun _ : d => ℂ)).comp (continuous_pi fun x => ?_)).norm
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      exact continuous_finsetSum _ fun y _ =>
        (continuous_finsetSum _ fun z _ => continuous_const.mul
          ((continuous_apply y).comp ((continuous_apply z).comp (continuous_unitaryEvol H₂)))).mul continuous_const
    have hcont_rhs : Continuous (fun s : ℝ => (a * (t₁ + s)) ^ k / Real.sqrt (Nat.factorial k)) :=
      ((continuous_const.mul (continuous_const.add continuous_id)).pow k).div_const _
    have hint_le : ∫ s in (0 : ℝ)..t₂,
          occNorm level k (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H₂ s) ψ₁) ≤
        ∫ s in (0 : ℝ)..t₂, (a * (t₁ + s)) ^ k / Real.sqrt (Nat.factorial k) :=
      intervalIntegral.integral_mono_on ht₂ (hcont_occ.intervalIntegrable 0 t₂)
        (hcont_rhs.intervalIntegrable 0 t₂) (fun s hs => ih hs.1)
    have hint_eval : ∫ s in (0 : ℝ)..t₂, (a * (t₁ + s)) ^ k / Real.sqrt (Nat.factorial k) =
        (a ^ k / Real.sqrt (Nat.factorial k)) *
          (((t₁ + t₂) ^ (k + 1) - t₁ ^ (k + 1)) / ((k + 1 : ℕ) : ℝ)) := by
      have hrew : (fun s : ℝ => (a * (t₁ + s)) ^ k / Real.sqrt (Nat.factorial k)) =
          fun s => (a ^ k / Real.sqrt (Nat.factorial k)) * (t₁ + s) ^ k := by
        funext s; rw [mul_pow]; ring
      rw [hrew, intervalIntegral.integral_const_mul]
      congr 1
      have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ => (t₁ + r) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
          ((t₁ + s) ^ k) s := by
        intro s
        have h1 : HasDerivAt (fun r : ℝ => t₁ + r) 1 s := (hasDerivAt_id s).const_add t₁
        have h2 := h1.pow (k + 1)
        have h3 := h2.div_const ((k + 1 : ℕ) : ℝ)
        refine h3.congr_deriv ?_
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel]; field_simp [hne]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hd s) (((continuous_const.add continuous_id).pow k).intervalIntegrable 0 t₂)
      simpa [sub_div] using hftc
    have hcoeff : a * Real.sqrt ((k + 1 : ℕ) : ℝ) *
        ((a ^ k / Real.sqrt (Nat.factorial k)) *
          (((t₁ + t₂) ^ (k + 1) - t₁ ^ (k + 1)) / ((k + 1 : ℕ) : ℝ))) =
        (a * (t₁ + t₂)) ^ (k + 1) / Real.sqrt (Nat.factorial (k + 1)) -
          (a * t₁) ^ (k + 1) / Real.sqrt (Nat.factorial (k + 1)) := by
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hsqrt_k1_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
      have hfact_eq : Real.sqrt (Nat.factorial (k + 1) : ℝ) =
          Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
      have hfact_k_pos : 0 < Real.sqrt (Nat.factorial k : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos k)
      have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) :=
        Real.mul_self_sqrt hk1_pos.le
      rw [hfact_eq, mul_pow, mul_pow, pow_succ' a k]
      field_simp [hk1_pos.ne', hsqrt_k1_pos.ne', hfact_k_pos.ne']
      rw [sq, hsq]; ring
    have hmul := mul_le_mul_of_nonneg_left hint_le (mul_nonneg ha (Real.sqrt_nonneg ((k + 1 : ℕ) : ℝ)))
    rw [hint_eval, hcoeff] at hmul
    change occNorm level (k + 1) (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H₂ t₂) ψ₁) ≤
        occNorm level (k + 1) ψ₁ + a * Real.sqrt ((k + 1 : ℕ) : ℝ) *
          ∫ s in (0 : ℝ)..t₂, occNorm level k (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H₂ s) ψ₁) at hstep
    linarith [hstep, hψ₁_bd, hmul]

/-- Pure algebraic tail bound extracting `(m + 1) * val ≤ (1 / 256)^T` from
    `val ≤ (2 b_* √r)^m / √(m!)` for `m ≥ 64 r b_*^2` and `m ≥ 16 T` (`T ≥ 1`). -/
lemma occNorm_tail_of_factorial_bound {val r b_star : ℝ} {m T : ℕ}
    (hr : 0 < r) (hb : 0 < b_star) (hT : 1 ≤ T)
    (hm_rb : (64 : ℝ) * r * b_star ^ 2 ≤ (m : ℝ))
    (hm_T : 16 * T ≤ m)
    (hval : val ≤ (2 * (b_star * Real.sqrt r)) ^ m / Real.sqrt (Nat.factorial m : ℝ)) :
    (m + 1 : ℝ) * val ≤ (1 / 256 : ℝ) ^ T := by
  set a : ℝ := b_star * Real.sqrt r
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (0 : ℝ) < 64 * r * b_star ^ 2 := by positivity
    linarith
  have hfact_ge := nat_factorial_ge_div_exp_pow m
  have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have ha2 : (2 * a) ^ 2 = 4 * r * b_star ^ 2 := by
    dsimp [a]; rw [mul_pow, mul_pow, Real.sq_sqrt hr.le]; ring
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
    have hpow : (Real.exp (1 / 3 : ℝ)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h2 3
    linarith [show (3 / 2 : ℝ) ^ 3 = 27 / 8 by norm_num]
  have hratio : (2 * a) ^ 2 * Real.exp 1 / (m : ℝ) ≤ 1 / 4 := by
    rw [ha2, div_le_iff₀ hm_pos]
    have h1 : 4 * r * b_star ^ 2 * Real.exp 1 ≤ 4 * r * b_star ^ 2 * 4 :=
      mul_le_mul_of_nonneg_left hexp_lt4.le (by positivity)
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
  have hval_le : val ≤ (1 / 2 : ℝ) ^ m := hval.trans h2m
  have hnat_bound : m + 1 ≤ 2 ^ (m - 8 * T) := by
    set k : ℕ := m - 8 * T
    have hk3 : 3 ≤ k := by omega
    exact (show m + 1 ≤ 2 * k + 1 by omega).trans (two_mul_add_one_le_two_pow hk3)
  have hreal_bound : (m + 1 : ℝ) * (1 / 2 : ℝ) ^ m ≤ (1 / 256 : ℝ) ^ T := by
    have hsplit : m = (m - 8 * T) + 8 * T := by omega
    have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 8 * T) * (256 : ℝ) ^ T := by
      conv_lhs => rw [hsplit]
      rw [pow_add, pow_mul]; norm_num
    have hm1_le : (m + 1 : ℝ) ≤ (2 : ℝ) ^ (m - 8 * T) := by exact_mod_cast hnat_bound
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h256_pos : (0 : ℝ) < (256 : ℝ) ^ T := by positivity
    rw [_root_.one_div_pow, _root_.one_div_pow, mul_one_div, div_le_iff₀ h2m_pos,
      hpow, mul_comm ((2 : ℝ) ^ (m - 8 * T)), ← mul_assoc, one_div_mul_cancel h256_pos.ne', one_mul]
    exact hm1_le
  exact (mul_le_mul_of_nonneg_left hval_le (by positivity)).trans hreal_bound

/-! ### 3.2 Multi-Counter Tensor Algebra, Block-Diagonal Evolution & Concrete Protocol (`eq:keep-pulse`) -/

/-- Counter register index space: `T` layers of `M` truncated bosonic counters on `Fin (N + 1)`. -/
abbrev KeepCnt (T M N : ℕ) := (Fin T × Fin M) → Fin (N + 1)

/-- Full Hilbert-space basis of the retained-batch protocol: `B` data registers plus
    `T × M` truncated bosonic counters. -/
abbrev KeepSpace (B M T N : ℕ) (d_reg : Type) := (Fin B → d_reg) × KeepCnt T M N

/-- Tensor product of local matrices `U p` across sites `p : κ`. -/
def tensorMat {κ α : Type} [Fintype κ] (U : κ → Matrix α α ℂ) :
    Matrix (κ → α) (κ → α) ℂ :=
  Matrix.of fun x y => ∏ p : κ, U p (x p) (y p)

lemma tensorMat_one {κ α : Type} [Fintype κ] [DecidableEq κ] [DecidableEq α] :
    tensorMat (fun _ : κ => (1 : Matrix α α ℂ)) = 1 := by
  ext x y
  simp only [tensorMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    have hex : ∃ p : κ, x p ≠ y p := by
      by_contra h; push Not at h; exact hxy (funext h)
    obtain ⟨p, hp⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp)

lemma tensorMat_conjTranspose {κ α : Type} [Fintype κ] (U : κ → Matrix α α ℂ) :
    (tensorMat U)ᴴ = tensorMat (fun p => (U p)ᴴ) := by
  ext x y
  simp [tensorMat]

lemma tensorMat_mul {κ α : Type} [Fintype κ] [DecidableEq κ] [Fintype α] (U V : κ → Matrix α α ℂ) :
    tensorMat U * tensorMat V = tensorMat (fun p => U p * V p) := by
  ext x y
  simp only [Matrix.mul_apply, tensorMat, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.prod_mul_distrib]

lemma tensorMat_unitary {κ α : Type} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (U : κ → Matrix α α ℂ) (hU : ∀ p, U p ∈ Matrix.unitaryGroup α ℂ) :
    tensorMat U ∈ Matrix.unitaryGroup (κ → α) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (tensorMat U)ᴴ * tensorMat U = 1
  rw [tensorMat_conjTranspose, tensorMat_mul]
  have h1 : (fun p : κ => (U p)ᴴ * U p) = fun _ => 1 :=
    funext fun p => (Matrix.mem_unitaryGroup_iff').mp (hU p)
  rw [h1, tensorMat_one]

/-- Single-site operator on `κ → α`, acting as `X` on site `p` and identity elsewhere. -/
def siteOp {κ α : Type} [Fintype κ] [DecidableEq κ] [DecidableEq α]
    (p : κ) (X : Matrix α α ℂ) : Matrix (κ → α) (κ → α) ℂ :=
  tensorMat fun q => if q = p then X else 1

lemma siteOp_apply {κ α : Type} [Fintype κ] [DecidableEq κ] [DecidableEq α]
    (p : κ) (X : Matrix α α ℂ) (x y : κ → α) :
    siteOp p X x y = if (∀ q : κ, q ≠ p → x q = y q) then X (x p) (y p) else 0 := by
  unfold siteOp tensorMat
  simp only [Matrix.of_apply]
  by_cases hrest : ∀ q : κ, q ≠ p → x q = y q
  · rw [ite_eq_left hrest, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p), ite_eq_left rfl]
    have h1 : ∏ q ∈ Finset.univ.erase p,
        (if q = p then X else (1 : Matrix α α ℂ)) (x q) (y q) = 1 :=
      Finset.prod_eq_one fun q hq => by
        have hne : q ≠ p := (Finset.mem_erase.mp hq).1
        rw [ite_eq_right hne, Matrix.one_apply, ite_eq_left (hrest q hne)]
    rw [h1, mul_one]
  · rw [ite_eq_right hrest]
    push Not at hrest
    obtain ⟨q, hqp, hxy⟩ := hrest
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [ite_eq_right hqp, Matrix.one_apply, ite_eq_right hxy])

lemma siteOp_one {κ α : Type} [Fintype κ] [DecidableEq κ] [DecidableEq α] (p : κ) :
    siteOp p (1 : Matrix α α ℂ) = 1 := by
  unfold siteOp
  have h : (fun q : κ => if q = p then (1 : Matrix α α ℂ) else 1) = fun _ => 1 :=
    funext fun q => by split_ifs <;> rfl
  rw [h, tensorMat_one]

lemma siteOp_conjTranspose {κ α : Type} [Fintype κ] [DecidableEq κ] [DecidableEq α]
    (p : κ) (X : Matrix α α ℂ) :
    (siteOp p X)ᴴ = siteOp p Xᴴ := by
  unfold siteOp
  rw [tensorMat_conjTranspose]
  congr 1; funext q; split_ifs <;> simp

lemma siteOp_hermitian {κ α : Type} [Fintype κ] [DecidableEq κ] [DecidableEq α]
    (p : κ) {X : Matrix α α ℂ} (hX : X.IsHermitian) :
    (siteOp p X).IsHermitian := by
  show (siteOp p X)ᴴ = siteOp p X
  rw [siteOp_conjTranspose, hX]

lemma siteOp_add {κ α : Type} [Fintype κ] [DecidableEq κ] [DecidableEq α]
    (p : κ) (X Y : Matrix α α ℂ) :
    siteOp p (X + Y) = siteOp p X + siteOp p Y := by
  ext x y; simp only [siteOp_apply, Matrix.add_apply]; split_ifs <;> simp

lemma siteOp_smul {κ α : Type} [Fintype κ] [DecidableEq κ] [DecidableEq α]
    (p : κ) (c : ℂ) (X : Matrix α α ℂ) :
    siteOp p (c • X) = c • siteOp p X := by
  ext x y; simp only [siteOp_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma siteOp_mul_same {κ α : Type} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (p : κ) (X Y : Matrix α α ℂ) :
    siteOp p X * siteOp p Y = siteOp p (X * Y) := by
  unfold siteOp
  rw [tensorMat_mul]
  congr 1; funext q; split_ifs <;> simp

lemma siteOp_comm_diff {κ α : Type} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    {p q : κ} (hpq : p ≠ q) (X Y : Matrix α α ℂ) :
    siteOp p X * siteOp q Y = siteOp q Y * siteOp p X := by
  unfold siteOp
  rw [tensorMat_mul, tensorMat_mul]
  congr 1; funext r
  by_cases hrp : r = p
  · subst hrp; simp [hpq]
  · by_cases hrq : r = q
    · subst hrq; simp [Ne.symm hpq]
    · simp [hrp, hrq]

lemma siteOp_conj_tensorMat {κ α : Type} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (U : κ → Matrix α α ℂ) (hU : ∀ r, U r ∈ Matrix.unitaryGroup α ℂ)
    (p : κ) (X : Matrix α α ℂ) :
    (tensorMat U)ᴴ * siteOp p X * tensorMat U = siteOp p ((U p)ᴴ * X * U p) := by
  unfold siteOp
  rw [tensorMat_conjTranspose, tensorMat_mul, tensorMat_mul]
  congr 1; funext q
  by_cases hqp : q = p
  · subst hqp; simp
  · simp only [hqp, ↓reduceIte, Matrix.mul_one]
    exact (Matrix.mem_unitaryGroup_iff').mp (hU q)

/-- Lift a data-register operator `X` to `KeepSpace` via `X ⊗ I_cnt`. -/
def liftData {B M T N : ℕ} {d_reg : Type} [DecidableEq d_reg]
    (X : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) :
    Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ :=
  X ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ)

/-- Lift a counter operator `Y` to `KeepSpace` via `I_data ⊗ Y`. -/
def liftCnt {B M T N : ℕ} {d_reg : Type} [DecidableEq d_reg]
    (Y : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) :
    Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ :=
  (1 : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) ⊗ₖ Y

/-- Single-counter operator `O` on layer `j`, observable `i`, lifted to `KeepSpace`. -/
def counterLift {B M T N : ℕ} {d_reg : Type} [DecidableEq d_reg]
    (j : Fin T) (i : Fin M) (O : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ :=
  liftCnt (siteOp (j, i) O)

lemma liftData_conjTranspose {B M T N : ℕ} {d_reg : Type} [DecidableEq d_reg]
    (X : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) :
    (liftData (M := M) (T := T) (N := N) X)ᴴ = liftData Xᴴ := by
  simp [liftData, Matrix.conjTranspose_kronecker]

lemma liftCnt_conjTranspose {B M T N : ℕ} {d_reg : Type} [DecidableEq d_reg]
    (Y : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) :
    (liftCnt (B := B) (d_reg := d_reg) Y)ᴴ = liftCnt Yᴴ := by
  simp [liftCnt, Matrix.conjTranspose_kronecker]

lemma counterLift_conjTranspose {B M T N : ℕ} {d_reg : Type} [DecidableEq d_reg]
    (j : Fin T) (i : Fin M) (O : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    (counterLift (B := B) (d_reg := d_reg) j i O)ᴴ = counterLift j i Oᴴ := by
  rw [counterLift, liftCnt_conjTranspose, siteOp_conjTranspose]; rfl

def liftDataHerm {B M T N : ℕ} {d_reg : Type} [DecidableEq d_reg]
    (X : HermitianMat (Fin B → d_reg) ℂ) :
    HermitianMat (KeepSpace B M T N d_reg) ℂ :=
  ⟨liftData X.mat, by show (liftData X.mat)ᴴ = _; rw [liftData_conjTranspose, X.H]⟩

lemma liftData_mul {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (X₁ X₂ : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) :
    liftData (M := M) (T := T) (N := N) X₁ * liftData X₂ = liftData (X₁ * X₂) := by
  simp [liftData, ← Matrix.mul_kronecker_mul]

lemma liftCnt_mul {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (Y₁ Y₂ : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) :
    liftCnt (B := B) (d_reg := d_reg) Y₁ * liftCnt Y₂ = liftCnt (Y₁ * Y₂) := by
  simp [liftCnt, ← Matrix.mul_kronecker_mul]

lemma liftData_comm_liftCnt {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (X : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ)
    (Y : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) :
    liftData X * liftCnt Y = liftCnt Y * liftData X := by
  simp [liftData, liftCnt, ← Matrix.mul_kronecker_mul]

lemma counterLift_mul_same {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (j : Fin T) (i : Fin M) (O₁ O₂ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    counterLift (B := B) (d_reg := d_reg) j i O₁ * counterLift j i O₂ =
      counterLift j i (O₁ * O₂) := by
  rw [counterLift, counterLift, liftCnt_mul, siteOp_mul_same]; rfl

lemma counterLift_comm_diff {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    {j₁ j₂ : Fin T} {i₁ i₂ : Fin M} (hne : (j₁, i₁) ≠ (j₂, i₂))
    (O₁ O₂ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    counterLift (B := B) (d_reg := d_reg) j₁ i₁ O₁ * counterLift j₂ i₂ O₂ =
      counterLift j₂ i₂ O₂ * counterLift j₁ i₁ O₁ := by
  rw [counterLift, counterLift, liftCnt_mul, liftCnt_mul, siteOp_comm_diff hne]

lemma counterLift_comm_liftData {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (j : Fin T) (i : Fin M) (O : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (X : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) :
    counterLift j i O * liftData X = liftData X * counterLift j i O :=
  (liftData_comm_liftCnt X (siteOp (j, i) O)).symm

/-- Vacuum state `|0⟩^{⊗ (T M)}` on all retained-batch counters. -/
def keepCounterKet0 (T M N : ℕ) : Ket (KeepCnt T M N) where
  vec := fun c => if (∀ p : Fin T × Fin M, (c p).val = 0) then 1 else 0
  normalized' := by
    let c0 : KeepCnt T M N := fun _ => ⟨0, Nat.succ_pos N⟩
    rw [Finset.sum_eq_single c0]
    · simp [c0]
    · intro c _ hc
      have hne : ¬ ∀ p : Fin T × Fin M, (c p).val = 0 := by
        intro h; apply hc; funext p; exact Fin.ext (h p)
      rw [ite_eq_right hne]; simp
    · simp

/-- Tensor product of two kets `|φ⟩ ⊗ |ψ⟩`. -/
def ketTensor {α β : Type} [Fintype α] [Fintype β] (φ : Ket α) (ψ : Ket β) : Ket (α × β) where
  vec := fun p => φ.vec p.1 * ψ.vec p.2
  normalized' := by
    simp only [norm_mul, mul_pow, Fintype.sum_prod_type, ← Finset.mul_sum,
      φ.normalized', ψ.normalized', mul_one]

lemma mstate_pure_ketTensor {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (φ : Ket α) (ψ : Ket β) :
    (MState.pure (ketTensor φ ψ)).m = (MState.pure φ ⊗ᴹ MState.pure ψ).m := by
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  change (φ.vec x₁ * ψ.vec y₁) * star (φ.vec x₂ * ψ.vec y₂) =
    (φ.vec x₁ * star (φ.vec x₂)) * (ψ.vec y₁ * star (ψ.vec y₂))
  rw [star_mul']; ring

/-- Unitary evolution of a block-diagonal Hamiltonian on `α × β` is block-diagonal. -/
lemma unitaryEvol_blockDiag_prod {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (H : HermitianMat (α × β) ℂ) (H_blk : β → HermitianMat α ℂ)
    (hblk : ∀ x₁ x₂ c₁ c₂, H.mat (x₁, c₁) (x₂, c₂) =
      if c₁ = c₂ then (H_blk c₁).mat x₁ x₂ else 0) (t : ℝ) :
    unitaryEvol H t = Matrix.of fun p q : α × β =>
      if p.2 = q.2 then unitaryEvol (H_blk p.2) t p.1 q.1 else 0 := by
  symm
  refine unitaryEvol_unique_of_hasDerivAt H
    (g := fun r => Matrix.of fun p q : α × β =>
      if p.2 = q.2 then unitaryEvol (H_blk p.2) r p.1 q.1 else 0)
    (by
      ext ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
      simp only [Matrix.of_apply, unitaryEvol_zero, Matrix.one_apply, Prod.mk.injEq]
      by_cases hc : c₁ = c₂
      · subst hc; simp
      · simp [hc]) ?_ t
  intro s
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := α × β)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := α × β)
  let _ : NormedAlgebra ℝ (Matrix (α × β) (α × β) ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  refine hasDerivAt_pi.mpr fun ⟨x₁, c₁⟩ => hasDerivAt_pi.mpr fun ⟨x₂, c₂⟩ => ?_
  by_cases hc : c₁ = c₂
  · subst hc
    have hfun : (fun r : ℝ =>
        (Matrix.of fun p q : α × β => if p.2 = q.2 then unitaryEvol (H_blk p.2) r p.1 q.1 else 0)
          (x₁, c₁) (x₂, c₁)) = fun r => unitaryEvol (H_blk c₁) r x₁ x₂ := by
      funext r; simp
    rw [hfun]
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := α)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := α)
    let _ : NormedAlgebra ℝ (Matrix α α ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
    let ev_lin : Matrix α α ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun M => M x₁ x₂
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hd := ev_lin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_unitaryEvol (H_blk c₁) s)
    refine hd.congr_deriv ?_
    change (((-Complex.I) • (H_blk c₁).mat) * unitaryEvol (H_blk c₁) s) x₁ x₂ =
      (((-Complex.I) • H.mat) * Matrix.of fun p q : α × β =>
        if p.2 = q.2 then unitaryEvol (H_blk p.2) s p.1 q.1 else 0) (x₁, c₁) (x₂, c₁)
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single c₁]
    · refine Finset.sum_congr rfl fun y _ => ?_
      have hH_eq : H.mat (x₁, c₁) (y, c₁) = (H_blk c₁).mat x₁ y := by simpa using hblk x₁ y c₁ c₁
      rw [hH_eq]; simp
    · intro c' _ hc'
      refine Finset.sum_eq_zero fun y _ => ?_
      have hH_eq : H.mat (x₁, c₁) (y, c') = 0 := by simpa [Ne.symm hc'] using hblk x₁ y c₁ c'
      rw [hH_eq, mul_zero, zero_mul]
    · simp
  · have hfun : (fun r : ℝ =>
        (Matrix.of fun p q : α × β => if p.2 = q.2 then unitaryEvol (H_blk p.2) r p.1 q.1 else 0)
          (x₁, c₁) (x₂, c₂)) = fun _ => 0 := by funext r; simp [hc]
    rw [hfun]
    have h0 : (((-Complex.I) • H.mat) * Matrix.of fun p q : α × β =>
        if p.2 = q.2 then unitaryEvol (H_blk p.2) s p.1 q.1 else 0) (x₁, c₁) (x₂, c₂) = 0 := by
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c' _ => ?_
      by_cases h1 : c₁ = c'
      · subst h1; simp [hc]
      · have hH_eq : H.mat (x₁, c₁) (y, c') = 0 := by simpa [h1] using hblk x₁ y c₁ c'
        rw [hH_eq, mul_zero, zero_mul]
    rw [h0]
    exact hasDerivAt_const s 0

lemma heis_blockDiag_lift {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (H : HermitianMat (α × β) ℂ) (H_blk : β → HermitianMat α ℂ)
    (hblk : ∀ x₁ x₂ c₁ c₂, H.mat (x₁, c₁) (x₂, c₂) =
      if c₁ = c₂ then (H_blk c₁).mat x₁ x₂ else 0) (t : ℝ) (X : Matrix α α ℂ) :
    heis H t (X ⊗ₖ (1 : Matrix β β ℂ)) =
      Matrix.of fun p q : α × β => if p.2 = q.2 then heis (H_blk p.2) t X p.1 q.1 else 0 := by
  unfold heis
  rw [unitaryEvol_blockDiag_prod H H_blk hblk t]
  ext ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hc : c₁ = c₂
  · subst hc
    rw [ite_eq_left rfl, Finset.sum_comm, Finset.sum_eq_single c₁]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [ite_eq_left rfl, Finset.sum_comm, Finset.sum_eq_single c₁]
      · simp
      · intro c' _ hc'; exact Finset.sum_eq_zero fun y _ => by simp [hc']
      · simp
    · intro c' _ hc'; exact Finset.sum_eq_zero fun z _ => by simp [hc']
    · simp
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun c' _ => ?_
    by_cases h1 : c' = c₂
    · subst h1
      have hinner : (∑ y : α, ∑ c'' : β,
          star (if c'' = c₁ then unitaryEvol (H_blk c'') t y x₁ else 0) *
            (X y z * if c'' = c' then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c'' _ => by
          by_cases h2 : c'' = c₁
          · subst h2; simp [hc]
          · simp [h2]
      rw [hinner, zero_mul]
    · simp [h1]

/-- Raw coupling strength `β_{k+1} = 16^(-T) ∏_{a < k} (4096 u_a^2)` (`app_keep.tex:43,49`). -/
def keepBetaRaw (T : ℕ) (u : Fin T → ℝ) (k : Fin (T + 1)) : ℝ :=
  (1 / 16 : ℝ) ^ T * ∏ a : Fin k.val, (4096 * (u ⟨a.val, by omega⟩) ^ 2)

lemma keepBetaRaw_zero (T : ℕ) (u : Fin T → ℝ) :
    keepBetaRaw T u 0 = (1 / 16 : ℝ) ^ T := by
  unfold keepBetaRaw
  have h1 : (∏ a : Fin (0 : Fin (T + 1)).val, (4096 * (u ⟨a.val, by omega⟩) ^ 2)) = 1 :=
    Finset.prod_eq_one fun a _ => Fin.elim0 a
  rw [h1, mul_one]

lemma keepBetaRaw_succ (T : ℕ) (u : Fin T → ℝ) (j : Fin T) :
    keepBetaRaw T u j.succ = 4096 * (u j) ^ 2 * keepBetaRaw T u j.castSucc := by
  unfold keepBetaRaw
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hlast : (⟨j.val, by omega⟩ : Fin T) = j := Fin.ext rfl
  rw [hlast]; ring

lemma keepBetaRaw_last (T : ℕ) (u : Fin T → ℝ) :
    keepBetaRaw T u (Fin.last T) = betaFinal T u := by
  unfold keepBetaRaw betaFinal
  have h16 : (1 / 16 : ℝ) ^ T = (16 : ℝ) ^ (-(T : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_natCast, one_div, inv_pow]
  rw [h16]
  congr 1

lemma keepBetaRaw_pos {T : ℕ} {u : Fin T → ℝ} (hu : ∀ j, 0 < u j) (k : Fin (T + 1)) :
    0 < keepBetaRaw T u k := by
  unfold keepBetaRaw
  exact mul_pos (by positivity)
    (Finset.prod_pos fun a _ => mul_pos (by norm_num) (sq_pos_of_pos (hu _)))

lemma keepBetaRaw_dep {T : ℕ} {u v : Fin T → ℝ} {k : Fin (T + 1)}
    (huv : ∀ a : Fin T, a.val < k.val → u a = v a) :
    keepBetaRaw T u k = keepBetaRaw T v k := by
  unfold keepBetaRaw
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [huv ⟨a.val, by omega⟩ a.isLt]

/-- Whether step `j` is active (no prior crossing `β_{k+1} ≥ b_*` for `k < j`). -/
def keepActive (T : ℕ) (b_star : ℝ) (u : Fin T → ℝ) (j : Fin T) : Prop :=
  ∀ k : Fin T, k.val < j.val → keepBetaRaw T u k.succ < b_star

lemma keepActive_zero (T : ℕ) (b_star : ℝ) (u : Fin T → ℝ) (hT : 0 < T) :
    keepActive T b_star u ⟨0, hT⟩ := fun _ hk => absurd hk (Nat.not_lt_zero _)

lemma keepActive_dep {T : ℕ} {b_star : ℝ} {u v : Fin T → ℝ} {j : Fin T}
    (huv : ∀ a : Fin T, a.val < j.val → u a = v a) :
    keepActive T b_star u j ↔ keepActive T b_star v j := by
  unfold keepActive
  refine forall_congr' fun k => imp_congr_right fun hkj => ?_
  have hβ : keepBetaRaw T u k.succ = keepBetaRaw T v k.succ :=
    keepBetaRaw_dep fun a ha => huv a (by simp only [Fin.val_succ] at ha; omega)
  rw [hβ]

lemma keepActive_lt_bstar {T : ℕ} {b_star : ℝ} {u : Fin T → ℝ} {j : Fin T}
    (hT : 1 ≤ T) (hb : 1 ≤ b_star) (hact : keepActive T b_star u j) :
    keepBetaRaw T u j.castSucc < b_star := by
  by_cases hj : j.val = 0
  · have hj0 : j.castSucc = 0 := Fin.ext hj
    rw [hj0, keepBetaRaw_zero]
    have h16 : (1 / 16 : ℝ) ^ T < 1 := by
      calc (1 / 16 : ℝ) ^ T ≤ (1 / 16 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hT
        _ < 1 := by norm_num
    linarith
  · let k : Fin T := ⟨j.val - 1, by omega⟩
    have hk_eq : k.succ = j.castSucc := Fin.ext (by dsimp [k]; omega)
    rw [← hk_eq]
    exact hact k (by dsimp [k]; omega)

lemma keepActive_mono {T : ℕ} {b_star : ℝ} {u : Fin T → ℝ} {k j : Fin T}
    (hkj : k.val ≤ j.val) (hact : keepActive T b_star u j) :
    keepActive T b_star u k :=
  fun a ha => hact a (lt_of_lt_of_le ha hkj)

open Classical in
/-- Effective pulse duration `t_j = u_j^2` if step `j` is active, else `0` (frozen). -/
def keepEffTime (T : ℕ) (b_star : ℝ) (u : Fin T → ℝ) (j : Fin T) : ℝ :=
  if keepActive T b_star u j then (u j) ^ 2 else 0

lemma keepEffTime_dep {T : ℕ} {b_star : ℝ} {u v : Fin T → ℝ} {j : Fin T}
    (huv : ∀ a : Fin T, a.val ≤ j.val → u a = v a) :
    keepEffTime T b_star u j = keepEffTime T b_star v j := by
  unfold keepEffTime
  have hact := keepActive_dep (b_star := b_star) (j := j) fun a ha => huv a ha.le
  rw [huv j le_rfl]
  by_cases h : keepActive T b_star u j
  · rw [ite_eq_left h, ite_eq_left (hact.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hv => h (hact.mpr hv))]

open Classical in
/-- First crossing step `j*` with `β_{j*+1} ≥ b_*`, or `none` if no crossing occurs. -/
def keepCrossing (T : ℕ) (b_star : ℝ) (u : Fin T → ℝ) : Option (Fin T) :=
  (List.finRange T).find? fun j =>
    decide (keepActive T b_star u j ∧ b_star ≤ keepBetaRaw T u j.succ)

open Classical in
lemma keepCrossing_eq_some_iff {T : ℕ} {b_star : ℝ} {u : Fin T → ℝ} {j : Fin T} :
    keepCrossing T b_star u = some j ↔
      keepActive T b_star u j ∧ b_star ≤ keepBetaRaw T u j.succ := by
  unfold keepCrossing
  constructor
  · intro h
    have hsat := List.find?_some h
    exact of_decide_eq_true hsat
  · intro ⟨hact, hge⟩
    have hmem : j ∈ List.finRange T := List.mem_finRange j
    let pred : Fin T → Bool := fun k => decide (keepActive T b_star u k ∧ b_star ≤ keepBetaRaw T u k.succ)
    have hne : ((List.finRange T).find? pred).isSome :=
      List.find?_isSome.mpr ⟨j, hmem, decide_eq_true ⟨hact, hge⟩⟩
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hne
    have hksat : keepActive T b_star u k ∧ b_star ≤ keepBetaRaw T u k.succ :=
      of_decide_eq_true (List.find?_some (p := pred) hk)
    have hkj : k = j := by
      by_contra hne'
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hgt
      · linarith [hact k hlt, hksat.2]
      · linarith [hksat.1 j hgt, hge]
    subst hkj; exact hk

lemma keepCrossing_eq_none_iff {T : ℕ} {b_star : ℝ} {u : Fin T → ℝ} :
    keepCrossing T b_star u = none ↔ ∀ j : Fin T, keepBetaRaw T u j.succ < b_star := by
  constructor
  · intro hnone
    by_contra hex
    push Not at hex
    have hnat : ∃ n : ℕ, ∃ hn : n < T, b_star ≤ keepBetaRaw T u (⟨n, hn⟩ : Fin T).succ := by
      obtain ⟨j, hj⟩ := hex; exact ⟨j.val, j.isLt, hj⟩
    let n0 : ℕ := Nat.find hnat
    have hn0_spec := Nat.find_spec hnat
    obtain ⟨hn0_lt, hn0_ge⟩ := hn0_spec
    let j0 : Fin T := ⟨n0, hn0_lt⟩
    have hact0 : keepActive T b_star u j0 := by
      intro k hk
      by_contra hnot
      push Not at hnot
      exact Nat.find_min hnat hk ⟨k.isLt, hnot⟩
    have hsome : keepCrossing T b_star u = some j0 :=
      keepCrossing_eq_some_iff.mpr ⟨hact0, hn0_ge⟩
    rw [hnone] at hsome
    cases hsome
  · intro hall
    cases hc : keepCrossing T b_star u with
    | none => rfl
    | some j =>
      have ⟨_, hge⟩ := keepCrossing_eq_some_iff.mp hc
      linarith [hall j]

/-- Retained-batch pulse Hamiltonian `H_j = β ∑_i (Z_{j,i} + Y_{j-1,i}) A_i - β^2 ∑_i D_i`
    (`eq:keep-pulse`, `app_keep.tex:47`, with `r = 4096` and `Y_{-1, i} = 0`). -/
def keepPulseH (B : ℕ) {M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (j : Fin T) (β : ℝ) :
    HermitianMat (KeepSpace B M T N d_reg) ℂ :=
  let Yprev : Fin M → Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ :=
    fun i => if hj : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i (counterY N 4096) else 0
  ⟨((β : ℝ) : ℂ) • ∑ i : Fin M,
      (counterLift j i (counterZ N 4096) + Yprev i) * liftData (batchAvgA B S i).mat -
    ((β ^ 2 : ℝ) : ℂ) • ∑ i : Fin M, liftData (batchAvgD B S i).mat, by
    show (_ - _)ᴴ = _ - _
    have hYp_H : ∀ i : Fin M, (Yprev i)ᴴ = Yprev i := fun i => by
      dsimp [Yprev]; split_ifs
      · rw [counterLift_conjTranspose, counterY_hermitian N 4096]
      · simp
    have hYp_comm : ∀ i : Fin M, Yprev i * liftData (batchAvgA B S i).mat =
        liftData (batchAvgA B S i).mat * Yprev i := fun i => by
      dsimp [Yprev]; split_ifs
      · exact counterLift_comm_liftData _ i _ _
      · simp
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_sum, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, counterLift_conjTranspose,
        counterZ_hermitian, hYp_H i, liftData_conjTranspose, (batchAvgA B S i).H,
        Matrix.mul_add, Matrix.add_mul, counterLift_comm_liftData, hYp_comm i]
    · congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [liftData_conjTranspose, (batchAvgD B S i).H]⟩

lemma keepPulseH_mat (B : ℕ) {M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (j : Fin T) (β : ℝ) :
    (keepPulseH B S (N := N) j β).mat =
      ((β : ℝ) : ℂ) • ∑ i : Fin M,
        (counterLift j i (counterZ N 4096) +
          if hj : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i (counterY N 4096) else 0) *
          liftData (batchAvgA B S i).mat -
      ((β ^ 2 : ℝ) : ℂ) • ∑ i : Fin M, liftData (batchAvgD B S i).mat := rfl

/-- Prefix evolution unitary `W_k = U_{k-1}(t_{k-1}) ⋯ U_0(t_0)` of the retained-batch protocol. -/
def keepPrefixUnitary (B : ℕ) {M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) (u : Fin T → ℝ) :
    (k : ℕ) → k ≤ T → Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ
  | 0, _ => 1
  | k + 1, hk =>
      let j : Fin T := ⟨k, hk⟩
      unitaryEvol (keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc))
        (keepEffTime T b_star u j) *
      keepPrefixUnitary B S b_star u k (Nat.le_of_succ_le hk)

lemma keepPrefixUnitary_unitary (B : ℕ) {M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) (u : Fin T → ℝ) (k : ℕ) (hk : k ≤ T) :
    keepPrefixUnitary B S (N := N) b_star u k hk ∈ Matrix.unitaryGroup (KeepSpace B M T N d_reg) ℂ := by
  induction k with
  | zero => exact one_mem _
  | succ n ih =>
    exact mul_mem (unitaryEvol_unitary _ _) (ih (Nat.le_of_succ_le hk))

lemma keepPrefixUnitary_dep (B : ℕ) {M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) {u v : Fin T → ℝ}
    (k : ℕ) (hk : k ≤ T) (huv : ∀ a : Fin T, a.val < k → u a = v a) :
    keepPrefixUnitary B S (N := N) b_star u k hk =
      keepPrefixUnitary B S (N := N) b_star v k hk := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [keepPrefixUnitary]
    have hβ : keepBetaRaw T u (⟨n, hk⟩ : Fin T).castSucc =
        keepBetaRaw T v (⟨n, hk⟩ : Fin T).castSucc :=
      keepBetaRaw_dep fun a ha => huv a (by simp only [Fin.val_castSucc] at ha; omega)
    have ht : keepEffTime T b_star u ⟨n, hk⟩ = keepEffTime T b_star v ⟨n, hk⟩ :=
      keepEffTime_dep fun a ha => huv a (by dsimp at ha; omega)
    rw [hβ, ht, ih (Nat.le_of_succ_le hk) fun a ha => huv a (by omega)]

lemma keepPrefixUnitary_freeze (B : ℕ) {M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) (u : Fin T → ℝ)
    {j_star : Fin T} (hcross : keepCrossing T b_star u = some j_star) :
    ∀ (k : ℕ) (hk : k ≤ T), j_star.val + 1 ≤ k →
      keepPrefixUnitary B S (N := N) b_star u k hk =
        keepPrefixUnitary B S (N := N) b_star u (j_star.val + 1) j_star.isLt := by
  have ⟨_, hge⟩ := keepCrossing_eq_some_iff.mp hcross
  intro k hk hjk
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases heq : n = j_star.val
    · subst heq; rfl
    · have hlt : j_star.val < n := by omega
      have hnot : ¬ keepActive T b_star u ⟨n, hk⟩ := fun hact =>
        linarith_false (hact j_star hlt) hge
      simp only [keepPrefixUnitary, keepEffTime, ite_eq_right hnot, unitaryEvol_zero, Matrix.one_mul]
      exact ih (Nat.le_of_succ_le hk) (by omega)
where
  linarith_false {a b : ℝ} (h1 : a < b) (h2 : b ≤ a) : False := by linarith

/-- Commutation of `keepPrefixUnitary u k` with any counter operator on a future layer `j ≥ k`. -/
lemma keepPrefixUnitary_comm_future (B : ℕ) {M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) (u : Fin T → ℝ)
    {k : ℕ} (hk : k ≤ T) {j : Fin T} (hkj : k ≤ j.val)
    (i : Fin M) (O : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    keepPrefixUnitary B S (N := N) b_star u k hk * counterLift j i O =
      counterLift j i O * keepPrefixUnitary B S (N := N) b_star u k hk := by
  induction k with
  | zero => simp [keepPrefixUnitary]
  | succ n ih =>
    simp only [keepPrefixUnitary]
    rw [Matrix.mul_assoc, ih (Nat.le_of_succ_le hk) (by omega), ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    apply congrArg (· * keepPrefixUnitary B S (N := N) b_star u n (Nat.le_of_succ_le hk))
    -- Show `keepPulseH` at step `n < j` commutes with `counterLift j i O`
    set βn := keepBetaRaw T u (⟨n, hk⟩ : Fin T).castSucc
    set Hn := keepPulseH B S (N := N) ⟨n, hk⟩ βn
    set tn := keepEffTime T b_star u ⟨n, hk⟩
    have hH_comm : Hn.mat * counterLift j i O = counterLift j i O * Hn.mat := by
      rw [show Hn = keepPulseH B S (N := N) ⟨n, hk⟩ βn from rfl, keepPulseH_mat]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Matrix.mul_sum,
        Finset.sum_mul, Matrix.mul_sum]
      have hterm1 : (∑ i' : Fin M,
          (counterLift (B := B) (d_reg := d_reg) ⟨n, hk⟩ i' (counterZ N 4096) +
            if hj : 0 < n then counterLift ⟨n - 1, by omega⟩ i' (counterY N 4096) else 0) *
            liftData (batchAvgA B S i').mat * counterLift j i O) =
          ∑ i' : Fin M,
          counterLift j i O *
          ((counterLift (B := B) (d_reg := d_reg) ⟨n, hk⟩ i' (counterZ N 4096) +
            if hj : 0 < n then counterLift ⟨n - 1, by omega⟩ i' (counterY N 4096) else 0) *
            liftData (batchAvgA B S i').mat) := by
        refine Finset.sum_congr rfl fun i' _ => ?_
        have hne1 : ((⟨n, hk⟩ : Fin T), i') ≠ (j, i) := by
          intro h; have := congrArg (fun p : Fin T × Fin M => p.1.val) h; dsimp at this; omega
        have hcomm_C : (counterLift (B := B) (d_reg := d_reg) ⟨n, hk⟩ i' (counterZ N 4096) +
            if hj : 0 < n then counterLift ⟨n - 1, by omega⟩ i' (counterY N 4096) else 0) *
            counterLift j i O =
            counterLift j i O *
            (counterLift (B := B) (d_reg := d_reg) ⟨n, hk⟩ i' (counterZ N 4096) +
            if hj : 0 < n then counterLift ⟨n - 1, by omega⟩ i' (counterY N 4096) else 0) := by
          rw [Matrix.add_mul, Matrix.mul_add, counterLift_comm_diff hne1]
          refine congrArg (fun X => counterLift j i O * counterLift ⟨n, hk⟩ i' (counterZ N 4096) + X) ?_
          split_ifs with hn0
          · have hne2 : ((⟨n - 1, by omega⟩ : Fin T), i') ≠ (j, i) := by
              intro h; have := congrArg (fun p : Fin T × Fin M => p.1.val) h; dsimp at this; omega
            exact counterLift_comm_diff hne2 _ _
          · simp
        rw [Matrix.mul_assoc, ← counterLift_comm_liftData j i O, ← Matrix.mul_assoc, hcomm_C,
          Matrix.mul_assoc]
      have hterm2 : (∑ i' : Fin M, liftData (M := M) (T := T) (N := N) (batchAvgD B S i').mat *
            counterLift j i O) =
          ∑ i' : Fin M, counterLift j i O * liftData (batchAvgD B S i').mat :=
        Finset.sum_congr rfl fun i' _ => (counterLift_comm_liftData j i O _).symm
      rw [hterm1, hterm2]
    -- Lift commutation with `Hn` to `unitaryEvol Hn tn` via `heis_deriv`
    have hheis : heis Hn tn (counterLift j i O) = counterLift j i O := by
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := KeepSpace B M T N d_reg)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := KeepSpace B M T N d_reg)
      let _ : NormedAlgebra ℝ (Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ) :=
        NormedAlgebra.restrictScalars ℝ ℂ _
      have hd : ∀ s : ℝ, HasDerivAt (fun r => heis Hn r (counterLift j i O)) 0 s := fun s => by
        have h1 := heis_deriv Hn s (counterLift j i O)
        rw [heis_comm_H, hH_comm, sub_self, smul_zero,
          show heis Hn s (0 : Matrix _ _ ℂ) = 0 from by unfold heis; simp] at h1
        exact h1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hd s) (continuous_const.intervalIntegrable 0 tn)
      simp only [intervalIntegral.integral_zero, heis_zero] at hftc
      exact sub_eq_zero.mp hftc.symm
    have hU : unitaryEvol Hn tn * (unitaryEvol Hn tn)ᴴ = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary Hn tn)
    calc unitaryEvol Hn tn * counterLift j i O
        = unitaryEvol Hn tn * heis Hn tn (counterLift j i O) := by rw [hheis]
      _ = (unitaryEvol Hn tn * (unitaryEvol Hn tn)ᴴ) * counterLift j i O * unitaryEvol Hn tn := by
          unfold heis; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = counterLift j i O * unitaryEvol Hn tn := by
          rw [hU, Matrix.one_mul]

def keepCountProjMat {M T N : ℕ} (j_star : Fin T) (m : Fin M → Fin (N + 1)) :
    Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ :=
  Matrix.diagonal fun c : KeepCnt T M N => if (fun i : Fin M => c (j_star, i)) = m then (1 : ℂ) else 0

private lemma keepCountProjMat_herm {M T N : ℕ} (j_star : Fin T) (m : Fin M → Fin (N + 1)) :
    (keepCountProjMat (N := N) j_star m)ᴴ = keepCountProjMat (N := N) j_star m := by
  ext c₁ c₂
  by_cases h : c₁ = c₂
  · subst h; simp only [keepCountProjMat, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]; split_ifs <;> simp
  · simp [keepCountProjMat, Matrix.conjTranspose_apply, h, Ne.symm h]

private lemma keepCountProjMat_psd {M T N : ℕ} (j_star : Fin T) (m : Fin M → Fin (N + 1)) :
    (keepCountProjMat (N := N) j_star m).PosSemidef := by
  rw [keepCountProjMat, Matrix.posSemidef_diagonal_iff]
  intro c; split_ifs <;> simp

private lemma keepCountProj_mem_selfAdjoint {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (j_star : Fin T) (m : Fin M → Fin (N + 1)) :
    ((1 : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) ⊗ₖ keepCountProjMat (N := N) j_star m) ∈
      selfAdjoint (Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ) := by
  rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, keepCountProjMat_herm]

/-- Genuine projective count-basis POVM measuring the `M` counters of crossing layer `j*`. -/
def keepCountPOVM {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (j_star : Fin T) : POVM (Fin M → Fin (N + 1)) (KeepSpace B M T N d_reg) where
  mats m :=
    ⟨(1 : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) ⊗ₖ keepCountProjMat (N := N) j_star m,
      keepCountProj_mem_selfAdjoint j_star m⟩
  nonneg m :=
    HermitianMat.zero_le_iff.mpr (Matrix.PosSemidef.one.kronecker (keepCountProjMat_psd j_star m))
  normalized := by
    let f : (Fin M → Fin (N + 1)) → HermitianMat (KeepSpace B M T N d_reg) ℂ := fun m =>
      ⟨(1 : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) ⊗ₖ keepCountProjMat (N := N) j_star m,
        keepCountProj_mem_selfAdjoint j_star m⟩
    change (∑ m : Fin M → Fin (N + 1), f m) = 1
    refine Subtype.ext ?_
    change (∑ m : Fin M → Fin (N + 1), f m).mat =
      (1 : HermitianMat (KeepSpace B M T N d_reg) ℂ).mat
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    ext ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
    rw [Matrix.sum_apply, Matrix.one_apply]
    have hterm : ∀ m : Fin M → Fin (N + 1),
        (f m).mat (x₁, c₁) (x₂, c₂) =
          (if x₁ = x₂ then (1 : ℂ) else 0) *
            (if c₁ = c₂ then (if (fun i => c₁ (j_star, i)) = m then 1 else 0) else 0) := fun m => by
      change (1 : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) x₁ x₂ *
        keepCountProjMat (N := N) j_star m c₁ c₂ = _
      simp only [Matrix.one_apply, keepCountProjMat, Matrix.diagonal_apply]
    simp_rw [hterm]
    by_cases hc : c₁ = c₂
    · subst hc
      rw [Finset.sum_eq_single (fun i : Fin M => c₁ (j_star, i))]
      · simp
      · intro m _ hm; simp [Ne.symm hm]
      · simp
    · simp [hc]

/-- Clipped count-readout estimator `clip01(√(4096 m_i) / β) - shift` (`app_keep.tex:51`). -/
def keepEstVal (β : ℝ) {M N : ℕ} (m : Fin M → Fin (N + 1)) (shift : ℝ) (i : Fin M) : ℝ :=
  clip01 (Real.sqrt (4096 * ((m i).val : ℝ)) / β) - shift

/-- Born-rule conditional squared error of the retained-batch protocol at seed `u : Fin T → ℝ`,
    measuring `keepCountPOVM j*` on the evolved state `W_T (τ^{⊗ B} ⊗ |0⟩⟨0|) W_T†` upon crossing
    at `j*`, and returning `0` if there is no crossing (`app_keep.tex:42–53`). -/
def keepCondRisk (B : ℕ) {M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (τ : MState d_reg) (b_star shift : ℝ)
    (u : Fin T → ℝ) : ℝ :=
  let ρ_init : MState (KeepSpace B M T N d_reg) :=
    (productMState τ B) ⊗ᴹ MState.pure (keepCounterKet0 T M N)
  let ρ_final : MState (KeepSpace B M T N d_reg) :=
    mstateConj (keepPrefixUnitary B S b_star u T le_rfl)
      (keepPrefixUnitary_unitary B S b_star u T le_rfl) ρ_init
  let b : Fin M → ℝ := fun i => τ.exp_val (S i) - shift
  match keepCrossing T b_star u with
  | some j_star =>
      let β_cross : ℝ := keepBetaRaw T u j_star.succ
      ∑ m : Fin M → Fin (N + 1),
        ((keepCountPOVM (B := B) (d_reg := d_reg) j_star).measure ρ_final m : ℝ) *
          ∑ i : Fin M, (keepEstVal β_cross m shift i - b i) ^ 2
  | none =>
      ∑ i : Fin M, (0 - b i) ^ 2

/-- **Expected squared error of the concrete `T`-step retained-batch quantum protocol**
    (`app_keep.tex:42–53`), averaged over independent uniform `u_0, ..., u_{T-1} ∈ (0, 1)`. -/
def retainedBatchRisk (B : ℕ) {M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (τ : MState d_reg) (b_star shift : ℝ) : ℝ :=
  avgBox T (keepCondRisk B S (N := N) τ b_star shift)

/-! ### 3.3 End-to-End Wiring of Section 2 into `retainedBatchRisk` & `thm_keep` -/

open scoped Matrix.Norms.L2Operator in
lemma l2_opNorm_le_one_of_zero_le_le_one {d : Type} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) (h0 : 0 ≤ A) (h1 : A ≤ 1) : ‖A.mat‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A.mat v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have hA2 : A ^ 2 ≤ A := by
      rw [← sub_nonneg]
      -- Use spectral decomposition of `A`
      rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(A - A ^ 2).H, fun w => ?_⟩
      let U := (A.H.eigenvectorUnitary : Matrix d d ℂ)
      let e := A.H.eigenvalues
      have hU_mem : U ∈ Matrix.unitaryGroup d ℂ := A.H.eigenvectorUnitary.prop
      have hU'U : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU_mem
      have hA_eq : A.mat = U * Matrix.diagonal (fun k => (e k : ℂ)) * Uᴴ := by
        simpa [U, e, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
          A.H.spectral_theorem
      have hA2_eq : (A ^ 2).mat = U * Matrix.diagonal (fun k => ((e k ^ 2 : ℝ) : ℂ)) * Uᴴ := by
        rw [HermitianMat.mat_pow, sq, hA_eq]
        calc (U * Matrix.diagonal (fun k => (e k : ℂ)) * Uᴴ) *
              (U * Matrix.diagonal (fun k => (e k : ℂ)) * Uᴴ)
            = U * Matrix.diagonal (fun k => (e k : ℂ)) * (Uᴴ * U) *
                Matrix.diagonal (fun k => (e k : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun k => (e k : ℂ)) * Matrix.diagonal (fun k => (e k : ℂ))) * Uᴴ := by
                rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun k => ((e k ^ 2 : ℝ) : ℂ)) * Uᴴ := by
                congr 2; rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases h : i = j
                · subst h; simp [sq]
                · simp [h]
      have he_bounds : ∀ k : d, 0 ≤ e k ∧ e k ≤ 1 := by
        intro k
        let uk : d → ℂ := fun x => U x k
        have huk_norm : star uk ⬝ᵥ uk = 1 := by
          have h := congrFun (congrFun hU'U k) k
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, uk, mul_comm] using h
        have hAuk : A.mat *ᵥ uk = (e k : ℂ) • uk := by
          ext x
          have hU'uk : Uᴴ *ᵥ uk = Pi.single k 1 := by
            ext j
            have h := congrFun (congrFun hU'U j) k
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
            simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, uk, Pi.single_apply]
            simpa [eq_comm] using h
          rw [hA_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU'uk]
          have hdiag_v : Matrix.diagonal (fun j => (e j : ℂ)) *ᵥ Pi.single k (1 : ℂ) =
              (e k : ℂ) • Pi.single k 1 := by
            ext j; by_cases h : j = k <;> simp [Matrix.mulVec_diagonal, h]
          rw [hdiag_v, Matrix.mulVec_smul]
          simp [uk]
        have hq0 := (HermitianMat.zero_le_iff.mp h0).dotProduct_mulVec_nonneg uk
        have hq1 := (HermitianMat.le_iff.mp h1).dotProduct_mulVec_nonneg uk
        rw [hAuk, dotProduct_smul, huk_norm, smul_eq_mul, mul_one] at hq0
        have hq1' : 0 ≤ ((1 - e k : ℝ) : ℂ) := by
          have hsub : ((1 : HermitianMat d ℂ) - A).mat *ᵥ uk = ((1 - e k : ℝ) : ℂ) • uk := by
            rw [HermitianMat.mat_sub, HermitianMat.mat_one, Matrix.sub_mulVec, Matrix.one_mulVec, hAuk]
            ext x; simp [sub_mul]
          rw [hsub, dotProduct_smul, huk_norm, smul_eq_mul, mul_one] at hq1
          exact hq1
        have hre1 : 0 ≤ 1 - e k := (Complex.nonneg_iff.mp hq1').1
        exact ⟨(Complex.nonneg_iff.mp hq0).1, by linarith⟩
      have hdiff : (A - A ^ 2).mat =
          U * Matrix.diagonal (fun k => ((e k - e k ^ 2 : ℝ) : ℂ)) * Uᴴ := by
        rw [HermitianMat.mat_sub, hA_eq, hA2_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      rw [hdiff]
      have hdiag_psd : (Matrix.diagonal (fun k => ((e k - e k ^ 2 : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro k
        have ⟨hlo, hhi⟩ := he_bounds k
        exact_mod_cast (show 0 ≤ e k - e k ^ 2 by nlinarith)
      exact (hdiag_psd.mul_mul_conjTranspose_same U).dotProduct_mulVec_nonneg w
    have hA2_le_1 : A ^ 2 ≤ 1 := hA2.trans h1
    have hpsd := (HermitianMat.le_iff.mp hA2_le_1).dotProduct_mulVec_nonneg v.ofLp
    have hre := (Complex.nonneg_iff.mp hpsd).1
    have h1v : (star v.ofLp ⬝ᵥ ((1 : Matrix d d ℂ) *ᵥ v.ofLp)).re = ‖v‖ ^ 2 := by
      have hv := congrArg Complex.re (vecExpVal_conjTranspose_mul_self v (1 : Matrix d d ℂ))
      have h1 : WithLp.toLp 2 ((1 : Matrix d d ℂ) *ᵥ v.ofLp) = v := by ext x; simp
      rw [Complex.ofReal_re, Matrix.conjTranspose_one, Matrix.one_mul, h1] at hv
      exact hv
    have hAv : (star v.ofLp ⬝ᵥ ((A ^ 2).mat *ᵥ v.ofLp)).re =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A.mat v‖ ^ 2 := by
      have hv := congrArg Complex.re (vecExpVal_conjTranspose_mul_self v A.mat)
      have hEq : WithLp.toLp 2 (A.mat *ᵥ v.ofLp) = Matrix.toEuclideanCLM (𝕜 := ℂ) A.mat v := by
        ext x; simp [Matrix.ofLp_toEuclideanCLM]
      rw [Complex.ofReal_re, A.H, ← sq, ← HermitianMat.mat_pow, hEq] at hv
      exact hv
    have hsub : (star v.ofLp ⬝ᵥ (((1 : HermitianMat d ℂ) - A ^ 2).mat *ᵥ v.ofLp)).re =
        ‖v‖ ^ 2 - ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A.mat v‖ ^ 2 := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_one, Matrix.sub_mulVec, dotProduct_sub,
        Complex.sub_re, h1v, hAv]
    linarith
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A.mat v‖ ≤ ‖v‖
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A.mat v), norm_nonneg v]

lemma regHerm_nonneg {B : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (k : Fin B) {A : HermitianMat d_reg ℂ} (hA : 0 ≤ A) :
    (0 : HermitianMat (Fin B → d_reg) ℂ) ≤ regHerm k A := by
  rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(regHerm k A).H, fun w => ?_⟩
  let Rest := { a : Fin B // a ≠ k } → d_reg
  let e : (Fin B → d_reg) ≃ d_reg × Rest :=
    { toFun := fun x => (x k, fun a => x a.1)
      invFun := fun p a => if h : a = k then p.1 else p.2 ⟨a, h⟩
      left_inv := fun x => funext fun a => by by_cases h : a = k <;> simp [h]
      right_inv := fun ⟨v, r⟩ => Prod.ext (by simp) (funext fun ⟨a, ha⟩ => by simp [ha]) }
  have hsum : star w ⬝ᵥ (regHerm k A).mat *ᵥ w =
      ∑ r : Rest, star (fun v => w (e.symm (v, r))) ⬝ᵥ A.mat *ᵥ (fun v => w (e.symm (v, r))) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun v _ => ?_
    congr 1
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun v' _ => ?_
      have hcond : ∀ a : Fin B, a ≠ k → e.symm (v, r) a = e.symm (v', r) a := fun a ha => by
        simp [e, ha]
      have hmat : (regHerm k A).mat (e.symm (v, r)) (e.symm (v', r)) = A.mat v v' := by
        rw [regHerm_mat, regOp_apply, ite_eq_left hcond]; simp [e]
      rw [hmat]
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun v' _ => ?_
      have hnot : ¬ ∀ a : Fin B, a ≠ k → e.symm (v, r) a = e.symm (v', r') a := by
        intro hall; apply hr'; funext ⟨a, ha⟩
        exact (by simpa [e, ha] using hall a ha : r ⟨a, ha⟩ = r' ⟨a, ha⟩).symm
      have hmat : (regHerm k A).mat (e.symm (v, r)) (e.symm (v', r')) = 0 := by
        rw [regHerm_mat, regOp_apply, ite_eq_right hnot]
      rw [hmat, zero_mul]
    · simp
  rw [hsum]
  exact Finset.sum_nonneg fun r _ =>
    (HermitianMat.zero_le_iff.mp hA).dotProduct_mulVec_nonneg (fun v => w (e.symm (v, r)))

lemma batchAvgA_bounds {B M : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (hB : 0 < B) (S : Fin M → HermitianMat d_reg ℂ)
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 1) (i : Fin M) :
    0 ≤ batchAvgA B S i ∧ batchAvgA B S i ≤ 1 ∧
    0 ≤ batchAvgD B S i ∧ batchAvgD B S i ≤ 1 ∧
    batchAvgA B S i ^ 2 ≤ batchAvgD B S i := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hBne : (B : ℝ) ≠ 0 := hBpos.ne'
  have hS2_le : ∀ k : Fin B, 0 ≤ regHerm k (S i ^ 2) ∧ regHerm k (S i ^ 2) ≤ 1 := by
    intro k
    have h0 : 0 ≤ S i ^ 2 := by
      rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
      nth_rw 1 [← (S i).H]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    have h1 : S i ^ 2 ≤ 1 := by
      have hnorm := l2_opNorm_le_one_of_zero_le_le_one (S i) (hS i).1 (hS i).2
      rw [HermitianMat.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨((1 : HermitianMat d_reg ℂ) - S i ^ 2).H, fun w => ?_⟩
      let v : EuclideanSpace ℂ d_reg := WithLp.toLp 2 w
      have hAv : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (S i).mat v‖ ≤ ‖v‖ := by
        have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) (S i).mat) v
        rw [Matrix.l2_opNorm_toEuclideanCLM] at hle
        exact hle.trans (by nlinarith [norm_nonneg v])
      have h1v : star w ⬝ᵥ ((1 : Matrix d_reg d_reg ℂ) *ᵥ w) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        have hv := vecExpVal_conjTranspose_mul_self v (1 : Matrix d_reg d_reg ℂ)
        have h1' : WithLp.toLp 2 ((1 : Matrix d_reg d_reg ℂ) *ᵥ v.ofLp) = v := by ext x; simp
        rw [Matrix.conjTranspose_one, Matrix.one_mul, h1'] at hv
        exact hv
      have h2v : star w ⬝ᵥ ((S i ^ 2).mat *ᵥ w) =
          ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) (S i).mat v‖ ^ 2 : ℝ) : ℂ) := by
        have hv := vecExpVal_conjTranspose_mul_self v (S i).mat
        have hEq : WithLp.toLp 2 ((S i).mat *ᵥ v.ofLp) = Matrix.toEuclideanCLM (𝕜 := ℂ) (S i).mat v := by
          ext x; simp [Matrix.ofLp_toEuclideanCLM]
        rw [(S i).H, ← sq, ← HermitianMat.mat_pow, hEq] at hv
        exact hv
      rw [HermitianMat.mat_sub, HermitianMat.mat_one, Matrix.sub_mulVec, dotProduct_sub, h1v, h2v]
      have hdiff : 0 ≤ ‖v‖ ^ 2 - ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (S i).mat v‖ ^ 2 := by
        nlinarith [norm_nonneg v, norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (S i).mat v)]
      exact_mod_cast hdiff
    refine ⟨regHerm_nonneg k h0, ?_⟩
    rw [← sub_nonneg]
    have hsub : (1 : HermitianMat (Fin B → d_reg) ℂ) - regHerm k (S i ^ 2) =
        regHerm k ((1 : HermitianMat d_reg ℂ) - S i ^ 2) := by
      refine Subtype.ext ?_
      change ((1 : HermitianMat _ ℂ) - regHerm k (S i ^ 2)).mat = regOp k ((1 : HermitianMat _ ℂ) - S i ^ 2).mat
      rw [HermitianMat.mat_sub, HermitianMat.mat_one, regHerm_mat, HermitianMat.mat_sub,
        HermitianMat.mat_one, show (1 : Matrix d_reg d_reg ℂ) - (S i ^ 2).mat =
          (1 : Matrix d_reg d_reg ℂ) + (-1 : ℂ) • (S i ^ 2).mat from by ext a b; simp [sub_eq_add_neg],
        regOp_add, regOp_one, regOp_smul]
      ext a b; simp [sub_eq_add_neg]
    rw [hsub]
    exact regHerm_nonneg k (sub_nonneg.mpr h1)
  have hreg_sum_le : ∀ (X : Fin B → HermitianMat (Fin B → d_reg) ℂ),
      (∀ k, 0 ≤ X k ∧ X k ≤ 1) →
      0 ≤ ((B : ℝ)⁻¹) • ∑ k : Fin B, X k ∧ ((B : ℝ)⁻¹) • ∑ k : Fin B, X k ≤ 1 := by
    intro X hX
    have hsum_nn : 0 ≤ ∑ k : Fin B, X k := by
      rw [HermitianMat.zero_le_iff, HermitianMat.mat_finset_sum]
      exact Finset.sum_induction _ (fun M : Matrix _ _ ℂ => M.PosSemidef)
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun k _ =>
        HermitianMat.zero_le_iff.mp (hX k).1
    have hsum_le : ∑ k : Fin B, X k ≤ (B : ℝ) • (1 : HermitianMat (Fin B → d_reg) ℂ) := by
      rw [← sub_nonneg]
      have hrew : (B : ℝ) • (1 : HermitianMat (Fin B → d_reg) ℂ) - ∑ k : Fin B, X k =
          ∑ k : Fin B, ((1 : HermitianMat (Fin B → d_reg) ℂ) - X k) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ]
      rw [hrew, HermitianMat.zero_le_iff, HermitianMat.mat_finset_sum]
      exact Finset.sum_induction _ (fun M : Matrix _ _ ℂ => M.PosSemidef)
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun k _ =>
        HermitianMat.zero_le_iff.mp (sub_nonneg.mpr (hX k).2)
    constructor
    · rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul]
      have hsc : ((B : ℝ)⁻¹) • (∑ k : Fin B, X k).mat =
          (((B : ℝ)⁻¹ : ℝ) : ℂ) • (∑ k : Fin B, X k).mat := by ext a b; simp [Complex.real_smul]
      rw [hsc]
      exact (HermitianMat.zero_le_iff.mp hsum_nn).smul (by exact_mod_cast inv_nonneg.mpr hBpos.le)
    · rw [← sub_nonneg]
      have hrew : (1 : HermitianMat (Fin B → d_reg) ℂ) - ((B : ℝ)⁻¹) • ∑ k : Fin B, X k =
          ((B : ℝ)⁻¹) • ((B : ℝ) • (1 : HermitianMat (Fin B → d_reg) ℂ) - ∑ k : Fin B, X k) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hBne, one_smul]
      rw [hrew, HermitianMat.zero_le_iff, HermitianMat.mat_smul]
      have hsc : ((B : ℝ)⁻¹) • ((B : ℝ) • (1 : HermitianMat _ ℂ) - ∑ k : Fin B, X k).mat =
          (((B : ℝ)⁻¹ : ℝ) : ℂ) • ((B : ℝ) • (1 : HermitianMat _ ℂ) - ∑ k : Fin B, X k).mat := by
        ext a b; simp [Complex.real_smul]
      rw [hsc]
      exact (HermitianMat.zero_le_iff.mp (sub_nonneg.mpr hsum_le)).smul
        (by exact_mod_cast inv_nonneg.mpr hBpos.le)
  have hS_reg : ∀ k : Fin B, 0 ≤ regHerm k (S i) ∧ regHerm k (S i) ≤ 1 := by
    intro k
    refine ⟨regHerm_nonneg k (hS i).1, ?_⟩
    rw [← sub_nonneg]
    have hsub : (1 : HermitianMat (Fin B → d_reg) ℂ) - regHerm k (S i) =
        regHerm k ((1 : HermitianMat d_reg ℂ) - S i) := by
      refine Subtype.ext ?_
      change ((1 : HermitianMat _ ℂ) - regHerm k (S i)).mat = regOp k ((1 : HermitianMat _ ℂ) - S i).mat
      rw [HermitianMat.mat_sub, HermitianMat.mat_one, regHerm_mat, HermitianMat.mat_sub,
        HermitianMat.mat_one, show (1 : Matrix d_reg d_reg ℂ) - (S i).mat =
          (1 : Matrix d_reg d_reg ℂ) + (-1 : ℂ) • (S i).mat from by ext a b; simp [sub_eq_add_neg],
        regOp_add, regOp_one, regOp_smul]
      ext a b; simp [sub_eq_add_neg]
    rw [hsub]
    exact regHerm_nonneg k (sub_nonneg.mpr (hS i).2)
  have ⟨hA0, hA1⟩ := hreg_sum_le (fun k => regHerm k (S i)) hS_reg
  have ⟨hD0, hD1⟩ := hreg_sum_le (fun k => regHerm k (S i ^ 2)) hS2_le
  have hA2_le_D : batchAvgA B S i ^ 2 ≤ batchAvgD B S i := by
    rw [← sub_nonneg, HermitianMat.zero_le_iff]
    have hdiff : (batchAvgD B S i - batchAvgA B S i ^ 2).mat =
        (((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B,
          ((regHerm k (S i) - batchAvgA B S i).mat)ᴴ * (regHerm k (S i) - batchAvgA B S i).mat := by
      have hreg_sq : ∀ k : Fin B, (regHerm k (S i)).mat * (regHerm k (S i)).mat =
          (regHerm k (S i ^ 2)).mat := fun k => by
        simp [regHerm_mat, regOp_mul_same, HermitianMat.mat_pow, sq]
      have hsum_reg : ∑ k : Fin B, (regHerm k (S i)).mat = (B : ℂ) • (batchAvgA B S i).mat := by
        unfold batchAvgA
        rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
        ext a b
        simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        have hBc : (B : ℂ) * (((B : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hBne
        rw [← mul_assoc, hBc, one_mul]
      have hsum_term : ∑ k : Fin B, ((regHerm k (S i) - batchAvgA B S i).mat)ᴴ *
            (regHerm k (S i) - batchAvgA B S i).mat =
          (∑ k : Fin B, (regHerm k (S i ^ 2)).mat) - (B : ℂ) • ((batchAvgA B S i).mat * (batchAvgA B S i).mat) := by
        have hexp : ∀ k : Fin B, ((regHerm k (S i) - batchAvgA B S i).mat)ᴴ *
              (regHerm k (S i) - batchAvgA B S i).mat =
            (regHerm k (S i ^ 2)).mat - (regHerm k (S i)).mat * (batchAvgA B S i).mat -
              (batchAvgA B S i).mat * (regHerm k (S i)).mat + (batchAvgA B S i).mat * (batchAvgA B S i).mat := by
          intro k
          rw [(regHerm k (S i) - batchAvgA B S i).H, HermitianMat.mat_sub,
            Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hreg_sq k]
          abel
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Matrix.mul_sum, hsum_reg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℂ, Matrix.smul_mul, Matrix.mul_smul]
        abel
      rw [hsum_term, HermitianMat.mat_sub, HermitianMat.mat_pow, sq]
      unfold batchAvgD
      rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, smul_sub, smul_smul]
      have hBc : (((B : ℝ)⁻¹ : ℝ) : ℂ) * (B : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hBne
      rw [hBc, one_smul]
      ext a b; simp [Complex.real_smul]
    rw [hdiff]
    have hsum_psd : (∑ k : Fin B, ((regHerm k (S i) - batchAvgA B S i).mat)ᴴ *
        (regHerm k (S i) - batchAvgA B S i).mat).PosSemidef :=
      Finset.sum_induction _ (fun M : Matrix _ _ ℂ => M.PosSemidef)
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun k _ =>
        Matrix.posSemidef_conjTranspose_mul_self _
    exact hsum_psd.smul (by exact_mod_cast inv_nonneg.mpr hBpos.le)
  exact ⟨hA0, hA1, hD0, hD1, hA2_le_D⟩

open scoped Matrix.Norms.L2Operator in
lemma norm_liftData_mulVec_le {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (X : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ)
    (v : EuclideanSpace ℂ (KeepSpace B M T N d_reg)) :
    ‖WithLp.toLp 2 (liftData X *ᵥ v.ofLp)‖ ≤ ‖X‖ * ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 (liftData X *ᵥ v.ofLp)‖ ^ 2 ≤ (‖X‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    let vc : EuclideanSpace ℂ (Fin B → d_reg) := WithLp.toLp 2 fun x => v.ofLp (x, c)
    have hlhs : (∑ x : Fin B → d_reg, ‖(liftData X *ᵥ v.ofLp) (x, c)‖ ^ 2) =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X vc‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 2
      simp only [Matrix.mulVec, dotProduct, liftData, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type, Matrix.ofLp_toEuclideanCLM, vc]
      rw [Finset.sum_comm, Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hc']
      · simp
    have hrhs : (∑ x : Fin B → d_reg, ‖v.ofLp (x, c)‖ ^ 2) = ‖vc‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    rw [hlhs, hrhs]
    have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) X) vc
    rw [Matrix.l2_opNorm_toEuclideanCLM] at hle
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) X vc), norm_nonneg X, norm_nonneg vc]
  nlinarith [norm_nonneg (WithLp.toLp 2 (liftData X *ᵥ v.ofLp)), mul_nonneg (norm_nonneg X) (norm_nonneg v)]

/-- Probe-controlled register commutation inside `keepPulseH` (`app_keep.tex:106–109`):
    simultaneously diagonalizing the commuting layer-`j` `Z` and layer-`(j-1)` `Y` counters
    reduces `keepPulseH` to a block-diagonal sum of single-register Hamiltonians on each
    counter eigenstate, so `heis_regOp_comm_diff` applies directly. -/
lemma heis_keepPulse_regOp_comm_diff {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (j : Fin T) (β : ℝ)
    (i : Fin M) {k l : Fin B} (hkl : k ≠ l) (u t : ℝ) :
    let H := keepPulseH B S (N := N) j β
    heis H u (liftData (regOp k (S i).mat)) * heis H t (liftData (regOp l (S i).mat)) =
      heis H t (liftData (regOp l (S i).mat)) * heis H u (liftData (regOp k (S i).mat)) := by
  intro H
  let Uz : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := ((counterZ_hermitian N 4096).eigenvectorUnitary : Matrix _ _ ℂ)
  let Uy : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := ((counterY_hermitian N 4096).eigenvectorUnitary : Matrix _ _ ℂ)
  let lamZ : Fin (N + 1) → ℝ := (counterZ_hermitian N 4096).eigenvalues
  let lamY : Fin (N + 1) → ℝ := (counterY_hermitian N 4096).eigenvalues
  have hUz_mem : Uz ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ := (counterZ_hermitian N 4096).eigenvectorUnitary.prop
  have hUy_mem : Uy ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ := (counterY_hermitian N 4096).eigenvectorUnitary.prop
  have hUz_diag : Uzᴴ * counterZ N 4096 * Uz = Matrix.diagonal (fun a => (lamZ a : ℂ)) := by
    have hsp : counterZ N 4096 = Uz * Matrix.diagonal (fun a => (lamZ a : ℂ)) * Uzᴴ := by
      simpa [Uz, lamZ, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
        (counterZ_hermitian N 4096).spectral_theorem
    have h1 : Uzᴴ * Uz = 1 := (Matrix.mem_unitaryGroup_iff').mp hUz_mem
    calc Uzᴴ * counterZ N 4096 * Uz
        = Uzᴴ * (Uz * Matrix.diagonal (fun a => (lamZ a : ℂ)) * Uzᴴ) * Uz := by rw [← hsp]
      _ = (Uzᴴ * Uz) * Matrix.diagonal (fun a => (lamZ a : ℂ)) * (Uzᴴ * Uz) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc (Uz * Matrix.diagonal _),
              ← Matrix.mul_assoc Uzᴴ (Uz * Matrix.diagonal _), ← Matrix.mul_assoc Uzᴴ Uz]
      _ = Matrix.diagonal (fun a => (lamZ a : ℂ)) := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  have hUy_diag : Uyᴴ * counterY N 4096 * Uy = Matrix.diagonal (fun a => (lamY a : ℂ)) := by
    have hsp : counterY N 4096 = Uy * Matrix.diagonal (fun a => (lamY a : ℂ)) * Uyᴴ := by
      simpa [Uy, lamY, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
        (counterY_hermitian N 4096).spectral_theorem
    have h1 : Uyᴴ * Uy = 1 := (Matrix.mem_unitaryGroup_iff').mp hUy_mem
    calc Uyᴴ * counterY N 4096 * Uy
        = Uyᴴ * (Uy * Matrix.diagonal (fun a => (lamY a : ℂ)) * Uyᴴ) * Uy := by rw [← hsp]
      _ = (Uyᴴ * Uy) * Matrix.diagonal (fun a => (lamY a : ℂ)) * (Uyᴴ * Uy) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc (Uy * Matrix.diagonal _),
              ← Matrix.mul_assoc Uyᴴ (Uy * Matrix.diagonal _), ← Matrix.mul_assoc Uyᴴ Uy]
      _ = Matrix.diagonal (fun a => (lamY a : ℂ)) := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  let Uloc : Fin T × Fin M → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := fun p =>
    if p.1 = j then Uz else if p.1.val + 1 = j.val then Uy else 1
  have hUloc_mem : ∀ p, Uloc p ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ := fun p => by
    dsimp [Uloc]; split_ifs
    · exact hUz_mem
    · exact hUy_mem
    · exact one_mem _
  let Vcnt : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ := tensorMat Uloc
  have hVcnt_mem : Vcnt ∈ Matrix.unitaryGroup (KeepCnt T M N) ℂ := tensorMat_unitary Uloc hUloc_mem
  let V : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ := liftCnt Vcnt
  have hV_mem : V ∈ Matrix.unitaryGroup (KeepSpace B M T N d_reg) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change (liftCnt Vcnt)ᴴ * liftCnt Vcnt = 1
    rw [liftCnt_conjTranspose, liftCnt_mul,
      show Vcntᴴ * Vcnt = 1 from (Matrix.mem_unitaryGroup_iff').mp hVcnt_mem]
    simp [liftCnt]
  have hV'V : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff').mp hV_mem
  have hVV' : V * Vᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hV_mem
  let H_diag : HermitianMat (KeepSpace B M T N d_reg) ℂ :=
    ⟨Vᴴ * H.mat * V, by
      show (Vᴴ * H.mat * V)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        H.H, Matrix.mul_assoc]⟩
  -- For each counter eigenbasis state `c`, the block Hamiltonian is a sum of single-register terms
  let H_loc : KeepCnt T M N → Fin B → HermitianMat d_reg ℂ := fun c _ =>
    ∑ i' : Fin M,
      (((β * (lamZ (c (j, i')) + if hj : 0 < j.val then lamY (c (⟨j.val - 1, by omega⟩, i')) else 0)) /
          (B : ℝ)) • S i' -
        ((β ^ 2 / (B : ℝ)) • (S i' ^ 2)))
  let H_blk : KeepCnt T M N → HermitianMat (Fin B → d_reg) ℂ :=
    fun c => ∑ a : Fin B, regHerm a (H_loc c a)
  have hblk : ∀ x₁ x₂ c₁ c₂, H_diag.mat (x₁, c₁) (x₂, c₂) =
      if c₁ = c₂ then (H_blk c₁).mat x₁ x₂ else 0 := by
    intro x₁ x₂ c₁ c₂
    have hV_comm_data : ∀ X : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ,
        Vᴴ * liftData (M := M) (T := T) (N := N) X * V = liftData X := fun X => by
      have hcomm : liftData (M := M) (T := T) (N := N) X * V = V * liftData X :=
        liftData_comm_liftCnt X Vcnt
      rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hV'V, Matrix.one_mul]
    have hconj_Z : ∀ i' : Fin M,
        Vᴴ * counterLift j i' (counterZ N 4096) * V =
          liftCnt (siteOp (j, i') (Matrix.diagonal fun a => (lamZ a : ℂ))) := fun i' => by
      dsimp [V, counterLift]
      rw [liftCnt_conjTranspose, liftCnt_mul, liftCnt_mul,
        siteOp_conj_tensorMat Uloc hUloc_mem (j, i') (counterZ N 4096)]
      simp only [Uloc, ↓reduceIte, hUz_diag]
    have hconj_Y : ∀ (hj : 0 < j.val) (i' : Fin M),
        Vᴴ * counterLift ⟨j.val - 1, by omega⟩ i' (counterY N 4096) * V =
          liftCnt (siteOp (⟨j.val - 1, by omega⟩, i') (Matrix.diagonal fun a => (lamY a : ℂ))) := by
      intro hj i'
      dsimp [V, counterLift]
      rw [liftCnt_conjTranspose, liftCnt_mul, liftCnt_mul,
        siteOp_conj_tensorMat Uloc hUloc_mem (⟨j.val - 1, by omega⟩, i') (counterY N 4096)]
      have hne : (⟨j.val - 1, by omega⟩ : Fin T) ≠ j := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hsucc : (⟨j.val - 1, by omega⟩ : Fin T).val + 1 = j.val := by dsimp; omega
      simp only [Uloc, hne, ↓reduceIte, hsucc, hUy_diag]
    have hdiag_mat : H_diag.mat =
        ((β : ℝ) : ℂ) • ∑ i' : Fin M,
          (liftCnt (siteOp (j, i') (Matrix.diagonal fun a => (lamZ a : ℂ))) +
            if hj : 0 < j.val then
              liftCnt (siteOp (⟨j.val - 1, by omega⟩, i') (Matrix.diagonal fun a => (lamY a : ℂ)))
            else 0) * liftData (batchAvgA B S i').mat -
        ((β ^ 2 : ℝ) : ℂ) • ∑ i' : Fin M, liftData (batchAvgD B S i').mat := by
      change Vᴴ * (keepPulseH B S (N := N) j β).mat * V = _
      rw [keepPulseH_mat]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul,
        Matrix.mul_sum, Finset.sum_mul]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun i' _ => ?_
        have hVcomm : liftData (M := M) (T := T) (N := N) (batchAvgA B S i').mat * V =
            V * liftData (batchAvgA B S i').mat :=
          liftData_comm_liftCnt _ _
        calc Vᴴ * ((counterLift (B := B) (d_reg := d_reg) j i' (counterZ N 4096) +
                if hj : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i' (counterY N 4096) else 0) *
                liftData (batchAvgA B S i').mat) * V
            = (Vᴴ * (counterLift j i' (counterZ N 4096) +
                if hj : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i' (counterY N 4096) else 0)) *
                (liftData (batchAvgA B S i').mat * V) := by
                  rw [Matrix.mul_assoc Vᴴ, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ]
          _ = (Vᴴ * (counterLift j i' (counterZ N 4096) +
                if hj : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i' (counterY N 4096) else 0) * V) *
                liftData (batchAvgA B S i').mat := by rw [hVcomm, ← Matrix.mul_assoc]
          _ = _ := by
                apply congrArg (· * liftData (batchAvgA B S i').mat)
                rw [Matrix.mul_add, Matrix.add_mul, hconj_Z i']
                refine congrArg (fun X => liftCnt (siteOp (j, i') (Matrix.diagonal fun a => (lamZ a : ℂ))) + X) ?_
                split_ifs with hj
                · exact hconj_Y hj i'
                · simp
      · congr 1; refine Finset.sum_congr rfl fun i' _ => hV_comm_data _
    have hsite_diag : ∀ (p : Fin T × Fin M) (f : Fin (N + 1) → ℝ) (X : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ),
        (liftCnt (B := B) (d_reg := d_reg) (siteOp p (Matrix.diagonal fun a => (f a : ℂ))) *
          liftData (M := M) (T := T) (N := N) X) (x₁, c₁) (x₂, c₂) =
          if c₁ = c₂ then (f (c₁ p) : ℂ) * X x₁ x₂ else 0 := by
      intro p f X
      rw [liftCnt, liftData, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.kroneckerMap_apply, siteOp_apply, Matrix.diagonal_apply]
      by_cases hc : c₁ = c₂
      · subst hc; simp [mul_comm]
      · rw [ite_eq_right hc]
        by_cases hrest : ∀ q : Fin T × Fin M, q ≠ p → c₁ q = c₂ q
        · have hne_p : c₁ p ≠ c₂ p := by
            intro h; apply hc; funext q
            by_cases hqp : q = p
            · subst hqp; exact h
            · exact hrest q hqp
          rw [ite_eq_left hrest, ite_eq_right hne_p, mul_zero]
        · rw [ite_eq_right hrest, mul_zero]
    rw [hdiag_mat]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Matrix.add_mul]
    by_cases hc : c₁ = c₂
    · subst hc
      rw [ite_eq_left rfl]
      have hterm1 : ∀ i' : Fin M,
          ((liftCnt (B := B) (d_reg := d_reg) (siteOp (j, i') (Matrix.diagonal fun a => (lamZ a : ℂ))) *
            liftData (M := M) (T := T) (N := N) (batchAvgA B S i').mat) +
            (if hj : 0 < j.val then
              liftCnt (B := B) (d_reg := d_reg) (siteOp (⟨j.val - 1, by omega⟩, i') (Matrix.diagonal fun a => (lamY a : ℂ)))
            else 0) * liftData (M := M) (T := T) (N := N) (batchAvgA B S i').mat :
            Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ) (x₁, c₁) (x₂, c₁) =
          (((lamZ (c₁ (j, i')) + if hj : 0 < j.val then lamY (c₁ (⟨j.val - 1, by omega⟩, i')) else 0 : ℝ) : ℂ)) *
            (batchAvgA B S i').mat x₁ x₂ := by
        intro i'
        rw [Matrix.add_apply, hsite_diag]
        simp only [↓reduceIte]
        split_ifs with hj
        · rw [hsite_diag]; simp only [↓reduceIte, Complex.ofReal_add]; ring
        · simp
      have hterm2 : ∀ i' : Fin M,
          (liftData (M := M) (T := T) (N := N) (batchAvgD B S i').mat) (x₁, c₁) (x₂, c₁) = (batchAvgD B S i').mat x₁ x₂ := by
        intro i'; simp [liftData, Matrix.kroneckerMap_apply]
      have hsum1 : (∑ i' : Fin M,
          ((liftCnt (B := B) (d_reg := d_reg) (siteOp (j, i') (Matrix.diagonal fun a => (lamZ a : ℂ))) *
            liftData (M := M) (T := T) (N := N) (batchAvgA B S i').mat) +
            (if hj : 0 < j.val then
              liftCnt (B := B) (d_reg := d_reg) (siteOp (⟨j.val - 1, by omega⟩, i') (Matrix.diagonal fun a => (lamY a : ℂ)))
            else 0) * liftData (M := M) (T := T) (N := N) (batchAvgA B S i').mat :
            Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ) (x₁, c₁) (x₂, c₁)) =
          ∑ i' : Fin M,
            (((lamZ (c₁ (j, i')) + if hj : 0 < j.val then lamY (c₁ (⟨j.val - 1, by omega⟩, i')) else 0 : ℝ) : ℂ)) *
              (batchAvgA B S i').mat x₁ x₂ :=
        Finset.sum_congr rfl fun i' _ => hterm1 i'
      have hsum2 : (∑ i' : Fin M, (liftData (M := M) (T := T) (N := N) (batchAvgD B S i').mat) (x₁, c₁) (x₂, c₁)) =
          ∑ i' : Fin M, (batchAvgD B S i').mat x₁ x₂ :=
        Finset.sum_congr rfl fun i' _ => hterm2 i'
      rw [hsum1, hsum2]
      -- Compare with `(H_blk c₁).mat x₁ x₂`
      have hblk_eq : (H_blk c₁).mat =
          ((β : ℝ) : ℂ) • ∑ i' : Fin M,
            (((lamZ (c₁ (j, i')) + if hj : 0 < j.val then lamY (c₁ (⟨j.val - 1, by omega⟩, i')) else 0 : ℝ) : ℂ)) •
              (batchAvgA B S i').mat -
          ((β ^ 2 : ℝ) : ℂ) • ∑ i' : Fin M, (batchAvgD B S i').mat := by
        dsimp [H_blk, H_loc]
        rw [HermitianMat.mat_finset_sum]
        have hreg_lin : ∀ a : Fin B,
            (regHerm a (∑ i' : Fin M,
              (((β * (lamZ (c₁ (j, i')) + if hj : 0 < j.val then lamY (c₁ (⟨j.val - 1, by omega⟩, i')) else 0)) /
                  (B : ℝ)) • S i' -
                ((β ^ 2 / (B : ℝ)) • (S i' ^ 2))))).mat =
            ∑ i' : Fin M,
              ((((β * (lamZ (c₁ (j, i')) + if hj : 0 < j.val then lamY (c₁ (⟨j.val - 1, by omega⟩, i')) else 0)) /
                  (B : ℝ) : ℝ) : ℂ) • regOp a (S i').mat -
                (((β ^ 2 / (B : ℝ) : ℝ) : ℂ) • regOp a (S i' ^ 2).mat)) := by
          intro a
          ext p q
          simp only [regHerm_mat, regOp_apply, HermitianMat.mat_finset_sum, HermitianMat.mat_sub,
            HermitianMat.mat_smul, Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply,
            Complex.real_smul, smul_eq_mul]
          split_ifs <;> simp
        simp_rw [hreg_lin]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
        congr 1
        · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i' _ => ?_
          unfold batchAvgA
          rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
          ext p q
          simp only [regHerm_mat, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
            Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv]
          ring
        · rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun i' _ => ?_
          unfold batchAvgD
          rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
          ext p q
          simp only [regHerm_mat, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
            Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_inv]
          ring
      rw [hblk_eq]
      simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    · rw [ite_eq_right hc]
      have h0_1 : ∀ i' : Fin M,
          ((liftCnt (B := B) (d_reg := d_reg) (siteOp (j, i') (Matrix.diagonal fun a => (lamZ a : ℂ))) *
            liftData (M := M) (T := T) (N := N) (batchAvgA B S i').mat) +
            (if hj : 0 < j.val then
              liftCnt (B := B) (d_reg := d_reg) (siteOp (⟨j.val - 1, by omega⟩, i') (Matrix.diagonal fun a => (lamY a : ℂ)))
            else 0) * liftData (M := M) (T := T) (N := N) (batchAvgA B S i').mat :
            Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ) (x₁, c₁) (x₂, c₂) = 0 := by
        intro i'
        rw [Matrix.add_apply, hsite_diag, ite_eq_right hc, zero_add]
        split_ifs with hj
        · rw [hsite_diag, ite_eq_right hc]
        · simp
      have h0_2 : ∀ i' : Fin M, (liftData (M := M) (T := T) (N := N) (batchAvgD B S i').mat) (x₁, c₁) (x₂, c₂) = 0 := by
        intro i'; simp [liftData, Matrix.kroneckerMap_apply, hc]
      have hs1 : (∑ i' : Fin M,
          ((liftCnt (B := B) (d_reg := d_reg) (siteOp (j, i') (Matrix.diagonal fun a => (lamZ a : ℂ))) *
            liftData (M := M) (T := T) (N := N) (batchAvgA B S i').mat) +
            (if hj : 0 < j.val then
              liftCnt (B := B) (d_reg := d_reg) (siteOp (⟨j.val - 1, by omega⟩, i') (Matrix.diagonal fun a => (lamY a : ℂ)))
            else 0) * liftData (M := M) (T := T) (N := N) (batchAvgA B S i').mat :
            Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ) (x₁, c₁) (x₂, c₂)) = 0 :=
        Finset.sum_eq_zero fun i' _ => h0_1 i'
      have hs2 : (∑ i' : Fin M, (liftData (M := M) (T := T) (N := N) (batchAvgD B S i').mat) (x₁, c₁) (x₂, c₂)) = 0 :=
        Finset.sum_eq_zero fun i' _ => h0_2 i'
      rw [hs1, hs2]; ring
  -- Conjugate `heis H s (liftData X)` by `V`
  have hheis_conj : ∀ (X : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) (s : ℝ),
      heis H s (liftData X) = V * heis H_diag s (liftData X) * Vᴴ := by
    intro X s
    have hH_eq : H = ⟨V * H_diag.mat * Vᴴ, by
      show (V * H_diag.mat * Vᴴ)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        H_diag.H, Matrix.mul_assoc]⟩ := by
      refine Subtype.ext ?_
      change H.mat = V * (Vᴴ * H.mat * V) * Vᴴ
      calc H.mat
          = 1 * H.mat * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (V * Vᴴ) * H.mat * (V * Vᴴ) := by rw [hVV']
        _ = V * (Vᴴ * H.mat * V) * Vᴴ := by
            rw [Matrix.mul_assoc V Vᴴ, ← Matrix.mul_assoc (V * (Vᴴ * H.mat)) V,
              Matrix.mul_assoc V (Vᴴ * H.mat) V]
    have hU : unitaryEvol H s = V * unitaryEvol H_diag s * Vᴴ := by
      conv_lhs => rw [hH_eq]
      exact unitaryEvol_conj_unitary H_diag V hV_mem s
    have hV_comm : Vᴴ * liftData (M := M) (T := T) (N := N) X * V = liftData X := by
      have hcomm : liftData (M := M) (T := T) (N := N) X * V = V * liftData X :=
        liftData_comm_liftCnt X Vcnt
      rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hV'V, Matrix.one_mul]
    unfold heis
    rw [hU, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    generalize unitaryEvol H_diag s = Ud
    have hstep : ∀ M₁ M₂ M₃ M₄ M₅ M₆ : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ,
        (M₁ * (M₂ * M₃)) * M₄ * (M₅ * M₆) = M₁ * (M₂ * (M₃ * M₄ * M₅) * M₆) := by
      intro M₁ M₂ M₃ M₄ M₅ M₆; simp only [Matrix.mul_assoc]
    calc V * (Udᴴ * Vᴴ) * liftData X * (V * Ud * Vᴴ)
        = (V * (Udᴴ * Vᴴ)) * liftData X * (V * (Ud * Vᴴ)) := by rw [Matrix.mul_assoc V Ud Vᴴ]
      _ = V * (Udᴴ * (Vᴴ * liftData X * V) * (Ud * Vᴴ)) := hstep V Udᴴ Vᴴ (liftData X) V (Ud * Vᴴ)
      _ = V * (Udᴴ * liftData X * (Ud * Vᴴ)) := by rw [hV_comm]
      _ = V * (Udᴴ * liftData X * Ud) * Vᴴ := by
          rw [← Matrix.mul_assoc (Udᴴ * liftData X) Ud Vᴴ, ← Matrix.mul_assoc V (Udᴴ * liftData X * Ud) Vᴴ]
  have hcomm_diag : heis H_diag u (liftData (regOp k (S i).mat)) * heis H_diag t (liftData (regOp l (S i).mat)) =
      heis H_diag t (liftData (regOp l (S i).mat)) * heis H_diag u (liftData (regOp k (S i).mat)) := by
    rw [liftData, liftData, heis_blockDiag_lift H_diag H_blk hblk u,
      heis_blockDiag_lift H_diag H_blk hblk t]
    ext ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    by_cases hc : c₁ = c₂
    · subst hc
      rw [Finset.sum_comm, Finset.sum_eq_single c₁, Finset.sum_comm, Finset.sum_eq_single c₁]
      · have hcomm_c := heis_regOp_comm_diff (H_loc c₁) 1 (one_mem _) hkl (S i).mat (S i).mat u t
        simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hcomm_c
        have hent := congrFun (congrFun hcomm_c x₁) x₂
        simpa [Matrix.mul_apply, H_blk] using hent
      · intro c' _ hc'; exact Finset.sum_eq_zero fun y _ => by simp [hc']
      · simp
      · intro c' _ hc'; exact Finset.sum_eq_zero fun y _ => by simp [hc']
      · simp
    · have h0L : (∑ y : Fin B → d_reg, ∑ c' : KeepCnt T M N,
          (if c₁ = c' then heis (H_blk c₁) u (regOp k (S i).mat) x₁ y else 0) *
            (if c' = c₂ then heis (H_blk c') t (regOp l (S i).mat) y x₂ else 0)) = 0 :=
        Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c' _ => by
          by_cases h1 : c₁ = c'
          · subst h1; simp [hc]
          · simp [h1]
      have h0R : (∑ y : Fin B → d_reg, ∑ c' : KeepCnt T M N,
          (if c₁ = c' then heis (H_blk c₁) t (regOp l (S i).mat) x₁ y else 0) *
            (if c' = c₂ then heis (H_blk c') u (regOp k (S i).mat) y x₂ else 0)) = 0 :=
        Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c' _ => by
          by_cases h1 : c₁ = c'
          · subst h1; simp [hc]
          · simp [h1]
      rw [h0L, h0R]
  rw [hheis_conj _ u, hheis_conj _ t]
  calc (V * heis H_diag u (liftData (regOp k (S i).mat)) * Vᴴ) *
        (V * heis H_diag t (liftData (regOp l (S i).mat)) * Vᴴ)
      = V * (heis H_diag u (liftData (regOp k (S i).mat)) * (Vᴴ * V) *
          heis H_diag t (liftData (regOp l (S i).mat))) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * (heis H_diag t (liftData (regOp l (S i).mat)) * (Vᴴ * V) *
          heis H_diag u (liftData (regOp k (S i).mat))) * Vᴴ := by rw [hV'V, Matrix.mul_one, hcomm_diag, Matrix.mul_one]
    _ = (V * heis H_diag t (liftData (regOp l (S i).mat)) * Vᴴ) *
        (V * heis H_diag u (liftData (regOp k (S i).mat)) * Vᴴ) := by simp only [Matrix.mul_assoc]

open scoped Matrix.Norms.L2Operator in
/-- Tridiagonal structure and `(m - 1) → m` transition-block norm bound of `keepPulseH`
    for a single counter `(j₀, i₀)` on either its 1st use (`j = j₀`) or 2nd use (`j = j₀ + 1`). -/
lemma keepPulseH_counter_block {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (hB : 0 < B) (S : Fin M → HermitianMat d_reg ℂ)
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 1)
    (j j₀ : Fin T) (i₀ : Fin M) {β b_star : ℝ} (hβ0 : 0 ≤ β) (hβ_le : β ≤ b_star) :
    let level : KeepSpace B M T N d_reg → ℕ := fun p => (p.2 (j₀, i₀)).val
    let H := keepPulseH B S (N := N) j β
    (∀ x y, level x + 1 < level y ∨ level y + 1 < level x → H.mat x y = 0) ∧
    (∀ m : ℕ, 1 ≤ m →
      ‖projEq level m * H.mat * projEq level (m - 1)‖ ≤ b_star * Real.sqrt 4096 * Real.sqrt m) := by
  intro level H
  have htridiag_Z : ∀ a b : Fin (N + 1), a.val + 1 < b.val ∨ b.val + 1 < a.val →
      counterZ N 4096 a b = 0 := by
    intro a b hfar
    simp only [counterZ, Matrix.add_apply, Matrix.conjTranspose_apply, counterAnn, Matrix.of_apply]
    have h1 : a.val + 1 ≠ b.val := by omega
    have h2 : b.val + 1 ≠ a.val := by omega
    simp [h1, h2]
  have htridiag_Y : ∀ a b : Fin (N + 1), a.val + 1 < b.val ∨ b.val + 1 < a.val →
      counterY N 4096 a b = 0 := by
    intro a b hfar
    simp only [counterY, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
      counterAnn, Matrix.of_apply]
    have h1 : a.val + 1 ≠ b.val := by omega
    have h2 : b.val + 1 ≠ a.val := by omega
    simp [h1, h2]
  have hsite_entry : ∀ (j' : Fin T) (i' : Fin M) (O : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
      (X : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) (x y : KeepSpace B M T N d_reg),
      (counterLift (B := B) (d_reg := d_reg) j' i' O * liftData (M := M) (T := T) (N := N) X) x y =
        (if (∀ q, q ≠ (j', i') → x.2 q = y.2 q) then O (x.2 (j', i')) (y.2 (j', i')) else 0) * X x.1 y.1 := by
    intro j' i' O X x y
    rw [counterLift, liftCnt, liftData, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.kroneckerMap_apply, siteOp_apply, mul_comm]
  constructor
  · intro x y hfar
    have hne_c : x.2 (j₀, i₀) ≠ y.2 (j₀, i₀) := by
      intro h; have := congrArg Fin.val h; dsimp [level] at hfar; omega
    have hne_full : x.2 ≠ y.2 := fun h => hne_c (congrFun h (j₀, i₀))
    change (keepPulseH B S (N := N) j β).mat x y = 0
    rw [keepPulseH_mat]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Matrix.add_mul, Matrix.add_apply]
    have hD0 : ∑ i' : Fin M, liftData (M := M) (T := T) (N := N) (batchAvgD B S i').mat x y = 0 :=
      Finset.sum_eq_zero fun i' _ => by simp [liftData, Matrix.kroneckerMap_apply, hne_full]
    have hZ0 : ∑ i' : Fin M,
        ((counterLift (B := B) (d_reg := d_reg) j i' (counterZ N 4096) *
            liftData (M := M) (T := T) (N := N) (batchAvgA B S i').mat) x y +
          ((if hj : 0 < j.val then counterLift (B := B) (d_reg := d_reg) (⟨j.val - 1, by omega⟩ : Fin T) i' (counterY N 4096) else 0) *
            liftData (M := M) (T := T) (N := N) (batchAvgA B S i').mat :
            Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ) x y) = 0 := by
      refine Finset.sum_eq_zero fun i' _ => ?_
      have hz : (counterLift (B := B) (d_reg := d_reg) j i' (counterZ N 4096) *
          liftData (M := M) (T := T) (N := N) (batchAvgA B S i').mat) x y = 0 := by
        rw [hsite_entry]
        by_cases hp : (j, i') = (j₀, i₀)
        · rw [hp, htridiag_Z _ _ hfar]; simp
        · have hnot : ¬ ∀ q, q ≠ (j, i') → x.2 q = y.2 q := fun h => hne_c (h (j₀, i₀) (Ne.symm hp))
          rw [ite_eq_right hnot, zero_mul]
      have hy : ((if hj : 0 < j.val then counterLift (B := B) (d_reg := d_reg) (⟨j.val - 1, by omega⟩ : Fin T) i' (counterY N 4096) else 0) *
          liftData (M := M) (T := T) (N := N) (batchAvgA B S i').mat :
          Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ) x y = 0 := by
        split_ifs with hj
        · rw [hsite_entry]
          by_cases hp : ((⟨j.val - 1, by omega⟩ : Fin T), i') = (j₀, i₀)
          · rw [hp, htridiag_Y _ _ hfar]; simp
          · have hnot : ¬ ∀ q, q ≠ (⟨j.val - 1, by omega⟩, i') → x.2 q = y.2 q :=
              fun h => hne_c (h (j₀, i₀) (Ne.symm hp))
            rw [ite_eq_right hnot, zero_mul]
        · simp
      rw [hz, hy, add_zero]
    rw [hZ0, hD0]; ring
  · intro m hm
    -- Compute the `(m - 1) → m` transition block explicitly
    have hAi_norm : ‖(batchAvgA B S i₀).mat‖ ≤ 1 := by
      have ⟨h0, h1, _⟩ := batchAvgA_bounds hB S hS i₀
      exact l2_opNorm_le_one_of_zero_le_le_one _ h0 h1
    -- Express `projEq level m * H.mat * projEq level (m - 1)` as `c • (counterLift j₀ i₀ E_step * liftData A_{i₀})`
    let c_fac : ℂ :=
      if j = j₀ then ((β * Real.sqrt (4096 * (m : ℝ)) : ℝ) : ℂ)
      else if j₀.val + 1 = j.val then (-Complex.I) * ((β * Real.sqrt (4096 * (m : ℝ)) : ℝ) : ℂ)
      else 0
    let E_step : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
      Matrix.of fun a b => if a.val = m ∧ b.val = m - 1 then 1 else 0
    have hblk_eq : projEq level m * H.mat * projEq level (m - 1) =
        c_fac • (counterLift j₀ i₀ E_step * liftData (batchAvgA B S i₀).mat) := by
      ext x y
      simp only [projEq, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
      by_cases hxm : level x = m
      · by_cases hym : level y = m - 1
        · simp only [hxm, hym, ↓reduceIte, one_mul, mul_one]
          have hne_c : x.2 (j₀, i₀) ≠ y.2 (j₀, i₀) := by
            intro h; have := congrArg Fin.val h; dsimp [level] at hxm hym; omega
          have hne_full : x.2 ≠ y.2 := fun h => hne_c (congrFun h (j₀, i₀))
          have hE : E_step (x.2 (j₀, i₀)) (y.2 (j₀, i₀)) = 1 := by
            dsimp [E_step, level] at *; simp [hxm, hym]
          change (keepPulseH B S (N := N) j β).mat x y = _
          rw [keepPulseH_mat]
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
            Matrix.add_mul, Matrix.add_apply]
          have hD0 : ∑ i' : Fin M, liftData (M := M) (T := T) (N := N) (batchAvgD B S i').mat x y = 0 :=
            Finset.sum_eq_zero fun i' _ => by simp [liftData, Matrix.kroneckerMap_apply, hne_full]
          rw [hD0, mul_zero, sub_zero]
          -- Only `i' = i₀` can be nonzero
          rw [Finset.sum_eq_single i₀]
          · rw [hsite_entry, hsite_entry]
            have hZval : counterZ N 4096 (x.2 (j₀, i₀)) (y.2 (j₀, i₀)) =
                (Real.sqrt (4096 * (m : ℝ)) : ℂ) := by
              simp only [counterZ, Matrix.add_apply, Matrix.conjTranspose_apply, counterAnn,
                Matrix.of_apply]
              have h1 : (x.2 (j₀, i₀)).val + 1 ≠ (y.2 (j₀, i₀)).val := by dsimp [level] at hxm hym; omega
              have h2 : (y.2 (j₀, i₀)).val + 1 = (x.2 (j₀, i₀)).val := by dsimp [level] at hxm hym; omega
              rw [ite_eq_right h1, ite_eq_left h2, zero_add]
              simp only [Complex.star_def, Complex.conj_ofReal]
              have hxcast : ((x.2 (j₀, i₀)).val : ℝ) = (m : ℝ) := by exact_mod_cast hxm
              rw [hxcast]
            have hYval : counterY N 4096 (x.2 (j₀, i₀)) (y.2 (j₀, i₀)) =
                (-Complex.I) * (Real.sqrt (4096 * (m : ℝ)) : ℂ) := by
              simp only [counterY, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
                counterAnn, Matrix.of_apply, smul_eq_mul]
              have h1 : (x.2 (j₀, i₀)).val + 1 ≠ (y.2 (j₀, i₀)).val := by dsimp [level] at hxm hym; omega
              have h2 : (y.2 (j₀, i₀)).val + 1 = (x.2 (j₀, i₀)).val := by dsimp [level] at hxm hym; omega
              rw [ite_eq_right h1, ite_eq_left h2, zero_sub]
              simp only [Complex.star_def, Complex.conj_ofReal]
              have hxcast : ((x.2 (j₀, i₀)).val : ℝ) = (m : ℝ) := by exact_mod_cast hxm
              rw [hxcast]; ring
            by_cases hjj0 : j = j₀
            · subst hjj0
              have hy0 : ((if hj : 0 < j.val then
                  counterLift (B := B) (d_reg := d_reg) (⟨j.val - 1, by omega⟩ : Fin T) i₀ (counterY N 4096) else 0) *
                  liftData (M := M) (T := T) (N := N) (batchAvgA B S i₀).mat :
                  Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ) x y = 0 := by
                split_ifs with hj
                · rw [hsite_entry]
                  have hne_p : ((⟨j.val - 1, by omega⟩ : Fin T), i₀) ≠ (j, i₀) := by
                    intro h; have := congrArg (fun p : Fin T × Fin M => p.1.val) h; dsimp at this; omega
                  have hnot : ¬ ∀ q, q ≠ (⟨j.val - 1, by omega⟩, i₀) → x.2 q = y.2 q :=
                    fun h => hne_c (h (j, i₀) (Ne.symm hne_p))
                  rw [ite_eq_right hnot, zero_mul]
                · simp
              rw [hy0, add_zero, hZval, hE]
              dsimp [c_fac]; simp only [↓reduceIte, Complex.ofReal_mul]
              split_ifs <;> ring
            · have hz0 : (if ∀ q, q ≠ (j, i₀) → x.2 q = y.2 q then
                  counterZ N 4096 (x.2 (j, i₀)) (y.2 (j, i₀)) else 0) = 0 := by
                have hne_p : (j, i₀) ≠ (j₀, i₀) := fun h => hjj0 (congrArg Prod.fst h)
                have hnot : ¬ ∀ q, q ≠ (j, i₀) → x.2 q = y.2 q := fun h => hne_c (h (j₀, i₀) (Ne.symm hne_p))
                exact ite_eq_right hnot
              rw [hz0, zero_mul, zero_add]
              by_cases hsucc : j₀.val + 1 = j.val
              · have hjpos : 0 < j.val := by omega
                have hprev : (⟨j.val - 1, by omega⟩ : Fin T) = j₀ := Fin.ext (by dsimp; omega)
                simp only [hjpos, ↓reduceDIte, hprev, hsite_entry, hYval, hE]
                dsimp [c_fac]; simp only [hjj0, hsucc, ↓reduceIte, Complex.ofReal_mul]
                split_ifs <;> ring
              · have hy0 : ((if hj : 0 < j.val then
                    counterLift (B := B) (d_reg := d_reg) (⟨j.val - 1, by omega⟩ : Fin T) i₀ (counterY N 4096) else 0) *
                    liftData (M := M) (T := T) (N := N) (batchAvgA B S i₀).mat :
                    Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ) x y = 0 := by
                  split_ifs with hj
                  · rw [hsite_entry]
                    have hne_p : ((⟨j.val - 1, by omega⟩ : Fin T), i₀) ≠ (j₀, i₀) := by
                      intro h; have := congrArg (fun p : Fin T × Fin M => p.1.val) h; dsimp at this; omega
                    have hnot : ¬ ∀ q, q ≠ (⟨j.val - 1, by omega⟩, i₀) → x.2 q = y.2 q :=
                      fun h => hne_c (h (j₀, i₀) (Ne.symm hne_p))
                    rw [ite_eq_right hnot, zero_mul]
                  · simp
                rw [hy0]; dsimp [c_fac]; simp [hjj0, hsucc]
          · intro i' _ hi'
            have hz : (counterLift (B := B) (d_reg := d_reg) j i' (counterZ N 4096) *
                liftData (M := M) (T := T) (N := N) (batchAvgA B S i').mat) x y = 0 := by
              rw [hsite_entry]
              have hne_p : (j, i') ≠ (j₀, i₀) := fun h => hi' (congrArg Prod.snd h)
              have hnot : ¬ ∀ q, q ≠ (j, i') → x.2 q = y.2 q := fun h => hne_c (h (j₀, i₀) (Ne.symm hne_p))
              rw [ite_eq_right hnot, zero_mul]
            have hy : ((if hj : 0 < j.val then
                counterLift (B := B) (d_reg := d_reg) (⟨j.val - 1, by omega⟩ : Fin T) i' (counterY N 4096) else 0) *
                liftData (M := M) (T := T) (N := N) (batchAvgA B S i').mat :
                Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ) x y = 0 := by
              split_ifs with hj
              · rw [hsite_entry]
                have hne_p : ((⟨j.val - 1, by omega⟩ : Fin T), i') ≠ (j₀, i₀) :=
                  fun h => hi' (congrArg Prod.snd h)
                have hnot : ¬ ∀ q, q ≠ (⟨j.val - 1, by omega⟩, i') → x.2 q = y.2 q :=
                  fun h => hne_c (h (j₀, i₀) (Ne.symm hne_p))
                rw [ite_eq_right hnot, zero_mul]
              · simp
            rw [hz, hy, add_zero]
          · simp
        · simp only [hxm, hym, ↓reduceIte, mul_zero]
          rw [hsite_entry]
          have hE0 : E_step (x.2 (j₀, i₀)) (y.2 (j₀, i₀)) = 0 := by
            dsimp [E_step, level] at *; simp [hym]
          rw [hE0]; simp
      · simp only [hxm, ↓reduceIte, zero_mul]
        rw [hsite_entry]
        have hE0 : E_step (x.2 (j₀, i₀)) (y.2 (j₀, i₀)) = 0 := by
          dsimp [E_step, level] at *; simp [hxm]
        rw [hE0]; simp
    -- Bound operator norm of `c_fac • (counterLift j₀ i₀ E_step * liftData A_{i₀})`
    have hc_norm : ‖c_fac‖ ≤ b_star * Real.sqrt 4096 * Real.sqrt m := by
      have hsq_eq : Real.sqrt (4096 * (m : ℝ)) = Real.sqrt 4096 * Real.sqrt m :=
        Real.sqrt_mul (by norm_num) (m : ℝ)
      have hbd : β * Real.sqrt (4096 * (m : ℝ)) ≤ b_star * Real.sqrt 4096 * Real.sqrt m := by
        rw [hsq_eq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ_le (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
      dsimp [c_fac]
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hβ0 (Real.sqrt_nonneg _))]; exact hbd
      · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg hβ0 (Real.sqrt_nonneg _))]; exact hbd
      · rw [norm_zero]
        exact mul_nonneg (mul_nonneg (hβ0.trans hβ_le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hE_norm : ∀ v : EuclideanSpace ℂ (KeepSpace B M T N d_reg),
        ‖WithLp.toLp 2 (counterLift j₀ i₀ E_step *ᵥ v.ofLp)‖ ≤ ‖v‖ := by
      intro v
      have hsq : ‖WithLp.toLp 2 (counterLift j₀ i₀ E_step *ᵥ v.ofLp)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        by_cases hmN : m ≤ N
        · let mFin : Fin (N + 1) := ⟨m, by omega⟩
          let m1Fin : Fin (N + 1) := ⟨m - 1, by omega⟩
          let upd : KeepSpace B M T N d_reg → KeepSpace B M T N d_reg :=
            fun p => (p.1, Function.update p.2 (j₀, i₀) m1Fin)
          have hterm : ∀ p : KeepSpace B M T N d_reg,
              ‖(counterLift j₀ i₀ E_step *ᵥ v.ofLp) p‖ ^ 2 =
                if p.2 (j₀, i₀) = mFin then ‖v.ofLp (upd p)‖ ^ 2 else 0 := by
            intro p
            have hmul : (counterLift j₀ i₀ E_step *ᵥ v.ofLp) p =
                if p.2 (j₀, i₀) = mFin then v.ofLp (upd p) else 0 := by
              simp only [Matrix.mulVec, dotProduct, counterLift, liftCnt, Matrix.kroneckerMap_apply,
                Matrix.one_apply, siteOp_apply, Fintype.sum_prod_type]
              rw [Finset.sum_eq_single p.1]
              · simp only [↓reduceIte, one_mul]
                by_cases hpm : p.2 (j₀, i₀) = mFin
                · rw [ite_eq_left hpm, Finset.sum_eq_single (Function.update p.2 (j₀, i₀) m1Fin)]
                  · have hrest : ∀ q, q ≠ (j₀, i₀) → p.2 q = Function.update p.2 (j₀, i₀) m1Fin q :=
                      fun q hq => by simp [Function.update_of_ne hq]
                    rw [ite_eq_left hrest]
                    have hE1 : E_step (p.2 (j₀, i₀)) (Function.update p.2 (j₀, i₀) m1Fin (j₀, i₀)) = 1 := by
                      simp [E_step, hpm, mFin, m1Fin]
                    rw [hE1, one_mul]
                  · intro c' _ hc'
                    by_cases hrest : ∀ q, q ≠ (j₀, i₀) → p.2 q = c' q
                    · have hne : c' (j₀, i₀) ≠ m1Fin := by
                        intro heq; apply hc'; funext q
                        by_cases hq : q = (j₀, i₀)
                        · subst hq; simp [heq]
                        · rw [Function.update_of_ne hq, hrest q hq]
                      have hE0 : E_step (p.2 (j₀, i₀)) (c' (j₀, i₀)) = 0 := by
                        dsimp [E_step]; rw [ite_eq_right]; intro h; apply hne; exact Fin.ext h.2
                      rw [ite_eq_left hrest, hE0, zero_mul]
                    · rw [ite_eq_right hrest, zero_mul]
                  · simp
                · rw [ite_eq_right hpm]
                  refine Finset.sum_eq_zero fun c' _ => ?_
                  have hE0 : E_step (p.2 (j₀, i₀)) (c' (j₀, i₀)) = 0 := by
                    dsimp [E_step]; rw [ite_eq_right]; intro h; apply hpm; exact Fin.ext h.1
                  simp [hE0]
              · intro x' _ hx'; exact Finset.sum_eq_zero fun c' _ => by simp [Ne.symm hx']
              · simp
            rw [hmul]; split_ifs <;> simp
          simp_rw [hterm]
          rw [← Finset.sum_filter]
          have hinj : Set.InjOn upd (Finset.univ.filter fun p : KeepSpace B M T N d_reg => p.2 (j₀, i₀) = mFin) := by
            intro p hp q hq hpq
            have hpm : p.2 (j₀, i₀) = mFin := (Finset.mem_filter.mp hp).2
            have hqm : q.2 (j₀, i₀) = mFin := (Finset.mem_filter.mp hq).2
            have hp1 : p.1 = q.1 := by simpa [upd] using congrArg Prod.fst hpq
            refine Prod.ext hp1 (funext fun r => ?_)
            by_cases hr : r = (j₀, i₀)
            · subst hr; rw [hpm, hqm]
            · have h2 := congrFun (congrArg Prod.snd hpq) r
              simpa [upd, Function.update_of_ne hr] using h2
          calc ∑ p ∈ Finset.univ.filter (fun p : KeepSpace B M T N d_reg => p.2 (j₀, i₀) = mFin),
                ‖v.ofLp (upd p)‖ ^ 2
              = ∑ q ∈ (Finset.univ.filter fun p : KeepSpace B M T N d_reg => p.2 (j₀, i₀) = mFin).image upd,
                  ‖v.ofLp q‖ ^ 2 :=
                (Finset.sum_image (f := fun q => ‖v.ofLp q‖ ^ 2) (fun p hp q hq h => hinj hp hq h)).symm
            _ ≤ ∑ q : KeepSpace B M T N d_reg, ‖v.ofLp q‖ ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun q => sq_nonneg _
        · -- `m > N`: `E_step = 0`
          have hE0 : E_step = 0 := by
            ext a b; dsimp [E_step]; rw [ite_eq_right]; intro h; omega
          have hsite0 : siteOp (j₀, i₀) E_step = 0 := by
            ext c₁ c₂; rw [siteOp_apply, hE0]; simp
          have hcnt0 : counterLift (B := B) (d_reg := d_reg) j₀ i₀ E_step = 0 := by
            rw [counterLift, hsite0, liftCnt, Matrix.kronecker_zero]
          simp only [hcnt0, Matrix.zero_mulVec, Pi.zero_apply, norm_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
          exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [norm_nonneg (WithLp.toLp 2 (counterLift j₀ i₀ E_step *ᵥ v.ofLp)), norm_nonneg v]
    rw [hblk_eq, Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (hβ0.trans hβ_le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) fun v => ?_
    have hrew : Matrix.toEuclideanCLM (𝕜 := ℂ)
        (c_fac • (counterLift j₀ i₀ E_step * liftData (batchAvgA B S i₀).mat)) v =
        c_fac • WithLp.toLp 2 (counterLift j₀ i₀ E_step *ᵥ
          (WithLp.toLp 2 (liftData (batchAvgA B S i₀).mat *ᵥ v.ofLp)).ofLp) := by
      ext p; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
    change ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (c_fac • (counterLift j₀ i₀ E_step * liftData (batchAvgA B S i₀).mat)) v‖ ≤ _
    rw [hrew, norm_smul]
    have hstep1 := hE_norm (WithLp.toLp 2 (liftData (batchAvgA B S i₀).mat *ᵥ v.ofLp))
    have hstep2 := norm_liftData_mulVec_le (M := M) (T := T) (N := N) (batchAvgA B S i₀).mat v
    have hstep3 : ‖(batchAvgA B S i₀).mat‖ * ‖v‖ ≤ ‖v‖ := by
      nlinarith [hAi_norm, norm_nonneg v]
    calc ‖c_fac‖ * ‖WithLp.toLp 2 (counterLift j₀ i₀ E_step *ᵥ
            (WithLp.toLp 2 (liftData (batchAvgA B S i₀).mat *ᵥ v.ofLp)).ofLp)‖
        ≤ ‖c_fac‖ * ‖v‖ := mul_le_mul_of_nonneg_left (hstep1.trans (hstep2.trans hstep3)) (norm_nonneg _)
      _ ≤ (b_star * Real.sqrt 4096 * Real.sqrt m) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hc_norm (norm_nonneg _)

/-- **Lifted count-readout squared-error bound on `KeepSpace`:**
    Slices a unit vector on `KeepSpace` into fibers over the single counter `(j*, i)` and
    applies `count_readout_sq_error` fiberwise. -/
lemma count_readout_sq_error_lifted {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (j_star : Fin T) (i : Fin M) {r β s : ℝ} (hr : 0 ≤ r) (hβ : 0 < β) (hs : 0 ≤ s)
    (ψ : EuclideanSpace ℂ (KeepSpace B M T N d_reg)) (hψ : ‖ψ‖ = 1) :
    ‖WithLp.toLp 2 ((counterLift j_star i (counterAbsZ N r β).mat - (s : ℂ) • 1) *ᵥ ψ.ofLp)‖ ^ 2 ≤
      ‖WithLp.toLp 2 ((counterLift j_star i ((Complex.I / (β : ℂ)) • counterAnn N r) - (s : ℂ) • 1) *ᵥ ψ.ofLp)‖ ^ 2 +
        s * (Real.sqrt r / β) := by
  let Rest := (Fin B → d_reg) × ({p : Fin T × Fin M // p ≠ (j_star, i)} → Fin (N + 1))
  let e : KeepSpace B M T N d_reg ≃ Fin (N + 1) × Rest :=
    { toFun := fun p => (p.2 (j_star, i), (p.1, fun q => p.2 q.1))
      invFun := fun q => (q.2.1, fun p => if h : p = (j_star, i) then q.1 else q.2.2 ⟨p, h⟩)
      left_inv := fun ⟨x, c⟩ => Prod.ext rfl (funext fun p => by by_cases h : p = (j_star, i) <;> simp [h])
      right_inv := fun ⟨m, x, r⟩ => Prod.ext (by simp) (Prod.ext rfl (funext fun ⟨p, hp⟩ => by simp [hp])) }
  have hfiber_norm : ∀ (O : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ),
      ‖WithLp.toLp 2 ((counterLift j_star i O - (s : ℂ) • 1) *ᵥ ψ.ofLp)‖ ^ 2 =
        ∑ rr : Rest, ‖WithLp.toLp 2 ((O - (s : ℂ) • 1) *ᵥ (fun m => ψ.ofLp (e.symm (m, rr))))‖ ^ 2 := by
    intro O
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun rr _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 2
    have hO_eq : counterLift j_star i O - (s : ℂ) • (1 : Matrix (KeepSpace B M T N d_reg) _ ℂ) =
        counterLift j_star i (O - (s : ℂ) • 1) := by
      have h1 : (1 : Matrix (KeepSpace B M T N d_reg) _ ℂ) = counterLift j_star i 1 := by
        simp [counterLift, siteOp_one, liftCnt]
      rw [h1, show O - (s : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) = O + (-s : ℂ) • 1 from by
        ext a b; simp [sub_eq_add_neg]]
      simp only [counterLift, siteOp_add, siteOp_smul, liftCnt, Matrix.kronecker_add, Matrix.kronecker_smul]
      ext a b; simp [sub_eq_add_neg]
    rw [hO_eq]
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single rr]
    · refine Finset.sum_congr rfl fun m' _ => ?_
      have hcond : ∀ q : Fin T × Fin M, q ≠ (j_star, i) →
          (e.symm (m, rr)).2 q = (e.symm (m', rr)).2 q := fun q hq => by simp [e, hq]
      rw [counterLift, liftCnt, Matrix.kroneckerMap_apply, siteOp_apply, ite_eq_left hcond]
      simp [e, Matrix.one_apply]
    · intro rr' _ hrr'
      refine Finset.sum_eq_zero fun m' _ => ?_
      by_cases hx : rr.1 = rr'.1
      · have hnot : ¬ ∀ q : Fin T × Fin M, q ≠ (j_star, i) →
            (e.symm (m, rr)).2 q = (e.symm (m', rr')).2 q := by
          intro hall; apply hrr'; refine Prod.ext hx.symm (funext fun ⟨q, hq⟩ => ?_)
          exact (by simpa [e, hq] using hall q hq : rr.2 ⟨q, hq⟩ = rr'.2 ⟨q, hq⟩).symm
        rw [counterLift, liftCnt, Matrix.kroneckerMap_apply, siteOp_apply, ite_eq_right hnot, mul_zero, zero_mul]
      · simp [counterLift, liftCnt, Matrix.kroneckerMap_apply, e, hx]
    · simp
  have hsum_ψ : ∑ rr : Rest, ‖WithLp.toLp 2 (fun m : Fin (N + 1) => ψ.ofLp (e.symm (m, rr)))‖ ^ 2 = 1 := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun p : Fin (N + 1) × Rest => ‖ψ.ofLp (e.symm p)‖ ^ 2),
      Equiv.sum_comp e.symm (fun p => ‖ψ.ofLp p‖ ^ 2), ← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  rw [hfiber_norm, hfiber_norm]
  calc ∑ rr : Rest, ‖WithLp.toLp 2 (((counterAbsZ N r β).mat - (s : ℂ) • 1) *ᵥ
            (fun m => ψ.ofLp (e.symm (m, rr))))‖ ^ 2
      ≤ ∑ rr : Rest, (‖WithLp.toLp 2 ((((Complex.I / (β : ℂ)) • counterAnn N r) - (s : ℂ) • 1) *ᵥ
            (fun m => ψ.ofLp (e.symm (m, rr))))‖ ^ 2 +
          ‖WithLp.toLp 2 (fun m => ψ.ofLp (e.symm (m, rr)))‖ ^ 2 * (s * (Real.sqrt r / β))) := by
        refine Finset.sum_le_sum fun rr _ => ?_
        let v : EuclideanSpace ℂ (Fin (N + 1)) := WithLp.toLp 2 fun m => ψ.ofLp (e.symm (m, rr))
        by_cases hv : ‖v‖ = 0
        · have hv0 : v = 0 := norm_eq_zero.mp hv
          have hv_fun : (fun m => ψ.ofLp (e.symm (m, rr))) = 0 := by
            funext m; exact congrFun (congrArg WithLp.ofLp hv0) m
          rw [hv_fun, Matrix.mulVec_zero, Matrix.mulVec_zero]
          simp
        · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
          let u : EuclideanSpace ℂ (Fin (N + 1)) := (‖v‖⁻¹ : ℝ) • v
          have hu_norm : ‖u‖ = 1 := by
            dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
              inv_mul_cancel₀ hv_pos.ne']
          have hscale : ∀ (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ),
              ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 * ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ^ 2 := by
            intro A
            have hA : WithLp.toLp 2 (A *ᵥ u.ofLp) = (‖v‖⁻¹ : ℝ) • WithLp.toLp 2 (A *ᵥ v.ofLp) := by
              ext m
              change (A *ᵥ ((‖v‖⁻¹ : ℝ) • v.ofLp)) m = (‖v‖⁻¹ : ℝ) • (A *ᵥ v.ofLp) m
              rw [Matrix.mulVec_smul]; rfl
            rw [hA, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
              mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hv_pos.ne'), one_mul]
          have hcr := count_readout_sq_error N hr hβ hs u hu_norm
          change ‖WithLp.toLp 2 (((counterAbsZ N r β).mat - (s : ℂ) • 1) *ᵥ v.ofLp)‖ ^ 2 ≤
            ‖WithLp.toLp 2 ((((Complex.I / (β : ℂ)) • counterAnn N r) - (s : ℂ) • 1) *ᵥ v.ofLp)‖ ^ 2 +
              ‖v‖ ^ 2 * (s * (Real.sqrt r / β))
          rw [hscale, hscale]
          nlinarith [sq_nonneg ‖v‖, hcr]
    _ = (∑ rr : Rest, ‖WithLp.toLp 2 ((((Complex.I / (β : ℂ)) • counterAnn N r) - (s : ℂ) • 1) *ᵥ
            (fun m => ψ.ofLp (e.symm (m, rr))))‖ ^ 2) +
          (∑ rr : Rest, ‖WithLp.toLp 2 (fun m => ψ.ofLp (e.symm (m, rr)))‖ ^ 2) * (s * (Real.sqrt r / β)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = _ := by rw [hsum_ψ, one_mul]

/-- Pure evolved state ket `|ψ_k(u)⟩ = W_k(u) (|φ⟩ ⊗ |0⟩)` of the retained-batch protocol. -/
def keepStateKet {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ)
    (φ : Ket (Fin B → d_reg)) (u : Fin T → ℝ) (k : ℕ) (hk : k ≤ T) :
    Ket (KeepSpace B M T N d_reg) where
  vec := keepPrefixUnitary B S b_star u k hk *ᵥ (ketTensor φ (keepCounterKet0 T M N)).vec
  normalized' := by
    have hU := keepPrefixUnitary_unitary B S (N := N) b_star u k hk
    let v0 : EuclideanSpace ℂ (KeepSpace B M T N d_reg) :=
      WithLp.toLp 2 (ketTensor φ (keepCounterKet0 T M N)).vec
    have hv0 : ‖v0‖ = 1 := by
      have hsq : ‖v0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; exact (ketTensor φ (keepCounterKet0 T M N)).normalized'
      nlinarith [norm_nonneg v0]
    have hnorm := norm_toEuclideanCLM_unitary hU v0
    rw [hv0] at hnorm
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (keepPrefixUnitary B S b_star u k hk) v0‖ ^ 2 = 1 := by
      rw [hnorm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Matrix.ofLp_toEuclideanCLM, v0] using hsq

open Classical in
/-- Schrödinger-frame analysis prediction operators `y_k(u)` (`app_keep.tex:65–66,80–84`). -/
def keepYOp (B : ℕ) {M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) (s : Fin M → ℝ) (u : Fin T → ℝ) :
    (k : ℕ) → k ≤ T → Fin M → Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ
  | 0, _, i => (s i : ℂ) • 1
  | k + 1, hk, i =>
      let j : Fin T := ⟨k, hk⟩
      if keepActive T b_star u j then
        let H_j := keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)
        let U_j := unitaryEvol H_j ((u j) ^ 2)
        U_j * runningAvg (fun r i' => heis H_j r (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i * U_jᴴ
      else
        keepYOp B S b_star s u k (Nat.le_of_succ_le hk) i

open Classical in
/-- Schrödinger-frame truncation-error operators `e_k(u)` (`app_keep.tex:80–84`). -/
def keepEOp (B : ℕ) {M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) (u : Fin T → ℝ) :
    (k : ℕ) → k ≤ T → Fin M → Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ
  | 0, _, _ => 0
  | k + 1, hk, i =>
      let j : Fin T := ⟨k, hk⟩
      if keepActive T b_star u j then
        let H_j := keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)
        let U_j := unitaryEvol H_j ((u j) ^ 2)
        let e_loc : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ :=
          Matrix.of fun a b =>
            -avgScalar (fun r => heis H_j r (counterLift j i (counterPi N) *
              liftData (batchAvgA B S i).mat) a b) ((u j) ^ 2)
        U_j * e_loc * U_jᴴ
      else
        keepEOp B S b_star u k (Nat.le_of_succ_le hk) i

lemma avgScalar_eq_integral_unit {f : ℝ → ℂ} (_hf : Continuous f) (t : ℝ) :
    avgScalar f t = ∫ v in (0 : ℝ)..1, f (v * t) := by
  unfold avgScalar
  by_cases ht : t = 0
  · subst ht; simp [intervalIntegral.integral_const]
  · rw [ite_eq_right ht]
    have hcomp := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1) f ht
    simp only [zero_mul, one_mul] at hcomp
    rw [hcomp]
    simp [Complex.real_smul]

lemma avgScalar_hermitian {d : Type} [Fintype d]
    {X : ℝ → Matrix d d ℂ} (hcont : Continuous X) (hH : ∀ s, (X s).IsHermitian) (t : ℝ) :
    (Matrix.of fun a b => avgScalar (fun s => X s a b) t).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  have hca : Continuous (fun s => X s b a) := (continuous_apply a).comp ((continuous_apply b).comp hcont)
  have hcb : Continuous (fun s => X s a b) := (continuous_apply b).comp ((continuous_apply a).comp hcont)
  rw [avgScalar_eq_integral_unit hca t, avgScalar_eq_integral_unit hcb t]
  have hstar : star (∫ v in (0 : ℝ)..1, X (v * t) b a) =
      ∫ v in (0 : ℝ)..1, star (X (v * t) b a) := by
    simpa using (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      ((hca.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1)).symm
  rw [hstar]
  refine intervalIntegral.integral_congr fun v _ => ?_
  exact congrFun (congrFun (hH (v * t)) a) b

lemma keepYOp_hermitian (B : ℕ) {M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) (s : Fin M → ℝ) (u : Fin T → ℝ)
    (k : ℕ) (hk : k ≤ T) (i : Fin M) :
    (keepYOp B S (N := N) b_star s u k hk i).IsHermitian := by
  induction k with
  | zero =>
    change ((s i : ℂ) • (1 : Matrix (KeepSpace B M T N d_reg) _ ℂ))ᴴ = (s i : ℂ) • 1
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  | succ n ih =>
    simp only [keepYOp]
    split_ifs
    · have hH_loc : (runningAvg (fun r i' => heis (keepPulseH B S (N := N) ⟨n, hk⟩
          (keepBetaRaw T u (⟨n, hk⟩ : Fin T).castSucc)) r (liftData (batchAvgA B S i').mat))
          ((u ⟨n, hk⟩) ^ 2) i).IsHermitian := by
        refine avgScalar_hermitian (continuous_heis _ _) (fun r => ?_) _
        show (heis _ r (liftData (batchAvgA B S i).mat))ᴴ = _
        unfold heis
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          liftData_conjTranspose, (batchAvgA B S i).H, Matrix.mul_assoc]
      show (_ * _ * _)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hH_loc, Matrix.mul_assoc]
    · exact ih (Nat.le_of_succ_le hk)

lemma keepEOp_hermitian (B : ℕ) {M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) (u : Fin T → ℝ)
    (k : ℕ) (hk : k ≤ T) (i : Fin M) :
    (keepEOp B S (N := N) b_star u k hk i).IsHermitian := by
  induction k with
  | zero => simp [keepEOp]
  | succ n ih =>
    simp only [keepEOp]
    split_ifs
    · have hPiA_H : (counterLift (B := B) (d_reg := d_reg) (⟨n, hk⟩ : Fin T) i (counterPi N) *
          liftData (batchAvgA B S i).mat).IsHermitian := by
        show (_ * _)ᴴ = _
        have hPiH : (counterPi N)ᴴ = counterPi N := by
          ext a b; by_cases h : a = b
          · subst h; simp only [counterPi, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]; split_ifs <;> simp
          · simp [counterPi, Matrix.conjTranspose_apply, h, Ne.symm h]
        rw [Matrix.conjTranspose_mul, counterLift_conjTranspose, hPiH, liftData_conjTranspose,
          (batchAvgA B S i).H, counterLift_comm_liftData]
      have hH_loc : (Matrix.of fun a b =>
          -avgScalar (fun r => heis (keepPulseH B S (N := N) ⟨n, hk⟩
            (keepBetaRaw T u (⟨n, hk⟩ : Fin T).castSucc)) r
            (counterLift ⟨n, hk⟩ i (counterPi N) * liftData (batchAvgA B S i).mat) a b)
            ((u ⟨n, hk⟩) ^ 2)).IsHermitian := by
        have hpos := avgScalar_hermitian (continuous_heis
            (keepPulseH B S (N := N) ⟨n, hk⟩ (keepBetaRaw T u (⟨n, hk⟩ : Fin T).castSucc))
            (counterLift (B := B) (d_reg := d_reg) ⟨n, hk⟩ i (counterPi N) *
              liftData (M := M) (T := T) (N := N) (batchAvgA B S i).mat)) (fun r => by
          show (heis (keepPulseH B S (N := N) ⟨n, hk⟩ (keepBetaRaw T u (⟨n, hk⟩ : Fin T).castSucc)) r
            (counterLift (B := B) (d_reg := d_reg) ⟨n, hk⟩ i (counterPi N) *
              liftData (M := M) (T := T) (N := N) (batchAvgA B S i).mat))ᴴ = _
          unfold heis
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            hPiA_H, ← Matrix.mul_assoc]) ((u ⟨n, hk⟩) ^ 2)
        ext a b
        have := congrFun (congrFun hpos a) b
        simpa [Matrix.conjTranspose_apply] using congrArg Neg.neg this
      show (_ * _ * _)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hH_loc, Matrix.mul_assoc]
    · exact ih (Nat.le_of_succ_le hk)

lemma keepYOp_dep (B : ℕ) {M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) (s : Fin M → ℝ) {u v : Fin T → ℝ}
    (k : ℕ) (hk : k ≤ T) (huv : ∀ a : Fin T, a.val < k → u a = v a) (i : Fin M) :
    keepYOp B S (N := N) b_star s u k hk i = keepYOp B S (N := N) b_star s v k hk i := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [keepYOp]
    have hact := keepActive_dep (b_star := b_star) (j := ⟨n, hk⟩) fun a ha => huv a (by dsimp at ha; omega)
    have hβ : keepBetaRaw T u (⟨n, hk⟩ : Fin T).castSucc =
        keepBetaRaw T v (⟨n, hk⟩ : Fin T).castSucc :=
      keepBetaRaw_dep fun a ha => huv a (by simp only [Fin.val_castSucc] at ha; omega)
    have huj : u ⟨n, hk⟩ = v ⟨n, hk⟩ := huv ⟨n, hk⟩ (by dsimp; omega)
    by_cases h : keepActive T b_star u ⟨n, hk⟩
    · rw [ite_eq_left h, ite_eq_left (hact.mp h), hβ, huj]
    · rw [ite_eq_right h, ite_eq_right (fun hv => h (hact.mpr hv))]
      exact ih (Nat.le_of_succ_le hk) fun a ha => huv a (by omega)

lemma keepYOp_freeze (B : ℕ) {M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) (s : Fin M → ℝ) (u : Fin T → ℝ)
    {j_star : Fin T} (hcross : keepCrossing T b_star u = some j_star) :
    ∀ (k : ℕ) (hk : k ≤ T), j_star.val + 1 ≤ k →
      keepYOp B S (N := N) b_star s u k hk =
        keepYOp B S (N := N) b_star s u (j_star.val + 1) j_star.isLt := by
  have ⟨_, hge⟩ := keepCrossing_eq_some_iff.mp hcross
  intro k hk hjk
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases heq : n = j_star.val
    · subst heq; rfl
    · have hlt : j_star.val < n := by omega
      have hnot : ¬ keepActive T b_star u ⟨n, hk⟩ := fun hact => by linarith [hact j_star hlt]
      funext i
      simp only [keepYOp, ite_eq_right hnot]
      exact congrFun (ih (Nat.le_of_succ_le hk) (by omega)) i

open scoped Matrix.Norms.L2Operator in
/-- Occupation-tail bound `‖heis H_k s (Π_{j₀, i₀} A_{i₀}) *ᵥ ψ_k‖ ≤ (1 / 256)^T` during
    either pulse `j₀` (1st use) or pulse `j₀ + 1` (2nd use). -/
lemma keepPulse_piA_tail {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (hB : 0 < B) (hT : 1 ≤ T) (S : Fin M → HermitianMat d_reg ℂ)
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 1)
    {b_star : ℝ} (hb : 1 ≤ b_star)
    (hN_rb : (64 : ℝ) * 4096 * b_star ^ 2 ≤ (N : ℝ))
    (hN_T : 16 * T ≤ N)
    (φ : Ket (Fin B → d_reg)) {u : Fin T → ℝ} (hu : ∀ j, u j ∈ Ioc (0 : ℝ) 1)
    (j j₀ : Fin T) (i₀ : Fin M)
    (huse : j = j₀ ∨ j₀.val + 1 = j.val)
    (hact : keepActive T b_star u j)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let H_j := keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)
    let ψ_j := keepStateKet S b_star φ u j.val j.isLt.le
    ‖WithLp.toLp 2 (heis H_j s (counterLift j₀ i₀ (counterPi N) *
        liftData (batchAvgA B S i₀).mat) *ᵥ ψ_j.vec)‖ ≤ (1 / 256 : ℝ) ^ T := by
  intro H_j ψ_j
  let level : KeepSpace B M T N d_reg → ℕ := fun p => (p.2 (j₀, i₀)).val
  have hu_pos : ∀ a, 0 < u a := fun a => (hu a).1
  have hAi_norm : ‖(batchAvgA B S i₀).mat‖ ≤ 1 := by
    have ⟨h0, h1, _⟩ := batchAvgA_bounds hB S hS i₀
    exact l2_opNorm_le_one_of_zero_le_le_one _ h0 h1
  -- Pull out `U_j(s)†` (unitary), commute `A_{i₀}` to the left (norm ≤ 1), identify `Π_{j₀,i₀} = (N+1) projGe level N`
  let v_s : EuclideanSpace ℂ (KeepSpace B M T N d_reg) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H_j s) (WithLp.toLp 2 ψ_j.vec)
  have hnorm_reduce :
      ‖WithLp.toLp 2 (heis H_j s (counterLift j₀ i₀ (counterPi N) *
          liftData (batchAvgA B S i₀).mat) *ᵥ ψ_j.vec)‖ ≤
        ((N + 1 : ℕ) : ℝ) * occNorm level N v_s := by
    have hU : (unitaryEvol H_j s)ᴴ ∈ Matrix.unitaryGroup _ ℂ := by
      rw [unitaryEvol_conjTranspose]; exact unitaryEvol_unitary H_j (-s)
    have h1 : WithLp.toLp 2 (heis H_j s (counterLift j₀ i₀ (counterPi N) *
          liftData (batchAvgA B S i₀).mat) *ᵥ ψ_j.vec) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H_j s)ᴴ
          (WithLp.toLp 2 (liftData (batchAvgA B S i₀).mat *ᵥ
            (WithLp.toLp 2 (counterLift j₀ i₀ (counterPi N) *ᵥ v_s.ofLp)).ofLp)) := by
      unfold heis
      rw [counterLift_comm_liftData]
      ext p
      simp [v_s, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, norm_toEuclideanCLM_unitary hU]
    have hA_le := norm_liftData_mulVec_le (M := M) (T := T) (N := N) (batchAvgA B S i₀).mat
      (WithLp.toLp 2 (counterLift j₀ i₀ (counterPi N) *ᵥ v_s.ofLp))
    have hPi_eq : counterLift (B := B) (d_reg := d_reg) j₀ i₀ (counterPi N) =
        (((N + 1 : ℕ) : ℝ) : ℂ) • projGe level N := by
      ext ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
      simp only [counterLift, liftCnt, Matrix.kroneckerMap_apply, Matrix.one_apply, siteOp_apply,
        counterPi, Matrix.diagonal_apply, Matrix.smul_apply, projGe, smul_eq_mul, Prod.mk.injEq]
      by_cases hx : x₁ = x₂
      · subst hx
        by_cases hc : c₁ = c₂
        · subst hc
          have hiff : (c₁ (j₀, i₀)).val = N ↔ N ≤ (c₁ (j₀, i₀)).val := by
            have := (c₁ (j₀, i₀)).isLt; omega
          simp [level, hiff]
        · simp only [↓reduceIte, one_mul, hc, and_false, mul_zero]
          by_cases hrest : ∀ q, q ≠ (j₀, i₀) → c₁ q = c₂ q
          · have hne : c₁ (j₀, i₀) ≠ c₂ (j₀, i₀) := by
              intro h; apply hc; funext q
              by_cases hq : q = (j₀, i₀)
              · subst hq; exact h
              · exact hrest q hq
            rw [ite_eq_left hrest, ite_eq_right hne]
          · rw [ite_eq_right hrest]
      · simp [hx]
    have hPi_norm : ‖WithLp.toLp 2 (counterLift j₀ i₀ (counterPi N) *ᵥ v_s.ofLp)‖ =
        ((N + 1 : ℕ) : ℝ) * occNorm level N v_s := by
      rw [hPi_eq]
      have hsm : WithLp.toLp 2 (((((N + 1 : ℕ) : ℝ) : ℂ) • projGe level N) *ᵥ v_s.ofLp) =
          (((N + 1 : ℕ) : ℝ) : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe level N) v_s := by
        ext p; simp [Matrix.ofLp_toEuclideanCLM, Matrix.smul_mulVec]
      rw [hsm, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rfl
    rw [hPi_norm] at hA_le
    calc ‖WithLp.toLp 2 (liftData (batchAvgA B S i₀).mat *ᵥ
            (WithLp.toLp 2 (counterLift j₀ i₀ (counterPi N) *ᵥ v_s.ofLp)).ofLp)‖
        ≤ ‖(batchAvgA B S i₀).mat‖ * (((N + 1 : ℕ) : ℝ) * occNorm level N v_s) := hA_le
      _ ≤ 1 * (((N + 1 : ℕ) : ℝ) * occNorm level N v_s) :=
          mul_le_mul_of_nonneg_right hAi_norm (mul_nonneg (by positivity) (norm_nonneg _))
      _ = ((N + 1 : ℕ) : ℝ) * occNorm level N v_s := one_mul _
  -- State `ψ_{j₀}` has `level = 0` because `keepPrefixUnitary u j₀` commutes with counter `(j₀, i₀)`
  let ψ_j0 : EuclideanSpace ℂ (KeepSpace B M T N d_reg) :=
    WithLp.toLp 2 (keepStateKet S (N := N) b_star φ u j₀.val j₀.isLt.le).vec
  have hψ_j0_norm : ‖ψ_j0‖ ≤ 1 := by
    have hsq : ‖ψ_j0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; exact (keepStateKet S (N := N) b_star φ u j₀.val j₀.isLt.le).normalized'
    nlinarith [norm_nonneg ψ_j0]
  have hψ_j0_zero : ∀ p, level p ≠ 0 → ψ_j0.ofLp p = 0 := by
    let P0 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Matrix.diagonal fun a => if a.val = 0 then 1 else 0
    have hP0_ket0 : counterLift (B := B) (d_reg := d_reg) j₀ i₀ P0 *ᵥ
        (ketTensor φ (keepCounterKet0 T M N)).vec = (ketTensor φ (keepCounterKet0 T M N)).vec := by
      ext ⟨x, c⟩
      simp only [Matrix.mulVec, dotProduct, counterLift, liftCnt, Matrix.kroneckerMap_apply,
        Matrix.one_apply, siteOp_apply, P0, Matrix.diagonal_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single c]
        · simp only [↓reduceIte, ketTensor, keepCounterKet0]
          by_cases hc0 : ∀ q, (c q).val = 0
          · simp [hc0]
          · rw [ite_eq_right hc0, mul_zero, mul_zero]
        · intro c' _ hc'
          by_cases hrest : ∀ q, q ≠ (j₀, i₀) → c q = c' q
          · have hne : c (j₀, i₀) ≠ c' (j₀, i₀) := by
              intro h; apply hc'; funext q
              by_cases hq : q = (j₀, i₀)
              · subst hq; exact h.symm
              · exact (hrest q hq).symm
            rw [ite_eq_left hrest, ite_eq_right hne, zero_mul]
          · rw [ite_eq_right hrest, zero_mul]
        · simp
      · intro x' _ hx'; exact Finset.sum_eq_zero fun c' _ => by simp [Ne.symm hx']
      · simp
    have hP0_ψ : counterLift (B := B) (d_reg := d_reg) j₀ i₀ P0 *ᵥ ψ_j0.ofLp = ψ_j0.ofLp := by
      change counterLift j₀ i₀ P0 *ᵥ (keepPrefixUnitary B S b_star u j₀.val j₀.isLt.le *ᵥ _) = _
      rw [Matrix.mulVec_mulVec, ← keepPrefixUnitary_comm_future B S b_star u j₀.isLt.le le_rfl i₀ P0,
        ← Matrix.mulVec_mulVec, hP0_ket0]
      rfl
    intro ⟨x, c⟩ hne0
    have hval := congrFun hP0_ψ (x, c)
    have hlhs0 : (counterLift (B := B) (d_reg := d_reg) j₀ i₀ P0 *ᵥ ψ_j0.ofLp) (x, c) = 0 := by
      simp only [Matrix.mulVec, dotProduct, counterLift, liftCnt, Matrix.kroneckerMap_apply,
        Matrix.one_apply, siteOp_apply, P0, Matrix.diagonal_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun c' _ => ?_
      dsimp [level] at hne0
      by_cases h1 : c (j₀, i₀) = c' (j₀, i₀)
      · rw [ite_eq_left h1, ite_eq_right hne0]; simp
      · rw [ite_eq_right h1]; simp
    rw [hlhs0] at hval
    exact hval.symm
  -- Apply `lem_occupation` (1st use) or `two_pulse_occupation` (2nd use) + `occNorm_tail_of_factorial_bound`
  have hocc_bd : occNorm level N v_s ≤ (2 * (b_star * Real.sqrt 4096)) ^ N / Real.sqrt (Nat.factorial N : ℝ) := by
    have hβj_le : keepBetaRaw T u j.castSucc ≤ b_star := (keepActive_lt_bstar hT hb hact).le
    have hβj_nn : 0 ≤ keepBetaRaw T u j.castSucc := (keepBetaRaw_pos hu_pos _).le
    have ⟨hHj_tri, hHj_blk⟩ := keepPulseH_counter_block (N := N) hB S hS j j₀ i₀ hβj_nn hβj_le
    rcases huse with rfl | hsucc
    · -- 1st use (`j = j₀`)
      have h1 := lem_occupation H_j level ψ_j0 hψ_j0_norm hψ_j0_zero hHj_tri (by positivity) hHj_blk N hs0
      have hat : (b_star * Real.sqrt 4096 * s) ^ N ≤ (2 * (b_star * Real.sqrt 4096)) ^ N := by
        refine pow_le_pow_left₀ (by positivity) ?_ N
        have ha : 0 ≤ b_star * Real.sqrt 4096 := by positivity
        nlinarith
      exact h1.trans (div_le_div_of_nonneg_right hat (Real.sqrt_nonneg _))
    · -- 2nd use (`j = j₀ + 1`)
      have hact0 : keepActive T b_star u j₀ := keepActive_mono (by omega) hact
      have hβ0_le : keepBetaRaw T u j₀.castSucc ≤ b_star := (keepActive_lt_bstar hT hb hact0).le
      have hβ0_nn : 0 ≤ keepBetaRaw T u j₀.castSucc := (keepBetaRaw_pos hu_pos _).le
      let H_j0 := keepPulseH B S (N := N) j₀ (keepBetaRaw T u j₀.castSucc)
      have ⟨hH0_tri, hH0_blk⟩ := keepPulseH_counter_block (N := N) hB S hS j₀ j₀ i₀ hβ0_nn hβ0_le
      have hψ_step : WithLp.toLp 2 ψ_j.vec =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H_j0 ((u j₀) ^ 2)) ψ_j0 := by
        ext p
        have hstep_U : keepPrefixUnitary B S (N := N) b_star u j.val j.isLt.le =
            unitaryEvol H_j0 ((u j₀) ^ 2) * keepPrefixUnitary B S (N := N) b_star u j₀.val j₀.isLt.le := by
          have hU_congr : ∀ {a b : ℕ} (ha : a ≤ T) (hb : b ≤ T), a = b →
              keepPrefixUnitary B S (N := N) b_star u a ha =
                keepPrefixUnitary B S (N := N) b_star u b hb := by
            rintro a _ ha hb rfl; rfl
          rw [hU_congr j.isLt.le (by omega) hsucc.symm]
          simp only [keepPrefixUnitary, keepEffTime, ite_eq_left hact0]
          rfl
        change (keepPrefixUnitary B S (N := N) b_star u j.val j.isLt.le *ᵥ _) p = _
        rw [hstep_U]
        simp [ψ_j0, keepStateKet, Matrix.mulVec_mulVec]
      have hvs_eq : v_s = Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H_j s)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H_j0 ((u j₀) ^ 2)) ψ_j0) := by
        change Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H_j s) (WithLp.toLp 2 ψ_j.vec) = _
        rw [hψ_step]
      rw [hvs_eq]
      have h2 := two_pulse_occupation H_j0 H_j level ψ_j0 hψ_j0_norm hψ_j0_zero
        hH0_tri hHj_tri (by positivity) hH0_blk hHj_blk N (sq_nonneg (u j₀)) hs0
      have hsum_t : (u j₀) ^ 2 + s ≤ 2 := by
        have hu1 : (u j₀) ^ 2 ≤ 1 := by nlinarith [(hu j₀).1, (hu j₀).2]
        linarith
      have hat : (b_star * Real.sqrt 4096 * ((u j₀) ^ 2 + s)) ^ N ≤ (2 * (b_star * Real.sqrt 4096)) ^ N := by
        refine pow_le_pow_left₀ (by positivity) ?_ N
        have ha : 0 ≤ b_star * Real.sqrt 4096 := by positivity
        nlinarith
      exact h2.trans (div_le_div_of_nonneg_right hat (Real.sqrt_nonneg _))
  have htail := occNorm_tail_of_factorial_bound (by norm_num : (0 : ℝ) < 4096) (by linarith) hT
    hN_rb hN_T hocc_bd
  have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hnorm_reduce
  exact hnorm_reduce.trans htail

/-- Schrödinger-frame readout relation from `keep_split_bound` on active pulse `j`:
    `((i / β_{j+1}) a_{j,i}) |ψ_{j+1}⟩ = (y_{j+1, i} + e_{j+1, i}) |ψ_{j+1}⟩`
    and `‖e_{j+1, i} |ψ_{j+1}⟩‖ ≤ (1 / 256)^T`. -/
lemma keepYOp_calY_rel {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (hB : 0 < B) (hT : 1 ≤ T) (S : Fin M → HermitianMat d_reg ℂ)
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 1)
    {b_star : ℝ} (hb : 1 ≤ b_star) (s : Fin M → ℝ)
    (hN_rb : (64 : ℝ) * 4096 * b_star ^ 2 ≤ (N : ℝ))
    (hN_T : 16 * T ≤ N)
    (φ : Ket (Fin B → d_reg)) {u : Fin T → ℝ} (hu : ∀ j, u j ∈ Ioc (0 : ℝ) 1)
    (j : Fin T) (hact : keepActive T b_star u j) :
    let ψ_next := keepStateKet S (N := N) b_star φ u (j.val + 1) j.isLt
    let y_next := keepYOp B S (N := N) b_star s u (j.val + 1) j.isLt
    let e_next := keepEOp B S (N := N) b_star u (j.val + 1) j.isLt
    (∀ i : Fin M,
      counterLift (B := B) (d_reg := d_reg) j i
        ((Complex.I / (keepBetaRaw T u j.succ : ℂ)) • counterAnn N 4096) *ᵥ ψ_next.vec =
        (y_next i + e_next i) *ᵥ ψ_next.vec) ∧
    (∀ i : Fin M, ‖WithLp.toLp 2 (e_next i *ᵥ ψ_next.vec)‖ ≤ (1 / 256 : ℝ) ^ T) := by
  intro ψ_next y_next e_next
  have hu_pos : ∀ a, 0 < u a := fun a => (hu a).1
  let β_j : ℝ := keepBetaRaw T u j.castSucc
  let t_j : ℝ := (u j) ^ 2
  have hβ_pos : 0 < β_j := keepBetaRaw_pos hu_pos _
  have ht_pos : 0 < t_j := sq_pos_of_pos (hu_pos j)
  let H_j := keepPulseH B S (N := N) j β_j
  let U_j := unitaryEvol H_j t_j
  have hUj_mem := unitaryEvol_unitary H_j t_j
  have hUj'Uj : U_jᴴ * U_j = 1 := (Matrix.mem_unitaryGroup_iff').mp hUj_mem
  have hUjUj' : U_j * U_jᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hUj_mem
  let ψ_j : EuclideanSpace ℂ (KeepSpace B M T N d_reg) :=
    WithLp.toLp 2 (keepStateKet S (N := N) b_star φ u j.val j.isLt.le).vec
  have hψ_step : ψ_next.vec = U_j *ᵥ ψ_j.ofLp := by
    change keepPrefixUnitary B S (N := N) b_star u (j.val + 1) j.isLt *ᵥ _ = _
    simp only [keepPrefixUnitary, keepEffTime, ite_eq_left hact]
    rw [← Matrix.mulVec_mulVec]; rfl
  -- Verify `keep_split_bound` hypotheses for layer `j`
  have hcalY0 : ∀ i : Fin M,
      (counterLift (B := B) (d_reg := d_reg) j i (counterY N 4096) +
        Complex.I • counterLift j i (counterZ N 4096)) *ᵥ ψ_j.ofLp = 0 := by
    intro i
    have hcomb : counterLift (B := B) (d_reg := d_reg) j i (counterY N 4096) +
        Complex.I • counterLift j i (counterZ N 4096) = counterLift j i (counterCalY N 4096) := by
      simp [counterLift, counterCalY, siteOp_add, siteOp_smul, liftCnt, Matrix.kronecker_add, Matrix.kronecker_smul]
    rw [hcomb]
    change counterLift j i (counterCalY N 4096) *ᵥ (keepPrefixUnitary B S b_star u j.val j.isLt.le *ᵥ _) = 0
    rw [Matrix.mulVec_mulVec, ← keepPrefixUnitary_comm_future B S b_star u j.isLt.le le_rfl i _,
      ← Matrix.mulVec_mulVec]
    have h0 : counterLift (B := B) (d_reg := d_reg) j i (counterCalY N 4096) *ᵥ
        (ketTensor φ (keepCounterKet0 T M N)).vec = 0 := by
      ext ⟨x, c⟩
      simp only [Matrix.mulVec, dotProduct, counterLift, liftCnt, Matrix.kroneckerMap_apply,
        Matrix.one_apply, siteOp_apply, Fintype.sum_prod_type, Pi.zero_apply]
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, one_mul]
        let c0 : KeepCnt T M N := fun _ => ⟨0, Nat.succ_pos N⟩
        rw [Finset.sum_eq_single c0]
        · by_cases hrest : ∀ q, q ≠ (j, i) → c q = c0 q
          · rw [ite_eq_left hrest]
            have hcal0 : counterCalY N 4096 (c (j, i)) (c0 (j, i)) = 0 := by
              have hv := congrFun (counterCalY_mulVec_ket0 N 4096) (c (j, i))
              simp only [Matrix.mulVec, dotProduct, counterKet0, Pi.zero_apply] at hv
              rw [Finset.sum_eq_single (⟨0, Nat.succ_pos N⟩ : Fin (N + 1))] at hv
              · simpa [c0] using hv
              · intro m _ hm; have hne : m.val ≠ 0 := fun h => hm (Fin.ext h); simp [hne]
              · simp
            rw [hcal0, zero_mul]
          · rw [ite_eq_right hrest, zero_mul]
        · intro c' _ hc'
          have hne : ¬ ∀ q, (c' q).val = 0 := by intro h; apply hc'; funext q; exact Fin.ext (h q)
          rw [ketTensor, keepCounterKet0]
          dsimp only
          rw [ite_eq_right hne, mul_zero, mul_zero]
        · simp
      · intro x' _ hx'; exact Finset.sum_eq_zero fun c' _ => by simp [Ne.symm hx']
      · simp
    rw [h0, Matrix.mulVec_zero]
  have hZ_comm : ∀ i : Fin M, H_j.mat * counterLift j i (counterZ N 4096) =
      counterLift j i (counterZ N 4096) * H_j.mat := by
    intro i
    change (keepPulseH B S (N := N) j β_j).mat * counterLift j i (counterZ N 4096) =
      counterLift j i (counterZ N 4096) * (keepPulseH B S (N := N) j β_j).mat
    rw [keepPulseH_mat]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Matrix.mul_sum,
      Finset.sum_mul, Matrix.mul_sum]
    have h1 : (∑ i' : Fin M,
        (counterLift (B := B) (d_reg := d_reg) j i' (counterZ N 4096) +
          if hj : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i' (counterY N 4096) else 0) *
          liftData (batchAvgA B S i').mat * counterLift j i (counterZ N 4096)) =
        ∑ i' : Fin M,
        counterLift j i (counterZ N 4096) *
        ((counterLift (B := B) (d_reg := d_reg) j i' (counterZ N 4096) +
          if hj : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i' (counterY N 4096) else 0) *
          liftData (batchAvgA B S i').mat) := by
      refine Finset.sum_congr rfl fun i' _ => ?_
      have hcomm_C : (counterLift (B := B) (d_reg := d_reg) j i' (counterZ N 4096) +
          if hj : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i' (counterY N 4096) else 0) *
          counterLift j i (counterZ N 4096) =
          counterLift j i (counterZ N 4096) *
          (counterLift (B := B) (d_reg := d_reg) j i' (counterZ N 4096) +
          if hj : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i' (counterY N 4096) else 0) := by
        rw [Matrix.add_mul, Matrix.mul_add]
        have hz_c : counterLift (B := B) (d_reg := d_reg) j i' (counterZ N 4096) *
            counterLift j i (counterZ N 4096) =
            counterLift j i (counterZ N 4096) * counterLift j i' (counterZ N 4096) := by
          by_cases hii : i' = i
          · subst hii; rfl
          · exact counterLift_comm_diff (fun h => hii (congrArg Prod.snd h)) _ _
        rw [hz_c]
        refine congrArg (fun X => counterLift j i (counterZ N 4096) * counterLift j i' (counterZ N 4096) + X) ?_
        split_ifs with hj0
        · have hne : ((⟨j.val - 1, by omega⟩ : Fin T), i') ≠ (j, i) := by
            intro h; have := congrArg (fun p : Fin T × Fin M => p.1.val) h; dsimp at this; omega
          exact counterLift_comm_diff hne _ _
        · simp
      rw [Matrix.mul_assoc, ← counterLift_comm_liftData j i (counterZ N 4096), ← Matrix.mul_assoc,
        hcomm_C, Matrix.mul_assoc]
    have h2 : (∑ i' : Fin M, liftData (M := M) (T := T) (N := N) (batchAvgD B S i').mat *
          counterLift j i (counterZ N 4096)) =
        ∑ i' : Fin M, counterLift j i (counterZ N 4096) * liftData (batchAvgD B S i').mat :=
      Finset.sum_congr rfl fun i' _ => (counterLift_comm_liftData j i _ _).symm
    rw [h1, h2]
  have hY_comm : ∀ i : Fin M,
      Complex.I • (H_j.mat * counterLift j i (counterY N 4096) -
        counterLift j i (counterY N 4096) * H_j.mat) =
      ((2 * 4096 * β_j : ℝ) : ℂ) •
        ((1 - counterLift j i (counterPi N)) * liftData (batchAvgA B S i).mat) := by
    intro i
    have hD_comm : (∑ i' : Fin M, liftData (M := M) (T := T) (N := N) (batchAvgD B S i').mat) *
        counterLift j i (counterY N 4096) =
        counterLift j i (counterY N 4096) * ∑ i' : Fin M, liftData (batchAvgD B S i').mat := by
      rw [Finset.sum_mul, Matrix.mul_sum]
      exact Finset.sum_congr rfl fun i' _ => (counterLift_comm_liftData j i _ _).symm
    have hcomm_sum :
        (∑ i' : Fin M, (counterLift (B := B) (d_reg := d_reg) j i' (counterZ N 4096) +
          if hj : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i' (counterY N 4096) else 0) *
            liftData (batchAvgA B S i').mat) * counterLift j i (counterY N 4096) -
        counterLift j i (counterY N 4096) *
          (∑ i' : Fin M, (counterLift j i' (counterZ N 4096) +
            if hj : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i' (counterY N 4096) else 0) *
              liftData (batchAvgA B S i').mat) =
        (counterLift j i (counterZ N 4096 * counterY N 4096 - counterY N 4096 * counterZ N 4096)) *
          liftData (batchAvgA B S i).mat := by
      rw [Finset.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add]
        have h1 : counterLift (B := B) (d_reg := d_reg) j i (counterZ N 4096) *
            liftData (M := M) (T := T) (N := N) (batchAvgA B S i).mat * counterLift j i (counterY N 4096) =
            (counterLift j i (counterZ N 4096) * counterLift j i (counterY N 4096)) *
              liftData (batchAvgA B S i).mat := by
          rw [Matrix.mul_assoc, ← counterLift_comm_liftData j i (counterY N 4096), ← Matrix.mul_assoc]
        have hy_comm : (if hj : 0 < j.val then
            counterLift (B := B) (d_reg := d_reg) ⟨j.val - 1, by omega⟩ i (counterY N 4096) else 0) *
            counterLift j i (counterY N 4096) =
            counterLift j i (counterY N 4096) *
            (if hj : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i (counterY N 4096) else 0) := by
          split_ifs with hj
          · have hne : ((⟨j.val - 1, by omega⟩ : Fin T), i) ≠ (j, i) := by
              intro h; have := congrArg (fun p : Fin T × Fin M => p.1.val) h; dsimp at this; omega
            exact counterLift_comm_diff hne _ _
          · simp
        have h2 : (if hj : 0 < j.val then
            counterLift (B := B) (d_reg := d_reg) ⟨j.val - 1, by omega⟩ i (counterY N 4096) else 0) *
            liftData (M := M) (T := T) (N := N) (batchAvgA B S i).mat * counterLift j i (counterY N 4096) =
            (counterLift j i (counterY N 4096) *
              if hj : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i (counterY N 4096) else 0) *
              liftData (batchAvgA B S i).mat := by
          rw [Matrix.mul_assoc, ← counterLift_comm_liftData j i (counterY N 4096), ← Matrix.mul_assoc, hy_comm]
        rw [h1, h2, ← Matrix.mul_assoc (counterLift j i (counterY N 4096)),
          ← Matrix.mul_assoc (counterLift j i (counterY N 4096)),
          ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.sub_mul]
        have hsub : counterLift (B := B) (d_reg := d_reg) j i (counterZ N 4096) *
            counterLift j i (counterY N 4096) +
            counterLift j i (counterY N 4096) *
              (if hj : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i (counterY N 4096) else 0) -
            (counterLift j i (counterY N 4096) * counterLift j i (counterZ N 4096) +
              counterLift j i (counterY N 4096) *
                (if hj : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i (counterY N 4096) else 0)) =
            counterLift j i (counterZ N 4096 * counterY N 4096 - counterY N 4096 * counterZ N 4096) := by
          rw [counterLift_mul_same, counterLift_mul_same,
            show counterZ N 4096 * counterY N 4096 - counterY N 4096 * counterZ N 4096 =
              counterZ N 4096 * counterY N 4096 + (-1 : ℂ) • (counterY N 4096 * counterZ N 4096) from by
                ext a b; simp [sub_eq_add_neg]]
          simp only [counterLift, siteOp_add, siteOp_smul, liftCnt, Matrix.kronecker_add, Matrix.kronecker_smul]
          ext a b; simp; ring
        rw [hsub]
      · intro i' _ hi'
        have hne1 : (j, i') ≠ (j, i) := fun h => hi' (congrArg Prod.snd h)
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add]
        have h1 : counterLift (B := B) (d_reg := d_reg) j i' (counterZ N 4096) *
            liftData (M := M) (T := T) (N := N) (batchAvgA B S i').mat * counterLift j i (counterY N 4096) =
            counterLift j i (counterY N 4096) *
              (counterLift j i' (counterZ N 4096) * liftData (batchAvgA B S i').mat) := by
          rw [Matrix.mul_assoc, ← counterLift_comm_liftData j i (counterY N 4096), ← Matrix.mul_assoc,
            counterLift_comm_diff hne1, Matrix.mul_assoc]
        have hy_c : (if hj : 0 < j.val then
            counterLift (B := B) (d_reg := d_reg) ⟨j.val - 1, by omega⟩ i' (counterY N 4096) else 0) *
            counterLift j i (counterY N 4096) =
            counterLift j i (counterY N 4096) *
            (if hj : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i' (counterY N 4096) else 0) := by
          split_ifs with hj
          · have hne2 : ((⟨j.val - 1, by omega⟩ : Fin T), i') ≠ (j, i) := fun h => hi' (congrArg Prod.snd h)
            exact counterLift_comm_diff hne2 _ _
          · simp
        have h2 : (if hj : 0 < j.val then
            counterLift (B := B) (d_reg := d_reg) ⟨j.val - 1, by omega⟩ i' (counterY N 4096) else 0) *
            liftData (M := M) (T := T) (N := N) (batchAvgA B S i').mat * counterLift j i (counterY N 4096) =
            counterLift j i (counterY N 4096) *
              ((if hj : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i' (counterY N 4096) else 0) *
                liftData (batchAvgA B S i').mat) := by
          rw [Matrix.mul_assoc, ← counterLift_comm_liftData j i (counterY N 4096), ← Matrix.mul_assoc,
            hy_c, Matrix.mul_assoc]
        rw [h1, h2, sub_self]
      · simp
    have hcomm_ZY : counterZ N 4096 * counterY N 4096 - counterY N 4096 * counterZ N 4096 =
        (-2 * Complex.I * (4096 : ℂ)) • (1 - counterPi N) := by
      have hc := counter_commutator N (r := 4096) (by norm_num)
      ext a b
      have := congrFun (congrFun hc a) b
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_ofNat] at this ⊢
      linear_combination -this
    have hH_sub : H_j.mat * counterLift j i (counterY N 4096) -
        counterLift j i (counterY N 4096) * H_j.mat =
        ((β_j : ℝ) : ℂ) • (counterLift j i (counterZ N 4096 * counterY N 4096 - counterY N 4096 * counterZ N 4096) *
          liftData (batchAvgA B S i).mat) := by
      change (keepPulseH B S (N := N) j β_j).mat * counterLift j i (counterY N 4096) -
        counterLift j i (counterY N 4096) * (keepPulseH B S (N := N) j β_j).mat = _
      rw [keepPulseH_mat]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, hD_comm]
      have halg : ∀ X Y Z : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ,
          (X - Z) - (Y - Z) = X - Y := fun X Y Z => by abel
      rw [halg, ← smul_sub, hcomm_sum]
    rw [hH_sub, hcomm_ZY, show (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) - counterPi N =
        1 + (-1 : ℂ) • counterPi N from by ext a b; simp [sub_eq_add_neg]]
    simp only [counterLift, siteOp_smul, siteOp_add, siteOp_one, liftCnt,
      Matrix.kronecker_smul, Matrix.kronecker_add, Matrix.one_kronecker_one]
    rw [show Matrix.kroneckerMap (fun x1 x2 => x1 * x2)
        (1 : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) (siteOp (j, i) (counterPi N)) =
        counterLift j i (counterPi N) from rfl]
    simp only [Matrix.smul_mul, smul_smul]
    ext a b
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    linear_combination -2 * 4096 * (β_j : ℂ) * ((1 : Matrix _ _ ℂ) a k - counterLift j i (counterPi N) a k) *
      liftData (batchAvgA B S i).mat k b * hI2
  have htail : ∀ i : Fin M, ∀ r ∈ Icc (0 : ℝ) t_j,
      ‖WithLp.toLp 2 (heis H_j r (counterLift j i (counterPi N) *
        liftData (batchAvgA B S i).mat) *ᵥ ψ_j.ofLp)‖ ≤ (1 / 256 : ℝ) ^ T := by
    intro i r hr
    have hr1 : r ≤ 1 := hr.2.trans (by dsimp [t_j]; nlinarith [(hu j).1, (hu j).2])
    exact keepPulse_piA_tail hB hT S hS hb hN_rb hN_T φ hu j j i (Or.inl rfl) hact hr.1 hr1
  have ⟨hvec, he_bd, _⟩ := keep_split_bound H_j
    (fun i => counterLift j i (counterY N 4096))
    (fun i => counterLift j i (counterZ N 4096))
    (fun i => counterLift j i (counterPi N))
    (fun i => liftData (batchAvgA B S i).mat)
    (by norm_num : (0 : ℝ) < 4096) hβ_pos ht_pos (by positivity) ψ_j hcalY0 hZ_comm hY_comm htail
  have hβ_next : 4096 * t_j * β_j = keepBetaRaw T u j.succ := (keepBetaRaw_succ T u j).symm
  have hZ_heis : ∀ i : Fin M, heis H_j t_j (counterLift j i (counterZ N 4096)) =
      counterLift j i (counterZ N 4096) := by
    intro i
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := KeepSpace B M T N d_reg)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := KeepSpace B M T N d_reg)
    let _ : NormedAlgebra ℝ (Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ) :=
      NormedAlgebra.restrictScalars ℝ ℂ _
    have hd : ∀ r : ℝ, HasDerivAt (fun s' => heis H_j s' (counterLift j i (counterZ N 4096))) 0 r := fun r => by
      have h1 := heis_deriv H_j r (counterLift j i (counterZ N 4096))
      rw [heis_comm_H, hZ_comm i, sub_self, smul_zero,
        show heis H_j r (0 : Matrix _ _ ℂ) = 0 from by unfold heis; simp] at h1
      exact h1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hd r) (continuous_const.intervalIntegrable 0 t_j)
    simp only [intervalIntegral.integral_zero, heis_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  constructor
  · intro i
    have hv := congrArg (fun v => U_j *ᵥ v) (hvec i)
    simp only [Matrix.mulVec_mulVec] at hv
    have hlhs : U_j * ((((2 * (4096 * t_j * β_j))⁻¹ : ℝ) : ℂ) •
        (heis H_j t_j (counterLift j i (counterY N 4096)) +
          Complex.I • counterLift j i (counterZ N 4096))) =
        counterLift j i ((Complex.I / (keepBetaRaw T u j.succ : ℂ)) • counterAnn N 4096) * U_j := by
      rw [← hZ_heis i, hβ_next]
      have hheis_lin : heis H_j t_j (counterLift j i (counterY N 4096)) +
          Complex.I • heis H_j t_j (counterLift j i (counterZ N 4096)) =
          U_jᴴ * (counterLift j i (counterY N 4096) + Complex.I • counterLift j i (counterZ N 4096)) * U_j := by
        unfold heis
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hheis_lin, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUjUj', Matrix.one_mul,
        ← Matrix.smul_mul]
      congr 1
      have hcomb : counterLift (B := B) (d_reg := d_reg) j i (counterY N 4096) +
          Complex.I • counterLift j i (counterZ N 4096) =
          counterLift j i ((2 * Complex.I) • counterAnn N 4096) := by
        rw [← counterCalY_eq]
        simp [counterLift, counterCalY, siteOp_add, siteOp_smul, liftCnt, Matrix.kronecker_add, Matrix.kronecker_smul]
      rw [hcomb]
      simp only [counterLift, siteOp_smul, liftCnt, Matrix.kronecker_smul, smul_smul]
      congr 1
      have hβne : (keepBetaRaw T u j.succ : ℂ) ≠ 0 := by exact_mod_cast (keepBetaRaw_pos hu_pos _).ne'
      push_cast; field_simp [hβne]
    have hrhs_y : y_next i * U_j = U_j *
        (Matrix.of fun a b => ((t_j⁻¹ : ℝ) : ℂ) *
          ∫ r in (0 : ℝ)..t_j, heis H_j r (liftData (batchAvgA B S i).mat) a b) := by
      dsimp [y_next, keepYOp]
      rw [ite_eq_left hact, Matrix.mul_assoc, hUj'Uj, Matrix.mul_one]
      congr 1; ext a b; simp [runningAvg, avgScalar, ht_pos.ne', t_j, H_j, β_j]
    have hrhs_e : e_next i * U_j = U_j *
        (Matrix.of fun a b => -((t_j⁻¹ : ℝ) : ℂ) *
          ∫ r in (0 : ℝ)..t_j, heis H_j r (counterLift j i (counterPi N) *
            liftData (batchAvgA B S i).mat) a b) := by
      dsimp [e_next, keepEOp]
      rw [ite_eq_left hact, Matrix.mul_assoc, hUj'Uj, Matrix.mul_one]
      congr 1; ext a b; simp [avgScalar, ht_pos.ne', t_j, H_j, β_j]
    rw [hψ_step, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hlhs, Matrix.add_mul, hrhs_y, hrhs_e,
      ← Matrix.mul_add]
    simpa [t_j] using hv
  · intro i
    have hrhs_e : e_next i * U_j = U_j *
        (Matrix.of fun a b => -((t_j⁻¹ : ℝ) : ℂ) *
          ∫ r in (0 : ℝ)..t_j, heis H_j r (counterLift j i (counterPi N) *
            liftData (batchAvgA B S i).mat) a b) := by
      dsimp [e_next, keepEOp]
      rw [ite_eq_left hact, Matrix.mul_assoc, hUj'Uj, Matrix.mul_one]
      congr 1; ext a b; simp [avgScalar, ht_pos.ne', t_j, H_j, β_j]
    have hnorm_eq : WithLp.toLp 2 (e_next i *ᵥ ψ_next.vec) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) U_j
          (WithLp.toLp 2 ((Matrix.of fun a b => -((t_j⁻¹ : ℝ) : ℂ) *
            ∫ r in (0 : ℝ)..t_j, heis H_j r (counterLift j i (counterPi N) *
              liftData (batchAvgA B S i).mat) a b) *ᵥ ψ_j.ofLp)) := by
      rw [hψ_step, Matrix.mulVec_mulVec, hrhs_e]
      ext p; simp [Matrix.mulVec_mulVec]
    rw [hnorm_eq, norm_toEuclideanCLM_unitary hUj_mem]
    simpa [t_j] using he_bd i

/-- Pure-state conditional squared error of the retained-batch protocol at seed `u : Fin T → ℝ`. -/
def keepCondRiskPure (B : ℕ) {M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (s : Fin M → ℝ) (b_star shift : ℝ)
    (φ : Ket (Fin B → d_reg)) (u : Fin T → ℝ) : ℝ :=
  let ρ_final : MState (KeepSpace B M T N d_reg) :=
    MState.pure (keepStateKet S (N := N) b_star φ u T le_rfl)
  let b : Fin M → ℝ := fun i => s i - shift
  match keepCrossing T b_star u with
  | some j_star =>
      let β_cross : ℝ := keepBetaRaw T u j_star.succ
      ∑ m : Fin M → Fin (N + 1),
        ((keepCountPOVM (B := B) (d_reg := d_reg) j_star).measure ρ_final m : ℝ) *
          ∑ i : Fin M, (keepEstVal β_cross m shift i - b i) ^ 2
  | none =>
      ∑ i : Fin M, (0 - b i) ^ 2

/-- Pure-state Schrödinger-frame register loss `L_k(φ, u)` after `k` steps (`app_keep.tex:61–66`). -/
def keepLossPure (B : ℕ) {M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) (s : Fin M → ℝ)
    (φ : Ket (Fin B → d_reg)) (u : Fin T → ℝ) (k : ℕ) (hk : k ≤ T) : ℝ :=
  let ρ := MState.pure (keepStateKet S (N := N) b_star φ u k hk)
  let A : Fin M → HermitianMat (KeepSpace B M T N d_reg) ℂ := fun i => liftDataHerm (batchAvgA B S i)
  let D : Fin M → HermitianMat (KeepSpace B M T N d_reg) ℂ := fun i => liftDataHerm (batchAvgD B S i)
  (∑ i : Fin M, (ρ.m * ((D i).mat - (A i).mat * (A i).mat)).trace.re) +
    opNormSq ρ (fun i => (A i).mat - keepYOp B S (N := N) b_star s u k hk i)

open Classical in
/-- Pure-state step displacement `D_j(φ, u) = ‖(y_{j+1}^{loc} - y_j) ψ_j‖^2` (zero when frozen). -/
def keepDispPure (B : ℕ) {M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) (s : Fin M → ℝ)
    (φ : Ket (Fin B → d_reg)) (u : Fin T → ℝ) (j : Fin T) : ℝ :=
  if keepActive T b_star u j then
    let H_j := keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)
    let y_loc := runningAvg (fun r i => heis H_j r (liftData (batchAvgA B S i).mat)) ((u j) ^ 2)
    opNormSq (MState.pure (keepStateKet S (N := N) b_star φ u j.val j.isLt.le))
      (fun i => y_loc i - keepYOp B S (N := N) b_star s u j.val j.isLt.le i)
  else 0

lemma keepLossPure_eq_registerLoss {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) (s : Fin M → ℝ)
    (φ : Ket (Fin B → d_reg)) (u : Fin T → ℝ) (k : ℕ) (hk : k ≤ T)
    (H : HermitianMat (KeepSpace B M T N d_reg) ℂ) :
    keepLossPure B S (N := N) b_star s φ u k hk =
      registerLoss H (fun i => liftDataHerm (batchAvgA B S i))
        (fun i => liftDataHerm (batchAvgD B S i))
        (MState.pure (keepStateKet S (N := N) b_star φ u k hk)) 0
        (keepYOp B S (N := N) b_star s u k hk) := by
  simp [keepLossPure, registerLoss, registerJ, heis_zero]

lemma keepLossPure_succ_active {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) (s : Fin M → ℝ)
    (φ : Ket (Fin B → d_reg)) (u : Fin T → ℝ) (j : Fin T)
    (hact : keepActive T b_star u j) :
    let H_j := keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)
    let y_loc := runningAvg (fun r i => heis H_j r (liftData (batchAvgA B S i).mat)) ((u j) ^ 2)
    keepLossPure B S (N := N) b_star s φ u (j.val + 1) j.isLt =
      registerLoss H_j (fun i => liftDataHerm (batchAvgA B S i))
        (fun i => liftDataHerm (batchAvgD B S i))
        (MState.pure (keepStateKet S (N := N) b_star φ u j.val j.isLt.le)) ((u j) ^ 2) y_loc := by
  intro H_j y_loc
  let U_j := unitaryEvol H_j ((u j) ^ 2)
  have hU_mem := unitaryEvol_unitary H_j ((u j) ^ 2)
  have hU'U : U_jᴴ * U_j = 1 := (Matrix.mem_unitaryGroup_iff').mp hU_mem
  have hUU' : U_j * U_jᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU_mem
  let ρ_j := MState.pure (keepStateKet S (N := N) b_star φ u j.val j.isLt.le)
  let ρ_next := MState.pure (keepStateKet S (N := N) b_star φ u (j.val + 1) j.isLt)
  have hρ_conj : ρ_next.m = U_j * ρ_j.m * U_jᴴ := by
    have hv : (keepStateKet S (N := N) b_star φ u (j.val + 1) j.isLt).vec =
        U_j *ᵥ (keepStateKet S (N := N) b_star φ u j.val j.isLt.le).vec := by
      change keepPrefixUnitary B S (N := N) b_star u (j.val + 1) j.isLt *ᵥ _ = _
      simp only [keepPrefixUnitary, keepEffTime, ite_eq_left hact]
      rw [← Matrix.mulVec_mulVec]; rfl
    ext a b
    change (keepStateKet S b_star φ u (j.val + 1) j.isLt).vec a *
        star ((keepStateKet S b_star φ u (j.val + 1) j.isLt).vec b) = (U_j * ρ_j.m * U_jᴴ) a b
    rw [hv]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    change U_j a x * (keepStateKet S b_star φ u j.val j.isLt.le).vec x *
        (star (U_j b y) * star ((keepStateKet S b_star φ u j.val j.isLt.le).vec y)) =
      U_j a x * ((keepStateKet S b_star φ u j.val j.isLt.le).vec x *
        star ((keepStateKet S b_star φ u j.val j.isLt.le).vec y)) * star (U_j b y)
    ring
  have htrace_conj : ∀ X : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ,
      (ρ_next.m * X).trace = (ρ_j.m * (U_jᴴ * X * U_j)).trace := fun X => by
    rw [hρ_conj]
    calc (U_j * ρ_j.m * U_jᴴ * X).trace
        = ((U_j * ρ_j.m) * (U_jᴴ * X)).trace := by rw [Matrix.mul_assoc (U_j * ρ_j.m)]
      _ = ((U_jᴴ * X) * (U_j * ρ_j.m)).trace := Matrix.trace_mul_comm _ _
      _ = ((U_jᴴ * X * U_j) * ρ_j.m).trace := by rw [Matrix.mul_assoc (U_jᴴ * X)]
      _ = (ρ_j.m * (U_jᴴ * X * U_j)).trace := Matrix.trace_mul_comm _ _
  have hy_eq : ∀ i : Fin M, keepYOp B S (N := N) b_star s u (j.val + 1) j.isLt i = U_j * y_loc i * U_jᴴ := by
    intro i; simp only [keepYOp, ite_eq_left hact]; rfl
  unfold keepLossPure registerLoss registerJ opNormSq opInner
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun i _ => ?_
    apply congrArg Complex.re
    change (ρ_next.m * (liftData (batchAvgD B S i).mat -
        liftData (batchAvgA B S i).mat * liftData (batchAvgA B S i).mat)).trace =
      (ρ_j.m * (heis H_j ((u j) ^ 2) (liftData (batchAvgD B S i).mat) -
        heis H_j ((u j) ^ 2) (liftData (batchAvgA B S i).mat) *
        heis H_j ((u j) ^ 2) (liftData (batchAvgA B S i).mat))).trace
    rw [htrace_conj]
    refine congrArg (fun X => (ρ_j.m * X).trace) ?_
    unfold heis
    rw [Matrix.mul_sub, Matrix.sub_mul]
    refine congrArg (fun X => U_jᴴ * liftData (batchAvgD B S i).mat * U_j - X) ?_
    calc U_jᴴ * (liftData (batchAvgA B S i).mat * liftData (batchAvgA B S i).mat) * U_j
        = U_jᴴ * liftData (batchAvgA B S i).mat * (U_j * U_jᴴ) * liftData (batchAvgA B S i).mat * U_j := by
            rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U_jᴴ * liftData (batchAvgA B S i).mat * U_j) * (U_jᴴ * liftData (batchAvgA B S i).mat * U_j) := by
            simp only [Matrix.mul_assoc]
  · refine Finset.sum_congr rfl fun i _ => ?_
    apply congrArg Complex.re
    rw [Matrix.mul_assoc, Matrix.mul_assoc]
    change (ρ_next.m * ((liftData (batchAvgA B S i).mat - keepYOp B S b_star s u (j.val + 1) j.isLt i)ᴴ *
        (liftData (batchAvgA B S i).mat - keepYOp B S b_star s u (j.val + 1) j.isLt i))).trace =
      (ρ_j.m * ((heis H_j ((u j) ^ 2) (liftData (batchAvgA B S i).mat) - y_loc i)ᴴ *
        (heis H_j ((u j) ^ 2) (liftData (batchAvgA B S i).mat) - y_loc i))).trace
    rw [htrace_conj, hy_eq i]
    refine congrArg (fun X => (ρ_j.m * X).trace) ?_
    have hdiff : U_jᴴ * (liftData (batchAvgA B S i).mat - U_j * y_loc i * U_jᴴ) * U_j =
        heis H_j ((u j) ^ 2) (liftData (batchAvgA B S i).mat) - y_loc i := by
      unfold heis
      rw [Matrix.mul_sub, Matrix.sub_mul]
      refine congrArg (fun X => U_jᴴ * liftData (batchAvgA B S i).mat * U_j - X) ?_
      calc U_jᴴ * (U_j * y_loc i * U_jᴴ) * U_j
          = (U_jᴴ * U_j) * y_loc i * (U_jᴴ * U_j) := by
              simp only [Matrix.mul_assoc]
        _ = y_loc i := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
    have hdiffH : U_jᴴ * (liftData (batchAvgA B S i).mat - U_j * y_loc i * U_jᴴ)ᴴ * U_j =
        (heis H_j ((u j) ^ 2) (liftData (batchAvgA B S i).mat) - y_loc i)ᴴ := by
      rw [← hdiff, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    set Δ := liftData (M := M) (T := T) (N := N) (batchAvgA B S i).mat - U_j * y_loc i * U_jᴴ
    calc U_jᴴ * (Δᴴ * Δ) * U_j
        = U_jᴴ * Δᴴ * (U_j * U_jᴴ) * Δ * U_j := by
            rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U_jᴴ * Δᴴ * U_j) * (U_jᴴ * Δ * U_j) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hdiffH, hdiff]

lemma ket_eq_of_vec_eq {α : Type*} [Fintype α] {φ ψ : Ket α} (h : φ.vec = ψ.vec) : φ = ψ := by
  cases φ; cases ψ; simp only [Ket.mk.injEq]; exact h

lemma keepLossPure_succ_inactive {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) (s : Fin M → ℝ)
    (φ : Ket (Fin B → d_reg)) (u : Fin T → ℝ) (j : Fin T)
    (hnact : ¬ keepActive T b_star u j) :
    keepLossPure B S (N := N) b_star s φ u (j.val + 1) j.isLt =
      keepLossPure B S (N := N) b_star s φ u j.val j.isLt.le := by
  have hket : keepStateKet S (N := N) b_star φ u (j.val + 1) j.isLt =
      keepStateKet S (N := N) b_star φ u j.val j.isLt.le := by
    refine ket_eq_of_vec_eq ?_
    change keepPrefixUnitary B S (N := N) b_star u (j.val + 1) j.isLt *ᵥ _ =
      keepPrefixUnitary B S (N := N) b_star u j.val j.isLt.le *ᵥ _
    simp only [keepPrefixUnitary, keepEffTime, ite_eq_right hnact, unitaryEvol_zero, Matrix.one_mul]
  have hy : keepYOp B S (N := N) b_star s u (j.val + 1) j.isLt =
      keepYOp B S (N := N) b_star s u j.val j.isLt.le := by
    funext i; simp only [keepYOp, ite_eq_right hnact]
  unfold keepLossPure
  rw [hket, hy]

lemma matrix_sub_kronecker {α β : Type*} (A B : Matrix α α ℂ) (C : Matrix β β ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply, sub_mul]

lemma keepLossPure_floor {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg] [Nonempty d_reg]
    (hB : 2 ≤ B) (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) (s : Fin M → ℝ)
    (φ : Ket (Fin B → d_reg)) (u : Fin T → ℝ) (k : ℕ) (hk : k ≤ T) :
    (1 - 2 / (B : ℝ)) * minRegVar S ≤ keepLossPure B S (N := N) b_star s φ u k hk := by
  have hspread := (lem_spread_floor hB S).1
  unfold keepLossPure
  set ρ := MState.pure (keepStateKet S (N := N) b_star φ u k hk)
  have hop_nn : 0 ≤ opNormSq ρ (fun i => (liftDataHerm (batchAvgA B S i)).mat -
      keepYOp B S (N := N) b_star s u k hk i) := by
    unfold opNormSq opInner
    refine Finset.sum_nonneg fun i _ => ?_
    have hpsd : (((liftDataHerm (batchAvgA B S i)).mat - keepYOp B S (N := N) b_star s u k hk i)ᴴ *
        ((liftDataHerm (batchAvgA B S i)).mat - keepYOp B S (N := N) b_star s u k hk i)).PosSemidef :=
      Matrix.posSemidef_conjTranspose_mul_self _
    let H_i : HermitianMat (KeepSpace B M T N d_reg) ℂ := ⟨_, hpsd.isHermitian⟩
    have h0 := MState.exp_val_nonneg ρ (HermitianMat.zero_le_iff.mpr hpsd : (0 : HermitianMat _ ℂ) ≤ H_i)
    change 0 ≤ (ρ.m * H_i.mat).trace.re at h0
    rw [Matrix.mul_assoc]
    exact h0
  have hJ_ge : (1 - 2 / (B : ℝ)) * minRegVar S ≤
      ∑ i : Fin M, (ρ.m * ((liftDataHerm (batchAvgD B S i)).mat -
        (liftDataHerm (batchAvgA B S i)).mat * (liftDataHerm (batchAvgA B S i)).mat)).trace.re := by
    have hsum_eq : (∑ i : Fin M, (ρ.m * ((liftDataHerm (batchAvgD B S i)).mat -
        (liftDataHerm (batchAvgA B S i)).mat * (liftDataHerm (batchAvgA B S i)).mat)).trace.re) =
        ρ.exp_val (liftDataHerm (spreadOpJ B S)) := by
      have hmat : (liftDataHerm (M := M) (T := T) (N := N) (spreadOpJ B S)).mat =
          ∑ i : Fin M, ((liftDataHerm (M := M) (T := T) (N := N) (batchAvgD B S i)).mat -
            (liftDataHerm (M := M) (T := T) (N := N) (batchAvgA B S i)).mat *
              (liftDataHerm (M := M) (T := T) (N := N) (batchAvgA B S i)).mat) := by
        change (spreadOpJ B S).mat ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) =
          ∑ i : Fin M, ((batchAvgD B S i).mat ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) -
            ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ)) *
              ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ)))
        rw [spreadOpJ, HermitianMat.mat_finset_sum]
        rw [show (∑ i : Fin M, (batchAvgD B S i - batchAvgA B S i ^ 2).mat) ⊗ₖ
            (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) =
            ∑ i : Fin M, (batchAvgD B S i - batchAvgA B S i ^ 2).mat ⊗ₖ
              (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) by
          ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
          simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [HermitianMat.mat_sub, HermitianMat.mat_pow, sq, matrix_sub_kronecker,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      change _ = (ρ.m * (liftDataHerm (spreadOpJ B S)).mat).trace.re
      rw [hmat, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rw [hsum_eq]
    have hlift_le : ((1 - 2 / (B : ℝ)) * minRegVar S) • (1 : HermitianMat (KeepSpace B M T N d_reg) ℂ) ≤
        liftDataHerm (spreadOpJ B S) := by
      rw [HermitianMat.le_iff]
      have hmat : (liftDataHerm (spreadOpJ B S) -
          ((1 - 2 / (B : ℝ)) * minRegVar S) • (1 : HermitianMat (KeepSpace B M T N d_reg) ℂ)).mat =
          (spreadOpJ B S - ((1 - 2 / (B : ℝ)) * minRegVar S) • (1 : HermitianMat (Fin B → d_reg) ℂ)).mat ⊗ₖ
            (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) := by
        rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
          HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
          matrix_sub_kronecker, Matrix.smul_kronecker, Matrix.one_kronecker_one]
        rfl
      rw [hmat]
      exact (HermitianMat.le_iff.mp hspread).kronecker Matrix.PosSemidef.one
    have h0 := MState.exp_val_nonneg ρ (sub_nonneg.mpr hlift_le)
    change 0 ≤ ⟪ρ.M, liftDataHerm (spreadOpJ B S) - ((1 - 2 / (B : ℝ)) * minRegVar S) • 1⟫ at h0
    rw [inner_sub_right, real_inner_smul_right] at h0
    have h1 : ⟪ρ.M, (1 : HermitianMat (KeepSpace B M T N d_reg) ℂ)⟫ = 1 := by simp
    rw [h1, mul_one] at h0
    change 0 ≤ ρ.exp_val (liftDataHerm (spreadOpJ B S)) - (1 - 2 / (B : ℝ)) * minRegVar S at h0
    linarith
  linarith

lemma measurable_unitaryEvol {α d : Type} [MeasurableSpace α] [Fintype d] [DecidableEq d]
    {H : α → HermitianMat d ℂ} (hH : ∀ x y, Measurable (fun a => (H a).mat x y))
    {t : α → ℝ} (ht : Measurable t) (x y : d) :
    Measurable (fun a => unitaryEvol (H a) (t a) x y) := by
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  let _ : NormedAlgebra ℚ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hexp_cont : Continuous (fun M : d → d → ℂ => (NormedSpace.exp (Matrix.of M : Matrix d d ℂ)) x y) := by
    have h1 : Continuous (fun M : d → d → ℂ => (Matrix.of M : Matrix d d ℂ)) :=
      LinearMap.continuous_of_finiteDimensional
        ({ toFun := fun M : d → d → ℂ => (Matrix.of M : Matrix d d ℂ)
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : (d → d → ℂ) →ₗ[ℂ] Matrix d d ℂ)
    have h2 : Continuous (fun A : Matrix d d ℂ => A x y) :=
      (LinearMap.toContinuousLinearMap
        { toFun := fun A : Matrix d d ℂ => A x y
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl : Matrix d d ℂ →ₗ[ℂ] ℂ }).continuous
    exact h2.comp ((NormedSpace.exp_continuous (𝔸 := Matrix d d ℂ)).comp h1)
  have hmat : Measurable (fun a : α => fun i j : d => (-Complex.I * (t a : ℂ)) * (H a).mat i j) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp ht)).mul (hH i j)
  have hcomp := hexp_cont.measurable.comp hmat
  have heq : (fun a => unitaryEvol (H a) (t a) x y) =
      (fun M : d → d → ℂ => (NormedSpace.exp (Matrix.of M : Matrix d d ℂ)) x y) ∘
        (fun a : α => fun i j : d => (-Complex.I * (t a : ℂ)) * (H a).mat i j) := by
    funext a
    unfold unitaryEvol
    rfl
  rw [heq]; exact hcomp

lemma keep_measurability {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star shift : ℝ) (s : Fin M → ℝ)
    (φ : Ket (Fin B → d_reg)) :
    (∀ (k : ℕ) (hk : k ≤ T), Measurable (fun u : Fin T → ℝ => keepLossPure B S (N := N) b_star s φ u k hk)) ∧
    (∀ j : Fin T, Measurable (fun u : Fin T → ℝ => keepDispPure B S (N := N) b_star s φ u j)) ∧
    Measurable (fun u : Fin T → ℝ => keepCondRiskPure B S (N := N) s b_star shift φ u) := by
  classical
  have hm_beta : ∀ k : Fin (T + 1), Measurable (fun u : Fin T → ℝ => keepBetaRaw T u k) := by
    intro k
    unfold keepBetaRaw
    exact measurable_const.mul (Finset.measurable_prod _ fun a _ =>
      measurable_const.mul ((measurable_pi_apply _).pow_const 2))
  have hm_act : ∀ j : Fin T, MeasurableSet {u : Fin T → ℝ | keepActive T b_star u j} := by
    intro j
    have hset : {u : Fin T → ℝ | keepActive T b_star u j} =
        ⋂ k ∈ Finset.univ.filter (fun k : Fin T => k.val < j.val),
          {u : Fin T → ℝ | keepBetaRaw T u k.succ < b_star} := by
      ext u; simp [keepActive]
    rw [hset]
    exact Finset.measurableSet_biInter _ fun k _ => measurableSet_lt (hm_beta k.succ) measurable_const
  have hm_eff : ∀ j : Fin T, Measurable (fun u : Fin T → ℝ => keepEffTime T b_star u j) := by
    intro j
    exact Measurable.ite (hm_act j) ((measurable_pi_apply j).pow_const 2) measurable_const
  have hm_H : ∀ j : Fin T, ∀ x y, Measurable (fun u : Fin T → ℝ =>
      (keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)).mat x y) := by
    intro j x y
    simp_rw [keepPulseH_mat]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((Complex.continuous_ofReal.measurable.comp (hm_beta j.castSucc)).mul measurable_const).sub
      ((Complex.continuous_ofReal.measurable.comp ((hm_beta j.castSucc).pow_const 2)).mul measurable_const)
  have hm_U : ∀ (k : ℕ) (hk : k ≤ T) (x y : KeepSpace B M T N d_reg),
      Measurable (fun u : Fin T → ℝ => keepPrefixUnitary B S (N := N) b_star u k hk x y) := by
    intro k hk
    induction k with
    | zero => intro x y; exact measurable_const
    | succ n ih =>
      intro x y
      simp only [keepPrefixUnitary, Matrix.mul_apply]
      exact Finset.measurable_sum _ fun z _ =>
        (measurable_unitaryEvol (hm_H ⟨n, hk⟩) (hm_eff ⟨n, hk⟩) x z).mul
          (ih (Nat.le_of_succ_le hk) z y)
  have hm_yloc : ∀ (j : Fin T) (i : Fin M) (a b : KeepSpace B M T N d_reg),
      Measurable (fun u : Fin T → ℝ =>
        runningAvg (fun r i' => heis (keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)) r
          (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i a b) := by
    intro j i a b
    have heq : (fun u : Fin T → ℝ =>
        runningAvg (fun r i' => heis (keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)) r
          (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i a b) =
        fun u => ∫ v, heis (keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)) (v * (u j) ^ 2)
          (liftData (batchAvgA B S i).mat) a b ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
      funext u
      dsimp [runningAvg]
      have hcont_ab : Continuous (fun s : ℝ =>
          heis (keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)) s
            (liftData (batchAvgA B S i).mat) a b) :=
        (continuous_apply b).comp ((continuous_apply a).comp (continuous_heis _ _))
      rw [avgScalar_eq_integral_unit hcont_ab, intervalIntegral.integral_of_le zero_le_one]
    rw [heq]
    have hprod_U : ∀ x y, Measurable (fun p : (Fin T → ℝ) × ℝ =>
        unitaryEvol (keepPulseH B S (N := N) j (keepBetaRaw T p.1 j.castSucc)) (p.2 * (p.1 j) ^ 2) x y) :=
      fun x y => measurable_unitaryEvol
        (H := fun p : (Fin T → ℝ) × ℝ => keepPulseH B S (N := N) j (keepBetaRaw T p.1 j.castSucc))
        (fun x' y' => (hm_H j x' y').comp measurable_fst)
        (measurable_snd.mul (((measurable_pi_apply j).comp measurable_fst).pow_const 2)) x y
    have hprod_ent : Measurable (fun p : (Fin T → ℝ) × ℝ =>
        heis (keepPulseH B S (N := N) j (keepBetaRaw T p.1 j.castSucc)) (p.2 * (p.1 j) ^ 2)
          (liftData (batchAvgA B S i).mat) a b) := by
      unfold heis
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.measurable_sum _ fun c _ => ?_
      refine (Finset.measurable_sum _ fun d _ => ?_).mul (hprod_U c b)
      exact (Complex.continuous_conj.measurable.comp (hprod_U d a)).mul measurable_const
    exact (MeasureTheory.StronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0 : ℝ) 1)) hprod_ent.stronglyMeasurable).measurable
  have hm_Y : ∀ (k : ℕ) (hk : k ≤ T) (i : Fin M) (a b : KeepSpace B M T N d_reg),
      Measurable (fun u : Fin T → ℝ => keepYOp B S (N := N) b_star s u k hk i a b) := by
    intro k hk i
    induction k with
    | zero => intro a b; exact measurable_const
    | succ n ih =>
      intro a b
      let jn : Fin T := ⟨n, hk⟩
      have hU_step : ∀ x y, Measurable (fun u : Fin T → ℝ =>
          unitaryEvol (keepPulseH B S (N := N) jn (keepBetaRaw T u jn.castSucc))
            ((u jn) ^ 2) x y) :=
        fun x y => measurable_unitaryEvol
          (H := fun u => keepPulseH B S (N := N) jn (keepBetaRaw T u jn.castSucc))
          (hm_H jn) ((measurable_pi_apply jn).pow_const 2) x y
      have hconj : Measurable (fun u : Fin T → ℝ =>
          (unitaryEvol (keepPulseH B S (N := N) ⟨n, hk⟩ (keepBetaRaw T u (⟨n, hk⟩ : Fin T).castSucc))
            ((u ⟨n, hk⟩) ^ 2) *
          runningAvg (fun r i' => heis (keepPulseH B S (N := N) ⟨n, hk⟩ (keepBetaRaw T u (⟨n, hk⟩ : Fin T).castSucc)) r
            (liftData (batchAvgA B S i').mat)) ((u ⟨n, hk⟩) ^ 2) i *
          (unitaryEvol (keepPulseH B S (N := N) ⟨n, hk⟩ (keepBetaRaw T u (⟨n, hk⟩ : Fin T).castSucc))
            ((u ⟨n, hk⟩) ^ 2))ᴴ) a b) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.measurable_sum _ fun c _ => ?_
        refine (Finset.measurable_sum _ fun d _ => ?_).mul
          (Complex.continuous_conj.measurable.comp (hU_step b c))
        exact (hU_step a d).mul (hm_yloc ⟨n, hk⟩ i d c)
      have hite : (fun u : Fin T → ℝ => keepYOp B S (N := N) b_star s u (n + 1) hk i a b) =
          fun u => if keepActive T b_star u ⟨n, hk⟩ then
            (unitaryEvol (keepPulseH B S (N := N) ⟨n, hk⟩ (keepBetaRaw T u (⟨n, hk⟩ : Fin T).castSucc))
              ((u ⟨n, hk⟩) ^ 2) *
            runningAvg (fun r i' => heis (keepPulseH B S (N := N) ⟨n, hk⟩ (keepBetaRaw T u (⟨n, hk⟩ : Fin T).castSucc)) r
              (liftData (batchAvgA B S i').mat)) ((u ⟨n, hk⟩) ^ 2) i *
            (unitaryEvol (keepPulseH B S (N := N) ⟨n, hk⟩ (keepBetaRaw T u (⟨n, hk⟩ : Fin T).castSucc))
              ((u ⟨n, hk⟩) ^ 2))ᴴ) a b
          else keepYOp B S (N := N) b_star s u n (Nat.le_of_succ_le hk) i a b := by
        funext u; simp only [keepYOp]; split_ifs <;> rfl
      rw [hite]
      exact Measurable.ite (hm_act ⟨n, hk⟩) hconj (ih (Nat.le_of_succ_le hk) a b)
  have hm_ket : ∀ k hk a, Measurable (fun u : Fin T → ℝ => (keepStateKet S (N := N) b_star φ u k hk).vec a) := by
    intro k hk a
    dsimp [keepStateKet]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun b _ => (hm_U k hk a b).mul measurable_const
  have hm_opNormSq : ∀ (k : ℕ) (hk : k ≤ T)
      (X : (Fin T → ℝ) → Fin M → Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ),
      (∀ i a b, Measurable (fun u => X u i a b)) →
      Measurable (fun u : Fin T → ℝ => opNormSq (MState.pure (keepStateKet S (N := N) b_star φ u k hk)) (X u)) := by
    intro k hk X hX
    unfold opNormSq opInner
    refine Finset.measurable_sum _ fun i _ => ?_
    refine Complex.continuous_re.measurable.comp ?_
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
    refine (Finset.measurable_sum _ fun c _ => ?_).mul (hX i b a)
    have hρ : Measurable (fun u : Fin T → ℝ => (MState.pure (keepStateKet S (N := N) b_star φ u k hk)).m a c) :=
      (hm_ket k hk a).mul (Complex.continuous_conj.measurable.comp (hm_ket k hk c))
    exact hρ.mul (Complex.continuous_conj.measurable.comp (hX i b c))
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    unfold keepLossPure
    refine Measurable.add ?_ ?_
    · refine Finset.measurable_sum _ fun i _ => Complex.continuous_re.measurable.comp ?_
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
        ((hm_ket k hk a).mul (Complex.continuous_conj.measurable.comp (hm_ket k hk b))).mul measurable_const
    · refine hm_opNormSq k hk _ fun i a b => ?_
      exact measurable_const.sub (hm_Y k hk i a b)
  · intro j
    unfold keepDispPure
    refine Measurable.ite (hm_act j) ?_ measurable_const
    refine hm_opNormSq j.val j.isLt.le _ fun i a b => ?_
    exact (hm_yloc j i a b).sub (hm_Y j.val j.isLt.le i a b)
  · -- Measurability of `keepCondRiskPure` via finite partition over `keepCrossing`
    have hm_cross_some : ∀ j_star : Fin T,
        MeasurableSet {u : Fin T → ℝ | keepCrossing T b_star u = some j_star} := by
      intro j_star
      have hset : {u : Fin T → ℝ | keepCrossing T b_star u = some j_star} =
          {u : Fin T → ℝ | keepActive T b_star u j_star} ∩
          {u : Fin T → ℝ | b_star ≤ keepBetaRaw T u j_star.succ} := by
        ext u; exact keepCrossing_eq_some_iff
      rw [hset]
      exact (hm_act j_star).inter (measurableSet_le measurable_const (hm_beta j_star.succ))
    have hm_cross_none : MeasurableSet {u : Fin T → ℝ | keepCrossing T b_star u = none} := by
      have hset : {u : Fin T → ℝ | keepCrossing T b_star u = none} =
          ⋂ j : Fin T, {u : Fin T → ℝ | keepBetaRaw T u j.succ < b_star} := by
        ext u; simp [keepCrossing_eq_none_iff]
      rw [hset]
      exact MeasurableSet.iInter fun j => measurableSet_lt (hm_beta j.succ) measurable_const
    have hfun_eq : keepCondRiskPure B S (N := N) s b_star shift φ =
        fun u =>
          (∑ j_star : Fin T,
            if keepCrossing T b_star u = some j_star then
              ∑ m : Fin M → Fin (N + 1),
                ((keepCountPOVM (B := B) (d_reg := d_reg) j_star).measure
                  (MState.pure (keepStateKet S (N := N) b_star φ u T le_rfl)) m : ℝ) *
                  ∑ i : Fin M, (keepEstVal (keepBetaRaw T u j_star.succ) m shift i - (s i - shift)) ^ 2
            else 0) +
          (if keepCrossing T b_star u = none then ∑ i : Fin M, (0 - (s i - shift)) ^ 2 else 0) := by
      funext u
      unfold keepCondRiskPure
      cases hc : keepCrossing T b_star u with
      | none => simp
      | some j_star =>
        rw [Finset.sum_eq_single j_star]
        · simp
        · intro j' _ hj'; simp [Ne.symm hj']
        · simp
    rw [hfun_eq]
    refine Measurable.add (Finset.measurable_sum _ fun j_star _ => ?_)
      (Measurable.ite hm_cross_none measurable_const measurable_const)
    refine Measurable.ite (hm_cross_some j_star) ?_ measurable_const
    refine Finset.measurable_sum _ fun m _ => Measurable.mul ?_ ?_
    · -- Measurability of POVM Born probability
      have hprob_eq : (fun u : Fin T → ℝ =>
          ((keepCountPOVM (B := B) (d_reg := d_reg) j_star).measure
            (MState.pure (keepStateKet S (N := N) b_star φ u T le_rfl)) m : ℝ)) =
          fun u => (∑ a : KeepSpace B M T N d_reg, ∑ b : KeepSpace B M T N d_reg,
            ((keepCountPOVM (B := B) (d_reg := d_reg) j_star).mats m).mat a b *
              ((keepStateKet S (N := N) b_star φ u T le_rfl).vec b *
                star ((keepStateKet S (N := N) b_star φ u T le_rfl).vec a))).re := by
        funext u
        change ⟪((keepCountPOVM (B := B) (d_reg := d_reg) j_star).mats m),
          (MState.pure (keepStateKet S (N := N) b_star φ u T le_rfl)).M⟫ = _
        change (((keepCountPOVM (B := B) (d_reg := d_reg) j_star).mats m).mat *
          (MState.pure (keepStateKet S (N := N) b_star φ u T le_rfl)).m).trace.re = _
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
        rfl
      rw [hprob_eq]
      refine Complex.continuous_re.measurable.comp ?_
      exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
        measurable_const.mul ((hm_ket T le_rfl b).mul (Complex.continuous_conj.measurable.comp (hm_ket T le_rfl a)))
    · refine Finset.measurable_sum _ fun i _ => ?_
      refine Measurable.pow_const ?_ 2
      unfold keepEstVal clip01
      exact ((measurable_const.max (measurable_const.min
        (measurable_const.div (hm_beta j_star.succ)))).sub measurable_const).sub measurable_const

open scoped Matrix.Norms.L2Operator in
lemma keep_uniform_bounds {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (hB : 0 < B) (S : Fin M → HermitianMat d_reg ℂ)
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 1)
    {b_star shift : ℝ} (hsh0 : 0 ≤ shift) (hsh1 : shift ≤ 1)
    {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (φ : Ket (Fin B → d_reg)) (u : Fin T → ℝ) :
    (∀ k hk, ‖keepLossPure B S (N := N) b_star s φ u k hk‖ ≤ 5 * (M : ℝ)) ∧
    (∀ j, ‖keepDispPure B S (N := N) b_star s φ u j‖ ≤ 4 * (M : ℝ)) ∧
    ‖keepCondRiskPure B S (N := N) s b_star shift φ u‖ ≤ (M : ℝ) := by
  have hAi_norm : ∀ i, ‖(batchAvgA B S i).mat‖ ≤ 1 := fun i =>
    l2_opNorm_le_one_of_zero_le_le_one _ (batchAvgA_bounds hB S hS i).1 (batchAvgA_bounds hB S hS i).2.1
  have hDi_norm : ∀ i, ‖(batchAvgD B S i).mat‖ ≤ 1 := fun i =>
    l2_opNorm_le_one_of_zero_le_le_one _ (batchAvgA_bounds hB S hS i).2.2.1 (batchAvgA_bounds hB S hS i).2.2.2.1
  have hliftA_le : ∀ i (v : EuclideanSpace ℂ (KeepSpace B M T N d_reg)),
      ‖WithLp.toLp 2 (liftData (batchAvgA B S i).mat *ᵥ v.ofLp)‖ ≤ ‖v‖ := fun i v =>
    (norm_liftData_mulVec_le _ v).trans (by nlinarith [hAi_norm i, norm_nonneg v])
  have hyloc_le : ∀ (j : Fin T) (i : Fin M) (v : EuclideanSpace ℂ (KeepSpace B M T N d_reg)),
      let H_j := keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)
      ‖WithLp.toLp 2 (runningAvg (fun r i' => heis H_j r (liftData (batchAvgA B S i').mat))
        ((u j) ^ 2) i *ᵥ v.ofLp)‖ ≤ ‖v‖ := by
    intro j i v H_j
    let t := (u j) ^ 2
    have hvec : WithLp.toLp 2 (runningAvg (fun r i' => heis H_j r (liftData (batchAvgA B S i').mat)) t i *ᵥ v.ofLp) =
        ∫ r in (0 : ℝ)..1, WithLp.toLp 2 (heis H_j (r * t) (liftData (batchAvgA B S i).mat) *ᵥ v.ofLp) := by
      have hcont : Continuous (fun r : ℝ =>
          WithLp.toLp 2 (heis H_j (r * t) (liftData (batchAvgA B S i).mat) *ᵥ v.ofLp)) := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum _ fun b _ =>
          ((continuous_apply b).comp ((continuous_apply a).comp
            ((continuous_heis H_j _).comp (continuous_id.mul continuous_const)))).mul continuous_const
      ext a
      let ev : EuclideanSpace ℂ (KeepSpace B M T N d_reg) →L[ℝ] ℂ :=
        (EuclideanSpace.proj a).restrictScalars ℝ
      have hev := ev.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) 0 1)
      change (runningAvg (fun r i' => heis H_j r (liftData (batchAvgA B S i').mat)) t i *ᵥ v.ofLp) a =
        ev (∫ r in (0 : ℝ)..1, WithLp.toLp 2 (heis H_j (r * t) (liftData (batchAvgA B S i).mat) *ᵥ v.ofLp))
      rw [← hev]
      change ∑ b : KeepSpace B M T N d_reg,
          avgScalar (fun s => heis H_j s (liftData (batchAvgA B S i).mat) a b) t * v.ofLp b =
        ∫ r in (0 : ℝ)..1, ∑ b : KeepSpace B M T N d_reg,
          heis H_j (r * t) (liftData (batchAvgA B S i).mat) a b * v.ofLp b
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun b _ => ?_
        have hcont_ab : Continuous (fun s : ℝ => heis H_j s (liftData (batchAvgA B S i).mat) a b) :=
          (continuous_apply b).comp ((continuous_apply a).comp (continuous_heis H_j _))
        rw [intervalIntegral.integral_mul_const, avgScalar_eq_integral_unit hcont_ab t]
      · intro b _
        exact (((continuous_apply b).comp ((continuous_apply a).comp
          ((continuous_heis H_j _).comp (continuous_id.mul continuous_const)))).mul continuous_const).intervalIntegrable 0 1
    rw [hvec]
    calc ‖∫ r in (0 : ℝ)..1, WithLp.toLp 2 (heis H_j (r * t) (liftData (batchAvgA B S i).mat) *ᵥ v.ofLp)‖
        ≤ ∫ r in (0 : ℝ)..1, ‖WithLp.toLp 2 (heis H_j (r * t) (liftData (batchAvgA B S i).mat) *ᵥ v.ofLp)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _r in (0 : ℝ)..1, ‖v‖ := by
          have hcont_n : Continuous (fun r : ℝ =>
              ‖WithLp.toLp 2 (heis H_j (r * t) (liftData (batchAvgA B S i).mat) *ᵥ v.ofLp)‖) := by
            refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)).norm
            simp only [Matrix.mulVec, dotProduct]
            exact continuous_finsetSum _ fun b _ =>
              ((continuous_apply b).comp ((continuous_apply a).comp
                ((continuous_heis H_j _).comp (continuous_id.mul continuous_const)))).mul continuous_const
          refine intervalIntegral.integral_mono_on zero_le_one (hcont_n.intervalIntegrable 0 1)
            intervalIntegrable_const fun r _ => ?_
          have hU1 := unitaryEvol_unitary H_j (r * t)
          have hU2 : (unitaryEvol H_j (r * t))ᴴ ∈ Matrix.unitaryGroup _ ℂ := by
            rw [unitaryEvol_conjTranspose]; exact unitaryEvol_unitary H_j (-(r * t))
          have hrew : WithLp.toLp 2 (heis H_j (r * t) (liftData (batchAvgA B S i).mat) *ᵥ v.ofLp) =
              Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H_j (r * t))ᴴ
                (WithLp.toLp 2 (liftData (batchAvgA B S i).mat *ᵥ
                  (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H_j (r * t)) v).ofLp)) := by
            ext p; unfold heis; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          rw [hrew, norm_toEuclideanCLM_unitary hU2]
          exact (hliftA_le i _).trans (le_of_eq (norm_toEuclideanCLM_unitary hU1 v))
      _ = ‖v‖ := by simp [intervalIntegral.integral_const]
  have hY_le : ∀ k hk i (v : EuclideanSpace ℂ (KeepSpace B M T N d_reg)),
      ‖WithLp.toLp 2 (keepYOp B S (N := N) b_star s u k hk i *ᵥ v.ofLp)‖ ≤ ‖v‖ := by
    intro k hk i v
    induction k generalizing v with
    | zero =>
      have hrew : WithLp.toLp 2 (((s i : ℂ) • (1 : Matrix _ _ ℂ)) *ᵥ v.ofLp) = (s i : ℂ) • v := by
        ext p; simp [Matrix.smul_mulVec]
      change ‖WithLp.toLp 2 (((s i : ℂ) • (1 : Matrix _ _ ℂ)) *ᵥ v.ofLp)‖ ≤ ‖v‖
      rw [hrew, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hs i).1]
      nlinarith [(hs i).2, norm_nonneg v]
    | succ n ih =>
      simp only [keepYOp]
      split_ifs
      · set Hn := keepPulseH B S (N := N) ⟨n, hk⟩ (keepBetaRaw T u (⟨n, hk⟩ : Fin T).castSucc)
        have hU1 := unitaryEvol_unitary Hn ((u ⟨n, hk⟩) ^ 2)
        have hU2 : (unitaryEvol Hn ((u ⟨n, hk⟩) ^ 2))ᴴ ∈ Matrix.unitaryGroup _ ℂ := by
          rw [unitaryEvol_conjTranspose]; exact unitaryEvol_unitary Hn (-((u ⟨n, hk⟩) ^ 2))
        have hrew : WithLp.toLp 2 ((unitaryEvol Hn ((u ⟨n, hk⟩) ^ 2) *
              runningAvg (fun r i' => heis Hn r (liftData (batchAvgA B S i').mat)) ((u ⟨n, hk⟩) ^ 2) i *
              (unitaryEvol Hn ((u ⟨n, hk⟩) ^ 2))ᴴ) *ᵥ v.ofLp) =
            Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol Hn ((u ⟨n, hk⟩) ^ 2))
              (WithLp.toLp 2 (runningAvg (fun r i' => heis Hn r (liftData (batchAvgA B S i').mat))
                ((u ⟨n, hk⟩) ^ 2) i *ᵥ
                (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol Hn ((u ⟨n, hk⟩) ^ 2))ᴴ v).ofLp)) := by
          ext p; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hrew, norm_toEuclideanCLM_unitary hU1]
        exact (hyloc_le ⟨n, hk⟩ i _).trans (le_of_eq (norm_toEuclideanCLM_unitary hU2 v))
      · exact ih (Nat.le_of_succ_le hk) v
  have hop_pure : ∀ (ψ : Ket (KeepSpace B M T N d_reg))
      (X : Fin M → Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ),
      opNormSq (MState.pure ψ) X = ∑ i : Fin M, ‖WithLp.toLp 2 (X i *ᵥ ψ.vec)‖ ^ 2 := by
    intro ψ X
    unfold opNormSq opInner
    refine Finset.sum_congr rfl fun i _ => ?_
    have hv := congrArg Complex.re (vecExpVal_conjTranspose_mul_self (WithLp.toLp 2 ψ.vec) (X i))
    rw [Complex.ofReal_re] at hv
    rw [← hv]
    congr 1
    rw [Matrix.mul_assoc]
    set M_i : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ := (X i)ᴴ * X i
    simp only [vecExpVal, dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.mulVec,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change ((ψ.vec b * star (ψ.vec a)) * M_i a b) = star (ψ.vec a) * (M_i a b * ψ.vec b)
    ring
  have hket_norm : ∀ k hk, ‖WithLp.toLp 2 (keepStateKet S (N := N) b_star φ u k hk).vec‖ = 1 := by
    intro k hk
    have hsq : ‖WithLp.toLp 2 (keepStateKet S (N := N) b_star φ u k hk).vec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; exact (keepStateKet S (N := N) b_star φ u k hk).normalized'
    nlinarith [norm_nonneg (WithLp.toLp 2 (keepStateKet S (N := N) b_star φ u k hk).vec)]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    set ψ := keepStateKet S (N := N) b_star φ u k hk
    have hnn : 0 ≤ keepLossPure B S (N := N) b_star s φ u k hk := by
      unfold keepLossPure
      refine add_nonneg (Finset.sum_nonneg fun i _ => ?_) ?_
      · have hle : (liftDataHerm (M := M) (T := T) (N := N) (batchAvgA B S i)) ^ 2 ≤
            liftDataHerm (M := M) (T := T) (N := N) (batchAvgD B S i) := by
          rw [HermitianMat.le_iff]
          have hmat : (liftDataHerm (M := M) (T := T) (N := N) (batchAvgD B S i) -
              (liftDataHerm (M := M) (T := T) (N := N) (batchAvgA B S i)) ^ 2).mat =
              (batchAvgD B S i - batchAvgA B S i ^ 2).mat ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) := by
            rw [HermitianMat.mat_sub, HermitianMat.mat_pow, sq, HermitianMat.mat_sub,
              HermitianMat.mat_pow, sq, matrix_sub_kronecker]
            change (batchAvgD B S i).mat ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) -
              ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ)) *
                ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ)) = _
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
          rw [hmat]
          exact (HermitianMat.le_iff.mp (batchAvgA_bounds hB S hS i).2.2.2.2).kronecker Matrix.PosSemidef.one
        have h0 := MState.exp_val_nonneg (MState.pure ψ) (sub_nonneg.mpr hle)
        change 0 ≤ ((MState.pure ψ).m *
          (liftDataHerm (M := M) (T := T) (N := N) (batchAvgD B S i) -
            (liftDataHerm (M := M) (T := T) (N := N) (batchAvgA B S i)) ^ 2).mat).trace.re at h0
        rw [HermitianMat.mat_sub, HermitianMat.mat_pow, sq] at h0
        exact h0
      · rw [hop_pure]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle5 : keepLossPure B S (N := N) b_star s φ u k hk ≤ 5 * (M : ℝ) := by
      unfold keepLossPure
      have hJ_le : ∑ i : Fin M, ((MState.pure ψ).m * ((liftDataHerm (batchAvgD B S i)).mat -
          (liftDataHerm (batchAvgA B S i)).mat * (liftDataHerm (batchAvgA B S i)).mat)).trace.re ≤ (M : ℝ) := by
        calc ∑ i : Fin M, ((MState.pure ψ).m * ((liftDataHerm (batchAvgD B S i)).mat -
              (liftDataHerm (batchAvgA B S i)).mat * (liftDataHerm (batchAvgA B S i)).mat)).trace.re
            ≤ ∑ _i : Fin M, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 : (liftDataHerm (M := M) (T := T) (N := N) (batchAvgD B S i) -
                  (liftDataHerm (M := M) (T := T) (N := N) (batchAvgA B S i)) ^ 2) ≤ 1 := by
                have hA2_nn : (0 : HermitianMat (KeepSpace B M T N d_reg) ℂ) ≤
                    (liftDataHerm (M := M) (T := T) (N := N) (batchAvgA B S i)) ^ 2 := by
                  rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
                  nth_rw 1 [← (liftDataHerm (M := M) (T := T) (N := N) (batchAvgA B S i)).H]
                  exact Matrix.posSemidef_conjTranspose_mul_self _
                have hD1 : liftDataHerm (M := M) (T := T) (N := N) (batchAvgD B S i) ≤ 1 := by
                  rw [HermitianMat.le_iff]
                  have hmat : ((1 : HermitianMat (KeepSpace B M T N d_reg) ℂ) -
                      liftDataHerm (M := M) (T := T) (N := N) (batchAvgD B S i)).mat =
                      ((1 : HermitianMat (Fin B → d_reg) ℂ) - batchAvgD B S i).mat ⊗ₖ
                        (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) := by
                    rw [HermitianMat.mat_sub, HermitianMat.mat_one, HermitianMat.mat_sub,
                      HermitianMat.mat_one, matrix_sub_kronecker, Matrix.one_kronecker_one]; rfl
                  rw [hmat]
                  exact (HermitianMat.le_iff.mp (batchAvgA_bounds hB S hS i).2.2.2.1).kronecker Matrix.PosSemidef.one
                exact (sub_le_self _ hA2_nn).trans hD1
              have h0 := MState.exp_val_nonneg (MState.pure ψ) (sub_nonneg.mpr h1)
              change 0 ≤ ⟪(MState.pure ψ).M, (1 : HermitianMat (KeepSpace B M T N d_reg) ℂ) - _⟫ at h0
              rw [inner_sub_right] at h0
              have htr : ⟪(MState.pure ψ).M, (1 : HermitianMat (KeepSpace B M T N d_reg) ℂ)⟫ = 1 := by
                change ((MState.pure ψ).m * (1 : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ)).trace.re = 1
                rw [Matrix.mul_one]
                exact (MState.pure ψ).tr
              rw [htr] at h0
              have hval : ⟪(MState.pure ψ).M, liftDataHerm (M := M) (T := T) (N := N) (batchAvgD B S i) -
                  (liftDataHerm (M := M) (T := T) (N := N) (batchAvgA B S i)) ^ 2⟫ =
                  ((MState.pure ψ).m * ((liftDataHerm (M := M) (T := T) (N := N) (batchAvgD B S i)).mat -
                    (liftDataHerm (M := M) (T := T) (N := N) (batchAvgA B S i)).mat *
                      (liftDataHerm (M := M) (T := T) (N := N) (batchAvgA B S i)).mat)).trace.re := by
                change ((MState.pure ψ).m * (liftDataHerm (M := M) (T := T) (N := N) (batchAvgD B S i) -
                  (liftDataHerm (M := M) (T := T) (N := N) (batchAvgA B S i)) ^ 2).mat).trace.re = _
                rw [HermitianMat.mat_sub, HermitianMat.mat_pow, sq]
              rw [hval] at h0
              linarith
          _ = (M : ℝ) := by simp
      have hop_le : opNormSq (MState.pure ψ)
          (fun i => (liftDataHerm (batchAvgA B S i)).mat - keepYOp B S (N := N) b_star s u k hk i) ≤ 4 * (M : ℝ) := by
        rw [hop_pure]
        calc ∑ i : Fin M, ‖WithLp.toLp 2 (((liftDataHerm (batchAvgA B S i)).mat -
              keepYOp B S (N := N) b_star s u k hk i) *ᵥ ψ.vec)‖ ^ 2
            ≤ ∑ _i : Fin M, (4 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have htri : ‖WithLp.toLp 2 (((liftDataHerm (batchAvgA B S i)).mat -
                  keepYOp B S (N := N) b_star s u k hk i) *ᵥ ψ.vec)‖ ≤ 2 := by
                have hsub : WithLp.toLp 2 (((liftDataHerm (batchAvgA B S i)).mat -
                    keepYOp B S (N := N) b_star s u k hk i) *ᵥ ψ.vec) =
                  WithLp.toLp 2 (liftData (batchAvgA B S i).mat *ᵥ ψ.vec) -
                    WithLp.toLp 2 (keepYOp B S (N := N) b_star s u k hk i *ᵥ ψ.vec) := by
                  ext p; simp [Matrix.sub_mulVec]; rfl
                rw [hsub]
                have h1 := hliftA_le i (WithLp.toLp 2 ψ.vec)
                have h2 := hY_le k hk i (WithLp.toLp 2 ψ.vec)
                rw [hket_norm k hk] at h1 h2
                exact (norm_sub_le _ _).trans (by linarith)
              nlinarith [norm_nonneg (WithLp.toLp 2 (((liftDataHerm (batchAvgA B S i)).mat -
                keepYOp B S (N := N) b_star s u k hk i) *ᵥ ψ.vec))]
          _ = 4 * (M : ℝ) := by simp; ring
      linarith
    rw [Real.norm_of_nonneg hnn]; exact hle5
  · intro j
    unfold keepDispPure
    split_ifs
    · set ψ := keepStateKet S (N := N) b_star φ u j.val j.isLt.le
      rw [hop_pure]
      have hnn : 0 ≤ ∑ i : Fin M, ‖WithLp.toLp 2 ((runningAvg (fun r i' =>
          heis (keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)) r
            (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i -
          keepYOp B S (N := N) b_star s u j.val j.isLt.le i) *ᵥ ψ.vec)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_of_nonneg hnn]
      calc ∑ i : Fin M, ‖WithLp.toLp 2 ((runningAvg (fun r i' =>
            heis (keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)) r
              (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i -
            keepYOp B S (N := N) b_star s u j.val j.isLt.le i) *ᵥ ψ.vec)‖ ^ 2
          ≤ ∑ _i : Fin M, (4 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have htri : ‖WithLp.toLp 2 ((runningAvg (fun r i' =>
                heis (keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)) r
                  (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i -
                keepYOp B S (N := N) b_star s u j.val j.isLt.le i) *ᵥ ψ.vec)‖ ≤ 2 := by
              have hsub : WithLp.toLp 2 ((runningAvg (fun r i' =>
                  heis (keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)) r
                    (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i -
                  keepYOp B S (N := N) b_star s u j.val j.isLt.le i) *ᵥ ψ.vec) =
                WithLp.toLp 2 (runningAvg (fun r i' =>
                  heis (keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)) r
                    (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i *ᵥ ψ.vec) -
                WithLp.toLp 2 (keepYOp B S (N := N) b_star s u j.val j.isLt.le i *ᵥ ψ.vec) := by
                ext p; simp [Matrix.sub_mulVec]
              rw [hsub]
              have h1 := hyloc_le j i (WithLp.toLp 2 ψ.vec)
              have h2 := hY_le j.val j.isLt.le i (WithLp.toLp 2 ψ.vec)
              rw [hket_norm j.val j.isLt.le] at h1 h2
              exact (norm_sub_le _ _).trans (by linarith)
            nlinarith [norm_nonneg (WithLp.toLp 2 ((runningAvg (fun r i' =>
              heis (keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)) r
                (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i -
              keepYOp B S (N := N) b_star s u j.val j.isLt.le i) *ᵥ ψ.vec))]
        _ = 4 * (M : ℝ) := by simp; ring
    · simp
  · unfold keepCondRiskPure
    cases hc : keepCrossing T b_star u with
    | none =>
      have hnn : 0 ≤ ∑ i : Fin M, (0 - (s i - shift)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_of_nonneg hnn]
      calc ∑ i : Fin M, (0 - (s i - shift)) ^ 2
          ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ => by nlinarith [(hs i).1, (hs i).2]
        _ = (M : ℝ) := by simp
    | some j_star =>
      set ρ_f := MState.pure (keepStateKet S (N := N) b_star φ u T le_rfl)
      have hnn : 0 ≤ ∑ m : Fin M → Fin (N + 1),
          ((keepCountPOVM (B := B) (d_reg := d_reg) j_star).measure ρ_f m : ℝ) *
            ∑ i : Fin M, (keepEstVal (keepBetaRaw T u j_star.succ) m shift i - (s i - shift)) ^ 2 :=
        Finset.sum_nonneg fun m _ =>
          mul_nonneg ((keepCountPOVM (B := B) (d_reg := d_reg) j_star).measure ρ_f m).zero_le
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      have hsum_p : ∑ m : Fin M → Fin (N + 1),
          ((keepCountPOVM (B := B) (d_reg := d_reg) j_star).measure ρ_f m : ℝ) = 1 :=
        ((keepCountPOVM (B := B) (d_reg := d_reg) j_star).measure ρ_f).normalized
      calc ∑ m : Fin M → Fin (N + 1),
            ((keepCountPOVM (B := B) (d_reg := d_reg) j_star).measure ρ_f m : ℝ) *
              ∑ i : Fin M, (keepEstVal (keepBetaRaw T u j_star.succ) m shift i - (s i - shift)) ^ 2
          ≤ ∑ m : Fin M → Fin (N + 1),
              ((keepCountPOVM (B := B) (d_reg := d_reg) j_star).measure ρ_f m : ℝ) * (M : ℝ) := by
            refine Finset.sum_le_sum fun m _ =>
              mul_le_mul_of_nonneg_left ?_ ((keepCountPOVM (B := B) (d_reg := d_reg) j_star).measure ρ_f m).zero_le
            calc ∑ i : Fin M, (keepEstVal (keepBetaRaw T u j_star.succ) m shift i - (s i - shift)) ^ 2
                ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
                  have hcl0 : 0 ≤ clip01 (Real.sqrt (4096 * ((m i).val : ℝ)) / keepBetaRaw T u j_star.succ) :=
                    le_max_left _ _
                  have hcl1 : clip01 (Real.sqrt (4096 * ((m i).val : ℝ)) / keepBetaRaw T u j_star.succ) ≤ 1 :=
                    max_le zero_le_one (min_le_left _ _)
                  have hrew : keepEstVal (keepBetaRaw T u j_star.succ) m shift i - (s i - shift) =
                      clip01 (Real.sqrt (4096 * ((m i).val : ℝ)) / keepBetaRaw T u j_star.succ) - s i := by
                    dsimp [keepEstVal]; ring
                  rw [hrew]; nlinarith [(hs i).1, (hs i).2]
              _ = (M : ℝ) := by simp
        _ = (∑ m : Fin M → Fin (N + 1),
              ((keepCountPOVM (B := B) (d_reg := d_reg) j_star).measure ρ_f m : ℝ)) * (M : ℝ) :=
            (Finset.sum_mul _ _ _).symm
        _ = (M : ℝ) := by rw [hsum_p, one_mul]


end WUP.WeakMeasurement
