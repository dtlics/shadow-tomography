import WUP.WeakMeasurement.AnalyticRefinements
import WUP.FeedbackInfo.Core
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # A.5 for absolutely continuous trajectories
The pointwise matrix decomposition and factorial induction follow ScopeClosuresCore.
The scalar comparison uses the FTC for absolutely continuous norms. -/

noncomputable section
namespace WUP.FeedbackInfo
open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

private lemma euclidean_norm_sq_hasDerivAt {d : Type} [Fintype d] [DecidableEq d]
    {φ : ℝ → EuclideanSpace ℂ d} {v : EuclideanSpace ℂ d} {s : ℝ}
    (hφ : HasDerivAt φ v s) :
    HasDerivAt (fun r => ‖φ r‖ ^ 2) (2 * (star (φ s).ofLp ⬝ᵥ v.ofLp).re) s := by
  have hnorm_eq : (fun r => ‖φ r‖ ^ 2) =
      fun r => ∑ x : d, (((φ r).ofLp x).re ^ 2 + ((φ r).ofLp x).im ^ 2) := by
    funext r
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply, sq, sq]
  rw [hnorm_eq]
  have hcoord : ∀ x : d, HasDerivAt (fun r => (φ r).ofLp x) (v.ofLp x) s := fun x => by
    let ev : EuclideanSpace ℂ d →L[ℝ] ℂ :=
      ({ toFun := fun u => u.ofLp x
         map_add' := fun _ _ => rfl
         map_smul' := fun r u => by simp [Complex.real_smul] } :
        EuclideanSpace ℂ d →ₗ[ℝ] ℂ).toContinuousLinearMap
    exact ev.hasFDerivAt.comp_hasDerivAt s hφ
  have hterm : ∀ x : d,
      HasDerivAt (fun r => ((φ r).ofLp x).re ^ 2 + ((φ r).ofLp x).im ^ 2)
        (2 * (star ((φ s).ofLp x) * v.ofLp x).re) s := fun x => by
    have hre : HasDerivAt (fun r => ((φ r).ofLp x).re) ((v.ofLp x).re) s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hcoord x)
    have him : HasDerivAt (fun r => ((φ r).ofLp x).im) ((v.ofLp x).im) s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hcoord x)
    refine ((hre.pow 2).add (him.pow 2)).congr_deriv ?_
    simp [Complex.mul_re]
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hterm x
  refine hsum.congr_deriv ?_
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Finset.mul_sum]

private lemma herm_quad_neg_I_re_zero {d : Type} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℂ) (hA : Aᴴ = A) (u : d → ℂ) :
    (star u ⬝ᵥ (((-Complex.I) • A) *ᵥ u)).re = 0 := by
  have hq : star (star u ⬝ᵥ (A *ᵥ u)) = star u ⬝ᵥ (A *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, Finset.mul_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hxy : star (A y x) = A x y := by
      have h := congrFun₂ hA x y
      simpa [Matrix.conjTranspose_apply] using h
    rw [star_star, hxy]; ring
  have him : (star u ⬝ᵥ (A *ᵥ u)).im = 0 := by
    have := congrArg Complex.im hq
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hsmul : star u ⬝ᵥ (((-Complex.I) • A) *ᵥ u) = (-Complex.I) * (star u ⬝ᵥ (A *ᵥ u)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hsmul]
  simp [him]

private lemma projGe_mul_trid_compl {d : Type} [Fintype d] [DecidableEq d]
    (level : d → ℕ) (A : Matrix d d ℂ)
    (htrid : ∀ x y : d, level x + 1 < level y ∨ level y + 1 < level x → A x y = 0)
    {m : ℕ} (hm : 1 ≤ m) :
    projGe level m * A * (1 - projGe level m) =
      projEq level m * A * projEq level (m - 1) := by
  ext x y
  simp only [projGe, projEq, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.diagonal_apply]
  have hL : ∑ k : d, (∑ j : d, (if x = j then if m ≤ level x then (1 : ℂ) else 0 else 0) * A j k) *
        ((if k = y then (1 : ℂ) else 0) - if k = y then if m ≤ level k then (1 : ℂ) else 0 else 0) =
      (if m ≤ level x then (1 : ℂ) else 0) * A x y * (if m ≤ level y then 0 else 1) := by
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · by_cases hmy : m ≤ level y <;> simp [hmy]
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    · intro k _ hk; simp [hk]
    · simp
  have hR : ∑ k : d, (∑ j : d, (if x = j then if level x = m then (1 : ℂ) else 0 else 0) * A j k) *
        (if k = y then if level k = m - 1 then (1 : ℂ) else 0 else 0) =
      (if level x = m then (1 : ℂ) else 0) * A x y * (if level y = m - 1 then 1 else 0) := by
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    · intro k _ hk; simp [hk]
    · simp
  rw [hL, hR]
  by_cases hmx : m ≤ level x
  · by_cases hmy : m ≤ level y
    · have hny : level y ≠ m - 1 := by omega
      simp [hmx, hmy, hny]
    · by_cases hx : level x = m
      · by_cases hy : level y = m - 1
        · have hnot : ¬ m ≤ m - 1 := by omega
          simp [hx, hy, hnot]
        · have hgap : level y + 1 < level x := by omega
          simp [htrid x y (Or.inr hgap)]
      · have hgap : level y + 1 < level x := by omega
        simp [htrid x y (Or.inr hgap)]
  · have hnx : level x ≠ m := by omega
    simp [hmx, hnx]


/-- Absolute continuity permits integration even if the norm vanishes on a
positive-measure set. At any zero, the norm has a local minimum. -/
private lemma ac_norm_growth {E : Type} [NormedAddCommGroup E]
    {φ : ℝ → E} {b : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hac : AbsolutelyContinuousOnInterval φ 0 s)
    (hint : IntervalIntegrable b volume 0 s)
    (hb : ∀ x, 0 ≤ b x)
    (hsq : ∀ᵐ x ∂volume.restrict (Icc 0 s), ∃ dval : ℝ,
      HasDerivAt (fun u => ‖φ u‖ ^ 2) dval x ∧ dval ≤ 2 * ‖φ x‖ * b x) :
    ‖φ s‖ - ‖φ 0‖ ≤ ∫ x in (0 : ℝ)..s, b x := by
  let f : ℝ → ℝ := fun x => ‖φ x‖
  have hf : AbsolutelyContinuousOnInterval f 0 s :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hac
  change f s - f 0 ≤ _
  rw [← hf.integral_deriv_eq_sub]
  refine intervalIntegral.integral_mono_ae_restrict hs hf.intervalIntegrable_deriv hint ?_
  have hd := hf.ae_differentiableAt
  rw [uIcc_of_le hs, ← ae_restrict_iff' measurableSet_Icc] at hd
  filter_upwards [hsq, hd] with x hx hdx
  rcases (norm_nonneg (φ x)).eq_or_lt with hz | hp
  · have hmin : IsLocalMin f x := Filter.Eventually.of_forall fun y =>
      show ‖φ x‖ ≤ ‖φ y‖ from hz.ge.trans (norm_nonneg (φ y))
    exact hmin.deriv_eq_zero.le.trans (hb x)
  obtain ⟨v, hv, hle⟩ := hx
  have heq : 2 * ‖φ x‖ * deriv f x = v := by
    simpa [f] using (hdx.hasDerivAt.pow 2).unique hv
  exact le_of_mul_le_mul_left (heq.le.trans hle) (by positivity : 0 < 2 * ‖φ x‖)

set_option maxHeartbeats 1600000 in
/-- A.5 on a finite register for every absolutely continuous solution.
No continuity or integrability of the full generator is needed. -/
theorem lem_occupation_ae {d : Type} [Fintype d] [DecidableEq d]
    (H : ℝ → HermitianMat d ℂ)
    (level : d → ℕ)
    (ψ : ℝ → EuclideanSpace ℂ d)
    {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hac : AbsolutelyContinuousOnInterval ψ 0 t)
    (hψ_ode : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t),
      HasDerivAt ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) ((-Complex.I) • (H s).mat) (ψ s)) s)
    (hψ_norm : ‖ψ 0‖ ≤ 1)
    (hψ_zero : ∀ x : d, level x ≠ 0 → (ψ 0).ofLp x = 0)
    (htrid : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), ∀ x y : d,
      level x + 1 < level y ∨ level y + 1 < level x → (H s).mat x y = 0)
    (hblk : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), ∀ m : ℕ, 1 ≤ m →
      ‖projEq level m * (H s).mat * projEq level (m - 1)‖ ≤ a * Real.sqrt m)
    (m : ℕ) :
    occNorm level m (ψ t) ≤ (a * t) ^ m / Real.sqrt (Nat.factorial m) := by
  have hψ_cont : ContinuousOn ψ (Icc 0 t) := by
    simpa [uIcc_of_le ht] using hac.continuousOn
  have hsub : ∀ {s}, s ∈ Icc (0 : ℝ) t → AbsolutelyContinuousOnInterval ψ 0 s :=
    fun {s} hs => hac.mono (by rw [uIcc_of_le hs.1, uIcc_of_le ht]; exact Icc_subset_Icc_right hs.2)
  have hnorm_const : ∀ s ∈ Icc (0 : ℝ) t, ‖ψ s‖ ≤ 1 := by
    intro s hs
    have hzero := ac_norm_growth hs.1 (hsub hs) (b := fun _ => 0)
      intervalIntegrable_const (fun _ => le_rfl) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) hψ_ode] with r hr
        refine ⟨_, euclidean_norm_sq_hasDerivAt hr, ?_⟩
        rw [Matrix.ofLp_toEuclideanCLM, herm_quad_neg_I_re_zero (H r).mat (H r).H, mul_zero, mul_zero])
    simp only [intervalIntegral.integral_zero, sub_nonpos] at hzero
    exact hzero.trans hψ_norm
  have hstep : ∀ (n : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) t →
      occNorm level (n + 1) (ψ s) ≤
        a * Real.sqrt (n + 1 : ℕ) * ∫ u in (0 : ℝ)..s, occNorm level n (ψ u) := by
    intro n s hs
    let Pm : Matrix d d ℂ := projGe level (n + 1)
    let PmCLM : EuclideanSpace ℂ d →L[ℝ] EuclideanSpace ℂ d :=
      (Matrix.toEuclideanCLM (𝕜 := ℂ) Pm).restrictScalars ℝ
    let φ : ℝ → EuclideanSpace ℂ d := fun r => PmCLM (ψ r)
    have hφ_norm : ∀ r, ‖φ r‖ = occNorm level (n + 1) (ψ r) := fun _ => rfl
    have hφ_zero : φ 0 = 0 := by
      ext x
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) Pm (ψ 0)).ofLp x = 0
      rw [Matrix.ofLp_toEuclideanCLM]
      simp only [Pm, projGe, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
      change ∑ y : d, (if x = y then if n + 1 ≤ level x then (1 : ℂ) else 0 else 0) * (ψ 0).ofLp y = 0
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hxy : x = y
      · subst hxy
        by_cases hl : n + 1 ≤ level x
        · rw [hψ_zero x (by omega), mul_zero]
        · simp [hl]
      · simp [hxy]
    have hφ_sq_le : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) t),
        ∃ dval : ℝ, HasDerivAt (fun u => ‖φ u‖ ^ 2) dval r ∧
          dval ≤ 2 * ‖φ r‖ * (a * Real.sqrt (n + 1 : ℕ) * occNorm level n (ψ r)) := by
      filter_upwards [hψ_ode, htrid, hblk] with r hr htri hb
      have hd := PmCLM.hasFDerivAt.comp_hasDerivAt r hr
      refine ⟨_, euclidean_norm_sq_hasDerivAt hd, ?_⟩
      let v : d → ℂ := (PmCLM (Matrix.toEuclideanCLM (𝕜 := ℂ) ((-Complex.I) • (H r).mat) (ψ r))).ofLp
      have hv_raw : v = (Pm * ((-Complex.I) • (H r).mat)) *ᵥ (ψ r).ofLp := by
        dsimp only [v, PmCLM]
        change (Matrix.toEuclideanCLM (𝕜 := ℂ) Pm
          (Matrix.toEuclideanCLM (𝕜 := ℂ) ((-Complex.I) • (H r).mat) (ψ r))).ofLp = _
        rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
      have hv_eq : v = ((-Complex.I) • (Pm * (H r).mat * Pm)) *ᵥ (φ r).ofLp +
          ((-Complex.I) • (projEq level (n + 1) * (H r).mat * projEq level n)) *ᵥ
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe level n) (ψ r)).ofLp := by
        have hPm_idemp : Pm * Pm = Pm := by
          ext x y
          simp only [Pm, projGe, Matrix.mul_apply, Matrix.diagonal_apply]
          rw [Finset.sum_eq_single x]
          · by_cases hxy : x = y
            · subst hxy; by_cases h : n + 1 ≤ level x <;> simp [h]
            · simp [hxy]
          · intro k _ hk; simp [Ne.symm hk]
          · simp
        have hEq_Ge : projEq level n * projGe level n = projEq level n := by
          ext x y
          simp only [projEq, projGe, Matrix.mul_apply, Matrix.diagonal_apply]
          rw [Finset.sum_eq_single x]
          · by_cases hxy : x = y
            · subst hxy
              by_cases h : level x = n
              · simp [h]
              · simp [h]
            · simp [hxy]
          · intro k _ hk; simp [Ne.symm hk]
          · simp
        have hsplit : Pm * (H r).mat =
            Pm * (H r).mat * Pm + Pm * (H r).mat * (1 - Pm) := by
          rw [Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
        have htrid_r := projGe_mul_trid_compl level (H r).mat htri (Nat.succ_pos n)
        conv_lhs => rw [hv_raw, Matrix.mul_smul, hsplit, smul_add, Matrix.add_mulVec]
        congr 1
        · change ((-Complex.I) • (Pm * (H r).mat * Pm)) *ᵥ (ψ r).ofLp =
            ((-Complex.I) • (Pm * (H r).mat * Pm)) *ᵥ (Pm *ᵥ (ψ r).ofLp)
          rw [Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
            Matrix.mul_assoc, hPm_idemp]
        · change ((-Complex.I) • (Pm * (H r).mat * (1 - Pm))) *ᵥ (ψ r).ofLp =
            ((-Complex.I) • (projEq level (n + 1) * (H r).mat * projEq level n)) *ᵥ
              (projGe level n *ᵥ (ψ r).ofLp)
          rw [Matrix.mulVec_mulVec, Matrix.smul_mul]
          have hR_eq : projEq level (n + 1) * (H r).mat * projEq level n * projGe level n =
              projEq level (n + 1) * (H r).mat * projEq level n := by
            rw [Matrix.mul_assoc (projEq level (n + 1) * (H r).mat), hEq_Ge]
          rw [hR_eq]
          exact congrArg (fun M => ((-Complex.I) • M) *ᵥ (ψ r).ofLp) (by simpa [Pm] using htrid_r)
      have hPmH : (Pm * (H r).mat * Pm)ᴴ = Pm * (H r).mat * Pm := by
        have hPmH' : Pmᴴ = Pm := by
          ext x y; simp only [Pm, projGe, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
          by_cases hxy : x = y
          · subst hxy; by_cases h : n + 1 ≤ level x <;> simp [h]
          · simp [hxy, Ne.symm hxy]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPmH', (H r).H, Matrix.mul_assoc]
      change 2 * (star (φ r).ofLp ⬝ᵥ v).re ≤ _
      rw [hv_eq, dotProduct_add, Complex.add_re, herm_quad_neg_I_re_zero _ hPmH, zero_add]
      let B : Matrix d d ℂ := projEq level (n + 1) * (H r).mat * projEq level n
      let w : EuclideanSpace ℂ d :=
        Matrix.toEuclideanCLM (𝕜 := ℂ) ((-Complex.I) • B)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe level n) (ψ r))
      have hw_ofLp : w.ofLp =
          ((-Complex.I) • B) *ᵥ (Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe level n) (ψ r)).ofLp :=
        Matrix.ofLp_toEuclideanCLM _ _
      have hre_le : (star (φ r).ofLp ⬝ᵥ w.ofLp).re ≤ ‖φ r‖ * ‖w‖ := by
        have hin : star (φ r).ofLp ⬝ᵥ w.ofLp = inner ℂ (φ r) w := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rw [hin]
        exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have hw_le : ‖w‖ ≤ a * Real.sqrt (n + 1 : ℕ) * occNorm level n (ψ r) := by
        have hI : ‖(-Complex.I : ℂ)‖ = 1 := by simp
        calc ‖w‖
            ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((-Complex.I) • B)‖ *
                ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe level n) (ψ r)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖(-Complex.I) • B‖ * occNorm level n (ψ r) := rfl
          _ = ‖B‖ * occNorm level n (ψ r) := by rw [norm_smul, hI, one_mul]
          _ ≤ (a * Real.sqrt (n + 1 : ℕ)) * occNorm level n (ψ r) :=
              mul_le_mul_of_nonneg_right (hb (n + 1) (Nat.succ_pos n)) (norm_nonneg _)
      rw [← hw_ofLp]
      have hprod := mul_le_mul_of_nonneg_left hw_le (norm_nonneg (φ r))
      linarith
    have hocc_cont : ContinuousOn (fun u => occNorm level n (ψ u)) (Icc 0 t) := by
      let PnCLM : EuclideanSpace ℂ d →L[ℝ] EuclideanSpace ℂ d :=
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe level n)).restrictScalars ℝ
      exact (PnCLM.continuous.comp_continuousOn hψ_cont).norm
    rw [← hφ_norm]
    have h := ac_norm_growth hs.1
      (PmCLM.lipschitzWith.comp_absolutelyContinuousOnInterval (hsub hs))
      (b := fun u => a * Real.sqrt (n + 1 : ℕ) * occNorm level n (ψ u))
      ((hocc_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1 |>.const_mul _)
      (fun u => mul_nonneg (mul_nonneg ha (Real.sqrt_nonneg _)) (norm_nonneg _))
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) hφ_sq_le)
    change ‖φ s‖ - ‖φ 0‖ ≤ _ at h
    rwa [hφ_zero, norm_zero, sub_zero, intervalIntegral.integral_const_mul] at h
  suffices hgen : ∀ (k : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) t →
      occNorm level k (ψ s) ≤ (a * s) ^ k / Real.sqrt (Nat.factorial k) from
    hgen m ⟨ht, le_rfl⟩
  intro k
  induction k with
  | zero =>
      intro s hs
      unfold occNorm
      rw [projGe_zero]
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix d d ℂ) (ψ s) = ψ s := by
        ext x; simp
      rw [h1]; simpa using hnorm_const s hs
  | succ n ih =>
      intro s hs
      have hocc_cont : ContinuousOn (fun u => occNorm level n (ψ u)) (Icc 0 t) := by
        let PnCLM : EuclideanSpace ℂ d →L[ℝ] EuclideanSpace ℂ d :=
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe level n)).restrictScalars ℝ
        exact (PnCLM.continuous.comp_continuousOn hψ_cont).norm
      have hint_L : IntervalIntegrable (fun u => occNorm level n (ψ u)) volume 0 s :=
        (hocc_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
      have hcont_R : Continuous (fun u : ℝ => (a * u) ^ n / Real.sqrt (Nat.factorial n)) :=
        ((continuous_const.mul continuous_id).pow n).div_const _
      have hint_le : ∫ u in (0 : ℝ)..s, occNorm level n (ψ u) ≤
          ∫ u in (0 : ℝ)..s, (a * u) ^ n / Real.sqrt (Nat.factorial n) :=
        intervalIntegral.integral_mono_on hs.1 hint_L (hcont_R.intervalIntegrable 0 s)
          fun u hu => ih ⟨hu.1, hu.2.trans hs.2⟩
      have hint_eval : ∫ u in (0 : ℝ)..s, (a * u) ^ n / Real.sqrt (Nat.factorial n) =
          (a ^ n / Real.sqrt (Nat.factorial n)) * (s ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
        have hrew : (fun u : ℝ => (a * u) ^ n / Real.sqrt (Nat.factorial n)) =
            fun u => (a ^ n / Real.sqrt (Nat.factorial n)) * u ^ n := funext fun u => by
          rw [mul_pow]; ring
        rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
        simp
      have hcomb := (hstep n hs).trans
        (mul_le_mul_of_nonneg_left hint_le (mul_nonneg ha (Real.sqrt_nonneg _)))
      rw [hint_eval] at hcomb
      refine hcomb.trans (le_of_eq ?_)
      have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hsqrt_n1 : Real.sqrt (n + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn1_pos).ne'
      have hsqrt_fact : Real.sqrt (Nat.factorial n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hfact_pos).ne'
      have hfact_succ : Real.sqrt (Nat.factorial (n + 1) : ℝ) =
          Real.sqrt (n + 1 : ℝ) * Real.sqrt (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.sqrt_mul hn1_pos.le]
      rw [hfact_succ, mul_pow, pow_succ a n]
      push_cast
      field_simp [hn1_pos.ne', hsqrt_n1, hsqrt_fact]
      linear_combination (a ^ n * a * s ^ (n + 1)) * Real.sq_sqrt hn1_pos.le


end WUP.FeedbackInfo

