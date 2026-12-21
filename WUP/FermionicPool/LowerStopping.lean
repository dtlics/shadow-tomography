import WUP.FermionicPool.LowerMoments

/-!
# Fermionic Pool Edge KL & Hellinger Stopping Time (`WUP.FermionicPool.LowerStopping`)

Section 3 of Appendix K.5 (`app_pool_lower.tex`) of *What Uncertainty Protects*:
- **Section 3.1:** Exponential Jensen lower bound `Tr(A T_j(t)) ≥ exp(ℓ_j - 8 k t^2)` and
  `1 + v_j ≥ 1 - 8 k t^2 ≥ 3/4`.
- **Section 3.2:** Clipped-KL edge divergence `edge_kl_bound` (`eq:edge-cost`).
- **Section 3.3:** Linear-term removal law `Q_j`, second-moment bound (`eq:nonlinear`),
  Hellinger stopping time (`tvDist ≤ 1/10`), and `hellinger_stopping_nonlinear`.
-/

noncomputable section

namespace WUP.FermionicPool

open BigOperators Finset WUP.Foundations WUP.LowerBounds
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder Matrix HermitianMat


section JensenLowerBound

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Elementary inequality: for `|x| ≤ 1 / 2`, `exp(x - 2 x^2) ≤ 1 + x`
    (equivalently `log(1 + x) ≥ x - 2 x^2`). -/
lemma exp_sub_two_sq_le_one_add {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.exp (x - 2 * x ^ 2) ≤ 1 + x := by
  have hx1 : -1 / 2 ≤ x := by linarith [(abs_le.mp hx).1]
  have hx2 : x ≤ 1 / 2 := (abs_le.mp hx).2
  let g : ℝ → ℝ := fun u => (1 + u) * Real.exp (-u + 2 * u ^ 2)
  have hg0 : g 0 = 1 := by simp [g]
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (u * (3 + 4 * u) * Real.exp (-u + 2 * u ^ 2)) u := by
    intro u
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)
    have hpow : HasDerivAt (fun y : ℝ => -y + 2 * y ^ 2) (-1 + 4 * u) u := by
      have ha : HasDerivAt (fun y : ℝ => -y) (-1) u := (hasDerivAt_id u).fun_neg
      have hb : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (4 * u) u := by
        have := (hasDerivAt_pow 2 u).const_mul 2
        have hv : 2 * ((2 : ℕ) * u ^ (2 - 1)) = 4 * u := by norm_num; ring
        rwa [hv] at this
      exact ha.fun_add hb
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y + 2 * y ^ 2))
        (Real.exp (-u + 2 * u ^ 2) * (-1 + 4 * u)) u := hpow.exp
    have hm := h1.fun_mul h2
    have hv : 1 * Real.exp (-u + 2 * u ^ 2) + (1 + u) * (Real.exp (-u + 2 * u ^ 2) * (-1 + 4 * u)) =
        u * (3 + 4 * u) * Real.exp (-u + 2 * u ^ 2) := by ring
    rwa [hv] at hm
  have hg_ge1 : 1 ≤ g x := by
    rcases le_total 0 x with hx0 | hx0
    · have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        · exact fun u _ => (hg_deriv u).continuousAt.continuousWithinAt
        · exact fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          rw [(hg_deriv u).deriv]
          have h1 : 0 ≤ u := hu.1.le
          have h2 : 0 ≤ 3 + 4 * u := by linarith
          exact mul_nonneg (mul_nonneg h1 h2) (Real.exp_pos _).le
      have := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx2⟩ hx0
      rwa [hg0] at this
    · have hanti : AntitoneOn g (Set.Icc (-1 / 2) 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 2) 0)
        · exact fun u _ => (hg_deriv u).continuousAt.continuousWithinAt
        · exact fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          rw [(hg_deriv u).deriv]
          have h1 : u ≤ 0 := hu.2.le
          have h2 : 0 ≤ 3 + 4 * u := by linarith [hu.1]
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 h2) (Real.exp_pos _).le
      have := hanti ⟨hx1, hx0⟩ ⟨by norm_num, le_rfl⟩ hx0
      rwa [hg0] at this
  have hmul := mul_le_mul_of_nonneg_right hg_ge1 (Real.exp_pos (x - 2 * x ^ 2)).le
  rw [one_mul] at hmul
  dsimp only [g] at hmul
  rw [mul_assoc, ← Real.exp_add] at hmul
  have h0 : (-x + 2 * x ^ 2) + (x - 2 * x ^ 2) = 0 := by ring
  rw [h0, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- **Exponential Jensen lower bound (`app_pool_lower.tex` L168–172):**
    For `‖J.mat‖ ≤ 2`, `|t| ≤ 1 / 4`, and ANY `k`-copy state `A`:
    `exp(Tr(A U) - 8 k t^2) ≤ Tr(A T(t))`. -/
theorem tensorPerturb_jensen_lower (k : ℕ) (J : HermitianMat d ℂ) {t : ℝ}
    (hJ : ‖J.mat‖ ≤ 2) (ht : |t| ≤ 1 / 4) (A : MState (Fin k → d)) :
    Real.exp (A.exp_val (tensorLinearOp k J t) - 8 * (k : ℝ) * t ^ 2) ≤
      A.exp_val (tensorPerturbHerm k J t) := by
  let U := J.H.eigenvectorUnitary
  let ev := J.H.eigenvalues
  have hev_le : ∀ i : d, |ev i| ≤ 2 := by
    intro i
    have : Nonempty d := ⟨i⟩
    have hmem : ev i ∈ spectrum ℝ J.mat := by
      rw [J.H.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
    have hle : ‖ev i‖ ≤ ‖J.mat‖ := spectrum.norm_le_norm_of_mem hmem
    rw [Real.norm_eq_abs] at hle
    exact hle.trans hJ
  have hspec : J.mat = U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ :=
    hermitian_spectral_eq J
  have hU_mul : U.valᴴ * U.val = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp U.2
    rwa [Matrix.star_eq_conjTranspose] at h
  have hUUh : U.val * U.valᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp U.2
    rwa [Matrix.star_eq_conjTranspose] at h
  let Uk : Matrix (Fin k → d) (Fin k → d) ℂ := Matrix.piProd (fun _ : Fin k => U.val)
  have hUkH : Ukᴴ = Matrix.piProd (fun _ : Fin k => U.valᴴ) := by
    ext a b; simp [Uk, Matrix.piProd, Matrix.conjTranspose_apply, RCLike.star_def]
  have hpiProd_mul : ∀ X Y : Matrix d d ℂ,
      Matrix.piProd (fun _ : Fin k => X) * Matrix.piProd (fun _ : Fin k => Y) =
        Matrix.piProd (fun _ : Fin k => X * Y) := by
    intro X Y; ext a b
    simp only [Matrix.mul_apply, Matrix.piProd, Matrix.of_apply]
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun t w => X (a t) w * Y w (b t))).symm
  have hUk_unit : Uk * Ukᴴ = 1 := by
    rw [hUkH, hpiProd_mul, hUUh]
    ext a b; simp only [Matrix.piProd, Matrix.of_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · rw [ite_eq_right hab]
      obtain ⟨b₀, hb₀⟩ : ∃ b₀, a b₀ ≠ b b₀ := by
        by_contra hall; push Not at hall; exact hab (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ b₀) (ite_eq_right hb₀)
  let A_diag : Matrix (Fin k → d) (Fin k → d) ℂ := Ukᴴ * A.m * Uk
  let p : (Fin k → d) → ℝ := fun x => (A_diag x x).re
  have hp_nn : ∀ x : Fin k → d, 0 ≤ p x := by
    intro x
    have hpsd : A_diag.PosSemidef := by
      have h := A.psd.mul_mul_conjTranspose_same Ukᴴ
      simpa [A_diag, Matrix.conjTranspose_conjTranspose] using h
    have hnn := hpsd.diag_nonneg (i := x)
    exact (Complex.le_def.mp hnn).1
  have hp_sum : ∑ x : Fin k → d, p x = 1 := by
    have htr : A_diag.trace = A.m.trace := by
      dsimp only [A_diag]; rw [Matrix.trace_mul_cycle, hUk_unit, Matrix.one_mul]
    have hre := congrArg Complex.re htr
    rw [Matrix.trace, Complex.re_sum] at hre
    have h1 : A.m.trace.re = 1 := A.tr
    simpa [Matrix.diag_apply, p, h1] using hre
  -- Diagonalize `tensorPerturbHerm k J t` and `tensorLinearOp k J t` by `Uk`!
  have hT_diag : (tensorPerturbHerm k J t).mat =
      Uk * Matrix.diagonal (fun x : Fin k → d => ((∏ b : Fin k, (1 + t * ev (x b)) : ℝ) : ℂ)) * Ukᴴ := by
    have h1t : (1 : Matrix d d ℂ) + (t : ℂ) • J.mat =
        U.val * Matrix.diagonal (fun i : d => ((1 + t * ev i : ℝ) : ℂ)) * U.valᴴ := by
      rw [hspec]
      have h1 : (1 : Matrix d d ℂ) = U.val * (1 : Matrix d d ℂ) * U.valᴴ := by
        rw [Matrix.mul_one, hUUh]
      nth_rw 1 [h1]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext i j
      by_cases hij : i = j <;> simp [hij]
    have hdiag_pi : Matrix.piProd (fun _ : Fin k => Matrix.diagonal (fun i : d => ((1 + t * ev i : ℝ) : ℂ))) =
        Matrix.diagonal (fun x : Fin k → d => ((∏ b : Fin k, (1 + t * ev (x b)) : ℝ) : ℂ)) := by
      ext x y
      simp only [Matrix.piProd, Matrix.of_apply, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy; simp [Complex.ofReal_prod]
      · rw [ite_eq_right hxy]
        obtain ⟨b₀, hb₀⟩ : ∃ b₀, x b₀ ≠ y b₀ := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        exact Finset.prod_eq_zero (Finset.mem_univ b₀) (ite_eq_right hb₀)
    change Matrix.piProd (fun _ : Fin k => (1 : Matrix d d ℂ) + (t : ℂ) • J.mat) = _
    simp_rw [h1t]
    rw [← hpiProd_mul, ← hpiProd_mul, ← hUkH, hdiag_pi]
  have hT_exp : A.exp_val (tensorPerturbHerm k J t) =
      ∑ x : Fin k → d, p x * ∏ b : Fin k, (1 + t * ev (x b)) := by
    change (A.m * (tensorPerturbHerm k J t).mat).trace.re = _
    rw [hT_diag]
    have hcyc : (A.m * (Uk * Matrix.diagonal (fun x : Fin k → d => ((∏ b : Fin k, (1 + t * ev (x b)) : ℝ) : ℂ)) * Ukᴴ)).trace =
        (A_diag * Matrix.diagonal (fun x : Fin k → d => ((∏ b : Fin k, (1 + t * ev (x b)) : ℝ) : ℂ))).trace := by
      dsimp only [A_diag]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]
    rw [hcyc, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, p]
    rw [mul_comm, Complex.re_ofReal_mul, mul_comm]
  have hU_exp : A.exp_val (tensorLinearOp k J t) =
      ∑ x : Fin k → d, p x * ∑ b : Fin k, t * ev (x b) := by
    have hU_diag : (tensorLinearOp k J t).mat =
        Uk * Matrix.diagonal (fun x : Fin k → d => ((∑ b : Fin k, t * ev (x b) : ℝ) : ℂ)) * Ukᴴ := by
      unfold tensorLinearOp
      rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
      have hsite : ∀ b : Fin k, (singleSiteHerm k b J).mat =
          Uk * Matrix.diagonal (fun x : Fin k → d => (ev (x b) : ℂ)) * Ukᴴ := by
        intro b
        have hdiag_b : Matrix.diagonal (fun x : Fin k → d => (ev (x b) : ℂ)) =
            Matrix.piProd (fun c : Fin k => if c = b then Matrix.diagonal (fun i => (ev i : ℂ)) else 1) := by
          ext x y
          simp only [Matrix.piProd, Matrix.of_apply, Matrix.diagonal_apply]
          by_cases hxy : x = y
          · subst hxy; rw [ite_eq_left rfl, Finset.prod_eq_single b]
            · simp
            · intro c _ hcb; simp [hcb]
            · simp
          · rw [ite_eq_right hxy]
            obtain ⟨c₀, hc₀⟩ : ∃ c₀, x c₀ ≠ y c₀ := by
              by_contra hall; push Not at hall; exact hxy (funext hall)
            refine (Finset.prod_eq_zero (Finset.mem_univ c₀) ?_).symm
            split_ifs <;> simp [hc₀]
        rw [hdiag_b]
        -- Coordinatewise `U * (if c = b then D else 1) * Uᴴ = if c = b then J else 1`!
        have hmul_pi : ∀ f g : Fin k → Matrix d d ℂ,
            Matrix.piProd f * Matrix.piProd g = Matrix.piProd (fun c => f c * g c) := by
          intro f g; ext x y
          simp only [Matrix.mul_apply, Matrix.piProd, Matrix.of_apply]
          simp_rw [← Finset.prod_mul_distrib]
          exact (Fintype.prod_sum (fun c w => f c (x c) w * g c w (y c))).symm
        rw [hUkH, hmul_pi, hmul_pi]
        change Matrix.piProd (fun c : Fin k => if c = b then J.mat else 1) = _
        congr 1; funext c
        by_cases hcb : c = b
        · simp [hcb, hspec]
        · simp [hcb, hUUh]
      simp_rw [hsite]
      rw [← Finset.sum_mul, ← Matrix.mul_sum, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext x y
      simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.diagonal_apply, Complex.real_smul]
      by_cases hxy : x = y
      · subst hxy; simp [Finset.mul_sum]
      · simp [hxy]
    change (A.m * (tensorLinearOp k J t).mat).trace.re = _
    rw [hU_diag]
    have hcyc : (A.m * (Uk * Matrix.diagonal (fun x : Fin k → d => ((∑ b : Fin k, t * ev (x b) : ℝ) : ℂ)) * Ukᴴ)).trace =
        (A_diag * Matrix.diagonal (fun x : Fin k → d => ((∑ b : Fin k, t * ev (x b) : ℝ) : ℂ))).trace := by
      dsimp only [A_diag]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]
    rw [hcyc, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, p]
    rw [mul_comm, Complex.re_ofReal_mul, mul_comm]
  rw [hT_exp, hU_exp]
  have hpt : ∀ x : Fin k → d,
      Real.exp ((∑ b : Fin k, t * ev (x b)) - 8 * (k : ℝ) * t ^ 2) ≤
        ∏ b : Fin k, (1 + t * ev (x b)) := by
    intro x
    have hcoord : ∀ b : Fin k, Real.exp (t * ev (x b) - 2 * (t * ev (x b)) ^ 2) ≤ 1 + t * ev (x b) := by
      intro b
      refine exp_sub_two_sq_le_one_add ?_
      rw [abs_mul]
      have h1 := hev_le (x b)
      nlinarith [abs_nonneg t, abs_nonneg (ev (x b))]
    have hprod_le : ∏ b : Fin k, Real.exp (t * ev (x b) - 2 * (t * ev (x b)) ^ 2) ≤
        ∏ b : Fin k, (1 + t * ev (x b)) := by
      have aux : ∀ S : Finset (Fin k),
          ∏ b ∈ S, Real.exp (t * ev (x b) - 2 * (t * ev (x b)) ^ 2) ≤
            ∏ b ∈ S, (1 + t * ev (x b)) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hcoord a) ih (Finset.prod_nonneg fun b _ => (Real.exp_pos _).le)
              ((Real.exp_pos _).le.trans (hcoord a))
      exact aux Finset.univ
    rw [← Real.exp_sum] at hprod_le
    refine (Real.exp_le_exp.mpr ?_).trans hprod_le
    rw [Finset.sum_sub_distrib]
    have hsq_le : ∑ b : Fin k, 2 * (t * ev (x b)) ^ 2 ≤ 8 * (k : ℝ) * t ^ 2 := by
      calc ∑ b : Fin k, 2 * (t * ev (x b)) ^ 2
          ≤ ∑ _b : Fin k, 8 * t ^ 2 := by
            refine Finset.sum_le_sum fun b _ => ?_
            have h1 := hev_le (x b)
            have h2 : (ev (x b)) ^ 2 ≤ 4 := by nlinarith [sq_abs (ev (x b)), abs_nonneg (ev (x b))]
            nlinarith [sq_nonneg t]
        _ = 8 * (k : ℝ) * t ^ 2 := by simp [Finset.sum_const]; ring
    linarith
  have hshift : (∑ x : Fin k → d, p x * ∑ b : Fin k, t * ev (x b)) - 8 * (k : ℝ) * t ^ 2 =
      ∑ x : Fin k → d, p x * ((∑ b : Fin k, t * ev (x b)) - 8 * (k : ℝ) * t ^ 2) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
  rw [hshift]
  calc Real.exp (∑ x : Fin k → d, p x * ((∑ b : Fin k, t * ev (x b)) - 8 * (k : ℝ) * t ^ 2))
      ≤ ∑ x : Fin k → d, p x * Real.exp ((∑ b : Fin k, t * ev (x b)) - 8 * (k : ℝ) * t ^ 2) := by
        simpa [smul_eq_mul] using convexOn_exp.map_sum_le (fun x _ => hp_nn x) hp_sum
          (fun x _ => Set.mem_univ _)
    _ ≤ ∑ x : Fin k → d, p x * ∏ b : Fin k, (1 + t * ev (x b)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hp_nn x)

/-- **1-line corollary (`app_pool_lower.tex` L217):** `1 + v_j ≥ 1 - 8 k t^2` (so `≥ 3/4` for `k t^2 ≤ 1/32`)! -/
theorem higher_order_lower_bound (k : ℕ) (J : HermitianMat d ℂ) {t : ℝ}
    (hJ : ‖J.mat‖ ≤ 2) (ht : |t| ≤ 1 / 4) (A : MState (Fin k → d)) :
    1 - 8 * (k : ℝ) * t ^ 2 ≤ 1 + A.exp_val (tensorHigherOp k J t) := by
  have hj := tensorPerturb_jensen_lower k J hJ ht A
  have hlin := Real.add_one_le_exp (A.exp_val (tensorLinearOp k J t) - 8 * (k : ℝ) * t ^ 2)
  have hsplit : A.exp_val (tensorPerturbHerm k J t) =
      1 + A.exp_val (tensorLinearOp k J t) + A.exp_val (tensorHigherOp k J t) := by
    rw [tensorPerturbHerm_split]
    change ⟪A.M, 1 + tensorLinearOp k J t + tensorHigherOp k J t⟫_ℝ = _
    rw [inner_add_right, inner_add_right, HermitianMat.inner_one, A.tr]; rfl
  linarith

end JensenLowerBound

/-! ## Section 3.2: Clipped-KL Edge Divergence (`edge_kl_bound`, `eq:edge-cost`) -/

section EdgeKLBound

/-- Mutual absolute continuity of `Λ(ω_k(ρ))` and `Λ(ω_k(ρ'))` under a bounded symmetric perturbation. -/
lemma symState_perturb_absCont {d : Type*} [Fintype d] [DecidableEq d]
    (k : ℕ) (ρ ρ' : MState d) (J : HermitianMat d ℂ) {t : ℝ}
    (hJ : ‖J.mat‖ ≤ 2) (ht : |t| ≤ 1 / 4)
    (hconj : ρ.M.sqrt.mat * ((1 : Matrix d d ℂ) + (t : ℂ) • J.mat) * ρ.M.sqrt.mat = ρ'.m)
    {mOut : ℕ} (Λ : POVM (Fin mOut) (Fin k → d)) :
    AbsCont (Λ.measure (symState k ρ)) (Λ.measure (symState k ρ')) ∧
    AbsCont (Λ.measure (symState k ρ')) (Λ.measure (symState k ρ)) := by
  have hT_bd : ((1 / 2 : ℝ) ^ k) • (1 : HermitianMat (Fin k → d) ℂ) ≤ tensorPerturbHerm k J t ∧
      tensorPerturbHerm k J t ≤ ((3 / 2 : ℝ) ^ k) • (1 : HermitianMat (Fin k → d) ℂ) := by
    let U := J.H.eigenvectorUnitary
    let ev := J.H.eigenvalues
    have hev_le : ∀ i : d, |ev i| ≤ 2 := fun i => by
      have : Nonempty d := ⟨i⟩
      have hmem : ev i ∈ spectrum ℝ J.mat := by
        rw [J.H.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
      have hle : ‖ev i‖ ≤ ‖J.mat‖ := spectrum.norm_le_norm_of_mem hmem
      rw [Real.norm_eq_abs] at hle; exact hle.trans hJ
    have hspec : J.mat = U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ := hermitian_spectral_eq J
    have hUUh : U.val * U.valᴴ = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff).mp U.2; rwa [Matrix.star_eq_conjTranspose] at h
    let Uk : Matrix (Fin k → d) (Fin k → d) ℂ := Matrix.piProd (fun _ : Fin k => U.val)
    have hUkH : Ukᴴ = Matrix.piProd (fun _ : Fin k => U.valᴴ) := by
      ext a b; simp [Uk, Matrix.piProd, Matrix.conjTranspose_apply, RCLike.star_def]
    have hpiProd_mul : ∀ X Y : Matrix d d ℂ,
        Matrix.piProd (fun _ : Fin k => X) * Matrix.piProd (fun _ : Fin k => Y) =
          Matrix.piProd (fun _ : Fin k => X * Y) := by
      intro X Y; ext a b
      simp only [Matrix.mul_apply, Matrix.piProd, Matrix.of_apply]
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun t w => X (a t) w * Y w (b t))).symm
    have hUk_unit : Uk * Ukᴴ = 1 := by
      rw [hUkH, hpiProd_mul, hUUh]
      ext a b; simp only [Matrix.piProd, Matrix.of_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · rw [ite_eq_right hab]
        obtain ⟨b₀, hb₀⟩ : ∃ b₀, a b₀ ≠ b b₀ := by
          by_contra hall; push Not at hall; exact hab (funext hall)
        exact Finset.prod_eq_zero (Finset.mem_univ b₀) (ite_eq_right hb₀)
    have hT_diag : (tensorPerturbHerm k J t).mat =
        Uk * Matrix.diagonal (fun x : Fin k → d => ((∏ b : Fin k, (1 + t * ev (x b)) : ℝ) : ℂ)) * Ukᴴ := by
      have h1t : (1 : Matrix d d ℂ) + (t : ℂ) • J.mat =
          U.val * Matrix.diagonal (fun i : d => ((1 + t * ev i : ℝ) : ℂ)) * U.valᴴ := by
        rw [hspec]
        have h1 : (1 : Matrix d d ℂ) = U.val * (1 : Matrix d d ℂ) * U.valᴴ := by rw [Matrix.mul_one, hUUh]
        nth_rw 1 [h1]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
      have hdiag_pi : Matrix.piProd (fun _ : Fin k => Matrix.diagonal (fun i : d => ((1 + t * ev i : ℝ) : ℂ))) =
          Matrix.diagonal (fun x : Fin k → d => ((∏ b : Fin k, (1 + t * ev (x b)) : ℝ) : ℂ)) := by
        ext x y; simp only [Matrix.piProd, Matrix.of_apply, Matrix.diagonal_apply]
        by_cases hxy : x = y
        · subst hxy; simp [Complex.ofReal_prod]
        · rw [ite_eq_right hxy]
          obtain ⟨b₀, hb₀⟩ : ∃ b₀, x b₀ ≠ y b₀ := by
            by_contra hall; push Not at hall; exact hxy (funext hall)
          exact Finset.prod_eq_zero (Finset.mem_univ b₀) (ite_eq_right hb₀)
      change Matrix.piProd (fun _ : Fin k => (1 : Matrix d d ℂ) + (t : ℂ) • J.mat) = _
      simp_rw [h1t]; rw [← hpiProd_mul, ← hpiProd_mul, ← hUkH, hdiag_pi]
    have hprod_bd : ∀ x : Fin k → d, (1 / 2 : ℝ) ^ k ≤ ∏ b : Fin k, (1 + t * ev (x b)) ∧
        ∏ b : Fin k, (1 + t * ev (x b)) ≤ (3 / 2 : ℝ) ^ k := by
      intro x
      have hfac : ∀ b : Fin k, 1 / 2 ≤ 1 + t * ev (x b) ∧ 1 + t * ev (x b) ≤ 3 / 2 := fun b => by
        have h1 : |t * ev (x b)| ≤ 1 / 2 := by
          rw [abs_mul]; nlinarith [hev_le (x b), abs_nonneg t, abs_nonneg (ev (x b))]
        constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
      have hlo : (1 / 2 : ℝ) ^ k ≤ ∏ b : Fin k, (1 + t * ev (x b)) := by
        have aux : ∀ S : Finset (Fin k), ∏ _b ∈ S, (1 / 2 : ℝ) ≤ ∏ b ∈ S, (1 + t * ev (x b)) := by
          intro S; induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hfac a).1 ih (by positivity) (by linarith [(hfac a).1])
        have h := aux Finset.univ
        rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
      have hhi : ∏ b : Fin k, (1 + t * ev (x b)) ≤ (3 / 2 : ℝ) ^ k := by
        have aux : ∀ S : Finset (Fin k), ∏ b ∈ S, (1 + t * ev (x b)) ≤ ∏ _b ∈ S, (3 / 2 : ℝ) := by
          intro S; induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hfac a).2 ih (Finset.prod_nonneg fun b _ => by linarith [(hfac b).1]) (by norm_num)
        have h := aux Finset.univ
        rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
      exact ⟨hlo, hhi⟩
    constructor
    · rw [← sub_nonneg, HermitianMat.zero_le_iff]
      have hsub : (tensorPerturbHerm k J t - ((1 / 2 : ℝ) ^ k) • (1 : HermitianMat (Fin k → d) ℂ)).mat =
          Uk * Matrix.diagonal (fun x : Fin k → d =>
            (((∏ b : Fin k, (1 + t * ev (x b))) - (1 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Ukᴴ := by
        rw [HermitianMat.mat_sub, hT_diag, HermitianMat.mat_smul, HermitianMat.mat_one]
        have h1 : (((1 / 2 : ℝ) ^ k : ℝ)) • (1 : Matrix (Fin k → d) (Fin k → d) ℂ) =
            Uk * Matrix.diagonal (fun _ => (((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Ukᴴ := by
          rw [show Matrix.diagonal (fun _ : Fin k → d => (((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) =
              (((1 / 2 : ℝ) ^ k : ℝ)) • (1 : Matrix _ _ ℂ) by
            ext a b; by_cases h : a = b <;> simp [h]]
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUk_unit]
        rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext a b; by_cases h : a = b <;> simp [h]
      rw [hsub]
      exact (Matrix.posSemidef_diagonal_iff.mpr fun x => by
        exact_mod_cast sub_nonneg.mpr (hprod_bd x).1).mul_mul_conjTranspose_same Uk
    · rw [← sub_nonneg, HermitianMat.zero_le_iff]
      have hsub : (((3 / 2 : ℝ) ^ k) • (1 : HermitianMat (Fin k → d) ℂ) - tensorPerturbHerm k J t).mat =
          Uk * Matrix.diagonal (fun x : Fin k → d =>
            (((3 / 2 : ℝ) ^ k - (∏ b : Fin k, (1 + t * ev (x b))) : ℝ) : ℂ)) * Ukᴴ := by
        rw [HermitianMat.mat_sub, hT_diag, HermitianMat.mat_smul, HermitianMat.mat_one]
        have h1 : (((3 / 2 : ℝ) ^ k : ℝ)) • (1 : Matrix (Fin k → d) (Fin k → d) ℂ) =
            Uk * Matrix.diagonal (fun _ => (((3 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Ukᴴ := by
          rw [show Matrix.diagonal (fun _ : Fin k → d => (((3 / 2 : ℝ) ^ k : ℝ) : ℂ)) =
              (((3 / 2 : ℝ) ^ k : ℝ)) • (1 : Matrix _ _ ℂ) by
            ext a b; by_cases h : a = b <;> simp [h]]
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUk_unit]
        rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext a b; by_cases h : a = b <;> simp [h]
      rw [hsub]
      exact (Matrix.posSemidef_diagonal_iff.mpr fun x => by
        exact_mod_cast sub_nonneg.mpr (hprod_bd x).2).mul_mul_conjTranspose_same Uk
  have hconj_k := (sym_likelihood_ratio k ρ ρ' J t hconj).1
  set ω := symState k ρ
  set ω' := symState k ρ'
  set z := symPartition k ρ' / symPartition k ρ
  have hz_pos : 0 < z := div_pos (by linarith [(sym_cycle_count_bound k ρ').1])
    (by linarith [(sym_cycle_count_bound k ρ).1])
  have hdom : ((1 / 2 : ℝ) ^ k) • ω.M ≤ z • ω'.M ∧ z • ω'.M ≤ ((3 / 2 : ℝ) ^ k) • ω.M := by
    constructor
    · rw [← sub_nonneg]
      have heq : z • ω'.M - ((1 / 2 : ℝ) ^ k) • ω.M =
          (tensorPerturbHerm k J t - ((1 / 2 : ℝ) ^ k) • 1).conj ω.M.sqrt.mat := by
        apply Subtype.ext
        change (z • ω'.M - ((1 / 2 : ℝ) ^ k) • ω.M).mat =
          ω.M.sqrt.mat * (tensorPerturbHerm k J t - ((1 / 2 : ℝ) ^ k) • 1).mat * ω.M.sqrt.matᴴ
        rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_smul,
          HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
          Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, ω.M.sqrt.H.eq, HermitianMat.sqrt_sq ω.nonneg, hconj_k]
        rfl
      rw [heq]
      exact HermitianMat.conj_nonneg _ (sub_nonneg.mpr hT_bd.1)
    · rw [← sub_nonneg]
      have heq : ((3 / 2 : ℝ) ^ k) • ω.M - z • ω'.M =
          (((3 / 2 : ℝ) ^ k) • 1 - tensorPerturbHerm k J t).conj ω.M.sqrt.mat := by
        apply Subtype.ext
        change (((3 / 2 : ℝ) ^ k) • ω.M - z • ω'.M).mat =
          ω.M.sqrt.mat * (((3 / 2 : ℝ) ^ k) • 1 - tensorPerturbHerm k J t).mat * ω.M.sqrt.matᴴ
        rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_smul,
          HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
          Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, ω.M.sqrt.H.eq, HermitianMat.sqrt_sq ω.nonneg, hconj_k]
        rfl
      rw [heq]
      exact HermitianMat.conj_nonneg _ (sub_nonneg.mpr hT_bd.2)
  constructor
  · intro y hqy
    have h1 : ((1 / 2 : ℝ) ^ k) * (Λ.measure ω y : ℝ) ≤ z * (Λ.measure ω' y : ℝ) := by
      have hnn := HermitianMat.inner_ge_zero (sub_nonneg.mpr hdom.1) (Λ.nonneg y)
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left] at hnn
      have hp_eq : (Λ.measure ω y : ℝ) = ⟪ω.M, Λ.mats y⟫_ℝ := real_inner_comm _ _
      have hq_eq : (Λ.measure ω' y : ℝ) = ⟪ω'.M, Λ.mats y⟫_ℝ := real_inner_comm _ _
      rw [hp_eq, hq_eq]; linarith
    rw [hqy, mul_zero] at h1
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    exact le_antisymm (by nlinarith) (prob_nonneg _ y)
  · intro y hpy
    have h2 : z * (Λ.measure ω' y : ℝ) ≤ ((3 / 2 : ℝ) ^ k) * (Λ.measure ω y : ℝ) := by
      have hnn := HermitianMat.inner_ge_zero (sub_nonneg.mpr hdom.2) (Λ.nonneg y)
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left] at hnn
      have hp_eq : (Λ.measure ω y : ℝ) = ⟪ω.M, Λ.mats y⟫_ℝ := real_inner_comm _ _
      have hq_eq : (Λ.measure ω' y : ℝ) = ⟪ω'.M, Λ.mats y⟫_ℝ := real_inner_comm _ _
      rw [hp_eq, hq_eq]; linarith
    rw [hpy, mul_zero] at h2
    exact le_antisymm (by nlinarith) (prob_nonneg _ y)

/-- Single-edge KL bound via `kl_clipped_bound` and `tensorPerturb_jensen_lower`. -/
lemma single_edge_kl_le {d : Type*} [Fintype d] [DecidableEq d]
    (k : ℕ) (ρ ρ' : MState d) (J : HermitianMat d ℂ) {t : ℝ}
    (hJ : ‖J.mat‖ ≤ 2) (ht : |t| ≤ 1 / 4) (hkt : (k : ℝ) * t ^ 2 ≤ 1 / 8)
    (hconj : ρ.M.sqrt.mat * ((1 : Matrix d d ℂ) + (t : ℂ) • J.mat) * ρ.M.sqrt.mat = ρ'.m)
    (hz_lo : 1 / 2 ≤ symPartition k ρ' / symPartition k ρ)
    (hz_hi : symPartition k ρ' / symPartition k ρ ≤ 2)
    {mOut : ℕ} (Λ : POVM (Fin mOut) (Fin k → d)) :
    let ω := symState k ρ
    let p := Λ.measure ω
    let z := symPartition k ρ' / symPartition k ρ
    klDiv p (Λ.measure (symState k ρ')) ≤
      145 * probExpect p (fun y =>
        if hp : 0 < ω.exp_val (Λ.mats y) then
          ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val (tensorLinearOp k J t)) ^ 2
        else 0) +
      144 * probExpect p (fun y =>
        if hp : 0 < ω.exp_val (Λ.mats y) then
          ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val (tensorHigherOp k J t)) ^ 2
        else 0) +
      144 * (z - 1) ^ 2 := by
  intro ω p z
  let q := Λ.measure (symState k ρ')
  have ⟨hac_pq, hac_qp⟩ := symState_perturb_absCont k ρ ρ' J hJ ht hconj Λ
  let r : Fin mOut → ℝ := fun y => (q y : ℝ) / (p y : ℝ)
  have hclip := kl_clipped_bound hac_pq r (fun y _ => ⟨div_nonneg (prob_nonneg q y) (prob_nonneg p y), le_rfl⟩)
  have hEr : probExpect p r = 1 := by
    unfold probExpect
    have hterm : ∀ y : Fin mOut, (p y : ℝ) * r y = (q y : ℝ) := fun y => by
      by_cases hpy : (p y : ℝ) = 0
      · rw [hpy, zero_mul, hac_qp y hpy]
      · exact mul_div_cancel₀ _ hpy
    simp_rw [hterm]
    exact q.normalized
  rw [hEr, sub_self, zero_add] at hclip
  have hp_eq : ∀ y : Fin mOut, (p y : ℝ) = ω.exp_val (Λ.mats y) := fun y => real_inner_comm _ _
  have hq_eq : ∀ y : Fin mOut, (q y : ℝ) = (symState k ρ').exp_val (Λ.mats y) := fun y => real_inner_comm _ _
  have hlog_tail :
      ∑ y : Fin mOut, (if (p y : ℝ) ≠ 0 ∧ r y < 1 / 2 then (p y : ℝ) * Real.log (1 / r y) else 0) ≤
      10 * probExpect p (fun y => (r y - 1) ^ 2) +
      (1 / 2 : ℝ) * probExpect p (fun y =>
        if hp : 0 < ω.exp_val (Λ.mats y) then
          ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val (tensorLinearOp k J t)) ^ 2
        else 0) := by
    rw [← probExpect_smul, ← probExpect_smul, ← probExpect_add]
    unfold probExpect
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hc : (p y : ℝ) ≠ 0 ∧ r y < 1 / 2
    · rw [ite_eq_left hc]
      have hp_pos : 0 < ω.exp_val (Λ.mats y) := by
        rw [← hp_eq y]; exact lt_of_le_of_ne (prob_nonneg p y) (Ne.symm hc.1)
      let A := outcomeState ω (Λ.mats y) (Λ.nonneg y) hp_pos
      have hr_eq : r y = A.exp_val (tensorPerturbHerm k J t) / z := by
        dsimp only [r]; rw [hp_eq y, hq_eq y]
        exact (sym_likelihood_ratio k ρ ρ' J t hconj).2.2 (Λ.mats y) (Λ.nonneg y) hp_pos
      have hj := tensorPerturb_jensen_lower k J hJ ht A
      have hz_pos : 0 < z := by linarith
      have hr_pos : 0 < r y := by
        rw [hr_eq]; exact div_pos (lt_of_lt_of_le (Real.exp_pos _) hj) hz_pos
      have hr_ge : Real.exp (A.exp_val (tensorLinearOp k J t) - 8 * (k : ℝ) * t ^ 2) / z ≤ r y := by
        rw [hr_eq]; exact div_le_div_of_nonneg_right hj hz_pos.le
      have hlog_le : Real.log (1 / r y) ≤ Real.log z + 8 * (k : ℝ) * t ^ 2 - A.exp_val (tensorLinearOp k J t) := by
        have h1 : Real.log (Real.exp (A.exp_val (tensorLinearOp k J t) - 8 * (k : ℝ) * t ^ 2) / z) ≤ Real.log (r y) :=
          Real.log_le_log (div_pos (Real.exp_pos _) hz_pos) hr_ge
        rw [Real.log_div (Real.exp_pos _).ne' hz_pos.ne', Real.log_exp] at h1
        rw [one_div, Real.log_inv]; linarith
      have hlogz : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz_pos
      have hsq_half : 1 ≤ 4 * (r y - 1) ^ 2 := by nlinarith [hc.2]
      have hlin_sq : -A.exp_val (tensorLinearOp k J t) ≤
          1 / 2 + (1 / 2 : ℝ) * (A.exp_val (tensorLinearOp k J t)) ^ 2 := by
        nlinarith [sq_nonneg (A.exp_val (tensorLinearOp k J t) + 1)]
      have hpt : Real.log (1 / r y) ≤
          10 * (r y - 1) ^ 2 + (1 / 2 : ℝ) * (A.exp_val (tensorLinearOp k J t)) ^ 2 := by
        linarith
      dsimp only
      rw [dite_eq_left hp_pos]
      exact mul_le_mul_of_nonneg_left hpt (prob_nonneg p y)
    · rw [ite_eq_right hc]
      refine mul_nonneg (prob_nonneg p y) (add_nonneg (by positivity) ?_)
      split_ifs <;> positivity
  -- Bound `(r y - 1)^2 ≤ 12 * (ℓ^2 + v^2 + (z - 1)^2)` using `1 / z^2 ≤ 4`!
  have hvar_r : probExpect p (fun y => (r y - 1) ^ 2) ≤
      12 * probExpect p (fun y =>
        if hp : 0 < ω.exp_val (Λ.mats y) then
          ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val (tensorLinearOp k J t)) ^ 2
        else 0) +
      12 * probExpect p (fun y =>
        if hp : 0 < ω.exp_val (Λ.mats y) then
          ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val (tensorHigherOp k J t)) ^ 2
        else 0) +
      12 * (z - 1) ^ 2 := by
    have hconst : 12 * (z - 1) ^ 2 = probExpect p (fun _ => 12 * (z - 1) ^ 2) := (probExpect_const p _).symm
    rw [hconst, ← probExpect_smul, ← probExpect_smul, ← probExpect_add, ← probExpect_add]
    unfold probExpect
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hpy : (p y : ℝ) = 0
    · simp [hpy]
    · have hp_pos : 0 < ω.exp_val (Λ.mats y) := by
        rw [← hp_eq y]; exact lt_of_le_of_ne (prob_nonneg p y) (Ne.symm hpy)
      let A := outcomeState ω (Λ.mats y) (Λ.nonneg y) hp_pos
      have hr_eq : r y = (1 + A.exp_val (tensorLinearOp k J t) + A.exp_val (tensorHigherOp k J t)) / z := by
        dsimp only [r]; rw [hp_eq y, hq_eq y]
        rw [(sym_likelihood_ratio k ρ ρ' J t hconj).2.2 (Λ.mats y) (Λ.nonneg y) hp_pos,
          tensorPerturbHerm_split]
        congr 1
        change ⟪A.M, 1 + tensorLinearOp k J t + tensorHigherOp k J t⟫_ℝ = _
        rw [inner_add_right, inner_add_right, HermitianMat.inner_one, A.tr]; rfl
      have hz_pos : 0 < z := by linarith
      have hr_sub : r y - 1 = (A.exp_val (tensorLinearOp k J t) + A.exp_val (tensorHigherOp k J t) + (1 - z)) / z := by
        rw [hr_eq]; field_simp [hz_pos.ne']; ring
      have h3sq : (A.exp_val (tensorLinearOp k J t) + A.exp_val (tensorHigherOp k J t) + (1 - z)) ^ 2 ≤
          3 * ((A.exp_val (tensorLinearOp k J t)) ^ 2 + (A.exp_val (tensorHigherOp k J t)) ^ 2 + (z - 1) ^ 2) := by
        nlinarith [sq_nonneg (A.exp_val (tensorLinearOp k J t) - A.exp_val (tensorHigherOp k J t)),
          sq_nonneg (A.exp_val (tensorLinearOp k J t) - (1 - z)),
          sq_nonneg (A.exp_val (tensorHigherOp k J t) - (1 - z))]
      have hz_sq : (1 / 4 : ℝ) ≤ z ^ 2 := by nlinarith
      have hpt : (r y - 1) ^ 2 ≤
          12 * (A.exp_val (tensorLinearOp k J t)) ^ 2 + 12 * (A.exp_val (tensorHigherOp k J t)) ^ 2 + 12 * (z - 1) ^ 2 := by
        rw [hr_sub, div_pow, div_le_iff₀ (sq_pos_of_pos hz_pos)]
        nlinarith [h3sq, hz_sq, sq_nonneg (A.exp_val (tensorLinearOp k J t)),
          sq_nonneg (A.exp_val (tensorHigherOp k J t)), sq_nonneg (z - 1)]
      dsimp only
      rw [dite_eq_left hp_pos, dite_eq_left hp_pos]
      exact mul_le_mul_of_nonneg_left hpt (prob_nonneg p y)
  have h1 : klDiv p q ≤ 12 * probExpect p (fun y => (r y - 1) ^ 2) +
      (1 / 2 : ℝ) * probExpect p (fun y =>
        if hp : 0 < ω.exp_val (Λ.mats y) then
          ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val (tensorLinearOp k J t)) ^ 2
        else 0) := by
    have h2 : klDiv p q ≤ 2 * probExpect p (fun y => (r y - 1) ^ 2) +
        ∑ y : Fin mOut, if (p y : ℝ) ≠ 0 ∧ r y < 1 / 2 then (p y : ℝ) * Real.log (1 / r y) else 0 := hclip
    linarith
  have hnn_l : 0 ≤ probExpect p (fun y =>
      if hp : 0 < ω.exp_val (Λ.mats y) then
        ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val (tensorLinearOp k J t)) ^ 2
      else 0) := probExpect_nonneg _ fun y => by split_ifs <;> positivity
  linarith

/-- **Edge KL divergence bound (`eq:edge-cost`, `app_pool_lower.tex` L166–183):**
    Averaged over any nonempty eligible set `J_elig : Finset (StarDouble n)` against base
    `R_w = perturbOp n w` (`∑ |w| ≤ 3/8`), for `0 < t ≤ 1/4`, `k ≥ 1`, `k * t^2 ≤ 1/8`,
    and `25 * k^2 / D ≤ 1` (so `Z_k ∈ [1, 2]`):
    `(|J_elig|)⁻¹ ∑_{j ∈ J_elig} D(Λ(ω_k(ρ_w)) ‖ Λ(ω_k(ρ_{w + t e_j})))`
    is `≤ 435 * k^2 * t^2 * n / |J_elig|` for `k = 1`, and
    `≤ 435 * k^2 * t^2 * n / |J_elig| + 144 * ((1/2) e^9 k^2 t^4 + 16 k^4 / D^2)` for `k ≥ 2`! -/
theorem edge_kl_bound {n k mOut : ℕ} (hk : 1 ≤ k) (w : StarDouble n → ℝ)
    (hW : ∑ s : StarDouble n, |w s| ≤ 3 / 8)
    {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 4) (hkt : (k : ℝ) * t ^ 2 ≤ 1 / 8)
    (hkD : 25 * (k : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ≤ 1)
    (J_elig : Finset (StarDouble n)) (hJne : J_elig.Nonempty)
    (Λ : POVM (Fin mOut) (Fin k → HalfFilled n)) :
    let hW_lt : ∑ s : StarDouble n, |w s| < 1 := by linarith
    let ρ := perturbState n w hW_lt (card_halfFilled_pos n)
    let hW'_lt : ∀ j : StarDouble n, ∑ s : StarDouble n, |addWeight w j t s| < 1 := fun j => by
      have htri : ∑ s : StarDouble n, |addWeight w j t s| ≤ (∑ s : StarDouble n, |w s|) + t := by
        calc ∑ s : StarDouble n, |w s + if s = j then t else 0|
            ≤ ∑ s : StarDouble n, (|w s| + |if s = j then t else 0|) :=
              Finset.sum_le_sum fun s _ => abs_add_le _ _
          _ = (∑ s : StarDouble n, |w s|) + ∑ s : StarDouble n, if s = j then |t| else 0 := by
              rw [Finset.sum_add_distrib]; congr 1
              refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
          _ = (∑ s : StarDouble n, |w s|) + t := by
              simp [abs_of_pos ht0]
      linarith
    ((J_elig.card : ℝ)⁻¹) * ∑ j ∈ J_elig,
        klDiv (Λ.measure (symState k ρ))
          (Λ.measure (symState k (perturbState n (addWeight w j t) (hW'_lt j) (card_halfFilled_pos n)))) ≤
      435 * (k : ℝ) ^ 2 * t ^ 2 * (n : ℝ) / (J_elig.card : ℝ) +
      if k = 1 then 0 else
        72 * Real.exp 9 * (k : ℝ) ^ 2 * t ^ 4 +
        2304 * (k : ℝ) ^ 4 / (Fintype.card (HalfFilled n) : ℝ) ^ 2 := by
  intro hW_lt ρ hW'_lt
  set D : ℝ := (Fintype.card (HalfFilled n) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (card_halfFilled_pos n)
  have hR_lo : (1 / 2 : ℝ) • (1 : HermitianMat (HalfFilled n) ℂ) ≤ perturbOp n w := by
    have h1 := (perturbOp_bounds n w).1
    have h2 : (1 / 2 : ℝ) • (1 : HermitianMat (HalfFilled n) ℂ) ≤
        (1 - ∑ s : StarDouble n, |w s|) • 1 := by
      rw [← sub_nonneg, ← sub_smul]
      exact smul_nonneg (by linarith) zero_le_one
    exact h2.trans h1
  have hR_pd : (perturbOp n w).mat.PosDef := perturbOp_posDef n w hW_lt
  have hρR : (perturbOp n w).mat = (D : ℂ) • ρ.m := by
    ext x y
    simp only [ρ, perturbState, MState.m, HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hD_pos.ne', Complex.ofReal_one, one_mul]
  have hρ_norm : ‖ρ.m‖ ≤ 2 / D := by
    have h1 := perturbState_opNorm_le n w hW_lt (card_halfFilled_pos n)
    have h2 : (1 + ∑ s : StarDouble n, |w s|) / D ≤ 2 / D :=
      div_le_div_of_nonneg_right (by linarith) hD_pos.le
    exact h1.trans h2
  have hZρ_le : symPartition k ρ ≤ Real.exp ((k : ℝ) ^ 2 / D) := by
    have h1 := (sym_cycle_count_bound k ρ).2.1.trans (sym_cycle_count_bound k ρ).2.2
    exact h1.trans (Real.exp_le_exp.mpr (by
      have h2 : (k : ℝ) ^ 2 * ‖ρ.m‖ / 2 ≤ (k : ℝ) ^ 2 * (2 / D) / 2 := by
        apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_norm (sq_nonneg _)) (by norm_num)
      linarith [show (k : ℝ) ^ 2 * (2 / D) / 2 = (k : ℝ) ^ 2 / D by ring]))
  have hZρ'_le : ∀ j : StarDouble n,
      symPartition k (perturbState n (addWeight w j t) (hW'_lt j) (card_halfFilled_pos n)) ≤
        Real.exp ((k : ℝ) ^ 2 / D) := by
    intro j
    have hρ'_norm : ‖(perturbState n (addWeight w j t) (hW'_lt j) (card_halfFilled_pos n)).m‖ ≤ 2 / D := by
      have h1 := perturbState_opNorm_le n (addWeight w j t) (hW'_lt j) (card_halfFilled_pos n)
      have h2 : (1 + ∑ s : StarDouble n, |addWeight w j t s|) / D ≤ 2 / D :=
        div_le_div_of_nonneg_right (by linarith [hW'_lt j]) hD_pos.le
      exact h1.trans h2
    have h1 := (sym_cycle_count_bound k (perturbState n (addWeight w j t) (hW'_lt j) (card_halfFilled_pos n))).2.1.trans
      (sym_cycle_count_bound k _).2.2
    exact h1.trans (Real.exp_le_exp.mpr (by
      have h2 : (k : ℝ) ^ 2 * ‖(perturbState n (addWeight w j t) (hW'_lt j) (card_halfFilled_pos n)).m‖ / 2 ≤
          (k : ℝ) ^ 2 * (2 / D) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ'_norm (sq_nonneg _)) (by norm_num)
      linarith [show (k : ℝ) ^ 2 * (2 / D) / 2 = (k : ℝ) ^ 2 / D by ring]))
  have hk2D_le : 25 * ((k : ℝ) ^ 2 / D) ≤ 1 := by rwa [← mul_div_assoc]
  have hexp_le : Real.exp ((k : ℝ) ^ 2 / D) ≤ 1 + 2 * ((k : ℝ) ^ 2 / D) := by
    have hpos : 0 < 1 - (k : ℝ) ^ 2 / D := by linarith
    have hneg : 1 - (k : ℝ) ^ 2 / D ≤ (Real.exp ((k : ℝ) ^ 2 / D))⁻¹ := by
      have h := Real.add_one_le_exp (-((k : ℝ) ^ 2 / D))
      rw [Real.exp_neg] at h
      linarith
    have hinv : Real.exp ((k : ℝ) ^ 2 / D) ≤ (1 - (k : ℝ) ^ 2 / D)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos ((k : ℝ) ^ 2 / D)).le
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
      rw [← one_div, le_div_iff₀ hpos]
      exact hmul
    have halg : (1 - (k : ℝ) ^ 2 / D)⁻¹ ≤ 1 + 2 * ((k : ℝ) ^ 2 / D) := by
      rw [inv_le_iff_one_le_mul₀' hpos]
      nlinarith [sq_nonneg ((k : ℝ) ^ 2 / D), show (0 : ℝ) ≤ (k : ℝ) ^ 2 / D by positivity]
    exact hinv.trans halg
  have hexp_lt2 : Real.exp ((k : ℝ) ^ 2 / D) ≤ 2 := by linarith
  let ω := symState k ρ
  let p := Λ.measure ω
  have hsingle : ∀ j : StarDouble n,
      let ρ' := perturbState n (addWeight w j t) (hW'_lt j) (card_halfFilled_pos n)
      let J := relPerturbOp (perturbOp n w) (starG n j)
      klDiv p (Λ.measure (symState k ρ')) ≤
        145 * probExpect p (fun y =>
          if hp : 0 < ω.exp_val (Λ.mats y) then
            ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val (tensorLinearOp k J t)) ^ 2
          else 0) +
        if k = 1 then 0 else
          72 * Real.exp 9 * (k : ℝ) ^ 2 * t ^ 4 + 2304 * (k : ℝ) ^ 4 / D ^ 2 := by
    intro j ρ' J
    have hJ_norm : ‖J.mat‖ ≤ 2 := by
      have h := relPerturbOp_norm_le (perturbOp n w) (starG n j) (by norm_num : (0 : ℝ) < 1 / 2) hR_lo (starG_norm_le_one j)
      norm_num at h; exact h
    have hJ_tr : ρ.exp_val J = 0 := relPerturbOp_trace_zero hD_pos ρ (perturbOp n w) (starG n j) hρR hR_pd (starG_trace_zero j)
    have hρ'_eq : ρ'.m = ρ.m + ((t / D : ℝ) : ℂ) • (starG n j).mat := by
      ext x y
      simp only [ρ', ρ, perturbState, MState.m, perturbOp, addWeight, HermitianMat.mat_smul,
        HermitianMat.mat_add, HermitianMat.mat_one, HermitianMat.mat_finset_sum, Matrix.add_apply,
        Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, smul_eq_mul, D]
      have hsum : ∑ s : StarDouble n,
            ((w s + if s = j then t else 0 : ℝ) : ℂ) * (starG n s).mat x y =
          (∑ s : StarDouble n, ((w s : ℝ) : ℂ) * (starG n s).mat x y) +
            ((t : ℝ) : ℂ) * (starG n j).mat x y := by
        have hpt : ∀ s : StarDouble n,
            ((w s + if s = j then t else 0 : ℝ) : ℂ) * (starG n s).mat x y =
            ((w s : ℝ) : ℂ) * (starG n s).mat x y +
            if s = j then ((t : ℝ) : ℂ) * (starG n s).mat x y else 0 := fun s => by
          by_cases hs : s = j <;> simp [hs, add_mul]
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      rw [hsum]; push_cast; rw [div_eq_mul_inv]; ring
    have hconj : ρ.M.sqrt.mat * ((1 : Matrix (HalfFilled n) (HalfFilled n) ℂ) + (t : ℂ) • J.mat) * ρ.M.sqrt.mat = ρ'.m :=
      relPerturbOp_conj_eq hD_pos ρ ρ' (perturbOp n w) (starG n j) hρR hR_pd hρ'_eq
    have hZ_ge1 : 1 ≤ symPartition k ρ := (sym_cycle_count_bound k ρ).1
    have hZ'_ge1 : 1 ≤ symPartition k ρ' := (sym_cycle_count_bound k ρ').1
    have hz_lo : 1 / 2 ≤ symPartition k ρ' / symPartition k ρ := by
      rw [le_div_iff₀ (by linarith)]; linarith [hZρ_le, hexp_lt2]
    have hz_hi : symPartition k ρ' / symPartition k ρ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith [hZρ'_le j, hexp_lt2]
    have hkl := single_edge_kl_le k ρ ρ' J hJ_norm (by rw [abs_of_pos ht0]; exact ht) hkt hconj hz_lo hz_hi Λ
    dsimp only at hkl
    by_cases hk1 : k = 1
    · subst hk1
      rw [ite_eq_left rfl, add_zero]
      have hV0 : tensorHigherOp 1 J t = 0 := tensorHigherOp_one_eq_zero J t
      have hz1 : symPartition 1 ρ' / symPartition 1 ρ = 1 := by
        rw [symPartition_one_eq_one, symPartition_one_eq_one, div_one]
      have hEv0 : probExpect p (fun y =>
          if hp : 0 < ω.exp_val (Λ.mats y) then
            ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val (tensorHigherOp 1 J t)) ^ 2
          else 0) = 0 := by
        unfold probExpect
        refine Finset.sum_eq_zero fun y _ => ?_
        dsimp only
        split_ifs <;> simp [hV0, MState.exp_val]
      rw [hEv0, hz1] at hkl
      linarith
    · rw [ite_eq_right hk1]
      have hk2 : 2 ≤ k := by omega
      have hcirc := (circle_avg_higher_order hk2 ρ J (t := t) (by linarith) hJ_tr hJ_norm).2 Λ
      have hexp9 : Real.exp (8 + 25 * (k : ℝ) ^ 2 * ‖ρ.m‖ / 2) ≤ Real.exp 9 := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : 25 * (k : ℝ) ^ 2 * ‖ρ.m‖ / 2 ≤ 25 * (k : ℝ) ^ 2 * (2 / D) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_norm (by positivity)) (by norm_num)
        have h2 : 25 * (k : ℝ) ^ 2 * (2 / D) / 2 = 25 * (k : ℝ) ^ 2 / D := by ring
        linarith
      have hEv_le : probExpect p (fun y =>
          if hp : 0 < ω.exp_val (Λ.mats y) then
            ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val (tensorHigherOp k J t)) ^ 2
          else 0) ≤ (1 / 2 : ℝ) * Real.exp 9 * (k : ℝ) ^ 2 * t ^ 4 := by
        refine hcirc.trans ?_
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (k : ℝ) ^ 2 * t ^ 4 := by positivity
        calc (1 / 2 : ℝ) * (k : ℝ) ^ 2 * t ^ 4 * Real.exp (8 + 25 * (k : ℝ) ^ 2 * ‖ρ.m‖ / 2)
            ≤ (1 / 2 : ℝ) * (k : ℝ) ^ 2 * t ^ 4 * Real.exp 9 := mul_le_mul_of_nonneg_left hexp9 hnn
          _ = (1 / 2 : ℝ) * Real.exp 9 * (k : ℝ) ^ 2 * t ^ 4 := by ring
      -- Bound `(z - 1)^2 ≤ 16 * k^4 / D^2`:
      have hz_diff : (symPartition k ρ' / symPartition k ρ - 1) ^ 2 ≤ 16 * (k : ℝ) ^ 4 / D ^ 2 := by
        have hsub : |symPartition k ρ' / symPartition k ρ - 1| ≤ 4 * ((k : ℝ) ^ 2 / D) := by
          rw [abs_le]
          have hZ_le_bd : symPartition k ρ ≤ 1 + 2 * ((k : ℝ) ^ 2 / D) := hZρ_le.trans hexp_le
          have hZ'_le_bd : symPartition k ρ' ≤ 1 + 2 * ((k : ℝ) ^ 2 / D) := (hZρ'_le j).trans hexp_le
          constructor
          · have h1 : (1 - 4 * ((k : ℝ) ^ 2 / D)) * symPartition k ρ ≤ 1 := by
              have hnn : 0 ≤ (k : ℝ) ^ 2 / D := by positivity
              nlinarith
            have := (le_div_iff₀ (by linarith : 0 < symPartition k ρ)).mpr (h1.trans hZ'_ge1)
            linarith
          · have h1 : symPartition k ρ' ≤ (1 + 4 * ((k : ℝ) ^ 2 / D)) * symPartition k ρ := by
              have hnn : 0 ≤ (k : ℝ) ^ 2 / D := by positivity
              nlinarith
            have := (div_le_iff₀ (by linarith : 0 < symPartition k ρ)).mpr h1
            linarith
        have hsq : (symPartition k ρ' / symPartition k ρ - 1) ^ 2 ≤ (4 * ((k : ℝ) ^ 2 / D)) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
        calc (symPartition k ρ' / symPartition k ρ - 1) ^ 2
            ≤ (4 * ((k : ℝ) ^ 2 / D)) ^ 2 := hsq
          _ = 16 * (k : ℝ) ^ 4 / D ^ 2 := by ring
      linarith [show 144 * ((1 / 2 : ℝ) * Real.exp 9 * (k : ℝ) ^ 2 * t ^ 4) =
          72 * Real.exp 9 * (k : ℝ) ^ 2 * t ^ 4 by ring,
        show 144 * (16 * (k : ℝ) ^ 4 / D ^ 2) = 2304 * (k : ℝ) ^ 4 / D ^ 2 by ring]
  -- Sum `hsingle` over `j ∈ J_elig` and use `linear_sum_sq_le` on each outcome state `A_y`!
  have hsum_lin : ∑ j ∈ J_elig, probExpect p (fun y =>
      if hp : 0 < ω.exp_val (Λ.mats y) then
        ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val
          (tensorLinearOp k (relPerturbOp (perturbOp n w) (starG n j)) t)) ^ 2
      else 0) ≤ 3 * (k : ℝ) ^ 2 * t ^ 2 * (n : ℝ) := by
    simp only [probExpect]
    rw [Finset.sum_comm]
    calc ∑ y : Fin mOut, ∑ j ∈ J_elig, (p y : ℝ) * (if hp : 0 < ω.exp_val (Λ.mats y) then
            ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val
              (tensorLinearOp k (relPerturbOp (perturbOp n w) (starG n j)) t)) ^ 2 else 0)
        = ∑ y : Fin mOut, (p y : ℝ) * ∑ j ∈ J_elig, (if hp : 0 < ω.exp_val (Λ.mats y) then
            ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val
              (tensorLinearOp k (relPerturbOp (perturbOp n w) (starG n j)) t)) ^ 2 else 0) :=
          Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ y : Fin mOut, (p y : ℝ) * (3 * (k : ℝ) ^ 2 * t ^ 2 * (n : ℝ)) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg p y)
          by_cases hp : 0 < ω.exp_val (Λ.mats y)
          · simp_rw [dite_eq_left hp]
            have hle := Finset.sum_le_univ_sum_of_nonneg (s := J_elig) (f := fun j : StarDouble n =>
              ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val
                (tensorLinearOp k (relPerturbOp (perturbOp n w) (starG n j)) t)) ^ 2) (fun _ => sq_nonneg _)
            have hunc := linear_sum_sq_le (perturbOp n w) (by norm_num : (0 : ℝ) < 1 / 2) hR_lo t
              (outcomeState ω (Λ.mats y) (Λ.nonneg y) hp)
            norm_num at hunc
            linarith
          · simp_rw [dite_eq_right hp, Finset.sum_const_zero]; positivity
      _ = 3 * (k : ℝ) ^ 2 * t ^ 2 * (n : ℝ) := by
          rw [← Finset.sum_mul, p.normalized, one_mul]
  have hcard_pos : (0 : ℝ) < J_elig.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hJne)
  calc ((J_elig.card : ℝ)⁻¹) * ∑ j ∈ J_elig,
        klDiv p (Λ.measure (symState k (perturbState n (addWeight w j t) (hW'_lt j) (card_halfFilled_pos n))))
      ≤ ((J_elig.card : ℝ)⁻¹) * ∑ j ∈ J_elig,
          (145 * probExpect p (fun y =>
              if hp : 0 < ω.exp_val (Λ.mats y) then
                ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val
                  (tensorLinearOp k (relPerturbOp (perturbOp n w) (starG n j)) t)) ^ 2
              else 0) +
            if k = 1 then 0 else
              72 * Real.exp 9 * (k : ℝ) ^ 2 * t ^ 4 + 2304 * (k : ℝ) ^ 4 / D ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hsingle j) (inv_nonneg.mpr hcard_pos.le)
    _ = ((J_elig.card : ℝ)⁻¹) * (145 * ∑ j ∈ J_elig, probExpect p (fun y =>
          if hp : 0 < ω.exp_val (Λ.mats y) then
            ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val
              (tensorLinearOp k (relPerturbOp (perturbOp n w) (starG n j)) t)) ^ 2
          else 0)) +
        (if k = 1 then 0 else 72 * Real.exp 9 * (k : ℝ) ^ 2 * t ^ 4 + 2304 * (k : ℝ) ^ 4 / D ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_add]
        congr 1
        rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
    _ ≤ ((J_elig.card : ℝ)⁻¹) * (145 * (3 * (k : ℝ) ^ 2 * t ^ 2 * (n : ℝ))) +
        (if k = 1 then 0 else 72 * Real.exp 9 * (k : ℝ) ^ 2 * t ^ 4 + 2304 * (k : ℝ) ^ 4 / D ^ 2) := by
        have hmul : 145 * ∑ j ∈ J_elig, probExpect p (fun y =>
            if hp : 0 < ω.exp_val (Λ.mats y) then
              ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val
                (tensorLinearOp k (relPerturbOp (perturbOp n w) (starG n j)) t)) ^ 2
            else 0) ≤ 145 * (3 * (k : ℝ) ^ 2 * t ^ 2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_lin (by norm_num)
        have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hcard_pos.le)
        linarith
    _ = 435 * (k : ℝ) ^ 2 * t ^ 2 * (n : ℝ) / (J_elig.card : ℝ) +
        if k = 1 then 0 else
          72 * Real.exp 9 * (k : ℝ) ^ 2 * t ^ 4 + 2304 * (k : ℝ) ^ 4 / D ^ 2 := by
        rw [div_eq_inv_mul]; ring

end EdgeKLBound

/-! ## Section 3.3: Linear-Term Removal & Hellinger Stopping Time (`hellinger_stopping_nonlinear`, `eq:nonlinear`) -/

section HellingerStopping

private lemma uniform_m_eq {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    (MState.uniform (d := d)).m = (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
  ext x y
  simp [MState.m, MState.uniform, MState.ofClassical, HermitianMat.diagonal, Matrix.diagonal,
    Matrix.one_apply, ProbDistribution.uniform_def, one_div]

private lemma singleWeight_abs_sum {n : ℕ} (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) :
    ∑ s : StarDouble n, |singleWeight j u s| = u := by
  rw [Finset.sum_eq_single j]
  · simp [singleWeight, abs_of_pos hu0]
  · intro s _ hs; simp [singleWeight, hs]
  · simp

private lemma relPerturbOp_one {d : Type*} [Fintype d] [DecidableEq d] (G : HermitianMat d ℂ) :
    relPerturbOp (1 : HermitianMat d ℂ) G = G := by
  have hsq1 : (1 : HermitianMat d ℂ)⁻¹.sqrt = 1 :=
    hermitian_sqrt_eq_of_nonneg_of_sq_eq _ 1 zero_le_one (by simp)
  apply Subtype.ext
  change (1 : HermitianMat d ℂ)⁻¹.sqrt.mat * G.mat * (1 : HermitianMat d ℂ)⁻¹.sqrt.matᴴ = G.mat
  rw [hsq1]
  simp

private lemma uniform_single_conj_eq {n : ℕ} (j : StarDouble n) {u : ℝ}
    (hW : ∑ s : StarDouble n, |singleWeight j u s| < 1) :
    letI : Nonempty (HalfFilled n) := Fintype.card_pos_iff.mp (card_halfFilled_pos n)
    (MState.uniform (d := HalfFilled n)).M.sqrt.mat *
      ((1 : Matrix (HalfFilled n) (HalfFilled n) ℂ) + (u : ℂ) • (starG n j).mat) *
      (MState.uniform (d := HalfFilled n)).M.sqrt.mat =
    (perturbState n (singleWeight j u) hW (card_halfFilled_pos n)).m := by
  have : Nonempty (HalfFilled n) := Fintype.card_pos_iff.mp (card_halfFilled_pos n)
  let ρ₀ := MState.uniform (d := HalfFilled n)
  let ρj := perturbState n (singleWeight j u) hW (card_halfFilled_pos n)
  set D : ℝ := (Fintype.card (HalfFilled n) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (card_halfFilled_pos n)
  have hρ₀_mat : ρ₀.m = ((D⁻¹ : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := uniform_m_eq
  have h1_pd : (1 : HermitianMat (HalfFilled n) ℂ).mat.PosDef :=
    hermitian_posDef_of_lower_bound (1 : HermitianMat (HalfFilled n) ℂ) zero_lt_one (by simp)
  have hρj_eq : ρj.m = ρ₀.m + ((u / D : ℝ) : ℂ) • (starG n j).mat := by
    rw [hρ₀_mat]
    ext a b
    simp only [ρj, perturbState, MState.m, perturbOp, singleWeight,
      HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_one,
      HermitianMat.mat_finset_sum, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Complex.real_smul, smul_eq_mul, D]
    have hsum : ∑ s : StarDouble n,
        ((if s = j then u else 0 : ℝ) : ℂ) * (starG n s).mat a b =
        ((u : ℝ) : ℂ) * (starG n j).mat a b := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro s _ hs; simp [hs]
      · simp
    rw [hsum]; push_cast; rw [div_eq_mul_inv]; ring
  have h := relPerturbOp_conj_eq hD_pos ρ₀ ρj 1 (starG n j) (by
    rw [hρ₀_mat, smul_smul]; push_cast
    rw [mul_inv_cancel₀ (by exact_mod_cast hD_pos.ne'), one_smul]) h1_pd hρj_eq
  rwa [relPerturbOp_one] at h

/-- **Uniform-symmetric 1-copy marginal identity:**
    For `ρ₀ = MState.uniform` and any traceless Hermitian `G`,
    `(symState k ρ₀).exp_val (singleSiteHerm k b G) = 0` (`app_pool_lower.tex` L216). -/
lemma symState_uniform_singleSite_exp_val_zero {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (k : ℕ) (b : Fin k) (G : HermitianMat d ℂ) (hG_tr : G.trace = 0) :
    (symState k (MState.uniform (d := d))).exp_val (singleSiteHerm k b G) = 0 := by
  let ρ₀ := MState.uniform (d := d)
  have hρ₀ : ρ₀.m = (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix d d ℂ) := uniform_m_eq
  have hρ₀k : (ρ₀ ⊗ᴹ^ k).m = (((Fintype.card d : ℝ)⁻¹ ^ k : ℝ) : ℂ) • (1 : Matrix (Fin k → d) (Fin k → d) ℂ) := by
    ext x y
    change ∏ i : Fin k, ρ₀.m (x i) (y i) = _
    simp_rw [hρ₀, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte, mul_zero]
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]
  -- Show `Tr(permMat k π * singleSiteHerm k b G) = 0` for EVERY `π : Perm (Fin k)`!
  have hperm_tr : ∀ π : Equiv.Perm (Fin k),
      (permMat (d := d) k π * (singleSiteHerm k b G).mat).trace = 0 := by
    intro π
    -- Graph-theoretic 5-line lemma: if `∀ c ≠ b, x (π c) = x c`, then `x (π b) = x b`!
    have hfix_b : ∀ x : Fin k → d, (∀ c : Fin k, c ≠ b → x (π c) = x c) → x (π b) = x b := by
      intro x hall
      have hsum : ∑ c : Fin k, (if x (π c) = x b then (1 : ℕ) else 0) =
          ∑ c : Fin k, (if x c = x b then (1 : ℕ) else 0) :=
        Equiv.sum_comp π (fun c => if x c = x b then (1 : ℕ) else 0)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at hsum
      have herase : ∑ c ∈ Finset.univ.erase b, (if x (π c) = x b then (1 : ℕ) else 0) =
          ∑ c ∈ Finset.univ.erase b, (if x c = x b then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl fun c hc => by rw [hall c (Finset.mem_erase.mp hc).1]
      rw [herase] at hsum
      simp only [↓reduceIte, Nat.add_right_cancel_iff] at hsum
      by_contra hne
      simp [hne] at hsum
    -- Orbit `orb` of `b` under `π`: intersection of all `π`-invariant subsets containing `b`!
    let orb : Finset (Fin k) :=
      Finset.univ.filter (fun c => ∀ S : Finset (Fin k), b ∈ S → (∀ u ∈ S, π u ∈ S) → c ∈ S)
    have hb_orb : b ∈ orb := by
      simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun _ hS _ => hS
    have horb_closed : ∀ c : Fin k, c ∈ orb ↔ π c ∈ orb := by
      have hfwd : ∀ c : Fin k, c ∈ orb → π c ∈ orb := by
        intro c hc
        simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        intro S hbS hinv; exact hinv c (hc S hbS hinv)
      have himg : orb.image π = orb := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro u hu; rcases Finset.mem_image.mp hu with ⟨c, hc, rfl⟩; exact hfwd c hc
        · rw [Finset.card_image_of_injective _ π.injective]
      intro c
      refine ⟨hfwd c, fun hpc => ?_⟩
      rw [← himg] at hpc
      rcases Finset.mem_image.mp hpc with ⟨c', hc', heq⟩
      exact π.injective heq ▸ hc'
    have hconst_orb : ∀ x : Fin k → d, (∀ c : Fin k, x (π c) = x c) → ∀ c ∈ orb, x c = x b := by
      intro x hx c hc
      have hS : c ∈ Finset.univ.filter (fun u : Fin k => x u = x b) := by
        have hc' := (Finset.mem_filter.mp hc).2
        exact hc' _ (by simp) (fun u hu => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          rw [hx u, hu])
      exact (Finset.mem_filter.mp hS).2
    -- Express the trace as a sum over `x` fixed by `π`, then split `x` into `a = x b` on `orb` and `y` on `orbᶜ`!
    have htr_eq : (permMat (d := d) k π * (singleSiteHerm k b G).mat).trace =
        ∑ x : Fin k → d, if (∀ c : Fin k, x (π c) = x c) then G.mat (x b) (x b) else 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, permMat, singleSiteHerm,
        HermitianMat.mat_mk, Matrix.piProd, Matrix.of_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (x ∘ π)]
      · simp only [↓reduceIte, one_mul]
        by_cases hfix : ∀ c : Fin k, x (π c) = x c
        · rw [ite_eq_left hfix, Finset.prod_eq_single b]
          · simp [hfix b]
          · intro c _ hcb
            simp only [hcb, ↓reduceIte]
            change (1 : Matrix d d ℂ) (x (π c)) (x c) = 1
            rw [hfix c, Matrix.one_apply_eq]
          · simp
        · rw [ite_eq_right hfix]
          have hex : ∃ c : Fin k, c ≠ b ∧ x (π c) ≠ x c := by
            by_contra hall; push Not at hall
            exact hfix (fun c => if hcb : c = b then hcb ▸ hfix_b x hall else hall c hcb)
          rcases hex with ⟨c₀, hc₀_ne, hc₀⟩
          exact Finset.prod_eq_zero (Finset.mem_univ c₀) (by simp [hc₀_ne, hc₀])
      · intro y _ hy; simp [Ne.symm hy]
      · simp
    rw [htr_eq]
    -- Split `x : Fin k → d` into `(x_in : {c // c ∈ orb} → d, x_out : {c // c ∉ orb} → d)`!
    let e_orb : (Fin k → d) ≃ ({c : Fin k // c ∈ orb} → d) × ({c : Fin k // c ∉ orb} → d) :=
      { toFun := fun x => (fun c => x c.1, fun c => x c.1)
        invFun := fun p c => if h : c ∈ orb then p.1 ⟨c, h⟩ else p.2 ⟨c, h⟩
        left_inv := fun x => by funext c; dsimp only; split_ifs <;> rfl
        right_inv := fun ⟨p1, p2⟩ => Prod.ext (funext fun c => by simp [c.2]) (funext fun c => by simp [c.2]) }
    rw [← Equiv.sum_comp e_orb.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun x_out _ => ?_
    -- For fixed `x_out`, `x ∘ π = x` forces `x_in` to be constant `fun _ => a`, summing `G a a = Tr(G) = 0`!
    by_cases hout : ∀ c : {c : Fin k // c ∉ orb},
        x_out ⟨π c.1, fun h => c.2 ((horb_closed c.1).mpr h)⟩ = x_out c
    · have hcond : ∀ x_in : {c : Fin k // c ∈ orb} → d,
          (∀ c : Fin k, e_orb.symm (x_in, x_out) (π c) = e_orb.symm (x_in, x_out) c) ↔
          (∃ a : d, x_in = fun _ => a) := by
        intro x_in; constructor
        · intro hfix
          refine ⟨x_in ⟨b, hb_orb⟩, funext fun ⟨c, hc⟩ => ?_⟩
          have h := hconst_orb (e_orb.symm (x_in, x_out)) hfix c hc
          simpa [e_orb, hc, hb_orb] using h
        · rintro ⟨a, rfl⟩ c
          by_cases hc : c ∈ orb
          · have hpc : π c ∈ orb := (horb_closed c).mp hc
            simp [e_orb, hc, hpc]
          · have hpc : π c ∉ orb := fun h => hc ((horb_closed c).mpr h)
            simp only [e_orb, Equiv.coe_fn_symm_mk, dite_eq_right hc, dite_eq_right hpc]
            exact hout ⟨c, hc⟩
      simp_rw [hcond]
      -- Only constant functions `fun _ => a` contribute `G a a`!
      have hconst_sum : ∑ x_in : {c : Fin k // c ∈ orb} → d,
            (if ∃ a : d, x_in = fun _ => a then G.mat (e_orb.symm (x_in, x_out) b) (e_orb.symm (x_in, x_out) b) else 0) =
          ∑ a : d, G.mat a a := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun x_in _ => x_in ⟨b, hb_orb⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro x₁ hx₁ x₂ hx₂ heq
          rcases (Finset.mem_filter.mp hx₁).2 with ⟨a₁, rfl⟩
          rcases (Finset.mem_filter.mp hx₂).2 with ⟨a₂, rfl⟩
          dsimp at heq; subst heq; rfl
        · intro a _
          exact ⟨fun _ => a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, rfl⟩⟩, rfl⟩
        · intro x_in hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨a, rfl⟩
          simp [e_orb, hb_orb]
      rw [hconst_sum]
      -- Directly: `G` is Hermitian so `G.mat.trace = (G.mat.trace.re : ℂ) = 0`!
      have htr_real : G.mat.trace = ((G.mat.trace.re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum, Complex.ofReal_im]
          refine Finset.sum_eq_zero fun a _ => ?_
          have h := congrFun₂ G.H.eq a a
          simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
          have him := congrArg Complex.im h
          simp only [Complex.conj_im] at him
          linarith
      change G.mat.trace = 0
      rw [htr_real]
      have hre : G.mat.trace.re = 0 := hG_tr
      rw [hre, Complex.ofReal_zero]
    · refine Finset.sum_eq_zero fun x_in _ => ?_
      have hnot : ¬ ∀ c : Fin k, e_orb.symm (x_in, x_out) (π c) = e_orb.symm (x_in, x_out) c := by
        intro hfix; apply hout; intro c
        have h := hfix c.1
        have hpc : π c.1 ∉ orb := fun hm => c.2 ((horb_closed c.1).mpr hm)
        simpa [e_orb, c.2, hpc] using h
      rw [ite_eq_right hnot]
  change ((symState k ρ₀).m * (singleSiteHerm k b G).mat).trace.re = 0
  simp only [symState, MState.m, HermitianMat.mat_smul, symWeight_mat_eq_sum]
  rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  have htr0 : ((∑ π : Equiv.Perm (Fin k), permMat (d := d) k π * (ρ₀ ⊗ᴹ^ k).M.mat) *
      (singleSiteHerm k b G).mat).trace = 0 := by
    have hρ₀k' : (ρ₀ ⊗ᴹ^ k).M.mat =
        (((Fintype.card d : ℝ)⁻¹ ^ k : ℝ) : ℂ) • (1 : Matrix (Fin k → d) (Fin k → d) ℂ) := hρ₀k
    simp_rw [hρ₀k']
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun π _ => ?_
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul, hperm_tr π, smul_zero]
  rw [htr0, Complex.zero_re, mul_zero]

lemma symState_uniform_linear_exp_val_zero {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (k : ℕ) (G : HermitianMat d ℂ) (t : ℝ) (hG_tr : G.trace = 0) :
    (symState k (MState.uniform (d := d))).exp_val (tensorLinearOp k G t) = 0 := by
  change ⟪(symState k (MState.uniform (d := d))).M, t • ∑ b : Fin k, singleSiteHerm k b G⟫_ℝ = 0
  rw [real_inner_smul_right, inner_sum]
  have h0 : ∑ b : Fin k, ⟪(symState k (MState.uniform (d := d))).M, singleSiteHerm k b G⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun b _ => symState_uniform_singleSite_exp_val_zero k b G hG_tr
  rw [h0, mul_zero]

/-- Modified one-step distribution `q_j(y) = p_∅(y) * (1 + v_j(y)) / z_j` removing the linear
    term `ℓ_j` (`app_pool_lower.tex` L213–218). -/
def noLinearStepDist {n k mOut : ℕ} (Λ : POVM (Fin mOut) (Fin k → HalfFilled n))
    (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hku : (k : ℝ) * u ^ 2 ≤ 1 / 32) :
    ProbDistribution (Fin mOut) :=
  letI : Nonempty (HalfFilled n) := Fintype.card_pos_iff.mp (card_halfFilled_pos n)
  let ρ₀ := MState.uniform (d := HalfFilled n)
  let hW : ∑ s : StarDouble n, |singleWeight j u s| < 1 := by
    rw [singleWeight_abs_sum j hu0]; linarith
  let ρj := perturbState n (singleWeight j u) hW (card_halfFilled_pos n)
  let ω := symState k ρ₀
  let z := symPartition k ρj / symPartition k ρ₀
  let V := tensorHigherOp k (starG n j) u
  ProbDistribution.mk'
    (fun y =>
      if hp : 0 < ω.exp_val (Λ.mats y) then
        (Λ.measure ω y : ℝ) * ((1 + (outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val V) / z)
      else 0)
    (fun y => by
      split_ifs with hp
      · have hv := higher_order_lower_bound k (starG n j)
          ((starG_norm_le_one j).trans (by norm_num)) (by rw [abs_of_pos hu0]; linarith)
          (outcomeState ω (Λ.mats y) (Λ.nonneg y) hp)
        have hz_pos : 0 < z := div_pos (by linarith [(sym_cycle_count_bound k ρj).1])
          (by linarith [(sym_cycle_count_bound k ρ₀).1])
        have hnum : 0 ≤ 1 + (outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val V := by linarith
        exact mul_nonneg (prob_nonneg _ y) (div_nonneg hnum hz_pos.le)
      · exact le_rfl)
    (by
      have hz_pos : 0 < z := div_pos (by linarith [(sym_cycle_count_bound k ρj).1])
        (by linarith [(sym_cycle_count_bound k ρ₀).1])
      have hconj : ρ₀.M.sqrt.mat * ((1 : Matrix (HalfFilled n) (HalfFilled n) ℂ) + (u : ℂ) • (starG n j).mat) *
          ρ₀.M.sqrt.mat = ρj.m := uniform_single_conj_eq j hW
      have hT_z : ω.exp_val (tensorPerturbHerm k (starG n j) u) = z :=
        (sym_likelihood_ratio k ρ₀ ρj (starG n j) u hconj).2.1
      have hU_0 : ω.exp_val (tensorLinearOp k (starG n j) u) = 0 :=
        symState_uniform_linear_exp_val_zero k (starG n j) u (starG_trace_zero j)
      have hV_z : 1 + ω.exp_val V = z := by
        have hsp : ω.exp_val (tensorPerturbHerm k (starG n j) u) =
            1 + ω.exp_val (tensorLinearOp k (starG n j) u) + ω.exp_val V := by
          rw [tensorPerturbHerm_split]
          change ⟪ω.M, 1 + tensorLinearOp k (starG n j) u + V⟫_ℝ = _
          rw [inner_add_right, inner_add_right, HermitianMat.inner_one, ω.tr]; rfl
        linarith
      have hsum_avg : ∑ y : Fin mOut,
          (if hp : 0 < ω.exp_val (Λ.mats y) then
            (Λ.measure ω y : ℝ) * (1 + (outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val V)
          else 0) = 1 + ω.exp_val V := by
        have h1 := congrArg (fun M : HermitianMat (Fin k → HalfFilled n) ℂ => ⟪M, 1 + V⟫_ℝ)
          (outcomeState_avg_eq_ref ω Λ)
        rw [sum_inner, inner_add_right, HermitianMat.inner_one, ω.tr] at h1
        change _ = 1 + ⟪ω.M, V⟫_ℝ
        rw [← h1]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs with hp
        · rw [real_inner_smul_left, inner_add_right, HermitianMat.inner_one,
            (outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).tr]; rfl
        · rw [inner_zero_left]
      have hrew : ∑ y : Fin mOut,
          (if hp : 0 < ω.exp_val (Λ.mats y) then
            (Λ.measure ω y : ℝ) * ((1 + (outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val V) / z)
          else 0) =
          (∑ y : Fin mOut,
            if hp : 0 < ω.exp_val (Λ.mats y) then
              (Λ.measure ω y : ℝ) * (1 + (outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val V)
            else 0) / z := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      rw [hrew, hsum_avg, hV_z, div_self hz_pos.ne'])

/-- Full transcript distribution `Q_j` built from the linear-removed step kernel `noLinearStepDist`
    on any `AdaptiveBatchProtocol (HalfFilled n) Out B` (`app_pool_lower.tex` L211–225). -/
def noLinearTranscriptLaw {n B : ℕ} {Out : Type}
    (P : AdaptiveBatchProtocol (HalfFilled n) Out B)
    (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hBu : (B : ℝ) * u ^ 2 ≤ 1 / 32) :
    ProbDistribution (AdaptiveBatchProtocol.Transcript P) :=
  match P with
  | .halt _ => ProbDistribution.constant PUnit.unit
  | .step k hk m hm Λ next =>
      have hku : (k : ℝ) * u ^ 2 ≤ 1 / 32 := by
        have hkR : (k : ℝ) ≤ B := by exact_mod_cast hk
        nlinarith [sq_nonneg u]
      let stepDist : ProbDistribution (Fin m) := noLinearStepDist Λ j hu0 hu hku
      let contDist : (y : Fin m) → ProbDistribution (AdaptiveBatchProtocol.Transcript (next y)) :=
        fun y => noLinearTranscriptLaw (next y) j hu0 hu hBu
      ProbDistribution.mk'
        (fun ⟨y, t⟩ => (stepDist y : ℝ) * (contDist y t : ℝ))
        (fun ⟨y, t⟩ => mul_nonneg (prob_nonneg stepDist y) (prob_nonneg (contDist y) t))
        (by
          rw [AdaptiveBatchProtocol.sum_transcript_step (hm := hm)]
          simp_rw [← Finset.mul_sum, (contDist _).normalized, mul_one]
          exact stepDist.normalized)

private lemma symPartition_zero_eq_one {d : Type*} [Fintype d] [DecidableEq d] (σ : MState d) :
    symPartition 0 σ = 1 := by
  unfold symPartition
  rw [HermitianMat.trace_eq_re_trace, symWeight_mat_eq_sum]
  rw [Fintype.sum_unique, Matrix.trace, Fintype.sum_unique, Matrix.diag_apply,
    Matrix.mul_apply, Fintype.sum_unique]
  have h1 : permMat (d := d) 0 (1 : Equiv.Perm (Fin 0)) default default = 1 := by
    simp [permMat]
  have h2 : (σ ⊗ᴹ^ 0).m default default = 1 := by
    change ∏ i : Fin 0, σ.m ((default : Fin 0 → d) i) ((default : Fin 0 → d) i) = 1
    simp
  rw [show (default : Equiv.Perm (Fin 0)) = 1 from Subsingleton.elim _ _, h1, h2]
  simp

private lemma noLinearStep_second_moment_le {n B k mOut : ℕ} (hk : k ≤ B)
    (Λ : POVM (Fin mOut) (Fin k → HalfFilled n))
    (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hBu : (B : ℝ) * u ^ 2 ≤ 1 / 32)
    (hBD : 25 * (B : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ≤ 1) :
    letI : Nonempty (HalfFilled n) := Fintype.card_pos_iff.mp (card_halfFilled_pos n)
    let p₀ := Λ.measure (symState k (MState.uniform (d := HalfFilled n)))
    let hku : (k : ℝ) * u ^ 2 ≤ 1 / 32 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu
    let qj := noLinearStepDist Λ j hu0 hu hku
    probExpect p₀ (fun y => if (p₀ y : ℝ) = 0 then 0 else ((qj y : ℝ) / (p₀ y : ℝ)) ^ 2) ≤
      Real.exp ((if B ≤ 1 then 0 else
        (4 * Real.exp 9) * (B : ℝ) * u ^ 4 +
        128 * (B : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2) * (k : ℝ)) := by
  have : Nonempty (HalfFilled n) := Fintype.card_pos_iff.mp (card_halfFilled_pos n)
  let ρ₀ := MState.uniform (d := HalfFilled n)
  set D : ℝ := (Fintype.card (HalfFilled n) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (card_halfFilled_pos n)
  set rate : ℝ := if B ≤ 1 then 0 else
    (4 * Real.exp 9) * (B : ℝ) * u ^ 4 + 128 * (B : ℝ) ^ 3 / D ^ 2
  have hrate_nn : 0 ≤ rate := by dsimp only [rate]; split_ifs <;> positivity
  have hku : (k : ℝ) * u ^ 2 ≤ 1 / 32 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu
  let p₀ := Λ.measure (symState k ρ₀)
  let qj := noLinearStepDist Λ j hu0 hu hku
  have hW : ∑ s : StarDouble n, |singleWeight j u s| < 1 := by
    rw [singleWeight_abs_sum j hu0]; linarith
  let ρj := perturbState n (singleWeight j u) hW (card_halfFilled_pos n)
  let ω := symState k ρ₀
  let z := symPartition k ρj / symPartition k ρ₀
  have hz_pos : 0 < z := div_pos (by linarith [(sym_cycle_count_bound k ρj).1])
    (by linarith [(sym_cycle_count_bound k ρ₀).1])
  -- `E[(qj/p₀)^2] = 1 + E[(qj/p₀ - 1)^2]` since `qj ≪ p₀` and `∑ qj = 1`!
  have hvar_id : probExpect p₀ (fun y => if (p₀ y : ℝ) = 0 then 0 else ((qj y : ℝ) / (p₀ y : ℝ)) ^ 2) =
      1 + probExpect p₀ (fun y => if (p₀ y : ℝ) = 0 then 0 else ((qj y : ℝ) / (p₀ y : ℝ) - 1) ^ 2) := by
    have hq_ac : ∀ y : Fin mOut, (p₀ y : ℝ) = 0 → (qj y : ℝ) = 0 := by
      intro y hpy
      have hp_eq : (p₀ y : ℝ) = ω.exp_val (Λ.mats y) := real_inner_comm _ _
      have hnot : ¬ (0 < ω.exp_val (Λ.mats y)) := by linarith
      change (if hp : 0 < ω.exp_val (Λ.mats y) then _ else 0) = 0
      rw [dite_eq_right hnot]
    have hsum_q : ∑ y : Fin mOut, (if (p₀ y : ℝ) = 0 then 0 else (qj y : ℝ)) = 1 := by
      have h1 : ∀ y : Fin mOut, (if (p₀ y : ℝ) = 0 then 0 else (qj y : ℝ)) = (qj y : ℝ) := fun y => by
        by_cases h : (p₀ y : ℝ) = 0
        · rw [ite_eq_left h, hq_ac y h]
        · rw [ite_eq_right h]
      simp_rw [h1]; exact qj.normalized
    have hsum_p : ∑ y : Fin mOut, (if (p₀ y : ℝ) = 0 then 0 else (p₀ y : ℝ)) = 1 := by
      have h1 : ∀ y : Fin mOut, (if (p₀ y : ℝ) = 0 then 0 else (p₀ y : ℝ)) = (p₀ y : ℝ) := fun y => by
        by_cases h : (p₀ y : ℝ) = 0 <;> simp [h]
      simp_rw [h1]; exact p₀.normalized
    unfold probExpect
    have hexp : ∑ y : Fin mOut, (p₀ y : ℝ) * (if (p₀ y : ℝ) = 0 then 0 else ((qj y : ℝ) / (p₀ y : ℝ) - 1) ^ 2) =
        (∑ y : Fin mOut, (p₀ y : ℝ) * (if (p₀ y : ℝ) = 0 then 0 else ((qj y : ℝ) / (p₀ y : ℝ)) ^ 2)) -
        2 * (∑ y : Fin mOut, if (p₀ y : ℝ) = 0 then 0 else (qj y : ℝ)) +
        (∑ y : Fin mOut, if (p₀ y : ℝ) = 0 then 0 else (p₀ y : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : (p₀ y : ℝ) = 0
      · simp [h]
      · simp only [h, ↓reduceIte]
        field_simp [h]; ring
    rw [hexp, hsum_q, hsum_p]; ring
  change probExpect p₀ (fun y => if (p₀ y : ℝ) = 0 then 0 else ((qj y : ℝ) / (p₀ y : ℝ)) ^ 2) ≤
    Real.exp (rate * (k : ℝ))
  rw [hvar_id]
  have h1e : 1 + probExpect p₀ (fun y => if (p₀ y : ℝ) = 0 then 0 else ((qj y : ℝ) / (p₀ y : ℝ) - 1) ^ 2) ≤
      Real.exp (probExpect p₀ (fun y => if (p₀ y : ℝ) = 0 then 0 else ((qj y : ℝ) / (p₀ y : ℝ) - 1) ^ 2)) := by
    linarith [Real.add_one_le_exp (probExpect p₀ (fun y =>
      if (p₀ y : ℝ) = 0 then 0 else ((qj y : ℝ) / (p₀ y : ℝ) - 1) ^ 2))]
  refine h1e.trans (Real.exp_le_exp.mpr ?_)
  by_cases hk2 : k < 2
  · have h0 : probExpect p₀ (fun y => if (p₀ y : ℝ) = 0 then 0 else ((qj y : ℝ) / (p₀ y : ℝ) - 1) ^ 2) = 0 := by
      have hV0 : tensorHigherOp k (starG n j) u = 0 := by
        unfold tensorHigherOp
        have hf : (Finset.univ : Finset (Fin (k + 1))).filter (fun a => 2 ≤ a.val) = ∅ := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          have := a.isLt; omega
        rw [hf, Finset.sum_empty]
      have hz1 : z = 1 := by
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · dsimp only [z]; rw [symPartition_zero_eq_one, symPartition_zero_eq_one, div_one]
        · dsimp only [z]; rw [symPartition_one_eq_one, symPartition_one_eq_one, div_one]
      unfold probExpect
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hpy : (p₀ y : ℝ) = 0
      · simp [hpy]
      · have hp_pos : 0 < ω.exp_val (Λ.mats y) := by
          have heq : (p₀ y : ℝ) = ω.exp_val (Λ.mats y) := real_inner_comm _ _
          rw [← heq]; exact lt_of_le_of_ne (prob_nonneg p₀ y) (Ne.symm hpy)
        have hqy : (qj y : ℝ) = (p₀ y : ℝ) := by
          change (if hp : 0 < ω.exp_val (Λ.mats y) then
            (p₀ y : ℝ) * ((1 + (outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val (tensorHigherOp k (starG n j) u)) / z)
          else 0) = (p₀ y : ℝ)
          rw [dite_eq_left hp_pos, hV0, hz1]
          simp [MState.exp_val]
        dsimp only
        rw [ite_eq_right hpy, hqy, div_self hpy, sub_self, zero_pow two_ne_zero, mul_zero]
    rw [h0]; exact mul_nonneg hrate_nn (Nat.cast_nonneg k)
  · push Not at hk2
    have hB2 : ¬ (B ≤ 1) := by omega
    have hrate_eq : rate = (4 * Real.exp 9) * (B : ℝ) * u ^ 4 + 128 * (B : ℝ) ^ 3 / D ^ 2 := by
      simp [rate, hB2]
    have hρ₀_norm : ‖ρ₀.m‖ ≤ 2 / D := by
      have h1 : ρ₀.m = ((D⁻¹ : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := uniform_m_eq
      rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD_pos)]
      calc D⁻¹ * ‖(1 : Matrix (HalfFilled n) (HalfFilled n) ℂ)‖
          ≤ D⁻¹ * 1 := mul_le_mul_of_nonneg_left matrix_one_l2_opNorm_le_one (inv_nonneg.mpr hD_pos.le)
        _ = 1 / D := by rw [mul_one, one_div]
        _ ≤ 2 / D := div_le_div_of_nonneg_right (by norm_num) hD_pos.le
    have hρj_norm : ‖ρj.m‖ ≤ 2 / D := by
      have h1 := perturbState_opNorm_le n (singleWeight j u) hW (card_halfFilled_pos n)
      exact h1.trans (div_le_div_of_nonneg_right (by linarith) hD_pos.le)
    have hkD : 25 * (k : ℝ) ^ 2 / D ≤ 1 := by
      have hkB : (k : ℝ) ≤ B := by exact_mod_cast hk
      have : (k : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 := by nlinarith
      calc 25 * (k : ℝ) ^ 2 / D ≤ 25 * (B : ℝ) ^ 2 / D :=
            div_le_div_of_nonneg_right (by linarith) hD_pos.le
        _ ≤ 1 := hBD
    have hk2D : 25 * ((k : ℝ) ^ 2 / D) ≤ 1 := by rwa [← mul_div_assoc]
    have hexp_le : Real.exp ((k : ℝ) ^ 2 / D) ≤ 1 + 2 * ((k : ℝ) ^ 2 / D) := by
      have hpos : 0 < 1 - (k : ℝ) ^ 2 / D := by linarith
      have hneg : 1 - (k : ℝ) ^ 2 / D ≤ (Real.exp ((k : ℝ) ^ 2 / D))⁻¹ := by
        have h := Real.add_one_le_exp (-((k : ℝ) ^ 2 / D))
        rw [Real.exp_neg] at h
        linarith
      have hinv : Real.exp ((k : ℝ) ^ 2 / D) ≤ (1 - (k : ℝ) ^ 2 / D)⁻¹ := by
        have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos ((k : ℝ) ^ 2 / D)).le
        rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
        rw [← one_div, le_div_iff₀ hpos]
        exact hmul
      have halg : (1 - (k : ℝ) ^ 2 / D)⁻¹ ≤ 1 + 2 * ((k : ℝ) ^ 2 / D) := by
        rw [inv_le_iff_one_le_mul₀' hpos]
        nlinarith only [hk2D, sq_nonneg ((k : ℝ) ^ 2 / D), show (0 : ℝ) ≤ (k : ℝ) ^ 2 / D by positivity]
      exact hinv.trans halg
    have hZ0_le : symPartition k ρ₀ ≤ 1 + 2 * ((k : ℝ) ^ 2 / D) := by
      have h1 := (sym_cycle_count_bound k ρ₀).2.1.trans (sym_cycle_count_bound k ρ₀).2.2
      refine (h1.trans (Real.exp_le_exp.mpr ?_)).trans hexp_le
      have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ₀_norm (sq_nonneg (k : ℝ))) (by norm_num : (0 : ℝ) ≤ 2)
      linarith [show (k : ℝ) ^ 2 * (2 / D) / 2 = (k : ℝ) ^ 2 / D by ring]
    have hZj_le : symPartition k ρj ≤ 1 + 2 * ((k : ℝ) ^ 2 / D) := by
      have h1 := (sym_cycle_count_bound k ρj).2.1.trans (sym_cycle_count_bound k ρj).2.2
      refine (h1.trans (Real.exp_le_exp.mpr ?_)).trans hexp_le
      have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρj_norm (sq_nonneg (k : ℝ))) (by norm_num : (0 : ℝ) ≤ 2)
      linarith [show (k : ℝ) ^ 2 * (2 / D) / 2 = (k : ℝ) ^ 2 / D by ring]
    have hZ0_ge1 : 1 ≤ symPartition k ρ₀ := (sym_cycle_count_bound k ρ₀).1
    have hZj_ge1 : 1 ≤ symPartition k ρj := (sym_cycle_count_bound k ρj).1
    have hz_lo : 1 / 2 ≤ z := by
      dsimp only [z]; rw [le_div_iff₀ (by linarith)]; linarith
    have hz_diff : (z - 1) ^ 2 ≤ 16 * (k : ℝ) ^ 4 / D ^ 2 := by
      have hsub : |z - 1| ≤ 4 * ((k : ℝ) ^ 2 / D) := by
        rw [abs_le]; dsimp only [z]
        constructor
        · have h1 : (1 - 4 * ((k : ℝ) ^ 2 / D)) * symPartition k ρ₀ ≤ 1 := by
            have hnn : 0 ≤ (k : ℝ) ^ 2 / D := by positivity
            nlinarith only [hZ0_le, hk2D, hnn]
          have := (le_div_iff₀ (by linarith : 0 < symPartition k ρ₀)).mpr (h1.trans hZj_ge1)
          linarith
        · have h1 : symPartition k ρj ≤ (1 + 4 * ((k : ℝ) ^ 2 / D)) * symPartition k ρ₀ := by
            have hnn : 0 ≤ (k : ℝ) ^ 2 / D := by positivity
            nlinarith only [hZj_le, hZ0_ge1, hnn]
          have := (div_le_iff₀ (by linarith : 0 < symPartition k ρ₀)).mpr h1
          linarith
      have hsq : (z - 1) ^ 2 ≤ (4 * ((k : ℝ) ^ 2 / D)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
      calc (z - 1) ^ 2 ≤ (4 * ((k : ℝ) ^ 2 / D)) ^ 2 := hsq
        _ = 16 * (k : ℝ) ^ 4 / D ^ 2 := by ring
    have hq_var : probExpect p₀ (fun y => if (p₀ y : ℝ) = 0 then 0 else ((qj y : ℝ) / (p₀ y : ℝ) - 1) ^ 2) ≤
        8 * probExpect p₀ (fun y =>
          if hp : 0 < ω.exp_val (Λ.mats y) then
            ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val (tensorHigherOp k (starG n j) u)) ^ 2
          else 0) + 8 * (z - 1) ^ 2 := by
      have hc : 8 * (z - 1) ^ 2 = probExpect p₀ (fun _ => 8 * (z - 1) ^ 2) := (probExpect_const p₀ _).symm
      rw [hc, ← probExpect_smul, ← probExpect_add]
      unfold probExpect
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hpy : (p₀ y : ℝ) = 0
      · simp [hpy]
      · have hp_pos : 0 < ω.exp_val (Λ.mats y) := by
          have heq : (p₀ y : ℝ) = ω.exp_val (Λ.mats y) := real_inner_comm _ _
          rw [← heq]; exact lt_of_le_of_ne (prob_nonneg p₀ y) (Ne.symm hpy)
        set v : ℝ := (outcomeState ω (Λ.mats y) (Λ.nonneg y) hp_pos).exp_val (tensorHigherOp k (starG n j) u)
        have hratio : (qj y : ℝ) / (p₀ y : ℝ) - 1 = (v + (1 - z)) / z := by
          have hqy : (qj y : ℝ) = (p₀ y : ℝ) * ((1 + v) / z) := by
            change (if hp : 0 < ω.exp_val (Λ.mats y) then _ else 0) = _
            rw [dite_eq_left hp_pos]
          rw [hqy, mul_div_cancel_left₀ _ hpy]; field_simp [hz_pos.ne']; ring
        dsimp only
        rw [ite_eq_right hpy, dite_eq_left hp_pos]
        refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg p₀ y)
        rw [hratio, div_pow, div_le_iff₀ (sq_pos_of_pos hz_pos)]
        have hz_sq : (1 / 4 : ℝ) ≤ z ^ 2 := by nlinarith only [hz_lo]
        have h2sq : (v + (1 - z)) ^ 2 ≤ 2 * (v ^ 2 + (z - 1) ^ 2) := by
          nlinarith only [sq_nonneg (v - (1 - z))]
        nlinarith only [h2sq, hz_sq, sq_nonneg v, sq_nonneg (z - 1)]
    have hG_tr : ρ₀.exp_val (starG n j) = 0 := by
      have h1 : ρ₀.m = ((D⁻¹ : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := uniform_m_eq
      change (ρ₀.m * (starG n j).mat).trace.re = 0
      rw [h1, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      have htr : (starG n j).mat.trace.re = 0 := starG_trace_zero j
      rw [htr, mul_zero]
    have hcirc := (circle_avg_higher_order hk2 ρ₀ (starG n j) (t := u) (by linarith) hG_tr
      ((starG_norm_le_one j).trans (by norm_num))).2 Λ
    have hexp9 : Real.exp (8 + 25 * (k : ℝ) ^ 2 * ‖ρ₀.m‖ / 2) ≤ Real.exp 9 := by
      refine Real.exp_le_exp.mpr ?_
      have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ₀_norm (by positivity : (0 : ℝ) ≤ 25 * (k : ℝ) ^ 2)) (by norm_num : (0 : ℝ) ≤ 2)
      linarith [show 25 * (k : ℝ) ^ 2 * (2 / D) / 2 = 25 * (k : ℝ) ^ 2 / D by ring]
    have hEv_le : probExpect p₀ (fun y =>
        if hp : 0 < ω.exp_val (Λ.mats y) then
          ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val (tensorHigherOp k (starG n j) u)) ^ 2
        else 0) ≤ (1 / 2 : ℝ) * Real.exp 9 * (k : ℝ) ^ 2 * u ^ 4 := by
      refine hcirc.trans ?_
      calc (1 / 2 : ℝ) * (k : ℝ) ^ 2 * u ^ 4 * Real.exp (8 + 25 * (k : ℝ) ^ 2 * ‖ρ₀.m‖ / 2)
          ≤ (1 / 2 : ℝ) * (k : ℝ) ^ 2 * u ^ 4 * Real.exp 9 :=
            mul_le_mul_of_nonneg_left hexp9 (by positivity)
        _ = (1 / 2 : ℝ) * Real.exp 9 * (k : ℝ) ^ 2 * u ^ 4 := by ring
    have hkB : (k : ℝ) ≤ B := by exact_mod_cast hk
    have hk2_le : (k : ℝ) ^ 2 ≤ (B : ℝ) * (k : ℝ) := by nlinarith only [hkB, Nat.cast_nonneg (α := ℝ) k]
    have hk4_le : (k : ℝ) ^ 4 ≤ (B : ℝ) ^ 3 * (k : ℝ) := by
      have h3 : (k : ℝ) ^ 3 ≤ (B : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hkB 3
      nlinarith only [h3, Nat.cast_nonneg (α := ℝ) k]
    rw [hrate_eq]
    have h1 : 8 * ((1 / 2 : ℝ) * Real.exp 9 * (k : ℝ) ^ 2 * u ^ 4) ≤ (4 * Real.exp 9) * (B : ℝ) * u ^ 4 * (k : ℝ) := by
      have hnn : 0 ≤ 4 * Real.exp 9 * u ^ 4 := by positivity
      nlinarith only [hk2_le, hnn]
    have h2 : 8 * (16 * (k : ℝ) ^ 4 / D ^ 2) ≤ (128 * (B : ℝ) ^ 3 / D ^ 2) * (k : ℝ) := by
      rw [show 8 * (16 * (k : ℝ) ^ 4 / D ^ 2) = (128 * (k : ℝ) ^ 4) / D ^ 2 by ring,
        show (128 * (B : ℝ) ^ 3 / D ^ 2) * (k : ℝ) = (128 * ((B : ℝ) ^ 3 * (k : ℝ))) / D ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by nlinarith only [hk4_le]) (sq_nonneg D)
    linarith

/-- **Second-moment bound on `dQ_j / dP_∅` (`eq:nonlinear`, `app_pool_lower.tex` L218–224):**
    For any protocol `P` with batch size `≤ B` and total copies `≤ m` on every transcript,
    `E_∅[(dQ_j / dP_∅)^2] ≤ exp(if B ≤ 1 then 0 else C_q * (m * B * u^4 + m * B^3 / D^2))`. -/
theorem noLinear_second_moment_le {n B m : ℕ} {Out : Type}
    (P : AdaptiveBatchProtocol (HalfFilled n) Out B)
    (hle : ∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ m)
    (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hBu : (B : ℝ) * u ^ 2 ≤ 1 / 32)
    (hBD : 25 * (B : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ≤ 1) :
    letI : Nonempty (HalfFilled n) := Fintype.card_pos_iff.mp (card_halfFilled_pos n)
    let P0 := AdaptiveBatchProtocol.transcriptLaw P (symSupply (MState.uniform (d := HalfFilled n)))
    let Qj := noLinearTranscriptLaw P j hu0 hu hBu
    probExpect P0 (fun τ => if (P0 τ : ℝ) = 0 then 0 else ((Qj τ : ℝ) / (P0 τ : ℝ)) ^ 2) ≤
      Real.exp (if B ≤ 1 then 0 else
        (4 * Real.exp 9) * (m : ℝ) * (B : ℝ) * u ^ 4 +
        128 * (m : ℝ) * (B : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2) := by
  have : Nonempty (HalfFilled n) := Fintype.card_pos_iff.mp (card_halfFilled_pos n)
  let ρ₀ := MState.uniform (d := HalfFilled n)
  set D : ℝ := (Fintype.card (HalfFilled n) : ℝ)
  set rate : ℝ := if B ≤ 1 then 0 else
    (4 * Real.exp 9) * (B : ℝ) * u ^ 4 + 128 * (B : ℝ) ^ 3 / D ^ 2
  have hrate_nn : 0 ≤ rate := by dsimp only [rate]; split_ifs <;> positivity
  suffices hgen : ∀ {m' : ℕ} (Q : AdaptiveBatchProtocol (HalfFilled n) Out B),
      (∀ τ : AdaptiveBatchProtocol.Transcript Q, AdaptiveBatchProtocol.transcriptCopies τ ≤ m') →
      let P0 := AdaptiveBatchProtocol.transcriptLaw Q (symSupply ρ₀)
      let Qj := noLinearTranscriptLaw Q j hu0 hu hBu
      probExpect P0 (fun τ => if (P0 τ : ℝ) = 0 then 0 else ((Qj τ : ℝ) / (P0 τ : ℝ)) ^ 2) ≤
        Real.exp (rate * (m' : ℝ)) by
    have h := hgen P hle
    refine h.trans (Real.exp_le_exp.mpr ?_)
    dsimp only [rate]
    split_ifs
    · simp
    · exact le_of_eq (by ring)
  intro m' Q
  induction Q generalizing m' with
  | halt out =>
      intro _
      simp only [AdaptiveBatchProtocol.transcriptLaw, noLinearTranscriptLaw, probExpect,
        ProbDistribution.constant]
      have h1 : (∑ x : PUnit, (ProbDistribution.constant (PUnit.unit : PUnit) x : ℝ) *
          if (ProbDistribution.constant (PUnit.unit : PUnit) x : ℝ) = 0 then (0 : ℝ) else
            ((ProbDistribution.constant (PUnit.unit : PUnit) x : ℝ) /
              (ProbDistribution.constant (PUnit.unit : PUnit) x : ℝ)) ^ 2) = 1 := by
        rw [Fintype.sum_unique]; simp [ProbDistribution.constant]
      change (∑ x : PUnit, (ProbDistribution.constant (PUnit.unit : PUnit) x : ℝ) *
          if (ProbDistribution.constant (PUnit.unit : PUnit) x : ℝ) = 0 then (0 : ℝ) else
            ((ProbDistribution.constant (PUnit.unit : PUnit) x : ℝ) /
              (ProbDistribution.constant (PUnit.unit : PUnit) x : ℝ)) ^ 2) ≤ _
      rw [h1]
      exact Real.one_le_exp (mul_nonneg hrate_nn (Nat.cast_nonneg m'))
  | step k hk mOut hm Λ next ih =>
      intro hle'
      have hk_le_m : k ≤ m' := by
        let y₀ : Fin mOut := ⟨0, hm⟩
        obtain ⟨τ₀⟩ := transcript_nonempty (next y₀)
        have := hle' ⟨y₀, τ₀⟩
        simp only [AdaptiveBatchProtocol.transcriptCopies] at this; omega
      have hku : (k : ℝ) * u ^ 2 ≤ 1 / 32 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu
      let p₀ := Λ.measure (symState k ρ₀)
      let qj := noLinearStepDist Λ j hu0 hu hku
      have hstep_mom : probExpect p₀ (fun y => if (p₀ y : ℝ) = 0 then 0 else ((qj y : ℝ) / (p₀ y : ℝ)) ^ 2) ≤
          Real.exp (rate * (k : ℝ)) :=
        noLinearStep_second_moment_le hk Λ j hu0 hu hBu hBD
      -- Inductive combination across the `step` node!
      dsimp only
      unfold probExpect
      rw [AdaptiveBatchProtocol.sum_transcript_step]
      have hfactor : ∀ y : Fin mOut,
          ∑ t : AdaptiveBatchProtocol.Transcript (next y),
            (AdaptiveBatchProtocol.transcriptLaw (.step k hk mOut hm Λ next) (symSupply ρ₀) ⟨y, t⟩ : ℝ) *
              (if (AdaptiveBatchProtocol.transcriptLaw (.step k hk mOut hm Λ next) (symSupply ρ₀) ⟨y, t⟩ : ℝ) = 0
                then 0 else
                ((noLinearTranscriptLaw (.step k hk mOut hm Λ next) j hu0 hu hBu ⟨y, t⟩ : ℝ) /
                  (AdaptiveBatchProtocol.transcriptLaw (.step k hk mOut hm Λ next) (symSupply ρ₀) ⟨y, t⟩ : ℝ)) ^ 2) =
          ((p₀ y : ℝ) * (if (p₀ y : ℝ) = 0 then 0 else ((qj y : ℝ) / (p₀ y : ℝ)) ^ 2)) *
            probExpect (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀))
              (fun t => if (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀) t : ℝ) = 0 then 0 else
                ((noLinearTranscriptLaw (next y) j hu0 hu hBu t : ℝ) /
                  (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀) t : ℝ)) ^ 2) := by
        intro y
        unfold probExpect
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        change ((p₀ y : ℝ) * (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀) t : ℝ)) *
          (if (p₀ y : ℝ) * (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀) t : ℝ) = 0 then 0 else
            (((qj y : ℝ) * (noLinearTranscriptLaw (next y) j hu0 hu hBu t : ℝ)) /
              ((p₀ y : ℝ) * (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀) t : ℝ))) ^ 2) = _
        by_cases hpy : (p₀ y : ℝ) = 0
        · simp [hpy]
        · by_cases hpt : (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀) t : ℝ) = 0
          · simp [hpt]
          · have hmul_ne : (p₀ y : ℝ) * (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀) t : ℝ) ≠ 0 :=
              mul_ne_zero hpy hpt
            simp only [hmul_ne, hpy, hpt, ↓reduceIte]
            field_simp [hpy, hpt]
      simp_rw [hfactor]
      have hih_y : ∀ y : Fin mOut,
          probExpect (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀))
            (fun t => if (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀) t : ℝ) = 0 then 0 else
              ((noLinearTranscriptLaw (next y) j hu0 hu hBu t : ℝ) /
                (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀) t : ℝ)) ^ 2) ≤
          Real.exp (rate * ((m' - k : ℕ) : ℝ)) := fun y =>
        ih y (fun t => by have := hle' ⟨y, t⟩; simp only [AdaptiveBatchProtocol.transcriptCopies] at this; omega)
      calc ∑ y : Fin mOut,
            ((p₀ y : ℝ) * (if (p₀ y : ℝ) = 0 then 0 else ((qj y : ℝ) / (p₀ y : ℝ)) ^ 2)) *
              probExpect (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀))
                (fun t => if (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀) t : ℝ) = 0 then 0 else
                  ((noLinearTranscriptLaw (next y) j hu0 hu hBu t : ℝ) /
                    (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀) t : ℝ)) ^ 2)
          ≤ ∑ y : Fin mOut,
              ((p₀ y : ℝ) * (if (p₀ y : ℝ) = 0 then 0 else ((qj y : ℝ) / (p₀ y : ℝ)) ^ 2)) *
                Real.exp (rate * ((m' - k : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hih_y y) ?_
            exact mul_nonneg (prob_nonneg p₀ y) (by split_ifs <;> positivity)
        _ = probExpect p₀ (fun y => if (p₀ y : ℝ) = 0 then 0 else ((qj y : ℝ) / (p₀ y : ℝ)) ^ 2) *
              Real.exp (rate * ((m' - k : ℕ) : ℝ)) := by rw [← Finset.sum_mul]; rfl
        _ ≤ Real.exp (rate * (k : ℝ)) * Real.exp (rate * ((m' - k : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hstep_mom (Real.exp_pos _).le
        _ = Real.exp (rate * (m' : ℝ)) := by
            rw [← Real.exp_add, ← mul_add, ← Nat.cast_add, Nat.add_sub_of_le hk_le_m]

/-- Per-step squared Hellinger cost `h_j = hellingerSq (Λ(ω_k(ρ_j))) q_j` (`app_pool_lower.tex` L230). -/
def stepHellingerCost {n k mOut : ℕ} (Λ : POVM (Fin mOut) (Fin k → HalfFilled n))
    (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hku : (k : ℝ) * u ^ 2 ≤ 1 / 32) : ℝ :=
  have hW : ∑ s : StarDouble n, |singleWeight j u s| < 1 := by
    rw [singleWeight_abs_sum j hu0]; linarith
  hellingerSq
    (Λ.measure (symState k (perturbState n (singleWeight j u) hW (card_halfFilled_pos n))))
    (noLinearStepDist Λ j hu0 hu hku)

private lemma stepHellingerCost_nonneg {n k mOut : ℕ} (Λ : POVM (Fin mOut) (Fin k → HalfFilled n))
    (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hku : (k : ℝ) * u ^ 2 ≤ 1 / 32) :
    0 ≤ stepHellingerCost Λ j hu0 hu hku := by
  unfold stepHellingerCost hellingerSq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Stopped protocol for fixed `j`: halts with `none` just before the cumulative conditional
    squared Hellinger cost `∑ h_j` would exceed `budget` (`app_pool_lower.tex` L233–234). -/
def stopProtocolAtHellinger {n B : ℕ} {Out : Type}
    (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hBu : (B : ℝ) * u ^ 2 ≤ 1 / 32)
    (budget : ℝ) :
    AdaptiveBatchProtocol (HalfFilled n) Out B →
    AdaptiveBatchProtocol (HalfFilled n) (Option Out) B
  | .halt out => .halt (some out)
  | .step k hk m hm Λ next =>
      have hku : (k : ℝ) * u ^ 2 ≤ 1 / 32 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu
      let h_step := stepHellingerCost Λ j hu0 hu hku
      if budget < h_step then .halt none
      else .step k hk m hm Λ (fun y =>
        stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y))

/-- Cumulative conditional Hellinger cost `∑_t h_{j, t}` along a full transcript of `P`. -/
def cumHellingerCost {n B : ℕ} {Out : Type}
    (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hBu : (B : ℝ) * u ^ 2 ≤ 1 / 32) :
    {P : AdaptiveBatchProtocol (HalfFilled n) Out B} →
    AdaptiveBatchProtocol.Transcript P → ℝ
  | .halt _, _ => 0
  | .step k hk _ _ Λ _, ⟨_, t⟩ =>
      have hku : (k : ℝ) * u ^ 2 ≤ 1 / 32 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu
      stepHellingerCost Λ j hu0 hu hku + cumHellingerCost j hu0 hu hBu t

private lemma cumHellingerCost_nonneg {n B : ℕ} {Out : Type}
    (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hBu : (B : ℝ) * u ^ 2 ≤ 1 / 32) :
    ∀ {P : AdaptiveBatchProtocol (HalfFilled n) Out B} (τ : AdaptiveBatchProtocol.Transcript P),
      0 ≤ cumHellingerCost j hu0 hu hBu τ
  | .halt _, _ => le_rfl
  | .step _ hk _ _ Λ _, ⟨_, t⟩ =>
      add_nonneg
        (stepHellingerCost_nonneg Λ j hu0 hu
          ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu))
        (cumHellingerCost_nonneg j hu0 hu hBu t)

private lemma stopProtocolAtHellinger_step_pos {n B : ℕ} {Out : Type}
    (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hBu : (B : ℝ) * u ^ 2 ≤ 1 / 32)
    (budget : ℝ) {k : ℕ} (hk : k ≤ B) {m : ℕ} (hm : 0 < m)
    (Λ : POVM (Fin m) (Fin k → HalfFilled n))
    (next : Fin m → AdaptiveBatchProtocol (HalfFilled n) Out B)
    (hlt : budget < stepHellingerCost Λ j hu0 hu
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu)) :
    stopProtocolAtHellinger j hu0 hu hBu budget (.step k hk m hm Λ next) = .halt none := by
  simp [stopProtocolAtHellinger, hlt]

private lemma stopProtocolAtHellinger_step_neg {n B : ℕ} {Out : Type}
    (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hBu : (B : ℝ) * u ^ 2 ≤ 1 / 32)
    (budget : ℝ) {k : ℕ} (hk : k ≤ B) {m : ℕ} (hm : 0 < m)
    (Λ : POVM (Fin m) (Fin k → HalfFilled n))
    (next : Fin m → AdaptiveBatchProtocol (HalfFilled n) Out B)
    (hlt : ¬ budget < stepHellingerCost Λ j hu0 hu
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu)) :
    stopProtocolAtHellinger j hu0 hu hBu budget (.step k hk m hm Λ next) =
      .step k hk m hm Λ (fun y =>
        stopProtocolAtHellinger j hu0 hu hBu
          (budget - stepHellingerCost Λ j hu0 hu
            ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu))
          (next y)) := by
  simp [stopProtocolAtHellinger, hlt]

/-- Deterministic prefix-truncation map from transcripts of `P` to transcripts of `stopProtocolAtHellinger`. -/
def truncTranscript {n B : ℕ} {Out : Type}
    (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hBu : (B : ℝ) * u ^ 2 ≤ 1 / 32)
    (budget : ℝ) :
    {P : AdaptiveBatchProtocol (HalfFilled n) Out B} →
    AdaptiveBatchProtocol.Transcript P →
    AdaptiveBatchProtocol.Transcript (stopProtocolAtHellinger j hu0 hu hBu budget P)
  | .halt _, PUnit.unit => PUnit.unit
  | .step k hk m hm Λ next, ⟨y, t⟩ =>
      let hku : (k : ℝ) * u ^ 2 ≤ 1 / 32 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu
      let h_step := stepHellingerCost Λ j hu0 hu hku
      if hlt : budget < h_step then
        cast (congrArg AdaptiveBatchProtocol.Transcript
          (stopProtocolAtHellinger_step_pos j hu0 hu hBu budget hk hm Λ next hlt).symm)
          (PUnit.unit : AdaptiveBatchProtocol.Transcript
            (AdaptiveBatchProtocol.halt (d := HalfFilled n) (B := B) (none : Option Out)))
      else
        cast (congrArg AdaptiveBatchProtocol.Transcript
          (stopProtocolAtHellinger_step_neg j hu0 hu hBu budget hk hm Λ next hlt).symm)
          (⟨y, truncTranscript j hu0 hu hBu (budget - h_step) t⟩ :
            AdaptiveBatchProtocol.Transcript (.step k hk m hm Λ (fun y =>
              stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y))))

private lemma truncTranscript_step_pos_heq {n B : ℕ} {Out : Type}
    (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hBu : (B : ℝ) * u ^ 2 ≤ 1 / 32)
    (budget : ℝ) {k : ℕ} (hk : k ≤ B) {m : ℕ} (hm : 0 < m)
    (Λ : POVM (Fin m) (Fin k → HalfFilled n))
    (next : Fin m → AdaptiveBatchProtocol (HalfFilled n) Out B)
    (y : Fin m) (t : (next y).Transcript)
    (hlt : budget < stepHellingerCost Λ j hu0 hu
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu)) :
    HEq (truncTranscript j hu0 hu hBu budget (P := .step k hk m hm Λ next) ⟨y, t⟩)
      (PUnit.unit : AdaptiveBatchProtocol.Transcript
        (AdaptiveBatchProtocol.halt (d := HalfFilled n) (B := B) (none : Option Out))) := by
  dsimp only [truncTranscript]
  rw [dite_eq_left hlt]
  exact cast_heq _ _

private lemma truncTranscript_step_neg_heq {n B : ℕ} {Out : Type}
    (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hBu : (B : ℝ) * u ^ 2 ≤ 1 / 32)
    (budget : ℝ) {k : ℕ} (hk : k ≤ B) {m : ℕ} (hm : 0 < m)
    (Λ : POVM (Fin m) (Fin k → HalfFilled n))
    (next : Fin m → AdaptiveBatchProtocol (HalfFilled n) Out B)
    (y : Fin m) (t : (next y).Transcript)
    (hlt : ¬ budget < stepHellingerCost Λ j hu0 hu
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu)) :
    HEq (truncTranscript j hu0 hu hBu budget (P := .step k hk m hm Λ next) ⟨y, t⟩)
      (⟨y, truncTranscript j hu0 hu hBu
        (budget - stepHellingerCost Λ j hu0 hu
          ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu)) t⟩ :
        AdaptiveBatchProtocol.Transcript (.step k hk m hm Λ (fun y =>
          stopProtocolAtHellinger j hu0 hu hBu
            (budget - stepHellingerCost Λ j hu0 hu
              ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu))
            (next y)))) := by
  dsimp only [truncTranscript]
  rw [dite_eq_right hlt]
  exact cast_heq _ _

private lemma transcriptOut_heq {d : Type} [Fintype d] [DecidableEq d] {Out : Type} {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B} (hP : P₁ = P₂)
    {τ₁ : P₁.Transcript} {τ₂ : P₂.Transcript} (hτ : HEq τ₁ τ₂) :
    AdaptiveBatchProtocol.transcriptOut τ₁ = AdaptiveBatchProtocol.transcriptOut τ₂ := by
  subst hP; cases eq_of_heq hτ; rfl

private lemma heq_of_eq_arg {α : Type*} {β : α → Type*} (f : ∀ a, β a) {a₁ a₂ : α} (h : a₁ = a₂) :
    HEq (f a₁) (f a₂) := by
  subst h; exact HEq.rfl

private lemma probMap_cast_eq {α : Type} [Fintype α] {d : Type} [Fintype d] [DecidableEq d] {Out : Type} {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B} (hP : P₁ = P₂)
    (f : α → P₁.Transcript) (g : α → P₂.Transcript)
    (hfg : ∀ a, HEq (f a) (g a))
    (p : ProbDistribution α) (q : ProbDistribution P₁.Transcript) (q' : ProbDistribution P₂.Transcript)
    (hq : HEq q q') (h : probMap g p = q') :
    probMap f p = q := by
  subst hP
  have hfg' : f = g := funext fun a => eq_of_heq (hfg a)
  have hq' : q = q' := eq_of_heq hq
  rw [hfg', hq']; exact h

lemma truncTranscript_out_some {n B : ℕ} {Out : Type}
    (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hBu : (B : ℝ) * u ^ 2 ≤ 1 / 32) :
    ∀ (budget : ℝ) (P : AdaptiveBatchProtocol (HalfFilled n) Out B)
      (τ : AdaptiveBatchProtocol.Transcript P) (out : Out),
      AdaptiveBatchProtocol.transcriptOut (truncTranscript j hu0 hu hBu budget τ) = some out →
      AdaptiveBatchProtocol.transcriptOut τ = out
  | _, .halt _, PUnit.unit, _, h => Option.some.inj h
  | budget, .step k hk m hm Λ next, ⟨y, t⟩, out, h => by
      have hku : (k : ℝ) * u ^ 2 ≤ 1 / 32 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu
      by_cases hlt : budget < stepHellingerCost Λ j hu0 hu hku
      · rw [transcriptOut_heq
          (stopProtocolAtHellinger_step_pos j hu0 hu hBu budget hk hm Λ next hlt)
          (truncTranscript_step_pos_heq j hu0 hu hBu budget hk hm Λ next y t hlt)] at h
        simp [AdaptiveBatchProtocol.transcriptOut] at h
      · rw [transcriptOut_heq
          (stopProtocolAtHellinger_step_neg j hu0 hu hBu budget hk hm Λ next hlt)
          (truncTranscript_step_neg_heq j hu0 hu hBu budget hk hm Λ next y t hlt)] at h
        exact truncTranscript_out_some j hu0 hu hBu _ (next y) t out h

lemma truncTranscript_out_none_imp_cum_gt {n B : ℕ} {Out : Type}
    (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hBu : (B : ℝ) * u ^ 2 ≤ 1 / 32) :
    ∀ (budget : ℝ) (P : AdaptiveBatchProtocol (HalfFilled n) Out B)
      (τ : AdaptiveBatchProtocol.Transcript P),
      AdaptiveBatchProtocol.transcriptOut (truncTranscript j hu0 hu hBu budget τ) = none →
      budget < cumHellingerCost j hu0 hu hBu τ
  | _, .halt _, PUnit.unit, h => by
      simp [truncTranscript, stopProtocolAtHellinger, AdaptiveBatchProtocol.transcriptOut] at h
  | budget, .step k hk m hm Λ next, ⟨y, t⟩, h => by
      have hku : (k : ℝ) * u ^ 2 ≤ 1 / 32 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu
      have hcum_nn : 0 ≤ cumHellingerCost j hu0 hu hBu t :=
        cumHellingerCost_nonneg j hu0 hu hBu t
      by_cases hlt : budget < stepHellingerCost Λ j hu0 hu hku
      · change budget < stepHellingerCost Λ j hu0 hu hku + cumHellingerCost j hu0 hu hBu t
        linarith
      · rw [transcriptOut_heq
          (stopProtocolAtHellinger_step_neg j hu0 hu hBu budget hk hm Λ next hlt)
          (truncTranscript_step_neg_heq j hu0 hu hBu budget hk hm Λ next y t hlt)] at h
        have ih := truncTranscript_out_none_imp_cum_gt j hu0 hu hBu _ (next y) t h
        change budget < stepHellingerCost Λ j hu0 hu hku + cumHellingerCost j hu0 hu hBu t
        linarith

private lemma probDistribution_punit_eq_one (p : ProbDistribution PUnit) (x : PUnit) :
    (p x : ℝ) = 1 := by
  have h := p.normalized
  rw [Fintype.sum_unique] at h
  rwa [Subsingleton.elim x default]

lemma probMap_truncTranscript_supply {n B : ℕ} {Out : Type}
    (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hBu : (B : ℝ) * u ^ 2 ≤ 1 / 32)
    (supply : AdaptiveBatchProtocol.BatchSupply (HalfFilled n) B) :
    ∀ (budget : ℝ) (P : AdaptiveBatchProtocol (HalfFilled n) Out B),
      probMap (truncTranscript j hu0 hu hBu budget (P := P))
        (AdaptiveBatchProtocol.transcriptLaw P supply) =
      AdaptiveBatchProtocol.transcriptLaw (stopProtocolAtHellinger j hu0 hu hBu budget P) supply
  | budget, .halt out => by
      refine probMap_cast_eq (P₂ := AdaptiveBatchProtocol.halt (d := HalfFilled n) (B := B) (some out))
        rfl _ (fun _ => PUnit.unit)
        (fun (a : PUnit) => by rcases a with ⟨⟩; exact HEq.rfl) _ _
        (AdaptiveBatchProtocol.transcriptLaw (.halt (some out)) supply) HEq.rfl ?_
      ext τ; rcases τ with ⟨⟩
      refine (probMap_apply _ _ _).trans ?_
      have hfilt : (Finset.univ : Finset PUnit).filter (fun _ => PUnit.unit = PUnit.unit) = Finset.univ := by ext; simp
      change ∑ x ∈ Finset.univ.filter (fun _ : PUnit => PUnit.unit = PUnit.unit),
        (AdaptiveBatchProtocol.transcriptLaw (.halt out) supply x : ℝ) = _
      rw [hfilt, Fintype.sum_unique]
      have h1 := probDistribution_punit_eq_one (AdaptiveBatchProtocol.transcriptLaw (.halt out) supply) default
      have h2 := probDistribution_punit_eq_one (AdaptiveBatchProtocol.transcriptLaw (.halt (some out)) supply) PUnit.unit
      exact h1.trans h2.symm
  | budget, .step k hk m hm Λ next => by
      have hku : (k : ℝ) * u ^ 2 ≤ 1 / 32 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu
      by_cases hlt : budget < stepHellingerCost Λ j hu0 hu hku
      · have hP := stopProtocolAtHellinger_step_pos j hu0 hu hBu budget hk hm Λ next hlt
        refine probMap_cast_eq hP _ (fun _ => PUnit.unit)
          (fun (x : AdaptiveBatchProtocol.Transcript (.step k hk m hm Λ next)) =>
            truncTranscript_step_pos_heq j hu0 hu hBu budget hk hm Λ next x.1 x.2 hlt)
          _ _ (AdaptiveBatchProtocol.transcriptLaw (.halt none) supply)
          (heq_of_eq_arg (fun Q => AdaptiveBatchProtocol.transcriptLaw Q supply) hP) ?_
        ext τ; rcases τ with ⟨⟩
        refine (probMap_apply _ _ _).trans ?_
        have hfilt : Finset.univ.filter
            (fun _ : AdaptiveBatchProtocol.Transcript (.step k hk m hm Λ next) =>
              PUnit.unit = PUnit.unit) = Finset.univ := by ext; simp
        change ∑ x ∈ Finset.univ.filter (fun _ : AdaptiveBatchProtocol.Transcript (.step k hk m hm Λ next) =>
          PUnit.unit = PUnit.unit), _ = _
        rw [hfilt, (AdaptiveBatchProtocol.transcriptLaw (.step k hk m hm Λ next) supply).normalized]
        exact (probDistribution_punit_eq_one (AdaptiveBatchProtocol.transcriptLaw (.halt none) supply) PUnit.unit).symm
      · have hP := stopProtocolAtHellinger_step_neg j hu0 hu hBu budget hk hm Λ next hlt
        let P_next : AdaptiveBatchProtocol (HalfFilled n) (Option Out) B :=
          .step k hk m hm Λ (fun y =>
            stopProtocolAtHellinger j hu0 hu hBu (budget - stepHellingerCost Λ j hu0 hu hku) (next y))
        refine probMap_cast_eq hP _
          (fun (x : AdaptiveBatchProtocol.Transcript (.step k hk m hm Λ next)) =>
            (⟨x.1, truncTranscript j hu0 hu hBu (budget - stepHellingerCost Λ j hu0 hu hku) x.2⟩ : P_next.Transcript))
          (fun (x : AdaptiveBatchProtocol.Transcript (.step k hk m hm Λ next)) =>
            truncTranscript_step_neg_heq j hu0 hu hBu budget hk hm Λ next x.1 x.2 hlt)
          _ _ (AdaptiveBatchProtocol.transcriptLaw P_next supply)
          (heq_of_eq_arg (fun Q => AdaptiveBatchProtocol.transcriptLaw Q supply) hP) ?_
        ext ⟨y, σ⟩
        refine (probMap_apply _ _ _).trans ?_
        have hih := probMap_truncTranscript_supply j hu0 hu hBu supply
          (budget - stepHellingerCost Λ j hu0 hu hku) (next y)
        have hsum_eq : ∑ x ∈ Finset.univ.filter (fun x : AdaptiveBatchProtocol.Transcript (.step k hk m hm Λ next) =>
              (⟨x.1, truncTranscript j hu0 hu hBu (budget - stepHellingerCost Λ j hu0 hu hku) x.2⟩ : P_next.Transcript) = ⟨y, σ⟩),
              (AdaptiveBatchProtocol.transcriptLaw (.step k hk m hm Λ next) supply x : ℝ) =
            (Λ.measure (supply k hk) y : ℝ) *
              (probMap (truncTranscript j hu0 hu hBu
                (budget - stepHellingerCost Λ j hu0 hu hku) (P := next y))
                (AdaptiveBatchProtocol.transcriptLaw (next y) supply) σ : ℝ) := by
          rw [probMap_apply, Finset.mul_sum, Finset.sum_filter, AdaptiveBatchProtocol.sum_transcript_step]
          rw [Finset.sum_eq_single y]
          · rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun t _ => ?_
            have heq : ((⟨y, truncTranscript j hu0 hu hBu (budget - stepHellingerCost Λ j hu0 hu hku) t⟩ : P_next.Transcript) = ⟨y, σ⟩) ↔
                (truncTranscript j hu0 hu hBu (budget - stepHellingerCost Λ j hu0 hu hku) (P := next y) t = σ) := by
              simp
            by_cases hc : truncTranscript j hu0 hu hBu (budget - stepHellingerCost Λ j hu0 hu hku) (P := next y) t = σ
            · rw [ite_eq_left (heq.mpr hc), ite_eq_left hc]; rfl
            · rw [ite_eq_right (mt heq.mp hc), ite_eq_right hc]
          · intro y' _ hy'
            refine Finset.sum_eq_zero fun t _ => ?_
            have hne : (⟨y', truncTranscript j hu0 hu hBu (budget - stepHellingerCost Λ j hu0 hu hku) t⟩ : P_next.Transcript) ≠ ⟨y, σ⟩ := by
              intro h; exact hy' (congrArg Sigma.fst h)
            rw [ite_eq_right hne]
          · simp
        exact hsum_eq.trans (by rw [hih]; rfl)

lemma probMap_truncTranscript_noLinear {n B : ℕ} {Out : Type}
    (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hBu : (B : ℝ) * u ^ 2 ≤ 1 / 32) :
    ∀ (budget : ℝ) (P : AdaptiveBatchProtocol (HalfFilled n) Out B),
      probMap (truncTranscript j hu0 hu hBu budget (P := P))
        (noLinearTranscriptLaw P j hu0 hu hBu) =
      noLinearTranscriptLaw (stopProtocolAtHellinger j hu0 hu hBu budget P) j hu0 hu hBu
  | budget, .halt out => by
      refine probMap_cast_eq (P₂ := AdaptiveBatchProtocol.halt (d := HalfFilled n) (B := B) (some out))
        rfl _ (fun _ => PUnit.unit)
        (fun (a : PUnit) => by rcases a with ⟨⟩; exact HEq.rfl) _ _
        (noLinearTranscriptLaw (.halt (some out)) j hu0 hu hBu) HEq.rfl ?_
      ext τ; rcases τ with ⟨⟩
      refine (probMap_apply _ _ _).trans ?_
      have hfilt : (Finset.univ : Finset PUnit).filter (fun _ => PUnit.unit = PUnit.unit) = Finset.univ := by ext; simp
      change ∑ x ∈ Finset.univ.filter (fun _ : PUnit => PUnit.unit = PUnit.unit),
        (noLinearTranscriptLaw (.halt out) j hu0 hu hBu x : ℝ) = _
      rw [hfilt, Fintype.sum_unique]
      have h1 := probDistribution_punit_eq_one (noLinearTranscriptLaw (.halt out) j hu0 hu hBu) default
      have h2 := probDistribution_punit_eq_one (noLinearTranscriptLaw (.halt (some out)) j hu0 hu hBu) PUnit.unit
      exact h1.trans h2.symm
  | budget, .step k hk m hm Λ next => by
      have hku : (k : ℝ) * u ^ 2 ≤ 1 / 32 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu
      by_cases hlt : budget < stepHellingerCost Λ j hu0 hu hku
      · have hP := stopProtocolAtHellinger_step_pos j hu0 hu hBu budget hk hm Λ next hlt
        refine probMap_cast_eq hP _ (fun _ => PUnit.unit)
          (fun (x : AdaptiveBatchProtocol.Transcript (.step k hk m hm Λ next)) =>
            truncTranscript_step_pos_heq j hu0 hu hBu budget hk hm Λ next x.1 x.2 hlt)
          _ _ (noLinearTranscriptLaw (.halt none) j hu0 hu hBu)
          (heq_of_eq_arg (fun Q => noLinearTranscriptLaw Q j hu0 hu hBu) hP) ?_
        ext τ; rcases τ with ⟨⟩
        refine (probMap_apply _ _ _).trans ?_
        have hfilt : Finset.univ.filter
            (fun _ : AdaptiveBatchProtocol.Transcript (.step k hk m hm Λ next) =>
              PUnit.unit = PUnit.unit) = Finset.univ := by ext; simp
        change ∑ x ∈ Finset.univ.filter (fun _ : AdaptiveBatchProtocol.Transcript (.step k hk m hm Λ next) =>
          PUnit.unit = PUnit.unit), _ = _
        rw [hfilt, (noLinearTranscriptLaw (.step k hk m hm Λ next) j hu0 hu hBu).normalized]
        exact (probDistribution_punit_eq_one (noLinearTranscriptLaw (.halt none) j hu0 hu hBu) PUnit.unit).symm
      · have hP := stopProtocolAtHellinger_step_neg j hu0 hu hBu budget hk hm Λ next hlt
        let P_next : AdaptiveBatchProtocol (HalfFilled n) (Option Out) B :=
          .step k hk m hm Λ (fun y =>
            stopProtocolAtHellinger j hu0 hu hBu (budget - stepHellingerCost Λ j hu0 hu hku) (next y))
        refine probMap_cast_eq hP _
          (fun (x : AdaptiveBatchProtocol.Transcript (.step k hk m hm Λ next)) =>
            (⟨x.1, truncTranscript j hu0 hu hBu (budget - stepHellingerCost Λ j hu0 hu hku) x.2⟩ : P_next.Transcript))
          (fun (x : AdaptiveBatchProtocol.Transcript (.step k hk m hm Λ next)) =>
            truncTranscript_step_neg_heq j hu0 hu hBu budget hk hm Λ next x.1 x.2 hlt)
          _ _ (noLinearTranscriptLaw P_next j hu0 hu hBu)
          (heq_of_eq_arg (fun Q => noLinearTranscriptLaw Q j hu0 hu hBu) hP) ?_
        ext ⟨y, σ⟩
        refine (probMap_apply _ _ _).trans ?_
        have hih := probMap_truncTranscript_noLinear j hu0 hu hBu
          (budget - stepHellingerCost Λ j hu0 hu hku) (next y)
        have hsum_eq : ∑ x ∈ Finset.univ.filter (fun x : AdaptiveBatchProtocol.Transcript (.step k hk m hm Λ next) =>
              (⟨x.1, truncTranscript j hu0 hu hBu (budget - stepHellingerCost Λ j hu0 hu hku) x.2⟩ : P_next.Transcript) = ⟨y, σ⟩),
              (noLinearTranscriptLaw (.step k hk m hm Λ next) j hu0 hu hBu x : ℝ) =
            (noLinearStepDist Λ j hu0 hu hku y : ℝ) *
              (probMap (truncTranscript j hu0 hu hBu
                (budget - stepHellingerCost Λ j hu0 hu hku) (P := next y))
                (noLinearTranscriptLaw (next y) j hu0 hu hBu) σ : ℝ) := by
          rw [probMap_apply, Finset.mul_sum, Finset.sum_filter, AdaptiveBatchProtocol.sum_transcript_step]
          rw [Finset.sum_eq_single y]
          · rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun t _ => ?_
            have heq : ((⟨y, truncTranscript j hu0 hu hBu (budget - stepHellingerCost Λ j hu0 hu hku) t⟩ : P_next.Transcript) = ⟨y, σ⟩) ↔
                (truncTranscript j hu0 hu hBu (budget - stepHellingerCost Λ j hu0 hu hku) (P := next y) t = σ) := by
              simp
            by_cases hc : truncTranscript j hu0 hu hBu (budget - stepHellingerCost Λ j hu0 hu hku) (P := next y) t = σ
            · rw [ite_eq_left (heq.mpr hc), ite_eq_left hc]; rfl
            · rw [ite_eq_right (mt heq.mp hc), ite_eq_right hc]
          · intro y' _ hy'
            refine Finset.sum_eq_zero fun t _ => ?_
            have hne : (⟨y', truncTranscript j hu0 hu hBu (budget - stepHellingerCost Λ j hu0 hu hku) t⟩ : P_next.Transcript) ≠ ⟨y, σ⟩ := by
              intro h; exact hy' (congrArg Sigma.fst h)
            rw [ite_eq_right hne]
          · simp
        exact hsum_eq.trans (by rw [hih]; rfl)

/-- **Exact affinity induction for stopped Hellinger distance (`app_pool_lower.tex` L234–239):**
    `hellingerSq P_j^{stop} Q_j^{stop} ≤ budget` (so for `budget = 1/100`, `tvDist ≤ 1/10`!). -/
theorem hellingerSq_stopped_le {n B : ℕ} {Out : Type}
    (j : StarDouble n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hBu : (B : ℝ) * u ^ 2 ≤ 1 / 32) :
    ∀ (budget : ℝ) (_hbud : 0 ≤ budget) (P : AdaptiveBatchProtocol (HalfFilled n) Out B),
      have hW : ∑ s : StarDouble n, |singleWeight j u s| < 1 := by
        rw [singleWeight_abs_sum j hu0]; linarith
      hellingerSq
        (AdaptiveBatchProtocol.transcriptLaw (stopProtocolAtHellinger j hu0 hu hBu budget P)
          (symSupply (perturbState n (singleWeight j u) hW (card_halfFilled_pos n))))
        (noLinearTranscriptLaw (stopProtocolAtHellinger j hu0 hu hBu budget P) j hu0 hu hBu) ≤ budget := by
  have hW : ∑ s : StarDouble n, |singleWeight j u s| < 1 := by
    rw [singleWeight_abs_sum j hu0]; linarith
  let ρj := perturbState n (singleWeight j u) hW (card_halfFilled_pos n)
  -- Express `hellingerSq p q = 2 - 2 * ∑ x, √(p x * q x)`!
  have hhell_aff : ∀ {α : Type} [Fintype α] (p q : ProbDistribution α),
      hellingerSq p q = 2 - 2 * ∑ x : α, Real.sqrt ((p x : ℝ) * (q x : ℝ)) := by
    intro α _ p q
    unfold hellingerSq
    have hpt : ∀ x : α, (Real.sqrt (p x : ℝ) - Real.sqrt (q x : ℝ)) ^ 2 =
        (p x : ℝ) + (q x : ℝ) - 2 * Real.sqrt ((p x : ℝ) * (q x : ℝ)) := fun x => by
      rw [sub_sq, Real.sq_sqrt (prob_nonneg p x), Real.sq_sqrt (prob_nonneg q x),
        Real.sqrt_mul (prob_nonneg p x)]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, p.normalized, q.normalized,
      ← Finset.mul_sum]
    ring
  intro budget hbud P
  induction P generalizing budget with
  | halt out =>
      intro _
      change hellingerSq
        (AdaptiveBatchProtocol.transcriptLaw (.halt (some out)) (symSupply ρj))
        (noLinearTranscriptLaw (.halt (some out)) j hu0 hu hBu) ≤ budget
      rw [hhell_aff]
      have haff : ∑ x : (AdaptiveBatchProtocol.halt (d := HalfFilled n) (B := B) (some out)).Transcript, Real.sqrt
          ((AdaptiveBatchProtocol.transcriptLaw (AdaptiveBatchProtocol.halt (B := B) (some out)) (symSupply ρj) x : ℝ) *
            (noLinearTranscriptLaw (AdaptiveBatchProtocol.halt (B := B) (some out)) j hu0 hu hBu x : ℝ)) = 1 := by
        change ∑ x : PUnit, Real.sqrt
          ((ProbDistribution.constant PUnit.unit x : ℝ) * (ProbDistribution.constant PUnit.unit x : ℝ)) = 1
        rw [Fintype.sum_unique, probDistribution_punit_eq_one]
        norm_num
      rw [haff]; linarith
  | step k hk m hm Λ next ih =>
      intro _
      change hellingerSq
        (AdaptiveBatchProtocol.transcriptLaw (stopProtocolAtHellinger j hu0 hu hBu budget (.step k hk m hm Λ next)) (symSupply ρj))
        (noLinearTranscriptLaw (stopProtocolAtHellinger j hu0 hu hBu budget (.step k hk m hm Λ next)) j hu0 hu hBu) ≤ budget
      have hku : (k : ℝ) * u ^ 2 ≤ 1 / 32 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu
      by_cases hlt : budget < stepHellingerCost Λ j hu0 hu hku
      · rw [stopProtocolAtHellinger_step_pos j hu0 hu hBu budget hk hm Λ next hlt]
        rw [hhell_aff]
        have haff : ∑ x : (AdaptiveBatchProtocol.halt (d := HalfFilled n) (B := B) (none : Option Out)).Transcript, Real.sqrt
            ((AdaptiveBatchProtocol.transcriptLaw (AdaptiveBatchProtocol.halt (B := B) (none : Option Out)) (symSupply ρj) x : ℝ) *
              (noLinearTranscriptLaw (AdaptiveBatchProtocol.halt (B := B) (none : Option Out)) j hu0 hu hBu x : ℝ)) = 1 := by
          change ∑ x : PUnit, Real.sqrt
            ((ProbDistribution.constant PUnit.unit x : ℝ) * (ProbDistribution.constant PUnit.unit x : ℝ)) = 1
          rw [Fintype.sum_unique, probDistribution_punit_eq_one]
          norm_num
        rw [haff]; linarith
      · rw [stopProtocolAtHellinger_step_neg j hu0 hu hBu budget hk hm Λ next hlt]
        push Not at hlt
        set h_step := stepHellingerCost Λ j hu0 hu hku
        have hh_nn : 0 ≤ h_step := stepHellingerCost_nonneg Λ j hu0 hu hku
        have hrem_nn : 0 ≤ budget - h_step := sub_nonneg.mpr hlt
        rw [hhell_aff]
        rw [AdaptiveBatchProtocol.sum_transcript_step]
        -- Factor `√((p_y p_t)(q_y q_t)) = √(p_y q_y) * √(p_t q_t)`!
        have hfac : ∀ y : Fin m,
            ∑ t : AdaptiveBatchProtocol.Transcript (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y)),
              Real.sqrt
                ((AdaptiveBatchProtocol.transcriptLaw
                    (.step k hk m hm Λ fun y => stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y))
                    (symSupply ρj) ⟨y, t⟩ : ℝ) *
                  (noLinearTranscriptLaw
                    (.step k hk m hm Λ fun y => stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y))
                    j hu0 hu hBu ⟨y, t⟩ : ℝ)) =
            Real.sqrt ((Λ.measure (symState k ρj) y : ℝ) * (noLinearStepDist Λ j hu0 hu hku y : ℝ)) *
              ∑ t : AdaptiveBatchProtocol.Transcript (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y)),
                Real.sqrt
                  ((AdaptiveBatchProtocol.transcriptLaw (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y))
                      (symSupply ρj) t : ℝ) *
                    (noLinearTranscriptLaw (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y))
                      j hu0 hu hBu t : ℝ)) := by
          intro y
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          change Real.sqrt
            (((Λ.measure (symState k ρj) y : ℝ) *
                (AdaptiveBatchProtocol.transcriptLaw (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y))
                  (symSupply ρj) t : ℝ)) *
              ((noLinearStepDist Λ j hu0 hu hku y : ℝ) *
                (noLinearTranscriptLaw (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y))
                  j hu0 hu hBu t : ℝ))) = _
          rw [show ((Λ.measure (symState k ρj) y : ℝ) * _) * ((noLinearStepDist Λ j hu0 hu hku y : ℝ) * _) =
              ((Λ.measure (symState k ρj) y : ℝ) * (noLinearStepDist Λ j hu0 hu hku y : ℝ)) *
              ((AdaptiveBatchProtocol.transcriptLaw (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y))
                  (symSupply ρj) t : ℝ) *
                (noLinearTranscriptLaw (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y))
                  j hu0 hu hBu t : ℝ)) by ring]
          exact Real.sqrt_mul (mul_nonneg (prob_nonneg _ y) (prob_nonneg _ y)) _
        have hsum_eq : ∑ y : Fin m,
            ∑ t : AdaptiveBatchProtocol.Transcript (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y)),
              Real.sqrt
                ((AdaptiveBatchProtocol.transcriptLaw
                    (.step k hk m hm Λ fun y => stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y))
                    (symSupply ρj) ⟨y, t⟩ : ℝ) *
                  (noLinearTranscriptLaw
                    (.step k hk m hm Λ fun y => stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y))
                    j hu0 hu hBu ⟨y, t⟩ : ℝ)) =
            ∑ y : Fin m,
              Real.sqrt ((Λ.measure (symState k ρj) y : ℝ) * (noLinearStepDist Λ j hu0 hu hku y : ℝ)) *
                ∑ t : AdaptiveBatchProtocol.Transcript (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y)),
                  Real.sqrt
                    ((AdaptiveBatchProtocol.transcriptLaw (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y))
                        (symSupply ρj) t : ℝ) *
                      (noLinearTranscriptLaw (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y))
                        j hu0 hu hBu t : ℝ)) :=
          Finset.sum_congr rfl fun y _ => hfac y
        rw [hsum_eq]
        have hih_aff : ∀ y : Fin m,
            1 - (budget - h_step) / 2 ≤
              ∑ t : AdaptiveBatchProtocol.Transcript (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y)),
                Real.sqrt
                  ((AdaptiveBatchProtocol.transcriptLaw (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y))
                      (symSupply ρj) t : ℝ) *
                    (noLinearTranscriptLaw (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y))
                      j hu0 hu hBu t : ℝ)) := by
          intro y
          have h : hellingerSq
              (AdaptiveBatchProtocol.transcriptLaw (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y))
                (symSupply ρj))
              (noLinearTranscriptLaw (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y)) j hu0 hu hBu) ≤
              budget - h_step := ih y (budget - h_step) hrem_nn
          rw [hhell_aff] at h; linarith
        have hstep_aff : ∑ y : Fin m,
            Real.sqrt ((Λ.measure (symState k ρj) y : ℝ) * (noLinearStepDist Λ j hu0 hu hku y : ℝ)) =
            1 - h_step / 2 := by
          have h := hhell_aff (Λ.measure (symState k ρj)) (noLinearStepDist Λ j hu0 hu hku)
          change h_step = _ at h; linarith
        have hstep_aff_nn : 0 ≤ 1 - h_step / 2 := by
          rw [← hstep_aff]; exact Finset.sum_nonneg fun y _ => Real.sqrt_nonneg _
        have hsum_ge : (1 - h_step / 2) * (1 - (budget - h_step) / 2) ≤
            ∑ y : Fin m,
              Real.sqrt ((Λ.measure (symState k ρj) y : ℝ) * (noLinearStepDist Λ j hu0 hu hku y : ℝ)) *
                ∑ t : AdaptiveBatchProtocol.Transcript (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y)),
                  Real.sqrt
                    ((AdaptiveBatchProtocol.transcriptLaw (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y))
                        (symSupply ρj) t : ℝ) *
                      (noLinearTranscriptLaw (stopProtocolAtHellinger j hu0 hu hBu (budget - h_step) (next y))
                        j hu0 hu hBu t : ℝ)) := by
          calc (1 - h_step / 2) * (1 - (budget - h_step) / 2)
              = (∑ y : Fin m, Real.sqrt ((Λ.measure (symState k ρj) y : ℝ) * (noLinearStepDist Λ j hu0 hu hku y : ℝ))) *
                  (1 - (budget - h_step) / 2) := by rw [hstep_aff]
            _ = ∑ y : Fin m,
                  Real.sqrt ((Λ.measure (symState k ρj) y : ℝ) * (noLinearStepDist Λ j hu0 hu hku y : ℝ)) *
                    (1 - (budget - h_step) / 2) := Finset.sum_mul _ _ _
            _ ≤ _ := Finset.sum_le_sum fun y _ =>
                  mul_le_mul_of_nonneg_left (hih_aff y) (Real.sqrt_nonneg _)
        -- `(1 - a)(1 - b) = 1 - (a + b) + ab ≥ 1 - (a + b)`!
        nlinarith [mul_nonneg hh_nn hrem_nn]

private lemma stepHellingerCost_sum_le {n B k mOut : ℕ} (hk : k ≤ B)
    (Λ : POVM (Fin mOut) (Fin k → HalfFilled n))
    {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hBu : (B : ℝ) * u ^ 2 ≤ 1 / 32)
    (hBD : 25 * (B : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ≤ 1) :
    have hku : (k : ℝ) * u ^ 2 ≤ 1 / 32 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu
    ∑ j : StarDouble n, stepHellingerCost Λ j hu0 hu hku ≤ 12 * (k : ℝ) ^ 2 * u ^ 2 * (n : ℝ) := by
  intro hku
  have : Nonempty (HalfFilled n) := Fintype.card_pos_iff.mp (card_halfFilled_pos n)
  let ρ₀ := MState.uniform (d := HalfFilled n)
  set D : ℝ := (Fintype.card (HalfFilled n) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (card_halfFilled_pos n)
  have hW_u : ∀ j : StarDouble n, ∑ s : StarDouble n, |singleWeight j u s| < 1 := fun j => by
    rw [singleWeight_abs_sum j hu0]; linarith
  let ρj : StarDouble n → MState (HalfFilled n) := fun j =>
    perturbState n (singleWeight j u) (hW_u j) (card_halfFilled_pos n)
  let ω := symState k ρ₀
  let p₀ := Λ.measure ω
  have hρ₀_norm : ‖ρ₀.m‖ ≤ 2 / D := by
    have h1 : ρ₀.m = ((D⁻¹ : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := uniform_m_eq
    rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD_pos)]
    calc D⁻¹ * ‖(1 : Matrix (HalfFilled n) (HalfFilled n) ℂ)‖
        ≤ D⁻¹ * 1 := mul_le_mul_of_nonneg_left matrix_one_l2_opNorm_le_one (inv_nonneg.mpr hD_pos.le)
      _ = 1 / D := by rw [mul_one, one_div]
      _ ≤ 2 / D := div_le_div_of_nonneg_right (by norm_num) hD_pos.le
  have hkD : 25 * (k : ℝ) ^ 2 / D ≤ 1 := by
    have hkB : (k : ℝ) ≤ B := by exact_mod_cast hk
    have : (k : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 := by nlinarith only [hkB, Nat.cast_nonneg (α := ℝ) k]
    exact (div_le_div_of_nonneg_right (by linarith) hD_pos.le).trans hBD
  have hZ_le_32 : ∀ j : StarDouble n, symPartition k (ρj j) / symPartition k ρ₀ ≤ 3 / 2 ∧
      1 / 2 ≤ symPartition k (ρj j) / symPartition k ρ₀ := by
    intro j
    have hρj_norm : ‖(ρj j).m‖ ≤ 2 / D :=
      (perturbState_opNorm_le n (singleWeight j u) (hW_u j) (card_halfFilled_pos n)).trans
        (div_le_div_of_nonneg_right (by linarith [hW_u j]) hD_pos.le)
    have hk2D : 25 * ((k : ℝ) ^ 2 / D) ≤ 1 := by rwa [← mul_div_assoc]
    have hexp_le : Real.exp ((k : ℝ) ^ 2 / D) ≤ 3 / 2 := by
      have hpos : 0 < 1 - (k : ℝ) ^ 2 / D := by linarith
      have hneg : 1 - (k : ℝ) ^ 2 / D ≤ (Real.exp ((k : ℝ) ^ 2 / D))⁻¹ := by
        have h := Real.add_one_le_exp (-((k : ℝ) ^ 2 / D))
        rw [Real.exp_neg] at h
        linarith
      have hinv : Real.exp ((k : ℝ) ^ 2 / D) ≤ (1 - (k : ℝ) ^ 2 / D)⁻¹ := by
        have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos ((k : ℝ) ^ 2 / D)).le
        rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
        rw [← one_div, le_div_iff₀ hpos]
        exact hmul
      have h32 : (1 - (k : ℝ) ^ 2 / D)⁻¹ ≤ 3 / 2 := by
        rw [inv_le_iff_one_le_mul₀' hpos]; linarith
      exact hinv.trans h32
    have hZ0_le : symPartition k ρ₀ ≤ 3 / 2 := by
      have h1 := (sym_cycle_count_bound k ρ₀).2.1.trans (sym_cycle_count_bound k ρ₀).2.2
      refine (h1.trans (Real.exp_le_exp.mpr ?_)).trans hexp_le
      have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ₀_norm (sq_nonneg (k : ℝ))) (by norm_num : (0 : ℝ) ≤ 2)
      linarith [show (k : ℝ) ^ 2 * (2 / D) / 2 = (k : ℝ) ^ 2 / D by ring]
    have hZj_le : symPartition k (ρj j) ≤ 3 / 2 := by
      have h1 := (sym_cycle_count_bound k (ρj j)).2.1.trans (sym_cycle_count_bound k (ρj j)).2.2
      refine (h1.trans (Real.exp_le_exp.mpr ?_)).trans hexp_le
      have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρj_norm (sq_nonneg (k : ℝ))) (by norm_num : (0 : ℝ) ≤ 2)
      linarith [show (k : ℝ) ^ 2 * (2 / D) / 2 = (k : ℝ) ^ 2 / D by ring]
    have hZ0_ge1 : 1 ≤ symPartition k ρ₀ := (sym_cycle_count_bound k ρ₀).1
    have hZj_ge1 : 1 ≤ symPartition k (ρj j) := (sym_cycle_count_bound k (ρj j)).1
    constructor
    · rw [div_le_iff₀ (by linarith)]; linarith
    · rw [le_div_iff₀ (by linarith)]; linarith
  have hpt_j : ∀ j : StarDouble n,
      stepHellingerCost Λ j hu0 hu hku ≤
        8 * probExpect p₀ (fun y =>
          if hp : 0 < ω.exp_val (Λ.mats y) then
            ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val (tensorLinearOp k (starG n j) u)) ^ 2
          else 0) := by
    intro j
    have hconj : ρ₀.M.sqrt.mat * ((1 : Matrix (HalfFilled n) (HalfFilled n) ℂ) + (u : ℂ) • (starG n j).mat) *
        ρ₀.M.sqrt.mat = (ρj j).m := uniform_single_conj_eq j (hW_u j)
    have ⟨_, hac_qp⟩ := symState_perturb_absCont k ρ₀ (ρj j) (starG n j)
      ((starG_norm_le_one j).trans (by norm_num)) (by rw [abs_of_pos hu0]; linarith) hconj Λ
    set z := symPartition k (ρj j) / symPartition k ρ₀
    have ⟨hz_hi, hz_lo⟩ := hZ_le_32 j
    have hz_pos : 0 < z := by linarith
    unfold stepHellingerCost hellingerSq probExpect
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hpy : (p₀ y : ℝ) = 0
    · have hqj0 : (noLinearStepDist Λ j hu0 hu hku y : ℝ) = 0 := by
        have hp_eq : (p₀ y : ℝ) = ω.exp_val (Λ.mats y) := real_inner_comm _ _
        have hnot : ¬ (0 < ω.exp_val (Λ.mats y)) := by linarith
        change (if hp : 0 < ω.exp_val (Λ.mats y) then _ else 0) = 0
        rw [dite_eq_right hnot]
      have hpj0 : (Λ.measure (symState k (ρj j)) y : ℝ) = 0 := hac_qp y hpy
      dsimp only [ρj] at hpj0
      simp [hpj0, hqj0, hpy]
    · have hp_pos : 0 < ω.exp_val (Λ.mats y) := by
        have hp_eq : (p₀ y : ℝ) = ω.exp_val (Λ.mats y) := real_inner_comm _ _
        rw [← hp_eq]; exact lt_of_le_of_ne (prob_nonneg p₀ y) (Ne.symm hpy)
      have hpy_pos : 0 < (p₀ y : ℝ) := lt_of_le_of_ne (prob_nonneg p₀ y) (Ne.symm hpy)
      let A := outcomeState ω (Λ.mats y) (Λ.nonneg y) hp_pos
      let a_rat := (1 + A.exp_val (tensorLinearOp k (starG n j) u) +
        A.exp_val (tensorHigherOp k (starG n j) u)) / z
      let b_rat := (1 + A.exp_val (tensorHigherOp k (starG n j) u)) / z
      have hpj_eq : (Λ.measure (symState k (ρj j)) y : ℝ) = (p₀ y : ℝ) * a_rat := by
        have h1 := (sym_likelihood_ratio k ρ₀ (ρj j) (starG n j) u hconj).2.2 (Λ.mats y) (Λ.nonneg y) hp_pos
        have hp_eq : (p₀ y : ℝ) = ω.exp_val (Λ.mats y) := real_inner_comm _ _
        have hpj_eq' : (Λ.measure (symState k (ρj j)) y : ℝ) = (symState k (ρj j)).exp_val (Λ.mats y) :=
          real_inner_comm _ _
        rw [hpj_eq', ← div_mul_cancel₀ ((symState k (ρj j)).exp_val (Λ.mats y)) hp_pos.ne',
          h1, ← hp_eq, tensorPerturbHerm_split]
        have hsp : A.exp_val (1 + tensorLinearOp k (starG n j) u + tensorHigherOp k (starG n j) u) =
            1 + A.exp_val (tensorLinearOp k (starG n j) u) + A.exp_val (tensorHigherOp k (starG n j) u) := by
          change ⟪A.M, 1 + tensorLinearOp k (starG n j) u + tensorHigherOp k (starG n j) u⟫_ℝ = _
          rw [inner_add_right, inner_add_right, HermitianMat.inner_one, A.tr]; rfl
        rw [hsp]; ring
      have hqj_eq : (noLinearStepDist Λ j hu0 hu hku y : ℝ) = (p₀ y : ℝ) * b_rat := by
        change (if hp : 0 < ω.exp_val (Λ.mats y) then _ else 0) = _
        rw [dite_eq_left hp_pos]
      have ha_nn : 0 ≤ a_rat := by
        have : 0 ≤ (p₀ y : ℝ) * a_rat := hpj_eq ▸ prob_nonneg _ y
        exact nonneg_of_mul_nonneg_right this hpy_pos
      have hb_ge : 1 / 2 ≤ b_rat := by
        have hv := higher_order_lower_bound k (starG n j)
          ((starG_norm_le_one j).trans (by norm_num)) (by rw [abs_of_pos hu0]; linarith) A
        dsimp only [b_rat]; rw [le_div_iff₀ hz_pos]; linarith
      have hb_pos : 0 < b_rat := by linarith
      dsimp only
      rw [hpj_eq, hqj_eq, dite_eq_left hp_pos, Real.sqrt_mul hpy_pos.le, Real.sqrt_mul hpy_pos.le,
        ← mul_sub, mul_pow, Real.sq_sqrt hpy_pos.le]
      have hsq_le : (Real.sqrt a_rat - Real.sqrt b_rat) ^ 2 ≤ 8 * (A.exp_val (tensorLinearOp k (starG n j) u)) ^ 2 := by
        have hsum_pos : 0 < Real.sqrt a_rat + Real.sqrt b_rat :=
          add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hb_pos)
        have hdiff : (Real.sqrt a_rat - Real.sqrt b_rat) * (Real.sqrt a_rat + Real.sqrt b_rat) =
            a_rat - b_rat := by
          have h1 := Real.sq_sqrt ha_nn; have h2 := Real.sq_sqrt hb_pos.le; nlinarith only [h1, h2]
        have hdiv : (Real.sqrt a_rat - Real.sqrt b_rat) ^ 2 =
            (a_rat - b_rat) ^ 2 / (Real.sqrt a_rat + Real.sqrt b_rat) ^ 2 := by
          rw [← hdiff, mul_pow, mul_div_cancel_right₀ _ (sq_pos_of_pos hsum_pos).ne']
        have hden : 1 / 2 ≤ (Real.sqrt a_rat + Real.sqrt b_rat) ^ 2 := by
          have h1 := Real.sq_sqrt hb_pos.le
          nlinarith only [h1, hb_ge, Real.sqrt_nonneg a_rat, Real.sqrt_nonneg b_rat]
        have hab : a_rat - b_rat = A.exp_val (tensorLinearOp k (starG n j) u) / z := by
          dsimp only [a_rat, b_rat]; ring
        rw [hdiv, hab, div_pow]
        have h1 : (A.exp_val (tensorLinearOp k (starG n j) u)) ^ 2 / z ^ 2 /
            (Real.sqrt a_rat + Real.sqrt b_rat) ^ 2 ≤
            (A.exp_val (tensorLinearOp k (starG n j) u)) ^ 2 / (1 / 4) / (1 / 2) := by
          have hz2 : (1 / 4 : ℝ) ≤ z ^ 2 := by nlinarith only [hz_lo]
          have hnum : (A.exp_val (tensorLinearOp k (starG n j) u)) ^ 2 / z ^ 2 ≤
              (A.exp_val (tensorLinearOp k (starG n j) u)) ^ 2 / (1 / 4) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hz2
          exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden)
        linarith [show (A.exp_val (tensorLinearOp k (starG n j) u)) ^ 2 / (1 / 4 : ℝ) / (1 / 2 : ℝ) =
          8 * (A.exp_val (tensorLinearOp k (starG n j) u)) ^ 2 by ring]
      nlinarith only [hsq_le, hpy_pos]
  calc ∑ j : StarDouble n, stepHellingerCost Λ j hu0 hu hku
      ≤ ∑ j : StarDouble n, 8 * probExpect p₀ (fun y =>
          if hp : 0 < ω.exp_val (Λ.mats y) then
            ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val (tensorLinearOp k (starG n j) u)) ^ 2
          else 0) := Finset.sum_le_sum fun j _ => hpt_j j
    _ = 8 * ∑ y : Fin mOut, (p₀ y : ℝ) * ∑ j : StarDouble n,
          (if hp : 0 < ω.exp_val (Λ.mats y) then
            ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val (tensorLinearOp k (starG n j) u)) ^ 2
          else 0) := by
        rw [← Finset.mul_sum]; congr 1
        simp only [probExpect, Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ 8 * ∑ y : Fin mOut, (p₀ y : ℝ) * ((3 / 4 : ℝ) * (k : ℝ) ^ 2 * u ^ 2 * (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg p₀ y)
        by_cases hp : 0 < ω.exp_val (Λ.mats y)
        · simp_rw [dite_eq_left hp]
          have hunc := linear_sum_sq_le (1 : HermitianMat (HalfFilled n) ℂ) zero_lt_one (by rw [one_smul]) u
            (outcomeState ω (Λ.mats y) (Λ.nonneg y) hp)
          simp_rw [relPerturbOp_one] at hunc; norm_num at hunc; exact hunc
        · simp_rw [dite_eq_right hp, Finset.sum_const_zero]; positivity
    _ ≤ 12 * (k : ℝ) ^ 2 * u ^ 2 * (n : ℝ) := by
        rw [← Finset.sum_mul, p₀.normalized, one_mul]
        have hnn : 0 ≤ (k : ℝ) ^ 2 * u ^ 2 * (n : ℝ) := by positivity
        linarith

private lemma cumHellingerCost_sum_expect_le {n B m : ℕ} {Out : Type}
    (P : AdaptiveBatchProtocol (HalfFilled n) Out B)
    (hle : ∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ m)
    {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hBu : (B : ℝ) * u ^ 2 ≤ 1 / 32)
    (hBD : 25 * (B : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ≤ 1) :
    letI : Nonempty (HalfFilled n) := Fintype.card_pos_iff.mp (card_halfFilled_pos n)
    ∑ j : StarDouble n,
      probExpect (AdaptiveBatchProtocol.transcriptLaw P (symSupply (MState.uniform (d := HalfFilled n))))
        (cumHellingerCost j hu0 hu hBu) ≤
      12 * (m : ℝ) * (B : ℝ) * u ^ 2 * (n : ℝ) := by
  have : Nonempty (HalfFilled n) := Fintype.card_pos_iff.mp (card_halfFilled_pos n)
  let ρ₀ := MState.uniform (d := HalfFilled n)
  induction P generalizing m with
  | halt out =>
      simp [cumHellingerCost, probExpect]; positivity
  | step k hk mOut hm Λ next ih =>
      have hk_le : k ≤ m := by
        let y₀ : Fin mOut := ⟨0, hm⟩
        obtain ⟨τ₀⟩ := transcript_nonempty (next y₀)
        have := hle ⟨y₀, τ₀⟩; simp only [AdaptiveBatchProtocol.transcriptCopies] at this; omega
      have hku : (k : ℝ) * u ^ 2 ≤ 1 / 32 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu
      have hstep_dec : ∀ j : StarDouble n,
          probExpect (AdaptiveBatchProtocol.transcriptLaw (.step k hk mOut hm Λ next) (symSupply ρ₀))
            (cumHellingerCost j hu0 hu hBu) =
          stepHellingerCost Λ j hu0 hu hku +
          probExpect (Λ.measure (symState k ρ₀)) (fun y =>
            probExpect (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀))
              (cumHellingerCost j hu0 hu hBu)) := by
        intro j; unfold probExpect
        rw [AdaptiveBatchProtocol.sum_transcript_step]
        have hs : ∀ y : Fin mOut,
            ∑ t : AdaptiveBatchProtocol.Transcript (next y),
              ((Λ.measure (symState k ρ₀) y : ℝ) *
                (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀) t : ℝ)) *
              (stepHellingerCost Λ j hu0 hu hku + cumHellingerCost j hu0 hu hBu t) =
            (Λ.measure (symState k ρ₀) y : ℝ) * stepHellingerCost Λ j hu0 hu hku +
            (Λ.measure (symState k ρ₀) y : ℝ) *
              ∑ t : AdaptiveBatchProtocol.Transcript (next y),
                (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀) t : ℝ) *
                  cumHellingerCost j hu0 hu hBu t := by
          intro y
          have h1 : ∀ t, ((Λ.measure (symState k ρ₀) y : ℝ) *
                (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀) t : ℝ)) *
              (stepHellingerCost Λ j hu0 hu hku + cumHellingerCost j hu0 hu hBu t) =
              ((Λ.measure (symState k ρ₀) y : ℝ) * stepHellingerCost Λ j hu0 hu hku) *
                (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀) t : ℝ) +
              (Λ.measure (symState k ρ₀) y : ℝ) *
                ((AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀) t : ℝ) *
                  cumHellingerCost j hu0 hu hBu t) := fun _ => by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum,
            (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀)).normalized, mul_one]
        change ∑ y : Fin mOut, ∑ t : AdaptiveBatchProtocol.Transcript (next y),
          ((Λ.measure (symState k ρ₀) y : ℝ) *
            (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀) t : ℝ)) *
          (stepHellingerCost Λ j hu0 hu hku + cumHellingerCost j hu0 hu hBu t) = _
        simp_rw [hs, Finset.sum_add_distrib, ← Finset.sum_mul,
          (Λ.measure (symState k ρ₀)).normalized, one_mul]
      change ∑ j : StarDouble n,
        probExpect (AdaptiveBatchProtocol.transcriptLaw (.step k hk mOut hm Λ next) (symSupply ρ₀))
          (cumHellingerCost j hu0 hu hBu) ≤ _
      simp_rw [hstep_dec, Finset.sum_add_distrib]
      have h1 : ∑ j : StarDouble n, stepHellingerCost Λ j hu0 hu hku ≤
          12 * (k : ℝ) * (B : ℝ) * u ^ 2 * (n : ℝ) := by
        have hkB : (k : ℝ) ≤ B := by exact_mod_cast hk
        have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) * (B : ℝ) := by nlinarith only [hkB, Nat.cast_nonneg (α := ℝ) k]
        refine (stepHellingerCost_sum_le hk Λ hu0 hu hBu hBD).trans ?_
        have hnn : 0 ≤ 12 * u ^ 2 * (n : ℝ) := by positivity
        nlinarith only [hk2, hnn]
      have h2 : ∑ j : StarDouble n, probExpect (Λ.measure (symState k ρ₀)) (fun y =>
            probExpect (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀))
              (cumHellingerCost j hu0 hu hBu)) ≤
          12 * ((m - k : ℕ) : ℝ) * (B : ℝ) * u ^ 2 * (n : ℝ) := by
        change ∑ j : StarDouble n, ∑ y : Fin mOut, (Λ.measure (symState k ρ₀) y : ℝ) *
          probExpect (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀))
            (cumHellingerCost j hu0 hu hBu) ≤ _
        rw [Finset.sum_comm]
        calc ∑ y : Fin mOut, ∑ j : StarDouble n, (Λ.measure (symState k ρ₀) y : ℝ) *
              probExpect (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀))
                (cumHellingerCost j hu0 hu hBu)
            = ∑ y : Fin mOut, (Λ.measure (symState k ρ₀) y : ℝ) *
              ∑ j : StarDouble n, probExpect (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀))
                (cumHellingerCost j hu0 hu hBu) :=
              Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ y : Fin mOut, (Λ.measure (symState k ρ₀) y : ℝ) *
              (12 * ((m - k : ℕ) : ℝ) * (B : ℝ) * u ^ 2 * (n : ℝ)) :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
                (ih y (fun t => by have := hle ⟨y, t⟩; simp only [AdaptiveBatchProtocol.transcriptCopies] at this; omega))
                (prob_nonneg _ y)
          _ = 12 * ((m - k : ℕ) : ℝ) * (B : ℝ) * u ^ 2 * (n : ℝ) := by
              rw [← Finset.sum_mul, (Λ.measure (symState k ρ₀)).normalized, one_mul]
      have hadd : (k : ℝ) + ((m - k : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.add_sub_of_le hk_le
      calc _ ≤ 12 * (k : ℝ) * (B : ℝ) * u ^ 2 * (n : ℝ) +
            12 * ((m - k : ℕ) : ℝ) * (B : ℝ) * u ^ 2 * (n : ℝ) := add_le_add h1 h2
        _ = 12 * ((k : ℝ) + ((m - k : ℕ) : ℝ)) * (B : ℝ) * u ^ 2 * (n : ℝ) := by ring
        _ = 12 * (m : ℝ) * (B : ℝ) * u ^ 2 * (n : ℝ) := by rw [hadd]

/-- **Hellinger stopping-time nonlinear lower bound (`app_pool_lower.tex` L208–260):**
    For `n ≥ 8` even, `0 < u ≤ 1 / 8`, `B * u^2 ≤ 1 / 32`, `25 * B^2 / D ≤ 1`, and ANY
    `AdaptiveBatchProtocol (HalfFilled n) Out B` using `≤ m` copies on every transcript, if
    disjoint events `names j : Out → Prop` satisfy `Pr_{P_{∅, j}}[names j] ≥ 3 / 5` for every
    `j : StarDouble n`, then:
    `1 / 4 ≤ exp(if B ≤ 1 then 0 else 4 e^9 m B u^4 + 128 m B^3 / D^2) * (64 / n^3 + 76800 m B u^2 / n^2)`. -/
theorem hellinger_stopping_nonlinear {n B m : ℕ} {Out : Type}
    (heven : Even n) (hn : 8 ≤ n)
    (P : AdaptiveBatchProtocol (HalfFilled n) Out B)
    (hle : ∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ m)
    {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 8) (hBu : (B : ℝ) * u ^ 2 ≤ 1 / 32)
    (hBD : 25 * (B : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ≤ 1)
    (names : StarDouble n → Out → Prop) [∀ j, DecidablePred (names j)]
    (hdisj : ∀ out : Out, ∀ j₁ j₂ : StarDouble n, names j₁ out → names j₂ out → j₁ = j₂)
    (hsucc : ∀ j : StarDouble n,
      have hW : ∑ s : StarDouble n, |singleWeight j u s| < 1 := by
        rw [singleWeight_abs_sum j hu0]; linarith
      3 / 5 ≤ probEvent
        (AdaptiveBatchProtocol.transcriptLaw P
          (symSupply (perturbState n (singleWeight j u) hW (card_halfFilled_pos n))))
        (fun τ => names j (AdaptiveBatchProtocol.transcriptOut τ))) :
    (1 / 4 : ℝ) ≤
      Real.exp (if B ≤ 1 then 0 else
        (4 * Real.exp 9) * (m : ℝ) * (B : ℝ) * u ^ 4 +
        128 * (m : ℝ) * (B : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2) *
      (64 / (n : ℝ) ^ 3 + 76800 * (m : ℝ) * (B : ℝ) * u ^ 2 / (n : ℝ) ^ 2) := by
  have : Nonempty (HalfFilled n) := Fintype.card_pos_iff.mp (card_halfFilled_pos n)
  let ρ₀ := MState.uniform (d := HalfFilled n)
  let P0 := AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ₀)
  set D : ℝ := (Fintype.card (HalfFilled n) : ℝ)
  have hW_u : ∀ j : StarDouble n, ∑ s : StarDouble n, |singleWeight j u s| < 1 := fun j => by
    rw [singleWeight_abs_sum j hu0]; linarith
  let ρj : StarDouble n → MState (HalfFilled n) := fun j =>
    perturbState n (singleWeight j u) (hW_u j) (card_halfFilled_pos n)
  have hcum_sum : ∑ j : StarDouble n, probExpect P0 (cumHellingerCost j hu0 hu hBu) ≤
      12 * (m : ℝ) * (B : ℝ) * u ^ 2 * (n : ℝ) :=
    cumHellingerCost_sum_expect_le P hle hu0 hu hBu hBD
  -- Step 3: For each `j`, `Q_j(A_j ∪ C_j) ≥ 1 / 2` via stopped TV `≤ 1 / 10`!
  let Aj : StarDouble n → AdaptiveBatchProtocol.Transcript P → Prop :=
    fun j τ => names j (AdaptiveBatchProtocol.transcriptOut τ)
  let Cj : StarDouble n → AdaptiveBatchProtocol.Transcript P → Prop :=
    fun j τ => 1 / 100 < cumHellingerCost j hu0 hu hBu τ
  have hQ_ge_half : ∀ j : StarDouble n,
      1 / 2 ≤ probEvent (noLinearTranscriptLaw P j hu0 hu hBu) (fun τ => Aj j τ ∨ Cj j τ) := by
    intro j
    let P_st := stopProtocolAtHellinger j hu0 hu hBu (1 / 100) P
    let f_tr := truncTranscript j hu0 hu hBu (1 / 100) (P := P)
    let E_st : AdaptiveBatchProtocol.Transcript P_st → Prop := fun σ =>
      match AdaptiveBatchProtocol.transcriptOut σ with
      | none => True
      | some out => names j out
    have : DecidablePred E_st := fun σ => by
      dsimp only [E_st]
      cases AdaptiveBatchProtocol.transcriptOut σ with
      | none => exact instDecidableTrue
      | some out => exact inferInstance
    have : DecidablePred (fun τ => E_st (f_tr τ)) := fun τ => inferInstance
    have htv : tvDist
        (AdaptiveBatchProtocol.transcriptLaw P_st (symSupply (ρj j)))
        (noLinearTranscriptLaw P_st j hu0 hu hBu) ≤ 1 / 10 := by
      have hh : hellingerSq
          (AdaptiveBatchProtocol.transcriptLaw P_st (symSupply (ρj j)))
          (noLinearTranscriptLaw P_st j hu0 hu hBu) ≤ 1 / 100 :=
        hellingerSq_stopped_le j hu0 hu hBu (1 / 100) (by norm_num) P
      calc tvDist
            (AdaptiveBatchProtocol.transcriptLaw P_st (symSupply (ρj j)))
            (noLinearTranscriptLaw P_st j hu0 hu hBu)
          ≤ Real.sqrt (hellingerSq
              (AdaptiveBatchProtocol.transcriptLaw P_st (symSupply (ρj j)))
              (noLinearTranscriptLaw P_st j hu0 hu hBu)) := tv_hellinger_bound _ _
        _ ≤ Real.sqrt (1 / 100) := Real.sqrt_le_sqrt hh
        _ = 1 / 10 := by rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hpull_P : probEvent (AdaptiveBatchProtocol.transcriptLaw P (symSupply (ρj j))) (fun τ => E_st (f_tr τ)) =
        probEvent (AdaptiveBatchProtocol.transcriptLaw P_st (symSupply (ρj j))) E_st := by
      rw [← probMap_truncTranscript_supply j hu0 hu hBu (symSupply (ρj j)) (1 / 100) P]
      rw [probEvent_eq_expect, probEvent_eq_expect, probExpect_map]
      congr 1; funext τ; by_cases h : E_st (f_tr τ) <;> simp [h, f_tr]
    have hpull_Q : probEvent (noLinearTranscriptLaw P j hu0 hu hBu) (fun τ => E_st (f_tr τ)) =
        probEvent (noLinearTranscriptLaw P_st j hu0 hu hBu) E_st := by
      rw [← probMap_truncTranscript_noLinear j hu0 hu hBu (1 / 100) P]
      rw [probEvent_eq_expect, probEvent_eq_expect, probExpect_map]
      congr 1; funext τ; by_cases h : E_st (f_tr τ) <;> simp [h, f_tr]
    have hsucc_j : 3 / 5 ≤ probEvent
        (AdaptiveBatchProtocol.transcriptLaw P (symSupply (ρj j)))
        (fun τ => names j (AdaptiveBatchProtocol.transcriptOut τ)) := hsucc j
    have hP_st_ge : 3 / 5 ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P_st (symSupply (ρj j))) E_st := by
      rw [← hpull_P]
      refine hsucc_j.trans (probEvent_mono _ fun τ hτ => ?_)
      dsimp only [E_st]
      cases h : AdaptiveBatchProtocol.transcriptOut (f_tr τ) with
      | none => trivial
      | some out =>
          have hout := truncTranscript_out_some j hu0 hu hBu (1 / 100) P τ out h
          rwa [hout] at hτ
    have htv_ev : probEvent (AdaptiveBatchProtocol.transcriptLaw P_st (symSupply (ρj j))) E_st -
        probEvent (noLinearTranscriptLaw P_st j hu0 hu hBu) E_st ≤
        tvDist (AdaptiveBatchProtocol.transcriptLaw P_st (symSupply (ρj j)))
          (noLinearTranscriptLaw P_st j hu0 hu hBu) := by
      exact le_trans (le_abs_self _) (abs_event_diff_le_tvDist
        (AdaptiveBatchProtocol.transcriptLaw P_st (symSupply (ρj j)))
        (noLinearTranscriptLaw P_st j hu0 hu hBu) E_st)
    have hQ_st_ge : 1 / 2 ≤ probEvent (noLinearTranscriptLaw P_st j hu0 hu hBu) E_st := by linarith
    rw [← hpull_Q] at hQ_st_ge
    refine hQ_st_ge.trans (probEvent_mono _ fun τ hτ => ?_)
    dsimp only [E_st] at hτ
    cases h : AdaptiveBatchProtocol.transcriptOut (f_tr τ) with
    | none => exact Or.inr (truncTranscript_out_none_imp_cum_gt j hu0 hu hBu (1 / 100) P τ h)
    | some out =>
        rw [h] at hτ
        have hout := truncTranscript_out_some j hu0 hu hBu (1 / 100) P τ out h
        exact Or.inl (by dsimp only [Aj]; rwa [hout])
  -- Step 4: Cauchy-Schwarz `(1/2)^2 ≤ E_∅[(dQ_j/dP_∅)^2] * P_∅(A_j ∪ C_j)`, summed over all `j`!
  set M_exp : ℝ := Real.exp (if B ≤ 1 then 0 else
    (4 * Real.exp 9) * (m : ℝ) * (B : ℝ) * u ^ 4 +
    128 * (m : ℝ) * (B : ℝ) ^ 3 / D ^ 2)
  have hcs_j : ∀ j : StarDouble n,
      (1 / 4 : ℝ) ≤ M_exp * (probEvent P0 (Aj j) + probEvent P0 (Cj j)) := by
    intro j
    let Qj := noLinearTranscriptLaw P j hu0 hu hBu
    have hQj_ac : ∀ τ, (P0 τ : ℝ) = 0 → (Qj τ : ℝ) = 0 := by
      -- Prove `noLinearTranscriptLaw ≪ transcriptLaw (symSupply ρ₀)` by induction!
      suffices h : ∀ (Q : AdaptiveBatchProtocol (HalfFilled n) Out B) (τ : AdaptiveBatchProtocol.Transcript Q),
          (AdaptiveBatchProtocol.transcriptLaw Q (symSupply ρ₀) τ : ℝ) = 0 →
          (noLinearTranscriptLaw Q j hu0 hu hBu τ : ℝ) = 0 from h P
      intro Q
      induction Q with
      | halt out =>
          intro τ h; rcases τ with ⟨⟩
          have h1 := probDistribution_punit_eq_one
            (AdaptiveBatchProtocol.transcriptLaw (AdaptiveBatchProtocol.halt (B := B) out) (symSupply ρ₀)) PUnit.unit
          exact absurd (h.symm.trans h1) zero_ne_one
      | step k hk mOut hm Λ next ih =>
          rintro ⟨y, t⟩ h
          change (Λ.measure (symState k ρ₀) y : ℝ) *
              (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ₀) t : ℝ) = 0 at h
          change (noLinearStepDist Λ j hu0 hu _ y : ℝ) *
              (noLinearTranscriptLaw (next y) j hu0 hu hBu t : ℝ) = 0
          rcases mul_eq_zero.mp h with hy | ht
          · have hp_eq : (Λ.measure (symState k ρ₀) y : ℝ) = (symState k ρ₀).exp_val (Λ.mats y) :=
              real_inner_comm _ _
            have hnot : ¬ (0 < (symState k ρ₀).exp_val (Λ.mats y)) := by linarith
            have hq0 : (noLinearStepDist Λ j hu0 hu
                ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg u)).trans hBu) y : ℝ) = 0 := by
              change (if hp : 0 < (symState k ρ₀).exp_val (Λ.mats y) then _ else 0) = 0
              rw [dite_eq_right hnot]
            rw [hq0, zero_mul]
          · rw [ih y t ht, mul_zero]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (AdaptiveBatchProtocol.Transcript P))
      (fun τ => Real.sqrt (P0 τ : ℝ) * (if (P0 τ : ℝ) = 0 then 0 else (Qj τ : ℝ) / (P0 τ : ℝ)))
      (fun τ => Real.sqrt (P0 τ : ℝ) * (if Aj j τ ∨ Cj j τ then (1 : ℝ) else 0))
    have hlhs : ∑ τ : AdaptiveBatchProtocol.Transcript P,
        (Real.sqrt (P0 τ : ℝ) * (if (P0 τ : ℝ) = 0 then 0 else (Qj τ : ℝ) / (P0 τ : ℝ))) *
        (Real.sqrt (P0 τ : ℝ) * (if Aj j τ ∨ Cj j τ then (1 : ℝ) else 0)) =
        probEvent Qj (fun τ => Aj j τ ∨ Cj j τ) := by
      rw [probEvent_eq_expect]; unfold probExpect
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h0 : (P0 τ : ℝ) = 0
      · simp [h0, hQj_ac τ h0]
      · simp only [h0, ↓reduceIte]
        calc Real.sqrt (P0 τ : ℝ) * ((Qj τ : ℝ) / (P0 τ : ℝ)) *
              (Real.sqrt (P0 τ : ℝ) * if Aj j τ ∨ Cj j τ then 1 else 0)
            = (Real.sqrt (P0 τ : ℝ) * Real.sqrt (P0 τ : ℝ)) * ((Qj τ : ℝ) / (P0 τ : ℝ)) *
              (if Aj j τ ∨ Cj j τ then 1 else 0) := by ring
          _ = (P0 τ : ℝ) * ((Qj τ : ℝ) / (P0 τ : ℝ)) * (if Aj j τ ∨ Cj j τ then 1 else 0) := by
              rw [Real.mul_self_sqrt (prob_nonneg P0 τ)]
          _ = (Qj τ : ℝ) * (if Aj j τ ∨ Cj j τ then 1 else 0) := by rw [mul_div_cancel₀ _ h0]
    have hfac1 : ∑ τ : AdaptiveBatchProtocol.Transcript P,
        (Real.sqrt (P0 τ : ℝ) * (if (P0 τ : ℝ) = 0 then 0 else (Qj τ : ℝ) / (P0 τ : ℝ))) ^ 2 =
        probExpect P0 (fun τ => if (P0 τ : ℝ) = 0 then 0 else ((Qj τ : ℝ) / (P0 τ : ℝ)) ^ 2) := by
      unfold probExpect
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [mul_pow, Real.sq_sqrt (prob_nonneg P0 τ)]
      by_cases h0 : (P0 τ : ℝ) = 0 <;> simp [h0]
    have hfac2 : ∑ τ : AdaptiveBatchProtocol.Transcript P,
        (Real.sqrt (P0 τ : ℝ) * (if Aj j τ ∨ Cj j τ then (1 : ℝ) else 0)) ^ 2 =
        probEvent P0 (fun τ => Aj j τ ∨ Cj j τ) := by
      rw [probEvent_eq_expect]; unfold probExpect
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [mul_pow, Real.sq_sqrt (prob_nonneg P0 τ)]
      by_cases h : Aj j τ ∨ Cj j τ <;> simp [h]
    rw [hlhs, hfac1, hfac2] at hcs
    have hmom := noLinear_second_moment_le P hle j hu0 hu hBu hBD
    have hunion := probEvent_union_le P0 (Aj j) (Cj j)
    have hge := hQ_ge_half j
    have h14 : (1 / 4 : ℝ) ≤ (probEvent Qj (fun τ => Aj j τ ∨ Cj j τ)) ^ 2 := by nlinarith
    calc (1 / 4 : ℝ) ≤ (probEvent Qj (fun τ => Aj j τ ∨ Cj j τ)) ^ 2 := h14
      _ ≤ probExpect P0 (fun τ => if (P0 τ : ℝ) = 0 then 0 else ((Qj τ : ℝ) / (P0 τ : ℝ)) ^ 2) *
          probEvent P0 (fun τ => Aj j τ ∨ Cj j τ) := hcs
      _ ≤ M_exp * (probEvent P0 (Aj j) + probEvent P0 (Cj j)) :=
          mul_le_mul hmom hunion (probEvent_nonneg _ _) (Real.exp_pos _).le
  -- Step 5: Sum `hcs_j` over all `j : StarDouble n` (`card ≥ n^3 / 64`)!
  have hsum_A : ∑ j : StarDouble n, probEvent P0 (Aj j) ≤ 1 := by
    simp_rw [probEvent_eq_expect]
    unfold probExpect
    rw [Finset.sum_comm]
    calc ∑ τ : AdaptiveBatchProtocol.Transcript P, ∑ j : StarDouble n,
          (P0 τ : ℝ) * (if Aj j τ then 1 else 0)
        = ∑ τ : AdaptiveBatchProtocol.Transcript P, (P0 τ : ℝ) *
          ∑ j : StarDouble n, if Aj j τ then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun τ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ τ : AdaptiveBatchProtocol.Transcript P, (P0 τ : ℝ) * 1 := by
          refine Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg P0 τ)
          by_cases hex : ∃ j : StarDouble n, Aj j τ
          · rcases hex with ⟨j₀, hj₀⟩
            rw [Finset.sum_eq_single j₀]
            · simp [hj₀]
            · intro j _ hne; simp [show ¬ Aj j τ from fun hj => hne (hdisj _ j j₀ hj hj₀)]
            · simp
          · push Not at hex
            have h0 : ∑ j : StarDouble n, (if Aj j τ then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun j _ => by simp [hex j]
            rw [h0]; norm_num
      _ = 1 := by simp [P0.normalized]
  have hsum_C : ∑ j : StarDouble n, probEvent P0 (Cj j) ≤ 1200 * (m : ℝ) * (B : ℝ) * u ^ 2 * (n : ℝ) := by
    have hmk : ∀ j : StarDouble n,
        probEvent P0 (Cj j) ≤ 100 * probExpect P0 (cumHellingerCost j hu0 hu hBu) := by
      intro j
      have hcum_nn : ∀ τ : AdaptiveBatchProtocol.Transcript P, 0 ≤ cumHellingerCost j hu0 hu hBu τ :=
        fun τ => cumHellingerCost_nonneg j hu0 hu hBu τ
      have h := markov_nonneg_lt P0 hcum_nn (by norm_num : (0 : ℝ) < 1 / 100)
      linarith [show probExpect P0 (cumHellingerCost j hu0 hu hBu) / (1 / 100 : ℝ) =
        100 * probExpect P0 (cumHellingerCost j hu0 hu hBu) by ring]
    calc ∑ j : StarDouble n, probEvent P0 (Cj j)
        ≤ ∑ j : StarDouble n, 100 * probExpect P0 (cumHellingerCost j hu0 hu hBu) :=
          Finset.sum_le_sum fun j _ => hmk j
      _ = 100 * ∑ j : StarDouble n, probExpect P0 (cumHellingerCost j hu0 hu hBu) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 100 * (12 * (m : ℝ) * (B : ℝ) * u ^ 2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hcum_sum (by norm_num)
      _ = 1200 * (m : ℝ) * (B : ℝ) * u ^ 2 * (n : ℝ) := by ring
  have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset (StarDouble n))) fun j _ => hcs_j j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum_all
  have hr_ge : (n : ℝ) ^ 3 / 64 ≤ (Fintype.card (StarDouble n) : ℝ) := (card_starDouble_bounds heven hn).2.1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (n : ℝ) ^ 3 / 64 * (1 / 4 : ℝ) ≤ M_exp * (1 + 1200 * (m : ℝ) * (B : ℝ) * u ^ 2 * (n : ℝ)) := by
    calc (n : ℝ) ^ 3 / 64 * (1 / 4 : ℝ)
        ≤ (Fintype.card (StarDouble n) : ℝ) * (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hr_ge (by norm_num)
      _ ≤ M_exp * ((∑ j : StarDouble n, probEvent P0 (Aj j)) + ∑ j : StarDouble n, probEvent P0 (Cj j)) :=
          hsum_all
      _ ≤ M_exp * (1 + 1200 * (m : ℝ) * (B : ℝ) * u ^ 2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum_A hsum_C) (Real.exp_pos _).le
  have hdiv := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3 / 64)
  have hlhs_eq : (n : ℝ) ^ 3 / 64 * (1 / 4 : ℝ) / ((n : ℝ) ^ 3 / 64) = 1 / 4 := by
    field_simp [hn_pos.ne']
  have hrhs_eq : M_exp * (1 + 1200 * (m : ℝ) * (B : ℝ) * u ^ 2 * (n : ℝ)) / ((n : ℝ) ^ 3 / 64) =
      M_exp * (64 / (n : ℝ) ^ 3 + 76800 * (m : ℝ) * (B : ℝ) * u ^ 2 / (n : ℝ) ^ 2) := by
    field_simp [hn_pos.ne']; ring
  rw [hlhs_eq, hrhs_eq] at hdiv
  exact hdiv

end HellingerStopping

end WUP.FermionicPool



