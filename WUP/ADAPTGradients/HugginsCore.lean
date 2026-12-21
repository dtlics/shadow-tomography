import WUP.Foundations
import WUP.ADAPTGradients.OperationalPropL2

/-!
# Coherent Gradient Core: Non-Commuting Pairing Moments, GAW Difference & Fourier PE
(`WUP.ADAPTGradients.HugginsCore`)

Self-contained analytical and spectral core for proving `OperationalCoherentGradSpec`
(`[Huggins22, SI Thm. 2 & Thm. 6]`, `[GAW19, Thm. 23]`) completely from scratch:

1. **Symmetric Grid & Non-Commuting Pairing Moment Bound (`noncomm_grid_even_moment_le`):**
   On the symmetric `M`-dimensional grid `G_N^M` with points
   `hugginsGridPt N a = (a - (N - 1)/2) / N ∈ [-1/2, 1/2]`, every odd-multiplicity tuple in the
   non-commutative expansion of `(∑_j x_j G_j)^{2m}` vanishes by `a ↦ N - 1 - a`, while every
   even-multiplicity tuple is covered inductively by `(2m - 1)!!` pairings, yielding
   `N^{-M} ∑_{x ∈ G_N^M} ⟨ψ| (∑_j x_j G_j)^{2m} |ψ⟩ ≤ (2m - 1)!! * (‖μ‖_2 / 2)^{2m}`
   with zero commutation assumptions on `G`.

2. **GAW High-Order Central-Difference Weights (`gawWeight`, `gawWeight_moment_eq`):**
   Explicit weights `a_r = (-1)^{r-1} 2 (m!)^2 / ((m-r)! (m+r)! r)` (`1 ≤ r ≤ m`),
   proved via degree-`< m` polynomial Lagrange interpolation on `{1^2, ..., m^2}` evaluated at `0`
   to satisfy `∑_r a_r r^{2k+1} = δ_{k, 0}` for all `0 ≤ k < m`, together with `|a_r| ≤ 2 / r`,
   `1 ≤ ∑ |a_r| ≤ 2 m`.

3. **Spectral Sine-Taylor Remainder & Grid-Averaged `L1` Phase Error (`gaw_grid_L1_error_le`):**
   Diagonalizing `A(x) = ∑_j x_j G_j`, applying the elementary `(2m + 1)`-order Maclaurin bound
   for `Real.sin`, and pairing Cauchy–Schwarz over `(x, k)` with `noncomm_grid_even_moment_le`
   at orders `m` and `m + 1` (with `s = 1 / (2 m ‖μ‖_2)` cancelling `m^{2m}` and `(2m+1)!!/(2m+1)!`
   algebraically without Stirling) yields
   `N^{-M} ∑_x |gawPhaseVal G ψ m s x - ⟨ψ| A(x) |ψ⟩| ≤ ‖μ‖_2 / 2^{4m}`.

4. **Product Inverse QFT, Generalized Fejér Tail & Single-Run Spec (`huggins_single_run_spec`):**
   Proves unitarity of `hugginsInvQFT M N`, exact preparation of `hugginsUniformKet M N` from `|0⟩`,
   the exact product-Fejér measurement law of the ideal linear-phase state, the `≤ 1 / 32` single-
   coordinate Fejér tail at radius `32 / N`, the `≤ 1 / 32` `L2` phase-state perturbation bound,
   and `huggins_single_run_spec`: single-run per-coordinate failure `≤ 1 / 16` (leaving `1 / 16`
   headroom for `cleanSimUnitary` so `HugginsCoherentGrad` lands cleanly at `≤ 1 / 8` for
   `lem_median_amp`) with `t_eff * gawWeightSum m / s ≤ 50176 * (‖μ‖_2 / ε) * (paperLog X)^2`.
-/

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: Symmetric Grid & Non-Commuting Pairing Moment Bound -/

section NoncommPairingMoments

/-- Symmetric `N`-point grid coordinate `(-(N - 1) / (2 N) + a / N) ∈ [-1/2, 1/2]`. -/
def hugginsGridPt (N : ℕ) (a : Fin N) : ℝ :=
  ((a.val : ℝ) - ((N : ℝ) - 1) / 2) / (N : ℝ)

/-- Hermitian linear combination `A(x) = ∑_j x_j G_j` at grid point `x : Fin M → Fin N`. -/
def hugginsGridOp {n M N : ℕ} (G : Fin M → HermitianMat (QubitVec n) ℂ)
    (x : Fin M → Fin N) : HermitianMat (QubitVec n) ℂ :=
  ∑ j : Fin M, hugginsGridPt N (x j) • G j

lemma hugginsGridOp_mat {n M N : ℕ} (G : Fin M → HermitianMat (QubitVec n) ℂ)
    (x : Fin M → Fin N) :
    (hugginsGridOp G x).mat =
      ∑ j : Fin M, ((hugginsGridPt N (x j) : ℝ) : ℂ) • (G j).mat := by
  unfold hugginsGridOp
  have hsum : ∀ (S : Finset (Fin M)) (f : Fin M → HermitianMat (QubitVec n) ℂ),
      (∑ j ∈ S, f j).mat = ∑ j ∈ S, (f j).mat := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (f a).mat + (∑ j ∈ s, f j).mat = _
        rw [ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => rfl

lemma hugginsGridOp_exp_val {n M N : ℕ} (G : Fin M → HermitianMat (QubitVec n) ℂ)
    (x : Fin M → Fin N) (ψ : Ket (QubitVec n)) :
    (MState.pure ψ).exp_val (hugginsGridOp G x) =
      ∑ j : Fin M, hugginsGridPt N (x j) * (MState.pure ψ).exp_val (G j) := by
  rw [pure_exp_val_eq_vecInner_re, hugginsGridOp_mat]
  have hmul : (∑ j : Fin M, ((hugginsGridPt N (x j) : ℝ) : ℂ) • (G j).mat) *ᵥ ψ.vec =
      ∑ j : Fin M, ((hugginsGridPt N (x j) : ℝ) : ℂ) • ((G j).mat *ᵥ ψ.vec) := by
    funext y
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => by ring
  rw [hmul]
  have hinner : vecInner ψ.vec
      (∑ j : Fin M, ((hugginsGridPt N (x j) : ℝ) : ℂ) • ((G j).mat *ᵥ ψ.vec)) =
      ∑ j : Fin M, ((hugginsGridPt N (x j) : ℝ) : ℂ) * vecInner ψ.vec ((G j).mat *ᵥ ψ.vec) := by
    simp only [vecInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => by ring
  rw [hinner, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pure_exp_val_eq_vecInner_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma abs_hugginsGridPt_le_half {N : ℕ} (hN : 1 ≤ N) (a : Fin N) :
    |hugginsGridPt N a| ≤ 1 / 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha0 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
  have ha1 : (a.val : ℝ) ≤ (N : ℝ) - 1 := by
    have hlt : a.val + 1 ≤ N := a.isLt
    have hlt' : (a.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hlt
    linarith
  unfold hugginsGridPt
  rw [abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos, abs_le]
  constructor <;> linarith

lemma hugginsGridPt_rev {N : ℕ} (hN : 1 ≤ N) (a : Fin N) :
    hugginsGridPt N ⟨N - 1 - a.val, by omega⟩ = -hugginsGridPt N a := by
  have ha : a.val ≤ N - 1 := by omega
  have hcast : ((N - 1 - a.val : ℕ) : ℝ) = (N : ℝ) - 1 - (a.val : ℝ) := by
    rw [Nat.cast_sub ha, Nat.cast_sub hN, Nat.cast_one]
  unfold hugginsGridPt
  rw [hcast]
  ring

lemma sum_hugginsGridPt_pow_odd {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : Odd k) :
    ∑ a : Fin N, (hugginsGridPt N a) ^ k = 0 := by
  let rev : Fin N ≃ Fin N :=
    { toFun := fun a => ⟨N - 1 - a.val, by omega⟩
      invFun := fun a => ⟨N - 1 - a.val, by omega⟩
      left_inv := fun a => Fin.ext (by dsimp; omega)
      right_inv := fun a => Fin.ext (by dsimp; omega) }
  have hsum : ∑ a : Fin N, (hugginsGridPt N a) ^ k =
      ∑ a : Fin N, (hugginsGridPt N (rev a)) ^ k :=
    (Equiv.sum_comp rev (fun a => (hugginsGridPt N a) ^ k)).symm
  have hneg : ∑ a : Fin N, (hugginsGridPt N (rev a)) ^ k =
      -∑ a : Fin N, (hugginsGridPt N a) ^ k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (hugginsGridPt N ⟨N - 1 - a.val, by omega⟩) ^ k = _
    rw [hugginsGridPt_rev hN a, hk.neg_pow]
  linarith

lemma inv_mul_sum_hugginsGridPt_pow_even {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : Even k) :
    0 ≤ (N : ℝ)⁻¹ * ∑ a : Fin N, (hugginsGridPt N a) ^ k ∧
    (N : ℝ)⁻¹ * ∑ a : Fin N, (hugginsGridPt N a) ^ k ≤ (1 / 2 : ℝ) ^ k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases hk with ⟨m, rfl⟩
  have h2m : m + m = 2 * m := by omega
  rw [h2m]
  have hterm_nn : ∀ a : Fin N, 0 ≤ (hugginsGridPt N a) ^ (2 * m) := fun a => by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have hterm_le : ∀ a : Fin N, (hugginsGridPt N a) ^ (2 * m) ≤ (1 / 2 : ℝ) ^ (2 * m) := fun a => by
    rw [pow_mul, pow_mul]
    have hsq : (hugginsGridPt N a) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_hugginsGridPt_le_half hN a) 2
    exact pow_le_pow_left₀ (sq_nonneg _) hsq m
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun a _ => hterm_nn a)
  · have hsum_le : ∑ a : Fin N, (hugginsGridPt N a) ^ (2 * m) ≤ (N : ℝ) * (1 / 2 : ℝ) ^ (2 * m) := by
      calc ∑ a : Fin N, (hugginsGridPt N a) ^ (2 * m)
          ≤ ∑ _a : Fin N, (1 / 2 : ℝ) ^ (2 * m) := Finset.sum_le_sum fun a _ => hterm_le a
        _ = (N : ℝ) * (1 / 2 : ℝ) ^ (2 * m) := by simp
    calc (N : ℝ)⁻¹ * ∑ a : Fin N, (hugginsGridPt N a) ^ (2 * m)
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (1 / 2 : ℝ) ^ (2 * m)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)
      _ = (1 / 2 : ℝ) ^ (2 * m) := by field_simp [hNpos.ne']

/-- Non-commutative ordered product of a `Fin k`-indexed tuple of matrices. -/
def matTupleProd {d : Type} [Fintype d] [DecidableEq d] :
    ∀ {k : ℕ}, (Fin k → Matrix d d ℂ) → Matrix d d ℂ
  | 0, _ => 1
  | _ + 1, A => A 0 * matTupleProd (fun t => A t.succ)

lemma norm_matTupleProd_le {d : Type} [Fintype d] [DecidableEq d] [Nonempty d] :
    ∀ {k : ℕ} (A : Fin k → Matrix d d ℂ),
      ‖matTupleProd A‖ ≤ ∏ t : Fin k, ‖A t‖
  | 0, _ => by
      simp only [matTupleProd, Finset.univ_eq_empty, Finset.prod_empty]
      have h1 : ‖(1 : Matrix d d ℂ)‖ = 1 := by
        rw [show (1 : Matrix d d ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) from
          Matrix.diagonal_one.symm, Matrix.l2_opNorm_diagonal, Pi.norm_def]
        simp [Finset.sup_const Finset.univ_nonempty]
      exact h1.le
  | k + 1, A => by
      rw [matTupleProd, Fin.prod_univ_succ]
      have hmul : ‖A 0 * matTupleProd (fun t => A t.succ)‖ ≤
          ‖A 0‖ * ‖matTupleProd (fun t => A t.succ)‖ := Matrix.l2_opNorm_mul _ _
      exact hmul.trans (mul_le_mul_of_nonneg_left (norm_matTupleProd_le (fun t => A t.succ))
        (norm_nonneg _))

lemma sum_smul_pow_eq_sum_matTupleProd {d : Type} [Fintype d] [DecidableEq d] {M : ℕ}
    (c : Fin M → ℝ) (B : Fin M → Matrix d d ℂ) :
    ∀ k : ℕ,
      (∑ j : Fin M, ((c j : ℝ) : ℂ) • B j) ^ k =
        ∑ f : Fin k → Fin M,
          (((∏ t : Fin k, c (f t) : ℝ) : ℂ)) • matTupleProd (fun t => B (f t))
  | 0 => by
      simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, Complex.ofReal_one,
        matTupleProd, one_smul]
      symm
      rw [Finset.sum_eq_single (fun i : Fin 0 => Fin.elim0 i)]
      · intro f _ hf; exfalso; apply hf; funext i; exact Fin.elim0 i
      · intro h; exfalso; exact h (Finset.mem_univ _)
  | k + 1 => by
      rw [pow_succ', sum_smul_pow_eq_sum_matTupleProd c B k, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      let e : (Fin M × (Fin k → Fin M)) ≃ (Fin (k + 1) → Fin M) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, fun t => f t.succ)
          left_inv := fun ⟨a, g⟩ => by ext <;> simp
          right_inv := fun f => by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp }
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun ⟨a, g⟩ _ => ?_
      have hprod : ∏ t : Fin (k + 1), c (e (a, g) t) = c a * ∏ t : Fin k, c (g t) := by
        rw [Fin.prod_univ_succ]; simp [e]
      have hmat : matTupleProd (fun t => B (e (a, g) t)) =
          B a * matTupleProd (fun t => B (g t)) := by
        simp [matTupleProd, e]
      rw [hprod, hmat, Complex.ofReal_mul]

/-- Odd double factorial `oddDoubleFact m = (2m - 1)!!` (`1, 1, 3, 15, ...`). -/
def oddDoubleFact : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 1) * oddDoubleFact m

lemma oddDoubleFact_pos : ∀ m : ℕ, 0 < oddDoubleFact m
  | 0 => by simp [oddDoubleFact]
  | m + 1 => by
      rw [oddDoubleFact]
      exact Nat.mul_pos (by omega) (oddDoubleFact_pos m)

lemma oddDoubleFact_le_succ (m : ℕ) : oddDoubleFact m ≤ oddDoubleFact (m + 1) := by
  rw [oddDoubleFact]
  exact Nat.le_mul_of_pos_left _ (by omega)

lemma oddDoubleFact_mul_two_pow_mul_fact : ∀ m : ℕ,
    oddDoubleFact (m + 1) * 2 ^ m * Nat.factorial m = Nat.factorial (2 * m + 1)
  | 0 => by simp [oddDoubleFact]
  | m + 1 => by
      have ih := oddDoubleFact_mul_two_pow_mul_fact m
      have hfact : Nat.factorial (2 * (m + 1) + 1) =
          (2 * m + 3) * (2 * m + 2) * Nat.factorial (2 * m + 1) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, Nat.factorial_succ,
          show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ]
        ring
      rw [hfact, ← ih, oddDoubleFact, pow_succ, Nat.factorial_succ]
      ring

/-- Even-multiplicity predicate on index tuples `f : Fin k → Fin M`. -/
def EvenMult {k M : ℕ} (f : Fin k → Fin M) : Prop :=
  ∀ a : Fin M, Even (Finset.univ.filter (fun t : Fin k => f t = a)).card

instance {k M : ℕ} : DecidablePred (EvenMult (k := k) (M := M)) :=
  fun _ => inferInstanceAs (Decidable (∀ _ : Fin M, _))

/-- Remove index `t₁` from `u ≠ t₁` in `Fin (2 * m + 1)`, yielding `Fin (2 * m)`. -/
private def remIdx {m : ℕ} (t₁ u : Fin (2 * m + 1)) (h : u ≠ t₁) : Fin (2 * m) :=
  if hlt : u.val < t₁.val then ⟨u.val, by omega⟩
  else ⟨u.val - 1, by
    have hne : u.val ≠ t₁.val := fun hv => h (Fin.ext hv)
    omega⟩

private lemma remIdx_succAbove {m : ℕ} (t₁ : Fin (2 * m + 1)) (s : Fin (2 * m))
    (h : t₁.succAbove s ≠ t₁) : remIdx t₁ (t₁.succAbove s) h = s := by
  unfold remIdx
  by_cases hlt : s.castSucc < t₁
  · have hval : (t₁.succAbove s).val = s.val := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
    have hlt' : (t₁.succAbove s).val < t₁.val := by
      rw [hval]; exact hlt
    rw [dite_eq_left hlt']
    exact Fin.ext hval
  · have hle : t₁ ≤ s.castSucc := not_lt.mp hlt
    have hval : (t₁.succAbove s).val = s.val + 1 := by
      rw [Fin.succAbove_of_le_castSucc _ _ hle]; rfl
    have hnotlt : ¬ (t₁.succAbove s).val < t₁.val := by
      rw [hval]
      have hle' : t₁.val ≤ s.val := hle
      omega
    rw [dite_eq_right hnotlt]
    exact Fin.ext (by dsimp; rw [hval]; omega)

/-- Inserting a matched pair `a` at positions `0` and `t₁.succ` into a tuple `g : Fin (2m) → Fin M`. -/
private def insPair {m M : ℕ} (t₁ : Fin (2 * m + 1)) (a : Fin M)
    (g : Fin (2 * m) → Fin M) : Fin (2 * m + 2) → Fin M :=
  Fin.cases a (fun u =>
    if h : u = t₁ then a
    else g (remIdx t₁ u h))

private lemma insPair_zero {m M : ℕ} (t₁ : Fin (2 * m + 1)) (a : Fin M)
    (g : Fin (2 * m) → Fin M) : insPair t₁ a g 0 = a := by
  simp [insPair]

private lemma insPair_succ_eq {m M : ℕ} (t₁ : Fin (2 * m + 1)) (a : Fin M)
    (g : Fin (2 * m) → Fin M) : insPair t₁ a g t₁.succ = a := by
  simp [insPair]

private lemma insPair_succ_succAbove {m M : ℕ} (t₁ : Fin (2 * m + 1)) (a : Fin M)
    (g : Fin (2 * m) → Fin M) (s : Fin (2 * m)) :
    insPair t₁ a g (t₁.succAbove s).succ = g s := by
  have hne : t₁.succAbove s ≠ t₁ := Fin.succAbove_ne t₁ s
  simp only [insPair, Fin.cases_succ, hne, ↓reduceDIte]
  rw [remIdx_succAbove]

private lemma prod_insPair {m M : ℕ} (μ : Fin M → ℝ) (t₁ : Fin (2 * m + 1)) (a : Fin M)
    (g : Fin (2 * m) → Fin M) :
    ∏ t : Fin (2 * m + 2), μ (insPair t₁ a g t) =
      (μ a) ^ 2 * ∏ s : Fin (2 * m), μ (g s) := by
  rw [Fin.prod_univ_succ, insPair_zero]
  rw [Fin.prod_univ_succAbove _ t₁, insPair_succ_eq]
  simp_rw [insPair_succ_succAbove]
  ring

private lemma exists_insPair_of_evenMult {m M : ℕ} (f : Fin (2 * m + 2) → Fin M)
    (hf : EvenMult f) :
    ∃ (t₁ : Fin (2 * m + 1)) (a : Fin M) (g : Fin (2 * m) → Fin M),
      EvenMult g ∧ f = insPair t₁ a g := by
  let a : Fin M := f 0
  let S := Finset.univ.filter (fun t : Fin (2 * m + 2) => f t = a)
  have h0_mem : (0 : Fin (2 * m + 2)) ∈ S := by simp [S, a]
  have hcard_pos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, h0_mem⟩
  have hcard_even : Even S.card := hf a
  have hcard_ge2 : 2 ≤ S.card := by
    rcases hcard_even with ⟨r, hr⟩
    omega
  have hother : (S.erase 0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem h0_mem]
    omega
  rcases hother with ⟨t, ht⟩
  have ht_ne0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
  have ht_eq : f t = a := (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2
  let t₁ : Fin (2 * m + 1) := t.pred ht_ne0
  have ht_succ : t₁.succ = t := Fin.succ_pred t ht_ne0
  let g : Fin (2 * m) → Fin M := fun s => f (t₁.succAbove s).succ
  have hf_eq : f = insPair t₁ a g := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rw [insPair_zero]
    · intro u
      by_cases hu : u = t₁
      · subst hu; rw [insPair_succ_eq, ht_succ, ht_eq]
      · obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hu
        subst hs
        rw [insPair_succ_succAbove]
  have hg_even : EvenMult g := by
    intro b
    let Ff := Finset.univ.filter (fun i : Fin (2 * m + 2) => f i = b)
    let Fg := Finset.univ.filter (fun s : Fin (2 * m) => g s = b)
    let emb : Fin (2 * m) ↪ Fin (2 * m + 2) :=
      ⟨fun s => (t₁.succAbove s).succ, fun s₁ s₂ h =>
        Fin.succAbove_right_injective (Fin.succ_injective _ h)⟩
    have hmap_card : (Fg.map emb).card = Fg.card := Finset.card_map emb
    have hdisj : Disjoint (Fg.map emb) ({0, t₁.succ} : Finset (Fin (2 * m + 2))) := by
      rw [Finset.disjoint_right]
      intro i hi hmem
      rcases Finset.mem_map.mp hmem with ⟨s, _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h0 | h1
      · change (t₁.succAbove s).succ = 0 at h0
        exact Fin.succ_ne_zero _ h0
      · change (t₁.succAbove s).succ = t₁.succ at h1
        exact Fin.succAbove_ne t₁ s (Fin.succ_injective _ h1)
    by_cases hba : b = a
    · subst hba
      have hunion : Ff = Fg.map emb ∪ {0, t₁.succ} := by
        ext i
        simp only [Ff, Fg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hi
          refine Fin.cases ?_ ?_ i hi
          · intro _; right; left; rfl
          · intro u hu
            by_cases hut : u = t₁
            · right; right; rw [hut]
            · obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hut
              left; exact ⟨s, by dsimp only [g]; rwa [hs], by change (t₁.succAbove s).succ = u.succ; rw [hs]⟩
        · rintro (⟨s, hs, rfl⟩ | rfl | rfl)
          · exact hs
          · rfl
          · rw [ht_succ]; exact ht_eq
      have hpair_card : ({0, t₁.succ} : Finset (Fin (2 * m + 2))).card = 2 :=
        Finset.card_pair (Fin.succ_ne_zero _).symm
      have hcard : Ff.card = Fg.card + 2 := by
        rw [hunion, Finset.card_union_of_disjoint hdisj, hmap_card, hpair_card]
      have hfe : Even Ff.card := hf a
      rcases hfe with ⟨r, hr⟩
      have hfg_eq : Fg.card = (r - 1) + (r - 1) := by omega
      exact ⟨r - 1, hfg_eq⟩
    · have hsub : Ff = Fg.map emb := by
        ext i
        simp only [Ff, Fg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hi
          refine Fin.cases ?_ ?_ i hi
          · intro h0; exact absurd h0.symm hba
          · intro u hu
            by_cases hut : u = t₁
            · subst hut; rw [ht_succ, ht_eq] at hu; exact absurd hu.symm hba
            · obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hut
              exact ⟨s, by dsimp only [g]; rwa [hs], by change (t₁.succAbove s).succ = u.succ; rw [hs]⟩
        · rintro ⟨s, hs, rfl⟩; exact hs
      rw [← hmap_card, ← hsub]
      exact hf b
  exact ⟨t₁, a, g, hg_even, hf_eq⟩

lemma sum_evenMult_prod_le {M : ℕ} (μ : Fin M → ℝ) (hμ : ∀ j : Fin M, 0 ≤ μ j) :
    ∀ m : ℕ,
      ∑ f ∈ Finset.univ.filter (EvenMult (k := 2 * m) (M := M)),
        (∏ t : Fin (2 * m), μ (f t)) ≤
      (oddDoubleFact m : ℝ) * (∑ j : Fin M, (μ j) ^ 2) ^ m
  | 0 => by
      simp only [Nat.mul_zero, Finset.univ_eq_empty, Finset.prod_empty, oddDoubleFact,
        Nat.cast_one, pow_zero, mul_one]
      have hcard : (Finset.univ.filter (EvenMult (k := 0) (M := M))).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun f _ g _ => ?_
        funext i; exact Fin.elim0 i
      have hsum : ∑ _f ∈ Finset.univ.filter (EvenMult (k := 0) (M := M)), (1 : ℝ) =
          ((Finset.univ.filter (EvenMult (k := 0) (M := M))).card : ℝ) := by simp
      rw [hsum]
      exact_mod_cast hcard
  | m + 1 => by
      have ih := sum_evenMult_prod_le μ hμ m
      let E_next := Finset.univ.filter (EvenMult (k := 2 * (m + 1)) (M := M))
      let E_prev := Finset.univ.filter (EvenMult (k := 2 * m) (M := M))
      let S : Finset (Fin (2 * m + 1) × Fin M × (Fin (2 * m) → Fin M)) :=
        Finset.univ ×ˢ (Finset.univ ×ˢ E_prev)
      let φ : (Fin (2 * m + 1) × Fin M × (Fin (2 * m) → Fin M)) → (Fin (2 * (m + 1)) → Fin M) :=
        fun p => insPair p.1 p.2.1 p.2.2
      have hsub : E_next ⊆ S.image φ := by
        intro f hf
        have hfe : EvenMult f := (Finset.mem_filter.mp hf).2
        rcases exists_insPair_of_evenMult f hfe with ⟨t₁, a, g, hg, rfl⟩
        exact Finset.mem_image.mpr ⟨(t₁, a, g),
          Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩⟩,
          rfl⟩
      have hnn : ∀ f : Fin (2 * (m + 1)) → Fin M, 0 ≤ ∏ t : Fin (2 * (m + 1)), μ (f t) :=
        fun f => Finset.prod_nonneg fun t _ => hμ (f t)
      have hle1 : ∑ f ∈ E_next, (∏ t : Fin (2 * (m + 1)), μ (f t)) ≤
          ∑ f ∈ S.image φ, (∏ t : Fin (2 * (m + 1)), μ (f t)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ => hnn f
      have hle2 : ∑ f ∈ S.image φ, (∏ t : Fin (2 * (m + 1)), μ (f t)) ≤
          ∑ p ∈ S, (∏ t : Fin (2 * (m + 1)), μ (φ p t)) :=
        Finset.sum_image_le_of_nonneg fun f _ => hnn f
      have hsumS : ∑ p ∈ S, (∏ t : Fin (2 * (m + 1)), μ (φ p t)) =
          ((2 * m + 1 : ℕ) : ℝ) * (∑ j : Fin M, (μ j) ^ 2) *
            (∑ g ∈ E_prev, ∏ s : Fin (2 * m), μ (g s)) := by
        dsimp only [S, φ]
        rw [Finset.sum_product, Finset.sum_congr rfl (fun t₁ _ => Finset.sum_product _ _ _)]
        have hterm : ∀ (t₁ : Fin (2 * m + 1)) (a : Fin M) (g : Fin (2 * m) → Fin M),
            ∏ t : Fin (2 * (m + 1)), μ (insPair t₁ a g t) =
              (μ a) ^ 2 * ∏ s : Fin (2 * m), μ (g s) := fun t₁ a g => prod_insPair μ t₁ a g
        simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      have hsq_nn : 0 ≤ ∑ j : Fin M, (μ j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      have hcoeff_nn : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) * (∑ j : Fin M, (μ j) ^ 2) := by positivity
      calc ∑ f ∈ E_next, (∏ t : Fin (2 * (m + 1)), μ (f t))
          ≤ ∑ p ∈ S, (∏ t : Fin (2 * (m + 1)), μ (φ p t)) := hle1.trans hle2
        _ = ((2 * m + 1 : ℕ) : ℝ) * (∑ j : Fin M, (μ j) ^ 2) *
              (∑ g ∈ E_prev, ∏ s : Fin (2 * m), μ (g s)) := hsumS
        _ ≤ ((2 * m + 1 : ℕ) : ℝ) * (∑ j : Fin M, (μ j) ^ 2) *
              ((oddDoubleFact m : ℝ) * (∑ j : Fin M, (μ j) ^ 2) ^ m) :=
            mul_le_mul_of_nonneg_left ih hcoeff_nn
        _ = (oddDoubleFact (m + 1) : ℝ) * (∑ j : Fin M, (μ j) ^ 2) ^ (m + 1) := by
            rw [oddDoubleFact, Nat.cast_mul, pow_succ]; ring

/-- Monotone product bound on nonnegative real functions over a `Finset`. -/
private lemma prod_le_prod_nonneg {ι : Type} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self _ _)).trans (hfg a (Finset.mem_insert_self _ _)))

/-- Helper: expectation of a grid-point product over `x : Fin M → Fin N` factors coordinatewise. -/
private lemma avg_grid_prod_eq {M N k : ℕ} (f : Fin k → Fin M) :
    ((N : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Fin N, (∏ t : Fin k, hugginsGridPt N (x (f t))) =
      ∏ a : Fin M, ((N : ℝ)⁻¹ *
        ∑ u : Fin N, (hugginsGridPt N u) ^ (Finset.univ.filter (fun t : Fin k => f t = a)).card) := by
  have hgroup : ∀ x : Fin M → Fin N,
      ∏ t : Fin k, hugginsGridPt N (x (f t)) =
        ∏ a : Fin M, (hugginsGridPt N (x a)) ^
          (Finset.univ.filter (fun t : Fin k => f t = a)).card := by
    intro x
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hcongr : ∏ t ∈ Finset.univ.filter (fun t : Fin k => f t = a),
        hugginsGridPt N (x (f t)) =
        ∏ _t ∈ Finset.univ.filter (fun t : Fin k => f t = a), hugginsGridPt N (x a) :=
      Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
    rw [hcongr, Finset.prod_const]
  simp_rw [hgroup]
  have hfact : ∑ x : Fin M → Fin N, ∏ a : Fin M,
      (hugginsGridPt N (x a)) ^ (Finset.univ.filter (fun t : Fin k => f t = a)).card =
      ∏ a : Fin M, ∑ u : Fin N,
        (hugginsGridPt N u) ^ (Finset.univ.filter (fun t : Fin k => f t = a)).card :=
    (Fintype.prod_sum (fun a u =>
      (hugginsGridPt N u) ^ (Finset.univ.filter (fun t : Fin k => f t = a)).card)).symm
  rw [hfact, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_pow]

/-- **Non-commuting pairing moment bound (`[Huggins22, SI Lem. 1]`):**
    On the symmetric `M`-dimensional grid `G_N^M`, for ANY Hermitian observables `G_j` with
    `‖(G j).mat‖ ≤ μ j` (no commutation assumed) and ANY pure state `ψ`:
    `N^{-M} ∑_{x ∈ G_N^M} ⟨ψ| (∑_j x_j G_j)^{2m} |ψ⟩ ≤ (2m - 1)!! * (‖μ‖_2 / 2)^{2m}`. -/
theorem noncomm_grid_even_moment_le {n M N : ℕ} (hN : 1 ≤ N)
    (G : Fin M → HermitianMat (QubitVec n) ℂ) (μ : Fin M → ℝ)
    (hG : ∀ j : Fin M, ‖(G j).mat‖ ≤ μ j) (hμ : ∀ j : Fin M, 0 ≤ μ j)
    (ψ : Ket (QubitVec n)) (m : ℕ) :
    ((N : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Fin N,
      (vecInner ψ.vec ((hugginsGridOp G x).mat ^ (2 * m) *ᵥ ψ.vec)).re ≤
    (oddDoubleFact m : ℝ) * (Real.sqrt (∑ j : Fin M, (μ j) ^ 2) / 2) ^ (2 * m) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexpand : ∀ x : Fin M → Fin N,
      (vecInner ψ.vec ((hugginsGridOp G x).mat ^ (2 * m) *ᵥ ψ.vec)).re =
        ∑ f : Fin (2 * m) → Fin M,
          (∏ t : Fin (2 * m), hugginsGridPt N (x (f t))) *
            (vecInner ψ.vec (matTupleProd (fun t => (G (f t)).mat) *ᵥ ψ.vec)).re := by
    intro x
    rw [hugginsGridOp_mat, sum_smul_pow_eq_sum_matTupleProd]
    have hmul : (∑ f : Fin (2 * m) → Fin M,
        ((∏ t : Fin (2 * m), hugginsGridPt N (x (f t)) : ℝ) : ℂ) •
          matTupleProd (fun t => (G (f t)).mat)) *ᵥ ψ.vec =
        ∑ f : Fin (2 * m) → Fin M,
          ((∏ t : Fin (2 * m), hugginsGridPt N (x (f t)) : ℝ) : ℂ) •
            (matTupleProd (fun t => (G (f t)).mat) *ᵥ ψ.vec) := by
      funext y
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun z _ => by ring
    rw [hmul]
    have hinner : vecInner ψ.vec
        (∑ f : Fin (2 * m) → Fin M,
          ((∏ t : Fin (2 * m), hugginsGridPt N (x (f t)) : ℝ) : ℂ) •
            (matTupleProd (fun t => (G (f t)).mat) *ᵥ ψ.vec)) =
        ∑ f : Fin (2 * m) → Fin M,
          ((∏ t : Fin (2 * m), hugginsGridPt N (x (f t)) : ℝ) : ℂ) *
            vecInner ψ.vec (matTupleProd (fun t => (G (f t)).mat) *ᵥ ψ.vec) := by
      simp only [vecInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun z _ => by ring
    rw [hinner, Complex.re_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  simp_rw [hexpand]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hswap : ∀ f : Fin (2 * m) → Fin M,
      ((N : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Fin N,
        (∏ t : Fin (2 * m), hugginsGridPt N (x (f t))) *
          (vecInner ψ.vec (matTupleProd (fun t => (G (f t)).mat) *ᵥ ψ.vec)).re =
      (((N : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Fin N, ∏ t : Fin (2 * m), hugginsGridPt N (x (f t))) *
        (vecInner ψ.vec (matTupleProd (fun t => (G (f t)).mat) *ᵥ ψ.vec)).re := by
    intro f; rw [← Finset.sum_mul, mul_assoc]
  simp_rw [hswap]
  have hterm_le : ∀ f : Fin (2 * m) → Fin M,
      (((N : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Fin N, ∏ t : Fin (2 * m), hugginsGridPt N (x (f t))) *
        (vecInner ψ.vec (matTupleProd (fun t => (G (f t)).mat) *ᵥ ψ.vec)).re ≤
      if EvenMult f then (1 / 2 : ℝ) ^ (2 * m) * ∏ t : Fin (2 * m), μ (f t) else 0 := by
    intro f
    rw [avg_grid_prod_eq f]
    by_cases hf : EvenMult f
    · rw [ite_eq_left hf]
      have hgrid_nn : 0 ≤ ∏ a : Fin M, ((N : ℝ)⁻¹ *
          ∑ u : Fin N, (hugginsGridPt N u) ^
            (Finset.univ.filter (fun t : Fin (2 * m) => f t = a)).card) :=
        Finset.prod_nonneg fun a _ => (inv_mul_sum_hugginsGridPt_pow_even hN (hf a)).1
      have hgrid_le : ∏ a : Fin M, ((N : ℝ)⁻¹ *
          ∑ u : Fin N, (hugginsGridPt N u) ^
            (Finset.univ.filter (fun t : Fin (2 * m) => f t = a)).card) ≤
          (1 / 2 : ℝ) ^ (2 * m) := by
        have h1 : ∏ a : Fin M, ((N : ℝ)⁻¹ *
            ∑ u : Fin N, (hugginsGridPt N u) ^
              (Finset.univ.filter (fun t : Fin (2 * m) => f t = a)).card) ≤
            ∏ a : Fin M, (1 / 2 : ℝ) ^
              (Finset.univ.filter (fun t : Fin (2 * m) => f t = a)).card :=
          prod_le_prod_nonneg Finset.univ
            (fun a _ => (inv_mul_sum_hugginsGridPt_pow_even hN (hf a)).1)
            (fun a _ => (inv_mul_sum_hugginsGridPt_pow_even hN (hf a)).2)
        have hsum_card : ∑ a : Fin M,
            (Finset.univ.filter (fun t : Fin (2 * m) => f t = a)).card = 2 * m := by
          have h := Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ)
            (t := Finset.univ) (g := f)
          simpa using h
        rw [Finset.prod_pow_eq_pow_sum, hsum_card] at h1
        exact h1
      have hmat_le : (vecInner ψ.vec (matTupleProd (fun t => (G (f t)).mat) *ᵥ ψ.vec)).re ≤
          ∏ t : Fin (2 * m), μ (f t) := by
        have hre : (vecInner ψ.vec (matTupleProd (fun t => (G (f t)).mat) *ᵥ ψ.vec)).re ≤
            ‖vecInner ψ.vec (matTupleProd (fun t => (G (f t)).mat) *ᵥ ψ.vec)‖ :=
          Complex.re_le_norm _
        have hcs := norm_vecInner_le ψ.vec (matTupleProd (fun t => (G (f t)).mat) *ᵥ ψ.vec)
        have hop := vecNorm_mulVec_le (matTupleProd (fun t => (G (f t)).mat)) ψ.vec
        have hprod := norm_matTupleProd_le (fun t => (G (f t)).mat)
        have hμ_prod : ∏ t : Fin (2 * m), ‖(G (f t)).mat‖ ≤ ∏ t : Fin (2 * m), μ (f t) :=
          prod_le_prod_nonneg Finset.univ (fun t _ => norm_nonneg _) (fun t _ => hG (f t))
        calc (vecInner ψ.vec (matTupleProd (fun t => (G (f t)).mat) *ᵥ ψ.vec)).re
            ≤ ‖vecInner ψ.vec (matTupleProd (fun t => (G (f t)).mat) *ᵥ ψ.vec)‖ := hre
          _ ≤ vecNorm ψ.vec * vecNorm (matTupleProd (fun t => (G (f t)).mat) *ᵥ ψ.vec) := hcs
          _ ≤ vecNorm ψ.vec * (‖matTupleProd (fun t => (G (f t)).mat)‖ * vecNorm ψ.vec) :=
              mul_le_mul_of_nonneg_left hop (vecNorm_nonneg _)
          _ = ‖matTupleProd (fun t => (G (f t)).mat)‖ := by rw [vecNorm_ket]; ring
          _ ≤ ∏ t : Fin (2 * m), ‖(G (f t)).mat‖ := hprod
          _ ≤ ∏ t : Fin (2 * m), μ (f t) := hμ_prod
      have hprod_nn : 0 ≤ ∏ t : Fin (2 * m), μ (f t) := Finset.prod_nonneg fun t _ => hμ (f t)
      calc _ ≤ (∏ a : Fin M, ((N : ℝ)⁻¹ * ∑ u : Fin N, (hugginsGridPt N u) ^
              (Finset.univ.filter (fun t : Fin (2 * m) => f t = a)).card)) *
              (∏ t : Fin (2 * m), μ (f t)) :=
            mul_le_mul_of_nonneg_left hmat_le hgrid_nn
        _ ≤ (1 / 2 : ℝ) ^ (2 * m) * ∏ t : Fin (2 * m), μ (f t) :=
            mul_le_mul_of_nonneg_right hgrid_le hprod_nn
    · rw [ite_eq_right hf]
      have hodd : ∃ a : Fin M, Odd (Finset.univ.filter (fun t : Fin (2 * m) => f t = a)).card := by
        unfold EvenMult at hf
        push Not at hf
        rcases hf with ⟨a, ha⟩
        exact ⟨a, Nat.not_even_iff_odd.mp ha⟩
      rcases hodd with ⟨a₀, ha₀⟩
      have hzero : ∏ a : Fin M, ((N : ℝ)⁻¹ * ∑ u : Fin N, (hugginsGridPt N u) ^
          (Finset.univ.filter (fun t : Fin (2 * m) => f t = a)).card) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a₀) (by rw [sum_hugginsGridPt_pow_odd hN ha₀, mul_zero])
      rw [hzero, zero_mul]
  have hsum_le : ∑ f : Fin (2 * m) → Fin M,
      (((N : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Fin N, ∏ t : Fin (2 * m), hugginsGridPt N (x (f t))) *
        (vecInner ψ.vec (matTupleProd (fun t => (G (f t)).mat) *ᵥ ψ.vec)).re ≤
      (1 / 2 : ℝ) ^ (2 * m) *
        ∑ f ∈ Finset.univ.filter (EvenMult (k := 2 * m) (M := M)),
          (∏ t : Fin (2 * m), μ (f t)) := by
    calc ∑ f : Fin (2 * m) → Fin M, _
        ≤ ∑ f : Fin (2 * m) → Fin M,
            if EvenMult f then (1 / 2 : ℝ) ^ (2 * m) * ∏ t : Fin (2 * m), μ (f t) else 0 :=
          Finset.sum_le_sum fun f _ => hterm_le f
      _ = ∑ f ∈ Finset.univ.filter (EvenMult (k := 2 * m) (M := M)),
            (1 / 2 : ℝ) ^ (2 * m) * ∏ t : Fin (2 * m), μ (f t) := by
          rw [Finset.sum_filter]
      _ = (1 / 2 : ℝ) ^ (2 * m) *
            ∑ f ∈ Finset.univ.filter (EvenMult (k := 2 * m) (M := M)),
              (∏ t : Fin (2 * m), μ (f t)) := by
          rw [← Finset.mul_sum]
  have hsq_nn : 0 ≤ ∑ j : Fin M, (μ j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsqrt_pow : (Real.sqrt (∑ j : Fin M, (μ j) ^ 2) / 2) ^ (2 * m) =
      (1 / 2 : ℝ) ^ (2 * m) * (∑ j : Fin M, (μ j) ^ 2) ^ m := by
    rw [div_pow, pow_mul (Real.sqrt _), Real.sq_sqrt hsq_nn, one_div, inv_pow, div_eq_mul_inv,
      mul_comm]
  calc _ ≤ (1 / 2 : ℝ) ^ (2 * m) *
          ∑ f ∈ Finset.univ.filter (EvenMult (k := 2 * m) (M := M)),
            (∏ t : Fin (2 * m), μ (f t)) := hsum_le
    _ ≤ (1 / 2 : ℝ) ^ (2 * m) *
          ((oddDoubleFact m : ℝ) * (∑ j : Fin M, (μ j) ^ 2) ^ m) :=
        mul_le_mul_of_nonneg_left (sum_evenMult_prod_le μ hμ m) (by positivity)
    _ = (oddDoubleFact m : ℝ) * (Real.sqrt (∑ j : Fin M, (μ j) ^ 2) / 2) ^ (2 * m) := by
        rw [hsqrt_pow]; ring

end NoncommPairingMoments

/-! ## Section 2: GAW Central-Difference Weights & Exact Moment Annihilation -/

section GAWWeights

/-- GAW central-difference weight `a_{r+1} = (-1)^r * 2 * (m!)^2 / ((m - (r+1))! (m + (r+1))! (r+1))`
    for `r : Fin m` (1-indexed step `r.val + 1 ∈ {1, ..., m}`). -/
def gawWeight (m : ℕ) (r : Fin m) : ℝ :=
  (-1 : ℝ) ^ r.val * 2 * ((Nat.factorial m : ℝ) ^ 2) /
    ((Nat.factorial (m - (r.val + 1)) : ℝ) *
      (Nat.factorial (m + (r.val + 1)) : ℝ) * ((r.val + 1 : ℕ) : ℝ))

/-- L1 norm `∑_{r=1}^m |a_r|` of the GAW central-difference weights. -/
def gawWeightSum (m : ℕ) : ℝ :=
  ∑ r : Fin m, |gawWeight m r|

private lemma factorial_sq_le_sub_mul_add (m : ℕ) :
    ∀ k : ℕ, k ≤ m → Nat.factorial m ^ 2 ≤ Nat.factorial (m - k) * Nat.factorial (m + k)
  | 0, _ => by simp [sq]
  | k + 1, hk => by
      have ih := factorial_sq_le_sub_mul_add m k (by omega)
      have hsub : m - k = (m - (k + 1)) + 1 := by omega
      have h1 : Nat.factorial (m - k) = (m - k) * Nat.factorial (m - (k + 1)) := by
        conv_lhs => rw [hsub]
        rw [Nat.factorial_succ, ← hsub]
      have h2 : Nat.factorial (m + (k + 1)) = (m + k + 1) * Nat.factorial (m + k) := by
        rw [show m + (k + 1) = (m + k) + 1 by omega, Nat.factorial_succ]
      have hle : m - k ≤ m + k + 1 := by omega
      calc Nat.factorial m ^ 2
          ≤ Nat.factorial (m - k) * Nat.factorial (m + k) := ih
        _ = (m - k) * (Nat.factorial (m - (k + 1)) * Nat.factorial (m + k)) := by
            rw [h1]; ring
        _ ≤ (m + k + 1) * (Nat.factorial (m - (k + 1)) * Nat.factorial (m + k)) :=
            Nat.mul_le_mul_right _ hle
        _ = Nat.factorial (m - (k + 1)) * Nat.factorial (m + (k + 1)) := by
            rw [h2]; ring

lemma gawWeight_abs_le (m : ℕ) (r : Fin m) :
    |gawWeight m r| ≤ 2 / ((r.val + 1 : ℕ) : ℝ) := by
  have hr : r.val + 1 ≤ m := r.isLt
  have hr_pos : (0 : ℝ) < ((r.val + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf1_pos : (0 : ℝ) < (Nat.factorial (m - (r.val + 1)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf2_pos : (0 : ℝ) < (Nat.factorial (m + (r.val + 1)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hden_pos : (0 : ℝ) < (Nat.factorial (m - (r.val + 1)) : ℝ) *
      (Nat.factorial (m + (r.val + 1)) : ℝ) * ((r.val + 1 : ℕ) : ℝ) := by positivity
  have hfac : ((Nat.factorial m : ℝ) ^ 2) ≤
      (Nat.factorial (m - (r.val + 1)) : ℝ) * (Nat.factorial (m + (r.val + 1)) : ℝ) := by
    exact_mod_cast factorial_sq_le_sub_mul_add m (r.val + 1) hr
  unfold gawWeight
  rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg _),
    div_le_div_iff₀ hden_pos hr_pos]
  nlinarith

lemma gawWeightSum_le (m : ℕ) : gawWeightSum m ≤ 2 * (m : ℝ) := by
  unfold gawWeightSum
  calc ∑ r : Fin m, |gawWeight m r|
      ≤ ∑ r : Fin m, 2 / ((r.val + 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum fun r _ => gawWeight_abs_le m r
    _ ≤ ∑ _r : Fin m, (2 : ℝ) := Finset.sum_le_sum fun r _ => by
        have h1 : (1 : ℝ) ≤ ((r.val + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r.val + 1)
        exact div_le_self (by norm_num) h1
    _ = 2 * (m : ℝ) := by simp [mul_comm]

lemma gawWeightSum_ge_one {m : ℕ} (hm : 1 ≤ m) : 1 ≤ gawWeightSum m := by
  let r0 : Fin m := ⟨0, hm⟩
  have h0 : |gawWeight m r0| ≤ gawWeightSum m :=
    Finset.single_le_sum (fun r _ => abs_nonneg (gawWeight m r)) (Finset.mem_univ r0)
  have hval : gawWeight m r0 = 2 * (m : ℝ) / ((m : ℝ) + 1) := by
    unfold gawWeight
    have hm1 : Nat.factorial m = m * Nat.factorial (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [Nat.factorial_succ, show m - 1 + 1 = m by omega]
    have hm2 : Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := Nat.factorial_succ m
    have hf_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hf1_pos : (0 : ℝ) < (Nat.factorial (m - 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    simp only [r0, pow_zero, one_mul, zero_add, Nat.cast_one, mul_one]
    have hcast1 : (Nat.factorial m : ℝ) = (m : ℝ) * (Nat.factorial (m - 1) : ℝ) := by
      exact_mod_cast hm1
    have hcast2 : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
      exact_mod_cast hm2
    rw [hcast2, sq, hcast1]
    field_simp [hf_pos.ne', hf1_pos.ne', hm_pos.ne']
  have hge : (1 : ℝ) ≤ 2 * (m : ℝ) / ((m : ℝ) + 1) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < (m : ℝ) + 1)]
    linarith
  have hge' : 1 ≤ |gawWeight m r0| := by
    rw [hval, abs_of_nonneg (by positivity)]; exact hge
  exact hge'.trans h0

/-- Exact evaluation of the Lagrange basis polynomial at `0` on the squared nodes `{1^2, ..., m^2}`:
    `∏_{j ≠ r} (- (j+1)^2) / ((r+1)^2 - (j+1)^2) = gawWeight m r * (r + 1)`. -/
private lemma lagrange_sq_eval_zero (m : ℕ) (r : Fin m) :
    ∏ j ∈ Finset.univ.erase r,
      (-(((j.val + 1 : ℕ) : ℝ) ^ 2)) /
        ((((r.val + 1 : ℕ) : ℝ) ^ 2) - (((j.val + 1 : ℕ) : ℝ) ^ 2)) =
    gawWeight m r * ((r.val + 1 : ℕ) : ℝ) := by
  let a : ℕ := r.val + 1
  have ha_pos : 1 ≤ a := Nat.succ_pos _
  have ha_le : a ≤ m := r.isLt
  have ha_r_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : ∀ j ∈ Finset.univ.erase r,
      ((a : ℝ) ^ 2 - ((j.val + 1 : ℕ) : ℝ) ^ 2) ≠ 0 := by
    intro j hj
    have hjr : j ≠ r := (Finset.mem_erase.mp hj).1
    have hval : (j.val + 1 : ℕ) ≠ a := fun h => hjr (Fin.ext (by omega))
    have hval_r : ((j.val + 1 : ℕ) : ℝ) ≠ (a : ℝ) := by exact_mod_cast hval
    have hsum_pos : (0 : ℝ) < (a : ℝ) + ((j.val + 1 : ℕ) : ℝ) := by positivity
    have hfac : (a : ℝ) ^ 2 - ((j.val + 1 : ℕ) : ℝ) ^ 2 =
        ((a : ℝ) - ((j.val + 1 : ℕ) : ℝ)) * ((a : ℝ) + ((j.val + 1 : ℕ) : ℝ)) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hval_r.symm) hsum_pos.ne'
  -- Product of `j + 1` over `j : Fin m` is `m!`.
  have hprod_fin_succ : ∀ k : ℕ, ∏ j : Fin k, ((j.val + 1 : ℕ) : ℝ) = (Nat.factorial k : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih, Nat.factorial_succ, Nat.cast_mul]; ring
  -- Numerator product identity: `(∏_{j ≠ r} (-(j+1)^2)) * (2 * a^2) = (-1)^(m-1) * 2 * (m!)^2`.
  have hnum : (∏ j ∈ Finset.univ.erase r, (-(((j.val + 1 : ℕ) : ℝ) ^ 2))) * (2 * (a : ℝ) ^ 2) =
      (-1 : ℝ) ^ (m - 1) * 2 * ((Nat.factorial m : ℝ) ^ 2) := by
    have hcard : (Finset.univ.erase r).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    have hsplit : ∏ j ∈ Finset.univ.erase r, (-(((j.val + 1 : ℕ) : ℝ) ^ 2)) =
        (-1 : ℝ) ^ (m - 1) * (∏ j ∈ Finset.univ.erase r, ((j.val + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by ring
    have hmul_a : (∏ j ∈ Finset.univ.erase r, ((j.val + 1 : ℕ) : ℝ)) * (a : ℝ) =
        (Nat.factorial m : ℝ) := by
      rw [mul_comm, show (a : ℝ) = ((r.val + 1 : ℕ) : ℝ) from rfl,
        Finset.mul_prod_erase Finset.univ (fun j : Fin m => ((j.val + 1 : ℕ) : ℝ))
          (Finset.mem_univ r), hprod_fin_succ]
    rw [hsplit]
    calc (-1 : ℝ) ^ (m - 1) * (∏ j ∈ Finset.univ.erase r, ((j.val + 1 : ℕ) : ℝ)) ^ 2 * (2 * (a : ℝ) ^ 2)
        = (-1 : ℝ) ^ (m - 1) * 2 *
            (((∏ j ∈ Finset.univ.erase r, ((j.val + 1 : ℕ) : ℝ)) * (a : ℝ)) ^ 2) := by ring
      _ = (-1 : ℝ) ^ (m - 1) * 2 * ((Nat.factorial m : ℝ) ^ 2) := by rw [hmul_a]
  -- Denominator product identity:
  -- `(∏_{j ≠ r} (a^2 - (j+1)^2)) * (2 * a^2) = (-1)^(m - a) * (m - a)! * (m + a)!`.
  have hden : (∏ j ∈ Finset.univ.erase r, (((a : ℝ) ^ 2) - (((j.val + 1 : ℕ) : ℝ) ^ 2))) *
      (2 * (a : ℝ) ^ 2) =
      (-1 : ℝ) ^ (m - a) * (Nat.factorial (m - a) : ℝ) * (Nat.factorial (m + a) : ℝ) := by
    have hfactor : ∏ j ∈ Finset.univ.erase r, (((a : ℝ) ^ 2) - (((j.val + 1 : ℕ) : ℝ) ^ 2)) =
        (∏ j ∈ Finset.univ.erase r, ((a : ℝ) - ((j.val + 1 : ℕ) : ℝ))) *
        (∏ j ∈ Finset.univ.erase r, ((a : ℝ) + ((j.val + 1 : ℕ) : ℝ))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by ring
    -- Plus factor: `(∏_{j ≠ r} (a + (j+1))) * (2a) * a! = (m + a)!`.
    have hplus : (∏ j ∈ Finset.univ.erase r, ((a : ℝ) + ((j.val + 1 : ℕ) : ℝ))) *
        (2 * (a : ℝ)) * (Nat.factorial a : ℝ) = (Nat.factorial (m + a) : ℝ) := by
      have hfull : (2 * (a : ℝ)) * ∏ j ∈ Finset.univ.erase r, ((a : ℝ) + ((j.val + 1 : ℕ) : ℝ)) =
          ∏ j : Fin m, ((a : ℝ) + ((j.val + 1 : ℕ) : ℝ)) := by
        rw [show (2 * (a : ℝ)) = (a : ℝ) + ((r.val + 1 : ℕ) : ℝ) by dsimp only [a]; ring]
        exact Finset.mul_prod_erase Finset.univ (fun j : Fin m => (a : ℝ) + ((j.val + 1 : ℕ) : ℝ))
          (Finset.mem_univ r)
      have hshift : ∀ k : ℕ, (Nat.factorial a : ℝ) * ∏ j : Fin k, ((a : ℝ) + ((j.val + 1 : ℕ) : ℝ)) =
          (Nat.factorial (k + a) : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [Fin.prod_univ_castSucc, ← mul_assoc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ih, show k + 1 + a = (k + a) + 1 by omega, Nat.factorial_succ]
            simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            ring
      calc (∏ j ∈ Finset.univ.erase r, ((a : ℝ) + ((j.val + 1 : ℕ) : ℝ))) *
              (2 * (a : ℝ)) * (Nat.factorial a : ℝ)
          = (Nat.factorial a : ℝ) *
              ((2 * (a : ℝ)) * ∏ j ∈ Finset.univ.erase r, ((a : ℝ) + ((j.val + 1 : ℕ) : ℝ))) := by
            ring
        _ = (Nat.factorial a : ℝ) * ∏ j : Fin m, ((a : ℝ) + ((j.val + 1 : ℕ) : ℝ)) := by
            rw [hfull]
        _ = (Nat.factorial (m + a) : ℝ) := hshift m
    -- Minus factor: split `Finset.univ.erase r` into `j.val < r.val` and `r.val < j.val`.
    have hminus : ∏ j ∈ Finset.univ.erase r, ((a : ℝ) - ((j.val + 1 : ℕ) : ℝ)) =
        (Nat.factorial r.val : ℝ) * ((-1 : ℝ) ^ (m - a) * (Nat.factorial (m - a) : ℝ)) := by
      let Slt := (Finset.univ.erase r).filter (fun j : Fin m => j.val < r.val)
      let Sgt := (Finset.univ.erase r).filter (fun j : Fin m => ¬ j.val < r.val)
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase r) (fun j : Fin m => j.val < r.val)]
      congr 1
      · -- `j < r`: bijection `t : Fin r.val ↦ ⟨r.val - 1 - t.val, _⟩` gives `a - (j+1) = t + 1`.
        have hlt_eq : ∏ j ∈ Slt, ((a : ℝ) - ((j.val + 1 : ℕ) : ℝ)) =
            ∏ t : Fin r.val, ((t.val + 1 : ℕ) : ℝ) := by
          refine Finset.prod_bij (fun j hj => ⟨r.val - 1 - j.val, by
              have h1 := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ hj₁ j₂ hj₂ heq
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            have hv : r.val - 1 - j₁.val = r.val - 1 - j₂.val := congrArg Fin.val heq
            exact Fin.ext (by omega)
          · intro t _
            refine ⟨⟨r.val - 1 - t.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
            simp only [Slt, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, by omega⟩
          · intro j hj
            have h1 := (Finset.mem_filter.mp hj).2
            have hnat : a - (j.val + 1) = (r.val - 1 - j.val) + 1 := by dsimp only [a]; omega
            have hcast : ((a : ℝ) - ((j.val + 1 : ℕ) : ℝ)) =
                (((r.val - 1 - j.val) + 1 : ℕ) : ℝ) := by
              rw [← hnat, Nat.cast_sub (by omega)]
            exact hcast
        rw [hlt_eq, hprod_fin_succ]
      · -- `j > r`: bijection `t : Fin (m - a) ↦ ⟨a + t.val, _⟩` gives `a - (j+1) = -(t + 1)`.
        have hgt_eq : ∏ j ∈ Sgt, ((a : ℝ) - ((j.val + 1 : ℕ) : ℝ)) =
            ∏ t : Fin (m - a), (-(((t.val + 1 : ℕ) : ℝ))) := by
          refine Finset.prod_bij (fun j hj => ⟨j.val - a, by
              have h1 := (Finset.mem_filter.mp hj).2
              have h2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
              have h3 : j.val ≠ r.val := fun h => h2 (Fin.ext h)
              have h4 := j.isLt; dsimp only [a]; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ hj₁ j₂ hj₂ heq
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h1' : j₁.val ≠ r.val := fun h =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp hj₁).1).1 (Fin.ext h)
            have h2 := (Finset.mem_filter.mp hj₂).2
            have h2' : j₂.val ≠ r.val := fun h =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp hj₂).1).1 (Fin.ext h)
            have hv : j₁.val - a = j₂.val - a := congrArg Fin.val heq
            exact Fin.ext (by dsimp only [a] at *; omega)
          · intro t _
            refine ⟨⟨a + t.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
            simp only [Sgt, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h => by have := congrArg Fin.val h; dsimp [a] at this; omega,
              by dsimp [a]; omega⟩
          · intro j hj
            have h1 := (Finset.mem_filter.mp hj).2
            have h1' : j.val ≠ r.val := fun h =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1 (Fin.ext h)
            have hnat : (j.val + 1) - a = (j.val - a) + 1 := by dsimp only [a]; omega
            have hcast : ((j.val + 1 : ℕ) : ℝ) - (a : ℝ) = (((j.val - a) + 1 : ℕ) : ℝ) := by
              rw [← hnat, Nat.cast_sub (by dsimp only [a]; omega)]
            linarith
        rw [hgt_eq, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hprod_fin_succ]
    have ha_fact : (Nat.factorial r.val : ℝ) * (a : ℝ) = (Nat.factorial a : ℝ) := by
      dsimp only [a]; rw [Nat.factorial_succ, Nat.cast_mul]; ring
    rw [hfactor, hminus]
    calc (Nat.factorial r.val : ℝ) * ((-1 : ℝ) ^ (m - a) * (Nat.factorial (m - a) : ℝ)) *
            (∏ j ∈ Finset.univ.erase r, ((a : ℝ) + ((j.val + 1 : ℕ) : ℝ))) * (2 * (a : ℝ) ^ 2)
        = (-1 : ℝ) ^ (m - a) * (Nat.factorial (m - a) : ℝ) *
            ((∏ j ∈ Finset.univ.erase r, ((a : ℝ) + ((j.val + 1 : ℕ) : ℝ))) *
              (2 * (a : ℝ)) * ((Nat.factorial r.val : ℝ) * (a : ℝ))) := by ring
      _ = (-1 : ℝ) ^ (m - a) * (Nat.factorial (m - a) : ℝ) *
            ((∏ j ∈ Finset.univ.erase r, ((a : ℝ) + ((j.val + 1 : ℕ) : ℝ))) *
              (2 * (a : ℝ)) * (Nat.factorial a : ℝ)) := by rw [ha_fact]
      _ = (-1 : ℝ) ^ (m - a) * (Nat.factorial (m - a) : ℝ) * (Nat.factorial (m + a) : ℝ) := by
            rw [hplus]
  -- Combine via cross-multiplication!
  have hden_prod_ne : (∏ j ∈ Finset.univ.erase r,
      (((a : ℝ) ^ 2) - (((j.val + 1 : ℕ) : ℝ) ^ 2))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hne
  have h2a2_ne : (2 * (a : ℝ) ^ 2) ≠ 0 := by positivity
  have htot_ne : (∏ j ∈ Finset.univ.erase r, (((a : ℝ) ^ 2) - (((j.val + 1 : ℕ) : ℝ) ^ 2))) *
      (2 * (a : ℝ) ^ 2) ≠ 0 := mul_ne_zero hden_prod_ne h2a2_ne
  apply mul_right_cancel₀ htot_ne
  rw [Finset.prod_div_distrib, ← mul_assoc]
  have hden_same : ∏ x ∈ Finset.univ.erase r, (((r.val + 1 : ℕ) : ℝ) ^ 2 - ((x.val + 1 : ℕ) : ℝ) ^ 2) =
      ∏ j ∈ Finset.univ.erase r, (((a : ℝ) ^ 2) - (((j.val + 1 : ℕ) : ℝ) ^ 2)) := rfl
  rw [hden_same, div_mul_cancel₀ _ hden_prod_ne, hnum, hden]
  unfold gawWeight
  have hf1_ne : (Nat.factorial (m - a) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2_ne : (Nat.factorial (m + a) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsign : (-1 : ℝ) ^ r.val * (-1 : ℝ) ^ (m - a) = (-1 : ℝ) ^ (m - 1) := by
    rw [← pow_add, show r.val + (m - a) = m - 1 by dsimp only [a]; omega]
  calc (-1 : ℝ) ^ (m - 1) * 2 * (Nat.factorial m : ℝ) ^ 2
      = (-1 : ℝ) ^ r.val * (-1 : ℝ) ^ (m - a) * 2 * (Nat.factorial m : ℝ) ^ 2 := by rw [hsign]
    _ = (-1 : ℝ) ^ r.val * 2 * (Nat.factorial m : ℝ) ^ 2 /
          ((Nat.factorial (m - (r.val + 1)) : ℝ) * (Nat.factorial (m + (r.val + 1)) : ℝ) *
            ((r.val + 1 : ℕ) : ℝ)) *
          ((r.val + 1 : ℕ) : ℝ) *
          ((-1 : ℝ) ^ (m - a) * (Nat.factorial (m - a) : ℝ) * (Nat.factorial (m + a) : ℝ)) := by
        dsimp only [a] at hf1_ne hf2_ne ha_r_pos ⊢
        field_simp [hf1_ne, hf2_ne, ha_r_pos.ne']

/-- **GAW Exact Moment Annihilation:**
    For `1 ≤ m` and every `0 ≤ k < m`,
    `∑_{r=1}^m a_r * r^{2k + 1} = δ_{k, 0}` (`1` for `k = 0`, `0` for `1 ≤ k < m`). -/
theorem gawWeight_moment_eq {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : k < m) :
    ∑ r : Fin m, gawWeight m r * (((r.val + 1 : ℕ) : ℝ) ^ (2 * k + 1)) =
      if k = 0 then 1 else 0 := by
  let x : Fin m → ℝ := fun r => ((r.val + 1 : ℕ) : ℝ) ^ 2
  have hx_inj : Function.Injective x := by
    intro r₁ r₂ h
    have hnn1 : 0 ≤ ((r₁.val + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hnn2 : 0 ≤ ((r₂.val + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have heq : ((r₁.val + 1 : ℕ) : ℝ) = ((r₂.val + 1 : ℕ) : ℝ) := by nlinarith
    have hnat : r₁.val + 1 = r₂.val + 1 := by exact_mod_cast heq
    exact Fin.ext (by omega)
  let L : Fin m → Polynomial ℝ := fun r =>
    ∏ j ∈ Finset.univ.erase r,
      Polynomial.C ((x r - x j)⁻¹) * (Polynomial.X - Polynomial.C (x j))
  have hL_deg : ∀ r : Fin m, (L r).natDegree < m := by
    intro r
    have hcard : (Finset.univ.erase r).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    have hle : (L r).natDegree ≤ ∑ j ∈ Finset.univ.erase r,
        (Polynomial.C ((x r - x j)⁻¹) * (Polynomial.X - Polynomial.C (x j))).natDegree :=
      Polynomial.natDegree_prod_le _ _
    have h1 : ∀ j ∈ Finset.univ.erase r,
        (Polynomial.C ((x r - x j)⁻¹) * (Polynomial.X - Polynomial.C (x j))).natDegree ≤ 1 := by
      intro j _
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    calc (L r).natDegree
        ≤ ∑ _j ∈ Finset.univ.erase r, 1 := hle.trans (Finset.sum_le_sum h1)
      _ = m - 1 := by simp [hcard]
      _ < m := by omega
  have hL_eval : ∀ r s : Fin m, (L r).eval (x s) = if s = r then 1 else 0 := by
    intro r s
    dsimp only [L]
    rw [Polynomial.eval_prod]
    by_cases hsr : s = r
    · subst hsr
      rw [ite_eq_left rfl]
      refine Finset.prod_eq_one fun j hj => ?_
      have hne : x s - x j ≠ 0 := sub_ne_zero.mpr fun h =>
        (Finset.mem_erase.mp hj).1 (hx_inj h.symm)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      exact inv_mul_cancel₀ hne
    · rw [ite_eq_right hsr]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩) ?_
      simp
  let P : Polynomial ℝ :=
    (∑ r : Fin m, Polynomial.C ((x r) ^ k) * L r) - Polynomial.X ^ k
  have hP_deg : P.natDegree < m := by
    have hsum_deg : (∑ r : Fin m, Polynomial.C ((x r) ^ k) * L r).natDegree < m := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun r _ => (Polynomial.natDegree_C_mul_le _ _).trans_lt (hL_deg r)⟩
    have hX_deg : (Polynomial.X ^ k : Polynomial ℝ).natDegree < m := by
      simpa using hk
    exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hsum_deg hX_deg)
  have hP_roots : ∀ s : Fin m, P.eval (x s) = 0 := by
    intro s
    simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hL_eval]
    rw [Finset.sum_eq_single s]
    · simp
    · intro r _ hrs; rw [ite_eq_right hrs.symm, mul_zero]
    · simp
  have hP_zero : P = 0 := by
    by_contra hPne
    have hsub : Finset.univ.image x ⊆ P.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨s, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      exact hP_roots s
    have hcard1 : m = (Finset.univ.image x).card := by
      rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
    have hcard2 : (Finset.univ.image x).card ≤ P.roots.card :=
      (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le P.roots)
    have hcard3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  have heval0 : P.eval 0 = 0 := by rw [hP_zero, Polynomial.eval_zero]
  simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero] at heval0
  have h0pow : (0 : ℝ) ^ k = if k = 0 then 1 else 0 := by
    cases k with
    | zero => simp
    | succ k' => simp
  rw [← h0pow, ← heval0]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hL0 : (L r).eval 0 = gawWeight m r * ((r.val + 1 : ℕ) : ℝ) := by
    dsimp only [L]
    rw [Polynomial.eval_prod]
    have hterm : ∀ j ∈ Finset.univ.erase r,
        (Polynomial.C ((x r - x j)⁻¹) * (Polynomial.X - Polynomial.C (x j))).eval 0 =
        (-(((j.val + 1 : ℕ) : ℝ) ^ 2)) /
          ((((r.val + 1 : ℕ) : ℝ) ^ 2) - (((j.val + 1 : ℕ) : ℝ) ^ 2)) := by
      intro j _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
        zero_sub, x, div_eq_mul_inv, mul_comm]
    rw [Finset.prod_congr rfl hterm]
    exact lagrange_sq_eval_zero m r
  rw [hL0]
  dsimp only [x]
  rw [← pow_mul, mul_comm 2 k]
  ring

end GAWWeights

/-! ## Section 3: Diagonal/Spectral Evolution, Sine-Taylor Bound & Grid `L1` Phase Error -/

section SpectralAndGAWError

/-- Real diagonal Hermitian matrix `diag(f)` on a finite basis `α`. -/
def hugginsDiagHerm {α : Type} [Fintype α] [DecidableEq α] (f : α → ℝ) : HermitianMat α ℂ :=
  ⟨Matrix.diagonal (fun i => (f i : ℂ)), by
    show (Matrix.diagonal (fun i => (f i : ℂ)))ᴴ = Matrix.diagonal (fun i => (f i : ℂ))
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]⟩

@[simp]
lemma hugginsDiagHerm_mat {α : Type} [Fintype α] [DecidableEq α] (f : α → ℝ) :
    (hugginsDiagHerm f).mat = Matrix.diagonal (fun i => (f i : ℂ)) := rfl

/-- Uniqueness of the Schrödinger ODE `g'(s) = (-i H) g(s)`, `g(0) = 1`. -/
private lemma unitaryEvol_eq_of_hasDerivAt {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (g : ℝ → Matrix d d ℂ)
    (hg0 : g 0 = 1)
    (hg' : ∀ s : ℝ,
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
      let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
      HasDerivAt g (((-Complex.I) • H.mat) * g s) s)
    (t : ℝ) :
    g t = unitaryEvol H t := by
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  let φ : ℝ → Matrix d d ℂ := fun s => (unitaryEvol H s)ᴴ * g s
  have hφ' : ∀ s : ℝ, HasDerivAt φ 0 s := by
    intro s
    have h1 := hasDerivAt_unitaryEvol_conjTranspose H s
    have h2 := hg' s
    have hprod := h1.mul h2
    refine hprod.congr_deriv ?_
    have hcomm : (unitaryEvol H s)ᴴ * H.mat = H.mat * (unitaryEvol H s)ᴴ := by
      rw [unitaryEvol_conjTranspose]; exact unitaryEvol_comm_H H (-s)
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (unitaryEvol H s)ᴴ H.mat, hcomm, Matrix.mul_assoc]
    simp
  have hconst : φ t = φ 0 := is_const_of_deriv_eq_zero
    (fun s => (hφ' s).differentiableAt) (fun s => (hφ' s).deriv) t 0
  have hφ0 : φ 0 = 1 := by simp [φ, hg0]
  have hprod1 : (unitaryEvol H t)ᴴ * g t = 1 := by rw [← hφ0]; exact hconst
  have hU_mul : unitaryEvol H t * (unitaryEvol H t)ᴴ = 1 := by
    rw [unitaryEvol_conjTranspose, ← unitaryEvol_add, add_neg_cancel, unitaryEvol_zero]
  calc g t = 1 * g t := (Matrix.one_mul _).symm
    _ = (unitaryEvol H t * (unitaryEvol H t)ᴴ) * g t := by rw [hU_mul]
    _ = unitaryEvol H t * ((unitaryEvol H t)ᴴ * g t) := Matrix.mul_assoc _ _ _
    _ = unitaryEvol H t * 1 := by rw [hprod1]
    _ = unitaryEvol H t := Matrix.mul_one _

/-- Exact diagonal unitary evolution: `unitaryEvol (hugginsDiagHerm f) t = diag(exp(-i t f(x)))`. -/
lemma unitaryEvol_hugginsDiagHerm {α : Type} [Fintype α] [DecidableEq α]
    (f : α → ℝ) (t : ℝ) :
    unitaryEvol (hugginsDiagHerm f) t =
      Matrix.diagonal (fun x => Complex.exp (-Complex.I * ((t * f x : ℝ) : ℂ))) := by
  symm
  refine unitaryEvol_eq_of_hasDerivAt (hugginsDiagHerm f)
    (fun r => Matrix.diagonal (fun x => Complex.exp (-Complex.I * ((r * f x : ℝ) : ℂ))))
    (by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]) ?_ t
  intro s
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := α)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := α)
  let _ : NormedAlgebra ℝ (Matrix α α ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  by_cases hij : i = j
  · subst hij
    have hfun : (fun r : ℝ =>
        Matrix.diagonal (fun k => Complex.exp (-Complex.I * ((r * f k : ℝ) : ℂ))) i i) =
        fun r : ℝ => Complex.exp ((r : ℂ) * (-Complex.I * (f i : ℂ))) := by
      funext r; simp only [Matrix.diagonal_apply_eq, Complex.ofReal_mul]; congr 1; ring
    rw [hfun]
    have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * (-Complex.I * (f i : ℂ)))
        (-Complex.I * (f i : ℂ)) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (-Complex.I * (f i : ℂ))
    refine ((Complex.hasDerivAt_exp _).comp s hlin).congr_deriv ?_
    change Complex.exp ((s : ℂ) * (-Complex.I * (f i : ℂ))) * (-Complex.I * (f i : ℂ)) =
      (((-Complex.I) • Matrix.diagonal (fun k => (f k : ℂ))) *
        Matrix.diagonal (fun k => Complex.exp (-Complex.I * ((s * f k : ℝ) : ℂ)))) i i
    simp only [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      Complex.ofReal_mul]
    ring
  · have hzero : (fun r : ℝ =>
        Matrix.diagonal (fun k => Complex.exp (-Complex.I * ((r * f k : ℝ) : ℂ))) i j) =
        fun _ => 0 := by funext r; simp [hij]
    rw [hzero]
    refine (hasDerivAt_const s (0 : ℂ)).congr_deriv ?_
    change (0 : ℂ) = (((-Complex.I) • Matrix.diagonal (fun k => (f k : ℂ))) *
      Matrix.diagonal (fun k => Complex.exp (-Complex.I * ((s * f k : ℝ) : ℂ)))) i j
    simp [Matrix.mul_diagonal, hij]

/-- Unitary conjugation of time evolution:
    if `H.mat = U * D.mat * Uᴴ` with `U ∈ U(d)`, then `unitaryEvol H t = U * unitaryEvol D t * Uᴴ`. -/
lemma unitaryEvol_conj_unitary {d : Type} [Fintype d] [DecidableEq d]
    (H D : HermitianMat d ℂ) {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ)
    (hHD : H.mat = U * D.mat * Uᴴ) (t : ℝ) :
    unitaryEvol H t = U * unitaryEvol D t * Uᴴ := by
  have hUU' : U * Uᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hU; rwa [Matrix.star_eq_conjTranspose] at h
  have hU'U : Uᴴ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hU; rwa [Matrix.star_eq_conjTranspose] at h
  symm
  refine unitaryEvol_eq_of_hasDerivAt H (fun r => U * unitaryEvol D r * Uᴴ)
    (by simp [hUU']) ?_ t
  intro s
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  have hd := ((hasDerivAt_unitaryEvol D s).const_mul U).mul_const Uᴴ
  refine hd.congr_deriv ?_
  rw [hHD]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]

/-- Spectral weights `p_k = ‖⟨v_k | ψ⟩‖^2` of a pure state `ψ` in the eigenbasis of `H`. -/
private def spectralWeight {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (ψ : Ket d) (k : d) : ℝ :=
  ‖vecInner (H.H.eigenvectorBasis k).ofLp ψ.vec‖ ^ 2

private lemma spectralWeight_nonneg {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (ψ : Ket d) (k : d) :
    0 ≤ spectralWeight H ψ k := sq_nonneg _

private lemma spectral_vecInner_diag_mul {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (ψ : Ket d) (φ : d → ℂ) :
    let U : Matrix d d ℂ := H.H.eigenvectorUnitary
    vecInner ψ.vec ((U * Matrix.diagonal φ * Uᴴ) *ᵥ ψ.vec) =
      ∑ k : d, (spectralWeight H ψ k : ℂ) * φ k := by
  intro U
  have hcol : ∀ k : d, vecInner (H.H.eigenvectorBasis k).ofLp ψ.vec = (Uᴴ *ᵥ ψ.vec) k := by
    intro k
    simp only [vecInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, U]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.IsHermitian.eigenvectorUnitary_apply]
  have hstep : vecInner ψ.vec ((U * Matrix.diagonal φ * Uᴴ) *ᵥ ψ.vec) =
      vecInner (Uᴴ *ᵥ ψ.vec) (Matrix.diagonal φ *ᵥ (Uᴴ *ᵥ ψ.vec)) := by
    rw [vecInner_mulVec_left, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hstep]
  unfold vecInner
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mulVec_diagonal, ← hcol k]
  unfold spectralWeight
  rw [Complex.star_def, mul_comm (φ k), ← mul_assoc, mul_comm (starRingEnd ℂ _),
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma sum_spectralWeight_eq_one {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (ψ : Ket d) :
    ∑ k : d, spectralWeight H ψ k = 1 := by
  let U : Matrix d d ℂ := H.H.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup d ℂ := H.H.eigenvectorUnitary.2
  have hUU' : U * Uᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hU_mem; rwa [Matrix.star_eq_conjTranspose] at h
  have hspec := spectral_vecInner_diag_mul H ψ (fun _ => (1 : ℂ))
  dsimp only at hspec
  rw [Matrix.diagonal_one, Matrix.mul_one, hUU', Matrix.one_mulVec, vecInner_self_eq_ofReal,
    vecNormSq_ket] at hspec
  have hsum : (1 : ℂ) = ((∑ k : d, spectralWeight H ψ k : ℝ) : ℂ) := by
    simpa [Complex.ofReal_sum] using hspec
  exact (Complex.ofReal_injective hsum).symm

private lemma spectral_exp_val {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (ψ : Ket d) :
    (MState.pure ψ).exp_val H = ∑ k : d, spectralWeight H ψ k * H.H.eigenvalues k := by
  rw [pure_exp_val_eq_vecInner_re]
  have hH : H.mat = (H.H.eigenvectorUnitary : Matrix d d ℂ) *
      Matrix.diagonal (fun k => (H.H.eigenvalues k : ℂ)) *
      (H.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      H.H.spectral_theorem
  conv_lhs => rw [hH]
  rw [spectral_vecInner_diag_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]

private lemma spectral_pow_re {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (ψ : Ket d) (q : ℕ) :
    (vecInner ψ.vec (H.mat ^ q *ᵥ ψ.vec)).re =
      ∑ k : d, spectralWeight H ψ k * (H.H.eigenvalues k) ^ q := by
  let U : Matrix d d ℂ := H.H.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup d ℂ := H.H.eigenvectorUnitary.2
  have hUU' : U * Uᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hU_mem; rwa [Matrix.star_eq_conjTranspose] at h
  have hU'U : Uᴴ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hU_mem; rwa [Matrix.star_eq_conjTranspose] at h
  have hH : H.mat = U * Matrix.diagonal (fun k => (H.H.eigenvalues k : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      H.H.spectral_theorem
  have hpow : ∀ n : ℕ, H.mat ^ n =
      U * Matrix.diagonal (fun k => ((H.H.eigenvalues k : ℂ) ^ n)) * Uᴴ := by
    intro n
    induction n with
    | zero => simp [hUU']
    | succ n ih =>
        rw [pow_succ, ih]
        conv_lhs => arg 2; rw [hH]
        calc (U * Matrix.diagonal (fun k => (H.H.eigenvalues k : ℂ) ^ n) * Uᴴ) *
              (U * Matrix.diagonal (fun k => (H.H.eigenvalues k : ℂ)) * Uᴴ)
            = U * Matrix.diagonal (fun k => (H.H.eigenvalues k : ℂ) ^ n) * (Uᴴ * U) *
              Matrix.diagonal (fun k => (H.H.eigenvalues k : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun k => (H.H.eigenvalues k : ℂ) ^ n) *
              Matrix.diagonal (fun k => (H.H.eigenvalues k : ℂ))) * Uᴴ := by
              rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun k => (H.H.eigenvalues k : ℂ) ^ (n + 1)) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              rfl
  rw [hpow q, spectral_vecInner_diag_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma spectral_unitaryEvol_neg_im {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (ψ : Ket d) (t : ℝ) :
    (vecInner ψ.vec (unitaryEvol H (-t) *ᵥ ψ.vec)).im =
      ∑ k : d, spectralWeight H ψ k * Real.sin (t * H.H.eigenvalues k) := by
  let U : Matrix d d ℂ := H.H.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup d ℂ := H.H.eigenvectorUnitary.2
  have hH : H.mat = U * (hugginsDiagHerm H.H.eigenvalues).mat * Uᴴ := by
    simpa [U, hugginsDiagHerm, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using H.H.spectral_theorem
  rw [unitaryEvol_conj_unitary H (hugginsDiagHerm H.H.eigenvalues) hU_mem hH (-t),
    unitaryEvol_hugginsDiagHerm, spectral_vecInner_diag_mul, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hexp : -Complex.I * ((-t * H.H.eigenvalues k : ℝ) : ℂ) =
      ((t * H.H.eigenvalues k : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]

/-- Elementary MVT bound: if `f 0 = 0` and `|f'(t)| ≤ |t|^n / n!`, then `|f(u)| ≤ |u|^{n+1}/(n+1)!`. -/
private lemma abs_le_pow_div_fact_of_deriv {f f' : ℝ → ℝ} {n : ℕ}
    (hf0 : f 0 = 0) (hd : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hb : ∀ t : ℝ, |f' t| ≤ |t| ^ n / (Nat.factorial n : ℝ)) (u : ℝ) :
    |f u| ≤ |u| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  have hnonneg : ∀ (g g' : ℝ → ℝ), g 0 = 0 → (∀ t, HasDerivAt g (g' t) t) →
      (∀ t, |g' t| ≤ |t| ^ n / (Nat.factorial n : ℝ)) →
      ∀ x : ℝ, 0 ≤ x → |g x| ≤ x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
    intro g g' hg0 hgd hgb x hx
    have hpoly_d : ∀ t : ℝ, HasDerivAt
        (fun s => s ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
        (t ^ n / (Nat.factorial n : ℝ)) t := by
      intro t
      have h1 := (hasDerivAt_pow (n + 1) t).div_const (Nat.factorial (n + 1) : ℝ)
      refine h1.congr_deriv ?_
      simp only [Nat.add_sub_cancel]
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn1, hfn]
    have hupper : g x ≤ x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
      let h : ℝ → ℝ := fun s => s ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) - g s
      have hh_d : ∀ t : ℝ, HasDerivAt h (t ^ n / (Nat.factorial n : ℝ) - g' t) t :=
        fun t => (hpoly_d t).sub (hgd t)
      have hmono : MonotoneOn h (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hh_d t).continuousAt.continuousWithinAt)
          (fun t _ => (hh_d t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hh_d t).deriv]
            have ht0 : 0 ≤ t := (interior_subset ht : t ∈ Set.Ici 0)
            have hle := (abs_le.mp (hgb t)).2
            rw [abs_of_nonneg ht0] at hle
            linarith)
      have hge := hmono (Set.self_mem_Ici) hx hx
      have hh0 : h 0 = 0 := by simp [h, hg0]
      dsimp only [h] at hge hh0
      linarith
    have hlower : -(x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) ≤ g x := by
      let h : ℝ → ℝ := fun s => s ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) + g s
      have hh_d : ∀ t : ℝ, HasDerivAt h (t ^ n / (Nat.factorial n : ℝ) + g' t) t :=
        fun t => (hpoly_d t).add (hgd t)
      have hmono : MonotoneOn h (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hh_d t).continuousAt.continuousWithinAt)
          (fun t _ => (hh_d t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hh_d t).deriv]
            have ht0 : 0 ≤ t := (interior_subset ht : t ∈ Set.Ici 0)
            have hle := (abs_le.mp (hgb t)).1
            rw [abs_of_nonneg ht0] at hle
            linarith)
      have hge := hmono (Set.self_mem_Ici) hx hx
      have hh0 : h 0 = 0 := by simp [h, hg0]
      dsimp only [h] at hge hh0
      linarith
    exact abs_le.mpr ⟨hlower, hupper⟩
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]; exact hnonneg f f' hf0 hd hb u hu
  · have hneg := hnonneg (fun s => f (-s)) (fun s => -f' (-s))
      (by simp [hf0])
      (fun t => by
        have hcomp : HasDerivAt (fun s => f (-s)) (f' (-t) * (-1)) t :=
          (hd (-t)).comp t (hasDerivAt_neg t)
        exact hcomp.congr_deriv (by ring))
      (fun t => by rw [abs_neg]; simpa [abs_neg] using hb (-t))
      (-u) (neg_nonneg.mpr hu)
    simpa [abs_of_nonpos hu] using hneg

/-- Exact odd Maclaurin remainder for `Real.sin`:
    `|sin u - ∑_{k < m} (-1)^k u^{2k+1}/(2k+1)!| ≤ |u|^{2m+1}/(2m+1)!` for all `m : ℕ`, `u : ℝ`. -/
lemma abs_sin_sub_taylor_le : ∀ (m : ℕ) (u : ℝ),
    |Real.sin u - ∑ k : Fin m,
      (-1 : ℝ) ^ k.val * u ^ (2 * k.val + 1) / (Nat.factorial (2 * k.val + 1) : ℝ)| ≤
    |u| ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)
  | 0, u => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Nat.mul_zero, zero_add,
        pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      exact Real.abs_sin_le_abs
  | m + 1, u => by
      have ih := abs_sin_sub_taylor_le m
      let S_m : ℝ → ℝ := fun t => Real.sin t - ∑ k : Fin m,
        (-1 : ℝ) ^ k.val * t ^ (2 * k.val + 1) / (Nat.factorial (2 * k.val + 1) : ℝ)
      let C_m1 : ℝ → ℝ := fun t => Real.cos t - ∑ k : Fin (m + 1),
        (-1 : ℝ) ^ k.val * t ^ (2 * k.val) / (Nat.factorial (2 * k.val) : ℝ)
      have hC0 : C_m1 0 = 0 := by
        dsimp only [C_m1]
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, Nat.mul_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
          div_one, Real.cos_zero]
        have hrest : ∑ k : Fin m, (-1 : ℝ) ^ k.succ.val * (0 : ℝ) ^ (2 * k.succ.val) /
            (Nat.factorial (2 * k.succ.val) : ℝ) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            simp only [Fin.val_succ]
            rw [zero_pow (by omega : 2 * (k.val + 1) ≠ 0)]; simp
        rw [hrest]; ring
      have hC' : ∀ t : ℝ, HasDerivAt C_m1 (-S_m t) t := by
        intro t
        have hsum_d : HasDerivAt
            (fun s => ∑ k : Fin (m + 1),
              (-1 : ℝ) ^ k.val * s ^ (2 * k.val) / (Nat.factorial (2 * k.val) : ℝ))
            (∑ k : Fin m,
              (-1 : ℝ) ^ (k.val + 1) * t ^ (2 * k.val + 1) /
                (Nat.factorial (2 * k.val + 1) : ℝ)) t := by
          have hsplit : (fun s : ℝ => ∑ k : Fin (m + 1),
              (-1 : ℝ) ^ k.val * s ^ (2 * k.val) / (Nat.factorial (2 * k.val) : ℝ)) =
              fun s => 1 + ∑ k : Fin m,
                (-1 : ℝ) ^ (k.val + 1) * s ^ (2 * k.val + 2) /
                  (Nat.factorial (2 * k.val + 2) : ℝ) := by
            funext s
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, pow_zero, Nat.mul_zero, mul_one, Nat.factorial_zero,
              Nat.cast_one, div_one, Fin.val_succ]
            congr 1
          rw [hsplit]
          have hd_sum : HasDerivAt
              (fun s => ∑ k : Fin m,
                (-1 : ℝ) ^ (k.val + 1) * s ^ (2 * k.val + 2) /
                  (Nat.factorial (2 * k.val + 2) : ℝ))
              (∑ k : Fin m, (-1 : ℝ) ^ (k.val + 1) * t ^ (2 * k.val + 1) /
                (Nat.factorial (2 * k.val + 1) : ℝ)) t := by
            refine HasDerivAt.fun_sum fun k _ => ?_
            have hd := ((hasDerivAt_pow (2 * k.val + 2) t).const_mul
              ((-1 : ℝ) ^ (k.val + 1))).div_const (Nat.factorial (2 * k.val + 2) : ℝ)
            refine hd.congr_deriv ?_
            have hsub : 2 * k.val + 2 - 1 = 2 * k.val + 1 := by omega
            have hfac : Nat.factorial (2 * k.val + 2) =
                (2 * k.val + 2) * Nat.factorial (2 * k.val + 1) := Nat.factorial_succ _
            rw [hsub, hfac, Nat.cast_mul]
            have hne1 : ((2 * k.val + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            have hne2 : (Nat.factorial (2 * k.val + 1) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [hne1, hne2]
          exact ((hasDerivAt_const t (1 : ℝ)).add hd_sum).congr_deriv (zero_add _)
        refine ((Real.hasDerivAt_cos t).sub hsum_d).congr_deriv ?_
        dsimp only [S_m]
        have hneg : ∑ k : Fin m, (-1 : ℝ) ^ (k.val + 1) * t ^ (2 * k.val + 1) /
            (Nat.factorial (2 * k.val + 1) : ℝ) =
            -∑ k : Fin m, (-1 : ℝ) ^ k.val * t ^ (2 * k.val + 1) /
              (Nat.factorial (2 * k.val + 1) : ℝ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
        rw [hneg]; ring
      have hC_bound : ∀ t : ℝ, |C_m1 t| ≤ |t| ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ) :=
        fun t => abs_le_pow_div_fact_of_deriv hC0 hC' (fun s => by rw [abs_neg]; exact ih s) t
      let S_m1 : ℝ → ℝ := fun t => Real.sin t - ∑ k : Fin (m + 1),
        (-1 : ℝ) ^ k.val * t ^ (2 * k.val + 1) / (Nat.factorial (2 * k.val + 1) : ℝ)
      have hS0 : S_m1 0 = 0 := by
        dsimp only [S_m1]
        rw [Real.sin_zero, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun k _ => by
          rw [zero_pow (by omega : 2 * k.val + 1 ≠ 0)]; simp
      have hS' : ∀ t : ℝ, HasDerivAt S_m1 (C_m1 t) t := by
        intro t
        have hd_sum : HasDerivAt
            (fun s => ∑ k : Fin (m + 1),
              (-1 : ℝ) ^ k.val * s ^ (2 * k.val + 1) / (Nat.factorial (2 * k.val + 1) : ℝ))
            (∑ k : Fin (m + 1),
              (-1 : ℝ) ^ k.val * t ^ (2 * k.val) / (Nat.factorial (2 * k.val) : ℝ)) t := by
          refine HasDerivAt.fun_sum fun k _ => ?_
          have hd := ((hasDerivAt_pow (2 * k.val + 1) t).const_mul
            ((-1 : ℝ) ^ k.val)).div_const (Nat.factorial (2 * k.val + 1) : ℝ)
          refine hd.congr_deriv ?_
          have hfac : Nat.factorial (2 * k.val + 1) =
              (2 * k.val + 1) * Nat.factorial (2 * k.val) := Nat.factorial_succ _
          rw [hfac, Nat.cast_mul]
          have hne1 : ((2 * k.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hne2 : (Nat.factorial (2 * k.val) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          simp only [Nat.add_sub_cancel]
          field_simp [hne1, hne2]
        exact (Real.hasDerivAt_sin t).sub hd_sum
      have hres := abs_le_pow_div_fact_of_deriv hS0 hS' hC_bound u
      simpa [S_m1, show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega] using hres

/-- GAW phase-oracle value `f_m(x) = ∑_{r=1}^m a_r (1/s) Im⟨ψ| exp(i s r A(x)) |ψ⟩`. -/
def gawPhaseVal {n M N : ℕ} (G : Fin M → HermitianMat (QubitVec n) ℂ)
    (ψ : Ket (QubitVec n)) (m : ℕ) (s : ℝ) (x : Fin M → Fin N) : ℝ :=
  ∑ r : Fin m, gawWeight m r * (1 / s) *
    Complex.im (vecInner ψ.vec
      (unitaryEvol (hugginsGridOp G x) (-(s * ((r.val + 1 : ℕ) : ℝ))) *ᵥ ψ.vec))

/-- Pointwise operator-norm bound `|gawPhaseVal G ψ m s x| ≤ gawWeightSum m / s`. -/
lemma abs_gawPhaseVal_le {n M N : ℕ} (G : Fin M → HermitianMat (QubitVec n) ℂ)
    (ψ : Ket (QubitVec n)) (m : ℕ) {s : ℝ} (hs : 0 < s) (x : Fin M → Fin N) :
    |gawPhaseVal G ψ m s x| ≤ gawWeightSum m / s := by
  unfold gawPhaseVal gawWeightSum
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  have him : |Complex.im (vecInner ψ.vec
      (unitaryEvol (hugginsGridOp G x) (-(s * ((r.val + 1 : ℕ) : ℝ))) *ᵥ ψ.vec))| ≤ 1 := by
    have h1 : |Complex.im (vecInner ψ.vec
        (unitaryEvol (hugginsGridOp G x) (-(s * ((r.val + 1 : ℕ) : ℝ))) *ᵥ ψ.vec))| ≤
        ‖vecInner ψ.vec
          (unitaryEvol (hugginsGridOp G x) (-(s * ((r.val + 1 : ℕ) : ℝ))) *ᵥ ψ.vec)‖ :=
      Complex.abs_im_le_norm _
    have h2 := norm_vecInner_le ψ.vec
      (unitaryEvol (hugginsGridOp G x) (-(s * ((r.val + 1 : ℕ) : ℝ))) *ᵥ ψ.vec)
    have h3 := vecNorm_mulVec_le
      (unitaryEvol (hugginsGridOp G x) (-(s * ((r.val + 1 : ℕ) : ℝ)))) ψ.vec
    have h4 := unitaryEvol_norm_le_one (hugginsGridOp G x) (-(s * ((r.val + 1 : ℕ) : ℝ)))
    calc _ ≤ ‖vecInner ψ.vec _‖ := h1
      _ ≤ vecNorm ψ.vec * vecNorm _ := h2
      _ ≤ vecNorm ψ.vec * (‖unitaryEvol _ _‖ * vecNorm ψ.vec) :=
          mul_le_mul_of_nonneg_left h3 (vecNorm_nonneg _)
      _ = ‖unitaryEvol _ _‖ := by rw [vecNorm_ket]; ring
      _ ≤ 1 := h4
  rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hs), mul_one_div]
  calc |gawWeight m r| / s * |Complex.im _|
      ≤ |gawWeight m r| / s * 1 := mul_le_mul_of_nonneg_left him (by positivity)
    _ = |gawWeight m r| / s := mul_one _

/-- Pointwise spectral error bound for `gawPhaseVal` against `⟨ψ| A(x) |ψ⟩`. -/
private lemma abs_gawPhaseVal_sub_exp_le {n M N : ℕ}
    (G : Fin M → HermitianMat (QubitVec n) ℂ) (ψ : Ket (QubitVec n))
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) (x : Fin M → Fin N) :
    |gawPhaseVal G ψ m s x - (MState.pure ψ).exp_val (hugginsGridOp G x)| ≤
      (s ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ)) * (2 * (m : ℝ) * (m : ℝ) ^ (2 * m)) *
        (∑ k : QubitVec n,
          spectralWeight (hugginsGridOp G x) ψ k *
            |(hugginsGridOp G x).H.eigenvalues k| ^ (2 * m + 1)) := by
  let A := hugginsGridOp G x
  let ev := A.H.eigenvalues
  let p := spectralWeight A ψ
  have h1d : ∀ lam : ℝ,
      |(∑ r : Fin m, gawWeight m r * (1 / s) * Real.sin (s * ((r.val + 1 : ℕ) : ℝ) * lam)) -
        lam| ≤
      (s ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ)) * (2 * (m : ℝ) * (m : ℝ) ^ (2 * m)) *
        |lam| ^ (2 * m + 1) := by
    intro lam
    let P_tay : ℝ → ℝ := fun u => ∑ k : Fin m,
      (-1 : ℝ) ^ k.val * u ^ (2 * k.val + 1) / (Nat.factorial (2 * k.val + 1) : ℝ)
    have hpoly_cancel : ∑ r : Fin m,
        gawWeight m r * (1 / s) * P_tay (s * ((r.val + 1 : ℕ) : ℝ) * lam) = lam := by
      have hrearr : ∑ r : Fin m,
          gawWeight m r * (1 / s) * P_tay (s * ((r.val + 1 : ℕ) : ℝ) * lam) =
          ∑ k : Fin m,
            ((-1 : ℝ) ^ k.val * s ^ (2 * k.val) * lam ^ (2 * k.val + 1) /
              (Nat.factorial (2 * k.val + 1) : ℝ)) *
            (∑ r : Fin m, gawWeight m r * ((r.val + 1 : ℕ) : ℝ) ^ (2 * k.val + 1)) := by
        simp only [P_tay, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_pow, mul_pow, pow_succ s (2 * k.val)]
        field_simp [hs.ne']
      rw [hrearr]
      have hmoms : ∀ k : Fin m,
          ∑ r : Fin m, gawWeight m r * ((r.val + 1 : ℕ) : ℝ) ^ (2 * k.val + 1) =
            if k.val = 0 then 1 else 0 := fun k => gawWeight_moment_eq hm k.isLt
      simp_rw [hmoms]
      rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
      · simp
      · intro k _ hk0
        have hv : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
        rw [ite_eq_right hv, mul_zero]
      · simp
    have hdiff : (∑ r : Fin m, gawWeight m r * (1 / s) *
          Real.sin (s * ((r.val + 1 : ℕ) : ℝ) * lam)) - lam =
        ∑ r : Fin m, gawWeight m r * (1 / s) *
          (Real.sin (s * ((r.val + 1 : ℕ) : ℝ) * lam) -
            P_tay (s * ((r.val + 1 : ℕ) : ℝ) * lam)) := by
      calc (∑ r : Fin m, gawWeight m r * (1 / s) * Real.sin (s * ((r.val + 1 : ℕ) : ℝ) * lam)) - lam
          = (∑ r : Fin m, gawWeight m r * (1 / s) * Real.sin (s * ((r.val + 1 : ℕ) : ℝ) * lam)) -
            (∑ r : Fin m, gawWeight m r * (1 / s) * P_tay (s * ((r.val + 1 : ℕ) : ℝ) * lam)) := by
            rw [hpoly_cancel]
        _ = ∑ r : Fin m, gawWeight m r * (1 / s) *
              (Real.sin (s * ((r.val + 1 : ℕ) : ℝ) * lam) -
                P_tay (s * ((r.val + 1 : ℕ) : ℝ) * lam)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => by ring
    rw [hdiff]
    have hrem : ∀ r : Fin m,
        |gawWeight m r * (1 / s) * (Real.sin (s * ((r.val + 1 : ℕ) : ℝ) * lam) -
          P_tay (s * ((r.val + 1 : ℕ) : ℝ) * lam))| ≤
        (s ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ)) * (2 * (m : ℝ) ^ (2 * m)) *
          |lam| ^ (2 * m + 1) := by
      intro r
      have hr_pos : (0 : ℝ) < ((r.val + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hr_le : ((r.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast r.isLt
      have htay := abs_sin_sub_taylor_le m (s * ((r.val + 1 : ℕ) : ℝ) * lam)
      have habs_arg : |s * ((r.val + 1 : ℕ) : ℝ) * lam| ^ (2 * m + 1) =
          s * s ^ (2 * m) * (((r.val + 1 : ℕ) : ℝ) * ((r.val + 1 : ℕ) : ℝ) ^ (2 * m)) *
            |lam| ^ (2 * m + 1) := by
        rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_pos hr_pos, mul_pow, mul_pow,
          pow_succ' s, pow_succ' ((r.val + 1 : ℕ) : ℝ)]
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hs)]
      have h1 : |gawWeight m r| * (1 / s) *
          |Real.sin (s * ((r.val + 1 : ℕ) : ℝ) * lam) - P_tay (s * ((r.val + 1 : ℕ) : ℝ) * lam)| ≤
          (2 / ((r.val + 1 : ℕ) : ℝ)) * (1 / s) *
            (|s * ((r.val + 1 : ℕ) : ℝ) * lam| ^ (2 * m + 1) /
              (Nat.factorial (2 * m + 1) : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (gawWeight_abs_le m r) (by positivity))
          htay (abs_nonneg _) (by positivity)
      rw [habs_arg] at h1
      have hsimp : (2 / ((r.val + 1 : ℕ) : ℝ)) * (1 / s) *
          (s * s ^ (2 * m) * (((r.val + 1 : ℕ) : ℝ) * ((r.val + 1 : ℕ) : ℝ) ^ (2 * m)) *
            |lam| ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) =
          (s ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ)) *
            (2 * ((r.val + 1 : ℕ) : ℝ) ^ (2 * m)) * |lam| ^ (2 * m + 1) := by
        field_simp [hs.ne', hr_pos.ne']
      rw [hsimp] at h1
      have hpow_le : ((r.val + 1 : ℕ) : ℝ) ^ (2 * m) ≤ (m : ℝ) ^ (2 * m) :=
        pow_le_pow_left₀ hr_pos.le hr_le (2 * m)
      exact h1.trans (by gcongr)
    calc |∑ r : Fin m, _|
        ≤ ∑ r : Fin m, |gawWeight m r * (1 / s) * (Real.sin _ - P_tay _)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin m, (s ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ)) *
            (2 * (m : ℝ) ^ (2 * m)) * |lam| ^ (2 * m + 1) :=
          Finset.sum_le_sum fun r _ => hrem r
      _ = (s ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ)) * (2 * (m : ℝ) * (m : ℝ) ^ (2 * m)) *
            |lam| ^ (2 * m + 1) := by simp; ring
  have hgaw_spec : gawPhaseVal G ψ m s x =
      ∑ k : QubitVec n, p k *
        (∑ r : Fin m, gawWeight m r * (1 / s) * Real.sin (s * ((r.val + 1 : ℕ) : ℝ) * ev k)) := by
    unfold gawPhaseVal
    simp_rw [spectral_unitaryEvol_neg_im, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun r _ => by dsimp only [p, ev, A]; ring
  rw [hgaw_spec, spectral_exp_val]
  rw [← Finset.sum_sub_distrib]
  have hfac : ∀ k : QubitVec n,
      p k * (∑ r : Fin m, gawWeight m r * (1 / s) *
        Real.sin (s * ((r.val + 1 : ℕ) : ℝ) * ev k)) -
      spectralWeight (hugginsGridOp G x) ψ k * (hugginsGridOp G x).H.eigenvalues k =
      p k * ((∑ r : Fin m, gawWeight m r * (1 / s) *
        Real.sin (s * ((r.val + 1 : ℕ) : ℝ) * ev k)) - ev k) := fun k => by
    dsimp only [p, ev, A]; ring
  simp_rw [hfac]
  calc |∑ k : QubitVec n, p k * _|
      ≤ ∑ k : QubitVec n, |p k * _| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : QubitVec n, p k * |(∑ r : Fin m, _) - ev k| := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (spectralWeight_nonneg A ψ k)]
    _ ≤ ∑ k : QubitVec n, p k *
          ((s ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ)) * (2 * (m : ℝ) * (m : ℝ) ^ (2 * m)) *
            |ev k| ^ (2 * m + 1)) :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (h1d (ev k)) (spectralWeight_nonneg A ψ k)
    _ = (s ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ)) * (2 * (m : ℝ) * (m : ℝ) ^ (2 * m)) *
          (∑ k : QubitVec n, p k * |ev k| ^ (2 * m + 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring

/-- **Grid-averaged `L1` GAW phase-oracle error bound:**
    With step size `s = 1 / (2 * m * muL2)`, the non-commuting pairing moment bound
    cancels `m^{2m}` and `(2m + 1)!! / (2m + 1)!` cleanly without Stirling, giving
    `N^{-M} ∑_{x ∈ G_N^M} |gawPhaseVal G ψ m s x - ∑_j x_j ⟨G_j⟩_ψ| ≤ muL2 / 2^{4m}`. -/
theorem gaw_grid_L1_error_le {n M N : ℕ} (hN : 1 ≤ N)
    (G : Fin M → HermitianMat (QubitVec n) ℂ) (μ : Fin M → ℝ)
    (hG : ∀ j : Fin M, ‖(G j).mat‖ ≤ μ j) (hμ : ∀ j : Fin M, 0 ≤ μ j)
    (hmu_pos : 0 < Real.sqrt (∑ j : Fin M, (μ j) ^ 2))
    (ψ : Ket (QubitVec n)) {m : ℕ} (hm : 1 ≤ m) :
    let muL2 := Real.sqrt (∑ j : Fin M, (μ j) ^ 2)
    let s := 1 / (2 * (m : ℝ) * muL2)
    ((N : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Fin N,
      |gawPhaseVal G ψ m s x - ∑ j : Fin M, hugginsGridPt N (x j) * (MState.pure ψ).exp_val (G j)| ≤
    muL2 / (2 : ℝ) ^ (4 * m) := by
  intro muL2 s
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ M := by positivity
  -- Step 1: Bound the grid-averaged `(2m + 1)`-th absolute spectral moment via Cauchy–Schwarz
  -- on `(x, k)` and `noncomm_grid_even_moment_le` at orders `m` and `m + 1`.
  let w : (Fin M → Fin N) × QubitVec n → ℝ := fun q =>
    ((N : ℝ) ^ M)⁻¹ * spectralWeight (hugginsGridOp G q.1) ψ q.2
  have hw_nn : ∀ q, 0 ≤ w q := fun q =>
    mul_nonneg (inv_nonneg.mpr hN_pos.le) (spectralWeight_nonneg _ _ _)
  let ev : (Fin M → Fin N) × QubitVec n → ℝ := fun q =>
    (hugginsGridOp G q.1).H.eigenvalues q.2
  have hcs_sq :
      (∑ q : (Fin M → Fin N) × QubitVec n, w q * |ev q| ^ (2 * m + 1)) ^ 2 ≤
      (∑ q : (Fin M → Fin N) × QubitVec n, w q * (ev q) ^ (2 * m)) *
      (∑ q : (Fin M → Fin N) × QubitVec n, w q * (ev q) ^ (2 * (m + 1))) := by
    let u : (Fin M → Fin N) × QubitVec n → ℝ := fun q => Real.sqrt (w q) * |ev q| ^ m
    let v : (Fin M → Fin N) × QubitVec n → ℝ := fun q => Real.sqrt (w q) * |ev q| ^ (m + 1)
    have hprod_uv : ∀ q, u q * v q = w q * |ev q| ^ (2 * m + 1) := by
      intro q
      dsimp only [u, v]
      have hsq : Real.sqrt (w q) * Real.sqrt (w q) = w q := Real.mul_self_sqrt (hw_nn q)
      have hpow : |ev q| ^ m * |ev q| ^ (m + 1) = |ev q| ^ (2 * m + 1) := by
        rw [← pow_add, show m + (m + 1) = 2 * m + 1 by omega]
      calc (Real.sqrt (w q) * |ev q| ^ m) * (Real.sqrt (w q) * |ev q| ^ (m + 1))
          = (Real.sqrt (w q) * Real.sqrt (w q)) * (|ev q| ^ m * |ev q| ^ (m + 1)) := by ring
        _ = w q * |ev q| ^ (2 * m + 1) := by rw [hsq, hpow]
    have hu_sq : ∀ q, (u q) ^ 2 = w q * (ev q) ^ (2 * m) := by
      intro q
      dsimp only [u]
      rw [mul_pow, Real.sq_sqrt (hw_nn q), ← pow_mul, mul_comm m 2, pow_mul, sq_abs, ← pow_mul]
    have hv_sq : ∀ q, (v q) ^ 2 = w q * (ev q) ^ (2 * (m + 1)) := by
      intro q
      dsimp only [v]
      rw [mul_pow, Real.sq_sqrt (hw_nn q), ← pow_mul, mul_comm (m + 1) 2, pow_mul, sq_abs, ← pow_mul]
    simp_rw [← hprod_uv, ← hu_sq, ← hv_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have heven_eq : ∀ r : ℕ,
      ∑ q : (Fin M → Fin N) × QubitVec n, w q * (ev q) ^ (2 * r) =
      ((N : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Fin N,
        (vecInner ψ.vec ((hugginsGridOp G x).mat ^ (2 * r) *ᵥ ψ.vec)).re := by
    intro r
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [spectral_pow_re, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [w, ev]; ring
  have hmom_m : ∑ q : (Fin M → Fin N) × QubitVec n, w q * (ev q) ^ (2 * m) ≤
      (oddDoubleFact (m + 1) : ℝ) * (muL2 / 2) ^ (2 * m) := by
    rw [heven_eq m]
    have h1 := noncomm_grid_even_moment_le hN G μ hG hμ ψ m
    have h2 : (oddDoubleFact m : ℝ) ≤ (oddDoubleFact (m + 1) : ℝ) := by
      exact_mod_cast oddDoubleFact_le_succ m
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hmom_m1 : ∑ q : (Fin M → Fin N) × QubitVec n, w q * (ev q) ^ (2 * (m + 1)) ≤
      (oddDoubleFact (m + 1) : ℝ) * (muL2 / 2) ^ (2 * (m + 1)) := by
    rw [heven_eq (m + 1)]
    exact noncomm_grid_even_moment_le hN G μ hG hμ ψ (m + 1)
  have hmom_nn_m : 0 ≤ ∑ q : (Fin M → Fin N) × QubitVec n, w q * (ev q) ^ (2 * m) :=
    Finset.sum_nonneg fun q _ => mul_nonneg (hw_nn q) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
  have hmom_nn_m1 : 0 ≤ ∑ q : (Fin M → Fin N) × QubitVec n, w q * (ev q) ^ (2 * (m + 1)) :=
    Finset.sum_nonneg fun q _ => mul_nonneg (hw_nn q) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
  have hodd_mom_le : ∑ q : (Fin M → Fin N) × QubitVec n, w q * |ev q| ^ (2 * m + 1) ≤
      (oddDoubleFact (m + 1) : ℝ) * (muL2 / 2) ^ (2 * m + 1) := by
    have hsq_le : (∑ q : (Fin M → Fin N) × QubitVec n, w q * |ev q| ^ (2 * m + 1)) ^ 2 ≤
        ((oddDoubleFact (m + 1) : ℝ) * (muL2 / 2) ^ (2 * m + 1)) ^ 2 := by
      calc (∑ q, w q * |ev q| ^ (2 * m + 1)) ^ 2
          ≤ (∑ q, w q * (ev q) ^ (2 * m)) * (∑ q, w q * (ev q) ^ (2 * (m + 1))) := hcs_sq
        _ ≤ ((oddDoubleFact (m + 1) : ℝ) * (muL2 / 2) ^ (2 * m)) *
            ((oddDoubleFact (m + 1) : ℝ) * (muL2 / 2) ^ (2 * (m + 1))) :=
            mul_le_mul hmom_m hmom_m1 hmom_nn_m1 (by positivity)
        _ = ((oddDoubleFact (m + 1) : ℝ) * (muL2 / 2) ^ (2 * m + 1)) ^ 2 := by
            rw [mul_pow, ← pow_mul, show (2 * m + 1) * 2 = 2 * m + 2 * (m + 1) by omega, pow_add]
            ring
    have hrhs_nn : 0 ≤ (oddDoubleFact (m + 1) : ℝ) * (muL2 / 2) ^ (2 * m + 1) := by positivity
    have hlhs_nn : 0 ≤ ∑ q : (Fin M → Fin N) × QubitVec n, w q * |ev q| ^ (2 * m + 1) :=
      Finset.sum_nonneg fun q _ => mul_nonneg (hw_nn q) (pow_nonneg (abs_nonneg _) _)
    nlinarith
  -- Step 2: Plug pointwise GAW error into the grid average and cancel algebraically.
  have havg_le : ((N : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Fin N,
      |gawPhaseVal G ψ m s x - ∑ j : Fin M, hugginsGridPt N (x j) * (MState.pure ψ).exp_val (G j)| ≤
      (s ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ)) * (2 * (m : ℝ) * (m : ℝ) ^ (2 * m)) *
        ((oddDoubleFact (m + 1) : ℝ) * (muL2 / 2) ^ (2 * m + 1)) := by
    have hpt : ∀ x : Fin M → Fin N,
        |gawPhaseVal G ψ m s x -
          ∑ j : Fin M, hugginsGridPt N (x j) * (MState.pure ψ).exp_val (G j)| ≤
        (s ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ)) * (2 * (m : ℝ) * (m : ℝ) ^ (2 * m)) *
          (∑ k : QubitVec n, spectralWeight (hugginsGridOp G x) ψ k *
            |(hugginsGridOp G x).H.eigenvalues k| ^ (2 * m + 1)) := by
      intro x
      rw [← hugginsGridOp_exp_val G x ψ]
      exact abs_gawPhaseVal_sub_exp_le G ψ hm hs_pos x
    have hsum_eq : ((N : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Fin N,
        (∑ k : QubitVec n, spectralWeight (hugginsGridOp G x) ψ k *
          |(hugginsGridOp G x).H.eigenvalues k| ^ (2 * m + 1)) =
        ∑ q : (Fin M → Fin N) × QubitVec n, w q * |ev q| ^ (2 * m + 1) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [w, ev]; ring
    calc ((N : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Fin N, _
        ≤ ((N : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Fin N,
            ((s ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ)) * (2 * (m : ℝ) * (m : ℝ) ^ (2 * m)) *
              (∑ k : QubitVec n, spectralWeight (hugginsGridOp G x) ψ k *
                |(hugginsGridOp G x).H.eigenvalues k| ^ (2 * m + 1))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
      _ = (s ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ)) * (2 * (m : ℝ) * (m : ℝ) ^ (2 * m)) *
            (((N : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Fin N,
              ∑ k : QubitVec n, spectralWeight (hugginsGridOp G x) ψ k *
                |(hugginsGridOp G x).H.eigenvalues k| ^ (2 * m + 1)) := by
          rw [← Finset.mul_sum]; ring
      _ = (s ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ)) * (2 * (m : ℝ) * (m : ℝ) ^ (2 * m)) *
            (∑ q : (Fin M → Fin N) × QubitVec n, w q * |ev q| ^ (2 * m + 1)) := by
          rw [hsum_eq]
      _ ≤ _ := mul_le_mul_of_nonneg_left hodd_mom_le (by positivity)
  -- Step 3: Exact algebraic cancellation using `(2m+1)! = (2m+1)!! * 2^m * m!` and `m ≤ 2^m`.
  have hfac_id : (Nat.factorial (2 * m + 1) : ℝ) =
      (oddDoubleFact (m + 1) : ℝ) * (2 : ℝ) ^ m * (Nat.factorial m : ℝ) := by
    exact_mod_cast (oddDoubleFact_mul_two_pow_mul_fact m).symm
  have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by
    exact_mod_cast Nat.factorial_pos m
  have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hsimp : (s ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ)) * (2 * (m : ℝ) * (m : ℝ) ^ (2 * m)) *
      ((oddDoubleFact (m + 1) : ℝ) * (muL2 / 2) ^ (2 * m + 1)) =
      (m : ℝ) * muL2 / ((2 : ℝ) ^ (5 * m) * (Nat.factorial m : ℝ)) := by
    rw [hfac_id]
    dsimp only [s]
    have hodd_ne : (oddDoubleFact (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (oddDoubleFact_pos _).ne'
    have hfm_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hpow5 : (2 : ℝ) ^ (5 * m) = (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ m * (2 : ℝ) ^ (2 * m) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [_root_.one_div_pow, mul_pow, mul_pow, div_pow, pow_succ muL2, pow_succ (2 : ℝ), hpow5]
    have hmu_pow_ne : muL2 ^ (2 * m) ≠ 0 := pow_ne_zero _ hmu_pos.ne'
    field_simp [hm_pos.ne', hmu_pos.ne', hmu_pow_ne, hodd_ne, hfm_ne]
  have hfinal : (m : ℝ) * muL2 / ((2 : ℝ) ^ (5 * m) * (Nat.factorial m : ℝ)) ≤
      muL2 / (2 : ℝ) ^ (4 * m) := by
    have hpow_split : (2 : ℝ) ^ (5 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ (4 * m) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_split, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (m : ℝ) * 1 ≤ (2 : ℝ) ^ m * (Nat.factorial m : ℝ) :=
      mul_le_mul hm_le_pow hfac_ge1 zero_le_one (by positivity)
    have h2 : (m : ℝ) * (muL2 * (2 : ℝ) ^ (4 * m)) ≤
        ((2 : ℝ) ^ m * (Nat.factorial m : ℝ)) * (muL2 * (2 : ℝ) ^ (4 * m)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  exact havg_le.trans (by rw [hsimp]; exact hfinal)

end SpectralAndGAWError

/-! ## Section 4: Product Inverse QFT, Generalized Fejér Tail & `L2` Perturbation -/

section ProductInvQFTAndFejer

private lemma sqrt_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (M : ℕ) :
    Real.sqrt (x ^ M) = (Real.sqrt x) ^ M := by
  rw [Real.sqrt_eq_iff_eq_sq (pow_nonneg hx M) (pow_nonneg (Real.sqrt_nonneg x) M),
    ← pow_mul, mul_comm M 2, pow_mul, Real.sq_sqrt hx]

/-- Uniform superposition ket `N^{-M/2} ∑_{x : Fin M → Fin N} |x⟩` on the `M`-dimensional grid. -/
def hugginsUniformKet (M N : ℕ) (hN : 1 ≤ N) : Ket (Fin M → Fin N) :=
  ⟨fun _ => (((Real.sqrt ((N : ℝ) ^ M))⁻¹ : ℝ) : ℂ), by
    have hpos : (0 : ℝ) < (N : ℝ) ^ M := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt hpos.le, Nat.cast_pow]
    exact mul_inv_cancel₀ hpos.ne'⟩

/-- `M`-fold product inverse QFT unitary on `Fin M → Fin N`:
    `(hugginsInvQFT M N) k x = ∏_j N^{-1/2} exp(-2π i k_j x_j / N)`. -/
def hugginsInvQFT (M N : ℕ) : Matrix (Fin M → Fin N) (Fin M → Fin N) ℂ :=
  Matrix.of fun k x =>
    ∏ j : Fin M,
      (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp ((-(2 * Real.pi * ((k j).val : ℝ) * ((x j).val : ℝ) / (N : ℝ)) : ℝ) * Complex.I)

/-- 1D inverse QFT column orthogonality on `Fin N`. -/
private lemma invQFT1D_ortho {N : ℕ} (hN : 1 ≤ N) (x₁ x₂ : Fin N) :
    ∑ y : Fin N,
      star ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp ((-(2 * Real.pi * (y.val : ℝ) * (x₁.val : ℝ) / (N : ℝ)) : ℝ) * Complex.I)) *
      ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp ((-(2 * Real.pi * (y.val : ℝ) * (x₂.val : ℝ) / (N : ℝ)) : ℝ) * Complex.I)) =
    if x₁ = x₂ then 1 else 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hterm : ∀ y : Fin N,
      star ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp ((-(2 * Real.pi * (y.val : ℝ) * (x₁.val : ℝ) / (N : ℝ)) : ℝ) * Complex.I)) *
      ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp ((-(2 * Real.pi * (y.val : ℝ) * (x₂.val : ℝ) / (N : ℝ)) : ℝ) * Complex.I)) =
      ((N : ℂ)⁻¹) *
        (Complex.exp (((2 * Real.pi * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (N : ℝ)) : ℝ) * Complex.I)) ^
          y.val := by
    intro y
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    have hsq : (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) = (N : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt hNpos.le, Complex.ofReal_inv,
        Complex.ofReal_natCast]
    have hexp : Complex.exp ((-(2 * Real.pi * (y.val : ℝ) * (x₁.val : ℝ) / (N : ℝ)) : ℝ) * -Complex.I) *
        Complex.exp ((-(2 * Real.pi * (y.val : ℝ) * (x₂.val : ℝ) / (N : ℝ)) : ℝ) * Complex.I) =
        (Complex.exp (((2 * Real.pi * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (N : ℝ)) : ℝ) * Complex.I)) ^
          y.val := by
      rw [← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    calc Complex.exp ((-(2 * Real.pi * (y.val : ℝ) * (x₁.val : ℝ) / (N : ℝ)) : ℝ) * -Complex.I) *
            (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
            Complex.exp ((-(2 * Real.pi * (y.val : ℝ) * (x₂.val : ℝ) / (N : ℝ)) : ℝ) * Complex.I))
        = ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ)) *
          (Complex.exp ((-(2 * Real.pi * (y.val : ℝ) * (x₁.val : ℝ) / (N : ℝ)) : ℝ) * -Complex.I) *
            Complex.exp ((-(2 * Real.pi * (y.val : ℝ) * (x₂.val : ℝ) / (N : ℝ)) : ℝ) * Complex.I)) := by
          ring
      _ = (N : ℂ)⁻¹ * _ := by rw [hsq, hexp]
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases h : x₁ = x₂
  · subst h
    simp [Finset.sum_const, Finset.card_univ, inv_mul_cancel₀ hNne]
  · rw [ite_eq_right h]
    set ω := Complex.exp (((2 * Real.pi * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (N : ℝ)) : ℝ) * Complex.I)
    have hωN : ω ^ N = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (((2 * Real.pi * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (N : ℝ)) : ℝ) * Complex.I) =
          (((x₁.val : ℤ) - (x₂.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hNne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have him := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, Complex.intCast_im,
        Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
      have hdiv : ((x₁.val : ℝ) - (x₂.val : ℝ)) / (N : ℝ) = (k : ℝ) := by
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have hmul : (2 * Real.pi) * (((x₁.val : ℝ) - (x₂.val : ℝ)) / (N : ℝ)) =
            (2 * Real.pi) * (k : ℝ) := by
          rw [← mul_div_assoc]; linarith
        exact mul_left_cancel₀ h2pi hmul
      have hlt : |((x₁.val : ℝ) - (x₂.val : ℝ)) / (N : ℝ)| < 1 := by
        rw [abs_div, abs_of_pos hNpos, div_lt_one hNpos, abs_lt]
        have hx1 : (x₁.val : ℝ) < (N : ℝ) := by exact_mod_cast x₁.isLt
        have hx2 : (x₂.val : ℝ) < (N : ℝ) := by exact_mod_cast x₂.isLt
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) x₁.val, Nat.cast_nonneg (α := ℝ) x₂.val]
      rw [hdiv, ← Int.cast_abs] at hlt
      have hk1 : |k| < 1 := by exact_mod_cast hlt
      have hk0 : k = 0 := by rcases abs_lt.mp hk1 with ⟨ha, hb⟩; omega
      subst hk0
      simp only [Int.cast_zero, div_eq_zero_iff, hNpos.ne', or_false, sub_eq_zero] at hdiv
      exact h (Fin.ext (by exact_mod_cast hdiv))
    have hgeom : (ω - 1) * ∑ y : Fin N, ω ^ y.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun n => ω ^ n), mul_comm, geom_sum_mul, hωN, sub_self]
    have hsum0 : ∑ y : Fin N, ω ^ y.val = 0 :=
      (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hω_ne)
    rw [hsum0, mul_zero]

lemma hugginsInvQFT_unitary {M N : ℕ} (hN : 1 ≤ N) :
    hugginsInvQFT M N ∈ Matrix.unitaryGroup (Fin M → Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x₁ x₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hugginsInvQFT, Matrix.of_apply,
    Matrix.one_apply, star_prod]
  have hcomb : ∀ y : Fin M → Fin N,
      (∏ j : Fin M, star ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp ((-(2 * Real.pi * ((y j).val : ℝ) * ((x₁ j).val : ℝ) / (N : ℝ)) : ℝ) * Complex.I))) *
      (∏ j : Fin M, ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp ((-(2 * Real.pi * ((y j).val : ℝ) * ((x₂ j).val : ℝ) / (N : ℝ)) : ℝ) * Complex.I))) =
      ∏ j : Fin M,
        star ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp ((-(2 * Real.pi * ((y j).val : ℝ) * ((x₁ j).val : ℝ) / (N : ℝ)) : ℝ) * Complex.I)) *
        ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp ((-(2 * Real.pi * ((y j).val : ℝ) * ((x₂ j).val : ℝ) / (N : ℝ)) : ℝ) * Complex.I)) :=
    fun y => (Finset.prod_mul_distrib).symm
  simp_rw [hcomb]
  have hps := Fintype.prod_sum (fun (j : Fin M) (u : Fin N) =>
    star ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp ((-(2 * Real.pi * (u.val : ℝ) * ((x₁ j).val : ℝ) / (N : ℝ)) : ℝ) * Complex.I)) *
    ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp ((-(2 * Real.pi * (u.val : ℝ) * ((x₂ j).val : ℝ) / (N : ℝ)) : ℝ) * Complex.I)))
  rw [← hps]
  simp_rw [invQFT1D_ortho hN]
  by_cases h : x₁ = x₂
  · subst h; simp
  · rw [ite_eq_right h]
    have hne : ∃ j : Fin M, x₁ j ≠ x₂ j := Function.ne_iff.mp h
    rcases hne with ⟨j₀, hj₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)

/-- `(hugginsInvQFT M N)ᴴ` prepares `hugginsUniformKet M N` directly from `|0⟩`. -/
lemma hugginsInvQFT_adj_zero {M N : ℕ} (hN : 1 ≤ N) :
    (hugginsInvQFT M N)ᴴ *ᵥ (stdBasisKet (Fin M → Fin N) (fun _ => ⟨0, hN⟩)).vec =
      (hugginsUniformKet M N hN).vec := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, stdBasisKet, hugginsUniformKet]
  rw [Finset.sum_eq_single (fun _ : Fin M => (⟨0, hN⟩ : Fin N))]
  · simp only [↓reduceIte, mul_one, hugginsInvQFT, Matrix.of_apply, Nat.cast_zero,
      mul_zero, zero_mul, zero_div, neg_zero, Complex.ofReal_zero, Complex.exp_zero,
      Complex.star_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [map_pow, Complex.conj_ofReal, ← Complex.ofReal_pow, inv_pow,
      ← sqrt_pow_of_nonneg (Nat.cast_nonneg N) M]
  · intro y _ hy; simp [hy]
  · simp

/-- Exact normalization of the 1D Fejér kernel: `∑_{y : Fin N} fejerKernel N θ y = 1`. -/
lemma sum_fejerKernel_eq_one {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    ∑ y : Fin N, fejerKernel N θ y = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let U : Matrix (Fin 1 → Fin N) (Fin 1 → Fin N) ℂ := hugginsInvQFT 1 N
  have hU : U ∈ Matrix.unitaryGroup (Fin 1 → Fin N) ℂ := hugginsInvQFT_unitary hN
  let v : (Fin 1 → Fin N) → ℂ := fun x =>
    (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * ((x 0).val : ℝ) * θ : ℝ) : ℂ) * Complex.I)
  have hv_norm : vecNormSq v = 1 := by
    unfold vecNormSq
    have hpt : ∀ x : Fin 1 → Fin N, ‖v x‖ ^ 2 = (N : ℝ)⁻¹ := by
      intro x
      dsimp only [v]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        Complex.norm_exp_ofReal_mul_I, mul_one, inv_pow, Real.sq_sqrt hNpos.le]
    simp_rw [hpt]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Fintype.card_fin, pow_one, nsmul_eq_mul]
    exact mul_inv_cancel₀ hNpos.ne'
  have hUv_norm : vecNormSq (U *ᵥ v) = 1 := by
    rw [vecNormSq_unitary_mulVec hU v, hv_norm]
  have hUv_entry : ∀ y : Fin N,
      ‖(U *ᵥ v) (fun _ => y)‖ ^ 2 = fejerKernel N θ y := by
    intro y
    have hmul : (U *ᵥ v) (fun _ => y) =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ a : Fin N,
          Complex.exp ((2 * Real.pi * (a.val : ℝ) * (θ - (y.val : ℝ) / (N : ℝ)) : ℝ) * Complex.I) := by
      simp only [Matrix.mulVec, dotProduct, U, hugginsInvQFT, Matrix.of_apply, v,
        Fin.prod_univ_one]
      let e : Fin N ≃ (Fin 1 → Fin N) :=
        { toFun := fun a _ => a
          invFun := fun f => f 0
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun i => by rw [Fin.eq_zero i] }
      rw [← Equiv.sum_comp e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsq : (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) =
          (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt hNpos.le]
      have hexp :
          Complex.exp ((-(2 * Real.pi * (y.val : ℝ) * (a.val : ℝ) / (N : ℝ)) : ℝ) * Complex.I) *
          Complex.exp (((2 * Real.pi * (a.val : ℝ) * θ : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((2 * Real.pi * (a.val : ℝ) * (θ - (y.val : ℝ) / (N : ℝ)) : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      dsimp only [e]
      calc (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
              Complex.exp ((-(2 * Real.pi * (y.val : ℝ) * (a.val : ℝ) / (N : ℝ)) : ℝ) * Complex.I) *
            ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * (a.val : ℝ) * θ : ℝ) : ℂ) * Complex.I))
          = ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ)) *
            (Complex.exp ((-(2 * Real.pi * (y.val : ℝ) * (a.val : ℝ) / (N : ℝ)) : ℝ) * Complex.I) *
              Complex.exp (((2 * Real.pi * (a.val : ℝ) * θ : ℝ) : ℂ) * Complex.I)) := by ring
        _ = (((N : ℝ)⁻¹ : ℝ) : ℂ) * _ := by rw [hsq, hexp]
    rw [hmul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos),
      inv_mul_eq_div]
    rfl
  let e : Fin N ≃ (Fin 1 → Fin N) :=
    { toFun := fun y _ => y
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => by rw [Fin.eq_zero i] }
  rw [← hUv_norm]
  unfold vecNormSq
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ => (hUv_entry y).symm

/-- Generalized Fejér tail bound at arbitrary integer radius `c ≥ 2`:
    `∑_{y : circArcDist(y/N, θ) > c/N} K_N(θ, y) ≤ 1 / (2 * (c - 1))`. -/
lemma fejer_single_tail_radius {N c : ℕ} (hN : 1 ≤ N) (hc : 2 ≤ c) (θ : ℝ) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin N =>
        (c : ℝ) / (N : ℝ) < circArcDist ((y.val : ℝ) / (N : ℝ)) θ),
      fejerKernel N θ y ≤ 1 / (2 * ((c : ℝ) - 1)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let bad := Finset.univ.filter (fun y : Fin N =>
    (c : ℝ) / (N : ℝ) < circArcDist ((y.val : ℝ) / (N : ℝ)) θ)
  let bucket : Fin N → ℕ := fun y => Nat.floor ((N : ℝ) * circArcDist ((y.val : ℝ) / (N : ℝ)) θ)
  have hbucket_mem : ∀ y ∈ bad, bucket y ∈ Finset.Icc c N := by
    intro y hy
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hgt : (c : ℝ) < (N : ℝ) * circArcDist ((y.val : ℝ) / (N : ℝ)) θ := by
      rwa [div_lt_iff₀ hNpos, mul_comm] at hy
    have hle : (N : ℝ) * circArcDist ((y.val : ℝ) / (N : ℝ)) θ ≤ (N : ℝ) := by
      have hd1 : circArcDist ((y.val : ℝ) / (N : ℝ)) θ ≤ 1 / 2 := by
        unfold circArcDist
        rcases le_total (Int.fract ((y.val : ℝ) / (N : ℝ) - θ)) (1 / 2) with h | h
        · exact (min_le_left _ _).trans h
        · exact (min_le_right _ _).trans (by linarith)
      nlinarith
    exact Finset.mem_Icc.mpr ⟨Nat.le_floor hgt.le, Nat.floor_le_of_le hle⟩
  let srep : Fin N → ℝ := fun y =>
    let f := Int.fract ((y.val : ℝ) / (N : ℝ) - θ)
    if f ≤ 1 / 2 then (N : ℝ) * f else (N : ℝ) * (f - 1)
  have hsrep_abs : ∀ y : Fin N, |srep y| = (N : ℝ) * circArcDist ((y.val : ℝ) / (N : ℝ)) θ := by
    intro y
    dsimp only [srep, circArcDist]
    set f := Int.fract ((y.val : ℝ) / (N : ℝ) - θ)
    have hf0 : 0 ≤ f := Int.fract_nonneg _
    have hf1 : f < 1 := Int.fract_lt_one _
    split_ifs with h
    · rw [min_eq_left (by linarith), abs_of_nonneg (by positivity)]
    · rw [min_eq_right (by linarith), abs_of_nonpos (by nlinarith)]; ring
  have hsrep_sep : ∀ y₁ y₂ : Fin N, y₁ ≠ y₂ → 1 ≤ |srep y₁ - srep y₂| := by
    intro y₁ y₂ hne
    have hex_int : ∀ y : Fin N, ∃ n : ℤ, srep y = (y.val : ℝ) - (N : ℝ) * θ + (N : ℝ) * (n : ℝ) := by
      intro y
      dsimp only [srep]
      set u := (y.val : ℝ) / (N : ℝ) - θ
      have hNu : (N : ℝ) * Int.fract u = (y.val : ℝ) - (N : ℝ) * θ - (N : ℝ) * (⌊u⌋ : ℝ) := by
        rw [Int.fract]; dsimp only [u]; field_simp [hNpos.ne']
      split_ifs
      · refine ⟨-⌊u⌋, ?_⟩; push_cast; linarith
      · refine ⟨-⌊u⌋ - 1, ?_⟩; push_cast; linarith
    rcases hex_int y₁ with ⟨n₁, hn₁⟩
    rcases hex_int y₂ with ⟨n₂, hn₂⟩
    let d : ℤ := ((y₁.val : ℤ) - (y₂.val : ℤ)) + (N : ℤ) * (n₁ - n₂)
    have hdiff : srep y₁ - srep y₂ = (d : ℝ) := by
      rw [hn₁, hn₂]; dsimp only [d]; push_cast; ring
    have hd_ne : d ≠ 0 := by
      intro h0
      have hy1 : (y₁.val : ℤ) < N := by exact_mod_cast y₁.isLt
      have hy2 : (y₂.val : ℤ) < N := by exact_mod_cast y₂.isLt
      have hmod : (y₁.val : ℤ) - (y₂.val : ℤ) = (N : ℤ) * (n₂ - n₁) := by
        dsimp only [d] at h0; linarith
      have hlt : |(y₁.val : ℤ) - (y₂.val : ℤ)| < (N : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rw [hmod, abs_mul, abs_of_pos (by exact_mod_cast (by omega : 0 < N) : (0 : ℤ) < N)] at hlt
      have hn_eq : n₂ - n₁ = 0 := by
        have h1 : |n₂ - n₁| < 1 := by nlinarith
        rcases abs_lt.mp h1 with ⟨ha, hb⟩; omega
      rw [hn_eq, mul_zero] at hmod
      exact hne (Fin.ext (by omega))
    rw [hdiff, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hd_ne
  have hbucket_card : ∀ k : ℕ, (bad.filter (fun y => bucket y = k)).card ≤ 2 := by
    intro k
    let Spos := (bad.filter (fun y => bucket y = k)).filter (fun y => 0 ≤ srep y)
    let Sneg := (bad.filter (fun y => bucket y = k)).filter (fun y => ¬ 0 ≤ srep y)
    have hcard_split : (bad.filter (fun y => bucket y = k)).card = Spos.card + Sneg.card := by
      rw [← Finset.card_filter_add_card_filter_not (p := fun y => 0 ≤ srep y)]
    have hpos_le : Spos.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ => ?_
      by_contra hne
      simp only [Spos, Finset.mem_filter] at hy₁ hy₂
      have h1_lo : (k : ℝ) ≤ srep y₁ := by
        rw [← abs_of_nonneg hy₁.2, hsrep_abs, ← hy₁.1.2]
        exact Nat.floor_le (mul_nonneg hNpos.le (circArcDist_nonneg _ _))
      have h1_hi : srep y₁ < (k : ℝ) + 1 := by
        rw [← abs_of_nonneg hy₁.2, hsrep_abs, ← hy₁.1.2]
        exact Nat.lt_floor_add_one _
      have h2_lo : (k : ℝ) ≤ srep y₂ := by
        rw [← abs_of_nonneg hy₂.2, hsrep_abs, ← hy₂.1.2]
        exact Nat.floor_le (mul_nonneg hNpos.le (circArcDist_nonneg _ _))
      have h2_hi : srep y₂ < (k : ℝ) + 1 := by
        rw [← abs_of_nonneg hy₂.2, hsrep_abs, ← hy₂.1.2]
        exact Nat.lt_floor_add_one _
      have hsep := hsrep_sep y₁ y₂ hne
      have : |srep y₁ - srep y₂| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    have hneg_le : Sneg.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ => ?_
      by_contra hne
      simp only [Sneg, Finset.mem_filter, not_le] at hy₁ hy₂
      have h1_lo : (k : ℝ) ≤ -srep y₁ := by
        rw [← abs_of_neg hy₁.2, hsrep_abs, ← hy₁.1.2]
        exact Nat.floor_le (mul_nonneg hNpos.le (circArcDist_nonneg _ _))
      have h1_hi : -srep y₁ < (k : ℝ) + 1 := by
        rw [← abs_of_neg hy₁.2, hsrep_abs, ← hy₁.1.2]
        exact Nat.lt_floor_add_one _
      have h2_lo : (k : ℝ) ≤ -srep y₂ := by
        rw [← abs_of_neg hy₂.2, hsrep_abs, ← hy₂.1.2]
        exact Nat.floor_le (mul_nonneg hNpos.le (circArcDist_nonneg _ _))
      have h2_hi : -srep y₂ < (k : ℝ) + 1 := by
        rw [← abs_of_neg hy₂.2, hsrep_abs, ← hy₂.1.2]
        exact Nat.lt_floor_add_one _
      have hsep := hsrep_sep y₁ y₂ hne
      have : |srep y₁ - srep y₂| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    omega
  have hsum_bucket :
      ∑ y ∈ bad, fejerKernel N θ y ≤
        ∑ k ∈ Finset.Icc c N, (1 / 2 : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hbucket_mem]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkc : c ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hpt : ∀ y ∈ bad.filter (fun y => bucket y = k),
        fejerKernel N θ y ≤ 1 / (4 * (k : ℝ) ^ 2) := by
      intro y hy
      simp only [Finset.mem_filter] at hy
      have hδ_gt : (c : ℝ) / (N : ℝ) < circArcDist ((y.val : ℝ) / (N : ℝ)) θ :=
        (Finset.mem_filter.mp hy.1).2
      have hδ_pos : 0 < circArcDist ((y.val : ℝ) / (N : ℝ)) θ := lt_trans (by positivity) hδ_gt
      have hle_k : (k : ℝ) ≤ (N : ℝ) * circArcDist ((y.val : ℝ) / (N : ℝ)) θ := by
        rw [← hy.2]; exact Nat.floor_le (mul_nonneg hNpos.le (circArcDist_nonneg _ _))
      calc fejerKernel N θ y
          ≤ 1 / (4 * ((N : ℝ) * circArcDist ((y.val : ℝ) / (N : ℝ)) θ) ^ 2) :=
            fejerKernel_le_inv_sq (by omega) θ y hδ_pos
        _ ≤ 1 / (4 * (k : ℝ) ^ 2) := by gcongr
    have hcard : ((bad.filter (fun y => bucket y = k)).card : ℝ) ≤ 2 := by
      exact_mod_cast hbucket_card k
    have htele : 2 * (1 / (4 * (k : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
        linarith
      have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
        field_simp [hk_pos.ne', hk1.ne']; ring
      rw [hdiff]
      have hle : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hinv : 1 / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) :=
        one_div_le_one_div_of_le (mul_pos hk_pos hk1) hle
      have h24 : 2 * (1 / (4 * (k : ℝ) ^ 2)) = (1 / 2 : ℝ) * (1 / (k : ℝ) ^ 2) := by ring
      linarith
    calc ∑ y ∈ bad.filter (fun y => bucket y = k), fejerKernel N θ y
        ≤ ∑ _y ∈ bad.filter (fun y => bucket y = k), (1 / (4 * (k : ℝ) ^ 2)) :=
          Finset.sum_le_sum hpt
      _ = ((bad.filter (fun y => bucket y = k)).card : ℝ) * (1 / (4 * (k : ℝ) ^ 2)) := by simp
      _ ≤ 2 * (1 / (4 * (k : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (1 / 2 : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := htele
  have htele_sum : ∀ m : ℕ,
      ∑ k ∈ Finset.Icc c m, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤ 1 / ((c : ℝ) - 1) := by
    intro m
    have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      linarith
    by_cases hcm : c ≤ m
    · have hexact : ∀ r : ℕ, c ≤ r →
          ∑ k ∈ Finset.Icc c r, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
            1 / ((c : ℝ) - 1) - 1 / (r : ℝ) := by
        intro r hr
        induction r with
        | zero => omega
        | succ r ihr =>
            by_cases hcr : c ≤ r
            · have hI : Finset.Icc c (r + 1) = insert (r + 1) (Finset.Icc c r) := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hI, Finset.sum_insert (by simp), ihr hcr]
              push_cast; rw [add_sub_cancel_right]; ring
            · have hrc : r + 1 = c := by omega
              rw [hrc, Finset.Icc_self, Finset.sum_singleton]
      rw [hexact m hcm]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      linarith [one_div_nonneg.mpr hm_pos.le]
    · have hE : Finset.Icc c m = ∅ := by ext k; simp; omega
      rw [hE, Finset.sum_empty]
      exact one_div_nonneg.mpr hc1_pos.le
  calc ∑ y ∈ bad, fejerKernel N θ y
      ≤ ∑ k ∈ Finset.Icc c N, (1 / 2 : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := hsum_bucket
    _ = (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc c N, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) * (1 / ((c : ℝ) - 1)) := by linarith [htele_sum N]
    _ = 1 / (2 * ((c : ℝ) - 1)) := by
        have hc1_ne : ((c : ℝ) - 1) ≠ 0 := by
          have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
          linarith
        field_simp [hc1_ne]

/-- Signed frequency coordinate decoder `hugginsDecodeCoord N R k ∈ [-R/2, R/2)`. -/
def hugginsDecodeCoord (N : ℕ) (R : ℝ) (k : Fin N) : ℝ :=
  R * (if 2 * k.val < N then (k.val : ℝ) / (N : ℝ) else (k.val : ℝ) / (N : ℝ) - 1)

/-- When `|θ| ≤ 1/4` and `circArcDist(k/N, θ) ≤ 1/8`, signed decoding recovers `R * θ` without
    wrap-around: `|hugginsDecodeCoord N R k - R * θ| = R * circArcDist(k/N, θ)`. -/
lemma abs_hugginsDecodeCoord_sub_eq {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    (k : Fin N) {θ : ℝ} (hθ : |θ| ≤ 1 / 4)
    (hdist : circArcDist ((k.val : ℝ) / (N : ℝ)) θ ≤ 1 / 8) :
    |hugginsDecodeCoord N R k - R * θ| = R * circArcDist ((k.val : ℝ) / (N : ℝ)) θ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let u : ℝ := if 2 * k.val < N then (k.val : ℝ) / (N : ℝ) else (k.val : ℝ) / (N : ℝ) - 1
  have hu_bound : |u| ≤ 1 / 2 := by
    dsimp only [u]
    split_ifs with h
    · have h1 : 2 * (k.val : ℝ) < (N : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by positivity)]
      rw [div_le_iff₀ hNpos]; linarith
    · have h1 : (N : ℝ) ≤ 2 * (k.val : ℝ) := by exact_mod_cast (Nat.not_lt.mp h)
      have h2 : (k.val : ℝ) < (N : ℝ) := by exact_mod_cast k.isLt
      have hlt : (k.val : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr h2
      have hge : 1 / 2 ≤ (k.val : ℝ) / (N : ℝ) := by rw [le_div_iff₀ hNpos]; linarith
      rw [abs_of_nonpos (by linarith)]; linarith
  let m_int : ℤ := if 2 * k.val < N then 0 else 1
  have hu_int : u = (k.val : ℝ) / (N : ℝ) - (m_int : ℝ) := by
    dsimp only [u, m_int]; split_ifs <;> simp
  set f := Int.fract ((k.val : ℝ) / (N : ℝ) - θ)
  have hf_eq : f = (k.val : ℝ) / (N : ℝ) - θ - (⌊(k.val : ℝ) / (N : ℝ) - θ⌋ : ℝ) := rfl
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  have hex_n : ∃ n : ℤ, |(k.val : ℝ) / (N : ℝ) - θ - (n : ℝ)| =
      circArcDist ((k.val : ℝ) / (N : ℝ)) θ := by
    unfold circArcDist
    rcases le_total f (1 - f) with h | h
    · refine ⟨⌊(k.val : ℝ) / (N : ℝ) - θ⌋, ?_⟩
      rw [min_eq_left h, ← hf_eq, abs_of_nonneg hf0]
    · refine ⟨⌊(k.val : ℝ) / (N : ℝ) - θ⌋ + 1, ?_⟩
      rw [min_eq_right h]
      have hsub : (k.val : ℝ) / (N : ℝ) - θ - ((⌊(k.val : ℝ) / (N : ℝ) - θ⌋ + 1 : ℤ) : ℝ) = f - 1 := by
        push_cast; linarith
      rw [hsub, abs_of_nonpos (by linarith)]; ring
  rcases hex_n with ⟨n, hn⟩
  have hnm : n = m_int := by
    by_contra hne
    have hdiff_ge1 : (1 : ℝ) ≤ |((n - m_int : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    have hdecomp : u - θ = ((k.val : ℝ) / (N : ℝ) - θ - (n : ℝ)) + ((n - m_int : ℤ) : ℝ) := by
      rw [hu_int]; push_cast; ring
    have htri1 : |u - θ| ≤ 3 / 4 := by
      calc |u - θ| ≤ |u| + |θ| := abs_sub u θ
        _ ≤ 1 / 2 + 1 / 4 := add_le_add hu_bound hθ
        _ = 3 / 4 := by norm_num
    have htri2 : |((n - m_int : ℤ) : ℝ)| - |(k.val : ℝ) / (N : ℝ) - θ - (n : ℝ)| ≤ |u - θ| := by
      have h := abs_sub_abs_le_abs_sub ((n - m_int : ℤ) : ℝ) (-((k.val : ℝ) / (N : ℝ) - θ - (n : ℝ)))
      rw [abs_neg, sub_neg_eq_add, add_comm, ← hdecomp] at h
      exact h
    linarith
  have hu_diff : |u - θ| = circArcDist ((k.val : ℝ) / (N : ℝ)) θ := by
    rw [← hn, hnm, hu_int]; ring_nf
  change |R * u - R * θ| = R * circArcDist ((k.val : ℝ) / (N : ℝ)) θ
  rw [← mul_sub, abs_mul, abs_of_pos hR, hu_diff]

/-- Exact Born-rule event perturbation bound for `stdBasisPOVM`:
    `|probEvent (stdBasis u) P - probEvent (stdBasis v) P| ≤ vecNorm (u - v)`. -/
lemma stdBasis_probEvent_sub_le_vecNorm {α : Type} [Fintype α] [DecidableEq α]
    (u v : Ket α) (P : α → Prop) [DecidablePred P] :
    |probEvent ((stdBasisPOVM α).measure (MState.pure u)) P -
      probEvent ((stdBasisPOVM α).measure (MState.pure v)) P| ≤
    vecNorm (u.vec - v.vec) := by
  let Δ : α → ℝ := fun y => ‖u.vec y‖ ^ 2 - ‖v.vec y‖ ^ 2
  have hsum_zero : ∑ y : α, Δ y = 0 := by
    simp only [Δ, Finset.sum_sub_distrib]
    change vecNormSq u.vec - vecNormSq v.vec = 0
    rw [vecNormSq_ket, vecNormSq_ket, sub_self]
  have hdiff_eq :
      probEvent ((stdBasisPOVM α).measure (MState.pure u)) P -
        probEvent ((stdBasisPOVM α).measure (MState.pure v)) P =
      ∑ y ∈ Finset.univ.filter P, Δ y := by
    unfold probEvent
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [stdBasisPOVM_measure_pure, stdBasisPOVM_measure_pure]
  have hcomp : ∑ y ∈ Finset.univ.filter P, Δ y = -∑ y ∈ Finset.univ.filter (fun y => ¬ P y), Δ y := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := P) (f := Δ)
    linarith
  have h2abs : 2 * |∑ y ∈ Finset.univ.filter P, Δ y| ≤ ∑ y : α, |Δ y| := by
    have h1 : |∑ y ∈ Finset.univ.filter P, Δ y| ≤ ∑ y ∈ Finset.univ.filter P, |Δ y| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : |∑ y ∈ Finset.univ.filter P, Δ y| ≤
        ∑ y ∈ Finset.univ.filter (fun y => ¬ P y), |Δ y| := by
      rw [hcomp, abs_neg]
      exact Finset.abs_sum_le_sum_abs _ _
    have htot := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := P)
      (f := fun y => |Δ y|)
    linarith
  have hcs : ∑ y : α, |Δ y| ≤ 2 * vecNorm (u.vec - v.vec) := by
    have hpt : ∀ y : α, |Δ y| ≤ ‖(u.vec - v.vec) y‖ * (‖u.vec y‖ + ‖v.vec y‖) := by
      intro y
      have hfac : Δ y = (‖u.vec y‖ - ‖v.vec y‖) * (‖u.vec y‖ + ‖v.vec y‖) := by
        dsimp only [Δ]; ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (u.vec y) (v.vec y))
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hsq1 : (∑ y : α, ‖(u.vec - v.vec) y‖ * (‖u.vec y‖ + ‖v.vec y‖)) ^ 2 ≤
        vecNormSq (u.vec - v.vec) * (∑ y : α, (‖u.vec y‖ + ‖v.vec y‖) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => ‖(u.vec - v.vec) y‖)
        (fun y => ‖u.vec y‖ + ‖v.vec y‖)
    have hsum_plus : ∑ y : α, (‖u.vec y‖ + ‖v.vec y‖) ^ 2 ≤ 4 := by
      have h2ab : ∀ y : α, (‖u.vec y‖ + ‖v.vec y‖) ^ 2 ≤ 2 * (‖u.vec y‖ ^ 2 + ‖v.vec y‖ ^ 2) :=
        fun y => by nlinarith [sq_nonneg (‖u.vec y‖ - ‖v.vec y‖)]
      calc ∑ y : α, (‖u.vec y‖ + ‖v.vec y‖) ^ 2
          ≤ ∑ y : α, 2 * (‖u.vec y‖ ^ 2 + ‖v.vec y‖ ^ 2) :=
            Finset.sum_le_sum fun y _ => h2ab y
        _ = 2 * (vecNormSq u.vec + vecNormSq v.vec) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]; rfl
        _ = 4 := by rw [vecNormSq_ket, vecNormSq_ket]; norm_num
    have hsq2 : (∑ y : α, ‖(u.vec - v.vec) y‖ * (‖u.vec y‖ + ‖v.vec y‖)) ^ 2 ≤
        (2 * vecNorm (u.vec - v.vec)) ^ 2 := by
      calc (∑ y : α, _) ^ 2
          ≤ vecNormSq (u.vec - v.vec) * (∑ y : α, (‖u.vec y‖ + ‖v.vec y‖) ^ 2) := hsq1
        _ ≤ vecNormSq (u.vec - v.vec) * 4 :=
            mul_le_mul_of_nonneg_left hsum_plus (vecNormSq_nonneg _)
        _ = (2 * vecNorm (u.vec - v.vec)) ^ 2 := by rw [mul_pow, vecNorm_sq]; ring
    have hnn1 : 0 ≤ ∑ y : α, ‖(u.vec - v.vec) y‖ * (‖u.vec y‖ + ‖v.vec y‖) :=
      Finset.sum_nonneg fun y _ => mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hnn2 : 0 ≤ 2 * vecNorm (u.vec - v.vec) := mul_nonneg (by norm_num) (vecNorm_nonneg _)
    have hle : ∑ y : α, ‖(u.vec - v.vec) y‖ * (‖u.vec y‖ + ‖v.vec y‖) ≤ 2 * vecNorm (u.vec - v.vec) := by
      nlinarith
    exact (Finset.sum_le_sum fun y _ => hpt y).trans hle
  rw [hdiff_eq]
  linarith

/-- Elementary phase-difference bound `‖exp(i a) - exp(i b)‖^2 ≤ 2 |a - b|`. -/
private lemma norm_exp_I_sub_sq_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ^ 2 ≤
      2 * |a - b| := by
  have hfac : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsq : ‖Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 =
      2 - 2 * Real.cos (a - b) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
    have hpyth := Real.sin_sq_add_cos_sq (a - b)
    nlinarith
  have hcos : 2 - 2 * Real.cos (a - b) = 4 * Real.sin ((a - b) / 2) ^ 2 := by
    have hd := Real.cos_two_mul' ((a - b) / 2)
    have h2 : 2 * ((a - b) / 2) = a - b := by ring
    rw [h2] at hd
    have hpyth := Real.sin_sq_add_cos_sq ((a - b) / 2)
    linarith
  rw [hsq, hcos]
  have hsin1 : |Real.sin ((a - b) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hsin2 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have hsin_sq : Real.sin ((a - b) / 2) ^ 2 ≤ |(a - b) / 2| := by
    rw [← sq_abs, sq]
    calc |Real.sin ((a - b) / 2)| * |Real.sin ((a - b) / 2)|
        ≤ 1 * |(a - b) / 2| := mul_le_mul hsin1 hsin2 (abs_nonneg _) zero_le_one
      _ = |(a - b) / 2| := one_mul _
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin_sq
  linarith

/-- Squared `L2` distance between two diagonal-phase states on `hugginsUniformKet`:
    `vecNormSq(e^{i t f₁} |unif⟩ - e^{i t f₂} |unif⟩) ≤ 2 * t * N^{-M} ∑_x |f₁ x - f₂ x|`. -/
lemma phase_state_vecNormSq_le {M N : ℕ} (hN : 1 ≤ N)
    (f₁ f₂ : (Fin M → Fin N) → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    vecNormSq (unitaryEvol (hugginsDiagHerm f₁) (-t) *ᵥ (hugginsUniformKet M N hN).vec -
      unitaryEvol (hugginsDiagHerm f₂) (-t) *ᵥ (hugginsUniformKet M N hN).vec) ≤
    2 * t * (((N : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Fin N, |f₁ x - f₂ x|) := by
  have hNpos : (0 : ℝ) < (N : ℝ) ^ M := by positivity
  unfold vecNormSq
  rw [unitaryEvol_hugginsDiagHerm, unitaryEvol_hugginsDiagHerm]
  have hpt : ∀ x : Fin M → Fin N,
      ‖(Matrix.diagonal (fun y => Complex.exp (-Complex.I * ((-t * f₁ y : ℝ) : ℂ))) *ᵥ
          (hugginsUniformKet M N hN).vec -
        Matrix.diagonal (fun y => Complex.exp (-Complex.I * ((-t * f₂ y : ℝ) : ℂ))) *ᵥ
          (hugginsUniformKet M N hN).vec) x‖ ^ 2 ≤
      ((N : ℝ) ^ M)⁻¹ * (2 * t * |f₁ x - f₂ x|) := by
    intro x
    simp only [Pi.sub_apply, Matrix.mulVec_diagonal, hugginsUniformKet]
    rw [← sub_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inv_pow, Real.sq_sqrt hNpos.le, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : -Complex.I * ((-t * f₁ x : ℝ) : ℂ) = ((t * f₁ x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : -Complex.I * ((-t * f₂ x : ℝ) : ℂ) = ((t * f₂ x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2]
    have hb := norm_exp_I_sub_sq_le (t * f₁ x) (t * f₂ x)
    rw [← mul_sub, abs_mul, abs_of_nonneg ht] at hb
    linarith
  calc ∑ x : Fin M → Fin N, _
      ≤ ∑ x : Fin M → Fin N, ((N : ℝ) ^ M)⁻¹ * (2 * t * |f₁ x - f₂ x|) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = 2 * t * (((N : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Fin N, |f₁ x - f₂ x|) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- Exact product-Fejér measurement law of the ideal linear-phase state after `hugginsInvQFT`. -/
lemma huggins_ideal_invQFT_born_eq {M N : ℕ} (hN : 1 ≤ N) (g : Fin M → ℝ) (t_eff : ℝ)
    (k : Fin M → Fin N) :
    ‖(hugginsInvQFT M N *ᵥ
      (unitaryEvol (hugginsDiagHerm (fun x : Fin M → Fin N =>
        ∑ j : Fin M, hugginsGridPt N (x j) * g j)) (-t_eff) *ᵥ
        (hugginsUniformKet M N hN).vec)) k‖ ^ 2 =
    ∏ j : Fin M, fejerKernel N (t_eff * g j / (2 * Real.pi * (N : ℝ))) (k j) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let θ : Fin M → ℝ := fun j => t_eff * g j / (2 * Real.pi * (N : ℝ))
  let φ₀ : ℝ := -(t_eff * (((N : ℝ) - 1) / (2 * (N : ℝ))) * ∑ j : Fin M, g j)
  have hmul : (hugginsInvQFT M N *ᵥ
      (unitaryEvol (hugginsDiagHerm (fun x : Fin M → Fin N =>
        ∑ j : Fin M, hugginsGridPt N (x j) * g j)) (-t_eff) *ᵥ
        (hugginsUniformKet M N hN).vec)) k =
      Complex.exp ((φ₀ : ℂ) * Complex.I) *
        ∏ j : Fin M, (((N : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ a : Fin N, Complex.exp ((2 * Real.pi * (a.val : ℝ) *
            (θ j - ((k j).val : ℝ) / (N : ℝ)) : ℝ) * Complex.I) := by
    rw [unitaryEvol_hugginsDiagHerm]
    have hdiag_vec : ∀ x : Fin M → Fin N,
        (Matrix.diagonal (fun y : Fin M → Fin N =>
          Complex.exp (-Complex.I * ((-t_eff * ∑ j : Fin M, hugginsGridPt N (y j) * g j : ℝ) : ℂ))) *ᵥ
          (hugginsUniformKet M N hN).vec) x =
        Complex.exp (-Complex.I * ((-t_eff * ∑ j : Fin M, hugginsGridPt N (x j) * g j : ℝ) : ℂ)) *
          (((Real.sqrt ((N : ℝ) ^ M))⁻¹ : ℝ) : ℂ) := fun x => by
      rw [Matrix.mulVec_diagonal]; rfl
    change ∑ x : Fin M → Fin N, hugginsInvQFT M N k x * _ = _
    simp_rw [hdiag_vec, hugginsInvQFT, Matrix.of_apply]
    have hsqrt_pow : (((Real.sqrt ((N : ℝ) ^ M))⁻¹ : ℝ) : ℂ) =
        ∏ _j : Fin M, (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_pow,
        inv_pow, ← sqrt_pow_of_nonneg (Nat.cast_nonneg N) M]
    have hterm : ∀ x : Fin M → Fin N,
        (∏ j : Fin M, (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp ((-(2 * Real.pi * ((k j).val : ℝ) * ((x j).val : ℝ) / (N : ℝ)) : ℝ) * Complex.I)) *
        (Complex.exp (-Complex.I * ((-t_eff * ∑ j : Fin M, hugginsGridPt N (x j) * g j : ℝ) : ℂ)) *
          (((Real.sqrt ((N : ℝ) ^ M))⁻¹ : ℝ) : ℂ)) =
        Complex.exp ((φ₀ : ℂ) * Complex.I) *
          ∏ j : Fin M, (((N : ℝ)⁻¹ : ℝ) : ℂ) *
            Complex.exp ((2 * Real.pi * ((x j).val : ℝ) *
              (θ j - ((k j).val : ℝ) / (N : ℝ)) : ℝ) * Complex.I) := by
      intro x
      rw [hsqrt_pow]
      have hexp_split :
          Complex.exp (-Complex.I * ((-t_eff * ∑ j : Fin M, hugginsGridPt N (x j) * g j : ℝ) : ℂ)) =
          Complex.exp ((φ₀ : ℂ) * Complex.I) *
            ∏ j : Fin M, Complex.exp ((2 * Real.pi * ((x j).val : ℝ) * θ j : ℝ) * Complex.I) := by
        rw [← Complex.exp_sum, ← Complex.exp_add]
        congr 1
        have hsum_arg : ∑ j : Fin M, ((2 * Real.pi * ((x j).val : ℝ) * θ j : ℝ) : ℂ) * Complex.I =
            ((∑ j : Fin M, 2 * Real.pi * ((x j).val : ℝ) * θ j : ℝ) : ℂ) * Complex.I := by
          rw [← Finset.sum_mul, Complex.ofReal_sum]
        rw [hsum_arg, ← add_mul, ← Complex.ofReal_add]
        have hreal : φ₀ + ∑ j : Fin M, 2 * Real.pi * ((x j).val : ℝ) * θ j =
            t_eff * ∑ j : Fin M, hugginsGridPt N (x j) * g j := by
          dsimp only [φ₀, θ, hugginsGridPt]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h2piN : (2 * Real.pi * (N : ℝ)) ≠ 0 := by positivity
          field_simp [h2piN, hNpos.ne']
          ring
        rw [hreal]
        push_cast; ring
      rw [hexp_split]
      have hrearr :
          (∏ j : Fin M, (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
            Complex.exp ((-(2 * Real.pi * ((k j).val : ℝ) * ((x j).val : ℝ) / (N : ℝ)) : ℝ) * Complex.I)) *
          (Complex.exp ((φ₀ : ℂ) * Complex.I) *
            (∏ j : Fin M, Complex.exp ((2 * Real.pi * ((x j).val : ℝ) * θ j : ℝ) * Complex.I)) *
            (∏ _j : Fin M, (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ))) =
          Complex.exp ((φ₀ : ℂ) * Complex.I) *
            ∏ j : Fin M,
              ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ)) *
              (Complex.exp ((-(2 * Real.pi * ((k j).val : ℝ) * ((x j).val : ℝ) / (N : ℝ)) : ℝ) * Complex.I) *
                Complex.exp ((2 * Real.pi * ((x j).val : ℝ) * θ j : ℝ) * Complex.I)) := by
        calc (∏ j : Fin M, (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
                Complex.exp ((-(2 * Real.pi * ((k j).val : ℝ) * ((x j).val : ℝ) / (N : ℝ)) : ℝ) * Complex.I)) *
              (Complex.exp ((φ₀ : ℂ) * Complex.I) *
                (∏ j : Fin M, Complex.exp ((2 * Real.pi * ((x j).val : ℝ) * θ j : ℝ) * Complex.I)) *
                (∏ _j : Fin M, (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ)))
            = Complex.exp ((φ₀ : ℂ) * Complex.I) *
                ((∏ j : Fin M, (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
                  Complex.exp ((-(2 * Real.pi * ((k j).val : ℝ) * ((x j).val : ℝ) / (N : ℝ)) : ℝ) * Complex.I)) *
                (∏ j : Fin M, Complex.exp ((2 * Real.pi * ((x j).val : ℝ) * θ j : ℝ) * Complex.I)) *
                (∏ _j : Fin M, (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ))) := by ring
          _ = _ := by
              congr 1
              rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun j _ => by ring
      rw [hrearr]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have hsq : (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) =
          (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt hNpos.le]
      rw [hsq, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have hps := Fintype.prod_sum (fun (j : Fin M) (a : Fin N) =>
      (((N : ℝ)⁻¹ : ℝ) : ℂ) *
        Complex.exp ((2 * Real.pi * (a.val : ℝ) *
          (θ j - ((k j).val : ℝ) / (N : ℝ)) : ℝ) * Complex.I))
    rw [← hps]
    refine Finset.prod_congr rfl fun j _ => by rw [← Finset.mul_sum]
  rw [hmul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos), inv_mul_eq_div]
  rfl

/-- Exact marginal probability of any single-coordinate predicate `P : Fin N → Prop` under the
    ideal product-Fejér state. -/
lemma huggins_ideal_coord_marginal {M N : ℕ} (hN : 1 ≤ N) (g : Fin M → ℝ) (t_eff : ℝ)
    (j₀ : Fin M) (P : Fin N → Prop) [DecidablePred P]
    (hU : hugginsInvQFT M N *
      unitaryEvol (hugginsDiagHerm (fun x : Fin M → Fin N =>
        ∑ j : Fin M, hugginsGridPt N (x j) * g j)) (-t_eff) ∈
      Matrix.unitaryGroup (Fin M → Fin N) ℂ) :
    probEvent
      ((stdBasisPOVM (Fin M → Fin N)).measure
        (MState.pure (unitaryMulKet _ hU (hugginsUniformKet M N hN))))
      (fun k => P (k j₀)) =
    ∑ y ∈ Finset.univ.filter P,
      fejerKernel N (t_eff * g j₀ / (2 * Real.pi * (N : ℝ))) y := by
  let θ : Fin M → ℝ := fun j => t_eff * g j / (2 * Real.pi * (N : ℝ))
  unfold probEvent
  have hpt : ∀ k : Fin M → Fin N,
      (((stdBasisPOVM (Fin M → Fin N)).measure
        (MState.pure (unitaryMulKet _ hU (hugginsUniformKet M N hN))) k : ℝ)) =
      ∏ j : Fin M, fejerKernel N (θ j) (k j) := by
    intro k
    rw [stdBasisPOVM_measure_pure]
    change ‖((hugginsInvQFT M N * unitaryEvol _ (-t_eff)) *ᵥ (hugginsUniformKet M N hN).vec) k‖ ^ 2 = _
    rw [← Matrix.mulVec_mulVec]
    exact huggins_ideal_invQFT_born_eq hN g t_eff k
  rw [Finset.sum_congr rfl fun k _ => hpt k]
  let w : Fin M → Fin N → ℝ := fun j y =>
    if j = j₀ then (if P y then fejerKernel N (θ j) y else 0) else fejerKernel N (θ j) y
  have hprod_eq : ∀ k : Fin M → Fin N,
      (if P (k j₀) then ∏ j : Fin M, fejerKernel N (θ j) (k j) else 0) =
      ∏ j : Fin M, w j (k j) := by
    intro k
    by_cases hP : P (k j₀)
    · rw [ite_eq_left hP]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [w]
      by_cases hj : j = j₀
      · subst hj; simp [hP]
      · simp [hj]
    · rw [ite_eq_right hP]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [w, hP])
  rw [Finset.sum_filter]
  simp_rw [hprod_eq]
  rw [← Fintype.prod_sum]
  rw [Finset.prod_eq_single j₀]
  · simp only [w, ↓reduceIte, Finset.sum_ite, Finset.sum_const_zero, add_zero]; rfl
  · intro j _ hj
    simp only [w, ite_eq_right hj]
    exact sum_fejerKernel_eq_one hN (θ j)
  · simp

end ProductInvQFTAndFejer

/-! ## Section 5: Main Single-Run Operational Huggins Core Specification -/

section SingleRunSpec

/-- Universal constant prefactor in `huggins_single_run_spec` (`50176 = 1024 * 7^2`). -/
def hugginsCoreConst : ℝ := 50176

lemma hugginsCoreConst_pos : 0 < hugginsCoreConst := by
  unfold hugginsCoreConst; norm_num

/-- Universal polylogarithmic exponent in `huggins_single_run_spec`. -/
def hugginsCoreLogExp : ℕ := 2

/-- **Single-Run Coherent Gradient Core Theorem (`[Huggins22, SI Thm. 2 & Thm. 6]`):**
    Given `1 ≤ M` known Hermitian observables `G_j` with `‖(G j).mat‖ ≤ μ j` (`0 ≤ μ j`) and
    target error `0 < ε < ‖μ‖_2`, exhibits state-independent parameters `(N, m, s, t_eff, R)`
    satisfying:
    1. `t_eff * gawWeightSum m / s ≤ 50176 * (‖μ‖_2 / ε) * (paperLog (max 2 (M * (1 + ‖μ‖_2 / ε))))^2`,
    2. For EVERY unknown state `ψ : Ket (QubitVec n)` and EVERY coordinate `j : Fin M`, measuring
       `hugginsInvQFT M N * unitaryEvol (hugginsDiagHerm (gawPhaseVal G ψ m s)) (-t_eff) |unif⟩`
       in the computational basis fails to estimate `(MState.pure ψ).exp_val (G j)` within `ε`
       with probability at most `1 / 16` (leaving `1 / 16` headroom for `cleanSimUnitary` so
       `HugginsCoherentGrad` achieves `≤ 1 / 8` per run for `lem_median_amp`). -/
theorem huggins_single_run_spec {n M : ℕ} (hM : 1 ≤ M)
    (G : Fin M → HermitianMat (QubitVec n) ℂ) (μ : Fin M → ℝ)
    (hG : ∀ j : Fin M, ‖(G j).mat‖ ≤ μ j) (hμ : ∀ j : Fin M, 0 ≤ μ j)
    {ε : ℝ} (hε : 0 < ε) (hmu : ε < Real.sqrt (∑ j : Fin M, (μ j) ^ 2)) :
    ∃ (N m : ℕ) (hN : 1 ≤ N) (_hm : 1 ≤ m) (s t_eff R : ℝ)
      (_hs : 0 < s) (_ht : 0 < t_eff) (_hR : 0 < R),
      let muL2 := Real.sqrt (∑ j : Fin M, (μ j) ^ 2)
      t_eff * gawWeightSum m / s ≤
        hugginsCoreConst * (muL2 / ε) *
          (paperLog (max 2 ((M : ℝ) * (1 + muL2 / ε)))) ^ hugginsCoreLogExp ∧
      ∀ (ψ : Ket (QubitVec n)) (j : Fin M)
        (hU_run : hugginsInvQFT M N *
            unitaryEvol (hugginsDiagHerm (gawPhaseVal G ψ m s)) (-t_eff) ∈
          Matrix.unitaryGroup (Fin M → Fin N) ℂ),
        probEvent
          ((stdBasisPOVM (Fin M → Fin N)).measure
            (MState.pure (unitaryMulKet _ hU_run (hugginsUniformKet M N hN))))
          (fun k => ε < |hugginsDecodeCoord N R (k j) - (MState.pure ψ).exp_val (G j)|) ≤
          1 / 16 := by
  let muL2 : ℝ := Real.sqrt (∑ j : Fin M, (μ j) ^ 2)
  have hmu_pos : 0 < muL2 := lt_trans hε hmu
  let X : ℝ := max 2 ((M : ℝ) * (1 + muL2 / ε))
  have hX_ge2 : (2 : ℝ) ≤ X := le_max_left _ _
  have hX_pos : 0 < X := by linarith
  have hpl_ge1 : 1 ≤ paperLog X := paperLog_ge_one X
  let m : ℕ := 5 + Nat.ceil (paperLog X)
  have hm : 1 ≤ m := by dsimp only [m]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let s : ℝ := 1 / (2 * (m : ℝ) * muL2)
  have hs : 0 < s := by dsimp only [s]; positivity
  let t_eff : ℝ := 64 * Real.pi / ε
  have ht : 0 < t_eff := by dsimp only [t_eff]; positivity
  let N : ℕ := max 256 (Nat.ceil (256 * (muL2 / ε)))
  have hN256 : 256 ≤ N := le_max_left _ _
  have hN : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let R : ℝ := 2 * Real.pi * (N : ℝ) / t_eff
  have hR : 0 < R := by dsimp only [R]; positivity
  refine ⟨N, m, hN, hm, s, t_eff, R, hs, ht, hR, ?_, ?_⟩
  · -- Part 1: Resource bound `t_eff * gawWeightSum m / s ≤ 50176 * (muL2 / ε) * (paperLog X)^2`.
    have hm_le : (m : ℝ) ≤ 7 * paperLog X := by
      dsimp only [m]
      have hceil : (Nat.ceil (paperLog X) : ℝ) < paperLog X + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      push_cast; linarith
    have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
    have ht_le : t_eff ≤ 256 / ε := by
      dsimp only [t_eff]
      exact div_le_div_of_nonneg_right (by linarith) hε.le
    have hw_le : gawWeightSum m ≤ 2 * (m : ℝ) := gawWeightSum_le m
    have hdiv_s : t_eff * gawWeightSum m / s = t_eff * gawWeightSum m * (2 * (m : ℝ) * muL2) := by
      dsimp only [s]; field_simp [hm_pos.ne', hmu_pos.ne']
    rw [hdiv_s]
    have h1 : t_eff * gawWeightSum m ≤ (256 / ε) * (2 * (m : ℝ)) :=
      mul_le_mul ht_le hw_le (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    have h2 : t_eff * gawWeightSum m * (2 * (m : ℝ) * muL2) ≤
        ((256 / ε) * (2 * (m : ℝ))) * (2 * (m : ℝ) * muL2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : ((256 / ε) * (2 * (m : ℝ))) * (2 * (m : ℝ) * muL2) =
        1024 * (muL2 / ε) * (m : ℝ) ^ 2 := by ring
    have hm_sq : (m : ℝ) ^ 2 ≤ (7 * paperLog X) ^ 2 :=
      pow_le_pow_left₀ hm_pos.le hm_le 2
    have h4 : 1024 * (muL2 / ε) * (m : ℝ) ^ 2 ≤
        1024 * (muL2 / ε) * (7 * paperLog X) ^ 2 :=
      mul_le_mul_of_nonneg_left hm_sq (by positivity)
    calc t_eff * gawWeightSum m * (2 * (m : ℝ) * muL2)
        ≤ 1024 * (muL2 / ε) * (7 * paperLog X) ^ 2 := h2.trans (by rw [h3]; exact h4)
      _ = hugginsCoreConst * (muL2 / ε) * (paperLog X) ^ hugginsCoreLogExp := by
          unfold hugginsCoreConst hugginsCoreLogExp; ring
  · -- Part 2: Single-run failure probability `≤ 1 / 16` for every `ψ` and `j : Fin M`.
    intro ψ j hU_run
    let g : Fin M → ℝ := fun i => (MState.pure ψ).exp_val (G i)
    let f_ideal : (Fin M → Fin N) → ℝ := fun x => ∑ i : Fin M, hugginsGridPt N (x i) * g i
    let U_ideal : Matrix (Fin M → Fin N) (Fin M → Fin N) ℂ :=
      hugginsInvQFT M N * unitaryEvol (hugginsDiagHerm f_ideal) (-t_eff)
    have hU_ideal : U_ideal ∈ Matrix.unitaryGroup (Fin M → Fin N) ℂ :=
      Submonoid.mul_mem _ (hugginsInvQFT_unitary hN) (unitaryEvol_unitary _ _)
    let ψ_run : Ket (Fin M → Fin N) := unitaryMulKet _ hU_run (hugginsUniformKet M N hN)
    let ψ_ideal : Ket (Fin M → Fin N) := unitaryMulKet U_ideal hU_ideal (hugginsUniformKet M N hN)
    let E : (Fin M → Fin N) → Prop := fun k => ε < |hugginsDecodeCoord N R (k j) - g j|
    -- Sub-step A: Ideal Fejér tail `≤ 1 / 32`.
    have hideal_le : probEvent ((stdBasisPOVM (Fin M → Fin N)).measure (MState.pure ψ_ideal)) E ≤
        1 / 32 := by
      let θ_j : ℝ := t_eff * g j / (2 * Real.pi * (N : ℝ))
      have hgj_le : |g j| ≤ muL2 := by
        have h1 : |g j| ≤ ‖(G j).mat‖ := by
          dsimp only [g]
          rw [pure_exp_val_eq_vecInner_re]
          calc |(vecInner ψ.vec ((G j).mat *ᵥ ψ.vec)).re|
              ≤ ‖vecInner ψ.vec ((G j).mat *ᵥ ψ.vec)‖ := Complex.abs_re_le_norm _
            _ ≤ vecNorm ψ.vec * vecNorm ((G j).mat *ᵥ ψ.vec) := norm_vecInner_le _ _
            _ ≤ vecNorm ψ.vec * (‖(G j).mat‖ * vecNorm ψ.vec) :=
                mul_le_mul_of_nonneg_left (vecNorm_mulVec_le _ _) (vecNorm_nonneg _)
            _ = ‖(G j).mat‖ := by rw [vecNorm_ket]; ring
        have h2 : μ j ≤ muL2 := by
          dsimp only [muL2]
          have hsq : (μ j) ^ 2 ≤ ∑ i : Fin M, (μ i) ^ 2 :=
            Finset.single_le_sum (fun i _ => sq_nonneg (μ i)) (Finset.mem_univ j)
          calc μ j = Real.sqrt ((μ j) ^ 2) := (Real.sqrt_sq (hμ j)).symm
            _ ≤ Real.sqrt (∑ i : Fin M, (μ i) ^ 2) := Real.sqrt_le_sqrt hsq
        exact h1.trans ((hG j).trans h2)
      have hN_ge : 256 * (muL2 / ε) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 256 (Nat.ceil (256 * (muL2 / ε))))
      have hθ_le : |θ_j| ≤ 1 / 4 := by
        dsimp only [θ_j, t_eff]
        have hsimp : 64 * Real.pi / ε * g j / (2 * Real.pi * (N : ℝ)) =
            32 * g j / (ε * (N : ℝ)) := by
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [hε.ne', hpi, hNpos.ne']
          ring
        rw [hsimp, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32),
          abs_of_pos (mul_pos hε hNpos), div_le_iff₀ (mul_pos hε hNpos)]
        have hmul : 256 * muL2 ≤ ε * (N : ℝ) := by
          have := mul_le_mul_of_nonneg_left hN_ge hε.le
          have hcancel : ε * (256 * (muL2 / ε)) = 256 * muL2 := by field_simp [hε.ne']
          linarith
        linarith
      have hRθ : R * θ_j = g j := by
        dsimp only [R, θ_j]
        have hpiN : (2 * Real.pi * (N : ℝ)) ≠ 0 := by positivity
        field_simp [ht.ne', hpiN]
      have hR32 : R * (32 / (N : ℝ)) = ε := by
        dsimp only [R, t_eff]
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hε.ne', hpi, hNpos.ne']
        ring
      have h32N_le : (32 : ℝ) / (N : ℝ) ≤ 1 / 8 := by
        have hN_r : (256 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN256
        rw [div_le_iff₀ hNpos]; linarith
      have hbad_sub : Finset.univ.filter (fun y : Fin N => ε < |hugginsDecodeCoord N R y - g j|) ⊆
          Finset.univ.filter (fun y : Fin N =>
            (32 : ℝ) / (N : ℝ) < circArcDist ((y.val : ℝ) / (N : ℝ)) θ_j) := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        by_contra hle
        push Not at hle
        have hdist18 : circArcDist ((y.val : ℝ) / (N : ℝ)) θ_j ≤ 1 / 8 := hle.trans h32N_le
        have heq := abs_hugginsDecodeCoord_sub_eq hN hR y hθ_le hdist18
        rw [hRθ] at heq
        have hbound : |hugginsDecodeCoord N R y - g j| ≤ ε := by
          rw [heq, ← hR32]
          exact mul_le_mul_of_nonneg_left hle hR.le
        linarith
      have hmarg := huggins_ideal_coord_marginal hN g t_eff j
        (fun y => ε < |hugginsDecodeCoord N R y - g j|) hU_ideal
      have hfejer := fejer_single_tail_radius hN (c := 32) (by omega) θ_j
      calc probEvent ((stdBasisPOVM (Fin M → Fin N)).measure (MState.pure ψ_ideal)) E
          = ∑ y ∈ Finset.univ.filter (fun y : Fin N => ε < |hugginsDecodeCoord N R y - g j|),
              fejerKernel N θ_j y := hmarg
        _ ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin N =>
              (32 : ℝ) / (N : ℝ) < circArcDist ((y.val : ℝ) / (N : ℝ)) θ_j),
              fejerKernel N θ_j y :=
            Finset.sum_le_sum_of_subset_of_nonneg hbad_sub fun y _ _ => by
              unfold fejerKernel; exact sq_nonneg _
        _ ≤ 1 / (2 * ((32 : ℝ) - 1)) := by simpa using hfejer
        _ ≤ 1 / 32 := by norm_num
    -- Sub-step B: `L2` state distance `vecNorm (ψ_run.vec - ψ_ideal.vec) ≤ 1 / 32`.
    have hdist_le : vecNorm (ψ_run.vec - ψ_ideal.vec) ≤ 1 / 32 := by
      have hsq_eq : vecNormSq (ψ_run.vec - ψ_ideal.vec) =
          vecNormSq (unitaryEvol (hugginsDiagHerm (gawPhaseVal G ψ m s)) (-t_eff) *ᵥ
              (hugginsUniformKet M N hN).vec -
            unitaryEvol (hugginsDiagHerm f_ideal) (-t_eff) *ᵥ
              (hugginsUniformKet M N hN).vec) := by
        have hlin : ψ_run.vec - ψ_ideal.vec =
            hugginsInvQFT M N *ᵥ
              (unitaryEvol (hugginsDiagHerm (gawPhaseVal G ψ m s)) (-t_eff) *ᵥ
                (hugginsUniformKet M N hN).vec -
              unitaryEvol (hugginsDiagHerm f_ideal) (-t_eff) *ᵥ
                (hugginsUniformKet M N hN).vec) := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; rfl
        rw [hlin]
        exact vecNormSq_unitary_mulVec (hugginsInvQFT_unitary hN) _
      have hphase := phase_state_vecNormSq_le hN (gawPhaseVal G ψ m s) f_ideal ht.le
      have hl1 := gaw_grid_L1_error_le hN G μ hG hμ hmu_pos ψ hm
      have hpow_ge : (2 : ℝ) ^ 19 * (muL2 / ε) ≤ (2 : ℝ) ^ (4 * m) := by
        have hmu_le_X : muL2 / ε ≤ X := by
          have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          have h1 : muL2 / ε ≤ 1 + muL2 / ε := by linarith
          have h2 : 1 + muL2 / ε ≤ (M : ℝ) * (1 + muL2 / ε) := by
            nlinarith [div_nonneg hmu_pos.le hε.le]
          exact (h1.trans h2).trans (le_max_right _ _)
        have hlog_le : Real.logb 2 X ≤ (Nat.ceil (paperLog X) : ℝ) :=
          (logb_two_le_paperLog X).trans (Nat.le_ceil _)
        have hX_le_pow : X ≤ (2 : ℝ) ^ (Nat.ceil (paperLog X)) := by
          have hbase : X = (2 : ℝ) ^ (Real.logb 2 X) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hX_pos).symm
          conv_lhs => rw [hbase]
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
        have hexp_le : 19 + Nat.ceil (paperLog X) ≤ 4 * m := by dsimp only [m]; omega
        calc (2 : ℝ) ^ 19 * (muL2 / ε)
            ≤ (2 : ℝ) ^ 19 * X := mul_le_mul_of_nonneg_left hmu_le_X (by positivity)
          _ ≤ (2 : ℝ) ^ 19 * (2 : ℝ) ^ (Nat.ceil (paperLog X)) :=
              mul_le_mul_of_nonneg_left hX_le_pow (by positivity)
          _ = (2 : ℝ) ^ (19 + Nat.ceil (paperLog X)) := (pow_add 2 19 _).symm
          _ ≤ (2 : ℝ) ^ (4 * m) := pow_le_pow_right₀ (by norm_num) hexp_le
      have ht_le : t_eff ≤ 256 / ε := by
        dsimp only [t_eff]
        exact div_le_div_of_nonneg_right (by linarith [Real.pi_le_four]) hε.le
      have hsq_le : vecNormSq (ψ_run.vec - ψ_ideal.vec) ≤ (1 / 32 : ℝ) ^ 2 := by
        calc vecNormSq (ψ_run.vec - ψ_ideal.vec)
            ≤ 2 * t_eff * (muL2 / (2 : ℝ) ^ (4 * m)) := by
              rw [hsq_eq]
              exact hphase.trans (mul_le_mul_of_nonneg_left hl1 (by positivity))
          _ ≤ 2 * (256 / ε) * (muL2 / (2 : ℝ) ^ (4 * m)) := by
              gcongr
          _ = 512 * (muL2 / ε) / (2 : ℝ) ^ (4 * m) := by ring
          _ ≤ 512 * (muL2 / ε) / ((2 : ℝ) ^ 19 * (muL2 / ε)) := by
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
          _ = (1 / 32 : ℝ) ^ 2 := by
              have hrat : (muL2 / ε) ≠ 0 := (div_pos hmu_pos hε).ne'
              field_simp [hrat]; norm_num
      have hnsq : vecNorm (ψ_run.vec - ψ_ideal.vec) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
        rw [vecNorm_sq]; exact hsq_le
      nlinarith [vecNorm_nonneg (ψ_run.vec - ψ_ideal.vec)]
    -- Sub-step C: Combine via `stdBasis_probEvent_sub_le_vecNorm`.
    have hpert := stdBasis_probEvent_sub_le_vecNorm ψ_run ψ_ideal E
    have hsub := (abs_le.mp hpert).2
    linarith

end SingleRunSpec

end WUP.ADAPTGradients
