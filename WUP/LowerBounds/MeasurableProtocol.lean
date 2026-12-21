import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import WUP.Foundations

/-!
# Measurable Adaptive Quantum Batch Protocols & Finite-Tree Transfer (`WUP.LowerBounds.MeasurableProtocol`)

Core measure-theoretic protocol model and backward-induction finite-tree transfer engine for
Appendix I (`app_causal_lb.tex:3–39`, `app_symmetric.tex:20–69`) and Item 12 of the v26 review.

## Main Contents
1. **Generalized (Continuous-Outcome) POVMs (`MeasurablePOVM`):**
   - Arbitrary measurable space `(Ω, ℳ)` with PSD effects `effect A : HermitianMat α ℂ`, weak
     countable additivity, induced Born-rule probability measure `bornMeasure σ : Measure Ω`,
     exact finite-partition `pushforward` to `POVM (Fin m) α`, discrete embedding `ofDiscrete`,
     `0`-copy classical randomness `ofProbMeasure`, continuous operator-density constructor
     `ofDensity`, and isometry pullback `pullbackIsometry`.
2. **General Measurable Adaptive Batch Protocols (`MeasurableAdaptiveProtocol d Out B`):**
   - Arbitrary per-round measurable spaces `Ω t`, measurable adaptive halting rule `shouldHalt`,
     output map `haltOut`, batch size `batchSize ≤ B`, and adaptive `MeasurablePOVM` kernel.
   - Genuine infinite-trajectory probability measure `pathMeasure S : Measure (Path P)` via
     Mathlib's Ionescu–Tulcea theorem (`ProbabilityTheory.Kernel.trajMeasure`), with measurable
     stopping time `stoppingTime : Path P → ℕ∞`, `stoppedOut : Path P → Out`, `totalCopies : Path P → ℕ∞`,
     almost-sure termination `terminatesAS`, decision-event probability `eventProb`, and exact
     expected copy count `expectedCopies`.
   - Private randomized adaptive mixtures (`MixAdaptiveProtocol`, embedding into round `0` as a
     `0`-copy draw) and private randomized nonadaptive schedules (`MeasurableFixedSchedule`,
     `MixNonadaptiveSchedule`).
3. **Master Measurable-to-Finite Transfer Theorems & 3-Run Amplification:**
   - `measurable_to_finite_transfer`: approximates ANY almost-surely terminating measurable
     protocol (with finite expected copies on a finite family of supplies `S : ι → BatchSupply d B`
     and measurable decision events `E : ι → Set Out`) within any `η > 0` by a FINITE
     `AdaptiveBatchProtocol d Out B` — requiring ZERO discrete-TV convergence on atomless raw
     records!
   - `measurable_to_finite_transfer_bounded`: hard copy-cap variant (`∀ τ, transcriptCopies τ ≤ m`)
     used for Lemma I.3 (`lem_sym_transfer` / `lem_sym_transfer_real`).
   - `repeatThreeProtocol`, `median3Real`, `plurality3`, `threeRun_boost_exists_eta`: exact 3-run
     amplification handling boundary thresholds (`δ = 1/3`, `2/3`) without slack loss.
4. **Concrete Continuous-Readout Geometric-Stopping Regression Test (`geomContinuousProtocol`):**
   - Explicit atomless Lebesgue-density 1-qubit protocol on `ℝ` with measurable state-dependent
     adaptive basis choice (`Z` vs `X`), exact `Geom(1/2)` stopping time (`Pr[τ > T] = 2^{-T} > 0`,
     `terminatesAS`, `expectedCopies = 2`), and concrete finite-tree transfer check.
-/

noncomputable section

namespace WUP.LowerBounds

open BigOperators Finset Function MeasureTheory ProbabilityTheory WUP.Foundations
open scoped ENNReal NNReal ComplexOrder Matrix HermitianMat InnerProductSpace

/-! ## Section 1: Generalized (Continuous-Outcome) POVMs (`MeasurablePOVM`) -/

section MeasurablePOVMSec

/-- Two Hermitian matrices having identical Born-rule expectations on all mixed states are equal. -/
lemma hermitian_eq_of_forall_mstate_exp_val {α : Type} [Fintype α] [DecidableEq α]
    {A B : HermitianMat α ℂ} (h : ∀ σ : MState α, σ.exp_val A = σ.exp_val B) : A = B := by
  by_cases hne : IsEmpty α
  · apply HermitianMat.ext; ext x; exact isEmptyElim x
  · rw [not_isEmpty_iff] at hne
    have hdiag : ∀ x : α, A.mat x x = B.mat x x := by
      intro x
      let e_x : Ket α := ⟨fun z => if z = x then 1 else 0, by
        rw [Finset.sum_eq_single x]
        · simp
        · intro z _ hz; simp [hz]
        · simp⟩
      have hx := h (MState.pure e_x)
      have hval : ∀ M : HermitianMat α ℂ,
          (MState.pure e_x).exp_val M = (M.mat x x).re := by
        intro M
        rw [MState.exp_val, HermitianMat.inner_eq_re_trace]
        simp only [MState.pure, RCLike.re_to_complex]
        change ((Matrix.vecMulVec e_x.vec (star e_x.vec) * M.mat).trace).re = _
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
          e_x, Pi.star_apply]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hy; simp [hy]
          · simp
        · intro y _ hy
          refine Finset.sum_eq_zero fun z _ => by simp [hy]
        · simp
      rw [hval A, hval B] at hx
      have himA : (A.mat x x).im = 0 := by
        have hself : star (A.mat x x) = A.mat x x := by
          have := congrFun (congrFun A.H.eq x) x
          simpa [Matrix.conjTranspose_apply] using this
        have := congrArg Complex.im hself
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      have himB : (B.mat x x).im = 0 := by
        have hself : star (B.mat x x) = B.mat x x := by
          have := congrFun (congrFun B.H.eq x) x
          simpa [Matrix.conjTranspose_apply] using this
        have := congrArg Complex.im hself
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      exact Complex.ext hx (by rw [himA, himB])
    have hoff : ∀ x y : α, x ≠ y → A.mat x y = B.mat x y := by
      intro x y hxy
      let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
      have hc_sq : Complex.normSq c = 1 / 2 := by
        simp only [c, Complex.normSq_ofReal]
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
      have hcc : star c * c = (1 / 2 : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, hc_sq]
        norm_num
      -- Ket `ψ₁ = (|x⟩ + |y⟩) / √2` extracts `Re(M_{x,y})`.
      let ψ₁ : Ket α :=
        ⟨fun z => if z = x then c else if z = y then c else 0, by
          simp_rw [← Complex.normSq_eq_norm_sq]
          have hs : ∑ z : α, Complex.normSq (if z = x then c else if z = y then c else 0) =
              Complex.normSq c + Complex.normSq c := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
            simp only [↓reduceIte]
            congr 1
            rw [Finset.sum_eq_single y]
            · simp [Ne.symm hxy]
            · intro z hz hzy
              have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
              simp [hzx, hzy]
            · intro hy; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩) hy
          rw [hs, hc_sq]; norm_num⟩
      -- Ket `ψ₂ = (|x⟩ + i |y⟩) / √2` extracts `Im(M_{x,y})`.
      let ψ₂ : Ket α :=
        ⟨fun z => if z = x then c else if z = y then Complex.I * c else 0, by
          simp_rw [← Complex.normSq_eq_norm_sq]
          have hIc : Complex.normSq (Complex.I * c) = 1 / 2 := by
            rw [map_mul, Complex.normSq_I, one_mul, hc_sq]
          have hs : ∑ z : α, Complex.normSq (if z = x then c else if z = y then Complex.I * c else 0) =
              Complex.normSq c + Complex.normSq (Complex.I * c) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
            simp only [↓reduceIte]
            congr 1
            rw [Finset.sum_eq_single y]
            · simp [Ne.symm hxy]
            · intro z hz hzy
              have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
              simp [hzx, hzy]
            · intro hy; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩) hy
          rw [hs, hc_sq, hIc]; norm_num⟩
      have hexp_two : ∀ (M : HermitianMat α ℂ) (u v : ℂ) (hψ : Ket α),
          (∀ z, hψ.vec z = if z = x then u else if z = y then v else 0) →
          (MState.pure hψ).exp_val M =
            (star u * u * M.mat x x + star u * v * M.mat x y +
              star v * u * M.mat y x + star v * v * M.mat y y).re := by
        intro M u v hψ hψ_eq
        rw [MState.exp_val, HermitianMat.inner_eq_re_trace]
        simp only [MState.pure, RCLike.re_to_complex]
        congr 1
        change (Matrix.vecMulVec hψ.vec (star hψ.vec) * M.mat).trace = _
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
          Pi.star_apply, hψ_eq]
        have hsum_xy : ∀ f : α → ℂ, (∀ z, z ≠ x → z ≠ y → f z = 0) →
            ∑ z : α, f z = f x + f y := by
          intro f hf
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
          congr 1
          rw [Finset.sum_eq_single y]
          · intro z hz hzy
            exact hf z (Finset.mem_erase.mp hz).1 hzy
          · intro hy; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩) hy
        rw [hsum_xy _ (fun z hzx hzy => Finset.sum_eq_zero fun w _ => by simp [hzx, hzy])]
        rw [hsum_xy _ (fun w hwx hwy => by simp [hwx, hwy]),
            hsum_xy _ (fun w hwx hwy => by simp [hwx, hwy])]
        simp only [↓reduceIte, Ne.symm hxy]
        ring
      have h1 := h (MState.pure ψ₁)
      rw [hexp_two A c c ψ₁ (fun _ => rfl), hexp_two B c c ψ₁ (fun _ => rfl)] at h1
      have h2 := h (MState.pure ψ₂)
      rw [hexp_two A c (Complex.I * c) ψ₂ (fun _ => rfl),
          hexp_two B c (Complex.I * c) ψ₂ (fun _ => rfl)] at h2
      have hA_yx : A.mat y x = star (A.mat x y) := by
        have := congrFun (congrFun A.H.eq y) x
        simpa [Matrix.conjTranspose_apply] using this.symm
      have hB_yx : B.mat y x = star (B.mat x y) := by
        have := congrFun (congrFun B.H.eq y) x
        simpa [Matrix.conjTranspose_apply] using this.symm
      have hre : (A.mat x y).re = (B.mat x y).re := by
        rw [hA_yx, hB_yx, hdiag x, hdiag y, hcc] at h1
        have hsimp : ∀ z : ℂ,
            ((1 / 2 : ℂ) * B.mat x x + (1 / 2 : ℂ) * z + (1 / 2 : ℂ) * star z +
              (1 / 2 : ℂ) * B.mat y y).re =
            (1 / 2 : ℝ) * (B.mat x x).re + z.re + (1 / 2 : ℝ) * (B.mat y y).re := by
          intro z
          simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
            Complex.conj_im]
          norm_num
          ring
        rw [hsimp (A.mat x y), hsimp (B.mat x y)] at h1
        linarith
      have him : (A.mat x y).im = (B.mat x y).im := by
        have hI1 : star c * (Complex.I * c) = (1 / 2 : ℂ) * Complex.I := by
          calc star c * (Complex.I * c) = (star c * c) * Complex.I := by ring
            _ = (1 / 2 : ℂ) * Complex.I := by rw [hcc]
        have hI2 : star (Complex.I * c) * c = -(1 / 2 : ℂ) * Complex.I := by
          rw [star_mul, Complex.star_def, Complex.conj_I]
          calc star c * (-Complex.I) * c = -(star c * c) * Complex.I := by ring
            _ = -(1 / 2 : ℂ) * Complex.I := by rw [hcc]
        have hI3 : star (Complex.I * c) * (Complex.I * c) = (1 / 2 : ℂ) := by
          rw [star_mul, Complex.star_def, Complex.conj_I]
          calc star c * (-Complex.I) * (Complex.I * c) = (star c * c) * (-(Complex.I * Complex.I)) := by ring
            _ = (1 / 2 : ℂ) := by rw [hcc, Complex.I_mul_I]; ring
        rw [hA_yx, hB_yx, hdiag x, hdiag y, hcc, hI1, hI2, hI3] at h2
        have hsimp : ∀ z : ℂ,
            ((1 / 2 : ℂ) * B.mat x x + (1 / 2 : ℂ) * Complex.I * z +
              -(1 / 2 : ℂ) * Complex.I * star z + (1 / 2 : ℂ) * B.mat y y).re =
            (1 / 2 : ℝ) * (B.mat x x).re - z.im + (1 / 2 : ℝ) * (B.mat y y).re := by
          intro z
          simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
            Complex.star_def, Complex.conj_re, Complex.conj_im]
          norm_num
          ring
        rw [hsimp (A.mat x y), hsimp (B.mat x y)] at h2
        linarith
      exact Complex.ext hre him
    apply HermitianMat.ext
    ext x y
    by_cases hxy : x = y
    · subst hxy; exact hdiag x
    · exact hoff x y hxy

/-- A generalized (possibly continuous-outcome) POVM on a measurable space `(Ω, ℳ)` acting on a
    finite-dimensional quantum system `α`. -/
structure MeasurablePOVM (Ω : Type) [MeasurableSpace Ω] (α : Type) [Fintype α] [DecidableEq α] where
  effect : Set Ω → HermitianMat α ℂ
  effect_nonneg : ∀ A, MeasurableSet A → 0 ≤ effect A
  effect_empty : effect ∅ = 0
  effect_univ : effect Set.univ = 1
  effect_iUnion : ∀ (σ : MState α) (s : ℕ → Set Ω),
    (∀ n, MeasurableSet (s n)) → Pairwise (Disjoint on s) →
    ENNReal.ofReal (σ.exp_val (effect (⋃ n, s n))) =
      ∑' n, ENNReal.ofReal (σ.exp_val (effect (s n)))

namespace MeasurablePOVM

variable {Ω : Type} [MeasurableSpace Ω] {α : Type} [Fintype α] [DecidableEq α]

/-- Born-rule probability measure induced by `M : MeasurablePOVM Ω α` on state `σ : MState α`. -/
def bornMeasure (M : MeasurablePOVM Ω α) (σ : MState α) : Measure Ω :=
  Measure.ofMeasurable
    (fun A _ => ENNReal.ofReal (σ.exp_val (M.effect A)))
    (by simp [M.effect_empty])
    (fun s hs hdisj => M.effect_iUnion σ s hs hdisj)

lemma bornMeasure_apply (M : MeasurablePOVM Ω α) (σ : MState α) {A : Set Ω}
    (hA : MeasurableSet A) :
    M.bornMeasure σ A = ENNReal.ofReal (σ.exp_val (M.effect A)) :=
  Measure.ofMeasurable_apply A hA

lemma exp_val_effect_nonneg (M : MeasurablePOVM Ω α) (σ : MState α) {A : Set Ω}
    (hA : MeasurableSet A) :
    0 ≤ σ.exp_val (M.effect A) := by
  exact HermitianMat.inner_ge_zero σ.nonneg (M.effect_nonneg A hA)

instance instIsProbabilityMeasure (M : MeasurablePOVM Ω α) (σ : MState α) :
    IsProbabilityMeasure (M.bornMeasure σ) where
  measure_univ := by
    rw [bornMeasure_apply M σ MeasurableSet.univ, M.effect_univ]
    have h1 : σ.exp_val (1 : HermitianMat α ℂ) = 1 := by
      simp [MState.exp_val, HermitianMat.inner_one, σ.tr]
    rw [h1, ENNReal.ofReal_one]

/-- Pushforward of a generalized POVM along any measurable finite partition `f : Ω → Fin m`
    produces a genuine finite `POVM (Fin m) α` with exact Born-rule probabilities. -/
def pushforward (M : MeasurablePOVM Ω α) {m : ℕ} (f : Ω → Fin m) (hf : Measurable f) :
    POVM (Fin m) α where
  mats := fun j => M.effect (f ⁻¹' {j})
  nonneg := fun j => M.effect_nonneg _ (hf (MeasurableSet.singleton j))
  normalized := by
    apply hermitian_eq_of_forall_mstate_exp_val
    intro σ
    have h1 : σ.exp_val (1 : HermitianMat α ℂ) = 1 := by
      simp [MState.exp_val, HermitianMat.inner_one, σ.tr]
    rw [h1]
    have hsum : σ.exp_val (∑ j : Fin m, M.effect (f ⁻¹' {j})) =
        ∑ j : Fin m, σ.exp_val (M.effect (f ⁻¹' {j})) := by
      simp [MState.exp_val, inner_sum]
    rw [hsum]
    have hpre : (⋃ j : Fin m, f ⁻¹' {j}) = Set.univ := by
      ext ω; simp
    have hdisj : Pairwise (Disjoint on fun j : Fin m => f ⁻¹' {j}) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro ω hi hj
      exact hij (hi.symm.trans hj)
    have hmeas : ∀ j : Fin m, MeasurableSet (f ⁻¹' {j}) := fun j => hf (MeasurableSet.singleton j)
    have hμ := measure_iUnion hdisj hmeas (μ := M.bornMeasure σ)
    rw [hpre, measure_univ] at hμ
    simp only [tsum_fintype] at hμ
    have hrew : ∀ j : Fin m, M.bornMeasure σ (f ⁻¹' {j}) =
        ENNReal.ofReal (σ.exp_val (M.effect (f ⁻¹' {j}))) :=
      fun j => M.bornMeasure_apply σ (hmeas j)
    simp_rw [hrew] at hμ
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => M.exp_val_effect_nonneg σ (hmeas j))] at hμ
    have hnn : 0 ≤ ∑ j : Fin m, σ.exp_val (M.effect (f ⁻¹' {j})) :=
      Finset.sum_nonneg fun j _ => M.exp_val_effect_nonneg σ (hmeas j)
    have := congrArg ENNReal.toReal hμ
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal hnn] at this
    exact this.symm

lemma pushforward_measure_apply (M : MeasurablePOVM Ω α) {m : ℕ} (f : Ω → Fin m) (hf : Measurable f)
    (σ : MState α) (j : Fin m) :
    ENNReal.ofReal ((M.pushforward f hf).measure σ j : ℝ) = M.bornMeasure σ (f ⁻¹' {j}) := by
  rw [M.bornMeasure_apply σ (hf (MeasurableSet.singleton j))]
  simp [POVM.measure, pushforward, MState.exp_val, ProbDistribution.mk', real_inner_comm]

/-- Embed any finite `POVM (Fin m) α` as a `MeasurablePOVM (Fin m) α` (discrete σ-algebra). -/
def ofDiscrete {m : ℕ} (Λ : POVM (Fin m) α) : MeasurablePOVM (Fin m) α where
  effect := fun A =>
    letI := Classical.decPred (· ∈ A)
    ∑ j : Fin m, if j ∈ A then Λ.mats j else 0
  effect_nonneg := fun A _ => by
    classical
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact Λ.nonneg j
    · exact le_refl 0
  effect_empty := by classical simp
  effect_univ := by classical simp [Λ.normalized]
  effect_iUnion := fun σ s _ hdisj => by
    classical
    have hval : ∀ A : Set (Fin m),
        σ.exp_val (∑ j : Fin m, if j ∈ A then Λ.mats j else 0) =
          ∑ j : Fin m, if j ∈ A then (Λ.measure σ j : ℝ) else 0 := by
      intro A
      simp only [MState.exp_val, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [POVM.measure, ProbDistribution.mk', real_inner_comm]
    simp_rw [hval]
    have hnn : ∀ A : Set (Fin m), ∀ j : Fin m,
        0 ≤ (if j ∈ A then (Λ.measure σ j : ℝ) else 0) := fun A j => by
      split_ifs
      · exact prob_nonneg _ _
      · exact le_refl 0
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hnn _ j)]
    have hswap : ∀ s_fin : Finset (Fin m),
        (∑' n : ℕ, ∑ j ∈ s_fin, ENNReal.ofReal (if j ∈ s n then (Λ.measure σ j : ℝ) else 0)) =
          ∑ j ∈ s_fin, ∑' n : ℕ, ENNReal.ofReal (if j ∈ s n then (Λ.measure σ j : ℝ) else 0) := by
      intro s_fin
      induction s_fin using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [ENNReal.tsum_add, ih]
    rw [hswap Finset.univ]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : ∃ n, j ∈ s n
    · rcases hj with ⟨n₀, hn₀⟩
      have hmem : j ∈ ⋃ n, s n := Set.mem_iUnion.mpr ⟨n₀, hn₀⟩
      simp only [hmem, ↓reduceIte]
      rw [tsum_eq_single n₀]
      · simp only [hn₀, ↓reduceIte]
      · intro n hn
        have hnot : j ∉ s n := fun hjn => Set.disjoint_left.mp (hdisj hn) hjn hn₀
        simp only [hnot, ↓reduceIte, ENNReal.ofReal_zero]
    · push Not at hj
      have hnot : j ∉ ⋃ n, s n := by simpa using hj
      simp only [hnot, ↓reduceIte, ENNReal.ofReal_zero]
      symm
      refine ENNReal.tsum_eq_zero.mpr fun n => ?_
      simp only [hj n, ↓reduceIte, ENNReal.ofReal_zero]

/-- Any probability measure `ν : Measure Ω` induces a trivial (`0`-copy / state-independent)
    `MeasurablePOVM Ω α` via `effect A := ν.real A • 1`. -/
def ofProbMeasure (ν : Measure Ω) [IsProbabilityMeasure ν] : MeasurablePOVM Ω α where
  effect := fun A => (ν A).toReal • (1 : HermitianMat α ℂ)
  effect_nonneg := fun A _ =>
    smul_nonneg ENNReal.toReal_nonneg (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one)
  effect_empty := by simp
  effect_univ := by simp [measure_univ]
  effect_iUnion := fun σ s hs hdisj => by
    have h1 : ∀ A : Set Ω, σ.exp_val ((ν A).toReal • (1 : HermitianMat α ℂ)) = (ν A).toReal := by
      intro A
      simp [MState.exp_val, HermitianMat.inner_one, σ.tr]
    simp_rw [h1]
    have hfin : ∀ A : Set Ω, ENNReal.ofReal (ν A).toReal = ν A :=
      fun A => ENNReal.ofReal_toReal (measure_ne_top ν A)
    simp_rw [hfin]
    exact measure_iUnion hdisj hs

lemma ofProbMeasure_bornMeasure (ν : Measure Ω) [IsProbabilityMeasure ν] (σ : MState α) :
    (ofProbMeasure (α := α) ν).bornMeasure σ = ν := by
  ext A hA
  rw [bornMeasure_apply _ σ hA]
  simp [ofProbMeasure, MState.exp_val, HermitianMat.inner_one, σ.tr,
    ENNReal.ofReal_toReal (measure_ne_top ν A)]

private def densityEffect (μ : Measure Ω) (dens : Ω → HermitianMat α ℂ) (A : Set Ω) :
    HermitianMat α ℂ :=
  ⟨Matrix.of fun x y => ∫ ω in A, (dens ω).mat x y ∂μ, by
    ext x y
    change star (∫ ω in A, (dens ω).mat y x ∂μ) = ∫ ω in A, (dens ω).mat x y ∂μ
    rw [Complex.star_def, ← integral_conj]
    have hHerm : ∀ ω, (starRingEnd ℂ) ((dens ω).mat y x) = (dens ω).mat x y := fun ω => by
      have := congrFun (congrFun (dens ω).H.eq x) y
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
    simp_rw [hHerm]⟩

private lemma densityEffect_exp_val (μ : Measure Ω) (dens : Ω → HermitianMat α ℂ)
    (hint : ∀ x y : α, Integrable (fun ω => (dens ω).mat x y) μ)
    (σ : MState α) (A : Set Ω) :
    σ.exp_val (densityEffect μ dens A) = ∫ ω in A, σ.exp_val (dens ω) ∂μ := by
  have hR : ∀ ω, σ.exp_val (dens ω) = (∑ x : α, ∑ y : α, σ.m x y * (dens ω).mat y x).re := fun ω => by
    rw [MState.exp_val, HermitianMat.inner_eq_re_trace]
    simp [RCLike.re_to_complex, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hrhs : (∫ ω in A, σ.exp_val (dens ω) ∂μ) =
      ∫ ω in A, (∑ x : α, ∑ y : α, σ.m x y * (dens ω).mat y x).re ∂μ := by
    simp_rw [hR]
  rw [hrhs, MState.exp_val, HermitianMat.inner_eq_re_trace]
  simp only [densityEffect, RCLike.re_to_complex, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hterm : ∀ x y : α, Integrable (fun ω => σ.m x y * (dens ω).mat y x) (μ.restrict A) :=
    fun x y => (hint y x).integrableOn.const_mul (σ.m x y)
  have hint_sum : Integrable (fun ω => ∑ x : α, ∑ y : α, σ.m x y * (dens ω).mat y x) (μ.restrict A) :=
    integrable_finsetSum Finset.univ fun x _ =>
      integrable_finsetSum Finset.univ fun y _ => hterm x y
  have hre : (∫ ω in A, (∑ x : α, ∑ y : α, σ.m x y * (dens ω).mat y x).re ∂μ) =
      (∫ ω in A, (∑ x : α, ∑ y : α, σ.m x y * (dens ω).mat y x) ∂μ).re :=
    integral_re hint_sum
  rw [hre]
  change (∑ x : α, ∑ y : α, σ.m x y * ∫ ω in A, (dens ω).mat y x ∂μ).re = _
  congr 1
  rw [integral_finsetSum Finset.univ (fun x _ =>
    integrable_finsetSum Finset.univ fun y _ => hterm x y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum Finset.univ (fun y _ => hterm x y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul]

/-- Continuous operator-density POVM constructor: given a base measure `μ : Measure Ω` and a
    measurable family of PSD Hermitian matrices `ρ_op : Ω → HermitianMat α ℂ` whose entries are
    `μ`-integrable and integrate to `1`, `A ↦ ∫ ω in A, ρ_op ω ∂μ` defines a genuine
    `MeasurablePOVM Ω α` (e.g., continuous Lebesgue / Gaussian / phase readouts!). -/
def ofDensity (μ : Measure Ω) (dens : Ω → HermitianMat α ℂ)
    (hdens_nn : ∀ ω, 0 ≤ dens ω)
    (hint : ∀ x y : α, Integrable (fun ω => (dens ω).mat x y) μ)
    (hnorm : ∀ x y : α, ∫ ω, (dens ω).mat x y ∂μ = (1 : Matrix α α ℂ) x y) :
    MeasurablePOVM Ω α where
  effect := densityEffect μ dens
  effect_nonneg := fun A _ => by
    let M : HermitianMat α ℂ := densityEffect μ dens A
    change 0 ≤ M
    rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨M.H, fun v => ?_⟩
    have hsum_int : ∀ x y : α,
        Integrable (fun ω => star (v x) * (dens ω).mat x y * v y) (μ.restrict A) :=
      fun x y => ((hint x y).integrableOn.const_mul (star (v x))).mul_const (v y)
    have hrew : star v ⬝ᵥ M.mat *ᵥ v =
        ∫ ω in A, (star v ⬝ᵥ (dens ω).mat *ᵥ v) ∂μ := by
      have hM : ∀ x y : α, M.mat x y = ∫ ω in A, (dens ω).mat x y ∂μ := fun _ _ => rfl
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, hM]
      rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => by
        simpa [mul_assoc] using hsum_int x y)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum _ (fun y _ => by simpa [mul_assoc] using hsum_int x y)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_const_mul, integral_mul_const]
    rw [hrew]
    have hpt : ∀ ω, 0 ≤ star v ⬝ᵥ (dens ω).mat *ᵥ v := fun ω =>
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (HermitianMat.zero_le_iff.mp (hdens_nn ω))).2 v
    have hre_nn : ∀ ω, 0 ≤ (star v ⬝ᵥ (dens ω).mat *ᵥ v).re := fun ω =>
      (Complex.le_def.mp (hpt ω)).1
    have him_eq : ∀ ω, (star v ⬝ᵥ (dens ω).mat *ᵥ v).im = 0 := fun ω =>
      ((Complex.le_def.mp (hpt ω)).2).symm
    have hint_quad : Integrable (fun ω => star v ⬝ᵥ (dens ω).mat *ᵥ v) (μ.restrict A) := by
      have heq : (fun ω => star v ⬝ᵥ (dens ω).mat *ᵥ v) =
          fun ω => ∑ x : α, ∑ y : α, star (v x) * (dens ω).mat x y * v y := by
        funext ω; simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
      rw [heq]
      exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hsum_int x y
    rw [Complex.le_def]
    constructor
    · rw [show (0 : ℂ).re = 0 from rfl, ← RCLike.re_to_complex, ← integral_re hint_quad]
      exact integral_nonneg hre_nn
    · rw [show (0 : ℂ).im = 0 from rfl, ← RCLike.im_to_complex, ← integral_im hint_quad]
      simp [him_eq]
  effect_empty := by
    apply HermitianMat.ext; ext x y; simp [densityEffect]
  effect_univ := by
    apply HermitianMat.ext; ext x y
    change ∫ ω in Set.univ, (dens ω).mat x y ∂μ = (1 : Matrix α α ℂ) x y
    rw [Measure.restrict_univ]; exact hnorm x y
  effect_iUnion := fun σ s hs hdisj => by
    simp_rw [densityEffect_exp_val μ dens hint σ]
    have hpt_nn : ∀ ω, 0 ≤ σ.exp_val (dens ω) := fun ω =>
      HermitianMat.inner_ge_zero σ.nonneg (hdens_nn ω)
    have hint_exp : Integrable (fun ω => σ.exp_val (dens ω)) μ := by
      have heq : (fun ω => σ.exp_val (dens ω)) =
          fun ω => (∑ x : α, ∑ y : α, σ.m x y * (dens ω).mat y x).re := by
        funext ω
        rw [MState.exp_val, HermitianMat.inner_eq_re_trace]
        simp [RCLike.re_to_complex, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [heq]
      exact (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
        (hint y x).const_mul (σ.m x y)).re
    have hofReal : ∀ A : Set Ω, ENNReal.ofReal (∫ ω in A, σ.exp_val (dens ω) ∂μ) =
        ∫⁻ ω in A, ENNReal.ofReal (σ.exp_val (dens ω)) ∂μ := fun A =>
      ofReal_integral_eq_lintegral_ofReal hint_exp.integrableOn
        (Filter.Eventually.of_forall hpt_nn)
    simp_rw [hofReal]
    exact lintegral_iUnion hs hdisj _

lemma ofDensity_bornMeasure_apply (μ : Measure Ω) (dens : Ω → HermitianMat α ℂ)
    (hdens_nn : ∀ ω, 0 ≤ dens ω)
    (hint : ∀ x y : α, Integrable (fun ω => (dens ω).mat x y) μ)
    (hnorm : ∀ x y : α, ∫ ω, (dens ω).mat x y ∂μ = (1 : Matrix α α ℂ) x y)
    (σ : MState α) {A : Set Ω} (hA : MeasurableSet A) :
    (ofDensity μ dens hdens_nn hint hnorm).bornMeasure σ A =
      ∫⁻ ω in A, ENNReal.ofReal (σ.exp_val (dens ω)) ∂μ := by
  rw [bornMeasure_apply _ σ hA]
  change ENNReal.ofReal (σ.exp_val (densityEffect μ dens A)) = _
  rw [densityEffect_exp_val μ dens hint σ A]
  have hint_exp : Integrable (fun ω => σ.exp_val (dens ω)) μ := by
    have heq : (fun ω => σ.exp_val (dens ω)) =
        fun ω => (∑ x : α, ∑ y : α, σ.m x y * (dens ω).mat y x).re := by
      funext ω
      rw [MState.exp_val, HermitianMat.inner_eq_re_trace]
      simp [RCLike.re_to_complex, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [heq]
    exact (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      (hint y x).const_mul (σ.m x y)).re
  exact ofReal_integral_eq_lintegral_ofReal hint_exp.integrableOn
    (Filter.Eventually.of_forall fun ω => HermitianMat.inner_ge_zero σ.nonneg (hdens_nn ω))

/-- Relabel a generalized POVM along a basis equivalence `e : α ≃ β`. -/
def reindex {β : Type} [Fintype β] [DecidableEq β]
    (M : MeasurablePOVM Ω α) (e : α ≃ β) : MeasurablePOVM Ω β where
  effect := fun A => (M.effect A).reindex e
  effect_nonneg := fun A hA => by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_reindex]
    exact (HermitianMat.zero_le_iff.mp (M.effect_nonneg A hA)).submatrix e.symm
  effect_empty := by simp [M.effect_empty]
  effect_univ := by simp [M.effect_univ]
  effect_iUnion := fun σ s hs hdisj => by
    have hre : ∀ A : Set Ω, σ.exp_val ((M.effect A).reindex e) =
        (σ.relabel e).exp_val (M.effect A) := by
      intro A
      rw [MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
      simp only [RCLike.re_to_complex, MState.relabel_M, HermitianMat.mat_reindex,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      congr 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      rfl
    simp_rw [hre]
    exact M.effect_iUnion (σ.relabel e) s hs hdisj

/-- Pull back a generalized POVM on `β` along an isometry `V : Matrix β α ℂ` (`Vᴴ * V = 1`). -/
def pullbackIsometry {β : Type} [Fintype β] [DecidableEq β]
    (M : MeasurablePOVM Ω β) (V : Matrix β α ℂ) (hV : Vᴴ * V = 1) : MeasurablePOVM Ω α where
  effect := fun A => (M.effect A).conj Vᴴ
  effect_nonneg := fun A hA => HermitianMat.conj_nonneg Vᴴ (M.effect_nonneg A hA)
  effect_empty := by simp [M.effect_empty]
  effect_univ := by
    apply HermitianMat.ext
    simp [M.effect_univ, HermitianMat.conj_apply_mat, hV]
  effect_iUnion := fun σ s hs hdisj => by
    let σ' : MState β :=
      { M := σ.M.conj V
        nonneg := HermitianMat.conj_nonneg V σ.nonneg
        tr := by
          rw [HermitianMat.trace_eq_re_trace, HermitianMat.conj_apply_mat, Matrix.trace_mul_cycle,
            hV, Matrix.one_mul]
          exact σ.tr }
    have hval : ∀ A : Set Ω, σ.exp_val ((M.effect A).conj Vᴴ) = σ'.exp_val (M.effect A) := by
      intro A
      rw [MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
      simp only [RCLike.re_to_complex, σ', HermitianMat.conj_apply_mat, Matrix.conjTranspose_conjTranspose]
      congr 1
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]
    simp_rw [hval]
    exact M.effect_iUnion σ' s hs hdisj

lemma pullbackIsometry_bornMeasure {β : Type} [Fintype β] [DecidableEq β]
    (M : MeasurablePOVM Ω β) (V : Matrix β α ℂ) (hV : Vᴴ * V = 1)
    (σ : MState α) (σ' : MState β) (hσ' : σ'.M = σ.M.conj V) :
    (M.pullbackIsometry V hV).bornMeasure σ = M.bornMeasure σ' := by
  ext A hA
  rw [bornMeasure_apply _ σ hA, bornMeasure_apply _ σ' hA]
  congr 1
  rw [MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  simp only [pullbackIsometry, RCLike.re_to_complex, hσ', HermitianMat.conj_apply_mat,
    Matrix.conjTranspose_conjTranspose]
  congr 1
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

end MeasurablePOVM

end MeasurablePOVMSec

/-! ## Section 2: `MeasurableAdaptiveProtocol`, Ionescu–Tulcea Law, Stopping Time & Mixtures -/

section MeasurableProtocolSec

/-- Per-coordinate space for Ionescu–Tulcea trajectories: coordinate `0` is a dummy root `PUnit`,
    and coordinate `t + 1` is the round-`t` outcome space `Ω t`. -/
abbrev StepSpace (Ω : ℕ → Type) : ℕ → Type
  | 0 => PUnit
  | t + 1 => Ω t

instance instMeasurableSpaceStepSpace (Ω : ℕ → Type) [inst : ∀ t, MeasurableSpace (Ω t)] :
    ∀ n : ℕ, MeasurableSpace (StepSpace Ω n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | t + 1 => inst t

/-- History prefix up to round `t` (`(i : Finset.Iic t) → StepSpace Ω i`), matching
    `ProbabilityTheory.Kernel.traj` verbatim! -/
abbrev Hist (Ω : ℕ → Type) (t : ℕ) : Type :=
  (i : Finset.Iic t) → StepSpace Ω i

/-- Infinite classical trajectory `(n : ℕ) → StepSpace Ω n`. -/
abbrev Path (Ω : ℕ → Type) : Type :=
  (n : ℕ) → StepSpace Ω n

/-- Unique root history at round `0`. -/
def rootHist (Ω : ℕ → Type) : Hist Ω 0 := fun i =>
  match i with
  | ⟨0, _⟩ => PUnit.unit
  | ⟨n + 1, h⟩ => absurd (Finset.mem_Iic.mp h) (by omega)

lemma hist0_eq_root {Ω : ℕ → Type} (h : Hist Ω 0) : h = rootHist Ω := by
  funext ⟨i, hi⟩
  have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hi)
  subst hi0; rfl

/-- Extend a round-`t` history `h : Hist Ω t` by a round-`t` outcome `ω : Ω t`. -/
def extendHist {Ω : ℕ → Type} [∀ t, MeasurableSpace (Ω t)] (t : ℕ) (h : Hist Ω t) (ω : Ω t) :
    Hist Ω (t + 1) :=
  IicProdIoc t (t + 1) (h, MeasurableEquiv.piSingleton (X := StepSpace Ω) t ω)

lemma measurable_extendHist {Ω : ℕ → Type} [∀ t, MeasurableSpace (Ω t)] (t : ℕ) :
    Measurable (fun p : Hist Ω t × Ω t => extendHist t p.1 p.2) := by
  unfold extendHist
  exact measurable_IicProdIoc.comp
    (measurable_fst.prodMk ((MeasurableEquiv.piSingleton (X := StepSpace Ω) t).measurable.comp measurable_snd))

/-- Restrict a history `h : Hist Ω b` to an earlier round `a ≤ b`. -/
def restrictHist {Ω : ℕ → Type} {a b : ℕ} (hab : a ≤ b) (h : Hist Ω b) : Hist Ω a :=
  fun i => h ⟨i.1, Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp i.2) hab)⟩

lemma measurable_restrictHist {Ω : ℕ → Type} [∀ t, MeasurableSpace (Ω t)] {a b : ℕ} (hab : a ≤ b) :
    Measurable (restrictHist (Ω := Ω) hab) :=
  measurable_pi_iff.mpr fun i =>
    measurable_pi_apply (⟨i.1, Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp i.2) hab)⟩ : Finset.Iic b)

lemma restrictHist_extendHist {Ω : ℕ → Type} [∀ t, MeasurableSpace (Ω t)] {a t : ℕ} (hat : a ≤ t)
    (h : Hist Ω t) (ω : Ω t) :
    restrictHist (Nat.le_succ_of_le hat) (extendHist t h ω) = restrictHist hat h := by
  funext ⟨i, hi⟩
  have hit : i ≤ t := le_trans (Finset.mem_Iic.mp hi) hat
  simp only [restrictHist, extendHist, IicProdIoc_def, hit, ↓reduceDIte]

lemma restrictHist_self {Ω : ℕ → Type} (t : ℕ) (h : Hist Ω t) :
    restrictHist (le_refl t) h = h := rfl

lemma restrictHist_frestrictLe {Ω : ℕ → Type} {a b : ℕ} (hab : a ≤ b) (ω : Path Ω) :
    restrictHist hab (Preorder.frestrictLe b ω) = Preorder.frestrictLe a ω := rfl

/-- A general measurable adaptive quantum batch protocol on `d` with batch size cap `B` and
    measurable output space `(Out, ℳ_Out)`:
    - Arbitrary measurable outcome spaces `(Ω t, ℳ_t)` at every round `t : ℕ` (may be continuous /
      atomless, e.g. `ℝ`).
    - Measurable adaptive stopping rule `shouldHalt t h : Bool`, output `haltOut t h : Out`,
      batch size `batchSize t h ≤ B`, and adaptive generalized POVM `povm t h`. -/
structure MeasurableAdaptiveProtocol (d : Type) [Fintype d] [DecidableEq d]
    (Out : Type) [MeasurableSpace Out] (B : ℕ) where
  Ω : ℕ → Type
  instMeas : ∀ t, MeasurableSpace (Ω t)
  defaultOut : Out
  shouldHalt : (t : ℕ) → Hist Ω t → Bool
  measurable_shouldHalt : ∀ t, @Measurable _ _
    (@MeasurableSpace.pi _ _ (fun (i : Finset.Iic t) => instMeasurableSpaceStepSpace Ω (inst := instMeas) i.1))
    inferInstance (shouldHalt t)
  haltOut : (t : ℕ) → Hist Ω t → Out
  measurable_haltOut : ∀ t, @Measurable _ _
    (@MeasurableSpace.pi _ _ (fun (i : Finset.Iic t) => instMeasurableSpaceStepSpace Ω (inst := instMeas) i.1))
    inferInstance (haltOut t)
  batchSize : (t : ℕ) → Hist Ω t → ℕ
  batchSize_le : ∀ t h, batchSize t h ≤ B
  measurable_batchSize : ∀ t, @Measurable _ _
    (@MeasurableSpace.pi _ _ (fun (i : Finset.Iic t) => instMeasurableSpaceStepSpace Ω (inst := instMeas) i.1))
    inferInstance (batchSize t)
  povm : (t : ℕ) → (h : Hist Ω t) →
    @MeasurablePOVM (Ω t) (instMeas t) (Fin (batchSize t h) → d) _ _
  measurable_povm : ∀ (t : ℕ) (k : ℕ) (_hk : k ≤ B) (σ : MState (Fin k → d))
    (A : Set (Ω t)), @MeasurableSet _ (instMeas t) A →
    @Measurable _ _
      (@MeasurableSpace.pi _ _ (fun (i : Finset.Iic t) => instMeasurableSpaceStepSpace Ω (inst := instMeas) i.1))
      inferInstance
      (fun h : Hist Ω t =>
        if hEq : batchSize t h = k then
          ENNReal.ofReal ((σ.relabel (Equiv.arrowCongr (finCongr hEq) (Equiv.refl d))).exp_val
            ((povm t h).effect A))
        else 0)

namespace MeasurableAdaptiveProtocol

variable {d Out : Type} [Fintype d] [DecidableEq d] [MeasurableSpace Out] {B : ℕ}

attribute [instance] MeasurableAdaptiveProtocol.instMeas

/-- Round-`t` Markov kernel on `(Hist P.Ω t) → StepSpace P.Ω (t + 1)` induced by batch supply `S`. -/
def stepKernel (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) (t : ℕ) :
    Kernel (Hist P.Ω t) (StepSpace P.Ω (t + 1)) where
  toFun := fun h => (P.povm t h).bornMeasure (S (P.batchSize t h) (P.batchSize_le t h))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hEq_sum : (fun h : Hist P.Ω t =>
        (P.povm t h).bornMeasure (S (P.batchSize t h) (P.batchSize_le t h)) A) =
        fun h => ∑ k : Fin (B + 1),
          if hEq : P.batchSize t h = k.val then
            ENNReal.ofReal
              (((S k.val (Nat.lt_succ_iff.mp k.2)).relabel
                  (Equiv.arrowCongr (finCongr hEq) (Equiv.refl d))).exp_val
                ((P.povm t h).effect A))
          else 0 := by
      funext h
      let k₀ : Fin (B + 1) := ⟨P.batchSize t h, Nat.lt_succ_of_le (P.batchSize_le t h)⟩
      rw [Finset.sum_eq_single k₀]
      · simp only [k₀, ↓reduceDIte]
        rw [(P.povm t h).bornMeasure_apply _ hA]
        congr 2
      · intro k _ hk
        have hne : P.batchSize t h ≠ k.val := fun heq => hk (Fin.ext heq.symm)
        simp [hne]
      · simp
    rw [hEq_sum]
    refine Finset.measurable_sum Finset.univ fun k _ => ?_
    exact P.measurable_povm t k.val (Nat.lt_succ_iff.mp k.2) (S k.val (Nat.lt_succ_iff.mp k.2)) A hA

instance instIsMarkovKernelStepKernel (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) (t : ℕ) :
    IsMarkovKernel (P.stepKernel S t) where
  isProbabilityMeasure := fun h =>
    MeasurablePOVM.instIsProbabilityMeasure (P.povm t h) (S (P.batchSize t h) (P.batchSize_le t h))

/-- Genuine infinite-trajectory probability measure on `Path P.Ω` via Ionescu–Tulcea. -/
def pathMeasure (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) : Measure (Path P.Ω) :=
  Kernel.trajMeasure (Measure.dirac PUnit.unit) (P.stepKernel S)

instance instIsProbabilityMeasurePath (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) :
    IsProbabilityMeasure (P.pathMeasure S) := by
  have : ∀ t, IsMarkovKernel (P.stepKernel S t) := P.instIsMarkovKernelStepKernel S
  have : IsProbabilityMeasure (Measure.dirac (PUnit.unit : StepSpace P.Ω 0)) :=
    Measure.dirac.isProbabilityMeasure
  unfold pathMeasure; infer_instance

/-- Does trajectory `ω` halt for the FIRST time at exact round `t`? -/
def haltsAt (P : MeasurableAdaptiveProtocol d Out B) (t : ℕ) (ω : Path P.Ω) : Bool :=
  P.shouldHalt t (Preorder.frestrictLe t ω) &&
    decide (∀ s ∈ Finset.range t, P.shouldHalt s (Preorder.frestrictLe s ω) = false)

lemma measurable_haltsAt (P : MeasurableAdaptiveProtocol d Out B) (t : ℕ) :
    Measurable (P.haltsAt t) := by
  unfold haltsAt
  have h1 : Measurable (fun ω : Path P.Ω => P.shouldHalt t (Preorder.frestrictLe t ω)) :=
    (P.measurable_shouldHalt t).comp (Preorder.measurable_frestrictLe t)
  have h2 : Measurable (fun ω : Path P.Ω =>
      decide (∀ s ∈ Finset.range t, P.shouldHalt s (Preorder.frestrictLe s ω) = false)) := by
    have hset : MeasurableSet {ω : Path P.Ω |
        ∀ s ∈ Finset.range t, P.shouldHalt s (Preorder.frestrictLe s ω) = false} := by
      have heq : {ω : Path P.Ω |
          ∀ s ∈ Finset.range t, P.shouldHalt s (Preorder.frestrictLe s ω) = false} =
          ⋂ s ∈ Finset.range t, {ω : Path P.Ω | P.shouldHalt s (Preorder.frestrictLe s ω) = false} := by
        ext ω; simp
      rw [heq]
      exact MeasurableSet.biInter (Finset.countable_toSet _) fun s _ =>
        ((P.measurable_shouldHalt s).comp (Preorder.measurable_frestrictLe s)) (MeasurableSet.singleton false)
    have hrew : (fun ω : Path P.Ω =>
        decide (∀ s ∈ Finset.range t, P.shouldHalt s (Preorder.frestrictLe s ω) = false)) =
        fun ω => if ∀ s ∈ Finset.range t, P.shouldHalt s (Preorder.frestrictLe s ω) = false then true else false := by
      funext ω; by_cases h : ∀ s ∈ Finset.range t, P.shouldHalt s (Preorder.frestrictLe s ω) = false <;> simp
    rw [hrew]
    exact Measurable.ite hset measurable_const measurable_const
  exact (Measurable.of_discrete (f := fun p : Bool × Bool => p.1 && p.2)).comp (h1.prodMk h2)

/-- Stopping time `τ : Path P.Ω → ℕ∞`: first round `t` where `shouldHalt t (ω|_t) = true`,
    or `⊤` if the protocol never halts along `ω`. -/
def stoppingTime (P : MeasurableAdaptiveProtocol d Out B) (ω : Path P.Ω) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : P.shouldHalt t (Preorder.frestrictLe t ω) = true), (t : ℕ∞)

lemma stoppingTime_eq_coe_iff (P : MeasurableAdaptiveProtocol d Out B) (t : ℕ) (ω : Path P.Ω) :
    P.stoppingTime ω = (t : ℕ∞) ↔ P.haltsAt t ω = true := by
  unfold stoppingTime haltsAt
  simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_range]
  constructor
  · intro h
    by_cases ht : P.shouldHalt t (Preorder.frestrictLe t ω) = true
    · refine ⟨ht, fun s hs => ?_⟩
      by_contra hne
      have hs_t : P.shouldHalt s (Preorder.frestrictLe s ω) = true := by
        cases hval : P.shouldHalt s (Preorder.frestrictLe s ω) <;> simp_all
      have hle : (⨅ (u : ℕ) (_ : P.shouldHalt u (Preorder.frestrictLe u ω) = true), (u : ℕ∞)) ≤ (s : ℕ∞) :=
        iInf₂_le s hs_t
      rw [h] at hle
      have : t ≤ s := Nat.cast_le.mp hle
      omega
    · exfalso
      have hge : ((t + 1 : ℕ) : ℕ∞) ≤ ⨅ (u : ℕ) (_ : P.shouldHalt u (Preorder.frestrictLe u ω) = true), (u : ℕ∞) := by
        refine le_iInf₂ fun u hu => ?_
        by_contra hlt
        push Not at hlt
        have hu_le : u ≤ t := by
          have : u < t + 1 := Nat.cast_lt.mp hlt
          omega
        by_cases hut : u = t
        · subst hut; exact ht hu
        · have hle : (⨅ (v : ℕ) (_ : P.shouldHalt v (Preorder.frestrictLe v ω) = true), (v : ℕ∞)) ≤ (u : ℕ∞) :=
            iInf₂_le u hu
          rw [h] at hle
          have : t ≤ u := Nat.cast_le.mp hle
          omega
      rw [h] at hge
      have : t + 1 ≤ t := Nat.cast_le.mp hge
      omega
  · rintro ⟨ht, hprev⟩
    apply le_antisymm
    · exact iInf₂_le t ht
    · refine le_iInf₂ fun u hu => ?_
      by_contra hlt
      push Not at hlt
      have hu_lt : u < t := Nat.cast_lt.mp hlt
      have := hprev u hu_lt
      rw [this] at hu
      exact Bool.false_ne_true hu

lemma stoppingTime_le_iff (P : MeasurableAdaptiveProtocol d Out B) (T : ℕ) (ω : Path P.Ω) :
    P.stoppingTime ω ≤ (T : ℕ∞) ↔ ∃ t ≤ T, P.haltsAt t ω = true := by
  constructor
  · intro h
    have hlt_top : P.stoppingTime ω ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top T) h
    rcases ENat.ne_top_iff_exists.mp hlt_top with ⟨t, ht⟩
    refine ⟨t, ?_, (P.stoppingTime_eq_coe_iff t ω).mp ht.symm⟩
    rw [← ht] at h
    exact Nat.cast_le.mp h
  · rintro ⟨t, htT, hhalt⟩
    rw [(P.stoppingTime_eq_coe_iff t ω).mpr hhalt]
    exact Nat.cast_le.mpr htT

lemma stoppingTime_lt_top_iff (P : MeasurableAdaptiveProtocol d Out B) (ω : Path P.Ω) :
    P.stoppingTime ω < ⊤ ↔ ∃ t : ℕ, P.haltsAt t ω = true := by
  constructor
  · intro h
    rcases ENat.ne_top_iff_exists.mp h.ne with ⟨t, ht⟩
    exact ⟨t, (P.stoppingTime_eq_coe_iff t ω).mp ht.symm⟩
  · rintro ⟨t, ht⟩
    rw [(P.stoppingTime_eq_coe_iff t ω).mpr ht]
    exact ENat.natCast_lt_top t

lemma haltsAt_unique (P : MeasurableAdaptiveProtocol d Out B) {t₁ t₂ : ℕ} {ω : Path P.Ω}
    (h1 : P.haltsAt t₁ ω = true) (h2 : P.haltsAt t₂ ω = true) : t₁ = t₂ := by
  have e1 := (P.stoppingTime_eq_coe_iff t₁ ω).mpr h1
  have e2 := (P.stoppingTime_eq_coe_iff t₂ ω).mpr h2
  exact Nat.cast_injective (e1.symm.trans e2)

/-- Classical output produced at stopping time `τ(ω)` (or `defaultOut` on `{τ = ⊤}`). -/
def stoppedOut (P : MeasurableAdaptiveProtocol d Out B) (ω : Path P.Ω) : Out :=
  match P.stoppingTime ω with
  | ⊤ => P.defaultOut
  | (t : ℕ) => P.haltOut t (Preorder.frestrictLe t ω)

lemma stoppedOut_of_haltsAt (P : MeasurableAdaptiveProtocol d Out B) {t : ℕ} {ω : Path P.Ω}
    (h : P.haltsAt t ω = true) :
    P.stoppedOut ω = P.haltOut t (Preorder.frestrictLe t ω) := by
  unfold stoppedOut
  rw [(P.stoppingTime_eq_coe_iff t ω).mpr h]

/-- Copies consumed at round `t` along trajectory `ω` (`batchSize t (ω|_t)` if the protocol has
    not yet halted at or before round `t`, and `0` otherwise). -/
def stepCopies (P : MeasurableAdaptiveProtocol d Out B) (t : ℕ) (ω : Path P.Ω) : ℕ :=
  letI := Classical.dec (∀ s ∈ Finset.range (t + 1), P.shouldHalt s (Preorder.frestrictLe s ω) = false)
  if ∀ s ∈ Finset.range (t + 1), P.shouldHalt s (Preorder.frestrictLe s ω) = false then
    P.batchSize t (Preorder.frestrictLe t ω)
  else 0

lemma measurable_stepCopies (P : MeasurableAdaptiveProtocol d Out B) (t : ℕ) :
    Measurable (P.stepCopies t) := by
  unfold stepCopies
  have hcond : MeasurableSet {ω : Path P.Ω |
      ∀ s ∈ Finset.range (t + 1), P.shouldHalt s (Preorder.frestrictLe s ω) = false} := by
    have hset : {ω : Path P.Ω |
        ∀ s ∈ Finset.range (t + 1), P.shouldHalt s (Preorder.frestrictLe s ω) = false} =
        ⋂ s ∈ Finset.range (t + 1), {ω : Path P.Ω | P.shouldHalt s (Preorder.frestrictLe s ω) = false} := by
      ext ω; simp
    rw [hset]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun s _ =>
      ((P.measurable_shouldHalt s).comp (Preorder.measurable_frestrictLe s)) (MeasurableSet.singleton false)
  exact Measurable.ite hcond ((P.measurable_batchSize t).comp (Preorder.measurable_frestrictLe t)) measurable_const

/-- Cumulative copies consumed in the first `T` rounds (`0, 1, ..., T - 1`). -/
def copiesBefore (P : MeasurableAdaptiveProtocol d Out B) (T : ℕ) (ω : Path P.Ω) : ℕ :=
  ∑ t ∈ Finset.range T, P.stepCopies t ω

/-- Total copies consumed along infinite trajectory `ω`, as an `ENNReal` (`∑' t, stepCopies t ω`). -/
def totalCopies (P : MeasurableAdaptiveProtocol d Out B) (ω : Path P.Ω) : ENNReal :=
  ∑' t : ℕ, (P.stepCopies t ω : ENNReal)

lemma totalCopies_eq_iSup_copiesBefore (P : MeasurableAdaptiveProtocol d Out B) (ω : Path P.Ω) :
    P.totalCopies ω = ⨆ T : ℕ, (P.copiesBefore T ω : ENNReal) := by
  unfold totalCopies copiesBefore
  rw [ENNReal.tsum_eq_iSup_nat]
  congr 1; funext T
  simp [Nat.cast_sum]

/-- Almost-sure termination of `P` under supply `S`: `Pr[τ < ⊤] = 1`. -/
def terminatesAS (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) : Prop :=
  P.pathMeasure S {ω | P.stoppingTime ω < ⊤} = 1

/-- Decision-event probability `Pr_{P, S}[τ < ⊤ ∧ stoppedOut ∈ E]` (as a real in `[0, 1]`). -/
def eventProb (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) (E : Set Out) : ℝ :=
  (P.pathMeasure S {ω | P.stoppingTime ω < ⊤ ∧ P.stoppedOut ω ∈ E}).toReal

/-- Expected copy count `E_{P, S}[totalCopies]` in `ENNReal` and `ℝ`. -/
def expectedCopiesENN (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) : ENNReal :=
  ∫⁻ ω, P.totalCopies ω ∂(P.pathMeasure S)

def expectedCopiesSupply (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) : ℝ :=
  (P.expectedCopiesENN S).toReal

def expectedCopies (P : MeasurableAdaptiveProtocol d Out B) (ρ : MState d) : ℝ :=
  P.expectedCopiesSupply (AdaptiveBatchProtocol.iidSupply ρ)

def hasFiniteCopies (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) : Prop :=
  P.expectedCopiesENN S ≠ ⊤

lemma eventProb_nonneg (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) (E : Set Out) :
    0 ≤ P.eventProb S E :=
  ENNReal.toReal_nonneg

lemma eventProb_le_one (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) (E : Set Out) :
    P.eventProb S E ≤ 1 := by
  unfold eventProb
  calc (P.pathMeasure S _).toReal ≤ (P.pathMeasure S Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    _ = 1 := by simp [measure_univ]

lemma expectedCopiesSupply_nonneg (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) :
    0 ≤ P.expectedCopiesSupply S :=
  ENNReal.toReal_nonneg

lemma expectedCopies_nonneg (P : MeasurableAdaptiveProtocol d Out B) (ρ : MState d) :
    0 ≤ P.expectedCopies ρ :=
  P.expectedCopiesSupply_nonneg _

lemma measurableSet_haltsAt_in (P : MeasurableAdaptiveProtocol d Out B) (t : ℕ)
    {E : Set Out} (hE : MeasurableSet E) :
    MeasurableSet {ω : Path P.Ω | P.haltsAt t ω = true ∧ P.haltOut t (Preorder.frestrictLe t ω) ∈ E} :=
  ((P.measurable_haltsAt t) (MeasurableSet.singleton true)).inter
    (((P.measurable_haltOut t).comp (Preorder.measurable_frestrictLe t)) hE)

lemma eventSet_eq_iUnion (P : MeasurableAdaptiveProtocol d Out B) (E : Set Out) :
    {ω : Path P.Ω | P.stoppingTime ω < ⊤ ∧ P.stoppedOut ω ∈ E} =
      ⋃ T : ℕ, {ω : Path P.Ω | P.stoppingTime ω ≤ (T : ℕ∞) ∧ P.stoppedOut ω ∈ E} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, P.stoppingTime_lt_top_iff, P.stoppingTime_le_iff]
  constructor
  · rintro ⟨⟨t, ht⟩, hout⟩; exact ⟨t, ⟨t, le_refl t, ht⟩, hout⟩
  · rintro ⟨_, ⟨t, _, ht⟩, hout⟩; exact ⟨⟨t, ht⟩, hout⟩

lemma haltSet_eq_iUnion (P : MeasurableAdaptiveProtocol d Out B) :
    {ω : Path P.Ω | P.stoppingTime ω < ⊤} =
      ⋃ T : ℕ, {ω : Path P.Ω | P.stoppingTime ω ≤ (T : ℕ∞)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, P.stoppingTime_lt_top_iff, P.stoppingTime_le_iff]
  constructor
  · rintro ⟨t, ht⟩; exact ⟨t, t, le_refl t, ht⟩
  · rintro ⟨_, t, _, ht⟩; exact ⟨t, ht⟩

lemma eventSet_le_eq_biUnion (P : MeasurableAdaptiveProtocol d Out B) (T : ℕ) (E : Set Out) :
    {ω : Path P.Ω | P.stoppingTime ω ≤ (T : ℕ∞) ∧ P.stoppedOut ω ∈ E} =
      ⋃ t ∈ Finset.range (T + 1),
        {ω : Path P.Ω | P.haltsAt t ω = true ∧ P.haltOut t (Preorder.frestrictLe t ω) ∈ E} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
    P.stoppingTime_le_iff]
  constructor
  · rintro ⟨⟨t, htT, hhalt⟩, hout⟩
    rw [P.stoppedOut_of_haltsAt hhalt] at hout
    exact ⟨t, htT, hhalt, hout⟩
  · rintro ⟨t, htT, hhalt, hout⟩
    refine ⟨⟨t, htT, hhalt⟩, ?_⟩
    rwa [P.stoppedOut_of_haltsAt hhalt]

lemma measurableSet_event_le (P : MeasurableAdaptiveProtocol d Out B) (T : ℕ)
    {E : Set Out} (hE : MeasurableSet E) :
    MeasurableSet {ω : Path P.Ω | P.stoppingTime ω ≤ (T : ℕ∞) ∧ P.stoppedOut ω ∈ E} := by
  rw [P.eventSet_le_eq_biUnion T E]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun t _ => P.measurableSet_haltsAt_in t hE

lemma measurableSet_event (P : MeasurableAdaptiveProtocol d Out B)
    {E : Set Out} (hE : MeasurableSet E) :
    MeasurableSet {ω : Path P.Ω | P.stoppingTime ω < ⊤ ∧ P.stoppedOut ω ∈ E} := by
  rw [P.eventSet_eq_iUnion E]
  exact MeasurableSet.iUnion fun T => P.measurableSet_event_le T hE

lemma measurableSet_halt_le (P : MeasurableAdaptiveProtocol d Out B) (T : ℕ) :
    MeasurableSet {ω : Path P.Ω | P.stoppingTime ω ≤ (T : ℕ∞)} := by
  have heq : {ω : Path P.Ω | P.stoppingTime ω ≤ (T : ℕ∞)} =
      {ω : Path P.Ω | P.stoppingTime ω ≤ (T : ℕ∞) ∧ P.stoppedOut ω ∈ (Set.univ : Set Out)} := by
    ext ω; simp
  rw [heq]
  exact P.measurableSet_event_le T MeasurableSet.univ

lemma measurableSet_halt (P : MeasurableAdaptiveProtocol d Out B) :
    MeasurableSet {ω : Path P.Ω | P.stoppingTime ω < ⊤} := by
  rw [P.haltSet_eq_iUnion]
  exact MeasurableSet.iUnion fun T => P.measurableSet_halt_le T

/-- **Horizon Continuity:** as `T → ∞`, `Pr[τ ≤ T ∧ stoppedOut ∈ E]` increases monotonically to
    `P.eventProb S E`, and `E[copiesBefore T]` increases monotonically to `P.expectedCopiesENN S`. -/
lemma eventProb_eq_iSup (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) {E : Set Out} (_hE : MeasurableSet E) :
    ENNReal.ofReal (P.eventProb S E) =
      ⨆ T : ℕ, P.pathMeasure S {ω | P.stoppingTime ω ≤ (T : ℕ∞) ∧ P.stoppedOut ω ∈ E} := by
  unfold eventProb
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _), P.eventSet_eq_iUnion E]
  refine Monotone.measure_iUnion fun T₁ T₂ hT ω ⟨h1, h2⟩ => ⟨h1.trans (Nat.cast_le.mpr hT), h2⟩

lemma expectedCopiesENN_eq_iSup (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) :
    P.expectedCopiesENN S =
      ⨆ T : ℕ, ∫⁻ ω, (P.copiesBefore T ω : ENNReal) ∂(P.pathMeasure S) := by
  unfold expectedCopiesENN
  have hrew : (fun ω => P.totalCopies ω) = fun ω => ⨆ T : ℕ, (P.copiesBefore T ω : ENNReal) :=
    funext fun ω => P.totalCopies_eq_iSup_copiesBefore ω
  rw [hrew]
  refine lintegral_iSup (fun T => ?_) (fun T₁ T₂ hT ω => ?_)
  · exact (measurable_from_top.comp (Finset.measurable_sum (Finset.range T) fun t _ =>
      P.measurable_stepCopies t))
  · exact Nat.cast_le.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hT)
      (fun _ _ _ => Nat.zero_le _))

/-- Tensor-power isometry `V^{⊗ k}` for `isometryPullback`. -/
private def isometryTensor {d_big d_small : Type} [Fintype d_big] [DecidableEq d_big]
    [Fintype d_small] [DecidableEq d_small] (V : Matrix d_big d_small ℂ) (k : ℕ) :
    Matrix (Fin k → d_big) (Fin k → d_small) ℂ :=
  Matrix.of fun x y => ∏ j : Fin k, V (x j) (y j)

private lemma isometryTensor_isometry {d_big d_small : Type} [Fintype d_big] [DecidableEq d_big]
    [Fintype d_small] [DecidableEq d_small] (V : Matrix d_big d_small ℂ) (hV : Vᴴ * V = 1) (k : ℕ) :
    (isometryTensor V k)ᴴ * isometryTensor V k = 1 := by
  ext y₁ y₂
  simp only [isometryTensor, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  have hprod : ∀ x : Fin k → d_big,
      star (∏ j, V (x j) (y₁ j)) * (∏ j, V (x j) (y₂ j)) =
        ∏ j, star (V (x j) (y₁ j)) * V (x j) (y₂ j) := fun x => by
    rw [star_prod, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [(Fintype.prod_sum (fun (j : Fin k) (x : d_big) =>
    star (V x (y₁ j)) * V x (y₂ j))).symm]
  have hcol : ∀ j : Fin k,
      ∑ x : d_big, star (V x (y₁ j)) * V x (y₂ j) = if y₁ j = y₂ j then 1 else 0 := fun j => by
    have := congrFun (congrFun hV (y₁ j)) (y₂ j)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  simp_rw [hcol]
  by_cases heq : y₁ = y₂
  · subst heq; simp
  · simp only [heq, ↓reduceIte]
    have hex : ∃ j, y₁ j ≠ y₂ j := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Pull back a `MeasurableAdaptiveProtocol` along an isometry `V : Matrix d_big d_small ℂ`
    (`Vᴴ * V = 1`), preserving stopping time, output, and exact trajectory law on `V ρ Vᴴ`! -/
def isometryPullback {d_big d_small Out : Type} [Fintype d_big] [DecidableEq d_big]
    [Fintype d_small] [DecidableEq d_small] [MeasurableSpace Out] {B : ℕ}
    (P : MeasurableAdaptiveProtocol d_big Out B)
    (V : Matrix d_big d_small ℂ) (hV : Vᴴ * V = 1) :
    MeasurableAdaptiveProtocol d_small Out B where
  Ω := P.Ω
  instMeas := P.instMeas
  defaultOut := P.defaultOut
  shouldHalt := P.shouldHalt
  measurable_shouldHalt := P.measurable_shouldHalt
  haltOut := P.haltOut
  measurable_haltOut := P.measurable_haltOut
  batchSize := P.batchSize
  batchSize_le := P.batchSize_le
  measurable_batchSize := P.measurable_batchSize
  povm := fun t h =>
    (P.povm t h).pullbackIsometry (isometryTensor V (P.batchSize t h))
      (isometryTensor_isometry V hV (P.batchSize t h))
  measurable_povm := fun t k hk σ A hA => by
    let Vk := isometryTensor V k
    have hVk : Vkᴴ * Vk = 1 := isometryTensor_isometry V hV k
    let σ_big : MState (Fin k → d_big) :=
      { M := σ.M.conj Vk
        nonneg := HermitianMat.conj_nonneg Vk σ.nonneg
        tr := by
          rw [HermitianMat.trace_eq_re_trace, HermitianMat.conj_apply_mat, Matrix.trace_mul_cycle,
            hVk, Matrix.one_mul]
          exact σ.tr }
    have heq_fun :
        (fun h : Hist P.Ω t =>
          if hEq : P.batchSize t h = k then
            ENNReal.ofReal ((σ.relabel (Equiv.arrowCongr (finCongr hEq) (Equiv.refl d_small))).exp_val
              (((P.povm t h).pullbackIsometry (isometryTensor V (P.batchSize t h))
                (isometryTensor_isometry V hV (P.batchSize t h))).effect A))
          else 0) =
        (fun h : Hist P.Ω t =>
          if hEq : P.batchSize t h = k then
            ENNReal.ofReal ((σ_big.relabel (Equiv.arrowCongr (finCongr hEq) (Equiv.refl d_big))).exp_val
              ((P.povm t h).effect A))
          else 0) := by
      funext h
      split_ifs with hEq
      · congr 1
        simp only [MeasurablePOVM.pullbackIsometry, MState.exp_val, HermitianMat.inner_eq_re_trace,
          RCLike.re_to_complex, HermitianMat.conj_apply_mat, Matrix.conjTranspose_conjTranspose]
        congr 1
        rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
        congr 1
        congr 1
        ext x₁ x₂
        simp only [σ_big, MState.relabel_M, HermitianMat.mat_reindex, Matrix.reindex_apply,
          Matrix.submatrix_apply, Matrix.mul_apply, HermitianMat.conj_apply_mat,
          Matrix.conjTranspose_apply, isometryTensor, Matrix.of_apply, Vk]
        let e : (Fin (P.batchSize t h) → d_small) ≃ (Fin k → d_small) :=
          Equiv.arrowCongr (finCongr hEq) (Equiv.refl d_small)
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        have hV1 : (∏ j : Fin (P.batchSize t h), V (x₁ j) (e.symm y₂ j)) =
            ∏ j : Fin k, V (x₁ ((finCongr hEq).symm j)) (y₂ j) := by
          rw [← Equiv.prod_comp (finCongr hEq).symm]
          refine Finset.prod_congr rfl fun j _ => ?_
          simp [e]
        have hV2 : (∏ j : Fin (P.batchSize t h), V (x₂ j) (e.symm y₁ j)) =
            ∏ j : Fin k, V (x₂ ((finCongr hEq).symm j)) (y₁ j) := by
          rw [← Equiv.prod_comp (finCongr hEq).symm]
          refine Finset.prod_congr rfl fun j _ => ?_
          simp [e]
        rw [hV1, hV2]
        simp only [Equiv.symm_symm]
        have he1 : Equiv.arrowCongr (finCongr hEq) (Equiv.refl d_small) (e.symm y₁) = y₁ := by
          ext j; simp [e]
        have he2 : Equiv.arrowCongr (finCongr hEq) (Equiv.refl d_small) (e.symm y₂) = y₂ := by
          ext j; simp [e]
        rw [he1, he2]
        simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply]
      · rfl
    rw [heq_fun]
    exact P.measurable_povm t k hk σ_big A hA

lemma isometryPullback_pathMeasure {d_big d_small Out : Type} [Fintype d_big] [DecidableEq d_big]
    [Fintype d_small] [DecidableEq d_small] [MeasurableSpace Out] {B : ℕ}
    (P : MeasurableAdaptiveProtocol d_big Out B)
    (V : Matrix d_big d_small ℂ) (hV : Vᴴ * V = 1)
    (ρ : MState d_small) (ρ_big : MState d_big) (hρ : ρ_big.M = ρ.M.conj V) :
    (P.isometryPullback V hV).pathMeasure (AdaptiveBatchProtocol.iidSupply ρ) =
      P.pathMeasure (AdaptiveBatchProtocol.iidSupply ρ_big) := by
  have hker : ∀ t, (P.isometryPullback V hV).stepKernel (AdaptiveBatchProtocol.iidSupply ρ) t =
      P.stepKernel (AdaptiveBatchProtocol.iidSupply ρ_big) t := by
    intro t
    ext h A hA
    let Vk_h := isometryTensor V (P.batchSize t h)
    have hVk_h : Vk_hᴴ * Vk_h = 1 := isometryTensor_isometry V hV (P.batchSize t h)
    change ((P.povm t h).pullbackIsometry Vk_h hVk_h).bornMeasure (ρ ⊗ᴹ^ P.batchSize t h) A =
      (P.povm t h).bornMeasure (ρ_big ⊗ᴹ^ P.batchSize t h) A
    have hpow : (ρ_big ⊗ᴹ^ P.batchSize t h).M =
        (ρ ⊗ᴹ^ P.batchSize t h).M.conj Vk_h := by
      apply HermitianMat.ext; ext x₁ x₂
      simp only [HermitianMat.conj_apply_mat, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Vk_h, isometryTensor, Matrix.of_apply]
      change (∏ j : Fin (P.batchSize t h), ρ_big.m (x₁ j) (x₂ j)) = _
      have hterm : ∀ j : Fin (P.batchSize t h),
          ρ_big.m (x₁ j) (x₂ j) =
            ∑ y₂ : d_small, ∑ y₁ : d_small, V (x₁ j) y₁ * ρ.m y₁ y₂ * star (V (x₂ j) y₂) := by
        intro j
        have := congrFun (congrFun (congrArg HermitianMat.mat hρ) (x₁ j)) (x₂ j)
        simp only [HermitianMat.conj_apply_mat, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Finset.sum_mul] at this
        exact this
      simp_rw [hterm]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      rw [Fintype.prod_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      change ∏ j, (V (x₁ j) (y₁ j) * ρ.m (y₁ j) (y₂ j) * star (V (x₂ j) (y₂ j))) =
        (∏ j, V (x₁ j) (y₁ j)) * (∏ j, ρ.m (y₁ j) (y₂ j)) * star (∏ j, V (x₂ j) (y₂ j))
      rw [star_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    rw [MeasurablePOVM.pullbackIsometry_bornMeasure _ _ _ _ (ρ_big ⊗ᴹ^ P.batchSize t h) hpow]
  simp only [pathMeasure]
  congr 1
  funext t
  exact hker t

end MeasurableAdaptiveProtocol

/-! ### Private Randomized Mixtures & Nonadaptive Measurable Schedules -/

/-- A private-randomness mixture of measurable adaptive protocols over an ARBITRARY probability
    space `(Ξ, ℱ_Ξ, ν)`. Every `MixAdaptiveProtocol` embeds losslessly into
    `MeasurableAdaptiveProtocol` by drawing `ξ ~ ν` in round `0` via a `0`-copy measurement! -/
structure MixAdaptiveProtocol (d : Type) [Fintype d] [DecidableEq d]
    (Out : Type) [MeasurableSpace Out] (B : ℕ) where
  Ξ : Type
  instMeasΞ : MeasurableSpace Ξ
  seedMeasure : Measure Ξ
  instProbSeed : IsProbabilityMeasure seedMeasure
  Ω : ℕ → Type
  instMeasΩ : ∀ t, MeasurableSpace (Ω t)
  defaultOut : Out
  shouldHalt : (t : ℕ) → Ξ → Hist Ω t → Bool
  measurable_shouldHalt : ∀ t, @Measurable _ _
    (@Prod.instMeasurableSpace _ _ instMeasΞ
      (@MeasurableSpace.pi _ _ (fun (i : Finset.Iic t) => instMeasurableSpaceStepSpace Ω (inst := instMeasΩ) i.1)))
    inferInstance (Function.uncurry (shouldHalt t))
  haltOut : (t : ℕ) → Ξ → Hist Ω t → Out
  measurable_haltOut : ∀ t, @Measurable _ _
    (@Prod.instMeasurableSpace _ _ instMeasΞ
      (@MeasurableSpace.pi _ _ (fun (i : Finset.Iic t) => instMeasurableSpaceStepSpace Ω (inst := instMeasΩ) i.1)))
    inferInstance (Function.uncurry (haltOut t))
  batchSize : (t : ℕ) → Ξ → Hist Ω t → ℕ
  batchSize_le : ∀ t ξ h, batchSize t ξ h ≤ B
  measurable_batchSize : ∀ t, @Measurable _ _
    (@Prod.instMeasurableSpace _ _ instMeasΞ
      (@MeasurableSpace.pi _ _ (fun (i : Finset.Iic t) => instMeasurableSpaceStepSpace Ω (inst := instMeasΩ) i.1)))
    inferInstance (Function.uncurry (batchSize t))
  povm : (t : ℕ) → (ξ : Ξ) → (h : Hist Ω t) →
    @MeasurablePOVM (Ω t) (instMeasΩ t) (Fin (batchSize t ξ h) → d) _ _
  measurable_povm : ∀ (t : ℕ) (k : ℕ) (_hk : k ≤ B) (σ : MState (Fin k → d))
    (A : Set (Ω t)), @MeasurableSet _ (instMeasΩ t) A →
    @Measurable _ _
      (@Prod.instMeasurableSpace _ _ instMeasΞ
        (@MeasurableSpace.pi _ _ (fun (i : Finset.Iic t) => instMeasurableSpaceStepSpace Ω (inst := instMeasΩ) i.1)))
      inferInstance
      (fun p : Ξ × Hist Ω t =>
        if hEq : batchSize t p.1 p.2 = k then
          ENNReal.ofReal ((σ.relabel (Equiv.arrowCongr (finCongr hEq) (Equiv.refl d))).exp_val
            ((povm t p.1 p.2).effect A))
        else 0)

namespace MixAdaptiveProtocol

variable {d Out : Type} [Fintype d] [DecidableEq d] [MeasurableSpace Out] {B : ℕ}

attribute [instance] MixAdaptiveProtocol.instMeasΞ MixAdaptiveProtocol.instProbSeed
  MixAdaptiveProtocol.instMeasΩ

/-- Fix seed `ξ : Ξ` to obtain the conditional measurable adaptive protocol `P.atSeed ξ`. -/
def atSeed (M : MixAdaptiveProtocol d Out B) (ξ : M.Ξ) : MeasurableAdaptiveProtocol d Out B where
  Ω := M.Ω
  instMeas := M.instMeasΩ
  defaultOut := M.defaultOut
  shouldHalt := fun t h => M.shouldHalt t ξ h
  measurable_shouldHalt := fun t => (M.measurable_shouldHalt t).comp (measurable_const.prodMk measurable_id)
  haltOut := fun t h => M.haltOut t ξ h
  measurable_haltOut := fun t => (M.measurable_haltOut t).comp (measurable_const.prodMk measurable_id)
  batchSize := fun t h => M.batchSize t ξ h
  batchSize_le := fun t h => M.batchSize_le t ξ h
  measurable_batchSize := fun t => (M.measurable_batchSize t).comp (measurable_const.prodMk measurable_id)
  povm := fun t h => M.povm t ξ h
  measurable_povm := fun t k hk σ A hA =>
    (M.measurable_povm t k hk σ A hA).comp (measurable_const.prodMk measurable_id)

/-- Shift a `StepSpace` by inserting `Ξ` at round `0` (so round `0` draws `ξ ~ seedMeasure`
    using `0` quantum copies, and round `t + 1` runs the original round `t`!). -/
abbrev shiftedΩ (M : MixAdaptiveProtocol d Out B) : ℕ → Type
  | 0 => M.Ξ
  | t + 1 => M.Ω t

abbrev instMeasShiftedΩ (M : MixAdaptiveProtocol d Out B) :
    ∀ t : ℕ, MeasurableSpace (M.shiftedΩ t)
  | 0 => M.instMeasΞ
  | t + 1 => M.instMeasΩ t

attribute [instance] MixAdaptiveProtocol.instMeasShiftedΩ

/-- Extract `(ξ, h)` from a shifted history at round `t + 1`. -/
def unshiftHist (M : MixAdaptiveProtocol d Out B) (t : ℕ) (h : Hist M.shiftedΩ (t + 1)) :
    M.Ξ × Hist M.Ω t :=
  (h ⟨1, Finset.mem_Iic.mpr (by omega)⟩,
   fun i =>
     match hi : i.1 with
     | 0 => PUnit.unit
     | s + 1 => h ⟨s + 2, Finset.mem_Iic.mpr (by
         have := Finset.mem_Iic.mp i.2; omega)⟩)

lemma measurable_unshiftHist (M : MixAdaptiveProtocol d Out B) (t : ℕ) :
    Measurable (M.unshiftHist t) := by
  unfold unshiftHist
  refine (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun ⟨j, hj⟩ => ?_)
  cases j with
  | zero => exact measurable_const
  | succ s => exact measurable_pi_apply (⟨s + 2, Finset.mem_Iic.mpr (by
      have := Finset.mem_Iic.mp hj; omega)⟩ : Finset.Iic (t + 1))

/-- Embed ANY `MixAdaptiveProtocol` into `MeasurableAdaptiveProtocol` (round `0` draws `ξ ~ ν`
    at `0` copy cost; subsequent rounds execute `M.atSeed ξ`). -/
def toMeasurable (M : MixAdaptiveProtocol d Out B) : MeasurableAdaptiveProtocol d Out B where
  Ω := M.shiftedΩ
  instMeas := M.instMeasShiftedΩ
  defaultOut := M.defaultOut
  shouldHalt := fun t h =>
    match t with
    | 0 => false
    | t' + 1 => let p := M.unshiftHist t' h; M.shouldHalt t' p.1 p.2
  measurable_shouldHalt := fun t => by
    cases t with
    | zero => exact measurable_const
    | succ t' => exact (M.measurable_shouldHalt t').comp (M.measurable_unshiftHist t')
  haltOut := fun t h =>
    match t with
    | 0 => M.defaultOut
    | t' + 1 => let p := M.unshiftHist t' h; M.haltOut t' p.1 p.2
  measurable_haltOut := fun t => by
    cases t with
    | zero => exact measurable_const
    | succ t' => exact (M.measurable_haltOut t').comp (M.measurable_unshiftHist t')
  batchSize := fun t h =>
    match t with
    | 0 => 0
    | t' + 1 => let p := M.unshiftHist t' h; M.batchSize t' p.1 p.2
  batchSize_le := fun t h => by
    cases t with
    | zero => exact Nat.zero_le B
    | succ t' => exact M.batchSize_le t' _ _
  measurable_batchSize := fun t => by
    cases t with
    | zero => exact measurable_const
    | succ t' => exact (M.measurable_batchSize t').comp (M.measurable_unshiftHist t')
  povm := fun t =>
    match t with
    | 0 => fun _ => @MeasurablePOVM.ofProbMeasure M.Ξ M.instMeasΞ (Fin 0 → d) _ _ M.seedMeasure M.instProbSeed
    | t' + 1 => fun h => M.povm t' (M.unshiftHist t' h).1 (M.unshiftHist t' h).2
  measurable_povm := fun t k hk σ A hA => by
    cases t with
    | zero =>
        classical
        intro s _
        change MeasurableSet ((fun _ : Hist M.shiftedΩ 0 =>
          if hEq : 0 = k then
            ENNReal.ofReal ((σ.relabel (Equiv.arrowCongr (finCongr hEq) (Equiv.refl d))).exp_val
              ((@MeasurablePOVM.ofProbMeasure M.Ξ M.instMeasΞ (Fin 0 → d) _ _ M.seedMeasure M.instProbSeed).effect A))
          else 0) ⁻¹' s)
        rw [Set.preimage_const]
        split_ifs <;> simp
    | succ t' =>
        exact (M.measurable_povm t' k hk σ A hA).comp (M.measurable_unshiftHist t')

end MixAdaptiveProtocol

/-- A nonadaptive measurable batch-`B` protocol: at every round `t`, the batch size `batchSize t`
    and generalized POVM `povm t` are FIXED independent of previous outcomes (while the stopping
    time `shouldHalt t h` and output `haltOut t h` remain arbitrary measurable functions of the
    observed history!). -/
structure MeasurableNonadaptiveProtocol (d : Type) [Fintype d] [DecidableEq d]
    (Out : Type) [MeasurableSpace Out] (B : ℕ) where
  Ω : ℕ → Type
  instMeas : ∀ t, MeasurableSpace (Ω t)
  defaultOut : Out
  batchSize : ℕ → ℕ
  batchSize_le : ∀ t, batchSize t ≤ B
  povm : (t : ℕ) → @MeasurablePOVM (Ω t) (instMeas t) (Fin (batchSize t) → d) _ _
  shouldHalt : (t : ℕ) → Hist Ω t → Bool
  measurable_shouldHalt : ∀ t, @Measurable _ _
    (@MeasurableSpace.pi _ _ (fun (i : Finset.Iic t) => instMeasurableSpaceStepSpace Ω (inst := instMeas) i.1))
    inferInstance (shouldHalt t)
  haltOut : (t : ℕ) → Hist Ω t → Out
  measurable_haltOut : ∀ t, @Measurable _ _
    (@MeasurableSpace.pi _ _ (fun (i : Finset.Iic t) => instMeasurableSpaceStepSpace Ω (inst := instMeas) i.1))
    inferInstance (haltOut t)

namespace MeasurableNonadaptiveProtocol

variable {d Out : Type} [Fintype d] [DecidableEq d] [MeasurableSpace Out] {B : ℕ}

attribute [instance] MeasurableNonadaptiveProtocol.instMeas

/-- View any `MeasurableNonadaptiveProtocol` as a `MeasurableAdaptiveProtocol`. -/
def toAdaptive (P : MeasurableNonadaptiveProtocol d Out B) : MeasurableAdaptiveProtocol d Out B where
  Ω := P.Ω
  instMeas := P.instMeas
  defaultOut := P.defaultOut
  shouldHalt := P.shouldHalt
  measurable_shouldHalt := P.measurable_shouldHalt
  haltOut := P.haltOut
  measurable_haltOut := P.measurable_haltOut
  batchSize := fun t _ => P.batchSize t
  batchSize_le := fun t _ => P.batchSize_le t
  measurable_batchSize := fun _ => measurable_const
  povm := fun t _ => P.povm t
  measurable_povm := fun _ _ _ _ _ _ => measurable_const

/-- Cumulative schedule copies in the first `T` rounds (deterministic for a fixed schedule!). -/
def prefixCopies (P : MeasurableNonadaptiveProtocol d Out B) (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, P.batchSize t

end MeasurableNonadaptiveProtocol

/-- **Private Randomized Nonadaptive Schedule (`MixNonadaptiveSchedule`, Item 12):**
    A private random seed `ξ` is drawn from an ARBITRARY probability space `(Ξ, ℱ_Ξ, ν)` before
    measurement begins, selecting a seed-dependent measurable nonadaptive protocol `sched ξ`.
    Success probability and expected copies are averaged over `(Ξ, ν)` — individual seeds `ξ`
    do NOT need to succeed with probability `≥ 1 - δ`! -/
structure MixNonadaptiveSchedule (d : Type) [Fintype d] [DecidableEq d]
    (Out : Type) [MeasurableSpace Out] (B : ℕ) where
  Ξ : Type
  instMeasΞ : MeasurableSpace Ξ
  seedMeasure : Measure Ξ
  instProbSeed : IsProbabilityMeasure seedMeasure
  sched : Ξ → MeasurableNonadaptiveProtocol d Out B
  measurable_eventProb : ∀ (S : AdaptiveBatchProtocol.BatchSupply d B) (E : Set Out),
    MeasurableSet E →
    @Measurable Ξ ℝ instMeasΞ inferInstance (fun ξ => ((sched ξ).toAdaptive).eventProb S E)
  measurable_expectedCopies : ∀ (S : AdaptiveBatchProtocol.BatchSupply d B),
    @Measurable Ξ ENNReal instMeasΞ inferInstance
      (fun ξ => ((sched ξ).toAdaptive).expectedCopiesENN S)
  measurable_truncProb : ∀ (S : AdaptiveBatchProtocol.BatchSupply d B) (E : Set Out),
    MeasurableSet E → ∀ (C : ℕ),
    @Measurable Ξ ℝ instMeasΞ inferInstance (fun ξ =>
      ((sched ξ).toAdaptive.pathMeasure S
        {ω | ((sched ξ).toAdaptive).stoppingTime ω < ⊤ ∧
             ((sched ξ).toAdaptive).totalCopies ω ≤ (C : ENNReal) ∧
             ((sched ξ).toAdaptive).stoppedOut ω ∈ E}).toReal)

namespace MixNonadaptiveSchedule

variable {d Out : Type} [Fintype d] [DecidableEq d] [MeasurableSpace Out] {B : ℕ}

attribute [instance] MixNonadaptiveSchedule.instMeasΞ MixNonadaptiveSchedule.instProbSeed

/-- Almost-sure termination of the mixture (`ν`-a.e. seed terminates a.s.). -/
def terminatesAS (M : MixNonadaptiveSchedule d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) : Prop :=
  ∀ᵐ ξ ∂M.seedMeasure, (M.sched ξ).toAdaptive.terminatesAS S

/-- Mixture decision-event probability `∫ ξ, Pr_{sched ξ, S}[out ∈ E] ∂ν`. -/
def eventProb (M : MixNonadaptiveSchedule d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) (E : Set Out) : ℝ :=
  ∫ ξ, (M.sched ξ).toAdaptive.eventProb S E ∂M.seedMeasure

/-- Mixture expected copy count `∫⁻ ξ, E_{sched ξ, S}[copies] ∂ν`. -/
def expectedCopiesENN (M : MixNonadaptiveSchedule d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) : ENNReal :=
  ∫⁻ ξ, (M.sched ξ).toAdaptive.expectedCopiesENN S ∂M.seedMeasure

def expectedCopiesSupply (M : MixNonadaptiveSchedule d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) : ℝ :=
  (M.expectedCopiesENN S).toReal

def expectedCopies (M : MixNonadaptiveSchedule d Out B) (ρ : MState d) : ℝ :=
  M.expectedCopiesSupply (AdaptiveBatchProtocol.iidSupply ρ)

def hasFiniteCopies (M : MixNonadaptiveSchedule d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) : Prop :=
  M.expectedCopiesENN S ≠ ⊤

end MixNonadaptiveSchedule

end MeasurableProtocolSec

/-! ## Section 3: Master Measurable-to-Finite Transfer Theorems & 3-Run Amplification -/

section FiniteTransferSec

variable {d Out : Type} [Fintype d] [DecidableEq d] [MeasurableSpace Out] {B : ℕ}

namespace MeasurableAdaptiveProtocol

/-- One-step backward unfolding of `Kernel.partialTraj` from `t` to `T` (`t < T`). -/
lemma lintegral_partialTraj_step (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B)
    {t T : ℕ} (htT : t < T) (h : Hist P.Ω t)
    {g : Hist P.Ω T → ENNReal} (hg : Measurable g) :
    ∫⁻ y, g y ∂(Kernel.partialTraj (P.stepKernel S) t T h) =
      ∫⁻ ω, (∫⁻ y, g y ∂(Kernel.partialTraj (P.stepKernel S) (t + 1) T
        (extendHist t h ω))) ∂(P.stepKernel S t h) := by
  have hcomp := Kernel.partialTraj_comp_partialTraj (κ := P.stepKernel S)
    (a := t) (b := t + 1) (c := T) (Nat.le_succ t) htT
  rw [← hcomp, Kernel.lintegral_comp _ _ h hg]
  rw [Kernel.partialTraj_succ_self (κ := P.stepKernel S) t]
  have hmeas_inner : Measurable (fun h' : Hist P.Ω (t + 1) =>
      ∫⁻ y, g y ∂(Kernel.partialTraj (P.stepKernel S) (t + 1) T h')) :=
    hg.lintegral_kernel
  rw [Kernel.lintegral_map _ measurable_IicProdIoc h hmeas_inner]
  change ∫⁻ c, ((fun h' => ∫⁻ y, g y ∂(Kernel.partialTraj (P.stepKernel S) (t + 1) T h')) ∘
      IicProdIoc t (t + 1)) c ∂((Kernel.id ×ₖ
        (P.stepKernel S t).map (MeasurableEquiv.piSingleton (X := StepSpace P.Ω) t)) h) = _
  rw [Kernel.lintegral_prod Kernel.id
    ((P.stepKernel S t).map (MeasurableEquiv.piSingleton (X := StepSpace P.Ω) t)) h
    (hmeas_inner.comp measurable_IicProdIoc)]
  have hid : (Kernel.id : Kernel (Hist P.Ω t) (Hist P.Ω t)) h = Measure.dirac h := rfl
  have hmeas_b : Measurable (fun b : Hist P.Ω t =>
      ∫⁻ c : ((i : Finset.Ioc t (t + 1)) → StepSpace P.Ω i.1),
        ((fun h' => ∫⁻ y, g y ∂(Kernel.partialTraj (P.stepKernel S) (t + 1) T h')) ∘
          IicProdIoc t (t + 1)) (b, c)
        ∂(((P.stepKernel S t).map (MeasurableEquiv.piSingleton (X := StepSpace P.Ω) t)) h)) :=
    (hmeas_inner.comp measurable_IicProdIoc).lintegral_prod_right'
  rw [hid, lintegral_dirac' h hmeas_b]
  change ∫⁻ c : ((i : Finset.Ioc t (t + 1)) → StepSpace P.Ω i.1),
      (((fun h' => ∫⁻ y, g y ∂(Kernel.partialTraj (P.stepKernel S) (t + 1) T h')) ∘
        IicProdIoc t (t + 1)) ∘ Prod.mk h) c
      ∂(((P.stepKernel S t).map (MeasurableEquiv.piSingleton (X := StepSpace P.Ω) t)) h) = _
  rw [Kernel.lintegral_map _ (MeasurableEquiv.piSingleton (X := StepSpace P.Ω) t).measurable h
    ((hmeas_inner.comp measurable_IicProdIoc).comp measurable_prodMk_left)]
  rfl

/-- Exact remaining-horizon event probability (truncated with `defaultOut` when `rem = 0` and
    not yet halted), defined directly by backward recursion on `rem`. -/
def remEventProb (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) (E : Set Out) :
    (rem : ℕ) → (t : ℕ) → Hist P.Ω t → ENNReal
  | 0, t, h =>
      letI := Classical.decPred (· ∈ E)
      if P.shouldHalt t h then (if P.haltOut t h ∈ E then 1 else 0)
      else (if P.defaultOut ∈ E then 1 else 0)
  | rem + 1, t, h =>
      letI := Classical.decPred (· ∈ E)
      if P.shouldHalt t h then (if P.haltOut t h ∈ E then 1 else 0)
      else ∫⁻ ω, P.remEventProb S E rem (t + 1) (extendHist t h ω) ∂(P.stepKernel S t h)

/-- Exact remaining-horizon expected copies consumed in the next `rem` steps from `(t, h)`. -/
def remExpectedCopies (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) :
    (rem : ℕ) → (t : ℕ) → Hist P.Ω t → ENNReal
  | 0, _, _ => 0
  | rem + 1, t, h =>
      if P.shouldHalt t h then 0
      else (P.batchSize t h : ENNReal) +
        ∫⁻ ω, P.remExpectedCopies S rem (t + 1) (extendHist t h ω) ∂(P.stepKernel S t h)

lemma remEventProb_le_one (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) (E : Set Out) :
    ∀ (rem t : ℕ) (h : Hist P.Ω t), P.remEventProb S E rem t h ≤ 1
  | 0, t, h => by
      classical
      simp only [remEventProb]
      split_ifs <;> simp
  | rem + 1, t, h => by
      classical
      simp only [remEventProb]
      split_ifs
      · simp
      · simp
      · calc ∫⁻ ω, P.remEventProb S E rem (t + 1) (extendHist t h ω) ∂(P.stepKernel S t h)
            ≤ ∫⁻ _, (1 : ENNReal) ∂(P.stepKernel S t h) :=
              lintegral_mono fun ω => P.remEventProb_le_one S E rem (t + 1) (extendHist t h ω)
          _ = 1 := by simp [measure_univ]

lemma remExpectedCopies_le (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) :
    ∀ (rem t : ℕ) (h : Hist P.Ω t), P.remExpectedCopies S rem t h ≤ ((rem * B : ℕ) : ENNReal)
  | 0, _, _ => by simp [remExpectedCopies]
  | rem + 1, t, h => by
      simp only [remExpectedCopies]
      split_ifs
      · exact zero_le
      · have hB : (P.batchSize t h : ENNReal) ≤ (B : ENNReal) := Nat.cast_le.mpr (P.batchSize_le t h)
        have hih : ∫⁻ ω, P.remExpectedCopies S rem (t + 1) (extendHist t h ω) ∂(P.stepKernel S t h) ≤
            ((rem * B : ℕ) : ENNReal) := by
          calc ∫⁻ ω, P.remExpectedCopies S rem (t + 1) (extendHist t h ω) ∂(P.stepKernel S t h)
              ≤ ∫⁻ _, ((rem * B : ℕ) : ENNReal) ∂(P.stepKernel S t h) :=
                lintegral_mono fun ω => P.remExpectedCopies_le S rem (t + 1) (extendHist t h ω)
            _ = ((rem * B : ℕ) : ENNReal) := by simp [measure_univ]
        calc (P.batchSize t h : ENNReal) + _
            ≤ (B : ENNReal) + ((rem * B : ℕ) : ENNReal) := add_le_add hB hih
          _ = (((rem + 1) * B : ℕ) : ENNReal) := by
              rw [← Nat.cast_add]; congr 1; ring

lemma measurable_remEventProb (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) {E : Set Out} (hE : MeasurableSet E) :
    ∀ (rem t : ℕ), Measurable (P.remEventProb S E rem t)
  | 0, t => by
      classical
      have hcond : MeasurableSet {h : Hist P.Ω t | P.shouldHalt t h = true} :=
        (P.measurable_shouldHalt t) (MeasurableSet.singleton true)
      have h1 : Measurable (fun h : Hist P.Ω t => if P.haltOut t h ∈ E then (1 : ENNReal) else 0) :=
        Measurable.ite ((P.measurable_haltOut t) hE) measurable_const measurable_const
      exact Measurable.ite hcond h1 measurable_const
  | rem + 1, t => by
      classical
      have hcond : MeasurableSet {h : Hist P.Ω t | P.shouldHalt t h = true} :=
        (P.measurable_shouldHalt t) (MeasurableSet.singleton true)
      have h1 : Measurable (fun h : Hist P.Ω t => if P.haltOut t h ∈ E then (1 : ENNReal) else 0) :=
        Measurable.ite ((P.measurable_haltOut t) hE) measurable_const measurable_const
      have h2 : Measurable (fun h : Hist P.Ω t =>
          ∫⁻ ω, P.remEventProb S E rem (t + 1) (extendHist t h ω) ∂(P.stepKernel S t h)) :=
        Measurable.lintegral_kernel_prod_right
          (f := fun h ω => P.remEventProb S E rem (t + 1) (extendHist t h ω))
          ((P.measurable_remEventProb S hE rem (t + 1)).comp (measurable_extendHist t))
      exact Measurable.ite hcond h1 h2

lemma measurable_remExpectedCopies (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) :
    ∀ (rem t : ℕ), Measurable (P.remExpectedCopies S rem t)
  | 0, _ => measurable_const
  | rem + 1, t => by
      have hcond : MeasurableSet {h : Hist P.Ω t | P.shouldHalt t h = true} :=
        (P.measurable_shouldHalt t) (MeasurableSet.singleton true)
      have h2 : Measurable (fun h : Hist P.Ω t =>
          (P.batchSize t h : ENNReal) +
            ∫⁻ ω, P.remExpectedCopies S rem (t + 1) (extendHist t h ω) ∂(P.stepKernel S t h)) :=
        (measurable_from_top.comp (P.measurable_batchSize t)).add
          (Measurable.lintegral_kernel_prod_right
            (f := fun h ω => P.remExpectedCopies S rem (t + 1) (extendHist t h ω))
            ((P.measurable_remExpectedCopies S rem (t + 1)).comp (measurable_extendHist t)))
      exact Measurable.ite hcond measurable_const h2

/-- Finite-horizon indicator function on FIXED `Hist P.Ω T` matching `remEventProb` when `t + rem = T`. -/
def histEventInd (P : MeasurableAdaptiveProtocol d Out B) (E : Set Out) (T : ℕ) :
    (rem t : ℕ) → t + rem = T → Hist P.Ω T → ENNReal
  | 0, t, hEq, y =>
      letI := Classical.decPred (· ∈ E)
      let yt : Hist P.Ω t := restrictHist (by omega) y
      if P.shouldHalt t yt then (if P.haltOut t yt ∈ E then 1 else 0)
      else (if P.defaultOut ∈ E then 1 else 0)
  | rem + 1, t, hEq, y =>
      letI := Classical.decPred (· ∈ E)
      let yt : Hist P.Ω t := restrictHist (by omega) y
      if P.shouldHalt t yt then (if P.haltOut t yt ∈ E then 1 else 0)
      else P.histEventInd E T rem (t + 1) (by omega) y

lemma measurable_histEventInd (P : MeasurableAdaptiveProtocol d Out B) {E : Set Out}
    (hE : MeasurableSet E) (T : ℕ) :
    ∀ (rem t : ℕ) (hEq : t + rem = T), Measurable (P.histEventInd E T rem t hEq)
  | 0, t, hEq => by
      classical
      have hr : Measurable (restrictHist (Ω := P.Ω) (a := t) (b := T) (by omega)) :=
        measurable_restrictHist _
      have hcond : MeasurableSet {y : Hist P.Ω T | P.shouldHalt t (restrictHist (by omega) y) = true} :=
        ((P.measurable_shouldHalt t).comp hr) (MeasurableSet.singleton true)
      exact Measurable.ite hcond
        (Measurable.ite (((P.measurable_haltOut t).comp hr) hE) measurable_const measurable_const)
        measurable_const
  | rem + 1, t, hEq => by
      classical
      have hr : Measurable (restrictHist (Ω := P.Ω) (a := t) (b := T) (by omega)) :=
        measurable_restrictHist _
      have hcond : MeasurableSet {y : Hist P.Ω T | P.shouldHalt t (restrictHist (by omega) y) = true} :=
        ((P.measurable_shouldHalt t).comp hr) (MeasurableSet.singleton true)
      have h1 : Measurable (fun y : Hist P.Ω T =>
          if P.haltOut t (restrictHist (by omega) y) ∈ E then (1 : ENNReal) else 0) :=
        Measurable.ite (((P.measurable_haltOut t).comp hr) hE) measurable_const measurable_const
      exact Measurable.ite hcond h1 (P.measurable_histEventInd hE T rem (t + 1) (by omega))

/-- Finite-horizon copies function on FIXED `Hist P.Ω T` matching `remExpectedCopies` when `t + rem = T`. -/
def histCopies (P : MeasurableAdaptiveProtocol d Out B) (T : ℕ) :
    (rem t : ℕ) → t + rem = T → Hist P.Ω T → ENNReal
  | 0, _, _, _ => 0
  | rem + 1, t, hEq, y =>
      let yt : Hist P.Ω t := restrictHist (by omega) y
      if P.shouldHalt t yt then 0
      else (P.batchSize t yt : ENNReal) + P.histCopies T rem (t + 1) (by omega) y

lemma measurable_histCopies (P : MeasurableAdaptiveProtocol d Out B) (T : ℕ) :
    ∀ (rem t : ℕ) (hEq : t + rem = T), Measurable (P.histCopies T rem t hEq)
  | 0, _, _ => measurable_const
  | rem + 1, t, hEq => by
      have hr : Measurable (restrictHist (Ω := P.Ω) (a := t) (b := T) (by omega)) :=
        measurable_restrictHist _
      have hcond : MeasurableSet {y : Hist P.Ω T | P.shouldHalt t (restrictHist (by omega) y) = true} :=
        ((P.measurable_shouldHalt t).comp hr) (MeasurableSet.singleton true)
      have h2 : Measurable (fun y : Hist P.Ω T =>
          (P.batchSize t (restrictHist (by omega) y) : ENNReal) +
            P.histCopies T rem (t + 1) (by omega) y) :=
        (measurable_from_top.comp ((P.measurable_batchSize t).comp hr)).add
          (P.measurable_histCopies T rem (t + 1) (by omega))
      exact Measurable.ite hcond measurable_const h2

/-- Partial trajectory `partialTraj κ a b h` is concentrated on histories extending `h`. -/
lemma partialTraj_ae_restrict {X : ℕ → Type} [∀ n, MeasurableSpace (X n)]
    (κ : (n : ℕ) → Kernel ((i : Finset.Iic n) → X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)]
    {a b : ℕ} (hab : a ≤ b) (h : (i : Finset.Iic a) → X i)
    {g₁ g₂ : ((i : Finset.Iic b) → X i) → ENNReal}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (heq : ∀ y : (i : Finset.Iic b) → X i,
      (fun i : Finset.Iic a => y ⟨i.1, Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp i.2) hab)⟩) = h →
      g₁ y = g₂ y) :
    ∫⁻ y, g₁ y ∂(Kernel.partialTraj κ a b h) = ∫⁻ y, g₂ y ∂(Kernel.partialTraj κ a b h) := by
  have hmap := Kernel.traj_map_frestrictLe (κ := κ) a b
  have hrew : ∀ (g : ((i : Finset.Iic b) → X i) → ENNReal), Measurable g →
      ∫⁻ y, g y ∂(Kernel.partialTraj κ a b h) =
        ∫⁻ ω, g (Preorder.frestrictLe b (Function.updateFinset ω (Finset.Iic a) h)) ∂(Kernel.traj κ a h) := by
    intro g hg
    rw [← hmap, Kernel.lintegral_map _ (Preorder.measurable_frestrictLe b) h hg]
    exact Kernel.lintegral_traj h (hg.comp (Preorder.measurable_frestrictLe b))
  rw [hrew g₁ hg₁, hrew g₂ hg₂]
  refine lintegral_congr fun ω => heq _ ?_
  funext ⟨i, hi⟩
  simp [Preorder.frestrictLe, Function.updateFinset, hi]

lemma remEventProb_eq_lintegral_partialTraj (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) {E : Set Out} (hE : MeasurableSet E) (T : ℕ) :
    ∀ (rem t : ℕ) (hEq : t + rem = T) (h : Hist P.Ω t),
      P.remEventProb S E rem t h =
        ∫⁻ y, P.histEventInd E T rem t hEq y ∂(Kernel.partialTraj (P.stepKernel S) t T h)
  | 0, t, hEq, h => by
      classical
      have htT : t = T := by omega
      subst htT
      simp only [remEventProb, Kernel.partialTraj_self]
      have hid : (Kernel.id : Kernel (Hist P.Ω t) (Hist P.Ω t)) h = Measure.dirac h := rfl
      rw [hid, lintegral_dirac' h (P.measurable_histEventInd hE t 0 t hEq)]
      rfl
  | rem + 1, t, hEq, h => by
      classical
      have htT : t < T := by omega
      rw [P.lintegral_partialTraj_step S htT h (P.measurable_histEventInd hE T (rem + 1) t hEq)]
      simp only [remEventProb]
      by_cases hhalt : P.shouldHalt t h = true
      · simp only [hhalt, ↓reduceIte]
        have hconst : ∀ ω : P.Ω t,
            ∫⁻ y, P.histEventInd E T (rem + 1) t hEq y
              ∂(Kernel.partialTraj (P.stepKernel S) (t + 1) T (extendHist t h ω)) =
            (if P.haltOut t h ∈ E then (1 : ENNReal) else 0) := by
          intro ω
          rw [partialTraj_ae_restrict (P.stepKernel S) (by omega : t + 1 ≤ T)
              (extendHist t h ω) (P.measurable_histEventInd hE T (rem + 1) t hEq)
              (g₂ := fun _ => if P.haltOut t h ∈ E then (1 : ENNReal) else 0) measurable_const]
          · simp [measure_univ]
          · intro y hy
            have hy_t : restrictHist (by omega : t ≤ T) y = h := by
              have h1 : restrictHist (Nat.le_succ t) (restrictHist (by omega : t + 1 ≤ T) y) =
                  restrictHist (Nat.le_succ t) (extendHist t h ω) := congrArg (restrictHist (Nat.le_succ t)) hy
              rw [restrictHist_extendHist (le_refl t) h ω, restrictHist_self] at h1
              exact h1
            simp only [histEventInd, hy_t, hhalt, ↓reduceIte]
        simp_rw [hconst]
        simp [measure_univ]
      · simp only [hhalt, Bool.false_eq_true, ↓reduceIte]
        refine lintegral_congr fun ω => ?_
        rw [P.remEventProb_eq_lintegral_partialTraj S hE T rem (t + 1) (by omega) (extendHist t h ω)]
        symm
        refine partialTraj_ae_restrict (P.stepKernel S) (by omega : t + 1 ≤ T)
          (extendHist t h ω) (P.measurable_histEventInd hE T (rem + 1) t hEq)
          (P.measurable_histEventInd hE T rem (t + 1) (by omega)) ?_
        intro y hy
        have hy_t : restrictHist (by omega : t ≤ T) y = h := by
          have h1 : restrictHist (Nat.le_succ t) (restrictHist (by omega : t + 1 ≤ T) y) =
              restrictHist (Nat.le_succ t) (extendHist t h ω) := congrArg (restrictHist (Nat.le_succ t)) hy
          rw [restrictHist_extendHist (le_refl t) h ω, restrictHist_self] at h1
          exact h1
        simp only [histEventInd, hy_t, hhalt, Bool.false_eq_true, ↓reduceIte]

lemma remExpectedCopies_eq_lintegral_partialTraj (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) (T : ℕ) :
    ∀ (rem t : ℕ) (hEq : t + rem = T) (h : Hist P.Ω t),
      P.remExpectedCopies S rem t h =
        ∫⁻ y, P.histCopies T rem t hEq y ∂(Kernel.partialTraj (P.stepKernel S) t T h)
  | 0, _, _, _ => by simp [remExpectedCopies, histCopies]
  | rem + 1, t, hEq, h => by
      have htT : t < T := by omega
      rw [P.lintegral_partialTraj_step S htT h (P.measurable_histCopies T (rem + 1) t hEq)]
      simp only [remExpectedCopies]
      by_cases hhalt : P.shouldHalt t h = true
      · simp only [hhalt, ↓reduceIte]
        have hzero : ∀ ω : P.Ω t,
            ∫⁻ y, P.histCopies T (rem + 1) t hEq y
              ∂(Kernel.partialTraj (P.stepKernel S) (t + 1) T (extendHist t h ω)) = 0 := by
          intro ω
          rw [partialTraj_ae_restrict (P.stepKernel S) (by omega : t + 1 ≤ T)
              (extendHist t h ω) (P.measurable_histCopies T (rem + 1) t hEq)
              (g₂ := fun _ => (0 : ENNReal)) measurable_const]
          · simp
          · intro y hy
            have hy_t : restrictHist (by omega : t ≤ T) y = h := by
              have h1 : restrictHist (Nat.le_succ t) (restrictHist (by omega : t + 1 ≤ T) y) =
                  restrictHist (Nat.le_succ t) (extendHist t h ω) := congrArg (restrictHist (Nat.le_succ t)) hy
              rw [restrictHist_extendHist (le_refl t) h ω, restrictHist_self] at h1
              exact h1
            simp only [histCopies, hy_t, hhalt, ↓reduceIte]
        simp_rw [hzero]; simp
      · simp only [hhalt, Bool.false_eq_true, ↓reduceIte]
        have hstep_eq : ∀ ω : P.Ω t,
            ∫⁻ y, P.histCopies T (rem + 1) t hEq y
              ∂(Kernel.partialTraj (P.stepKernel S) (t + 1) T (extendHist t h ω)) =
            (P.batchSize t h : ENNReal) + P.remExpectedCopies S rem (t + 1) (extendHist t h ω) := by
          intro ω
          rw [partialTraj_ae_restrict (P.stepKernel S) (by omega : t + 1 ≤ T)
            (extendHist t h ω) (P.measurable_histCopies T (rem + 1) t hEq)
            (g₂ := fun y => (P.batchSize t h : ENNReal) + P.histCopies T rem (t + 1) (by omega) y)
            (measurable_const.add (P.measurable_histCopies T rem (t + 1) (by omega))) ?_]
          · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              P.remExpectedCopies_eq_lintegral_partialTraj S T rem (t + 1) (by omega) (extendHist t h ω)]
          · intro y hy
            have hy_t : restrictHist (by omega : t ≤ T) y = h := by
              have h1 : restrictHist (Nat.le_succ t) (restrictHist (by omega : t + 1 ≤ T) y) =
                  restrictHist (Nat.le_succ t) (extendHist t h ω) := congrArg (restrictHist (Nat.le_succ t)) hy
              rw [restrictHist_extendHist (le_refl t) h ω, restrictHist_self] at h1
              exact h1
            simp only [histCopies, hy_t, hhalt, Bool.false_eq_true, ↓reduceIte]
        simp_rw [hstep_eq]
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

/-- Connect `pathMeasure` integral of a finite-horizon function to `partialTraj 0 T (rootHist)`. -/
lemma lintegral_pathMeasure_frestrictLe (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) (T : ℕ)
    {g : Hist P.Ω T → ENNReal} (hg : Measurable g) :
    ∫⁻ ω, g (Preorder.frestrictLe T ω) ∂(P.pathMeasure S) =
      ∫⁻ y, g y ∂(Kernel.partialTraj (P.stepKernel S) 0 T (rootHist P.Ω)) := by
  unfold pathMeasure Kernel.trajMeasure
  let f : Path P.Ω → ENNReal := fun ω => g (Preorder.frestrictLe T ω)
  have hf : Measurable f := hg.comp (Preorder.measurable_frestrictLe T)
  change ∫⁻ ω, f ω ∂(⇑(Kernel.traj (P.stepKernel S) 0) ∘ₘ
    Measure.map (⇑(MeasurableEquiv.piUnique fun i : Finset.Iic 0 => StepSpace P.Ω i.1).symm)
      (Measure.dirac PUnit.unit)) = _
  rw [Measure.lintegral_bind (Kernel.measurable _).aemeasurable hf.aemeasurable]
  rw [lintegral_map hf.lintegral_kernel (MeasurableEquiv.piUnique _).symm.measurable]
  change ∫⁻ a : PUnit,
      ((fun h => ∫⁻ b, f b ∂(Kernel.traj (P.stepKernel S) 0 h)) ∘
        (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 => StepSpace P.Ω i.1)).symm) a
      ∂(Measure.dirac PUnit.unit) = _
  rw [lintegral_dirac' PUnit.unit
      (hf.lintegral_kernel.comp (MeasurableEquiv.piUnique _).symm.measurable)]
  dsimp only [Function.comp_apply]
  have hroot : (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 => StepSpace P.Ω i.1)).symm PUnit.unit =
      rootHist P.Ω := hist0_eq_root _
  rw [hroot, ← Kernel.lintegral_map _ (Preorder.measurable_frestrictLe T) (rootHist P.Ω) hg,
      Kernel.traj_map_frestrictLe 0 T]

lemma histEventInd_of_unhalted (P : MeasurableAdaptiveProtocol d Out B) (E : Set Out) (T : ℕ) :
    ∀ (rem t : ℕ) (hEq : t + rem = T) (ω : Path P.Ω),
      (∀ s < t, P.shouldHalt s (Preorder.frestrictLe s ω) = false) →
      P.histEventInd E T rem t hEq (Preorder.frestrictLe T ω) =
        letI := Classical.decPred (· ∈ E)
        if P.stoppingTime ω ≤ (T : ℕ∞) then
          (if P.stoppedOut ω ∈ E then 1 else 0)
        else (if P.defaultOut ∈ E then 1 else 0)
  | 0, t, hEq, ω, hprev => by
      classical
      have htT : t = T := by omega
      subst htT
      change (if P.shouldHalt t (Preorder.frestrictLe t ω) = true then
          if P.haltOut t (Preorder.frestrictLe t ω) ∈ E then (1 : ENNReal) else 0
        else if P.defaultOut ∈ E then 1 else 0) = _
      by_cases ht : P.shouldHalt t (Preorder.frestrictLe t ω) = true
      · have hhalt : P.haltsAt t ω = true := by
          unfold haltsAt
          simp only [ht, Bool.true_and, decide_eq_true_eq, Finset.mem_range]
          exact hprev
        have hle : P.stoppingTime ω ≤ (t : ℕ∞) := by
          rw [(P.stoppingTime_eq_coe_iff t ω).mpr hhalt]
        simp only [ht, hle, ↓reduceIte, P.stoppedOut_of_haltsAt hhalt]
      · have hnot : ¬ (P.stoppingTime ω ≤ (t : ℕ∞)) := by
          intro hle
          rcases (P.stoppingTime_le_iff t ω).mp hle with ⟨s, hst, hs⟩
          unfold haltsAt at hs
          simp only [Bool.and_eq_true] at hs
          by_cases hseq : s = t
          · subst hseq; exact ht hs.1
          · have := hprev s (by omega)
            rw [this] at hs; exact Bool.false_ne_true hs.1
        simp only [ht, hnot, Bool.false_eq_true, ↓reduceIte]
  | rem + 1, t, hEq, ω, hprev => by
      classical
      change (if P.shouldHalt t (Preorder.frestrictLe t ω) = true then
          if P.haltOut t (Preorder.frestrictLe t ω) ∈ E then (1 : ENNReal) else 0
        else P.histEventInd E T rem (t + 1) (by omega) (Preorder.frestrictLe T ω)) = _
      by_cases ht : P.shouldHalt t (Preorder.frestrictLe t ω) = true
      · have hhalt : P.haltsAt t ω = true := by
          unfold haltsAt
          simp only [ht, Bool.true_and, decide_eq_true_eq, Finset.mem_range]
          exact hprev
        have hle : P.stoppingTime ω ≤ (T : ℕ∞) := by
          rw [(P.stoppingTime_eq_coe_iff t ω).mpr hhalt]
          exact Nat.cast_le.mpr (by omega)
        simp only [ht, hle, ↓reduceIte, P.stoppedOut_of_haltsAt hhalt]
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
        have hprev' : ∀ s < t + 1, P.shouldHalt s (Preorder.frestrictLe s ω) = false := by
          intro s hs
          by_cases hseq : s = t
          · subst hseq; cases hval : P.shouldHalt s (Preorder.frestrictLe s ω) <;> simp_all
          · exact hprev s (by omega)
        exact P.histEventInd_of_unhalted E T rem (t + 1) (by omega) ω hprev'

lemma histCopies_of_unhalted (P : MeasurableAdaptiveProtocol d Out B) (T : ℕ) :
    ∀ (rem t : ℕ) (hEq : t + rem = T) (ω : Path P.Ω),
      (∀ s < t, P.shouldHalt s (Preorder.frestrictLe s ω) = false) →
      P.histCopies T rem t hEq (Preorder.frestrictLe T ω) =
        ((∑ s ∈ Finset.Ico t T, P.stepCopies s ω : ℕ) : ENNReal)
  | 0, t, hEq, ω, _ => by
      have htT : t = T := by omega
      subst htT; simp [histCopies]
  | rem + 1, t, hEq, ω, hprev => by
      change (if P.shouldHalt t (Preorder.frestrictLe t ω) = true then (0 : ENNReal)
        else (P.batchSize t (Preorder.frestrictLe t ω) : ENNReal) +
          P.histCopies T rem (t + 1) (by omega) (Preorder.frestrictLe T ω)) = _
      by_cases ht : P.shouldHalt t (Preorder.frestrictLe t ω) = true
      · simp only [ht, ↓reduceIte]
        symm
        have h0 : ∑ s ∈ Finset.Ico t T, P.stepCopies s ω = 0 := by
          refine Finset.sum_eq_zero fun s hs => ?_
          have hts : t ≤ s := (Finset.mem_Ico.mp hs).1
          unfold stepCopies
          have hfalse : ¬ (∀ u ∈ Finset.range (s + 1), P.shouldHalt u (Preorder.frestrictLe u ω) = false) := by
            intro hall
            have := hall t (Finset.mem_range.mpr (by omega))
            rw [ht] at this; exact Bool.false_ne_true this.symm
          simp only [hfalse, ↓reduceIte]
        simp [h0]
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
        have htf : P.shouldHalt t (Preorder.frestrictLe t ω) = false := by
          cases hval : P.shouldHalt t (Preorder.frestrictLe t ω) <;> simp_all
        have hprev' : ∀ s < t + 1, P.shouldHalt s (Preorder.frestrictLe s ω) = false := by
          intro s hs
          by_cases hseq : s = t
          · subst hseq; exact htf
          · exact hprev s (by omega)
        have hstep_t : P.stepCopies t ω = P.batchSize t (Preorder.frestrictLe t ω) := by
          unfold stepCopies
          have hall : ∀ u ∈ Finset.range (t + 1), P.shouldHalt u (Preorder.frestrictLe u ω) = false := by
            intro u hu; exact hprev' u (Finset.mem_range.mp hu)
          simp only [eq_true hall, ↓reduceIte]
        have ih := P.histCopies_of_unhalted T rem (t + 1) (by omega) ω hprev'
        rw [ih, ← Nat.cast_add, ← hstep_t]
        congr 1
        have hsplit : Finset.Ico t T = insert t (Finset.Ico (t + 1) T) := by
          ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]

/-- At `t = 0, rem = T`, `remEventProb` differs from `P.eventProb S E` by at most `Pr[τ > T]`. -/
lemma remEventProb_zero_sub_le (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) {E : Set Out} (hE : MeasurableSet E)
    (hterm : P.terminatesAS S) (T : ℕ) :
    |(P.remEventProb S E T 0 (rootHist P.Ω)).toReal - P.eventProb S E| ≤
      (P.pathMeasure S {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))}).toReal := by
  classical
  have h0 : P.remEventProb S E T 0 (rootHist P.Ω) =
      ∫⁻ ω, P.histEventInd E T T 0 (Nat.zero_add T) (Preorder.frestrictLe T ω) ∂(P.pathMeasure S) := by
    rw [P.remEventProb_eq_lintegral_partialTraj S hE T T 0 (Nat.zero_add T) (rootHist P.Ω),
        ← P.lintegral_pathMeasure_frestrictLe S T (P.measurable_histEventInd hE T T 0 (Nat.zero_add T))]
  have hpt : ∀ ω : Path P.Ω,
      P.histEventInd E T T 0 (Nat.zero_add T) (Preorder.frestrictLe T ω) =
        ({ω | P.stoppingTime ω ≤ (T : ℕ∞) ∧ P.stoppedOut ω ∈ E}).indicator (1 : Path P.Ω → ENNReal) ω +
        ({ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞)) ∧ P.defaultOut ∈ E}).indicator (1 : Path P.Ω → ENNReal) ω := by
    intro ω
    rw [P.histEventInd_of_unhalted E T T 0 (Nat.zero_add T) ω (fun _ hs => absurd hs (Nat.not_lt_zero _))]
    by_cases hle : P.stoppingTime ω ≤ (T : ℕ∞)
    · have hnotlt : ¬ ((T : ℕ∞) < P.stoppingTime ω) := not_lt.mpr hle
      by_cases hout : P.stoppedOut ω ∈ E <;> simp [Set.indicator, hle, hout, hnotlt]
    · have hlt : (T : ℕ∞) < P.stoppingTime ω := not_le.mp hle
      by_cases hdef : P.defaultOut ∈ E <;> simp [Set.indicator, hle, hdef, hlt]
  have hA_meas : MeasurableSet {ω : Path P.Ω | P.stoppingTime ω ≤ (T : ℕ∞) ∧ P.stoppedOut ω ∈ E} :=
    P.measurableSet_event_le T hE
  have hB_meas : MeasurableSet {ω : Path P.Ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞)) ∧ P.defaultOut ∈ E} :=
    (P.measurableSet_halt_le T).compl.inter (MeasurableSet.const (P.defaultOut ∈ E))
  have hrem_eq : P.remEventProb S E T 0 (rootHist P.Ω) =
      P.pathMeasure S {ω | P.stoppingTime ω ≤ (T : ℕ∞) ∧ P.stoppedOut ω ∈ E} +
      P.pathMeasure S {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞)) ∧ P.defaultOut ∈ E} := by
    rw [h0]
    simp_rw [hpt]
    rw [lintegral_add_left (measurable_one.indicator hA_meas),
        lintegral_indicator_one hA_meas, lintegral_indicator_one hB_meas]
  have htail_eq :
      P.pathMeasure S {ω | P.stoppingTime ω < ⊤ ∧ P.stoppedOut ω ∈ E} =
        P.pathMeasure S {ω | P.stoppingTime ω ≤ (T : ℕ∞) ∧ P.stoppedOut ω ∈ E} +
        P.pathMeasure S {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞)) ∧ P.stoppingTime ω < ⊤ ∧ P.stoppedOut ω ∈ E} := by
    have hunion : {ω : Path P.Ω | P.stoppingTime ω < ⊤ ∧ P.stoppedOut ω ∈ E} =
        {ω | P.stoppingTime ω ≤ (T : ℕ∞) ∧ P.stoppedOut ω ∈ E} ∪
        {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞)) ∧ P.stoppingTime ω < ⊤ ∧ P.stoppedOut ω ∈ E} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      by_cases hle : P.stoppingTime ω ≤ (T : ℕ∞)
      · have hlt : P.stoppingTime ω < ⊤ := lt_of_le_of_lt hle (ENat.natCast_lt_top T)
        simp [hle, hlt]
      · simp [hle]
    have hdisj : Disjoint {ω : Path P.Ω | P.stoppingTime ω ≤ (T : ℕ∞) ∧ P.stoppedOut ω ∈ E}
        {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞)) ∧ P.stoppingTime ω < ⊤ ∧ P.stoppedOut ω ∈ E} := by
      rw [Set.disjoint_left]; intro ω h1 h2; exact h2.1 h1.1
    have hC_meas : MeasurableSet
        {ω : Path P.Ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞)) ∧ P.stoppingTime ω < ⊤ ∧ P.stoppedOut ω ∈ E} :=
      (P.measurableSet_halt_le T).compl.inter (P.measurableSet_event hE)
    rw [hunion, measure_union hdisj hC_meas]
  have hB_le : (P.pathMeasure S {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞)) ∧ P.defaultOut ∈ E}).toReal ≤
      (P.pathMeasure S {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ h => h.1)
  have hC_le : (P.pathMeasure S {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞)) ∧ P.stoppingTime ω < ⊤ ∧ P.stoppedOut ω ∈ E}).toReal ≤
      (P.pathMeasure S {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ h => h.1)
  have h1 : (P.remEventProb S E T 0 (rootHist P.Ω)).toReal =
      (P.pathMeasure S {ω | P.stoppingTime ω ≤ (T : ℕ∞) ∧ P.stoppedOut ω ∈ E}).toReal +
      (P.pathMeasure S {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞)) ∧ P.defaultOut ∈ E}).toReal := by
    rw [hrem_eq, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have h2 : P.eventProb S E =
      (P.pathMeasure S {ω | P.stoppingTime ω ≤ (T : ℕ∞) ∧ P.stoppedOut ω ∈ E}).toReal +
      (P.pathMeasure S {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞)) ∧ P.stoppingTime ω < ⊤ ∧ P.stoppedOut ω ∈ E}).toReal := by
    unfold eventProb
    rw [htail_eq, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have _ := hterm
  rw [h1, h2]
  rw [abs_le]
  constructor <;> linarith [ENNReal.toReal_nonneg (a := P.pathMeasure S {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞)) ∧ P.defaultOut ∈ E}),
    ENNReal.toReal_nonneg (a := P.pathMeasure S {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞)) ∧ P.stoppingTime ω < ⊤ ∧ P.stoppedOut ω ∈ E})]

/-- At `t = 0, rem = T`, `remExpectedCopies` is at most `P.expectedCopiesSupply S`. -/
lemma remExpectedCopies_zero_le (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) (hfin : P.hasFiniteCopies S) (T : ℕ) :
    (P.remExpectedCopies S T 0 (rootHist P.Ω)).toReal ≤ P.expectedCopiesSupply S := by
  have h0 : P.remExpectedCopies S T 0 (rootHist P.Ω) =
      ∫⁻ ω, (P.copiesBefore T ω : ENNReal) ∂(P.pathMeasure S) := by
    rw [P.remExpectedCopies_eq_lintegral_partialTraj S T T 0 (Nat.zero_add T) (rootHist P.Ω),
        ← P.lintegral_pathMeasure_frestrictLe S T (P.measurable_histCopies T T 0 (Nat.zero_add T))]
    refine lintegral_congr fun ω => ?_
    have hc := P.histCopies_of_unhalted T T 0 (Nat.zero_add T) ω (fun _ hs => absurd hs (Nat.not_lt_zero _))
    unfold copiesBefore
    rw [← Nat.Ico_zero_eq_range]
    exact hc
  unfold expectedCopiesSupply
  refine ENNReal.toReal_mono hfin ?_
  rw [h0, P.expectedCopiesENN_eq_iSup S]
  exact le_iSup (fun T' : ℕ => ∫⁻ ω, (P.copiesBefore T' ω : ENNReal) ∂(P.pathMeasure S)) T

/-- Helper: floor-quantized cell equality implies coordinatewise difference `≤ δ`. -/
private lemma abs_sub_le_of_quant_eq {x y δ : ℝ} {K : ℕ}
    (hδ : 0 < δ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hxK : x ≤ (K : ℝ) * δ) (hyK : y ≤ (K : ℝ) * δ)
    (hq : min K (Nat.floor (x / δ)) = min K (Nat.floor (y / δ))) :
    |x - y| ≤ δ := by
  by_cases hkx : Nat.floor (x / δ) < K
  · have hky : Nat.floor (y / δ) < K := by
      by_contra hge; push Not at hge
      rw [min_eq_right hkx.le, min_eq_left hge] at hq
      omega
    rw [min_eq_right hkx.le, min_eq_right hky.le] at hq
    have hx1 : (Nat.floor (x / δ) : ℝ) ≤ x / δ := Nat.floor_le (div_nonneg hx0 hδ.le)
    have hx2 : x / δ < (Nat.floor (x / δ) : ℝ) + 1 := Nat.lt_floor_add_one (x / δ)
    have hy1 : (Nat.floor (y / δ) : ℝ) ≤ y / δ := Nat.floor_le (div_nonneg hy0 hδ.le)
    have hy2 : y / δ < (Nat.floor (y / δ) : ℝ) + 1 := Nat.lt_floor_add_one (y / δ)
    rw [hq] at hx1 hx2
    have hdiff : |x / δ - y / δ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hmul : |(x / δ - y / δ) * δ| ≤ 1 * δ := by
      rw [abs_mul, abs_of_pos hδ]
      exact mul_le_mul_of_nonneg_right hdiff hδ.le
    rw [sub_mul, div_mul_cancel₀ _ hδ.ne', div_mul_cancel₀ _ hδ.ne', one_mul] at hmul
    exact hmul
  · push Not at hkx
    have hky : K ≤ Nat.floor (y / δ) := by
      by_contra hlt; push Not at hlt
      rw [min_eq_left hkx, min_eq_right hlt.le] at hq
      omega
    have hx1 : (K : ℝ) ≤ x / δ := le_trans (by exact_mod_cast hkx) (Nat.floor_le (div_nonneg hx0 hδ.le))
    have hy1 : (K : ℝ) ≤ y / δ := le_trans (by exact_mod_cast hky) (Nat.floor_le (div_nonneg hy0 hδ.le))
    have hx_eq : x = (K : ℝ) * δ := le_antisymm hxK ((le_div_iff₀ hδ).mp hx1)
    have hy_eq : y = (K : ℝ) * δ := le_antisymm hyK ((le_div_iff₀ hδ).mp hy1)
    rw [hx_eq, hy_eq, sub_self, abs_zero]
    exact hδ.le

/-- Helper: `Nat.floor : ℝ → ℕ` is measurable (discrete target `ℕ`). -/
private lemma measurable_natFloor : Measurable (Nat.floor : ℝ → ℕ) := by
  refine measurable_to_countable' fun n => ?_
  cases n with
  | zero =>
      have hset : (Nat.floor : ℝ → ℕ) ⁻¹' {0} = Set.Iio (1 : ℝ) := by
        ext x; simp
      rw [hset]; exact measurableSet_Iio
  | succ m =>
      have hset : (Nat.floor : ℝ → ℕ) ⁻¹' {m + 1} = Set.Ico ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
        constructor
        · intro h
          have hpos : 0 ≤ x := by
            by_contra hlt; push Not at hlt
            rw [Nat.floor_of_nonpos hlt.le] at h; omega
          have h1 : ((m + 1 : ℕ) : ℝ) ≤ x := h ▸ Nat.floor_le hpos
          have h2 : x < ((m + 1 : ℕ) : ℝ) + 1 := h ▸ Nat.lt_floor_add_one x
          exact ⟨h1, by push_cast at h2 ⊢; linarith⟩
        · rintro ⟨h1, h2⟩
          have h2' : x < ((m + 1 : ℕ) : ℝ) + 1 := by push_cast at h2 ⊢; linarith
          exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) h1)).mpr ⟨h1, h2'⟩
      rw [hset]; exact measurableSet_Ico

omit [MeasurableSpace Out] in
private lemma probEvent_eq_of_eq {P₁ P₂ : AdaptiveBatchProtocol d Out B} (heq : P₁ = P₂)
    (S : AdaptiveBatchProtocol.BatchSupply d B) (E : Set Out) :
    @probEvent _ _ (P₁.transcriptLaw S)
      (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E) (Classical.decPred _) =
    @probEvent _ _ (P₂.transcriptLaw S)
      (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E) (Classical.decPred _) := by
  subst heq; rfl

omit [MeasurableSpace Out] in
private lemma transcriptCopies_le_of_eq {P₁ P₂ : AdaptiveBatchProtocol d Out B} (heq : P₁ = P₂)
    {M : ℕ} (h : ∀ τ : AdaptiveBatchProtocol.Transcript P₂, AdaptiveBatchProtocol.transcriptCopies τ ≤ M) :
    ∀ τ : AdaptiveBatchProtocol.Transcript P₁, AdaptiveBatchProtocol.transcriptCopies τ ≤ M := by
  subst heq; exact h

omit [MeasurableSpace Out] in
private lemma transcriptLaw_halt_eq_one (y : Out) (S : AdaptiveBatchProtocol.BatchSupply d B)
    (u : AdaptiveBatchProtocol.Transcript (AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B)) :
    ((AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).transcriptLaw S u : ℝ) = 1 := by
  have hnorm := ((AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).transcriptLaw S).normalized
  have hsum : ∑ v : PUnit,
      ((AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).transcriptLaw S v : ℝ) = 1 := hnorm
  rw [Fintype.sum_unique] at hsum
  cases u; exact hsum

omit [MeasurableSpace Out] in
private lemma probEvent_halt (y : Out) (S : AdaptiveBatchProtocol.BatchSupply d B) (E : Set Out)
    [Decidable (y ∈ E)] :
    @probEvent _ _ ((AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).transcriptLaw S)
      (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E) (Classical.decPred _) =
    if y ∈ E then (1 : ℝ) else 0 := by
  rw [probEvent_eq_expect, probExpect]
  change ∑ u : PUnit,
    (((AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).transcriptLaw S) u : ℝ) *
      (@ite ℝ (y ∈ E) (Classical.decPred (· ∈ E) y) 1 0) = _
  rw [Fintype.sum_unique]
  have h1 : (((AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).transcriptLaw S)
      (PUnit.unit : AdaptiveBatchProtocol.Transcript (AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B)) : ℝ) = 1 :=
    transcriptLaw_halt_eq_one y S PUnit.unit
  change (((AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).transcriptLaw S)
      (PUnit.unit : AdaptiveBatchProtocol.Transcript (AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B)) : ℝ) * _ = _
  rw [h1, one_mul]
  by_cases hy : y ∈ E <;> simp [hy]

omit [MeasurableSpace Out] in
private lemma expectedCopies_halt (y : Out) (S : AdaptiveBatchProtocol.BatchSupply d B) :
    (AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).expectedCopiesSupply S = 0 := by
  unfold AdaptiveBatchProtocol.expectedCopiesSupply probExpect
  refine Finset.sum_eq_zero fun τ _ => ?_
  simp [AdaptiveBatchProtocol.transcriptCopies]

/-- **Backward-Induction Finite-Catalog Approximation (unbounded-copies version):**
    For any `rem, t : ℕ`, finite supply/event family `(S, E)` on `ι`, and step mesh `δ_step > 0`,
    there is a FINITE catalog `Q : Fin N → AdaptiveBatchProtocol d Out B` and a measurable selector
    `idx : Hist P.Ω t → Fin N` approximating `remEventProb` and `remExpectedCopies` uniformly over
    every history `h` within `rem * δ_step`, with every transcript using `≤ rem * B` copies! -/
lemma finite_catalog_approx (P : MeasurableAdaptiveProtocol d Out B)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : ι → AdaptiveBatchProtocol.BatchSupply d B)
    (E : ι → Set Out) (hE : ∀ i, MeasurableSet (E i))
    {δ_step : ℝ} (hδ : 0 < δ_step) :
    ∀ (rem t : ℕ),
      ∃ (N : ℕ) (_hN : 0 < N) (Q : Fin N → AdaptiveBatchProtocol d Out B)
        (idx : Hist P.Ω t → Fin N),
        Measurable idx ∧
        (∀ a τ, AdaptiveBatchProtocol.transcriptCopies (P := Q a) τ ≤ rem * B) ∧
        ∀ (h : Hist P.Ω t) (i : ι),
          |@probEvent _ _ ((Q (idx h)).transcriptLaw (S i))
              (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) -
            (P.remEventProb (S i) (E i) rem t h).toReal| ≤ (rem : ℝ) * δ_step ∧
          (Q (idx h)).expectedCopiesSupply (S i) ≤
            (P.remExpectedCopies (S i) rem t h).toReal + (rem : ℝ) * δ_step
  | 0, t => by
      classical
      let G := ι → Bool
      let eG : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
      have hcard : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
      let yOf (h : Hist P.Ω t) : Out := if P.shouldHalt t h then P.haltOut t h else P.defaultOut
      let patOf (h : Hist P.Ω t) : G := fun i => decide (yOf h ∈ E i)
      have hpat_meas : Measurable patOf := by
        refine measurable_pi_iff.mpr fun i => ?_
        have hcond : MeasurableSet {h : Hist P.Ω t | P.shouldHalt t h = true} :=
          (P.measurable_shouldHalt t) (MeasurableSet.singleton true)
        have hy_meas : Measurable yOf :=
          Measurable.ite hcond (P.measurable_haltOut t) measurable_const
        have hrew : (fun h : Hist P.Ω t => decide (yOf h ∈ E i)) =
            fun h => if yOf h ∈ E i then true else false := by
          funext h; by_cases hm : yOf h ∈ E i <;> simp [hm]
        rw [hrew]
        exact Measurable.ite (hy_meas (hE i)) measurable_const measurable_const
      let outOfCell (g : G) : Out :=
        if hex : ∃ h : Hist P.Ω t, patOf h = g then yOf (Classical.choose hex) else P.defaultOut
      let Q : Fin (Fintype.card G) → AdaptiveBatchProtocol d Out B :=
        fun a => .halt (outOfCell (eG.symm a))
      let idx : Hist P.Ω t → Fin (Fintype.card G) := fun h => eG (patOf h)
      refine ⟨Fintype.card G, hcard, Q, idx, Measurable.of_discrete.comp hpat_meas, ?_, ?_⟩
      · intro a τ; simp [Q, AdaptiveBatchProtocol.transcriptCopies]
      · intro h i
        have hex : ∃ h' : Hist P.Ω t, patOf h' = patOf h := ⟨h, rfl⟩
        have hpat_eq : patOf (Classical.choose hex) = patOf h := Classical.choose_spec hex
        have hmem_iff : outOfCell (patOf h) ∈ E i ↔ yOf h ∈ E i := by
          simp only [outOfCell, hex, ↓reduceDIte]
          have := congrFun hpat_eq i
          simpa [patOf] using this
        have hprob :
            @probEvent _ _ ((Q (idx h)).transcriptLaw (S i))
              (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) =
            if yOf h ∈ E i then (1 : ℝ) else 0 := by
          have hQ : Q (idx h) = .halt (outOfCell (patOf h)) := by simp [Q, idx]
          rw [probEvent_eq_of_eq hQ, probEvent_halt]
          by_cases hy : yOf h ∈ E i
          · simp [hy, hmem_iff.mpr hy]
          · have hy' : outOfCell (patOf h) ∉ E i := fun hc => hy (hmem_iff.mp hc)
            simp [hy, hy']
        have hrem : (P.remEventProb (S i) (E i) 0 t h).toReal = if yOf h ∈ E i then (1 : ℝ) else 0 := by
          simp only [remEventProb, yOf]
          by_cases hsh : P.shouldHalt t h = true
          · simp only [hsh, ↓reduceIte]
            by_cases hm : P.haltOut t h ∈ E i <;> simp [hm]
          · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
            by_cases hm : P.defaultOut ∈ E i <;> simp [hm]
        have hcp : (Q (idx h)).expectedCopiesSupply (S i) = 0 := by
          simp [Q, AdaptiveBatchProtocol.expectedCopiesSupply, AdaptiveBatchProtocol.transcriptCopies,
            probExpect]
        rw [hprob, hrem, sub_self, abs_zero, hcp]
        simp [remExpectedCopies]
  | rem + 1, t => by
      classical
      rcases P.finite_catalog_approx S E hE hδ rem (t + 1) with
        ⟨N_next, hN_next, Q_next, idx_next, hidx_meas, hQ_copies, hQ_ih⟩
      -- For each history `h : Hist P.Ω t`, build the one-step finite protocol `R h`.
      let f_h (h : Hist P.Ω t) : P.Ω t → Fin N_next := fun ω => idx_next (extendHist t h ω)
      have hf_meas : ∀ h : Hist P.Ω t, Measurable (f_h h) := fun h =>
        hidx_meas.comp ((measurable_extendHist t).comp (measurable_const.prodMk measurable_id))
      let R (h : Hist P.Ω t) : AdaptiveBatchProtocol d Out B :=
        if P.shouldHalt t h then .halt (P.haltOut t h)
        else .step (P.batchSize t h) (P.batchSize_le t h) N_next hN_next
          ((P.povm t h).pushforward (f_h h) (hf_meas h)) Q_next
      -- Every `R h` uses at most `(rem + 1) * B` copies on every transcript.
      have hR_copies : ∀ (h : Hist P.Ω t) (τ : AdaptiveBatchProtocol.Transcript (R h)),
          AdaptiveBatchProtocol.transcriptCopies τ ≤ (rem + 1) * B := by
        intro h
        by_cases hsh : P.shouldHalt t h = true
        · have hR : R h = .halt (P.haltOut t h) := by simp [R, hsh]
          exact transcriptCopies_le_of_eq hR fun _ => by simp [AdaptiveBatchProtocol.transcriptCopies]
        · have hR : R h = .step (P.batchSize t h) (P.batchSize_le t h) N_next hN_next
              ((P.povm t h).pushforward (f_h h) (hf_meas h)) Q_next := by
            simp [R, hsh]
          refine transcriptCopies_le_of_eq hR ?_
          rintro ⟨a, τ'⟩
          change P.batchSize t h + AdaptiveBatchProtocol.transcriptCopies (P := Q_next a) τ' ≤ _
          have h1 := P.batchSize_le t h
          have h2 := hQ_copies a τ'
          have hmul : (rem + 1) * B = B + rem * B := by ring
          omega
      -- Helper: exact probability & expected copies of `R h` in terms of `P.stepKernel`.
      let p_vec (h : Hist P.Ω t) (i : ι) : ℝ :=
        @probEvent _ _ ((R h).transcriptLaw (S i))
          (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _)
      let c_vec (h : Hist P.Ω t) (i : ι) : ℝ :=
        (R h).expectedCopiesSupply (S i)
      have hp_vec_eq : ∀ (h : Hist P.Ω t) (i : ι),
          p_vec h i =
            if P.shouldHalt t h then (if P.haltOut t h ∈ E i then 1 else 0)
            else ∑ a : Fin N_next,
              ((P.stepKernel (S i) t h) (f_h h ⁻¹' {a})).toReal *
                @probEvent _ _ ((Q_next a).transcriptLaw (S i))
                  (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) := by
        intro h i
        dsimp only [p_vec]
        by_cases hsh : P.shouldHalt t h = true
        · have hR : R h = .halt (P.haltOut t h) := by simp [R, hsh]
          rw [probEvent_eq_of_eq hR, probEvent_halt]
          simp only [hsh, ↓reduceIte]
        · have hR : R h = .step (P.batchSize t h) (P.batchSize_le t h) N_next hN_next
              ((P.povm t h).pushforward (f_h h) (hf_meas h)) Q_next := by
            simp [R, hsh]
          rw [probEvent_eq_of_eq hR]
          simp only [hsh, Bool.false_eq_true, ↓reduceIte]
          rw [probEvent_eq_expect, probExpect, AdaptiveBatchProtocol.sum_transcript_step]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hstep_prob :
              (((P.povm t h).pushforward (f_h h) (hf_meas h)).measure
                (S i (P.batchSize t h) (P.batchSize_le t h)) a : ℝ) =
              ((P.stepKernel (S i) t h) (f_h h ⁻¹' {a})).toReal := by
            have hof := (P.povm t h).pushforward_measure_apply (f_h h) (hf_meas h)
              (S i (P.batchSize t h) (P.batchSize_le t h)) a
            have := congrArg ENNReal.toReal hof
            rw [ENNReal.toReal_ofReal (prob_nonneg _ _)] at this
            exact this
          have hinner :
              ∑ τ' : AdaptiveBatchProtocol.Transcript (Q_next a),
                ((((P.povm t h).pushforward (f_h h) (hf_meas h)).measure
                    (S i (P.batchSize t h) (P.batchSize_le t h)) a : ℝ) *
                  ((Q_next a).transcriptLaw (S i) τ' : ℝ)) *
                  (if AdaptiveBatchProtocol.transcriptOut τ' ∈ E i then (1 : ℝ) else 0) =
              (((P.povm t h).pushforward (f_h h) (hf_meas h)).measure
                  (S i (P.batchSize t h) (P.batchSize_le t h)) a : ℝ) *
                @probEvent _ _ ((Q_next a).transcriptLaw (S i))
                  (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) := by
            rw [probEvent_eq_expect, probExpect, Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ' _ => by ring
          rw [← hstep_prob]
          exact hinner
      have hc_vec_eq : ∀ (h : Hist P.Ω t) (i : ι),
          c_vec h i =
            if P.shouldHalt t h then 0
            else (P.batchSize t h : ℝ) +
              ∑ a : Fin N_next,
                ((P.stepKernel (S i) t h) (f_h h ⁻¹' {a})).toReal *
                  (Q_next a).expectedCopiesSupply (S i) := by
        intro h i
        dsimp only [c_vec]
        by_cases hsh : P.shouldHalt t h = true
        · have hR : R h = .halt (P.haltOut t h) := by simp [R, hsh]
          rw [hR, expectedCopies_halt]
          simp only [hsh, ↓reduceIte]
        · have hR : R h = .step (P.batchSize t h) (P.batchSize_le t h) N_next hN_next
              ((P.povm t h).pushforward (f_h h) (hf_meas h)) Q_next := by
            simp [R, hsh]
          rw [hR]
          simp only [hsh, Bool.false_eq_true, ↓reduceIte]
          unfold AdaptiveBatchProtocol.expectedCopiesSupply
          rw [probExpect, AdaptiveBatchProtocol.sum_transcript_step]
          have hsum_k :
              ∑ a : Fin N_next,
                ∑ τ' : AdaptiveBatchProtocol.Transcript (Q_next a),
                  ((((P.povm t h).pushforward (f_h h) (hf_meas h)).measure
                      (S i (P.batchSize t h) (P.batchSize_le t h)) a : ℝ) *
                    ((Q_next a).transcriptLaw (S i) τ' : ℝ)) *
                    ((P.batchSize t h + AdaptiveBatchProtocol.transcriptCopies τ' : ℕ) : ℝ) =
              (P.batchSize t h : ℝ) +
                ∑ a : Fin N_next,
                  (((P.povm t h).pushforward (f_h h) (hf_meas h)).measure
                      (S i (P.batchSize t h) (P.batchSize_le t h)) a : ℝ) *
                    (Q_next a).expectedCopiesSupply (S i) := by
            have hterm : ∀ a : Fin N_next,
                ∑ τ' : AdaptiveBatchProtocol.Transcript (Q_next a),
                  ((((P.povm t h).pushforward (f_h h) (hf_meas h)).measure
                      (S i (P.batchSize t h) (P.batchSize_le t h)) a : ℝ) *
                    ((Q_next a).transcriptLaw (S i) τ' : ℝ)) *
                    ((P.batchSize t h + AdaptiveBatchProtocol.transcriptCopies τ' : ℕ) : ℝ) =
                (((P.povm t h).pushforward (f_h h) (hf_meas h)).measure
                    (S i (P.batchSize t h) (P.batchSize_le t h)) a : ℝ) * (P.batchSize t h : ℝ) +
                (((P.povm t h).pushforward (f_h h) (hf_meas h)).measure
                    (S i (P.batchSize t h) (P.batchSize_le t h)) a : ℝ) *
                  (Q_next a).expectedCopiesSupply (S i) := by
              intro a
              simp only [Nat.cast_add, mul_add, Finset.sum_add_distrib]
              congr 1
              · have : ∑ τ' : AdaptiveBatchProtocol.Transcript (Q_next a),
                    ((((P.povm t h).pushforward (f_h h) (hf_meas h)).measure
                        (S i (P.batchSize t h) (P.batchSize_le t h)) a : ℝ) *
                      ((Q_next a).transcriptLaw (S i) τ' : ℝ)) * (P.batchSize t h : ℝ) =
                    (((P.povm t h).pushforward (f_h h) (hf_meas h)).measure
                        (S i (P.batchSize t h) (P.batchSize_le t h)) a : ℝ) * (P.batchSize t h : ℝ) *
                      ∑ τ' : AdaptiveBatchProtocol.Transcript (Q_next a),
                        ((Q_next a).transcriptLaw (S i) τ' : ℝ) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                rw [this, ((Q_next a).transcriptLaw (S i)).normalized, mul_one]
              · unfold AdaptiveBatchProtocol.expectedCopiesSupply probExpect
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
            rw [(((P.povm t h).pushforward (f_h h) (hf_meas h)).measure
              (S i (P.batchSize t h) (P.batchSize_le t h))).normalized, one_mul]
          change ∑ a : Fin N_next, ∑ τ' : AdaptiveBatchProtocol.Transcript (Q_next a),
              ((((P.povm t h).pushforward (f_h h) (hf_meas h)).measure
                  (S i (P.batchSize t h) (P.batchSize_le t h)) a : ℝ) *
                ((Q_next a).transcriptLaw (S i) τ' : ℝ)) *
                ((P.batchSize t h + AdaptiveBatchProtocol.transcriptCopies τ' : ℕ) : ℝ) = _
          rw [hsum_k]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          have hof := (P.povm t h).pushforward_measure_apply (f_h h) (hf_meas h)
            (S i (P.batchSize t h) (P.batchSize_le t h)) a
          have := congrArg ENNReal.toReal hof
          rw [ENNReal.toReal_ofReal (prob_nonneg _ _)] at this
          exact this
      -- Step error of `R h` vs `remEventProb` and `remExpectedCopies` is `≤ rem * δ_step`!
      have hR_err : ∀ (h : Hist P.Ω t) (i : ι),
          |p_vec h i - (P.remEventProb (S i) (E i) (rem + 1) t h).toReal| ≤ (rem : ℝ) * δ_step ∧
          c_vec h i ≤ (P.remExpectedCopies (S i) (rem + 1) t h).toReal + (rem : ℝ) * δ_step := by
        intro h i
        rw [hp_vec_eq h i, hc_vec_eq h i]
        simp only [remEventProb, remExpectedCopies]
        by_cases hsh : P.shouldHalt t h = true
        · simp only [hsh, ↓reduceIte]
          have h1 : (if P.haltOut t h ∈ E i then (1 : ENNReal) else 0).toReal =
              if P.haltOut t h ∈ E i then (1 : ℝ) else 0 := by
            by_cases hm : P.haltOut t h ∈ E i <;> simp [hm]
          rw [h1, sub_self, abs_zero]
          exact ⟨by positivity, by simp; positivity⟩
        · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
          let μ := P.stepKernel (S i) t h
          -- Express `∑ a, (μ (f_h h ⁻¹' {a})).toReal * val a` as `∫ ω, val (f_h h ω) ∂μ`!
          have hsum_int : ∀ (val : Fin N_next → ℝ),
              ∑ a : Fin N_next, (μ (f_h h ⁻¹' {a})).toReal * val a =
                ∫ ω, val (f_h h ω) ∂μ := by
            intro val
            have hpt_sum : ∀ ω : P.Ω t,
                val (f_h h ω) = ∑ a : Fin N_next, (f_h h ⁻¹' {a}).indicator (fun _ => val a) ω := by
              intro ω
              rw [Finset.sum_eq_single (f_h h ω)]
              · simp
              · intro a _ ha
                have hnot : ω ∉ f_h h ⁻¹' {a} := by simp [ha.symm]
                exact Set.indicator_of_notMem hnot _
              · simp
            simp_rw [hpt_sum]
            rw [integral_finsetSum _ fun a _ =>
              (integrable_const (val a)).indicator (hf_meas h (MeasurableSet.singleton a))]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [integral_indicator_const _ (hf_meas h (MeasurableSet.singleton a)), smul_eq_mul]
            rfl
          constructor
          · rw [hsum_int]
            have hrem_int :
                (∫⁻ ω, P.remEventProb (S i) (E i) rem (t + 1) (extendHist t h ω) ∂μ).toReal =
                ∫ ω, (P.remEventProb (S i) (E i) rem (t + 1) (extendHist t h ω)).toReal ∂μ := by
              have hmeas_g : Measurable (fun ω : P.Ω t =>
                  P.remEventProb (S i) (E i) rem (t + 1) (extendHist t h ω)) :=
                (P.measurable_remEventProb (S i) (hE i) rem (t + 1)).comp
                  ((measurable_extendHist t).comp (measurable_const.prodMk measurable_id))
              have hfin_g : ∀ᵐ ω ∂μ, P.remEventProb (S i) (E i) rem (t + 1) (extendHist t h ω) < ⊤ :=
                Filter.Eventually.of_forall fun ω =>
                  lt_of_le_of_lt (P.remEventProb_le_one _ _ _ _ _) ENNReal.one_lt_top
              exact (integral_toReal hmeas_g.aemeasurable hfin_g).symm
            rw [hrem_int]
            have hint1 : Integrable (fun ω : P.Ω t =>
                @probEvent _ _ ((Q_next (f_h h ω)).transcriptLaw (S i))
                  (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _)) μ := by
              have hbound : ∀ ω : P.Ω t, ‖@probEvent _ _ ((Q_next (f_h h ω)).transcriptLaw (S i))
                  (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _)‖ ≤ 1 := fun ω => by
                rw [Real.norm_of_nonneg (probEvent_nonneg _ _)]; exact probEvent_le_one _ _
              exact Integrable.of_bound
                (((Measurable.of_discrete (f := fun a : Fin N_next =>
                    @probEvent _ _ ((Q_next a).transcriptLaw (S i))
                      (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _))).comp
                  (hf_meas h)).aestronglyMeasurable) 1
                (Filter.Eventually.of_forall hbound)
            have hint2 : Integrable (fun ω : P.Ω t =>
                (P.remEventProb (S i) (E i) rem (t + 1) (extendHist t h ω)).toReal) μ := by
              have hmeas_g : Measurable (fun ω : P.Ω t =>
                  (P.remEventProb (S i) (E i) rem (t + 1) (extendHist t h ω)).toReal) :=
                ENNReal.measurable_toReal.comp ((P.measurable_remEventProb (S i) (hE i) rem (t + 1)).comp
                  ((measurable_extendHist t).comp (measurable_const.prodMk measurable_id)))
              exact Integrable.of_bound hmeas_g.aestronglyMeasurable 1
                (Filter.Eventually.of_forall fun ω => by
                  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
                  calc (P.remEventProb (S i) (E i) rem (t + 1) (extendHist t h ω)).toReal
                      ≤ (1 : ENNReal).toReal := ENNReal.toReal_mono ENNReal.one_ne_top (P.remEventProb_le_one _ _ _ _ _)
                    _ = 1 := ENNReal.toReal_one)
            rw [← integral_sub hint1 hint2]
            calc |∫ ω, (@probEvent _ _ ((Q_next (f_h h ω)).transcriptLaw (S i))
                    (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) -
                  (P.remEventProb (S i) (E i) rem (t + 1) (extendHist t h ω)).toReal) ∂μ|
                ≤ ∫ ω, |@probEvent _ _ ((Q_next (f_h h ω)).transcriptLaw (S i))
                    (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) -
                  (P.remEventProb (S i) (E i) rem (t + 1) (extendHist t h ω)).toReal| ∂μ :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _, ((rem : ℝ) * δ_step) ∂μ :=
                  integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                    (integrable_const _) (Filter.Eventually.of_forall fun ω => (hQ_ih (extendHist t h ω) i).1)
              _ = (rem : ℝ) * δ_step := by simp [μ]
          · rw [hsum_int]
            have hrem_int :
                ((P.batchSize t h : ENNReal) +
                  ∫⁻ ω, P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω) ∂μ).toReal =
                (P.batchSize t h : ℝ) +
                  ∫ ω, (P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω)).toReal ∂μ := by
              have hfin_int : ∫⁻ ω, P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω) ∂μ ≠ ⊤ :=
                ne_top_of_le_ne_top (ENNReal.natCast_ne_top (rem * B)) <|
                  (lintegral_mono fun ω => P.remExpectedCopies_le _ _ _ _).trans (by simp [μ, measure_univ])
              rw [ENNReal.toReal_add (ENNReal.natCast_ne_top _) hfin_int, ENNReal.toReal_natCast]
              congr 1
              have hmeas_g : Measurable (fun ω : P.Ω t =>
                  P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω)) :=
                (P.measurable_remExpectedCopies (S i) rem (t + 1)).comp
                  ((measurable_extendHist t).comp (measurable_const.prodMk measurable_id))
              exact (integral_toReal hmeas_g.aemeasurable
                (Filter.Eventually.of_forall fun ω =>
                  lt_of_le_of_lt (P.remExpectedCopies_le _ _ _ _) (ENNReal.natCast_lt_top _))).symm
            rw [hrem_int, add_assoc]
            refine add_le_add le_rfl ?_
            have hint1 : Integrable (fun ω : P.Ω t => (Q_next (f_h h ω)).expectedCopiesSupply (S i)) μ := by
              refine Integrable.of_bound
                (((Measurable.of_discrete (f := fun a : Fin N_next =>
                    (Q_next a).expectedCopiesSupply (S i))).comp (hf_meas h)).aestronglyMeasurable)
                ((rem * B : ℕ) : ℝ) (Filter.Eventually.of_forall fun ω => ?_)
              unfold AdaptiveBatchProtocol.expectedCopiesSupply
              rw [Real.norm_of_nonneg (probExpect_nonneg _ fun _ => Nat.cast_nonneg _)]
              calc probExpect ((Q_next (f_h h ω)).transcriptLaw (S i))
                      (fun τ => (AdaptiveBatchProtocol.transcriptCopies τ : ℝ))
                  ≤ probExpect ((Q_next (f_h h ω)).transcriptLaw (S i)) (fun _ => ((rem * B : ℕ) : ℝ)) :=
                    probExpect_mono _ fun τ => by exact_mod_cast hQ_copies (f_h h ω) τ
                _ = ((rem * B : ℕ) : ℝ) := probExpect_const _ _
            have hint2 : Integrable (fun ω : P.Ω t =>
                (P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω)).toReal + (rem : ℝ) * δ_step) μ := by
              have hmeas_g : Measurable (fun ω : P.Ω t =>
                  (P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω)).toReal) :=
                ENNReal.measurable_toReal.comp ((P.measurable_remExpectedCopies (S i) rem (t + 1)).comp
                  ((measurable_extendHist t).comp (measurable_const.prodMk measurable_id)))
              exact (Integrable.of_bound hmeas_g.aestronglyMeasurable ((rem * B : ℕ) : ℝ)
                (Filter.Eventually.of_forall fun ω => by
                  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
                  calc (P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω)).toReal
                      ≤ (((rem * B : ℕ) : ENNReal)).toReal :=
                        ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (P.remExpectedCopies_le _ _ _ _)
                    _ = ((rem * B : ℕ) : ℝ) := ENNReal.toReal_natCast _)).add (integrable_const _)
            calc ∫ ω, (Q_next (f_h h ω)).expectedCopiesSupply (S i) ∂μ
                ≤ ∫ ω, ((P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω)).toReal + (rem : ℝ) * δ_step) ∂μ :=
                  integral_mono hint1 hint2 fun ω => (hQ_ih (extendHist t h ω) i).2
              _ = (∫ ω, (P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω)).toReal ∂μ) +
                    (rem : ℝ) * δ_step := by
                  rw [integral_add (by
                    have hmeas_g : Measurable (fun ω : P.Ω t =>
                        (P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω)).toReal) :=
                      ENNReal.measurable_toReal.comp ((P.measurable_remExpectedCopies (S i) rem (t + 1)).comp
                        ((measurable_extendHist t).comp (measurable_const.prodMk measurable_id)))
                    exact Integrable.of_bound hmeas_g.aestronglyMeasurable ((rem * B : ℕ) : ℝ)
                      (Filter.Eventually.of_forall fun ω => by
                        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
                        calc (P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω)).toReal
                            ≤ (((rem * B : ℕ) : ENNReal)).toReal :=
                              ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (P.remExpectedCopies_le _ _ _ _)
                          _ = ((rem * B : ℕ) : ℝ) := ENNReal.toReal_natCast _)) (integrable_const _)]
                  simp [μ]
      -- Measurability of `h ↦ p_vec h i` and `h ↦ c_vec h i` via `lintegral_kernel_prod_right`!
      have hcell_meas : ∀ (i : ι) (a : Fin N_next),
          Measurable (fun h : Hist P.Ω t => ((P.stepKernel (S i) t h) (f_h h ⁻¹' {a})).toReal) := by
        intro i a
        have heq : (fun h : Hist P.Ω t => (P.stepKernel (S i) t h) (f_h h ⁻¹' {a})) =
            fun h => ∫⁻ ω, (if idx_next (extendHist t h ω) = a then (1 : ENNReal) else 0)
              ∂(P.stepKernel (S i) t h) := by
          funext h
          have hset : f_h h ⁻¹' {a} = {ω : P.Ω t | idx_next (extendHist t h ω) = a} := rfl
          rw [← lintegral_indicator_one (hf_meas h (MeasurableSet.singleton a))]
          refine lintegral_congr fun ω => ?_
          by_cases hω : idx_next (extendHist t h ω) = a <;> simp [f_h, hω]
        refine ENNReal.measurable_toReal.comp ?_
        rw [heq]
        have hpair : Measurable (fun p : Hist P.Ω t × P.Ω t =>
            if idx_next (extendHist t p.1 p.2) = a then (1 : ENNReal) else 0) :=
          Measurable.ite ((hidx_meas.comp (measurable_extendHist t)) (MeasurableSet.singleton a))
            measurable_const measurable_const
        exact hpair.lintegral_kernel_prod_right
      have hp_meas : ∀ i : ι, Measurable (fun h : Hist P.Ω t => p_vec h i) := by
        intro i
        have hrew : (fun h : Hist P.Ω t => p_vec h i) = fun h =>
            if P.shouldHalt t h then (if P.haltOut t h ∈ E i then (1 : ℝ) else 0)
            else ∑ a : Fin N_next, ((P.stepKernel (S i) t h) (f_h h ⁻¹' {a})).toReal *
              @probEvent _ _ ((Q_next a).transcriptLaw (S i))
                (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) :=
          funext fun h => hp_vec_eq h i
        rw [hrew]
        exact Measurable.ite ((P.measurable_shouldHalt t) (MeasurableSet.singleton true))
          (Measurable.ite ((P.measurable_haltOut t) (hE i)) measurable_const measurable_const)
          (Finset.measurable_sum Finset.univ fun a _ => (hcell_meas i a).mul measurable_const)
      have hc_meas : ∀ i : ι, Measurable (fun h : Hist P.Ω t => c_vec h i) := by
        intro i
        have hrew : (fun h : Hist P.Ω t => c_vec h i) = fun h =>
            if P.shouldHalt t h then (0 : ℝ)
            else (P.batchSize t h : ℝ) +
              ∑ a : Fin N_next, ((P.stepKernel (S i) t h) (f_h h ⁻¹' {a})).toReal *
                (Q_next a).expectedCopiesSupply (S i) :=
          funext fun h => hc_vec_eq h i
        rw [hrew]
        exact Measurable.ite ((P.measurable_shouldHalt t) (MeasurableSet.singleton true))
          measurable_const
          ((measurable_from_top.comp (P.measurable_batchSize t)).add
            (Finset.measurable_sum Finset.univ fun a _ => (hcell_meas i a).mul measurable_const))
      -- Quantize `(p_vec h, c_vec h)` into a finite grid `G` of mesh `δ_step`.
      let K_p : ℕ := Nat.ceil (1 / δ_step)
      let K_c : ℕ := Nat.ceil ((((rem + 1) * B : ℕ) : ℝ) / δ_step)
      let G := (ι → Fin (K_p + 1)) × (ι → Fin (K_c + 1))
      let eG : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
      have hcard : 0 < Fintype.card G :=
        Fintype.card_pos_iff.mpr ⟨(fun _ => ⟨0, Nat.succ_pos _⟩, fun _ => ⟨0, Nat.succ_pos _⟩)⟩
      let gridOf (h : Hist P.Ω t) : G :=
        (fun i => ⟨min K_p (Nat.floor (p_vec h i / δ_step)), Nat.lt_succ_of_le (min_le_left _ _)⟩,
         fun i => ⟨min K_c (Nat.floor (c_vec h i / δ_step)), Nat.lt_succ_of_le (min_le_left _ _)⟩)
      have hgrid_meas : Measurable gridOf := by
        refine (measurable_pi_iff.mpr fun i => ?_).prodMk (measurable_pi_iff.mpr fun i => ?_)
        · exact (Measurable.of_discrete (f := fun n : ℕ =>
              (⟨min K_p n, Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (K_p + 1)))).comp
            (measurable_natFloor.comp ((hp_meas i).div_const δ_step))
        · exact (Measurable.of_discrete (f := fun n : ℕ =>
              (⟨min K_c n, Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (K_c + 1)))).comp
            (measurable_natFloor.comp ((hc_meas i).div_const δ_step))
      let Q_cell (g : G) : AdaptiveBatchProtocol d Out B :=
        if hex : ∃ h : Hist P.Ω t, gridOf h = g then R (Classical.choose hex) else .halt P.defaultOut
      let Q : Fin (Fintype.card G) → AdaptiveBatchProtocol d Out B := fun a => Q_cell (eG.symm a)
      let idx : Hist P.Ω t → Fin (Fintype.card G) := fun h => eG (gridOf h)
      refine ⟨Fintype.card G, hcard, Q, idx, Measurable.of_discrete.comp hgrid_meas, ?_, ?_⟩
      · intro a
        by_cases hex : ∃ h : Hist P.Ω t, gridOf h = eG.symm a
        · have hQa : Q a = R (Classical.choose hex) := by simp [Q, Q_cell, hex]
          exact transcriptCopies_le_of_eq hQa (hR_copies _)
        · have hQa : Q a = .halt P.defaultOut := by simp [Q, Q_cell, hex]
          exact transcriptCopies_le_of_eq hQa fun _ => by simp [AdaptiveBatchProtocol.transcriptCopies]
      · intro h i
        have hex : ∃ h' : Hist P.Ω t, gridOf h' = gridOf h := ⟨h, rfl⟩
        let h' := Classical.choose hex
        have hgrid_eq : gridOf h' = gridOf h := Classical.choose_spec hex
        have hQ_eq : Q (idx h) = R h' := by
          simp only [Q, idx, eG.symm_apply_apply, Q_cell, hex, ↓reduceDIte, h']
        rw [hQ_eq]
        have hp_q : min K_p (Nat.floor (p_vec h' i / δ_step)) =
            min K_p (Nat.floor (p_vec h i / δ_step)) :=
          congrArg Fin.val (congrFun (congrArg Prod.fst hgrid_eq) i)
        have hc_q : min K_c (Nat.floor (c_vec h' i / δ_step)) =
            min K_c (Nat.floor (c_vec h i / δ_step)) :=
          congrArg Fin.val (congrFun (congrArg Prod.snd hgrid_eq) i)
        have hKp_bd : ∀ u : Hist P.Ω t, p_vec u i ≤ (K_p : ℝ) * δ_step := fun u => by
          have h1 : p_vec u i ≤ 1 := probEvent_le_one _ _
          have h2 : 1 / δ_step ≤ (K_p : ℝ) := Nat.le_ceil _
          exact h1.trans ((div_le_iff₀ hδ).mp h2)
        have hKc_bd : ∀ u : Hist P.Ω t, c_vec u i ≤ (K_c : ℝ) * δ_step := fun u => by
          have h1 : c_vec u i ≤ (((rem + 1) * B : ℕ) : ℝ) := by
            unfold c_vec AdaptiveBatchProtocol.expectedCopiesSupply
            calc probExpect ((R u).transcriptLaw (S i))
                    (fun τ => (AdaptiveBatchProtocol.transcriptCopies τ : ℝ))
                ≤ probExpect ((R u).transcriptLaw (S i)) (fun _ => (((rem + 1) * B : ℕ) : ℝ)) :=
                  probExpect_mono _ fun τ => by exact_mod_cast hR_copies u τ
              _ = (((rem + 1) * B : ℕ) : ℝ) := probExpect_const _ _
          have h2 : (((rem + 1) * B : ℕ) : ℝ) / δ_step ≤ (K_c : ℝ) := Nat.le_ceil _
          exact h1.trans ((div_le_iff₀ hδ).mp h2)
        have hp_diff : |p_vec h' i - p_vec h i| ≤ δ_step :=
          abs_sub_le_of_quant_eq hδ (probEvent_nonneg _ _) (probEvent_nonneg _ _)
            (hKp_bd h') (hKp_bd h) hp_q
        have hc_diff : |c_vec h' i - c_vec h i| ≤ δ_step :=
          abs_sub_le_of_quant_eq hδ (probExpect_nonneg _ fun _ => Nat.cast_nonneg _)
            (probExpect_nonneg _ fun _ => Nat.cast_nonneg _) (hKc_bd h') (hKc_bd h) hc_q
        have herr := hR_err h i
        constructor
        · change |p_vec h' i - (P.remEventProb (S i) (E i) (rem + 1) t h).toReal| ≤ _
          have htri := abs_sub_le (p_vec h' i) (p_vec h i)
            (P.remEventProb (S i) (E i) (rem + 1) t h).toReal
          push_cast; linarith
        · change c_vec h' i ≤ _
          have hc_le : c_vec h' i ≤ c_vec h i + δ_step := by linarith [(abs_le.mp hc_diff).2]
          push_cast; linarith

/-- **MASTER MEASURABLE-TO-FINITE TRANSFER THEOREM (Item 12):**
    Given ANY almost-surely terminating `MeasurableAdaptiveProtocol d Out B` with finite expected
    copies on a finite family of batch supplies `S : ι → BatchSupply d B`, ANY measurable decision
    events `E : ι → Set Out`, and ANY `η > 0`, there exists a **FINITE `AdaptiveBatchProtocol d Out B`**
    whose decision-event probabilities match `P.eventProb (S i) (E i)` within `η` and whose
    expected copies satisfy `≤ P.expectedCopiesSupply (S i) + η` simultaneously for every `i : ι`!
    Requires ZERO discrete-TV approximation on atomless raw records! -/
theorem measurable_to_finite_transfer (P : MeasurableAdaptiveProtocol d Out B)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : ι → AdaptiveBatchProtocol.BatchSupply d B)
    (E : ι → Set Out) (hE : ∀ i, MeasurableSet (E i))
    (hterm : ∀ i, P.terminatesAS (S i))
    (hfin : ∀ i, P.hasFiniteCopies (S i))
    {η : ℝ} (hη : 0 < η) :
    ∃ P_fin : AdaptiveBatchProtocol d Out B,
      ∀ i : ι,
        |@probEvent _ _ (P_fin.transcriptLaw (S i))
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) -
          P.eventProb (S i) (E i)| ≤ η ∧
        P_fin.expectedCopiesSupply (S i) ≤ P.expectedCopiesSupply (S i) + η := by
  classical
  -- Step 1: Choose a common horizon `T` so `Pr_{S i}[τ > T] ≤ η / 2` for every `i : ι`.
  have hT_each : ∀ i : ι, ∃ T : ℕ,
      (P.pathMeasure (S i) {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))}).toReal ≤ η / 2 := by
    intro i
    have hsup : ⨆ T : ℕ, P.pathMeasure (S i) {ω | P.stoppingTime ω ≤ (T : ℕ∞)} = 1 := by
      have hmono : Monotone (fun T : ℕ => ({ω : Path P.Ω | P.stoppingTime ω ≤ (T : ℕ∞)} : Set (Path P.Ω))) :=
        fun _ _ hT _ h => Set.mem_ofPred.mpr (le_trans (Set.mem_ofPred.mp h) (Nat.cast_le.mpr hT))
      rw [← hmono.measure_iUnion, ← P.haltSet_eq_iUnion]
      exact hterm i
    have hlt : ENNReal.ofReal (1 - η / 2) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by linarith)
    rw [← hsup, lt_iSup_iff] at hlt
    rcases hlt with ⟨T, hT⟩
    refine ⟨T, ?_⟩
    have hcompl :
        P.pathMeasure (S i) {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))} +
          P.pathMeasure (S i) {ω | P.stoppingTime ω ≤ (T : ℕ∞)} = 1 := by
      have := measure_add_measure_compl (P.measurableSet_halt_le T) (μ := P.pathMeasure (S i))
      rw [measure_univ] at this
      rwa [add_comm] at this
    have hsum :
        (P.pathMeasure (S i) {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))}).toReal +
          (P.pathMeasure (S i) {ω | P.stoppingTime ω ≤ (T : ℕ∞)}).toReal = 1 := by
      have := congrArg ENNReal.toReal hcompl
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
      exact this
    have hge : 1 - η / 2 ≤ (P.pathMeasure (S i) {ω | P.stoppingTime ω ≤ (T : ℕ∞)}).toReal := by
      by_cases h1 : 1 - η / 2 ≤ 0
      · exact h1.trans ENNReal.toReal_nonneg
      · push Not at h1
        have := ENNReal.toReal_mono (measure_ne_top _ _) hT.le
        rwa [ENNReal.toReal_ofReal h1.le] at this
    linarith
  choose T_i hT_i using hT_each
  let T : ℕ := Finset.univ.sup T_i
  have hT_all : ∀ i : ι,
      (P.pathMeasure (S i) {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))}).toReal ≤ η / 2 := by
    intro i
    have hle : T_i i ≤ T := Finset.le_sup (f := T_i) (Finset.mem_univ i)
    have hsub : {ω : Path P.Ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))} ⊆
        {ω : Path P.Ω | ¬ (P.stoppingTime ω ≤ (T_i i : ℕ∞))} :=
      fun ω h h1 => h (h1.trans (Nat.cast_le.mpr hle))
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans (hT_i i)
  -- Step 2: Apply backward-induction catalog approximation with `δ_step = η / (2 * (T + 1))`.
  let δ_step : ℝ := η / (2 * ((T : ℝ) + 1))
  have hδ : 0 < δ_step := by positivity
  rcases P.finite_catalog_approx S E hE hδ T 0 with ⟨N, hN, Q, idx, _, _, hQ⟩
  refine ⟨Q (idx (rootHist P.Ω)), fun i => ?_⟩
  rcases hQ (rootHist P.Ω) i with ⟨hp, hc⟩
  have hTδ : (T : ℝ) * δ_step ≤ η / 2 := by
    dsimp only [δ_step]
    have hpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have htail := P.remEventProb_zero_sub_le (S i) (hE i) (hterm i) T
  have hcop := P.remExpectedCopies_zero_le (S i) (hfin i) T
  constructor
  · have htri := abs_sub_le
      (@probEvent _ _ ((Q (idx (rootHist P.Ω))).transcriptLaw (S i))
          (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _))
      (P.remEventProb (S i) (E i) T 0 (rootHist P.Ω)).toReal
      (P.eventProb (S i) (E i))
    linarith [htri, hp, htail, hT_all i, hTδ]
  · linarith [hc, hcop, hTδ]

/-- Hard copy-cap remaining event probability (for `measurable_to_finite_transfer_bounded`):
    forces a halt with `defaultOut` if the next step would exceed remaining budget `cap`. -/
def remEventProbBounded (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) (E : Set Out) :
    (rem : ℕ) → (t : ℕ) → (cap : ℕ) → Hist P.Ω t → ENNReal
  | 0, t, _, h =>
      letI := Classical.decPred (· ∈ E)
      if P.shouldHalt t h then (if P.haltOut t h ∈ E then 1 else 0)
      else (if P.defaultOut ∈ E then 1 else 0)
  | rem + 1, t, cap, h =>
      letI := Classical.decPred (· ∈ E)
      if P.shouldHalt t h then (if P.haltOut t h ∈ E then 1 else 0)
      else if P.batchSize t h ≤ cap then
        ∫⁻ ω, P.remEventProbBounded S E rem (t + 1) (cap - P.batchSize t h) (extendHist t h ω)
          ∂(P.stepKernel S t h)
      else (if P.defaultOut ∈ E then 1 else 0)

lemma remEventProbBounded_le_one (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) (E : Set Out) :
    ∀ (rem t cap : ℕ) (h : Hist P.Ω t), P.remEventProbBounded S E rem t cap h ≤ 1
  | 0, t, _, h => by classical simp only [remEventProbBounded]; split_ifs <;> simp
  | rem + 1, t, cap, h => by
      classical
      simp only [remEventProbBounded]
      split_ifs
      · simp
      · simp
      · calc ∫⁻ ω, P.remEventProbBounded S E rem (t + 1) (cap - P.batchSize t h) (extendHist t h ω)
              ∂(P.stepKernel S t h)
            ≤ ∫⁻ _, (1 : ENNReal) ∂(P.stepKernel S t h) :=
              lintegral_mono fun ω => P.remEventProbBounded_le_one S E rem (t + 1) _ _
          _ = 1 := by simp [measure_univ]
      · simp
      · simp

lemma measurable_remEventProbBounded (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) {E : Set Out} (hE : MeasurableSet E) :
    ∀ (rem t cap : ℕ), Measurable (P.remEventProbBounded S E rem t cap)
  | 0, t, _ => by
      classical
      exact Measurable.ite ((P.measurable_shouldHalt t) (MeasurableSet.singleton true))
        (Measurable.ite ((P.measurable_haltOut t) hE) measurable_const measurable_const)
        measurable_const
  | rem + 1, t, cap => by
      classical
      have hcond1 : MeasurableSet {h : Hist P.Ω t | P.shouldHalt t h = true} :=
        (P.measurable_shouldHalt t) (MeasurableSet.singleton true)
      have hcond2 : MeasurableSet {h : Hist P.Ω t | P.batchSize t h ≤ cap} :=
        (P.measurable_batchSize t) (MeasurableSet.of_discrete (s := {k : ℕ | k ≤ cap}))
      have hmid : Measurable (fun h : Hist P.Ω t =>
          ∫⁻ ω, P.remEventProbBounded S E rem (t + 1) (cap - P.batchSize t h) (extendHist t h ω)
            ∂(P.stepKernel S t h)) := by
        have hpair : Measurable (fun p : Hist P.Ω t × P.Ω t =>
            P.remEventProbBounded S E rem (t + 1) (cap - P.batchSize t p.1) (extendHist t p.1 p.2)) := by
          have heq : (fun p : Hist P.Ω t × P.Ω t =>
              P.remEventProbBounded S E rem (t + 1) (cap - P.batchSize t p.1) (extendHist t p.1 p.2)) =
              fun p => ∑ k : Fin (B + 1),
                if P.batchSize t p.1 = k.val then
                  P.remEventProbBounded S E rem (t + 1) (cap - k.val) (extendHist t p.1 p.2)
                else 0 := by
            funext p
            let k₀ : Fin (B + 1) := ⟨P.batchSize t p.1, Nat.lt_succ_of_le (P.batchSize_le t p.1)⟩
            rw [Finset.sum_eq_single k₀]
            · simp [k₀]
            · intro k _ hk
              have hne : P.batchSize t p.1 ≠ k.val := fun heq => hk (Fin.ext heq.symm)
              simp [hne]
            · simp
          rw [heq]
          refine Finset.measurable_sum Finset.univ fun k _ => ?_
          exact Measurable.ite
            (((P.measurable_batchSize t).comp measurable_fst) (MeasurableSet.singleton k.val))
            ((P.measurable_remEventProbBounded S hE rem (t + 1) (cap - k.val)).comp (measurable_extendHist t))
            measurable_const
        exact Measurable.lintegral_kernel_prod_right
          (f := fun h ω => P.remEventProbBounded S E rem (t + 1) (cap - P.batchSize t h) (extendHist t h ω))
          hpair
      exact Measurable.ite hcond1
        (Measurable.ite ((P.measurable_haltOut t) hE) measurable_const measurable_const)
        (Measurable.ite hcond2 hmid measurable_const)

lemma remEventProbBounded_eq_remEventProb_of_le (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) {E : Set Out} (hE : MeasurableSet E) :
    ∀ (rem t cap : ℕ) (h : Hist P.Ω t),
      (∀ ω : Path P.Ω, Preorder.frestrictLe t ω = h →
        (∀ s < t, P.shouldHalt s (Preorder.frestrictLe s ω) = false) →
        ∑ s ∈ Finset.Ico t (t + rem), P.stepCopies s ω ≤ cap) →
      (∀ s (hs : s < t), P.shouldHalt s (restrictHist (le_of_lt hs) h) = false) →
      P.remEventProbBounded S E rem t cap h = P.remEventProb S E rem t h
  | 0, _, _, _, _, _ => rfl
  | rem + 1, t, cap, h, hcap, hprev => by
      classical
      simp only [remEventProbBounded, remEventProb]
      by_cases hsh : P.shouldHalt t h = true
      · simp [hsh]
      · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
        have htf : P.shouldHalt t h = false := by cases hval : P.shouldHalt t h <;> simp_all
        have hnonempty : ∀ s : ℕ, Nonempty (StepSpace P.Ω s) := by
          intro s
          cases s with
          | zero => exact ⟨PUnit.unit⟩
          | succ s' =>
              by_contra hempty
              rw [not_nonempty_iff] at hempty
              have hne_rec : ∀ n, Nonempty (Hist P.Ω n) → Nonempty (P.Ω n) := by
                intro n ⟨hn⟩
                have hprob : (P.stepKernel S n hn) Set.univ = 1 := measure_univ
                by_contra h0
                rw [not_nonempty_iff] at h0
                have h1 : (Set.univ : Set (P.Ω n)) = ∅ := Set.eq_empty_of_isEmpty _
                rw [h1, measure_empty] at hprob
                exact zero_ne_one hprob
              have hhist : ∀ n, Nonempty (Hist P.Ω n) := by
                intro n
                induction n with
                | zero => exact ⟨rootHist P.Ω⟩
                | succ k ih =>
                    rcases ih with ⟨hk⟩
                    rcases hne_rec k ⟨hk⟩ with ⟨ωk⟩
                    exact ⟨extendHist k hk ωk⟩
              rcases hne_rec s' (hhist s') with ⟨ωs⟩
              exact hempty.false ωs
        let extPath (h₀ : Hist P.Ω t) : Path P.Ω := fun s =>
          if hs : s ≤ t then h₀ ⟨s, Finset.mem_Iic.mpr hs⟩ else Classical.choice (hnonempty s)
        have hext_pre : Preorder.frestrictLe t (extPath h) = h := by
          funext ⟨s, hs⟩
          have hle : s ≤ t := Finset.mem_Iic.mp hs
          simp [extPath, Preorder.frestrictLe, hle]
        have hext_prev : ∀ s < t, P.shouldHalt s (Preorder.frestrictLe s (extPath h)) = false := by
          intro s hs
          have hrew : Preorder.frestrictLe s (extPath h) = restrictHist (le_of_lt hs) h := by
            rw [← restrictHist_frestrictLe (le_of_lt hs), hext_pre]
          rw [hrew]; exact hprev s hs
        have hstep_t : P.stepCopies t (extPath h) = P.batchSize t h := by
          unfold stepCopies
          have hall : ∀ u ∈ Finset.range (t + 1),
              P.shouldHalt u (Preorder.frestrictLe u (extPath h)) = false := by
            intro u hu
            have hu' : u < t + 1 := Finset.mem_range.mp hu
            by_cases hut : u = t
            · subst hut; rw [hext_pre]; exact htf
            · exact hext_prev u (by omega)
          rw [hext_pre]; simp only [eq_true hall, ↓reduceIte]
        have hle_cap : P.batchSize t h ≤ cap := by
          have hsum := hcap (extPath h) hext_pre hext_prev
          have ht_mem : t ∈ Finset.Ico t (t + (rem + 1)) := Finset.mem_Ico.mpr ⟨le_refl t, by omega⟩
          have hsingle : P.stepCopies t (extPath h) ≤ ∑ s ∈ Finset.Ico t (t + (rem + 1)), P.stepCopies s (extPath h) :=
            Finset.single_le_sum (f := fun s => P.stepCopies s (extPath h)) (fun _ _ => Nat.zero_le _) ht_mem
          omega
        simp only [hle_cap, ↓reduceIte]
        refine lintegral_congr fun ω => ?_
        refine P.remEventProbBounded_eq_remEventProb_of_le S hE rem (t + 1) (cap - P.batchSize t h)
          (extendHist t h ω) ?_ ?_
        · intro ω' hpre' hprev'
          have hpre_t : Preorder.frestrictLe t ω' = h := by
            have := congrArg (restrictHist (Nat.le_succ t)) hpre'
            rw [restrictHist_frestrictLe, restrictHist_extendHist (le_refl t) h ω, restrictHist_self] at this
            exact this
          have htot := hcap ω' hpre_t (fun s hs => hprev' s (by omega))
          have hstep_t' : P.stepCopies t ω' = P.batchSize t h := by
            unfold stepCopies
            have hall : ∀ u ∈ Finset.range (t + 1), P.shouldHalt u (Preorder.frestrictLe u ω') = false := by
              intro u hu; exact hprev' u (Finset.mem_range.mp hu)
            rw [hpre_t]; simp only [eq_true hall, ↓reduceIte]
          have hsplit : Finset.Ico t (t + (rem + 1)) = insert t (Finset.Ico (t + 1) ((t + 1) + rem)) := by
            ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), hstep_t'] at htot
          omega
        · intro s hs
          by_cases hst : s = t
          · subst hst
            rw [restrictHist_extendHist (le_refl s) h ω, restrictHist_self]; exact htf
          · rw [restrictHist_extendHist (by omega : s ≤ t) h ω]; exact hprev s (by omega)

/-- **Hard Copy-Cap Backward-Induction Catalog (`∀ τ, transcriptCopies τ ≤ cap`).** -/
lemma finite_catalog_approx_bounded (P : MeasurableAdaptiveProtocol d Out B)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : ι → AdaptiveBatchProtocol.BatchSupply d B)
    (E : ι → Set Out) (hE : ∀ i, MeasurableSet (E i))
    {δ_step : ℝ} (hδ : 0 < δ_step) (m : ℕ) :
    ∀ (rem t : ℕ),
      ∃ (N : Fin (m + 1) → ℕ) (_hN : ∀ c, 0 < N c)
        (Q : ∀ c : Fin (m + 1), Fin (N c) → AdaptiveBatchProtocol d Out B)
        (idx : ∀ c : Fin (m + 1), Hist P.Ω t → Fin (N c)),
        (∀ c, Measurable (idx c)) ∧
        (∀ c a τ, AdaptiveBatchProtocol.transcriptCopies (P := Q c a) τ ≤ c.val) ∧
        ∀ (c : Fin (m + 1)) (h : Hist P.Ω t) (i : ι),
          |@probEvent _ _ ((Q c (idx c h)).transcriptLaw (S i))
              (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) -
            (P.remEventProbBounded (S i) (E i) rem t c.val h).toReal| ≤ (rem : ℝ) * δ_step
  | 0, t => by
      classical
      let G := ι → Bool
      let eG : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
      have hcard : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
      let yOf (h : Hist P.Ω t) : Out := if P.shouldHalt t h then P.haltOut t h else P.defaultOut
      let patOf (h : Hist P.Ω t) : G := fun i => decide (yOf h ∈ E i)
      have hpat_meas : Measurable patOf := by
        refine measurable_pi_iff.mpr fun i => ?_
        have hy_meas : Measurable yOf :=
          Measurable.ite ((P.measurable_shouldHalt t) (MeasurableSet.singleton true))
            (P.measurable_haltOut t) measurable_const
        have hrew : (fun h : Hist P.Ω t => decide (yOf h ∈ E i)) =
            fun h => if yOf h ∈ E i then true else false := by
          funext h; by_cases hm : yOf h ∈ E i <;> simp [hm]
        rw [hrew]
        exact Measurable.ite (hy_meas (hE i)) measurable_const measurable_const
      let outOfCell (g : G) : Out :=
        if hex : ∃ h : Hist P.Ω t, patOf h = g then yOf (Classical.choose hex) else P.defaultOut
      refine ⟨fun _ => Fintype.card G, fun _ => hcard,
        fun _ a => .halt (outOfCell (eG.symm a)),
        fun _ h => eG (patOf h),
        fun _ => Measurable.of_discrete.comp hpat_meas,
        fun _ _ _ => by simp [AdaptiveBatchProtocol.transcriptCopies], ?_⟩
      intro c h i
      have hex : ∃ h' : Hist P.Ω t, patOf h' = patOf h := ⟨h, rfl⟩
      have hpat_eq : patOf (Classical.choose hex) = patOf h := Classical.choose_spec hex
      have hmem_iff : outOfCell (patOf h) ∈ E i ↔ yOf h ∈ E i := by
        simp only [outOfCell, hex, ↓reduceDIte]
        have := congrFun hpat_eq i
        simpa [patOf] using this
      have hprob :
          @probEvent _ _ ((AdaptiveBatchProtocol.halt (outOfCell (eG.symm (eG (patOf h)))) :
              AdaptiveBatchProtocol d Out B).transcriptLaw (S i))
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) =
          if yOf h ∈ E i then (1 : ℝ) else 0 := by
        have hQ : (AdaptiveBatchProtocol.halt (outOfCell (eG.symm (eG (patOf h)))) :
            AdaptiveBatchProtocol d Out B) = .halt (outOfCell (patOf h)) := by simp
        rw [probEvent_eq_of_eq hQ, probEvent_halt]
        by_cases hy : yOf h ∈ E i
        · simp [hy, hmem_iff.mpr hy]
        · have hy' : outOfCell (patOf h) ∉ E i := fun hc => hy (hmem_iff.mp hc)
          simp [hy, hy']
      have hrem : (P.remEventProbBounded (S i) (E i) 0 t c.val h).toReal =
          if yOf h ∈ E i then (1 : ℝ) else 0 := by
        simp only [remEventProbBounded, yOf]
        by_cases hsh : P.shouldHalt t h = true
        · simp only [hsh, ↓reduceIte]; by_cases hm : P.haltOut t h ∈ E i <;> simp [hm]
        · simp only [hsh, Bool.false_eq_true, ↓reduceIte]; by_cases hm : P.defaultOut ∈ E i <;> simp [hm]
      rw [hprob, hrem, sub_self, abs_zero]
      simp
  | rem + 1, t => by
      classical
      rcases P.finite_catalog_approx_bounded S E hE hδ m rem (t + 1) with
        ⟨N_next, hN_next, Q_next, idx_next, hidx_meas, hQ_copies, hQ_ih⟩
      let K_p : ℕ := Nat.ceil (1 / δ_step)
      let G := ι → Fin (K_p + 1)
      let eG : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
      have hcard : 0 < Fintype.card G :=
        Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, Nat.succ_pos _⟩⟩
      -- For each `c : Fin (m + 1)` and `h : Hist P.Ω t`, build one-step bounded protocol `R c h`.
      let cRem (c : Fin (m + 1)) (h : Hist P.Ω t) : Fin (m + 1) :=
        ⟨c.val - P.batchSize t h, by omega⟩
      let f_h (c : Fin (m + 1)) (h : Hist P.Ω t) : P.Ω t → Fin (N_next (cRem c h)) :=
        fun ω => idx_next (cRem c h) (extendHist t h ω)
      have hf_meas : ∀ c h, Measurable (f_h c h) := fun c h =>
        (hidx_meas (cRem c h)).comp ((measurable_extendHist t).comp (measurable_const.prodMk measurable_id))
      let R (c : Fin (m + 1)) (h : Hist P.Ω t) : AdaptiveBatchProtocol d Out B :=
        if P.shouldHalt t h then .halt (P.haltOut t h)
        else if P.batchSize t h ≤ c.val then
          .step (P.batchSize t h) (P.batchSize_le t h) (N_next (cRem c h)) (hN_next (cRem c h))
            ((P.povm t h).pushforward (f_h c h) (hf_meas c h)) (Q_next (cRem c h))
        else .halt P.defaultOut
      have hR_copies : ∀ (c : Fin (m + 1)) (h : Hist P.Ω t) (τ : AdaptiveBatchProtocol.Transcript (R c h)),
          AdaptiveBatchProtocol.transcriptCopies τ ≤ c.val := by
        intro c h
        by_cases hsh : P.shouldHalt t h = true
        · have hR : R c h = .halt (P.haltOut t h) := by simp [R, hsh]
          exact transcriptCopies_le_of_eq hR fun _ => by simp [AdaptiveBatchProtocol.transcriptCopies]
        · by_cases hle : P.batchSize t h ≤ c.val
          · have hR : R c h = .step (P.batchSize t h) (P.batchSize_le t h) (N_next (cRem c h))
                (hN_next (cRem c h)) ((P.povm t h).pushforward (f_h c h) (hf_meas c h))
                (Q_next (cRem c h)) := by
              simp [R, hsh, hle]
            refine transcriptCopies_le_of_eq hR ?_
            rintro ⟨a, τ'⟩
            change P.batchSize t h + AdaptiveBatchProtocol.transcriptCopies (P := Q_next (cRem c h) a) τ' ≤ c.val
            have h2 := hQ_copies (cRem c h) a τ'
            dsimp only [cRem] at h2
            omega
          · have hR : R c h = .halt P.defaultOut := by simp [R, hsh, hle]
            exact transcriptCopies_le_of_eq hR fun _ => by simp [AdaptiveBatchProtocol.transcriptCopies]
      let p_vec (c : Fin (m + 1)) (h : Hist P.Ω t) (i : ι) : ℝ :=
        @probEvent _ _ ((R c h).transcriptLaw (S i))
          (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _)
      have hp_vec_eq : ∀ (c : Fin (m + 1)) (h : Hist P.Ω t) (i : ι),
          p_vec c h i =
            if P.shouldHalt t h then (if P.haltOut t h ∈ E i then 1 else 0)
            else if P.batchSize t h ≤ c.val then
              ∑ a : Fin (N_next (cRem c h)),
                ((P.stepKernel (S i) t h) (f_h c h ⁻¹' {a})).toReal *
                  @probEvent _ _ ((Q_next (cRem c h) a).transcriptLaw (S i))
                    (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _)
            else (if P.defaultOut ∈ E i then 1 else 0) := by
        intro c h i
        dsimp only [p_vec]
        by_cases hsh : P.shouldHalt t h = true
        · have hR : R c h = .halt (P.haltOut t h) := by simp [R, hsh]
          rw [probEvent_eq_of_eq hR, probEvent_halt]
          simp only [hsh, ↓reduceIte]
        · by_cases hle : P.batchSize t h ≤ c.val
          · have hR : R c h = .step (P.batchSize t h) (P.batchSize_le t h) (N_next (cRem c h))
                (hN_next (cRem c h)) ((P.povm t h).pushforward (f_h c h) (hf_meas c h))
                (Q_next (cRem c h)) := by
              simp [R, hsh, hle]
            rw [probEvent_eq_of_eq hR]
            simp only [hsh, Bool.false_eq_true, hle, ↓reduceIte]
            rw [probEvent_eq_expect, probExpect, AdaptiveBatchProtocol.sum_transcript_step]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hstep_prob :
                (((P.povm t h).pushforward (f_h c h) (hf_meas c h)).measure
                  (S i (P.batchSize t h) (P.batchSize_le t h)) a : ℝ) =
                ((P.stepKernel (S i) t h) (f_h c h ⁻¹' {a})).toReal := by
              have hof := (P.povm t h).pushforward_measure_apply (f_h c h) (hf_meas c h)
                (S i (P.batchSize t h) (P.batchSize_le t h)) a
              have := congrArg ENNReal.toReal hof
              rw [ENNReal.toReal_ofReal (prob_nonneg _ _)] at this
              exact this
            have hinner :
                ∑ τ' : AdaptiveBatchProtocol.Transcript (Q_next (cRem c h) a),
                  ((((P.povm t h).pushforward (f_h c h) (hf_meas c h)).measure
                      (S i (P.batchSize t h) (P.batchSize_le t h)) a : ℝ) *
                    ((Q_next (cRem c h) a).transcriptLaw (S i) τ' : ℝ)) *
                    (if AdaptiveBatchProtocol.transcriptOut τ' ∈ E i then (1 : ℝ) else 0) =
                (((P.povm t h).pushforward (f_h c h) (hf_meas c h)).measure
                    (S i (P.batchSize t h) (P.batchSize_le t h)) a : ℝ) *
                  @probEvent _ _ ((Q_next (cRem c h) a).transcriptLaw (S i))
                    (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) := by
              rw [probEvent_eq_expect, probExpect, Finset.mul_sum]
              refine Finset.sum_congr rfl fun τ' _ => by ring
            rw [← hstep_prob]
            exact hinner
          · have hR : R c h = .halt P.defaultOut := by simp [R, hsh, hle]
            rw [probEvent_eq_of_eq hR, probEvent_halt]
            simp only [hsh, Bool.false_eq_true, hle, ↓reduceIte]
      have hR_err : ∀ (c : Fin (m + 1)) (h : Hist P.Ω t) (i : ι),
          |p_vec c h i - (P.remEventProbBounded (S i) (E i) (rem + 1) t c.val h).toReal| ≤
            (rem : ℝ) * δ_step := by
        intro c h i
        rw [hp_vec_eq c h i]
        simp only [remEventProbBounded]
        by_cases hsh : P.shouldHalt t h = true
        · simp only [hsh, ↓reduceIte]
          have h1 : (if P.haltOut t h ∈ E i then (1 : ENNReal) else 0).toReal =
              if P.haltOut t h ∈ E i then (1 : ℝ) else 0 := by
            by_cases hm : P.haltOut t h ∈ E i <;> simp [hm]
          rw [h1, sub_self, abs_zero]; positivity
        · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
          by_cases hle : P.batchSize t h ≤ c.val
          · simp only [hle, ↓reduceIte]
            let μ := P.stepKernel (S i) t h
            have hsum_int :
                ∑ a : Fin (N_next (cRem c h)), (μ (f_h c h ⁻¹' {a})).toReal *
                  @probEvent _ _ ((Q_next (cRem c h) a).transcriptLaw (S i))
                    (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) =
                ∫ ω, @probEvent _ _ ((Q_next (cRem c h) (f_h c h ω)).transcriptLaw (S i))
                    (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) ∂μ := by
              let val (a : Fin (N_next (cRem c h))) : ℝ :=
                @probEvent _ _ ((Q_next (cRem c h) a).transcriptLaw (S i))
                  (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _)
              have hpt_sum : ∀ ω : P.Ω t,
                  val (f_h c h ω) = ∑ a : Fin (N_next (cRem c h)),
                    (f_h c h ⁻¹' {a}).indicator (fun _ => val a) ω := fun ω => by
                rw [Finset.sum_eq_single (f_h c h ω)]
                · simp
                · intro a _ ha
                  have hnot : ω ∉ f_h c h ⁻¹' {a} := by simp [ha.symm]
                  exact Set.indicator_of_notMem hnot _
                · simp
              change ∑ a, (μ (f_h c h ⁻¹' {a})).toReal * val a = ∫ ω, val (f_h c h ω) ∂μ
              simp_rw [hpt_sum]
              rw [integral_finsetSum _ fun a _ =>
                (integrable_const (val a)).indicator (hf_meas c h (MeasurableSet.singleton a))]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [integral_indicator_const _ (hf_meas c h (MeasurableSet.singleton a)), smul_eq_mul]; rfl
            rw [hsum_int]
            have hrem_int :
                (∫⁻ ω, P.remEventProbBounded (S i) (E i) rem (t + 1) (c.val - P.batchSize t h)
                  (extendHist t h ω) ∂μ).toReal =
                ∫ ω, (P.remEventProbBounded (S i) (E i) rem (t + 1) (c.val - P.batchSize t h)
                  (extendHist t h ω)).toReal ∂μ := by
              have hmeas_g : Measurable (fun ω : P.Ω t =>
                  P.remEventProbBounded (S i) (E i) rem (t + 1) (c.val - P.batchSize t h) (extendHist t h ω)) :=
                (P.measurable_remEventProbBounded (S i) (hE i) rem (t + 1) _).comp
                  ((measurable_extendHist t).comp (measurable_const.prodMk measurable_id))
              exact (integral_toReal hmeas_g.aemeasurable
                (Filter.Eventually.of_forall fun ω =>
                  lt_of_le_of_lt (P.remEventProbBounded_le_one _ _ _ _ _ _) ENNReal.one_lt_top)).symm
            rw [hrem_int]
            have hint1 : Integrable (fun ω : P.Ω t =>
                @probEvent _ _ ((Q_next (cRem c h) (f_h c h ω)).transcriptLaw (S i))
                  (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _)) μ :=
              Integrable.of_bound
                (((Measurable.of_discrete (f := fun a : Fin (N_next (cRem c h)) =>
                    @probEvent _ _ ((Q_next (cRem c h) a).transcriptLaw (S i))
                      (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _))).comp
                  (hf_meas c h)).aestronglyMeasurable) 1
                (Filter.Eventually.of_forall fun ω => by
                  rw [Real.norm_of_nonneg (probEvent_nonneg _ _)]; exact probEvent_le_one _ _)
            have hint2 : Integrable (fun ω : P.Ω t =>
                (P.remEventProbBounded (S i) (E i) rem (t + 1) (c.val - P.batchSize t h)
                  (extendHist t h ω)).toReal) μ := by
              have hmeas_g : Measurable (fun ω : P.Ω t =>
                  (P.remEventProbBounded (S i) (E i) rem (t + 1) (c.val - P.batchSize t h)
                    (extendHist t h ω)).toReal) :=
                ENNReal.measurable_toReal.comp ((P.measurable_remEventProbBounded (S i) (hE i) rem (t + 1) _).comp
                  ((measurable_extendHist t).comp (measurable_const.prodMk measurable_id)))
              exact Integrable.of_bound hmeas_g.aestronglyMeasurable 1
                (Filter.Eventually.of_forall fun ω => by
                  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
                  calc _ ≤ (1 : ENNReal).toReal :=
                        ENNReal.toReal_mono ENNReal.one_ne_top (P.remEventProbBounded_le_one _ _ _ _ _ _)
                    _ = 1 := ENNReal.toReal_one)
            rw [← integral_sub hint1 hint2]
            calc |∫ ω, _ ∂μ|
                ≤ ∫ ω, |@probEvent _ _ ((Q_next (cRem c h) (f_h c h ω)).transcriptLaw (S i))
                      (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) -
                    (P.remEventProbBounded (S i) (E i) rem (t + 1) (c.val - P.batchSize t h)
                      (extendHist t h ω)).toReal| ∂μ := abs_integral_le_integral_abs
              _ ≤ ∫ _, ((rem : ℝ) * δ_step) ∂μ :=
                  integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                    (integrable_const _) (Filter.Eventually.of_forall fun ω => hQ_ih (cRem c h) (extendHist t h ω) i)
              _ = (rem : ℝ) * δ_step := by simp [μ]
          · simp only [hle, ↓reduceIte]
            have h1 : (if P.defaultOut ∈ E i then (1 : ENNReal) else 0).toReal =
                if P.defaultOut ∈ E i then (1 : ℝ) else 0 := by
              by_cases hm : P.defaultOut ∈ E i <;> simp [hm]
            rw [h1, sub_self, abs_zero]; positivity
      have hp_meas : ∀ (c : Fin (m + 1)) (i : ι), Measurable (fun h : Hist P.Ω t => p_vec c h i) := by
        intro c i
        have hrew : (fun h : Hist P.Ω t => p_vec c h i) = fun h =>
            if P.shouldHalt t h then (if P.haltOut t h ∈ E i then (1 : ℝ) else 0)
            else if P.batchSize t h ≤ c.val then
              ∑ k : Fin (B + 1),
                if P.batchSize t h = k.val then
                  ∑ a : Fin (N_next ⟨c.val - k.val, by omega⟩),
                    (∫⁻ ω, (if idx_next ⟨c.val - k.val, by omega⟩ (extendHist t h ω) = a then (1 : ENNReal) else 0)
                      ∂(P.stepKernel (S i) t h)).toReal *
                      @probEvent _ _ ((Q_next ⟨c.val - k.val, by omega⟩ a).transcriptLaw (S i))
                        (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _)
                else 0
            else (if P.defaultOut ∈ E i then 1 else 0) := by
          funext h
          rw [hp_vec_eq c h i]
          by_cases hsh : P.shouldHalt t h = true
          · simp only [hsh, ↓reduceIte]
          · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
            by_cases hle : P.batchSize t h ≤ c.val
            · simp only [hle, ↓reduceIte]
              let k₀ : Fin (B + 1) := ⟨P.batchSize t h, Nat.lt_succ_of_le (P.batchSize_le t h)⟩
              rw [Finset.sum_eq_single k₀]
              · simp only [k₀, ↓reduceIte]
                refine Finset.sum_congr rfl fun a _ => ?_
                congr 2
                rw [← lintegral_indicator_one (hf_meas c h (MeasurableSet.singleton a))]
                refine lintegral_congr fun ω => ?_
                by_cases hω : idx_next (cRem c h) (extendHist t h ω) = a <;> simp [f_h, cRem, hω]
              · intro k _ hk
                have hne : P.batchSize t h ≠ k.val := fun heq => hk (Fin.ext heq.symm)
                simp [hne]
              · simp
            · simp only [hle, ↓reduceIte]
        rw [hrew]
        refine Measurable.ite ((P.measurable_shouldHalt t) (MeasurableSet.singleton true))
          (Measurable.ite ((P.measurable_haltOut t) (hE i)) measurable_const measurable_const)
          (Measurable.ite ((P.measurable_batchSize t) (MeasurableSet.of_discrete (s := {k : ℕ | k ≤ c.val})))
            (Finset.measurable_sum Finset.univ fun k _ =>
              Measurable.ite ((P.measurable_batchSize t) (MeasurableSet.singleton k.val))
                (Finset.measurable_sum Finset.univ fun a _ =>
                  (ENNReal.measurable_toReal.comp
                    (Measurable.lintegral_kernel_prod_right
                      (f := fun h ω => if idx_next ⟨c.val - k.val, by omega⟩ (extendHist t h ω) = a then (1 : ENNReal) else 0)
                      (Measurable.ite
                        (((hidx_meas ⟨c.val - k.val, by omega⟩).comp (measurable_extendHist t))
                          (MeasurableSet.singleton a))
                        measurable_const measurable_const))).mul measurable_const)
                measurable_const)
            measurable_const)
      let gridOf (c : Fin (m + 1)) (h : Hist P.Ω t) : G :=
        fun i => ⟨min K_p (Nat.floor (p_vec c h i / δ_step)), Nat.lt_succ_of_le (min_le_left _ _)⟩
      have hgrid_meas : ∀ c, Measurable (gridOf c) := fun c =>
        measurable_pi_iff.mpr fun i =>
          (Measurable.of_discrete (f := fun n : ℕ =>
            (⟨min K_p n, Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (K_p + 1)))).comp
            (measurable_natFloor.comp ((hp_meas c i).div_const δ_step))
      let Q_cell (c : Fin (m + 1)) (g : G) : AdaptiveBatchProtocol d Out B :=
        if hex : ∃ h : Hist P.Ω t, gridOf c h = g then R c (Classical.choose hex) else .halt P.defaultOut
      refine ⟨fun _ => Fintype.card G, fun _ => hcard,
        fun c a => Q_cell c (eG.symm a),
        fun c h => eG (gridOf c h),
        fun c => Measurable.of_discrete.comp (hgrid_meas c), ?_, ?_⟩
      · intro c a
        by_cases hex : ∃ h : Hist P.Ω t, gridOf c h = eG.symm a
        · have hQa : Q_cell c (eG.symm a) = R c (Classical.choose hex) := by simp [Q_cell, hex]
          exact transcriptCopies_le_of_eq hQa (hR_copies c _)
        · have hQa : Q_cell c (eG.symm a) = .halt P.defaultOut := by simp [Q_cell, hex]
          exact transcriptCopies_le_of_eq hQa fun _ => by simp [AdaptiveBatchProtocol.transcriptCopies]
      · intro c h i
        have hex : ∃ h' : Hist P.Ω t, gridOf c h' = gridOf c h := ⟨h, rfl⟩
        let h' := Classical.choose hex
        have hgrid_eq : gridOf c h' = gridOf c h := Classical.choose_spec hex
        have hQ_eq : Q_cell c (eG.symm (eG (gridOf c h))) = R c h' := by
          simp only [eG.symm_apply_apply, Q_cell, hex, ↓reduceDIte, h']
        dsimp only
        rw [probEvent_eq_of_eq hQ_eq]
        have hp_q : min K_p (Nat.floor (p_vec c h' i / δ_step)) =
            min K_p (Nat.floor (p_vec c h i / δ_step)) :=
          congrArg Fin.val (congrFun hgrid_eq i)
        have hKp_bd : ∀ u : Hist P.Ω t, p_vec c u i ≤ (K_p : ℝ) * δ_step := fun u => by
          have h1 : p_vec c u i ≤ 1 := probEvent_le_one _ _
          have h2 : 1 / δ_step ≤ (K_p : ℝ) := Nat.le_ceil _
          exact h1.trans ((div_le_iff₀ hδ).mp h2)
        have hp_diff : |p_vec c h' i - p_vec c h i| ≤ δ_step :=
          abs_sub_le_of_quant_eq hδ (probEvent_nonneg _ _) (probEvent_nonneg _ _)
            (hKp_bd h') (hKp_bd h) hp_q
        have herr := hR_err c h i
        change |p_vec c h' i - (P.remEventProbBounded (S i) (E i) (rem + 1) t c.val h).toReal| ≤ _
        have htri := abs_sub_le (p_vec c h' i) (p_vec c h i)
          (P.remEventProbBounded (S i) (E i) (rem + 1) t c.val h).toReal
        push_cast; linarith

/-- **HARD COPY-CAP MEASURABLE-TO-FINITE TRANSFER THEOREM (for Lemma I.3 / `lem_sym_transfer`):**
    If `P : MeasurableAdaptiveProtocol d Out B` satisfies `∀ ω, P.totalCopies ω ≤ m` and terminates
    almost surely on every supply `S i`, then for any `η > 0` there is a FINITE
    `P_fin : AdaptiveBatchProtocol d Out B` with `∀ τ, P_fin.transcriptCopies τ ≤ m` matching
    `P.eventProb (S i) (E i)` within `η` for all `i : ι`! -/
theorem measurable_to_finite_transfer_bounded (P : MeasurableAdaptiveProtocol d Out B)
    {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (S : ι → AdaptiveBatchProtocol.BatchSupply d B)
    (E : ι → Set Out) (hE : ∀ i, MeasurableSet (E i))
    (hterm : ∀ i, P.terminatesAS (S i))
    (hcap : ∀ ω : Path P.Ω, P.totalCopies ω ≤ (m : ENNReal))
    {η : ℝ} (hη : 0 < η) :
    ∃ P_fin : AdaptiveBatchProtocol d Out B,
      (∀ τ : AdaptiveBatchProtocol.Transcript P_fin,
        AdaptiveBatchProtocol.transcriptCopies τ ≤ m) ∧
      ∀ i : ι,
        |@probEvent _ _ (P_fin.transcriptLaw (S i))
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) -
          P.eventProb (S i) (E i)| ≤ η := by
  classical
  have hT_each : ∀ i : ι, ∃ T : ℕ,
      (P.pathMeasure (S i) {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))}).toReal ≤ η / 2 := by
    intro i
    have hsup : ⨆ T : ℕ, P.pathMeasure (S i) {ω | P.stoppingTime ω ≤ (T : ℕ∞)} = 1 := by
      have hmono : Monotone (fun T : ℕ => ({ω : Path P.Ω | P.stoppingTime ω ≤ (T : ℕ∞)} : Set (Path P.Ω))) :=
        fun _ _ hT _ h => Set.mem_ofPred.mpr (le_trans (Set.mem_ofPred.mp h) (Nat.cast_le.mpr hT))
      rw [← hmono.measure_iUnion, ← P.haltSet_eq_iUnion]
      exact hterm i
    have hlt : ENNReal.ofReal (1 - η / 2) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
    rw [← hsup, lt_iSup_iff] at hlt
    rcases hlt with ⟨T, hT⟩
    refine ⟨T, ?_⟩
    have hcompl :
        P.pathMeasure (S i) {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))} +
          P.pathMeasure (S i) {ω | P.stoppingTime ω ≤ (T : ℕ∞)} = 1 := by
      have := measure_add_measure_compl (P.measurableSet_halt_le T) (μ := P.pathMeasure (S i))
      rw [measure_univ] at this
      rwa [add_comm] at this
    have hsum :
        (P.pathMeasure (S i) {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))}).toReal +
          (P.pathMeasure (S i) {ω | P.stoppingTime ω ≤ (T : ℕ∞)}).toReal = 1 := by
      have := congrArg ENNReal.toReal hcompl
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
      exact this
    have hge : 1 - η / 2 ≤ (P.pathMeasure (S i) {ω | P.stoppingTime ω ≤ (T : ℕ∞)}).toReal := by
      by_cases h1 : 1 - η / 2 ≤ 0
      · exact h1.trans ENNReal.toReal_nonneg
      · push Not at h1
        have := ENNReal.toReal_mono (measure_ne_top _ _) hT.le
        rwa [ENNReal.toReal_ofReal h1.le] at this
    linarith
  choose T_i hT_i using hT_each
  let T : ℕ := Finset.univ.sup T_i
  have hT_all : ∀ i : ι,
      (P.pathMeasure (S i) {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))}).toReal ≤ η / 2 := by
    intro i
    have hle : T_i i ≤ T := Finset.le_sup (f := T_i) (Finset.mem_univ i)
    have hsub : {ω : Path P.Ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))} ⊆
        {ω : Path P.Ω | ¬ (P.stoppingTime ω ≤ (T_i i : ℕ∞))} :=
      fun ω h h1 => h (le_trans h1 (Nat.cast_le.mpr hle))
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans (hT_i i)
  let δ_step : ℝ := η / (2 * ((T : ℝ) + 1))
  have hδ : 0 < δ_step := by positivity
  rcases P.finite_catalog_approx_bounded S E hE hδ m T 0 with ⟨N, hN, Q, idx, _, hQ_cap, hQ⟩
  let cm : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  refine ⟨Q cm (idx cm (rootHist P.Ω)), hQ_cap cm _, fun i => ?_⟩
  have hbd_eq : P.remEventProbBounded (S i) (E i) T 0 m (rootHist P.Ω) =
      P.remEventProb (S i) (E i) T 0 (rootHist P.Ω) := by
    refine P.remEventProbBounded_eq_remEventProb_of_le (S i) (hE i) T 0 m (rootHist P.Ω) ?_ ?_
    · intro ω _ _
      have h1 : (P.copiesBefore T ω : ENNReal) ≤ P.totalCopies ω := by
        rw [P.totalCopies_eq_iSup_copiesBefore]
        exact le_iSup (fun T' : ℕ => (P.copiesBefore T' ω : ENNReal)) T
      have h2 : P.copiesBefore T ω ≤ m := Nat.cast_le.mp (h1.trans (hcap ω))
      simpa [Nat.zero_add, Nat.Ico_zero_eq_range, copiesBefore] using h2
    · intro s hs; exact absurd hs (Nat.not_lt_zero s)
  have hp := hQ cm (rootHist P.Ω) i
  dsimp only [cm] at hp
  rw [hbd_eq] at hp
  have hTδ : (T : ℝ) * δ_step ≤ η / 2 := by
    dsimp only [δ_step]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have htail := P.remEventProb_zero_sub_le (S i) (hE i) (hterm i) T
  have htri := abs_sub_le
    (@probEvent _ _ ((Q cm (idx cm (rootHist P.Ω))).transcriptLaw (S i))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _))
    (P.remEventProb (S i) (E i) T 0 (rootHist P.Ω)).toReal
    (P.eventProb (S i) (E i))
  linarith [htri, hp, htail, hT_all i, hTδ]

end MeasurableAdaptiveProtocol

/-! ### 3-Run Amplification on Finite `AdaptiveBatchProtocol` (for `δ = 1/3` / `2/3` Thresholds) -/

/-- Sequential monadic bind of finite `AdaptiveBatchProtocol`s (preserves batch cap `B`). -/
def bindProtocol {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    AdaptiveBatchProtocol d Out₁ B → (Out₁ → AdaptiveBatchProtocol d Out₂ B) →
    AdaptiveBatchProtocol d Out₂ B
  | .halt y, cont => cont y
  | .step k hk m hm Λ next, cont => .step k hk m hm Λ (fun y => bindProtocol (next y) cont)

/-- Run a finite protocol `P` independently 3 times and combine `(y₁, y₂, y₃) ↦ comb y₁ y₂ y₃`. -/
def repeatThreeProtocol {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (comb : Out → Out → Out → Out) :
    AdaptiveBatchProtocol d Out B :=
  bindProtocol P fun y₁ =>
    bindProtocol P fun y₂ =>
      bindProtocol P fun y₃ => .halt (comb y₁ y₂ y₃)

lemma bindProtocol_equiv {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out₁ B) (cont : Out₁ → AdaptiveBatchProtocol d Out₂ B) :
    ∃ e : AdaptiveBatchProtocol.Transcript (bindProtocol P cont) ≃
        Σ τ₁ : AdaptiveBatchProtocol.Transcript P,
          AdaptiveBatchProtocol.Transcript (cont (AdaptiveBatchProtocol.transcriptOut τ₁)),
      (∀ τ, AdaptiveBatchProtocol.transcriptCopies τ =
        AdaptiveBatchProtocol.transcriptCopies (e τ).1 +
        AdaptiveBatchProtocol.transcriptCopies (e τ).2) ∧
      (∀ τ, AdaptiveBatchProtocol.transcriptOut τ =
        AdaptiveBatchProtocol.transcriptOut (e τ).2) ∧
      (∀ S τ, ((bindProtocol P cont).transcriptLaw S τ : ℝ) =
        (P.transcriptLaw S (e τ).1 : ℝ) *
        ((cont (AdaptiveBatchProtocol.transcriptOut (e τ).1)).transcriptLaw S (e τ).2 : ℝ)) := by
  induction P with
  | halt y =>
      let e0 : AdaptiveBatchProtocol.Transcript (bindProtocol (.halt y) cont) ≃
          (Σ τ₁ : AdaptiveBatchProtocol.Transcript (.halt y : AdaptiveBatchProtocol d Out₁ B),
            AdaptiveBatchProtocol.Transcript (cont (AdaptiveBatchProtocol.transcriptOut τ₁))) :=
        { toFun := fun τ => ⟨PUnit.unit, τ⟩
          invFun := fun p => p.2
          left_inv := fun _ => rfl
          right_inv := fun ⟨PUnit.unit, _⟩ => rfl }
      refine ⟨e0,
        fun τ => by
          change AdaptiveBatchProtocol.transcriptCopies τ =
            0 + AdaptiveBatchProtocol.transcriptCopies τ
          simp,
        fun _ => rfl,
        fun S τ => by
          change ((cont y).transcriptLaw S τ : ℝ) =
            (ProbDistribution.constant PUnit.unit PUnit.unit : ℝ) *
              ((cont y).transcriptLaw S τ : ℝ)
          simp [ProbDistribution.constant]⟩
  | step k hk m hm Λ next ih =>
      choose e hcp hout hlaw using ih
      let e_tot :
          (Σ y : Fin m, AdaptiveBatchProtocol.Transcript (bindProtocol (next y) cont)) ≃
          (Σ p : (Σ y : Fin m, AdaptiveBatchProtocol.Transcript (next y)),
            AdaptiveBatchProtocol.Transcript (cont (AdaptiveBatchProtocol.transcriptOut p.2))) :=
        { toFun := fun ⟨y, τ⟩ => ⟨⟨y, (e y τ).1⟩, (e y τ).2⟩
          invFun := fun ⟨⟨y, τ₁⟩, τ₂⟩ => ⟨y, (e y).symm ⟨τ₁, τ₂⟩⟩
          left_inv := fun ⟨y, τ⟩ => by simp
          right_inv := fun ⟨⟨y, τ₁⟩, τ₂⟩ => by
            dsimp only
            rw [(e y).apply_symm_apply] }
      refine ⟨e_tot, ?_, ?_, ?_⟩
      · rintro ⟨y, τ⟩
        change k + AdaptiveBatchProtocol.transcriptCopies τ =
          (k + AdaptiveBatchProtocol.transcriptCopies (e y τ).1) +
            AdaptiveBatchProtocol.transcriptCopies (e y τ).2
        rw [hcp y τ, add_assoc]
      · rintro ⟨y, τ⟩; exact hout y τ
      · intro S ⟨y, τ⟩
        change (Λ.measure (S k hk) y : ℝ) * ((bindProtocol (next y) cont).transcriptLaw S τ : ℝ) =
          ((Λ.measure (S k hk) y : ℝ) * ((next y).transcriptLaw S (e y τ).1 : ℝ)) *
            ((cont (AdaptiveBatchProtocol.transcriptOut (e y τ).1)).transcriptLaw S (e y τ).2 : ℝ)
        rw [hlaw y S τ, mul_assoc]

lemma bindProtocol_expectedCopies_const {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out₁ B) (Q : AdaptiveBatchProtocol d Out₂ B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) :
    (bindProtocol P (fun _ => Q)).expectedCopiesSupply S =
      P.expectedCopiesSupply S + Q.expectedCopiesSupply S := by
  rcases bindProtocol_equiv P (fun _ => Q) with ⟨e, hcp, _, hlaw⟩
  unfold AdaptiveBatchProtocol.expectedCopiesSupply probExpect
  have hrew :
      ∑ τ : AdaptiveBatchProtocol.Transcript (bindProtocol P fun _ => Q),
        ((bindProtocol P fun _ => Q).transcriptLaw S τ : ℝ) *
          (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) =
      ∑ p : (Σ _ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.Transcript Q),
        ((P.transcriptLaw S p.1 : ℝ) * (Q.transcriptLaw S p.2 : ℝ)) *
          ((AdaptiveBatchProtocol.transcriptCopies p.1 : ℝ) +
            (AdaptiveBatchProtocol.transcriptCopies p.2 : ℝ)) := by
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hlaw S (e.symm p), hcp (e.symm p), e.apply_symm_apply, Nat.cast_add]
  rw [hrew, Fintype.sum_sigma]
  have hsplit : ∀ τ₁ : AdaptiveBatchProtocol.Transcript P,
      ∑ τ₂ : AdaptiveBatchProtocol.Transcript Q,
        ((P.transcriptLaw S τ₁ : ℝ) * (Q.transcriptLaw S τ₂ : ℝ)) *
          ((AdaptiveBatchProtocol.transcriptCopies τ₁ : ℝ) +
            (AdaptiveBatchProtocol.transcriptCopies τ₂ : ℝ)) =
      (P.transcriptLaw S τ₁ : ℝ) * (AdaptiveBatchProtocol.transcriptCopies τ₁ : ℝ) +
      (P.transcriptLaw S τ₁ : ℝ) *
        ∑ τ₂ : AdaptiveBatchProtocol.Transcript Q,
          (Q.transcriptLaw S τ₂ : ℝ) * (AdaptiveBatchProtocol.transcriptCopies τ₂ : ℝ) := by
    intro τ₁
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · have : ∑ τ₂ : AdaptiveBatchProtocol.Transcript Q,
          (P.transcriptLaw S τ₁ : ℝ) * (Q.transcriptLaw S τ₂ : ℝ) *
            (AdaptiveBatchProtocol.transcriptCopies τ₁ : ℝ) =
          (P.transcriptLaw S τ₁ : ℝ) * (AdaptiveBatchProtocol.transcriptCopies τ₁ : ℝ) *
            ∑ τ₂ : AdaptiveBatchProtocol.Transcript Q, (Q.transcriptLaw S τ₂ : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [this, (Q.transcriptLaw S).normalized, mul_one]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, (P.transcriptLaw S).normalized, one_mul]

lemma repeatThreeProtocol_expectedCopies {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (comb : Out → Out → Out → Out)
    (S : AdaptiveBatchProtocol.BatchSupply d B) :
    (repeatThreeProtocol P comb).expectedCopiesSupply S = 3 * P.expectedCopiesSupply S := by
  -- Proof via two applications of `bindProtocol_equiv` directly.
  have h1 : ∀ (y₁ y₂ : Out),
      (bindProtocol P fun y₃ => AdaptiveBatchProtocol.halt (comb y₁ y₂ y₃)).expectedCopiesSupply S =
        P.expectedCopiesSupply S := by
    intro y₁ y₂
    rcases bindProtocol_equiv P (fun y₃ => .halt (comb y₁ y₂ y₃)) with ⟨e, hcp, _, hlaw⟩
    unfold AdaptiveBatchProtocol.expectedCopiesSupply probExpect
    rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun τ₁ _ => ?_
    change ∑ u : PUnit,
        ((bindProtocol P fun y₃ => AdaptiveBatchProtocol.halt (comb y₁ y₂ y₃)).transcriptLaw S
            (e.symm ⟨τ₁, u⟩) : ℝ) *
          (AdaptiveBatchProtocol.transcriptCopies (e.symm ⟨τ₁, u⟩) : ℝ) = _
    rw [Fintype.sum_unique]
    rw [hlaw S _, hcp _, e.apply_symm_apply]
    have h1 := MeasurableAdaptiveProtocol.transcriptLaw_halt_eq_one
      (comb y₁ y₂ (AdaptiveBatchProtocol.transcriptOut τ₁)) S PUnit.unit
    change ((P.transcriptLaw S τ₁ : ℝ) *
        (((AdaptiveBatchProtocol.halt (comb y₁ y₂ (AdaptiveBatchProtocol.transcriptOut τ₁)) :
            AdaptiveBatchProtocol d Out B).transcriptLaw S) PUnit.unit : ℝ)) *
      ((AdaptiveBatchProtocol.transcriptCopies τ₁ + 0 : ℕ) : ℝ) = _
    rw [h1, mul_one, add_zero]
  have h2 : ∀ (y₁ : Out),
      (bindProtocol P fun y₂ => bindProtocol P fun y₃ =>
          AdaptiveBatchProtocol.halt (comb y₁ y₂ y₃)).expectedCopiesSupply S =
        2 * P.expectedCopiesSupply S := by
    intro y₁
    rcases bindProtocol_equiv P (fun y₂ => bindProtocol P fun y₃ =>
      AdaptiveBatchProtocol.halt (comb y₁ y₂ y₃)) with ⟨e, hcp, _, hlaw⟩
    unfold AdaptiveBatchProtocol.expectedCopiesSupply probExpect
    rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma]
    have hinner : ∀ τ₁ : AdaptiveBatchProtocol.Transcript P,
        ∑ τ₂ : AdaptiveBatchProtocol.Transcript (bindProtocol P fun y₃ =>
            AdaptiveBatchProtocol.halt (comb y₁ (AdaptiveBatchProtocol.transcriptOut τ₁) y₃)),
          ((bindProtocol P fun y₂ => bindProtocol P fun y₃ =>
              AdaptiveBatchProtocol.halt (comb y₁ y₂ y₃)).transcriptLaw S (e.symm ⟨τ₁, τ₂⟩) : ℝ) *
            (AdaptiveBatchProtocol.transcriptCopies (e.symm ⟨τ₁, τ₂⟩) : ℝ) =
        (P.transcriptLaw S τ₁ : ℝ) * (AdaptiveBatchProtocol.transcriptCopies τ₁ : ℝ) +
          (P.transcriptLaw S τ₁ : ℝ) * P.expectedCopiesSupply S := by
      intro τ₁
      have hterm : ∀ τ₂,
          ((bindProtocol P fun y₂ => bindProtocol P fun y₃ =>
              AdaptiveBatchProtocol.halt (comb y₁ y₂ y₃)).transcriptLaw S (e.symm ⟨τ₁, τ₂⟩) : ℝ) *
            (AdaptiveBatchProtocol.transcriptCopies (e.symm ⟨τ₁, τ₂⟩) : ℝ) =
          (P.transcriptLaw S τ₁ : ℝ) *
            ((bindProtocol P fun y₃ => AdaptiveBatchProtocol.halt (comb y₁ (AdaptiveBatchProtocol.transcriptOut τ₁) y₃)).transcriptLaw S τ₂ : ℝ) *
            (AdaptiveBatchProtocol.transcriptCopies τ₁ : ℝ) +
          (P.transcriptLaw S τ₁ : ℝ) *
            (((bindProtocol P fun y₃ => AdaptiveBatchProtocol.halt (comb y₁ (AdaptiveBatchProtocol.transcriptOut τ₁) y₃)).transcriptLaw S τ₂ : ℝ) *
              (AdaptiveBatchProtocol.transcriptCopies τ₂ : ℝ)) := by
        intro τ₂
        rw [hlaw S _, hcp _, e.apply_symm_apply, Nat.cast_add]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · have : ∑ τ₂, (P.transcriptLaw S τ₁ : ℝ) *
            ((bindProtocol P fun y₃ => AdaptiveBatchProtocol.halt (comb y₁ (AdaptiveBatchProtocol.transcriptOut τ₁) y₃)).transcriptLaw S τ₂ : ℝ) *
            (AdaptiveBatchProtocol.transcriptCopies τ₁ : ℝ) =
          (P.transcriptLaw S τ₁ : ℝ) * (AdaptiveBatchProtocol.transcriptCopies τ₁ : ℝ) *
            ∑ τ₂, ((bindProtocol P fun y₃ => AdaptiveBatchProtocol.halt (comb y₁ (AdaptiveBatchProtocol.transcriptOut τ₁) y₃)).transcriptLaw S τ₂ : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [this, ProbDistribution.normalized, mul_one]
      · rw [← Finset.mul_sum]
        congr 1
        exact h1 y₁ (AdaptiveBatchProtocol.transcriptOut τ₁)
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, (P.transcriptLaw S).normalized, one_mul]
    unfold AdaptiveBatchProtocol.expectedCopiesSupply probExpect
    ring
  unfold repeatThreeProtocol
  rcases bindProtocol_equiv P (fun y₁ => bindProtocol P fun y₂ => bindProtocol P fun y₃ =>
    AdaptiveBatchProtocol.halt (comb y₁ y₂ y₃)) with ⟨e, hcp, _, hlaw⟩
  unfold AdaptiveBatchProtocol.expectedCopiesSupply probExpect
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma]
  have hinner : ∀ τ₁ : AdaptiveBatchProtocol.Transcript P,
      ∑ τ₂ : AdaptiveBatchProtocol.Transcript (bindProtocol P fun y₂ => bindProtocol P fun y₃ =>
          AdaptiveBatchProtocol.halt (comb (AdaptiveBatchProtocol.transcriptOut τ₁) y₂ y₃)),
        ((bindProtocol P fun y₁ => bindProtocol P fun y₂ => bindProtocol P fun y₃ =>
            AdaptiveBatchProtocol.halt (comb y₁ y₂ y₃)).transcriptLaw S (e.symm ⟨τ₁, τ₂⟩) : ℝ) *
          (AdaptiveBatchProtocol.transcriptCopies (e.symm ⟨τ₁, τ₂⟩) : ℝ) =
      (P.transcriptLaw S τ₁ : ℝ) * (AdaptiveBatchProtocol.transcriptCopies τ₁ : ℝ) +
        (P.transcriptLaw S τ₁ : ℝ) * (2 * P.expectedCopiesSupply S) := by
    intro τ₁
    have hterm : ∀ τ₂,
        ((bindProtocol P fun y₁ => bindProtocol P fun y₂ => bindProtocol P fun y₃ =>
            AdaptiveBatchProtocol.halt (comb y₁ y₂ y₃)).transcriptLaw S (e.symm ⟨τ₁, τ₂⟩) : ℝ) *
          (AdaptiveBatchProtocol.transcriptCopies (e.symm ⟨τ₁, τ₂⟩) : ℝ) =
        (P.transcriptLaw S τ₁ : ℝ) *
          ((bindProtocol P fun y₂ => bindProtocol P fun y₃ =>
            AdaptiveBatchProtocol.halt (comb (AdaptiveBatchProtocol.transcriptOut τ₁) y₂ y₃)).transcriptLaw S τ₂ : ℝ) *
          (AdaptiveBatchProtocol.transcriptCopies τ₁ : ℝ) +
        (P.transcriptLaw S τ₁ : ℝ) *
          (((bindProtocol P fun y₂ => bindProtocol P fun y₃ =>
            AdaptiveBatchProtocol.halt (comb (AdaptiveBatchProtocol.transcriptOut τ₁) y₂ y₃)).transcriptLaw S τ₂ : ℝ) *
            (AdaptiveBatchProtocol.transcriptCopies τ₂ : ℝ)) := by
      intro τ₂
      rw [hlaw S _, hcp _, e.apply_symm_apply, Nat.cast_add]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · have : ∑ τ₂, (P.transcriptLaw S τ₁ : ℝ) *
          ((bindProtocol P fun y₂ => bindProtocol P fun y₃ =>
            AdaptiveBatchProtocol.halt (comb (AdaptiveBatchProtocol.transcriptOut τ₁) y₂ y₃)).transcriptLaw S τ₂ : ℝ) *
          (AdaptiveBatchProtocol.transcriptCopies τ₁ : ℝ) =
        (P.transcriptLaw S τ₁ : ℝ) * (AdaptiveBatchProtocol.transcriptCopies τ₁ : ℝ) *
          ∑ τ₂, ((bindProtocol P fun y₂ => bindProtocol P fun y₃ =>
            AdaptiveBatchProtocol.halt (comb (AdaptiveBatchProtocol.transcriptOut τ₁) y₂ y₃)).transcriptLaw S τ₂ : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [this, ProbDistribution.normalized, mul_one]
    · rw [← Finset.mul_sum]
      congr 1
      exact h2 (AdaptiveBatchProtocol.transcriptOut τ₁)
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, (P.transcriptLaw S).normalized, one_mul]
  unfold AdaptiveBatchProtocol.expectedCopiesSupply probExpect
  ring

/-- **3-Run Majority Boost:** If `comb y₁ y₂ y₃ ∈ E` whenever at least 2 of `{y₁, y₂, y₃}` lie in `E`,
    then `Pr[repeatThreeProtocol P comb ∈ E] ≥ 3 p^2 - 2 p^3` where `p = Pr[P ∈ E]`. -/
lemma repeatThreeProtocol_event_ge {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (comb : Out → Out → Out → Out)
    (S : AdaptiveBatchProtocol.BatchSupply d B) (E : Out → Prop)
    (hmaj : ∀ y₁ y₂ y₃, ((E y₁ ∧ E y₂) ∨ (E y₁ ∧ E y₃) ∨ (E y₂ ∧ E y₃)) → E (comb y₁ y₂ y₃)) :
    let p := @probEvent _ _ (P.transcriptLaw S) (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) (Classical.decPred _)
    3 * p ^ 2 - 2 * p ^ 3 ≤
      @probEvent _ _ ((repeatThreeProtocol P comb).transcriptLaw S)
        (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) (Classical.decPred _) := by
  classical
  intro p
  let law := P.transcriptLaw S
  let good (τ : AdaptiveBatchProtocol.Transcript P) : Prop := E (AdaptiveBatchProtocol.transcriptOut τ)
  -- Express `probEvent (repeatThreeProtocol P comb) E` as a triple sum over `(τ₁, τ₂, τ₃)`.
  unfold repeatThreeProtocol
  rcases bindProtocol_equiv P (fun y₁ => bindProtocol P fun y₂ => bindProtocol P fun y₃ =>
    AdaptiveBatchProtocol.halt (comb y₁ y₂ y₃)) with ⟨e1, _, hout1, hlaw1⟩
  have htriple :
      @probEvent _ _ ((bindProtocol P fun y₁ => bindProtocol P fun y₂ => bindProtocol P fun y₃ =>
          AdaptiveBatchProtocol.halt (comb y₁ y₂ y₃)).transcriptLaw S)
        (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) (Classical.decPred _) =
      ∑ τ₁ : AdaptiveBatchProtocol.Transcript P,
        ∑ τ₂ : AdaptiveBatchProtocol.Transcript P,
          ∑ τ₃ : AdaptiveBatchProtocol.Transcript P,
            (law τ₁ : ℝ) * (law τ₂ : ℝ) * (law τ₃ : ℝ) *
              (if E (comb (AdaptiveBatchProtocol.transcriptOut τ₁)
                          (AdaptiveBatchProtocol.transcriptOut τ₂)
                          (AdaptiveBatchProtocol.transcriptOut τ₃)) then (1 : ℝ) else 0) := by
    rw [probEvent_eq_expect, probExpect, ← Equiv.sum_comp e1.symm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun τ₁ _ => ?_
    let y₁ := AdaptiveBatchProtocol.transcriptOut τ₁
    rcases bindProtocol_equiv P (fun y₂ => bindProtocol P fun y₃ =>
      AdaptiveBatchProtocol.halt (comb y₁ y₂ y₃)) with ⟨e2, _, hout2, hlaw2⟩
    have hstep1 : ∀ τ₂,
        ((bindProtocol P fun y₁ => bindProtocol P fun y₂ => bindProtocol P fun y₃ =>
            AdaptiveBatchProtocol.halt (comb y₁ y₂ y₃)).transcriptLaw S (e1.symm ⟨τ₁, τ₂⟩) : ℝ) *
          (if E (AdaptiveBatchProtocol.transcriptOut (e1.symm ⟨τ₁, τ₂⟩)) then (1 : ℝ) else 0) =
        (law τ₁ : ℝ) *
          (((bindProtocol P fun y₂ => bindProtocol P fun y₃ =>
              AdaptiveBatchProtocol.halt (comb y₁ y₂ y₃)).transcriptLaw S τ₂ : ℝ) *
            (if E (AdaptiveBatchProtocol.transcriptOut τ₂) then (1 : ℝ) else 0)) := by
      intro τ₂
      rw [hlaw1 S _, hout1 _, e1.apply_symm_apply]; ring
    simp_rw [hstep1, ← Finset.mul_sum]
    rw [← Equiv.sum_comp e2.symm, Fintype.sum_sigma]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ₂ _ => ?_
    let y₂ := AdaptiveBatchProtocol.transcriptOut τ₂
    rcases bindProtocol_equiv P (fun y₃ => AdaptiveBatchProtocol.halt (comb y₁ y₂ y₃)) with
      ⟨e3, _, hout3, hlaw3⟩
    have hstep2 : ∀ τ₃,
        ((bindProtocol P fun y₂ => bindProtocol P fun y₃ =>
            AdaptiveBatchProtocol.halt (comb y₁ y₂ y₃)).transcriptLaw S (e2.symm ⟨τ₂, τ₃⟩) : ℝ) *
          (if E (AdaptiveBatchProtocol.transcriptOut (e2.symm ⟨τ₂, τ₃⟩)) then (1 : ℝ) else 0) =
        (law τ₂ : ℝ) *
          (((bindProtocol P fun y₃ => AdaptiveBatchProtocol.halt (comb y₁ y₂ y₃)).transcriptLaw S τ₃ : ℝ) *
            (if E (AdaptiveBatchProtocol.transcriptOut τ₃) then (1 : ℝ) else 0)) := by
      intro τ₃
      rw [hlaw2 S _, hout2 _, e2.apply_symm_apply]; ring
    simp_rw [hstep2, ← Finset.mul_sum]
    rw [← Equiv.sum_comp e3.symm, Fintype.sum_sigma]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ₃ _ => ?_
    change (law τ₁ : ℝ) * ((law τ₂ : ℝ) * ∑ u : PUnit,
        (((bindProtocol P fun y₃ => AdaptiveBatchProtocol.halt (comb y₁ y₂ y₃)).transcriptLaw S
            (e3.symm ⟨τ₃, u⟩) : ℝ) *
          (if E (AdaptiveBatchProtocol.transcriptOut (e3.symm ⟨τ₃, u⟩)) then (1 : ℝ) else 0))) = _
    rw [Fintype.sum_unique]
    rw [hlaw3 S _, hout3 _, e3.apply_symm_apply]
    have h1 := MeasurableAdaptiveProtocol.transcriptLaw_halt_eq_one
      (comb y₁ y₂ (AdaptiveBatchProtocol.transcriptOut τ₃)) S PUnit.unit
    change (law τ₁ : ℝ) * ((law τ₂ : ℝ) *
      (((law τ₃ : ℝ) *
        (((AdaptiveBatchProtocol.halt (comb y₁ y₂ (AdaptiveBatchProtocol.transcriptOut τ₃)) :
            AdaptiveBatchProtocol d Out B).transcriptLaw S) PUnit.unit : ℝ)) *
        (if E (comb y₁ y₂ (AdaptiveBatchProtocol.transcriptOut τ₃)) then (1 : ℝ) else 0))) = _
    rw [h1, mul_one]
    dsimp only [y₁, y₂, law]
    ring
  rw [htriple]
  -- Lower bound indicator by the disjoint union of (1,1,1), (1,1,0), (1,0,1), (0,1,1).
  let ind (τ : AdaptiveBatchProtocol.Transcript P) : ℝ := if good τ then 1 else 0
  have hind_le : ∀ τ₁ τ₂ τ₃,
      ind τ₁ * ind τ₂ + ind τ₁ * ind τ₃ + ind τ₂ * ind τ₃ - 2 * (ind τ₁ * ind τ₂ * ind τ₃) ≤
        if E (comb (AdaptiveBatchProtocol.transcriptOut τ₁)
                    (AdaptiveBatchProtocol.transcriptOut τ₂)
                    (AdaptiveBatchProtocol.transcriptOut τ₃)) then (1 : ℝ) else 0 := by
    intro τ₁ τ₂ τ₃
    by_cases h1 : good τ₁ <;> by_cases h2 : good τ₂ <;> by_cases h3 : good τ₃
    · have hc := hmaj (AdaptiveBatchProtocol.transcriptOut τ₁) (AdaptiveBatchProtocol.transcriptOut τ₂)
        (AdaptiveBatchProtocol.transcriptOut τ₃) (Or.inl ⟨h1, h2⟩)
      simp [ind, h1, h2, h3, hc]; norm_num
    · have hc := hmaj (AdaptiveBatchProtocol.transcriptOut τ₁) (AdaptiveBatchProtocol.transcriptOut τ₂)
        (AdaptiveBatchProtocol.transcriptOut τ₃) (Or.inl ⟨h1, h2⟩)
      simp [ind, h1, h2, h3, hc]
    · have hc := hmaj (AdaptiveBatchProtocol.transcriptOut τ₁) (AdaptiveBatchProtocol.transcriptOut τ₂)
        (AdaptiveBatchProtocol.transcriptOut τ₃) (Or.inr (Or.inl ⟨h1, h3⟩))
      simp [ind, h1, h2, h3, hc]
    · simp only [ind, h1, h2, h3, ↓reduceIte]; split_ifs <;> norm_num
    · have hc := hmaj (AdaptiveBatchProtocol.transcriptOut τ₁) (AdaptiveBatchProtocol.transcriptOut τ₂)
        (AdaptiveBatchProtocol.transcriptOut τ₃) (Or.inr (Or.inr ⟨h2, h3⟩))
      simp [ind, h1, h2, h3, hc]
    · simp only [ind, h1, h2, h3, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [ind, h1, h2, h3, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [ind, h1, h2, h3, ↓reduceIte]; split_ifs <;> norm_num
  have hsum_ind : ∑ τ : AdaptiveBatchProtocol.Transcript P, (law τ : ℝ) * ind τ = p := by
    dsimp only [p, ind, good, law]; rw [probEvent_eq_expect, probExpect]
  have hsum_one : ∑ τ : AdaptiveBatchProtocol.Transcript P, (law τ : ℝ) = 1 := law.normalized
  have hlower :
      3 * p ^ 2 - 2 * p ^ 3 =
      ∑ τ₁ : AdaptiveBatchProtocol.Transcript P,
        ∑ τ₂ : AdaptiveBatchProtocol.Transcript P,
          ∑ τ₃ : AdaptiveBatchProtocol.Transcript P,
            (law τ₁ : ℝ) * (law τ₂ : ℝ) * (law τ₃ : ℝ) *
              (ind τ₁ * ind τ₂ + ind τ₁ * ind τ₃ + ind τ₂ * ind τ₃ - 2 * (ind τ₁ * ind τ₂ * ind τ₃)) := by
    have hfac : ∀ (f₁ f₂ f₃ : AdaptiveBatchProtocol.Transcript P → ℝ),
        (∑ τ₁, f₁ τ₁) * (∑ τ₂, f₂ τ₂) * (∑ τ₃, f₃ τ₃) =
          ∑ τ₁, ∑ τ₂, ∑ τ₃, f₁ τ₁ * f₂ τ₂ * f₃ τ₃ := by
      intro f₁ f₂ f₃
      calc (∑ τ₁, f₁ τ₁) * (∑ τ₂, f₂ τ₂) * (∑ τ₃, f₃ τ₃)
          = (∑ τ₁, ∑ τ₂, f₁ τ₁ * f₂ τ₂) * (∑ τ₃, f₃ τ₃) := by rw [Finset.sum_mul_sum]
        _ = ∑ τ₁, ∑ τ₂, ∑ τ₃, f₁ τ₁ * f₂ τ₂ * f₃ τ₃ := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
    have ht1 : p * p * 1 = ∑ τ₁, ∑ τ₂, ∑ τ₃, (law τ₁ : ℝ) * (law τ₂ : ℝ) * (law τ₃ : ℝ) * (ind τ₁ * ind τ₂) := by
      calc p * p * 1
          = (∑ τ, (law τ : ℝ) * ind τ) * (∑ τ, (law τ : ℝ) * ind τ) * (∑ τ, (law τ : ℝ)) := by
              rw [hsum_ind, hsum_one]
        _ = ∑ τ₁, ∑ τ₂, ∑ τ₃, ((law τ₁ : ℝ) * ind τ₁) * ((law τ₂ : ℝ) * ind τ₂) * (law τ₃ : ℝ) := hfac _ _ _
        _ = _ := by
            refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ =>
              Finset.sum_congr rfl fun τ₃ _ => by ring
    have ht2 : p * 1 * p = ∑ τ₁, ∑ τ₂, ∑ τ₃, (law τ₁ : ℝ) * (law τ₂ : ℝ) * (law τ₃ : ℝ) * (ind τ₁ * ind τ₃) := by
      calc p * 1 * p
          = (∑ τ, (law τ : ℝ) * ind τ) * (∑ τ, (law τ : ℝ)) * (∑ τ, (law τ : ℝ) * ind τ) := by
              rw [hsum_ind, hsum_one]
        _ = ∑ τ₁, ∑ τ₂, ∑ τ₃, ((law τ₁ : ℝ) * ind τ₁) * (law τ₂ : ℝ) * ((law τ₃ : ℝ) * ind τ₃) := hfac _ _ _
        _ = _ := by
            refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ =>
              Finset.sum_congr rfl fun τ₃ _ => by ring
    have ht3 : 1 * p * p = ∑ τ₁, ∑ τ₂, ∑ τ₃, (law τ₁ : ℝ) * (law τ₂ : ℝ) * (law τ₃ : ℝ) * (ind τ₂ * ind τ₃) := by
      calc 1 * p * p
          = (∑ τ, (law τ : ℝ)) * (∑ τ, (law τ : ℝ) * ind τ) * (∑ τ, (law τ : ℝ) * ind τ) := by
              rw [hsum_ind, hsum_one]
        _ = ∑ τ₁, ∑ τ₂, ∑ τ₃, (law τ₁ : ℝ) * ((law τ₂ : ℝ) * ind τ₂) * ((law τ₃ : ℝ) * ind τ₃) := hfac _ _ _
        _ = _ := by
            refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ =>
              Finset.sum_congr rfl fun τ₃ _ => by ring
    have ht4 : p * p * p = ∑ τ₁, ∑ τ₂, ∑ τ₃, (law τ₁ : ℝ) * (law τ₂ : ℝ) * (law τ₃ : ℝ) * (ind τ₁ * ind τ₂ * ind τ₃) := by
      calc p * p * p
          = (∑ τ, (law τ : ℝ) * ind τ) * (∑ τ, (law τ : ℝ) * ind τ) * (∑ τ, (law τ : ℝ) * ind τ) := by
              rw [hsum_ind]
        _ = ∑ τ₁, ∑ τ₂, ∑ τ₃, ((law τ₁ : ℝ) * ind τ₁) * ((law τ₂ : ℝ) * ind τ₂) * ((law τ₃ : ℝ) * ind τ₃) := hfac _ _ _
        _ = _ := by
            refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ =>
              Finset.sum_congr rfl fun τ₃ _ => by ring
    have heq : 3 * p ^ 2 - 2 * p ^ 3 = p * p * 1 + p * 1 * p + 1 * p * p - 2 * (p * p * p) := by ring
    rw [heq, ht1, ht2, ht3, ht4]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ =>
      Finset.sum_congr rfl fun τ₃ _ => by ring
  rw [hlower]
  refine Finset.sum_le_sum fun τ₁ _ => Finset.sum_le_sum fun τ₂ _ => Finset.sum_le_sum fun τ₃ _ => ?_
  exact mul_le_mul_of_nonneg_left (hind_le τ₁ τ₂ τ₃)
    (mul_nonneg (mul_nonneg (prob_nonneg law τ₁) (prob_nonneg law τ₂)) (prob_nonneg law τ₃))

/-- Exact 3-element real median: lies within `ε` of `μ` whenever at least 2 of `{a, b, c}` do! -/
def median3Real (a b c : ℝ) : ℝ :=
  max (min a b) (min (max a b) c)

lemma median3Real_mem_interval {a b c μ ε : ℝ}
    (hmaj : ((|a - μ| ≤ ε ∧ |b - μ| ≤ ε) ∨ (|a - μ| ≤ ε ∧ |c - μ| ≤ ε) ∨
             (|b - μ| ≤ ε ∧ |c - μ| ≤ ε))) :
    |median3Real a b c - μ| ≤ ε := by
  have hiff : ∀ x : ℝ, |x - μ| ≤ ε ↔ μ - ε ≤ x ∧ x ≤ μ + ε := fun x => by
    rw [abs_le]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hiff]
  unfold median3Real
  rcases hmaj with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
  · rw [hiff] at ha hb
    constructor
    · exact le_trans (le_min ha.1 hb.1) (le_max_left _ _)
    · exact max_le (le_trans (min_le_left _ _) ha.2)
        (le_trans (min_le_left _ _) (max_le ha.2 hb.2))
  · rw [hiff] at ha hc
    constructor
    · exact le_trans (le_min (le_trans ha.1 (le_max_left _ _)) hc.1) (le_max_right _ _)
    · exact max_le (le_trans (min_le_left _ _) ha.2) (le_trans (min_le_right _ _) hc.2)
  · rw [hiff] at hb hc
    constructor
    · exact le_trans (le_min (le_trans hb.1 (le_max_right _ _)) hc.1) (le_max_right _ _)
    · exact max_le (le_trans (min_le_right _ _) hb.2) (le_trans (min_le_right _ _) hc.2)

/-- Exact 3-element plurality vote: equals `y*` whenever at least 2 of `{a, b, c}` equal `y*`! -/
def plurality3 {α : Type} [DecidableEq α] (a b c : α) : α :=
  if a = b then a else if a = c then a else b

lemma plurality3_eq {α : Type} [DecidableEq α] {a b c y : α}
    (hmaj : (a = y ∧ b = y) ∨ (a = y ∧ c = y) ∨ (b = y ∧ c = y)) :
    plurality3 a b c = y := by
  unfold plurality3
  rcases hmaj with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩ <;> split_ifs <;> simp_all

/-- For EVERY `0 < δ < 1/2`, there is slack `η > 0` such that
    `1 - δ ≤ 3 p^2 - 2 p^3` whenever `1 - δ - η ≤ p ≤ 1`.
    This enables exact zero-slack boundary transfer at `δ = 1/3` and `2/3` via 3-run amplification! -/
lemma threeRun_boost_exists_eta {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : ℝ, 1 - δ - η ≤ p → p ≤ 1 → 1 - δ ≤ 3 * p ^ 2 - 2 * p ^ 3 := by
  let gap : ℝ := δ * (1 - δ) * (1 - 2 * δ)
  have hgap : 0 < gap := mul_pos (mul_pos hδ0 (by linarith)) (by linarith)
  let η : ℝ := min (gap / 6) (1 / 2 - δ)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  refine ⟨η, hη, fun p hp hp1 => ?_⟩
  have hη_le1 : η ≤ gap / 6 := min_le_left _ _
  have hη_le2 : η ≤ 1 / 2 - δ := min_le_right _ _
  let x : ℝ := 1 - δ - η
  have hx_lo : 1 / 2 ≤ x := by dsimp only [x]; linarith
  have hx_hi : x ≤ 1 := by dsimp only [x]; linarith
  have hmono : 3 * x ^ 2 - 2 * x ^ 3 ≤ 3 * p ^ 2 - 2 * p ^ 3 := by
    have hfac : (3 * p ^ 2 - 2 * p ^ 3) - (3 * x ^ 2 - 2 * x ^ 3) =
        (p - x) * (3 * (p + x) - 2 * (p ^ 2 + p * x + x ^ 2)) := by ring
    have hpos_mid : 0 ≤ 3 * (p + x) - 2 * (p ^ 2 + p * x + x ^ 2) := by
      have : 3 * (p + x) - 2 * (p ^ 2 + p * x + x ^ 2) =
          2 * p * (1 - p) + 2 * x * (1 - x) + (p + x - 2 * p * x) := by ring
      have h1 : 0 ≤ p + x - 2 * p * x := by nlinarith
      nlinarith
    nlinarith
  have hbase : 1 - δ ≤ 3 * x ^ 2 - 2 * x ^ 3 := by
    have hdiff : (3 * x ^ 2 - 2 * x ^ 3) - (1 - δ) =
        gap - η * (6 * (1 - δ) * δ + (3 - 6 * δ) * η - 2 * η ^ 2) := by
      dsimp only [x, gap]; ring
    have hquad : 6 * (1 - δ) * δ + (3 - 6 * δ) * η - 2 * η ^ 2 ≤ 6 := by
      nlinarith [sq_nonneg η, sq_nonneg (δ - 1 / 2)]
    nlinarith
  linarith

end FiniteTransferSec

/-! ## Section 4: Concrete Continuous-Readout Geometric-Stopping Regression Test (Item 12 Check) -/

section ContinuousRegressionTest

/-- Piecewise-linear zero-mean tilt on `[0, 1/2)` and `[1/2, 1]`, bounded in `[-1, 1]`. -/
def contTiltFactor (ω : ℝ) : ℝ :=
  if 0 ≤ ω ∧ ω < 1 / 2 then 1 - 4 * ω
  else if 1 / 2 ≤ ω ∧ ω ≤ 1 then 3 - 4 * ω
  else 0

lemma contTiltFactor_abs_le_one (ω : ℝ) : |contTiltFactor ω| ≤ 1 := by
  unfold contTiltFactor
  split_ifs with h1 h2
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · simp

lemma measurable_contTiltFactor : Measurable contTiltFactor := by
  unfold contTiltFactor
  refine Measurable.ite (measurableSet_Ico : MeasurableSet (Set.Ico (0 : ℝ) (1 / 2)))
    (measurable_const.sub (measurable_const.mul measurable_id))
    (Measurable.ite (measurableSet_Icc : MeasurableSet (Set.Icc (1 / 2 : ℝ) 1))
      (measurable_const.sub (measurable_const.mul measurable_id))
      measurable_const)

/-- Continuous operator density `M_P(ω) = 1_{[0,1]}(ω) · (I + contTiltFactor(ω) · P)` for a
    1-qubit Pauli string `P` on `Fin 1 → QubitVec 1`. -/
def contPauliDensity (P : PauliString 1) (ω : ℝ) : HermitianMat (Fin 1 → QubitVec 1) ℂ :=
  if 0 ≤ ω ∧ ω ≤ 1 then
    (1 : HermitianMat (Fin 1 → QubitVec 1) ℂ) +
      contTiltFactor ω • ((pauliHerm P).reindex (Equiv.funUnique (Fin 1) (QubitVec 1)).symm)
  else 0

private lemma contPauliDensity_nonneg (P : PauliString 1) (ω : ℝ) :
    0 ≤ contPauliDensity P ω := by
  unfold contPauliDensity
  split_ifs with h
  · let e : QubitVec 1 ≃ (Fin 1 → QubitVec 1) := (Equiv.funUnique (Fin 1) (QubitVec 1)).symm
    let Q : HermitianMat (Fin 1 → QubitVec 1) ℂ := (pauliHerm P).reindex e
    have hQ2 : Q.mat * Q.mat = 1 := by
      ext x y
      simp only [Q, HermitianMat.mat_reindex, Matrix.mul_apply, Matrix.one_apply]
      rw [← Equiv.sum_comp e]
      have hsq := congrFun (congrFun (pauliMat_sq_one P) (e.symm x)) (e.symm y)
      simp only [Matrix.mul_apply, Matrix.one_apply] at hsq
      change ∑ z : QubitVec 1, pauliMat P (e.symm x) z * pauliMat P z (e.symm y) = _
      rw [hsq]
      by_cases hxy : x = y
      · subst hxy; simp
      · have : e.symm x ≠ e.symm y := fun hc => hxy (e.symm.injective hc)
        simp [hxy, this]
    let c : ℝ := contTiltFactor ω
    have hc : |c| ≤ 1 := contTiltFactor_abs_le_one ω
    have hc1 : 0 ≤ 1 + c := by rw [abs_le] at hc; linarith
    have hc2 : 0 ≤ 1 - c := by rw [abs_le] at hc; linarith
    have hdecomp : (1 : HermitianMat (Fin 1 → QubitVec 1) ℂ) + c • Q =
        (1 + c : ℝ) • ((1 : HermitianMat _ ℂ).conj ((1 + Q.mat) * ((1 / 2 : ℝ) : ℂ) • 1) + 0) +
        (1 - c : ℝ) • ((1 : HermitianMat _ ℂ).conj ((1 - Q.mat) * ((1 / 2 : ℝ) : ℂ) • 1) + 0) := by
      apply HermitianMat.ext
      simp only [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one, add_zero,
        HermitianMat.conj_apply_mat, Matrix.mul_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.conjTranspose_add,
        Matrix.conjTranspose_sub, Q.H.eq, Complex.star_def, Complex.conj_ofReal]
      have hmul1 : (1 + Q.mat) * (((1 / 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)) *
          ((((1 / 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)) * (1 + Q.mat)) =
          ((1 / 2 : ℝ) : ℂ) • (1 + Q.mat) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hQ2]
        ext x y; simp only [Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      have hmul2 : (1 - Q.mat) * (((1 / 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)) *
          ((((1 / 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)) * (1 - Q.mat)) =
          ((1 / 2 : ℝ) : ℂ) • (1 - Q.mat) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hQ2]
        ext x y; simp only [Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      rw [hmul1, hmul2]
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.real_smul]
      push_cast; ring
    change 0 ≤ (1 : HermitianMat (Fin 1 → QubitVec 1) ℂ) + c • Q
    rw [hdecomp]
    refine add_nonneg (smul_nonneg hc1 ?_) (smul_nonneg hc2 ?_)
    · rw [add_zero]; exact HermitianMat.conj_nonneg _ (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one)
    · rw [add_zero]; exact HermitianMat.conj_nonneg _ (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one)
  · exact le_refl 0

private lemma integral_contTiltFactor_Ico :
    ∫ ω in Set.Ico (0 : ℝ) (1 / 2), contTiltFactor ω ∂volume = 0 := by
  have hcongr : ∫ ω in Set.Ico (0 : ℝ) (1 / 2), contTiltFactor ω ∂volume =
      ∫ ω in Set.Ico (0 : ℝ) (1 / 2), (1 - 4 * ω) ∂volume := by
    refine setIntegral_congr_fun measurableSet_Ico fun ω hω => ?_
    have h1 : 0 ≤ ω ∧ ω < 1 / 2 := ⟨hω.1, hω.2⟩
    unfold contTiltFactor
    exact ite_eq_left_iff.mpr fun hc => (hc h1).elim
  rw [hcongr, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hint : ∫ x in (0 : ℝ)..(1 / 2), (1 - 4 * x) =
      (∫ x in (0 : ℝ)..(1 / 2), (1 : ℝ)) - 4 * (∫ x in (0 : ℝ)..(1 / 2), x) := by
    have h4x : IntervalIntegrable (fun x : ℝ => 4 * x) volume 0 (1 / 2) :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub intervalIntegrable_const h4x,
        intervalIntegral.integral_const_mul]
  rw [hint, intervalIntegral.integral_const, integral_id]
  norm_num

private lemma integral_contTiltFactor_Icc :
    ∫ ω in Set.Icc (1 / 2 : ℝ) 1, contTiltFactor ω ∂volume = 0 := by
  have hcongr : ∫ ω in Set.Icc (1 / 2 : ℝ) 1, contTiltFactor ω ∂volume =
      ∫ ω in Set.Icc (1 / 2 : ℝ) 1, (3 - 4 * ω) ∂volume := by
    refine setIntegral_congr_fun measurableSet_Icc fun ω hω => ?_
    have h1 : ¬ (0 ≤ ω ∧ ω < 1 / 2) := fun h => by linarith [hω.1, h.2]
    have h2 : 1 / 2 ≤ ω ∧ ω ≤ 1 := ⟨hω.1, hω.2⟩
    unfold contTiltFactor
    rw [ite_eq_right_iff.mpr fun hc => (h1 hc).elim, ite_eq_left_iff.mpr fun hc => (hc h2).elim]
  rw [hcongr, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  have hint : ∫ x in (1 / 2 : ℝ)..1, (3 - 4 * x) =
      (∫ x in (1 / 2 : ℝ)..1, (3 : ℝ)) - 4 * (∫ x in (1 / 2 : ℝ)..1, x) := by
    have h4x : IntervalIntegrable (fun x : ℝ => 4 * x) volume (1 / 2) 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub intervalIntegrable_const h4x,
        intervalIntegral.integral_const_mul]
  rw [hint, intervalIntegral.integral_const, integral_id]
  norm_num

private lemma contTiltFactor_eq_zero_of_notMem {ω : ℝ} (h : ω ∉ Set.Icc (0 : ℝ) 1) :
    contTiltFactor ω = 0 := by
  unfold contTiltFactor
  split_ifs with h1 h2
  · exfalso; exact h ⟨h1.1, by linarith [h1.2]⟩
  · exfalso; exact h ⟨by linarith [h2.1], h2.2⟩
  · rfl

private lemma integrable_contTiltFactor : Integrable contTiltFactor volume := by
  have hsupp : contTiltFactor = (Set.Icc (0 : ℝ) 1).indicator contTiltFactor := by
    funext ω
    by_cases h : ω ∈ Set.Icc (0 : ℝ) 1
    · simp [h]
    · rw [Set.indicator_of_notMem h, contTiltFactor_eq_zero_of_notMem h]
  rw [hsupp]
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hon : IntegrableOn contTiltFactor (Set.Icc (0 : ℝ) 1) volume :=
    Integrable.of_bound (measurable_contTiltFactor.aestronglyMeasurable.restrict) 1
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using contTiltFactor_abs_le_one ω)
  exact hon.integrable_indicator measurableSet_Icc

private lemma integral_contTiltFactor_eq_zero : ∫ ω, contTiltFactor ω ∂volume = 0 := by
  have hsupp : ∫ ω, contTiltFactor ω ∂volume = ∫ ω in Set.Icc (0 : ℝ) 1, contTiltFactor ω ∂volume := by
    rw [← integral_indicator measurableSet_Icc]
    congr 1; funext ω
    by_cases h : ω ∈ Set.Icc (0 : ℝ) 1
    · simp [h]
    · rw [Set.indicator_of_notMem h, contTiltFactor_eq_zero_of_notMem h]
  have hunion : Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Icc (1 / 2 : ℝ) 1 := by
    ext ω; simp only [Set.mem_Icc, Set.mem_Ico, Set.mem_union]
    constructor
    · rintro ⟨h0, h1⟩
      by_cases hlt : ω < 1 / 2
      · exact Or.inl ⟨h0, hlt⟩
      · exact Or.inr ⟨by linarith, h1⟩
    · rintro (⟨h0, hlt⟩ | ⟨hge, h1⟩)
      · exact ⟨h0, by linarith⟩
      · exact ⟨by linarith, h1⟩
  have hdisj : Disjoint (Set.Ico (0 : ℝ) (1 / 2)) (Set.Icc (1 / 2 : ℝ) 1) := by
    rw [Set.disjoint_left]; intro ω h1 h2; linarith [h1.2, h2.1]
  rw [hsupp, hunion, setIntegral_union hdisj measurableSet_Icc
    integrable_contTiltFactor.integrableOn integrable_contTiltFactor.integrableOn,
    integral_contTiltFactor_Ico, integral_contTiltFactor_Icc, add_zero]

/-- Explicit continuous-outcome 1-qubit Pauli POVM on `(ℝ, volume)` built via `MeasurablePOVM.ofDensity`. -/
def contPauliPOVM (P : PauliString 1) : MeasurablePOVM ℝ (Fin 1 → QubitVec 1) :=
  MeasurablePOVM.ofDensity volume (contPauliDensity P) (contPauliDensity_nonneg P)
    (fun x y => by
      have heq : (fun ω => (contPauliDensity P ω).mat x y) =
          fun ω => (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : Matrix (Fin 1 → QubitVec 1) _ ℂ) x y) ω +
            ((contTiltFactor ω : ℂ) *
              ((pauliHerm P).reindex (Equiv.funUnique (Fin 1) (QubitVec 1)).symm).mat x y) := by
        funext ω
        by_cases h : ω ∈ Set.Icc (0 : ℝ) 1
        · simp only [contPauliDensity, h.1, h.2, and_self, ↓reduceIte, Set.indicator_of_mem h,
            HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.add_apply,
            Matrix.smul_apply, Complex.real_smul]
        · have h0 := contTiltFactor_eq_zero_of_notMem h
          have hnot : ¬ (0 ≤ ω ∧ ω ≤ 1) := fun hc => h hc
          simp [contPauliDensity, hnot, h, h0]
      rw [heq]
      refine ((integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc).add ?_
      exact (integrable_contTiltFactor.ofReal).mul_const _)
    (fun x y => by
      have heq : (fun ω => (contPauliDensity P ω).mat x y) =
          fun ω => (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : Matrix (Fin 1 → QubitVec 1) _ ℂ) x y) ω +
            ((contTiltFactor ω : ℂ) *
              ((pauliHerm P).reindex (Equiv.funUnique (Fin 1) (QubitVec 1)).symm).mat x y) := by
        funext ω
        by_cases h : ω ∈ Set.Icc (0 : ℝ) 1
        · simp only [contPauliDensity, h.1, h.2, and_self, ↓reduceIte, Set.indicator_of_mem h,
            HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.add_apply,
            Matrix.smul_apply, Complex.real_smul]
        · have h0 := contTiltFactor_eq_zero_of_notMem h
          have hnot : ¬ (0 ≤ ω ∧ ω ≤ 1) := fun hc => h hc
          simp [contPauliDensity, hnot, h, h0]
      have hzero_c : ∫ ω, (contTiltFactor ω : ℂ) ∂volume = 0 := by
        have hof : Integrable (fun ω : ℝ => (contTiltFactor ω : ℂ)) volume :=
          integrable_contTiltFactor.ofReal
        apply Complex.ext
        · have hre := integral_re hof
          simpa [RCLike.re_to_complex, integral_contTiltFactor_eq_zero] using hre.symm
        · have him := integral_im hof
          simpa [RCLike.im_to_complex] using him.symm
      rw [heq, integral_add
          ((integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc)
          ((integrable_contTiltFactor.ofReal).mul_const _),
        integral_indicator_const _ measurableSet_Icc, integral_mul_const, hzero_c]
      simp)

/-- Every `contPauliPOVM P` is completely atomless: singletons have Born probability `0`. -/
lemma contPauliPOVM_atomless (P : PauliString 1) (σ : MState (Fin 1 → QubitVec 1)) (x : ℝ) :
    (contPauliPOVM P).bornMeasure σ {x} = 0 := by
  unfold contPauliPOVM
  rw [MeasurablePOVM.ofDensity_bornMeasure_apply _ _ _ _ _ σ (MeasurableSet.singleton x)]
  simp

/-- Exact half-interval Born probability `Pr[ω ∈ [0, 1/2)] = 1/2` for EVERY 1-qubit state `σ`! -/
lemma contPauliPOVM_prob_half (P : PauliString 1) (σ : MState (Fin 1 → QubitVec 1)) :
    (contPauliPOVM P).bornMeasure σ (Set.Ico 0 (1 / 2)) = (1 / 2 : ENNReal) := by
  rw [MeasurablePOVM.bornMeasure_apply _ σ measurableSet_Ico]
  have heff : (contPauliPOVM P).effect (Set.Ico 0 (1 / 2)) = (1 / 2 : ℝ) • (1 : HermitianMat _ ℂ) := by
    apply HermitianMat.ext; ext x y
    change ∫ ω in Set.Ico (0 : ℝ) (1 / 2), (contPauliDensity P ω).mat x y ∂volume = _
    have hcongr :
        ∫ ω in Set.Ico (0 : ℝ) (1 / 2), (contPauliDensity P ω).mat x y ∂volume =
        ∫ ω in Set.Ico (0 : ℝ) (1 / 2),
          ((1 : Matrix (Fin 1 → QubitVec 1) _ ℂ) x y +
            (contTiltFactor ω : ℂ) *
              ((pauliHerm P).reindex (Equiv.funUnique (Fin 1) (QubitVec 1)).symm).mat x y) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ico fun ω hω => ?_
      have hle1 : ω ≤ 1 := by linarith [hω.2]
      simp only [contPauliDensity, hω.1, hle1, and_self, ↓reduceIte,
        HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one,
        Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    have hzero_c : ∫ ω in Set.Ico (0 : ℝ) (1 / 2), (contTiltFactor ω : ℂ) ∂volume = 0 := by
      have hof : Integrable (fun ω : ℝ => (contTiltFactor ω : ℂ))
          (volume.restrict (Set.Ico (0 : ℝ) (1 / 2))) :=
        integrable_contTiltFactor.integrableOn.ofReal
      apply Complex.ext
      · rw [← RCLike.re_to_complex, ← integral_re hof]
        exact integral_contTiltFactor_Ico
      · rw [← RCLike.im_to_complex, ← integral_im hof]
        simp
    rw [hcongr, integral_add (integrableOn_const (by simp [Real.volume_Ico]))
      ((integrable_contTiltFactor.integrableOn.ofReal).mul_const _),
      integral_mul_const, hzero_c]
    simp [Complex.real_smul]
  rw [heff]
  simp [MState.exp_val, HermitianMat.inner_one, σ.tr]

/-- **Concrete Regression Protocol (`geomContinuousProtocol`, Item 12 Check):**
    - Continuous atomless readout `Ω t = ℝ` at every round `t`,
    - Measurable adaptive subsequent choice: round `t + 1` measures `X` if previous continuous
      readout `ω_t < 3/4` and `Z` if `ω_t ≥ 3/4`,
    - Exact geometric stopping rule `τ ~ Geom(1/2)` (halts at round `t + 1` iff `ω_t ∈ [0, 1/2)`),
    - Infinite support (`∀ T, Pr[τ > T] = 2^{-T} > 0`), `terminatesAS`, and exact finite mean `2`! -/
def geomContinuousProtocol : MeasurableAdaptiveProtocol (QubitVec 1) ℝ 1 where
  Ω := fun _ => ℝ
  instMeas := fun _ => inferInstance
  defaultOut := 0
  shouldHalt := fun t =>
    match t with
    | 0 => fun _ => false
    | t' + 1 => fun h =>
        let ω_prev : ℝ := h ⟨t' + 1, Finset.mem_Iic.mpr (le_refl _)⟩
        decide (0 ≤ ω_prev ∧ ω_prev < 1 / 2)
  measurable_shouldHalt := fun t => by
    cases t with
    | zero => exact measurable_const
    | succ t' =>
        let i_last : Finset.Iic (t' + 1) := ⟨t' + 1, Finset.mem_Iic.mpr (le_refl _)⟩
        have hproj : Measurable (fun h : Hist (fun _ => ℝ) (t' + 1) => (h i_last : ℝ)) :=
          measurable_pi_apply i_last
        have hrew : (fun h : Hist (fun _ => ℝ) (t' + 1) =>
            decide (0 ≤ (h i_last : ℝ) ∧ (h i_last : ℝ) < 1 / 2)) =
            fun h => if (h i_last : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 2) then true else false := by
          funext h; by_cases hm : (h i_last : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 2) <;> simp
        change Measurable (fun h : Hist (fun _ => ℝ) (t' + 1) =>
          decide (0 ≤ (h i_last : ℝ) ∧ (h i_last : ℝ) < 1 / 2))
        rw [hrew]
        exact Measurable.ite (hproj measurableSet_Ico) measurable_const measurable_const
  haltOut := fun t =>
    match t with
    | 0 => fun _ => 0
    | t' + 1 => fun h => h ⟨t' + 1, Finset.mem_Iic.mpr (le_refl _)⟩
  measurable_haltOut := fun t => by
    cases t with
    | zero => exact measurable_const
    | succ t' =>
        exact measurable_pi_apply (⟨t' + 1, Finset.mem_Iic.mpr (le_refl _)⟩ : Finset.Iic (t' + 1))
  batchSize := fun _ _ => 1
  batchSize_le := fun _ _ => le_refl 1
  measurable_batchSize := fun _ => measurable_const
  povm := fun t =>
    match t with
    | 0 => fun _ => contPauliPOVM (fun _ => Pauli1.Z)
    | t' + 1 => fun h =>
        if (h ⟨t' + 1, Finset.mem_Iic.mpr (le_refl _)⟩ : ℝ) < 3 / 4 then
          contPauliPOVM (fun _ => Pauli1.X)
        else
          contPauliPOVM (fun _ => Pauli1.Z)
  measurable_povm := fun t k hk σ A hA => by
    cases t with
    | zero =>
        classical
        intro s _
        change MeasurableSet ((fun _ : Hist (fun _ => ℝ) 0 =>
          if hEq : (1 : ℕ) = k then
            ENNReal.ofReal ((σ.relabel (Equiv.arrowCongr (finCongr hEq) (Equiv.refl (QubitVec 1)))).exp_val
              ((contPauliPOVM (fun _ => Pauli1.Z)).effect A))
          else 0) ⁻¹' s)
        rw [Set.preimage_const]
        split_ifs <;> simp
    | succ t' =>
        let i_last : Finset.Iic (t' + 1) := ⟨t' + 1, Finset.mem_Iic.mpr (le_refl _)⟩
        by_cases hk1 : (1 : ℕ) = k
        · subst hk1
          have hcond : MeasurableSet {h : Hist (fun _ => ℝ) (t' + 1) | (h i_last : ℝ) < 3 / 4} :=
            (measurable_pi_apply i_last : Measurable (fun h : Hist (fun _ => ℝ) (t' + 1) => (h i_last : ℝ)))
              measurableSet_Iio
          have hrew : (fun h : Hist (fun _ => ℝ) (t' + 1) =>
              if hEq : (1 : ℕ) = 1 then
                ENNReal.ofReal ((σ.relabel (Equiv.arrowCongr (finCongr hEq) (Equiv.refl (QubitVec 1)))).exp_val
                  ((if (h i_last : ℝ) < 3 / 4 then
                    contPauliPOVM (fun _ => Pauli1.X) else contPauliPOVM (fun _ => Pauli1.Z)).effect A))
              else 0) =
              fun h =>
                if (h i_last : ℝ) < 3 / 4 then
                  ENNReal.ofReal ((σ.relabel (Equiv.arrowCongr (finCongr rfl) (Equiv.refl (QubitVec 1)))).exp_val
                    ((contPauliPOVM (fun _ => Pauli1.X)).effect A))
                else
                  ENNReal.ofReal ((σ.relabel (Equiv.arrowCongr (finCongr rfl) (Equiv.refl (QubitVec 1)))).exp_val
                    ((contPauliPOVM (fun _ => Pauli1.Z)).effect A)) := by
            funext h; simp only [↓reduceDIte]; split_ifs <;> rfl
          change Measurable (fun h : Hist (fun _ => ℝ) (t' + 1) =>
            if hEq : (1 : ℕ) = 1 then
              ENNReal.ofReal ((σ.relabel (Equiv.arrowCongr (finCongr hEq) (Equiv.refl (QubitVec 1)))).exp_val
                ((if (h i_last : ℝ) < 3 / 4 then
                  contPauliPOVM (fun _ => Pauli1.X) else contPauliPOVM (fun _ => Pauli1.Z)).effect A))
            else 0)
          rw [hrew]
          exact Measurable.ite hcond measurable_const measurable_const
        · have hrew : (fun h : Hist (fun _ => ℝ) (t' + 1) =>
              if hEq : (1 : ℕ) = k then
                ENNReal.ofReal ((σ.relabel (Equiv.arrowCongr (finCongr hEq) (Equiv.refl (QubitVec 1)))).exp_val
                  ((if (h i_last : ℝ) < 3 / 4 then
                    contPauliPOVM (fun _ => Pauli1.X) else contPauliPOVM (fun _ => Pauli1.Z)).effect A))
              else 0) = fun _ => 0 := by
            funext h; simp [hk1]
          change Measurable (fun h : Hist (fun _ => ℝ) (t' + 1) =>
            if hEq : (1 : ℕ) = k then
              ENNReal.ofReal ((σ.relabel (Equiv.arrowCongr (finCongr hEq) (Equiv.refl (QubitVec 1)))).exp_val
                ((if (h i_last : ℝ) < 3 / 4 then
                  contPauliPOVM (fun _ => Pauli1.X) else contPauliPOVM (fun _ => Pauli1.Z)).effect A))
            else 0)
          rw [hrew]; exact measurable_const

private abbrev geomHalfSet : Set ℝ := Set.Ico (0 : ℝ) (1 / 2)

lemma geomContinuousProtocol_step_half (ρ : MState (QubitVec 1)) (t : ℕ)
    (h : Hist geomContinuousProtocol.Ω t) :
    geomContinuousProtocol.stepKernel (AdaptiveBatchProtocol.iidSupply ρ) t h
        (geomHalfSet : Set (geomContinuousProtocol.Ω t)) =
      (1 / 2 : ENNReal) := by
  change (geomContinuousProtocol.povm t h).bornMeasure (ρ ⊗ᴹ^ 1) geomHalfSet = _
  cases t with
  | zero => exact contPauliPOVM_prob_half _ _
  | succ t' =>
      dsimp only [geomContinuousProtocol]
      split_ifs <;> exact contPauliPOVM_prob_half _ _

lemma geomContinuousProtocol_step_compl_half (ρ : MState (QubitVec 1)) (t : ℕ)
    (h : Hist geomContinuousProtocol.Ω t) :
    geomContinuousProtocol.stepKernel (AdaptiveBatchProtocol.iidSupply ρ) t h
        ((geomHalfSet : Set (geomContinuousProtocol.Ω t))ᶜ) =
      (1 / 2 : ENNReal) := by
  have hm : @MeasurableSet (geomContinuousProtocol.Ω t) (geomContinuousProtocol.instMeas t)
      (geomHalfSet : Set (geomContinuousProtocol.Ω t)) := by
    change MeasurableSet (Set.Ico (0 : ℝ) (1 / 2))
    exact measurableSet_Ico
  rw [measure_compl hm (measure_ne_top _ _), measure_univ,
    geomContinuousProtocol_step_half]
  have hhalf_add : (1 : ENNReal) = (1 / 2 : ENNReal) + (1 / 2 : ENNReal) := by
    rw [one_div, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp)]
  have hhalf_ne : (1 / 2 : ENNReal) ≠ ⊤ := by simp
  calc (1 : ENNReal) - (1 / 2 : ENNReal)
      = ((1 / 2 : ENNReal) + (1 / 2 : ENNReal)) - (1 / 2 : ENNReal) := by rw [← hhalf_add]
    _ = (1 / 2 : ENNReal) := ENNReal.add_sub_cancel_right hhalf_ne

/-- Exact geometric tail `Pr[τ > T] = (1/2)^T` and exact truncated expected copies
    `2 * (1 - (1/2)^T)` for `geomContinuousProtocol` on EVERY 1-qubit state `ρ`! -/
lemma geomContinuousProtocol_tail_and_copies (ρ : MState (QubitVec 1)) :
    ∀ T : ℕ,
      geomContinuousProtocol.pathMeasure (AdaptiveBatchProtocol.iidSupply ρ)
          {ω | ¬ (geomContinuousProtocol.stoppingTime ω ≤ (T : ℕ∞))} = (1 / 2 : ENNReal) ^ T ∧
      ∫⁻ ω, (geomContinuousProtocol.copiesBefore T ω : ENNReal)
          ∂(geomContinuousProtocol.pathMeasure (AdaptiveBatchProtocol.iidSupply ρ)) =
        ∑ k ∈ Finset.range T, (1 / 2 : ENNReal) ^ k := by
  let S := AdaptiveBatchProtocol.iidSupply (B := 1) ρ
  have hrem_copies : ∀ (rem t : ℕ) (h : Hist geomContinuousProtocol.Ω t),
      geomContinuousProtocol.shouldHalt t h = false →
      geomContinuousProtocol.remExpectedCopies S rem t h = ∑ k ∈ Finset.range rem, (1 / 2 : ENNReal) ^ k := by
    intro rem
    induction rem with
    | zero => intro t h _; simp [MeasurableAdaptiveProtocol.remExpectedCopies]
    | succ r ih =>
        intro t h hsh
        simp only [MeasurableAdaptiveProtocol.remExpectedCopies, hsh, Bool.false_eq_true, ↓reduceIte]
        have hstep : ∀ ω : geomContinuousProtocol.Ω t,
            geomContinuousProtocol.remExpectedCopies S r (t + 1) (extendHist t h ω) =
              ((geomHalfSet : Set (geomContinuousProtocol.Ω t))ᶜ).indicator
                (fun _ => ∑ k ∈ Finset.range r, (1 / 2 : ENNReal) ^ k) ω := by
          intro (ω : ℝ)
          have hsh_next : geomContinuousProtocol.shouldHalt (t + 1) (extendHist t h ω) =
              decide (0 ≤ ω ∧ ω < 1 / 2) := by
            have heval : (extendHist (Ω := geomContinuousProtocol.Ω) t h ω)
                ⟨t + 1, Finset.mem_Iic.mpr (le_refl _)⟩ = ω := by
              unfold extendHist
              simp only [IicProdIoc_def]
              have hnot : ¬ (t + 1 ≤ t) := by omega
              simp only [hnot, ↓reduceDIte]
              rfl
            exact congrArg (fun x : ℝ => decide (0 ≤ x ∧ x < 1 / 2)) heval
          by_cases hω : ω ∈ geomHalfSet
          · have ht : geomContinuousProtocol.shouldHalt (t + 1) (extendHist t h ω) = true := by
              rw [hsh_next]; simpa [geomHalfSet] using hω
            have hnotc : ω ∉ geomHalfSetᶜ := by simp [hω]
            rw [Set.indicator_of_notMem hnotc]
            cases r <;> simp [MeasurableAdaptiveProtocol.remExpectedCopies, ht]
          · have hf : geomContinuousProtocol.shouldHalt (t + 1) (extendHist t h ω) = false := by
              rw [hsh_next]; simpa [geomHalfSet] using hω
            have hmemc : ω ∈ geomHalfSetᶜ := hω
            rw [Set.indicator_of_mem hmemc]
            exact ih (t + 1) (extendHist t h ω) hf
        simp_rw [hstep]
        have hm : MeasurableSet (geomHalfSetᶜ) := measurableSet_Ico.compl
        let μ : Measure ℝ := geomContinuousProtocol.stepKernel S t h
        have hμ_compl : μ geomHalfSetᶜ = (1 / 2 : ENNReal) :=
          geomContinuousProtocol_step_compl_half ρ t h
        change (geomContinuousProtocol.batchSize t h : ENNReal) +
          ∫⁻ ω : ℝ,
            (geomHalfSetᶜ).indicator (fun _ => ∑ k ∈ Finset.range r, (1 / 2 : ENNReal) ^ k) ω
            ∂μ = _
        rw [lintegral_indicator_const hm, hμ_compl, mul_comm]
        have hbatch : geomContinuousProtocol.batchSize t h = 1 := rfl
        rw [hbatch, Nat.cast_one, Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
  have hcopies_eq : ∀ T : ℕ,
      ∫⁻ ω, (geomContinuousProtocol.copiesBefore T ω : ENNReal) ∂(geomContinuousProtocol.pathMeasure S) =
        ∑ k ∈ Finset.range T, (1 / 2 : ENNReal) ^ k := by
    intro T
    have h0 := geomContinuousProtocol.remExpectedCopies_eq_lintegral_partialTraj S T T 0 (Nat.zero_add T) (rootHist _)
    have h1 := geomContinuousProtocol.lintegral_pathMeasure_frestrictLe S T
      (geomContinuousProtocol.measurable_histCopies T T 0 (Nat.zero_add T))
    rw [← hrem_copies T 0 (rootHist geomContinuousProtocol.Ω) rfl, h0, ← h1]
    refine lintegral_congr fun ω => ?_
    have hc := geomContinuousProtocol.histCopies_of_unhalted T T 0 (Nat.zero_add T) ω (fun _ hs => absurd hs (Nat.not_lt_zero _))
    unfold MeasurableAdaptiveProtocol.copiesBefore
    rw [← Nat.Ico_zero_eq_range]
    exact hc.symm
  intro T
  refine ⟨?_, hcopies_eq T⟩
  have hstep_ind : ∀ ω : Path geomContinuousProtocol.Ω,
      (geomContinuousProtocol.stepCopies T ω : ENNReal) =
        ({ω | ¬ (geomContinuousProtocol.stoppingTime ω ≤ (T : ℕ∞))}).indicator
          (1 : Path geomContinuousProtocol.Ω → ENNReal) ω := by
    intro ω
    have hiff : (∀ s ∈ Finset.range (T + 1),
        geomContinuousProtocol.shouldHalt s (Preorder.frestrictLe s ω) = false) ↔
        ¬ (geomContinuousProtocol.stoppingTime ω ≤ (T : ℕ∞)) := by
      constructor
      · intro hall hle
        rcases (geomContinuousProtocol.stoppingTime_le_iff T ω).mp hle with ⟨t, htT, hhalt⟩
        unfold MeasurableAdaptiveProtocol.haltsAt at hhalt
        simp only [Bool.and_eq_true] at hhalt
        have := hall t (Finset.mem_range.mpr (Nat.lt_succ_of_le htT))
        rw [this] at hhalt; exact Bool.false_ne_true hhalt.1
      · intro hnot s hs
        have hsT : s ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        by_contra hne
        have hst : geomContinuousProtocol.shouldHalt s (Preorder.frestrictLe s ω) = true := by
          cases hval : geomContinuousProtocol.shouldHalt s (Preorder.frestrictLe s ω) <;> simp_all
        have hex : ∃ u, geomContinuousProtocol.shouldHalt u (Preorder.frestrictLe u ω) = true := ⟨s, hst⟩
        let u₀ := Nat.find hex
        have hu₀ : geomContinuousProtocol.shouldHalt u₀ (Preorder.frestrictLe u₀ ω) = true := Nat.find_spec hex
        have hu₀_le : u₀ ≤ s := Nat.find_min' hex hst
        have hhalt_u : geomContinuousProtocol.haltsAt u₀ ω = true := by
          unfold MeasurableAdaptiveProtocol.haltsAt
          simp only [hu₀, Bool.true_and, decide_eq_true_eq, Finset.mem_range]
          intro v hv
          have := Nat.find_min hex hv
          cases hval : geomContinuousProtocol.shouldHalt v (Preorder.frestrictLe v ω) <;> simp_all
        exact hnot ((geomContinuousProtocol.stoppingTime_le_iff T ω).mpr ⟨u₀, le_trans hu₀_le hsT, hhalt_u⟩)
    unfold MeasurableAdaptiveProtocol.stepCopies
    by_cases hnot : ¬ (geomContinuousProtocol.stoppingTime ω ≤ (T : ℕ∞))
    · have hall := hiff.mpr hnot
      have hb : geomContinuousProtocol.batchSize T (Preorder.frestrictLe T ω) = 1 := rfl
      simp only [eq_true hall, ↓reduceIte, hb, Nat.cast_one]
      rw [Set.indicator_of_mem (show ω ∈ {ω | ¬ (geomContinuousProtocol.stoppingTime ω ≤ (T : ℕ∞))} from hnot)]
      rfl
    · have hall : ¬ (∀ s ∈ Finset.range (T + 1),
          geomContinuousProtocol.shouldHalt s (Preorder.frestrictLe s ω) = false) :=
        fun h => hnot (hiff.mp h)
      simp only [hall, ↓reduceIte, Nat.cast_zero]
      rw [Set.indicator_of_notMem (show ω ∉ {ω | ¬ (geomContinuousProtocol.stoppingTime ω ≤ (T : ℕ∞))} from hnot)]
  have hsum_add :
      (∫⁻ ω, (geomContinuousProtocol.copiesBefore T ω : ENNReal) ∂(geomContinuousProtocol.pathMeasure S)) +
      (geomContinuousProtocol.pathMeasure S {ω | ¬ (geomContinuousProtocol.stoppingTime ω ≤ (T : ℕ∞))}) =
      ∫⁻ ω, (geomContinuousProtocol.copiesBefore (T + 1) ω : ENNReal) ∂(geomContinuousProtocol.pathMeasure S) := by
    have hcompl_meas : MeasurableSet
        {ω : Path geomContinuousProtocol.Ω | ¬ (geomContinuousProtocol.stoppingTime ω ≤ (T : ℕ∞))} :=
      (geomContinuousProtocol.measurableSet_halt_le T).compl
    have hmeas_cb : Measurable (fun ω : Path geomContinuousProtocol.Ω =>
        (geomContinuousProtocol.copiesBefore T ω : ENNReal)) :=
      measurable_from_top.comp (Finset.measurable_sum (Finset.range T)
        fun t _ => geomContinuousProtocol.measurable_stepCopies t)
    rw [← lintegral_indicator_one hcompl_meas]
    simp_rw [← hstep_ind]
    rw [← lintegral_add_left hmeas_cb]
    refine lintegral_congr fun ω => ?_
    simp [MeasurableAdaptiveProtocol.copiesBefore, Finset.sum_range_succ, Nat.cast_add]
  rw [hcopies_eq T, hcopies_eq (T + 1), Finset.sum_range_succ] at hsum_add
  have hfin_sum : (∑ k ∈ Finset.range T, (1 / 2 : ENNReal) ^ k) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun k _ => ENNReal.pow_ne_top (by norm_num)
  exact (ENNReal.add_right_inj hfin_sum).mp hsum_add

/-- `geomContinuousProtocol` terminates almost surely (`Pr[τ < ⊤] = 1`), has strictly positive
    tail at every finite horizon `T`, and has exact finite expected copy count `= 2`! -/
theorem geomContinuousProtocol_regression (ρ : MState (QubitVec 1)) :
    (∀ T : ℕ, 0 < geomContinuousProtocol.pathMeasure (AdaptiveBatchProtocol.iidSupply ρ)
        {ω | ¬ (geomContinuousProtocol.stoppingTime ω ≤ (T : ℕ∞))}) ∧
    geomContinuousProtocol.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ) ∧
    geomContinuousProtocol.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ) ∧
    geomContinuousProtocol.expectedCopies ρ = 2 := by
  let S := AdaptiveBatchProtocol.iidSupply (B := 1) ρ
  have htc := geomContinuousProtocol_tail_and_copies ρ
  have hpos : ∀ T : ℕ, 0 < geomContinuousProtocol.pathMeasure S
      {ω | ¬ (geomContinuousProtocol.stoppingTime ω ≤ (T : ℕ∞))} := fun T => by
    rw [(htc T).1]
    exact ENNReal.pow_pos (by norm_num) T
  have hterm : geomContinuousProtocol.terminatesAS S := by
    unfold MeasurableAdaptiveProtocol.terminatesAS
    have hmono : Monotone (fun T : ℕ =>
        ({ω : Path geomContinuousProtocol.Ω | geomContinuousProtocol.stoppingTime ω ≤ (T : ℕ∞)} :
          Set (Path geomContinuousProtocol.Ω))) :=
      fun _ _ hT _ h => Set.mem_ofPred.mpr (le_trans (Set.mem_ofPred.mp h) (Nat.cast_le.mpr hT))
    rw [geomContinuousProtocol.haltSet_eq_iUnion, hmono.measure_iUnion]
    have hle1 : (⨆ T' : ℕ, geomContinuousProtocol.pathMeasure S
        {ω | geomContinuousProtocol.stoppingTime ω ≤ (T' : ℕ∞)}) ≤ 1 :=
      iSup_le fun T => (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have hne_top : (⨆ T' : ℕ, geomContinuousProtocol.pathMeasure S
        {ω | geomContinuousProtocol.stoppingTime ω ≤ (T' : ℕ∞)}) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hle1
    apply le_antisymm hle1
    rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top hne_top, ENNReal.toReal_one]
    apply le_of_forall_pos_le_add
    intro ε hε
    have htend : Filter.Tendsto (fun T : ℕ => ((1 / 2 : ℝ) ^ T)) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rcases (Metric.tendsto_atTop.mp htend ε hε) with ⟨T, hT⟩
    have hT0 := hT T (le_refl T)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hT0
    have hcompl := measure_add_measure_compl (geomContinuousProtocol.measurableSet_halt_le T)
      (μ := geomContinuousProtocol.pathMeasure S)
    rw [measure_univ] at hcompl
    have htailT : geomContinuousProtocol.pathMeasure S
        {ω | geomContinuousProtocol.stoppingTime ω ≤ (T : ℕ∞)}ᶜ = (1 / 2 : ENNReal) ^ T := (htc T).1
    rw [htailT] at hcompl
    have hsum := congrArg ENNReal.toReal hcompl
    rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.pow_ne_top (by simp)), ENNReal.toReal_one,
      ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at hsum
    have hsup_ge : (geomContinuousProtocol.pathMeasure S
        {ω | geomContinuousProtocol.stoppingTime ω ≤ (T : ℕ∞)}).toReal ≤
        (⨆ T' : ℕ, geomContinuousProtocol.pathMeasure S
          {ω | geomContinuousProtocol.stoppingTime ω ≤ (T' : ℕ∞)}).toReal :=
      ENNReal.toReal_mono hne_top
        (le_iSup (fun T' : ℕ => geomContinuousProtocol.pathMeasure S
          {ω | geomContinuousProtocol.stoppingTime ω ≤ (T' : ℕ∞)}) T)
    linarith
  have hexp_enn : geomContinuousProtocol.expectedCopiesENN S = 2 := by
    rw [geomContinuousProtocol.expectedCopiesENN_eq_iSup S]
    have h2 : ∀ T : ℕ,
        ∫⁻ ω, (geomContinuousProtocol.copiesBefore T ω : ENNReal) ∂(geomContinuousProtocol.pathMeasure S) =
          ∑ k ∈ Finset.range T, (1 / 2 : ENNReal) ^ k := fun T => (htc T).2
    simp_rw [h2]
    rw [← ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_geometric]
    have hhalf_add : (1 : ENNReal) = (1 / 2 : ENNReal) + (1 / 2 : ENNReal) := by
      rw [one_div, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp)]
    have hhalf_ne : (1 / 2 : ENNReal) ≠ ⊤ := by simp
    have hsub_half : (1 : ENNReal) - (1 / 2 : ENNReal) = (1 / 2 : ENNReal) :=
      calc (1 : ENNReal) - (1 / 2 : ENNReal)
          = ((1 / 2 : ENNReal) + (1 / 2 : ENNReal)) - (1 / 2 : ENNReal) := by rw [← hhalf_add]
        _ = (1 / 2 : ENNReal) := ENNReal.add_sub_cancel_right hhalf_ne
    rw [hsub_half, one_div, inv_inv]
  refine ⟨hpos, hterm, ?_, ?_⟩
  · unfold MeasurableAdaptiveProtocol.hasFiniteCopies; rw [hexp_enn]; norm_num
  · unfold MeasurableAdaptiveProtocol.expectedCopies MeasurableAdaptiveProtocol.expectedCopiesSupply
    rw [hexp_enn]; exact ENNReal.toReal_ofNat 2

/-- **End-to-End Transfer Regression Test on `geomContinuousProtocol` (Item 12 Check):**
    Applies `measurable_to_finite_transfer` directly to `geomContinuousProtocol` (continuous
    atomless outcome space `ℝ` + unbounded geometric stopping time `τ ~ Geom(1/2)` with
    `∀ T, Pr[τ > T] = 2^{-T} > 0`), obtaining a finite-alphabet, finite-horizon
    `P_fin : AdaptiveBatchProtocol (QubitVec 1) ℝ 1` matching any finite family of measurable
    output events within `η` and with `P_fin.expectedCopies (ρ i) ≤ 2 + η`! -/
theorem geomContinuousProtocol_transfer_regression {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : ι → MState (QubitVec 1)) (E : ι → Set ℝ) (hE : ∀ i, MeasurableSet (E i))
    {η : ℝ} (hη : 0 < η) :
    ∃ P_fin : AdaptiveBatchProtocol (QubitVec 1) ℝ 1,
      ∀ i : ι,
        |@probEvent _ _ (P_fin.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) -
          geomContinuousProtocol.eventProb (AdaptiveBatchProtocol.iidSupply (ρ i)) (E i)| ≤ η ∧
        P_fin.expectedCopies (ρ i) ≤ 2 + η := by
  have hreg := fun i => geomContinuousProtocol_regression (ρ i)
  rcases geomContinuousProtocol.measurable_to_finite_transfer
      (fun i => AdaptiveBatchProtocol.iidSupply (ρ i)) E hE
      (fun i => (hreg i).2.1) (fun i => (hreg i).2.2.1) hη with ⟨P_fin, hP_fin⟩
  refine ⟨P_fin, fun i => ?_⟩
  rcases hP_fin i with ⟨hp, hc⟩
  refine ⟨hp, ?_⟩
  have h2 : geomContinuousProtocol.expectedCopiesSupply (AdaptiveBatchProtocol.iidSupply (ρ i)) = 2 :=
    (hreg i).2.2.2
  rw [h2] at hc
  exact hc

end ContinuousRegressionTest

end WUP.LowerBounds



