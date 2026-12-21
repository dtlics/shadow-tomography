/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

WUP.GeneralTomography.SharpRetainedH3:
Complete Item 08 (`H.3 · Main 2 retained · B`) formalization:
- Section 1: True Multi-Pulse Adjacent-Layer Compression Error (`app_keep.tex:245–252`)
  - Exact layer-occupation Cauchy-Schwarz block-norm bound `≤ b_* √(4096 M m)` for `keepPulseHRef`
    on arbitrary evolving/entangled data-reference registers `((Fin B → d_reg) × ref)`.
  - Exact multi-pulse Duhamel composition across ALL `T` distinct adjacent-layer pulses AND
    the final tail:
      `‖ψ_ex(k) - ψ_cp(k)‖ ≤ T * (1 + 2 * b_* * √(4096 * P * M)) * 2^(-P)`.
  - Mixed/entangled TV bound `twoBank_vs_uncompressed_tvDist_le` linking `twoBankRunState`
    with `compBankReadoutPOVM` to `uncompressedTLayerState` with `keepCountPOVM`.
- Section 2: Sharp Retained-Batch Stage & Unified Main 2 Theorems
  - `SharpRetainedSpaceBreakdown` explicitly separating `dataQubits` from `extraAuxQubits =
    2 * (M + P_comp) + ancQubits` (`O(S + M + log(M / ε))`, eliminating `T * M * clog(N + 1)`
    and `M * log²(M / ε)`).
  - `sharpRetainedStageCosted` running `cleanTwoBankSeqPOVM` on `TwoBankSpace` and updating
    signs via certified denominator-cleared Word-RAM `ramKeepPeelingUpdate`.
  - Unified `thm_sharp_retained_H3_single_run` and `thm_sharp_retained_H3_main2` tying batch
    size, executed copies, separated `dataWidth` + sharp `extraAuxWidth = O(S + M + log(M / ε))`,
    Clifford+T gate count `Õ(M² S / ε + M n / ε²)` separately from total work, uniform TV
    to the base Theorem A.1 ideal law, and unconditional accuracy `∀ ρ, fail ≤ δ` to the
    exact same implemented protocol.
- Section 3: Kernel-Verified Item 08 Acceptance Regression Suite (`regression_item08_sharp_retained_all_checks`)
-/

import WUP.GeneralTomography.SharpRetainedH3Core
import WUP.GeneralTomography.CompiledMain

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

namespace WUP.GeneralTomography

noncomputable section

/-! ## Section 1: Multi-Pulse Adjacent-Layer Compression Error (`app_keep.tex:245–252`) -/

section MultiPulseCompression

open scoped Matrix.Norms.L2Operator

/-- Sequential uncompressed `T`-layer evolution of `ρ_DR ⊗ |0⟩⟨0|_{KeepCnt}` through pulses `0..k-1`. -/
def uncompressedTLayerState (B : ℕ) {M T N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ)
    (ρ_DR : MState ((Fin B → d_reg) × ref)) :
    (k : ℕ) → k ≤ T → MState (((Fin B → d_reg) × ref) × KeepCnt T M N)
  | 0, _ => ρ_DR ⊗ᴹ MState.pure (keepCounterKet0 T M N)
  | k + 1, hk =>
      let H := keepPulseHRef B (N := N) (ref := ref) S ⟨k, hk⟩ (β k)
      mstateConj (unitaryEvol H (t k)) (unitaryEvol_unitary H (t k))
        (uncompressedTLayerState B (N := N) (ref := ref) S β t ρ_DR k (Nat.le_of_succ_le hk))

/-- Initial pure vector `ψ_DR ⊗ |0⟩_{KeepCnt}` on `((Fin B → d_reg) × ref) × KeepCnt T M N`. -/
def initKeepRefVec {B M T N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (ψ_DR : EuclideanSpace ℂ ((Fin B → d_reg) × ref)) :
    EuclideanSpace ℂ (((Fin B → d_reg) × ref) × KeepCnt T M N) :=
  WithLp.toLp 2 fun p => ψ_DR.ofLp p.1 * (keepCounterKet0 T M N).vec p.2

lemma norm_initKeepRefVec {B M T N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (ψ_DR : EuclideanSpace ℂ ((Fin B → d_reg) × ref)) :
    ‖initKeepRefVec (T := T) (M := M) (N := N) ψ_DR‖ = ‖ψ_DR‖ := by
  have hsq : ‖initKeepRefVec (T := T) (M := M) (N := N) ψ_DR‖ ^ 2 = ‖ψ_DR‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hterm : ∀ c : KeepCnt T M N,
        ‖(initKeepRefVec (T := T) (M := M) (N := N) ψ_DR).ofLp (x, c)‖ ^ 2 =
        ‖ψ_DR.ofLp x‖ ^ 2 * ‖(keepCounterKet0 T M N).vec c‖ ^ 2 := fun c => by
      simp [initKeepRefVec, mul_pow]
    simp_rw [hterm, ← Finset.mul_sum, (keepCounterKet0 T M N).normalized', mul_one]
  nlinarith [norm_nonneg (initKeepRefVec (T := T) (M := M) (N := N) ψ_DR), norm_nonneg ψ_DR]

/-- Uncompressed `T`-layer pure-state vector after `k ≤ T` pulses. -/
def uncompressedTLayerVec (B : ℕ) {M T N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ)
    (ψ_DR : EuclideanSpace ℂ ((Fin B → d_reg) × ref)) :
    (k : ℕ) → k ≤ T → EuclideanSpace ℂ (((Fin B → d_reg) × ref) × KeepCnt T M N)
  | 0, _ => initKeepRefVec ψ_DR
  | k + 1, hk =>
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (unitaryEvol (keepPulseHRef B (N := N) (ref := ref) S ⟨k, hk⟩ (β k)) (t k))
        (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR k (Nat.le_of_succ_le hk))

/-- Projected (`Q_all`-truncated) `T`-layer pure-state vector after `k ≤ T` pulses. -/
def projectedTLayerVec (B : ℕ) {M T N P : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ)
    (ψ_DR : EuclideanSpace ℂ ((Fin B → d_reg) × ref)) :
    (k : ℕ) → k ≤ T → EuclideanSpace ℂ (((Fin B → d_reg) × ref) × KeepCnt T M N)
  | 0, _ => initKeepRefVec ψ_DR
  | k + 1, hk =>
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (unitaryEvol (keepPulseHRefProj B (P := P) (N := N) (ref := ref) S ⟨k, hk⟩ (β k)) (t k))
        (projectedTLayerVec B (P := P) (N := N) (ref := ref) S β t ψ_DR k (Nat.le_of_succ_le hk))

lemma norm_uncompressedTLayerVec (B : ℕ) {M T N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ)
    (ψ_DR : EuclideanSpace ℂ ((Fin B → d_reg) × ref)) :
    ∀ (k : ℕ) (hk : k ≤ T),
      ‖uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR k hk‖ = ‖ψ_DR‖
  | 0, _ => norm_initKeepRefVec ψ_DR
  | k + 1, hk => by
      simp only [uncompressedTLayerVec]
      rw [norm_toEuclideanCLM_unitary (unitaryEvol_unitary _ _)]
      exact norm_uncompressedTLayerVec B S β t ψ_DR k (Nat.le_of_succ_le hk)

lemma norm_projectedTLayerVec (B : ℕ) {M T N P : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ)
    (ψ_DR : EuclideanSpace ℂ ((Fin B → d_reg) × ref)) :
    ∀ (k : ℕ) (hk : k ≤ T),
      ‖projectedTLayerVec B (P := P) (N := N) (ref := ref) S β t ψ_DR k hk‖ = ‖ψ_DR‖
  | 0, _ => norm_initKeepRefVec ψ_DR
  | k + 1, hk => by
      simp only [projectedTLayerVec]
      rw [norm_toEuclideanCLM_unitary (unitaryEvol_unitary _ _)]
      exact norm_projectedTLayerVec B S β t ψ_DR k (Nat.le_of_succ_le hk)

/-- Layer-`l` total occupation level function on `((Fin B → d_reg) × ref) × KeepCnt T M N`. -/
def layerLevel {B M T N : ℕ} {d_reg ref : Type} (l : Fin T)
    (p : ((Fin B → d_reg) × ref) × KeepCnt T M N) : ℕ :=
  keepLayerTotal l p.2

private lemma norm_kron_one_right_le {α ref : Type}
    [Fintype α] [DecidableEq α] [Fintype ref] [DecidableEq ref]
    (A : Matrix α α ℂ) :
    ‖A ⊗ₖ (1 : Matrix ref ref ℂ)‖ ≤ ‖A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix ref ref ℂ)) v‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    let vr : EuclideanSpace ℂ α := WithLp.toLp 2 fun x => v.ofLp (x, r)
    have hL : (∑ x : α, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix ref ref ℂ)) v).ofLp (x, r)‖ ^ 2) =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A vr‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 2
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Fintype.sum_prod_type, vr]
      rw [Finset.sum_comm, Finset.sum_eq_single r]
      · simp
      · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
      · simp
    have hR : (∑ x : α, ‖v.ofLp (x, r)‖ ^ 2) = ‖vr‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
    rw [hL, hR]
    have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) A) vr
    rw [Matrix.l2_opNorm_toEuclideanCLM] at hle
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A vr), norm_nonneg A, norm_nonneg vr]
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix ref ref ℂ)) v),
    mul_nonneg (norm_nonneg A) (norm_nonneg v)]

private lemma counterZ_entry_bound (N : ℕ) (r : ℝ) (_hr : 0 ≤ r) (a b : Fin (N + 1)) :
    (a.val = b.val + 1 → ‖counterZ N r a b‖ ≤ Real.sqrt (r * (a.val : ℝ))) ∧
    (a.val + 1 = b.val → ‖counterZ N r a b‖ ≤ Real.sqrt (r * (b.val : ℝ))) ∧
    (a.val ≠ b.val + 1 → a.val + 1 ≠ b.val → counterZ N r a b = 0) := by
  have hdef : counterZ N r a b =
      (if a.val + 1 = b.val then (Real.sqrt (r * (b.val : ℝ)) : ℂ) else 0) +
      (if b.val + 1 = a.val then (Real.sqrt (r * (a.val : ℝ)) : ℂ) else 0) := by
    simp only [counterZ, Matrix.add_apply, Matrix.conjTranspose_apply, counterAnn, Matrix.of_apply]
    congr 1; split_ifs <;> simp
  refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · have hne : a.val + 1 ≠ b.val := by omega
    rw [hdef, ite_eq_right hne, ite_eq_left h.symm, zero_add, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · have hne : b.val + 1 ≠ a.val := by omega
    rw [hdef, ite_eq_left h, ite_eq_right hne, add_zero, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · rw [hdef, ite_eq_right h2, ite_eq_right (Ne.symm h1), add_zero]

private lemma counterY_entry_bound (N : ℕ) (r : ℝ) (_hr : 0 ≤ r) (a b : Fin (N + 1)) :
    (a.val = b.val + 1 → ‖counterY N r a b‖ ≤ Real.sqrt (r * (a.val : ℝ))) ∧
    (a.val + 1 = b.val → ‖counterY N r a b‖ ≤ Real.sqrt (r * (b.val : ℝ))) ∧
    (a.val ≠ b.val + 1 → a.val + 1 ≠ b.val → counterY N r a b = 0) := by
  have hdef : counterY N r a b =
      Complex.I * ((if a.val + 1 = b.val then (Real.sqrt (r * (b.val : ℝ)) : ℂ) else 0) -
        (if b.val + 1 = a.val then (Real.sqrt (r * (a.val : ℝ)) : ℂ) else 0)) := by
    simp only [counterY, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
      counterAnn, Matrix.of_apply, smul_eq_mul]
    congr 2; split_ifs <;> simp
  refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · have hne : a.val + 1 ≠ b.val := by omega
    rw [hdef, ite_eq_right hne, ite_eq_left h.symm, zero_sub, norm_mul, Complex.norm_I, one_mul,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · have hne : b.val + 1 ≠ a.val := by omega
    rw [hdef, ite_eq_left h, ite_eq_right hne, sub_zero, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · rw [hdef, ite_eq_right h2, ite_eq_right (Ne.symm h1), sub_self, mul_zero]

private lemma keepLayerTotal_update_dec {T M N : ℕ} (l : Fin T) (c : KeepCnt T M N) (i : Fin M)
    (hpos : 0 < (c (l, i)).val) :
    keepLayerTotal l (Function.update c (l, i) ⟨(c (l, i)).val - 1, by omega⟩) + 1 =
      keepLayerTotal l c := by
  unfold keepLayerTotal
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∑ i' ∈ Finset.univ.erase i,
      (Function.update c (l, i) ⟨(c (l, i)).val - 1, by omega⟩ (l, i')).val =
      ∑ i' ∈ Finset.univ.erase i, (c (l, i')).val := by
    refine Finset.sum_congr rfl fun i' hi' => ?_
    have hne : ((l, i') : Fin T × Fin M) ≠ (l, i) := fun h => (Finset.mem_erase.mp hi').1 (congrArg Prod.snd h)
    rw [Function.update_of_ne hne]
  rw [hrest, Function.update_self]
  dsimp only; omega

private lemma keepLayerTotal_eq_of_siteOp_other {T M N : ℕ} {l j' : Fin T} (hne : l ≠ j')
    (i : Fin M) {c₁ c₂ : KeepCnt T M N} (hrest : ∀ q : Fin T × Fin M, q ≠ (j', i) → c₁ q = c₂ q) :
    keepLayerTotal l c₁ = keepLayerTotal l c₂ := by
  unfold keepLayerTotal
  refine Finset.sum_congr rfl fun i' _ => ?_
  have hqp : ((l, i') : Fin T × Fin M) ≠ (j', i) := fun h => hne (congrArg Prod.fst h)
  rw [hrest (l, i') hqp]

private lemma keepLayerTotal_diff_siteOp {T M N : ℕ} (l : Fin T) (i : Fin M)
    {c₁ c₂ : KeepCnt T M N} (hrest : ∀ q : Fin T × Fin M, q ≠ (l, i) → c₁ q = c₂ q) :
    keepLayerTotal l c₁ + (c₂ (l, i)).val = keepLayerTotal l c₂ + (c₁ (l, i)).val := by
  unfold keepLayerTotal
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsum : ∑ i' ∈ Finset.univ.erase i, (c₁ (l, i')).val =
      ∑ i' ∈ Finset.univ.erase i, (c₂ (l, i')).val := by
    refine Finset.sum_congr rfl fun i' hi' => ?_
    have hne : ((l, i') : Fin T × Fin M) ≠ (l, i) := fun h => (Finset.mem_erase.mp hi').1 (congrArg Prod.snd h)
    rw [hrest (l, i') hne]
  rw [hsum]; omega

/-- Per-observable norm bound for the shifted slice sum in `layer_siteOp_block_norm_le`. -/
private lemma layer_siteOp_per_i_sum_le {B M T N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (l : Fin T)
    (A_i : Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ)
    (hA_i : ‖A_i‖ ≤ 1)
    (v : EuclideanSpace ℂ (((Fin B → d_reg) × ref) × KeepCnt T M N))
    (m : ℕ) (i : Fin M) :
    ∑ c ∈ Finset.univ.filter (fun c : KeepCnt T M N => keepLayerTotal l c = m),
      ∑ x : (Fin B → d_reg) × ref,
        (if hpos : 0 < (c (l, i)).val then
          ‖∑ y : (Fin B → d_reg) × ref,
            A_i x y * v.ofLp (y, Function.update c (l, i) ⟨(c (l, i)).val - 1, by omega⟩)‖
        else 0) ^ 2 ≤ ‖v‖ ^ 2 := by
  let S_pos := (Finset.univ.filter (fun c : KeepCnt T M N => keepLayerTotal l c = m)).filter
    (fun c : KeepCnt T M N => 0 < (c (l, i)).val)
  let f_dec : KeepCnt T M N → KeepCnt T M N := fun c =>
    if hpos : 0 < (c (l, i)).val then
      Function.update c (l, i) ⟨(c (l, i)).val - 1, by omega⟩
    else c
  have hfilt :
      (∑ c ∈ Finset.univ.filter (fun c : KeepCnt T M N => keepLayerTotal l c = m),
        ∑ x : (Fin B → d_reg) × ref,
          (if hpos : 0 < (c (l, i)).val then
            ‖∑ y : (Fin B → d_reg) × ref,
              A_i x y * v.ofLp (y, Function.update c (l, i) ⟨(c (l, i)).val - 1, by omega⟩)‖
          else 0) ^ 2) =
      ∑ c ∈ S_pos,
        ∑ x : (Fin B → d_reg) × ref,
          (if hpos : 0 < (c (l, i)).val then
            ‖∑ y : (Fin B → d_reg) × ref,
              A_i x y * v.ofLp (y, Function.update c (l, i) ⟨(c (l, i)).val - 1, by omega⟩)‖
          else 0) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot => ?_
    have h0 : ¬ 0 < (c (l, i)).val := fun hp => hnot (Finset.mem_filter.mpr ⟨hc, hp⟩)
    refine Finset.sum_eq_zero fun x _ => by rw [dite_eq_right h0]; simp
  rw [hfilt]
  have hper_c : ∀ c ∈ S_pos,
      ∑ x : (Fin B → d_reg) × ref,
        (if hpos : 0 < (c (l, i)).val then
          ‖∑ y : (Fin B → d_reg) × ref,
            A_i x y * v.ofLp (y, Function.update c (l, i) ⟨(c (l, i)).val - 1, by omega⟩)‖
        else 0) ^ 2 ≤
      ∑ y : (Fin B → d_reg) × ref, ‖v.ofLp (y, f_dec c)‖ ^ 2 := by
    intro c hc
    have hpos : 0 < (c (l, i)).val := (Finset.mem_filter.mp hc).2
    let vc : EuclideanSpace ℂ ((Fin B → d_reg) × ref) :=
      WithLp.toLp 2 fun y => v.ofLp (y, f_dec c)
    have hL : (∑ x : (Fin B → d_reg) × ref,
          (if hpos : 0 < (c (l, i)).val then
            ‖∑ y : (Fin B → d_reg) × ref,
              A_i x y * v.ofLp (y, Function.update c (l, i) ⟨(c (l, i)).val - 1, by omega⟩)‖
          else 0) ^ 2) =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A_i vc‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [dite_eq_left hpos]
      dsimp only [vc, f_dec]
      rw [dite_eq_left hpos]
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    have hR : (∑ y : (Fin B → d_reg) × ref, ‖v.ofLp (y, f_dec c)‖ ^ 2) = ‖vc‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    rw [hL, hR]
    have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) A_i) vc
    rw [Matrix.l2_opNorm_toEuclideanCLM] at hle
    have hle1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A_i vc‖ ≤ ‖vc‖ :=
      hle.trans (by nlinarith [hA_i, norm_nonneg vc])
    exact pow_le_pow_left₀ (norm_nonneg _) hle1 2
  have hinj : Set.InjOn f_dec (S_pos : Set (KeepCnt T M N)) := by
    intro c₁ hc₁ c₂ hc₂ heq
    have hp1 : 0 < (c₁ (l, i)).val := (Finset.mem_filter.mp hc₁).2
    have hp2 : 0 < (c₂ (l, i)).val := (Finset.mem_filter.mp hc₂).2
    dsimp only [f_dec] at heq
    rw [dite_eq_left hp1, dite_eq_left hp2] at heq
    funext q
    by_cases hq : q = (l, i)
    · subst hq
      have hval := congrFun heq (l, i)
      rw [Function.update_self, Function.update_self] at hval
      have hv := congrArg Fin.val hval
      dsimp only at hv; ext; omega
    · have hval := congrFun heq q
      rwa [Function.update_of_ne hq, Function.update_of_ne hq] at hval
  have himg : (∑ c' ∈ S_pos.image f_dec, ∑ y : (Fin B → d_reg) × ref, ‖v.ofLp (y, c')‖ ^ 2) =
      ∑ c ∈ S_pos, ∑ y : (Fin B → d_reg) × ref, ‖v.ofLp (y, f_dec c)‖ ^ 2 :=
    Finset.sum_image (f := fun c' : KeepCnt T M N => ∑ y : (Fin B → d_reg) × ref, ‖v.ofLp (y, c')‖ ^ 2)
      (g := f_dec) (fun a ha b hb h => hinj ha hb h)
  calc ∑ c ∈ S_pos,
        ∑ x : (Fin B → d_reg) × ref,
          (if hpos : 0 < (c (l, i)).val then
            ‖∑ y : (Fin B → d_reg) × ref,
              A_i x y * v.ofLp (y, Function.update c (l, i) ⟨(c (l, i)).val - 1, by omega⟩)‖
          else 0) ^ 2
      ≤ ∑ c ∈ S_pos, ∑ y : (Fin B → d_reg) × ref, ‖v.ofLp (y, f_dec c)‖ ^ 2 :=
        Finset.sum_le_sum hper_c
    _ = ∑ c' ∈ S_pos.image f_dec, ∑ y : (Fin B → d_reg) × ref, ‖v.ofLp (y, c')‖ ^ 2 :=
        himg.symm
    _ ≤ ∑ c' : KeepCnt T M N, ∑ y : (Fin B → d_reg) × ref, ‖v.ofLp (y, c')‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]

/-- **Exact Cauchy-Schwarz Layer-Transition Block-Norm Bound (`app_keep.tex:245–252`):**
    For any `M` data-reference operators `A_op i` with `‖A_op i‖ ≤ 1` and any tridiagonal
    single-counter operator `O` with `‖O a b‖ ≤ √(4096 a)` on upward steps `a = b + 1`,
    the `(m - 1) → m` layer-`l` transition block of `∑_i A_op i ⊗ siteOp (l, i) O` has
    exact L2 operator norm at most `√(4096 M) √m` (via Cauchy-Schwarz over `i : Fin M`!). -/
private lemma layer_siteOp_block_norm_le {B M T N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (l : Fin T)
    (A_op : Fin M → Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ)
    (hA : ∀ i, ‖A_op i‖ ≤ 1)
    (O : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hO_up : ∀ a b : Fin (N + 1), a.val = b.val + 1 → ‖O a b‖ ≤ Real.sqrt (4096 * (a.val : ℝ)))
    {m : ℕ} (hm : 1 ≤ m) :
    ‖projEq (layerLevel (B := B) (d_reg := d_reg) (ref := ref) l) m *
      (∑ i : Fin M, A_op i ⊗ₖ siteOp (l, i) O) *
      projEq (layerLevel (B := B) (d_reg := d_reg) (ref := ref) l) (m - 1)‖ ≤
      Real.sqrt (4096 * (M : ℝ)) * Real.sqrt (m : ℝ) := by
  let K_mat : Matrix (((Fin B → d_reg) × ref) × KeepCnt T M N)
                     (((Fin B → d_reg) × ref) × KeepCnt T M N) ℂ :=
    projEq (layerLevel l) m * (∑ i : Fin M, A_op i ⊗ₖ siteOp (l, i) O) * projEq (layerLevel l) (m - 1)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K_mat v‖ ^ 2 ≤
      (Real.sqrt (4096 * (M : ℝ)) * Real.sqrt (m : ℝ) * ‖v‖) ^ 2 := by
    have hcoeff_sq : (Real.sqrt (4096 * (M : ℝ)) * Real.sqrt (m : ℝ) * ‖v‖) ^ 2 =
        4096 * (m : ℝ) * ((M : ℝ) * ‖v‖ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    rw [hcoeff_sq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    -- Define the `i`-th lowered slice norm `w i c x`
    let w : Fin M → KeepCnt T M N → ((Fin B → d_reg) × ref) → ℝ := fun i c x =>
      if hpos : 0 < (c (l, i)).val then
        let c_dec : KeepCnt T M N := Function.update c (l, i) ⟨(c (l, i)).val - 1, by omega⟩
        ‖∑ y : (Fin B → d_reg) × ref, A_op i x y * v.ofLp (y, c_dec)‖
      else 0
    have hpt : ∀ (x : (Fin B → d_reg) × ref) (c : KeepCnt T M N),
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) K_mat v).ofLp (x, c)‖ ^ 2 ≤
          if keepLayerTotal l c = m then
            4096 * (m : ℝ) * ∑ i : Fin M, (w i c x) ^ 2
          else 0 := by
      intro x c
      by_cases hcm : keepLayerTotal l c = m
      · rw [ite_eq_left hcm]
        have hval : (Matrix.toEuclideanCLM (𝕜 := ℂ) K_mat v).ofLp (x, c) =
            ∑ i : Fin M,
              if hpos : 0 < (c (l, i)).val then
                let c_dec : KeepCnt T M N := Function.update c (l, i) ⟨(c (l, i)).val - 1, by omega⟩
                O (c (l, i)) ⟨(c (l, i)).val - 1, by omega⟩ *
                  ∑ y : (Fin B → d_reg) × ref, A_op i x y * v.ofLp (y, c_dec)
              else 0 := by
          simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, K_mat, projEq,
            Matrix.mul_diagonal, Matrix.diagonal_mul, layerLevel, hcm, ↓reduceIte, one_mul,
            Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          by_cases hpos : 0 < (c (l, i)).val
          · rw [dite_eq_left hpos]
            let c_dec : KeepCnt T M N := Function.update c (l, i) ⟨(c (l, i)).val - 1, by omega⟩
            have hc_dec_tot : keepLayerTotal l c_dec = m - 1 := by
              have h1 := keepLayerTotal_update_dec l c i hpos
              dsimp only [c_dec]; omega
            rw [Finset.sum_eq_single c_dec]
            · have hrest : ∀ q : Fin T × Fin M, q ≠ (l, i) → c q = c_dec q := fun q hq => by
                dsimp only [c_dec]; rw [Function.update_of_ne hq]
              have hsite : siteOp (l, i) O c c_dec = O (c (l, i)) ⟨(c (l, i)).val - 1, by omega⟩ := by
                rw [siteOp_apply, ite_eq_left hrest]; dsimp only [c_dec]; rw [Function.update_self]
              simp only [hc_dec_tot, ↓reduceIte, mul_one, hsite]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
            · intro c' _ hc'
              refine Finset.sum_eq_zero fun y _ => ?_
              by_cases hc'm : keepLayerTotal l c' = m - 1
              · simp only [hc'm, ↓reduceIte, mul_one]
                have hnot : ¬ ∀ q : Fin T × Fin M, q ≠ (l, i) → c q = c' q := by
                  intro hrest
                  apply hc'
                  have hdiff := keepLayerTotal_diff_siteOp l i hrest
                  funext q
                  by_cases hq : q = (l, i)
                  · subst hq; dsimp only [c_dec]; rw [Function.update_self]; ext; dsimp only; omega
                  · dsimp only [c_dec]; rw [Function.update_of_ne hq]; exact (hrest q hq).symm
                rw [siteOp_apply, ite_eq_right hnot, mul_zero, zero_mul]
              · simp [hc'm]
            · simp
          · rw [dite_eq_right hpos]
            refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun y _ => ?_
            by_cases hc'm : keepLayerTotal l c' = m - 1
            · simp only [hc'm, ↓reduceIte, mul_one]
              have hnot : ¬ ∀ q : Fin T × Fin M, q ≠ (l, i) → c q = c' q := by
                intro hrest
                have hdiff := keepLayerTotal_diff_siteOp l i hrest
                omega
              rw [siteOp_apply, ite_eq_right hnot, mul_zero, zero_mul]
            · simp [hc'm]
        rw [hval]
        have htri : ‖∑ i : Fin M,
              if hpos : 0 < (c (l, i)).val then
                let c_dec : KeepCnt T M N := Function.update c (l, i) ⟨(c (l, i)).val - 1, by omega⟩
                O (c (l, i)) ⟨(c (l, i)).val - 1, by omega⟩ *
                  ∑ y : (Fin B → d_reg) × ref, A_op i x y * v.ofLp (y, c_dec)
              else 0‖ ≤
            Real.sqrt 4096 * ∑ i : Fin M, Real.sqrt ((c (l, i)).val : ℝ) * w i c x := by
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hpos : 0 < (c (l, i)).val
          · rw [dite_eq_left hpos]; dsimp only [w]; rw [dite_eq_left hpos, norm_mul]
            have hO := hO_up (c (l, i)) ⟨(c (l, i)).val - 1, by omega⟩ (by dsimp only; omega)
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4096)] at hO
            calc ‖O (c (l, i)) ⟨(c (l, i)).val - 1, by omega⟩‖ * _
                ≤ (Real.sqrt 4096 * Real.sqrt ((c (l, i)).val : ℝ)) * _ :=
                  mul_le_mul_of_nonneg_right hO (norm_nonneg _)
              _ = Real.sqrt 4096 * (Real.sqrt ((c (l, i)).val : ℝ) * _) := by ring
          · rw [dite_eq_right hpos]; dsimp only [w]; rw [dite_eq_right hpos]; simp
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i : Fin M => Real.sqrt ((c (l, i)).val : ℝ)) (fun i : Fin M => w i c x)
        have hsum_c : ∑ i : Fin M, (Real.sqrt ((c (l, i)).val : ℝ)) ^ 2 = (m : ℝ) := by
          have h1 : ∀ i : Fin M, (Real.sqrt ((c (l, i)).val : ℝ)) ^ 2 = ((c (l, i)).val : ℝ) :=
            fun i => Real.sq_sqrt (Nat.cast_nonneg _)
          simp_rw [h1, ← Nat.cast_sum]
          exact_mod_cast hcm
        rw [hsum_c] at hcs
        have hnn_sum : 0 ≤ Real.sqrt 4096 * ∑ i : Fin M, Real.sqrt ((c (l, i)).val : ℝ) * w i c x :=
          mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun i _ =>
            mul_nonneg (Real.sqrt_nonneg _) (by dsimp only [w]; split_ifs <;> positivity))
        calc ‖_‖ ^ 2 ≤ (Real.sqrt 4096 * ∑ i : Fin M, Real.sqrt ((c (l, i)).val : ℝ) * w i c x) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = 4096 * (∑ i : Fin M, Real.sqrt ((c (l, i)).val : ℝ) * w i c x) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]
          _ ≤ 4096 * ((m : ℝ) * ∑ i : Fin M, (w i c x) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (by norm_num)
          _ = 4096 * (m : ℝ) * ∑ i : Fin M, (w i c x) ^ 2 := by ring
      · rw [ite_eq_right hcm]
        have h0 : (Matrix.toEuclideanCLM (𝕜 := ℂ) K_mat v).ofLp (x, c) = 0 := by
          simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, K_mat, projEq,
            Matrix.mul_diagonal, Matrix.diagonal_mul, layerLevel, hcm, ↓reduceIte, zero_mul,
            Finset.sum_const_zero]
        rw [h0]; simp
    have hper_i : ∀ i : Fin M,
        ∑ c ∈ Finset.univ.filter (fun c : KeepCnt T M N => keepLayerTotal l c = m),
          ∑ x : (Fin B → d_reg) × ref, (w i c x) ^ 2 ≤ ‖v‖ ^ 2 := fun i =>
      layer_siteOp_per_i_sum_le l (A_op i) (hA i) v m i
    calc ∑ x : (Fin B → d_reg) × ref, ∑ c : KeepCnt T M N,
            ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) K_mat v).ofLp (x, c)‖ ^ 2
        ≤ ∑ x : (Fin B → d_reg) × ref, ∑ c : KeepCnt T M N,
            if keepLayerTotal l c = m then 4096 * (m : ℝ) * ∑ i : Fin M, (w i c x) ^ 2 else 0 :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun c _ => hpt x c
      _ = 4096 * (m : ℝ) * ∑ i : Fin M,
            ∑ c ∈ Finset.univ.filter (fun c : KeepCnt T M N => keepLayerTotal l c = m),
              ∑ x : (Fin B → d_reg) × ref, (w i c x) ^ 2 := by
          rw [Finset.sum_comm]
          have h1 : ∀ c : KeepCnt T M N,
              (∑ x : (Fin B → d_reg) × ref,
                if keepLayerTotal l c = m then 4096 * (m : ℝ) * ∑ i : Fin M, (w i c x) ^ 2 else 0) =
              if keepLayerTotal l c = m then
                4096 * (m : ℝ) * ∑ i : Fin M, ∑ x : (Fin B → d_reg) × ref, (w i c x) ^ 2
              else 0 := fun c => by
            by_cases hcm : keepLayerTotal l c = m
            · simp only [hcm, ↓reduceIte, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
            · simp [hcm]
          simp_rw [h1, ← Finset.sum_filter, ← Finset.mul_sum]
          congr 1; rw [Finset.sum_comm]
      _ ≤ 4096 * (m : ℝ) * ∑ _i : Fin M, ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hper_i i) (by positivity)
      _ = 4096 * (m : ℝ) * ((M : ℝ) * ‖v‖ ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) K_mat v),
    show 0 ≤ Real.sqrt (4096 * (M : ℝ)) * Real.sqrt (m : ℝ) * ‖v‖ by positivity]

/-- `keepPulseHRef j β` is tridiagonal in `layerLevel l` for EVERY layer `l : Fin T`. -/
lemma keepPulseHRef_tridiag_layer (B : ℕ) {M T N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (j l : Fin T) (β : ℝ)
    (p q : ((Fin B → d_reg) × ref) × KeepCnt T M N)
    (hfar : layerLevel l p + 1 < layerLevel l q ∨ layerLevel l q + 1 < layerLevel l p) :
    (keepPulseHRef B (N := N) (ref := ref) S j β).mat p q = 0 := by
  have hZ0 : ∀ i : Fin M, siteOp (j, i) (counterZ N 4096) p.2 q.2 = 0 := fun i => by
    rw [siteOp_apply]
    by_cases hrest : ∀ q' : Fin T × Fin M, q' ≠ (j, i) → p.2 q' = q.2 q'
    · rw [ite_eq_left hrest]
      by_cases hlj : l = j
      · subst hlj
        have hdiff := keepLayerTotal_diff_siteOp l i hrest
        dsimp only [layerLevel] at hfar
        exact (counterZ_entry_bound N 4096 (by norm_num) _ _).2.2 (by omega) (by omega)
      · have heq := keepLayerTotal_eq_of_siteOp_other hlj i hrest
        dsimp only [layerLevel] at hfar; omega
    · exact ite_eq_right hrest
  have hY0 : ∀ (hj : 0 < j.val) (i : Fin M),
      siteOp ((⟨j.val - 1, by omega⟩ : Fin T), i) (counterY N 4096) p.2 q.2 = 0 := fun hj i => by
    rw [siteOp_apply]
    by_cases hrest : ∀ q' : Fin T × Fin M, q' ≠ ((⟨j.val - 1, by omega⟩ : Fin T), i) → p.2 q' = q.2 q'
    · rw [ite_eq_left hrest]
      by_cases hlj : l = (⟨j.val - 1, by omega⟩ : Fin T)
      · have hdiff := keepLayerTotal_diff_siteOp (⟨j.val - 1, by omega⟩ : Fin T) i hrest
        rw [hlj] at hfar; dsimp only [layerLevel] at hfar
        exact (counterY_entry_bound N 4096 (by norm_num) _ _).2.2 (by omega) (by omega)
      · have heq := keepLayerTotal_eq_of_siteOp_other hlj i hrest
        dsimp only [layerLevel] at hfar; omega
    · exact ite_eq_right hrest
  have hne_c : p.2 ≠ q.2 := fun h => by
    dsimp only [layerLevel] at hfar; rw [h] at hfar; omega
  change (((β : ℂ) • ∑ i : Fin M,
      ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
        (siteOp (j, i) (counterZ N 4096) +
          if hj : 0 < j.val then siteOp ((⟨j.val - 1, by omega⟩ : Fin T), i) (counterY N 4096) else 0)) -
    (((β ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
      ((batchAvgD B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
        (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ))) p q = 0
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.add_apply, Matrix.one_apply, hZ0, hne_c, ↓reduceIte, mul_zero, Finset.sum_const_zero,
    smul_zero, sub_zero]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
  by_cases hj : 0 < j.val
  · rw [dite_eq_left hj, hY0 hj i, add_zero, mul_zero]
  · rw [dite_eq_right hj]; simp

/-- `keepPulseHRef j β` commutes with `projGe (layerLevel l) m` whenever `l ∉ {j, j - 1}`. -/
lemma keepPulseHRef_comm_projGe_other (B : ℕ) {M T N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) {j l : Fin T}
    (hl1 : l ≠ j) (hl2 : 0 < j.val → l.val ≠ j.val - 1) (β : ℝ) (m : ℕ) :
    projGe (layerLevel (B := B) (d_reg := d_reg) (ref := ref) l) m *
      (keepPulseHRef B (N := N) (ref := ref) S j β).mat =
    (keepPulseHRef B (N := N) (ref := ref) S j β).mat *
      projGe (layerLevel (B := B) (d_reg := d_reg) (ref := ref) l) m := by
  ext p q
  simp only [projGe, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h1 : m ≤ layerLevel l p <;> by_cases h2 : m ≤ layerLevel l q
  · simp [h1, h2]
  · simp only [h1, h2, ↓reduceIte, one_mul, mul_zero]
    have hneq_tot : keepLayerTotal l p.2 ≠ keepLayerTotal l q.2 := by
      dsimp only [layerLevel] at h1 h2; omega
    have hZ0 : ∀ i : Fin M, siteOp (j, i) (counterZ N 4096) p.2 q.2 = 0 := fun i => by
      rw [siteOp_apply]
      have hnot : ¬ ∀ q' : Fin T × Fin M, q' ≠ (j, i) → p.2 q' = q.2 q' := fun h =>
        hneq_tot (keepLayerTotal_eq_of_siteOp_other hl1 i h)
      exact ite_eq_right hnot
    have hY0 : ∀ (hj : 0 < j.val) (i : Fin M),
        siteOp ((⟨j.val - 1, by omega⟩ : Fin T), i) (counterY N 4096) p.2 q.2 = 0 := fun hj i => by
      rw [siteOp_apply]
      have hne_prev : l ≠ ⟨j.val - 1, by omega⟩ := fun h => hl2 hj (congrArg Fin.val h)
      have hnot : ¬ ∀ q' : Fin T × Fin M, q' ≠ ((⟨j.val - 1, by omega⟩ : Fin T), i) → p.2 q' = q.2 q' := fun h =>
        hneq_tot (keepLayerTotal_eq_of_siteOp_other hne_prev i h)
      exact ite_eq_right hnot
    have hne_c : p.2 ≠ q.2 := fun h => hneq_tot (by rw [h])
    change (((β : ℂ) • ∑ i : Fin M,
        ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
          (siteOp (j, i) (counterZ N 4096) +
            if hj : 0 < j.val then siteOp ((⟨j.val - 1, by omega⟩ : Fin T), i) (counterY N 4096) else 0)) -
      (((β ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
        ((batchAvgD B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
          (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ))) p q = 0
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.add_apply, Matrix.one_apply, hZ0, hne_c, ↓reduceIte, mul_zero, Finset.sum_const_zero,
      smul_zero, sub_zero]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    by_cases hj : 0 < j.val
    · rw [dite_eq_left hj, hY0 hj i, add_zero, mul_zero]
    · rw [dite_eq_right hj]; simp
  · simp only [h1, h2, ↓reduceIte, zero_mul, mul_one]; symm
    have hneq_tot : keepLayerTotal l p.2 ≠ keepLayerTotal l q.2 := by
      dsimp only [layerLevel] at h1 h2; omega
    have hZ0 : ∀ i : Fin M, siteOp (j, i) (counterZ N 4096) p.2 q.2 = 0 := fun i => by
      rw [siteOp_apply]
      have hnot : ¬ ∀ q' : Fin T × Fin M, q' ≠ (j, i) → p.2 q' = q.2 q' := fun h =>
        hneq_tot (keepLayerTotal_eq_of_siteOp_other hl1 i h)
      exact ite_eq_right hnot
    have hY0 : ∀ (hj : 0 < j.val) (i : Fin M),
        siteOp ((⟨j.val - 1, by omega⟩ : Fin T), i) (counterY N 4096) p.2 q.2 = 0 := fun hj i => by
      rw [siteOp_apply]
      have hne_prev : l ≠ ⟨j.val - 1, by omega⟩ := fun h => hl2 hj (congrArg Fin.val h)
      have hnot : ¬ ∀ q' : Fin T × Fin M, q' ≠ ((⟨j.val - 1, by omega⟩ : Fin T), i) → p.2 q' = q.2 q' := fun h =>
        hneq_tot (keepLayerTotal_eq_of_siteOp_other hne_prev i h)
      exact ite_eq_right hnot
    have hne_c : p.2 ≠ q.2 := fun h => hneq_tot (by rw [h])
    change (((β : ℂ) • ∑ i : Fin M,
        ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
          (siteOp (j, i) (counterZ N 4096) +
            if hj : 0 < j.val then siteOp ((⟨j.val - 1, by omega⟩ : Fin T), i) (counterY N 4096) else 0)) -
      (((β ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
        ((batchAvgD B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
          (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ))) p q = 0
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.add_apply, Matrix.one_apply, hZ0, hne_c, ↓reduceIte, mul_zero, Finset.sum_const_zero,
      smul_zero, sub_zero]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    by_cases hj : 0 < j.val
    · rw [dite_eq_left hj, hY0 hj i, add_zero, mul_zero]
    · rw [dite_eq_right hj]; simp
  · simp [h1, h2]

/-- Exact `(m - 1) → m` layer-`l` transition block norm bound for `keepPulseHRef j β`. -/
lemma keepPulseHRef_layer_block_le (B : ℕ) {M T N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (hB : 0 < B) (S : Fin M → HermitianMat d_reg ℂ)
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 1)
    (j l : Fin T) {β b_star : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ b_star)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖projEq (layerLevel (B := B) (d_reg := d_reg) (ref := ref) l) m *
      (keepPulseHRef B (N := N) (ref := ref) S j β).mat *
      projEq (layerLevel (B := B) (d_reg := d_reg) (ref := ref) l) (m - 1)‖ ≤
      b_star * Real.sqrt (4096 * (M : ℝ)) * Real.sqrt (m : ℝ) := by
  let A_op : Fin M → Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ :=
    fun i => (batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)
  have hA : ∀ i, ‖A_op i‖ ≤ 1 := fun i =>
    (norm_kron_one_right_le (batchAvgA B S i).mat).trans
      (l2_opNorm_le_one_of_zero_le_le_one _ (batchAvgA_bounds hB S hS i).1 (batchAvgA_bounds hB S hS i).2.1)
  have hsub_zero : ∀ p q : ((Fin B → d_reg) × ref) × KeepCnt T M N,
      layerLevel l p = m → layerLevel l q = m - 1 → p.2 ≠ q.2 := fun p q h1 h2 h => by
    dsimp only [layerLevel] at h1 h2; rw [h] at h1; omega
  by_cases hlj : l = j
  · subst hlj
    have hmat_eq : projEq (layerLevel (B := B) (d_reg := d_reg) (ref := ref) l) m *
          (keepPulseHRef B (N := N) (ref := ref) S l β).mat *
          projEq (layerLevel (B := B) (d_reg := d_reg) (ref := ref) l) (m - 1) =
        (β : ℂ) • (projEq (layerLevel l) m *
          (∑ i : Fin M, A_op i ⊗ₖ siteOp (l, i) (counterZ N 4096)) *
          projEq (layerLevel l) (m - 1)) := by
      ext p q
      simp only [projEq, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
      by_cases h1 : layerLevel l p = m <;> by_cases h2 : layerLevel l q = m - 1
      · simp only [h1, h2, ↓reduceIte, one_mul, mul_one]
        have hne_c := hsub_zero p q h1 h2
        have hY0 : ∀ (hl : 0 < l.val) (i : Fin M),
            siteOp ((⟨l.val - 1, by omega⟩ : Fin T), i) (counterY N 4096) p.2 q.2 = 0 := fun hl i => by
          rw [siteOp_apply]
          have hne_prev : l ≠ ⟨l.val - 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hnot : ¬ ∀ q' : Fin T × Fin M, q' ≠ ((⟨l.val - 1, by omega⟩ : Fin T), i) → p.2 q' = q.2 q' := fun h => by
            have := keepLayerTotal_eq_of_siteOp_other hne_prev i h
            dsimp only [layerLevel] at h1 h2; omega
          exact ite_eq_right hnot
        change (((β : ℂ) • ∑ i : Fin M,
            A_op i ⊗ₖ (siteOp (l, i) (counterZ N 4096) +
              if hl : 0 < l.val then siteOp ((⟨l.val - 1, by omega⟩ : Fin T), i) (counterY N 4096) else 0)) -
          (((β ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
            ((batchAvgD B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
              (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ))) p q = _
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
          Matrix.add_apply, Matrix.one_apply, hne_c, ↓reduceIte, mul_zero, Finset.sum_const_zero,
          sub_zero, smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hl : 0 < l.val
        · rw [dite_eq_left hl, hY0 hl i, add_zero]
        · rw [dite_eq_right hl]; simp
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hmat_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ0]
    have hblk := layer_siteOp_block_norm_le l A_op hA (counterZ N 4096)
      (fun a b h => (counterZ_entry_bound N 4096 (by norm_num) a b).1 h) hm
    calc β * ‖_‖ ≤ β * (Real.sqrt (4096 * (M : ℝ)) * Real.sqrt (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hblk hβ0
      _ ≤ b_star * (Real.sqrt (4096 * (M : ℝ)) * Real.sqrt (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hβ (by positivity)
      _ = b_star * Real.sqrt (4096 * (M : ℝ)) * Real.sqrt (m : ℝ) := by ring
  · by_cases hprev : 0 < j.val ∧ l.val = j.val - 1
    · have hl_eq : (⟨j.val - 1, by omega⟩ : Fin T) = l := Fin.ext hprev.2.symm
      have hmat_eq : projEq (layerLevel (B := B) (d_reg := d_reg) (ref := ref) l) m *
            (keepPulseHRef B (N := N) (ref := ref) S j β).mat *
            projEq (layerLevel (B := B) (d_reg := d_reg) (ref := ref) l) (m - 1) =
          (β : ℂ) • (projEq (layerLevel l) m *
            (∑ i : Fin M, A_op i ⊗ₖ siteOp (l, i) (counterY N 4096)) *
            projEq (layerLevel l) (m - 1)) := by
        ext p q
        simp only [projEq, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
        by_cases h1 : layerLevel l p = m <;> by_cases h2 : layerLevel l q = m - 1
        · simp only [h1, h2, ↓reduceIte, one_mul, mul_one]
          have hne_c := hsub_zero p q h1 h2
          have hZ0 : ∀ i : Fin M, siteOp (j, i) (counterZ N 4096) p.2 q.2 = 0 := fun i => by
            rw [siteOp_apply]
            have hnot : ¬ ∀ q' : Fin T × Fin M, q' ≠ (j, i) → p.2 q' = q.2 q' := fun h => by
              have := keepLayerTotal_eq_of_siteOp_other hlj i h
              dsimp only [layerLevel] at h1 h2; omega
            exact ite_eq_right hnot
          change (((β : ℂ) • ∑ i : Fin M,
              A_op i ⊗ₖ (siteOp (j, i) (counterZ N 4096) +
                if hj : 0 < j.val then siteOp ((⟨j.val - 1, by omega⟩ : Fin T), i) (counterY N 4096) else 0)) -
            (((β ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
              ((batchAvgD B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
                (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ))) p q = _
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
            Matrix.add_apply, Matrix.one_apply, hZ0, hne_c, hprev.1, ↓reduceDIte, ↓reduceIte,
            zero_add, mul_zero, Finset.sum_const_zero, sub_zero, smul_eq_mul, hl_eq]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      rw [hmat_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ0]
      have hblk := layer_siteOp_block_norm_le l A_op hA (counterY N 4096)
        (fun a b h => (counterY_entry_bound N 4096 (by norm_num) a b).1 h) hm
      calc β * ‖_‖ ≤ β * (Real.sqrt (4096 * (M : ℝ)) * Real.sqrt (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hblk hβ0
        _ ≤ b_star * (Real.sqrt (4096 * (M : ℝ)) * Real.sqrt (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hβ (by positivity)
        _ = b_star * Real.sqrt (4096 * (M : ℝ)) * Real.sqrt (m : ℝ) := by ring
    · have hl2 : 0 < j.val → l.val ≠ j.val - 1 := fun hj h => hprev ⟨hj, h⟩
      have hzero : projEq (layerLevel (B := B) (d_reg := d_reg) (ref := ref) l) m *
          (keepPulseHRef B (N := N) (ref := ref) S j β).mat *
          projEq (layerLevel (B := B) (d_reg := d_reg) (ref := ref) l) (m - 1) = 0 := by
        ext p q
        simp only [projEq, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply]
        by_cases h1 : layerLevel l p = m <;> by_cases h2 : layerLevel l q = m - 1
        · simp only [h1, h2, ↓reduceIte, one_mul, mul_one]
          have hcomm := congrFun₂ (keepPulseHRef_comm_projGe_other B S hlj hl2 β m) p q
          simp only [projGe, Matrix.diagonal_mul, Matrix.mul_diagonal] at hcomm
          have hp_ge : m ≤ layerLevel l p := by omega
          have hq_lt : ¬ m ≤ layerLevel l q := by omega
          simpa [hp_ge, hq_lt] using hcomm
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      rw [hzero, norm_zero]
      have hb0 : 0 ≤ b_star := hβ0.trans hβ
      positivity

/-- Factorial tail inequality: if `64 * 4096 * b_*^2 * M ≤ P`, then
    `(2 * b_* * √(4096 * M))^P / √(P!) ≤ 2^(-P)`. -/
lemma occNorm_factorial_le_two_neg_pow {M P : ℕ} {b_star : ℝ} (_hb0 : 0 ≤ b_star)
    (hP_ge : (64 * 4096 : ℝ) * b_star ^ 2 * (M : ℝ) ≤ (P : ℝ)) :
    (2 * (b_star * Real.sqrt (4096 * (M : ℝ)))) ^ P / Real.sqrt (Nat.factorial P : ℝ) ≤
      (2 : ℝ) ^ (-(P : ℤ)) := by
  have hfact_pos : (0 : ℝ) < (Nat.factorial P : ℝ) := by exact_mod_cast Nat.factorial_pos P
  have hsqrt_pos : 0 < Real.sqrt (Nat.factorial P : ℝ) := Real.sqrt_pos.mpr hfact_pos
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  rw [_root_.zpow_neg, _root_.zpow_natCast, ← one_div, div_le_div_iff₀ hsqrt_pos h2pow_pos, one_mul]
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
    calc (Real.exp (1 / 3 : ℝ)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Real.exp_pos _).le h2 3
      _ < 4 := by norm_num
  have hfact_ge : ((P : ℝ) / 4) ^ P ≤ (Nat.factorial P : ℝ) := by
    have h1 : (P : ℝ) / 4 ≤ (P : ℝ) / Real.exp 1 := by
      rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) P) with h0 | hpos
      · rw [← h0]; simp
      · exact div_le_div_of_nonneg_left hpos.le (Real.exp_pos 1) hexp_lt4.le
    exact (pow_le_pow_left₀ (by positivity) h1 P).trans (nat_factorial_ge_div_exp_pow P)
  have hbase : (4 * (b_star * Real.sqrt (4096 * (M : ℝ)))) ^ 2 ≤ (P : ℝ) / 4 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [hP_ge]
  have hsq : ((2 * (b_star * Real.sqrt (4096 * (M : ℝ)))) ^ P * (2 : ℝ) ^ P) ^ 2 ≤
      (Real.sqrt (Nat.factorial P : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt hfact_pos.le, ← mul_pow,
      show 2 * (b_star * Real.sqrt (4096 * (M : ℝ))) * 2 = 4 * (b_star * Real.sqrt (4096 * (M : ℝ))) by ring,
      ← pow_mul, mul_comm P 2, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) hbase P).trans hfact_ge
  nlinarith [show 0 ≤ (2 * (b_star * Real.sqrt (4096 * (M : ℝ)))) ^ P * (2 : ℝ) ^ P by positivity,
    hsqrt_pos]

/-- Layer-`l` occupation vanishes identically before pulse `l` (`l.val ≥ k`). -/
private lemma uncompressedTLayerVec_future_zero (B : ℕ) {M T N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ)
    (ψ_DR : EuclideanSpace ℂ ((Fin B → d_reg) × ref)) :
    ∀ (k : ℕ) (hk : k ≤ T) (l : Fin T), k ≤ l.val →
      ∀ p : ((Fin B → d_reg) × ref) × KeepCnt T M N,
        layerLevel l p ≠ 0 →
        (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR k hk).ofLp p = 0 := by
  intro k
  induction k with
  | zero =>
      intro _ l _ p hp
      simp only [uncompressedTLayerVec, initKeepRefVec, keepCounterKet0]
      have hne : ¬ ∀ q : Fin T × Fin M, (p.2 q).val = 0 := fun h => by
        apply hp; dsimp only [layerLevel, keepLayerTotal]
        exact Finset.sum_eq_zero fun i _ => h (l, i)
      rw [ite_eq_right hne, mul_zero]
  | succ k ih =>
      intro hk l hkl
      have hl1 : l ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      have hl2 : 0 < k → l.val ≠ k - 1 := fun _ h => by omega
      have hcomm := keepPulseHRef_comm_projGe_other B (N := N) (ref := ref) S hl1 hl2 (β k) 1
      have hU_comm := unitaryEvol_intertwine _ _ _ hcomm (t k)
      have hprev_zero : occNorm (layerLevel l) 1
          (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR k (Nat.le_of_succ_le hk)) = 0 := by
        unfold occNorm
        have hvec0 : Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe (layerLevel l) 1)
            (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR k (Nat.le_of_succ_le hk)) = 0 := by
          ext p
          simp only [Matrix.ofLp_toEuclideanCLM, projGe, Matrix.mulVec_diagonal, PiLp.zero_apply]
          by_cases hp : 1 ≤ layerLevel l p
          · rw [ite_eq_left hp, one_mul]
            exact ih (Nat.le_of_succ_le hk) l (by omega) p (by omega)
          · rw [ite_eq_right hp, zero_mul]
        rw [hvec0, norm_zero]
      have hnow_zero : occNorm (layerLevel l) 1
          (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR (k + 1) hk) = 0 := by
        unfold occNorm
        simp only [uncompressedTLayerVec]
        rw [← toEuclideanCLM_mul, hU_comm, toEuclideanCLM_mul,
          norm_toEuclideanCLM_unitary (unitaryEvol_unitary _ _)]
        exact hprev_zero
      intro p hp
      have h1 : 1 ≤ layerLevel l p := by omega
      have hnorm0 : Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe (layerLevel l) 1)
          (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR (k + 1) hk) = 0 :=
        norm_eq_zero.mp hnow_zero
      have hval := congrArg (fun v : EuclideanSpace ℂ _ => v.ofLp p) hnorm0
      simp only [Matrix.ofLp_toEuclideanCLM, projGe, Matrix.mulVec_diagonal, h1, ↓reduceIte,
        one_mul, PiLp.zero_apply] at hval
      exact hval

/-- Every layer `l` after pulse `j` (for `j.val > l.val + 1`) has frozen `occNorm`. -/
private lemma uncompressedTLayerVec_past_const (B : ℕ) {M T N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ)
    (ψ_DR : EuclideanSpace ℂ ((Fin B → d_reg) × ref))
    (l : Fin T) (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ T) (hkl : l.val + 2 ≤ k),
      occNorm (layerLevel l) m (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR k hk) =
      occNorm (layerLevel l) m
        (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR (l.val + 2) (by omega)) := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
      intro hk hkl
      by_cases heq : k + 1 = l.val + 2
      · have hkeq : k = l.val + 1 := by omega
        subst hkeq; rfl
      · have hgt : l.val + 2 ≤ k := by omega
        have hl1 : l ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hl2 : 0 < k → l.val ≠ k - 1 := fun _ h => by omega
        have hcomm := keepPulseHRef_comm_projGe_other B (N := N) (ref := ref) S hl1 hl2 (β k) m
        have hU_comm := unitaryEvol_intertwine _ _ _ hcomm (t k)
        have hstep : occNorm (layerLevel l) m
            (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR (k + 1) hk) =
            occNorm (layerLevel l) m
              (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR k (Nat.le_of_succ_le hk)) := by
          unfold occNorm
          simp only [uncompressedTLayerVec]
          rw [← toEuclideanCLM_mul, hU_comm, toEuclideanCLM_mul,
            norm_toEuclideanCLM_unitary (unitaryEvol_unitary _ _)]
        rw [hstep, ih (Nat.le_of_succ_le hk) hgt]

/-- **Single-Step Projected-Evolution Duhamel Bound (`app_keep.tex:245–248`):**
    For any Hermitian `H`, diagonal projector `Q`, `H_proj = Q H Q`, `t ≥ 0`, and vectors `ψ_ex, ψ_cp`:
    `‖Q (U_H(t) ψ_ex) - U_{QHQ}(t) ψ_cp‖ ≤ ‖Q ψ_ex - ψ_cp‖ + ∫_0^t ‖Q H (1 - Q) U_H(s) ψ_ex‖ ds`. -/
private lemma projected_evol_step_duhamel {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (Q : Matrix d d ℂ) (hQh : Qᴴ = Q) (hQ2 : Q * Q = Q)
    (ψ_ex ψ_cp : EuclideanSpace ℂ d) {t : ℝ} (ht : 0 ≤ t) :
    let H_proj : HermitianMat d ℂ := ⟨Q * H.mat * Q, by
      show (Q * H.mat * Q)ᴴ = Q * H.mat * Q
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQh, H.H, Matrix.mul_assoc]⟩
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ_ex) -
      Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H_proj t) ψ_cp‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q ψ_ex - ψ_cp‖ +
        ∫ s in (0 : ℝ)..t,
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * (1 - Q))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ_ex)‖ := by
  intro H_proj
  have hsrc : Q * H.mat - H_proj.mat * Q = Q * H.mat * (1 - Q) := by
    change Q * H.mat - (Q * H.mat * Q) * Q = Q * H.mat * (1 - Q)
    rw [Matrix.mul_assoc (Q * H.mat), hQ2, Matrix.mul_sub, Matrix.mul_one]
  let φ : ℝ → EuclideanSpace ℂ d := fun s =>
    WithLp.toLp 2 (((unitaryEvol H_proj s)ᴴ * Q * unitaryEvol H s) *ᵥ ψ_ex.ofLp)
  let φ' : ℝ → EuclideanSpace ℂ d := fun s =>
    WithLp.toLp 2 (((-Complex.I) • ((unitaryEvol H_proj s)ᴴ * (Q * H.mat * (1 - Q)) * unitaryEvol H s)) *ᵥ ψ_ex.ofLp)
  have hderiv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := by
    intro s
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
    let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
    let applyΨ_lin : Matrix d d ℂ →ₗ[ℝ] EuclideanSpace ℂ d :=
      { toFun := fun M => WithLp.toLp 2 (M *ᵥ ψ_ex.ofLp)
        map_add' := fun M₁ M₂ => by ext x; simp [Matrix.add_mulVec]
        map_smul' := fun r M => by ext x; simp [Matrix.smul_mulVec, Complex.real_smul] }
    let applyΨ : Matrix d d ℂ →L[ℝ] EuclideanSpace ℂ d := applyΨ_lin.toContinuousLinearMap
    have h1 := (hasDerivAt_unitaryEvol_conjTranspose H_proj s).mul_const Q
    have h2 := hasDerivAt_unitaryEvol H s
    have hM := (h1.mul h2).congr_deriv (by
      have halg : (unitaryEvol H_proj s)ᴴ * (Complex.I • H_proj.mat) * Q * unitaryEvol H s +
          (unitaryEvol H_proj s)ᴴ * Q * (((-Complex.I) • H.mat) * unitaryEvol H s) =
          (-Complex.I) • ((unitaryEvol H_proj s)ᴴ * (Q * H.mat - H_proj.mat * Q) * unitaryEvol H s) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          neg_smul, Matrix.neg_mul, Matrix.mul_neg, smul_sub, Matrix.mul_assoc]
        abel
      rw [halg, hsrc])
    exact applyΨ.hasFDerivAt.comp_hasDerivAt s hM
  have hcont_mulVec : ∀ {g : ℝ → Matrix d d ℂ}, Continuous g →
      Continuous (fun s : ℝ => WithLp.toLp 2 (g s *ᵥ ψ_ex.ofLp)) := by
    intro g hg
    refine (PiLp.continuous_toLp 2 (fun _ : d => ℂ)).comp (continuous_pi fun x => ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun y _ =>
      ((continuous_apply y).comp ((continuous_apply x).comp hg)).mul continuous_const
  have hφ'_cont : Continuous φ' := by
    have hc1 : Continuous (fun s : ℝ => (unitaryEvol H_proj s)ᴴ) := by
      simp_rw [unitaryEvol_conjTranspose]
      exact (continuous_unitaryEvol H_proj).comp continuous_neg
    exact hcont_mulVec ((continuous_const_smul (-Complex.I)).comp
      ((hc1.mul continuous_const).mul (continuous_unitaryEvol H)))
  have hφ0 : φ 0 = Matrix.toEuclideanCLM (𝕜 := ℂ) Q ψ_ex := by
    ext x; simp [φ, unitaryEvol_zero, Matrix.ofLp_toEuclideanCLM]
  have hφt : φ t = Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H_proj t)ᴴ
      (Matrix.toEuclideanCLM (𝕜 := ℂ) Q (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ_ex)) := by
    rw [← toEuclideanCLM_mul, ← toEuclideanCLM_mul]
    ext x; simp [φ, Matrix.ofLp_toEuclideanCLM, Matrix.mul_assoc]
  have hU_unit : (unitaryEvol H_proj t)ᴴ ∈ Matrix.unitaryGroup d ℂ := by
    rw [unitaryEvol_conjTranspose]; exact unitaryEvol_unitary H_proj (-t)
  have hU_left : Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H_proj t)ᴴ
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H_proj t) ψ_cp) = ψ_cp := by
    have h1 : (unitaryEvol H_proj t)ᴴ * unitaryEvol H_proj t = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary H_proj t)
    rw [← toEuclideanCLM_mul, h1]
    ext x; simp
  have hLHS : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ_ex) -
      Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H_proj t) ψ_cp‖ = ‖φ t - ψ_cp‖ := by
    rw [← norm_toEuclideanCLM_unitary hU_unit, map_sub, hφt, hU_left]
  have hφ'_norm : ∀ s : ℝ, ‖φ' s‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * (1 - Q))
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ_ex)‖ := by
    intro s
    have hrew : φ' s = (-Complex.I) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H_proj s)ᴴ
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * (1 - Q))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ_ex)) := by
      rw [← toEuclideanCLM_mul, ← toEuclideanCLM_mul]
      ext x
      simp only [φ', WithLp.ofLp_smul, Pi.smul_apply, Matrix.ofLp_toEuclideanCLM,
        Matrix.smul_mulVec, Matrix.mul_assoc]
    rw [hrew, norm_smul, norm_neg, Complex.norm_I, one_mul]
    have hUs : (unitaryEvol H_proj s)ᴴ ∈ Matrix.unitaryGroup d ℂ := by
      rw [unitaryEvol_conjTranspose]; exact unitaryEvol_unitary H_proj (-s)
    exact norm_toEuclideanCLM_unitary hUs _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hderiv s) (hφ'_cont.intervalIntegrable 0 t)
  have hsplit : φ t - ψ_cp = (φ 0 - ψ_cp) + ∫ s in (0 : ℝ)..t, φ' s := by
    rw [hftc]; abel
  rw [hLHS, hsplit]
  calc ‖(φ 0 - ψ_cp) + ∫ s in (0 : ℝ)..t, φ' s‖
      ≤ ‖φ 0 - ψ_cp‖ + ‖∫ s in (0 : ℝ)..t, φ' s‖ := norm_add_le _ _
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q ψ_ex - ψ_cp‖ + ∫ s in (0 : ℝ)..t, ‖φ' s‖ := by
        rw [hφ0]; exact add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q ψ_ex - ψ_cp‖ +
          ∫ s in (0 : ℝ)..t,
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * (1 - Q))
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ_ex)‖ := by
        congr 1; exact intervalIntegral.integral_congr fun s _ => hφ'_norm s

/-- Exact boundary-leakage bound `‖Q H_j (1 - Q) φ‖ ≤ b_* √(4096 P M) (D_P^{(j)}(φ) + D_P^{(j-1)}(φ))`. -/
private lemma keepPulseHRef_boundary_leak_le (B : ℕ) {M T N P : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (hB : 0 < B) (hP : 0 < P)
    (S : Fin M → HermitianMat d_reg ℂ) (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 1)
    (j : Fin T) {β b_star : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ b_star)
    (φ : EuclideanSpace ℂ (((Fin B → d_reg) × ref) × KeepCnt T M N)) :
    let Q := projAllLayersLt B M T N P d_reg ref
    let H := keepPulseHRef B (N := N) (ref := ref) S j β
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * (1 - Q)) φ‖ ≤
      b_star * Real.sqrt (4096 * (P : ℝ) * (M : ℝ)) *
        (occNorm (layerLevel j) P φ +
          if hj : 0 < j.val then occNorm (layerLevel ⟨j.val - 1, by omega⟩) P φ else 0) := by
  intro Q H
  let H_Z : Matrix (((Fin B → d_reg) × ref) × KeepCnt T M N)
                   (((Fin B → d_reg) × ref) × KeepCnt T M N) ℂ :=
    (β : ℂ) • ∑ i : Fin M, ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ siteOp (j, i) (counterZ N 4096)
  let H_Y : Matrix (((Fin B → d_reg) × ref) × KeepCnt T M N)
                   (((Fin B → d_reg) × ref) × KeepCnt T M N) ℂ :=
    if hj : 0 < j.val then
      (β : ℂ) • ∑ i : Fin M,
        ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
          siteOp ((⟨j.val - 1, by omega⟩ : Fin T), i) (counterY N 4096)
    else 0
  have hQ_norm_le : ‖Q‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun p _ => ?_
      simp only [Matrix.ofLp_toEuclideanCLM, Q, projAllLayersLt, Matrix.mulVec_diagonal]
      split_ifs <;> simp
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) Q v), norm_nonneg v]
  -- Exact decomposition `Q * H * (1 - Q) = Q * (E_j(P-1) * H_Z * E_j(P)) * P_ge(j, P) + ...`
  let B_Z : Matrix (((Fin B → d_reg) × ref) × KeepCnt T M N)
                   (((Fin B → d_reg) × ref) × KeepCnt T M N) ℂ :=
    projEq (layerLevel (B := B) (d_reg := d_reg) (ref := ref) j) (P - 1) * H_Z *
      projEq (layerLevel (B := B) (d_reg := d_reg) (ref := ref) j) P
  let B_Y : Matrix (((Fin B → d_reg) × ref) × KeepCnt T M N)
                   (((Fin B → d_reg) × ref) × KeepCnt T M N) ℂ :=
    if hj : 0 < j.val then
      projEq (layerLevel (B := B) (d_reg := d_reg) (ref := ref) ⟨j.val - 1, by omega⟩) (P - 1) * H_Y *
        projEq (layerLevel (B := B) (d_reg := d_reg) (ref := ref) ⟨j.val - 1, by omega⟩) P
    else 0
  have hdecomp : Q * H.mat * (1 - Q) =
      Q * B_Z * projGe (layerLevel (B := B) (d_reg := d_reg) (ref := ref) j) P +
      (if hj : 0 < j.val then
        Q * B_Y * projGe (layerLevel (B := B) (d_reg := d_reg) (ref := ref) ⟨j.val - 1, by omega⟩) P
       else 0) := by
    have h1Q_diag : (1 : Matrix _ _ ℂ) - Q = Matrix.diagonal fun p =>
        if ∀ l : Fin T, keepLayerTotal l p.2 < P then (0 : ℂ) else 1 := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.one_apply, Q, projAllLayersLt, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]; split_ifs <;> simp
      · simp [hab]
    ext p q
    rw [h1Q_diag]
    let PZ : Matrix (((Fin B → d_reg) × ref) × KeepCnt T M N)
                    (((Fin B → d_reg) × ref) × KeepCnt T M N) ℂ :=
      B_Z * projGe (layerLevel (B := B) (d_reg := d_reg) (ref := ref) j) P
    have hmul_r1 : ((Q * B_Z * projGe (layerLevel (B := B) (d_reg := d_reg) (ref := ref) j) P :
          Matrix _ _ ℂ)) p q =
        (if ∀ l : Fin T, keepLayerTotal l p.2 < P then (1 : ℂ) else 0) * PZ p q := by
      rw [Matrix.mul_assoc]
      change (Q * PZ) p q = _
      simp only [Q, projAllLayersLt, Matrix.diagonal_mul]
    rw [Matrix.add_apply, hmul_r1]
    simp only [Q, projAllLayersLt, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hp : ∀ l : Fin T, keepLayerTotal l p.2 < P
    · rw [ite_eq_left hp, one_mul, one_mul]
      by_cases hq : ∀ l : Fin T, keepLayerTotal l q.2 < P
      · -- Both `p, q` inside `Q`: LHS is `0`; RHS has `projGe = 0` since `keepLayerTotal l q.2 < P`!
        rw [ite_eq_left hq, mul_zero]
        have hqj : ¬ P ≤ layerLevel (B := B) (d_reg := d_reg) (ref := ref) j q := Nat.not_le.mpr (hq j)
        dsimp only [PZ]
        rw [projGe, Matrix.mul_diagonal, ite_eq_right hqj, mul_zero, zero_add]
        by_cases hj : 0 < j.val
        · rw [dite_eq_left hj, Matrix.mul_assoc]
          simp only [Matrix.diagonal_mul]
          rw [ite_eq_left hp, one_mul]
          have hqp : ¬ P ≤ layerLevel (B := B) (d_reg := d_reg) (ref := ref) ⟨j.val - 1, by omega⟩ q :=
            Nat.not_le.mpr (hq ⟨j.val - 1, by omega⟩)
          rw [projGe, Matrix.mul_diagonal, ite_eq_right hqp, mul_zero]
        · rw [dite_eq_right hj]; rfl
      · -- `p` in `Q`, `q` outside `Q`: check `H_Z` and `H_Y` terms!
        rw [ite_eq_right hq, mul_one]
        push Not at hq; rcases hq with ⟨l_bad, hl_bad⟩
        have hne_c : p.2 ≠ q.2 := fun h => by
          have := hp l_bad; rw [h] at this; omega
        have hH_split : H.mat p q = H_Z p q + H_Y p q := by
          change (((β : ℂ) • ∑ i : Fin M,
              ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
                (siteOp (j, i) (counterZ N 4096) +
                  if hj : 0 < j.val then siteOp ((⟨j.val - 1, by omega⟩ : Fin T), i) (counterY N 4096) else 0)) -
            (((β ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
              ((batchAvgD B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
                (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ))) p q = _
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
            Matrix.add_apply, Matrix.one_apply, hne_c, ↓reduceIte, mul_zero, Finset.sum_const_zero,
            smul_zero, sub_zero, H_Z, H_Y]
          by_cases hj : 0 < j.val
          · rw [dite_eq_left hj]
            simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
              smul_eq_mul]
            rw [← mul_add, ← Finset.sum_add_distrib]
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_
            rw [dite_eq_left hj]; ring
          · rw [dite_eq_right hj]
            simp only [Matrix.zero_apply, add_zero, smul_eq_mul]
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_
            rw [dite_eq_right hj]; simp
        have hZ_eq : H_Z p q = PZ p q := by
          simp only [PZ, B_Z, projEq, projGe, Matrix.mul_diagonal, Matrix.diagonal_mul]
          by_cases h1 : layerLevel j p = P - 1 ∧ layerLevel j q = P
          · simp [h1.1, h1.2]
          · have hZ0 : H_Z p q = 0 := by
              simp only [H_Z, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
              refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
              refine mul_eq_zero_of_right _ ?_
              rw [siteOp_apply]
              by_cases hrest : ∀ q' : Fin T × Fin M, q' ≠ (j, i) → p.2 q' = q.2 q'
              · rw [ite_eq_left hrest]
                have hl_eq : l_bad = j := by
                  by_contra hne
                  have heq := keepLayerTotal_eq_of_siteOp_other hne i hrest
                  have := hp l_bad; omega
                subst hl_eq
                have hdiff := keepLayerTotal_diff_siteOp l_bad i hrest
                have hp_lt := hp l_bad
                dsimp only [layerLevel] at h1
                have hne_step : (p.2 (l_bad, i)).val ≠ (q.2 (l_bad, i)).val + 1 ∧
                    (p.2 (l_bad, i)).val + 1 ≠ (q.2 (l_bad, i)).val := by omega
                exact (counterZ_entry_bound N 4096 (by norm_num) _ _).2.2 hne_step.1 hne_step.2
              · exact ite_eq_right hrest
            rw [hZ0]; symm
            by_cases ha : layerLevel j p = P - 1
            · have hb : layerLevel j q ≠ P := fun hb => h1 ⟨ha, hb⟩
              simp [ha, hb]
            · simp [ha]
        have hY_eq : H_Y p q =
            (if hj : 0 < j.val then
              ((B_Y * projGe (layerLevel (B := B) (d_reg := d_reg) (ref := ref) ⟨j.val - 1, by omega⟩) P :
                Matrix _ _ ℂ)) p q
             else 0) := by
          by_cases hj : 0 < j.val
          · rw [dite_eq_left hj]
            simp only [B_Y, hj, ↓reduceDIte, projEq, projGe, Matrix.mul_diagonal, Matrix.diagonal_mul]
            by_cases h1 :
                layerLevel (B := B) (d_reg := d_reg) (ref := ref) ⟨j.val - 1, by omega⟩ p = P - 1 ∧
                layerLevel (B := B) (d_reg := d_reg) (ref := ref) ⟨j.val - 1, by omega⟩ q = P
            · simp [h1.1, h1.2]
            · have hY0 : H_Y p q = 0 := by
                simp only [H_Y, hj, ↓reduceDIte, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
                refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
                refine mul_eq_zero_of_right _ ?_
                rw [siteOp_apply]
                by_cases hrest : ∀ q' : Fin T × Fin M, q' ≠ ((⟨j.val - 1, by omega⟩ : Fin T), i) → p.2 q' = q.2 q'
                · rw [ite_eq_left hrest]
                  have hl_eq : l_bad = ⟨j.val - 1, by omega⟩ := by
                    by_contra hne
                    have heq := keepLayerTotal_eq_of_siteOp_other hne i hrest
                    have := hp l_bad; omega
                  have hdiff := keepLayerTotal_diff_siteOp ⟨j.val - 1, by omega⟩ i hrest
                  have hp_lt := hp ⟨j.val - 1, by omega⟩
                  rw [hl_eq] at hl_bad
                  dsimp only [layerLevel] at h1
                  have hne_step :
                      (p.2 ((⟨j.val - 1, by omega⟩ : Fin T), i)).val ≠
                        (q.2 ((⟨j.val - 1, by omega⟩ : Fin T), i)).val + 1 ∧
                      (p.2 ((⟨j.val - 1, by omega⟩ : Fin T), i)).val + 1 ≠
                        (q.2 ((⟨j.val - 1, by omega⟩ : Fin T), i)).val := by omega
                  exact (counterY_entry_bound N 4096 (by norm_num) _ _).2.2 hne_step.1 hne_step.2
                · exact ite_eq_right hrest
              rw [hY0]; symm
              by_cases ha : layerLevel (B := B) (d_reg := d_reg) (ref := ref) ⟨j.val - 1, by omega⟩ p = P - 1
              · have hb : layerLevel (B := B) (d_reg := d_reg) (ref := ref) ⟨j.val - 1, by omega⟩ q ≠ P :=
                  fun hb => h1 ⟨ha, hb⟩
                simp [ha, hb]
              · simp [ha]
          · rw [dite_eq_right hj]; simp [H_Y, hj]
        rw [hH_split, hZ_eq, hY_eq]
        congr 1
        by_cases hj : 0 < j.val
        · rw [dite_eq_left hj, dite_eq_left hj, Matrix.mul_assoc]
          simp only [Matrix.diagonal_mul]
          rw [ite_eq_left hp, one_mul]
        · rw [dite_eq_right hj, dite_eq_right hj]; rfl
    · rw [ite_eq_right hp, zero_mul, zero_mul, zero_mul, zero_add]
      by_cases hj : 0 < j.val
      · rw [dite_eq_left hj, Matrix.mul_assoc]
        simp only [Matrix.diagonal_mul]
        rw [ite_eq_right hp, zero_mul]
      · rw [dite_eq_right hj]; rfl
  -- Bound `‖B_Z‖` and `‖B_Y‖` by `b_* √(4096 P M)` via Hermitian adjoint of `keepPulseHRef_layer_block_le`!
  let A_op : Fin M → Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ :=
    fun i => (batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)
  have hA : ∀ i, ‖A_op i‖ ≤ 1 := fun i =>
    (norm_kron_one_right_le (batchAvgA B S i).mat).trans
      (l2_opNorm_le_one_of_zero_le_le_one _ (batchAvgA_bounds hB S hS i).1 (batchAvgA_bounds hB S hS i).2.1)
  have hprojEq_H : ∀ (l : Fin T) (m : ℕ),
      (projEq (layerLevel (B := B) (M := M) (N := N) (d_reg := d_reg) (ref := ref) l) m)ᴴ =
        projEq (layerLevel (B := B) (M := M) (N := N) (d_reg := d_reg) (ref := ref) l) m := fun l m => by
    ext a b
    by_cases h : a = b
    · subst h; simp only [Matrix.conjTranspose_apply, projEq, Matrix.diagonal_apply_eq]; split_ifs <;> simp
    · simp [Matrix.conjTranspose_apply, projEq, h, Ne.symm h]
  have hBZ_norm : ‖B_Z‖ ≤ b_star * Real.sqrt (4096 * (P : ℝ) * (M : ℝ)) := by
    have hHZ_H : H_Zᴴ = H_Z := by
      dsimp only [H_Z]
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, (batchAvgA B S i).H.eq,
        Matrix.conjTranspose_one, (siteOp_hermitian _ (counterZ_hermitian N 4096)).eq]
    have hBZ_adj : B_Zᴴ = (β : ℂ) • (projEq (layerLevel j) P *
        (∑ i : Fin M, A_op i ⊗ₖ siteOp (j, i) (counterZ N 4096)) * projEq (layerLevel j) (P - 1)) := by
      dsimp only [B_Z]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hprojEq_H, hprojEq_H, hHZ_H,
        Matrix.mul_assoc]
      dsimp only [H_Z, A_op]
      rw [Matrix.smul_mul, Matrix.mul_smul]
    rw [← Matrix.l2_opNorm_conjTranspose, hBZ_adj, norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ0]
    have hblk := layer_siteOp_block_norm_le j A_op hA (counterZ N 4096)
      (fun a b h => (counterZ_entry_bound N 4096 (by norm_num) a b).1 h) hP
    have hsqrt_eq : Real.sqrt (4096 * (M : ℝ)) * Real.sqrt (P : ℝ) = Real.sqrt (4096 * (P : ℝ) * (M : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    rw [hsqrt_eq] at hblk
    exact (mul_le_mul_of_nonneg_left hblk hβ0).trans (mul_le_mul_of_nonneg_right hβ (by positivity))
  have hBY_norm : ∀ hj : 0 < j.val, ‖B_Y‖ ≤ b_star * Real.sqrt (4096 * (P : ℝ) * (M : ℝ)) := by
    intro hj
    set jp : Fin T := ⟨j.val - 1, by omega⟩
    have hHY_H : H_Yᴴ = H_Y := by
      dsimp only [H_Y]; rw [dite_eq_left hj]
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, (batchAvgA B S i).H.eq,
        Matrix.conjTranspose_one, (siteOp_hermitian _ (counterY_hermitian N 4096)).eq]
    have hBY_adj : B_Yᴴ = (β : ℂ) • (projEq (layerLevel jp) P *
        (∑ i : Fin M, A_op i ⊗ₖ siteOp (jp, i) (counterY N 4096)) * projEq (layerLevel jp) (P - 1)) := by
      dsimp only [B_Y]; rw [dite_eq_left hj]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hprojEq_H, hprojEq_H, hHY_H,
        Matrix.mul_assoc]
      dsimp only [H_Y, A_op, jp]; rw [dite_eq_left hj, Matrix.smul_mul, Matrix.mul_smul]
    rw [← Matrix.l2_opNorm_conjTranspose, hBY_adj, norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ0]
    have hblk := layer_siteOp_block_norm_le jp A_op hA (counterY N 4096)
      (fun a b h => (counterY_entry_bound N 4096 (by norm_num) a b).1 h) hP
    have hsqrt_eq : Real.sqrt (4096 * (M : ℝ)) * Real.sqrt (P : ℝ) = Real.sqrt (4096 * (P : ℝ) * (M : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    rw [hsqrt_eq] at hblk
    exact (mul_le_mul_of_nonneg_left hblk hβ0).trans (mul_le_mul_of_nonneg_right hβ (by positivity))
  -- Combine via triangle inequality!
  rw [hdecomp, map_add, add_apply]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * B_Z * projGe (layerLevel j) P) φ‖ ≤
      b_star * Real.sqrt (4096 * (P : ℝ) * (M : ℝ)) * occNorm (layerLevel j) P φ := by
    rw [toEuclideanCLM_mul, toEuclideanCLM_mul]
    have hle1 := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) Q)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) B_Z (Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe (layerLevel j) P) φ))
    have hle2 := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) B_Z)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe (layerLevel j) P) φ)
    rw [Matrix.l2_opNorm_toEuclideanCLM] at hle1 hle2
    calc ‖_‖ ≤ ‖Q‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B_Z (Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe (layerLevel j) P) φ)‖ := hle1
      _ ≤ 1 * (‖B_Z‖ * occNorm (layerLevel j) P φ) :=
          mul_le_mul hQ_norm_le hle2 (norm_nonneg _) zero_le_one
      _ = ‖B_Z‖ * occNorm (layerLevel j) P φ := one_mul _
      _ ≤ b_star * Real.sqrt (4096 * (P : ℝ) * (M : ℝ)) * occNorm (layerLevel j) P φ :=
          mul_le_mul_of_nonneg_right hBZ_norm (norm_nonneg _)
  have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (if hj : 0 < j.val then Q * B_Y * projGe (layerLevel ⟨j.val - 1, by omega⟩) P else 0) φ‖ ≤
      b_star * Real.sqrt (4096 * (P : ℝ) * (M : ℝ)) *
        (if hj : 0 < j.val then occNorm (layerLevel ⟨j.val - 1, by omega⟩) P φ else 0) := by
    split_ifs with hj
    · rw [toEuclideanCLM_mul, toEuclideanCLM_mul]
      have hle1 := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) Q)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) B_Y
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe (layerLevel ⟨j.val - 1, by omega⟩) P) φ))
      have hle2 := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) B_Y)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe (layerLevel ⟨j.val - 1, by omega⟩) P) φ)
      rw [Matrix.l2_opNorm_toEuclideanCLM] at hle1 hle2
      calc ‖_‖ ≤ 1 * (‖B_Y‖ * occNorm (layerLevel ⟨j.val - 1, by omega⟩) P φ) :=
            hle1.trans (mul_le_mul hQ_norm_le hle2 (norm_nonneg _) zero_le_one)
        _ = ‖B_Y‖ * occNorm (layerLevel ⟨j.val - 1, by omega⟩) P φ := one_mul _
        _ ≤ b_star * Real.sqrt (4096 * (P : ℝ) * (M : ℝ)) *
              occNorm (layerLevel ⟨j.val - 1, by omega⟩) P φ :=
            mul_le_mul_of_nonneg_right (hBY_norm hj) (norm_nonneg _)
    · simp
  linarith

/-- **True Multi-Pulse Adjacent-Layer Compression Error (`app_keep.tex:245–252`, Item 08):**
    Composes compression/truncation errors across ALL `k ≤ T` distinct adjacent-layer pulses
    `(β_j, t_j)` AND the final truncation tail `(1 - Q_all)` on an arbitrarily entangled
    initial pure state `ψ_DR` on `(Fin B → d_reg) × ref`, proving the exact paper bound:
      `‖ψ_ex(k) - ψ_cp(k)‖ ≤ T * (1 + 2 * b_* * √(4096 * P * M)) * 2^(-P)`. -/
theorem multiPulse_adjacentLayer_compression_err_le (B : ℕ) {M T N P : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (hB : 0 < B) (hP : 0 < P)
    (S : Fin M → HermitianMat d_reg ℂ) (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 1)
    {b_star : ℝ} (hb0 : 0 ≤ b_star)
    (hP_ge : (64 * 4096 : ℝ) * b_star ^ 2 * (M : ℝ) ≤ (P : ℝ))
    (β t : ℕ → ℝ) (k : ℕ) (hkT : k ≤ T)
    (hsched : ∀ a < k, 0 ≤ β a ∧ β a ≤ b_star ∧ 0 ≤ t a ∧ t a ≤ 1)
    (ψ_DR : EuclideanSpace ℂ ((Fin B → d_reg) × ref)) (hψ : ‖ψ_DR‖ ≤ 1) :
    ‖uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR k hkT -
      projectedTLayerVec B (P := P) (N := N) (ref := ref) S β t ψ_DR k hkT‖ ≤
      (T : ℝ) * (1 + 2 * b_star * Real.sqrt (4096 * (P : ℝ) * (M : ℝ))) * (2 : ℝ) ^ (-(P : ℤ)) := by
  let Q := projAllLayersLt B M T N P d_reg ref
  have hQh : Qᴴ = Q := (projAllLayersLt_herm B M T N P d_reg ref).eq
  have hQ2 : Q * Q = Q := projAllLayersLt_mul_self B M T N P d_reg ref
  set a_occ : ℝ := b_star * Real.sqrt (4096 * (M : ℝ))
  have ha_nn : 0 ≤ a_occ := by positivity
  have htail_le : (2 * a_occ) ^ P / Real.sqrt (Nat.factorial P : ℝ) ≤ (2 : ℝ) ^ (-(P : ℤ)) :=
    occNorm_factorial_le_two_neg_pow hb0 hP_ge
  -- Per-pulse occupation bound during pulse `r < k` at any time `s ∈ [0, 1]`
  have hocc_during : ∀ (r : ℕ) (hrk : r < k) (s : ℝ), 0 ≤ s → s ≤ 1 →
      let jr : Fin T := ⟨r, lt_of_lt_of_le hrk hkT⟩
      let φ_s := Matrix.toEuclideanCLM (𝕜 := ℂ)
        (unitaryEvol (keepPulseHRef B (T := T) (N := N) (ref := ref) S jr (β r)) s)
        (uncompressedTLayerVec B (T := T) (N := N) (ref := ref) S β t ψ_DR r (by omega))
      occNorm (layerLevel jr) P φ_s ≤ (2 : ℝ) ^ (-(P : ℤ)) ∧
      (∀ hj : 0 < jr.val, occNorm (layerLevel ⟨jr.val - 1, by omega⟩) P φ_s ≤ (2 : ℝ) ^ (-(P : ℤ))) := by
    intro r hrk s hs0 hs1 jr φ_s
    have hnorm_r : ‖uncompressedTLayerVec B (T := T) (N := N) (ref := ref) S β t ψ_DR r (by omega)‖ ≤ 1 := by
      rw [norm_uncompressedTLayerVec]; exact hψ
    have hbr := hsched r hrk
    constructor
    · have h1 := lem_occupation (keepPulseHRef B (T := T) (N := N) (ref := ref) S jr (β r)) (layerLevel jr)
        (uncompressedTLayerVec B (T := T) (N := N) (ref := ref) S β t ψ_DR r (by omega)) hnorm_r
        (uncompressedTLayerVec_future_zero B S β t ψ_DR r (by omega) jr le_rfl)
        (keepPulseHRef_tridiag_layer B S jr jr (β r)) ha_nn
        (fun m hm => keepPulseHRef_layer_block_le B hB S hS jr jr hbr.1 hbr.2.1 hm) P hs0
      have hpow : (a_occ * s) ^ P ≤ (2 * a_occ) ^ P :=
        pow_le_pow_left₀ (mul_nonneg ha_nn hs0) (by nlinarith) P
      exact h1.trans ((div_le_div_of_nonneg_right hpow (Real.sqrt_nonneg _)).trans htail_le)
    · intro hj
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj) with ⟨r', hr_eq⟩
      subst hr_eq
      let jp : Fin T := ⟨r', by omega⟩
      have hjp_eq : (⟨(r' + 1) - 1, by omega⟩ : Fin T) = jp := Fin.ext rfl
      rw [hjp_eq]
      have hnorm_prev : ‖uncompressedTLayerVec B (T := T) (N := N) (ref := ref) S β t ψ_DR r' (by omega)‖ ≤ 1 := by
        rw [norm_uncompressedTLayerVec]; exact hψ
      have hbp := hsched r' (by omega)
      have h2p := two_pulse_occupation
        (keepPulseHRef B (T := T) (N := N) (ref := ref) S jp (β r'))
        (keepPulseHRef B (T := T) (N := N) (ref := ref) S ⟨r' + 1, lt_of_lt_of_le hrk hkT⟩ (β (r' + 1)))
        (layerLevel jp)
        (uncompressedTLayerVec B (T := T) (N := N) (ref := ref) S β t ψ_DR r' (by omega))
        hnorm_prev
        (uncompressedTLayerVec_future_zero B S β t ψ_DR r' (by omega) jp le_rfl)
        (keepPulseHRef_tridiag_layer B S jp jp (β r'))
        (keepPulseHRef_tridiag_layer B S ⟨r' + 1, lt_of_lt_of_le hrk hkT⟩ jp (β (r' + 1)))
        ha_nn
        (fun m hm => keepPulseHRef_layer_block_le B hB S hS jp jp hbp.1 hbp.2.1 hm)
        (fun m hm => keepPulseHRef_layer_block_le B hB S hS ⟨r' + 1, lt_of_lt_of_le hrk hkT⟩ jp hbr.1 hbr.2.1 hm)
        P hbp.2.2.1 hs0
      have hpow : (a_occ * (t r' + s)) ^ P ≤ (2 * a_occ) ^ P :=
        pow_le_pow_left₀ (mul_nonneg ha_nn (add_nonneg hbp.2.2.1 hs0))
          (by nlinarith [hbp.2.2.2, hs1, ha_nn]) P
      exact h2p.trans ((div_le_div_of_nonneg_right hpow (Real.sqrt_nonneg _)).trans htail_le)
  -- (A) Inductive Duhamel bound on `‖Q ψ_ex(r) - ψ_cp(r)‖ ≤ r * (2 b_* √(4096 P M) 2^(-P))`
  have hduhamel_ind : ∀ (r : ℕ) (hrk : r ≤ k),
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q
          (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR r (le_trans hrk hkT)) -
        projectedTLayerVec B (P := P) (N := N) (ref := ref) S β t ψ_DR r (le_trans hrk hkT)‖ ≤
      (r : ℝ) * (2 * b_star * Real.sqrt (4096 * (P : ℝ) * (M : ℝ)) * (2 : ℝ) ^ (-(P : ℤ))) := by
    intro r
    induction r with
    | zero =>
        intro _
        have hQ0 : Matrix.toEuclideanCLM (𝕜 := ℂ) Q (initKeepRefVec (T := T) (M := M) (N := N) ψ_DR) =
            initKeepRefVec (T := T) (M := M) (N := N) ψ_DR := by
          ext ⟨x, c⟩
          simp only [Matrix.ofLp_toEuclideanCLM, Q, projAllLayersLt, Matrix.mulVec_diagonal,
            initKeepRefVec, keepCounterKet0]
          by_cases hc : ∀ q : Fin T × Fin M, (c q).val = 0
          · have hlt : ∀ l : Fin T, keepLayerTotal l c < P := fun l => by
              have h0 : keepLayerTotal l c = 0 := Finset.sum_eq_zero fun i _ => hc (l, i)
              omega
            rw [ite_eq_left hlt, one_mul]
          · rw [ite_eq_right hc, mul_zero, mul_zero]
        simp only [uncompressedTLayerVec, projectedTLayerVec, hQ0, sub_self, norm_zero,
          Nat.cast_zero, zero_mul, le_refl]
    | succ r ih =>
        intro hr1k
        have hrk : r < k := Nat.lt_of_succ_le hr1k
        have hbr := hsched r hrk
        let jr : Fin T := ⟨r, lt_of_lt_of_le hrk hkT⟩
        have hstep := projected_evol_step_duhamel
          (keepPulseHRef B (N := N) (ref := ref) S jr (β r)) Q hQh hQ2
          (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR r (by omega))
          (projectedTLayerVec B (P := P) (N := N) (ref := ref) S β t ψ_DR r (by omega)) hbr.2.2.1
        have hcont_leak : Continuous (fun s : ℝ =>
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * (keepPulseHRef B (N := N) (ref := ref) S jr (β r)).mat * (1 - Q))
              (Matrix.toEuclideanCLM (𝕜 := ℂ)
                (unitaryEvol (keepPulseHRef B (N := N) (ref := ref) S jr (β r)) s)
                (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR r (by omega)))‖) := by
          have hfun : (fun s : ℝ =>
              ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * (keepPulseHRef B (N := N) (ref := ref) S jr (β r)).mat * (1 - Q))
                (Matrix.toEuclideanCLM (𝕜 := ℂ)
                  (unitaryEvol (keepPulseHRef B (N := N) (ref := ref) S jr (β r)) s)
                  (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR r (by omega)))‖) =
              fun s => ‖WithLp.toLp 2
                (((Q * (keepPulseHRef B (N := N) (ref := ref) S jr (β r)).mat * (1 - Q)) *
                  unitaryEvol (keepPulseHRef B (N := N) (ref := ref) S jr (β r)) s) *ᵥ
                  (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR r (by omega)).ofLp)‖ := by
            funext s; rw [← toEuclideanCLM_mul]; rfl
          rw [hfun]
          refine ((PiLp.continuous_toLp 2 (fun _ => ℂ)).comp (continuous_pi fun x => ?_)).norm
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
          exact continuous_finsetSum _ fun y _ =>
            (continuous_finsetSum _ fun z _ => continuous_const.mul
              ((continuous_apply y).comp ((continuous_apply z).comp (continuous_unitaryEvol _)))).mul continuous_const
        have hint_le : ∫ s in (0 : ℝ)..(t r),
              ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * (keepPulseHRef B (N := N) (ref := ref) S jr (β r)).mat * (1 - Q))
                (Matrix.toEuclideanCLM (𝕜 := ℂ)
                  (unitaryEvol (keepPulseHRef B (N := N) (ref := ref) S jr (β r)) s)
                  (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR r (by omega)))‖ ≤
            2 * b_star * Real.sqrt (4096 * (P : ℝ) * (M : ℝ)) * (2 : ℝ) ^ (-(P : ℤ)) := by
          have hpt_le : ∀ s ∈ Set.Icc (0 : ℝ) (t r),
              ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * (keepPulseHRef B (N := N) (ref := ref) S jr (β r)).mat * (1 - Q))
                (Matrix.toEuclideanCLM (𝕜 := ℂ)
                  (unitaryEvol (keepPulseHRef B (N := N) (ref := ref) S jr (β r)) s)
                  (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR r (by omega)))‖ ≤
              2 * b_star * Real.sqrt (4096 * (P : ℝ) * (M : ℝ)) * (2 : ℝ) ^ (-(P : ℤ)) := by
            intro s hs
            have hs1 : s ≤ 1 := hs.2.trans hbr.2.2.2
            have hocc := hocc_during r hrk s hs.1 hs1
            let ψ_s := Matrix.toEuclideanCLM (𝕜 := ℂ)
              (unitaryEvol (keepPulseHRef B (N := N) (ref := ref) S jr (β r)) s)
              (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR r (by omega))
            have hbl := keepPulseHRef_boundary_leak_le B hB hP S hS jr hbr.1 hbr.2.1 ψ_s
            have hsum_occ : occNorm (layerLevel (B := B) (d_reg := d_reg) (ref := ref) jr) P ψ_s +
                (if hj : 0 < jr.val then
                  occNorm (layerLevel (B := B) (d_reg := d_reg) (ref := ref) ⟨jr.val - 1, by omega⟩) P ψ_s
                 else 0) ≤
                2 * (2 : ℝ) ^ (-(P : ℤ)) := by
              by_cases hj : 0 < jr.val
              · rw [dite_eq_left hj]; linarith [hocc.1, hocc.2 hj]
              · rw [dite_eq_right hj]; linarith [hocc.1, show (0 : ℝ) ≤ (2 : ℝ) ^ (-(P : ℤ)) by positivity]
            calc ‖_‖ ≤ b_star * Real.sqrt (4096 * (P : ℝ) * (M : ℝ)) * (2 * (2 : ℝ) ^ (-(P : ℤ))) :=
                  hbl.trans (mul_le_mul_of_nonneg_left hsum_occ (by positivity))
              _ = 2 * b_star * Real.sqrt (4096 * (P : ℝ) * (M : ℝ)) * (2 : ℝ) ^ (-(P : ℤ)) := by ring
          have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hbr.2.2.1
            (hcont_leak.intervalIntegrable (μ := MeasureTheory.volume) 0 (t r))
            (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 (t r)) hpt_le
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
          exact hmono.trans (mul_le_of_le_one_left (by positivity) hbr.2.2.2)
        have hih := ih (Nat.le_of_succ_le hr1k)
        have hstep' : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q
              (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR (r + 1) (le_trans hr1k hkT)) -
            projectedTLayerVec B (P := P) (N := N) (ref := ref) S β t ψ_DR (r + 1) (le_trans hr1k hkT)‖ ≤
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q
                (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR r (by omega)) -
              projectedTLayerVec B (P := P) (N := N) (ref := ref) S β t ψ_DR r (by omega)‖ +
            ∫ s in (0 : ℝ)..(t r),
              ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * (keepPulseHRef B (N := N) (ref := ref) S jr (β r)).mat * (1 - Q))
                (Matrix.toEuclideanCLM (𝕜 := ℂ)
                  (unitaryEvol (keepPulseHRef B (N := N) (ref := ref) S jr (β r)) s)
                  (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR r (by omega)))‖ := hstep
        push_cast
        linarith
  -- (B) Final truncation tail `‖(1 - Q) ψ_ex(k)‖ ≤ T * 2^(-P)`
  have hfinal_tail : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix _ _ ℂ) - Q)
      (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR k hkT)‖ ≤
      (T : ℝ) * (2 : ℝ) ^ (-(P : ℤ)) := by
    let ψ_f := uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR k hkT
    have hper_l : ∀ l : Fin T, occNorm (layerLevel l) P ψ_f ≤ (2 : ℝ) ^ (-(P : ℤ)) := by
      intro l
      by_cases hlk : k ≤ l.val
      · have h0 : Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe (layerLevel l) P) ψ_f = 0 := by
          ext p
          simp only [Matrix.ofLp_toEuclideanCLM, projGe, Matrix.mulVec_diagonal, PiLp.zero_apply]
          by_cases hp : P ≤ layerLevel l p
          · rw [ite_eq_left hp, one_mul]
            exact uncompressedTLayerVec_future_zero B S β t ψ_DR k hkT l hlk p (by omega)
          · rw [ite_eq_right hp, zero_mul]
        unfold occNorm; rw [h0, norm_zero]; positivity
      · by_cases hlast : l.val + 1 = k
        · have hk_eq : k = l.val + 1 := hlast.symm
          have hocc := (hocc_during l.val (by omega) (t l.val) (hsched l.val (by omega)).2.2.1
            (hsched l.val (by omega)).2.2.2).1
          have heq : ψ_f = Matrix.toEuclideanCLM (𝕜 := ℂ)
              (unitaryEvol (keepPulseHRef B (N := N) (ref := ref) S l (β l.val)) (t l.val))
              (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR l.val (by omega)) := by
            dsimp only [ψ_f]; subst hk_eq; rfl
          rw [heq]; exact hocc
        · have hkl2 : l.val + 2 ≤ k := by omega
          rw [uncompressedTLayerVec_past_const B S β t ψ_DR l P k hkT hkl2]
          have hocc := (hocc_during (l.val + 1) (by omega) (t (l.val + 1))
            (hsched (l.val + 1) (by omega)).2.2.1 (hsched (l.val + 1) (by omega)).2.2.2).2 (by dsimp only; omega)
          have hfin : (⟨(l.val + 1) - 1, by omega⟩ : Fin T) = l := Fin.ext (by dsimp only; omega)
          rw [hfin] at hocc
          exact hocc
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix _ _ ℂ) - Q) ψ_f‖ ^ 2 ≤
        ∑ l : Fin T, (occNorm (layerLevel l) P ψ_f) ^ 2 := by
      have h1Q_diag : (1 : Matrix _ _ ℂ) - Q = Matrix.diagonal fun p =>
          if ∀ l : Fin T, keepLayerTotal l p.2 < P then (0 : ℂ) else 1 := by
        ext a b
        simp only [Matrix.sub_apply, Matrix.one_apply, Q, projAllLayersLt, Matrix.diagonal_apply]
        by_cases hab : a = b
        · subst hab; simp only [↓reduceIte]; split_ifs <;> simp
        · simp [hab]
      rw [h1Q_diag, EuclideanSpace.norm_sq_eq]
      have hR : ∑ l : Fin T, (occNorm (layerLevel l) P ψ_f) ^ 2 =
          ∑ p : ((Fin B → d_reg) × ref) × KeepCnt T M N,
            ∑ l : Fin T, if P ≤ keepLayerTotal l p.2 then ‖ψ_f.ofLp p‖ ^ 2 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        unfold occNorm; rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [Matrix.ofLp_toEuclideanCLM, projGe, Matrix.mulVec_diagonal]
        by_cases hp : P ≤ layerLevel (B := B) (d_reg := d_reg) (ref := ref) l p
        · have hp' : P ≤ keepLayerTotal l p.2 := hp
          rw [ite_eq_left hp, ite_eq_left hp', one_mul]
        · have hp' : ¬ P ≤ keepLayerTotal l p.2 := hp
          rw [ite_eq_right hp, ite_eq_right hp', zero_mul, norm_zero, zero_pow (by norm_num)]
      rw [hR]
      refine Finset.sum_le_sum fun p _ => ?_
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
      by_cases hall : ∀ l : Fin T, keepLayerTotal l p.2 < P
      · rw [ite_eq_left hall, zero_mul, norm_zero, zero_pow (by norm_num)]
        exact Finset.sum_nonneg fun l _ => by split_ifs <;> positivity
      · rw [ite_eq_right hall, one_mul]
        push Not at hall; rcases hall with ⟨l₀, hl₀⟩
        have h1 : ‖ψ_f.ofLp p‖ ^ 2 = if P ≤ keepLayerTotal l₀ p.2 then ‖ψ_f.ofLp p‖ ^ 2 else 0 :=
          (ite_eq_left hl₀).symm
        exact (le_of_eq h1).trans
          (Finset.single_le_sum (f := fun l : Fin T => if P ≤ keepLayerTotal l p.2 then ‖ψ_f.ofLp p‖ ^ 2 else 0)
            (fun l _ => by split_ifs <;> positivity) (Finset.mem_univ l₀))
    have hsum_sq : ∑ l : Fin T, (occNorm (layerLevel l) P ψ_f) ^ 2 ≤
        (∑ l : Fin T, occNorm (layerLevel l) P ψ_f) ^ 2 := by
      have haux : ∀ (s : Finset (Fin T)),
          ∑ l ∈ s, (occNorm (layerLevel l) P ψ_f) ^ 2 ≤ (∑ l ∈ s, occNorm (layerLevel l) P ψ_f) ^ 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
            have hnn1 : 0 ≤ occNorm (layerLevel a) P ψ_f := norm_nonneg _
            have hnn2 : 0 ≤ ∑ l ∈ s, occNorm (layerLevel l) P ψ_f := Finset.sum_nonneg fun _ _ => norm_nonneg _
            nlinarith
      exact haux Finset.univ
    have hnorm_sum : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix _ _ ℂ) - Q) ψ_f‖ ≤
        ∑ l : Fin T, occNorm (layerLevel l) P ψ_f := by
      have hnn : 0 ≤ ∑ l : Fin T, occNorm (layerLevel l) P ψ_f := Finset.sum_nonneg fun _ _ => norm_nonneg _
      nlinarith [hsq.trans hsum_sq, norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix _ _ ℂ) - Q) ψ_f)]
    calc ‖_‖ ≤ ∑ l : Fin T, occNorm (layerLevel l) P ψ_f := hnorm_sum
      _ ≤ ∑ _l : Fin T, (2 : ℝ) ^ (-(P : ℤ)) := Finset.sum_le_sum fun l _ => hper_l l
      _ = (T : ℝ) * (2 : ℝ) ^ (-(P : ℤ)) := by simp
  -- (C) Triangle inequality combining (A) and (B)
  have hsplit : uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR k hkT -
        projectedTLayerVec B (P := P) (N := N) (ref := ref) S β t ψ_DR k hkT =
      Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix _ _ ℂ) - Q)
        (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR k hkT) +
      (Matrix.toEuclideanCLM (𝕜 := ℂ) Q
        (uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR k hkT) -
       projectedTLayerVec B (P := P) (N := N) (ref := ref) S β t ψ_DR k hkT) := by
    ext p
    simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.ofLp_toEuclideanCLM, Matrix.sub_mulVec,
      Matrix.one_mulVec, Pi.sub_apply]
    ring
  rw [hsplit]
  have hk_le_T : (k : ℝ) ≤ (T : ℝ) := by exact_mod_cast hkT
  have hA := (hduhamel_ind k le_rfl).trans
    (mul_le_mul_of_nonneg_right hk_le_T (by positivity))
  calc ‖_‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix _ _ ℂ) - Q) _‖ +
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q _ - projectedTLayerVec B (P := P) (N := N) (ref := ref) S β t ψ_DR k hkT‖ :=
        norm_add_le _ _
    _ ≤ (T : ℝ) * (2 : ℝ) ^ (-(P : ℤ)) +
          (T : ℝ) * (2 * b_star * Real.sqrt (4096 * (P : ℝ) * (M : ℝ)) * (2 : ℝ) ^ (-(P : ℤ))) :=
        add_le_add hfinal_tail hA
    _ = (T : ℝ) * (1 + 2 * b_star * Real.sqrt (4096 * (P : ℝ) * (M : ℝ))) * (2 : ℝ) ^ (-(P : ℤ)) := by ring

/-- Helper: product of `k` step unitaries for `uncompressedTLayerState`. -/
private def uncompressedPrefixU (B : ℕ) {M T N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ) :
    (k : ℕ) → k ≤ T →
    Matrix (((Fin B → d_reg) × ref) × KeepCnt T M N) (((Fin B → d_reg) × ref) × KeepCnt T M N) ℂ
  | 0, _ => 1
  | k + 1, hk =>
      unitaryEvol (keepPulseHRef B (N := N) (ref := ref) S ⟨k, hk⟩ (β k)) (t k) *
        uncompressedPrefixU B (N := N) (ref := ref) S β t k (Nat.le_of_succ_le hk)

/-- Helper: product of `k` step unitaries for `projectedTLayerState`. -/
private def projectedPrefixU (B : ℕ) {M T N P : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ) :
    (k : ℕ) → k ≤ T →
    Matrix (((Fin B → d_reg) × ref) × KeepCnt T M N) (((Fin B → d_reg) × ref) × KeepCnt T M N) ℂ
  | 0, _ => 1
  | k + 1, hk =>
      unitaryEvol (keepPulseHRefProj B (P := P) (N := N) (ref := ref) S ⟨k, hk⟩ (β k)) (t k) *
        projectedPrefixU B (P := P) (N := N) (ref := ref) S β t k (Nat.le_of_succ_le hk)

private lemma uncompressedPrefixU_unitary (B : ℕ) {M T N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ T),
      uncompressedPrefixU B (N := N) (ref := ref) S β t k hk ∈ Matrix.unitaryGroup _ ℂ
  | 0, _ => one_mem _
  | k + 1, hk => mul_mem (unitaryEvol_unitary _ _) (uncompressedPrefixU_unitary B S β t k (Nat.le_of_succ_le hk))

private lemma projectedPrefixU_unitary (B : ℕ) {M T N P : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ T),
      projectedPrefixU B (P := P) (N := N) (ref := ref) S β t k hk ∈ Matrix.unitaryGroup _ ℂ
  | 0, _ => one_mem _
  | k + 1, hk => mul_mem (unitaryEvol_unitary _ _) (projectedPrefixU_unitary B S β t k (Nat.le_of_succ_le hk))

private lemma uncompressedTLayerState_eq_conj (B : ℕ) {M T N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ)
    (ρ_DR : MState ((Fin B → d_reg) × ref)) :
    ∀ (k : ℕ) (hk : k ≤ T),
      uncompressedTLayerState B (N := N) (ref := ref) S β t ρ_DR k hk =
        mstateConj (uncompressedPrefixU B (N := N) (ref := ref) S β t k hk)
          (uncompressedPrefixU_unitary B (N := N) (ref := ref) S β t k hk)
          (ρ_DR ⊗ᴹ MState.pure (keepCounterKet0 T M N))
  | 0, _ => by
      apply MState.ext_m
      simp [uncompressedTLayerState, uncompressedPrefixU, mstateConj_m]
  | k + 1, hk => by
      apply MState.ext_m
      simp only [uncompressedTLayerState, uncompressedPrefixU, mstateConj_m]
      rw [uncompressedTLayerState_eq_conj B S β t ρ_DR k (Nat.le_of_succ_le hk), mstateConj_m,
        Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

private lemma projectedTLayerState_eq_conj (B : ℕ) {M T N P : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ)
    (ρ_DR : MState ((Fin B → d_reg) × ref)) :
    ∀ (k : ℕ) (hk : k ≤ T),
      projectedTLayerState B (P := P) (N := N) (ref := ref) S β t ρ_DR k hk =
        mstateConj (projectedPrefixU B (P := P) (N := N) (ref := ref) S β t k hk)
          (projectedPrefixU_unitary B (P := P) (N := N) (ref := ref) S β t k hk)
          (ρ_DR ⊗ᴹ MState.pure (keepCounterKet0 T M N))
  | 0, _ => by
      apply MState.ext_m
      simp [projectedTLayerState, projectedPrefixU, mstateConj_m]
  | k + 1, hk => by
      apply MState.ext_m
      simp only [projectedTLayerState, projectedPrefixU, mstateConj_m]
      rw [projectedTLayerState_eq_conj B S β t ρ_DR k (Nat.le_of_succ_le hk), mstateConj_m,
        Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

private lemma uncompressedTLayerVec_eq_mul (B : ℕ) {M T N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ)
    (ψ_DR : EuclideanSpace ℂ ((Fin B → d_reg) × ref)) :
    ∀ (k : ℕ) (hk : k ≤ T),
      uncompressedTLayerVec B (N := N) (ref := ref) S β t ψ_DR k hk =
        Matrix.toEuclideanCLM (𝕜 := ℂ)
          (uncompressedPrefixU B (N := N) (ref := ref) S β t k hk)
          (initKeepRefVec ψ_DR)
  | 0, _ => by
      ext p; simp [uncompressedTLayerVec, uncompressedPrefixU]
  | k + 1, hk => by
      simp only [uncompressedTLayerVec, uncompressedPrefixU]
      rw [toEuclideanCLM_mul, uncompressedTLayerVec_eq_mul B S β t ψ_DR k (Nat.le_of_succ_le hk)]

private lemma projectedTLayerVec_eq_mul (B : ℕ) {M T N P : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ)
    (ψ_DR : EuclideanSpace ℂ ((Fin B → d_reg) × ref)) :
    ∀ (k : ℕ) (hk : k ≤ T),
      projectedTLayerVec B (P := P) (N := N) (ref := ref) S β t ψ_DR k hk =
        Matrix.toEuclideanCLM (𝕜 := ℂ)
          (projectedPrefixU B (P := P) (N := N) (ref := ref) S β t k hk)
          (initKeepRefVec ψ_DR)
  | 0, _ => by
      ext p; simp [projectedTLayerVec, projectedPrefixU]
  | k + 1, hk => by
      simp only [projectedTLayerVec, projectedPrefixU]
      rw [toEuclideanCLM_mul, projectedTLayerVec_eq_mul B S β t ψ_DR k (Nat.le_of_succ_le hk)]

/-- Count-readout POVM on `((Fin B → d_reg) × ref) × KeepCnt T M N` measuring layer `j : Fin T`. -/
def keepCountRefPOVM {B M T N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (j : Fin T) : POVM (Fin M → Fin (N + 1)) (((Fin B → d_reg) × ref) × KeepCnt T M N) :=
  let M_proj : (Fin M → Fin (N + 1)) → HermitianMat (((Fin B → d_reg) × ref) × KeepCnt T M N) ℂ := fun m =>
    ⟨(1 : Matrix ((Fin B → d_reg) × ref) _ ℂ) ⊗ₖ keepCountProjMat (N := N) j m, by
      show ((1 : Matrix ((Fin B → d_reg) × ref) _ ℂ) ⊗ₖ keepCountProjMat (N := N) j m)ᴴ = _
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      congr 1; ext c₁ c₂
      by_cases h : c₁ = c₂
      · subst h; simp only [Matrix.conjTranspose_apply, keepCountProjMat, Matrix.diagonal_apply_eq]; split_ifs <;> simp
      · simp [Matrix.conjTranspose_apply, keepCountProjMat, h, Ne.symm h]⟩
  { mats := M_proj
    nonneg := fun m => by
      rw [HermitianMat.zero_le_iff]
      exact Matrix.PosSemidef.one.kronecker (by
        rw [keepCountProjMat, Matrix.posSemidef_diagonal_iff]; intro c; split_ifs <;> simp)
    normalized := by
      apply Subtype.ext
      change (∑ m : Fin M → Fin (N + 1), M_proj m).mat =
        (1 : HermitianMat (((Fin B → d_reg) × ref) × KeepCnt T M N) ℂ).mat
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      ext ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
      rw [Matrix.sum_apply, Matrix.one_apply]
      have hterm : ∀ m : Fin M → Fin (N + 1),
          (M_proj m).mat (x₁, c₁) (x₂, c₂) =
          (if x₁ = x₂ then (1 : ℂ) else 0) *
            (if c₁ = c₂ then (if (fun i => c₁ (j, i)) = m then 1 else 0) else 0) := fun m => by
        simp [M_proj, Matrix.kroneckerMap_apply, Matrix.one_apply, keepCountProjMat, Matrix.diagonal_apply]
      simp_rw [hterm]
      by_cases hc : c₁ = c₂
      · subst hc
        rw [Finset.sum_eq_single (fun i => c₁ (j, i))]
        · simp
        · intro m _ hm; simp [Ne.symm hm]
        · simp
      · simp [hc] }

/-- **End-to-End Mixed/Entangled 2-Bank vs Uncompressed `T`-Layer TV Bound (`app_keep.tex:245–252`):**
    For ANY mixed (and possibly arbitrarily entangled!) data-reference state `ρ_DR`, ANY `1 ≤ k ≤ T`
    distinct adjacent-layer pulses `(β_a, t_a)` (`0 ≤ β_a ≤ b_*`, `0 ≤ t_a ≤ 1`), and `P ≥ 64 * 4096 * b_*² * M`,
    measuring `compBankReadoutPOVM` on the 2-bank compressed run `twoBankRunState` agrees with
    measuring `keepCountRefPOVM ⟨k - 1, _⟩` on the uncompressed `T`-layer run `uncompressedTLayerState`
    within total variation distance at most `T * (1 + 2 * b_* * √(4096 * P * M)) * 2^(-P)`. -/
theorem twoBank_vs_uncompressed_tvDist_le (B : ℕ) {M T N P : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (hB : 0 < B) (hP : 0 < P)
    (S : Fin M → HermitianMat d_reg ℂ) (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 1)
    {b_star : ℝ} (hb0 : 0 ≤ b_star)
    (hP_ge : (64 * 4096 : ℝ) * b_star ^ 2 * (M : ℝ) ≤ (P : ℝ))
    (β t : ℕ → ℝ) (ρ_DR : MState ((Fin B → d_reg) × ref))
    (k : ℕ) (hk1 : 1 ≤ k) (hkT : k ≤ T)
    (hsched : ∀ a < k, 0 ≤ β a ∧ β a ≤ b_star ∧ 0 ≤ t a ∧ t a ≤ 1) :
    let j : Fin T := ⟨k - 1, by omega⟩
    tvDist
      ((compBankReadoutPOVM (d_X := (Fin B → d_reg) × ref) M P N).measure
        (twoBankRunState B (P := P) (N := N) (ref := ref) S β t ρ_DR k))
      ((keepCountRefPOVM (B := B) (d_reg := d_reg) (ref := ref) j).measure
        (uncompressedTLayerState B (N := N) (ref := ref) S β t ρ_DR k hkT)) ≤
      (T : ℝ) * (1 + 2 * b_star * Real.sqrt (4096 * (P : ℝ) * (M : ℝ))) * (2 : ℝ) ^ (-(P : ℤ)) := by
  intro j
  have h2b_eq :
      (compBankReadoutPOVM (d_X := (Fin B → d_reg) × ref) M P N).measure
        (twoBankRunState B (P := P) (N := N) (ref := ref) S β t ρ_DR k) =
      (keepCountRefPOVM (B := B) (d_reg := d_reg) (ref := ref) j).measure
        (projectedTLayerState B (P := P) (N := N) (ref := ref) S β t ρ_DR k hkT) :=
    twoBankReadout_eq_projected_keepCountPOVM B hP S β t ρ_DR k hk1 hkT
  rw [h2b_eq]
  -- Spectral decomposition of `ρ_DR` + `pure_povm_tv_le_vec_diff`!
  obtain ⟨p, ket, hp_nn, hp_sum, hdecomp⟩ := mstate_spectral_decomp ρ_DR
  let U_cp := projectedPrefixU B (P := P) (N := N) (ref := ref) S β t k hkT
  let U_ex := uncompressedPrefixU B (N := N) (ref := ref) S β t k hkT
  let hU_cp := projectedPrefixU_unitary B (P := P) (N := N) (ref := ref) S β t k hkT
  let hU_ex := uncompressedPrefixU_unitary B (N := N) (ref := ref) S β t k hkT
  let Λ := keepCountRefPOVM (B := B) (T := T) (M := M) (N := N) (d_reg := d_reg) (ref := ref) j
  have hmeas_decomp : ∀ (U : Matrix (((Fin B → d_reg) × ref) × KeepCnt T M N) _ ℂ)
      (hU : U ∈ Matrix.unitaryGroup _ ℂ) (m : Fin M → Fin (N + 1)),
      (Λ.measure (mstateConj U hU (ρ_DR ⊗ᴹ MState.pure (keepCounterKet0 T M N))) m : ℝ) =
      ∑ r : (Fin B → d_reg) × ref, p r * RCLike.re (vecExpVal
        (Matrix.toEuclideanCLM (𝕜 := ℂ) U (initKeepRefVec (WithLp.toLp 2 (ket r).vec)))
        (Λ.mats m).mat) := by
    intro U hU m
    change RCLike.re ((Λ.mats m).mat * (U * (ρ_DR ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m * Uᴴ)).trace = _
    have hkron : (ρ_DR ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m =
        ∑ r : (Fin B → d_reg) × ref, (p r : ℂ) • (MState.pure (ket r) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m := by
      ext ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
      change ρ_DR.m x₁ x₂ * (MState.pure (keepCounterKet0 T M N)).m c₁ c₂ =
        (∑ r : (Fin B → d_reg) × ref, (p r : ℂ) • (MState.pure (ket r) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m) (x₁, c₁) (x₂, c₂)
      rw [hdecomp, Matrix.sum_apply, Matrix.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      change ((p r : ℂ) * (MState.pure (ket r)).m x₁ x₂) * (MState.pure (keepCounterKet0 T M N)).m c₁ c₂ =
        (p r : ℂ) * ((MState.pure (ket r)).m x₁ x₂ * (MState.pure (keepCounterKet0 T M N)).m c₁ c₂)
      ring
    rw [hkron, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsm : (Λ.mats m).mat * (U * ((p r : ℂ) • (MState.pure (ket r) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m) * Uᴴ) =
        (p r : ℂ) • ((Λ.mats m).mat * (U * (MState.pure (ket r) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m * Uᴴ)) := by simp
    rw [hsm, Matrix.trace_smul, smul_eq_mul, RCLike.re_eq_complex_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    let ψr := Matrix.toEuclideanCLM (𝕜 := ℂ) U (initKeepRefVec (T := T) (M := M) (N := N) (WithLp.toLp 2 (ket r).vec))
    have hpure : U * (MState.pure (ket r) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m * Uᴴ =
        Matrix.of fun a b => ψr.ofLp a * starRingEnd ℂ (ψr.ofLp b) := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, ψr,
        Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Complex.star_def, initKeepRefVec]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, map_mul]
      change U a s * (((ket r).vec s.1 * starRingEnd ℂ ((ket r).vec q.1)) *
          ((keepCounterKet0 T M N).vec s.2 * starRingEnd ℂ ((keepCounterKet0 T M N).vec q.2))) *
          starRingEnd ℂ (U b q) = _
      ring
    rw [hpure, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, vecExpVal, Matrix.mulVec,
      dotProduct, Pi.star_apply, Complex.star_def]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
  rw [projectedTLayerState_eq_conj B S β t ρ_DR k hkT, uncompressedTLayerState_eq_conj B S β t ρ_DR k hkT]
  unfold tvDist
  have hsum_bound :
      (1 / 2 : ℝ) * ∑ m : Fin M → Fin (N + 1),
        |(Λ.measure (mstateConj U_cp hU_cp (ρ_DR ⊗ᴹ MState.pure (keepCounterKet0 T M N))) m : ℝ) -
         (Λ.measure (mstateConj U_ex hU_ex (ρ_DR ⊗ᴹ MState.pure (keepCounterKet0 T M N))) m : ℝ)| ≤
      ∑ r : (Fin B → d_reg) × ref, p r * ((1 / 2 : ℝ) * ∑ m : Fin M → Fin (N + 1),
        |RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) U_cp (initKeepRefVec (WithLp.toLp 2 (ket r).vec))) (Λ.mats m).mat) -
         RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) U_ex (initKeepRefVec (WithLp.toLp 2 (ket r).vec))) (Λ.mats m).mat)|) := by
    have hrew : ∀ m : Fin M → Fin (N + 1),
        |(Λ.measure (mstateConj U_cp hU_cp (ρ_DR ⊗ᴹ MState.pure (keepCounterKet0 T M N))) m : ℝ) -
         (Λ.measure (mstateConj U_ex hU_ex (ρ_DR ⊗ᴹ MState.pure (keepCounterKet0 T M N))) m : ℝ)| ≤
        ∑ r : (Fin B → d_reg) × ref, p r *
          |RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) U_cp (initKeepRefVec (WithLp.toLp 2 (ket r).vec))) (Λ.mats m).mat) -
           RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) U_ex (initKeepRefVec (WithLp.toLp 2 (ket r).vec))) (Λ.mats m).mat)| := fun m => by
      rw [hmeas_decomp U_cp hU_cp m, hmeas_decomp U_ex hU_ex m, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun r _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (hp_nn r)]
    calc (1 / 2 : ℝ) * ∑ m, _ ≤ (1 / 2 : ℝ) * ∑ m, ∑ r, p r * _ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hrew m) (by norm_num)
      _ = ∑ r, p r * ((1 / 2 : ℝ) * ∑ m, _) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]; ring
  refine hsum_bound.trans ?_
  have hper_r : ∀ r : (Fin B → d_reg) × ref,
      (1 / 2 : ℝ) * ∑ m : Fin M → Fin (N + 1),
        |RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) U_cp (initKeepRefVec (WithLp.toLp 2 (ket r).vec))) (Λ.mats m).mat) -
         RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) U_ex (initKeepRefVec (WithLp.toLp 2 (ket r).vec))) (Λ.mats m).mat)| ≤
      (T : ℝ) * (1 + 2 * b_star * Real.sqrt (4096 * (P : ℝ) * (M : ℝ))) * (2 : ℝ) ^ (-(P : ℤ)) := by
    intro r
    let vr : EuclideanSpace ℂ ((Fin B → d_reg) × ref) := WithLp.toLp 2 (ket r).vec
    have hvr : ‖vr‖ = 1 := by
      have hsq : ‖vr‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; exact (ket r).normalized'
      nlinarith [norm_nonneg vr]
    have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U_cp (initKeepRefVec (T := T) (M := M) (N := N) vr)‖ = 1 := by
      rw [norm_toEuclideanCLM_unitary hU_cp, norm_initKeepRefVec, hvr]
    have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U_ex (initKeepRefVec (T := T) (M := M) (N := N) vr)‖ = 1 := by
      rw [norm_toEuclideanCLM_unitary hU_ex, norm_initKeepRefVec, hvr]
    refine (pure_povm_tv_le_vec_diff Λ _ _ h1 h2).trans ?_
    rw [norm_sub_rev, ← uncompressedTLayerVec_eq_mul B S β t vr k hkT,
      ← projectedTLayerVec_eq_mul B S β t vr k hkT]
    exact multiPulse_adjacentLayer_compression_err_le B hB hP S hS hb0 hP_ge β t k hkT hsched vr hvr.le
  calc ∑ r, p r * _ ≤ ∑ r, p r * ((T : ℝ) * (1 + 2 * b_star * Real.sqrt (4096 * (P : ℝ) * (M : ℝ))) * (2 : ℝ) ^ (-(P : ℤ))) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hper_r r) (hp_nn r)
    _ = _ := by rw [← Finset.sum_mul, hp_sum, one_mul]

/-- Trivial `PUnit`-reference bridge equating `uncompressedTLayerState` (with `ref = PUnit`, at crossing `k = j* + 1`)
    to the exact `keepPrefixUnitary` state in `keepSeedStageProto`! -/
lemma uncompressedTLayer_punit_measure_eq_keepPrefix (B : ℕ) {M T N : ℕ} {d_reg : Type}
    [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) (u : Fin T → ℝ)
    {j_star : Fin T} (hcross : keepCrossing T b_star u = some j_star)
    (ρ_data : MState (Fin B → d_reg)) :
    let β_seq : ℕ → ℝ := fun a => if ha : a < T then keepBetaRaw T u (⟨a, ha⟩ : Fin T).castSucc else 0
    let t_seq : ℕ → ℝ := fun a => if ha : a < T then keepEffTime T b_star u ⟨a, ha⟩ else 0
    let ρ_DR : MState ((Fin B → d_reg) × PUnit) := ρ_data ⊗ᴹ MState.pure (Ket.basis PUnit.unit)
    (keepCountRefPOVM (B := B) (d_reg := d_reg) (ref := PUnit) j_star).measure
      (uncompressedTLayerState B (N := N) (ref := PUnit) S β_seq t_seq ρ_DR (j_star.val + 1) j_star.isLt) =
    (keepCountPOVM (B := B) (d_reg := d_reg) (N := N) j_star).measure
      (mstateConj (keepPrefixUnitary B S (N := N) b_star u T le_rfl)
        (keepPrefixUnitary_unitary B S (N := N) b_star u T le_rfl)
        (ρ_data ⊗ᴹ MState.pure (keepCounterKet0 T M N))) := by
  intro β_seq t_seq ρ_DR
  have hfreeze_st :
      mstateConj (keepPrefixUnitary B S (N := N) b_star u T le_rfl)
        (keepPrefixUnitary_unitary B S (N := N) b_star u T le_rfl)
        (ρ_data ⊗ᴹ MState.pure (keepCounterKet0 T M N)) =
      mstateConj (keepPrefixUnitary B S (N := N) b_star u (j_star.val + 1) j_star.isLt)
        (keepPrefixUnitary_unitary B S (N := N) b_star u (j_star.val + 1) j_star.isLt)
        (ρ_data ⊗ᴹ MState.pure (keepCounterKet0 T M N)) := by
    apply MState.ext_m
    rw [mstateConj_m, mstateConj_m,
      keepPrefixUnitary_freeze B S (N := N) b_star u hcross T le_rfl (Nat.succ_le_of_lt j_star.isLt)]
  rw [hfreeze_st]
  -- Explicit `PUnit`-dropping equivalence `((Fin B → d_reg) × PUnit) × KeepCnt ≃ KeepSpace`
  let e : (((Fin B → d_reg) × PUnit) × KeepCnt T M N) ≃ KeepSpace B M T N d_reg :=
    { toFun := fun p => (p.1.1, p.2)
      invFun := fun q => ((q.1, PUnit.unit), q.2)
      left_inv := fun ⟨⟨_, ⟨⟩⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hH_eq : ∀ (a : ℕ) (ha : a < T),
      ∀ p q : ((Fin B → d_reg) × PUnit) × KeepCnt T M N,
        (keepPulseHRef B (N := N) (ref := PUnit) S ⟨a, ha⟩ (β_seq a)).mat p q =
          (WUP.WeakMeasurement.keepPulseH B S (N := N) ⟨a, ha⟩ (β_seq a)).mat (e p) (e q) := by
    intro a ha ⟨⟨x₁, ⟨⟩⟩, c₁⟩ ⟨⟨x₂, ⟨⟩⟩, c₂⟩
    rw [keepPulseH_mat]
    change (((β_seq a : ℂ) • ∑ i : Fin M,
        ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix PUnit PUnit ℂ)) ⊗ₖ
          (siteOp ((⟨a, ha⟩ : Fin T), i) (counterZ N 4096) +
            if hj : 0 < a then siteOp ((⟨a - 1, by omega⟩ : Fin T), i) (counterY N 4096) else 0)) -
      (((β_seq a ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
        ((batchAvgD B S i).mat ⊗ₖ (1 : Matrix PUnit PUnit ℂ)) ⊗ₖ
          (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ))) ((x₁, PUnit.unit), c₁) ((x₂, PUnit.unit), c₂) = _
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ↓reduceIte, mul_one, counterLift, liftCnt, liftData, e, Equiv.coe_fn_mk]
    congr 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.add_mul]
      simp only [Matrix.add_apply]
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.kroneckerMap_apply]
      by_cases hj : 0 < a
      · rw [dite_eq_left hj, dite_eq_left hj, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.mul_one, Matrix.kroneckerMap_apply]; ring
      · rw [dite_eq_right hj, dite_eq_right hj]; simp
  have hU_step : ∀ (a : ℕ) (ha : a < T) (p q : ((Fin B → d_reg) × PUnit) × KeepCnt T M N),
      unitaryEvol (keepPulseHRef B (N := N) (ref := PUnit) S ⟨a, ha⟩ (β_seq a)) (t_seq a) p q =
        unitaryEvol (WUP.WeakMeasurement.keepPulseH B S (N := N) ⟨a, ha⟩ (β_seq a)) (t_seq a) (e p) (e q) := by
    intro a ha
    let P_e : Matrix (KeepSpace B M T N d_reg) (((Fin B → d_reg) × PUnit) × KeepCnt T M N) ℂ :=
      Matrix.of fun r s => if r = e s then 1 else 0
    have hP_H : P_e * (keepPulseHRef B (N := N) (ref := PUnit) S ⟨a, ha⟩ (β_seq a)).mat =
        (WUP.WeakMeasurement.keepPulseH B S (N := N) ⟨a, ha⟩ (β_seq a)).mat * P_e := by
      ext r s
      simp only [Matrix.mul_apply, P_e, Matrix.of_apply]
      rw [Finset.sum_eq_single (e.symm r), Finset.sum_eq_single (e s)]
      · simpa [e.apply_symm_apply] using hH_eq a ha (e.symm r) s
      · intro r' _ hr'; simp [hr']
      · simp
      · intro s' _ hs'; have hne : r ≠ e s' := fun h => hs' (by rw [h, e.symm_apply_apply])
        simp [hne]
      · simp
    have hP_U := unitaryEvol_intertwine _ _ P_e hP_H (t_seq a)
    intro p q
    have h := congrFun₂ hP_U (e p) q
    simp only [Matrix.mul_apply, P_e, Matrix.of_apply] at h
    rw [Finset.sum_eq_single p, Finset.sum_eq_single (e q)] at h
    · simpa using h
    · intro r' _ hr'; simp [hr']
    · simp
    · intro s' _ hs'; have hne : e p ≠ e s' := fun h => hs' (e.injective h).symm
      simp [hne]
    · simp
  have hstate_eq : ∀ (k : ℕ) (hk : k ≤ T) (p q : ((Fin B → d_reg) × PUnit) × KeepCnt T M N),
      (uncompressedTLayerState B (N := N) (ref := PUnit) S β_seq t_seq ρ_DR k hk).m p q =
        (mstateConj (keepPrefixUnitary B S (N := N) b_star u k hk)
          (keepPrefixUnitary_unitary B S (N := N) b_star u k hk)
          (ρ_data ⊗ᴹ MState.pure (keepCounterKet0 T M N))).m (e p) (e q) := by
    intro k
    induction k with
    | zero =>
        intro _ ⟨⟨x₁, ⟨⟩⟩, c₁⟩ ⟨⟨x₂, ⟨⟩⟩, c₂⟩
        change (ρ_data.m x₁ x₂ * ((Ket.basis PUnit.unit).vec PUnit.unit *
            star ((Ket.basis PUnit.unit).vec PUnit.unit))) *
            (MState.pure (keepCounterKet0 T M N)).m c₁ c₂ =
          (((1 : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ) *
            (ρ_data ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m *
            (1 : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ)ᴴ : Matrix _ _ ℂ)) (x₁, c₁) (x₂, c₂)
        simp [Ket.basis]
        rfl
    | succ n ih =>
        intro hn p q
        have hβn : β_seq n = keepBetaRaw T u (⟨n, hn⟩ : Fin T).castSucc := dite_eq_left hn
        have htn : t_seq n = keepEffTime T b_star u ⟨n, hn⟩ := dite_eq_left hn
        have hstep_conj :
            mstateConj (keepPrefixUnitary B S (N := N) b_star u (n + 1) hn)
              (keepPrefixUnitary_unitary B S (N := N) b_star u (n + 1) hn)
              (ρ_data ⊗ᴹ MState.pure (keepCounterKet0 T M N)) =
            mstateConj (unitaryEvol (WUP.WeakMeasurement.keepPulseH B S (N := N) ⟨n, hn⟩ (β_seq n)) (t_seq n))
              (unitaryEvol_unitary _ _)
              (mstateConj (keepPrefixUnitary B S (N := N) b_star u n (Nat.le_of_succ_le hn))
                (keepPrefixUnitary_unitary B S (N := N) b_star u n (Nat.le_of_succ_le hn))
                (ρ_data ⊗ᴹ MState.pure (keepCounterKet0 T M N))) := by
          apply MState.ext_m
          simp only [keepPrefixUnitary, mstateConj_m, hβn, htn, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hstep_conj]
        dsimp only [uncompressedTLayerState]
        rw [mstateConj_m, mstateConj_m]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Equiv.sum_comp e.symm]
        congr 1
        · refine Finset.sum_congr rfl fun s _ => ?_
          rw [hU_step n hn p (e.symm s), ih (Nat.le_of_succ_le hn) (e.symm s) (e.symm r),
            e.apply_symm_apply, e.apply_symm_apply]
        · rw [hU_step n hn q (e.symm r), e.apply_symm_apply]
  ext m
  have h1 : ((keepCountRefPOVM (B := B) (d_reg := d_reg) (ref := PUnit) j_star).measure
      (uncompressedTLayerState B (N := N) (ref := PUnit) S β_seq t_seq ρ_DR (j_star.val + 1) j_star.isLt) m : ℝ) =
      RCLike.re (((keepCountRefPOVM (B := B) (d_reg := d_reg) (ref := PUnit) j_star).mats m).mat *
        (uncompressedTLayerState B (N := N) (ref := PUnit) S β_seq t_seq ρ_DR (j_star.val + 1) j_star.isLt).m).trace := rfl
  have h2 : ((keepCountPOVM (B := B) (d_reg := d_reg) (N := N) j_star).measure
      (mstateConj (keepPrefixUnitary B S (N := N) b_star u (j_star.val + 1) j_star.isLt)
        (keepPrefixUnitary_unitary B S (N := N) b_star u (j_star.val + 1) j_star.isLt)
        (ρ_data ⊗ᴹ MState.pure (keepCounterKet0 T M N))) m : ℝ) =
      RCLike.re (((keepCountPOVM (B := B) (d_reg := d_reg) (N := N) j_star).mats m).mat *
        (mstateConj (keepPrefixUnitary B S (N := N) b_star u (j_star.val + 1) j_star.isLt)
          (keepPrefixUnitary_unitary B S (N := N) b_star u (j_star.val + 1) j_star.isLt)
          (ρ_data ⊗ᴹ MState.pure (keepCounterKet0 T M N))).m).trace := rfl
  rw [h1, h2]; congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hstate_eq (j_star.val + 1) j_star.isLt (e.symm b) (e.symm a), e.apply_symm_apply, e.apply_symm_apply]
  congr 1
  change ((1 : Matrix ((Fin B → d_reg) × PUnit) _ ℂ) ⊗ₖ keepCountProjMat (N := N) j_star m)
      (e.symm a) (e.symm b) =
    ((1 : Matrix (Fin B → d_reg) _ ℂ) ⊗ₖ keepCountProjMat (N := N) j_star m) a b
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, e]

/-- Trivial `PUnit`-reference bridge equating `idealTwoBankSeqState` (without `ref`) to `twoBankRunState` with `ref = PUnit`. -/
lemma idealTwoBankSeqState_measure_eq_twoBankRun_punit (B : ℕ) {M N P : ℕ} {d_reg : Type}
    [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ)
    (ρ_data : MState (Fin B → d_reg)) (k : ℕ) :
    let U_seq : Fin k → Matrix (TwoBankSpace B M P d_reg) (TwoBankSpace B M P d_reg) ℂ := fun a =>
      unitaryEvol (twoBankPulseH B (P := P) (N := N) S (decide (0 < a.val)) (β a.val)) (t a.val)
    let ρ_DR : MState ((Fin B → d_reg) × PUnit) := ρ_data ⊗ᴹ MState.pure (Ket.basis PUnit.unit)
    (compBankReadoutPOVM (d_X := Fin B → d_reg) M P N).measure
      (idealTwoBankSeqState (zeroBankKet M P) k U_seq (fun _a => unitaryEvol_unitary _ _)
        (ρ_data ⊗ᴹ MState.pure (zeroBankKet M P))) =
    (compBankReadoutPOVM (d_X := (Fin B → d_reg) × PUnit) M P N).measure
      (twoBankRunState B (P := P) (N := N) (ref := PUnit) S β t ρ_DR k) := by
  intro U_seq ρ_DR
  let e1 : OneBankSpaceRef B M P d_reg PUnit ≃ ((Fin B → d_reg) × BankBits M P) :=
    { toFun := fun p => (p.1.1, p.2)
      invFun := fun q => ((q.1, PUnit.unit), q.2)
      left_inv := fun ⟨⟨_, ⟨⟩⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let e2 : TwoBankSpaceRef B M P d_reg PUnit ≃ TwoBankSpace B M P d_reg :=
    { toFun := fun p => (p.1.1, p.2)
      invFun := fun q => ((q.1, PUnit.unit), q.2)
      left_inv := fun ⟨⟨_, ⟨⟩⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hU_eq : ∀ (hasRet : Bool) (βv tv : ℝ) (p q : TwoBankSpaceRef B M P d_reg PUnit),
      unitaryEvol (twoBankPulseHRef B (P := P) (N := N) (ref := PUnit) S hasRet βv) tv p q =
        unitaryEvol (twoBankPulseH B (P := P) (N := N) S hasRet βv) tv (e2 p) (e2 q) := by
    intro hasRet βv tv
    let P_e : Matrix (TwoBankSpace B M P d_reg) (TwoBankSpaceRef B M P d_reg PUnit) ℂ :=
      Matrix.of fun r s => if r = e2 s then 1 else 0
    have hP_H : P_e * (twoBankPulseHRef B (P := P) (N := N) (ref := PUnit) S hasRet βv).mat =
        (twoBankPulseH B (P := P) (N := N) S hasRet βv).mat * P_e := by
      ext r s
      simp only [Matrix.mul_apply, P_e, Matrix.of_apply]
      rw [Finset.sum_eq_single (e2.symm r), Finset.sum_eq_single (e2 s)]
      · simp only [e2.apply_symm_apply, ↓reduceIte, one_mul, mul_one]
        rcases s with ⟨⟨x₂, ⟨⟩⟩, c₂⟩
        rcases r with ⟨x₁, c₁⟩
        change (((βv : ℂ) • ∑ i : Fin M,
            ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix PUnit PUnit ℂ)) ⊗ₖ
              (((1 : Matrix (BankBits M P) (BankBits M P) ℂ) ⊗ₖ compZ M P N 4096 i) +
                if hasRet then compY M P N 4096 i ⊗ₖ (1 : Matrix (BankBits M P) (BankBits M P) ℂ) else 0)) -
          (((βv ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
            ((batchAvgD B S i).mat ⊗ₖ (1 : Matrix PUnit PUnit ℂ)) ⊗ₖ
              (1 : Matrix (BankBits M P × BankBits M P) (BankBits M P × BankBits M P) ℂ)))
            ((x₁, PUnit.unit), c₁) ((x₂, PUnit.unit), c₂) =
          (((βv : ℂ) • ∑ i : Fin M,
            (batchAvgA B S i).mat ⊗ₖ
              (((1 : Matrix (BankBits M P) (BankBits M P) ℂ) ⊗ₖ compZ M P N 4096 i) +
                if hasRet then compY M P N 4096 i ⊗ₖ (1 : Matrix (BankBits M P) (BankBits M P) ℂ) else 0)) -
          (((βv ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
            (batchAvgD B S i).mat ⊗ₖ
              (1 : Matrix (BankBits M P × BankBits M P) (BankBits M P × BankBits M P) ℂ)))
            (x₁, c₁) (x₂, c₂)
        simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      · intro r' _ hr'; simp [hr']
      · simp
      · intro s' _ hs'; have hne : r ≠ e2 s' := fun h => hs' (by rw [h, e2.symm_apply_apply])
        simp [hne]
      · simp
    have hP_U := unitaryEvol_intertwine _ _ P_e hP_H tv
    intro p q
    have h := congrFun₂ hP_U (e2 p) q
    simp only [Matrix.mul_apply, P_e, Matrix.of_apply] at h
    rw [Finset.sum_eq_single p, Finset.sum_eq_single (e2 q)] at h
    · simpa using h
    · intro r' _ hr'; simp [hr']
    · simp
    · intro s' _ hs'; have hne : e2 p ≠ e2 s' := fun h => hs' (e2.injective h).symm
      simp [hne]
    · simp
  have hst : ∀ (m_step : ℕ) (p q : OneBankSpaceRef B M P d_reg PUnit),
      (twoBankRunState B (P := P) (N := N) (ref := PUnit) S β t ρ_DR m_step).m p q =
        (idealTwoBankSeqState (zeroBankKet M P) m_step
          (fun a : Fin m_step => unitaryEvol (twoBankPulseH B (P := P) (N := N) S (decide (0 < a.val)) (β a.val)) (t a.val))
          (fun _ => unitaryEvol_unitary _ _)
          (ρ_data ⊗ᴹ MState.pure (zeroBankKet M P))).m (e1 p) (e1 q) := by
    intro m_step
    induction m_step with
    | zero =>
        intro ⟨⟨x₁, ⟨⟩⟩, b₁⟩ ⟨⟨x₂, ⟨⟩⟩, b₂⟩
        change (ρ_data.m x₁ x₂ * ((Ket.basis PUnit.unit).vec PUnit.unit *
            star ((Ket.basis PUnit.unit).vec PUnit.unit))) * (MState.pure (zeroBankKet M P)).m b₁ b₂ =
          ρ_data.m x₁ x₂ * (MState.pure (zeroBankKet M P)).m b₁ b₂
        simp [Ket.basis]
    | succ n ih =>
        intro p q
        simp only [twoBankRunState, twoBankStepChannel, idealTwoBankSeqState,
          partialTraceRetiring, partialTraceRetiringMat,
          mstateConj_m, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.val_last]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Equiv.sum_comp e2.symm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Equiv.sum_comp e2.symm]
        congr 1
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [hU_eq (decide (0 < n)) (β n) (t n) (p.1, (r, p.2)) (e2.symm b), e2.apply_symm_apply]
          congr 1
          change (twoBankRunState B (P := P) (N := N) (ref := PUnit) S β t ρ_DR n).m
              ((e2.symm b).1, (e2.symm b).2.1) ((e2.symm a).1, (e2.symm a).2.1) *
              ((zeroBankKet M P).vec (e2.symm b).2.2 * star ((zeroBankKet M P).vec (e2.symm a).2.2)) = _
          rw [ih ((e2.symm b).1, (e2.symm b).2.1) ((e2.symm a).1, (e2.symm a).2.1)]
          rfl
        · rw [hU_eq (decide (0 < n)) (β n) (t n) (q.1, (r, q.2)) (e2.symm a), e2.apply_symm_apply]; rfl
  ext m
  have h1 : ((compBankReadoutPOVM (d_X := Fin B → d_reg) M P N).measure
      (idealTwoBankSeqState (zeroBankKet M P) k U_seq (fun _a => unitaryEvol_unitary _ _)
        (ρ_data ⊗ᴹ MState.pure (zeroBankKet M P))) m : ℝ) =
      RCLike.re (((compBankReadoutPOVM (d_X := Fin B → d_reg) M P N).mats m).mat *
        (idealTwoBankSeqState (zeroBankKet M P) k U_seq (fun _a => unitaryEvol_unitary _ _)
          (ρ_data ⊗ᴹ MState.pure (zeroBankKet M P))).m).trace := rfl
  have h2 : ((compBankReadoutPOVM (d_X := (Fin B → d_reg) × PUnit) M P N).measure
      (twoBankRunState B (P := P) (N := N) (ref := PUnit) S β t ρ_DR k) m : ℝ) =
      RCLike.re (((compBankReadoutPOVM (d_X := (Fin B → d_reg) × PUnit) M P N).mats m).mat *
        (twoBankRunState B (P := P) (N := N) (ref := PUnit) S β t ρ_DR k).m).trace := rfl
  rw [h1, h2]; congr 1
  symm
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp e1.symm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp e1.symm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hst k (e1.symm b) (e1.symm a), e1.apply_symm_apply, e1.apply_symm_apply]
  congr 1
  change ((1 : Matrix ((Fin B → d_reg) × PUnit) _ ℂ) ⊗ₖ compBankReadoutProj (P := P) m)
      (e1.symm a) (e1.symm b) =
    ((1 : Matrix (Fin B → d_reg) _ ℂ) ⊗ₖ compBankReadoutProj (P := P) m) a b
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, e1]

end MultiPulseCompression

/-! ## Section 2: Sharp Retained-Batch Stage & Unified Main 2 Theorems (`H.3 · Main 2 retained · B`) -/

section SharpRetainedStage

open scoped Matrix.Norms.L2Operator
open WUP.Foundations.CostedBatchProtocol

local instance instDecidableEqTaylorAncSharp (m : ℕ) (A : Type) [DecidableEq A] :
    DecidableEq (TaylorAnc m A) :=
  @instDecidableEqProd _ _ inferInstance
    (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance inferInstance))

local instance instDecidableEqRegStackSharp (B h K n : ℕ) :
    DecidableEq (Fin B → Fin h → Fin K → QubitVec n) :=
  @Fintype.decidablePiFintype _ _ (fun _ =>
    @Fintype.decidablePiFintype _ _ (fun _ =>
      @Fintype.decidablePiFintype _ _ (fun _ => inferInstance) inferInstance) inferInstance) inferInstance

local instance instDecidableEqOneBankStackSharp (B h K n M P : ℕ) :
    DecidableEq ((Fin B → Fin h → Fin K → QubitVec n) × BankBits M P) :=
  @instDecidableEqProd _ _ (instDecidableEqRegStackSharp B h K n) inferInstance

local instance instDecidableEqTwoBankStackSharp (B h K n M P : ℕ) :
    DecidableEq (TwoBankSpace B M P (Fin h → Fin K → QubitVec n)) :=
  @instDecidableEqProd _ _ (instDecidableEqRegStackSharp B h K n) inferInstance

/-- Explicit separation of quantum data wires from extra auxiliary wires (`2 * (M + P)` compressed
    banks plus block-encoding / Taylor clean-simulation ancillas) in the sharp retained-batch run. -/
structure SharpRetainedSpaceBreakdown where
  dataQubits : ℕ
  bankQubits : ℕ
  ancQubits : ℕ
  deriving DecidableEq

/-- Total extra auxiliary qubits beyond the retained quantum data register:
    `2 * (M + P_comp) + ancQubits` (zero `T * M * clog(N + 1)` and zero `M * log²(M / ε)`). -/
def SharpRetainedSpaceBreakdown.extraAuxQubits (b : SharpRetainedSpaceBreakdown) : ℕ :=
  b.bankQubits + b.ancQubits

/-- Total peak live qubits = `dataQubits + extraAuxQubits`. -/
def SharpRetainedSpaceBreakdown.totalPeakQubits (b : SharpRetainedSpaceBreakdown) : ℕ :=
  b.dataQubits + b.extraAuxQubits

/-- Half of the even run-length compression cutoff `P_comp = 2 * sharpCompCutoffHalf M T ξ_stage`.
    Satisfies both `64 * 4096 * 32768^2 * M ≤ P_comp` and
    `T * (1 + 2 * 32768 * √(4096 * P_comp * M)) * 2^(-P_comp) ≤ ξ_stage / 6`,
    while remaining linear `O(M + paperLog (max 2 (M * X / ξ_stage)))` with ZERO `M * log` factor. -/
def sharpCompCutoffHalf (M T : ℕ) (ξ_stage : ℝ) : ℕ :=
  32 * 4096 * 32768 ^ 2 * M +
    Nat.clog 2 (max 2 (Nat.ceil (24 * (T : ℝ) * (1 + 2 * 32768 * Real.sqrt (4096 * (M : ℝ))) / ξ_stage))) + 16

/-- Even compressed run-length total-count cutoff `P_comp = 2 * sharpCompCutoffHalf M T ξ_stage`. -/
def sharpCompCutoff (M T : ℕ) (ξ_stage : ℝ) : ℕ :=
  2 * sharpCompCutoffHalf M T ξ_stage

/-- Certified Word-RAM bit-width `w_ram` holding exact cleared numerator `keepBetaNum`,
    exact cleared denominator `keepBetaDen`, measured count `m i ≤ N_cnt`, and `65536 < 2^17`. -/
def sharpRamWordBits (T p_bits N_cnt : ℕ) : ℕ :=
  max 17 (max (Nat.clog 2 (N_cnt + 1) + 1) (12 * T + 2 * T * (p_bits + 1) + 1))

/-- Explicit per-stage data-vs-auxiliary wire breakdown for `sharpRetainedStageCosted`. -/
def sharpStageSpaceBreakdown (n M K T h_avg B_blk m_sim auxQubits : ℕ) (ξ_stage : ℝ) :
    SharpRetainedSpaceBreakdown where
  dataQubits := B_blk * h_avg * (n * K)
  bankQubits := 2 * (M + sharpCompCutoff M T ξ_stage)
  ancQubits := auxQubits + Nat.clog 2 (3 * M) + Nat.clog 2 B_blk + Nat.clog 2 h_avg +
    counterBits m_sim + Nat.clog 2 (m_sim + 2) + 8

/-- Explicit concrete stage work / Clifford+T gate constant (`≥ 1`). -/
def sharpRetainedStageWorkConst : ℝ := (2 : ℝ) ^ (120 : ℕ)

lemma sharpRetainedStageWorkConst_ge_one : 1 ≤ sharpRetainedStageWorkConst := by
  unfold sharpRetainedStageWorkConst; norm_num

/-- Explicit concrete stage data-register width constant (`≥ 1`). -/
def sharpRetainedDataQubitConst : ℝ := (2 : ℝ) ^ (33 : ℕ)

lemma sharpRetainedDataQubitConst_ge_one : 1 ≤ sharpRetainedDataQubitConst := by
  unfold sharpRetainedDataQubitConst; norm_num

/-- Explicit concrete stage extra-auxiliary width constant (`≥ 1`). -/
def sharpRetainedExtraAuxConst : ℝ := (2 : ℝ) ^ (54 : ℕ)

lemma sharpRetainedExtraAuxConst_ge_one : 1 ≤ sharpRetainedExtraAuxConst := by
  unfold sharpRetainedExtraAuxConst; norm_num

private lemma sharp_paperLog_le_self {x : ℝ} (hx : 2 ≤ x) : paperLog x ≤ x := by
  rw [paperLog_eq_logb hx]
  have hx_le : x ≤ (2 : ℝ) ^ x := by
    set k : ℕ := Nat.floor x
    have hk_le : (k : ℝ) ≤ x := Nat.floor_le (by linarith only [hx])
    have hx_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    have hnat : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have h1 : x ≤ (2 : ℝ) ^ k := by
      have hnatR : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hnatR; linarith only [hx_lt, hnatR]
    calc x ≤ (2 : ℝ) ^ k := h1
      _ = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      _ ≤ (2 : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
  calc Real.logb 2 x ≤ Real.logb 2 ((2 : ℝ) ^ x) :=
        Real.logb_le_logb_of_le one_lt_two (by linarith only [hx]) hx_le
    _ = x := Real.logb_rpow (by norm_num) (by norm_num)

private lemma sharp_clog2_le_self (k : ℕ) : Nat.clog 2 k ≤ k :=
  (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.le_of_lt Nat.lt_two_pow_self)

private lemma sharp_abs_avgBox_le :
    ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ),
      BoxInt n f → BoxInt n (fun u => |f u|) →
      |avgBox n f| ≤ avgBox n (fun u => |f u|)
  | 0, _, _, _ => le_rfl
  | n + 1, f, hf, hf_abs => by
      simp only [avgBox]
      rw [abs_le]
      constructor
      · have hneg : -(avgBox n (fun u => ∫ x in (0 : ℝ)..1, |f (Fin.snoc u x)|)) =
            avgBox n (fun u => ∫ x in (0 : ℝ)..1, -|f (Fin.snoc u x)|) := by
          rw [show -(avgBox n (fun u => ∫ x in (0 : ℝ)..1, |f (Fin.snoc u x)|)) =
              (-1 : ℝ) * avgBox n (fun u => ∫ x in (0 : ℝ)..1, |f (Fin.snoc u x)|) by ring,
            ← avgBox_const_mul]
          refine avgBox_congr_Ioc fun u _ => ?_
          rw [← intervalIntegral.integral_const_mul]; congr 1; funext x; ring
        rw [hneg]
        have hbox_neg : BoxInt n (fun u => ∫ x in (0 : ℝ)..1, -|f (Fin.snoc u x)|) := by
          have := boxInt_const_mul (-1 : ℝ) hf_abs.2
          refine boxInt_congr_Ioc this fun u _ => ?_
          rw [← intervalIntegral.integral_const_mul]; congr 1; funext x; ring
        refine avgBox_mono_Ioc hbox_neg hf.2 fun u hu => ?_
        rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
        refine MeasureTheory.integral_mono_ae ((hf_abs.1 u hu).neg.1) (hf.1 u hu).1 ?_
        filter_upwards with x; exact neg_abs_le (f (Fin.snoc u x))
      · refine avgBox_mono_Ioc hf.2 hf_abs.2 fun u hu => ?_
        rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
        refine MeasureTheory.integral_mono_ae (hf.1 u hu).1 (hf_abs.1 u hu).1 ?_
        filter_upwards with x; exact le_abs_self (f (Fin.snoc u x))

private lemma sharp_tvDist_le_one {α : Type} [Fintype α] (p q : ProbDistribution α) :
    tvDist p q ≤ 1 := by
  unfold tvDist
  have h1 : ∀ a : α, |(p a : ℝ) - (q a : ℝ)| ≤ (p a : ℝ) + (q a : ℝ) := fun a => by
    rw [abs_le]; constructor <;> linarith [prob_nonneg p a, prob_nonneg q a]
  calc (1 / 2 : ℝ) * ∑ a : α, |(p a : ℝ) - (q a : ℝ)|
      ≤ (1 / 2 : ℝ) * ∑ a : α, ((p a : ℝ) + (q a : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h1 a) (by norm_num)
    _ = (1 / 2 : ℝ) * ((∑ a : α, (p a : ℝ)) + ∑ a : α, (q a : ℝ)) := by rw [Finset.sum_add_distrib]
    _ = 1 := by rw [p.normalized, q.normalized]; ring

/-- Domain reshaping equivalence `(Fin (B * h) → d) ≃ (Fin B → Fin h → d)`. -/
private def sharpDomEquiv (B h : ℕ) (d : Type) : (Fin (B * h) → d) ≃ (Fin B → Fin h → d) where
  toFun x a b := x (finProdFinEquiv (a, b))
  invFun f idx := f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  left_inv x := funext fun idx => congrArg x (finProdFinEquiv.apply_symm_apply idx)
  right_inv f := funext fun a => funext fun b => by simp [finProdFinEquiv.symm_apply_apply]

/-- Bundled exact parameter bounds for `sharpRetainedStageCosted` when `0 < ξ_stage < 1`,
    including sharp linear-in-`(M + L_ξ)` compression cutoff `P_comp` and Word-RAM width `w_ram`. -/
private structure SharpRetainedParamBounds (M X : ℕ) (T h_avg B_blk : ℕ) (b_star : ℝ)
    (N_cnt P_comp : ℕ) (α_max : ℝ) (r_sim m_sim p_bits w_ram : ℕ) (ξ_stage L_X L_ξ : ℝ) : Prop where
  hLX8 : 8 ≤ L_X
  hLX_le_Lξ : L_X ≤ L_ξ
  hLX_le_X : L_X ≤ (X : ℝ)
  hb_eq : b_star = 32768
  hT13 : 13 ≤ T
  hT_le : (T : ℝ) ≤ 5 * L_X
  hh1 : 1 ≤ h_avg
  hh_le : (h_avg : ℝ) ≤ (2 : ℝ) ^ 14 * L_X
  hB1 : 1 ≤ B_blk
  hB_le : (B_blk : ℝ) ≤ (2 : ℝ) ^ 19 * L_X
  hN1 : 1 ≤ N_cnt
  hN_le : (N_cnt : ℝ) ≤ (2 : ℝ) ^ 49 * L_X
  hα_le : α_max ≤ (2 : ℝ) ^ 48 * (M : ℝ) * L_X
  hr_le : (r_sim : ℝ) ≤ (2 : ℝ) ^ 50 * (M : ℝ) * L_X
  hm_le : (m_sim : ℝ) ≤ (2 : ℝ) ^ 7 * L_ξ
  hp_le : (p_bits : ℝ) ≤ 200 * L_ξ
  hclog_N : (Nat.clog 2 (N_cnt + 1) : ℝ) ≤ 102 * L_X
  hclog_B : (Nat.clog 2 B_blk : ℝ) ≤ 40 * L_X
  hclog_h : (Nat.clog 2 h_avg : ℝ) ≤ 30 * L_X
  hP_pos : 0 < P_comp
  hP_ge : (64 * 4096 : ℝ) * b_star ^ 2 * (M : ℝ) ≤ (P_comp : ℝ)
  hP_err : (T : ℝ) * (1 + 2 * b_star * Real.sqrt (4096 * (P_comp : ℝ) * (M : ℝ))) *
      (2 : ℝ) ^ (-(P_comp : ℤ)) ≤ ξ_stage / 6
  hP_le : (P_comp : ℝ) ≤ (2 : ℝ) ^ 49 * ((M : ℝ) + L_ξ)
  hw17 : 17 ≤ w_ram
  hN_lt_pow : N_cnt < 2 ^ w_ram
  hbeta_le_w : 12 * T + 2 * T * (p_bits + 1) + 1 ≤ w_ram
  hw_le : (w_ram : ℝ) ≤ 2200 * L_X * L_ξ

private lemma sharp_compCutoff_bounds {M X T : ℕ} {ξ_stage L_X L_ξ : ℝ}
    (hM : 1 ≤ M) (hX256 : 256 ≤ X) (hT13 : 13 ≤ T) (hT_le : (T : ℝ) ≤ 5 * L_X)
    (hLX8 : 8 ≤ L_X) (hLX_le_X : L_X ≤ (X : ℝ)) (hLX_le_Lξ : L_X ≤ L_ξ)
    (hξ0 : 0 < ξ_stage) (hξ1 : ξ_stage < 1)
    (hLξ_def : L_ξ = paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))) :
    let P_comp := sharpCompCutoff M T ξ_stage
    0 < P_comp ∧
    (64 * 4096 : ℝ) * (32768 : ℝ) ^ 2 * (M : ℝ) ≤ (P_comp : ℝ) ∧
    (T : ℝ) * (1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (P_comp : ℝ) * (M : ℝ))) *
      (2 : ℝ) ^ (-(P_comp : ℤ)) ≤ ξ_stage / 6 ∧
    (P_comp : ℝ) ≤ (2 : ℝ) ^ 49 * ((M : ℝ) + L_ξ) := by
  intro P_comp
  set P_half : ℕ := sharpCompCutoffHalf M T ξ_stage
  have hP_eq : P_comp = 2 * P_half := rfl
  have hPh16 : 16 ≤ P_half := by dsimp only [P_half, sharpCompCutoffHalf]; omega
  have hP_pos : 0 < P_comp := by omega
  have hP_ge : (64 * 4096 : ℝ) * (32768 : ℝ) ^ 2 * (M : ℝ) ≤ (P_comp : ℝ) := by
    have hnat : 64 * 4096 * 32768 ^ 2 * M ≤ P_comp := by
      dsimp only [P_comp, sharpCompCutoff, sharpCompCutoffHalf]; omega
    have hcast : ((64 * 4096 * 32768 ^ 2 * M : ℕ) : ℝ) ≤ (P_comp : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  -- Error bound: `√P_comp ≤ 2^P_half` and `24 * T * (1 + 2*32768*√(4096 M)) / ξ_stage ≤ 2^P_half`
  have hP_err : (T : ℝ) * (1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (P_comp : ℝ) * (M : ℝ))) *
      (2 : ℝ) ^ (-(P_comp : ℤ)) ≤ ξ_stage / 6 := by
    have h2Ph_pos : (0 : ℝ) < (2 : ℝ) ^ P_half := by positivity
    have hsqrtP_le : Real.sqrt (P_comp : ℝ) ≤ (2 : ℝ) ^ P_half := by
      have hnat : 2 * P_half ≤ 2 ^ P_half * 2 ^ P_half := by
        have h1 : P_half ≤ 2 ^ P_half := Nat.le_of_lt Nat.lt_two_pow_self
        have h2 : 2 ≤ 2 ^ P_half := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ P_half := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact Nat.mul_le_mul h2 h1
      have hR : (P_comp : ℝ) ≤ ((2 : ℝ) ^ P_half) ^ 2 := by
        rw [hP_eq, sq]; exact_mod_cast hnat
      calc Real.sqrt (P_comp : ℝ) ≤ Real.sqrt (((2 : ℝ) ^ P_half) ^ 2) := Real.sqrt_le_sqrt hR
        _ = (2 : ℝ) ^ P_half := Real.sqrt_sq h2Ph_pos.le
    have hsqrtP_ge1 : (1 : ℝ) ≤ Real.sqrt (P_comp : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hP_pos)
    have hfac_sqrt : 1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (P_comp : ℝ) * (M : ℝ)) ≤
        Real.sqrt (P_comp : ℝ) * (1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (M : ℝ))) := by
      have hrew : 4096 * (P_comp : ℝ) * (M : ℝ) = (P_comp : ℝ) * (4096 * (M : ℝ)) := by ring
      rw [hrew, Real.sqrt_mul (Nat.cast_nonneg P_comp)]
      linarith only [hsqrtP_ge1]
    set A : ℝ := 24 * (T : ℝ) * (1 + 2 * 32768 * Real.sqrt (4096 * (M : ℝ))) / ξ_stage
    have hA_le : A ≤ (2 : ℝ) ^ P_half := by
      have hceil : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
      have hmax : (Nat.ceil A : ℝ) ≤ ((max 2 (Nat.ceil A) : ℕ) : ℝ) := by
        exact_mod_cast le_max_right 2 (Nat.ceil A)
      have hclog : (max 2 (Nat.ceil A) : ℕ) ≤ 2 ^ P_half := by
        have h1 := Nat.le_pow_clog one_lt_two (max 2 (Nat.ceil A))
        have h2 : Nat.clog 2 (max 2 (Nat.ceil A)) ≤ P_half := by
          dsimp only [P_half, sharpCompCutoffHalf, A]; omega
        exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
      have hclogR : ((max 2 (Nat.ceil A) : ℕ) : ℝ) ≤ (2 : ℝ) ^ P_half := by exact_mod_cast hclog
      exact (hceil.trans hmax).trans hclogR
    have h2neg : (2 : ℝ) ^ (-(P_comp : ℤ)) = ((2 : ℝ) ^ P_half)⁻¹ * ((2 : ℝ) ^ P_half)⁻¹ := by
      rw [_root_.zpow_neg, zpow_natCast, hP_eq, two_mul, pow_add, mul_inv]
    have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
    have hnum_nn : 0 ≤ 1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (M : ℝ)) := by positivity
    have hstep1 : Real.sqrt (P_comp : ℝ) * ((2 : ℝ) ^ P_half)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h2Ph_pos]; exact hsqrtP_le
    have hstep2 : (T : ℝ) * (1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (M : ℝ))) * ((2 : ℝ) ^ P_half)⁻¹ ≤
        ξ_stage / 24 := by
      rw [← div_eq_mul_inv, div_le_iff₀ h2Ph_pos]
      have hA' : 24 * (T : ℝ) * (1 + 2 * 32768 * Real.sqrt (4096 * (M : ℝ))) ≤ (2 : ℝ) ^ P_half * ξ_stage := by
        rwa [div_le_iff₀ hξ0] at hA_le
      linarith only [hA']
    calc (T : ℝ) * (1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (P_comp : ℝ) * (M : ℝ))) *
          (2 : ℝ) ^ (-(P_comp : ℤ))
        ≤ (T : ℝ) * (Real.sqrt (P_comp : ℝ) * (1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (M : ℝ)))) *
            (((2 : ℝ) ^ P_half)⁻¹ * ((2 : ℝ) ^ P_half)⁻¹) := by
          rw [h2neg]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_sqrt hT_nn) (by positivity)
      _ = (Real.sqrt (P_comp : ℝ) * ((2 : ℝ) ^ P_half)⁻¹) *
            ((T : ℝ) * (1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (M : ℝ))) * ((2 : ℝ) ^ P_half)⁻¹) := by ring
      _ ≤ 1 * (ξ_stage / 24) := mul_le_mul hstep1 hstep2 (by positivity) zero_le_one
      _ ≤ ξ_stage / 6 := by linarith only [hξ0]
  -- Linear upper bound: `P_comp ≤ 2^49 * (M + L_ξ)` (ZERO `M * log`!)
  have hP_le : (P_comp : ℝ) ≤ (2 : ℝ) ^ 49 * ((M : ℝ) + L_ξ) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hX256_R : (256 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX256
    set Q : ℝ := (M : ℝ) * (X : ℝ) / ξ_stage
    have hX_le_Q : (X : ℝ) ≤ Q := by
      dsimp only [Q]; rw [le_div_iff₀ hξ0]; nlinarith only [hM1, hX256_R, hξ0, hξ1]
    have hQ256 : 256 ≤ Q := by linarith only [hX256_R, hX_le_Q]
    have hLξ_eq : L_ξ = Real.logb 2 Q := by
      rw [hLξ_def, max_eq_right (by linarith only [hQ256])]; exact paperLog_eq_logb (by linarith only [hQ256])
    have hLξ8 : 8 ≤ L_ξ := by linarith only [hLX8, hLX_le_Lξ]
    set A : ℝ := 24 * (T : ℝ) * (1 + 2 * 32768 * Real.sqrt (4096 * (M : ℝ))) / ξ_stage
    have hsqrtM : Real.sqrt (4096 * (M : ℝ)) ≤ 64 * (M : ℝ) := by
      have hsq : 4096 * (M : ℝ) ≤ (64 * (M : ℝ)) ^ 2 := by nlinarith only [hM1]
      calc Real.sqrt (4096 * (M : ℝ)) ≤ Real.sqrt ((64 * (M : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 64 * (M : ℝ) := Real.sqrt_sq (by linarith only [hM1])
    have hA_le_Q : A ≤ (2 : ℝ) ^ 30 * Q := by
      have hT_X : (T : ℝ) ≤ 5 * (X : ℝ) := by linarith only [hT_le, hLX_le_X]
      have hfac : 1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (M : ℝ)) ≤ (2 : ℝ) ^ 23 * (M : ℝ) := by
        linarith only [hM1, hsqrtM]
      have hnum : 24 * (T : ℝ) * (1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (M : ℝ))) ≤
          24 * (5 * (X : ℝ)) * ((2 : ℝ) ^ 23 * (M : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT_X (by norm_num)) hfac (by positivity) (by positivity)
      have hdiv := div_le_div_of_nonneg_right hnum hξ0.le
      have hrew : 24 * (5 * (X : ℝ)) * ((2 : ℝ) ^ 23 * (M : ℝ)) / ξ_stage =
          (120 * (2 : ℝ) ^ 23) * Q := by dsimp only [Q]; ring
      have hc : (120 * (2 : ℝ) ^ 23 : ℝ) ≤ (2 : ℝ) ^ 30 := by norm_num
      have hQ_nn : 0 ≤ Q := by linarith only [hQ256]
      calc A ≤ (120 * (2 : ℝ) ^ 23) * Q := by dsimp only [A]; linarith only [hdiv, hrew]
        _ ≤ (2 : ℝ) ^ 30 * Q := mul_le_mul_of_nonneg_right hc hQ_nn
    have hmax_le : ((max 2 (Nat.ceil A) : ℕ) : ℝ) ≤ (2 : ℝ) ^ 31 * Q := by
      rw [Nat.cast_max, Nat.cast_ofNat]
      refine max_le (by linarith only [hQ256]) ?_
      have hAnn : 0 ≤ A := by dsimp only [A]; positivity
      have hc := Nat.ceil_lt_add_one hAnn
      linarith only [hc, hA_le_Q, hQ256]
    have hclog_le : (Nat.clog 2 (max 2 (Nat.ceil A)) : ℝ) ≤ 10 * L_ξ := by
      have hpos : (0 : ℝ) < ((max 2 (Nat.ceil A) : ℕ) : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (le_max_left 2 _)
      have h2Q : 2 ≤ (2 : ℝ) ^ 31 * Q := by linarith only [hQ256]
      calc (Nat.clog 2 (max 2 (Nat.ceil A)) : ℝ)
          ≤ 2 * paperLog ((max 2 (Nat.ceil A) : ℕ) : ℝ) := clog_two_le_two_mul_paperLog _
        _ ≤ 2 * paperLog ((2 : ℝ) ^ 31 * Q) :=
            mul_le_mul_of_nonneg_left (paperLog_mono hpos hmax_le) (by norm_num)
        _ = 2 * Real.logb 2 ((2 : ℝ) ^ 31 * Q) := by rw [paperLog_eq_logb h2Q]
        _ = 2 * (31 + L_ξ) := by
            rw [Real.logb_mul (by norm_num) (by linarith only [hQ256]),
              Real.logb_pow, Real.logb_self_eq_one one_lt_two, hLξ_eq]; ring
        _ ≤ 10 * L_ξ := by linarith only [hLξ8]
    have hP_cast : (P_comp : ℝ) =
        2 * ((32 * 4096 * (32768 : ℝ) ^ 2) * (M : ℝ) + (Nat.clog 2 (max 2 (Nat.ceil A)) : ℝ) + 16) := by
      dsimp only [P_comp, sharpCompCutoff, sharpCompCutoffHalf, A]; push_cast; ring
    rw [hP_cast]
    have hM_nn : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith only [hclog_le, hLξ8, hM_nn]
  exact ⟨hP_pos, hP_ge, hP_err, hP_le⟩

/-- Exact parameter bounds for `sharpRetainedStageCosted` when `0 < ξ_stage < 1`. -/
private lemma sharp_retained_stage_param_bounds {M X : ℕ} {ξ_stage : ℝ}
    (hM : 1 ≤ M) (hX256 : 256 ≤ X) (hξ0 : 0 < ξ_stage) (hξ1 : ξ_stage < 1) :
    let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
    let T : ℕ := keepSteps (X : ℝ)
    let h_avg : ℕ := Nat.ceil (20 * (T : ℝ) / η)
    let B_blk : ℕ := Nat.ceil (1 + 65536 * (T : ℝ))
    let b_star : ℝ := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
    let N_cnt : ℕ := keepCounterCutoff T b_star
    let P_comp : ℕ := sharpCompCutoff M T ξ_stage
    let α_max : ℝ := 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2
    let r_sim : ℕ := max 1 (Nat.ceil (2 * α_max))
    let m_sim : ℕ := max 1 (Nat.ceil (2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))))
    let K_p : ℝ := (T : ℝ) + 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage +
      42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage
    let p_extra : ℕ := max 1 (Nat.clog 2 (Nat.ceil K_p))
    let p_bits : ℕ := 8 * T + p_extra
    let w_ram : ℕ := sharpRamWordBits T p_bits N_cnt
    let L_X : ℝ := paperLog (X : ℝ)
    let L_ξ : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))
    SharpRetainedParamBounds M X T h_avg B_blk b_star N_cnt P_comp α_max r_sim m_sim p_bits w_ram
      ξ_stage L_X L_ξ := by
  intro η T h_avg B_blk b_star N_cnt P_comp α_max r_sim m_sim K_p p_extra p_bits w_ram L_X L_ξ
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 2 ≤ X by omega)
  have hX256_R : (256 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX256
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hLX_eq : L_X = Real.logb 2 (X : ℝ) := paperLog_eq_logb hX2
  have hLX8 : 8 ≤ L_X := by
    rw [hLX_eq]
    have h256 : Real.logb 2 (256 : ℝ) = 8 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]; norm_num
    rw [← h256]; exact Real.logb_le_logb_of_le one_lt_two (by norm_num) hX256_R
  set Q : ℝ := (M : ℝ) * (X : ℝ) / ξ_stage
  have hX_le_Q : (X : ℝ) ≤ Q := by
    dsimp only [Q]; rw [le_div_iff₀ hξ0]; nlinarith only [hM1, hX256_R, hξ0, hξ1]
  have hQ256 : 256 ≤ Q := by linarith only [hX256_R, hX_le_Q]
  have hQ2_le : Q ≤ Q ^ 2 := by nlinarith only [hQ256]
  have hQ3_le : Q ≤ Q ^ 3 := by nlinarith only [hQ2_le, hQ256]
  have hmax_eq : max (2 : ℝ) Q = Q := max_eq_right (by linarith only [hQ256])
  have hLX_le_Lξ : L_X ≤ L_ξ := by
    dsimp only [L_X, L_ξ]; rw [hmax_eq]
    exact paperLog_mono (by linarith only [hX256_R]) hX_le_Q
  have hLξ_eq : L_ξ = Real.logb 2 Q := by
    dsimp only [L_ξ]; rw [hmax_eq]; exact paperLog_eq_logb (by linarith only [hQ256])
  have hLξ8 : 8 ≤ L_ξ := by linarith only [hLX8, hLX_le_Lξ]
  have hLX_le_X : L_X ≤ (X : ℝ) := sharp_paperLog_le_self hX2
  have hsqrt4096 : Real.sqrt 4096 = 64 := by
    rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hη_eq : η = 1 / 128 := by dsimp only [η]; norm_num
  have hb_eq : b_star = 32768 := by
    dsimp only [b_star]; rw [hsqrt4096, hη_eq]
    rw [min_eq_left (by nlinarith only [hM1, hX256_R])]; norm_num
  have hT_bds := keepSteps_bounds hX2
  have hT13 : 13 ≤ T := hT_bds.1
  have hT_le : (T : ℝ) ≤ 5 * L_X := by rw [hLX_eq] at hLX8 ⊢; linarith only [hT_bds.2.1, hLX8]
  have hh1 : 1 ≤ h_avg := Nat.ceil_pos.mpr (by dsimp only [η]; positivity)
  have hh_le : (h_avg : ℝ) ≤ (2 : ℝ) ^ 14 * L_X := by
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 20 * (T : ℝ) / η by dsimp only [η]; positivity)
    dsimp only [h_avg]; rw [hη_eq] at hc ⊢; linarith only [hc, hT_le, hLX8]
  have hB1 : 1 ≤ B_blk := Nat.ceil_pos.mpr (by positivity)
  have hB_le : (B_blk : ℝ) ≤ (2 : ℝ) ^ 19 * L_X := by
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 + 65536 * (T : ℝ) by positivity)
    dsimp only [B_blk]; linarith only [hc, hT_le, hLX8]
  have hN_eq : N_cnt = 2 ^ 48 + 16 * T := by
    dsimp only [N_cnt, keepCounterCutoff]; rw [hb_eq]
    have hc : Nat.ceil (64 * 4096 * (32768 : ℝ) ^ 2) = 2 ^ 48 := by
      have : (64 * 4096 * (32768 : ℝ) ^ 2 : ℝ) = ((2 ^ 48 : ℕ) : ℝ) := by norm_num
      rw [this, Nat.ceil_natCast]
    rw [hc]
  have hN1 : 1 ≤ N_cnt := by rw [hN_eq]; omega
  have hN_le : (N_cnt : ℝ) ≤ (2 : ℝ) ^ 49 * L_X := by
    rw [hN_eq]; push_cast; linarith only [hT_le, hLX8]
  have hsqrt_N : Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) ≤ (2 : ℝ) ^ 29 * L_X := by
    have hsq : (4096 : ℝ) * (N_cnt : ℝ) ≤ ((2 : ℝ) ^ 29 * L_X) ^ 2 := by
      have h1 : (4096 : ℝ) * (N_cnt : ℝ) = (2 : ℝ) ^ 60 + 65536 * (T : ℝ) := by
        rw [hN_eq]; push_cast; ring
      rw [h1]
      have hL2 : 64 ≤ L_X ^ 2 := by nlinarith only [hLX8]
      have hT_sq : 65536 * (T : ℝ) ≤ (2 : ℝ) ^ 20 * L_X ^ 2 := by nlinarith only [hT_le, hLX8]
      have hsq_id : ((2 : ℝ) ^ 29 * L_X) ^ 2 = (2 : ℝ) ^ 58 * L_X ^ 2 := by ring
      linarith only [hL2, hT_sq, hsq_id]
    calc Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ))
        ≤ Real.sqrt (((2 : ℝ) ^ 29 * L_X) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (2 : ℝ) ^ 29 * L_X := Real.sqrt_sq (by linarith only [hLX8])
  have hα_le : α_max ≤ (2 : ℝ) ^ 48 * (M : ℝ) * L_X := by
    dsimp only [α_max]; rw [hb_eq]
    have h1 : 4 * (32768 : ℝ) * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) ≤ (2 : ℝ) ^ 46 * L_X := by
      calc 4 * (32768 : ℝ) * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ))
          ≤ 4 * 32768 * ((2 : ℝ) ^ 29 * L_X) := mul_le_mul_of_nonneg_left hsqrt_N (by norm_num)
        _ = (2 : ℝ) ^ 46 * L_X := by norm_num; ring
    have h2 : (32768 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 30 * L_X := by linarith only [hLX8]
    have h3 : 2 * (M : ℝ) * (4 * (32768 : ℝ) * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + 32768 ^ 2) ≤
        2 * (M : ℝ) * (((2 : ℝ) ^ 46 + (2 : ℝ) ^ 30) * L_X) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by linarith only [hM1])
    have h4 : (2 : ℝ) ≤ (M : ℝ) * L_X := by nlinarith only [hM1, hLX8]
    have hML_pos : 0 ≤ (M : ℝ) * L_X := by nlinarith only [hM1, hLX8]
    linarith only [h3, h4, hML_pos]
  have hr_le : (r_sim : ℝ) ≤ (2 : ℝ) ^ 50 * (M : ℝ) * L_X := by
    dsimp only [r_sim]
    have hα_nn : 0 ≤ 2 * α_max := by dsimp only [α_max]; rw [hb_eq]; positivity
    have hc : (Nat.ceil (2 * α_max) : ℝ) < 2 * α_max + 1 := Nat.ceil_lt_add_one hα_nn
    have hML1 : (1 : ℝ) ≤ (M : ℝ) * L_X := by nlinarith only [hM1, hLX8]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith only [hML1]) (by linarith only [hc, hα_le, hML1])
  have hLX_le_Q : L_X ≤ Q := hLX_le_X.trans hX_le_Q
  have hML_le_Q : (M : ℝ) * L_X / ξ_stage ≤ Q := by
    dsimp only [Q]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLX_le_X (by linarith only [hM1])) hξ0.le
  have hm_le : (m_sim : ℝ) ≤ (2 : ℝ) ^ 7 * L_ξ := by
    dsimp only [m_sim]
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have hrpos : (0 : ℝ) < (r_sim : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
    have harg_pos : 0 < 4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))) := by positivity
    have harg_le : 4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))) ≤ (2 : ℝ) ^ 57 * Q ^ 2 := by
      have hrew : 4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))) = 24 * (T : ℝ) * (r_sim : ℝ) / ξ_stage := by
        field_simp [hξ0.ne', hTpos.ne']; ring
      rw [hrew]
      have hprod : 24 * (T : ℝ) * (r_sim : ℝ) / ξ_stage ≤
          24 * (5 * L_X) * ((2 : ℝ) ^ 50 * (M : ℝ) * L_X) / ξ_stage := by
        refine div_le_div_of_nonneg_right ?_ hξ0.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hT_le (by norm_num)) hr_le (Nat.cast_nonneg _)
          (by linarith only [hLX8])
      have hprod2 : 24 * (5 * L_X) * ((2 : ℝ) ^ 50 * (M : ℝ) * L_X) / ξ_stage =
          (120 * (2 : ℝ) ^ 50) * (L_X * ((M : ℝ) * L_X / ξ_stage)) := by ring
      have hmulQ : L_X * ((M : ℝ) * L_X / ξ_stage) ≤ Q ^ 2 := by
        rw [sq]; exact mul_le_mul hLX_le_Q hML_le_Q
          (div_nonneg (mul_nonneg (by linarith only [hM1]) (by linarith only [hLX8])) hξ0.le)
          (by linarith only [hQ256])
      calc 24 * (T : ℝ) * (r_sim : ℝ) / ξ_stage
          ≤ (120 * (2 : ℝ) ^ 50) * (L_X * ((M : ℝ) * L_X / ξ_stage)) := by linarith only [hprod, hprod2]
        _ ≤ (2 : ℝ) ^ 57 * Q ^ 2 := mul_le_mul (by norm_num) hmulQ
            (mul_nonneg (by linarith only [hLX8])
              (div_nonneg (mul_nonneg (by linarith only [hM1]) (by linarith only [hLX8])) hξ0.le))
            (by norm_num)
    have hlog_le : Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ)))) ≤ 57 + 2 * L_ξ := by
      calc Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))
          ≤ Real.logb 2 ((2 : ℝ) ^ 57 * Q ^ 2) := Real.logb_le_logb_of_le one_lt_two harg_pos harg_le
        _ = Real.logb 2 ((2 : ℝ) ^ 57) + Real.logb 2 (Q ^ 2) :=
            Real.logb_mul (by norm_num) (pow_ne_zero 2 (by linarith only [hQ256]))
        _ = 57 + 2 * L_ξ := by
            rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, hLξ_eq]; ring
    have h2log_le : 2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ)))) ≤ 114 + 4 * L_ξ := by
      linarith only [hlog_le]
    have hceil_le : (Nat.ceil (2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))) : ℝ) ≤
        (2 : ℝ) ^ 7 * L_ξ := by
      by_cases hnn : 0 ≤ 2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))
      · have hc := Nat.ceil_lt_add_one hnn; linarith only [hc, h2log_le, hLξ8]
      · push Not at hnn
        rw [Nat.ceil_eq_zero.mpr hnn.le, Nat.cast_zero]; linarith only [hLξ8]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith only [hLξ8]) hceil_le
  have hp_le : (p_bits : ℝ) ≤ 200 * L_ξ := by
    have hinv_le_Q : L_X / ξ_stage ≤ Q :=
      (div_le_div_of_nonneg_right (by nlinarith only [hM1, hLX8]) hξ0.le).trans hML_le_Q
    have hKp_nn : 0 ≤ K_p := by dsimp only [K_p]; rw [hb_eq]; positivity
    have hL2Q : L_X ^ 2 ≤ Q ^ 2 := by nlinarith only [hLX_le_Q, hLX8]
    have hT2 : (T : ℝ) ^ 2 ≤ 25 * L_X ^ 2 := by nlinarith only [hT_le, Nat.cast_nonneg (α := ℝ) T, hLX8]
    have hKp_le : K_p ≤ (2 : ℝ) ^ 75 * Q ^ 3 := by
      dsimp only [K_p]; rw [hb_eq]
      have h1 : (T : ℝ) ≤ 5 * Q ^ 3 := by linarith only [hT_le, hLX_le_Q, hQ3_le]
      have h2 : 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage ≤ (2 : ℝ) ^ 57 * Q ^ 3 := by
        have h1N : ((1 + N_cnt : ℕ) : ℝ) ≤ (2 : ℝ) ^ 50 * L_X := by push_cast; linarith only [hN_le, hLX8]
        have hprod : 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage ≤
            3 * (25 * L_X ^ 2) * ((2 : ℝ) ^ 50 * L_X) / ξ_stage := by
          refine div_le_div_of_nonneg_right ?_ hξ0.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hT2 (by norm_num)) h1N (Nat.cast_nonneg _) (by positivity)
        have hrew : 3 * (25 * L_X ^ 2) * ((2 : ℝ) ^ 50 * L_X) / ξ_stage =
            (75 * (2 : ℝ) ^ 50) * (L_X ^ 2 * (L_X / ξ_stage)) := by ring
        have hQ3 : L_X ^ 2 * (L_X / ξ_stage) ≤ Q ^ 3 := by
          calc L_X ^ 2 * (L_X / ξ_stage) ≤ Q ^ 2 * Q :=
                mul_le_mul hL2Q hinv_le_Q (div_nonneg (by linarith only [hLX8]) hξ0.le) (sq_nonneg Q)
            _ = Q ^ 3 := by ring
        calc 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage
            ≤ (75 * (2 : ℝ) ^ 50) * (L_X ^ 2 * (L_X / ξ_stage)) := by linarith only [hprod, hrew]
          _ ≤ (2 : ℝ) ^ 57 * Q ^ 3 := mul_le_mul (by norm_num) hQ3
              (mul_nonneg (sq_nonneg L_X) (div_nonneg (by linarith only [hLX8]) hξ0.le)) (by norm_num)
      have h3 : 42 * (T : ℝ) ^ 2 * 32768 * α_max / ξ_stage ≤ (2 : ℝ) ^ 74 * Q ^ 3 := by
        have hprod : 42 * (T : ℝ) ^ 2 * 32768 * α_max / ξ_stage ≤
            42 * (25 * L_X ^ 2) * 32768 * ((2 : ℝ) ^ 48 * (M : ℝ) * L_X) / ξ_stage := by
          refine div_le_div_of_nonneg_right ?_ hξ0.le
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT2 (by norm_num)) (by norm_num))
            hα_le (by dsimp only [α_max]; rw [hb_eq]; positivity) (by positivity)
        have hrew : 42 * (25 * L_X ^ 2) * 32768 * ((2 : ℝ) ^ 48 * (M : ℝ) * L_X) / ξ_stage =
            (1050 * 32768 * (2 : ℝ) ^ 48) * (L_X ^ 2 * ((M : ℝ) * L_X / ξ_stage)) := by ring
        have hQ3 : L_X ^ 2 * ((M : ℝ) * L_X / ξ_stage) ≤ Q ^ 3 := by
          calc L_X ^ 2 * ((M : ℝ) * L_X / ξ_stage) ≤ Q ^ 2 * Q :=
                mul_le_mul hL2Q hML_le_Q
                  (div_nonneg (mul_nonneg (by linarith only [hM1]) (by linarith only [hLX8])) hξ0.le) (sq_nonneg Q)
            _ = Q ^ 3 := by ring
        calc 42 * (T : ℝ) ^ 2 * 32768 * α_max / ξ_stage
            ≤ (1050 * 32768 * (2 : ℝ) ^ 48) * (L_X ^ 2 * ((M : ℝ) * L_X / ξ_stage)) := by
              linarith only [hprod, hrew]
          _ ≤ (2 : ℝ) ^ 74 * Q ^ 3 := mul_le_mul (by norm_num) hQ3
              (mul_nonneg (sq_nonneg L_X)
                (div_nonneg (mul_nonneg (by linarith only [hM1]) (by linarith only [hLX8])) hξ0.le)) (by norm_num)
      have hQ3_nn : 0 ≤ Q ^ 3 := by linarith only [hQ256, hQ3_le]
      linarith only [h1, h2, h3, hQ3_nn]
    have hceil_pos : (0 : ℝ) < (Nat.ceil K_p : ℝ) := by
      have : 1 ≤ Nat.ceil K_p := Nat.ceil_pos.mpr (by dsimp only [K_p]; rw [hb_eq]; positivity)
      exact_mod_cast this
    have hceil_le : (Nat.ceil K_p : ℝ) ≤ (2 : ℝ) ^ 76 * Q ^ 3 := by
      have hc := Nat.ceil_lt_add_one hKp_nn
      have hQ3_ge : 256 ≤ Q ^ 3 := by linarith only [hQ256, hQ3_le]
      linarith only [hc, hKp_le, hQ3_ge]
    have hclog_le : (Nat.clog 2 (Nat.ceil K_p) : ℝ) ≤ 2 * (76 + 3 * L_ξ) := by
      have h2Q3 : 2 ≤ (2 : ℝ) ^ 76 * Q ^ 3 := by linarith only [hQ256, hQ3_le]
      calc (Nat.clog 2 (Nat.ceil K_p) : ℝ)
          ≤ 2 * paperLog (Nat.ceil K_p : ℝ) := clog_two_le_two_mul_paperLog _
        _ ≤ 2 * paperLog ((2 : ℝ) ^ 76 * Q ^ 3) :=
            mul_le_mul_of_nonneg_left (paperLog_mono hceil_pos hceil_le) (by norm_num)
        _ = 2 * Real.logb 2 ((2 : ℝ) ^ 76 * Q ^ 3) := by rw [paperLog_eq_logb h2Q3]
        _ = 2 * (76 + 3 * L_ξ) := by
            rw [Real.logb_mul (by norm_num) (pow_ne_zero 3 (by linarith only [hQ256])),
              Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, hLξ_eq]; ring
    have hp_ex : (p_extra : ℝ) ≤ 26 * L_ξ := by
      dsimp only [p_extra]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith only [hLξ8]) (by linarith only [hclog_le, hLξ8])
    dsimp only [p_bits]; push_cast; linarith only [hT_le, hLX_le_Lξ, hp_ex]
  have hlogL : Real.logb 2 L_X ≤ L_X := by
    have := sharp_paperLog_le_self (by linarith only [hLX8] : (2 : ℝ) ≤ L_X)
    rwa [paperLog_eq_logb (by linarith only [hLX8])] at this
  have hclog_N : (Nat.clog 2 (N_cnt + 1) : ℝ) ≤ 102 * L_X := by
    have hpos : (0 : ℝ) < ((N_cnt + 1 : ℕ) : ℝ) := by positivity
    have hle : ((N_cnt + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 50 * L_X := by push_cast; linarith only [hN_le, hLX8]
    have hpl : paperLog ((2 : ℝ) ^ 50 * L_X) = 50 + Real.logb 2 L_X := by
      rw [paperLog_eq_logb (by linarith only [hLX8]), Real.logb_mul (by norm_num) (by linarith only [hLX8]),
        Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
    calc (Nat.clog 2 (N_cnt + 1) : ℝ)
        ≤ 2 * paperLog ((N_cnt + 1 : ℕ) : ℝ) := clog_two_le_two_mul_paperLog _
      _ ≤ 2 * paperLog ((2 : ℝ) ^ 50 * L_X) := mul_le_mul_of_nonneg_left (paperLog_mono hpos hle) (by norm_num)
      _ = 2 * (50 + Real.logb 2 L_X) := by rw [hpl]
      _ ≤ 102 * L_X := by linarith only [hlogL, hLX8]
  have hclog_B : (Nat.clog 2 B_blk : ℝ) ≤ 40 * L_X := by
    have hpos : (0 : ℝ) < (B_blk : ℝ) := by exact_mod_cast (show 0 < B_blk by omega)
    have hpl : paperLog ((2 : ℝ) ^ 19 * L_X) = 19 + Real.logb 2 L_X := by
      rw [paperLog_eq_logb (by linarith only [hLX8]), Real.logb_mul (by norm_num) (by linarith only [hLX8]),
        Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
    calc (Nat.clog 2 B_blk : ℝ)
        ≤ 2 * paperLog (B_blk : ℝ) := clog_two_le_two_mul_paperLog _
      _ ≤ 2 * paperLog ((2 : ℝ) ^ 19 * L_X) := mul_le_mul_of_nonneg_left (paperLog_mono hpos hB_le) (by norm_num)
      _ = 2 * (19 + Real.logb 2 L_X) := by rw [hpl]
      _ ≤ 40 * L_X := by linarith only [hlogL, hLX8]
  have hclog_h : (Nat.clog 2 h_avg : ℝ) ≤ 30 * L_X := by
    have hpos : (0 : ℝ) < (h_avg : ℝ) := by exact_mod_cast (show 0 < h_avg by omega)
    have hpl : paperLog ((2 : ℝ) ^ 14 * L_X) = 14 + Real.logb 2 L_X := by
      rw [paperLog_eq_logb (by linarith only [hLX8]), Real.logb_mul (by norm_num) (by linarith only [hLX8]),
        Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
    calc (Nat.clog 2 h_avg : ℝ)
        ≤ 2 * paperLog (h_avg : ℝ) := clog_two_le_two_mul_paperLog _
      _ ≤ 2 * paperLog ((2 : ℝ) ^ 14 * L_X) := mul_le_mul_of_nonneg_left (paperLog_mono hpos hh_le) (by norm_num)
      _ = 2 * (14 + Real.logb 2 L_X) := by rw [hpl]
      _ ≤ 30 * L_X := by linarith only [hlogL, hLX8]
  obtain ⟨hP_pos, hP_ge_32, hP_err_32, hP_le⟩ :=
    sharp_compCutoff_bounds hM hX256 hT13 hT_le hLX8 hLX_le_X hLX_le_Lξ hξ0 hξ1 rfl
  have hP_ge : (64 * 4096 : ℝ) * b_star ^ 2 * (M : ℝ) ≤ (P_comp : ℝ) := by rwa [hb_eq]
  have hP_err : (T : ℝ) * (1 + 2 * b_star * Real.sqrt (4096 * (P_comp : ℝ) * (M : ℝ))) *
      (2 : ℝ) ^ (-(P_comp : ℤ)) ≤ ξ_stage / 6 := by rwa [hb_eq]
  have hw17 : 17 ≤ w_ram := le_max_left 17 _
  have hN_lt_pow : N_cnt < 2 ^ w_ram := by
    have h1 : N_cnt < N_cnt + 1 := Nat.lt_succ_self N_cnt
    have h2 : N_cnt + 1 ≤ 2 ^ Nat.clog 2 (N_cnt + 1) := Nat.le_pow_clog one_lt_two (N_cnt + 1)
    have h3 : Nat.clog 2 (N_cnt + 1) ≤ w_ram :=
      (Nat.le_succ _).trans ((le_max_left _ _).trans (le_max_right 17 _))
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (Nat.pow_le_pow_right (by norm_num) h3)
  have hbeta_le_w : 12 * T + 2 * T * (p_bits + 1) + 1 ≤ w_ram :=
    (le_max_right _ _).trans (le_max_right 17 _)
  have hw_le : (w_ram : ℝ) ≤ 2200 * L_X * L_ξ := by
    dsimp only [w_ram, sharpRamWordBits]
    rw [Nat.cast_max, Nat.cast_max]
    have h17 : ((17 : ℕ) : ℝ) ≤ 2200 * L_X * L_ξ := by push_cast; nlinarith only [hLX8, hLξ8]
    have hcN : ((Nat.clog 2 (N_cnt + 1) + 1 : ℕ) : ℝ) ≤ 2200 * L_X * L_ξ := by
      push_cast; nlinarith only [hclog_N, hLX8, hLξ8]
    have hbet : ((12 * T + 2 * T * (p_bits + 1) + 1 : ℕ) : ℝ) ≤ 2200 * L_X * L_ξ := by
      push_cast
      have hTp : (T : ℝ) * (p_bits : ℝ) ≤ 1000 * L_X * L_ξ := by
        calc (T : ℝ) * (p_bits : ℝ) ≤ (5 * L_X) * (200 * L_ξ) :=
              mul_le_mul hT_le hp_le (Nat.cast_nonneg _) (by linarith only [hLX8])
          _ = 1000 * L_X * L_ξ := by ring
      nlinarith only [hT_le, hTp, hLX8, hLξ8]
    exact max_le h17 (max_le hcN hbet)
  exact ⟨hLX8, hLX_le_Lξ, hLX_le_X, hb_eq, hT13, hT_le, hh1, hh_le, hB1, hB_le,
    hN1, hN_le, hα_le, hr_le, hm_le, hp_le, hclog_N, hclog_B, hclog_h,
    hP_pos, hP_ge, hP_err, hP_le, hw17, hN_lt_pow, hbeta_le_w, hw_le⟩

/-- **Clean-simulated 2-bank pulse sequence:**
    For any `k ≤ T` active/inactive pulses on `TwoBankSpace B M P d_reg`, returns `k` unitaries
    `V_seq a` on the shared clean workspace `TaylorAnc m_sim (KeepLayerAnc M B A) × TwoBankSpace B M P d_reg`,
    each approximating `unitaryEvol (twoBankPulseH B S (decide (0 < a)) β_a) t_a` to vector error
    `≤ ξ_sim / T`. -/
theorem compiledTwoBankPulses {M P T N B : ℕ} {A d_reg : Type}
    [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d_reg] [DecidableEq d_reg]
    [NeZero M] [NeZero B]
    (hM : 0 < M) (hT : 1 ≤ T) (hN : 0 < N) (hB : 0 < B)
    (S : Fin M → HermitianMat d_reg ℂ)
    (U_S : Fin M → Matrix (A × d_reg) (A × d_reg) ℂ)
    (hU_S : ∀ i, U_S i ∈ Matrix.unitaryGroup (A × d_reg) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_S i) = (S i).mat)
    {b_star : ℝ} (hb1 : 1 ≤ b_star)
    (u_hat : Fin T → ℝ) (hu_pos : ∀ j, 0 < u_hat j) (hu_le1 : ∀ j, u_hat j ≤ 1)
    {ξ_sim : ℝ} (hξ0 : 0 < ξ_sim) (hξ1 : ξ_sim < 1)
    {r_sim m_sim : ℕ} (hr1 : 1 ≤ r_sim)
    (hr_ge : 2 * (2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N : ℝ)) + b_star ^ 2) + 2) ≤ (r_sim : ℝ))
    (hm_ge : 2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_sim / (T : ℝ))) ≤ (m_sim : ℝ))
    (k : ℕ) (hkT : k ≤ T) :
    ∃ V_seq : Fin k →
        Matrix (TaylorAnc m_sim (KeepLayerAnc M B A) × TwoBankSpace B M P d_reg)
               (TaylorAnc m_sim (KeepLayerAnc M B A) × TwoBankSpace B M P d_reg) ℂ,
      (∀ a : Fin k, V_seq a ∈ Matrix.unitaryGroup _ ℂ) ∧
      (∀ (a : Fin k) (φ : EuclideanSpace ℂ (TwoBankSpace B M P d_reg)), ‖φ‖ = 1 →
        let j_a : Fin T := ⟨a.val, lt_of_lt_of_le a.isLt hkT⟩
        let U_a := unitaryEvol
          (twoBankPulseH B (P := P) (N := N) S (decide (0 < a.val)) (keepBetaRaw T u_hat j_a.castSucc))
          (keepEffTime T b_star u_hat j_a)
        let φ_in : EuclideanSpace ℂ (TaylorAnc m_sim (KeepLayerAnc M B A) × TwoBankSpace B M P d_reg) :=
          WithLp.toLp 2 (fun p => if p.1 = 0 then φ.ofLp p.2 else 0)
        let φ_i : EuclideanSpace ℂ (TaylorAnc m_sim (KeepLayerAnc M B A) × TwoBankSpace B M P d_reg) :=
          WithLp.toLp 2 (fun p => if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_a φ).ofLp p.2 else 0)
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (V_seq a) φ_in - φ_i‖ ≤ ξ_sim / (T : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hξ_lay0 : 0 < ξ_sim / (T : ℝ) := div_pos hξ0 hT_pos
  have hξ_lay1 : ξ_sim / (T : ℝ) < 1 := by
    rw [div_lt_one hT_pos]
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hper : ∀ a : Fin k,
      ∃ V_a : Matrix (TaylorAnc m_sim (KeepLayerAnc M B A) × TwoBankSpace B M P d_reg)
                     (TaylorAnc m_sim (KeepLayerAnc M B A) × TwoBankSpace B M P d_reg) ℂ,
        V_a ∈ Matrix.unitaryGroup _ ℂ ∧
        ∀ (φ : EuclideanSpace ℂ (TwoBankSpace B M P d_reg)), ‖φ‖ = 1 →
          let j_a : Fin T := ⟨a.val, lt_of_lt_of_le a.isLt hkT⟩
          let U_a := unitaryEvol
            (twoBankPulseH B (P := P) (N := N) S (decide (0 < a.val)) (keepBetaRaw T u_hat j_a.castSucc))
            (keepEffTime T b_star u_hat j_a)
          let φ_in : EuclideanSpace ℂ (TaylorAnc m_sim (KeepLayerAnc M B A) × TwoBankSpace B M P d_reg) :=
            WithLp.toLp 2 (fun p => if p.1 = 0 then φ.ofLp p.2 else 0)
          let φ_i : EuclideanSpace ℂ (TaylorAnc m_sim (KeepLayerAnc M B A) × TwoBankSpace B M P d_reg) :=
            WithLp.toLp 2 (fun p => if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_a φ).ofLp p.2 else 0)
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V_a φ_in - φ_i‖ ≤ ξ_sim / (T : ℝ) := by
    intro a
    set j_a : Fin T := ⟨a.val, lt_of_lt_of_le a.isLt hkT⟩
    by_cases hact : keepActive T b_star u_hat j_a
    · have hβ_pos : 0 < keepBetaRaw T u_hat j_a.castSucc := keepBetaRaw_pos hu_pos j_a.castSucc
      have hβ_lt : keepBetaRaw T u_hat j_a.castSucc < b_star := keepActive_lt_bstar hT hb1 hact
      obtain ⟨U_pad, hpad_be, hα_ub⟩ :=
        twoBankPulseBlockEnc (P := P) hM hN hB S U_S hU_S hU_zb (decide (0 < a.val)) hβ_pos hβ_lt.le
      set β_a := keepBetaRaw T u_hat j_a.castSucc
      set α_raw : ℝ := (M : ℝ) * (4 * β_a * Real.sqrt ((4096 : ℝ) * (N : ℝ)) + β_a ^ 2)
      set α_pad : ℕ := 2 ^ Nat.clog 2 ⌈α_raw⌉₊
      have hα_pos : (0 : ℝ) < (α_pad : ℝ) := by positivity
      let H_a := twoBankPulseH B (P := P) (N := N) S (decide (0 < a.val)) β_a
      let H_sc : HermitianMat (TwoBankSpace B M P d_reg) ℂ := ((α_pad : ℝ)⁻¹) • H_a
      have hU_zb_sc : zeroBlock U_pad = H_sc.mat := by
        have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hpad_be.2)
        have hαC : ((α_pad : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
        have hmul := congrArg (fun X => (((α_pad : ℝ)⁻¹ : ℝ) : ℂ) • X) h0
        simp only [smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hαC, one_smul] at hmul
        rw [← hmul]
        dsimp only [H_sc, H_a]; rw [HermitianMat.mat_smul]
        ext x y; simp [Complex.real_smul]
      set t_a : ℝ := keepEffTime T b_star u_hat j_a
      have ht_nn : 0 ≤ t_a := by
        dsimp only [t_a, keepEffTime]; rw [ite_eq_left hact]; exact sq_nonneg _
      have ht_le1 : t_a ≤ 1 := by
        dsimp only [t_a, keepEffTime]; rw [ite_eq_left hact]
        nlinarith [hu_pos j_a, hu_le1 j_a]
      have hrt : 2 * |t_a * (α_pad : ℝ)| ≤ (r_sim : ℝ) := by
        rw [abs_of_nonneg (mul_nonneg ht_nn hα_pos.le)]
        have h1 : t_a * (α_pad : ℝ) ≤ (α_pad : ℝ) := by nlinarith
        linarith
      have hcs := clean_sim_noRef_of_ge U_pad hpad_be.1 H_sc hU_zb_sc (t_a * (α_pad : ℝ))
        hξ_lay0 hξ_lay1 hr1 hrt hm_ge
      refine ⟨cleanSimUnitary U_pad (t_a * (α_pad : ℝ)) r_sim m_sim, hcs.1, fun φ hφ => ?_⟩
      have hev : unitaryEvol H_sc (t_a * (α_pad : ℝ)) = unitaryEvol H_a t_a :=
        unitaryEvol_scale_eq H_a hα_pos.ne'
      dsimp only
      rw [← hev]
      exact hcs.2 φ hφ
    · refine ⟨1, one_mem _, fun φ _ => ?_⟩
      dsimp only
      have ht0 : keepEffTime T b_star u_hat j_a = 0 := by unfold keepEffTime; simp [hact]
      rw [ht0, unitaryEvol_zero]
      have hsub : Matrix.toEuclideanCLM (𝕜 := ℂ)
          (1 : Matrix (TaylorAnc m_sim (KeepLayerAnc M B A) × TwoBankSpace B M P d_reg) _ ℂ)
          (WithLp.toLp 2 (fun p => if p.1 = 0 then φ.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p => if p.1 = 0 then
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (TwoBankSpace B M P d_reg) _ ℂ) φ).ofLp p.2 else 0) = 0 := by
        ext ⟨w, x⟩; simp
      rw [hsub, norm_zero]
      exact hξ_lay0.le
  choose V_seq hV_u hV_err using hper
  exact ⟨V_seq, hV_u, hV_err⟩

/-- Internal non-trivial (`0 < ξ_stage < 1`) builder for `sharpRetainedStageCosted`,
    executing ONLY the 2-bank compressed POVM `cleanTwoBankSeqPOVM` (`2 * (M + P_comp)` counter qubits)
    and certified denominator-cleared Word-RAM `ramKeepPeelingUpdate`. -/
private def sharpRetainedStageCore {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
                        ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1)
    (perCallGates perCallOracles auxQubits : ℕ) :
    CostedBatchProtocol (Fin K → QubitVec n) (PeelingSigns M)
      (Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) *
       Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) :=
  let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
  let T : ℕ := keepSteps (X : ℝ)
  let h_avg : ℕ := Nat.ceil (20 * (T : ℝ) / η)
  let B_blk : ℕ := Nat.ceil (1 + 65536 * (T : ℝ))
  let b_star : ℝ := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
  let N_cnt : ℕ := keepCounterCutoff T b_star
  let P_comp : ℕ := sharpCompCutoff M T ξ_stage
  let α_max : ℝ := 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2
  let r_sim : ℕ := max 1 (Nat.ceil (2 * α_max))
  let m_sim : ℕ := max 1 (Nat.ceil (2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))))
  let K_p : ℝ := (T : ℝ) + 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage +
    42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage
  let p_extra : ℕ := max 1 (Nat.clog 2 (Nat.ceil K_p))
  let p_bits : ℕ := 8 * T + p_extra
  let w_ram : ℕ := sharpRamWordBits T p_bits N_cnt
  let L_X : ℝ := paperLog (X : ℝ)
  let L_ξ : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))
  have hbds : SharpRetainedParamBounds M X T h_avg B_blk b_star N_cnt P_comp α_max r_sim m_sim
      p_bits w_ram ξ_stage L_X L_ξ :=
    sharp_retained_stage_param_bounds hM hX256 hξ hξ1
  have hM_pos : 0 < M := by omega
  have hT1 : 1 ≤ T := by have := hbds.hT13; omega
  have hh_pos : 0 < h_avg := by have := hbds.hh1; omega
  have hB_pos : 0 < B_blk := by have := hbds.hB1; omega
  have hN_pos : 0 < N_cnt := by have := hbds.hN1; omega
  haveI : NeZero M := ⟨by omega⟩
  haveI : NeZero h_avg := ⟨by omega⟩
  haveI : NeZero B_blk := ⟨by omega⟩
  let acc := stageAccTable z p_mid Δ k σ
  let R : Fin M → HermitianMat (Fin K → QubitVec n) ℂ :=
    fun i => (1 / 2 : ℝ) • compiledEffect (b := 0) V hV acc i
  let Rbar : Fin M → HermitianMat (Fin h_avg → Fin K → QubitVec n) ℂ := fun i => avgRegisterOp h_avg (R i)
  let hBE_reg := avgRegisterEffectBlockEnc hh_pos V hV acc (stageAccTable_le_one z p_mid Δ k σ)
  let U_S := Classical.choose hBE_reg
  have hUS_spec : ∀ i, IsBlockEncoding (U_S i) (Rbar i).mat 1 0 := fun i => by
    have h1 := (Classical.choose_spec (Classical.choose_spec hBE_reg)).1 i
    have heq : Rbar i = (1 / 2 : ℝ) • avgRegisterOp h_avg (compiledEffect (b := 0) V hV acc i) :=
      avgRegisterOp_smul (1 / 2 : ℝ) _
    rwa [heq]
  have hUS_u : ∀ i, U_S i ∈ Matrix.unitaryGroup (AvgRegEffectAnc h_avg W_anc (Fin D) × (Fin h_avg → Fin K → QubitVec n)) ℂ :=
    fun i => (hUS_spec i).1
  have hUS_zb : ∀ i, zeroBlock (U_S i) = (Rbar i).mat := fun i => by
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp (hUS_spec i).2)
    simpa using h0.symm
  have hb1 : 1 ≤ b_star := by linarith only [hbds.hb_eq]
  have hr1 : 1 ≤ r_sim := le_max_left 1 _
  have hr_ge : 2 * α_max ≤ (r_sim : ℝ) :=
    (Nat.le_ceil (2 * α_max)).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hm_ge : 2 * Real.logb 2 (4 * (r_sim : ℝ) / ((ξ_stage / 6) / (T : ℝ))) ≤ (m_sim : ℝ) := by
    have hrew : (ξ_stage / 6) / (T : ℝ) = ξ_stage / (6 * (T : ℝ)) := by ring
    rw [hrew]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  let sp : SharpRetainedSpaceBreakdown :=
    sharpStageSpaceBreakdown n M K T h_avg B_blk m_sim auxQubits ξ_stage
  let N_calls : ℕ := 3 * T * r_sim * m_sim
  let step2Gates : ℕ :=
    N_calls * (4 * perCallGates + 4 * (n * K + 1) * B_blk * h_avg + 32 * (M + P_comp) +
      32 * (Nat.clog 2 (N_cnt + 1) + Nat.clog 2 B_blk + Nat.clog 2 h_avg +
        Nat.clog 2 (3 * M) + counterBits m_sim + Nat.clog 2 (m_sim + 2) + 1))
  let step2Oracles : ℕ := N_calls * (4 * perCallOracles)
  let step2BitOps : ℕ := T * M * p_bits
  -- Exact certified Word-RAM upper bound on `(ramKeepPeelingUpdate M w_ram ...).cost.totalOps`
  let postBitOps : ℕ := M * (112 * w_ram * w_ram + 34 * w_ram + 3 * Nat.clog 2 (max 2 M) + 6)
  let step2Qubits : ℕ := sp.totalPeakQubits
  -- Step 1: 0-copy uniform cell draw `c : Fin (2 ^ (T * p_bits))`
  CostedBatchProtocol.measure (k := 0) (Nat.zero_le _)
    (classicalZeroCopyPOVM (d := Fin K → QubitVec n) (unifFinDist (2 ^ (T * p_bits)) (Nat.two_pow_pos _)))
    0 0 (T * p_bits) 0 fun c =>
    let u_hat : Fin T → ℝ := gridVec T p_bits c
    match keepCrossing T b_star u_hat with
    | none => .halt (nextPeelingSigns σ (fun _ => 0)) 0 0
    | some j_star =>
        let hV_ex := compiledTwoBankPulses (P := P_comp) hM_pos hT1 hN_pos hB_pos Rbar U_S hUS_u hUS_zb
          hb1 u_hat (fun j => gridMid_pos p_bits _) (fun j => (gridMid_lt_one p_bits _).le)
          (by linarith only [hξ] : 0 < ξ_stage / 6) (by linarith only [hξ1] : ξ_stage / 6 < 1)
          hr1 hr_ge hm_ge (j_star.val + 1) j_star.isLt
        let V_seq := Classical.choose hV_ex
        let hV_seq := (Classical.choose_spec hV_ex).1
        let Λ_2bank : POVM (Fin M → Fin (N_cnt + 1)) (Fin (B_blk * h_avg) → Fin K → QubitVec n) :=
          pullbackPOVM_equiv (sharpDomEquiv B_blk h_avg (Fin K → QubitVec n))
            (ancillaUnitaryPullbackPOVM
              (1 : Matrix ((Fin B_blk → Fin h_avg → Fin K → QubitVec n) × BankBits M P_comp) _ ℂ)
              (one_mem _) (zeroBankKet M P_comp)
              (cleanTwoBankSeqPOVM (zeroBankKet M P_comp) (j_star.val + 1) V_seq hV_seq
                (compBankReadoutPOVM (d_X := Fin B_blk → Fin h_avg → Fin K → QubitVec n) M P_comp N_cnt)))
        haveI : Nonempty (Fin M → Fin (N_cnt + 1)) := ⟨fun _ => ⟨0, Nat.succ_pos N_cnt⟩⟩
        let β_num_w : BitWord w_ram :=
          natToWord w_ram (keepBetaNum T p_bits (gridTupleEquiv T p_bits c) (j_star.val + 1) j_star.isLt)
        let β_den_w : BitWord w_ram :=
          natToWord w_ram (keepBetaDen T p_bits (j_star.val + 1))
        CostedBatchProtocol.singleStep (k := B_blk * h_avg) le_rfl Λ_2bank
          step2Gates step2Oracles step2BitOps postBitOps step2Qubits
          (fun m => (ramKeepPeelingUpdate M w_ram σ β_num_w β_den_w
            (fun i => natToWord w_ram (m i).val)).val)

/-- **Sharp 2-Bank Unseeded Retained-Batch Stage Protocol (`Item 08`):**
    Uses ONLY two compressed `(M + P_comp)`-bit run-length counter banks (`BankBits M P_comp`),
    executes sequential clean-simulated 2-bank discard-retire-reset channels (`cleanTwoBankSeqPOVM`),
    updates signs via certified denominator-cleared Word-RAM (`ramKeepPeelingUpdate`), and explicitly
    separates `dataQubits` from `extraAuxQubits = O(auxQubits + M + log(M X / ξ_stage))`. -/
def sharpRetainedStageCosted {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
                        ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ) :
    CostedBatchProtocol (Fin K → QubitVec n) (PeelingSigns M)
      (Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) *
       Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) :=
  if hξ1 : 1 ≤ ξ_stage then
    .halt σ 0 0
  else
    sharpRetainedStageCore hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ (lt_of_not_ge hξ1)
      perCallGates perCallOracles auxQubits

/-- Explicit space breakdown attached to `sharpRetainedStageCosted` (matching `0` on the trivial `1 ≤ ξ_stage` branch). -/
def sharpRetainedStageSpaceOf (n M K X auxQubits : ℕ) (ξ_stage : ℝ) : SharpRetainedSpaceBreakdown :=
  if _hξ1 : 1 ≤ ξ_stage then
    ⟨0, 0, 0⟩
  else
    let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
    let T : ℕ := keepSteps (X : ℝ)
    let h_avg : ℕ := Nat.ceil (20 * (T : ℝ) / η)
    let B_blk : ℕ := Nat.ceil (1 + 65536 * (T : ℝ))
    let b_star : ℝ := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
    let N_cnt : ℕ := keepCounterCutoff T b_star
    let α_max : ℝ := 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2
    let r_sim : ℕ := max 1 (Nat.ceil (2 * α_max))
    let m_sim : ℕ := max 1 (Nat.ceil (2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))))
    sharpStageSpaceBreakdown n M K T h_avg B_blk m_sim auxQubits ξ_stage

theorem sharpRetainedStageCosted_copies_real_le {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
                        ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ) :
    ∀ τ : (sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits).Transcript,
      (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        (1 + 20 * (keepStepsSpec (X : ℝ) : ℝ) / (1 / 128 : ℝ)) *
        (2 + 65536 * (keepStepsSpec (X : ℝ) : ℝ)) := by
  have h128 : (1 / (64 * ((2 : ℕ) : ℝ)) : ℝ) = (1 / 128 : ℝ) := by norm_num
  have hh : (Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) ≤
      1 + 20 * (keepSteps (X : ℝ) : ℝ) / (1 / 128 : ℝ) := by
    rw [h128]
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 20 * (keepSteps (X : ℝ) : ℝ) / (1 / 128 : ℝ))]
  have hB' : (Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) : ℝ) ≤
      2 + 65536 * (keepSteps (X : ℝ) : ℝ) := by
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 + 65536 * (keepSteps (X : ℝ) : ℝ))]
  have hprod : ((Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) *
        Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℕ) : ℝ) ≤
      (1 + 20 * (keepStepsSpec (X : ℝ) : ℝ) / (1 / 128 : ℝ)) *
      (2 + 65536 * (keepStepsSpec (X : ℝ) : ℝ)) := by
    rw [Nat.cast_mul, mul_comm]
    exact mul_le_mul hh hB' (Nat.cast_nonneg _) (by positivity)
  by_cases hξ1 : 1 ≤ ξ_stage
  · have hdef : sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits = .halt σ 0 0 := by
      unfold sharpRetainedStageCosted; exact dite_eq_left hξ1
    generalize sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits = P at hdef ⊢
    subst hdef; intro τ; rcases τ with ⟨⟩; change ((0 : ℕ) : ℝ) ≤ _; rw [Nat.cast_zero]; positivity
  · have hξ_lt1 : ξ_stage < 1 := lt_of_not_ge hξ1
    have hdef : sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits =
        sharpRetainedStageCore hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
          perCallGates perCallOracles auxQubits := by
      unfold sharpRetainedStageCosted; exact dite_eq_right hξ1
    generalize sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits = P at hdef ⊢
    subst hdef; intro τ
    have hle : ∀ τ' : (sharpRetainedStageCore hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
        hξ_lt1 perCallGates perCallOracles auxQubits).Transcript,
        CostedBatchProtocol.transcriptCopies τ' ≤
          Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) *
          Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) := by
      unfold sharpRetainedStageCore; dsimp only; intro τ'
      refine (measure_transcriptCopies_le (C := Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) *
          Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))))
        _ _ _ _ _ _ _ (fun c τ₂ => ?_) τ').trans (by omega)
      generalize keepCrossing (keepSteps (X : ℝ)) _ _ = opt at τ₂
      cases opt with
      | none => rcases τ₂ with ⟨⟩; exact Nat.zero_le _
      | some j_star => exact le_of_eq (singleStep_transcriptCopies _ _ _ _ _ _ _ _ τ₂)
    exact (Nat.cast_le.mpr (hle τ)).trans hprod

/-- Exact helper equating the output law of `keepSeedStageProto` at seed `u` to the crossing expression. -/
private lemma sharp_keepSeedStageProto_law_eq {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (h B T N : ℕ) (R : Fin M → HermitianMat d ℂ) (b_star : ℝ)
    (σ : PeelingSigns M) (ω : MState d) (u : Fin T → ℝ) :
    let Rbar : Fin M → HermitianMat (Fin h → d) ℂ := fun i => avgRegisterOp h (R i)
    let ρ_init : MState (KeepSpace B M T N (Fin h → d)) :=
      (productMState (productMState ω h) B) ⊗ᴹ MState.pure (keepCounterKet0 T M N)
    let ρ_final : MState (KeepSpace B M T N (Fin h → d)) :=
      mstateConj (keepPrefixUnitary B Rbar (N := N) b_star u T le_rfl)
        (keepPrefixUnitary_unitary B Rbar (N := N) b_star u T le_rfl) ρ_init
    AdaptiveBatchProtocol.protocolLaw (keepSeedStageProto h B T N R b_star σ u) ω =
      match keepCrossing T b_star u with
      | some j_star =>
          probMap (fun m => nextPeelingSigns σ (keepEstVal (keepBetaRaw T u j_star.succ) m 0))
            ((keepCountPOVM (B := B) (d_reg := Fin h → d) j_star).measure ρ_final)
      | none => ProbDistribution.constant (nextPeelingSigns σ (fun _ => 0)) := by
  intro Rbar ρ_init ρ_final
  ext σ'
  have hpt : (AdaptiveBatchProtocol.protocolLaw (keepSeedStageProto h B T N R b_star σ u) ω σ' : ℝ) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw (keepSeedProto h B T N R b_star u)
          (AdaptiveBatchProtocol.iidSupply ω))
        (fun tr => if nextPeelingSigns σ (AdaptiveBatchProtocol.transcriptOut tr) = σ' then (1 : ℝ) else 0) := by
    have h1 : (AdaptiveBatchProtocol.protocolLaw (keepSeedStageProto h B T N R b_star σ u) ω σ' : ℝ) =
        probExpect (AdaptiveBatchProtocol.transcriptLaw (keepSeedStageProto h B T N R b_star σ u)
            (AdaptiveBatchProtocol.iidSupply ω))
          (fun tr => if AdaptiveBatchProtocol.transcriptOut tr = σ' then (1 : ℝ) else 0) := by
      unfold AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw probMap probExpect
      change ∑ tr ∈ Finset.univ.filter (fun tr => AdaptiveBatchProtocol.transcriptOut tr = σ'),
        (AdaptiveBatchProtocol.transcriptLaw _ _ tr : ℝ) = _
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun _ _ => by split_ifs with h <;> simp [h]
    rw [h1]
    exact probExpect_transcriptLaw_protoMapOut (nextPeelingSigns σ)
      (keepSeedProto h B T N R b_star u) (AdaptiveBatchProtocol.iidSupply ω)
      (fun s => if s = σ' then (1 : ℝ) else 0)
  rw [hpt, keepSeedProto_exp_eq (f := fun v => if nextPeelingSigns σ v = σ' then (1 : ℝ) else 0)]
  dsimp only [Rbar, ρ_init, ρ_final]
  cases keepCrossing T b_star u with
  | none =>
      by_cases hEq : nextPeelingSigns σ (fun _ => 0) = σ' <;> simp [hEq, ProbDistribution.constant]
  | some j_star =>
      rw [probMap_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp

/-- Helper: `avgBox T badSum ≤ ξ_stage / 3` for the crossing & threshold bands. -/
private lemma sharp_stage_badSum_avg_le {T N_cnt : ℕ} {b_star Δ_β ξ_stage : ℝ}
    (hb_eq : b_star = 32768) (hΔ_nn : 0 ≤ Δ_β) (hΔ_le1 : Δ_β ≤ 1)
    (hΔ_bd : (T : ℝ) * (((1 + N_cnt : ℕ) : ℝ) * (Δ_β / 64)) ≤ ξ_stage / 3) :
    avgBox T (fun u =>
      ∑ j : Fin T,
        ((if |keepBetaRaw T u j.succ - b_star| ≤ Δ_β then (1 : ℝ) else 0) +
         ∑ m : Fin N_cnt,
           (if |keepBetaRaw T u j.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0))) ≤
      ξ_stage / 3 := by
  have hbox_band : ∀ (j : Fin T) (τ : ℝ),
      BoxInt T (fun u => if |keepBetaRaw T u j.succ - τ| ≤ Δ_β then (1 : ℝ) else 0) := fun j τ => by
    have hm_beta : Measurable (fun u : Fin T → ℝ => keepBetaRaw T u j.succ) := by
      unfold keepBetaRaw
      exact measurable_const.mul (Finset.measurable_prod _ fun a _ =>
        measurable_const.mul ((measurable_pi_apply _).pow_const 2))
    exact boxInt_of_measurable_bounded
      (Measurable.ite (measurableSet_le ((hm_beta.sub measurable_const).norm) measurable_const)
        measurable_const measurable_const)
      zero_le_one fun u _ => by split_ifs <;> simp
  rw [avgBox_finset_sum Finset.univ _ fun j _ =>
    boxInt_add (hbox_band j b_star) (boxInt_finset_sum Finset.univ _ fun m _ => hbox_band j _)]
  have hper_j : ∀ j : Fin T,
      avgBox T (fun u =>
        (if |keepBetaRaw T u j.succ - b_star| ≤ Δ_β then (1 : ℝ) else 0) +
        ∑ m : Fin N_cnt,
          if |keepBetaRaw T u j.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0) ≤
      ((1 + N_cnt : ℕ) : ℝ) * (Δ_β / 64) := by
    intro j
    rw [avgBox_add (hbox_band j b_star) (boxInt_finset_sum Finset.univ _ fun m _ => hbox_band j _),
      avgBox_finset_sum Finset.univ _ fun m _ => hbox_band j _]
    have hb_term : avgBox T (fun u => if |keepBetaRaw T u j.succ - b_star| ≤ Δ_β then (1 : ℝ) else 0) ≤
        Δ_β / 64 := by
      have h1 := avgBox_keepBetaRaw_band_le j (τ := b_star) (by linarith) hΔ_nn (by linarith)
      exact h1.trans (by rw [hb_eq]; linarith)
    have hm_term : ∀ m : Fin N_cnt,
        avgBox T (fun u => if |keepBetaRaw T u j.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0) ≤
        Δ_β / 64 := by
      intro m
      have hsqrt1 : 1 ≤ Real.sqrt ((m.val + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos m.val)
      have hτ256 : 256 ≤ 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ) := by linarith
      have h1 := avgBox_keepBetaRaw_band_le j (τ := 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ))
        (by linarith) hΔ_nn (by linarith)
      have h2 : 4 * Δ_β / (256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)) ≤ Δ_β / 64 := by
        rw [div_le_div_iff₀ (by linarith only [hτ256]) (by norm_num)]; nlinarith only [hΔ_nn, hτ256]
      exact h1.trans h2
    calc _ ≤ Δ_β / 64 + ∑ _m : Fin N_cnt, (Δ_β / 64) :=
          add_le_add hb_term (Finset.sum_le_sum fun m _ => hm_term m)
      _ = ((1 + N_cnt : ℕ) : ℝ) * (Δ_β / 64) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]; ring
  calc ∑ j : Fin T, _ ≤ ∑ _j : Fin T, (((1 + N_cnt : ℕ) : ℝ) * (Δ_β / 64)) :=
        Finset.sum_le_sum fun j _ => hper_j j
    _ = (T : ℝ) * (((1 + N_cnt : ℕ) : ℝ) * (Δ_β / 64)) := by simp
    _ ≤ ξ_stage / 3 := hΔ_bd

/-- Helper: per-cell clean 2-bank simulation + multi-pulse compression + exact Word-RAM TV bound (`≤ ξ_stage / 3`). -/
private lemma sharp_stage_cell_sim_tv_le {M T N_cnt P_comp B_blk p_bits w_ram r_sim m_sim : ℕ}
    {A d_reg : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d_reg] [DecidableEq d_reg] [NeZero M] [NeZero B_blk]
    (hM_pos : 0 < M) (hT1 : 1 ≤ T) (hN_pos : 0 < N_cnt) (hB_pos : 0 < B_blk) (hP_pos : 0 < P_comp)
    (Rbar : Fin M → HermitianMat d_reg ℂ) (hRbar_bounds : ∀ i, 0 ≤ Rbar i ∧ Rbar i ≤ 1)
    (U_S : Fin M → Matrix (A × d_reg) (A × d_reg) ℂ)
    (hUS_u : ∀ i, U_S i ∈ Matrix.unitaryGroup (A × d_reg) ℂ)
    (hUS_zb : ∀ i, zeroBlock (U_S i) = (Rbar i).mat)
    {b_star ξ_stage : ℝ} (hb1 : 1 ≤ b_star) (hξ : 0 < ξ_stage) (hξ_lt1 : ξ_stage < 1)
    (hr1 : 1 ≤ r_sim)
    (hr_ge : 2 * (2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2) ≤ (r_sim : ℝ))
    (hm_ge : 2 * Real.logb 2 (4 * (r_sim : ℝ) / ((ξ_stage / 6) / (T : ℝ))) ≤ (m_sim : ℝ))
    (hP_ge : (64 * 4096 : ℝ) * b_star ^ 2 * (M : ℝ) ≤ (P_comp : ℝ))
    (hP_err : (T : ℝ) * (1 + 2 * b_star * Real.sqrt (4096 * (P_comp : ℝ) * (M : ℝ))) *
      (2 : ℝ) ^ (-(P_comp : ℤ)) ≤ ξ_stage / 6)
    (hw17 : 17 ≤ w_ram) (hN_lt_pow : N_cnt < 2 ^ w_ram)
    (hbeta_le_w : 12 * T + 2 * T * (p_bits + 1) + 1 ≤ w_ram)
    (σ : PeelingSigns M) (ρ_data : MState (Fin B_blk → d_reg))
    (c : Fin (2 ^ (T * p_bits))) (j_star : Fin T)
    (hcr : keepCrossing T b_star (gridVec T p_bits c) = some j_star) :
    let hV_ex := compiledTwoBankPulses (P := P_comp) hM_pos hT1 hN_pos hB_pos Rbar U_S hUS_u hUS_zb
      hb1 (gridVec T p_bits c) (fun j => gridMid_pos p_bits _) (fun j => (gridMid_lt_one p_bits _).le)
      (by linarith only [hξ] : 0 < ξ_stage / 6) (by linarith only [hξ_lt1] : ξ_stage / 6 < 1)
      hr1 hr_ge hm_ge (j_star.val + 1) j_star.isLt
    let V_seq := Classical.choose hV_ex
    let hV_seq := (Classical.choose_spec hV_ex).1
    let β_num_w : BitWord w_ram :=
      natToWord w_ram (keepBetaNum T p_bits (gridTupleEquiv T p_bits c) (j_star.val + 1) j_star.isLt)
    let β_den_w : BitWord w_ram := natToWord w_ram (keepBetaDen T p_bits (j_star.val + 1))
    tvDist
      (probMap
        (fun m => (ramKeepPeelingUpdate M w_ram σ β_num_w β_den_w (fun i => natToWord w_ram (m i).val)).val)
        ((cleanTwoBankSeqPOVM (zeroBankKet M P_comp) (j_star.val + 1) V_seq hV_seq
          (compBankReadoutPOVM (d_X := Fin B_blk → d_reg) M P_comp N_cnt)).measure
          (ρ_data ⊗ᴹ MState.pure (zeroBankKet M P_comp))))
      (probMap (fun m => nextPeelingSigns σ (keepEstVal (keepBetaRaw T (gridVec T p_bits c) j_star.succ) m 0))
        ((keepCountPOVM (B := B_blk) (d_reg := d_reg) j_star).measure
          (mstateConj (keepPrefixUnitary B_blk Rbar (N := N_cnt) b_star (gridVec T p_bits c) T le_rfl)
            (keepPrefixUnitary_unitary B_blk Rbar (N := N_cnt) b_star (gridVec T p_bits c) T le_rfl)
            (ρ_data ⊗ᴹ MState.pure (keepCounterKet0 T M N_cnt))))) ≤ ξ_stage / 3 := by
  intro hV_ex V_seq hV_seq β_num_w β_den_w
  have hram_eq :
      (fun m : Fin M → Fin (N_cnt + 1) =>
        (ramKeepPeelingUpdate M w_ram σ β_num_w β_den_w (fun i => natToWord w_ram (m i).val)).val) =
      (fun m : Fin M → Fin (N_cnt + 1) =>
        nextPeelingSigns σ (keepEstVal (keepBetaRaw T (gridVec T p_bits c) j_star.succ) m 0)) := by
    funext m
    have hdiv := keepBetaRaw_gridVec_eq_div T p_bits c (j_star.val + 1) j_star.isLt
    have hnum_lt : keepBetaNum T p_bits (gridTupleEquiv T p_bits c) (j_star.val + 1) j_star.isLt < 2 ^ w_ram :=
      lt_of_lt_of_le (keepBetaNum_lt_pow T p_bits _ (j_star.val + 1) j_star.isLt)
        (Nat.pow_le_pow_right (by norm_num) hbeta_le_w)
    have hden_lt : keepBetaDen T p_bits (j_star.val + 1) < 2 ^ w_ram :=
      lt_of_lt_of_le (keepBetaDen_lt_pow T p_bits (j_star.val + 1) j_star.isLt)
        (Nat.pow_le_pow_right (by norm_num) hbeta_le_w)
    rw [ramKeepPeelingUpdate_eq_nextPeelingSigns σ
      (keepBetaNum_pos T p_bits _ (j_star.val + 1) j_star.isLt)
      (keepBetaDen_pos T p_bits (j_star.val + 1))
      hw17 hnum_lt hden_lt hN_lt_pow m, ← hdiv]; rfl
  rw [hram_eq]
  refine (tvDist_probMap_le _ _ _).trans ?_
  have hV_spec := Classical.choose_spec hV_ex
  let β_seq : ℕ → ℝ := fun a =>
    if ha : a < T then keepBetaRaw T (gridVec T p_bits c) (⟨a, ha⟩ : Fin T).castSucc else 0
  let t_seq : ℕ → ℝ := fun a =>
    if ha : a < T then keepEffTime T b_star (gridVec T p_bits c) ⟨a, ha⟩ else 0
  let U_seq : Fin (j_star.val + 1) →
      Matrix (TwoBankSpace B_blk M P_comp d_reg) (TwoBankSpace B_blk M P_comp d_reg) ℂ := fun a =>
    unitaryEvol (twoBankPulseH B_blk (P := P_comp) (N := N_cnt) Rbar (decide (0 < a.val)) (β_seq a.val))
      (t_seq a.val)
  let Λ_ro := compBankReadoutPOVM (d_X := Fin B_blk → d_reg) M P_comp N_cnt
  have htri_2b := tvDist_triangle
    ((cleanTwoBankSeqPOVM (zeroBankKet M P_comp) (j_star.val + 1) V_seq hV_seq Λ_ro).measure
      (ρ_data ⊗ᴹ MState.pure (zeroBankKet M P_comp)))
    ((idealTwoBankSeqPOVM (zeroBankKet M P_comp) (j_star.val + 1) U_seq (fun _ => unitaryEvol_unitary _ _) Λ_ro).measure
      (ρ_data ⊗ᴹ MState.pure (zeroBankKet M P_comp)))
    ((keepCountPOVM (B := B_blk) (d_reg := d_reg) j_star).measure
      (mstateConj (keepPrefixUnitary B_blk Rbar (N := N_cnt) b_star (gridVec T p_bits c) T le_rfl)
        (keepPrefixUnitary_unitary B_blk Rbar (N := N_cnt) b_star (gridVec T p_bits c) T le_rfl)
        (ρ_data ⊗ᴹ MState.pure (keepCounterKet0 T M N_cnt))))
  have hclean_tv :
      tvDist
        ((cleanTwoBankSeqPOVM (zeroBankKet M P_comp) (j_star.val + 1) V_seq hV_seq Λ_ro).measure
          (ρ_data ⊗ᴹ MState.pure (zeroBankKet M P_comp)))
        ((idealTwoBankSeqPOVM (zeroBankKet M P_comp) (j_star.val + 1) U_seq (fun _ => unitaryEvol_unitary _ _) Λ_ro).measure
          (ρ_data ⊗ᴹ MState.pure (zeroBankKet M P_comp))) ≤ ξ_stage / 6 := by
    have hseq := cleanTwoBankSeq_tvDist_le (zeroBankKet M P_comp) (j_star.val + 1)
      V_seq hV_seq U_seq (fun _ => unitaryEvol_unitary _ _)
      (fun _ => (ξ_stage / 6) / (T : ℝ)) (fun _ => by positivity)
      (fun a φ hφ => by
        have haT : a.val < T := lt_of_lt_of_le a.isLt j_star.isLt
        have hβa : β_seq a.val = keepBetaRaw T (gridVec T p_bits c) (⟨a.val, haT⟩ : Fin T).castSucc :=
          dite_eq_left haT
        have hta : t_seq a.val = keepEffTime T b_star (gridVec T p_bits c) ⟨a.val, haT⟩ :=
          dite_eq_left haT
        have hU_eq : U_seq a = unitaryEvol
            (twoBankPulseH B_blk (P := P_comp) (N := N_cnt) Rbar (decide (0 < a.val))
              (keepBetaRaw T (gridVec T p_bits c) (⟨a.val, haT⟩ : Fin T).castSucc))
            (keepEffTime T b_star (gridVec T p_bits c) ⟨a.val, haT⟩) := by
          dsimp only [U_seq]; rw [hβa, hta]
        simpa only [hU_eq] using hV_spec.2 a φ hφ)
      Λ_ro (ρ_data ⊗ᴹ MState.pure (zeroBankKet M P_comp))
    refine hseq.trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hleT : ((j_star.val + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast j_star.isLt
    calc ((j_star.val + 1 : ℕ) : ℝ) * ((ξ_stage / 6) / (T : ℝ))
        ≤ (T : ℝ) * ((ξ_stage / 6) / (T : ℝ)) := mul_le_mul_of_nonneg_right hleT (by positivity)
      _ = ξ_stage / 6 := mul_div_cancel₀ _ hT_pos.ne'
  have hcomp_tv :
      tvDist
        ((idealTwoBankSeqPOVM (zeroBankKet M P_comp) (j_star.val + 1) U_seq (fun _ => unitaryEvol_unitary _ _) Λ_ro).measure
          (ρ_data ⊗ᴹ MState.pure (zeroBankKet M P_comp)))
        ((keepCountPOVM (B := B_blk) (d_reg := d_reg) j_star).measure
          (mstateConj (keepPrefixUnitary B_blk Rbar (N := N_cnt) b_star (gridVec T p_bits c) T le_rfl)
            (keepPrefixUnitary_unitary B_blk Rbar (N := N_cnt) b_star (gridVec T p_bits c) T le_rfl)
            (ρ_data ⊗ᴹ MState.pure (keepCounterKet0 T M N_cnt)))) ≤ ξ_stage / 6 := by
    rw [idealTwoBankSeqPOVM_measure,
      idealTwoBankSeqState_measure_eq_twoBankRun_punit B_blk Rbar β_seq t_seq ρ_data (j_star.val + 1),
      ← uncompressedTLayer_punit_measure_eq_keepPrefix B_blk Rbar b_star (gridVec T p_bits c) hcr ρ_data]
    have hsched : ∀ a < j_star.val + 1,
        0 ≤ β_seq a ∧ β_seq a ≤ b_star ∧ 0 ≤ t_seq a ∧ t_seq a ≤ 1 := by
      intro a ha
      have haT : a < T := lt_of_lt_of_le ha j_star.isLt
      have hβa : β_seq a = keepBetaRaw T (gridVec T p_bits c) (⟨a, haT⟩ : Fin T).castSucc :=
        dite_eq_left haT
      have hta : t_seq a = keepEffTime T b_star (gridVec T p_bits c) ⟨a, haT⟩ :=
        dite_eq_left haT
      have hact_jstar : keepActive T b_star (gridVec T p_bits c) j_star :=
        (keepCrossing_eq_some_iff.mp hcr).1
      have hact_a : keepActive T b_star (gridVec T p_bits c) ⟨a, haT⟩ := fun l hl =>
        hact_jstar l (lt_of_lt_of_le hl (by dsimp only; omega))
      rw [hβa, hta]
      refine ⟨(keepBetaRaw_pos (fun j => gridMid_pos p_bits _) _).le,
        (keepActive_lt_bstar hT1 hb1 hact_a).le, ?_, ?_⟩
      · unfold keepEffTime; rw [ite_eq_left hact_a]; exact sq_nonneg _
      · unfold keepEffTime; rw [ite_eq_left hact_a]
        have hgv0 : 0 < gridVec T p_bits c ⟨a, haT⟩ := gridMid_pos p_bits _
        have hgv1 : gridVec T p_bits c ⟨a, haT⟩ < 1 := gridMid_lt_one p_bits _
        nlinarith only [hgv0, hgv1]
    have h2b := twoBank_vs_uncompressed_tvDist_le B_blk (T := T) (N := N_cnt) (P := P_comp) (ref := PUnit)
      hB_pos hP_pos Rbar hRbar_bounds (by linarith only [hb1]) hP_ge
      β_seq t_seq (ρ_data ⊗ᴹ MState.pure (Ket.basis PUnit.unit))
      (j_star.val + 1) (Nat.succ_pos _) j_star.isLt hsched
    have hj_eq : (⟨(j_star.val + 1) - 1, by omega⟩ : Fin T) = j_star := Fin.ext (by dsimp only; omega)
    rw [hj_eq] at h2b
    exact h2b.trans hP_err
  linarith only [htri_2b, hclean_tv, hcomp_tv]

/-- Helper: per-cell compiled 2-bank + certified Word-RAM distribution for `sharpRetainedStageCore`. -/
private def sharpStageCellLaw {M T N_cnt P_comp B_blk p_bits w_ram r_sim m_sim : ℕ}
    {A d_reg : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d_reg] [DecidableEq d_reg] [NeZero M] [NeZero B_blk]
    (hM_pos : 0 < M) (hT1 : 1 ≤ T) (hN_pos : 0 < N_cnt) (hB_pos : 0 < B_blk)
    (Rbar : Fin M → HermitianMat d_reg ℂ)
    (U_S : Fin M → Matrix (A × d_reg) (A × d_reg) ℂ)
    (hUS_u : ∀ i, U_S i ∈ Matrix.unitaryGroup (A × d_reg) ℂ)
    (hUS_zb : ∀ i, zeroBlock (U_S i) = (Rbar i).mat)
    {b_star ξ_stage : ℝ} (hb1 : 1 ≤ b_star) (hξ : 0 < ξ_stage) (hξ_lt1 : ξ_stage < 1)
    (hr1 : 1 ≤ r_sim)
    (hr_ge : 2 * (2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2) ≤ (r_sim : ℝ))
    (hm_ge : 2 * Real.logb 2 (4 * (r_sim : ℝ) / ((ξ_stage / 6) / (T : ℝ))) ≤ (m_sim : ℝ))
    (σ : PeelingSigns M) (ρ_data : MState (Fin B_blk → d_reg))
    (c : Fin (2 ^ (T * p_bits))) : ProbDistribution (PeelingSigns M) :=
  let u_hat : Fin T → ℝ := gridVec T p_bits c
  match keepCrossing T b_star u_hat with
  | none => ProbDistribution.constant (nextPeelingSigns σ (fun _ => 0))
  | some j_star =>
      let hV_ex := compiledTwoBankPulses (P := P_comp) hM_pos hT1 hN_pos hB_pos Rbar U_S hUS_u hUS_zb
        hb1 u_hat (fun j => gridMid_pos p_bits _) (fun j => (gridMid_lt_one p_bits _).le)
        (by linarith only [hξ] : 0 < ξ_stage / 6) (by linarith only [hξ_lt1] : ξ_stage / 6 < 1)
        hr1 hr_ge hm_ge (j_star.val + 1) j_star.isLt
      let V_seq := Classical.choose hV_ex
      let hV_seq := (Classical.choose_spec hV_ex).1
      let β_num_w : BitWord w_ram :=
        natToWord w_ram (keepBetaNum T p_bits (gridTupleEquiv T p_bits c) (j_star.val + 1) j_star.isLt)
      let β_den_w : BitWord w_ram :=
        natToWord w_ram (keepBetaDen T p_bits (j_star.val + 1))
      probMap
        (fun m => (ramKeepPeelingUpdate M w_ram σ β_num_w β_den_w
          (fun i => natToWord w_ram (m i).val)).val)
        ((cleanTwoBankSeqPOVM (zeroBankKet M P_comp) (j_star.val + 1) V_seq hV_seq
          (compBankReadoutPOVM (d_X := Fin B_blk → d_reg) M P_comp N_cnt)).measure
          (ρ_data ⊗ᴹ MState.pure (zeroBankKet M P_comp)))

/-- Helper: exact `avgBox T` representation of `sharpRetainedStageCore.protocolLaw`. -/
private lemma sharp_stage_core_law_eq {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
                        ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (hξ_lt1 : ξ_stage < 1)
    (perCallGates perCallOracles auxQubits : ℕ)
    (ω : MState (Fin K → QubitVec n)) :
    let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
    let T := keepSteps (X : ℝ)
    let h_avg := Nat.ceil (20 * (T : ℝ) / η)
    let B_blk := Nat.ceil (1 + 65536 * (T : ℝ))
    let b_star := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
    let N_cnt := keepCounterCutoff T b_star
    let P_comp := sharpCompCutoff M T ξ_stage
    let α_max : ℝ := 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2
    let r_sim : ℕ := max 1 (Nat.ceil (2 * α_max))
    let m_sim : ℕ := max 1 (Nat.ceil (2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))))
    let K_p : ℝ := (T : ℝ) + 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage +
      42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage
    let p_extra : ℕ := max 1 (Nat.clog 2 (Nat.ceil K_p))
    let p_bits : ℕ := 8 * T + p_extra
    let w_ram : ℕ := sharpRamWordBits T p_bits N_cnt
    let L_X : ℝ := paperLog (X : ℝ)
    let L_ξ : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))
    let hbds : SharpRetainedParamBounds M X T h_avg B_blk b_star N_cnt P_comp α_max r_sim m_sim
        p_bits w_ram ξ_stage L_X L_ξ :=
      sharp_retained_stage_param_bounds hM hX256 hξ hξ_lt1
    haveI : NeZero M := ⟨by omega⟩
    haveI : NeZero h_avg := ⟨by have := hbds.hh1; omega⟩
    haveI : NeZero B_blk := ⟨by have := hbds.hB1; omega⟩
    let acc := stageAccTable z p_mid Δ k σ
    let R := fun i => (1 / 2 : ℝ) • compiledEffect (b := 0) V hV acc i
    let Rbar : Fin M → HermitianMat (Fin h_avg → Fin K → QubitVec n) ℂ := fun i => avgRegisterOp h_avg (R i)
    let hBE_reg := avgRegisterEffectBlockEnc (by have := hbds.hh1; omega : 0 < h_avg)
      V hV acc (stageAccTable_le_one z p_mid Δ k σ)
    let U_S := Classical.choose hBE_reg
    ∀ (hUS_u : ∀ i, U_S i ∈ Matrix.unitaryGroup (AvgRegEffectAnc h_avg W_anc (Fin D) × (Fin h_avg → Fin K → QubitVec n)) ℂ)
      (hUS_zb : ∀ i, zeroBlock (U_S i) = (Rbar i).mat)
      (σ' : PeelingSigns M),
      ((sharpRetainedStageCore hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
          perCallGates perCallOracles auxQubits).protocolLaw ω σ' : ℝ) =
      avgBox T (fun u =>
        (sharpStageCellLaw (P_comp := P_comp) (w_ram := w_ram) (r_sim := r_sim) (m_sim := m_sim)
          (by omega) (by have := hbds.hT13; omega) (by have := hbds.hN1; omega) (by have := hbds.hB1; omega)
          Rbar U_S hUS_u hUS_zb (by linarith only [hbds.hb_eq]) hξ hξ_lt1 (le_max_left 1 _)
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))
          (by rw [show (ξ_stage / 6) / (T : ℝ) = ξ_stage / (6 * (T : ℝ)) by ring]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))
          σ (productMState (productMState ω h_avg) B_blk)
          ((gridTupleEquiv T p_bits).symm (gridSnapVec T p_bits u)) σ' : ℝ)) := by
  intro η T h_avg B_blk b_star N_cnt P_comp α_max r_sim m_sim K_p p_extra p_bits w_ram L_X L_ξ
    hbds acc R Rbar hBE_reg U_S hUS_u hUS_zb σ'
  have : NeZero M := ⟨by omega⟩
  have : NeZero h_avg := ⟨by have := hbds.hh1; omega⟩
  have : NeZero B_blk := ⟨by have := hbds.hB1; omega⟩
  have hM_pos : 0 < M := by omega
  have hT1 : 1 ≤ T := by have := hbds.hT13; omega
  have hB_pos : 0 < B_blk := by have := hbds.hB1; omega
  have hN_pos : 0 < N_cnt := by have := hbds.hN1; omega
  have hb1 : 1 ≤ b_star := by linarith only [hbds.hb_eq]
  have hr1 : 1 ≤ r_sim := le_max_left 1 _
  have hr_ge : 2 * α_max ≤ (r_sim : ℝ) :=
    (Nat.le_ceil (2 * α_max)).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hm_ge : 2 * Real.logb 2 (4 * (r_sim : ℝ) / ((ξ_stage / 6) / (T : ℝ))) ≤ (m_sim : ℝ) := by
    have hrew : (ξ_stage / 6) / (T : ℝ) = ξ_stage / (6 * (T : ℝ)) := by ring
    rw [hrew]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  let Q_cell := sharpStageCellLaw (P_comp := P_comp) (p_bits := p_bits) (w_ram := w_ram)
    (r_sim := r_sim) (m_sim := m_sim)
    hM_pos hT1 hN_pos hB_pos Rbar U_S hUS_u hUS_zb hb1 hξ hξ_lt1 hr1 hr_ge hm_ge
    σ (productMState (productMState ω h_avg) B_blk)
  have h1 : ((sharpRetainedStageCore hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
        perCallGates perCallOracles auxQubits).protocolLaw ω σ' : ℝ) =
      probEvent ((sharpRetainedStageCore hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
        perCallGates perCallOracles auxQubits).transcriptLaw (AdaptiveBatchProtocol.iidSupply ω))
        (fun τ => CostedBatchProtocol.transcriptOut τ = σ') := by
    unfold CostedBatchProtocol.protocolLaw AdaptiveBatchProtocol.protocolLaw
      AdaptiveBatchProtocol.outputLaw probMap probEvent
    rfl
  rw [h1]
  unfold sharpRetainedStageCore; dsimp only
  rw [measure_probEvent_out (E := fun s => s = σ'), classicalZeroCopyPOVM_measure]
  unfold probExpect
  have hstep2_eq : ∀ c : Fin (2 ^ (T * p_bits)),
      probEvent
        ((match keepCrossing T b_star (gridVec T p_bits c) with
          | none => CostedBatchProtocol.halt (nextPeelingSigns σ (fun _ => 0)) 0 0
          | some j_star =>
              let hV_ex := compiledTwoBankPulses (P := P_comp) hM_pos hT1 hN_pos hB_pos Rbar U_S hUS_u hUS_zb
                hb1 (gridVec T p_bits c) (fun j => gridMid_pos p_bits _) (fun j => (gridMid_lt_one p_bits _).le)
                (by linarith only [hξ] : 0 < ξ_stage / 6) (by linarith only [hξ_lt1] : ξ_stage / 6 < 1)
                hr1 hr_ge hm_ge (j_star.val + 1) j_star.isLt
              let V_seq := Classical.choose hV_ex
              let hV_seq := (Classical.choose_spec hV_ex).1
              let Λ_2bank : POVM (Fin M → Fin (N_cnt + 1)) (Fin (B_blk * h_avg) → Fin K → QubitVec n) :=
                pullbackPOVM_equiv (sharpDomEquiv B_blk h_avg (Fin K → QubitVec n))
                  (ancillaUnitaryPullbackPOVM
                    (1 : Matrix ((Fin B_blk → Fin h_avg → Fin K → QubitVec n) × BankBits M P_comp) _ ℂ)
                    (one_mem _) (zeroBankKet M P_comp)
                    (cleanTwoBankSeqPOVM (zeroBankKet M P_comp) (j_star.val + 1) V_seq hV_seq
                      (compBankReadoutPOVM (d_X := Fin B_blk → Fin h_avg → Fin K → QubitVec n) M P_comp N_cnt)))
              haveI : Nonempty (Fin M → Fin (N_cnt + 1)) := ⟨fun _ => ⟨0, Nat.succ_pos N_cnt⟩⟩
              CostedBatchProtocol.singleStep (k := B_blk * h_avg) le_rfl Λ_2bank
                (3 * T * r_sim * m_sim * (4 * perCallGates + 4 * (n * K + 1) * B_blk * h_avg +
                  32 * (M + P_comp) + 32 * (Nat.clog 2 (N_cnt + 1) + Nat.clog 2 B_blk + Nat.clog 2 h_avg +
                    Nat.clog 2 (3 * M) + counterBits m_sim + Nat.clog 2 (m_sim + 2) + 1)))
                (3 * T * r_sim * m_sim * (4 * perCallOracles))
                (T * M * p_bits)
                (M * (112 * w_ram * w_ram + 34 * w_ram + 3 * Nat.clog 2 (max 2 M) + 6))
                (sharpStageSpaceBreakdown n M K T h_avg B_blk m_sim auxQubits ξ_stage).totalPeakQubits
                (fun m => (ramKeepPeelingUpdate M w_ram σ
                  (natToWord w_ram (keepBetaNum T p_bits (gridTupleEquiv T p_bits c) (j_star.val + 1) j_star.isLt))
                  (natToWord w_ram (keepBetaDen T p_bits (j_star.val + 1)))
                  (fun i => natToWord w_ram (m i).val)).val)).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply ω))
        (fun t => CostedBatchProtocol.transcriptOut t = σ') =
      (Q_cell c σ' : ℝ) := by
    intro c
    dsimp only [Q_cell, sharpStageCellLaw]
    cases hcr : keepCrossing T b_star (gridVec T p_bits c) with
    | none =>
        dsimp only [probEvent]
        change ∑ τ ∈ Finset.univ.filter (fun _ : PUnit => nextPeelingSigns σ (fun _ => 0) = σ'),
          (ProbDistribution.constant PUnit.unit τ : ℝ) = _
        by_cases hEq : nextPeelingSigns σ (fun _ => 0) = σ' <;> simp [hEq, ProbDistribution.constant]
    | some j_star =>
        dsimp only
        let hV_ex := compiledTwoBankPulses (P := P_comp) hM_pos hT1 hN_pos hB_pos Rbar U_S hUS_u hUS_zb
          hb1 (gridVec T p_bits c) (fun j => gridMid_pos p_bits _) (fun j => (gridMid_lt_one p_bits _).le)
          (by linarith only [hξ] : 0 < ξ_stage / 6) (by linarith only [hξ_lt1] : ξ_stage / 6 < 1)
          hr1 hr_ge hm_ge (j_star.val + 1) j_star.isLt
        let V_seq := Classical.choose hV_ex
        let hV_seq := (Classical.choose_spec hV_ex).1
        rw [singleStep_probEvent_out (E := fun s => s = σ')]
        have hstate : ∀ x y : Fin (B_blk * h_avg) → Fin K → QubitVec n,
            (ω ⊗ᴹ^ (B_blk * h_avg)).m x y =
              (productMState (productMState ω h_avg) B_blk).m (sharpDomEquiv B_blk h_avg (Fin K → QubitVec n) x)
                (sharpDomEquiv B_blk h_avg (Fin K → QubitVec n) y) :=
          fun x y => tensorPow_block_entry ω B_blk h_avg x y
        have hpull := pullbackPOVM_equiv_measure (sharpDomEquiv B_blk h_avg (Fin K → QubitVec n))
          (ancillaUnitaryPullbackPOVM
            (1 : Matrix ((Fin B_blk → Fin h_avg → Fin K → QubitVec n) × BankBits M P_comp) _ ℂ)
            (one_mem _) (zeroBankKet M P_comp)
            (cleanTwoBankSeqPOVM (zeroBankKet M P_comp) (j_star.val + 1) V_seq hV_seq
              (compBankReadoutPOVM (d_X := Fin B_blk → Fin h_avg → Fin K → QubitVec n) M P_comp N_cnt)))
          (ω ⊗ᴹ^ (B_blk * h_avg)) (productMState (productMState ω h_avg) B_blk) hstate
        change probEvent ((pullbackPOVM_equiv (sharpDomEquiv B_blk h_avg (Fin K → QubitVec n))
          (ancillaUnitaryPullbackPOVM
            (1 : Matrix ((Fin B_blk → Fin h_avg → Fin K → QubitVec n) × BankBits M P_comp) _ ℂ)
            (one_mem _) (zeroBankKet M P_comp)
            (cleanTwoBankSeqPOVM (zeroBankKet M P_comp) (j_star.val + 1) V_seq hV_seq
              (compBankReadoutPOVM (d_X := Fin B_blk → Fin h_avg → Fin K → QubitVec n) M P_comp N_cnt)))).measure
          (ω ⊗ᴹ^ (B_blk * h_avg))) _ = _
        rw [hpull]
        have hm_eq :
            (ancillaUnitaryPullbackPOVM
              (1 : Matrix ((Fin B_blk → Fin h_avg → Fin K → QubitVec n) × BankBits M P_comp) _ ℂ)
              (one_mem _) (zeroBankKet M P_comp)
              (cleanTwoBankSeqPOVM (zeroBankKet M P_comp) (j_star.val + 1) V_seq hV_seq
                (compBankReadoutPOVM (d_X := Fin B_blk → Fin h_avg → Fin K → QubitVec n) M P_comp N_cnt))).measure
              (productMState (productMState ω h_avg) B_blk) =
            (cleanTwoBankSeqPOVM (zeroBankKet M P_comp) (j_star.val + 1) V_seq hV_seq
              (compBankReadoutPOVM (d_X := Fin B_blk → Fin h_avg → Fin K → QubitVec n) M P_comp N_cnt)).measure
              ((productMState (productMState ω h_avg) B_blk) ⊗ᴹ MState.pure (zeroBankKet M P_comp)) := by
          ext m; rw [ancillaUnitaryPullbackPOVM_measure]
          have h1conj : mstateConj
              (1 : Matrix ((Fin B_blk → Fin h_avg → Fin K → QubitVec n) × BankBits M P_comp) _ ℂ)
              (one_mem _) ((productMState (productMState ω h_avg) B_blk) ⊗ᴹ MState.pure (zeroBankKet M P_comp)) =
              (productMState (productMState ω h_avg) B_blk) ⊗ᴹ MState.pure (zeroBankKet M P_comp) := by
            apply MState.ext_m; rw [mstateConj_m, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
          rw [h1conj]
        rw [hm_eq, probMap_apply]; rfl
  refine (Finset.sum_congr rfl fun c _ => congrArg _ (hstep2_eq c)).trans ?_
  have hsum_eq :
      ∑ c : Fin (2 ^ (T * p_bits)),
        (unifFinDist (2 ^ (T * p_bits)) (Nat.two_pow_pos _) c : ℝ) * (Q_cell c σ' : ℝ) =
      (1 / (2 : ℝ) ^ (T * p_bits)) * ∑ c : Fin (2 ^ (T * p_bits)), (Q_cell c σ' : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hunif : (unifFinDist (2 ^ (T * p_bits)) (Nat.two_pow_pos _) c : ℝ) = 1 / (2 : ℝ) ^ (T * p_bits) := by
      change 1 / ((2 ^ (T * p_bits) : ℕ) : ℝ) = _; push_cast; rfl
    rw [hunif]
  change ∑ c : Fin (2 ^ (T * p_bits)),
      (unifFinDist (2 ^ (T * p_bits)) (Nat.two_pow_pos _) c : ℝ) * (Q_cell c σ' : ℝ) = _
  rw [hsum_eq, avgBox_gridSnapVec_fin_eq T p_bits (fun a => (Q_cell ((gridTupleEquiv T p_bits).symm a) σ' : ℝ))]
  congr 1; refine Finset.sum_congr rfl fun c _ => by rw [Equiv.symm_apply_apply]

/-- Helper: seed-discretization TV bound (`≤ ξ_stage / 6`) on good cells away from crossing/threshold bands. -/
private lemma sharp_stage_seed_disc_tv_le {M T N_cnt h_avg B_blk p_bits p_extra : ℕ}
    {A d_reg : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d_reg] [DecidableEq d_reg] [NeZero M] [NeZero B_blk]
    (hM_pos : 0 < M) (hT1 : 1 ≤ T) (hN_pos : 0 < N_cnt) (hB_pos : 0 < B_blk)
    (R : Fin M → HermitianMat d_reg ℂ)
    (U_S : Fin M → Matrix (A × (Fin h_avg → d_reg)) (A × (Fin h_avg → d_reg)) ℂ)
    (hUS_u : ∀ i, U_S i ∈ Matrix.unitaryGroup (A × (Fin h_avg → d_reg)) ℂ)
    (hUS_zb : ∀ i, zeroBlock (U_S i) = (avgRegisterOp h_avg (R i)).mat)
    {b_star ξ_stage : ℝ} (hb2 : 2 ≤ b_star) (hξ : 0 < ξ_stage)
    (hp_bits : p_bits = 8 * T + p_extra)
    (h42 : 42 * (T : ℝ) ^ 2 * b_star *
        (2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2) /
        ξ_stage ≤ (2 : ℝ) ^ p_extra)
    (σ : PeelingSigns M) (ω : MState d_reg)
    (u : Fin T → ℝ) (hu : ∀ j, u j ∈ Set.Ioc (0 : ℝ) 1)
    (hgood : (∀ j : Fin T, (T : ℝ) / (2 : ℝ) ^ p_extra < |keepBetaRaw T u j.succ - b_star|) ∧
      (∀ (j : Fin T) (m : Fin N_cnt),
        (T : ℝ) / (2 : ℝ) ^ p_extra < |keepBetaRaw T u j.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)|)) :
    let c_u : Fin (2 ^ (T * p_bits)) := (gridTupleEquiv T p_bits).symm (gridSnapVec T p_bits u)
    let u_hat : Fin T → ℝ := gridVec T p_bits c_u
    tvDist
      (AdaptiveBatchProtocol.protocolLaw (keepSeedStageProto h_avg B_blk T N_cnt R b_star σ u_hat) ω)
      (AdaptiveBatchProtocol.protocolLaw (keepSeedStageProto h_avg B_blk T N_cnt R b_star σ u) ω) ≤
      ξ_stage / 6 := by
  intro c_u u_hat
  let δ_u : ℝ := 1 / (2 : ℝ) ^ (p_bits + 1)
  let Δ_β : ℝ := (T : ℝ) / (2 : ℝ) ^ p_extra
  have hu_hat_eq : ∀ j : Fin T, u_hat j = gridMid p_bits (gridCellIdx p_bits (u j)) := fun j => by
    dsimp only [u_hat, gridVec, c_u]; rw [Equiv.apply_symm_apply]; rfl
  have hΔ_eq : 2 * (T : ℝ) * (256 : ℝ) ^ T * δ_u = Δ_β := by
    dsimp only [δ_u, Δ_β]; rw [hp_bits]
    have h256 : (256 : ℝ) ^ T = (2 : ℝ) ^ (8 * T) := by rw [pow_mul]; norm_num
    have hpow : (2 : ℝ) ^ (8 * T + p_extra + 1) = 2 * (2 : ℝ) ^ (8 * T) * (2 : ℝ) ^ p_extra := by
      rw [pow_succ, pow_add]; ring
    rw [h256, hpow]; field_simp
  have hδ_le_Δ : δ_u ≤ Δ_β := by
    rw [← hΔ_eq]
    have h1 : (1 : ℝ) ≤ 2 * (T : ℝ) * (256 : ℝ) ^ T := by
      have hT1_R : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
      have h256_1 : (1 : ℝ) ≤ (256 : ℝ) ^ T := one_le_pow₀ (by norm_num)
      nlinarith
    nlinarith [show 0 ≤ δ_u by dsimp only [δ_u]; positivity]
  have huv_u : ∀ j : Fin T, |u_hat j - u j| ≤ δ_u := fun j => by
    rw [hu_hat_eq j]; exact abs_sub_gridMid_gridCellIdx_le p_bits (hu j).1.le (hu j).2
  have huv_β : ∀ idx : Fin (T + 1), |keepBetaRaw T u_hat idx - keepBetaRaw T u idx| ≤ Δ_β := fun idx => by
    rw [← hΔ_eq]
    exact keepBetaRaw_lipschitz_Icc u_hat u
      (fun j => ⟨(gridMid_pos p_bits _).le, (gridMid_lt_one p_bits _).le⟩)
      (fun j => ⟨(hu j).1.le, (hu j).2⟩) (by dsimp only [δ_u]; positivity) huv_u idx
  have hlt_bstar : ∀ j : Fin T, keepBetaRaw T u_hat j.succ < b_star ↔ keepBetaRaw T u j.succ < b_star := by
    intro j
    have hav : Δ_β < |keepBetaRaw T u j.succ - b_star| := hgood.1 j
    have hdiff := huv_β j.succ; rw [abs_sub_comm] at hdiff
    have hlo_hi := abs_le.mp hdiff
    by_cases hlt : keepBetaRaw T u j.succ < b_star
    · have habs : |keepBetaRaw T u j.succ - b_star| = b_star - keepBetaRaw T u j.succ := by
        rw [abs_of_neg (by linarith)]; ring
      rw [habs] at hav; exact ⟨fun _ => hlt, fun _ => by linarith⟩
    · push Not at hlt
      have habs : |keepBetaRaw T u j.succ - b_star| = keepBetaRaw T u j.succ - b_star :=
        abs_of_nonneg (by linarith)
      rw [habs] at hav; exact ⟨fun h => by linarith, fun h => absurd h (not_lt.mpr hlt)⟩
  have hact_eq : ∀ j : Fin T, keepActive T b_star u_hat j ↔ keepActive T b_star u j := fun j =>
    forall_congr' fun a => imp_congr_right fun _ => hlt_bstar a
  have hcross_eq : keepCrossing T b_star u_hat = keepCrossing T b_star u := by
    cases hc : keepCrossing T b_star u with
    | none =>
        rw [keepCrossing_eq_none_iff] at hc ⊢; exact fun j => (hlt_bstar j).mpr (hc j)
    | some j_star =>
        rw [keepCrossing_eq_some_iff] at hc ⊢
        refine ⟨(hact_eq j_star).mpr hc.1, ?_⟩
        by_contra hlt; push Not at hlt; linarith [(hlt_bstar j_star).mp hlt, hc.2]
  rw [sharp_keepSeedStageProto_law_eq, sharp_keepSeedStageProto_law_eq, hcross_eq]
  cases hcr : keepCrossing T b_star u with
  | none => unfold tvDist; simp; linarith only [hξ]
  | some j_star =>
      dsimp only
      have hmap_eq :
          (fun m : Fin M → Fin (N_cnt + 1) =>
            nextPeelingSigns σ (keepEstVal (keepBetaRaw T u_hat j_star.succ) m 0)) =
          (fun m : Fin M → Fin (N_cnt + 1) =>
            nextPeelingSigns σ (keepEstVal (keepBetaRaw T u j_star.succ) m 0)) := by
        funext m
        exact (nextPeelingSigns_keepEstVal_congr σ
          (keepBetaRaw_pos (fun j => (hu j).1) j_star.succ)
          (keepBetaRaw_pos (fun j => gridMid_pos p_bits _) j_star.succ)
          (by rw [abs_sub_comm]; exact huv_β j_star.succ)
          (hgood.2 j_star) m).symm
      rw [hmap_eq]
      refine (tvDist_probMap_le _ _ _).trans ?_
      have hpovm := povm_tvDist_le_opNorm_up_to_phase
        (keepCountPOVM (B := B_blk) (d_reg := Fin h_avg → d_reg) j_star)
        (keepPrefixUnitary_unitary B_blk (fun i => avgRegisterOp h_avg (R i)) (N := N_cnt) b_star u_hat T le_rfl)
        (keepPrefixUnitary_unitary B_blk (fun i => avgRegisterOp h_avg (R i)) (N := N_cnt) b_star u T le_rfl) 0
        ((productMState (productMState ω h_avg) B_blk) ⊗ᴹ MState.pure (keepCounterKet0 T M N_cnt))
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at hpovm
      refine hpovm.trans ?_
      have hduh := keepPrefixUnitary_sub_norm_le hM_pos hT1 hN_pos hB_pos
        (fun i => avgRegisterOp h_avg (R i)) U_S hUS_u hUS_zb
        hb2 u u_hat (fun j => (hu j).1) (fun j => (hu j).2)
        (fun j => gridMid_pos p_bits _) (fun j => (gridMid_lt_one p_bits _).le)
        hact_eq (by dsimp only [δ_u]; positivity) hδ_le_Δ huv_u huv_β
      refine hduh.trans ?_
      dsimp only [Δ_β]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ p_extra := by positivity
      have hmul : 7 * (T : ℝ) * b_star *
          (2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2) *
          ((T : ℝ) / (2 : ℝ) ^ p_extra) =
          (7 * (T : ℝ) ^ 2 * b_star *
            (2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2)) /
          (2 : ℝ) ^ p_extra := by ring
      rw [hmul, div_le_iff₀ h2pos]
      have h6 : 42 * (T : ℝ) ^ 2 * b_star *
          (2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2) ≤
          (2 : ℝ) ^ p_extra * ξ_stage := by
        rwa [div_le_iff₀ hξ] at h42
      linarith only [h6]

/-- **Uniform TV Bound for `sharpRetainedStageCosted`:**
    Composes:
    1. Exact Word-RAM readout agreement (`ramKeepPeelingUpdate_eq_nextPeelingSigns`, `0` error),
    2. Sequential clean-simulation error across all `j_* + 1` 2-bank pulses (`cleanTwoBankSeq_tvDist_le ≤ ξ/6`),
    3. Multi-pulse adjacent-layer compression error + final tail (`twoBank_vs_uncompressed_tvDist_le ≤ ξ/6`),
    4. Seed discretization (`keepPrefixUnitary_sub_norm_le ≤ ξ/6`),
    5. Threshold-crossing band measure (`avgBox_keepBetaRaw_band_le ≤ ξ/3`),
    giving total TV `≤ (5/6) * ξ_stage ≤ ξ_stage` for EVERY state `ω`! -/
theorem sharpRetainedStageCosted_tvLe {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
                        ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ) :
    let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
    let T := keepSteps (X : ℝ)
    let h_avg := Nat.ceil (20 * (T : ℝ) / η)
    let B_blk := Nat.ceil (1 + 65536 * (T : ℝ))
    let b_star := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
    let N_cnt := keepCounterCutoff T b_star
    let R := fun i => (1 / 2 : ℝ) • compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
    ∀ ω : MState (Fin K → QubitVec n),
      tvDist ((sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
          perCallGates perCallOracles auxQubits).protocolLaw ω)
        (avgOutputLaw (keepSeedStageProto h_avg B_blk T N_cnt R b_star σ)
          (keepSeedStageProto_meas h_avg B_blk T N_cnt R b_star σ) ω) ≤ ξ_stage := by
  intro η T h_avg B_blk b_star N_cnt R ω
  unfold sharpRetainedStageCosted
  by_cases hξ1 : 1 ≤ ξ_stage
  · rw [dite_eq_left hξ1]; exact (sharp_tvDist_le_one _ _).trans hξ1
  · rw [dite_eq_right hξ1]
    have hξ_lt1 : ξ_stage < 1 := lt_of_not_ge hξ1
    let P_comp : ℕ := sharpCompCutoff M T ξ_stage
    let α_max : ℝ := 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2
    let r_sim : ℕ := max 1 (Nat.ceil (2 * α_max))
    let m_sim : ℕ := max 1 (Nat.ceil (2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))))
    let K_p : ℝ := (T : ℝ) + 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage +
      42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage
    let p_extra : ℕ := max 1 (Nat.clog 2 (Nat.ceil K_p))
    let p_bits : ℕ := 8 * T + p_extra
    let w_ram : ℕ := sharpRamWordBits T p_bits N_cnt
    let L_X : ℝ := paperLog (X : ℝ)
    let L_ξ : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))
    have hbds : SharpRetainedParamBounds M X T h_avg B_blk b_star N_cnt P_comp α_max r_sim m_sim
        p_bits w_ram ξ_stage L_X L_ξ :=
      sharp_retained_stage_param_bounds hM hX256 hξ hξ_lt1
    have hM_pos : 0 < M := by omega
    have hT1 : 1 ≤ T := by have := hbds.hT13; omega
    have hh_pos : 0 < h_avg := by have := hbds.hh1; omega
    have hB_pos : 0 < B_blk := by have := hbds.hB1; omega
    have hN_pos : 0 < N_cnt := by have := hbds.hN1; omega
    have hb_eq : b_star = 32768 := hbds.hb_eq
    have : NeZero M := ⟨by omega⟩
    have : NeZero h_avg := ⟨by omega⟩
    have : NeZero B_blk := ⟨by omega⟩
    let acc := stageAccTable z p_mid Δ k σ
    let Rbar : Fin M → HermitianMat (Fin h_avg → Fin K → QubitVec n) ℂ := fun i => avgRegisterOp h_avg (R i)
    have hR_bounds : ∀ i : Fin M, 0 ≤ R i ∧ R i ≤ 1 := fun i => by
      have hE := compiledEffect_bounds V hV acc (stageAccTable_le_one z p_mid Δ k σ) i
      have hR0 : 0 ≤ R i := by
        dsimp only [R]; rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul]
        exact (HermitianMat.zero_le_iff.mp hE.1).smul (by norm_num)
      have hR1 : R i ≤ 1 := by
        dsimp only [R]
        have hhalf : (1 / 2 : ℝ) • compiledEffect (b := 0) V hV acc i ≤ (1 / 2 : ℝ) • (1 : HermitianMat _ ℂ) := by
          rw [HermitianMat.le_iff, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_smul,
            ← smul_sub]
          exact (HermitianMat.le_iff.mp hE.2).smul (by norm_num)
        refine hhalf.trans ?_
        rw [HermitianMat.le_iff, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one]
        have heq : (1 : Matrix (Fin K → QubitVec n) (Fin K → QubitVec n) ℂ) -
              (1 / 2 : ℝ) • (1 : Matrix (Fin K → QubitVec n) (Fin K → QubitVec n) ℂ) =
            (1 / 2 : ℝ) • (1 : Matrix (Fin K → QubitVec n) (Fin K → QubitVec n) ℂ) := by
          ext a b; simp [Matrix.one_apply, Complex.real_smul]; split_ifs <;> norm_num
        rw [heq]; exact Matrix.PosSemidef.one.smul (by norm_num)
      exact ⟨hR0, hR1⟩
    have hRbar_bounds : ∀ i : Fin M, 0 ≤ Rbar i ∧ Rbar i ≤ 1 := fun i => by
      have havg := batchAvgA_bounds hh_pos R hR_bounds i
      exact ⟨havg.1, havg.2.1⟩
    let hBE_reg := avgRegisterEffectBlockEnc hh_pos V hV acc (stageAccTable_le_one z p_mid Δ k σ)
    let U_S := Classical.choose hBE_reg
    have hUS_spec : ∀ i, IsBlockEncoding (U_S i) (Rbar i).mat 1 0 := fun i => by
      have h1 := (Classical.choose_spec (Classical.choose_spec hBE_reg)).1 i
      have heq : Rbar i = (1 / 2 : ℝ) • avgRegisterOp h_avg (compiledEffect (b := 0) V hV acc i) :=
        avgRegisterOp_smul (1 / 2 : ℝ) _
      rwa [heq]
    have hUS_u : ∀ i, U_S i ∈ Matrix.unitaryGroup (AvgRegEffectAnc h_avg W_anc (Fin D) × (Fin h_avg → Fin K → QubitVec n)) ℂ :=
      fun i => (hUS_spec i).1
    have hUS_zb : ∀ i, zeroBlock (U_S i) = (Rbar i).mat := fun i => by
      have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp (hUS_spec i).2)
      simpa using h0.symm
    have hb1 : 1 ≤ b_star := by linarith only [hb_eq]
    have hr1 : 1 ≤ r_sim := le_max_left 1 _
    have hr_ge : 2 * α_max ≤ (r_sim : ℝ) :=
      (Nat.le_ceil (2 * α_max)).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hm_ge : 2 * Real.logb 2 (4 * (r_sim : ℝ) / ((ξ_stage / 6) / (T : ℝ))) ≤ (m_sim : ℝ) := by
      have hrew : (ξ_stage / 6) / (T : ℝ) = ξ_stage / (6 * (T : ℝ)) := by ring
      rw [hrew]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    -- Per-cell Step-2 compiled 2-bank + Word-RAM distribution `Q_comp_cell c`
    let Q_comp_cell : Fin (2 ^ (T * p_bits)) → ProbDistribution (PeelingSigns M) :=
      sharpStageCellLaw (P_comp := P_comp) (w_ram := w_ram) (r_sim := r_sim) (m_sim := m_sim)
        hM_pos hT1 hN_pos hB_pos Rbar U_S hUS_u hUS_zb hb1 hξ hξ_lt1 hr1 hr_ge hm_ge
        σ (productMState (productMState ω h_avg) B_blk)
    let Q_comp : (Fin T → Fin (2 ^ p_bits)) → ProbDistribution (PeelingSigns M) :=
      fun a => Q_comp_cell ((gridTupleEquiv T p_bits).symm a)
    let Q_ideal : (Fin T → ℝ) → ProbDistribution (PeelingSigns M) :=
      fun u => AdaptiveBatchProtocol.protocolLaw (keepSeedStageProto h_avg B_blk T N_cnt R b_star σ u) ω
    -- (A) Exact `avgBox T` representation of compiled protocol law
    have hcomp_law : ∀ σ' : PeelingSigns M,
        ((sharpRetainedStageCore hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
            perCallGates perCallOracles auxQubits).protocolLaw ω σ' : ℝ) =
        avgBox T (fun u => (Q_comp (gridSnapVec T p_bits u) σ' : ℝ)) :=
      fun σ' => sharp_stage_core_law_eq hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
        perCallGates perCallOracles auxQubits ω hUS_u hUS_zb σ'
    -- (B) `tvDist ≤ avgBox T (fun u => tvDist (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u))`
    have hbox_comp : ∀ σ', BoxInt T (fun u => (Q_comp (gridSnapVec T p_bits u) σ' : ℝ)) := fun σ' =>
      boxInt_of_measurable_bounded
        ((measurable_of_countable (fun a => (Q_comp a σ' : ℝ))).comp (measurable_gridSnapVec T p_bits))
        zero_le_one fun u _ => by rw [Real.norm_eq_abs, abs_of_nonneg (prob_nonneg _ _)]; exact prob_le_one _ _
    have hbox_ideal : ∀ σ', BoxInt T (fun u => (Q_ideal u σ' : ℝ)) := fun σ' =>
      boxInt_of_measurable_bounded (keepSeedStageProto_meas h_avg B_blk T N_cnt R b_star σ ω σ')
        zero_le_one fun u _ => by rw [Real.norm_eq_abs, abs_of_nonneg (prob_nonneg _ _)]; exact prob_le_one _ _
    have hbox_diff : ∀ σ', BoxInt T (fun u => (Q_comp (gridSnapVec T p_bits u) σ' : ℝ) - (Q_ideal u σ' : ℝ)) := fun σ' =>
      boxInt_add (hbox_comp σ') (boxInt_congr_Ioc (boxInt_const_mul (-1 : ℝ) (hbox_ideal σ')) fun u _ => by ring)
    have hbox_abs : ∀ σ', BoxInt T (fun u => |(Q_comp (gridSnapVec T p_bits u) σ' : ℝ) - (Q_ideal u σ' : ℝ)|) := fun σ' =>
      boxInt_of_measurable_bounded
        ((((measurable_of_countable (fun a => (Q_comp a σ' : ℝ))).comp (measurable_gridSnapVec T p_bits)).sub
          (keepSeedStageProto_meas h_avg B_blk T N_cnt R b_star σ ω σ')).norm)
        zero_le_one fun u _ => by
          rw [Real.norm_eq_abs, abs_abs, abs_le]
          constructor <;> linarith [prob_nonneg (Q_comp (gridSnapVec T p_bits u)) σ',
            prob_le_one (Q_comp (gridSnapVec T p_bits u)) σ', prob_nonneg (Q_ideal u) σ', prob_le_one (Q_ideal u) σ']
    have htv_avg :
        tvDist ((sharpRetainedStageCore hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
            perCallGates perCallOracles auxQubits).protocolLaw ω)
          (avgOutputLaw (keepSeedStageProto h_avg B_blk T N_cnt R b_star σ)
            (keepSeedStageProto_meas h_avg B_blk T N_cnt R b_star σ) ω) ≤
        avgBox T (fun u => tvDist (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u)) := by
      unfold tvDist
      simp_rw [hcomp_law, avgOutputLaw_apply]
      have hterm : ∀ σ' : PeelingSigns M,
          |avgBox T (fun u => (Q_comp (gridSnapVec T p_bits u) σ' : ℝ)) -
            avgBox T (fun u => (Q_ideal u σ' : ℝ))| ≤
          avgBox T (fun u => |(Q_comp (gridSnapVec T p_bits u) σ' : ℝ) - (Q_ideal u σ' : ℝ)|) := by
        intro σ'
        have hsub : avgBox T (fun u => (Q_comp (gridSnapVec T p_bits u) σ' : ℝ)) -
            avgBox T (fun u => (Q_ideal u σ' : ℝ)) =
            avgBox T (fun u => (Q_comp (gridSnapVec T p_bits u) σ' : ℝ) - (Q_ideal u σ' : ℝ)) := by
          rw [sub_eq_add_neg, show -(avgBox T (fun u => (Q_ideal u σ' : ℝ))) =
              avgBox T (fun u => (-1 : ℝ) * (Q_ideal u σ' : ℝ)) by rw [avgBox_const_mul]; ring,
            ← avgBox_add (hbox_comp σ') (boxInt_const_mul (-1 : ℝ) (hbox_ideal σ'))]
          exact avgBox_congr_Ioc fun u _ => by ring
        rw [hsub]; exact sharp_abs_avgBox_le T _ (hbox_diff σ') (hbox_abs σ')
      calc (1 / 2 : ℝ) * ∑ σ' : PeelingSigns M, _
          ≤ (1 / 2 : ℝ) * ∑ σ' : PeelingSigns M,
              avgBox T (fun u => |(Q_comp (gridSnapVec T p_bits u) σ' : ℝ) - (Q_ideal u σ' : ℝ)|) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ' _ => hterm σ') (by norm_num)
        _ = avgBox T (fun u => (1 / 2 : ℝ) * ∑ σ' : PeelingSigns M,
              |(Q_comp (gridSnapVec T p_bits u) σ' : ℝ) - (Q_ideal u σ' : ℝ)|) := by
            rw [← avgBox_finset_sum Finset.univ _ (fun σ' _ => hbox_abs σ'), ← avgBox_const_mul]
    -- (C) Pointwise bound `tvDist (Q_comp (snap u)) (Q_ideal u) ≤ ξ_stage / 2 + badSum u` on `(0, 1]^T`
    let Δ_β : ℝ := (T : ℝ) / (2 : ℝ) ^ p_extra
    have h2p_ge : K_p ≤ (2 : ℝ) ^ p_extra := by
      have h1 : (Nat.ceil K_p : ℝ) ≤ ((2 ^ p_extra : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_pow_clog one_lt_two (Nat.ceil K_p)).trans
          (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))
      simpa using (Nat.le_ceil K_p).trans h1
    have hΔ_nn : 0 ≤ Δ_β := by dsimp only [Δ_β]; positivity
    have hΔ_le1 : Δ_β ≤ 1 := by
      dsimp only [Δ_β]; rw [div_le_one (by positivity)]
      have hT_le_Kp : (T : ℝ) ≤ K_p := by
        dsimp only [K_p]; rw [hb_eq]; linarith [show 0 ≤ 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage by positivity,
          show 0 ≤ 42 * (T : ℝ) ^ 2 * 32768 * α_max / ξ_stage by positivity]
      exact hT_le_Kp.trans h2p_ge
    let badSum : (Fin T → ℝ) → ℝ := fun u =>
      ∑ j : Fin T,
        ((if |keepBetaRaw T u j.succ - b_star| ≤ Δ_β then (1 : ℝ) else 0) +
         ∑ m : Fin N_cnt,
           (if |keepBetaRaw T u j.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0))
    have hbad_nn : ∀ u, 0 ≤ badSum u := fun u =>
      Finset.sum_nonneg fun j _ => add_nonneg (by split_ifs <;> norm_num)
        (Finset.sum_nonneg fun m _ => by split_ifs <;> norm_num)
    have h42_bound : 42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage ≤ (2 : ℝ) ^ p_extra := by
      have hle : 42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage ≤ K_p := by
        dsimp only [K_p]; linarith [show 0 ≤ (T : ℝ) by positivity,
          show 0 ≤ 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage by positivity]
      exact hle.trans h2p_ge
    have hpt_bound : ∀ u : Fin T → ℝ, (∀ j, u j ∈ Set.Ioc (0 : ℝ) 1) →
        tvDist (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u) ≤ ξ_stage / 2 + badSum u := by
      intro u hu
      let c_u : Fin (2 ^ (T * p_bits)) := (gridTupleEquiv T p_bits).symm (gridSnapVec T p_bits u)
      let u_hat : Fin T → ℝ := gridVec T p_bits c_u
      have hQcomp_eq : Q_comp (gridSnapVec T p_bits u) = Q_comp_cell c_u := rfl
      by_cases hgood : (∀ j : Fin T, Δ_β < |keepBetaRaw T u j.succ - b_star|) ∧
          (∀ (j : Fin T) (m : Fin N_cnt), Δ_β < |keepBetaRaw T u j.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)|)
      · have htri := tvDist_triangle (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u_hat) (Q_ideal u)
        -- Term 1: clean-simulated 2-bank + certified Word-RAM vs ideal `T`-layer at `u_hat` (`≤ ξ/6 + ξ/6 = ξ/3`)
        have hsim_comp_tv : tvDist (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u_hat) ≤ ξ_stage / 3 := by
          rw [hQcomp_eq]; dsimp only [Q_comp_cell, sharpStageCellLaw, Q_ideal]
          rw [sharp_keepSeedStageProto_law_eq]
          dsimp only [u_hat]
          cases hcr : keepCrossing T b_star (gridVec T p_bits c_u) with
          | none => unfold tvDist; simp; linarith only [hξ]
          | some j_star =>
              exact sharp_stage_cell_sim_tv_le hM_pos hT1 hN_pos hB_pos hbds.hP_pos
                Rbar hRbar_bounds U_S hUS_u hUS_zb hb1 hξ hξ_lt1 hr1 hr_ge hm_ge
                hbds.hP_ge hbds.hP_err hbds.hw17 hbds.hN_lt_pow hbds.hbeta_le_w
                σ (productMState (productMState ω h_avg) B_blk) c_u j_star hcr
        -- Term 2: seed-discretization error `tvDist (Q_ideal u_hat) (Q_ideal u) ≤ ξ_stage / 6`
        have hdisc_tv : tvDist (Q_ideal u_hat) (Q_ideal u) ≤ ξ_stage / 6 :=
          sharp_stage_seed_disc_tv_le hM_pos hT1 hN_pos hB_pos R U_S hUS_u hUS_zb
            (by linarith only [hb_eq] : 2 ≤ b_star) hξ rfl h42_bound σ ω u hu hgood
        linarith only [htri, hsim_comp_tv, hdisc_tv, hbad_nn u]
      · -- Bad cell: `1 ≤ badSum u`, while `tvDist ≤ 1`
        have hbad1 : 1 ≤ badSum u := by
          dsimp only [badSum]; push Not at hgood
          by_cases h1 : ∃ j : Fin T, |keepBetaRaw T u j.succ - b_star| ≤ Δ_β
          · obtain ⟨j₀, hj₀⟩ := h1
            have hterm_ge : (1 : ℝ) ≤
                ((if |keepBetaRaw T u j₀.succ - b_star| ≤ Δ_β then (1 : ℝ) else 0) +
                  ∑ m : Fin N_cnt,
                    if |keepBetaRaw T u j₀.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0) := by
              rw [ite_eq_left hj₀]
              linarith [Finset.sum_nonneg (s := Finset.univ)
                (f := fun m : Fin N_cnt => if |keepBetaRaw T u j₀.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0)
                (fun m _ => by split_ifs <;> norm_num)]
            exact hterm_ge.trans (Finset.single_le_sum
              (f := fun j : Fin T =>
                (if |keepBetaRaw T u j.succ - b_star| ≤ Δ_β then (1 : ℝ) else 0) +
                ∑ m : Fin N_cnt,
                  if |keepBetaRaw T u j.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0)
              (fun j _ => add_nonneg (by split_ifs <;> norm_num)
                (Finset.sum_nonneg fun m _ => by split_ifs <;> norm_num)) (Finset.mem_univ j₀))
          · push Not at h1
            obtain ⟨j₀, m₀, hm₀⟩ := hgood h1
            have hm_ge : (1 : ℝ) ≤
                ∑ m : Fin N_cnt,
                  if |keepBetaRaw T u j₀.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0 := by
              have h1m : (1 : ℝ) = if |keepBetaRaw T u j₀.succ - 256 * Real.sqrt ((m₀.val + 1 : ℕ) : ℝ)| ≤ Δ_β then 1 else 0 :=
                (ite_eq_left hm₀).symm
              exact (le_of_eq h1m).trans (Finset.single_le_sum
                (f := fun m : Fin N_cnt =>
                  if |keepBetaRaw T u j₀.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0)
                (fun m _ => by split_ifs <;> norm_num) (Finset.mem_univ m₀))
            have hj_ge : (1 : ℝ) ≤
                ((if |keepBetaRaw T u j₀.succ - b_star| ≤ Δ_β then (1 : ℝ) else 0) +
                  ∑ m : Fin N_cnt,
                    if |keepBetaRaw T u j₀.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0) := by
              linarith [show (0 : ℝ) ≤ if |keepBetaRaw T u j₀.succ - b_star| ≤ Δ_β then 1 else 0 by split_ifs <;> norm_num]
            exact hj_ge.trans (Finset.single_le_sum
              (f := fun j : Fin T =>
                (if |keepBetaRaw T u j.succ - b_star| ≤ Δ_β then (1 : ℝ) else 0) +
                ∑ m : Fin N_cnt,
                  if |keepBetaRaw T u j.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0)
              (fun j _ => add_nonneg (by split_ifs <;> norm_num)
                (Finset.sum_nonneg fun m _ => by split_ifs <;> norm_num)) (Finset.mem_univ j₀))
        linarith only [hbad1, hξ, sharp_tvDist_le_one (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u)]
    -- (D) Integrate the pointwise bound over `avgBox T`: `ξ/2 + ξ/3 = (5/6) ξ ≤ ξ`!
    have hbox_tv : BoxInt T (fun u => tvDist (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u)) := by
      unfold tvDist
      exact boxInt_const_mul (1 / 2 : ℝ) (boxInt_finset_sum Finset.univ _ (fun σ' _ => hbox_abs σ'))
    have hbox_band : ∀ (j : Fin T) (τ : ℝ),
        BoxInt T (fun u => if |keepBetaRaw T u j.succ - τ| ≤ Δ_β then (1 : ℝ) else 0) := fun j τ => by
      have hm_beta : Measurable (fun u : Fin T → ℝ => keepBetaRaw T u j.succ) := by
        unfold keepBetaRaw
        exact measurable_const.mul (Finset.measurable_prod _ fun a _ =>
          measurable_const.mul ((measurable_pi_apply _).pow_const 2))
      exact boxInt_of_measurable_bounded
        (Measurable.ite (measurableSet_le ((hm_beta.sub measurable_const).norm) measurable_const)
          measurable_const measurable_const)
        zero_le_one fun u _ => by split_ifs <;> simp
    have hbox_bad : BoxInt T badSum :=
      boxInt_finset_sum Finset.univ _ fun j _ =>
        boxInt_add (hbox_band j b_star) (boxInt_finset_sum Finset.univ _ fun m _ => hbox_band j _)
    have havg_bad : avgBox T badSum ≤ ξ_stage / 3 := by
      refine sharp_stage_badSum_avg_le hb_eq hΔ_nn hΔ_le1 ?_
      dsimp only [Δ_β]
      have h3 : 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage ≤ (2 : ℝ) ^ p_extra := by
        have hle : 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage ≤ K_p := by
          dsimp only [K_p]; rw [hb_eq]; linarith [show 0 ≤ (T : ℝ) by positivity,
            show 0 ≤ 42 * (T : ℝ) ^ 2 * 32768 * α_max / ξ_stage by positivity]
        exact hle.trans h2p_ge
      have h3' : 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) ≤ (2 : ℝ) ^ p_extra * ξ_stage := by
        rwa [div_le_iff₀ hξ] at h3
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ p_extra := by positivity
      have hrew : (T : ℝ) * (((1 + N_cnt : ℕ) : ℝ) * ((T : ℝ) / (2 : ℝ) ^ p_extra / 64)) =
          ((T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ)) / (64 * (2 : ℝ) ^ p_extra) := by ring
      rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [h3', mul_nonneg h2pos.le hξ.le]
    calc tvDist _ _
        ≤ avgBox T (fun u => tvDist (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u)) := htv_avg
      _ ≤ avgBox T (fun u => ξ_stage / 2 + badSum u) :=
          avgBox_mono_Ioc hbox_tv (boxInt_add (boxInt_const T _) hbox_bad) hpt_bound
      _ = ξ_stage / 2 + avgBox T badSum := by rw [avgBox_add (boxInt_const T _) hbox_bad, avgBox_const]
      _ ≤ ξ_stage := by linarith only [havg_bad, hξ]

/-- **Stage Total Work Bound (Quantum Gates + Oracle Calls + Certified Word-RAM Classical Work).** -/
theorem sharpRetainedStageCosted_work_le {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
                        ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ) :
    ∀ τ : (sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits).Transcript,
      (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
        sharpRetainedStageWorkConst * (M : ℝ) * (paperLog (X : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))) ^ 2 *
          ((perCallGates : ℝ) + (perCallOracles : ℝ) +
            ((n : ℝ) * (K : ℝ) + 1) * (paperLog (X : ℝ)) ^ 2 + (M : ℝ) + 1) := by
  by_cases hξ1 : 1 ≤ ξ_stage
  · have hdef : sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits = .halt σ 0 0 := by
      unfold sharpRetainedStageCosted; exact dite_eq_left hξ1
    generalize sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits = P at hdef ⊢
    subst hdef; intro τ; rcases τ with ⟨⟩; change ((0 : ℕ) : ℝ) ≤ _; rw [Nat.cast_zero]
    have hC := sharpRetainedStageWorkConst_ge_one
    have hLX := paperLog_pos (X : ℝ)
    have hLξ := paperLog_pos (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))
    positivity
  · have hξ_lt1 : ξ_stage < 1 := lt_of_not_ge hξ1
    have hdef : sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits =
        sharpRetainedStageCore hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
          perCallGates perCallOracles auxQubits := by
      unfold sharpRetainedStageCosted; exact dite_eq_right hξ1
    generalize sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits = P at hdef ⊢
    subst hdef; intro τ
    let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
    let T : ℕ := keepSteps (X : ℝ)
    let h_avg : ℕ := Nat.ceil (20 * (T : ℝ) / η)
    let B_blk : ℕ := Nat.ceil (1 + 65536 * (T : ℝ))
    let b_star : ℝ := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
    let N_cnt : ℕ := keepCounterCutoff T b_star
    let P_comp : ℕ := sharpCompCutoff M T ξ_stage
    let α_max : ℝ := 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2
    let r_sim : ℕ := max 1 (Nat.ceil (2 * α_max))
    let m_sim : ℕ := max 1 (Nat.ceil (2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))))
    let K_p : ℝ := (T : ℝ) + 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage +
      42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage
    let p_extra : ℕ := max 1 (Nat.clog 2 (Nat.ceil K_p))
    let p_bits : ℕ := 8 * T + p_extra
    let w_ram : ℕ := sharpRamWordBits T p_bits N_cnt
    let N_calls : ℕ := 3 * T * r_sim * m_sim
    let step2Gates : ℕ :=
      N_calls * (4 * perCallGates + 4 * (n * K + 1) * B_blk * h_avg + 32 * (M + P_comp) +
        32 * (Nat.clog 2 (N_cnt + 1) + Nat.clog 2 B_blk + Nat.clog 2 h_avg +
          Nat.clog 2 (3 * M) + counterBits m_sim + Nat.clog 2 (m_sim + 2) + 1))
    let step2Oracles : ℕ := N_calls * (4 * perCallOracles)
    let step2BitOps : ℕ := T * M * p_bits
    let postBitOps : ℕ := M * (112 * w_ram * w_ram + 34 * w_ram + 3 * Nat.clog 2 (max 2 M) + 6)
    have hwork_nat : CostedBatchProtocol.transcriptWork τ ≤
        (0 + 0 + T * p_bits) + (step2Gates + step2Oracles + (step2BitOps + postBitOps)) := by
      have hall : ∀ τ' : (sharpRetainedStageCore hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
          perCallGates perCallOracles auxQubits).Transcript,
          CostedBatchProtocol.transcriptWork τ' ≤
            (0 + 0 + T * p_bits) + (step2Gates + step2Oracles + (step2BitOps + postBitOps)) := by
        unfold sharpRetainedStageCore; dsimp only; intro τ'
        refine measure_transcriptWork_le _ _ _ _ _ _ _ _ (fun c τ₂ => ?_) τ'
        generalize keepCrossing T b_star _ = opt at τ₂
        cases opt with
        | none => rcases τ₂ with ⟨⟩; exact Nat.zero_le _
        | some j_star => exact le_of_eq (singleStep_transcriptWork _ _ _ _ _ _ _ _ τ₂)
      exact hall τ
    set L_X : ℝ := paperLog (X : ℝ)
    set L_ξ : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))
    have hbds : SharpRetainedParamBounds M X T h_avg B_blk b_star N_cnt P_comp α_max r_sim m_sim
        p_bits w_ram ξ_stage L_X L_ξ :=
      sharp_retained_stage_param_bounds hM hX256 hξ hξ_lt1
    have hLX8 : 8 ≤ L_X := hbds.hLX8
    have hLX_le_Lξ : L_X ≤ L_ξ := hbds.hLX_le_Lξ
    have hLξ8 : 8 ≤ L_ξ := by linarith only [hLX8, hLX_le_Lξ]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hLL_ge1 : (1 : ℝ) ≤ L_X * L_ξ := by nlinarith only [hLX8, hLξ8]
    have hNcalls_le : (N_calls : ℝ) ≤ (2 : ℝ) ^ 61 * (M : ℝ) * L_X ^ 2 * L_ξ := by
      dsimp only [N_calls]; push_cast
      have h1 : 3 * (T : ℝ) * (r_sim : ℝ) * (m_sim : ℝ) ≤
          3 * (5 * L_X) * ((2 : ℝ) ^ 50 * (M : ℝ) * L_X) * ((2 : ℝ) ^ 7 * L_ξ) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hbds.hT_le (by norm_num))
          hbds.hr_le (Nat.cast_nonneg _) (by linarith only [hLX8])) hbds.hm_le (Nat.cast_nonneg _)
          (mul_nonneg (by linarith only [hLX8]) (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hM1])) (by linarith only [hLX8])))
      have h2 : 3 * (5 * L_X) * ((2 : ℝ) ^ 50 * (M : ℝ) * L_X) * ((2 : ℝ) ^ 7 * L_ξ) =
          (15 * (2 : ℝ) ^ 57) * ((M : ℝ) * L_X ^ 2 * L_ξ) := by ring
      have hnn : 0 ≤ (M : ℝ) * L_X ^ 2 * L_ξ :=
        mul_nonneg (mul_nonneg (by linarith only [hM1]) (sq_nonneg L_X)) (by linarith only [hLξ8])
      have h3 : (15 * (2 : ℝ) ^ 57) * ((M : ℝ) * L_X ^ 2 * L_ξ) ≤
          (2 : ℝ) ^ 61 * ((M : ℝ) * L_X ^ 2 * L_ξ) := mul_le_mul_of_nonneg_right (by norm_num) hnn
      linarith only [h1, h2, h3, show (2 : ℝ) ^ 61 * ((M : ℝ) * L_X ^ 2 * L_ξ) =
        (2 : ℝ) ^ 61 * (M : ℝ) * L_X ^ 2 * L_ξ by ring]
    have hBh_le : (B_blk : ℝ) * (h_avg : ℝ) ≤ (2 : ℝ) ^ 33 * L_X ^ 2 := by
      calc (B_blk : ℝ) * (h_avg : ℝ) ≤ ((2 : ℝ) ^ 19 * L_X) * ((2 : ℝ) ^ 14 * L_X) :=
            mul_le_mul hbds.hB_le hbds.hh_le (Nat.cast_nonneg _) (by linarith only [hLX8])
        _ = (2 : ℝ) ^ 33 * L_X ^ 2 := by ring
    have hclog3M : (Nat.clog 2 (3 * M) : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast sharp_clog2_le_self (3 * M)
    have hm1 : (1 : ℝ) ≤ (m_sim : ℝ) := by rw [← Nat.cast_one]; exact Nat.cast_le.mpr (le_max_left 1 _)
    have hcb_m : (counterBits m_sim : ℝ) ≤ (2 : ℝ) ^ 9 * L_ξ := by
      calc (counterBits m_sim : ℝ) ≤ 2 * paperLog (2 * (m_sim : ℝ)) := counterBits_le_two_mul_paperLog m_sim
        _ ≤ 2 * (2 * (m_sim : ℝ)) :=
            mul_le_mul_of_nonneg_left (sharp_paperLog_le_self (by linarith only [hm1])) (by norm_num)
        _ ≤ (2 : ℝ) ^ 9 * L_ξ := by linarith only [hbds.hm_le]
    have hclog_m2 : (Nat.clog 2 (m_sim + 2) : ℝ) ≤ (2 : ℝ) ^ 8 * L_ξ := by
      have h1 : (Nat.clog 2 (m_sim + 2) : ℝ) ≤ ((m_sim + 2 : ℕ) : ℝ) := by
        exact_mod_cast sharp_clog2_le_self (m_sim + 2)
      push_cast at h1; linarith only [h1, hbds.hm_le, hLξ8]
    set P_base : ℝ := (perCallGates : ℝ) + (perCallOracles : ℝ) +
      ((n : ℝ) * (K : ℝ) + 1) * L_X ^ 2 + (M : ℝ) + 1
    have hP_nn : 0 ≤ P_base := by dsimp only [P_base]; positivity
    have hP1 : 1 ≤ P_base := by
      dsimp only [P_base]
      have hnn : 0 ≤ (perCallGates : ℝ) + (perCallOracles : ℝ) + ((n : ℝ) * (K : ℝ) + 1) * L_X ^ 2 + (M : ℝ) := by
        positivity
      linarith only [hnn]
    have hMP_le : (32 : ℝ) * ((M : ℝ) + (P_comp : ℝ)) ≤ (2 : ℝ) ^ 55 * L_X * L_ξ * P_base := by
      have h1 : (M : ℝ) + (P_comp : ℝ) ≤ (2 : ℝ) ^ 50 * ((M : ℝ) + L_ξ) := by
        have hMnn : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
        linarith only [hbds.hP_le, hMnn, hLξ8]
      have hML_le : (M : ℝ) + L_ξ ≤ L_X * L_ξ * ((M : ℝ) + 1) := by
        have h1' : L_ξ ≤ L_X * L_ξ := by nlinarith only [hLX8, hLξ8]
        nlinarith only [h1', hLL_ge1, hM1, hLX8, hLξ8]
      have hM1_le_P : (M : ℝ) + 1 ≤ P_base := by
        dsimp only [P_base]
        have hnn : 0 ≤ (perCallGates : ℝ) + (perCallOracles : ℝ) + ((n : ℝ) * (K : ℝ) + 1) * L_X ^ 2 := by positivity
        linarith only [hnn]
      have hstep : (M : ℝ) + L_ξ ≤ L_X * L_ξ * P_base :=
        hML_le.trans (mul_le_mul_of_nonneg_left hM1_le_P (by linarith only [hLL_ge1]))
      linarith only [h1, hstep, show (32 : ℝ) * ((2 : ℝ) ^ 50 * (L_X * L_ξ * P_base)) =
        (2 : ℝ) ^ 55 * L_X * L_ξ * P_base by ring]
    have hoverhead :
        32 * ((Nat.clog 2 (N_cnt + 1) : ℝ) + (Nat.clog 2 B_blk : ℝ) + (Nat.clog 2 h_avg : ℝ) +
          (Nat.clog 2 (3 * M) : ℝ) + (counterBits m_sim : ℝ) + (Nat.clog 2 (m_sim + 2) : ℝ) + 1) ≤
        (2 : ℝ) ^ 15 * L_X * L_ξ * P_base := by
      have hsum : (Nat.clog 2 (N_cnt + 1) : ℝ) + (Nat.clog 2 B_blk : ℝ) + (Nat.clog 2 h_avg : ℝ) +
          (Nat.clog 2 (3 * M) : ℝ) + (counterBits m_sim : ℝ) + (Nat.clog 2 (m_sim + 2) : ℝ) + 1 ≤
          172 * L_X + 3 * (M : ℝ) + 768 * L_ξ + 1 := by
        linarith only [hbds.hclog_N, hbds.hclog_B, hbds.hclog_h, hclog3M, hcb_m, hclog_m2]
      have hLX_le : L_X ≤ L_X * L_ξ * ((M : ℝ) + 1) := by
        have h1 : L_X ≤ L_X * L_ξ := by nlinarith only [hLX8, hLξ8]
        nlinarith only [h1, hM1, hLX8, hLξ8]
      have hLξ_le : L_ξ ≤ L_X * L_ξ * ((M : ℝ) + 1) := by
        have h1 : L_ξ ≤ L_X * L_ξ := by nlinarith only [hLX8, hLξ8]
        nlinarith only [h1, hM1, hLX8, hLξ8]
      have hM_le : (M : ℝ) ≤ L_X * L_ξ * ((M : ℝ) + 1) := by nlinarith only [hLL_ge1, hM1]
      have h1_le : (1 : ℝ) ≤ L_X * L_ξ * ((M : ℝ) + 1) := by nlinarith only [hLL_ge1, hM1]
      have hM1_le_P : (M : ℝ) + 1 ≤ P_base := by
        dsimp only [P_base]
        have hnn : 0 ≤ (perCallGates : ℝ) + (perCallOracles : ℝ) + ((n : ℝ) * (K : ℝ) + 1) * L_X ^ 2 := by positivity
        linarith only [hnn]
      have hcomb : 32 * ((Nat.clog 2 (N_cnt + 1) : ℝ) + (Nat.clog 2 B_blk : ℝ) + (Nat.clog 2 h_avg : ℝ) +
          (Nat.clog 2 (3 * M) : ℝ) + (counterBits m_sim : ℝ) + (Nat.clog 2 (m_sim + 2) : ℝ) + 1) ≤
          (2 : ℝ) ^ 15 * L_X * L_ξ * ((M : ℝ) + 1) := by
        linarith only [hsum, hLX_le, hLξ_le, hM_le, h1_le]
      exact hcomb.trans (mul_le_mul_of_nonneg_left hM1_le_P (by nlinarith only [hLL_ge1]))
    have hinner_work :
        (4 * (perCallGates : ℝ) + 4 * (perCallOracles : ℝ) +
          4 * ((n : ℝ) * (K : ℝ) + 1) * ((B_blk : ℝ) * (h_avg : ℝ)) + 32 * ((M : ℝ) + (P_comp : ℝ)) +
          32 * ((Nat.clog 2 (N_cnt + 1) : ℝ) + (Nat.clog 2 B_blk : ℝ) + (Nat.clog 2 h_avg : ℝ) +
            (Nat.clog 2 (3 * M) : ℝ) + (counterBits m_sim : ℝ) + (Nat.clog 2 (m_sim + 2) : ℝ) + 1)) ≤
        (2 : ℝ) ^ 56 * L_X * L_ξ * P_base := by
      have h1 : 4 * (perCallGates : ℝ) + 4 * (perCallOracles : ℝ) ≤
          4 * L_X * L_ξ * ((perCallGates : ℝ) + (perCallOracles : ℝ)) := by
        nlinarith only [hLL_ge1, Nat.cast_nonneg (α := ℝ) perCallGates, Nat.cast_nonneg (α := ℝ) perCallOracles]
      have h2 : 4 * ((n : ℝ) * (K : ℝ) + 1) * ((B_blk : ℝ) * (h_avg : ℝ)) ≤
          (2 : ℝ) ^ 35 * L_X * L_ξ * (((n : ℝ) * (K : ℝ) + 1) * L_X ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hBh_le (show 0 ≤ 4 * ((n : ℝ) * (K : ℝ) + 1) by positivity)
        have hnn : 0 ≤ ((n : ℝ) * (K : ℝ) + 1) * L_X ^ 2 := by positivity
        nlinarith only [hLL_ge1, hmul, hnn]
      have h12 : 4 * L_X * L_ξ * ((perCallGates : ℝ) + (perCallOracles : ℝ)) +
          (2 : ℝ) ^ 35 * L_X * L_ξ * (((n : ℝ) * (K : ℝ) + 1) * L_X ^ 2) ≤
          (2 : ℝ) ^ 35 * L_X * L_ξ * P_base := by
        dsimp only [P_base]
        have hLL : 0 ≤ L_X * L_ξ := by linarith only [hLL_ge1]
        have hnn1 : 0 ≤ (perCallGates : ℝ) + (perCallOracles : ℝ) := by positivity
        have hnn2 : 0 ≤ ((n : ℝ) * (K : ℝ) + 1) * L_X ^ 2 := by positivity
        nlinarith only [hLL, hnn1, hnn2, hM1]
      have hLLP_nn : 0 ≤ L_X * L_ξ * P_base := by nlinarith only [hLL_ge1, hP_nn]
      linarith only [h1, h2, h12, hMP_le, hoverhead, hLLP_nn]
    have hbit_le : ((T * p_bits : ℕ) : ℝ) + ((step2BitOps : ℕ) : ℝ) + ((postBitOps : ℕ) : ℝ) ≤
        (2 : ℝ) ^ 32 * (M : ℝ) * L_X ^ 3 * L_ξ ^ 2 * P_base := by
      dsimp only [step2BitOps, postBitOps]; push_cast
      have h1 : (T : ℝ) * (p_bits : ℝ) ≤ 1000 * L_X * L_ξ := by
        calc (T : ℝ) * (p_bits : ℝ) ≤ (5 * L_X) * (200 * L_ξ) :=
              mul_le_mul hbds.hT_le hbds.hp_le (Nat.cast_nonneg _) (by linarith only [hLX8])
          _ = 1000 * L_X * L_ξ := by ring
      have h2 : (T : ℝ) * (M : ℝ) * (p_bits : ℝ) ≤ 1000 * (M : ℝ) * L_X * L_ξ := by
        linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) M)]
      have hw_sq : (w_ram : ℝ) * (w_ram : ℝ) ≤ 4840000 * L_X ^ 2 * L_ξ ^ 2 := by
        have h1' := mul_le_mul hbds.hw_le hbds.hw_le (Nat.cast_nonneg _) (by nlinarith only [hLX8, hLξ8])
        linarith only [h1', show (2200 * L_X * L_ξ) * (2200 * L_X * L_ξ) = 4840000 * L_X ^ 2 * L_ξ ^ 2 by ring]
      have hclog_max2M : (Nat.clog 2 (max 2 M) : ℝ) ≤ 2 * (M : ℝ) := by
        have hnat : Nat.clog 2 (max 2 M) ≤ 2 * M := (sharp_clog2_le_self (max 2 M)).trans (by omega)
        exact_mod_cast hnat
      have hM_le_P : (M : ℝ) ≤ P_base := by
        dsimp only [P_base]
        have hnn : 0 ≤ (perCallGates : ℝ) + (perCallOracles : ℝ) + ((n : ℝ) * (K : ℝ) + 1) * L_X ^ 2 + 1 := by positivity
        linarith only [hnn]
      have hL32 : (1 : ℝ) ≤ L_X ^ 3 * L_ξ ^ 2 := by
        have h1' : (1 : ℝ) ≤ L_X ^ 3 := one_le_pow₀ (by linarith only [hLX8])
        have h2' : (1 : ℝ) ≤ L_ξ ^ 2 := one_le_pow₀ (by linarith only [hLξ8])
        nlinarith only [h1', h2']
      have hpost_inner :
          112 * (w_ram : ℝ) * (w_ram : ℝ) + 34 * (w_ram : ℝ) + 3 * (Nat.clog 2 (max 2 M) : ℝ) + 6 ≤
          (2 : ℝ) ^ 31 * L_X ^ 3 * L_ξ ^ 2 * P_base := by
        have ha : L_X ^ 2 * L_ξ ^ 2 ≤ L_X ^ 3 * L_ξ ^ 2 * P_base := by
          have h1' : L_X ^ 2 * L_ξ ^ 2 ≤ L_X ^ 3 * L_ξ ^ 2 := by
            have hnn : 0 ≤ L_X ^ 2 * L_ξ ^ 2 := by positivity
            nlinarith only [hLX8, hnn]
          have hnn : 0 ≤ L_X ^ 3 * L_ξ ^ 2 := by positivity
          nlinarith only [h1', hP1, hnn]
        have hb : L_X * L_ξ ≤ L_X ^ 3 * L_ξ ^ 2 * P_base := by
          have h1' : L_X * L_ξ ≤ L_X ^ 2 * L_ξ ^ 2 := by nlinarith only [hLL_ge1]
          exact h1'.trans ha
        have hc : (M : ℝ) ≤ L_X ^ 3 * L_ξ ^ 2 * P_base := by
          nlinarith only [hL32, hM_le_P, hM1]
        have hd : (1 : ℝ) ≤ L_X ^ 3 * L_ξ ^ 2 * P_base := by nlinarith only [hL32, hP1]
        have hnn_rhs : 0 ≤ L_X ^ 3 * L_ξ ^ 2 * P_base := by linarith only [hd]
        linarith only [hw_sq, hbds.hw_le, hclog_max2M, ha, hb, hc, hd, hnn_rhs]
      have h3 : (M : ℝ) * (112 * (w_ram : ℝ) * (w_ram : ℝ) + 34 * (w_ram : ℝ) +
          3 * (Nat.clog 2 (max 2 M) : ℝ) + 6) ≤ (2 : ℝ) ^ 31 * (M : ℝ) * L_X ^ 3 * L_ξ ^ 2 * P_base := by
        have hmul := mul_le_mul_of_nonneg_left hpost_inner (Nat.cast_nonneg (α := ℝ) M)
        linarith only [hmul]
      have hdom : (M : ℝ) * L_X * L_ξ ≤ (M : ℝ) * L_X ^ 3 * L_ξ ^ 2 * P_base := by
        have h1' : (1 : ℝ) ≤ L_X ^ 2 * L_ξ * P_base := by
          have hLX2 : (1 : ℝ) ≤ L_X ^ 2 := by nlinarith only [hLX8]
          have h2' : (1 : ℝ) ≤ L_X ^ 2 * L_ξ := by nlinarith only [hLX2, hLξ8]
          nlinarith only [h2', hP1]
        have hnn : 0 ≤ (M : ℝ) * L_X * L_ξ := by nlinarith only [hM1, hLL_ge1]
        have hmul := mul_le_mul_of_nonneg_left h1' hnn
        linarith only [hmul, show (M : ℝ) * L_X * L_ξ * (L_X ^ 2 * L_ξ * P_base) =
          (M : ℝ) * L_X ^ 3 * L_ξ ^ 2 * P_base by ring]
      have hdom0 : L_X * L_ξ ≤ (M : ℝ) * L_X * L_ξ := by nlinarith only [hM1, hLL_ge1]
      have hnn_rhs : 0 ≤ (M : ℝ) * L_X ^ 3 * L_ξ ^ 2 * P_base := by
        have hnn : 0 ≤ (M : ℝ) * L_X * L_ξ := by nlinarith only [hM1, hLL_ge1]
        linarith only [hnn, hdom]
      linarith only [h1, h2, h3, hdom, hdom0, hnn_rhs]
    have hwork_R : (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
        ((T * p_bits : ℕ) : ℝ) + ((step2BitOps : ℕ) : ℝ) + ((postBitOps : ℕ) : ℝ) +
        ((N_calls : ℝ) * (4 * (perCallGates : ℝ) + 4 * (perCallOracles : ℝ) +
          4 * ((n : ℝ) * (K : ℝ) + 1) * ((B_blk : ℝ) * (h_avg : ℝ)) + 32 * ((M : ℝ) + (P_comp : ℝ)) +
          32 * ((Nat.clog 2 (N_cnt + 1) : ℝ) + (Nat.clog 2 B_blk : ℝ) + (Nat.clog 2 h_avg : ℝ) +
            (Nat.clog 2 (3 * M) : ℝ) + (counterBits m_sim : ℝ) + (Nat.clog 2 (m_sim + 2) : ℝ) + 1))) := by
      have hcast : (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          (((0 + 0 + T * p_bits) + (step2Gates + step2Oracles + (step2BitOps + postBitOps)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hwork_nat
      refine hcast.trans_eq ?_
      dsimp only [step2Gates, step2Oracles]; push_cast; ring
    have hprod_main : (N_calls : ℝ) * ((2 : ℝ) ^ 56 * L_X * L_ξ * P_base) ≤
        (2 : ℝ) ^ 117 * (M : ℝ) * L_X ^ 3 * L_ξ ^ 2 * P_base := by
      calc (N_calls : ℝ) * ((2 : ℝ) ^ 56 * L_X * L_ξ * P_base)
          ≤ ((2 : ℝ) ^ 61 * (M : ℝ) * L_X ^ 2 * L_ξ) * ((2 : ℝ) ^ 56 * L_X * L_ξ * P_base) :=
            mul_le_mul_of_nonneg_right hNcalls_le (by nlinarith only [hLL_ge1, hP_nn])
        _ = (2 : ℝ) ^ 117 * (M : ℝ) * L_X ^ 3 * L_ξ ^ 2 * P_base := by ring
    have hq_step : (N_calls : ℝ) * (4 * (perCallGates : ℝ) + 4 * (perCallOracles : ℝ) +
          4 * ((n : ℝ) * (K : ℝ) + 1) * ((B_blk : ℝ) * (h_avg : ℝ)) + 32 * ((M : ℝ) + (P_comp : ℝ)) +
          32 * ((Nat.clog 2 (N_cnt + 1) : ℝ) + (Nat.clog 2 B_blk : ℝ) + (Nat.clog 2 h_avg : ℝ) +
            (Nat.clog 2 (3 * M) : ℝ) + (counterBits m_sim : ℝ) + (Nat.clog 2 (m_sim + 2) : ℝ) + 1)) ≤
        (2 : ℝ) ^ 117 * (M : ℝ) * L_X ^ 3 * L_ξ ^ 2 * P_base :=
      (mul_le_mul_of_nonneg_left hinner_work (Nat.cast_nonneg N_calls)).trans hprod_main
    unfold sharpRetainedStageWorkConst
    have hbase_nn : 0 ≤ (M : ℝ) * L_X ^ 3 * L_ξ ^ 2 * P_base :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hM1]) (pow_nonneg (by linarith only [hLX8]) 3))
        (sq_nonneg L_ξ)) hP_nn
    linarith only [hwork_R, hbit_le, hq_step, hbase_nn]

/-- **Stage Pure Clifford+T Gate Bound** (separate from classical Word-RAM work). -/
theorem sharpRetainedStageCosted_gates_le {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
                        ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ) :
    ∀ τ : (sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits).Transcript,
      (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
        sharpRetainedStageWorkConst * (M : ℝ) * (paperLog (X : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))) ^ 2 *
          ((perCallGates : ℝ) + (perCallOracles : ℝ) +
            ((n : ℝ) * (K : ℝ) + 1) * (paperLog (X : ℝ)) ^ 2 + (M : ℝ) + 1) := fun τ => by
  have hgw : CostedBatchProtocol.transcriptGates τ ≤ CostedBatchProtocol.transcriptWork τ := by
    unfold CostedBatchProtocol.transcriptWork; omega
  exact (Nat.cast_le.mpr hgw).trans
    (sharpRetainedStageCosted_work_le hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits τ)

/-- **Stage Data-vs-Auxiliary Wire Separation & Sharp Extra-Width Bound (`Item 08`):**
    1. Every transcript has `transcriptPeakQubits τ ≤ sp.dataQubits + sp.extraAuxQubits` (exact `ℕ`),
    2. `sp.dataQubits ≤ 2^33 * (n * K) * (paperLog X)^2`,
    3. `sp.extraAuxQubits ≤ 2^54 * (auxQubits + M + paperLog (max 2 (M * X / ξ_stage)))`
       — ZERO `T * M * clog(N + 1)` and ZERO `M * log²(M / ε)`! -/
theorem sharpRetainedStageCosted_space_le {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
                        ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ) :
    let sp := sharpRetainedStageSpaceOf n M K X auxQubits ξ_stage
    (∀ τ : (sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits).Transcript,
      CostedBatchProtocol.transcriptPeakQubits τ ≤ sp.dataQubits + sp.extraAuxQubits) ∧
    (sp.dataQubits : ℝ) ≤ sharpRetainedDataQubitConst * (((n * K : ℕ) : ℝ) * (paperLog (X : ℝ)) ^ 2) ∧
    (sp.extraAuxQubits : ℝ) ≤ sharpRetainedExtraAuxConst *
      ((auxQubits : ℝ) + (M : ℝ) + paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))) := by
  intro sp
  by_cases hξ1 : 1 ≤ ξ_stage
  · have hsp : sp = ⟨0, 0, 0⟩ := by dsimp only [sp, sharpRetainedStageSpaceOf]; exact dite_eq_left hξ1
    refine ⟨?_, ?_, ?_⟩
    · have hdef : sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
          perCallGates perCallOracles auxQubits = .halt σ 0 0 := by
        unfold sharpRetainedStageCosted; exact dite_eq_left hξ1
      generalize sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits = P at hdef ⊢
      subst hdef; intro τ; rcases τ with ⟨⟩; exact Nat.zero_le _
    · rw [hsp]; simp only [Nat.cast_zero]
      have := sharpRetainedDataQubitConst_ge_one; have := paperLog_pos (X : ℝ); positivity
    · rw [hsp]; simp only [SharpRetainedSpaceBreakdown.extraAuxQubits, add_zero, Nat.cast_zero]
      have := sharpRetainedExtraAuxConst_ge_one
      have := paperLog_pos (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage)); positivity
  · have hξ_lt1 : ξ_stage < 1 := lt_of_not_ge hξ1
    let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
    let T : ℕ := keepSteps (X : ℝ)
    let h_avg : ℕ := Nat.ceil (20 * (T : ℝ) / η)
    let B_blk : ℕ := Nat.ceil (1 + 65536 * (T : ℝ))
    let b_star : ℝ := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
    let N_cnt : ℕ := keepCounterCutoff T b_star
    let P_comp : ℕ := sharpCompCutoff M T ξ_stage
    let α_max : ℝ := 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2
    let r_sim : ℕ := max 1 (Nat.ceil (2 * α_max))
    let m_sim : ℕ := max 1 (Nat.ceil (2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))))
    let K_p : ℝ := (T : ℝ) + 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage +
      42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage
    let p_extra : ℕ := max 1 (Nat.clog 2 (Nat.ceil K_p))
    let p_bits : ℕ := 8 * T + p_extra
    let w_ram : ℕ := sharpRamWordBits T p_bits N_cnt
    set L_X : ℝ := paperLog (X : ℝ)
    set L_ξ : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))
    have hbds : SharpRetainedParamBounds M X T h_avg B_blk b_star N_cnt P_comp α_max r_sim m_sim
        p_bits w_ram ξ_stage L_X L_ξ :=
      sharp_retained_stage_param_bounds hM hX256 hξ hξ_lt1
    have hsp_eq : sp = sharpStageSpaceBreakdown n M K T h_avg B_blk m_sim auxQubits ξ_stage := by
      dsimp only [sp, sharpRetainedStageSpaceOf]; exact dite_eq_right hξ1
    refine ⟨?_, ?_, ?_⟩
    · have hdef : sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
          perCallGates perCallOracles auxQubits =
          sharpRetainedStageCore hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
            perCallGates perCallOracles auxQubits := by
        unfold sharpRetainedStageCosted; exact dite_eq_right hξ1
      generalize sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits = P at hdef ⊢
      subst hdef; intro τ
      rw [hsp_eq]
      have hall : ∀ τ' : (sharpRetainedStageCore hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
          perCallGates perCallOracles auxQubits).Transcript,
          CostedBatchProtocol.transcriptPeakQubits τ' ≤
            (sharpStageSpaceBreakdown n M K T h_avg B_blk m_sim auxQubits ξ_stage).totalPeakQubits := by
        unfold sharpRetainedStageCore; dsimp only; intro τ'
        refine measure_transcriptPeakQubits_le _ _ _ _ _ _ _ _ (Nat.zero_le _) (fun c τ₂ => ?_) τ'
        generalize keepCrossing T b_star _ = opt at τ₂
        cases opt with
        | none => rcases τ₂ with ⟨⟩; exact Nat.zero_le _
        | some j_star => exact le_of_eq (singleStep_transcriptPeakQubits _ _ _ _ _ _ _ _ τ₂)
      exact hall τ
    · -- Data register width `≤ 2^33 * (n * K) * L_X^2`
      rw [hsp_eq]
      dsimp only [sharpStageSpaceBreakdown, sharpRetainedDataQubitConst]
      rw [Nat.cast_mul, Nat.cast_mul]
      have hBh_le : (B_blk : ℝ) * (h_avg : ℝ) ≤ (2 : ℝ) ^ 33 * L_X ^ 2 := by
        calc (B_blk : ℝ) * (h_avg : ℝ) ≤ ((2 : ℝ) ^ 19 * L_X) * ((2 : ℝ) ^ 14 * L_X) :=
              mul_le_mul hbds.hB_le hbds.hh_le (Nat.cast_nonneg _) (by linarith only [hbds.hLX8])
          _ = (2 : ℝ) ^ 33 * L_X ^ 2 := by ring
      have hmul := mul_le_mul_of_nonneg_right hBh_le (Nat.cast_nonneg (α := ℝ) (n * K))
      linarith only [hmul]
    · -- Extra auxiliary width `≤ 2^54 * (auxQubits + M + L_ξ)` (ZERO `M * log`!)
      rw [hsp_eq]
      dsimp only [SharpRetainedSpaceBreakdown.extraAuxQubits, sharpStageSpaceBreakdown,
        sharpRetainedExtraAuxConst]
      push_cast
      have hLξ8 : 8 ≤ L_ξ := by linarith only [hbds.hLX8, hbds.hLX_le_Lξ]
      have hMnn : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
      have haux_nn : 0 ≤ (auxQubits : ℝ) := Nat.cast_nonneg auxQubits
      have hclog3M : (Nat.clog 2 (3 * M) : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast sharp_clog2_le_self (3 * M)
      have hm1 : (1 : ℝ) ≤ (m_sim : ℝ) := by rw [← Nat.cast_one]; exact Nat.cast_le.mpr (le_max_left 1 _)
      have hcb_m : (counterBits m_sim : ℝ) ≤ (2 : ℝ) ^ 9 * L_ξ := by
        calc (counterBits m_sim : ℝ) ≤ 2 * paperLog (2 * (m_sim : ℝ)) := counterBits_le_two_mul_paperLog m_sim
          _ ≤ 2 * (2 * (m_sim : ℝ)) :=
              mul_le_mul_of_nonneg_left (sharp_paperLog_le_self (by linarith only [hm1])) (by norm_num)
          _ ≤ (2 : ℝ) ^ 9 * L_ξ := by linarith only [hbds.hm_le]
      have hclog_m2 : (Nat.clog 2 (m_sim + 2) : ℝ) ≤ (2 : ℝ) ^ 8 * L_ξ := by
        have h1 : (Nat.clog 2 (m_sim + 2) : ℝ) ≤ ((m_sim + 2 : ℕ) : ℝ) := by
          exact_mod_cast sharp_clog2_le_self (m_sim + 2)
        push_cast at h1; linarith only [h1, hbds.hm_le, hLξ8]
      have hB_Lξ : (Nat.clog 2 B_blk : ℝ) ≤ 40 * L_ξ := by linarith only [hbds.hclog_B, hbds.hLX_le_Lξ]
      have hh_Lξ : (Nat.clog 2 h_avg : ℝ) ≤ 30 * L_ξ := by linarith only [hbds.hclog_h, hbds.hLX_le_Lξ]
      linarith only [hbds.hP_le, hclog3M, hB_Lξ, hh_Lξ, hcb_m, hclog_m2, hLξ8, hMnn, haux_nn]

end SharpRetainedStage

section SharpRetainedMain2

open scoped Matrix.Norms.L2Operator
open WUP.Foundations.CostedBatchProtocol

private lemma sharp_nat_sup_cast_le {α : Type} [Fintype α] (f : α → ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ a : α, (f a : ℝ) ≤ B) : ((Finset.univ.sup f : ℕ) : ℝ) ≤ B := by
  have hnat : Finset.univ.sup f ≤ ⌊B⌋₊ := Finset.sup_le fun a _ => Nat.le_floor (hf a)
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hB)

/-- Opaque top-level lifted sharp retained-batch stage on `QubitVec n`. -/
private def sharpRetainedStageLifted {n M K D B_r : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X)
    (hB : (Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) *
      Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) * K ≤ B_r)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ) :
    CostedBatchProtocol (QubitVec n) (PeelingSigns M) B_r :=
  costedLiftBlock K hB
    (sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits)

/-- Matching base Theorem A.1 ideal retained-batch stage Markov kernel on `QubitVec n`. -/
private def sharpRetainedIdealStageK {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (X : ℕ)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ρ : MState (QubitVec n)) : ProbDistribution (PeelingSigns M) :=
  let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
  let T := keepSteps (X : ℝ)
  let h_avg := Nat.ceil (20 * (T : ℝ) / η)
  let B_blk := Nat.ceil (1 + 65536 * (T : ℝ))
  let b_star := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
  let N_cnt := keepCounterCutoff T b_star
  let R := fun i => (1 / 2 : ℝ) • compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
  avgOutputLaw (keepSeedStageProto h_avg B_blk T N_cnt R b_star σ)
    (keepSeedStageProto_meas h_avg B_blk T N_cnt R b_star σ) (ρ ⊗ᴹ^ K)

private lemma sharpRetainedIdealStageK_contract {n M L K D : ℕ} {w : ℝ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (hw0 : 0 < w) (hw2 : w ≤ 2) (X : ℕ) (hX256 : 256 ≤ X) (hXM : M ≤ X)
    (hK_bd : 256 * Real.logb 2 ((2 : ℕ) : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
    (ρ : MState (QubitVec n)) (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ)
    (hcp : ∀ i : Fin M, ∃ π : ProbDistribution (Fin D × (Fin K → QubitVec n)),
      probMap Prod.fst π = (samplerPOVM (V i) (hV i)).measure (ρ ⊗ᴹ^ K) ∧
      probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
      probEvent π (fun p => 1 / (2 * Real.sqrt (K : ℝ)) < |z p.1 - copyAvgEig K (O i) p.2|) ≤ 1 / (X : ℝ))
    (p_mid : Fin M → ℝ) (Δ : ℝ) (hΔ : Δ = w / (4 * ((L : ℝ) + 1))) (k : ℕ) (σ : PeelingSigns M) :
    let p_read : Fin M → ProbDistribution (Fin D) := fun i => (samplerPOVM (V i) (hV i)).measure (ρ ⊗ᴹ^ K)
    probExpect (sharpRetainedIdealStageK X V hV z p_mid Δ k σ ρ)
      (fun σ' => stagePotential p_read z p_mid Δ (k + 1) (signsToReal σ')) ≤
      stagePotential p_read z p_mid Δ k (signsToReal σ) / ((2 ^ 1 : ℕ) : ℝ) + 66 * (M : ℝ) / (X : ℝ) := by
  subst hΔ; intro p_read; unfold sharpRetainedIdealStageK; rw [pow_one]
  exact mistake_contraction_step_retained hM hw0 hw2 (q := 2) le_rfl hX256 hXM hK_bd
    ρ O hO p_read z hcp p_mid k σ _
    (fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one _ _ _ _ _) i).1)
    (fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one _ _ _ _ _) i).2)
    (fun i => compiledEffect_exp_val_eq_stageAlarmProb V hV _ _ _ _ _ _ i)

private lemma sharpRetainedIdealPathLaw_fail_le {n M : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (W_of : Fin (peelingLevels ε) → Type)
    [∀ j, Fintype (W_of j)] [∀ j, DecidableEq (W_of j)] [∀ j, Zero (W_of j)]
    (D_of : Fin (peelingLevels ε) → ℕ) [∀ j, NeZero (D_of j)]
    (V_of : (j : Fin (peelingLevels ε)) → Fin M →
      Matrix ((W_of j × Fin (D_of j)) × (Fin (peelingK M 1 j.val (peelingLevels ε - 1 - j.val)) → QubitVec n))
        ((W_of j × Fin (D_of j)) × (Fin (peelingK M 1 j.val (peelingLevels ε - 1 - j.val)) → QubitVec n)) ℂ)
    (hV_of : ∀ j i, V_of j i ∈ Matrix.unitaryGroup _ ℂ)
    (z_of : (j : Fin (peelingLevels ε)) → Fin (D_of j) → ℝ)
    (hcp_of : ∀ (j : Fin (peelingLevels ε)) (ρ : MState (QubitVec n)) (i : Fin M),
      let l := peelingLevels ε - 1 - j.val
      ∃ π : ProbDistribution (Fin (D_of j) × (Fin (peelingK M 1 j.val l) → QubitVec n)),
        probMap Prod.fst π = (samplerPOVM (V_of j i) (hV_of j i)).measure (ρ ⊗ᴹ^ peelingK M 1 j.val l) ∧
        probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent π (fun p => 1 / (2 * Real.sqrt (peelingK M 1 j.val l : ℝ)) <
            |z_of j p.1 - copyAvgEig (peelingK M 1 j.val l) (O i) p.2|) ≤
          1 / (peelingX M l : ℝ))
    (ρ : MState (QubitVec n)) :
    probEvent
      (pathLaw (peelingLevels ε) (fun j hist => markovChainLaw (fun _ => true)
        (peelingStages M 1 (peelingLevels ε - 1 - j.val)) (fun k σ =>
          sharpRetainedIdealStageK (peelingX M (peelingLevels ε - 1 - j.val)) (V_of j) (hV_of j) (z_of j)
            (peelingMidAt j.val hist) (peelingDelta M 1 j.val (peelingLevels ε - 1 - j.val)) k.val σ ρ)))
      (fun traj => ∃ i : Fin M, ε < |peelingMidAt (peelingLevels ε) traj i - ρ.exp_val (O i)|) ≤
      1 / (10 * (M : ℝ) ^ 2) := by
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  let p_read : (j : Fin (peelingLevels ε)) → Fin M → ProbDistribution (Fin (D_of j)) := fun j i =>
    (samplerPOVM (V_of j i) (hV_of j i)).measure (ρ ⊗ᴹ^ peelingK M 1 j.val (peelingLevels ε - 1 - j.val))
  refine peeling_multi_level_fail_le hM hε0 le_rfl (fun j => kq_le_peelingAExp h1_le_max _)
    ρ O hO (fun j => Fin (D_of j)) p_read z_of
    (fun j => hcp_of j ρ)
    (fun j hist k σ => sharpRetainedIdealStageK (peelingX M (peelingLevels ε - 1 - j.val)) (V_of j) (hV_of j) (z_of j)
      (peelingMidAt j.val hist) (peelingDelta M 1 j.val (peelingLevels ε - 1 - j.val)) k.val σ ρ) ?_
  intro j hist k σ
  let l := peelingLevels ε - 1 - j.val
  have hw := peelingLevels_width_bounds hε0 j.isLt
  have hX_bd := peelingX_ge_bounds M l
  have hK_bd := peelingK_bounds hε0 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)
  have hK_bd' : 256 * Real.logb 2 ((2 : ℕ) : ℝ) ≤
      (peelingK M 1 j.val l : ℝ) * (peelingWidth j.val / (4 * ((peelingStages M 1 l : ℝ) + 1))) ^ 2 := by
    simpa only [peelingDelta, pow_one] using hK_bd.2.1
  exact sharpRetainedIdealStageK_contract (L := peelingStages M 1 l) hM hw.2.1 hw.2.2
    (peelingX M l) hX_bd.2.1 hX_bd.2.2 hK_bd' ρ O hO (V_of j) (hV_of j) (z_of j)
    (hcp_of j ρ) (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) rfl k.val σ

/-- Per-level sharp data-width bound (`O(n (paperLog M)^4 / ε^2)`) and sharp extra-auxiliary
    width bound (`O(S + M + paperLog (M / ε))`, ZERO `M * log²(M / ε)`!). -/
private lemma sharp_retained_level_widths_le {n M a S : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (sk : SolovayKitaevSpec) (j : Fin (peelingLevels ε))
    (haux :
      let l := peelingLevels ε - 1 - j.val
      ((projectivePhaseResources n M (peelingKExp M 1 j.val l) (peelingAExp M l) a S 0 sk).auxQubits : ℝ) ≤
        75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε))) :
    let l := peelingLevels ε - 1 - j.val
    let K_j := peelingK M 1 j.val l
    let X_l := peelingX M l
    let ξ_j := stageTVBudget M 1 ε j
    let res := projectivePhaseResources n M (peelingKExp M 1 j.val l) (peelingAExp M l) a S 0 sk
    sharpRetainedDataQubitConst * (((n * K_j : ℕ) : ℝ) * (paperLog (X_l : ℝ)) ^ 2) ≤
      (2 : ℝ) ^ (87 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) ∧
    sharpRetainedExtraAuxConst * ((res.auxQubits : ℝ) + (M : ℝ) + paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j))) ≤
      (2 : ℝ) ^ (70 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) := by
  intro l K_j X_l ξ_j res
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  let a₀ : ℝ := ((12 + 3 * Nat.clog 2 M : ℕ) : ℝ)
  have ha0_bd := peelingAExp_paperLog_bounds hM 0
  have ha0_ge1 : 1 ≤ a₀ := ha0_bd.1
  have ha0_ub : a₀ ≤ 18 * paperLog (M : ℝ) := ha0_bd.2.1
  have ha_eq : (peelingAExp M l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.1
  have hPLX : paperLog (X_l : ℝ) = a₀ + (l : ℝ) :=
    (peelingAExp_paperLog_bounds hM l).2.2.2.trans ha_eq
  have hK_ub : (K_j : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 := by
    have h1 := (peelingK_bounds hε0 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)).2.2
    simpa [K_j, l, ha_eq] using h1
  have hgp := (geom_poly_sum_bound (d := 4) (by omega) ha0_ge1 (peelingLevels ε)).2.2.1 l
  constructor
  · have ht1 : ((n * K_j : ℕ) : ℝ) * (paperLog (X_l : ℝ)) ^ 2 ≤
        (18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) := by
      rw [Nat.cast_mul, hPLX]
      calc (n : ℝ) * (K_j : ℝ) * (a₀ + (l : ℝ)) ^ 2
          ≤ (n : ℝ) * (18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2) * (a₀ + (l : ℝ)) ^ 2 := by gcongr
        _ = 18504 * (n : ℝ) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 4) / ε ^ 2 := by ring
        _ ≤ 18504 * (n : ℝ) * ((40 : ℝ) ^ 4 * a₀ ^ 4) / ε ^ 2 := by gcongr
        _ ≤ 18504 * (n : ℝ) * ((40 : ℝ) ^ 4 * (18 * paperLog (M : ℝ)) ^ 4) / ε ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) ha0_ub 4; gcongr
        _ = (18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) := by ring
    unfold sharpRetainedDataQubitConst
    have hcoef : (2 : ℝ) ^ (33 : ℕ) * (18504 * 40 ^ 4 * 18 ^ 4 : ℝ) ≤ (2 : ℝ) ^ (87 : ℕ) := by norm_num
    have hnn : 0 ≤ (n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 := by positivity
    calc (2 : ℝ) ^ (33 : ℕ) * (((n * K_j : ℕ) : ℝ) * (paperLog (X_l : ℝ)) ^ 2)
        ≤ (2 : ℝ) ^ (33 : ℕ) * ((18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2)) :=
          mul_le_mul_of_nonneg_left ht1 (by norm_num)
      _ = ((2 : ℝ) ^ (33 : ℕ) * (18504 * 40 ^ 4 * 18 ^ 4 : ℝ)) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) := by ring
      _ ≤ (2 : ℝ) ^ (87 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef hnn
  · have ht3 := stageLogArg_noQ_le_paperLog_Meps hM hε0 hε1 hMeps2 j
    dsimp only [res, X_l, ξ_j, l] at haux ht3 ⊢
    unfold sharpRetainedExtraAuxConst
    have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hL0 : (0 : ℝ) ≤ paperLog ((M : ℝ) / ε) := (paperLog_ge_one _).trans' zero_le_one
    have hsum : (res.auxQubits : ℝ) + (M : ℝ) + paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j)) ≤
        (2 : ℝ) ^ (16 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) := by
      linarith only [haux, ht3, hS0, hM0, hL0]
    have h70 : (2 : ℝ) ^ (54 : ℕ) * (2 : ℝ) ^ (16 : ℕ) = (2 : ℝ) ^ (70 : ℕ) := by norm_num
    calc (2 : ℝ) ^ (54 : ℕ) * ((res.auxQubits : ℝ) + (M : ℝ) + paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j)))
        ≤ (2 : ℝ) ^ (54 : ℕ) * ((2 : ℝ) ^ (16 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε))) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = (2 : ℝ) ^ (70 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) := by rw [← mul_assoc, h70]

private lemma sharp_retained_single_run_of_samplers {n M a S : ℕ} {ε : ℝ}
    (_hn : 1 ≤ n) (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (sk : SolovayKitaevSpec)
    (W_of : Fin (peelingLevels ε) → Type)
    [∀ j, Fintype (W_of j)] [∀ j, DecidableEq (W_of j)] [∀ j, Zero (W_of j)]
    (D_of : Fin (peelingLevels ε) → ℕ) [∀ j, NeZero (D_of j)]
    (V_of : (j : Fin (peelingLevels ε)) → Fin M →
      Matrix ((W_of j × Fin (D_of j)) × (Fin (peelingK M 1 j.val (peelingLevels ε - 1 - j.val)) → QubitVec n))
        ((W_of j × Fin (D_of j)) × (Fin (peelingK M 1 j.val (peelingLevels ε - 1 - j.val)) → QubitVec n)) ℂ)
    (hV_of : ∀ j i, V_of j i ∈ Matrix.unitaryGroup _ ℂ)
    (z_of : (j : Fin (peelingLevels ε)) → Fin (D_of j) → ℝ)
    (hcp_of : ∀ (j : Fin (peelingLevels ε)) (ρ : MState (QubitVec n)) (i : Fin M),
      let l := peelingLevels ε - 1 - j.val
      ∃ π : ProbDistribution (Fin (D_of j) × (Fin (peelingK M 1 j.val l) → QubitVec n)),
        probMap Prod.fst π = (samplerPOVM (V_of j i) (hV_of j i)).measure (ρ ⊗ᴹ^ peelingK M 1 j.val l) ∧
        probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent π (fun p => 1 / (2 * Real.sqrt (peelingK M 1 j.val l : ℝ)) <
            |z_of j p.1 - copyAvgEig (peelingK M 1 j.val l) (O i) p.2|) ≤
          1 / (peelingX M l : ℝ))
    (hgate_of : ∀ j : Fin (peelingLevels ε),
      let l := peelingLevels ε - 1 - j.val
      ((projectivePhaseResources n M (peelingKExp M 1 j.val l) (peelingAExp M l) a S 0 sk).cliffordTGates : ℝ) ≤
        sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
          ((peelingK M 1 j.val l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M 1 j.val l : ℝ) * (M : ℝ) * (S : ℝ)) *
          (paperLog (max 2 ((M : ℝ) * (peelingK M 1 j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
            (peelingX M l : ℝ) / ε))) ^ (sk.polyDeg + 3))
    (haux_of : ∀ j : Fin (peelingLevels ε),
      let l := peelingLevels ε - 1 - j.val
      ((projectivePhaseResources n M (peelingKExp M 1 j.val l) (peelingAExp M l) a S 0 sk).auxQubits : ℝ) ≤
        75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε))) :
    let J := peelingLevels ε
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    ∃ (B_r dataWidth extraAuxWidth : ℕ)
      (P_r_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r)
      (idealLaw : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M)),
      (B_r : ℝ) ≤ (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2) ∧
      (∀ τ : P_r_one.Transcript,
        CostedBatchProtocol.transcriptPeakQubits τ ≤ dataWidth + extraAuxWidth) ∧
      (dataWidth : ℝ) ≤ (2 : ℝ) ^ (87 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) ∧
      (extraAuxWidth : ℝ) ≤ (2 : ℝ) ^ (70 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
          sharpRetainedStageWorkConst * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          sharpRetainedStageWorkConst * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_r_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) ∧
        probEvent (idealLaw ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2)) := by
  intro J L_gate
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  let B_r : ℕ := Finset.univ.sup (fun j : Fin J =>
    (Nat.ceil (1 + 65536 * (keepSteps (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
      Nat.ceil (20 * (keepSteps (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
      peelingK M 1 j.val (J - 1 - j.val))
  have hB_ge : ∀ j : Fin J,
      (Nat.ceil (1 + 65536 * (keepSteps (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
        Nat.ceil (20 * (keepSteps (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
        peelingK M 1 j.val (J - 1 - j.val) ≤ B_r :=
    fun j => Finset.le_sup (f := fun j : Fin J =>
      (Nat.ceil (1 + 65536 * (keepSteps (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
        Nat.ceil (20 * (keepSteps (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
        peelingK M 1 j.val (J - 1 - j.val)) (Finset.mem_univ j)
  let res_of : Fin J → ProjectivePhaseResources := fun j =>
    projectivePhaseResources n M (peelingKExp M 1 j.val (J - 1 - j.val))
      (peelingAExp M (J - 1 - j.val)) a S 0 sk
  let sp_of : Fin J → SharpRetainedSpaceBreakdown := fun j =>
    sharpRetainedStageSpaceOf n M (peelingK M 1 j.val (J - 1 - j.val))
      (peelingX M (J - 1 - j.val)) (res_of j).auxQubits (stageTVBudget M 1 ε j)
  let dataWidth : ℕ := Finset.univ.sup (fun j : Fin J => (sp_of j).dataQubits)
  let extraAuxWidth : ℕ := Finset.univ.sup (fun j : Fin J => (sp_of j).extraAuxQubits)
  let stageProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M 1 (J - 1 - j.val)) → PeelingSigns M →
      CostedBatchProtocol (QubitVec n) (PeelingSigns M) B_r := fun j hist k σ =>
    sharpRetainedStageLifted hM (peelingX M (J - 1 - j.val))
      (peelingX_ge_bounds M (J - 1 - j.val)).2.1
      (hB_ge j) (V_of j) (hV_of j) (z_of j) (peelingMidAt j.val hist)
      (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ
      (stageTVBudget M 1 ε j) (stageTVBudget_pos hM le_rfl h1_le_max j)
      (res_of j).cliffordTGates 1 (res_of j).auxQubits
  let lvlProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      CostedBatchProtocol (QubitVec n) (PeelingSigns M) B_r := fun j hist =>
    costedIterStage (fun _ => true) (peelingStages M 1 (J - 1 - j.val)) (stageProto j hist)
  let P_r_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r :=
    costedIterLevels J lvlProto
  let idealStageK : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M 1 (J - 1 - j.val)) → PeelingSigns M →
      MState (QubitVec n) → ProbDistribution (PeelingSigns M) := fun j hist k σ ρ =>
    sharpRetainedIdealStageK (peelingX M (J - 1 - j.val)) (V_of j) (hV_of j) (z_of j)
      (peelingMidAt j.val hist) (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ ρ
  let idealLaw : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M) := fun ρ =>
    pathLaw J (fun j hist => markovChainLaw (fun _ => true)
      (peelingStages M 1 (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ))
  obtain ⟨hr_b, hr_c, _⟩ := peeling_retained_resource_bounds hM hS hε0 hε1 hMeps2
  have hwork_all : ∀ τ : P_r_one.Transcript,
      (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
        sharpRetainedStageWorkConst * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13) := by
    intro τ
    let levelWork : Fin J → ℝ := fun j =>
      let l := J - 1 - j.val
      let K_j := peelingK M 1 j.val l
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M 1 ε j
      (peelingStages M 1 l : ℝ) *
        (sharpRetainedStageWorkConst * (M : ℝ) * (paperLog (X_l : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j))) ^ 2 *
          (((res_of j).cliffordTGates : ℝ) + 1 + ((n : ℝ) * (K_j : ℝ) + 1) * (paperLog (X_l : ℝ)) ^ 2 + (M : ℝ) + 1))
    have hlevel_nn : ∀ j : Fin J, 0 ≤ levelWork j := fun j => by
      dsimp only [levelWork]
      have h1 := sharpRetainedStageWorkConst_ge_one
      have h2 := (paperLog_ge_one (peelingX M (J - 1 - j.val) : ℝ)).trans' zero_le_one
      have h3 := (paperLog_ge_one (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) / stageTVBudget M 1 ε j))).trans' zero_le_one
      positivity
    have hsum : (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ ∑ j : Fin J, levelWork j := by
      refine costedIterLevels_work_real_le J lvlProto levelWork hlevel_nn (fun j hist τ_lvl => ?_) τ
      set l := J - 1 - j.val
      have hst := costedIterStage_work_real_le (fun _ => true) (peelingStages M 1 l) (stageProto j hist)
        (fun _ => sharpRetainedStageWorkConst * (M : ℝ) * (paperLog (peelingX M l : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (peelingX M l : ℝ) / stageTVBudget M 1 ε j))) ^ 2 *
          (((res_of j).cliffordTGates : ℝ) + 1 +
            ((n : ℝ) * (peelingK M 1 j.val l : ℝ) + 1) * (paperLog (peelingX M l : ℝ)) ^ 2 + (M : ℝ) + 1))
        (fun k σ τ_st => by
          have hw := costedLiftBlock_work_real_le (peelingK M 1 j.val l) (hB_ge j) _
            (sharpRetainedStageCosted_work_le hM (peelingX M l) (peelingX_ge_bounds M l).2.1
              (V_of j) (hV_of j) (z_of j) (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k.val σ
              (stageTVBudget M 1 ε j) (stageTVBudget_pos hM le_rfl h1_le_max j)
              (res_of j).cliffordTGates 1 (res_of j).auxQubits) τ_st
          exact hw.trans_eq (by push_cast; ring)) τ_lvl
      exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    exact hsum.trans (retained_single_run_work_sum_le hM hS hε0 hε1 hMeps2 sk
      sharpRetainedStageWorkConst sharpRetainedStageWorkConst_ge_one hgate_of)
  refine ⟨B_r, dataWidth, extraAuxWidth, P_r_one, idealLaw, ?_, ?_, ?_, ?_, ?_, ?_, hwork_all, ?_⟩
  · -- (1) Batch size `B_r ≤ O((paperLog M)^4 / ε^2)`
    refine sharp_nat_sup_cast_le _ (by have := paperLog_ge_one (M : ℝ); positivity) fun j => ?_
    set l := J - 1 - j.val
    have h128 : (1 / (64 * ((2 : ℕ) : ℝ)) : ℝ) = (1 / 128 : ℝ) := by norm_num
    have hh : (Nat.ceil (20 * (keepSteps (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) ≤
        1 + 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ) := by
      rw [h128]
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 20 * (keepSteps (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ))]
    have hB' : (Nat.ceil (1 + 65536 * (keepSteps (peelingX M l : ℝ) : ℝ)) : ℝ) ≤
        2 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) := by
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 + 65536 * (keepSteps (peelingX M l : ℝ) : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul hh hB' (Nat.cast_nonneg _) (by positivity))
      (Nat.cast_nonneg (peelingK M 1 j.val l))
    have hrew : (((Nat.ceil (1 + 65536 * (keepSteps (peelingX M l : ℝ) : ℝ)) *
        Nat.ceil (20 * (keepSteps (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
        peelingK M 1 j.val l : ℕ) : ℝ) =
        (Nat.ceil (20 * (keepSteps (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) *
        (Nat.ceil (1 + 65536 * (keepSteps (peelingX M l : ℝ) : ℝ)) : ℝ) *
        (peelingK M 1 j.val l : ℝ) := by push_cast; ring
    rw [hrew]; exact hmul.trans (hr_b j)
  · -- (2) Executed `transcriptCopies` bound
    intro τ
    have hsum : (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        ∑ j : Fin J, (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          (1 + 20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
          (peelingK M 1 j.val (J - 1 - j.val) : ℝ) := by
      refine costedIterLevels_copies_real_le J lvlProto
        (fun j => (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          (1 + 20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
          (peelingK M 1 j.val (J - 1 - j.val) : ℝ))
        (fun j hist τ_lvl => ?_) τ
      set l := J - 1 - j.val
      have hst := costedIterStage_copies_real_le (fun _ => true) (peelingStages M 1 l) (stageProto j hist)
        (fun _ => (1 + 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)) * (peelingK M 1 j.val l : ℝ))
        (fun k σ τ_st => costedLiftBlock_copies_real_le (peelingK M 1 j.val l) (hB_ge j) _
          (sharpRetainedStageCosted_copies_real_le hM (peelingX M l) (peelingX_ge_bounds M l).2.1
            (V_of j) (hV_of j) (z_of j) (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k.val σ
            (stageTVBudget M 1 ε j) (stageTVBudget_pos hM le_rfl h1_le_max j)
            (res_of j).cliffordTGates 1 (res_of j).auxQubits) τ_st) τ_lvl
      exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    exact hsum.trans hr_c
  · -- (3) Exact `ℕ` wire separation: `transcriptPeakQubits τ ≤ dataWidth + extraAuxWidth`
    intro τ
    refine costedIterLevels_peakQubits_le J lvlProto (dataWidth + extraAuxWidth) (fun j hist τ_lvl => ?_) τ
    refine costedIterStage_peakQubits_le (fun _ => true) (peelingStages M 1 (J - 1 - j.val))
      (stageProto j hist) (dataWidth + extraAuxWidth) (fun k σ τ_st => ?_) τ_lvl
    refine costedLiftBlock_peakQubits_le (peelingK M 1 j.val (J - 1 - j.val)) (hB_ge j) _
      (Q := dataWidth + extraAuxWidth) (fun τ_in => ?_) τ_st
    have hsp := (sharpRetainedStageCosted_space_le hM (peelingX M (J - 1 - j.val))
      (peelingX_ge_bounds M (J - 1 - j.val)).2.1 (V_of j) (hV_of j) (z_of j)
      (peelingMidAt j.val hist) (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ
      (stageTVBudget M 1 ε j) (stageTVBudget_pos hM le_rfl h1_le_max j)
      (res_of j).cliffordTGates 1 (res_of j).auxQubits).1 τ_in
    have hdat_le : (sp_of j).dataQubits ≤ dataWidth :=
      Finset.le_sup (f := fun j : Fin J => (sp_of j).dataQubits) (Finset.mem_univ j)
    have haux_le : (sp_of j).extraAuxQubits ≤ extraAuxWidth :=
      Finset.le_sup (f := fun j : Fin J => (sp_of j).extraAuxQubits) (Finset.mem_univ j)
    exact hsp.trans (Nat.add_le_add hdat_le haux_le)
  · -- (4) Data register width `dataWidth ≤ O(n (paperLog M)^4 / ε^2)`
    refine sharp_nat_sup_cast_le _ (by have := paperLog_ge_one (M : ℝ); positivity) fun j => ?_
    have hsp := (sharpRetainedStageCosted_space_le hM (peelingX M (J - 1 - j.val))
      (peelingX_ge_bounds M (J - 1 - j.val)).2.1 (V_of j) (hV_of j) (z_of j)
      (fun _ => 0) 0 0 (fun _ => true)
      (stageTVBudget M 1 ε j) (stageTVBudget_pos hM le_rfl h1_le_max j)
      (res_of j).cliffordTGates 1 (res_of j).auxQubits).2.1
    exact hsp.trans (sharp_retained_level_widths_le hM hε0 hε1 hMeps2 sk j (haux_of j)).1
  · -- (5) Sharp extra auxiliary width `extraAuxWidth ≤ O(S + M + paperLog (M / ε))` (NO `M * log²`!)
    refine sharp_nat_sup_cast_le _ (by have := (paperLog_ge_one ((M : ℝ) / ε)).trans' zero_le_one; positivity) fun j => ?_
    have hsp := (sharpRetainedStageCosted_space_le hM (peelingX M (J - 1 - j.val))
      (peelingX_ge_bounds M (J - 1 - j.val)).2.1 (V_of j) (hV_of j) (z_of j)
      (fun _ => 0) 0 0 (fun _ => true)
      (stageTVBudget M 1 ε j) (stageTVBudget_pos hM le_rfl h1_le_max j)
      (res_of j).cliffordTGates 1 (res_of j).auxQubits).2.2
    exact hsp.trans (sharp_retained_level_widths_le hM hε0 hε1 hMeps2 sk j (haux_of j)).2
  · -- (6) Separate Clifford+T gate count bound on the EXACT SAME `P_r_one`
    intro τ
    have hgw : CostedBatchProtocol.transcriptGates τ ≤ CostedBatchProtocol.transcriptWork τ := by
      unfold CostedBatchProtocol.transcriptWork; omega
    exact (Nat.cast_le.mpr hgw).trans (hwork_all τ)
  · -- (8) Uniform TV `≤ 1 / (20 M^2)` + base Theorem A.1 ideal failure `≤ 1 / (10 M^2)` for ALL `ρ`
    intro ρ
    refine ⟨?_, sharpRetainedIdealPathLaw_fail_le hM hε0 O hO W_of D_of V_of hV_of z_of hcp_of ρ⟩
    have htv := costedIterLevels_tvLe J lvlProto
      (fun j hist ρ' => markovChainLaw (fun _ => true)
        (peelingStages M 1 (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ'))
      (fun j => (peelingStages M 1 (J - 1 - j.val) : ℝ) * stageTVBudget M 1 ε j)
      (fun j hist ρ' => by
        have hlvl := costedIterStage_tvLe (fun _ => true) (peelingStages M 1 (J - 1 - j.val))
          (stageProto j hist) (fun k σ ρ'' => idealStageK j hist k σ ρ'')
          (fun _ => stageTVBudget M 1 ε j)
          (fun k σ ρ'' => costedLiftBlock_tvLe (peelingK M 1 j.val (J - 1 - j.val)) (hB_ge j) _ _
            (sharpRetainedStageCosted_tvLe hM (peelingX M (J - 1 - j.val))
              (peelingX_ge_bounds M (J - 1 - j.val)).2.1 (V_of j) (hV_of j) (z_of j)
              (peelingMidAt j.val hist) (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ
              (stageTVBudget M 1 ε j) (stageTVBudget_pos hM le_rfl h1_le_max j)
              (res_of j).cliffordTGates 1 (res_of j).auxQubits) ρ'') ρ'
        exact hlvl.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])) ρ
    exact htv.trans (sum_stageTVBudget_le hM le_rfl h1_le_max)

/-- **Unified Single-Run Sharp Retained-Batch Theorem (`H.3 · Item 08`):**
    Constructs ONE unseeded, state-independent `CostedBatchProtocol` `P_r_one` using ONLY the
    2-bank compressed run-length counter registers and certified denominator-cleared Word-RAM readout,
    and proves ALL 8 guarantees simultaneously on the SAME `P_r_one`:
    - batch size `B_r ≤ O((paperLog M)^4 / ε^2)`,
    - executed copies `≤ O((paperLog M)^5 / ε^2)`,
    - strict data-vs-auxiliary wire separation `transcriptPeakQubits τ ≤ dataWidth + extraAuxWidth`,
    - `dataWidth ≤ O(n (paperLog M)^4 / ε^2)`,
    - sharp **`extraAuxWidth ≤ O(S + M + paperLog (M / ε))`** (eliminating `T * M * clog(N + 1)` and `M * log²(M / ε)`!),
    - pure Clifford+T gates `transcriptGates τ ≤ Õ(M² S / ε + M n / ε²)`,
    - total quantum + Word-RAM work `transcriptWork τ ≤ Õ(M² S / ε + M n / ε²)`,
    - uniform TV `≤ 1 / (20 M^2)` to the base Theorem A.1 ideal law (which fails with prob `≤ 1 / (10 M^2)`). -/
theorem thm_sharp_retained_H3_single_run {n M a S : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let J := peelingLevels ε
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    ∃ (B_r dataWidth extraAuxWidth : ℕ)
      (P_r_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r)
      (idealLaw : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M)),
      (B_r : ℝ) ≤ (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2) ∧
      (∀ τ : P_r_one.Transcript,
        CostedBatchProtocol.transcriptPeakQubits τ ≤ dataWidth + extraAuxWidth) ∧
      (dataWidth : ℝ) ≤ (2 : ℝ) ^ (87 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) ∧
      (extraAuxWidth : ℝ) ≤ (2 : ℝ) ^ (70 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
          sharpRetainedStageWorkConst * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          sharpRetainedStageWorkConst * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_r_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) ∧
        probEvent (idealLaw ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2)) := by
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  let S_r : (j : Fin (peelingLevels ε)) →
      CompiledLevelSampler (a := a) (S := S) (ε := ε) O sk 1 j.val (peelingLevels ε - 1 - j.val) :=
    fun j => Classical.choice (compiled_peeling_level_sampler hM haS hS hε0 hε1 hMeps2 le_rfl h1_le_max
      O hO U_O hU_O hU_zb sk j)
  exact sharp_retained_single_run_of_samplers hn hM hS hε0 hε1 hMeps2 O hO sk
    (fun j => (S_r j).W_anc) (fun j => (S_r j).D_out) (fun j => (S_r j).V) (fun j => (S_r j).hV)
    (fun j => (S_r j).z) (fun j => (S_r j).hcouple) (fun j => (S_r j).hgate) (fun j => (S_r j).haux)

private lemma sharp_eps_half_bounds {M : ℕ} {ε : ℝ} (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let ε' : ℝ := min ε (1 / 2)
    0 < ε' ∧ ε' ≤ 1 ∧ ε' ≤ ε ∧ ε / 2 ≤ ε' ∧
    2 ≤ (M : ℝ) / ε' ∧
    1 / ε' ≤ 2 / ε ∧
    1 / ε' ^ 2 ≤ 4 / ε ^ 2 ∧
    paperLog ((M : ℝ) / ε') ≤ 2 * paperLog ((M : ℝ) / ε) := by
  intro ε'
  have h0 : 0 < ε' := lt_min hε0 (by norm_num)
  have h1 : ε' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hle : ε' ≤ ε := min_le_left _ _
  have hhalf : ε / 2 ≤ ε' := le_min (by linarith) (by linarith)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h2 : 2 ≤ (M : ℝ) / ε' := by rw [le_div_iff₀ h0]; linarith [min_le_right ε (1 / 2)]
  have hinv1 : 1 / ε' ≤ 2 / ε := by rw [div_le_div_iff₀ h0 hε0]; linarith
  have hinv2 : 1 / ε' ^ 2 ≤ 4 / ε ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / ε') hinv1 2
    have hL : (1 / ε') ^ 2 = 1 / ε' ^ 2 := by ring
    have hR : (2 / ε) ^ 2 = 4 / ε ^ 2 := by ring
    linarith
  have hPL : paperLog ((M : ℝ) / ε') ≤ 2 * paperLog ((M : ℝ) / ε) := by
    have hPL1 : 1 ≤ paperLog ((M : ℝ) / ε) := paperLog_ge_one _
    have hMeps : (M : ℝ) / ε' ≤ 2 * ((M : ℝ) / ε) := by
      rw [show 2 * ((M : ℝ) / ε) = (M : ℝ) * (2 / ε) by ring, div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left hinv1 (by positivity)
    have hlog : Real.logb 2 ((M : ℝ) / ε') ≤ Real.logb 2 ((M : ℝ) / ε) + 1 := by
      calc Real.logb 2 ((M : ℝ) / ε')
          ≤ Real.logb 2 (2 * ((M : ℝ) / ε)) := Real.logb_le_logb_of_le one_lt_two (by positivity) hMeps
        _ = Real.logb 2 2 + Real.logb 2 ((M : ℝ) / ε) := Real.logb_mul (by norm_num) (by positivity)
        _ = Real.logb 2 ((M : ℝ) / ε) + 1 := by rw [Real.logb_self_eq_one one_lt_two]; ring
    unfold paperLog at hPL1 ⊢
    exact max_le (by linarith) (by linarith [le_max_right (1 : ℝ) (Real.logb 2 ((M : ℝ) / ε))])
  exact ⟨h0, h1, hle, hhalf, h2, hinv1, hinv2, hPL⟩

private lemma sharp_median_amp_b_runs_le {M : ℕ} {δ : ℝ}
    (hM : 1 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ((2 * Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ)) + 1 : ℕ) : ℝ) ≤
      11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ) := by
  have hdummy : probEvent (ProbDistribution.constant (0 : Fin 1))
      (fun _ => ∃ i : Fin M, (1 : ℝ) < |(0 : ℝ) - 0|) ≤ 1 / (5 * (M : ℝ) ^ 2) := by
    have h0 : probEvent (ProbDistribution.constant (0 : Fin 1))
        (fun _ => ∃ i : Fin M, (1 : ℝ) < |(0 : ℝ) - 0|) = 0 := by
      unfold probEvent; refine Finset.sum_eq_zero fun x hx => ?_
      rcases (Finset.mem_filter.mp hx).2 with ⟨_, hi⟩; norm_num at hi
    rw [h0]; positivity
  exact (median_amp_runs_of_inv_sq (ε := 1) hM hδ0 hδ1 (ProbDistribution.constant (0 : Fin 1))
    (fun _ _ => 0) (fun _ => 0) hdummy).2

/-- **Unified Amplified Main Theorem 2 Retained-Batch Theorem (`H.3 · Main 2 retained · B`):**
    Ties ALL resource and statistical guarantees — batch size, executed copies, strict
    data-vs-auxiliary separation with sharp **`extraAuxWidth = O(S + M + log(M / ε))`**,
    Clifford+T gate count `Õ(log(M / δ) * (M² S / ε + M n / ε²))` separately from total quantum+RAM
    work, uniform single-run TV `≤ 1 / (20 M^2)` to the base Theorem A.1 ideal law, and unconditional
    accuracy `∀ ρ, fail ≤ δ` — to the **EXACT SAME** implemented `(P_r_one, P_r)`! -/
theorem thm_sharp_retained_H3_main2 {n M a S : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    ∃ (B_r dataWidth extraAuxWidth : ℕ)
      (P_r_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r)
      (idealLaw_r : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M))
      (P_r : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_r),
      (B_r : ℝ) ≤ (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ τ : P_r_one.Transcript,
        CostedBatchProtocol.transcriptPeakQubits τ ≤ dataWidth + extraAuxWidth) ∧
      (∀ τ : P_r.Transcript,
        CostedBatchProtocol.transcriptPeakQubits τ ≤ dataWidth + extraAuxWidth) ∧
      (dataWidth : ℝ) ≤ (2 : ℝ) ^ (89 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) ∧
      (extraAuxWidth : ℝ) ≤ (2 : ℝ) ^ (71 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
          sharpRetainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (175 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          sharpRetainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (175 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_r_one.protocolLaw ρ) (idealLaw_r ρ) ≤ 1 / (20 * (M : ℝ) ^ 2)) ∧
      (∀ τ : P_r.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ τ : P_r.Transcript,
        (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
          sharpRetainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (179 : ℕ) *
            paperLog ((M : ℝ) / δ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ τ : P_r.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          sharpRetainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (180 : ℕ) *
            (paperLog ((M : ℝ) / δ)) ^ 2 *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (P_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ) := by
  intro ε' J L_gate
  obtain ⟨hε'0, hε'1, hε'le, _, hMeps'2, _, hinv2, hPL'⟩ := sharp_eps_half_bounds hM hε0 hε1
  obtain ⟨B_r, dataWidth, extraAuxWidth, P_r_one, idealLaw_r,
      hB_r, hC_one, hQ_one, hdat_one, haux_one, hG_one, hW_one, htv_fail⟩ :=
    thm_sharp_retained_H3_single_run hn hM haS hS hε'0 hε'1 hMeps'2 O hO U_O hU_O hU_zb sk
  let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
  let b_runs : ℕ := 2 * k_med + 1
  let P_r : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_r :=
    costedMedianAmp k_med P_r_one (medianPostBitOps M J b_runs)
  obtain ⟨hW_one_eps, hW_amp_eps⟩ := cm_amp_work_of_single_run (n := n) hM hS hε0 hε1 hδ0 hδ1 sk
    sharpRetainedStageWorkConst sharpRetainedStageWorkConst_ge_one 160 le_rfl
  refine ⟨B_r, dataWidth, extraAuxWidth, P_r_one, idealLaw_r, P_r,
    ?_, hQ_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Batch size at `ε`
    refine hB_r.trans ?_
    have hL : (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2 =
        ((10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4) * (1 / ε' ^ 2) := by ring
    have hR : (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 =
        ((10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4) * (4 / ε ^ 2) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hinv2 (by have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity)
  · -- (3) Amplified `transcriptPeakQubits ≤ dataWidth + extraAuxWidth`
    exact fun τ => costedMedianAmp_peakQubits_le k_med P_r_one (medianPostBitOps M J b_runs) hQ_one τ
  · -- (4) `dataWidth ≤ 2^89 * (n * (paperLog M)^4 / ε^2)`
    refine hdat_one.trans ?_
    have hL : (2 : ℝ) ^ (87 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2) =
        ((2 : ℝ) ^ (87 : ℕ) * (n : ℝ) * (paperLog (M : ℝ)) ^ 4) * (1 / ε' ^ 2) := by ring
    have hR : (2 : ℝ) ^ (89 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) =
        ((2 : ℝ) ^ (87 : ℕ) * (n : ℝ) * (paperLog (M : ℝ)) ^ 4) * (4 / ε ^ 2) := by norm_num; ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hinv2 (by have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity)
  · -- (5) Sharp `extraAuxWidth ≤ 2^71 * (S + M + paperLog (M / ε))`
    refine haux_one.trans ?_
    have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hinner : (S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε') ≤
        2 * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) := by linarith only [hS0, hM0, hPL']
    have h71 : (2 : ℝ) ^ (70 : ℕ) * 2 = (2 : ℝ) ^ (71 : ℕ) := by norm_num
    calc (2 : ℝ) ^ (70 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε'))
        ≤ (2 : ℝ) ^ (70 : ℕ) * (2 * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε))) :=
          mul_le_mul_of_nonneg_left hinner (by norm_num)
      _ = (2 : ℝ) ^ (71 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) := by rw [← mul_assoc, h71]
  · -- (6) Single-run Clifford+T gates at `ε`
    exact fun τ => (hG_one τ).trans hW_one_eps
  · -- (7) Single-run total work at `ε`
    exact fun τ => (hW_one τ).trans hW_one_eps
  · -- (8) Uniform single-run TV `≤ 1 / (20 M^2)`
    exact fun ρ => (htv_fail ρ).1
  · -- (9) Amplified `transcriptCopies` at `ε`
    intro τ
    have hc := costedMedianAmp_copies_real_le k_med P_r_one (medianPostBitOps M J b_runs) hC_one τ
    have hb := sharp_median_amp_b_runs_le hM hδ0 hδ1
    have hPLM_pos : 0 < paperLog (M : ℝ) := lt_of_lt_of_le zero_lt_one (paperLog_ge_one _)
    have hC_eps : (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε' ^ 2 ≤
        (4 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2 := by
      have hL : (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε' ^ 2 =
          ((10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5) * (1 / ε' ^ 2) := by ring
      have hR : (4 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2 =
          ((10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5) * (4 / ε ^ 2) := by ring
      rw [hL, hR]; exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
    refine hc.trans ?_
    calc (b_runs : ℝ) * ((10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε' ^ 2)
        ≤ (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
          ((4 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2) :=
          mul_le_mul hb hC_eps (by positivity) (by have := (paperLog_ge_one ((M : ℝ) / δ)).trans' zero_le_one; positivity)
      _ = (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2 := by
          field_simp [hPLM_pos.ne', hε0.ne']; ring
  · -- (10) Amplified pure Clifford+T gates `Õ(log(M / δ) * (M² S / ε + M n / ε²))`
    intro τ
    have hg := costedMedianAmp_gates_real_le k_med P_r_one (medianPostBitOps M J b_runs)
      (fun τ₁ => (hG_one τ₁).trans hW_one_eps) τ
    have hb : (b_runs : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) :=
      (sharp_median_amp_b_runs_le hM hδ0 hδ1).trans
        (div_le_self (by have := (paperLog_ge_one ((M : ℝ) / δ)).trans' zero_le_one; positivity) (paperLog_ge_one _))
    have hG_nn : 0 ≤ sharpRetainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (175 : ℕ) *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13) := by
      have := sharpRetainedStageWorkConst_ge_one
      have := (paperLog_ge_one (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))).trans' zero_le_one
      have : (0 : ℝ) ≤ max 1 sk.constC := le_trans zero_le_one (le_max_left _ _)
      positivity
    refine hg.trans ?_
    have h11 : (11 : ℝ) * (2 : ℝ) ^ (175 : ℕ) ≤ (2 : ℝ) ^ (179 : ℕ) := by norm_num
    have hpos1 : 0 ≤ max 1 sk.constC := le_trans zero_le_one (le_max_left _ _)
    have hC1 : 0 ≤ sharpRetainedStageWorkConst := le_trans zero_le_one sharpRetainedStageWorkConst_ge_one
    have hL_nn : 0 ≤ L_gate := (paperLog_ge_one _).trans' zero_le_one
    have hPLMd_nn : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_ge_one _).trans' zero_le_one
    calc (b_runs : ℝ) * _
        ≤ (11 * paperLog ((M : ℝ) / δ)) *
            (sharpRetainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (175 : ℕ) *
              ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) :=
          mul_le_mul_of_nonneg_right hb hG_nn
      _ = (sharpRetainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg) *
            ((11 : ℝ) * (2 : ℝ) ^ (175 : ℕ)) *
            (paperLog ((M : ℝ) / δ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
              L_gate ^ (sk.polyDeg + 13)) := by ring
      _ ≤ (sharpRetainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg) *
            (2 : ℝ) ^ (179 : ℕ) *
            (paperLog ((M : ℝ) / δ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
              L_gate ^ (sk.polyDeg + 13)) := by gcongr
      _ = _ := by ring
  · -- (11) Amplified total quantum + Word-RAM work at `ε`
    exact fun τ => (costedMedianAmp_work_real_le k_med P_r_one (medianPostBitOps M J b_runs) hW_one τ).trans hW_amp_eps
  · -- (12) Unconditional accuracy `≤ δ` for ALL `ρ` (preserving base Theorem A.1 statistical argument)
    intro ρ
    have htv10 : tvDist (P_r_one.protocolLaw ρ) (idealLaw_r ρ) ≤ 1 / (10 * (M : ℝ) ^ 2) :=
      (htv_fail ρ).1.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
    exact costedMedianAmp_fail_le_of_tv hM hδ0 hδ1 hε'le P_r_one (medianPostBitOps M J b_runs)
      ρ (fun i => ρ.exp_val (O i)) (idealLaw_r ρ) (htv_fail ρ).2 htv10

end SharpRetainedMain2

/-! ## Section 3: Kernel-Verified Item 08 Acceptance Regressions -/

section Item08Regressions

/-- Concrete maximally entangled Bell state `|Φ⁺⟩ = (|0,0⟩ + |1,1⟩) / √2` between a 1-copy
    retained data register `Fin 1 → Fin 2` and an external reference qubit `ref = Fin 2`. -/
def item08BellKet : Ket ((Fin 1 → Fin 2) × Fin 2) :=
  ⟨fun p => if p.1 0 = p.2 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0, by
    rw [Fintype.sum_prod_type]
    have heq : ∀ x : Fin 1 → Fin 2,
        ∑ r : Fin 2, ‖if x 0 = r then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0‖ ^ 2 = (1 / 2 : ℝ) := by
      intro x
      rw [Finset.sum_eq_single (x 0)]
      · simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2),
          div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      · intro r _ hr; simp [Ne.symm hr]
      · simp
    simp_rw [heq]
    have hcard : Fintype.card (Fin 1 → Fin 2) = 2 := by simp
    rw [Finset.sum_const, Finset.card_univ, hcard]; norm_num⟩

/-- Reduced state of `item08BellKet` on the retained data register has purity `1 / 2 < 1`
    (genuinely entangled with external reference `ref = Fin 2`). -/
lemma item08Bell_reduced_purity :
    let ρ_data := partialTraceRight (MState.pure item08BellKet).m
    (ρ_data * ρ_data).trace = ((1 / 2 : ℝ) : ℂ) := by
  intro ρ_data
  have hdiag : ∀ x y : Fin 1 → Fin 2,
      ρ_data x y = if x = y then ((1 / 2 : ℝ) : ℂ) else 0 := by
    intro x y
    unfold ρ_data partialTraceRight
    simp only [Matrix.of_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.sum_eq_single (x 0)]
      · change item08BellKet.vec (x, x 0) * starRingEnd ℂ (item08BellKet.vec (x, x 0)) = _
        simp only [item08BellKet, ↓reduceIte, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul]
        congr 1; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
      · intro r _ hr
        change item08BellKet.vec (x, r) * starRingEnd ℂ (item08BellKet.vec (x, r)) = 0
        simp [item08BellKet, Ne.symm hr]
      · simp
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : x 0 ≠ y 0 := fun h => hxy (funext fun i => by fin_cases i; exact h)
      change item08BellKet.vec (x, r) * starRingEnd ℂ (item08BellKet.vec (y, r)) = 0
      by_cases hx : x 0 = r
      · have hy : y 0 ≠ r := by rw [← hx]; exact hne.symm
        simp [item08BellKet, hx, hy]
      · simp [item08BellKet, hx]
  have hsq : ∀ x : Fin 1 → Fin 2, (ρ_data * ρ_data) x x = ((1 / 4 : ℝ) : ℂ) := by
    intro x
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [hdiag x x]; simp only [↓reduceIte]; norm_num
    · intro y _ hy; rw [hdiag x y, ite_eq_right (Ne.symm hy), zero_mul]
    · simp
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_congr rfl fun x _ => hsq x, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (Fin 1 → Fin 2) = 2 := by simp
  rw [hcard]; norm_num

/-- Two concrete non-trivial orthogonal qubit projector observables `|0⟩⟨0|` and `|1⟩⟨1|`. -/
def item08Obs : Fin 2 → HermitianMat (Fin 2) ℂ := fun i =>
  ⟨Matrix.diagonal (fun b : Fin 2 => if b = i then (1 : ℂ) else 0), by
    show (Matrix.diagonal (fun b : Fin 2 => if b = i then (1 : ℂ) else 0))ᴴ = _
    ext a b
    by_cases h : a = b
    · subst h; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]; split_ifs <;> simp
    · simp [Matrix.conjTranspose_apply, h, Ne.symm h]⟩

lemma item08Obs_bounds (i : Fin 2) : 0 ≤ item08Obs i ∧ item08Obs i ≤ 1 := by
  constructor
  · rw [HermitianMat.zero_le_iff]
    exact Matrix.posSemidef_diagonal_iff.mpr fun b => by split_ifs <;> simp
  · rw [HermitianMat.le_iff, HermitianMat.mat_sub, HermitianMat.mat_one]
    have hdiag : (1 : Matrix (Fin 2) (Fin 2) ℂ) - (item08Obs i).mat =
        Matrix.diagonal (fun b : Fin 2 => if b = i then (0 : ℂ) else 1) := by
      ext a b; simp [item08Obs, Matrix.one_apply, Matrix.diagonal_apply]; split_ifs <;> simp
    rw [hdiag]
    exact Matrix.posSemidef_diagonal_iff.mpr fun b => by split_ifs <;> simp

/-- **Acceptance Check 1 (≥ 3 distinct adjacent-layer pulses):**
    Verifies three strictly distinct pulse amplitudes `β = (1/256, 1/128, 1/64)`, the 2-bank
    schedule invariant (`bankWires = 2 * (2 + 128) = 260`, retiring bank discarded & reset),
    and the multi-pulse compression + tail error bound `≤ 99 * 2^(-128) < 2^(-120)`. -/
theorem regression_item08_three_distinct_pulses :
    let β : ℕ → ℝ := fun a => match a with | 0 => 1 / 256 | 1 => 1 / 128 | _ => 1 / 64
    let t : ℕ → ℝ := fun _ => 1
    let st := runTwoBankSchedule 2 128 10 4 (some 2) 3
    (β 0 ≠ β 1 ∧ β 1 ≠ β 2 ∧ β 0 ≠ β 2) ∧
    (st.dataWires = 10 ∧ st.bankWires = 260 ∧ st.auxWires = 264 ∧ st.totalWires = 274 ∧
      st.slotLayer st.activeSlot.other = none ∧ st.halted = true ∧
      st.readoutLayer = some 2 ∧ st.slotLayer st.activeSlot = some 2) ∧
    (∀ (S : Fin 2 → HermitianMat (Fin 2) ℂ), (∀ i, 0 ≤ S i ∧ S i ≤ 1) →
      ∀ (ψ_DR : EuclideanSpace ℂ ((Fin 1 → Fin 2) × PUnit)), ‖ψ_DR‖ ≤ 1 →
        ‖uncompressedTLayerVec 1 (T := 3) (N := 200) (ref := PUnit) S β t ψ_DR 3 le_rfl -
          projectedTLayerVec 1 (T := 3) (N := 200) (P := 128) (ref := PUnit) S β t ψ_DR 3 le_rfl‖ ≤
          99 * (2 : ℝ) ^ (-(128 : ℤ)) ∧
        99 * (2 : ℝ) ^ (-(128 : ℤ)) < (2 : ℝ) ^ (-(120 : ℤ))) := by
  intro β t st
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [β]; norm_num
  · have hinv := twoBankSchedule_invariant 2 128 10 4 (some 2) 3
    dsimp only at hinv
    rcases hinv with ⟨hdat, hbnk, _, haux, htot, hret, hhalt, hro, hact⟩
    exact ⟨hdat, hbnk, haux, htot, hret, hhalt, hro, hact⟩
  · intro S hS ψ_DR hψ
    have hP_ge : (64 * 4096 : ℝ) * (1 / 64 : ℝ) ^ 2 * (2 : ℝ) ≤ (128 : ℝ) := by norm_num
    have hsched : ∀ a < 3, 0 ≤ β a ∧ β a ≤ (1 / 64 : ℝ) ∧ 0 ≤ t a ∧ t a ≤ 1 := by
      intro a ha
      match a with
      | 0 => dsimp only [β, t]; norm_num
      | 1 => dsimp only [β, t]; norm_num
      | 2 => dsimp only [β, t]; norm_num
      | n + 3 => omega
    have herr := multiPulse_adjacentLayer_compression_err_le 1 (M := 2) (T := 3) (N := 200) (P := 128)
      (ref := PUnit) (by omega) (by omega) S hS (b_star := 1 / 64) (by norm_num) hP_ge β t 3 le_rfl
      hsched ψ_DR hψ
    have hsqrt : Real.sqrt (4096 * (128 : ℝ) * (2 : ℝ)) = 1024 := by
      rw [show (4096 * (128 : ℝ) * (2 : ℝ)) = 1024 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hnum : (3 : ℝ) * (1 + 2 * (1 / 64 : ℝ) * Real.sqrt (4096 * (128 : ℝ) * (2 : ℝ))) *
        (2 : ℝ) ^ (-(128 : ℤ)) = 99 * (2 : ℝ) ^ (-(128 : ℤ)) := by
      rw [hsqrt]; norm_num
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(128 : ℤ)) := by positivity
    have hpow : (2 : ℝ) ^ (-(120 : ℤ)) = 256 * (2 : ℝ) ^ (-(128 : ℤ)) := by
      rw [show (-(120 : ℤ)) = (8 : ℤ) + (-(128 : ℤ)) by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    exact ⟨hnum ▸ herr, by linarith only [hpos, hpow]⟩

/-- **Acceptance Check 2 (entangled retained data register across 3 distinct adjacent-layer pulses):**
    Instantiates the maximally entangled Bell state `item08BellKet` (`Tr(ρ_data^2) = 1/2 < 1`),
    verifies exact 2-bank partial-trace state identity, exact 2-bank readout equality, and the
    3-pulse total-variation bound `≤ 99 * 2^(-128)` against the uncompressed 3-layer evolution! -/
theorem regression_item08_entangled_retained_data :
    let β : ℕ → ℝ := fun a => match a with | 0 => 1 / 256 | 1 => 1 / 128 | _ => 1 / 64
    let t : ℕ → ℝ := fun _ => 1
    let ρ_DR : MState ((Fin 1 → Fin 2) × Fin 2) := MState.pure item08BellKet
    let E := liftEmbedBank (d_X := (Fin 1 → Fin 2) × Fin 2) 2 128 200
    let j2 : Fin 3 := ⟨2, by omega⟩
    (partialTraceRight ρ_DR.m * partialTraceRight ρ_DR.m).trace = ((1 / 2 : ℝ) : ℂ) ∧
    (twoBankRunState 1 (P := 128) (N := 200) (ref := Fin 2) item08Obs β t ρ_DR 3).m =
      E * partialTraceOtherLayersMat j2
          (projectedTLayerState 1 (T := 3) (P := 128) (N := 200) (ref := Fin 2) item08Obs β t ρ_DR 3 le_rfl).m * Eᴴ ∧
    (compBankReadoutPOVM (d_X := (Fin 1 → Fin 2) × Fin 2) 2 128 200).measure
        (twoBankRunState 1 (P := 128) (N := 200) (ref := Fin 2) item08Obs β t ρ_DR 3) =
      (keepCountRefPOVM (B := 1) (d_reg := Fin 2) (ref := Fin 2) j2).measure
        (projectedTLayerState 1 (T := 3) (P := 128) (N := 200) (ref := Fin 2) item08Obs β t ρ_DR 3 le_rfl) ∧
    tvDist
      ((compBankReadoutPOVM (d_X := (Fin 1 → Fin 2) × Fin 2) 2 128 200).measure
        (twoBankRunState 1 (P := 128) (N := 200) (ref := Fin 2) item08Obs β t ρ_DR 3))
      ((keepCountRefPOVM (B := 1) (d_reg := Fin 2) (ref := Fin 2) j2).measure
        (uncompressedTLayerState 1 (T := 3) (N := 200) (ref := Fin 2) item08Obs β t ρ_DR 3 le_rfl)) ≤
      99 * (2 : ℝ) ^ (-(128 : ℤ)) := by
  intro β t ρ_DR E j2
  refine ⟨item08Bell_reduced_purity, ?_, ?_, ?_⟩
  · exact twoBankRunState_eq_projected_partialTrace 1 (M := 2) (T := 3) (N := 200) (P := 128)
      (ref := Fin 2) (by omega) item08Obs β t ρ_DR 3 (by omega) le_rfl
  · exact twoBankReadout_eq_projected_keepCountPOVM 1 (M := 2) (T := 3) (N := 200) (P := 128)
      (ref := Fin 2) (by omega) item08Obs β t ρ_DR 3 (by omega) le_rfl
  · have hP_ge : (64 * 4096 : ℝ) * (1 / 64 : ℝ) ^ 2 * (2 : ℝ) ≤ (128 : ℝ) := by norm_num
    have hsched : ∀ a < 3, 0 ≤ β a ∧ β a ≤ (1 / 64 : ℝ) ∧ 0 ≤ t a ∧ t a ≤ 1 := by
      intro a ha
      match a with
      | 0 => dsimp only [β, t]; norm_num
      | 1 => dsimp only [β, t]; norm_num
      | 2 => dsimp only [β, t]; norm_num
      | n + 3 => omega
    have htv := twoBank_vs_uncompressed_tvDist_le 1 (M := 2) (T := 3) (N := 200) (P := 128)
      (ref := Fin 2) (by omega) (by omega) item08Obs item08Obs_bounds (b_star := 1 / 64)
      (by norm_num) hP_ge β t ρ_DR 3 (by omega) le_rfl hsched
    have hsqrt : Real.sqrt (4096 * (128 : ℝ) * (2 : ℝ)) = 1024 := by
      rw [show (4096 * (128 : ℝ) * (2 : ℝ)) = 1024 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hnum : (3 : ℝ) * (1 + 2 * (1 / 64 : ℝ) * Real.sqrt (4096 * (128 : ℝ) * (2 : ℝ))) *
        (2 : ℝ) ^ (-(128 : ℤ)) = 99 * (2 : ℝ) ^ (-(128 : ℤ)) := by
      rw [hsqrt]; norm_num
    exact hnum ▸ htv

/-- **Acceptance Check 3 (truncation boundary `∑ c_i = P - 1`):**
    At `M = 2, P = 3, N = 5, c = ![1, 1]` (`∑ c_i = 2 = P - 1`), verifies valid run-length encoding
    and exact decoding, boundary rejection (`runIncrement = none`), exact raising-operator
    annihilation (`compCreate = 0`), and reversible raise/lower between `![0, 1]` and `![1, 1]`. -/
theorem regression_item08_truncation_boundary :
    let c : Fin 2 → ℕ := ![1, 1]
    let c_prev : Fin 2 → ℕ := ![0, 1]
    isValidRunCode 2 3 5 (runEncodeVec 2 3 c) = true ∧
    runDecodeVec 2 3 (runEncodeVec 2 3 c) = c ∧
    runIncrement 2 3 5 (runEncodeVec 2 3 c) 0 = none ∧
    runIncrement 2 3 5 (runEncodeVec 2 3 c) 1 = none ∧
    (∀ (i : Fin 2) (b' : BankBits 2 3), compCreate 2 3 5 4096 i b' (runEncodeVec 2 3 c) = 0) ∧
    runIncrement 2 3 5 (runEncodeVec 2 3 c_prev) 0 = some (runEncodeVec 2 3 c, 1) ∧
    runDecrement 2 3 5 (runEncodeVec 2 3 c) 0 = some (runEncodeVec 2 3 c_prev, 1) := by
  intro c c_prev
  have hsum_c : ∑ k : Fin 2, c k = 2 := by simp [c, Fin.sum_univ_two]
  have hsum_lt : ∑ k : Fin 2, c k < 3 := by omega
  have hle_c : ∀ k : Fin 2, c k ≤ 5 := fun k => by fin_cases k <;> simp [c]
  have hsum_prev : ∑ k : Fin 2, c_prev k + 1 < 3 := by simp [c_prev, Fin.sum_univ_two]
  have hle_prev : ∀ k : Fin 2, c_prev k ≤ 5 := fun k => by fin_cases k <;> simp [c_prev]
  have hupd_inc : Function.update c_prev 0 (c_prev 0 + 1) = c := by
    funext i; fin_cases i <;> rfl
  have hupd_dec : Function.update c 0 (c 0 - 1) = c_prev := by
    funext i; fin_cases i <;> rfl
  refine ⟨isValidRunCode_runEncodeVec hsum_lt hle_c,
    runDecodeVec_runEncodeVec c hsum_lt,
    runIncrement_boundary_eq_none (by omega) hsum_c hle_c 0,
    runIncrement_boundary_eq_none (by omega) hsum_c hle_c 1,
    fun i b' => compCreate_boundary_apply 4096 (by omega) hsum_c hle_c i b',
    ?_, ?_⟩
  · have h := runIncrement_runEncodeVec (P := 3) (N := 5) hsum_prev hle_prev 0 (by simp [c_prev])
    rw [hupd_inc] at h; simpa [c_prev] using h
  · have h := runDecrement_runEncodeVec (P := 3) (N := 5) hsum_lt hle_c 0 (by simp [c])
    rw [hupd_dec] at h; simpa [c] using h

/-- **Acceptance Check 4 (zero count `m = 0`):**
    Verifies zero-count valid run-length code, `runDecrement = none`, exact lowering-operator
    annihilation (`compAnnih = 0`), Word-RAM `ramKeepThreshold ... (zeroWord 20) = false`,
    and real `¬ ((1 / 4) < keepEstVal β 0 0 0)`. -/
theorem regression_item08_zero_count :
    let c0 : Fin 2 → ℕ := ![0, 0]
    isValidRunCode 2 3 5 (runEncodeVec 2 3 c0) = true ∧
    runDecrement 2 3 5 (runEncodeVec 2 3 c0) 0 = none ∧
    runDecrement 2 3 5 (runEncodeVec 2 3 c0) 1 = none ∧
    (∀ (i : Fin 2) (b' : BankBits 2 3), compAnnih 2 3 5 4096 i b' (runEncodeVec 2 3 c0) = 0) ∧
    (ramKeepThreshold 20 (natToWord 20 1) (natToWord 20 1) (zeroWord 20)).val = false ∧
    ¬ ((1 / 4 : ℝ) < keepEstVal (1 / 4 : ℝ) (fun _ : Fin 2 => (⟨0, by omega⟩ : Fin 6)) 0 0) := by
  intro c0
  have hsum0 : ∑ k : Fin 2, c0 k < 3 := by simp [c0, Fin.sum_univ_two]
  have hle0 : ∀ k : Fin 2, c0 k ≤ 5 := fun k => by fin_cases k <;> simp [c0]
  refine ⟨isValidRunCode_runEncodeVec hsum0 hle0,
    runDecrement_zero_eq_none hsum0 hle0 0 rfl,
    runDecrement_zero_eq_none hsum0 hle0 1 rfl,
    fun i b' => compAnnih_zero_apply 4096 hsum0 hle0 i (by fin_cases i <;> rfl) b',
    ramKeepThreshold_zero_count_false 20 (natToWord 20 1) (natToWord 20 1) (by omega),
    ?_⟩
  rw [keepThreshold_iff_sq_lt (by norm_num : (0 : ℝ) < 1 / 4)]
  norm_num

/-- **Acceptance Check 5 (zero-shift positive-`β` square-root threshold & exact tie rule):**
    Verifies both certified Word-RAM `ramKeepThreshold 20` (denominator-cleared integer arithmetic)
    and real `keepEstVal` at exact ties (`β = 256, m = 1` and `β = 768, m = 9` → `false`),
    strict below (`β = 255, m = 1` → `true`), strict above (`β = 257, m = 1` → `false`),
    and non-integer positive rational (`β = 7679 / 10, m = 9` → `true`). -/
theorem regression_item08_sqrt_threshold_and_tie :
    let m1 : Fin 1 → Fin 20 := fun _ => ⟨1, by omega⟩
    let m9 : Fin 1 → Fin 20 := fun _ => ⟨9, by omega⟩
    ((ramKeepThreshold 20 (natToWord 20 256) (natToWord 20 1) (natToWord 20 1)).val = false ∧
      ¬ ((1 / 4 : ℝ) < keepEstVal (256 : ℝ) m1 0 0)) ∧
    ((ramKeepThreshold 20 (natToWord 20 255) (natToWord 20 1) (natToWord 20 1)).val = true ∧
      (1 / 4 : ℝ) < keepEstVal (255 : ℝ) m1 0 0) ∧
    ((ramKeepThreshold 20 (natToWord 20 257) (natToWord 20 1) (natToWord 20 1)).val = false ∧
      ¬ ((1 / 4 : ℝ) < keepEstVal (257 : ℝ) m1 0 0)) ∧
    ((ramKeepThreshold 20 (natToWord 20 768) (natToWord 20 1) (natToWord 20 9)).val = false ∧
      ¬ ((1 / 4 : ℝ) < keepEstVal (768 : ℝ) m9 0 0)) ∧
    ((ramKeepThreshold 20 (natToWord 20 7679) (natToWord 20 10) (natToWord 20 9)).val = true ∧
      (1 / 4 : ℝ) < keepEstVal ((7679 : ℝ) / 10) m9 0 0) := by
  intro m1 m9
  have hram : ∀ a b m : ℕ, a < 2 ^ 20 → b < 2 ^ 20 → m < 2 ^ 20 →
      (ramKeepThreshold 20 (natToWord 20 a) (natToWord 20 b) (natToWord 20 m)).val =
        decide (a * a < 65536 * m * (b * b)) := fun a b m ha hb hm => by
    rw [ramKeepThreshold_val 20 _ _ _ (by omega),
      wordToNat_natToWord_of_lt ha, wordToNat_natToWord_of_lt hb, wordToNat_natToWord_of_lt hm]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hram 256 1 1 (by omega) (by omega) (by omega), decide_eq_false_iff_not]; omega
  · exact keepThreshold_tie_false (by norm_num : (0 : ℝ) < 256) m1 0 (by simp [m1]; norm_num)
  · rw [hram 255 1 1 (by omega) (by omega) (by omega), decide_eq_true_eq]; omega
  · rw [keepThreshold_iff_sq_lt (by norm_num : (0 : ℝ) < 255) m1 0]; simp [m1]; norm_num
  · rw [hram 257 1 1 (by omega) (by omega) (by omega), decide_eq_false_iff_not]; omega
  · rw [keepThreshold_iff_sq_lt (by norm_num : (0 : ℝ) < 257) m1 0]; simp [m1]; norm_num
  · rw [hram 768 1 9 (by omega) (by omega) (by omega), decide_eq_false_iff_not]; omega
  · exact keepThreshold_tie_false (by norm_num : (0 : ℝ) < 768) m9 0 (by simp [m9]; norm_num)
  · rw [hram 7679 10 9 (by omega) (by omega) (by omega), decide_eq_true_eq]; omega
  · have hcast : ((7679 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) = (7679 : ℝ) / 10 := by norm_num
    rw [← hcast, keepThreshold_rat_iff (by omega : 0 < 7679) (by omega : 0 < 10) m9 0]
    dsimp only [m9]; omega

/-- **Acceptance Check 6 (strict data-vs-auxiliary wire separation & concrete compression savings):**
    Verifies strict separation of `dataQubits` from `extraAuxQubits` in both
    `SharpRetainedSpaceBreakdown` and `runTwoBankSchedule`, and confirms concrete compression
    savings `2 * (M + P) = 24 < 320 = T * M * clog(N + 1)` at `M = 4, P = 8, T = 20, N = 15`. -/
theorem regression_item08_wire_separation_and_compression :
    let sp : SharpRetainedSpaceBreakdown := ⟨1000, 2 * (4 + 8), 50⟩
    let st := runTwoBankSchedule 4 8 1000 50 (some 19) 20
    (sp.dataQubits = 1000 ∧ sp.bankQubits = 24 ∧ sp.ancQubits = 50 ∧
      sp.extraAuxQubits = 74 ∧ sp.totalPeakQubits = 1074 ∧
      sp.totalPeakQubits = sp.dataQubits + sp.extraAuxQubits) ∧
    (2 * (4 + 8) < 20 * 4 * Nat.clog 2 (15 + 1)) ∧
    (st.dataWires = 1000 ∧ st.bankWires = 24 ∧ st.auxWires = 74 ∧ st.totalWires = 1074 ∧
      st.bankWires < 20 * 4 * Nat.clog 2 (15 + 1)) := by
  intro sp st
  have hclog : Nat.clog 2 (15 + 1) = 4 := by decide
  have hinv := twoBankSchedule_invariant 4 8 1000 50 (some 19) 20
  dsimp only at hinv
  rcases hinv with ⟨hdat, hbnk, _, haux, htot, _, _⟩
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by rw [hclog]; omega,
    ⟨hdat, hbnk, haux, htot, by rw [hbnk, hclog]; omega⟩⟩

/-- **Master Item 08 Regression Bundle:**
    Conjoins all 6 kernel-verified acceptance checks from the implementation review. -/
theorem regression_item08_sharp_retained_all_checks :
    (let β : ℕ → ℝ := fun a => match a with | 0 => 1 / 256 | 1 => 1 / 128 | _ => 1 / 64
     let t : ℕ → ℝ := fun _ => 1
     let st := runTwoBankSchedule 2 128 10 4 (some 2) 3
     (β 0 ≠ β 1 ∧ β 1 ≠ β 2 ∧ β 0 ≠ β 2) ∧
     (st.dataWires = 10 ∧ st.bankWires = 260 ∧ st.auxWires = 264 ∧ st.totalWires = 274 ∧
       st.slotLayer st.activeSlot.other = none ∧ st.halted = true ∧
       st.readoutLayer = some 2 ∧ st.slotLayer st.activeSlot = some 2) ∧
     (∀ (S : Fin 2 → HermitianMat (Fin 2) ℂ), (∀ i, 0 ≤ S i ∧ S i ≤ 1) →
       ∀ (ψ_DR : EuclideanSpace ℂ ((Fin 1 → Fin 2) × PUnit)), ‖ψ_DR‖ ≤ 1 →
         ‖uncompressedTLayerVec 1 (T := 3) (N := 200) (ref := PUnit) S β t ψ_DR 3 le_rfl -
           projectedTLayerVec 1 (T := 3) (N := 200) (P := 128) (ref := PUnit) S β t ψ_DR 3 le_rfl‖ ≤
           99 * (2 : ℝ) ^ (-(128 : ℤ)) ∧
         99 * (2 : ℝ) ^ (-(128 : ℤ)) < (2 : ℝ) ^ (-(120 : ℤ)))) ∧
    (let β : ℕ → ℝ := fun a => match a with | 0 => 1 / 256 | 1 => 1 / 128 | _ => 1 / 64
     let t : ℕ → ℝ := fun _ => 1
     let ρ_DR : MState ((Fin 1 → Fin 2) × Fin 2) := MState.pure item08BellKet
     let E := liftEmbedBank (d_X := (Fin 1 → Fin 2) × Fin 2) 2 128 200
     let j2 : Fin 3 := ⟨2, by omega⟩
     (partialTraceRight ρ_DR.m * partialTraceRight ρ_DR.m).trace = ((1 / 2 : ℝ) : ℂ) ∧
     (twoBankRunState 1 (P := 128) (N := 200) (ref := Fin 2) item08Obs β t ρ_DR 3).m =
       E * partialTraceOtherLayersMat j2
           (projectedTLayerState 1 (T := 3) (P := 128) (N := 200) (ref := Fin 2) item08Obs β t ρ_DR 3 le_rfl).m * Eᴴ ∧
     (compBankReadoutPOVM (d_X := (Fin 1 → Fin 2) × Fin 2) 2 128 200).measure
         (twoBankRunState 1 (P := 128) (N := 200) (ref := Fin 2) item08Obs β t ρ_DR 3) =
       (keepCountRefPOVM (B := 1) (d_reg := Fin 2) (ref := Fin 2) j2).measure
         (projectedTLayerState 1 (T := 3) (P := 128) (N := 200) (ref := Fin 2) item08Obs β t ρ_DR 3 le_rfl) ∧
     tvDist
       ((compBankReadoutPOVM (d_X := (Fin 1 → Fin 2) × Fin 2) 2 128 200).measure
         (twoBankRunState 1 (P := 128) (N := 200) (ref := Fin 2) item08Obs β t ρ_DR 3))
       ((keepCountRefPOVM (B := 1) (d_reg := Fin 2) (ref := Fin 2) j2).measure
         (uncompressedTLayerState 1 (T := 3) (N := 200) (ref := Fin 2) item08Obs β t ρ_DR 3 le_rfl)) ≤
       99 * (2 : ℝ) ^ (-(128 : ℤ))) ∧
    (let c : Fin 2 → ℕ := ![1, 1]
     let c_prev : Fin 2 → ℕ := ![0, 1]
     isValidRunCode 2 3 5 (runEncodeVec 2 3 c) = true ∧
     runDecodeVec 2 3 (runEncodeVec 2 3 c) = c ∧
     runIncrement 2 3 5 (runEncodeVec 2 3 c) 0 = none ∧
     runIncrement 2 3 5 (runEncodeVec 2 3 c) 1 = none ∧
     (∀ (i : Fin 2) (b' : BankBits 2 3), compCreate 2 3 5 4096 i b' (runEncodeVec 2 3 c) = 0) ∧
     runIncrement 2 3 5 (runEncodeVec 2 3 c_prev) 0 = some (runEncodeVec 2 3 c, 1) ∧
     runDecrement 2 3 5 (runEncodeVec 2 3 c) 0 = some (runEncodeVec 2 3 c_prev, 1)) ∧
    (let c0 : Fin 2 → ℕ := ![0, 0]
     isValidRunCode 2 3 5 (runEncodeVec 2 3 c0) = true ∧
     runDecrement 2 3 5 (runEncodeVec 2 3 c0) 0 = none ∧
     runDecrement 2 3 5 (runEncodeVec 2 3 c0) 1 = none ∧
     (∀ (i : Fin 2) (b' : BankBits 2 3), compAnnih 2 3 5 4096 i b' (runEncodeVec 2 3 c0) = 0) ∧
     (ramKeepThreshold 20 (natToWord 20 1) (natToWord 20 1) (zeroWord 20)).val = false ∧
     ¬ ((1 / 4 : ℝ) < keepEstVal (1 / 4 : ℝ) (fun _ : Fin 2 => (⟨0, by omega⟩ : Fin 6)) 0 0)) ∧
    (let m1 : Fin 1 → Fin 20 := fun _ => ⟨1, by omega⟩
     let m9 : Fin 1 → Fin 20 := fun _ => ⟨9, by omega⟩
     ((ramKeepThreshold 20 (natToWord 20 256) (natToWord 20 1) (natToWord 20 1)).val = false ∧
       ¬ ((1 / 4 : ℝ) < keepEstVal (256 : ℝ) m1 0 0)) ∧
     ((ramKeepThreshold 20 (natToWord 20 255) (natToWord 20 1) (natToWord 20 1)).val = true ∧
       (1 / 4 : ℝ) < keepEstVal (255 : ℝ) m1 0 0) ∧
     ((ramKeepThreshold 20 (natToWord 20 257) (natToWord 20 1) (natToWord 20 1)).val = false ∧
       ¬ ((1 / 4 : ℝ) < keepEstVal (257 : ℝ) m1 0 0)) ∧
     ((ramKeepThreshold 20 (natToWord 20 768) (natToWord 20 1) (natToWord 20 9)).val = false ∧
       ¬ ((1 / 4 : ℝ) < keepEstVal (768 : ℝ) m9 0 0)) ∧
     ((ramKeepThreshold 20 (natToWord 20 7679) (natToWord 20 10) (natToWord 20 9)).val = true ∧
       (1 / 4 : ℝ) < keepEstVal ((7679 : ℝ) / 10) m9 0 0)) ∧
    (let sp : SharpRetainedSpaceBreakdown := ⟨1000, 2 * (4 + 8), 50⟩
     let st := runTwoBankSchedule 4 8 1000 50 (some 19) 20
     (sp.dataQubits = 1000 ∧ sp.bankQubits = 24 ∧ sp.ancQubits = 50 ∧
       sp.extraAuxQubits = 74 ∧ sp.totalPeakQubits = 1074 ∧
       sp.totalPeakQubits = sp.dataQubits + sp.extraAuxQubits) ∧
     (2 * (4 + 8) < 20 * 4 * Nat.clog 2 (15 + 1)) ∧
     (st.dataWires = 1000 ∧ st.bankWires = 24 ∧ st.auxWires = 74 ∧ st.totalWires = 1074 ∧
       st.bankWires < 20 * 4 * Nat.clog 2 (15 + 1))) :=
  ⟨regression_item08_three_distinct_pulses,
   regression_item08_entangled_retained_data,
   regression_item08_truncation_boundary,
   regression_item08_zero_count,
   regression_item08_sqrt_threshold_and_tie,
   regression_item08_wire_separation_and_compression⟩

end Item08Regressions

end

end WUP.GeneralTomography
