/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

WUP.GeneralTomography.CompiledRetained:
Genuine Unseeded Finite-Precision Compiled Retained-Batch Stage Protocol (`q = 2`)
for Main Theorem 2 (`thm:main-general`):
- Section 1: Exact block encodings `avgRegisterEffectBlockEnc` of `(1/2) • avgRegisterOp h_avg (E i)`
  and its square on `Fin h_avg → d` built from `effectBlockEnc`, `lcuExactBlockEnc`, `padBlockEnc`,
  and `reusableProdUnitary`.
- Section 2: Clean-simulated retained-batch prefix unitary `compiledKeepPrefixUnitary` on a shared
  `TaylorAnc` clean workspace (`keepPulseLayerBlockEnc` + `clean_sim_general_anc_of_ge` +
  `cleanSimSeq_vec_err`), plus Duhamel operator-norm perturbation bounds for `keepPrefixUnitary`.
- Section 3: Elementary `2^{p_bits}`-grid midpoint seed discretization (`gridMid`, `gridVec`,
  `gridCellIdx`, `volume_sq_band_le`, `avgBox_keepBetaRaw_band_le`, `keepBetaRaw_lipschitz_Icc`,
  threshold agreement for `keepCrossing`, `keepActive`, and `nextPeelingSigns`).
- Section 4: Unseeded 2-step `CostedBatchProtocol` `compiledRetainedStageCosted` with locked
  worst-case copies, uniform TV (`≤ ξ_stage`), work, gate, and peak live-qubit bounds.
-/

import WUP.GeneralTomography.CompiledProtoCore

set_option linter.unusedVariables false
set_option maxHeartbeats 400000

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

namespace WUP.GeneralTomography

noncomputable section

local instance instDecidableEqTaylorAncRet (m : ℕ) (A : Type) [DecidableEq A] :
    DecidableEq (TaylorAnc m A) :=
  @instDecidableEqProd _ _ inferInstance
    (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance inferInstance))

local instance instDecidableEqKeepCntRet (T M N : ℕ) :
    DecidableEq (KeepCnt T M N) :=
  @Fintype.decidablePiFintype _ _ (fun _ => inferInstance) inferInstance

local instance instDecidableEqKeepSpaceRet (B M T N : ℕ) (d_reg : Type) [DecidableEq d_reg] :
    DecidableEq (KeepSpace B M T N d_reg) :=
  @instDecidableEqProd _ _
    (@Fintype.decidablePiFintype _ _ (fun _ => inferInstance) inferInstance)
    (instDecidableEqKeepCntRet T M N)

/-! ## Section 1: Exact Block Encodings of Register-Averaged Compiled Effects -/

section AvgRegisterEffectBlockEnc

open scoped Matrix.Norms.L2Operator

/-- Ancilla type for exact block encoding of `(1 / 2) • avgRegisterOp h_avg (E i)` on `Fin h_avg → d`. -/
abbrev AvgRegEffectAnc (h_avg : ℕ) (W Y : Type) :=
  Qubit × (Fin h_avg × EffectAnc W Y 0)

instance instDecidableEqAvgRegEffectAnc (h_avg : ℕ) (W Y : Type) [DecidableEq W] [DecidableEq Y] :
    DecidableEq (AvgRegEffectAnc h_avg W Y) :=
  @instDecidableEqProd _ _ inferInstance
    (@instDecidableEqProd _ _ inferInstance
      (@instDecidableEqProd _ _ (@instDecidableEqProd _ _ inferInstance inferInstance)
        (@instDecidableEqProd _ _ inferInstance inferInstance)))

/-- Lift a block-encoding unitary `U : Matrix (A × d) (A × d) ℂ` to register `k : Fin h` of `Fin h → d`. -/
def liftEffectToReg {h : ℕ} {A d : Type} [DecidableEq d]
    (k : Fin h) (U : Matrix (A × d) (A × d) ℂ) :
    Matrix (A × (Fin h → d)) (A × (Fin h → d)) ℂ :=
  Matrix.of fun p q =>
    if ∀ l : Fin h, l ≠ k → p.2 l = q.2 l then U (p.1, p.2 k) (q.1, q.2 k) else 0

lemma liftEffectToReg_unitary {h : ℕ} {A d : Type} [Fintype A] [DecidableEq A]
    [Fintype d] [DecidableEq d]
    (k : Fin h) {U : Matrix (A × d) (A × d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (A × d) ℂ) :
    liftEffectToReg k U ∈ Matrix.unitaryGroup (A × (Fin h → d)) ℂ := by
  have hUU := (Matrix.mem_unitaryGroup_iff).mp hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftEffectToReg, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases hrest : ∀ l : Fin h, l ≠ k → x₁ l = x₂ l
  · have hinner : ∀ a : A,
        (∑ z : Fin h → d,
          (if ∀ l, l ≠ k → x₁ l = z l then U (a₁, x₁ k) (a, z k) else 0) *
          star (if ∀ l, l ≠ k → x₂ l = z l then U (a₂, x₂ k) (a, z k) else 0)) =
        ∑ y : d, U (a₁, x₁ k) (a, y) * star (U (a₂, x₂ k) (a, y)) := by
      intro a
      let f : d → Fin h → d := fun y => Function.update x₁ k y
      have hsupp : ∀ z : Fin h → d, (∀ l, l ≠ k → x₁ l = z l) → z = f (z k) := fun z hz => by
        funext l; by_cases hl : l = k
        · subst hl; simp [f]
        · simp [f, hl, hz l hl]
      calc ∑ z : Fin h → d, _
          = ∑ z ∈ Finset.univ.image f,
              (if ∀ l, l ≠ k → x₁ l = z l then U (a₁, x₁ k) (a, z k) else 0) *
              star (if ∀ l, l ≠ k → x₂ l = z l then U (a₂, x₂ k) (a, z k) else 0) := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hzn => ?_
            by_cases hz : ∀ l, l ≠ k → x₁ l = z l
            · exact absurd (Finset.mem_image.mpr ⟨z k, Finset.mem_univ _, (hsupp z hz).symm⟩) hzn
            · simp [hz]
        _ = ∑ y : d,
              (if ∀ l, l ≠ k → x₁ l = f y l then U (a₁, x₁ k) (a, f y k) else 0) *
              star (if ∀ l, l ≠ k → x₂ l = f y l then U (a₂, x₂ k) (a, f y k) else 0) := by
            refine Finset.sum_image fun y₁ _ y₂ _ hEq => ?_
            have := congrFun hEq k; simpa [f] using this
        _ = ∑ y : d, U (a₁, x₁ k) (a, y) * star (U (a₂, x₂ k) (a, y)) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have h1 : ∀ l, l ≠ k → x₁ l = f y l := fun l hl => by simp [f, hl]
            have h2 : ∀ l, l ≠ k → x₂ l = f y l := fun l hl => by simp [f, hl, (hrest l hl).symm]
            rw [ite_eq_left h1, ite_eq_left h2]
            simp [f]
    simp_rw [hinner]
    have hxy := congrFun₂ hUU (a₁, x₁ k) (a₂, x₂ k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
      Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq] at hxy
    rw [hxy]
    have heq_x : x₁ = x₂ ↔ x₁ k = x₂ k := ⟨fun h => congrFun h k, fun hk =>
      funext fun l => if hlk : l = k then hlk ▸ hk else hrest l hlk⟩
    by_cases ha : a₁ = a₂ <;> by_cases hx : x₁ k = x₂ k <;> simp [ha, hx, heq_x]
  · have hne : x₁ ≠ x₂ := fun h => hrest (fun l _ => congrFun h l)
    simp only [hne, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ l, l ≠ k → x₁ l = z l
    · have h2 : ¬ ∀ l, l ≠ k → x₂ l = z l := fun h2 => hrest fun l hl => (h1 l hl).trans (h2 l hl).symm
      simp only [h2, ↓reduceIte, star_zero, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

lemma liftEffectToReg_zeroBlock {h : ℕ} {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (k : Fin h) (U : Matrix (A × d) (A × d) ℂ) (E : HermitianMat d ℂ)
    (hU_zb : zeroBlock U = E.mat) :
    zeroBlock (liftEffectToReg k U) = (regHerm k E).mat := by
  ext x y
  have hxy := congrFun₂ hU_zb (x k) (y k)
  simp only [zeroBlock_apply] at hxy
  simp only [zeroBlock_apply, liftEffectToReg, regHerm_mat, regOp_apply, Matrix.of_apply, hxy]

lemma avgRegisterOp_smul {h : ℕ} {d : Type} [DecidableEq d] (c : ℝ) (E : HermitianMat d ℂ) :
    avgRegisterOp h (c • E) = c • avgRegisterOp h E := by
  apply Subtype.ext
  change (avgRegisterOp h (c • E)).mat = (c • avgRegisterOp h E).mat
  unfold avgRegisterOp
  rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, HermitianMat.mat_smul,
    HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, regHerm_mat, regOp_apply,
    HermitianMat.mat_smul, Complex.real_smul]
  have hterm : ∀ k : Fin h,
      (if ∀ a : Fin h, a ≠ k → x a = y a then (c : ℂ) * E.mat (x k) (y k) else 0) =
      (c : ℂ) * (if ∀ a : Fin h, a ≠ k → x a = y a then E.mat (x k) (y k) else 0) := fun k => by
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- **Exact block encodings of `(1/2) • avgRegisterOp h_avg (E i)` and its square:**
    Given `V : Fin M → U((W × Y) × d)` and binary acceptance table `acc`, constructs exact
    unitary zero-block encodings `U_A_reg i` of `(1/2) • avgRegisterOp h_avg (E i)` (via LCU over
    `Fin h_avg` + 1-qubit `padBlockEnc` for `1/2`) and `U_D_reg i` of its square (via
    `reusableProdUnitary (m := 2)`). -/
theorem avgRegisterEffectBlockEnc {M h_avg : ℕ} {W Y d : Type}
    [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [DecidableEq Y] [Zero Y]
    [Fintype d] [DecidableEq d]
    [NeZero h_avg] (hh : 0 < h_avg)
    (V : Fin M → Matrix ((W × Y) × d) ((W × Y) × d) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W × Y) × d) ℂ)
    (acc : Fin M → Y → ℕ) (hacc : ∀ i y, acc i y ≤ 2 ^ 0) :
    let E : Fin M → HermitianMat d ℂ := fun i => compiledEffect (b := 0) V hV acc i
    let Rbar : Fin M → HermitianMat (Fin h_avg → d) ℂ :=
      fun i => (1 / 2 : ℝ) • avgRegisterOp h_avg (E i)
    ∃ (U_A_reg : Fin M → Matrix (AvgRegEffectAnc h_avg W Y × (Fin h_avg → d))
                                (AvgRegEffectAnc h_avg W Y × (Fin h_avg → d)) ℂ)
      (U_D_reg : Fin M → Matrix ((ZMod (2 ^ counterBits 2) × AvgRegEffectAnc h_avg W Y) × (Fin h_avg → d))
                                ((ZMod (2 ^ counterBits 2) × AvgRegEffectAnc h_avg W Y) × (Fin h_avg → d)) ℂ),
      (∀ i, IsBlockEncoding (U_A_reg i) (Rbar i).mat 1 0) ∧
      (∀ i, IsBlockEncoding (U_D_reg i) ((Rbar i) ^ 2).mat 1 0) := by
  intro E Rbar
  have hh_R : (0 : ℝ) < (h_avg : ℝ) := Nat.cast_pos.mpr hh
  let U_avg : Fin M → Matrix ((Fin h_avg × EffectAnc W Y 0) × (Fin h_avg → d))
                             ((Fin h_avg × EffectAnc W Y 0) × (Fin h_avg → d)) ℂ := fun i =>
    lcuExactBlockEnc hh (fun _ => (1 : ℝ)) (fun _ => (1 : ℂ))
      (fun k => liftEffectToReg k (effectBlockEnc V acc true i))
  have hUavg_be : ∀ i, IsBlockEncoding (U_avg i) (avgRegisterOp h_avg (E i)).mat 1 0 := by
    intro i
    have hlcu := lcuExactBlockEnc_isBlockEncoding hh (w := fun _ => (1 : ℝ))
      (fun _ => zero_le_one) (by simp; exact hh) (sgn := fun _ => (1 : ℂ)) (fun _ => norm_one)
      (fun k => liftEffectToReg_unitary k (effectBlockEnc_unitary V hV acc true i))
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hlcu.2)
    have hsum1 : ((∑ _k : Fin h_avg, (1 : ℝ) : ℝ) : ℂ) = ((h_avg : ℝ) : ℂ) := by simp
    rw [hsum1] at h0
    have hzb_k : ∀ k : Fin h_avg,
        zeroBlock (liftEffectToReg k (effectBlockEnc V acc true i)) = (regHerm k (E i)).mat := fun k =>
      liftEffectToReg_zeroBlock k _ (E i) (effectBlockEnc_true_zeroBlock V hV acc hacc i)
    simp only [Complex.ofReal_one, one_mul, one_smul, hzb_k] at h0
    have hh_ne : ((h_avg : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_R.ne'
    have hmul := congrArg (fun M => ((h_avg : ℝ)⁻¹ : ℂ) • M) h0
    rw [smul_smul, inv_mul_cancel₀ hh_ne, one_smul] at hmul
    have hzb : zeroBlock (U_avg i) = (avgRegisterOp h_avg (E i)).mat := by
      rw [← hmul]
      unfold avgRegisterOp
      rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
      ext a b; simp [Complex.real_smul]
    exact ⟨hlcu.1, by rw [hzb, Complex.ofReal_one, one_smul, sub_self, norm_zero]⟩
  let U_A_reg : Fin M → Matrix (AvgRegEffectAnc h_avg W Y × (Fin h_avg → d))
                               (AvgRegEffectAnc h_avg W Y × (Fin h_avg → d)) ℂ := fun i =>
    padBlockEnc (U_avg i) 1 2
  have hUA_be : ∀ i, IsBlockEncoding (U_A_reg i) (Rbar i).mat 1 0 := by
    intro i
    have hpad := IsBlockEncoding.pad_scale (hUavg_be i) (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hpad.2)
    have hzb : zeroBlock (U_A_reg i) = (Rbar i).mat := by
      have hmul := congrArg (fun M => ((1 / 2 : ℝ) : ℂ) • M) h0
      simp only [smul_smul] at hmul
      have hhalf : ((1 / 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) = 1 := by norm_num
      rw [hhalf, one_smul] at hmul
      dsimp only [U_A_reg, Rbar]
      rw [← hmul, HermitianMat.mat_smul]
      ext a b; simp [Complex.real_smul]
    exact ⟨hpad.1, by rw [hzb, Complex.ofReal_one, one_smul, sub_self, norm_zero]⟩
  let U_D_reg : Fin M → Matrix ((ZMod (2 ^ counterBits 2) × AvgRegEffectAnc h_avg W Y) × (Fin h_avg → d))
                               ((ZMod (2 ^ counterBits 2) × AvgRegEffectAnc h_avg W Y) × (Fin h_avg → d)) ℂ :=
    fun i => reusableProdUnitary (m := 2) (fun _ : Fin 2 => U_A_reg i)
  have hUD_be : ∀ i, IsBlockEncoding (U_D_reg i) ((Rbar i) ^ 2).mat 1 0 := by
    intro i
    have hUA_zb : zeroBlock (U_A_reg i) = (Rbar i).mat := by
      have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp (hUA_be i).2)
      simpa using h0.symm
    refine ⟨reusableProdUnitary_unitary (fun _ => (hUA_be i).1), ?_⟩
    have hzb : zeroBlock (U_D_reg i) = ((Rbar i) ^ 2).mat := by
      rw [reusableProdUnitary_zeroBlock]
      simp only [matFinProd, Matrix.mul_one, hUA_zb, HermitianMat.mat_pow, sq]
    rw [hzb, Complex.ofReal_one, one_smul, sub_self, norm_zero]
  exact ⟨U_A_reg, U_D_reg, hUA_be, hUD_be⟩

end AvgRegisterEffectBlockEnc

/-! ## Section 2: Compiled Retained-Batch Prefix Unitary & Duhamel Perturbation -/

section CompiledKeepPrefix

open scoped Matrix.Norms.L2Operator

/-- Specialize `clean_sim_general_anc_of_ge` at `ref := PUnit` to match the no-reference clean
    embedding used in `cleanSimSeq_vec_err` and `cleanSimPOVM_tvDist_le`. -/
lemma clean_sim_noRef_of_ge {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (U_A : Matrix (A × d) (A × d) ℂ) (hU : U_A ∈ Matrix.unitaryGroup (A × d) ℂ)
    (H : HermitianMat d ℂ) (hH : zeroBlock U_A = H.mat)
    (t : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {r m : ℕ} (hr1 : 1 ≤ r) (hrt : 2 * |t| ≤ (r : ℝ))
    (hm : 2 * Real.logb 2 (4 * (r : ℝ) / ξ) ≤ (m : ℝ)) :
    let V := cleanSimUnitary U_A t r m
    V ∈ Matrix.unitaryGroup (TaylorAnc m A × d) ℂ ∧
    ∀ (ψ : EuclideanSpace ℂ d), ‖ψ‖ = 1 →
      let emb : EuclideanSpace ℂ d → EuclideanSpace ℂ (TaylorAnc m A × d) :=
        fun v => WithLp.toLp 2 (fun p => if p.1 = 0 then v.ofLp p.2 else 0)
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V (emb ψ) -
        emb (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ)‖ ≤ ξ := by
  intro V
  have hcs := clean_sim_general_anc_of_ge U_A hU H hH t hξ0 hξ1 hr1 hrt hm
  refine ⟨hcs.1, fun ψ hψ => ?_⟩
  intro emb
  let ψ' : EuclideanSpace ℂ (d × PUnit) := WithLp.toLp 2 (fun p => ψ.ofLp p.1)
  have hψ' : ‖ψ'‖ = 1 := by
    have hsq : ‖ψ'‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, ψ', Fintype.sum_prod_type, Fintype.sum_unique]
    rw [hψ] at hsq
    nlinarith [norm_nonneg ψ']
  have hbound := hcs.2 (ref := PUnit) ψ' hψ'
  have hnorm_eq :
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V (emb ψ) -
        emb (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := PUnit) V) (embedClean ψ') -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := PUnit) (unitaryEvol H t)) ψ')‖ := by
    have hsq :
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V (emb ψ) -
          emb (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ)‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := PUnit) V) (embedClean ψ') -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := PUnit) (unitaryEvol H t)) ψ')‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_unique]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
      congr 2
      simp only [PiLp.sub_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        emb, embedClean, liftWorkRef, liftRef, ψ', Matrix.of_apply, Fintype.sum_prod_type,
        Fintype.sum_unique, ↓reduceIte]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) V (emb ψ) -
        emb (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ)),
      norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := PUnit) V) (embedClean ψ') -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := PUnit) (unitaryEvol H t)) ψ'))]
  rw [hnorm_eq]
  exact hbound

lemma keepPrefixUnitary_eq_matFinProd (B : ℕ) {M T N : ℕ} {d_reg : Type}
    [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ) (u : Fin T → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ T),
      keepPrefixUnitary B S (N := N) b_star u k hk =
        matFinProd k (fun a : Fin k =>
          let j : Fin T := ⟨a.val, lt_of_lt_of_le a.isLt hk⟩
          unitaryEvol (WUP.WeakMeasurement.keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc))
            (keepEffTime T b_star u j))
  | 0, _ => rfl
  | k + 1, hk => by
      dsimp only [keepPrefixUnitary, matFinProd]
      rw [keepPrefixUnitary_eq_matFinProd B S b_star u k (Nat.le_of_succ_le hk)]
      rfl

lemma unitaryEvol_scale_eq {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) {α t : ℝ} (hα : α ≠ 0) :
    unitaryEvol (α⁻¹ • H) (t * α) = unitaryEvol H t := by
  unfold unitaryEvol
  congr 1
  ext x y
  simp only [Matrix.smul_apply, HermitianMat.mat_smul, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_inv]
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  field_simp [hαC]

/-- **Compiled clean-workspace retained-batch prefix unitary:**
    Given exact zero-block encodings `U_S i` of `S i` on `d_reg`, clean-simulates every active
    layer `j : Fin T` of `keepPrefixUnitary B S b_star u_hat T le_rfl` on ONE shared clean
    workspace `TaylorAnc m_sim (KeepLayerAnc M B A)` (applying identity `1` on inactive layers)
    to total clean-workspace vector error `≤ ξ_sim`. -/
theorem compiledKeepPrefixUnitary {M T N B : ℕ} {A d_reg : Type}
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
    (hm_ge : 2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_sim / (T : ℝ))) ≤ (m_sim : ℝ)) :
    ∃ V_tot : Matrix (TaylorAnc m_sim (KeepLayerAnc M B A) × KeepSpace B M T N d_reg)
                     (TaylorAnc m_sim (KeepLayerAnc M B A) × KeepSpace B M T N d_reg) ℂ,
      V_tot ∈ Matrix.unitaryGroup (TaylorAnc m_sim (KeepLayerAnc M B A) × KeepSpace B M T N d_reg) ℂ ∧
      ∀ ψ : EuclideanSpace ℂ (KeepSpace B M T N d_reg), ‖ψ‖ = 1 →
        let emb : EuclideanSpace ℂ (KeepSpace B M T N d_reg) →
            EuclideanSpace ℂ (TaylorAnc m_sim (KeepLayerAnc M B A) × KeepSpace B M T N d_reg) :=
          fun v => WithLp.toLp 2 (fun p => if p.1 = 0 then v.ofLp p.2 else 0)
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V_tot (emb ψ) -
          emb (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (keepPrefixUnitary B S (N := N) b_star u_hat T le_rfl) ψ)‖ ≤ ξ_sim := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hξ_lay0 : 0 < ξ_sim / (T : ℝ) := div_pos hξ0 hT_pos
  have hξ_lay1 : ξ_sim / (T : ℝ) < 1 := by
    rw [div_lt_one hT_pos]
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hlayer : ∀ j : Fin T,
      ∃ V_j : Matrix (TaylorAnc m_sim (KeepLayerAnc M B A) × KeepSpace B M T N d_reg)
                     (TaylorAnc m_sim (KeepLayerAnc M B A) × KeepSpace B M T N d_reg) ℂ,
        V_j ∈ Matrix.unitaryGroup _ ℂ ∧
        ∀ ψ : EuclideanSpace ℂ (KeepSpace B M T N d_reg), ‖ψ‖ = 1 →
          let emb : EuclideanSpace ℂ (KeepSpace B M T N d_reg) →
              EuclideanSpace ℂ (TaylorAnc m_sim (KeepLayerAnc M B A) × KeepSpace B M T N d_reg) :=
            fun v => WithLp.toLp 2 (fun p => if p.1 = 0 then v.ofLp p.2 else 0)
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V_j (emb ψ) -
            emb (Matrix.toEuclideanCLM (𝕜 := ℂ)
              (unitaryEvol (WUP.WeakMeasurement.keepPulseH B S (N := N) j (keepBetaRaw T u_hat j.castSucc))
                (keepEffTime T b_star u_hat j)) ψ)‖ ≤ ξ_sim / (T : ℝ) := by
    intro j
    by_cases hact : keepActive T b_star u_hat j
    · have hβ_pos : 0 < keepBetaRaw T u_hat j.castSucc := keepBetaRaw_pos hu_pos j.castSucc
      have hβ_lt : keepBetaRaw T u_hat j.castSucc < b_star := keepActive_lt_bstar hT hb1 hact
      obtain ⟨U_pad, hpad_be, hα_ub⟩ :=
        keepPulseLayerBlockEnc hM hN hB S U_S hU_S hU_zb j hβ_pos hβ_lt.le
      set β_j := keepBetaRaw T u_hat j.castSucc
      set α_raw : ℝ := (M : ℝ) * (4 * β_j * Real.sqrt ((4096 : ℝ) * (N : ℝ)) + β_j ^ 2)
      set α_pad : ℕ := 2 ^ Nat.clog 2 ⌈α_raw⌉₊
      have hα_pos : (0 : ℝ) < (α_pad : ℝ) := by positivity
      let H_j := WUP.WeakMeasurement.keepPulseH B S (N := N) j β_j
      let H_sc : HermitianMat (KeepSpace B M T N d_reg) ℂ := ((α_pad : ℝ)⁻¹) • H_j
      have hU_zb_sc : zeroBlock U_pad = H_sc.mat := by
        have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hpad_be.2)
        have hαC : ((α_pad : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
        have hmul := congrArg (fun X => (((α_pad : ℝ)⁻¹ : ℝ) : ℂ) • X) h0
        simp only [smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hαC, one_smul] at hmul
        rw [← hmul]
        dsimp only [H_sc, H_j]; rw [HermitianMat.mat_smul]
        ext a b; simp [Complex.real_smul]
      set t_j : ℝ := keepEffTime T b_star u_hat j
      have ht_nn : 0 ≤ t_j := by
        dsimp only [t_j, keepEffTime]; rw [ite_eq_left hact]; exact sq_nonneg _
      have ht_le1 : t_j ≤ 1 := by
        dsimp only [t_j, keepEffTime]; rw [ite_eq_left hact]
        nlinarith [hu_pos j, hu_le1 j]
      have hrt : 2 * |t_j * (α_pad : ℝ)| ≤ (r_sim : ℝ) := by
        rw [abs_of_nonneg (mul_nonneg ht_nn hα_pos.le)]
        have h1 : t_j * (α_pad : ℝ) ≤ (α_pad : ℝ) := by nlinarith
        linarith
      have hcs := clean_sim_noRef_of_ge U_pad hpad_be.1 H_sc hU_zb_sc (t_j * (α_pad : ℝ))
        hξ_lay0 hξ_lay1 hr1 hrt hm_ge
      refine ⟨cleanSimUnitary U_pad (t_j * (α_pad : ℝ)) r_sim m_sim, hcs.1, fun ψ hψ => ?_⟩
      have hev : unitaryEvol H_sc (t_j * (α_pad : ℝ)) = unitaryEvol H_j t_j :=
        unitaryEvol_scale_eq H_j hα_pos.ne'
      rw [← hev]
      exact hcs.2 ψ hψ
    · refine ⟨1, one_mem _, fun ψ _ => ?_⟩
      have ht0 : keepEffTime T b_star u_hat j = 0 := by unfold keepEffTime; simp [hact]
      rw [ht0, unitaryEvol_zero]
      have hsub : Matrix.toEuclideanCLM (𝕜 := ℂ)
          (1 : Matrix (TaylorAnc m_sim (KeepLayerAnc M B A) × KeepSpace B M T N d_reg) _ ℂ)
          (WithLp.toLp 2 (fun p => if p.1 = 0 then ψ.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p => if p.1 = 0 then
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (KeepSpace B M T N d_reg) _ ℂ) ψ).ofLp p.2 else 0) = 0 := by
        ext ⟨w, x⟩
        simp
      change ‖_‖ ≤ ξ_sim / (T : ℝ)
      rw [hsub, norm_zero]
      exact hξ_lay0.le
  choose V_lay hV_u hV_err using hlayer
  refine ⟨matFinProd T V_lay, matFinProd_unitary V_lay hV_u, fun ψ hψ => ?_⟩
  rw [keepPrefixUnitary_eq_matFinProd]
  have hseq := cleanSimSeq_vec_err T V_lay hV_u
    (fun j => unitaryEvol (WUP.WeakMeasurement.keepPulseH B S (N := N) j (keepBetaRaw T u_hat j.castSucc))
      (keepEffTime T b_star u_hat j))
    (fun j => unitaryEvol_unitary _ _)
    (fun _ => ξ_sim / (T : ℝ))
    (fun j φ hφ => hV_err j φ hφ) ψ hψ
  refine hseq.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ ξ_sim hT_pos.ne']

/-- Exact operator-norm upper bound on `keepPulseH` from any exact block encoding `U_S` of `S`. -/
lemma keepPulseH_norm_le {M T N B : ℕ} {A d_reg : Type}
    [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d_reg] [DecidableEq d_reg]
    [NeZero M] [NeZero B]
    (hM : 0 < M) (hN : 0 < N) (hB : 0 < B)
    (S : Fin M → HermitianMat d_reg ℂ)
    (U_S : Fin M → Matrix (A × d_reg) (A × d_reg) ℂ)
    (hU_S : ∀ i, U_S i ∈ Matrix.unitaryGroup (A × d_reg) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_S i) = (S i).mat)
    (j : Fin T) {β b_star : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ b_star) :
    ‖(WUP.WeakMeasurement.keepPulseH B S (N := N) j β).mat‖ ≤
      2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N : ℝ)) + b_star ^ 2) + 2 := by
  obtain ⟨U_pad, hpad_be, hα_ub⟩ := keepPulseLayerBlockEnc hM hN hB S U_S hU_S hU_zb j hβ_pos hβ_le
  set α_pad : ℕ := 2 ^ Nat.clog 2 ⌈(M : ℝ) * (4 * β * Real.sqrt ((4096 : ℝ) * (N : ℝ)) + β ^ 2)⌉₊
  have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hpad_be.2)
  have hmat : (WUP.WeakMeasurement.keepPulseH B S (N := N) j β).mat = ((α_pad : ℝ) : ℂ) • zeroBlock U_pad := h0
  rw [hmat, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg α_pad)]
  have hzb1 : ‖zeroBlock U_pad‖ ≤ 1 := zeroBlock_norm_le_one hpad_be.1
  calc (α_pad : ℝ) * ‖zeroBlock U_pad‖ ≤ (α_pad : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hzb1 (Nat.cast_nonneg α_pad)
    _ = (α_pad : ℝ) := mul_one _
    _ ≤ _ := hα_ub

/-- Operator-norm Lipschitz bound for `keepPulseH` in `β`, via the 2×2 algebraic extraction from
    `β = 1` and `β = 2`. -/
lemma keepPulseH_sub_norm_le {M T N B : ℕ} {A d_reg : Type}
    [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d_reg] [DecidableEq d_reg]
    [NeZero M] [NeZero B]
    (hM : 0 < M) (hN : 0 < N) (hB : 0 < B)
    (S : Fin M → HermitianMat d_reg ℂ)
    (U_S : Fin M → Matrix (A × d_reg) (A × d_reg) ℂ)
    (hU_S : ∀ i, U_S i ∈ Matrix.unitaryGroup (A × d_reg) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_S i) = (S i).mat)
    (j : Fin T) {b_star β₁ β₂ : ℝ} (hb2 : 2 ≤ b_star)
    (hβ₁0 : 0 ≤ β₁) (hβ₁ : β₁ ≤ b_star) (hβ₂0 : 0 ≤ β₂) (hβ₂ : β₂ ≤ b_star) :
    let α_max : ℝ := 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N : ℝ)) + b_star ^ 2) + 2
    ‖(WUP.WeakMeasurement.keepPulseH B S (N := N) j β₁).mat -
      (WUP.WeakMeasurement.keepPulseH B S (N := N) j β₂).mat‖ ≤
      (3 + 3 * b_star) * α_max * |β₁ - β₂| := by
  intro α_max
  have hH1 : ‖(WUP.WeakMeasurement.keepPulseH B S (N := N) j 1).mat‖ ≤ α_max :=
    keepPulseH_norm_le hM hN hB S U_S hU_S hU_zb j one_pos (by linarith)
  have hH2 : ‖(WUP.WeakMeasurement.keepPulseH B S (N := N) j 2).mat‖ ≤ α_max :=
    keepPulseH_norm_le hM hN hB S U_S hU_S hU_zb j (by norm_num) hb2
  let S₁ : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ :=
    ∑ i : Fin M, (counterLift j i (counterZ N 4096) +
      if hj : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i (counterY N 4096) else 0) *
      liftData (batchAvgA B S i).mat
  let S₂ : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ :=
    ∑ i : Fin M, liftData (batchAvgD B S i).mat
  have hS1_eq : S₁ = (2 : ℂ) • (WUP.WeakMeasurement.keepPulseH B S (N := N) j 1).mat -
      ((1 / 2 : ℝ) : ℂ) • (WUP.WeakMeasurement.keepPulseH B S (N := N) j 2).mat := by
    ext p q
    simp only [keepPulseH_mat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, S₁]
    push_cast; ring
  have hS2_eq : S₂ = (WUP.WeakMeasurement.keepPulseH B S (N := N) j 1).mat -
      ((1 / 2 : ℝ) : ℂ) • (WUP.WeakMeasurement.keepPulseH B S (N := N) j 2).mat := by
    ext p q
    simp only [keepPulseH_mat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, S₂]
    push_cast; ring
  have hS1_norm : ‖S₁‖ ≤ (5 / 2 : ℝ) * α_max := by
    rw [hS1_eq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  have hS2_norm : ‖S₂‖ ≤ (3 / 2 : ℝ) * α_max := by
    rw [hS2_eq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  have hdiff : (WUP.WeakMeasurement.keepPulseH B S (N := N) j β₁).mat -
      (WUP.WeakMeasurement.keepPulseH B S (N := N) j β₂).mat =
      ((β₁ - β₂ : ℝ) : ℂ) • S₁ - ((β₁ ^ 2 - β₂ ^ 2 : ℝ) : ℂ) • S₂ := by
    ext p q
    simp only [keepPulseH_mat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, S₁, S₂]
    push_cast; ring
  rw [hdiff]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hsq : |β₁ ^ 2 - β₂ ^ 2| ≤ 2 * b_star * |β₁ - β₂| := by
    have hfac : β₁ ^ 2 - β₂ ^ 2 = (β₁ + β₂) * (β₁ - β₂) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hα_nn : 0 ≤ α_max := by dsimp only [α_max]; positivity
  calc |β₁ - β₂| * ‖S₁‖ + |β₁ ^ 2 - β₂ ^ 2| * ‖S₂‖
      ≤ |β₁ - β₂| * ((5 / 2 : ℝ) * α_max) + (2 * b_star * |β₁ - β₂|) * ((3 / 2 : ℝ) * α_max) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hS1_norm (abs_nonneg _))
          (mul_le_mul hsq hS2_norm (norm_nonneg _) (by positivity))
    _ = ((5 / 2 : ℝ) + 3 * b_star) * α_max * |β₁ - β₂| := by ring
    _ ≤ (3 + 3 * b_star) * α_max * |β₁ - β₂| := by
        nlinarith [abs_nonneg (β₁ - β₂), hα_nn]

/-- Operator-norm telescoping for products of unitaries `‖matFinProd k U - matFinProd k V‖ ≤ ∑ ‖U_j - V_j‖`. -/
lemma matFinProd_unitary_sub_norm_le {d : Type} [Fintype d] [DecidableEq d] :
    ∀ (k : ℕ) (U V : Fin k → Matrix d d ℂ),
      (∀ j, U j ∈ Matrix.unitaryGroup d ℂ) →
      (∀ j, V j ∈ Matrix.unitaryGroup d ℂ) →
      ‖matFinProd k U - matFinProd k V‖ ≤ ∑ j : Fin k, ‖U j - V j‖
  | 0, _, _, _, _ => by simp [matFinProd]
  | k + 1, U, V, hU, hV => by
      dsimp only [matFinProd]
      rw [Fin.sum_univ_castSucc]
      have hU_prev : matFinProd k (fun j => U j.castSucc) ∈ Matrix.unitaryGroup d ℂ :=
        matFinProd_unitary (fun j => U j.castSucc) (fun j => hU j.castSucc)
      have hsplit : U (Fin.last k) * matFinProd k (fun j => U j.castSucc) -
          V (Fin.last k) * matFinProd k (fun j => V j.castSucc) =
          (U (Fin.last k) - V (Fin.last k)) * matFinProd k (fun j => U j.castSucc) +
          V (Fin.last k) * (matFinProd k (fun j => U j.castSucc) - matFinProd k (fun j => V j.castSucc)) := by
        rw [Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [hsplit]
      have h1 : ‖(U (Fin.last k) - V (Fin.last k)) * matFinProd k (fun j => U j.castSucc)‖ ≤
          ‖U (Fin.last k) - V (Fin.last k)‖ := by
        calc _ ≤ ‖U (Fin.last k) - V (Fin.last k)‖ * ‖matFinProd k (fun j => U j.castSucc)‖ :=
              norm_mul_le _ _
          _ ≤ ‖U (Fin.last k) - V (Fin.last k)‖ * 1 :=
              mul_le_mul_of_nonneg_left (unitary_l2_opNorm_le_one hU_prev) (norm_nonneg _)
          _ = _ := mul_one _
      have h2 : ‖V (Fin.last k) * (matFinProd k (fun j => U j.castSucc) - matFinProd k (fun j => V j.castSucc))‖ ≤
          ‖matFinProd k (fun j => U j.castSucc) - matFinProd k (fun j => V j.castSucc)‖ := by
        calc _ ≤ ‖V (Fin.last k)‖ * ‖matFinProd k (fun j => U j.castSucc) - matFinProd k (fun j => V j.castSucc)‖ :=
              norm_mul_le _ _
          _ ≤ 1 * ‖matFinProd k (fun j => U j.castSucc) - matFinProd k (fun j => V j.castSucc)‖ :=
              mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one (hV (Fin.last k))) (norm_nonneg _)
          _ = _ := one_mul _
      have ih := matFinProd_unitary_sub_norm_le k (fun j => U j.castSucc) (fun j => V j.castSucc)
        (fun j => hU j.castSucc) (fun j => hV j.castSucc)
      calc _ ≤ ‖(U (Fin.last k) - V (Fin.last k)) * matFinProd k (fun j => U j.castSucc)‖ +
            ‖V (Fin.last k) * (matFinProd k (fun j => U j.castSucc) - matFinProd k (fun j => V j.castSucc))‖ :=
          norm_add_le _ _
        _ ≤ ‖U (Fin.last k) - V (Fin.last k)‖ + ∑ j : Fin k, ‖U j.castSucc - V j.castSucc‖ := by linarith
        _ = _ := add_comm _ _

/-- **Duhamel perturbation bound for `keepPrefixUnitary` when active layers match:**
    If `u, v ∈ (0, 1]^T` agree on `keepActive` at every layer `j : Fin T`, with
    `|u j - v j| ≤ δ_u` and `|keepBetaRaw T u k - keepBetaRaw T v k| ≤ Δ_β` (`δ_u ≤ Δ_β`),
    then `‖keepPrefixUnitary ... v T - keepPrefixUnitary ... u T‖ ≤ 7 * T * b_star * α_max * Δ_β`. -/
lemma keepPrefixUnitary_sub_norm_le {M T N B : ℕ} {A d_reg : Type}
    [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d_reg] [DecidableEq d_reg]
    [NeZero M] [NeZero B]
    (hM : 0 < M) (hT : 1 ≤ T) (hN : 0 < N) (hB : 0 < B)
    (S : Fin M → HermitianMat d_reg ℂ)
    (U_S : Fin M → Matrix (A × d_reg) (A × d_reg) ℂ)
    (hU_S : ∀ i, U_S i ∈ Matrix.unitaryGroup (A × d_reg) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_S i) = (S i).mat)
    {b_star : ℝ} (hb2 : 2 ≤ b_star)
    (u v : Fin T → ℝ)
    (hu_pos : ∀ j, 0 < u j) (hu_le1 : ∀ j, u j ≤ 1)
    (hv_pos : ∀ j, 0 < v j) (hv_le1 : ∀ j, v j ≤ 1)
    (hact_eq : ∀ j : Fin T, keepActive T b_star v j ↔ keepActive T b_star u j)
    {δ_u Δ_β : ℝ} (hδ_nn : 0 ≤ δ_u) (hδ_le : δ_u ≤ Δ_β)
    (huv_u : ∀ j : Fin T, |v j - u j| ≤ δ_u)
    (huv_β : ∀ k : Fin (T + 1), |keepBetaRaw T v k - keepBetaRaw T u k| ≤ Δ_β) :
    let α_max : ℝ := 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N : ℝ)) + b_star ^ 2) + 2
    ‖keepPrefixUnitary B S (N := N) b_star v T le_rfl -
      keepPrefixUnitary B S (N := N) b_star u T le_rfl‖ ≤
      7 * (T : ℝ) * b_star * α_max * Δ_β := by
  intro α_max
  have hα_nn : 0 ≤ α_max := by dsimp only [α_max]; positivity
  have hΔ_nn : 0 ≤ Δ_β := hδ_nn.trans hδ_le
  rw [keepPrefixUnitary_eq_matFinProd, keepPrefixUnitary_eq_matFinProd]
  refine (matFinProd_unitary_sub_norm_le T _ _ (fun _ => unitaryEvol_unitary _ _)
    (fun _ => unitaryEvol_unitary _ _)).trans ?_
  have hper : ∀ j : Fin T,
      ‖unitaryEvol (WUP.WeakMeasurement.keepPulseH B S (N := N) j (keepBetaRaw T v j.castSucc))
          (keepEffTime T b_star v j) -
        unitaryEvol (WUP.WeakMeasurement.keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc))
          (keepEffTime T b_star u j)‖ ≤
      7 * b_star * α_max * Δ_β := by
    intro j
    by_cases hact : keepActive T b_star u j
    · have hact_v : keepActive T b_star v j := (hact_eq j).mpr hact
      set β_u := keepBetaRaw T u j.castSucc
      set β_v := keepBetaRaw T v j.castSucc
      set H_u := WUP.WeakMeasurement.keepPulseH B S (N := N) j β_u
      set H_v := WUP.WeakMeasurement.keepPulseH B S (N := N) j β_v
      set t_u := keepEffTime T b_star u j
      set t_v := keepEffTime T b_star v j
      have hβu_pos : 0 < β_u := keepBetaRaw_pos hu_pos j.castSucc
      have hβv_pos : 0 < β_v := keepBetaRaw_pos hv_pos j.castSucc
      have hβu_lt : β_u < b_star := keepActive_lt_bstar hT (by linarith) hact
      have hβv_lt : β_v < b_star := keepActive_lt_bstar hT (by linarith) hact_v
      have htu_eq : t_u = (u j) ^ 2 := by dsimp only [t_u, keepEffTime]; rw [ite_eq_left hact]
      have htv_eq : t_v = (v j) ^ 2 := by dsimp only [t_v, keepEffTime]; rw [ite_eq_left hact_v]
      have htu_nn : 0 ≤ t_u := by rw [htu_eq]; exact sq_nonneg _
      have htu_le1 : t_u ≤ 1 := by rw [htu_eq]; nlinarith [hu_pos j, hu_le1 j]
      have ht_diff : |t_v - t_u| ≤ 2 * δ_u := by
        rw [htv_eq, htu_eq]
        have hfac : (v j) ^ 2 - (u j) ^ 2 = (v j + u j) * (v j - u j) := by ring
        rw [hfac, abs_mul, abs_of_nonneg (by linarith [hv_pos j, hu_pos j])]
        exact mul_le_mul (by linarith [hv_le1 j, hu_le1 j]) (huv_u j) (abs_nonneg _) (by norm_num)
      have heq1 : unitaryEvol H_v t_v = unitaryEvol (t_v • H_v) 1 := by
        unfold unitaryEvol; congr 1; ext a b
        simp only [Matrix.smul_apply, HermitianMat.mat_smul, smul_eq_mul, Complex.real_smul,
          Complex.ofReal_one, mul_one]; ring
      have heq2 : unitaryEvol H_u t_u = unitaryEvol (t_u • H_u) 1 := by
        unfold unitaryEvol; congr 1; ext a b
        simp only [Matrix.smul_apply, HermitianMat.mat_smul, smul_eq_mul, Complex.real_smul,
          Complex.ofReal_one, mul_one]; ring
      rw [heq1, heq2]
      have hdu := duhamel_unitary_bound (t_v • H_v) (t_u • H_u) 1
      rw [abs_one, one_mul] at hdu
      have hsplit_mat : (t_v • H_v).mat - (t_u • H_u).mat =
          ((t_v - t_u : ℝ) : ℂ) • H_v.mat + (t_u : ℂ) • (H_v.mat - H_u.mat) := by
        ext a b
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, HermitianMat.mat_smul,
          Complex.real_smul, Complex.ofReal_sub, smul_eq_mul]; ring
      rw [hsplit_mat] at hdu
      have hHv_norm : ‖H_v.mat‖ ≤ α_max :=
        keepPulseH_norm_le hM hN hB S U_S hU_S hU_zb j hβv_pos hβv_lt.le
      have hHdiff_norm : ‖H_v.mat - H_u.mat‖ ≤ (3 + 3 * b_star) * α_max * |β_v - β_u| :=
        keepPulseH_sub_norm_le hM hN hB S U_S hU_S hU_zb j hb2 hβv_pos.le hβv_lt.le hβu_pos.le hβu_lt.le
      refine hdu.trans ((norm_add_le _ _).trans ?_)
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg htu_nn]
      have h1 : |t_v - t_u| * ‖H_v.mat‖ ≤ 2 * α_max * Δ_β := by
        calc |t_v - t_u| * ‖H_v.mat‖ ≤ (2 * δ_u) * α_max :=
              mul_le_mul ht_diff hHv_norm (norm_nonneg _) (by linarith)
          _ ≤ (2 * Δ_β) * α_max := mul_le_mul_of_nonneg_right (by linarith) hα_nn
          _ = 2 * α_max * Δ_β := by ring
      have h2 : t_u * ‖H_v.mat - H_u.mat‖ ≤ (3 + 3 * b_star) * α_max * Δ_β := by
        calc t_u * ‖H_v.mat - H_u.mat‖ ≤ 1 * ((3 + 3 * b_star) * α_max * |β_v - β_u|) :=
              mul_le_mul htu_le1 hHdiff_norm (norm_nonneg _) zero_le_one
          _ = (3 + 3 * b_star) * α_max * |β_v - β_u| := one_mul _
          _ ≤ (3 + 3 * b_star) * α_max * Δ_β :=
              mul_le_mul_of_nonneg_left (huv_β j.castSucc) (by positivity)
      have hsum : (2 + (3 + 3 * b_star)) * α_max * Δ_β ≤ 7 * b_star * α_max * Δ_β := by
        have hcoef : (2 + (3 + 3 * b_star) : ℝ) ≤ 7 * b_star := by linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hα_nn) hΔ_nn
      linarith
    · have hact_v : ¬ keepActive T b_star v j := fun hv => hact ((hact_eq j).mp hv)
      have htu0 : keepEffTime T b_star u j = 0 := by unfold keepEffTime; simp [hact]
      have htv0 : keepEffTime T b_star v j = 0 := by unfold keepEffTime; simp [hact_v]
      rw [htu0, htv0, unitaryEvol_zero, unitaryEvol_zero, sub_self, norm_zero]
      positivity
  calc ∑ j : Fin T, _ ≤ ∑ _j : Fin T, (7 * b_star * α_max * Δ_β) := Finset.sum_le_sum fun j _ => hper j
    _ = (T : ℝ) * (7 * b_star * α_max * Δ_β) := by simp
    _ = 7 * (T : ℝ) * b_star * α_max * Δ_β := by ring

end CompiledKeepPrefix

/-! ## Section 3: Elementary `2^{p_bits}`-Grid Midpoint Seed Discretization & Band Measure -/

section GridDiscretization

/-- Midpoint of cell `c : Fin (2 ^ p)` in the `2 ^ p`-dyadic partition of `[0, 1]`. -/
def gridMid (p : ℕ) (c : Fin (2 ^ p)) : ℝ :=
  (2 * (c.val : ℝ) + 1) / (2 : ℝ) ^ (p + 1)

/-- Explicit bijection between `Fin (2 ^ (T * p))` and `Fin T → Fin (2 ^ p)`. -/
def gridTupleEquiv (T p : ℕ) : Fin (2 ^ (T * p)) ≃ (Fin T → Fin (2 ^ p)) :=
  (Fintype.equivFinOfCardEq (α := Fin T → Fin (2 ^ p)) (by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
      ← pow_mul, mul_comm])).symm

/-- `T`-dimensional grid midpoint vector for cell `c : Fin (2 ^ (T * p))`. -/
def gridVec (T p : ℕ) (c : Fin (2 ^ (T * p))) : Fin T → ℝ :=
  fun j => gridMid p (gridTupleEquiv T p c j)

/-- Cell-snapping map sending `x ∈ [0, 1]` to its containing `2 ^ p`-dyadic cell index. -/
def gridCellIdx (p : ℕ) (x : ℝ) : Fin (2 ^ p) :=
  ⟨min (2 ^ p - 1) (Nat.floor (x * (2 : ℝ) ^ p)), by
    have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
    omega⟩

/-- Coordinatewise cell-snapping map `Fin T → ℝ → (Fin T → Fin (2 ^ p))`. -/
def gridSnapVec (T p : ℕ) (u : Fin T → ℝ) : Fin T → Fin (2 ^ p) :=
  fun j => gridCellIdx p (u j)

lemma gridMid_pos (p : ℕ) (c : Fin (2 ^ p)) : 0 < gridMid p c := by
  unfold gridMid; positivity

lemma gridMid_lt_one (p : ℕ) (c : Fin (2 ^ p)) : gridMid p c < 1 := by
  unfold gridMid
  have hden : (0 : ℝ) < (2 : ℝ) ^ (p + 1) := by positivity
  rw [div_lt_one hden, pow_succ]
  have hc : (c.val : ℝ) + 1 ≤ (2 : ℝ) ^ p := by exact_mod_cast c.isLt
  linarith

lemma gridMid_mem_Ioc (p : ℕ) (c : Fin (2 ^ p)) : gridMid p c ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨gridMid_pos p c, (gridMid_lt_one p c).le⟩

lemma abs_sub_gridMid_gridCellIdx_le (p : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |gridMid p (gridCellIdx p x) - x| ≤ 1 / (2 : ℝ) ^ (p + 1) := by
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h2p1 : (0 : ℝ) < (2 : ℝ) ^ (p + 1) := by positivity
  have h2pos : 0 < 2 ^ p := Nat.two_pow_pos p
  unfold gridMid gridCellIdx
  dsimp only
  by_cases hlt : x < 1
  · have hfl_lt : Nat.floor (x * (2 : ℝ) ^ p) < 2 ^ p :=
      (Nat.floor_lt (mul_nonneg hx0 h2p.le)).mpr (by push_cast; nlinarith)
    have hmin : min (2 ^ p - 1) (Nat.floor (x * (2 : ℝ) ^ p)) = Nat.floor (x * (2 : ℝ) ^ p) :=
      min_eq_right (by omega)
    rw [hmin]
    have hlo : (Nat.floor (x * (2 : ℝ) ^ p) : ℝ) ≤ x * (2 : ℝ) ^ p :=
      Nat.floor_le (mul_nonneg hx0 h2p.le)
    have hhi : x * (2 : ℝ) ^ p < (Nat.floor (x * (2 : ℝ) ^ p) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [abs_le]
    have hpow : (2 : ℝ) ^ (p + 1) = 2 * (2 : ℝ) ^ p := by rw [pow_succ, mul_comm]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ h2p1]
      have h1 : (-(1 / (2 : ℝ) ^ (p + 1)) + x) * (2 : ℝ) ^ (p + 1) = -1 + 2 * (x * (2 : ℝ) ^ p) := by
        rw [add_mul, neg_mul, one_div_mul_cancel h2p1.ne', hpow]; ring
      rw [h1]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ h2p1]
      have h1 : (1 / (2 : ℝ) ^ (p + 1) + x) * (2 : ℝ) ^ (p + 1) = 1 + 2 * (x * (2 : ℝ) ^ p) := by
        rw [add_mul, one_div_mul_cancel h2p1.ne', hpow]; ring
      rw [h1]; linarith
  · have hx_eq : x = 1 := le_antisymm hx1 (not_lt.mp hlt)
    subst hx_eq
    have hfl : Nat.floor ((1 : ℝ) * (2 : ℝ) ^ p) = 2 ^ p := by
      rw [one_mul]; exact_mod_cast Nat.floor_natCast (2 ^ p)
    rw [hfl, min_eq_left (Nat.sub_le _ _)]
    have hcast : ((2 ^ p - 1 : ℕ) : ℝ) = (2 : ℝ) ^ p - 1 := by
      rw [Nat.cast_sub h2pos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast]
    have hpow : (2 : ℝ) ^ (p + 1) = 2 * (2 : ℝ) ^ p := by rw [pow_succ, mul_comm]
    have heq : (2 * ((2 : ℝ) ^ p - 1) + 1) / (2 : ℝ) ^ (p + 1) - 1 = -1 / (2 : ℝ) ^ (p + 1) := by
      field_simp [h2p1.ne']; rw [hpow]; ring
    rw [heq, abs_div, abs_neg, abs_one, abs_of_pos h2p1]

lemma measurable_gridCellIdx (p : ℕ) : Measurable (gridCellIdx p) := by
  have hsing : ∀ a : Fin (2 ^ p), MeasurableSet (gridCellIdx p ⁻¹' {a}) := by
    intro a
    have h2p : 0 < 2 ^ p := Nat.two_pow_pos p
    have hmul : Measurable (fun x : ℝ => x * (2 : ℝ) ^ p) := measurable_id.mul measurable_const
    by_cases ha0 : a.val = 0
    · by_cases hp1 : 2 ^ p = 1
      · have huniv : gridCellIdx p ⁻¹' {a} = Set.univ := by
          ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
          ext; dsimp only [gridCellIdx]; omega
        rw [huniv]; exact MeasurableSet.univ
      · have hset : gridCellIdx p ⁻¹' {a} = {x : ℝ | x * (2 : ℝ) ^ p < 1} := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Fin.ext_iff, gridCellIdx, ha0]
          constructor
          · intro h
            have hfl0 : Nat.floor (x * (2 : ℝ) ^ p) = 0 := by omega
            exact Nat.floor_eq_zero.mp hfl0
          · intro hlt
            have hfl0 : Nat.floor (x * (2 : ℝ) ^ p) = 0 := Nat.floor_eq_zero.mpr hlt
            omega
        rw [hset]; exact measurableSet_lt hmul measurable_const
    · by_cases hatop : a.val = 2 ^ p - 1
      · have hset : gridCellIdx p ⁻¹' {a} = {x : ℝ | (a.val : ℝ) ≤ x * (2 : ℝ) ^ p} := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Fin.ext_iff, gridCellIdx]
          constructor
          · intro h
            have hge : a.val ≤ Nat.floor (x * (2 : ℝ) ^ p) := by omega
            exact (Nat.le_floor_iff' ha0).mp hge
          · intro hle
            have hge : a.val ≤ Nat.floor (x * (2 : ℝ) ^ p) := (Nat.le_floor_iff' ha0).mpr hle
            omega
        rw [hset]; exact measurableSet_le measurable_const hmul
      · have hset : gridCellIdx p ⁻¹' {a} =
            {x : ℝ | (a.val : ℝ) ≤ x * (2 : ℝ) ^ p} ∩ {x : ℝ | x * (2 : ℝ) ^ p < (a.val : ℝ) + 1} := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
            Fin.ext_iff, gridCellIdx]
          constructor
          · intro h
            have hfl : Nat.floor (x * (2 : ℝ) ^ p) = a.val := by omega
            have hnn : 0 ≤ x * (2 : ℝ) ^ p := by
              have := (Nat.le_floor_iff' ha0).mp hfl.ge
              linarith [Nat.cast_nonneg (α := ℝ) a.val]
            exact (Nat.floor_eq_iff hnn).mp hfl
          · rintro ⟨hlo, hhi⟩
            have hnn : 0 ≤ x * (2 : ℝ) ^ p := by linarith [Nat.cast_nonneg (α := ℝ) a.val]
            have hfl : Nat.floor (x * (2 : ℝ) ^ p) = a.val := (Nat.floor_eq_iff hnn).mpr ⟨hlo, hhi⟩
            omega
        rw [hset]
        exact (measurableSet_le measurable_const hmul).inter (measurableSet_lt hmul measurable_const)
  intro s _
  classical
  have hpre : gridCellIdx p ⁻¹' s = ⋃ a ∈ Finset.univ.filter (fun a => a ∈ s), gridCellIdx p ⁻¹' {a} := by
    ext x; simp
  rw [hpre]
  exact Finset.measurableSet_biUnion _ fun a _ => hsing a

lemma measurable_gridSnapVec (T p : ℕ) : Measurable (gridSnapVec T p) :=
  Measurable.of_eval fun j => (measurable_gridCellIdx p).comp (measurable_pi_apply j)

/-- Exact 1D grid-cell integral identity on `[0, 1]`. -/
lemma integral_gridCellIdx_eq (p : ℕ) (g : Fin (2 ^ p) → ℝ) :
    ∫ x in (0 : ℝ)..1, g (gridCellIdx p x) = (1 / (2 : ℝ) ^ p) * ∑ a : Fin (2 ^ p), g a := by
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  let pt : ℕ → ℝ := fun k => (k : ℝ) / (2 : ℝ) ^ p
  have hpt0 : pt 0 = 0 := by simp [pt]
  have hptN : pt (2 ^ p) = 1 := by simp [pt]
  have hcell : ∀ (k : ℕ) (hk : k < 2 ^ p),
      IntervalIntegrable (fun x => g (gridCellIdx p x)) MeasureTheory.volume (pt k) (pt (k + 1)) ∧
      ∫ x in (pt k)..(pt (k + 1)), g (gridCellIdx p x) =
        (1 / (2 : ℝ) ^ p) * g ⟨k, hk⟩ := by
    intro k hk
    have hle : pt k ≤ pt (k + 1) := by
      dsimp only [pt]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) h2p_pos.le
    have hae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc (pt k) (pt (k + 1)) →
        g (gridCellIdx p x) = g ⟨k, hk⟩ := by
      have hne_end : ∀ᵐ x ∂MeasureTheory.volume, x ≠ pt (k + 1) := by
        rw [MeasureTheory.ae_iff]
        simp
      filter_upwards [hne_end] with x hxne hxmem
      rw [Set.uIoc_of_le hle] at hxmem
      have hlo : (k : ℝ) < x * (2 : ℝ) ^ p := (div_lt_iff₀ h2p_pos).mp hxmem.1
      have hlt_pt : x < pt (k + 1) := lt_of_le_of_ne hxmem.2 hxne
      have hhi : x * (2 : ℝ) ^ p < (k : ℝ) + 1 := by
        have := (lt_div_iff₀ h2p_pos).mp hlt_pt
        push_cast at this; exact this
      have hfl : Nat.floor (x * (2 : ℝ) ^ p) = k :=
        (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) k])).mpr ⟨hlo.le, hhi⟩
      have hidx : gridCellIdx p x = ⟨k, hk⟩ := by
        ext; dsimp only [gridCellIdx]; rw [hfl]; exact min_eq_right (by omega)
      rw [hidx]
    have hint : IntervalIntegrable (fun x => g (gridCellIdx p x)) MeasureTheory.volume (pt k) (pt (k + 1)) :=
      intervalIntegrable_const.congr_ae (by
        filter_upwards [MeasureTheory.ae_restrict_iff' measurableSet_uIoc |>.mpr hae] with x hx
        exact hx.symm)
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [pt]
    have hsub : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ p - (k : ℝ) / (2 : ℝ) ^ p = 1 / (2 : ℝ) ^ p := by
      push_cast; rw [← sub_div, add_sub_cancel_left]
    rw [hsub]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
    (f := fun x => g (gridCellIdx p x)) (a := pt) (n := 2 ^ p) (fun k hk => (hcell k hk).1)
  rw [hpt0, hptN] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => (hcell a.val a.isLt).2

/-- Exact `T`-dimensional `avgBox` identity for functions depending only on `gridSnapVec T p u`. -/
lemma avgBox_gridSnapVec_eq :
    ∀ (T p : ℕ) (F : (Fin T → Fin (2 ^ p)) → ℝ),
      avgBox T (fun u => F (gridSnapVec T p u)) =
        (1 / (2 : ℝ) ^ (T * p)) * ∑ a : Fin T → Fin (2 ^ p), F a
  | 0, p, F => by
      simp only [avgBox, zero_mul, pow_zero, div_one, one_mul]
      have huniq : ∀ a : Fin 0 → Fin (2 ^ p), a = gridSnapVec 0 p Fin.elim0 :=
        fun a => funext fun i => i.elim0
      rw [Finset.sum_eq_single (gridSnapVec 0 p Fin.elim0)]
      · intro a _ ha; exact absurd (huniq a) ha
      · exact fun h => absurd (Finset.mem_univ _) h
  | T + 1, p, F => by
      simp only [avgBox]
      have hinner : ∀ u : Fin T → ℝ,
          (∫ x in (0 : ℝ)..1, F (gridSnapVec (T + 1) p (Fin.snoc u x))) =
          (1 / (2 : ℝ) ^ p) * ∑ b : Fin (2 ^ p),
            F (Fin.snoc (α := fun _ => Fin (2 ^ p)) (gridSnapVec T p u) b) := by
        intro u
        have hrew : (fun x : ℝ => F (gridSnapVec (T + 1) p (Fin.snoc u x))) =
            fun x => F (Fin.snoc (α := fun _ => Fin (2 ^ p)) (gridSnapVec T p u) (gridCellIdx p x)) := by
          funext x; congr 1; funext j
          refine Fin.lastCases ?_ (fun a => ?_) j
          · simp [gridSnapVec]
          · simp [gridSnapVec]
        rw [hrew]
        exact integral_gridCellIdx_eq p (fun b => F (Fin.snoc (gridSnapVec T p u) b))
      simp_rw [hinner]
      rw [avgBox_const_mul, avgBox_gridSnapVec_eq T p (fun w => ∑ b : Fin (2 ^ p), F (Fin.snoc w b))]
      have hpow : (1 / (2 : ℝ) ^ p) * (1 / (2 : ℝ) ^ (T * p)) = 1 / (2 : ℝ) ^ ((T + 1) * p) := by
        rw [add_mul, one_mul, pow_add]; field_simp
      rw [← mul_assoc, hpow]
      congr 1
      let e : ((Fin T → Fin (2 ^ p)) × Fin (2 ^ p)) ≃ (Fin (T + 1) → Fin (2 ^ p)) :=
        { toFun := fun q => Fin.snoc q.1 q.2
          invFun := fun f => (Fin.init f, f (Fin.last T))
          left_inv := fun ⟨w, b⟩ => Prod.ext (by funext a; simp [Fin.init]) (by simp)
          right_inv := fun f => Fin.snoc_init_self f }
      rw [← Equiv.sum_comp e F, Fintype.sum_prod_type]; rfl

lemma avgBox_gridSnapVec_fin_eq (T p : ℕ) (F : (Fin T → Fin (2 ^ p)) → ℝ) :
    avgBox T (fun u => F (gridSnapVec T p u)) =
      (1 / (2 : ℝ) ^ (T * p)) * ∑ c : Fin (2 ^ (T * p)), F (gridTupleEquiv T p c) := by
  rw [avgBox_gridSnapVec_eq T p F]
  congr 1
  exact (Equiv.sum_comp (gridTupleEquiv T p) F).symm

/-- Elementary 10-line measure bound for the quadratic band `{x ∈ [0, 1] | |c x^2 - τ| ≤ δ}`:
    for `τ > 0`, `0 ≤ δ ≤ τ / 2`, `c ≥ 0`, its Lebesgue volume is at most `4 δ / τ`. -/
lemma volume_sq_band_le {τ δ c : ℝ} (hτ : 0 < τ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ τ / 2) (hc : 0 ≤ c) :
    MeasureTheory.volume {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ |c * x ^ 2 - τ| ≤ δ} ≤
      ENNReal.ofReal (4 * δ / τ) := by
  by_cases hc0 : c = 0
  · subst hc0
    have hemp : {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ |(0 : ℝ) * x ^ 2 - τ| ≤ δ} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, zero_mul, zero_sub, abs_neg, abs_of_pos hτ,
        Set.mem_empty_iff_false, iff_false, not_and, not_le]; intro _; linarith
    rw [hemp, MeasureTheory.measure_empty]; exact zero_le
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    set a : ℝ := Real.sqrt ((τ - δ) / c)
    set b : ℝ := Real.sqrt ((τ + δ) / c)
    by_cases ha1 : 1 < a
    · have hemp : {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ |c * x ^ 2 - τ| ≤ δ} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
        intro hx
        have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
        have ha2 : 1 < (τ - δ) / c := by
          have := Real.sq_sqrt (div_nonneg (by linarith) hc_pos.le : 0 ≤ (τ - δ) / c)
          nlinarith
        have hlt : c * x ^ 2 < τ - δ := by
          have h1 : c < τ - δ := (one_lt_div hc_pos).mp ha2
          nlinarith [hx2, hc_pos]
        have habs : τ - c * x ^ 2 ≤ |c * x ^ 2 - τ| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith
      rw [hemp, MeasureTheory.measure_empty]; exact zero_le
    · push Not at ha1
      have hsub : {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ |c * x ^ 2 - τ| ≤ δ} ⊆ Set.Icc a b := by
        intro x ⟨hx, hband⟩
        have hlo : τ - δ ≤ c * x ^ 2 := by linarith [(abs_le.mp hband).1]
        have hhi : c * x ^ 2 ≤ τ + δ := by linarith [(abs_le.mp hband).2]
        have h1 : a ≤ x := by
          rw [← Real.sqrt_sq hx.1]
          exact Real.sqrt_le_sqrt ((div_le_iff₀ hc_pos).mpr (by linarith))
        have h2 : x ≤ b := by
          rw [← Real.sqrt_sq hx.1]
          exact Real.sqrt_le_sqrt ((le_div_iff₀ hc_pos).mpr (by linarith))
        exact ⟨h1, h2⟩
      have hτd_pos : 0 < τ - δ := by linarith
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos hτd_pos hc_pos)
      have hb_ge : a ≤ b := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hc_pos.le)
      have hc_ge : τ - δ ≤ c := by
        have hsq : a ^ 2 ≤ 1 := by nlinarith [ha_pos, ha1]
        rw [Real.sq_sqrt (div_nonneg hτd_pos.le hc_pos.le)] at hsq
        exact (div_le_one hc_pos).mp hsq
      have hba : b - a ≤ 4 * δ / τ := by
        have hdiff_sq : (b - a) * (b + a) = 2 * δ / c := by
          have ha2 : a ^ 2 = (τ - δ) / c := Real.sq_sqrt (div_nonneg hτd_pos.le hc_pos.le)
          have hb2 : b ^ 2 = (τ + δ) / c := Real.sq_sqrt (div_nonneg (by linarith) hc_pos.le)
          have h1 : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by ring
          rw [h1, hb2, ha2]; ring
        have hca : τ / 2 ≤ c * a := by
          have hca_sq : (τ / 2) ^ 2 ≤ (c * a) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (div_nonneg hτd_pos.le hc_pos.le)]
            have heq : c ^ 2 * ((τ - δ) / c) = c * (τ - δ) := by field_simp [hc_pos.ne']
            rw [heq]; nlinarith
          nlinarith [mul_nonneg hc_pos.le ha_pos.le]
        have hba_pos : 0 < b + a := by linarith
        have hprod : (b - a) * τ ≤ (b - a) * (2 * (c * a)) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h2ca : (b - a) * (2 * (c * a)) ≤ (b - a) * (c * (b + a)) := by
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
        have hrhs : (b - a) * (c * (b + a)) = 2 * δ := by
          have h1 : (b - a) * (c * (b + a)) = c * ((b - a) * (b + a)) := by ring
          rw [h1, hdiff_sq]; field_simp [hc_pos.ne']
        rw [le_div_iff₀ hτ]; linarith
      calc MeasureTheory.volume {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ |c * x ^ 2 - τ| ≤ δ}
          ≤ MeasureTheory.volume (Set.Icc a b) := MeasureTheory.measure_mono hsub
        _ = ENNReal.ofReal (b - a) := Real.volume_Icc
        _ ≤ ENNReal.ofReal (4 * δ / τ) := ENNReal.ofReal_le_ofReal hba

/-- 1D `intervalIntegral` corollary of `volume_sq_band_le`. -/
lemma integral_sq_band_le {τ δ c : ℝ} (hτ : 0 < τ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ τ / 2) (hc : 0 ≤ c) :
    ∫ x in (0 : ℝ)..1, (if |c * x ^ 2 - τ| ≤ δ then (1 : ℝ) else 0) ≤ 4 * δ / τ := by
  let S : Set ℝ := {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ |c * x ^ 2 - τ| ≤ δ}
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.inter (measurableSet_le
      (((measurable_const.mul (measurable_id.pow_const 2)).sub measurable_const).norm) measurable_const)
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hrew : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      (if |c * x ^ 2 - τ| ≤ δ then (1 : ℝ) else 0) = S.indicator (fun _ => (1 : ℝ)) x := by
    intro x hx
    by_cases hb : |c * x ^ 2 - τ| ≤ δ
    · have hmem : x ∈ S := ⟨⟨hx.1.le, hx.2⟩, hb⟩
      simp [hb, hmem]
    · have hnmem : x ∉ S := fun h => hb h.2
      simp [hb, hnmem]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hrew,
    MeasureTheory.integral_indicator hS_meas, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  have hle : MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1) S ≤ MeasureTheory.volume S :=
    MeasureTheory.Measure.restrict_le_self S
  have hvol : MeasureTheory.volume S ≤ ENNReal.ofReal (4 * δ / τ) :=
    volume_sq_band_le hτ hδ0 hδ hc
  have hfin : ENNReal.ofReal (4 * δ / τ) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1) S).toReal
      ≤ (MeasureTheory.volume S).toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top hfin hvol) hle
    _ ≤ (ENNReal.ofReal (4 * δ / τ)).toReal := ENNReal.toReal_mono hfin hvol
    _ = 4 * δ / τ := ENNReal.toReal_ofReal (by positivity)

/-- `avgBox T` band measure bound for `keepBetaRaw T u k.succ` at any threshold `τ > 0`
    (`0 ≤ δ ≤ τ / 2`), via `avgBox_prefix_eq` + `integral_sq_band_le`. -/
lemma avgBox_keepBetaRaw_band_le {T : ℕ} (k : Fin T) {τ δ : ℝ}
    (hτ : 0 < τ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ τ / 2) :
    avgBox T (fun u => if |keepBetaRaw T u k.succ - τ| ≤ δ then (1 : ℝ) else 0) ≤ 4 * δ / τ := by
  let g : (Fin (k.val + 1) → ℝ) → ℝ := fun v =>
    if |((1 / 16 : ℝ) ^ T * ∏ a : Fin k.val, (4096 * (v a.castSucc) ^ 2)) * 4096 * (v (Fin.last k.val)) ^ 2 - τ| ≤ δ
    then 1 else 0
  have hdep : ∀ u : Fin T → ℝ, (∀ j, u j ∈ Set.Ioc (0 : ℝ) 1) →
      (if |keepBetaRaw T u k.succ - τ| ≤ δ then (1 : ℝ) else 0) =
      g (fun a : Fin (k.val + 1) => u ⟨a.val, lt_of_lt_of_le a.isLt k.isLt⟩) := by
    intro u _
    dsimp only [g]
    have hβ : keepBetaRaw T u k.succ =
        ((1 / 16 : ℝ) ^ T * ∏ a : Fin k.val, (4096 * (u ⟨a.val, by omega⟩) ^ 2)) *
          4096 * (u ⟨k.val, k.isLt⟩) ^ 2 := by
      rw [keepBetaRaw_succ]; unfold keepBetaRaw; simp only [Fin.val_castSucc]; ring
    rw [hβ]
    rfl
  rw [avgBox_prefix_eq (k.val + 1) k.isLt _ g hdep]
  simp only [avgBox]
  have hmeas_g : Measurable g := by
    dsimp only [g]
    have h1 : Measurable (fun v : Fin (k.val + 1) → ℝ =>
        ((1 / 16 : ℝ) ^ T * ∏ a : Fin k.val, (4096 * (v a.castSucc) ^ 2)) * 4096 * (v (Fin.last k.val)) ^ 2) :=
      ((measurable_const.mul (Finset.measurable_prod _ fun a _ =>
        measurable_const.mul ((measurable_pi_apply a.castSucc).pow_const 2))).mul measurable_const).mul
        ((measurable_pi_apply (Fin.last k.val)).pow_const 2)
    exact Measurable.ite (measurableSet_le ((h1.sub measurable_const).norm) measurable_const)
      measurable_const measurable_const
  have hbox_g : BoxInt (k.val + 1) g := boxInt_of_measurable_bounded hmeas_g zero_le_one fun v _ => by
    dsimp only [g]; split_ifs <;> simp
  calc avgBox k.val (fun u => ∫ x in (0 : ℝ)..1, g (Fin.snoc u x))
      ≤ avgBox k.val (fun _ => 4 * δ / τ) := by
        refine avgBox_mono_Ioc hbox_g.2 (boxInt_const k.val (4 * δ / τ)) fun u _ => ?_
        let c : ℝ := ((1 / 16 : ℝ) ^ T * ∏ a : Fin k.val, (4096 * (u a) ^ 2)) * 4096
        have hc : 0 ≤ c := by
          dsimp only [c]
          exact mul_nonneg (mul_nonneg (by positivity)
            (Finset.prod_nonneg fun a _ => mul_nonneg (by norm_num) (sq_nonneg _))) (by norm_num)
        have hsnoc : (fun x : ℝ => g (Fin.snoc u x)) =
            fun x => if |c * x ^ 2 - τ| ≤ δ then (1 : ℝ) else 0 := by
          funext x; dsimp only [g, c]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [hsnoc]
        exact integral_sq_band_le hτ hδ0 hδ hc
    _ = 4 * δ / τ := avgBox_const k.val _

private lemma prod_le_pow_of_nonneg {C : ℝ} (hC : 0 ≤ C) :
    ∀ (k : ℕ) (g : Fin k → ℝ), (∀ a, 0 ≤ g a ∧ g a ≤ C) → ∏ a : Fin k, g a ≤ C ^ k
  | 0, _, _ => by simp
  | k + 1, g, hg => by
      rw [Fin.prod_univ_castSucc, pow_succ]
      exact mul_le_mul (prod_le_pow_of_nonneg hC k (fun a => g a.castSucc) (fun a => hg a.castSucc))
        (hg (Fin.last k)).2 (hg (Fin.last k)).1 (pow_nonneg hC k)

/-- Product telescoping inequality for factors in `[0, C]`. -/
private lemma abs_fin_prod_sub_le {C : ℝ} (hC : 0 ≤ C) :
    ∀ (k : ℕ) (f g : Fin k → ℝ) (δ : ℝ),
      (∀ a, 0 ≤ f a ∧ f a ≤ C) →
      (∀ a, 0 ≤ g a ∧ g a ≤ C) →
      (∀ a, |f a - g a| ≤ δ) →
      |∏ a : Fin k, f a - ∏ a : Fin k, g a| ≤ (k : ℝ) * C ^ (k - 1) * δ
  | 0, _, _, _, _, _, _ => by simp
  | k + 1, f, g, δ, hf, hg, hfg => by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      have hsplit : (∏ a : Fin k, f a.castSucc) * f (Fin.last k) -
          (∏ a : Fin k, g a.castSucc) * g (Fin.last k) =
          ((∏ a : Fin k, f a.castSucc) - (∏ a : Fin k, g a.castSucc)) * f (Fin.last k) +
          (∏ a : Fin k, g a.castSucc) * (f (Fin.last k) - g (Fin.last k)) := by ring
      rw [hsplit]
      have hih := abs_fin_prod_sub_le hC k (fun a => f a.castSucc) (fun a => g a.castSucc) δ
        (fun a => hf a.castSucc) (fun a => hg a.castSucc) (fun a => hfg a.castSucc)
      have hg_prod : |∏ a : Fin k, g a.castSucc| ≤ C ^ k := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun a _ => (hg a.castSucc).1)]
        exact prod_le_pow_of_nonneg hC k (fun a => g a.castSucc) (fun a => hg a.castSucc)
      have h1 : |((∏ a : Fin k, f a.castSucc) - (∏ a : Fin k, g a.castSucc)) * f (Fin.last k)| ≤
          (k : ℝ) * C ^ k * δ := by
        rw [abs_mul, abs_of_nonneg (hf (Fin.last k)).1]
        cases k with
        | zero => simp
        | succ m =>
            have hstep : ((m + 1 : ℕ) : ℝ) * C ^ m * δ * C = ((m + 1 : ℕ) : ℝ) * C ^ (m + 1) * δ := by
              rw [pow_succ]; ring
            calc _ ≤ (((m + 1 : ℕ) : ℝ) * C ^ m * δ) * C :=
                  mul_le_mul hih (hf _).2 (hf _).1 (by
                    have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hfg (Fin.last (m + 1)))
                    positivity)
              _ = _ := hstep
      have h2 : |(∏ a : Fin k, g a.castSucc) * (f (Fin.last k) - g (Fin.last k))| ≤ C ^ k * δ := by
        rw [abs_mul]
        exact mul_le_mul hg_prod (hfg (Fin.last k)) (abs_nonneg _) (pow_nonneg hC k)
      calc _ ≤ _ + _ := abs_add_le _ _
        _ ≤ (k : ℝ) * C ^ k * δ + C ^ k * δ := add_le_add h1 h2
        _ = ((k + 1 : ℕ) : ℝ) * C ^ k * δ := by push_cast; ring

/-- Exact Lipschitz bound for `keepBetaRaw` on `[0, 1]^T`:
    `|keepBetaRaw T u k - keepBetaRaw T v k| ≤ 2 * T * 256 ^ T * δ_u`. -/
lemma keepBetaRaw_lipschitz_Icc {T : ℕ} (u v : Fin T → ℝ)
    (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1)
    {δ_u : ℝ} (hδ0 : 0 ≤ δ_u) (huv : ∀ j, |u j - v j| ≤ δ_u) (k : Fin (T + 1)) :
    |keepBetaRaw T u k - keepBetaRaw T v k| ≤ 2 * (T : ℝ) * (256 : ℝ) ^ T * δ_u := by
  unfold keepBetaRaw
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 16 : ℝ) ^ T)]
  have hprod := abs_fin_prod_sub_le (C := (4096 : ℝ)) (by norm_num) k.val
    (fun a => 4096 * (u ⟨a.val, by omega⟩) ^ 2)
    (fun a => 4096 * (v ⟨a.val, by omega⟩) ^ 2)
    (8192 * δ_u)
    (fun a => ⟨by positivity, by nlinarith [(hu ⟨a.val, by omega⟩).1, (hu ⟨a.val, by omega⟩).2]⟩)
    (fun a => ⟨by positivity, by nlinarith [(hv ⟨a.val, by omega⟩).1, (hv ⟨a.val, by omega⟩).2]⟩)
    (fun a => by
      have h1 : 4096 * (u ⟨a.val, by omega⟩) ^ 2 - 4096 * (v ⟨a.val, by omega⟩) ^ 2 =
          4096 * (u ⟨a.val, by omega⟩ + v ⟨a.val, by omega⟩) * (u ⟨a.val, by omega⟩ - v ⟨a.val, by omega⟩) := by ring
      rw [h1, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4096),
        abs_of_nonneg (by linarith [(hu ⟨a.val, by omega⟩).1, (hv ⟨a.val, by omega⟩).1])]
      have hsum : u ⟨a.val, by omega⟩ + v ⟨a.val, by omega⟩ ≤ 2 :=
        by linarith [(hu ⟨a.val, by omega⟩).2, (hv ⟨a.val, by omega⟩).2]
      calc 4096 * (u ⟨a.val, by omega⟩ + v ⟨a.val, by omega⟩) * |u ⟨a.val, by omega⟩ - v ⟨a.val, by omega⟩|
          ≤ (4096 * 2) * δ_u := mul_le_mul (by linarith) (huv ⟨a.val, by omega⟩) (abs_nonneg _) (by norm_num)
        _ = 8192 * δ_u := by ring)
  have hk_le : (k.val : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  by_cases hk0 : k.val = 0
  · have h0 : (∏ a : Fin k.val, 4096 * (u ⟨a.val, by omega⟩) ^ 2) -
        (∏ a : Fin k.val, 4096 * (v ⟨a.val, by omega⟩) ^ 2) = 0 := by
      have : ∀ (w : Fin T → ℝ), ∏ a : Fin k.val, 4096 * (w ⟨a.val, by omega⟩) ^ 2 = 1 := fun w =>
        Finset.prod_eq_one fun a _ => absurd a.isLt (by omega)
      rw [this u, this v, sub_self]
    rw [h0, abs_zero, mul_zero]; positivity
  · have hT1 : 1 ≤ T := by omega
    have hpow_le' : (4096 : ℝ) ^ (k.val - 1) ≤ (4096 : ℝ) ^ (T - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h4096_split : (4096 : ℝ) ^ (T - 1) * 8192 = 2 * (4096 : ℝ) ^ T := by
      have : (4096 : ℝ) ^ T = (4096 : ℝ) ^ (T - 1) * 4096 := by
        conv_lhs => rw [← Nat.sub_add_cancel hT1, pow_succ]
      rw [this]; ring
    have h16_4096 : (1 / 16 : ℝ) ^ T * (4096 : ℝ) ^ T = (256 : ℝ) ^ T := by
      rw [← mul_pow]; norm_num
    calc (1 / 16 : ℝ) ^ T * |∏ a : Fin k.val, _ - ∏ a : Fin k.val, _|
        ≤ (1 / 16 : ℝ) ^ T * ((k.val : ℝ) * (4096 : ℝ) ^ (k.val - 1) * (8192 * δ_u)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ (1 / 16 : ℝ) ^ T * ((T : ℝ) * (4096 : ℝ) ^ (T - 1) * (8192 * δ_u)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul hk_le hpow_le' (by positivity) (Nat.cast_nonneg T))
            (by positivity)
      _ = 2 * (T : ℝ) * ((1 / 16 : ℝ) ^ T * (4096 : ℝ) ^ T) * δ_u := by
          have : (T : ℝ) * (4096 : ℝ) ^ (T - 1) * (8192 * δ_u) =
              2 * (T : ℝ) * (4096 : ℝ) ^ T * δ_u := by
            calc _ = (T : ℝ) * ((4096 : ℝ) ^ (T - 1) * 8192) * δ_u := by ring
              _ = (T : ℝ) * (2 * (4096 : ℝ) ^ T) * δ_u := by rw [h4096_split]
              _ = _ := by ring
          rw [this]; ring
      _ = 2 * (T : ℝ) * (256 : ℝ) ^ T * δ_u := by rw [h16_4096]

/-- Exact threshold equivalence for `nextPeelingSigns σ (keepEstVal β m 0)`:
    when `β₁, β₂ > 0`, `|β₁ - β₂| ≤ Δ_β`, and `β₁` avoids every band `|β₁ - 256 √(m+1)| ≤ Δ_β`
    (`m < N`), the sign updates agree IDENTICALLY for every count vector `m : Fin M → Fin (N + 1)`. -/
lemma nextPeelingSigns_keepEstVal_congr {M N : ℕ} (σ : PeelingSigns M)
    {β₁ β₂ Δ_β : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hdiff : |β₁ - β₂| ≤ Δ_β)
    (havoid : ∀ m : Fin N, Δ_β < |β₁ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)|)
    (m : Fin M → Fin (N + 1)) :
    nextPeelingSigns σ (keepEstVal β₁ m 0) = nextPeelingSigns σ (keepEstVal β₂ m 0) := by
  funext i
  unfold nextPeelingSigns
  have hiff : ∀ β : ℝ, 0 < β →
      ((1 / 4 : ℝ) < keepEstVal β m 0 i ↔ β < 256 * Real.sqrt ((m i).val : ℝ)) := by
    intro β hβ
    unfold keepEstVal clip01
    rw [sub_zero]
    have hclip : (1 / 4 : ℝ) < max (0 : ℝ) (min 1 (Real.sqrt (4096 * ((m i).val : ℝ)) / β)) ↔
        (1 / 4 : ℝ) < Real.sqrt (4096 * ((m i).val : ℝ)) / β := by
      constructor
      · intro h
        by_contra hle; push Not at hle
        have h1 : min (1 : ℝ) (Real.sqrt (4096 * ((m i).val : ℝ)) / β) ≤ 1 / 4 :=
          (min_le_right _ _).trans hle
        have h2 : max (0 : ℝ) (min 1 (Real.sqrt (4096 * ((m i).val : ℝ)) / β)) ≤ 1 / 4 :=
          max_le (by norm_num) h1
        linarith
      · intro h
        exact lt_of_lt_of_le (lt_min (by norm_num) h) (le_max_right _ _)
    rw [hclip, lt_div_iff₀ hβ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4096),
      show Real.sqrt 4096 = 64 by
        rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    constructor <;> intro h <;> linarith
  have hcond : ((1 / 4 : ℝ) < keepEstVal β₁ m 0 i) ↔ ((1 / 4 : ℝ) < keepEstVal β₂ m 0 i) := by
    rw [hiff β₁ hβ₁, hiff β₂ hβ₂]
    cases hm : (m i).val with
    | zero =>
        simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero]
        exact ⟨fun h => absurd h (not_lt.mpr hβ₁.le), fun h => absurd h (not_lt.mpr hβ₂.le)⟩
    | succ r =>
        have hr_lt : r < N := by have := (m i).isLt; omega
        have hav := havoid ⟨r, hr_lt⟩
        have hlo_hi := abs_le.mp hdiff
        by_cases hlt : β₁ < 256 * Real.sqrt ((r + 1 : ℕ) : ℝ)
        · have habs : |β₁ - 256 * Real.sqrt ((r + 1 : ℕ) : ℝ)| =
              256 * Real.sqrt ((r + 1 : ℕ) : ℝ) - β₁ := by
            rw [abs_of_neg (by linarith)]; ring
          rw [habs] at hav
          exact ⟨fun _ => by linarith, fun _ => hlt⟩
        · push Not at hlt
          have habs : |β₁ - 256 * Real.sqrt ((r + 1 : ℕ) : ℝ)| =
              β₁ - 256 * Real.sqrt ((r + 1 : ℕ) : ℝ) := abs_of_nonneg (by linarith)
          rw [habs] at hav
          exact ⟨fun h => absurd h (not_lt.mpr hlt), fun h => by linarith⟩
  by_cases h : (1 / 4 : ℝ) < keepEstVal β₁ m 0 i
  · rw [ite_eq_left h, ite_eq_left (hcond.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hcond.mpr h)]

private lemma abs_avgBox_le :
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
          rw [← intervalIntegral.integral_const_mul]
          congr 1; funext x; ring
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

private lemma tvDist_le_one {α : Type} [Fintype α] (p q : ProbDistribution α) :
    tvDist p q ≤ 1 := by
  unfold tvDist
  have h1 : ∀ a : α, |(p a : ℝ) - (q a : ℝ)| ≤ (p a : ℝ) + (q a : ℝ) := fun a => by
    rw [abs_le]; constructor <;> linarith [prob_nonneg p a, prob_nonneg q a]
  calc (1 / 2 : ℝ) * ∑ a : α, |(p a : ℝ) - (q a : ℝ)|
      ≤ (1 / 2 : ℝ) * ∑ a : α, ((p a : ℝ) + (q a : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h1 a) (by norm_num)
    _ = (1 / 2 : ℝ) * ((∑ a : α, (p a : ℝ)) + ∑ a : α, (q a : ℝ)) := by rw [Finset.sum_add_distrib]
    _ = 1 := by rw [p.normalized, q.normalized]; ring

end GridDiscretization

/-! ## Section 4: Unseeded 2-Step `CostedBatchProtocol` & Locked Exports -/

section CompiledRetainedStage

open scoped Matrix.Norms.L2Operator
open WUP.Foundations.CostedBatchProtocol

/-- Exact 0-copy classical-sampling POVM on `Fin 0 → d` implementing ANY finite `ProbDistribution α`. -/
def classicalZeroCopyPOVM {α d : Type} [Fintype α] [Fintype d] [DecidableEq d]
    (μ : ProbDistribution α) : POVM α (Fin 0 → d) where
  mats a := (μ a : ℝ) • (1 : HermitianMat (Fin 0 → d) ℂ)
  nonneg a := by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul, HermitianMat.mat_one]
    exact Matrix.PosSemidef.one.smul (prob_nonneg μ a)
  normalized := by
    apply Subtype.ext
    change (∑ a : α, (μ a : ℝ) • (1 : HermitianMat (Fin 0 → d) ℂ)).mat =
      (1 : HermitianMat (Fin 0 → d) ℂ).mat
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    have hsum : ∑ a : α, ((μ a : ℝ) • (1 : HermitianMat (Fin 0 → d) ℂ)).mat =
        (∑ a : α, (μ a : ℝ)) • (1 : Matrix (Fin 0 → d) (Fin 0 → d) ℂ) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ => by rw [HermitianMat.mat_smul, HermitianMat.mat_one]
    rw [hsum, μ.normalized, one_smul]

lemma classicalZeroCopyPOVM_measure {α d : Type} [Fintype α] [Fintype d] [DecidableEq d]
    (μ : ProbDistribution α) (σ : MState (Fin 0 → d)) :
    (classicalZeroCopyPOVM (d := d) μ).measure σ = μ := by
  ext a
  change Complex.re (((μ a : ℝ) • (1 : HermitianMat (Fin 0 → d) ℂ)).mat * σ.m).trace = (μ a : ℝ)
  rw [HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  have htr : σ.m.trace = 1 := by
    have heq : (σ.M.trace : ℂ) = σ.m.trace := by simp
    rw [← heq, σ.tr]; simp
  rw [htr, Complex.one_re, mul_one]

/-- Explicit concrete work constant for `compiledRetainedStageCosted` (`≥ 1`). -/
def retainedStageWorkConst : ℝ := (2 : ℝ) ^ (100 : ℕ)

lemma retainedStageWorkConst_ge_one : 1 ≤ retainedStageWorkConst := by
  unfold retainedStageWorkConst; norm_num

/-- Explicit concrete live-qubit constant for `compiledRetainedStageCosted` (`≥ 1`). -/
def retainedStageQubitConst : ℝ := (2 : ℝ) ^ (34 : ℕ)

lemma retainedStageQubitConst_ge_one : 1 ≤ retainedStageQubitConst := by
  unfold retainedStageQubitConst; norm_num

/-- Helper: `paperLog x ≤ x` for `x ≥ 2`. -/
private lemma paperLog_le_self_of_ge_two {x : ℝ} (hx : 2 ≤ x) : paperLog x ≤ x := by
  rw [paperLog_eq_logb hx]
  have hx_le : x ≤ (2 : ℝ) ^ x := by
    set k : ℕ := Nat.floor x
    have hk_le : (k : ℝ) ≤ x := Nat.floor_le (by linarith only [hx])
    have hx_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    have hnat : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have h1 : x ≤ (2 : ℝ) ^ k := by
      have hnatR : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hnatR
      linarith only [hx_lt, hnatR]
    calc x ≤ (2 : ℝ) ^ k := h1
      _ = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      _ ≤ (2 : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
  calc Real.logb 2 x ≤ Real.logb 2 ((2 : ℝ) ^ x) :=
        Real.logb_le_logb_of_le one_lt_two (by linarith only [hx]) hx_le
    _ = x := Real.logb_rpow (by norm_num) (by norm_num)

/-- Helper: `Nat.clog 2 k ≤ k` for every `k : ℕ`. -/
private lemma clog2_le_self (k : ℕ) : Nat.clog 2 k ≤ k := by
  refine (Nat.clog_le_iff_le_pow one_lt_two).mpr ?_
  exact Nat.le_of_lt Nat.lt_two_pow_self

/-- Bundled exact parameter bounds for `compiledRetainedStageCosted` when `0 < ξ_stage < 1`,
    keeping local names opaque to `linarith`/`omega` callers. -/
private structure RetainedStageParamBounds (M X : ℕ) (T h_avg B_blk : ℕ) (b_star : ℝ)
    (N_cnt : ℕ) (α_max : ℝ) (r_sim m_sim p_bits : ℕ) (L_X L_ξ : ℝ) : Prop where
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

/-- Exact parameter bounds for `compiledRetainedStageCosted` when `0 < ξ_stage < 1`. -/
private lemma retained_stage_param_bounds {M X : ℕ} {ξ_stage : ℝ}
    (hM : 1 ≤ M) (hX256 : 256 ≤ X) (hXM : M ≤ X) (hξ0 : 0 < ξ_stage) (hξ1 : ξ_stage < 1) :
    let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
    let T : ℕ := keepSteps (X : ℝ)
    let h_avg : ℕ := Nat.ceil (20 * (T : ℝ) / η)
    let B_blk : ℕ := Nat.ceil (1 + 65536 * (T : ℝ))
    let b_star : ℝ := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
    let N_cnt : ℕ := keepCounterCutoff T b_star
    let α_max : ℝ := 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2
    let r_sim : ℕ := max 1 (Nat.ceil (2 * α_max))
    let m_sim : ℕ := max 1 (Nat.ceil (2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))))
    let K_p : ℝ := (T : ℝ) + 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage +
      42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage
    let p_extra : ℕ := max 1 (Nat.clog 2 (Nat.ceil K_p))
    let p_bits : ℕ := 8 * T + p_extra
    let L_X : ℝ := paperLog (X : ℝ)
    let L_ξ : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))
    RetainedStageParamBounds M X T h_avg B_blk b_star N_cnt α_max r_sim m_sim p_bits L_X L_ξ := by
  intro η T h_avg B_blk b_star N_cnt α_max r_sim m_sim K_p p_extra p_bits L_X L_ξ
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 2 ≤ X by omega)
  have hX256_R : (256 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX256
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hLX_eq : L_X = Real.logb 2 (X : ℝ) := paperLog_eq_logb hX2
  have hLX8 : 8 ≤ L_X := by
    rw [hLX_eq]
    have h256 : Real.logb 2 (256 : ℝ) = 8 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      norm_num
    rw [← h256]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) hX256_R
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
  have hLX_le_X : L_X ≤ (X : ℝ) := paperLog_le_self_of_ge_two hX2
  have hsqrt4096 : Real.sqrt 4096 = 64 := by
    rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hη_eq : η = 1 / 128 := by dsimp only [η]; norm_num
  have hb_eq : b_star = 32768 := by
    dsimp only [b_star]; rw [hsqrt4096, hη_eq]
    rw [min_eq_left (by nlinarith only [hM1, hX256_R])]
    norm_num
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
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 50 * (M : ℝ) * L_X := by linarith only [hML1]
    have h2 : (Nat.ceil (2 * α_max) : ℝ) ≤ (2 : ℝ) ^ 50 * (M : ℝ) * L_X := by
      linarith only [hc, hα_le, hML1]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le h1 h2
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
      have hc120 : (120 * (2 : ℝ) ^ 50 : ℝ) ≤ (2 : ℝ) ^ 57 := by norm_num
      calc 24 * (T : ℝ) * (r_sim : ℝ) / ξ_stage
          ≤ (120 * (2 : ℝ) ^ 50) * (L_X * ((M : ℝ) * L_X / ξ_stage)) := by linarith only [hprod, hprod2]
        _ ≤ (2 : ℝ) ^ 57 * Q ^ 2 := mul_le_mul hc120 hmulQ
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
    have hinv_le_Q : L_X / ξ_stage ≤ Q := by
      calc L_X / ξ_stage ≤ (M : ℝ) * L_X / ξ_stage :=
            div_le_div_of_nonneg_right (by nlinarith only [hM1, hLX8]) hξ0.le
        _ ≤ Q := hML_le_Q
    have hKp_nn : 0 ≤ K_p := by dsimp only [K_p]; rw [hb_eq]; positivity
    have hL2Q : L_X ^ 2 ≤ Q ^ 2 := by nlinarith only [hLX_le_Q, hLX8]
    have hT2 : (T : ℝ) ^ 2 ≤ 25 * L_X ^ 2 := by nlinarith only [hT_le, Nat.cast_nonneg (α := ℝ) T, hLX8]
    have hKp_le : K_p ≤ (2 : ℝ) ^ 75 * Q ^ 3 := by
      dsimp only [K_p]; rw [hb_eq]
      have h1 : (T : ℝ) ≤ 5 * Q ^ 3 := by linarith only [hT_le, hLX_le_Q, hQ3_le]
      have h2 : 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage ≤ (2 : ℝ) ^ 57 * Q ^ 3 := by
        have h1N : ((1 + N_cnt : ℕ) : ℝ) ≤ (2 : ℝ) ^ 50 * L_X := by
          push_cast; linarith only [hN_le, hLX8]
        have hprod : 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage ≤
            3 * (25 * L_X ^ 2) * ((2 : ℝ) ^ 50 * L_X) / ξ_stage := by
          refine div_le_div_of_nonneg_right ?_ hξ0.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hT2 (by norm_num)) h1N
            (Nat.cast_nonneg _) (by positivity)
        have hrew : 3 * (25 * L_X ^ 2) * ((2 : ℝ) ^ 50 * L_X) / ξ_stage =
            (75 * (2 : ℝ) ^ 50) * (L_X ^ 2 * (L_X / ξ_stage)) := by ring
        have hQ3 : L_X ^ 2 * (L_X / ξ_stage) ≤ Q ^ 3 := by
          calc L_X ^ 2 * (L_X / ξ_stage) ≤ Q ^ 2 * Q :=
                mul_le_mul hL2Q hinv_le_Q (div_nonneg (by linarith only [hLX8]) hξ0.le) (sq_nonneg Q)
            _ = Q ^ 3 := by ring
        calc 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage
            ≤ (75 * (2 : ℝ) ^ 50) * (L_X ^ 2 * (L_X / ξ_stage)) := by linarith only [hprod, hrew]
          _ ≤ (2 : ℝ) ^ 57 * Q ^ 3 :=
              mul_le_mul (by norm_num) hQ3
                (mul_nonneg (sq_nonneg L_X) (div_nonneg (by linarith only [hLX8]) hξ0.le))
                (by norm_num)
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
                  (div_nonneg (mul_nonneg (by linarith only [hM1]) (by linarith only [hLX8])) hξ0.le)
                  (sq_nonneg Q)
            _ = Q ^ 3 := by ring
        calc 42 * (T : ℝ) ^ 2 * 32768 * α_max / ξ_stage
            ≤ (1050 * 32768 * (2 : ℝ) ^ 48) * (L_X ^ 2 * ((M : ℝ) * L_X / ξ_stage)) := by
              linarith only [hprod, hrew]
          _ ≤ (2 : ℝ) ^ 74 * Q ^ 3 :=
              mul_le_mul (by norm_num) hQ3
                (mul_nonneg (sq_nonneg L_X)
                  (div_nonneg (mul_nonneg (by linarith only [hM1]) (by linarith only [hLX8])) hξ0.le))
                (by norm_num)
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
        _ = 2 * Real.logb 2 ((2 : ℝ) ^ 76 * Q ^ 3) := by
            rw [paperLog_eq_logb h2Q3]
        _ = 2 * (76 + 3 * L_ξ) := by
            rw [Real.logb_mul (by norm_num) (pow_ne_zero 3 (by linarith only [hQ256])),
              Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, hLξ_eq]; ring
    have hp_ex : (p_extra : ℝ) ≤ 26 * L_ξ := by
      dsimp only [p_extra]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith only [hLξ8]) (by linarith only [hclog_le, hLξ8])
    dsimp only [p_bits]; push_cast; linarith only [hT_le, hLX_le_Lξ, hp_ex]
  have hlogL : Real.logb 2 L_X ≤ L_X := by
    have := paperLog_le_self_of_ge_two (by linarith only [hLX8] : (2 : ℝ) ≤ L_X)
    rwa [paperLog_eq_logb (by linarith only [hLX8])] at this
  have hclog_N : (Nat.clog 2 (N_cnt + 1) : ℝ) ≤ 102 * L_X := by
    have hpos : (0 : ℝ) < ((N_cnt + 1 : ℕ) : ℝ) := by positivity
    have hle : ((N_cnt + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 50 * L_X := by
      push_cast; linarith only [hN_le, hLX8]
    have hpl : paperLog ((2 : ℝ) ^ 50 * L_X) = 50 + Real.logb 2 L_X := by
      rw [paperLog_eq_logb (by linarith only [hLX8]),
        Real.logb_mul (by norm_num) (by linarith only [hLX8]),
        Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
    calc (Nat.clog 2 (N_cnt + 1) : ℝ)
        ≤ 2 * paperLog ((N_cnt + 1 : ℕ) : ℝ) := clog_two_le_two_mul_paperLog _
      _ ≤ 2 * paperLog ((2 : ℝ) ^ 50 * L_X) :=
          mul_le_mul_of_nonneg_left (paperLog_mono hpos hle) (by norm_num)
      _ = 2 * (50 + Real.logb 2 L_X) := by rw [hpl]
      _ ≤ 102 * L_X := by linarith only [hlogL, hLX8]
  have hclog_B : (Nat.clog 2 B_blk : ℝ) ≤ 40 * L_X := by
    have hpos : (0 : ℝ) < (B_blk : ℝ) := by exact_mod_cast (show 0 < B_blk by omega)
    have hpl : paperLog ((2 : ℝ) ^ 19 * L_X) = 19 + Real.logb 2 L_X := by
      rw [paperLog_eq_logb (by linarith only [hLX8]),
        Real.logb_mul (by norm_num) (by linarith only [hLX8]),
        Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
    calc (Nat.clog 2 B_blk : ℝ)
        ≤ 2 * paperLog (B_blk : ℝ) := clog_two_le_two_mul_paperLog _
      _ ≤ 2 * paperLog ((2 : ℝ) ^ 19 * L_X) :=
          mul_le_mul_of_nonneg_left (paperLog_mono hpos hB_le) (by norm_num)
      _ = 2 * (19 + Real.logb 2 L_X) := by rw [hpl]
      _ ≤ 40 * L_X := by linarith only [hlogL, hLX8]
  have hclog_h : (Nat.clog 2 h_avg : ℝ) ≤ 30 * L_X := by
    have hpos : (0 : ℝ) < (h_avg : ℝ) := by exact_mod_cast (show 0 < h_avg by omega)
    have hpl : paperLog ((2 : ℝ) ^ 14 * L_X) = 14 + Real.logb 2 L_X := by
      rw [paperLog_eq_logb (by linarith only [hLX8]),
        Real.logb_mul (by norm_num) (by linarith only [hLX8]),
        Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
    calc (Nat.clog 2 h_avg : ℝ)
        ≤ 2 * paperLog (h_avg : ℝ) := clog_two_le_two_mul_paperLog _
      _ ≤ 2 * paperLog ((2 : ℝ) ^ 14 * L_X) :=
          mul_le_mul_of_nonneg_left (paperLog_mono hpos hh_le) (by norm_num)
      _ = 2 * (14 + Real.logb 2 L_X) := by rw [hpl]
      _ ≤ 30 * L_X := by linarith only [hlogL, hLX8]
  exact ⟨hLX8, hLX_le_Lξ, hLX_le_X, hb_eq, hT13, hT_le, hh1, hh_le, hB1, hB_le,
    hN1, hN_le, hα_le, hr_le, hm_le, hp_le, hclog_N, hclog_B, hclog_h⟩

/-- Domain reshaping equivalence `(Fin (B * h) → d) ≃ (Fin B → Fin h → d)`. -/
private def keepDomEquiv (B h : ℕ) (d : Type) : (Fin (B * h) → d) ≃ (Fin B → Fin h → d) where
  toFun x a b := x (finProdFinEquiv (a, b))
  invFun f idx := f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  left_inv x := funext fun idx => congrArg x (finProdFinEquiv.apply_symm_apply idx)
  right_inv f := funext fun a => funext fun b => by simp [finProdFinEquiv.symm_apply_apply]

/-- Internal non-trivial branch (`0 < ξ_stage < 1`) builder for `compiledRetainedStageCosted`
    bundled with its exact unitary error certificate so `tvLe` and resource bounds share the
    exact same parameters without duplicating `Classical.choose`. -/
private def compiledRetainedStageCore {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X) (hXM : M ≤ X)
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
  let α_max : ℝ := 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2
  let r_sim : ℕ := max 1 (Nat.ceil (2 * α_max))
  let m_sim : ℕ := max 1 (Nat.ceil (2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))))
  let K_p : ℝ := (T : ℝ) + 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage +
    42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage
  let p_extra : ℕ := max 1 (Nat.clog 2 (Nat.ceil K_p))
  let p_bits : ℕ := 8 * T + p_extra
  let L_X : ℝ := paperLog (X : ℝ)
  let L_ξ : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))
  have hbds : RetainedStageParamBounds M X T h_avg B_blk b_star N_cnt α_max r_sim m_sim p_bits L_X L_ξ :=
    retained_stage_param_bounds hM hX256 hXM hξ hξ1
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
    rw [hrew]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  -- Step 2 executed cost accounting (active layers ≤ T, `3 * T * r_sim * m_sim` controlled `U_pad` calls)
  let N_calls : ℕ := 3 * T * r_sim * m_sim
  let step2Gates : ℕ :=
    N_calls * (4 * perCallGates + 4 * (n * K + 1) * B_blk * h_avg + 16 * M +
      32 * (Nat.clog 2 (N_cnt + 1) + Nat.clog 2 B_blk + Nat.clog 2 h_avg +
        Nat.clog 2 (3 * M) + counterBits m_sim + Nat.clog 2 (m_sim + 2) + 1))
  let step2Oracles : ℕ := N_calls * (4 * perCallOracles)
  let step2BitOps : ℕ := T * M * p_bits
  let postBitOps : ℕ := M * (Nat.clog 2 (N_cnt + 1) + p_bits)
  let step2Qubits : ℕ :=
    B_blk * h_avg * (n * K) + T * M * Nat.clog 2 (N_cnt + 1) + auxQubits +
      Nat.clog 2 (3 * M) + Nat.clog 2 B_blk + Nat.clog 2 h_avg +
      counterBits m_sim + Nat.clog 2 (m_sim + 2) + 8
  -- Step 1: 0-copy uniform cell draw `c : Fin (2 ^ (T * p_bits))` (`T * p_bits` fair coins)
  CostedBatchProtocol.measure (k := 0) (Nat.zero_le _)
    (classicalZeroCopyPOVM (d := Fin K → QubitVec n) (unifFinDist (2 ^ (T * p_bits)) (Nat.two_pow_pos _)))
    0 0 (T * p_bits) 0 fun c =>
    let u_hat : Fin T → ℝ := gridVec T p_bits c
    match keepCrossing T b_star u_hat with
    | none => .halt (nextPeelingSigns σ (fun _ => 0)) 0 0
    | some j_star =>
        let hV_ex := compiledKeepPrefixUnitary hM_pos hT1 hN_pos hB_pos Rbar U_S hUS_u hUS_zb
          hb1 u_hat (fun j => gridMid_pos p_bits _) (fun j => (gridMid_lt_one p_bits _).le)
          (by linarith only [hξ] : 0 < ξ_stage / 6) (by linarith only [hξ1] : ξ_stage / 6 < 1) hr1 hr_ge hm_ge
        let V_tot := Classical.choose hV_ex
        let hV_tot := (Classical.choose_spec hV_ex).1
        let Λ_clean : POVM (Fin M → Fin (N_cnt + 1)) (Fin (B_blk * h_avg) → Fin K → QubitVec n) :=
          pullbackPOVM_equiv (keepDomEquiv B_blk h_avg (Fin K → QubitVec n))
            (ancillaUnitaryPullbackPOVM (1 : Matrix (KeepSpace B_blk M T N_cnt (Fin h_avg → Fin K → QubitVec n)) _ ℂ)
              (one_mem _) (keepCounterKet0 T M N_cnt)
              (cleanSimPOVM V_tot hV_tot (keepCountPOVM (B := B_blk) (d_reg := Fin h_avg → Fin K → QubitVec n) j_star)))
        haveI : Nonempty (Fin M → Fin (N_cnt + 1)) := ⟨fun _ => ⟨0, Nat.succ_pos N_cnt⟩⟩
        CostedBatchProtocol.singleStep (k := B_blk * h_avg) le_rfl Λ_clean
          step2Gates step2Oracles step2BitOps postBitOps step2Qubits
          (fun m => nextPeelingSigns σ (keepEstVal (keepBetaRaw T u_hat j_star.succ) m 0))

/-- **Unseeded 2-step finite-precision compiled retained-batch stage protocol (`q = 2`):**
    - If `1 ≤ ξ_stage`, halts immediately with `σ` (`0` copies, `0` work, `0` qubits, TV `≤ 1 ≤ ξ_stage`).
    - Otherwise (`0 < ξ_stage < 1`):
      1. Draws a uniform `2 ^ (T * p_bits)`-grid midpoint seed `u_hat` (`0` copies, `T * p_bits` bit-ops).
      2. On crossing `some j_star`, executes the clean-simulated `compiledKeepPrefixUnitary` on
         `B_blk * h_avg` copies using `keepPulseLayerBlockEnc` + `avgRegisterEffectBlockEnc`,
         measures `keepCountPOVM j_star`, and outputs `nextPeelingSigns σ (keepEstVal ...)`. -/
def compiledRetainedStageCosted {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X) (hXM : M ≤ X)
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
    compiledRetainedStageCore hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ (lt_of_not_ge hξ1)
      perCallGates perCallOracles auxQubits

theorem compiledRetainedStageCosted_copies_real_le {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X) (hXM : M ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
                        ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ) :
    ∀ τ : (compiledRetainedStageCosted hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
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
  · have hdef : compiledRetainedStageCosted hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits = .halt σ 0 0 := by
      unfold compiledRetainedStageCosted; exact dite_eq_left hξ1
    generalize compiledRetainedStageCosted hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits = P at hdef ⊢
    subst hdef
    intro τ
    rcases τ with ⟨⟩
    change ((0 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]; positivity
  · have hξ_lt1 : ξ_stage < 1 := lt_of_not_ge hξ1
    have hdef : compiledRetainedStageCosted hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits =
        compiledRetainedStageCore hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
          perCallGates perCallOracles auxQubits := by
      unfold compiledRetainedStageCosted; exact dite_eq_right hξ1
    generalize compiledRetainedStageCosted hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits = P at hdef ⊢
    subst hdef
    intro τ
    have hle : ∀ τ' : (compiledRetainedStageCore hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
        hξ_lt1 perCallGates perCallOracles auxQubits).Transcript,
        CostedBatchProtocol.transcriptCopies τ' ≤
          Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) *
          Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) := by
      unfold compiledRetainedStageCore
      dsimp only
      intro τ'
      refine (measure_transcriptCopies_le (C := Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) *
          Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))))
        _ _ _ _ _ _ _ (fun c τ₂ => ?_) τ').trans (by omega)
      generalize keepCrossing (keepSteps (X : ℝ)) _ _ = opt at τ₂
      cases opt with
      | none => rcases τ₂ with ⟨⟩; exact Nat.zero_le _
      | some j_star => exact le_of_eq (singleStep_transcriptCopies _ _ _ _ _ _ _ _ τ₂)
    exact (Nat.cast_le.mpr (hle τ)).trans hprod

/-- Exact helper equating the output probability of `keepSeedStageProto` at seed `u` to the
    explicit crossing-case expression. -/
private lemma keepSeedStageProto_protocolLaw_eq {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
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
      by_cases hEq : nextPeelingSigns σ (fun _ => 0) = σ'
      · simp [hEq, ProbDistribution.constant]
      · simp [hEq, ProbDistribution.constant]
  | some j_star =>
      rw [probMap_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp

theorem compiledRetainedStageCosted_tvLe {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X) (hXM : M ≤ X)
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
      tvDist ((compiledRetainedStageCosted hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
          perCallGates perCallOracles auxQubits).protocolLaw ω)
        (avgOutputLaw (keepSeedStageProto h_avg B_blk T N_cnt R b_star σ)
          (keepSeedStageProto_meas h_avg B_blk T N_cnt R b_star σ) ω) ≤ ξ_stage := by
  intro η T h_avg B_blk b_star N_cnt R ω
  unfold compiledRetainedStageCosted
  by_cases hξ1 : 1 ≤ ξ_stage
  · simp only [hξ1, ↓reduceDIte]
    exact (tvDist_le_one _ _).trans hξ1
  · simp only [hξ1, ↓reduceDIte]
    have hξ_lt1 : ξ_stage < 1 := lt_of_not_ge hξ1
    let α_max : ℝ := 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2
    let r_sim : ℕ := max 1 (Nat.ceil (2 * α_max))
    let m_sim : ℕ := max 1 (Nat.ceil (2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))))
    let K_p : ℝ := (T : ℝ) + 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage +
      42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage
    let p_extra : ℕ := max 1 (Nat.clog 2 (Nat.ceil K_p))
    let p_bits : ℕ := 8 * T + p_extra
    let L_X : ℝ := paperLog (X : ℝ)
    let L_ξ : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))
    have hbds : RetainedStageParamBounds M X T h_avg B_blk b_star N_cnt α_max r_sim m_sim p_bits L_X L_ξ :=
      retained_stage_param_bounds hM hX256 hXM hξ hξ_lt1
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
      rw [hrew]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    -- Per-cell Step-2 compiled distribution `Q_comp a`
    let Q_comp_cell : Fin (2 ^ (T * p_bits)) → ProbDistribution (PeelingSigns M) := fun c =>
      let u_hat : Fin T → ℝ := gridVec T p_bits c
      match keepCrossing T b_star u_hat with
      | none => ProbDistribution.constant (nextPeelingSigns σ (fun _ => 0))
      | some j_star =>
          let hV_ex := compiledKeepPrefixUnitary hM_pos hT1 hN_pos hB_pos Rbar U_S hUS_u hUS_zb
            hb1 u_hat (fun j => gridMid_pos p_bits _) (fun j => (gridMid_lt_one p_bits _).le)
            (by linarith only [hξ] : 0 < ξ_stage / 6) (by linarith only [hξ_lt1] : ξ_stage / 6 < 1) hr1 hr_ge hm_ge
          let V_tot := Classical.choose hV_ex
          let hV_tot := (Classical.choose_spec hV_ex).1
          let ρ_init : MState (KeepSpace B_blk M T N_cnt (Fin h_avg → Fin K → QubitVec n)) :=
            (productMState (productMState ω h_avg) B_blk) ⊗ᴹ MState.pure (keepCounterKet0 T M N_cnt)
          probMap (fun m => nextPeelingSigns σ (keepEstVal (keepBetaRaw T u_hat j_star.succ) m 0))
            ((cleanSimPOVM V_tot hV_tot (keepCountPOVM (B := B_blk) (d_reg := Fin h_avg → Fin K → QubitVec n) j_star)).measure ρ_init)
    let Q_comp : (Fin T → Fin (2 ^ p_bits)) → ProbDistribution (PeelingSigns M) :=
      fun a => Q_comp_cell ((gridTupleEquiv T p_bits).symm a)
    let Q_ideal : (Fin T → ℝ) → ProbDistribution (PeelingSigns M) :=
      fun u => AdaptiveBatchProtocol.protocolLaw (keepSeedStageProto h_avg B_blk T N_cnt R b_star σ u) ω
    -- (A) Exact `avgBox T` representation of compiled protocol law
    have hcomp_law : ∀ σ' : PeelingSigns M,
        ((compiledRetainedStageCore hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
            perCallGates perCallOracles auxQubits).protocolLaw ω σ' : ℝ) =
        avgBox T (fun u => (Q_comp (gridSnapVec T p_bits u) σ' : ℝ)) := by
      intro σ'
      have h1 : ((compiledRetainedStageCore hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
            perCallGates perCallOracles auxQubits).protocolLaw ω σ' : ℝ) =
          probEvent ((compiledRetainedStageCore hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
            perCallGates perCallOracles auxQubits).transcriptLaw (AdaptiveBatchProtocol.iidSupply ω))
            (fun τ => CostedBatchProtocol.transcriptOut τ = σ') := by
        unfold CostedBatchProtocol.protocolLaw AdaptiveBatchProtocol.protocolLaw
          AdaptiveBatchProtocol.outputLaw probMap probEvent
        change ∑ τ ∈ Finset.univ.filter (fun τ => AdaptiveBatchProtocol.transcriptOut τ = σ'), _ = _
        rfl
      rw [h1]
      unfold compiledRetainedStageCore
      dsimp only
      rw [measure_probEvent_out (E := fun s => s = σ')]
      rw [classicalZeroCopyPOVM_measure]
      unfold probExpect
      have hstep2_eq : ∀ c : Fin (2 ^ (T * p_bits)),
          probEvent
            ((match keepCrossing T b_star (gridVec T p_bits c) with
              | none => CostedBatchProtocol.halt (nextPeelingSigns σ (fun _ => 0)) 0 0
              | some j_star =>
                  let hV_ex := compiledKeepPrefixUnitary hM_pos hT1 hN_pos hB_pos Rbar U_S hUS_u hUS_zb
                    hb1 (gridVec T p_bits c) (fun j => gridMid_pos p_bits _) (fun j => (gridMid_lt_one p_bits _).le)
                    (by linarith only [hξ] : 0 < ξ_stage / 6) (by linarith only [hξ_lt1] : ξ_stage / 6 < 1) hr1 hr_ge hm_ge
                  let V_tot := Classical.choose hV_ex
                  let hV_tot := (Classical.choose_spec hV_ex).1
                  let Λ_clean : POVM (Fin M → Fin (N_cnt + 1)) (Fin (B_blk * h_avg) → Fin K → QubitVec n) :=
                    pullbackPOVM_equiv (keepDomEquiv B_blk h_avg (Fin K → QubitVec n))
                      (ancillaUnitaryPullbackPOVM (1 : Matrix (KeepSpace B_blk M T N_cnt (Fin h_avg → Fin K → QubitVec n)) _ ℂ)
                        (one_mem _) (keepCounterKet0 T M N_cnt)
                        (cleanSimPOVM V_tot hV_tot (keepCountPOVM (B := B_blk) (d_reg := Fin h_avg → Fin K → QubitVec n) j_star)))
                  haveI : Nonempty (Fin M → Fin (N_cnt + 1)) := ⟨fun _ => ⟨0, Nat.succ_pos N_cnt⟩⟩
                  CostedBatchProtocol.singleStep (k := B_blk * h_avg) le_rfl Λ_clean
                    (3 * T * r_sim * m_sim * (4 * perCallGates + 4 * (n * K + 1) * B_blk * h_avg + 16 * M +
                      32 * (Nat.clog 2 (N_cnt + 1) + Nat.clog 2 B_blk + Nat.clog 2 h_avg +
                        Nat.clog 2 (3 * M) + counterBits m_sim + Nat.clog 2 (m_sim + 2) + 1)))
                    (3 * T * r_sim * m_sim * (4 * perCallOracles))
                    (T * M * p_bits) (M * (Nat.clog 2 (N_cnt + 1) + p_bits))
                    (B_blk * h_avg * (n * K) + T * M * Nat.clog 2 (N_cnt + 1) + auxQubits +
                      Nat.clog 2 (3 * M) + Nat.clog 2 B_blk + Nat.clog 2 h_avg +
                      counterBits m_sim + Nat.clog 2 (m_sim + 2) + 8)
                    (fun m => nextPeelingSigns σ (keepEstVal (keepBetaRaw T (gridVec T p_bits c) j_star.succ) m 0))).transcriptLaw
              (AdaptiveBatchProtocol.iidSupply ω))
            (fun t => CostedBatchProtocol.transcriptOut t = σ') =
          (Q_comp_cell c σ' : ℝ) := by
        intro c
        dsimp only [Q_comp_cell]
        cases hcr : keepCrossing T b_star (gridVec T p_bits c) with
        | none =>
            dsimp only [probEvent]
            change ∑ τ ∈ Finset.univ.filter (fun _ : PUnit => nextPeelingSigns σ (fun _ => 0) = σ'),
              (ProbDistribution.constant PUnit.unit τ : ℝ) = _
            by_cases hEq : nextPeelingSigns σ (fun _ => 0) = σ'
            · simp [hEq, ProbDistribution.constant]
            · simp [hEq, ProbDistribution.constant]
        | some j_star =>
            dsimp only
            let hV_ex := compiledKeepPrefixUnitary hM_pos hT1 hN_pos hB_pos Rbar U_S hUS_u hUS_zb
              hb1 (gridVec T p_bits c) (fun j => gridMid_pos p_bits _) (fun j => (gridMid_lt_one p_bits _).le)
              (by linarith only [hξ] : 0 < ξ_stage / 6) (by linarith only [hξ_lt1] : ξ_stage / 6 < 1) hr1 hr_ge hm_ge
            let V_tot := Classical.choose hV_ex
            let hV_tot := (Classical.choose_spec hV_ex).1
            rw [singleStep_probEvent_out (E := fun s => s = σ')]
            have hstate : ∀ x y : Fin (B_blk * h_avg) → Fin K → QubitVec n,
                (ω ⊗ᴹ^ (B_blk * h_avg)).m x y =
                  (productMState (productMState ω h_avg) B_blk).m (keepDomEquiv B_blk h_avg (Fin K → QubitVec n) x)
                    (keepDomEquiv B_blk h_avg (Fin K → QubitVec n) y) :=
              fun x y => tensorPow_block_entry ω B_blk h_avg x y
            have hpull := pullbackPOVM_equiv_measure (keepDomEquiv B_blk h_avg (Fin K → QubitVec n))
              (ancillaUnitaryPullbackPOVM (1 : Matrix (KeepSpace B_blk M T N_cnt (Fin h_avg → Fin K → QubitVec n)) _ ℂ)
                (one_mem _) (keepCounterKet0 T M N_cnt)
                (cleanSimPOVM V_tot hV_tot (keepCountPOVM (B := B_blk) (d_reg := Fin h_avg → Fin K → QubitVec n) j_star)))
              (ω ⊗ᴹ^ (B_blk * h_avg)) (productMState (productMState ω h_avg) B_blk) hstate
            change probEvent ((pullbackPOVM_equiv (keepDomEquiv B_blk h_avg (Fin K → QubitVec n))
              (ancillaUnitaryPullbackPOVM (1 : Matrix (KeepSpace B_blk M T N_cnt (Fin h_avg → Fin K → QubitVec n)) _ ℂ)
                (one_mem _) (keepCounterKet0 T M N_cnt)
                (cleanSimPOVM V_tot hV_tot (keepCountPOVM (B := B_blk) (d_reg := Fin h_avg → Fin K → QubitVec n) j_star)))).measure
              (ω ⊗ᴹ^ (B_blk * h_avg))) _ = _
            rw [hpull]
            have hm_eq :
                (ancillaUnitaryPullbackPOVM (1 : Matrix (KeepSpace B_blk M T N_cnt (Fin h_avg → Fin K → QubitVec n)) _ ℂ)
                  (one_mem _) (keepCounterKet0 T M N_cnt)
                  (cleanSimPOVM V_tot hV_tot (keepCountPOVM (B := B_blk) (d_reg := Fin h_avg → Fin K → QubitVec n) j_star))).measure
                  (productMState (productMState ω h_avg) B_blk) =
                (cleanSimPOVM V_tot hV_tot (keepCountPOVM (B := B_blk) (d_reg := Fin h_avg → Fin K → QubitVec n) j_star)).measure
                  ((productMState (productMState ω h_avg) B_blk) ⊗ᴹ MState.pure (keepCounterKet0 T M N_cnt)) := by
              ext m
              rw [ancillaUnitaryPullbackPOVM_measure]
              have h1conj : mstateConj (1 : Matrix (KeepSpace B_blk M T N_cnt (Fin h_avg → Fin K → QubitVec n)) _ ℂ)
                  (one_mem _) ((productMState (productMState ω h_avg) B_blk) ⊗ᴹ MState.pure (keepCounterKet0 T M N_cnt)) =
                  (productMState (productMState ω h_avg) B_blk) ⊗ᴹ MState.pure (keepCounterKet0 T M N_cnt) := by
                apply MState.ext_m; rw [mstateConj_m, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
              rw [h1conj]
            rw [hm_eq, probMap_apply]; rfl
      have hsum_step2 :
          (∑ c : Fin (2 ^ (T * p_bits)),
            (unifFinDist (2 ^ (T * p_bits)) (Nat.two_pow_pos _) c : ℝ) *
              probEvent
                ((match keepCrossing T b_star (gridVec T p_bits c) with
                  | none => CostedBatchProtocol.halt (nextPeelingSigns σ (fun _ => 0)) 0 0
                  | some j_star =>
                      let hV_ex := compiledKeepPrefixUnitary hM_pos hT1 hN_pos hB_pos Rbar U_S hUS_u hUS_zb
                        hb1 (gridVec T p_bits c) (fun j => gridMid_pos p_bits _) (fun j => (gridMid_lt_one p_bits _).le)
                        (by linarith only [hξ] : 0 < ξ_stage / 6) (by linarith only [hξ_lt1] : ξ_stage / 6 < 1) hr1 hr_ge hm_ge
                      let V_tot := Classical.choose hV_ex
                      let hV_tot := (Classical.choose_spec hV_ex).1
                      let Λ_clean : POVM (Fin M → Fin (N_cnt + 1)) (Fin (B_blk * h_avg) → Fin K → QubitVec n) :=
                        pullbackPOVM_equiv (keepDomEquiv B_blk h_avg (Fin K → QubitVec n))
                          (ancillaUnitaryPullbackPOVM (1 : Matrix (KeepSpace B_blk M T N_cnt (Fin h_avg → Fin K → QubitVec n)) _ ℂ)
                            (one_mem _) (keepCounterKet0 T M N_cnt)
                            (cleanSimPOVM V_tot hV_tot (keepCountPOVM (B := B_blk) (d_reg := Fin h_avg → Fin K → QubitVec n) j_star)))
                      haveI : Nonempty (Fin M → Fin (N_cnt + 1)) := ⟨fun _ => ⟨0, Nat.succ_pos N_cnt⟩⟩
                      CostedBatchProtocol.singleStep (k := B_blk * h_avg) le_rfl Λ_clean
                        (3 * T * r_sim * m_sim * (4 * perCallGates + 4 * (n * K + 1) * B_blk * h_avg + 16 * M +
                          32 * (Nat.clog 2 (N_cnt + 1) + Nat.clog 2 B_blk + Nat.clog 2 h_avg +
                            Nat.clog 2 (3 * M) + counterBits m_sim + Nat.clog 2 (m_sim + 2) + 1)))
                        (3 * T * r_sim * m_sim * (4 * perCallOracles))
                        (T * M * p_bits) (M * (Nat.clog 2 (N_cnt + 1) + p_bits))
                        (B_blk * h_avg * (n * K) + T * M * Nat.clog 2 (N_cnt + 1) + auxQubits +
                          Nat.clog 2 (3 * M) + Nat.clog 2 B_blk + Nat.clog 2 h_avg +
                          counterBits m_sim + Nat.clog 2 (m_sim + 2) + 8)
                        (fun m => nextPeelingSigns σ (keepEstVal (keepBetaRaw T (gridVec T p_bits c) j_star.succ) m 0))).transcriptLaw
                  (AdaptiveBatchProtocol.iidSupply ω))
                (fun t => CostedBatchProtocol.transcriptOut t = σ')) =
          ∑ c : Fin (2 ^ (T * p_bits)),
            (unifFinDist (2 ^ (T * p_bits)) (Nat.two_pow_pos _) c : ℝ) * (Q_comp_cell c σ' : ℝ) :=
        Finset.sum_congr rfl fun c _ => congrArg _ (hstep2_eq c)
      refine hsum_step2.trans ?_
      have hunif : ∀ c : Fin (2 ^ (T * p_bits)),
          (unifFinDist (2 ^ (T * p_bits)) (Nat.two_pow_pos _) c : ℝ) = 1 / (2 : ℝ) ^ (T * p_bits) := fun c => by
        change 1 / ((2 ^ (T * p_bits) : ℕ) : ℝ) = _; simp
      simp_rw [hunif, ← Finset.mul_sum]
      rw [avgBox_gridSnapVec_fin_eq T p_bits (fun a => (Q_comp a σ' : ℝ))]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp only [Q_comp]; rw [Equiv.symm_apply_apply]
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
        tvDist ((compiledRetainedStageCore hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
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
        rw [hsub]
        exact abs_avgBox_le T _ (hbox_diff σ') (hbox_abs σ')
      calc (1 / 2 : ℝ) * ∑ σ' : PeelingSigns M, _
          ≤ (1 / 2 : ℝ) * ∑ σ' : PeelingSigns M,
              avgBox T (fun u => |(Q_comp (gridSnapVec T p_bits u) σ' : ℝ) - (Q_ideal u σ' : ℝ)|) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ' _ => hterm σ') (by norm_num)
        _ = avgBox T (fun u => (1 / 2 : ℝ) * ∑ σ' : PeelingSigns M,
              |(Q_comp (gridSnapVec T p_bits u) σ' : ℝ) - (Q_ideal u σ' : ℝ)|) := by
            rw [← avgBox_finset_sum Finset.univ _ (fun σ' _ => hbox_abs σ'), ← avgBox_const_mul]
    -- (C) Pointwise bound `tvDist (Q_comp (snap u)) (Q_ideal u) ≤ ξ_stage / 3 + badSum u` on `(0, 1]^T`
    let δ_u : ℝ := 1 / (2 : ℝ) ^ (p_bits + 1)
    let Δ_β : ℝ := (T : ℝ) / (2 : ℝ) ^ p_extra
    have hΔ_eq : 2 * (T : ℝ) * (256 : ℝ) ^ T * δ_u = Δ_β := by
      dsimp only [δ_u, Δ_β, p_bits]
      have h256 : (256 : ℝ) ^ T = (2 : ℝ) ^ (8 * T) := by rw [pow_mul]; norm_num
      have hpow : (2 : ℝ) ^ (8 * T + p_extra + 1) = 2 * (2 : ℝ) ^ (8 * T) * (2 : ℝ) ^ p_extra := by
        rw [pow_succ, pow_add]; ring
      rw [h256, hpow]; field_simp
    have h2p_ge : K_p ≤ (2 : ℝ) ^ p_extra := by
      have h1 : (Nat.ceil K_p : ℝ) ≤ ((2 ^ p_extra : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_pow_clog one_lt_two (Nat.ceil K_p)).trans
          (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))
      have h2 : K_p ≤ (Nat.ceil K_p : ℝ) := Nat.le_ceil K_p
      simpa using h2.trans h1
    have hΔ_nn : 0 ≤ Δ_β := by dsimp only [Δ_β]; positivity
    have hδ_le_Δ : δ_u ≤ Δ_β := by
      rw [← hΔ_eq]
      have h1 : (1 : ℝ) ≤ 2 * (T : ℝ) * (256 : ℝ) ^ T := by
        have hT1_R : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
        have h256_1 : (1 : ℝ) ≤ (256 : ℝ) ^ T := one_le_pow₀ (by norm_num)
        nlinarith
      nlinarith [show 0 ≤ δ_u by dsimp only [δ_u]; positivity]
    have hΔ_le1 : Δ_β ≤ 1 := by
      dsimp only [Δ_β]
      rw [div_le_one (by positivity)]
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
    have hpt_bound : ∀ u : Fin T → ℝ, (∀ j, u j ∈ Set.Ioc (0 : ℝ) 1) →
        tvDist (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u) ≤ ξ_stage / 3 + badSum u := by
      intro u hu
      let c_u : Fin (2 ^ (T * p_bits)) := (gridTupleEquiv T p_bits).symm (gridSnapVec T p_bits u)
      let u_hat : Fin T → ℝ := gridVec T p_bits c_u
      have hu_hat_eq : ∀ j : Fin T, u_hat j = gridMid p_bits (gridCellIdx p_bits (u j)) := fun j => by
        dsimp only [u_hat, gridVec, c_u]; rw [Equiv.apply_symm_apply]; rfl
      have hQcomp_eq : Q_comp (gridSnapVec T p_bits u) = Q_comp_cell c_u := rfl
      -- Check if `u` hits any threshold band
      by_cases hgood : (∀ j : Fin T, Δ_β < |keepBetaRaw T u j.succ - b_star|) ∧
          (∀ (j : Fin T) (m : Fin N_cnt), Δ_β < |keepBetaRaw T u j.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)|)
      · -- Good cell: split TV via triangle inequality at `Q_ideal u_hat`
        have htri := tvDist_triangle (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u_hat) (Q_ideal u)
        -- Term 1: clean-simulation error `tvDist (Q_comp_cell c_u) (Q_ideal u_hat) ≤ ξ_stage / 6`
        have hsim_tv : tvDist (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u_hat) ≤ ξ_stage / 6 := by
          rw [hQcomp_eq]
          dsimp only [Q_comp_cell, Q_ideal]
          rw [keepSeedStageProto_protocolLaw_eq]
          dsimp only [u_hat]
          cases hcr : keepCrossing T b_star (gridVec T p_bits c_u) with
          | none => unfold tvDist; simp; linarith
          | some j_star =>
              refine (tvDist_probMap_le _ _ _).trans ?_
              have hV_spec := Classical.choose_spec
                (compiledKeepPrefixUnitary hM_pos hT1 hN_pos hB_pos Rbar U_S hUS_u hUS_zb
                  hb1 (gridVec T p_bits c_u) (fun j => gridMid_pos p_bits _) (fun j => (gridMid_lt_one p_bits _).le)
                  (by linarith : 0 < ξ_stage / 6) (by linarith : ξ_stage / 6 < 1) hr1 hr_ge hm_ge)
              exact cleanSimPOVM_tvDist_le _ hV_spec.1
                (keepPrefixUnitary B_blk Rbar (N := N_cnt) b_star (gridVec T p_bits c_u) T le_rfl)
                (keepPrefixUnitary_unitary B_blk Rbar (N := N_cnt) b_star (gridVec T p_bits c_u) T le_rfl)
                (keepCountPOVM (B := B_blk) (d_reg := Fin h_avg → Fin K → QubitVec n) j_star)
                (by linarith only [hξ]) hV_spec.2 _
        -- Term 2: seed-discretization error `tvDist (Q_ideal u_hat) (Q_ideal u) ≤ ξ_stage / 6`
        have hdisc_tv : tvDist (Q_ideal u_hat) (Q_ideal u) ≤ ξ_stage / 6 := by
          have huv_u : ∀ j : Fin T, |u_hat j - u j| ≤ δ_u := fun j => by
            rw [hu_hat_eq j]
            exact abs_sub_gridMid_gridCellIdx_le p_bits (hu j).1.le (hu j).2
          have huv_β : ∀ idx : Fin (T + 1), |keepBetaRaw T u_hat idx - keepBetaRaw T u idx| ≤ Δ_β := fun idx => by
            rw [← hΔ_eq]
            exact keepBetaRaw_lipschitz_Icc u_hat u
              (fun j => ⟨(gridMid_pos p_bits _).le, (gridMid_lt_one p_bits _).le⟩)
              (fun j => ⟨(hu j).1.le, (hu j).2⟩) (by dsimp only [δ_u]; positivity) huv_u idx
          have hlt_bstar : ∀ j : Fin T, keepBetaRaw T u_hat j.succ < b_star ↔ keepBetaRaw T u j.succ < b_star := by
            intro j
            have hav := hgood.1 j
            have hdiff := huv_β j.succ
            rw [abs_sub_comm] at hdiff
            have hlo_hi := abs_le.mp hdiff
            by_cases hlt : keepBetaRaw T u j.succ < b_star
            · have habs : |keepBetaRaw T u j.succ - b_star| = b_star - keepBetaRaw T u j.succ := by
                rw [abs_of_neg (by linarith)]; ring
              rw [habs] at hav
              exact ⟨fun _ => hlt, fun _ => by linarith⟩
            · push Not at hlt
              have habs : |keepBetaRaw T u j.succ - b_star| = keepBetaRaw T u j.succ - b_star :=
                abs_of_nonneg (by linarith)
              rw [habs] at hav
              exact ⟨fun h => by linarith, fun h => absurd h (not_lt.mpr hlt)⟩
          have hact_eq : ∀ j : Fin T, keepActive T b_star u_hat j ↔ keepActive T b_star u j := fun j =>
            forall_congr' fun a => imp_congr_right fun _ => hlt_bstar a
          have hcross_eq : keepCrossing T b_star u_hat = keepCrossing T b_star u := by
            cases hc : keepCrossing T b_star u with
            | none =>
                rw [keepCrossing_eq_none_iff] at hc ⊢
                exact fun j => (hlt_bstar j).mpr (hc j)
            | some j_star =>
                rw [keepCrossing_eq_some_iff] at hc ⊢
                refine ⟨(hact_eq j_star).mpr hc.1, ?_⟩
                by_contra hlt; push Not at hlt
                linarith [(hlt_bstar j_star).mp hlt, hc.2]
          dsimp only [Q_ideal]
          rw [keepSeedStageProto_protocolLaw_eq, keepSeedStageProto_protocolLaw_eq, hcross_eq]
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
                refine (nextPeelingSigns_keepEstVal_congr σ
                  (keepBetaRaw_pos (fun j => (hu j).1) j_star.succ)
                  (keepBetaRaw_pos (fun j => gridMid_pos p_bits _) j_star.succ)
                  (by rw [abs_sub_comm]; exact huv_β j_star.succ)
                  (hgood.2 j_star) m).symm
              rw [hmap_eq]
              refine (tvDist_probMap_le _ _ _).trans ?_
              have hpovm := povm_tvDist_le_opNorm_up_to_phase
                (keepCountPOVM (B := B_blk) (d_reg := Fin h_avg → Fin K → QubitVec n) j_star)
                (keepPrefixUnitary_unitary B_blk Rbar (N := N_cnt) b_star u_hat T le_rfl)
                (keepPrefixUnitary_unitary B_blk Rbar (N := N_cnt) b_star u T le_rfl) 0
                ((productMState (productMState ω h_avg) B_blk) ⊗ᴹ MState.pure (keepCounterKet0 T M N_cnt))
              simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at hpovm
              refine hpovm.trans ?_
              have hduh := keepPrefixUnitary_sub_norm_le hM_pos hT1 hN_pos hB_pos Rbar U_S hUS_u hUS_zb
                (by linarith only [hb_eq] : 2 ≤ b_star) u u_hat (fun j => (hu j).1) (fun j => (hu j).2)
                (fun j => gridMid_pos p_bits _) (fun j => (gridMid_lt_one p_bits _).le)
                hact_eq (by dsimp only [δ_u]; positivity) hδ_le_Δ huv_u huv_β
              refine hduh.trans ?_
              have h42 : 42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage ≤ (2 : ℝ) ^ p_extra := by
                have hle : 42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage ≤ K_p := by
                  dsimp only [K_p]; linarith [show 0 ≤ (T : ℝ) by positivity,
                    show 0 ≤ 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage by positivity]
                exact hle.trans h2p_ge
              dsimp only [Δ_β]
              have h2pos : (0 : ℝ) < (2 : ℝ) ^ p_extra := by positivity
              have hmul : 7 * (T : ℝ) * b_star * α_max * ((T : ℝ) / (2 : ℝ) ^ p_extra) =
                  (7 * (T : ℝ) ^ 2 * b_star * α_max) / (2 : ℝ) ^ p_extra := by ring
              rw [hmul, div_le_iff₀ h2pos]
              have h6 : 42 * (T : ℝ) ^ 2 * b_star * α_max ≤ (2 : ℝ) ^ p_extra * ξ_stage := by
                rwa [div_le_iff₀ hξ] at h42
              linarith only [h6]
        linarith only [htri, hsim_tv, hdisc_tv, hbad_nn u]
      · -- Bad cell: `1 ≤ badSum u`, while `tvDist ≤ 1`
        have hbad1 : 1 ≤ badSum u := by
          dsimp only [badSum]
          push Not at hgood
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
                (Finset.sum_nonneg fun m _ => by split_ifs <;> norm_num))
              (Finset.mem_univ j₀))
          · push Not at h1
            obtain ⟨j₀, m₀, hm₀⟩ := hgood h1
            have hm_ge : (1 : ℝ) ≤
                ∑ m : Fin N_cnt,
                  if |keepBetaRaw T u j₀.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0 := by
              have h1m : (1 : ℝ) = if |keepBetaRaw T u j₀.succ - 256 * Real.sqrt ((m₀.val + 1 : ℕ) : ℝ)| ≤ Δ_β then 1 else 0 := by
                rw [ite_eq_left hm₀]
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
                (Finset.sum_nonneg fun m _ => by split_ifs <;> norm_num))
              (Finset.mem_univ j₀))
        linarith only [hbad1, hξ, tvDist_le_one (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u)]
    -- (D) Integrate the pointwise bound over `avgBox T`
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
      dsimp only [badSum]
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
          have h2 : 4 * Δ_β / b_star ≤ Δ_β / 64 := by rw [hb_eq]; linarith
          exact h1.trans h2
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
            rw [div_le_div_iff₀ (by linarith only [hτ256]) (by norm_num)]
            nlinarith only [hΔ_nn, hτ256]
          exact h1.trans h2
        calc _ ≤ Δ_β / 64 + ∑ _m : Fin N_cnt, (Δ_β / 64) :=
              add_le_add hb_term (Finset.sum_le_sum fun m _ => hm_term m)
          _ = ((1 + N_cnt : ℕ) : ℝ) * (Δ_β / 64) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_add, Nat.cast_one]; ring
      calc ∑ j : Fin T, _ ≤ ∑ _j : Fin T, (((1 + N_cnt : ℕ) : ℝ) * (Δ_β / 64)) :=
            Finset.sum_le_sum fun j _ => hper_j j
        _ = (T : ℝ) * (((1 + N_cnt : ℕ) : ℝ) * (Δ_β / 64)) := by simp
        _ ≤ ξ_stage / 3 := by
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
      _ ≤ avgBox T (fun u => ξ_stage / 3 + badSum u) :=
          avgBox_mono_Ioc hbox_tv (boxInt_add (boxInt_const T _) hbox_bad) hpt_bound
      _ = ξ_stage / 3 + avgBox T badSum := by
          rw [avgBox_add (boxInt_const T _) hbox_bad, avgBox_const]
      _ ≤ ξ_stage := by linarith

theorem compiledRetainedStageCosted_work_le {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X) (hXM : M ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
                        ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ) :
    ∀ τ : (compiledRetainedStageCosted hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits).Transcript,
      (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
        retainedStageWorkConst * (M : ℝ) * (paperLog (X : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))) ^ 2 *
          ((perCallGates : ℝ) + (perCallOracles : ℝ) +
            ((n : ℝ) * (K : ℝ) + 1) * (paperLog (X : ℝ)) ^ 2 + (M : ℝ) + 1) := by
  by_cases hξ1 : 1 ≤ ξ_stage
  · have hdef : compiledRetainedStageCosted hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits = .halt σ 0 0 := by
      unfold compiledRetainedStageCosted; exact dite_eq_left hξ1
    generalize compiledRetainedStageCosted hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits = P at hdef ⊢
    subst hdef
    intro τ
    rcases τ with ⟨⟩
    change ((0 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]
    have hC := retainedStageWorkConst_ge_one
    have hLX := paperLog_pos (X : ℝ)
    have hLξ := paperLog_pos (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))
    positivity
  · have hξ_lt1 : ξ_stage < 1 := lt_of_not_ge hξ1
    have hdef : compiledRetainedStageCosted hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits =
        compiledRetainedStageCore hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
          perCallGates perCallOracles auxQubits := by
      unfold compiledRetainedStageCosted; exact dite_eq_right hξ1
    generalize compiledRetainedStageCosted hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits = P at hdef ⊢
    subst hdef
    intro τ
    let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
    let T : ℕ := keepSteps (X : ℝ)
    let h_avg : ℕ := Nat.ceil (20 * (T : ℝ) / η)
    let B_blk : ℕ := Nat.ceil (1 + 65536 * (T : ℝ))
    let b_star : ℝ := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
    let N_cnt : ℕ := keepCounterCutoff T b_star
    let α_max : ℝ := 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2
    let r_sim : ℕ := max 1 (Nat.ceil (2 * α_max))
    let m_sim : ℕ := max 1 (Nat.ceil (2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))))
    let K_p : ℝ := (T : ℝ) + 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage +
      42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage
    let p_extra : ℕ := max 1 (Nat.clog 2 (Nat.ceil K_p))
    let p_bits : ℕ := 8 * T + p_extra
    let N_calls : ℕ := 3 * T * r_sim * m_sim
    let step2Gates : ℕ :=
      N_calls * (4 * perCallGates + 4 * (n * K + 1) * B_blk * h_avg + 16 * M +
        32 * (Nat.clog 2 (N_cnt + 1) + Nat.clog 2 B_blk + Nat.clog 2 h_avg +
          Nat.clog 2 (3 * M) + counterBits m_sim + Nat.clog 2 (m_sim + 2) + 1))
    let step2Oracles : ℕ := N_calls * (4 * perCallOracles)
    let step2BitOps : ℕ := T * M * p_bits
    let postBitOps : ℕ := M * (Nat.clog 2 (N_cnt + 1) + p_bits)
    have hwork_nat : CostedBatchProtocol.transcriptWork τ ≤
        (0 + 0 + T * p_bits) + (step2Gates + step2Oracles + (step2BitOps + postBitOps)) := by
      have hall : ∀ τ' : (compiledRetainedStageCore hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
          perCallGates perCallOracles auxQubits).Transcript,
          CostedBatchProtocol.transcriptWork τ' ≤
            (0 + 0 + T * p_bits) + (step2Gates + step2Oracles + (step2BitOps + postBitOps)) := by
        unfold compiledRetainedStageCore
        dsimp only
        intro τ'
        refine measure_transcriptWork_le _ _ _ _ _ _ _ _ (fun c τ₂ => ?_) τ'
        generalize keepCrossing T b_star _ = opt at τ₂
        cases opt with
        | none => rcases τ₂ with ⟨⟩; exact Nat.zero_le _
        | some j_star => exact le_of_eq (singleStep_transcriptWork _ _ _ _ _ _ _ _ τ₂)
      exact hall τ
    set L_X : ℝ := paperLog (X : ℝ)
    set L_ξ : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))
    have hbds : RetainedStageParamBounds M X T h_avg B_blk b_star N_cnt α_max r_sim m_sim p_bits L_X L_ξ :=
      retained_stage_param_bounds hM hX256 hXM hξ hξ_lt1
    have hLX8 : 8 ≤ L_X := hbds.hLX8
    have hLX_le_Lξ : L_X ≤ L_ξ := hbds.hLX_le_Lξ
    have hT_le : (T : ℝ) ≤ 5 * L_X := hbds.hT_le
    have hh_le : (h_avg : ℝ) ≤ (2 : ℝ) ^ 14 * L_X := hbds.hh_le
    have hB_le : (B_blk : ℝ) ≤ (2 : ℝ) ^ 19 * L_X := hbds.hB_le
    have hr_le : (r_sim : ℝ) ≤ (2 : ℝ) ^ 50 * (M : ℝ) * L_X := hbds.hr_le
    have hm_le : (m_sim : ℝ) ≤ (2 : ℝ) ^ 7 * L_ξ := hbds.hm_le
    have hp_le : (p_bits : ℝ) ≤ 200 * L_ξ := hbds.hp_le
    have hclog_N : (Nat.clog 2 (N_cnt + 1) : ℝ) ≤ 102 * L_X := hbds.hclog_N
    have hclog_B : (Nat.clog 2 B_blk : ℝ) ≤ 40 * L_X := hbds.hclog_B
    have hclog_h : (Nat.clog 2 h_avg : ℝ) ≤ 30 * L_X := hbds.hclog_h
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hLξ8 : 8 ≤ L_ξ := by linarith only [hLX8, hLX_le_Lξ]
    have hNcalls_le : (N_calls : ℝ) ≤ (2 : ℝ) ^ 61 * (M : ℝ) * L_X ^ 2 * L_ξ := by
      dsimp only [N_calls]; push_cast
      have h1 : 3 * (T : ℝ) * (r_sim : ℝ) * (m_sim : ℝ) ≤
          3 * (5 * L_X) * ((2 : ℝ) ^ 50 * (M : ℝ) * L_X) * ((2 : ℝ) ^ 7 * L_ξ) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hT_le (by norm_num))
          hr_le (Nat.cast_nonneg _) (by linarith only [hLX8])) hm_le (Nat.cast_nonneg _)
          (mul_nonneg (by linarith only [hLX8]) (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hM1])) (by linarith only [hLX8])))
      have h2 : 3 * (5 * L_X) * ((2 : ℝ) ^ 50 * (M : ℝ) * L_X) * ((2 : ℝ) ^ 7 * L_ξ) =
          (15 * (2 : ℝ) ^ 57) * ((M : ℝ) * L_X ^ 2 * L_ξ) := by ring
      have hnn : 0 ≤ (M : ℝ) * L_X ^ 2 * L_ξ :=
        mul_nonneg (mul_nonneg (by linarith only [hM1]) (sq_nonneg L_X)) (by linarith only [hLξ8])
      have h3 : (15 * (2 : ℝ) ^ 57) * ((M : ℝ) * L_X ^ 2 * L_ξ) ≤
          (2 : ℝ) ^ 61 * ((M : ℝ) * L_X ^ 2 * L_ξ) :=
        mul_le_mul_of_nonneg_right (by norm_num) hnn
      linarith only [h1, h2, h3, show (2 : ℝ) ^ 61 * ((M : ℝ) * L_X ^ 2 * L_ξ) =
        (2 : ℝ) ^ 61 * (M : ℝ) * L_X ^ 2 * L_ξ by ring]
    have hBh_le : (B_blk : ℝ) * (h_avg : ℝ) ≤ (2 : ℝ) ^ 33 * L_X ^ 2 := by
      calc (B_blk : ℝ) * (h_avg : ℝ) ≤ ((2 : ℝ) ^ 19 * L_X) * ((2 : ℝ) ^ 14 * L_X) :=
            mul_le_mul hB_le hh_le (Nat.cast_nonneg _) (by linarith only [hLX8])
        _ = (2 : ℝ) ^ 33 * L_X ^ 2 := by ring
    have hclog3M : (Nat.clog 2 (3 * M) : ℝ) ≤ 3 * (M : ℝ) := by
      exact_mod_cast clog2_le_self (3 * M)
    have hm1 : (1 : ℝ) ≤ (m_sim : ℝ) := by
      rw [← Nat.cast_one]; exact Nat.cast_le.mpr (le_max_left 1 _)
    have hcb_m : (counterBits m_sim : ℝ) ≤ (2 : ℝ) ^ 9 * L_ξ := by
      calc (counterBits m_sim : ℝ) ≤ 2 * paperLog (2 * (m_sim : ℝ)) := counterBits_le_two_mul_paperLog m_sim
        _ ≤ 2 * (2 * (m_sim : ℝ)) :=
            mul_le_mul_of_nonneg_left (paperLog_le_self_of_ge_two (by linarith only [hm1])) (by norm_num)
        _ ≤ (2 : ℝ) ^ 9 * L_ξ := by linarith only [hm_le]
    have hclog_m2 : (Nat.clog 2 (m_sim + 2) : ℝ) ≤ (2 : ℝ) ^ 8 * L_ξ := by
      have h1 : (Nat.clog 2 (m_sim + 2) : ℝ) ≤ ((m_sim + 2 : ℕ) : ℝ) := by
        exact_mod_cast clog2_le_self (m_sim + 2)
      push_cast at h1; linarith only [h1, hm_le, hLξ8]
    have hLL_ge1 : (1 : ℝ) ≤ L_X * L_ξ := by nlinarith only [hLX8, hLξ8]
    have hoverhead :
        32 * ((Nat.clog 2 (N_cnt + 1) : ℝ) + (Nat.clog 2 B_blk : ℝ) + (Nat.clog 2 h_avg : ℝ) +
          (Nat.clog 2 (3 * M) : ℝ) + (counterBits m_sim : ℝ) + (Nat.clog 2 (m_sim + 2) : ℝ) + 1) ≤
        (2 : ℝ) ^ 15 * L_X * L_ξ * ((M : ℝ) + 1) := by
      have hsum : (Nat.clog 2 (N_cnt + 1) : ℝ) + (Nat.clog 2 B_blk : ℝ) + (Nat.clog 2 h_avg : ℝ) +
          (Nat.clog 2 (3 * M) : ℝ) + (counterBits m_sim : ℝ) + (Nat.clog 2 (m_sim + 2) : ℝ) + 1 ≤
          172 * L_X + 3 * (M : ℝ) + 768 * L_ξ + 1 := by
        linarith only [hclog_N, hclog_B, hclog_h, hclog3M, hcb_m, hclog_m2]
      have hLX_le : L_X ≤ L_X * L_ξ * ((M : ℝ) + 1) := by
        have h1 : L_X ≤ L_X * L_ξ := by nlinarith only [hLX8, hLξ8]
        nlinarith only [h1, hM1, hLX8, hLξ8]
      have hLξ_le : L_ξ ≤ L_X * L_ξ * ((M : ℝ) + 1) := by
        have h1 : L_ξ ≤ L_X * L_ξ := by nlinarith only [hLX8, hLξ8]
        nlinarith only [h1, hM1, hLX8, hLξ8]
      have hM_le : (M : ℝ) ≤ L_X * L_ξ * ((M : ℝ) + 1) := by
        nlinarith only [hLL_ge1, hM1]
      have h1_le : (1 : ℝ) ≤ L_X * L_ξ * ((M : ℝ) + 1) := by
        nlinarith only [hLL_ge1, hM1]
      linarith only [hsum, hLX_le, hLξ_le, hM_le, h1_le]
    -- Assemble real bound on total work
    set P_base : ℝ := (perCallGates : ℝ) + (perCallOracles : ℝ) +
      ((n : ℝ) * (K : ℝ) + 1) * L_X ^ 2 + (M : ℝ) + 1
    have hP_nn : 0 ≤ P_base := by dsimp only [P_base]; positivity
    have hinner_work :
        (4 * (perCallGates : ℝ) + 4 * (perCallOracles : ℝ) +
          4 * ((n : ℝ) * (K : ℝ) + 1) * ((B_blk : ℝ) * (h_avg : ℝ)) + 16 * (M : ℝ) +
          32 * ((Nat.clog 2 (N_cnt + 1) : ℝ) + (Nat.clog 2 B_blk : ℝ) + (Nat.clog 2 h_avg : ℝ) +
            (Nat.clog 2 (3 * M) : ℝ) + (counterBits m_sim : ℝ) + (Nat.clog 2 (m_sim + 2) : ℝ) + 1)) ≤
        (2 : ℝ) ^ 36 * L_X * L_ξ * P_base := by
      have h1 : 4 * (perCallGates : ℝ) + 4 * (perCallOracles : ℝ) ≤
          4 * L_X * L_ξ * ((perCallGates : ℝ) + (perCallOracles : ℝ)) := by
        nlinarith only [hLL_ge1, Nat.cast_nonneg (α := ℝ) perCallGates, Nat.cast_nonneg (α := ℝ) perCallOracles]
      have h2 : 4 * ((n : ℝ) * (K : ℝ) + 1) * ((B_blk : ℝ) * (h_avg : ℝ)) ≤
          (2 : ℝ) ^ 35 * L_X * L_ξ * (((n : ℝ) * (K : ℝ) + 1) * L_X ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hBh_le (show 0 ≤ 4 * ((n : ℝ) * (K : ℝ) + 1) by positivity)
        have hnn : 0 ≤ ((n : ℝ) * (K : ℝ) + 1) * L_X ^ 2 := by positivity
        nlinarith only [hLL_ge1, hmul, hnn]
      have h3 : 16 * (M : ℝ) ≤ 16 * L_X * L_ξ * (M : ℝ) := by
        nlinarith only [hLL_ge1, hM1]
      have h4 : (2 : ℝ) ^ 15 * L_X * L_ξ * ((M : ℝ) + 1) ≤ (2 : ℝ) ^ 15 * L_X * L_ξ * P_base := by
        refine mul_le_mul_of_nonneg_left ?_ (by nlinarith only [hLL_ge1])
        dsimp only [P_base]
        have hnn : 0 ≤ (perCallGates : ℝ) + (perCallOracles : ℝ) + ((n : ℝ) * (K : ℝ) + 1) * L_X ^ 2 := by
          positivity
        linarith only [hnn]
      have h123 : 4 * L_X * L_ξ * ((perCallGates : ℝ) + (perCallOracles : ℝ)) +
          (2 : ℝ) ^ 35 * L_X * L_ξ * (((n : ℝ) * (K : ℝ) + 1) * L_X ^ 2) +
          16 * L_X * L_ξ * (M : ℝ) ≤ (2 : ℝ) ^ 35 * L_X * L_ξ * P_base := by
        dsimp only [P_base]
        have hLL : 0 ≤ L_X * L_ξ := by linarith only [hLL_ge1]
        have hnn1 : 0 ≤ (perCallGates : ℝ) + (perCallOracles : ℝ) := by positivity
        have hnn2 : 0 ≤ ((n : ℝ) * (K : ℝ) + 1) * L_X ^ 2 := by positivity
        nlinarith only [hLL, hnn1, hnn2, hM1]
      linarith only [h1, h2, h3, hoverhead, h4, h123, hLL_ge1, hP_nn]
    have hbit_le : ((T * p_bits : ℕ) : ℝ) + ((step2BitOps : ℕ) : ℝ) + ((postBitOps : ℕ) : ℝ) ≤
        (2 : ℝ) ^ 12 * (M : ℝ) * L_X ^ 3 * L_ξ ^ 2 * P_base := by
      dsimp only [step2BitOps, postBitOps]; push_cast
      have h1 : (T : ℝ) * (p_bits : ℝ) ≤ 1000 * L_X * L_ξ := by
        calc (T : ℝ) * (p_bits : ℝ) ≤ (5 * L_X) * (200 * L_ξ) :=
              mul_le_mul hT_le hp_le (Nat.cast_nonneg _) (by linarith only [hLX8])
          _ = 1000 * L_X * L_ξ := by ring
      have h2 : (T : ℝ) * (M : ℝ) * (p_bits : ℝ) ≤ 1000 * (M : ℝ) * L_X * L_ξ := by
        have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) M)
        linarith only [hmul]
      have h3 : (M : ℝ) * ((Nat.clog 2 (N_cnt + 1) : ℝ) + (p_bits : ℝ)) ≤
          302 * (M : ℝ) * L_X * L_ξ := by
        have hLX_le : L_X ≤ L_X * L_ξ := by nlinarith only [hLX8, hLξ8]
        have hLξ_le : L_ξ ≤ L_X * L_ξ := by nlinarith only [hLX8, hLξ8]
        have hsum : (Nat.clog 2 (N_cnt + 1) : ℝ) + (p_bits : ℝ) ≤ 302 * L_X * L_ξ := by
          linarith only [hclog_N, hp_le, hLX_le, hLξ_le]
        have hmul := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) M)
        linarith only [hmul]
      have hP1 : 1 ≤ P_base := by
        dsimp only [P_base]
        have hnn : 0 ≤ (perCallGates : ℝ) + (perCallOracles : ℝ) + ((n : ℝ) * (K : ℝ) + 1) * L_X ^ 2 + (M : ℝ) := by
          positivity
        linarith only [hnn]
      have hdom : (M : ℝ) * L_X * L_ξ ≤ (M : ℝ) * L_X ^ 3 * L_ξ ^ 2 * P_base := by
        have hLX2 : (1 : ℝ) ≤ L_X ^ 2 := by nlinarith only [hLX8]
        have h1' : (1 : ℝ) ≤ L_X ^ 2 * L_ξ := by nlinarith only [hLX2, hLξ8]
        have h2' : (1 : ℝ) ≤ L_X ^ 2 * L_ξ * P_base := by nlinarith only [h1', hP1]
        have hnn : 0 ≤ (M : ℝ) * L_X * L_ξ := by nlinarith only [hM1, hLL_ge1]
        have hmul := mul_le_mul_of_nonneg_left h2' hnn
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
          4 * ((n : ℝ) * (K : ℝ) + 1) * ((B_blk : ℝ) * (h_avg : ℝ)) + 16 * (M : ℝ) +
          32 * ((Nat.clog 2 (N_cnt + 1) : ℝ) + (Nat.clog 2 B_blk : ℝ) + (Nat.clog 2 h_avg : ℝ) +
            (Nat.clog 2 (3 * M) : ℝ) + (counterBits m_sim : ℝ) + (Nat.clog 2 (m_sim + 2) : ℝ) + 1))) := by
      have hcast : (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          (((0 + 0 + T * p_bits) + (step2Gates + step2Oracles + (step2BitOps + postBitOps)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hwork_nat
      refine hcast.trans_eq ?_
      dsimp only [step2Gates, step2Oracles]; push_cast; ring
    have hprod_main : (N_calls : ℝ) * ((2 : ℝ) ^ 36 * L_X * L_ξ * P_base) ≤
        (2 : ℝ) ^ 97 * (M : ℝ) * L_X ^ 3 * L_ξ ^ 2 * P_base := by
      calc (N_calls : ℝ) * ((2 : ℝ) ^ 36 * L_X * L_ξ * P_base)
          ≤ ((2 : ℝ) ^ 61 * (M : ℝ) * L_X ^ 2 * L_ξ) * ((2 : ℝ) ^ 36 * L_X * L_ξ * P_base) :=
            mul_le_mul_of_nonneg_right hNcalls_le (by nlinarith only [hLL_ge1, hP_nn])
        _ = (2 : ℝ) ^ 97 * (M : ℝ) * L_X ^ 3 * L_ξ ^ 2 * P_base := by ring
    have hq_step : (N_calls : ℝ) * (4 * (perCallGates : ℝ) + 4 * (perCallOracles : ℝ) +
          4 * ((n : ℝ) * (K : ℝ) + 1) * ((B_blk : ℝ) * (h_avg : ℝ)) + 16 * (M : ℝ) +
          32 * ((Nat.clog 2 (N_cnt + 1) : ℝ) + (Nat.clog 2 B_blk : ℝ) + (Nat.clog 2 h_avg : ℝ) +
            (Nat.clog 2 (3 * M) : ℝ) + (counterBits m_sim : ℝ) + (Nat.clog 2 (m_sim + 2) : ℝ) + 1)) ≤
        (2 : ℝ) ^ 97 * (M : ℝ) * L_X ^ 3 * L_ξ ^ 2 * P_base :=
      (mul_le_mul_of_nonneg_left hinner_work (Nat.cast_nonneg N_calls)).trans hprod_main
    unfold retainedStageWorkConst
    have hbase_nn : 0 ≤ (M : ℝ) * L_X ^ 3 * L_ξ ^ 2 * P_base :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hM1]) (pow_nonneg (by linarith only [hLX8]) 3))
        (sq_nonneg L_ξ)) hP_nn
    linarith only [hwork_R, hbit_le, hq_step, hbase_nn]

theorem compiledRetainedStageCosted_gates_le {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X) (hXM : M ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
                        ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ) :
    ∀ τ : (compiledRetainedStageCosted hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits).Transcript,
      (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
        retainedStageWorkConst * (M : ℝ) * (paperLog (X : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))) ^ 2 *
          ((perCallGates : ℝ) + (perCallOracles : ℝ) +
            ((n : ℝ) * (K : ℝ) + 1) * (paperLog (X : ℝ)) ^ 2 + (M : ℝ) + 1) := fun τ => by
  have hgw : CostedBatchProtocol.transcriptGates τ ≤ CostedBatchProtocol.transcriptWork τ := by
    unfold CostedBatchProtocol.transcriptWork; omega
  exact (Nat.cast_le.mpr hgw).trans
    (compiledRetainedStageCosted_work_le hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits τ)

theorem compiledRetainedStageCosted_peakQubits_le {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X) (hXM : M ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
                        ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ) :
    ∀ τ : (compiledRetainedStageCosted hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits).Transcript,
      (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
        retainedStageQubitConst *
          (((n * K : ℕ) : ℝ) * (paperLog (X : ℝ)) ^ 2 + (M : ℝ) * (paperLog (X : ℝ)) ^ 2 +
            (auxQubits : ℝ) + paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))) := by
  by_cases hξ1 : 1 ≤ ξ_stage
  · have hdef : compiledRetainedStageCosted hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits = .halt σ 0 0 := by
      unfold compiledRetainedStageCosted; exact dite_eq_left hξ1
    generalize compiledRetainedStageCosted hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits = P at hdef ⊢
    subst hdef
    intro τ
    rcases τ with ⟨⟩
    change ((0 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]
    have hC := retainedStageQubitConst_ge_one
    have hLX := paperLog_pos (X : ℝ)
    have hLξ := paperLog_pos (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))
    positivity
  · have hξ_lt1 : ξ_stage < 1 := lt_of_not_ge hξ1
    have hdef : compiledRetainedStageCosted hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits =
        compiledRetainedStageCore hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
          perCallGates perCallOracles auxQubits := by
      unfold compiledRetainedStageCosted; exact dite_eq_right hξ1
    generalize compiledRetainedStageCosted hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits = P at hdef ⊢
    subst hdef
    intro τ
    let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
    let T : ℕ := keepSteps (X : ℝ)
    let h_avg : ℕ := Nat.ceil (20 * (T : ℝ) / η)
    let B_blk : ℕ := Nat.ceil (1 + 65536 * (T : ℝ))
    let b_star : ℝ := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
    let N_cnt : ℕ := keepCounterCutoff T b_star
    let α_max : ℝ := 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2
    let r_sim : ℕ := max 1 (Nat.ceil (2 * α_max))
    let m_sim : ℕ := max 1 (Nat.ceil (2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))))
    let K_p : ℝ := (T : ℝ) + 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage +
      42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage
    let p_extra : ℕ := max 1 (Nat.clog 2 (Nat.ceil K_p))
    let p_bits : ℕ := 8 * T + p_extra
    let step2Qubits : ℕ :=
      B_blk * h_avg * (n * K) + T * M * Nat.clog 2 (N_cnt + 1) + auxQubits +
        Nat.clog 2 (3 * M) + Nat.clog 2 B_blk + Nat.clog 2 h_avg +
        counterBits m_sim + Nat.clog 2 (m_sim + 2) + 8
    have hq_nat : CostedBatchProtocol.transcriptPeakQubits τ ≤ step2Qubits := by
      have hall : ∀ τ' : (compiledRetainedStageCore hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ hξ_lt1
          perCallGates perCallOracles auxQubits).Transcript,
          CostedBatchProtocol.transcriptPeakQubits τ' ≤ step2Qubits := by
        unfold compiledRetainedStageCore
        dsimp only
        intro τ'
        refine measure_transcriptPeakQubits_le _ _ _ _ _ _ _ _ (Nat.zero_le _) (fun c τ₂ => ?_) τ'
        generalize keepCrossing T b_star _ = opt at τ₂
        cases opt with
        | none => rcases τ₂ with ⟨⟩; exact Nat.zero_le _
        | some j_star => exact le_of_eq (singleStep_transcriptPeakQubits _ _ _ _ _ _ _ _ τ₂)
      exact hall τ
    set L_X : ℝ := paperLog (X : ℝ)
    set L_ξ : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))
    have hbds : RetainedStageParamBounds M X T h_avg B_blk b_star N_cnt α_max r_sim m_sim p_bits L_X L_ξ :=
      retained_stage_param_bounds hM hX256 hXM hξ hξ_lt1
    have hLX8 : 8 ≤ L_X := hbds.hLX8
    have hLX_le_Lξ : L_X ≤ L_ξ := hbds.hLX_le_Lξ
    have hT_le : (T : ℝ) ≤ 5 * L_X := hbds.hT_le
    have hh_le : (h_avg : ℝ) ≤ (2 : ℝ) ^ 14 * L_X := hbds.hh_le
    have hB_le : (B_blk : ℝ) ≤ (2 : ℝ) ^ 19 * L_X := hbds.hB_le
    have hm_le : (m_sim : ℝ) ≤ (2 : ℝ) ^ 7 * L_ξ := hbds.hm_le
    have hclog_N : (Nat.clog 2 (N_cnt + 1) : ℝ) ≤ 102 * L_X := hbds.hclog_N
    have hclog_B : (Nat.clog 2 B_blk : ℝ) ≤ 40 * L_X := hbds.hclog_B
    have hclog_h : (Nat.clog 2 h_avg : ℝ) ≤ 30 * L_X := hbds.hclog_h
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hLξ8 : 8 ≤ L_ξ := by linarith only [hLX8, hLX_le_Lξ]
    have hBh_le : (B_blk : ℝ) * (h_avg : ℝ) ≤ (2 : ℝ) ^ 33 * L_X ^ 2 := by
      calc (B_blk : ℝ) * (h_avg : ℝ) ≤ ((2 : ℝ) ^ 19 * L_X) * ((2 : ℝ) ^ 14 * L_X) :=
            mul_le_mul hB_le hh_le (Nat.cast_nonneg _) (by linarith only [hLX8])
        _ = (2 : ℝ) ^ 33 * L_X ^ 2 := by ring
    have h1 : ((B_blk * h_avg * (n * K) : ℕ) : ℝ) ≤ (2 : ℝ) ^ 33 * (((n * K : ℕ) : ℝ) * L_X ^ 2) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      have hmul := mul_le_mul_of_nonneg_right hBh_le (Nat.cast_nonneg (α := ℝ) (n * K))
      linarith only [hmul]
    have h2 : ((T * M * Nat.clog 2 (N_cnt + 1) : ℕ) : ℝ) ≤ 510 * ((M : ℝ) * L_X ^ 2) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      have h1' : (T : ℝ) * (Nat.clog 2 (N_cnt + 1) : ℝ) ≤ (5 * L_X) * (102 * L_X) :=
        mul_le_mul hT_le hclog_N (Nat.cast_nonneg _) (by linarith only [hLX8])
      have h2' := mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg (α := ℝ) M)
      linarith only [h2']
    have h3 : (Nat.clog 2 (3 * M) : ℝ) + (Nat.clog 2 B_blk : ℝ) + (Nat.clog 2 h_avg : ℝ) ≤
        73 * ((M : ℝ) * L_X ^ 2) := by
      have h3M : (Nat.clog 2 (3 * M) : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast clog2_le_self (3 * M)
      have hLX2 : (1 : ℝ) ≤ L_X ^ 2 := by nlinarith only [hLX8]
      have hM_le : (M : ℝ) ≤ (M : ℝ) * L_X ^ 2 := by nlinarith only [hM1, hLX2]
      have hL_le : L_X ≤ (M : ℝ) * L_X ^ 2 := by
        have h1' : L_X ≤ L_X ^ 2 := by nlinarith only [hLX8]
        nlinarith only [h1', hM1, hLX8]
      linarith only [h3M, hclog_B, hclog_h, hM_le, hL_le]
    have h4 : (counterBits m_sim : ℝ) + (Nat.clog 2 (m_sim + 2) : ℝ) + 8 ≤ 776 * L_ξ := by
      have hm1 : (1 : ℝ) ≤ (m_sim : ℝ) := by
        rw [← Nat.cast_one]; exact Nat.cast_le.mpr (le_max_left 1 _)
      have hcb : (counterBits m_sim : ℝ) ≤ (2 : ℝ) ^ 9 * L_ξ := by
        calc (counterBits m_sim : ℝ) ≤ 2 * paperLog (2 * (m_sim : ℝ)) := counterBits_le_two_mul_paperLog m_sim
          _ ≤ 2 * (2 * (m_sim : ℝ)) :=
              mul_le_mul_of_nonneg_left (paperLog_le_self_of_ge_two (by linarith only [hm1])) (by norm_num)
          _ ≤ (2 : ℝ) ^ 9 * L_ξ := by linarith only [hm_le]
      have hcm2 : (Nat.clog 2 (m_sim + 2) : ℝ) ≤ (2 : ℝ) ^ 8 * L_ξ := by
        have h := (Nat.cast_le (α := ℝ)).mpr (clog2_le_self (m_sim + 2))
        push_cast at h; linarith only [h, hm_le, hLξ8]
      linarith only [hcb, hcm2, hLξ8]
    have hcast : (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤ (step2Qubits : ℝ) :=
      Nat.cast_le.mpr hq_nat
    refine hcast.trans ?_
    have hstep_split : (step2Qubits : ℝ) =
        ((B_blk * h_avg * (n * K) : ℕ) : ℝ) + ((T * M * Nat.clog 2 (N_cnt + 1) : ℕ) : ℝ) +
          (auxQubits : ℝ) + ((Nat.clog 2 (3 * M) : ℝ) + (Nat.clog 2 B_blk : ℝ) + (Nat.clog 2 h_avg : ℝ)) +
          ((counterBits m_sim : ℝ) + (Nat.clog 2 (m_sim + 2) : ℝ) + 8) := by
      dsimp only [step2Qubits]; push_cast; ring
    rw [hstep_split]
    unfold retainedStageQubitConst
    have hnn1 : 0 ≤ ((n * K : ℕ) : ℝ) * L_X ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hnn2 : 0 ≤ (M : ℝ) * L_X ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hnn3 : 0 ≤ (auxQubits : ℝ) := Nat.cast_nonneg _
    have hnn4 : 0 ≤ L_ξ := by linarith only [hLξ8]
    linarith only [h1, h2, h3, h4, hnn1, hnn2, hnn3, hnn4]

end CompiledRetainedStage

end

end WUP.GeneralTomography
