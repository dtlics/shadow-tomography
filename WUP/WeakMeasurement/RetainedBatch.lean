import WUP.WeakMeasurement.RetainedBatchProtocol

/-!
# Retained-Batch Weak Measurement (`WUP.WeakMeasurement.RetainedBatch`)

Main assembly for Appendix B (`app_keep.tex`) and the Retained-Data half of Theorem A.1
(`thm:keep`, `app_measurement.tex`), re-exporting `RetainedBatchCore` and
`RetainedBatchProtocol`:
- Per-step concrete protocol inequalities (`keep_step_j0_bound`, `keep_step_jpos_bound`),
  pointwise & expected Born-rule risk bounds (`keepCondRiskPure_pointwise_le`,
  `retainedBatchRisk_bound`), explicit step schedule `keepSteps`, and `thm_keep`.
- Appendix B.3 & B.4 (`optional_linear_field_variance`, `mixed_orbit_uncertainty_real_paulis`).
-/

noncomputable section

namespace WUP.WeakMeasurement

open BigOperators Matrix MeasureTheory Set WUP.Foundations
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

private def j0Uz (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  ((counterZ_hermitian N 4096).eigenvectorUnitary : Matrix _ _ ℂ)

private def j0LamZ (N : ℕ) : Fin (N + 1) → ℝ :=
  (counterZ_hermitian N 4096).eigenvalues

private def j0Weight (N : ℕ) (a : Fin (N + 1)) : ℝ :=
  ‖j0Uz N ⟨0, Nat.succ_pos N⟩ a‖ ^ 2

private def j0Prob (M N : ℕ) (c : Fin M → Fin (N + 1)) : ℝ :=
  ∏ i : Fin M, j0Weight N (c i)

private def j0HBranch (B : ℕ) {M N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (β₁ : ℝ) (b : Bool) (c : Fin M → Fin (N + 1)) :
    HermitianMat (Fin B → d_reg) ℂ :=
  let sgn : ℝ := if b then -1 else 1
  ⟨((β₁ : ℝ) : ℂ) • ∑ i : Fin M, (((sgn * j0LamZ N (c i) : ℝ) : ℂ) • (batchAvgA B S i).mat) -
    ((β₁ ^ 2 : ℝ) : ℂ) • ∑ i : Fin M, (batchAvgD B S i).mat, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_sum, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (batchAvgA B S i).H.eq]
    · congr 1; refine Finset.sum_congr rfl fun i _ => (batchAvgD B S i).H.eq⟩

private def j0HSgn (B : ℕ) {M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (hT : 1 ≤ T) (S : Fin M → HermitianMat d_reg ℂ) (β₁ : ℝ) (b : Bool) :
    HermitianMat (KeepSpace B M T N d_reg) ℂ :=
  let j0 : Fin T := ⟨0, hT⟩
  let sgn : ℝ := if b then -1 else 1
  ⟨((β₁ * sgn : ℝ) : ℂ) • ∑ i : Fin M, counterLift j0 i (counterZ N 4096) * liftData (batchAvgA B S i).mat -
    ((β₁ ^ 2 : ℝ) : ℂ) • ∑ i : Fin M, liftData (batchAvgD B S i).mat, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_sum, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_mul, counterLift_conjTranspose, (counterZ_hermitian N 4096).eq,
        liftData_conjTranspose, (batchAvgA B S i).H.eq, counterLift_comm_liftData]
    · congr 1; refine Finset.sum_congr rfl fun i _ => by
        rw [liftData_conjTranspose, (batchAvgD B S i).H.eq]⟩

private lemma j0Uz_props (N : ℕ) (hN : 1 ≤ N) :
    j0Uz N ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ ∧
    (j0Uz N)ᴴ * counterZ N 4096 * j0Uz N = Matrix.diagonal (fun a => (j0LamZ N a : ℂ)) ∧
    (∀ a, 0 ≤ j0Weight N a) ∧
    ∑ a : Fin (N + 1), j0Weight N a = 1 ∧
    ∑ a : Fin (N + 1), j0Weight N a * j0LamZ N a = 0 ∧
    ∑ a : Fin (N + 1), j0Weight N a * (j0LamZ N a) ^ 2 = 4096 := by
  have hUz_mem : j0Uz N ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ :=
    (counterZ_hermitian N 4096).eigenvectorUnitary.prop
  have hUz'Uz : (j0Uz N)ᴴ * j0Uz N = 1 := (Matrix.mem_unitaryGroup_iff').mp hUz_mem
  have hUz_sp : counterZ N 4096 = j0Uz N * Matrix.diagonal (fun a => (j0LamZ N a : ℂ)) * (j0Uz N)ᴴ := by
    simpa [j0Uz, j0LamZ, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      (counterZ_hermitian N 4096).spectral_theorem
  have hUz_diag : (j0Uz N)ᴴ * counterZ N 4096 * j0Uz N = Matrix.diagonal (fun a => (j0LamZ N a : ℂ)) := by
    calc (j0Uz N)ᴴ * counterZ N 4096 * j0Uz N
        = (j0Uz N)ᴴ * (j0Uz N * Matrix.diagonal (fun a => (j0LamZ N a : ℂ)) * (j0Uz N)ᴴ) * j0Uz N := by
            rw [← hUz_sp]
      _ = ((j0Uz N)ᴴ * j0Uz N) * Matrix.diagonal (fun a => (j0LamZ N a : ℂ)) * ((j0Uz N)ᴴ * j0Uz N) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun a => (j0LamZ N a : ℂ)) := by rw [hUz'Uz, Matrix.one_mul, Matrix.mul_one]
  have hq_nn : ∀ a, 0 ≤ j0Weight N a := fun a => sq_nonneg _
  have hq_sum : ∑ a : Fin (N + 1), j0Weight N a = 1 := by
    have hUU' : j0Uz N * (j0Uz N)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hUz_mem
    have h00 := congrArg Complex.re (congrFun (congrFun hUU' ⟨0, Nat.succ_pos N⟩) ⟨0, Nat.succ_pos N⟩)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at h00
    rw [← h00]
    refine Finset.sum_congr rfl fun a _ => ?_
    change ‖j0Uz N ⟨0, Nat.succ_pos N⟩ a‖ ^ 2 =
      (j0Uz N ⟨0, Nat.succ_pos N⟩ a * star (j0Uz N ⟨0, Nat.succ_pos N⟩ a)).re
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hq_mean : ∑ a : Fin (N + 1), j0Weight N a * j0LamZ N a = 0 := by
    have hZ0 : (counterZ N 4096) ⟨0, Nat.succ_pos N⟩ ⟨0, Nat.succ_pos N⟩ = 0 := by
      simp [counterZ, counterAnn]
    have hsp := congrFun (congrFun hUz_sp ⟨0, Nat.succ_pos N⟩) ⟨0, Nat.succ_pos N⟩
    have hre := congrArg Complex.re hsp
    rw [hZ0, Complex.zero_re, Matrix.mul_apply] at hre
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.re_sum] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun a _ => ?_
    change ‖j0Uz N ⟨0, Nat.succ_pos N⟩ a‖ ^ 2 * j0LamZ N a =
      (j0Uz N ⟨0, Nat.succ_pos N⟩ a * (j0LamZ N a : ℂ) * star (j0Uz N ⟨0, Nat.succ_pos N⟩ a)).re
    have hmul : j0Uz N ⟨0, Nat.succ_pos N⟩ a * (j0LamZ N a : ℂ) * star (j0Uz N ⟨0, Nat.succ_pos N⟩ a) =
        ((‖j0Uz N ⟨0, Nat.succ_pos N⟩ a‖ ^ 2 * j0LamZ N a : ℝ) : ℂ) := by
      rw [mul_right_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_mul]
    rw [hmul, Complex.ofReal_re]
  have hq_sq : ∑ a : Fin (N + 1), j0Weight N a * (j0LamZ N a) ^ 2 = 4096 := by
    have hZ2_00 : (counterZ N 4096 * counterZ N 4096) ⟨0, Nat.succ_pos N⟩ ⟨0, Nat.succ_pos N⟩ = (4096 : ℂ) := by
      have h00 : vecExpVal (counterKet0 N) (counterZ N 4096 * counterZ N 4096) =
          (counterZ N 4096 * counterZ N 4096) ⟨0, Nat.succ_pos N⟩ ⟨0, Nat.succ_pos N⟩ := by
        simp only [vecExpVal, dotProduct, Matrix.mulVec, counterKet0]
        rw [Finset.sum_eq_single (0 : Fin (N + 1))]
        · simp only [Pi.star_apply, Fin.val_zero, ↓reduceIte, star_one, one_mul]
          rw [Finset.sum_eq_single (0 : Fin (N + 1))]
          · simp
          · intro b _ hb; simp [hb]
          · simp
        · intro a _ ha; simp [ha]
        · simp
      rw [← h00]; exact counterZ_ket0_sq N hN (r := 4096) (by norm_num)
    have hZ2_sp : counterZ N 4096 * counterZ N 4096 =
        j0Uz N * Matrix.diagonal (fun a => ((j0LamZ N a ^ 2 : ℝ) : ℂ)) * (j0Uz N)ᴴ := by
      conv_lhs => rw [hUz_sp]
      calc (j0Uz N * Matrix.diagonal (fun a => (j0LamZ N a : ℂ)) * (j0Uz N)ᴴ) *
            (j0Uz N * Matrix.diagonal (fun a => (j0LamZ N a : ℂ)) * (j0Uz N)ᴴ)
          = j0Uz N * Matrix.diagonal (fun a => (j0LamZ N a : ℂ)) * ((j0Uz N)ᴴ * j0Uz N) *
              Matrix.diagonal (fun a => (j0LamZ N a : ℂ)) * (j0Uz N)ᴴ := by simp only [Matrix.mul_assoc]
        _ = j0Uz N * (Matrix.diagonal (fun a => (j0LamZ N a : ℂ)) * Matrix.diagonal (fun a => (j0LamZ N a : ℂ))) * (j0Uz N)ᴴ := by
              rw [hUz'Uz, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = j0Uz N * Matrix.diagonal (fun a => ((j0LamZ N a ^ 2 : ℝ) : ℂ)) * (j0Uz N)ᴴ := by
              congr 2; rw [Matrix.diagonal_mul_diagonal]; ext i j
              by_cases h : i = j
              · subst h; simp [sq]
              · simp [h]
    have hre := congrArg Complex.re (congrFun (congrFun hZ2_sp ⟨0, Nat.succ_pos N⟩) ⟨0, Nat.succ_pos N⟩)
    rw [hZ2_00, show (4096 : ℂ).re = 4096 from by norm_num, Matrix.mul_apply] at hre
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.re_sum] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun a _ => ?_
    change ‖j0Uz N ⟨0, Nat.succ_pos N⟩ a‖ ^ 2 * j0LamZ N a ^ 2 =
      (j0Uz N ⟨0, Nat.succ_pos N⟩ a * ((j0LamZ N a ^ 2 : ℝ) : ℂ) * star (j0Uz N ⟨0, Nat.succ_pos N⟩ a)).re
    have hmul : j0Uz N ⟨0, Nat.succ_pos N⟩ a * ((j0LamZ N a ^ 2 : ℝ) : ℂ) * star (j0Uz N ⟨0, Nat.succ_pos N⟩ a) =
        ((‖j0Uz N ⟨0, Nat.succ_pos N⟩ a‖ ^ 2 * j0LamZ N a ^ 2 : ℝ) : ℂ) := by
      rw [mul_right_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_mul]
    rw [hmul, Complex.ofReal_re]
  exact ⟨hUz_mem, hUz_diag, hq_nn, hq_sum, hq_mean, hq_sq⟩

private lemma j0_block_decomp {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (hT : 1 ≤ T) (hN : 1 ≤ N)
    (S : Fin M → HermitianMat d_reg ℂ) (s : Fin M → ℝ)
    (φ : Ket (Fin B → d_reg)) (β₁ : ℝ) (b : Bool) (t : ℝ) :
    registerLoss (j0HSgn B hT S β₁ b) (fun i => liftDataHerm (batchAvgA B S i)) (fun i => liftDataHerm (batchAvgD B S i))
      (MState.pure (ketTensor φ (keepCounterKet0 T M N))) t
      (runningAvg (fun r i => heis (j0HSgn B hT S β₁ b) r (liftData (batchAvgA B S i).mat)) t) =
      ∑ c : Fin M → Fin (N + 1), j0Prob M N c *
        registerLoss (j0HBranch B S β₁ b c) (fun i => batchAvgA B S i) (fun i => batchAvgD B S i) (MState.pure φ) t
          (runningAvg (fun r i => heis (j0HBranch B S β₁ b c) r (batchAvgA B S i).mat) t) ∧
    opNormSq (MState.pure (ketTensor φ (keepCounterKet0 T M N)))
      (fun i => runningAvg (fun r i' => heis (j0HSgn B hT S β₁ b) r (liftData (batchAvgA B S i').mat)) t i - (s i : ℂ) • 1) =
      ∑ c : Fin M → Fin (N + 1), j0Prob M N c *
        opNormSq (MState.pure φ)
          (fun i => runningAvg (fun r i' => heis (j0HBranch B S β₁ b c) r (batchAvgA B S i').mat) t i - (s i : ℂ) • 1) := by
  let A_d : Fin M → HermitianMat (Fin B → d_reg) ℂ := fun i => batchAvgA B S i
  let D_d : Fin M → HermitianMat (Fin B → d_reg) ℂ := fun i => batchAvgD B S i
  let j0 : Fin T := ⟨0, hT⟩
  obtain ⟨hUz_mem, hUz_diag, _, _, _, _⟩ := j0Uz_props N hN
  let Uloc : Fin T × Fin M → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    fun p => if p.1 = j0 then j0Uz N else 1
  have hUloc_mem : ∀ p, Uloc p ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ := fun p => by
    dsimp [Uloc]; split_ifs
    · exact hUz_mem
    · exact one_mem _
  let V : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ := liftCnt (tensorMat Uloc)
  have hVcnt_mem : tensorMat Uloc ∈ Matrix.unitaryGroup (KeepCnt T M N) ℂ := tensorMat_unitary Uloc hUloc_mem
  have hV_mem : V ∈ Matrix.unitaryGroup (KeepSpace B M T N d_reg) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change (liftCnt (tensorMat Uloc))ᴴ * liftCnt (tensorMat Uloc) = 1
    rw [liftCnt_conjTranspose, liftCnt_mul,
      show (tensorMat Uloc)ᴴ * tensorMat Uloc = 1 from (Matrix.mem_unitaryGroup_iff').mp hVcnt_mem]
    simp [liftCnt]
  have hV'V : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff').mp hV_mem
  have hVV' : V * Vᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hV_mem
  let H_diag : HermitianMat (KeepSpace B M T N d_reg) ℂ :=
    ⟨Vᴴ * (j0HSgn B hT S β₁ b).mat * V, by
      rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (j0HSgn B hT S β₁ b).H.eq, Matrix.mul_assoc]⟩
  let H_blk : KeepCnt T M N → HermitianMat (Fin B → d_reg) ℂ :=
    fun c_all => j0HBranch B S β₁ b (fun i => c_all (j0, i))
  have hblk : ∀ x₁ x₂ c₁ c₂, H_diag.mat (x₁, c₁) (x₂, c₂) =
      if c₁ = c₂ then (H_blk c₁).mat x₁ x₂ else 0 := by
    intro x₁ x₂ c₁ c₂
    have hconj_Z : ∀ i : Fin M,
        Vᴴ * counterLift (B := B) (d_reg := d_reg) j0 i (counterZ N 4096) * V =
          liftCnt (siteOp (j0, i) (Matrix.diagonal fun a => (j0LamZ N a : ℂ))) := fun i => by
      dsimp [V, counterLift]
      rw [liftCnt_conjTranspose, liftCnt_mul, liftCnt_mul,
        siteOp_conj_tensorMat Uloc hUloc_mem (j0, i) (counterZ N 4096)]
      simp only [Uloc, ↓reduceIte, hUz_diag]
    have hdiag_mat : H_diag.mat =
        ((β₁ * (if b then -1 else 1) : ℝ) : ℂ) • ∑ i : Fin M,
          liftCnt (B := B) (d_reg := d_reg) (siteOp (j0, i) (Matrix.diagonal fun a => (j0LamZ N a : ℂ))) *
            liftData (A_d i).mat -
        ((β₁ ^ 2 : ℝ) : ℂ) • ∑ i : Fin M, liftData (D_d i).mat := by
      change Vᴴ * (((β₁ * (if b then -1 else 1) : ℝ) : ℂ) •
          ∑ i : Fin M, counterLift j0 i (counterZ N 4096) * liftData (A_d i).mat -
          ((β₁ ^ 2 : ℝ) : ℂ) • ∑ i : Fin M, liftData (D_d i).mat) * V = _
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul,
        Matrix.mul_sum, Finset.sum_mul]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hcomm_V : liftData (M := M) (T := T) (N := N) (A_d i).mat * V =
            V * liftData (A_d i).mat := liftData_comm_liftCnt _ _
        calc Vᴴ * (counterLift j0 i (counterZ N 4096) * liftData (A_d i).mat) * V
            = (Vᴴ * counterLift j0 i (counterZ N 4096)) * (liftData (A_d i).mat * V) := by
                simp only [Matrix.mul_assoc]
          _ = (Vᴴ * counterLift j0 i (counterZ N 4096)) * (V * liftData (A_d i).mat) := by rw [hcomm_V]
          _ = (Vᴴ * counterLift j0 i (counterZ N 4096) * V) * liftData (A_d i).mat := by
                simp only [Matrix.mul_assoc]
          _ = _ := by rw [hconj_Z i]
      · congr 1; refine Finset.sum_congr rfl fun i _ => by
          have hcomm_V : liftData (M := M) (T := T) (N := N) (D_d i).mat * V =
              V * liftData (D_d i).mat := liftData_comm_liftCnt _ _
          rw [Matrix.mul_assoc, hcomm_V, ← Matrix.mul_assoc, hV'V, Matrix.one_mul]
    rw [hdiag_mat]
    have hsite : ∀ (i : Fin M),
        ((liftCnt (B := B) (d_reg := d_reg) (siteOp (j0, i) (Matrix.diagonal fun a => (j0LamZ N a : ℂ))) *
          liftData (A_d i).mat : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ)) (x₁, c₁) (x₂, c₂) =
          if c₁ = c₂ then (j0LamZ N (c₁ (j0, i)) : ℂ) * (A_d i).mat x₁ x₂ else 0 := by
      intro i
      have hmul : liftCnt (B := B) (d_reg := d_reg) (siteOp (j0, i) (Matrix.diagonal fun a => (j0LamZ N a : ℂ))) *
          liftData (A_d i).mat =
          (A_d i).mat ⊗ₖ siteOp (j0, i) (Matrix.diagonal fun a => (j0LamZ N a : ℂ)) := by
        dsimp only [liftCnt, liftData]
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hmul, Matrix.kroneckerMap_apply, siteOp_apply, Matrix.diagonal_apply]
      by_cases hc : c₁ = c₂
      · subst hc; simp [mul_comm]
      · rw [ite_eq_right hc]
        by_cases hrest : ∀ q, q ≠ (j0, i) → c₁ q = c₂ q
        · have hne : c₁ (j0, i) ≠ c₂ (j0, i) := by
            intro h; apply hc; funext q
            by_cases hq : q = (j0, i)
            · subst hq; exact h
            · exact hrest q hq
          rw [ite_eq_left hrest, ite_eq_right hne, mul_zero]
        · rw [ite_eq_right hrest, mul_zero]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hsum_site : (∑ i : Fin M,
        ((liftCnt (B := B) (d_reg := d_reg) (siteOp (j0, i) (Matrix.diagonal fun a => (j0LamZ N a : ℂ))) *
          liftData (A_d i).mat : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ)) (x₁, c₁) (x₂, c₂)) =
        ∑ i : Fin M, (if c₁ = c₂ then (j0LamZ N (c₁ (j0, i)) : ℂ) * (A_d i).mat x₁ x₂ else 0) :=
      Finset.sum_congr rfl fun i _ => hsite i
    rw [hsum_site]
    by_cases hc : c₁ = c₂
    · subst hc
      change ((β₁ * (if b then -1 else 1) : ℝ) : ℂ) *
          ∑ i : Fin M, (if c₁ = c₁ then (j0LamZ N (c₁ (j0, i)) : ℂ) * (A_d i).mat x₁ x₂ else 0) -
          ((β₁ ^ 2 : ℝ) : ℂ) * ∑ i : Fin M, liftData (M := M) (T := T) (N := N) (D_d i).mat (x₁, c₁) (x₂, c₁) =
        if c₁ = c₁ then
          (((β₁ : ℝ) : ℂ) • ∑ i : Fin M, ((((if b then -1 else 1 : ℝ) * j0LamZ N (c₁ (j0, i)) : ℝ) : ℂ) • (A_d i).mat) -
            ((β₁ ^ 2 : ℝ) : ℂ) • ∑ i : Fin M, (D_d i).mat) x₁ x₂
        else 0
      simp only [↓reduceIte, liftData, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        Complex.ofReal_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    · rw [ite_eq_right hc]
      simp [hc, liftData, Matrix.kroneckerMap_apply]
  have hheis_blk : ∀ (X : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) (r : ℝ),
      Vᴴ * heis (j0HSgn B hT S β₁ b) r (liftData X) * V =
        Matrix.of fun p q : KeepSpace B M T N d_reg =>
          if p.2 = q.2 then heis (H_blk p.2) r X p.1 q.1 else 0 := by
    intro X r
    have hHs : j0HSgn B hT S β₁ b = ⟨V * H_diag.mat * Vᴴ, by
      rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        H_diag.H.eq, Matrix.mul_assoc]⟩ := by
      refine Subtype.ext ?_
      change (j0HSgn B hT S β₁ b).mat = V * (Vᴴ * (j0HSgn B hT S β₁ b).mat * V) * Vᴴ
      simp only [Matrix.mul_assoc]
      rw [hVV', Matrix.mul_one, ← Matrix.mul_assoc, hVV', Matrix.one_mul]
    have hU : unitaryEvol (j0HSgn B hT S β₁ b) r = V * unitaryEvol H_diag r * Vᴴ := by
      conv_lhs => rw [hHs]
      exact unitaryEvol_conj_unitary H_diag V hV_mem r
    have hVc : Vᴴ * liftData (M := M) (T := T) (N := N) X * V = liftData X := by
      have hcomm_V : liftData (M := M) (T := T) (N := N) X * V = V * liftData X :=
        liftData_comm_liftCnt _ _
      rw [Matrix.mul_assoc, hcomm_V, ← Matrix.mul_assoc, hV'V, Matrix.one_mul]
    have hconj : Vᴴ * heis (j0HSgn B hT S β₁ b) r (liftData X) * V = heis H_diag r (liftData X) := by
      unfold heis
      rw [hU]
      generalize unitaryEvol H_diag r = Ud
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Vᴴ * ((V * (Udᴴ * Vᴴ)) * liftData X * (V * Ud * Vᴴ)) * V
          = (Vᴴ * V) * Udᴴ * (Vᴴ * liftData X * V) * Ud * (Vᴴ * V) := by
              simp only [Matrix.mul_assoc]
        _ = Udᴴ * liftData X * Ud := by
              rw [hV'V, Matrix.one_mul, Matrix.mul_one, hVc]
    rw [hconj, liftData, heis_blockDiag_lift H_diag H_blk hblk r X]
  let w_all : KeepCnt T M N → ℂ := fun c_all =>
    if ∀ p : Fin T × Fin M, p.1 ≠ j0 → (c_all p).val = 0 then
      ∏ i : Fin M, star (j0Uz N ⟨0, Nat.succ_pos N⟩ (c_all (j0, i)))
    else 0
  have hVψ : ∀ x c_all, (Vᴴ *ᵥ (ketTensor φ (keepCounterKet0 T M N)).vec) (x, c_all) =
      φ.vec x * w_all c_all := by
    intro x c_all
    have hVstar : Vᴴ = liftCnt (B := B) (d_reg := d_reg) (tensorMat fun p => (Uloc p)ᴴ) := by
      dsimp only [V]; rw [liftCnt_conjTranspose, tensorMat_conjTranspose]
    rw [hVstar]
    change ∑ p : KeepSpace B M T N d_reg,
      ((1 : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) ⊗ₖ tensorMat fun p => (Uloc p)ᴴ) (x, c_all) p *
        (ketTensor φ (keepCounterKet0 T M N)).vec p = φ.vec x * w_all c_all
    rw [Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, one_mul]
      let c0 : KeepCnt T M N := fun _ => ⟨0, Nat.succ_pos N⟩
      rw [Finset.sum_eq_single c0]
      · have hkc0 : (ketTensor φ (keepCounterKet0 T M N)).vec (x, c0) = φ.vec x := by
          simp [ketTensor, keepCounterKet0, c0]
        rw [hkc0, mul_comm]
        congr 1
        dsimp only [w_all]
        simp only [tensorMat, Matrix.of_apply, Matrix.conjTranspose_apply]
        by_cases hother : ∀ p : Fin T × Fin M, p.1 ≠ j0 → (c_all p).val = 0
        · rw [ite_eq_left hother]
          rw [Fintype.prod_prod_type, Finset.prod_eq_single j0]
          · refine Finset.prod_congr rfl fun i _ => by simp [Uloc, c0]
          · intro j' _ hj'
            refine Finset.prod_eq_one fun i _ => ?_
            have h0 : c_all (j', i) = ⟨0, Nat.succ_pos N⟩ := Fin.ext (hother (j', i) hj')
            simp [Uloc, hj', h0, c0]
          · simp
        · rw [ite_eq_right hother]
          push Not at hother
          obtain ⟨p, hp1, hp0⟩ := hother
          refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
          have hne : (0 : Fin (N + 1)) ≠ c_all p := by
            intro h; exact hp0 (congrArg Fin.val h).symm
          simp [Uloc, hp1, c0, hne]
      · intro c' _ hc'
        dsimp only [ketTensor, keepCounterKet0]
        rw [ite_eq_right (fun h => hc' (funext fun p => Fin.ext (h p))), mul_zero, mul_zero]
      · simp
    · intro x' _ hx'; exact Finset.sum_eq_zero fun c' _ => by simp [hx'.symm]
    · simp
  have htrace_blk : ∀ (F : (Fin M → Fin (N + 1)) → Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ),
      let M_blk : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ :=
        Matrix.of fun p q => if p.2 = q.2 then F (fun i => p.2 (j0, i)) p.1 q.1 else 0
      ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * (V * M_blk * Vᴴ)).trace.re =
        ∑ c : Fin M → Fin (N + 1), j0Prob M N c * ((MState.pure φ).m * F c).trace.re := by
    intro F M_blk
    have hcyc : ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * (V * M_blk * Vᴴ)).trace =
        ∑ c_all : KeepCnt T M N, ((‖w_all c_all‖ ^ 2 : ℝ) : ℂ) *
          ((MState.pure φ).m * F (fun i => c_all (j0, i))).trace := by
      have h1 : ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * (V * M_blk * Vᴴ)).trace =
          (Vᴴ * (MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * V * M_blk).trace := by
        calc ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * (V * M_blk * Vᴴ)).trace
            = (((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * V * M_blk) * Vᴴ).trace := by
                simp only [Matrix.mul_assoc]
          _ = (Vᴴ * ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * V * M_blk)).trace :=
                Matrix.trace_mul_comm _ _
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [h1]
      have hVρ_gen : ∀ (M_u : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ)
          (v : Ket (KeepSpace B M T N d_reg)) (p q : KeepSpace B M T N d_reg),
          (M_uᴴ * (MState.pure v).m * M_u) p q = (M_uᴴ *ᵥ v.vec) p * star ((M_uᴴ *ᵥ v.vec) q) := by
        intro M_u v p q
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          Finset.sum_mul, Finset.mul_sum, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        change star (M_u a p) * (v.vec a * star (v.vec b)) * M_u b q =
          star (M_u a p) * v.vec a * (M_u b q * star (v.vec b))
        ring
      set A_rot : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ :=
        Vᴴ * (MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * V
      have hVρ : ∀ p q : KeepSpace B M T N d_reg,
          A_rot p q = (φ.vec p.1 * w_all p.2) * star (φ.vec q.1 * w_all q.2) := by
        intro ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
        dsimp only [A_rot]
        rw [hVρ_gen V (ketTensor φ (keepCounterKet0 T M N)) (x₁, c₁) (x₂, c₂), hVψ x₁ c₁, hVψ x₂ c₂]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c_all _ => ?_
      have hinner : ∀ x : Fin B → d_reg,
          (∑ y : Fin B → d_reg, ∑ c' : KeepCnt T M N,
            A_rot (x, c_all) (y, c') * M_blk (y, c') (x, c_all)) =
          ((‖w_all c_all‖ ^ 2 : ℝ) : ℂ) * ∑ y : Fin B → d_reg,
            (MState.pure φ).m x y * F (fun i => c_all (j0, i)) y x := by
        intro x
        rw [Finset.sum_comm, Finset.sum_eq_single c_all]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hVρ (x, c_all) (y, c_all)]
          dsimp [M_blk]
          simp only [↓reduceIte, map_mul]
          have hwn : w_all c_all * (starRingEnd ℂ) (w_all c_all) = ((‖w_all c_all‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj', ← Complex.ofReal_pow]
          change φ.vec x * w_all c_all * ((starRingEnd ℂ) (φ.vec y) * (starRingEnd ℂ) (w_all c_all)) *
              F (fun i => c_all (j0, i)) y x =
            ((‖w_all c_all‖ ^ 2 : ℝ) : ℂ) * ((φ.vec x * (starRingEnd ℂ) (φ.vec y)) * F (fun i => c_all (j0, i)) y x)
          rw [← hwn]; ring
        · intro c' _ hc'; exact Finset.sum_eq_zero fun y _ => by dsimp [M_blk]; rw [ite_eq_right hc', mul_zero]
        · intro h; exact absurd (Finset.mem_univ c_all) h
      simp_rw [hinner, ← Finset.mul_sum]
    rw [hcyc, Complex.re_sum]
    simp_rw [Complex.re_ofReal_mul]
    let embed : (Fin M → Fin (N + 1)) → KeepCnt T M N :=
      fun c p => if p.1 = j0 then c p.2 else ⟨0, Nat.succ_pos N⟩
    have hw_embed : ∀ c, ‖w_all (embed c)‖ ^ 2 = j0Prob M N c := by
      intro c
      have hother : ∀ p : Fin T × Fin M, p.1 ≠ j0 → (embed c p).val = 0 := fun p hp => by
        simp [embed, hp]
      dsimp [w_all, j0Prob]; rw [ite_eq_left hother, norm_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => by simp [embed, j0Weight]
    have hsupp : ∀ c_all : KeepCnt T M N,
        c_all ∉ Finset.univ.image embed → ‖w_all c_all‖ ^ 2 = 0 := by
      intro c_all hnot
      have hnot_other : ¬ ∀ p : Fin T × Fin M, p.1 ≠ j0 → (c_all p).val = 0 := by
        intro hall; apply hnot
        rw [Finset.mem_image]
        refine ⟨fun i => c_all (j0, i), Finset.mem_univ _, ?_⟩
        funext ⟨j', i'⟩
        by_cases hj' : j' = j0
        · subst hj'; simp [embed]
        · simp [embed, hj']; exact (Fin.ext (hall (j', i') hj')).symm
      dsimp only [w_all]; rw [ite_eq_right hnot_other, norm_zero, zero_pow two_ne_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embed))
      (fun c_all _ hnot => by rw [hsupp c_all hnot, zero_mul])]
    have hinj : Function.Injective embed := by
      intro c₁ c₂ h; funext i
      have := congrFun h (j0, i); simpa [embed] using this
    rw [Finset.sum_image (fun c₁ _ c₂ _ h => hinj h)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hw_embed c]
    have hproj : (fun i => embed c (j0, i)) = c := by funext i; simp [embed]
    rw [hproj]
  have htrace_sq_blk : ∀ (X : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ)
      (F : (Fin M → Fin (N + 1)) → Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ),
      (Vᴴ * X * V = Matrix.of fun p q : KeepSpace B M T N d_reg =>
        if p.2 = q.2 then F (fun i' => p.2 (j0, i')) p.1 q.1 else 0) →
      ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * Xᴴ * X).trace.re =
        ∑ c : Fin M → Fin (N + 1), j0Prob M N c * ((MState.pure φ).m * (F c)ᴴ * F c).trace.re := by
    intro X F hXblk
    have hconjH : Vᴴ * Xᴴ * V = (Vᴴ * X * V)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    have hsq : Vᴴ * (Xᴴ * X) * V =
        Matrix.of fun p q : KeepSpace B M T N d_reg =>
          if p.2 = q.2 then ((F (fun i' => p.2 (j0, i')))ᴴ * F (fun i' => p.2 (j0, i'))) p.1 q.1
          else 0 := by
      calc Vᴴ * (Xᴴ * X) * V
          = (Vᴴ * Xᴴ * V) * (Vᴴ * X * V) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc V Vᴴ, hVV', Matrix.one_mul]
        _ = (Vᴴ * X * V)ᴴ * (Vᴴ * X * V) := by rw [hconjH]
        _ = _ := by
              rw [hXblk]; ext ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
              by_cases hc : c₁ = c₂
              · subst hc; rw [ite_eq_left rfl, Finset.sum_comm, Finset.sum_eq_single c₁]
                · simp only [↓reduceIte]
                · intro c' _ hc'
                  exact Finset.sum_eq_zero fun y _ => by rw [ite_eq_right hc', star_zero, zero_mul]
                · intro h; exact absurd (Finset.mem_univ c₁) h
              · rw [ite_eq_right hc]
                exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c' _ => by
                  by_cases h1' : c' = c₁
                  · subst h1'; rw [ite_eq_right hc, mul_zero]
                  · rw [ite_eq_right h1', star_zero, zero_mul]
    have hmat : Xᴴ * X =
        V * (Matrix.of fun p q : KeepSpace B M T N d_reg =>
          if p.2 = q.2 then ((F (fun i' => p.2 (j0, i')))ᴴ * F (fun i' => p.2 (j0, i'))) p.1 q.1
          else 0) * Vᴴ := by
      rw [← hsq]; simp only [Matrix.mul_assoc]
      rw [hVV', Matrix.mul_one, ← Matrix.mul_assoc, hVV', Matrix.one_mul]
    simp_rw [Matrix.mul_assoc]
    rw [hmat]
    exact htrace_blk (fun c => (F c)ᴴ * F c)
  have hV_run : ∀ i : Fin M,
      Vᴴ * runningAvg (fun r i' => heis (j0HSgn B hT S β₁ b) r (liftData (A_d i').mat)) t i * V =
        Matrix.of fun p q : KeepSpace B M T N d_reg =>
          if p.2 = q.2 then runningAvg (fun r i' => heis (H_blk p.2) r (A_d i').mat) t i p.1 q.1 else 0 := by
    intro i
    have hmul : ∀ p q : KeepSpace B M T N d_reg,
        (Vᴴ * runningAvg (fun r i' => heis (j0HSgn B (N := N) hT S β₁ b) r (liftData (N := N) (A_d i').mat)) t i * V) p q =
        avgScalar (fun r => (Vᴴ * heis (j0HSgn B (N := N) hT S β₁ b) r (liftData (N := N) (A_d i).mat) * V) p q) t := by
      intro p q
      have hcont : Continuous (fun r => heis (j0HSgn B (N := N) hT S β₁ b) r (liftData (N := N) (A_d i).mat)) :=
        continuous_heis _ _
      have hcont_conj : Continuous (fun r => (Vᴴ * heis (j0HSgn B (N := N) hT S β₁ b) r (liftData (N := N) (A_d i).mat) * V) p q) := by
        simp only [Matrix.mul_apply]
        exact continuous_finsetSum _ fun d _ => (continuous_finsetSum _ fun c _ =>
          continuous_const.mul ((continuous_apply d).comp ((continuous_apply c).comp hcont))).mul continuous_const
      have hcont_ent : ∀ c d, Continuous (fun r => heis (j0HSgn B (N := N) hT S β₁ b) r (liftData (N := N) (A_d i).mat) c d) :=
        fun c d => (continuous_apply d).comp ((continuous_apply c).comp hcont)
      rw [avgScalar_eq_integral_unit hcont_conj t]
      simp only [Matrix.mul_apply, runningAvg, Matrix.of_apply]
      simp_rw [fun c d => avgScalar_eq_integral_unit (hcont_ent c d) t]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun d _ => ?_
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_finsetSum]
        · congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [intervalIntegral.integral_const_mul]
        · intro c _
          exact (continuous_const.mul ((continuous_apply d).comp ((continuous_apply c).comp
            (hcont.comp (continuous_id.mul continuous_const))))).intervalIntegrable 0 1
      · intro d _
        exact ((continuous_finsetSum _ fun c _ => continuous_const.mul ((continuous_apply d).comp
          ((continuous_apply c).comp (hcont.comp (continuous_id.mul continuous_const))))).mul
          continuous_const).intervalIntegrable 0 1
    ext p q
    rw [hmul p q]
    simp_rw [hheis_blk (A_d i).mat]
    simp only [Matrix.of_apply]
    by_cases hc : p.2 = q.2
    · simp [hc, runningAvg]
    · simp [hc, avgScalar]
  constructor
  · unfold registerLoss registerJ opNormSq opInner
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmat : heis (j0HSgn B hT S β₁ b) t (liftData (D_d i).mat) -
          heis (j0HSgn B hT S β₁ b) t (liftData (A_d i).mat) * heis (j0HSgn B hT S β₁ b) t (liftData (A_d i).mat) =
          V * (Matrix.of fun p q : KeepSpace B M T N d_reg =>
            if p.2 = q.2 then
              (heis (H_blk p.2) t (D_d i).mat - heis (H_blk p.2) t (A_d i).mat * heis (H_blk p.2) t (A_d i).mat) p.1 q.1
            else 0) * Vᴴ := by
        have h1 := hheis_blk (D_d i).mat t
        have h2 := hheis_blk (A_d i).mat t
        have hsq : Vᴴ * (heis (j0HSgn B hT S β₁ b) t (liftData (A_d i).mat) *
              heis (j0HSgn B hT S β₁ b) t (liftData (A_d i).mat)) * V =
            Matrix.of fun p q : KeepSpace B M T N d_reg =>
              if p.2 = q.2 then (heis (H_blk p.2) t (A_d i).mat * heis (H_blk p.2) t (A_d i).mat) p.1 q.1 else 0 := by
          calc Vᴴ * (heis (j0HSgn B hT S β₁ b) t (liftData (A_d i).mat) *
                heis (j0HSgn B hT S β₁ b) t (liftData (A_d i).mat)) * V
              = (Vᴴ * heis (j0HSgn B hT S β₁ b) t (liftData (A_d i).mat) * V) *
                  (Vᴴ * heis (j0HSgn B hT S β₁ b) t (liftData (A_d i).mat) * V) := by
                  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc V Vᴴ, hVV', Matrix.one_mul]
            _ = _ := by
                  rw [h2]; ext ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
                  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
                  by_cases hc : c₁ = c₂
                  · subst hc; rw [ite_eq_left rfl, Finset.sum_comm, Finset.sum_eq_single c₁]
                    · simp only [↓reduceIte]
                    · intro c' _ hc'; exact Finset.sum_eq_zero fun y _ => by rw [ite_eq_right hc', mul_zero]
                    · intro h; exact absurd (Finset.mem_univ c₁) h
                  · rw [ite_eq_right hc]
                    exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c' _ => by
                      by_cases h1' : c₁ = c'
                      · subst h1'; rw [ite_eq_right hc, mul_zero]
                      · rw [ite_eq_right h1', zero_mul]
        have hsub : Vᴴ * (heis (j0HSgn B hT S β₁ b) t (liftData (D_d i).mat) -
            heis (j0HSgn B hT S β₁ b) t (liftData (A_d i).mat) * heis (j0HSgn B hT S β₁ b) t (liftData (A_d i).mat)) * V =
            Matrix.of fun p q : KeepSpace B M T N d_reg =>
              if p.2 = q.2 then
                (heis (H_blk p.2) t (D_d i).mat - heis (H_blk p.2) t (A_d i).mat * heis (H_blk p.2) t (A_d i).mat) p.1 q.1
              else 0 := by
          rw [Matrix.mul_sub, Matrix.sub_mul, h1, hsq]; ext p q; simp; split_ifs <;> simp
        rw [← hsub]; simp only [Matrix.mul_assoc]
        rw [hVV', Matrix.mul_one, ← Matrix.mul_assoc, hVV', Matrix.one_mul]
      change ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m *
          (heis (j0HSgn B hT S β₁ b) t (liftData (D_d i).mat) -
            heis (j0HSgn B hT S β₁ b) t (liftData (A_d i).mat) * heis (j0HSgn B hT S β₁ b) t (liftData (A_d i).mat))).trace.re = _
      rw [hmat]
      exact htrace_blk (fun c => heis (j0HBranch B S β₁ b c) t (D_d i).mat -
        heis (j0HBranch B S β₁ b c) t (A_d i).mat * heis (j0HBranch B S β₁ b c) t (A_d i).mat)
    · conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      let diff_tot := heis (j0HSgn B (N := N) hT S β₁ b) t (liftData (N := N) (A_d i).mat) -
        runningAvg (fun r i' => heis (j0HSgn B (N := N) hT S β₁ b) r (liftData (N := N) (A_d i').mat)) t i
      let diff_c : (Fin M → Fin (N + 1)) → Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ :=
        fun c => heis (j0HBranch B S β₁ b c) t (A_d i).mat -
          runningAvg (fun r i' => heis (j0HBranch B S β₁ b c) r (A_d i').mat) t i
      have hdiff_blk : Vᴴ * diff_tot * V =
          Matrix.of fun p q : KeepSpace B M T N d_reg =>
            if p.2 = q.2 then diff_c (fun i' => p.2 (j0, i')) p.1 q.1 else 0 := by
        dsimp [diff_tot]
        rw [Matrix.mul_sub, Matrix.sub_mul, hheis_blk (A_d i).mat t, hV_run i]
        ext p q; simp [diff_c, H_blk]; split_ifs <;> simp
      exact htrace_sq_blk diff_tot diff_c hdiff_blk
  · unfold opNormSq opInner
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    let diff_tot := runningAvg (fun r i' => heis (j0HSgn B (N := N) hT S β₁ b) r (liftData (N := N) (A_d i').mat)) t i -
      (s i : ℂ) • 1
    let diff_c : (Fin M → Fin (N + 1)) → Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ :=
      fun c => runningAvg (fun r i' => heis (j0HBranch B S β₁ b c) r (A_d i').mat) t i - (s i : ℂ) • 1
    have hdiff_blk : Vᴴ * diff_tot * V =
        Matrix.of fun p q : KeepSpace B M T N d_reg =>
          if p.2 = q.2 then diff_c (fun i' => p.2 (j0, i')) p.1 q.1 else 0 := by
      dsimp [diff_tot]
      rw [Matrix.mul_sub, Matrix.sub_mul, hV_run i, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV'V]
      ext ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
      simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
        Prod.mk.injEq, diff_c, H_blk]
      by_cases hc : c₁ = c₂
      · subst hc; simp
      · simp [hc]
    exact htrace_sq_blk diff_tot diff_c hdiff_blk

private lemma j0_parity_eq {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (hT : 1 ≤ T)
    (S : Fin M → HermitianMat d_reg ℂ) (s : Fin M → ℝ)
    (φ : Ket (Fin B → d_reg)) (β₁ : ℝ) (t : ℝ) :
    registerLoss (j0HSgn B hT S β₁ true) (fun i => liftDataHerm (batchAvgA B S i)) (fun i => liftDataHerm (batchAvgD B S i))
      (MState.pure (ketTensor φ (keepCounterKet0 T M N))) t
      (runningAvg (fun r i => heis (j0HSgn B hT S β₁ true) r (liftData (batchAvgA B S i).mat)) t) =
    registerLoss (j0HSgn B hT S β₁ false) (fun i => liftDataHerm (batchAvgA B S i)) (fun i => liftDataHerm (batchAvgD B S i))
      (MState.pure (ketTensor φ (keepCounterKet0 T M N))) t
      (runningAvg (fun r i => heis (j0HSgn B hT S β₁ false) r (liftData (batchAvgA B S i).mat)) t) ∧
    opNormSq (MState.pure (ketTensor φ (keepCounterKet0 T M N)))
      (fun i => runningAvg (fun r i' => heis (j0HSgn B hT S β₁ true) r (liftData (batchAvgA B S i').mat)) t i - (s i : ℂ) • 1) =
    opNormSq (MState.pure (ketTensor φ (keepCounterKet0 T M N)))
      (fun i => runningAvg (fun r i' => heis (j0HSgn B hT S β₁ false) r (liftData (batchAvgA B S i').mat)) t i - (s i : ℂ) • 1) := by
  let A_d : Fin M → HermitianMat (Fin B → d_reg) ℂ := fun i => batchAvgA B S i
  let D_d : Fin M → HermitianMat (Fin B → d_reg) ℂ := fun i => batchAvgD B S i
  let j0 : Fin T := ⟨0, hT⟩
  let Ploc : Fin T × Fin M → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    fun p => if p.1 = j0 then counterParity N else 1
  have hPloc_u : ∀ p, Ploc p ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ := fun p => by
    dsimp [Ploc]; split_ifs
    · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        (counterParity_unitary N).2, (counterParity_unitary N).1]
    · exact one_mem _
  let Ppar : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ := liftCnt (tensorMat Ploc)
  have hPpar_mem : Ppar ∈ Matrix.unitaryGroup (KeepSpace B M T N d_reg) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, liftCnt_conjTranspose, liftCnt_mul]
    have htm := (Matrix.mem_unitaryGroup_iff').mp (tensorMat_unitary Ploc hPloc_u)
    rw [Matrix.star_eq_conjTranspose] at htm
    rw [htm]
    simp [liftCnt]
  have hPparH : Pparᴴ = Ppar := by
    dsimp [Ppar]; rw [liftCnt_conjTranspose, tensorMat_conjTranspose]
    congr 2; funext p; dsimp [Ploc]; split_ifs
    · exact (counterParity_unitary N).2
    · simp
  have hPpar2 : Ppar * Ppar = 1 := by
    have h1 := (Matrix.mem_unitaryGroup_iff').mp hPpar_mem
    rw [Matrix.star_eq_conjTranspose] at h1
    rwa [hPparH] at h1
  have hPpar_H : j0HSgn B hT S β₁ true = ⟨Ppar * (j0HSgn B hT S β₁ false).mat * Pparᴴ, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (j0HSgn B hT S β₁ false).H.eq,
      Matrix.mul_assoc]⟩ := by
    refine Subtype.ext ?_
    change (((β₁ * -1 : ℝ) : ℂ) • ∑ i : Fin M, counterLift j0 i (counterZ N 4096) * liftData (A_d i).mat -
        ((β₁ ^ 2 : ℝ) : ℂ) • ∑ i : Fin M, liftData (D_d i).mat) =
      Ppar * (((β₁ * 1 : ℝ) : ℂ) • ∑ i : Fin M, counterLift j0 i (counterZ N 4096) * liftData (A_d i).mat -
        ((β₁ ^ 2 : ℝ) : ℂ) • ∑ i : Fin M, liftData (D_d i).mat) * Pparᴴ
    rw [hPparH]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul, Matrix.mul_sum, Finset.sum_mul]
    have hcomm_P : ∀ X : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ,
        liftData (M := M) (T := T) (N := N) X * Ppar = Ppar * liftData X :=
      fun X => liftData_comm_liftCnt X (tensorMat Ploc)
    congr 1
    · have hneg : (((β₁ * -1 : ℝ) : ℂ) • ∑ i : Fin M, counterLift j0 i (counterZ N 4096) * liftData (A_d i).mat) =
          ((β₁ * 1 : ℝ) : ℂ) • ∑ i : Fin M, (-counterLift j0 i (counterZ N 4096)) * liftData (A_d i).mat := by
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ext a b; simp
      rw [hneg]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      have hrew_rhs : Ppar * (counterLift j0 i (counterZ N 4096) * liftData (A_d i).mat) * Ppar =
          (Ppar * counterLift j0 i (counterZ N 4096) * Ppar) * liftData (A_d i).mat := by
        simp only [Matrix.mul_assoc]; rw [hcomm_P]
      rw [hrew_rhs]
      congr 1
      dsimp [Ppar, counterLift]
      rw [liftCnt_mul, liftCnt_mul]
      have hconj := siteOp_conj_tensorMat Ploc hPloc_u (j0, i) (counterZ N 4096)
      have hP_H : (tensorMat Ploc)ᴴ = tensorMat Ploc := by
        rw [tensorMat_conjTranspose]; congr 1; funext p; dsimp [Ploc]; split_ifs
        · exact (counterParity_unitary N).2
        · simp
      rw [hP_H] at hconj
      rw [hconj]
      simp only [Ploc, ↓reduceIte, (counterParity_unitary N).2, counterParity_conj_Z]
      ext c₁ c₂; simp [liftCnt, Matrix.kroneckerMap_apply, siteOp_apply]; split_ifs <;> ring
    · congr 1; refine Finset.sum_congr rfl fun i _ => by
        rw [Matrix.mul_assoc, hcomm_P, ← Matrix.mul_assoc, hPpar2, Matrix.one_mul]
  have hPpar_heis : ∀ (X : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) (r : ℝ),
      heis (j0HSgn B hT S β₁ true) r (liftData X) = Ppar * heis (j0HSgn B hT S β₁ false) r (liftData X) * Ppar := by
    intro X r
    have hU : unitaryEvol (j0HSgn B hT S β₁ true) r = Ppar * unitaryEvol (j0HSgn B hT S β₁ false) r * Ppar := by
      conv_lhs => rw [hPpar_H]
      rw [unitaryEvol_conj_unitary (j0HSgn B hT S β₁ false) Ppar hPpar_mem r, hPparH]
    have hPparX : Ppar * liftData X * Ppar = liftData X := by
      have hcomm_P : liftData (M := M) (T := T) (N := N) X * Ppar = Ppar * liftData X :=
        liftData_comm_liftCnt X (tensorMat Ploc)
      rw [Matrix.mul_assoc, hcomm_P, ← Matrix.mul_assoc, hPpar2, Matrix.one_mul]
    unfold heis
    rw [hU]
    generalize unitaryEvol (j0HSgn B hT S β₁ false) r = Uf
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPparH]
    calc (Ppar * (Ufᴴ * Ppar)) * liftData X * (Ppar * Uf * Ppar)
        = Ppar * Ufᴴ * (Ppar * liftData X * Ppar) * Uf * Ppar := by
            simp only [Matrix.mul_assoc]
      _ = Ppar * (Ufᴴ * liftData X * Uf) * Ppar := by
            rw [hPparX]; simp only [Matrix.mul_assoc]
  have hPpar_run : ∀ i : Fin M,
      runningAvg (fun r i' => heis (j0HSgn B hT S β₁ true) r (liftData (A_d i').mat)) t i =
        Ppar * runningAvg (fun r i' => heis (j0HSgn B hT S β₁ false) r (liftData (A_d i').mat)) t i * Ppar := by
    intro i
    have hcont := continuous_heis (j0HSgn B (N := N) hT S β₁ false) (liftData (N := N) (A_d i).mat)
    ext a b
    simp only [runningAvg, Matrix.of_apply, Matrix.mul_apply, hPpar_heis]
    have hcont_l : Continuous (fun r => (Ppar * heis (j0HSgn B (N := N) hT S β₁ false) r (liftData (N := N) (A_d i).mat) * Ppar) a b) := by
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ fun d _ => (continuous_finsetSum _ fun c _ =>
        continuous_const.mul ((continuous_apply d).comp ((continuous_apply c).comp hcont))).mul continuous_const
    simp only [Matrix.mul_apply] at hcont_l
    have hcont_ent : ∀ c d, Continuous (fun r => heis (j0HSgn B (N := N) hT S β₁ false) r (liftData (N := N) (A_d i).mat) c d) :=
      fun c d => (continuous_apply d).comp ((continuous_apply c).comp hcont)
    rw [avgScalar_eq_integral_unit hcont_l t]
    simp_rw [fun c d => avgScalar_eq_integral_unit (hcont_ent c d) t]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_finsetSum]
      · congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [intervalIntegral.integral_const_mul]
      · intro c _
        exact (continuous_const.mul ((continuous_apply d).comp ((continuous_apply c).comp
          (hcont.comp (continuous_id.mul continuous_const))))).intervalIntegrable 0 1
    · intro d _
      exact ((continuous_finsetSum _ fun c _ => continuous_const.mul ((continuous_apply d).comp
        ((continuous_apply c).comp (hcont.comp (continuous_id.mul continuous_const))))).mul
        continuous_const).intervalIntegrable 0 1
  have hPpar_ρ : Ppar * (MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * Ppar =
      (MState.pure (ketTensor φ (keepCounterKet0 T M N))).m := by
    have hPpar_ket : Ppar *ᵥ (ketTensor φ (keepCounterKet0 T M N)).vec =
        (ketTensor φ (keepCounterKet0 T M N)).vec := by
      ext ⟨x, c⟩
      simp only [Ppar, liftCnt, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, one_mul]
        let c0 : KeepCnt T M N := fun _ => ⟨0, Nat.succ_pos N⟩
        rw [Finset.sum_eq_single c0]
        · by_cases hc0 : c = c0
          · subst hc0
            have hprod1 : tensorMat Ploc c0 c0 = 1 := by
              dsimp [tensorMat, Ploc, c0]
              exact Finset.prod_eq_one fun p _ => by split_ifs <;> simp [counterParity]
            rw [hprod1, one_mul]
          · have hprod0 : tensorMat Ploc c c0 = 0 := by
              have hex : ∃ p, c p ≠ c0 p := by by_contra h; push Not at h; exact hc0 (funext h)
              obtain ⟨p, hp⟩ := hex
              dsimp [tensorMat]
              refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
              dsimp [Ploc]; split_ifs
              · simp [counterParity, hp]
              · simp [hp]
            have hne : ¬ ∀ p, (c p).val = 0 := by intro h; apply hc0; funext p; exact Fin.ext (h p)
            rw [hprod0, zero_mul]
            dsimp only [ketTensor, keepCounterKet0]
            rw [ite_eq_right hne, mul_zero]
        · intro c' _ hc'
          have hne : ¬ ∀ p, (c' p).val = 0 := by intro h; apply hc'; funext p; exact Fin.ext (h p)
          dsimp only [ketTensor, keepCounterKet0]
          rw [ite_eq_right hne, mul_zero, mul_zero]
        · simp
      · intro x' _ hx'; exact Finset.sum_eq_zero fun c' _ => by simp [Ne.symm hx']
      · simp
    ext p q
    have h1 := congrFun hPpar_ket p
    have h2 := congrArg star (congrFun hPpar_ket q)
    change (Ppar * (MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * Ppar) p q =
      (ketTensor φ (keepCounterKet0 T M N)).vec p * star ((ketTensor φ (keepCounterKet0 T M N)).vec q)
    rw [← h1, ← h2]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
      star_sum, star_mul']
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    have hPparqb : star (Ppar q b) = Ppar b q := by
      have := congrFun (congrFun hPparH b) q
      simpa [Matrix.conjTranspose_apply] using this
    rw [hPparqb]; change Ppar p a * ((ketTensor φ (keepCounterKet0 T M N)).vec a *
        star ((ketTensor φ (keepCounterKet0 T M N)).vec b)) * Ppar b q = _
    ring
  have htr_Ppar : ∀ X : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ,
      ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * (Ppar * X * Ppar)).trace =
        ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * X).trace := fun X => by
    calc ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * (Ppar * X * Ppar)).trace
        = (((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * Ppar * X) * Ppar).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Ppar * ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * Ppar * X)).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((Ppar * (MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * Ppar) * X).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * X).trace := by rw [hPpar_ρ]
  constructor
  · unfold registerLoss registerJ opNormSq opInner
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => ?_
      refine congrArg Complex.re ?_
      change ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m *
          (heis (j0HSgn B hT S β₁ true) t (liftData (D_d i).mat) -
            heis (j0HSgn B hT S β₁ true) t (liftData (A_d i).mat) * heis (j0HSgn B hT S β₁ true) t (liftData (A_d i).mat))).trace =
        ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m *
          (heis (j0HSgn B hT S β₁ false) t (liftData (D_d i).mat) -
            heis (j0HSgn B hT S β₁ false) t (liftData (A_d i).mat) * heis (j0HSgn B hT S β₁ false) t (liftData (A_d i).mat))).trace
      simp_rw [hPpar_heis]
      have hrew : Ppar * heis (j0HSgn B hT S β₁ false) t (liftData (D_d i).mat) * Ppar -
          (Ppar * heis (j0HSgn B hT S β₁ false) t (liftData (A_d i).mat) * Ppar) *
            (Ppar * heis (j0HSgn B hT S β₁ false) t (liftData (A_d i).mat) * Ppar) =
          Ppar * (heis (j0HSgn B hT S β₁ false) t (liftData (D_d i).mat) -
            heis (j0HSgn B hT S β₁ false) t (liftData (A_d i).mat) * heis (j0HSgn B hT S β₁ false) t (liftData (A_d i).mat)) * Ppar := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
        congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Ppar Ppar, hPpar2, Matrix.one_mul]
      rw [hrew, htr_Ppar]
    · refine Finset.sum_congr rfl fun i _ => ?_
      refine congrArg Complex.re ?_
      change ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m *
          (heis (j0HSgn B hT S β₁ true) t (liftData (A_d i).mat) -
            runningAvg (fun r i' => heis (j0HSgn B hT S β₁ true) r (liftData (A_d i').mat)) t i)ᴴ *
          (heis (j0HSgn B hT S β₁ true) t (liftData (A_d i).mat) -
            runningAvg (fun r i' => heis (j0HSgn B hT S β₁ true) r (liftData (A_d i').mat)) t i)).trace =
        ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m *
          (heis (j0HSgn B hT S β₁ false) t (liftData (A_d i).mat) -
            runningAvg (fun r i' => heis (j0HSgn B hT S β₁ false) r (liftData (A_d i').mat)) t i)ᴴ *
          (heis (j0HSgn B hT S β₁ false) t (liftData (A_d i).mat) -
            runningAvg (fun r i' => heis (j0HSgn B hT S β₁ false) r (liftData (A_d i').mat)) t i)).trace
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hPpar_heis, hPpar_run i]
      have hsub : Ppar * heis (j0HSgn B hT S β₁ false) t (liftData (A_d i).mat) * Ppar -
          Ppar * runningAvg (fun r i' => heis (j0HSgn B hT S β₁ false) r (liftData (A_d i').mat)) t i * Ppar =
          Ppar * (heis (j0HSgn B hT S β₁ false) t (liftData (A_d i).mat) -
            runningAvg (fun r i' => heis (j0HSgn B hT S β₁ false) r (liftData (A_d i').mat)) t i) * Ppar := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [hsub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPparH]
      have hsq : (Ppar * ((heis (j0HSgn B hT S β₁ false) t (liftData (A_d i).mat) -
            runningAvg (fun r i' => heis (j0HSgn B hT S β₁ false) r (liftData (A_d i').mat)) t i)ᴴ * Ppar)) *
          (Ppar * (heis (j0HSgn B hT S β₁ false) t (liftData (A_d i).mat) -
            runningAvg (fun r i' => heis (j0HSgn B hT S β₁ false) r (liftData (A_d i').mat)) t i) * Ppar) =
          Ppar * ((heis (j0HSgn B hT S β₁ false) t (liftData (A_d i).mat) -
            runningAvg (fun r i' => heis (j0HSgn B hT S β₁ false) r (liftData (A_d i').mat)) t i)ᴴ *
            (heis (j0HSgn B hT S β₁ false) t (liftData (A_d i).mat) -
              runningAvg (fun r i' => heis (j0HSgn B hT S β₁ false) r (liftData (A_d i').mat)) t i)) * Ppar := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Ppar Ppar, hPpar2, Matrix.one_mul]
      rw [hsq, htr_Ppar]
  · unfold opNormSq opInner
    refine Finset.sum_congr rfl fun i _ => ?_
    refine congrArg Complex.re ?_
    change ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m *
        (runningAvg (fun r i' => heis (j0HSgn B hT S β₁ true) r (liftData (A_d i').mat)) t i - (s i : ℂ) • 1)ᴴ *
        (runningAvg (fun r i' => heis (j0HSgn B hT S β₁ true) r (liftData (A_d i').mat)) t i - (s i : ℂ) • 1)).trace =
      ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m *
        (runningAvg (fun r i' => heis (j0HSgn B hT S β₁ false) r (liftData (A_d i').mat)) t i - (s i : ℂ) • 1)ᴴ *
        (runningAvg (fun r i' => heis (j0HSgn B hT S β₁ false) r (liftData (A_d i').mat)) t i - (s i : ℂ) • 1)).trace
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hPpar_run i]
    have hsub : Ppar * runningAvg (fun r i' => heis (j0HSgn B hT S β₁ false) r (liftData (A_d i').mat)) t i * Ppar -
        (s i : ℂ) • (1 : Matrix _ _ ℂ) =
        Ppar * (runningAvg (fun r i' => heis (j0HSgn B hT S β₁ false) r (liftData (A_d i').mat)) t i -
          (s i : ℂ) • 1) * Ppar := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPpar2]
    rw [hsub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPparH]
    have hsq : (Ppar * ((runningAvg (fun r i' => heis (j0HSgn B hT S β₁ false) r (liftData (A_d i').mat)) t i -
          (s i : ℂ) • 1)ᴴ * Ppar)) *
        (Ppar * (runningAvg (fun r i' => heis (j0HSgn B hT S β₁ false) r (liftData (A_d i').mat)) t i -
          (s i : ℂ) • 1) * Ppar) =
        Ppar * ((runningAvg (fun r i' => heis (j0HSgn B hT S β₁ false) r (liftData (A_d i').mat)) t i -
          (s i : ℂ) • 1)ᴴ *
          (runningAvg (fun r i' => heis (j0HSgn B hT S β₁ false) r (liftData (A_d i').mat)) t i -
            (s i : ℂ) • 1)) * Ppar := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Ppar Ppar, hPpar2, Matrix.one_mul]
    rw [hsq, htr_Ppar]

open scoped Matrix.Norms.L2Operator in
private lemma j0_norm_F_Qs {B M : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (hB : 2 ≤ B)
    (S : Fin M → HermitianMat d_reg ℂ) (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 1)
    {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) :
    ‖(-∑ i : Fin M, batchAvgD B S i).mat‖ ≤ (M : ℝ) ∧
    ‖(∑ i : Fin M, (batchAvgD B S i - (2 * s i) • batchAvgA B S i +
      (s i ^ 2) • (1 : HermitianMat (Fin B → d_reg) ℂ))).mat‖ ≤ (M : ℝ) := by
  have hBpos : 0 < B := by omega
  let A_d : Fin M → HermitianMat (Fin B → d_reg) ℂ := fun i => batchAvgA B S i
  let D_d : Fin M → HermitianMat (Fin B → d_reg) ℂ := fun i => batchAvgD B S i
  constructor
  · rw [HermitianMat.mat_neg, norm_neg, HermitianMat.mat_finset_sum]
    calc ‖∑ i : Fin M, (D_d i).mat‖
        ≤ ∑ i : Fin M, ‖(D_d i).mat‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
            l2_opNorm_le_one_of_zero_le_le_one (D_d i)
              (batchAvgA_bounds hBpos S hS i).2.2.1 (batchAvgA_bounds hBpos S hS i).2.2.2.1
      _ = (M : ℝ) := by simp
  · rw [HermitianMat.mat_finset_sum]
    calc ‖∑ i : Fin M, (D_d i - (2 * s i) • A_d i + (s i ^ 2) • (1 : HermitianMat (Fin B → d_reg) ℂ)).mat‖
        ≤ ∑ i : Fin M, ‖(D_d i - (2 * s i) • A_d i + (s i ^ 2) • (1 : HermitianMat (Fin B → d_reg) ℂ)).mat‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i : Fin M, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hterm_eq : D_d i - (2 * s i) • A_d i + (s i ^ 2) • (1 : HermitianMat (Fin B → d_reg) ℂ) =
              ((B : ℝ)⁻¹) • ∑ k : Fin B, regHerm k ((S i - s i • 1) ^ 2) := by
            refine Subtype.ext ?_
            have hBne : (B : ℝ) ≠ 0 := by exact_mod_cast hBpos.ne'
            have hBc : (((B : ℝ)⁻¹ : ℝ) : ℂ) * (B : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hBne
            have hsq_k : ∀ k : Fin B, (regHerm k ((S i - s i • 1) ^ 2)).mat =
                (regHerm k (S i ^ 2)).mat - ((2 * s i : ℝ) : ℂ) • (regHerm k (S i)).mat +
                  ((s i ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) := by
              intro k
              have hSsq : ((S i - s i • (1 : HermitianMat d_reg ℂ)) ^ 2).mat =
                  (S i ^ 2).mat + ((-2 * s i : ℝ) : ℂ) • (S i).mat + ((s i ^ 2 : ℝ) : ℂ) • 1 := by
                rw [HermitianMat.mat_pow, sq, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
                  Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
                  Matrix.one_mul, Matrix.mul_one, HermitianMat.mat_pow, sq]
                ext a b; simp [Complex.real_smul]; ring
              rw [regHerm_mat, hSsq, regOp_add, regOp_add, regOp_smul, regOp_smul, regOp_one]
              ext a b; simp [regHerm_mat]; ring
            change (D_d i - (2 * s i) • A_d i + (s i ^ 2) • (1 : HermitianMat _ ℂ)).mat =
              (((B : ℝ)⁻¹) • ∑ k : Fin B, regHerm k ((S i - s i • 1) ^ 2)).mat
            rw [HermitianMat.mat_add, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_smul,
              HermitianMat.mat_one, HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
            simp_rw [hsq_k, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
            dsimp [D_d, A_d, batchAvgD, batchAvgA]
            rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
              HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
            simp_rw [regHerm_mat]
            ext a b
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
            calc (((B : ℝ)⁻¹ : ℝ) : ℂ) * (∑ k : Fin B, regOp k (S i ^ 2).mat) a b -
                  ((2 * s i : ℝ) : ℂ) * ((((B : ℝ)⁻¹ : ℝ) : ℂ) * (∑ k : Fin B, regOp k (S i).mat) a b) +
                  ((s i ^ 2 : ℝ) : ℂ) * (1 : Matrix _ _ ℂ) a b
                = (((B : ℝ)⁻¹ : ℝ) : ℂ) * (∑ k : Fin B, regOp k (S i ^ 2).mat) a b -
                  ((2 * s i : ℝ) : ℂ) * ((((B : ℝ)⁻¹ : ℝ) : ℂ) * (∑ k : Fin B, regOp k (S i).mat) a b) +
                  ((((B : ℝ)⁻¹ : ℝ) : ℂ) * (B : ℂ)) * (((s i ^ 2 : ℝ) : ℂ) * (1 : Matrix _ _ ℂ) a b) := by
                  rw [hBc, one_mul]
              _ = _ := by ring
          have h0 : 0 ≤ D_d i - (2 * s i) • A_d i + (s i ^ 2) • (1 : HermitianMat (Fin B → d_reg) ℂ) := by
            rw [hterm_eq, HermitianMat.zero_le_iff, HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
            have hsum_psd : (∑ k : Fin B, (regHerm k ((S i - s i • 1) ^ 2)).mat).PosSemidef :=
              Finset.sum_induction _ (fun M : Matrix _ _ ℂ => M.PosSemidef)
                (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun k _ => by
                  have hnn : 0 ≤ (S i - s i • (1 : HermitianMat d_reg ℂ)) ^ 2 := by
                    rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
                    nth_rw 1 [← (S i - s i • (1 : HermitianMat d_reg ℂ)).H]
                    exact Matrix.posSemidef_conjTranspose_mul_self _
                  exact HermitianMat.zero_le_iff.mp (regHerm_nonneg k hnn)
            have hsc : ((B : ℝ)⁻¹) • (∑ k : Fin B, (regHerm k ((S i - s i • 1) ^ 2)).mat) =
                (((B : ℝ)⁻¹ : ℝ) : ℂ) • (∑ k : Fin B, (regHerm k ((S i - s i • 1) ^ 2)).mat) := by
              ext a b; simp [Complex.real_smul]
            rw [hsc]; exact hsum_psd.smul (by exact_mod_cast inv_nonneg.mpr (Nat.cast_nonneg B))
          have h1 : D_d i - (2 * s i) • A_d i + (s i ^ 2) • (1 : HermitianMat (Fin B → d_reg) ℂ) ≤ 1 := by
            have hX2_le1 : (S i - s i • (1 : HermitianMat d_reg ℂ)) ^ 2 ≤ 1 := by
              have hlo : -(1 : HermitianMat d_reg ℂ) ≤ S i - s i • 1 := by
                rw [HermitianMat.le_iff]
                have hmat : ((S i - s i • (1 : HermitianMat d_reg ℂ)) - -(1 : HermitianMat d_reg ℂ)).mat =
                    (S i).mat + (((1 - s i : ℝ) : ℂ)) • 1 := by
                  rw [HermitianMat.mat_sub, HermitianMat.mat_sub, HermitianMat.mat_smul,
                    HermitianMat.mat_neg, HermitianMat.mat_one]
                  ext a b; simp [Complex.real_smul]; ring
                rw [hmat]
                exact (HermitianMat.zero_le_iff.mp (hS i).1).add
                  (Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr (hs i).2))
              have hhi : S i - s i • 1 ≤ (1 : HermitianMat d_reg ℂ) := by
                rw [HermitianMat.le_iff]
                have hmat : ((1 : HermitianMat d_reg ℂ) - (S i - s i • 1)).mat =
                    ((1 : HermitianMat d_reg ℂ) - S i).mat + ((s i : ℝ) : ℂ) • 1 := by
                  rw [HermitianMat.mat_sub, HermitianMat.mat_sub, HermitianMat.mat_one,
                    HermitianMat.mat_smul, HermitianMat.mat_sub, HermitianMat.mat_one]
                  ext a b; simp [Complex.real_smul]; ring
                rw [hmat]
                exact (HermitianMat.le_iff.mp (hS i).2).add
                  (Matrix.PosSemidef.one.smul (by exact_mod_cast (hs i).1))
              set X := S i - s i • (1 : HermitianMat d_reg ℂ)
              rw [HermitianMat.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
              refine ⟨((1 : HermitianMat d_reg ℂ) - X ^ 2).H, fun w => ?_⟩
              let UX := (X.H.eigenvectorUnitary : Matrix d_reg d_reg ℂ)
              let eX := X.H.eigenvalues
              have hUX_m := X.H.eigenvectorUnitary.prop
              have hUX'UX : UXᴴ * UX = 1 := by
                simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hUX_m
              have hX_sp : X.mat = UX * Matrix.diagonal (fun k => (eX k : ℂ)) * UXᴴ := by
                simpa [UX, eX, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
                  X.H.spectral_theorem
              have he_bd : ∀ k, -1 ≤ eX k ∧ eX k ≤ 1 := by
                intro k
                let uk : d_reg → ℂ := fun y => UX y k
                have huk1 : star uk ⬝ᵥ uk = 1 := by
                  have h := congrFun (congrFun hUX'UX k) k
                  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, uk, mul_comm] using h
                have hXuk : X.mat *ᵥ uk = (eX k : ℂ) • uk := by
                  have hUX'uk : UXᴴ *ᵥ uk = Pi.single k 1 := by
                    ext j; have h := congrFun (congrFun hUX'UX j) k
                    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
                    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, uk, Pi.single_apply]
                    simpa [eq_comm] using h
                  rw [hX_sp, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUX'uk]
                  have hdiag_v : Matrix.diagonal (fun j => (eX j : ℂ)) *ᵥ Pi.single k (1 : ℂ) =
                      (eX k : ℂ) • Pi.single k 1 := by
                    ext j
                    simp only [Matrix.mulVec_diagonal, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
                      mul_ite, mul_one, mul_zero]
                    split_ifs with h
                    · subst h; rfl
                    · rfl
                  rw [hdiag_v, Matrix.mulVec_smul]
                  ext y; simp [uk]
                have hq1 := (HermitianMat.le_iff.mp hlo).dotProduct_mulVec_nonneg uk
                have hq2 := (HermitianMat.le_iff.mp hhi).dotProduct_mulVec_nonneg uk
                have hs1 : (X - -(1 : HermitianMat d_reg ℂ)).mat *ᵥ uk = ((eX k + 1 : ℝ) : ℂ) • uk := by
                  rw [HermitianMat.mat_sub, HermitianMat.mat_neg, HermitianMat.mat_one, sub_neg_eq_add,
                    Matrix.add_mulVec, hXuk, Matrix.one_mulVec]
                  ext y; simp [add_mul]
                have hs2 : ((1 : HermitianMat d_reg ℂ) - X).mat *ᵥ uk = ((1 - eX k : ℝ) : ℂ) • uk := by
                  rw [HermitianMat.mat_sub, HermitianMat.mat_one, Matrix.sub_mulVec, Matrix.one_mulVec, hXuk]
                  ext y; simp [sub_mul]
                rw [hs1, dotProduct_smul, huk1, smul_eq_mul, mul_one] at hq1
                rw [hs2, dotProduct_smul, huk1, smul_eq_mul, mul_one] at hq2
                exact ⟨by have := (Complex.le_def.mp hq1).1; simp at this; linarith,
                  by have := (Complex.le_def.mp hq2).1; simp at this; linarith⟩
              have hdiff : ((1 : HermitianMat d_reg ℂ) - X ^ 2).mat =
                  UX * Matrix.diagonal (fun k => ((1 - eX k ^ 2 : ℝ) : ℂ)) * UXᴴ := by
                have hX2_sp : (X ^ 2).mat = UX * Matrix.diagonal (fun k => ((eX k ^ 2 : ℝ) : ℂ)) * UXᴴ := by
                  rw [HermitianMat.mat_pow, sq, hX_sp]
                  calc (UX * Matrix.diagonal (fun k => (eX k : ℂ)) * UXᴴ) *
                        (UX * Matrix.diagonal (fun k => (eX k : ℂ)) * UXᴴ)
                      = UX * (Matrix.diagonal (fun k => (eX k : ℂ)) * Matrix.diagonal (fun k => (eX k : ℂ))) * UXᴴ := by
                          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc UXᴴ UX, hUX'UX, Matrix.one_mul]
                    _ = UX * Matrix.diagonal (fun k => ((eX k ^ 2 : ℝ) : ℂ)) * UXᴴ := by
                          congr 2; rw [Matrix.diagonal_mul_diagonal]; ext a b
                          by_cases h : a = b
                          · subst h; simp [sq]
                          · simp [h]
                have h1_sp : (1 : Matrix d_reg d_reg ℂ) = UX * Matrix.diagonal (fun _ => (1 : ℂ)) * UXᴴ := by
                  have hUXUX' : UX * UXᴴ = 1 := by
                    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hUX_m
                  rw [Matrix.diagonal_one, Matrix.mul_one, hUXUX']
                rw [HermitianMat.mat_sub, HermitianMat.mat_one, hX2_sp]
                conv_lhs => rw [h1_sp]
                rw [← Matrix.sub_mul, ← Matrix.mul_sub]
                congr 2; ext a b; by_cases h : a = b
                · subst h; simp
                · simp [h]
              rw [hdiff]
              have hdp : (Matrix.diagonal (fun k => ((1 - eX k ^ 2 : ℝ) : ℂ))).PosSemidef := by
                rw [Matrix.posSemidef_diagonal_iff]; intro k
                have ⟨h1', h2'⟩ := he_bd k
                exact_mod_cast (show 0 ≤ 1 - eX k ^ 2 by nlinarith)
              exact (hdp.mul_mul_conjTranspose_same UX).dotProduct_mulVec_nonneg w
            rw [hterm_eq, ← sub_nonneg]
            have hBne : (B : ℝ) ≠ 0 := by exact_mod_cast hBpos.ne'
            have hrew : (1 : HermitianMat (Fin B → d_reg) ℂ) -
                ((B : ℝ)⁻¹) • ∑ k : Fin B, regHerm k ((S i - s i • 1) ^ 2) =
                ((B : ℝ)⁻¹) • ∑ k : Fin B, regHerm k ((1 : HermitianMat d_reg ℂ) - (S i - s i • 1) ^ 2) := by
              refine Subtype.ext ?_
              have hBc : (((B : ℝ)⁻¹ : ℝ) : ℂ) * (B : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hBne
              have hsub_k : ∀ k : Fin B, (regHerm k ((1 : HermitianMat d_reg ℂ) - (S i - s i • 1) ^ 2)).mat =
                  1 - (regHerm k ((S i - s i • 1) ^ 2)).mat := by
                intro k
                rw [regHerm_mat, HermitianMat.mat_sub, HermitianMat.mat_one,
                  show (1 : Matrix d_reg d_reg ℂ) - ((S i - s i • (1 : HermitianMat d_reg ℂ)) ^ 2).mat =
                    1 + (-1 : ℂ) • ((S i - s i • (1 : HermitianMat d_reg ℂ)) ^ 2).mat from by
                      ext a b; simp [sub_eq_add_neg],
                  regOp_add, regOp_one, regOp_smul]
                ext a b; simp [regHerm_mat, sub_eq_add_neg]
              change ((1 : HermitianMat _ ℂ) - ((B : ℝ)⁻¹) • ∑ k : Fin B, regHerm k ((S i - s i • 1) ^ 2)).mat =
                (((B : ℝ)⁻¹) • ∑ k : Fin B, regHerm k ((1 : HermitianMat d_reg ℂ) - (S i - s i • 1) ^ 2)).mat
              rw [HermitianMat.mat_sub, HermitianMat.mat_one, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
                HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
              simp_rw [hsub_k, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                ← Nat.cast_smul_eq_nsmul ℂ]
              ext a b
              simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
              calc (1 : Matrix _ _ ℂ) a b - (((B : ℝ)⁻¹ : ℝ) : ℂ) * (∑ k : Fin B, (regHerm k ((S i - s i • 1) ^ 2)).mat) a b
                  = ((((B : ℝ)⁻¹ : ℝ) : ℂ) * (B : ℂ)) * (1 : Matrix _ _ ℂ) a b -
                      (((B : ℝ)⁻¹ : ℝ) : ℂ) * (∑ k : Fin B, (regHerm k ((S i - s i • 1) ^ 2)).mat) a b := by
                    rw [hBc, one_mul]
                _ = _ := by ring
            rw [hrew, HermitianMat.zero_le_iff, HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
            have hsum_psd : (∑ k : Fin B, (regHerm k ((1 : HermitianMat d_reg ℂ) - (S i - s i • 1) ^ 2)).mat).PosSemidef :=
              Finset.sum_induction _ (fun M : Matrix _ _ ℂ => M.PosSemidef)
                (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun k _ =>
                HermitianMat.zero_le_iff.mp (regHerm_nonneg k (sub_nonneg.mpr hX2_le1))
            have hsc : ((B : ℝ)⁻¹) • (∑ k : Fin B, (regHerm k ((1 : HermitianMat d_reg ℂ) - (S i - s i • 1) ^ 2)).mat) =
                (((B : ℝ)⁻¹ : ℝ) : ℂ) • (∑ k : Fin B, (regHerm k ((1 : HermitianMat d_reg ℂ) - (S i - s i • 1) ^ 2)).mat) := by
              ext a b; simp [Complex.real_smul]
            rw [hsc]; exact hsum_psd.smul (by exact_mod_cast inv_nonneg.mpr (Nat.cast_nonneg B))
          exact l2_opNorm_le_one_of_zero_le_le_one _ h0 h1
      _ = (M : ℝ) := by simp

open scoped Matrix.Norms.L2Operator in
/-- **First-step (`j = 0`) inequality on the concrete retained-batch protocol**
    via `keep_step_ineq_start`, spectral decomposition of layer-0 `Z_{0,i}`,
    `counterParity_conj_Z`, and `counterZ_ket0_sq` (`app_keep.tex:124–131`). -/
lemma keep_step_j0_bound {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (hB : 2 ≤ B) (hM : 1 ≤ M) (hT : 1 ≤ T) (hN : 1 ≤ N)
    (S : Fin M → HermitianMat d_reg ℂ) (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 1)
    (b_star : ℝ) {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (φ : Ket (Fin B → d_reg)) :
    let u0 : ℝ → Fin T → ℝ := fun x k => if k.val = 0 then x else 1
    θ * (∫ x in (0 : ℝ)..1, keepLossPure B S (N := N) b_star s φ (u0 x) 1 hT) +
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, keepDispPure B S (N := N) b_star s φ (u0 x) ⟨0, hT⟩) ≤
      keepLossPure B S (N := N) b_star s φ (u0 1) 0 (Nat.zero_le T) +
        4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * (1 / 256 : ℝ) ^ T := by
  intro u0
  let j0 : Fin T := ⟨0, hT⟩
  let β₁ : ℝ := (1 / 16 : ℝ) ^ T
  have hβ₁_pos : 0 < β₁ := by positivity
  have hβ₁_ne : β₁ ≠ 0 := hβ₁_pos.ne'
  have hBpos : 0 < B := by omega
  let A_d : Fin M → HermitianMat (Fin B → d_reg) ℂ := fun i => batchAvgA B S i
  let D_d : Fin M → HermitianMat (Fin B → d_reg) ℂ := fun i => batchAvgD B S i
  let lamZ : Fin (N + 1) → ℝ := j0LamZ N
  let q : Fin (N + 1) → ℝ := j0Weight N
  obtain ⟨_, _, hq_nn, hq_sum, hq_mean, hq_sq⟩ := j0Uz_props N hN
  let pZ : (Fin M → Fin (N + 1)) → ℝ := j0Prob M N
  have hpZ_nn : ∀ c, 0 ≤ pZ c := fun c => Finset.prod_nonneg fun i _ => hq_nn (c i)
  have hpZ_sum : ∑ c : Fin M → Fin (N + 1), pZ c = 1 := by
    dsimp [pZ, j0Prob]; rw [← Fintype.prod_sum]; simp [hq_sum]
  let H_branch : Bool → (Fin M → Fin (N + 1)) → HermitianMat (Fin B → d_reg) ℂ := j0HBranch B S β₁
  let H_sgn : Bool → HermitianMat (KeepSpace B M T N d_reg) ℂ := j0HSgn B hT S β₁
  have hH0_eq : keepPulseH B S (N := N) j0 (keepBetaRaw T (u0 1) j0.castSucc) = H_sgn false := by
    refine Subtype.ext ?_
    change (keepPulseH B S (N := N) j0 (keepBetaRaw T (u0 1) j0.castSucc)).mat = (j0HSgn B hT S β₁ false).mat
    have hβ0 : keepBetaRaw T (u0 1) j0.castSucc = β₁ := keepBetaRaw_zero T (u0 1)
    rw [hβ0, keepPulseH_mat]
    dsimp [j0HSgn, j0]
    simp
  have hH_block_decomp := fun b t => j0_block_decomp hT hN S s φ β₁ b t
  have hparity_eq := fun t => j0_parity_eq (N := N) hT S s φ β₁ t
  -- Now apply `keep_step_ineq_start` on `ι = Fintype.card (Bool × (Fin M → Fin (N + 1)))`
  let e_idx : Fin (Fintype.card (Bool × (Fin M → Fin (N + 1)))) ≃ Bool × (Fin M → Fin (N + 1)) :=
    (Fintype.equivFin (Bool × (Fin M → Fin (N + 1)))).symm
  let p_idx : Fin (Fintype.card (Bool × (Fin M → Fin (N + 1)))) → ℝ :=
    fun a => pZ (e_idx a).2 / 2
  let C_br : Fin (Fintype.card (Bool × (Fin M → Fin (N + 1)))) → Fin M → HermitianMat (Fin B → d_reg) ℂ :=
    fun a i => (((if (e_idx a).1 then -1 else 1) * lamZ ((e_idx a).2 i) / (2 * β₁) : ℝ)) • 1
  have hp_idx_nn : ∀ a, 0 ≤ p_idx a := fun a => div_nonneg (hpZ_nn _) (by norm_num)
  have hp_idx_sum : ∑ a, p_idx a = 1 := by
    dsimp [p_idx]
    rw [Equiv.sum_comp e_idx (fun q : Bool × (Fin M → Fin (N + 1)) => pZ q.2 / 2),
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [← Finset.sum_div, hpZ_sum]; norm_num
  have hsym : ∃ σ : Equiv.Perm (Fin (Fintype.card (Bool × (Fin M → Fin (N + 1))))),
      (∀ a, p_idx (σ a) = p_idx a) ∧
      ∀ a, (∑ i : Fin M, ((C_br (σ a) i).mat * (A_d i).mat + (A_d i).mat * (C_br (σ a) i).mat)) =
        -(∑ i : Fin M, ((C_br a i).mat * (A_d i).mat + (A_d i).mat * (C_br a i).mat)) := by
    let flip : Equiv.Perm (Bool × (Fin M → Fin (N + 1))) :=
      { toFun := fun q => (!q.1, q.2)
        invFun := fun q => (!q.1, q.2)
        left_inv := fun ⟨b, c⟩ => by cases b <;> rfl
        right_inv := fun ⟨b, c⟩ => by cases b <;> rfl }
    refine ⟨e_idx.trans (flip.trans e_idx.symm), fun a => by simp [p_idx, flip], fun a => ?_⟩
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [C_br, flip]
    simp only [Equiv.apply_symm_apply, HermitianMat.mat_smul, HermitianMat.mat_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    cases (e_idx a).1 <;> (ext x y; simp [Complex.real_smul]; ring)
  have hC_comm : ∀ (a : Fin (Fintype.card (Bool × (Fin M → Fin (N + 1))))) (i : Fin M),
      let H_a : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ :=
        ((β₁ ^ 2 : ℝ) : ℂ) • ∑ j : Fin M, ((C_br a j).mat * (A_d j).mat + (A_d j).mat * (C_br a j).mat - (D_d j).mat)
      (C_br a i).mat * H_a = H_a * (C_br a i).mat := by
    intro a i H_a
    dsimp [C_br]; simp [HermitianMat.mat_smul, HermitianMat.mat_one]
  have hstart := keep_step_ineq_start p_idx hp_idx_nn hp_idx_sum A_d D_d C_br hβ₁_ne hθ0 hθ1
    hsym hC_comm (fun i => (batchAvgA_bounds hBpos S hS i).2.2.2.2) (MState.pure φ) s
  -- Identify `H_br a = H_branch (e_idx a).1 (e_idx a).2`
  let G_br : Fin (Fintype.card (Bool × (Fin M → Fin (N + 1)))) → HermitianMat (Fin B → d_reg) ℂ := fun a =>
    ⟨((β₁ : ℝ) : ℂ) • ∑ i : Fin M, ((C_br a i).mat * (A_d i).mat + (A_d i).mat * (C_br a i).mat), by
      rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_sum, Complex.star_def, Complex.conj_ofReal]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        (C_br a i).H.eq, (A_d i).H.eq, add_comm]⟩
  have hG_eq : ∀ a,
      (G_br a).mat =
      (((if (e_idx a).1 then -1 else 1 : ℝ) : ℂ)) • ∑ i : Fin M, ((lamZ ((e_idx a).2 i) : ℝ) : ℂ) • (A_d i).mat := by
    intro a
    change ((β₁ : ℝ) : ℂ) • ∑ i : Fin M, ((C_br a i).mat * (A_d i).mat + (A_d i).mat * (C_br a i).mat) = _
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [C_br]
    rw [HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, ← two_smul ℂ, smul_smul, smul_smul]
    have hsc_r : β₁ * (2 * ((if (e_idx a).1 then (-1 : ℝ) else 1) * lamZ ((e_idx a).2 i) / (2 * β₁))) =
        (if (e_idx a).1 then (-1 : ℝ) else 1) * lamZ ((e_idx a).2 i) := by
      have h2β : (2 : ℝ) * β₁ ≠ 0 := mul_ne_zero (by norm_num) hβ₁_ne
      calc β₁ * (2 * ((if (e_idx a).1 then (-1 : ℝ) else 1) * lamZ ((e_idx a).2 i) / (2 * β₁)))
          = (2 * β₁) * (((if (e_idx a).1 then (-1 : ℝ) else 1) * lamZ ((e_idx a).2 i)) / (2 * β₁)) := by ring
        _ = (if (e_idx a).1 then (-1 : ℝ) else 1) * lamZ ((e_idx a).2 i) := mul_div_cancel₀ _ h2β
    have hsc : (β₁ : ℂ) * (2 * (((if (e_idx a).1 then (-1 : ℝ) else 1) * lamZ ((e_idx a).2 i) / (2 * β₁) : ℝ) : ℂ)) =
        (((if (e_idx a).1 then (-1 : ℝ) else 1 : ℝ) : ℂ)) * (lamZ ((e_idx a).2 i) : ℂ) := by
      exact_mod_cast hsc_r
    ext x y
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc, mul_assoc (β₁ : ℂ) 2, hsc]
  have hHbr_eq : ∀ a,
      (β₁ • G_br a + (β₁ ^ 2) • (-∑ i : Fin M, D_d i)) = H_branch (e_idx a).1 (e_idx a).2 := by
    intro a
    refine Subtype.ext ?_
    change (β₁ • G_br a + (β₁ ^ 2) • (-∑ i : Fin M, D_d i)).mat = (H_branch (e_idx a).1 (e_idx a).2).mat
    rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_neg,
      HermitianMat.mat_finset_sum, hG_eq a]
    change (β₁ : ℝ) • ((((if (e_idx a).1 then -1 else 1 : ℝ) : ℂ)) •
        ∑ i : Fin M, ((lamZ ((e_idx a).2 i) : ℝ) : ℂ) • (A_d i).mat) +
        (β₁ ^ 2 : ℝ) • (-∑ i : Fin M, (D_d i).mat) =
      ((β₁ : ℝ) : ℂ) • ∑ i : Fin M, ((((if (e_idx a).1 then -1 else 1 : ℝ) * j0LamZ N ((e_idx a).2 i) : ℝ) : ℂ) •
        (batchAvgA B S i).mat) -
      ((β₁ ^ 2 : ℝ) : ℂ) • ∑ i : Fin M, (batchAvgD B S i).mat
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.sum_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum, Complex.ofReal_mul]
    rw [sub_eq_add_neg]; congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      change (β₁ : ℂ) * (((if (e_idx a).1 then (-1 : ℝ) else 1 : ℝ) : ℂ) * ((lamZ ((e_idx a).2 i) : ℂ) * (A_d i).mat x y)) =
        (β₁ : ℂ) * (((if (e_idx a).1 then (-1 : ℝ) else 1 : ℝ) : ℂ) * (lamZ ((e_idx a).2 i) : ℂ) * (A_d i).mat x y)
      ring
    · rw [mul_neg, Finset.mul_sum]
  have hEG2_eq : (∑ a, (p_idx a : ℂ) • ((G_br a) ^ 2).mat) =
      (4096 : ℂ) • ∑ i : Fin M, ((A_d i).mat * (A_d i).mat) := by
    have hterm : ∀ a, (p_idx a : ℂ) • ((G_br a) ^ 2).mat =
        ((pZ (e_idx a).2 / 2 : ℝ) : ℂ) •
          ∑ i : Fin M, ∑ j : Fin M, (((lamZ ((e_idx a).2 i) * lamZ ((e_idx a).2 j) : ℝ) : ℂ) •
            ((A_d i).mat * (A_d j).mat)) := by
      intro a
      rw [HermitianMat.mat_pow, sq, hG_eq a, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      have hsgn2 : (((if (e_idx a).1 then -1 else 1 : ℝ) : ℂ)) * (((if (e_idx a).1 then -1 else 1 : ℝ) : ℂ)) = 1 := by
        cases (e_idx a).1 <;> norm_num
      rw [mul_assoc, hsgn2, mul_one, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
    simp_rw [hterm]
    rw [Equiv.sum_comp e_idx (fun q : Bool × (Fin M → Fin (N + 1)) =>
      ((pZ q.2 / 2 : ℝ) : ℂ) • ∑ i : Fin M, ∑ j : Fin M,
        (((lamZ (q.2 i) * lamZ (q.2 j) : ℝ) : ℂ) • ((A_d i).mat * (A_d j).mat))),
      Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    have h2 : ∀ c : Fin M → Fin (N + 1),
        ((pZ c / 2 : ℝ) : ℂ) • (∑ i : Fin M, ∑ j : Fin M, (((lamZ (c i) * lamZ (c j) : ℝ) : ℂ) • ((A_d i).mat * (A_d j).mat))) +
        ((pZ c / 2 : ℝ) : ℂ) • (∑ i : Fin M, ∑ j : Fin M, (((lamZ (c i) * lamZ (c j) : ℝ) : ℂ) • ((A_d i).mat * (A_d j).mat))) =
        ((pZ c : ℝ) : ℂ) • ∑ i : Fin M, ∑ j : Fin M, (((lamZ (c i) * lamZ (c j) : ℝ) : ℂ) • ((A_d i).mat * (A_d j).mat)) := by
      intro c; rw [← add_smul]; congr 1; push_cast; ring
    simp_rw [h2, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin M,
        (∑ c : Fin M → Fin (N + 1), ∑ j : Fin M,
          ((pZ c : ℂ) * ((lamZ (c i) * lamZ (c j) : ℝ) : ℂ)) • ((A_d i).mat * (A_d j).mat)) =
        (4096 : ℂ) • ((A_d i).mat * (A_d i).mat) := by
      intro i
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · rw [← Finset.sum_smul]
        congr 1
        have hre : ∑ c : Fin M → Fin (N + 1), pZ c * (lamZ (c i) * lamZ (c i)) = 4096 := by
          have hfac : ∀ c : Fin M → Fin (N + 1),
              pZ c * (lamZ (c i) * lamZ (c i)) = ∏ k : Fin M, (if k = i then q (c k) * (lamZ (c k)) ^ 2 else q (c k)) := by
            intro c
            dsimp [pZ, j0Prob]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
            have hrest : ∏ k ∈ Finset.univ.erase i, (if k = i then q (c k) * (lamZ (c k)) ^ 2 else q (c k)) =
                ∏ k ∈ Finset.univ.erase i, q (c k) :=
              Finset.prod_congr rfl fun k hk => ite_eq_right (Finset.mem_erase.mp hk).1
            rw [hrest]; ring
          simp_rw [hfac]
          rw [← Fintype.prod_sum (fun k a => if k = i then q a * lamZ a ^ 2 else q a)]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          rw [show (∑ a : Fin (N + 1), if i = i then q a * lamZ a ^ 2 else q a) = 4096 by
            simp only [↓reduceIte]; exact hq_sq]
          have h1 : ∏ k ∈ Finset.univ.erase i, ∑ a : Fin (N + 1), (if k = i then q a * lamZ a ^ 2 else q a) = 1 :=
            Finset.prod_eq_one fun k hk => by simp only [ite_eq_right (Finset.mem_erase.mp hk).1]; exact hq_sum
          rw [h1, mul_one]
        have hcast : ∑ c : Fin M → Fin (N + 1), (pZ c : ℂ) * ((lamZ (c i) * lamZ (c i) : ℝ) : ℂ) =
            ((∑ c : Fin M → Fin (N + 1), pZ c * (lamZ (c i) * lamZ (c i)) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, hre]; norm_num
      · intro j _ hji
        rw [← Finset.sum_smul]
        have h0 : ∑ c : Fin M → Fin (N + 1), pZ c * (lamZ (c i) * lamZ (c j)) = 0 := by
          have hfac : ∀ c : Fin M → Fin (N + 1),
              pZ c * (lamZ (c i) * lamZ (c j)) =
                ∏ k : Fin M, (if k = i ∨ k = j then q (c k) * lamZ (c k) else q (c k)) := by
            intro c
            dsimp [pZ, j0Prob]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left (Or.inl rfl)]
            have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
            rw [← Finset.mul_prod_erase _ _ hj_mem, ← Finset.mul_prod_erase _ _ hj_mem,
              ite_eq_left (Or.inr rfl)]
            have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
                (if k = i ∨ k = j then q (c k) * lamZ (c k) else q (c k)) =
                ∏ k ∈ (Finset.univ.erase i).erase j, q (c k) :=
              Finset.prod_congr rfl fun k hk => by
                have hkj := (Finset.mem_erase.mp hk).1
                have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                simp [hki, hkj]
            rw [hrest]; ring
          simp_rw [hfac]
          rw [← Fintype.prod_sum (fun k a => if k = i ∨ k = j then q a * lamZ a else q a)]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [true_or, ↓reduceIte]; exact hq_mean)
        have hcast : ∑ c : Fin M → Fin (N + 1), (pZ c : ℂ) * ((lamZ (c i) * lamZ (c j) : ℝ) : ℂ) =
            ((∑ c : Fin M → Fin (N + 1), pZ c * (lamZ (c i) * lamZ (c j)) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, h0]; simp
      · simp
    simp_rw [hinner]
  have hnorm_EG2 : ‖∑ a, (p_idx a : ℂ) • ((G_br a) ^ 2).mat‖ ≤ 4096 * (M : ℝ) := by
    rw [hEG2_eq, norm_smul, show ‖(4096 : ℂ)‖ = (4096 : ℝ) by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ‖∑ i : Fin M, (A_d i).mat * (A_d i).mat‖
        ≤ ∑ i : Fin M, ‖(A_d i).mat * (A_d i).mat‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            have hA1 := l2_opNorm_le_one_of_zero_le_le_one (A_d i)
              (batchAvgA_bounds hBpos S hS i).1 (batchAvgA_bounds hBpos S hS i).2.1
            exact (Matrix.l2_opNorm_mul _ _).trans (by nlinarith [norm_nonneg (A_d i).mat])
      _ = (M : ℝ) := by simp
  have ⟨hnorm_F, hnorm_Qs⟩ := j0_norm_F_Qs hB S hS hs
  -- Connect LHS and RHS of `hstart` to our `∫ x in 0..1, keepLossPure` / `keepDispPure`
  have hlhs_L : (∫ x in (0 : ℝ)..1, keepLossPure B S (N := N) b_star s φ (u0 x) 1 hT) =
      ∑ a, p_idx a * ∫ x in (0 : ℝ)..1,
        registerLoss (H_branch (e_idx a).1 (e_idx a).2) A_d D_d (MState.pure φ) (x ^ 2)
          (runningAvg (fun r i => heis (H_branch (e_idx a).1 (e_idx a).2) r (A_d i).mat) (x ^ 2)) := by
    have hpt : ∀ x : ℝ, keepLossPure B S (N := N) b_star s φ (u0 x) 1 hT =
        ∑ a, p_idx a * registerLoss (H_branch (e_idx a).1 (e_idx a).2) A_d D_d (MState.pure φ) (x ^ 2)
          (runningAvg (fun r i => heis (H_branch (e_idx a).1 (e_idx a).2) r (A_d i).mat) (x ^ 2)) := by
      intro x
      have hact0 : keepActive T b_star (u0 x) j0 := keepActive_zero T b_star (u0 x) hT
      have hsucc := keepLossPure_succ_active S (N := N) b_star s φ (u0 x) j0 hact0
      have hH_eq : keepPulseH B S (N := N) j0 (keepBetaRaw T (u0 x) j0.castSucc) = H_sgn false := by
        rw [show keepBetaRaw T (u0 x) j0.castSucc = β₁ from keepBetaRaw_zero T (u0 x),
          ← show keepBetaRaw T (u0 1) j0.castSucc = β₁ from keepBetaRaw_zero T (u0 1), hH0_eq]
      have hket0 : keepStateKet S (N := N) b_star φ (u0 x) 0 (Nat.zero_le T) =
          ketTensor φ (keepCounterKet0 T M N) :=
        ket_eq_of_vec_eq (by simp [keepStateKet, keepPrefixUnitary])
      have hu0x : u0 x j0 = x := by simp [u0, j0]
      change keepLossPure B S (N := N) b_star s φ (u0 x) (j0.val + 1) j0.isLt = _
      rw [hsucc, hH_eq, hu0x, hket0]
      have havg : registerLoss (H_sgn false) (fun i => liftDataHerm (A_d i)) (fun i => liftDataHerm (D_d i))
          (MState.pure (ketTensor φ (keepCounterKet0 T M N))) (x ^ 2)
          (runningAvg (fun r i => heis (H_sgn false) r (liftData (A_d i).mat)) (x ^ 2)) =
          (registerLoss (H_sgn false) (fun i => liftDataHerm (A_d i)) (fun i => liftDataHerm (D_d i))
            (MState.pure (ketTensor φ (keepCounterKet0 T M N))) (x ^ 2)
            (runningAvg (fun r i => heis (H_sgn false) r (liftData (A_d i).mat)) (x ^ 2)) +
          registerLoss (H_sgn true) (fun i => liftDataHerm (A_d i)) (fun i => liftDataHerm (D_d i))
            (MState.pure (ketTensor φ (keepCounterKet0 T M N))) (x ^ 2)
            (runningAvg (fun r i => heis (H_sgn true) r (liftData (A_d i).mat)) (x ^ 2))) / 2 := by
        rw [(hparity_eq (x ^ 2)).1]; ring
      rw [havg, (hH_block_decomp false (x ^ 2)).1, (hH_block_decomp true (x ^ 2)).1]
      rw [Equiv.sum_comp e_idx (fun q : Bool × (Fin M → Fin (N + 1)) =>
        (pZ q.2 / 2) * registerLoss (H_branch q.1 q.2) A_d D_d (MState.pure φ) (x ^ 2)
          (runningAvg (fun r i => heis (H_branch q.1 q.2) r (A_d i).mat) (x ^ 2))),
        Fintype.sum_prod_type, Fintype.sum_bool]
      have hdiv : ∀ b : Bool,
          (∑ c : Fin M → Fin (N + 1), (pZ c / 2) *
            registerLoss (H_branch b c) A_d D_d (MState.pure φ) (x ^ 2)
              (runningAvg (fun r i => heis (H_branch b c) r (A_d i).mat) (x ^ 2))) =
          (∑ c : Fin M → Fin (N + 1), pZ c *
            registerLoss (H_branch b c) A_d D_d (MState.pure φ) (x ^ 2)
              (runningAvg (fun r i => heis (H_branch b c) r (A_d i).mat) (x ^ 2))) / 2 := by
        intro b; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [hdiv true, hdiv false]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun a _ => intervalIntegral.integral_const_mul _ _
    · intro a _
      have hcont : Continuous (fun x : ℝ =>
          registerLoss (H_branch (e_idx a).1 (e_idx a).2) A_d D_d (MState.pure φ) (x ^ 2)
            (runningAvg (fun r i => heis (H_branch (e_idx a).1 (e_idx a).2) r (A_d i).mat) (x ^ 2))) := by
        unfold registerLoss registerJ opNormSq opInner
        have hch : ∀ X, Continuous (fun x : ℝ => heis (H_branch (e_idx a).1 (e_idx a).2) (x ^ 2) X) :=
          fun X => (continuous_heis _ X).comp (continuous_id.pow 2)
        have hcr : ∀ i, Continuous (fun x : ℝ =>
            runningAvg (fun r i' => heis (H_branch (e_idx a).1 (e_idx a).2) r (A_d i').mat) (x ^ 2) i) := by
          intro i
          refine continuous_pi fun p => continuous_pi fun q => ?_
          exact (continuous_avgScalar ((continuous_apply q).comp ((continuous_apply p).comp
            (continuous_heis _ _)))).comp (continuous_id.pow 2)
        refine Continuous.add (continuous_finsetSum _ fun i _ => Complex.continuous_re.comp ?_)
          (continuous_finsetSum _ fun i _ => Complex.continuous_re.comp ?_)
        · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
          exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
            continuous_const.mul (((continuous_apply p).comp ((continuous_apply q).comp (hch _))).sub
              (continuous_finsetSum _ fun r _ =>
                ((continuous_apply r).comp ((continuous_apply q).comp (hch _))).mul
                  ((continuous_apply p).comp ((continuous_apply r).comp (hch _)))))
        · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
          have hcd : Continuous (fun x : ℝ => heis (H_branch (e_idx a).1 (e_idx a).2) (x ^ 2) (A_d i).mat -
              runningAvg (fun r i' => heis (H_branch (e_idx a).1 (e_idx a).2) r (A_d i').mat) (x ^ 2) i) :=
            (hch _).sub (hcr i)
          exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
            (continuous_finsetSum _ fun r _ => continuous_const.mul (Complex.continuous_conj.comp
              ((continuous_apply r).comp ((continuous_apply q).comp hcd)))).mul
              ((continuous_apply p).comp ((continuous_apply q).comp hcd))
      exact (continuous_const.mul hcont).intervalIntegrable 0 1
  have hlhs_D : (∫ x in (0 : ℝ)..1, keepDispPure B S (N := N) b_star s φ (u0 x) j0) =
      ∑ a, p_idx a * ∫ x in (0 : ℝ)..1,
        opNormSq (MState.pure φ)
          (fun i => runningAvg (fun r i' => heis (H_branch (e_idx a).1 (e_idx a).2) r (A_d i').mat) (x ^ 2) i -
            (s i : ℂ) • 1) := by
    have hpt : ∀ x : ℝ, keepDispPure B S (N := N) b_star s φ (u0 x) j0 =
        ∑ a, p_idx a * opNormSq (MState.pure φ)
          (fun i => runningAvg (fun r i' => heis (H_branch (e_idx a).1 (e_idx a).2) r (A_d i').mat) (x ^ 2) i -
            (s i : ℂ) • 1) := by
      intro x
      have hact0 : keepActive T b_star (u0 x) j0 := keepActive_zero T b_star (u0 x) hT
      have hH_eq : keepPulseH B S (N := N) j0 (keepBetaRaw T (u0 x) j0.castSucc) = H_sgn false := by
        rw [show keepBetaRaw T (u0 x) j0.castSucc = β₁ from keepBetaRaw_zero T (u0 x),
          ← show keepBetaRaw T (u0 1) j0.castSucc = β₁ from keepBetaRaw_zero T (u0 1), hH0_eq]
      have hket0 : keepStateKet S (N := N) b_star φ (u0 x) 0 (Nat.zero_le T) =
          ketTensor φ (keepCounterKet0 T M N) :=
        ket_eq_of_vec_eq (by simp [keepStateKet, keepPrefixUnitary])
      have hu0x : u0 x j0 = x := by simp [u0, j0]
      unfold keepDispPure
      rw [ite_eq_left hact0]
      change opNormSq (MState.pure (keepStateKet S b_star φ (u0 x) 0 (Nat.zero_le T)))
        (fun i => runningAvg (fun r i' => heis (keepPulseH B S j0 (keepBetaRaw T (u0 x) j0.castSucc)) r
          (liftData (A_d i').mat)) ((u0 x j0) ^ 2) i - (s i : ℂ) • 1) = _
      rw [hket0, hH_eq, hu0x]
      have havg : opNormSq (MState.pure (ketTensor φ (keepCounterKet0 T M N)))
          (fun i => runningAvg (fun r i' => heis (H_sgn false) r (liftData (A_d i').mat)) (x ^ 2) i - (s i : ℂ) • 1) =
          (opNormSq (MState.pure (ketTensor φ (keepCounterKet0 T M N)))
            (fun i => runningAvg (fun r i' => heis (H_sgn false) r (liftData (A_d i').mat)) (x ^ 2) i - (s i : ℂ) • 1) +
          opNormSq (MState.pure (ketTensor φ (keepCounterKet0 T M N)))
            (fun i => runningAvg (fun r i' => heis (H_sgn true) r (liftData (A_d i').mat)) (x ^ 2) i - (s i : ℂ) • 1)) / 2 := by
        rw [(hparity_eq (x ^ 2)).2]; ring
      rw [havg, (hH_block_decomp false (x ^ 2)).2, (hH_block_decomp true (x ^ 2)).2]
      rw [Equiv.sum_comp e_idx (fun q : Bool × (Fin M → Fin (N + 1)) =>
        (pZ q.2 / 2) * opNormSq (MState.pure φ)
          (fun i => runningAvg (fun r i' => heis (H_branch q.1 q.2) r (A_d i').mat) (x ^ 2) i - (s i : ℂ) • 1)),
        Fintype.sum_prod_type, Fintype.sum_bool]
      have hdiv : ∀ b : Bool,
          (∑ c : Fin M → Fin (N + 1), (pZ c / 2) * opNormSq (MState.pure φ)
            (fun i => runningAvg (fun r i' => heis (H_branch b c) r (A_d i').mat) (x ^ 2) i - (s i : ℂ) • 1)) =
          (∑ c : Fin M → Fin (N + 1), pZ c * opNormSq (MState.pure φ)
            (fun i => runningAvg (fun r i' => heis (H_branch b c) r (A_d i').mat) (x ^ 2) i - (s i : ℂ) • 1)) / 2 := by
        intro b; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [hdiv true, hdiv false]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun a _ => intervalIntegral.integral_const_mul _ _
    · intro a _
      have hcont : Continuous (fun x : ℝ => opNormSq (MState.pure φ)
          (fun i => runningAvg (fun r i' => heis (H_branch (e_idx a).1 (e_idx a).2) r (A_d i').mat) (x ^ 2) i -
            (s i : ℂ) • 1)) := by
        unfold opNormSq opInner
        refine continuous_finsetSum _ fun i _ => Complex.continuous_re.comp ?_
        have hcr : Continuous (fun x : ℝ =>
            runningAvg (fun r i' => heis (H_branch (e_idx a).1 (e_idx a).2) r (A_d i').mat) (x ^ 2) i -
              (s i : ℂ) • 1) :=
          (continuous_pi fun p => continuous_pi fun q =>
            (continuous_avgScalar ((continuous_apply q).comp ((continuous_apply p).comp
              (continuous_heis _ _)))).comp (continuous_id.pow 2)).sub continuous_const
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
        exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
          (continuous_finsetSum _ fun r _ => continuous_const.mul (Complex.continuous_conj.comp
            ((continuous_apply r).comp ((continuous_apply q).comp hcr)))).mul
            ((continuous_apply p).comp ((continuous_apply q).comp hcr))
      exact (continuous_const.mul hcont).intervalIntegrable 0 1
  have hrhs_L0 : (MState.pure φ).exp_val
      (∑ i : Fin M, (D_d i - (2 * s i) • A_d i + (s i ^ 2) • (1 : HermitianMat (Fin B → d_reg) ℂ))) =
      keepLossPure B S (N := N) b_star s φ (u0 1) 0 (Nat.zero_le T) := by
    have hket0 : keepStateKet S (N := N) b_star φ (u0 1) 0 (Nat.zero_le T) =
        ketTensor φ (keepCounterKet0 T M N) :=
      ket_eq_of_vec_eq (by simp [keepStateKet, keepPrefixUnitary])
    unfold keepLossPure opNormSq opInner
    dsimp only
    rw [hket0, mstate_pure_ketTensor]
    change ((MState.pure φ).m * (∑ i : Fin M, (D_d i - (2 * s i) • A_d i + (s i ^ 2) • 1)).mat).trace.re = _
    rw [HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have htr1 : (MState.pure (keepCounterKet0 T M N)).m.trace = 1 := by
      have hc : (starRingEnd ℂ) (MState.pure (keepCounterKet0 T M N)).m.trace =
          (MState.pure (keepCounterKet0 T M N)).m.trace := by
        rw [← Complex.star_def, ← Matrix.trace_conjTranspose,
          show (MState.pure (keepCounterKet0 T M N)).mᴴ = (MState.pure (keepCounterKet0 T M N)).m from
            (MState.pure (keepCounterKet0 T M N)).M.H.eq]
      exact Complex.ext (by simp) (by rw [Complex.one_im]; exact Complex.conj_eq_iff_im.mp hc)
    have h1 : (((MState.pure φ ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m *
        (liftData (D_d i).mat - liftData (A_d i).mat * liftData (A_d i).mat)).trace.re) =
        ((MState.pure φ).m * ((D_d i).mat - (A_d i).mat * (A_d i).mat)).trace.re := by
      rw [liftData_mul]
      have hsubD : liftData (M := M) (T := T) (N := N) (D_d i).mat -
          liftData ((A_d i).mat * (A_d i).mat) =
          Matrix.kroneckerMap (· * ·) ((D_d i).mat - (A_d i).mat * (A_d i).mat) 1 := by
        ext p q; simp [liftData, Matrix.kroneckerMap_apply, sub_mul]
      have hkron : (MState.pure φ ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m *
          (liftData (D_d i).mat - liftData ((A_d i).mat * (A_d i).mat)) =
          Matrix.kroneckerMap (· * ·) ((MState.pure φ).m * ((D_d i).mat - (A_d i).mat * (A_d i).mat))
            (MState.pure (keepCounterKet0 T M N)).m := by
        rw [hsubD]
        change Matrix.kroneckerMap (· * ·) (MState.pure φ).m (MState.pure (keepCounterKet0 T M N)).m *
          Matrix.kroneckerMap (· * ·) ((D_d i).mat - (A_d i).mat * (A_d i).mat) 1 = _
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [hkron, Matrix.trace_kronecker, htr1, mul_one]
    have h2 : (((MState.pure φ ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m *
        ((liftData (A_d i).mat - (s i : ℂ) • 1)ᴴ * (liftData (A_d i).mat - (s i : ℂ) • 1))).trace.re) =
        ((MState.pure φ).m * (((A_d i).mat - (s i : ℂ) • 1) * ((A_d i).mat - (s i : ℂ) • 1))).trace.re := by
      have hsub : liftData (M := M) (T := T) (N := N) (A_d i).mat - (s i : ℂ) • (1 : Matrix _ _ ℂ) =
          liftData ((A_d i).mat - (s i : ℂ) • 1) := by
        ext ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
        simp only [liftData, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
        by_cases hx : x₁ = x₂ <;> by_cases hc : c₁ = c₂ <;> simp [hx, hc]
      rw [hsub, liftData_conjTranspose, Matrix.conjTranspose_sub, (A_d i).H, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, liftData_mul]
      have hkron : (MState.pure φ ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m *
          liftData (((A_d i).mat - (s i : ℂ) • 1) * ((A_d i).mat - (s i : ℂ) • 1)) =
          Matrix.kroneckerMap (· * ·) ((MState.pure φ).m * (((A_d i).mat - (s i : ℂ) • 1) * ((A_d i).mat - (s i : ℂ) • 1)))
            (MState.pure (keepCounterKet0 T M N)).m := by
        change Matrix.kroneckerMap (· * ·) (MState.pure φ).m (MState.pure (keepCounterKet0 T M N)).m *
          Matrix.kroneckerMap (· * ·) (((A_d i).mat - (s i : ℂ) • 1) * ((A_d i).mat - (s i : ℂ) • 1)) 1 = _
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [hkron, Matrix.trace_kronecker, htr1, mul_one]
    change ((MState.pure φ).m * (D_d i - (2 * s i) • A_d i + (s i ^ 2) • 1).mat).trace.re =
      ((MState.pure φ ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m *
        (liftData (D_d i).mat - liftData (A_d i).mat * liftData (A_d i).mat)).trace.re +
      ((MState.pure φ ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m *
        (liftData (A_d i).mat - (s i : ℂ) • 1)ᴴ * (liftData (A_d i).mat - (s i : ℂ) • 1)).trace.re
    rw [h1, Matrix.mul_assoc, h2, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add]
    congr 2; congr 1
    rw [HermitianMat.mat_add, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_smul,
      HermitianMat.mat_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    ext a b; simp [Complex.real_smul]; ring
  have hβ₁_sq : β₁ ^ 2 = (1 / 256 : ℝ) ^ T := by
    dsimp [β₁]; rw [← pow_mul, mul_comm T 2, pow_mul]; norm_num
  have herr_le : 2 * β₁ ^ 2 *
      (‖∑ a, (p_idx a : ℂ) • ((G_br a) ^ 2).mat‖ +
       ‖(-∑ i : Fin M, D_d i).mat‖) *
      ‖(∑ i : Fin M, (D_d i - (2 * s i) • A_d i + (s i ^ 2) • (1 : HermitianMat (Fin B → d_reg) ℂ))).mat‖ ≤
      4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * (1 / 256 : ℝ) ^ T := by
    rw [hβ₁_sq]
    have h1 : ‖∑ a, (p_idx a : ℂ) • ((G_br a) ^ 2).mat‖ +
        ‖(-∑ i : Fin M, D_d i).mat‖ ≤ (1 + 4096 : ℝ) * (M : ℝ) := by linarith [hnorm_EG2, hnorm_F]
    have hnn1 : 0 ≤ ‖(∑ i : Fin M, (D_d i - (2 * s i) • A_d i + (s i ^ 2) • (1 : HermitianMat (Fin B → d_reg) ℂ))).mat‖ :=
      norm_nonneg _
    have hnn2 : 0 ≤ (1 / 256 : ℝ) ^ T := by positivity
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    calc 2 * (1 / 256 : ℝ) ^ T *
          (‖∑ a, (p_idx a : ℂ) • ((G_br a) ^ 2).mat‖ + ‖(-∑ i : Fin M, D_d i).mat‖) *
          ‖(∑ i : Fin M, (D_d i - (2 * s i) • A_d i + (s i ^ 2) • (1 : HermitianMat (Fin B → d_reg) ℂ))).mat‖
        ≤ 2 * (1 / 256 : ℝ) ^ T * ((1 + 4096 : ℝ) * (M : ℝ)) * (M : ℝ) := by
          refine mul_le_mul ?_ hnorm_Qs hnn1 (by positivity)
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * (1 / 256 : ℝ) ^ T := by
          have : 2 * (1 / 256 : ℝ) ^ T * ((1 + 4096 : ℝ) * (M : ℝ)) * (M : ℝ) =
              2 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * (1 / 256 : ℝ) ^ T := by ring
          rw [this]
          nlinarith [sq_nonneg (M : ℝ), hnn2]
  have hHbr_fun : (fun a => β₁ • G_br a + (β₁ ^ 2) • (-∑ i : Fin M, D_d i)) =
      fun a => H_branch (e_idx a).1 (e_idx a).2 := funext hHbr_eq
  have hstart' :
      θ * (∑ a, p_idx a * ∫ u in (0 : ℝ)..1,
        registerLoss (H_branch (e_idx a).1 (e_idx a).2) A_d D_d (MState.pure φ) (u ^ 2)
          (runningAvg (fun t i => heis (H_branch (e_idx a).1 (e_idx a).2) t (A_d i).mat) (u ^ 2))) +
      (1 / 2 : ℝ) * (∑ a, p_idx a * ∫ u in (0 : ℝ)..1,
        opNormSq (MState.pure φ) (fun i =>
          runningAvg (fun t i => heis (H_branch (e_idx a).1 (e_idx a).2) t (A_d i).mat) (u ^ 2) i - (s i : ℂ) • 1)) ≤
      (MState.pure φ).exp_val (∑ i : Fin M, (D_d i - (2 * s i) • A_d i + (s i ^ 2) • 1)) +
        2 * β₁ ^ 2 * (‖∑ a, (p_idx a : ℂ) • ((G_br a) ^ 2).mat‖ + ‖(-∑ i : Fin M, D_d i).mat‖) *
          ‖(∑ i : Fin M, (D_d i - (2 * s i) • A_d i + (s i ^ 2) • (1 : HermitianMat (Fin B → d_reg) ℂ))).mat‖ := by
    change θ * (∑ a, p_idx a * ∫ u in (0 : ℝ)..1,
        registerLoss ((fun a => β₁ • G_br a + (β₁ ^ 2) • (-∑ i : Fin M, D_d i)) a) A_d D_d (MState.pure φ) (u ^ 2)
          (runningAvg (fun t i => heis ((fun a => β₁ • G_br a + (β₁ ^ 2) • (-∑ i : Fin M, D_d i)) a) t (A_d i).mat) (u ^ 2))) +
      (1 / 2 : ℝ) * (∑ a, p_idx a * ∫ u in (0 : ℝ)..1,
        opNormSq (MState.pure φ) (fun i =>
          runningAvg (fun t i => heis ((fun a => β₁ • G_br a + (β₁ ^ 2) • (-∑ i : Fin M, D_d i)) a) t (A_d i).mat) (u ^ 2) i - (s i : ℂ) • 1)) ≤
      (MState.pure φ).exp_val (∑ i : Fin M, (D_d i - (2 * s i) • A_d i + (s i ^ 2) • 1)) +
        2 * β₁ ^ 2 * (‖∑ a, (p_idx a : ℂ) • ((G_br a) ^ 2).mat‖ + ‖(-∑ i : Fin M, D_d i).mat‖) *
          ‖(∑ i : Fin M, (D_d i - (2 * s i) • A_d i + (s i ^ 2) • (1 : HermitianMat (Fin B → d_reg) ℂ))).mat‖ at hstart
    rwa [hHbr_fun] at hstart
  rw [hlhs_L, hlhs_D, ← hrhs_L0]
  linarith [hstart', herr_le]

open scoped Matrix.Norms.L2Operator in
/-- **Feedback-step (`j ≥ 1`) inequality on the concrete retained-batch protocol**
    via `keep_step_ineq`, `keepYOp_calY_rel`, `heis_keepPulse_regOp_comm_diff`, and
    `keepPulse_piA_tail` (`app_keep.tex:86–123`). -/
lemma keep_step_jpos_bound {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (hB : 2 ≤ B) (hM : 1 ≤ M) (hT : 1 ≤ T)
    (S : Fin M → HermitianMat d_reg ℂ) (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 1)
    {b_star : ℝ} (hb : 1 ≤ b_star) (s : Fin M → ℝ)
    (hN_rb : (64 : ℝ) * 4096 * b_star ^ 2 ≤ (N : ℝ)) (hN_T : 16 * T ≤ N)
    (φ : Ket (Fin B → d_reg))
    (j : Fin T) (hj : 0 < j.val)
    {w : Fin j.val → ℝ} (hw : ∀ a, w a ∈ Ioc (0 : ℝ) 1) :
    let θ : ℝ := 1 - 2 * (4096 : ℝ) / ((B : ℝ) - 1)
    let ext : ℝ → Fin T → ℝ := fun x k =>
      if h1 : k.val < j.val then w ⟨k.val, h1⟩ else if k = j then x else 1
    θ * (∫ x in (0 : ℝ)..1, keepLossPure B S (N := N) b_star s φ (ext x) (j.val + 1) j.isLt) +
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, keepDispPure B S (N := N) b_star s φ (ext x) j) ≤
      keepLossPure B S (N := N) b_star s φ (ext 1) j.val j.isLt.le +
        4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * (1 / 256 : ℝ) ^ T := by
  intro θ ext
  have hBpos : 0 < B := by omega
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    have hB1 : (0 : ℝ) < (B : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      linarith
    have : (0 : ℝ) ≤ 2 * (4096 : ℝ) / ((B : ℝ) - 1) := by positivity
    linarith
  have hext_pre : ∀ x y (a : Fin T), a.val < j.val → ext x a = ext y a := fun x y a ha => by
    simp only [ext, dite_eq_left ha]
  have hact_eq : ∀ x, keepActive T b_star (ext x) j ↔ keepActive T b_star (ext 1) j := fun x =>
    keepActive_dep (hext_pre x 1)
  have hL_pre_eq : ∀ x, keepLossPure B S (N := N) b_star s φ (ext x) j.val j.isLt.le =
      keepLossPure B S (N := N) b_star s φ (ext 1) j.val j.isLt.le := by
    intro x
    have hU := keepPrefixUnitary_dep B S (N := N) b_star j.val j.isLt.le (hext_pre x 1)
    have hY : keepYOp B S (N := N) b_star s (ext x) j.val j.isLt.le =
        keepYOp B S (N := N) b_star s (ext 1) j.val j.isLt.le :=
      funext (keepYOp_dep B S (N := N) b_star s j.val j.isLt.le (hext_pre x 1))
    have hket : keepStateKet S (N := N) b_star φ (ext x) j.val j.isLt.le =
        keepStateKet S (N := N) b_star φ (ext 1) j.val j.isLt.le :=
      ket_eq_of_vec_eq (by simp [keepStateKet, hU])
    unfold keepLossPure; rw [hket, hY]
  by_cases hact : keepActive T b_star (ext 1) j
  · -- Active case: apply `keep_step_ineq` directly!
    have hact_x : ∀ x, keepActive T b_star (ext x) j := fun x => (hact_eq x).mpr hact
    have hβ_const : ∀ x, keepBetaRaw T (ext x) j.castSucc = keepBetaRaw T (ext 1) j.castSucc := fun x =>
      keepBetaRaw_dep fun a ha => hext_pre x 1 a (by simp only [Fin.val_castSucc] at ha; omega)
    let β_j : ℝ := keepBetaRaw T (ext 1) j.castSucc
    have hext1_Ioc : ∀ a : Fin T, ext 1 a ∈ Ioc (0 : ℝ) 1 := by
      intro a; dsimp [ext]; split_ifs with h1
      · exact hw ⟨a.val, h1⟩
      · exact ⟨zero_lt_one, le_rfl⟩
      · exact ⟨zero_lt_one, le_rfl⟩
    have hβ_pos : 0 < β_j := keepBetaRaw_pos (fun a => (hext1_Ioc a).1) _
    let H_j := keepPulseH B S (N := N) j β_j
    let j_prev : Fin T := ⟨j.val - 1, by omega⟩
    let ψ_j := keepStateKet S (N := N) b_star φ (ext 1) j.val j.isLt.le
    let y_j := keepYOp B S (N := N) b_star s (ext 1) j.val j.isLt.le
    let e_j := keepEOp B S (N := N) b_star (ext 1) j.val j.isLt.le
    let X_reg : Fin B → Fin M → HermitianMat (KeepSpace B M T N d_reg) ℂ :=
      fun k i => liftDataHerm (regHerm k (S i))
    let C_op : Fin M → HermitianMat (KeepSpace B M T N d_reg) ℂ := fun i =>
      ⟨(((2 * β_j)⁻¹ : ℝ) : ℂ) •
        (counterLift j i (counterZ N 4096) + counterLift j_prev i (counterY N 4096)), by
        rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_add, counterLift_conjTranspose,
          counterLift_conjTranspose, (counterZ_hermitian N 4096).eq, (counterY_hermitian N 4096).eq,
          Complex.star_def, Complex.conj_ofReal]⟩
    let P_op : Fin M → HermitianMat (KeepSpace B M T N d_reg) ℂ := fun i =>
      ⟨(((2 * β_j)⁻¹ : ℝ) : ℂ) •
        (counterLift j i (counterY N 4096) - counterLift j_prev i (counterZ N 4096)), by
        rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_sub, counterLift_conjTranspose,
          counterLift_conjTranspose, (counterY_hermitian N 4096).eq, (counterZ_hermitian N 4096).eq,
          Complex.star_def, Complex.conj_ofReal]⟩
    have hC_mat : ∀ i : Fin M, (C_op i).mat = (((2 * β_j)⁻¹ : ℝ) : ℂ) •
        (counterLift j i (counterZ N 4096) + counterLift j_prev i (counterY N 4096)) := fun _ => rfl
    have hP_mat : ∀ i : Fin M, (P_op i).mat = (((2 * β_j)⁻¹ : ℝ) : ℂ) •
        (counterLift j i (counterY N 4096) - counterLift j_prev i (counterZ N 4096)) := fun _ => rfl
    have hA_eq : ∀ i, (((B : ℝ)⁻¹) • ∑ k : Fin B, X_reg k i) = liftDataHerm (batchAvgA B S i) := by
      intro i; refine Subtype.ext ?_
      change (((B : ℝ)⁻¹) • ∑ k : Fin B, X_reg k i).mat = (batchAvgA B S i).mat ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ)
      rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Complex.real_smul]
      have hX : ∀ k : Fin B, (X_reg k i).mat (a₁, a₂) (b₁, b₂) =
          (regHerm k (S i)).mat a₁ b₁ * (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) a₂ b₂ :=
        fun k => Matrix.kroneckerMap_apply _ _ _ _ _
      simp_rw [hX]
      dsimp only [batchAvgA]
      rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
      simp only [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hAmat_all : ∀ i : Fin M, (((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, (X_reg k i).mat =
        liftData (batchAvgA B S i).mat := fun i => by
      have h := congrArg HermitianMat.mat (hA_eq i)
      rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum] at h
      calc (((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, (X_reg k i).mat
          = ((B : ℝ)⁻¹) • ∑ k : Fin B, (X_reg k i).mat := by ext a b; simp [Complex.real_smul]
        _ = (liftDataHerm (M := M) (T := T) (N := N) (batchAvgA B S i)).mat := h
        _ = liftData (batchAvgA B S i).mat := rfl
    have hD_eq : ∀ i, (((B : ℝ)⁻¹) • ∑ k : Fin B, X_reg k i ^ 2) = liftDataHerm (batchAvgD B S i) := by
      intro i; refine Subtype.ext ?_
      change (((B : ℝ)⁻¹) • ∑ k : Fin B, X_reg k i ^ 2).mat =
        (batchAvgD B S i).mat ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ)
      rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
      have hsq : ∀ k : Fin B, (X_reg k i ^ 2).mat = liftData (regHerm k (S i ^ 2)).mat := by
        intro k
        rw [HermitianMat.mat_pow, sq]
        change liftData (regHerm k (S i)).mat * liftData (regHerm k (S i)).mat = liftData (regHerm k (S i ^ 2)).mat
        rw [liftData_mul, regHerm_mat, regHerm_mat, regOp_mul_same, HermitianMat.mat_pow, sq]
      simp_rw [hsq]
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Complex.real_smul]
      have hX : ∀ k : Fin B, liftData (M := M) (T := T) (N := N) (regHerm k (S i ^ 2)).mat (a₁, a₂) (b₁, b₂) =
          (regHerm k (S i ^ 2)).mat a₁ b₁ * (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) a₂ b₂ :=
        fun k => Matrix.kroneckerMap_apply _ _ _ _ _
      simp_rw [hX]
      dsimp only [batchAvgD]
      rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
      simp only [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hPi_herm : ∀ i : Fin M,
        ((counterLift (B := B) (d_reg := d_reg) j i (counterPi N) + counterLift j_prev i (counterPi N)) *
          ((((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, (X_reg k i).mat)).IsHermitian := by
      intro i
      rw [hAmat_all i]
      have hPiH : (counterPi N)ᴴ = counterPi N := by
        ext a b; by_cases h : a = b
        · subst h; simp only [counterPi, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]; split_ifs <;> simp
        · simp [counterPi, Matrix.conjTranspose_apply, h, Ne.symm h]
      show ((_ + _) * _)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, counterLift_conjTranspose,
        counterLift_conjTranspose, hPiH, liftData_conjTranspose, (batchAvgA B S i).H,
        Matrix.mul_add, Matrix.add_mul, counterLift_comm_liftData, counterLift_comm_liftData]
    have hH_form : H_j.mat = ((β_j ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
        ((C_op i).mat * (((B : ℝ)⁻¹) • ∑ k : Fin B, X_reg k i).mat +
          (((B : ℝ)⁻¹) • ∑ k : Fin B, X_reg k i).mat * (C_op i).mat -
          (((B : ℝ)⁻¹) • ∑ k : Fin B, X_reg k i ^ 2).mat) := by
      simp_rw [hA_eq, hD_eq]
      rw [show H_j = keepPulseH B S (N := N) j β_j from rfl, keepPulseH_mat]
      simp only [hj, ↓reduceDIte]
      rw [Finset.sum_sub_distrib, smul_sub]
      congr 1
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcomm : (counterLift (B := B) (d_reg := d_reg) j i (counterZ N 4096) +
          counterLift j_prev i (counterY N 4096)) * liftData (batchAvgA B S i).mat =
          liftData (batchAvgA B S i).mat *
            (counterLift j i (counterZ N 4096) + counterLift j_prev i (counterY N 4096)) := by
        rw [Matrix.add_mul, Matrix.mul_add, counterLift_comm_liftData, counterLift_comm_liftData]
      change ((β_j : ℝ) : ℂ) • ((counterLift j i (counterZ N 4096) + counterLift j_prev i (counterY N 4096)) *
          liftData (batchAvgA B S i).mat) =
        ((β_j ^ 2 : ℝ) : ℂ) • ((((2 * β_j)⁻¹ : ℝ) : ℂ) •
          (counterLift j i (counterZ N 4096) + counterLift j_prev i (counterY N 4096)) * liftData (batchAvgA B S i).mat +
          liftData (batchAvgA B S i).mat * ((((2 * β_j)⁻¹ : ℝ) : ℂ) •
            (counterLift j i (counterZ N 4096) + counterLift j_prev i (counterY N 4096))))
      rw [Matrix.smul_mul, Matrix.mul_smul, ← hcomm, ← two_smul ℂ, smul_smul, smul_smul]
      congr 1
      have hβc : (β_j : ℂ) ≠ 0 := by exact_mod_cast hβ_pos.ne'
      push_cast; field_simp [hβc]
    have hC_comm : ∀ i : Fin M, (C_op i).mat * H_j.mat = H_j.mat * (C_op i).mat := by
      intro i
      have hjj_prev : j ≠ j_prev := by
        intro h; have := congrArg Fin.val h; dsimp [j_prev] at this; omega
      rw [show H_j = keepPulseH B S (N := N) j β_j from rfl, keepPulseH_mat, hC_mat i]
      simp only [hj, ↓reduceDIte]
      rw [Matrix.smul_mul, Matrix.mul_smul]; congr 1
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_sum, Finset.sum_mul, Matrix.mul_sum, Finset.sum_mul]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun i' _ => ?_
        have hcomm_A : (counterLift (B := B) (d_reg := d_reg) j i (counterZ N 4096) +
            counterLift j_prev i (counterY N 4096)) * liftData (batchAvgA B S i').mat =
            liftData (batchAvgA B S i').mat *
              (counterLift j i (counterZ N 4096) + counterLift j_prev i (counterY N 4096)) := by
          rw [Matrix.add_mul, Matrix.mul_add, counterLift_comm_liftData, counterLift_comm_liftData]
        have hcomm_C : (counterLift (B := B) (d_reg := d_reg) j i (counterZ N 4096) +
            counterLift j_prev i (counterY N 4096)) *
            (counterLift j i' (counterZ N 4096) + counterLift j_prev i' (counterY N 4096)) =
            (counterLift j i' (counterZ N 4096) + counterLift j_prev i' (counterY N 4096)) *
            (counterLift j i (counterZ N 4096) + counterLift j_prev i (counterY N 4096)) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
          have h1 : counterLift (B := B) (d_reg := d_reg) j i (counterZ N 4096) *
              counterLift j i' (counterZ N 4096) =
              counterLift j i' (counterZ N 4096) * counterLift j i (counterZ N 4096) := by
            by_cases hii : i = i'
            · subst hii; rfl
            · exact counterLift_comm_diff (fun h => hii (congrArg Prod.snd h)) _ _
          have h2 : counterLift (B := B) (d_reg := d_reg) j i (counterZ N 4096) *
              counterLift j_prev i' (counterY N 4096) =
              counterLift j_prev i' (counterY N 4096) * counterLift j i (counterZ N 4096) :=
            counterLift_comm_diff (fun h => hjj_prev (congrArg Prod.fst h)) _ _
          have h3 : counterLift (B := B) (d_reg := d_reg) j_prev i (counterY N 4096) *
              counterLift j i' (counterZ N 4096) =
              counterLift j i' (counterZ N 4096) * counterLift j_prev i (counterY N 4096) :=
            counterLift_comm_diff (fun h => hjj_prev.symm (congrArg Prod.fst h)) _ _
          have h4 : counterLift (B := B) (d_reg := d_reg) j_prev i (counterY N 4096) *
              counterLift j_prev i' (counterY N 4096) =
              counterLift j_prev i' (counterY N 4096) * counterLift j_prev i (counterY N 4096) := by
            by_cases hii : i = i'
            · subst hii; rfl
            · exact counterLift_comm_diff (fun h => hii (congrArg Prod.snd h)) _ _
          rw [h1, h2, h3, h4]; abel
        rw [← Matrix.mul_assoc, hcomm_C, Matrix.mul_assoc, hcomm_A, ← Matrix.mul_assoc]
      · congr 1; refine Finset.sum_congr rfl fun i' _ => by
          rw [Matrix.add_mul, Matrix.mul_add, counterLift_comm_liftData, counterLift_comm_liftData]
    have hP_comm_A : ∀ i : Fin M,
        (P_op i).mat * ((((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, (X_reg k i).mat) =
          ((((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, (X_reg k i).mat) * (P_op i).mat := by
      intro i
      rw [hAmat_all i, hP_mat i]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
        counterLift_comm_liftData, counterLift_comm_liftData]
    have hP_deriv : ∀ i : Fin M,
        Complex.I • (H_j.mat * (P_op i).mat - (P_op i).mat * H_j.mat) =
          (4096 : ℂ) • ((2 : ℂ) • ((((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, (X_reg k i).mat) -
            (counterLift j i (counterPi N) + counterLift j_prev i (counterPi N)) *
              ((((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, (X_reg k i).mat)) := by
      intro i
      rw [hAmat_all i]
      have hjj_prev : j ≠ j_prev := by
        intro h; have := congrArg Fin.val h; dsimp [j_prev] at this; omega
      have hD_comm : (∑ i' : Fin M, liftData (M := M) (T := T) (N := N) (batchAvgD B S i').mat) * (P_op i).mat =
          (P_op i).mat * ∑ i' : Fin M, liftData (batchAvgD B S i').mat := by
        rw [Finset.sum_mul, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [hP_mat i, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          counterLift_comm_liftData, counterLift_comm_liftData]
      have hcomm_sum :
          (∑ i' : Fin M, (counterLift (B := B) (d_reg := d_reg) j i' (counterZ N 4096) +
            counterLift j_prev i' (counterY N 4096)) * liftData (batchAvgA B S i').mat) *
            (counterLift j i (counterY N 4096) - counterLift j_prev i (counterZ N 4096)) -
          (counterLift j i (counterY N 4096) - counterLift j_prev i (counterZ N 4096)) *
            (∑ i' : Fin M, (counterLift j i' (counterZ N 4096) +
              counterLift j_prev i' (counterY N 4096)) * liftData (batchAvgA B S i').mat) =
          (counterLift j i (counterZ N 4096 * counterY N 4096 - counterY N 4096 * counterZ N 4096) -
           counterLift j_prev i (counterY N 4096 * counterZ N 4096 - counterZ N 4096 * counterY N 4096)) *
            liftData (batchAvgA B S i).mat := by
        rw [Finset.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · have hcomm_A : liftData (batchAvgA B S i).mat *
              (counterLift (B := B) (d_reg := d_reg) j i (counterY N 4096) -
                counterLift j_prev i (counterZ N 4096)) =
              (counterLift j i (counterY N 4096) - counterLift j_prev i (counterZ N 4096)) *
                liftData (batchAvgA B S i).mat := by
            rw [Matrix.mul_sub, Matrix.sub_mul, counterLift_comm_liftData, counterLift_comm_liftData]
          rw [Matrix.mul_assoc, hcomm_A, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul]
          congr 1
          have hZY_diff : counterLift (B := B) (d_reg := d_reg) j i (counterZ N 4096) *
              counterLift j_prev i (counterZ N 4096) =
              counterLift j_prev i (counterZ N 4096) * counterLift j i (counterZ N 4096) :=
            counterLift_comm_diff (fun h => hjj_prev (congrArg Prod.fst h)) _ _
          have hYY_diff : counterLift (B := B) (d_reg := d_reg) j_prev i (counterY N 4096) *
              counterLift j i (counterY N 4096) =
              counterLift j i (counterY N 4096) * counterLift j_prev i (counterY N 4096) :=
            counterLift_comm_diff (fun h => hjj_prev.symm (congrArg Prod.fst h)) _ _
          rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add,
            hZY_diff, hYY_diff]
          have hlift_sub : ∀ (j' : Fin T) (X Y : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ),
              counterLift (B := B) (d_reg := d_reg) j' i (X - Y) =
                counterLift j' i X - counterLift j' i Y := fun j' X Y => by
            rw [show X - Y = X + (-1 : ℂ) • Y from by ext a b; simp [sub_eq_add_neg]]
            simp only [counterLift, siteOp_add, siteOp_smul, liftCnt, Matrix.kronecker_add, Matrix.kronecker_smul]
            ext a b; simp [sub_eq_add_neg]
          rw [hlift_sub, hlift_sub, ← counterLift_mul_same, ← counterLift_mul_same,
            ← counterLift_mul_same, ← counterLift_mul_same]
          abel
        · intro i' _ hi'
          have hne1 : (j, i') ≠ (j, i) := fun h => hi' (congrArg Prod.snd h)
          have hne2 : (j, i') ≠ (j_prev, i) := fun h => hi' (congrArg Prod.snd h)
          have hne3 : (j_prev, i') ≠ (j, i) := fun h => hi' (congrArg Prod.snd h)
          have hne4 : (j_prev, i') ≠ (j_prev, i) := fun h => hi' (congrArg Prod.snd h)
          have hcomm_A : liftData (batchAvgA B S i').mat *
              (counterLift (B := B) (d_reg := d_reg) j i (counterY N 4096) -
                counterLift j_prev i (counterZ N 4096)) =
              (counterLift j i (counterY N 4096) - counterLift j_prev i (counterZ N 4096)) *
                liftData (batchAvgA B S i').mat := by
            rw [Matrix.mul_sub, Matrix.sub_mul, counterLift_comm_liftData, counterLift_comm_liftData]
          have hcomm_C : (counterLift (B := B) (d_reg := d_reg) j i' (counterZ N 4096) +
              counterLift j_prev i' (counterY N 4096)) *
              (counterLift j i (counterY N 4096) - counterLift j_prev i (counterZ N 4096)) =
              (counterLift j i (counterY N 4096) - counterLift j_prev i (counterZ N 4096)) *
              (counterLift j i' (counterZ N 4096) + counterLift j_prev i' (counterY N 4096)) := by
            rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add,
              counterLift_comm_diff hne1, counterLift_comm_diff hne2,
              counterLift_comm_diff hne3, counterLift_comm_diff hne4]
            abel
          rw [Matrix.mul_assoc, hcomm_A, ← Matrix.mul_assoc, hcomm_C, Matrix.mul_assoc, sub_self]
        · simp
      have hH_sub : H_j.mat * (P_op i).mat - (P_op i).mat * H_j.mat =
          (((2 : ℝ)⁻¹ : ℝ) : ℂ) •
            ((counterLift j i (counterZ N 4096 * counterY N 4096 - counterY N 4096 * counterZ N 4096) -
              counterLift j_prev i (counterY N 4096 * counterZ N 4096 - counterZ N 4096 * counterY N 4096)) *
              liftData (batchAvgA B S i).mat) := by
        rw [show H_j = keepPulseH B S (N := N) j β_j from rfl, keepPulseH_mat]
        simp only [hj, ↓reduceDIte]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul, hD_comm]
        have halg : ∀ X Y Z : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ, (X - Z) - (Y - Z) = X - Y :=
          fun X Y Z => by abel
        rw [halg, ← smul_sub, hP_mat i]
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hcomm_sum, smul_smul]
        congr 1
        have hβc : (β_j : ℂ) ≠ 0 := by exact_mod_cast hβ_pos.ne'
        push_cast; field_simp [hβc]
      have hc1 := counter_commutator N (r := 4096) (by norm_num)
      have hc2 : counterZ N 4096 * counterY N 4096 - counterY N 4096 * counterZ N 4096 =
          (-2 * Complex.I * (4096 : ℂ)) • (1 - counterPi N) := by
        ext a b; have h := congrFun (congrFun hc1 a) b
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_ofNat] at h ⊢
        linear_combination -h
      have hlift_1sub : ∀ j' : Fin T,
          counterLift (B := B) (d_reg := d_reg) j' i ((1 : Matrix (Fin (N + 1)) _ ℂ) - counterPi N) =
            1 - counterLift j' i (counterPi N) := fun j' => by
        rw [show (1 : Matrix (Fin (N + 1)) _ ℂ) - counterPi N = 1 + (-1 : ℂ) • counterPi N from by
          ext a b; simp [sub_eq_add_neg]]
        simp only [counterLift, siteOp_add, siteOp_smul, siteOp_one, liftCnt,
          Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.one_kronecker_one]
        ext a b; simp [sub_eq_add_neg]
      rw [hH_sub, hc1, hc2]
      have hsc_lift : ∀ (j' : Fin T) (c : ℂ) (X : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ),
          counterLift (B := B) (d_reg := d_reg) j' i (c • X) = c • counterLift j' i X := fun j' c X => by
        simp only [counterLift, siteOp_smul, liftCnt, Matrix.kronecker_smul]
      rw [hsc_lift, hsc_lift, hlift_1sub j, hlift_1sub j_prev]
      have hcoef1 : Complex.I * (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (-2 * Complex.I * (4096 : ℂ)) = (4096 : ℂ) := by
        push_cast; have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq; linear_combination -4096 * hI2
      have hcoef2 : Complex.I * (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (-(2 * Complex.I * ((4096 : ℝ) : ℂ))) = (4096 : ℂ) := by
        push_cast; have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq; linear_combination -4096 * hI2
      have hlin : Complex.I • ((((2 : ℝ)⁻¹ : ℝ) : ℂ) •
          ((((-2 * Complex.I * (4096 : ℂ)) • ((1 : Matrix (KeepSpace B M T N d_reg) _ ℂ) -
              counterLift j i (counterPi N))) -
            ((2 * Complex.I * ((4096 : ℝ) : ℂ)) • ((1 : Matrix (KeepSpace B M T N d_reg) _ ℂ) -
              counterLift j_prev i (counterPi N)))) *
            liftData (batchAvgA B S i).mat)) =
          (4096 : ℂ) • (((2 : ℂ) • (1 : Matrix (KeepSpace B M T N d_reg) _ ℂ) -
            (counterLift j i (counterPi N) + counterLift j_prev i (counterPi N))) *
            liftData (batchAvgA B S i).mat) := by
        rw [smul_smul, ← Matrix.smul_mul, ← Matrix.smul_mul]
        congr 1
        rw [smul_sub, smul_smul, smul_smul, hcoef1,
          show Complex.I * (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (2 * Complex.I * ((4096 : ℝ) : ℂ)) = -(4096 : ℂ) by
            linear_combination -hcoef2]
        ext a b
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hlin, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    -- Vector identity `(C_i - y_j i - e_j i) ψ_j = i P_i ψ_j` from `keepYOp_calY_rel` at `j_prev`
    have hact_prev : keepActive T b_star (ext 1) j_prev := keepActive_mono (by dsimp [j_prev]; omega) hact
    have hrel_prev := keepYOp_calY_rel hBpos hT S hS hb s hN_rb hN_T φ hext1_Ioc j_prev hact_prev
    have hj_prev_succ : j_prev.val + 1 = j.val := by dsimp [j_prev]; omega
    have hβ_prev_succ : keepBetaRaw T (ext 1) j_prev.succ = β_j := by
      congr 1; exact Fin.ext hj_prev_succ
    have hket_prev_eq : keepStateKet S (N := N) b_star φ (ext 1) (j_prev.val + 1) j_prev.isLt = ψ_j := by
      have hkeq : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ ≤ T) (h₂ : k₂ ≤ T), k₁ = k₂ →
          keepStateKet S (N := N) b_star φ (ext 1) k₁ h₁ = keepStateKet S (N := N) b_star φ (ext 1) k₂ h₂ :=
        fun k₁ k₂ h₁ h₂ h => by subst h; rfl
      exact hkeq _ _ _ _ hj_prev_succ
    have hy_prev_eq : keepYOp B S (N := N) b_star s (ext 1) (j_prev.val + 1) j_prev.isLt = y_j := by
      have hyeq : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ ≤ T) (h₂ : k₂ ≤ T), k₁ = k₂ →
          keepYOp B S (N := N) b_star s (ext 1) k₁ h₁ = keepYOp B S (N := N) b_star s (ext 1) k₂ h₂ :=
        fun k₁ k₂ h₁ h₂ h => by subst h; rfl
      exact hyeq _ _ _ _ hj_prev_succ
    have he_prev_eq : keepEOp B S (N := N) b_star (ext 1) (j_prev.val + 1) j_prev.isLt = e_j := by
      have heeq : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ ≤ T) (h₂ : k₂ ≤ T), k₁ = k₂ →
          keepEOp B S (N := N) b_star (ext 1) k₁ h₁ = keepEOp B S (N := N) b_star (ext 1) k₂ h₂ :=
        fun k₁ k₂ h₁ h₂ h => by subst h; rfl
      exact heeq _ _ _ _ hj_prev_succ
    have hcalY_j0 : ∀ i : Fin M,
        counterLift (B := B) (d_reg := d_reg) j i (counterCalY N 4096) *ᵥ ψ_j.vec = 0 := by
      intro i
      change counterLift j i (counterCalY N 4096) *ᵥ (keepPrefixUnitary B S b_star (ext 1) j.val j.isLt.le *ᵥ _) = 0
      rw [Matrix.mulVec_mulVec, ← keepPrefixUnitary_comm_future B S b_star (ext 1) j.isLt.le le_rfl i _,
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
                rw [Finset.sum_eq_single (0 : Fin (N + 1))] at hv
                · simpa [c0] using hv
                · intro m _ hm; simp [hm]
                · simp
              rw [hcal0, zero_mul]
            · rw [ite_eq_right hrest, zero_mul]
          · intro c' _ hc'
            dsimp only [ketTensor, keepCounterKet0]
            by_cases h0 : ∀ p : Fin T × Fin M, (c' p).val = 0
            · exfalso; exact hc' (funext fun p => Fin.ext (h0 p))
            · rw [ite_eq_right h0, mul_zero, mul_zero]
          · simp
        · intro x' _ hx'; exact Finset.sum_eq_zero fun c' _ => by simp [Ne.symm hx']
        · simp
      rw [h0, Matrix.mulVec_zero]
    have hvec_rel : ∀ i : Fin M, ((C_op i).mat - y_j i - e_j i) *ᵥ ψ_j.vec = Complex.I • ((P_op i).mat *ᵥ ψ_j.vec) := by
      intro i
      have h1 := hrel_prev.1 i
      rw [hβ_prev_succ, hket_prev_eq, hy_prev_eq, he_prev_eq] at h1
      have hcal_prev : counterLift (B := B) (d_reg := d_reg) j_prev i
          ((Complex.I / (β_j : ℂ)) • counterAnn N 4096) =
          (((2 * β_j)⁻¹ : ℝ) : ℂ) •
            (counterLift j_prev i (counterY N 4096) + Complex.I • counterLift j_prev i (counterZ N 4096)) := by
        have hcomb : counterLift (B := B) (d_reg := d_reg) j_prev i (counterY N 4096) +
            Complex.I • counterLift j_prev i (counterZ N 4096) =
            counterLift j_prev i ((2 * Complex.I) • counterAnn N 4096) := by
          rw [← counterCalY_eq]
          simp [counterLift, counterCalY, siteOp_add, siteOp_smul, liftCnt, Matrix.kronecker_add, Matrix.kronecker_smul]
        rw [hcomb]
        simp only [counterLift, siteOp_smul, liftCnt, Matrix.kronecker_smul, smul_smul]
        congr 1
        have hβc : (β_j : ℂ) ≠ 0 := by exact_mod_cast hβ_pos.ne'
        push_cast; field_simp [hβc]
      have halg : (C_op i).mat - Complex.I • (P_op i).mat =
          (((2 * β_j)⁻¹ : ℝ) : ℂ) •
            (counterLift j_prev i (counterY N 4096) + Complex.I • counterLift j_prev i (counterZ N 4096)) +
          ((-Complex.I * (((2 * β_j)⁻¹ : ℝ) : ℂ)) • counterLift j i (counterCalY N 4096)) := by
        rw [hC_mat i, hP_mat i]
        have hcal_j : counterLift (B := B) (d_reg := d_reg) j i (counterCalY N 4096) =
            counterLift j i (counterY N 4096) + Complex.I • counterLift j i (counterZ N 4096) := by
          simp [counterLift, counterCalY, siteOp_add, siteOp_smul, liftCnt, Matrix.kronecker_add, Matrix.kronecker_smul]
        rw [hcal_j]
        ext a b
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination (((2 * β_j)⁻¹ : ℝ) : ℂ) * counterLift (B := B) (d_reg := d_reg) j i (counterZ N 4096) a b * hI2
      have hdiff_v : ((C_op i).mat - Complex.I • (P_op i).mat) *ᵥ ψ_j.vec = (y_j i + e_j i) *ᵥ ψ_j.vec := by
        rw [halg, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hcalY_j0 i, smul_zero, add_zero,
          ← Matrix.smul_mulVec, ← hcal_prev, h1]
      ext p
      have hp := congrFun hdiff_v p
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
      linear_combination hp
    have hA_norm : ∀ (i : Fin M) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
        ‖WithLp.toLp 2 (heis H_j r ((((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, (X_reg k i).mat) *ᵥ ψ_j.vec)‖ ≤ 1 := by
      intro i r _
      rw [hAmat_all i]
      have hU1 := unitaryEvol_unitary H_j r
      have hU2 : (unitaryEvol H_j r)ᴴ ∈ Matrix.unitaryGroup _ ℂ := by
        rw [unitaryEvol_conjTranspose]; exact unitaryEvol_unitary H_j (-r)
      have hrew : WithLp.toLp 2 (heis H_j r (liftData (batchAvgA B S i).mat) *ᵥ ψ_j.vec) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H_j r)ᴴ
            (WithLp.toLp 2 (liftData (batchAvgA B S i).mat *ᵥ
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H_j r) (WithLp.toLp 2 ψ_j.vec)).ofLp)) := by
        ext p; unfold heis
        simp only [Matrix.ofLp_toEuclideanCLM]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hrew, norm_toEuclideanCLM_unitary hU2]
      have hAi1 := l2_opNorm_le_one_of_zero_le_le_one (batchAvgA B S i)
        (batchAvgA_bounds hBpos S hS i).1 (batchAvgA_bounds hBpos S hS i).2.1
      have hψ1 : ‖WithLp.toLp 2 ψ_j.vec‖ = 1 := by
        have hsq : ‖WithLp.toLp 2 ψ_j.vec‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; exact ψ_j.normalized'
        nlinarith [norm_nonneg (WithLp.toLp 2 ψ_j.vec)]
      calc ‖WithLp.toLp 2 (liftData (batchAvgA B S i).mat *ᵥ
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H_j r) (WithLp.toLp 2 ψ_j.vec)).ofLp)‖
          ≤ ‖(batchAvgA B S i).mat‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H_j r) (WithLp.toLp 2 ψ_j.vec)‖ :=
            norm_liftData_mulVec_le _ _
        _ = ‖(batchAvgA B S i).mat‖ * 1 := by rw [norm_toEuclideanCLM_unitary hU1, hψ1]
        _ ≤ 1 := by linarith
    have he_norm : ∀ i : Fin M, ‖WithLp.toLp 2 (e_j i *ᵥ ψ_j.vec)‖ ≤ (1 / 256 : ℝ) ^ T := by
      intro i; have h2 := hrel_prev.2 i; rwa [hket_prev_eq, he_prev_eq] at h2
    have hPi_norm : ∀ (i : Fin M) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
        ‖WithLp.toLp 2 (heis H_j r ((counterLift j i (counterPi N) + counterLift j_prev i (counterPi N)) *
          ((((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin B, (X_reg k i).mat)) *ᵥ ψ_j.vec)‖ ≤ 2 * (1 / 256 : ℝ) ^ T := by
      intro i r hr
      rw [hAmat_all i, Matrix.add_mul]
      have hadd : WithLp.toLp 2 (heis H_j r (counterLift j i (counterPi N) * liftData (batchAvgA B S i).mat +
            counterLift j_prev i (counterPi N) * liftData (batchAvgA B S i).mat) *ᵥ ψ_j.vec) =
          WithLp.toLp 2 (heis H_j r (counterLift j i (counterPi N) * liftData (batchAvgA B S i).mat) *ᵥ ψ_j.vec) +
          WithLp.toLp 2 (heis H_j r (counterLift j_prev i (counterPi N) * liftData (batchAvgA B S i).mat) *ᵥ ψ_j.vec) := by
        unfold heis
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec]; rfl
      rw [hadd]
      have ht1 := keepPulse_piA_tail hBpos hT S hS hb hN_rb hN_T φ hext1_Ioc j j i (Or.inl rfl) hact hr.1 hr.2
      have ht2 := keepPulse_piA_tail hBpos hT S hS hb hN_rb hN_T φ hext1_Ioc j j_prev i (Or.inr hj_prev_succ) hact hr.1 hr.2
      exact (norm_add_le _ _).trans (by linarith)
    have hstep := keep_step_ineq hB H_j X_reg C_op P_op
      (fun i => counterLift j i (counterPi N)) (fun i => counterLift j_prev i (counterPi N))
      y_j e_j (by norm_num : (0 : ℝ) ≤ 4096) hβ_pos.ne' (by positivity) ψ_j
      hPi_herm hH_form hC_comm hP_comm_A hP_deriv
      (fun i => keepYOp_hermitian B S b_star s (ext 1) j.val j.isLt.le i)
      (fun i => keepEOp_hermitian B S b_star (ext 1) j.val j.isLt.le i)
      hvec_rel
      (fun i k l u1 t1 hkl => heis_keepPulse_regOp_comm_diff S j β_j i hkl u1 t1)
      hA_norm he_norm hPi_norm
    -- Rewrite integrands using `keepLossPure_succ_active` and `keepDispPure`
    have hint_L : (∫ x in (0 : ℝ)..1, keepLossPure B S (N := N) b_star s φ (ext x) (j.val + 1) j.isLt) =
        ∫ x in (0 : ℝ)..1, registerLoss H_j (fun i => ((B : ℝ)⁻¹) • ∑ k : Fin B, X_reg k i)
          (fun i => ((B : ℝ)⁻¹) • ∑ k : Fin B, X_reg k i ^ 2) (MState.pure ψ_j) (x ^ 2)
          (runningAvg (fun r i => heis H_j r (((B : ℝ)⁻¹) • ∑ k : Fin B, X_reg k i).mat) (x ^ 2)) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [keepLossPure_succ_active S (N := N) b_star s φ (ext x) j (hact_x x)]
      have hket_x : keepStateKet S (N := N) b_star φ (ext x) j.val j.isLt.le = ψ_j :=
        ket_eq_of_vec_eq (by simp [ψ_j, keepStateKet, keepPrefixUnitary_dep B S b_star j.val j.isLt.le (hext_pre x 1)])
      have hext_j : ext x j = x := by simp [ext]
      simp_rw [hA_eq, hD_eq, hβ_const x, hket_x, hext_j]; rfl
    have hint_D : (∫ x in (0 : ℝ)..1, keepDispPure B S (N := N) b_star s φ (ext x) j) =
        ∫ x in (0 : ℝ)..1, opNormSq (MState.pure ψ_j)
          (fun i => runningAvg (fun r i' => heis H_j r (((B : ℝ)⁻¹) • ∑ k : Fin B, X_reg k i').mat) (x ^ 2) i - y_j i) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      unfold keepDispPure
      rw [ite_eq_left (hact_x x)]
      have hket_x : keepStateKet S (N := N) b_star φ (ext x) j.val j.isLt.le = ψ_j :=
        ket_eq_of_vec_eq (by simp [ψ_j, keepStateKet, keepPrefixUnitary_dep B S b_star j.val j.isLt.le (hext_pre x 1)])
      have hY_x : keepYOp B S (N := N) b_star s (ext x) j.val j.isLt.le = y_j :=
        funext (keepYOp_dep B S (N := N) b_star s j.val j.isLt.le (hext_pre x 1))
      have hext_j : ext x j = x := by simp [ext]
      simp_rw [hA_eq, hβ_const x, hket_x, hY_x, hext_j]; rfl
    have hrhs_L : registerLoss H_j (fun i => ((B : ℝ)⁻¹) • ∑ k : Fin B, X_reg k i)
        (fun i => ((B : ℝ)⁻¹) • ∑ k : Fin B, X_reg k i ^ 2) (MState.pure ψ_j) 0 y_j =
        keepLossPure B S (N := N) b_star s φ (ext 1) j.val j.isLt.le := by
      simp_rw [hA_eq, hD_eq]
      exact (keepLossPure_eq_registerLoss S b_star s φ (ext 1) j.val j.isLt.le H_j).symm
    have hM_le_M2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      nlinarith
    have herr_le : 4 * (1 + 4096 : ℝ) * (M : ℝ) * (1 / 256 : ℝ) ^ T ≤
        4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * (1 / 256 : ℝ) ^ T := by
      have hnn : 0 ≤ 4 * (1 + 4096 : ℝ) * (1 / 256 : ℝ) ^ T := by positivity
      nlinarith
    dsimp only at hstep
    dsimp only [θ]
    rw [hint_L, hint_D, ← hrhs_L]
    linarith only [hstep, herr_le]
  · -- Frozen case: `keepLossPure` is constant and `keepDispPure = 0`!
    have hnact_x : ∀ x, ¬ keepActive T b_star (ext x) j := fun x hx => hact ((hact_eq x).mp hx)
    have hL_const : ∀ x, keepLossPure B S (N := N) b_star s φ (ext x) (j.val + 1) j.isLt =
        keepLossPure B S (N := N) b_star s φ (ext 1) j.val j.isLt.le := fun x => by
      rw [keepLossPure_succ_inactive S b_star s φ (ext x) j (hnact_x x), hL_pre_eq x]
    have hD_zero : ∀ x, keepDispPure B S (N := N) b_star s φ (ext x) j = 0 := fun x => by
      unfold keepDispPure; rw [ite_eq_right (hnact_x x)]
    simp_rw [hL_const, hD_zero, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul, mul_zero, add_zero]
    have hL_nn : 0 ≤ keepLossPure B S (N := N) b_star s φ (ext 1) j.val j.isLt.le := by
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
          exact (HermitianMat.le_iff.mp (batchAvgA_bounds hBpos S hS i).2.2.2.2).kronecker Matrix.PosSemidef.one
        have h0 := MState.exp_val_nonneg (MState.pure (keepStateKet S (N := N) b_star φ (ext 1) j.val j.isLt.le))
          (sub_nonneg.mpr hle)
        change 0 ≤ ((MState.pure (keepStateKet S (N := N) b_star φ (ext 1) j.val j.isLt.le)).m *
          (liftDataHerm (M := M) (T := T) (N := N) (batchAvgD B S i) -
            (liftDataHerm (M := M) (T := T) (N := N) (batchAvgA B S i)) ^ 2).mat).trace.re at h0
        rw [HermitianMat.mat_sub, HermitianMat.mat_pow, sq] at h0
        exact h0
      · unfold opNormSq opInner
        refine Finset.sum_nonneg fun i _ => ?_
        have hpsd := Matrix.posSemidef_conjTranspose_mul_self
          ((liftDataHerm (batchAvgA B S i)).mat - keepYOp B S (N := N) b_star s (ext 1) j.val j.isLt.le i)
        let Hi : HermitianMat (KeepSpace B M T N d_reg) ℂ := ⟨_, hpsd.isHermitian⟩
        have h0 := MState.exp_val_nonneg (MState.pure (keepStateKet S (N := N) b_star φ (ext 1) j.val j.isLt.le))
          (HermitianMat.zero_le_iff.mpr hpsd : (0 : HermitianMat _ ℂ) ≤ Hi)
        change 0 ≤ ((MState.pure (keepStateKet S (N := N) b_star φ (ext 1) j.val j.isLt.le)).m * Hi.mat).trace.re at h0
        rw [Matrix.mul_assoc]
        exact h0
    have herr_nn : 0 ≤ 4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * (1 / 256 : ℝ) ^ T := by positivity
    have hmul_le : θ * keepLossPure B S (N := N) b_star s φ (ext 1) j.val j.isLt.le ≤
        1 * keepLossPure B S (N := N) b_star s φ (ext 1) j.val j.isLt.le :=
      mul_le_mul_of_nonneg_right hθ1 hL_nn
    linarith only [hmul_le, herr_nn]

/-- **Pointwise readout risk bound on `(0, 1]^T`** combining `count_readout_sq_error_lifted`,
    `clip01_sq_le`, `keepYOp_calY_rel`, Cauchy-Schwarz telescoping on `y_T - y_0`,
    and `beta_neg_quarter_moment` (`app_keep.tex:185–208`). -/
lemma keepCondRiskPure_pointwise_le {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (hB : 0 < B) (hT : 1 ≤ T) (S : Fin M → HermitianMat d_reg ℂ)
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 1)
    {b_star shift : ℝ} (hb : 1 ≤ b_star) (hsh0 : 0 ≤ shift) (hsh1 : shift ≤ 1)
    {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hN_rb : (64 : ℝ) * 4096 * b_star ^ 2 ≤ (N : ℝ)) (hN_T : 16 * T ≤ N)
    (φ : Ket (Fin B → d_reg)) {u : Fin T → ℝ} (hu : ∀ j, u j ∈ Ioc (0 : ℝ) 1) :
    keepCondRiskPure B S (N := N) s b_star shift φ u ≤
      2 * ((T : ℝ) * ∑ j : Fin T, keepDispPure B S (N := N) b_star s φ u j) +
        2 * (M : ℝ) * ((1 / 256 : ℝ) ^ T) ^ 2 +
        (Real.sqrt 4096 / b_star) * (∑ i : Fin M, s i) +
        (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (betaFinal T u) ^ (-(1 / 4 : ℝ)) := by
  have hdisp_nn : ∀ j : Fin T, 0 ≤ keepDispPure B S (N := N) b_star s φ u j := by
    intro j; unfold keepDispPure; split_ifs
    · unfold opNormSq opInner
      refine Finset.sum_nonneg fun i _ => ?_
      have hpsd := Matrix.posSemidef_conjTranspose_mul_self
        (runningAvg (fun r i' => heis (keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)) r
          (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i - keepYOp B S (N := N) b_star s u j.val j.isLt.le i)
      let Hi : HermitianMat (KeepSpace B M T N d_reg) ℂ := ⟨_, hpsd.isHermitian⟩
      have h0 := MState.exp_val_nonneg (MState.pure (keepStateKet S (N := N) b_star φ u j.val j.isLt.le))
        (HermitianMat.zero_le_iff.mpr hpsd : (0 : HermitianMat _ ℂ) ≤ Hi)
      change 0 ≤ ((MState.pure (keepStateKet S (N := N) b_star φ u j.val j.isLt.le)).m * Hi.mat).trace.re at h0
      rw [Matrix.mul_assoc]
      exact h0
    · exact le_rfl
  have hsum_s_nn : 0 ≤ ∑ i : Fin M, s i := Finset.sum_nonneg fun i _ => (hs i).1
  have hbeta_tail_nn : 0 ≤ (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (betaFinal T u) ^ (-(1 / 4 : ℝ)) := by
    have hbf : 0 ≤ betaFinal T u := by
      unfold betaFinal; exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg M) (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg hbf _)
  unfold keepCondRiskPure
  cases hc : keepCrossing T b_star u with
  | none =>
    have hnone := keepCrossing_eq_none_iff.mp hc
    let j_last : Fin T := ⟨T - 1, by omega⟩
    have hlt_bstar : betaFinal T u < b_star := by
      rw [← keepBetaRaw_last T u]
      have heq : j_last.succ = Fin.last T := Fin.ext (by dsimp [j_last]; omega)
      rw [← heq]; exact hnone j_last
    have hmarkov := (beta_neg_quarter_moment T).2 (by linarith : 0 < b_star) u (fun j => (hu j).1)
    rw [ite_eq_left hlt_bstar] at hmarkov
    have hsum_le_M : ∑ i : Fin M, (0 - (s i - shift)) ^ 2 ≤ (M : ℝ) := by
      calc ∑ i : Fin M, (0 - (s i - shift)) ^ 2
          ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ => by nlinarith [(hs i).1, (hs i).2]
        _ = (M : ℝ) := by simp
    have hM_le_tail : (M : ℝ) ≤ (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (betaFinal T u) ^ (-(1 / 4 : ℝ)) := by
      calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
        _ ≤ (M : ℝ) * (b_star ^ (1 / 4 : ℝ) * (betaFinal T u) ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hmarkov (Nat.cast_nonneg M)
        _ = _ := by ring
    have hnn1 : 0 ≤ 2 * ((T : ℝ) * ∑ j : Fin T, keepDispPure B S (N := N) b_star s φ u j) :=
      mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg T) (Finset.sum_nonneg fun j _ => hdisp_nn j))
    have hnn2 : 0 ≤ 2 * (M : ℝ) * ((1 / 256 : ℝ) ^ T) ^ 2 := by positivity
    have hnn3 : 0 ≤ (Real.sqrt 4096 / b_star) * ∑ i : Fin M, s i :=
      mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by linarith)) hsum_s_nn
    linarith
  | some j_star =>
    have ⟨hact_star, hge_star⟩ := keepCrossing_eq_some_iff.mp hc
    let β_c : ℝ := keepBetaRaw T u j_star.succ
    have hβc_pos : 0 < β_c := lt_of_lt_of_le (by linarith) hge_star
    let ψ_T := keepStateKet S (N := N) b_star φ u T le_rfl
    let ψ_star := keepStateKet S (N := N) b_star φ u (j_star.val + 1) j_star.isLt
    have hψ_freeze : ψ_T = ψ_star :=
      ket_eq_of_vec_eq (by simp [ψ_T, ψ_star, keepStateKet, keepPrefixUnitary_freeze B S b_star u hc T le_rfl j_star.isLt])
    have hψ_norm : ‖WithLp.toLp 2 ψ_star.vec‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 ψ_star.vec‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; exact ψ_star.normalized'
      nlinarith [norm_nonneg (WithLp.toLp 2 ψ_star.vec)]
    -- Step 1: Born probabilities of `keepCountPOVM j_star` on `|ψ_star⟩` give exact `counterAbsZ` squared error
    have hclip_le : (∑ m : Fin M → Fin (N + 1),
        ((keepCountPOVM (B := B) (d_reg := d_reg) j_star).measure (MState.pure ψ_T) m : ℝ) *
          ∑ i : Fin M, (keepEstVal β_c m shift i - (s i - shift)) ^ 2) ≤
        ∑ i : Fin M, ‖WithLp.toLp 2 ((counterLift (B := B) (d_reg := d_reg) j_star i
          (counterAbsZ N 4096 β_c).mat - (s i : ℂ) • 1) *ᵥ ψ_star.vec)‖ ^ 2 := by
      rw [hψ_freeze]
      have hclip_m : ∀ m : Fin M → Fin (N + 1), ∀ i : Fin M,
          (keepEstVal β_c m shift i - (s i - shift)) ^ 2 ≤
            (Real.sqrt (4096 * ((m i).val : ℝ)) / β_c - s i) ^ 2 := by
        intro m i
        have hrew : keepEstVal β_c m shift i - (s i - shift) =
            clip01 (Real.sqrt (4096 * ((m i).val : ℝ)) / β_c) - s i := by dsimp [keepEstVal]; ring
        rw [hrew]
        exact clip01_sq_le (hs i).1 (hs i).2 _
      have hprob_eq : ∀ m : Fin M → Fin (N + 1),
          ((keepCountPOVM (B := B) (d_reg := d_reg) j_star).measure (MState.pure ψ_star) m : ℝ) =
            ∑ p : KeepSpace B M T N d_reg,
              if (fun i : Fin M => p.2 (j_star, i)) = m then ‖ψ_star.vec p‖ ^ 2 else 0 := by
        intro m
        change (((1 : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) ⊗ₖ keepCountProjMat (N := N) j_star m) *
            (MState.pure ψ_star).m).trace.re = _
        simp only [keepCountProjMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun ⟨x, c⟩ _ => ?_
        rw [Finset.sum_eq_single (x, c)]
        · simp only [↓reduceIte, one_mul]
          by_cases hm : (fun i : Fin M => c (j_star, i)) = m
          · rw [ite_eq_left hm, ite_eq_left hm, one_mul]
            change (ψ_star.vec (x, c) * star (ψ_star.vec (x, c))).re = ‖ψ_star.vec (x, c)‖ ^ 2
            rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
          · rw [ite_eq_right hm, ite_eq_right hm, zero_mul, Complex.zero_re]
        · intro ⟨x', c'⟩ _ hne
          by_cases hx : x = x'
          · subst hx
            have hc' : c ≠ c' := fun h => hne (Prod.ext rfl h.symm)
            simp [hc']
          · simp [hx]
        · simp
      have hdiag_norm : ∀ i : Fin M,
          ‖WithLp.toLp 2 ((counterLift (B := B) (d_reg := d_reg) j_star i
            (counterAbsZ N 4096 β_c).mat - (s i : ℂ) • 1) *ᵥ ψ_star.vec)‖ ^ 2 =
            ∑ p : KeepSpace B M T N d_reg,
              (Real.sqrt (4096 * ((p.2 (j_star, i)).val : ℝ)) / β_c - s i) ^ 2 * ‖ψ_star.vec p‖ ^ 2 := by
        intro i
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun ⟨x, c⟩ _ => ?_
        have hval : ((counterLift (B := B) (d_reg := d_reg) j_star i
            (counterAbsZ N 4096 β_c).mat - (s i : ℂ) • 1) *ᵥ ψ_star.vec) (x, c) =
            ((Real.sqrt (4096 * ((c (j_star, i)).val : ℝ)) / β_c - s i : ℝ) : ℂ) * ψ_star.vec (x, c) := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hlift : (counterLift (B := B) (d_reg := d_reg) j_star i
              (counterAbsZ N 4096 β_c).mat *ᵥ ψ_star.vec) (x, c) =
              ((Real.sqrt (4096 * ((c (j_star, i)).val : ℝ)) / β_c : ℝ) : ℂ) * ψ_star.vec (x, c) := by
            change (((1 : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) ⊗ₖ
              siteOp (j_star, i) (Matrix.diagonal fun k : Fin (N + 1) =>
                ((Real.sqrt (4096 * (k.val : ℝ)) / β_c : ℝ) : ℂ))) *ᵥ ψ_star.vec) (x, c) = _
            simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
              Matrix.one_apply, siteOp_apply, Matrix.diagonal_apply, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single x]
            · simp only [↓reduceIte, one_mul]
              rw [Finset.sum_eq_single c]
              · simp
              · intro c' _ hc'
                by_cases hrest : ∀ q, q ≠ (j_star, i) → c q = c' q
                · have hne : c (j_star, i) ≠ c' (j_star, i) := by
                    intro h; apply hc'; funext q
                    by_cases hq : q = (j_star, i)
                    · subst hq; exact h.symm
                    · exact (hrest q hq).symm
                  rw [ite_eq_left hrest, ite_eq_right hne, zero_mul]
                · rw [ite_eq_right hrest, zero_mul]
              · simp
            · intro x' _ hx'; exact Finset.sum_eq_zero fun c' _ => by simp [Ne.symm hx']
            · simp
          rw [hlift, Complex.ofReal_sub]; ring
        change ‖((counterLift (B := B) (d_reg := d_reg) j_star i
            (counterAbsZ N 4096 β_c).mat - (s i : ℂ) • 1) *ᵥ ψ_star.vec) (x, c)‖ ^ 2 = _
        rw [hval, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      calc (∑ m : Fin M → Fin (N + 1),
            ((keepCountPOVM (B := B) (d_reg := d_reg) j_star).measure (MState.pure ψ_star) m : ℝ) *
              ∑ i : Fin M, (keepEstVal β_c m shift i - (s i - shift)) ^ 2)
          ≤ ∑ m : Fin M → Fin (N + 1),
              ((keepCountPOVM (B := B) (d_reg := d_reg) j_star).measure (MState.pure ψ_star) m : ℝ) *
                ∑ i : Fin M, (Real.sqrt (4096 * ((m i).val : ℝ)) / β_c - s i) ^ 2 :=
            Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ => hclip_m m i)
              ((keepCountPOVM (B := B) (d_reg := d_reg) j_star).measure (MState.pure ψ_star) m).zero_le
        _ = ∑ i : Fin M, ∑ p : KeepSpace B M T N d_reg,
              (Real.sqrt (4096 * ((p.2 (j_star, i)).val : ℝ)) / β_c - s i) ^ 2 * ‖ψ_star.vec p‖ ^ 2 := by
            simp_rw [hprob_eq, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single (fun i' => p.2 (j_star, i'))]
            · simp [mul_comm]
            · intro m _ hm; simp [Ne.symm hm]
            · simp
        _ = _ := Finset.sum_congr rfl fun i _ => (hdiag_norm i).symm
    -- Step 2: Apply `count_readout_sq_error_lifted`, `keepYOp_calY_rel`, and `‖(y - s) + e‖^2 ≤ 2‖y - s‖^2 + 2‖e‖^2`
    have hrel := keepYOp_calY_rel hB hT S hS hb s hN_rb hN_T φ hu j_star hact_star
    have hreadout_le : (∑ i : Fin M, ‖WithLp.toLp 2 ((counterLift (B := B) (d_reg := d_reg) j_star i
          (counterAbsZ N 4096 β_c).mat - (s i : ℂ) • 1) *ᵥ ψ_star.vec)‖ ^ 2) ≤
        2 * (∑ i : Fin M, ‖WithLp.toLp 2 ((keepYOp B S (N := N) b_star s u T le_rfl i - (s i : ℂ) • 1) *ᵥ ψ_T.vec)‖ ^ 2) +
        2 * (M : ℝ) * ((1 / 256 : ℝ) ^ T) ^ 2 + (Real.sqrt 4096 / b_star) * (∑ i : Fin M, s i) := by
      have hterm : ∀ i : Fin M,
          ‖WithLp.toLp 2 ((counterLift (B := B) (d_reg := d_reg) j_star i
            (counterAbsZ N 4096 β_c).mat - (s i : ℂ) • 1) *ᵥ ψ_star.vec)‖ ^ 2 ≤
          2 * ‖WithLp.toLp 2 ((keepYOp B S (N := N) b_star s u (j_star.val + 1) j_star.isLt i -
            (s i : ℂ) • 1) *ᵥ ψ_star.vec)‖ ^ 2 +
          2 * ((1 / 256 : ℝ) ^ T) ^ 2 + s i * (Real.sqrt 4096 / b_star) := by
        intro i
        have hcr := count_readout_sq_error_lifted (B := B) (d_reg := d_reg) j_star i
          (by norm_num : (0 : ℝ) ≤ 4096) hβc_pos (hs i).1 (WithLp.toLp 2 ψ_star.vec) hψ_norm
        have hvec_eq : (counterLift (B := B) (d_reg := d_reg) j_star i
            ((Complex.I / (β_c : ℂ)) • counterAnn N 4096) - (s i : ℂ) • 1) *ᵥ ψ_star.vec =
            (keepYOp B S (N := N) b_star s u (j_star.val + 1) j_star.isLt i - (s i : ℂ) • 1) *ᵥ ψ_star.vec +
            keepEOp B S (N := N) b_star u (j_star.val + 1) j_star.isLt i *ᵥ ψ_star.vec := by
          rw [Matrix.sub_mulVec, hrel.1 i, Matrix.add_mulVec, Matrix.sub_mulVec]
          ext p; simp; ring
        have htri : ‖WithLp.toLp 2 ((counterLift (B := B) (d_reg := d_reg) j_star i
            ((Complex.I / (β_c : ℂ)) • counterAnn N 4096) - (s i : ℂ) • 1) *ᵥ ψ_star.vec)‖ ^ 2 ≤
            2 * ‖WithLp.toLp 2 ((keepYOp B S (N := N) b_star s u (j_star.val + 1) j_star.isLt i -
              (s i : ℂ) • 1) *ᵥ ψ_star.vec)‖ ^ 2 +
            2 * ‖WithLp.toLp 2 (keepEOp B S (N := N) b_star u (j_star.val + 1) j_star.isLt i *ᵥ ψ_star.vec)‖ ^ 2 := by
          rw [hvec_eq]
          let v1 : EuclideanSpace ℂ (KeepSpace B M T N d_reg) :=
            WithLp.toLp 2 ((keepYOp B S (N := N) b_star s u (j_star.val + 1) j_star.isLt i - (s i : ℂ) • 1) *ᵥ ψ_star.vec)
          let v2 : EuclideanSpace ℂ (KeepSpace B M T N d_reg) :=
            WithLp.toLp 2 (keepEOp B S (N := N) b_star u (j_star.val + 1) j_star.isLt i *ᵥ ψ_star.vec)
          have hn : ‖v1 + v2‖ ≤ ‖v1‖ + ‖v2‖ := norm_add_le v1 v2
          change ‖v1 + v2‖ ^ 2 ≤ 2 * ‖v1‖ ^ 2 + 2 * ‖v2‖ ^ 2
          nlinarith [norm_nonneg (v1 + v2), norm_nonneg v1, norm_nonneg v2, sq_nonneg (‖v1‖ - ‖v2‖)]
        have he2 : ‖WithLp.toLp 2 (keepEOp B S (N := N) b_star u (j_star.val + 1) j_star.isLt i *ᵥ ψ_star.vec)‖ ^ 2 ≤
            ((1 / 256 : ℝ) ^ T) ^ 2 := by
          have he1 := hrel.2 i
          nlinarith [norm_nonneg (WithLp.toLp 2 (keepEOp B S (N := N) b_star u (j_star.val + 1) j_star.isLt i *ᵥ ψ_star.vec))]
        have hβ_le : s i * (Real.sqrt 4096 / β_c) ≤ s i * (Real.sqrt 4096 / b_star) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by linarith) hge_star) (hs i).1
        linarith
      have hY_freeze := keepYOp_freeze B S (N := N) b_star s u hc T le_rfl j_star.isLt
      rw [hψ_freeze, hY_freeze]
      calc (∑ i : Fin M, ‖WithLp.toLp 2 ((counterLift (B := B) (d_reg := d_reg) j_star i
              (counterAbsZ N 4096 β_c).mat - (s i : ℂ) • 1) *ᵥ ψ_star.vec)‖ ^ 2)
          ≤ ∑ i : Fin M, (2 * ‖WithLp.toLp 2 ((keepYOp B S (N := N) b_star s u (j_star.val + 1) j_star.isLt i -
                (s i : ℂ) • 1) *ᵥ ψ_star.vec)‖ ^ 2 +
              2 * ((1 / 256 : ℝ) ^ T) ^ 2 + s i * (Real.sqrt 4096 / b_star)) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    -- Step 3: Telescope `W_T† y_T W_T - y_0` and apply Cauchy-Schwarz to bound by `T * ∑_j keepDispPure`
    have hdisp_cs : (∑ i : Fin M, ‖WithLp.toLp 2 ((keepYOp B S (N := N) b_star s u T le_rfl i -
          (s i : ℂ) • 1) *ᵥ ψ_T.vec)‖ ^ 2) ≤
        (T : ℝ) * ∑ j : Fin T, keepDispPure B S (N := N) b_star s φ u j := by
      let ψ0 : EuclideanSpace ℂ (KeepSpace B M T N d_reg) :=
        WithLp.toLp 2 (ketTensor φ (keepCounterKet0 T M N)).vec
      let Z : (k : ℕ) → k ≤ T → Fin M → Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ :=
        fun k hk i =>
          (keepPrefixUnitary B S (N := N) b_star u k hk)ᴴ *
            keepYOp B S (N := N) b_star s u k hk i *
            keepPrefixUnitary B S (N := N) b_star u k hk
      have hterm_i : ∀ i : Fin M,
          ‖WithLp.toLp 2 ((keepYOp B S (N := N) b_star s u T le_rfl i - (s i : ℂ) • 1) *ᵥ ψ_T.vec)‖ ^ 2 ≤
          (T : ℝ) * ∑ j : Fin T,
            ‖WithLp.toLp 2 ((Z (j.val + 1) j.isLt i - Z j.val j.isLt.le i) *ᵥ ψ0.ofLp)‖ ^ 2 := by
        intro i
        have hWT := keepPrefixUnitary_unitary B S (N := N) b_star u T le_rfl
        have hWT' : (keepPrefixUnitary B S (N := N) b_star u T le_rfl)ᴴ ∈ Matrix.unitaryGroup _ ℂ :=
          (Matrix.mem_unitaryGroup_iff).mpr
            (by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact (Matrix.mem_unitaryGroup_iff').mp hWT)
        have hWT'WT : (keepPrefixUnitary B S (N := N) b_star u T le_rfl)ᴴ *
            keepPrefixUnitary B S (N := N) b_star u T le_rfl = 1 :=
          (Matrix.mem_unitaryGroup_iff').mp hWT
        have hZ_pull : ‖WithLp.toLp 2 ((keepYOp B S (N := N) b_star s u T le_rfl i - (s i : ℂ) • 1) *ᵥ ψ_T.vec)‖ =
            ‖WithLp.toLp 2 ((Z T le_rfl i - Z 0 (Nat.zero_le T) i) *ᵥ ψ0.ofLp)‖ := by
          have hZ0 : Z 0 (Nat.zero_le T) i = (s i : ℂ) • 1 := by
            simp [Z, keepPrefixUnitary, keepYOp]
          have hrew : WithLp.toLp 2 ((Z T le_rfl i - Z 0 (Nat.zero_le T) i) *ᵥ ψ0.ofLp) =
              Matrix.toEuclideanCLM (𝕜 := ℂ) (keepPrefixUnitary B S (N := N) b_star u T le_rfl)ᴴ
                (WithLp.toLp 2 ((keepYOp B S (N := N) b_star s u T le_rfl i - (s i : ℂ) • 1) *ᵥ ψ_T.vec)) := by
            rw [hZ0]
            have hmat : Z T le_rfl i - (s i : ℂ) • 1 =
                (keepPrefixUnitary B S (N := N) b_star u T le_rfl)ᴴ *
                  (keepYOp B S (N := N) b_star s u T le_rfl i - (s i : ℂ) • 1) *
                  keepPrefixUnitary B S (N := N) b_star u T le_rfl := by
              dsimp [Z]
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hWT'WT]
            rw [hmat]
            ext p
            change (((keepPrefixUnitary B S b_star u T le_rfl)ᴴ *
              (keepYOp B S b_star s u T le_rfl i - (s i : ℂ) • 1) *
              keepPrefixUnitary B S b_star u T le_rfl) *ᵥ ψ0.ofLp) p = _
            simp only [ψ_T, keepStateKet, ψ0, Matrix.ofLp_toEuclideanCLM]
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          rw [hrew, norm_toEuclideanCLM_unitary hWT']
        have htele : ∀ (k : ℕ) (hk : k ≤ T),
            Z k hk i - Z 0 (Nat.zero_le T) i =
              ∑ j : Fin k, (Z (j.val + 1) (by omega) i - Z j.val (by omega) i) := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ n ih =>
            intro hn
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [← ih (Nat.le_of_succ_le hn)]
            abel
        have hsum_v : WithLp.toLp 2 ((Z T le_rfl i - Z 0 (Nat.zero_le T) i) *ᵥ ψ0.ofLp) =
            ∑ j : Fin T, WithLp.toLp 2 ((Z (j.val + 1) j.isLt i - Z j.val j.isLt.le i) *ᵥ ψ0.ofLp) := by
          rw [htele T le_rfl]
          ext p
          simp only [Matrix.sum_mulVec, Finset.sum_apply]
          have hfin : (∑ j : Fin T, WithLp.toLp 2 ((Z (j.val + 1) j.isLt i - Z j.val j.isLt.le i) *ᵥ ψ0.ofLp)).ofLp p =
              ∑ j : Fin T, ((Z (j.val + 1) j.isLt i - Z j.val j.isLt.le i) *ᵥ ψ0.ofLp) p := by
            induction (Finset.univ : Finset (Fin T)) using Finset.induction_on with
            | empty => simp
            | insert a t ha ih => simp [Finset.sum_insert ha, ih]
          exact hfin.symm
        rw [hZ_pull, hsum_v]
        have htri : ‖∑ j : Fin T, WithLp.toLp 2 ((Z (j.val + 1) j.isLt i - Z j.val j.isLt.le i) *ᵥ ψ0.ofLp)‖ ≤
            ∑ j : Fin T, ‖WithLp.toLp 2 ((Z (j.val + 1) j.isLt i - Z j.val j.isLt.le i) *ᵥ ψ0.ofLp)‖ :=
          norm_sum_le _ _
        have hcs : (∑ j : Fin T, ‖WithLp.toLp 2 ((Z (j.val + 1) j.isLt i - Z j.val j.isLt.le i) *ᵥ ψ0.ofLp)‖) ^ 2 ≤
            (T : ℝ) * ∑ j : Fin T, ‖WithLp.toLp 2 ((Z (j.val + 1) j.isLt i - Z j.val j.isLt.le i) *ᵥ ψ0.ofLp)‖ ^ 2 := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T))
            (fun _ => (1 : ℝ))
            (fun j => ‖WithLp.toLp 2 ((Z (j.val + 1) j.isLt i - Z j.val j.isLt.le i) *ᵥ ψ0.ofLp)‖)
          simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h
        have hsq_le : ‖∑ j : Fin T, WithLp.toLp 2 ((Z (j.val + 1) j.isLt i - Z j.val j.isLt.le i) *ᵥ ψ0.ofLp)‖ ^ 2 ≤
            (∑ j : Fin T, ‖WithLp.toLp 2 ((Z (j.val + 1) j.isLt i - Z j.val j.isLt.le i) *ᵥ ψ0.ofLp)‖) ^ 2 := by
          nlinarith [norm_nonneg (∑ j : Fin T, WithLp.toLp 2 ((Z (j.val + 1) j.isLt i - Z j.val j.isLt.le i) *ᵥ ψ0.ofLp)),
            Finset.sum_nonneg fun (j : Fin T) (_ : j ∈ Finset.univ) =>
              norm_nonneg (WithLp.toLp 2 ((Z (j.val + 1) j.isLt i - Z j.val j.isLt.le i) *ᵥ ψ0.ofLp))]
        exact hsq_le.trans hcs
      have hstep_eq : ∀ j : Fin T,
          (∑ i : Fin M, ‖WithLp.toLp 2 ((Z (j.val + 1) j.isLt i - Z j.val j.isLt.le i) *ᵥ ψ0.ofLp)‖ ^ 2) =
            keepDispPure B S (N := N) b_star s φ u j := by
        intro j
        let Wj := keepPrefixUnitary B S (N := N) b_star u j.val j.isLt.le
        have hWj := keepPrefixUnitary_unitary B S (N := N) b_star u j.val j.isLt.le
        have hWj' : Wjᴴ ∈ Matrix.unitaryGroup _ ℂ :=
          (Matrix.mem_unitaryGroup_iff).mpr
            (by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact (Matrix.mem_unitaryGroup_iff').mp hWj)
        unfold keepDispPure
        by_cases hact : keepActive T b_star u j
        · rw [ite_eq_left hact]
          set H_j := keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)
          set U_j := unitaryEvol H_j ((u j) ^ 2)
          have hUj_mem := unitaryEvol_unitary H_j ((u j) ^ 2)
          have hUj'Uj : U_jᴴ * U_j = 1 := (Matrix.mem_unitaryGroup_iff').mp hUj_mem
          have hZ_step : ∀ i : Fin M, Z (j.val + 1) j.isLt i - Z j.val j.isLt.le i =
              Wjᴴ * (runningAvg (fun r i' => heis H_j r (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i -
                keepYOp B S (N := N) b_star s u j.val j.isLt.le i) * Wj := by
            intro i
            have hW_next : keepPrefixUnitary B S (N := N) b_star u (j.val + 1) j.isLt = U_j * Wj := by
              simp only [keepPrefixUnitary, keepEffTime, ite_eq_left hact]; rfl
            have hY_next : keepYOp B S (N := N) b_star s u (j.val + 1) j.isLt i =
                U_j * runningAvg (fun r i' => heis H_j r (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i * U_jᴴ := by
              simp only [keepYOp, ite_eq_left hact]; rfl
            dsimp [Z]
            rw [hW_next, hY_next, Matrix.conjTranspose_mul]
            have hsimp : (Wjᴴ * U_jᴴ) * (U_j *
                runningAvg (fun r i' => heis H_j r (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i * U_jᴴ) *
                (U_j * Wj) =
                Wjᴴ * runningAvg (fun r i' => heis H_j r (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i * Wj := by
              calc (Wjᴴ * U_jᴴ) * (U_j *
                    runningAvg (fun r i' => heis H_j r (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i * U_jᴴ) *
                    (U_j * Wj)
                  = Wjᴴ * (U_jᴴ * U_j) *
                    runningAvg (fun r i' => heis H_j r (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i *
                    (U_jᴴ * U_j) * Wj := by simp only [Matrix.mul_assoc]
                _ = _ := by rw [hUj'Uj, Matrix.mul_one, Matrix.mul_one]
            rw [hsimp, Matrix.mul_sub, Matrix.sub_mul]
          unfold opNormSq opInner
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hZ_step i]
          have hrew : WithLp.toLp 2 ((Wjᴴ * (runningAvg (fun r i' => heis H_j r (liftData (batchAvgA B S i').mat))
              ((u j) ^ 2) i - keepYOp B S (N := N) b_star s u j.val j.isLt.le i) * Wj) *ᵥ ψ0.ofLp) =
              Matrix.toEuclideanCLM (𝕜 := ℂ) Wjᴴ
                (WithLp.toLp 2 ((runningAvg (fun r i' => heis H_j r (liftData (batchAvgA B S i').mat))
                  ((u j) ^ 2) i - keepYOp B S (N := N) b_star s u j.val j.isLt.le i) *ᵥ
                  (keepStateKet S (N := N) b_star φ u j.val j.isLt.le).vec)) := by
            ext p
            simp only [Wj, keepStateKet, ψ0, Matrix.ofLp_toEuclideanCLM]
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          rw [hrew, norm_toEuclideanCLM_unitary hWj']
          have hv := congrArg Complex.re (vecExpVal_conjTranspose_mul_self
            (WithLp.toLp 2 (keepStateKet S (N := N) b_star φ u j.val j.isLt.le).vec)
            (runningAvg (fun r i' => heis H_j r (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i -
              keepYOp B S (N := N) b_star s u j.val j.isLt.le i))
          rw [Complex.ofReal_re] at hv
          rw [← hv]; congr 1
          rw [Matrix.mul_assoc]
          set M_i : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ :=
            (runningAvg (fun r i' => heis H_j r (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i -
              keepYOp B S (N := N) b_star s u j.val j.isLt.le i)ᴴ *
            (runningAvg (fun r i' => heis H_j r (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i -
              keepYOp B S (N := N) b_star s u j.val j.isLt.le i)
          simp only [vecExpVal, dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.mulVec,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          change star ((keepStateKet S b_star φ u j.val j.isLt.le).vec b) *
              (M_i b a * (keepStateKet S b_star φ u j.val j.isLt.le).vec a) =
            ((keepStateKet S b_star φ u j.val j.isLt.le).vec a *
              star ((keepStateKet S b_star φ u j.val j.isLt.le).vec b)) * M_i b a
          ring
        · rw [ite_eq_right hact]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hW_next : keepPrefixUnitary B S (N := N) b_star u (j.val + 1) j.isLt = Wj := by
            simp only [keepPrefixUnitary, keepEffTime, ite_eq_right hact, unitaryEvol_zero, Matrix.one_mul]; rfl
          have hY_next : keepYOp B S (N := N) b_star s u (j.val + 1) j.isLt i =
              keepYOp B S (N := N) b_star s u j.val j.isLt.le i := by
            simp only [keepYOp, ite_eq_right hact]
          have hZeq : Z (j.val + 1) j.isLt i = Z j.val j.isLt.le i := by
            dsimp [Z]; rw [hW_next, hY_next]
          rw [hZeq, sub_self, Matrix.zero_mulVec]
          simp
      calc (∑ i : Fin M, ‖WithLp.toLp 2 ((keepYOp B S (N := N) b_star s u T le_rfl i - (s i : ℂ) • 1) *ᵥ ψ_T.vec)‖ ^ 2)
          ≤ ∑ i : Fin M, (T : ℝ) * ∑ j : Fin T,
              ‖WithLp.toLp 2 ((Z (j.val + 1) j.isLt i - Z j.val j.isLt.le i) *ᵥ ψ0.ofLp)‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => hterm_i i
        _ = (T : ℝ) * ∑ j : Fin T, ∑ i : Fin M,
              ‖WithLp.toLp 2 ((Z (j.val + 1) j.isLt i - Z j.val j.isLt.le i) *ᵥ ψ0.ofLp)‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ = (T : ℝ) * ∑ j : Fin T, keepDispPure B S (N := N) b_star s φ u j := by
            simp_rw [hstep_eq]
    linarith [hclip_le, hreadout_le, hdisp_cs, hbeta_tail_nn]

/-- **End-to-end risk theorem for the concrete `T`-step retained-batch quantum protocol**
    (`eq:count-risk`, `app_keep.tex:42–208`):
    Wires `lem_spread_floor`, `keep_step_ineq_start`, `keep_step_ineq`, `keep_split_bound`,
    `two_pulse_occupation`/`lem_occupation`, `count_readout_sq_error`, `clip01_sq_le`,
    `beta_neg_quarter_moment`, `keep_displacement_bound`, and `count_risk_bound` into
    `retainedBatchRisk` for an arbitrary mixed state `τ` on `d_reg`. -/
theorem retainedBatchRisk_bound {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg] [Nonempty d_reg]
    (hM : 1 ≤ M) (hT : 1 ≤ T) (hB : 2 ≤ B)
    (S : Fin M → HermitianMat d_reg ℂ)
    (hS : ∀ i, (0 : HermitianMat d_reg ℂ) ≤ S i ∧ S i ≤ 1)
    (τ : MState d_reg)
    {b_star shift X γ : ℝ}
    (hb : 1 ≤ b_star) (hsh0 : 0 ≤ shift) (hsh1 : shift ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hB_large : 1 + 16 * (4096 : ℝ) * (T : ℝ) / γ ≤ (B : ℝ))
    (hN_rb : (64 : ℝ) * 4096 * b_star ^ 2 ≤ (N : ℝ))
    (hN_T : 16 * T ≤ N)
    (htail_budget : 5 * (T : ℝ) ^ 2 * (4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * (1 / 256 : ℝ) ^ T) +
      2 * (M : ℝ) * ((1 / 256 : ℝ) ^ T) ^ 2 +
      (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ T ≤ 1 / (2 * X)) :
    retainedBatchRisk (T := T) (N := N) B S τ b_star shift ≤
      5 * (T : ℝ) * (regVarSum S τ - minRegVar S + γ * regVarSum S τ) +
        (Real.sqrt 4096 / b_star) * (∑ i : Fin M, τ.exp_val (S i)) + 1 / (2 * X) := by
  have hBpos : 0 < B := by omega
  have hN1 : 1 ≤ N := by omega
  let s : Fin M → ℝ := fun i => τ.exp_val (S i)
  have hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 := by
    intro i
    refine ⟨MState.exp_val_nonneg τ (hS i).1, ?_⟩
    have h0 := MState.exp_val_nonneg τ (sub_nonneg.mpr (hS i).2)
    change 0 ≤ ⟪τ.M, (1 : HermitianMat d_reg ℂ) - S i⟫ at h0
    rw [inner_sub_right] at h0
    have h1 : ⟪τ.M, (1 : HermitianMat d_reg ℂ)⟫ = 1 := by simp
    rw [h1] at h0
    change 0 ≤ 1 - s i at h0
    linarith
  -- Spectral decomposition of `productMState τ B`
  obtain ⟨p, φ, hp_nn, hp_sum, hρ_decomp⟩ := mstate_spectral_decomp (productMState τ B)
  -- Linear decomposition of `keepCondRisk` into `∑ a, p a * keepCondRiskPure (φ a)`
  have hcond_decomp : ∀ u : Fin T → ℝ,
      keepCondRisk B S (N := N) τ b_star shift u =
        ∑ a : Fin B → d_reg, p a * keepCondRiskPure B S (N := N) s b_star shift (φ a) u := by
    intro u
    unfold keepCondRisk keepCondRiskPure
    cases hc : keepCrossing T b_star u with
    | none =>
      rw [← Finset.sum_mul, hp_sum, one_mul]
    | some j_star =>
      dsimp only
      conv_rhs =>
        arg 2
        ext a
        rw [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      -- Expand Born probability using `hρ_decomp`
      let W := keepPrefixUnitary B S (N := N) b_star u T le_rfl
      have hW := keepPrefixUnitary_unitary B S (N := N) b_star u T le_rfl
      have hρ_init : ((productMState τ B) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m =
          ∑ a : Fin B → d_reg, (p a : ℂ) • (MState.pure (ketTensor (φ a) (keepCounterKet0 T M N))).m := by
        ext ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
        change (productMState τ B).m x₁ x₂ * (MState.pure (keepCounterKet0 T M N)).m c₁ c₂ =
          (∑ a : Fin B → d_reg, (p a : ℂ) • (MState.pure (ketTensor (φ a) (keepCounterKet0 T M N))).m) (x₁, c₁) (x₂, c₂)
        rw [hρ_decomp]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, mstate_pure_ketTensor]
        refine Finset.sum_congr rfl fun a _ => ?_
        change (p a : ℂ) * (MState.pure (φ a)).m x₁ x₂ * (MState.pure (keepCounterKet0 T M N)).m c₁ c₂ =
          (p a : ℂ) * ((MState.pure (φ a)).m x₁ x₂ * (MState.pure (keepCounterKet0 T M N)).m c₁ c₂)
        ring
      have hpure_conj : ∀ a, (MState.pure (keepStateKet S (N := N) b_star (φ a) u T le_rfl)).m =
          W * (MState.pure (ketTensor (φ a) (keepCounterKet0 T M N))).m * Wᴴ := by
        intro a; ext x y
        change (W *ᵥ (ketTensor (φ a) (keepCounterKet0 T M N)).vec) x *
            star ((W *ᵥ (ketTensor (φ a) (keepCounterKet0 T M N)).vec) y) = _
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
          Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        change W x c * (ketTensor (φ a) (keepCounterKet0 T M N)).vec c *
            (star (W y b) * star ((ketTensor (φ a) (keepCounterKet0 T M N)).vec b)) =
          W x c * ((ketTensor (φ a) (keepCounterKet0 T M N)).vec c *
            star ((ketTensor (φ a) (keepCounterKet0 T M N)).vec b)) * star (W y b)
        ring
      change (((keepCountPOVM (B := B) (d_reg := d_reg) j_star).mats m).mat *
          (W * ((productMState τ B) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m * Wᴴ)).trace.re =
        ∑ a, p a * (((keepCountPOVM (B := B) (d_reg := d_reg) j_star).mats m).mat *
          (MState.pure (keepStateKet S (N := N) b_star (φ a) u T le_rfl)).m).trace.re
      rw [hρ_init, Matrix.mul_sum, Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hpure_conj a, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.re_ofReal_mul]
  -- Box integrability for all pure-state functions
  have hBI_L : ∀ a k hk, BoxInt T (keepLossPure B S (N := N) b_star s (φ a) · k hk) := fun a k hk =>
    boxInt_of_measurable_bounded ((keep_measurability S b_star shift s (φ a)).1 k hk) (by positivity)
      (fun u _ => (keep_uniform_bounds hBpos S hS hsh0 hsh1 hs (φ a) u).1 k hk)
  have hBI_D : ∀ a j, BoxInt T (keepDispPure B S (N := N) b_star s (φ a) · j) := fun a j =>
    boxInt_of_measurable_bounded ((keep_measurability S b_star shift s (φ a)).2.1 j) (by positivity)
      (fun u _ => (keep_uniform_bounds hBpos S hS hsh0 hsh1 hs (φ a) u).2.1 j)
  have hBI_R : ∀ a, BoxInt T (keepCondRiskPure B S (N := N) s b_star shift (φ a)) := fun a =>
    boxInt_of_measurable_bounded (keep_measurability S b_star shift s (φ a)).2.2 (by positivity)
      (fun u _ => (keep_uniform_bounds hBpos S hS hsh0 hsh1 hs (φ a) u).2.2)
  -- Define averaged loss `L_avg`, displacement `D_avg`, and `disp_final` for `count_risk_bound`
  let L_avg : Fin (T + 1) → ℝ := fun k =>
    ∑ a : Fin B → d_reg, p a * avgBox T (keepLossPure B S (N := N) b_star s (φ a) · k.val (Nat.le_of_lt_succ k.isLt))
  let D_avg : Fin T → ℝ := fun j =>
    ∑ a : Fin B → d_reg, p a * avgBox T (keepDispPure B S (N := N) b_star s (φ a) · j)
  let disp_final : ℝ := (T : ℝ) * ∑ j : Fin T, D_avg j
  -- (1) `L_avg 0 ≤ regVarSum S τ` (in fact exact equality!)
  have hL0 : L_avg 0 ≤ regVarSum S τ := by
    have hL0_const : ∀ a (u : Fin T → ℝ),
        keepLossPure B S (N := N) b_star s (φ a) u 0 (Nat.zero_le T) =
          (MState.pure (φ a)).exp_val
            (∑ i : Fin M, (batchAvgD B S i - (2 * s i) • batchAvgA B S i + (s i ^ 2) • 1)) := by
      intro a u
      have hket0 : keepStateKet S (N := N) b_star (φ a) u 0 (Nat.zero_le T) =
          ketTensor (φ a) (keepCounterKet0 T M N) :=
        ket_eq_of_vec_eq (by simp [keepStateKet, keepPrefixUnitary])
      have htr1 : (MState.pure (keepCounterKet0 T M N)).m.trace = 1 := by
        have h := (MState.pure (keepCounterKet0 T M N)).tr
        have him : (MState.pure (keepCounterKet0 T M N)).m.trace.im = 0 := by
          have hc : star (MState.pure (keepCounterKet0 T M N)).m.trace = (MState.pure (keepCounterKet0 T M N)).m.trace := by
            rw [← Matrix.trace_conjTranspose,
              show (MState.pure (keepCounterKet0 T M N)).mᴴ = (MState.pure (keepCounterKet0 T M N)).m from
                (MState.pure (keepCounterKet0 T M N)).M.H.eq]
          have hi := congrArg Complex.im hc
          simp only [Complex.star_def, Complex.conj_im] at hi
          linarith
        exact Complex.ext h him
      unfold keepLossPure opNormSq opInner
      dsimp only
      rw [hket0, mstate_pure_ketTensor]
      change _ = ((MState.pure (φ a)).m * (∑ i : Fin M, (batchAvgD B S i - (2 * s i) • batchAvgA B S i + (s i ^ 2) • 1)).mat).trace.re
      rw [HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (((MState.pure (φ a) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m *
          ((liftDataHerm (batchAvgD B S i)).mat - (liftDataHerm (batchAvgA B S i)).mat * (liftDataHerm (batchAvgA B S i)).mat)).trace.re) =
          ((MState.pure (φ a)).m * ((batchAvgD B S i).mat - (batchAvgA B S i).mat * (batchAvgA B S i).mat)).trace.re := by
        change ((MState.pure (φ a) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m *
          (liftData (batchAvgD B S i).mat - liftData (batchAvgA B S i).mat * liftData (batchAvgA B S i).mat)).trace.re = _
        rw [liftData_mul]
        have hkron : (MState.pure (φ a) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m *
            (liftData (batchAvgD B S i).mat - liftData ((batchAvgA B S i).mat * (batchAvgA B S i).mat)) =
            ((MState.pure (φ a)).m * ((batchAvgD B S i).mat - (batchAvgA B S i).mat * (batchAvgA B S i).mat)) ⊗ₖ
              (MState.pure (keepCounterKet0 T M N)).m := by
          dsimp only [liftData]
          rw [← matrix_sub_kronecker]
          change ((MState.pure (φ a)).m ⊗ₖ (MState.pure (keepCounterKet0 T M N)).m) *
            (((batchAvgD B S i).mat - (batchAvgA B S i).mat * (batchAvgA B S i).mat) ⊗ₖ
              (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ)) = _
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
        rw [hkron, Matrix.trace_kronecker, htr1, mul_one]
      have h2 : (((MState.pure (φ a) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m *
          (((liftDataHerm (batchAvgA B S i)).mat - keepYOp B S (N := N) b_star s u 0 (Nat.zero_le T) i)ᴴ *
            ((liftDataHerm (batchAvgA B S i)).mat - keepYOp B S (N := N) b_star s u 0 (Nat.zero_le T) i))).trace.re) =
          ((MState.pure (φ a)).m * (((batchAvgA B S i).mat - (s i : ℂ) • 1) * ((batchAvgA B S i).mat - (s i : ℂ) • 1))).trace.re := by
        have hsub : (liftDataHerm (batchAvgA B S i)).mat - keepYOp B S (N := N) b_star s u 0 (Nat.zero_le T) i =
            liftData ((batchAvgA B S i).mat - (s i : ℂ) • 1) := by
          change (batchAvgA B S i).mat ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) -
            (s i : ℂ) • (1 : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ) =
            ((batchAvgA B S i).mat - (s i : ℂ) • 1) ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ)
          rw [matrix_sub_kronecker, Matrix.smul_kronecker, Matrix.one_kronecker_one]
        rw [hsub, liftData_conjTranspose, Matrix.conjTranspose_sub, (batchAvgA B S i).H,
          Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, liftData_mul]
        have hkron : (MState.pure (φ a) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m *
            liftData (((batchAvgA B S i).mat - (s i : ℂ) • 1) * ((batchAvgA B S i).mat - (s i : ℂ) • 1)) =
            ((MState.pure (φ a)).m * (((batchAvgA B S i).mat - (s i : ℂ) • 1) * ((batchAvgA B S i).mat - (s i : ℂ) • 1))) ⊗ₖ
              (MState.pure (keepCounterKet0 T M N)).m := by
          change ((MState.pure (φ a)).m ⊗ₖ (MState.pure (keepCounterKet0 T M N)).m) *
            ((((batchAvgA B S i).mat - (s i : ℂ) • 1) * ((batchAvgA B S i).mat - (s i : ℂ) • 1)) ⊗ₖ
              (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ)) = _
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
        rw [hkron, Matrix.trace_kronecker, htr1, mul_one]
      rw [Matrix.mul_assoc, h1, h2, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add]
      congr 2; congr 1
      rw [HermitianMat.mat_add, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_smul,
        HermitianMat.mat_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      ext x y; simp [Complex.real_smul]; ring
    have hL0_eq : L_avg 0 = regVarSum S τ := by
      dsimp [L_avg]
      simp_rw [hL0_const, avgBox_const]
      have hspec_exp : (∑ a : Fin B → d_reg, p a * (MState.pure (φ a)).exp_val
            (∑ i : Fin M, (batchAvgD B S i - (2 * s i) • batchAvgA B S i + (s i ^ 2) • 1))) =
          (productMState τ B).exp_val
            (∑ i : Fin M, (batchAvgD B S i - (2 * s i) • batchAvgA B S i + (s i ^ 2) • 1)) := by
        change _ = ((productMState τ B).m * _).trace.re
        rw [hρ_decomp, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; rfl
      rw [hspec_exp]
      change ((productMState τ B).m * (∑ i : Fin M, (batchAvgD B S i - (2 * s i) • batchAvgA B S i + (s i ^ 2) • 1)).mat).trace.re = _
      rw [HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      unfold regVarSum
      refine Finset.sum_congr rfl fun i _ => ?_
      have hBne : (B : ℝ) ≠ 0 := by exact_mod_cast hBpos.ne'
      have hA_exp : (productMState τ B).exp_val (batchAvgA B S i) = s i := by
        unfold batchAvgA
        change ((productMState τ B).m * (((B : ℝ)⁻¹) • ∑ k : Fin B, regHerm k (S i)).mat).trace.re = _
        rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Matrix.mul_smul, Matrix.trace_smul,
          Complex.real_smul, Complex.re_ofReal_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
        have ht : ∀ k : Fin B, ((productMState τ B).m * (regHerm k (S i)).mat).trace.re = s i :=
          fun k => productMState_exp_val_regHerm τ k (S i)
        simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hBne]
      have hD_exp : (productMState τ B).exp_val (batchAvgD B S i) = τ.exp_val (S i ^ 2) := by
        unfold batchAvgD
        change ((productMState τ B).m * (((B : ℝ)⁻¹) • ∑ k : Fin B, regHerm k (S i ^ 2)).mat).trace.re = _
        rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Matrix.mul_smul, Matrix.trace_smul,
          Complex.real_smul, Complex.re_ofReal_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
        have ht : ∀ k : Fin B, ((productMState τ B).m * (regHerm k (S i ^ 2)).mat).trace.re = τ.exp_val (S i ^ 2) :=
          fun k => productMState_exp_val_regHerm τ k (S i ^ 2)
        simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hBne]
      change ⟪(productMState τ B).M, batchAvgD B S i - (2 * s i) • batchAvgA B S i + (s i ^ 2) • 1⟫ = _
      rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      have h1 : ⟪(productMState τ B).M, (1 : HermitianMat (Fin B → d_reg) ℂ)⟫ = 1 := by simp
      rw [h1, mul_one]
      change (productMState τ B).exp_val (batchAvgD B S i) - 2 * s i * (productMState τ B).exp_val (batchAvgA B S i) + s i ^ 2 = _
      rw [hD_exp, hA_exp]; dsimp [s]; ring
    exact hL0_eq.le
  -- (2) Spread floor on `L_avg k`
  have hL_floor : ∀ k : Fin (T + 1), (1 - 2 / (B : ℝ)) * minRegVar S ≤ L_avg k := by
    intro k
    calc (1 - 2 / (B : ℝ)) * minRegVar S
        = ∑ a : Fin B → d_reg, p a * ((1 - 2 / (B : ℝ)) * minRegVar S) := by
            rw [← Finset.sum_mul, hp_sum, one_mul]
      _ ≤ ∑ a : Fin B → d_reg, p a * avgBox T (keepLossPure B S (N := N) b_star s (φ a) · k.val (Nat.le_of_lt_succ k.isLt)) := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hp_nn a)
          rw [← avgBox_const T ((1 - 2 / (B : ℝ)) * minRegVar S)]
          exact avgBox_mono_Ioc (boxInt_const T _) (hBI_L a k.val (Nat.le_of_lt_succ k.isLt))
            (fun u _ => keepLossPure_floor hB S b_star s (φ a) u k.val (Nat.le_of_lt_succ k.isLt))
  -- (3) Nonnegativity of `D_avg j`
  have hD_nn : ∀ j : Fin T, 0 ≤ D_avg j := by
    intro j
    refine Finset.sum_nonneg fun a _ => mul_nonneg (hp_nn a) ?_
    rw [← avgBox_const T 0]
    exact avgBox_mono_Ioc (boxInt_const T 0) (hBI_D a j) fun u _ => by
      unfold keepDispPure; split_ifs
      · unfold opNormSq opInner; refine Finset.sum_nonneg fun i _ => ?_
        have hpsd := Matrix.posSemidef_conjTranspose_mul_self
          (runningAvg (fun r i' => heis (keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)) r
            (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i - keepYOp B S (N := N) b_star s u j.val j.isLt.le i)
        let Hi : HermitianMat (KeepSpace B M T N d_reg) ℂ := ⟨_, hpsd.isHermitian⟩
        have h0 := MState.exp_val_nonneg (MState.pure (keepStateKet S (N := N) b_star (φ a) u j.val j.isLt.le))
          (HermitianMat.zero_le_iff.mpr hpsd : (0 : HermitianMat _ ℂ) ≤ Hi)
        change 0 ≤ ((MState.pure (keepStateKet S (N := N) b_star (φ a) u j.val j.isLt.le)).m * Hi.mat).trace.re at h0
        rw [Matrix.mul_assoc]
        exact h0
      · exact le_rfl
  -- (4) Step inequality for all `j : Fin T` via `keep_step_j0_bound` (`j = 0`) and `keep_step_jpos_bound` (`j ≥ 1`)
  have hstep : ∀ j : Fin T,
      (1 - 2 * (4096 : ℝ) / ((B : ℝ) - 1)) * L_avg j.succ + (1 / 2 : ℝ) * D_avg j ≤
        L_avg j.castSucc + 4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * (1 / 256 : ℝ) ^ T := by
    intro j
    set θ : ℝ := 1 - 2 * (4096 : ℝ) / ((B : ℝ) - 1)
    have hθ_nn : 0 ≤ θ := by
      dsimp [θ]
      have hB1 : (0 : ℝ) < (B : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
        linarith
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have h1 : 16 * (4096 : ℝ) * (T : ℝ) ≤ γ * ((B : ℝ) - 1) := by
        have := (div_le_iff₀ hγ0).mp (show 16 * (4096 : ℝ) * (T : ℝ) / γ ≤ (B : ℝ) - 1 by linarith)
        linarith
      have h2 : 2 * (4096 : ℝ) / ((B : ℝ) - 1) ≤ 1 := by
        rw [div_le_one hB1]; nlinarith
      linarith
    have hθ_le1 : θ ≤ 1 := by
      dsimp [θ]
      have hB1 : (0 : ℝ) < (B : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
        linarith
      have : (0 : ℝ) ≤ 2 * (4096 : ℝ) / ((B : ℝ) - 1) := by positivity
      linarith
    -- Reduce `avgBox T` to `avgBox j.val` by dropping future coordinates `> j`
    have hpure_step : ∀ a : Fin B → d_reg,
        θ * avgBox T (keepLossPure B S (N := N) b_star s (φ a) · (j.val + 1) j.isLt) +
          (1 / 2 : ℝ) * avgBox T (keepDispPure B S (N := N) b_star s (φ a) · j) ≤
          avgBox T (keepLossPure B S (N := N) b_star s (φ a) · j.val j.isLt.le) +
            4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * (1 / 256 : ℝ) ^ T := by
      intro a
      let ext_w : (Fin j.val → ℝ) → ℝ → Fin T → ℝ := fun w x k =>
        if h1 : k.val < j.val then w ⟨k.val, h1⟩ else if k = j then x else 1
      let fL1 : (Fin (j.val + 1) → ℝ) → ℝ := fun v =>
        keepLossPure B S (N := N) b_star s (φ a) (ext_w (Fin.init v) (v (Fin.last j.val))) (j.val + 1) j.isLt
      let fD : (Fin (j.val + 1) → ℝ) → ℝ := fun v =>
        keepDispPure B S (N := N) b_star s (φ a) (ext_w (Fin.init v) (v (Fin.last j.val))) j
      let fL0 : (Fin j.val → ℝ) → ℝ := fun w =>
        keepLossPure B S (N := N) b_star s (φ a) (ext_w w 1) j.val j.isLt.le
      have hL1_pre : avgBox T (keepLossPure B S (N := N) b_star s (φ a) · (j.val + 1) j.isLt) =
          avgBox j.val (fun w => ∫ x in (0 : ℝ)..1,
            keepLossPure B S (N := N) b_star s (φ a) (ext_w w x) (j.val + 1) j.isLt) := by
        rw [avgBox_prefix_eq (j.val + 1) j.isLt _ fL1]
        · simp only [avgBox, fL1]
          refine avgBox_congr_Ioc fun w _ => intervalIntegral.integral_congr fun x _ => ?_
          rw [Fin.init_snoc, Fin.snoc_last]
        · intro u _
          dsimp [fL1]
          have huv : ∀ c : Fin T, c.val < j.val + 1 →
              u c = ext_w (Fin.init fun b : Fin (j.val + 1) => u ⟨b.val, by omega⟩)
                (u ⟨j.val, by omega⟩) c := by
            intro c hc
            dsimp [ext_w]
            by_cases hlt : c.val < j.val
            · simp [hlt, Fin.init]
            · have heq : c = j := Fin.ext (by omega)
              subst heq; simp
          have hU := keepPrefixUnitary_dep B S (N := N) b_star (j.val + 1) j.isLt huv
          have hY : keepYOp B S (N := N) b_star s u (j.val + 1) j.isLt =
              keepYOp B S (N := N) b_star s
                (ext_w (Fin.init fun b : Fin (j.val + 1) => u ⟨b.val, by omega⟩) (u ⟨j.val, by omega⟩))
                (j.val + 1) j.isLt :=
            funext (keepYOp_dep B S (N := N) b_star s (j.val + 1) j.isLt huv)
          have hket : keepStateKet S (N := N) b_star (φ a) u (j.val + 1) j.isLt =
              keepStateKet S (N := N) b_star (φ a)
                (ext_w (Fin.init fun b : Fin (j.val + 1) => u ⟨b.val, by omega⟩) (u ⟨j.val, by omega⟩))
                (j.val + 1) j.isLt :=
            ket_eq_of_vec_eq (by simp [keepStateKet, hU])
          unfold keepLossPure; rw [hket, hY]
      have hD_pre : avgBox T (keepDispPure B S (N := N) b_star s (φ a) · j) =
          avgBox j.val (fun w => ∫ x in (0 : ℝ)..1,
            keepDispPure B S (N := N) b_star s (φ a) (ext_w w x) j) := by
        rw [avgBox_prefix_eq (j.val + 1) j.isLt _ fD]
        · simp only [avgBox, fD]
          refine avgBox_congr_Ioc fun w _ => intervalIntegral.integral_congr fun x _ => ?_
          rw [Fin.init_snoc, Fin.snoc_last]
        · intro u _
          dsimp [fD]
          have huv : ∀ c : Fin T, c.val < j.val + 1 →
              u c = ext_w (Fin.init fun b : Fin (j.val + 1) => u ⟨b.val, by omega⟩)
                (u ⟨j.val, by omega⟩) c := by
            intro c hc
            dsimp [ext_w]
            by_cases hlt : c.val < j.val
            · simp [hlt, Fin.init]
            · have heq : c = j := Fin.ext (by omega)
              subst heq; simp
          let v := ext_w (Fin.init fun b : Fin (j.val + 1) => u ⟨b.val, by omega⟩) (u ⟨j.val, by omega⟩)
          have hact := keepActive_dep (b_star := b_star) (j := j) fun c hc => huv c (by omega)
          have hβ : keepBetaRaw T u j.castSucc = keepBetaRaw T v j.castSucc :=
            keepBetaRaw_dep fun c hc => huv c (by simp only [Fin.val_castSucc] at hc; omega)
          have huj : u j = v j := huv j (by omega)
          have hU := keepPrefixUnitary_dep B S (N := N) b_star j.val j.isLt.le fun c hc => huv c (by omega)
          have hY : keepYOp B S (N := N) b_star s u j.val j.isLt.le =
              keepYOp B S (N := N) b_star s v j.val j.isLt.le :=
            funext (keepYOp_dep B S (N := N) b_star s j.val j.isLt.le fun c hc => huv c (by omega))
          have hket : keepStateKet S (N := N) b_star (φ a) u j.val j.isLt.le =
              keepStateKet S (N := N) b_star (φ a) v j.val j.isLt.le :=
            ket_eq_of_vec_eq (by dsimp only [v]; simp [keepStateKet, hU])
          change keepDispPure B S (N := N) b_star s (φ a) u j = keepDispPure B S (N := N) b_star s (φ a) v j
          unfold keepDispPure
          dsimp only
          by_cases h : keepActive T b_star u j
          · rw [ite_eq_left h, ite_eq_left (hact.mp h), hβ, huj, hket, hY]
          · rw [ite_eq_right h, ite_eq_right (fun hv => h (hact.mpr hv))]
      have hL0_pre : avgBox T (keepLossPure B S (N := N) b_star s (φ a) · j.val j.isLt.le) =
          avgBox j.val fL0 := by
        refine avgBox_prefix_eq j.val j.isLt.le _ fL0 fun u _ => ?_
        dsimp [fL0]
        have huv : ∀ c : Fin T, c.val < j.val →
            u c = ext_w (fun b : Fin j.val => u ⟨b.val, by omega⟩) 1 c := fun c hc => by
          dsimp only [ext_w]; rw [dite_eq_left hc]
        have hU := keepPrefixUnitary_dep B S (N := N) b_star j.val j.isLt.le huv
        have hY : keepYOp B S (N := N) b_star s u j.val j.isLt.le =
            keepYOp B S (N := N) b_star s (ext_w (fun b : Fin j.val => u ⟨b.val, by omega⟩) 1) j.val j.isLt.le :=
          funext (keepYOp_dep B S (N := N) b_star s j.val j.isLt.le huv)
        have hket : keepStateKet S (N := N) b_star (φ a) u j.val j.isLt.le =
            keepStateKet S (N := N) b_star (φ a) (ext_w (fun b : Fin j.val => u ⟨b.val, by omega⟩) 1) j.val j.isLt.le :=
          ket_eq_of_vec_eq (by simp [keepStateKet, hU])
        unfold keepLossPure; rw [hket, hY]
      rw [hL1_pre, hD_pre, hL0_pre]
      -- Measurability & `BoxInt` on `Fin j.val → ℝ`
      have hm_ext : Measurable (fun q : (Fin j.val → ℝ) × ℝ => ext_w q.1 q.2) := by
        refine Measurable.of_eval fun k => ?_
        dsimp [ext_w]
        split_ifs with h1 h2
        · exact (measurable_pi_apply (⟨k.val, h1⟩ : Fin j.val)).comp measurable_fst
        · exact measurable_snd
        · exact measurable_const
      have hm_init : Measurable (fun v : Fin (j.val + 1) → ℝ => (Fin.init v, v (Fin.last j.val))) :=
        (Measurable.of_eval fun b : Fin j.val => measurable_pi_apply b.castSucc).prodMk
          (measurable_pi_apply (Fin.last j.val))
      have hBI_j1 : BoxInt j.val (fun w => ∫ x in (0 : ℝ)..1,
          keepLossPure B S (N := N) b_star s (φ a) (ext_w w x) (j.val + 1) j.isLt) := by
        have hfull : BoxInt (j.val + 1) fL1 :=
          boxInt_of_measurable_bounded
            (((keep_measurability S b_star shift s (φ a)).1 (j.val + 1) j.isLt).comp (hm_ext.comp hm_init))
            (by positivity)
            (fun v _ => (keep_uniform_bounds hBpos S hS hsh0 hsh1 hs (φ a) _).1 (j.val + 1) j.isLt)
        refine boxInt_congr_Ioc hfull.2 fun w _ => intervalIntegral.integral_congr fun x _ => ?_
        dsimp [fL1]; rw [Fin.init_snoc, Fin.snoc_last]
      have hBI_jD : BoxInt j.val (fun w => ∫ x in (0 : ℝ)..1,
          keepDispPure B S (N := N) b_star s (φ a) (ext_w w x) j) := by
        have hfull : BoxInt (j.val + 1) fD :=
          boxInt_of_measurable_bounded
            (((keep_measurability S b_star shift s (φ a)).2.1 j).comp (hm_ext.comp hm_init))
            (by positivity)
            (fun v _ => (keep_uniform_bounds hBpos S hS hsh0 hsh1 hs (φ a) _).2.1 j)
        refine boxInt_congr_Ioc hfull.2 fun w _ => intervalIntegral.integral_congr fun x _ => ?_
        dsimp [fD]; rw [Fin.init_snoc, Fin.snoc_last]
      have hBI_j0 : BoxInt j.val fL0 :=
        boxInt_of_measurable_bounded
          (((keep_measurability S b_star shift s (φ a)).1 j.val j.isLt.le).comp
            (hm_ext.comp (measurable_id.prodMk measurable_const)))
          (by positivity)
          (fun w _ => (keep_uniform_bounds hBpos S hS hsh0 hsh1 hs (φ a) _).1 j.val j.isLt.le)
      rw [← avgBox_const_mul, ← avgBox_const_mul,
        ← avgBox_add (boxInt_const_mul θ hBI_j1) (boxInt_const_mul (1 / 2) hBI_jD),
        ← avgBox_const j.val (4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * (1 / 256 : ℝ) ^ T),
        ← avgBox_add hBI_j0 (boxInt_const j.val _)]
      refine avgBox_mono_Ioc
        (boxInt_add (boxInt_const_mul θ hBI_j1) (boxInt_const_mul (1 / 2) hBI_jD))
        (boxInt_add hBI_j0 (boxInt_const j.val _)) fun w hw => ?_
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, hT⟩ := Fin.ext hj0
        have hext_eq : ∀ x, ext_w w x = fun k : Fin T => if k.val = 0 then x else 1 := by
          intro x; funext k; dsimp [ext_w]
          by_cases hk0 : k.val = 0
          · have hk : k = j := Fin.ext (by omega)
            simp [hj0, hk]
          · have hk : k ≠ j := fun h => hk0 (by rw [h, hj0])
            simp [hj0, hk, hk0]
        have hstep0 := keep_step_j0_bound hB hM hT hN1 S hS b_star hs hθ_nn hθ_le1 (φ a)
        dsimp [fL0]
        simp_rw [hext_eq]
        cases hj_eq
        exact hstep0
      · exact keep_step_jpos_bound hB hM hT S hS hb s hN_rb hN_T (φ a) j (Nat.pos_of_ne_zero hj0) hw
    calc θ * L_avg j.succ + (1 / 2 : ℝ) * D_avg j
        = ∑ a : Fin B → d_reg, p a *
            (θ * avgBox T (keepLossPure B S (N := N) b_star s (φ a) · (j.val + 1) j.isLt) +
              (1 / 2 : ℝ) * avgBox T (keepDispPure B S (N := N) b_star s (φ a) · j)) := by
          dsimp [L_avg, D_avg]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
      _ ≤ ∑ a : Fin B → d_reg, p a *
            (avgBox T (keepLossPure B S (N := N) b_star s (φ a) · j.val j.isLt.le) +
              4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * (1 / 256 : ℝ) ^ T) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpure_step a) (hp_nn a)
      _ = L_avg j.castSucc + 4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * (1 / 256 : ℝ) ^ T := by
          dsimp [L_avg]
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
  -- (5) Integrate `keepCondRiskPure_pointwise_le` over `avgBox T` and average over `p a`
  have hrisk_decomp : retainedBatchRisk (T := T) (N := N) B S τ b_star shift ≤
      2 * disp_final + 2 * (M : ℝ) * ((1 / 256 : ℝ) ^ T) ^ 2 +
        (Real.sqrt 4096 / b_star) * (∑ i : Fin M, s i) +
        (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ T := by
    have hrisk_eq : retainedBatchRisk (T := T) (N := N) B S τ b_star shift =
        ∑ a : Fin B → d_reg, p a * avgBox T (keepCondRiskPure B S (N := N) s b_star shift (φ a)) := by
      unfold retainedBatchRisk
      rw [avgBox_congr_Ioc (g := fun u => ∑ a, p a * keepCondRiskPure B S (N := N) s b_star shift (φ a) u)
        (fun u _ => hcond_decomp u),
        avgBox_finset_sum Finset.univ _ (fun a _ => boxInt_const_mul (p a) (hBI_R a))]
      refine Finset.sum_congr rfl fun a _ => avgBox_const_mul T (p a) _
    have hpure_avg : ∀ a : Fin B → d_reg,
        avgBox T (keepCondRiskPure B S (N := N) s b_star shift (φ a)) ≤
          2 * ((T : ℝ) * ∑ j : Fin T, avgBox T (keepDispPure B S (N := N) b_star s (φ a) · j)) +
            2 * (M : ℝ) * ((1 / 256 : ℝ) ^ T) ^ 2 +
            (Real.sqrt 4096 / b_star) * (∑ i : Fin M, s i) +
            (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ T := by
      intro a
      let g_rhs : (Fin T → ℝ) → ℝ := fun u =>
        (2 * (T : ℝ)) * (∑ j : Fin T, keepDispPure B S (N := N) b_star s (φ a) u j) +
        (2 * (M : ℝ) * ((1 / 256 : ℝ) ^ T) ^ 2 + (Real.sqrt 4096 / b_star) * (∑ i : Fin M, s i)) +
        ((M : ℝ) * b_star ^ (1 / 4 : ℝ)) * (betaFinal T u) ^ (-(1 / 4 : ℝ))
      have hBI_1 : BoxInt T (fun u => (2 * (T : ℝ)) * ∑ j : Fin T, keepDispPure B S (N := N) b_star s (φ a) u j) :=
        boxInt_const_mul _ (boxInt_finset_sum Finset.univ _ fun j _ => hBI_D a j)
      have hBI_2 : BoxInt T (fun _ => 2 * (M : ℝ) * ((1 / 256 : ℝ) ^ T) ^ 2 +
          (Real.sqrt 4096 / b_star) * (∑ i : Fin M, s i)) := boxInt_const T _
      have hBI_3 : BoxInt T (fun u => ((M : ℝ) * b_star ^ (1 / 4 : ℝ)) * (betaFinal T u) ^ (-(1 / 4 : ℝ))) :=
        boxInt_const_mul _ (boxInt_betaFinal_neg_quarter T)
      have hBI_rhs : BoxInt T g_rhs := boxInt_add (boxInt_add hBI_1 hBI_2) hBI_3
      have hle := avgBox_mono_Ioc (hBI_R a) hBI_rhs fun u hu => by
        have hpt := keepCondRiskPure_pointwise_le hBpos hT S hS hb hsh0 hsh1 hs hN_rb hN_T (φ a) hu
        dsimp [g_rhs]; linarith
      have hrhs_eval : avgBox T g_rhs =
          2 * ((T : ℝ) * ∑ j : Fin T, avgBox T (keepDispPure B S (N := N) b_star s (φ a) · j)) +
            2 * (M : ℝ) * ((1 / 256 : ℝ) ^ T) ^ 2 +
            (Real.sqrt 4096 / b_star) * (∑ i : Fin M, s i) +
            (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ T := by
        dsimp [g_rhs]
        rw [avgBox_add (boxInt_add hBI_1 hBI_2) hBI_3, avgBox_add hBI_1 hBI_2,
          avgBox_const_mul, avgBox_finset_sum Finset.univ _ (fun j _ => hBI_D a j),
          avgBox_const, avgBox_const_mul, (beta_neg_quarter_moment T).1]
        ring
      linarith
    rw [hrisk_eq]
    calc ∑ a : Fin B → d_reg, p a * avgBox T (keepCondRiskPure B S (N := N) s b_star shift (φ a))
        ≤ ∑ a : Fin B → d_reg, p a *
            (2 * ((T : ℝ) * ∑ j : Fin T, avgBox T (keepDispPure B S (N := N) b_star s (φ a) · j)) +
              2 * (M : ℝ) * ((1 / 256 : ℝ) ^ T) ^ 2 +
              (Real.sqrt 4096 / b_star) * (∑ i : Fin M, s i) +
              (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ T) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpure_avg a) (hp_nn a)
      _ = 2 * disp_final + 2 * (M : ℝ) * ((1 / 256 : ℝ) ^ T) ^ 2 +
            (Real.sqrt 4096 / b_star) * (∑ i : Fin M, s i) +
            (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ T := by
          dsimp [disp_final, D_avg]
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
          congr 3
          have hrew : (∑ a : Fin B → d_reg,
              p a * (2 * ((T : ℝ) * ∑ j : Fin T, avgBox T (keepDispPure B S (N := N) b_star s (φ a) · j)))) =
              2 * ((T : ℝ) * ∑ j : Fin T, ∑ a : Fin B → d_reg,
                p a * avgBox T (keepDispPure B S (N := N) b_star s (φ a) · j)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
          exact hrew
  exact count_risk_bound hT hB (by norm_num : (1 : ℝ) ≤ 4096) hγ0 hγ1 (by positivity)
    hB_large (minRegVar_nonneg S) (minRegVar_le S τ) s L_avg D_avg hL0 hL_floor hD_nn hstep
    (retainedBatchRisk B S (N := N) τ b_star shift) disp_final le_rfl hrisk_decomp htail_budget

/-- Explicit logarithmic step count `T = 10 + ⌈3 log₂ X⌉ = O(log X)` (`app_keep.tex:37`). -/
def keepSteps (X : ℝ) : ℕ := 10 + Nat.ceil (3 * Real.logb 2 X)

/-- Explicit counter level cutoff `N = ⌈64 r b_*^2⌉ + 16 T` (`r = 4096`, `app_keep.tex:39–40`). -/
def keepCounterCutoff (T : ℕ) (b_star : ℝ) : ℕ := Nat.ceil (64 * 4096 * b_star ^ 2) + 16 * T

lemma keepSteps_bounds {X : ℝ} (hX2 : 2 ≤ X) :
    13 ≤ keepSteps X ∧
    (keepSteps X : ℝ) ≤ 11 + 3 * Real.logb 2 X ∧
    1024 * X ^ 3 ≤ (2 : ℝ) ^ keepSteps X := by
  have hXpos : 0 < X := by linarith
  have hlog_ge1 : 1 ≤ Real.logb 2 X := by
    have h2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    rw [← h2]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hX2
  have hceil_ge3 : 3 ≤ Nat.ceil (3 * Real.logb 2 X) := by
    exact_mod_cast (show (3 : ℝ) ≤ (Nat.ceil (3 * Real.logb 2 X) : ℝ) from
      (by linarith : (3 : ℝ) ≤ 3 * Real.logb 2 X).trans (Nat.le_ceil _))
  have hceil_lt : (Nat.ceil (3 * Real.logb 2 X) : ℝ) < 3 * Real.logb 2 X + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  refine ⟨by unfold keepSteps; omega, ?_, ?_⟩
  · unfold keepSteps; push_cast; linarith
  · unfold keepSteps
    rw [pow_add]
    have h210 : (2 : ℝ) ^ 10 = 1024 := by norm_num
    rw [h210]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hle : 3 * Real.logb 2 X ≤ (Nat.ceil (3 * Real.logb 2 X) : ℝ) := Nat.le_ceil _
    have hrpow : (2 : ℝ) ^ (3 * Real.logb 2 X) ≤ (2 : ℝ) ^ ((Nat.ceil (3 * Real.logb 2 X) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    rw [Real.rpow_natCast] at hrpow
    have heq : (2 : ℝ) ^ (3 * Real.logb 2 X) = X ^ 3 := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hXpos, Real.rpow_ofNat]
    rwa [heq] at hrpow

/-- **Logarithmic tail-budget discharge (`app_keep.tex:37,205–208`):**
    At `T = keepSteps X` (`X ≥ 2`, `1 ≤ M ≤ X`, `1 ≤ b_* ≤ 128 M X`, `δ = 256^(-T)`),
    all three error terms in `count_risk_bound` sum to at most `1 / (2 X)`. -/
theorem keepSteps_tail_budget {M : ℕ} {X b_star : ℝ}
    (hM : 1 ≤ M) (hXM : (M : ℝ) ≤ X) (hX2 : 2 ≤ X)
    (hb1 : 1 ≤ b_star) (hb_hi : b_star ≤ 128 * (M : ℝ) * X) :
    let T : ℕ := keepSteps X
    let δ : ℝ := (1 / 256 : ℝ) ^ T
    5 * (T : ℝ) ^ 2 * (4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * δ) +
      2 * (M : ℝ) * δ ^ 2 +
      (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ T ≤ 1 / (2 * X) := by
  intro T δ
  have ⟨hT13, _, h2T⟩ := keepSteps_bounds hX2
  have hXpos : 0 < X := by linarith
  have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hhalfT : (1 / 2 : ℝ) ^ T ≤ 1 / (1024 * X ^ 3) := by
    rw [_root_.one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) h2T
  -- Term 3: `M * b_*^(1/4) * (1/2)^T ≤ 1 / (6 X)`
  have hterm3 : (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ T ≤ 1 / (6 * X) := by
    have hb_le4 : b_star ≤ (4 * X) ^ 4 := by
      have h1 : 128 * (M : ℝ) * X ≤ 128 * X * X := by nlinarith
      have hX2_ge : (4 : ℝ) ≤ X ^ 2 := by nlinarith
      have h2 : 128 * X * X ≤ 256 * X ^ 4 := by
        calc 128 * X * X = 128 * X ^ 2 := by ring
          _ ≤ 256 * (X ^ 2 * X ^ 2) := by nlinarith [sq_nonneg X]
          _ = 256 * X ^ 4 := by ring
      linarith [show (4 * X) ^ 4 = 256 * X ^ 4 by ring]
    have hb_rt : b_star ^ (1 / 4 : ℝ) ≤ 4 * X := by
      calc b_star ^ (1 / 4 : ℝ)
          ≤ ((4 * X) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by linarith) hb_le4 (by norm_num)
        _ = 4 * X := by
            rw [← Real.rpow_natCast (4 * X) 4, ← Real.rpow_mul (by positivity)]
            norm_num
    calc (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ T
        ≤ X * (4 * X) * (1 / (1024 * X ^ 3)) := by
          have h1 : (M : ℝ) * b_star ^ (1 / 4 : ℝ) ≤ X * (4 * X) :=
            mul_le_mul hXM hb_rt (Real.rpow_nonneg (by linarith) _) hXpos.le
          exact mul_le_mul h1 hhalfT (by positivity) (by positivity)
      _ = 1 / (256 * X) := by field_simp [hXpos.ne']; ring
      _ ≤ 1 / (6 * X) := one_div_le_one_div_of_le (by positivity) (by linarith)
  -- Term 2: `2 * M * δ^2 ≤ 1 / (6 X)`
  have hterm2 : 2 * (M : ℝ) * δ ^ 2 ≤ 1 / (6 * X) := by
    have hδ_le : δ ≤ (1 / 2 : ℝ) ^ T := by
      dsimp [δ]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) T
    have hδ2_le : δ ^ 2 ≤ (1 / 2 : ℝ) ^ T := by
      have hδ1 : δ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [show (0 : ℝ) ≤ δ by dsimp [δ]; positivity]
    calc 2 * (M : ℝ) * δ ^ 2
        ≤ 2 * X * (1 / (1024 * X ^ 3)) := by
          have h1 : 2 * (M : ℝ) ≤ 2 * X := by linarith
          exact mul_le_mul h1 (hδ2_le.trans hhalfT) (by positivity) (by positivity)
      _ = 1 / (512 * X ^ 2) := by field_simp [hXpos.ne']; ring
      _ ≤ 1 / (6 * X) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  -- Term 1: `5 * T^2 * 4 * 4097 * M^2 * 256^(-T) ≤ 1 / (6 X)`
  have hterm1 : 5 * (T : ℝ) ^ 2 * (4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * δ) ≤ 1 / (6 * X) := by
    have hpoly_exp : ∀ n : ℕ, 4 ≤ n → (81940 : ℝ) * (n : ℝ) ^ 2 ≤ (128 : ℝ) ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : k < 4
        · have hk3 : k = 3 := by omega
          subst hk3; norm_num
        · push Not at hk
          have hprev := ih hk
          have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 128 * (k : ℝ) ^ 2 := by
            push_cast; nlinarith
          calc (81940 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2
              ≤ 81940 * (128 * (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsq (by norm_num)
            _ = (81940 * (k : ℝ) ^ 2) * 128 := by ring
            _ ≤ (128 : ℝ) ^ k * 128 := mul_le_mul_of_nonneg_right hprev (by norm_num)
            _ = (128 : ℝ) ^ (k + 1) := (pow_succ _ _).symm
    have hT_dom : (81940 : ℝ) * (T : ℝ) ^ 2 * (1 / 128 : ℝ) ^ T ≤ 1 := by
      rw [_root_.one_div_pow, mul_one_div, div_le_one (by positivity)]
      exact hpoly_exp T (by omega)
    have hδ_split : δ = (1 / 128 : ℝ) ^ T * (1 / 2 : ℝ) ^ T := by
      dsimp [δ]; rw [← mul_pow]; norm_num
    have hM2 : (M : ℝ) ^ 2 * (1 / 2 : ℝ) ^ T ≤ 1 / (1024 * X) := by
      calc (M : ℝ) ^ 2 * (1 / 2 : ℝ) ^ T
          ≤ X ^ 2 * (1 / (1024 * X ^ 3)) :=
            mul_le_mul (pow_le_pow_left₀ hMnn hXM 2) hhalfT (by positivity) (by positivity)
        _ = 1 / (1024 * X) := by field_simp [hXpos.ne']
    have hrew : 5 * (T : ℝ) ^ 2 * (4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * δ) =
        ((81940 : ℝ) * (T : ℝ) ^ 2 * (1 / 128 : ℝ) ^ T) * ((M : ℝ) ^ 2 * (1 / 2 : ℝ) ^ T) := by
      rw [hδ_split]; ring
    rw [hrew]
    calc ((81940 : ℝ) * (T : ℝ) ^ 2 * (1 / 128 : ℝ) ^ T) * ((M : ℝ) ^ 2 * (1 / 2 : ℝ) ^ T)
        ≤ 1 * (1 / (1024 * X)) :=
          mul_le_mul hT_dom hM2 (by positivity) zero_le_one
      _ = 1 / (1024 * X) := one_mul _
      _ ≤ 1 / (6 * X) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have hsum : 1 / (6 * X) + 1 / (6 * X) + 1 / (6 * X) = 1 / (2 * X) := by
    field_simp [hXpos.ne']; ring
  linarith

open scoped Matrix.Norms.L2Operator in
/-- **Theorem A.1 — Retained-Data Half (`thm:keep`, `eq:keep-risk`, `eq:fast-positive`,
    `app_measurement.tex:57–66`, `app_keep.tex:37–219`):**
    For finite-dimensional `[Fintype d] [Nonempty d]`, observables `R_i` (`‖R_i‖ ≤ 1/2`,
    `D_i ≥ R_i^2` per Blueprint §4.2), `X ≥ max(M, 2)`, `0 < η, γ ≤ 1`, `h ≥ 1`, explicit
    logarithmic step count `T = keepSteps X = 10 + ⌈3 log₂ X⌉ = O(log X)`, and batch size
    `B` satisfying `1 + 16 * 4096 * T / γ ≤ B ≤ 2 + 16 * 4096 * T / γ`:
    1. **Part (a):** Register-average variance scaling `W = V / h`, `V ≤ ∑_i (Tr(ω D_i) - (Tr(ω R_i))^2)`,
       `minRegVar S = v_h`, `0 ≤ S_i ≤ I`, spread floor `(1 - 2/B) v_h I ≤ J`,
       explicit `T = O(log X)`, and copy budget `h * B = O(h γ⁻¹ log X)`.
    2. **Part (b) (`eq:keep-risk`):** Concrete `T`-step quantum protocol (`eq:keep-pulse`) on
       `KeepSpace B M T N_gen (Fin h → d)` (`N_gen = keepCounterCutoff T b_*`, `b_* = 2 √4096 M X`)
       achieves genuine Born-rule expected squared error
       `retainedBatchRisk ≤ 5 T (V / h - v_h + γ (V / h)) + 1 / X`.
    3. **Part (c):** Worst-case `γ = 1` specialization (`h ≥ 10 T / η`) gives
       `retainedBatchRisk ≤ η V + 1 / X` (and `h * B = O(η⁻¹ log² X)` when `h ≤ 1 + 10 T / η`).
    4. **Part (d) (`eq:fast-positive`):** When `∀ i, 0 ≤ R i`, `γ = 1`, `h ≥ 20 T / η`, the unshifted
       concrete protocol (`S = Rbar`, `shift = 0`, `b_* = min(4√4096/η, 2√4096 M X)`) achieves
       `retainedBatchRisk ≤ (η / 2) V + (η / 4) ∑_i Tr(ω R_i) + 1 / X`. -/
theorem thm_keep {M h B : ℕ} {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (hM : 1 ≤ M) (hh : 1 ≤ h)
    (R D_op : Fin M → HermitianMat d ℂ)
    (hR_norm : ∀ i, ‖(R i).mat‖ ≤ 1 / 2)
    (hD_ge : ∀ i, R i ^ 2 ≤ D_op i)
    (ω : MState d)
    {X η γ : ℝ} (hXM : (M : ℝ) ≤ X) (hX2 : 2 ≤ X)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hB_lo : 1 + 16 * (4096 : ℝ) * (keepSteps X : ℝ) / γ ≤ (B : ℝ))
    (hB_hi : (B : ℝ) ≤ 2 + 16 * (4096 : ℝ) * (keepSteps X : ℝ) / γ) :
    let r : ℝ := 4096
    let T : ℕ := keepSteps X
    let Rbar : Fin M → HermitianMat (Fin h → d) ℂ := fun i => avgRegisterOp h (R i)
    let S : Fin M → HermitianMat (Fin h → d) ℂ := fun i => Rbar i + (1 / 2 : ℝ) • 1
    let V : ℝ := regVarSum R ω
    let W : ℝ := regVarSum S (productMState ω h)
    let v_h : ℝ := minRegVar Rbar
    let b_star : ℝ := 2 * Real.sqrt r * (M : ℝ) * X
    let N_gen : ℕ := keepCounterCutoff T b_star
    -- (a) Variance scaling, `D_i ≥ R_i^2` upper bound, shift bounds, spread floor, `T = O(log X)`, copy count
    (W = V / (h : ℝ)) ∧
    (V ≤ ∑ i : Fin M, (ω.exp_val (D_op i) - (ω.exp_val (R i)) ^ 2)) ∧
    (minRegVar S = v_h) ∧
    (∀ i, (0 : HermitianMat (Fin h → d) ℂ) ≤ S i ∧ S i ≤ 1) ∧
    (((1 - 2 / (B : ℝ)) * v_h) • (1 : HermitianMat (Fin B → Fin h → d) ℂ) ≤ spreadOpJ B S) ∧
    (13 ≤ T ∧ (T : ℝ) ≤ 11 + 3 * Real.logb 2 X) ∧
    ((h : ℝ) * (B : ℝ) ≤ (h : ℝ) * (2 + 65536 * (11 + 3 * Real.logb 2 X) / γ)) ∧
    -- (b) General retained-batch risk (`eq:keep-risk`) on the concrete `T`-step quantum protocol
    (retainedBatchRisk (T := T) (N := N_gen) B S (productMState ω h) b_star (1 / 2) ≤
      5 * (T : ℝ) * (V / (h : ℝ) - v_h + γ * (V / (h : ℝ))) + 1 / X) ∧
    -- (c) Worst-case `γ = 1` specialization (`risk ≤ η V + 1 / X` and `O(η⁻¹ log² X)` batch size)
    (γ = 1 → 10 * (T : ℝ) / η ≤ (h : ℝ) →
      retainedBatchRisk (T := T) (N := N_gen) B S (productMState ω h) b_star (1 / 2) ≤ η * V + 1 / X ∧
      ((h : ℝ) ≤ 1 + 10 * (T : ℝ) / η →
        (h : ℝ) * (B : ℝ) ≤ (1 + 10 * (11 + 3 * Real.logb 2 X) / η) *
          (2 + 65536 * (11 + 3 * Real.logb 2 X)))) ∧
    -- (d) Positive-test acceleration (`eq:fast-positive`, unshifted protocol on `R_i ≥ 0`)
    ((∀ i, 0 ≤ R i) → γ = 1 → 20 * (T : ℝ) / η ≤ (h : ℝ) →
      let b_star_pos : ℝ := min (4 * Real.sqrt r / η) (2 * Real.sqrt r * (M : ℝ) * X)
      let N_pos : ℕ := keepCounterCutoff T b_star_pos
      retainedBatchRisk (T := T) (N := N_pos) B Rbar (productMState ω h) b_star_pos 0 ≤
        (η / 2) * V + (η / 4) * (∑ i : Fin M, ω.exp_val (R i)) + 1 / X) := by
  intro r T Rbar S V W v_h b_star N_gen
  have hh_pos : 0 < h := Nat.lt_of_lt_of_le Nat.zero_lt_one hh
  have hh_rpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hX_pos : (0 : ℝ) < X := by linarith
  have ⟨hT13, hT_log, _⟩ := keepSteps_bounds hX2
  have hT1 : 1 ≤ T := by omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hB2 : 2 ≤ B := by
    have h1 : (2 : ℝ) ≤ (B : ℝ) := by
      have hT13r : (13 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT13
      have hdiv : 16 * (4096 : ℝ) * (T : ℝ) ≤ 16 * (4096 : ℝ) * (T : ℝ) / γ := by
        rw [le_div_iff₀ hγ0]; nlinarith
      linarith [hB_lo]
    exact_mod_cast h1
  have hr_sqrt : Real.sqrt r = 64 := by
    dsimp [r]
    rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr_pos : (0 : ℝ) < Real.sqrt r := by rw [hr_sqrt]; norm_num
  have hW_eq : W = V / (h : ℝ) := by
    dsimp [W, S, Rbar, V]
    rw [shift_preserves_regVarSum, var_avgRegisterOp hh_pos]
  have hV_D : V ≤ ∑ i : Fin M, (ω.exp_val (D_op i) - (ω.exp_val (R i)) ^ 2) := by
    dsimp [V, regVarSum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := MState.exp_val_nonneg ω (sub_nonneg.mpr (hD_ge i))
    change 0 ≤ ⟪ω.M, D_op i - R i ^ 2⟫ at h0
    rw [inner_sub_right] at h0
    change 0 ≤ ω.exp_val (D_op i) - ω.exp_val (R i ^ 2) at h0
    linarith
  have hmin_eq : minRegVar S = v_h := shift_preserves_minRegVar Rbar (fun _ => 1 / 2)
  have hS_bd : ∀ i, (0 : HermitianMat (Fin h → d) ℂ) ≤ S i ∧ S i ≤ 1 :=
    fun i => avgRegisterOp_bounds_of_norm hh_pos (R i) (hR_norm i)
  have hspread : ((1 - 2 / (B : ℝ)) * v_h) • (1 : HermitianMat (Fin B → Fin h → d) ℂ) ≤ spreadOpJ B S := by
    rw [← hmin_eq]; exact (lem_spread_floor hB2 S).1
  have hcopies : (h : ℝ) * (B : ℝ) ≤ (h : ℝ) * (2 + 65536 * (11 + 3 * Real.logb 2 X) / γ) := by
    refine mul_le_mul_of_nonneg_left ?_ hh_rpos.le
    have hdiv : 16 * (4096 : ℝ) * (T : ℝ) / γ ≤ 65536 * (11 + 3 * Real.logb 2 X) / γ :=
      div_le_div_of_nonneg_right (by linarith [hT_log]) hγ0.le
    linarith [hB_hi]
  have hV_nn : 0 ≤ V := regVarSum_nonneg R ω
  have hvh_nn : 0 ≤ v_h := minRegVar_nonneg Rbar
  have hb_gen_eq : b_star = 128 * (M : ℝ) * X := by dsimp [b_star]; rw [hr_sqrt]; ring
  have hb_gen_ge1 : 1 ≤ b_star := by rw [hb_gen_eq]; nlinarith
  have hgen_risk : retainedBatchRisk (T := T) (N := N_gen) B S (productMState ω h) b_star (1 / 2) ≤
      5 * (T : ℝ) * (V / (h : ℝ) - v_h + γ * (V / (h : ℝ))) + 1 / X := by
    have hN_rb : (64 : ℝ) * 4096 * b_star ^ 2 ≤ (N_gen : ℝ) := by
      dsimp [N_gen, keepCounterCutoff]; push_cast
      linarith [Nat.le_ceil (64 * 4096 * b_star ^ 2), Nat.cast_nonneg (α := ℝ) T]
    have hN_T : 16 * T ≤ N_gen := by dsimp [N_gen, keepCounterCutoff]; omega
    have htail := keepSteps_tail_budget hM hXM hX2 hb_gen_ge1 (le_of_eq hb_gen_eq)
    have hrb := retainedBatchRisk_bound (shift := 1 / 2) hM hT1 hB2 S hS_bd (productMState ω h)
      hb_gen_ge1 (by norm_num) (by norm_num) hγ0 hγ1 hB_lo hN_rb hN_T htail
    have hsum_le : ∑ i : Fin M, (productMState ω h).exp_val (S i) ≤ (M : ℝ) := by
      have hterm : ∀ i : Fin M, (productMState ω h).exp_val (S i) ≤ 1 := by
        intro i
        have h0 := MState.exp_val_nonneg (productMState ω h) (sub_nonneg.mpr (hS_bd i).2)
        change 0 ≤ ⟪(productMState ω h).M, (1 : HermitianMat (Fin h → d) ℂ) - S i⟫ at h0
        rw [inner_sub_right] at h0
        have h1 : ⟪(productMState ω h).M, (1 : HermitianMat (Fin h → d) ℂ)⟫ = 1 := by simp
        rw [h1] at h0
        change 0 ≤ 1 - (productMState ω h).exp_val (S i) at h0
        linarith
      calc ∑ i : Fin M, (productMState ω h).exp_val (S i)
          ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ => hterm i
        _ = (M : ℝ) := by simp
    have hreadout : (Real.sqrt 4096 / b_star) *
        (∑ i : Fin M, (productMState ω h).exp_val (S i)) ≤ 1 / (2 * X) := by
      have hcoef : Real.sqrt 4096 / b_star = 1 / (2 * (M : ℝ) * X) := by
        rw [hb_gen_eq, show Real.sqrt 4096 = 64 from hr_sqrt]
        field_simp [hM_pos.ne', hX_pos.ne']; ring
      rw [hcoef]
      calc 1 / (2 * (M : ℝ) * X) * ∑ i : Fin M, (productMState ω h).exp_val (S i)
          ≤ 1 / (2 * (M : ℝ) * X) * (M : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 / (2 * X) := by field_simp [hM_pos.ne', hX_pos.ne']
    have h2X : 1 / (2 * X) + 1 / (2 * X) = 1 / X := by field_simp [hX_pos.ne']; ring
    rw [hmin_eq] at hrb
    change retainedBatchRisk (T := T) (N := N_gen) B S (productMState ω h) b_star (1 / 2) ≤
      5 * (T : ℝ) * (W - v_h + γ * W) + (Real.sqrt 4096 / b_star) *
        (∑ i : Fin M, (productMState ω h).exp_val (S i)) + 1 / (2 * X) at hrb
    rw [hW_eq] at hrb
    linarith
  refine ⟨hW_eq, hV_D, hmin_eq, hS_bd, hspread, ⟨hT13, hT_log⟩, hcopies, hgen_risk, ?_, ?_⟩
  · -- (c) Worst-case `γ = 1`, `h ≥ 10 T / η`
    intro hγ hh_big
    constructor
    · have h1 : 10 * (T : ℝ) ≤ (h : ℝ) * η := (div_le_iff₀ hη0).mp hh_big
      have h2 : 10 * (T : ℝ) * (V / (h : ℝ)) ≤ η * V := by
        have := mul_le_mul_of_nonneg_right h1 hV_nn
        have hdiv := (div_le_iff₀ hh_rpos).mpr (show 10 * (T : ℝ) * V ≤ η * V * (h : ℝ) by linarith)
        linarith [show 10 * (T : ℝ) * (V / (h : ℝ)) = 10 * (T : ℝ) * V / (h : ℝ) by ring]
      have hvh_term : 0 ≤ 5 * (T : ℝ) * v_h := mul_nonneg (by positivity) hvh_nn
      have hr := hgen_risk
      rw [hγ] at hr
      linarith
    · intro hh_hi
      have h1 : (h : ℝ) ≤ 1 + 10 * (11 + 3 * Real.logb 2 X) / η := by
        have hdiv : 10 * (T : ℝ) / η ≤ 10 * (11 + 3 * Real.logb 2 X) / η :=
          div_le_div_of_nonneg_right (by linarith [hT_log]) hη0.le
        linarith
      have h2 : (B : ℝ) ≤ 2 + 65536 * (11 + 3 * Real.logb 2 X) := by
        have hb := hB_hi; rw [hγ, div_one] at hb; linarith [hT_log]
      exact mul_le_mul h1 h2 (Nat.cast_nonneg B) (by
        have hlog1 : 1 ≤ Real.logb 2 X := by
          rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hX2
        have : 0 ≤ 10 * (11 + 3 * Real.logb 2 X) / η := div_nonneg (by linarith) hη0.le
        linarith)
  · -- (d) Positive-test acceleration (`eq:fast-positive`, unshifted protocol on `R_i ≥ 0`)
    intro hR_nn hγ hh_big b_star_pos N_pos
    have hRbar_bd : ∀ i, (0 : HermitianMat (Fin h → d) ℂ) ≤ Rbar i ∧ Rbar i ≤ 1 := by
      intro i
      constructor
      · dsimp [Rbar, avgRegisterOp]
        rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
        have hsum_psd : (∑ k : Fin h, (regHerm k (R i)).mat).PosSemidef :=
          Finset.sum_induction _ (fun M : Matrix _ _ ℂ => M.PosSemidef)
            (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun k _ =>
            HermitianMat.zero_le_iff.mp (regHerm_nonneg k (hR_nn i))
        have hsc : ((h : ℝ)⁻¹) • (∑ k : Fin h, (regHerm k (R i)).mat) =
            (((h : ℝ)⁻¹ : ℝ) : ℂ) • (∑ k : Fin h, (regHerm k (R i)).mat) := by ext a b; simp [Complex.real_smul]
        rw [hsc]; exact hsum_psd.smul (by exact_mod_cast inv_nonneg.mpr hh_rpos.le)
      · have hS1 := (hS_bd i).2
        have hsub : Rbar i ≤ S i := by
          dsimp [S]; rw [← sub_nonneg]
          have : Rbar i + (1 / 2 : ℝ) • (1 : HermitianMat (Fin h → d) ℂ) - Rbar i = (1 / 2 : ℝ) • 1 := by abel
          rw [this, HermitianMat.zero_le_iff, HermitianMat.mat_smul, HermitianMat.mat_one]
          have hsc : (1 / 2 : ℝ) • (1 : Matrix (Fin h → d) (Fin h → d) ℂ) =
              ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin h → d) (Fin h → d) ℂ) := by ext a b; simp [Complex.real_smul]
          rw [hsc]; exact Matrix.PosSemidef.one.smul (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
        exact hsub.trans hS1
    have hb_pos_ge1 : 1 ≤ b_star_pos := by
      dsimp [b_star_pos]
      refine le_min ?_ hb_gen_ge1
      rw [hr_sqrt, le_div_iff₀ hη0]; linarith
    have hb_pos_le : b_star_pos ≤ 128 * (M : ℝ) * X := by
      dsimp [b_star_pos]; rw [← hb_gen_eq]; exact min_le_right _ _
    have hN_rb : (64 : ℝ) * 4096 * b_star_pos ^ 2 ≤ (N_pos : ℝ) := by
      dsimp [N_pos, keepCounterCutoff]; push_cast
      linarith [Nat.le_ceil (64 * 4096 * b_star_pos ^ 2), Nat.cast_nonneg (α := ℝ) T]
    have hN_T : 16 * T ≤ N_pos := by dsimp [N_pos, keepCounterCutoff]; omega
    have htail := keepSteps_tail_budget hM hXM hX2 hb_pos_ge1 hb_pos_le
    have hrb := retainedBatchRisk_bound (shift := 0) hM hT1 hB2 Rbar hRbar_bd (productMState ω h)
      hb_pos_ge1 le_rfl zero_le_one hγ0 hγ1 hB_lo hN_rb hN_T htail
    have hRbar_exp : ∀ i : Fin M, (productMState ω h).exp_val (Rbar i) = ω.exp_val (R i) := by
      intro i
      dsimp [Rbar, avgRegisterOp]
      change ((productMState ω h).m * (((h : ℝ)⁻¹) • ∑ k : Fin h, regHerm k (R i)).mat).trace.re = _
      rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Matrix.mul_smul, Matrix.trace_smul,
        Complex.real_smul, Complex.re_ofReal_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      have ht : ∀ k : Fin h, ((productMState ω h).m * (regHerm k (R i)).mat).trace.re = ω.exp_val (R i) :=
        fun k => productMState_exp_val_regHerm ω k (R i)
      simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hh_rpos.ne']
    have hvar_Rbar : regVarSum Rbar (productMState ω h) = V / (h : ℝ) := var_avgRegisterOp hh_pos R ω
    rw [hvar_Rbar, hγ] at hrb
    simp_rw [hRbar_exp] at hrb
    have h1 : 20 * (T : ℝ) ≤ (h : ℝ) * η := (div_le_iff₀ hη0).mp hh_big
    have hV_term : 10 * (T : ℝ) * (V / (h : ℝ)) ≤ (η / 2) * V := by
      have := mul_le_mul_of_nonneg_right h1 hV_nn
      have hdiv := (div_le_iff₀ hh_rpos).mpr (show 10 * (T : ℝ) * V ≤ (η / 2) * V * (h : ℝ) by linarith)
      linarith [show 10 * (T : ℝ) * (V / (h : ℝ)) = 10 * (T : ℝ) * V / (h : ℝ) by ring]
    have hb_nn : 0 ≤ ∑ i : Fin M, ω.exp_val (R i) :=
      Finset.sum_nonneg fun i _ => MState.exp_val_nonneg ω (hR_nn i)
    have hb_le : ∑ i : Fin M, ω.exp_val (R i) ≤ (M : ℝ) := by
      have hterm : ∀ i : Fin M, ω.exp_val (R i) ≤ 1 := by
        intro i
        have hhi := (hermitian_bounds_of_l2_opNorm (R i)).2
        have h0 := MState.exp_val_nonneg ω (sub_nonneg.mpr hhi)
        change 0 ≤ ⟪ω.M, ‖(R i).mat‖ • (1 : HermitianMat d ℂ) - R i⟫ at h0
        rw [inner_sub_right, real_inner_smul_right] at h0
        have h1 : ⟪ω.M, (1 : HermitianMat d ℂ)⟫ = 1 := by simp
        rw [h1] at h0
        change 0 ≤ ‖(R i).mat‖ * 1 - ω.exp_val (R i) at h0
        linarith [hR_norm i]
      calc ∑ i : Fin M, ω.exp_val (R i) ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ => hterm i
        _ = (M : ℝ) := by simp
    have hreadout : (Real.sqrt 4096 / b_star_pos) * (∑ i : Fin M, ω.exp_val (R i)) ≤
        (η / 4) * (∑ i : Fin M, ω.exp_val (R i)) + 1 / (2 * X) := by
      dsimp [b_star_pos]
      by_cases hmin : 4 * Real.sqrt r / η ≤ 2 * Real.sqrt r * (M : ℝ) * X
      · rw [min_eq_left hmin]
        have hcoef : Real.sqrt 4096 / (4 * Real.sqrt r / η) = η / 4 := by
          dsimp [r]; field_simp [hr_pos.ne', hη0.ne']
        rw [hcoef]; linarith [show (0 : ℝ) ≤ 1 / (2 * X) by positivity]
      · push Not at hmin
        rw [min_eq_right hmin.le]
        have hcoef : Real.sqrt 4096 / (2 * Real.sqrt r * (M : ℝ) * X) = 1 / (2 * (M : ℝ) * X) := by
          dsimp [r]; field_simp [hr_pos.ne', hM_pos.ne', hX_pos.ne']
        rw [hcoef]
        have h2 : 1 / (2 * (M : ℝ) * X) * ∑ i : Fin M, ω.exp_val (R i) ≤ 1 / (2 * X) := by
          calc 1 / (2 * (M : ℝ) * X) * ∑ i : Fin M, ω.exp_val (R i)
              ≤ 1 / (2 * (M : ℝ) * X) * (M : ℝ) := mul_le_mul_of_nonneg_left hb_le (by positivity)
            _ = 1 / (2 * X) := by field_simp [hM_pos.ne', hX_pos.ne']
        have h3 : 0 ≤ (η / 4) * ∑ i : Fin M, ω.exp_val (R i) := mul_nonneg (by positivity) hb_nn
        linarith
    have hvh_term : 0 ≤ 5 * (T : ℝ) * v_h := mul_nonneg (by positivity) hvh_nn
    have h2X : 1 / (2 * X) + 1 / (2 * X) = 1 / X := by field_simp [hX_pos.ne']; ring
    linarith
where
  positivity_add {a b : ℝ} {n : ℕ} (h : a ≤ b) : a ≤ b + 16 * (n : ℝ) := by
    linarith [show (0 : ℝ) ≤ 16 * (n : ℝ) by positivity]


/-! ## 4. Optional Linear Field (App. B.3) & Mixed-Orbit Real-Pauli Uncertainty (App. B.4) -/

/-! ### 4.1 Functional Calculus & Optional Linear Field (`eq:circle`, `app_keep.tex:262–278`) -/

/-- Spectral functional calculus `f(A) = U diag(f(λ_k)) U†` for a Hermitian matrix `A`. -/
def hermitianFunc {d : Type} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) (f : ℝ → ℝ) : HermitianMat d ℂ :=
  let U : Matrix d d ℂ := (A.H.eigenvectorUnitary : Matrix d d ℂ)
  ⟨U * Matrix.diagonal (fun k => ((f (A.H.eigenvalues k) : ℝ) : ℂ)) * Uᴴ, by
    show (U * Matrix.diagonal (fun k => ((f (A.H.eigenvalues k) : ℝ) : ℂ)) * Uᴴ)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext a b
    by_cases hab : a = b <;> simp [hab]⟩

lemma hermitianFunc_id {d : Type} [Fintype d] [DecidableEq d] (A : HermitianMat d ℂ) :
    hermitianFunc A id = A := by
  apply Subtype.ext
  have h1 : A.mat = (A.H.eigenvectorUnitary : Matrix d d ℂ) *
      Matrix.diagonal (fun k => (A.H.eigenvalues k : ℂ)) *
      (A.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using A.H.spectral_theorem
  exact h1.symm

lemma hermitianFunc_const {d : Type} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) (c : ℝ) :
    hermitianFunc A (fun _ => c) = c • (1 : HermitianMat d ℂ) := by
  apply Subtype.ext
  set U : Matrix d d ℂ := (A.H.eigenvectorUnitary : Matrix d d ℂ)
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp A.H.eigenvectorUnitary.2
  change U * Matrix.diagonal (fun _ => (c : ℂ)) * Uᴴ = (c • (1 : HermitianMat d ℂ)).mat
  have hcomm : U * Matrix.diagonal (fun _ => (c : ℂ)) = (c : ℂ) • U := by
    ext i j; simp [Matrix.mul_diagonal, mul_comm]
  rw [hcomm, Matrix.smul_mul, hUU]
  ext i j; simp [Complex.real_smul]

lemma hermitianFunc_mul {d : Type} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) (f g : ℝ → ℝ) :
    (hermitianFunc A f).mat * (hermitianFunc A g).mat =
      (hermitianFunc A (fun x => f x * g x)).mat := by
  set U : Matrix d d ℂ := (A.H.eigenvectorUnitary : Matrix d d ℂ)
  have hUU' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp A.H.eigenvectorUnitary.2
  change (U * Matrix.diagonal (fun k => (f (A.H.eigenvalues k) : ℂ)) * Uᴴ) *
      (U * Matrix.diagonal (fun k => (g (A.H.eigenvalues k) : ℂ)) * Uᴴ) =
    U * Matrix.diagonal (fun k => ((f (A.H.eigenvalues k) * g (A.H.eigenvalues k) : ℝ) : ℂ)) * Uᴴ
  calc (U * Matrix.diagonal (fun k => (f (A.H.eigenvalues k) : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun k => (g (A.H.eigenvalues k) : ℂ)) * Uᴴ)
      = U * Matrix.diagonal (fun k => (f (A.H.eigenvalues k) : ℂ)) * (Uᴴ * U) *
        Matrix.diagonal (fun k => (g (A.H.eigenvalues k) : ℂ)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun k => (f (A.H.eigenvalues k) : ℂ)) *
        Matrix.diagonal (fun k => (g (A.H.eigenvalues k) : ℂ))) * Uᴴ := by
        rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun k => ((f (A.H.eigenvalues k) * g (A.H.eigenvalues k) : ℝ) : ℂ)) * Uᴴ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2; ext k; simp [Complex.ofReal_mul]

private lemma hermitianMat_ext {d : Type} {A B : HermitianMat d ℂ} (h : A.mat = B.mat) : A = B :=
  Subtype.ext h

lemma hermitianFunc_sq {d : Type} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) (f : ℝ → ℝ) :
    hermitianFunc A f ^ 2 = hermitianFunc A (fun x => (f x) ^ 2) := by
  apply hermitianMat_ext
  rw [HermitianMat.mat_pow, sq, hermitianFunc_mul]
  congr 1; congr 1; funext x; ring

lemma hermitianFunc_sub {d : Type} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) (f g : ℝ → ℝ) :
    hermitianFunc A (fun x => f x - g x) = hermitianFunc A f - hermitianFunc A g := by
  apply hermitianMat_ext
  set U : Matrix d d ℂ := (A.H.eigenvectorUnitary : Matrix d d ℂ)
  change U * Matrix.diagonal (fun k => ((f (A.H.eigenvalues k) - g (A.H.eigenvalues k) : ℝ) : ℂ)) * Uᴴ =
    U * Matrix.diagonal (fun k => (f (A.H.eigenvalues k) : ℂ)) * Uᴴ -
    U * Matrix.diagonal (fun k => (g (A.H.eigenvalues k) : ℂ)) * Uᴴ
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2; ext a b; by_cases hab : a = b <;> simp [hab]

lemma hermitianFunc_congr {d : Type} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) {f g : ℝ → ℝ}
    (hfg : ∀ k : d, f (A.H.eigenvalues k) = g (A.H.eigenvalues k)) :
    hermitianFunc A f = hermitianFunc A g := by
  apply hermitianMat_ext
  have hfun : (fun k : d => ((f (A.H.eigenvalues k) : ℝ) : ℂ)) =
      (fun k : d => ((g (A.H.eigenvalues k) : ℝ) : ℂ)) :=
    funext fun k => by rw [hfg k]
  change (A.H.eigenvectorUnitary : Matrix d d ℂ) *
      Matrix.diagonal (fun k : d => ((f (A.H.eigenvalues k) : ℝ) : ℂ)) *
      (A.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ =
    (A.H.eigenvectorUnitary : Matrix d d ℂ) *
      Matrix.diagonal (fun k : d => ((g (A.H.eigenvalues k) : ℝ) : ℂ)) *
      (A.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ
  rw [hfun]

lemma hermitianFunc_nonneg {d : Type} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) (f : ℝ → ℝ) (hf : ∀ k : d, 0 ≤ f (A.H.eigenvalues k)) :
    0 ≤ hermitianFunc A f := by
  rw [HermitianMat.zero_le_iff]
  set U : Matrix d d ℂ := (A.H.eigenvectorUnitary : Matrix d d ℂ)
  have hdiag : (Matrix.diagonal (fun k => ((f (A.H.eigenvalues k) : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro k; exact_mod_cast hf k
  exact hdiag.mul_mul_conjTranspose_same U

lemma eigenvalues_le_of_le_smul_one {d : Type} [Fintype d] [DecidableEq d]
    {A : HermitianMat d ℂ} {c : ℝ} (hA : A ≤ c • (1 : HermitianMat d ℂ)) (k : d) :
    A.H.eigenvalues k ≤ c := by
  set U : Matrix d d ℂ := (A.H.eigenvectorUnitary : Matrix d d ℂ)
  have hUU' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp A.H.eigenvectorUnitary.2
  have hpsd : (c • (1 : HermitianMat d ℂ) - A).mat.PosSemidef := HermitianMat.le_iff.mp hA
  have hconj : (Uᴴ * (c • (1 : HermitianMat d ℂ) - A).mat * U).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using hpsd.mul_mul_conjTranspose_same Uᴴ
  have hdiag : Uᴴ * (c • (1 : HermitianMat d ℂ) - A).mat * U =
      Matrix.diagonal (fun j => ((c - A.H.eigenvalues j : ℝ) : ℂ)) := by
    have hA_eq : A.mat = U * Matrix.diagonal (fun j => (A.H.eigenvalues j : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using A.H.spectral_theorem
    have h1 : (c • (1 : HermitianMat d ℂ)).mat = (c : ℂ) • (1 : Matrix d d ℂ) := by
      ext a b; simp [Complex.real_smul]
    rw [HermitianMat.mat_sub, h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUU']
    have h2 : Uᴴ * A.mat * U = Matrix.diagonal (fun j => (A.H.eigenvalues j : ℂ)) := by
      conv_lhs => rw [hA_eq]
      calc Uᴴ * (U * Matrix.diagonal (fun j => (A.H.eigenvalues j : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal (fun j => (A.H.eigenvalues j : ℂ)) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j => (A.H.eigenvalues j : ℂ)) := by
            rw [hUU', Matrix.one_mul, Matrix.mul_one]
    rw [h2]
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [hdiag, Matrix.posSemidef_diagonal_iff] at hconj
  have hk : (0 : ℝ) ≤ c - A.H.eigenvalues k := by exact_mod_cast hconj k
  linarith

/-- Pairwise variance identity for any probability distribution `p` (`∑ p_k = 1`). -/
lemma variance_eq_half_double_sum {d : Type} [Fintype d]
    (p x : d → ℝ) (hsum : ∑ k : d, p k = 1) :
    (∑ k : d, p k * (x k) ^ 2) - (∑ k : d, p k * x k) ^ 2 =
      (1 / 2 : ℝ) * ∑ k : d, ∑ l : d, p k * p l * (x k - x l) ^ 2 := by
  have hexp : ∑ k : d, ∑ l : d, p k * p l * (x k - x l) ^ 2 =
      2 * ((∑ k : d, p k * (x k) ^ 2) - (∑ k : d, p k * x k) ^ 2) := by
    have hsplit : ∀ k l : d, p k * p l * (x k - x l) ^ 2 =
        p l * (p k * (x k) ^ 2) + p k * (p l * (x l) ^ 2) - 2 * ((p k * x k) * (p l * x l)) :=
      fun k l => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hsum, one_mul]
    ring
  linarith

/-- **Spectral Lipschitz variance inequality (`app_keep.tex:270–271`):**
    If `(f(λ_k) - f(λ_l))^2 ≤ L * (g(λ_k) - g(λ_l))^2` on the eigenvalues of `A`, then
    `Var_ω(f(A)) ≤ L * Var_ω(g(A))` for every quantum state `ω`. -/
lemma var_hermitianFunc_le {d : Type} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) (ω : MState d) (f g : ℝ → ℝ) {L : ℝ}
    (hLip : ∀ k l : d,
      (f (A.H.eigenvalues k) - f (A.H.eigenvalues l)) ^ 2 ≤
        L * (g (A.H.eigenvalues k) - g (A.H.eigenvalues l)) ^ 2) :
    ω.exp_val (hermitianFunc A f ^ 2) - (ω.exp_val (hermitianFunc A f)) ^ 2 ≤
      L * (ω.exp_val (hermitianFunc A g ^ 2) - (ω.exp_val (hermitianFunc A g)) ^ 2) := by
  set U : Matrix d d ℂ := (A.H.eigenvectorUnitary : Matrix d d ℂ)
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp A.H.eigenvectorUnitary.2
  let ρU : Matrix d d ℂ := Uᴴ * ω.m * U
  have hρU_psd : ρU.PosSemidef := by
    simpa [ρU, Matrix.conjTranspose_conjTranspose] using
      (HermitianMat.zero_le_iff.mp ω.nonneg).mul_mul_conjTranspose_same Uᴴ
  let p : d → ℝ := fun k => (ρU k k).re
  have hp_nn : ∀ k : d, 0 ≤ p k := fun k => by
    have hdiag : 0 ≤ ρU k k := hρU_psd.diag_nonneg
    exact (Complex.le_def.mp hdiag).1
  have hp_sum : ∑ k : d, p k = 1 := by
    have htr : ρU.trace = 1 := by
      dsimp [ρU]
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
      have htr_m : ω.m.trace = 1 := by
        have h : (ω.M.trace : ℂ) = ω.m.trace := by simp
        rw [← h, ω.tr]; simp
      exact htr_m
    have hre := congrArg Complex.re htr
    simpa [p, Matrix.trace, Matrix.diag_apply, Complex.re_sum] using hre
  have hexp_val : ∀ h : ℝ → ℝ, ω.exp_val (hermitianFunc A h) =
      ∑ k : d, p k * h (A.H.eigenvalues k) := by
    intro h
    change Complex.re (ω.m * (U * Matrix.diagonal (fun k => (h (A.H.eigenvalues k) : ℂ)) * Uᴴ)).trace = _
    have htr : (ω.m * (U * Matrix.diagonal (fun k => (h (A.H.eigenvalues k) : ℂ)) * Uᴴ)).trace =
        (ρU * Matrix.diagonal (fun k => (h (A.H.eigenvalues k) : ℂ))).trace := by
      dsimp [ρU]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]
    rw [htr, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, p]
  rw [hermitianFunc_sq, hermitianFunc_sq, hexp_val, hexp_val, hexp_val, hexp_val]
  rw [variance_eq_half_double_sum p (fun k => f (A.H.eigenvalues k)) hp_sum,
    variance_eq_half_double_sum p (fun k => g (A.H.eigenvalues k)) hp_sum]
  have hsum : ∑ k : d, ∑ l : d, p k * p l * (f (A.H.eigenvalues k) - f (A.H.eigenvalues l)) ^ 2 ≤
      L * ∑ k : d, ∑ l : d, p k * p l * (g (A.H.eigenvalues k) - g (A.H.eigenvalues l)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hpp : 0 ≤ p k * p l := mul_nonneg (hp_nn k) (hp_nn l)
    have h1 := mul_le_mul_of_nonneg_left (hLip k l) hpp
    linarith
  linarith

/-- Variance of a finite sum of Hermitian observables satisfies
    `Var_ω(∑_i X_i) ≤ M * ∑_i Var_ω(X_i)` by operator convexity `∑_{i,j} (X_i - X_j)^2 ≥ 0`. -/
lemma var_finset_sum_le {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (X : Fin M → HermitianMat d ℂ) (ω : MState d) :
    ω.exp_val ((∑ i : Fin M, X i) ^ 2) - (ω.exp_val (∑ i : Fin M, X i)) ^ 2 ≤
      (M : ℝ) * ∑ i : Fin M, (ω.exp_val (X i ^ 2) - (ω.exp_val (X i)) ^ 2) := by
  let Xc : Fin M → HermitianMat d ℂ := fun i => X i - (ω.exp_val (X i)) • (1 : HermitianMat d ℂ)
  have hXc_mean : ∀ i : Fin M, ω.exp_val (Xc i) = 0 := fun i => by
    change ⟪ω.M, X i - (ω.exp_val (X i)) • 1⟫ = 0
    rw [inner_sub_right, real_inner_smul_right]
    have h1 : ⟪ω.M, (1 : HermitianMat d ℂ)⟫ = 1 := by simp
    rw [h1, mul_one]; exact sub_self _
  have hXc_sq : ∀ i : Fin M, ω.exp_val (Xc i ^ 2) = ω.exp_val (X i ^ 2) - (ω.exp_val (X i)) ^ 2 := by
    intro i
    have hmat : Xc i ^ 2 = X i ^ 2 - (2 * ω.exp_val (X i)) • X i + ((ω.exp_val (X i)) ^ 2) • 1 := by
      ext a b
      simp only [Xc, HermitianMat.mat_pow, sq, HermitianMat.mat_sub, HermitianMat.mat_add,
        HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      ring
    rw [hmat]
    change ⟪ω.M, X i ^ 2 - (2 * ω.exp_val (X i)) • X i + ((ω.exp_val (X i)) ^ 2) • 1⟫ = _
    rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    have h1 : ⟪ω.M, (1 : HermitianMat d ℂ)⟫ = 1 := by simp
    rw [h1, mul_one]
    change ω.exp_val (X i ^ 2) - 2 * ω.exp_val (X i) * ω.exp_val (X i) + ω.exp_val (X i) ^ 2 = _
    ring
  have hsum_c : (∑ i : Fin M, X i) - (ω.exp_val (∑ i : Fin M, X i)) • (1 : HermitianMat d ℂ) =
      ∑ i : Fin M, Xc i := by
    have hlin : ω.exp_val (∑ i : Fin M, X i) = ∑ i : Fin M, ω.exp_val (X i) := by
      change ⟪ω.M, ∑ i : Fin M, X i⟫ = _
      rw [inner_sum]; rfl
    rw [hlin, Finset.sum_smul, ← Finset.sum_sub_distrib]
  have hsum_var : ω.exp_val ((∑ i : Fin M, X i) ^ 2) - (ω.exp_val (∑ i : Fin M, X i)) ^ 2 =
      ω.exp_val ((∑ i : Fin M, Xc i) ^ 2) := by
    rw [← hsum_c]
    set S : HermitianMat d ℂ := ∑ i : Fin M, X i
    have hmat : (S - (ω.exp_val S) • 1) ^ 2 = S ^ 2 - (2 * ω.exp_val S) • S + ((ω.exp_val S) ^ 2) • 1 := by
      ext a b
      simp only [HermitianMat.mat_pow, sq, HermitianMat.mat_sub, HermitianMat.mat_add,
        HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      ring
    rw [hmat]
    change _ = ⟪ω.M, S ^ 2 - (2 * ω.exp_val S) • S + ((ω.exp_val S) ^ 2) • 1⟫
    rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    have h1 : ⟪ω.M, (1 : HermitianMat d ℂ)⟫ = 1 := by simp
    rw [h1, mul_one]
    change _ = ω.exp_val (S ^ 2) - 2 * ω.exp_val S * ω.exp_val S + ω.exp_val S ^ 2
    ring
  have hdiff_op : ∑ i : Fin M, ∑ j : Fin M, (Xc i - Xc j) ^ 2 =
      (2 : ℝ) • ((M : ℝ) • (∑ i : Fin M, Xc i ^ 2) - (∑ i : Fin M, Xc i) ^ 2) := by
    apply hermitianMat_ext
    rw [HermitianMat.mat_finset_sum]
    simp_rw [HermitianMat.mat_finset_sum, HermitianMat.mat_pow, sq, HermitianMat.mat_sub,
      Matrix.sub_mul, Matrix.mul_sub]
    have hexp : ∀ i : Fin M,
        ∑ j : Fin M, ((Xc i).mat * (Xc i).mat - (Xc i).mat * (Xc j).mat -
          ((Xc j).mat * (Xc i).mat - (Xc j).mat * (Xc j).mat)) =
        (M : ℂ) • ((Xc i).mat * (Xc i).mat) - (Xc i).mat * (∑ j : Fin M, (Xc j).mat) -
          (∑ j : Fin M, (Xc j).mat) * (Xc i).mat + ∑ j : Fin M, (Xc j).mat * (Xc j).mat := by
      intro i
      ext a b
      simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_sum, Finset.sum_mul, smul_eq_mul]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    simp_rw [hexp]
    ext a b
    simp only [HermitianMat.mat_smul, HermitianMat.mat_sub, HermitianMat.mat_finset_sum,
      HermitianMat.mat_pow, sq, Matrix.sum_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul_sum : ((∑ i : Fin M, (Xc i).mat) * (∑ j : Fin M, (Xc j).mat)) a b =
        ∑ i : Fin M, ((Xc i).mat * ∑ j : Fin M, (Xc j).mat) a b := by
      rw [Finset.sum_mul, Matrix.sum_apply]
    have hsum_mul : ((∑ j : Fin M, (Xc j).mat) * (∑ i : Fin M, (Xc i).mat)) a b =
        ∑ i : Fin M, ((∑ j : Fin M, (Xc j).mat) * (Xc i).mat) a b := by
      rw [Matrix.mul_sum, Matrix.sum_apply]
    rw [← hmul_sum, ← hsum_mul, ← Finset.mul_sum]
    push_cast; ring
  have hnonneg : 0 ≤ ω.exp_val (∑ i : Fin M, ∑ j : Fin M, (Xc i - Xc j) ^ 2) := by
    refine MState.exp_val_nonneg ω ?_
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_finset_sum]
    refine Finset.sum_induction _ (fun A : Matrix d d ℂ => A.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun i _ => ?_
    rw [HermitianMat.mat_finset_sum]
    refine Finset.sum_induction _ (fun A : Matrix d d ℂ => A.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun j _ => ?_
    rw [HermitianMat.mat_pow, sq]
    simpa [(Xc i - Xc j).H] using Matrix.posSemidef_conjTranspose_mul_self (Xc i - Xc j).mat
  rw [hdiff_op] at hnonneg
  change 0 ≤ ⟪ω.M, (2 : ℝ) • ((M : ℝ) • (∑ i : Fin M, Xc i ^ 2) - (∑ i : Fin M, Xc i) ^ 2)⟫ at hnonneg
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, inner_sum] at hnonneg
  have htr_sum : ∑ i : Fin M, ⟪ω.M, Xc i ^ 2⟫ = ∑ i : Fin M, (ω.exp_val (X i ^ 2) - (ω.exp_val (X i)) ^ 2) :=
    Finset.sum_congr rfl fun i _ => hXc_sq i
  rw [htr_sum] at hnonneg
  rw [hsum_var]
  change 0 ≤ 2 * ((M : ℝ) * ∑ i : Fin M, (ω.exp_val (X i ^ 2) - (ω.exp_val (X i)) ^ 2) -
    ω.exp_val ((∑ i : Fin M, Xc i) ^ 2)) at hnonneg
  linarith

open scoped Matrix.Norms.L2Operator in
/-- **Optional linear field (`eq:circle`, `app_keep.tex:262–278`):**
    For `M ≥ 1` Hermitian observables `Rbar_i` with `‖Rbar_i‖ ≤ 1/2`, define
    `U_i = Rbar_i + (1/2) I`, `S̃_i = (2 √M)⁻¹ U_i`, `D = ∑_i S̃_i^2`, and
    `S̃_* = √(I - D)`. Then:
    1. `0 ≤ S̃_i`, `0 ≤ S̃_*`, `0 ≤ D ≤ (1/4) I`, and `∑_i S̃_i^2 + S̃_*^2 = I`;
    2. `Var_ω(S̃_*) ≤ Var_ω(D) / 3 ≤ (1 / (48 M)) ∑_i Var_ω(U_i^2) ≤ W / (12 M)`
       where `W = regVarSum Rbar ω`;
    3. Rescaling the `M + 1` tests by `2 √M` increases total variance by at most a
       factor `4 / 3`: `(4 M) * (∑_i Var_ω(S̃_i) + Var_ω(S̃_*)) ≤ (4 / 3) * W`. -/
theorem optional_linear_field_variance {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hM : 1 ≤ M) (Rbar : Fin M → HermitianMat d ℂ)
    (hR_norm : ∀ i : Fin M, ‖(Rbar i).mat‖ ≤ 1 / 2)
    (ω : MState d) :
    let U : Fin M → HermitianMat d ℂ := fun i => Rbar i + (1 / 2 : ℝ) • 1
    let Stilde : Fin M → HermitianMat d ℂ := fun i => (1 / (2 * Real.sqrt (M : ℝ))) • U i
    let D : HermitianMat d ℂ := ∑ i : Fin M, Stilde i ^ 2
    let Sstar : HermitianMat d ℂ := hermitianFunc D (fun x => Real.sqrt (1 - x))
    let W : ℝ := regVarSum Rbar ω
    let varOp : HermitianMat d ℂ → ℝ := fun A => ω.exp_val (A ^ 2) - (ω.exp_val A) ^ 2
    (∀ i : Fin M, 0 ≤ Stilde i) ∧
    (0 ≤ Sstar) ∧
    (0 ≤ D ∧ D ≤ (1 / 4 : ℝ) • 1) ∧
    (∑ i : Fin M, Stilde i ^ 2) + Sstar ^ 2 = 1 ∧
    varOp Sstar ≤ varOp D / 3 ∧
    varOp D / 3 ≤ (1 / (48 * (M : ℝ))) * ∑ i : Fin M, varOp (U i ^ 2) ∧
    (1 / (48 * (M : ℝ))) * ∑ i : Fin M, varOp (U i ^ 2) ≤ W / (12 * (M : ℝ)) ∧
    (4 * (M : ℝ)) * ((∑ i : Fin M, varOp (Stilde i)) + varOp Sstar) ≤ (4 / 3 : ℝ) * W := by
  intro U Stilde D Sstar W varOp
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hsqM_pos : (0 : ℝ) < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hU_bd : ∀ i : Fin M, (0 : HermitianMat d ℂ) ≤ U i ∧ U i ≤ 1 := by
    intro i
    have ⟨hlo, hhi⟩ := hermitian_bounds_of_l2_opNorm (Rbar i)
    constructor
    · rw [HermitianMat.zero_le_iff]
      have h1 : (U i).mat = (Rbar i + ‖(Rbar i).mat‖ • (1 : HermitianMat d ℂ)).mat +
          (((1 / 2 - ‖(Rbar i).mat‖ : ℝ) : ℂ)) • (1 : Matrix d d ℂ) := by
        ext a b
        simp only [U, HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one,
          Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
        push_cast; ring
      rw [h1]
      have hp1 : (Rbar i + ‖(Rbar i).mat‖ • (1 : HermitianMat d ℂ)).mat.PosSemidef := by
        have h := HermitianMat.le_iff.mp hlo
        have heq : (Rbar i - -‖(Rbar i).mat‖ • (1 : HermitianMat d ℂ)).mat =
            (Rbar i + ‖(Rbar i).mat‖ • (1 : HermitianMat d ℂ)).mat := by
          ext a b; simp
        rwa [← heq]
      exact hp1.add (Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr (hR_norm i)))
    · rw [HermitianMat.le_iff]
      have h1 : ((1 : HermitianMat d ℂ) - U i).mat = (‖(Rbar i).mat‖ • (1 : HermitianMat d ℂ) - Rbar i).mat +
          (((1 / 2 - ‖(Rbar i).mat‖ : ℝ) : ℂ)) • (1 : Matrix d d ℂ) := by
        ext a b
        simp only [U, HermitianMat.mat_sub, HermitianMat.mat_add, HermitianMat.mat_smul,
          HermitianMat.mat_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Complex.real_smul]
        push_cast; ring
      rw [h1]
      exact (HermitianMat.le_iff.mp hhi).add
        (Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr (hR_norm i)))
  have hStilde_nn : ∀ i : Fin M, 0 ≤ Stilde i := fun i => by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul]
    have hsc : (1 / (2 * Real.sqrt (M : ℝ))) • (U i).mat =
        (((1 / (2 * Real.sqrt (M : ℝ)) : ℝ) : ℂ)) • (U i).mat := by
      ext a b; simp [Complex.real_smul]
    rw [hsc]
    exact (HermitianMat.zero_le_iff.mp (hU_bd i).1).smul (by exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.sqrt (M : ℝ))))
  have hStilde_sq : ∀ i : Fin M, Stilde i ^ 2 = (1 / (4 * (M : ℝ))) • (U i ^ 2) := fun i => by
    apply hermitianMat_ext
    rw [HermitianMat.mat_pow, sq, HermitianMat.mat_smul, HermitianMat.mat_smul,
      HermitianMat.mat_pow, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
    field_simp [hsqM_pos.ne', hM_pos.ne']
    nlinarith [hsq]
  have hU_sq_le1 : ∀ i : Fin M, U i ^ 2 ≤ 1 := fun i => by
    have hUi_eig : ∀ k : d, 0 ≤ (U i).H.eigenvalues k ∧ (U i).H.eigenvalues k ≤ 1 := fun k =>
      ⟨(HermitianMat.zero_le_iff.mp (hU_bd i).1).eigenvalues_nonneg k,
        eigenvalues_le_of_le_smul_one (by simpa using (hU_bd i).2) k⟩
    have h1 : (1 : HermitianMat d ℂ) - U i ^ 2 = hermitianFunc (U i) (fun x => 1 - x ^ 2) := by
      rw [hermitianFunc_sub, hermitianFunc_const, one_smul, ← hermitianFunc_sq,
        show hermitianFunc (U i) (fun x => x) = U i from hermitianFunc_id (U i)]
    rw [← sub_nonneg, h1]
    exact hermitianFunc_nonneg (U i) _ fun k => by
      have ⟨h0, h1'⟩ := hUi_eig k; nlinarith
  have hD_nn : 0 ≤ D := by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_finset_sum]
    refine Finset.sum_induction _ (fun A : Matrix d d ℂ => A.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun i _ => ?_
    rw [HermitianMat.mat_pow, sq]
    simpa [(Stilde i).H] using Matrix.posSemidef_conjTranspose_mul_self (Stilde i).mat
  have hD_le : D ≤ (1 / 4 : ℝ) • (1 : HermitianMat d ℂ) := by
    have hsum_le : ∑ i : Fin M, Stilde i ^ 2 ≤ ∑ _i : Fin M, (1 / (4 * (M : ℝ))) • (1 : HermitianMat d ℂ) := by
      rw [← sub_nonneg]
      have hdiff : (∑ _i : Fin M, (1 / (4 * (M : ℝ))) • (1 : HermitianMat d ℂ)) - ∑ i : Fin M, Stilde i ^ 2 =
          ∑ i : Fin M, (1 / (4 * (M : ℝ))) • ((1 : HermitianMat d ℂ) - U i ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [hStilde_sq i, smul_sub]
      rw [hdiff, HermitianMat.zero_le_iff, HermitianMat.mat_finset_sum]
      refine Finset.sum_induction _ (fun A : Matrix d d ℂ => A.PosSemidef)
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun i _ => ?_
      rw [HermitianMat.mat_smul]
      have hsc : (1 / (4 * (M : ℝ))) • ((1 : HermitianMat d ℂ) - U i ^ 2).mat =
          (((1 / (4 * (M : ℝ)) : ℝ) : ℂ)) • ((1 : HermitianMat d ℂ) - U i ^ 2).mat := by
        ext a b; simp [Complex.real_smul]
      rw [hsc]
      exact (HermitianMat.le_iff.mp (hU_sq_le1 i)).smul (by exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / (4 * (M : ℝ))))
    have hrhs : ∑ _i : Fin M, (1 / (4 * (M : ℝ))) • (1 : HermitianMat d ℂ) = (1 / 4 : ℝ) • 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1; field_simp [hM_pos.ne']
    rwa [hrhs] at hsum_le
  have hD_eig : ∀ k : d, 0 ≤ D.H.eigenvalues k ∧ D.H.eigenvalues k ≤ 1 / 4 := fun k =>
    ⟨(HermitianMat.zero_le_iff.mp hD_nn).eigenvalues_nonneg k,
      eigenvalues_le_of_le_smul_one hD_le k⟩
  have hSstar_nn : 0 ≤ Sstar :=
    hermitianFunc_nonneg D _ fun _ => Real.sqrt_nonneg _
  have hsum_sq_one : D + Sstar ^ 2 = 1 := by
    have hsq : Sstar ^ 2 = (1 : HermitianMat d ℂ) - D := by
      dsimp [Sstar]
      rw [hermitianFunc_sq]
      have hcongr : hermitianFunc D (fun x => Real.sqrt (1 - x) ^ 2) = hermitianFunc D (fun x => 1 - x) :=
        hermitianFunc_congr D fun k => Real.sq_sqrt (by linarith [(hD_eig k).2])
      rw [hcongr, hermitianFunc_sub, hermitianFunc_const, one_smul,
        show hermitianFunc D (fun x => x) = D from hermitianFunc_id D]
    rw [hsq, add_sub_cancel]
  -- Step 1: `Var(S̃_*) ≤ Var(D) / 3`
  have hvar_Sstar_D : varOp Sstar ≤ varOp D / 3 := by
    have hLip : ∀ k l : d,
        (Real.sqrt (1 - D.H.eigenvalues k) - Real.sqrt (1 - D.H.eigenvalues l)) ^ 2 ≤
          (1 / 3 : ℝ) * (id (D.H.eigenvalues k) - id (D.H.eigenvalues l)) ^ 2 := by
      intro k l
      have hk := hD_eig k
      have hl := hD_eig l
      have h34k : Real.sqrt (3 / 4 : ℝ) ≤ Real.sqrt (1 - D.H.eigenvalues k) :=
        Real.sqrt_le_sqrt (by linarith)
      have h34l : Real.sqrt (3 / 4 : ℝ) ≤ Real.sqrt (1 - D.H.eigenvalues l) :=
        Real.sqrt_le_sqrt (by linarith)
      have hsum_ge : 2 * Real.sqrt (3 / 4 : ℝ) ≤
          Real.sqrt (1 - D.H.eigenvalues k) + Real.sqrt (1 - D.H.eigenvalues l) := by linarith
      have hsum_sq : (3 : ℝ) ≤ (Real.sqrt (1 - D.H.eigenvalues k) + Real.sqrt (1 - D.H.eigenvalues l)) ^ 2 := by
        have h1 : (2 * Real.sqrt (3 / 4 : ℝ)) ^ 2 = 3 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)]; norm_num
        nlinarith [Real.sqrt_nonneg (3 / 4 : ℝ), hsum_ge, h1]
      have hdiff_id : (Real.sqrt (1 - D.H.eigenvalues k) - Real.sqrt (1 - D.H.eigenvalues l)) *
          (Real.sqrt (1 - D.H.eigenvalues k) + Real.sqrt (1 - D.H.eigenvalues l)) =
          D.H.eigenvalues l - D.H.eigenvalues k := by
        have hsk : Real.sqrt (1 - D.H.eigenvalues k) ^ 2 = 1 - D.H.eigenvalues k :=
          Real.sq_sqrt (by linarith)
        have hsl : Real.sqrt (1 - D.H.eigenvalues l) ^ 2 = 1 - D.H.eigenvalues l :=
          Real.sq_sqrt (by linarith)
        nlinarith
      have hprod_sq : (Real.sqrt (1 - D.H.eigenvalues k) - Real.sqrt (1 - D.H.eigenvalues l)) ^ 2 *
          (Real.sqrt (1 - D.H.eigenvalues k) + Real.sqrt (1 - D.H.eigenvalues l)) ^ 2 =
          (D.H.eigenvalues k - D.H.eigenvalues l) ^ 2 := by
        calc _ = ((Real.sqrt (1 - D.H.eigenvalues k) - Real.sqrt (1 - D.H.eigenvalues l)) *
              (Real.sqrt (1 - D.H.eigenvalues k) + Real.sqrt (1 - D.H.eigenvalues l))) ^ 2 := by ring
          _ = (D.H.eigenvalues l - D.H.eigenvalues k) ^ 2 := by rw [hdiff_id]
          _ = (D.H.eigenvalues k - D.H.eigenvalues l) ^ 2 := by ring
      have hnn := sq_nonneg (Real.sqrt (1 - D.H.eigenvalues k) - Real.sqrt (1 - D.H.eigenvalues l))
      simp only [id_eq]
      nlinarith
    have h := var_hermitianFunc_le D ω (fun x => Real.sqrt (1 - x)) id hLip
    rw [hermitianFunc_id] at h
    dsimp [varOp, Sstar]
    linarith
  -- Step 2: `Var(D) / 3 ≤ (1 / (48 M)) ∑_i Var(U_i^2)`
  have hvar_D_U2 : varOp D / 3 ≤ (1 / (48 * (M : ℝ))) * ∑ i : Fin M, varOp (U i ^ 2) := by
    have hsum := var_finset_sum_le (fun i => Stilde i ^ 2) ω
    have hscale : ∀ i : Fin M, varOp (Stilde i ^ 2) = (1 / (4 * (M : ℝ))) ^ 2 * varOp (U i ^ 2) := by
      intro i
      rw [hStilde_sq i]
      dsimp [varOp]
      have hsq_smul : ((1 / (4 * (M : ℝ))) • (U i ^ 2)) ^ 2 =
          ((1 / (4 * (M : ℝ))) ^ 2) • ((U i ^ 2) ^ 2) := by
        ext a b
        simp only [HermitianMat.mat_pow, sq, HermitianMat.mat_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_apply, Complex.real_smul, Complex.ofReal_mul]
        ring
      rw [hsq_smul]
      change ⟪ω.M, ((1 / (4 * (M : ℝ))) ^ 2) • (U i ^ 2) ^ 2⟫ -
          (⟪ω.M, (1 / (4 * (M : ℝ))) • (U i ^ 2)⟫) ^ 2 = _
      rw [real_inner_smul_right, real_inner_smul_right]
      change _ = (1 / (4 * (M : ℝ))) ^ 2 * (⟪ω.M, (U i ^ 2) ^ 2⟫ - (⟪ω.M, U i ^ 2⟫) ^ 2)
      ring
    have hvarD : varOp D ≤ (1 / (16 * (M : ℝ))) * ∑ i : Fin M, varOp (U i ^ 2) := by
      calc varOp D
          ≤ (M : ℝ) * ∑ i : Fin M, varOp (Stilde i ^ 2) := hsum
        _ = (M : ℝ) * ∑ i : Fin M, ((1 / (4 * (M : ℝ))) ^ 2 * varOp (U i ^ 2)) := by
            congr 1; exact Finset.sum_congr rfl fun i _ => hscale i
        _ = ((M : ℝ) * (1 / (4 * (M : ℝ))) ^ 2) * ∑ i : Fin M, varOp (U i ^ 2) := by
            rw [← Finset.mul_sum, mul_assoc]
        _ = (1 / (16 * (M : ℝ))) * ∑ i : Fin M, varOp (U i ^ 2) := by
            congr 1; field_simp [hM_pos.ne']; ring
    linarith [show (1 / (16 * (M : ℝ))) * (∑ i : Fin M, varOp (U i ^ 2)) / 3 =
      (1 / (48 * (M : ℝ))) * ∑ i : Fin M, varOp (U i ^ 2) by ring]
  -- Step 3: `Var(U_i^2) ≤ 4 Var(U_i)` hence `(1 / (48 M)) ∑_i Var(U_i^2) ≤ W / (12 M)`
  have hvar_U2_W : (1 / (48 * (M : ℝ))) * ∑ i : Fin M, varOp (U i ^ 2) ≤ W / (12 * (M : ℝ)) := by
    have hUi_le : ∀ i : Fin M, varOp (U i ^ 2) ≤ 4 * varOp (U i) := by
      intro i
      have hUi_eig : ∀ k : d, 0 ≤ (U i).H.eigenvalues k ∧ (U i).H.eigenvalues k ≤ 1 := fun k =>
        ⟨(HermitianMat.zero_le_iff.mp (hU_bd i).1).eigenvalues_nonneg k,
          eigenvalues_le_of_le_smul_one (by simpa using (hU_bd i).2) k⟩
      have hLip : ∀ k l : d,
          ((U i).H.eigenvalues k ^ 2 - (U i).H.eigenvalues l ^ 2) ^ 2 ≤
            4 * (id ((U i).H.eigenvalues k) - id ((U i).H.eigenvalues l)) ^ 2 := by
        intro k l
        have ⟨hk0, hk1⟩ := hUi_eig k
        have ⟨hl0, hl1⟩ := hUi_eig l
        simp only [id_eq]
        have hsum_sq : ((U i).H.eigenvalues k + (U i).H.eigenvalues l) ^ 2 ≤ 4 := by nlinarith
        have hfac : ((U i).H.eigenvalues k ^ 2 - (U i).H.eigenvalues l ^ 2) ^ 2 =
            ((U i).H.eigenvalues k + (U i).H.eigenvalues l) ^ 2 *
              ((U i).H.eigenvalues k - (U i).H.eigenvalues l) ^ 2 := by ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg _)
      have h := var_hermitianFunc_le (U i) ω (fun x => x ^ 2) id hLip
      have hsq_eq : hermitianFunc (U i) (fun x => x ^ 2) = U i ^ 2 := by
        change hermitianFunc (U i) (fun x => (id x) ^ 2) = U i ^ 2
        rw [← hermitianFunc_sq (U i) id, hermitianFunc_id]
      rw [hsq_eq, hermitianFunc_id] at h
      dsimp [varOp]
      exact h
    have hsumU : ∑ i : Fin M, varOp (U i) = W := by
      simpa [varOp, regVarSum, U, W] using shift_preserves_regVarSum Rbar (fun _ => 1 / 2) ω
    calc (1 / (48 * (M : ℝ))) * ∑ i : Fin M, varOp (U i ^ 2)
        ≤ (1 / (48 * (M : ℝ))) * ∑ i : Fin M, (4 * varOp (U i)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hUi_le i) (by positivity)
      _ = (4 / (48 * (M : ℝ))) * ∑ i : Fin M, varOp (U i) := by rw [← Finset.mul_sum]; ring
      _ = W / (12 * (M : ℝ)) := by rw [hsumU]; field_simp [hM_pos.ne']; ring
  -- Step 4: Total rescaled variance `(4 M) (∑ Var(S̃_i) + Var(S̃_*)) ≤ (4 / 3) W`
  have hsum_Stilde : ∑ i : Fin M, varOp (Stilde i) = W / (4 * (M : ℝ)) := by
    have hscale : ∀ i : Fin M, varOp (Stilde i) = (1 / (4 * (M : ℝ))) * varOp (U i) := by
      intro i
      dsimp [varOp]
      rw [hStilde_sq i]
      change ⟪ω.M, (1 / (4 * (M : ℝ))) • (U i ^ 2)⟫ -
          (⟪ω.M, (1 / (2 * Real.sqrt (M : ℝ))) • U i⟫) ^ 2 = _
      rw [real_inner_smul_right, real_inner_smul_right, mul_pow]
      have hcoef : (1 / (2 * Real.sqrt (M : ℝ))) ^ 2 = 1 / (4 * (M : ℝ)) := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hM_pos.le]; ring
      rw [hcoef]
      change _ = (1 / (4 * (M : ℝ))) * (⟪ω.M, U i ^ 2⟫ - (⟪ω.M, U i⟫) ^ 2)
      ring
    have hsumU : ∑ i : Fin M, varOp (U i) = W := by
      simpa [varOp, regVarSum, U, W] using shift_preserves_regVarSum Rbar (fun _ => 1 / 2) ω
    calc ∑ i : Fin M, varOp (Stilde i)
        = ∑ i : Fin M, ((1 / (4 * (M : ℝ))) * varOp (U i)) :=
          Finset.sum_congr rfl fun i _ => hscale i
      _ = (1 / (4 * (M : ℝ))) * ∑ i : Fin M, varOp (U i) := by rw [← Finset.mul_sum]
      _ = W / (4 * (M : ℝ)) := by rw [hsumU]; ring
  have hrescaled : (4 * (M : ℝ)) * ((∑ i : Fin M, varOp (Stilde i)) + varOp Sstar) ≤ (4 / 3 : ℝ) * W := by
    have hSstar_W : varOp Sstar ≤ W / (12 * (M : ℝ)) :=
      hvar_Sstar_D.trans (hvar_D_U2.trans hvar_U2_W)
    rw [hsum_Stilde]
    calc (4 * (M : ℝ)) * (W / (4 * (M : ℝ)) + varOp Sstar)
        ≤ (4 * (M : ℝ)) * (W / (4 * (M : ℝ)) + W / (12 * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (4 / 3 : ℝ) * W := by field_simp [hM_pos.ne']; ring
  exact ⟨hStilde_nn, hSstar_nn, ⟨hD_nn, hD_le⟩, hsum_sq_one,
    hvar_Sstar_D, hvar_D_U2, hvar_U2_W, hrescaled⟩

/-! ### 4.2 Mixed-State Unitary-Orbit Uncertainty & Sharpness of `1 - 2/B` (App. B.4) -/

/-- A multi-qubit Pauli string is real (symmetric) iff it has an even number of `Y` factors. -/
def isRealPauli {n : ℕ} (P : PauliString n) : Bool :=
  (Finset.univ.filter (fun j : Fin n => P j = .Y)).card % 2 == 0

/-- Subtype of all real `n`-qubit Pauli strings. -/
abbrev RealPauliIdx (n : ℕ) : Type := {P : PauliString n // isRealPauli P = true}

lemma pauli1Mat_transpose (p : Pauli1) :
    (pauli1Mat p)ᵀ = if p = .Y then -pauli1Mat p else pauli1Mat p := by
  cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z]

lemma pauliMat_transpose {n : ℕ} (P : PauliString n) :
    (pauliMat P)ᵀ = if isRealPauli P then pauliMat P else -pauliMat P := by
  ext x y
  simp only [Matrix.transpose_apply, pauliMat_apply]
  have hsite : ∀ j : Fin n, pauli1Mat (P j) (y j) (x j) =
      (if P j = .Y then (-1 : ℂ) else 1) * pauli1Mat (P j) (x j) (y j) := by
    intro j
    have h := congrFun₂ (pauli1Mat_transpose (P j)) (x j) (y j)
    cases hP : P j <;> simp_all
  simp_rw [hsite, Finset.prod_mul_distrib]
  have hsign : (∏ j : Fin n, if P j = .Y then (-1 : ℂ) else 1) =
      (-1 : ℂ) ^ (Finset.univ.filter (fun j : Fin n => P j = .Y)).card := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [hsign]
  set k : ℕ := (Finset.univ.filter (fun j : Fin n => P j = .Y)).card
  by_cases hk : k % 2 = 0
  · have hreal : isRealPauli P = true := by simp [isRealPauli, k, hk]
    have heven : Even k := Nat.even_iff.mpr hk
    simp [hreal, Even.neg_one_pow heven]
  · have hodd : k % 2 = 1 := by omega
    have hreal : isRealPauli P = false := by simp [isRealPauli, k, hodd]
    have hodd' : Odd k := Nat.odd_iff.mpr hodd
    simp [hreal, Odd.neg_one_pow hodd']

lemma pauliMat_diag_zero_of_nonreal {n : ℕ} {P : PauliString n} (hP : isRealPauli P = false)
    (x : QubitVec n) : pauliMat P x x = 0 := by
  have h := congrFun₂ (pauliMat_transpose P) x x
  simp only [hP, Bool.false_eq_true, ↓reduceIte, Matrix.transpose_apply, Matrix.neg_apply] at h
  have h2 : (2 : ℂ) * pauliMat P x x = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Exact count of real `n`-qubit Pauli strings: `N = 2^n (2^n + 1) / 2` (`app_keep.tex:306`). -/
theorem card_realPaulis (n : ℕ) :
    (Finset.univ.filter (fun P : PauliString n => isRealPauli P = true)).card =
      2 ^ n * (2 ^ n + 1) / 2 := by
  induction n with
  | zero =>
    have hcard : (Finset.univ.filter (fun P : PauliString 0 => isRealPauli P = true)).card = 1 := by
      have hall : Finset.univ.filter (fun P : PauliString 0 => isRealPauli P = true) = Finset.univ := by
        ext P; simp [isRealPauli]
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; norm_num
    rw [hcard]; norm_num
  | succ m ih =>
    let e : PauliString (m + 1) ≃ Pauli1 × PauliString m :=
      { toFun := fun P => (P 0, fun i => P i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun P => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        right_inv := fun ⟨q, P⟩ => by ext <;> simp }
    have hparity : ∀ (q : Pauli1) (P : PauliString m),
        isRealPauli (Fin.cons q P) = if q = .Y then !isRealPauli P else isRealPauli P := by
      intro q P
      have hcard_eq : (Finset.univ.filter (fun j : Fin (m + 1) => Fin.cons (α := fun _ => Pauli1) q P j = Pauli1.Y)).card =
          (if q = .Y then 1 else 0) + (Finset.univ.filter (fun j : Fin m => P j = .Y)).card := by
        rw [Fin.card_filter_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        split_ifs <;> omega
      unfold isRealPauli
      rw [hcard_eq]
      split_ifs with hq
      · cases h : ((Finset.univ.filter (fun j : Fin m => P j = .Y)).card % 2 == 0)
        · simp at h; simp; omega
        · simp at h; simp; omega
      · simp
    have hbij : (Finset.univ.filter (fun P : PauliString (m + 1) => isRealPauli P = true)).card =
        (Finset.univ.filter (fun p : Pauli1 × PauliString m =>
          (if p.1 = .Y then !isRealPauli p.2 else isRealPauli p.2) = true)).card := by
      refine Finset.card_bij (fun P _ => e P) ?_ ?_ ?_
      · intro P hP
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
        have heq : Fin.cons (e P).1 (e P).2 = P := e.left_inv P
        rw [← hparity, heq]; exact hP
      · intro P₁ _ P₂ _ h; exact e.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e.symm p, ?_, e.right_inv p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp [e]; rw [hparity]; exact hp
    rw [hbij]
    -- Partition by `p.1 : Pauli1`
    have hprod : (Finset.univ.filter (fun p : Pauli1 × PauliString m =>
        (if p.1 = .Y then !isRealPauli p.2 else isRealPauli p.2) = true)).card =
        ∑ q : Pauli1, (Finset.univ.filter (fun P : PauliString m =>
          (if q = .Y then !isRealPauli P else isRealPauli P) = true)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => (Finset.card_filter _ _).symm
    rw [hprod]
    have hsum4 : ∀ f : Pauli1 → ℕ, ∑ q : Pauli1, f q = f .I + f .X + f .Y + f .Z := fun f => by
      change (({Pauli1.I, .X, .Y, .Z} : Finset Pauli1).sum f) = _
      simp [add_assoc]
    rw [hsum4]
    have htot : (Finset.univ.filter (fun P : PauliString m => isRealPauli P = true)).card +
        (Finset.univ.filter (fun P : PauliString m => (!isRealPauli P) = true)).card = 4 ^ m := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun P : PauliString m => isRealPauli P = true))
          (Finset.univ.filter (fun P : PauliString m => (!isRealPauli P) = true)) := by
        rw [Finset.disjoint_filter]; intro P _ h1 h2; simp [h1] at h2
      have hunion : Finset.univ.filter (fun P : PauliString m => isRealPauli P = true) ∪
          Finset.univ.filter (fun P : PauliString m => (!isRealPauli P) = true) = Finset.univ := by
        ext P; simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin]
      have hP1 : Fintype.card Pauli1 = 4 := by decide
      rw [hP1]
    simp only [reduceCtorEq, ↓reduceIte]
    have h4m : 4 ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
    have heven1 : 2 ∣ 2 ^ m * (2 ^ m + 1) := by
      rcases Nat.even_or_odd (2 ^ m) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (2 ^ m + 1), by rw [hk]; ring⟩
      · exact ⟨(2 ^ m) * (k + 1), by rw [hk]; ring⟩
    have heven2 : 2 ∣ 2 ^ (m + 1) * (2 ^ (m + 1) + 1) := by
      exact ⟨2 ^ m * (2 ^ (m + 1) + 1), by rw [pow_succ]; ring⟩
    have h2lhs : 2 * (2 ^ m * (2 ^ m + 1) / 2) = 2 ^ m * (2 ^ m + 1) :=
      Nat.mul_div_cancel' heven1
    have h2rhs : 2 * (2 ^ (m + 1) * (2 ^ (m + 1) + 1) / 2) = 2 ^ (m + 1) * (2 ^ (m + 1) + 1) :=
      Nat.mul_div_cancel' heven2
    have hpow1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    set A := (Finset.univ.filter (fun P : PauliString m => isRealPauli P = true)).card
    set B := (Finset.univ.filter (fun P : PauliString m => (!isRealPauli P) = true)).card
    rw [h4m] at htot
    have h2A : 2 * A = 2 ^ m * (2 ^ m + 1) := by rw [ih]; exact h2lhs
    have h2eq : 2 * (A + A + B + A) = 2 * (2 ^ (m + 1) * (2 ^ (m + 1) + 1) / 2) := by
      rw [h2rhs, hpow1]
      have hAB : 2 * (A + A + B + A) = 2 * (A + B) + 2 * (2 * A) := by ring
      rw [hAB, htot, h2A]; ring
    omega

lemma card_realPauliIdx (n : ℕ) : Fintype.card (RealPauliIdx n) = 2 ^ n * (2 ^ n + 1) / 2 := by
  rw [Fintype.card_subtype, card_realPaulis]

/-- Canonical indexing `Fin (2^n (2^n + 1) / 2) ≃ RealPauliIdx n`. -/
def realPauliEquiv (n : ℕ) : Fin (2 ^ n * (2 ^ n + 1) / 2) ≃ RealPauliIdx n :=
  (Fintype.equivFinOfCardEq (card_realPauliIdx n)).symm

/-- All `N = 2^n (2^n + 1) / 2` real Pauli strings scaled by `1/2` (`app_keep.tex:306`). -/
def realPauliScaled (n : ℕ) : Fin (2 ^ n * (2 ^ n + 1) / 2) → HermitianMat (QubitVec n) ℂ :=
  fun i => (1 / 2 : ℝ) • pauliHerm (realPauliEquiv n i).1

/-- Single-qubit Pauli completeness (`∑_{p ∈ {I,X,Y,Z}} p ⊗ p = 2 SWAP`). -/
lemma sum_pauli1_prod_eq_swap (x₁ y₁ x₂ y₂ : Qubit) :
    ∑ p : Pauli1, pauli1Mat p x₁ y₁ * pauli1Mat p x₂ y₂ =
      (2 : ℂ) * (if x₁ = y₂ ∧ x₂ = y₁ then 1 else 0) := by
  have hsum4 : ∀ f : Pauli1 → ℂ, ∑ p : Pauli1, f p = f .I + f .X + f .Y + f .Z := fun f => by
    change (({Pauli1.I, .X, .Y, .Z} : Finset Pauli1).sum f) = _
    simp [add_assoc]
  rw [hsum4]
  fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;>
    simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z] <;> ring

/-- Multi-qubit Pauli completeness (`∑_P P ⊗ P = 2^n SWAP`, `app_keep.tex:319`). -/
theorem sum_pauli_prod_eq_swap {n : ℕ} (x₁ y₁ x₂ y₂ : QubitVec n) :
    ∑ P : PauliString n, pauliMat P x₁ y₁ * pauliMat P x₂ y₂ =
      (2 ^ n : ℂ) * (if x₁ = y₂ ∧ x₂ = y₁ then 1 else 0) := by
  simp only [pauliMat_apply, ← Finset.prod_mul_distrib]
  have hswap : (∑ P : PauliString n, ∏ i : Fin n, pauli1Mat (P i) (x₁ i) (y₁ i) * pauli1Mat (P i) (x₂ i) (y₂ i)) =
      ∏ i : Fin n, ∑ p : Pauli1, pauli1Mat p (x₁ i) (y₁ i) * pauli1Mat p (x₂ i) (y₂ i) := by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun (i : Fin n) (p : Pauli1) =>
        pauli1Mat p (x₁ i) (y₁ i) * pauli1Mat p (x₂ i) (y₂ i))).symm
  rw [hswap]
  simp_rw [sum_pauli1_prod_eq_swap, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  by_cases h : x₁ = y₂ ∧ x₂ = y₁
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin n, ¬ (x₁ i = y₂ i ∧ x₂ i = y₁ i) := by
      by_contra hall; push Not at hall
      exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Purity `p(ω) = Tr(ω^2)` of a quantum state `ω`. -/
def statePurity {d : Type} [Fintype d] [DecidableEq d] (ω : MState d) : ℝ :=
  ((ω.m * ω.m).trace).re

lemma statePurity_bounds {d : Type} [Fintype d] [DecidableEq d] (ω : MState d) :
    0 ≤ statePurity ω ∧ statePurity ω ≤ 1 := by
  set U : Matrix d d ℂ := (ω.M.H.eigenvectorUnitary : Matrix d d ℂ)
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp ω.M.H.eigenvectorUnitary.2
  have hUU' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp ω.M.H.eigenvectorUnitary.2
  have hdiag : ω.m = U * Matrix.diagonal (fun k => (ω.M.H.eigenvalues k : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using ω.M.H.spectral_theorem
  have hlam_nn : ∀ k : d, 0 ≤ ω.M.H.eigenvalues k := fun k =>
    (HermitianMat.zero_le_iff.mp ω.nonneg).eigenvalues_nonneg k
  have hlam_sum : ∑ k : d, ω.M.H.eigenvalues k = 1 := by
    have htr : (Matrix.diagonal (fun k => (ω.M.H.eigenvalues k : ℂ))).trace = 1 := by
      have h1 : (U * Matrix.diagonal (fun k => (ω.M.H.eigenvalues k : ℂ)) * Uᴴ).trace =
          (Matrix.diagonal (fun k => (ω.M.H.eigenvalues k : ℂ))).trace := by
        rw [Matrix.trace_mul_cycle, hUU', Matrix.one_mul]
      rw [← h1, ← hdiag]
      have htr_m : ω.m.trace = 1 := by
        have h : (ω.M.trace : ℂ) = ω.m.trace := by simp
        rw [← h, ω.tr]; simp
      exact htr_m
    have hre := congrArg Complex.re htr
    simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using hre
  have hpur : statePurity ω = ∑ k : d, (ω.M.H.eigenvalues k) ^ 2 := by
    dsimp [statePurity]
    have hsq : ω.m * ω.m = U * Matrix.diagonal (fun k => ((ω.M.H.eigenvalues k ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      rw [hdiag]
      calc (U * Matrix.diagonal (fun k => (ω.M.H.eigenvalues k : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun k => (ω.M.H.eigenvalues k : ℂ)) * Uᴴ)
          = U * Matrix.diagonal (fun k => (ω.M.H.eigenvalues k : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun k => (ω.M.H.eigenvalues k : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun k => (ω.M.H.eigenvalues k : ℂ)) *
            Matrix.diagonal (fun k => (ω.M.H.eigenvalues k : ℂ))) * Uᴴ := by
            rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.diagonal_mul_diagonal]; congr 2; ext k; simp [sq]
    rw [hsq, Matrix.trace_mul_cycle, hUU', Matrix.one_mul, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => by
      simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  rw [hpur]
  refine ⟨Finset.sum_nonneg fun k _ => sq_nonneg _, ?_⟩
  have hle1 : ∀ k : d, ω.M.H.eigenvalues k ≤ 1 := fun k => by
    rw [← hlam_sum]
    exact Finset.single_le_sum (fun j _ => hlam_nn j) (Finset.mem_univ k)
  calc ∑ k : d, (ω.M.H.eigenvalues k) ^ 2
      ≤ ∑ k : d, ω.M.H.eigenvalues k := Finset.sum_le_sum fun k _ => by
        nlinarith [hlam_nn k, hle1 k]
    _ = 1 := hlam_sum

/-- **Pauli Parseval identity (`app_keep.tex:313–314`):**
    `∑_{P : PauliString n} (Tr(ω P))^2 = 2^n * Tr(ω^2)`. -/
theorem pauli_parseval {n : ℕ} (ω : MState (QubitVec n)) :
    ∑ P : PauliString n, (ω.exp_val (pauliHerm P)) ^ 2 = (2 ^ n : ℝ) * statePurity ω := by
  have him : ∀ P : PauliString n, (ω.m * pauliMat P).trace.im = 0 := fun P => by
    have hconj : star (ω.m * pauliMat P).trace = (ω.m * pauliMat P).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        show (pauliMat P)ᴴ = pauliMat P from (pauliMat_hermitian P).eq,
        show ω.mᴴ = ω.m from ω.M.H.eq, Matrix.trace_mul_comm]
    have h := congrArg Complex.im hconj; simp at h; linarith
  have hC : ∑ P : PauliString n, (ω.m * pauliMat P).trace * (ω.m * pauliMat P).trace =
      (2 ^ n : ℂ) * (ω.m * ω.m).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    -- Expand each product of two double sums
    have hexp : ∀ P : PauliString n,
        (∑ x₁ : QubitVec n, ∑ y₁ : QubitVec n, ω.m x₁ y₁ * pauliMat P y₁ x₁) *
        (∑ x₂ : QubitVec n, ∑ y₂ : QubitVec n, ω.m x₂ y₂ * pauliMat P y₂ x₂) =
        ∑ x₁ : QubitVec n, ∑ y₁ : QubitVec n, ∑ x₂ : QubitVec n, ∑ y₂ : QubitVec n,
          (ω.m x₁ y₁ * ω.m x₂ y₂) * (pauliMat P y₁ x₁ * pauliMat P y₂ x₂) := fun P => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => by ring
    simp_rw [hexp]
    calc ∑ P : PauliString n, ∑ x₁ : QubitVec n, ∑ y₁ : QubitVec n, ∑ x₂ : QubitVec n, ∑ y₂ : QubitVec n,
          (ω.m x₁ y₁ * ω.m x₂ y₂) * (pauliMat P y₁ x₁ * pauliMat P y₂ x₂)
        = ∑ x₁ : QubitVec n, ∑ y₁ : QubitVec n, ∑ x₂ : QubitVec n, ∑ y₂ : QubitVec n,
          (ω.m x₁ y₁ * ω.m x₂ y₂) * ((2 ^ n : ℂ) * if y₁ = x₂ ∧ y₂ = x₁ then 1 else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          rw [← Finset.mul_sum, sum_pauli_prod_eq_swap]
      _ = (2 ^ n : ℂ) * ∑ x₁ : QubitVec n, ∑ y₁ : QubitVec n, ω.m x₁ y₁ * ω.m y₁ x₁ := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.sum_eq_single y₁]
          · rw [Finset.sum_eq_single x₁]
            · simp; ring
            · intro y₂ _ hy₂; simp [hy₂]
            · simp
          · intro x₂ _ hx₂
            refine Finset.sum_eq_zero fun y₂ _ => by simp [Ne.symm hx₂]
          · simp
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum] at hre
  have hlhs : ∑ P : PauliString n, ((ω.m * pauliMat P).trace * (ω.m * pauliMat P).trace).re =
      ∑ P : PauliString n, (ω.exp_val (pauliHerm P)) ^ 2 := by
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Complex.mul_re, him P, mul_zero, sub_zero, sq]; rfl
  have hrhs : ((2 ^ n : ℂ) * (ω.m * ω.m).trace).re = (2 ^ n : ℝ) * statePurity ω := by
    have h2 : (2 ^ n : ℂ) = ((2 ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, Complex.re_ofReal_mul]; rfl
  linarith [hre, hlhs, hrhs]

/-- Register-swap operator `SWAP_{a, b}` on `B` registers `Fin B → d`. -/
def swapRegOp {B : ℕ} {d : Type} [DecidableEq d] (a b : Fin B) :
    Matrix (Fin B → d) (Fin B → d) ℂ :=
  Matrix.of fun x y => if y = x ∘ Equiv.swap a b then 1 else 0

/-- Tensor power `U^{⊗ B}` on `B` registers `Fin B → d`. -/
def tensorPowerOp (B : ℕ) {d : Type} (U : Matrix d d ℂ) :
    Matrix (Fin B → d) (Fin B → d) ℂ :=
  Matrix.of fun x y => ∏ k : Fin B, U (x k) (y k)

lemma swapRegOp_mul_left {B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (a b : Fin B) (M : Matrix (Fin B → d) (Fin B → d) ℂ) (x y : Fin B → d) :
    (swapRegOp (d := d) a b * M) x y = M (x ∘ Equiv.swap a b) y := by
  simp only [Matrix.mul_apply, swapRegOp, Matrix.of_apply]
  rw [Finset.sum_eq_single (x ∘ Equiv.swap a b)]
  · simp
  · intro z _ hz; simp [hz]
  · simp

lemma swapRegOp_mul_right {B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (a b : Fin B) (M : Matrix (Fin B → d) (Fin B → d) ℂ) (x y : Fin B → d) :
    (M * swapRegOp (d := d) a b) x y = M x (y ∘ Equiv.swap a b) := by
  simp only [Matrix.mul_apply, swapRegOp, Matrix.of_apply]
  have hiff : ∀ z : Fin B → d, (y = z ∘ Equiv.swap a b) ↔ (z = y ∘ Equiv.swap a b) := fun z => by
    constructor <;> intro h <;> funext k
    · rw [h, Function.comp_apply, Function.comp_apply, Equiv.swap_apply_self]
    · rw [h, Function.comp_apply, Function.comp_apply, Equiv.swap_apply_self]
  simp_rw [hiff]
  rw [Finset.sum_eq_single (y ∘ Equiv.swap a b)]
  · simp
  · intro z _ hz; simp [hz]
  · simp

lemma swapRegOp_comm_of_permInv {B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (a b : Fin B) (M : Matrix (Fin B → d) (Fin B → d) ℂ)
    (hinv : ∀ x y : Fin B → d, M (x ∘ Equiv.swap a b) (y ∘ Equiv.swap a b) = M x y) :
    swapRegOp (d := d) a b * M = M * swapRegOp (d := d) a b := by
  ext x y
  rw [swapRegOp_mul_left, swapRegOp_mul_right]
  have h := hinv (x ∘ Equiv.swap a b) y
  have hcomp : (x ∘ Equiv.swap a b) ∘ Equiv.swap a b = x := by
    funext k; simp
  rw [hcomp] at h
  exact h.symm

lemma sum_pauli_regOp_mul_diff {n B : ℕ} {a b : Fin B} (hab : a ≠ b) :
    ∑ P : PauliString n, regOp a (pauliMat P) * regOp b (pauliMat P) =
      (2 ^ n : ℂ) • swapRegOp a b := by
  ext x y
  simp only [Matrix.sum_apply, regOp_mul_diff hab, Matrix.smul_apply, smul_eq_mul,
    swapRegOp, Matrix.of_apply]
  by_cases hrest : ∀ c : Fin B, c ≠ a → c ≠ b → x c = y c
  · rw [Finset.sum_congr rfl fun P _ => ite_eq_left hrest, sum_pauli_prod_eq_swap]
    congr 1
    have hiff : (x a = y b ∧ x b = y a) ↔ y = x ∘ Equiv.swap a b := by
      constructor
      · rintro ⟨h1, h2⟩
        funext c
        by_cases hca : c = a
        · subst hca; simp [h2]
        · by_cases hcb : c = b
          · subst hcb; simp [h1]
          · simp [Equiv.swap_apply_of_ne_of_ne hca hcb, (hrest c hca hcb).symm]
      · intro hy
        rw [hy]
        simp
    by_cases h : x a = y b ∧ x b = y a
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · have h' : ¬ (y = x ∘ Equiv.swap a b) := fun hy => h (hiff.mpr hy)
      rw [ite_eq_right h, ite_eq_right h']
  · rw [Finset.sum_congr rfl fun P _ => ite_eq_right hrest, Finset.sum_const_zero]
    have hnot : y ≠ x ∘ Equiv.swap a b := by
      intro hy; apply hrest
      intro c hca hcb
      have hc := congrFun hy c
      simpa [Equiv.swap_apply_of_ne_of_ne hca hcb] using hc.symm
    simp [hnot]

/-- Conserved operator `K_B = (1/4) (N I - ∑_{P : PauliString n} A_P^2)` (`app_keep.tex:316`). -/
def conservedOpKB (n B : ℕ) : HermitianMat (Fin B → QubitVec n) ℂ :=
  (1 / 4 : ℝ) •
    ((((2 ^ n * (2 ^ n + 1) / 2 : ℕ) : ℝ) • (1 : HermitianMat (Fin B → QubitVec n) ℂ)) -
      ∑ P : PauliString n, batchAvgA B pauliHerm P ^ 2)

lemma sum_batchAvgA_pauli_sq_eq {n B : ℕ} :
    (∑ P : PauliString n, batchAvgA B pauliHerm P ^ 2).mat =
      (((B : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) •
        (((B : ℂ) * (4 ^ n : ℂ)) • (1 : Matrix (Fin B → QubitVec n) (Fin B → QubitVec n) ℂ) +
          (2 ^ n : ℂ) • ∑ a : Fin B, ∑ b ∈ Finset.univ.erase a, swapRegOp a b) := by
  have hPsq : ∀ P : PauliString n, (batchAvgA B pauliHerm P ^ 2).mat =
      (((B : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) •
        ∑ a : Fin B, ∑ b : Fin B, regOp a (pauliMat P) * regOp b (pauliMat P) := by
    intro P
    unfold batchAvgA
    rw [HermitianMat.mat_pow, sq, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hsc : ∀ X : Matrix (Fin B → QubitVec n) (Fin B → QubitVec n) ℂ,
        ((B : ℝ)⁻¹ * (B : ℝ)⁻¹) • X = (((B : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) • X := fun X => by
      ext x y; simp [sq, Complex.real_smul]
    rw [hsc]; congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum]
    rfl
  rw [HermitianMat.mat_finset_sum]
  simp_rw [hPsq, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  have hinner : ∀ a : Fin B,
      ∑ P : PauliString n, ∑ b : Fin B, regOp a (pauliMat P) * regOp b (pauliMat P) =
      (4 ^ n : ℂ) • (1 : Matrix (Fin B → QubitVec n) (Fin B → QubitVec n) ℂ) +
        (2 ^ n : ℂ) • ∑ b ∈ Finset.univ.erase a, swapRegOp a b := by
    intro a
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hdiag : ∑ P : PauliString n, regOp a (pauliMat P) * regOp a (pauliMat P) =
        (4 ^ n : ℂ) • (1 : Matrix (Fin B → QubitVec n) (Fin B → QubitVec n) ℂ) := by
      have hterm : ∀ P : PauliString n,
          regOp a (pauliMat P) * regOp a (pauliMat P) = 1 := fun P => by
        rw [regOp_mul_same, pauliMat_sq_one, regOp_one]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      have hP1 : Fintype.card Pauli1 = 4 := by decide
      rw [hP1, ← Nat.cast_smul_eq_nsmul ℂ]; push_cast; rfl
    have hoff : ∑ b ∈ Finset.univ.erase a, ∑ P : PauliString n, regOp a (pauliMat P) * regOp b (pauliMat P) =
        (2 ^ n : ℂ) • ∑ b ∈ Finset.univ.erase a, swapRegOp a b := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b hb =>
        sum_pauli_regOp_mul_diff (Ne.symm (Finset.mem_erase.mp hb).1)
    rw [hdiag, hoff]
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Finset.smul_sum]

/-- Symmetrized `B/2`-copy unnormalized Bell-pair vector `Ψ_sym` on `Fin (2 * m) → QubitVec n`
    witnessing exact sharpness of `1 - 2/B` at every even `B = 2 * m` (`app_keep.tex:327–331`). -/
def symBellPairVec (n m : ℕ) (z : Fin (2 * m) → QubitVec n) : ℂ :=
  ∑ σ : Equiv.Perm (Fin (2 * m)),
    ∏ k : Fin m,
      if z (σ ⟨2 * k.val, by omega⟩) = z (σ ⟨2 * k.val + 1, by omega⟩) then (1 : ℂ) else 0

lemma symBellPairVec_ne_zero (n m : ℕ) : symBellPairVec n m ≠ 0 := by
  intro h
  have h0 := congrFun h (fun _ => fun _ => (0 : Qubit))
  simp only [symBellPairVec, ↓reduceIte, Finset.prod_const_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Pi.zero_apply] at h0
  exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))) h0

lemma swapRegOp_mulVec_symBellPairVec (n m : ℕ) (a b : Fin (2 * m)) :
    swapRegOp a b *ᵥ symBellPairVec n m = symBellPairVec n m := by
  ext z
  simp only [Matrix.mulVec, dotProduct, swapRegOp, Matrix.of_apply]
  rw [Finset.sum_eq_single (z ∘ Equiv.swap a b)]
  · simp only [↓reduceIte, one_mul, symBellPairVec]
    exact Equiv.sum_comp (Equiv.mulLeft (Equiv.swap a b))
      (fun σ : Equiv.Perm (Fin (2 * m)) =>
        ∏ k : Fin m, if z (σ ⟨2 * k.val, by omega⟩) = z (σ ⟨2 * k.val + 1, by omega⟩) then (1 : ℂ) else 0)
  · intro y _ hy; simp [hy]
  · simp

lemma nonreal_batchAvgA_mulVec_symBellPairVec {n m : ℕ} {P : PauliString n}
    (hP : isRealPauli P = false) :
    (batchAvgA (2 * m) pauliHerm P).mat *ᵥ symBellPairVec n m = 0 := by
  have hskew : ∀ u v : QubitVec n, pauliMat P v u = -pauliMat P u v := fun u v => by
    have h := congrFun₂ (pauliMat_transpose P) u v
    simpa [hP, Matrix.transpose_apply] using h
  have hsum_zero : (∑ a : Fin (2 * m), regOp a (pauliMat P)) *ᵥ symBellPairVec n m = 0 := by
    ext z
    simp only [Matrix.sum_mulVec, Finset.sum_apply, Pi.zero_apply]
    have hreg : ∀ a : Fin (2 * m),
        (regOp a (pauliMat P) *ᵥ symBellPairVec n m) z =
        ∑ σ : Equiv.Perm (Fin (2 * m)), ∑ u : QubitVec n,
          pauliMat P (z a) u *
            ∏ k : Fin m,
              if Function.update z a u (σ ⟨2 * k.val, by omega⟩) =
                 Function.update z a u (σ ⟨2 * k.val + 1, by omega⟩) then (1 : ℂ) else 0 := by
      intro a
      simp only [Matrix.mulVec, dotProduct, regOp_apply, symBellPairVec]
      -- Only `y = Function.update z a u` satisfies `∀ c ≠ a, z c = y c`
      have hsum_u : (∑ y : Fin (2 * m) → QubitVec n,
          (if ∀ c : Fin (2 * m), c ≠ a → z c = y c then pauliMat P (z a) (y a) else 0) *
            ∑ σ : Equiv.Perm (Fin (2 * m)),
              ∏ k : Fin m, (if y (σ ⟨2 * k.val, by omega⟩) = y (σ ⟨2 * k.val + 1, by omega⟩) then (1 : ℂ) else 0)) =
          ∑ u : QubitVec n, pauliMat P (z a) u *
            ∑ σ : Equiv.Perm (Fin (2 * m)),
              ∏ k : Fin m, (if Function.update z a u (σ ⟨2 * k.val, by omega⟩) =
                  Function.update z a u (σ ⟨2 * k.val + 1, by omega⟩) then (1 : ℂ) else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun u : QubitVec n => Function.update z a u)))]
        · rw [Finset.sum_image (fun u₁ _ u₂ _ h => by simpa using congrFun h a)]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hall : ∀ c : Fin (2 * m), c ≠ a → z c = Function.update z a u c :=
            fun c hc => by simp [hc]
          rw [ite_eq_left hall, Function.update_self]
        · intro y _ hy
          have hnot : ¬ ∀ c : Fin (2 * m), c ≠ a → z c = y c := by
            intro hall
            apply hy
            refine Finset.mem_image.mpr ⟨y a, Finset.mem_univ _, ?_⟩
            funext c
            by_cases hc : c = a
            · subst hc; simp
            · simp [hc, hall c hc]
          simp [hnot]
      rw [hsum_u]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [hreg]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun σ _ => ?_
    -- Reindex `a = σ j` and pair `(2k, 2k+1)` over `k : Fin m`
    let ePair : Fin m × Fin 2 ≃ Fin (2 * m) :=
      { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
        invFun := fun j => (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩)
        left_inv := fun ⟨⟨k, hk⟩, ⟨b, hb⟩⟩ => by
          ext <;> dsimp <;> omega
        right_inv := fun ⟨j, hj⟩ => by ext; dsimp; omega }
    rw [← Equiv.sum_comp σ, ← Equiv.sum_comp ePair, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Fin.sum_univ_two]
    set a₀ : Fin (2 * m) := σ ⟨2 * k.val, by omega⟩
    set a₁ : Fin (2 * m) := σ ⟨2 * k.val + 1, by omega⟩
    have ha01 : a₀ ≠ a₁ := fun h => by
      have hinj := σ.injective h
      have hval := congrArg Fin.val hinj
      dsimp at hval; omega
    have hrest_a0 : ∀ u : QubitVec n, ∀ k' : Fin m, k' ≠ k →
        (if Function.update z a₀ u (σ ⟨2 * k'.val, by omega⟩) =
            Function.update z a₀ u (σ ⟨2 * k'.val + 1, by omega⟩) then (1 : ℂ) else 0) =
        (if z (σ ⟨2 * k'.val, by omega⟩) = z (σ ⟨2 * k'.val + 1, by omega⟩) then (1 : ℂ) else 0) := by
      intro u k' hk'
      have hne1 : σ ⟨2 * k'.val, by omega⟩ ≠ a₀ := fun h => by
        have hval := congrArg Fin.val (σ.injective h); dsimp at hval
        exact hk' (Fin.ext (by omega))
      have hne2 : σ ⟨2 * k'.val + 1, by omega⟩ ≠ a₀ := fun h => by
        have hval := congrArg Fin.val (σ.injective h); dsimp at hval; omega
      simp [hne1, hne2]
    have hrest_a1 : ∀ u : QubitVec n, ∀ k' : Fin m, k' ≠ k →
        (if Function.update z a₁ u (σ ⟨2 * k'.val, by omega⟩) =
            Function.update z a₁ u (σ ⟨2 * k'.val + 1, by omega⟩) then (1 : ℂ) else 0) =
        (if z (σ ⟨2 * k'.val, by omega⟩) = z (σ ⟨2 * k'.val + 1, by omega⟩) then (1 : ℂ) else 0) := by
      intro u k' hk'
      have hne1 : σ ⟨2 * k'.val, by omega⟩ ≠ a₁ := fun h => by
        have hval := congrArg Fin.val (σ.injective h); dsimp at hval; omega
      have hne2 : σ ⟨2 * k'.val + 1, by omega⟩ ≠ a₁ := fun h => by
        have hval := congrArg Fin.val (σ.injective h); dsimp at hval
        exact hk' (Fin.ext (by omega))
      simp [hne1, hne2]
    set restProd : ℂ := ∏ k' ∈ Finset.univ.erase k,
      if z (σ ⟨2 * k'.val, by omega⟩) = z (σ ⟨2 * k'.val + 1, by omega⟩) then (1 : ℂ) else 0
    have ht0 : ∑ u : QubitVec n, pauliMat P (z a₀) u *
        ∏ k' : Fin m,
          (if Function.update z a₀ u (σ ⟨2 * k'.val, by omega⟩) =
              Function.update z a₀ u (σ ⟨2 * k'.val + 1, by omega⟩) then (1 : ℂ) else 0) =
        pauliMat P (z a₀) (z a₁) * restProd := by
      rw [Finset.sum_eq_single (z a₁)]
      · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        have hself : (if Function.update z a₀ (z a₁) a₀ = Function.update z a₀ (z a₁) a₁ then (1 : ℂ) else 0) = 1 := by
          simp [ha01.symm]
        have heq : ∏ k' ∈ Finset.univ.erase k,
            (if Function.update z a₀ (z a₁) (σ ⟨2 * k'.val, by omega⟩) =
                Function.update z a₀ (z a₁) (σ ⟨2 * k'.val + 1, by omega⟩) then (1 : ℂ) else 0) = restProd :=
          Finset.prod_congr rfl fun k' hk' => hrest_a0 (z a₁) k' (Finset.mem_erase.mp hk').1
        change pauliMat P (z a₀) (z a₁) * ((if Function.update z a₀ (z a₁) a₀ =
            Function.update z a₀ (z a₁) a₁ then (1 : ℂ) else 0) * _) = _
        rw [hself, one_mul, heq]
      · intro u _ hu
        have hzero : ∏ k' : Fin m,
            (if Function.update z a₀ u (σ ⟨2 * k'.val, by omega⟩) =
                Function.update z a₀ u (σ ⟨2 * k'.val + 1, by omega⟩) then (1 : ℂ) else 0) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          change (if Function.update z a₀ u a₀ = Function.update z a₀ u a₁ then (1 : ℂ) else 0) = 0
          simp [ha01.symm, hu]
        rw [hzero, mul_zero]
      · simp
    have ht1 : ∑ u : QubitVec n, pauliMat P (z a₁) u *
        ∏ k' : Fin m,
          (if Function.update z a₁ u (σ ⟨2 * k'.val, by omega⟩) =
              Function.update z a₁ u (σ ⟨2 * k'.val + 1, by omega⟩) then (1 : ℂ) else 0) =
        pauliMat P (z a₁) (z a₀) * restProd := by
      rw [Finset.sum_eq_single (z a₀)]
      · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        have hself : (if Function.update z a₁ (z a₀) a₀ = Function.update z a₁ (z a₀) a₁ then (1 : ℂ) else 0) = 1 := by
          simp [ha01]
        have heq : ∏ k' ∈ Finset.univ.erase k,
            (if Function.update z a₁ (z a₀) (σ ⟨2 * k'.val, by omega⟩) =
                Function.update z a₁ (z a₀) (σ ⟨2 * k'.val + 1, by omega⟩) then (1 : ℂ) else 0) = restProd :=
          Finset.prod_congr rfl fun k' hk' => hrest_a1 (z a₀) k' (Finset.mem_erase.mp hk').1
        change pauliMat P (z a₁) (z a₀) * ((if Function.update z a₁ (z a₀) a₀ =
            Function.update z a₁ (z a₀) a₁ then (1 : ℂ) else 0) * _) = _
        rw [hself, one_mul, heq]
      · intro u _ hu
        have hzero : ∏ k' : Fin m,
            (if Function.update z a₁ u (σ ⟨2 * k'.val, by omega⟩) =
                Function.update z a₁ u (σ ⟨2 * k'.val + 1, by omega⟩) then (1 : ℂ) else 0) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          change (if Function.update z a₁ u a₀ = Function.update z a₁ u a₁ then (1 : ℂ) else 0) = 0
          simp [ha01, Ne.symm hu]
        rw [hzero, mul_zero]
      · simp
    have he0 : σ (ePair (k, 0)) = a₀ := by dsimp [ePair, a₀]
    have he1 : σ (ePair (k, 1)) = a₁ := by dsimp [ePair, a₁]
    rw [he0, he1, ht0, ht1, hskew (z a₀) (z a₁)]
    ring
  unfold batchAvgA
  rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
  have hsc : (((2 * m : ℕ) : ℝ)⁻¹) • (∑ a : Fin (2 * m), (regHerm a (pauliHerm P)).mat) =
      ((((2 * m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (∑ a : Fin (2 * m), regOp a (pauliMat P)) := by
    ext x y; simp [Complex.real_smul]
  rw [hsc, Matrix.smul_mulVec, hsum_zero, smul_zero]

/-- **Mixed-state unitary-orbit uncertainty on real Pauli strings & sharpness of `1 - 2/B`
    (`app_keep.tex:288–332`, App. B.4):**
    Let `d = 2^n`, `N = d(d + 1)/2`, and `S_real` be all `N` real `n`-qubit Pauli strings
    scaled by `1/2`. For any `ω : MState (QubitVec n)` with purity `p = Tr(ω^2)` and
    `v_* = (N - d p) / 4`:
    1. **Exact excess & unitary-orbit minimum:**
       `V_ω - v_* = (1/4) ∑_{P nonreal} (Tr(ω P))^2 ≥ 0`, with equality on the diagonalized
       state `ω_diag = U† ω U` on the unitary orbit of `ω`, and `minRegVar S_real = (N - d)/4`.
    2. **Conserved operator `K_B` (`B ≥ 2`):**
       - `K_B ≤ spreadOpJ B S_real`;
       - `[K_B, batchAvgA B S_real i] = 0`, `[K_B, batchAvgD B S_real i] = 0`, and
         `[K_B, tensorPowerOp B U] = 0` for every matrix `U`;
       - `Tr(ω^{⊗ B} K_B) = v_* - (d^2 - d p)/(4 B) ≥ (1 - 2/B) v_*`.
    3. **Exact sharpness of `1 - 2/B` at every even `B = 2 * m` (`m ≥ 1`):**
       `symBellPairVec n m ≠ 0` is an exact eigenvector of `spreadOpJ (2 * m) S_real`
       with eigenvalue `(1 - 2 / (2 * m)) * minRegVar S_real = (1 - 2 / (2 * m)) * (N - d) / 4`. -/
theorem mixed_orbit_uncertainty_real_paulis (n : ℕ) (ω : MState (QubitVec n)) :
    let d_dim : ℝ := (2 ^ n : ℝ)
    let N_nat : ℕ := 2 ^ n * (2 ^ n + 1) / 2
    let N_real : ℝ := (N_nat : ℝ)
    let S_real := realPauliScaled n
    let p : ℝ := statePurity ω
    let v_star : ℝ := (N_real - d_dim * p) / 4
    -- (1) Exact excess variance and unitary-orbit minimum
    (regVarSum S_real ω - v_star =
      (1 / 4 : ℝ) * ∑ P ∈ Finset.univ.filter (fun P : PauliString n => isRealPauli P = false),
        (ω.exp_val (pauliHerm P)) ^ 2) ∧
    (v_star ≤ regVarSum S_real ω) ∧
    (∃ (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
      regVarSum S_real (mstateConj U hU ω) = v_star) ∧
    (minRegVar S_real = (N_real - d_dim) / 4) ∧
    -- (2) Conserved operator `K_B` for every `B ≥ 2`
    (∀ (B : ℕ), 2 ≤ B →
      conservedOpKB n B ≤ spreadOpJ B S_real ∧
      (∀ i : Fin N_nat,
        (conservedOpKB n B).mat * (batchAvgA B S_real i).mat =
          (batchAvgA B S_real i).mat * (conservedOpKB n B).mat) ∧
      (∀ i : Fin N_nat,
        (conservedOpKB n B).mat * (batchAvgD B S_real i).mat =
          (batchAvgD B S_real i).mat * (conservedOpKB n B).mat) ∧
      (∀ U : Matrix (QubitVec n) (QubitVec n) ℂ,
        (conservedOpKB n B).mat * tensorPowerOp B U =
          tensorPowerOp B U * (conservedOpKB n B).mat) ∧
      (productMState ω B).exp_val (conservedOpKB n B) =
        v_star - (d_dim ^ 2 - d_dim * p) / (4 * (B : ℝ)) ∧
      (1 - 2 / (B : ℝ)) * v_star ≤ (productMState ω B).exp_val (conservedOpKB n B)) ∧
    -- (3) Exact sharpness of `1 - 2 / B` at every even `B = 2 * m` (`m ≥ 1`)
    (∀ (m : ℕ), 1 ≤ m →
      symBellPairVec n m ≠ 0 ∧
      (spreadOpJ (2 * m) S_real).mat *ᵥ symBellPairVec n m =
        ((((1 - 2 / ((2 * m : ℕ) : ℝ)) * minRegVar S_real : ℝ) : ℂ)) • symBellPairVec n m) := by
  intro d_dim N_nat N_real S_real p v_star
  have h2N : 2 * N_real = d_dim * (d_dim + 1) := by
    have heven : 2 ∣ 2 ^ n * (2 ^ n + 1) := by
      rcases Nat.even_or_odd (2 ^ n) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (2 ^ n + 1), by rw [hk]; ring⟩
      · exact ⟨(2 ^ n) * (k + 1), by rw [hk]; ring⟩
    have hnat : 2 * N_nat = 2 ^ n * (2 ^ n + 1) := Nat.mul_div_cancel' heven
    have hcast : (2 * N_nat : ℝ) = ((2 ^ n * (2 ^ n + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    dsimp [N_real, d_dim]; push_cast at hcast ⊢; exact hcast
  -- Helper: variance excess identity for ANY state `τ`
  have hexcess : ∀ τ : MState (QubitVec n),
      regVarSum S_real τ - (N_real - d_dim * statePurity τ) / 4 =
        (1 / 4 : ℝ) * ∑ P ∈ Finset.univ.filter (fun P : PauliString n => isRealPauli P = false),
          (τ.exp_val (pauliHerm P)) ^ 2 := by
    intro τ
    have hvar_eq : regVarSum S_real τ =
        N_real / 4 - (1 / 4 : ℝ) * ∑ P ∈ Finset.univ.filter (fun P : PauliString n => isRealPauli P = true),
          (τ.exp_val (pauliHerm P)) ^ 2 := by
      unfold regVarSum
      have hterm : ∀ i : Fin N_nat,
          τ.exp_val (S_real i ^ 2) - (τ.exp_val (S_real i)) ^ 2 =
          1 / 4 - (1 / 4 : ℝ) * (τ.exp_val (pauliHerm (realPauliEquiv n i).1)) ^ 2 := by
        intro i
        have hsq : S_real i ^ 2 = (1 / 4 : ℝ) • (1 : HermitianMat (QubitVec n) ℂ) := by
          apply hermitianMat_ext
          dsimp [S_real, realPauliScaled]
          rw [HermitianMat.mat_pow, sq, HermitianMat.mat_smul, HermitianMat.mat_smul,
            HermitianMat.mat_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            pauliHerm_mat, pauliMat_sq_one]
          norm_num
        have h1 : τ.exp_val (S_real i ^ 2) = 1 / 4 := by
          rw [hsq]; change ⟪τ.M, (1 / 4 : ℝ) • 1⟫ = 1 / 4
          rw [real_inner_smul_right]; simp
        have h2 : τ.exp_val (S_real i) = (1 / 2 : ℝ) * τ.exp_val (pauliHerm (realPauliEquiv n i).1) := by
          dsimp [S_real, realPauliScaled]
          change ⟪τ.M, (1 / 2 : ℝ) • pauliHerm (realPauliEquiv n i).1⟫ = _
          rw [real_inner_smul_right]; rfl
        rw [h1, h2]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hreidx : ∑ i : Fin N_nat, (τ.exp_val (pauliHerm (realPauliEquiv n i).1)) ^ 2 =
          ∑ P ∈ Finset.univ.filter (fun P : PauliString n => isRealPauli P = true),
            (τ.exp_val (pauliHerm P)) ^ 2 :=
        Finset.sum_bij (fun (i : Fin N_nat) _ => (realPauliEquiv n i).1)
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (realPauliEquiv n i).2⟩)
          (fun i₁ _ i₂ _ h => (realPauliEquiv n).injective (Subtype.ext h))
          (fun P hP => ⟨(realPauliEquiv n).symm ⟨P, (Finset.mem_filter.mp hP).2⟩, Finset.mem_univ _, by simp⟩)
          (fun _ _ => rfl)
      rw [hreidx]
      dsimp [N_real]; ring
    have hsplit : (∑ P ∈ Finset.univ.filter (fun P : PauliString n => isRealPauli P = true),
          (τ.exp_val (pauliHerm P)) ^ 2) +
        (∑ P ∈ Finset.univ.filter (fun P : PauliString n => isRealPauli P = false),
          (τ.exp_val (pauliHerm P)) ^ 2) = d_dim * statePurity τ := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun P : PauliString n => isRealPauli P = true))
          (Finset.univ.filter (fun P : PauliString n => isRealPauli P = false)) := by
        rw [Finset.disjoint_filter]; intro P _ h1 h2; simp [h1] at h2
      have hunion : Finset.univ.filter (fun P : PauliString n => isRealPauli P = true) ∪
          Finset.univ.filter (fun P : PauliString n => isRealPauli P = false) = Finset.univ := by
        ext P; simp
      rw [← Finset.sum_union hdisj, hunion]
      exact pauli_parseval τ
    rw [hvar_eq]
    linarith
  have h1_eq : regVarSum S_real ω - v_star =
      (1 / 4 : ℝ) * ∑ P ∈ Finset.univ.filter (fun P : PauliString n => isRealPauli P = false),
        (ω.exp_val (pauliHerm P)) ^ 2 := hexcess ω
  have h1_ge : v_star ≤ regVarSum S_real ω := by
    have hnn : 0 ≤ (1 / 4 : ℝ) * ∑ P ∈ Finset.univ.filter (fun P : PauliString n => isRealPauli P = false),
        (ω.exp_val (pauliHerm P)) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  -- Unitary-orbit attainment via diagonalization `U = eigenvectorUnitary†`
  have h1_orbit : ∃ (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
      regVarSum S_real (mstateConj U hU ω) = v_star := by
    set V : Matrix (QubitVec n) (QubitVec n) ℂ := (ω.M.H.eigenvectorUnitary : Matrix (QubitVec n) (QubitVec n) ℂ)
    have hVV : V * Vᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp ω.M.H.eigenvectorUnitary.2
    have hVV' : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff').mp ω.M.H.eigenvectorUnitary.2
    have hVhU : Vᴴ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      change Vᴴ * (Vᴴ)ᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose]
      exact hVV'
    refine ⟨Vᴴ, hVhU, ?_⟩
    set ωd : MState (QubitVec n) := mstateConj Vᴴ hVhU ω
    have hωd_diag : ωd.m = Matrix.diagonal (fun x => (ω.M.H.eigenvalues x : ℂ)) := by
      have hspec : ω.m = V * Matrix.diagonal (fun x => (ω.M.H.eigenvalues x : ℂ)) * Vᴴ := by
        simpa [V, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using ω.M.H.spectral_theorem
      change Vᴴ * ω.M.mat * (Vᴴ)ᴴ = _
      rw [Matrix.conjTranspose_conjTranspose]
      change Vᴴ * ω.m * V = _
      rw [hspec]
      calc Vᴴ * (V * Matrix.diagonal (fun x => (ω.M.H.eigenvalues x : ℂ)) * Vᴴ) * V
          = (Vᴴ * V) * Matrix.diagonal (fun x => (ω.M.H.eigenvalues x : ℂ)) * (Vᴴ * V) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun x => (ω.M.H.eigenvalues x : ℂ)) := by
            rw [hVV', Matrix.one_mul, Matrix.mul_one]
    have hpur_eq : statePurity ωd = p := by
      dsimp [statePurity, p]
      have hmat : ωd.m = Vᴴ * ω.m * V := by
        change Vᴴ * ω.M.mat * (Vᴴ)ᴴ = _; rw [Matrix.conjTranspose_conjTranspose]; rfl
      rw [hmat]
      have htr : (Vᴴ * ω.m * V * (Vᴴ * ω.m * V)).trace = (ω.m * ω.m).trace := by
        calc (Vᴴ * ω.m * V * (Vᴴ * ω.m * V)).trace
            = (Vᴴ * (ω.m * (V * Vᴴ) * ω.m) * V).trace := by simp only [Matrix.mul_assoc]
          _ = (Vᴴ * (ω.m * ω.m) * V).trace := by rw [hVV, Matrix.mul_one]
          _ = (V * Vᴴ * (ω.m * ω.m)).trace := by rw [Matrix.trace_mul_cycle]
          _ = (ω.m * ω.m).trace := by rw [hVV, Matrix.one_mul]
      rw [htr]
    have hnonreal_zero : ∀ P : PauliString n, isRealPauli P = false → ωd.exp_val (pauliHerm P) = 0 := by
      intro P hP
      change Complex.re (ωd.m * pauliMat P).trace = 0
      rw [hωd_diag, Matrix.trace]
      have htr0 : ∑ x : QubitVec n, (Matrix.diagonal (fun k => (ω.M.H.eigenvalues k : ℂ)) * pauliMat P).diag x = 0 :=
        Finset.sum_eq_zero fun x _ => by
          rw [Matrix.diag_apply, Matrix.diagonal_mul, pauliMat_diag_zero_of_nonreal hP x, mul_zero]
      rw [htr0, Complex.zero_re]
    have hsum0 : ∑ P ∈ Finset.univ.filter (fun P : PauliString n => isRealPauli P = false),
        (ωd.exp_val (pauliHerm P)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun P hP => by
        rw [hnonreal_zero P (Finset.mem_filter.mp hP).2]; norm_num
    have hex := hexcess ωd
    rw [hpur_eq, hsum0, mul_zero] at hex
    dsimp [v_star]
    linarith
  -- Global minimum `minRegVar S_real = (N - d) / 4`
  have hmin_eq : minRegVar S_real = (N_real - d_dim) / 4 := by
    have hlb : ∀ τ : MState (QubitVec n), (N_real - d_dim) / 4 ≤ regVarSum S_real τ := by
      intro τ
      have hex := hexcess τ
      have hnn : 0 ≤ (1 / 4 : ℝ) * ∑ P ∈ Finset.univ.filter (fun P : PauliString n => isRealPauli P = false),
          (τ.exp_val (pauliHerm P)) ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hpur1 : statePurity τ ≤ 1 := (statePurity_bounds τ).2
      have hd_nn : 0 ≤ d_dim := by dsimp [d_dim]; positivity
      nlinarith
    -- Witness: computational basis state `|0^n⟩⟨0^n|` (diagonal and pure)
    let x₀ : QubitVec n := fun _ => (0 : Qubit)
    let ket0 : Ket (QubitVec n) :=
      ⟨fun x : QubitVec n => if x = x₀ then (1 : ℂ) else 0, by
        rw [Finset.sum_eq_single x₀]
        · simp
        · intro x _ hx; simp [hx]
        · simp⟩
    let τ0 : MState (QubitVec n) := MState.pure ket0
    have hτ0_mat : τ0.m = Matrix.diagonal (fun x : QubitVec n => if x = x₀ then (1 : ℂ) else 0) := by
      ext x y
      simp only [τ0, MState.pure, MState.m, ket0, Matrix.diagonal_apply]
      change (if x = x₀ then (1 : ℂ) else 0) * star (if y = x₀ then (1 : ℂ) else 0) = _
      by_cases hx : x = x₀
      · subst hx
        by_cases hy : y = x₀
        · subst hy; simp
        · simp [hy, Ne.symm hy]
      · by_cases hy : y = x₀ <;> simp [hx, hy]
    have hτ0_pur : statePurity τ0 = 1 := by
      dsimp [statePurity]
      rw [hτ0_mat, Matrix.diagonal_mul_diagonal, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq]
      rw [Finset.sum_eq_single x₀]
      · simp
      · intro x _ hx; simp [hx]
      · simp
    have hτ0_nonreal : ∀ P : PauliString n, isRealPauli P = false → τ0.exp_val (pauliHerm P) = 0 := by
      intro P hP
      change Complex.re (τ0.m * pauliMat P).trace = 0
      rw [hτ0_mat, Matrix.trace]
      have htr0 : ∑ x : QubitVec n,
          (Matrix.diagonal (fun k : QubitVec n => if k = x₀ then (1 : ℂ) else 0) * pauliMat P).diag x = 0 :=
        Finset.sum_eq_zero fun x _ => by
          rw [Matrix.diag_apply, Matrix.diagonal_mul, pauliMat_diag_zero_of_nonreal hP x, mul_zero]
      rw [htr0, Complex.zero_re]
    have hτ0_val : regVarSum S_real τ0 = (N_real - d_dim) / 4 := by
      have hex := hexcess τ0
      have hsum0 : ∑ P ∈ Finset.univ.filter (fun P : PauliString n => isRealPauli P = false),
          (τ0.exp_val (pauliHerm P)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun P hP => by
          rw [hτ0_nonreal P (Finset.mem_filter.mp hP).2]; norm_num
      rw [hτ0_pur, mul_one, hsum0, mul_zero] at hex
      linarith
    apply le_antisymm
    · calc minRegVar S_real ≤ regVarSum S_real τ0 := minRegVar_le S_real τ0
        _ = (N_real - d_dim) / 4 := hτ0_val
    · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨τ, rfl⟩; exact hlb τ)
  -- Helper: `spreadOpJ B S_real = conservedOpKB n B + (1/4) ∑_{P nonreal} A_P^2`
  have hspread_eq : ∀ (B : ℕ), 1 ≤ B →
      spreadOpJ B S_real = conservedOpKB n B +
        (1 / 4 : ℝ) • ∑ P ∈ Finset.univ.filter (fun P : PauliString n => isRealPauli P = false),
          batchAvgA B pauliHerm P ^ 2 := by
    intro B hB1
    have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hD_const : ∀ i : Fin N_nat, batchAvgD B S_real i = (1 / 4 : ℝ) • 1 := by
      intro i
      apply hermitianMat_ext
      unfold batchAvgD
      rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
      have hsq : ∀ k : Fin B, (regHerm k (S_real i ^ 2)).mat = ((1 / 4 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := by
        intro k
        have hSsq : (S_real i ^ 2).mat = ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
          dsimp [S_real, realPauliScaled]
          rw [HermitianMat.mat_pow, sq, HermitianMat.mat_smul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, pauliHerm_mat, pauliMat_sq_one]
          ext x y; simp [Complex.real_smul]; norm_num
        rw [regHerm_mat, hSsq, regOp_smul, regOp_one]
      simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul]
      ext x y
      simp only [HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.smul_apply, Complex.real_smul,
        smul_eq_mul]
      have hinv : (((B : ℝ)⁻¹ : ℝ) : ℂ) * (B : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hBne
      calc (((B : ℝ)⁻¹ : ℝ) : ℂ) * ((B : ℂ) * ((1 / 4 : ℝ) : ℂ) * (1 : Matrix _ _ ℂ) x y)
          = ((((B : ℝ)⁻¹ : ℝ) : ℂ) * (B : ℂ)) * (((1 / 4 : ℝ) : ℂ) * (1 : Matrix _ _ ℂ) x y) := by ring
        _ = ((1 / 4 : ℝ) : ℂ) * (1 : Matrix _ _ ℂ) x y := by rw [hinv, one_mul]
    have hA_scale : ∀ i : Fin N_nat,
        batchAvgA B S_real i ^ 2 = (1 / 4 : ℝ) • (batchAvgA B pauliHerm (realPauliEquiv n i).1 ^ 2) := by
      intro i
      apply hermitianMat_ext
      have hlin : batchAvgA B S_real i = (1 / 2 : ℝ) • batchAvgA B pauliHerm (realPauliEquiv n i).1 := by
        apply hermitianMat_ext
        unfold batchAvgA
        simp only [S_real, realPauliScaled, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
          regHerm_mat]
        have hreg : ∀ k : Fin B, regOp k ((1 / 2 : ℝ) • (pauliHerm (realPauliEquiv n i).1).mat) =
            ((1 / 2 : ℝ) : ℂ) • regOp k (pauliMat (realPauliEquiv n i).1) := fun k => by
          have hsc : (1 / 2 : ℝ) • (pauliHerm (realPauliEquiv n i).1).mat =
              ((1 / 2 : ℝ) : ℂ) • pauliMat (realPauliEquiv n i).1 := by
            rw [pauliHerm_mat]; ext x y; simp [Complex.real_smul]
          rw [hsc, regOp_smul]
        simp_rw [hreg, ← Finset.smul_sum]
        ext x y; simp [Complex.real_smul]; ring
      rw [hlin, HermitianMat.mat_pow, sq, HermitianMat.mat_smul, HermitianMat.mat_smul,
        HermitianMat.mat_pow, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
    have hsplit : ∑ P : PauliString n, batchAvgA B pauliHerm P ^ 2 =
        (∑ P ∈ Finset.univ.filter (fun P : PauliString n => isRealPauli P = true),
          batchAvgA B pauliHerm P ^ 2) +
        (∑ P ∈ Finset.univ.filter (fun P : PauliString n => isRealPauli P = false),
          batchAvgA B pauliHerm P ^ 2) := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun P : PauliString n => isRealPauli P = true))
          (Finset.univ.filter (fun P : PauliString n => isRealPauli P = false)) := by
        rw [Finset.disjoint_filter]; intro P _ h1 h2; simp [h1] at h2
      have hunion : Finset.univ.filter (fun P : PauliString n => isRealPauli P = true) ∪
          Finset.univ.filter (fun P : PauliString n => isRealPauli P = false) = Finset.univ := by
        ext P; simp
      rw [← Finset.sum_union hdisj, hunion]
    have hreidx : ∑ i : Fin N_nat, batchAvgA B pauliHerm (realPauliEquiv n i).1 ^ 2 =
        ∑ P ∈ Finset.univ.filter (fun P : PauliString n => isRealPauli P = true),
          batchAvgA B pauliHerm P ^ 2 :=
      Finset.sum_bij (fun (i : Fin N_nat) _ => (realPauliEquiv n i).1)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (realPauliEquiv n i).2⟩)
        (fun i₁ _ i₂ _ h => (realPauliEquiv n).injective (Subtype.ext h))
        (fun P hP => ⟨(realPauliEquiv n).symm ⟨P, (Finset.mem_filter.mp hP).2⟩, Finset.mem_univ _, by simp⟩)
        (fun _ _ => rfl)
    unfold spreadOpJ conservedOpKB
    simp_rw [hD_const, hA_scale, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← Finset.smul_sum]
    rw [hreidx, hsplit]
    rw [smul_sub, smul_add, sub_add_eq_sub_sub, sub_add_cancel, smul_smul]
    congr 2; ring
  refine ⟨h1_eq, h1_ge, h1_orbit, hmin_eq, ?_, ?_⟩
  · -- (2) Properties of `K_B` for every `B ≥ 2`
    intro B hB
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
    have hB_ne : (B : ℝ) ≠ 0 := hB_pos.ne'
    have hKB_le : conservedOpKB n B ≤ spreadOpJ B S_real := by
      rw [hspread_eq B (by omega), le_add_iff_nonneg_right, HermitianMat.zero_le_iff,
        HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
      set Smat : Matrix (Fin B → QubitVec n) (Fin B → QubitVec n) ℂ :=
        ∑ P ∈ Finset.univ.filter (fun P : PauliString n => isRealPauli P = false),
          (batchAvgA B pauliHerm P ^ 2).mat
      have hsum_psd : Smat.PosSemidef := by
        dsimp [Smat]
        exact Finset.sum_induction _ (fun A : Matrix _ _ ℂ => A.PosSemidef)
          (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun P _ => by
          rw [HermitianMat.mat_pow, sq]
          simpa [(batchAvgA B pauliHerm P).H] using
            Matrix.posSemidef_conjTranspose_mul_self (batchAvgA B pauliHerm P).mat
      have hsc : (1 / 4 : ℝ) • Smat = (((1 / 4 : ℝ) : ℂ)) • Smat := by ext x y; simp [Complex.real_smul]
      rw [hsc]
      exact hsum_psd.smul (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 4))
    -- Commutation helper: any swap-invariant matrix commutes with `K_B`
    have hcomm_KB : ∀ M : Matrix (Fin B → QubitVec n) (Fin B → QubitVec n) ℂ,
        (∀ a b : Fin B, ∀ x y, M (x ∘ Equiv.swap a b) (y ∘ Equiv.swap a b) = M x y) →
        (conservedOpKB n B).mat * M = M * (conservedOpKB n B).mat := by
      intro M hinv
      unfold conservedOpKB
      rw [HermitianMat.mat_smul, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
        sum_batchAvgA_pauli_sq_eq]
      have hsum_comm : (∑ a : Fin B, ∑ b ∈ Finset.univ.erase a, swapRegOp a b) * M =
          M * (∑ a : Fin B, ∑ b ∈ Finset.univ.erase a, swapRegOp a b) := by
        rw [Finset.sum_mul, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun b _ => swapRegOp_comm_of_permInv a b M (hinv a b)
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hsum_comm]
    have hcomm_A : ∀ i : Fin N_nat,
        (conservedOpKB n B).mat * (batchAvgA B S_real i).mat =
          (batchAvgA B S_real i).mat * (conservedOpKB n B).mat := by
      intro i
      refine hcomm_KB _ fun a b x y => ?_
      unfold batchAvgA
      simp only [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, regHerm_mat,
        Matrix.smul_apply, Matrix.sum_apply, regOp_apply]
      congr 1
      rw [← Equiv.sum_comp (Equiv.swap a b)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hiff : (∀ c : Fin B, c ≠ Equiv.swap a b k → x (Equiv.swap a b c) = y (Equiv.swap a b c)) ↔
          (∀ c : Fin B, c ≠ k → x c = y c) := by
        constructor
        · intro h c hc
          have h' := h (Equiv.swap a b c) (fun heq => hc (by
            have := congrArg (Equiv.swap a b) heq; simpa using this))
          simpa using h'
        · intro h c hc
          exact h (Equiv.swap a b c) (fun heq => hc (by
            have := congrArg (Equiv.swap a b) heq; simpa using this))
      dsimp only [Function.comp_apply]
      exact if_congr hiff (by rw [Equiv.swap_apply_self]) rfl
    have hcomm_D : ∀ i : Fin N_nat,
        (conservedOpKB n B).mat * (batchAvgD B S_real i).mat =
          (batchAvgD B S_real i).mat * (conservedOpKB n B).mat := by
      intro i
      refine hcomm_KB _ fun a b x y => ?_
      unfold batchAvgD
      simp only [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, regHerm_mat,
        Matrix.smul_apply, Matrix.sum_apply, regOp_apply]
      congr 1
      rw [← Equiv.sum_comp (Equiv.swap a b)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hiff : (∀ c : Fin B, c ≠ Equiv.swap a b k → x (Equiv.swap a b c) = y (Equiv.swap a b c)) ↔
          (∀ c : Fin B, c ≠ k → x c = y c) := by
        constructor
        · intro h c hc
          have h' := h (Equiv.swap a b c) (fun heq => hc (by
            have := congrArg (Equiv.swap a b) heq; simpa using this))
          simpa using h'
        · intro h c hc
          exact h (Equiv.swap a b c) (fun heq => hc (by
            have := congrArg (Equiv.swap a b) heq; simpa using this))
      dsimp only [Function.comp_apply]
      exact if_congr hiff (by rw [Equiv.swap_apply_self]) rfl
    have hcomm_U : ∀ U : Matrix (QubitVec n) (QubitVec n) ℂ,
        (conservedOpKB n B).mat * tensorPowerOp B U =
          tensorPowerOp B U * (conservedOpKB n B).mat := fun U =>
      hcomm_KB _ fun a b x y => by
        simp only [tensorPowerOp, Matrix.of_apply, Function.comp_apply]
        exact Equiv.prod_comp (Equiv.swap a b) (fun k => U (x k) (y k))
    -- Expectation value `Tr(ω^{⊗ B} K_B) = v_* - (d^2 - d p) / (4 B) ≥ (1 - 2/B) v_*`
    have hexp_KB : (productMState ω B).exp_val (conservedOpKB n B) =
        v_star - (d_dim ^ 2 - d_dim * p) / (4 * (B : ℝ)) := by
      have hPA : ∀ P : PauliString n,
          (productMState ω B).exp_val (batchAvgA B pauliHerm P ^ 2) =
            1 / (B : ℝ) + (1 - 1 / (B : ℝ)) * (ω.exp_val (pauliHerm P)) ^ 2 := by
        intro P
        -- Use `var_avgRegisterOp` on the 1-element list `fun _ : Fin 1 => pauliHerm P`
        have hv := var_avgRegisterOp (show 0 < B by omega) (fun _ : Fin 1 => pauliHerm P) ω
        simp only [regVarSum, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hv
        have hmean : (productMState ω B).exp_val (avgRegisterOp B (pauliHerm P)) = ω.exp_val (pauliHerm P) := by
          unfold avgRegisterOp
          change Complex.re ((productMState ω B).m * (((B : ℝ)⁻¹) • ∑ k : Fin B, regHerm k (pauliHerm P)).mat).trace = _
          rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Matrix.mul_smul, Matrix.trace_smul,
            Complex.real_smul, Complex.re_ofReal_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
          have hterm : ∀ k : Fin B, ((productMState ω B).m * (regHerm k (pauliHerm P)).mat).trace.re =
              ω.exp_val (pauliHerm P) := fun k => productMState_exp_val_regHerm ω k (pauliHerm P)
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hB_ne]
        have hP1 : ω.exp_val (pauliHerm P ^ 2) = 1 := by
          have hsq : pauliHerm P ^ 2 = 1 := by
            apply hermitianMat_ext; rw [HermitianMat.mat_pow, sq, pauliHerm_mat, pauliMat_sq_one]; rfl
          rw [hsq]; change ⟪ω.M, (1 : HermitianMat (QubitVec n) ℂ)⟫ = 1; simp
        have havg_eq : avgRegisterOp B (pauliHerm P) = batchAvgA B pauliHerm P := rfl
        rw [hmean, havg_eq, hP1] at hv
        field_simp [hB_ne] at hv ⊢
        linarith
      unfold conservedOpKB
      change ⟪(productMState ω B).M, (1 / 4 : ℝ) •
          ((N_real • (1 : HermitianMat (Fin B → QubitVec n) ℂ)) -
            ∑ P : PauliString n, batchAvgA B pauliHerm P ^ 2)⟫ = _
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, inner_sum]
      have h1 : ⟪(productMState ω B).M, (1 : HermitianMat (Fin B → QubitVec n) ℂ)⟫ = 1 := by simp
      rw [h1, mul_one]
      have hsum_A : ∑ P : PauliString n, ⟪(productMState ω B).M, batchAvgA B pauliHerm P ^ 2⟫ =
          d_dim ^ 2 / (B : ℝ) + (1 - 1 / (B : ℝ)) * (d_dim * p) := by
        have hrew : ∑ P : PauliString n, ⟪(productMState ω B).M, batchAvgA B pauliHerm P ^ 2⟫ =
            ∑ P : PauliString n, (1 / (B : ℝ) + (1 - 1 / (B : ℝ)) * (ω.exp_val (pauliHerm P)) ^ 2) :=
          Finset.sum_congr rfl fun P _ => hPA P
        rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, ← Finset.mul_sum, pauli_parseval ω]
        have hP1 : Fintype.card Pauli1 = 4 := by decide
        rw [hP1, nsmul_eq_mul]
        have h4d2 : ((4 ^ n : ℕ) : ℝ) = d_dim ^ 2 := by
          push_cast; dsimp [d_dim]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [h4d2]; dsimp [p]; ring
      rw [hsum_A]
      dsimp [v_star]
      field_simp [hB_ne]; ring
    have hge_floor : (1 - 2 / (B : ℝ)) * v_star ≤ (productMState ω B).exp_val (conservedOpKB n B) := by
      rw [hexp_KB]
      have hp1 : p ≤ 1 := (statePurity_bounds ω).2
      have hd_nn : 0 ≤ d_dim := by dsimp [d_dim]; positivity
      have hdiff : 2 * v_star - (d_dim ^ 2 - d_dim * p) / 4 = d_dim * (1 - p) / 4 := by
        dsimp [v_star]; linarith [h2N]
      have hnum : (d_dim ^ 2 - d_dim * p) / 4 ≤ 2 * v_star := by
        have : 0 ≤ d_dim * (1 - p) / 4 := by nlinarith
        linarith
      have hdiv : (d_dim ^ 2 - d_dim * p) / (4 * (B : ℝ)) ≤ (2 / (B : ℝ)) * v_star := by
        have h := div_le_div_of_nonneg_right hnum hB_pos.le
        linarith [show (d_dim ^ 2 - d_dim * p) / 4 / (B : ℝ) = (d_dim ^ 2 - d_dim * p) / (4 * (B : ℝ)) by ring,
          show 2 * v_star / (B : ℝ) = (2 / (B : ℝ)) * v_star by ring]
      linarith
    exact ⟨hKB_le, hcomm_A, hcomm_D, hcomm_U, hexp_KB, hge_floor⟩
  · -- (3) Exact sharpness of `1 - 2 / B` at every even `B = 2 * m` (`m ≥ 1`)
    intro m hm
    refine ⟨symBellPairVec_ne_zero n m, ?_⟩
    set B : ℕ := 2 * m
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
    have hB_ne : (B : ℝ) ≠ 0 := hB_pos.ne'
    have hB_cne : (B : ℂ) ≠ 0 := by exact_mod_cast hB_ne
    rw [hspread_eq B (by omega), HermitianMat.mat_add, Matrix.add_mulVec]
    have hnonreal_kill : ((1 / 4 : ℝ) • ∑ P ∈ Finset.univ.filter (fun P : PauliString n => isRealPauli P = false),
        batchAvgA B pauliHerm P ^ 2).mat *ᵥ symBellPairVec n m = 0 := by
      rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
      set Smat : Matrix (Fin B → QubitVec n) (Fin B → QubitVec n) ℂ :=
        ∑ P ∈ Finset.univ.filter (fun P : PauliString n => isRealPauli P = false),
          (batchAvgA B pauliHerm P ^ 2).mat
      have hsc : (1 / 4 : ℝ) • Smat = (((1 / 4 : ℝ) : ℂ)) • Smat := by ext x y; simp [Complex.real_smul]
      rw [hsc, Matrix.smul_mulVec]
      dsimp [Smat]
      rw [Matrix.sum_mulVec]
      have h0 : ∑ P ∈ Finset.univ.filter (fun P : PauliString n => isRealPauli P = false),
          (batchAvgA B pauliHerm P ^ 2).mat *ᵥ symBellPairVec n m = 0 := by
        refine Finset.sum_eq_zero fun P hP => ?_
        rw [HermitianMat.mat_pow, sq, ← Matrix.mulVec_mulVec,
          nonreal_batchAvgA_mulVec_symBellPairVec (Finset.mem_filter.mp hP).2, Matrix.mulVec_zero]
      rw [h0, smul_zero]
    rw [hnonreal_kill, add_zero]
    unfold conservedOpKB
    rw [HermitianMat.mat_smul, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
      sum_batchAvgA_pauli_sq_eq]
    have hsum_swap : (∑ a : Fin B, ∑ b ∈ Finset.univ.erase a, swapRegOp a b) *ᵥ symBellPairVec n m =
        ((B : ℂ) * ((B : ℂ) - 1)) • symBellPairVec n m := by
      rw [Matrix.sum_mulVec]
      have hinner : ∀ a : Fin B,
          (∑ b ∈ Finset.univ.erase a, swapRegOp a b) *ᵥ symBellPairVec n m =
            ((B : ℂ) - 1) • symBellPairVec n m := by
        intro a
        rw [Matrix.sum_mulVec]
        have hsw : ∀ b : Fin B, swapRegOp a b *ᵥ symBellPairVec n m = symBellPairVec n m :=
          fun b => swapRegOp_mulVec_symBellPairVec n m a b
        simp_rw [hsw]
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
          Nat.cast_sub (show 1 ≤ B by omega), Nat.cast_one]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    set Tmat : Matrix (Fin B → QubitVec n) (Fin B → QubitVec n) ℂ :=
      (((B : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) •
        (((B : ℂ) * (4 ^ n : ℂ)) • (1 : Matrix (Fin B → QubitVec n) (Fin B → QubitVec n) ℂ) +
          (2 ^ n : ℂ) • ∑ a : Fin B, ∑ b ∈ Finset.univ.erase a, swapRegOp a b)
    have hsc1 : (1 / 4 : ℝ) • (N_real • (1 : Matrix (Fin B → QubitVec n) (Fin B → QubitVec n) ℂ) - Tmat) =
        ((1 / 4 : ℝ) : ℂ) • ((N_real : ℂ) • (1 : Matrix (Fin B → QubitVec n) (Fin B → QubitVec n) ℂ) - Tmat) := by
      ext x y; simp [Complex.real_smul]
    change ((1 / 4 : ℝ) • (N_real • (1 : Matrix (Fin B → QubitVec n) (Fin B → QubitVec n) ℂ) - Tmat)) *ᵥ
        symBellPairVec n m = _
    rw [hsc1, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    dsimp [Tmat]
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, hsum_swap]
    ext z
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    rw [hmin_eq]
    have hcoef_R : (1 / 4 : ℝ) * (N_real - (B : ℝ)⁻¹ ^ 2 * ((B : ℝ) * (4 ^ n : ℝ) +
        (2 ^ n : ℝ) * ((B : ℝ) * ((B : ℝ) - 1)))) =
        (1 - 2 / (B : ℝ)) * ((N_real - d_dim) / 4) := by
      have h4d2 : (4 ^ n : ℝ) = d_dim ^ 2 := by
        dsimp [d_dim]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h2d : (2 ^ n : ℝ) = d_dim := rfl
      rw [h4d2, h2d]
      field_simp [hB_ne]
      nlinarith [h2N]
    have hcoef_C : ((1 / 4 : ℝ) : ℂ) * ((N_real : ℂ) - (((B : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) *
        ((B : ℂ) * (4 ^ n : ℂ) + (2 ^ n : ℂ) * ((B : ℂ) * ((B : ℂ) - 1)))) =
        (((1 - 2 / (B : ℝ)) * ((N_real - d_dim) / 4) : ℝ) : ℂ) := by
      rw [← hcoef_R]; push_cast; ring
    calc ((1 / 4 : ℝ) : ℂ) * ((N_real : ℂ) * symBellPairVec n m z -
          (((B : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) * (((B : ℂ) * (4 ^ n : ℂ)) * symBellPairVec n m z +
            (2 ^ n : ℂ) * (((B : ℂ) * ((B : ℂ) - 1)) * symBellPairVec n m z)))
        = (((1 / 4 : ℝ) : ℂ) * ((N_real : ℂ) - (((B : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) *
            ((B : ℂ) * (4 ^ n : ℂ) + (2 ^ n : ℂ) * ((B : ℂ) * ((B : ℂ) - 1))))) *
          symBellPairVec n m z := by ring
      _ = (((1 - 2 / ((2 * m : ℕ) : ℝ)) * ((N_real - d_dim) / 4) : ℝ) : ℂ) *
          symBellPairVec n m z := by rw [hcoef_C]

end WUP.WeakMeasurement
