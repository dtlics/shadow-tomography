import WUP.Foundations
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin

/-!
# Fermionic Excitation Pool Core, Cubic Square & Protocol Combinators (`WUP.FermionicPool.UpperCore`)

Formalizes Appendix K.1 (`app_pool.tex:11–123`) and protocol/POVM combinators of
*What Uncertainty Protects*, using genuine Jordan-Wigner Majorana and fermionic operators
(`majoranaMat`, `fermiAnn`, `fermiCre`), Pauli matrices (`pauliMat`), quantum states (`MState`),
measurements (`POVM`), and adaptive batch protocols (`AdaptiveBatchProtocol`) from `WUP.Foundations`.

## Exported Main Theorems
1. `excitation_pauli_expansion` (`app_pool.tex:11–90`)
2. `cubic_square_identity` (`eq:triple-square`) & `lem_triple` (Lemma K.1, `lem:triple`)
3. Composable `AdaptiveBatchProtocol` combinators, randomized single- and two-copy POVMs,
   Bell screening & halving-weight greedy-matching schedule lemma (`app_pool.tex:124–150`)
-/

noncomputable section

namespace WUP.FermionicPool

open BigOperators Finset Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace

/-! ## Section 0: Commuting Involution POVMs, Anticommutation Uncertainty & Reversed Shifts -/

section QuantumHelpers

variable {d : Type} [Fintype d] [DecidableEq d]

lemma exp_val_finset_sum {ι : Type*} (s : Finset ι) (f : ι → HermitianMat d ℂ) (ρ : MState d) :
    ρ.exp_val (∑ i ∈ s, f i) = ∑ i ∈ s, ρ.exp_val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ρ.exp_val_add, ih]

/-- Variance nonnegativity for any Hermitian observable: `(Tr(ρ H))^2 ≤ Tr(ρ H^2)`. -/
lemma exp_val_sq_le_exp_val_pow_two (ρ : MState d) (H : HermitianMat d ℂ) :
    (ρ.exp_val H) ^ 2 ≤ ρ.exp_val (H ^ 2) := by
  set μ := ρ.exp_val H
  have hpsd : 0 ≤ (H - μ • (1 : HermitianMat d ℂ)) ^ 2 := by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
    have hH := (H - μ • (1 : HermitianMat d ℂ)).H
    nth_rw 1 [← hH]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hexp : (H - μ • (1 : HermitianMat d ℂ)) ^ 2 =
      H ^ 2 - (2 * μ) • H + (μ ^ 2) • (1 : HermitianMat d ℂ) := by
    ext x y
    have hmul : (H.mat - (μ : ℂ) • (1 : Matrix d d ℂ)) * (H.mat - (μ : ℂ) • 1) =
        H.mat * H.mat - ((2 * μ : ℝ) : ℂ) • H.mat + ((μ ^ 2 : ℝ) : ℂ) • 1 := by
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    have hxy := congrFun₂ hmul x y
    simp only [HermitianMat.mat_pow, HermitianMat.mat_sub, HermitianMat.mat_add,
      HermitianMat.mat_smul, HermitianMat.mat_one, sq, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Matrix.one_apply]
    simpa only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, sq] using hxy
  have hnn := ρ.exp_val_nonneg hpsd
  rw [hexp, ρ.exp_val_add, ρ.exp_val_sub, ρ.exp_val_smul, ρ.exp_val_smul, ρ.exp_val_one] at hnn
  dsimp [μ] at hnn
  linarith

/-- Spectral square bound: if every mixed state satisfies `(Tr(ρ H))^2 ≤ M`, then `H^2 ≤ M • 1`. -/
lemma hermitian_sq_le_of_exp_val_sq_le [Nonempty d] (H : HermitianMat d ℂ) {M : ℝ}
    (hbound : ∀ σ : MState d, (σ.exp_val H) ^ 2 ≤ M) :
    H ^ 2 ≤ M • (1 : HermitianMat d ℂ) := by
  rw [HermitianMat.le_iff]
  have hspec := H.H.spectral_theorem
  set U := (H.H.eigenvectorUnitary : Matrix d d ℂ)
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp H.H.eigenvectorUnitary.2
  have hH_diag : H.mat = U * Matrix.diagonal (fun i => (H.H.eigenvalues i : ℂ)) * Uᴴ := by
    change H.mat = U * Matrix.diagonal (fun i => (H.H.eigenvalues i : ℂ)) * star U
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hspec
  have hH2_diag : H.mat * H.mat =
      U * Matrix.diagonal (fun i => ((H.H.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hH_diag]
    have hU'U : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp H.H.eigenvectorUnitary.2
    calc U * Matrix.diagonal (fun i => (H.H.eigenvalues i : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => (H.H.eigenvalues i : ℂ)) * Uᴴ)
        = U * Matrix.diagonal (fun i => (H.H.eigenvalues i : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => (H.H.eigenvalues i : ℂ)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (H.H.eigenvalues i : ℂ)) *
          Matrix.diagonal (fun i => (H.H.eigenvalues i : ℂ))) * Uᴴ := by
            rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((H.H.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij, sq]
  have hM_diag : (M : ℝ) • (1 : Matrix d d ℂ) =
      U * Matrix.diagonal (fun _ : d => (M : ℂ)) * Uᴴ := by
    have hcomm : U * Matrix.diagonal (fun _ : d => (M : ℂ)) = (M : ℂ) • U := by
      ext i j; simp [Matrix.mul_diagonal, mul_comm]
    rw [hcomm, Matrix.smul_mul, hUU]
    ext i j; simp [Complex.real_smul]
  have hdiff : (M • (1 : HermitianMat d ℂ) - H ^ 2).mat =
      U * Matrix.diagonal (fun i => ((M - H.H.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
      HermitianMat.mat_pow, sq, hM_diag, hH2_diag, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiff]
  have heig_le : ∀ i : d, H.H.eigenvalues i ^ 2 ≤ M := by
    intro i
    let v := H.H.eigenvectorBasis i
    have hv_norm : ∑ x : d, ‖v.ofLp x‖ ^ 2 = 1 := by
      have h1 := v.norm_sq_eq
      have hunit : ‖v‖ = 1 := H.H.eigenvectorBasis.orthonormal.1 i
      rw [hunit, one_pow] at h1
      exact h1.symm
    let ψ : Ket d := ⟨v.ofLp, hv_norm⟩
    have hv_eig : H.mat *ᵥ v.ofLp = (H.H.eigenvalues i : ℂ) • v.ofLp := by
      simpa [v] using H.H.mulVec_eigenvectorBasis i
    have hexp_eq : (MState.pure ψ).exp_val H = H.H.eigenvalues i := by
      have htr : ((MState.pure ψ).m * H.mat).trace = (H.H.eigenvalues i : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.pure_apply, ψ]
        have hswap :
            ∑ a : d, ∑ b : d, v.ofLp a * star (v.ofLp b) * H.mat b a =
              ∑ b : d, star (v.ofLp b) * (∑ a : d, H.mat b a * v.ofLp a) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        change ∑ a : d, ∑ b : d, v.ofLp a * star (v.ofLp b) * H.mat b a = _
        rw [hswap]
        have hvec : ∀ b : d, ∑ a : d, H.mat b a * v.ofLp a = (H.H.eigenvalues i : ℂ) * v.ofLp b := by
          intro b
          simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hv_eig b
        simp_rw [hvec]
        have hpull :
            ∑ b : d, star (v.ofLp b) * ((H.H.eigenvalues i : ℂ) * v.ofLp b) =
              (H.H.eigenvalues i : ℂ) * ∑ b : d, ((‖v.ofLp b‖ ^ 2 : ℝ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [show star (v.ofLp b) * ((H.H.eigenvalues i : ℂ) * v.ofLp b) =
              (H.H.eigenvalues i : ℂ) * (v.ofLp b * star (v.ofLp b)) by ring]
          congr 1
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hpull, ← Complex.ofReal_sum, hv_norm]
        simp
      change RCLike.re (((MState.pure ψ).M.mat * H.mat).trace) = H.H.eigenvalues i
      rw [MState.mat_M, htr]
      simp
    have hb := hbound (MState.pure ψ)
    rwa [hexp_eq] at hb
  have hdiag : (Matrix.diagonal (fun i => ((M - H.H.eigenvalues i ^ 2 : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast sub_nonneg.mpr (heig_le i)
  exact hdiag.mul_mul_conjTranspose_same U

/-- General anticommutation uncertainty bound for any finite family of pairwise anticommuting
    Hermitian involutions (`A_i^2 = I`, `A_i A_j = -A_j A_i` for `i ≠ j`):
    for every mixed state `σ`, `∑_{i ∈ s} ⟨A_i⟩_σ^2 ≤ 1`. -/
theorem anticomm_involution_uncertainty {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (A : ι → HermitianMat d ℂ)
    (hsq : ∀ i ∈ s, (A i).mat * (A i).mat = 1)
    (hanti : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A i).mat * (A j).mat = -((A j).mat * (A i).mat))
    (σ : MState d) :
    ∑ i ∈ s, (σ.exp_val (A i)) ^ 2 ≤ 1 := by
  let c : ι → ℝ := fun i => σ.exp_val (A i)
  let H : HermitianMat d ℂ := ∑ i ∈ s, c i • A i
  have hH_mat : H.mat = ∑ i ∈ s, (c i : ℂ) • (A i).mat := by
    simp [H, HermitianMat.mat_finset_sum]
  have hH2_mat : H.mat * H.mat =
      ((∑ i ∈ s, (c i) ^ 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
    rw [hH_mat, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hsplit : ∀ i ∈ s,
        ∑ j ∈ s, ((c i : ℂ) * (c j : ℂ)) • ((A i).mat * (A j).mat) =
          ((c i : ℂ) * (c i : ℂ)) • (1 : Matrix d d ℂ) +
          ∑ j ∈ s.erase i, ((c i : ℂ) * (c j : ℂ)) • ((A i).mat * (A j).mat) := by
      intro i hi
      rw [← Finset.add_sum_erase _ _ hi, hsq i hi]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hdiag : ∑ i ∈ s, ((c i : ℂ) * (c i : ℂ)) • (1 : Matrix d d ℂ) =
        ((∑ i ∈ s, (c i) ^ 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
      rw [← Finset.sum_smul]
      congr 1; push_cast
      refine Finset.sum_congr rfl fun i _ => by ring
    have hoff : ∑ i ∈ s, ∑ j ∈ s.erase i,
        ((c i : ℂ) * (c j : ℂ)) • ((A i).mat * (A j).mat) = 0 := by
      set T := ∑ i ∈ s, ∑ j ∈ s.erase i,
        ((c i : ℂ) * (c j : ℂ)) • ((A i).mat * (A j).mat)
      have hprod : T = ∑ p ∈ (s ×ˢ s).filter (fun p : ι × ι => p.1 ≠ p.2),
          ((c p.1 : ℂ) * (c p.2 : ℂ)) • ((A p.1).mat * (A p.2).mat) := by
        simp only [T]
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_erase] at hx
          simp [hx.1, hx.2.2, Ne.symm hx.2.1]
        · intro x₁ _ x₂ _ h
          cases x₁; cases x₂; simp_all
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp
          exact ⟨⟨p.1, p.2⟩, by simp [hp.1.1, hp.1.2, Ne.symm hp.2], rfl⟩
        · intro _ _; rfl
      have hneg : T = -T := by
        conv_lhs => rw [hprod]
        conv_rhs => rw [hprod, ← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, Ne.symm hp.2⟩
        · intro p₁ _ p₂ _ h; ext <;> simp_all
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp
          exact ⟨(p.2, p.1), by simp [hp.1.1, hp.1.2, Ne.symm hp.2], rfl⟩
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp
          dsimp
          rw [hanti p.1 hp.1.1 p.2 hp.1.2 hp.2, smul_neg, mul_comm (c p.1 : ℂ)]
      have h2 : (2 : ℂ) • T = 0 := by
        rw [two_smul]
        conv_lhs => rhs; rw [hneg]
        simp
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hdiag, hoff, add_zero]
  have hH2 : H ^ 2 = (∑ i ∈ s, (c i) ^ 2) • (1 : HermitianMat d ℂ) := by
    ext x y
    rw [HermitianMat.mat_pow, sq, hH2_mat]
    simp [Complex.real_smul]
  have hmean : σ.exp_val H = ∑ i ∈ s, (c i) ^ 2 := by
    simp only [H, exp_val_finset_sum, MState.exp_val_smul, c, sq]
  have hvar := exp_val_sq_le_exp_val_pow_two σ H
  rw [hmean, hH2, σ.exp_val_smul, σ.exp_val_one, mul_one] at hvar
  set S := ∑ i ∈ s, (c i) ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg (c i)
  by_cases h0 : S = 0
  · linarith
  · have hpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm h0)
    nlinarith

/-- Single Hermitian involution projector `(1/2)(I ± A)` for `b : Bool` (`true ↦ +1`, `false ↦ -1`). -/
def involutionProjMat (A : Matrix d d ℂ) (b : Bool) : Matrix d d ℂ :=
  ((1 / 2 : ℂ)) • (1 + (if b then (1 : ℂ) else -1) • A)

omit [Fintype d] in
lemma involutionProjMat_hermitian {A : Matrix d d ℂ} (hH : A.IsHermitian) (b : Bool) :
    (involutionProjMat A b).IsHermitian := by
  unfold involutionProjMat
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hH.eq]
  cases b <;> simp

lemma involutionProjMat_sq {A : Matrix d d ℂ} (hsq : A * A = 1) (b : Bool) :
    involutionProjMat A b * involutionProjMat A b = involutionProjMat A b := by
  unfold involutionProjMat
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h14 : (1 / 2 : ℂ) * (1 / 2) = (1 / 4 : ℂ) := by norm_num
  rw [h14]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul]
    have hmul : (1 + -A) * (1 + -A) = (2 : ℂ) • (1 + -A) := by
      simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
        Matrix.mul_neg, neg_neg, hsq]
      ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hmul, smul_smul]; norm_num
  · simp only [↓reduceIte, one_smul]
    have hmul : (1 + A) * (1 + A) = (2 : ℂ) • (1 + A) := by
      simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hsq]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hmul, smul_smul]; norm_num

omit [Fintype d] in
lemma involutionProjMat_add (A : Matrix d d ℂ) :
    involutionProjMat A true + involutionProjMat A false = 1 := by
  unfold involutionProjMat
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ↓reduceIte, Bool.false_eq_true]
  ring

omit [Fintype d] in
lemma involutionProjMat_sub (A : Matrix d d ℂ) :
    involutionProjMat A true - involutionProjMat A false = A := by
  unfold involutionProjMat
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ↓reduceIte,
    Bool.false_eq_true]
  ring

lemma involutionProjMat_comm {A B : Matrix d d ℂ} (hAB : A * B = B * A) (b₁ b₂ : Bool) :
    involutionProjMat A b₁ * involutionProjMat B b₂ =
      involutionProjMat B b₂ * involutionProjMat A b₁ := by
  unfold involutionProjMat
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
  congr 1
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hAB]
  rw [mul_comm (if b₁ then (1 : ℂ) else -1) (if b₂ then (1 : ℂ) else -1)]
  abel

/-- Ordered list product of matrices in `Matrix d d ℂ`. -/
def matListProd : List (Matrix d d ℂ) → Matrix d d ℂ
  | [] => 1
  | M :: Ms => M * matListProd Ms

lemma matListProd_comm_left {M : Matrix d d ℂ} :
    ∀ {Ls : List (Matrix d d ℂ)}, (∀ A ∈ Ls, M * A = A * M) →
      M * matListProd Ls = matListProd Ls * M
  | [], _ => by simp [matListProd]
  | A :: Ls, h => by
      simp only [matListProd]
      rw [← Matrix.mul_assoc, h A (by simp), Matrix.mul_assoc,
        matListProd_comm_left (fun B hB => h B (by simp [hB])), Matrix.mul_assoc]

lemma matListProd_hermitian_of_comm :
    ∀ {Ls : List (Matrix d d ℂ)},
      (∀ A ∈ Ls, A.IsHermitian) →
      (∀ A ∈ Ls, ∀ B ∈ Ls, A * B = B * A) →
      (matListProd Ls).IsHermitian
  | [], _, _ => by simp [matListProd]
  | A :: Ls, hH, hC => by
      simp only [matListProd]
      have hA : A.IsHermitian := hH A (by simp)
      have hLs : (matListProd Ls).IsHermitian :=
        matListProd_hermitian_of_comm (fun B hB => hH B (by simp [hB]))
          (fun B hB C hC' => hC B (by simp [hB]) C (by simp [hC']))
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.eq, hLs.eq]
      exact (matListProd_comm_left (fun B hB => hC A (by simp) B (by simp [hB]))).symm

lemma matListProd_sq_of_comm :
    ∀ {Ls : List (Matrix d d ℂ)},
      (∀ A ∈ Ls, A * A = A) →
      (∀ A ∈ Ls, ∀ B ∈ Ls, A * B = B * A) →
      matListProd Ls * matListProd Ls = matListProd Ls
  | [], _, _ => by simp [matListProd]
  | A :: Ls, hsq, hC => by
      simp only [matListProd]
      have hcomm : A * matListProd Ls = matListProd Ls * A :=
        matListProd_comm_left (fun B hB => hC A (by simp) B (by simp [hB]))
      have hLs : matListProd Ls * matListProd Ls = matListProd Ls :=
        matListProd_sq_of_comm (Ls := Ls)
          (fun B hB => hsq B (by simp [hB]))
          (fun B hB C hC' => hC B (by simp [hB]) C (by simp [hC']))
      calc A * matListProd Ls * (A * matListProd Ls)
          = A * (matListProd Ls * A) * matListProd Ls := by simp only [Matrix.mul_assoc]
        _ = A * (A * matListProd Ls) * matListProd Ls := by rw [← hcomm]
        _ = (A * A) * (matListProd Ls * matListProd Ls) := by simp only [Matrix.mul_assoc]
        _ = A * matListProd Ls := by rw [hsq A (by simp), hLs]

/-- Effect matrix for outcome `σ : Fin k → Bool` when jointly measuring commuting involutions `A`. -/
def commutingInvolutionEffectMat {k : ℕ} (A : Fin k → HermitianMat d ℂ) (σ : Fin k → Bool) :
    Matrix d d ℂ :=
  matListProd ((List.finRange k).map fun r => involutionProjMat (A r).mat (σ r))

lemma commutingInvolutionEffectMat_hermitian {k : ℕ} (A : Fin k → HermitianMat d ℂ)
    (hcomm : ∀ r s : Fin k, (A r).mat * (A s).mat = (A s).mat * (A r).mat)
    (σ : Fin k → Bool) :
    (commutingInvolutionEffectMat A σ).IsHermitian := by
  unfold commutingInvolutionEffectMat
  apply matListProd_hermitian_of_comm
  · intro M hM
    rcases List.mem_map.mp hM with ⟨r, _, rfl⟩
    exact involutionProjMat_hermitian (A r).H (σ r)
  · intro M hM N hN
    rcases List.mem_map.mp hM with ⟨r, _, rfl⟩
    rcases List.mem_map.mp hN with ⟨s, _, rfl⟩
    exact involutionProjMat_comm (hcomm r s) (σ r) (σ s)

lemma commutingInvolutionEffectMat_psd {k : ℕ} (A : Fin k → HermitianMat d ℂ)
    (hsq : ∀ r : Fin k, (A r).mat * (A r).mat = 1)
    (hcomm : ∀ r s : Fin k, (A r).mat * (A s).mat = (A s).mat * (A r).mat)
    (σ : Fin k → Bool) :
    (commutingInvolutionEffectMat A σ).PosSemidef := by
  have hH := commutingInvolutionEffectMat_hermitian A hcomm σ
  have hidem : commutingInvolutionEffectMat A σ * commutingInvolutionEffectMat A σ =
      commutingInvolutionEffectMat A σ := by
    unfold commutingInvolutionEffectMat
    apply matListProd_sq_of_comm
    · intro M hM
      rcases List.mem_map.mp hM with ⟨r, _, rfl⟩
      exact involutionProjMat_sq (hsq r) (σ r)
    · intro M hM N hN
      rcases List.mem_map.mp hM with ⟨r, _, rfl⟩
      rcases List.mem_map.mp hN with ⟨s, _, rfl⟩
      exact involutionProjMat_comm (hcomm r s) (σ r) (σ s)
  rw [← hidem]
  nth_rw 1 [← hH.eq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Weighted sum over all `σ : Fin k → Bool` of `∏_{r ∈ S} (±1) • Π_σ` equals the product of
    `A r` for `r ∈ S` (taking `1` for `r ∉ S`). -/
lemma sum_commutingInvolutionEffectMat_sign_prod :
    ∀ {k : ℕ} (A : Fin k → HermitianMat d ℂ) (S : Finset (Fin k)),
      ∑ σ : Fin k → Bool,
        (∏ r ∈ S, (if σ r then (1 : ℂ) else -1)) • commutingInvolutionEffectMat A σ =
        matListProd ((List.finRange k).map fun r => if r ∈ S then (A r).mat else 1)
  | 0, A, S => by
      have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
      subst hS
      simp [commutingInvolutionEffectMat, matListProd]
  | k + 1, A, S => by
      let A' : Fin k → HermitianMat d ℂ := fun r => A r.succ
      let S' : Finset (Fin k) := S.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h)
      let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun σ => (σ 0, fun r => σ r.succ)
          left_inv := fun ⟨b, τ⟩ => by ext <;> simp
          right_inv := fun σ => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hhead : ∀ b : Bool, ∀ τ : Fin k → Bool,
          commutingInvolutionEffectMat A (Fin.cons b τ) =
            involutionProjMat (A 0).mat b * commutingInvolutionEffectMat A' τ := by
        intro b τ
        unfold commutingInvolutionEffectMat
        rw [List.finRange_succ, List.map_cons, matListProd]
        simp [A', List.map_map, Function.comp_def]
      have hsign : ∀ b : Bool, ∀ τ : Fin k → Bool,
          (∏ r ∈ S, if Fin.cons (α := fun _ => Bool) b τ r then (1 : ℂ) else -1) =
            (if (0 : Fin (k + 1)) ∈ S then (if b then (1 : ℂ) else -1) else 1) *
            (∏ r ∈ S', if τ r then (1 : ℂ) else -1) := by
        intro b τ
        have hsub : S.erase 0 = S'.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            rw [Finset.mem_erase, Finset.mem_map]
            simp only [Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right, S']
            exact ⟨fun h => Finset.mem_preimage.mpr h.2, fun h => ⟨Fin.succ_ne_zero j, Finset.mem_preimage.mp h⟩⟩
        by_cases h0 : (0 : Fin (k + 1)) ∈ S
        · rw [← Finset.mul_prod_erase S _ h0, hsub, Finset.prod_map]
          simp [h0]
        · have heq : S = S.erase 0 := (Finset.erase_eq_of_notMem h0).symm
          conv_lhs => rw [heq, hsub, Finset.prod_map]
          simp only [h0, ↓reduceIte, one_mul]
          refine Finset.prod_congr rfl fun r _ => ?_
          have hc : Fin.cons (α := fun _ => Bool) b τ r.succ = τ r :=
            Fin.cons_succ (α := fun _ => Bool) b τ r
          simp only [Function.Embedding.coeFn_mk, hc]
      have hterm : ∀ (b : Bool) (τ : Fin k → Bool),
          (∏ r ∈ S, if Fin.cons (α := fun _ => Bool) b τ r then (1 : ℂ) else -1) •
            commutingInvolutionEffectMat A (Fin.cons b τ) =
          ((if (0 : Fin (k + 1)) ∈ S then (if b then (1 : ℂ) else -1) else 1) •
            involutionProjMat (A 0).mat b) *
          ((∏ r ∈ S', if τ r then (1 : ℂ) else -1) • commutingInvolutionEffectMat A' τ) := by
        intro b τ
        rw [hhead, hsign, ← smul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]
      simp_rw [e, Equiv.coe_fn_mk, hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [sum_commutingInvolutionEffectMat_sign_prod A' S']
      rw [Fintype.sum_bool, List.finRange_succ, List.map_cons, matListProd]
      have htail : ((List.finRange k).map Fin.succ).map (fun r => if r ∈ S then (A r).mat else 1) =
          (List.finRange k).map (fun r => if r ∈ S' then (A' r).mat else 1) := by
        rw [List.map_map]
        refine List.map_congr_left fun r _ => ?_
        have hm : r ∈ S' ↔ r.succ ∈ S := Finset.mem_preimage
        simp only [Function.comp_apply, A', hm]
      rw [htail]
      congr 1
      by_cases h0 : (0 : Fin (k + 1)) ∈ S
      · simp only [h0, ↓reduceIte, Bool.false_eq_true, one_smul, neg_smul, ← sub_eq_add_neg]
        exact involutionProjMat_sub (A 0).mat
      · simp only [h0, ↓reduceIte, one_smul]
        exact involutionProjMat_add (A 0).mat

/-- **Genuine joint projective POVM** for any finite family of pairwise commuting Hermitian
    involutions `A : Fin k → HermitianMat d ℂ` (`A_r^2 = I`, `[A_r, A_s] = 0`). -/
def commutingInvolutionPOVM {k : ℕ} (A : Fin k → HermitianMat d ℂ)
    (hsq : ∀ r : Fin k, (A r).mat * (A r).mat = 1)
    (hcomm : ∀ r s : Fin k, (A r).mat * (A s).mat = (A s).mat * (A r).mat) :
    POVM (Fin k → Bool) d where
  mats := fun σ => ⟨commutingInvolutionEffectMat A σ, commutingInvolutionEffectMat_hermitian A hcomm σ⟩
  nonneg := fun σ => HermitianMat.zero_le_iff.mpr (commutingInvolutionEffectMat_psd A hsq hcomm σ)
  normalized := by
    ext i j
    let f : (Fin k → Bool) → HermitianMat d ℂ :=
      fun σ => ⟨commutingInvolutionEffectMat A σ, commutingInvolutionEffectMat_hermitian A hcomm σ⟩
    have hmat : (∑ σ : Fin k → Bool, f σ).mat =
        ∑ σ : Fin k → Bool, commutingInvolutionEffectMat A σ :=
      HermitianMat.mat_finset_sum f Finset.univ
    change (∑ σ : Fin k → Bool, f σ).mat i j = (1 : Matrix d d ℂ) i j
    rw [hmat]
    have h0 := sum_commutingInvolutionEffectMat_sign_prod A ∅
    have h1 : matListProd ((List.finRange k).map fun _ : Fin k => (1 : Matrix d d ℂ)) = 1 := by
      have hgen : ∀ l : List (Fin k),
          matListProd (l.map fun _ => (1 : Matrix d d ℂ)) = 1 := by
        intro l; induction l with
        | nil => rfl
        | cons _ t ih => rw [List.map_cons, matListProd, ih, Matrix.one_mul]
      exact hgen _
    simp only [Finset.prod_empty, one_smul, Finset.notMem_empty, ↓reduceIte, h1] at h0
    exact congrFun₂ h0 i j

/-- Born-rule expectation of the product of outcome signs `∏_{r ∈ S} (±1)` under
    `commutingInvolutionPOVM` equals `Tr(ρ ∏_{r ∈ S} A_r)`. -/
theorem commutingInvolutionPOVM_exp_prod {k : ℕ} (A : Fin k → HermitianMat d ℂ)
    (hsq : ∀ r : Fin k, (A r).mat * (A r).mat = 1)
    (hcomm : ∀ r s : Fin k, (A r).mat * (A s).mat = (A s).mat * (A r).mat)
    (S : Finset (Fin k)) (ρ : MState d) :
    probExpect ((commutingInvolutionPOVM A hsq hcomm).measure ρ)
      (fun σ => ∏ r ∈ S, if σ r then (1 : ℝ) else -1) =
      RCLike.re ((ρ.m * matListProd ((List.finRange k).map
        fun r => if r ∈ S then (A r).mat else 1)).trace) := by
  have hsum := sum_commutingInvolutionEffectMat_sign_prod A S
  have hprod_cast : ∀ σ : Fin k → Bool,
      ((∏ r ∈ S, if σ r then (1 : ℝ) else -1 : ℝ) : ℂ) =
        ∏ r ∈ S, if σ r then (1 : ℂ) else -1 := by
    intro σ
    push_cast
    refine Finset.prod_congr rfl fun r _ => by cases σ r <;> simp
  unfold probExpect
  have hterm : ∀ σ : Fin k → Bool,
      (((commutingInvolutionPOVM A hsq hcomm).measure ρ σ : ℝ) *
        ∏ r ∈ S, if σ r then (1 : ℝ) else -1) =
      RCLike.re ((ρ.m * ((∏ r ∈ S, if σ r then (1 : ℂ) else -1) •
        commutingInvolutionEffectMat A σ)).trace) := by
    intro σ
    have hmeas : ((commutingInvolutionPOVM A hsq hcomm).measure ρ σ : ℝ) =
        RCLike.re ((ρ.m * commutingInvolutionEffectMat A σ).trace) := by
      change ⟪(commutingInvolutionPOVM A hsq hcomm).mats σ, ρ.M⟫ = _
      rw [real_inner_comm]
      rfl
    rw [hmeas, Matrix.mul_smul, Matrix.trace_smul, ← hprod_cast σ]
    simp only [RCLike.re_to_complex, smul_eq_mul, Complex.re_ofReal_mul]
    ring
  simp_rw [hterm, ← map_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hsum]

/-- Special case of `commutingInvolutionPOVM_exp_prod` for a single index `r : Fin k`:
    the Born-rule mean of outcome `σ r ∈ {±1}` is exactly `ρ.exp_val (A r)`. -/
theorem commutingInvolutionPOVM_exp_single {k : ℕ} (A : Fin k → HermitianMat d ℂ)
    (hsq : ∀ r : Fin k, (A r).mat * (A r).mat = 1)
    (hcomm : ∀ r s : Fin k, (A r).mat * (A s).mat = (A s).mat * (A r).mat)
    (r₀ : Fin k) (ρ : MState d) :
    probExpect ((commutingInvolutionPOVM A hsq hcomm).measure ρ)
      (fun σ => if σ r₀ then (1 : ℝ) else -1) = ρ.exp_val (A r₀) := by
  have h := commutingInvolutionPOVM_exp_prod A hsq hcomm {r₀} ρ
  simp only [Finset.prod_singleton, Finset.mem_singleton] at h
  rw [h]
  have hmat : matListProd ((List.finRange k).map fun r => if r = r₀ then (A r).mat else 1) =
      (A r₀).mat := by
    have hgen : ∀ l : List (Fin k), l.Nodup →
        matListProd (l.map fun r => if r = r₀ then (A r).mat else 1) =
          if r₀ ∈ l then (A r₀).mat else 1 := by
      intro l hl
      induction l with
      | nil => simp [matListProd]
      | cons a t ih =>
          rw [List.nodup_cons] at hl
          simp only [List.map_cons, matListProd, ih hl.2, List.mem_cons]
          by_cases ha : a = r₀
          · subst ha
            simp [hl.1]
          · simp [ha, Ne.symm ha]
    have h1 := hgen (List.finRange k) (List.nodup_finRange k)
    simpa [List.mem_finRange] using h1
  rw [hmat]
  rfl

/-- Exact closed form of `unitaryEvol P t = exp(-i t P)` for any Hermitian involution `P`:
    `unitaryEvol P t = cos t • 1 - i sin t • P`. -/
theorem unitaryEvol_involution (P : HermitianMat d ℂ) (hsq : P.mat * P.mat = 1) (t : ℝ) :
    unitaryEvol P t = (Real.cos t : ℂ) • (1 : Matrix d d ℂ) +
      (-Complex.I * (Real.sin t : ℂ)) • P.mat := by
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix d d ℂ)
  let g : ℝ → Matrix d d ℂ := fun s =>
    (Real.cos s : ℂ) • (1 : Matrix d d ℂ) + (-Complex.I * (Real.sin s : ℂ)) • P.mat
  let f : ℝ → Matrix d d ℂ := fun s => (unitaryEvol P s)ᴴ * g s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (((-Complex.I) • P.mat) * g s) s := by
    intro s
    have hcos : HasDerivAt (fun x : ℝ => (Real.cos x : ℂ) • (1 : Matrix d d ℂ))
        ((-(Real.sin s) : ℂ) • (1 : Matrix d d ℂ)) s := by
      have h1 : HasDerivAt (fun x : ℝ => Real.cos x) (-Real.sin s) s := Real.hasDerivAt_cos s
      have h2 := h1.smul_const (1 : Matrix d d ℂ)
      have hfun : (fun x : ℝ => (Real.cos x : ℂ) • (1 : Matrix d d ℂ)) =
          (fun x : ℝ => Real.cos x • (1 : Matrix d d ℂ)) := by
        funext x; ext i j; simp [Complex.real_smul]
      rw [hfun]
      convert h2 using 1
      ext i j; simp [Complex.real_smul]
    have hsin : HasDerivAt (fun x : ℝ => (-Complex.I * (Real.sin x : ℂ)) • P.mat)
        ((-Complex.I * (Real.cos s : ℂ)) • P.mat) s := by
      have h1 : HasDerivAt (fun x : ℝ => Real.sin x) (Real.cos s) s := Real.hasDerivAt_sin s
      have h2 := h1.smul_const ((-Complex.I) • P.mat)
      have hfun : (fun x : ℝ => (-Complex.I * (Real.sin x : ℂ)) • P.mat) =
          (fun x : ℝ => Real.sin x • ((-Complex.I) • P.mat)) := by
        funext x; ext i j; simp [Complex.real_smul]; ring
      rw [hfun]
      convert h2 using 1
      ext i j; simp [Complex.real_smul]; ring
    have hsum := hcos.add hsin
    refine hsum.congr_deriv ?_
    simp only [g, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, hsq]
    have hI : (-Complex.I * (Real.sin s : ℂ)) * (-Complex.I) = -(Real.sin s : ℂ) := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (Real.sin s : ℂ) * hI2
    rw [hI, add_comm]
    congr 2
    ring
  have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := by
    intro s
    have h1 := hasDerivAt_unitaryEvol_conjTranspose P s
    have h2 := hg_deriv s
    have hmul := h1.mul h2
    refine hmul.congr_deriv ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, neg_smul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc, add_neg_cancel]
  have hf_const : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun s => (hf_deriv s).differentiableAt)
      (fun s => (hf_deriv s).deriv) t 0
  have hf0 : f 0 = 1 := by simp [f, g]
  rw [hf0] at hf_const
  have hU : unitaryEvol P t * (unitaryEvol P t)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary P t)
  calc unitaryEvol P t
      = unitaryEvol P t * 1 := (Matrix.mul_one _).symm
    _ = unitaryEvol P t * ((unitaryEvol P t)ᴴ * g t) := by rw [← hf_const]
    _ = (unitaryEvol P t * (unitaryEvol P t)ᴴ) * g t := (Matrix.mul_assoc _ _ _).symm
    _ = g t := by rw [hU, Matrix.one_mul]

/-- Reversed-shift unitary `R_{P, s} = exp(+i s (π/4) P)` (`eq:direct-reverse`, `app_gradients.tex` L60)
    for a Hermitian involution `P` and sign `s ∈ {±1}`. -/
def reversedShiftUnitary (P : HermitianMat d ℂ) (s : ℝ) : Matrix d d ℂ :=
  unitaryEvol P (-s * (Real.pi / 4))

/-- Reversed-shift unitary conjugation on a state `ρ`: `R_{P, s} ρ R_{P, s}†`. -/
def reversedShiftState (P : HermitianMat d ℂ) (s : ℝ) (ρ : MState d) : MState d :=
  ρ.uConj ⟨reversedShiftUnitary P s, unitaryEvol_unitary P (-s * (Real.pi / 4))⟩

/-- Exact Heisenberg action of the reversed shift `R_{P, s}` on a Hermitian involution `Q`:
    - if `P Q = -Q P` (anticommute), `R_{P, s}† Q R_{P, s} = (i s) Q P`;
    - if `P Q = Q P` (commute), `R_{P, s}† Q R_{P, s} = Q`. -/
lemma reversedShift_heis_anticomm (P : HermitianMat d ℂ) (hsq : P.mat * P.mat = 1)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (Q : Matrix d d ℂ)
    (hanti : P.mat * Q = -(Q * P.mat)) :
    (reversedShiftUnitary P s)ᴴ * Q * reversedShiftUnitary P s =
      (Complex.I * (s : ℂ)) • (Q * P.mat) := by
  have hR : reversedShiftUnitary P s =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) +
      (Complex.I * ((s * (Real.sqrt 2 / 2) : ℝ) : ℂ)) • P.mat := by
    unfold reversedShiftUnitary
    rw [unitaryEvol_involution P hsq]
    rcases hs with rfl | rfl
    · simp only [neg_mul, one_mul, Real.cos_neg, Real.cos_pi_div_four, Real.sin_neg,
        Real.sin_pi_div_four, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
    · simp only [neg_neg, one_mul, Real.cos_pi_div_four, Real.sin_pi_div_four,
        neg_mul, Complex.ofReal_neg]
      congr 2; ring
  have hRH : (reversedShiftUnitary P s)ᴴ =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) -
      (Complex.I * ((s * (Real.sqrt 2 / 2) : ℝ) : ℂ)) • P.mat := by
    rw [hR, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, P.H.eq]
    simp [sub_eq_add_neg]
  have hQ_comm : (reversedShiftUnitary P s)ᴴ * Q = Q * reversedShiftUnitary P s := by
    rw [hRH, hR, sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hanti,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
    simp [sub_eq_add_neg]
  rw [hQ_comm, Matrix.mul_assoc]
  have hR2 : reversedShiftUnitary P s * reversedShiftUnitary P s = (Complex.I * (s : ℂ)) • P.mat := by
    rw [hR]
    set a : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
    have ha2 : a * a = (1 / 2 : ℂ) := by
      dsimp [a]
      rw [← Complex.ofReal_mul]
      have : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
        have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        linarith [show (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (Real.sqrt 2 * Real.sqrt 2) / 4 by ring]
      rw [this]; norm_num
    have hs2 : (s : ℂ) * (s : ℂ) = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hcoeff : Complex.I * ((s * (Real.sqrt 2 / 2) : ℝ) : ℂ) = Complex.I * (s : ℂ) * a := by
      dsimp [a]; push_cast; ring
    rw [hcoeff]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, hsq]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hdiag : a * a + Complex.I * (s : ℂ) * a * (Complex.I * (s : ℂ) * a) = 0 := by
      calc a * a + Complex.I * (s : ℂ) * a * (Complex.I * (s : ℂ) * a)
          = a * a + (Complex.I * Complex.I) * ((s : ℂ) * (s : ℂ)) * (a * a) := by ring
        _ = 0 := by rw [hI2, hs2]; ring
    have hoff : a * (Complex.I * (s : ℂ) * a) + Complex.I * (s : ℂ) * a * a =
        Complex.I * (s : ℂ) := by
      calc a * (Complex.I * (s : ℂ) * a) + Complex.I * (s : ℂ) * a * a
          = (2 : ℂ) * (a * a) * (Complex.I * (s : ℂ)) := by ring
        _ = Complex.I * (s : ℂ) := by rw [ha2]; ring
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc a * a * (1 : Matrix d d ℂ) i j +
          a * (Complex.I * ↑s * a) * P.mat i j +
          (Complex.I * ↑s * a * a * P.mat i j +
            Complex.I * ↑s * a * (Complex.I * ↑s * a) * (1 : Matrix d d ℂ) i j)
        = (a * a + Complex.I * ↑s * a * (Complex.I * ↑s * a)) * (1 : Matrix d d ℂ) i j +
          (a * (Complex.I * ↑s * a) + Complex.I * ↑s * a * a) * P.mat i j := by ring
      _ = Complex.I * ↑s * P.mat i j := by rw [hdiag, hoff]; ring
  rw [hR2, Matrix.mul_smul]

lemma reversedShift_heis_comm (P : HermitianMat d ℂ) (s : ℝ) (Q : Matrix d d ℂ)
    (hcomm : P.mat * Q = Q * P.mat) :
    (reversedShiftUnitary P s)ᴴ * Q * reversedShiftUnitary P s = Q := by
  have hsq_free : reversedShiftUnitary P s * Q = Q * reversedShiftUnitary P s := by
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
    let _ : NormedAlgebra ℚ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix d d ℂ)
    unfold reversedShiftUnitary unitaryEvol
    exact (Commute.smul_left hcomm (-Complex.I * ((-s * (Real.pi / 4) : ℝ) : ℂ))).exp_left
  rw [Matrix.mul_assoc, ← hsq_free, ← Matrix.mul_assoc]
  have hU : (reversedShiftUnitary P s)ᴴ * reversedShiftUnitary P s = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary P (-s * (Real.pi / 4)))
  rw [hU, Matrix.one_mul]

/-- Expectation of `Q` on the reversed-shift state `R_{P, s} ρ R_{P, s}†`:
    equals `Re Tr(ρ (i s Q P))` when `P, Q` anticommute, and `Tr(ρ Q)` when they commute. -/
lemma reversedShiftState_exp_val_anticomm (P Q : HermitianMat d ℂ) (hsq : P.mat * P.mat = 1)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (ρ : MState d) (hanti : P.mat * Q.mat = -(Q.mat * P.mat)) :
    (reversedShiftState P s ρ).exp_val Q =
      RCLike.re ((ρ.m * ((Complex.I * (s : ℂ)) • (Q.mat * P.mat))).trace) := by
  unfold reversedShiftState
  change RCLike.re ((((reversedShiftUnitary P s) * ρ.m * (reversedShiftUnitary P s)ᴴ) * Q.mat).trace) = _
  have hcyc : ((reversedShiftUnitary P s * ρ.m * (reversedShiftUnitary P s)ᴴ) * Q.mat).trace =
      (ρ.m * ((reversedShiftUnitary P s)ᴴ * Q.mat * reversedShiftUnitary P s)).trace := by
    calc ((reversedShiftUnitary P s * ρ.m * (reversedShiftUnitary P s)ᴴ) * Q.mat).trace
        = (reversedShiftUnitary P s * (ρ.m * ((reversedShiftUnitary P s)ᴴ * Q.mat))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((ρ.m * ((reversedShiftUnitary P s)ᴴ * Q.mat)) * reversedShiftUnitary P s).trace :=
          Matrix.trace_mul_comm _ _
      _ = (ρ.m * ((reversedShiftUnitary P s)ᴴ * Q.mat * reversedShiftUnitary P s)).trace := by
          simp only [Matrix.mul_assoc]
  rw [hcyc, reversedShift_heis_anticomm P hsq hs Q.mat hanti]

lemma reversedShiftState_exp_val_comm (P Q : HermitianMat d ℂ) (s : ℝ) (ρ : MState d)
    (hcomm : P.mat * Q.mat = Q.mat * P.mat) :
    (reversedShiftState P s ρ).exp_val Q = ρ.exp_val Q := by
  unfold reversedShiftState
  change RCLike.re ((((reversedShiftUnitary P s) * ρ.m * (reversedShiftUnitary P s)ᴴ) * Q.mat).trace) = _
  have hcyc : ((reversedShiftUnitary P s * ρ.m * (reversedShiftUnitary P s)ᴴ) * Q.mat).trace =
      (ρ.m * ((reversedShiftUnitary P s)ᴴ * Q.mat * reversedShiftUnitary P s)).trace := by
    calc ((reversedShiftUnitary P s * ρ.m * (reversedShiftUnitary P s)ᴴ) * Q.mat).trace
        = (reversedShiftUnitary P s * (ρ.m * ((reversedShiftUnitary P s)ᴴ * Q.mat))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((ρ.m * ((reversedShiftUnitary P s)ᴴ * Q.mat)) * reversedShiftUnitary P s).trace :=
          Matrix.trace_mul_comm _ _
      _ = (ρ.m * ((reversedShiftUnitary P s)ᴴ * Q.mat * reversedShiftUnitary P s)).trace := by
          simp only [Matrix.mul_assoc]
  rw [hcyc, reversedShift_heis_comm P s Q.mat hcomm]
  rfl

/-- Exact gradient-as-commutator value `g_H(ρ, Q) = (i/2) Tr(ρ [Q, H])` (`eq:grad-swap`). -/
def gradVal (H : HermitianMat d ℂ) (ρ : MState d) (Q : HermitianMat d ℂ) : ℝ :=
  RCLike.re (((Complex.I / 2 : ℂ) • (ρ.m * (Q.mat * H.mat - H.mat * Q.mat))).trace)

lemma gradVal_single_involution_shift (P Q : HermitianMat d ℂ) (hsq : P.mat * P.mat = 1)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (ρ : MState d)
    (hca : P.mat * Q.mat = Q.mat * P.mat ∨ P.mat * Q.mat = -(Q.mat * P.mat)) :
    (1 / 2 : ℝ) * ((reversedShiftState P s ρ).exp_val Q - (reversedShiftState P (-s) ρ).exp_val Q) =
      s * gradVal P ρ Q := by
  rcases hca with hcomm | hanti
  · rw [reversedShiftState_exp_val_comm P Q s ρ hcomm,
      reversedShiftState_exp_val_comm P Q (-s) ρ hcomm, sub_self, mul_zero]
    unfold gradVal
    rw [hcomm, sub_self, Matrix.mul_zero, smul_zero, Matrix.trace_zero]
    simp
  · have hns : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
    rw [reversedShiftState_exp_val_anticomm P Q hsq hs ρ hanti,
      reversedShiftState_exp_val_anticomm P Q hsq hns ρ hanti]
    have hdiff :
        (1 / 2 : ℝ) * (RCLike.re ((ρ.m * ((Complex.I * (s : ℂ)) • (Q.mat * P.mat))).trace) -
          RCLike.re ((ρ.m * ((Complex.I * ((-s : ℝ) : ℂ)) • (Q.mat * P.mat))).trace)) =
        RCLike.re ((ρ.m * ((Complex.I * (s : ℂ)) • (Q.mat * P.mat))).trace) := by
      have hneg : RCLike.re ((ρ.m * ((Complex.I * ((-s : ℝ) : ℂ)) • (Q.mat * P.mat))).trace) =
          -RCLike.re ((ρ.m * ((Complex.I * (s : ℂ)) • (Q.mat * P.mat))).trace) := by
        rw [Complex.ofReal_neg, mul_neg, neg_smul, Matrix.mul_neg, Matrix.trace_neg, map_neg]
      rw [hneg]; ring
    rw [hdiff]
    unfold gradVal
    have hcomm_mat : Q.mat * P.mat - P.mat * Q.mat = (2 : ℂ) • (Q.mat * P.mat) := by
      rw [hanti, sub_neg_eq_add, two_smul]
    rw [hcomm_mat]
    have hlhs : RCLike.re ((ρ.m * ((Complex.I * (s : ℂ)) • (Q.mat * P.mat))).trace) =
        s * RCLike.re ((Complex.I • (ρ.m * (Q.mat * P.mat))).trace) := by
      rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        show Complex.I * (s : ℂ) = (s : ℂ) * Complex.I by ring]
      simp only [smul_eq_mul, RCLike.re_to_complex, mul_assoc, Complex.re_ofReal_mul]
    have hrhs : RCLike.re (((Complex.I / 2 : ℂ) • (ρ.m * ((2 : ℂ) • (Q.mat * P.mat)))).trace) =
        RCLike.re ((Complex.I • (ρ.m * (Q.mat * P.mat))).trace) := by
      rw [Matrix.mul_smul, smul_smul, show (Complex.I / 2 : ℂ) * 2 = Complex.I by ring]
    rw [hlhs, hrhs]

end QuantumHelpers

/-! ## Section 1: Majorana Words, Excitation Pauli Expansion & Common-Index Reduction (`app_pool.tex:11–90`) -/

section MajoranaAndExpansion

/-- Ordered product of Jordan-Wigner Majorana matrices along a list `L`. -/
def majoranaListProd (n : ℕ) : List (Fin (2 * n)) → Matrix (QubitVec n) (QubitVec n) ℂ
  | [] => 1
  | k :: ks => majoranaMat n k * majoranaListProd n ks

lemma majoranaListProd_append (n : ℕ) (L₁ L₂ : List (Fin (2 * n))) :
    majoranaListProd n (L₁ ++ L₂) = majoranaListProd n L₁ * majoranaListProd n L₂ := by
  induction L₁ with
  | nil => simp [majoranaListProd]
  | cons a t ih => simp [majoranaListProd, ih, Matrix.mul_assoc]

lemma majoranaMat_mul_self (n : ℕ) (a : Fin (2 * n)) :
    majoranaMat n a * majoranaMat n a = 1 :=
  pauliMat_sq_one (majoranaPauli n a)

lemma majoranaMat_mul_anticomm {n : ℕ} {a b : Fin (2 * n)} (hab : a ≠ b) :
    majoranaMat n a * majoranaMat n b = -(majoranaMat n b * majoranaMat n a) := by
  have h := majoranaMat_anticomm n a b
  simp only [hab, ↓reduceIte] at h
  exact eq_neg_of_add_eq_zero_left h

lemma majoranaMat_mul_listProd {n : ℕ} (a : Fin (2 * n)) :
    ∀ {L : List (Fin (2 * n))}, L.Nodup →
      majoranaMat n a * majoranaListProd n L =
        ((-1 : ℂ) ^ (L.length + if a ∈ L then 1 else 0)) • (majoranaListProd n L * majoranaMat n a)
  | [], _ => by simp [majoranaListProd]
  | b :: L, hnd => by
      rw [List.nodup_cons] at hnd
      simp only [majoranaListProd, List.length_cons, List.mem_cons]
      have ih := majoranaMat_mul_listProd a hnd.2
      by_cases hab : a = b
      · subst hab
        have hnot : a ∉ L := hnd.1
        simp only [hnot, ↓reduceIte, add_zero] at ih
        simp only [true_or, ↓reduceIte]
        have hlhs : majoranaMat n a * (majoranaMat n a * majoranaListProd n L) = majoranaListProd n L := by
          rw [← Matrix.mul_assoc, majoranaMat_mul_self, Matrix.one_mul]
        have hrhs : (majoranaMat n a * majoranaListProd n L) * majoranaMat n a =
            ((-1 : ℂ) ^ L.length) • majoranaListProd n L := by
          rw [ih, Matrix.smul_mul, Matrix.mul_assoc, majoranaMat_mul_self, Matrix.mul_one]
        rw [hlhs, hrhs, smul_smul, ← pow_add, show L.length + 1 + 1 + L.length = 2 * (L.length + 1) by omega,
          pow_mul]
        norm_num
      · simp only [hab, false_or]
        rw [← Matrix.mul_assoc, majoranaMat_mul_anticomm hab, Matrix.neg_mul,
          Matrix.mul_assoc, ih, Matrix.mul_smul, ← neg_smul, Matrix.mul_assoc]
        congr 1
        rw [show L.length + 1 + (if a ∈ L then 1 else 0) =
            (L.length + (if a ∈ L then 1 else 0)) + 1 by omega, pow_succ]
        ring

lemma majoranaListProd_comm {n : ℕ} :
    ∀ {L₁ L₂ : List (Fin (2 * n))}, L₁.Nodup → L₂.Nodup →
      majoranaListProd n L₁ * majoranaListProd n L₂ =
        ((-1 : ℂ) ^ (L₁.length * L₂.length + (L₁.toFinset ∩ L₂.toFinset).card)) •
          (majoranaListProd n L₂ * majoranaListProd n L₁)
  | [], L₂, _, _ => by simp [majoranaListProd]
  | a :: L₁, L₂, h₁, h₂ => by
      rw [List.nodup_cons] at h₁
      simp only [majoranaListProd, List.length_cons, Matrix.mul_assoc]
      rw [majoranaListProd_comm h₁.2 h₂, Matrix.mul_smul, ← Matrix.mul_assoc,
        majoranaMat_mul_listProd a h₂, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      congr 1
      rw [← pow_add]
      have hcard : ((a :: L₁).toFinset ∩ L₂.toFinset).card =
          (L₁.toFinset ∩ L₂.toFinset).card + (if a ∈ L₂ then 1 else 0) := by
        rw [List.toFinset_cons]
        by_cases ha : a ∈ L₂
        · have hmem : a ∈ L₂.toFinset := List.mem_toFinset.mpr ha
          have hnot : a ∉ L₁.toFinset ∩ L₂.toFinset := by
            simp [List.mem_toFinset, h₁.1]
          have heq : insert a L₁.toFinset ∩ L₂.toFinset = insert a (L₁.toFinset ∩ L₂.toFinset) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx1, hx2⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hx1, hx2⟩
            · rintro (rfl | ⟨hx1, hx2⟩)
              · exact ⟨Or.inl rfl, hmem⟩
              · exact ⟨Or.inr hx1, hx2⟩
          rw [heq, Finset.card_insert_of_notMem hnot]
          simp [ha]
        · have hnot : a ∉ L₂.toFinset := by simp [List.mem_toFinset, ha]
          have heq : insert a L₁.toFinset ∩ L₂.toFinset = L₁.toFinset ∩ L₂.toFinset := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx1, hx2⟩
              · exact False.elim (hnot hx2)
              · exact ⟨hx1, hx2⟩
            · rintro ⟨hx1, hx2⟩; exact ⟨Or.inr hx1, hx2⟩
          rw [heq]; simp [ha]
      rw [hcard]
      congr 1
      ring

lemma majoranaListProd_conjTranspose {n : ℕ} :
    ∀ {L : List (Fin (2 * n))}, L.Nodup →
      (majoranaListProd n L)ᴴ =
        ((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) • majoranaListProd n L
  | [], _ => by simp [majoranaListProd]
  | a :: L, hnd => by
      rw [List.nodup_cons] at hnd
      simp only [majoranaListProd, Matrix.conjTranspose_mul, List.length_cons]
      rw [(majoranaMat_hermitian n a).eq, majoranaListProd_conjTranspose hnd.2, Matrix.smul_mul]
      have hcomm := majoranaMat_mul_listProd a hnd.2
      simp only [hnd.1, ↓reduceIte, add_zero] at hcomm
      have hcomm' : majoranaListProd n L * majoranaMat n a =
          ((-1 : ℂ) ^ L.length) • (majoranaMat n a * majoranaListProd n L) := by
        rw [hcomm, smul_smul, ← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [hcomm', smul_smul, ← pow_add]
      congr 1
      have htri : (L.length + 1) * L.length / 2 = L.length * (L.length - 1) / 2 + L.length := by
        cases hlen : L.length with
        | zero => simp
        | succ m =>
            have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
            rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]
            simp only [Nat.add_sub_cancel]
      simp only [Nat.add_sub_cancel, htri]

lemma majoranaListProd_mul_self {n : ℕ} {L : List (Fin (2 * n))} (hnd : L.Nodup) :
    majoranaListProd n L * majoranaListProd n L =
      ((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
  have hunit : majoranaListProd n L * (majoranaListProd n L)ᴴ = 1 := by
    clear hnd
    induction L with
    | nil => simp [majoranaListProd]
    | cons a t ih =>
        simp only [majoranaListProd, Matrix.conjTranspose_mul, (majoranaMat_hermitian n a).eq]
        calc majoranaMat n a * majoranaListProd n t * ((majoranaListProd n t)ᴴ * majoranaMat n a)
            = majoranaMat n a * (majoranaListProd n t * (majoranaListProd n t)ᴴ) *
              majoranaMat n a := by simp only [Matrix.mul_assoc]
          _ = majoranaMat n a * majoranaMat n a := by rw [ih, Matrix.mul_one]
          _ = 1 := majoranaMat_mul_self n a
  have hct := majoranaListProd_conjTranspose hnd
  rw [hct, Matrix.mul_smul] at hunit
  have hsq1 : ((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) *
      ((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc majoranaListProd n L * majoranaListProd n L
      = ((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) •
        (((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) •
          (majoranaListProd n L * majoranaListProd n L)) := by
        rw [smul_smul, hsq1, one_smul]
    _ = ((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) • 1 := by rw [hunit]

lemma majoranaListProd_perm {n : ℕ} :
    ∀ {L₁ L₂ : List (Fin (2 * n))}, L₁.Nodup → L₁.Perm L₂ →
      ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ majoranaListProd n L₁ = s • majoranaListProd n L₂ := by
  intro L₁ L₂ hnd hperm
  induction hperm with
  | nil => exact ⟨1, Or.inl rfl, by simp [majoranaListProd]⟩
  | @cons x l₁ l₂ _ ih =>
      rw [List.nodup_cons] at hnd
      rcases ih hnd.2 with ⟨s, hs, heq⟩
      exact ⟨s, hs, by simp [majoranaListProd, heq]⟩
  | @swap x y l =>
      rw [List.nodup_cons, List.nodup_cons] at hnd
      have hne : x ≠ y := fun h => hnd.1 (by simp [h])
      refine ⟨-1, Or.inr rfl, ?_⟩
      simp only [majoranaListProd, ← Matrix.mul_assoc, majoranaMat_mul_anticomm hne.symm,
        Matrix.neg_mul, neg_smul, one_smul]
  | @trans l₁ l₂ l₃ h₁₂ _ ih₁ ih₂ =>
      rcases ih₁ hnd with ⟨s₁, hs₁, heq₁⟩
      rcases ih₂ (h₁₂.nodup_iff.mp hnd) with ⟨s₂, hs₂, heq₂⟩
      refine ⟨s₁ * s₂, ?_, by rw [heq₁, heq₂, smul_smul]⟩
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num

/-- Hermitianizing phase for a Majorana word of degree `r`: `i` when `r(r-1)/2` is odd, else `1`. -/
def majoranaPhase (r : ℕ) : ℂ :=
  if (r * (r - 1) / 2) % 2 = 1 then Complex.I else 1

/-- Canonical Hermitian Majorana word `Q_S` associated to a support `S : Finset (Fin (2 * n))`. -/
def majoranaWord (n : ℕ) (S : Finset (Fin (2 * n))) : Matrix (QubitVec n) (QubitVec n) ℂ :=
  majoranaPhase S.card • majoranaListProd n (S.sort (· ≤ ·))

lemma majoranaWord_hermitian (n : ℕ) (S : Finset (Fin (2 * n))) :
    (majoranaWord n S).IsHermitian := by
  unfold majoranaWord majoranaPhase
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  have hlen : (S.sort (· ≤ ·)).length = S.card := S.length_sort (· ≤ ·)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, majoranaListProd_conjTranspose hnd, hlen,
    smul_smul]
  set k := S.card * (S.card - 1) / 2
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have hpow : (-1 : ℂ) ^ k = 1 := by
      rw [show k = 2 * (k / 2) by omega, pow_mul]; norm_num
    simp [hk, hpow]
  · have hpow : (-1 : ℂ) ^ k = -1 := by
      rw [show k = 2 * (k / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
    simp [hk, hpow]

/-- Canonical Hermitian Majorana word bundled as `HermitianMat`. -/
def majoranaWordHerm (n : ℕ) (S : Finset (Fin (2 * n))) : HermitianMat (QubitVec n) ℂ :=
  ⟨majoranaWord n S, majoranaWord_hermitian n S⟩

@[simp]
lemma majoranaWordHerm_mat (n : ℕ) (S : Finset (Fin (2 * n))) :
    (majoranaWordHerm n S).mat = majoranaWord n S := rfl

/-- Every canonical Majorana word squares to the identity: `Q_S^2 = I`. -/
@[simp]
theorem majoranaWord_sq_one (n : ℕ) (S : Finset (Fin (2 * n))) :
    majoranaWord n S * majoranaWord n S = 1 := by
  unfold majoranaWord majoranaPhase
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  have hlen : (S.sort (· ≤ ·)).length = S.card := S.length_sort (· ≤ ·)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, majoranaListProd_mul_self hnd, hlen, smul_smul]
  set k := S.card * (S.card - 1) / 2
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have hpow : (-1 : ℂ) ^ k = 1 := by
      rw [show k = 2 * (k / 2) by omega, pow_mul]; norm_num
    simp [hk, hpow]
  · have hpow : (-1 : ℂ) ^ k = -1 := by
      rw [show k = 2 * (k / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
    simp [hk, hpow]

/-- **Majorana-support commutation/anticommutation parity rule (`app_pool.tex:22–23`):**
    `Q_S Q_T = (-1)^(|S||T| + |S ∩ T|) Q_T Q_S`.
    In particular, two even Majorana words anticommute iff `|S ∩ T|` is odd. -/
theorem majoranaWord_comm_rule (n : ℕ) (S T : Finset (Fin (2 * n))) :
    majoranaWord n S * majoranaWord n T =
      ((-1 : ℂ) ^ (S.card * T.card + (S ∩ T).card)) • (majoranaWord n T * majoranaWord n S) := by
  unfold majoranaWord
  have hndS := S.sort_nodup (· ≤ ·)
  have hndT := T.sort_nodup (· ≤ ·)
  have hlenS := S.length_sort (· ≤ ·)
  have hlenT := T.length_sort (· ≤ ·)
  have htoS : (S.sort (· ≤ ·)).toFinset = S := by
    ext x; simp
  have htoT : (T.sort (· ≤ ·)).toFinset = T := by
    ext x; simp
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, majoranaListProd_comm hndS hndT,
    hlenS, hlenT, htoS, htoT, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

lemma majoranaWord_even_comm {n : ℕ} {S T : Finset (Fin (2 * n))}
    (heven : Even S.card ∨ Even T.card) (hinter : Even (S ∩ T).card) :
    majoranaWord n S * majoranaWord n T = majoranaWord n T * majoranaWord n S := by
  rw [majoranaWord_comm_rule]
  have hprod_even : Even (S.card * T.card) := by
    rcases heven with hS | hT
    · exact hS.mul_right _
    · exact hT.mul_left _
  rcases hprod_even.add hinter with ⟨k, hk⟩
  rw [show S.card * T.card + (S ∩ T).card = 2 * k by omega, pow_mul]
  norm_num

lemma majoranaWord_even_anticomm {n : ℕ} {S T : Finset (Fin (2 * n))}
    (heven : Even S.card ∨ Even T.card) (hinter : Odd (S ∩ T).card) :
    majoranaWord n S * majoranaWord n T = -(majoranaWord n T * majoranaWord n S) := by
  rw [majoranaWord_comm_rule]
  have hprod_even : Even (S.card * T.card) := by
    rcases heven with hS | hT
    · exact hS.mul_right _
    · exact hT.mul_left _
  rcases hprod_even with ⟨a, ha⟩
  rcases hinter with ⟨b, hb⟩
  rw [show S.card * T.card + (S ∩ T).card = 2 * (a + b) + 1 by omega, pow_succ, pow_mul]
  norm_num

lemma majoranaWord_empty (n : ℕ) : majoranaWord n ∅ = 1 := by
  simp [majoranaWord, majoranaPhase, majoranaListProd]

lemma majoranaWord_singleton (n : ℕ) (a : Fin (2 * n)) :
    majoranaWord n {a} = majoranaMat n a := by
  simp [majoranaWord, majoranaPhase, majoranaListProd]

/-- Trace of any canonical Majorana word: `2^n` for `S = ∅` and `0` for `S ≠ ∅`. -/
theorem majoranaWord_trace (n : ℕ) (S : Finset (Fin (2 * n))) :
    (majoranaWord n S).trace = if S = ∅ then (2 ^ n : ℂ) else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte, majoranaWord_empty, Matrix.trace_one, Fintype.card_pi,
      Fintype.card_fin, Finset.prod_const, Finset.card_univ, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hS, ↓reduceIte]
    -- Find a single Majorana `γ_a` anticommuting with `majoranaWord n S`.
    have hex : ∃ a : Fin (2 * n),
        majoranaMat n a * majoranaWord n S = -(majoranaWord n S * majoranaMat n a) := by
      rcases Nat.even_or_odd S.card with hev | hodd
      · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        refine ⟨a, ?_⟩
        rw [← majoranaWord_singleton, majoranaWord_comm_rule]
        have hinter : ({a} ∩ S).card = 1 := by
          have : ({a} ∩ S : Finset (Fin (2 * n))) = {a} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ ha⟩⟩
          rw [this, Finset.card_singleton]
        rcases hev with ⟨k, hk⟩
        rw [Finset.card_singleton, one_mul, hinter, show S.card + 1 = 2 * k + 1 by omega,
          pow_succ, pow_mul]
        norm_num
      · have hlt : S.card < Fintype.card (Fin (2 * n)) := by
          have hle : S.card ≤ 2 * n := by
            simpa [Fintype.card_fin] using S.card_le_univ
          rcases hodd with ⟨k, hk⟩
          have hne : S.card ≠ 2 * n := by omega
          simpa [Fintype.card_fin] using lt_of_le_of_ne hle hne
        have hne_univ : S ≠ Finset.univ := fun h => by rw [h, Finset.card_univ] at hlt; exact lt_irrefl _ hlt
        obtain ⟨a, ha⟩ : ∃ a : Fin (2 * n), a ∉ S := by
          by_contra hall; push Not at hall
          exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
        refine ⟨a, ?_⟩
        rw [← majoranaWord_singleton, majoranaWord_comm_rule]
        have hinter : ({a} ∩ S).card = 0 := by
          have : ({a} ∩ S : Finset (Fin (2 * n))) = ∅ := by
            ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl, hx⟩; exact ha hx
          rw [this, Finset.card_empty]
        rcases hodd with ⟨k, hk⟩
        rw [Finset.card_singleton, one_mul, hinter, add_zero, hk, pow_succ, pow_mul]
        norm_num
    rcases hex with ⟨a, hanti⟩
    have htr : (majoranaWord n S).trace = -(majoranaWord n S).trace := by
      calc (majoranaWord n S).trace
          = (majoranaWord n S * (majoranaMat n a * majoranaMat n a)).trace := by
            rw [majoranaMat_mul_self, Matrix.mul_one]
        _ = (majoranaMat n a * majoranaWord n S * majoranaMat n a).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
        _ = (-(majoranaWord n S * majoranaMat n a) * majoranaMat n a).trace := by
            rw [hanti]
        _ = -(majoranaWord n S * (majoranaMat n a * majoranaMat n a)).trace := by
            rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.trace_neg]
        _ = -(majoranaWord n S).trace := by rw [majoranaMat_mul_self, Matrix.mul_one]
    have h2 : (2 : ℂ) * (majoranaWord n S).trace = 0 := by
      rw [two_mul]
      conv_lhs => rhs; rw [htr]
      ring
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Product of two Majorana words equals a fourth-root-of-unity multiple of `majoranaWord n (symmDiff S T)`. -/
lemma majoranaWord_mul_eq_smul_symmDiff (n : ℕ) (S T : Finset (Fin (2 * n))) :
    ∃ c : ℂ, (c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) ∧
      majoranaWord n S * majoranaWord n T = c • majoranaWord n (symmDiff S T) := by
  -- Reduce `majoranaListProd n L₁ * majoranaListProd n L₂` by induction on `L₁`
  have haux : ∀ (L : List (Fin (2 * n))) (U : Finset (Fin (2 * n))),
      L.Nodup →
      ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        majoranaListProd n L * majoranaListProd n (U.sort (· ≤ ·)) =
          s • majoranaListProd n ((symmDiff L.toFinset U).sort (· ≤ ·)) := by
    intro L
    induction L with
    | nil =>
        intro U _
        refine ⟨1, Or.inl rfl, ?_⟩
        rw [List.toFinset_nil]
        have hsd : symmDiff (∅ : Finset (Fin (2 * n))) U = U := by
          ext x
          simp only [Finset.mem_symmDiff, Finset.notMem_empty, false_and, not_false_eq_true,
            and_true, false_or]
        rw [majoranaListProd, Matrix.one_mul, one_smul, hsd]
    | cons a t ih =>
        intro U hnd
        rw [List.nodup_cons] at hnd
        rcases ih U hnd.2 with ⟨s₁, hs₁, hstep⟩
        set V := symmDiff t.toFinset U
        have hsym : symmDiff (a :: t).toFinset U = symmDiff {a} V := by
          rw [List.toFinset_cons]
          have h1 : insert a t.toFinset = symmDiff {a} t.toFinset := by
            ext x
            simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
            by_cases hxa : x = a
            · subst hxa; simp [List.mem_toFinset, hnd.1]
            · simp [hxa]
          rw [h1, symmDiff_assoc]
        -- Multiply `majoranaMat n a` on the left of `majoranaListProd n (V.sort (· ≤ ·))`
        have hsingle : ∃ s₂ : ℂ, (s₂ = 1 ∨ s₂ = -1) ∧
            majoranaMat n a * majoranaListProd n (V.sort (· ≤ ·)) =
              s₂ • majoranaListProd n ((symmDiff {a} V).sort (· ≤ ·)) := by
          by_cases haV : a ∈ V
          · have hsym_eq : symmDiff {a} V = V.erase a := by
              ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
              constructor
              · rintro (⟨rfl, hx⟩ | ⟨hx, hne⟩)
                · exact False.elim (hx haV)
                · exact ⟨hne, hx⟩
              · rintro ⟨hne, hx⟩; exact Or.inr ⟨hx, hne⟩
            rw [hsym_eq]
            have hperm : (V.sort (· ≤ ·)).Perm (a :: (V.erase a).sort (· ≤ ·)) := by
              rw [List.perm_iff_count]
              intro x
              have hnd1 := V.sort_nodup (· ≤ ·)
              have hnd2 : (a :: (V.erase a).sort (· ≤ ·)).Nodup := by
                rw [List.nodup_cons]
                exact ⟨by simp [Finset.mem_sort], (V.erase a).sort_nodup (· ≤ ·)⟩
              rw [List.Nodup.count hnd1, List.Nodup.count hnd2]
              simp only [Finset.mem_sort, List.mem_cons, Finset.mem_erase]
              by_cases hxa : x = a
              · subst hxa; simp [haV]
              · simp [hxa]
            rcases majoranaListProd_perm (V.sort_nodup (· ≤ ·)) hperm with ⟨s₂, hs₂, heq⟩
            refine ⟨s₂, hs₂, ?_⟩
            rw [heq, Matrix.mul_smul]
            simp only [majoranaListProd, ← Matrix.mul_assoc, majoranaMat_mul_self, Matrix.one_mul]
          · have hsym_eq : symmDiff {a} V = insert a V := by
              ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
              constructor
              · rintro (⟨rfl, _⟩ | ⟨hx, _⟩)
                · exact Or.inl rfl
                · exact Or.inr hx
              · rintro (rfl | hx)
                · exact Or.inl ⟨rfl, haV⟩
                · exact Or.inr ⟨hx, fun h => haV (h ▸ hx)⟩
            rw [hsym_eq]
            have hperm : (a :: V.sort (· ≤ ·)).Perm ((insert a V).sort (· ≤ ·)) := by
              rw [List.perm_iff_count]
              intro x
              have hnd1 : (a :: V.sort (· ≤ ·)).Nodup := by
                rw [List.nodup_cons]
                exact ⟨by simp [Finset.mem_sort, haV], V.sort_nodup (· ≤ ·)⟩
              have hnd2 := (insert a V).sort_nodup (· ≤ ·)
              rw [List.Nodup.count hnd1, List.Nodup.count hnd2]
              simp only [List.mem_cons, Finset.mem_sort, Finset.mem_insert]
            rcases majoranaListProd_perm
                (by rw [List.nodup_cons]; exact ⟨by simp [Finset.mem_sort, haV], V.sort_nodup (· ≤ ·)⟩)
                hperm with ⟨s₂, hs₂, heq⟩
            exact ⟨s₂, hs₂, by simpa [majoranaListProd] using heq⟩
        rcases hsingle with ⟨s₂, hs₂, hmul⟩
        refine ⟨s₁ * s₂, ?_, ?_⟩
        · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num
        · rw [majoranaListProd, Matrix.mul_assoc, hstep, Matrix.mul_smul, hmul, smul_smul, hsym]
  rcases haux (S.sort (· ≤ ·)) T (S.sort_nodup (· ≤ ·)) with ⟨s, hs, heq⟩
  have htoS : (S.sort (· ≤ ·)).toFinset = S := by ext x; simp
  rw [htoS] at heq
  unfold majoranaWord
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, heq, smul_smul]
  have hph : ∀ r : ℕ, majoranaPhase r = 1 ∨ majoranaPhase r = Complex.I := by
    intro r; unfold majoranaPhase; split_ifs <;> simp
  have hinv_ph : ∀ r : ℕ, ∃ q : ℂ, (q = 1 ∨ q = -Complex.I) ∧ q * majoranaPhase r = 1 := by
    intro r
    rcases hph r with h1 | hI
    · exact ⟨1, Or.inl rfl, by rw [h1, mul_one]⟩
    · exact ⟨-Complex.I, Or.inr rfl, by rw [hI]; simp⟩
  rcases hinv_ph (symmDiff S T).card with ⟨q, hq, hqmul⟩
  refine ⟨majoranaPhase S.card * majoranaPhase T.card * s * q, ?_, ?_⟩
  · rcases hph S.card with h1 | h1 <;> rcases hph T.card with h2 | h2 <;>
      rcases hs with rfl | rfl <;> rcases hq with rfl | rfl <;>
      simp [h1, h2]
  · rw [smul_smul, mul_assoc (majoranaPhase S.card * majoranaPhase T.card * s) q, hqmul, mul_one]

/-- Ladder operator on mode `j`: creation `a_j†` if `isCre = true`, annihilation `a_j` if `false`. -/
def ladderOp (n : ℕ) (isCre : Bool) (j : Fin n) : Matrix (QubitVec n) (QubitVec n) ℂ :=
  if isCre then fermiCre n j else fermiAnn n j

lemma ladderOp_eq_majorana (n : ℕ) (isCre : Bool) (j : Fin n) :
    ladderOp n isCre j =
      ((1 / 2 : ℂ)) • majoranaMat n ⟨2 * j.val, by omega⟩ +
      ((1 / 2 : ℂ) * (if isCre then -Complex.I else Complex.I)) •
        majoranaMat n ⟨2 * j.val + 1, by omega⟩ := by
  cases isCre
  · simp [ladderOp, fermiAnn, smul_add, smul_smul]
  · simp [ladderOp, fermiCre_eq, smul_smul, sub_eq_add_neg]

/-- Rank-`p` fermionic excitation operator `F = ∏_{k=0}^{2p-1} O_{m_k}` on `2p` distinct modes. -/
def excitationOp (n p : ℕ) (modes : Fin (2 * p) → Fin n) (isCre : Fin (2 * p) → Bool) :
    Matrix (QubitVec n) (QubitVec n) ℂ :=
  matListProd ((List.finRange (2 * p)).map fun k => ladderOp n (isCre k) (modes k))

/-- Majorana index selected at factor `k` by bit `b`: `2 m_k` if `false`, `2 m_k + 1` if `true`. -/
def choiceMajorana {n r : ℕ} (modes : Fin r → Fin n) (choice : Fin r → Bool) (k : Fin r) :
    Fin (2 * n) :=
  ⟨2 * (modes k).val + if choice k then 1 else 0, by split_ifs <;> omega⟩

lemma choiceMajorana_injective {n r : ℕ} {modes : Fin r → Fin n} (hinj : Function.Injective modes)
    (choice : Fin r → Bool) :
    Function.Injective (choiceMajorana modes choice) := by
  intro k₁ k₂ h
  have hval := congrArg Fin.val h
  dsimp [choiceMajorana] at hval
  have hdiv : (modes k₁).val = (modes k₂).val := by
    cases h1 : choice k₁ <;> cases h2 : choice k₂ <;> simp [h1, h2] at hval <;> omega
  exact hinj (Fin.ext hdiv)

/-- Majorana support selected by a choice vector `choice : Fin r → Bool`. -/
def choiceSupp {n r : ℕ} (modes : Fin r → Fin n) (choice : Fin r → Bool) :
    Finset (Fin (2 * n)) :=
  Finset.univ.image (choiceMajorana modes choice)

lemma choiceSupp_card {n r : ℕ} {modes : Fin r → Fin n} (hinj : Function.Injective modes)
    (choice : Fin r → Bool) :
    (choiceSupp modes choice).card = r := by
  unfold choiceSupp
  rw [Finset.card_image_of_injective _ (choiceMajorana_injective hinj choice),
    Finset.card_univ, Fintype.card_fin]

/-- Scalar sign factor for a single Majorana choice at factor `k`. -/
def choiceFactorCoeff (isCre : Bool) (b : Bool) : ℂ :=
  (1 / 2 : ℂ) * if b then (if isCre then -Complex.I else Complex.I) else 1

/-- Expansion of a product of `r` ladder operators as a sum over `2^r` Majorana strings. -/
lemma ladderProd_expand {n : ℕ} :
    ∀ (r : ℕ) (modes : Fin r → Fin n) (isCre : Fin r → Bool),
      matListProd ((List.finRange r).map fun k => ladderOp n (isCre k) (modes k)) =
        ∑ choice : Fin r → Bool,
          (∏ k : Fin r, choiceFactorCoeff (isCre k) (choice k)) •
            majoranaListProd n ((List.finRange r).map fun k => choiceMajorana modes choice k)
  | 0, modes, isCre => by simp [matListProd, majoranaListProd]
  | r + 1, modes, isCre => by
      let modes' : Fin r → Fin n := fun k => modes k.succ
      let isCre' : Fin r → Bool := fun k => isCre k.succ
      rw [List.finRange_succ, List.map_cons, matListProd]
      have htail : ((List.finRange r).map Fin.succ).map (fun k => ladderOp n (isCre k) (modes k)) =
          (List.finRange r).map (fun k => ladderOp n (isCre' k) (modes' k)) := by
        rw [List.map_map]; rfl
      rw [htail, ladderProd_expand r modes' isCre']
      let e : Bool × (Fin r → Bool) ≃ (Fin (r + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun c => (c 0, fun k => c k.succ)
          left_inv := fun ⟨b, τ⟩ => by ext <;> simp
          right_inv := fun c => by funext k; refine Fin.cases ?_ ?_ k <;> simp }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
      rw [ladderOp_eq_majorana, add_mul, Finset.mul_sum, Finset.mul_sum]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun τ _ => ?_
        have hmap : ((0 :: (List.finRange r).map Fin.succ).map fun k =>
            choiceMajorana modes (Fin.cons (α := fun _ => Bool) true τ) k) =
            (⟨2 * (modes 0).val + 1, by omega⟩ : Fin (2 * n)) ::
              ((List.finRange r).map fun k => choiceMajorana modes' τ k) := by
          rw [List.map_cons, List.map_map]
          rfl
        simp only [e, Equiv.coe_fn_mk]
        rw [hmap, Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, majoranaListProd, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          choiceFactorCoeff, ↓reduceIte]
        congr 1; exact mul_comm _ _
      · refine Finset.sum_congr rfl fun τ _ => ?_
        have hmap : ((0 :: (List.finRange r).map Fin.succ).map fun k =>
            choiceMajorana modes (Fin.cons (α := fun _ => Bool) false τ) k) =
            (⟨2 * (modes 0).val, by omega⟩ : Fin (2 * n)) ::
              ((List.finRange r).map fun k => choiceMajorana modes' τ k) := by
          rw [List.map_cons, List.map_map]
          rfl
        simp only [e, Equiv.coe_fn_mk]
        rw [hmap, Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, majoranaListProd, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          choiceFactorCoeff, Bool.false_eq_true, ↓reduceIte, mul_one]
        congr 1; exact mul_comm _ _

/-- Number of `true` entries in a Boolean vector `choice : Fin r → Bool`. -/
def popcount {r : ℕ} (choice : Fin r → Bool) : ℕ :=
  (Finset.univ.filter (fun k : Fin r => choice k = true)).card

/-- Number of Boolean vectors on `Fin (m + 1)` with fixed popcount parity `b` is `2^m`. -/
lemma card_popcount_parity (m : ℕ) (b : ℕ) (hb : b = 0 ∨ b = 1) :
    (Finset.univ.filter (fun c : Fin (m + 1) → Bool => popcount c % 2 = b)).card = 2 ^ m := by
  let e : (Fin m → Bool) ≃ {c : Fin (m + 1) → Bool // popcount c % 2 = b} :=
    { toFun := fun τ =>
        let lastBit : Bool := decide (popcount τ % 2 ≠ b)
        ⟨Fin.cons (α := fun _ => Bool) lastBit τ, by
          have hpop : popcount (Fin.cons (α := fun _ => Bool) lastBit τ) =
              popcount τ + if lastBit = true then 1 else 0 := by
            unfold popcount
            have hcard :
                (Finset.univ.filter (fun k : Fin (m + 1) =>
                  Fin.cons (α := fun _ => Bool) lastBit τ k = true)).card =
                  ∑ k : Fin (m + 1), if Fin.cons (α := fun _ => Bool) lastBit τ k = true then 1 else 0 := by
              rw [Finset.card_filter]
            rw [hcard, Fin.sum_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ, ← Finset.card_filter, add_comm]
          rw [hpop]
          rcases hb with rfl | rfl <;>
            rcases Nat.mod_two_eq_zero_or_one (popcount τ) with h | h <;>
            simp [lastBit, h] <;> omega⟩
      invFun := fun c k => c.1 k.succ
      left_inv := fun τ => by funext k; simp
      right_inv := fun ⟨c, hc⟩ => by
        apply Subtype.ext
        funext k
        refine Fin.cases ?_ (fun j => by simp) k
        simp only [Fin.cons_zero]
        have hpop : popcount c = popcount (fun j : Fin m => c j.succ) + if c 0 = true then 1 else 0 := by
          unfold popcount
          rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter, add_comm]
        rw [hpop] at hc
        cases h0 : c 0 <;> simp [h0] at hc ⊢ <;> omega }
  have hcard : Fintype.card {c : Fin (m + 1) → Bool // popcount c % 2 = b} =
      Fintype.card (Fin m → Bool) := Fintype.card_congr e.symm
  rw [Fintype.card_subtype] at hcard
  simpa [Fintype.card_pi, Fintype.card_bool] using hcard

/-- Intersection size of two Majorana supports from distinct modes:
    `|(choiceSupp c₁) ∩ (choiceSupp c₂)|` has the same parity as `r + popcount c₁ + popcount c₂`. -/
lemma choiceSupp_inter_even_of_same_parity {n p : ℕ} {modes : Fin (2 * p) → Fin n}
    (hinj : Function.Injective modes) {c₁ c₂ : Fin (2 * p) → Bool}
    (hpar : popcount c₁ % 2 = popcount c₂ % 2) :
    Even (choiceSupp modes c₁ ∩ choiceSupp modes c₂).card := by
  have hinter : choiceSupp modes c₁ ∩ choiceSupp modes c₂ =
      (Finset.univ.filter (fun k : Fin (2 * p) => c₁ k = c₂ k)).image (choiceMajorana modes c₁) := by
    ext x
    simp only [Finset.mem_inter, choiceSupp, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨⟨k₁, rfl⟩, ⟨k₂, hk₂⟩⟩
      have hval := congrArg Fin.val hk₂
      dsimp [choiceMajorana] at hval
      have hm : (modes k₂).val = (modes k₁).val := by
        cases h1 : c₁ k₁ <;> cases h2 : c₂ k₂ <;> simp [h1, h2] at hval <;> omega
      have hkeq : k₂ = k₁ := hinj (Fin.ext hm)
      subst hkeq
      have hceq : c₁ k₂ = c₂ k₂ := by
        cases hc1 : c₁ k₂ <;> cases hc2 : c₂ k₂ <;> simp [hc1, hc2] at hval ⊢
      exact ⟨k₂, hceq, rfl⟩
    · rintro ⟨k, hceq, rfl⟩
      exact ⟨⟨k, rfl⟩, ⟨k, by simp [choiceMajorana, hceq]⟩⟩
  rw [hinter, Finset.card_image_of_injective _ (choiceMajorana_injective hinj c₁)]
  -- Count agreeing indices via mod-2 sum: `∑ (1 + [c₁ k] + [c₂ k]) ≡ 2p + popcount c₁ + popcount c₂ (mod 2)`
  have hmod : (Finset.univ.filter (fun k : Fin (2 * p) => c₁ k = c₂ k)).card % 2 =
      (2 * p + popcount c₁ + popcount c₂) % 2 := by
    have hsum : ∀ s : Finset (Fin (2 * p)),
        (s.filter (fun k => c₁ k = c₂ k)).card % 2 =
          (s.card + (s.filter (fun k => c₁ k = true)).card +
            (s.filter (fun k => c₂ k = true)).card) % 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.card_insert_of_notMem ha, Finset.filter_insert, Finset.filter_insert,
            Finset.filter_insert]
          cases hc1 : c₁ a <;> cases hc2 : c₂ a <;>
            simp [hc1, hc2, Finset.card_insert_of_notMem, ha] <;> omega
    simpa [popcount, Fintype.card_fin] using hsum Finset.univ
  have hev : (Finset.univ.filter (fun k : Fin (2 * p) => c₁ k = c₂ k)).card % 2 = 0 := by
    rw [hmod]; omega
  exact Nat.even_iff.mpr hev

/-- Even ≤2-body fermionic Hamiltonian `H = ∑ a, c_a Q_{S_a}` on `n` modes (after scalar removal). -/
structure FermionicObjective (n : ℕ) where
  ι : Type
  instFintype : Fintype ι
  instDecidableEq : DecidableEq ι
  supp : ι → Finset (Fin (2 * n))
  coeff : ι → ℝ
  supp_even : ∀ a, Even (supp a).card
  supp_card_pos : ∀ a, 1 ≤ (supp a).card
  supp_card_le : ∀ a, (supp a).card ≤ 4

attribute [instance] FermionicObjective.instFintype FermionicObjective.instDecidableEq

namespace FermionicObjective

variable {n : ℕ} (H : FermionicObjective n)

/-- Hermitian matrix of the fermionic objective `H = ∑ a, c_a Q_{S_a}`. -/
def mat : HermitianMat (QubitVec n) ℂ :=
  ∑ a : H.ι, H.coeff a • majoranaWordHerm n (H.supp a)

/-- Coefficient ℓ₁ norm `λ_H = ∑ a, |c_a|`. -/
def lambdaH : ℝ :=
  ∑ a : H.ι, |H.coeff a|

lemma lambdaH_nonneg : 0 ≤ H.lambdaH :=
  Finset.sum_nonneg fun _a _ => abs_nonneg _

/-- Common-index weight `u_i = ∑_{a : i ∈ S_a} |c_a|` (`app_pool.tex:36`). -/
def commonWeight (i : Fin (2 * n)) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : H.ι => i ∈ H.supp a), |H.coeff a|

lemma commonWeight_nonneg (i : Fin (2 * n)) : 0 ≤ H.commonWeight i :=
  Finset.sum_nonneg fun _a _ => abs_nonneg _

lemma commonWeight_le_lambdaH (i : Fin (2 * n)) : H.commonWeight i ≤ H.lambdaH :=
  Finset.sum_le_univ_sum_of_nonneg (fun a => abs_nonneg (H.coeff a))

/-- `∑_i u_i ≤ 4 λ_H` (`app_pool.tex:42`). -/
theorem sum_commonWeight_le : ∑ i : Fin (2 * n), H.commonWeight i ≤ 4 * H.lambdaH := by
  unfold commonWeight lambdaH
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  calc ∑ a : H.ι, ∑ i : Fin (2 * n), (if i ∈ H.supp a then |H.coeff a| else 0)
      = ∑ a : H.ι, ((H.supp a).card : ℝ) * |H.coeff a| := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun i : Fin (2 * n) => i ∈ H.supp a) = H.supp a := by
          ext i; simp
        rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a : H.ι, (4 : ℝ) * |H.coeff a| := by
        refine Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast H.supp_card_le a) (abs_nonneg _)
    _ = 4 * ∑ a : H.ι, |H.coeff a| := by rw [← Finset.mul_sum]

/-- `∑_i u_i^2 ≤ 4 λ_H^2` (`app_pool.tex:244`). -/
theorem sum_commonWeight_sq_le :
    ∑ i : Fin (2 * n), (H.commonWeight i) ^ 2 ≤ 4 * H.lambdaH ^ 2 := by
  calc ∑ i : Fin (2 * n), (H.commonWeight i) ^ 2
      ≤ ∑ i : Fin (2 * n), H.lambdaH * H.commonWeight i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (H.commonWeight_le_lambdaH i) (H.commonWeight_nonneg i)
    _ = H.lambdaH * ∑ i : Fin (2 * n), H.commonWeight i := (Finset.mul_sum _ _ _).symm
    _ ≤ H.lambdaH * (4 * H.lambdaH) :=
        mul_le_mul_of_nonneg_left H.sum_commonWeight_le H.lambdaH_nonneg
    _ = 4 * H.lambdaH ^ 2 := by ring

/-- `∑_i u_i^4 ≤ 4 λ_H^4` (`app_pool.tex:152`). -/
theorem sum_commonWeight_pow_four_le :
    ∑ i : Fin (2 * n), (H.commonWeight i) ^ 4 ≤ 4 * H.lambdaH ^ 4 := by
  calc ∑ i : Fin (2 * n), (H.commonWeight i) ^ 4
      ≤ ∑ i : Fin (2 * n), H.lambdaH ^ 3 * H.commonWeight i := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h0 := H.commonWeight_nonneg i
        have hle := H.commonWeight_le_lambdaH i
        calc (H.commonWeight i) ^ 4 = (H.commonWeight i) ^ 3 * H.commonWeight i := by ring
          _ ≤ H.lambdaH ^ 3 * H.commonWeight i :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hle 3) h0
    _ = H.lambdaH ^ 3 * ∑ i : Fin (2 * n), H.commonWeight i := (Finset.mul_sum _ _ _).symm
    _ ≤ H.lambdaH ^ 3 * (4 * H.lambdaH) :=
        mul_le_mul_of_nonneg_left H.sum_commonWeight_le (pow_nonneg H.lambdaH_nonneg 3)
    _ = 4 * H.lambdaH ^ 4 := by ring

/-- Least-intersection assignment predicate: objective term `a` is assigned to index `i`
    for pool support `T` iff `|S_a ∩ T|` is odd and `i` is the minimum of `S_a ∩ T`. -/
def assignedTo (i : Fin (2 * n)) (T : Finset (Fin (2 * n))) (a : H.ι) : Prop :=
  Odd (H.supp a ∩ T).card ∧ i ∈ H.supp a ∩ T ∧ ∀ j ∈ H.supp a ∩ T, i ≤ j

instance instDecidableAssignedTo (i : Fin (2 * n)) (T : Finset (Fin (2 * n))) (a : H.ι) :
    Decidable (H.assignedTo i T a) := by
  unfold assignedTo
  haveI : Decidable (Odd (H.supp a ∩ T).card) := by
    rw [Nat.odd_iff]
    infer_instance
  infer_instance

/-- Sign of a real coefficient as `±1` (`1` for `c ≥ 0`, `-1` for `c < 0`). -/
def coeffSign (c : ℝ) : ℝ := if 0 ≤ c then 1 else -1

lemma coeffSign_cases (c : ℝ) : coeffSign c = 1 ∨ coeffSign c = -1 := by
  unfold coeffSign; split_ifs <;> simp

lemma abs_mul_coeffSign (c : ℝ) : |c| * coeffSign c = c := by
  unfold coeffSign
  split_ifs with h
  · rw [abs_of_nonneg h, mul_one]
  · push Not at h; rw [abs_of_neg h]; ring

/-- Normalized common-index component `z_{i, T}` (`app_pool.tex:37–38`). -/
def componentZ (ρ : MState (QubitVec n)) (i : Fin (2 * n)) (T : Finset (Fin (2 * n))) : ℝ :=
  if H.commonWeight i = 0 then 0
  else (H.commonWeight i)⁻¹ *
    ∑ a ∈ Finset.univ.filter (H.assignedTo i T),
      |H.coeff a| *
        RCLike.re ((ρ.m * ((Complex.I * (coeffSign (H.coeff a) : ℂ)) •
          (majoranaWord n T * majoranaWord n (H.supp a)))).trace)

/-- Probability distribution over objective terms `a` containing index `i` (when `u_i > 0`). -/
def indexTermDist (i : Fin (2 * n)) (hi : 0 < H.commonWeight i) : ProbDistribution H.ι :=
  ProbDistribution.mk'
    (fun a => if i ∈ H.supp a then |H.coeff a| / H.commonWeight i else 0)
    (fun a => by split_ifs; exact div_nonneg (abs_nonneg _) hi.le; exact le_rfl)
    (by
      rw [← Finset.sum_filter, ← Finset.sum_div]
      exact div_self hi.ne')

/-- Reversed-shift representation of `z_{i, T}`: expectation over `a ~ indexTermDist i`
    of the masked shifted readout `1_{assigned} * ⟨Q_T⟩_{R_{a,+} ρ R_{a,+}†}`. -/
theorem componentZ_eq_shifted_expect (ρ : MState (QubitVec n)) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (T : Finset (Fin (2 * n))) :
    H.componentZ ρ i T =
      probExpect (H.indexTermDist i hi) fun a =>
        if H.assignedTo i T a then
          (reversedShiftState (majoranaWordHerm n (H.supp a)) (coeffSign (H.coeff a)) ρ).exp_val
            (majoranaWordHerm n T)
        else 0 := by
  unfold componentZ probExpect
  simp only [hi.ne', ↓reduceIte]
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hass : H.assignedTo i T a
  · have hiS : i ∈ H.supp a := (Finset.mem_inter.mp hass.2.1).1
    have hanti : majoranaWord n (H.supp a) * majoranaWord n T =
        -(majoranaWord n T * majoranaWord n (H.supp a)) :=
      majoranaWord_even_anticomm (Or.inl (H.supp_even a)) hass.1
    have hexp := reversedShiftState_exp_val_anticomm (majoranaWordHerm n (H.supp a))
      (majoranaWordHerm n T) (majoranaWord_sq_one n (H.supp a))
      (coeffSign_cases (H.coeff a)) ρ hanti
    have hp : (H.indexTermDist i hi a : ℝ) = if i ∈ H.supp a then |H.coeff a| / H.commonWeight i else 0 := rfl
    rw [hp]
    simp only [hass, hiS, ↓reduceIte, hexp, majoranaWordHerm_mat]
    ring
  · simp [hass]

/-- Exact common-index decomposition `g(Q_T) = ∑_{i ∈ T} u_i z_{i, T}` (`app_pool.tex:39`). -/
theorem gradVal_eq_sum_commonIndex (ρ : MState (QubitVec n)) (T : Finset (Fin (2 * n))) :
    gradVal H.mat ρ (majoranaWordHerm n T) =
      ∑ i ∈ T, H.commonWeight i * H.componentZ ρ i T := by
  -- Expand `gradVal H.mat ρ Q_T` as a sum over `a : H.ι`
  have hgrad_sum : gradVal H.mat ρ (majoranaWordHerm n T) =
      ∑ a : H.ι, if Odd (H.supp a ∩ T).card then
        |H.coeff a| * RCLike.re ((ρ.m * ((Complex.I * (coeffSign (H.coeff a) : ℂ)) •
          (majoranaWord n T * majoranaWord n (H.supp a)))).trace)
      else 0 := by
    unfold gradVal FermionicObjective.mat
    have hmat : (∑ a : H.ι, H.coeff a • majoranaWordHerm n (H.supp a)).mat =
        ∑ a : H.ι, (H.coeff a : ℂ) • majoranaWord n (H.supp a) := by
      simp [HermitianMat.mat_finset_sum]
    rw [hmat, majoranaWordHerm_mat, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.smul_sum, Matrix.trace_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.mul_smul, smul_smul]
    rcases Nat.even_or_odd (H.supp a ∩ T).card with hev | hodd
    · have hnot : ¬ Odd (H.supp a ∩ T).card := Nat.not_odd_iff_even.mpr hev
      simp only [hnot, ↓reduceIte]
      have hcomm := majoranaWord_even_comm (Or.inl (H.supp_even a)) hev
      rw [hcomm, sub_self, Matrix.mul_zero, smul_zero, Matrix.trace_zero, map_zero]
    · simp only [hodd, ↓reduceIte]
      have hanti := majoranaWord_even_anticomm (Or.inl (H.supp_even a)) hodd
      have hdiff : majoranaWord n T * majoranaWord n (H.supp a) -
          majoranaWord n (H.supp a) * majoranaWord n T =
          (2 : ℂ) • (majoranaWord n T * majoranaWord n (H.supp a)) := by
        rw [hanti, sub_neg_eq_add, two_smul]
      rw [hdiff, Matrix.mul_smul, smul_smul, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul]
      have hc : (Complex.I / 2 : ℂ) * (H.coeff a : ℂ) * 2 =
          ((|H.coeff a| : ℝ) : ℂ) * (Complex.I * (coeffSign (H.coeff a) : ℂ)) := by
        have habs : ((|H.coeff a| : ℝ) : ℂ) * (coeffSign (H.coeff a) : ℂ) = (H.coeff a : ℂ) := by
          exact_mod_cast abs_mul_coeffSign (H.coeff a)
        linear_combination Complex.I * habs.symm
      rw [hc]
      simp only [smul_eq_mul, RCLike.re_to_complex, mul_assoc, Complex.re_ofReal_mul]
  rw [hgrad_sum]
  -- Rewrite RHS: each term `a` with `Odd |S_a ∩ T|` is assigned to a unique `i ∈ T` (its minimum!)
  have hrhs : ∑ i ∈ T, H.commonWeight i * H.componentZ ρ i T =
      ∑ i ∈ T, ∑ a : H.ι, if H.assignedTo i T a then
        |H.coeff a| * RCLike.re ((ρ.m * ((Complex.I * (coeffSign (H.coeff a) : ℂ)) •
          (majoranaWord n T * majoranaWord n (H.supp a)))).trace)
      else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold componentZ
    by_cases hu : H.commonWeight i = 0
    · simp only [hu, ↓reduceIte, mul_zero]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with hass
      · have hiS : i ∈ H.supp a := (Finset.mem_inter.mp hass.2.1).1
        have hzero : |H.coeff a| = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => abs_nonneg (H.coeff b))).mp hu a
            (by simp [hiS])
          exact this
        rw [hzero, zero_mul]
      · rfl
    · simp only [hu, ↓reduceIte]
      rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul, Finset.sum_filter]
  rw [hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hodd : Odd (H.supp a ∩ T).card
  · simp only [hodd, ↓reduceIte]
    have hne : (H.supp a ∩ T).Nonempty := by
      rcases hodd with ⟨k, hk⟩
      exact Finset.card_pos.mp (by omega)
    let i₀ := (H.supp a ∩ T).min' hne
    have hi₀_mem : i₀ ∈ H.supp a ∩ T := Finset.min'_mem _ hne
    have hi₀_T : i₀ ∈ T := (Finset.mem_inter.mp hi₀_mem).2
    have hi₀_ass : H.assignedTo i₀ T a := ⟨hodd, hi₀_mem, fun j hj => Finset.min'_le _ j hj⟩
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀_ass]
    · intro i _ hne_i
      have hnot : ¬ H.assignedTo i T a := fun hass =>
        hne_i (le_antisymm (hass.2.2 i₀ hi₀_mem) (Finset.min'_le _ i hass.2.1))
      simp [hnot]
    · intro hnot; exact False.elim (hnot hi₀_T)
  · simp only [hodd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : ¬ H.assignedTo i T a := fun hass => hodd hass.1
    simp [hnot]

/-- Anticommutation uncertainty for `z_{i, T}` (`app_pool.tex:50–52`):
    for any pairwise anticommuting family `F` of supports, `∑_{T ∈ F} z_{i, T}^2 ≤ 1`. -/
theorem componentZ_anticomm_sum_sq_le_one (ρ : MState (QubitVec n)) (i : Fin (2 * n))
    (F : Finset (Finset (Fin (2 * n))))
    (hanti : ∀ T₁ ∈ F, ∀ T₂ ∈ F, T₁ ≠ T₂ →
      majoranaWord n T₁ * majoranaWord n T₂ = -(majoranaWord n T₂ * majoranaWord n T₁)) :
    ∑ T ∈ F, (H.componentZ ρ i T) ^ 2 ≤ 1 := by
  by_cases hi : H.commonWeight i = 0
  · have h0 : ∀ T ∈ F, (H.componentZ ρ i T) ^ 2 = 0 := by
      intro T _; simp [componentZ, hi]
    rw [Finset.sum_eq_zero h0]; norm_num
  · have hipos : 0 < H.commonWeight i := lt_of_le_of_ne (H.commonWeight_nonneg i) (Ne.symm hi)
    -- Apply Cauchy-Schwarz (convexity of square) to `z_{i, T} = E_a[mask(a, T) * ⟨Q_T⟩_{σ_a}]`
    let p := H.indexTermDist i hipos
    let σ : H.ι → MState (QubitVec n) := fun a =>
      reversedShiftState (majoranaWordHerm n (H.supp a)) (coeffSign (H.coeff a)) ρ
    have hcs : ∀ T ∈ F, (H.componentZ ρ i T) ^ 2 ≤
        probExpect p (fun a => ((σ a).exp_val (majoranaWordHerm n T)) ^ 2) := by
      intro T _
      rw [H.componentZ_eq_shifted_expect ρ i hipos T]
      let g : H.ι → ℝ := fun a => if H.assignedTo i T a then (σ a).exp_val (majoranaWordHerm n T) else 0
      have hsq_le : (probExpect p g) ^ 2 ≤ probExpect p (fun a => (g a) ^ 2) := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset H.ι))
          (f := fun a => Real.sqrt (p a : ℝ))
          (g := fun a => Real.sqrt (p a : ℝ) * g a)
        have h2 : ∑ a : H.ι, Real.sqrt (p a : ℝ) * (Real.sqrt (p a : ℝ) * g a) = probExpect p g := by
          unfold probExpect
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← mul_assoc, Real.mul_self_sqrt (prob_nonneg p a)]
        have h3 : ∑ a : H.ι, (Real.sqrt (p a : ℝ)) ^ 2 = 1 := by
          have : ∑ a : H.ι, (Real.sqrt (p a : ℝ)) ^ 2 = ∑ a : H.ι, (p a : ℝ) :=
            Finset.sum_congr rfl fun a _ => Real.sq_sqrt (prob_nonneg p a)
          rw [this, p.normalized]
        have h4 : ∑ a : H.ι, (Real.sqrt (p a : ℝ) * g a) ^ 2 = probExpect p (fun a => (g a) ^ 2) := by
          unfold probExpect
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_pow, Real.sq_sqrt (prob_nonneg p a)]
        rw [h2, h3, h4, one_mul] at h1
        exact h1
      refine hsq_le.trans (probExpect_mono p fun a => ?_)
      dsimp [g]; split_ifs
      · exact le_rfl
      · simpa using sq_nonneg ((σ a).exp_val (majoranaWordHerm n T))
    calc ∑ T ∈ F, (H.componentZ ρ i T) ^ 2
        ≤ ∑ T ∈ F, probExpect p (fun a => ((σ a).exp_val (majoranaWordHerm n T)) ^ 2) :=
          Finset.sum_le_sum hcs
      _ = probExpect p (fun a => ∑ T ∈ F, ((σ a).exp_val (majoranaWordHerm n T)) ^ 2) := by
          simp only [probExpect, Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ probExpect p (fun _ => 1) := by
          refine probExpect_mono p fun a => ?_
          exact anticomm_involution_uncertainty F (majoranaWordHerm n)
            (fun T _ => majoranaWord_sq_one n T) hanti (σ a)
      _ = 1 := probExpect_const p 1

/-- Tolerance allocation `η_i = ε / (8 u_i)` (`app_pool.tex:68`). -/
def poolTol (ε : ℝ) (i : Fin (2 * n)) : ℝ :=
  ε / (8 * H.commonWeight i)

/-- Failure probability allocation `ξ_i = δ / (4 n) + δ u_i / (8 λ_H)` (`app_pool.tex:68`). -/
def poolFail (δ : ℝ) (i : Fin (2 * n)) : ℝ :=
  δ / (4 * (n : ℝ)) + δ * H.commonWeight i / (8 * H.lambdaH)

/-- Tolerance-failure product lower bound `η_i ξ_i ≥ δ / (64 L)` (`app_pool.tex:244`). -/
theorem poolTol_mul_poolFail_ge {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hlam : 0 < H.lambdaH) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i) :
    δ / (64 * (H.lambdaH / ε)) ≤ H.poolTol ε i * H.poolFail δ i := by
  unfold poolTol poolFail
  have h1 : 0 ≤ δ / (4 * (n : ℝ)) := by positivity
  have htol : 0 ≤ ε / (8 * H.commonWeight i) := by positivity
  calc δ / (64 * (H.lambdaH / ε))
      = (ε / (8 * H.commonWeight i)) * (δ * H.commonWeight i / (8 * H.lambdaH)) := by
        field_simp [hi.ne', hlam.ne', hε.ne']; ring
    _ ≤ (ε / (8 * H.commonWeight i)) * (δ / (4 * (n : ℝ)) + δ * H.commonWeight i / (8 * H.lambdaH)) := by
        exact mul_le_mul_of_nonneg_left (by linarith) htol

/-- Total failure budget bound `∑_i ξ_i ≤ δ` (`app_pool.tex:68–73`). -/
theorem sum_poolFail_le {δ : ℝ} (hn : 0 < n) (hδ : 0 ≤ δ) (hlam : 0 < H.lambdaH) :
    ∑ i : Fin (2 * n), H.poolFail δ i ≤ δ := by
  unfold poolFail
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpart1 : ((2 * n : ℕ) : ℝ) * (δ / (4 * (n : ℝ))) = δ / 2 := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast; field_simp [hn']; ring
  have hpart2 : ∑ i : Fin (2 * n), δ * H.commonWeight i / (8 * H.lambdaH) ≤ δ / 2 := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
    calc δ * (∑ i : Fin (2 * n), H.commonWeight i) / (8 * H.lambdaH)
        ≤ δ * (4 * H.lambdaH) / (8 * H.lambdaH) := by
          gcongr; exact H.sum_commonWeight_le
      _ = δ / 2 := by field_simp [hlam.ne']; ring
  linarith

end FermionicObjective

/-- **Item 1 (`excitation_pauli_expansion`, `app_pool.tex:11–90`):**
    1. Any rank-`p` (`p ≥ 1`) fermionic excitation `F` on `2p` distinct modes satisfies
       `F - F† = -(i/2) ∑_{j=1}^{2^{2p-1}} β_j Q_j` with `2^{2p-1}` pairwise commuting
       Hermitian Majorana words of degree `2p`, `|β_j| = 2 / 2^{2p-1}`, `∑ |β_j| = 2`
       (in particular `β = 2` for singles `p = 1` and doubles `p = 2`), and
       `F + F† = ∑_{j=1}^{2^{2p-1}} α_j Q'_j` with `|α_j| = 1 / 2^{2p-1}`.
    2. Majorana-support anticommutation parity rule for even supports.
    3. For any even ≤2-body fermionic objective `H`, common-index assignment obeys
       `∑ u_i ≤ 4 λ_H`, `∑ u_i^2 ≤ 4 λ_H^2`, `∑ u_i^4 ≤ 4 λ_H^4`, `g(Q_T) = ∑_{i∈T} u_i z_{i,T}`,
       and tolerance/failure allocation `η_i ξ_i ≥ δ / (64 L)` with `∑ ξ_i ≤ δ`. -/
theorem excitation_pauli_expansion {n p : ℕ} (hp : 1 ≤ p)
    (modes : Fin (2 * p) → Fin n) (hinj : Function.Injective modes)
    (isCre : Fin (2 * p) → Bool) :
    let F := excitationOp n p modes isCre
    let r := 2 ^ (2 * p - 1)
    (∃ (β : Fin r → ℝ) (supp : Fin r → Finset (Fin (2 * n))),
      F - Fᴴ = (-(Complex.I / 2 : ℂ)) • ∑ j : Fin r, (β j : ℂ) • majoranaWord n (supp j) ∧
      (∀ j, |β j| = 2 / (r : ℝ)) ∧
      (∑ j : Fin r, |β j| = 2) ∧
      (∀ j, (supp j).card = 2 * p) ∧
      (∀ j, (supp j).image (fun m : Fin (2 * n) => (⟨m.val / 2, by omega⟩ : Fin n)) =
        Finset.univ.image modes) ∧
      (∀ j₁ j₂, majoranaWord n (supp j₁) * majoranaWord n (supp j₂) =
        majoranaWord n (supp j₂) * majoranaWord n (supp j₁))) ∧
    (∃ (α : Fin r → ℝ) (supp' : Fin r → Finset (Fin (2 * n))),
      F + Fᴴ = ∑ j : Fin r, (α j : ℂ) • majoranaWord n (supp' j) ∧
      (∀ j, |α j| = 1 / (r : ℝ)) ∧
      (∀ j, (supp' j).card = 2 * p) ∧
      (∀ j₁ j₂, majoranaWord n (supp' j₁) * majoranaWord n (supp' j₂) =
        majoranaWord n (supp' j₂) * majoranaWord n (supp' j₁))) := by
  intro F r
  have hF : F = ∑ c : Fin (2 * p) → Bool,
      (∏ k : Fin (2 * p), choiceFactorCoeff (isCre k) (c k)) •
        majoranaListProd n ((List.finRange (2 * p)).map fun k => choiceMajorana modes c k) :=
    ladderProd_expand (2 * p) modes isCre
  -- Analyze each term `T c = (∏ choiceFactorCoeff) • majoranaListProd`
  -- Step 1: relate `majoranaListProd` to `majoranaWord (choiceSupp modes c)` up to sign `±1` and `majoranaPhase (2p)`
  have hterm_word : ∀ c : Fin (2 * p) → Bool,
      ∃ (s : ℝ), (s = 1 ∨ s = -1) ∧
        (∏ k : Fin (2 * p), choiceFactorCoeff (isCre k) (c k)) •
          majoranaListProd n ((List.finRange (2 * p)).map fun k => choiceMajorana modes c k) =
          (if (p + popcount c) % 2 = 1 then
            (-(Complex.I / 2 : ℂ)) * ((s * (2 / (r : ℝ)) / 2 : ℝ) : ℂ)
          else
            ((s * (1 / (r : ℝ)) / 2 : ℝ) : ℂ)) • majoranaWord n (choiceSupp modes c) := by
    intro c
    let L := (List.finRange (2 * p)).map fun k => choiceMajorana modes c k
    have hL_nd : L.Nodup :=
      (List.nodup_finRange (2 * p)).map (choiceMajorana_injective hinj c)
    have hL_perm : L.Perm ((choiceSupp modes c).sort (· ≤ ·)) := by
      rw [List.perm_iff_count]
      intro x
      rw [List.Nodup.count hL_nd, List.Nodup.count ((choiceSupp modes c).sort_nodup (· ≤ ·))]
      simp only [L, List.mem_map, List.mem_finRange, true_and, Finset.mem_sort, choiceSupp,
        Finset.mem_image, Finset.mem_univ]
    rcases majoranaListProd_perm hL_nd hL_perm with ⟨sp, hsp, hL_eq⟩
    -- Factor out `(1/2)^(2p)` and signs `±1` and `I^(popcount c)` from `∏ choiceFactorCoeff`
    have hcoeff_fac : ∃ (sc : ℝ), (sc = 1 ∨ sc = -1) ∧
        (∏ k : Fin (2 * p), choiceFactorCoeff (isCre k) (c k)) =
          ((sc / (2 ^ (2 * p) : ℝ) : ℝ) : ℂ) * Complex.I ^ (popcount c) := by
      have hgen : ∀ s : Finset (Fin (2 * p)),
          ∃ (sc : ℝ), (sc = 1 ∨ sc = -1) ∧
            (∏ k ∈ s, choiceFactorCoeff (isCre k) (c k)) =
              ((sc / (2 ^ s.card : ℝ) : ℝ) : ℂ) *
                Complex.I ^ (s.filter (fun k => c k = true)).card := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact ⟨1, Or.inl rfl, by simp⟩
        | @insert a s ha ih =>
            rcases ih with ⟨sc, hsc, heq⟩
            rw [Finset.prod_insert ha, heq, Finset.card_insert_of_notMem ha, Finset.filter_insert]
            cases hca : c a
            · simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨sc, hsc, ?_⟩
              simp only [choiceFactorCoeff, Bool.false_eq_true, ↓reduceIte, mul_one, pow_succ]
              push_cast; ring
            · have hnot_f : a ∉ s.filter (fun k => c k = true) := by simp [ha]
              simp only [↓reduceIte, Finset.card_insert_of_notMem hnot_f]
              cases hcr : isCre a
              · refine ⟨sc, hsc, ?_⟩
                simp only [choiceFactorCoeff, ↓reduceIte, Bool.false_eq_true, pow_succ]
                push_cast; ring
              · refine ⟨-sc, by rcases hsc with rfl | rfl <;> simp, ?_⟩
                simp only [choiceFactorCoeff, ↓reduceIte, pow_succ]
                push_cast; ring
      simpa [popcount, Fintype.card_fin] using hgen Finset.univ
    rcases hcoeff_fac with ⟨sc, hsc, hcoeff_eq⟩
    -- Rewrite `majoranaListProd n ((choiceSupp modes c).sort (· ≤ ·))` via `majoranaWord`
    have hcard_2p : (choiceSupp modes c).card = 2 * p := choiceSupp_card hinj c
    have htri : (2 * p) * (2 * p - 1) / 2 = p * (2 * p - 1) := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
    have htri_mod : ((2 * p) * (2 * p - 1) / 2) % 2 = p % 2 := by
      rw [htri]
      have hodd : (2 * p - 1) % 2 = 1 := by omega
      rw [Nat.mul_mod, hodd, mul_one, Nat.mod_mod]
    have hword_eq : majoranaListProd n ((choiceSupp modes c).sort (· ≤ ·)) =
        (if p % 2 = 1 then -Complex.I else 1) • majoranaWord n (choiceSupp modes c) := by
      unfold majoranaWord majoranaPhase
      rw [hcard_2p, htri_mod, smul_smul]
      rcases Nat.mod_two_eq_zero_or_one p with hp0 | hp1
      · simp [hp0]
      · simp [hp1]
    have hsp_real : ∃ (sr : ℝ), (sr = 1 ∨ sr = -1) ∧ sp = (sr : ℂ) := by
      rcases hsp with rfl | rfl
      · exact ⟨1, Or.inl rfl, by simp⟩
      · exact ⟨-1, Or.inr rfl, by simp⟩
    rcases hsp_real with ⟨sr, hsr, rfl⟩
    have hpowI : ∀ m : ℕ, ∃ (sI : ℝ), (sI = 1 ∨ sI = -1) ∧
        Complex.I ^ m = (sI : ℂ) * (if m % 2 = 1 then Complex.I else 1) := by
      intro m
      have hdiv : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
      rw [hdiv, pow_add, pow_mul, Complex.I_sq]
      rcases Nat.even_or_odd (m / 2) with ⟨q, hq⟩ | ⟨q, hq⟩
      · refine ⟨1, Or.inl rfl, ?_⟩
        rw [show m / 2 = 2 * q by omega, pow_mul]
        rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm]
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [hq, pow_succ, pow_mul]
        rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm]
    rcases hpowI (popcount c) with ⟨sI, hsI, hI_eq⟩
    have hr_eq : (2 ^ (2 * p) : ℝ) = 2 * (r : ℝ) := by
      dsimp [r]
      rw [show 2 * p = (2 * p - 1) + 1 by omega, pow_succ]
      push_cast; ring
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    rw [hcoeff_eq, hL_eq, hword_eq, smul_smul, smul_smul, hI_eq]
    rcases Nat.mod_two_eq_zero_or_one p with hp0 | hp1 <;>
      rcases Nat.mod_two_eq_zero_or_one (popcount c) with hc0 | hc1
    · -- p even, popcount even -> sum even
      have hsum_mod : (p + popcount c) % 2 = 0 := by omega
      refine ⟨sc * sr * sI, ?_, ?_⟩
      · rcases hsc with rfl | rfl <;> rcases hsr with rfl | rfl <;> rcases hsI with rfl | rfl <;> norm_num
      · simp only [hp0, hc0, hsum_mod, zero_ne_one, ↓reduceIte, mul_one]
        congr 1; rw [hr_eq]; push_cast; field_simp [hr_ne]
    · -- p even, popcount odd -> sum odd
      have hsum_mod : (p + popcount c) % 2 = 1 := by omega
      refine ⟨-(sc * sr * sI), ?_, ?_⟩
      · rcases hsc with rfl | rfl <;> rcases hsr with rfl | rfl <;> rcases hsI with rfl | rfl <;> norm_num
      · simp only [hp0, hc1, hsum_mod, zero_ne_one, ↓reduceIte, mul_one]
        congr 1; rw [hr_eq]; push_cast; field_simp [hr_ne]
    · -- p odd, popcount even -> sum odd
      have hsum_mod : (p + popcount c) % 2 = 1 := by omega
      refine ⟨sc * sr * sI, ?_, ?_⟩
      · rcases hsc with rfl | rfl <;> rcases hsr with rfl | rfl <;> rcases hsI with rfl | rfl <;> norm_num
      · simp only [hp1, hc0, hsum_mod, zero_ne_one, ↓reduceIte, mul_one]
        congr 1; rw [hr_eq]; push_cast; field_simp [hr_ne]
    · -- p odd, popcount odd -> sum even
      have hsum_mod : (p + popcount c) % 2 = 0 := by omega
      refine ⟨sc * sr * sI, ?_, ?_⟩
      · rcases hsc with rfl | rfl <;> rcases hsr with rfl | rfl <;> rcases hsI with rfl | rfl <;> norm_num
      · simp only [hp1, hc1, hsum_mod, zero_ne_one, ↓reduceIte]
        congr 1
        have hI2 : Complex.I * (-Complex.I) = 1 := by simp
        rw [hr_eq]; push_cast
        calc ((sc : ℂ) / (2 * (r : ℂ))) * ((sI : ℂ) * Complex.I) * (sr : ℂ) * (-Complex.I)
            = ((sc : ℂ) * (sI : ℂ) * (sr : ℂ) / (2 * (r : ℂ))) * (Complex.I * (-Complex.I)) := by ring
          _ = (sc : ℂ) * (sr : ℂ) * (sI : ℂ) * (1 / (r : ℂ)) / 2 := by rw [hI2]; ring
  choose s_sign hs_sign hterm_eq using hterm_word
  -- Rewrite `F` as sum over odd and even parity choices
  let oddSet := Finset.univ.filter (fun c : Fin (2 * p) → Bool => (p + popcount c) % 2 = 1)
  let evenSet := Finset.univ.filter (fun c : Fin (2 * p) → Bool => (p + popcount c) % 2 = 0)
  have hF_split : F =
      (∑ c ∈ oddSet, (-(Complex.I / 2 : ℂ) * ((s_sign c * (2 / (r : ℝ)) / 2 : ℝ) : ℂ)) •
        majoranaWord n (choiceSupp modes c)) +
      (∑ c ∈ evenSet, (((s_sign c * (1 / (r : ℝ)) / 2 : ℝ) : ℂ)) •
        majoranaWord n (choiceSupp modes c)) := by
    rw [hF]
    simp_rw [hterm_eq]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun c : Fin (2 * p) → Bool => (p + popcount c) % 2 = 1)]
    congr 1
    · refine Finset.sum_congr rfl fun c hc => by
        simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp [hc]
    · have heq_even : Finset.univ.filter (fun c : Fin (2 * p) → Bool => ¬ (p + popcount c) % 2 = 1) =
          evenSet := by
        ext c; simp only [evenSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [heq_even]
      refine Finset.sum_congr rfl fun c hc => by
        simp only [evenSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp [hc]
  have hF_adj : Fᴴ =
      -(∑ c ∈ oddSet, (-(Complex.I / 2 : ℂ) * ((s_sign c * (2 / (r : ℝ)) / 2 : ℝ) : ℂ)) •
        majoranaWord n (choiceSupp modes c)) +
      (∑ c ∈ evenSet, (((s_sign c * (1 / (r : ℝ)) / 2 : ℝ) : ℂ)) •
        majoranaWord n (choiceSupp modes c)) := by
    rw [hF_split, Matrix.conjTranspose_add, Matrix.conjTranspose_sum, Matrix.conjTranspose_sum]
    congr 1
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.conjTranspose_smul, (majoranaWord_hermitian n _).eq, ← neg_smul]
      congr 1
      simp; ring
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.conjTranspose_smul, (majoranaWord_hermitian n _).eq]
      simp
  have hodd_card : oddSet.card = r := by
    have heq : oddSet = Finset.univ.filter (fun c : Fin (2 * p) → Bool =>
        popcount c % 2 = if p % 2 = 0 then 1 else 0) := by
      ext c; simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Nat.mod_two_eq_zero_or_one p with h | h <;> simp [h] <;> omega
    rw [heq]
    have h2p : 2 * p = (2 * p - 1) + 1 := by omega
    have hb : (if p % 2 = 0 then 1 else 0) = 0 ∨ (if p % 2 = 0 then 1 else 0) = 1 := by
      split_ifs <;> simp
    let eFin : (Fin (2 * p) → Bool) ≃ (Fin ((2 * p - 1) + 1) → Bool) :=
      Equiv.arrowCongr (finCongr h2p) (Equiv.refl Bool)
    have hpop_eq : ∀ c : Fin (2 * p) → Bool, popcount (eFin c) = popcount c := by
      intro c
      unfold popcount
      refine Finset.card_bij (fun k _ => (finCongr h2p).symm k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, eFin, Equiv.arrowCongr_apply] at hk ⊢
        exact hk
      · intro k₁ _ k₂ _ h; exact (finCongr h2p).symm.injective h
      · intro k hk
        refine ⟨finCongr h2p k, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, eFin, Equiv.arrowCongr_apply] at hk ⊢
        exact hk
    have hbij : (Finset.univ.filter (fun c : Fin (2 * p) → Bool =>
        popcount c % 2 = if p % 2 = 0 then 1 else 0)).card =
        (Finset.univ.filter (fun c : Fin ((2 * p - 1) + 1) → Bool =>
          popcount c % 2 = if p % 2 = 0 then 1 else 0)).card := by
      refine Finset.card_bij (fun c _ => eFin c) ?_ ?_ ?_
      · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        rwa [hpop_eq]
      · intro c₁ _ c₂ _ h; exact eFin.injective h
      · intro c hc
        refine ⟨eFin.symm c, ?_, eFin.apply_symm_apply c⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        rwa [← hpop_eq, eFin.apply_symm_apply]
    rw [hbij]
    exact card_popcount_parity (2 * p - 1) _ hb
  have heven_card : evenSet.card = r := by
    have heq : evenSet = Finset.univ.filter (fun c : Fin (2 * p) → Bool =>
        popcount c % 2 = if p % 2 = 0 then 0 else 1) := by
      ext c; simp only [evenSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Nat.mod_two_eq_zero_or_one p with h | h <;> simp [h] <;> omega
    rw [heq]
    have h2p : 2 * p = (2 * p - 1) + 1 := by omega
    have hb : (if p % 2 = 0 then 0 else 1) = 0 ∨ (if p % 2 = 0 then 0 else 1) = 1 := by
      split_ifs <;> simp
    let eFin : (Fin (2 * p) → Bool) ≃ (Fin ((2 * p - 1) + 1) → Bool) :=
      Equiv.arrowCongr (finCongr h2p) (Equiv.refl Bool)
    have hpop_eq : ∀ c : Fin (2 * p) → Bool, popcount (eFin c) = popcount c := by
      intro c; unfold popcount
      refine Finset.card_bij (fun k _ => (finCongr h2p).symm k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, eFin, Equiv.arrowCongr_apply] at hk ⊢; exact hk
      · intro k₁ _ k₂ _ h; exact (finCongr h2p).symm.injective h
      · intro k hk
        refine ⟨finCongr h2p k, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, eFin, Equiv.arrowCongr_apply] at hk ⊢; exact hk
    have hbij : (Finset.univ.filter (fun c : Fin (2 * p) → Bool =>
        popcount c % 2 = if p % 2 = 0 then 0 else 1)).card =
        (Finset.univ.filter (fun c : Fin ((2 * p - 1) + 1) → Bool =>
          popcount c % 2 = if p % 2 = 0 then 0 else 1)).card := by
      refine Finset.card_bij (fun c _ => eFin c) ?_ ?_ ?_
      · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        rwa [hpop_eq]
      · intro c₁ _ c₂ _ h; exact eFin.injective h
      · intro c hc
        refine ⟨eFin.symm c, ?_, eFin.apply_symm_apply c⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        rwa [← hpop_eq, eFin.apply_symm_apply]
    rw [hbij]
    exact card_popcount_parity (2 * p - 1) _ hb
  have hr_pos : (0 : ℝ) < r := by positivity
  constructor
  · -- Part 1: `F - Fᴴ`
    let eOdd : Fin r ≃ oddSet := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hodd_card])).symm
    refine ⟨fun j => s_sign (eOdd j).1 * (2 / (r : ℝ)),
      fun j => choiceSupp modes (eOdd j).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hF_adj, hF_split]
      set O := ∑ c ∈ oddSet, (-(Complex.I / 2 : ℂ) * ((s_sign c * (2 / (r : ℝ)) / 2 : ℝ) : ℂ)) •
        majoranaWord n (choiceSupp modes c)
      set E := ∑ c ∈ evenSet, (((s_sign c * (1 / (r : ℝ)) / 2 : ℝ) : ℂ)) •
        majoranaWord n (choiceSupp modes c)
      have hOE : O + E - (-O + E) = (2 : ℂ) • O := by
        rw [two_smul]; abel
      rw [hOE]
      simp only [O, Finset.smul_sum, smul_smul]
      rw [← Finset.sum_coe_sort oddSet, ← Equiv.sum_comp eOdd]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; push_cast; ring
    · intro j
      rw [abs_mul, abs_of_pos (div_pos two_pos hr_pos)]
      rcases hs_sign (eOdd j).1 with h | h <;> simp [h]
    · have habs : ∀ j : Fin r, |s_sign (eOdd j).1 * (2 / (r : ℝ))| = 2 / (r : ℝ) := by
        intro j
        rw [abs_mul, abs_of_pos (div_pos two_pos hr_pos)]
        rcases hs_sign (eOdd j).1 with h | h <;> simp [h]
      simp_rw [habs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hr_pos.ne']
    · intro j; exact choiceSupp_card hinj (eOdd j).1
    · intro j
      ext q
      simp only [choiceSupp, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
      refine exists_congr fun k => ?_
      unfold choiceMajorana
      constructor <;> intro h
      · apply Fin.ext; have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega
      · apply Fin.ext; have := congrArg Fin.val h; dsimp at this ⊢; split_ifs <;> omega
    · intro j₁ j₂
      have h1 := (Finset.mem_filter.mp (eOdd j₁).2).2
      have h2 := (Finset.mem_filter.mp (eOdd j₂).2).2
      have hpar : popcount (eOdd j₁).1 % 2 = popcount (eOdd j₂).1 % 2 := by omega
      exact majoranaWord_even_comm
        (Or.inl (by rw [choiceSupp_card hinj]; exact ⟨p, by omega⟩))
        (choiceSupp_inter_even_of_same_parity hinj hpar)
  · -- Part 2: `F + Fᴴ`
    let eEven : Fin r ≃ evenSet := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, heven_card])).symm
    refine ⟨fun j => s_sign (eEven j).1 * (1 / (r : ℝ)),
      fun j => choiceSupp modes (eEven j).1, ?_, ?_, ?_, ?_⟩
    · rw [hF_adj, hF_split]
      set O := ∑ c ∈ oddSet, (-(Complex.I / 2 : ℂ) * ((s_sign c * (2 / (r : ℝ)) / 2 : ℝ) : ℂ)) •
        majoranaWord n (choiceSupp modes c)
      set E := ∑ c ∈ evenSet, (((s_sign c * (1 / (r : ℝ)) / 2 : ℝ) : ℂ)) •
        majoranaWord n (choiceSupp modes c)
      have hOE : O + E + (-O + E) = (2 : ℂ) • E := by
        rw [two_smul]; abel
      rw [hOE]
      simp only [E, Finset.smul_sum, smul_smul]
      rw [← Finset.sum_coe_sort evenSet, ← Equiv.sum_comp eEven]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; push_cast; ring
    · intro j
      rw [abs_mul, abs_of_pos (div_pos one_pos hr_pos)]
      rcases hs_sign (eEven j).1 with h | h <;> simp [h]
    · intro j; exact choiceSupp_card hinj (eEven j).1
    · intro j₁ j₂
      have h1 := (Finset.mem_filter.mp (eEven j₁).2).2
      have h2 := (Finset.mem_filter.mp (eEven j₂).2).2
      have hpar : popcount (eEven j₁).1 % 2 = popcount (eEven j₂).1 % 2 := by omega
      exact majoranaWord_even_comm
        (Or.inl (by rw [choiceSupp_card hinj]; exact ⟨p, by omega⟩))
        (choiceSupp_inter_even_of_same_parity hinj hpar)

end MajoranaAndExpansion

/-! ## Section 2: Cubic Square Identity (`eq:triple-square`) & Lemma K.1 (`lem:triple`) -/

section CubicSquareAndTripleLemma

/-- Signed quartic Majorana Hermitian operator `Q_e = sgn(e) * Q_{insert i e}` for a triple `e`. -/
def signedTripleHerm (n : ℕ) (i : Fin (2 * n)) (sgn : Finset (Fin (2 * n)) → ℝ)
    (e : Finset (Fin (2 * n))) : HermitianMat (QubitVec n) ℂ :=
  sgn e • majoranaWordHerm n (insert i e)

lemma signedTripleHerm_sq_one {n : ℕ} {i : Fin (2 * n)} {sgn : Finset (Fin (2 * n)) → ℝ}
    {e : Finset (Fin (2 * n))} (hsgn : sgn e = 1 ∨ sgn e = -1) :
    (signedTripleHerm n i sgn e).mat * (signedTripleHerm n i sgn e).mat = 1 := by
  simp only [signedTripleHerm, HermitianMat.mat_smul, majoranaWordHerm_mat,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, majoranaWord_sq_one]
  rcases hsgn with h | h <;> simp [h]

lemma triple_inter_card_le_two {α : Type*} [DecidableEq α] {e₁ e₂ : Finset α}
    (h₁ : e₁.card = 3) (h₂ : e₂.card = 3) (hne : e₁ ≠ e₂) :
    (e₁ ∩ e₂).card ≤ 2 := by
  have hle : (e₁ ∩ e₂).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans h₁.le
  by_contra hgt
  have h3 : (e₁ ∩ e₂).card = 3 := by omega
  have heq1 : e₁ ∩ e₂ = e₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have heq2 : e₁ ∩ e₂ = e₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hne (heq1.symm.trans heq2)

lemma insert_inter_insert_card {α : Type*} [DecidableEq α] {i : α} {e₁ e₂ : Finset α}
    (hi₁ : i ∉ e₁) (hi₂ : i ∉ e₂) :
    (insert i e₁ ∩ insert i e₂).card = 1 + (e₁ ∩ e₂).card := by
  have heq : insert i e₁ ∩ insert i e₂ = insert i (e₁ ∩ e₂) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact Or.inl h1
      · exact Or.inl h1
      · exact Or.inl h2
      · exact Or.inr ⟨h1, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr h1, Or.inr h2⟩
  rw [heq, Finset.card_insert_of_notMem (by simp [hi₁])]
  omega

/-- Distinct triples sharing a fixed Majorana index `i` commute iff `|e₁ ∩ e₂| = 1`,
    and anticommute iff `|e₁ ∩ e₂| ≠ 1` (`|e₁ ∩ e₂| ∈ {0, 2}`). -/
lemma signedTripleHerm_comm_of_inter_eq_one {n : ℕ} {i : Fin (2 * n)}
    {sgn : Finset (Fin (2 * n)) → ℝ} {e₁ e₂ : Finset (Fin (2 * n))}
    (h₁ : e₁.card = 3) (hi₁ : i ∉ e₁) (hi₂ : i ∉ e₂)
    (hinter : (e₁ ∩ e₂).card = 1) :
    (signedTripleHerm n i sgn e₁).mat * (signedTripleHerm n i sgn e₂).mat =
      (signedTripleHerm n i sgn e₂).mat * (signedTripleHerm n i sgn e₁).mat := by
  simp only [signedTripleHerm, HermitianMat.mat_smul, majoranaWordHerm_mat,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hev1 : Even (insert i e₁).card := by
    rw [Finset.card_insert_of_notMem hi₁, h₁]; exact ⟨2, by omega⟩
  have hev_int : Even (insert i e₁ ∩ insert i e₂).card := by
    rw [insert_inter_insert_card hi₁ hi₂, hinter]; exact ⟨1, by omega⟩
  rw [majoranaWord_even_comm (Or.inl hev1) hev_int, mul_comm (sgn e₁) (sgn e₂)]

lemma signedTripleHerm_anticomm_of_inter_ne_one {n : ℕ} {i : Fin (2 * n)}
    {sgn : Finset (Fin (2 * n)) → ℝ} {e₁ e₂ : Finset (Fin (2 * n))}
    (h₁ : e₁.card = 3) (h₂ : e₂.card = 3) (hi₁ : i ∉ e₁) (hi₂ : i ∉ e₂)
    (hne : e₁ ≠ e₂) (hinter : (e₁ ∩ e₂).card ≠ 1) :
    (signedTripleHerm n i sgn e₁).mat * (signedTripleHerm n i sgn e₂).mat =
      -((signedTripleHerm n i sgn e₂).mat * (signedTripleHerm n i sgn e₁).mat) := by
  simp only [signedTripleHerm, HermitianMat.mat_smul, majoranaWordHerm_mat,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hev1 : Even (insert i e₁).card := by
    rw [Finset.card_insert_of_notMem hi₁, h₁]; exact ⟨2, by omega⟩
  have hle2 := triple_inter_card_le_two h₁ h₂ hne
  have hodd_int : Odd (insert i e₁ ∩ insert i e₂).card := by
    rw [insert_inter_insert_card hi₁ hi₂]
    have hcases : (e₁ ∩ e₂).card = 0 ∨ (e₁ ∩ e₂).card = 2 := by omega
    rcases hcases with h0 | h2
    · rw [h0]; exact ⟨0, by omega⟩
    · rw [h2]; exact ⟨1, by omega⟩
  rw [majoranaWord_even_anticomm (Or.inl hev1) hodd_int, smul_neg, mul_comm (sgn e₁) (sgn e₂)]

/-- **Cubic square identity (`eq:triple-square`, `app_pool.tex:110–111`):**
    For any real cubic Majorana sum `K = ∑_{e ∈ E} b_e Q_e` over distinct triples `e = T \ {i}`
    sharing index `i` (with arbitrary Hermitian signs `sgn e ∈ {±1}`) and vertex restrictions
    `K_v = ∑_{e ∈ E, v ∈ e} b_e Q_e`, we have:
    `K^2 = ∑_v K_v^2 - 2 (∑_{e ∈ E} b_e^2) I`. -/
theorem cubic_square_identity {n : ℕ} (i : Fin (2 * n))
    (E : Finset (Finset (Fin (2 * n))))
    (hE : ∀ e ∈ E, e.card = 3 ∧ i ∉ e)
    (sgn : Finset (Fin (2 * n)) → ℝ)
    (hsgn : ∀ e ∈ E, sgn e = 1 ∨ sgn e = -1)
    (b : Finset (Fin (2 * n)) → ℝ) :
    let K : HermitianMat (QubitVec n) ℂ := ∑ e ∈ E, b e • signedTripleHerm n i sgn e
    let Kv : Fin (2 * n) → HermitianMat (QubitVec n) ℂ :=
      fun v => ∑ e ∈ E.filter (fun e => v ∈ e), b e • signedTripleHerm n i sgn e
    K ^ 2 = (∑ v : Fin (2 * n), (Kv v) ^ 2) -
      (2 * ∑ e ∈ E, (b e) ^ 2) • (1 : HermitianMat (QubitVec n) ℂ) := by
  intro K Kv
  set Q : Finset (Fin (2 * n)) → Matrix (QubitVec n) (QubitVec n) ℂ :=
    fun e => (signedTripleHerm n i sgn e).mat
  have hKmat : K.mat = ∑ e ∈ E, (b e : ℂ) • Q e := by
    simp only [K, HermitianMat.mat_finset_sum, HermitianMat.mat_smul, Q]
    refine Finset.sum_congr rfl fun e _ => ?_
    ext x y; simp [Complex.real_smul]
  have hKvmat : ∀ v : Fin (2 * n), (Kv v).mat = ∑ e ∈ E.filter (fun e => v ∈ e), (b e : ℂ) • Q e := by
    intro v
    simp only [Kv, HermitianMat.mat_finset_sum, HermitianMat.mat_smul, Q]
    refine Finset.sum_congr rfl fun e _ => ?_
    ext x y; simp [Complex.real_smul]
  -- Helper: any antisymmetric sum over anticommuting pairs vanishes
  have hanti_zero : ∀ (w : Finset (Fin (2 * n)) → Finset (Fin (2 * n)) → ℂ),
      (∀ e₁ e₂, w e₁ e₂ = w e₂ e₁) →
      ∑ p ∈ (E ×ˢ E).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 1),
        w p.1 p.2 • (Q p.1 * Q p.2) = 0 := by
    intro w hw
    set S := ∑ p ∈ (E ×ˢ E).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 1),
      w p.1 p.2 • (Q p.1 * Q p.2)
    have hneg : S = -S := by
      simp only [S]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, Ne.symm hp.2.1, by rw [Finset.inter_comm]; exact hp.2.2⟩
      · intro p₁ _ p₂ _ h; ext <;> simp_all
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨(p.2, p.1), by
          simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hp.1.2, hp.1.1⟩, Ne.symm hp.2.1, by rw [Finset.inter_comm]; exact hp.2.2⟩, rfl⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        dsimp
        have ha := signedTripleHerm_anticomm_of_inter_ne_one (sgn := sgn)
          (hE p.1 hp.1.1).1 (hE p.2 hp.1.2).1 (hE p.1 hp.1.1).2 (hE p.2 hp.1.2).2 hp.2.1 hp.2.2
        change w p.1 p.2 • (Q p.1 * Q p.2) = -(w p.2 p.1 • (Q p.2 * Q p.1))
        rw [ha, smul_neg, hw p.1 p.2]
    have h2 : (2 : ℂ) • S = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [hneg]
      simp
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Helper: partition `E ×ˢ E` into diagonal, commuting cross, and anticommuting cross
  have hpart : ∀ f : Finset (Fin (2 * n)) × Finset (Fin (2 * n)) → Matrix (QubitVec n) (QubitVec n) ℂ,
      ∑ p ∈ E ×ˢ E, f p =
        (∑ e ∈ E, f (e, e)) +
        (∑ p ∈ (E ×ˢ E).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 1), f p) +
        (∑ p ∈ (E ×ˢ E).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 1), f p) := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not (E ×ˢ E) (fun p => p.1 = p.2)]
    have hdiag : ∑ p ∈ (E ×ˢ E).filter (fun p => p.1 = p.2), f p = ∑ e ∈ E, f (e, e) := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        ext <;> simp_all
      · intro e he; exact ⟨(e, e), by simp [he], rfl⟩
      · intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        cases p; simp_all
    rw [hdiag, add_assoc]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not ((E ×ˢ E).filter (fun p => ¬ p.1 = p.2))
      (fun p => (p.1 ∩ p.2).card = 1)]
    congr 1 <;> (congr 1; ext p; simp only [Finset.mem_filter]; tauto)
  -- Expand `K.mat * K.mat`
  have hK2 : K.mat * K.mat =
      ((∑ e ∈ E, (b e) ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) +
      ∑ p ∈ (E ×ˢ E).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 1),
        ((b p.1 : ℂ) * (b p.2 : ℂ)) • (Q p.1 * Q p.2) := by
    rw [hKmat, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Finset.sum_product']
    rw [hpart (fun p => ((b p.1 : ℂ) * (b p.2 : ℂ)) • (Q p.1 * Q p.2))]
    have hanti := hanti_zero (fun e₁ e₂ => (b e₁ : ℂ) * (b e₂ : ℂ)) (fun e₁ e₂ => mul_comm _ _)
    rw [hanti, add_zero]
    congr 1
    dsimp only
    have hsq : ∀ e ∈ E, ((b e : ℂ) * (b e : ℂ)) • (Q e * Q e) =
        (((b e) ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
      intro e he
      rw [signedTripleHerm_sq_one (hsgn e he)]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hsq, ← Finset.sum_smul]
    congr 1; push_cast; rfl
  -- Expand `∑ v, (Kv v).mat * (Kv v).mat`
  have hKv2 : ∑ v : Fin (2 * n), (Kv v).mat * (Kv v).mat =
      ((3 * ∑ e ∈ E, (b e) ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) +
      ∑ p ∈ (E ×ˢ E).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 1),
        ((b p.1 : ℂ) * (b p.2 : ℂ)) • (Q p.1 * Q p.2) := by
    have hswap : ∑ v : Fin (2 * n), (Kv v).mat * (Kv v).mat =
        ∑ p ∈ E ×ˢ E, ((((p.1 ∩ p.2).card : ℕ) : ℂ) * ((b p.1 : ℂ) * (b p.2 : ℂ))) •
          (Q p.1 * Q p.2) := by
      have hterm : ∀ v : Fin (2 * n), (Kv v).mat * (Kv v).mat =
          ∑ p ∈ E ×ˢ E, if v ∈ p.1 ∩ p.2 then ((b p.1 : ℂ) * (b p.2 : ℂ)) • (Q p.1 * Q p.2) else 0 := by
        intro v
        rw [hKvmat v, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [← Finset.sum_product', ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ⟨e₁, e₂⟩
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_inter]
        tauto
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun v : Fin (2 * n) => v ∈ p.1 ∩ p.2) = p.1 ∩ p.2 := by
        ext v; simp
      rw [hfilt, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    rw [hswap, hpart]
    have hanti := hanti_zero
      (fun e₁ e₂ => (((e₁ ∩ e₂).card : ℕ) : ℂ) * ((b e₁ : ℂ) * (b e₂ : ℂ)))
      (fun e₁ e₂ => by rw [Finset.inter_comm, mul_comm (b e₁ : ℂ) (b e₂ : ℂ)])
    rw [hanti, add_zero]
    congr 1
    · have hdiag : ∀ e ∈ E,
          ((((e ∩ e).card : ℕ) : ℂ) * ((b e : ℂ) * (b e : ℂ))) • (Q e * Q e) =
          (((3 * (b e) ^ 2 : ℝ) : ℂ)) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
        intro e he
        rw [Finset.inter_self, (hE e he).1, signedTripleHerm_sq_one (hsgn e he)]
        congr 1; push_cast; ring
      rw [Finset.sum_congr rfl hdiag, ← Finset.sum_smul]
      congr 1
      rw [Finset.mul_sum]; push_cast; rfl
    · refine Finset.sum_congr rfl fun p hp => ?_
      have h1 := (Finset.mem_filter.mp hp).2.2
      rw [h1]; simp
  -- Subtract `2 ∑ b_e^2 • 1` from `hKv2` to obtain `hK2`
  ext x y
  have hmat_eq : (K ^ 2).mat =
      ((∑ v : Fin (2 * n), (Kv v) ^ 2) -
        (2 * ∑ e ∈ E, (b e) ^ 2) • (1 : HermitianMat (QubitVec n) ℂ)).mat := by
    have hsum_sq : (∑ v : Fin (2 * n), (Kv v) ^ 2).mat =
        ∑ v : Fin (2 * n), (Kv v).mat * (Kv v).mat := by
      rw [HermitianMat.mat_finset_sum]
      refine Finset.sum_congr rfl fun v _ => by rw [HermitianMat.mat_pow, sq]
    rw [HermitianMat.mat_pow, sq, HermitianMat.mat_sub, hsum_sq,
      HermitianMat.mat_smul, HermitianMat.mat_one, hK2, hKv2]
    ext a c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  exact congrFun₂ hmat_eq x y

/-- Greedy matching step at vertex `v`: add triple `e` iff its link edge `e.erase v` is disjoint
    from all edges already chosen in `acc`. -/
def greedyStep {n : ℕ} (v : Fin (2 * n))
    (acc : Finset (Finset (Fin (2 * n)))) (e : Finset (Fin (2 * n))) :
    Finset (Finset (Fin (2 * n))) :=
  if ∀ m ∈ acc, Disjoint (e.erase v) (m.erase v) then insert e acc else acc

/-- Fold greedy matching over a list `L` of triples at vertex `v`. -/
def greedyMatchingFold {n : ℕ} (v : Fin (2 * n)) (L : List (Finset (Fin (2 * n)))) :
    Finset (Finset (Fin (2 * n))) :=
  L.foldl (greedyStep v) ∅

lemma greedyStep_subset_self {n : ℕ} (v : Fin (2 * n))
    (acc : Finset (Finset (Fin (2 * n)))) (e : Finset (Fin (2 * n))) :
    acc ⊆ greedyStep v acc e := by
  unfold greedyStep; split_ifs
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.refl _

lemma greedyStep_subset_insert {n : ℕ} (v : Fin (2 * n))
    (acc : Finset (Finset (Fin (2 * n)))) (e : Finset (Fin (2 * n))) :
    greedyStep v acc e ⊆ insert e acc := by
  unfold greedyStep; split_ifs
  · exact Finset.Subset.refl _
  · exact Finset.subset_insert _ _

lemma greedyFold_subset_left {n : ℕ} (v : Fin (2 * n)) :
    ∀ (L : List (Finset (Fin (2 * n)))) (acc : Finset (Finset (Fin (2 * n)))),
      acc ⊆ L.foldl (greedyStep v) acc
  | [], _ => Finset.Subset.refl _
  | a :: t, acc =>
      (greedyStep_subset_self v acc a).trans (greedyFold_subset_left v t (greedyStep v acc a))

lemma greedyFold_subset_union {n : ℕ} (v : Fin (2 * n)) :
    ∀ (L : List (Finset (Fin (2 * n)))) (acc : Finset (Finset (Fin (2 * n)))),
      L.foldl (greedyStep v) acc ⊆ acc ∪ L.toFinset
  | [], acc => by simp
  | a :: t, acc => by
      simp only [List.foldl_cons, List.toFinset_cons]
      refine (greedyFold_subset_union v t (greedyStep v acc a)).trans ?_
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_insert.mp (greedyStep_subset_insert v acc a h1) with rfl | hacc
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_left _ hacc
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h2)

lemma greedyFold_disjoint {n : ℕ} (v : Fin (2 * n)) :
    ∀ (L : List (Finset (Fin (2 * n)))) (acc : Finset (Finset (Fin (2 * n)))),
      (∀ m₁ ∈ acc, ∀ m₂ ∈ acc, m₁ ≠ m₂ → Disjoint (m₁.erase v) (m₂.erase v)) →
      ∀ m₁ ∈ L.foldl (greedyStep v) acc, ∀ m₂ ∈ L.foldl (greedyStep v) acc,
        m₁ ≠ m₂ → Disjoint (m₁.erase v) (m₂.erase v)
  | [], acc, hacc => hacc
  | a :: t, acc, hacc => by
      simp only [List.foldl_cons]
      refine greedyFold_disjoint v t (greedyStep v acc a) ?_
      intro m₁ hm₁ m₂ hm₂ hne
      unfold greedyStep at hm₁ hm₂
      split_ifs at hm₁ hm₂ with hcond
      · rcases Finset.mem_insert.mp hm₁ with rfl | hm₁' <;>
          rcases Finset.mem_insert.mp hm₂ with rfl | hm₂'
        · exact False.elim (hne rfl)
        · exact hcond m₂ hm₂'
        · exact (hcond m₁ hm₁').symm
        · exact hacc m₁ hm₁' m₂ hm₂' hne
      · exact hacc m₁ hm₁ m₂ hm₂ hne

lemma greedyFold_charge {n : ℕ} (v : Fin (2 * n)) (w : Finset (Fin (2 * n)) → ℝ) :
    ∀ (L : List (Finset (Fin (2 * n)))) (acc : Finset (Finset (Fin (2 * n)))),
      L.Pairwise (fun e₁ e₂ => w e₂ ≤ w e₁) →
      (∀ m ∈ acc, ∀ e ∈ L, w e ≤ w m) →
      (∀ e ∈ L, (e.erase v).Nonempty) →
      ∀ e ∈ L, ∃ m ∈ L.foldl (greedyStep v) acc, w e ≤ w m ∧ ¬ Disjoint (e.erase v) (m.erase v)
  | [], _, _, _, _, _, he => by simp at he
  | a :: t, acc, hpair, hacc_ge, hne, e, he => by
      rw [List.pairwise_cons] at hpair
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp he with h | het
      · subst h
        by_cases hcond : ∀ m ∈ acc, Disjoint (e.erase v) (m.erase v)
        · have ha_in : e ∈ greedyStep v acc e := by
            unfold greedyStep; split_ifs; exact Finset.mem_insert_self _ _
          refine ⟨e, greedyFold_subset_left v t _ ha_in, le_rfl, ?_⟩
          intro hdisj
          obtain ⟨u, hu⟩ := hne e (by simp)
          exact Finset.disjoint_left.mp hdisj hu hu
        · push Not at hcond
          rcases hcond with ⟨m, hm, hndisj⟩
          have hm_in : m ∈ greedyStep v acc e := greedyStep_subset_self v acc e hm
          exact ⟨m, greedyFold_subset_left v t _ hm_in, hacc_ge m hm e (by simp), hndisj⟩
      · refine greedyFold_charge v w t (greedyStep v acc a) hpair.2 ?_
          (fun x hx => hne x (by simp [hx])) e het
        intro m hm x hx
        rcases Finset.mem_insert.mp (greedyStep_subset_insert v acc a hm) with rfl | hm'
        · exact hpair.1 x hx
        · exact hacc_ge m hm' x (by simp [hx])

/-- Link list at vertex `v`, sorted in decreasing order of weight `w`. -/
def sortedLink {n : ℕ} (E : Finset (Finset (Fin (2 * n))))
    (w : Finset (Fin (2 * n)) → ℝ) (v : Fin (2 * n)) : List (Finset (Fin (2 * n))) :=
  (E.filter (fun e => v ∈ e)).toList.mergeSort (fun e₁ e₂ => decide (w e₂ ≤ w e₁))

/-- Greedy matching at vertex `v` in decreasing weight order (`app_pool.tex:82–84`). -/
def greedyMatchingAt {n : ℕ} (E : Finset (Finset (Fin (2 * n))))
    (w : Finset (Fin (2 * n)) → ℝ) (v : Fin (2 * n)) : Finset (Finset (Fin (2 * n))) :=
  greedyMatchingFold v (sortedLink E w v)

lemma sortedLink_perm {n : ℕ} (E : Finset (Finset (Fin (2 * n))))
    (w : Finset (Fin (2 * n)) → ℝ) (v : Fin (2 * n)) :
    (sortedLink E w v).Perm (E.filter (fun e => v ∈ e)).toList :=
  List.mergeSort_perm _ _

lemma sortedLink_pairwise {n : ℕ} (E : Finset (Finset (Fin (2 * n))))
    (w : Finset (Fin (2 * n)) → ℝ) (v : Fin (2 * n)) :
    (sortedLink E w v).Pairwise (fun e₁ e₂ => w e₂ ≤ w e₁) := by
  have hp := List.pairwise_mergeSort (le := fun e₁ e₂ => decide (w e₂ ≤ w e₁))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hbc.trans hab)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (w b) (w a))
    (E.filter (fun e => v ∈ e)).toList
  simpa [sortedLink] using hp

lemma greedyMatchingAt_subset {n : ℕ} (E : Finset (Finset (Fin (2 * n))))
    (w : Finset (Fin (2 * n)) → ℝ) (v : Fin (2 * n)) :
    greedyMatchingAt E w v ⊆ E.filter (fun e => v ∈ e) := by
  intro e he
  have h1 := greedyFold_subset_union v (sortedLink E w v) ∅ he
  simp only [Finset.empty_union, List.mem_toFinset] at h1
  exact Finset.mem_toList.mp ((sortedLink_perm E w v).mem_iff.mp h1)

lemma greedyMatchingAt_disjoint {n : ℕ} (E : Finset (Finset (Fin (2 * n))))
    (w : Finset (Fin (2 * n)) → ℝ) (v : Fin (2 * n)) :
    ∀ m₁ ∈ greedyMatchingAt E w v, ∀ m₂ ∈ greedyMatchingAt E w v,
      m₁ ≠ m₂ → Disjoint (m₁.erase v) (m₂.erase v) :=
  greedyFold_disjoint v (sortedLink E w v) ∅ (by simp)

lemma greedyMatchingAt_charge {n : ℕ} (E : Finset (Finset (Fin (2 * n))))
    (hE : ∀ e ∈ E, e.card = 3) (w : Finset (Fin (2 * n)) → ℝ) (v : Fin (2 * n)) :
    ∀ e ∈ E.filter (fun e => v ∈ e),
      ∃ m ∈ greedyMatchingAt E w v, w e ≤ w m ∧ ¬ Disjoint (e.erase v) (m.erase v) := by
  intro e he
  have he_mem : e ∈ sortedLink E w v :=
    (sortedLink_perm E w v).mem_iff.mpr (Finset.mem_toList.mpr he)
  refine greedyFold_charge v w (sortedLink E w v) ∅ (sortedLink_pairwise E w v) (by simp) ?_ e he_mem
  intro x hx
  have hxE := Finset.mem_filter.mp (Finset.mem_toList.mp ((sortedLink_perm E w v).mem_iff.mp hx))
  have hcard : (x.erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hxE.2, hE x hxE.1]
  exact Finset.card_pos.mp (by omega)

/-- Maximum weight over all vertices `v` of `greedyMatchingAt E w v` (`W` in Lemma K.1). -/
def maxGreedyMatchingWeight {n : ℕ} (hn : 1 ≤ n) (E : Finset (Finset (Fin (2 * n))))
    (w : Finset (Fin (2 * n)) → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
    (fun v : Fin (2 * n) => ∑ e ∈ greedyMatchingAt E w v, w e)

lemma sum_greedyMatchingAt_le_max {n : ℕ} (hn : 1 ≤ n) (E : Finset (Finset (Fin (2 * n))))
    (w : Finset (Fin (2 * n)) → ℝ) (v : Fin (2 * n)) :
    ∑ e ∈ greedyMatchingAt E w v, w e ≤ maxGreedyMatchingWeight hn E w :=
  Finset.le_sup' (fun v : Fin (2 * n) => ∑ e ∈ greedyMatchingAt E w v, w e) (Finset.mem_univ v)

lemma maxGreedyMatchingWeight_nonneg {n : ℕ} (hn : 1 ≤ n) (E : Finset (Finset (Fin (2 * n))))
    (w : Finset (Fin (2 * n)) → ℝ) (hw : ∀ e ∈ E, 0 ≤ w e) :
    0 ≤ maxGreedyMatchingWeight hn E w := by
  let v₀ : Fin (2 * n) := ⟨0, by omega⟩
  have h0 : 0 ≤ ∑ e ∈ greedyMatchingAt E w v₀, w e :=
    Finset.sum_nonneg fun e he => hw e (Finset.mem_filter.mp (greedyMatchingAt_subset E w v₀ he)).1
  exact h0.trans (sum_greedyMatchingAt_le_max hn E w v₀)

/-- Greedy matching is a 1/2-approximation to ANY matching `M'` on the link of vertex `v`
    (`app_selection.tex:107–109`): `∑_{e ∈ M'} w_e ≤ 2 ∑_{m ∈ M_greedy} w_m`. -/
theorem greedyMatchingAt_half_approx {n : ℕ} (E : Finset (Finset (Fin (2 * n))))
    (hE : ∀ e ∈ E, e.card = 3) (w : Finset (Fin (2 * n)) → ℝ) (hw : ∀ e ∈ E, 0 ≤ w e)
    (v : Fin (2 * n)) (M' : Finset (Finset (Fin (2 * n))))
    (hM'_sub : M' ⊆ E.filter (fun e => v ∈ e))
    (hM'_disj : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint (e₁.erase v) (e₂.erase v)) :
    ∑ e ∈ M', w e ≤ 2 * ∑ m ∈ greedyMatchingAt E w v, w m := by
  classical
  -- Charge each `e ∈ M'` to a vertex `u ∈ e.erase v ∩ m.erase v` for some `m ∈ greedyMatchingAt E w v` with `w e ≤ w m`
  have hcharge : ∀ e : Finset (Fin (2 * n)), e ∈ M' →
      ∃ p : Finset (Fin (2 * n)) × Fin (2 * n),
        p.1 ∈ greedyMatchingAt E w v ∧ p.2 ∈ p.1.erase v ∧ p.2 ∈ e.erase v ∧ w e ≤ w p.1 := by
    intro e he
    rcases greedyMatchingAt_charge E hE w v e (hM'_sub he) with ⟨m, hm, hle, hndisj⟩
    obtain ⟨u, hu1, hu2⟩ := Finset.not_disjoint_iff.mp hndisj
    exact ⟨(m, u), hm, hu2, hu1, hle⟩
  choose ch hch using fun e : {x // x ∈ M'} => hcharge e.1 e.2
  -- Notice `e ↦ ch e` is injective on `M'` because `M'` is a matching (each `u` belongs to at most one `e.erase v`)!
  let targets : Finset (Finset (Fin (2 * n)) × Fin (2 * n)) :=
    (greedyMatchingAt E w v).biUnion fun m => (m.erase v).image fun u => (m, u)
  have hmap : ∀ e : {x // x ∈ M'}, ch e ∈ targets := by
    intro e
    simp only [targets, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨(ch e).1, (hch e).1, (ch e).2, (hch e).2.1, rfl⟩
  have hinj : Function.Injective ch := by
    intro e₁ e₂ heq
    by_contra hne
    have hval_ne : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
    have hu1 : (ch e₁).2 ∈ e₁.1.erase v := (hch e₁).2.2.1
    have hu2 : (ch e₁).2 ∈ e₂.1.erase v := heq ▸ (hch e₂).2.2.1
    exact Finset.disjoint_left.mp (hM'_disj e₁.1 e₁.2 e₂.1 e₂.2 hval_ne) hu1 hu2
  calc ∑ e ∈ M', w e
      = ∑ e : {x // x ∈ M'}, w e.1 := (Finset.sum_attach M' w).symm
    _ ≤ ∑ e : {x // x ∈ M'}, w (ch e).1 := Finset.sum_le_sum fun e _ => (hch e).2.2.2
    _ = ∑ p ∈ Finset.univ.image ch, w p.1 :=
          (Finset.sum_image (f := fun p : Finset (Fin (2 * n)) × Fin (2 * n) => w p.1)
            (fun a _ b _ h => hinj h)).symm
    _ ≤ ∑ p ∈ targets, w p.1 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro p hp; rcases Finset.mem_image.mp hp with ⟨e, _, rfl⟩; exact hmap e
        · intro p hp _
          simp only [targets, Finset.mem_biUnion, Finset.mem_image] at hp
          rcases hp with ⟨m, hm, _, _, rfl⟩
          exact hw m (Finset.mem_filter.mp (greedyMatchingAt_subset E w v hm)).1
    _ = ∑ m ∈ greedyMatchingAt E w v, ∑ p ∈ (m.erase v).image (fun u => (m, u)), w p.1 := by
        rw [Finset.sum_biUnion]
        intro m₁ _ m₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm
    _ = ∑ m ∈ greedyMatchingAt E w v, ((m.erase v).card : ℝ) * w m := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_image (f := fun p : Finset (Fin (2 * n)) × Fin (2 * n) => w p.1)
          (fun u₁ _ u₂ _ h => congrArg Prod.snd h)]
        dsimp only
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * ∑ m ∈ greedyMatchingAt E w v, w m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmE := Finset.mem_filter.mp (greedyMatchingAt_subset E w v hm)
        rw [Finset.card_erase_of_mem hmE.2, hE m hmE.1]
        norm_num

/-- Link-restricted weighted uncertainty at vertex `v` (`app_pool.tex:99–104`):
    `∑_{e ∈ E, v ∈ e} w_e ⟨Q_e⟩_σ^2 ≤ 2 ∑_{m ∈ M_v} w_m`. -/
lemma vertex_link_uncertainty_bound {n : ℕ} (i : Fin (2 * n))
    (E : Finset (Finset (Fin (2 * n)))) (hE : ∀ e ∈ E, e.card = 3 ∧ i ∉ e)
    (sgn : Finset (Fin (2 * n)) → ℝ) (hsgn : ∀ e ∈ E, sgn e = 1 ∨ sgn e = -1)
    (w : Finset (Fin (2 * n)) → ℝ) (hw : ∀ e ∈ E, 0 ≤ w e)
    (v : Fin (2 * n)) (σ : MState (QubitVec n)) :
    ∑ e ∈ E.filter (fun e => v ∈ e), w e * (σ.exp_val (signedTripleHerm n i sgn e)) ^ 2 ≤
      2 * ∑ m ∈ greedyMatchingAt E w v, w m := by
  classical
  let Ev := E.filter (fun e => v ∈ e)
  have hcharge : ∀ e ∈ Ev,
      ∃ m ∈ greedyMatchingAt E w v, ∃ u ∈ m.erase v, u ∈ e.erase v ∧ w e ≤ w m := by
    intro e he
    rcases greedyMatchingAt_charge E (fun x hx => (hE x hx).1) w v e he with ⟨m, hm, hle, hndisj⟩
    obtain ⟨u, hu1, hu2⟩ := Finset.not_disjoint_iff.mp hndisj
    exact ⟨m, hm, u, hu2, hu1, hle⟩
  choose chM chM_mem chU chU_mem hch using fun e : {x // x ∈ Ev} => hcharge e.1 e.2
  -- Bound each term `w e ⟨Q_e⟩^2 ≤ w (chM e) ⟨Q_e⟩^2` and group by `(chM e, chU e)`
  have hstep1 : ∑ e ∈ Ev, w e * (σ.exp_val (signedTripleHerm n i sgn e)) ^ 2 ≤
      ∑ m ∈ greedyMatchingAt E w v, w m *
        ∑ u ∈ m.erase v, ∑ e ∈ Ev.filter (fun e => u ∈ e.erase v),
          (σ.exp_val (signedTripleHerm n i sgn e)) ^ 2 := by
    have hpt : ∀ e : {x // x ∈ Ev},
        w e.1 * (σ.exp_val (signedTripleHerm n i sgn e.1)) ^ 2 ≤
          ∑ m ∈ greedyMatchingAt E w v, w m *
            ∑ u ∈ m.erase v,
              if m = chM e ∧ u = chU e then (σ.exp_val (signedTripleHerm n i sgn e.1)) ^ 2 else 0 := by
      intro e
      rw [Finset.sum_eq_single (chM e)]
      · rw [Finset.sum_eq_single (chU e)]
        · simp only [and_self, ↓reduceIte]
          exact mul_le_mul_of_nonneg_right (hch e).2 (sq_nonneg _)
        · intro u _ hu; simp [hu]
        · intro hnot; exact False.elim (hnot (chU_mem e))
      · intro m _ hm
        rw [Finset.sum_eq_zero (fun u _ => by simp [hm]), mul_zero]
      · intro hnot; exact False.elim (hnot (chM_mem e))
    calc ∑ e ∈ Ev, w e * (σ.exp_val (signedTripleHerm n i sgn e)) ^ 2
        = ∑ e : {x // x ∈ Ev}, w e.1 * (σ.exp_val (signedTripleHerm n i sgn e.1)) ^ 2 :=
          (Finset.sum_attach Ev _).symm
      _ ≤ ∑ e : {x // x ∈ Ev}, ∑ m ∈ greedyMatchingAt E w v, w m *
            ∑ u ∈ m.erase v,
              if m = chM e ∧ u = chU e then (σ.exp_val (signedTripleHerm n i sgn e.1)) ^ 2 else 0 :=
          Finset.sum_le_sum fun e _ => hpt e
      _ = ∑ m ∈ greedyMatchingAt E w v, w m *
            ∑ u ∈ m.erase v, ∑ e : {x // x ∈ Ev},
              if m = chM e ∧ u = chU e then (σ.exp_val (signedTripleHerm n i sgn e.1)) ^ 2 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
      _ ≤ ∑ m ∈ greedyMatchingAt E w v, w m *
            ∑ u ∈ m.erase v, ∑ e ∈ Ev.filter (fun e => u ∈ e.erase v),
              (σ.exp_val (signedTripleHerm n i sgn e)) ^ 2 := by
          refine Finset.sum_le_sum fun m hm => ?_
          apply mul_le_mul_of_nonneg_left _ (hw m (Finset.mem_filter.mp (greedyMatchingAt_subset E w v hm)).1)
          refine Finset.sum_le_sum fun u _ => ?_
          have hsub : ∑ e : {x // x ∈ Ev},
              (if m = chM e ∧ u = chU e then (σ.exp_val (signedTripleHerm n i sgn e.1)) ^ 2 else 0) ≤
              ∑ e : {x // x ∈ Ev},
                (if u ∈ e.1.erase v then (σ.exp_val (signedTripleHerm n i sgn e.1)) ^ 2 else 0) := by
            refine Finset.sum_le_sum fun e _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact False.elim (h2 (h1.2 ▸ (hch e).1))
            · exact sq_nonneg _
            · exact le_rfl
          refine hsub.trans (le_of_eq ?_)
          rw [Finset.sum_coe_sort Ev (fun e => if u ∈ e.erase v then (σ.exp_val (signedTripleHerm n i sgn e)) ^ 2 else 0),
            ← Finset.sum_filter]
  -- Every family `Ev.filter (u ∈ e.erase v)` is pairwise anticommuting (distinct triples share `{v, u}`)!
  have hstar : ∀ u : Fin (2 * n), u ≠ v →
      ∑ e ∈ Ev.filter (fun e => u ∈ e.erase v), (σ.exp_val (signedTripleHerm n i sgn e)) ^ 2 ≤ 1 := by
    intro u huv
    refine anticomm_involution_uncertainty _ (signedTripleHerm n i sgn) ?_ ?_ σ
    · intro e he
      exact signedTripleHerm_sq_one (hsgn e (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1)
    · intro e₁ he₁ e₂ he₂ hne
      have h1 := Finset.mem_filter.mp he₁
      have h2 := Finset.mem_filter.mp he₂
      have he₁E := Finset.mem_filter.mp h1.1
      have he₂E := Finset.mem_filter.mp h2.1
      have hsub : ({v, u} : Finset (Fin (2 * n))) ⊆ e₁ ∩ e₂ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨he₁E.2, he₂E.2⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase h1.2, Finset.mem_of_mem_erase h2.2⟩
      have hge2 : 2 ≤ (e₁ ∩ e₂).card := by
        calc 2 = ({v, u} : Finset (Fin (2 * n))).card := (Finset.card_pair huv.symm).symm
          _ ≤ (e₁ ∩ e₂).card := Finset.card_le_card hsub
      exact signedTripleHerm_anticomm_of_inter_ne_one
        (hE e₁ he₁E.1).1 (hE e₂ he₂E.1).1 (hE e₁ he₁E.1).2 (hE e₂ he₂E.1).2 hne (by omega)
  refine hstep1.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hmE := Finset.mem_filter.mp (greedyMatchingAt_subset E w v hm)
  have hwm := hw m hmE.1
  calc w m * ∑ u ∈ m.erase v, ∑ e ∈ Ev.filter (fun e => u ∈ e.erase v),
          (σ.exp_val (signedTripleHerm n i sgn e)) ^ 2
      ≤ w m * ∑ _u ∈ m.erase v, (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hwm
        refine Finset.sum_le_sum fun u hu => hstar u (Finset.ne_of_mem_erase hu)
    _ = 2 * w m := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hmE.2, (hE m hmE.1).1]
        norm_num; ring

/-- **Lemma K.1 (`lem:triple`, `app_pool.tex:91–121`):**
    For any family `E` of distinct quartic Majorana supports sharing a fixed index `i`
    (leaving triples `e = T \ {i}`), arbitrary Hermitian signs `sgn e ∈ {±1}`, and nonnegative
    weights `w_e`, with maximum greedy-matching weight `W = maxGreedyMatchingWeight hn E w`:
    1. Every quantum state `σ : MState (QubitVec n)` satisfies `∑_{e ∈ E} w_e ⟨Q_e⟩_σ^2 ≤ 6 W`.
    2. For every even ≤2-body fermionic objective `H` and state `ρ`,
       `∑_{e ∈ E} w_e z_{i, insert i e}^2 ≤ 6 W`. -/
theorem lem_triple {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n))
    (E : Finset (Finset (Fin (2 * n)))) (hE : ∀ e ∈ E, e.card = 3 ∧ i ∉ e)
    (sgn : Finset (Fin (2 * n)) → ℝ) (hsgn : ∀ e ∈ E, sgn e = 1 ∨ sgn e = -1)
    (w : Finset (Fin (2 * n)) → ℝ) (hw : ∀ e ∈ E, 0 ≤ w e) :
    let W := maxGreedyMatchingWeight hn E w
    (∀ σ : MState (QubitVec n),
      ∑ e ∈ E, w e * (σ.exp_val (signedTripleHerm n i sgn e)) ^ 2 ≤ 6 * W) ∧
    (∀ (H : FermionicObjective n) (ρ : MState (QubitVec n)),
      ∑ e ∈ E, w e * (H.componentZ ρ i (insert i e)) ^ 2 ≤ 6 * W) := by
  intro W
  -- Part 1: prove `∑_{e ∈ E} w e ⟨Q_e⟩_σ^2 ≤ 6 W` for every state `σ`
  have hpart1 : ∀ σ : MState (QubitVec n),
      ∑ e ∈ E, w e * (σ.exp_val (signedTripleHerm n i sgn e)) ^ 2 ≤ 6 * W := by
    intro σ
    let Epos := E.filter (fun e => 0 < w e)
    have hEpos_sub : Epos ⊆ E := Finset.filter_subset _ _
    have hEpos_eq : ∑ e ∈ E, w e * (σ.exp_val (signedTripleHerm n i sgn e)) ^ 2 =
        ∑ e ∈ Epos, w e * (σ.exp_val (signedTripleHerm n i sgn e)) ^ 2 := by
      refine (Finset.sum_subset hEpos_sub ?_).symm
      intro e he hnot
      have hle0 : w e ≤ 0 := by
        simp only [Epos, Finset.mem_filter, not_and, not_lt] at hnot
        exact hnot he
      have hw0 : w e = 0 := le_antisymm hle0 (hw e he)
      simp [hw0]
    rw [hEpos_eq]
    let b : Finset (Fin (2 * n)) → ℝ := fun e => w e * σ.exp_val (signedTripleHerm n i sgn e)
    let K : HermitianMat (QubitVec n) ℂ := ∑ e ∈ Epos, b e • signedTripleHerm n i sgn e
    let Kv : Fin (2 * n) → HermitianMat (QubitVec n) ℂ :=
      fun v => ∑ e ∈ Epos.filter (fun e => v ∈ e), b e • signedTripleHerm n i sgn e
    -- Bound each `Kv v` via Cauchy-Schwarz + `vertex_link_uncertainty_bound`
    have hKv_sq : ∀ v : Fin (2 * n),
        (Kv v) ^ 2 ≤ (2 * W * ∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e) •
          (1 : HermitianMat (QubitVec n) ℂ) := by
      intro v
      refine hermitian_sq_le_of_exp_val_sq_le (Kv v) fun τ => ?_
      have hKv_exp : τ.exp_val (Kv v) =
          ∑ e ∈ Epos.filter (fun e => v ∈ e),
            (b e / Real.sqrt (w e)) * (Real.sqrt (w e) * τ.exp_val (signedTripleHerm n i sgn e)) := by
        simp only [Kv, exp_val_finset_sum, MState.exp_val_smul]
        refine Finset.sum_congr rfl fun e he => ?_
        have hwpos : 0 < w e := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        have hsq_ne : Real.sqrt (w e) ≠ 0 := (Real.sqrt_pos.mpr hwpos).ne'
        field_simp [hsq_ne]
      rw [hKv_exp]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Epos.filter (fun e => v ∈ e))
        (f := fun e => b e / Real.sqrt (w e))
        (g := fun e => Real.sqrt (w e) * τ.exp_val (signedTripleHerm n i sgn e))
      have h1 : ∑ e ∈ Epos.filter (fun e => v ∈ e), (b e / Real.sqrt (w e)) ^ 2 =
          ∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e := by
        refine Finset.sum_congr rfl fun e he => ?_
        have hwpos : 0 < w e := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        rw [div_pow, Real.sq_sqrt hwpos.le]
      have h2 : ∑ e ∈ Epos.filter (fun e => v ∈ e),
            (Real.sqrt (w e) * τ.exp_val (signedTripleHerm n i sgn e)) ^ 2 ≤ 2 * W := by
        have heq : ∑ e ∈ Epos.filter (fun e => v ∈ e),
              (Real.sqrt (w e) * τ.exp_val (signedTripleHerm n i sgn e)) ^ 2 =
            ∑ e ∈ Epos.filter (fun e => v ∈ e),
              w e * (τ.exp_val (signedTripleHerm n i sgn e)) ^ 2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          have hwpos : 0 < w e := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
          rw [mul_pow, Real.sq_sqrt hwpos.le]
        rw [heq]
        have hsub : Epos.filter (fun e => v ∈ e) ⊆ E.filter (fun e => v ∈ e) :=
          Finset.filter_subset_filter _ hEpos_sub
        calc ∑ e ∈ Epos.filter (fun e => v ∈ e), w e * (τ.exp_val (signedTripleHerm n i sgn e)) ^ 2
            ≤ ∑ e ∈ E.filter (fun e => v ∈ e), w e * (τ.exp_val (signedTripleHerm n i sgn e)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ =>
                mul_nonneg (hw e (Finset.mem_filter.mp he).1) (sq_nonneg _)
          _ ≤ 2 * ∑ m ∈ greedyMatchingAt E w v, w m :=
              vertex_link_uncertainty_bound i E hE sgn hsgn w hw v τ
          _ ≤ 2 * W := mul_le_mul_of_nonneg_left (sum_greedyMatchingAt_le_max hn E w v) (by norm_num)
      rw [h1] at hcs
      have hnn : 0 ≤ ∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e :=
        Finset.sum_nonneg fun e he =>
          div_nonneg (sq_nonneg _) (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.le
      calc (∑ e ∈ Epos.filter (fun e => v ∈ e),
              b e / Real.sqrt (w e) * (Real.sqrt (w e) * τ.exp_val (signedTripleHerm n i sgn e))) ^ 2
          ≤ (∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e) *
            (∑ e ∈ Epos.filter (fun e => v ∈ e),
              (Real.sqrt (w e) * τ.exp_val (signedTripleHerm n i sgn e)) ^ 2) := hcs
        _ ≤ (∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e) * (2 * W) :=
            mul_le_mul_of_nonneg_left h2 hnn
        _ = 2 * W * ∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e := by ring
    -- Apply `cubic_square_identity` to `Epos` and evaluate on `σ`
    have hcid := cubic_square_identity i Epos (fun e he => hE e (hEpos_sub he))
      sgn (fun e he => hsgn e (hEpos_sub he)) b
    have hK2_exp : σ.exp_val (K ^ 2) ≤ 6 * W * ∑ e ∈ Epos, (b e) ^ 2 / w e := by
      rw [hcid, σ.exp_val_sub, exp_val_finset_sum, σ.exp_val_smul, σ.exp_val_one, mul_one]
      have hdrop : 0 ≤ 2 * ∑ e ∈ Epos, (b e) ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ => sq_nonneg _)
      have hsum_v : ∑ v : Fin (2 * n), σ.exp_val ((Kv v) ^ 2) ≤
          ∑ v : Fin (2 * n), 2 * W * ∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e := by
        refine Finset.sum_le_sum fun v _ => ?_
        have hle := σ.exp_val_le_exp_val (hKv_sq v)
        simpa [MState.exp_val_smul, MState.exp_val_one] using hle
      have hdouble : ∑ v : Fin (2 * n), ∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e =
          3 * ∑ e ∈ Epos, (b e) ^ 2 / w e := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun v : Fin (2 * n) => v ∈ e) = e := by ext v; simp
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, (hE e (hEpos_sub he)).1]
        norm_num
      calc ∑ v : Fin (2 * n), σ.exp_val ((Kv v) ^ 2) - 2 * ∑ e ∈ Epos, (b e) ^ 2
          ≤ ∑ v : Fin (2 * n), σ.exp_val ((Kv v) ^ 2) := by linarith
        _ ≤ ∑ v : Fin (2 * n), 2 * W * ∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e := hsum_v
        _ = 2 * W * ∑ v : Fin (2 * n), ∑ e ∈ Epos.filter (fun e => v ∈ e), (b e) ^ 2 / w e :=
            (Finset.mul_sum _ _ _).symm
        _ = 6 * W * ∑ e ∈ Epos, (b e) ^ 2 / w e := by rw [hdouble]; ring
    set S := ∑ e ∈ Epos, w e * (σ.exp_val (signedTripleHerm n i sgn e)) ^ 2
    have hK_eq_S : σ.exp_val K = S := by
      simp only [K, exp_val_finset_sum, MState.exp_val_smul, b, S]
      refine Finset.sum_congr rfl fun e _ => by ring
    have hbw_eq_S : ∑ e ∈ Epos, (b e) ^ 2 / w e = S := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hwpos : 0 < w e := (Finset.mem_filter.mp he).2
      dsimp [b]; field_simp [hwpos.ne']
    have hsq_le : S ^ 2 ≤ 6 * W * S := by
      calc S ^ 2 = (σ.exp_val K) ^ 2 := by rw [hK_eq_S]
        _ ≤ σ.exp_val (K ^ 2) := exp_val_sq_le_exp_val_pow_two σ K
        _ ≤ 6 * W * ∑ e ∈ Epos, (b e) ^ 2 / w e := hK2_exp
        _ = 6 * W * S := by rw [hbw_eq_S]
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun e he =>
      mul_nonneg (Finset.mem_filter.mp he).2.le (sq_nonneg _)
    by_cases hS : S = 0
    · rw [hS]
      exact mul_nonneg (by norm_num) (maxGreedyMatchingWeight_nonneg hn E w hw)
    · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
      nlinarith
  refine ⟨hpart1, ?_⟩
  -- Part 2: `∑_{e ∈ E} w_e z_{i, insert i e}^2 ≤ 6 W` via convexity on shifted states
  intro H ρ
  by_cases hui : H.commonWeight i = 0
  · have h0 : ∀ e ∈ E, w e * (H.componentZ ρ i (insert i e)) ^ 2 = 0 := by
      intro e _; simp [FermionicObjective.componentZ, hui]
    rw [Finset.sum_eq_zero h0]
    exact mul_nonneg (by norm_num) (maxGreedyMatchingWeight_nonneg hn E w hw)
  · have hipos : 0 < H.commonWeight i :=
      lt_of_le_of_ne (H.commonWeight_nonneg i) (Ne.symm hui)
    let p := H.indexTermDist i hipos
    let σ : H.ι → MState (QubitVec n) := fun a =>
      reversedShiftState (majoranaWordHerm n (H.supp a)) (FermionicObjective.coeffSign (H.coeff a)) ρ
    have hcs : ∀ e ∈ E, (H.componentZ ρ i (insert i e)) ^ 2 ≤
        probExpect p (fun a => ((σ a).exp_val (signedTripleHerm n i sgn e)) ^ 2) := by
      intro e he
      rw [H.componentZ_eq_shifted_expect ρ i hipos (insert i e)]
      let g : H.ι → ℝ := fun a =>
        if H.assignedTo i (insert i e) a then (σ a).exp_val (majoranaWordHerm n (insert i e)) else 0
      have hsq_le : (probExpect p g) ^ 2 ≤ probExpect p (fun a => (g a) ^ 2) := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset H.ι))
          (f := fun a => Real.sqrt (p a : ℝ))
          (g := fun a => Real.sqrt (p a : ℝ) * g a)
        have h2 : ∑ a : H.ι, Real.sqrt (p a : ℝ) * (Real.sqrt (p a : ℝ) * g a) = probExpect p g := by
          unfold probExpect
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← mul_assoc, Real.mul_self_sqrt (prob_nonneg p a)]
        have h3 : ∑ a : H.ι, (Real.sqrt (p a : ℝ)) ^ 2 = 1 := by
          have : ∑ a : H.ι, (Real.sqrt (p a : ℝ)) ^ 2 = ∑ a : H.ι, (p a : ℝ) :=
            Finset.sum_congr rfl fun a _ => Real.sq_sqrt (prob_nonneg p a)
          rw [this, p.normalized]
        have h4 : ∑ a : H.ι, (Real.sqrt (p a : ℝ) * g a) ^ 2 = probExpect p (fun a => (g a) ^ 2) := by
          unfold probExpect
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_pow, Real.sq_sqrt (prob_nonneg p a)]
        rw [h2, h3, h4, one_mul] at h1
        exact h1
      refine hsq_le.trans (probExpect_mono p fun a => ?_)
      have hsgn_sq : ((σ a).exp_val (signedTripleHerm n i sgn e)) ^ 2 =
          ((σ a).exp_val (majoranaWordHerm n (insert i e))) ^ 2 := by
        simp only [signedTripleHerm, MState.exp_val_smul, mul_pow]
        rcases hsgn e he with h | h <;> simp [h]
      rw [hsgn_sq]
      dsimp [g]; split_ifs
      · exact le_rfl
      · simpa using sq_nonneg ((σ a).exp_val (majoranaWordHerm n (insert i e)))
    calc ∑ e ∈ E, w e * (H.componentZ ρ i (insert i e)) ^ 2
        ≤ ∑ e ∈ E, w e * probExpect p (fun a => ((σ a).exp_val (signedTripleHerm n i sgn e)) ^ 2) :=
          Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hcs e he) (hw e he)
      _ = probExpect p (fun a => ∑ e ∈ E, w e * ((σ a).exp_val (signedTripleHerm n i sgn e)) ^ 2) := by
          simp only [probExpect, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => by ring
      _ ≤ probExpect p (fun _ => 6 * W) := probExpect_mono p fun a => hpart1 (σ a)
      _ = 6 * W := probExpect_const p (6 * W)

end CubicSquareAndTripleLemma

/-! ## Section 3: Adaptive Protocol Combinators, Random Matchings & Two-Copy Full-List Upper Bound (`app_pool.tex:124–171`) -/

section ProtocolCombinatorsAndPairsUB

/-! ### 3.1 Composable Combinators on `AdaptiveBatchProtocol` -/

section ProtocolCombinators

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Sequential composition of adaptive batch protocols. -/
def protocolBind {Out₁ Out₂ : Type} {B : ℕ} :
    AdaptiveBatchProtocol d Out₁ B →
    (Out₁ → AdaptiveBatchProtocol d Out₂ B) →
    AdaptiveBatchProtocol d Out₂ B
  | .halt out, cont => cont out
  | .step k hk m hm Λ next, cont =>
      .step k hk m hm Λ (fun y => protocolBind (next y) cont)

/-- Deterministic post-processing of the classical output of an adaptive protocol. -/
def protocolMap {Out₁ Out₂ : Type} {B : ℕ} (f : Out₁ → Out₂)
    (P : AdaptiveBatchProtocol d Out₁ B) : AdaptiveBatchProtocol d Out₂ B :=
  protocolBind P (fun x => .halt (f x))

/-- Lift a protocol of batch bound `B₁` to any larger batch bound `B₂ ≥ B₁`. -/
def protocolLiftBatch {Out : Type} {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    AdaptiveBatchProtocol d Out B₁ → AdaptiveBatchProtocol d Out B₂
  | .halt out => .halt out
  | .step k hk m hm Λ next =>
      .step k (hk.trans hB) m hm Λ (fun y => protocolLiftBatch hB (next y))

lemma exists_transcript {Out : Type} {B : ℕ} (P : AdaptiveBatchProtocol d Out B) :
    Nonempty (AdaptiveBatchProtocol.Transcript P) := by
  induction P with
  | halt _ => exact ⟨PUnit.unit⟩
  | step _ _ _ hm _ next ih =>
      obtain ⟨t⟩ := ih ⟨0, hm⟩
      exact ⟨⟨⟨0, hm⟩, t⟩⟩

lemma transcriptCopies_bind_le' {Out₁ Out₂ : Type} {B : ℕ}
    (P : AdaptiveBatchProtocol d Out₁ B) (cont : Out₁ → AdaptiveBatchProtocol d Out₂ B)
    {N₁ N₂ : ℕ}
    (hP : ∀ t : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies t ≤ N₁)
    (hC : ∀ x (t : AdaptiveBatchProtocol.Transcript (cont x)),
      AdaptiveBatchProtocol.transcriptCopies t ≤ N₂) :
    ∀ t : AdaptiveBatchProtocol.Transcript (protocolBind P cont),
      AdaptiveBatchProtocol.transcriptCopies t ≤ N₁ + N₂ := by
  induction P generalizing N₁ with
  | halt out =>
      intro t
      exact (hC out t).trans (Nat.le_add_left _ _)
  | step k hk m hm Λ next ih =>
      intro ⟨y, t'⟩
      obtain ⟨t₀⟩ := exists_transcript (next y)
      have hk_le : k ≤ N₁ := by
        have h := hP ⟨y, t₀⟩
        change k + AdaptiveBatchProtocol.transcriptCopies t₀ ≤ N₁ at h
        omega
      have hnext : ∀ t : AdaptiveBatchProtocol.Transcript (next y),
          AdaptiveBatchProtocol.transcriptCopies t ≤ N₁ - k := by
        intro t
        have h := hP ⟨y, t⟩
        change k + AdaptiveBatchProtocol.transcriptCopies t ≤ N₁ at h
        omega
      have hrec := ih y hnext t'
      change k + AdaptiveBatchProtocol.transcriptCopies t' ≤ N₁ + N₂
      omega

lemma log_two_le_seven_tenths : Real.log 2 ≤ 7 / 10 := by
  have h1 : (2 : ℝ) ≤ (101 / 100 : ℝ) ^ 70 := by norm_num
  have h2 : (101 / 100 : ℝ) ^ 70 ≤ Real.exp (7 / 10) := by
    calc (101 / 100 : ℝ) ^ 70 = (1 / 100 + 1 : ℝ) ^ 70 := by norm_num
      _ ≤ (Real.exp (1 / 100)) ^ 70 :=
          pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) 70
      _ = Real.exp (70 * (1 / 100)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (7 / 10) := by norm_num
  calc Real.log 2 ≤ Real.log (Real.exp (7 / 10)) := Real.log_le_log (by norm_num) (h1.trans h2)
    _ = 7 / 10 := Real.log_exp _

lemma probExpect_halt {Out : Type} {B : ℕ} (out : Out)
    (s : AdaptiveBatchProtocol.BatchSupply d B) (f : Out → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw (.halt out) s)
      (fun t => f (AdaptiveBatchProtocol.transcriptOut t)) = f out := by
  change ∑ x : PUnit, (ProbDistribution.constant PUnit.unit x : ℝ) * f out = f out
  simp [ProbDistribution.constant]

lemma probExpect_step {Out : Type} {B : ℕ} (k : ℕ) (hk : k ≤ B) (m : ℕ) (hm : 0 < m)
    (Λ : POVM (Fin m) (Fin k → d)) (next : Fin m → AdaptiveBatchProtocol d Out B)
    (s : AdaptiveBatchProtocol.BatchSupply d B) (f : Out → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw (.step k hk m hm Λ next) s)
      (fun t => f (AdaptiveBatchProtocol.transcriptOut t)) =
      ∑ y : Fin m, (Λ.measure (s k hk) y : ℝ) *
        probExpect (AdaptiveBatchProtocol.transcriptLaw (next y) s)
          (fun t => f (AdaptiveBatchProtocol.transcriptOut t)) := by
  unfold probExpect
  rw [AdaptiveBatchProtocol.sum_transcript_step]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change ((Λ.measure (s k hk) y : ℝ) * (AdaptiveBatchProtocol.transcriptLaw (next y) s t : ℝ)) *
    f (AdaptiveBatchProtocol.transcriptOut t) = _
  ring

lemma transcriptCopies_dite_le {Out : Type} {B : ℕ} {p : Prop} [inst : Decidable p]
    (P₁ : p → AdaptiveBatchProtocol d Out B) (P₂ : ¬ p → AdaptiveBatchProtocol d Out B) {N : ℕ}
    (h1 : ∀ h : p, ∀ t : AdaptiveBatchProtocol.Transcript (P₁ h), AdaptiveBatchProtocol.transcriptCopies t ≤ N)
    (h2 : ∀ h : ¬ p, ∀ t : AdaptiveBatchProtocol.Transcript (P₂ h), AdaptiveBatchProtocol.transcriptCopies t ≤ N)
    (t : AdaptiveBatchProtocol.Transcript (if h : p then P₁ h else P₂ h)) :
    AdaptiveBatchProtocol.transcriptCopies t ≤ N := by
  cases inst with
  | isTrue h => exact h1 h t
  | isFalse h => exact h2 h t

lemma probEvent_dite_pos {Out : Type} {B : ℕ} {p : Prop} [inst : Decidable p]
    (hp : p) (P₁ : p → AdaptiveBatchProtocol d Out B) (P₂ : ¬ p → AdaptiveBatchProtocol d Out B)
    (s : AdaptiveBatchProtocol.BatchSupply d B) (E : Out → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (if h : p then P₁ h else P₂ h) s)
      (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
    probEvent (AdaptiveBatchProtocol.transcriptLaw (P₁ hp) s)
      (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) := by
  cases inst with
  | isTrue h => rfl
  | isFalse h => exact False.elim (h hp)

lemma probExpect_protocolBind {Out₁ Out₂ : Type} {B : ℕ}
    (P : AdaptiveBatchProtocol d Out₁ B) (cont : Out₁ → AdaptiveBatchProtocol d Out₂ B)
    (s : AdaptiveBatchProtocol.BatchSupply d B) (f : Out₂ → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw (protocolBind P cont) s)
      (fun t => f (AdaptiveBatchProtocol.transcriptOut t)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P s) (fun t₁ =>
        probExpect (AdaptiveBatchProtocol.transcriptLaw (cont (AdaptiveBatchProtocol.transcriptOut t₁)) s)
          (fun t₂ => f (AdaptiveBatchProtocol.transcriptOut t₂))) := by
  induction P with
  | halt out =>
      change probExpect (AdaptiveBatchProtocol.transcriptLaw (cont out) s)
        (fun t => f (AdaptiveBatchProtocol.transcriptOut t)) = _
      rw [probExpect_halt (f := fun o => probExpect (AdaptiveBatchProtocol.transcriptLaw (cont o) s)
        (fun t₂ => f (AdaptiveBatchProtocol.transcriptOut t₂)))]
  | step k hk m hm Λ next ih =>
      change probExpect (AdaptiveBatchProtocol.transcriptLaw
          (.step k hk m hm Λ fun y => protocolBind (next y) cont) s)
        (fun t => f (AdaptiveBatchProtocol.transcriptOut t)) = _
      rw [probExpect_step, probExpect_step (f := fun o =>
        probExpect (AdaptiveBatchProtocol.transcriptLaw (cont o) s)
          (fun t₂ => f (AdaptiveBatchProtocol.transcriptOut t₂)))]
      refine Finset.sum_congr rfl fun y _ => by rw [ih y]

lemma probEvent_protocolBind {Out₁ Out₂ : Type} {B : ℕ}
    (P : AdaptiveBatchProtocol d Out₁ B) (cont : Out₁ → AdaptiveBatchProtocol d Out₂ B)
    (s : AdaptiveBatchProtocol.BatchSupply d B)
    (E : Out₂ → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolBind P cont) s)
      (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P s) (fun t₁ =>
        probEvent (AdaptiveBatchProtocol.transcriptLaw (cont (AdaptiveBatchProtocol.transcriptOut t₁)) s)
          (fun t₂ => E (AdaptiveBatchProtocol.transcriptOut t₂))) := by
  rw [probEvent_eq_expect]
  simp_rw [probEvent_eq_expect]
  exact probExpect_protocolBind P cont s (fun x => if E x then (1 : ℝ) else 0)

lemma probEvent_protocolBind_le {Out₁ Out₂ : Type} {B : ℕ}
    (P : AdaptiveBatchProtocol d Out₁ B) (cont : Out₁ → AdaptiveBatchProtocol d Out₂ B)
    (s : AdaptiveBatchProtocol.BatchSupply d B)
    (bad₁ : Out₁ → Prop) [DecidablePred bad₁]
    (bad₂ : Out₂ → Prop) [DecidablePred bad₂]
    {δ₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (h1 : probEvent (AdaptiveBatchProtocol.transcriptLaw P s)
      (fun t₁ => bad₁ (AdaptiveBatchProtocol.transcriptOut t₁)) ≤ δ₁)
    (h2 : ∀ x, ¬ bad₁ x →
      probEvent (AdaptiveBatchProtocol.transcriptLaw (cont x) s)
        (fun t₂ => bad₂ (AdaptiveBatchProtocol.transcriptOut t₂)) ≤ δ₂) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolBind P cont) s)
      (fun t => bad₂ (AdaptiveBatchProtocol.transcriptOut t)) ≤ δ₁ + δ₂ := by
  rw [probEvent_protocolBind]
  calc probExpect (AdaptiveBatchProtocol.transcriptLaw P s) (fun t₁ =>
          probEvent (AdaptiveBatchProtocol.transcriptLaw (cont (AdaptiveBatchProtocol.transcriptOut t₁)) s)
            (fun t₂ => bad₂ (AdaptiveBatchProtocol.transcriptOut t₂)))
      ≤ probExpect (AdaptiveBatchProtocol.transcriptLaw P s) (fun t₁ =>
          (if bad₁ (AdaptiveBatchProtocol.transcriptOut t₁) then (1 : ℝ) else 0) + δ₂) := by
        apply probExpect_mono
        intro t₁
        split_ifs with hb
        · linarith [probEvent_le_one (AdaptiveBatchProtocol.transcriptLaw
            (cont (AdaptiveBatchProtocol.transcriptOut t₁)) s)
            (fun t₂ => bad₂ (AdaptiveBatchProtocol.transcriptOut t₂))]
        · linarith [h2 (AdaptiveBatchProtocol.transcriptOut t₁) hb]
    _ = probEvent (AdaptiveBatchProtocol.transcriptLaw P s)
          (fun t₁ => bad₁ (AdaptiveBatchProtocol.transcriptOut t₁)) + δ₂ := by
        rw [probExpect_add, probExpect_const, ← probEvent_eq_expect]
    _ ≤ δ₁ + δ₂ := by linarith

lemma transcriptCopies_map_le {Out₁ Out₂ : Type} {B : ℕ} (f : Out₁ → Out₂)
    (P : AdaptiveBatchProtocol d Out₁ B) {N : ℕ}
    (hP : ∀ t : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies t ≤ N) :
    ∀ t : AdaptiveBatchProtocol.Transcript (protocolMap f P),
      AdaptiveBatchProtocol.transcriptCopies t ≤ N := by
  unfold protocolMap
  simpa using transcriptCopies_bind_le' P (fun x => .halt (f x)) hP (fun _ _ => le_rfl)

lemma probExpect_protocolMap {Out₁ Out₂ : Type} {B : ℕ} (f : Out₁ → Out₂)
    (P : AdaptiveBatchProtocol d Out₁ B)
    (s : AdaptiveBatchProtocol.BatchSupply d B) (g : Out₂ → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw (protocolMap f P) s)
      (fun t => g (AdaptiveBatchProtocol.transcriptOut t)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P s)
        (fun t => g (f (AdaptiveBatchProtocol.transcriptOut t))) := by
  unfold protocolMap
  rw [probExpect_protocolBind]
  refine congrArg _ (funext fun t₁ => ?_)
  exact probExpect_halt (f (AdaptiveBatchProtocol.transcriptOut t₁)) s g

lemma probEvent_protocolMap {Out₁ Out₂ : Type} {B : ℕ} (f : Out₁ → Out₂)
    (P : AdaptiveBatchProtocol d Out₁ B)
    (s : AdaptiveBatchProtocol.BatchSupply d B)
    (E : Out₂ → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolMap f P) s)
      (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw P s)
        (fun t => E (f (AdaptiveBatchProtocol.transcriptOut t))) := by
  rw [probEvent_eq_expect, probEvent_eq_expect]
  exact probExpect_protocolMap f P s (fun x => if E x then (1 : ℝ) else 0)

lemma transcriptCopies_liftBatch_le {Out : Type} {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    (P : AdaptiveBatchProtocol d Out B₁) {N : ℕ}
    (hP : ∀ t : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies t ≤ N) :
    ∀ t : AdaptiveBatchProtocol.Transcript (protocolLiftBatch hB P),
      AdaptiveBatchProtocol.transcriptCopies t ≤ N := by
  induction P generalizing N with
  | halt out => intro t; exact hP PUnit.unit
  | step k hk m hm Λ next ih =>
      intro ⟨y, t'⟩
      obtain ⟨t₀⟩ := exists_transcript (next y)
      have hk_le : k ≤ N := by
        have h := hP ⟨y, t₀⟩; change k + AdaptiveBatchProtocol.transcriptCopies t₀ ≤ N at h; omega
      have hnext : ∀ t, AdaptiveBatchProtocol.transcriptCopies (P := next y) t ≤ N - k := by
        intro t; have h := hP ⟨y, t⟩; change k + AdaptiveBatchProtocol.transcriptCopies t ≤ N at h; omega
      have hrec := ih y hnext t'
      change k + AdaptiveBatchProtocol.transcriptCopies t' ≤ N
      omega

lemma probExpect_protocolLiftBatch {Out : Type} {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    (P : AdaptiveBatchProtocol d Out B₁) (ρ : MState d) (f : Out → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw (protocolLiftBatch hB P)
      (AdaptiveBatchProtocol.iidSupply ρ)) (fun t => f (AdaptiveBatchProtocol.transcriptOut t)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => f (AdaptiveBatchProtocol.transcriptOut t)) := by
  induction P with
  | halt out =>
      change probExpect (AdaptiveBatchProtocol.transcriptLaw (.halt out)
          (AdaptiveBatchProtocol.iidSupply ρ)) (fun t => f (AdaptiveBatchProtocol.transcriptOut t)) = _
      rw [probExpect_halt, probExpect_halt]
  | step k hk m hm Λ next ih =>
      change probExpect (AdaptiveBatchProtocol.transcriptLaw
          (.step k (hk.trans hB) m hm Λ fun y => protocolLiftBatch hB (next y))
          (AdaptiveBatchProtocol.iidSupply ρ)) (fun t => f (AdaptiveBatchProtocol.transcriptOut t)) = _
      rw [probExpect_step, probExpect_step]
      refine Finset.sum_congr rfl fun y _ => by
        change ((Λ.measure (ρ ⊗ᴹ^ k) y : ℝ) * _) = ((Λ.measure (ρ ⊗ᴹ^ k) y : ℝ) * _)
        rw [ih y]

lemma probEvent_protocolLiftBatch {Out : Type} {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    (P : AdaptiveBatchProtocol d Out B₁) (ρ : MState d)
    (E : Out → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolLiftBatch hB P)
      (AdaptiveBatchProtocol.iidSupply ρ)) (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) := by
  rw [probEvent_eq_expect, probEvent_eq_expect]
  exact probExpect_protocolLiftBatch hB P ρ (fun x => if E x then (1 : ℝ) else 0)

/-- Non-adaptive sequence of `T` measurements `Λ_0, ..., Λ_{T-1}` of batch size `k ≤ B`. -/
def protocolSeqSteps {B : ℕ} (k : ℕ) (hk : k ≤ B) :
    {T : ℕ} → (m : Fin T → ℕ) → (hm : ∀ t, 0 < m t) →
    (Λ : ∀ t, POVM (Fin (m t)) (Fin k → d)) →
    AdaptiveBatchProtocol d (∀ t : Fin T, Fin (m t)) B
  | 0, _, _, _ => .halt (fun t => t.elim0)
  | _ + 1, m, hm, Λ =>
      .step k hk (m 0) (hm 0) (Λ 0) fun y =>
        protocolMap (fun rest => Fin.cons (α := fun t => Fin (m t)) y rest)
          (protocolSeqSteps k hk (fun t => m t.succ) (fun t => hm t.succ) (fun t => Λ t.succ))

lemma transcriptCopies_seqSteps_le {B : ℕ} (k : ℕ) (hk : k ≤ B) :
    ∀ {T : ℕ} (m : Fin T → ℕ) (hm : ∀ t, 0 < m t) (Λ : ∀ t, POVM (Fin (m t)) (Fin k → d))
      (t : AdaptiveBatchProtocol.Transcript (protocolSeqSteps k hk m hm Λ)),
      AdaptiveBatchProtocol.transcriptCopies t ≤ T * k
  | 0, m, _, _, t => by
      change AdaptiveBatchProtocol.transcriptCopies (P := .halt (fun t : Fin 0 => (t.elim0 : Fin (m t)))) t ≤ 0 * k
      simp [AdaptiveBatchProtocol.transcriptCopies]
  | T + 1, m, hm, Λ, t => by
      change AdaptiveBatchProtocol.Transcript (.step k hk (m 0) (hm 0) (Λ 0) fun y =>
        protocolMap (fun rest => Fin.cons (α := fun t => Fin (m t)) y rest)
          (protocolSeqSteps k hk (fun t => m t.succ) (fun t => hm t.succ) (fun t => Λ t.succ))) at t
      rcases t with ⟨y, t'⟩
      have ih := transcriptCopies_map_le (fun rest => Fin.cons (α := fun t => Fin (m t)) y rest)
        (protocolSeqSteps k hk (fun t => m t.succ) (fun t => hm t.succ) (fun t => Λ t.succ))
        (transcriptCopies_seqSteps_le k hk (fun t => m t.succ) (fun t => hm t.succ)
          (fun t => Λ t.succ)) t'
      change k + AdaptiveBatchProtocol.transcriptCopies t' ≤ (T + 1) * k
      have : (T + 1) * k = k + T * k := by ring
      omega

lemma probExpect_protocolSeqSteps {B : ℕ} (k : ℕ) (hk : k ≤ B)
    (s : AdaptiveBatchProtocol.BatchSupply d B) :
    ∀ {T : ℕ} (m : Fin T → ℕ) (hm : ∀ t, 0 < m t)
      (Λ : ∀ t, POVM (Fin (m t)) (Fin k → d))
      (f : (∀ t : Fin T, Fin (m t)) → ℝ),
      probExpect (AdaptiveBatchProtocol.transcriptLaw (protocolSeqSteps k hk m hm Λ) s)
        (fun t => f (AdaptiveBatchProtocol.transcriptOut t)) =
        probExpect (probProdPi (fun t : Fin T => (Λ t).measure (s k hk))) f
  | 0, m, _, Λ, f => by
      change probExpect (AdaptiveBatchProtocol.transcriptLaw
          (.halt (fun t : Fin 0 => (t.elim0 : Fin (m t)))) s)
        (fun t => f (AdaptiveBatchProtocol.transcriptOut t)) = _
      rw [probExpect_halt]
      have huniq : ∀ x : ∀ t : Fin 0, Fin (m t), x = (fun t => t.elim0) := fun x => funext fun t => t.elim0
      unfold probExpect
      rw [Fintype.sum_unique]
      simp [probProdPi_apply, huniq default]
  | T + 1, m, hm, Λ, f => by
      change probExpect (AdaptiveBatchProtocol.transcriptLaw
          (.step k hk (m 0) (hm 0) (Λ 0) fun y =>
            protocolMap (fun rest => Fin.cons (α := fun t => Fin (m t)) y rest)
              (protocolSeqSteps k hk (fun t => m t.succ) (fun t => hm t.succ) (fun t => Λ t.succ))) s)
        (fun t => f (AdaptiveBatchProtocol.transcriptOut t)) = _
      rw [probExpect_step]
      let e : Fin (m 0) × (∀ t : Fin T, Fin (m t.succ)) ≃ (∀ t : Fin (T + 1), Fin (m t)) :=
        { toFun := fun p => Fin.cons (α := fun t => Fin (m t)) p.1 p.2
          invFun := fun x => (x 0, fun t => x t.succ)
          left_inv := fun ⟨a, r⟩ => by ext <;> simp
          right_inv := fun x => by funext t; refine Fin.cases ?_ ?_ t <;> simp }
      unfold probExpect
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      change ((Λ 0).measure (s k hk) y : ℝ) *
          probExpect (AdaptiveBatchProtocol.transcriptLaw
            (protocolMap (fun rest => Fin.cons (α := fun t => Fin (m t)) y rest)
              (protocolSeqSteps k hk (fun t => m t.succ) (fun t => hm t.succ) (fun t => Λ t.succ))) s)
            (fun t => f (AdaptiveBatchProtocol.transcriptOut t)) = _
      rw [probExpect_protocolMap, probExpect_protocolSeqSteps k hk s
        (fun t => m t.succ) (fun t => hm t.succ) (fun t => Λ t.succ)
        (fun rest => f (Fin.cons (α := fun t => Fin (m t)) y rest))]
      unfold probExpect
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rest _ => ?_
      simp only [e, Equiv.coe_fn_mk, probProdPi_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring

lemma probEvent_protocolSeqSteps {B : ℕ} (k : ℕ) (hk : k ≤ B)
    (s : AdaptiveBatchProtocol.BatchSupply d B) {T : ℕ}
    (m : Fin T → ℕ) (hm : ∀ t, 0 < m t) (Λ : ∀ t, POVM (Fin (m t)) (Fin k → d))
    (E : (∀ t : Fin T, Fin (m t)) → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolSeqSteps k hk m hm Λ) s)
      (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
      probEvent (probProdPi (fun t : Fin T => (Λ t).measure (s k hk))) E := by
  rw [probEvent_eq_expect, probEvent_eq_expect]
  exact probExpect_protocolSeqSteps k hk s m hm Λ (fun x => if E x then (1 : ℝ) else 0)

/-- Sequential execution of `r` independent protocols indexed by `Fin r`. -/
def protocolSeqFin {Out : Type} {B : ℕ} :
    {r : ℕ} → (Fin r → AdaptiveBatchProtocol d Out B) →
    AdaptiveBatchProtocol d (Fin r → Out) B
  | 0, _ => .halt Fin.elim0
  | _ + 1, P =>
      protocolBind (P 0) fun x₀ =>
        protocolMap (Fin.cons (α := fun _ => Out) x₀) (protocolSeqFin (fun i => P i.succ))

lemma transcriptCopies_seqFin_le {Out : Type} {B : ℕ} :
    ∀ {r : ℕ} (P : Fin r → AdaptiveBatchProtocol d Out B) (cap : Fin r → ℕ),
      (∀ i t, AdaptiveBatchProtocol.transcriptCopies (P := P i) t ≤ cap i) →
      ∀ t : AdaptiveBatchProtocol.Transcript (protocolSeqFin P),
        AdaptiveBatchProtocol.transcriptCopies t ≤ ∑ i : Fin r, cap i
  | 0, _, _, _, t => by
      change AdaptiveBatchProtocol.transcriptCopies (P := .halt Fin.elim0) t ≤ _
      simp [AdaptiveBatchProtocol.transcriptCopies]
  | r + 1, P, cap, hcap, t => by
      change AdaptiveBatchProtocol.Transcript
        (protocolBind (P 0) fun x₀ => protocolMap (Fin.cons (α := fun _ => Out) x₀)
          (protocolSeqFin fun i => P i.succ)) at t
      change AdaptiveBatchProtocol.transcriptCopies
        (P := protocolBind (P 0) fun x₀ => protocolMap (Fin.cons (α := fun _ => Out) x₀)
          (protocolSeqFin fun i => P i.succ)) t ≤ _
      rw [Fin.sum_univ_succ]
      exact transcriptCopies_bind_le' (P 0)
        (fun x₀ => protocolMap (Fin.cons (α := fun _ => Out) x₀) (protocolSeqFin (fun i => P i.succ)))
        (hcap 0)
        (fun x₀ => transcriptCopies_map_le (Fin.cons (α := fun _ => Out) x₀) (protocolSeqFin (fun i => P i.succ))
          (transcriptCopies_seqFin_le (fun i => P i.succ) (fun i => cap i.succ)
            (fun i => hcap i.succ))) t

lemma probExpect_seqFin_prod {Out : Type} {B : ℕ}
    (s : AdaptiveBatchProtocol.BatchSupply d B) :
    ∀ {r : ℕ} (P : Fin r → AdaptiveBatchProtocol d Out B) (f : Fin r → Out → ℝ),
      probExpect (AdaptiveBatchProtocol.transcriptLaw (protocolSeqFin P) s)
        (fun t => ∏ i : Fin r, f i ((AdaptiveBatchProtocol.transcriptOut t) i)) =
        ∏ i : Fin r, probExpect (AdaptiveBatchProtocol.transcriptLaw (P i) s)
          (fun t => f i (AdaptiveBatchProtocol.transcriptOut t))
  | 0, _, f => by
      change probExpect (AdaptiveBatchProtocol.transcriptLaw (.halt Fin.elim0) s)
        (fun t => (fun x : Fin 0 → Out => ∏ i : Fin 0, f i (x i)) (AdaptiveBatchProtocol.transcriptOut t)) = _
      exact (probExpect_halt Fin.elim0 s (fun x : Fin 0 → Out => ∏ i : Fin 0, f i (x i))).trans (by simp)
  | r + 1, P, f => by
      change probExpect (AdaptiveBatchProtocol.transcriptLaw
          (protocolBind (P 0) fun x₀ => protocolMap (Fin.cons (α := fun _ => Out) x₀)
            (protocolSeqFin fun i => P i.succ)) s)
        (fun t => (fun x : Fin (r + 1) → Out => ∏ i : Fin (r + 1), f i (x i))
          (AdaptiveBatchProtocol.transcriptOut t)) = _
      rw [probExpect_protocolBind (P 0)
        (fun x₀ => protocolMap (Fin.cons (α := fun _ => Out) x₀) (protocolSeqFin fun i => P i.succ))
        s (fun x : Fin (r + 1) → Out => ∏ i : Fin (r + 1), f i (x i))]
      have hinner : ∀ t₁ : AdaptiveBatchProtocol.Transcript (P 0),
          probExpect (AdaptiveBatchProtocol.transcriptLaw
            (protocolMap (Fin.cons (α := fun _ => Out) (AdaptiveBatchProtocol.transcriptOut t₁))
              (protocolSeqFin (fun i => P i.succ))) s)
            (fun t₂ => (fun x : Fin (r + 1) → Out => ∏ i : Fin (r + 1), f i (x i))
              (AdaptiveBatchProtocol.transcriptOut t₂)) =
          f 0 (AdaptiveBatchProtocol.transcriptOut t₁) *
            ∏ i : Fin r, probExpect (AdaptiveBatchProtocol.transcriptLaw (P i.succ) s)
              (fun t => f i.succ (AdaptiveBatchProtocol.transcriptOut t)) := by
        intro t₁
        rw [probExpect_protocolMap (g := fun x : Fin (r + 1) → Out => ∏ i : Fin (r + 1), f i (x i))]
        simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [probExpect_smul, probExpect_seqFin_prod s (fun i => P i.succ) (fun i => f i.succ)]
      simp_rw [hinner]
      rw [Fin.prod_univ_succ]
      simp only [probExpect]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]

lemma probExpect_seqFin_coord {Out : Type} {B : ℕ}
    (s : AdaptiveBatchProtocol.BatchSupply d B) {r : ℕ}
    (P : Fin r → AdaptiveBatchProtocol d Out B) (i₀ : Fin r) (g : Out → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw (protocolSeqFin P) s)
      (fun t => g ((AdaptiveBatchProtocol.transcriptOut t) i₀)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw (P i₀) s)
        (fun t => g (AdaptiveBatchProtocol.transcriptOut t)) := by
  have h := probExpect_seqFin_prod s P (fun i x => if i = i₀ then g x else 1)
  have hlhs : (fun t : AdaptiveBatchProtocol.Transcript (protocolSeqFin P) =>
      ∏ i : Fin r, (if i = i₀ then g ((AdaptiveBatchProtocol.transcriptOut t) i) else 1)) =
      (fun t => g ((AdaptiveBatchProtocol.transcriptOut t) i₀)) := by
    funext t
    rw [Finset.prod_eq_single i₀]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  have hrhs : (∏ i : Fin r, probExpect (AdaptiveBatchProtocol.transcriptLaw (P i) s)
      (fun t => if i = i₀ then g (AdaptiveBatchProtocol.transcriptOut t) else 1)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw (P i₀) s)
        (fun t => g (AdaptiveBatchProtocol.transcriptOut t)) := by
    rw [Finset.prod_eq_single i₀]
    · simp
    · intro i _ hi; simp [hi, probExpect_const]
    · simp
  rw [hlhs, hrhs] at h
  exact h

lemma probEvent_seqFin_coord {Out : Type} {B : ℕ}
    (s : AdaptiveBatchProtocol.BatchSupply d B) {r : ℕ}
    (P : Fin r → AdaptiveBatchProtocol d Out B) (i₀ : Fin r)
    (E : Out → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolSeqFin P) s)
      (fun t => E ((AdaptiveBatchProtocol.transcriptOut t) i₀)) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw (P i₀) s)
        (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) := by
  rw [probEvent_eq_expect, probEvent_eq_expect]
  exact probExpect_seqFin_coord s P i₀ (fun x => if E x then (1 : ℝ) else 0)

lemma probEvent_seqFin_union_le {Out : Type} {B : ℕ}
    (s : AdaptiveBatchProtocol.BatchSupply d B) {r : ℕ}
    (P : Fin r → AdaptiveBatchProtocol d Out B)
    (E : Fin r → Out → Prop) [∀ i, DecidablePred (E i)] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolSeqFin P) s)
      (fun t => ∃ i : Fin r, E i ((AdaptiveBatchProtocol.transcriptOut t) i)) ≤
      ∑ i : Fin r, probEvent (AdaptiveBatchProtocol.transcriptLaw (P i) s)
        (fun t => E i (AdaptiveBatchProtocol.transcriptOut t)) := by
  classical
  have h1 := probEvent_biUnion_le (AdaptiveBatchProtocol.transcriptLaw (protocolSeqFin P) s)
    (Finset.univ : Finset (Fin r)) (fun i t => E i ((AdaptiveBatchProtocol.transcriptOut t) i))
  have h2 : probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolSeqFin P) s)
      (fun t => ∃ i : Fin r, E i ((AdaptiveBatchProtocol.transcriptOut t) i)) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolSeqFin P) s)
        (fun t => ∃ i ∈ (Finset.univ : Finset (Fin r)), E i ((AdaptiveBatchProtocol.transcriptOut t) i)) := by
    congr 1; funext t; simp
  rw [h2]
  refine h1.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  exact probEvent_seqFin_coord s P i (E i)

lemma expectedCopies_le_of_transcriptCopies_le {Out : Type} {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (ρ : MState d) {N : ℕ}
    (hcap : ∀ t : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies t ≤ N) :
    AdaptiveBatchProtocol.expectedCopies P ρ ≤ (N : ℝ) := by
  unfold AdaptiveBatchProtocol.expectedCopies AdaptiveBatchProtocol.expectedCopiesSupply
  calc probExpect (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => (AdaptiveBatchProtocol.transcriptCopies t : ℝ))
      ≤ probExpect (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun _ => (N : ℝ)) := probExpect_mono _ fun t => by exact_mod_cast hcap t
    _ = (N : ℝ) := probExpect_const _ _

/-- Subset-average Hoeffding bound on `probProdPi`: averaging `[-1, 1]` variables over a nonempty
    subset `S ⊆ Fin T` concentrates with exponent `-(S.card) * τ^2 / 2`. -/
theorem hoeffding_subset_avg {T : ℕ} {α : Fin T → Type*} [∀ t, Fintype (α t)]
    (p : ∀ t, ProbDistribution (α t)) (f : ∀ t, α t → ℝ)
    (S : Finset (Fin T)) (hS : 0 < S.card)
    (hbound : ∀ t ∈ S, ∀ y, -1 ≤ f t y ∧ f t y ≤ 1)
    {μ τ : ℝ} (hmean : ∀ t ∈ S, probExpect (p t) (f t) = μ) (hτ : 0 ≤ τ) :
    probEvent (probProdPi p)
      (fun x => τ ≤ |(S.card : ℝ)⁻¹ * (∑ t ∈ S, f t (x t)) - μ|) ≤
      2 * Real.exp (-(S.card : ℝ) * τ ^ 2 / 2) := by
  let g : ∀ t : Fin T, α t → ℝ := fun t y => if t ∈ S then f t y else 0
  let a : Fin T → ℝ := fun t => if t ∈ S then -1 else 0
  let b : Fin T → ℝ := fun t => if t ∈ S then 1 else 0
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS
  have hV : ∑ t : Fin T, (b t - a t) ^ 2 = 4 * (S.card : ℝ) := by
    have hpt : ∀ t : Fin T, (b t - a t) ^ 2 = if t ∈ S then (4 : ℝ) else 0 := by
      intro t; dsimp [a, b]; split_ifs <;> norm_num
    simp_rw [hpt, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun t : Fin T => t ∈ S) = S := by ext t; simp
    rw [hf, Finset.sum_const, nsmul_eq_mul]; ring
  have hVpos : 0 < ∑ t : Fin T, (b t - a t) ^ 2 := by rw [hV]; positivity
  have hgbound : ∀ t y, a t ≤ g t y ∧ g t y ≤ b t := by
    intro t y; dsimp [g, a, b]; split_ifs with ht
    · exact hbound t ht y
    · exact ⟨le_rfl, le_rfl⟩
  have hrew : probEvent (probProdPi p)
      (fun x => τ ≤ |(S.card : ℝ)⁻¹ * (∑ t ∈ S, f t (x t)) - μ|) =
      probEvent (probProdPi p)
        (fun x => (S.card : ℝ) * τ ≤ |∑ t : Fin T, (g t (x t) - probExpect (p t) (g t))|) := by
    congr 1; funext x
    have hsum_g : ∑ t : Fin T, (g t (x t) - probExpect (p t) (g t)) =
        ∑ t ∈ S, f t (x t) - (S.card : ℝ) * μ := by
      have hterm : ∀ t : Fin T, g t (x t) - probExpect (p t) (g t) =
          if t ∈ S then f t (x t) - μ else 0 := by
        intro t; dsimp [g]; split_ifs with ht
        · rw [hmean t ht]
        · rw [probExpect_const]; ring
      simp_rw [hterm, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun t : Fin T => t ∈ S) = S := by ext t; simp
      rw [hf, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_g]
    have hmul : (S.card : ℝ)⁻¹ * ∑ t ∈ S, f t (x t) - μ =
        (S.card : ℝ)⁻¹ * (∑ t ∈ S, f t (x t) - (S.card : ℝ) * μ) := by
      field_simp [hSpos.ne']
    rw [hmul, abs_mul, abs_of_pos (inv_pos.mpr hSpos), inv_mul_eq_div, le_div_iff₀' hSpos]
  rw [hrew]
  calc probEvent (probProdPi p)
        (fun x => (S.card : ℝ) * τ ≤ |∑ t : Fin T, (g t (x t) - probExpect (p t) (g t))|)
      ≤ 2 * Real.exp (-2 * ((S.card : ℝ) * τ) ^ 2 / ∑ t : Fin T, (b t - a t) ^ 2) :=
        hoeffding_finset_two_sided p g a b hgbound (mul_nonneg hSpos.le hτ) hVpos
    _ = 2 * Real.exp (-(S.card : ℝ) * τ ^ 2 / 2) := by
        rw [hV]; congr 2; field_simp [hSpos.ne']; ring

/-! ### 3.2 Randomized Single-Copy and Two-Copy POVMs -/

/-- Pullback of a Hermitian matrix along an index equivalence `e : d' ≃ d`. -/
def reindexHerm {d' : Type} [Fintype d'] [DecidableEq d'] (e : d' ≃ d)
    (A : HermitianMat d ℂ) : HermitianMat d' ℂ :=
  ⟨A.mat.submatrix e e, by
    ext i j
    have h := congrFun₂ A.H.eq (e i) (e j)
    simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using h⟩

omit [Fintype d] [DecidableEq d] in
lemma reindexHerm_nonneg {d' : Type} [Fintype d'] [DecidableEq d'] (e : d' ≃ d)
    {A : HermitianMat d ℂ} (hA : 0 ≤ A) :
    0 ≤ reindexHerm e A := by
  rw [HermitianMat.zero_le_iff] at hA ⊢
  exact hA.submatrix e

omit [DecidableEq d] in
lemma trace_mul_reindex {d' : Type} [Fintype d'] [DecidableEq d'] (e : d' ≃ d)
    (M : Matrix d' d' ℂ) (N : Matrix d d ℂ)
    (hM : ∀ i j, M i j = (M.submatrix e.symm e.symm) (e i) (e j)) :
    (M * N.submatrix e e).trace = (M.submatrix e.symm e.symm * N).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hM (e.symm a) (e.symm b)]
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]

/-- Helper: conjugate a PSD Hermitian matrix `A` by `Uᴴ * A * U`. -/
def uConjHerm {d' : Type} [Fintype d'] [DecidableEq d']
    (U : Matrix d' d' ℂ) (A : HermitianMat d' ℂ) (hA : 0 ≤ A) : HermitianMat d' ℂ :=
  ⟨Uᴴ * A.mat * U, ((HermitianMat.zero_le_iff.mp hA).conjTranspose_mul_mul_same U).isHermitian⟩

lemma uConjHerm_mat {d' : Type} [Fintype d'] [DecidableEq d']
    (U : Matrix d' d' ℂ) (A : HermitianMat d' ℂ) (hA : 0 ≤ A) :
    (uConjHerm U A hA).mat = Uᴴ * A.mat * U := rfl

lemma uConjHerm_nonneg {d' : Type} [Fintype d'] [DecidableEq d']
    (U : Matrix d' d' ℂ) (A : HermitianMat d' ℂ) (hA : 0 ≤ A) :
    0 ≤ uConjHerm U A hA :=
  HermitianMat.zero_le_iff.mpr ((HermitianMat.zero_le_iff.mp hA).conjTranspose_mul_mul_same U)

/-- Single-copy equivalence `(Fin 1 → d) ≃ d`. -/
def equivFin1 (d : Type) : (Fin 1 → d) ≃ d :=
  Equiv.funUnique (Fin 1) d

/-- Two-copy equivalence `(Fin 2 → d) ≃ d × d`. -/
def equivFin2 (d : Type) : (Fin 2 → d) ≃ d × d where
  toFun := fun f => (f 0, f 1)
  invFun := fun p i => if i = 0 then p.1 else p.2
  left_inv := fun f => by funext i; fin_cases i <;> simp
  right_inv := fun ⟨a, b⟩ => by simp

/-- Genuine 1-copy POVM implementing classical choice `a ~ p`, unitary `U a`, and measurement `Λ a`. -/
def randomizedSinglePOVM {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
    (p : ProbDistribution A) (U : A → Matrix.unitaryGroup d ℂ) (Λ : A → POVM Y d) :
    POVM (Fin (Fintype.card (A × Y))) (Fin 1 → d) :=
  let eAY : Fin (Fintype.card (A × Y)) ≃ A × Y := (Fintype.equivFin (A × Y)).symm
  { mats := fun idx =>
      let a := (eAY idx).1
      let y := (eAY idx).2
      (p a : ℝ) • reindexHerm (equivFin1 d) (uConjHerm (U a : Matrix d d ℂ) ((Λ a).mats y) ((Λ a).nonneg y))
    nonneg := fun idx =>
      smul_nonneg (prob_nonneg p (eAY idx).1)
        (reindexHerm_nonneg (equivFin1 d) (uConjHerm_nonneg _ _ _))
    normalized := by
      ext f g
      let fmat : Fin (Fintype.card (A × Y)) → HermitianMat (Fin 1 → d) ℂ :=
        fun idx => (p (eAY idx).1 : ℝ) • reindexHerm (equivFin1 d)
          (uConjHerm (U (eAY idx).1 : Matrix d d ℂ) ((Λ (eAY idx).1).mats (eAY idx).2)
            ((Λ (eAY idx).1).nonneg (eAY idx).2))
      have hmat : (∑ idx, fmat idx).mat f g = ∑ idx, (fmat idx).mat f g := by
        rw [HermitianMat.mat_finset_sum fmat Finset.univ, Matrix.sum_apply]
      change (∑ idx : Fin (Fintype.card (A × Y)), fmat idx).mat f g =
        (1 : Matrix (Fin 1 → d) (Fin 1 → d) ℂ) f g
      rw [hmat]
      have hterm : ∀ idx : Fin (Fintype.card (A × Y)), (fmat idx).mat f g =
          ((p (eAY idx).1 : ℝ) : ℂ) * (((U (eAY idx).1 : Matrix d d ℂ)ᴴ *
            ((Λ (eAY idx).1).mats (eAY idx).2).mat * (U (eAY idx).1 : Matrix d d ℂ)) (f 0) (g 0)) := by
        intro idx
        dsimp only [fmat]
        rw [HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul]
        rfl
      simp_rw [hterm]
      rw [Equiv.sum_comp eAY (fun ay : A × Y =>
        ((p ay.1 : ℝ) : ℂ) * (((U ay.1 : Matrix d d ℂ)ᴴ * ((Λ ay.1).mats ay.2).mat *
          (U ay.1 : Matrix d d ℂ)) (f 0) (g 0))), Fintype.sum_prod_type]
      have hinner : ∀ a : A,
          ∑ y : Y, ((p a : ℝ) : ℂ) * (((U a : Matrix d d ℂ)ᴴ * ((Λ a).mats y).mat *
            (U a : Matrix d d ℂ)) (f 0) (g 0)) =
          ((p a : ℝ) : ℂ) * (1 : Matrix d d ℂ) (f 0) (g 0) := by
        intro a
        rw [← Finset.mul_sum]
        congr 1
        have hsum_mat : ∑ y : Y, ((U a : Matrix d d ℂ)ᴴ * ((Λ a).mats y).mat * (U a : Matrix d d ℂ)) =
            (1 : Matrix d d ℂ) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← HermitianMat.mat_finset_sum,
            (Λ a).normalized, HermitianMat.mat_one, Matrix.mul_one]
          exact (Matrix.mem_unitaryGroup_iff').mp (U a).2
        have hfg := congrFun₂ hsum_mat (f 0) (g 0)
        simpa [Matrix.sum_apply] using hfg
      simp_rw [hinner, ← Finset.sum_mul, ← Complex.ofReal_sum, p.normalized, Complex.ofReal_one, one_mul]
      by_cases hfg : f = g
      · subst hfg; simp
      · have h0 : f 0 ≠ g 0 := fun h => hfg (funext fun i => by fin_cases i; exact h)
        simp [hfg, h0] }

lemma randomizedSinglePOVM_measure_eq {A Y : Type} [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y]
    (p : ProbDistribution A) (U : A → Matrix.unitaryGroup d ℂ) (Λ : A → POVM Y d)
    (ρ : MState d) (idx : Fin (Fintype.card (A × Y))) :
    let eAY : Fin (Fintype.card (A × Y)) ≃ A × Y := (Fintype.equivFin (A × Y)).symm
    ((randomizedSinglePOVM p U Λ).measure (ρ ⊗ᴹ^ 1) idx : ℝ) =
      (probBind p (fun a => (Λ a).measure (ρ.uConj (U a))) (eAY idx) : ℝ) := by
  intro eAY
  set a := (eAY idx).1
  set y := (eAY idx).2
  set Umat : Matrix d d ℂ := (U a : Matrix d d ℂ)
  change ⟪(randomizedSinglePOVM p U Λ).mats idx, (ρ ⊗ᴹ^ 1).M⟫ =
    (p a : ℝ) * ⟪(Λ a).mats y, (ρ.uConj (U a)).M⟫
  rw [real_inner_comm (ρ ⊗ᴹ^ 1).M ((randomizedSinglePOVM p U Λ).mats idx),
    real_inner_comm (ρ.uConj (U a)).M ((Λ a).mats y)]
  change RCLike.re (((ρ ⊗ᴹ^ 1).m * ((p a : ℝ) •
      (Umatᴴ * ((Λ a).mats y).mat * Umat).submatrix (equivFin1 d) (equivFin1 d))).trace) =
    (p a : ℝ) * RCLike.re (((Umat * ρ.m * Umatᴴ) * ((Λ a).mats y).mat).trace)
  have h1 : (ρ ⊗ᴹ^ 1).m = ρ.m.submatrix (equivFin1 d) (equivFin1 d) := by
    ext f g
    simp [MState.npow, MState.piProd, Matrix.piProd, equivFin1]
    rfl
  have htr : ((ρ ⊗ᴹ^ 1).m * (Umatᴴ * ((Λ a).mats y).mat * Umat).submatrix (equivFin1 d) (equivFin1 d)).trace =
      ((Umat * ρ.m * Umatᴴ) * ((Λ a).mats y).mat).trace := by
    rw [h1]
    have hsub := trace_mul_reindex (equivFin1 d)
      (ρ.m.submatrix (equivFin1 d) (equivFin1 d)) (Umatᴴ * ((Λ a).mats y).mat * Umat)
      (fun i j => by simp)
    have hsimp : (ρ.m.submatrix (equivFin1 d) (equivFin1 d)).submatrix (equivFin1 d).symm (equivFin1 d).symm = ρ.m := by
      ext i j; simp
    rw [hsub, hsimp]
    calc (ρ.m * (Umatᴴ * ((Λ a).mats y).mat * Umat)).trace
        = ((ρ.m * (Umatᴴ * ((Λ a).mats y).mat)) * Umat).trace := by simp only [Matrix.mul_assoc]
      _ = (Umat * (ρ.m * (Umatᴴ * ((Λ a).mats y).mat))).trace := Matrix.trace_mul_comm _ _
      _ = ((Umat * ρ.m * Umatᴴ) * ((Λ a).mats y).mat).trace := by simp only [Matrix.mul_assoc]
  rw [Matrix.mul_smul, Matrix.trace_smul, htr]
  simp [Complex.real_smul]

/-- Genuine 2-copy POVM implementing independent classical choices `(a, b) ~ p × p`,
    product unitaries `U a ⊗ U b`, and joint 2-copy measurement `Λ` on `d × d`. -/
def randomizedPairPOVM {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
    (p : ProbDistribution A) (U : A → Matrix.unitaryGroup d ℂ) (Λ : POVM Y (d × d)) :
    POVM (Fin (Fintype.card ((A × A) × Y))) (Fin 2 → d) :=
  let eAAY : Fin (Fintype.card ((A × A) × Y)) ≃ (A × A) × Y :=
    (Fintype.equivFin ((A × A) × Y)).symm
  { mats := fun idx =>
      let a := (eAAY idx).1.1
      let b := (eAAY idx).1.2
      let y := (eAAY idx).2
      let Uab : Matrix (d × d) (d × d) ℂ := (U a : Matrix d d ℂ) ⊗ₖ (U b : Matrix d d ℂ)
      ((p a : ℝ) * (p b : ℝ)) • reindexHerm (equivFin2 d) (uConjHerm Uab (Λ.mats y) (Λ.nonneg y))
    nonneg := fun idx =>
      smul_nonneg (mul_nonneg (prob_nonneg p (eAAY idx).1.1) (prob_nonneg p (eAAY idx).1.2))
        (reindexHerm_nonneg (equivFin2 d) (uConjHerm_nonneg _ _ _))
    normalized := by
      ext f g
      let fmat : Fin (Fintype.card ((A × A) × Y)) → HermitianMat (Fin 2 → d) ℂ :=
        fun idx =>
          let a := (eAAY idx).1.1
          let b := (eAAY idx).1.2
          let y := (eAAY idx).2
          let Uab : Matrix (d × d) (d × d) ℂ := (U a : Matrix d d ℂ) ⊗ₖ (U b : Matrix d d ℂ)
          ((p a : ℝ) * (p b : ℝ)) • reindexHerm (equivFin2 d) (uConjHerm Uab (Λ.mats y) (Λ.nonneg y))
      have hmat : (∑ idx, fmat idx).mat f g = ∑ idx, (fmat idx).mat f g := by
        rw [HermitianMat.mat_finset_sum fmat Finset.univ, Matrix.sum_apply]
      change (∑ idx : Fin (Fintype.card ((A × A) × Y)), fmat idx).mat f g =
        (1 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) f g
      rw [hmat]
      have hterm : ∀ idx : Fin (Fintype.card ((A × A) × Y)), (fmat idx).mat f g =
          (((p (eAAY idx).1.1 : ℝ) * (p (eAAY idx).1.2 : ℝ) : ℝ) : ℂ) *
            ((((U (eAAY idx).1.1 : Matrix d d ℂ) ⊗ₖ (U (eAAY idx).1.2 : Matrix d d ℂ))ᴴ *
              (Λ.mats (eAAY idx).2).mat *
              ((U (eAAY idx).1.1 : Matrix d d ℂ) ⊗ₖ (U (eAAY idx).1.2 : Matrix d d ℂ)))
              (f 0, f 1) (g 0, g 1)) := by
        intro idx
        dsimp only [fmat]
        rw [HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul]
        rfl
      simp_rw [hterm]
      rw [Equiv.sum_comp eAAY (fun aby : (A × A) × Y =>
        (((p aby.1.1 : ℝ) * (p aby.1.2 : ℝ) : ℝ) : ℂ) *
          ((((U aby.1.1 : Matrix d d ℂ) ⊗ₖ (U aby.1.2 : Matrix d d ℂ))ᴴ * (Λ.mats aby.2).mat *
            ((U aby.1.1 : Matrix d d ℂ) ⊗ₖ (U aby.1.2 : Matrix d d ℂ))) (f 0, f 1) (g 0, g 1))),
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hinner : ∀ a b : A,
          ∑ y : Y, (((p a : ℝ) * (p b : ℝ) : ℝ) : ℂ) *
            ((((U a : Matrix d d ℂ) ⊗ₖ (U b : Matrix d d ℂ))ᴴ * (Λ.mats y).mat *
              ((U a : Matrix d d ℂ) ⊗ₖ (U b : Matrix d d ℂ))) (f 0, f 1) (g 0, g 1)) =
          (((p a : ℝ) * (p b : ℝ) : ℝ) : ℂ) * (1 : Matrix (d × d) (d × d) ℂ) (f 0, f 1) (g 0, g 1) := by
        intro a b
        rw [← Finset.mul_sum]
        congr 1
        set Uab : Matrix (d × d) (d × d) ℂ := (U a : Matrix d d ℂ) ⊗ₖ (U b : Matrix d d ℂ)
        have hUab : Uabᴴ * Uab = 1 := by
          dsimp [Uab]
          have hUa : (U a : Matrix d d ℂ)ᴴ * (U a : Matrix d d ℂ) = 1 :=
            (Matrix.mem_unitaryGroup_iff').mp (U a).2
          have hUb : (U b : Matrix d d ℂ)ᴴ * (U b : Matrix d d ℂ) = 1 :=
            (Matrix.mem_unitaryGroup_iff').mp (U b).2
          rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUa, hUb,
            Matrix.one_kronecker_one]
        have hsum_mat : ∑ y : Y, (Uabᴴ * (Λ.mats y).mat * Uab) = (1 : Matrix (d × d) (d × d) ℂ) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← HermitianMat.mat_finset_sum,
            Λ.normalized, HermitianMat.mat_one, Matrix.mul_one, hUab]
        simpa [Matrix.sum_apply] using congrFun₂ hsum_mat (f 0, f 1) (g 0, g 1)
      simp_rw [hinner]
      have hsum_p : ∑ a : A, ∑ b : A, (((p a : ℝ) * (p b : ℝ) : ℝ) : ℂ) = 1 := by
        push_cast
        simp_rw [← Finset.mul_sum, ← Complex.ofReal_sum, p.normalized, Complex.ofReal_one, mul_one]
        rw [← Complex.ofReal_sum, p.normalized, Complex.ofReal_one]
      simp_rw [← Finset.sum_mul]
      rw [hsum_p, one_mul]
      by_cases hfg : f = g
      · subst hfg; simp
      · have hne : (f 0, f 1) ≠ (g 0, g 1) := fun h => by
          apply hfg; funext i; fin_cases i
          · exact congrArg Prod.fst h
          · exact congrArg Prod.snd h
        simp [hfg, hne] }

lemma randomizedPairPOVM_measure_eq {A Y : Type} [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y]
    (p : ProbDistribution A) (U : A → Matrix.unitaryGroup d ℂ) (Λ : POVM Y (d × d))
    (ρ : MState d) (idx : Fin (Fintype.card ((A × A) × Y))) :
    let eAAY : Fin (Fintype.card ((A × A) × Y)) ≃ (A × A) × Y :=
      (Fintype.equivFin ((A × A) × Y)).symm
    ((randomizedPairPOVM p U Λ).measure (ρ ⊗ᴹ^ 2) idx : ℝ) =
      (probBind (probBind p (fun _ => p))
        (fun ab => Λ.measure (ρ.uConj (U ab.1) ⊗ᴹ ρ.uConj (U ab.2))) (eAAY idx) : ℝ) := by
  intro eAAY
  set a := (eAAY idx).1.1
  set b := (eAAY idx).1.2
  set y := (eAAY idx).2
  set Uab : Matrix (d × d) (d × d) ℂ := (U a : Matrix d d ℂ) ⊗ₖ (U b : Matrix d d ℂ)
  change ⟪(randomizedPairPOVM p U Λ).mats idx, (ρ ⊗ᴹ^ 2).M⟫ =
    ((p a : ℝ) * (p b : ℝ)) * ⟪Λ.mats y, (ρ.uConj (U a) ⊗ᴹ ρ.uConj (U b)).M⟫
  rw [real_inner_comm (ρ ⊗ᴹ^ 2).M ((randomizedPairPOVM p U Λ).mats idx),
    real_inner_comm (ρ.uConj (U a) ⊗ᴹ ρ.uConj (U b)).M (Λ.mats y)]
  have h2 : (ρ ⊗ᴹ^ 2).m = (ρ ⊗ᴹ ρ).m.submatrix (equivFin2 d) (equivFin2 d) := by
    ext f g
    simp [MState.npow, MState.piProd, Matrix.piProd, MState.prod, Fin.prod_univ_two, equivFin2]
    rfl
  have hconj : Uab * (ρ ⊗ᴹ ρ).m * Uabᴴ = (ρ.uConj (U a) ⊗ᴹ ρ.uConj (U b)).m := by
    dsimp [Uab]
    change ((U a : Matrix d d ℂ) ⊗ₖ (U b : Matrix d d ℂ)) * (ρ.m ⊗ₖ ρ.m) *
        ((U a : Matrix d d ℂ) ⊗ₖ (U b : Matrix d d ℂ))ᴴ =
      ((U a : Matrix d d ℂ) * ρ.m * (U a : Matrix d d ℂ)ᴴ) ⊗ₖ
        ((U b : Matrix d d ℂ) * ρ.m * (U b : Matrix d d ℂ)ᴴ)
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  change RCLike.re (((ρ ⊗ᴹ^ 2).m * (((p a : ℝ) * (p b : ℝ)) •
      (Uabᴴ * (Λ.mats y).mat * Uab).submatrix (equivFin2 d) (equivFin2 d))).trace) =
    ((p a : ℝ) * (p b : ℝ)) * RCLike.re (((ρ.uConj (U a) ⊗ᴹ ρ.uConj (U b)).m * (Λ.mats y).mat).trace)
  have htr : ((ρ ⊗ᴹ^ 2).m * (Uabᴴ * (Λ.mats y).mat * Uab).submatrix (equivFin2 d) (equivFin2 d)).trace =
      ((ρ.uConj (U a) ⊗ᴹ ρ.uConj (U b)).m * (Λ.mats y).mat).trace := by
    rw [h2]
    have hsub := trace_mul_reindex (equivFin2 d)
      ((ρ ⊗ᴹ ρ).m.submatrix (equivFin2 d) (equivFin2 d)) (Uabᴴ * (Λ.mats y).mat * Uab)
      (fun i j => by simp)
    have hsimp : ((ρ ⊗ᴹ ρ).m.submatrix (equivFin2 d) (equivFin2 d)).submatrix (equivFin2 d).symm
        (equivFin2 d).symm = (ρ ⊗ᴹ ρ).m := by
      ext i j; simp
    rw [hsub, hsimp, ← hconj]
    calc ((ρ ⊗ᴹ ρ).m * (Uabᴴ * (Λ.mats y).mat * Uab)).trace
        = (((ρ ⊗ᴹ ρ).m * (Uabᴴ * (Λ.mats y).mat)) * Uab).trace := by simp only [Matrix.mul_assoc]
      _ = (Uab * ((ρ ⊗ᴹ ρ).m * (Uabᴴ * (Λ.mats y).mat))).trace := Matrix.trace_mul_comm _ _
      _ = ((Uab * (ρ ⊗ᴹ ρ).m * Uabᴴ) * (Λ.mats y).mat).trace := by simp only [Matrix.mul_assoc]
  rw [Matrix.mul_smul, Matrix.trace_smul, htr]
  simp [Complex.real_smul]

end ProtocolCombinators

/-! ### 3.3 Shifted Commuting-Group & Two-Copy Bell Protocols at Fixed Index `i` -/

/-- Two-copy Bell Majorana observable `Q_S ⊗ Q_S` on `QubitVec n × QubitVec n`. -/
def bellMajoranaHerm (n : ℕ) (S : Finset (Fin (2 * n))) :
    HermitianMat (QubitVec n × QubitVec n) ℂ :=
  ⟨majoranaWord n S ⊗ₖ majoranaWord n S, by
    change (majoranaWord n S ⊗ₖ majoranaWord n S)ᴴ = majoranaWord n S ⊗ₖ majoranaWord n S
    rw [Matrix.conjTranspose_kronecker, (majoranaWord_hermitian n S).eq]⟩

lemma bellMajoranaHerm_sq_one (n : ℕ) (S : Finset (Fin (2 * n))) :
    (bellMajoranaHerm n S).mat * (bellMajoranaHerm n S).mat = 1 := by
  change (majoranaWord n S ⊗ₖ majoranaWord n S) * (majoranaWord n S ⊗ₖ majoranaWord n S) = 1
  rw [← Matrix.mul_kronecker_mul, majoranaWord_sq_one, Matrix.one_kronecker_one]

lemma bellMajoranaHerm_comm (n : ℕ) (S T : Finset (Fin (2 * n))) :
    (bellMajoranaHerm n S).mat * (bellMajoranaHerm n T).mat =
      (bellMajoranaHerm n T).mat * (bellMajoranaHerm n S).mat := by
  change (majoranaWord n S ⊗ₖ majoranaWord n S) * (majoranaWord n T ⊗ₖ majoranaWord n T) =
    (majoranaWord n T ⊗ₖ majoranaWord n T) * (majoranaWord n S ⊗ₖ majoranaWord n S)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, majoranaWord_comm_rule n S T,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma bellMajoranaHerm_exp_val_prod (n : ℕ) (S : Finset (Fin (2 * n)))
    (σ₁ σ₂ : MState (QubitVec n)) :
    (σ₁ ⊗ᴹ σ₂).exp_val (bellMajoranaHerm n S) =
      σ₁.exp_val (majoranaWordHerm n S) * σ₂.exp_val (majoranaWordHerm n S) := by
  change RCLike.re (((σ₁.m ⊗ₖ σ₂.m) * (majoranaWord n S ⊗ₖ majoranaWord n S)).trace) =
    RCLike.re ((σ₁.m * majoranaWord n S).trace) * RCLike.re ((σ₂.m * majoranaWord n S).trace)
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  -- Both traces are real (Hermitian observables on MState)!
  have hreal : ∀ (σ : MState (QubitVec n)),
      ((σ.m * majoranaWord n S).trace).im = 0 := by
    intro σ
    have hconj : star (σ.m * majoranaWord n S).trace = (σ.m * majoranaWord n S).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        (majoranaWord_hermitian n S).eq, σ.Hermitian.eq, Matrix.trace_mul_comm]
    have him := congrArg Complex.im hconj
    simp at him
    linarith
  simp [hreal σ₁, hreal σ₂]

/-- Single-shot shifted commuting-group POVM at index `i` (batch size `1`). -/
def shiftedGroupPOVM {n k : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s : Fin k, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r)) :
    POVM (Fin (Fintype.card (H.ι × (Fin k → Bool)))) (Fin 1 → QubitVec n) :=
  randomizedSinglePOVM (H.indexTermDist i hi)
    (fun a => ⟨reversedShiftUnitary (majoranaWordHerm n (H.supp a)) (FermionicObjective.coeffSign (H.coeff a)),
      unitaryEvol_unitary _ _⟩)
    (fun _ => commutingInvolutionPOVM (fun r => majoranaWordHerm n (G r))
      (fun r => majoranaWord_sq_one n (G r)) hcomm)

/-- Masked `[-1, 1]` sample extracted from one outcome of `shiftedGroupPOVM`. -/
def shiftedGroupSample {n k : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (G : Fin k → Finset (Fin (2 * n))) (r : Fin k)
    (idx : Fin (Fintype.card (H.ι × (Fin k → Bool)))) : ℝ :=
  let ay := (Fintype.equivFin (H.ι × (Fin k → Bool))).symm idx
  if H.assignedTo i (G r) ay.1 then (if ay.2 r then 1 else -1) else 0

lemma shiftedGroupSample_bounds {n k : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (G : Fin k → Finset (Fin (2 * n))) (r : Fin k)
    (idx : Fin (Fintype.card (H.ι × (Fin k → Bool)))) :
    -1 ≤ shiftedGroupSample H i G r idx ∧ shiftedGroupSample H i G r idx ≤ 1 := by
  unfold shiftedGroupSample; dsimp only; split_ifs <;> norm_num

lemma shiftedGroupPOVM_expect {n k : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s : Fin k, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r))
    (r : Fin k) (ρ : MState (QubitVec n)) :
    probExpect ((shiftedGroupPOVM H i hi G hcomm).measure (ρ ⊗ᴹ^ 1)) (shiftedGroupSample H i G r) =
      H.componentZ ρ i (G r) := by
  let eAY := (Fintype.equivFin (H.ι × (Fin k → Bool))).symm
  unfold probExpect
  let ΛG := commutingInvolutionPOVM (fun s => majoranaWordHerm n (G s))
    (fun s => majoranaWord_sq_one n (G s)) hcomm
  have hterm : ∀ idx : Fin (Fintype.card (H.ι × (Fin k → Bool))),
      ((shiftedGroupPOVM H i hi G hcomm).measure (ρ ⊗ᴹ^ 1) idx : ℝ) *
        shiftedGroupSample H i G r idx =
      (probBind (H.indexTermDist i hi)
        (fun a => ΛG.measure
          (reversedShiftState (majoranaWordHerm n (H.supp a))
            (FermionicObjective.coeffSign (H.coeff a)) ρ)) (eAY idx) : ℝ) *
        (if H.assignedTo i (G r) (eAY idx).1 then (if (eAY idx).2 r then (1 : ℝ) else -1) else 0) := by
    intro idx
    rw [shiftedGroupPOVM, randomizedSinglePOVM_measure_eq]
    rfl
  simp_rw [hterm]
  rw [Equiv.sum_comp eAY (fun ay : H.ι × (Fin k → Bool) =>
    (probBind (H.indexTermDist i hi)
      (fun a => ΛG.measure
        (reversedShiftState (majoranaWordHerm n (H.supp a))
          (FermionicObjective.coeffSign (H.coeff a)) ρ)) ay : ℝ) *
      (if H.assignedTo i (G r) ay.1 then (if ay.2 r then (1 : ℝ) else -1) else 0))]
  change probExpect (probBind (H.indexTermDist i hi) _) _ = _
  rw [probExpect_bind, H.componentZ_eq_shifted_expect ρ i hi (G r)]
  refine congrArg _ (funext fun a => ?_)
  by_cases hass : H.assignedTo i (G r) a
  · simp only [hass, ↓reduceIte]
    exact commutingInvolutionPOVM_exp_single (fun s => majoranaWordHerm n (G s))
      (fun s => majoranaWord_sq_one n (G s)) hcomm r _
  · simp only [hass, ↓reduceIte, probExpect_const]

/-- Single-shot shifted two-copy Bell POVM at index `i` (batch size `2`, works for ANY list `L`). -/
def shiftedBellPOVM {n m : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (L : Fin m → Finset (Fin (2 * n))) :
    POVM (Fin (Fintype.card ((H.ι × H.ι) × (Fin m → Bool)))) (Fin 2 → QubitVec n) :=
  randomizedPairPOVM (H.indexTermDist i hi)
    (fun a => ⟨reversedShiftUnitary (majoranaWordHerm n (H.supp a)) (FermionicObjective.coeffSign (H.coeff a)),
      unitaryEvol_unitary _ _⟩)
    (commutingInvolutionPOVM (fun r => bellMajoranaHerm n (L r))
      (fun r => bellMajoranaHerm_sq_one n (L r))
      (fun r s => bellMajoranaHerm_comm n (L r) (L s)))

/-- Masked `[-1, 1]` sample of `z_{i, L r}^2` extracted from one Bell pair outcome. -/
def shiftedBellSample {n m : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (L : Fin m → Finset (Fin (2 * n))) (r : Fin m)
    (idx : Fin (Fintype.card ((H.ι × H.ι) × (Fin m → Bool)))) : ℝ :=
  let aby := (Fintype.equivFin ((H.ι × H.ι) × (Fin m → Bool))).symm idx
  if H.assignedTo i (L r) aby.1.1 ∧ H.assignedTo i (L r) aby.1.2 then
    (if aby.2 r then 1 else -1)
  else 0

lemma shiftedBellSample_bounds {n m : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (L : Fin m → Finset (Fin (2 * n))) (r : Fin m)
    (idx : Fin (Fintype.card ((H.ι × H.ι) × (Fin m → Bool)))) :
    -1 ≤ shiftedBellSample H i L r idx ∧ shiftedBellSample H i L r idx ≤ 1 := by
  unfold shiftedBellSample; dsimp only; split_ifs <;> norm_num

lemma shiftedBellPOVM_expect {n m : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (L : Fin m → Finset (Fin (2 * n)))
    (r : Fin m) (ρ : MState (QubitVec n)) :
    probExpect ((shiftedBellPOVM H i hi L).measure (ρ ⊗ᴹ^ 2)) (shiftedBellSample H i L r) =
      (H.componentZ ρ i (L r)) ^ 2 := by
  let eAAY := (Fintype.equivFin ((H.ι × H.ι) × (Fin m → Bool))).symm
  let ΛB := commutingInvolutionPOVM (fun s => bellMajoranaHerm n (L s))
    (fun s => bellMajoranaHerm_sq_one n (L s))
    (fun s t => bellMajoranaHerm_comm n (L s) (L t))
  let σ : H.ι → MState (QubitVec n) := fun a =>
    reversedShiftState (majoranaWordHerm n (H.supp a)) (FermionicObjective.coeffSign (H.coeff a)) ρ
  unfold probExpect
  have hterm : ∀ idx : Fin (Fintype.card ((H.ι × H.ι) × (Fin m → Bool))),
      ((shiftedBellPOVM H i hi L).measure (ρ ⊗ᴹ^ 2) idx : ℝ) *
        shiftedBellSample H i L r idx =
      (probBind (probBind (H.indexTermDist i hi) fun _ => H.indexTermDist i hi)
        (fun ab => ΛB.measure (σ ab.1 ⊗ᴹ σ ab.2)) (eAAY idx) : ℝ) *
        (if H.assignedTo i (L r) (eAAY idx).1.1 ∧ H.assignedTo i (L r) (eAAY idx).1.2 then
          (if (eAAY idx).2 r then (1 : ℝ) else -1) else 0) := by
    intro idx
    rw [shiftedBellPOVM, randomizedPairPOVM_measure_eq]
    rfl
  simp_rw [hterm]
  rw [Equiv.sum_comp eAAY (fun aby : (H.ι × H.ι) × (Fin m → Bool) =>
    (probBind (probBind (H.indexTermDist i hi) fun _ => H.indexTermDist i hi)
      (fun ab => ΛB.measure (σ ab.1 ⊗ᴹ σ ab.2)) aby : ℝ) *
      (if H.assignedTo i (L r) aby.1.1 ∧ H.assignedTo i (L r) aby.1.2 then
        (if aby.2 r then (1 : ℝ) else -1) else 0))]
  change probExpect (probBind (probBind (H.indexTermDist i hi) fun _ => H.indexTermDist i hi)
    (fun ab => ΛB.measure (σ ab.1 ⊗ᴹ σ ab.2))) _ = _
  rw [probExpect_bind, probExpect_bind]
  have hinner : ∀ a b : H.ι,
      probExpect (ΛB.measure (σ a ⊗ᴹ σ b))
        (fun y => if H.assignedTo i (L r) a ∧ H.assignedTo i (L r) b then
          (if y r then (1 : ℝ) else -1) else 0) =
      (if H.assignedTo i (L r) a then (σ a).exp_val (majoranaWordHerm n (L r)) else 0) *
      (if H.assignedTo i (L r) b then (σ b).exp_val (majoranaWordHerm n (L r)) else 0) := by
    intro a b
    by_cases ha : H.assignedTo i (L r) a <;> by_cases hb : H.assignedTo i (L r) b
    · simp only [ha, hb, and_self, ↓reduceIte]
      rw [commutingInvolutionPOVM_exp_single _ _ _ r (σ a ⊗ᴹ σ b),
        bellMajoranaHerm_exp_val_prod]
    · simp [ha, hb, probExpect_const]
    · simp [ha, hb, probExpect_const]
    · simp [ha, hb, probExpect_const]
  simp_rw [hinner, probExpect_smul]
  rw [H.componentZ_eq_shifted_expect ρ i hi (L r), sq]
  simp only [probExpect]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]

lemma card_shiftedGroup_pos {n k : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) :
    0 < Fintype.card (H.ι × (Fin k → Bool)) := by
  have : Nonempty H.ι := (H.indexTermDist i hi).nonempty
  have : Nonempty (Fin k → Bool) := ⟨fun _ => false⟩
  exact Fintype.card_pos

lemma card_shiftedBell_pos {n m : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) :
    0 < Fintype.card ((H.ι × H.ι) × (Fin m → Bool)) := by
  have : Nonempty H.ι := (H.indexTermDist i hi).nonempty
  have : Nonempty (Fin m → Bool) := ⟨fun _ => false⟩
  exact Fintype.card_pos

/-! ### 3.4 Deterministic Halving-Weight Schedule Lemma (`app_pool.tex:140–150`) -/

/-- One step of the halving-weight schedule: halve the weight of every element in `pick w`. -/
def halvingWeights {α : Type*} [DecidableEq α] (pick : (α → ℝ) → Finset α) :
    ℕ → (α → ℝ)
  | 0 => fun _ => 1
  | t + 1 =>
      let w := halvingWeights pick t
      let M := pick w
      fun x => if x ∈ M then w x / 2 else w x

/-- Group chosen at step `t` of the halving-weight schedule. -/
def halvingGroup {α : Type*} [DecidableEq α] (pick : (α → ℝ) → Finset α) (t : ℕ) : Finset α :=
  pick (halvingWeights pick t)

lemma halvingWeights_eq_pow {α : Type*} [DecidableEq α] (pick : (α → ℝ) → Finset α)
    (t : ℕ) (x : α) :
    halvingWeights pick t x =
      (1 / 2 : ℝ) ^ ((Finset.univ.filter (fun s : Fin t => x ∈ halvingGroup pick s.val)).card) := by
  induction t with
  | zero => simp [halvingWeights]
  | succ t ih =>
      simp only [halvingWeights]
      have hcard : (Finset.univ.filter (fun s : Fin (t + 1) => x ∈ halvingGroup pick s.val)).card =
          (Finset.univ.filter (fun s : Fin t => x ∈ halvingGroup pick s.val)).card +
            if x ∈ halvingGroup pick t then 1 else 0 := by
        rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
        simp
      rw [hcard]
      change (if x ∈ halvingGroup pick t then halvingWeights pick t x / 2 else halvingWeights pick t x) = _
      rw [ih]
      split_ifs <;> simp [pow_succ, div_eq_mul_inv]

lemma halvingWeights_nonneg {α : Type*} [DecidableEq α] (pick : (α → ℝ) → Finset α)
    (t : ℕ) (x : α) : 0 ≤ halvingWeights pick t x := by
  rw [halvingWeights_eq_pow]; positivity

lemma halving_sum_weights_le {α : Type*} [DecidableEq α] (S : Finset α)
    (pick : (α → ℝ) → Finset α) {α_frac : ℝ} (hα : 0 ≤ α_frac)
    (hpick_sub : ∀ w, pick w ⊆ S)
    (hpick_heavy : ∀ w : α → ℝ, (∀ x ∈ S, 0 ≤ w x) →
      α_frac * ∑ x ∈ S, w x ≤ ∑ x ∈ pick w, w x) :
    ∀ t : ℕ, ∑ x ∈ S, halvingWeights pick t x ≤ (S.card : ℝ) * Real.exp (-(t : ℝ) * α_frac / 2)
  | 0 => by simp [halvingWeights]
  | t + 1 => by
      have ih := halving_sum_weights_le S pick hα hpick_sub hpick_heavy t
      set w := halvingWeights pick t
      set M := pick w
      have hw_nn : ∀ x ∈ S, 0 ≤ w x := fun x _ => halvingWeights_nonneg pick t x
      have hsub : M ⊆ S := hpick_sub w
      have hstep_eq : ∑ x ∈ S, halvingWeights pick (t + 1) x =
          (∑ x ∈ S, w x) - (1 / 2 : ℝ) * (∑ x ∈ M, w x) := by
        have hpt : ∀ x ∈ S, halvingWeights pick (t + 1) x =
            w x - if x ∈ M then w x / 2 else 0 := by
          intro x _
          change (if x ∈ M then w x / 2 else w x) = _
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_filter]
        have hf : S.filter (fun x => x ∈ M) = M := by
          ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
        rw [hf, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun x _ => by ring
      have hdecay : ∑ x ∈ S, halvingWeights pick (t + 1) x ≤
          (1 - α_frac / 2) * ∑ x ∈ S, w x := by
        rw [hstep_eq]
        have hheavy := hpick_heavy w hw_nn
        linarith
      have hexp : 1 - α_frac / 2 ≤ Real.exp (-α_frac / 2) := by
        have := Real.add_one_le_exp (-α_frac / 2); linarith
      calc ∑ x ∈ S, halvingWeights pick (t + 1) x
          ≤ (1 - α_frac / 2) * ∑ x ∈ S, w x := hdecay
        _ ≤ Real.exp (-α_frac / 2) * ((S.card : ℝ) * Real.exp (-(t : ℝ) * α_frac / 2)) := by
            have hsum_nn : 0 ≤ ∑ x ∈ S, w x := Finset.sum_nonneg hw_nn
            have h1 : (1 - α_frac / 2) * ∑ x ∈ S, w x ≤ Real.exp (-α_frac / 2) * ∑ x ∈ S, w x :=
              mul_le_mul_of_nonneg_right hexp hsum_nn
            exact h1.trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
        _ = (S.card : ℝ) * Real.exp (-((t + 1 : ℕ) : ℝ) * α_frac / 2) := by
            rw [mul_left_comm, ← Real.exp_add]
            congr 2; push_cast; ring

/-- **Halving-weight schedule coverage theorem (`app_pool.tex:143–146`):**
    If every step captures at least an `α_frac > 0` fraction of total weight on `S`, then after
    `T` steps satisfying `(S.card : ℝ) * exp(-T * α_frac / 2) < (1/2)^r`, EVERY element `x ∈ S`
    is covered in **at least `r`** steps `s < T`. -/
theorem halving_schedule_coverage {α : Type*} [DecidableEq α] (S : Finset α)
    (pick : (α → ℝ) → Finset α) {α_frac : ℝ} (hα : 0 < α_frac)
    (hpick_sub : ∀ w, pick w ⊆ S)
    (hpick_heavy : ∀ w : α → ℝ, (∀ x ∈ S, 0 ≤ w x) →
      α_frac * ∑ x ∈ S, w x ≤ ∑ x ∈ pick w, w x)
    (T r : ℕ)
    (hT : (S.card : ℝ) * Real.exp (-(T : ℝ) * α_frac / 2) < (1 / 2 : ℝ) ^ r) :
    ∀ x ∈ S, r ≤ (Finset.univ.filter (fun s : Fin T => x ∈ halvingGroup pick s.val)).card := by
  intro x hx
  have hle : halvingWeights pick T x ≤ ∑ y ∈ S, halvingWeights pick T y :=
    Finset.single_le_sum (fun y _ => halvingWeights_nonneg pick T y) hx
  have hsum := halving_sum_weights_le S pick hα.le hpick_sub hpick_heavy T
  have hlt : halvingWeights pick T x < (1 / 2 : ℝ) ^ r := (hle.trans hsum).trans_lt hT
  rw [halvingWeights_eq_pow] at hlt
  by_contra hnot
  push Not at hnot
  have hge : (1 / 2 : ℝ) ^ r ≤
      (1 / 2 : ℝ) ^ ((Finset.univ.filter (fun s : Fin T => x ∈ halvingGroup pick s.val)).card) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hnot.le
  linarith


end ProtocolCombinatorsAndPairsUB

end WUP.FermionicPool
