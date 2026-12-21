import WUP.Foundations
import WUP.LowerBounds.Core
import Mathlib.FieldTheory.PrimitiveElement

/-!
# General Observables Core (`WUP.LowerBounds.GeneralWeylCore`)

Core operator, circuit, graph-contraction, and preconditioned Matrix Bernstein engine for
Proposition I.4 (`app_batch.tex:127–191`, `prop:weyl`), imported by `WUP.LowerBounds.GeneralWeyl`:
1. **Real Symmetric Involutions & Explicit Real Circuits (`app_batch.tex:127–138`):**
   - Power-basis coordinate isomorphism `galoisToBits : GaloisField 2 l ≃ (Fin l → Bool)`
   - Real symmetric traceless involutions `O_c = U_c H^{⊗ l} U_c` (`realInvolution`) with `4k`-wise
     independent diagonal signs `U_c` from degree-`< 4k` polynomials over `𝔽_{2^l}`
   - Explicit elementary real gate set `RealGate` (`H`, `X`, `Z`, `CNOT`, `Toffoli`), exact unitary
     semantics `evalRealCircuit`, and reversible Horner polynomial-evaluation circuit
     `realInvolutionCircuit` with `≤ 64 k l^2 + 16 k l + 5 l + 2` gates and exact clean-ancilla
     action on `|x, 0^a⟩ ↦ (O_c |x⟩) ⊗ |0^a⟩` (`realInvolutionCircuit_correct`).
2. **4-Tensor Pairing Contraction (`eq:phase-moment`, `app_batch.tex:139–159`):**
   - Fixed-point-free involutions `FpfInvolution (2 * s)` of cardinality `(2s - 1)!!`
   - Inductive 4-array graph Cauchy-Schwarz contraction `graph_contraction_le`
   - `real_involutions_contraction`: on distinct `k`-tuples `A' = P A P`,
     `Tr((A' ⊗ A') G_b) ≤ 1 + ∑_{s=1}^{2k} (4k / √d)^s`.
3. **Preconditioned Matrix Bernstein & Capped Second Moment (`eq:batch-second`, `app_batch.tex:160–191`):**
   - Capped likelihood `F_c = min(Z_c, T I)`, preconditioning `D_0 = (I + G_b)^{-1/2}`,
     `exists_good_involution_list` (calling `matrix_bernstein_hermitian` from `WUP.LowerBounds.Core`),
     gentle restoration `state_sub_proj_inner_le` / `state_sq_sub_proj_le`,
     `preconditioned_batch_second_moment`, and collision-mass bounds
     `uniform_discarded_mass_le` & `symUniform_discarded_mass_le`.
-/

noncomputable section

namespace WUP.LowerBounds

open BigOperators Finset WUP.Foundations
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder Matrix HermitianMat

/-! ## Section 1: Real Symmetric Involutions `O_c = U_c H^{⊗ l} U_c` & Explicit Real Circuits -/

section RealInvolutions

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance (l : ℕ) : DecidableEq (GaloisField 2 l) := Classical.decEq _

/-- Cardinality of `GaloisField 2 l` equals `2 ^ l` for `l > 0`. -/
lemma galoisCard {l : ℕ} (hl : 0 < l) : Fintype.card (GaloisField 2 l) = 2 ^ l := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 l hl.ne']

/-- Canonical power basis `{1, α, ..., α^{l-1}}` of `GaloisField 2 l` over `ZMod 2`. -/
def galoisPowerBasis {l : ℕ} (_hl : 0 < l) : PowerBasis (ZMod 2) (GaloisField 2 l) :=
  Field.powerBasisOfFiniteOfSeparable (ZMod 2) (GaloisField 2 l)

lemma galoisPowerBasis_dim {l : ℕ} (hl : 0 < l) : (galoisPowerBasis hl).dim = l := by
  rw [← (galoisPowerBasis hl).finrank, GaloisField.finrank 2 hl.ne']

/-- Equivalence `ZMod 2 ≃ Bool` mapping `0 ↦ false` and `1 ↦ true`. -/
def zmod2EquivBool : ZMod 2 ≃ Bool where
  toFun z := decide (z ≠ 0)
  invFun b := if b then 1 else 0
  left_inv z := by fin_cases z <;> rfl
  right_inv b := by cases b <;> rfl

lemma zmod2EquivBool_zero : zmod2EquivBool 0 = false := by decide
lemma zmod2EquivBool_one : zmod2EquivBool 1 = true := by decide

lemma zmod2EquivBool_add (a b : ZMod 2) :
    zmod2EquivBool (a + b) = xor (zmod2EquivBool a) (zmod2EquivBool b) := by
  fin_cases a <;> fin_cases b <;> decide

lemma zmod2EquivBool_mul (a b : ZMod 2) :
    zmod2EquivBool (a * b) = (zmod2EquivBool a && zmod2EquivBool b) := by
  fin_cases a <;> fin_cases b <;> decide

lemma zmod2EquivBool_symm_xor (a b : Bool) :
    zmod2EquivBool.symm (xor a b) = zmod2EquivBool.symm a + zmod2EquivBool.symm b := by
  cases a <;> cases b <;> decide

lemma zmod2EquivBool_symm_and (a b : Bool) :
    zmod2EquivBool.symm (a && b) = zmod2EquivBool.symm a * zmod2EquivBool.symm b := by
  cases a <;> cases b <;> decide

/-- Coordinate equivalence `GaloisField 2 l ≃ (Fin l → Bool)` in the power basis `{1, α, ..., α^{l-1}}`. -/
def galoisToBits {l : ℕ} (hl : 0 < l) : GaloisField 2 l ≃ (Fin l → Bool) :=
  ((galoisPowerBasis hl).basis.equivFun.toEquiv.trans
    (Equiv.arrowCongr (finCongr (galoisPowerBasis_dim hl)) (Equiv.refl (ZMod 2)))).trans
    (Equiv.arrowCongr (Equiv.refl (Fin l)) zmod2EquivBool)

/-- Power-basis coordinate vector `GaloisField 2 l → (Fin l → ZMod 2)`. -/
def galoisCoords {l : ℕ} (hl : 0 < l) (x : GaloisField 2 l) (i : Fin l) : ZMod 2 :=
  (galoisPowerBasis hl).basis.repr x (Fin.cast (galoisPowerBasis_dim hl).symm i)

lemma galoisToBits_apply {l : ℕ} (hl : 0 < l) (x : GaloisField 2 l) (i : Fin l) :
    galoisToBits hl x i = zmod2EquivBool (galoisCoords hl x i) :=
  rfl

lemma galoisCoords_zero {l : ℕ} (hl : 0 < l) (i : Fin l) : galoisCoords hl 0 i = 0 := by
  simp [galoisCoords]

lemma galoisCoords_add {l : ℕ} (hl : 0 < l) (x y : GaloisField 2 l) (i : Fin l) :
    galoisCoords hl (x + y) i = galoisCoords hl x i + galoisCoords hl y i := by
  simp [galoisCoords]

lemma galois_eq_sum_gen_pow {l : ℕ} (hl : 0 < l) (x : GaloisField 2 l) :
    x = ∑ i : Fin l, (galoisCoords hl x i) • ((galoisPowerBasis hl).gen ^ i.val) := by
  have hsum := ((galoisPowerBasis hl).basis.sum_repr x).symm
  rw [← Equiv.sum_comp (finCongr (galoisPowerBasis_dim hl).symm)] at hsum
  refine hsum.trans (Finset.sum_congr rfl fun i _ => ?_)
  dsimp only [galoisCoords]
  rw [PowerBasis.coe_basis]
  rfl

/-- Multiplication formula in the power basis via binary convolution + reduction of `α^t`. -/
lemma galoisCoords_mul {l : ℕ} (hl : 0 < l) (u v : GaloisField 2 l) (r : Fin l) :
    galoisCoords hl (u * v) r =
      ∑ t : Fin (2 * l - 1),
        (∑ p : Fin l × Fin l, if p.1.val + p.2.val = t.val then
          galoisCoords hl u p.1 * galoisCoords hl v p.2 else 0) *
        galoisCoords hl ((galoisPowerBasis hl).gen ^ t.val) r := by
  have hu := galois_eq_sum_gen_pow hl u
  have hv := galois_eq_sum_gen_pow hl v
  have huv : u * v = ∑ t : Fin (2 * l - 1),
      (∑ p : Fin l × Fin l, if p.1.val + p.2.val = t.val then
        galoisCoords hl u p.1 * galoisCoords hl v p.2 else 0) •
        ((galoisPowerBasis hl).gen ^ t.val) := by
    conv_lhs => rw [hu, hv]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
    rw [← Fintype.sum_prod_type']
    have hfib := (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin l × Fin l)))
      (g := fun p : Fin l × Fin l => (⟨p.1.val + p.2.val, by omega⟩ : Fin (2 * l - 1)))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      (fun p : Fin l × Fin l =>
        (galoisCoords hl u p.1 * galoisCoords hl v p.2) •
          ((galoisPowerBasis hl).gen ^ (p.1.val + p.2.val)))).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_filter, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p.1.val + p.2.val = t.val
    · have hfin : (⟨p.1.val + p.2.val, by omega⟩ : Fin (2 * l - 1)) = t := Fin.ext h
      rw [ite_eq_left hfin, ite_eq_left h, h]
    · have hfin : (⟨p.1.val + p.2.val, by omega⟩ : Fin (2 * l - 1)) ≠ t :=
        fun heq => h (congrArg Fin.val heq)
      rw [ite_eq_right hfin, ite_eq_right h, zero_smul]
  rw [huv]
  simp only [galoisCoords, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Binary coordinate of `galoisBitCoord hl x` as a fixed `ZMod 2`-linear combination of `galoisCoords`. -/
def bitCoordMask {l : ℕ} (hl : 0 < l) (i : Fin l) : Bool :=
  zmod2EquivBool (galoisBitCoord hl ((galoisPowerBasis hl).gen ^ i.val))

lemma galoisBitCoord_eq_sum_coords {l : ℕ} (hl : 0 < l) (x : GaloisField 2 l) :
    galoisBitCoord hl x =
      ∑ i : Fin l, if bitCoordMask hl i then galoisCoords hl x i else 0 := by
  have hx := galois_eq_sum_gen_pow hl x
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsmul : ∀ (a : ZMod 2) (y : GaloisField 2 l),
      galoisBitCoord hl (a • y) = a * galoisBitCoord hl y := by
    intro a y
    fin_cases a
    · change galoisBitCoord hl ((0 : ZMod 2) • y) = 0 * galoisBitCoord hl y
      rw [zero_smul, map_zero, zero_mul]
    · change galoisBitCoord hl ((1 : ZMod 2) • y) = 1 * galoisBitCoord hl y
      rw [one_smul, one_mul]
  rw [hsmul]
  dsimp only [bitCoordMask]
  have haux : ∀ (a b : ZMod 2), a * b = if zmod2EquivBool b = true then a else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  exact haux _ _

/-- Sign factor `(-1)^{b_1 ∧ b_2}` on a single qubit pair. -/
def bitPairSign (a b : Bool) : ℝ := if a && b then -1 else 1

lemma bitPairSign_comm (a b : Bool) : bitPairSign a b = bitPairSign b a := by
  cases a <;> cases b <;> rfl

lemma bitPairSign_sq (a b : Bool) : (bitPairSign a b) ^ 2 = 1 := by
  cases a <;> cases b <;> norm_num [bitPairSign]

lemma sum_bitPairSign_mul (a b : Bool) :
    ∑ c : Bool, bitPairSign a c * bitPairSign c b = if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [bitPairSign]

/-- Real symmetric Hadamard tensor matrix `H^{⊗ l}` indexed by `GaloisField 2 l`. -/
def hadamardLMat {l : ℕ} (hl : 0 < l) : Matrix (GaloisField 2 l) (GaloisField 2 l) ℂ :=
  fun x y =>
    (((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ *
      ∏ r : Fin l, bitPairSign (galoisToBits hl x r) (galoisToBits hl y r) : ℝ) : ℂ)

lemma hadamardLMat_real {l : ℕ} (hl : 0 < l) (x y : GaloisField 2 l) :
    (hadamardLMat hl x y).im = 0 :=
  Complex.ofReal_im _

lemma hadamardLMat_transpose {l : ℕ} (hl : 0 < l) :
    (hadamardLMat hl)ᵀ = hadamardLMat hl := by
  ext x y
  simp only [Matrix.transpose_apply, hadamardLMat]
  congr 2
  refine Finset.prod_congr rfl fun r _ => bitPairSign_comm _ _

lemma hadamardLMat_hermitian {l : ℕ} (hl : 0 < l) : (hadamardLMat hl).IsHermitian := by
  change (hadamardLMat hl)ᴴ = hadamardLMat hl
  ext x y
  simp only [Matrix.conjTranspose_apply, hadamardLMat, RCLike.star_def, Complex.conj_ofReal]
  congr 2
  refine Finset.prod_congr rfl fun r _ => bitPairSign_comm _ _

lemma hadamardLMat_sq_one {l : ℕ} (hl : 0 < l) :
    hadamardLMat hl * hadamardLMat hl = 1 := by
  ext x y
  simp only [Matrix.mul_apply, hadamardLMat, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have h2pos : (0 : ℝ) < (2 ^ l : ℕ) := by positivity
  have hsum : (∑ z : GaloisField 2 l,
      (Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ * (∏ r : Fin l, bitPairSign (galoisToBits hl x r) (galoisToBits hl z r)) *
      ((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ * (∏ r : Fin l, bitPairSign (galoisToBits hl z r) (galoisToBits hl y r)))) =
      if x = y then 1 else 0 := by
    have hrearr : ∀ z : GaloisField 2 l,
        (Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ * (∏ r : Fin l, bitPairSign (galoisToBits hl x r) (galoisToBits hl z r)) *
        ((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ * (∏ r : Fin l, bitPairSign (galoisToBits hl z r) (galoisToBits hl y r))) =
        (((2 ^ l : ℕ) : ℝ))⁻¹ * ∏ r : Fin l,
          (bitPairSign (galoisToBits hl x r) (galoisToBits hl z r) *
            bitPairSign (galoisToBits hl z r) (galoisToBits hl y r)) := by
      intro z
      rw [Finset.prod_mul_distrib]
      have hsq : (Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ * (Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ =
          (((2 ^ l : ℕ) : ℝ))⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt h2pos.le]
      calc
        (Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ * (∏ r, bitPairSign (galoisToBits hl x r) (galoisToBits hl z r)) *
            ((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ * (∏ r, bitPairSign (galoisToBits hl z r) (galoisToBits hl y r)))
          = ((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ * (Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹) *
              ((∏ r, bitPairSign (galoisToBits hl x r) (galoisToBits hl z r)) *
                (∏ r, bitPairSign (galoisToBits hl z r) (galoisToBits hl y r))) := by ring
        _ = _ := by rw [hsq]
    simp_rw [hrearr, ← Finset.mul_sum]
    rw [← Equiv.sum_comp (galoisToBits hl).symm]
    have hprod_sum : (∑ u : Fin l → Bool, ∏ r : Fin l,
        bitPairSign (galoisToBits hl x r) (galoisToBits hl ((galoisToBits hl).symm u) r) *
          bitPairSign (galoisToBits hl ((galoisToBits hl).symm u) r) (galoisToBits hl y r)) =
        ∏ r : Fin l, ∑ c : Bool, bitPairSign (galoisToBits hl x r) c * bitPairSign c (galoisToBits hl y r) := by
      simp only [Equiv.apply_symm_apply]
      exact (Fintype.prod_sum (fun r c =>
        bitPairSign (galoisToBits hl x r) c * bitPairSign c (galoisToBits hl y r))).symm
    rw [hprod_sum]
    simp_rw [sum_bitPairSign_mul]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ (by positivity)]
    · rw [ite_eq_right hxy]
      have hne : galoisToBits hl x ≠ galoisToBits hl y := fun h => hxy ((galoisToBits hl).injective h)
      obtain ⟨r, hr⟩ : ∃ r : Fin l, galoisToBits hl x r ≠ galoisToBits hl y r := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rw [Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr), mul_zero]
  rw [hsum, Matrix.one_apply]
  split_ifs <;> simp

lemma hadamardLMat_trace_zero {l : ℕ} (hl : 0 < l) : (hadamardLMat hl).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, hadamardLMat, ← Complex.ofReal_sum, ← Finset.mul_sum]
  suffices h0 : (∑ x : GaloisField 2 l, ∏ r : Fin l, bitPairSign (galoisToBits hl x r) (galoisToBits hl x r)) = 0 by
    rw [h0, mul_zero, Complex.ofReal_zero]
  rw [← Equiv.sum_comp (galoisToBits hl).symm]
  simp only [Equiv.apply_symm_apply]
  rw [← Fintype.prod_sum (fun (_ : Fin l) (c : Bool) => bitPairSign c c)]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hl⟩ : Fin l)) ?_
  simp [bitPairSign]

lemma hadamardLMat_entry_norm {l : ℕ} (hl : 0 < l) (x y : GaloisField 2 l) :
    ‖hadamardLMat hl x y‖ = (Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ := by
  dsimp only [hadamardLMat]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), Finset.abs_prod]
  have h1 : ∀ r : Fin l, |bitPairSign (galoisToBits hl x r) (galoisToBits hl y r)| = 1 := by
    intro r; cases galoisToBits hl x r <;> cases galoisToBits hl y r <;> norm_num [bitPairSign]
  simp [h1]

/-- Diagonal sign matrix `U_c` with entries `polySign hl c x ∈ {±1}` (`app_batch.tex:128–131`). -/
def polyDiagMat {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) :
    Matrix (GaloisField 2 l) (GaloisField 2 l) ℂ :=
  Matrix.diagonal (fun x => (polySign hl c x : ℂ))

lemma polyDiagMat_real {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l)
    (x y : GaloisField 2 l) : (polyDiagMat hl c x y).im = 0 := by
  dsimp only [polyDiagMat, Matrix.diagonal_apply]
  split_ifs <;> simp

lemma polyDiagMat_transpose {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) :
    (polyDiagMat hl c)ᵀ = polyDiagMat hl c :=
  Matrix.diagonal_transpose _

lemma polyDiagMat_hermitian {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) :
    (polyDiagMat hl c).IsHermitian := by
  change (polyDiagMat hl c)ᴴ = polyDiagMat hl c
  ext x y
  simp only [Matrix.conjTranspose_apply, polyDiagMat, Matrix.diagonal_apply, RCLike.star_def]
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    rw [ite_eq_right h', ite_eq_right h, map_zero]

lemma polyDiagMat_sq_one {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) :
    polyDiagMat hl c * polyDiagMat hl c = 1 := by
  ext x y
  simp only [polyDiagMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · rw [← Complex.ofReal_mul, ← sq, polySign_sq, Complex.ofReal_one]
  · rfl

/-- Real symmetric traceless involution `O_c = U_c H^{⊗ l} U_c` (`app_batch.tex:128–137`). -/
def realInvolution {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) :
    HermitianMat (GaloisField 2 l) ℂ :=
  ⟨polyDiagMat hl c * hadamardLMat hl * polyDiagMat hl c, by
    change (polyDiagMat hl c * hadamardLMat hl * polyDiagMat hl c)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (polyDiagMat_hermitian hl c).eq,
      (hadamardLMat_hermitian hl).eq, Matrix.mul_assoc]⟩

lemma realInvolution_mat {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) :
    (realInvolution hl c).mat = polyDiagMat hl c * hadamardLMat hl * polyDiagMat hl c :=
  rfl

lemma realInvolution_entry {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l)
    (x y : GaloisField 2 l) :
    (realInvolution hl c).mat x y =
      (polySign hl c x : ℂ) * hadamardLMat hl x y * (polySign hl c y : ℂ) := by
  rw [realInvolution_mat, Matrix.mul_assoc, polyDiagMat, Matrix.diagonal_mul, Matrix.mul_diagonal,
    mul_assoc]

lemma realInvolution_real {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l)
    (x y : GaloisField 2 l) : ((realInvolution hl c).mat x y).im = 0 := by
  rw [realInvolution_entry]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hadamardLMat_real,
    mul_zero, zero_mul, add_zero]

lemma realInvolution_transpose {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) :
    (realInvolution hl c).matᵀ = (realInvolution hl c).mat := by
  rw [realInvolution_mat, Matrix.transpose_mul, Matrix.transpose_mul, polyDiagMat_transpose,
    hadamardLMat_transpose, Matrix.mul_assoc]

lemma realInvolution_sq_one {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) :
    (realInvolution hl c).mat * (realInvolution hl c).mat = 1 := by
  rw [realInvolution_mat]
  calc
    (polyDiagMat hl c * hadamardLMat hl * polyDiagMat hl c) *
        (polyDiagMat hl c * hadamardLMat hl * polyDiagMat hl c)
      = polyDiagMat hl c * hadamardLMat hl * (polyDiagMat hl c * polyDiagMat hl c) *
          hadamardLMat hl * polyDiagMat hl c := by simp [Matrix.mul_assoc]
    _ = polyDiagMat hl c * (hadamardLMat hl * hadamardLMat hl) * polyDiagMat hl c := by
        rw [polyDiagMat_sq_one, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = polyDiagMat hl c * polyDiagMat hl c := by rw [hadamardLMat_sq_one, Matrix.mul_one]
    _ = 1 := polyDiagMat_sq_one hl c

lemma realInvolution_trace_zero {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) :
    (realInvolution hl c).trace = 0 := by
  rw [HermitianMat.trace_eq_re_trace, RCLike.re_to_complex, realInvolution_mat]
  rw [Matrix.trace_mul_cycle, Matrix.mul_assoc, ← Matrix.mul_assoc (polyDiagMat hl c),
    polyDiagMat_sq_one, Matrix.one_mul, hadamardLMat_trace_zero, Complex.zero_re]

lemma realInvolution_entry_norm {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l)
    (x y : GaloisField 2 l) :
    ‖(realInvolution hl c).mat x y‖ = (Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ := by
  rw [realInvolution_entry, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    hadamardLMat_entry_norm]
  have hs : ∀ z, |polySign hl c z| = 1 := fun z => by unfold polySign; split_ifs <;> norm_num
  simp [Real.norm_eq_abs, hs]

lemma realInvolution_opNorm_le_one {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) :
    ‖(realInvolution hl c).mat‖ ≤ 1 := by
  have hsq : ‖(realInvolution hl c).mat‖ * ‖(realInvolution hl c).mat‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, (realInvolution hl c).H.eq,
      realInvolution_sq_one, norm_one]
  nlinarith [norm_nonneg (realInvolution hl c).mat]

/-! ### Explicit Elementary Real Gate Circuit for `O_c = U_c H^{⊗ l} U_c` (`app_batch.tex:128–137`) -/

/-- Elementary 1-, 2-, and 3-qubit real orthogonal gates on `q` qubits (`H`, `X`, `Z`, `CNOT`, `Toffoli`). -/
inductive RealGate (q : ℕ) where
  | gateH (t : Fin q) : RealGate q
  | gateX (t : Fin q) : RealGate q
  | gateZ (t : Fin q) : RealGate q
  | gateCNOT (c t : Fin q) (hct : c ≠ t) : RealGate q
  | gateToffoli (c₁ c₂ t : Fin q) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) : RealGate q

/-- Reversible bit-string action for classical basis-preserving gates (`X`, `CNOT`, `Toffoli`). -/
def RealGate.classicalAct {q : ℕ} : RealGate q → (Fin q → Bool) → (Fin q → Bool)
  | .gateX t, s => Function.update s t (!s t)
  | .gateCNOT c t _, s => Function.update s t (xor (s t) (s c))
  | .gateToffoli c₁ c₂ t _ _, s => Function.update s t (xor (s t) (s c₁ && s c₂))
  | _, s => s

def RealGate.isClassical {q : ℕ} : RealGate q → Prop
  | .gateX _ => True
  | .gateCNOT _ _ _ => True
  | .gateToffoli _ _ _ _ _ => True
  | _ => False

lemma RealGate.classicalAct_invol {q : ℕ} (g : RealGate q) (s : Fin q → Bool) :
    g.classicalAct (g.classicalAct s) = s := by
  cases g with
  | gateH _ => rfl
  | gateZ _ => rfl
  | gateX t =>
      funext i; dsimp only [classicalAct]
      by_cases hi : i = t
      · subst hi; simp
      · simp [hi]
  | gateCNOT c t hct =>
      funext i; dsimp only [classicalAct]
      by_cases hi : i = t
      · subst hi; simp [hct]
      · simp [hi]
  | gateToffoli c₁ c₂ t h1t h2t =>
      funext i; dsimp only [classicalAct]
      by_cases hi : i = t
      · subst hi; simp [h1t, h2t]
      · simp [hi]

/-- Exact unitary matrix semantics of a `RealGate q` on `Fin q → Bool`. -/
def evalRealGate {q : ℕ} : RealGate q → Matrix (Fin q → Bool) (Fin q → Bool) ℂ
  | .gateH t => Matrix.of fun s' s =>
      if (∀ i : Fin q, i ≠ t → s' i = s i) then
        (((Real.sqrt 2)⁻¹ * bitPairSign (s' t) (s t) : ℝ) : ℂ)
      else 0
  | .gateZ t => Matrix.diagonal (fun s => if s t then (-1 : ℂ) else 1)
  | .gateX t => Matrix.of fun s' s =>
      if s' = (RealGate.gateX t).classicalAct s then 1 else 0
  | .gateCNOT c t hct => Matrix.of fun s' s =>
      if s' = (RealGate.gateCNOT c t hct).classicalAct s then 1 else 0
  | .gateToffoli c₁ c₂ t h1t h2t => Matrix.of fun s' s =>
      if s' = (RealGate.gateToffoli c₁ c₂ t h1t h2t).classicalAct s then 1 else 0

lemma evalRealGate_classical {q : ℕ} (g : RealGate q) (hg : g.isClassical) :
    evalRealGate g = Matrix.of fun s' s => if s' = g.classicalAct s then 1 else 0 := by
  cases g with
  | gateH _ => simp [RealGate.isClassical] at hg
  | gateZ _ => simp [RealGate.isClassical] at hg
  | gateX _ => rfl
  | gateCNOT _ _ _ => rfl
  | gateToffoli _ _ _ _ _ => rfl

lemma evalRealGate_real {q : ℕ} (g : RealGate q) (s' s : Fin q → Bool) :
    (evalRealGate g s' s).im = 0 := by
  cases g with
  | gateH t => dsimp only [evalRealGate, Matrix.of_apply]; split_ifs <;> simp
  | gateZ t => dsimp only [evalRealGate, Matrix.diagonal_apply]; split_ifs <;> simp
  | gateX t => dsimp only [evalRealGate, Matrix.of_apply]; split_ifs <;> simp
  | gateCNOT c t hct => dsimp only [evalRealGate, Matrix.of_apply]; split_ifs <;> simp
  | gateToffoli c₁ c₂ t h1t h2t => dsimp only [evalRealGate, Matrix.of_apply]; split_ifs <;> simp

lemma evalRealGate_transpose {q : ℕ} (g : RealGate q) :
    (evalRealGate g)ᵀ = evalRealGate g := by
  cases g with
  | gateH t =>
      ext s' s; dsimp only [Matrix.transpose_apply, evalRealGate, Matrix.of_apply]
      have hiff : (∀ i, i ≠ t → s i = s' i) ↔ (∀ i, i ≠ t → s' i = s i) :=
        ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
      by_cases h : ∀ i, i ≠ t → s' i = s i
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, bitPairSign_comm]
      · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  | gateZ t => exact Matrix.diagonal_transpose _
  | gateX t =>
      ext s' s; dsimp only [Matrix.transpose_apply, evalRealGate, Matrix.of_apply]
      have hiff : s = (RealGate.gateX t).classicalAct s' ↔ s' = (RealGate.gateX t).classicalAct s := by
        constructor <;> (rintro rfl; exact (RealGate.classicalAct_invol _ _).symm)
      by_cases h : s' = (RealGate.gateX t).classicalAct s
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  | gateCNOT c t hct =>
      ext s' s; dsimp only [Matrix.transpose_apply, evalRealGate, Matrix.of_apply]
      have hiff : s = (RealGate.gateCNOT c t hct).classicalAct s' ↔
          s' = (RealGate.gateCNOT c t hct).classicalAct s := by
        constructor <;> (rintro rfl; exact (RealGate.classicalAct_invol _ _).symm)
      by_cases h : s' = (RealGate.gateCNOT c t hct).classicalAct s
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  | gateToffoli c₁ c₂ t h1t h2t =>
      ext s' s; dsimp only [Matrix.transpose_apply, evalRealGate, Matrix.of_apply]
      have hiff : s = (RealGate.gateToffoli c₁ c₂ t h1t h2t).classicalAct s' ↔
          s' = (RealGate.gateToffoli c₁ c₂ t h1t h2t).classicalAct s := by
        constructor <;> (rintro rfl; exact (RealGate.classicalAct_invol _ _).symm)
      by_cases h : s' = (RealGate.gateToffoli c₁ c₂ t h1t h2t).classicalAct s
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

lemma evalRealGate_sq_one {q : ℕ} (g : RealGate q) :
    evalRealGate g * evalRealGate g = 1 := by
  cases g with
  | gateH t =>
      ext s' s
      rw [Matrix.mul_apply, Matrix.one_apply]
      dsimp only [evalRealGate, Matrix.of_apply]
      by_cases hrest : ∀ i : Fin q, i ≠ t → s' i = s i
      · let sF := Function.update s t false
        let sT := Function.update s t true
        have hne : sF ≠ sT := fun h => by
          have := congrFun h t; simp [sF, sT] at this
        have hsupp : ∀ u : Fin q → Bool, u ∉ ({sF, sT} : Finset (Fin q → Bool)) →
            (if ∀ i, i ≠ t → s' i = u i then (((Real.sqrt 2)⁻¹ * bitPairSign (s' t) (u t) : ℝ) : ℂ) else 0) *
            (if ∀ i, i ≠ t → u i = s i then (((Real.sqrt 2)⁻¹ * bitPairSign (u t) (s t) : ℝ) : ℂ) else 0) = 0 := by
          intro u hu
          have hnot : ¬ (∀ i, i ≠ t → u i = s i) := by
            intro hall; apply hu
            simp only [Finset.mem_insert, Finset.mem_singleton]
            cases hut : u t
            · left; funext i; by_cases hi : i = t
              · subst hi; simp [sF, hut]
              · simp [sF, hi, hall i hi]
            · right; funext i; by_cases hi : i = t
              · subst hi; simp [sT, hut]
              · simp [sT, hi, hall i hi]
          rw [ite_eq_right hnot, mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ {sF, sT}) (fun u _ hu => hsupp u hu),
          Finset.sum_pair hne]
        have hF1 : ∀ i, i ≠ t → s' i = sF i := fun i hi => by simp [sF, hi, hrest i hi]
        have hF2 : ∀ i, i ≠ t → sF i = s i := fun i hi => by simp [sF, hi]
        have hT1 : ∀ i, i ≠ t → s' i = sT i := fun i hi => by simp [sT, hi, hrest i hi]
        have hT2 : ∀ i, i ≠ t → sT i = s i := fun i hi => by simp [sT, hi]
        rw [ite_eq_left hF1, ite_eq_left hF2, ite_eq_left hT1, ite_eq_left hT2]
        have hsFt : sF t = false := by simp [sF]
        have hsTt : sT t = true := by simp [sT]
        rw [hsFt, hsTt, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
        have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
        have hval : (Real.sqrt 2)⁻¹ * bitPairSign (s' t) false * ((Real.sqrt 2)⁻¹ * bitPairSign false (s t)) +
            (Real.sqrt 2)⁻¹ * bitPairSign (s' t) true * ((Real.sqrt 2)⁻¹ * bitPairSign true (s t)) =
            if s' t = s t then 1 else 0 := by
          cases s' t <;> cases s t <;> simp [bitPairSign] <;> nlinarith [hsq2]
        rw [hval]
        have heq_iff : s' = s ↔ s' t = s t :=
          ⟨fun h => congrFun h t, fun ht => funext fun i => if hi : i = t then hi ▸ ht else hrest i hi⟩
        by_cases hst : s' t = s t
        · rw [ite_eq_left hst, ite_eq_left (heq_iff.mpr hst), Complex.ofReal_one]
        · rw [ite_eq_right hst, ite_eq_right (fun h => hst (heq_iff.mp h)), Complex.ofReal_zero]
      · have hne : s' ≠ s := fun h => hrest (fun i _ => congrFun h i)
        rw [ite_eq_right hne]
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases h1 : ∀ i, i ≠ t → s' i = u i
        · have h2 : ¬ (∀ i, i ≠ t → u i = s i) := fun h2 => hrest (fun i hi => (h1 i hi).trans (h2 i hi))
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
  | gateZ t =>
      ext s' s
      dsimp only [evalRealGate]
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases h : s' = s
      · rw [ite_eq_left h, ite_eq_left h]
        cases s' t <;> norm_num
      · rw [ite_eq_right h, ite_eq_right h]
  | gateX t | gateCNOT _ _ _ | gateToffoli _ _ _ _ _ =>
      ext s' s
      rw [Matrix.mul_apply, Matrix.one_apply]
      dsimp only [evalRealGate, Matrix.of_apply]
      rw [Finset.sum_eq_single (RealGate.classicalAct _ s)]
      · rw [ite_eq_left rfl, mul_one, RealGate.classicalAct_invol]
      · intro u _ hu; rw [ite_eq_right hu, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Left-to-right unitary evaluation of a circuit `List (RealGate q)` on `Fin q → Bool`
    (`evalRealCircuit (g :: gs) = evalRealCircuit gs * evalRealGate g`, so gates execute in list order). -/
def evalRealCircuit {q : ℕ} : List (RealGate q) → Matrix (Fin q → Bool) (Fin q → Bool) ℂ
  | [] => 1
  | g :: gs => evalRealCircuit gs * evalRealGate g

lemma evalRealCircuit_append {q : ℕ} (L₁ L₂ : List (RealGate q)) :
    evalRealCircuit (L₁ ++ L₂) = evalRealCircuit L₂ * evalRealCircuit L₁ := by
  induction L₁ with
  | nil => simp [evalRealCircuit]
  | cons g gs ih => simp [evalRealCircuit, ih, Matrix.mul_assoc]

lemma evalRealCircuit_real {q : ℕ} (L : List (RealGate q)) (s' s : Fin q → Bool) :
    (evalRealCircuit L s' s).im = 0 := by
  induction L generalizing s' s with
  | nil =>
      dsimp only [evalRealCircuit, Matrix.one_apply]; split_ifs <;> simp
  | cons g gs ih =>
      simp only [evalRealCircuit, Matrix.mul_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun u _ => ?_
      simp [Complex.mul_im, ih s' u, evalRealGate_real g u s]

lemma evalRealCircuit_transpose_mul_self {q : ℕ} (L : List (RealGate q)) :
    (evalRealCircuit L)ᵀ * evalRealCircuit L = 1 := by
  induction L with
  | nil => simp [evalRealCircuit]
  | cons g gs ih =>
      simp only [evalRealCircuit, Matrix.transpose_mul]
      calc
        (evalRealGate g)ᵀ * (evalRealCircuit gs)ᵀ * (evalRealCircuit gs * evalRealGate g)
          = (evalRealGate g)ᵀ * ((evalRealCircuit gs)ᵀ * evalRealCircuit gs) * evalRealGate g := by
            simp [Matrix.mul_assoc]
        _ = evalRealGate g * evalRealGate g := by
            rw [ih, Matrix.mul_one, evalRealGate_transpose]
        _ = 1 := evalRealGate_sq_one g

/-- Left-to-right classical state transition of a list of classical gates. -/
def evalClassicalList {q : ℕ} : List (RealGate q) → (Fin q → Bool) → (Fin q → Bool)
  | [], s => s
  | g :: gs, s => evalClassicalList gs (g.classicalAct s)

lemma evalClassicalList_append {q : ℕ} (L₁ L₂ : List (RealGate q)) (s : Fin q → Bool) :
    evalClassicalList (L₁ ++ L₂) s = evalClassicalList L₂ (evalClassicalList L₁ s) := by
  induction L₁ generalizing s with
  | nil => rfl
  | cons g gs ih => exact ih (g.classicalAct s)

lemma evalClassicalList_reverse {q : ℕ} (L : List (RealGate q)) (s : Fin q → Bool) :
    evalClassicalList L.reverse (evalClassicalList L s) = s := by
  induction L generalizing s with
  | nil => rfl
  | cons g gs ih =>
      rw [List.reverse_cons]
      change evalClassicalList (gs.reverse ++ [g]) (evalClassicalList gs (g.classicalAct s)) = s
      rw [evalClassicalList_append, ih]
      exact g.classicalAct_invol s

lemma evalRealCircuit_of_classical {q : ℕ} (L : List (RealGate q))
    (hL : ∀ g ∈ L, g.isClassical) :
    evalRealCircuit L = Matrix.of fun s' s => if s' = evalClassicalList L s then 1 else 0 := by
  induction L with
  | nil =>
      ext s' s
      rw [evalRealCircuit, Matrix.one_apply, Matrix.of_apply]
      rfl
  | cons g gs ih =>
      have hg : g.isClassical := hL g (by simp)
      have hgs : ∀ g' ∈ gs, g'.isClassical := fun g' hg' => hL g' (by simp [hg'])
      rw [evalRealCircuit, ih hgs, evalRealGate_classical g hg]
      ext s' s
      rw [Matrix.mul_apply, Matrix.of_apply]
      dsimp only [Matrix.of_apply, evalClassicalList]
      rw [Finset.sum_eq_single (g.classicalAct s)]
      · rw [ite_eq_left rfl, mul_one]; rfl
      · intro u _ hu; rw [ite_eq_right hu, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Compute-phase-uncompute circuit `L ++ [gateZ q_out] ++ L.reverse` implements the exact diagonal
    sign matrix `s ↦ (if (evalClassicalList L s) q_out then -1 else 1) • |s⟩`! -/
lemma evalRealCircuit_phase_uncompute {q : ℕ} (L : List (RealGate q))
    (hL : ∀ g ∈ L, g.isClassical) (q_out : Fin q) :
    evalRealCircuit (L ++ [RealGate.gateZ q_out] ++ L.reverse) =
      Matrix.diagonal (fun s : Fin q → Bool =>
        if (evalClassicalList L s) q_out then (-1 : ℂ) else 1) := by
  have hrev : ∀ g ∈ L.reverse, g.isClassical := fun g hg => hL g (List.mem_reverse.mp hg)
  rw [evalRealCircuit_append, evalRealCircuit_append]
  have hZ : evalRealCircuit [RealGate.gateZ q_out] =
      Matrix.diagonal (fun s => if s q_out then (-1 : ℂ) else 1) := by
    rw [evalRealCircuit, evalRealCircuit, Matrix.one_mul]; rfl
  rw [hZ, evalRealCircuit_of_classical L hL, evalRealCircuit_of_classical L.reverse hrev]
  ext s' s
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (evalClassicalList L s)]
  · rw [Matrix.diagonal_mul]
    dsimp only [Matrix.of_apply]
    rw [ite_eq_left rfl, mul_one, evalClassicalList_reverse L s]
    by_cases hs : s' = s
    · subst hs; simp
    · simp [hs]
  · intro u _ hu
    rw [Matrix.diagonal_mul]
    dsimp only [Matrix.of_apply]
    rw [ite_eq_right hu, mul_zero, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Layer of single-qubit Hadamard gates on qubits `0 .. l - 1` of a `Q`-qubit register (`l ≤ Q`). -/
def hadamardLayer {l Q : ℕ} (hlQ : l ≤ Q) : List (RealGate Q) :=
  (List.finRange l).map (fun r => RealGate.gateH ⟨r.val, lt_of_lt_of_le r.isLt hlQ⟩)

lemma hadamardLayer_length {l Q : ℕ} (hlQ : l ≤ Q) : (hadamardLayer hlQ).length = l := by
  simp [hadamardLayer]

/-- Exact action of `hadamardLayer` on qubits `0 .. l - 1`: tensor product `H^{⊗ l}` on the first `l`
    qubits and identity on all ancilla qubits `l .. Q - 1`. -/
lemma evalRealCircuit_hadamardLayer {l Q : ℕ} (hlQ : l ≤ Q) (s' s : Fin Q → Bool) :
    evalRealCircuit (hadamardLayer hlQ) s' s =
      if (∀ i : Fin Q, l ≤ i.val → s' i = s i) then
        (((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ *
          ∏ r : Fin l, bitPairSign (s' ⟨r.val, lt_of_lt_of_le r.isLt hlQ⟩)
            (s ⟨r.val, lt_of_lt_of_le r.isLt hlQ⟩) : ℝ) : ℂ)
      else 0 := by
  -- Induct on prefix length `m ≤ l`.
  have hprefix : ∀ (m : ℕ) (hm : m ≤ Q) (s' s : Fin Q → Bool),
      evalRealCircuit ((List.finRange m).map (fun r => RealGate.gateH ⟨r.val, lt_of_lt_of_le r.isLt hm⟩)) s' s =
        if (∀ i : Fin Q, m ≤ i.val → s' i = s i) then
          (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ *
            ∏ r : Fin m, bitPairSign (s' ⟨r.val, lt_of_lt_of_le r.isLt hm⟩)
              (s ⟨r.val, lt_of_lt_of_le r.isLt hm⟩) : ℝ) : ℂ)
        else 0 := by
    intro m
    induction m with
    | zero =>
        intro hm s' s
        simp only [List.finRange_zero, List.map_nil, evalRealCircuit, Matrix.one_apply, pow_zero,
          Nat.cast_one, Real.sqrt_one, inv_one, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
          Complex.ofReal_one]
        have hiff : s' = s ↔ ∀ i : Fin Q, 0 ≤ i.val → s' i = s i :=
          ⟨fun h i _ => congrFun h i, fun h => funext fun i => h i (Nat.zero_le _)⟩
        by_cases h : s' = s
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
    | succ m ih =>
        intro hm s' s
        have hm' : m ≤ Q := Nat.le_of_succ_le hm
        have hlist : (List.finRange (m + 1)).map (fun r => RealGate.gateH ⟨r.val, lt_of_lt_of_le r.isLt hm⟩) =
            (List.finRange m).map (fun r => RealGate.gateH ⟨r.val, lt_of_lt_of_le r.isLt hm'⟩) ++
              [RealGate.gateH ⟨m, hm⟩] := by
          rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
          rfl
        rw [hlist, evalRealCircuit_append]
        have hlast : evalRealCircuit [RealGate.gateH ⟨m, hm⟩] = evalRealGate (RealGate.gateH ⟨m, hm⟩) := by
          simp [evalRealCircuit]
        rw [hlast, Matrix.mul_apply]
        -- Only `u = Function.update s' ⟨m, hm⟩ (s ⟨m, hm⟩)` can contribute!
        let u₀ : Fin Q → Bool := Function.update s' ⟨m, hm⟩ (s ⟨m, hm⟩)
        rw [Finset.sum_eq_single u₀]
        · rw [ih hm' u₀ s]
          dsimp only [evalRealGate, Matrix.of_apply]
          have h1 : ∀ i : Fin Q, i ≠ ⟨m, hm⟩ → s' i = u₀ i := fun i hi => by simp [u₀, hi]
          rw [ite_eq_left h1]
          have hcond_iff : (∀ i : Fin Q, m ≤ i.val → u₀ i = s i) ↔ (∀ i : Fin Q, m + 1 ≤ i.val → s' i = s i) := by
            constructor
            · intro h i hi
              have hne : i ≠ ⟨m, hm⟩ := fun heq => by subst heq; dsimp only at hi; omega
              have := h i (by omega)
              simpa [u₀, hne] using this
            · intro h i hi
              by_cases him : i = ⟨m, hm⟩
              · subst him; simp [u₀]
              · have hgt : m + 1 ≤ i.val := by
                  have : i.val ≠ m := fun hv => him (Fin.ext hv)
                  omega
                simp [u₀, him, h i hgt]
          by_cases htail : ∀ i : Fin Q, m + 1 ≤ i.val → s' i = s i
          · rw [ite_eq_left (hcond_iff.mpr htail), ite_eq_left htail]
            rw [← Complex.ofReal_mul]
            congr 1
            have hu₀m : u₀ ⟨m, hm⟩ = s ⟨m, hm⟩ := by simp [u₀]
            rw [hu₀m, Fin.prod_univ_castSucc]
            have hprod_eq : (∏ r : Fin m, bitPairSign (u₀ ⟨r.val, lt_of_lt_of_le r.isLt hm'⟩)
                (s ⟨r.val, lt_of_lt_of_le r.isLt hm'⟩)) =
                ∏ r : Fin m, bitPairSign (s' ⟨r.val, lt_of_lt_of_le r.isLt hm'⟩)
                  (s ⟨r.val, lt_of_lt_of_le r.isLt hm'⟩) := by
              refine Finset.prod_congr rfl fun r _ => ?_
              have hne : (⟨r.val, lt_of_lt_of_le r.isLt hm'⟩ : Fin Q) ≠ ⟨m, hm⟩ := by
                intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
              simp [u₀, hne]
            rw [hprod_eq]
            have hsqrt : (Real.sqrt 2)⁻¹ * (Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ =
                (Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ))⁻¹ := by
              rw [← mul_inv, ← Real.sqrt_mul (by norm_num)]
              congr 2; push_cast; ring
            calc
              (Real.sqrt 2)⁻¹ * bitPairSign (s' ⟨m, hm⟩) (s ⟨m, hm⟩) *
                  ((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ *
                    ∏ r : Fin m, bitPairSign (s' ⟨r.val, lt_of_lt_of_le r.isLt hm'⟩)
                      (s ⟨r.val, lt_of_lt_of_le r.isLt hm'⟩))
                = ((Real.sqrt 2)⁻¹ * (Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹) *
                    ((∏ r : Fin m, bitPairSign (s' ⟨r.val, lt_of_lt_of_le r.isLt hm'⟩)
                      (s ⟨r.val, lt_of_lt_of_le r.isLt hm'⟩)) *
                    bitPairSign (s' ⟨m, hm⟩) (s ⟨m, hm⟩)) := by ring
              _ = _ := by rw [hsqrt]; rfl
          · rw [ite_eq_right (fun h => htail (hcond_iff.mp h)), ite_eq_right htail, mul_zero]
        · intro u _ hu
          rw [ih hm' u s]
          dsimp only [evalRealGate, Matrix.of_apply]
          by_cases h1 : ∀ i : Fin Q, i ≠ ⟨m, hm⟩ → s' i = u i
          · by_cases h2 : ∀ i : Fin Q, m ≤ i.val → u i = s i
            · exfalso; apply hu; funext i
              by_cases him : i = ⟨m, hm⟩
              · subst him; simp [u₀, h2 ⟨m, hm⟩ le_rfl]
              · simp [u₀, him, (h1 i him).symm]
            · rw [ite_eq_right h2, mul_zero]
          · rw [ite_eq_right h1, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
  exact hprefix l hlQ s' s

/-- Qubit count for the explicit reversible Horner circuit of `O_c = U_c H^{⊗ l} U_c`:
    `l` data qubits + `(4k + 1) * l` accumulator ancillas + `(2l - 1)` convolution scratch + `1` phase qubit. -/
def hornerQubits (l k : ℕ) : ℕ := l + (4 * k + 1) * l + (2 * l - 1) + 1

private lemma hornerQubits_data_lt (l k : ℕ) (r : Fin l) : r.val < hornerQubits l k := by
  dsimp only [hornerQubits]; omega

private lemma hornerQubits_acc_lt (l k : ℕ) (j : Fin (4 * k + 1)) (r : Fin l) :
    l + j.val * l + r.val < hornerQubits l k := by
  dsimp only [hornerQubits]
  have h1 : j.val * l + r.val < (4 * k + 1) * l := by
    have hj : j.val + 1 ≤ 4 * k + 1 := j.isLt
    calc
      j.val * l + r.val < j.val * l + l := Nat.add_lt_add_left r.isLt _
      _ = (j.val + 1) * l := by ring
      _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l hj
  omega

private lemma hornerQubits_conv_lt (l k : ℕ) (t : Fin (2 * l - 1)) :
    l + (4 * k + 1) * l + t.val < hornerQubits l k := by
  dsimp only [hornerQubits]; omega

private lemma hornerQubits_phase_lt (l k : ℕ) :
    l + (4 * k + 1) * l + (2 * l - 1) < hornerQubits l k := by
  dsimp only [hornerQubits]; omega

/-- Index helpers for the Horner circuit registers. -/
def hqData (l k : ℕ) (r : Fin l) : Fin (hornerQubits l k) := ⟨r.val, hornerQubits_data_lt l k r⟩
def hqAcc (l k : ℕ) (j : Fin (4 * k + 1)) (r : Fin l) : Fin (hornerQubits l k) :=
  ⟨l + j.val * l + r.val, hornerQubits_acc_lt l k j r⟩
def hqConv (l k : ℕ) (t : Fin (2 * l - 1)) : Fin (hornerQubits l k) :=
  ⟨l + (4 * k + 1) * l + t.val, hornerQubits_conv_lt l k t⟩
def hqPhase (l k : ℕ) : Fin (hornerQubits l k) :=
  ⟨l + (4 * k + 1) * l + (2 * l - 1), hornerQubits_phase_lt l k⟩

/-- Binary convolution Toffoli block: XORs `∑_{i+j=t} s(src1 i) ∧ s(src2 j)` into `conv t`
    using exactly `l^2` Toffoli gates (`app_batch.tex:133–136`). -/
def convToffoliGates (l k : ℕ) (j : Fin (4 * k)) : List (RealGate (hornerQubits l k)) :=
  (List.finRange l).flatMap fun r₁ =>
    (List.finRange l).map fun r₂ =>
      RealGate.gateToffoli
        (hqData l k r₁)
        (hqAcc l k ⟨j.val, by omega⟩ r₂)
        (hqConv l k ⟨r₁.val + r₂.val, by omega⟩)
        (by intro h; have := congrArg Fin.val h; dsimp [hqData, hqConv] at this; omega)
        (by
          intro h; have := congrArg Fin.val h; dsimp [hqAcc, hqConv] at this
          have h1 : j.val * l + r₂.val < (4 * k + 1) * l := by
            calc j.val * l + r₂.val < j.val * l + l := Nat.add_lt_add_left r₂.isLt _
              _ = (j.val + 1) * l := by ring
              _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l (by omega)
          omega)

lemma convToffoliGates_length (l k : ℕ) (j : Fin (4 * k)) :
    (convToffoliGates l k j).length = l * l := by
  simp [convToffoliGates, List.length_flatMap]

lemma convToffoliGates_classical (l k : ℕ) (j : Fin (4 * k)) :
    ∀ g ∈ convToffoliGates l k j, g.isClassical := by
  intro g hg
  simp only [convToffoliGates, List.mem_flatMap, List.mem_map] at hg
  rcases hg with ⟨_, _, _, _, rfl⟩
  trivial

/-- Linear reduction CNOT block: XORs the power-basis reduction of `conv` into `acc[j + 1]`
    using at most `l * (2l - 1)` CNOT gates (`app_batch.tex:133–136`). -/
def reduceCNOTGates {l : ℕ} (hl : 0 < l) (k : ℕ) (j : Fin (4 * k)) :
    List (RealGate (hornerQubits l k)) :=
  (List.finRange (2 * l - 1)).flatMap fun t =>
    ((List.finRange l).filter (fun r =>
        zmod2EquivBool (galoisCoords hl ((galoisPowerBasis hl).gen ^ t.val) r))).map fun r =>
      RealGate.gateCNOT
        (hqConv l k t)
        (hqAcc l k ⟨j.val + 1, by omega⟩ r)
        (by
          intro h; have := congrArg Fin.val h; dsimp [hqConv, hqAcc] at this
          have h1 : (j.val + 1) * l + r.val < (4 * k + 1) * l := by
            calc (j.val + 1) * l + r.val < (j.val + 1) * l + l := Nat.add_lt_add_left r.isLt _
              _ = (j.val + 2) * l := by ring
              _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l (by omega)
          omega)

lemma reduceCNOTGates_length_le {l : ℕ} (hl : 0 < l) (k : ℕ) (j : Fin (4 * k)) :
    (reduceCNOTGates hl k j).length ≤ (2 * l - 1) * l := by
  dsimp only [reduceCNOTGates]
  rw [List.length_flatMap]
  have aux : ∀ (xs : List (Fin (2 * l - 1))) (f : Fin (2 * l - 1) → ℕ),
      (∀ x ∈ xs, f x ≤ l) → (xs.map f).sum ≤ (xs.map (fun _ => l)).sum := by
    intro xs f hf
    induction xs with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hf a (by simp)) (ih fun x hx => hf x (by simp [hx]))
  have h1 := aux (List.finRange (2 * l - 1))
    (fun t => (((List.finRange l).filter (fun r =>
      zmod2EquivBool (galoisCoords hl ((galoisPowerBasis hl).gen ^ t.val) r))).map
      (fun r => RealGate.gateCNOT (hqConv l k t) (hqAcc l k ⟨j.val + 1, by omega⟩ r)
        (by
          intro h; have := congrArg Fin.val h; dsimp [hqConv, hqAcc] at this
          have h1 : (j.val + 1) * l + r.val < (4 * k + 1) * l := by
            calc (j.val + 1) * l + r.val < (j.val + 1) * l + l := Nat.add_lt_add_left r.isLt _
              _ = (j.val + 2) * l := by ring
              _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l (by omega)
          omega))).length)
    (fun t _ => by rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp))
  exact h1.trans (by simp)

lemma reduceCNOTGates_classical {l : ℕ} (hl : 0 < l) (k : ℕ) (j : Fin (4 * k)) :
    ∀ g ∈ reduceCNOTGates hl k j, g.isClassical := by
  intro g hg
  simp only [reduceCNOTGates, List.mem_flatMap, List.mem_map] at hg
  rcases hg with ⟨_, _, _, _, rfl⟩
  trivial

/-- Constant-addition X-gate block: XORs `c_{4k - 1 - j}` into `acc[j + 1]` using `≤ l` X gates. -/
def addConstXGates {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) (j : Fin (4 * k)) :
    List (RealGate (hornerQubits l k)) :=
  ((List.finRange l).filter (fun r => galoisToBits hl (c ⟨4 * k - 1 - j.val, by omega⟩) r)).map
    fun r => RealGate.gateX (hqAcc l k ⟨j.val + 1, by omega⟩ r)

lemma addConstXGates_length_le {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l)
    (j : Fin (4 * k)) : (addConstXGates hl c j).length ≤ l := by
  dsimp only [addConstXGates]
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

lemma addConstXGates_classical {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l)
    (j : Fin (4 * k)) : ∀ g ∈ addConstXGates hl c j, g.isClassical := by
  intro g hg
  simp only [addConstXGates, List.mem_map] at hg
  rcases hg with ⟨_, _, rfl⟩
  trivial

/-- One complete reversible Horner step `acc[j + 1] := x * acc[j] + c[4k - 1 - j]`, leaving `conv = 0`. -/
def hornerStepGates {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) (j : Fin (4 * k)) :
    List (RealGate (hornerQubits l k)) :=
  convToffoliGates l k j ++ reduceCNOTGates hl k j ++ (convToffoliGates l k j).reverse ++
    addConstXGates hl c j

lemma hornerStepGates_length_le {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l)
    (j : Fin (4 * k)) : (hornerStepGates hl c j).length ≤ 4 * l * l + l := by
  dsimp only [hornerStepGates]
  simp only [List.length_append, List.length_reverse, convToffoliGates_length]
  have h1 := reduceCNOTGates_length_le hl k j
  have h2 := addConstXGates_length_le hl c j
  have h3 : (2 * l - 1) * l ≤ 2 * l * l := Nat.mul_le_mul_right l (by omega)
  nlinarith

lemma hornerStepGates_classical {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l)
    (j : Fin (4 * k)) : ∀ g ∈ hornerStepGates hl c j, g.isClassical := by
  intro g hg
  simp only [hornerStepGates, List.mem_append, List.mem_reverse] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · exact convToffoliGates_classical l k j g hg
  · exact reduceCNOTGates_classical hl k j g hg
  · exact convToffoliGates_classical l k j g hg
  · exact addConstXGates_classical hl c j g hg

/-- Linear parity CNOTs writing `galoisBitCoord hl (acc[4k])` into `hqPhase l k`. -/
def bitCoordCNOTGates {l : ℕ} (hl : 0 < l) (k : ℕ) : List (RealGate (hornerQubits l k)) :=
  ((List.finRange l).filter (bitCoordMask hl)).map fun r =>
    RealGate.gateCNOT
      (hqAcc l k ⟨4 * k, by omega⟩ r)
      (hqPhase l k)
      (by
        intro h; have := congrArg Fin.val h; dsimp [hqAcc, hqPhase] at this
        have h1 : 4 * k * l + r.val < (4 * k + 1) * l := by
          calc 4 * k * l + r.val < 4 * k * l + l := Nat.add_lt_add_left r.isLt _
            _ = (4 * k + 1) * l := by ring
        omega)

lemma bitCoordCNOTGates_length_le {l : ℕ} (hl : 0 < l) (k : ℕ) :
    (bitCoordCNOTGates hl k).length ≤ l := by
  dsimp only [bitCoordCNOTGates]
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

lemma bitCoordCNOTGates_classical {l : ℕ} (hl : 0 < l) (k : ℕ) :
    ∀ g ∈ bitCoordCNOTGates hl k, g.isClassical := by
  intro g hg
  simp only [bitCoordCNOTGates, List.mem_map] at hg
  rcases hg with ⟨_, _, rfl⟩
  trivial

/-- Full forward classical Horner evaluation circuit: computes `acc[4k] = polyEval c x` and XORs
    `galoisBitCoord hl (polyEval c x)` into `hqPhase l k`. -/
def hornerComputeGates {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) :
    List (RealGate (hornerQubits l k)) :=
  ((List.finRange (4 * k)).flatMap (hornerStepGates hl c)) ++ bitCoordCNOTGates hl k

lemma hornerComputeGates_classical {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) :
    ∀ g ∈ hornerComputeGates hl c, g.isClassical := by
  intro g hg
  simp only [hornerComputeGates, List.mem_append, List.mem_flatMap] at hg
  rcases hg with ⟨j, _, hg⟩ | hg
  · exact hornerStepGates_classical hl c j g hg
  · exact bitCoordCNOTGates_classical hl k g hg

lemma hornerComputeGates_length_le {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) :
    (hornerComputeGates hl c).length ≤ 4 * k * (4 * l * l + l) + l := by
  dsimp only [hornerComputeGates]
  rw [List.length_append, List.length_flatMap]
  have h1 : ((List.finRange (4 * k)).map (fun j => (hornerStepGates hl c j).length)).sum ≤
      4 * k * (4 * l * l + l) := by
    have aux : ∀ (xs : List (Fin (4 * k))) (f : Fin (4 * k) → ℕ),
        (∀ x ∈ xs, f x ≤ 4 * l * l + l) → (xs.map f).sum ≤ xs.length * (4 * l * l + l) := by
      intro xs f hf
      induction xs with
      | nil => simp
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have ha := hf a (by simp)
          have has := ih fun x hx => hf x (by simp [hx])
          nlinarith
    have := aux (List.finRange (4 * k)) (fun j => (hornerStepGates hl c j).length)
      (fun j _ => hornerStepGates_length_le hl c j)
    simpa using this
  have h2 := bitCoordCNOTGates_length_le hl k
  omega

/-- Complete explicit real elementary circuit for `U_c`: compute → `Z(q_phase)` → uncompute. -/
def polyDiagCircuit {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) :
    List (RealGate (hornerQubits l k)) :=
  hornerComputeGates hl c ++ [RealGate.gateZ (hqPhase l k)] ++ (hornerComputeGates hl c).reverse

/-- Complete explicit real elementary circuit for the involution `O_c = U_c H^{⊗ l} U_c`. -/
def realInvolutionCircuit {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) :
    List (RealGate (hornerQubits l k)) :=
  polyDiagCircuit hl c ++
    hadamardLayer (show l ≤ hornerQubits l k by dsimp [hornerQubits]; omega) ++
    polyDiagCircuit hl c

/-- Explicit gate-count bound `O(k l^2)` on `realInvolutionCircuit hl c` (`app_batch.tex:75, 133`). -/
theorem realInvolutionCircuit_length_le {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) :
    (realInvolutionCircuit hl c).length ≤ 64 * k * l ^ 2 + 16 * k * l + 5 * l + 2 := by
  dsimp only [realInvolutionCircuit, polyDiagCircuit]
  simp only [List.length_append, List.length_singleton, List.length_reverse, hadamardLayer_length]
  have h := hornerComputeGates_length_le hl c
  nlinarith

/-- Auxiliary: folding XOR-target gates over a list flips only the target qubits. -/
private lemma evalClassicalList_targets {q : ℕ} (L : List (RealGate q))
    (P : Fin q → Prop) (hP : ∀ g ∈ L, match g with
      | .gateX t => ¬ P t
      | .gateCNOT _ t _ => ¬ P t
      | .gateToffoli _ _ t _ _ => ¬ P t
      | _ => True)
    (s : Fin q → Bool) (i : Fin q) (hi : P i) :
    evalClassicalList L s i = s i := by
  induction L generalizing s with
  | nil => rfl
  | cons g gs ih =>
      have hg := hP g (by simp)
      have hgs : ∀ g' ∈ gs, match g' with
          | .gateX t => ¬ P t
          | .gateCNOT _ t _ => ¬ P t
          | .gateToffoli _ _ t _ _ => ¬ P t
          | _ => True := fun g' hg' => hP g' (by simp [hg'])
      rw [evalClassicalList, ih hgs]
      cases g with
      | gateH _ => rfl
      | gateZ _ => rfl
      | gateX t =>
          have hne : i ≠ t := fun h => hg (h ▸ hi)
          simp [RealGate.classicalAct, hne]
      | gateCNOT c t hct =>
          have hne : i ≠ t := fun h => hg (h ▸ hi)
          simp [RealGate.classicalAct, hne]
      | gateToffoli c₁ c₂ t h1t h2t =>
          have hne : i ≠ t := fun h => hg (h ▸ hi)
          simp [RealGate.classicalAct, hne]

/-- Auxiliary: folding XOR-bit gates `target t ↦ xor (s t) (b x)` when no gate modifies `b x`. -/
private lemma evalClassicalList_xor_fold {q : ℕ} {α : Type*} (xs : List α)
    (target : α → Fin q) (val : α → Bool) (gate : α → RealGate q)
    (hgate : ∀ a ∈ xs, ∀ s : Fin q → Bool,
      (gate a).classicalAct s = Function.update s (target a) (xor (s (target a)) (val a)))
    (s : Fin q → Bool) (i : Fin q) :
    zmod2EquivBool.symm (evalClassicalList (xs.map gate) s i) =
      zmod2EquivBool.symm (s i) +
        ((xs.filter (fun a => decide (target a = i))).map (fun a => zmod2EquivBool.symm (val a))).sum := by
  induction xs generalizing s with
  | nil => simp [evalClassicalList]
  | cons a as ih =>
      simp only [List.map_cons, evalClassicalList, List.filter_cons]
      rw [ih (fun b hb => hgate b (by simp [hb])), hgate a (by simp)]
      by_cases hti : target a = i
      · simp only [hti, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, Function.update_self,
          zmod2EquivBool_symm_xor]
        ring
      · simp only [hti, decide_false, Bool.false_eq_true, ↓reduceIte,
          Function.update_of_ne (Ne.symm hti)]

/-- Embed `x : GaloisField 2 l` into the first `l` qubits with all ancilla qubits set to `false`. -/
def embedClean {l k : ℕ} (hl : 0 < l) (x : GaloisField 2 l) : Fin (hornerQubits l k) → Bool :=
  fun i => if hi : i.val < l then galoisToBits hl x ⟨i.val, hi⟩ else false

/-- Horner partial accumulator after `m ≤ 4 * k` steps: `∑_{r < m} c_{4k - m + r} * x^r`. -/
def hornerPartial {l k : ℕ} (c : Fin (4 * k) → GaloisField 2 l) (x : GaloisField 2 l)
    (m : ℕ) (hm : m ≤ 4 * k) : GaloisField 2 l :=
  ∑ r : Fin m, c ⟨4 * k - m + r.val, by omega⟩ * x ^ r.val

lemma hornerPartial_zero {l k : ℕ} (c : Fin (4 * k) → GaloisField 2 l) (x : GaloisField 2 l) :
    hornerPartial c x 0 (Nat.zero_le _) = 0 := by
  simp [hornerPartial]

lemma hornerPartial_succ {l k : ℕ} (c : Fin (4 * k) → GaloisField 2 l) (x : GaloisField 2 l)
    (m : ℕ) (hm : m < 4 * k) :
    hornerPartial c x (m + 1) hm =
      x * hornerPartial c x m (Nat.le_of_lt hm) + c ⟨4 * k - 1 - m, by omega⟩ := by
  unfold hornerPartial
  rw [Fin.sum_univ_succ, Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hidx : (⟨4 * k - (m + 1) + r.succ.val, by omega⟩ : Fin (4 * k)) =
        ⟨4 * k - m + r.val, by omega⟩ := Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [hidx]
    simp only [Fin.val_succ, pow_succ]
    ring
  · have hidx : (⟨4 * k - (m + 1) + (0 : Fin (m + 1)).val, by omega⟩ : Fin (4 * k)) =
        ⟨4 * k - 1 - m, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, Fin.val_zero, pow_zero, mul_one]

lemma hornerPartial_full {l k : ℕ} (c : Fin (4 * k) → GaloisField 2 l) (x : GaloisField 2 l) :
    hornerPartial c x (4 * k) le_rfl = polyEval c x := by
  unfold hornerPartial polyEval
  refine Finset.sum_congr rfl fun r _ => ?_
  have hidx : (⟨4 * k - 4 * k + r.val, by omega⟩ : Fin (4 * k)) = r := Fin.ext (by dsimp; omega)
  rw [hidx]

/-- Helper: `flatMap` of pairwise-tagged nodup lists is nodup. -/
private lemma nodup_flatMap_pair {α β : Type*} (xs : List α) (ys : α → List β)
    (hxs : xs.Nodup) (hys : ∀ a ∈ xs, (ys a).Nodup) :
    (xs.flatMap fun a => (ys a).map fun b => (a, b)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
      simp only [List.flatMap_cons, List.nodup_append]
      rw [List.nodup_cons] at hxs
      refine ⟨(hys a (by simp)).map (fun _ _ h => (Prod.mk.inj h).2),
        ih hxs.2 (fun a' ha' => hys a' (by simp [ha'])), ?_⟩
      intro p₁ hp1 p₂ hp2 heq
      subst heq
      simp only [List.mem_map] at hp1
      simp only [List.mem_flatMap, List.mem_map] at hp2
      rcases hp1 with ⟨b₁, _, rfl⟩
      rcases hp2 with ⟨a', ha', b₂, _, heq⟩
      exact hxs.1 ((Prod.mk.inj heq).1 ▸ ha')

/-- Exact correctness of the classical reversible Horner circuit on `embedClean hl x`:
    after running `hornerComputeGates hl c`, qubit `hqPhase l k` holds `zmod2EquivBool (galoisBitCoord hl (polyEval c x))`! -/
theorem hornerComputeGates_correct {l k : ℕ} (hl : 0 < l)
    (c : Fin (4 * k) → GaloisField 2 l) (x : GaloisField 2 l) :
    evalClassicalList (hornerComputeGates hl c) (embedClean hl x) (hqPhase l k) =
      zmod2EquivBool (galoisBitCoord hl (polyEval c x)) := by
  -- Invariant after the first `m ≤ 4 * k` Horner steps:
  -- - `data` holds `x`
  -- - `acc[j]` holds `hornerPartial c x j` for all `j ≤ m`
  -- - `acc[j]` holds `0` for all `m < j ≤ 4k`
  -- - `conv` holds `0` and `phase` holds `false`.
  have hsteps : ∀ (m : ℕ) (hm : m ≤ 4 * k),
      let s := evalClassicalList
        (((List.finRange m).map (fun j => (⟨j.val, lt_of_lt_of_le j.isLt hm⟩ : Fin (4 * k)))).flatMap
          (hornerStepGates hl c))
        (embedClean hl x)
      (∀ r : Fin l, s (hqData l k r) = galoisToBits hl x r) ∧
      (∀ (j : Fin (4 * k + 1)) (hj : j.val ≤ m) (r : Fin l),
        s (hqAcc l k j r) = galoisToBits hl (hornerPartial c x j.val (hj.trans hm)) r) ∧
      (∀ (j : Fin (4 * k + 1)), m < j.val → ∀ r : Fin l, s (hqAcc l k j r) = false) ∧
      (∀ t : Fin (2 * l - 1), s (hqConv l k t) = false) ∧
      s (hqPhase l k) = false := by
    intro m
    induction m with
    | zero =>
        intro hm
        simp only [List.finRange_zero, List.map_nil, List.flatMap_nil, evalClassicalList]
        refine ⟨fun r => ?_, fun j hj r => ?_, fun j hj r => ?_, fun t => ?_, ?_⟩
        · simp [embedClean, hqData]
        · have hj0 : j.val = 0 := Nat.eq_zero_of_le_zero hj
          simp only [hj0, hornerPartial_zero, galoisToBits_apply, galoisCoords_zero,
            zmod2EquivBool_zero]
          dsimp only [embedClean, hqAcc]
          rw [dite_eq_right (by omega)]
        · dsimp only [embedClean, hqAcc]; rw [dite_eq_right (by omega)]
        · dsimp only [embedClean, hqConv]; rw [dite_eq_right (by omega)]
        · dsimp only [embedClean, hqPhase]; rw [dite_eq_right (by omega)]
    | succ m ih =>
        intro hm
        have hm' : m ≤ 4 * k := Nat.le_of_succ_le hm
        let j₀ : Fin (4 * k) := ⟨m, hm⟩
        set s₀ := evalClassicalList
          (((List.finRange m).map (fun j => (⟨j.val, lt_of_lt_of_le j.isLt hm'⟩ : Fin (4 * k)))).flatMap
            (hornerStepGates hl c))
          (embedClean hl x)
        have hih := ih hm'
        change (∀ r : Fin l, s₀ (hqData l k r) = galoisToBits hl x r) ∧
          (∀ (j : Fin (4 * k + 1)) (hj : j.val ≤ m) (r : Fin l),
            s₀ (hqAcc l k j r) = galoisToBits hl (hornerPartial c x j.val (hj.trans hm')) r) ∧
          (∀ (j : Fin (4 * k + 1)), m < j.val → ∀ r : Fin l, s₀ (hqAcc l k j r) = false) ∧
          (∀ t : Fin (2 * l - 1), s₀ (hqConv l k t) = false) ∧
          s₀ (hqPhase l k) = false at hih
        obtain ⟨hdata, hacc_le, hacc_gt, hconv0, hphase0⟩ := hih
        have hlist_eq : (((List.finRange (m + 1)).map
              (fun j => (⟨j.val, lt_of_lt_of_le j.isLt hm⟩ : Fin (4 * k)))).flatMap
              (hornerStepGates hl c)) =
            (((List.finRange m).map
              (fun j => (⟨j.val, lt_of_lt_of_le j.isLt hm'⟩ : Fin (4 * k)))).flatMap
              (hornerStepGates hl c)) ++ hornerStepGates hl c j₀ := by
          rw [List.finRange_succ_last, List.map_append, List.flatMap_append, List.map_map,
            List.map_singleton, List.flatMap_singleton]
          rfl
        dsimp only
        rw [hlist_eq, evalClassicalList_append]
        change let s := evalClassicalList (hornerStepGates hl c j₀) s₀; _
        -- Trace the 4 sub-blocks of `hornerStepGates hl c j₀` on `s₀`:
        -- (1) `s₁ = convToffoliGates` computes convolution into `conv`, leaves everything else unchanged.
        -- (2) `s₂ = reduceCNOTGates` computes `x * acc[m]` into `acc[m+1]`, leaves everything else unchanged.
        -- (3) `s₃ = convToffoliGates.reverse` uncomputes `conv` back to `0`!
        -- (4) `s₄ = addConstXGates` adds `c[4k - 1 - m]` into `acc[m+1]`!
        dsimp only [hornerStepGates]
        rw [evalClassicalList_append, evalClassicalList_append, evalClassicalList_append]
        set s₁ := evalClassicalList (convToffoliGates l k j₀) s₀
        set s₂ := evalClassicalList (reduceCNOTGates hl k j₀) s₁
        set s₃ := evalClassicalList (convToffoliGates l k j₀).reverse s₂
        set s₄ := evalClassicalList (addConstXGates hl c j₀) s₃
        -- Targets of `convToffoliGates` are strictly in `conv` (`≥ l + (4k+1)*l` and `< l + (4k+1)*l + (2l-1)`).
        have hs₁_nonconv : ∀ i : Fin (hornerQubits l k),
            (i.val < l + (4 * k + 1) * l ∨ l + (4 * k + 1) * l + (2 * l - 1) ≤ i.val) →
            s₁ i = s₀ i := by
          intro i hi
          refine evalClassicalList_targets (convToffoliGates l k j₀)
            (fun q => q.val < l + (4 * k + 1) * l ∨ l + (4 * k + 1) * l + (2 * l - 1) ≤ q.val)
            (fun g hg => ?_) s₀ i hi
          simp only [convToffoliGates, List.mem_flatMap, List.mem_map] at hg
          rcases hg with ⟨r₁, _, r₂, _, rfl⟩
          dsimp only [hqConv]; omega
        -- Targets of `reduceCNOTGates` are strictly in `acc[m+1]`.
        have hs₂_nonacc : ∀ i : Fin (hornerQubits l k),
            (i.val < l + (m + 1) * l ∨ l + (m + 1) * l + l ≤ i.val) → s₂ i = s₁ i := by
          intro i hi
          refine evalClassicalList_targets (reduceCNOTGates hl k j₀)
            (fun q => q.val < l + (m + 1) * l ∨ l + (m + 1) * l + l ≤ q.val)
            (fun g hg => ?_) s₁ i hi
          simp only [reduceCNOTGates, List.mem_flatMap, List.mem_map] at hg
          rcases hg with ⟨t, _, r, _, rfl⟩
          dsimp only [hqAcc, j₀]; omega
        -- Targets of `convToffoliGates.reverse` are strictly in `conv`.
        have hs₃_nonconv : ∀ i : Fin (hornerQubits l k),
            (i.val < l + (4 * k + 1) * l ∨ l + (4 * k + 1) * l + (2 * l - 1) ≤ i.val) →
            s₃ i = s₂ i := by
          intro i hi
          refine evalClassicalList_targets (convToffoliGates l k j₀).reverse
            (fun q => q.val < l + (4 * k + 1) * l ∨ l + (4 * k + 1) * l + (2 * l - 1) ≤ q.val)
            (fun g hg => ?_) s₂ i hi
          rw [List.mem_reverse] at hg
          simp only [convToffoliGates, List.mem_flatMap, List.mem_map] at hg
          rcases hg with ⟨r₁, _, r₂, _, rfl⟩
          dsimp only [hqConv]; omega
        -- Targets of `addConstXGates` are strictly in `acc[m+1]`.
        have hs₄_nonacc : ∀ i : Fin (hornerQubits l k),
            (i.val < l + (m + 1) * l ∨ l + (m + 1) * l + l ≤ i.val) → s₄ i = s₃ i := by
          intro i hi
          refine evalClassicalList_targets (addConstXGates hl c j₀)
            (fun q => q.val < l + (m + 1) * l ∨ l + (m + 1) * l + l ≤ q.val)
            (fun g hg => ?_) s₃ i hi
          simp only [addConstXGates, List.mem_map] at hg
          rcases hg with ⟨r, _, rfl⟩
          dsimp only [hqAcc, j₀]; omega
        -- Compute exact value of `s₁` on `conv t`!
        let accm : GaloisField 2 l := hornerPartial c x m hm'
        have hs₁_conv : ∀ t : Fin (2 * l - 1),
            zmod2EquivBool.symm (s₁ (hqConv l k t)) =
              ∑ p : Fin l × Fin l, if p.1.val + p.2.val = t.val then
                galoisCoords hl x p.1 * galoisCoords hl accm p.2 else 0 := by
          intro t
          let pairs : List (Fin l × Fin l) :=
            (List.finRange l).flatMap fun r₁ => (List.finRange l).map fun r₂ => (r₁, r₂)
          have hconv_eq : convToffoliGates l k j₀ = pairs.map (fun p =>
              RealGate.gateToffoli (hqData l k p.1) (hqAcc l k ⟨j₀.val, by omega⟩ p.2)
                (hqConv l k ⟨p.1.val + p.2.val, by omega⟩)
                (by intro h; have := congrArg Fin.val h; dsimp [hqData, hqConv] at this; omega)
                (by
                  intro h; have := congrArg Fin.val h; dsimp [hqAcc, hqConv, j₀] at this
                  have h1 : m * l + p.2.val < (4 * k + 1) * l := by
                    calc m * l + p.2.val < m * l + l := Nat.add_lt_add_left p.2.isLt _
                      _ = (m + 1) * l := by ring
                      _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l (by omega)
                  omega)) := by
            dsimp only [convToffoliGates, pairs]
            rw [List.map_flatMap]
            congr 1; funext r₁; rw [List.map_map]; rfl
          -- Every prefix of `convToffoliGates` preserves `hqData` and `hqAcc`!
          have hstep_fold : ∀ (ps : List (Fin l × Fin l)) (s : Fin (hornerQubits l k) → Bool),
              (∀ r : Fin l, s (hqData l k r) = galoisToBits hl x r) →
              (∀ r : Fin l, s (hqAcc l k ⟨j₀.val, by omega⟩ r) = galoisToBits hl accm r) →
              zmod2EquivBool.symm (evalClassicalList (ps.map fun p =>
                RealGate.gateToffoli (hqData l k p.1) (hqAcc l k ⟨j₀.val, by omega⟩ p.2)
                  (hqConv l k ⟨p.1.val + p.2.val, by omega⟩)
                  (by intro h; have := congrArg Fin.val h; dsimp [hqData, hqConv] at this; omega)
                  (by
                    intro h; have := congrArg Fin.val h; dsimp [hqAcc, hqConv, j₀] at this
                    have h1 : m * l + p.2.val < (4 * k + 1) * l := by
                      calc m * l + p.2.val < m * l + l := Nat.add_lt_add_left p.2.isLt _
                        _ = (m + 1) * l := by ring
                        _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l (by omega)
                    omega)) s (hqConv l k t)) =
              zmod2EquivBool.symm (s (hqConv l k t)) +
                ((ps.filter (fun p => decide (p.1.val + p.2.val = t.val))).map
                  (fun p => galoisCoords hl x p.1 * galoisCoords hl accm p.2)).sum := by
            intro ps
            induction ps with
            | nil => intro s _ _; simp [evalClassicalList]
            | cons p ps' ihp =>
                intro s hsd hsa
                simp only [List.map_cons, evalClassicalList, List.filter_cons]
                let gT := RealGate.gateToffoli (hqData l k p.1) (hqAcc l k ⟨j₀.val, by omega⟩ p.2)
                  (hqConv l k ⟨p.1.val + p.2.val, by omega⟩)
                  (by intro h; have := congrArg Fin.val h; dsimp [hqData, hqConv] at this; omega)
                  (by
                    intro h; have := congrArg Fin.val h; dsimp [hqAcc, hqConv, j₀] at this
                    have h1 : m * l + p.2.val < (4 * k + 1) * l := by
                      calc m * l + p.2.val < m * l + l := Nat.add_lt_add_left p.2.isLt _
                        _ = (m + 1) * l := by ring
                        _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l (by omega)
                    omega)
                have hsd' : ∀ r : Fin l, gT.classicalAct s (hqData l k r) = galoisToBits hl x r := by
                  intro r
                  have hne : hqData l k r ≠ hqConv l k ⟨p.1.val + p.2.val, by omega⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp [hqData, hqConv] at this; omega
                  simp [gT, RealGate.classicalAct, hne, hsd r]
                have hsa' : ∀ r : Fin l, gT.classicalAct s (hqAcc l k ⟨j₀.val, by omega⟩ r) =
                    galoisToBits hl accm r := by
                  intro r
                  have hne : hqAcc l k ⟨j₀.val, by omega⟩ r ≠ hqConv l k ⟨p.1.val + p.2.val, by omega⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp [hqAcc, hqConv, j₀] at this
                    have h1 : m * l + r.val < (4 * k + 1) * l := by
                      calc m * l + r.val < m * l + l := Nat.add_lt_add_left r.isLt _
                        _ = (m + 1) * l := by ring
                        _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l (by omega)
                    omega
                  simp [gT, RealGate.classicalAct, hne, hsa r]
                rw [ihp _ hsd' hsa']
                by_cases hp : p.1.val + p.2.val = t.val
                · have hqeq : hqConv l k ⟨p.1.val + p.2.val, by omega⟩ = hqConv l k t := by
                    ext; simp [hqConv, hp]
                  simp only [hp, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, gT,
                    RealGate.classicalAct, Function.update_self, hsd p.1, hsa p.2,
                    zmod2EquivBool_symm_xor, zmod2EquivBool_symm_and, galoisToBits_apply,
                    Equiv.symm_apply_apply]
                  ring
                · have hqne : hqConv l k t ≠ hqConv l k ⟨p.1.val + p.2.val, by omega⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp [hqConv] at this; omega
                  simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, gT,
                    RealGate.classicalAct, Function.update_of_ne hqne]
          have h0 : zmod2EquivBool.symm (s₀ (hqConv l k t)) = 0 := by rw [hconv0 t]; rfl
          change zmod2EquivBool.symm (evalClassicalList (convToffoliGates l k j₀) s₀ (hqConv l k t)) = _
          rw [hconv_eq, hstep_fold pairs s₀ hdata (fun r => hacc_le ⟨m, by omega⟩ le_rfl r), h0, zero_add]
          -- Convert list sum over `pairs` to `Finset.univ` sum over `Fin l × Fin l`.
          have hpairs_nodup : pairs.Nodup :=
            nodup_flatMap_pair (List.finRange l) (fun _ => List.finRange l)
              (List.nodup_finRange l) (fun _ _ => List.nodup_finRange l)
          have hpairs_mem : ∀ p : Fin l × Fin l, p ∈ pairs := by
            intro ⟨r₁, r₂⟩
            simp [pairs]
          rw [← List.sum_toFinset _ (hpairs_nodup.filter _)]
          have htoF : (pairs.filter (fun p => decide (p.1.val + p.2.val = t.val))).toFinset =
              Finset.univ.filter (fun p : Fin l × Fin l => p.1.val + p.2.val = t.val) := by
            ext p; simp [hpairs_mem p]
          rw [htoF, Finset.sum_filter]
        -- Compute exact value of `s₂` on `acc[m+1]`!
        have hs₂_accm1 : ∀ r : Fin l, s₂ (hqAcc l k ⟨m + 1, by omega⟩ r) =
            galoisToBits hl (x * accm) r := by
          intro r
          have h0 : zmod2EquivBool.symm (s₁ (hqAcc l k ⟨m + 1, by omega⟩ r)) = 0 := by
            have hlt : (hqAcc l k ⟨m + 1, by omega⟩ r).val < l + (4 * k + 1) * l := by
              dsimp only [hqAcc]
              have h1 : (m + 1) * l + r.val < (4 * k + 1) * l := by
                calc (m + 1) * l + r.val < (m + 1) * l + l := Nat.add_lt_add_left r.isLt _
                  _ = (m + 2) * l := by ring
                  _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l (by omega)
              omega
            rw [hs₁_nonconv _ (Or.inl hlt), hacc_gt ⟨m + 1, by omega⟩ (Nat.lt_succ_self m) r]; rfl
          -- Evaluate `reduceCNOTGates hl k j₀` on `s₁` at `hqAcc l k ⟨m + 1, _⟩ r`:
          let redPairs : List (Fin (2 * l - 1) × Fin l) :=
            (List.finRange (2 * l - 1)).flatMap fun t =>
              ((List.finRange l).filter (fun r' =>
                zmod2EquivBool (galoisCoords hl ((galoisPowerBasis hl).gen ^ t.val) r'))).map
                fun r' => (t, r')
          have hred_eq : reduceCNOTGates hl k j₀ = redPairs.map (fun tr =>
              RealGate.gateCNOT (hqConv l k tr.1) (hqAcc l k ⟨j₀.val + 1, by omega⟩ tr.2)
                (by
                  intro h; have := congrArg Fin.val h; dsimp [hqConv, hqAcc, j₀] at this
                  have h1 : (m + 1) * l + tr.2.val < (4 * k + 1) * l := by
                    calc (m + 1) * l + tr.2.val < (m + 1) * l + l := Nat.add_lt_add_left tr.2.isLt _
                      _ = (m + 2) * l := by ring
                      _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l (by omega)
                  omega)) := by
            dsimp only [reduceCNOTGates, redPairs]
            rw [List.map_flatMap]
            congr 1; funext t; rw [List.map_map]; rfl
          have hred_fold : ∀ (ps : List (Fin (2 * l - 1) × Fin l)) (s : Fin (hornerQubits l k) → Bool),
              (∀ t : Fin (2 * l - 1), s (hqConv l k t) = s₁ (hqConv l k t)) →
              zmod2EquivBool.symm (evalClassicalList (ps.map fun tr =>
                RealGate.gateCNOT (hqConv l k tr.1) (hqAcc l k ⟨j₀.val + 1, by omega⟩ tr.2)
                  (by
                    intro h; have := congrArg Fin.val h; dsimp [hqConv, hqAcc, j₀] at this
                    have h1 : (m + 1) * l + tr.2.val < (4 * k + 1) * l := by
                      calc (m + 1) * l + tr.2.val < (m + 1) * l + l := Nat.add_lt_add_left tr.2.isLt _
                        _ = (m + 2) * l := by ring
                        _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l (by omega)
                    omega)) s (hqAcc l k ⟨m + 1, by omega⟩ r)) =
              zmod2EquivBool.symm (s (hqAcc l k ⟨m + 1, by omega⟩ r)) +
                ((ps.filter (fun tr => decide (tr.2 = r))).map
                  (fun tr => zmod2EquivBool.symm (s₁ (hqConv l k tr.1)))).sum := by
            intro ps
            induction ps with
            | nil => intro s _; simp [evalClassicalList]
            | cons tr ps' ihp =>
                intro s hsc
                simp only [List.map_cons, evalClassicalList, List.filter_cons]
                let gC : RealGate (hornerQubits l k) :=
                  RealGate.gateCNOT (hqConv l k tr.1) (hqAcc l k ⟨j₀.val + 1, by omega⟩ tr.2)
                    (by
                      intro h; have := congrArg Fin.val h; dsimp [hqConv, hqAcc, j₀] at this
                      have h1 : (m + 1) * l + tr.2.val < (4 * k + 1) * l := by
                        calc (m + 1) * l + tr.2.val < (m + 1) * l + l := Nat.add_lt_add_left tr.2.isLt _
                          _ = (m + 2) * l := by ring
                          _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l (by omega)
                      omega)
                have hsc' : ∀ t : Fin (2 * l - 1), (gC.classicalAct s) (hqConv l k t) = s₁ (hqConv l k t) := by
                  intro t
                  have hne : hqConv l k t ≠ hqAcc l k ⟨j₀.val + 1, by omega⟩ tr.2 := by
                    intro h; have := congrArg Fin.val h; dsimp [hqConv, hqAcc, j₀] at this
                    have h1 : (m + 1) * l + tr.2.val < (4 * k + 1) * l := by
                      calc (m + 1) * l + tr.2.val < (m + 1) * l + l := Nat.add_lt_add_left tr.2.isLt _
                        _ = (m + 2) * l := by ring
                        _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l (by omega)
                    omega
                  simp [gC, RealGate.classicalAct, hne, hsc t]
                rw [ihp _ hsc']
                by_cases htr : tr.2 = r
                · subst htr
                  simp only [decide_true, ↓reduceIte, List.map_cons, List.sum_cons, gC,
                    RealGate.classicalAct, j₀, Function.update_self, hsc tr.1, zmod2EquivBool_symm_xor]
                  ring
                · have hqne : hqAcc l k ⟨m + 1, by omega⟩ r ≠ hqAcc l k ⟨j₀.val + 1, by omega⟩ tr.2 := by
                    intro h; have := congrArg Fin.val h; dsimp [hqAcc, j₀] at this
                    exact htr (Fin.ext (by omega))
                  simp only [htr, decide_false, Bool.false_eq_true, ↓reduceIte, gC,
                    RealGate.classicalAct, Function.update_of_ne hqne]
          apply zmod2EquivBool.symm.injective
          rw [galoisToBits_apply, Equiv.symm_apply_apply]
          change zmod2EquivBool.symm (evalClassicalList (reduceCNOTGates hl k j₀) s₁
            (hqAcc l k ⟨m + 1, by omega⟩ r)) = galoisCoords hl (x * accm) r
          rw [hred_eq, hred_fold redPairs s₁ (fun _ => rfl), h0, zero_add, galoisCoords_mul hl x accm r]
          have hnodup : redPairs.Nodup :=
            nodup_flatMap_pair (List.finRange (2 * l - 1))
              (fun t => (List.finRange l).filter (fun r' =>
                zmod2EquivBool (galoisCoords hl ((galoisPowerBasis hl).gen ^ t.val) r')))
              (List.nodup_finRange (2 * l - 1)) (fun _ _ => (List.nodup_finRange l).filter _)
          rw [← List.sum_toFinset _ (hnodup.filter _)]
          have htoF : (redPairs.filter (fun tr => decide (tr.2 = r))).toFinset =
              (Finset.univ.filter (fun t : Fin (2 * l - 1) =>
                galoisCoords hl ((galoisPowerBasis hl).gen ^ t.val) r ≠ 0)).image (fun t => (t, r)) := by
            ext ⟨t, r'⟩
            simp only [List.mem_toFinset, List.mem_filter, redPairs, List.mem_flatMap,
              List.mem_finRange, true_and, List.mem_map, Prod.mk.injEq, decide_eq_true_eq,
              Finset.mem_image, Finset.mem_filter, Finset.mem_univ]
            constructor
            · rintro ⟨⟨t', ⟨r'', hr'', ht', hr'⟩⟩, rfl⟩
              subst ht'; subst hr'
              refine ⟨t', ?_, rfl, rfl⟩
              simpa [zmod2EquivBool] using hr''
            · rintro ⟨t', ht', rfl, rfl⟩
              refine ⟨⟨t', ⟨r, ?_, rfl, rfl⟩⟩, rfl⟩
              simpa [zmod2EquivBool] using ht'
          rw [htoF, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1), Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hs₁_conv t]
          have haux : ∀ (a b : ZMod 2), (if b ≠ 0 then a else 0) = a * b := by
            intro a b; fin_cases a <;> fin_cases b <;> decide
          exact haux _ _
        -- Show `s₃` restores `conv` back to `0`! (Because `s₂` agrees with `s₁` on `data`, `acc[m]`, AND `conv`!)
        have hs₃_conv : ∀ t : Fin (2 * l - 1), s₃ (hqConv l k t) = false := by
          -- Every gate of `convToffoliGates.reverse` only reads `data`, `acc[m]` and flips `conv`,
          -- where `s₂` and `s₁` are IDENTICAL!
          have hagree : ∀ (L : List (RealGate (hornerQubits l k))),
              (∀ g ∈ L, g ∈ convToffoliGates l k j₀) →
              ∀ (u v : Fin (hornerQubits l k) → Bool),
                (∀ r : Fin l, u (hqData l k r) = v (hqData l k r)) →
                (∀ r : Fin l, u (hqAcc l k ⟨m, by omega⟩ r) = v (hqAcc l k ⟨m, by omega⟩ r)) →
                (∀ t : Fin (2 * l - 1), u (hqConv l k t) = v (hqConv l k t)) →
                ∀ t : Fin (2 * l - 1), evalClassicalList L u (hqConv l k t) = evalClassicalList L v (hqConv l k t) := by
            intro L
            induction L with
            | nil => intro _ u v _ _ hc t; exact hc t
            | cons g gs ihL =>
                intro hmem u v hd ha hc t
                rw [evalClassicalList, evalClassicalList]
                have hg := hmem g (by simp)
                simp only [convToffoliGates, List.mem_flatMap, List.mem_map] at hg
                rcases hg with ⟨r₁, _, r₂, _, rfl⟩
                refine ihL (fun g' hg' => hmem g' (by simp [hg'])) _ _ ?_ ?_ ?_ t
                · intro r
                  have hne : hqData l k r ≠ hqConv l k ⟨r₁.val + r₂.val, by omega⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp [hqData, hqConv] at this; omega
                  simp [RealGate.classicalAct, hne, hd r]
                · intro r
                  have hne : hqAcc l k ⟨m, by omega⟩ r ≠ hqConv l k ⟨r₁.val + r₂.val, by omega⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp [hqAcc, hqConv] at this
                    have h1 : m * l + r.val < (4 * k + 1) * l := by
                      calc m * l + r.val < m * l + l := Nat.add_lt_add_left r.isLt _
                        _ = (m + 1) * l := by ring
                        _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l (by omega)
                    omega
                  simp [RealGate.classicalAct, hne, ha r]
                · intro t'
                  dsimp only [RealGate.classicalAct]
                  by_cases hteq : hqConv l k t' = hqConv l k ⟨r₁.val + r₂.val, by omega⟩
                  · rw [hteq, Function.update_self, Function.update_self, hd r₁, ha r₂, hc ⟨r₁.val + r₂.val, by omega⟩]
                  · rw [Function.update_of_ne hteq, Function.update_of_ne hteq, hc t']
          intro t
          have h21_data : ∀ r : Fin l, s₂ (hqData l k r) = s₁ (hqData l k r) := fun r =>
            hs₂_nonacc _ (Or.inl (by dsimp [hqData]; omega))
          have h21_accm : ∀ r : Fin l, s₂ (hqAcc l k ⟨m, by omega⟩ r) = s₁ (hqAcc l k ⟨m, by omega⟩ r) := by
            intro r; refine hs₂_nonacc _ (Or.inl ?_)
            dsimp only [hqAcc]
            have : m * l + r.val < (m + 1) * l := by
              calc m * l + r.val < m * l + l := Nat.add_lt_add_left r.isLt _
                _ = (m + 1) * l := by ring
            omega
          have h21_conv : ∀ t' : Fin (2 * l - 1), s₂ (hqConv l k t') = s₁ (hqConv l k t') := by
            intro t'; refine hs₂_nonacc _ (Or.inr ?_)
            dsimp only [hqConv]
            have : (m + 1) * l + l ≤ (4 * k + 1) * l := by
              calc (m + 1) * l + l = (m + 2) * l := by ring
                _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l (by omega)
            omega
          have hrev_eq := hagree (convToffoliGates l k j₀).reverse
            (fun g hg => List.mem_reverse.mp hg) s₂ s₁ h21_data h21_accm h21_conv t
          change evalClassicalList (convToffoliGates l k j₀).reverse s₂ (hqConv l k t) = false
          rw [hrev_eq]
          dsimp only [s₁]
          rw [evalClassicalList_reverse, hconv0 t]
        -- Compute exact value of `s₄` on `acc[m+1]` (`x * acc[m] + c[4k - 1 - m]`)!
        have hs₄_accm1 : ∀ r : Fin l, s₄ (hqAcc l k ⟨m + 1, by omega⟩ r) =
            galoisToBits hl (hornerPartial c x (m + 1) hm) r := by
          intro r
          have hs₃_eq : s₃ (hqAcc l k ⟨m + 1, by omega⟩ r) = galoisToBits hl (x * accm) r := by
            have hlt : (hqAcc l k ⟨m + 1, by omega⟩ r).val < l + (4 * k + 1) * l := by
              dsimp only [hqAcc]
              have : (m + 1) * l + r.val < (4 * k + 1) * l := by
                calc (m + 1) * l + r.val < (m + 1) * l + l := Nat.add_lt_add_left r.isLt _
                  _ = (m + 2) * l := by ring
                  _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l (by omega)
              omega
            rw [hs₃_nonconv _ (Or.inl hlt), hs₂_accm1 r]
          let xs := (List.finRange l).filter (fun r' => galoisToBits hl (c ⟨4 * k - 1 - m, by omega⟩) r')
          have hfold := evalClassicalList_xor_fold xs
            (fun r' => hqAcc l k ⟨m + 1, by omega⟩ r')
            (fun _ => true)
            (fun r' => RealGate.gateX (hqAcc l k ⟨m + 1, by omega⟩ r'))
            (fun r' _ s => by
              funext i; dsimp only [RealGate.classicalAct]
              by_cases hi : i = hqAcc l k ⟨m + 1, by omega⟩ r'
              · subst hi; simp
              · simp [hi])
            s₃ (hqAcc l k ⟨m + 1, by omega⟩ r)
          apply zmod2EquivBool.symm.injective
          rw [galoisToBits_apply, Equiv.symm_apply_apply, hornerPartial_succ c x m hm]
          change zmod2EquivBool.symm (evalClassicalList (xs.map fun r' =>
            RealGate.gateX (hqAcc l k ⟨m + 1, by omega⟩ r')) s₃ (hqAcc l k ⟨m + 1, by omega⟩ r)) =
            galoisCoords hl (x * accm + c ⟨4 * k - 1 - m, by omega⟩) r
          rw [hfold, hs₃_eq, galoisToBits_apply, Equiv.symm_apply_apply, galoisCoords_add]
          congr 1
          have hnodup : xs.Nodup := (List.nodup_finRange l).filter _
          rw [← List.sum_toFinset _ (hnodup.filter _)]
          have htoF : (xs.filter (fun r' => decide (hqAcc l k ⟨m + 1, by omega⟩ r' = hqAcc l k ⟨m + 1, by omega⟩ r))).toFinset =
              if galoisToBits hl (c ⟨4 * k - 1 - m, by omega⟩) r then {r} else ∅ := by
            ext r'
            simp only [List.mem_toFinset, List.mem_filter, xs, List.mem_finRange, true_and,
              decide_eq_true_eq]
            have hqinj : hqAcc l k ⟨m + 1, by omega⟩ r' = hqAcc l k ⟨m + 1, by omega⟩ r ↔ r' = r :=
              ⟨fun h => Fin.ext (by have := congrArg Fin.val h; dsimp [hqAcc] at this; omega),
               fun h => by subst h; rfl⟩
            rw [hqinj]
            by_cases hb : galoisToBits hl (c ⟨4 * k - 1 - m, by omega⟩) r
            · rw [ite_eq_left hb]; simp only [Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => by subst h; exact ⟨hb, rfl⟩⟩
            · rw [ite_eq_right hb]; simp only [Finset.notMem_empty, iff_false]
              rintro ⟨h1, rfl⟩; exact hb h1
          rw [htoF]
          dsimp only [galoisToBits_apply]
          have haux : ∀ (cc : ZMod 2),
              (∑ _a ∈ (if zmod2EquivBool cc = true then ({r} : Finset (Fin l)) else ∅),
                zmod2EquivBool.symm true) = cc := by
            intro cc
            fin_cases cc
            · change (∑ _a ∈ (if zmod2EquivBool 0 = true then ({r} : Finset (Fin l)) else ∅),
                zmod2EquivBool.symm true) = 0
              simp [zmod2EquivBool_zero]
            · change (∑ _a ∈ (if zmod2EquivBool 1 = true then ({r} : Finset (Fin l)) else ∅),
                zmod2EquivBool.symm true) = 1
              simp [zmod2EquivBool]
          exact haux _
        -- Combine all 5 invariants for `s₄`!
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro r
          have h1 : (hqData l k r).val < l + (m + 1) * l := by dsimp [hqData]; omega
          have h2 : (hqData l k r).val < l + (4 * k + 1) * l := by dsimp [hqData]; omega
          rw [hs₄_nonacc _ (Or.inl h1), hs₃_nonconv _ (Or.inl h2), hs₂_nonacc _ (Or.inl h1),
            hs₁_nonconv _ (Or.inl h2), hdata r]
        · intro j hj r
          by_cases hjm : j.val ≤ m
          · have h1 : (hqAcc l k j r).val < l + (m + 1) * l := by
              dsimp only [hqAcc]
              have : j.val * l + r.val < (m + 1) * l := by
                calc j.val * l + r.val < j.val * l + l := Nat.add_lt_add_left r.isLt _
                  _ = (j.val + 1) * l := by ring
                  _ ≤ (m + 1) * l := Nat.mul_le_mul_right l (by omega)
              omega
            have h2 : (hqAcc l k j r).val < l + (4 * k + 1) * l := by
              dsimp only [hqAcc]
              have : j.val * l + r.val < (4 * k + 1) * l := by
                calc j.val * l + r.val < j.val * l + l := Nat.add_lt_add_left r.isLt _
                  _ = (j.val + 1) * l := by ring
                  _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l (by omega)
              omega
            rw [hs₄_nonacc _ (Or.inl h1), hs₃_nonconv _ (Or.inl h2), hs₂_nonacc _ (Or.inl h1),
              hs₁_nonconv _ (Or.inl h2), hacc_le j hjm r]
          · rcases j with ⟨jv, hjv⟩
            dsimp only at hj hjm ⊢
            have hjval : jv = m + 1 := by omega
            subst hjval
            exact hs₄_accm1 r
        · intro j hj r
          have h1 : l + (m + 1) * l + l ≤ (hqAcc l k j r).val := by
            dsimp only [hqAcc]
            have : (m + 1) * l + l ≤ j.val * l := by
              calc (m + 1) * l + l = (m + 2) * l := by ring
                _ ≤ j.val * l := Nat.mul_le_mul_right l (by omega)
            omega
          have h2 : (hqAcc l k j r).val < l + (4 * k + 1) * l := by
            dsimp only [hqAcc]
            have : j.val * l + r.val < (4 * k + 1) * l := by
              calc j.val * l + r.val < j.val * l + l := Nat.add_lt_add_left r.isLt _
                _ = (j.val + 1) * l := by ring
                _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l j.isLt
            omega
          rw [hs₄_nonacc _ (Or.inr h1), hs₃_nonconv _ (Or.inl h2), hs₂_nonacc _ (Or.inr h1),
            hs₁_nonconv _ (Or.inl h2), hacc_gt j (by omega) r]
        · intro t
          have h1 : l + (m + 1) * l + l ≤ (hqConv l k t).val := by
            dsimp only [hqConv]
            have : (m + 1) * l + l ≤ (4 * k + 1) * l := by
              calc (m + 1) * l + l = (m + 2) * l := by ring
                _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l (by omega)
            omega
          rw [hs₄_nonacc _ (Or.inr h1), hs₃_conv t]
        · have h1 : l + (m + 1) * l + l ≤ (hqPhase l k).val := by
            dsimp only [hqPhase]
            have : (m + 1) * l + l ≤ (4 * k + 1) * l := by
              calc (m + 1) * l + l = (m + 2) * l := by ring
                _ ≤ (4 * k + 1) * l := Nat.mul_le_mul_right l (by omega)
            omega
          have h2 : l + (4 * k + 1) * l + (2 * l - 1) ≤ (hqPhase l k).val := le_rfl
          rw [hs₄_nonacc _ (Or.inr h1), hs₃_nonconv _ (Or.inr h2), hs₂_nonacc _ (Or.inr h1),
            hs₁_nonconv _ (Or.inr h2), hphase0]
  -- Apply `hsteps (4 * k) le_rfl`, then evaluate `bitCoordCNOTGates`!
  obtain ⟨_, hacc_le, _, _, hphase0⟩ := hsteps (4 * k) le_rfl
  dsimp only [hornerComputeGates]
  rw [evalClassicalList_append]
  have hmap_id : (List.finRange (4 * k)).map (fun j => (⟨j.val, j.isLt⟩ : Fin (4 * k))) =
      List.finRange (4 * k) := by
    simp
  rw [hmap_id] at hacc_le hphase0
  set s_mid := evalClassicalList ((List.finRange (4 * k)).flatMap (hornerStepGates hl c)) (embedClean hl x)
  have hfinal_acc : ∀ r : Fin l, s_mid (hqAcc l k ⟨4 * k, by omega⟩ r) = galoisToBits hl (polyEval c x) r := by
    intro r
    have h := hacc_le ⟨4 * k, by omega⟩ le_rfl r
    rwa [hornerPartial_full] at h
  -- Fold `bitCoordCNOTGates` into `hqPhase l k`!
  let maskList := (List.finRange l).filter (bitCoordMask hl)
  have hbc_fold : ∀ (rs : List (Fin l)) (s : Fin (hornerQubits l k) → Bool),
      (∀ r : Fin l, s (hqAcc l k ⟨4 * k, by omega⟩ r) = galoisToBits hl (polyEval c x) r) →
      zmod2EquivBool.symm (evalClassicalList (rs.map fun r =>
        RealGate.gateCNOT (hqAcc l k ⟨4 * k, by omega⟩ r) (hqPhase l k)
          (by
            intro h; have := congrArg Fin.val h; dsimp [hqAcc, hqPhase] at this
            have h1 : 4 * k * l + r.val < (4 * k + 1) * l := by
              calc 4 * k * l + r.val < 4 * k * l + l := Nat.add_lt_add_left r.isLt _
                _ = (4 * k + 1) * l := by ring
            omega)) s (hqPhase l k)) =
      zmod2EquivBool.symm (s (hqPhase l k)) +
        (rs.map (fun r => galoisCoords hl (polyEval c x) r)).sum := by
    intro rs
    induction rs with
    | nil => intro s _; simp [evalClassicalList]
    | cons r rs' ihr =>
        intro s hsa
        simp only [List.map_cons, evalClassicalList, List.sum_cons]
        let gC : RealGate (hornerQubits l k) :=
          RealGate.gateCNOT (hqAcc l k ⟨4 * k, by omega⟩ r) (hqPhase l k)
            (by
              intro h; have := congrArg Fin.val h; dsimp [hqAcc, hqPhase] at this
              have h1 : 4 * k * l + r.val < (4 * k + 1) * l := by
                calc 4 * k * l + r.val < 4 * k * l + l := Nat.add_lt_add_left r.isLt _
                  _ = (4 * k + 1) * l := by ring
              omega)
        have hsa' : ∀ r' : Fin l, (gC.classicalAct s) (hqAcc l k ⟨4 * k, by omega⟩ r') =
            galoisToBits hl (polyEval c x) r' := by
          intro r'
          have hne : hqAcc l k ⟨4 * k, by omega⟩ r' ≠ hqPhase l k := by
            intro h; have := congrArg Fin.val h; dsimp [hqAcc, hqPhase] at this
            have h1 : 4 * k * l + r'.val < (4 * k + 1) * l := by
              calc 4 * k * l + r'.val < 4 * k * l + l := Nat.add_lt_add_left r'.isLt _
                _ = (4 * k + 1) * l := by ring
            omega
          simp [gC, RealGate.classicalAct, hne, hsa r']
        rw [ihr _ hsa']
        simp only [gC, RealGate.classicalAct, Function.update_self, hsa r, zmod2EquivBool_symm_xor,
          galoisToBits_apply, Equiv.symm_apply_apply]
        ring
  apply zmod2EquivBool.symm.injective
  rw [Equiv.symm_apply_apply, galoisBitCoord_eq_sum_coords hl (polyEval c x)]
  change zmod2EquivBool.symm (evalClassicalList (maskList.map _) s_mid (hqPhase l k)) = _
  rw [hbc_fold maskList s_mid hfinal_acc, hphase0]
  have h0 : zmod2EquivBool.symm false = 0 := rfl
  rw [h0, zero_add]
  have hnodup : maskList.Nodup := (List.nodup_finRange l).filter _
  rw [← List.sum_toFinset _ hnodup]
  have htoF : maskList.toFinset = Finset.univ.filter (fun r : Fin l => bitCoordMask hl r = true) := by
    ext r; simp [maskList]
  rw [htoF, Finset.sum_filter]

/-- **Exact unitary correctness of `realInvolutionCircuit hl c`:**
    on the clean-ancilla subspace `|x, 0^a⟩`, the circuit acts EXACTLY as `O_c = U_c H^{⊗ l} U_c`
    with zero leakage into nonzero ancillas! -/
theorem realInvolutionCircuit_correct {l k : ℕ} (hl : 0 < l)
    (c : Fin (4 * k) → GaloisField 2 l) (x : GaloisField 2 l) (s' : Fin (hornerQubits l k) → Bool) :
    evalRealCircuit (realInvolutionCircuit hl c) s' (embedClean hl x) =
      if (∀ i : Fin (hornerQubits l k), l ≤ i.val → s' i = false) then
        (realInvolution hl c).mat ((galoisToBits hl).symm (fun r => s' (hqData l k r))) x
      else 0 := by
  dsimp only [realInvolutionCircuit]
  rw [evalRealCircuit_append, evalRealCircuit_append]
  dsimp only [polyDiagCircuit]
  have hdiag := evalRealCircuit_phase_uncompute (hornerComputeGates hl c)
    (hornerComputeGates_classical hl c) (hqPhase l k)
  rw [hdiag, Matrix.diagonal_mul, Matrix.mul_diagonal, ← mul_assoc]
  rw [evalRealCircuit_hadamardLayer]
  have hsign_clean : ∀ z : GaloisField 2 l,
      (if (evalClassicalList (hornerComputeGates hl c) (embedClean hl z)) (hqPhase l k) then (-1 : ℂ) else 1) =
        (polySign hl c z : ℂ) := by
    intro z
    rw [hornerComputeGates_correct hl c z]
    dsimp only [polySign]
    have haux : ∀ b : ZMod 2,
        (if zmod2EquivBool b = true then (-1 : ℂ) else 1) = ((if b = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) := by
      intro b
      fin_cases b
      · change (if zmod2EquivBool 0 = true then (-1 : ℂ) else 1) = ((if (0 : ZMod 2) = 0 then (1 : ℝ) else -1 : ℝ) : ℂ)
        simp [zmod2EquivBool_zero]
      · change (if zmod2EquivBool 1 = true then (-1 : ℂ) else 1) = ((if (1 : ZMod 2) = 0 then (1 : ℝ) else -1 : ℝ) : ℂ)
        simp [zmod2EquivBool_one]
    exact haux _
  have hemb_tail : ∀ i : Fin (hornerQubits l k), l ≤ i.val → embedClean hl x i = false := by
    intro i hi; dsimp only [embedClean]; rw [dite_eq_right (by omega)]
  have htail_iff : (∀ i : Fin (hornerQubits l k), l ≤ i.val → s' i = embedClean hl x i) ↔
      (∀ i : Fin (hornerQubits l k), l ≤ i.val → s' i = false) := by
    constructor <;> intro h i hi <;> [rw [h i hi, hemb_tail i hi]; rw [h i hi, hemb_tail i hi]]
  by_cases hclean : ∀ i : Fin (hornerQubits l k), l ≤ i.val → s' i = false
  · rw [ite_eq_left (htail_iff.mpr hclean), ite_eq_left hclean]
    let y : GaloisField 2 l := (galoisToBits hl).symm (fun r => s' (hqData l k r))
    have hs'_eq : s' = embedClean hl y := by
      funext i
      by_cases hi : i.val < l
      · dsimp only [embedClean]
        rw [dite_eq_left hi]
        have hy : galoisToBits hl y ⟨i.val, hi⟩ = s' (hqData l k ⟨i.val, hi⟩) := by
          dsimp only [y]; rw [Equiv.apply_symm_apply]
        rw [hy]; rfl
      · dsimp only [embedClean]
        rw [dite_eq_right hi, hclean i (by omega)]
    change _ = (realInvolution hl c).mat y x
    rw [hs'_eq, hsign_clean y, hsign_clean x, realInvolution_entry]
    have hH_eq : (((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ *
        ∏ r : Fin l, bitPairSign (embedClean hl y (hqData l k r))
          (embedClean hl x (hqData l k r)) : ℝ) : ℂ) = hadamardLMat hl y x := by
      dsimp only [hadamardLMat]
      congr 2
      refine Finset.prod_congr rfl fun r _ => ?_
      simp [embedClean, hqData]
    change (polySign hl c y : ℂ) *
      (((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ *
        ∏ r : Fin l, bitPairSign (embedClean hl y (hqData l k r))
          (embedClean hl x (hqData l k r)) : ℝ) : ℂ) * (polySign hl c x : ℂ) = _
    rw [hH_eq]
  · rw [ite_eq_right (fun h => hclean (htail_iff.mp h)), ite_eq_right hclean, mul_zero, zero_mul]

end RealInvolutions

/-! ## Section 2: 4-Tensor Pairing Contraction (`eq:phase-moment`, `app_batch.tex:139–159`) -/

section RealInvolutionContraction

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance (l : ℕ) : DecidableEq (GaloisField 2 l) := Classical.decEq _

/-- Odd double factorial `(2s - 1)!!` counting perfect matchings of `2s` labelled points. -/
def doubleFactOdd : ℕ → ℕ
  | 0 => 1
  | s + 1 => (2 * s + 1) * doubleFactOdd s

lemma doubleFactOdd_le_two_pow_mul_fact (s : ℕ) :
    doubleFactOdd s ≤ 2 ^ s * s.factorial := by
  induction s with
  | zero => simp [doubleFactOdd]
  | succ s ih =>
      simp only [doubleFactOdd, Nat.factorial_succ, pow_succ]
      calc
        (2 * s + 1) * doubleFactOdd s
          ≤ (2 * (s + 1)) * (2 ^ s * s.factorial) :=
            Nat.mul_le_mul (by omega) ih
        _ = 2 ^ s * 2 * ((s + 1) * s.factorial) := by ring

/-- Key combinatorial bound `C(2k, s) * (2s - 1)!! ≤ (4k)^s` (`app_batch.tex:158`). -/
lemma choose_mul_doubleFactOdd_le (k s : ℕ) :
    (2 * k).choose s * doubleFactOdd s ≤ (4 * k) ^ s := by
  have h1 : s.factorial * (2 * k).choose s ≤ (2 * k) ^ s := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow (2 * k) s
  calc
    (2 * k).choose s * doubleFactOdd s
      ≤ (2 * k).choose s * (2 ^ s * s.factorial) :=
        Nat.mul_le_mul_left _ (doubleFactOdd_le_two_pow_mul_fact s)
    _ = 2 ^ s * (s.factorial * (2 * k).choose s) := by ring
    _ ≤ 2 ^ s * (2 * k) ^ s := Nat.mul_le_mul_left _ h1
    _ = (4 * k) ^ s := by rw [← mul_pow]; ring_nf

/-- Fixed-point-free involutions on `Fin n` (perfect matchings of `{0, ..., n - 1}`). -/
abbrev FpfInvolution (n : ℕ) :=
  {π : Equiv.Perm (Fin n) // (∀ i, π (π i) = i) ∧ (∀ i, π i ≠ i)}

/-- Auxiliary: bijection between `FpfInvolution (2 * (s + 1))` and
    `Fin (2 * s + 1) × FpfInvolution (2 * s)` obtained by peeling the partner of `0`. -/
private def fpfInvolutionSuccEquiv (s : ℕ) :
    FpfInvolution (2 * (s + 1)) ≃ Fin (2 * s + 1) × FpfInvolution (2 * s) := by
  classical
  let rem (j : Fin (2 * s + 1)) : Type :=
    {u : Fin (2 * (s + 1)) // u ≠ 0 ∧ u ≠ j.succ}
  have hcard : ∀ j : Fin (2 * s + 1), Fintype.card (rem j) = 2 * s := by
    intro j
    have h0 : (0 : Fin (2 * (s + 1))) ≠ j.succ := (Fin.succ_ne_zero j).symm
    have hset : (Finset.univ.filter (fun u : Fin (2 * (s + 1)) => u ≠ 0 ∧ u ≠ j.succ)) =
        (Finset.univ \ ({0, j.succ} : Finset (Fin (2 * (s + 1))))) := by
      ext u; simp [not_or]
    rw [Fintype.card_subtype, hset, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_pair h0]
    omega
  let e : (j : Fin (2 * s + 1)) → Fin (2 * s) ≃ rem j :=
    fun j => (Fintype.equivFinOfCardEq (hcard j)).symm
  refine
    { toFun := fun ⟨π, hinv, hfpf⟩ =>
        let p0 := π 0
        have hp0_ne : p0 ≠ 0 := hfpf 0
        let j : Fin (2 * s + 1) := p0.pred hp0_ne
        have hj_eq : j.succ = p0 := Fin.succ_pred p0 hp0_ne
        let subPerm : Equiv.Perm (rem j) :=
          { toFun := fun ⟨u, hu0, huj⟩ =>
              ⟨π u,
                fun h => huj (by rw [hj_eq, ← hinv u, h]),
                fun h => hu0 (by rw [← hinv u, h, hj_eq, hinv 0])⟩
            invFun := fun ⟨u, hu0, huj⟩ =>
              ⟨π u,
                fun h => huj (by rw [hj_eq, ← hinv u, h]),
                fun h => hu0 (by rw [← hinv u, h, hj_eq, hinv 0])⟩
            left_inv := fun ⟨u, _, _⟩ => Subtype.ext (hinv u)
            right_inv := fun ⟨u, _, _⟩ => Subtype.ext (hinv u) }
        let π' : Equiv.Perm (Fin (2 * s)) := (e j).trans (subPerm.trans (e j).symm)
        (j, ⟨π',
          fun i => by
            dsimp only [π', Equiv.trans_apply]
            rw [Equiv.apply_symm_apply]
            have hsub : subPerm (subPerm (e j i)) = e j i := Subtype.ext (hinv (e j i).1)
            rw [hsub, Equiv.symm_apply_apply],
          fun i h => by
            dsimp only [π', Equiv.trans_apply] at h
            have h1 := congrArg (e j) h
            rw [Equiv.apply_symm_apply] at h1
            exact hfpf (e j i).1 (congrArg Subtype.val h1)⟩)
      invFun := fun ⟨j, ⟨π', hinv', hfpf'⟩⟩ =>
        let f : Fin (2 * (s + 1)) → Fin (2 * (s + 1)) := fun u =>
          if h0 : u = 0 then j.succ
          else if hj : u = j.succ then 0
          else (e j (π' ((e j).symm ⟨u, h0, hj⟩))).1
        have hf_inv : ∀ u, f (f u) = u := by
          intro u
          dsimp only [f]
          by_cases h0 : u = 0
          · subst h0
            rw [dite_eq_left rfl, dite_eq_right (Fin.succ_ne_zero j), dite_eq_left rfl]
          · rw [dite_eq_right h0]
            by_cases hj : u = j.succ
            · subst hj; rw [dite_eq_left rfl, dite_eq_left rfl]
            · rw [dite_eq_right hj]
              set w : rem j := e j (π' ((e j).symm ⟨u, h0, hj⟩))
              rw [dite_eq_right w.2.1, dite_eq_right w.2.2]
              have hw : (⟨w.1, w.2.1, w.2.2⟩ : rem j) = w := rfl
              rw [hw]
              dsimp only [w]
              rw [Equiv.symm_apply_apply, hinv', Equiv.apply_symm_apply]
        have hf_fpf : ∀ u, f u ≠ u := by
          intro u
          dsimp only [f]
          by_cases h0 : u = 0
          · subst h0; rw [dite_eq_left rfl]; exact Fin.succ_ne_zero j
          · rw [dite_eq_right h0]
            by_cases hj : u = j.succ
            · subst hj; rw [dite_eq_left rfl]; exact (Fin.succ_ne_zero j).symm
            · rw [dite_eq_right hj]
              intro heq
              have hsub : e j (π' ((e j).symm ⟨u, h0, hj⟩)) = ⟨u, h0, hj⟩ := Subtype.ext heq
              have h2 := congrArg (e j).symm hsub
              rw [Equiv.symm_apply_apply] at h2
              exact hfpf' _ h2
        ⟨{ toFun := f, invFun := f, left_inv := hf_inv, right_inv := hf_inv }, hf_inv, hf_fpf⟩
      left_inv := fun ⟨π, hinv, hfpf⟩ => by
        apply Subtype.ext; ext u
        dsimp only [Equiv.coe_fn_mk]
        by_cases h0 : u = 0
        · subst h0; rw [dite_eq_left rfl, Fin.succ_pred]
        · rw [dite_eq_right h0]
          by_cases hj : u = ((π 0).pred (hfpf 0)).succ
          · rw [dite_eq_left hj, hj, Fin.succ_pred, hinv 0]
          · rw [dite_eq_right hj]
            simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk]
      right_inv := fun ⟨j, ⟨π', hinv', hfpf'⟩⟩ => by
        let f : Fin (2 * (s + 1)) → Fin (2 * (s + 1)) := fun u =>
          if h0 : u = 0 then j.succ
          else if hj : u = j.succ then 0
          else (e j (π' ((e j).symm ⟨u, h0, hj⟩))).1
        have hf0 : f 0 = j.succ := dite_eq_left rfl
        have hpred : (f 0).pred (by rw [hf0]; exact Fin.succ_ne_zero j) = j := by
          apply Fin.succ_injective; rw [Fin.succ_pred]; exact hf0
        apply Prod.ext
        · exact hpred
        · apply Subtype.ext; ext i
          dsimp only [Equiv.coe_fn_mk, Equiv.trans_apply]
          have hhelper : ∀ (j' : Fin (2 * s + 1)) (_hj' : j' = j)
              (hmem : f (e j' i).1 ≠ 0 ∧ f (e j' i).1 ≠ j'.succ),
              ((e j').symm ⟨f (e j' i).1, hmem⟩).val = (π' i).val := by
            rintro j' hj' hmem
            subst j'
            have hw0 : (e j i).1 ≠ 0 := (e j i).2.1
            have hwj : (e j i).1 ≠ j.succ := (e j i).2.2
            have hstep : (⟨f (e j i).1, hmem⟩ : rem j) = e j (π' i) := by
              apply Subtype.ext
              dsimp only [f]
              rw [dite_eq_right hw0, dite_eq_right hwj]
              have hsub : (⟨(e j i).1, hw0, hwj⟩ : rem j) = e j i := rfl
              rw [hsub, Equiv.symm_apply_apply]
            rw [hstep, Equiv.symm_apply_apply]
          exact hhelper _ hpred _ }

/-- Exact cardinality `|FpfInvolution (2s)| = (2s - 1)!!`. -/
lemma card_fpfInvolution_two_mul (s : ℕ) :
    Fintype.card (FpfInvolution (2 * s)) = doubleFactOdd s := by
  induction s with
  | zero =>
      simp only [Nat.mul_zero, doubleFactOdd]
      refine Fintype.card_eq_one_iff.mpr ⟨⟨1, fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
      rintro ⟨π, _, _⟩
      apply Subtype.ext; ext i; exact i.elim0
  | succ s ih =>
      rw [Fintype.card_congr (fpfInvolutionSuccEquiv s), Fintype.card_prod, Fintype.card_fin, ih]
      rfl

/-- If every value occurs with even multiplicity in `z : Fin (2s) → α`, then there exists a
    fixed-point-free involution `π` pairing equal values (`z (π j) = z j`). -/
lemma even_mult_exists_fpfInvolution {α : Type*} [DecidableEq α] :
    ∀ {s : ℕ} (z : Fin (2 * s) → α),
      (∀ a : α, Even (Finset.univ.filter (fun j : Fin (2 * s) => z j = a)).card) →
      ∃ π : FpfInvolution (2 * s), ∀ j, z (π.1 j) = z j
  | 0, _, _ => ⟨⟨1, fun i => i.elim0, fun i => i.elim0⟩, fun j => j.elim0⟩
  | s + 1, z, heven => by
      classical
      have h0_mem : (0 : Fin (2 * (s + 1))) ∈ Finset.univ.filter (fun j => z j = z 0) := by simp
      have hcard_pos : 0 < (Finset.univ.filter (fun j => z j = z 0)).card :=
        Finset.card_pos.mpr ⟨0, h0_mem⟩
      obtain ⟨m, hm⟩ := heven (z 0)
      have hcard_ge2 : 2 ≤ (Finset.univ.filter (fun j => z j = z 0)).card := by omega
      have hcard_erase : 0 < ((Finset.univ.filter (fun j => z j = z 0)).erase 0).card := by
        rw [Finset.card_erase_of_mem h0_mem]; omega
      obtain ⟨i, hi_mem⟩ := Finset.card_pos.mp hcard_erase
      have hi_ne : i ≠ 0 := (Finset.mem_erase.mp hi_mem).1
      have hzi : z i = z 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi_mem).2).2
      let rem := {u : Fin (2 * (s + 1)) // u ≠ 0 ∧ u ≠ i}
      have hcard_rem : Fintype.card rem = 2 * s := by
        have hset : (Finset.univ.filter (fun u : Fin (2 * (s + 1)) => u ≠ 0 ∧ u ≠ i)) =
            (Finset.univ \ ({0, i} : Finset (Fin (2 * (s + 1))))) := by
          ext u; simp [not_or]
        rw [Fintype.card_subtype, hset, Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_pair hi_ne.symm]
        omega
      let e : Fin (2 * s) ≃ rem := (Fintype.equivFinOfCardEq hcard_rem).symm
      let z' : Fin (2 * s) → α := fun t => z (e t).1
      have heven' : ∀ a : α, Even (Finset.univ.filter (fun t : Fin (2 * s) => z' t = a)).card := by
        intro a
        have hcard_eq : (Finset.univ.filter (fun t : Fin (2 * s) => z' t = a)).card =
            ((Finset.univ.filter (fun u : Fin (2 * (s + 1)) => z u = a)) \
              ({0, i} : Finset (Fin (2 * (s + 1))))).card := by
          refine Finset.card_bij (fun t _ => (e t).1) ?_ ?_ ?_
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, z'] at ht
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨ht, (e t).2.1, (e t).2.2⟩
          · intro t₁ _ t₂ _ h
            exact e.injective (Subtype.ext h)
          · intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, not_or] at hu
            refine ⟨e.symm ⟨u, hu.2.1, hu.2.2⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, z', Equiv.apply_symm_apply]
              exact hu.1
            · simp only [Equiv.apply_symm_apply]
        rw [hcard_eq]
        obtain ⟨r, hr⟩ := heven a
        by_cases ha : a = z 0
        · subst ha
          have hsub : ({0, i} : Finset (Fin (2 * (s + 1)))) ⊆
              Finset.univ.filter (fun u => z u = z 0) := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> simp [hzi]
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hi_ne.symm, hr]
          exact ⟨r - 1, by omega⟩
        · have hdisj : Disjoint (Finset.univ.filter (fun u => z u = a))
              ({0, i} : Finset (Fin (2 * (s + 1)))) := by
            rw [Finset.disjoint_right]
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hu with rfl | rfl
            · exact Ne.symm ha
            · rw [hzi]; exact Ne.symm ha
          rw [Finset.sdiff_eq_self_of_disjoint hdisj, hr]
          exact ⟨r, rfl⟩
      obtain ⟨⟨π', hinv', hfpf'⟩, hz'⟩ := even_mult_exists_fpfInvolution z' heven'
      let f : Fin (2 * (s + 1)) → Fin (2 * (s + 1)) := fun u =>
        if h0 : u = 0 then i
        else if hi : u = i then 0
        else (e (π' (e.symm ⟨u, h0, hi⟩))).1
      have hf_inv : ∀ u, f (f u) = u := by
        intro u; dsimp only [f]
        by_cases h0 : u = 0
        · subst h0; rw [dite_eq_left rfl, dite_eq_right hi_ne, dite_eq_left rfl]
        · rw [dite_eq_right h0]
          by_cases hi : u = i
          · subst hi; rw [dite_eq_left rfl, dite_eq_left rfl]
          · rw [dite_eq_right hi]
            set w : rem := e (π' (e.symm ⟨u, h0, hi⟩))
            rw [dite_eq_right w.2.1, dite_eq_right w.2.2]
            have hw : (⟨w.1, w.2.1, w.2.2⟩ : rem) = w := rfl
            rw [hw]; dsimp only [w]
            rw [Equiv.symm_apply_apply, hinv', Equiv.apply_symm_apply]
      have hf_fpf : ∀ u, f u ≠ u := by
        intro u; dsimp only [f]
        by_cases h0 : u = 0
        · subst h0; rw [dite_eq_left rfl]; exact hi_ne
        · rw [dite_eq_right h0]
          by_cases hi : u = i
          · subst hi; rw [dite_eq_left rfl]; exact hi_ne.symm
          · rw [dite_eq_right hi]
            intro heq
            have h1 := congrArg e.symm (Subtype.ext heq : e (π' (e.symm ⟨u, h0, hi⟩)) = ⟨u, h0, hi⟩)
            rw [Equiv.symm_apply_apply] at h1
            exact hfpf' _ h1
      refine ⟨⟨{ toFun := f, invFun := f, left_inv := hf_inv, right_inv := hf_inv },
        hf_inv, hf_fpf⟩, fun u => ?_⟩
      change z (f u) = z u
      dsimp only [f]
      by_cases h0 : u = 0
      · subst h0; rw [dite_eq_left rfl, hzi]
      · rw [dite_eq_right h0]
        by_cases hi : u = i
        · subst hi; rw [dite_eq_left rfl, hzi]
        · rw [dite_eq_right hi]
          have := hz' (e.symm ⟨u, h0, hi⟩)
          simpa only [z', Equiv.apply_symm_apply] using this

/-- **Cast-Free Inductive Graph Cauchy-Schwarz Contraction (`app_batch.tex:154–157`):**
    If `2N` tensor slots across `m` arrays `V : Fin m → Type u` are paired into `N` edges
    whose endpoints lie in DISTINCT arrays (`hdiff`), then summing the product of nonnegative
    array entries over all edge assignments is bounded by the product of their `ℓ₂` norms! -/
theorem graph_contraction_le {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} :
    ∀ (N : ℕ) (V : Fin m → Type u) [∀ q, Fintype (V q)] [∀ q, DecidableEq (V q)]
      (g : ∀ q : Fin m, (V q → α) → ℝ)
      (_hg_nn : ∀ q f, 0 ≤ g q f)
      (φ : Fin N ⊕ Fin N ≃ Σ q : Fin m, V q)
      (_hdiff : ∀ e : Fin N, (φ (Sum.inl e)).1 ≠ (φ (Sum.inr e)).1),
      ∑ x : Fin N → α,
        ∏ q : Fin m, g q (fun v => x (Sum.elim id id (φ.symm ⟨q, v⟩))) ≤
        ∏ q : Fin m, Real.sqrt (∑ f : V q → α, (g q f) ^ 2)
  | 0, V, _, _, g, hg_nn, φ, _ => by
      have hempty : ∀ q : Fin m, IsEmpty (V q) := fun q =>
        ⟨fun v => by
          rcases φ.symm ⟨q, v⟩ with e | e <;> exact e.elim0⟩
      have huniq_x : ∀ x : Fin 0 → α, x = Fin.elim0 := fun x => funext fun i => i.elim0
      have hsum_x : (∑ x : Fin 0 → α, ∏ q : Fin m, g q (fun v => x (Sum.elim id id (φ.symm ⟨q, v⟩)))) =
          ∏ q : Fin m, g q (fun v => (hempty q).elim v) := by
        rw [Finset.sum_eq_single Fin.elim0]
        · refine Finset.prod_congr rfl fun q _ => ?_
          exact congrArg (g q) (funext fun v => (hempty q).elim v)
        · intro x _ hx; exact False.elim (hx (huniq_x x))
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hsum_x]
      refine le_of_eq (Finset.prod_congr rfl fun q _ => ?_)
      have huniq_f : ∀ f : V q → α, f = fun v => (hempty q).elim v :=
        fun f => funext fun v => (hempty q).elim v
      rw [Finset.sum_eq_single (fun v => (hempty q).elim v)]
      · exact (Real.sqrt_sq (hg_nn q _)).symm
      · intro f _ hf; exact False.elim (hf (huniq_f f))
      · intro h; exact False.elim (h (Finset.mem_univ _))
  | N + 1, V, _, _, g, hg_nn, φ, hdiff => by
      classical
      let u₁ : Σ q : Fin m, V q := φ (Sum.inl 0)
      let u₂ : Σ q : Fin m, V q := φ (Sum.inr 0)
      have hq_ne : u₁.1 ≠ u₂.1 := hdiff 0
      let V' : Fin m → Type u := fun q =>
        {v : V q // (⟨q, v⟩ : Σ r, V r) ≠ u₁ ∧ (⟨q, v⟩ : Σ r, V r) ≠ u₂}
      -- Bijection `φ' : Fin N ⊕ Fin N ≃ Σ q, V' q` on the remaining `N` edges.
      have hmem_succ : ∀ s : Fin N ⊕ Fin N,
          let u := φ (Sum.map Fin.succ Fin.succ s)
          u ≠ u₁ ∧ u ≠ u₂ := by
        intro s
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := φ.injective h
          cases s with
          | inl e => exact Fin.succ_ne_zero e (Sum.inl.inj this)
          | inr e => exact Sum.inr_ne_inl this
        · have := φ.injective h
          cases s with
          | inl e => exact Sum.inl_ne_inr this
          | inr e => exact Fin.succ_ne_zero e (Sum.inr.inj this)
      let φ' : Fin N ⊕ Fin N ≃ Σ q : Fin m, V' q :=
        { toFun := fun s =>
            let u := φ (Sum.map Fin.succ Fin.succ s)
            ⟨u.1, ⟨u.2, (hmem_succ s).1, (hmem_succ s).2⟩⟩
          invFun := fun ⟨q, ⟨v, hv1, hv2⟩⟩ =>
            match h : φ.symm ⟨q, v⟩ with
            | Sum.inl e =>
                have he : e ≠ 0 := fun h0 => hv1 (by
                  have := congrArg φ h; rw [Equiv.apply_symm_apply, h0] at this; exact this)
                Sum.inl (e.pred he)
            | Sum.inr e =>
                have he : e ≠ 0 := fun h0 => hv2 (by
                  have := congrArg φ h; rw [Equiv.apply_symm_apply, h0] at this; exact this)
                Sum.inr (e.pred he)
          left_inv := fun s => by
            cases s with
            | inl e =>
                dsimp only
                split
                · rename_i e' he'
                  simp only [Sum.map_inl, Sigma.eta, Equiv.symm_apply_apply] at he'
                  cases Sum.inl.inj he'; simp
                · rename_i e' he'
                  simp only [Sum.map_inl, Sigma.eta, Equiv.symm_apply_apply] at he'
                  exact False.elim (Sum.inl_ne_inr he')
            | inr e =>
                dsimp only
                split
                · rename_i e' he'
                  simp only [Sum.map_inr, Sigma.eta, Equiv.symm_apply_apply] at he'
                  exact False.elim (Sum.inr_ne_inl he')
                · rename_i e' he'
                  simp only [Sum.map_inr, Sigma.eta, Equiv.symm_apply_apply] at he'
                  cases Sum.inr.inj he'; simp
          right_inv := fun ⟨q, ⟨v, hv1, hv2⟩⟩ => by
            have hsig : ∀ (u : Σ q : Fin m, V q) (hu : u ≠ u₁ ∧ u ≠ u₂), u = ⟨q, v⟩ →
                (⟨u.1, ⟨u.2, hu⟩⟩ : Σ q : Fin m, V' q) = ⟨q, ⟨v, hv1, hv2⟩⟩ := by
              rintro ⟨q', v'⟩ hu heq
              cases heq; rfl
            dsimp only
            split
            · rename_i e he
              have he0 : e ≠ 0 := by
                rintro rfl
                exact hv1 (by rw [← Equiv.apply_symm_apply φ ⟨q, v⟩, he])
              have hfin : (e.pred he0).succ = e := Fin.succ_pred e he0
              have hφ : φ (Sum.inl (e.pred he0).succ) = ⟨q, v⟩ := by
                rw [hfin, ← he, Equiv.apply_symm_apply]
              exact hsig (φ (Sum.inl (e.pred he0).succ)) _ hφ
            · rename_i e he
              have he0 : e ≠ 0 := by
                rintro rfl
                exact hv2 (by rw [← Equiv.apply_symm_apply φ ⟨q, v⟩, he])
              have hfin : (e.pred he0).succ = e := Fin.succ_pred e he0
              have hφ : φ (Sum.inr (e.pred he0).succ) = ⟨q, v⟩ := by
                rw [hfin, ← he, Equiv.apply_symm_apply]
              exact hsig (φ (Sum.inr (e.pred he0).succ)) _ hφ }
      -- Extend `f' : V' q → α` to `V q → α` by filling `u₁.2` (if `q = u₁.1`) or `u₂.2` (if `q = u₂.1`) with `a`.
      let extFn (q : Fin m) (f' : V' q → α) (a : α) : V q → α := fun v =>
        if h : (⟨q, v⟩ : Σ r, V r) ≠ u₁ ∧ (⟨q, v⟩ : Σ r, V r) ≠ u₂ then f' ⟨v, h⟩ else a
      -- Reduced tensors `g'` on `V'`: partial `ℓ₂` norms on `u₁.1, u₂.1` and unchanged on other `q`.
      let g' : ∀ q : Fin m, (V' q → α) → ℝ := fun q f' =>
        if hq : q = u₁.1 ∨ q = u₂.1 then
          Real.sqrt (∑ a : α, (g q (extFn q f' a)) ^ 2)
        else
          g q (fun v => f' ⟨v,
            fun h => hq (Or.inl (congrArg Sigma.fst h)),
            fun h => hq (Or.inr (congrArg Sigma.fst h))⟩)
      have hg'_nn : ∀ q f', 0 ≤ g' q f' := fun q f' => by
        dsimp only [g']
        split_ifs
        · exact Real.sqrt_nonneg _
        · exact hg_nn q _
      -- Key relation between `x = Fin.cons a y` and `extFn`.
      have hext_cons : ∀ (a : α) (y : Fin N → α) (q : Fin m),
          (fun v : V q => (Fin.cons a y : Fin (N + 1) → α) (Sum.elim id id (φ.symm ⟨q, v⟩))) =
          extFn q (fun v' : V' q => y (Sum.elim id id (φ'.symm ⟨q, v'⟩))) a := by
        intro a y q
        funext v
        dsimp only [extFn]
        by_cases hv : (⟨q, v⟩ : Σ r, V r) ≠ u₁ ∧ (⟨q, v⟩ : Σ r, V r) ≠ u₂
        · rw [dite_eq_left hv]
          dsimp only [φ', Equiv.coe_fn_symm_mk]
          split
          · rename_i e he
            have he0 : e ≠ 0 := by
              rintro rfl
              exact hv.1 (by rw [← Equiv.apply_symm_apply φ ⟨q, v⟩, he])
            conv_lhs => rw [he]
            have hpred : (e.pred he0).succ = e := Fin.succ_pred e he0
            have hcons : (Fin.cons a y : Fin (N + 1) → α) e = y (e.pred he0) := by
              conv_lhs => rw [← hpred]
              simp only [Fin.cons_succ]
            simpa using hcons
          · rename_i e he
            have he0 : e ≠ 0 := by
              rintro rfl
              exact hv.2 (by rw [← Equiv.apply_symm_apply φ ⟨q, v⟩, he])
            conv_lhs => rw [he]
            have hpred : (e.pred he0).succ = e := Fin.succ_pred e he0
            have hcons : (Fin.cons a y : Fin (N + 1) → α) e = y (e.pred he0) := by
              conv_lhs => rw [← hpred]
              simp only [Fin.cons_succ]
            simpa using hcons
        · rw [dite_eq_right hv]
          rw [not_and_or, not_not, not_not] at hv
          rcases hv with h1 | h2
          · rw [h1]; dsimp only [u₁]; rw [Equiv.symm_apply_apply]; simp
          · rw [h2]; dsimp only [u₂]; rw [Equiv.symm_apply_apply]; simp
      -- For `q ∉ {u₁.1, u₂.1}`, `g q (extFn q f' a) = g' q f'` (independent of `a`!).
      have hother_eq : ∀ (q : Fin m) (hq : ¬ (q = u₁.1 ∨ q = u₂.1)) (f' : V' q → α) (a : α),
          g q (extFn q f' a) = g' q f' := by
        intro q hq f' a
        dsimp only [g']
        rw [dite_eq_right hq]
        congr 1; funext v
        have hv : (⟨q, v⟩ : Σ r, V r) ≠ u₁ ∧ (⟨q, v⟩ : Σ r, V r) ≠ u₂ :=
          ⟨fun h => hq (Or.inl (congrArg Sigma.fst h)), fun h => hq (Or.inr (congrArg Sigma.fst h))⟩
        dsimp only [extFn]
        rw [dite_eq_left hv]
      -- Step 1: split `∑ x : Fin (N + 1) → α` into `∑ y : Fin N → α, ∑ a : α` and apply Cauchy-Schwarz on `a`.
      have hcs_step :
          ∑ x : Fin (N + 1) → α,
            ∏ q : Fin m, g q (fun v => x (Sum.elim id id (φ.symm ⟨q, v⟩))) ≤
          ∑ y : Fin N → α,
            ∏ q : Fin m, g' q (fun v' => y (Sum.elim id id (φ'.symm ⟨q, v'⟩))) := by
        let consEquiv : α × (Fin N → α) ≃ (Fin (N + 1) → α) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun x => (x 0, fun e => x e.succ)
            left_inv := fun ⟨a, y⟩ => by ext <;> simp
            right_inv := fun x => by
              funext i; refine Fin.cases ?_ ?_ i <;> simp }
        rw [← Equiv.sum_comp consEquiv, Fintype.sum_prod_type_right]
        refine Finset.sum_le_sum fun y _ => ?_
        let rest : Finset (Fin m) := Finset.univ \ {u₁.1, u₂.1}
        have hdisj : Disjoint ({u₁.1, u₂.1} : Finset (Fin m)) rest := disjoint_sdiff_self_right
        have hunion : ({u₁.1, u₂.1} : Finset (Fin m)) ∪ rest = Finset.univ :=
          Finset.union_sdiff_of_subset (Finset.subset_univ _)
        let ySlice (q : Fin m) : V' q → α := fun v' => y (Sum.elim id id (φ'.symm ⟨q, v'⟩))
        have hprod_split : ∀ a : α,
            (∏ q : Fin m, g q (fun v => consEquiv (a, y) (Sum.elim id id (φ.symm ⟨q, v⟩)))) =
            (∏ q ∈ rest, g' q (ySlice q)) *
              (g u₁.1 (extFn u₁.1 (ySlice u₁.1) a) * g u₂.1 (extFn u₂.1 (ySlice u₂.1) a)) := by
          intro a
          rw [← hunion, Finset.prod_union hdisj, Finset.prod_pair hq_ne, mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun q hq => ?_
            have hqnot : ¬ (q = u₁.1 ∨ q = u₂.1) := by
              simp only [rest, Finset.mem_sdiff, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton] at hq
              exact hq
            change g q (fun v => (Fin.cons a y : Fin (N + 1) → α) (Sum.elim id id (φ.symm ⟨q, v⟩))) = _
            rw [hext_cons a y q]
            exact hother_eq q hqnot (ySlice q) a
          · change g u₁.1 (fun v => (Fin.cons a y : Fin (N + 1) → α) (Sum.elim id id (φ.symm ⟨u₁.1, v⟩))) *
              g u₂.1 (fun v => (Fin.cons a y : Fin (N + 1) → α) (Sum.elim id id (φ.symm ⟨u₂.1, v⟩))) = _
            rw [hext_cons a y u₁.1, hext_cons a y u₂.1]
        simp_rw [hprod_split, ← Finset.mul_sum]
        have hrhs_split :
            (∏ q : Fin m, g' q (ySlice q)) =
            (∏ q ∈ rest, g' q (ySlice q)) * (g' u₁.1 (ySlice u₁.1) * g' u₂.1 (ySlice u₂.1)) := by
          rw [← hunion, Finset.prod_union hdisj, Finset.prod_pair hq_ne, mul_comm]
        rw [hrhs_split]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun q _ => hg'_nn q _)
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
          (fun a => g u₁.1 (extFn u₁.1 (ySlice u₁.1) a))
          (fun a => g u₂.1 (extFn u₂.1 (ySlice u₂.1) a))
        have hsum_nn : 0 ≤ ∑ a : α,
            g u₁.1 (extFn u₁.1 (ySlice u₁.1) a) * g u₂.1 (extFn u₂.1 (ySlice u₂.1) a) :=
          Finset.sum_nonneg fun a _ => mul_nonneg (hg_nn _ _) (hg_nn _ _)
        have hroot := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq hsum_nn, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hroot
        have h1 : g' u₁.1 (ySlice u₁.1) = Real.sqrt (∑ a : α, (g u₁.1 (extFn u₁.1 (ySlice u₁.1) a)) ^ 2) := by
          dsimp only [g']; rw [dite_eq_left (Or.inl rfl)]
        have h2 : g' u₂.1 (ySlice u₂.1) = Real.sqrt (∑ a : α, (g u₂.1 (extFn u₂.1 (ySlice u₂.1) a)) ^ 2) := by
          dsimp only [g']; rw [dite_eq_left (Or.inr rfl)]
        rw [h1, h2]; exact hroot
      -- Step 2: Apply IH to `(N, V', g', φ')`.
      have hdiff' : ∀ e : Fin N, (φ' (Sum.inl e)).1 ≠ (φ' (Sum.inr e)).1 := fun e => hdiff e.succ
      have hIH := graph_contraction_le N V' g' hg'_nn φ' hdiff'
      -- Step 3: Show `∑ f', (g' q f')^2 = ∑ f, (g q f)^2` for EVERY `q : Fin m`!
      have hnorm_eq : ∀ q : Fin m,
          ∑ f' : V' q → α, (g' q f') ^ 2 = ∑ f : V q → α, (g q f) ^ 2 := by
        intro q
        by_cases hq : q = u₁.1 ∨ q = u₂.1
        · have hsq_g' : ∀ f' : V' q → α, (g' q f') ^ 2 = ∑ a : α, (g q (extFn q f' a)) ^ 2 := by
            intro f'; dsimp only [g']; rw [dite_eq_left hq]
            exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          simp_rw [hsq_g']
          rcases hq with rfl | rfl
          · let eSplit : (V' u₁.1 → α) × α ≃ (V u₁.1 → α) :=
              { toFun := fun p => extFn u₁.1 p.1 p.2
                invFun := fun f => (fun v' => f v'.1, f u₁.2)
                left_inv := fun ⟨f', a⟩ => by
                  apply Prod.ext
                  · funext ⟨v, hv⟩; dsimp only [extFn]; rw [dite_eq_left hv]
                  · dsimp only [extFn]; rw [dite_eq_right (fun h => h.1 rfl)]
                right_inv := fun f => by
                  funext v; dsimp only [extFn]
                  by_cases hv : (⟨u₁.1, v⟩ : Σ r, V r) ≠ u₁ ∧ (⟨u₁.1, v⟩ : Σ r, V r) ≠ u₂
                  · rw [dite_eq_left hv]
                  · rw [dite_eq_right hv]
                    have hne2 : (⟨u₁.1, v⟩ : Σ r, V r) ≠ u₂ := fun h =>
                      hq_ne (by simpa using congrArg Sigma.fst h)
                    have heq1 : (⟨u₁.1, v⟩ : Σ r, V r) = u₁ := by
                      by_contra hne1; exact hv ⟨hne1, hne2⟩
                    have hv_eq : v = u₁.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq1).2
                    rw [hv_eq] }
            rw [← Fintype.sum_prod_type']
            exact Equiv.sum_comp eSplit (fun f => (g u₁.1 f) ^ 2)
          · let eSplit : (V' u₂.1 → α) × α ≃ (V u₂.1 → α) :=
              { toFun := fun p => extFn u₂.1 p.1 p.2
                invFun := fun f => (fun v' => f v'.1, f u₂.2)
                left_inv := fun ⟨f', a⟩ => by
                  apply Prod.ext
                  · funext ⟨v, hv⟩; dsimp only [extFn]; rw [dite_eq_left hv]
                  · dsimp only [extFn]; rw [dite_eq_right (fun h => h.2 rfl)]
                right_inv := fun f => by
                  funext v; dsimp only [extFn]
                  by_cases hv : (⟨u₂.1, v⟩ : Σ r, V r) ≠ u₁ ∧ (⟨u₂.1, v⟩ : Σ r, V r) ≠ u₂
                  · rw [dite_eq_left hv]
                  · rw [dite_eq_right hv]
                    have hne1 : (⟨u₂.1, v⟩ : Σ r, V r) ≠ u₁ := fun h =>
                      hq_ne (by simpa using (congrArg Sigma.fst h).symm)
                    have heq2 : (⟨u₂.1, v⟩ : Σ r, V r) = u₂ := by
                      by_contra hne2; exact hv ⟨hne1, hne2⟩
                    have hv_eq : v = u₂.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq2).2
                    rw [hv_eq] }
            rw [← Fintype.sum_prod_type']
            exact Equiv.sum_comp eSplit (fun f => (g u₂.1 f) ^ 2)
        · have hv_all : ∀ v : V q, (⟨q, v⟩ : Σ r, V r) ≠ u₁ ∧ (⟨q, v⟩ : Σ r, V r) ≠ u₂ := fun v =>
            ⟨fun h => hq (Or.inl (congrArg Sigma.fst h)), fun h => hq (Or.inr (congrArg Sigma.fst h))⟩
          let eFun : (V' q → α) ≃ (V q → α) :=
            { toFun := fun f' v => f' ⟨v, hv_all v⟩
              invFun := fun f v' => f v'.1
              left_inv := fun f' => by funext ⟨v, hv⟩; rfl
              right_inv := fun f => by funext v; rfl }
          have hg'_eq : ∀ f' : V' q → α, g' q f' = g q (eFun f') := fun f' => by
            dsimp only [g', eFun]; rw [dite_eq_right hq]; rfl
          simp_rw [hg'_eq]
          exact Equiv.sum_comp eFun (fun f => (g q f) ^ 2)
      calc
        ∑ x : Fin (N + 1) → α,
            ∏ q : Fin m, g q (fun v => x (Sum.elim id id (φ.symm ⟨q, v⟩)))
          ≤ ∑ y : Fin N → α,
              ∏ q : Fin m, g' q (fun v' => y (Sum.elim id id (φ'.symm ⟨q, v'⟩))) := hcs_step
        _ ≤ ∏ q : Fin m, Real.sqrt (∑ f' : V' q → α, (g' q f') ^ 2) := hIH
        _ = ∏ q : Fin m, Real.sqrt (∑ f : V q → α, (g q f) ^ 2) :=
            Finset.prod_congr rfl fun q _ => by rw [hnorm_eq q]

/-- Convenience wrapper of `graph_contraction_le` for an arbitrary finite edge index type `E`. -/
lemma graph_contraction_le_of_equiv {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    {E : Type*} [Fintype E] [DecidableEq E]
    (V : Fin m → Type u) [∀ q, Fintype (V q)] [∀ q, DecidableEq (V q)]
    (g : ∀ q : Fin m, (V q → α) → ℝ) (hg_nn : ∀ q f, 0 ≤ g q f)
    (φ : E ⊕ E ≃ Σ q : Fin m, V q) (hdiff : ∀ e : E, (φ (Sum.inl e)).1 ≠ (φ (Sum.inr e)).1) :
    ∑ x : E → α, ∏ q : Fin m, g q (fun v => x (Sum.elim id id (φ.symm ⟨q, v⟩))) ≤
      ∏ q : Fin m, Real.sqrt (∑ f : V q → α, (g q f) ^ 2) := by
  let eFin : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let φFin : Fin (Fintype.card E) ⊕ Fin (Fintype.card E) ≃ Σ q : Fin m, V q :=
    (Equiv.sumCongr eFin eFin).trans φ
  have hdiffFin : ∀ i : Fin (Fintype.card E),
      (φFin (Sum.inl i)).1 ≠ (φFin (Sum.inr i)).1 := fun i => hdiff (eFin i)
  have h := graph_contraction_le (Fintype.card E) V g hg_nn φFin hdiffFin
  let eArr : (Fin (Fintype.card E) → α) ≃ (E → α) := Equiv.arrowCongr eFin (Equiv.refl α)
  rw [← Equiv.sum_comp eArr]
  refine (le_of_eq ?_).trans h
  refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun q _ => ?_
  congr 1; funext v
  simp only [eArr, Equiv.arrowCongr, Equiv.coe_fn_mk, φFin,
    Equiv.symm_trans_apply, Equiv.sumCongr_symm]
  cases φ.symm ⟨q, v⟩ <;> simp

/-- Diagonal orthogonal projector `P` onto strings of `k` distinct elements of `𝔽_{2^l}`
    (`app_batch.tex:141–142`). -/
def distinctProj (l k : ℕ) : HermitianMat (Fin k → GaloisField 2 l) ℂ :=
  ⟨Matrix.diagonal (fun x : Fin k → GaloisField 2 l => if Function.Injective x then (1 : ℂ) else 0), by
    change (Matrix.diagonal _ )ᴴ = _
    ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, RCLike.star_def]
    by_cases h : x = y
    · subst h; simp only [↓reduceIte]; split_ifs <;> simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, map_zero]⟩

lemma distinctProj_mat (l k : ℕ) :
    (distinctProj l k).mat =
      Matrix.diagonal (fun x : Fin k → GaloisField 2 l => if Function.Injective x then (1 : ℂ) else 0) :=
  rfl

lemma distinctProj_sq (l k : ℕ) :
    (distinctProj l k).mat * (distinctProj l k).mat = (distinctProj l k).mat := by
  ext x y
  simp only [distinctProj_mat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp only [↓reduceIte]; split_ifs <;> simp
  · rw [ite_eq_right h, ite_eq_right h]

lemma distinctProj_nonneg (l k : ℕ) : 0 ≤ distinctProj l k := by
  rw [HermitianMat.zero_le_iff]
  have heq : (distinctProj l k).mat = (distinctProj l k).matᴴ * (distinctProj l k).mat := by
    rw [(distinctProj l k).H.eq, distinctProj_sq]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma distinctProj_le_one (l k : ℕ) : distinctProj l k ≤ 1 := by
  rw [← sub_nonneg, HermitianMat.zero_le_iff]
  let Q : Matrix (Fin k → GaloisField 2 l) (Fin k → GaloisField 2 l) ℂ :=
    Matrix.diagonal (fun x => if Function.Injective x then 0 else 1)
  have hQ : (1 - distinctProj l k).mat = Qᴴ * Q := by
    ext x y
    simp only [HermitianMat.mat_sub, HermitianMat.mat_one, distinctProj_mat, Q,
      Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
    have hQH : Qᴴ = Q := by
      ext a b; simp only [Q, Matrix.conjTranspose_apply, Matrix.diagonal_apply, RCLike.star_def]
      by_cases h : a = b
      · subst h; simp only [↓reduceIte]; split_ifs <;> simp
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, map_zero]
    rw [hQH]
    change (if x = y then (1 : ℂ) else 0) - (if x = y then if Function.Injective x then 1 else 0 else 0) =
      (Q * Q) x y
    simp only [Q, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp only [↓reduceIte]; split_ifs <;> norm_num
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, sub_zero]
  rw [hQ]
  exact Matrix.posSemidef_conjTranspose_mul_self Q

lemma distinctProj_conj_apply (l k : ℕ) (A : HermitianMat (Fin k → GaloisField 2 l) ℂ)
    (x y : Fin k → GaloisField 2 l) :
    (HermitianMat.conj (distinctProj l k).mat A).mat x y =
      if Function.Injective x ∧ Function.Injective y then A.mat x y else 0 := by
  rw [HermitianMat.conj_apply_mat, (distinctProj l k).H.eq, distinctProj_mat,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hx : Function.Injective x <;> by_cases hy : Function.Injective y <;> simp [hx, hy]

/-- `k`-fold tensor factor `(I + b O_c)^{⊗ k}` (`app_batch.tex:103, 143`). -/
def involutionTensor {l k : ℕ} (hl : 0 < l) (b : ℝ) (c : Fin (4 * k) → GaloisField 2 l) :
    HermitianMat (Fin k → GaloisField 2 l) ℂ :=
  hermitianPiProd (fun _ : Fin k => (1 : HermitianMat (GaloisField 2 l) ℂ) + b • realInvolution hl c)

lemma involutionTensor_mat_apply {l k : ℕ} (hl : 0 < l) (b : ℝ) (c : Fin (4 * k) → GaloisField 2 l)
    (x y : Fin k → GaloisField 2 l) :
    (involutionTensor hl b c).mat x y =
      ∏ r : Fin k, ((if x r = y r then (1 : ℂ) else 0) + (b : ℂ) * (realInvolution hl c).mat (x r) (y r)) := by
  change (Matrix.piProd (fun _ : Fin k => ((1 : HermitianMat (GaloisField 2 l) ℂ) + b • realInvolution hl c).mat)) x y = _
  simp only [Matrix.piProd, Matrix.of_apply, HermitianMat.mat_add, HermitianMat.mat_one,
    HermitianMat.mat_smul, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Complex.real_smul]

lemma one_add_smul_realInvolution_nonneg {l k : ℕ} (hl : 0 < l) {b : ℝ} (hb : |b| ≤ 1)
    (c : Fin (4 * k) → GaloisField 2 l) :
    (0 : HermitianMat (GaloisField 2 l) ℂ) ≤ 1 + b • realInvolution hl c := by
  rw [HermitianMat.zero_le_iff]
  have hb1 : 0 ≤ (1 + b) / 2 := by linarith [(abs_le.mp hb).1]
  have hb2 : 0 ≤ (1 - b) / 2 := by linarith [(abs_le.mp hb).2]
  let Ppos : Matrix (GaloisField 2 l) (GaloisField 2 l) ℂ := 1 + (realInvolution hl c).mat
  let Pneg : Matrix (GaloisField 2 l) (GaloisField 2 l) ℂ := 1 - (realInvolution hl c).mat
  have hPpos_H : Pposᴴ = Ppos := by
    simp [Ppos, Matrix.conjTranspose_add, (realInvolution hl c).H.eq]
  have hPneg_H : Pnegᴴ = Pneg := by
    simp [Pneg, Matrix.conjTranspose_sub, (realInvolution hl c).H.eq]
  have hPpos_sq : Pposᴴ * Ppos = (2 : ℂ) • Ppos := by
    rw [hPpos_H]
    dsimp only [Ppos]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      realInvolution_sq_one]
    ext x y; simp; ring
  have hPneg_sq : Pnegᴴ * Pneg = (2 : ℂ) • Pneg := by
    rw [hPneg_H]
    dsimp only [Pneg]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      realInvolution_sq_one]
    ext x y; simp; ring
  have hPpos_psd : Ppos.PosSemidef := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self Ppos).smul (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num)
    rw [hPpos_sq] at h
    convert h using 1
    ext x y; simp [Complex.real_smul]
  have hPneg_psd : Pneg.PosSemidef := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self Pneg).smul (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num)
    rw [hPneg_sq] at h
    convert h using 1
    ext x y; simp [Complex.real_smul]
  have hdecomp : (1 + b • realInvolution hl c).mat =
      ((1 + b) / 2 : ℝ) • Ppos + ((1 - b) / 2 : ℝ) • Pneg := by
    ext x y
    simp only [HermitianMat.mat_add, HermitianMat.mat_one, HermitianMat.mat_smul, Ppos, Pneg,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  rw [hdecomp]
  exact (hPpos_psd.smul hb1).add (hPneg_psd.smul hb2)

/-- Helper: Kronecker product of two PSD Hermitian matrices is PSD. -/
lemma hermitian_kronecker_nonneg {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : HermitianMat α ℂ} {B : HermitianMat β ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ A.kronecker B := by
  rw [HermitianMat.zero_le_iff, HermitianMat.kronecker_mat]
  let M : Matrix (α × β) (α × β) ℂ := Matrix.kroneckerMap (· * ·) A.sqrt.mat B.sqrt.mat
  have hM : Mᴴ * M = Matrix.kroneckerMap (· * ·) A.mat B.mat := by
    have hH : Mᴴ = Matrix.kroneckerMap (· * ·) A.sqrt.matᴴ B.sqrt.matᴴ := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [M, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    rw [hH, ← Matrix.mul_kronecker_mul, A.sqrt.H.eq, B.sqrt.H.eq,
      HermitianMat.sqrt_sq hA, HermitianMat.sqrt_sq hB]
  rw [← hM]
  exact Matrix.posSemidef_conjTranspose_mul_self M

/-- Helper: `hermitianPiProd` of PSD Hermitian matrices is PSD. -/
lemma hermitianPiProd_nonneg {r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Fin r → HermitianMat α ℂ) (hA : ∀ i, 0 ≤ A i) :
    0 ≤ hermitianPiProd A := by
  rw [HermitianMat.zero_le_iff]
  let M : Matrix (Fin r → α) (Fin r → α) ℂ := Matrix.piProd (fun i => (A i).sqrt.mat)
  have hM : Mᴴ * M = (hermitianPiProd A).mat := by
    ext x y
    change (Mᴴ * M) x y = Matrix.piProd (fun i => (A i).mat) x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, Matrix.piProd, Matrix.of_apply]
    have hprod : (∑ z : Fin r → α,
        star (∏ i : Fin r, (A i).sqrt.mat (z i) (x i)) * ∏ i : Fin r, (A i).sqrt.mat (z i) (y i)) =
        ∏ i : Fin r, ∑ u : α, star ((A i).sqrt.mat u (x i)) * (A i).sqrt.mat u (y i) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [star_prod, ← Finset.prod_mul_distrib]
    rw [hprod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hsq := congrFun₂ (HermitianMat.sqrt_sq (hA i)) (x i) (y i)
    nth_rw 1 [← (A i).sqrt.H.eq] at hsq
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using hsq
  rw [← hM]
  exact Matrix.posSemidef_conjTranspose_mul_self M

lemma involutionTensor_nonneg {l k : ℕ} (hl : 0 < l) {b : ℝ} (hb : |b| ≤ 1)
    (c : Fin (4 * k) → GaloisField 2 l) :
    0 ≤ involutionTensor hl b c :=
  hermitianPiProd_nonneg _ (fun _ => one_add_smul_realInvolution_nonneg hl hb c)

private lemma trace_mul_hermitian_im_zero {γ : Type*} [Fintype γ] [DecidableEq γ]
    (X Y : HermitianMat γ ℂ) : (X.mat * Y.mat).trace.im = 0 := by
  have hconj : star (X.mat * Y.mat).trace = (X.mat * Y.mat).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, X.H.eq, Y.H.eq, Matrix.trace_mul_comm]
  have h := congrArg Complex.im hconj
  simp only [RCLike.star_def, Complex.conj_im] at h
  linarith

/-- Helper: `⟪A₁ ⊗ B₁, A₂ ⊗ B₂⟫_ℝ = ⟪A₁, A₂⟫_ℝ * ⟪B₁, B₂⟫_ℝ`. -/
lemma hermitian_kronecker_inner {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A₁ A₂ : HermitianMat α ℂ) (B₁ B₂ : HermitianMat β ℂ) :
    ⟪A₁.kronecker B₁, A₂.kronecker B₂⟫_ℝ = ⟪A₁, A₂⟫_ℝ * ⟪B₁, B₂⟫_ℝ := by
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  simp only [RCLike.re_to_complex, HermitianMat.kronecker_mat]
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Complex.mul_re,
    trace_mul_hermitian_im_zero A₁ A₂, trace_mul_hermitian_im_zero B₁ B₂, mul_zero, sub_zero]

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hfs : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hga ih' hfs (hfa.trans hga)

/-- Phase-moment operator `G_b = E_c[(I + b O_c)^{⊗ 2k}]` (`app_batch.tex:143`) on
    `(Fin k → 𝔽_{2^l}) × (Fin k → 𝔽_{2^l})`. -/
def phaseMomentOp {l k : ℕ} (hl : 0 < l) (b : ℝ) :
    HermitianMat ((Fin k → GaloisField 2 l) × (Fin k → GaloisField 2 l)) ℂ :=
  ∑ c : Fin (4 * k) → GaloisField 2 l,
    (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l) c : ℝ) •
      ((involutionTensor hl b c).kronecker (involutionTensor hl b c))

lemma phaseMomentOp_nonneg {l k : ℕ} (hl : 0 < l) {b : ℝ} (hb : |b| ≤ 1) :
    0 ≤ phaseMomentOp hl (k := k) b := by
  refine Finset.sum_nonneg fun c _ => smul_nonneg (prob_nonneg _ c) ?_
  exact hermitian_kronecker_nonneg (involutionTensor_nonneg hl hb c) (involutionTensor_nonneg hl hb c)

/-- Pure-pair core of `eq:phase-moment`: for any two vectors `w₁, w₂` supported on injective
    `k`-tuples with `‖w₁‖₂² ≤ 1` and `‖w₂‖₂² ≤ 1`,
    `E_c[ Re(⟨w₁ | (I + b O_c)^{⊗ k} | w₁⟩ * ⟨w₂ | (I + b O_c)^{⊗ k} | w₂⟩) ] ≤ 1 + ∑_{s=1}^{2k} (4k / √d)^s`. -/
private lemma real_involutions_contraction_pure {l k : ℕ} (hl : 0 < l) {b : ℝ} (hb : |b| ≤ 1)
    (w₁ w₂ : (Fin k → GaloisField 2 l) → ℂ)
    (hsupp₁ : ∀ x, ¬ Function.Injective x → w₁ x = 0)
    (hsupp₂ : ∀ x, ¬ Function.Injective x → w₂ x = 0)
    (hnorm₁ : ∑ x : Fin k → GaloisField 2 l, ‖w₁ x‖ ^ 2 ≤ 1)
    (hnorm₂ : ∑ x : Fin k → GaloisField 2 l, ‖w₂ x‖ ^ 2 ≤ 1) :
    probExpect (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l))
      (fun c =>
        ((∑ x₁ : Fin k → GaloisField 2 l, ∑ y₁ : Fin k → GaloisField 2 l,
            star (w₁ x₁) * w₁ y₁ * (involutionTensor hl b c).mat x₁ y₁) *
         (∑ x₂ : Fin k → GaloisField 2 l, ∑ y₂ : Fin k → GaloisField 2 l,
            star (w₂ x₂) * w₂ y₂ * (involutionTensor hl b c).mat x₂ y₂)).re) ≤
      1 + ∑ s ∈ Finset.Icc 1 (2 * k), ((4 * (k : ℝ)) / Real.sqrt ((2 ^ l : ℕ) : ℝ)) ^ s := by
  classical
  -- Rewrite the product over `2k` positions `Fin 2 × Fin k` and expand by active subset `S`.
  let W (x : Fin 4 → Fin k → GaloisField 2 l) : ℂ :=
    star (w₁ (x 0)) * w₁ (x 1) * (star (w₂ (x 2)) * w₂ (x 3))
  let slotX (x : Fin 4 → Fin k → GaloisField 2 l) (t : Fin 2 × Fin k) : GaloisField 2 l :=
    if t.1 = 0 then x 0 t.2 else x 2 t.2
  let slotY (x : Fin 4 → Fin k → GaloisField 2 l) (t : Fin 2 × Fin k) : GaloisField 2 l :=
    if t.1 = 0 then x 1 t.2 else x 3 t.2
  -- Rewrite the inner product for a fixed `c` as a sum over `S : Finset (Fin 2 × Fin k)`.
  let termS (S : Finset (Fin 2 × Fin k)) (c : Fin (4 * k) → GaloisField 2 l) : ℂ :=
    ∑ x : Fin 4 → Fin k → GaloisField 2 l,
      W x *
      (∏ t ∈ Sᶜ, if slotX x t = slotY x t then (1 : ℂ) else 0) *
      (∏ t ∈ S, (b : ℂ) * (realInvolution hl c).mat (slotX x t) (slotY x t))
  have hexpand_c : ∀ c : Fin (4 * k) → GaloisField 2 l,
      (∑ x₁, ∑ y₁, star (w₁ x₁) * w₁ y₁ * (involutionTensor hl b c).mat x₁ y₁) *
      (∑ x₂, ∑ y₂, star (w₂ x₂) * w₂ y₂ * (involutionTensor hl b c).mat x₂ y₂) =
      ∑ S : Finset (Fin 2 × Fin k), termS S c := by
    intro c
    -- Combine the 4 sums into `x : Fin 4 → Fin k → GaloisField 2 l`.
    let e4 : ((Fin k → GaloisField 2 l) × (Fin k → GaloisField 2 l)) ×
        ((Fin k → GaloisField 2 l) × (Fin k → GaloisField 2 l)) ≃
        (Fin 4 → Fin k → GaloisField 2 l) :=
      { toFun := fun p q =>
          match q with
          | ⟨0, _⟩ => p.1.1
          | ⟨1, _⟩ => p.1.2
          | ⟨2, _⟩ => p.2.1
          | ⟨3, _⟩ => p.2.2
        invFun := fun x => ((x 0, x 1), (x 2, x 3))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun x => by funext q; fin_cases q <;> rfl }
    have h4sum :
        (∑ x₁, ∑ y₁, star (w₁ x₁) * w₁ y₁ * (involutionTensor hl b c).mat x₁ y₁) *
        (∑ x₂, ∑ y₂, star (w₂ x₂) * w₂ y₂ * (involutionTensor hl b c).mat x₂ y₂) =
        ∑ x : Fin 4 → Fin k → GaloisField 2 l,
          W x * ∏ t : Fin 2 × Fin k,
            ((if slotX x t = slotY x t then (1 : ℂ) else 0) +
              (b : ℂ) * (realInvolution hl c).mat (slotX x t) (slotY x t)) := by
      rw [← Equiv.sum_comp e4]
      simp_rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ =>
        Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun y₂ _ => ?_
      rw [Fintype.prod_prod_type, Fin.prod_univ_two, involutionTensor_mat_apply,
        involutionTensor_mat_apply]
      dsimp only [W, slotX, slotY, e4, Equiv.coe_fn_mk]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      ring
    rw [h4sum]
    have hprod_add : ∀ x : Fin 4 → Fin k → GaloisField 2 l,
        (∏ t : Fin 2 × Fin k,
          ((if slotX x t = slotY x t then (1 : ℂ) else 0) +
            (b : ℂ) * (realInvolution hl c).mat (slotX x t) (slotY x t))) =
        ∑ S : Finset (Fin 2 × Fin k),
          (∏ t ∈ Sᶜ, if slotX x t = slotY x t then (1 : ℂ) else 0) *
          (∏ t ∈ S, (b : ℂ) * (realInvolution hl c).mat (slotX x t) (slotY x t)) := by
      intro x
      have hcomm : (∏ t : Fin 2 × Fin k,
          ((if slotX x t = slotY x t then (1 : ℂ) else 0) +
            (b : ℂ) * (realInvolution hl c).mat (slotX x t) (slotY x t))) =
          ∏ t : Fin 2 × Fin k,
            ((b : ℂ) * (realInvolution hl c).mat (slotX x t) (slotY x t) +
              (if slotX x t = slotY x t then (1 : ℂ) else 0)) :=
        Finset.prod_congr rfl fun t _ => add_comm _ _
      rw [hcomm, Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hsc : Finset.univ \ S = Sᶜ := by ext t; simp
      rw [hsc, mul_comm]
    simp_rw [hprod_add, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => by ring
  -- Swap `probExpect` with `∑ S`!
  have hswap :
      probExpect (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l))
        (fun c =>
          ((∑ x₁, ∑ y₁, star (w₁ x₁) * w₁ y₁ * (involutionTensor hl b c).mat x₁ y₁) *
           (∑ x₂, ∑ y₂, star (w₂ x₂) * w₂ y₂ * (involutionTensor hl b c).mat x₂ y₂)).re) =
      ∑ S : Finset (Fin 2 × Fin k),
        probExpect (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l))
          (fun c => (termS S c).re) := by
    simp_rw [hexpand_c, Complex.re_sum, probExpect, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hswap]
  -- Bound the `S = ∅` term by `1`, and every nonempty `S` of size `s` by `doubleFactOdd s / (√d)^s`!
  have hS_empty :
      probExpect (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l))
        (fun c => (termS ∅ c).re) ≤ 1 := by
    have hval : ∀ c, (termS ∅ c).re = (∑ x₁, ‖w₁ x₁‖ ^ 2) * (∑ x₂, ‖w₂ x₂‖ ^ 2) := by
      intro c
      have htc : termS ∅ c =
          (((∑ x₁, ‖w₁ x₁‖ ^ 2) * (∑ x₂, ‖w₂ x₂‖ ^ 2) : ℝ) : ℂ) := by
        dsimp only [termS]
        simp only [Finset.prod_empty, mul_one, Finset.compl_empty]
        let e4 : ((Fin k → GaloisField 2 l) × (Fin k → GaloisField 2 l)) ×
            ((Fin k → GaloisField 2 l) × (Fin k → GaloisField 2 l)) ≃
            (Fin 4 → Fin k → GaloisField 2 l) :=
          { toFun := fun p q =>
              match q with
              | ⟨0, _⟩ => p.1.1
              | ⟨1, _⟩ => p.1.2
              | ⟨2, _⟩ => p.2.1
              | ⟨3, _⟩ => p.2.2
            invFun := fun x => ((x 0, x 1), (x 2, x 3))
            left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
            right_inv := fun x => by funext q; fin_cases q <;> rfl }
        rw [← Equiv.sum_comp e4]
        simp_rw [Fintype.sum_prod_type]
        have hdiag : ∀ x₁ y₁ x₂ y₂ : Fin k → GaloisField 2 l,
            (∏ t : Fin 2 × Fin k, if slotX (e4 ((x₁, y₁), (x₂, y₂))) t =
              slotY (e4 ((x₁, y₁), (x₂, y₂))) t then (1 : ℂ) else 0) =
            if x₁ = y₁ ∧ x₂ = y₂ then 1 else 0 := by
          intro x₁ y₁ x₂ y₂
          rw [Fintype.prod_prod_type, Fin.prod_univ_two]
          dsimp only [slotX, slotY, e4, Equiv.coe_fn_mk]
          simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
          by_cases h1 : x₁ = y₁
          · by_cases h2 : x₂ = y₂
            · subst h1; subst h2; simp
            · rw [ite_eq_right (fun h => h2 h.2)]
              obtain ⟨r, hr⟩ : ∃ r, x₂ r ≠ y₂ r := by
                by_contra hall; push Not at hall; exact h2 (funext hall)
              rw [Finset.prod_eq_zero (f := fun r => if x₂ r = y₂ r then (1 : ℂ) else 0)
                (Finset.mem_univ r) (ite_eq_right hr), mul_zero]
          · rw [ite_eq_right (fun h => h1 h.1)]
            obtain ⟨r, hr⟩ : ∃ r, x₁ r ≠ y₁ r := by
              by_contra hall; push Not at hall; exact h1 (funext hall)
            rw [Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr), zero_mul]
        simp_rw [hdiag]
        have h1 : ∀ x₁ x₂ : Fin k → GaloisField 2 l,
            (∑ y₂ : Fin k → GaloisField 2 l,
              W (e4 ((x₁, x₁), (x₂, y₂))) * (if x₁ = x₁ ∧ x₂ = y₂ then (1 : ℂ) else 0)) =
            (((‖w₁ x₁‖ ^ 2 * ‖w₂ x₂‖ ^ 2 : ℝ) : ℂ)) := by
          intro x₁ x₂
          rw [Finset.sum_eq_single x₂]
          · simp only [true_and, ↓reduceIte, mul_one, W, e4, Equiv.coe_fn_mk, RCLike.star_def,
              Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
          · intro y₂ _ hy₂; rw [ite_eq_right (fun h => hy₂ h.2.symm), mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        have h2 : ∀ x₁ : Fin k → GaloisField 2 l,
            (∑ y₁, ∑ x₂, ∑ y₂,
              W (e4 ((x₁, y₁), (x₂, y₂))) * (if x₁ = y₁ ∧ x₂ = y₂ then (1 : ℂ) else 0)) =
            ∑ x₂, (((‖w₁ x₁‖ ^ 2 * ‖w₂ x₂‖ ^ 2 : ℝ) : ℂ)) := by
          intro x₁
          rw [Finset.sum_eq_single x₁]
          · exact Finset.sum_congr rfl fun x₂ _ => h1 x₁ x₂
          · intro y₁ _ hy₁
            refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun y₂ _ => ?_
            rw [ite_eq_right (fun h => hy₁ h.1.symm), mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        simp_rw [h2]
        rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => by rw [Complex.ofReal_mul]
      rw [htc, Complex.ofReal_re]
    simp_rw [hval, probExpect_const]
    have hnn₁ : 0 ≤ ∑ x₁, ‖w₁ x₁‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn₂ : 0 ≤ ∑ x₂, ‖w₂ x₂‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  -- Key bound for any subset `S` of cardinality `s = S.card`:
  have hS_bound : ∀ S : Finset (Fin 2 × Fin k),
      probExpect (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l))
        (fun c => (termS S c).re) ≤
      (doubleFactOdd S.card : ℝ) * ((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹) ^ S.card := by
    intro S
    set s := S.card
    have hs_le : 2 * s ≤ 4 * k := by
      have hsc : s ≤ Fintype.card (Fin 2 × Fin k) := Finset.card_le_univ S
      simp only [Fintype.card_prod, Fintype.card_fin] at hsc
      omega
    -- Enumerate active positions `S` via `eS : Fin s ≃ {t // t ∈ S}`.
    let eS : Fin s ≃ {t : Fin 2 × Fin k // t ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    -- Map `Fin (2 * s)` to the `2s` active slots in `Fin 4 × Fin k`!
    let activeSlot (j : Fin (2 * s)) : Fin 4 × Fin k :=
      if hj : j.val < s then
        let t := (eS ⟨j.val, hj⟩).1
        (if t.1 = 0 then 0 else 2, t.2)
      else
        let t := (eS ⟨j.val - s, by omega⟩).1
        (if t.1 = 0 then 1 else 3, t.2)
    have hactive_inj : Function.Injective activeSlot := by
      have hfin02 : ∀ a b : Fin 2,
          (if a = 0 then (0 : Fin 4) else 2) = (if b = 0 then 0 else 2) → a = b := by decide
      have hfin13 : ∀ a b : Fin 2,
          (if a = 0 then (1 : Fin 4) else 3) = (if b = 0 then 1 else 3) → a = b := by decide
      intro j₁ j₂ heq
      dsimp only [activeSlot] at heq
      by_cases h1 : j₁.val < s <;> by_cases h2 : j₂.val < s
      · rw [dite_eq_left h1, dite_eq_left h2] at heq
        have h12 : (eS ⟨j₁.val, h1⟩).1 = (eS ⟨j₂.val, h2⟩).1 :=
          Prod.ext (hfin02 _ _ (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
        have hsub : (⟨j₁.val, h1⟩ : Fin s) = ⟨j₂.val, h2⟩ := eS.injective (Subtype.ext h12)
        exact Fin.ext (by simpa using congrArg Fin.val hsub)
      · rw [dite_eq_left h1, dite_eq_right h2] at heq
        have hp1 := (Prod.mk.inj heq).1
        split_ifs at hp1 <;> simp at hp1
      · rw [dite_eq_right h1, dite_eq_left h2] at heq
        have hp1 := (Prod.mk.inj heq).1
        split_ifs at hp1 <;> simp at hp1
      · rw [dite_eq_right h1, dite_eq_right h2] at heq
        have h12 : (eS ⟨j₁.val - s, by omega⟩).1 = (eS ⟨j₂.val - s, by omega⟩).1 :=
          Prod.ext (hfin13 _ _ (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
        have hsub : (⟨j₁.val - s, by omega⟩ : Fin s) = ⟨j₂.val - s, by omega⟩ :=
          eS.injective (Subtype.ext h12)
        have hval := congrArg Fin.val hsub
        dsimp only at hval
        exact Fin.ext (by omega)
    -- Push `probExpect` inside the sum over `x` and apply `poly_4k_wise_sign_moment`!
    have hpull_exp :
        probExpect (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l))
          (fun c => (termS S c).re) =
        ∑ x : Fin 4 → Fin k → GaloisField 2 l,
          ((W x *
            (∏ t ∈ Sᶜ, if slotX x t = slotY x t then (1 : ℂ) else 0) *
            (∏ t ∈ S, (b : ℂ) * hadamardLMat hl (slotX x t) (slotY x t))).re) *
          (if ∀ a : GaloisField 2 l,
              Even (Finset.univ.filter (fun j : Fin (2 * s) => x (activeSlot j).1 (activeSlot j).2 = a)).card
           then (1 : ℝ) else 0) := by
      -- For each `c` and `x`, factor out `∏ j : Fin (2 * s), polySign hl c (x (activeSlot j).1 (activeSlot j).2)`.
      have hsign_prod : ∀ (c : Fin (4 * k) → GaloisField 2 l) (x : Fin 4 → Fin k → GaloisField 2 l),
          (∏ t ∈ S, (b : ℂ) * (realInvolution hl c).mat (slotX x t) (slotY x t)) =
          (∏ t ∈ S, (b : ℂ) * hadamardLMat hl (slotX x t) (slotY x t)) *
          (((∏ j : Fin (2 * s), polySign hl c (x (activeSlot j).1 (activeSlot j).2) : ℝ) : ℂ)) := by
        intro c x
        simp_rw [realInvolution_entry]
        have hsplit : (∏ t ∈ S, (b : ℂ) * ((polySign hl c (slotX x t) : ℂ) *
            hadamardLMat hl (slotX x t) (slotY x t) * (polySign hl c (slotY x t) : ℂ))) =
            (∏ t ∈ S, (b : ℂ) * hadamardLMat hl (slotX x t) (slotY x t)) *
            (∏ t ∈ S, ((polySign hl c (slotX x t) * polySign hl c (slotY x t) : ℝ) : ℂ)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun t _ => by rw [Complex.ofReal_mul]; ring
        rw [hsplit]
        congr 1
        rw [← Complex.ofReal_prod]
        congr 1
        rw [← Finset.prod_coe_sort S, ← Equiv.prod_comp eS]
        have h2s : (∏ j : Fin (2 * s), polySign hl c (x (activeSlot j).1 (activeSlot j).2)) =
            (∏ i : Fin s, polySign hl c (x (activeSlot ⟨i.val, by omega⟩).1 (activeSlot ⟨i.val, by omega⟩).2)) *
            (∏ i : Fin s, polySign hl c (x (activeSlot ⟨i.val + s, by omega⟩).1 (activeSlot ⟨i.val + s, by omega⟩).2)) := by
          let eSplit : Fin s ⊕ Fin s ≃ Fin (2 * s) :=
            { toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨i.val + s, by omega⟩)
              invFun := fun j => if h : j.val < s then Sum.inl ⟨j.val, h⟩ else Sum.inr ⟨j.val - s, by omega⟩
              left_inv := fun u => by
                cases u with
                | inl i => simp [i.isLt]
                | inr i =>
                    have hnot : ¬ (i.val + s < s) := by omega
                    dsimp only [Sum.elim_inr]
                    rw [dite_eq_right hnot]
                    congr 1; exact Fin.ext (by dsimp; omega)
              right_inv := fun j => by
                dsimp only
                by_cases h : j.val < s
                · rw [dite_eq_left h]; exact Fin.ext rfl
                · rw [dite_eq_right h]; exact Fin.ext (by dsimp; omega) }
          rw [← Equiv.prod_comp eSplit, Fintype.prod_sum_type]
          rfl
        rw [h2s, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have h1 : activeSlot ⟨i.val, by omega⟩ =
            (if (eS i).1.1 = 0 then 0 else 2, (eS i).1.2) := by
          dsimp only [activeSlot]; rw [dite_eq_left i.isLt]
        have h2 : activeSlot ⟨i.val + s, by omega⟩ =
            (if (eS i).1.1 = 0 then 1 else 3, (eS i).1.2) := by
          dsimp only [activeSlot]
          have hnot : ¬ (i.val + s < s) := by omega
          rw [dite_eq_right hnot]
          have hidx : (⟨i.val + s - s, by omega⟩ : Fin s) = i := Fin.ext (by dsimp; omega)
          rw [hidx]
        rw [h1, h2]
        dsimp only [slotX, slotY]
        split_ifs <;> rfl
      have hterm_re : ∀ c, (termS S c).re =
          ∑ x : Fin 4 → Fin k → GaloisField 2 l,
            ((W x *
              (∏ t ∈ Sᶜ, if slotX x t = slotY x t then (1 : ℂ) else 0) *
              (∏ t ∈ S, (b : ℂ) * hadamardLMat hl (slotX x t) (slotY x t))).re) *
            (∏ j : Fin (2 * s), polySign hl c (x (activeSlot j).1 (activeSlot j).2)) := by
        intro c
        dsimp only [termS]
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hsign_prod c x, ← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
      simp_rw [hterm_re, probExpect, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hm := poly_4k_wise_sign_moment (l := l) (k := k) (m := 2 * s) hl hs_le
        (fun j => x (activeSlot j).1 (activeSlot j).2)
      dsimp only [probExpect] at hm
      rw [← hm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hpull_exp]
    -- Step 2: Take absolute values, apply `|b| ≤ 1`, `‖hadamardLMat‖ = (√(2^l))⁻¹`, and bound
    -- `1_{even mult} ≤ ∑ π : FpfInvolution (2 * s), 1_{∀ j, z (π j) = z j}`!
    let g4 : Fin 4 → (Fin k → GaloisField 2 l) → ℝ := fun q f =>
      if q = 0 ∨ q = 1 then ‖w₁ f‖ else ‖w₂ f‖
    have hg4_nn : ∀ q f, 0 ≤ g4 q f := fun q f => by dsimp only [g4]; split_ifs <;> exact norm_nonneg _
    have hnormW : ∀ x : Fin 4 → Fin k → GaloisField 2 l, ‖W x‖ = ∏ q : Fin 4, g4 q (x q) := by
      intro x
      rw [Fin.prod_univ_four]
      simp only [W, g4, norm_mul, norm_star, ↓reduceIte, or_true, true_or]
      have h2 : ¬ ((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1) := by decide
      have h3 : ¬ ((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1) := by decide
      rw [ite_eq_right h2, ite_eq_right h3]
      ring
    have hH_norm : ∀ x : Fin 4 → Fin k → GaloisField 2 l,
        ‖∏ t ∈ S, (b : ℂ) * hadamardLMat hl (slotX x t) (slotY x t)‖ ≤
          ((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹) ^ s := by
      intro x
      rw [norm_prod]
      have hle : ∀ t ∈ S, ‖(b : ℂ) * hadamardLMat hl (slotX x t) (slotY x t)‖ ≤
          (Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ := fun t _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hadamardLMat_entry_norm]
        calc
          |b| * (Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹
            ≤ 1 * (Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr (Real.sqrt_nonneg _))
          _ = (Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ := one_mul _
      calc
        ∏ t ∈ S, ‖(b : ℂ) * hadamardLMat hl (slotX x t) (slotY x t)‖
          ≤ ∏ _t ∈ S, (Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ :=
            prod_le_prod_nonneg (fun t _ => norm_nonneg _) hle
        _ = ((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹) ^ s := by rw [Finset.prod_const]
    have hmatch_le : ∀ x : Fin 4 → Fin k → GaloisField 2 l,
        (if ∀ a : GaloisField 2 l,
            Even (Finset.univ.filter (fun j : Fin (2 * s) => x (activeSlot j).1 (activeSlot j).2 = a)).card
         then (1 : ℝ) else 0) ≤
        ∑ π : FpfInvolution (2 * s),
          if ∀ j : Fin (2 * s), x (activeSlot (π.1 j)).1 (activeSlot (π.1 j)).2 =
              x (activeSlot j).1 (activeSlot j).2 then (1 : ℝ) else 0 := by
      intro x
      by_cases hev : ∀ a : GaloisField 2 l,
          Even (Finset.univ.filter (fun j : Fin (2 * s) => x (activeSlot j).1 (activeSlot j).2 = a)).card
      · rw [ite_eq_left hev]
        obtain ⟨π₀, hπ₀⟩ := even_mult_exists_fpfInvolution
          (fun j => x (activeSlot j).1 (activeSlot j).2) hev
        have h1 : (if ∀ j : Fin (2 * s), x (activeSlot (π₀.1 j)).1 (activeSlot (π₀.1 j)).2 =
            x (activeSlot j).1 (activeSlot j).2 then (1 : ℝ) else 0) = 1 := ite_eq_left hπ₀
        calc
          (1 : ℝ) = if ∀ j : Fin (2 * s), x (activeSlot (π₀.1 j)).1 (activeSlot (π₀.1 j)).2 =
              x (activeSlot j).1 (activeSlot j).2 then (1 : ℝ) else 0 := h1.symm
          _ ≤ ∑ π : FpfInvolution (2 * s),
                if ∀ j : Fin (2 * s), x (activeSlot (π.1 j)).1 (activeSlot (π.1 j)).2 =
                  x (activeSlot j).1 (activeSlot j).2 then (1 : ℝ) else 0 :=
              Finset.single_le_sum
                (f := fun π : FpfInvolution (2 * s) =>
                  if ∀ j : Fin (2 * s), x (activeSlot (π.1 j)).1 (activeSlot (π.1 j)).2 =
                    x (activeSlot j).1 (activeSlot j).2 then (1 : ℝ) else 0)
                (fun π _ => by split_ifs <;> norm_num) (Finset.mem_univ π₀)
      · rw [ite_eq_right hev]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hterm_le :
        (∑ x : Fin 4 → Fin k → GaloisField 2 l,
          ((W x *
            (∏ t ∈ Sᶜ, if slotX x t = slotY x t then (1 : ℂ) else 0) *
            (∏ t ∈ S, (b : ℂ) * hadamardLMat hl (slotX x t) (slotY x t))).re) *
          (if ∀ a : GaloisField 2 l,
              Even (Finset.univ.filter (fun j : Fin (2 * s) => x (activeSlot j).1 (activeSlot j).2 = a)).card
           then (1 : ℝ) else 0)) ≤
        ((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹) ^ s *
        ∑ π : FpfInvolution (2 * s),
          ∑ x : Fin 4 → Fin k → GaloisField 2 l,
            (if (∀ t ∈ Sᶜ, slotX x t = slotY x t) ∧
                (∀ j : Fin (2 * s), x (activeSlot (π.1 j)).1 (activeSlot (π.1 j)).2 =
                  x (activeSlot j).1 (activeSlot j).2)
             then ∏ q : Fin 4, g4 q (x q) else 0) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hre_le :
          (W x * (∏ t ∈ Sᶜ, if slotX x t = slotY x t then (1 : ℂ) else 0) *
            (∏ t ∈ S, (b : ℂ) * hadamardLMat hl (slotX x t) (slotY x t))).re ≤
          (∏ q : Fin 4, g4 q (x q)) *
            (if ∀ t ∈ Sᶜ, slotX x t = slotY x t then (1 : ℝ) else 0) *
            ((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹) ^ s := by
        calc
          (W x * (∏ t ∈ Sᶜ, if slotX x t = slotY x t then (1 : ℂ) else 0) *
              (∏ t ∈ S, (b : ℂ) * hadamardLMat hl (slotX x t) (slotY x t))).re
            ≤ ‖W x * (∏ t ∈ Sᶜ, if slotX x t = slotY x t then (1 : ℂ) else 0) *
                (∏ t ∈ S, (b : ℂ) * hadamardLMat hl (slotX x t) (slotY x t))‖ :=
              Complex.re_le_norm _
          _ = ‖W x‖ * ‖∏ t ∈ Sᶜ, if slotX x t = slotY x t then (1 : ℂ) else 0‖ *
                ‖∏ t ∈ S, (b : ℂ) * hadamardLMat hl (slotX x t) (slotY x t)‖ := by
              rw [norm_mul, norm_mul]
          _ = (∏ q : Fin 4, g4 q (x q)) *
                (if ∀ t ∈ Sᶜ, slotX x t = slotY x t then (1 : ℝ) else 0) *
                ‖∏ t ∈ S, (b : ℂ) * hadamardLMat hl (slotX x t) (slotY x t)‖ := by
              rw [hnormW x]
              congr 2
              by_cases hall : ∀ t ∈ Sᶜ, slotX x t = slotY x t
              · rw [ite_eq_left hall]
                have h1 : (∏ t ∈ Sᶜ, if slotX x t = slotY x t then (1 : ℂ) else 0) = 1 :=
                  Finset.prod_eq_one fun t ht => ite_eq_left (hall t ht)
                rw [h1, norm_one]
              · rw [ite_eq_right hall]
                push Not at hall
                obtain ⟨t₀, ht₀, hne⟩ := hall
                rw [Finset.prod_eq_zero ht₀ (ite_eq_right hne), norm_zero]
          _ ≤ (∏ q : Fin 4, g4 q (x q)) *
                (if ∀ t ∈ Sᶜ, slotX x t = slotY x t then (1 : ℝ) else 0) *
                ((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹) ^ s := by
              refine mul_le_mul_of_nonneg_left (hH_norm x) (mul_nonneg
                (Finset.prod_nonneg fun q _ => hg4_nn q _) (by split_ifs <;> norm_num))
      have hfactor_nn : 0 ≤ (∏ q : Fin 4, g4 q (x q)) *
          (if ∀ t ∈ Sᶜ, slotX x t = slotY x t then (1 : ℝ) else 0) *
          ((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹) ^ s := by
        refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun q _ => hg4_nn q _)
          (by split_ifs <;> norm_num)) (by positivity)
      calc
        ((W x * (∏ t ∈ Sᶜ, if slotX x t = slotY x t then (1 : ℂ) else 0) *
            (∏ t ∈ S, (b : ℂ) * hadamardLMat hl (slotX x t) (slotY x t))).re) *
          (if ∀ a : GaloisField 2 l,
              Even (Finset.univ.filter (fun j : Fin (2 * s) => x (activeSlot j).1 (activeSlot j).2 = a)).card
           then (1 : ℝ) else 0)
          ≤ ((∏ q : Fin 4, g4 q (x q)) *
              (if ∀ t ∈ Sᶜ, slotX x t = slotY x t then (1 : ℝ) else 0) *
              ((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹) ^ s) *
            (∑ π : FpfInvolution (2 * s),
              if ∀ j : Fin (2 * s), x (activeSlot (π.1 j)).1 (activeSlot (π.1 j)).2 =
                x (activeSlot j).1 (activeSlot j).2 then (1 : ℝ) else 0) := by
            refine (mul_le_mul_of_nonneg_right hre_le (by split_ifs <;> norm_num)).trans
              (mul_le_mul_of_nonneg_left (hmatch_le x) hfactor_nn)
        _ = ((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹) ^ s *
            ∑ π : FpfInvolution (2 * s),
              if (∀ t ∈ Sᶜ, slotX x t = slotY x t) ∧
                 (∀ j : Fin (2 * s), x (activeSlot (π.1 j)).1 (activeSlot (π.1 j)).2 =
                   x (activeSlot j).1 (activeSlot j).2)
              then ∏ q : Fin 4, g4 q (x q) else 0 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun π _ => ?_
            by_cases h1 : ∀ t ∈ Sᶜ, slotX x t = slotY x t <;>
              by_cases h2 : ∀ j : Fin (2 * s), x (activeSlot (π.1 j)).1 (activeSlot (π.1 j)).2 =
                x (activeSlot j).1 (activeSlot j).2
            · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]; ring
            · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]; ring
            · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (fun h => h1 h.1)]; ring
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h1 h.1)]; ring
    -- Step 3: For EACH `π : FpfInvolution (2 * s)`, bound the inner sum over `x` by `1`!
    have hpi_le_one : ∀ π : FpfInvolution (2 * s),
        ∑ x : Fin 4 → Fin k → GaloisField 2 l,
          (if (∀ t ∈ Sᶜ, slotX x t = slotY x t) ∧
              (∀ j : Fin (2 * s), x (activeSlot (π.1 j)).1 (activeSlot (π.1 j)).2 =
                x (activeSlot j).1 (activeSlot j).2)
           then ∏ q : Fin 4, g4 q (x q) else 0) ≤ 1 := by
      intro π
      -- Combine active matching `π` and inactive pairs `(0,r)↔(1,r)` / `(2,r)↔(3,r)` into ONE
      -- fixed-point-free involution `M : Equiv.Perm (Fin 4 × Fin k)`!
      let slotToPair (u : Fin 4 × Fin k) : Fin 2 × Fin k :=
        (if u.1 = 0 ∨ u.1 = 1 then 0 else 1, u.2)
      let inactPartner (u : Fin 4 × Fin k) : Fin 4 × Fin k :=
        (match u.1 with
         | ⟨0, _⟩ => 1
         | ⟨1, _⟩ => 0
         | ⟨2, _⟩ => 3
         | ⟨3, _⟩ => 2, u.2)
      have hinact_inv : ∀ u, inactPartner (inactPartner u) = u := fun ⟨q, r⟩ => by
        dsimp only [inactPartner]; fin_cases q <;> rfl
      have hinact_ne : ∀ u, (inactPartner u).1 ≠ u.1 := fun ⟨q, r⟩ => by
        dsimp only [inactPartner]; fin_cases q <;> decide
      have hinact_pair : ∀ u, slotToPair (inactPartner u) = slotToPair u := fun ⟨q, r⟩ => by
        dsimp only [slotToPair, inactPartner]; fin_cases q <;> rfl
      have hactive_iff : ∀ u : Fin 4 × Fin k, (∃ j : Fin (2 * s), activeSlot j = u) ↔ slotToPair u ∈ S := by
        have hsp02 : ∀ a : Fin 2,
            (if (if a = 0 then (0 : Fin 4) else 2) = 0 ∨ (if a = 0 then (0 : Fin 4) else 2) = 1
             then (0 : Fin 2) else 1) = a := by decide
        have hsp13 : ∀ a : Fin 2,
            (if (if a = 0 then (1 : Fin 4) else 3) = 0 ∨ (if a = 0 then (1 : Fin 4) else 3) = 1
             then (0 : Fin 2) else 1) = a := by decide
        intro ⟨q, r⟩
        constructor
        · rintro ⟨j, hj⟩
          dsimp only [activeSlot] at hj
          by_cases h : j.val < s
          · rw [dite_eq_left h] at hj
            have hq := (Prod.mk.inj hj).1
            have hr := (Prod.mk.inj hj).2
            subst hr
            have hsp : slotToPair (q, (eS ⟨j.val, h⟩).1.2) = (eS ⟨j.val, h⟩).1 := by
              dsimp only [slotToPair]; rw [← hq]
              exact Prod.ext (hsp02 _) rfl
            rw [hsp]; exact (eS ⟨j.val, h⟩).2
          · rw [dite_eq_right h] at hj
            have hq := (Prod.mk.inj hj).1
            have hr := (Prod.mk.inj hj).2
            subst hr
            have hsp : slotToPair (q, (eS ⟨j.val - s, by omega⟩).1.2) = (eS ⟨j.val - s, by omega⟩).1 := by
              dsimp only [slotToPair]; rw [← hq]
              exact Prod.ext (hsp13 _) rfl
            rw [hsp]; exact (eS ⟨j.val - s, by omega⟩).2
        · intro hu
          let idx := eS.symm ⟨slotToPair (q, r), hu⟩
          have hidx : (eS idx).1 = slotToPair (q, r) := by
            dsimp only [idx]; rw [Equiv.apply_symm_apply]
          by_cases hq : q = 0 ∨ q = 2
          · refine ⟨⟨idx.val, by omega⟩, ?_⟩
            dsimp only [activeSlot]
            rw [dite_eq_left idx.isLt]
            have hfin : (⟨idx.val, idx.isLt⟩ : Fin s) = idx := Fin.ext rfl
            rw [hfin, hidx]
            rcases hq with rfl | rfl <;> simp [slotToPair]
          · refine ⟨⟨idx.val + s, by omega⟩, ?_⟩
            dsimp only [activeSlot]
            have hnot : ¬ (idx.val + s < s) := by omega
            rw [dite_eq_right hnot]
            have hfin : (⟨idx.val + s - s, by omega⟩ : Fin s) = idx := Fin.ext (by dsimp; omega)
            rw [hfin, hidx]
            fin_cases q
            · exact False.elim (hq (Or.inl rfl))
            · simp [slotToPair]
            · exact False.elim (hq (Or.inr rfl))
            · simp [slotToPair]
      let fM : Fin 4 × Fin k → Fin 4 × Fin k := fun u =>
        if h : ∃ j : Fin (2 * s), activeSlot j = u then
          activeSlot (π.1 (Classical.choose h))
        else inactPartner u
      have hfM_active : ∀ j : Fin (2 * s), fM (activeSlot j) = activeSlot (π.1 j) := by
        intro j
        have hex : ∃ j', activeSlot j' = activeSlot j := ⟨j, rfl⟩
        dsimp only [fM]
        rw [dite_eq_left hex]
        have hch : Classical.choose hex = j := hactive_inj (Classical.choose_spec hex)
        rw [hch]
      have hfM_inact : ∀ u, slotToPair u ∉ S → fM u = inactPartner u := by
        intro u hu
        dsimp only [fM]
        rw [dite_eq_right (fun h => hu ((hactive_iff u).mp h))]
      have hfM_inv : ∀ u, fM (fM u) = u := by
        intro u
        by_cases h : slotToPair u ∈ S
        · obtain ⟨j, rfl⟩ := (hactive_iff u).mpr h
          rw [hfM_active j, hfM_active (π.1 j), π.2.1 j]
        · rw [hfM_inact u h, hfM_inact (inactPartner u) (by rwa [hinact_pair]), hinact_inv u]
      have hfM_fpf : ∀ u, fM u ≠ u := by
        intro u
        by_cases h : slotToPair u ∈ S
        · obtain ⟨j, rfl⟩ := (hactive_iff u).mpr h
          rw [hfM_active j]
          exact fun heq => π.2.2 j (hactive_inj heq)
        · rw [hfM_inact u h]
          exact fun heq => hinact_ne u (congrArg Prod.fst heq)
      -- Equivalence of constraints: `(Sᶜ matching ∧ π matching) ↔ (∀ u, x (fM u).1 (fM u).2 = x u.1 u.2)`.
      have hcond_iff : ∀ x : Fin 4 → Fin k → GaloisField 2 l,
          ((∀ t ∈ Sᶜ, slotX x t = slotY x t) ∧
           (∀ j : Fin (2 * s), x (activeSlot (π.1 j)).1 (activeSlot (π.1 j)).2 =
             x (activeSlot j).1 (activeSlot j).2)) ↔
          (∀ u : Fin 4 × Fin k, x (fM u).1 (fM u).2 = x u.1 u.2) := by
        intro x
        constructor
        · rintro ⟨hin, hac⟩ u
          by_cases h : slotToPair u ∈ S
          · obtain ⟨j, rfl⟩ := (hactive_iff u).mpr h
            rw [hfM_active j]; exact hac j
          · rw [hfM_inact u h]
            have ht : slotToPair u ∈ Sᶜ := Finset.mem_compl.mpr h
            have hxy := hin (slotToPair u) ht
            rcases u with ⟨q, r⟩
            fin_cases q
            · exact hxy.symm
            · exact hxy
            · exact hxy.symm
            · exact hxy
        · intro hall
          refine ⟨fun t ht => ?_, fun j => ?_⟩
          · have ht' : t ∉ S := Finset.mem_compl.mp ht
            let u : Fin 4 × Fin k := (if t.1 = 0 then 0 else 2, t.2)
            have hsp : slotToPair u = t := by
              rcases t with ⟨a, r⟩; fin_cases a <;> rfl
            have hu := hall u
            rw [hfM_inact u (by rwa [hsp])] at hu
            rcases t with ⟨a, r⟩
            fin_cases a <;> simpa [u, inactPartner, slotX, slotY] using hu.symm
          · have := hall (activeSlot j)
            rwa [hfM_active j] at this
      simp_rw [hcond_iff]
      -- Split on whether `fM` has a self-array edge `(fM u).1 = u.1`!
      by_cases hself : ∃ u : Fin 4 × Fin k, (fM u).1 = u.1
      · -- Some array `q = u.1` has two distinct positions `(fM u).2 ≠ u.2` forced equal → not injective → `g4 q (x q) = 0`!
        obtain ⟨u, hu⟩ := hself
        have hr_ne : (fM u).2 ≠ u.2 := fun h => hfM_fpf u (Prod.ext hu h)
        have hzero : ∀ x : Fin 4 → Fin k → GaloisField 2 l,
            (if ∀ v : Fin 4 × Fin k, x (fM v).1 (fM v).2 = x v.1 v.2
             then ∏ q : Fin 4, g4 q (x q) else 0) = 0 := by
          intro x
          by_cases hx : ∀ v : Fin 4 × Fin k, x (fM v).1 (fM v).2 = x v.1 v.2
          · rw [ite_eq_left hx]
            have hnotinj : ¬ Function.Injective (x u.1) := by
              intro hinj
              have hval := hx u
              rw [hu] at hval
              exact hr_ne (hinj hval)
            have hgq0 : g4 u.1 (x u.1) = 0 := by
              dsimp only [g4]
              split_ifs
              · rw [hsupp₁ (x u.1) hnotinj, norm_zero]
              · rw [hsupp₂ (x u.1) hnotinj, norm_zero]
            exact Finset.prod_eq_zero (Finset.mem_univ u.1) hgq0
          · rw [ite_eq_right hx]
        have hsum0 : (∑ x : Fin 4 → Fin k → GaloisField 2 l,
            if ∀ v : Fin 4 × Fin k, x (fM v).1 (fM v).2 = x v.1 v.2
            then ∏ q : Fin 4, g4 q (x q) else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => hzero x
        rw [hsum0]
        norm_num
      · -- Every edge crosses between TWO DIFFERENT arrays! Apply `graph_contraction_le_of_equiv`!
        push Not at hself
        let E : Type := {u : Fin 4 × Fin k // u.1 < (fM u).1}
        let φ : E ⊕ E ≃ Σ _q : Fin 4, Fin k :=
          { toFun := Sum.elim (fun e => ⟨e.1.1, e.1.2⟩) (fun e => ⟨(fM e.1).1, (fM e.1).2⟩)
            invFun := fun ⟨q, r⟩ =>
              if hlt : q < (fM (q, r)).1 then Sum.inl ⟨(q, r), hlt⟩
              else Sum.inr ⟨fM (q, r), by
                have hne : (fM (q, r)).1 ≠ q := hself (q, r)
                rw [hfM_inv (q, r)]
                exact lt_of_le_of_ne (not_lt.mp hlt) hne⟩
            left_inv := fun s => by
              cases s with
              | inl e =>
                  dsimp only [Sum.elim_inl]
                  rw [dite_eq_left e.2]
              | inr e =>
                  dsimp only [Sum.elim_inr]
                  have hnot : ¬ ((fM e.1).1 < (fM (fM e.1)).1) := by
                    rw [hfM_inv]; exact not_lt.mpr e.2.le
                  rw [dite_eq_right hnot]
                  congr 1; apply Subtype.ext; exact hfM_inv e.1
            right_inv := fun ⟨q, r⟩ => by
              dsimp only
              by_cases hlt : q < (fM (q, r)).1
              · rw [dite_eq_left hlt]; rfl
              · rw [dite_eq_right hlt]; dsimp only [Sum.elim_inr]
                have := hfM_inv (q, r)
                exact Sigma.ext (congrArg Prod.fst this) (heq_of_eq (congrArg Prod.snd this)) }
        have hdiff : ∀ e : E, (φ (Sum.inl e)).1 ≠ (φ (Sum.inr e)).1 :=
          fun e => ne_of_lt e.2
        -- Reparameterize `fM`-invariant `x` by `y : E → GaloisField 2 l`!
        let toInv (y : E → GaloisField 2 l) : Fin 4 → Fin k → GaloisField 2 l :=
          fun q r => y (Sum.elim id id (φ.symm ⟨q, r⟩))
        have htoInv_valid : ∀ y : E → GaloisField 2 l, ∀ u : Fin 4 × Fin k,
            toInv y (fM u).1 (fM u).2 = toInv y u.1 u.2 := by
          intro y ⟨q, r⟩
          dsimp only [toInv, φ, Equiv.coe_fn_symm_mk]
          by_cases hlt : q < (fM (q, r)).1
          · have hnot : ¬ ((fM (q, r)).1 < (fM (fM (q, r))).1) := by
              rw [hfM_inv]; exact not_lt.mpr hlt.le
            rw [dite_eq_left hlt, dite_eq_right hnot]
            simp only [Sum.elim_inr, Sum.elim_inl, id_eq]
            congr 1; apply Subtype.ext; exact hfM_inv (q, r)
          · have hlt' : (fM (q, r)).1 < (fM (fM (q, r))).1 := by
              rw [hfM_inv]; exact lt_of_le_of_ne (not_lt.mp hlt) (hself (q, r))
            rw [dite_eq_right hlt, dite_eq_left hlt']
            rfl
        have hsum_reparam :
            (∑ x : Fin 4 → Fin k → GaloisField 2 l,
              if ∀ u : Fin 4 × Fin k, x (fM u).1 (fM u).2 = x u.1 u.2
              then ∏ q : Fin 4, g4 q (x q) else 0) =
            ∑ y : E → GaloisField 2 l, ∏ q : Fin 4, g4 q (toInv y q) := by
          rw [← Finset.sum_filter]
          refine (Finset.sum_bij (fun y _ => toInv y) ?_ ?_ ?_ ?_).symm
          · intro y _; simp [htoInv_valid y]
          · intro y₁ _ y₂ _ heq
            funext e
            have hq := congrFun₂ heq e.1.1 e.1.2
            dsimp only [toInv, φ, Equiv.coe_fn_symm_mk] at hq
            rw [dite_eq_left e.2] at hq
            simpa only [Sum.elim_inl, id_eq] using hq
          · intro x hx
            have hxv : ∀ u : Fin 4 × Fin k, x (fM u).1 (fM u).2 = x u.1 u.2 :=
              (Finset.mem_filter.mp hx).2
            refine ⟨fun e => x e.1.1 e.1.2, Finset.mem_univ _, ?_⟩
            funext q r
            dsimp only [toInv, φ, Equiv.coe_fn_symm_mk]
            by_cases hlt : q < (fM (q, r)).1
            · rw [dite_eq_left hlt]; rfl
            · rw [dite_eq_right hlt]; exact hxv (q, r)
          · intro _ _; rfl
        rw [hsum_reparam]
        have hgc := graph_contraction_le_of_equiv (fun _ : Fin 4 => Fin k) g4 hg4_nn φ hdiff
        refine hgc.trans ?_
        rw [Fin.prod_univ_four]
        have h0 : Real.sqrt (∑ f, (g4 0 f) ^ 2) ≤ 1 := by
          have : (∑ f, (g4 0 f) ^ 2) = ∑ f, ‖w₁ f‖ ^ 2 := by simp [g4]
          rw [this]; exact (Real.sqrt_le_sqrt hnorm₁).trans (by rw [Real.sqrt_one])
        have h1 : Real.sqrt (∑ f, (g4 1 f) ^ 2) ≤ 1 := by
          have : (∑ f, (g4 1 f) ^ 2) = ∑ f, ‖w₁ f‖ ^ 2 := by simp [g4]
          rw [this]; exact (Real.sqrt_le_sqrt hnorm₁).trans (by rw [Real.sqrt_one])
        have h2 : Real.sqrt (∑ f, (g4 2 f) ^ 2) ≤ 1 := by
          have : (∑ f, (g4 2 f) ^ 2) = ∑ f, ‖w₂ f‖ ^ 2 := by simp [g4]
          rw [this]; exact (Real.sqrt_le_sqrt hnorm₂).trans (by rw [Real.sqrt_one])
        have h3 : Real.sqrt (∑ f, (g4 3 f) ^ 2) ≤ 1 := by
          have : (∑ f, (g4 3 f) ^ 2) = ∑ f, ‖w₂ f‖ ^ 2 := by simp [g4]
          rw [this]; exact (Real.sqrt_le_sqrt hnorm₂).trans (by rw [Real.sqrt_one])
        have hnn0 : 0 ≤ Real.sqrt (∑ f, (g4 0 f) ^ 2) := Real.sqrt_nonneg _
        have hnn1 : 0 ≤ Real.sqrt (∑ f, (g4 1 f) ^ 2) := Real.sqrt_nonneg _
        have hnn2 : 0 ≤ Real.sqrt (∑ f, (g4 2 f) ^ 2) := Real.sqrt_nonneg _
        have hnn3 : 0 ≤ Real.sqrt (∑ f, (g4 3 f) ^ 2) := Real.sqrt_nonneg _
        have h01 : Real.sqrt (∑ f, (g4 0 f) ^ 2) * Real.sqrt (∑ f, (g4 1 f) ^ 2) ≤ 1 := by nlinarith
        have h23 : Real.sqrt (∑ f, (g4 2 f) ^ 2) * Real.sqrt (∑ f, (g4 3 f) ^ 2) ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hnn0 hnn1, mul_nonneg hnn2 hnn3]
    calc
      _ ≤ ((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹) ^ s *
          ∑ _π : FpfInvolution (2 * s), (1 : ℝ) :=
        hterm_le.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun π _ => hpi_le_one π) (by positivity))
      _ = (doubleFactOdd s : ℝ) * ((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹) ^ s := by
        rw [Finset.sum_const, Finset.card_univ, card_fpfInvolution_two_mul, nsmul_eq_mul, mul_one,
          mul_comm]
  -- Group `S : Finset (Fin 2 × Fin k)` by cardinality `s = S.card ∈ {0} ∪ Icc 1 (2 * k)`!
  have hgroup :
      (∑ S : Finset (Fin 2 × Fin k),
        probExpect (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l))
          (fun c => (termS S c).re)) =
      probExpect (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l))
        (fun c => (termS ∅ c).re) +
      ∑ s ∈ Finset.Icc 1 (2 * k),
        ∑ S ∈ (Finset.univ : Finset (Fin 2 × Fin k)).powersetCard s,
          probExpect (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l))
            (fun c => (termS S c).re) := by
    have hfib := (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Finset (Fin 2 × Fin k))))
      (t := Finset.range (2 * k + 1))
      (g := Finset.card)
      (fun S _ => Finset.mem_range.mpr (by
        have := Finset.card_le_univ S
        simp only [Fintype.card_prod, Fintype.card_fin] at this; omega))
      (fun S => probExpect (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l))
        (fun c => (termS S c).re))).symm
    rw [hfib, Finset.sum_range_succ']
    rw [add_comm]
    congr 1
    · have h0 : Finset.univ.filter (fun S : Finset (Fin 2 × Fin k) => S.card = 0) = {∅} := by
        ext S; simp [Finset.card_eq_zero]
      rw [h0, Finset.sum_singleton]
    · refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
      · intro i₁ _ i₂ _ h; omega
      · intro s hs; simp only [Finset.mem_Icc] at hs
        exact ⟨s - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _
        congr 1; ext S
        simp [Finset.mem_powersetCard]
  rw [hgroup]
  refine add_le_add hS_empty (Finset.sum_le_sum fun s hs => ?_)
  calc
    ∑ S ∈ (Finset.univ : Finset (Fin 2 × Fin k)).powersetCard s,
        probExpect (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l))
          (fun c => (termS S c).re)
      ≤ ∑ _S ∈ (Finset.univ : Finset (Fin 2 × Fin k)).powersetCard s,
          (doubleFactOdd s : ℝ) * ((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹) ^ s := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hsc : S.card = s := (Finset.mem_powersetCard.mp hS).2
        rw [← hsc]; exact hS_bound S
    _ = ((2 * k).choose s : ℝ) * (doubleFactOdd s : ℝ) * ((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹) ^ s := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ ≤ ((4 * k : ℕ) : ℝ) ^ s * ((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹) ^ s := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hnat : ((2 * k).choose s * doubleFactOdd s : ℕ) ≤ (4 * k) ^ s :=
          choose_mul_doubleFactOdd_le k s
        exact_mod_cast hnat
    _ = ((4 * (k : ℝ)) / Real.sqrt ((2 ^ l : ℕ) : ℝ)) ^ s := by
        rw [← mul_pow, div_eq_mul_inv, Nat.cast_mul, Nat.cast_ofNat]

/-- **4-Tensor Pairing Contraction (`eq:phase-moment`, `app_batch.tex:144–158`):**
    For any `k`-copy state `A` with distinct-tuple projection `A' = P A P` and any `|b| ≤ 1`,
    `Tr((A' ⊗ A') G_b) ≤ 1 + ∑_{s=1}^{2k} (4k / √d)^s` where `d = 2^l`. -/
theorem real_involutions_contraction {l k : ℕ} (hl : 0 < l) {b : ℝ} (hb : |b| ≤ 1)
    (A : MState (Fin k → GaloisField 2 l)) :
    let A' := HermitianMat.conj (distinctProj l k).mat A.M
    ⟪A'.kronecker A', phaseMomentOp hl (k := k) b⟫_ℝ ≤
      1 + ∑ s ∈ Finset.Icc 1 (2 * k), ((4 * (k : ℝ)) / Real.sqrt ((2 ^ l : ℕ) : ℝ)) ^ s := by
  intro A'
  have hA'_nn : 0 ≤ A' := HermitianMat.conj_nonneg (distinctProj l k).mat A.nonneg
  have hA'_tr : A'.trace ≤ 1 := by
    have htr_eq : A'.trace = ⟪A.M, distinctProj l k⟫_ℝ := by
      rw [HermitianMat.trace_eq_re_trace, HermitianMat.inner_eq_re_trace]
      simp only [A', HermitianMat.conj_apply_mat, (distinctProj l k).H.eq]
      rw [Matrix.trace_mul_cycle, distinctProj_sq, Matrix.trace_mul_comm]
    rw [htr_eq]
    calc
      ⟪A.M, distinctProj l k⟫_ℝ ≤ ⟪A.M, (1 : HermitianMat _ ℂ)⟫_ℝ :=
        HermitianMat.inner_mono A.nonneg (distinctProj_le_one l k)
      _ = A.M.trace := by simp [HermitianMat.trace_eq_re_trace]
      _ = 1 := A.tr
  -- Spectral decomposition of `A' = P A' P` with eigenvectors projected onto `Function.Injective`!
  let ev := A'.H.eigenvalues
  let U := A'.H.eigenvectorUnitary
  let w (i : Fin k → GaloisField 2 l) (x : Fin k → GaloisField 2 l) : ℂ :=
    if Function.Injective x then U.val x i else 0
  have hev_nn : ∀ i, 0 ≤ ev i := fun i => (HermitianMat.zero_le_iff.mp hA'_nn).eigenvalues_nonneg i
  have hev_sum : ∑ i, ev i ≤ 1 := by
    have h := A'.sum_eigenvalues_eq_trace
    linarith
  have hw_supp : ∀ i x, ¬ Function.Injective x → w i x = 0 := fun i x hx => by
    dsimp only [w]; rw [ite_eq_right hx]
  have hw_norm : ∀ i, ∑ x, ‖w i x‖ ^ 2 ≤ 1 := by
    intro i
    have hcol : ∑ x, ‖U.val x i‖ ^ 2 = 1 := by
      have hU : U.valᴴ * U.val = 1 := by
        have h := Matrix.mem_unitaryGroup_iff'.mp U.2
        rwa [Matrix.star_eq_conjTranspose] at h
      have hii := congrFun₂ hU i i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hii
      have hre := congrArg Complex.re hii
      rw [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [← hcol]
    refine Finset.sum_le_sum fun x _ => ?_
    dsimp only [w]
    split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_pow (by norm_num)]; exact sq_nonneg _
  have hA'_entry : ∀ x y, A'.mat x y = ∑ i, (ev i : ℂ) * w i x * star (w i y) := by
    intro x y
    have hspec : A'.mat = U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ := by
      have h := A'.H.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      simpa [Function.comp_def, Matrix.star_eq_conjTranspose, U, ev] using h
    have hPA : A'.mat x y = if Function.Injective x ∧ Function.Injective y then A'.mat x y else 0 := by
      have h1 : A'.mat x y = (HermitianMat.conj (distinctProj l k).mat A.M).mat x y := rfl
      rw [h1, distinctProj_conj_apply]
      by_cases h : Function.Injective x ∧ Function.Injective y <;> simp [h]
    rw [hPA]
    by_cases hxy : Function.Injective x ∧ Function.Injective y
    · rw [ite_eq_left hxy, hspec, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
        w, ite_eq_left hxy.1, ite_eq_left hxy.2]
      refine Finset.sum_congr rfl fun i _ => by ring
    · rw [ite_eq_right hxy]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [not_and_or] at hxy
      rcases hxy with hx | hy
      · rw [hw_supp i x hx, mul_zero, zero_mul]
      · rw [hw_supp i y hy, star_zero, mul_zero]
  -- Expand `⟪A', involutionTensor hl b c⟫_ℝ` in terms of `w i`!
  have hinner_c : ∀ c : Fin (4 * k) → GaloisField 2 l,
      ⟪A', involutionTensor hl b c⟫_ℝ =
        ∑ i, ev i * (∑ x, ∑ y, star (w i x) * w i y * (involutionTensor hl b c).mat x y).re := by
    intro c
    rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hA'_entry, Complex.re_sum]
    -- Rearrange `(x, y, i)` to `(i, y, x)` (notice `(A' * T)_{xx} = ∑_y A'_{xy} T_{yx}`).
    have hsum_eq :
        ∑ x, ∑ y, (∑ i, (ev i : ℂ) * w i x * star (w i y)) * (involutionTensor hl b c).mat y x =
        ∑ i, ((ev i : ℂ) * ∑ y, ∑ x, star (w i y) * w i x * (involutionTensor hl b c).mat y x) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans (∑ y, ∑ i, ∑ x, (ev i : ℂ) * w i x * star (w i y) * (involutionTensor hl b c).mat y x)
      · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun x _ => by ring
    simp_rw [← Complex.re_sum]
    rw [hsum_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- Express `⟪A' ⊗ A', phaseMomentOp hl b⟫_ℝ` via `probExpect` and expand the square!
  have hlhs_eq :
      ⟪A'.kronecker A', phaseMomentOp hl (k := k) b⟫_ℝ =
        ∑ i, ∑ j, (ev i * ev j) *
          probExpect (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l))
            (fun c =>
              ((∑ x₁, ∑ y₁, star (w i x₁) * w i y₁ * (involutionTensor hl b c).mat x₁ y₁) *
               (∑ x₂, ∑ y₂, star (w j x₂) * w j y₂ * (involutionTensor hl b c).mat x₂ y₂)).re) := by
    have hqform_real : ∀ (i : Fin k → GaloisField 2 l) (c : Fin (4 * k) → GaloisField 2 l),
        (∑ x, ∑ y, star (w i x) * w i y * (involutionTensor hl b c).mat x y).im = 0 := by
      intro i c
      have hconj : star (∑ x, ∑ y, star (w i x) * w i y * (involutionTensor hl b c).mat x y) =
          ∑ x, ∑ y, star (w i x) * w i y * (involutionTensor hl b c).mat x y := by
        rw [star_sum]; simp_rw [star_sum, star_mul', star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have hH := congrFun₂ (involutionTensor hl b c).H.eq x y
        simp only [Matrix.conjTranspose_apply] at hH
        rw [hH]; ring
      have hre := congrArg Complex.im hconj
      simp only [RCLike.star_def, Complex.conj_im] at hre ⊢
      linarith
    dsimp only [phaseMomentOp]
    rw [inner_sum]
    simp_rw [inner_smul_right, hermitian_kronecker_inner, hinner_c]
    have hexpand : ∀ c : Fin (4 * k) → GaloisField 2 l,
        (∑ i, ev i * (∑ x, ∑ y, star (w i x) * w i y * (involutionTensor hl b c).mat x y).re) *
        (∑ j, ev j * (∑ x, ∑ y, star (w j x) * w j y * (involutionTensor hl b c).mat x y).re) =
        ∑ i, ∑ j, (ev i * ev j) *
          ((∑ x₁, ∑ y₁, star (w i x₁) * w i y₁ * (involutionTensor hl b c).mat x₁ y₁) *
           (∑ x₂, ∑ y₂, star (w j x₂) * w j y₂ * (involutionTensor hl b c).mat x₂ y₂)).re := by
      intro c
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.mul_re, hqform_real i c, hqform_real j c, mul_zero, sub_zero]
      ring
    simp_rw [hexpand, probExpect, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [hlhs_eq]
  set Rhs : ℝ := 1 + ∑ s ∈ Finset.Icc 1 (2 * k), ((4 * (k : ℝ)) / Real.sqrt ((2 ^ l : ℕ) : ℝ)) ^ s
  have hRhs_nn : 0 ≤ Rhs := add_nonneg zero_le_one (Finset.sum_nonneg fun s _ => by positivity)
  calc
    ∑ i, ∑ j, (ev i * ev j) *
        probExpect (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l))
          (fun c =>
            ((∑ x₁, ∑ y₁, star (w i x₁) * w i y₁ * (involutionTensor hl b c).mat x₁ y₁) *
             (∑ x₂, ∑ y₂, star (w j x₂) * w j y₂ * (involutionTensor hl b c).mat x₂ y₂)).re)
      ≤ ∑ i, ∑ j, (ev i * ev j) * Rhs := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left
          (real_involutions_contraction_pure hl hb (w i) (w j)
            (hw_supp i) (hw_supp j) (hw_norm i) (hw_norm j))
          (mul_nonneg (hev_nn i) (hev_nn j))
    _ = ((∑ i, ev i) * (∑ j, ev j)) * Rhs := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ 1 * Rhs := by
        refine mul_le_mul_of_nonneg_right ?_ hRhs_nn
        have hnn : 0 ≤ ∑ i, ev i := Finset.sum_nonneg fun i _ => hev_nn i
        nlinarith
    _ = Rhs := one_mul _

end RealInvolutionContraction

/-! ## Section 3: Preconditioned Matrix Bernstein & Capped Second Moment (`eq:batch-second`, `app_batch.tex:160–191`) -/

section PreconditionedBernstein

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance (l : ℕ) : DecidableEq (GaloisField 2 l) := Classical.decEq _

/-- Helper: monotonicity of `HermitianMat.conj M`. -/
lemma hermitian_conj_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix β α ℂ) {A B : HermitianMat α ℂ} (hAB : A ≤ B) :
    HermitianMat.conj M A ≤ HermitianMat.conj M B := by
  rw [← sub_nonneg, ← map_sub]
  exact HermitianMat.conj_nonneg M (sub_nonneg.mpr hAB)

/-- Helper: real scalar multiplication commutes with `HermitianMat.conj M`. -/
lemma hermitian_conj_smul {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix β α ℂ) (r : ℝ) (A : HermitianMat α ℂ) :
    HermitianMat.conj M (r • A) = r • HermitianMat.conj M A := by
  ext1; simp only [HermitianMat.conj_apply_mat, HermitianMat.mat_smul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Helper: pointwise order on `spectrum ℝ A.mat` implies Loewner order for `HermitianMat.cfc`. -/
lemma hermitian_cfc_le_of_leOn {α : Type*} [Fintype α] [DecidableEq α]
    (A : HermitianMat α ℂ) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ spectrum ℝ A.mat, f x ≤ g x) :
    A.cfc f ≤ A.cfc g := by
  rw [← sub_nonneg, ← HermitianMat.cfc_sub, HermitianMat.cfc_nonneg_iff]
  intro i
  have hmem : A.H.eigenvalues i ∈ spectrum ℝ A.mat := by
    rw [A.H.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
  exact sub_nonneg.mpr (hfg _ hmem)

/-- Helper: `(hermitianSq A).mat = A.mat * A.mat`. -/
lemma hermitianSq_mat {α : Type*} [Fintype α] [DecidableEq α] (A : HermitianMat α ℂ) :
    (hermitianSq A).mat = A.mat * A.mat :=
  rfl

/-- Helper: `hermitianSq A = A.cfc (fun x => x ^ 2)`. -/
lemma hermitianSq_eq_cfc_sq {α : Type*} [Fintype α] [DecidableEq α] (A : HermitianMat α ℂ) :
    hermitianSq A = A.cfc (fun x => x ^ 2) := by
  ext1
  change A.mat * A.mat = (A.cfc (fun x => x ^ 2)).mat
  rw [← pow_two, HermitianMat.mat_cfc, cfc_pow_id (R := ℝ) A.mat 2]

/-- Helper: Kronecker product of identities is the identity. -/
lemma hermitian_kronecker_one {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    (1 : HermitianMat α ℂ).kronecker (1 : HermitianMat β ℂ) = 1 := by
  ext1; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [HermitianMat.kronecker_mat, HermitianMat.mat_one, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]

/-- Helper: scalar multiplication pulls out of Kronecker product. -/
lemma hermitian_kronecker_smul_left {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (c : ℝ) (A : HermitianMat α ℂ) (B : HermitianMat β ℂ) :
    (c • A).kronecker B = c • (A.kronecker B) := by
  ext1; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [HermitianMat.kronecker_mat, HermitianMat.mat_smul, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, Complex.real_smul]
  ring

lemma hermitian_kronecker_smul_right {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (c : ℝ) (A : HermitianMat α ℂ) (B : HermitianMat β ℂ) :
    A.kronecker (c • B) = c • (A.kronecker B) := by
  ext1; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [HermitianMat.kronecker_mat, HermitianMat.mat_smul, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, Complex.real_smul]
  ring

/-- Helper: monotonicity of Kronecker product on PSD Hermitian matrices. -/
lemma hermitian_kronecker_mono {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A₁ A₂ : HermitianMat α ℂ} {B₁ B₂ : HermitianMat β ℂ}
    (hA₁ : 0 ≤ A₁) (hA : A₁ ≤ A₂) (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) :
    A₁.kronecker B₁ ≤ A₂.kronecker B₂ := by
  rw [← sub_nonneg]
  have hdecomp : A₂.kronecker B₂ - A₁.kronecker B₁ =
      (A₂ - A₁).kronecker B₂ + A₁.kronecker (B₂ - B₁) := by
    ext1; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [HermitianMat.mat_sub, HermitianMat.mat_add, HermitianMat.kronecker_mat,
      Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
    ring
  rw [hdecomp]
  exact add_nonneg
    (hermitian_kronecker_nonneg (sub_nonneg.mpr hA) (hB₁.trans hB))
    (hermitian_kronecker_nonneg hA₁ (sub_nonneg.mpr hB))

/-- Helper: `hermitianSq (A ⊗ B) = (hermitianSq A) ⊗ (hermitianSq B)`. -/
lemma hermitianSq_kronecker {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : HermitianMat α ℂ) (B : HermitianMat β ℂ) :
    hermitianSq (A.kronecker B) = (hermitianSq A).kronecker (hermitianSq B) := by
  ext1
  change (A.kronecker B).mat * (A.kronecker B).mat = ((hermitianSq A).kronecker (hermitianSq B)).mat
  simp only [HermitianMat.kronecker_mat]
  exact (Matrix.mul_kronecker_mul A.mat A.mat B.mat B.mat).symm

/-- Capped likelihood operator `F_c = min((I + a O_c)^{⊗ k}, T I)` (`app_batch.tex:108`). -/
def cappedLikelihood {l k : ℕ} (hl : 0 < l) (a T : ℝ) (c : Fin (4 * k) → GaloisField 2 l) :
    HermitianMat (Fin k → GaloisField 2 l) ℂ :=
  (involutionTensor hl a c).cfc (fun x => min x T)

lemma cappedLikelihood_nonneg {l k : ℕ} (hl : 0 < l) {a T : ℝ} (ha : |a| ≤ 1) (hT : 0 ≤ T)
    (c : Fin (4 * k) → GaloisField 2 l) :
    0 ≤ cappedLikelihood hl a T c := by
  rw [cappedLikelihood, HermitianMat.cfc_nonneg_iff]
  intro i
  exact le_min ((HermitianMat.zero_le_iff.mp (involutionTensor_nonneg hl ha c)).eigenvalues_nonneg i) hT

lemma cappedLikelihood_le_smul_one {l k : ℕ} (hl : 0 < l) (a T : ℝ)
    (c : Fin (4 * k) → GaloisField 2 l) :
    cappedLikelihood hl a T c ≤ T • 1 := by
  have hT1 : T • (1 : HermitianMat (Fin k → GaloisField 2 l) ℂ) =
      (involutionTensor hl a c).cfc (fun _ => T) := by
    ext1
    simp only [HermitianMat.mat_smul, HermitianMat.mat_one, HermitianMat.mat_cfc,
      cfc_const (R := ℝ) T (involutionTensor hl a c).mat, Algebra.algebraMap_eq_smul_one]
  rw [hT1, cappedLikelihood]
  exact hermitian_cfc_le_of_leOn _ fun x _ => min_le_right x T

lemma cappedLikelihood_le_involutionTensor {l k : ℕ} (hl : 0 < l) (a T : ℝ)
    (c : Fin (4 * k) → GaloisField 2 l) :
    cappedLikelihood hl a T c ≤ involutionTensor hl a c := by
  have hid : involutionTensor hl a c = (involutionTensor hl a c).cfc id := by
    ext1; simp
  conv_rhs => rw [hid]
  exact hermitian_cfc_le_of_leOn _ fun x _ => min_le_left x T

/-- Exact algebraic square identity `(I + a O_c)^2 = (1 + a^2)(I + (2a/(1+a^2)) O_c)` lifted to
    `k` tensor copies (`app_batch.tex:167`). -/
lemma hermitianSq_involutionTensor {l k : ℕ} (hl : 0 < l) (a : ℝ)
    (c : Fin (4 * k) → GaloisField 2 l) :
    hermitianSq (involutionTensor hl a c) =
      ((1 + a ^ 2) ^ k : ℝ) • involutionTensor hl (2 * a / (1 + a ^ 2)) c := by
  have h1pos : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have hsingle :
      ((1 : HermitianMat (GaloisField 2 l) ℂ) + a • realInvolution hl c).mat *
      ((1 : HermitianMat (GaloisField 2 l) ℂ) + a • realInvolution hl c).mat =
      ((1 + a ^ 2 : ℝ) : ℂ) •
        ((1 : HermitianMat (GaloisField 2 l) ℂ) + (2 * a / (1 + a ^ 2)) • realInvolution hl c).mat := by
    simp only [HermitianMat.mat_add, HermitianMat.mat_one, HermitianMat.mat_smul]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_smul, smul_smul,
      realInvolution_sq_one]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul]
    push_cast
    have h1c : (1 + (a : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1pos.ne'
    have hdiv : (1 + (a : ℂ) ^ 2) * (2 * (a : ℂ) / (1 + (a : ℂ) ^ 2)) = 2 * (a : ℂ) :=
      mul_div_cancel₀ _ h1c
    calc
      (if x = y then (1 : ℂ) else 0) + (a : ℂ) * (realInvolution hl c).mat x y +
          ((a : ℂ) * (realInvolution hl c).mat x y +
            ((a : ℂ) * (a : ℂ)) * (if x = y then (1 : ℂ) else 0))
        = (1 + (a : ℂ) ^ 2) * (if x = y then 1 else 0) +
          ((1 + (a : ℂ) ^ 2) * (2 * (a : ℂ) / (1 + (a : ℂ) ^ 2))) * (realInvolution hl c).mat x y := by
            rw [hdiv]; ring
      _ = (1 + (a : ℂ) ^ 2) *
            ((if x = y then 1 else 0) + 2 * (a : ℂ) / (1 + (a : ℂ) ^ 2) * (realInvolution hl c).mat x y) := by
            ring
  ext1; ext x y
  rw [hermitianSq_mat, Matrix.mul_apply, HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul]
  have hpi : ∀ (b : ℝ) (u v : Fin k → GaloisField 2 l),
      (involutionTensor hl b c).mat u v =
        ∏ r : Fin k, ((1 : HermitianMat (GaloisField 2 l) ℂ) + b • realInvolution hl c).mat (u r) (v r) :=
    fun _ _ _ => rfl
  simp_rw [hpi]
  have hprod :
      (∑ z : Fin k → GaloisField 2 l,
        (∏ r : Fin k, ((1 : HermitianMat _ ℂ) + a • realInvolution hl c).mat (x r) (z r)) *
        (∏ r : Fin k, ((1 : HermitianMat _ ℂ) + a • realInvolution hl c).mat (z r) (y r))) =
      ∏ r : Fin k,
        (((1 : HermitianMat _ ℂ) + a • realInvolution hl c).mat *
          ((1 : HermitianMat _ ℂ) + a • realInvolution hl c).mat) (x r) (y r) := by
    have h1 : ∀ z : Fin k → GaloisField 2 l,
        (∏ r : Fin k, ((1 : HermitianMat _ ℂ) + a • realInvolution hl c).mat (x r) (z r)) *
        (∏ r : Fin k, ((1 : HermitianMat _ ℂ) + a • realInvolution hl c).mat (z r) (y r)) =
        ∏ r : Fin k, ((1 : HermitianMat _ ℂ) + a • realInvolution hl c).mat (x r) (z r) *
          ((1 : HermitianMat _ ℂ) + a • realInvolution hl c).mat (z r) (y r) :=
      fun z => (Finset.prod_mul_distrib).symm
    simp_rw [h1, Matrix.mul_apply]
    exact (Fintype.prod_sum (fun r j =>
      ((1 : HermitianMat _ ℂ) + a • realInvolution hl c).mat (x r) j *
      ((1 : HermitianMat _ ℂ) + a • realInvolution hl c).mat j (y r))).symm
  rw [hprod]
  simp_rw [hsingle, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  push_cast
  rfl

lemma hermitianSq_cappedLikelihood_le {l k : ℕ} (hl : 0 < l) {a T : ℝ} (ha : |a| ≤ 1) (hT : 0 ≤ T)
    (c : Fin (4 * k) → GaloisField 2 l) :
    hermitianSq (cappedLikelihood hl a T c) ≤
      ((1 + a ^ 2) ^ k : ℝ) • involutionTensor hl (2 * a / (1 + a ^ 2)) c := by
  rw [← hermitianSq_involutionTensor hl a c, hermitianSq_eq_cfc_sq, hermitianSq_eq_cfc_sq,
    cappedLikelihood, ← HermitianMat.cfc_comp]
  refine hermitian_cfc_le_of_leOn _ fun x hx => ?_
  rw [(involutionTensor hl a c).H.spectrum_real_eq_range_eigenvalues] at hx
  rcases hx with ⟨i, rfl⟩
  have hnn : 0 ≤ (involutionTensor hl a c).H.eigenvalues i :=
    (HermitianMat.zero_le_iff.mp (involutionTensor_nonneg hl ha c)).eigenvalues_nonneg i
  have hm_nn : 0 ≤ min ((involutionTensor hl a c).H.eigenvalues i) T := le_min hnn hT
  have hm_le : min ((involutionTensor hl a c).H.eigenvalues i) T ≤
      (involutionTensor hl a c).H.eigenvalues i := min_le_left _ _
  dsimp only [Function.comp_apply]
  nlinarith

/-- Tensor square `Y_c = F_c ⊗ F_c` of the capped likelihood (`app_batch.tex:161`). -/
def cappedSquare {l k : ℕ} (hl : 0 < l) (a T : ℝ) (c : Fin (4 * k) → GaloisField 2 l) :
    HermitianMat ((Fin k → GaloisField 2 l) × (Fin k → GaloisField 2 l)) ℂ :=
  (cappedLikelihood hl a T c).kronecker (cappedLikelihood hl a T c)

lemma cappedSquare_nonneg {l k : ℕ} (hl : 0 < l) {a T : ℝ} (ha : |a| ≤ 1) (hT : 0 ≤ T)
    (c : Fin (4 * k) → GaloisField 2 l) :
    0 ≤ cappedSquare hl a T c :=
  hermitian_kronecker_nonneg (cappedLikelihood_nonneg hl ha hT c) (cappedLikelihood_nonneg hl ha hT c)

lemma cappedSquare_le_smul_one {l k : ℕ} (hl : 0 < l) {a T : ℝ} (ha : |a| ≤ 1) (hT : 0 ≤ T)
    (c : Fin (4 * k) → GaloisField 2 l) :
    cappedSquare hl a T c ≤ (T ^ 2) • 1 := by
  have h := hermitian_kronecker_mono
    (cappedLikelihood_nonneg hl ha hT c) (cappedLikelihood_le_smul_one hl a T c)
    (cappedLikelihood_nonneg hl ha hT c) (cappedLikelihood_le_smul_one hl a T c)
  rw [hermitian_kronecker_smul_left, hermitian_kronecker_smul_right, hermitian_kronecker_one,
    smul_smul, ← sq] at h
  exact h

lemma cappedSquare_avg_le_phaseMomentOp {l k : ℕ} (hl : 0 < l) {a T : ℝ} (ha : |a| ≤ 1) (hT : 0 ≤ T) :
    ∑ c : Fin (4 * k) → GaloisField 2 l,
      (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l) c : ℝ) •
        cappedSquare hl a T c ≤
    phaseMomentOp hl (k := k) a := by
  refine Finset.sum_le_sum fun c _ => smul_le_smul_of_nonneg_left ?_ (prob_nonneg _ c)
  exact hermitian_kronecker_mono
    (cappedLikelihood_nonneg hl ha hT c) (cappedLikelihood_le_involutionTensor hl a T c)
    (cappedLikelihood_nonneg hl ha hT c) (cappedLikelihood_le_involutionTensor hl a T c)

lemma cappedSquare_sq_avg_le {l k : ℕ} (hl : 0 < l) {a T : ℝ} (ha : |a| ≤ 1) (hT : 0 ≤ T) :
    ∑ c : Fin (4 * k) → GaloisField 2 l,
      (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l) c : ℝ) •
        hermitianSq (cappedSquare hl a T c) ≤
    ((1 + a ^ 2) ^ (2 * k) : ℝ) • phaseMomentOp hl (k := k) (2 * a / (1 + a ^ 2)) := by
  rw [phaseMomentOp, Finset.smul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [smul_comm]
  refine smul_le_smul_of_nonneg_left ?_ (prob_nonneg _ c)
  rw [cappedSquare, hermitianSq_kronecker]
  have hsq_nn : 0 ≤ hermitianSq (cappedLikelihood hl a T c) := by
    rw [HermitianMat.zero_le_iff]
    change ((cappedLikelihood hl a T c).mat * (cappedLikelihood hl a T c).mat).PosSemidef
    have := Matrix.posSemidef_conjTranspose_mul_self (cappedLikelihood hl a T c).mat
    rwa [(cappedLikelihood hl a T c).H.eq] at this
  have hle := hermitian_kronecker_mono hsq_nn (hermitianSq_cappedLikelihood_le hl ha hT c)
    hsq_nn (hermitianSq_cappedLikelihood_le hl ha hT c)
  rw [hermitian_kronecker_smul_left, hermitian_kronecker_smul_right, smul_smul, ← pow_add,
    ← two_mul] at hle
  exact hle

lemma abs_two_mul_div_one_add_sq_le_one (a : ℝ) : |2 * a / (1 + a ^ 2)| ≤ 1 := by
  have hpos : (0 : ℝ) < 1 + a ^ 2 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [sq_abs a, sq_nonneg (|a| - 1)]

/-- Preconditioner operator properties for `D₀ = (1 + G₁)^{-1/2}` and `D₀_inv = (1 + G₁)^{1/2}`. -/
private lemma precond_scale_ops {γ : Type*} [Fintype γ] [DecidableEq γ]
    (G₁ : HermitianMat γ ℂ) (hG₁_nn : 0 ≤ G₁) :
    let H : HermitianMat γ ℂ := 1 + G₁
    let D₀ : HermitianMat γ ℂ := H.cfc (fun x => (Real.sqrt x)⁻¹)
    let D₀_inv : HermitianMat γ ℂ := H.cfc Real.sqrt
    D₀.mat * D₀_inv.mat = 1 ∧
    D₀_inv.mat * D₀.mat = 1 ∧
    hermitianSq D₀ ≤ 1 ∧
    HermitianMat.conj D₀.mat G₁ ≤ 1 ∧
    HermitianMat.conj D₀_inv.mat (1 : HermitianMat γ ℂ) = H := by
  intro H D₀ D₀_inv
  have hH_ge_one : (1 : HermitianMat γ ℂ) ≤ H := by
    rw [← sub_nonneg]; simpa [H] using hG₁_nn
  have hH_ev_ge_one : ∀ idx, 1 ≤ H.H.eigenvalues idx := by
    intro idx
    have hsub : 0 ≤ H - 1 := sub_nonneg.mpr hH_ge_one
    have hcfc : H - 1 = H.cfc (fun x => x - 1) := by
      have hid : H = H.cfc id := by ext1; simp
      have h1 : (1 : HermitianMat γ ℂ) = H.cfc (fun _ => (1 : ℝ)) := by ext1; simp
      conv_lhs => rw [hid, h1]
      rw [← HermitianMat.cfc_sub]; rfl
    rw [hcfc, HermitianMat.cfc_nonneg_iff] at hsub
    linarith [hsub idx]
  have hD₀_mul_inv : D₀.mat * D₀_inv.mat = 1 := by
    dsimp only [D₀, D₀_inv]
    rw [← HermitianMat.mat_cfc_mul]
    have h1 : H.cfc (fun x => (Real.sqrt x)⁻¹ * Real.sqrt x) = 1 := by
      have hconst : H.cfc (fun _ => (1 : ℝ)) = 1 := by ext1; simp
      rw [← hconst]
      apply le_antisymm <;> refine hermitian_cfc_le_of_leOn H fun x hx => ?_
      · rw [H.H.spectrum_real_eq_range_eigenvalues] at hx; rcases hx with ⟨i, rfl⟩
        have hpos : 0 < Real.sqrt (H.H.eigenvalues i) := Real.sqrt_pos.mpr (by linarith [hH_ev_ge_one i])
        rw [inv_mul_cancel₀ hpos.ne']
      · rw [H.H.spectrum_real_eq_range_eigenvalues] at hx; rcases hx with ⟨i, rfl⟩
        have hpos : 0 < Real.sqrt (H.H.eigenvalues i) := Real.sqrt_pos.mpr (by linarith [hH_ev_ge_one i])
        rw [inv_mul_cancel₀ hpos.ne']
    simpa using congrArg HermitianMat.mat h1
  have hD₀_inv_mul : D₀_inv.mat * D₀.mat = 1 := by
    dsimp only [D₀, D₀_inv]
    rw [← HermitianMat.mat_cfc_mul]
    have h1 : H.cfc (fun x => Real.sqrt x * (Real.sqrt x)⁻¹) = 1 := by
      have hconst : H.cfc (fun _ => (1 : ℝ)) = 1 := by ext1; simp
      rw [← hconst]
      apply le_antisymm <;> refine hermitian_cfc_le_of_leOn H fun x hx => ?_
      · rw [H.H.spectrum_real_eq_range_eigenvalues] at hx; rcases hx with ⟨i, rfl⟩
        have hpos : 0 < Real.sqrt (H.H.eigenvalues i) := Real.sqrt_pos.mpr (by linarith [hH_ev_ge_one i])
        rw [mul_inv_cancel₀ hpos.ne']
      · rw [H.H.spectrum_real_eq_range_eigenvalues] at hx; rcases hx with ⟨i, rfl⟩
        have hpos : 0 < Real.sqrt (H.H.eigenvalues i) := Real.sqrt_pos.mpr (by linarith [hH_ev_ge_one i])
        rw [mul_inv_cancel₀ hpos.ne']
    simpa using congrArg HermitianMat.mat h1
  have hD₀_sq_le_one : hermitianSq D₀ ≤ 1 := by
    rw [hermitianSq_eq_cfc_sq]
    dsimp only [D₀]
    rw [← HermitianMat.cfc_comp]
    have hconst : H.cfc (fun _ => (1 : ℝ)) = 1 := by ext1; simp
    rw [← hconst]
    refine hermitian_cfc_le_of_leOn H fun x hx => ?_
    rw [H.H.spectrum_real_eq_range_eigenvalues] at hx; rcases hx with ⟨i, rfl⟩
    have h1 : 1 ≤ H.H.eigenvalues i := hH_ev_ge_one i
    dsimp only [Function.comp_apply]
    rw [inv_pow, Real.sq_sqrt (by linarith)]
    exact inv_le_one_of_one_le₀ h1
  have hconj_H : HermitianMat.conj D₀.mat H = 1 := by
    ext1
    simp only [HermitianMat.conj_apply_mat, D₀.H.eq, HermitianMat.mat_one]
    have hH_id : H = H.cfc id := by ext1; simp
    conv_lhs => rw [hH_id]
    dsimp only [D₀]
    rw [← HermitianMat.mat_cfc_mul, ← HermitianMat.mat_cfc_mul]
    have h1 : H.cfc (fun x => (Real.sqrt x)⁻¹ * id x * (Real.sqrt x)⁻¹) = 1 := by
      have hconst : H.cfc (fun _ => (1 : ℝ)) = 1 := by ext1; simp
      rw [← hconst]
      apply le_antisymm <;> refine hermitian_cfc_le_of_leOn H fun x hx => ?_
      · rw [H.H.spectrum_real_eq_range_eigenvalues] at hx; rcases hx with ⟨i, rfl⟩
        have h1 : 1 ≤ H.H.eigenvalues i := hH_ev_ge_one i
        dsimp only [id]
        exact le_of_eq (by
          calc (Real.sqrt (H.H.eigenvalues i))⁻¹ * H.H.eigenvalues i * (Real.sqrt (H.H.eigenvalues i))⁻¹
              = ((Real.sqrt (H.H.eigenvalues i))⁻¹ * (Real.sqrt (H.H.eigenvalues i))⁻¹) * H.H.eigenvalues i := by ring
            _ = (H.H.eigenvalues i)⁻¹ * H.H.eigenvalues i := by rw [← mul_inv, Real.mul_self_sqrt (by linarith)]
            _ = 1 := inv_mul_cancel₀ (by linarith))
      · rw [H.H.spectrum_real_eq_range_eigenvalues] at hx; rcases hx with ⟨i, rfl⟩
        have h1 : 1 ≤ H.H.eigenvalues i := hH_ev_ge_one i
        dsimp only [id]
        exact le_of_eq (by
          calc (1 : ℝ) = (H.H.eigenvalues i)⁻¹ * H.H.eigenvalues i := (inv_mul_cancel₀ (by linarith)).symm
            _ = ((Real.sqrt (H.H.eigenvalues i))⁻¹ * (Real.sqrt (H.H.eigenvalues i))⁻¹) * H.H.eigenvalues i := by
                rw [← mul_inv, Real.mul_self_sqrt (by linarith)]
            _ = (Real.sqrt (H.H.eigenvalues i))⁻¹ * H.H.eigenvalues i * (Real.sqrt (H.H.eigenvalues i))⁻¹ := by ring)
    simpa using congrArg HermitianMat.mat h1
  have hconj_G₁_le_one : HermitianMat.conj D₀.mat G₁ ≤ 1 := by
    rw [← hconj_H]
    refine hermitian_conj_le D₀.mat ?_
    rw [← sub_nonneg]
    have : H - G₁ = 1 := by simp [H]
    rw [this]; exact HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one
  have hconj_inv_one : HermitianMat.conj D₀_inv.mat (1 : HermitianMat γ ℂ) = H := by
    ext1
    simp only [HermitianMat.conj_apply_mat, D₀_inv.H.eq, HermitianMat.mat_one, Matrix.mul_one]
    dsimp only [D₀_inv]
    rw [← HermitianMat.mat_cfc_mul]
    have heq : H.cfc (fun x => Real.sqrt x * Real.sqrt x) = H := by
      have hH_id : H = H.cfc id := by ext1; simp
      conv_rhs => rw [hH_id]
      apply le_antisymm <;> refine hermitian_cfc_le_of_leOn H fun x hx => ?_
      · rw [H.H.spectrum_real_eq_range_eigenvalues] at hx; rcases hx with ⟨i, rfl⟩
        rw [Real.mul_self_sqrt (by linarith [hH_ev_ge_one i])]; rfl
      · rw [H.H.spectrum_real_eq_range_eigenvalues] at hx; rcases hx with ⟨i, rfl⟩
        rw [Real.mul_self_sqrt (by linarith [hH_ev_ge_one i])]; rfl
    exact congrArg HermitianMat.mat heq
  exact ⟨hD₀_mul_inv, hD₀_inv_mul, hD₀_sq_le_one, hconj_G₁_le_one, hconj_inv_one⟩

/-- Variance bound for centered preconditioned summands `X c = D₀ (Y c - μY) D₀`. -/
private lemma precond_var_le
    {γ Ω : Type*} [Fintype γ] [DecidableEq γ] [Fintype Ω] [DecidableEq Ω]
    (uP : ProbDistribution Ω)
    (Y : Ω → HermitianMat γ ℂ)
    (G₁ D₀ : HermitianMat γ ℂ)
    {v_unit : ℝ} (hv : 0 < v_unit)
    (hD₀_sq_le_one : hermitianSq D₀ ≤ 1)
    (hconj_G₁_le_one : HermitianMat.conj D₀.mat G₁ ≤ 1)
    (hY_sq_avg : ∑ c, (uP c : ℝ) • hermitianSq (Y c) ≤ v_unit • G₁) :
    let μY : HermitianMat γ ℂ := ∑ c, (uP c : ℝ) • Y c
    let X (c : Ω) : HermitianMat γ ℂ := HermitianMat.conj D₀.mat (Y c - μY)
    ∑ c, (uP c : ℝ) • hermitianSq (X c) ≤ v_unit • 1 := by
  intro μY X
  let Z (c : Ω) : HermitianMat γ ℂ := HermitianMat.conj D₀.mat (Y c)
  let μZ : HermitianMat γ ℂ := HermitianMat.conj D₀.mat μY
  have hμZ_eq : ∑ c, (uP c : ℝ) • Z c = μZ := by
    dsimp only [μZ, μY, Z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ext1; simp only [HermitianMat.mat_smul, HermitianMat.conj_apply_mat,
      Matrix.mul_smul, Matrix.smul_mul]
  have hX_eq : ∀ c, X c = Z c - μZ := fun c => map_sub (HermitianMat.conj D₀.mat) _ _
  have hvar_sub : (∑ c, (uP c : ℝ) • hermitianSq (X c)) =
      (∑ c, (uP c : ℝ) • hermitianSq (Z c)) - hermitianSq μZ := by
    ext1
    simp only [HermitianMat.mat_sub, HermitianMat.mat_finset_sum, HermitianMat.mat_smul]
    have hterm : ∀ c, (hermitianSq (X c)).mat =
        (hermitianSq (Z c)).mat - (Z c).mat * μZ.mat - μZ.mat * (Z c).mat + (hermitianSq μZ).mat := by
      intro c
      rw [hX_eq c, hermitianSq_mat, hermitianSq_mat, hermitianSq_mat]
      simp only [HermitianMat.mat_sub, Matrix.sub_mul, Matrix.mul_sub]
      abel
    simp_rw [hterm, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hL : (∑ c, (uP c : ℝ) • ((Z c).mat * μZ.mat)) = μZ.mat * μZ.mat := by
      have h1 : ∀ c, (uP c : ℝ) • ((Z c).mat * μZ.mat) = ((uP c : ℝ) • (Z c).mat) * μZ.mat :=
        fun c => by rw [Matrix.smul_mul]
      simp_rw [h1, ← Finset.sum_mul]
      have h2 := congrArg HermitianMat.mat hμZ_eq
      simp only [HermitianMat.mat_finset_sum, HermitianMat.mat_smul] at h2
      rw [h2]
    have hR' : (∑ c, (uP c : ℝ) • (μZ.mat * (Z c).mat)) = μZ.mat * μZ.mat := by
      have h1 : ∀ c, (uP c : ℝ) • (μZ.mat * (Z c).mat) = μZ.mat * ((uP c : ℝ) • (Z c).mat) :=
        fun c => by rw [Matrix.mul_smul]
      simp_rw [h1, ← Matrix.mul_sum]
      have h2 := congrArg HermitianMat.mat hμZ_eq
      simp only [HermitianMat.mat_finset_sum, HermitianMat.mat_smul] at h2
      rw [h2]
    have hC : (∑ c, (uP c : ℝ) • (hermitianSq μZ).mat) = (hermitianSq μZ).mat := by
      rw [← Finset.sum_smul, uP.normalized, one_smul]
    rw [hL, hR', hC]
    change _ - (hermitianSq μZ).mat - (hermitianSq μZ).mat + (hermitianSq μZ).mat = _
    abel
  have hμZ_sq_nn : 0 ≤ hermitianSq μZ := by
    rw [HermitianMat.zero_le_iff]
    change (μZ.mat * μZ.mat).PosSemidef
    have := Matrix.posSemidef_conjTranspose_mul_self μZ.mat
    rwa [μZ.H.eq] at this
  have hZ_sq_le : ∀ c, hermitianSq (Z c) ≤ HermitianMat.conj D₀.mat (hermitianSq (Y c)) := by
    intro c
    have h1 : hermitianSq (Z c) = HermitianMat.conj (D₀.mat * (Y c).mat) (hermitianSq D₀) := by
      ext1
      simp only [hermitianSq_mat, Z, HermitianMat.conj_apply_mat, Matrix.conjTranspose_mul,
        D₀.H.eq, (Y c).H.eq, Matrix.mul_assoc]
    have h2 : HermitianMat.conj (D₀.mat * (Y c).mat) 1 =
        HermitianMat.conj D₀.mat (hermitianSq (Y c)) := by
      ext1
      simp only [hermitianSq_mat, HermitianMat.conj_apply_mat, HermitianMat.mat_one, Matrix.mul_one,
        Matrix.conjTranspose_mul, D₀.H.eq, (Y c).H.eq, Matrix.mul_assoc]
    rw [h1, ← h2]
    exact hermitian_conj_le _ hD₀_sq_le_one
  calc
    ∑ c, (uP c : ℝ) • hermitianSq (X c)
      = (∑ c, (uP c : ℝ) • hermitianSq (Z c)) - hermitianSq μZ := hvar_sub
    _ ≤ ∑ c, (uP c : ℝ) • hermitianSq (Z c) := sub_le_self _ hμZ_sq_nn
    _ ≤ ∑ c, (uP c : ℝ) • HermitianMat.conj D₀.mat (hermitianSq (Y c)) :=
        Finset.sum_le_sum fun c _ => smul_le_smul_of_nonneg_left (hZ_sq_le c) (prob_nonneg _ c)
    _ = HermitianMat.conj D₀.mat (∑ c, (uP c : ℝ) • hermitianSq (Y c)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        ext1; simp only [HermitianMat.mat_smul, HermitianMat.conj_apply_mat,
          Matrix.mul_smul, Matrix.smul_mul]
    _ ≤ HermitianMat.conj D₀.mat (v_unit • G₁) := hermitian_conj_le D₀.mat hY_sq_avg
    _ = v_unit • HermitianMat.conj D₀.mat G₁ := by
        ext1; simp only [HermitianMat.mat_smul, HermitianMat.conj_apply_mat,
          Matrix.mul_smul, Matrix.smul_mul]
    _ ≤ v_unit • 1 := smul_le_smul_of_nonneg_left hconj_G₁_le_one hv.le

open Classical in
/-- Abstract preconditioned Matrix Bernstein upper-tail bound (`app_batch.tex:168–182`):
    kept polymorphic in `γ, Ω, Y, G₀, G₁` so Lean never unfolds `phaseMomentOp` during elaboration. -/
private lemma preconditioned_bernstein_abstract
    {γ Ω : Type*} [Fintype γ] [DecidableEq γ] [Fintype Ω] [DecidableEq Ω]
    {M : ℕ} (hM : 0 < M)
    (uP : ProbDistribution Ω)
    (Y : Ω → HermitianMat γ ℂ)
    (G₀ G₁ : HermitianMat γ ℂ)
    {R_bound v_unit η : ℝ} (hR : 0 < R_bound) (hv : 0 < v_unit) (hη : 0 < η)
    (hG₁_nn : 0 ≤ G₁)
    (hY_nn : ∀ c, 0 ≤ Y c)
    (hY_le : ∀ c, Y c ≤ R_bound • 1)
    (hY_avg : ∑ c, (uP c : ℝ) • Y c ≤ G₀)
    (hY_sq_avg : ∑ c, (uP c : ℝ) • hermitianSq (Y c) ≤ v_unit • G₁) :
    probEvent (probProdPi (fun _ : Fin M => uP)) (fun cs =>
      ¬ ((M : ℝ)⁻¹ • (∑ i : Fin M, Y (cs i)) ≤ G₀ + (η / 8) • (1 + G₁))) ≤
      (Fintype.card γ : ℝ) *
        Real.exp (-(η * (M : ℝ) / 8) ^ 2 /
          (2 * ((M : ℝ) * v_unit + R_bound * (η * (M : ℝ) / 8) / 3))) := by
  let μP : ProbDistribution (Fin M → Ω) := probProdPi (fun _ : Fin M => uP)
  let H : HermitianMat γ ℂ := 1 + G₁
  let D₀ : HermitianMat γ ℂ := H.cfc (fun x => (Real.sqrt x)⁻¹)
  let D₀_inv : HermitianMat γ ℂ := H.cfc Real.sqrt
  obtain ⟨hD₀_mul_inv, hD₀_inv_mul, hD₀_sq_le_one, hconj_G₁_le_one, hconj_inv_one⟩ :=
    precond_scale_ops G₁ hG₁_nn
  let μY : HermitianMat γ ℂ := ∑ c, (uP c : ℝ) • Y c
  have hμY_nn : 0 ≤ μY := Finset.sum_nonneg fun c _ => smul_nonneg (prob_nonneg _ c) (hY_nn c)
  let X (c : Ω) : HermitianMat γ ℂ := HermitianMat.conj D₀.mat (Y c - μY)
  have hX_mean : ∑ c, (uP c : ℝ) • X c = 0 := by
    have hlin : (∑ c, (uP c : ℝ) • X c) =
        HermitianMat.conj D₀.mat (∑ c, (uP c : ℝ) • (Y c - μY)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      ext1; simp only [X, HermitianMat.mat_smul, HermitianMat.conj_apply_mat,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hlin]
    have h0 : (∑ c, (uP c : ℝ) • (Y c - μY)) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, uP.normalized, one_smul]
      exact sub_self μY
    rw [h0, map_zero]
  have hX_upper : ∀ c, X c ≤ R_bound • 1 := by
    intro c
    have h1 : Y c - μY ≤ R_bound • 1 := (sub_le_self _ hμY_nn).trans (hY_le c)
    calc
      X c ≤ HermitianMat.conj D₀.mat (R_bound • 1) := hermitian_conj_le D₀.mat h1
      _ = R_bound • hermitianSq D₀ := by
          ext1; simp only [HermitianMat.conj_apply_mat, HermitianMat.mat_smul, HermitianMat.mat_one,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, D₀.H.eq, hermitianSq_mat]
      _ ≤ R_bound • 1 := smul_le_smul_of_nonneg_left hD₀_sq_le_one hR.le
  have hX_var_one : ∑ c, (uP c : ℝ) • hermitianSq (X c) ≤ v_unit • 1 :=
    precond_var_le uP Y G₁ D₀ hv hD₀_sq_le_one hconj_G₁_le_one hY_sq_avg
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hbern := (matrix_bernstein_hermitian (m := M)
    (fun _ : Fin M => uP) (fun _ : Fin M => X)
    (R := R_bound) (v := (M : ℝ) * v_unit) (t := η * (M : ℝ) / 8)
    hR (mul_pos hM_pos hv).le (by positivity)
    (fun _ => hX_mean)
    (fun _ c => hX_upper c)
    (by
      calc
        ∑ _i : Fin M, ∑ c, (uP c : ℝ) • hermitianSq (X c)
          ≤ ∑ _i : Fin M, v_unit • (1 : HermitianMat γ ℂ) :=
            Finset.sum_le_sum fun _ _ => hX_var_one
        _ = ((M : ℝ) * v_unit) • 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
              smul_smul])).2
  refine (probEvent_mono μP fun cs hbad => ?_).trans hbern
  intro hgood
  apply hbad
  have hconj_back := hermitian_conj_le D₀_inv.mat hgood
  have hlhs_unscale : HermitianMat.conj D₀_inv.mat (∑ i : Fin M, X (cs i)) =
      (∑ i : Fin M, Y (cs i)) - (M : ℝ) • μY := by
    ext1
    simp only [HermitianMat.conj_apply_mat, HermitianMat.mat_finset_sum, HermitianMat.mat_sub,
      HermitianMat.mat_smul, D₀_inv.H.eq, Matrix.mul_sum, Matrix.sum_mul]
    have hterm : ∀ i : Fin M, D₀_inv.mat * (X (cs i)).mat * D₀_inv.mat =
        (Y (cs i)).mat - μY.mat := by
      intro i
      simp only [X, HermitianMat.conj_apply_mat, D₀.H.eq, HermitianMat.mat_sub]
      calc
        D₀_inv.mat * (D₀.mat * ((Y (cs i)).mat - μY.mat) * D₀.mat) * D₀_inv.mat
          = (D₀_inv.mat * D₀.mat) * ((Y (cs i)).mat - μY.mat) * (D₀.mat * D₀_inv.mat) := by
            simp only [Matrix.mul_assoc]
        _ = (Y (cs i)).mat - μY.mat := by
            rw [hD₀_inv_mul, hD₀_mul_inv, Matrix.one_mul, Matrix.mul_one]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
  have hrhs_unscale : HermitianMat.conj D₀_inv.mat ((η * (M : ℝ) / 8) • (1 : HermitianMat γ ℂ)) =
      (η * (M : ℝ) / 8) • H := by
    rw [hermitian_conj_smul, hconj_inv_one]
  rw [hlhs_unscale, hrhs_unscale] at hconj_back
  have hsum_le : (∑ i : Fin M, Y (cs i)) ≤ (M : ℝ) • μY + (η * (M : ℝ) / 8) • H := by
    rw [← sub_nonneg] at hconj_back ⊢
    convert hconj_back using 1
    abel
  have havg_le := smul_le_smul_of_nonneg_left hsum_le (inv_nonneg.mpr hM_pos.le)
  rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hM_pos.ne', one_smul,
    show (M : ℝ)⁻¹ * (η * (M : ℝ) / 8) = η / 8 by field_simp [hM_pos.ne']] at havg_le
  exact havg_le.trans (add_le_add hY_avg le_rfl)

open Classical in
/-- Abstract simultaneous two-operator existence via union bound over `preconditioned_bernstein_abstract`. -/
private lemma exists_good_two_sign_abstract
    {γ Ω : Type*} [Fintype γ] [DecidableEq γ] [Fintype Ω] [DecidableEq Ω]
    {M : ℕ} (hM : 0 < M)
    (uP : ProbDistribution Ω)
    (Y₁ Y₂ : Ω → HermitianMat γ ℂ)
    (G₀₁ G₁₁ G₀₂ G₁₂ : HermitianMat γ ℂ)
    {R_bound v_unit η : ℝ} (hR : 0 < R_bound) (hv : 0 < v_unit) (hη : 0 < η)
    (hG₁₁_nn : 0 ≤ G₁₁) (hG₁₂_nn : 0 ≤ G₁₂)
    (hY₁_nn : ∀ c, 0 ≤ Y₁ c) (hY₂_nn : ∀ c, 0 ≤ Y₂ c)
    (hY₁_le : ∀ c, Y₁ c ≤ R_bound • 1) (hY₂_le : ∀ c, Y₂ c ≤ R_bound • 1)
    (hY₁_avg : ∑ c, (uP c : ℝ) • Y₁ c ≤ G₀₁) (hY₂_avg : ∑ c, (uP c : ℝ) • Y₂ c ≤ G₀₂)
    (hY₁_sq : ∑ c, (uP c : ℝ) • hermitianSq (Y₁ c) ≤ v_unit • G₁₁)
    (hY₂_sq : ∑ c, (uP c : ℝ) • hermitianSq (Y₂ c) ≤ v_unit • G₁₂)
    (hfail : 2 * (Fintype.card γ : ℝ) *
      Real.exp (-(η * (M : ℝ) / 8) ^ 2 /
        (2 * ((M : ℝ) * v_unit + R_bound * (η * (M : ℝ) / 8) / 3))) < 1) :
    ∃ cs : Fin M → Ω,
      ((M : ℝ)⁻¹ • (∑ i : Fin M, Y₁ (cs i)) ≤ G₀₁ + (η / 8) • (1 + G₁₁)) ∧
      ((M : ℝ)⁻¹ • (∑ i : Fin M, Y₂ (cs i)) ≤ G₀₂ + (η / 8) • (1 + G₁₂)) := by
  let μP : ProbDistribution (Fin M → Ω) := probProdPi (fun _ : Fin M => uP)
  let E₁ (cs : Fin M → Ω) : Prop :=
    ¬ ((M : ℝ)⁻¹ • (∑ i : Fin M, Y₁ (cs i)) ≤ G₀₁ + (η / 8) • (1 + G₁₁))
  let E₂ (cs : Fin M → Ω) : Prop :=
    ¬ ((M : ℝ)⁻¹ • (∑ i : Fin M, Y₂ (cs i)) ≤ G₀₂ + (η / 8) • (1 + G₁₂))
  have hp1 : probEvent μP E₁ ≤ _ :=
    preconditioned_bernstein_abstract hM uP Y₁ G₀₁ G₁₁ hR hv hη hG₁₁_nn hY₁_nn hY₁_le hY₁_avg hY₁_sq
  have hp2 : probEvent μP E₂ ≤ _ :=
    preconditioned_bernstein_abstract hM uP Y₂ G₀₂ G₁₂ hR hv hη hG₁₂_nn hY₂_nn hY₂_le hY₂_avg hY₂_sq
  have hunion : probEvent μP (fun cs => E₁ cs ∨ E₂ cs) < 1 := by
    calc
      probEvent μP (fun cs => E₁ cs ∨ E₂ cs)
        ≤ probEvent μP E₁ + probEvent μP E₂ := probEvent_union_le μP E₁ E₂
      _ ≤ _ + _ := add_le_add hp1 hp2
      _ = 2 * (Fintype.card γ : ℝ) *
          Real.exp (-(η * (M : ℝ) / 8) ^ 2 /
            (2 * ((M : ℝ) * v_unit + R_bound * (η * (M : ℝ) / 8) / 3))) := by ring
      _ < 1 := hfail
  by_contra hnone
  push Not at hnone
  have hall : ∀ cs, E₁ cs ∨ E₂ cs := by
    intro cs
    by_cases h1 : (M : ℝ)⁻¹ • (∑ i : Fin M, Y₁ (cs i)) ≤ G₀₁ + (η / 8) • (1 + G₁₁)
    · exact Or.inr (hnone cs h1)
    · exact Or.inl h1
  have h1 : probEvent μP (fun cs => E₁ cs ∨ E₂ cs) = 1 := by
    rw [probEvent_eq_expect]
    unfold probExpect
    have hterm : ∀ cs, (μP cs : ℝ) * (if E₁ cs ∨ E₂ cs then (1 : ℝ) else 0) = (μP cs : ℝ) :=
      fun cs => by rw [ite_eq_left (hall cs), mul_one]
    simp_rw [hterm]
    exact μP.normalized
  linarith

/-- **Existence of one deterministic list of `M` real symmetric involutions working for BOTH signs
    `±a` and ALL `k`-copy measurements simultaneously (`app_batch.tex:172–183`).** -/
theorem exists_good_involution_list {l k M : ℕ} (hl : 0 < l) (hM : 0 < M)
    {a T η : ℝ} (ha : |a| ≤ 1) (hT : 0 < T) (hη : 0 < η)
    (hfail : 2 * (((2 ^ l : ℕ) : ℝ) ^ (2 * k)) *
      Real.exp (-(η * (M : ℝ) / 8) ^ 2 /
        (2 * ((M : ℝ) * (1 + a ^ 2) ^ (2 * k) + T ^ 2 * (η * (M : ℝ) / 8) / 3))) < 1) :
    ∃ cs : Fin M → Fin (4 * k) → GaloisField 2 l,
      ∀ s : Bool,
        let a' := if s then a else -a
        let b' := 2 * a' / (1 + a' ^ 2)
        (M : ℝ)⁻¹ • (∑ i : Fin M, cappedSquare hl a' T (cs i)) ≤
          phaseMomentOp hl (k := k) a' + (η / 8) • (1 + phaseMomentOp hl (k := k) b') := by
  have hdim_card : (Fintype.card ((Fin k → GaloisField 2 l) × (Fin k → GaloisField 2 l)) : ℝ) =
      ((2 ^ l : ℕ) : ℝ) ^ (2 * k) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, galoisCard hl, ← pow_add, ← two_mul]
    push_cast; rfl
  have hna : |-a| ≤ 1 := by rwa [abs_neg]
  have hsq_neg :
      ∑ c : Fin (4 * k) → GaloisField 2 l,
        (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l) c : ℝ) •
          hermitianSq (cappedSquare hl (-a) T c) ≤
      ((1 + a ^ 2) ^ (2 * k) : ℝ) • phaseMomentOp hl (k := k) (2 * (-a) / (1 + (-a) ^ 2)) := by
    have h := cappedSquare_sq_avg_le (k := k) hl hna hT.le
    nth_rw 1 [neg_sq] at h
    exact h
  obtain ⟨cs, hpos, hneg⟩ := exists_good_two_sign_abstract hM
    (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l))
    (cappedSquare hl a T) (cappedSquare hl (-a) T)
    (phaseMomentOp hl (k := k) a) (phaseMomentOp hl (k := k) (2 * a / (1 + a ^ 2)))
    (phaseMomentOp hl (k := k) (-a)) (phaseMomentOp hl (k := k) (2 * (-a) / (1 + (-a) ^ 2)))
    (R_bound := T ^ 2) (v_unit := (1 + a ^ 2) ^ (2 * k)) (η := η)
    (by positivity) (by positivity) hη
    (phaseMomentOp_nonneg hl (abs_two_mul_div_one_add_sq_le_one a))
    (phaseMomentOp_nonneg hl (abs_two_mul_div_one_add_sq_le_one (-a)))
    (cappedSquare_nonneg hl ha hT.le)
    (cappedSquare_nonneg hl hna hT.le)
    (cappedSquare_le_smul_one hl ha hT.le)
    (cappedSquare_le_smul_one hl hna hT.le)
    (cappedSquare_avg_le_phaseMomentOp hl ha hT.le)
    (cappedSquare_avg_le_phaseMomentOp hl hna hT.le)
    (cappedSquare_sq_avg_le hl ha hT.le)
    hsq_neg
    (by rwa [hdim_card])
  refine ⟨cs, fun s => ?_⟩
  cases s
  · exact hneg
  · exact hpos

/-- **Elementary Gentle Restoration Inequality (`app_batch.tex:186–190`):**
    For any state `A`, orthogonal projection `P` (`P^2 = P`, `0 ≤ P ≤ 1`), and operator
    `0 ≤ F ≤ T • 1`, setting `A' = P A P`:
    `|⟪A - A', F⟫_ℝ| ≤ 2 T √(⟪A, 1 - P⟫_ℝ)`. -/
theorem state_sub_proj_inner_le {α : Type*} [Fintype α] [DecidableEq α]
    (A : MState α) (P : HermitianMat α ℂ) (hP_sq : P.mat * P.mat = P.mat)
    (hP_le : P ≤ 1)
    {F : HermitianMat α ℂ} {T : ℝ} (hT : 0 ≤ T) (hF0 : 0 ≤ F) (hFT : F ≤ T • 1) :
    |⟪A.M - HermitianMat.conj P.mat A.M, F⟫_ℝ| ≤ 2 * T * Real.sqrt ⟪A.M, 1 - P⟫_ℝ := by
  let Q : HermitianMat α ℂ := 1 - P
  have hQ_nn : 0 ≤ Q := sub_nonneg.mpr hP_le
  have hQ_sq : Q.mat * Q.mat = Q.mat := by
    simp only [Q, HermitianMat.mat_sub, HermitianMat.mat_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hP_sq]
    abel
  -- Helper: Cauchy-Schwarz `|⟨u | F | w⟩| ≤ T * ‖u‖ * ‖w‖` for any vectors `u w : α → ℂ`.
  have hcs_vec : ∀ (u w : α → ℂ),
      ‖dotProduct (star u) (F.mat.mulVec w)‖ ≤
        T * Real.sqrt (∑ x, ‖u x‖ ^ 2) * Real.sqrt (∑ x, ‖w x‖ ^ 2) := by
    intro u w
    let u' : α → ℂ := F.sqrt.mat.mulVec u
    let w' : α → ℂ := F.sqrt.mat.mulVec w
    have hdot : dotProduct (star u) (F.mat.mulVec w) = dotProduct (star u') w' := by
      symm
      dsimp only [u', w']
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, F.sqrt.H.eq,
        HermitianMat.sqrt_sq hF0, ← Matrix.dotProduct_mulVec]
    have hnorm_le : ∀ v : α → ℂ,
        ∑ x, ‖(F.sqrt.mat.mulVec v) x‖ ^ 2 ≤ T * ∑ x, ‖v x‖ ^ 2 := by
      intro v
      have hre_lhs : (∑ x, ‖(F.sqrt.mat.mulVec v) x‖ ^ 2 : ℝ) =
          (dotProduct (star v) (F.mat.mulVec v)).re := by
        have h1 : (∑ x, ‖(F.sqrt.mat.mulVec v) x‖ ^ 2 : ℝ) =
            (dotProduct (star (F.sqrt.mat.mulVec v)) (F.sqrt.mat.mulVec v)).re := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        rw [h1, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, F.sqrt.H.eq,
          HermitianMat.sqrt_sq hF0, ← Matrix.dotProduct_mulVec]
      have hre_rhs : T * (∑ x, ‖v x‖ ^ 2 : ℝ) =
          (dotProduct (star v) ((T • (1 : HermitianMat α ℂ)).mat.mulVec v)).re := by
        simp only [HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct, Pi.smul_apply, Pi.star_apply, Complex.real_smul, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have : star (v x) * ((T : ℂ) * v x) = (T : ℂ) * (star (v x) * v x) := by ring
        rw [this, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      rw [hre_lhs, hre_rhs]
      let D : HermitianMat α ℂ := T • (1 : HermitianMat α ℂ) - F
      have hD0 : 0 ≤ D := sub_nonneg.mpr hFT
      have hre_nn : 0 ≤ (star v ⬝ᵥ (D.mat.mulVec v)).re := by
        have h1 : (∑ x, ‖(D.sqrt.mat.mulVec v) x‖ ^ 2 : ℝ) =
            (dotProduct (star (D.sqrt.mat.mulVec v)) (D.sqrt.mat.mulVec v)).re := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, D.sqrt.H.eq,
          HermitianMat.sqrt_sq hD0, ← Matrix.dotProduct_mulVec] at h1
        rw [← h1]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp only [D, HermitianMat.mat_sub, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hre_nn
      linarith
    have hcs_inner : ‖dotProduct (star u') w'‖ ≤
        Real.sqrt (∑ x, ‖u' x‖ ^ 2) * Real.sqrt (∑ x, ‖w' x‖ ^ 2) := by
      have htri : ‖dotProduct (star u') w'‖ ≤ ∑ x, ‖u' x‖ * ‖w' x‖ := by
        calc
          ‖∑ x, star (u' x) * w' x‖ ≤ ∑ x, ‖star (u' x) * w' x‖ := norm_sum_le _ _
          _ = ∑ x, ‖u' x‖ * ‖w' x‖ := Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_star]
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) (fun x => ‖u' x‖) (fun x => ‖w' x‖)
      have hroot := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (Finset.sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hroot
      exact htri.trans hroot
    rw [hdot]
    calc
      ‖dotProduct (star u') w'‖
        ≤ Real.sqrt (∑ x, ‖u' x‖ ^ 2) * Real.sqrt (∑ x, ‖w' x‖ ^ 2) := hcs_inner
      _ ≤ Real.sqrt (T * ∑ x, ‖u x‖ ^ 2) * Real.sqrt (T * ∑ x, ‖w x‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt (hnorm_le u)) (Real.sqrt_le_sqrt (hnorm_le w))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt T * Real.sqrt T) *
            Real.sqrt (∑ x, ‖u x‖ ^ 2) * Real.sqrt (∑ x, ‖w x‖ ^ 2) := by
          rw [Real.sqrt_mul hT, Real.sqrt_mul hT]; ring
      _ = T * Real.sqrt (∑ x, ‖u x‖ ^ 2) * Real.sqrt (∑ x, ‖w x‖ ^ 2) := by
          rw [Real.mul_self_sqrt hT]
  -- Spectral decomposition of `A`: `A = ∑ j, λ_j |v_j⟩⟨v_j|`.
  let ev := A.Hermitian.eigenvalues
  let U := A.Hermitian.eigenvectorUnitary
  let v (j : α) (x : α) : ℂ := U.val x j
  have hev_nn : ∀ j, 0 ≤ ev j := A.psd.eigenvalues_nonneg
  have hev_sum : ∑ j, ev j = 1 := by
    have h := A.Hermitian.sum_eigenvalues_eq_trace
    rw [A.tr'] at h
    exact Complex.ofReal_injective (by simpa [RCLike.ofReal_real_eq_id] using h)
  have hv_norm : ∀ j, ∑ x, ‖v j x‖ ^ 2 = 1 := by
    intro j
    have hU : U.valᴴ * U.val = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp U.2
      rwa [Matrix.star_eq_conjTranspose] at h
    have hjj := congrFun₂ hU j j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hjj
    have hre := congrArg Complex.re hjj
    rw [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [v, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hPv_norm_le : ∀ j, ∑ x, ‖(P.mat.mulVec (v j)) x‖ ^ 2 ≤ 1 := by
    intro j
    have h1 : (∑ x, ‖(P.mat.mulVec (v j)) x‖ ^ 2 : ℝ) +
        (∑ x, ‖(Q.mat.mulVec (v j)) x‖ ^ 2 : ℝ) = ∑ x, ‖v j x‖ ^ 2 := by
      have hinner : ∀ M : HermitianMat α ℂ, M.mat * M.mat = M.mat →
          (∑ x, ‖(M.mat.mulVec (v j)) x‖ ^ 2 : ℝ) = (dotProduct (star (v j)) (M.mat.mulVec (v j))).re := by
        intro M hM
        have hdot : (∑ x, ‖(M.mat.mulVec (v j)) x‖ ^ 2 : ℝ) =
            (dotProduct (star (M.mat.mulVec (v j))) (M.mat.mulVec (v j))).re := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        rw [hdot, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, M.H.eq,
          hM, ← Matrix.dotProduct_mulVec]
      rw [hinner P hP_sq, hinner Q hQ_sq, ← Complex.add_re, ← dotProduct_add, ← Matrix.add_mulVec]
      have hPQ : P.mat + Q.mat = 1 := by
        simp only [Q, HermitianMat.mat_sub, HermitianMat.mat_one]; abel
      rw [hPQ, Matrix.one_mulVec]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    linarith [hv_norm j, Finset.sum_nonneg (s := Finset.univ) fun x _ => sq_nonneg ‖(Q.mat.mulVec (v j)) x‖]
  have hspec : A.m = U.val * Matrix.diagonal (fun j => (ev j : ℂ)) * U.valᴴ := by
    have h := A.Hermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [Function.comp_def, Matrix.star_eq_conjTranspose, U, ev] using h
  -- Express `⟪A, M⟫_ℝ = ∑ j, ev j * Re ⟨v j | M | v j⟩` for any Hermitian `M`.
  have hA_inner_spec : ∀ M : HermitianMat α ℂ,
      ⟪A.M, M⟫_ℝ = ∑ j, ev j * (dotProduct (star (v j)) (M.mat.mulVec (v j))).re := by
    intro M
    rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
    change (A.m * M.mat).trace.re = _
    rw [hspec, Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag_apply]
    simp_rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm _ (ev j : ℂ), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 2
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  -- Express `⟪A - P A P, F⟫_ℝ` in terms of `v j`:
  have hdiff_eq : ⟪A.M - HermitianMat.conj P.mat A.M, F⟫_ℝ =
      ∑ j, ev j *
        (dotProduct (star (Q.mat.mulVec (v j))) (F.mat.mulVec (v j)) +
         dotProduct (star (P.mat.mulVec (v j))) (F.mat.mulVec (Q.mat.mulVec (v j)))).re := by
    have h1 : ⟪A.M - HermitianMat.conj P.mat A.M, F⟫_ℝ = ⟪A.M, F - HermitianMat.conj P.mat F⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right]
      congr 1
      rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
      simp only [HermitianMat.conj_apply_mat, P.H.eq]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [h1, hA_inner_spec]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    have hQ : Q.mat = 1 - P.mat := rfl
    simp only [HermitianMat.mat_sub, HermitianMat.conj_apply_mat, P.H.eq, Matrix.sub_mulVec,
      dotProduct_sub, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    rw [hQ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, P.H.eq, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
    simp only [Matrix.vecMul_sub, sub_dotProduct, Matrix.mul_assoc]
    ring
  -- Express `⟪A, Q⟫_ℝ = ∑ j, ev j * ∑ x, ‖(Q v_j) x‖^2`:
  have hAQ_eq : ⟪A.M, Q⟫_ℝ = ∑ j, ev j * ∑ x, ‖(Q.mat.mulVec (v j)) x‖ ^ 2 := by
    rw [hA_inner_spec Q]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hdot : (∑ x, ‖(Q.mat.mulVec (v j)) x‖ ^ 2 : ℝ) =
        (dotProduct (star (Q.mat.mulVec (v j))) (Q.mat.mulVec (v j))).re := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    symm
    rw [hdot, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Q.H.eq,
      hQ_sq, ← Matrix.dotProduct_mulVec]
  -- Bound `|⟪A - P A P, F⟫|` via triangle inequality + `hcs_vec` + Cauchy-Schwarz over `j`!
  rw [hdiff_eq, hAQ_eq]
  calc
    |∑ j, ev j * (dotProduct (star (Q.mat.mulVec (v j))) (F.mat.mulVec (v j)) +
        dotProduct (star (P.mat.mulVec (v j))) (F.mat.mulVec (Q.mat.mulVec (v j)))).re|
      ≤ ∑ j, |ev j * (dotProduct (star (Q.mat.mulVec (v j))) (F.mat.mulVec (v j)) +
          dotProduct (star (P.mat.mulVec (v j))) (F.mat.mulVec (Q.mat.mulVec (v j)))).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ev j * (2 * T * Real.sqrt (∑ x, ‖(Q.mat.mulVec (v j)) x‖ ^ 2)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (hev_nn j)]
        refine mul_le_mul_of_nonneg_left ?_ (hev_nn j)
        have h2 := hcs_vec (Q.mat.mulVec (v j)) (v j)
        have h3 := hcs_vec (P.mat.mulVec (v j)) (Q.mat.mulVec (v j))
        rw [hv_norm j, Real.sqrt_one, mul_one] at h2
        have hP1 : Real.sqrt (∑ x, ‖(P.mat.mulVec (v j)) x‖ ^ 2) ≤ 1 :=
          (Real.sqrt_le_sqrt (hPv_norm_le j)).trans (by rw [Real.sqrt_one])
        have h3' : ‖dotProduct (star (P.mat.mulVec (v j))) (F.mat.mulVec (Q.mat.mulVec (v j)))‖ ≤
            T * Real.sqrt (∑ x, ‖(Q.mat.mulVec (v j)) x‖ ^ 2) := by
          calc
            _ ≤ T * Real.sqrt (∑ x, ‖(P.mat.mulVec (v j)) x‖ ^ 2) *
                  Real.sqrt (∑ x, ‖(Q.mat.mulVec (v j)) x‖ ^ 2) := h3
            _ ≤ T * 1 * Real.sqrt (∑ x, ‖(Q.mat.mulVec (v j)) x‖ ^ 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP1 hT) (Real.sqrt_nonneg _)
            _ = T * Real.sqrt (∑ x, ‖(Q.mat.mulVec (v j)) x‖ ^ 2) := by ring
        calc
          |(dotProduct (star (Q.mat.mulVec (v j))) (F.mat.mulVec (v j)) +
            dotProduct (star (P.mat.mulVec (v j))) (F.mat.mulVec (Q.mat.mulVec (v j)))).re|
            ≤ ‖dotProduct (star (Q.mat.mulVec (v j))) (F.mat.mulVec (v j)) +
                dotProduct (star (P.mat.mulVec (v j))) (F.mat.mulVec (Q.mat.mulVec (v j)))‖ :=
              Complex.abs_re_le_norm _
          _ ≤ ‖dotProduct (star (Q.mat.mulVec (v j))) (F.mat.mulVec (v j))‖ +
              ‖dotProduct (star (P.mat.mulVec (v j))) (F.mat.mulVec (Q.mat.mulVec (v j)))‖ :=
              norm_add_le _ _
          _ ≤ 2 * T * Real.sqrt (∑ x, ‖(Q.mat.mulVec (v j)) x‖ ^ 2) := by linarith
    _ = 2 * T * ∑ j, Real.sqrt (ev j) * (Real.sqrt (ev j) * Real.sqrt (∑ x, ‖(Q.mat.mulVec (v j)) x‖ ^ 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : Real.sqrt (ev j) * (Real.sqrt (ev j) * Real.sqrt (∑ x, ‖(Q.mat.mulVec (v j)) x‖ ^ 2)) =
            (Real.sqrt (ev j) * Real.sqrt (ev j)) * Real.sqrt (∑ x, ‖(Q.mat.mulVec (v j)) x‖ ^ 2) := by ring
        rw [this, Real.mul_self_sqrt (hev_nn j)]; ring
    _ ≤ 2 * T * Real.sqrt (∑ j, ev j * ∑ x, ‖(Q.mat.mulVec (v j)) x‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
          (fun j => Real.sqrt (ev j))
          (fun j => Real.sqrt (ev j) * Real.sqrt (∑ x, ‖(Q.mat.mulVec (v j)) x‖ ^ 2))
        have hroot := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (Finset.sum_nonneg fun j _ => mul_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))),
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hroot
        have hA1 : ∑ j, (Real.sqrt (ev j)) ^ 2 = 1 := by
          simp_rw [Real.sq_sqrt (hev_nn _)]; exact hev_sum
        have hB1 : ∑ j, (Real.sqrt (ev j) * Real.sqrt (∑ x, ‖(Q.mat.mulVec (v j)) x‖ ^ 2)) ^ 2 =
            ∑ j, ev j * ∑ x, ‖(Q.mat.mulVec (v j)) x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_pow, Real.sq_sqrt (hev_nn j), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        rw [hA1, Real.sqrt_one, one_mul, hB1] at hroot
        exact hroot

/-- Quadratic gentle restoration: `⟪A, F⟫^2 ≤ ⟪P A P, F⟫^2 + 4 T^2 √(⟪A, 1 - P⟫)`. -/
lemma state_sq_sub_proj_le {α : Type*} [Fintype α] [DecidableEq α]
    (A : MState α) (P : HermitianMat α ℂ) (hP_sq : P.mat * P.mat = P.mat) (hP_le : P ≤ 1)
    {F : HermitianMat α ℂ} {T : ℝ} (hT : 0 ≤ T) (hF0 : 0 ≤ F) (hFT : F ≤ T • 1) :
    ⟪A.M, F⟫_ℝ ^ 2 ≤
      ⟪HermitianMat.conj P.mat A.M, F⟫_ℝ ^ 2 + 4 * T ^ 2 * Real.sqrt ⟪A.M, 1 - P⟫_ℝ := by
  let A' := HermitianMat.conj P.mat A.M
  have hA'_nn : 0 ≤ A' := HermitianMat.conj_nonneg P.mat A.nonneg
  have hAF0 : 0 ≤ ⟪A.M, F⟫_ℝ := HermitianMat.inner_ge_zero A.nonneg hF0
  have hA'F0 : 0 ≤ ⟪A', F⟫_ℝ := HermitianMat.inner_ge_zero hA'_nn hF0
  have hAF_le : ⟪A.M, F⟫_ℝ ≤ T := by
    calc
      ⟪A.M, F⟫_ℝ ≤ ⟪A.M, T • (1 : HermitianMat α ℂ)⟫_ℝ := HermitianMat.inner_mono A.nonneg hFT
      _ = T * A.M.trace := by
          rw [inner_smul_right]; simp [HermitianMat.trace_eq_re_trace]
      _ = T := by rw [A.tr, mul_one]
  have hA'_tr : A'.trace ≤ 1 := by
    have htr : A'.trace = ⟪A.M, P⟫_ℝ := by
      rw [HermitianMat.trace_eq_re_trace, HermitianMat.inner_eq_re_trace]
      simp only [A', HermitianMat.conj_apply_mat, P.H.eq]
      rw [Matrix.trace_mul_cycle, hP_sq, Matrix.trace_mul_comm]
    rw [htr]
    calc
      ⟪A.M, P⟫_ℝ ≤ ⟪A.M, (1 : HermitianMat α ℂ)⟫_ℝ := HermitianMat.inner_mono A.nonneg hP_le
      _ = 1 := by simp [A.tr]
  have hA'F_le : ⟪A', F⟫_ℝ ≤ T := by
    calc
      ⟪A', F⟫_ℝ ≤ ⟪A', T • (1 : HermitianMat α ℂ)⟫_ℝ := HermitianMat.inner_mono hA'_nn hFT
      _ = T * A'.trace := by
          rw [inner_smul_right]; simp [HermitianMat.trace_eq_re_trace]
      _ ≤ T * 1 := mul_le_mul_of_nonneg_left hA'_tr hT
      _ = T := mul_one T
  have hdiff := (le_abs_self _).trans (state_sub_proj_inner_le A P hP_sq hP_le hT hF0 hFT)
  rw [inner_sub_left] at hdiff
  have hsq_diff : ⟪A.M, F⟫_ℝ ^ 2 - ⟪A', F⟫_ℝ ^ 2 =
      (⟪A.M, F⟫_ℝ + ⟪A', F⟫_ℝ) * (⟪A.M, F⟫_ℝ - ⟪A', F⟫_ℝ) := by ring
  have hbound : (⟪A.M, F⟫_ℝ + ⟪A', F⟫_ℝ) * (⟪A.M, F⟫_ℝ - ⟪A', F⟫_ℝ) ≤
      (2 * T) * (2 * T * Real.sqrt ⟪A.M, 1 - P⟫_ℝ) := by
    rcases le_total (⟪A.M, F⟫_ℝ - ⟪A', F⟫_ℝ) 0 with hneg | hpos
    · have h1 : (⟪A.M, F⟫_ℝ + ⟪A', F⟫_ℝ) * (⟪A.M, F⟫_ℝ - ⟪A', F⟫_ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (add_nonneg hAF0 hA'F0) hneg
      have h2 : 0 ≤ (2 * T) * (2 * T * Real.sqrt ⟪A.M, 1 - P⟫_ℝ) := by positivity
      linarith
    · exact mul_le_mul (by linarith) hdiff hpos (by linarith)
  linarith

/-- **Preconditioned Batch Second Moment Bound (`eq:batch-second`, `app_batch.tex:111–115, 184–191`):**
    Works uniformly for BOTH the mixed reference `(I/d)^{⊗ k}` AND the symmetric reference `ω_k(I/d)`! -/
theorem preconditioned_batch_second_moment {l k M : ℕ} (hl : 0 < l) (hM : 0 < M)
    {a T η : ℝ} (ha : |a| ≤ 1) (hT : 0 ≤ T) (hη : 0 ≤ η)
    (cs : Fin M → Fin (4 * k) → GaloisField 2 l)
    (hgood :
      (M : ℝ)⁻¹ • (∑ i : Fin M, cappedSquare hl a T (cs i)) ≤
        phaseMomentOp hl (k := k) a +
          (η / 8) • (1 + phaseMomentOp hl (k := k) (2 * a / (1 + a ^ 2))))
    {Y : Type*} [Fintype Y] (p : ProbDistribution Y)
    (A : Y → MState (Fin k → GaloisField 2 l))
    (ref : MState (Fin k → GaloisField 2 l))
    (havg : ∑ y : Y, (p y : ℝ) • (A y).M = ref.M) :
    probExpect p (fun y =>
      (M : ℝ)⁻¹ * ∑ i : Fin M, ⟪(A y).M, cappedLikelihood hl a T (cs i)⟫_ℝ ^ 2) ≤
      (1 + η / 4) *
        (1 + ∑ s ∈ Finset.Icc 1 (2 * k), ((4 * (k : ℝ)) / Real.sqrt ((2 ^ l : ℕ) : ℝ)) ^ s) +
      4 * T ^ 2 * Real.sqrt ⟪ref.M, 1 - distinctProj l k⟫_ℝ := by
  set Rhs : ℝ := 1 + ∑ s ∈ Finset.Icc 1 (2 * k), ((4 * (k : ℝ)) / Real.sqrt ((2 ^ l : ℕ) : ℝ)) ^ s
  have hRhs_ge1 : 1 ≤ Rhs := le_add_of_nonneg_right (Finset.sum_nonneg fun s _ => by positivity)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  -- Bound each outcome `y` using `state_sq_sub_proj_le` + `hgood` + `real_involutions_contraction`!
  have hy_bound : ∀ y : Y,
      (M : ℝ)⁻¹ * ∑ i : Fin M, ⟪(A y).M, cappedLikelihood hl a T (cs i)⟫_ℝ ^ 2 ≤
        (1 + η / 4) * Rhs + 4 * T ^ 2 * Real.sqrt ⟪(A y).M, 1 - distinctProj l k⟫_ℝ := by
    intro y
    let A' := HermitianMat.conj (distinctProj l k).mat (A y).M
    have hA'_nn : 0 ≤ A' := HermitianMat.conj_nonneg _ (A y).nonneg
    have hA'A'_nn : 0 ≤ A'.kronecker A' := hermitian_kronecker_nonneg hA'_nn hA'_nn
    have hrestore :
        (M : ℝ)⁻¹ * ∑ i : Fin M, ⟪(A y).M, cappedLikelihood hl a T (cs i)⟫_ℝ ^ 2 ≤
          ((M : ℝ)⁻¹ * ∑ i : Fin M, ⟪A', cappedLikelihood hl a T (cs i)⟫_ℝ ^ 2) +
            4 * T ^ 2 * Real.sqrt ⟪(A y).M, 1 - distinctProj l k⟫_ℝ := by
      have hsum :
          ∑ i : Fin M, ⟪(A y).M, cappedLikelihood hl a T (cs i)⟫_ℝ ^ 2 ≤
            ∑ i : Fin M, (⟪A', cappedLikelihood hl a T (cs i)⟫_ℝ ^ 2 +
              4 * T ^ 2 * Real.sqrt ⟪(A y).M, 1 - distinctProj l k⟫_ℝ) :=
        Finset.sum_le_sum fun i _ =>
          state_sq_sub_proj_le (A y) (distinctProj l k) (distinctProj_sq l k) (distinctProj_le_one l k)
            hT (cappedLikelihood_nonneg hl ha hT (cs i)) (cappedLikelihood_le_smul_one hl a T (cs i))
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hM_pos.le)
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul] at hmul
      exact hmul
    have hproj_eq :
        (M : ℝ)⁻¹ * ∑ i : Fin M, ⟪A', cappedLikelihood hl a T (cs i)⟫_ℝ ^ 2 =
          ⟪A'.kronecker A', (M : ℝ)⁻¹ • ∑ i : Fin M, cappedSquare hl a T (cs i)⟫_ℝ := by
      rw [inner_smul_right, inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [cappedSquare, hermitian_kronecker_inner, sq]
    have htr_A' : A'.trace ≤ 1 := by
      have htr : A'.trace = ⟪(A y).M, distinctProj l k⟫_ℝ := by
        rw [HermitianMat.trace_eq_re_trace, HermitianMat.inner_eq_re_trace]
        simp only [A', HermitianMat.conj_apply_mat, (distinctProj l k).H.eq]
        rw [Matrix.trace_mul_cycle, distinctProj_sq, Matrix.trace_mul_comm]
      rw [htr]
      calc
        ⟪(A y).M, distinctProj l k⟫_ℝ ≤ ⟪(A y).M, (1 : HermitianMat _ ℂ)⟫_ℝ :=
          HermitianMat.inner_mono (A y).nonneg (distinctProj_le_one l k)
        _ = 1 := by simp [(A y).tr]
    have hA'_one : ⟪A'.kronecker A', (1 : HermitianMat _ ℂ)⟫_ℝ ≤ 1 := by
      rw [← hermitian_kronecker_one, hermitian_kronecker_inner]
      have h1 : ⟪A', (1 : HermitianMat _ ℂ)⟫_ℝ = A'.trace := by
        simp [HermitianMat.trace_eq_re_trace]
      rw [h1]
      have hnn : 0 ≤ A'.trace := HermitianMat.trace_nonneg hA'_nn
      nlinarith
    have hproj_le :
        ⟪A'.kronecker A', (M : ℝ)⁻¹ • ∑ i : Fin M, cappedSquare hl a T (cs i)⟫_ℝ ≤
          (1 + η / 4) * Rhs := by
      have h1 := HermitianMat.inner_mono hA'A'_nn hgood
      conv_rhs at h1 => rw [inner_add_right, inner_smul_right, inner_add_right]
      have hc1 := real_involutions_contraction hl ha (A y)
      have hc2 := real_involutions_contraction hl (abs_two_mul_div_one_add_sq_le_one a) (A y)
      calc
        ⟪A'.kronecker A', (M : ℝ)⁻¹ • ∑ i : Fin M, cappedSquare hl a T (cs i)⟫_ℝ
          ≤ Rhs + (η / 8) * (1 + Rhs) := by linarith [mul_le_mul_of_nonneg_left (add_le_add hA'_one hc2) (by linarith : 0 ≤ η / 8)]
        _ ≤ (1 + η / 4) * Rhs := by nlinarith
    linarith [hrestore, hproj_eq, hproj_le]
  -- Average over `y ~ p` and apply Cauchy-Schwarz / Jensen to `E_y[√(⟪A_y, 1 - P⟫)]`!
  calc
    probExpect p (fun y => (M : ℝ)⁻¹ * ∑ i : Fin M, ⟪(A y).M, cappedLikelihood hl a T (cs i)⟫_ℝ ^ 2)
      ≤ probExpect p (fun y => (1 + η / 4) * Rhs + 4 * T ^ 2 * Real.sqrt ⟪(A y).M, 1 - distinctProj l k⟫_ℝ) :=
        probExpect_mono p hy_bound
    _ = (1 + η / 4) * Rhs + 4 * T ^ 2 * probExpect p (fun y => Real.sqrt ⟪(A y).M, 1 - distinctProj l k⟫_ℝ) := by
        rw [probExpect_add, probExpect_const, probExpect_smul]
    _ ≤ (1 + η / 4) * Rhs + 4 * T ^ 2 * Real.sqrt ⟪ref.M, 1 - distinctProj l k⟫_ℝ := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 4 * T ^ 2))
        -- Jensen for `√`: `∑ p_y √(x_y) ≤ √(∑ p_y x_y)` via `Finset.sum_mul_sq_le_sq_mul_sq`!
        have hnn_x : ∀ y, 0 ≤ ⟪(A y).M, 1 - distinctProj l k⟫_ℝ := fun y =>
          HermitianMat.inner_ge_zero (A y).nonneg (sub_nonneg.mpr (distinctProj_le_one l k))
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y)
          (fun y => Real.sqrt (p y : ℝ))
          (fun y => Real.sqrt (p y : ℝ) * Real.sqrt ⟪(A y).M, 1 - distinctProj l k⟫_ℝ)
        have hroot := Real.sqrt_le_sqrt hsq
        have hsum_eq : (∑ y : Y, Real.sqrt (p y : ℝ) *
            (Real.sqrt (p y : ℝ) * Real.sqrt ⟪(A y).M, 1 - distinctProj l k⟫_ℝ)) =
            probExpect p (fun y => Real.sqrt ⟪(A y).M, 1 - distinctProj l k⟫_ℝ) := by
          unfold probExpect
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← mul_assoc, Real.mul_self_sqrt (prob_nonneg p y)]
        rw [hsum_eq, Real.sqrt_sq (probExpect_nonneg p fun _ => Real.sqrt_nonneg _),
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hroot
        have h1 : ∑ y : Y, (Real.sqrt (p y : ℝ)) ^ 2 = 1 := by
          simp_rw [Real.sq_sqrt (prob_nonneg p _)]; exact p.normalized
        have h2 : ∑ y : Y, (Real.sqrt (p y : ℝ) * Real.sqrt ⟪(A y).M, 1 - distinctProj l k⟫_ℝ) ^ 2 =
            ⟪ref.M, 1 - distinctProj l k⟫_ℝ := by
          calc
            ∑ y : Y, (Real.sqrt (p y : ℝ) * Real.sqrt ⟪(A y).M, 1 - distinctProj l k⟫_ℝ) ^ 2
              = ∑ y : Y, (p y : ℝ) * ⟪(A y).M, 1 - distinctProj l k⟫_ℝ := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [mul_pow, Real.sq_sqrt (prob_nonneg p y), Real.sq_sqrt (hnn_x y)]
            _ = ⟪∑ y : Y, (p y : ℝ) • (A y).M, 1 - distinctProj l k⟫_ℝ := by
                rw [sum_inner]; simp_rw [inner_smul_left]; simp
            _ = ⟪ref.M, 1 - distinctProj l k⟫_ℝ := by rw [havg]
        rw [h1, Real.sqrt_one, one_mul, h2] at hroot
        exact hroot

/-- Discarded collision mass under the mixed reference `(I/d)^{⊗ k}`:
    `Tr((I/d)^{⊗ k} (1 - P)) ≤ k^2 / (2 d)` (`app_batch.tex:188`). -/
lemma uniform_discarded_mass_le {l k : ℕ} (hl : 0 < l) :
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    ⟪((MState.uniform (d := GaloisField 2 l)) ⊗ᴹ^ k).M, 1 - distinctProj l k⟫_ℝ ≤
      (k : ℝ) ^ 2 / (2 * ((2 ^ l : ℕ) : ℝ)) := by
  classical
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  have hd_pos : (0 : ℝ) < (2 ^ l : ℕ) := by positivity
  -- Compute `⟪(I/d)^{⊗ k}, 1 - P⟫ = d^{-k} * |{x : ¬ Injective x}|`!
  have htr : ⟪((MState.uniform (d := GaloisField 2 l)) ⊗ᴹ^ k).M, 1 - distinctProj l k⟫_ℝ =
      (((2 ^ l : ℕ) : ℝ) ^ k)⁻¹ *
        ((Finset.univ.filter (fun x : Fin k → GaloisField 2 l => ¬ Function.Injective x)).card : ℝ) := by
    have hunif_mat : ∀ x y : Fin k → GaloisField 2 l,
        ((MState.uniform (d := GaloisField 2 l)) ⊗ᴹ^ k).m x y =
          if x = y then ((((2 ^ l : ℕ) : ℝ) ^ k)⁻¹ : ℂ) else 0 := by
      intro x y
      change Matrix.piProd (fun _ : Fin k => (MState.uniform (d := GaloisField 2 l)).m) x y = _
      simp only [Matrix.piProd, Matrix.of_apply]
      have h1 : ∀ r : Fin k, (MState.uniform (d := GaloisField 2 l)).m (x r) (y r) =
          if x r = y r then (((2 ^ l : ℕ) : ℝ)⁻¹ : ℂ) else 0 := by
        intro r
        change Matrix.diagonal (fun z : GaloisField 2 l =>
          ((ProbDistribution.uniform (α := GaloisField 2 l) z : ℝ) : ℂ)) (x r) (y r) = _
        rw [Matrix.diagonal_apply]
        by_cases h : x r = y r
        · rw [ite_eq_left h, ite_eq_left h, ProbDistribution.uniform_def, Finset.card_univ,
            galoisCard hl, one_div]; push_cast; rfl
        · rw [ite_eq_right h, ite_eq_right h]
      simp_rw [h1]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [inv_pow]
      · rw [ite_eq_right hxy]
        obtain ⟨r, hr⟩ : ∃ r, x r ≠ y r := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)
    rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Complex.re_sum]
    have hdiag : ∀ x : Fin k → GaloisField 2 l,
        (∑ y, ((MState.uniform (d := GaloisField 2 l)) ⊗ᴹ^ k).m x y * (1 - distinctProj l k).mat y x).re =
        if ¬ Function.Injective x then (((2 ^ l : ℕ) : ℝ) ^ k)⁻¹ else 0 := by
      intro x
      rw [Finset.sum_eq_single x]
      · rw [hunif_mat x x, ite_eq_left rfl]
        simp only [HermitianMat.mat_sub, HermitianMat.mat_one, distinctProj_mat, Matrix.sub_apply,
          Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
        by_cases hinj : Function.Injective x
        · rw [ite_eq_left hinj, sub_self, mul_zero, Complex.zero_re, ite_eq_right (not_not.mpr hinj)]
        · rw [ite_eq_right hinj, sub_zero, mul_one, ← Complex.ofReal_pow,
            ← Complex.ofReal_inv, Complex.ofReal_re, ite_eq_left hinj]
      · intro y _ hy; rw [hunif_mat x y, ite_eq_right (Ne.symm hy), zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    change (∑ x : Fin k → GaloisField 2 l,
      (∑ y, ((MState.uniform (d := GaloisField 2 l)) ⊗ᴹ^ k).m x y *
        (1 - distinctProj l k).mat y x).re) = _
    simp_rw [hdiag, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [htr]
  -- Bound `|{x : ¬ Injective x}| ≤ ∑_{i < j} |{x : x i = x j}| = C(k, 2) * d^{k-1}`!
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)
  have hsub : Finset.univ.filter (fun x : Fin k → GaloisField 2 l => ¬ Function.Injective x) ⊆
      pairs.biUnion (fun p => Finset.univ.filter (fun x : Fin k → GaloisField 2 l => x p.1 = x p.2)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, pairs]
    unfold Function.Injective at hx; push Not at hx
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hx
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · exact ⟨(i, j), hlt, hij_eq⟩
    · exact ⟨(j, i), hgt, hij_eq.symm⟩
  have hfiber : ∀ p ∈ pairs,
      (Finset.univ.filter (fun x : Fin k → GaloisField 2 l => x p.1 = x p.2)).card * (2 ^ l) =
      (2 ^ l) ^ k := by
    intro ⟨i, j⟩ hp
    have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hp).2
    -- Bijection `(Fin k → G) ≃ {x // x i = x j} × G` by shifting `x j` by `a : G`!
    let eShift : {x : Fin k → GaloisField 2 l // x i = x j} × GaloisField 2 l ≃
        (Fin k → GaloisField 2 l) :=
      { toFun := fun ⟨⟨x, _⟩, a⟩ => Function.update x j (x j + a)
        invFun := fun y =>
          (⟨Function.update y j (y i), by simp [hij]⟩, y j - y i)
        left_inv := fun ⟨⟨x, hx⟩, a⟩ => by
          apply Prod.ext
          · apply Subtype.ext; funext r
            by_cases hr : r = j
            · subst hr; simp [hij, hx]
            · simp [hr]
          · simp [hij, hx]
        right_inv := fun y => by
          funext r
          by_cases hr : r = j
          · subst hr; simp
          · simp [hr] }
    have hcard := Fintype.card_congr eShift
    rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin, galoisCard hl] at hcard
    exact hcard
  have hpairs_card : 2 * pairs.card ≤ k * k := by
    have hdisj : Disjoint pairs (pairs.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.swap, Prod.mk.injEq] at h1 h2
      rcases h2 with ⟨⟨a, b⟩, hab, rfl, rfl⟩
      exact lt_asymm h1 hab
    have hsub2 : pairs ∪ pairs.image Prod.swap ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub2
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Prod.swap_injective,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hle
    omega
  have hcard_nat : (Finset.univ.filter (fun x : Fin k → GaloisField 2 l => ¬ Function.Injective x)).card *
      (2 * 2 ^ l) ≤ k ^ 2 * (2 ^ l) ^ k := by
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc
      (Finset.univ.filter (fun x : Fin k → GaloisField 2 l => ¬ Function.Injective x)).card * (2 * 2 ^ l)
        ≤ (∑ p ∈ pairs, (Finset.univ.filter (fun x : Fin k → GaloisField 2 l => x p.1 = x p.2)).card) *
            (2 * 2 ^ l) := Nat.mul_le_mul_right _ h1
      _ = 2 * ∑ p ∈ pairs,
            (Finset.univ.filter (fun x : Fin k → GaloisField 2 l => x p.1 = x p.2)).card * 2 ^ l := by
          rw [mul_comm 2 (2 ^ l), ← mul_assoc, Finset.sum_mul, mul_comm _ 2]
      _ = 2 * ∑ _p ∈ pairs, (2 ^ l) ^ k := by
          congr 1; exact Finset.sum_congr rfl fun p hp => hfiber p hp
      _ = (2 * pairs.card) * (2 ^ l) ^ k := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ (k * k) * (2 ^ l) ^ k := Nat.mul_le_mul_right _ hpairs_card
      _ = k ^ 2 * (2 ^ l) ^ k := by rw [sq]
  have hcard_real : ((Finset.univ.filter (fun x : Fin k → GaloisField 2 l => ¬ Function.Injective x)).card : ℝ) *
      (2 * ((2 ^ l : ℕ) : ℝ)) ≤ (k : ℝ) ^ 2 * (((2 ^ l : ℕ) : ℝ) ^ k) := by
    exact_mod_cast hcard_nat
  have hpow_pos : (0 : ℝ) < ((2 ^ l : ℕ) : ℝ) ^ k := by positivity
  rw [inv_mul_le_iff₀ hpow_pos, mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((2 ^ l : ℕ) : ℝ))]
  linarith

/-- Discarded collision mass under the symmetric reference `ω_k(I/d)`:
    `Tr(ω_k(I/d) (1 - P)) ≤ k^2 / (2 d) + (Z_k(I/d) - 1)` (`app_batch.tex:218–221`). -/
lemma symUniform_discarded_mass_le {l k : ℕ} (hl : 0 < l) :
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    let ρ₀ := MState.uniform (d := GaloisField 2 l)
    ⟪(symState k ρ₀).M, 1 - distinctProj l k⟫_ℝ ≤
      (k : ℝ) ^ 2 / (2 * ((2 ^ l : ℕ) : ℝ)) + (symPartition k ρ₀ - 1) := by
  classical
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  intro ρ₀
  have hZ1 : 1 ≤ symPartition k ρ₀ := (sym_cycle_count_bound k ρ₀).1
  have hZpos : 0 < symPartition k ρ₀ := by linarith
  -- Show `⟪W_k(ρ₀), 1 - P⟫ ≤ ⟪ρ₀^{⊗ k}, 1 - P⟫ + (Z_k(ρ₀) - 1)`!
  have hW_bound : ⟪symWeight k ρ₀, 1 - distinctProj l k⟫_ℝ ≤
      ⟪(ρ₀ ⊗ᴹ^ k).M, 1 - distinctProj l k⟫_ℝ + (symPartition k ρ₀ - 1) := by
    have hunif_mat : ∀ x y : Fin k → GaloisField 2 l,
        (ρ₀ ⊗ᴹ^ k).m x y = if x = y then ((((2 ^ l : ℕ) : ℝ) ^ k)⁻¹ : ℂ) else 0 := by
      intro x y
      change Matrix.piProd (fun _ : Fin k => ρ₀.m) x y = _
      simp only [Matrix.piProd, Matrix.of_apply]
      have h1 : ∀ r : Fin k, ρ₀.m (x r) (y r) = if x r = y r then (((2 ^ l : ℕ) : ℝ)⁻¹ : ℂ) else 0 := by
        intro r
        change Matrix.diagonal (fun z : GaloisField 2 l =>
          ((ProbDistribution.uniform (α := GaloisField 2 l) z : ℝ) : ℂ)) (x r) (y r) = _
        rw [Matrix.diagonal_apply]
        by_cases h : x r = y r
        · rw [ite_eq_left h, ite_eq_left h, ProbDistribution.uniform_def, Finset.card_univ,
            galoisCard hl, one_div]; push_cast; rfl
        · rw [ite_eq_right h, ite_eq_right h]
      simp_rw [h1]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [inv_pow]
      · rw [ite_eq_right hxy]
        obtain ⟨r, hr⟩ : ∃ r, x r ≠ y r := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)
    -- Compute `⟪W_k(ρ₀), 1 - P⟫` and `symPartition k ρ₀` explicitly as sums over `π ∈ S_k`!
    have hperm_tr : ∀ (π : Equiv.Perm (Fin k)) (mask : (Fin k → GaloisField 2 l) → Bool),
        (permMat k π * (ρ₀ ⊗ᴹ^ k).m *
          Matrix.diagonal (fun x => if mask x then (1 : ℂ) else 0)).trace.re =
        ∑ x : Fin k → GaloisField 2 l,
          if mask x ∧ x ∘ π = x then (((2 ^ l : ℕ) : ℝ) ^ k)⁻¹ else 0 := by
      intro π mask
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_eq_single x]
      · rw [hunif_mat x x, ite_eq_left rfl]
        simp only [permMat]
        by_cases hm : mask x = true <;> by_cases hp : x ∘ π = x
        · rw [ite_eq_left hm, ite_eq_left hp, ite_eq_left ⟨hm, hp⟩, one_mul, mul_one,
            ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_re]
        · rw [ite_eq_left hm, ite_eq_right hp, ite_eq_right (fun h => hp h.2), zero_mul,
            zero_mul, Complex.zero_re]
        · rw [ite_eq_right hm, mul_zero, Complex.zero_re, ite_eq_right (fun h => hm h.1)]
        · rw [ite_eq_right hm, mul_zero, Complex.zero_re, ite_eq_right (fun h => hm h.1)]
      · intro y _ hy; rw [hunif_mat y x, ite_eq_right hy, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hW_lhs : ⟪symWeight k ρ₀, 1 - distinctProj l k⟫_ℝ =
        ∑ π : Equiv.Perm (Fin k), ∑ x : Fin k → GaloisField 2 l,
          if (¬ Function.Injective x) ∧ x ∘ π = x then (((2 ^ l : ℕ) : ℝ) ^ k)⁻¹ else 0 := by
      rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, symWeight_mat_eq_sum,
        Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      have h1P : (1 - distinctProj l k).mat =
          Matrix.diagonal (fun x : Fin k → GaloisField 2 l =>
            if decide (¬ Function.Injective x) then (1 : ℂ) else 0) := by
        ext x y
        simp only [HermitianMat.mat_sub, HermitianMat.mat_one, distinctProj_mat, Matrix.sub_apply,
          Matrix.one_apply, Matrix.diagonal_apply]
        by_cases h : x = y
        · subst h; simp only [↓reduceIte]; by_cases hi : Function.Injective x <;> simp [hi]
        · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, sub_zero]
      rw [h1P, hperm_tr π (fun x => decide (¬ Function.Injective x))]
      refine Finset.sum_congr rfl fun x _ => by simp
    have hZ_rhs : symPartition k ρ₀ =
        ∑ π : Equiv.Perm (Fin k), ∑ x : Fin k → GaloisField 2 l,
          if x ∘ π = x then (((2 ^ l : ℕ) : ℝ) ^ k)⁻¹ else 0 := by
      rw [symPartition, HermitianMat.trace_eq_re_trace, RCLike.re_to_complex, symWeight_mat_eq_sum,
        Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      have h1 : permMat k π * (ρ₀ ⊗ᴹ^ k).m =
          permMat k π * (ρ₀ ⊗ᴹ^ k).m * Matrix.diagonal (fun _ => (1 : ℂ)) := by
        rw [Matrix.diagonal_one, Matrix.mul_one]
      rw [h1]
      have := hperm_tr π (fun _ => true)
      simpa using this
    have hid_lhs : (∑ x : Fin k → GaloisField 2 l,
        if (¬ Function.Injective x) ∧ x ∘ (1 : Equiv.Perm (Fin k)) = x then (((2 ^ l : ℕ) : ℝ) ^ k)⁻¹ else 0) =
        ⟪(ρ₀ ⊗ᴹ^ k).M, 1 - distinctProj l k⟫_ℝ := by
      have h1P : (1 - distinctProj l k).mat =
          Matrix.diagonal (fun x : Fin k → GaloisField 2 l =>
            if decide (¬ Function.Injective x) then (1 : ℂ) else 0) := by
        ext x y
        simp only [HermitianMat.mat_sub, HermitianMat.mat_one, distinctProj_mat, Matrix.sub_apply,
          Matrix.one_apply, Matrix.diagonal_apply]
        by_cases h : x = y
        · subst h; simp only [↓reduceIte]; by_cases hi : Function.Injective x <;> simp [hi]
        · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, sub_zero]
      rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
      change _ = ((ρ₀ ⊗ᴹ^ k).m * (1 - distinctProj l k).mat).trace.re
      rw [h1P, ← Matrix.one_mul ((ρ₀ ⊗ᴹ^ k).m), ← permMat_one k, hperm_tr 1]
      refine Finset.sum_congr rfl fun x _ => by simp
    have hid_rhs : (∑ x : Fin k → GaloisField 2 l,
        if x ∘ (1 : Equiv.Perm (Fin k)) = x then (((2 ^ l : ℕ) : ℝ) ^ k)⁻¹ else 0) = 1 := by
      have h1 : ∀ x : Fin k → GaloisField 2 l, x ∘ (1 : Equiv.Perm (Fin k)) = x := fun _ => rfl
      simp only [h1, ↓reduceIte]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, galoisCard hl,
        nsmul_eq_mul, Nat.cast_pow, mul_inv_cancel₀ (by positivity)]
    rw [hW_lhs, hZ_rhs]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin k))),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin k))),
      hid_lhs, hid_rhs, add_sub_cancel_left]
    refine add_le_add le_rfl (Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun x _ => ?_)
    split_ifs <;> first | exact le_rfl | positivity | (exfalso; tauto)
  -- Divide `hW_bound` by `Z_k(ρ₀) ≥ 1`:
  have hstate_eq : ⟪(symState k ρ₀).M, 1 - distinctProj l k⟫_ℝ =
      (symPartition k ρ₀)⁻¹ * ⟪symWeight k ρ₀, 1 - distinctProj l k⟫_ℝ := by
    simp [symState, inner_smul_left]
  rw [hstate_eq]
  have hnn : 0 ≤ ⟪symWeight k ρ₀, 1 - distinctProj l k⟫_ℝ :=
    HermitianMat.inner_ge_zero (symWeight_nonneg k ρ₀) (sub_nonneg.mpr (distinctProj_le_one l k))
  calc
    (symPartition k ρ₀)⁻¹ * ⟪symWeight k ρ₀, 1 - distinctProj l k⟫_ℝ
      ≤ 1 * ⟪symWeight k ρ₀, 1 - distinctProj l k⟫_ℝ :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hZ1) hnn
    _ = ⟪symWeight k ρ₀, 1 - distinctProj l k⟫_ℝ := one_mul _
    _ ≤ ⟪(ρ₀ ⊗ᴹ^ k).M, 1 - distinctProj l k⟫_ℝ + (symPartition k ρ₀ - 1) := hW_bound
    _ ≤ (k : ℝ) ^ 2 / (2 * ((2 ^ l : ℕ) : ℝ)) + (symPartition k ρ₀ - 1) :=
        add_le_add (uniform_discarded_mass_le hl) le_rfl

end PreconditionedBernstein


end WUP.LowerBounds
