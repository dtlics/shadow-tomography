import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import WUP.Foundations
import WUP.LowerBounds
import WUP.ADAPTGradients.Identities

/-!
# Interior Derivatives of Fermionic Excitation Circuits (Corollary J.1: `WUP.ADAPTGradients.Interior`)

Faithful, self-contained Lean 4 formalization of **Corollary J.1 (`cor:interior`,
`app_interior.tex:22–96`)** of *What Uncertainty Protects*, built directly on:
- `WUP.Foundations`: genuine `MState`, `Ket`, `HermitianMat`, `POVM`, `AdaptiveBatchProtocol`,
  Jordan–Wigner `fermiAnn`/`fermiCre`, multi-qubit `pauliMat`, `unitaryEvol`.
- `WUP.LowerBounds` (`prop_weyl`, `realInvolution`, `realInvolutionCircuit`, `IsRealKet`).
- `WUP.ADAPTGradients.Identities` (`grad_swap_identity`, `dualRailCode`, `dualRailIsometry`,
  `dual_rail_excitation_gates`, `cross_pair_swap_sign_cancellation`, `dual_rail_swap_transfer`).

## Architecture
1. **Section 1 (`OccVirExcitationPool`):** Concrete occupied-to-virtual single/double fermionic
   excitation pool `OccVirExcitation m` on `2 * m` spin-orbitals, exact circuit evaluation
   `evalExcList` / `evalExcCircuit`, and genuine calculus interior derivatives `interiorDeriv`
   (with both input-side and output-side `HasDerivAt` theorems).
2. **Section 2 (`DualRailCompilation`):** Exact compilation of logical `Y`, `Y X`, `Y Z`, `Y Z Z`,
   1- and 2-controlled `Y`-rotations, `Z`, `CZ`, `X`, `CNOT`, `Toffoli` (using 1 clean helper),
   and controlled Hadamard (`H = e^{-iπY/4} Z`) into dual-rail single/double excitations
   `S_r` and `D_{rs}`.
3. **Section 3 (`CtrlInvolutionCompile`):** Exact compilation of controlled real involutions
   `C_j = ctrlOnOne(evalRealCircuit (realInvolutionCircuit hl (cs j)))` into `≤ 94 * len`
   dual-rail primitives with zero ancilla leakage.
4. **Section 4 (`BlockAssembly`):** Assembly of `U(θ) = e^{π S_0/4} ∏ C_j† e^{θ_j S_0} C_j`
   and exact derivative identity `∂_j E = Tr(ρ O_j)` for the 1-body objective `H = (1/2) Z_{i_0}`
   (`λ_H = 1/2`).
5. **Section 5 (`RepetitionElimination`):** Cross-pair swap compiler `elimReps` using
   `L_{BC} L_{AB}` (`dual_rail_swap_transfer`) so every excitation generator is used at most once,
   plus zero-angle padding `padFullPool` to an exact-once ordering of the full pool.
6. **Section 6 (`CorInterior`):** Batch-preserving `isometryPullbackProtocol` and **Corollary J.1
   (`cor_interior`)** proving `B = Ω(log p)` whenever total copies are `polylog p`, on unknown
   real pure half-filled trial outputs and a known 1-body objective with `λ_H = 1/2`.
-/

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations WUP.LowerBounds
open scoped Classical ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

private lemma mstate_m_conjTranspose {d : Type} [Fintype d] [DecidableEq d] (σ : MState d) :
    σ.mᴴ = σ.m := σ.M.H.eq

private lemma hermitian_mat_conjTranspose {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) : H.matᴴ = H.mat := H.H.eq

private def mkHermMat {d : Type} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℂ) (hA : Aᴴ = A) : HermitianMat d ℂ :=
  ⟨A, by rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hA⟩

@[simp] private lemma mkHermMat_mat {d : Type} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℂ) (hA : Aᴴ = A) : (mkHermMat A hA).mat = A := rfl

/-! ## Section 1: Occupied-to-Virtual Fermionic Excitation Pool & Interior Derivatives -/

section OccVirExcitationPool

/-- Concrete full pool of occupied-to-virtual single and double fermionic excitations on
    `2 * m` spin-orbitals (`m` occupied modes `occMode m i` and `m` virtual modes `virMode m a`). -/
inductive OccVirExcitation (m : ℕ) : Type
  | single (i a : Fin m)
  | double (i₁ i₂ : Fin m) (hi : i₁ < i₂) (a₁ a₂ : Fin m) (ha : a₁ < a₂)
  deriving DecidableEq

/-- Ordered pairs of indices in `Fin m`. -/
abbrev StrictPair (m : ℕ) : Type := { p : Fin m × Fin m // p.1 < p.2 }

/-- Explicit equivalence between `OccVirExcitation m` and singles `⊕` doubles. -/
def occVirExcitationEquiv (m : ℕ) :
    OccVirExcitation m ≃ (Fin m × Fin m) ⊕ (StrictPair m × StrictPair m) where
  toFun
    | .single i a => Sum.inl (i, a)
    | .double i₁ i₂ hi a₁ a₂ ha => Sum.inr (⟨(i₁, i₂), hi⟩, ⟨(a₁, a₂), ha⟩)
  invFun
    | Sum.inl (i, a) => .single i a
    | Sum.inr (⟨(i₁, i₂), hi⟩, ⟨(a₁, a₂), ha⟩) => .double i₁ i₂ hi a₁ a₂ ha
  left_inv g := by cases g <;> rfl
  right_inv x := by rcases x with ⟨i, a⟩ | ⟨⟨⟨i₁, i₂⟩, hi⟩, ⟨⟨a₁, a₂⟩, ha⟩⟩ <;> rfl

instance (m : ℕ) : Fintype (OccVirExcitation m) :=
  Fintype.ofEquiv _ (occVirExcitationEquiv m).symm

lemma card_strictPair_le (m : ℕ) : Fintype.card (StrictPair m) ≤ m * m := by
  have h1 : Fintype.card (StrictPair m) ≤ Fintype.card (Fin m × Fin m) :=
    Fintype.card_subtype_le _
  simpa [Fintype.card_prod, Fintype.card_fin] using h1

lemma card_occVirExcitation_ge (m : ℕ) : m ≤ Fintype.card (OccVirExcitation m) := by
  rw [Fintype.card_congr (occVirExcitationEquiv m), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  have hsq : m ≤ m * m := by
    cases m with
    | zero => simp
    | succ k => exact Nat.le_mul_of_pos_right (k + 1) (Nat.succ_pos k)
  omega

lemma card_occVirExcitation_le (m : ℕ) :
    Fintype.card (OccVirExcitation m) ≤ m ^ 2 + m ^ 4 := by
  rw [Fintype.card_congr (occVirExcitationEquiv m), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin]
  have hsp := card_strictPair_le m
  have hsp2 : Fintype.card (StrictPair m) * Fintype.card (StrictPair m) ≤ (m * m) * (m * m) :=
    Nat.mul_le_mul hsp hsp
  have hpow2 : m * m = m ^ 2 := by ring
  have hpow4 : (m * m) * (m * m) = m ^ 4 := by ring
  omega

/-- Skew-Hermitian fermionic excitation generator `T - T†` on `2 * m` spin-orbitals. -/
def excGen {m : ℕ} : OccVirExcitation m → Matrix (QubitVec (2 * m)) (QubitVec (2 * m)) ℂ
  | .single i a => fermiPairGen (2 * m) (occMode m i) (virMode m a)
  | .double i₁ i₂ _ a₁ a₂ _ =>
      let T := fermiCre (2 * m) (virMode m a₁) * fermiCre (2 * m) (virMode m a₂) *
        fermiAnn (2 * m) (occMode m i₂) * fermiAnn (2 * m) (occMode m i₁)
      T - Tᴴ

lemma excGen_skew {m : ℕ} (g : OccVirExcitation m) : (excGen g)ᴴ = -excGen g := by
  cases g with
  | single i a =>
      unfold excGen fermiPairGen
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, fermiCre,
        Matrix.conjTranspose_conjTranspose]
      abel
  | double i₁ i₂ hi a₁ a₂ ha =>
      dsimp only [excGen]
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
      abel

/-- Hermitian generator `i * excGen g` so that `unitaryEvol (excHerm g) θ = exp(θ * excGen g)`. -/
def excHerm {m : ℕ} (g : OccVirExcitation m) : HermitianMat (QubitVec (2 * m)) ℂ :=
  ⟨Complex.I • excGen g, by
    change (Complex.I • excGen g)ᴴ = Complex.I • excGen g
    rw [Matrix.conjTranspose_smul, excGen_skew g]
    simp⟩

/-- Unitary excitation gate `exp(θ * excGen g)` for `g : OccVirExcitation m`. -/
def excGate {m : ℕ} (g : OccVirExcitation m) (θ : ℝ) :
    Matrix (QubitVec (2 * m)) (QubitVec (2 * m)) ℂ :=
  unitaryEvol (excHerm g) θ

lemma excGate_unitary {m : ℕ} (g : OccVirExcitation m) (θ : ℝ) :
    excGate g θ ∈ Matrix.unitaryGroup (QubitVec (2 * m)) ℂ :=
  unitaryEvol_unitary (excHerm g) θ

lemma excGate_zero {m : ℕ} (g : OccVirExcitation m) : excGate g 0 = 1 :=
  unitaryEvol_zero (excHerm g)

lemma excGate_add {m : ℕ} (g : OccVirExcitation m) (θ₁ θ₂ : ℝ) :
    excGate g (θ₁ + θ₂) = excGate g θ₁ * excGate g θ₂ :=
  unitaryEvol_add (excHerm g) θ₁ θ₂

lemma excGate_neg {m : ℕ} (g : OccVirExcitation m) (θ : ℝ) :
    excGate g (-θ) = (excGate g θ)ᴴ :=
  (unitaryEvol_conjTranspose (excHerm g) θ).symm

lemma excGen_single_diag {m : ℕ} (r : Fin m) :
    excGen (.single r r) = dualRailSingleS m r := by
  unfold excGen fermiPairGen dualRailSingleS dualRailPairT
  simp only [Matrix.conjTranspose_mul, fermiCre, Matrix.conjTranspose_conjTranspose]

lemma excGate_single_cross {m : ℕ} (A B : Fin m) (θ : ℝ) :
    excGate (.single A B) θ = fermiPairExp (2 * m) (occMode m A) (virMode m B) θ := rfl

lemma excGen_double_diag {m : ℕ} {r s : Fin m} (hrs : r < s) :
    excGen (.double r s hrs r s hrs) = dualRailDoubleD m r s := by
  have hne : r.val ≠ s.val := Nat.ne_of_lt hrs
  have h_ir_as : occMode m r ≠ virMode m s := fun h => by
    have := congrArg Fin.val h; simp [occMode, virMode] at this; omega
  have h_ir_is : occMode m r ≠ occMode m s := fun h => by
    have := congrArg Fin.val h; simp [occMode] at this; omega
  have hT : fermiCre (2 * m) (virMode m r) * fermiCre (2 * m) (virMode m s) *
        fermiAnn (2 * m) (occMode m s) * fermiAnn (2 * m) (occMode m r) =
      dualRailPairT m r * dualRailPairT m s := by
    unfold dualRailPairT
    have h1 : fermiAnn (2 * m) (occMode m r) * fermiCre (2 * m) (virMode m s) =
        -(fermiCre (2 * m) (virMode m s) * fermiAnn (2 * m) (occMode m r)) := by
      have h := fermiAnn_cre_anticomm (2 * m) (occMode m r) (virMode m s)
      simp only [h_ir_as, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_left h
    have h2 : fermiAnn (2 * m) (occMode m r) * fermiAnn (2 * m) (occMode m s) =
        -(fermiAnn (2 * m) (occMode m s) * fermiAnn (2 * m) (occMode m r)) :=
      eq_neg_of_add_eq_zero_left (fermiAnn_anticomm (2 * m) (occMode m r) (occMode m s))
    calc fermiCre (2 * m) (virMode m r) * fermiCre (2 * m) (virMode m s) *
            fermiAnn (2 * m) (occMode m s) * fermiAnn (2 * m) (occMode m r)
        = fermiCre (2 * m) (virMode m r) * fermiCre (2 * m) (virMode m s) *
            (fermiAnn (2 * m) (occMode m s) * fermiAnn (2 * m) (occMode m r)) := by
          simp only [Matrix.mul_assoc]
      _ = fermiCre (2 * m) (virMode m r) * fermiCre (2 * m) (virMode m s) *
            (-(fermiAnn (2 * m) (occMode m r) * fermiAnn (2 * m) (occMode m s))) := by
          rw [h2, neg_neg]
      _ = -(fermiCre (2 * m) (virMode m r) *
            (fermiCre (2 * m) (virMode m s) * fermiAnn (2 * m) (occMode m r)) *
            fermiAnn (2 * m) (occMode m s)) := by
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = fermiCre (2 * m) (virMode m r) * fermiAnn (2 * m) (occMode m r) *
            (fermiCre (2 * m) (virMode m s) * fermiAnn (2 * m) (occMode m s)) := by
          rw [show fermiCre (2 * m) (virMode m s) * fermiAnn (2 * m) (occMode m r) =
            -(fermiAnn (2 * m) (occMode m r) * fermiCre (2 * m) (virMode m s)) by rw [h1, neg_neg]]
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  dsimp only [excGen, dualRailDoubleD]
  rw [hT]

/-- Left-to-right unitary evaluation of an excitation circuit `L : List (OccVirExcitation m × ℝ)`:
    `evalExcList ((g, θ) :: rest) = evalExcList rest * excGate g θ`, so gates apply in list order. -/
def evalExcList {m : ℕ} :
    List (OccVirExcitation m × ℝ) → Matrix (QubitVec (2 * m)) (QubitVec (2 * m)) ℂ
  | [] => 1
  | (g, θ) :: rest => evalExcList rest * excGate g θ

lemma evalExcList_append {m : ℕ} (L₁ L₂ : List (OccVirExcitation m × ℝ)) :
    evalExcList (L₁ ++ L₂) = evalExcList L₂ * evalExcList L₁ := by
  induction L₁ with
  | nil => simp [evalExcList]
  | cons a as ih =>
      rcases a with ⟨g, θ⟩
      simp only [List.cons_append, evalExcList, ih, Matrix.mul_assoc]

lemma evalExcList_unitary {m : ℕ} (L : List (OccVirExcitation m × ℝ)) :
    evalExcList L ∈ Matrix.unitaryGroup (QubitVec (2 * m)) ℂ := by
  induction L with
  | nil => exact Submonoid.one_mem _
  | cons a as ih =>
      rcases a with ⟨g, θ⟩
      exact Submonoid.mul_mem _ ih (excGate_unitary g θ)

lemma evalExcList_zeros {m : ℕ} (L : List (OccVirExcitation m × ℝ))
    (h0 : ∀ x ∈ L, x.2 = 0) :
    evalExcList L = 1 := by
  induction L with
  | nil => rfl
  | cons a as ih =>
      rcases a with ⟨g, θ⟩
      have hθ : θ = 0 := h0 (g, θ) List.mem_cons_self
      have has : evalExcList as = 1 := ih fun x hx => h0 x (List.mem_cons_of_mem _ hx)
      simp [evalExcList, hθ, has, excGate_zero]

/-- Substitute a parameter vector `φ : Fin circuit.length → ℝ` into a fixed gate list. -/
def circuitWithAngles {m : ℕ} (circuit : List (OccVirExcitation m × ℝ))
    (φ : Fin circuit.length → ℝ) : List (OccVirExcitation m × ℝ) :=
  List.ofFn fun idx : Fin circuit.length => (circuit[idx.val].1, φ idx)

/-- Prescribed angle vector of a specified excitation circuit. -/
def circuitAngles {m : ℕ} (circuit : List (OccVirExcitation m × ℝ)) : Fin circuit.length → ℝ :=
  fun idx => circuit[idx.val].2

lemma circuitWithAngles_prescribed {m : ℕ} (circuit : List (OccVirExcitation m × ℝ)) :
    circuitWithAngles circuit (circuitAngles circuit) = circuit := by
  apply List.ext_getElem
  · simp [circuitWithAngles]
  · intro i hi1 hi2
    simp [circuitWithAngles, circuitAngles]

/-- Parameterized unitary `U(φ)` of an excitation circuit. -/
def evalExcCircuit {m : ℕ} (circuit : List (OccVirExcitation m × ℝ))
    (φ : Fin circuit.length → ℝ) : Matrix (QubitVec (2 * m)) (QubitVec (2 * m)) ℂ :=
  evalExcList (circuitWithAngles circuit φ)

lemma evalExcCircuit_unitary {m : ℕ} (circuit : List (OccVirExcitation m × ℝ))
    (φ : Fin circuit.length → ℝ) :
    evalExcCircuit circuit φ ∈ Matrix.unitaryGroup (QubitVec (2 * m)) ℂ :=
  evalExcList_unitary _

lemma evalExcCircuit_prescribed {m : ℕ} (circuit : List (OccVirExcitation m × ℝ)) :
    evalExcCircuit circuit (circuitAngles circuit) = evalExcList circuit := by
  rw [evalExcCircuit, circuitWithAngles_prescribed]

lemma evalExcCircuit_update_shift {m : ℕ} (circuit : List (OccVirExcitation m × ℝ))
    (k : Fin circuit.length) (t : ℝ) :
    evalExcCircuit circuit (Function.update (circuitAngles circuit) k (circuitAngles circuit k + t)) =
      (evalExcList (circuit.drop (k.val + 1)) * excGate circuit[k.val].1 t *
        (evalExcList (circuit.drop (k.val + 1)))ᴴ) * evalExcList circuit := by
  have hsplit_orig : circuit = circuit.take k.val ++ circuit[k.val] :: circuit.drop (k.val + 1) := by
    have ht := List.take_append_drop k.val circuit
    have hd : circuit.drop k.val = circuit[k.val] :: circuit.drop (k.val + 1) :=
      List.drop_eq_getElem_cons k.isLt
    rw [← hd]; exact ht.symm
  have hsplit_upd : circuitWithAngles circuit
        (Function.update (circuitAngles circuit) k (circuitAngles circuit k + t)) =
      circuit.take k.val ++ (circuit[k.val].1, circuit[k.val].2 + t) :: circuit.drop (k.val + 1) := by
    apply List.ext_getElem
    · simp [circuitWithAngles]; omega
    · intro i hi1 hi2
      have hi : i < circuit.length := by simpa [circuitWithAngles] using hi1
      simp only [circuitWithAngles, List.getElem_ofFn]
      by_cases hlt : i < k.val
      · have hne : (⟨i, hi⟩ : Fin circuit.length) ≠ k := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [List.getElem_append_left (by simp; omega), List.getElem_take]
        simp [Function.update, hne, circuitAngles]
      · by_cases heq : i = k.val
        · rw [List.getElem_append_right (by simp; omega)]
          have hlen : (circuit.take k.val).length = k.val := by simp
          simp [hlen, heq, Function.update, circuitAngles]
        · have hgt : k.val < i := by omega
          have hne : (⟨i, hi⟩ : Fin circuit.length) ≠ k := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [List.getElem_append_right (by simp; omega)]
          have hlen : (circuit.take k.val).length = k.val := by simp
          have hidx : i - (circuit.take k.val).length = (i - k.val - 1) + 1 := by omega
          simp only [hidx, List.getElem_cons_succ, List.getElem_drop,
            show k.val + 1 + (i - k.val - 1) = i by omega, Function.update, hne, ↓reduceDIte,
            circuitAngles]
  have hW_u : (evalExcList (circuit.drop (k.val + 1)))ᴴ * evalExcList (circuit.drop (k.val + 1)) = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp (evalExcList_unitary (circuit.drop (k.val + 1)))
    rwa [Matrix.star_eq_conjTranspose] at h
  unfold evalExcCircuit
  rw [hsplit_upd, evalExcList_append]
  conv_rhs => arg 2; rw [hsplit_orig]
  rw [evalExcList_append]
  dsimp only [evalExcList]
  have hadd : excGate circuit[k.val].1 (circuit[k.val].2 + t) =
      excGate circuit[k.val].1 t * excGate circuit[k.val].1 circuit[k.val].2 := by
    rw [add_comm, excGate_add]
  rw [hadd]
  calc evalExcList (circuit.drop (k.val + 1)) *
        (excGate circuit[k.val].1 t * excGate circuit[k.val].1 circuit[k.val].2) *
        evalExcList (circuit.take k.val)
      = evalExcList (circuit.drop (k.val + 1)) * excGate circuit[k.val].1 t *
          ((evalExcList (circuit.drop (k.val + 1)))ᴴ * evalExcList (circuit.drop (k.val + 1))) *
          excGate circuit[k.val].1 circuit[k.val].2 * evalExcList (circuit.take k.val) := by
        rw [hW_u, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (evalExcList (circuit.drop (k.val + 1)) * excGate circuit[k.val].1 t *
          (evalExcList (circuit.drop (k.val + 1)))ᴴ) *
        (evalExcList (circuit.drop (k.val + 1)) * excGate circuit[k.val].1 circuit[k.val].2 *
          evalExcList (circuit.take k.val)) := by simp only [Matrix.mul_assoc]

/-- Exact interior partial derivative `∂_k E(θ*)` at gate `k : Fin circuit.length` expressed
    intrinsically in terms of the trial output state `ρ_out = U(θ*) ρ_in U(θ*)†`, objective `H`,
    and the suffix circuit `circuit.drop (k + 1)`. -/
def interiorDeriv {m : ℕ} (circuit : List (OccVirExcitation m × ℝ))
    (H : HermitianMat (QubitVec (2 * m)) ℂ)
    (ρ_out : MState (QubitVec (2 * m))) (k : Fin circuit.length) : ℝ :=
  gradDir H ρ_out
    ((2 : ℝ) • unitaryConjHerm (evalExcList (circuit.drop (k.val + 1))) (excHerm circuit[k.val].1))

/-- Intrinsic trial-output calculus characterization of `interiorDeriv`. -/
theorem hasDerivAt_interiorDeriv_from_output {m : ℕ}
    (circuit : List (OccVirExcitation m × ℝ))
    (H : HermitianMat (QubitVec (2 * m)) ℂ)
    (ρ_out : MState (QubitVec (2 * m))) (k : Fin circuit.length) :
    let θ₀ := circuitAngles circuit
    let U₀ := evalExcList circuit
    let hUrel : ∀ t : ℝ,
        evalExcCircuit circuit (Function.update θ₀ k (θ₀ k + t)) * U₀ᴴ ∈
          Matrix.unitaryGroup (QubitVec (2 * m)) ℂ := fun t =>
      Submonoid.mul_mem _ (evalExcCircuit_unitary _ _) (by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_conjTranspose]
        have h := (Matrix.mem_unitaryGroup_iff').mp (evalExcList_unitary circuit)
        rwa [Matrix.star_eq_conjTranspose] at h)
    HasDerivAt
      (fun t : ℝ =>
        (unitaryConjState (evalExcCircuit circuit (Function.update θ₀ k (θ₀ k + t)) * U₀ᴴ)
          (hUrel t) ρ_out).exp_val H)
      (interiorDeriv circuit H ρ_out k) 0 := by
  intro θ₀ U₀ hUrel
  let W := evalExcList (circuit.drop (k.val + 1))
  have hW_u : W ∈ Matrix.unitaryGroup (QubitVec (2 * m)) ℂ := evalExcList_unitary _
  have hWdag_u : Wᴴ ∈ Matrix.unitaryGroup (QubitVec (2 * m)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have h := (Matrix.mem_unitaryGroup_iff').mp hW_u
    rwa [Matrix.star_eq_conjTranspose] at h
  have hU₀_r : U₀ * U₀ᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp (evalExcList_unitary circuit)
    rwa [Matrix.star_eq_conjTranspose] at h
  have hrel_eq : ∀ t : ℝ,
      evalExcCircuit circuit (Function.update θ₀ k (θ₀ k + t)) * U₀ᴴ =
        unitaryEvol ((1 / 2 : ℝ) • ((2 : ℝ) • unitaryConjHerm W (excHerm circuit[k.val].1))) t := by
    intro t
    rw [evalExcCircuit_update_shift circuit k t, Matrix.mul_assoc, hU₀_r, Matrix.mul_one]
    have hhalf : (1 / 2 : ℝ) • ((2 : ℝ) • unitaryConjHerm W (excHerm circuit[k.val].1)) =
        unitaryConjHerm W (excHerm circuit[k.val].1) := by
      rw [smul_smul]; norm_num
    rw [hhalf]
    have hc := unitaryEvol_conj Wᴴ hWdag_u (excHerm circuit[k.val].1) t
    simpa only [Matrix.conjTranspose_conjTranspose, excGate, W] using hc
  have hswap := (grad_swap_identity H ρ_out
    ((2 : ℝ) • unitaryConjHerm W (excHerm circuit[k.val].1))).1
  have hfun : (fun t : ℝ =>
        (unitaryConjState (evalExcCircuit circuit (Function.update θ₀ k (θ₀ k + t)) * U₀ᴴ)
          (hUrel t) ρ_out).exp_val H) =
      (fun t : ℝ =>
        (unitaryConjState
          (unitaryEvol ((1 / 2 : ℝ) • ((2 : ℝ) • unitaryConjHerm W (excHerm circuit[k.val].1))) t)
          (unitaryEvol_unitary _ t) ρ_out).exp_val H) := by
    funext t
    simp only [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M,
      unitaryConjState_m, hrel_eq t]
  rw [hfun]
  exact hswap

/-- Input-side calculus characterization: `interiorDeriv` equals the exact partial derivative
    `(∂/∂θ_k) ⟨H⟩_{U(θ) ρ_in U(θ)†}` evaluated at the prescribed parameter point `θ = θ*`. -/
theorem hasDerivAt_interiorDeriv_from_input {m : ℕ}
    (circuit : List (OccVirExcitation m × ℝ))
    (H : HermitianMat (QubitVec (2 * m)) ℂ)
    (ρ_in : MState (QubitVec (2 * m))) (k : Fin circuit.length) :
    let θ₀ := circuitAngles circuit
    let ρ_out := unitaryConjState (evalExcList circuit) (evalExcList_unitary circuit) ρ_in
    HasDerivAt
      (fun s : ℝ =>
        (unitaryConjState (evalExcCircuit circuit (Function.update θ₀ k s))
          (evalExcCircuit_unitary _ _) ρ_in).exp_val H)
      (interiorDeriv circuit H ρ_out k) (θ₀ k) := by
  intro θ₀ ρ_out
  let U₀ := evalExcList circuit
  have hU₀_l : U₀ᴴ * U₀ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp (evalExcList_unitary circuit)
    rwa [Matrix.star_eq_conjTranspose] at h
  let hUrel : ∀ t : ℝ,
      evalExcCircuit circuit (Function.update θ₀ k (θ₀ k + t)) * U₀ᴴ ∈
        Matrix.unitaryGroup (QubitVec (2 * m)) ℂ := fun t =>
    Submonoid.mul_mem _ (evalExcCircuit_unitary _ _) (by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      exact hU₀_l)
  let f : ℝ → ℝ := fun t =>
    (unitaryConjState (evalExcCircuit circuit (Function.update θ₀ k (θ₀ k + t)) * U₀ᴴ)
      (hUrel t) ρ_out).exp_val H
  have h0 : HasDerivAt f (interiorDeriv circuit H ρ_out k) 0 :=
    hasDerivAt_interiorDeriv_from_output circuit H ρ_out k
  have hshift : HasDerivAt (fun s : ℝ => f (s - θ₀ k)) (interiorDeriv circuit H ρ_out k) (θ₀ k) := by
    have h := HasDerivAt.comp_sub_const (θ₀ k) (θ₀ k) (f := f) (by simpa [sub_self] using h0)
    exact h
  have hfun : (fun s : ℝ =>
        (unitaryConjState (evalExcCircuit circuit (Function.update θ₀ k s))
          (evalExcCircuit_unitary _ _) ρ_in).exp_val H) =
      fun s : ℝ => f (s - θ₀ k) := by
    funext s
    let U_s := evalExcCircuit circuit (Function.update θ₀ k s)
    have hadd : θ₀ k + (s - θ₀ k) = s := by ring
    have hmat : U_s * ρ_in.m * U_sᴴ = (U_s * U₀ᴴ) * (U₀ * ρ_in.m * U₀ᴴ) * (U_s * U₀ᴴ)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc U_s * ρ_in.m * U_sᴴ
          = U_s * (U₀ᴴ * U₀) * ρ_in.m * (U₀ᴴ * U₀) * U_sᴴ := by
            rw [hU₀_l, Matrix.mul_one, Matrix.mul_one]
        _ = (U_s * U₀ᴴ) * (U₀ * ρ_in.m * U₀ᴴ) * (U₀ * U_sᴴ) := by
            simp only [Matrix.mul_assoc]
    dsimp only [f]
    simp only [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M,
      unitaryConjState_m]
    rw [hadd]
    change (U_s * ρ_in.m * U_sᴴ * H.mat).trace.re =
      ((U_s * U₀ᴴ) * (U₀ * ρ_in.m * U₀ᴴ) * (U_s * U₀ᴴ)ᴴ * H.mat).trace.re
    rw [hmat]
  rw [hfun]
  exact hshift

/-- Appending any list of zero-angle excitation gates leaves all existing interior derivatives
    unchanged. -/
lemma interiorDeriv_append_zeros {m : ℕ}
    (circuit pad : List (OccVirExcitation m × ℝ))
    (hpad : ∀ x ∈ pad, x.2 = 0)
    (H : HermitianMat (QubitVec (2 * m)) ℂ)
    (ρ_out : MState (QubitVec (2 * m))) (k : Fin circuit.length) :
    let k' : Fin (circuit ++ pad).length := ⟨k.val, by simp; omega⟩
    interiorDeriv (circuit ++ pad) H ρ_out k' = interiorDeriv circuit H ρ_out k := by
  intro k'
  unfold interiorDeriv
  have hget : (circuit ++ pad)[k'.val] = circuit[k.val] :=
    List.getElem_append_left k.isLt
  have hdrop : (circuit ++ pad).drop (k'.val + 1) = circuit.drop (k.val + 1) ++ pad := by
    rw [List.drop_append]
    have h0 : k'.val + 1 - circuit.length = 0 := by dsimp [k']; omega
    rw [h0, List.drop_zero]
  rw [hget, hdrop, evalExcList_append, evalExcList_zeros pad hpad, Matrix.one_mul]

/-- A pure ket on `2 * m` fermionic modes is half-filled if its support lies strictly in the
    exact `m`-particle Hamming-weight sector (`app_interior.tex:26, 91`). -/
def IsHalfFilledKet {m : ℕ} (ψ : Ket (QubitVec (2 * m))) : Prop :=
  ∀ y : QubitVec (2 * m), ψ.vec y ≠ 0 → ∑ k : Fin (2 * m), (y k).val = m

end OccVirExcitationPool

/-! ## Section 2: Dual-Rail Logical Primitives & Elementary Gate Compilation (`app_interior.tex:37–63`) -/

section DualRailCompilation

private lemma qubit_zero_or_one (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

/-- Single-pair (`S_r`) or two-pair (`D_{rs}`, `r < s`) dual-rail excitation primitive on `m` pairs. -/
inductive DualRailPrim (m : ℕ) : Type
  | primSingle (r : Fin m) (θ : ℝ)
  | primDouble (r s : Fin m) (hrs : r < s) (θ : ℝ)

/-- Logical unitary on `QubitVec m` induced by one `DualRailPrim m` on the dual-rail code. -/
def evalPrimLogical {m : ℕ} : DualRailPrim m → Matrix (QubitVec m) (QubitVec m) ℂ
  | .primSingle r θ => unitaryEvol (pauliHerm (singleQubitPauli r .Y)) θ
  | .primDouble r s _ θ =>
      unitaryEvol ((1 / 2 : ℝ) •
        (pauliHerm (twoQubitPauli r .Y s .X) + pauliHerm (twoQubitPauli r .X s .Y))) θ

/-- Left-to-right logical unitary evaluation of a list of `DualRailPrim m`. -/
def evalPrimListLogical {m : ℕ} : List (DualRailPrim m) → Matrix (QubitVec m) (QubitVec m) ℂ
  | [] => 1
  | g :: gs => evalPrimListLogical gs * evalPrimLogical g

lemma evalPrimLogical_unitary {m : ℕ} (g : DualRailPrim m) :
    evalPrimLogical g ∈ Matrix.unitaryGroup (QubitVec m) ℂ := by
  cases g <;> exact unitaryEvol_unitary _ _

lemma evalPrimListLogical_append {m : ℕ} (L₁ L₂ : List (DualRailPrim m)) :
    evalPrimListLogical (L₁ ++ L₂) = evalPrimListLogical L₂ * evalPrimListLogical L₁ := by
  induction L₁ with
  | nil => simp [evalPrimListLogical]
  | cons g gs ih => simp [evalPrimListLogical, ih, Matrix.mul_assoc]

lemma evalPrimListLogical_unitary {m : ℕ} (L : List (DualRailPrim m)) :
    evalPrimListLogical L ∈ Matrix.unitaryGroup (QubitVec m) ℂ := by
  induction L with
  | nil => exact Submonoid.one_mem _
  | cons g gs ih => exact Submonoid.mul_mem _ ih (evalPrimLogical_unitary g)

/-- Negate the angle of a primitive gate (producing its exact adjoint). -/
def invertPrim {m : ℕ} : DualRailPrim m → DualRailPrim m
  | .primSingle r θ => .primSingle r (-θ)
  | .primDouble r s hrs θ => .primDouble r s hrs (-θ)

/-- Exact inverse of a primitive gate list (reverse and negate every angle). -/
def invertPrimList {m : ℕ} (L : List (DualRailPrim m)) : List (DualRailPrim m) :=
  (L.map invertPrim).reverse

lemma invertPrimList_length {m : ℕ} (L : List (DualRailPrim m)) :
    (invertPrimList L).length = L.length := by
  simp [invertPrimList]

lemma evalPrimLogical_invert {m : ℕ} (g : DualRailPrim m) :
    evalPrimLogical (invertPrim g) = (evalPrimLogical g)ᴴ := by
  cases g <;> exact (unitaryEvol_conjTranspose _ _).symm

lemma evalPrimListLogical_invert {m : ℕ} (L : List (DualRailPrim m)) :
    evalPrimListLogical (invertPrimList L) = (evalPrimListLogical L)ᴴ := by
  induction L with
  | nil => simp [invertPrimList, evalPrimListLogical]
  | cons g gs ih =>
      simp only [invertPrimList, List.map_cons, List.reverse_cons]
      rw [evalPrimListLogical_append]
      change (1 * evalPrimLogical (invertPrim g)) * evalPrimListLogical (invertPrimList gs) =
        (evalPrimListLogical gs * evalPrimLogical g)ᴴ
      rw [Matrix.one_mul, evalPrimLogical_invert, ih, Matrix.conjTranspose_mul]

/-- Ordered double-excitation primitive accepting any distinct `r ≠ s : Fin m`. -/
def primDoubleOrd {m : ℕ} (r s : Fin m) (hrs : r ≠ s) (θ : ℝ) : DualRailPrim m :=
  if h : r < s then .primDouble r s h θ
  else .primDouble s r (lt_of_le_of_ne (not_lt.mp h) hrs.symm) θ

private lemma twoQubitPauli_symm {m : ℕ} (r s : Fin m) (hrs : r ≠ s) (p q : Pauli1) :
    twoQubitPauli s q r p = twoQubitPauli r p s q := by
  funext k
  by_cases hkr : k = r
  · subst hkr; simp [twoQubitPauli, hrs]
  · by_cases hks : k = s
    · subst hks; simp [twoQubitPauli, hkr]
    · simp [twoQubitPauli, hkr, hks]

lemma evalPrimLogical_primDoubleOrd {m : ℕ} (r s : Fin m) (hrs : r ≠ s) (θ : ℝ) :
    evalPrimLogical (primDoubleOrd r s hrs θ) =
      unitaryEvol ((1 / 2 : ℝ) •
        (pauliHerm (twoQubitPauli r .Y s .X) + pauliHerm (twoQubitPauli r .X s .Y))) θ := by
  unfold primDoubleOrd
  split_ifs with h
  · rfl
  · dsimp only [evalPrimLogical]
    congr 1
    rw [twoQubitPauli_symm r s hrs .X .Y, twoQubitPauli_symm r s hrs .Y .X, add_comm]

/-- Single-qubit `Y` rotation `e^{-i θ Y_r}` (1 primitive gate). -/
def primRY {m : ℕ} (r : Fin m) (θ : ℝ) : List (DualRailPrim m) :=
  [.primSingle r θ]

lemma evalPrimListLogical_primRY {m : ℕ} (r : Fin m) (θ : ℝ) :
    evalPrimListLogical (primRY r θ) = unitaryEvol (pauliHerm (singleQubitPauli r .Y)) θ := by
  simp [primRY, evalPrimListLogical, evalPrimLogical]

/-- Two-qubit `Y_r X_s` rotation `e^{-i θ Y_r X_s}` (`app_interior.tex:47`, 4 primitive gates). -/
def primRYX {m : ℕ} (r s : Fin m) (hrs : r ≠ s) (θ : ℝ) : List (DualRailPrim m) :=
  [.primSingle s (-(Real.pi / 2)), primDoubleOrd r s hrs (-θ),
   .primSingle s (Real.pi / 2), primDoubleOrd r s hrs θ]

lemma evalPrimListLogical_primRYX {m : ℕ} (r s : Fin m) (hrs : r ≠ s) (θ : ℝ) :
    evalPrimListLogical (primRYX r s hrs θ) =
      unitaryEvol (pauliHerm (twoQubitPauli r .Y s .X)) θ := by
  have hgate := (dual_rail_excitation_gates m).2.2.1 r s hrs θ
  have hS := (dual_rail_excitation_gates m).1 s
  have hD := (dual_rail_excitation_gates m).2.1 r s hrs
  let HbigS : HermitianMat (QubitVec (2 * m)) ℂ :=
    ⟨Complex.I • dualRailSingleS m s, by
      rw [← excGen_single_diag s]; exact (excHerm (.single s s)).H⟩
  let HbigD : HermitianMat (QubitVec (2 * m)) ℂ :=
    ⟨Complex.I • dualRailDoubleD m r s, by
      unfold dualRailDoubleD
      change (Complex.I • (dualRailPairT m r * dualRailPairT m s -
        (dualRailPairT m r * dualRailPairT m s)ᴴ))ᴴ = _
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul, smul_sub]
      abel⟩
  let Hs : HermitianMat (QubitVec m) ℂ := pauliHerm (singleQubitPauli s .Y)
  let Hd : HermitianMat (QubitVec m) ℂ :=
    (1 / 2 : ℝ) • (pauliHerm (twoQubitPauli r .Y s .X) + pauliHerm (twoQubitPauli r .X s .Y))
  have hS_int : HbigS.mat * dualRailIsometry m = dualRailIsometry m * Hs.mat := by
    change (Complex.I • dualRailSingleS m s) * dualRailIsometry m = _
    rw [Matrix.smul_mul, hS, Matrix.mul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
      one_smul]; rfl
  have hD_int : HbigD.mat * dualRailIsometry m = dualRailIsometry m * Hd.mat := by
    change (Complex.I • dualRailDoubleD m r s) * dualRailIsometry m = _
    rw [Matrix.smul_mul, hD, Matrix.mul_smul, smul_smul, ← Matrix.mul_smul]
    congr 1; ext x y
    simp only [Hd, HermitianMat.mat_smul, HermitianMat.mat_add, pauliHerm_mat,
      Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-(1 / 2 : ℂ) * (pauliMat (twoQubitPauli r .Y s .X) x y +
      pauliMat (twoQubitPauli r .X s .Y) x y)) * hI2
  have hprod_int : (unitaryEvol HbigD θ * unitaryEvol HbigS (Real.pi / 2) *
        unitaryEvol HbigD (-θ) * (unitaryEvol HbigS (Real.pi / 2))ᴴ) * dualRailIsometry m =
      dualRailIsometry m * evalPrimListLogical (primRYX r s hrs θ) := by
    have h1 := unitaryEvol_intertwine HbigD Hd (dualRailIsometry m) hD_int θ
    have h2 := unitaryEvol_intertwine HbigS Hs (dualRailIsometry m) hS_int (Real.pi / 2)
    have h3 := unitaryEvol_intertwine HbigD Hd (dualRailIsometry m) hD_int (-θ)
    have h4 : (unitaryEvol HbigS (Real.pi / 2))ᴴ * dualRailIsometry m =
        dualRailIsometry m * unitaryEvol Hs (-(Real.pi / 2)) := by
      rw [unitaryEvol_conjTranspose]
      exact unitaryEvol_intertwine HbigS Hs (dualRailIsometry m) hS_int (-(Real.pi / 2))
    have hlist : evalPrimListLogical (primRYX r s hrs θ) =
        unitaryEvol Hd θ * unitaryEvol Hs (Real.pi / 2) *
          unitaryEvol Hd (-θ) * unitaryEvol Hs (-(Real.pi / 2)) := by
      dsimp only [primRYX, evalPrimListLogical]
      rw [evalPrimLogical_primDoubleOrd, evalPrimLogical_primDoubleOrd]
      simp only [evalPrimLogical, Matrix.one_mul, Hs, Hd, Matrix.mul_assoc]
    rw [hlist]
    calc (unitaryEvol HbigD θ * unitaryEvol HbigS (Real.pi / 2) *
            unitaryEvol HbigD (-θ) * (unitaryEvol HbigS (Real.pi / 2))ᴴ) * dualRailIsometry m
        = unitaryEvol HbigD θ * (unitaryEvol HbigS (Real.pi / 2) *
            (unitaryEvol HbigD (-θ) * ((unitaryEvol HbigS (Real.pi / 2))ᴴ * dualRailIsometry m))) := by
          simp only [Matrix.mul_assoc]
      _ = dualRailIsometry m * (unitaryEvol Hd θ * unitaryEvol Hs (Real.pi / 2) *
            unitaryEvol Hd (-θ) * unitaryEvol Hs (-(Real.pi / 2))) := by
          rw [h4, ← Matrix.mul_assoc (unitaryEvol HbigD (-θ)), h3, Matrix.mul_assoc,
            ← Matrix.mul_assoc (unitaryEvol HbigS _), h2, Matrix.mul_assoc,
            ← Matrix.mul_assoc (unitaryEvol HbigD θ), h1]
          simp only [Matrix.mul_assoc]
  have heq : dualRailIsometry m * evalPrimListLogical (primRYX r s hrs θ) =
      dualRailIsometry m * unitaryEvol (pauliHerm (twoQubitPauli r .Y s .X)) θ := by
    rw [← hprod_int]
    exact hgate
  have hmul := congrArg ((dualRailIsometry m)ᴴ * ·) heq
  simpa only [← Matrix.mul_assoc, dualRailIsometry_isometry m, Matrix.one_mul] using hmul

/-- Two-qubit `Y_r Z_s` rotation `e^{-i θ Y_r Z_s}` (`app_interior.tex:48`, 6 primitive gates). -/
def primRYZ {m : ℕ} (r s : Fin m) (hrs : r ≠ s) (θ : ℝ) : List (DualRailPrim m) :=
  [.primSingle s (Real.pi / 4)] ++ primRYX r s hrs θ ++ [.primSingle s (-(Real.pi / 4))]

lemma evalPrimListLogical_primRYZ {m : ℕ} (r s : Fin m) (hrs : r ≠ s) (θ : ℝ) :
    evalPrimListLogical (primRYZ r s hrs θ) =
      unitaryEvol (pauliHerm (twoQubitPauli r .Y s .Z)) θ := by
  unfold primRYZ
  rw [evalPrimListLogical_append, evalPrimListLogical_append, evalPrimListLogical_primRYX]
  simp only [evalPrimListLogical, evalPrimLogical, Matrix.one_mul]
  let U := unitaryEvol (pauliHerm (singleQubitPauli s .Y)) (-(Real.pi / 4))
  have hU_u : U ∈ Matrix.unitaryGroup (QubitVec m) ℂ := unitaryEvol_unitary _ _
  have hUdag : unitaryEvol (pauliHerm (singleQubitPauli s .Y)) (Real.pi / 4) = Uᴴ := by
    dsimp only [U]; rw [unitaryEvol_conjTranspose, neg_neg]
  have hUdag_u : Uᴴ ∈ Matrix.unitaryGroup (QubitVec m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have h := (Matrix.mem_unitaryGroup_iff').mp hU_u
    rwa [Matrix.star_eq_conjTranspose] at h
  rw [hUdag, ← Matrix.mul_assoc]
  have hc := unitaryEvol_conj Uᴴ hUdag_u (pauliHerm (twoQubitPauli r .Y s .X)) θ
  simp only [Matrix.conjTranspose_conjTranspose] at hc
  change U * unitaryEvol (pauliHerm (twoQubitPauli r .Y s .X)) θ * Uᴴ = _
  rw [hc]
  congr 1
  apply HermitianMat.ext_iff.mpr
  rw [unitaryConjHerm_mat]
  exact (dual_rail_excitation_gates m).2.2.2.1 r s hrs

/-- Three-qubit Pauli string `Y_r Z_s Z_a`. -/
def threeQubitYZZ {m : ℕ} (r s a : Fin m) : PauliString m :=
  fun k => if k = r then .Y else if k = s then .Z else if k = a then .Z else .I

/-- Three-qubit `Y_r Z_s Z_a` rotation `e^{-i θ Y_r Z_s Z_a}` (`app_interior.tex:49–50`,
    16 primitive gates). -/
def primRYZZ {m : ℕ} (r s a : Fin m) (hrs : r ≠ s) (_hra : r ≠ a) (hsa : s ≠ a) (θ : ℝ) :
    List (DualRailPrim m) :=
  primRYZ s a hsa (-(Real.pi / 4)) ++ primRYX r s hrs (-θ) ++ primRYZ s a hsa (Real.pi / 4)

lemma evalPrimListLogical_primRYZZ {m : ℕ} (r s a : Fin m)
    (hrs : r ≠ s) (hra : r ≠ a) (hsa : s ≠ a) (θ : ℝ) :
    evalPrimListLogical (primRYZZ r s a hrs hra hsa θ) =
      unitaryEvol (pauliHerm (threeQubitYZZ r s a)) θ := by
  unfold primRYZZ
  rw [evalPrimListLogical_append, evalPrimListLogical_append, evalPrimListLogical_primRYZ,
    evalPrimListLogical_primRYZ, evalPrimListLogical_primRYX]
  let U := unitaryEvol (pauliHerm (twoQubitPauli s .Y a .Z)) (Real.pi / 4)
  have hU_u : U ∈ Matrix.unitaryGroup (QubitVec m) ℂ := unitaryEvol_unitary _ _
  have hUdag : unitaryEvol (pauliHerm (twoQubitPauli s .Y a .Z)) (-(Real.pi / 4)) = Uᴴ := by
    dsimp only [U]; rw [unitaryEvol_conjTranspose]
  have hUdag_u : Uᴴ ∈ Matrix.unitaryGroup (QubitVec m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have h := (Matrix.mem_unitaryGroup_iff').mp hU_u
    rwa [Matrix.star_eq_conjTranspose] at h
  rw [hUdag, ← Matrix.mul_assoc]
  have hc := unitaryEvol_conj Uᴴ hUdag_u (pauliHerm (twoQubitPauli r .Y s .X)) (-θ)
  simp only [Matrix.conjTranspose_conjTranspose] at hc
  change U * unitaryEvol (pauliHerm (twoQubitPauli r .Y s .X)) (-θ) * Uᴴ = _
  rw [hc]
  have hneg : unitaryConjHerm U (pauliHerm (twoQubitPauli r .Y s .X)) =
      -pauliHerm (threeQubitYZZ r s a) := by
    apply HermitianMat.ext_iff.mpr
    rw [unitaryConjHerm_mat, HermitianMat.mat_neg]
    exact (dual_rail_excitation_gates m).2.2.2.2 r s a hrs hra hsa
  rw [hneg]
  unfold unitaryEvol
  congr 1
  ext x y
  simp [HermitianMat.mat_neg]

/-- Auxiliary: diagonal entry of a single-qubit `Z` Pauli string. -/
private lemma pauliMat_singleZ_apply {m : ℕ} (c : Fin m) (x y : QubitVec m) :
    pauliMat (singleQubitPauli c .Z) x y =
      if x = y then (if y c = 0 then (1 : ℂ) else -1) else 0 := by
  rw [pauliMat_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
    have hrest : (∏ i ∈ Finset.univ.erase c, pauli1Mat (singleQubitPauli c .Z i) (x i) (x i)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hic : i ≠ c := (Finset.mem_erase.mp hi).1
      simp [singleQubitPauli, hic, pauli1Mat]
    rw [hrest, mul_one]
    simp only [singleQubitPauli, ↓reduceIte, pauli1Mat, Qubit.Z]
    rcases qubit_zero_or_one (x c) with hxc | hxc <;> simp [hxc]
  · rw [ite_eq_right hxy]
    have hex : ∃ i : Fin m, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases hic : i = c
    · subst hic
      simp only [singleQubitPauli, ↓reduceIte, pauli1Mat, Qubit.Z]
      rcases qubit_zero_or_one (x i) with hxi | hxi <;>
        rcases qubit_zero_or_one (y i) with hyi | hyi <;> simp_all
    · simp [singleQubitPauli, hic, pauli1Mat, hi]

/-- Auxiliary: product of commuting Pauli rotations `e^{-i t P} e^{+i t Q}`
    where `P * Q = Z_c` acts as `I` on `y c = 0` and `e^{-i (2t) P}` on `y c = 1`. -/
private lemma pauli_ctrl_pair_mul {m : ℕ} (P Q : PauliString m) (c : Fin m)
    (hPQ : pauliMat P * pauliMat Q = pauliMat (singleQubitPauli c .Z)) (t : ℝ) :
    ∀ x y : QubitVec m,
      (unitaryEvol (pauliHerm P) t * unitaryEvol (pauliHerm Q) (-t)) x y =
        if y c = 0 then (if x = y then 1 else 0)
        else unitaryEvol (pauliHerm P) (2 * t) x y := by
  have hZ : pauliMat Q = pauliMat P * pauliMat (singleQubitPauli c .Z) := by
    rw [← hPQ, ← Matrix.mul_assoc, pauliMat_sq_one, Matrix.one_mul]
  intro x y
  rw [unitaryEvol_pauli P t, unitaryEvol_pauli Q (-t), unitaryEvol_pauli P (2 * t),
    Real.cos_neg, Real.sin_neg]
  have hprod :
      ((Real.cos t : ℂ) • (1 : Matrix (QubitVec m) (QubitVec m) ℂ) -
          (Complex.I * (Real.sin t : ℂ)) • pauliMat P) *
      ((Real.cos t : ℂ) • (1 : Matrix (QubitVec m) (QubitVec m) ℂ) -
          (Complex.I * ((-Real.sin t : ℝ) : ℂ)) • pauliMat Q) =
      ((Real.cos t : ℂ) ^ 2) • (1 : Matrix (QubitVec m) (QubitVec m) ℂ) +
        ((Real.sin t : ℂ) ^ 2) • pauliMat (singleQubitPauli c .Z) -
        (Complex.I * (Real.sin t : ℂ) * (Real.cos t : ℂ)) •
          (pauliMat P - pauliMat P * pauliMat (singleQubitPauli c .Z)) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one, hPQ]
    rw [hZ]
    ext u v
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.ofReal_neg,
      smul_eq_mul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-((Real.sin t : ℂ) * (Real.sin t : ℂ) *
      pauliMat (singleQubitPauli c .Z) u v)) * hI2
  rw [hprod]
  have hPZ_xy : (pauliMat P * pauliMat (singleQubitPauli c .Z)) x y =
      pauliMat P x y * (if y c = 0 then (1 : ℂ) else -1) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · rw [pauliMat_singleZ_apply, ite_eq_left rfl]
    · intro z _ hz; rw [pauliMat_singleZ_apply, ite_eq_right hz, mul_zero]
    · simp
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    pauliMat_singleZ_apply, hPZ_xy, smul_eq_mul]
  by_cases hy : y c = 0
  · simp only [hy, ↓reduceIte, mul_one, sub_self, mul_zero, sub_zero]
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte, mul_one]
      norm_cast
      exact Real.cos_sq_add_sin_sq t
    · simp [hxy]
  · simp only [hy, ↓reduceIte, mul_neg, mul_one, sub_neg_eq_add]
    have hcos : (Real.cos (2 * t) : ℂ) = (Real.cos t : ℂ) ^ 2 - (Real.sin t : ℂ) ^ 2 := by
      norm_cast; exact Real.cos_two_mul' t
    have hsin : (Real.sin (2 * t) : ℂ) = 2 * (Real.sin t : ℂ) * (Real.cos t : ℂ) := by
      norm_cast; exact Real.sin_two_mul t
    rw [hcos, hsin]
    by_cases hxy : x = y <;> simp [hxy] <;> ring

/-- 1-controlled `Y`-rotation `cR_Y(c, r, θ)` (`app_interior.tex:51–52`, 7 primitive gates). -/
def primCRY {m : ℕ} (c r : Fin m) (hcr : c ≠ r) (θ : ℝ) : List (DualRailPrim m) :=
  primRYZ r c hcr.symm (-(θ / 2)) ++ primRY r (θ / 2)

lemma evalPrimListLogical_primCRY {m : ℕ} (c r : Fin m) (hcr : c ≠ r) (θ : ℝ) (x y : QubitVec m) :
    evalPrimListLogical (primCRY c r hcr θ) x y =
      if y c = 0 then (if x = y then 1 else 0)
      else unitaryEvol (pauliHerm (singleQubitPauli r .Y)) θ x y := by
  unfold primCRY
  rw [evalPrimListLogical_append, evalPrimListLogical_primRY, evalPrimListLogical_primRYZ]
  have hPQ : pauliMat (singleQubitPauli r .Y) * pauliMat (twoQubitPauli r .Y c .Z) =
      pauliMat (singleQubitPauli c .Z) := by
    ext u v
    rw [pauliMat_mul_apply, pauliMat_apply]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hkr : k = r
    · subst hkr
      simp only [singleQubitPauli, twoQubitPauli, hcr.symm, ↓reduceIte]
      rw [pauli1Mat_sq_one .Y]; rfl
    · by_cases hkc : k = c
      · subst hkc; simp [singleQubitPauli, twoQubitPauli, hkr, pauli1Mat]
      · simp [singleQubitPauli, twoQubitPauli, hkr, hkc, pauli1Mat]
  have h := pauli_ctrl_pair_mul (singleQubitPauli r .Y) (twoQubitPauli r .Y c .Z) c hPQ
    (θ / 2) x y
  simpa only [show 2 * (θ / 2) = θ by ring] using h

/-- 2-controlled `Y`-rotation `ccR_Y(c₁, c₂, r, θ)` (`app_interior.tex:51–52`, 29 primitive gates). -/
def primCCRY {m : ℕ} (c₁ c₂ r : Fin m) (h12 : c₁ ≠ c₂) (h1r : c₁ ≠ r) (h2r : c₂ ≠ r) (θ : ℝ) :
    List (DualRailPrim m) :=
  primRYZZ r c₁ c₂ h1r.symm h2r.symm h12 (θ / 4) ++
    primRYZ r c₂ h2r.symm (-(θ / 4)) ++
    primCRY c₁ r h1r (θ / 2)

lemma evalPrimListLogical_primCCRY {m : ℕ} (c₁ c₂ r : Fin m)
    (h12 : c₁ ≠ c₂) (h1r : c₁ ≠ r) (h2r : c₂ ≠ r) (θ : ℝ) (x y : QubitVec m) :
    evalPrimListLogical (primCCRY c₁ c₂ r h12 h1r h2r θ) x y =
      if y c₁ = 1 ∧ y c₂ = 1 then unitaryEvol (pauliHerm (singleQubitPauli r .Y)) θ x y
      else if x = y then 1 else 0 := by
  unfold primCCRY
  rw [evalPrimListLogical_append, evalPrimListLogical_append, evalPrimListLogical_primRYZ,
    evalPrimListLogical_primRYZZ]
  have hPQ : pauliMat (twoQubitPauli r .Y c₂ .Z) * pauliMat (threeQubitYZZ r c₁ c₂) =
      pauliMat (singleQubitPauli c₁ .Z) := by
    ext u v
    rw [pauliMat_mul_apply, pauliMat_apply]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hkr : k = r
    · subst hkr
      simp only [twoQubitPauli, threeQubitYZZ, singleQubitPauli, h1r.symm, ↓reduceIte]
      rw [pauli1Mat_sq_one .Y]; rfl
    · by_cases hk1 : k = c₁
      · subst hk1
        simp only [twoQubitPauli, threeQubitYZZ, singleQubitPauli, h1r, h12, ↓reduceIte]
        simp [pauli1Mat]
      · by_cases hk2 : k = c₂
        · subst hk2
          simp only [twoQubitPauli, threeQubitYZZ, singleQubitPauli, h2r, h12.symm, ↓reduceIte]
          rw [pauli1Mat_sq_one .Z]; rfl
        · simp [twoQubitPauli, threeQubitYZZ, singleQubitPauli, hkr, hk1, hk2, pauli1Mat]
  have hfac2 : ∀ u v : QubitVec m,
      (unitaryEvol (pauliHerm (twoQubitPauli r .Y c₂ .Z)) (-(θ / 4)) *
        unitaryEvol (pauliHerm (threeQubitYZZ r c₁ c₂)) (θ / 4)) u v =
      if v c₁ = 0 then (if u = v then 1 else 0)
      else unitaryEvol (pauliHerm (twoQubitPauli r .Y c₂ .Z)) (-(θ / 2)) u v := by
    intro u v
    have h := pauli_ctrl_pair_mul (twoQubitPauli r .Y c₂ .Z) (threeQubitYZZ r c₁ c₂) c₁
      hPQ (-(θ / 4)) u v
    simpa only [neg_neg, show 2 * (-(θ / 4)) = -(θ / 2) by ring] using h
  rw [Matrix.mul_apply]
  rcases qubit_zero_or_one (y c₁) with hy1 | hy1
  · have hzero : ¬ (y c₁ = 1 ∧ y c₂ = 1) := by simp [hy1]
    rw [ite_eq_right hzero]
    rw [Finset.sum_eq_single y]
    · rw [hfac2, ite_eq_left hy1, ite_eq_left rfl, mul_one, evalPrimListLogical_primCRY,
        ite_eq_left hy1]
    · intro z _ hz; rw [hfac2, ite_eq_left hy1, ite_eq_right hz, mul_zero]
    · simp
  · have hzc1 : ∀ z : QubitVec m,
        unitaryEvol (pauliHerm (twoQubitPauli r .Y c₂ .Z)) (-(θ / 2)) z y ≠ 0 → z c₁ = y c₁ := by
      intro z hne
      by_contra hzc
      apply hne
      rw [unitaryEvol_pauli]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hzy : z ≠ y := fun h => hzc (by rw [h])
      have hp0 : pauliMat (twoQubitPauli r .Y c₂ .Z) z y = 0 := by
        rw [pauliMat_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ c₁) ?_
        simp [twoQubitPauli, h1r, h12, pauli1Mat, hzc]
      rw [ite_eq_right hzy, hp0]
      simp
    have hterm : ∀ z : QubitVec m,
        evalPrimListLogical (primCRY c₁ r h1r (θ / 2)) x z *
          (unitaryEvol (pauliHerm (twoQubitPauli r .Y c₂ .Z)) (-(θ / 4)) *
            unitaryEvol (pauliHerm (threeQubitYZZ r c₁ c₂)) (θ / 4)) z y =
        unitaryEvol (pauliHerm (singleQubitPauli r .Y)) (θ / 2) x z *
          unitaryEvol (pauliHerm (twoQubitPauli r .Y c₂ .Z)) (-(θ / 2)) z y := by
      intro z
      rw [hfac2 z y, ite_eq_right (by simp [hy1])]
      by_cases h0 : unitaryEvol (pauliHerm (twoQubitPauli r .Y c₂ .Z)) (-(θ / 2)) z y = 0
      · simp [h0]
      · have hz1 : z c₁ = 1 := (hzc1 z h0).trans hy1
        rw [evalPrimListLogical_primCRY, ite_eq_right (by simp [hz1])]
    simp_rw [hterm]
    change (unitaryEvol (pauliHerm (singleQubitPauli r .Y)) (θ / 2) *
      unitaryEvol (pauliHerm (twoQubitPauli r .Y c₂ .Z)) (-(θ / 2))) x y = _
    have hcry := evalPrimListLogical_primCRY c₂ r h2r θ x y
    unfold primCRY at hcry
    rw [evalPrimListLogical_append, evalPrimListLogical_primRY, evalPrimListLogical_primRYZ] at hcry
    rw [hcry]
    rcases qubit_zero_or_one (y c₂) with hy2 | hy2
    · simp [hy1, hy2]
    · simp [hy1, hy2]

/-- Auxiliary: `e^{-i π Y_r} = -I`. -/
private lemma unitaryEvol_singleY_pi {m : ℕ} (r : Fin m) :
    unitaryEvol (pauliHerm (singleQubitPauli r .Y)) Real.pi = -1 := by
  rw [unitaryEvol_pauli, Real.cos_pi, Real.sin_pi]
  simp

/-- Auxiliary: `e^{-i (π/2) Y_r} x y` = flip bit `r` with sign `+1` on `y r = 0` and `-1` on `y r = 1`. -/
private lemma unitaryEvol_singleY_pi_div_two {m : ℕ} (r : Fin m) (x y : QubitVec m) :
    unitaryEvol (pauliHerm (singleQubitPauli r .Y)) (Real.pi / 2) x y =
      if x = Function.update y r (1 - y r) then (if y r = 0 then (1 : ℂ) else -1) else 0 := by
  rw [unitaryEvol_pauli, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_smul, zero_sub, mul_one,
    Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, pauliMat_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
  have hother : (∏ k ∈ Finset.univ.erase r, pauli1Mat (singleQubitPauli r .Y k) (x k) (y k)) =
      if ∀ k : Fin m, k ≠ r → x k = y k then 1 else 0 := by
    by_cases ho : ∀ k : Fin m, k ≠ r → x k = y k
    · rw [ite_eq_left ho]
      refine Finset.prod_eq_one fun k hk => ?_
      have hkr : k ≠ r := (Finset.mem_erase.mp hk).1
      rw [ho k hkr]; simp [singleQubitPauli, hkr, pauli1Mat]
    · rw [ite_eq_right ho]
      push Not at ho; rcases ho with ⟨k, hkr, hne⟩
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ k⟩) ?_
      simp [singleQubitPauli, hkr, pauli1Mat, hne]
  rw [hother]
  have hiff : x = Function.update y r (1 - y r) ↔
      ((∀ k : Fin m, k ≠ r → x k = y k) ∧ x r = 1 - y r) := by
    constructor
    · rintro rfl; exact ⟨fun k hk => by simp [Function.update, hk], by simp⟩
    · rintro ⟨ho, hr⟩; funext k; by_cases hk : k = r
      · subst hk; simp [hr]
      · simp [Function.update, hk, ho k hk]
  by_cases ho : ∀ k : Fin m, k ≠ r → x k = y k
  · rw [ite_eq_left ho, mul_one]
    simp only [singleQubitPauli, ↓reduceIte, pauli1Mat, Qubit.Y]
    have hxr : x = Function.update y r (1 - y r) ↔ x r = 1 - y r := by
      rw [hiff]; exact ⟨fun h => h.2, fun h => ⟨ho, h⟩⟩
    rw [if_congr hxr rfl rfl]
    rcases qubit_zero_or_one (x r) with hxr' | hxr' <;>
      rcases qubit_zero_or_one (y r) with hyr' | hyr' <;> simp [hxr', hyr']
  · have hne : x ≠ Function.update y r (1 - y r) := fun h => ho (hiff.mp h).1
    simp [ho, hne]

/-- Auxiliary: `e^{-i (-π/2) Y_r} x y` = flip bit `r` with sign `-1` on `y r = 0` and `+1` on `y r = 1`. -/
private lemma unitaryEvol_singleY_neg_pi_div_two {m : ℕ} (r : Fin m) (x y : QubitVec m) :
    unitaryEvol (pauliHerm (singleQubitPauli r .Y)) (-(Real.pi / 2)) x y =
      if x = Function.update y r (1 - y r) then (if y r = 0 then (-1 : ℂ) else 1) else 0 := by
  have h := unitaryEvol_singleY_pi_div_two r y x
  have hadj : unitaryEvol (pauliHerm (singleQubitPauli r .Y)) (-(Real.pi / 2)) x y =
      star (unitaryEvol (pauliHerm (singleQubitPauli r .Y)) (Real.pi / 2) y x) := by
    rw [← unitaryEvol_conjTranspose]; rfl
  rw [hadj, h]
  have hinv : ∀ b : Qubit, (1 : Qubit) - (1 - b) = b := by decide
  have hiff : y = Function.update x r (1 - x r) ↔ x = Function.update y r (1 - y r) := by
    constructor
    · rintro rfl; funext k; by_cases hk : k = r
      · subst hk; simp [hinv]
      · simp [Function.update, hk]
    · rintro rfl; funext k; by_cases hk : k = r
      · subst hk; simp [hinv]
      · simp [Function.update, hk]
  by_cases hxy : x = Function.update y r (1 - y r)
  · rw [ite_eq_left (hiff.mpr hxy), ite_eq_left hxy]
    have hx : x r = 1 - y r := by rw [hxy]; simp
    rcases qubit_zero_or_one (y r) with hyr | hyr <;> simp [hx, hyr]
  · rw [ite_eq_right (fun h' => hxy (hiff.mp h')), ite_eq_right hxy, star_zero]

/-- Exact `Z_c` gate via 1-controlled `-I = e^{-iπY}` on an unmodified spare pair (7 gates). -/
def primZ {m : ℕ} (c spare : Fin m) (hcs : c ≠ spare) : List (DualRailPrim m) :=
  primCRY c spare hcs Real.pi

lemma evalPrimListLogical_primZ {m : ℕ} (c spare : Fin m) (hcs : c ≠ spare) (x y : QubitVec m) :
    evalPrimListLogical (primZ c spare hcs) x y =
      if x = y then (if y c = 1 then (-1 : ℂ) else 1) else 0 := by
  unfold primZ
  rw [evalPrimListLogical_primCRY, unitaryEvol_singleY_pi]
  rcases qubit_zero_or_one (y c) with hyc | hyc <;> by_cases hxy : x = y <;>
    simp [hyc, hxy]

/-- Exact `CZ(c₁, c₂)` gate via 2-controlled `-I = e^{-iπY}` on an unmodified spare pair (29 gates). -/
def primCZ {m : ℕ} (c₁ c₂ spare : Fin m) (h12 : c₁ ≠ c₂) (h1s : c₁ ≠ spare) (h2s : c₂ ≠ spare) :
    List (DualRailPrim m) :=
  primCCRY c₁ c₂ spare h12 h1s h2s Real.pi

lemma evalPrimListLogical_primCZ {m : ℕ} (c₁ c₂ spare : Fin m)
    (h12 : c₁ ≠ c₂) (h1s : c₁ ≠ spare) (h2s : c₂ ≠ spare) (x y : QubitVec m) :
    evalPrimListLogical (primCZ c₁ c₂ spare h12 h1s h2s) x y =
      if x = y then (if y c₁ = 1 ∧ y c₂ = 1 then (-1 : ℂ) else 1) else 0 := by
  unfold primCZ
  rw [evalPrimListLogical_primCCRY, unitaryEvol_singleY_pi]
  by_cases h1 : y c₁ = 1 ∧ y c₂ = 1 <;> by_cases hxy : x = y <;> simp [h1, hxy]

/-- Exact `X_t` gate `(-i Y_t) Z_t` on an arbitrary state (8 gates). -/
def primX {m : ℕ} (t spare : Fin m) (hts : t ≠ spare) : List (DualRailPrim m) :=
  primZ t spare hts ++ primRY t (Real.pi / 2)

lemma evalPrimListLogical_primX {m : ℕ} (t spare : Fin m) (hts : t ≠ spare) (x y : QubitVec m) :
    evalPrimListLogical (primX t spare hts) x y =
      if x = Function.update y t (1 - y t) then 1 else 0 := by
  unfold primX
  rw [evalPrimListLogical_append, evalPrimListLogical_primRY, Matrix.mul_apply,
    Finset.sum_eq_single y]
  · rw [evalPrimListLogical_primZ, ite_eq_left rfl, unitaryEvol_singleY_pi_div_two]
    rcases qubit_zero_or_one (y t) with hyt | hyt <;>
      by_cases hxy : x = Function.update y t (1 - y t) <;> simp [hyt, hxy]
    split_ifs <;> simp
  · intro z _ hz; rw [evalPrimListLogical_primZ, ite_eq_right hz, mul_zero]
  · simp

/-- Exact `CNOT(c, t)` gate `c(-i Y_t) · CZ(c, t)` on an arbitrary state (36 gates). -/
def primCNOT {m : ℕ} (c t spare : Fin m) (hct : c ≠ t) (hcs : c ≠ spare) (hts : t ≠ spare) :
    List (DualRailPrim m) :=
  primCZ c t spare hct hcs hts ++ primCRY c t hct (Real.pi / 2)

lemma evalPrimListLogical_primCNOT {m : ℕ} (c t spare : Fin m)
    (hct : c ≠ t) (hcs : c ≠ spare) (hts : t ≠ spare) (x y : QubitVec m) :
    evalPrimListLogical (primCNOT c t spare hct hcs hts) x y =
      if x = (if y c = 1 then Function.update y t (1 - y t) else y) then 1 else 0 := by
  unfold primCNOT
  rw [evalPrimListLogical_append, Matrix.mul_apply, Finset.sum_eq_single y]
  · rw [evalPrimListLogical_primCZ, ite_eq_left rfl, evalPrimListLogical_primCRY,
      unitaryEvol_singleY_pi_div_two]
    rcases qubit_zero_or_one (y c) with hyc | hyc <;>
      rcases qubit_zero_or_one (y t) with hyt | hyt <;> simp [hyc, hyt]
    split_ifs <;> simp
  · intro z _ hz; rw [evalPrimListLogical_primCZ, ite_eq_right hz, mul_zero]
  · simp

/-- Exact `Toffoli(c₁, c₂, t)` using 1 clean helper pair `anc` (restored to `0`) and 1 unmodified
    spare pair `spare` (94 gates). -/
def primToffoli {m : ℕ} (c₁ c₂ t anc spare : Fin m)
    (h12 : c₁ ≠ c₂) (h1a : c₁ ≠ anc) (h2a : c₂ ≠ anc)
    (hat : anc ≠ t) (has : anc ≠ spare) (hts : t ≠ spare) :
    List (DualRailPrim m) :=
  primCCRY c₁ c₂ anc h12 h1a h2a (Real.pi / 2) ++
    primCNOT anc t spare hat has hts ++
    primCCRY c₁ c₂ anc h12 h1a h2a (-(Real.pi / 2))

lemma evalPrimListLogical_primToffoli {m : ℕ} (c₁ c₂ t anc spare : Fin m)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (h1a : c₁ ≠ anc) (h2a : c₂ ≠ anc)
    (hat : anc ≠ t) (has : anc ≠ spare) (hts : t ≠ spare)
    (x y : QubitVec m) (hy_anc : y anc = 0) :
    evalPrimListLogical (primToffoli c₁ c₂ t anc spare h12 h1a h2a hat has hts) x y =
      if x = (if y c₁ = 1 ∧ y c₂ = 1 then Function.update y t (1 - y t) else y) then 1 else 0 := by
  unfold primToffoli
  rw [evalPrimListLogical_append, evalPrimListLogical_append]
  by_cases hc : y c₁ = 1 ∧ y c₂ = 1
  · let y₁ : QubitVec m := Function.update y anc 1
    let y₂ : QubitVec m := Function.update y₁ t (1 - y t)
    have hy1_c1 : y₁ c₁ = 1 := by simp [y₁, h1a, hc.1]
    have hy1_c2 : y₁ c₂ = 1 := by simp [y₁, h2a, hc.2]
    have hy1_anc : y₁ anc = 1 := by simp [y₁]
    have hy1_t : y₁ t = y t := by simp [y₁, hat.symm]
    have hy2_c1 : y₂ c₁ = 1 := by simp [y₂, h1t, hy1_c1]
    have hy2_c2 : y₂ c₂ = 1 := by simp [y₂, h2t, hy1_c2]
    have hy2_anc : y₂ anc = 1 := by simp [y₂, hat, hy1_anc]
    have hy2_flip : Function.update y₂ anc (1 - y₂ anc) = Function.update y t (1 - y t) := by
      funext k
      by_cases hka : k = anc
      · subst hka; simp [hy2_anc, hat, hy_anc]
      · by_cases hkt : k = t
        · subst hkt; simp [y₂, hka]
        · simp [y₂, y₁, hka, hkt]
    have hstep1 : ∀ z : QubitVec m,
        evalPrimListLogical (primCCRY c₁ c₂ anc h12 h1a h2a (Real.pi / 2)) z y =
          if z = y₁ then 1 else 0 := fun z => by
      rw [evalPrimListLogical_primCCRY, ite_eq_left hc, unitaryEvol_singleY_pi_div_two,
        hy_anc, ite_eq_left rfl]
      have h10 : (1 : Qubit) - 0 = 1 := rfl
      rw [h10]
    have hstep2 : ∀ z : QubitVec m,
        evalPrimListLogical (primCNOT anc t spare hat has hts) z y₁ =
          if z = y₂ then 1 else 0 := fun z => by
      rw [evalPrimListLogical_primCNOT, hy1_anc, ite_eq_left rfl, hy1_t]
    have hstep3 : evalPrimListLogical (primCCRY c₁ c₂ anc h12 h1a h2a (-(Real.pi / 2))) x y₂ =
        if x = Function.update y t (1 - y t) then 1 else 0 := by
      rw [evalPrimListLogical_primCCRY, ite_eq_left ⟨hy2_c1, hy2_c2⟩,
        unitaryEvol_singleY_neg_pi_div_two, hy2_flip]
      simp [hy2_anc]
    rw [Matrix.mul_apply, Finset.sum_eq_single y₂]
    · rw [Matrix.mul_apply, Finset.sum_eq_single y₁]
      · rw [hstep1 y₁, hstep2 y₂, hstep3, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hc,
          mul_one, mul_one]
      · intro z _ hz; rw [hstep1 z, ite_eq_right hz, mul_zero]
      · simp
    · intro z _ hz
      rw [Matrix.mul_apply, Finset.sum_eq_single y₁]
      · rw [hstep2 z, ite_eq_right hz, zero_mul, mul_zero]
      · intro w _ hw; rw [hstep1 w, ite_eq_right hw, mul_zero]
      · simp
    · simp
  · rw [ite_eq_right hc]
    have hstep1 : ∀ z : QubitVec m,
        evalPrimListLogical (primCCRY c₁ c₂ anc h12 h1a h2a (Real.pi / 2)) z y =
          if z = y then 1 else 0 := fun z => by
      rw [evalPrimListLogical_primCCRY, ite_eq_right hc]
    have hstep2 : ∀ z : QubitVec m,
        evalPrimListLogical (primCNOT anc t spare hat has hts) z y =
          if z = y then 1 else 0 := fun z => by
      simp [evalPrimListLogical_primCNOT, hy_anc]
    have hstep3 : evalPrimListLogical (primCCRY c₁ c₂ anc h12 h1a h2a (-(Real.pi / 2))) x y =
        if x = y then 1 else 0 := by
      rw [evalPrimListLogical_primCCRY, ite_eq_right hc]
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · rw [hstep1 y, hstep2 y, hstep3]
        simp
      · intro z _ hz; rw [hstep1 z, ite_eq_right hz, mul_zero]
      · simp
    · intro z _ hz
      rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · rw [hstep2 z, ite_eq_right hz, zero_mul, mul_zero]
      · intro w _ hw; rw [hstep1 w, ite_eq_right hw, mul_zero]
      · simp
    · simp

/-- Exact controlled Hadamard `ctrl-H(q₀, t)` via `H = e^{-iπY/4} Z` (`app_interior.tex:61`,
    36 gates). -/
def primCtrlH {m : ℕ} (q₀ t spare : Fin m) (h0t : q₀ ≠ t) (h0s : q₀ ≠ spare) (hts : t ≠ spare) :
    List (DualRailPrim m) :=
  primCZ q₀ t spare h0t h0s hts ++ primCRY q₀ t h0t (Real.pi / 4)

lemma evalPrimListLogical_primCtrlH {m : ℕ} (q₀ t spare : Fin m)
    (h0t : q₀ ≠ t) (h0s : q₀ ≠ spare) (hts : t ≠ spare) (x y : QubitVec m) :
    evalPrimListLogical (primCtrlH q₀ t spare h0t h0s hts) x y =
      if y q₀ = 0 then (if x = y then 1 else 0)
      else if ∀ k : Fin m, k ≠ t → x k = y k then
        hadamard1Mat (x t) (y t)
      else 0 := by
  unfold primCtrlH
  rw [evalPrimListLogical_append, Matrix.mul_apply, Finset.sum_eq_single y]
  · rw [evalPrimListLogical_primCZ, ite_eq_left rfl, evalPrimListLogical_primCRY]
    rcases qubit_zero_or_one (y q₀) with h0 | h1
    · simp [h0]
    · simp only [h1, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, true_and, ↓reduceIte]
      rw [unitaryEvol_pauli, Real.cos_pi_div_four, Real.sin_pi_div_four]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, pauliMat_apply, smul_eq_mul]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
      have hother : (∏ k ∈ Finset.univ.erase t, pauli1Mat (singleQubitPauli t .Y k) (x k) (y k)) =
          if ∀ k : Fin m, k ≠ t → x k = y k then 1 else 0 := by
        by_cases ho : ∀ k : Fin m, k ≠ t → x k = y k
        · rw [ite_eq_left ho]
          refine Finset.prod_eq_one fun k hk => ?_
          have hkt : k ≠ t := (Finset.mem_erase.mp hk).1
          rw [ho k hkt]; simp [singleQubitPauli, hkt, pauli1Mat]
        · rw [ite_eq_right ho]
          push Not at ho; rcases ho with ⟨k, hkt, hne⟩
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkt, Finset.mem_univ k⟩) ?_
          simp [singleQubitPauli, hkt, pauli1Mat, hne]
      rw [hother]
      have hsqrt : ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
        norm_cast
        have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        field_simp [hpos.ne']
        exact Real.sq_sqrt (by norm_num)
      by_cases ho : ∀ k : Fin m, k ≠ t → x k = y k
      · rw [ite_eq_left ho, ite_eq_left ho, mul_one]
        have heq_iff : x = y ↔ x t = y t :=
          ⟨fun h => congrFun h t, fun ht => funext fun k => if hk : k = t then hk ▸ ht else ho k hk⟩
        rw [if_congr heq_iff rfl rfl]
        simp only [singleQubitPauli, ↓reduceIte, pauli1Mat, Qubit.Y, hadamard1Mat, Matrix.of_apply]
        rw [hsqrt]
        rcases qubit_zero_or_one (x t) with hxt | hxt <;>
          rcases qubit_zero_or_one (y t) with hyt | hyt <;>
          simp [hxt, hyt] <;> ring_nf <;> simp [Complex.I_sq]
      · have hne : x ≠ y := fun h => ho (fun k _ => congrFun h k)
        simp [ho, hne]
  · intro z _ hz; rw [evalPrimListLogical_primCZ, ite_eq_right hz, mul_zero]
  · simp

lemma primX_length {m : ℕ} (t spare : Fin m) (hts : t ≠ spare) :
    (primX t spare hts).length = 8 := by
  simp [primX, primZ, primCRY, primRYZ, primRYX, primRY]

lemma primCNOT_length {m : ℕ} (c t spare : Fin m) (hct : c ≠ t) (hcs : c ≠ spare) (hts : t ≠ spare) :
    (primCNOT c t spare hct hcs hts).length = 36 := by
  simp [primCNOT, primCZ, primCCRY, primCRY, primRYZZ, primRYZ, primRYX, primRY]

lemma primToffoli_length {m : ℕ} (c₁ c₂ t anc spare : Fin m)
    (h12 : c₁ ≠ c₂) (h1a : c₁ ≠ anc) (h2a : c₂ ≠ anc)
    (hat : anc ≠ t) (has : anc ≠ spare) (hts : t ≠ spare) :
    (primToffoli c₁ c₂ t anc spare h12 h1a h2a hat has hts).length = 94 := by
  simp [primToffoli, primCNOT, primCZ, primCCRY, primCRY, primRYZZ, primRYZ, primRYX, primRY]

lemma primCtrlH_length {m : ℕ} (q₀ t spare : Fin m) (h0t : q₀ ≠ t) (h0s : q₀ ≠ spare) (hts : t ≠ spare) :
    (primCtrlH q₀ t spare h0t h0s hts).length = 36 := by
  simp [primCtrlH, primCZ, primCCRY, primCRY, primRYZZ, primRYZ, primRYX, primRY]

lemma primCZ_length {m : ℕ} (c₁ c₂ spare : Fin m) (h12 : c₁ ≠ c₂) (h1s : c₁ ≠ spare) (h2s : c₂ ≠ spare) :
    (primCZ c₁ c₂ spare h12 h1s h2s).length = 29 := by
  simp [primCZ, primCCRY, primCRY, primRYZZ, primRYZ, primRYX, primRY]

end DualRailCompilation

/-! ## Section 3: Compiling Controlled Real Involutions into Dual-Rail Primitives -/

section CtrlInvolutionCompile

/-- Number of logical pairs before repetition elimination:
    1 outer control (`0`) + `hornerQubits l k` Horner registers (`1 .. hornerQubits`) +
    1 Toffoli helper (`anc`) + 1 unmodified spare (`spare`). -/
def logicalPairs (l k : ℕ) : ℕ := hornerQubits l k + 3

def lpCtrl (l k : ℕ) : Fin (logicalPairs l k) := ⟨0, by dsimp [logicalPairs]; omega⟩
def lpHorner (l k : ℕ) (i : Fin (hornerQubits l k)) : Fin (logicalPairs l k) :=
  ⟨i.val + 1, by dsimp [logicalPairs]; omega⟩
def lpAnc (l k : ℕ) : Fin (logicalPairs l k) :=
  ⟨hornerQubits l k + 1, by dsimp [logicalPairs]; omega⟩
def lpSpare (l k : ℕ) : Fin (logicalPairs l k) :=
  ⟨hornerQubits l k + 2, by dsimp [logicalPairs]; omega⟩

def boolToQubit (b : Bool) : Qubit := if b then 1 else 0

/-- Embed outer control bit `b₀` and Horner bitstring `s` into `QubitVec (logicalPairs l k)` with
    `anc = 0` and `spare = 0`. -/
def embedLogical (l k : ℕ) (b₀ : Qubit) (s : Fin (hornerQubits l k) → Bool) :
    QubitVec (logicalPairs l k) :=
  fun r =>
    if r.val = 0 then b₀
    else if h : r.val - 1 < hornerQubits l k then boolToQubit (s ⟨r.val - 1, h⟩)
    else 0

lemma embedLogical_ctrl (l k : ℕ) (b₀ : Qubit) (s : Fin (hornerQubits l k) → Bool) :
    embedLogical l k b₀ s (lpCtrl l k) = b₀ := by
  simp [embedLogical, lpCtrl]

lemma embedLogical_horner (l k : ℕ) (b₀ : Qubit) (s : Fin (hornerQubits l k) → Bool)
    (i : Fin (hornerQubits l k)) :
    embedLogical l k b₀ s (lpHorner l k i) = boolToQubit (s i) := by
  simp [embedLogical, lpHorner]

lemma embedLogical_anc (l k : ℕ) (b₀ : Qubit) (s : Fin (hornerQubits l k) → Bool) :
    embedLogical l k b₀ s (lpAnc l k) = 0 := by
  simp [embedLogical, lpAnc]

lemma embedLogical_spare (l k : ℕ) (b₀ : Qubit) (s : Fin (hornerQubits l k) → Bool) :
    embedLogical l k b₀ s (lpSpare l k) = 0 := by
  simp [embedLogical, lpSpare]

lemma embedLogical_injective (l k : ℕ) :
    Function.Injective (fun p : Qubit × (Fin (hornerQubits l k) → Bool) =>
      embedLogical l k p.1 p.2) := by
  rintro ⟨b₁, s₁⟩ ⟨b₂, s₂⟩ h
  have hb : b₁ = b₂ := by
    have := congrFun h (lpCtrl l k)
    simpa [embedLogical_ctrl] using this
  have hs : s₁ = s₂ := by
    funext i
    have := congrFun h (lpHorner l k i)
    simp only [embedLogical_horner, boolToQubit] at this
    cases hs1 : s₁ i <;> cases hs2 : s₂ i <;> simp_all
  exact Prod.ext hb hs

/-- Compile one classical `RealGate (hornerQubits l k)` into `≤ 94` dual-rail primitives. -/
def compileClassicalGate (l k : ℕ) (g : RealGate (hornerQubits l k)) :
    List (DualRailPrim (logicalPairs l k)) :=
  match g with
  | .gateX t =>
      primX (lpHorner l k t) (lpSpare l k) (by
        intro h; have := congrArg Fin.val h; dsimp [lpHorner, lpSpare] at this; omega)
  | .gateCNOT c t hct =>
      primCNOT (lpHorner l k c) (lpHorner l k t) (lpSpare l k)
        (by intro h; apply hct; apply Fin.ext; have := congrArg Fin.val h; dsimp [lpHorner] at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp [lpHorner, lpSpare] at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp [lpHorner, lpSpare] at this; omega)
  | .gateToffoli c₁ c₂ t h1t h2t =>
      if h12 : c₁ = c₂ then
        primCNOT (lpHorner l k c₁) (lpHorner l k t) (lpSpare l k)
          (by intro h; apply h1t; apply Fin.ext; have := congrArg Fin.val h; dsimp [lpHorner] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [lpHorner, lpSpare] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [lpHorner, lpSpare] at this; omega)
      else
        primToffoli (lpHorner l k c₁) (lpHorner l k c₂) (lpHorner l k t)
          (lpAnc l k) (lpSpare l k)
          (by intro h; apply h12; apply Fin.ext; have := congrArg Fin.val h; dsimp [lpHorner] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [lpHorner, lpAnc] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [lpHorner, lpAnc] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [lpHorner, lpAnc] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [lpAnc, lpSpare] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [lpHorner, lpSpare] at this; omega)
  | .gateZ _ => []
  | .gateH _ => []

lemma compileClassicalGate_length_le (l k : ℕ) (g : RealGate (hornerQubits l k)) :
    (compileClassicalGate l k g).length ≤ 94 := by
  cases g with
  | gateX t => simp [compileClassicalGate, primX_length]
  | gateCNOT c t hct => simp [compileClassicalGate, primCNOT_length]
  | gateToffoli c₁ c₂ t h1t h2t =>
      dsimp only [compileClassicalGate]
      split_ifs
      · rw [primCNOT_length]; omega
      · rw [primToffoli_length]
  | gateZ _ => simp [compileClassicalGate]
  | gateH _ => simp [compileClassicalGate]

private lemma embedLogical_update_horner (l k : ℕ) (b₀ : Qubit)
    (s : Fin (hornerQubits l k) → Bool) (t : Fin (hornerQubits l k)) :
    Function.update (embedLogical l k b₀ s) (lpHorner l k t)
        (1 - embedLogical l k b₀ s (lpHorner l k t)) =
      embedLogical l k b₀ (Function.update s t (!s t)) := by
  funext r
  by_cases hr : r = lpHorner l k t
  · subst hr
    simp only [Function.update_self, embedLogical_horner]
    cases s t <;> decide
  · simp only [Function.update, hr, ↓reduceDIte]
    unfold embedLogical
    split_ifs with h0 h1
    · rfl
    · have hne : (⟨r.val - 1, h1⟩ : Fin (hornerQubits l k)) ≠ t := by
        intro heq; apply hr; apply Fin.ext
        have := congrArg Fin.val heq; dsimp [lpHorner] at this ⊢; omega
      simp [Function.update, hne]
    · rfl

lemma evalPrimListLogical_compileClassicalGate (l k : ℕ) (g : RealGate (hornerQubits l k))
    (hg : g.isClassical) (b₀ : Qubit) (s : Fin (hornerQubits l k) → Bool)
    (x : QubitVec (logicalPairs l k)) :
    evalPrimListLogical (compileClassicalGate l k g) x (embedLogical l k b₀ s) =
      if x = embedLogical l k b₀ (g.classicalAct s) then 1 else 0 := by
  cases g with
  | gateH _ => exact False.elim hg
  | gateZ _ => exact False.elim hg
  | gateX t =>
      dsimp only [compileClassicalGate]
      rw [evalPrimListLogical_primX, embedLogical_update_horner]
      rfl
  | gateCNOT c t hct =>
      dsimp only [compileClassicalGate]
      rw [evalPrimListLogical_primCNOT, embedLogical_horner]
      dsimp only [RealGate.classicalAct]
      by_cases hsc : s c = true
      · simp only [hsc, boolToQubit, ↓reduceIte, Bool.xor_true]
        rw [embedLogical_update_horner]
      · have hsf : s c = false := Bool.eq_false_iff.mpr hsc
        simp [hsf, boolToQubit]
  | gateToffoli c₁ c₂ t h1t h2t =>
      by_cases h12 : c₁ = c₂
      · subst h12
        simp only [compileClassicalGate, ↓reduceDIte]
        rw [evalPrimListLogical_primCNOT, embedLogical_horner]
        dsimp only [RealGate.classicalAct]
        by_cases hsc : s c₁ = true
        · simp only [hsc, boolToQubit, ↓reduceIte, Bool.and_self, Bool.xor_true]
          rw [embedLogical_update_horner]
        · have hsf : s c₁ = false := Bool.eq_false_iff.mpr hsc
          simp [hsf, boolToQubit]
      · simp only [compileClassicalGate, h12, ↓reduceDIte]
        rw [evalPrimListLogical_primToffoli (h1t := by
            intro h; apply h1t; apply Fin.ext; have := congrArg Fin.val h; simp [lpHorner] at this; exact this)
          (h2t := by
            intro h; apply h2t; apply Fin.ext; have := congrArg Fin.val h; simp [lpHorner] at this; exact this)
          (hy_anc := embedLogical_anc l k b₀ s)]
        rw [embedLogical_horner, embedLogical_horner]
        dsimp only [RealGate.classicalAct]
        by_cases hs1 : s c₁ = true <;> by_cases hs2 : s c₂ = true
        · simp only [hs1, hs2, boolToQubit, ↓reduceIte, and_self, Bool.and_self, Bool.xor_true]
          rw [embedLogical_update_horner]
        · have hf2 : s c₂ = false := Bool.eq_false_iff.mpr hs2
          simp [hs1, hf2, boolToQubit]
        · have hf1 : s c₁ = false := Bool.eq_false_iff.mpr hs1
          simp [hf1, hs2, boolToQubit]
        · have hf1 : s c₁ = false := Bool.eq_false_iff.mpr hs1
          have hf2 : s c₂ = false := Bool.eq_false_iff.mpr hs2
          simp [hf1, hf2, boolToQubit]

/-- Compile a classical `RealGate` list into dual-rail primitives. -/
def compileClassicalList (l k : ℕ) (L : List (RealGate (hornerQubits l k))) :
    List (DualRailPrim (logicalPairs l k)) :=
  L.flatMap (compileClassicalGate l k)

lemma compileClassicalList_length_le (l k : ℕ) (L : List (RealGate (hornerQubits l k))) :
    (compileClassicalList l k L).length ≤ 94 * L.length := by
  induction L with
  | nil => simp [compileClassicalList]
  | cons g gs ih =>
      simp only [compileClassicalList, List.flatMap_cons, List.length_append, List.length_cons]
      have hg := compileClassicalGate_length_le l k g
      change (compileClassicalGate l k g).length + (compileClassicalList l k gs).length ≤ _
      omega

lemma evalPrimListLogical_compileClassicalList (l k : ℕ) (L : List (RealGate (hornerQubits l k)))
    (hL : ∀ g ∈ L, g.isClassical) (b₀ : Qubit) (s : Fin (hornerQubits l k) → Bool)
    (x : QubitVec (logicalPairs l k)) :
    evalPrimListLogical (compileClassicalList l k L) x (embedLogical l k b₀ s) =
      if x = embedLogical l k b₀ (evalClassicalList L s) then 1 else 0 := by
  induction L generalizing s with
  | nil => simp [compileClassicalList, evalPrimListLogical, evalClassicalList, Matrix.one_apply]
           rfl
  | cons g gs ih =>
      simp only [compileClassicalList, List.flatMap_cons, evalClassicalList]
      rw [evalPrimListLogical_append, Matrix.mul_apply,
        Finset.sum_eq_single (embedLogical l k b₀ (g.classicalAct s))]
      · rw [evalPrimListLogical_compileClassicalGate l k g (hL g List.mem_cons_self) b₀ s,
          ite_eq_left rfl, mul_one]
        exact ih (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')) (g.classicalAct s)
      · intro z _ hz
        rw [evalPrimListLogical_compileClassicalGate l k g (hL g List.mem_cons_self) b₀ s,
          ite_eq_right hz, mul_zero]
      · simp

/-- Controlled polynomial diagonal phase `ctrl-U_c` compiled into dual-rail primitives. -/
def compileCtrlPolyDiag {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) :
    List (DualRailPrim (logicalPairs l k)) :=
  compileClassicalList l k (hornerComputeGates hl c) ++
    primCZ (lpCtrl l k) (lpHorner l k (hqPhase l k)) (lpSpare l k)
      (by intro h; have := congrArg Fin.val h; dsimp [lpCtrl, lpHorner] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [lpCtrl, lpSpare] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [lpHorner, lpSpare] at this; omega) ++
    invertPrimList (compileClassicalList l k (hornerComputeGates hl c))

lemma evalPrimListLogical_compileCtrlPolyDiag {l k : ℕ} (hl : 0 < l)
    (c : Fin (4 * k) → GaloisField 2 l) (b₀ : Qubit) (s : Fin (hornerQubits l k) → Bool)
    (x : QubitVec (logicalPairs l k)) :
    evalPrimListLogical (compileCtrlPolyDiag hl c) x (embedLogical l k b₀ s) =
      if x = embedLogical l k b₀ s then
        (if b₀ = 1 ∧ (evalClassicalList (hornerComputeGates hl c) s) (hqPhase l k) = true
         then (-1 : ℂ) else 1)
      else 0 := by
  unfold compileCtrlPolyDiag
  rw [evalPrimListLogical_append, evalPrimListLogical_append, evalPrimListLogical_invert]
  let s_mid := evalClassicalList (hornerComputeGates hl c) s
  let z_mid := embedLogical l k b₀ s_mid
  have h1 : ∀ z : QubitVec (logicalPairs l k),
      evalPrimListLogical (compileClassicalList l k (hornerComputeGates hl c)) z
        (embedLogical l k b₀ s) = if z = z_mid then 1 else 0 :=
    evalPrimListLogical_compileClassicalList l k (hornerComputeGates hl c)
      (hornerComputeGates_classical hl c) b₀ s
  have h1_adj : (evalPrimListLogical (compileClassicalList l k (hornerComputeGates hl c)))ᴴ
        x z_mid = if x = embedLogical l k b₀ s then 1 else 0 := by
    have hU : (evalPrimListLogical (compileClassicalList l k (hornerComputeGates hl c)))ᴴ *
        evalPrimListLogical (compileClassicalList l k (hornerComputeGates hl c)) = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff').mp
        (evalPrimListLogical_unitary (compileClassicalList l k (hornerComputeGates hl c)))
      rwa [Matrix.star_eq_conjTranspose] at h
    have hcol := congrFun₂ hU x (embedLogical l k b₀ s)
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single z_mid] at hcol
    · rw [h1 z_mid, ite_eq_left rfl, mul_one] at hcol
      exact hcol
    · intro z _ hz; rw [h1 z, ite_eq_right hz, mul_zero]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single z_mid]
  · rw [Matrix.mul_apply, Finset.sum_eq_single z_mid]
    · rw [h1 z_mid, ite_eq_left rfl, mul_one, evalPrimListLogical_primCZ, ite_eq_left rfl,
        h1_adj]
      simp only [z_mid, embedLogical_ctrl, embedLogical_horner]
      by_cases hx : x = embedLogical l k b₀ s
      · rw [ite_eq_left hx, ite_eq_left hx, one_mul]
        cases hsm : s_mid (hqPhase l k) <;> rcases qubit_zero_or_one b₀ with rfl | rfl <;>
          (dsimp only [s_mid] at hsm; simp [boolToQubit, hsm])
      · simp [hx]
    · intro z _ hz; rw [h1 z, ite_eq_right hz, mul_zero]
    · simp
  · intro z _ hz
    rw [Matrix.mul_apply, Finset.sum_eq_single z_mid]
    · rw [evalPrimListLogical_primCZ, ite_eq_right hz, zero_mul, mul_zero]
    · intro w _ hw; rw [h1 w, ite_eq_right hw, mul_zero]
    · simp
  · simp

/-- Controlled Hadamard layer `ctrl-H^{⊗ l}` on the `l` data registers. -/
def compileCtrlHadamardLayer (l k : ℕ) (_hl : 0 < l) :
    List (DualRailPrim (logicalPairs l k)) :=
  (List.finRange l).flatMap fun r =>
    primCtrlH (lpCtrl l k) (lpHorner l k (hqData l k r)) (lpSpare l k)
      (by intro h; have := congrArg Fin.val h; dsimp [lpCtrl, lpHorner] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [lpCtrl, lpSpare] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [lpHorner, lpSpare] at this; omega)

lemma compileCtrlHadamardLayer_length (l k : ℕ) (hl : 0 < l) :
    (compileCtrlHadamardLayer l k hl).length = 36 * l := by
  unfold compileCtrlHadamardLayer
  rw [List.length_flatMap]
  simp [primCtrlH_length, mul_comm]

/-- Controlled Hadamard prefix on qubits `0, ..., m - 1` (`m ≤ l`). -/
private lemma evalPrimListLogical_ctrlHadamardPrefix (l k : ℕ) (_hl : 0 < l) :
    ∀ (m : ℕ) (hm : m ≤ l) (b₀ : Qubit) (s : Fin (hornerQubits l k) → Bool)
      (x : QubitVec (logicalPairs l k)),
      evalPrimListLogical
        (((List.finRange l).take m).flatMap fun r =>
          primCtrlH (lpCtrl l k) (lpHorner l k (hqData l k r)) (lpSpare l k)
            (by intro h; have := congrArg Fin.val h; dsimp [lpCtrl, lpHorner] at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp [lpCtrl, lpSpare] at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp [lpHorner, lpSpare] at this; omega))
        x (embedLogical l k b₀ s) =
      if b₀ = 0 then (if x = embedLogical l k 0 s then 1 else 0)
      else if ∀ r : Fin (logicalPairs l k), ¬ (1 ≤ r.val ∧ r.val ≤ m) →
          x r = embedLogical l k 1 s r then
        ∏ r : Fin m, hadamard1Mat (x (lpHorner l k (hqData l k ⟨r.val, by omega⟩)))
          (boolToQubit (s (hqData l k ⟨r.val, by omega⟩)))
      else 0 := by
  intro m
  induction m with
  | zero =>
      intro hm b₀ s x
      simp only [List.take_zero, List.flatMap_nil, evalPrimListLogical, Matrix.one_apply,
        Finset.univ_eq_empty, Finset.prod_empty]
      rcases qubit_zero_or_one b₀ with rfl | rfl
      · simp
      · have hiff : (∀ r : Fin (logicalPairs l k), ¬ (1 ≤ r.val ∧ r.val ≤ 0) →
            x r = embedLogical l k 1 s r) ↔ x = embedLogical l k 1 s := by
          constructor
          · intro h; funext r; exact h r (by omega)
          · rintro rfl r _; rfl
        rw [ite_eq_right (by decide : (1 : Qubit) ≠ 0), if_congr hiff rfl rfl]
  | succ m ih =>
      intro hm b₀ s x
      have htake : (List.finRange l).take (m + 1) =
          (List.finRange l).take m ++ [⟨m, by omega⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      rw [htake, List.flatMap_append, List.flatMap_singleton, evalPrimListLogical_append]
      let r_m : Fin l := ⟨m, by omega⟩
      let q_m : Fin (logicalPairs l k) := lpHorner l k (hqData l k r_m)
      have hqm_val : q_m.val = m + 1 := rfl
      rcases qubit_zero_or_one b₀ with rfl | rfl
      · rw [Matrix.mul_apply, Finset.sum_eq_single (embedLogical l k 0 s)]
        · rw [ih (by omega) 0 s, ite_eq_left rfl, ite_eq_left rfl, mul_one,
            evalPrimListLogical_primCtrlH, embedLogical_ctrl, ite_eq_left rfl, ite_eq_left rfl]
        · intro z _ hz; rw [ih (by omega) 0 s, ite_eq_left rfl, ite_eq_right hz, mul_zero]
        · simp
      · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
        by_cases hout : ∀ r : Fin (logicalPairs l k), ¬ (1 ≤ r.val ∧ r.val ≤ m + 1) →
            x r = embedLogical l k 1 s r
        · rw [ite_eq_left hout]
          let z0 : QubitVec (logicalPairs l k) := Function.update x q_m (embedLogical l k 1 s q_m)
          have hz0_ctrl : z0 (lpCtrl l k) = 1 := by
            have hne : lpCtrl l k ≠ q_m := fun h => by
              have := congrArg Fin.val h; dsimp [lpCtrl, q_m, lpHorner, hqData] at this; omega
            rw [show z0 (lpCtrl l k) = x (lpCtrl l k) by simp [z0, hne],
              hout (lpCtrl l k) (by dsimp [lpCtrl]; omega), embedLogical_ctrl]
          have hz0_out : ∀ r : Fin (logicalPairs l k), ¬ (1 ≤ r.val ∧ r.val ≤ m) →
              z0 r = embedLogical l k 1 s r := by
            intro r hr
            by_cases hrq : r = q_m
            · subst hrq; simp [z0]
            · rw [show z0 r = x r by simp [z0, hrq]]
              exact hout r (by
                intro hle; apply hr
                have hne : r.val ≠ m + 1 := fun hv => hrq (Fin.ext (hv.trans hqm_val.symm))
                omega)
          rw [Matrix.mul_apply, Finset.sum_eq_single z0]
          · rw [evalPrimListLogical_primCtrlH, hz0_ctrl,
              ite_eq_right (by decide : (1 : Qubit) ≠ 0),
              ite_eq_left (fun r hr => by simp [z0, q_m, r_m, hr]),
              ih (by omega) 1 s z0, ite_eq_right (by decide : (1 : Qubit) ≠ 0),
              ite_eq_left hz0_out, Fin.prod_univ_castSucc, mul_comm]
            congr 1
            · refine Finset.prod_congr rfl fun r _ => ?_
              have hne : lpHorner l k (hqData l k ⟨r.val, by omega⟩) ≠ q_m := fun h => by
                have := congrArg Fin.val h; dsimp [q_m, lpHorner, hqData, r_m] at this; omega
              simp [z0, hne]
            · simp [z0, q_m, r_m, embedLogical_horner]
          · intro z _ hz
            by_cases hz_eq : ∀ r : Fin (logicalPairs l k), r ≠ q_m → x r = z r
            · have hz_qm_ne : z q_m ≠ embedLogical l k 1 s q_m := by
                intro heq; apply hz; funext r
                by_cases hrq : r = q_m
                · subst hrq; simp [z0, heq]
                · simp [z0, hrq, (hz_eq r hrq).symm]
              have hnot_out : ¬ (∀ r : Fin (logicalPairs l k), ¬ (1 ≤ r.val ∧ r.val ≤ m) →
                  z r = embedLogical l k 1 s r) := fun hall =>
                hz_qm_ne (hall q_m (by rw [hqm_val]; omega))
              rw [ih (by omega) 1 s z, ite_eq_right (by decide : (1 : Qubit) ≠ 0),
                ite_eq_right hnot_out, mul_zero]
            · rw [evalPrimListLogical_primCtrlH]
              by_cases hzc : z (lpCtrl l k) = 0
              · rw [ite_eq_left hzc]
                have hxz : x ≠ z := fun h => hz_eq (fun r _ => congrFun h r)
                rw [ite_eq_right hxz, zero_mul]
              · rw [ite_eq_right hzc, ite_eq_right hz_eq, zero_mul]
          · simp
        · rw [ite_eq_right hout, Matrix.mul_apply]
          refine Finset.sum_eq_zero fun z _ => ?_
          by_cases hzx : ∀ r : Fin (logicalPairs l k), r ≠ q_m → x r = z r
          · have hnot : ¬ (∀ r : Fin (logicalPairs l k), ¬ (1 ≤ r.val ∧ r.val ≤ m) →
                z r = embedLogical l k 1 s r) := by
              intro hall; apply hout; intro r hr
              have hrq : r ≠ q_m := fun h => by
                have := congrArg Fin.val h; rw [hqm_val] at this; omega
              rw [hzx r hrq]
              exact hall r (by omega)
            rw [ih (by omega) 1 s z, ite_eq_right (by decide : (1 : Qubit) ≠ 0),
              ite_eq_right hnot, mul_zero]
          · rw [evalPrimListLogical_primCtrlH]
            by_cases hzc : z (lpCtrl l k) = 0
            · rw [ite_eq_left hzc]
              have hxz : x ≠ z := fun h => hzx (fun r _ => congrFun h r)
              rw [ite_eq_right hxz, zero_mul]
            · rw [ite_eq_right hzc, ite_eq_right hzx, zero_mul]

/-- Complete controlled real involution `C_c = ctrl-U_c · ctrl-H^{⊗ l} · ctrl-U_c` compiled into
    dual-rail excitation primitives (`app_interior.tex:59–63`). -/
def compileCtrlInvolution {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) :
    List (DualRailPrim (logicalPairs l k)) :=
  compileCtrlPolyDiag hl c ++ compileCtrlHadamardLayer l k hl ++ compileCtrlPolyDiag hl c

lemma compileCtrlInvolution_length_le {l k : ℕ} (hl : 0 < l)
    (c : Fin (4 * k) → GaloisField 2 l) :
    (compileCtrlInvolution hl c).length ≤ 94 * (realInvolutionCircuit hl c).length := by
  unfold compileCtrlInvolution compileCtrlPolyDiag
  simp only [List.length_append, invertPrimList_length, primCZ_length,
    compileCtrlHadamardLayer_length]
  have hc := compileClassicalList_length_le l k (hornerComputeGates hl c)
  have hrc : (realInvolutionCircuit hl c).length =
      4 * (hornerComputeGates hl c).length + l + 2 := by
    dsimp only [realInvolutionCircuit, polyDiagCircuit]
    simp only [List.length_append, List.length_singleton, List.length_reverse, hadamardLayer_length]
    ring
  omega

/-- Embed `(b₀, x : GaloisField 2 l)` into `QubitVec (logicalPairs l k)` with clean Horner
    ancillas, `anc = 0`, and `spare = 0`. -/
def embedLogicalClean {l k : ℕ} (hl : 0 < l) (b₀ : Qubit) (x : GaloisField 2 l) :
    QubitVec (logicalPairs l k) :=
  embedLogical l k b₀ (embedClean hl x)

lemma embedLogicalClean_injective {l k : ℕ} (hl : 0 < l) :
    Function.Injective (fun p : Qubit × GaloisField 2 l => embedLogicalClean (k := k) hl p.1 p.2) := by
  rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ h
  have h1 : (b₁, embedClean hl x₁) = (b₂, embedClean hl x₂) :=
    embedLogical_injective l k (a₁ := (b₁, embedClean hl x₁)) (a₂ := (b₂, embedClean hl x₂)) h
  have hb : b₁ = b₂ := congrArg Prod.fst h1
  have hs : embedClean hl x₁ = embedClean hl x₂ := congrArg Prod.snd h1
  have hx : x₁ = x₂ := by
    apply (galoisToBits hl).injective; funext r
    have := congrFun hs (hqData l k r)
    simpa [embedClean, hqData] using this
  exact Prod.ext hb hx

/-- **Exact Matrix Action of `compileCtrlInvolution hl c` on Clean Ancillas:**
    - On `b₀ = 0`: acts as the exact identity `|0, x, 0^a⟩ ↦ |0, x, 0^a⟩`.
    - On `b₀ = 1`: acts as the exact real involution `O_c` with zero ancilla leakage! -/
theorem evalPrimListLogical_compileCtrlInvolution {l k : ℕ} (hl : 0 < l)
    (c : Fin (4 * k) → GaloisField 2 l) (b₀ : Qubit) (x : GaloisField 2 l)
    (z : QubitVec (logicalPairs l k)) :
    evalPrimListLogical (compileCtrlInvolution hl c) z (embedLogicalClean hl b₀ x) =
      if b₀ = 0 then (if z = embedLogicalClean hl 0 x then 1 else 0)
      else if h : ∃ y : GaloisField 2 l, z = embedLogicalClean hl 1 y then
        (realInvolution hl c).mat h.choose x
      else 0 := by
  unfold compileCtrlInvolution
  rw [evalPrimListLogical_append, evalPrimListLogical_append]
  have hsign_clean : ∀ u : GaloisField 2 l,
      (if (evalClassicalList (hornerComputeGates hl c) (embedClean hl u)) (hqPhase l k) = true
       then (-1 : ℂ) else 1) = (polySign hl c u : ℂ) := by
    intro u
    rw [hornerComputeGates_correct hl c u]
    dsimp only [polySign]
    have haux : ∀ b : ZMod 2,
        (if zmod2EquivBool b = true then (-1 : ℂ) else 1) =
          ((if b = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) := by
      intro b; fin_cases b
      · change (if zmod2EquivBool 0 = true then (-1 : ℂ) else 1) =
          ((if (0 : ZMod 2) = 0 then (1 : ℝ) else -1 : ℝ) : ℂ)
        simp [zmod2EquivBool_zero]
      · change (if zmod2EquivBool 1 = true then (-1 : ℂ) else 1) =
          ((if (1 : ZMod 2) = 0 then (1 : ℝ) else -1 : ℝ) : ℂ)
        simp [zmod2EquivBool_one]
    exact haux _
  have hHad_eq : compileCtrlHadamardLayer l k hl =
      ((List.finRange l).take l).flatMap fun r =>
        primCtrlH (lpCtrl l k) (lpHorner l k (hqData l k r)) (lpSpare l k)
          (by intro h; have := congrArg Fin.val h; dsimp [lpCtrl, lpHorner] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [lpCtrl, lpSpare] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [lpHorner, lpSpare] at this; omega) := by
    unfold compileCtrlHadamardLayer
    rw [List.take_of_length_le (by simp)]
  rcases qubit_zero_or_one b₀ with rfl | rfl
  · simp only [↓reduceIte]
    rw [Matrix.mul_apply, Finset.sum_eq_single (embedLogicalClean hl 0 x)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (embedLogicalClean hl 0 x)]
      · rw [embedLogicalClean, evalPrimListLogical_compileCtrlPolyDiag,
          evalPrimListLogical_compileCtrlPolyDiag, hHad_eq,
          evalPrimListLogical_ctrlHadamardPrefix l k hl l le_rfl 0]
        simp
      · intro w _ hw
        rw [embedLogicalClean] at hw ⊢
        rw [evalPrimListLogical_compileCtrlPolyDiag, ite_eq_right hw, mul_zero]
      · simp
    · intro w _ hw
      rw [Matrix.mul_apply, Finset.sum_eq_single (embedLogicalClean hl 0 x)]
      · rw [embedLogicalClean] at hw ⊢
        rw [hHad_eq, evalPrimListLogical_ctrlHadamardPrefix l k hl l le_rfl 0,
          ite_eq_left rfl, ite_eq_right hw, zero_mul, mul_zero]
      · intro u _ hu
        rw [embedLogicalClean] at hu ⊢
        rw [evalPrimListLogical_compileCtrlPolyDiag, ite_eq_right hu, mul_zero]
      · simp
    · simp
  · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
    have hstep1 : ∀ w, evalPrimListLogical (compileCtrlPolyDiag hl c) w (embedLogicalClean hl 1 x) =
        if w = embedLogicalClean hl 1 x then (polySign hl c x : ℂ) else 0 := fun w => by
      rw [embedLogicalClean, evalPrimListLogical_compileCtrlPolyDiag]
      by_cases hw : w = embedLogical l k 1 (embedClean hl x)
      · rw [ite_eq_left hw, ite_eq_left hw]; simp only [true_and]; exact hsign_clean x
      · rw [ite_eq_right hw, ite_eq_right hw]
    have hstep2 : ∀ w, evalPrimListLogical (compileCtrlHadamardLayer l k hl) w
          (embedLogicalClean hl 1 x) =
        if h : ∃ y : GaloisField 2 l, w = embedLogicalClean hl 1 y then
          hadamardLMat hl h.choose x
        else 0 := by
      intro w
      rw [hHad_eq, embedLogicalClean, evalPrimListLogical_ctrlHadamardPrefix l k hl l le_rfl 1,
        ite_eq_right (by decide : (1 : Qubit) ≠ 0)]
      have hex_iff : (∀ r : Fin (logicalPairs l k), ¬ (1 ≤ r.val ∧ r.val ≤ l) →
            w r = embedLogical l k 1 (embedClean hl x) r) ↔
          ∃ y : GaloisField 2 l, w = embedLogicalClean hl 1 y := by
        constructor
        · intro hall
          let bits : Fin l → Bool := fun r => w (lpHorner l k (hqData l k r)) = 1
          refine ⟨(galoisToBits hl).symm bits, funext fun r => ?_⟩
          by_cases hr : 1 ≤ r.val ∧ r.val ≤ l
          · have hr' : r.val - 1 < l := by omega
            have hrb : r = lpHorner l k (hqData l k ⟨r.val - 1, hr'⟩) := by
              apply Fin.ext; dsimp [lpHorner, hqData]; omega
            rw [hrb, embedLogicalClean, embedLogical_horner]
            simp only [embedClean, hqData]
            simp only [hr', ↓reduceDIte, Equiv.apply_symm_apply, bits, boolToQubit]
            rcases qubit_zero_or_one (w (lpHorner l k (hqData l k ⟨r.val - 1, hr'⟩))) with hw' | hw'
            · simp [hw']; exact hw'
            · simp [hw']; exact hw'
          · rw [hall r hr]
            unfold embedLogicalClean embedLogical
            split_ifs with h0 h1
            · rfl
            · have hge : ¬ (r.val - 1 < l) := by omega
              simp [embedClean, hge]
            · rfl
        · rintro ⟨y, rfl⟩ r hr
          unfold embedLogicalClean embedLogical
          split_ifs with h0 h1
          · rfl
          · have hge : ¬ (r.val - 1 < l) := by omega
            simp [embedClean, hge]
          · rfl
      by_cases hex : ∃ y : GaloisField 2 l, w = embedLogicalClean hl 1 y
      · rw [ite_eq_left (hex_iff.mpr hex), dite_eq_left hex]
        have hw_eq : w = embedLogicalClean hl 1 hex.choose := hex.choose_spec
        have hsqrt_l : ∀ m : ℕ, Real.sqrt ((2 ^ m : ℕ) : ℝ) = (Real.sqrt 2) ^ m := fun m => by
          rw [Nat.cast_pow, Nat.cast_ofNat]
          induction m with
          | zero => simp
          | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
        have hprod_eq : ∏ r : Fin l, hadamard1Mat (w (lpHorner l k (hqData l k r)))
              (boolToQubit (embedClean hl x (hqData l k r))) =
            hadamardLMat hl hex.choose x := by
          unfold hadamardLMat
          have hfac : ∀ r : Fin l,
              hadamard1Mat (w (lpHorner l k (hqData l k r)))
                (boolToQubit (embedClean hl x (hqData l k r))) =
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                ((bitPairSign (galoisToBits hl hex.choose r) (galoisToBits hl x r) : ℝ) : ℂ) := by
            intro r
            have hwr : w (lpHorner l k (hqData l k r)) =
                embedLogicalClean hl 1 hex.choose (lpHorner l k (hqData l k r)) :=
              congrFun hw_eq _
            rw [hwr, embedLogicalClean, embedLogical_horner]
            simp only [embedClean, hqData, r.isLt, ↓reduceDIte, boolToQubit, hadamard1Mat,
              bitPairSign]
            cases galoisToBits hl hex.choose r <;> cases galoisToBits hl x r <;> simp
          simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
          rw [← Complex.ofReal_pow, ← Complex.ofReal_prod, ← Complex.ofReal_mul, inv_pow,
            ← hsqrt_l l]
        exact hprod_eq
      · rw [ite_eq_right (fun h => hex (hex_iff.mp h)), dite_eq_right hex]
    by_cases hex : ∃ y : GaloisField 2 l, z = embedLogicalClean hl 1 y
    · rw [dite_eq_left hex]
      let y := hex.choose
      have hz_eq : z = embedLogicalClean hl 1 y := hex.choose_spec
      rw [Matrix.mul_apply, Finset.sum_eq_single (embedLogicalClean hl 1 y)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (embedLogicalClean hl 1 x)]
        · rw [hstep1, ite_eq_left rfl, hstep2, dite_eq_left ⟨y, rfl⟩]
          have hch : (⟨y, rfl⟩ : ∃ y' : GaloisField 2 l,
              embedLogicalClean (k := k) hl 1 y = embedLogicalClean (k := k) hl 1 y').choose = y := by
            have h := (⟨y, rfl⟩ : ∃ y' : GaloisField 2 l,
              embedLogicalClean (k := k) hl 1 y = embedLogicalClean (k := k) hl 1 y').choose_spec
            have hinj := embedLogicalClean_injective (k := k) hl
              (a₁ := (1, y))
              (a₂ := (1, (⟨y, rfl⟩ : ∃ y' : GaloisField 2 l,
                embedLogicalClean (k := k) hl 1 y = embedLogicalClean (k := k) hl 1 y').choose)) h
            exact (congrArg Prod.snd hinj).symm
          have hpoly : evalPrimListLogical (compileCtrlPolyDiag hl c) z (embedLogicalClean hl 1 y) =
              (polySign hl c y : ℂ) := by
            rw [hz_eq, embedLogicalClean, evalPrimListLogical_compileCtrlPolyDiag, ite_eq_left rfl]
            simp only [true_and]; exact hsign_clean y
          rw [hch, hpoly, realInvolution_entry]
          ring
        · intro u _ hu; rw [hstep1 u, ite_eq_right hu, mul_zero]
        · simp
      · intro w _ hw
        rw [Matrix.mul_apply, Finset.sum_eq_single (embedLogicalClean hl 1 x)]
        · rw [hstep2 w]
          by_cases hw_ex : ∃ y' : GaloisField 2 l, w = embedLogicalClean hl 1 y'
          · rw [dite_eq_left hw_ex]
            have hw_eq : w = embedLogicalClean hl 1 hw_ex.choose := hw_ex.choose_spec
            have hcp : evalPrimListLogical (compileCtrlPolyDiag hl c) z w = 0 := by
              rw [hw_eq, embedLogicalClean, evalPrimListLogical_compileCtrlPolyDiag]
              have hzw : z ≠ embedLogical l k 1 (embedClean hl hw_ex.choose) := by
                rw [hz_eq]; intro h; apply hw; rw [hw_eq]; exact h.symm
              rw [ite_eq_right hzw]
            rw [hcp, zero_mul]
          · rw [dite_eq_right hw_ex, zero_mul, mul_zero]
        · intro u _ hu; rw [hstep1 u, ite_eq_right hu, mul_zero]
        · simp
      · simp
    · rw [dite_eq_right hex, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single (embedLogicalClean hl 1 x)]
      · rw [hstep2 w]
        by_cases hw_ex : ∃ y' : GaloisField 2 l, w = embedLogicalClean hl 1 y'
        · rw [dite_eq_left hw_ex]
          have hw_eq : w = embedLogicalClean hl 1 hw_ex.choose := hw_ex.choose_spec
          have hcp : evalPrimListLogical (compileCtrlPolyDiag hl c) z w = 0 := by
            rw [hw_eq, embedLogicalClean, evalPrimListLogical_compileCtrlPolyDiag]
            have hzw : z ≠ embedLogical l k 1 (embedClean hl hw_ex.choose) :=
              fun h => hex ⟨hw_ex.choose, h⟩
            rw [ite_eq_right hzw]
          rw [hcp, zero_mul]
        · rw [dite_eq_right hw_ex, zero_mul, mul_zero]
      · intro u _ hu; rw [hstep1 u, ite_eq_right hu, mul_zero]
      · simp

end CtrlInvolutionCompile

/-! ## Section 4: Assembling the `M`-Block Circuit & Exact Interior Derivatives (`app_interior.tex:7–20, 65–72`) -/

section BlockAssembly

/-- Single block `C_j† · e^{θ_j S_0} · C_j` evaluated at `θ_j = 0` (`C_j`, variable gate `S_0(0)`, `C_j†`). -/
def blockPrims {l k M : ℕ} (hl : 0 < l) (cs : Fin M → Fin (4 * k) → GaloisField 2 l)
    (j : Fin M) : List (DualRailPrim (logicalPairs l k)) :=
  compileCtrlInvolution hl (cs j) ++ [.primSingle (lpCtrl l k) 0] ++
    invertPrimList (compileCtrlInvolution hl (cs j))

lemma evalPrimListLogical_blockPrims {l k M : ℕ} (hl : 0 < l)
    (cs : Fin M → Fin (4 * k) → GaloisField 2 l) (j : Fin M) :
    evalPrimListLogical (blockPrims hl cs j) = 1 := by
  unfold blockPrims
  rw [evalPrimListLogical_append, evalPrimListLogical_append, evalPrimListLogical_invert]
  simp only [evalPrimListLogical, evalPrimLogical, unitaryEvol_zero, Matrix.one_mul]
  have h := (Matrix.mem_unitaryGroup_iff').mp
    (evalPrimListLogical_unitary (compileCtrlInvolution hl (cs j)))
  rwa [Matrix.star_eq_conjTranspose] at h

/-- Complete logical primitive circuit `U(0) = e^{π S_0 / 4} · ∏_{j} (C_j† e^{0·S_0} C_j)`
    (`app_interior.tex:65–72`). -/
def primCircuitOfList {l k M : ℕ} (hl : 0 < l)
    (cs : Fin M → Fin (4 * k) → GaloisField 2 l) :
    List (DualRailPrim (logicalPairs l k)) :=
  ((List.finRange M).flatMap (blockPrims hl cs)) ++ [.primSingle (lpCtrl l k) (Real.pi / 4)]

private lemma evalPrimListLogical_flatMap_blocks {l k M : ℕ} (hl : 0 < l)
    (cs : Fin M → Fin (4 * k) → GaloisField 2 l) (L : List (Fin M)) :
    evalPrimListLogical (L.flatMap (blockPrims hl cs)) = 1 := by
  induction L with
  | nil => rfl
  | cons j js ih =>
      rw [List.flatMap_cons, evalPrimListLogical_append, ih, evalPrimListLogical_blockPrims,
        Matrix.one_mul]

lemma evalPrimListLogical_primCircuitOfList {l k M : ℕ} (hl : 0 < l)
    (cs : Fin M → Fin (4 * k) → GaloisField 2 l) :
    evalPrimListLogical (primCircuitOfList hl cs) =
      unitaryEvol (pauliHerm (singleQubitPauli (lpCtrl l k) .Y)) (Real.pi / 4) := by
  unfold primCircuitOfList
  rw [evalPrimListLogical_append, evalPrimListLogical_flatMap_blocks, Matrix.mul_one]
  simp [evalPrimListLogical, evalPrimLogical]

lemma primCircuitOfList_length_ge {l k M : ℕ} (hl : 0 < l)
    (cs : Fin M → Fin (4 * k) → GaloisField 2 l) :
    M ≤ (primCircuitOfList hl cs).length := by
  unfold primCircuitOfList
  rw [List.length_append, List.length_flatMap]
  have hge : ∀ (L : List (Fin M)), L.length ≤ (L.map fun j => (blockPrims hl cs j).length).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ha : 1 ≤ (blockPrims hl cs a).length := by
          unfold blockPrims; simp; omega
        omega
  have := hge (List.finRange M)
  simp only [List.length_finRange] at this
  omega

lemma primCircuitOfList_length_le {l k M : ℕ} (hl : 0 < l)
    (cs : Fin M → Fin (4 * k) → GaloisField 2 l) {B_gate : ℕ}
    (hB : ∀ j : Fin M, (realInvolutionCircuit hl (cs j)).length ≤ B_gate) :
    (primCircuitOfList hl cs).length ≤ M * (188 * B_gate + 1) + 1 := by
  unfold primCircuitOfList
  rw [List.length_append, List.length_flatMap, List.length_singleton]
  have hle : ∀ (L : List (Fin M)),
      (L.map fun j => (blockPrims hl cs j).length).sum ≤ L.length * (188 * B_gate + 1) := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ha : (blockPrims hl cs a).length ≤ 188 * B_gate + 1 := by
          unfold blockPrims
          simp only [List.length_append, List.length_singleton, invertPrimList_length]
          have hc := compileCtrlInvolution_length_le hl (cs a)
          have hb := hB a
          omega
        nlinarith only [ha, ih]
  have := hle (List.finRange M)
  simp only [List.length_finRange] at this
  omega

/-- Starting position of block `j` inside `primCircuitOfList hl cs`. -/
def blockOffset {l k M : ℕ} (hl : 0 < l) (cs : Fin M → Fin (4 * k) → GaloisField 2 l) (j : ℕ) : ℕ :=
  (((List.finRange M).take j).map fun i => (blockPrims hl cs i).length).sum

/-- Exact decomposition of `primCircuitOfList hl cs` around the `j`-th variable gate `S_0(0)`. -/
lemma primCircuitOfList_split_at {l k M : ℕ} (hl : 0 < l)
    (cs : Fin M → Fin (4 * k) → GaloisField 2 l) (j : Fin M) :
    primCircuitOfList hl cs =
      (((List.finRange M).take j.val).flatMap (blockPrims hl cs) ++
        compileCtrlInvolution hl (cs j)) ++
      [.primSingle (lpCtrl l k) 0] ++
      (invertPrimList (compileCtrlInvolution hl (cs j)) ++
        ((List.finRange M).drop (j.val + 1)).flatMap (blockPrims hl cs) ++
        [.primSingle (lpCtrl l k) (Real.pi / 4)]) := by
  have hfin : List.finRange M =
      (List.finRange M).take j.val ++ j :: (List.finRange M).drop (j.val + 1) := by
    have ht := List.take_append_drop j.val (List.finRange M)
    have hd : (List.finRange M).drop j.val = j :: (List.finRange M).drop (j.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp)]; simp
    rw [← hd]; exact ht.symm
  unfold primCircuitOfList
  conv_lhs => rw [hfin]
  simp only [List.flatMap_append, List.flatMap_cons, blockPrims, List.append_assoc]

/-- Index of the `j`-th variable gate `S_0(0)` inside `primCircuitOfList hl cs`. -/
def primVarIdx {l k M : ℕ} (hl : 0 < l) (cs : Fin M → Fin (4 * k) → GaloisField 2 l)
    (j : Fin M) : Fin (primCircuitOfList hl cs).length :=
  ⟨blockOffset hl cs j.val + (compileCtrlInvolution hl (cs j)).length, by
    rw [primCircuitOfList_split_at hl cs j]
    simp only [List.length_append, List.length_singleton, List.length_flatMap, blockOffset]
    omega⟩

lemma primCircuitOfList_getElem_varIdx {l k M : ℕ} (hl : 0 < l)
    (cs : Fin M → Fin (4 * k) → GaloisField 2 l) (j : Fin M) :
    (primCircuitOfList hl cs)[(primVarIdx hl cs j).val] = .primSingle (lpCtrl l k) 0 := by
  let n : ℕ := (primVarIdx hl cs j).val
  have hlen : (((List.finRange M).take j.val).flatMap (blockPrims hl cs) ++
      compileCtrlInvolution hl (cs j)).length = n := by
    simp [n, primVarIdx, blockOffset, List.length_flatMap]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem (primVarIdx hl cs j).isLt]
  change (primCircuitOfList hl cs)[n]? = some (.primSingle (lpCtrl l k) 0)
  rw [primCircuitOfList_split_at hl cs j, List.append_assoc, List.getElem?_append_right (by omega)]
  simp [hlen]

lemma evalPrimListLogical_primCircuitOfList_drop_varIdx {l k M : ℕ} (hl : 0 < l)
    (cs : Fin M → Fin (4 * k) → GaloisField 2 l) (j : Fin M) :
    evalPrimListLogical ((primCircuitOfList hl cs).drop ((primVarIdx hl cs j).val + 1)) =
      unitaryEvol (pauliHerm (singleQubitPauli (lpCtrl l k) .Y)) (Real.pi / 4) *
        (evalPrimListLogical (compileCtrlInvolution hl (cs j)))ᴴ := by
  let n : ℕ := (primVarIdx hl cs j).val
  have hlen : ((((List.finRange M).take j.val).flatMap (blockPrims hl cs) ++
      compileCtrlInvolution hl (cs j)) ++ [DualRailPrim.primSingle (lpCtrl l k) 0]).length =
      n + 1 := by
    simp only [n, primVarIdx, blockOffset, List.length_append, List.length_singleton,
      List.length_flatMap]
  change evalPrimListLogical ((primCircuitOfList hl cs).drop (n + 1)) = _
  rw [primCircuitOfList_split_at hl cs j, List.drop_append]
  rw [hlen, Nat.sub_self, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_zero]
  rw [evalPrimListLogical_append, evalPrimListLogical_append, evalPrimListLogical_invert,
    evalPrimListLogical_flatMap_blocks, Matrix.one_mul]
  simp [evalPrimListLogical, evalPrimLogical]

/-- Logical null-input isometry `|x⟩ ↦ |embedLogicalClean hl 0 x⟩`. -/
def logicalNullEmb {l : ℕ} (hl : 0 < l) (k : ℕ) :
    Matrix (QubitVec (logicalPairs l k)) (GaloisField 2 l) ℂ :=
  Matrix.of fun z x => if z = embedLogicalClean hl 0 x then 1 else 0

lemma logicalNullEmb_isometry {l : ℕ} (hl : 0 < l) (k : ℕ) :
    (logicalNullEmb hl k)ᴴ * logicalNullEmb hl k = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, logicalNullEmb, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (embedLogicalClean hl 0 x)]
  · simp only [↓reduceIte, star_one, one_mul]
    have hiff : embedLogicalClean (k := k) hl 0 x = embedLogicalClean (k := k) hl 0 y ↔ x = y := by
      constructor
      · intro h; exact congrArg Prod.snd (embedLogicalClean_injective hl (a₁ := (0, x)) (a₂ := (0, y)) h)
      · rintro rfl; rfl
    simp [hiff]
  · intro z _ hz; simp [hz]
  · simp

/-- Logical trial-output isometry `|x⟩ ↦ e^{-i (π/4) Y_{q₀}} |embedLogicalClean hl 0 x⟩`. -/
def logicalTrialEmb {l : ℕ} (hl : 0 < l) (k : ℕ) :
    Matrix (QubitVec (logicalPairs l k)) (GaloisField 2 l) ℂ :=
  unitaryEvol (pauliHerm (singleQubitPauli (lpCtrl l k) .Y)) (Real.pi / 4) * logicalNullEmb hl k

lemma logicalTrialEmb_isometry {l : ℕ} (hl : 0 < l) (k : ℕ) :
    (logicalTrialEmb hl k)ᴴ * logicalTrialEmb hl k = 1 := by
  unfold logicalTrialEmb
  have hU : (unitaryEvol (pauliHerm (singleQubitPauli (lpCtrl l k) .Y)) (Real.pi / 4))ᴴ *
      unitaryEvol (pauliHerm (singleQubitPauli (lpCtrl l k) .Y)) (Real.pi / 4) = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp
      (unitaryEvol_unitary (pauliHerm (singleQubitPauli (lpCtrl l k) .Y)) (Real.pi / 4))
    rwa [Matrix.star_eq_conjTranspose] at h
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (unitaryEvol _ _),
    hU, Matrix.one_mul, logicalNullEmb_isometry]

lemma logicalTrialEmb_real {l : ℕ} (hl : 0 < l) (k : ℕ)
    (z : QubitVec (logicalPairs l k)) (x : GaloisField 2 l) :
    (logicalTrialEmb hl k z x).im = 0 := by
  unfold logicalTrialEmb
  rw [Matrix.mul_apply, Finset.sum_eq_single (embedLogicalClean hl 0 x)]
  · simp only [logicalNullEmb, Matrix.of_apply, ↓reduceIte, mul_one]
    rw [unitaryEvol_pauli, Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, pauliMat_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (lpCtrl l k))]
    by_cases ho : ∀ r : Fin (logicalPairs l k), r ≠ lpCtrl l k → z r = embedLogicalClean hl 0 x r
    · have hother : (∏ r ∈ Finset.univ.erase (lpCtrl l k),
            pauli1Mat (singleQubitPauli (lpCtrl l k) .Y r) (z r) (embedLogicalClean hl 0 x r)) = 1 := by
        refine Finset.prod_eq_one fun r hr => ?_
        have hrc : r ≠ lpCtrl l k := (Finset.mem_erase.mp hr).1
        rw [ho r hrc]; simp [singleQubitPauli, hrc, pauli1Mat]
      rw [hother, mul_one]
      simp only [singleQubitPauli, ↓reduceIte, pauli1Mat, embedLogicalClean]
      rw [embedLogical_ctrl]
      by_cases h1 : z = embedLogical l k 0 (embedClean hl x) <;>
        rcases qubit_zero_or_one (z (lpCtrl l k)) with hz0 | hz0 <;>
        simp [h1, hz0, Qubit.Y, embedLogical_ctrl]
    · have hother : (∏ r ∈ Finset.univ.erase (lpCtrl l k),
            pauli1Mat (singleQubitPauli (lpCtrl l k) .Y r) (z r) (embedLogicalClean hl 0 x r)) = 0 := by
        push Not at ho; rcases ho with ⟨r, hrc, hne⟩
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrc, Finset.mem_univ r⟩) ?_
        simp [singleQubitPauli, hrc, pauli1Mat, hne]
      rw [hother, mul_zero, mul_zero, sub_zero]
      by_cases h1 : z = embedLogicalClean hl 0 x <;> simp [h1]
  · intro w _ hw; simp [logicalNullEmb, hw]
  · simp

/-- Exact logical derivative identity (`app_interior.tex:16–19, 65–69`):
    measuring `H_log = -(1/2) Z_{q₀}` on the logical trial output `e^{-i(π/4) Y_{q₀}} |0, 0^a, ψ⟩`
    yields interior derivative `Tr(|ψ⟩⟨ψ| O_{cs j})` at the `j`-th variable gate! -/
theorem logical_block_deriv_eq {l k M : ℕ} (hl : 0 < l)
    (cs : Fin M → Fin (4 * k) → GaloisField 2 l)
    (ψ : Ket (GaloisField 2 l)) (j : Fin M) :
    let H_log : HermitianMat (QubitVec (logicalPairs l k)) ℂ :=
      (-(1 / 2 : ℝ)) • pauliHerm (singleQubitPauli (lpCtrl l k) .Z)
    let W_j := evalPrimListLogical ((primCircuitOfList hl cs).drop ((primVarIdx hl cs j).val + 1))
    let ρ_out : MState (QubitVec (logicalPairs l k)) :=
      { M := mkHermMat (logicalTrialEmb hl k * (MState.pure ψ).m * (logicalTrialEmb hl k)ᴴ) (by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            mstate_m_conjTranspose, Matrix.mul_assoc])
        nonneg := by
          rw [HermitianMat.zero_le_iff]
          exact (MState.pure ψ).psd.mul_mul_conjTranspose_same (logicalTrialEmb hl k)
        tr := by
          rw [HermitianMat.trace_eq_re_trace, mkHermMat_mat, Matrix.trace_mul_comm (logicalTrialEmb hl k * _),
            ← Matrix.mul_assoc, logicalTrialEmb_isometry, Matrix.one_mul]
          simp }
    gradDir H_log ρ_out ((2 : ℝ) • unitaryConjHerm W_j (pauliHerm (singleQubitPauli (lpCtrl l k) .Y))) =
      (MState.pure ψ).exp_val (realInvolution hl (cs j)) := by
  intro H_log W_j ρ_out
  let q₀ := lpCtrl l k
  let U_rot := unitaryEvol (pauliHerm (singleQubitPauli q₀ .Y)) (Real.pi / 4)
  let C_j := evalPrimListLogical (compileCtrlInvolution hl (cs j))
  have hU_rot_u : U_rot ∈ Matrix.unitaryGroup (QubitVec (logicalPairs l k)) ℂ :=
    unitaryEvol_unitary _ _
  have hU_rot_l : U_rotᴴ * U_rot = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hU_rot_u
    rwa [Matrix.star_eq_conjTranspose] at h
  have hC_l : C_jᴴ * C_j = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp
      (evalPrimListLogical_unitary (compileCtrlInvolution hl (cs j)))
    rwa [Matrix.star_eq_conjTranspose] at h
  have hW_eq : W_j = U_rot * C_jᴴ := evalPrimListLogical_primCircuitOfList_drop_varIdx hl cs j
  -- Conjugate `H_log = -(1/2) Z_{q₀}` by `U_rotᴴ` to get `+(1/2) X_{q₀}`:
  have hrot_Z : U_rotᴴ * pauliMat (singleQubitPauli q₀ .Z) * U_rot =
      -pauliMat (singleQubitPauli q₀ .X) := by
    have hanti : pauliSymplectic (singleQubitPauli q₀ .Y) (singleQubitPauli q₀ .Z) = 1 := by
      unfold pauliSymplectic
      rw [Finset.sum_eq_single q₀]
      · simp [singleQubitPauli, pauli1Symplectic, pauli1X, pauli1Z]
      · intro r _ hr; simp [singleQubitPauli, hr, pauli1Symplectic, pauli1X, pauli1Z]
      · simp
    have hYZ : pauliMat (singleQubitPauli q₀ .Y) * pauliMat (singleQubitPauli q₀ .Z) =
        Complex.I • pauliMat (singleQubitPauli q₀ .X) := by
      ext u v
      rw [pauliMat_mul_apply, Matrix.smul_apply, pauliMat_apply, smul_eq_mul]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q₀),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ q₀)]
      have hrest : (∏ r ∈ Finset.univ.erase q₀,
            (pauli1Mat (singleQubitPauli q₀ .Y r) * pauli1Mat (singleQubitPauli q₀ .Z r)) (u r) (v r)) =
          ∏ r ∈ Finset.univ.erase q₀, pauli1Mat (singleQubitPauli q₀ .X r) (u r) (v r) :=
        Finset.prod_congr rfl fun r hr => by
          have hrc : r ≠ q₀ := (Finset.mem_erase.mp hr).1
          simp [singleQubitPauli, hrc, pauli1Mat]
      rw [hrest, ← mul_assoc]
      congr 1
      simp only [singleQubitPauli, ↓reduceIte]
      have h1 : pauli1Mat .Y * pauli1Mat .Z = Complex.I • pauli1Mat .X := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]
      simpa [Matrix.smul_apply, smul_eq_mul] using congrFun₂ h1 (u q₀) (v q₀)
    have hUdag : U_rotᴴ = unitaryEvol (pauliHerm (singleQubitPauli q₀ .Y)) (-(Real.pi / 4)) := by
      dsimp only [U_rot]; rw [unitaryEvol_conjTranspose]
    have hUorig : U_rot = (unitaryEvol (pauliHerm (singleQubitPauli q₀ .Y)) (-(Real.pi / 4)))ᴴ := by
      rw [unitaryEvol_conjTranspose, neg_neg]
    rw [hUdag, hUorig, pauli_rot_conj_anticomm _ _ _ hanti, hYZ]
    have h2 : 2 * (-(Real.pi / 4)) = -(Real.pi / 2) := by ring
    rw [h2, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [smul_smul, Complex.I_mul_I]
  -- Reduce `gradDir H_log ρ_out (2 • W_j Y_{q₀} W_jᴴ)` to trace on `ρ₀ = logicalNullEmb * |ψ⟩⟨ψ| * logicalNullEmbᴴ`:
  let Y₀ := pauliMat (singleQubitPauli q₀ .Y)
  let X₀ := pauliMat (singleQubitPauli q₀ .X)
  let V₀ := logicalNullEmb hl k
  let ρ_in : Matrix (QubitVec (logicalPairs l k)) (QubitVec (logicalPairs l k)) ℂ :=
    V₀ * (MState.pure ψ).m * V₀ᴴ
  have htr_red : (ρ_out.m * (hermCommutator
        ((2 : ℝ) • unitaryConjHerm W_j (pauliHerm (singleQubitPauli q₀ .Y))) H_log).mat).trace =
      ((Complex.I / 2 : ℂ) * (ρ_in * (C_jᴴ * Y₀ * C_j * X₀ - X₀ * (C_jᴴ * Y₀ * C_j))).trace) := by
    have hρ_out : ρ_out.m = U_rot * ρ_in * U_rotᴴ := by
      change logicalTrialEmb hl k * (MState.pure ψ).m * (logicalTrialEmb hl k)ᴴ = _
      unfold logicalTrialEmb
      rw [Matrix.conjTranspose_mul]
      simp only [ρ_in, V₀, U_rot, q₀, Matrix.mul_assoc]
    have hH_mat : H_log.mat = (-(1 / 2 : ℂ)) • pauliMat (singleQubitPauli q₀ .Z) := by
      dsimp only [H_log]
      rw [HermitianMat.mat_smul, pauliHerm_mat]
      ext u v; simp [Complex.real_smul, q₀]
    have hD_mat : ((2 : ℝ) • unitaryConjHerm W_j (pauliHerm (singleQubitPauli q₀ .Y))).mat =
        (2 : ℂ) • (U_rot * (C_jᴴ * Y₀ * C_j) * U_rotᴴ) := by
      rw [HermitianMat.mat_smul, unitaryConjHerm_mat, hW_eq, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      ext u v; simp [Complex.real_smul, Y₀, Matrix.mul_assoc]
    rw [hρ_out, hermCommutator_mat, hD_mat, hH_mat]
    have hDX : (2 : ℂ) • (U_rot * (C_jᴴ * Y₀ * C_j) * U_rotᴴ) *
          ((-(1 / 2 : ℂ)) • pauliMat (singleQubitPauli q₀ .Z)) -
        ((-(1 / 2 : ℂ)) • pauliMat (singleQubitPauli q₀ .Z)) *
          ((2 : ℂ) • (U_rot * (C_jᴴ * Y₀ * C_j) * U_rotᴴ)) =
        U_rot * (C_jᴴ * Y₀ * C_j * X₀ - X₀ * (C_jᴴ * Y₀ * C_j)) * U_rotᴴ := by
      have hU_r : U_rot * U_rotᴴ = 1 := by
        have h := (Matrix.mem_unitaryGroup_iff).mp hU_rot_u
        rwa [Matrix.star_eq_conjTranspose] at h
      have hZ_eq : pauliMat (singleQubitPauli q₀ .Z) = -(U_rot * X₀ * U_rotᴴ) := by
        calc pauliMat (singleQubitPauli q₀ .Z)
            = U_rot * (U_rotᴴ * pauliMat (singleQubitPauli q₀ .Z) * U_rot) * U_rotᴴ := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U_rot U_rotᴴ, hU_r, Matrix.one_mul,
                Matrix.mul_one]
          _ = U_rot * (-X₀) * U_rotᴴ := by rw [hrot_Z]
          _ = -(U_rot * X₀ * U_rotᴴ) := by simp
      rw [hZ_eq]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul, smul_neg,
        neg_smul, smul_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [show (1 / 2 : ℂ) * 2 = 1 by norm_num,
        show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num]
      simp only [one_smul, neg_neg, ← Matrix.mul_assoc U_rotᴴ U_rot, hU_rot_l, Matrix.one_mul]
    rw [hDX, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    let D := C_jᴴ * Y₀ * C_j * X₀ - X₀ * (C_jᴴ * Y₀ * C_j)
    calc (U_rot * ρ_in * U_rotᴴ * (U_rot * D * U_rotᴴ)).trace
        = (U_rot * (ρ_in * (U_rotᴴ * U_rot) * D * U_rotᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((ρ_in * (U_rotᴴ * U_rot) * D * U_rotᴴ) * U_rot).trace := Matrix.trace_mul_comm _ _
      _ = (ρ_in * (U_rotᴴ * U_rot) * D * (U_rotᴴ * U_rot)).trace := by simp only [Matrix.mul_assoc]
      _ = (ρ_in * D).trace := by rw [hU_rot_l, Matrix.mul_one, Matrix.mul_one]
  -- Evaluate `V₀ᴴ * (C_jᴴ * Y₀ * C_j * X₀ - X₀ * C_jᴴ * Y₀ * C_j) * V₀ = (-2 i) • O_{cs j}`:
  have hV_act : ∀ (x y : GaloisField 2 l),
      (V₀ᴴ * (C_jᴴ * Y₀ * C_j * X₀ - X₀ * (C_jᴴ * Y₀ * C_j)) * V₀) x y =
        (-2 * Complex.I) * (realInvolution hl (cs j)).mat x y := by
    intro x y
    let e0x := embedLogicalClean (k := k) hl 0 x
    let e0y := embedLogicalClean (k := k) hl 0 y
    let e1x := embedLogicalClean (k := k) hl 1 x
    let e1y := embedLogicalClean (k := k) hl 1 y
    have hX0_col : ∀ (u : GaloisField 2 l) (z : QubitVec (logicalPairs l k)),
        X₀ z (embedLogicalClean hl 0 u) = if z = embedLogicalClean hl 1 u then 1 else 0 := by
      intro u z
      dsimp only [X₀]
      rw [pauliMat_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q₀)]
      have hiff : z = embedLogicalClean hl 1 u ↔
          ((∀ r : Fin (logicalPairs l k), r ≠ q₀ → z r = embedLogicalClean hl 0 u r) ∧ z q₀ = 1) := by
        constructor
        · rintro rfl
          refine ⟨fun r hr => ?_, by simp [embedLogicalClean, embedLogical_ctrl, q₀]⟩
          unfold embedLogicalClean embedLogical
          have hr0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
          simp [hr0]
        · rintro ⟨ho, hzq⟩; funext r
          by_cases hr : r = q₀
          · subst hr; simp [hzq, embedLogicalClean, embedLogical_ctrl, q₀]
          · rw [ho r hr]; unfold embedLogicalClean embedLogical
            have hr0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
            simp [hr0]
      by_cases ho : ∀ r : Fin (logicalPairs l k), r ≠ q₀ → z r = embedLogicalClean hl 0 u r
      · have hother : (∏ r ∈ Finset.univ.erase q₀,
              pauli1Mat (singleQubitPauli q₀ .X r) (z r) (embedLogicalClean hl 0 u r)) = 1 := by
          refine Finset.prod_eq_one fun r hr => ?_
          have hrc : r ≠ q₀ := (Finset.mem_erase.mp hr).1
          rw [ho r hrc]; simp [singleQubitPauli, hrc, pauli1Mat]
        rw [hother, mul_one]
        have hzr : z = embedLogicalClean hl 1 u ↔ z q₀ = 1 := by
          rw [hiff]; exact ⟨fun h => h.2, fun h => ⟨ho, h⟩⟩
        rw [if_congr hzr rfl rfl]
        simp only [singleQubitPauli, ↓reduceIte, pauli1Mat, Qubit.X, embedLogicalClean,
          embedLogical_ctrl, q₀]
        rcases qubit_zero_or_one (z (lpCtrl l k)) with hz | hz <;> simp [hz]
      · have hother : (∏ r ∈ Finset.univ.erase q₀,
              pauli1Mat (singleQubitPauli q₀ .X r) (z r) (embedLogicalClean hl 0 u r)) = 0 := by
          push Not at ho; rcases ho with ⟨r, hrc, hne⟩
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrc, Finset.mem_univ r⟩) ?_
          simp [singleQubitPauli, hrc, pauli1Mat, hne]
        have hne : z ≠ embedLogicalClean hl 1 u := fun h => ho (hiff.mp h).1
        rw [hother, mul_zero, ite_eq_right hne]
    have hY0_col : ∀ (u : GaloisField 2 l) (z : QubitVec (logicalPairs l k)),
        Y₀ z (embedLogicalClean hl 0 u) = if z = embedLogicalClean hl 1 u then Complex.I else 0 := by
      intro u z
      dsimp only [Y₀]
      rw [pauliMat_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q₀)]
      have hiff : z = embedLogicalClean hl 1 u ↔
          ((∀ r : Fin (logicalPairs l k), r ≠ q₀ → z r = embedLogicalClean hl 0 u r) ∧ z q₀ = 1) := by
        constructor
        · rintro rfl
          refine ⟨fun r hr => ?_, by simp [embedLogicalClean, embedLogical_ctrl, q₀]⟩
          unfold embedLogicalClean embedLogical
          have hr0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
          simp [hr0]
        · rintro ⟨ho, hzq⟩; funext r
          by_cases hr : r = q₀
          · subst hr; simp [hzq, embedLogicalClean, embedLogical_ctrl, q₀]
          · rw [ho r hr]; unfold embedLogicalClean embedLogical
            have hr0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
            simp [hr0]
      by_cases ho : ∀ r : Fin (logicalPairs l k), r ≠ q₀ → z r = embedLogicalClean hl 0 u r
      · have hother : (∏ r ∈ Finset.univ.erase q₀,
              pauli1Mat (singleQubitPauli q₀ .Y r) (z r) (embedLogicalClean hl 0 u r)) = 1 := by
          refine Finset.prod_eq_one fun r hr => ?_
          have hrc : r ≠ q₀ := (Finset.mem_erase.mp hr).1
          rw [ho r hrc]; simp [singleQubitPauli, hrc, pauli1Mat]
        rw [hother, mul_one]
        have hzr : z = embedLogicalClean hl 1 u ↔ z q₀ = 1 := by
          rw [hiff]; exact ⟨fun h => h.2, fun h => ⟨ho, h⟩⟩
        rw [if_congr hzr rfl rfl]
        simp only [singleQubitPauli, ↓reduceIte, pauli1Mat, Qubit.Y, embedLogicalClean,
          embedLogical_ctrl, q₀]
        rcases qubit_zero_or_one (z (lpCtrl l k)) with hz | hz <;> simp [hz]
      · have hother : (∏ r ∈ Finset.univ.erase q₀,
              pauli1Mat (singleQubitPauli q₀ .Y r) (z r) (embedLogicalClean hl 0 u r)) = 0 := by
          push Not at ho; rcases ho with ⟨r, hrc, hne⟩
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrc, Finset.mem_univ r⟩) ?_
          simp [singleQubitPauli, hrc, pauli1Mat, hne]
        have hne : z ≠ embedLogicalClean hl 1 u := fun h => ho (hiff.mp h).1
        rw [hother, mul_zero, ite_eq_right hne]
    have hC0 : ∀ u z, C_j z (embedLogicalClean hl 0 u) = if z = embedLogicalClean hl 0 u then 1 else 0 :=
      fun u z => by simpa [C_j] using evalPrimListLogical_compileCtrlInvolution hl (cs j) 0 u z
    have hC1 : ∀ u v, C_j (embedLogicalClean hl 1 v) (embedLogicalClean hl 1 u) =
        (realInvolution hl (cs j)).mat v u := fun u v => by
      have h := evalPrimListLogical_compileCtrlInvolution hl (cs j) 1 u (embedLogicalClean hl 1 v)
      have hex_v : ∃ y' : GaloisField 2 l,
          embedLogicalClean (k := k) hl 1 v = embedLogicalClean (k := k) hl 1 y' := ⟨v, rfl⟩
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
        dite_eq_left hex_v] at h
      have hch : hex_v.choose = v := by
        have hs := hex_v.choose_spec
        exact (congrArg Prod.snd (embedLogicalClean_injective (k := k) hl
          (a₁ := (1, v)) (a₂ := (1, _)) hs)).symm
      simpa [C_j, hch] using h
    have hC0_adj : ∀ u z, C_jᴴ z (embedLogicalClean hl 0 u) =
        if z = embedLogicalClean hl 0 u then 1 else 0 := by
      intro u z
      have hcol := congrFun₂ hC_l z (embedLogicalClean hl 0 u)
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (embedLogicalClean hl 0 u)] at hcol
      · rw [hC0 u, ite_eq_left rfl, mul_one] at hcol; exact hcol
      · intro w _ hw; rw [hC0 u w, ite_eq_right hw, mul_zero]
      · simp
    -- Compute `e0x` entry of `C_jᴴ * Y₀ * C_j * X₀` on `e0y` (= `-i * O_j x y`):
    have ht1 : (C_jᴴ * Y₀ * C_j * X₀) e0x e0y = (-Complex.I) * (realInvolution hl (cs j)).mat x y := by
      rw [Matrix.mul_apply, Finset.sum_eq_single e1y]
      · rw [hX0_col y e1y, ite_eq_left rfl, mul_one]
        rw [Matrix.mul_apply, Finset.sum_eq_single e1x]
        · have hCY : (C_jᴴ * Y₀) e0x e1x = -Complex.I := by
            rw [Matrix.mul_apply, Finset.sum_eq_single e0x]
            · rw [show C_jᴴ e0x e0x = 1 by rw [hC0_adj x e0x, ite_eq_left rfl], one_mul]
              have hYs : Y₀ e0x e1x = star (Y₀ e1x e0x) := by
                simpa only [Y₀, Matrix.conjTranspose_apply] using (congrFun₂ (pauliMat_hermitian (singleQubitPauli q₀ .Y)) e0x e1x).symm
              rw [hYs, hY0_col x e1x, ite_eq_left rfl, Complex.star_def, Complex.conj_I]
            · intro w _ hw
              have h0 : C_jᴴ e0x w = 0 := by
                change star (C_j w e0x) = 0; rw [hC0 x w, ite_eq_right hw, star_zero]
              rw [h0, zero_mul]
            · simp
          rw [hCY, hC1 y x]
        · intro w _ hw
          have hCY0 : (C_jᴴ * Y₀) e0x w = 0 := by
            rw [Matrix.mul_apply, Finset.sum_eq_single e0x]
            · rw [show C_jᴴ e0x e0x = 1 by rw [hC0_adj x e0x, ite_eq_left rfl], one_mul]
              have hYs : Y₀ e0x w = star (Y₀ w e0x) := by
                simpa only [Y₀, Matrix.conjTranspose_apply] using (congrFun₂ (pauliMat_hermitian (singleQubitPauli q₀ .Y)) e0x w).symm
              rw [hYs, hY0_col x w, ite_eq_right hw, star_zero]
            · intro w' _ hw'
              have h0 : C_jᴴ e0x w' = 0 := by
                change star (C_j w' e0x) = 0; rw [hC0 x w', ite_eq_right hw', star_zero]
              rw [h0, zero_mul]
            · simp
          rw [hCY0, zero_mul]
        · simp
      · intro w _ hw; rw [hX0_col y w, ite_eq_right hw, mul_zero]
      · simp
    -- Compute `e0x` entry of `X₀ * (C_jᴴ * Y₀ * C_j)` on `e0y` (= `+i * O_j x y`):
    have ht2 : (X₀ * (C_jᴴ * Y₀ * C_j)) e0x e0y = Complex.I * (realInvolution hl (cs j)).mat x y := by
      have hX_row : ∀ z, X₀ e0x z = if z = e1x then 1 else 0 := fun z => by
        have hXs : X₀ e0x z = star (X₀ z e0x) := by
          simpa only [X₀, Matrix.conjTranspose_apply] using (congrFun₂ (pauliMat_hermitian (singleQubitPauli q₀ .X)) e0x z).symm
        rw [hXs, hX0_col x z]; split_ifs <;> simp
      rw [Matrix.mul_apply, Finset.sum_eq_single e1x]
      · rw [hX_row e1x, ite_eq_left rfl, one_mul]
        rw [Matrix.mul_apply, Finset.sum_eq_single e0y]
        · rw [hC0 y e0y, ite_eq_left rfl, mul_one]
          rw [Matrix.mul_apply, Finset.sum_eq_single e1y]
          · rw [hY0_col y e1y, ite_eq_left rfl]
            have hCadj : C_jᴴ e1x e1y = (realInvolution hl (cs j)).mat x y := by
              change star (C_j e1y e1x) = _
              rw [hC1 x y]
              simpa [Matrix.conjTranspose_apply] using congrFun₂ (realInvolution hl (cs j)).H x y
            rw [hCadj, mul_comm]
          · intro w _ hw; rw [hY0_col y w, ite_eq_right hw, mul_zero]
          · simp
        · intro w _ hw; rw [hC0 y w, ite_eq_right hw, mul_zero]
        · simp
      · intro w _ hw; rw [hX_row w, ite_eq_right hw, zero_mul]
      · simp
    have hV_ext : (V₀ᴴ * (C_jᴴ * Y₀ * C_j * X₀ - X₀ * (C_jᴴ * Y₀ * C_j)) * V₀) x y =
        (C_jᴴ * Y₀ * C_j * X₀ - X₀ * (C_jᴴ * Y₀ * C_j)) e0x e0y := by
      rw [Matrix.mul_apply, Finset.sum_eq_single e0y]
      · simp only [V₀, logicalNullEmb, Matrix.of_apply, e0y, ↓reduceIte, mul_one]
        rw [Matrix.mul_apply, Finset.sum_eq_single e0x]
        · simp [e0x]
        · intro w _ hw; simp [e0x, hw]
        · simp
      · intro w _ hw; simp [V₀, logicalNullEmb, e0y, hw]
      · simp
    rw [hV_ext, Matrix.sub_apply, ht1, ht2]
    ring
  have hM_eq : V₀ᴴ * (C_jᴴ * Y₀ * C_j * X₀ - X₀ * (C_jᴴ * Y₀ * C_j)) * V₀ =
      (-2 * Complex.I) • (realInvolution hl (cs j)).mat := by
    ext x y; exact hV_act x y
  unfold gradDir
  rw [MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace,
    RCLike.re_to_complex, RCLike.re_to_complex, MState.mat_M, MState.mat_M, htr_red]
  have hcyc : (ρ_in * (C_jᴴ * Y₀ * C_j * X₀ - X₀ * (C_jᴴ * Y₀ * C_j))).trace =
      ((MState.pure ψ).m * (V₀ᴴ * (C_jᴴ * Y₀ * C_j * X₀ - X₀ * (C_jᴴ * Y₀ * C_j)) * V₀)).trace := by
    dsimp only [ρ_in]
    rw [Matrix.mul_assoc V₀, Matrix.mul_assoc V₀, Matrix.trace_mul_comm V₀]
    simp only [Matrix.mul_assoc]
  rw [hcyc, hM_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc]
  have hc : (Complex.I / 2 : ℂ) * (-2 * Complex.I) = 1 := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -hI2
  rw [hc, one_mul]

end BlockAssembly

/-! ## Section 5: Repetition Elimination via Cross-Pair Swaps & Full-Pool Padding (`app_interior.tex:74–92`) -/

section RepetitionElimination

/-- Maximum dual-rail pair index touched by an occupied-to-virtual excitation generator. -/
def maxPair {m : ℕ} : OccVirExcitation m → ℕ
  | .single i a => max i.val a.val
  | .double i₁ i₂ _ a₁ a₂ _ => max (max i₁.val i₂.val) (max a₁.val a₂.val)

/-- Four cross-pair single excitations implementing `L_{BC} L_{AB}` (`app_interior.tex:76–83`). -/
def transferGates {m : ℕ} (A B C : Fin m) : List (OccVirExcitation m × ℝ) :=
  [(.single A B, Real.pi / 2), (.single B A, -(Real.pi / 2)),
   (.single B C, Real.pi / 2), (.single C B, -(Real.pi / 2))]

lemma evalExcList_transferGates {m : ℕ} (A B C : Fin m) :
    evalExcList (transferGates A B C) = crossSwapL m B C * crossSwapL m A B := by
  simp only [transferGates, evalExcList, excGate_single_cross, crossSwapL, Matrix.one_mul,
    Matrix.mul_assoc]

lemma transferGates_nodup {m : ℕ} {A B C : Fin m} (hAB : A.val < B.val) (hBC : B.val < C.val) :
    ((transferGates A B C).map Prod.fst).Nodup := by
  have h1 : A ≠ B := fun h => by subst h; omega
  have h2 : B ≠ C := fun h => by subst h; omega
  have h3 : A ≠ C := fun h => by subst h; omega
  simp [transferGates, h1, h1.symm, h2, h2.symm, h3]

lemma transferGates_maxPair {m : ℕ} {A B C : Fin m} (hAB : A.val < B.val) (hBC : B.val < C.val)
    {g : OccVirExcitation m} (hg : g ∈ (transferGates A B C).map Prod.fst) :
    maxPair g = B.val ∨ maxPair g = C.val := by
  simp only [transferGates, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp [maxPair, Nat.max_eq_right hAB.le,
    Nat.max_eq_left hAB.le, Nat.max_eq_right hBC.le, Nat.max_eq_left hBC.le]

/-- Wire-placement state tracking where each of the `m₀` logical qubits currently lives inside
    `m` physical dual-rail pairs (`m₀ + 4 * step ≤ m`), with all pairs `≥ m₀ + 4 * step` clean (`0`). -/
structure WireState (m₀ m : ℕ) where
  loc : Fin m₀ → Fin m
  bg : Fin m → Qubit
  step : ℕ
  inj : Function.Injective loc
  loc_lt : ∀ w : Fin m₀, (loc w).val < m₀ + 4 * step
  bg_zero : ∀ r : Fin m, m₀ + 4 * step ≤ r.val → bg r = 0
  bound : m₀ + 4 * step ≤ m

/-- Initial wire state placing logical wire `w` at physical pair `w` with all other pairs `0`. -/
def WireState.init (m₀ m : ℕ) (hm : m₀ ≤ m) : WireState m₀ m where
  loc := fun w => ⟨w.val, by omega⟩
  bg := fun _ => 0
  step := 0
  inj := fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)
  loc_lt := fun w => by simp [w.isLt]
  bg_zero := fun _ _ => rfl
  bound := by omega

/-- Logical-to-physical bitstring embedding for a `WireState`. -/
def embedWire {m₀ m : ℕ} (st : WireState m₀ m) (x : QubitVec m₀) : QubitVec m :=
  fun r => if h : ∃ w : Fin m₀, st.loc w = r then x h.choose else st.bg r

lemma embedWire_loc {m₀ m : ℕ} (st : WireState m₀ m) (x : QubitVec m₀) (w : Fin m₀) :
    embedWire st x (st.loc w) = x w := by
  unfold embedWire
  rw [dite_eq_left ⟨w, rfl⟩]
  congr 1
  exact st.inj (⟨w, rfl⟩ : ∃ w' : Fin m₀, st.loc w' = st.loc w).choose_spec

lemma embedWire_other {m₀ m : ℕ} (st : WireState m₀ m) (x : QubitVec m₀) (r : Fin m)
    (hr : ∀ w : Fin m₀, st.loc w ≠ r) :
    embedWire st x r = st.bg r := by
  unfold embedWire
  have hnot : ¬ ∃ w : Fin m₀, st.loc w = r := fun ⟨w, hw⟩ => hr w hw
  rw [dite_eq_right hnot]

lemma embedWire_injective {m₀ m : ℕ} (st : WireState m₀ m) :
    Function.Injective (embedWire st) := by
  intro x y h
  funext w
  have := congrFun h (st.loc w)
  simpa [embedWire_loc] using this

/-- Wire-embedding isometry `QubitVec m₀ → QubitVec m`. -/
def wireIso {m₀ m : ℕ} (st : WireState m₀ m) : Matrix (QubitVec m) (QubitVec m₀) ℂ :=
  Matrix.of fun y x => if y = embedWire st x then 1 else 0

lemma wireIso_isometry {m₀ m : ℕ} (st : WireState m₀ m) :
    (wireIso st)ᴴ * wireIso st = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, wireIso, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (embedWire st x)]
  · simp [(embedWire_injective st).eq_iff]
  · intro z _ hz; simp [hz]
  · simp

/-- Combined dual-rail + wire-placement isometry `QubitVec m₀ → QubitVec (2 * m)`. -/
def dualRailWireIso {m₀ m : ℕ} (st : WireState m₀ m) : Matrix (QubitVec (2 * m)) (QubitVec m₀) ℂ :=
  dualRailIsometry m * wireIso st

lemma dualRailWireIso_apply {m₀ m : ℕ} (st : WireState m₀ m) (y : QubitVec (2 * m)) (x : QubitVec m₀) :
    dualRailWireIso st y x = if y = dualRailCode m (embedWire st x) then 1 else 0 := by
  unfold dualRailWireIso
  rw [Matrix.mul_apply, Finset.sum_eq_single (embedWire st x)]
  · simp [dualRailIsometry, wireIso]
  · intro z _ hz; simp [wireIso, hz]
  · simp

lemma dualRailWireIso_isometry {m₀ m : ℕ} (st : WireState m₀ m) :
    (dualRailWireIso st)ᴴ * dualRailWireIso st = 1 := by
  unfold dualRailWireIso
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (dualRailIsometry m)ᴴ,
    dualRailIsometry_isometry, Matrix.one_mul, wireIso_isometry]

/-- Update a `WireState` after moving logical wire `w` from `A = st.loc w` through clean `B` to
    clean `C` (`L_{BC} L_{AB}`). -/
def WireState.moveWire {m₀ m : ℕ} (st : WireState m₀ m) (w : Fin m₀) (B C : Fin m)
    (hB : m₀ + 4 * st.step ≤ B.val) (hBC : B.val < C.val)
    (step' : ℕ) (hC_lt : C.val < m₀ + 4 * step') (_hstep_le : st.step ≤ step')
    (hbound : m₀ + 4 * step' ≤ m) : WireState m₀ m where
  loc := Function.update st.loc w C
  bg := Function.update (Function.update st.bg (st.loc w) 1) B 1
  step := step'
  inj := fun u v h => by
    by_cases hu : u = w <;> by_cases hv : v = w
    · exact hu.trans hv.symm
    · simp only [Function.update_apply, hu, hv, ↓reduceIte] at h
      have hlt := st.loc_lt v; have hv_eq := congrArg Fin.val h; omega
    · simp only [Function.update_apply, hu, hv, ↓reduceIte] at h
      have hlt := st.loc_lt u; have hu_eq := congrArg Fin.val h; omega
    · simp only [Function.update, hu, hv, ↓reduceDIte] at h
      exact st.inj h
  loc_lt := fun u => by
    by_cases hu : u = w
    · subst hu; simpa using hC_lt
    · simp only [Function.update, hu, ↓reduceDIte]
      have hlt := st.loc_lt u; omega
  bg_zero := fun r hr => by
    have hrB : r ≠ B := fun h => by subst h; omega
    have hrA : r ≠ st.loc w := fun h => by subst h; have := st.loc_lt w; omega
    simp only [Function.update, hrB, hrA, ↓reduceDIte]
    exact st.bg_zero r (by omega)
  bound := hbound

/-- Exact matrix intertwining for one two-step clean-pair transfer `L_{BC} L_{AB}`
    (direct consequence of `dual_rail_swap_transfer`). -/
lemma transfer_intertwine {m₀ m : ℕ} (st : WireState m₀ m) (w : Fin m₀) (B C : Fin m)
    (hB : m₀ + 4 * st.step ≤ B.val) (hBC : B.val < C.val)
    (step' : ℕ) (hC_lt : C.val < m₀ + 4 * step') (hstep_le : st.step ≤ step')
    (hbound : m₀ + 4 * step' ≤ m) :
    evalExcList (transferGates (st.loc w) B C) * dualRailWireIso st =
      dualRailWireIso (st.moveWire w B C hB hBC step' hC_lt hstep_le hbound) := by
  let A := st.loc w
  have hA_lt : A.val < m₀ + 4 * st.step := st.loc_lt w
  have hAB : A ≠ B := fun h => by have := congrArg Fin.val h; omega
  have hAC : A ≠ C := fun h => by have := congrArg Fin.val h; omega
  have hBC_ne : B ≠ C := fun h => by have := congrArg Fin.val h; omega
  have hB_not : ∀ u : Fin m₀, st.loc u ≠ B := fun u h => by
    have := st.loc_lt u; rw [h] at this; omega
  have hC_not : ∀ u : Fin m₀, st.loc u ≠ C := fun u h => by
    have := st.loc_lt u; rw [h] at this; omega
  rw [evalExcList_transferGates]
  ext y x
  have hcol_lhs : ((crossSwapL m B C * crossSwapL m A B) * dualRailWireIso st) y x =
      ((crossSwapL m B C * crossSwapL m A B) *ᵥ dualRailBasisVec m (embedWire st x)) y := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [dualRailWireIso_apply]; rfl
  rw [hcol_lhs, dual_rail_swap_transfer m hAB hAC hBC_ne (embedWire st x)
    (by rw [embedWire_other st x B hB_not]; exact st.bg_zero B hB)
    (by rw [embedWire_other st x C hC_not]; exact st.bg_zero C (by omega))]
  rw [dualRailWireIso_apply]
  unfold dualRailBasisVec
  congr 1; congr 1; congr 1
  funext r
  let st' := st.moveWire w B C hB hBC step' hC_lt hstep_le hbound
  by_cases hrA : r = A
  · subst r
    simp only [↓reduceIte]
    have hnot : ∀ u : Fin m₀, st'.loc u ≠ A := by
      intro u hu
      dsimp only [st', WireState.moveWire] at hu
      by_cases huw : u = w
      · subst huw; simp only [Function.update_self] at hu; exact hAC hu.symm
      · simp only [Function.update, huw, ↓reduceDIte] at hu
        exact huw (st.inj hu)
    rw [embedWire_other st' x A hnot]
    simp [st', WireState.moveWire, A, hAB]
  · by_cases hrB : r = B
    · subst r
      simp only [hrA, ↓reduceIte]
      have hnot : ∀ u : Fin m₀, st'.loc u ≠ B := by
        intro u hu
        dsimp only [st', WireState.moveWire] at hu
        by_cases huw : u = w
        · subst huw; simp only [Function.update_self] at hu; exact hBC_ne hu.symm
        · simp only [Function.update, huw, ↓reduceDIte] at hu
          exact hB_not u hu
      rw [embedWire_other st' x B hnot]
      simp [st', WireState.moveWire]
    · by_cases hrC : r = C
      · subst r
        simp only [hrA, hrB, ↓reduceIte]
        have hlocC : st'.loc w = C := by simp [st', WireState.moveWire]
        rw [show embedWire st' x C = embedWire st' x (st'.loc w) by rw [hlocC],
          embedWire_loc st' x w]
        dsimp only [A]
        rw [embedWire_loc st x w]
      · simp only [hrA, hrB, hrC, ↓reduceIte]
        by_cases hex : ∃ u : Fin m₀, st.loc u = r
        · rcases hex with ⟨u, hu⟩
          have huw : u ≠ w := fun h => by subst h; exact hrA hu.symm
          have hu' : st'.loc u = r := by simp [st', WireState.moveWire, huw, hu]
          rw [← hu, embedWire_loc st x u, hu, ← hu', embedWire_loc st' x u]
        · push Not at hex
          have hnot' : ∀ u : Fin m₀, st'.loc u ≠ r := by
            intro u hu
            dsimp only [st', WireState.moveWire] at hu
            by_cases huw : u = w
            · subst huw; simp only [Function.update_self] at hu; exact hrC hu.symm
            · simp only [Function.update, huw, ↓reduceDIte] at hu; exact hex u hu
          rw [embedWire_other st x r hex, embedWire_other st' x r hnot']
          simp [st', WireState.moveWire, A, hrA, hrB]

/-- Intertwining a single-pair Pauli operator through `wireIso st`. -/
private lemma singleQubitPauli_wireIso {m₀ m : ℕ} (st : WireState m₀ m) (r : Fin m₀) (p : Pauli1) :
    pauliMat (singleQubitPauli (st.loc r) p) * wireIso st =
      wireIso st * pauliMat (singleQubitPauli r p) := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (embedWire st x)]
  · simp only [wireIso, Matrix.of_apply, ↓reduceIte, mul_one]
    rw [Matrix.mul_apply, pauliMat_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (st.loc r))]
    have hother_big : (∏ k ∈ Finset.univ.erase (st.loc r),
          pauli1Mat (singleQubitPauli (st.loc r) p k) (y k) (embedWire st x k)) =
        if ∀ k : Fin m, k ≠ st.loc r → y k = embedWire st x k then 1 else 0 := by
      by_cases ho : ∀ k : Fin m, k ≠ st.loc r → y k = embedWire st x k
      · rw [ite_eq_left ho]
        refine Finset.prod_eq_one fun k hk => ?_
        have hkr : k ≠ st.loc r := (Finset.mem_erase.mp hk).1
        rw [ho k hkr]; simp [singleQubitPauli, hkr, pauli1Mat]
      · rw [ite_eq_right ho]
        push Not at ho; rcases ho with ⟨k, hkr, hne⟩
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ k⟩) ?_
        simp [singleQubitPauli, hkr, pauli1Mat, hne]
    rw [hother_big]
    by_cases ho : ∀ k : Fin m, k ≠ st.loc r → y k = embedWire st x k
    · rw [ite_eq_left ho, mul_one]
      let x' : QubitVec m₀ := Function.update x r (y (st.loc r))
      have hy_eq : y = embedWire st x' := by
        funext k
        by_cases hk : k = st.loc r
        · subst hk; rw [embedWire_loc]; simp [x']
        · rw [ho k hk]
          by_cases hex : ∃ w : Fin m₀, st.loc w = k
          · rcases hex with ⟨w, hw⟩
            have hwr : w ≠ r := fun h => by subst h; exact hk hw.symm
            rw [← hw, embedWire_loc, embedWire_loc]; simp [x', hwr]
          · push Not at hex; rw [embedWire_other st x k hex, embedWire_other st x' k hex]
      rw [Finset.sum_eq_single x']
      · dsimp only [wireIso, Matrix.of_apply]
        rw [hy_eq, ite_eq_left rfl, one_mul, pauliMat_apply,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
        have hother_sm : (∏ w ∈ Finset.univ.erase r,
              pauli1Mat (singleQubitPauli r p w) (x' w) (x w)) = 1 := by
          refine Finset.prod_eq_one fun w hw => ?_
          have hwr : w ≠ r := (Finset.mem_erase.mp hw).1
          have hxw : x' w = x w := Function.update_of_ne hwr _ x
          rw [hxw]; simp [singleQubitPauli, hwr, pauli1Mat]
        rw [hother_sm, mul_one]
        simp [singleQubitPauli, x', embedWire_loc]
      · intro z _ hz
        dsimp only [wireIso, Matrix.of_apply]
        rw [hy_eq, ite_eq_right (fun h => hz ((embedWire_injective st h).symm)), zero_mul]
      · simp
    · rw [ite_eq_right ho, mul_zero]
      symm; refine Finset.sum_eq_zero fun z _ => ?_
      dsimp only [wireIso, Matrix.of_apply]
      by_cases hyz : y = embedWire st z
      · subst hyz
        have hne_r : ∃ w : Fin m₀, w ≠ r ∧ z w ≠ x w := by
          by_contra hall; push Not at hall
          apply ho; intro k hk
          by_cases hex : ∃ w : Fin m₀, st.loc w = k
          · rcases hex with ⟨w, hw⟩
            have hwr : w ≠ r := fun h => by subst h; exact hk hw.symm
            rw [← hw, embedWire_loc, embedWire_loc, hall w hwr]
          · push Not at hex; rw [embedWire_other st z k hex, embedWire_other st x k hex]
        rcases hne_r with ⟨w, hwr, hzw⟩
        rw [ite_eq_left rfl, one_mul, pauliMat_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
        simp [singleQubitPauli, hwr, pauli1Mat, hzw]
      · rw [ite_eq_right hyz, zero_mul]
  · intro z _ hz; simp [wireIso, hz]
  · simp

private lemma twoQubitPauli_wireIso {m₀ m : ℕ} (st : WireState m₀ m)
    {r s : Fin m₀} (hrs : r ≠ s) (p q : Pauli1) :
    pauliMat (twoQubitPauli (st.loc r) p (st.loc s) q) * wireIso st =
      wireIso st * pauliMat (twoQubitPauli r p s q) := by
  have hmul : ∀ {n : ℕ} (a b : Fin n) (hab : a ≠ b) (p' q' : Pauli1),
      pauliMat (twoQubitPauli a p' b q') =
        pauliMat (singleQubitPauli a p') * pauliMat (singleQubitPauli b q') := by
    intro n a b hab p' q'; ext u v
    rw [pauliMat_mul_apply, pauliMat_apply]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hka : k = a
    · subst hka; simp [singleQubitPauli, twoQubitPauli, hab, pauli1Mat]
    · by_cases hkb : k = b
      · subst hkb; simp [singleQubitPauli, twoQubitPauli, hka, pauli1Mat]
      · simp [singleQubitPauli, twoQubitPauli, hka, hkb, pauli1Mat]
  rw [hmul (st.loc r) (st.loc s) (fun h => hrs (st.inj h)), hmul r s hrs,
    Matrix.mul_assoc, singleQubitPauli_wireIso st s q, ← Matrix.mul_assoc,
    singleQubitPauli_wireIso st r p, Matrix.mul_assoc]

/-- Intertwining a diagonal single excitation gate `S_{loc r}` through `dualRailWireIso st`. -/
lemma single_wire_intertwine {m₀ m : ℕ} (st : WireState m₀ m) (r : Fin m₀) (θ : ℝ) :
    excGate (.single (st.loc r) (st.loc r)) θ * dualRailWireIso st =
      dualRailWireIso st * evalPrimLogical (.primSingle r θ) := by
  have hH : (excHerm (.single (st.loc r) (st.loc r))).mat * dualRailWireIso st =
      dualRailWireIso st * (pauliHerm (singleQubitPauli r .Y)).mat := by
    unfold dualRailWireIso
    rw [← Matrix.mul_assoc]
    have h1 : (excHerm (.single (st.loc r) (st.loc r))).mat * dualRailIsometry m =
        dualRailIsometry m * pauliMat (singleQubitPauli (st.loc r) .Y) := by
      change (Complex.I • excGen (.single (st.loc r) (st.loc r))) * dualRailIsometry m = _
      rw [excGen_single_diag, Matrix.smul_mul, (dual_rail_excitation_gates m).1 (st.loc r),
        Matrix.mul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [h1, Matrix.mul_assoc, singleQubitPauli_wireIso, ← Matrix.mul_assoc]
    rfl
  exact unitaryEvol_intertwine _ _ (dualRailWireIso st) hH θ

/-- Intertwining a diagonal double excitation gate `D_{loc r, loc s}` through `dualRailWireIso st`. -/
lemma double_wire_intertwine {m₀ m : ℕ} (st : WireState m₀ m)
    {r s : Fin m₀} (hrs : r < s) (hloc : st.loc r < st.loc s) (θ : ℝ) :
    excGate (.double (st.loc r) (st.loc s) hloc (st.loc r) (st.loc s) hloc) θ * dualRailWireIso st =
      dualRailWireIso st * evalPrimLogical (.primDouble r s hrs θ) := by
  have hrs_ne : r ≠ s := ne_of_lt hrs
  have hloc_ne : st.loc r ≠ st.loc s := ne_of_lt hloc
  have hH : (excHerm (.double (st.loc r) (st.loc s) hloc (st.loc r) (st.loc s) hloc)).mat *
        dualRailWireIso st =
      dualRailWireIso st *
        ((1 / 2 : ℝ) • (pauliHerm (twoQubitPauli r .Y s .X) +
          pauliHerm (twoQubitPauli r .X s .Y))).mat := by
    unfold dualRailWireIso
    rw [← Matrix.mul_assoc]
    have h1 : (excHerm (.double (st.loc r) (st.loc s) hloc (st.loc r) (st.loc s) hloc)).mat *
          dualRailIsometry m =
        dualRailIsometry m * ((1 / 2 : ℂ) •
          (pauliMat (twoQubitPauli (st.loc r) .Y (st.loc s) .X) +
            pauliMat (twoQubitPauli (st.loc r) .X (st.loc s) .Y))) := by
      change (Complex.I • excGen (.double (st.loc r) (st.loc s) hloc (st.loc r) (st.loc s) hloc)) *
        dualRailIsometry m = _
      rw [excGen_double_diag hloc, Matrix.smul_mul, (dual_rail_excitation_gates m).2.1 _ _ hloc_ne,
        Matrix.mul_smul, smul_smul]
      have hsc : Complex.I * -(Complex.I / 2 : ℂ) = (1 / 2 : ℂ) := by
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination -(1 / 2 : ℂ) * hI2
      rw [hsc, Matrix.mul_smul]
    rw [h1, Matrix.mul_assoc, Matrix.smul_mul, Matrix.add_mul,
      twoQubitPauli_wireIso st hrs_ne .Y .X, twoQubitPauli_wireIso st hrs_ne .X .Y,
      ← Matrix.mul_add, ← Matrix.mul_smul, ← Matrix.mul_assoc]
    congr 1
    rw [HermitianMat.mat_smul, HermitianMat.mat_add, pauliHerm_mat, pauliHerm_mat]
    ext u v; simp [Complex.real_smul]; ring
  exact unitaryEvol_intertwine _ _ (dualRailWireIso st) hH θ

/-- Compile ONE `DualRailPrim m₀` gate into repetition-free excitation gates using 4 fresh pairs
    `[m₀ + 4 * st.step, m₀ + 4 * st.step + 4)`. -/
def elimRepsStep {m₀ m : ℕ} (st : WireState m₀ m) (g : DualRailPrim m₀)
    (hroom : m₀ + 4 * (st.step + 1) ≤ m) :
    List (OccVirExcitation m × ℝ) × WireState m₀ m :=
  match g with
  | .primSingle r θ =>
      let B : Fin m := ⟨m₀ + 4 * st.step, by omega⟩
      let C : Fin m := ⟨m₀ + 4 * st.step + 1, by omega⟩
      let st' := st.moveWire r B C (by dsimp [B]; omega) (by dsimp [B, C]; omega)
        (st.step + 1) (by dsimp [C]; omega) (by omega) hroom
      (transferGates (st.loc r) B C ++ [(.single C C, θ)], st')
  | .primDouble r s _ θ =>
      let B₁ : Fin m := ⟨m₀ + 4 * st.step, by omega⟩
      let C₁ : Fin m := ⟨m₀ + 4 * st.step + 1, by omega⟩
      let B₂ : Fin m := ⟨m₀ + 4 * st.step + 2, by omega⟩
      let C₂ : Fin m := ⟨m₀ + 4 * st.step + 3, by omega⟩
      let st₁ := st.moveWire r B₁ C₁ (by dsimp [B₁]; omega) (by dsimp [B₁, C₁]; omega)
        (st.step + 1) (by dsimp [C₁]; omega) (by omega) hroom
      let st₂ : WireState m₀ m :=
        { loc := Function.update st₁.loc s C₂
          bg := Function.update (Function.update st₁.bg (st₁.loc s) 1) B₂ 1
          step := st.step + 1
          inj := fun u v h => by
            by_cases hu : u = s <;> by_cases hv : v = s
            · exact hu.trans hv.symm
            · simp only [Function.update_apply, hu, hv, ↓reduceIte] at h
              have hlt : (st₁.loc v).val ≤ m₀ + 4 * st.step + 1 := by
                dsimp only [st₁, WireState.moveWire]
                by_cases hvr : v = r
                · subst hvr; simp [C₁]
                · simp only [Function.update, hvr, ↓reduceDIte]
                  have := st.loc_lt v; omega
              have hval := congrArg Fin.val h; dsimp [C₂] at hval; omega
            · simp only [Function.update_apply, hu, hv, ↓reduceIte] at h
              have hlt : (st₁.loc u).val ≤ m₀ + 4 * st.step + 1 := by
                dsimp only [st₁, WireState.moveWire]
                by_cases hur : u = r
                · subst hur; simp [C₁]
                · simp only [Function.update, hur, ↓reduceDIte]
                  have := st.loc_lt u; omega
              have hval := congrArg Fin.val h; dsimp [C₂] at hval; omega
            · simp only [Function.update, hu, hv, ↓reduceDIte] at h
              exact st₁.inj h
          loc_lt := fun u => by
            by_cases hu : u = s
            · subst hu; simp [C₂]; omega
            · simp only [Function.update, hu, ↓reduceDIte]; exact st₁.loc_lt u
          bg_zero := fun q hq => by
            have hqB : q ≠ B₂ := fun h => by subst h; dsimp [B₂] at hq; omega
            have hqA : q ≠ st₁.loc s := fun h => by
              subst h
              have hlt : (st₁.loc s).val < m₀ + 4 * (st.step + 1) := st₁.loc_lt s
              omega
            simp only [Function.update, hqB, hqA, ↓reduceDIte]
            exact st₁.bg_zero q hq
          bound := hroom }
      let hC12 : C₁ < C₂ := by change C₁.val < C₂.val; dsimp [C₁, C₂]; omega
      (transferGates (st.loc r) B₁ C₁ ++ transferGates (st₁.loc s) B₂ C₂ ++
        [(.double C₁ C₂ hC12 C₁ C₂ hC12, θ)], st₂)

lemma elimRepsStep_props {m₀ m : ℕ} (st : WireState m₀ m) (g : DualRailPrim m₀)
    (hroom : m₀ + 4 * (st.step + 1) ≤ m) :
    let res := elimRepsStep st g hroom
    res.2.step = st.step + 1 ∧
    1 ≤ res.1.length ∧ res.1.length ≤ 9 ∧
    (res.1.map Prod.fst).Nodup ∧
    (∀ e ∈ res.1.map Prod.fst, m₀ + 4 * st.step ≤ maxPair e ∧ maxPair e < m₀ + 4 * (st.step + 1)) ∧
    evalExcList res.1 * dualRailWireIso st = dualRailWireIso res.2 * evalPrimLogical g := by
  cases g with
  | primSingle r θ =>
      dsimp only [elimRepsStep]
      let B : Fin m := ⟨m₀ + 4 * st.step, by omega⟩
      let C : Fin m := ⟨m₀ + 4 * st.step + 1, by omega⟩
      let st' := st.moveWire r B C (by dsimp [B]; omega) (by dsimp [B, C]; omega)
        (st.step + 1) (by dsimp [C]; omega) (by omega) hroom
      have hAB : (st.loc r).val < B.val := by have := st.loc_lt r; dsimp [B]; omega
      have hBC : B.val < C.val := by dsimp [B, C]; omega
      refine ⟨rfl, by simp [transferGates], by simp [transferGates], ?_, ?_, ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨transferGates_nodup hAB hBC, by simp, fun e₁ he₁ e₂ he₂ heq => ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at he₂
        subst he₂; subst heq
        simp only [transferGates, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at he₁
        rcases he₁ with h | h | h | h <;>
          (injection h with h1 h2; have := congrArg Fin.val h1; have := congrArg Fin.val h2;
           dsimp [B, C] at *; omega)
      · intro e he
        rw [List.map_append, List.mem_append] at he
        rcases he with he | he
        · rcases transferGates_maxPair hAB hBC he with hm | hm <;>
            (rw [hm]; dsimp [B, C]; omega)
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at he
          subst he; simp only [maxPair]; omega
      · rw [evalExcList_append, Matrix.mul_assoc,
          transfer_intertwine st r B C (by dsimp [B]; omega) (by dsimp [B, C]; omega)
            (st.step + 1) (by dsimp [C]; omega) (by omega) hroom]
        have hlocC : st'.loc r = C := by simp [st', WireState.moveWire]
        have he1 : evalExcList [(.single C C, θ)] = excGate (.single (st'.loc r) (st'.loc r)) θ := by
          simp [evalExcList, hlocC]
        rw [he1]
        exact single_wire_intertwine st' r θ
  | primDouble r s hrs θ =>
      dsimp only [elimRepsStep]
      let B₁ : Fin m := ⟨m₀ + 4 * st.step, by omega⟩
      let C₁ : Fin m := ⟨m₀ + 4 * st.step + 1, by omega⟩
      let B₂ : Fin m := ⟨m₀ + 4 * st.step + 2, by omega⟩
      let C₂ : Fin m := ⟨m₀ + 4 * st.step + 3, by omega⟩
      let st₁ := st.moveWire r B₁ C₁ (by dsimp [B₁]; omega) (by dsimp [B₁, C₁]; omega)
        (st.step + 1) (by dsimp [C₁]; omega) (by omega) hroom
      have hrs_ne : r ≠ s := ne_of_lt hrs
      have hst1_s : st₁.loc s = st.loc s := by simp [st₁, WireState.moveWire, hrs_ne.symm]
      have hAB1 : (st.loc r).val < B₁.val := by have := st.loc_lt r; dsimp [B₁]; omega
      have hBC1 : B₁.val < C₁.val := by dsimp [B₁, C₁]; omega
      have hAB2 : (st₁.loc s).val < B₂.val := by rw [hst1_s]; have := st.loc_lt s; dsimp [B₂]; omega
      have hBC2 : B₂.val < C₂.val := by dsimp [B₂, C₂]; omega
      have hC12 : C₁ < C₂ := by change C₁.val < C₂.val; dsimp [C₁, C₂]; omega
      refine ⟨rfl, by simp [transferGates], by simp [transferGates], ?_, ?_, ?_⟩
      · rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append]
        refine ⟨⟨transferGates_nodup hAB1 hBC1, transferGates_nodup hAB2 hBC2,
          fun e₁ he₁ e₂ he₂ heq => ?_⟩, by simp, fun e₁ he₁ e₂ he₂ heq => ?_⟩
        · subst heq
          rcases transferGates_maxPair hAB1 hBC1 he₁ with h1 | h1 <;>
            rcases transferGates_maxPair hAB2 hBC2 he₂ with h2 | h2 <;>
            (dsimp [B₁, C₁, B₂, C₂] at h1 h2; omega)
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at he₂
          subst he₂; subst heq
          rw [List.mem_append] at he₁
          rcases he₁ with he₁ | he₁ <;>
            (simp only [transferGates, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
              or_false] at he₁; rcases he₁ with h | h | h | h <;> cases h)
      · intro e he
        rw [List.map_append, List.map_append, List.mem_append, List.mem_append] at he
        rcases he with (he | he) | he
        · rcases transferGates_maxPair hAB1 hBC1 he with hm | hm <;> (rw [hm]; dsimp [B₁, C₁]; omega)
        · rcases transferGates_maxPair hAB2 hBC2 he with hm | hm <;> (rw [hm]; dsimp [B₂, C₂]; omega)
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at he
          subst he; simp only [maxPair, C₁, C₂, Nat.max_eq_right hC12.le]; omega
      · -- First transfer `r -> C₁`, then transfer `s -> C₂`, then apply `double C₁ C₂`:
        rw [evalExcList_append, evalExcList_append, Matrix.mul_assoc, Matrix.mul_assoc,
          transfer_intertwine st r B₁ C₁ (by dsimp [B₁]; omega) (by dsimp [B₁, C₁]; omega)
            (st.step + 1) (by dsimp [C₁]; omega) (by omega) hroom]
        -- Second transfer on `st₁` (using `dual_rail_swap_transfer` directly since `B₂, C₂` are clean in `st₁`):
        let st₂ := (elimRepsStep st (.primDouble r s hrs θ) hroom).2
        have htr2 : evalExcList (transferGates (st₁.loc s) B₂ C₂) * dualRailWireIso st₁ =
            dualRailWireIso st₂ := by
          have hA2_lt : (st₁.loc s).val < m₀ + 4 * st.step := by rw [hst1_s]; exact st.loc_lt s
          have hAB2' : st₁.loc s ≠ B₂ := fun h => by have := congrArg Fin.val h; dsimp [B₂] at this; omega
          have hAC2' : st₁.loc s ≠ C₂ := fun h => by have := congrArg Fin.val h; dsimp [C₂] at this; omega
          have hBC2' : B₂ ≠ C₂ := fun h => by have := congrArg Fin.val h; dsimp [B₂, C₂] at this; omega
          have hB2_not : ∀ u : Fin m₀, st₁.loc u ≠ B₂ := fun u hu => by
            dsimp only [st₁, WireState.moveWire] at hu
            by_cases hur : u = r
            · subst hur; simp only [Function.update_self] at hu
              have := congrArg Fin.val hu; dsimp [C₁, B₂] at this; omega
            · simp only [Function.update, hur, ↓reduceDIte] at hu
              have := st.loc_lt u; rw [hu] at this; dsimp [B₂] at this; omega
          have hC2_not : ∀ u : Fin m₀, st₁.loc u ≠ C₂ := fun u hu => by
            dsimp only [st₁, WireState.moveWire] at hu
            by_cases hur : u = r
            · subst hur; simp only [Function.update_self] at hu
              have := congrArg Fin.val hu; dsimp [C₁, C₂] at this; omega
            · simp only [Function.update, hur, ↓reduceDIte] at hu
              have := st.loc_lt u; rw [hu] at this; dsimp [C₂] at this; omega
          have hbgB2 : st₁.bg B₂ = 0 := by
            dsimp only [st₁, WireState.moveWire]
            have h1 : B₂ ≠ B₁ := fun h => by have := congrArg Fin.val h; dsimp [B₁, B₂] at this; omega
            have h2 : B₂ ≠ st.loc r := fun h => by
              have := st.loc_lt r; rw [← h] at this; dsimp [B₂] at this; omega
            simp only [Function.update, h1, h2, ↓reduceDIte]
            exact st.bg_zero B₂ (by dsimp [B₂]; omega)
          have hbgC2 : st₁.bg C₂ = 0 := by
            dsimp only [st₁, WireState.moveWire]
            have h1 : C₂ ≠ B₁ := fun h => by have := congrArg Fin.val h; dsimp [B₁, C₂] at this; omega
            have h2 : C₂ ≠ st.loc r := fun h => by
              have := st.loc_lt r; rw [← h] at this; dsimp [C₂] at this; omega
            simp only [Function.update, h1, h2, ↓reduceDIte]
            exact st.bg_zero C₂ (by dsimp [C₂]; omega)
          have hst2_loc : st₂.loc = Function.update st₁.loc s C₂ := rfl
          have hst2_bg : st₂.bg = Function.update (Function.update st₁.bg (st₁.loc s) 1) B₂ 1 := rfl
          rw [evalExcList_transferGates]
          ext y x
          have hcol : ((crossSwapL m B₂ C₂ * crossSwapL m (st₁.loc s) B₂) * dualRailWireIso st₁) y x =
              ((crossSwapL m B₂ C₂ * crossSwapL m (st₁.loc s) B₂) *ᵥ
                dualRailBasisVec m (embedWire st₁ x)) y := by
            rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [dualRailWireIso_apply]; rfl
          rw [hcol, dual_rail_swap_transfer m hAB2' hAC2' hBC2' (embedWire st₁ x)
            (by rw [embedWire_other st₁ x B₂ hB2_not]; exact hbgB2)
            (by rw [embedWire_other st₁ x C₂ hC2_not]; exact hbgC2),
            dualRailWireIso_apply]
          unfold dualRailBasisVec
          congr 1; congr 1; congr 1
          funext q
          by_cases hqA : q = st₁.loc s
          · subst q; simp only [↓reduceIte]
            have hnot : ∀ u : Fin m₀, st₂.loc u ≠ st₁.loc s := by
              intro u hu
              rw [hst2_loc] at hu
              by_cases hus : u = s
              · subst hus; simp only [Function.update_self] at hu; exact hAC2' hu.symm
              · simp only [Function.update_apply, hus, ↓reduceIte] at hu; exact hus (st₁.inj hu)
            rw [embedWire_other st₂ x (st₁.loc s) hnot, hst2_bg]
            simp [hAB2']
          · by_cases hqB : q = B₂
            · subst q; simp only [hqA, ↓reduceIte]
              have hnot : ∀ u : Fin m₀, st₂.loc u ≠ B₂ := by
                intro u hu
                rw [hst2_loc] at hu
                by_cases hus : u = s
                · subst hus; simp only [Function.update_self] at hu; exact hBC2' hu.symm
                · simp only [Function.update_apply, hus, ↓reduceIte] at hu; exact hB2_not u hu
              rw [embedWire_other st₂ x B₂ hnot, hst2_bg]
              simp
            · by_cases hqC : q = C₂
              · subst q; simp only [hqA, hqB, ↓reduceIte]
                have hloc : st₂.loc s = C₂ := by rw [hst2_loc]; simp
                rw [← hloc, embedWire_loc st₂ x s, embedWire_loc st₁ x s]
              · simp only [hqA, hqB, hqC, ↓reduceIte]
                by_cases hex : ∃ u : Fin m₀, st₁.loc u = q
                · rcases hex with ⟨u, hu⟩
                  have hus : u ≠ s := fun h => by subst h; exact hqA hu.symm
                  have hu' : st₂.loc u = q := by rw [hst2_loc]; simp [hus, hu]
                  rw [← hu, embedWire_loc st₁ x u, hu, ← hu', embedWire_loc st₂ x u]
                · push Not at hex
                  have hnot' : ∀ u : Fin m₀, st₂.loc u ≠ q := by
                    intro u hu
                    rw [hst2_loc] at hu
                    by_cases hus : u = s
                    · subst hus; simp only [Function.update_self] at hu; exact hqC hu.symm
                    · simp only [Function.update_apply, hus, ↓reduceIte] at hu; exact hex u hu
                  rw [embedWire_other st₁ x q hex, embedWire_other st₂ x q hnot', hst2_bg]
                  simp [hqA, hqB]
        rw [htr2]
        have hlocr : st₂.loc r = C₁ := by simp [st₂, elimRepsStep, WireState.moveWire, hrs_ne, C₁]
        have hlocs : st₂.loc s = C₂ := by simp [st₂, elimRepsStep, C₂]
        have hloc_lt : st₂.loc r < st₂.loc s := by rw [hlocr, hlocs]; exact hC12
        have hgate_eq : evalExcList [(.double C₁ C₂ hC12 C₁ C₂ hC12, θ)] =
            excGate (.double (st₂.loc r) (st₂.loc s) hloc_lt (st₂.loc r) (st₂.loc s) hloc_lt) θ := by
          simp only [evalExcList, Matrix.one_mul]
          congr 1; simp only [hlocr, hlocs]
        rw [hgate_eq]
        exact double_wire_intertwine st₂ hrs hloc_lt θ

/-- Compile a full list of dual-rail primitives into a repetition-free excitation circuit. -/
def elimRepsAux {m₀ m : ℕ} (st : WireState m₀ m) :
    (L : List (DualRailPrim m₀)) → m₀ + 4 * (st.step + L.length) ≤ m →
    List (OccVirExcitation m × ℝ) × WireState m₀ m
  | [], _ => ([], st)
  | g :: gs, hroom =>
      let r1 := elimRepsStep st g (by simp only [List.length_cons] at hroom; omega)
      have hstep1 : r1.2.step = st.step + 1 := (elimRepsStep_props st g _).1
      let r2 := elimRepsAux r1.2 gs (by simp only [List.length_cons] at hroom; omega)
      (r1.1 ++ r2.1, r2.2)

lemma elimRepsAux_props {m₀ m : ℕ} :
    ∀ (L : List (DualRailPrim m₀)) (st : WireState m₀ m)
      (hroom : m₀ + 4 * (st.step + L.length) ≤ m),
      let res := elimRepsAux st L hroom
      res.2.step = st.step + L.length ∧
      L.length ≤ res.1.length ∧ res.1.length ≤ 9 * L.length ∧
      (res.1.map Prod.fst).Nodup ∧
      (∀ e ∈ res.1.map Prod.fst,
        m₀ + 4 * st.step ≤ maxPair e ∧ maxPair e < m₀ + 4 * (st.step + L.length)) ∧
      evalExcList res.1 * dualRailWireIso st = dualRailWireIso res.2 * evalPrimListLogical L
  | [], st, _ => by
      simp [elimRepsAux, evalExcList, evalPrimListLogical]
  | g :: gs, st, hroom => by
      dsimp only [elimRepsAux]
      have hp1 := elimRepsStep_props st g (by simp only [List.length_cons] at hroom; omega)
      set r1 := elimRepsStep st g (by simp only [List.length_cons] at hroom; omega)
      have hp2 := elimRepsAux_props gs r1.2 (by simp only [List.length_cons] at hroom; omega)
      set r2 := elimRepsAux r1.2 gs (by simp only [List.length_cons] at hroom; omega)
      refine ⟨by simp [hp2.1, hp1.1]; omega, by simp; omega, by simp; omega, ?_, ?_, ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨hp1.2.2.2.1, hp2.2.2.2.1, fun e₁ he₁ e₂ he₂ heq => ?_⟩
        subst heq
        have hb1 := hp1.2.2.2.2.1 e₁ he₁
        have hb2 := hp2.2.2.2.2.1 e₁ he₂
        rw [hp1.1] at hb2
        omega
      · intro e he
        rw [List.map_append, List.mem_append] at he
        rcases he with he | he
        · have hb1 := hp1.2.2.2.2.1 e he
          simp only [List.length_cons]; omega
        · have hb2 := hp2.2.2.2.2.1 e he
          rw [hp1.1] at hb2
          simp only [List.length_cons]; omega
      · rw [evalExcList_append, Matrix.mul_assoc, hp1.2.2.2.2.2, ← Matrix.mul_assoc,
          hp2.2.2.2.2.2, Matrix.mul_assoc]
        rfl

lemma elimRepsAux_append {m₀ m : ℕ} :
    ∀ (L₁ L₂ : List (DualRailPrim m₀)) (st : WireState m₀ m)
      (hroom : m₀ + 4 * (st.step + (L₁ ++ L₂).length) ≤ m),
      let r1 := elimRepsAux st L₁ (by simp only [List.length_append] at hroom; omega)
      let r2 := elimRepsAux r1.2 L₂ (by
        have h1 : r1.2.step = st.step + L₁.length :=
          (elimRepsAux_props L₁ st (by simp only [List.length_append] at hroom; omega)).1
        simp only [List.length_append] at hroom; omega)
      elimRepsAux st (L₁ ++ L₂) hroom = (r1.1 ++ r2.1, r2.2)
  | [], L₂, st, hroom => by simp [elimRepsAux]
  | g :: gs, L₂, st, hroom => by
      dsimp only [List.cons_append, elimRepsAux]
      have hih := elimRepsAux_append gs L₂
        (elimRepsStep st g (by simp only [List.length_append, List.length_cons] at hroom; omega)).2
        (by
          have h1 := (elimRepsStep_props st g (by simp only [List.length_append, List.length_cons] at hroom; omega)).1
          simp only [List.length_append, List.length_cons] at hroom ⊢; omega)
      rw [hih]
      ext1
      · simp [List.append_assoc]
      · rfl

/-- Exact transfer of an interior derivative at a single-pair gate through `elimRepsAux`! -/
theorem elimRepsAux_single_interiorDeriv {m₀ m : ℕ} (st : WireState m₀ m)
    (L : List (DualRailPrim m₀)) (hroom : m₀ + 4 * (st.step + L.length) ≤ m)
    (q₀ r : Fin m₀) (θ : ℝ) (idx : Fin L.length) (hget : L[idx.val] = .primSingle r θ) :
    let res := elimRepsAux st L hroom
    let H_final : HermitianMat (QubitVec (2 * m)) ℂ :=
      (1 / 2 : ℝ) • pauliHerm (singleQubitPauli (occMode m (res.2.loc q₀)) .Z)
    let H_log : HermitianMat (QubitVec m₀) ℂ :=
      (-(1 / 2 : ℝ)) • pauliHerm (singleQubitPauli q₀ .Z)
    ∃ idx' : Fin res.1.length, ∀ ϕ_out : Ket (QubitVec m₀),
      let ρ_out_fermi : MState (QubitVec (2 * m)) :=
        { M := mkHermMat (dualRailWireIso res.2 * (MState.pure ϕ_out).m * (dualRailWireIso res.2)ᴴ) (by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              mstate_m_conjTranspose, Matrix.mul_assoc])
          nonneg := by
            rw [HermitianMat.zero_le_iff]
            exact (MState.pure ϕ_out).psd.mul_mul_conjTranspose_same (dualRailWireIso res.2)
          tr := by
            rw [HermitianMat.trace_eq_re_trace, mkHermMat_mat, Matrix.trace_mul_comm (dualRailWireIso res.2 * _),
              ← Matrix.mul_assoc, dualRailWireIso_isometry, Matrix.one_mul]
            simp }
      interiorDeriv res.1 H_final ρ_out_fermi idx' =
        gradDir H_log (MState.pure ϕ_out)
          ((2 : ℝ) • unitaryConjHerm (evalPrimListLogical (L.drop (idx.val + 1)))
            (pauliHerm (singleQubitPauli r .Y))) := by
  intro res H_final H_log
  have hsplit : L = L.take idx.val ++ [.primSingle r θ] ++ L.drop (idx.val + 1) := by
    have ht := List.take_append_drop idx.val L
    have hd : L.drop idx.val = L[idx.val] :: L.drop (idx.val + 1) := List.drop_eq_getElem_cons idx.isLt
    rw [hget] at hd
    rw [hd] at ht
    simpa [List.append_assoc] using ht.symm
  let L₁ := L.take idx.val
  let L₂ := L.drop (idx.val + 1)
  have hlen12 : L₁.length + 1 + L₂.length = L.length := by
    have h := congrArg List.length hsplit
    simp only [List.length_append, List.length_singleton] at h
    exact h.symm
  have hroom1 : m₀ + 4 * (st.step + L₁.length) ≤ m := by omega
  let r1 := elimRepsAux st L₁ hroom1
  have hst1_step : r1.2.step = st.step + L₁.length := (elimRepsAux_props L₁ st hroom1).1
  have hroom_mid : m₀ + 4 * (r1.2.step + 1) ≤ m := by omega
  let r_mid := elimRepsStep r1.2 (.primSingle r θ) hroom_mid
  have hst_mid_step : r_mid.2.step = r1.2.step + 1 := (elimRepsStep_props r1.2 (.primSingle r θ) hroom_mid).1
  have hroom2 : m₀ + 4 * (r_mid.2.step + L₂.length) ≤ m := by omega
  let r2 := elimRepsAux r_mid.2 L₂ hroom2
  have hres_eq : res = (r1.1 ++ r_mid.1 ++ r2.1, r2.2) := by
    have hsplit' : L = L₁ ++ (DualRailPrim.primSingle r θ :: L₂) := by
      simpa [L₁, L₂, List.append_assoc] using hsplit
    have hroom_sp : m₀ + 4 * (st.step + (L₁ ++ (DualRailPrim.primSingle r θ :: L₂)).length) ≤ m := by
      rw [← hsplit']; exact hroom
    have h1 := elimRepsAux_append L₁ (DualRailPrim.primSingle r θ :: L₂) st hroom_sp
    have hres_sp : res = elimRepsAux st (L₁ ++ (DualRailPrim.primSingle r θ :: L₂)) hroom_sp := by
      dsimp only [res]; congr 1
    rw [hres_sp, h1]
    simp only [elimRepsAux, r1, r_mid, r2, List.append_assoc]
  -- Extract the exact position of `(.single C C, θ)` inside `r_mid.1`:
  let C : Fin m := ⟨m₀ + 4 * r1.2.step + 1, by omega⟩
  have hrmid_eq : r_mid.1 = transferGates (r1.2.loc r) ⟨m₀ + 4 * r1.2.step, by omega⟩ C ++
      [(.single C C, θ)] := rfl
  have hrmid_loc : r_mid.2.loc r = C := by
    dsimp only [r_mid, elimRepsStep, WireState.moveWire]; simp [C]
  let pos : ℕ := r1.1.length + 4
  have hpos_lt : pos < res.1.length := by
    rw [congrArg Prod.fst hres_eq, hrmid_eq]
    simp [pos, transferGates]
  refine ⟨⟨pos, hpos_lt⟩, fun ϕ_out => ?_⟩
  intro ρ_out_fermi
  have hget_res : res.1[pos] = (.single C C, θ) := by
    have heq := congrArg Prod.fst hres_eq
    have hlen_pre : (r1.1 ++ transferGates (r1.2.loc r) ⟨m₀ + 4 * r1.2.step, by omega⟩ C).length = pos := by
      simp [pos, transferGates]
    have heq' : res.1 = (r1.1 ++ transferGates (r1.2.loc r) ⟨m₀ + 4 * r1.2.step, by omega⟩ C) ++
        (.single C C, θ) :: r2.1 := by
      rw [heq, hrmid_eq]; simp [List.append_assoc]
    conv_lhs => simp only [heq']
    rw [List.getElem_append_right (by omega)]
    simp [hlen_pre]
  have hdrop_res : res.1.drop (pos + 1) = r2.1 := by
    have heq := congrArg Prod.fst hres_eq
    have hlen_pre : (r1.1 ++ r_mid.1).length = pos + 1 := by
      rw [hrmid_eq]; simp [pos, transferGates]
    rw [heq, List.drop_append, hlen_pre, Nat.sub_self, List.drop_eq_nil_of_le (by omega),
      List.nil_append, List.drop_zero]
  -- Intertwining of `H_final`, suffix `W_fermi = evalExcList r2.1`, and generator `excHerm (.single C C)`:
  let V_out := dualRailWireIso res.2
  let V_mid := dualRailWireIso r_mid.2
  let W_fermi := evalExcList r2.1
  let W_log := evalPrimListLogical L₂
  have hV_out_eq : V_out = dualRailWireIso r2.2 := by dsimp only [V_out]; rw [congrArg Prod.snd hres_eq]
  have hW_int : W_fermi * V_mid = V_out * W_log := by
    rw [hV_out_eq]
    exact (elimRepsAux_props L₂ r_mid.2 hroom2).2.2.2.2.2
  have hW_int_adj : V_outᴴ * W_fermi = W_log * V_midᴴ := by
    have h := congrArg Matrix.conjTranspose hW_int
    simp only [Matrix.conjTranspose_mul] at h
    have hW_f_u : W_fermi * W_fermiᴴ = 1 := by
      have hu := (Matrix.mem_unitaryGroup_iff).mp (evalExcList_unitary r2.1)
      rwa [Matrix.star_eq_conjTranspose] at hu
    have hW_l_u : W_logᴴ * W_log = 1 := by
      have hu := (Matrix.mem_unitaryGroup_iff').mp (evalPrimListLogical_unitary L₂)
      rwa [Matrix.star_eq_conjTranspose] at hu
    calc V_outᴴ * W_fermi
        = W_log * (W_logᴴ * V_outᴴ) * W_fermi := by
          rw [← Matrix.mul_assoc W_log, show W_log * W_logᴴ = 1 by
            have hu := (Matrix.mem_unitaryGroup_iff).mp (evalPrimListLogical_unitary L₂)
            rwa [Matrix.star_eq_conjTranspose] at hu, Matrix.one_mul]
      _ = W_log * (V_midᴴ * W_fermiᴴ) * W_fermi := by rw [← h]
      _ = W_log * V_midᴴ := by rw [Matrix.mul_assoc W_log, Matrix.mul_assoc V_midᴴ,
          show W_fermiᴴ * W_fermi = 1 by
            have hu := (Matrix.mem_unitaryGroup_iff').mp (evalExcList_unitary r2.1)
            rwa [Matrix.star_eq_conjTranspose] at hu, Matrix.mul_one]
  have hGen_int : (excHerm (.single C C)).mat * V_mid =
      V_mid * (pauliHerm (singleQubitPauli r .Y)).mat := by
    rw [← hrmid_loc]
    dsimp only [V_mid, dualRailWireIso]
    rw [← Matrix.mul_assoc]
    have h1 : (excHerm (.single (r_mid.2.loc r) (r_mid.2.loc r))).mat * dualRailIsometry m =
        dualRailIsometry m * pauliMat (singleQubitPauli (r_mid.2.loc r) .Y) := by
      change (Complex.I • excGen (.single (r_mid.2.loc r) (r_mid.2.loc r))) * dualRailIsometry m = _
      rw [excGen_single_diag, Matrix.smul_mul, (dual_rail_excitation_gates m).1 _,
        Matrix.mul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [h1, Matrix.mul_assoc, singleQubitPauli_wireIso, ← Matrix.mul_assoc]; rfl
  have hH_int : H_final.mat * V_out = V_out * H_log.mat := by
    have hZ_code : pauliMat (singleQubitPauli (occMode m (res.2.loc q₀)) .Z) * V_out =
        V_out * (-pauliMat (singleQubitPauli q₀ .Z)) := by
      ext y x
      rw [Matrix.mul_apply, Finset.sum_eq_single (dualRailCode m (embedWire res.2 x))]
      · dsimp only [V_out]
        rw [dualRailWireIso_apply, ite_eq_left rfl, mul_one, pauliMat_singleZ_apply,
          Matrix.mul_apply, Finset.sum_eq_single x]
        · rw [dualRailWireIso_apply, Matrix.neg_apply, pauliMat_singleZ_apply, ite_eq_left rfl]
          rw [dualRailCode_occ, embedWire_loc]
          by_cases hy : y = dualRailCode m (embedWire res.2 x)
          · rw [ite_eq_left hy, ite_eq_left hy, one_mul]
            rcases qubit_zero_or_one (x q₀) with hx0 | hx0 <;> simp [hx0]
          · simp [hy]
        · intro z _ hz; rw [Matrix.neg_apply, pauliMat_singleZ_apply, ite_eq_right hz,
            neg_zero, mul_zero]
        · simp
      · intro z _ hz; dsimp only [V_out]; rw [dualRailWireIso_apply, ite_eq_right hz, mul_zero]
      · simp
    change ((1 / 2 : ℝ) • pauliHerm (singleQubitPauli (occMode m (res.2.loc q₀)) .Z)).mat * V_out =
      V_out * ((-(1 / 2 : ℝ)) • pauliHerm (singleQubitPauli q₀ .Z)).mat
    rw [HermitianMat.mat_smul, HermitianMat.mat_smul, pauliHerm_mat, pauliHerm_mat]
    have h1 : (((1 / 2 : ℝ) : ℂ) • pauliMat (singleQubitPauli (occMode m (res.2.loc q₀)) .Z)) * V_out =
        V_out * (((-(1 / 2 : ℝ)) : ℂ) • pauliMat (singleQubitPauli q₀ .Z)) := by
      rw [Matrix.smul_mul, hZ_code, Matrix.mul_neg, Matrix.mul_smul, smul_neg, ← neg_smul,
        ← Complex.ofReal_neg]
    ext y x
    have h1' := congrFun₂ h1 y x
    simpa [Matrix.mul_apply, Complex.real_smul] using h1'
  have hD_int : ((2 : ℝ) • unitaryConjHerm W_fermi (excHerm (.single C C))).mat * V_out =
      V_out * ((2 : ℝ) • unitaryConjHerm W_log (pauliHerm (singleQubitPauli r .Y))).mat := by
    simp only [HermitianMat.mat_smul, unitaryConjHerm_mat]
    have hinner : (W_fermi * (excHerm (.single C C)).mat * W_fermiᴴ) * V_out =
        V_out * (W_log * (pauliHerm (singleQubitPauli r .Y)).mat * W_logᴴ) := by
      have hW_int_r : W_fermiᴴ * V_out = V_mid * W_logᴴ := by
        have h := congrArg Matrix.conjTranspose hW_int_adj
        simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
      calc (W_fermi * (excHerm (.single C C)).mat * W_fermiᴴ) * V_out
          = W_fermi * (excHerm (.single C C)).mat * (W_fermiᴴ * V_out) := by simp only [Matrix.mul_assoc]
        _ = W_fermi * ((excHerm (.single C C)).mat * V_mid) * W_logᴴ := by
            rw [hW_int_r]; simp only [Matrix.mul_assoc]
        _ = (W_fermi * V_mid) * (pauliHerm (singleQubitPauli r .Y)).mat * W_logᴴ := by
            rw [hGen_int]; simp only [Matrix.mul_assoc]
        _ = V_out * (W_log * (pauliHerm (singleQubitPauli r .Y)).mat * W_logᴴ) := by
            rw [hW_int]; simp only [Matrix.mul_assoc]
    have hsm : ((2 : ℂ) • (W_fermi * (excHerm (.single C C)).mat * W_fermiᴴ)) * V_out =
        V_out * ((2 : ℂ) • (W_log * (pauliHerm (singleQubitPauli r .Y)).mat * W_logᴴ)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, hinner]
    simpa [Complex.real_smul] using hsm
  unfold interiorDeriv gradDir
  rw [hget_res, hdrop_res]
  rw [MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace,
    RCLike.re_to_complex, RCLike.re_to_complex, MState.mat_M, MState.mat_M, hermCommutator_mat,
    hermCommutator_mat]
  congr 1
  change ((V_out * (MState.pure ϕ_out).m * V_outᴴ) *
      ((Complex.I / 2 : ℂ) •
        (((2 : ℝ) • unitaryConjHerm W_fermi (excHerm (.single C C))).mat * H_final.mat -
          H_final.mat * ((2 : ℝ) • unitaryConjHerm W_fermi (excHerm (.single C C))).mat))).trace = _
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  congr 1
  let A_f := ((2 : ℝ) • unitaryConjHerm W_fermi (excHerm (.single C C))).mat * H_final.mat -
    H_final.mat * ((2 : ℝ) • unitaryConjHerm W_fermi (excHerm (.single C C))).mat
  let A_l := ((2 : ℝ) • unitaryConjHerm W_log (pauliHerm (singleQubitPauli r .Y))).mat * H_log.mat -
    H_log.mat * ((2 : ℝ) • unitaryConjHerm W_log (pauliHerm (singleQubitPauli r .Y))).mat
  have hcomm_int : A_f * V_out = V_out * A_l := by
    dsimp only [A_f, A_l]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hH_int, ← Matrix.mul_assoc, hD_int,
      Matrix.mul_assoc, Matrix.mul_assoc H_final.mat, hD_int, ← Matrix.mul_assoc H_final.mat,
      hH_int, Matrix.mul_assoc]
  change (V_out * (MState.pure ϕ_out).m * V_outᴴ * A_f).trace = ((MState.pure ϕ_out).m * A_l).trace
  calc (V_out * (MState.pure ϕ_out).m * V_outᴴ * A_f).trace
      = (V_out * ((MState.pure ϕ_out).m * V_outᴴ * A_f)).trace := by simp only [Matrix.mul_assoc]
    _ = (((MState.pure ϕ_out).m * V_outᴴ * A_f) * V_out).trace := Matrix.trace_mul_comm _ _
    _ = ((MState.pure ϕ_out).m * V_outᴴ * (A_f * V_out)).trace := by simp only [Matrix.mul_assoc]
    _ = ((MState.pure ϕ_out).m * (V_outᴴ * V_out) * A_l).trace := by
        rw [hcomm_int]; simp only [Matrix.mul_assoc]
    _ = ((MState.pure ϕ_out).m * A_l).trace := by
        rw [show V_outᴴ * V_out = 1 from dualRailWireIso_isometry res.2, Matrix.mul_one]

/-- Append every unused generator in `OccVirExcitation m` at angle `0` so the full pool is used
    **exact once** (`app_interior.tex:30–31, 90`). -/
def padFullPool {m : ℕ} (L : List (OccVirExcitation m × ℝ)) :
    List (OccVirExcitation m × ℝ) :=
  L ++ ((Finset.univ : Finset (OccVirExcitation m)).toList.filter
    (fun g => g ∉ L.map Prod.fst)).map (fun g => (g, (0 : ℝ)))

lemma padFullPool_nodup {m : ℕ} (L : List (OccVirExcitation m × ℝ))
    (hnd : (L.map Prod.fst).Nodup) :
    ((padFullPool L).map Prod.fst).Nodup := by
  unfold padFullPool
  rw [List.map_append, List.map_map]
  have hcomp : (Prod.fst ∘ fun g : OccVirExcitation m => (g, (0 : ℝ))) = id := rfl
  rw [hcomp, List.map_id, List.nodup_append]
  refine ⟨hnd, (Finset.nodup_toList _).filter _, fun a ha b hb heq => ?_⟩
  subst heq
  simp only [List.mem_filter, decide_eq_true_eq] at hb
  exact hb.2 ha

lemma padFullPool_complete {m : ℕ} (L : List (OccVirExcitation m × ℝ))
    (g : OccVirExcitation m) :
    g ∈ (padFullPool L).map Prod.fst := by
  unfold padFullPool
  rw [List.map_append, List.map_map]
  have hcomp : (Prod.fst ∘ fun g : OccVirExcitation m => (g, (0 : ℝ))) = id := rfl
  rw [hcomp, List.map_id, List.mem_append]
  by_cases hg : g ∈ L.map Prod.fst
  · exact Or.inl hg
  · right
    simp only [List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
    exact hg

lemma padFullPool_length {m : ℕ} (L : List (OccVirExcitation m × ℝ))
    (hnd : (L.map Prod.fst).Nodup) :
    (padFullPool L).length = Fintype.card (OccVirExcitation m) := by
  have h1 : (padFullPool L).length = ((padFullPool L).map Prod.fst).length := by simp
  rw [h1]
  have hnd' := padFullPool_nodup L hnd
  rw [← List.toFinset_card_of_nodup hnd']
  have htoF : ((padFullPool L).map Prod.fst).toFinset = Finset.univ := by
    ext g; simp [padFullPool_complete L g]
  rw [htoF, Finset.card_univ]

lemma interiorDeriv_padFullPool {m : ℕ} (L : List (OccVirExcitation m × ℝ))
    (H : HermitianMat (QubitVec (2 * m)) ℂ) (ρ_out : MState (QubitVec (2 * m)))
    (k : Fin L.length) :
    let k' : Fin (padFullPool L).length := ⟨k.val, by unfold padFullPool; simp; omega⟩
    interiorDeriv (padFullPool L) H ρ_out k' = interiorDeriv L H ρ_out k := by
  refine interiorDeriv_append_zeros L _ (fun x hx => ?_) H ρ_out k
  simp only [List.mem_map] at hx
  rcases hx with ⟨_, _, rfl⟩
  rfl

end RepetitionElimination

/-! ## Section 6: Batch-Preserving Isometry Pullback & Corollary J.1 (`cor:interior`) -/

section CorInterior

/-- Tensor power `V^{⊗ k}` of an isometry `V : Matrix d_big d_small ℂ`. -/
def isometryTensor {d_big d_small : Type} [Fintype d_big] [DecidableEq d_big]
    [Fintype d_small] [DecidableEq d_small] (k : ℕ) (V : Matrix d_big d_small ℂ) :
    Matrix (Fin k → d_big) (Fin k → d_small) ℂ :=
  Matrix.of fun x y => ∏ i : Fin k, V (x i) (y i)

lemma isometryTensor_isometry {d_big d_small : Type} [Fintype d_big] [DecidableEq d_big]
    [Fintype d_small] [DecidableEq d_small] (k : ℕ) (V : Matrix d_big d_small ℂ)
    (hV : Vᴴ * V = 1) :
    (isometryTensor k V)ᴴ * isometryTensor k V = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isometryTensor, Matrix.of_apply,
    star_prod, ← Finset.prod_mul_distrib, Matrix.one_apply]
  rw [← Fintype.prod_sum (fun i z => star (V z (x i)) * V z (y i))]
  have hcol : ∀ i : Fin k, (∑ z : d_big, star (V z (x i)) * V z (y i)) =
      if x i = y i then 1 else 0 := fun i => by
    have h := congrFun₂ hV (x i) (y i)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp_rw [hcol]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    have hex : ∃ i : Fin k, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Lift an `MState d_small` through an isometry `V : Matrix d_big d_small ℂ`. -/
def isometryLiftMState {d_big d_small : Type} [Fintype d_big] [DecidableEq d_big]
    [Fintype d_small] [DecidableEq d_small] (V : Matrix d_big d_small ℂ)
    (hV : Vᴴ * V = 1) (σ : MState d_small) : MState d_big where
  M := mkHermMat (V * σ.m * Vᴴ) (by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      mstate_m_conjTranspose, Matrix.mul_assoc])
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    exact σ.psd.mul_mul_conjTranspose_same V
  tr := by
    rw [HermitianMat.trace_eq_re_trace, mkHermMat_mat, Matrix.trace_mul_comm (V * σ.m), ← Matrix.mul_assoc,
      hV, Matrix.one_mul]
    simp

/-- Lift a `Ket d_small` through an isometry `V : Matrix d_big d_small ℂ`. -/
def isometryLiftKet {d_big d_small : Type} [Fintype d_big] [DecidableEq d_big]
    [Fintype d_small] [DecidableEq d_small] (V : Matrix d_big d_small ℂ)
    (hV : Vᴴ * V = 1) (ψ : Ket d_small) : Ket d_big where
  vec := V *ᵥ ψ.vec
  normalized' := by
    have hnorm : ∑ x : d_big, ‖(V *ᵥ ψ.vec) x‖ ^ 2 =
        ((∑ x : d_big, star ((V *ᵥ ψ.vec) x) * (V *ᵥ ψ.vec) x)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hsum : (∑ x : d_big, star ((V *ᵥ ψ.vec) x) * (V *ᵥ ψ.vec) x) =
        ∑ y : d_small, star (ψ.vec y) * ψ.vec y := by
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      trans (∑ a : d_small, ∑ b : d_small,
          star (ψ.vec b) * ψ.vec a * ∑ x : d_big, star (V x b) * V x a)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · have h1 := congrFun₂ hV a a
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
          rw [h1, mul_one]
        · intro b _ hb
          have h0 := congrFun₂ hV b a
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
            ite_eq_right hb] at h0
          rw [h0, mul_zero]
        · simp
    rw [hnorm, hsum, Complex.re_sum]
    have hψ := ψ.normalized'
    rw [← hψ]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma isometryLiftMState_pure {d_big d_small : Type} [Fintype d_big] [DecidableEq d_big]
    [Fintype d_small] [DecidableEq d_small] (V : Matrix d_big d_small ℂ)
    (hV : Vᴴ * V = 1) (ψ : Ket d_small) :
    isometryLiftMState V hV (MState.pure ψ) = MState.pure (isometryLiftKet V hV ψ) := by
  ext1; ext1; ext x y
  change (V * (MState.pure ψ).m * Vᴴ) x y = (V *ᵥ ψ.vec) x * star ((V *ᵥ ψ.vec) y)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
    star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  change V x a * (ψ.vec a * star (ψ.vec b)) * star (V y b) =
    V x a * ψ.vec a * (star (ψ.vec b) * star (V y b))
  ring

/-- Pull back a `k`-copy POVM on `d_big` through an isometry `V : Matrix d_big d_small ℂ`. -/
def isometryPullbackPOVM {d_big d_small : Type} [Fintype d_big] [DecidableEq d_big]
    [Fintype d_small] [DecidableEq d_small] {m : ℕ} (k : ℕ)
    (V : Matrix d_big d_small ℂ) (hV : Vᴴ * V = 1)
    (Λ : POVM (Fin m) (Fin k → d_big)) : POVM (Fin m) (Fin k → d_small) where
  mats := fun y =>
    let K := isometryTensor k V
    mkHermMat (Kᴴ * (Λ.mats y).mat * K) (by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hermitian_mat_conjTranspose, Matrix.mul_assoc])
  nonneg := fun y => by
    dsimp only
    rw [HermitianMat.zero_le_iff]
    exact (HermitianMat.zero_le_iff.mp (Λ.nonneg y)).conjTranspose_mul_mul_same (isometryTensor k V)
  normalized := by
    apply HermitianMat.ext
    dsimp only
    rw [HermitianMat.mat_finset_sum]
    change ∑ y : Fin m, (isometryTensor k V)ᴴ * (Λ.mats y).mat * isometryTensor k V = 1
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← HermitianMat.mat_finset_sum, Λ.normalized]
    change (isometryTensor k V)ᴴ * 1 * isometryTensor k V = 1
    rw [Matrix.mul_one, isometryTensor_isometry k V hV]

lemma isometryPullbackPOVM_measure {d_big d_small : Type} [Fintype d_big] [DecidableEq d_big]
    [Fintype d_small] [DecidableEq d_small] {m : ℕ} (k : ℕ)
    (V : Matrix d_big d_small ℂ) (hV : Vᴴ * V = 1)
    (Λ : POVM (Fin m) (Fin k → d_big)) (σ : MState d_small) (y : Fin m) :
    ((isometryPullbackPOVM k V hV Λ).measure (σ ⊗ᴹ^ k) y : ℝ) =
      (Λ.measure ((isometryLiftMState V hV σ) ⊗ᴹ^ k) y : ℝ) := by
  let K := isometryTensor k V
  have hpow : K * (σ ⊗ᴹ^ k).m * Kᴴ = ((isometryLiftMState V hV σ) ⊗ᴹ^ k).m := by
    ext x z
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, K, isometryTensor, Matrix.of_apply,
      MState.npow, MState.piProd, MState.m, Matrix.piProd, star_prod, isometryLiftMState]
    change ∑ b : Fin k → d_small,
        (∑ a : Fin k → d_small, (∏ i, V (x i) (a i)) * (∏ i, σ.m (a i) (b i))) *
          (∏ i, star (V (z i) (b i))) =
      ∏ i : Fin k, (V * σ.m * Vᴴ) (x i) (z i)
    have hprod_rhs : ∀ i : Fin k, (V * σ.m * Vᴴ) (x i) (z i) =
        ∑ b : d_small, (∑ a : d_small, V (x i) a * σ.m a b) * star (V (z i) b) := fun i => by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp_rw [hprod_rhs]
    rw [Fintype.prod_sum (fun (i : Fin k) (b : d_small) =>
      (∑ a : d_small, V (x i) a * σ.m a b) * star (V (z i) b))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.prod_mul_distrib,
      Fintype.prod_sum (fun (i : Fin k) (a : d_small) => V (x i) a * σ.m a (b i))]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Finset.prod_mul_distrib.symm
  change ⟪(isometryPullbackPOVM k V hV Λ).mats y, (σ ⊗ᴹ^ k).M⟫ =
    ⟪Λ.mats y, ((isometryLiftMState V hV σ) ⊗ᴹ^ k).M⟫
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex,
    RCLike.re_to_complex, MState.mat_M, MState.mat_M, ← hpow]
  congr 1
  change (Kᴴ * (Λ.mats y).mat * K * (σ ⊗ᴹ^ k).m).trace =
    ((Λ.mats y).mat * (K * (σ ⊗ᴹ^ k).m * Kᴴ)).trace
  rw [Matrix.mul_assoc Kᴴ, Matrix.mul_assoc Kᴴ, Matrix.trace_mul_comm Kᴴ]
  simp only [Matrix.mul_assoc]

/-- Pull back an adaptive batch-`B` protocol on `d_big` through an isometry `V : Matrix d_big d_small ℂ`,
    preserving batch size `B`, transcript type, outcome probabilities, and expected copies! -/
def isometryPullbackProtocol {d_big d_small Out : Type} [Fintype d_big] [DecidableEq d_big]
    [Fintype d_small] [DecidableEq d_small] {B : ℕ}
    (V : Matrix d_big d_small ℂ) (hV : Vᴴ * V = 1) :
    AdaptiveBatchProtocol d_big Out B → AdaptiveBatchProtocol d_small Out B
  | .halt out => .halt out
  | .step k hk m hm Λ next =>
      .step k hk m hm (isometryPullbackPOVM k V hV Λ) (fun y => isometryPullbackProtocol V hV (next y))

def isometryPullbackTranscriptEquiv {d_big d_small Out : Type} [Fintype d_big] [DecidableEq d_big]
    [Fintype d_small] [DecidableEq d_small] {B : ℕ}
    (V : Matrix d_big d_small ℂ) (hV : Vᴴ * V = 1) :
    ∀ P : AdaptiveBatchProtocol d_big Out B,
      AdaptiveBatchProtocol.Transcript P ≃
        AdaptiveBatchProtocol.Transcript (isometryPullbackProtocol V hV P)
  | .halt _ => Equiv.refl PUnit
  | .step _ _ _ _ _ next =>
      Equiv.sigmaCongrRight fun y => isometryPullbackTranscriptEquiv V hV (next y)

lemma isometryPullbackProtocol_copies {d_big d_small Out : Type} [Fintype d_big] [DecidableEq d_big]
    [Fintype d_small] [DecidableEq d_small] {B : ℕ}
    (V : Matrix d_big d_small ℂ) (hV : Vᴴ * V = 1) :
    ∀ (P : AdaptiveBatchProtocol d_big Out B) (τ : AdaptiveBatchProtocol.Transcript P),
      AdaptiveBatchProtocol.transcriptCopies (isometryPullbackTranscriptEquiv V hV P τ) =
        AdaptiveBatchProtocol.transcriptCopies τ
  | .halt _, PUnit.unit => rfl
  | .step _ _ _ _ _ next, ⟨y, τ'⟩ => by
      change _ + AdaptiveBatchProtocol.transcriptCopies (isometryPullbackTranscriptEquiv V hV (next y) τ') =
        _ + AdaptiveBatchProtocol.transcriptCopies τ'
      rw [isometryPullbackProtocol_copies V hV (next y) τ']

lemma isometryPullbackProtocol_out {d_big d_small Out : Type} [Fintype d_big] [DecidableEq d_big]
    [Fintype d_small] [DecidableEq d_small] {B : ℕ}
    (V : Matrix d_big d_small ℂ) (hV : Vᴴ * V = 1) :
    ∀ (P : AdaptiveBatchProtocol d_big Out B) (τ : AdaptiveBatchProtocol.Transcript P),
      AdaptiveBatchProtocol.transcriptOut (isometryPullbackTranscriptEquiv V hV P τ) =
        AdaptiveBatchProtocol.transcriptOut τ
  | .halt _, PUnit.unit => rfl
  | .step _ _ _ _ _ next, ⟨y, τ'⟩ => isometryPullbackProtocol_out V hV (next y) τ'

lemma isometryPullbackProtocol_law {d_big d_small Out : Type} [Fintype d_big] [DecidableEq d_big]
    [Fintype d_small] [DecidableEq d_small] {B : ℕ}
    (V : Matrix d_big d_small ℂ) (hV : Vᴴ * V = 1) (σ : MState d_small) :
    ∀ (P : AdaptiveBatchProtocol d_big Out B) (τ : AdaptiveBatchProtocol.Transcript P),
      (AdaptiveBatchProtocol.transcriptLaw (isometryPullbackProtocol V hV P)
          (AdaptiveBatchProtocol.iidSupply σ) (isometryPullbackTranscriptEquiv V hV P τ) : ℝ) =
        (AdaptiveBatchProtocol.transcriptLaw P
          (AdaptiveBatchProtocol.iidSupply (isometryLiftMState V hV σ)) τ : ℝ)
  | .halt _, PUnit.unit => rfl
  | .step k hk m hm Λ next, ⟨y, τ'⟩ => by
      change ((isometryPullbackPOVM k V hV Λ).measure (σ ⊗ᴹ^ k) y : ℝ) *
          (AdaptiveBatchProtocol.transcriptLaw (isometryPullbackProtocol V hV (next y))
            (AdaptiveBatchProtocol.iidSupply σ) (isometryPullbackTranscriptEquiv V hV (next y) τ') : ℝ) =
        (Λ.measure ((isometryLiftMState V hV σ) ⊗ᴹ^ k) y : ℝ) *
          (AdaptiveBatchProtocol.transcriptLaw (next y)
            (AdaptiveBatchProtocol.iidSupply (isometryLiftMState V hV σ)) τ' : ℝ)
      rw [isometryPullbackPOVM_measure, isometryPullbackProtocol_law V hV σ (next y) τ']

lemma isometryPullbackProtocol_event_and_copies {d_big d_small Out : Type}
    [Fintype d_big] [DecidableEq d_big] [Fintype d_small] [DecidableEq d_small] {B : ℕ}
    (V : Matrix d_big d_small ℂ) (hV : Vᴴ * V = 1)
    (P : AdaptiveBatchProtocol d_big Out B) (σ : MState d_small) :
    (∀ (E : Out → Prop) [DecidablePred E],
      probEvent (AdaptiveBatchProtocol.transcriptLaw (isometryPullbackProtocol V hV P)
          (AdaptiveBatchProtocol.iidSupply σ))
        (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw P
          (AdaptiveBatchProtocol.iidSupply (isometryLiftMState V hV σ)))
        (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ))) ∧
    AdaptiveBatchProtocol.expectedCopies (isometryPullbackProtocol V hV P) σ =
      AdaptiveBatchProtocol.expectedCopies P (isometryLiftMState V hV σ) := by
  let e := isometryPullbackTranscriptEquiv V hV P
  constructor
  · intro E _
    rw [probEvent_eq_expect, probEvent_eq_expect]
    unfold probExpect
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun τ _ => ?_
    dsimp only [e]
    rw [isometryPullbackProtocol_law V hV σ P τ, isometryPullbackProtocol_out V hV P τ]
  · unfold AdaptiveBatchProtocol.expectedCopies AdaptiveBatchProtocol.expectedCopiesSupply probExpect
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun τ _ => ?_
    dsimp only [e]
    rw [isometryPullbackProtocol_law V hV σ P τ, isometryPullbackProtocol_copies V hV P τ]

/-- Post-process the classical output of an adaptive batch protocol without changing its batch size,
    transcripts, or copy count. -/
def mapProtocolOut {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ} (f : Out₁ → Out₂) :
    AdaptiveBatchProtocol d Out₁ B → AdaptiveBatchProtocol d Out₂ B
  | .halt out => .halt (f out)
  | .step k hk m hm Λ next => .step k hk m hm Λ (fun y => mapProtocolOut f (next y))

def mapProtocolOutTranscriptEquiv {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (f : Out₁ → Out₂) :
    ∀ P : AdaptiveBatchProtocol d Out₁ B,
      AdaptiveBatchProtocol.Transcript P ≃ AdaptiveBatchProtocol.Transcript (mapProtocolOut f P)
  | .halt _ => Equiv.refl PUnit
  | .step _ _ _ _ _ next => Equiv.sigmaCongrRight fun y => mapProtocolOutTranscriptEquiv f (next y)

lemma mapProtocolOut_copies {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (f : Out₁ → Out₂) :
    ∀ (P : AdaptiveBatchProtocol d Out₁ B) (τ : AdaptiveBatchProtocol.Transcript P),
      AdaptiveBatchProtocol.transcriptCopies (mapProtocolOutTranscriptEquiv f P τ) =
        AdaptiveBatchProtocol.transcriptCopies τ
  | .halt _, PUnit.unit => rfl
  | .step _ _ _ _ _ next, ⟨y, τ'⟩ => by
      change _ + AdaptiveBatchProtocol.transcriptCopies (mapProtocolOutTranscriptEquiv f (next y) τ') =
        _ + AdaptiveBatchProtocol.transcriptCopies τ'
      rw [mapProtocolOut_copies f (next y) τ']

lemma mapProtocolOut_out {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (f : Out₁ → Out₂) :
    ∀ (P : AdaptiveBatchProtocol d Out₁ B) (τ : AdaptiveBatchProtocol.Transcript P),
      AdaptiveBatchProtocol.transcriptOut (mapProtocolOutTranscriptEquiv f P τ) =
        f (AdaptiveBatchProtocol.transcriptOut τ)
  | .halt _, PUnit.unit => rfl
  | .step _ _ _ _ _ next, ⟨y, τ'⟩ => mapProtocolOut_out f (next y) τ'

lemma mapProtocolOut_law {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (f : Out₁ → Out₂) (s : AdaptiveBatchProtocol.BatchSupply d B) :
    ∀ (P : AdaptiveBatchProtocol d Out₁ B) (τ : AdaptiveBatchProtocol.Transcript P),
      (AdaptiveBatchProtocol.transcriptLaw (mapProtocolOut f P) s
          (mapProtocolOutTranscriptEquiv f P τ) : ℝ) =
        (AdaptiveBatchProtocol.transcriptLaw P s τ : ℝ)
  | .halt _, PUnit.unit => rfl
  | .step k hk m hm Λ next, ⟨y, τ'⟩ => by
      change (Λ.measure (s k hk) y : ℝ) *
          (AdaptiveBatchProtocol.transcriptLaw (mapProtocolOut f (next y)) s
            (mapProtocolOutTranscriptEquiv f (next y) τ') : ℝ) =
        (Λ.measure (s k hk) y : ℝ) * (AdaptiveBatchProtocol.transcriptLaw (next y) s τ' : ℝ)
      rw [mapProtocolOut_law f s (next y) τ']

lemma mapProtocolOut_event_and_copies {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (f : Out₁ → Out₂) (P : AdaptiveBatchProtocol d Out₁ B) (σ : MState d) :
    (∀ (E : Out₂ → Prop) [DecidablePred E],
      probEvent (AdaptiveBatchProtocol.transcriptLaw (mapProtocolOut f P) (AdaptiveBatchProtocol.iidSupply σ))
        (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply σ))
        (fun τ => E (f (AdaptiveBatchProtocol.transcriptOut τ)))) ∧
    AdaptiveBatchProtocol.expectedCopies (mapProtocolOut f P) σ =
      AdaptiveBatchProtocol.expectedCopies P σ := by
  let e := mapProtocolOutTranscriptEquiv f P
  constructor
  · intro E _
    rw [probEvent_eq_expect, probEvent_eq_expect]
    unfold probExpect
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun τ _ => ?_
    dsimp only [e]
    rw [mapProtocolOut_law f _ P τ, mapProtocolOut_out f P τ]
  · unfold AdaptiveBatchProtocol.expectedCopies AdaptiveBatchProtocol.expectedCopiesSupply probExpect
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun τ _ => ?_
    dsimp only [e]
    rw [mapProtocolOut_law f _ P τ, mapProtocolOut_copies f P τ]

/-- Elementary sub-polynomial bound on `Real.log x`: for any `x ≥ 1` and `q : ℕ`,
    `(Real.log x) ^ q ≤ q! * (10 * (q + 1)) ^ q * x ^ (1 / 10 : ℝ)`. -/
private lemma log_pow_le_rpow_tenth {x : ℝ} (hx : 1 ≤ x) (q : ℕ) :
    (Real.log x) ^ q ≤ (Nat.factorial q : ℝ) * ((10 * (q + 1) : ℕ) : ℝ) ^ q * x ^ (1 / 10 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  let a : ℝ := (10 * (q + 1) : ℕ)
  have ha_pos : 0 < a := by positivity
  let t : ℝ := Real.log x / a
  have ht_nn : 0 ≤ t := div_nonneg hlog_nn ha_pos.le
  have hpow_exp : t ^ q / (Nat.factorial q : ℝ) ≤ Real.exp t := by
    have hsum := Real.sum_le_exp_of_nonneg ht_nn (q + 1)
    have hmem : q ∈ Finset.range (q + 1) := Finset.mem_range.mpr (Nat.lt_succ_self q)
    exact (Finset.single_le_sum (f := fun i => t ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) hmem).trans hsum
  have hexp_le : Real.exp t ≤ x ^ (1 / 10 : ℝ) := by
    rw [Real.rpow_def_of_pos hx_pos]
    apply Real.exp_le_exp.mpr
    dsimp only [t, a]
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hlog_nn
    rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]
    have h10 : (10 : ℝ) ≤ ((10 * (q + 1) : ℕ) : ℝ) := by
      exact_mod_cast show 10 ≤ 10 * (q + 1) by omega
    linarith only [h10]
  have hfac_pos : (0 : ℝ) < (Nat.factorial q : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
  have h1 : t ^ q ≤ (Nat.factorial q : ℝ) * x ^ (1 / 10 : ℝ) := by
    have hle := hpow_exp.trans hexp_le
    rwa [div_le_iff₀ hfac_pos, mul_comm] at hle
  have hlog_eq : Real.log x = a * t := by dsimp only [t]; field_simp [ha_pos.ne']
  rw [hlog_eq, mul_pow]
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg ha_pos.le q)
  linarith only [h2, show (Nat.factorial q : ℝ) * a ^ q * x ^ (1 / 10 : ℝ) =
    a ^ q * ((Nat.factorial q : ℝ) * x ^ (1 / 10 : ℝ)) by ring]

/-- **Corollary J.1 (`cor:interior`, `app_interior.tex:22–96` — Interior Derivatives of Excitation Circuits):**
    For any polylogarithmic copy bound `C * (ln p)^q` (`C > 0`, `q : ℕ`) and any minimum circuit
    size `p_min : ℕ`, there exist:
    - `m ≥ 2` dual-rail pairs (`2 * m` spin-orbitals, half-filling `= m` particles),
    - a known 1-body Pauli objective `H_obj = (1 / 2) Z_{targetMode}` (with `λ_H = 1 / 2`),
    - an explicit repetition-free occupied-to-virtual excitation circuit `repCircuit`
      (length `p_rep ≥ p_min`, `Nodup`) AND its full-pool exact-once extension `fullCircuit`
      (length `p_full = Fintype.card (OccVirExcitation m)`, using EVERY generator in
      `OccVirExcitation m` **exact once**),
    - and a batch size `B ≥ (1 / 50) * ln p_full` (`B = Ω(log p)`),
    such that on unknown real pure trial outputs at half filling (`IsRealKet ψ_out ∧ IsHalfFilledKet ψ_out`),
    NO adaptive batch-`B` protocol can estimate all `p` interior derivatives (`interiorDeriv`,
    proved in `hasDerivAt_interiorDeriv_from_input` / `hasDerivAt_interiorDeriv_from_output` to be
    the exact partial derivatives `∂_k E(θ*)`) to error `1 / 10` with probability `≥ 2 / 3` using
    `≤ C * (ln p)^q` expected copies — for BOTH `repCircuit` AND the full-pool ordering `fullCircuit`! -/
theorem cor_interior {C : ℝ} (hC : 0 < C) (q p_min : ℕ) :
    ∃ (m : ℕ) (_hm : 2 ≤ m) (targetMode : Fin (2 * m))
      (repCircuit fullCircuit : List (OccVirExcitation m × ℝ)) (B : ℕ),
      let H_obj : HermitianMat (QubitVec (2 * m)) ℂ :=
        (1 / 2 : ℝ) • pauliHerm (singleQubitPauli targetMode .Z)
      p_min ≤ repCircuit.length ∧
      repCircuit.length ≤ fullCircuit.length ∧
      (repCircuit.map Prod.fst).Nodup ∧
      (fullCircuit.map Prod.fst).Nodup ∧
      (∀ g : OccVirExcitation m, g ∈ fullCircuit.map Prod.fst) ∧
      fullCircuit.length = Fintype.card (OccVirExcitation m) ∧
      (1 / 50 : ℝ) * Real.log (fullCircuit.length : ℝ) ≤ (B : ℝ) ∧
      (∀ (P : AdaptiveBatchProtocol (QubitVec (2 * m)) (Fin fullCircuit.length → ℝ) B),
        (∀ (ψ_out : Ket (QubitVec (2 * m))), IsRealKet ψ_out → IsHalfFilledKet ψ_out →
          (2 / 3 : ℝ) ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P
              (AdaptiveBatchProtocol.iidSupply (MState.pure ψ_out)))
            (fun τ => ∀ idx : Fin fullCircuit.length,
              |AdaptiveBatchProtocol.transcriptOut τ idx -
                interiorDeriv fullCircuit H_obj (MState.pure ψ_out) idx| ≤ 1 / 10)) →
        ∃ ψ_out : Ket (QubitVec (2 * m)), IsRealKet ψ_out ∧ IsHalfFilledKet ψ_out ∧
          C * (Real.log (fullCircuit.length : ℝ)) ^ q <
            AdaptiveBatchProtocol.expectedCopies P (MState.pure ψ_out)) ∧
      (∀ (P : AdaptiveBatchProtocol (QubitVec (2 * m)) (Fin repCircuit.length → ℝ) B),
        (∀ (ψ_out : Ket (QubitVec (2 * m))), IsRealKet ψ_out → IsHalfFilledKet ψ_out →
          (2 / 3 : ℝ) ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P
              (AdaptiveBatchProtocol.iidSupply (MState.pure ψ_out)))
            (fun τ => ∀ idx : Fin repCircuit.length,
              |AdaptiveBatchProtocol.transcriptOut τ idx -
                interiorDeriv repCircuit H_obj (MState.pure ψ_out) idx| ≤ 1 / 10)) →
        ∃ ψ_out : Ket (QubitVec (2 * m)), IsRealKet ψ_out ∧ IsHalfFilledKet ψ_out ∧
          C * (Real.log (repCircuit.length : ℝ)) ^ q <
            AdaptiveBatchProtocol.expectedCopies P (MState.pure ψ_out)) := by
  -- Choose `M` large enough that `R = M / (100 ln M) ≥ exp 100`, `p_full ≤ M^5`, `B ≥ (1/50) ln p_full`,
  -- and the `prop_weyl` real-pure lower bound strictly beats `C * (5 ln M)^q`:
  let K_poly : ℝ := C * 5 ^ q * (Nat.factorial q : ℝ) * ((10 * (q + 1) : ℕ) : ℝ) ^ q
  have hK_pos : 0 < K_poly := by positivity
  let M_thresh : ℝ := max (Real.exp 220) (max (p_min : ℝ) ((100000000 * K_poly) ^ 10 + 1))
  let M : ℕ := max 3 (Nat.ceil M_thresh)
  have hM_ge3 : 3 ≤ M := le_max_left _ _
  have hM_ge_pmin : p_min ≤ M := by
    have h1 : (p_min : ℝ) ≤ M_thresh := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : M_thresh ≤ (M : ℝ) := (Nat.le_ceil M_thresh).trans (by exact_mod_cast le_max_right 3 _)
    exact_mod_cast h1.trans h2
  have hM_ge_exp220 : Real.exp 220 ≤ (M : ℝ) :=
    (le_max_left _ _).trans ((Nat.le_ceil M_thresh).trans (by exact_mod_cast le_max_right 3 _))
  have hM_ge_K : (100000000 * K_poly) ^ 10 < (M : ℝ) := by
    have h1 : (100000000 * K_poly) ^ 10 + 1 ≤ M_thresh :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : M_thresh ≤ (M : ℝ) := (Nat.le_ceil M_thresh).trans (by exact_mod_cast le_max_right 3 _)
    linarith only [h1, h2]
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by
    have h : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge3
    linarith only [h]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_gt1]
  have hlogM_ge220 : (220 : ℝ) ≤ Real.log (M : ℝ) := by
    rw [← Real.log_exp 220]
    exact Real.log_le_log (Real.exp_pos 220) hM_ge_exp220
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith only [hlogM_ge220]
  -- Useful elementary upper bound `ln M ≤ 10 * M^(1/10)`:
  have hlogM_le_rpow : Real.log (M : ℝ) ≤ 10 * (M : ℝ) ^ (1 / 10 : ℝ) := by
    have h := log_pow_le_rpow_tenth hM_gt1.le 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h
    -- Wait: `q = 1` gives `20 * M^(1/10)`; directly use `Real.log x / 10 ≤ exp(log x / 10) = x^(1/10)`:
    have hexp : Real.log (M : ℝ) / 10 + 1 ≤ Real.exp (Real.log (M : ℝ) / 10) :=
      Real.add_one_le_exp _
    have hrpow : Real.exp (Real.log (M : ℝ) / 10) = (M : ℝ) ^ (1 / 10 : ℝ) := by
      rw [Real.rpow_def_of_pos hM_pos]; ring_nf
    rw [hrpow] at hexp
    linarith only [hexp]
  -- Set `ε = 1 / 10`, `R = M * (1/10)^2 / ln M = M / (100 ln M)`:
  let ε : ℝ := 1 / 10
  have hε0 : (0 : ℝ) < ε := by norm_num [ε]
  have hε1 : ε ≤ 1 / 4 := by norm_num [ε]
  let R : ℝ := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
  have hR_ge_Mhalf : (M : ℝ) ^ (1 / 2 : ℝ) ≤ R := by
    -- `100 * ln M ≤ 1000 * M^(1/10) ≤ M^(1/2)` since `M^(4/10) ≥ exp 88 > 1000`:
    have h1000 : (1000 : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) := by
      have hexp88 : Real.exp 88 ≤ (M : ℝ) ^ (2 / 5 : ℝ) := by
        rw [Real.rpow_def_of_pos hM_pos]
        apply Real.exp_le_exp.mpr
        linarith only [hlogM_ge220]
      have h88 : (1000 : ℝ) ≤ Real.exp 88 := by
        have h1 : (89 : ℝ) ≤ Real.exp 88 := by linarith only [Real.add_one_le_exp (88 : ℝ)]
        have h2 : Real.exp 88 = (Real.exp 22) ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h22 : (23 : ℝ) ≤ Real.exp 22 := by linarith only [Real.add_one_le_exp (22 : ℝ)]
        rw [h2]
        have hpow : (23 : ℝ) ^ 4 ≤ (Real.exp 22) ^ 4 := pow_le_pow_left₀ (by norm_num) h22 4
        nlinarith only [hpow]
      exact h88.trans hexp88
    have hdenom : 100 * Real.log (M : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : 100 * Real.log (M : ℝ) ≤ 1000 * (M : ℝ) ^ (1 / 10 : ℝ) := by
        linarith only [hlogM_le_rpow]
      have h2 : 1000 * (M : ℝ) ^ (1 / 10 : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) * (M : ℝ) ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right h1000 (Real.rpow_nonneg hM_pos.le _)
      have h3 : (M : ℝ) ^ (2 / 5 : ℝ) * (M : ℝ) ^ (1 / 10 : ℝ) = (M : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hM_pos]; norm_num
      linarith only [h1, h2, h3]
    have hM_split : (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) = (M : ℝ) := by
      rw [← Real.rpow_add hM_pos]; norm_num
    dsimp only [R, ε]
    rw [le_div_iff₀ hlogM_pos]
    have hmul := mul_le_mul_of_nonneg_left hdenom (Real.rpow_nonneg hM_pos.le (1 / 2 : ℝ))
    rw [hM_split] at hmul
    linarith only [hmul]
  have hR_ge : Real.exp 100 ≤ R := by
    have h1 : Real.exp 100 ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hM_pos]
      apply Real.exp_le_exp.mpr
      linarith only [hlogM_ge220]
    exact h1.trans hR_ge_Mhalf
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.exp_pos 100) hR_ge
  -- Invoke `prop_weyl` at `(M, ε = 1/10)`:
  obtain ⟨hl, cs, hl_le, hd_ge, hcs_props, _, hweyl_pure⟩ := prop_weyl hε0 hε1 hR_ge
  let l := Nat.clog 2 (M ^ 6)
  let B := Nat.floor (Real.log R / (360 * ε ^ 2))
  let k := 2 * B
  -- Build the logical primitive circuit, eliminate repetitions, and pad to the full pool:
  let prog := primCircuitOfList (k := k) hl cs
  let m₀ := logicalPairs l k
  let m_tot := m₀ + 4 * prog.length
  let st₀ := WireState.init m₀ m_tot (by dsimp [m_tot]; omega)
  let elimRes := elimRepsAux st₀ prog (by dsimp [m_tot, st₀, WireState.init]; omega)
  let repCircuit := elimRes.1
  let st_final := elimRes.2
  let fullCircuit := padFullPool repCircuit
  have helim := elimRepsAux_props prog st₀ (by dsimp [m_tot, m₀, l, st₀, WireState.init]; omega)
  have hrep_nodup : (repCircuit.map Prod.fst).Nodup := helim.2.2.2.1
  have hfull_nodup : (fullCircuit.map Prod.fst).Nodup := padFullPool_nodup repCircuit hrep_nodup
  have hfull_comp : ∀ g : OccVirExcitation m_tot, g ∈ fullCircuit.map Prod.fst :=
    padFullPool_complete repCircuit
  have hfull_len : fullCircuit.length = Fintype.card (OccVirExcitation m_tot) :=
    padFullPool_length repCircuit hrep_nodup
  have hrep_ge_M : M ≤ repCircuit.length :=
    (primCircuitOfList_length_ge hl cs).trans helim.2.1
  have hrep_ge_pmin : p_min ≤ repCircuit.length := hM_ge_pmin.trans hrep_ge_M
  have hrep_le_full : repCircuit.length ≤ fullCircuit.length := by
    dsimp only [fullCircuit, padFullPool]; simp
  have hm_ge2 : 2 ≤ m_tot := by dsimp [m_tot, m₀, logicalPairs]; omega
  -- Upper bound `fullCircuit.length ≤ M ^ 5` so `Real.log fullCircuit.length ≤ 5 * Real.log M`:
  have hB_le_logM : (B : ℝ) ≤ Real.log (M : ℝ) := by
    have hR_le_M : R ≤ (M : ℝ) := by
      dsimp only [R, ε]
      rw [div_le_iff₀ hlogM_pos]
      nlinarith only [hM_pos, hlogM_ge220]
    have hlogR_le : Real.log R ≤ Real.log (M : ℝ) := Real.log_le_log hR_pos hR_le_M
    have hfl : (B : ℝ) ≤ Real.log R / (360 * ε ^ 2) :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (le_trans (by linarith only [Real.add_one_le_exp (100 : ℝ)]) hR_ge)) (by positivity))
    have hden : 360 * ε ^ 2 = (36 / 10 : ℝ) := by norm_num [ε]
    rw [hden] at hfl
    linarith only [hfl, hlogR_le, hlogM_pos]
  have hm_tot_le : (m_tot : ℝ) ≤ (M : ℝ) ^ (5 / 4 : ℝ) - 1 := by
    -- Each `realInvolutionCircuit` has length `≤ 40 * 100 * (ln M)^3 = 4000 (ln M)^3`.
    let B_gate := Nat.floor (40 * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ 3)
    have hgate_le : ∀ j : Fin M, (realInvolutionCircuit hl (cs j)).length ≤ B_gate := fun j =>
      Nat.le_floor (hcs_props j).2.2.2.2.1
    have hprog_le : (prog.length : ℝ) ≤ (M : ℝ) * (188 * (B_gate : ℝ) + 1) + 1 := by
      exact_mod_cast primCircuitOfList_length_le hl cs hgate_le
    have hBgate_le : (B_gate : ℝ) ≤ 4000 * (Real.log (M : ℝ)) ^ 3 := by
      have h1 : (B_gate : ℝ) ≤ 40 * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ 3 :=
        Nat.floor_le (by positivity)
      have h2 : 40 * ε⁻¹ ^ 2 = (4000 : ℝ) := by norm_num [ε]
      linarith only [h1, h2]
    have hm0_le : (m₀ : ℝ) ≤ 100 * (Real.log (M : ℝ)) ^ 2 := by
      have hq_nat : m₀ ≤ (4 * k + 4) * l + 4 := by
        dsimp only [m₀, logicalPairs, hornerQubits]
        have hsub : 2 * l - 1 ≤ 2 * l := Nat.sub_le _ _
        linarith only [hsub]
      have hq : (m₀ : ℝ) ≤ (4 * (k : ℝ) + 4) * (l : ℝ) + 4 := by exact_mod_cast hq_nat
      have hk_le : (k : ℝ) ≤ 2 * Real.log (M : ℝ) := by
        have hk_eq : (k : ℝ) = 2 * (B : ℝ) := by dsimp only [k]; push_cast; ring
        linarith only [hk_eq, hB_le_logM]
      have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith only [hq, hk_le, hl_le, hl_nn, hk_nn, hlogM_ge220]
    have hmtot_cast : (m_tot : ℝ) = (m₀ : ℝ) + 4 * (prog.length : ℝ) := by
      dsimp only [m_tot]; push_cast; ring
    have hmtot_poly : (m_tot : ℝ) ≤ 4000000 * (M : ℝ) * (Real.log (M : ℝ)) ^ 3 := by
      have hlog2_ge : (1 : ℝ) ≤ (Real.log (M : ℝ)) ^ 2 := by nlinarith only [hlogM_ge220]
      have hlog3_ge : (Real.log (M : ℝ)) ^ 2 ≤ (Real.log (M : ℝ)) ^ 3 := by
        nlinarith only [hlog2_ge, hlogM_ge220]
      have hlog1 : (1 : ℝ) ≤ (Real.log (M : ℝ)) ^ 3 := le_trans hlog2_ge hlog3_ge
      have h1 : (prog.length : ℝ) ≤ 800000 * (M : ℝ) * (Real.log (M : ℝ)) ^ 3 := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := hM_gt1.le
        nlinarith only [hprog_le, hBgate_le, hM1, hlog1]
      have h2 : (m₀ : ℝ) ≤ 100 * (M : ℝ) * (Real.log (M : ℝ)) ^ 3 := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := hM_gt1.le
        nlinarith only [hm0_le, hM1, hlog3_ge, hlog2_ge]
      nlinarith only [hmtot_cast, h1, h2]
    -- Show `4000000 * (ln M)^3 + 1 ≤ M^(1/4)` since `M ≥ exp 220`:
    -- `(ln M)^3 ≤ 27000 * M^(1/10)` and `M^(3/20) ≥ exp 33 ≥ 20^11 > 108000000001`.
    have hlog3_le : 4000000 * (Real.log (M : ℝ)) ^ 3 + 1 ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
      have h30 : Real.log (M : ℝ) ≤ 30 * (M : ℝ) ^ (1 / 30 : ℝ) := by
        have hexp : Real.log (M : ℝ) / 30 + 1 ≤ Real.exp (Real.log (M : ℝ) / 30) :=
          Real.add_one_le_exp _
        have hrpow : Real.exp (Real.log (M : ℝ) / 30) = (M : ℝ) ^ (1 / 30 : ℝ) := by
          rw [Real.rpow_def_of_pos hM_pos]; ring_nf
        rw [hrpow] at hexp; linarith only [hexp]
      have hcub : (Real.log (M : ℝ)) ^ 3 ≤ 27000 * (M : ℝ) ^ (1 / 10 : ℝ) := by
        have hp : (Real.log (M : ℝ)) ^ 3 ≤ (30 * (M : ℝ) ^ (1 / 30 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ hlogM_pos.le h30 3
        have hr : (30 * (M : ℝ) ^ (1 / 30 : ℝ)) ^ 3 = 27000 * (M : ℝ) ^ (1 / 10 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (1 / 30 : ℝ)) 3, ← Real.rpow_mul hM_pos.le]
          norm_num
        linarith only [hp, hr]
      have hM10_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 10 : ℝ) :=
        Real.one_le_rpow hM_gt1.le (by norm_num)
      have hlhs : 4000000 * (Real.log (M : ℝ)) ^ 3 + 1 ≤ 108000000001 * (M : ℝ) ^ (1 / 10 : ℝ) := by
        linarith only [hcub, hM10_ge1]
      have hM320 : (108000000001 : ℝ) ≤ (M : ℝ) ^ (3 / 20 : ℝ) := by
        have hexp33 : Real.exp 33 ≤ (M : ℝ) ^ (3 / 20 : ℝ) := by
          rw [Real.rpow_def_of_pos hM_pos]
          apply Real.exp_le_exp.mpr
          linarith only [hlogM_ge220]
        have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by
          have := Real.exp_one_gt_d9
          linarith only [this]
        have he3 : (20 : ℝ) ≤ Real.exp 3 := by
          have hpow : (2.718 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
          have h3 : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h3] at hpow
          norm_num at hpow ⊢
          linarith only [hpow]
        have h33 : (108000000001 : ℝ) ≤ Real.exp 33 := by
          have hpow : (20 : ℝ) ^ 11 ≤ (Real.exp 3) ^ 11 := pow_le_pow_left₀ (by norm_num) he3 11
          have h11 : (Real.exp 3) ^ 11 = Real.exp 33 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h11] at hpow
          norm_num at hpow ⊢
          linarith only [hpow]
        exact h33.trans hexp33
      have hmul := mul_le_mul_of_nonneg_right hM320 (Real.rpow_nonneg hM_pos.le (1 / 10 : ℝ))
      have hadd : (M : ℝ) ^ (3 / 20 : ℝ) * (M : ℝ) ^ (1 / 10 : ℝ) = (M : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hM_pos]; norm_num
      linarith only [hlhs, hmul, hadd]
    have hsplit : (M : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) = (M : ℝ) ^ (5 / 4 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (M : ℝ)]
      rw [← Real.rpow_add hM_pos]; norm_num
    nlinarith only [hmtot_poly, hlog3_le, hsplit, hM_gt1]
  have hfull_le_M5 : (fullCircuit.length : ℝ) ≤ (M : ℝ) ^ (5 : ℕ) := by
    have hcard : (fullCircuit.length : ℝ) ≤ (m_tot : ℝ) ^ 2 + (m_tot : ℝ) ^ 4 := by
      rw [hfull_len]; exact_mod_cast card_occVirExcitation_le m_tot
    have hm1 : (1 : ℝ) ≤ (m_tot : ℝ) := by exact_mod_cast (show 1 ≤ m_tot by omega)
    have h2 : (m_tot : ℝ) ^ 2 + (m_tot : ℝ) ^ 4 ≤ ((m_tot : ℝ) + 1) ^ 4 := by
      have hsq : (0 : ℝ) ≤ (m_tot : ℝ) ^ 3 := by positivity
      nlinarith only [hm1, hsq, show ((m_tot : ℝ) + 1) ^ 4 - ((m_tot : ℝ) ^ 2 + (m_tot : ℝ) ^ 4) =
        4 * (m_tot : ℝ) ^ 3 + 5 * (m_tot : ℝ) ^ 2 + 4 * (m_tot : ℝ) + 1 by ring]
    have h3 : ((m_tot : ℝ) + 1) ^ 4 ≤ ((M : ℝ) ^ (5 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by linarith only [hm1]) (by linarith only [hm_tot_le]) 4
    have h4 : ((M : ℝ) ^ (5 / 4 : ℝ)) ^ 4 = (M : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((M : ℝ) ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul hM_pos.le,
        ← Real.rpow_natCast (M : ℝ) 5]
      norm_num
    linarith only [hcard, h2, h3, h4]
  have hlog_full_le : Real.log (fullCircuit.length : ℝ) ≤ 5 * Real.log (M : ℝ) := by
    have hpos : (0 : ℝ) < (fullCircuit.length : ℝ) := by
      have : 1 ≤ fullCircuit.length := by omega
      exact_mod_cast this
    calc Real.log (fullCircuit.length : ℝ)
        ≤ Real.log ((M : ℝ) ^ (5 : ℕ)) := Real.log_le_log hpos hfull_le_M5
      _ = 5 * Real.log (M : ℝ) := by rw [Real.log_pow]; norm_num
  -- Batch-size lower bound `B ≥ (1 / 50) * Real.log fullCircuit.length`:
  have hB_ge : (1 / 50 : ℝ) * Real.log (fullCircuit.length : ℝ) ≤ (B : ℝ) := by
    have hlogR_ge : (1 / 2 : ℝ) * Real.log (M : ℝ) ≤ Real.log R := by
      calc (1 / 2 : ℝ) * Real.log (M : ℝ)
          = Real.log ((M : ℝ) ^ (1 / 2 : ℝ)) := by rw [Real.log_rpow hM_pos]
        _ ≤ Real.log R := Real.log_le_log (Real.rpow_pos_of_pos hM_pos _) hR_ge_Mhalf
    have hfl : Real.log R / (360 * ε ^ 2) - 1 < (B : ℝ) := Nat.sub_one_lt_floor _
    have hden : 360 * ε ^ 2 = (36 / 10 : ℝ) := by norm_num [ε]
    rw [hden] at hfl
    linarith only [hfl, hlogR_ge, hlog_full_le, hlogM_ge220]
  -- Copy lower bound strictly beats `C * (Real.log fullCircuit.length) ^ q`:
  have hlb_beats : C * (Real.log (fullCircuit.length : ℝ)) ^ q <
      (1 / 40000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / (1 / 3 : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (fullCircuit.length : ℝ) := by
      apply Real.log_nonneg
      have : 1 ≤ fullCircuit.length := by omega
      exact_mod_cast this
    have hpow_le : (Real.log (fullCircuit.length : ℝ)) ^ q ≤ (5 * Real.log (M : ℝ)) ^ q :=
      pow_le_pow_left₀ hlog_nn hlog_full_le q
    have hlogq : C * (Real.log (fullCircuit.length : ℝ)) ^ q ≤ K_poly * (M : ℝ) ^ (1 / 10 : ℝ) := by
      have h1 := log_pow_le_rpow_tenth hM_gt1.le q
      have h2 : C * (5 * Real.log (M : ℝ)) ^ q = C * 5 ^ q * (Real.log (M : ℝ)) ^ q := by
        rw [mul_pow]; ring
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C * 5 ^ q by positivity)
      have h4 := mul_le_mul_of_nonneg_left hpow_le hC.le
      dsimp only [K_poly]
      linarith only [h4, h2, h3, show C * 5 ^ q *
        ((Nat.factorial q : ℝ) * ((10 * (q + 1) : ℕ) : ℝ) ^ q * (M : ℝ) ^ (1 / 10 : ℝ)) =
        C * 5 ^ q * (Nat.factorial q : ℝ) * ((10 * (q + 1) : ℕ) : ℝ) ^ q * (M : ℝ) ^ (1 / 10 : ℝ) by ring]
    have hR25 : (M : ℝ) ^ (1 / 5 : ℝ) ≤ R ^ (2 / 5 : ℝ) := by
      calc (M : ℝ) ^ (1 / 5 : ℝ)
          = ((M : ℝ) ^ (1 / 2 : ℝ)) ^ (2 / 5 : ℝ) := by
            rw [← Real.rpow_mul hM_pos.le]; norm_num
        _ ≤ R ^ (2 / 5 : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _) hR_ge_Mhalf (by norm_num)
    have hlog3_ge1 : (1 : ℝ) ≤ Real.log (1 / (1 / 3 : ℝ)) := by
      have h3 : Real.exp 1 ≤ (1 / (1 / 3 : ℝ)) := by
        have := Real.exp_one_lt_d9
        linarith only [this]
      conv_lhs => rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) h3
    have hcoeff : (1 / 40000000 : ℝ) * ε⁻¹ ^ 2 = (1 / 400000 : ℝ) := by norm_num [ε]
    have hK_lt : 100000000 * K_poly < (M : ℝ) ^ (1 / 10 : ℝ) := by
      have h1 : ((100000000 * K_poly) ^ 10) ^ (1 / 10 : ℝ) < (M : ℝ) ^ (1 / 10 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) hM_ge_K (by norm_num)
      have h2 : ((100000000 * K_poly) ^ 10) ^ (1 / 10 : ℝ) = 100000000 * K_poly := by
        rw [← Real.rpow_natCast (100000000 * K_poly) 10, ← Real.rpow_mul (by positivity)]
        norm_num
      linarith only [h1, h2]
    have hM_split : (M : ℝ) ^ (1 / 10 : ℝ) * (M : ℝ) ^ (1 / 10 : ℝ) = (M : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_add hM_pos]; norm_num
    have hmul := mul_lt_mul_of_pos_right hK_lt (Real.rpow_pos_of_pos hM_pos (1 / 10 : ℝ))
    rw [hM_split] at hmul
    have hrhs_ge : (1 / 400000 : ℝ) * (M : ℝ) ^ (1 / 5 : ℝ) ≤
        (1 / 40000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / (1 / 3 : ℝ)) := by
      rw [hcoeff]
      have h1 : (1 / 400000 : ℝ) * (M : ℝ) ^ (1 / 5 : ℝ) ≤ (1 / 400000 : ℝ) * R ^ (2 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_left hR25 (by norm_num)
      have h2 : (1 / 400000 : ℝ) * R ^ (2 / 5 : ℝ) * 1 ≤
          (1 / 400000 : ℝ) * R ^ (2 / 5 : ℝ) * Real.log (1 / (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog3_ge1 (by positivity)
      linarith only [h1, h2]
    have hKM_pos : 0 < K_poly * (M : ℝ) ^ (1 / 10 : ℝ) := by positivity
    linarith only [hlogq, hmul, hrhs_ge, hKM_pos]
  -- Construct the exact trial-output isometry `V_trial := dualRailWireIso st_final * logicalTrialEmb hl k`:
  let targetMode := occMode m_tot (st_final.loc (lpCtrl l k))
  let H_obj : HermitianMat (QubitVec (2 * m_tot)) ℂ :=
    (1 / 2 : ℝ) • pauliHerm (singleQubitPauli targetMode .Z)
  let V_trial : Matrix (QubitVec (2 * m_tot)) (GaloisField 2 l) ℂ :=
    dualRailWireIso st_final * logicalTrialEmb hl k
  have hV_trial : V_trialᴴ * V_trial = 1 := by
    dsimp only [V_trial]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (dualRailWireIso st_final)ᴴ,
      dualRailWireIso_isometry, Matrix.one_mul, logicalTrialEmb_isometry]
  have hV_trial_real : ∀ (y : QubitVec (2 * m_tot)) (x : GaloisField 2 l), (V_trial y x).im = 0 := by
    intro y x
    dsimp only [V_trial]
    rw [Matrix.mul_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [Complex.mul_im, logicalTrialEmb_real hl k z x, mul_zero, zero_add, dualRailWireIso_apply]
    split_ifs <;> simp
  have hlift_real : ∀ ψ : Ket (GaloisField 2 l), IsRealKet ψ →
      IsRealKet (isometryLiftKet V_trial hV_trial ψ) := by
    intro ψ hψ y
    change (∑ x : GaloisField 2 l, V_trial y x * ψ.vec x).im = 0
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Complex.mul_im, hV_trial_real y x, hψ x]; ring
  have hlift_half : ∀ ψ : Ket (GaloisField 2 l),
      IsHalfFilledKet (isometryLiftKet V_trial hV_trial ψ) := by
    intro ψ y hne
    have hex : ∃ z : QubitVec m₀, y = dualRailCode m_tot (embedWire st_final z) := by
      by_contra hnone; push Not at hnone
      apply hne
      change (V_trial *ᵥ ψ.vec) y = 0
      dsimp only [V_trial]
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Matrix.mul_apply]
      have h0 : ∑ z : QubitVec m₀, dualRailWireIso st_final y z * logicalTrialEmb hl k z x = 0 := by
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [dualRailWireIso_apply, ite_eq_right (hnone z), zero_mul]
      rw [h0, zero_mul]
    rcases hex with ⟨z, rfl⟩
    exact dualRailCode_half_filling m_tot (embedWire st_final z)
  -- For EVERY `j : Fin M`, extract the designated index `idxOf j : Fin repCircuit.length` whose
  -- interior derivative in BOTH `repCircuit` and `fullCircuit` equals `⟨ψ | O_{cs j} | ψ⟩`!
  have hex_idx : ∀ j : Fin M, ∃ idx : Fin repCircuit.length,
      ∀ ψ : Ket (GaloisField 2 l),
        interiorDeriv repCircuit H_obj (MState.pure (isometryLiftKet V_trial hV_trial ψ)) idx =
          (MState.pure ψ).exp_val (realInvolution hl (cs j)) := by
    intro j
    have hroom_prog : m₀ + 4 * (st₀.step + prog.length) ≤ m_tot := by
      dsimp only [m_tot, m₀, l, st₀, WireState.init]; omega
    obtain ⟨idx', hidx'⟩ := elimRepsAux_single_interiorDeriv st₀ prog hroom_prog
      (lpCtrl l k) (lpCtrl l k) 0 (primVarIdx hl cs j) (primCircuitOfList_getElem_varIdx hl cs j)
    refine ⟨idx', fun ψ => ?_⟩
    let ϕ_out : Ket (QubitVec m₀) :=
      isometryLiftKet (logicalTrialEmb hl k) (logicalTrialEmb_isometry hl k) ψ
    have hρ_eq : MState.pure (isometryLiftKet V_trial hV_trial ψ) =
        { M := mkHermMat (dualRailWireIso st_final * (MState.pure ϕ_out).m * (dualRailWireIso st_final)ᴴ) (by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              mstate_m_conjTranspose, Matrix.mul_assoc])
          nonneg := by
            rw [HermitianMat.zero_le_iff]
            exact (MState.pure ϕ_out).psd.mul_mul_conjTranspose_same (dualRailWireIso st_final)
          tr := by
            rw [HermitianMat.trace_eq_re_trace, mkHermMat_mat, Matrix.trace_mul_comm (dualRailWireIso st_final * _),
              ← Matrix.mul_assoc, dualRailWireIso_isometry, Matrix.one_mul]
            simp } := by
      rw [← isometryLiftMState_pure V_trial hV_trial ψ,
        ← isometryLiftMState_pure (logicalTrialEmb hl k) (logicalTrialEmb_isometry hl k) ψ]
      ext1; ext1
      change V_trial * (MState.pure ψ).m * V_trialᴴ =
        dualRailWireIso st_final *
            (logicalTrialEmb hl k * (MState.pure ψ).m * (logicalTrialEmb hl k)ᴴ) *
          (dualRailWireIso st_final)ᴴ
      dsimp only [V_trial]
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have hϕ_eq : MState.pure ϕ_out =
        { M := mkHermMat (logicalTrialEmb hl k * (MState.pure ψ).m * (logicalTrialEmb hl k)ᴴ) (by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              mstate_m_conjTranspose, Matrix.mul_assoc])
          nonneg := by
            rw [HermitianMat.zero_le_iff]
            exact (MState.pure ψ).psd.mul_mul_conjTranspose_same (logicalTrialEmb hl k)
          tr := by
            rw [HermitianMat.trace_eq_re_trace, mkHermMat_mat, Matrix.trace_mul_comm (logicalTrialEmb hl k * _),
              ← Matrix.mul_assoc, logicalTrialEmb_isometry, Matrix.one_mul]
            simp } := by
      rw [← isometryLiftMState_pure (logicalTrialEmb hl k) (logicalTrialEmb_isometry hl k) ψ]
      rfl
    have h1 := hidx' ϕ_out
    have h2 := logical_block_deriv_eq hl cs ψ j
    rw [hρ_eq]
    dsimp only at h1 h2
    rw [h1, hϕ_eq]
    exact h2
  -- Assemble the final existential witness!
  refine ⟨m_tot, hm_ge2, targetMode, repCircuit, fullCircuit, B, hrep_ge_pmin, hrep_le_full,
    hrep_nodup, hfull_nodup, hfull_comp, hfull_len, hB_ge, ?_, ?_⟩
  · -- Full-pool protocol lower bound:
    intro P hP
    let idxRep : Fin M → Fin repCircuit.length := fun j => (hex_idx j).choose
    let idxFull : Fin M → Fin fullCircuit.length := fun j =>
      ⟨(idxRep j).val, lt_of_lt_of_le (idxRep j).isLt hrep_le_full⟩
    let P_pulled := mapProtocolOut (fun (v : Fin fullCircuit.length → ℝ) (j : Fin M) => v (idxFull j))
      (isometryPullbackProtocol V_trial hV_trial P)
    have hδM : 1 / (M : ℝ) ≤ (1 / 3 : ℝ) := by
      have h3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge3
      rw [one_div_le_one_div hM_pos (by norm_num)]; exact h3
    have hP_pulled : ∀ ψ : Ket (GaloisField 2 l), IsRealKet ψ →
        1 - (1 / 3 : ℝ) ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P_pulled
            (AdaptiveBatchProtocol.iidSupply (MState.pure ψ)))
          (fun τ => ∀ j : Fin M,
            |AdaptiveBatchProtocol.transcriptOut τ j - (MState.pure ψ).exp_val (realInvolution hl (cs j))| ≤ ε) := by
      intro ψ hψ
      have h1 := (mapProtocolOut_event_and_copies
        (fun (v : Fin fullCircuit.length → ℝ) (j : Fin M) => v (idxFull j))
        (isometryPullbackProtocol V_trial hV_trial P) (MState.pure ψ)).1
        (fun w : Fin M → ℝ => ∀ j : Fin M, |w j - (MState.pure ψ).exp_val (realInvolution hl (cs j))| ≤ ε)
      have h2 := (isometryPullbackProtocol_event_and_copies V_trial hV_trial P (MState.pure ψ)).1
        (fun v : Fin fullCircuit.length → ℝ => ∀ j : Fin M,
          |v (idxFull j) - (MState.pure ψ).exp_val (realInvolution hl (cs j))| ≤ ε)
      rw [h1, h2, isometryLiftMState_pure]
      have hsub : probEvent (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (isometryLiftKet V_trial hV_trial ψ))))
            (fun τ => ∀ idx : Fin fullCircuit.length,
              |AdaptiveBatchProtocol.transcriptOut τ idx -
                interiorDeriv fullCircuit H_obj (MState.pure (isometryLiftKet V_trial hV_trial ψ)) idx| ≤ 1 / 10) ≤
          probEvent (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (isometryLiftKet V_trial hV_trial ψ))))
            (fun τ => ∀ j : Fin M,
              |AdaptiveBatchProtocol.transcriptOut τ (idxFull j) -
                (MState.pure ψ).exp_val (realInvolution hl (cs j))| ≤ ε) := by
        rw [probEvent_eq_expect, probEvent_eq_expect]
        refine probExpect_mono _ fun τ => ?_
        split_ifs with hA hB_ev
        · exact le_rfl
        · exfalso; apply hB_ev; intro j
          have hj := hA (idxFull j)
          rw [interiorDeriv_padFullPool repCircuit H_obj _ (idxRep j), (hex_idx j).choose_spec ψ] at hj
          exact hj
        · norm_num
        · exact le_rfl
      have hsucc := hP (isometryLiftKet V_trial hV_trial ψ) (hlift_real ψ hψ) (hlift_half ψ)
      linarith only [hsucc, hsub]
    obtain ⟨_, ψ, hψ_real, hψ_lb⟩ := hweyl_pure (1 / 3) hδM le_rfl P_pulled hP_pulled
    refine ⟨isometryLiftKet V_trial hV_trial ψ, hlift_real ψ hψ_real, hlift_half ψ, ?_⟩
    have hcop : AdaptiveBatchProtocol.expectedCopies P_pulled (MState.pure ψ) =
        AdaptiveBatchProtocol.expectedCopies P (MState.pure (isometryLiftKet V_trial hV_trial ψ)) := by
      rw [(mapProtocolOut_event_and_copies _ _ _).2,
        (isometryPullbackProtocol_event_and_copies V_trial hV_trial P (MState.pure ψ)).2,
        isometryLiftMState_pure]
    rw [← hcop]
    exact lt_of_lt_of_le hlb_beats hψ_lb
  · -- Unpadded `repCircuit` lower bound:
    intro P hP
    let idxRep : Fin M → Fin repCircuit.length := fun j => (hex_idx j).choose
    let P_pulled := mapProtocolOut (fun (v : Fin repCircuit.length → ℝ) (j : Fin M) => v (idxRep j))
      (isometryPullbackProtocol V_trial hV_trial P)
    have hδM : 1 / (M : ℝ) ≤ (1 / 3 : ℝ) := by
      have h3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge3
      rw [one_div_le_one_div hM_pos (by norm_num)]; exact h3
    have hP_pulled : ∀ ψ : Ket (GaloisField 2 l), IsRealKet ψ →
        1 - (1 / 3 : ℝ) ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P_pulled
            (AdaptiveBatchProtocol.iidSupply (MState.pure ψ)))
          (fun τ => ∀ j : Fin M,
            |AdaptiveBatchProtocol.transcriptOut τ j - (MState.pure ψ).exp_val (realInvolution hl (cs j))| ≤ ε) := by
      intro ψ hψ
      have h1 := (mapProtocolOut_event_and_copies
        (fun (v : Fin repCircuit.length → ℝ) (j : Fin M) => v (idxRep j))
        (isometryPullbackProtocol V_trial hV_trial P) (MState.pure ψ)).1
        (fun w : Fin M → ℝ => ∀ j : Fin M, |w j - (MState.pure ψ).exp_val (realInvolution hl (cs j))| ≤ ε)
      have h2 := (isometryPullbackProtocol_event_and_copies V_trial hV_trial P (MState.pure ψ)).1
        (fun v : Fin repCircuit.length → ℝ => ∀ j : Fin M,
          |v (idxRep j) - (MState.pure ψ).exp_val (realInvolution hl (cs j))| ≤ ε)
      rw [h1, h2, isometryLiftMState_pure]
      have hsub : probEvent (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (isometryLiftKet V_trial hV_trial ψ))))
            (fun τ => ∀ idx : Fin repCircuit.length,
              |AdaptiveBatchProtocol.transcriptOut τ idx -
                interiorDeriv repCircuit H_obj (MState.pure (isometryLiftKet V_trial hV_trial ψ)) idx| ≤ 1 / 10) ≤
          probEvent (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (isometryLiftKet V_trial hV_trial ψ))))
            (fun τ => ∀ j : Fin M,
              |AdaptiveBatchProtocol.transcriptOut τ (idxRep j) -
                (MState.pure ψ).exp_val (realInvolution hl (cs j))| ≤ ε) := by
        rw [probEvent_eq_expect, probEvent_eq_expect]
        refine probExpect_mono _ fun τ => ?_
        split_ifs with hA hB_ev
        · exact le_rfl
        · exfalso; apply hB_ev; intro j
          have hj := hA (idxRep j)
          rw [(hex_idx j).choose_spec ψ] at hj
          exact hj
        · norm_num
        · exact le_rfl
      have hsucc := hP (isometryLiftKet V_trial hV_trial ψ) (hlift_real ψ hψ) (hlift_half ψ)
      linarith only [hsucc, hsub]
    obtain ⟨_, ψ, hψ_real, hψ_lb⟩ := hweyl_pure (1 / 3) hδM le_rfl P_pulled hP_pulled
    refine ⟨isometryLiftKet V_trial hV_trial ψ, hlift_real ψ hψ_real, hlift_half ψ, ?_⟩
    have hcop : AdaptiveBatchProtocol.expectedCopies P_pulled (MState.pure ψ) =
        AdaptiveBatchProtocol.expectedCopies P (MState.pure (isometryLiftKet V_trial hV_trial ψ)) := by
      rw [(mapProtocolOut_event_and_copies _ _ _).2,
        (isometryPullbackProtocol_event_and_copies V_trial hV_trial P (MState.pure ψ)).2,
        isometryLiftMState_pure]
    rw [← hcop]
    have hlog_rep_le : Real.log (repCircuit.length : ℝ) ≤ Real.log (fullCircuit.length : ℝ) := by
      have hpos : (0 : ℝ) < (repCircuit.length : ℝ) := by
        have : 1 ≤ repCircuit.length := by omega
        exact_mod_cast this
      exact Real.log_le_log hpos (by exact_mod_cast hrep_le_full)
    have hlog_rep_nn : 0 ≤ Real.log (repCircuit.length : ℝ) := by
      apply Real.log_nonneg
      have : 1 ≤ repCircuit.length := by omega
      exact_mod_cast this
    have hpow_rep : C * (Real.log (repCircuit.length : ℝ)) ^ q ≤
        C * (Real.log (fullCircuit.length : ℝ)) ^ q :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_rep_nn hlog_rep_le q) hC.le
    exact lt_of_le_of_lt hpow_rep (lt_of_lt_of_le hlb_beats hψ_lb)

end CorInterior

end WUP.ADAPTGradients
