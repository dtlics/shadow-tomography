import WUP.GeneralTomography.CliffordTGadgets

/-!
# Compiled Subroutines & Local-Gate Circuit Inputs (`WUP.GeneralTomography.CompiledSubroutines`)

Realized Clifford+T subroutines and certified local-gate input circuit descriptions for
*What Uncertainty Protects* (Item 05, Appendix H `app_general_circuits.tex` L10–117):

1. **Section 1 — Nearest-Integer Dyadic Rounding & Unitary Telescoping:**
   - `roundNearestReal`, `roundNearestComplex`, `roundNearestMat` achieving exact `≤ 2^{-b}`
     entrywise error at `b` fractional bits for arbitrary complex matrices,
   - `singleEmb`, `pairEmb`, `list_word_compile_telescope`, `permMat_conj_phase_sub_le`.
2. **Section 2 — Finite-Precision Binary-Tree State Preparation (`binaryTreePrepWord`):**
   - Depth-first binary traversal preparing any nonneg unit vector `α : QubitVec q → ℝ`
     on `q` target qubits using `q + 1` clean ancillas (all returned to `0`) and
     `≤ 2^q * (fsk.gateCount 2 p + 108 * q + 12)` Clifford+T gates, with operator-norm error
     `≤ 2^q * 2^{-p}` against an exact spectator-preserving unitary `binaryTreePrepTarget`!
3. **Section 3 — Compiled Inverse Quantum Fourier Transform (`compiledInvQFTWord`):**
   - Bit-reversed Cooley-Tukey QFT + exact bit-reversal SWAPs + exact `adjointCliffordTWord`,
     matching `(qftMat (2^q))ᴴ` (under little-endian `qubitVecEquivFin q`) to operator-norm error
     `≤ q^2 * 2^{-p}` using `≤ q^2 * fsk.gateCount 2 p + 3 * q` Clifford+T gates and `0` ancillas!
4. **Section 4 — Local-Gate Circuit Descriptions (`LocalGateCircuitDesc`), Controlled Selectors,
   & Mandatory Regressions:**
   - `LocalGate N`, `LocalGateCircuitDesc a n S`, `evalLocalCircuit`,
   - `ccz3_not_one_local_gate` (dense 3-qubit CCZ cannot be realized with `a = 0, S = 1`),
   - `compiledCtrlCircuitWord` (depends ONLY on finite dyadic descriptions `g.approx`, NEVER on `g.U`),
   - `selectCircuitWord` (arbitrary `M ≥ 1` incl. non-power-of-two `M`, exact identity on padding `≥ M`),
   - `non_pow2_select_regression` (`M = 3`) and `perturbed_rotation_regression`.
-/

noncomputable section

namespace WUP.GeneralTomography

open BigOperators Matrix WUP.Foundations WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

/-! ## Section 1: Nearest-Integer Dyadic Rounding & Unitary Telescoping -/

section NearestRounding

private lemma ite_pos {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl

private lemma dite_pos {α : Type} {p : Prop} [Decidable p] (h : p) (f : p → α) (g : ¬p → α) :
    (if h' : p then f h' else g h') = f h := by
  split_ifs; rfl

private lemma dite_neg {α : Type} {p : Prop} [Decidable p] (h : ¬p) (f : p → α) (g : ¬p → α) :
    (if h' : p then f h' else g h') = g h := by
  split_ifs; rfl

private lemma qbit_cases (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

/-- Nearest-integer `b`-bit dyadic rounding of a real number: `⌊r * 2^b + 1/2⌋`. -/
def roundNearestReal (b : ℕ) (r : ℝ) : ℤ :=
  Int.floor (r * (2 : ℝ) ^ b + 1 / 2)

/-- Nearest-integer `b`-bit dyadic rounding of a complex number. -/
def roundNearestComplex (b : ℕ) (z : ℂ) : ℤ × ℤ :=
  (roundNearestReal b z.re, roundNearestReal b z.im)

/-- Nearest-integer `b`-bit dyadic rounding of a `q`-qubit complex matrix. -/
def roundNearestMat {q : ℕ} (b : ℕ) (M : Matrix (QubitVec q) (QubitVec q) ℂ) : DyadicMat q :=
  fun x y => roundNearestComplex b (M x y)

lemma abs_roundNearestReal_sub_le (b : ℕ) (r : ℝ) :
    |(roundNearestReal b r : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - r| ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hpow : (2 : ℝ) ^ (-(b : ℝ)) = ((2 : ℝ) ^ b)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [hpow]
  have h1 : (roundNearestReal b r : ℝ) ≤ r * (2 : ℝ) ^ b + 1 / 2 := Int.floor_le _
  have h2 : r * (2 : ℝ) ^ b - 1 / 2 < (roundNearestReal b r : ℝ) := by
    have := Int.lt_floor_add_one (r * (2 : ℝ) ^ b + 1 / 2)
    dsimp only [roundNearestReal]; linarith
  have hdiff : |(roundNearestReal b r : ℝ) - r * (2 : ℝ) ^ b| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith
  have hmul : (roundNearestReal b r : ℝ) * ((2 : ℝ) ^ b)⁻¹ - r =
      ((roundNearestReal b r : ℝ) - r * (2 : ℝ) ^ b) * ((2 : ℝ) ^ b)⁻¹ := by
    rw [sub_mul, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
  rw [hmul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  exact mul_le_mul_of_nonneg_right hdiff (by positivity)

/-- **Exact `b`-bit complex rounding error:** `‖decode b (roundNearestComplex b z) - z‖ ≤ 2^{-b}`. -/
lemma norm_decodeDyadicEntry_roundNearest_le (b : ℕ) (z : ℂ) :
    ‖decodeDyadicEntry b (roundNearestComplex b z) - z‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := by
  have hre := abs_roundNearestReal_sub_le b z.re
  have him := abs_roundNearestReal_sub_le b z.im
  have hsplit : decodeDyadicEntry b (roundNearestComplex b z) - z =
      (((roundNearestReal b z.re : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - z.re : ℝ) : ℂ) +
      Complex.I * (((roundNearestReal b z.im : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - z.im : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp only [decodeDyadicEntry, roundNearestComplex, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
      ring
  rw [hsplit]
  calc ‖(((roundNearestReal b z.re : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - z.re : ℝ) : ℂ) +
          Complex.I * (((roundNearestReal b z.im : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - z.im : ℝ) : ℂ)‖
      ≤ ‖(((roundNearestReal b z.re : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - z.re : ℝ) : ℂ)‖ +
        ‖Complex.I * (((roundNearestReal b z.im : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - z.im : ℝ) : ℂ)‖ :=
          norm_add_le _ _
    _ = |(roundNearestReal b z.re : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - z.re| +
        |(roundNearestReal b z.im : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - z.im| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) + (1 / 2 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) :=
          add_le_add hre him
    _ = (2 : ℝ) ^ (-(b : ℝ)) := by ring

lemma decodeDyadicMat_roundNearest_err {q : ℕ} (b : ℕ) (M : Matrix (QubitVec q) (QubitVec q) ℂ) :
    ∀ x y, ‖decodeDyadicMat b (roundNearestMat b M) x y - M x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) :=
  fun x y => norm_decodeDyadicEntry_roundNearest_le b (M x y)

/-- 1-wire injection `i ↪ Fin N`. -/
def singleEmb {N : ℕ} (i : Fin N) : Fin 1 ↪ Fin N where
  toFun := fun _ => i
  inj' := fun a b _ => Subsingleton.elim a b

/-- 2-wire injection `(a, b) ↪ Fin N` for distinct `a ≠ b`. -/
def pairEmb {N : ℕ} (a b : Fin N) (hab : a ≠ b) : Fin 2 ↪ Fin N where
  toFun := ![a, b]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]

/-- Lift a 1-qubit matrix `Matrix Qubit Qubit ℂ` to `Matrix (QubitVec 1) (QubitVec 1) ℂ`. -/
def mat1OfQubit (U : Matrix Qubit Qubit ℂ) : Matrix (QubitVec 1) (QubitVec 1) ℂ :=
  fun x y => U (x 0) (y 0)

lemma mat1OfQubit_mem_unitary {U : Matrix Qubit Qubit ℂ} (hU : U ∈ Matrix.unitaryGroup Qubit ℂ) :
    mat1OfQubit U ∈ Matrix.unitaryGroup (QubitVec 1) ℂ := by
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mat1OfQubit, Matrix.one_apply]
  let e : QubitVec 1 ≃ Qubit :=
    { toFun := fun v => v 0
      invFun := fun b _ => b
      left_inv := fun v => funext fun i => by rw [Subsingleton.elim i 0]
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm]
  have h1 := congrFun (congrFun hU' (x 0)) (y 0)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
  have hsum : ∑ b : Qubit, star (U (e.symm b 0) (x 0)) * U (e.symm b 0) (y 0) =
      if x 0 = y 0 then 1 else 0 := by simpa [e] using h1
  rw [hsum]
  have hiff : x 0 = y 0 ↔ x = y := ⟨fun h => funext fun i => by rw [Subsingleton.elim i 0]; exact h,
    fun h => congrFun h 0⟩
  by_cases hxy : x = y
  · rw [ite_pos hxy, ite_pos (hiff.mpr hxy)]
  · rw [ite_neg hxy, ite_neg (mt hiff.mp hxy)]

/-- Generic unitary telescoping over a list of `(word, target unitary, err_bound)` steps. -/
lemma list_word_compile_telescope {N : ℕ} :
    ∀ (steps : List (List (CliffordTGate N) × Matrix (QubitVec N) (QubitVec N) ℂ × ℝ)),
      (∀ s ∈ steps, s.2.1 ∈ Matrix.unitaryGroup (QubitVec N) ℂ ∧
        ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord s.1 - s.2.1‖ ≤ s.2.2) →
      (steps.map (fun s => s.2.1)).prod ∈ Matrix.unitaryGroup (QubitVec N) ℂ ∧
      ∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (steps.flatMap Prod.fst) -
          (steps.map (fun s => s.2.1)).prod‖ ≤
          (steps.map (fun s => s.2.2)).sum
  | [], _ =>
      ⟨one_mem _, 0, by simp [evalCliffordTWord]⟩
  | s :: rest, hsteps => by
      have hs := hsteps s List.mem_cons_self
      have hrest := list_word_compile_telescope rest (fun t ht => hsteps t (List.mem_cons_of_mem _ ht))
      obtain ⟨hUs, φs, herr_s⟩ := hs
      obtain ⟨hUr, φr, herr_r⟩ := hrest
      refine ⟨mul_mem hUs hUr, φs + φr, ?_⟩
      simp only [List.flatMap_cons, List.map_cons, List.prod_cons, List.sum_cons]
      exact (phase_word_mul_sub_le s.1 (rest.flatMap Prod.fst) φs φr hUr).trans
        (add_le_add herr_s herr_r)

private lemma permMat_mem_unitary' {N : ℕ} (π : QubitVec N ≃ QubitVec N) :
    permMat π ∈ Matrix.unitaryGroup (QubitVec N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, permMat_conjTranspose,
    permMat_mul, Equiv.self_trans_symm, permMat_one]

private lemma mem_unitaryGroup_conjTranspose {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp hU

private lemma list_length_flatMap_le {α β : Type} (L : List α) (f : α → List β) (B : ℕ)
    (hB : ∀ a ∈ L, (f a).length ≤ B) :
    (L.flatMap f).length ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hB a List.mem_cons_self
      have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      calc (f a).length + (rest.flatMap f).length ≤ B + rest.length * B := Nat.add_le_add h1 h2
        _ = (rest.length + 1) * B := by ring

private lemma list_finRange_map_sum : ∀ {q : ℕ} (f : Fin q → ℝ),
    ((List.finRange q).map f).sum = ∑ k : Fin q, f k
  | 0, _ => by simp
  | q + 1, f => by
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
      simp only [Function.comp_def]
      rw [list_finRange_map_sum (fun k : Fin q => f k.succ)]

/-- Conjugation by an exact permutation matrix preserves operator-norm error identically. -/
lemma permMat_conj_phase_sub_le {N : ℕ} (π : QubitVec N ≃ QubitVec N)
    (w_c w_a : List (CliffordTGate N)) (φ : ℝ)
    (hc : evalCliffordTWord w_c = permMat π)
    (U : Matrix (QubitVec N) (QubitVec N) ℂ) :
    ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (adjointCliffordTWord w_c ++ w_a ++ w_c) -
      (permMat π)ᴴ * U * permMat π‖ ≤
    ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_a - U‖ := by
  rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_adjoint, hc]
  have hrew :
      Complex.exp (Complex.I * (φ : ℂ)) • ((permMat π)ᴴ * evalCliffordTWord w_a * permMat π) -
        (permMat π)ᴴ * U * permMat π =
      (permMat π)ᴴ * (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_a - U) * permMat π := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hrew]
  have hπ : permMat π ∈ Matrix.unitaryGroup (QubitVec N) ℂ := permMat_mem_unitary' π
  have hπH : (permMat π)ᴴ ∈ Matrix.unitaryGroup (QubitVec N) ℂ := mem_unitaryGroup_conjTranspose hπ
  have h1 := Matrix.l2_opNorm_mul ((permMat π)ᴴ * (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_a - U))
    (permMat π)
  have h2 := Matrix.l2_opNorm_mul ((permMat π)ᴴ) (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_a - U)
  have hn1 : ‖permMat π‖ ≤ 1 := unitary_l2_opNorm_le_one hπ
  have hn2 : ‖(permMat π)ᴴ‖ ≤ 1 := unitary_l2_opNorm_le_one hπH
  calc ‖(permMat π)ᴴ * (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_a - U) * permMat π‖
      ≤ ‖(permMat π)ᴴ * (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_a - U)‖ * ‖permMat π‖ := h1
    _ ≤ (‖(permMat π)ᴴ‖ * ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_a - U‖) * 1 :=
        mul_le_mul h2 hn1 (norm_nonneg _) (by positivity)
    _ ≤ (1 * ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_a - U‖) * 1 := by
        nlinarith [norm_nonneg (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_a - U)]
    _ = ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_a - U‖ := by ring

lemma permMat_conj_apply {N : ℕ} (π : QubitVec N ≃ QubitVec N)
    (M : Matrix (QubitVec N) (QubitVec N) ℂ) (y x : QubitVec N) :
    ((permMat π)ᴴ * M * permMat π) y x = M (π y) (π x) := by
  rw [permMat_conjTranspose, Matrix.mul_apply, Finset.sum_eq_single (π x)]
  · simp only [permMat, ↓reduceIte, mul_one, Matrix.mul_apply]
    rw [Finset.sum_eq_single (π y)]
    · simp
    · intro z _ hz; simp [show y ≠ π.symm z from fun h => hz (by rw [h, Equiv.apply_symm_apply])]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · intro z _ hz; simp [permMat, hz]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

end NearestRounding

/-! ## Section 2: Finite-Precision Binary-Tree State Preparation (`binaryTreePrepWord`) -/

section BinaryTreeStatePrep

/-- Real 1-qubit orthogonal rotation `[[c, -s], [s, c]]` sending `|0⟩ ↦ c|0⟩ + s|1⟩`. -/
def realRot2 (c s : ℝ) : Matrix Qubit Qubit ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | 0, 0 => (c : ℂ)
    | 0, 1 => (-s : ℂ)
    | 1, 0 => (s : ℂ)
    | 1, 1 => (c : ℂ)

lemma realRot2_mem_unitary {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    realRot2 c s ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, realRot2,
      Matrix.of_apply, Matrix.one_apply, Complex.star_def, map_neg, Complex.conj_ofReal]
  · simp only [↓reduceIte]
    exact_mod_cast (by linarith [sq c, sq s] : c * c + s * s = 1)
  · simp; ring
  · simp; ring
  · simp only [↓reduceIte]
    have h1 : ((-s : ℝ) : ℂ) * ((-s : ℝ) : ℂ) + (c : ℂ) * (c : ℂ) = 1 := by
      exact_mod_cast (by linarith [sq c, sq s] : (-s) * (-s) + c * c = 1)
    simpa using h1

/-- Prefix-conditioned sub-tree L2 weight `√(∑_{x : prefix k x = p} α(x)^2)` for `α : QubitVec q → ℝ`. -/
def treeSubWeight {q : ℕ} (α : QubitVec q → ℝ) (k : ℕ) (hk : k ≤ q) (p : QubitVec k) : ℝ :=
  Real.sqrt (∑ x : QubitVec q, if (∀ i : Fin k, x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = p i) then (α x) ^ 2 else 0)

lemma treeSubWeight_zero {q : ℕ} (α : QubitVec q → ℝ) (hnorm : ∑ x : QubitVec q, (α x) ^ 2 = 1) :
    treeSubWeight α 0 (Nat.zero_le q) Fin.elim0 = 1 := by
  simp [treeSubWeight, hnorm]

lemma treeSubWeight_full {q : ℕ} (α : QubitVec q → ℝ) (hnn : ∀ x, 0 ≤ α x) (x : QubitVec q) :
    treeSubWeight α q le_rfl x = α x := by
  unfold treeSubWeight
  rw [Finset.sum_eq_single x]
  · simp [Real.sqrt_sq (hnn x)]
  · intro y _ hy
    have hne : ¬ (∀ i : Fin q, y ⟨i.val, i.isLt⟩ = x i) := fun h => hy (funext fun i => h i)
    rw [ite_neg hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma treeSubWeight_sq_split {q : ℕ} (α : QubitVec q → ℝ) (k : ℕ) (hk : k < q) (p : QubitVec k) :
    (treeSubWeight α k (le_of_lt hk) p) ^ 2 =
      (treeSubWeight α (k + 1) hk (Fin.snoc p (0 : Qubit))) ^ 2 +
      (treeSubWeight α (k + 1) hk (Fin.snoc p (1 : Qubit))) ^ 2 := by
  have hnn0 : 0 ≤ ∑ x : QubitVec q,
      if (∀ i : Fin k, x ⟨i.val, lt_of_lt_of_le i.isLt (le_of_lt hk)⟩ = p i) then (α x) ^ 2 else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hnn1 : 0 ≤ ∑ x : QubitVec q,
      if (∀ i : Fin (k + 1), x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ =
        Fin.snoc (α := fun _ => Qubit) p (0 : Qubit) i) then (α x) ^ 2 else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hnn2 : 0 ≤ ∑ x : QubitVec q,
      if (∀ i : Fin (k + 1), x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ =
        Fin.snoc (α := fun _ => Qubit) p (1 : Qubit) i) then (α x) ^ 2 else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  simp only [treeSubWeight, Real.sq_sqrt hnn0, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsnoc : ∀ (b : Qubit),
      (∀ i : Fin (k + 1), x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = Fin.snoc (α := fun _ => Qubit) p b i) ↔
      ((∀ i : Fin k, x ⟨i.val, lt_of_lt_of_le i.isLt (le_of_lt hk)⟩ = p i) ∧ x ⟨k, hk⟩ = b) := by
    intro b; constructor
    · intro h
      refine ⟨fun i => by simpa [Fin.snoc_castSucc] using h i.castSucc,
        by simpa [Fin.snoc_last] using h (Fin.last k)⟩
    · rintro ⟨hp, hb⟩ i
      cases i using Fin.lastCases with
      | cast i' => simpa [Fin.snoc_castSucc] using hp i'
      | last => simpa [Fin.snoc_last] using hb
  by_cases hp : ∀ i : Fin k, x ⟨i.val, lt_of_lt_of_le i.isLt (le_of_lt hk)⟩ = p i
  · rw [ite_pos hp]
    rcases qbit_cases (x ⟨k, hk⟩) with hx | hx
    · rw [ite_pos ((hsnoc 0).mpr ⟨hp, hx⟩),
        ite_neg (fun h => by have := ((hsnoc 1).mp h).2; rw [hx] at this; exact absurd this (by decide)),
        add_zero]
    · rw [ite_neg (fun h => by have := ((hsnoc 0).mp h).2; rw [hx] at this; exact absurd this (by decide)),
        ite_pos ((hsnoc 1).mpr ⟨hp, hx⟩), zero_add]
  · rw [ite_neg hp, ite_neg (fun h => hp ((hsnoc 0).mp h).1),
      ite_neg (fun h => hp ((hsnoc 1).mp h).1), add_zero]

/-- 1-qubit branch rotation `R_{k, p}` at tree node `(k, p)`. -/
def treeBranchRot {q : ℕ} (α : QubitVec q → ℝ) (k : ℕ) (hk : k < q) (p : QubitVec k) :
    Matrix Qubit Qubit ℂ :=
  let m := treeSubWeight α k (le_of_lt hk) p
  let m0 := treeSubWeight α (k + 1) hk (Fin.snoc p (0 : Qubit))
  let m1 := treeSubWeight α (k + 1) hk (Fin.snoc p (1 : Qubit))
  if m = 0 then 1 else realRot2 (m0 / m) (m1 / m)

lemma treeBranchRot_mem_unitary {q : ℕ} (α : QubitVec q → ℝ) (k : ℕ) (hk : k < q) (p : QubitVec k) :
    treeBranchRot α k hk p ∈ Matrix.unitaryGroup Qubit ℂ := by
  dsimp only [treeBranchRot]
  split_ifs with hm
  · exact one_mem _
  · apply realRot2_mem_unitary
    have hsq := treeSubWeight_sq_split α k hk p
    rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 hm)]

lemma treeBranchRot_apply_zero {q : ℕ} (α : QubitVec q → ℝ) (k : ℕ) (hk : k < q) (p : QubitVec k)
    (b : Qubit) :
    (treeSubWeight α k (le_of_lt hk) p : ℂ) * treeBranchRot α k hk p b 0 =
      (treeSubWeight α (k + 1) hk (Fin.snoc p b) : ℂ) := by
  have hsq := treeSubWeight_sq_split α k hk p
  dsimp only [treeBranchRot]
  split_ifs with hm
  · have hnn0 : 0 ≤ (treeSubWeight α (k + 1) hk (Fin.snoc p (0 : Qubit))) ^ 2 := sq_nonneg _
    have hnn1 : 0 ≤ (treeSubWeight α (k + 1) hk (Fin.snoc p (1 : Qubit))) ^ 2 := sq_nonneg _
    have h0 : treeSubWeight α (k + 1) hk (Fin.snoc p (0 : Qubit)) = 0 :=
      sq_eq_zero_iff.mp (by nlinarith)
    have h1 : treeSubWeight α (k + 1) hk (Fin.snoc p (1 : Qubit)) = 0 :=
      sq_eq_zero_iff.mp (by nlinarith)
    rcases qbit_cases b with rfl | rfl <;> simp [hm, h0, h1]
  · rcases qbit_cases b with rfl | rfl
    · simp only [realRot2, Matrix.of_apply, ← Complex.ofReal_mul]
      exact congrArg (fun r : ℝ => (r : ℂ)) (mul_div_cancel₀ _ hm)
    · simp only [realRot2, Matrix.of_apply, ← Complex.ofReal_mul]
      exact congrArg (fun r : ℝ => (r : ℂ)) (mul_div_cancel₀ _ hm)

/-- Single compiled branch word at depth `k < q` and prefix `p : QubitVec k`. -/
def treeBranchWord {N q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (_htgt_inj : Function.Injective tgt)
    (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s)
    (hf_tgt : ∀ r, flag ≠ tgt r)
    (hf_anc : ∀ s, flag ≠ anc s)
    (α : QubitVec q → ℝ) (k : ℕ) (hk : k < q) (p : QubitVec k) : List (CliffordTGate N) :=
  let ctrls : Fin k → Fin N := fun i => tgt ⟨i.val, lt_trans i.isLt hk⟩
  let ancs : Fin k → Fin N := fun i => anc ⟨i.val, lt_trans i.isLt hk⟩
  let w_m := mcxPatternWord k ctrls ancs flag
    (fun r s => hdisj _ _)
    (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (hanc_inj h)))
    (fun s => hf_anc _) p
  let b := fsk.entryBits 2 p_g
  let U_hat := ctrl1DyadicMat b (roundNearestMat b (mat1OfQubit (treeBranchRot α k hk p)))
  let w_r := embedCliffordTWord (pairEmb flag (tgt ⟨k, hk⟩) (hf_tgt ⟨k, hk⟩)) (fsk.synth 2 p_g U_hat)
  adjointCliffordTWord w_m ++ w_r ++ w_m

lemma treeBranchWord_length_le {N q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt_inj : Function.Injective tgt) (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s) (hf_tgt : ∀ r, flag ≠ tgt r) (hf_anc : ∀ s, flag ≠ anc s)
    (α : QubitVec q → ℝ) (k : ℕ) (hk : k < q) (p : QubitVec k) :
    (treeBranchWord fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α k hk p).length ≤
      fsk.gateCount 2 p_g + 108 * q + 12 := by
  have hm := mcxPatternWord_length_le k (fun i : Fin k => tgt ⟨i.val, lt_trans i.isLt hk⟩)
    (fun i : Fin k => anc ⟨i.val, lt_trans i.isLt hk⟩) flag (fun r s => hdisj _ _)
    (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (hanc_inj h))) (fun s => hf_anc _) p
  have hr := fsk.synth_length_le 2 p_g
    (ctrl1DyadicMat (fsk.entryBits 2 p_g)
      (roundNearestMat (fsk.entryBits 2 p_g) (mat1OfQubit (treeBranchRot α k hk p)))) hp_g
  simp only [treeBranchWord, List.length_append, adjointCliffordTWord_length, embedCliffordTWord_length]
  omega

/-- Classical bit-operation count of compiling a single binary-tree branch rotation. -/
def treeBranchSteps {q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (α : QubitVec q → ℝ) (k : ℕ) (hk : k < q) (p : QubitVec k) : ℕ :=
  let b := fsk.entryBits 2 p_g
  fsk.synthSteps 2 p_g (ctrl1DyadicMat b (roundNearestMat b (mat1OfQubit (treeBranchRot α k hk p))))

/-- Exact target unitary for a single binary-tree branch `(k, p)` on all `N` wires. -/
def treeBranchTarget {N q : ℕ}
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s)
    (hf_tgt : ∀ r, flag ≠ tgt r)
    (hf_anc : ∀ s, flag ≠ anc s)
    (α : QubitVec q → ℝ) (k : ℕ) (hk : k < q) (p : QubitVec k) :
    Matrix (QubitVec N) (QubitVec N) ℂ :=
  let ctrls : Fin k → Fin N := fun i => tgt ⟨i.val, lt_trans i.isLt hk⟩
  let ancs : Fin k → Fin N := fun i => anc ⟨i.val, lt_trans i.isLt hk⟩
  let hperm := evalCliffordTWord_mcxPattern k ctrls ancs flag (fun r s => hdisj _ _)
    (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (hanc_inj h)))
    (fun s => hf_anc _) (fun r => hf_tgt _) p
  let π := Classical.choose hperm
  (permMat π)ᴴ *
    liftSubsetMat (pairEmb flag (tgt ⟨k, hk⟩) (hf_tgt ⟨k, hk⟩))
      (ctrl1Mat (mat1OfQubit (treeBranchRot α k hk p))) *
    permMat π

private lemma treeBranchTarget_entry {N q : ℕ}
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt_inj : Function.Injective tgt) (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s) (hf_tgt : ∀ r, flag ≠ tgt r) (hf_anc : ∀ s, flag ≠ anc s)
    (α : QubitVec q → ℝ) (k : ℕ) (hk : k < q) (p : QubitVec k)
    (x y : QubitVec N) (hanc_x : ∀ r : Fin q, x (anc r) = 0) (hflag_x : x flag = 0) :
    treeBranchTarget tgt anc flag hanc_inj hdisj hf_tgt hf_anc α k hk p y x =
      if (∀ u : Fin N, u ≠ tgt ⟨k, hk⟩ → y u = x u) then
        (if (∀ i : Fin k, x (tgt ⟨i.val, lt_trans i.isLt hk⟩) = p i) then
          treeBranchRot α k hk p (y (tgt ⟨k, hk⟩)) (x (tgt ⟨k, hk⟩))
        else if y (tgt ⟨k, hk⟩) = x (tgt ⟨k, hk⟩) then 1 else 0)
      else 0 := by
  let ctrls : Fin k → Fin N := fun i => tgt ⟨i.val, lt_trans i.isLt hk⟩
  let ancs : Fin k → Fin N := fun i => anc ⟨i.val, lt_trans i.isLt hk⟩
  let hperm := evalCliffordTWord_mcxPattern k ctrls ancs flag (fun r s => hdisj _ _)
    (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (hanc_inj h)))
    (fun s => hf_anc _) (fun r => hf_tgt _) p
  set π := Classical.choose hperm
  have hπ_clean : ∀ z : QubitVec N, (∀ r : Fin k, z (ancs r) = 0) →
      π z = Function.update z flag (if ∀ r : Fin k, z (ctrls r) = p r then 1 - z flag else z flag) :=
    (Classical.choose_spec hperm).2
  change ((permMat π)ᴴ *
    liftSubsetMat (pairEmb flag (tgt ⟨k, hk⟩) (hf_tgt ⟨k, hk⟩))
      (ctrl1Mat (mat1OfQubit (treeBranchRot α k hk p))) *
    permMat π) y x = _
  rw [permMat_conj_apply]
  set f := pairEmb flag (tgt ⟨k, hk⟩) (hf_tgt ⟨k, hk⟩)
  have hf0 : f 0 = flag := rfl
  have hf1 : f 1 = tgt ⟨k, hk⟩ := rfl
  have hπx : π x = Function.update x flag (if ∀ r : Fin k, x (ctrls r) = p r then 1 else 0) := by
    rw [hπ_clean x (fun r => hanc_x ⟨r.val, lt_trans r.isLt hk⟩), hflag_x]; rfl
  by_cases hout : ∀ u : Fin N, u ≠ tgt ⟨k, hk⟩ → y u = x u
  · rw [ite_pos hout]
    have hanc_y : ∀ r : Fin k, y (ancs r) = 0 := fun r => by
      rw [hout (ancs r) (hdisj ⟨k, hk⟩ _).symm]; exact hanc_x _
    have hflag_y : y flag = 0 := by rw [hout flag (hf_tgt ⟨k, hk⟩)]; exact hflag_x
    have hctrl_y : ∀ r : Fin k, y (ctrls r) = x (ctrls r) := fun r =>
      hout (ctrls r) (htgt_inj.ne (by simp [Fin.ext_iff]; exact ne_of_lt r.isLt))
    have hπy : π y = Function.update y flag (if ∀ r : Fin k, x (ctrls r) = p r then 1 else 0) := by
      rw [hπ_clean y hanc_y, hflag_y]
      congr 1; by_cases h : ∀ r : Fin k, x (ctrls r) = p r
      · have hy' : ∀ r : Fin k, y (ctrls r) = p r := fun r => by rw [hctrl_y r]; exact h r
        simp [h, hy']
      · have hy' : ¬ ∀ r : Fin k, y (ctrls r) = p r := fun hy' => h (fun r => by rw [← hctrl_y r]; exact hy' r)
        simp [h, hy']
    have hout_f : ∀ j : Fin N, j ∉ Set.range f → π y j = π x j := fun j hj => by
      have hjf : j ≠ flag := fun h => hj ⟨0, h ▸ hf0⟩
      have hjt : j ≠ tgt ⟨k, hk⟩ := fun h => hj ⟨1, h ▸ hf1⟩
      rw [hπy, hπx, Function.update_of_ne hjf, Function.update_of_ne hjf, hout j hjt]
    rw [liftSubsetMat, ite_pos hout_f]
    simp only [ctrl1Mat, hf0, hπy, hπx]
    by_cases hmatch : ∀ r : Fin k, x (ctrls r) = p r
    · rw [ite_pos hmatch, ite_pos hmatch]
      simp only [Function.update_self, and_self, ↓reduceIte, mat1OfQubit]
      have h1y : (Function.update y flag 1) (f (0 : Fin 1).succ) = y (tgt ⟨k, hk⟩) := by
        change (Function.update y flag 1) (f 1) = _; simp [hf1, (hf_tgt ⟨k, hk⟩).symm]
      have h1x : (Function.update x flag 1) (f (0 : Fin 1).succ) = x (tgt ⟨k, hk⟩) := by
        change (Function.update x flag 1) (f 1) = _; simp [hf1, (hf_tgt ⟨k, hk⟩).symm]
      rw [h1y, h1x]
    · rw [ite_neg hmatch, ite_neg hmatch]
      simp only [Function.update_self, show ¬ ((0 : Qubit) = 1 ∧ (0 : Qubit) = 1) by decide, ↓reduceIte]
      have hsub_eq : (fun i : Fin 2 => (Function.update y flag 0) (f i)) =
          (fun i : Fin 2 => (Function.update x flag 0) (f i)) ↔
          y (tgt ⟨k, hk⟩) = x (tgt ⟨k, hk⟩) := by
        constructor
        · intro h; simpa [hf1, (hf_tgt ⟨k, hk⟩).symm] using congrFun h 1
        · intro h; funext i; fin_cases i
          · simp [hf0]
          · simpa [hf1, (hf_tgt ⟨k, hk⟩).symm] using h
      by_cases hyt : y (tgt ⟨k, hk⟩) = x (tgt ⟨k, hk⟩)
      · rw [ite_pos hyt, ite_pos (hsub_eq.mpr hyt)]
      · rw [ite_neg hyt, ite_neg (mt hsub_eq.mp hyt)]
  · rw [ite_neg hout]
    by_cases hout_f : ∀ j : Fin N, j ∉ Set.range f → π y j = π x j
    · simp only [liftSubsetMat, ite_pos hout_f, ctrl1Mat]
      have hS_inj : ∀ z : QubitVec N, (∀ r : Fin k, z (ancs r) = 0) → ∀ r : Fin k, π z (ancs r) = 0 := by
        intro z hz r
        rw [hπ_clean z hz, Function.update_of_ne (hf_anc _).symm, hz r]
      have hclean_inv : ∀ z : QubitVec N, (∀ r : Fin k, π z (ancs r) = 0) → ∀ r : Fin k, z (ancs r) = 0 := by
        intro z hz
        let S : Finset (QubitVec N) := Finset.univ.filter fun u => ∀ r : Fin k, u (ancs r) = 0
        have hsub : S.image π ⊆ S := by
          intro u hu; rw [Finset.mem_image] at hu; obtain ⟨v, hv, rfl⟩ := hu
          rw [Finset.mem_filter] at hv ⊢; exact ⟨Finset.mem_univ _, hS_inj v hv.2⟩
        have heq : S.image π = S := Finset.eq_of_subset_of_card_le hsub
          (Finset.card_image_of_injective S π.injective).ge
        have hmem : π z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
        rw [← heq, Finset.mem_image] at hmem
        obtain ⟨v, hv, hveq⟩ := hmem
        exact (Finset.mem_filter.mp ((π.injective hveq) ▸ hv)).2
      have hanc_y : ∀ r : Fin k, y (ancs r) = 0 := hclean_inv y (fun r => by
        have ha_not : ancs r ∉ Set.range f := by
          rintro ⟨i, hi⟩; fin_cases i
          · exact hf_anc _ (hf0.symm.trans hi)
          · exact hdisj ⟨k, hk⟩ _ (hf1.symm.trans hi)
        rw [hout_f (ancs r) ha_not, hπx, Function.update_of_ne (hf_anc _).symm, hanc_x _])
      have hπy := hπ_clean y hanc_y
      have hy_other : ∀ u : Fin N, u ≠ flag → u ≠ tgt ⟨k, hk⟩ → y u = x u := fun u huf hut => by
        have hu_not : u ∉ Set.range f := by
          rintro ⟨i, hi⟩; fin_cases i
          · exact huf (hi.symm.trans hf0)
          · exact hut (hi.symm.trans hf1)
        have h1 := hout_f u hu_not
        rw [hπy, hπx, Function.update_of_ne huf, Function.update_of_ne huf] at h1
        exact h1
      have hyf_ne : y flag ≠ x flag := by
        intro heq; apply hout; intro u hut
        by_cases huf : u = flag
        · exact huf ▸ heq
        · exact hy_other u huf hut
      have hctrl_y : ∀ r : Fin k, y (ctrls r) = x (ctrls r) := fun r =>
        hy_other (ctrls r) (hf_tgt _).symm (htgt_inj.ne (by simp [Fin.ext_iff]; exact ne_of_lt r.isLt))
      have hflag_diff : π y flag ≠ π x flag := by
        rw [hπy, hπx, Function.update_self, Function.update_self]
        have hiff : (∀ r : Fin k, y (ctrls r) = p r) ↔ (∀ r : Fin k, x (ctrls r) = p r) :=
          ⟨fun h r => by rw [← hctrl_y r]; exact h r, fun h r => by rw [hctrl_y r]; exact h r⟩
        rw [hflag_x] at hyf_ne
        have hyf1 : y flag = 1 := by rcases qbit_cases (y flag) with h | h <;> simp_all
        rw [hyf1]
        by_cases hm : ∀ r : Fin k, x (ctrls r) = p r
        · rw [ite_pos (hiff.mpr hm), ite_pos hm]; decide
        · rw [ite_neg (mt hiff.mp hm), ite_neg hm]; decide
      have hne1 : ¬ (π y (f 0) = 1 ∧ π x (f 0) = 1) := by
        rw [hf0]; rintro ⟨h1, h2⟩; exact hflag_diff (h1.trans h2.symm)
      have hne_vec : (fun i => π y (f i)) ≠ (fun i => π x (f i)) := fun h =>
        hflag_diff (by simpa [hf0] using congrFun h 0)
      rw [ite_neg hne1, ite_neg hne_vec]
    · simp only [liftSubsetMat, ite_neg hout_f]

lemma treeBranchTarget_spec {N q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt_inj : Function.Injective tgt) (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s) (hf_tgt : ∀ r, flag ≠ tgt r) (hf_anc : ∀ s, flag ≠ anc s)
    (α : QubitVec q → ℝ) (k : ℕ) (hk : k < q) (p : QubitVec k) :
    treeBranchTarget tgt anc flag hanc_inj hdisj hf_tgt hf_anc α k hk p ∈
      Matrix.unitaryGroup (QubitVec N) ℂ ∧
    (∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) •
          evalCliffordTWord (treeBranchWord fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α k hk p) -
        treeBranchTarget tgt anc flag hanc_inj hdisj hf_tgt hf_anc α k hk p‖ ≤ (2 : ℝ) ^ (-(p_g : ℝ))) ∧
    (∀ (x y : QubitVec N), (∀ r : Fin q, x (anc r) = 0) → x flag = 0 →
      treeBranchTarget tgt anc flag hanc_inj hdisj hf_tgt hf_anc α k hk p y x =
        if (∀ u : Fin N, u ≠ tgt ⟨k, hk⟩ → y u = x u) then
          (if (∀ i : Fin k, x (tgt ⟨i.val, lt_trans i.isLt hk⟩) = p i) then
            treeBranchRot α k hk p (y (tgt ⟨k, hk⟩)) (x (tgt ⟨k, hk⟩))
          else if y (tgt ⟨k, hk⟩) = x (tgt ⟨k, hk⟩) then 1 else 0)
        else 0) := by
  let ctrls : Fin k → Fin N := fun i => tgt ⟨i.val, lt_trans i.isLt hk⟩
  let ancs : Fin k → Fin N := fun i => anc ⟨i.val, lt_trans i.isLt hk⟩
  let hperm := evalCliffordTWord_mcxPattern k ctrls ancs flag (fun r s => hdisj _ _)
    (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (hanc_inj h)))
    (fun s => hf_anc _) (fun r => hf_tgt _) p
  set π := Classical.choose hperm
  have hπ_eval : evalCliffordTWord (mcxPatternWord k ctrls ancs flag (fun r s => hdisj _ _)
      (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (hanc_inj h)))
      (fun s => hf_anc _) p) = permMat π := (Classical.choose_spec hperm).1
  have hU1 : mat1OfQubit (treeBranchRot α k hk p) ∈ Matrix.unitaryGroup (QubitVec 1) ℂ :=
    mat1OfQubit_mem_unitary (treeBranchRot_mem_unitary α k hk p)
  have hU_mem : liftSubsetMat (pairEmb flag (tgt ⟨k, hk⟩) (hf_tgt ⟨k, hk⟩))
      (ctrl1Mat (mat1OfQubit (treeBranchRot α k hk p))) ∈ Matrix.unitaryGroup (QubitVec N) ℂ :=
    liftSubsetMat_mem_unitary _ (ctrl1Mat_mem_unitary hU1)
  have hπ_u : permMat π ∈ Matrix.unitaryGroup (QubitVec N) ℂ := permMat_mem_unitary' π
  have hπH_u : (permMat π)ᴴ ∈ Matrix.unitaryGroup (QubitVec N) ℂ := mem_unitaryGroup_conjTranspose hπ_u
  refine ⟨mul_mem (mul_mem hπH_u hU_mem) hπ_u, ?_,
    treeBranchTarget_entry tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α k hk p⟩
  have hsynth := embed_finiteSynth_spec fsk (pairEmb flag (tgt ⟨k, hk⟩) (hf_tgt ⟨k, hk⟩)) p_g hp_g
    (ctrl1DyadicMat (fsk.entryBits 2 p_g)
      (roundNearestMat (fsk.entryBits 2 p_g) (mat1OfQubit (treeBranchRot α k hk p))))
    (ctrl1Mat_mem_unitary hU1)
    (decodeDyadicMat_ctrl1_err (by positivity) (decodeDyadicMat_roundNearest_err _ _))
  obtain ⟨φ, herr⟩ := hsynth.2
  exact ⟨φ, (permMat_conj_phase_sub_le π _ _ φ hπ_eval _).trans herr⟩

/-- Level-`k` step list for binary-tree state preparation (all `2^k` prefixes at depth `k < q`). -/
def treeLevelSteps {N q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt_inj : Function.Injective tgt) (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s) (hf_tgt : ∀ r, flag ≠ tgt r) (hf_anc : ∀ s, flag ≠ anc s)
    (α : QubitVec q → ℝ) (k : ℕ) (hk : k < q) :
    List (List (CliffordTGate N) × Matrix (QubitVec N) (QubitVec N) ℂ × ℝ) :=
  (List.finRange (2 ^ k)).map fun j =>
    let p := natToQubitVec k j.val
    (treeBranchWord fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α k hk p,
     treeBranchTarget tgt anc flag hanc_inj hdisj hf_tgt hf_anc α k hk p,
     (2 : ℝ) ^ (-(p_g : ℝ)))

/-- All steps for levels `0 .. m - 1` (ordered so level `0` is rightmost = applied first!). -/
def binaryTreeAllSteps {N q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt_inj : Function.Injective tgt) (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s) (hf_tgt : ∀ r, flag ≠ tgt r) (hf_anc : ∀ s, flag ≠ anc s)
    (α : QubitVec q → ℝ) :
    ∀ (m : ℕ), m ≤ q →
      List (List (CliffordTGate N) × Matrix (QubitVec N) (QubitVec N) ℂ × ℝ)
  | 0, _ => []
  | m + 1, hm =>
      treeLevelSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α m hm ++
      binaryTreeAllSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α m (Nat.le_of_succ_le hm)

/-- **Compiled finite-precision binary-tree state preparation word (`binaryTreePrepWord`):**
    Prepares `∑_x α(x) |x⟩` on `tgt : Fin q → Fin N` using `q + 1` clean ancillas (`anc, flag`)
    and `≤ 2^q * (fsk.gateCount 2 p_g + 108 * q + 12)` Clifford+T gates! -/
def binaryTreePrepWord {N q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt_inj : Function.Injective tgt) (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s) (hf_tgt : ∀ r, flag ≠ tgt r) (hf_anc : ∀ s, flag ≠ anc s)
    (α : QubitVec q → ℝ) : List (CliffordTGate N) :=
  (binaryTreeAllSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α q le_rfl).flatMap Prod.fst

/-- Exact spectator-preserving target unitary of `binaryTreePrepWord`. -/
def binaryTreePrepTarget {N q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt_inj : Function.Injective tgt) (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s) (hf_tgt : ∀ r, flag ≠ tgt r) (hf_anc : ∀ s, flag ≠ anc s)
    (α : QubitVec q → ℝ) : Matrix (QubitVec N) (QubitVec N) ℂ :=
  ((binaryTreeAllSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α q le_rfl).map
    (fun s => s.2.1)).prod

/-- Classical synthesis step count for `binaryTreePrepWord`. -/
def binaryTreePrepSteps {q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (α : QubitVec q → ℝ) : ℕ :=
  ∑ k : Fin q, ∑ j : Fin (2 ^ k.val), treeBranchSteps fsk p_g α k.val k.isLt (natToQubitVec k.val j.val)

lemma binaryTreePrepSteps_le {q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (α : QubitVec q → ℝ) :
    binaryTreePrepSteps fsk p_g α ≤ 2 ^ q * fsk.bitOps 2 p_g := by
  have hsum_pow : ∑ k : Fin q, 2 ^ k.val ≤ 2 ^ q := by
    clear α
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have h2 : 2 ^ (q + 1) = 2 ^ q + 2 ^ q := by ring
        omega
  calc binaryTreePrepSteps fsk p_g α
      ≤ ∑ k : Fin q, ∑ _j : Fin (2 ^ k.val), fsk.bitOps 2 p_g := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
        exact fsk.synth_steps_le 2 p_g _ hp_g
    _ = (∑ k : Fin q, 2 ^ k.val) * fsk.bitOps 2 p_g := by
        simp [Finset.sum_const, Finset.card_univ, Finset.sum_mul]
    _ ≤ 2 ^ q * fsk.bitOps 2 p_g := Nat.mul_le_mul_right _ hsum_pow

private lemma binaryTreeAllSteps_length_le {N q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt_inj : Function.Injective tgt) (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s) (hf_tgt : ∀ r, flag ≠ tgt r) (hf_anc : ∀ s, flag ≠ anc s)
    (α : QubitVec q → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ q),
      (binaryTreeAllSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α m hm).length =
        2 ^ m - 1
  | 0, _ => rfl
  | m + 1, hm => by
      have ih := binaryTreeAllSteps_length_le fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α
        m (Nat.le_of_succ_le hm)
      simp only [binaryTreeAllSteps, treeLevelSteps, List.length_append, List.length_map,
        List.length_finRange, ih]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega

lemma binaryTreePrepWord_length_le {N q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt_inj : Function.Injective tgt) (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s) (hf_tgt : ∀ r, flag ≠ tgt r) (hf_anc : ∀ s, flag ≠ anc s)
    (α : QubitVec q → ℝ) :
    (binaryTreePrepWord fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α).length ≤
      2 ^ q * (fsk.gateCount 2 p_g + 108 * q + 12) := by
  have hlen_each : ∀ (m : ℕ) (hm : m ≤ q),
      ∀ s ∈ binaryTreeAllSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α m hm,
        s.1.length ≤ fsk.gateCount 2 p_g + 108 * q + 12 := by
    intro m hm
    induction m with
    | zero => intro _ hs; simp [binaryTreeAllSteps] at hs
    | succ m ih =>
        intro s hs
        simp only [binaryTreeAllSteps, List.mem_append] at hs
        rcases hs with hs | hs
        · simp only [treeLevelSteps, List.mem_map] at hs
          obtain ⟨j, _, rfl⟩ := hs
          exact treeBranchWord_length_le fsk p_g hp_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc
            α m hm (natToQubitVec m j.val)
        · exact ih (Nat.le_of_succ_le hm) s hs
  have hflat : ∀ (L : List (List (CliffordTGate N) × Matrix (QubitVec N) (QubitVec N) ℂ × ℝ)) (B : ℕ),
      (∀ s ∈ L, s.1.length ≤ B) → (L.flatMap Prod.fst).length ≤ L.length * B := by
    intro L B hB
    induction L with
    | nil => simp
    | cons s rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := hB s List.mem_cons_self
        have h2 := ih (fun t ht => hB t (List.mem_cons_of_mem _ ht))
        calc s.1.length + (rest.flatMap Prod.fst).length ≤ B + rest.length * B := Nat.add_le_add h1 h2
          _ = (rest.length + 1) * B := by ring
  calc (binaryTreePrepWord fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α).length
      ≤ (binaryTreeAllSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α q le_rfl).length *
          (fsk.gateCount 2 p_g + 108 * q + 12) := hflat _ _ (hlen_each q le_rfl)
    _ = (2 ^ q - 1) * (fsk.gateCount 2 p_g + 108 * q + 12) := by
          rw [binaryTreeAllSteps_length_le]
    _ ≤ 2 ^ q * (fsk.gateCount 2 p_g + 108 * q + 12) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)

/-- Exact state vector produced after `m ≤ q` levels of `binaryTreePrepTarget` starting from basis state `x₀`. -/
private def treeLevelVec {N q : ℕ} (tgt : Fin q → Fin N) (α : QubitVec q → ℝ) (x₀ : QubitVec N)
    (m : ℕ) (hm : m ≤ q) : QubitVec N → ℂ :=
  fun y =>
    if (∀ u : Fin N, u ∉ Set.range tgt → y u = x₀ u) ∧
       (∀ i : Fin q, m ≤ i.val → y (tgt i) = 0) then
      (treeSubWeight α m hm (fun i : Fin m => y (tgt ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)) : ℂ)
    else 0

private lemma treeLevel_mulVec_list {N q : ℕ}
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt_inj : Function.Injective tgt) (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s) (hf_tgt : ∀ r, flag ≠ tgt r) (hf_anc : ∀ s, flag ≠ anc s)
    (α : QubitVec q → ℝ) (k : ℕ) (hk : k < q) (x₀ : QubitVec N)
    (hanc₀ : ∀ r : Fin q, x₀ (anc r) = 0) (hflag₀ : x₀ flag = 0)
    (L : List (Fin (2 ^ k))) (hnd : L.Nodup) :
    ((L.map fun j => treeBranchTarget tgt anc flag hanc_inj hdisj hf_tgt hf_anc α k hk
        (natToQubitVec k j.val)).prod *ᵥ treeLevelVec tgt α x₀ k (le_of_lt hk)) =
    fun y =>
      if (∀ u : Fin N, u ∉ Set.range tgt → y u = x₀ u) ∧
         (∀ i : Fin q, k + 1 ≤ i.val → y (tgt i) = 0) then
        let p : QubitVec k := fun i => y (tgt ⟨i.val, lt_trans i.isLt hk⟩)
        if qubitVecEquivFin k p ∈ L then
          (treeSubWeight α (k + 1) hk (Fin.snoc p (y (tgt ⟨k, hk⟩))) : ℂ)
        else if y (tgt ⟨k, hk⟩) = 0 then
          (treeSubWeight α k (le_of_lt hk) p : ℂ)
        else 0
      else 0 := by
  have hbranch_entry := treeBranchTarget_entry tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α k hk
  induction L with
  | nil =>
      funext y
      simp only [List.map_nil, List.prod_nil, Matrix.one_mulVec, treeLevelVec, List.not_mem_nil, ↓reduceIte]
      by_cases h1 : (∀ u : Fin N, u ∉ Set.range tgt → y u = x₀ u) ∧ (∀ i : Fin q, k + 1 ≤ i.val → y (tgt i) = 0)
      · rw [ite_pos h1]
        by_cases hyk : y (tgt ⟨k, hk⟩) = 0
        · have hall : ∀ i : Fin q, k ≤ i.val → y (tgt i) = 0 := fun i hi => by
            by_cases hik : i.val = k
            · have : i = ⟨k, hk⟩ := Fin.ext hik; rw [this, hyk]
            · exact h1.2 i (by omega)
          rw [ite_pos hyk, ite_pos ⟨h1.1, hall⟩]
        · have hnot : ¬ ((∀ u : Fin N, u ∉ Set.range tgt → y u = x₀ u) ∧ (∀ i : Fin q, k ≤ i.val → y (tgt i) = 0)) :=
            fun h => hyk (h.2 ⟨k, hk⟩ le_rfl)
          rw [ite_neg hyk, ite_neg hnot]
      · have hnot : ¬ ((∀ u : Fin N, u ∉ Set.range tgt → y u = x₀ u) ∧ (∀ i : Fin q, k ≤ i.val → y (tgt i) = 0)) :=
          fun h => h1 ⟨h.1, fun i hi => h.2 i (by omega)⟩
        rw [ite_neg h1, ite_neg hnot]
  | cons j0 rest ih =>
      rw [List.nodup_cons] at hnd
      have hih := ih hnd.2
      simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, hih]
      let p0 := natToQubitVec k j0.val
      funext y
      simp only [Matrix.mulVec, dotProduct]
      -- Only `x` matching `y` outside `tgt ⟨k, hk⟩` can have nonzero branch entry!
      let y0 := Function.update y (tgt ⟨k, hk⟩) 0
      let y1 := Function.update y (tgt ⟨k, hk⟩) 1
      have hsum_two : ∀ (g : QubitVec N → ℂ),
          (∀ x, (¬ ∀ u, u ≠ tgt ⟨k, hk⟩ → y u = x u) → g x = 0) →
          ∑ x : QubitVec N, g x = g y0 + g y1 := by
        intro g hg
        have hsub : ∀ x ∈ Finset.univ, x ∉ ({y0, y1} : Finset (QubitVec N)) → g x = 0 := by
          intro x _ hx
          apply hg; intro hout; apply hx
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases qbit_cases (x (tgt ⟨k, hk⟩)) with h0 | h1
          · left; funext u; by_cases hu : u = tgt ⟨k, hk⟩
            · subst hu; simp [y0, h0]
            · simp [y0, hu, (hout u hu).symm]
          · right; funext u; by_cases hu : u = tgt ⟨k, hk⟩
            · subst hu; simp [y1, h1]
            · simp [y1, hu, (hout u hu).symm]
        rw [← Finset.sum_subset (Finset.subset_univ ({y0, y1} : Finset (QubitVec N))) hsub]
        have hne : y0 ≠ y1 := fun h => by
          have := congrFun h (tgt ⟨k, hk⟩); simp [y0, y1] at this
        rw [Finset.sum_pair hne]
      have hcond_same : ∀ (b : Qubit),
          ((∀ u : Fin N, u ∉ Set.range tgt → Function.update y (tgt ⟨k, hk⟩) b u = x₀ u) ∧
           (∀ i : Fin q, k + 1 ≤ i.val → Function.update y (tgt ⟨k, hk⟩) b (tgt i) = 0)) ↔
          ((∀ u : Fin N, u ∉ Set.range tgt → y u = x₀ u) ∧
           (∀ i : Fin q, k + 1 ≤ i.val → y (tgt i) = 0)) := by
        intro b; constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun u hu => ?_, fun i hi => ?_⟩
        · have hne : u ≠ tgt ⟨k, hk⟩ := fun h => hu ⟨⟨k, hk⟩, h.symm⟩
          simpa [Function.update_of_ne hne] using h1 u hu
        · have hne : tgt i ≠ tgt ⟨k, hk⟩ := htgt_inj.ne (by simp [Fin.ext_iff]; omega)
          simpa [Function.update_of_ne hne] using h2 i hi
        · have hne : u ≠ tgt ⟨k, hk⟩ := fun h => hu ⟨⟨k, hk⟩, h.symm⟩
          simpa [Function.update_of_ne hne] using h1 u hu
        · have hne : tgt i ≠ tgt ⟨k, hk⟩ := htgt_inj.ne (by simp [Fin.ext_iff]; omega)
          simpa [Function.update_of_ne hne] using h2 i hi
      by_cases hok : (∀ u : Fin N, u ∉ Set.range tgt → y u = x₀ u) ∧
          (∀ i : Fin q, k + 1 ≤ i.val → y (tgt i) = 0)
      · rw [ite_pos hok]
        have hanc_x : ∀ x : QubitVec N,
            ((∀ u : Fin N, u ∉ Set.range tgt → x u = x₀ u) ∧
             (∀ i : Fin q, k + 1 ≤ i.val → x (tgt i) = 0)) →
            (∀ r : Fin q, x (anc r) = 0) ∧ x flag = 0 := by
          intro x hx
          exact ⟨fun r => by rw [hx.1 (anc r) (fun ⟨i, hi⟩ => hdisj i r hi)]; exact hanc₀ r,
            by rw [hx.1 flag (fun ⟨i, hi⟩ => hf_tgt i hi.symm)]; exact hflag₀⟩
        rw [hsum_two _ (fun x hx => by
          by_cases hxk : (∀ u : Fin N, u ∉ Set.range tgt → x u = x₀ u) ∧
              (∀ i : Fin q, k + 1 ≤ i.val → x (tgt i) = 0)
          · have hax := hanc_x x hxk
            rw [hbranch_entry p0 x y hax.1 hax.2, ite_neg hx, zero_mul]
          · rw [ite_neg hxk, mul_zero])]
        have hok0 := (hcond_same 0).mpr hok
        have hok1 := (hcond_same 1).mpr hok
        have hax0 := hanc_x y0 hok0
        have hax1 := hanc_x y1 hok1
        rw [hbranch_entry p0 y0 y hax0.1 hax0.2, hbranch_entry p0 y1 y hax1.1 hax1.2]
        have hout0 : ∀ u : Fin N, u ≠ tgt ⟨k, hk⟩ → y u = y0 u := fun u hu => by simp [y0, hu]
        have hout1 : ∀ u : Fin N, u ≠ tgt ⟨k, hk⟩ → y u = y1 u := fun u hu => by simp [y1, hu]
        rw [ite_pos hout0, ite_pos hout1, ite_pos hok0, ite_pos hok1]
        have hp_y0 : (fun i : Fin k => y0 (tgt ⟨i.val, lt_trans i.isLt hk⟩)) =
            fun i : Fin k => y (tgt ⟨i.val, lt_trans i.isLt hk⟩) :=
          funext fun i => (hout0 _ (htgt_inj.ne (by simp [Fin.ext_iff]; exact ne_of_lt i.isLt))).symm
        have hp_y1 : (fun i : Fin k => y1 (tgt ⟨i.val, lt_trans i.isLt hk⟩)) =
            fun i : Fin k => y (tgt ⟨i.val, lt_trans i.isLt hk⟩) :=
          funext fun i => (hout1 _ (htgt_inj.ne (by simp [Fin.ext_iff]; exact ne_of_lt i.isLt))).symm
        set py : QubitVec k := fun i => y (tgt ⟨i.val, lt_trans i.isLt hk⟩)
        have hpy0 : (∀ i : Fin k, y0 (tgt ⟨i.val, lt_trans i.isLt hk⟩) = p0 i) ↔ py = p0 :=
          ⟨fun h => funext fun i => by simpa [py, ← hp_y0] using h i,
           fun h i => by simpa [py, ← hp_y0] using congrFun h i⟩
        have hpy1 : (∀ i : Fin k, y1 (tgt ⟨i.val, lt_trans i.isLt hk⟩) = p0 i) ↔ py = p0 :=
          ⟨fun h => funext fun i => by simpa [py, ← hp_y1] using h i,
           fun h i => by simpa [py, ← hp_y1] using congrFun h i⟩
        have hidx_eq : qubitVecEquivFin k py = j0 ↔ py = p0 := by
          constructor
          · intro h; dsimp only [p0]; rw [← h]; exact ((qubitVecEquivFin k).left_inv py).symm
          · intro h; rw [h]; exact (qubitVecEquivFin k).right_inv j0
        by_cases hmatch : py = p0
        · have hj0_eq : qubitVecEquivFin k py = j0 := hidx_eq.mpr hmatch
          have hnot_rest : qubitVecEquivFin k py ∉ rest := by rw [hj0_eq]; exact hnd.1
          rw [ite_pos (hpy0.mpr hmatch), ite_pos (hpy1.mpr hmatch),
            ite_pos (List.mem_cons.mpr (Or.inl hj0_eq)),
            hp_y0, hp_y1, ite_neg hnot_rest, ite_neg hnot_rest]
          have hy0_k : y0 (tgt ⟨k, hk⟩) = 0 := by simp [y0]
          have hy1_k : y1 (tgt ⟨k, hk⟩) = 1 := by simp [y1]
          rw [hy0_k, hy1_k, ite_pos rfl, ite_neg (by decide : (1 : Qubit) ≠ 0), mul_zero, add_zero,
            mul_comm, ← hmatch]
          exact treeBranchRot_apply_zero α k hk py (y (tgt ⟨k, hk⟩))
        · have hj0_ne : qubitVecEquivFin k py ≠ j0 := mt hidx_eq.mp hmatch
          rw [ite_neg (mt hpy0.mp hmatch), ite_neg (mt hpy1.mp hmatch), hp_y0, hp_y1]
          have hy0_k : y0 (tgt ⟨k, hk⟩) = 0 := by simp [y0]
          have hy1_k : y1 (tgt ⟨k, hk⟩) = 1 := by simp [y1]
          rw [hy0_k, hy1_k]
          have hmem_iff : qubitVecEquivFin k py ∈ j0 :: rest ↔ qubitVecEquivFin k py ∈ rest := by
            simp [hj0_ne]
          rcases qbit_cases (y (tgt ⟨k, hk⟩)) with hyk | hyk
          · rw [hyk, ite_pos rfl, ite_neg (by decide : (0 : Qubit) ≠ 1), one_mul, zero_mul, add_zero]
            by_cases hr : qubitVecEquivFin k py ∈ rest
            · rw [ite_pos hr, ite_pos (hmem_iff.mpr hr)]
            · rw [ite_neg hr, ite_neg (mt hmem_iff.mp hr), ite_pos rfl]
          · rw [hyk]
            simp only [show (1 : Qubit) ≠ 0 by decide, ↓reduceIte, zero_mul, one_mul, zero_add]
            by_cases hr : qubitVecEquivFin k py ∈ rest
            · rw [ite_pos hr, ite_pos (hmem_iff.mpr hr)]
            · rw [ite_neg hr, ite_neg (mt hmem_iff.mp hr)]
      · rw [ite_neg hok]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hxk : (∀ u : Fin N, u ∉ Set.range tgt → x u = x₀ u) ∧
            (∀ i : Fin q, k + 1 ≤ i.val → x (tgt i) = 0)
        · have hax : (∀ r : Fin q, x (anc r) = 0) ∧ x flag = 0 :=
            ⟨fun r => by rw [hxk.1 (anc r) (fun ⟨i, hi⟩ => hdisj i r hi)]; exact hanc₀ r,
             by rw [hxk.1 flag (fun ⟨i, hi⟩ => hf_tgt i hi.symm)]; exact hflag₀⟩
          have hnot_out : ¬ ∀ u : Fin N, u ≠ tgt ⟨k, hk⟩ → y u = x u := by
            intro hout; apply hok
            refine ⟨fun u hu => ?_, fun i hi => ?_⟩
            · rw [hout u (fun h => hu ⟨⟨k, hk⟩, h.symm⟩)]; exact hxk.1 u hu
            · rw [hout (tgt i) (htgt_inj.ne (by simp [Fin.ext_iff]; omega))]; exact hxk.2 i hi
          rw [hbranch_entry p0 x y hax.1 hax.2, ite_neg hnot_out, zero_mul]
        · rw [ite_neg hxk, mul_zero]

/-- **Main Theorem for Finite-Precision Binary-Tree State Preparation (`evalCliffordTWord_binaryTreePrep`):**
    1. `binaryTreePrepTarget` is unitary on `QubitVec N`,
    2. `binaryTreePrepWord` has length `≤ 2^q * (fsk.gateCount 2 p_g + 108 * q + 12)` and
       approximates `binaryTreePrepTarget` in L2 operator norm to `≤ 2^q * 2^{-p_g}` up to global phase,
    3. On EVERY basis state `x₀` with `tgt = 0, anc = 0, flag = 0`, `binaryTreePrepTarget` prepares
       the EXACT state `∑_x α(x) |x⟩` on `tgt` while returning `anc, flag` to `0` and leaving ALL
       other spectator wires completely untouched! -/
theorem evalCliffordTWord_binaryTreePrep {N q : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (tgt anc : Fin q → Fin N) (flag : Fin N)
    (htgt_inj : Function.Injective tgt) (hanc_inj : Function.Injective anc)
    (hdisj : ∀ r s, tgt r ≠ anc s) (hf_tgt : ∀ r, flag ≠ tgt r) (hf_anc : ∀ s, flag ≠ anc s)
    (α : QubitVec q → ℝ) (hnn : ∀ x, 0 ≤ α x) (hnorm : ∑ x : QubitVec q, (α x) ^ 2 = 1) :
    binaryTreePrepTarget fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α ∈
      Matrix.unitaryGroup (QubitVec N) ℂ ∧
    (∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) •
          evalCliffordTWord (binaryTreePrepWord fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α) -
        binaryTreePrepTarget fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α‖ ≤
        (2 : ℝ) ^ q * (2 : ℝ) ^ (-(p_g : ℝ))) ∧
    (∀ x₀ y : QubitVec N, (∀ i : Fin q, x₀ (tgt i) = 0) → (∀ r : Fin q, x₀ (anc r) = 0) → x₀ flag = 0 →
      binaryTreePrepTarget fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α y x₀ =
        if (∀ u : Fin N, u ∉ Set.range tgt → y u = x₀ u) then
          (α (fun i => y (tgt i)) : ℂ)
        else 0) := by
  have hsteps_ok : ∀ (m : ℕ) (hm : m ≤ q),
      ∀ s ∈ binaryTreeAllSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α m hm,
        s.2.1 ∈ Matrix.unitaryGroup (QubitVec N) ℂ ∧
        ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord s.1 - s.2.1‖ ≤ s.2.2 := by
    intro m hm
    induction m with
    | zero => intro _ hs; simp [binaryTreeAllSteps] at hs
    | succ m ih =>
        intro s hs
        simp only [binaryTreeAllSteps, List.mem_append] at hs
        rcases hs with hs | hs
        · simp only [treeLevelSteps, List.mem_map] at hs
          obtain ⟨j, _, rfl⟩ := hs
          have hsp := treeBranchTarget_spec fsk p_g hp_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc
            α m hm (natToQubitVec m j.val)
          exact ⟨hsp.1, hsp.2.1⟩
        · exact ih (Nat.le_of_succ_le hm) s hs
  have htel := list_word_compile_telescope
    (binaryTreeAllSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α q le_rfl)
    (hsteps_ok q le_rfl)
  refine ⟨htel.1, ?_, ?_⟩
  · obtain ⟨φ, herr⟩ := htel.2
    refine ⟨φ, herr.trans ?_⟩
    have hsum_err : ∀ (m : ℕ) (hm : m ≤ q),
        ((binaryTreeAllSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α m hm).map
          (fun s => s.2.2)).sum = ((2 ^ m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
      intro m hm
      induction m with
      | zero => simp [binaryTreeAllSteps]
      | succ m ih =>
          simp only [binaryTreeAllSteps, treeLevelSteps, List.map_append, List.sum_append,
            List.map_map, Function.comp_def, List.map_const', List.length_finRange,
            List.sum_replicate, nsmul_eq_mul, ih (Nat.le_of_succ_le hm)]
          have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
          have h2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by norm_num)
          rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
            Nat.cast_one, pow_succ]
          ring
    rw [hsum_err q le_rfl]
    have hle : ((2 ^ q - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ q := by
      have : (2 ^ q - 1 : ℕ) ≤ 2 ^ q := Nat.sub_le _ _
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  · intro x₀ y htgt₀ hanc₀ hflag₀
    have hcol : ∀ (m : ℕ) (hm : m ≤ q),
        ((binaryTreeAllSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α m hm).map
          (fun s => s.2.1)).prod *ᵥ treeLevelVec tgt α x₀ 0 (Nat.zero_le q) =
        treeLevelVec tgt α x₀ m hm := by
      intro m hm
      induction m with
      | zero => simp [binaryTreeAllSteps]
      | succ m ih =>
          simp only [binaryTreeAllSteps, List.map_append, List.prod_append, ← Matrix.mulVec_mulVec,
            ih (Nat.le_of_succ_le hm)]
          have hmap : (treeLevelSteps fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α m hm).map
              (fun s => s.2.1) =
              (List.finRange (2 ^ m)).map fun j =>
                treeBranchTarget tgt anc flag hanc_inj hdisj hf_tgt hf_anc α m hm (natToQubitVec m j.val) := by
            simp [treeLevelSteps, List.map_map, Function.comp_def]
          rw [hmap, treeLevel_mulVec_list tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α m hm x₀
            hanc₀ hflag₀ (List.finRange (2 ^ m)) (List.nodup_finRange (2 ^ m))]
          funext z
          simp only [treeLevelVec, List.mem_finRange, ↓reduceIte]
          by_cases hok : (∀ u : Fin N, u ∉ Set.range tgt → z u = x₀ u) ∧
              (∀ i : Fin q, m + 1 ≤ i.val → z (tgt i) = 0)
          · rw [ite_pos hok, ite_pos hok]
            congr 2; funext i; cases i using Fin.lastCases with
            | cast i' => simp [Fin.snoc_castSucc]
            | last => simp [Fin.snoc_last]
          · rw [ite_neg hok, ite_neg hok]
    have hbasis : treeLevelVec tgt α x₀ 0 (Nat.zero_le q) = fun z => if z = x₀ then 1 else 0 := by
      funext z
      simp only [treeLevelVec]
      have hiff : ((∀ u : Fin N, u ∉ Set.range tgt → z u = x₀ u) ∧
          (∀ i : Fin q, 0 ≤ i.val → z (tgt i) = 0)) ↔ z = x₀ := by
        constructor
        · rintro ⟨ho, ht⟩; funext u
          by_cases hu : u ∈ Set.range tgt
          · obtain ⟨i, rfl⟩ := hu; rw [ht i (Nat.zero_le _), htgt₀ i]
          · exact ho u hu
        · rintro rfl; exact ⟨fun _ _ => rfl, fun i _ => htgt₀ i⟩
      by_cases hzx : z = x₀
      · rw [ite_pos hzx, ite_pos (hiff.mpr hzx)]
        have hfe : (fun i : Fin 0 => z (tgt ⟨i.val, lt_of_lt_of_le i.isLt (Nat.zero_le q)⟩)) = Fin.elim0 :=
          funext fun i => Fin.elim0 i
        rw [hfe, treeSubWeight_zero α hnorm, Complex.ofReal_one]
      · rw [ite_neg hzx, ite_neg (mt hiff.mp hzx)]
    have hev := congrFun (hcol q le_rfl) y
    rw [hbasis] at hev
    have hmv : ∀ (M : Matrix (QubitVec N) (QubitVec N) ℂ),
        (M *ᵥ fun z => if z = x₀ then (1 : ℂ) else 0) y = M y x₀ := fun M => by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single x₀]
      · simp
      · intro z _ hz; simp [hz]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hmv] at hev
    change binaryTreePrepTarget fsk p_g tgt anc flag htgt_inj hanc_inj hdisj hf_tgt hf_anc α y x₀ = _ at hev
    rw [hev]
    simp only [treeLevelVec]
    have hq_vac : ∀ i : Fin q, q ≤ i.val → y (tgt i) = 0 := fun i hi => absurd i.isLt (not_lt_of_ge hi)
    by_cases ho : ∀ u : Fin N, u ∉ Set.range tgt → y u = x₀ u
    · rw [ite_pos ho, ite_pos ⟨ho, hq_vac⟩]
      exact congrArg (fun r : ℝ => (r : ℂ)) (treeSubWeight_full α hnn _)
    · rw [ite_neg ho, ite_neg (fun h => ho h.1)]

end BinaryTreeStatePrep

/-! ## Section 3: Compiled Inverse Quantum Fourier Transform (`compiledInvQFTWord`) -/

section CompiledInvQFT

/-- Single-qubit phase gate `diag(1, exp(i θ))` on `QubitVec 1`. -/
def phase1MatQ (θ : ℝ) : Matrix (QubitVec 1) (QubitVec 1) ℂ :=
  Matrix.diagonal fun x => if x 0 = 1 then Complex.exp (Complex.I * (θ : ℂ)) else 1

lemma phase1MatQ_mem_unitary (θ : ℝ) : phase1MatQ θ ∈ Matrix.unitaryGroup (QubitVec 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phase1MatQ, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single x]
  · by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]
      rcases qbit_cases (x 0) with h | h
      · simp [h]
      · simp only [h, ↓reduceIte, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        have h0 : (starRingEnd ℂ) (Complex.I * (θ : ℂ)) + Complex.I * (θ : ℂ) = 0 := by
          simp [Complex.conj_ofReal]
        rw [h0, Complex.exp_zero]
    · simp [hxy]
  · intro z _ hz; simp [hz]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Little-endian `q`-qubit forward QFT matrix: `qftBitMat q y j = qftMat (2^q) (toFin y) (toFin j)`. -/
def qftBitMat (q : ℕ) : Matrix (QubitVec q) (QubitVec q) ℂ :=
  fun y j => qftMat (2 ^ q) (qubitVecEquivFin q y) (qubitVecEquivFin q j)

/-- Bit-reversed `q`-qubit forward QFT matrix: `qftRevMat q y j = qftBitMat q (rev y) j`. -/
def qftRevMat (q : ℕ) : Matrix (QubitVec q) (QubitVec q) ℂ :=
  fun y j => qftBitMat q (fun i => y i.rev) j

/-- Exact bit-reversal permutation `x ↦ (fun i => x i.rev)` on `QubitVec q`. -/
def bitRevEquiv (q : ℕ) : QubitVec q ≃ QubitVec q where
  toFun := fun x i => x i.rev
  invFun := fun x i => x i.rev
  left_inv := fun x => funext fun i => by simp
  right_inv := fun x => funext fun i => by simp

lemma qftBitMat_eq_perm_mul_qftRev (q : ℕ) :
    qftBitMat q = permMat (bitRevEquiv q) * qftRevMat q := by
  ext y j
  simp only [Matrix.mul_apply, permMat]
  rw [Finset.sum_eq_single (bitRevEquiv q y)]
  · have hsym : (fun i : Fin q => y i.rev.rev) = y := funext fun i => by simp
    simp only [qftRevMat, bitRevEquiv, Equiv.coe_fn_mk, hsym, ↓reduceIte, one_mul]
  · intro z _ hz
    have hne : y ≠ bitRevEquiv q z := fun h => hz (by rw [h]; exact ((bitRevEquiv q).left_inv z).symm)
    simp [hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma qftRevMat_mem_unitary (q : ℕ) : qftRevMat q ∈ Matrix.unitaryGroup (QubitVec q) ℂ := by
  have hqft := qftMat_unitary (Nat.pow_pos (show 0 < 2 by norm_num) : 0 < 2 ^ q)
  have h1 : (qftMat (2 ^ q))ᴴ * qftMat (2 ^ q) = 1 := Matrix.mem_unitaryGroup_iff'.mp hqft
  let e : QubitVec q ≃ Fin (2 ^ q) := (bitRevEquiv q).trans (qubitVecEquivFin q)
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, qftRevMat, qftBitMat, Matrix.one_apply]
  rw [← Equiv.sum_comp e.symm]
  have hsum : ∑ k : Fin (2 ^ q),
      star (qftMat (2 ^ q) (qubitVecEquivFin q fun i => (e.symm k) i.rev) (qubitVecEquivFin q x)) *
        qftMat (2 ^ q) (qubitVecEquivFin q fun i => (e.symm k) i.rev) (qubitVecEquivFin q y) =
      ∑ k : Fin (2 ^ q), star (qftMat (2 ^ q) k (qubitVecEquivFin q x)) *
        qftMat (2 ^ q) k (qubitVecEquivFin q y) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : qubitVecEquivFin q (fun i => (e.symm k) i.rev) = k := e.apply_symm_apply k
    rw [hk]
  rw [hsum]
  have hxy := congrFun (congrFun h1 (qubitVecEquivFin q x)) (qubitVecEquivFin q y)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hxy
  rw [hxy]
  by_cases heq : x = y
  · rw [ite_pos heq, ite_pos (congrArg _ heq)]
  · rw [ite_neg heq, ite_neg ((qubitVecEquivFin q).injective.ne heq)]

/-- Exact Clifford+T bit-reversal word on `q` qubits (`≤ 3 * (q / 2)` CNOTs, 0 ancillas, 0 error). -/
def bitRevWord (q : ℕ) : List (CliffordTGate q) :=
  (List.finRange (q / 2)).flatMap fun k =>
    let i : Fin q := ⟨k.val, by omega⟩
    let j : Fin q := i.rev
    swapWord i j (by
      intro h
      have hval := congrArg Fin.val h
      simp only [i, j, Fin.val_rev] at hval
      omega)

lemma bitRevWord_length_le (q : ℕ) : (bitRevWord q).length ≤ 2 * q := by
  simp only [bitRevWord, List.length_flatMap, swapWord_length, List.map_const', List.length_finRange,
    List.sum_replicate, smul_eq_mul]
  omega

private lemma evalCliffordTWord_bitRev_list (q : ℕ) (L : List (Fin (q / 2))) (hnd : L.Nodup) :
    ∃ π : QubitVec q ≃ QubitVec q,
      evalCliffordTWord (L.flatMap fun k =>
        let i : Fin q := ⟨k.val, by omega⟩
        swapWord i i.rev (by intro h; have := congrArg Fin.val h; simp [i, Fin.val_rev] at this; omega)) =
      permMat π ∧
      ∀ x (u : Fin q), π x u =
        if (∃ k ∈ L, u.val = k.val ∨ u.val = q - 1 - k.val) then x u.rev else x u := by
  induction L with
  | nil =>
      exact ⟨Equiv.refl _, by simp [evalCliffordTWord, permMat_one], fun _ _ => by simp⟩
  | cons k0 rest ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨π_r, heval_r, hspec_r⟩ := ih hnd.2
      let i0 : Fin q := ⟨k0.val, by omega⟩
      have hne0 : i0 ≠ i0.rev := by
        intro h; have := congrArg Fin.val h; simp [i0, Fin.val_rev] at this; omega
      refine ⟨π_r.trans (swapBitsEquiv i0 i0.rev), ?_, ?_⟩
      · simp only [List.flatMap_cons, evalCliffordTWord_append, heval_r]
        rw [evalCliffordTWord_swap, permMat_mul]
      · intro x u
        dsimp only [Equiv.trans_apply, swapBitsEquiv, Equiv.coe_fn_mk]
        have hi0_not : ¬ ∃ k ∈ rest, i0.val = k.val ∨ i0.val = q - 1 - k.val := by
          rintro ⟨k, hk, h | h⟩
          · dsimp only [i0] at h
            exact hnd.1 ((Fin.ext h : k0 = k) ▸ hk)
          · have hk1 := k.isLt; have hk2 := k0.isLt; dsimp [i0] at h; omega
        have hj0_not : ¬ ∃ k ∈ rest, i0.rev.val = k.val ∨ i0.rev.val = q - 1 - k.val := by
          rintro ⟨k, hk, h | h⟩
          · have hk1 := k.isLt; have hk2 := k0.isLt; simp [i0, Fin.val_rev] at h; omega
          · have hk1 := k.isLt; have hk2 := k0.isLt; simp [i0, Fin.val_rev] at h
            exact hnd.1 ((Fin.ext (by omega) : k0 = k) ▸ hk)
        by_cases hui : u = i0
        · subst hui
          rw [ite_pos rfl, hspec_r x i0.rev, ite_neg hj0_not,
            ite_pos ⟨k0, List.mem_cons_self, Or.inl rfl⟩]
        · by_cases huj : u = i0.rev
          · subst huj
            rw [ite_neg hui, ite_pos rfl, hspec_r x i0, ite_neg hi0_not,
              ite_pos ⟨k0, List.mem_cons_self, Or.inr (by simp [i0, Fin.val_rev]; omega)⟩]
            simp
          · rw [ite_neg hui, ite_neg huj, hspec_r x u]
            have hnot0 : ¬ (u.val = k0.val ∨ u.val = q - 1 - k0.val) := by
              rintro (h | h)
              · exact hui (Fin.ext h)
              · exact huj (Fin.ext (by simp [i0, Fin.val_rev, h]; omega))
            have hiff : (∃ k ∈ k0 :: rest, u.val = k.val ∨ u.val = q - 1 - k.val) ↔
                (∃ k ∈ rest, u.val = k.val ∨ u.val = q - 1 - k.val) := by
              constructor
              · rintro ⟨k, hk, h⟩; rcases List.mem_cons.mp hk with rfl | hk
                · exact False.elim (hnot0 h)
                · exact ⟨k, hk, h⟩
              · rintro ⟨k, hk, h⟩; exact ⟨k, List.mem_cons_of_mem _ hk, h⟩
            by_cases hr : ∃ k ∈ rest, u.val = k.val ∨ u.val = q - 1 - k.val
            · rw [ite_pos hr, ite_pos (hiff.mpr hr)]
            · rw [ite_neg hr, ite_neg (mt hiff.mp hr)]

lemma evalCliffordTWord_bitRev (q : ℕ) :
    evalCliffordTWord (bitRevWord q) = permMat (bitRevEquiv q) := by
  obtain ⟨π, heval, hspec⟩ := evalCliffordTWord_bitRev_list q (List.finRange (q / 2)) (List.nodup_finRange _)
  rw [bitRevWord, heval]
  congr 1; apply Equiv.ext; intro x; funext u
  rw [hspec x u]
  dsimp only [bitRevEquiv, Equiv.coe_fn_mk]
  by_cases hlt : u.val < q / 2
  · rw [ite_pos ⟨⟨u.val, hlt⟩, List.mem_finRange _, Or.inl rfl⟩]
  · by_cases hgt : q - 1 - u.val < q / 2
    · have hback : u.val = q - 1 - (q - 1 - u.val) := by have := u.isLt; omega
      rw [ite_pos ⟨⟨q - 1 - u.val, hgt⟩, List.mem_finRange _, Or.inr hback⟩]
    · have hmid : u.rev = u := Fin.ext (by simp [Fin.val_rev]; have := u.isLt; omega)
      split_ifs <;> simp [hmid]

/-- Controlled-phase layer for QFT step `q + 1`: applies `CP_{k+1, 0}(2π / 2^{k+2})` for `k : Fin q`. -/
def qftCtrlPhaseSteps (fsk : FiniteSynthSpec) (p_g q : ℕ) :
    List (List (CliffordTGate (q + 1)) × Matrix (QubitVec (q + 1)) (QubitVec (q + 1)) ℂ × ℝ) :=
  (List.finRange q).map fun k =>
    let θ := 2 * Real.pi / (2 : ℝ) ^ (k.val + 2)
    let U := ctrl1Mat (phase1MatQ θ)
    let b := fsk.entryBits 2 p_g
    let emb := pairEmb k.succ (0 : Fin (q + 1)) (Fin.succ_ne_zero k)
    (embedCliffordTWord emb (fsk.synth 2 p_g (ctrl1DyadicMat b (roundNearestMat b (phase1MatQ θ)))),
     liftSubsetMat emb U,
     (2 : ℝ) ^ (-(p_g : ℝ)))

private lemma liftSubsetMat_ctrlPhase_eq {q : ℕ} (k : Fin q) (θ : ℝ) :
    liftSubsetMat (pairEmb k.succ (0 : Fin (q + 1)) (Fin.succ_ne_zero k)) (ctrl1Mat (phase1MatQ θ)) =
    Matrix.diagonal fun y : QubitVec (q + 1) =>
      if y k.succ = 1 ∧ y 0 = 1 then Complex.exp (Complex.I * (θ : ℂ)) else 1 := by
  ext x y
  set f := pairEmb k.succ (0 : Fin (q + 1)) (Fin.succ_ne_zero k)
  have hf0 : f 0 = k.succ := rfl
  have hf1 : f 1 = 0 := rfl
  simp only [liftSubsetMat, ctrl1Mat, phase1MatQ, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_pos (fun _ _ => rfl)]
    simp only [↓reduceIte, hf0]
    by_cases hk1 : x k.succ = 1
    · rw [ite_pos ⟨hk1, hk1⟩]
      change (if x (f 1) = 1 then Complex.exp (Complex.I * ↑θ) else 1) = _
      rw [hf1]
      by_cases h01 : x 0 = 1 <;> simp [hk1, h01]
    · rw [ite_neg (fun h => hk1 h.1), ite_neg (fun h => hk1 h.1)]
  · rw [ite_neg hxy]
    by_cases ho : ∀ j : Fin (q + 1), j ∉ Set.range f → x j = y j
    · rw [ite_pos ho]
      have hne_sub : (fun i : Fin 2 => x (f i)) ≠ (fun i : Fin 2 => y (f i)) := by
        intro h; apply hxy; funext j
        by_cases hj : j ∈ Set.range f
        · obtain ⟨i, rfl⟩ := hj; exact congrFun h i
        · exact ho j hj
      by_cases hk : x (f 0) = 1 ∧ y (f 0) = 1
      · rw [ite_pos hk]
        have hne1 : (fun i : Fin 1 => x (f i.succ)) ≠ (fun i : Fin 1 => y (f i.succ)) := by
          intro h; apply hne_sub; funext i; fin_cases i
          · exact hk.1.trans hk.2.symm
          · exact congrFun h 0
        rw [ite_neg hne1]
      · rw [ite_neg hk, ite_neg hne_sub]
    · rw [ite_neg ho]

/-- Inductive bit-reversed forward QFT Clifford+T word on `q` qubits (`0` ancillas). -/
def qftRevWord (fsk : FiniteSynthSpec) (p_g : ℕ) : ∀ (q : ℕ), List (CliffordTGate q)
  | 0 => []
  | q + 1 =>
      [.H (0 : Fin (q + 1))] ++
      (qftCtrlPhaseSteps fsk p_g q).flatMap Prod.fst ++
      embedCliffordTWord ⟨Fin.succ, Fin.succ_injective q⟩ (qftRevWord fsk p_g q)

/-- **Compiled `q`-qubit inverse QFT Clifford+T word (`compiledInvQFTWord`):**
    Exact adjoint of `bitRevWord q ++ qftRevWord fsk p_g q`, using `0` ancillas and
    `≤ q^2 * fsk.gateCount 2 p_g + 3 * q` Clifford+T gates! -/
def compiledInvQFTWord (fsk : FiniteSynthSpec) (p_g q : ℕ) : List (CliffordTGate q) :=
  adjointCliffordTWord (bitRevWord q ++ qftRevWord fsk p_g q)

/-- Classical synthesis step count for `compiledInvQFTWord`. -/
def compiledInvQFTSteps (fsk : FiniteSynthSpec) (p_g : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 =>
      (∑ k : Fin q,
        let b := fsk.entryBits 2 p_g
        let θ := 2 * Real.pi / (2 : ℝ) ^ (k.val + 2)
        fsk.synthSteps 2 p_g (ctrl1DyadicMat b (roundNearestMat b (phase1MatQ θ)))) +
      compiledInvQFTSteps fsk p_g q

lemma compiledInvQFTSteps_le (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g) :
    ∀ q, compiledInvQFTSteps fsk p_g q ≤ q ^ 2 * fsk.bitOps 2 p_g
  | 0 => by simp [compiledInvQFTSteps]
  | q + 1 => by
      have ih := compiledInvQFTSteps_le fsk p_g hp_g q
      have h1 : ∑ k : Fin q, fsk.synthSteps 2 p_g
          (ctrl1DyadicMat (fsk.entryBits 2 p_g)
            (roundNearestMat (fsk.entryBits 2 p_g) (phase1MatQ (2 * Real.pi / (2 : ℝ) ^ (k.val + 2))))) ≤
          q * fsk.bitOps 2 p_g := by
        calc _ ≤ ∑ _k : Fin q, fsk.bitOps 2 p_g := Finset.sum_le_sum fun k _ => fsk.synth_steps_le 2 p_g _ hp_g
          _ = q * fsk.bitOps 2 p_g := by simp
      simp only [compiledInvQFTSteps]
      have hq : q + q ^ 2 ≤ (q + 1) ^ 2 := by nlinarith
      calc _ ≤ q * fsk.bitOps 2 p_g + q ^ 2 * fsk.bitOps 2 p_g := Nat.add_le_add h1 ih
        _ = (q + q ^ 2) * fsk.bitOps 2 p_g := by ring
        _ ≤ (q + 1) ^ 2 * fsk.bitOps 2 p_g := Nat.mul_le_mul_right _ hq

private lemma qftRevWord_length_le (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g) :
    ∀ q, (qftRevWord fsk p_g q).length ≤ q ^ 2 * fsk.gateCount 2 p_g + q
  | 0 => by simp [qftRevWord]
  | q + 1 => by
      have ih := qftRevWord_length_le fsk p_g hp_g q
      have hcp : ((qftCtrlPhaseSteps fsk p_g q).flatMap Prod.fst).length ≤ q * fsk.gateCount 2 p_g := by
        have h1 := list_length_flatMap_le (qftCtrlPhaseSteps fsk p_g q) Prod.fst (fsk.gateCount 2 p_g) (by
          intro s hs
          simp only [qftCtrlPhaseSteps, List.mem_map] at hs
          obtain ⟨k, _, rfl⟩ := hs
          simp only [embedCliffordTWord_length]
          exact fsk.synth_length_le 2 p_g _ hp_g)
        simpa [qftCtrlPhaseSteps] using h1
      simp only [qftRevWord, List.length_append, List.length_singleton, embedCliffordTWord_length]
      have hq : q + q ^ 2 ≤ (q + 1) ^ 2 := by nlinarith
      calc 1 + ((qftCtrlPhaseSteps fsk p_g q).flatMap Prod.fst).length + (qftRevWord fsk p_g q).length
          ≤ 1 + q * fsk.gateCount 2 p_g + (q ^ 2 * fsk.gateCount 2 p_g + q) := by omega
        _ = (q + q ^ 2) * fsk.gateCount 2 p_g + (q + 1) := by ring
        _ ≤ (q + 1) ^ 2 * fsk.gateCount 2 p_g + (q + 1) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hq) _

lemma compiledInvQFTWord_length_le (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g) (q : ℕ) :
    (compiledInvQFTWord fsk p_g q).length ≤ q ^ 2 * fsk.gateCount 2 p_g + 3 * q := by
  have h1 := bitRevWord_length_le q
  have h2 := qftRevWord_length_le fsk p_g hp_g q
  simp only [compiledInvQFTWord, adjointCliffordTWord_length, List.length_append]
  omega

private lemma qubitVecToNat_rev_succ {q : ℕ} (y : QubitVec (q + 1)) :
    qubitVecToNat (fun i : Fin (q + 1) => y i.rev) =
      qubitVecToNat (fun i : Fin q => y i.rev.succ) + (y 0).val * 2 ^ q := by
  have hsnoc : ∀ {w : ℕ} (v : QubitVec (w + 1)),
      qubitVecToNat v = qubitVecToNat (fun i : Fin w => v i.castSucc) + (v (Fin.last w)).val * 2 ^ w := by
    intro w
    induction w with
    | zero => intro v; simp [qubitVecToNat]
    | succ w ih =>
        intro v
        have hl : qubitVecToNat v = (v 0).val + 2 * qubitVecToNat (fun i : Fin (w + 1) => v i.succ) := rfl
        have hr : qubitVecToNat (fun i : Fin (w + 1) => v i.castSucc) =
            (v 0).val + 2 * qubitVecToNat (fun i : Fin w => v i.succ.castSucc) := rfl
        have hlast : (v (Fin.last w).succ).val = (v (Fin.last (w + 1))).val := by rw [Fin.succ_last]
        have hcs : (fun i : Fin w => v i.succ.castSucc) = (fun i : Fin w => v i.castSucc.succ) := rfl
        rw [hl, hr, ih (fun i : Fin (w + 1) => v i.succ), hlast, hcs, pow_succ']; ring
  rw [hsnoc]
  have hrev_last : (Fin.last q).rev = (0 : Fin (q + 1)) := by simp
  have hrev_cast : ∀ i : Fin q, i.castSucc.rev = i.rev.succ := fun i => by
    apply Fin.ext; simp [Fin.val_rev]; omega
  simp_rw [hrev_last, hrev_cast]

private lemma qubitVecToNat_rev_sum {q : ℕ} (v : QubitVec q) :
    (qubitVecToNat (fun i : Fin q => v i.rev) : ℝ) / (2 : ℝ) ^ (q + 1) =
      ∑ k : Fin q, ((v k).val : ℝ) / (2 : ℝ) ^ (k.val + 2) := by
  induction q with
  | zero => simp [qubitVecToNat]
  | succ q ih =>
      rw [qubitVecToNat_rev_succ]
      push_cast
      rw [add_div, Fin.sum_univ_succ]
      have hfirst : ((v 0).val : ℝ) * (2 : ℝ) ^ q / (2 : ℝ) ^ (q + 1 + 1) =
          ((v 0).val : ℝ) / (2 : ℝ) ^ 2 := by
        have hpow : (2 : ℝ) ^ (q + 1 + 1) = (2 : ℝ) ^ 2 * (2 : ℝ) ^ q := by ring
        rw [hpow, mul_div_mul_right _ _ (by positivity)]
      have hrest : (qubitVecToNat (fun i : Fin q => v i.rev.succ) : ℝ) / (2 : ℝ) ^ (q + 1 + 1) =
          ∑ k : Fin q, ((v k.succ).val : ℝ) / (2 : ℝ) ^ (k.val + 1 + 2) := by
        have hih := ih (fun i : Fin q => v i.succ)
        have hhalf : (qubitVecToNat (fun i : Fin q => v i.rev.succ) : ℝ) / (2 : ℝ) ^ (q + 1 + 1) =
            ((qubitVecToNat (fun i : Fin q => v i.rev.succ) : ℝ) / (2 : ℝ) ^ (q + 1)) / 2 := by
          rw [div_div, ← pow_succ]
        rw [hhalf, hih, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [div_div, ← pow_succ]
      rw [hfirst, hrest, add_comm]
      rfl

/-- Exact diagonal controlled-phase product for QFT step `q + 1`. -/
private def qftCtrlPhaseDiag (q : ℕ) : Matrix (QubitVec (q + 1)) (QubitVec (q + 1)) ℂ :=
  Matrix.diagonal fun y =>
    Complex.exp (2 * Real.pi * Complex.I *
      ((qubitVecToNat (fun i : Fin q => y i.rev.succ) : ℕ) : ℂ) * ((y 0).val : ℂ) /
      ((2 ^ (q + 1) : ℕ) : ℂ))

private lemma qftCtrlPhaseSteps_prod_eq (fsk : FiniteSynthSpec) (p_g q : ℕ) :
    ((qftCtrlPhaseSteps fsk p_g q).map (fun s => s.2.1)).prod = qftCtrlPhaseDiag q := by
  have hprod_diag : ∀ (L : List (Fin q)),
      ((L.map fun k => Matrix.diagonal fun y : QubitVec (q + 1) =>
        if y k.succ = 1 ∧ y 0 = 1 then
          Complex.exp (Complex.I * ((2 * Real.pi / (2 : ℝ) ^ (k.val + 2) : ℝ) : ℂ))
        else 1).prod) =
      Matrix.diagonal fun y : QubitVec (q + 1) =>
        Complex.exp (2 * Real.pi * Complex.I *
          (((L.map fun k => ((y k.succ).val : ℝ) * ((y 0).val : ℝ) / (2 : ℝ) ^ (k.val + 2)).sum : ℝ) : ℂ)) := by
    intro L
    induction L with
    | nil =>
        ext x y; simp only [List.map_nil, List.prod_nil, List.sum_nil, Complex.ofReal_zero,
          mul_zero, Complex.exp_zero, Matrix.diagonal_apply, Matrix.one_apply]
    | cons k rest ih =>
        simp only [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal, List.sum_cons]
        congr 1; funext y
        rcases qbit_cases (y k.succ) with hk | hk <;> rcases qbit_cases (y 0) with h0 | h0
        · simp [hk, h0]
        · simp [hk, h0]
        · simp [hk, h0]
        · simp only [hk, h0, Fin.val_one, Nat.cast_one, one_mul, and_self, ↓reduceIte,
            ← Complex.exp_add]
          congr 1; push_cast; ring
  have hmap : (qftCtrlPhaseSteps fsk p_g q).map (fun s => s.2.1) =
      (List.finRange q).map fun k => Matrix.diagonal fun y : QubitVec (q + 1) =>
        if y k.succ = 1 ∧ y 0 = 1 then
          Complex.exp (Complex.I * ((2 * Real.pi / (2 : ℝ) ^ (k.val + 2) : ℝ) : ℂ))
        else 1 := by
    simp only [qftCtrlPhaseSteps, List.map_map, Function.comp_def]
    refine List.map_congr_left fun k _ => liftSubsetMat_ctrlPhase_eq k _
  rw [hmap, hprod_diag (List.finRange q)]
  congr 1; funext y
  have hsum_eq : ((List.finRange q).map fun k =>
      ((y k.succ).val : ℝ) * ((y 0).val : ℝ) / (2 : ℝ) ^ (k.val + 2)).sum =
      (qubitVecToNat (fun i : Fin q => y i.rev.succ) : ℝ) * ((y 0).val : ℝ) / (2 : ℝ) ^ (q + 1) := by
    rw [list_finRange_map_sum]
    have hrev := qubitVecToNat_rev_sum (fun i : Fin q => y i.succ)
    calc ∑ k : Fin q, ((y k.succ).val : ℝ) * ((y 0).val : ℝ) / (2 : ℝ) ^ (k.val + 2)
        = (∑ k : Fin q, ((y k.succ).val : ℝ) / (2 : ℝ) ^ (k.val + 2)) * ((y 0).val : ℝ) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = ((qubitVecToNat (fun i : Fin q => y i.rev.succ) : ℝ) / (2 : ℝ) ^ (q + 1)) * ((y 0).val : ℝ) := by
            rw [← hrev]
      _ = _ := by ring
  rw [hsum_eq]
  congr 1; push_cast; ring

private lemma qftRevMat_succ_eq (q : ℕ) :
    qftRevMat (q + 1) =
      liftSingleQubitGate (0 : Fin (q + 1)) hadamard1Mat *
      qftCtrlPhaseDiag q *
      liftSubsetMat ⟨Fin.succ, Fin.succ_injective q⟩ (qftRevMat q) := by
  ext y j
  rw [Matrix.mul_assoc, liftSingleQubitGate_mul_left]
  have hstep : ∀ (b : Qubit),
      (qftCtrlPhaseDiag q * liftSubsetMat ⟨Fin.succ, Fin.succ_injective q⟩ (qftRevMat q))
        (Function.update y 0 b) j =
      if b = j 0 then
        Complex.exp (2 * Real.pi * Complex.I *
          ((qubitVecToNat (fun i : Fin q => y i.rev.succ) : ℕ) : ℂ) * ((j 0).val : ℂ) /
          ((2 ^ (q + 1) : ℕ) : ℂ)) *
        qftRevMat q (fun i => y i.succ) (fun i => j i.succ)
      else 0 := by
    intro b
    rw [qftCtrlPhaseDiag, Matrix.diagonal_mul]
    simp only [liftSubsetMat]
    have hnot : ∀ u : Fin (q + 1), u ∉ Set.range (⟨Fin.succ, Fin.succ_injective q⟩ : Fin q ↪ Fin (q + 1)) ↔ u = 0 := by
      intro u; constructor
      · intro hu; cases u using Fin.cases with
        | zero => rfl
        | succ i => exact False.elim (hu ⟨i, rfl⟩)
      · rintro rfl ⟨i, hi⟩; exact Fin.succ_ne_zero i hi
    have hiff : (∀ u : Fin (q + 1),
        u ∉ Set.range (⟨Fin.succ, Fin.succ_injective q⟩ : Fin q ↪ Fin (q + 1)) →
        Function.update y 0 b u = j u) ↔ b = j 0 := by
      constructor
      · intro h; simpa using h 0 ((hnot 0).mpr rfl)
      · intro h u hu; rw [(hnot u).mp hu]; simpa using h
    have htail : (fun i : Fin q => Function.update y 0 b i.succ) = fun i => y i.succ :=
      funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) _ _
    have hrev_tail : (fun i : Fin q => Function.update y 0 b i.rev.succ) = fun i => y i.rev.succ :=
      funext fun i => Function.update_of_ne (Fin.succ_ne_zero _) _ _
    by_cases hbj : b = j 0
    · rw [ite_pos hbj, ite_pos (hiff.mpr hbj), hrev_tail, Function.update_self, hbj]
      congr 1
    · rw [ite_neg hbj, ite_neg (mt hiff.mp hbj), mul_zero]
  rw [hstep 0, hstep 1]
  have hsqrt : (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ q : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt ((2 ^ (q + 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (by norm_num),
      show (2 : ℝ) * ((2 ^ q : ℕ) : ℝ) = ((2 ^ (q + 1) : ℕ) : ℝ) by push_cast; ring]
  have hhad : hadamard1Mat (y 0) (j 0) =
      (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((y 0).val : ℕ) : ℂ) * (((j 0).val : ℕ) : ℂ) / 2) := by
    rcases qbit_cases (y 0) with hy | hy <;> rcases qbit_cases (j 0) with hj | hj
    · simp [hy, hj, hadamard1Mat]
    · simp [hy, hj, hadamard1Mat]
    · simp [hy, hj, hadamard1Mat]
    · have h11 : hadamard1Mat 1 1 = -(((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) := by
        simp [hadamard1Mat]
      rw [hy, hj, h11]
      simp only [Fin.val_one, Nat.cast_one, mul_one]
      have hpi : 2 * ↑Real.pi * Complex.I / 2 = ↑Real.pi * Complex.I := by ring
      rw [hpi, Complex.exp_pi_mul_I]; ring
  have hsum_sel :
      hadamard1Mat (y 0) 0 * (if (0 : Qubit) = j 0 then
          Complex.exp (2 * Real.pi * Complex.I *
            ((qubitVecToNat (fun i : Fin q => y i.rev.succ) : ℕ) : ℂ) * ((j 0).val : ℂ) /
            ((2 ^ (q + 1) : ℕ) : ℂ)) *
          qftRevMat q (fun i => y i.succ) (fun i => j i.succ) else 0) +
      hadamard1Mat (y 0) 1 * (if (1 : Qubit) = j 0 then
          Complex.exp (2 * Real.pi * Complex.I *
            ((qubitVecToNat (fun i : Fin q => y i.rev.succ) : ℕ) : ℂ) * ((j 0).val : ℂ) /
            ((2 ^ (q + 1) : ℕ) : ℂ)) *
          qftRevMat q (fun i => y i.succ) (fun i => j i.succ) else 0) =
      hadamard1Mat (y 0) (j 0) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((qubitVecToNat (fun i : Fin q => y i.rev.succ) : ℕ) : ℂ) * ((j 0).val : ℂ) /
          ((2 ^ (q + 1) : ℕ) : ℂ)) *
        qftRevMat q (fun i => y i.succ) (fun i => j i.succ) := by
    rcases qbit_cases (j 0) with hj | hj <;> simp [hj, mul_assoc]
  rw [hsum_sel, hhad]
  simp only [qftRevMat, qftBitMat, qftMat, Matrix.of_apply, qubitVecEquivFin, Equiv.coe_fn_mk]
  have hA := qubitVecToNat_rev_succ y
  have hB : qubitVecToNat j = (j 0).val + 2 * qubitVecToNat (fun i : Fin q => j i.succ) := rfl
  rw [hA, hB]
  set A : ℕ := qubitVecToNat (fun i : Fin q => y i.rev.succ)
  set B : ℕ := qubitVecToNat (fun i : Fin q => j i.succ)
  set y0 : ℕ := (y 0).val
  set j0 : ℕ := (j 0).val
  have hcomb :
      (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) * Complex.exp (2 * ↑Real.pi * Complex.I * (y0 : ℂ) * (j0 : ℂ) / 2) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (A : ℂ) * (j0 : ℂ) / ((2 ^ (q + 1) : ℕ) : ℂ)) *
        ((((Real.sqrt ((2 ^ q : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (A : ℂ) * (B : ℂ) / ((2 ^ q : ℕ) : ℂ))) =
      (((Real.sqrt ((2 ^ (q + 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (y0 : ℂ) * (j0 : ℂ) / 2 +
          2 * ↑Real.pi * Complex.I * (A : ℂ) * (j0 : ℂ) / ((2 ^ (q + 1) : ℕ) : ℂ) +
          2 * ↑Real.pi * Complex.I * (A : ℂ) * (B : ℂ) / ((2 ^ q : ℕ) : ℂ)) := by
    rw [← hsqrt, Complex.exp_add, Complex.exp_add]; ring
  rw [hcomb]; congr 1
  have hper : Complex.exp (2 * ↑Real.pi * Complex.I * (((y0 * B : ℕ) : ℂ))) = 1 := by
    have := Complex.exp_nat_mul_two_pi_mul_I (y0 * B)
    convert this using 2; push_cast; ring
  have hexp_diff :
      2 * ↑Real.pi * Complex.I * (((A + y0 * 2 ^ q : ℕ) : ℂ)) * (((j0 + 2 * B : ℕ) : ℂ)) /
        ((2 ^ (q + 1) : ℕ) : ℂ) =
      (2 * ↑Real.pi * Complex.I * (y0 : ℂ) * (j0 : ℂ) / 2 +
        2 * ↑Real.pi * Complex.I * (A : ℂ) * (j0 : ℂ) / ((2 ^ (q + 1) : ℕ) : ℂ) +
        2 * ↑Real.pi * Complex.I * (A : ℂ) * (B : ℂ) / ((2 ^ q : ℕ) : ℂ)) +
      2 * ↑Real.pi * Complex.I * (((y0 * B : ℕ) : ℂ)) := by
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have h2q : ((2 ^ q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have h2q' : (2 : ℂ) ^ q ≠ 0 := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2q
    have h2q1 : ((2 ^ (q + 1) : ℕ) : ℂ) = 2 * ((2 ^ q : ℕ) : ℂ) := by push_cast; ring
    rw [h2q1]; push_cast
    rw [div_eq_iff (mul_ne_zero h2 h2q')]
    have ha : ∀ x : ℂ, x / (2 : ℂ) * (2 * (2 : ℂ) ^ q) = x * (2 : ℂ) ^ q := fun x => by
      rw [← mul_assoc, div_mul_cancel₀ _ h2]
    have hb : ∀ x : ℂ, x / (2 * (2 : ℂ) ^ q) * (2 * (2 : ℂ) ^ q) = x := fun x =>
      div_mul_cancel₀ _ (mul_ne_zero h2 h2q')
    have hc : ∀ x : ℂ, x / (2 : ℂ) ^ q * (2 * (2 : ℂ) ^ q) = 2 * x := fun x => by
      rw [mul_comm (2 : ℂ), ← mul_assoc, div_mul_cancel₀ _ h2q', mul_comm]
    simp only [add_mul, ha, hb, hc]; ring
  rw [hexp_diff, Complex.exp_add, hper, mul_one]

private lemma evalCliffordTWord_qftRev (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g) :
    ∀ q, ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (qftRevWord fsk p_g q) - qftRevMat q‖ ≤
        ((q ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))
  | 0 => ⟨0, by
      have h1 : qftRevMat 0 = 1 := by
        ext x y; have hxy : x = y := funext fun i => Fin.elim0 i
        subst hxy; simp [qftRevMat, qftBitMat, qftMat, qubitVecEquivFin, qubitVecToNat]
      simp [qftRevWord, evalCliffordTWord, h1]⟩
  | q + 1 => by
      obtain ⟨φ_rec, herr_rec⟩ := evalCliffordTWord_qftRev fsk p_g hp_g q
      have hcp_ok : ∀ s ∈ qftCtrlPhaseSteps fsk p_g q,
          s.2.1 ∈ Matrix.unitaryGroup (QubitVec (q + 1)) ℂ ∧
          ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord s.1 - s.2.1‖ ≤ s.2.2 := by
        intro s hs
        simp only [qftCtrlPhaseSteps, List.mem_map] at hs
        obtain ⟨k, _, rfl⟩ := hs
        have hU := ctrl1Mat_mem_unitary (phase1MatQ_mem_unitary (2 * Real.pi / (2 : ℝ) ^ (k.val + 2)))
        refine ⟨liftSubsetMat_mem_unitary _ hU, ?_⟩
        exact (embed_finiteSynth_spec fsk _ p_g hp_g _ hU
          (decodeDyadicMat_ctrl1_err (by positivity) (decodeDyadicMat_roundNearest_err _ _))).2
      have htel := list_word_compile_telescope (qftCtrlPhaseSteps fsk p_g q) hcp_ok
      rw [qftCtrlPhaseSteps_prod_eq] at htel
      obtain ⟨hD_u, φ_cp, herr_cp⟩ := htel
      have hsum_cp : ((qftCtrlPhaseSteps fsk p_g q).map (fun s => s.2.2)).sum =
          (q : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
        simp [qftCtrlPhaseSteps, List.map_map, Function.comp_def, List.map_const',
          List.length_finRange, List.sum_replicate, nsmul_eq_mul]
      rw [hsum_cp] at herr_cp
      have hH_eval : evalCliffordTWord ([.H (0 : Fin (q + 1))] : List (CliffordTGate (q + 1))) =
          liftSingleQubitGate (0 : Fin (q + 1)) hadamard1Mat := by
        simp [evalCliffordTWord, evalCliffordTGate]
      have hRec_u : liftSubsetMat ⟨Fin.succ, Fin.succ_injective q⟩ (qftRevMat q) ∈
          Matrix.unitaryGroup (QubitVec (q + 1)) ℂ :=
        liftSubsetMat_mem_unitary _ (qftRevMat_mem_unitary q)
      have hRec_err :
          ‖Complex.exp (Complex.I * (φ_rec : ℂ)) •
              evalCliffordTWord (embedCliffordTWord ⟨Fin.succ, Fin.succ_injective q⟩ (qftRevWord fsk p_g q)) -
            liftSubsetMat ⟨Fin.succ, Fin.succ_injective q⟩ (qftRevMat q)‖ ≤
          ((q ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
        rw [evalCliffordTWord_embed, liftSubsetMat_smul, liftSubsetMat_sub]
        exact (liftSubsetMat_l2_opNorm_le _ _).trans herr_rec
      refine ⟨0 + (φ_cp + φ_rec), ?_⟩
      rw [qftRevMat_succ_eq q, Matrix.mul_assoc]
      have hstep1 := phase_word_mul_sub_le [.H (0 : Fin (q + 1))]
        ((qftCtrlPhaseSteps fsk p_g q).flatMap Prod.fst ++
          embedCliffordTWord ⟨Fin.succ, Fin.succ_injective q⟩ (qftRevWord fsk p_g q))
        0 (φ_cp + φ_rec)
        (U₁ := liftSingleQubitGate (0 : Fin (q + 1)) hadamard1Mat)
        (mul_mem hD_u hRec_u)
      have hstep2 := phase_word_mul_sub_le ((qftCtrlPhaseSteps fsk p_g q).flatMap Prod.fst)
        (embedCliffordTWord ⟨Fin.succ, Fin.succ_injective q⟩ (qftRevWord fsk p_g q))
        φ_cp φ_rec
        (U₁ := qftCtrlPhaseDiag q)
        hRec_u
      have hH0 : ‖Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) •
          evalCliffordTWord ([.H (0 : Fin (q + 1))] : List (CliffordTGate (q + 1))) -
          liftSingleQubitGate (0 : Fin (q + 1)) hadamard1Mat‖ = 0 := by
        rw [hH_eval]; simp
      have hword_eq : qftRevWord fsk p_g (q + 1) =
          [.H (0 : Fin (q + 1))] ++
          ((qftCtrlPhaseSteps fsk p_g q).flatMap Prod.fst ++
            embedCliffordTWord ⟨Fin.succ, Fin.succ_injective q⟩ (qftRevWord fsk p_g q)) := by
        simp [qftRevWord]
      rw [hword_eq]
      have h2 := hstep2.trans (add_le_add herr_cp hRec_err)
      have hq : (q : ℝ) + ((q ^ 2 : ℕ) : ℝ) ≤ (((q + 1) ^ 2 : ℕ) : ℝ) := by
        push_cast; nlinarith
      have h3 : (q : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) + ((q ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) ≤
          (((q + 1) ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_g : ℝ)) by positivity]
      linarith [hstep1, h2, hH0, h3]

/-- **Main Theorem for Compiled Inverse QFT (`evalCliffordTWord_compiledInvQFT`):**
    `compiledInvQFTWord fsk p_g q` uses `≤ q^2 * fsk.gateCount 2 p_g + 3 * q` Clifford+T gates,
    `0` ancillas, and approximates `(qftBitMat q)ᴴ` (exact `(qftMat (2^q))ᴴ` under `qubitVecEquivFin q`)
    to operator-norm error `≤ q^2 * 2^{-p_g}` up to global phase! -/
theorem evalCliffordTWord_compiledInvQFT (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g) (q : ℕ) :
    (∀ y j : QubitVec q, (qftBitMat q)ᴴ y j = (qftMat (2 ^ q))ᴴ (qubitVecEquivFin q y) (qubitVecEquivFin q j)) ∧
    ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (compiledInvQFTWord fsk p_g q) -
        (qftBitMat q)ᴴ‖ ≤ ((q ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
  refine ⟨fun y j => rfl, ?_⟩
  obtain ⟨φ, herr⟩ := evalCliffordTWord_qftRev fsk p_g hp_g q
  refine ⟨-φ, ?_⟩
  rw [compiledInvQFTWord, phase_word_adjoint_sub_le, qftBitMat_eq_perm_mul_qftRev]
  have h1 := phase_word_mul_sub_le (bitRevWord q) (qftRevWord fsk p_g q) 0 φ
    (U₁ := permMat (bitRevEquiv q)) (qftRevMat_mem_unitary q)
  rw [zero_add] at h1
  have h0 : ‖Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) • evalCliffordTWord (bitRevWord q) -
      permMat (bitRevEquiv q)‖ = 0 := by
    rw [evalCliffordTWord_bitRev]; simp
  rw [h0, zero_add] at h1
  exact h1.trans herr

end CompiledInvQFT

/-! ## Section 4: Local-Gate Circuit Descriptions, Controlled Selectors, & Regressions -/

section LocalGateCircuitInput

/-- A single 1- or 2-qubit local unitary gate on an `N`-qubit register, bundled with its
    certified finite-precision dyadic description `approx : ℕ → DyadicMat k` (entrywise
    accuracy `≤ 2^{-b}` at every bit precision `b`). -/
inductive LocalGate (N : ℕ) where
  | one (i : Fin N) (U : Matrix (QubitVec 1) (QubitVec 1) ℂ)
      (hU : U ∈ Matrix.unitaryGroup (QubitVec 1) ℂ)
      (approx : ℕ → DyadicMat 1)
      (happrox : ∀ b x y, ‖decodeDyadicMat b (approx b) x y - U x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ)))
  | two (i j : Fin N) (hne : i ≠ j) (U : Matrix (QubitVec 2) (QubitVec 2) ℂ)
      (hU : U ∈ Matrix.unitaryGroup (QubitVec 2) ℂ)
      (approx : ℕ → DyadicMat 2)
      (happrox : ∀ b x y, ‖decodeDyadicMat b (approx b) x y - U x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ)))

/-- Exact unitary evaluator of a single `LocalGate N`. -/
def evalLocalGate {N : ℕ} : LocalGate N → Matrix (QubitVec N) (QubitVec N) ℂ
  | .one i U _ _ _ => liftSubsetMat (singleEmb i) U
  | .two i j hne U _ _ _ => liftSubsetMat (pairEmb i j hne) U

lemma evalLocalGate_mem_unitary {N : ℕ} (g : LocalGate N) :
    evalLocalGate g ∈ Matrix.unitaryGroup (QubitVec N) ℂ := by
  cases g with
  | one i U hU _ _ => exact liftSubsetMat_mem_unitary (singleEmb i) hU
  | two i j hne U hU _ _ => exact liftSubsetMat_mem_unitary (pairEmb i j hne) hU

/-- Canonical register-splitting equivalence `QubitVec a × QubitVec n ≃ QubitVec (a + n)`. -/
def splitAddEquiv (a n : ℕ) : QubitVec a × QubitVec n ≃ QubitVec (a + n) where
  toFun := fun p k =>
    if h : k.val < a then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - a, by omega⟩
  invFun := fun x =>
    (fun i => x ⟨i.val, by omega⟩, fun j => x ⟨a + j.val, by omega⟩)
  left_inv := fun ⟨u, v⟩ => by
    apply Prod.ext
    · funext i; simp [i.isLt]
    · funext j
      have hna : ¬ (a + j.val < a) := by omega
      simp [hna]
  right_inv := fun x => funext fun k => by
    by_cases h : k.val < a
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; simp; omega

/-- **Certified `S`-gate local circuit description (`app_general_circuits.tex:10–19`):**
    an explicit sequence of `≤ S` 1- or 2-qubit gates on `a + n` qubits (`a ≤ S`),
    with certified finite-precision dyadic gate descriptions. -/
structure LocalGateCircuitDesc (a n S : ℕ) where
  gates : List (LocalGate (a + n))
  hlen : gates.length ≤ S
  haS : a ≤ S

/-- Exact `2^{a+n} × 2^{a+n}` unitary on `QubitVec (a + n)` realized by `C`. -/
def evalLocalCircuitFlat {a n S : ℕ} (C : LocalGateCircuitDesc a n S) :
    Matrix (QubitVec (a + n)) (QubitVec (a + n)) ℂ :=
  (C.gates.map evalLocalGate).prod

lemma evalLocalCircuitFlat_mem_unitary {a n S : ℕ} (C : LocalGateCircuitDesc a n S) :
    evalLocalCircuitFlat C ∈ Matrix.unitaryGroup (QubitVec (a + n)) ℂ := by
  unfold evalLocalCircuitFlat
  induction C.gates with
  | nil => exact one_mem _
  | cons g gs ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_mem (evalLocalGate_mem_unitary g) ih

/-- Exact unitary on `QubitVec a × QubitVec n` realized by `C` (compatible with `zeroBlock`). -/
def evalLocalCircuit {a n S : ℕ} (C : LocalGateCircuitDesc a n S) :
    Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ :=
  fun p q => evalLocalCircuitFlat C (splitAddEquiv a n p) (splitAddEquiv a n q)

lemma evalLocalCircuit_mem_unitary {a n S : ℕ} (C : LocalGateCircuitDesc a n S) :
    evalLocalCircuit C ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ := by
  have hU : (evalLocalCircuitFlat C)ᴴ * evalLocalCircuitFlat C = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (evalLocalCircuitFlat_mem_unitary C)
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, evalLocalCircuit, Matrix.one_apply]
  rw [← Equiv.sum_comp (splitAddEquiv a n).symm]
  have hsum : ∑ z : QubitVec (a + n),
      star (evalLocalCircuitFlat C (splitAddEquiv a n ((splitAddEquiv a n).symm z)) (splitAddEquiv a n p)) *
        evalLocalCircuitFlat C (splitAddEquiv a n ((splitAddEquiv a n).symm z)) (splitAddEquiv a n q) =
      ∑ z : QubitVec (a + n),
        star (evalLocalCircuitFlat C z (splitAddEquiv a n p)) *
          evalLocalCircuitFlat C z (splitAddEquiv a n q) := by
    refine Finset.sum_congr rfl fun z _ => by rw [Equiv.apply_symm_apply]
  rw [hsum]
  have hpq := congrFun (congrFun hU (splitAddEquiv a n p)) (splitAddEquiv a n q)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hpq
  rw [hpq]
  by_cases heq : p = q
  · rw [ite_pos heq, ite_pos (congrArg _ heq)]
  · rw [ite_neg heq, ite_neg ((splitAddEquiv a n).injective.ne heq)]

/-- **Item 05 Mandatory Regression (`ccz3_not_one_local_gate`):**
    The dense 3-qubit Hermitian unitary `CCZ = diag(1,1,1,1,1,1,1,-1)` CANNOT be realized as
    `zeroBlock (evalLocalCircuit C)` by ANY `LocalGateCircuitDesc 0 3 1` (at `a = 0, S = 1`).
    Proof: any single 1- or 2-qubit gate leaves at least one wire `k : Fin 3` untouched, forcing
    its diagonal entries on `|1,1,1⟩` and `Function.update |1,1,1⟩ k 0` to be equal, contradicting
    `1 ≠ -1`! -/
def ccz3Mat : Matrix (QubitVec 3) (QubitVec 3) ℂ :=
  Matrix.diagonal fun x => if x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 then (-1 : ℂ) else 1

theorem ccz3_not_one_local_gate :
    ¬ ∃ C : LocalGateCircuitDesc 0 3 1, zeroBlock (evalLocalCircuit C) = ccz3Mat := by
  rintro ⟨C, hzb⟩
  -- For `a = 0`, `zeroBlock (evalLocalCircuit C) x y = evalLocalCircuitFlat C x y`
  have hflat : ∀ x y : QubitVec 3, evalLocalCircuitFlat C x y = ccz3Mat x y := by
    intro x y
    have h1 := congrFun (congrFun hzb x) y
    simp only [zeroBlock, evalLocalCircuit, Matrix.of_apply] at h1
    have hs : ∀ (z : QubitVec 0) (v : QubitVec 3), splitAddEquiv 0 3 (z, v) = v := fun z v => funext fun k => by
      simp [splitAddEquiv]
    rw [hs _ x, hs _ y] at h1
    exact h1
  let x111 : QubitVec 3 := fun _ => 1
  have h111 : ccz3Mat x111 x111 = -1 := by simp [ccz3Mat, x111]
  have hflip : ∀ k : Fin 3, ccz3Mat (Function.update x111 k 0) (Function.update x111 k 0) = 1 := by
    intro k
    have hnot : ¬ ((Function.update x111 k 0) 0 = 1 ∧ (Function.update x111 k 0) 1 = 1 ∧
        (Function.update x111 k 0) 2 = 1) := by
      rintro ⟨h0, h1, h2⟩
      fin_cases k
      · simp at h0
      · simp at h1
      · simp at h2
    simp [ccz3Mat, hnot]
  have hlen := C.hlen
  cases hgs : C.gates with
  | nil =>
      have heq := hflat x111 x111
      simp only [evalLocalCircuitFlat, hgs, List.map_nil, List.prod_nil, Matrix.one_apply, ↓reduceIte,
        h111] at heq
      norm_num at heq
  | cons g rest =>
      rw [hgs] at hlen
      have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
      subst hrest
      have hflat_g : ∀ x y : QubitVec 3, evalLocalGate g x y = ccz3Mat x y := by
        intro x y
        have := hflat x y
        simpa [evalLocalCircuitFlat, hgs] using this
      -- Every 1- or 2-qubit gate on `Fin 3` leaves at least one wire `k : Fin 3` outside its support!
      cases g with
      | one i U _ _ _ =>
          let k : Fin 3 := if i = 0 then 1 else 0
          have hki : k ≠ i := by dsimp only [k]; fin_cases i <;> decide
          have hdiag : evalLocalGate (.one i U (by assumption) (by assumption) (by assumption))
              (Function.update x111 k 0) (Function.update x111 k 0) =
              evalLocalGate (.one i U (by assumption) (by assumption) (by assumption)) x111 x111 := by
            dsimp only [evalLocalGate, liftSubsetMat]
            rw [ite_pos (fun _ _ => rfl), ite_pos (fun _ _ => rfl)]
            have hsame : (fun r : Fin 1 => Function.update x111 k 0 (singleEmb i r)) =
                (fun r : Fin 1 => x111 (singleEmb i r)) :=
              funext fun _ => Function.update_of_ne hki.symm _ _
            rw [hsame]
          rw [hflat_g, hflat_g, hflip k, h111] at hdiag
          norm_num at hdiag
      | two i j hne U _ _ _ =>
          let k : Fin 3 := if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2
          have hki : k ≠ i := by dsimp only [k]; fin_cases i <;> fin_cases j <;> simp_all
          have hkj : k ≠ j := by dsimp only [k]; fin_cases i <;> fin_cases j <;> simp_all
          have hdiag : evalLocalGate (.two i j hne U (by assumption) (by assumption) (by assumption))
              (Function.update x111 k 0) (Function.update x111 k 0) =
              evalLocalGate (.two i j hne U (by assumption) (by assumption) (by assumption)) x111 x111 := by
            dsimp only [evalLocalGate, liftSubsetMat]
            rw [ite_pos (fun _ _ => rfl), ite_pos (fun _ _ => rfl)]
            have hsame : (fun r : Fin 2 => Function.update x111 k 0 (pairEmb i j hne r)) =
                (fun r : Fin 2 => x111 (pairEmb i j hne r)) := funext fun r => by
              fin_cases r
              · exact Function.update_of_ne hki.symm _ _
              · exact Function.update_of_ne hkj.symm _ _
            rw [hsame]
          rw [hflat_g, hflat_g, hflip k, h111] at hdiag
          norm_num at hdiag

/-- Per-gate Clifford+T gate cap for controlled 1- or 2-qubit gates. -/
def ctrlLocalGateCount (fsk : FiniteSynthSpec) (p_g : ℕ) : ℕ :=
  max (fsk.gateCount 2 p_g) (fsk.gateCount 3 p_g)

/-- Per-gate classical synthesis step cap for controlled 1- or 2-qubit gates. -/
def ctrlLocalBitOps (fsk : FiniteSynthSpec) (p_g : ℕ) : ℕ :=
  max (fsk.bitOps 2 p_g) (fsk.bitOps 3 p_g)

/-- Compile a single controlled `LocalGate` onto wire subset `emb : Fin d ↪ Fin N` controlled by
    wire `ctrl : Fin N` (disjoint from `range emb`).
    **CRITICAL:** Depends ONLY on the finite-precision dyadic oracle `g.approx`, NEVER on `g.U`! -/
def compiledCtrlLocalGateWord {d N : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r) :
    LocalGate d → List (CliffordTGate N)
  | .one i _ _ approx _ =>
      let b := fsk.entryBits 2 p_g
      embedCliffordTWord (pairEmb ctrl (emb i) (hctrl i))
        (fsk.synth 2 p_g (ctrl1DyadicMat b (approx b)))
  | .two i j hne _ _ approx _ =>
      let b := fsk.entryBits 3 p_g
      embedCliffordTWord (tripleEmb ctrl (emb i) (emb j) (hctrl i) (hctrl j) (emb.injective.ne hne))
        (fsk.synth 3 p_g (ctrl1DyadicMat b (approx b)))

/-- Classical bit-operation count of compiling a single controlled `LocalGate`. -/
def compiledCtrlLocalGateSteps {d : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) : LocalGate d → ℕ
  | .one _ _ _ approx _ =>
      let b := fsk.entryBits 2 p_g
      fsk.synthSteps 2 p_g (ctrl1DyadicMat b (approx b))
  | .two _ _ _ _ _ approx _ =>
      let b := fsk.entryBits 3 p_g
      fsk.synthSteps 3 p_g (ctrl1DyadicMat b (approx b))

/-- Exact controlled-embedded unitary on `QubitVec N`: applies `liftSubsetMat emb U` when `x ctrl = 1`
    and acts as identity when `x ctrl = 0`. -/
def ctrlEmbeddedMat {d N : ℕ} (ctrl : Fin N) (emb : Fin d ↪ Fin N)
    (U : Matrix (QubitVec d) (QubitVec d) ℂ) : Matrix (QubitVec N) (QubitVec N) ℂ :=
  fun x y =>
    if x ctrl = 1 ∧ y ctrl = 1 then liftSubsetMat emb U x y
    else if x = y then 1
    else 0

lemma ctrlEmbeddedMat_one {d N : ℕ} (ctrl : Fin N) (emb : Fin d ↪ Fin N) :
    ctrlEmbeddedMat ctrl emb (1 : Matrix (QubitVec d) (QubitVec d) ℂ) = 1 := by
  ext x y
  simp only [ctrlEmbeddedMat, liftSubsetMat_one, Matrix.one_apply]
  split_ifs <;> rfl

lemma ctrlEmbeddedMat_mul {d N : ℕ} (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r)
    (A B : Matrix (QubitVec d) (QubitVec d) ℂ) :
    ctrlEmbeddedMat ctrl emb (A * B) = ctrlEmbeddedMat ctrl emb A * ctrlEmbeddedMat ctrl emb B := by
  have hctrl_not : ctrl ∉ Set.range emb := fun ⟨r, hr⟩ => hctrl r hr.symm
  ext x y
  simp only [Matrix.mul_apply, ctrlEmbeddedMat]
  by_cases hxy1 : x ctrl = 1 ∧ y ctrl = 1
  · rw [ite_pos hxy1, ← liftSubsetMat_mul]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz1 : z ctrl = 1
    · rw [ite_pos ⟨hxy1.1, hz1⟩, ite_pos ⟨hz1, hxy1.2⟩]
    · have hzx : x ≠ z := fun h => hz1 (h ▸ hxy1.1)
      have hA0 : liftSubsetMat emb A x z = 0 := by
        simp only [liftSubsetMat]; rw [ite_neg (fun h => hz1 ((h ctrl hctrl_not).symm.trans hxy1.1))]
      rw [hA0, ite_neg (fun h => hz1 h.2), ite_neg hzx, zero_mul, zero_mul]
  · rw [ite_neg hxy1]
    by_cases hx1 : x ctrl = 1
    · have hy1 : y ctrl ≠ 1 := fun h => hxy1 ⟨hx1, h⟩
      have hxy : x ≠ y := fun h => hy1 (h ▸ hx1)
      rw [ite_neg hxy]
      refine (Finset.sum_eq_zero fun z _ => ?_).symm
      by_cases hz1 : z ctrl = 1
      · have hzy : z ≠ y := fun h => hy1 (h ▸ hz1)
        rw [ite_pos ⟨hx1, hz1⟩, ite_neg (fun h => hy1 h.2), ite_neg hzy, mul_zero]
      · have hxz : x ≠ z := fun h => hz1 (h ▸ hx1)
        rw [ite_neg (fun h => hz1 h.2), ite_neg hxz, zero_mul]
    · rw [Finset.sum_eq_single x]
      · rw [ite_neg (show ¬ (x ctrl = 1 ∧ x ctrl = 1) from fun h => hx1 h.1), ite_pos rfl, one_mul,
          ite_neg (show ¬ (x ctrl = 1 ∧ y ctrl = 1) from fun h => hx1 h.1)]
      · intro z _ hzx
        rw [ite_neg (show ¬ (x ctrl = 1 ∧ z ctrl = 1) from fun h => hx1 h.1), ite_neg hzx.symm, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma ctrlEmbeddedMat_mem_unitary {d N : ℕ} (ctrl : Fin N) (emb : Fin d ↪ Fin N)
    (hctrl : ∀ r, ctrl ≠ emb r) {U : Matrix (QubitVec d) (QubitVec d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (QubitVec d) ℂ) :
    ctrlEmbeddedMat ctrl emb U ∈ Matrix.unitaryGroup (QubitVec N) ℂ := by
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hH : (ctrlEmbeddedMat ctrl emb U)ᴴ = ctrlEmbeddedMat ctrl emb Uᴴ := by
    ext x y
    simp only [Matrix.conjTranspose_apply, ctrlEmbeddedMat]
    by_cases h : x ctrl = 1 ∧ y ctrl = 1
    · rw [ite_pos ⟨h.2, h.1⟩, ite_pos h]
      exact congrFun (congrFun (liftSubsetMat_conjTranspose emb U) x) y
    · have h' : ¬ (y ctrl = 1 ∧ x ctrl = 1) := fun h2 => h ⟨h2.2, h2.1⟩
      rw [ite_neg h', ite_neg h]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hyx : y ≠ x := Ne.symm hxy; simp [hxy, hyx]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hH,
    ← ctrlEmbeddedMat_mul ctrl emb hctrl, hU', ctrlEmbeddedMat_one]

lemma evalCliffordTWord_compiledCtrlLocalGate {d N : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r) (g : LocalGate d) :
    (compiledCtrlLocalGateWord fsk p_g ctrl emb hctrl g).length ≤ ctrlLocalGateCount fsk p_g ∧
    compiledCtrlLocalGateSteps fsk p_g g ≤ ctrlLocalBitOps fsk p_g ∧
    ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) •
          evalCliffordTWord (compiledCtrlLocalGateWord fsk p_g ctrl emb hctrl g) -
        ctrlEmbeddedMat ctrl emb (evalLocalGate g)‖ ≤ (2 : ℝ) ^ (-(p_g : ℝ)) := by
  cases g with
  | one i U hU approx happrox =>
      have hspec := embed_finiteSynth_spec fsk (pairEmb ctrl (emb i) (hctrl i)) p_g hp_g
        (ctrl1DyadicMat (fsk.entryBits 2 p_g) (approx (fsk.entryBits 2 p_g)))
        (ctrl1Mat_mem_unitary hU)
        (decodeDyadicMat_ctrl1_err (by positivity) (happrox _))
      have htarget : liftSubsetMat (pairEmb ctrl (emb i) (hctrl i)) (ctrl1Mat U) =
          ctrlEmbeddedMat ctrl emb (liftSubsetMat (singleEmb i) U) := by
        ext x y
        set f := pairEmb ctrl (emb i) (hctrl i)
        have hf0 : f 0 = ctrl := rfl
        have hf1 : f 1 = emb i := rfl
        simp only [liftSubsetMat, ctrl1Mat, ctrlEmbeddedMat]
        by_cases h1 : x ctrl = 1 ∧ y ctrl = 1
        · rw [ite_pos h1]
          have ho_iff : (∀ j : Fin N, j ∉ Set.range f → x j = y j) ↔
              ((∀ j : Fin N, j ∉ Set.range emb → x j = y j) ∧
                ∀ r : Fin d, r ∉ Set.range (singleEmb i) → x (emb r) = y (emb r)) := by
            constructor
            · intro ho; refine ⟨fun j hj => ?_, fun r hr => ?_⟩
              · by_cases hjc : j = ctrl
                · subst hjc; exact h1.1.trans h1.2.symm
                · apply ho j; rintro ⟨t, ht⟩; fin_cases t
                  · exact hjc (ht.symm.trans hf0)
                  · exact hj ⟨i, hf1.symm.trans ht⟩
              · have hri : r ≠ i := fun h => hr ⟨0, h.symm⟩
                apply ho (emb r); rintro ⟨t, ht⟩; fin_cases t
                · exact hctrl r (ht.symm.trans hf0).symm
                · exact hri (emb.injective (ht.symm.trans hf1))
            · rintro ⟨ho1, ho2⟩ j hj
              by_cases hje : j ∈ Set.range emb
              · obtain ⟨r, rfl⟩ := hje
                apply ho2 r; rintro ⟨t, ht⟩
                have hri : r = i := ht.symm
                exact hj ⟨1, by rw [hf1, hri]⟩
              · exact ho1 j hje
          by_cases ho : ∀ j : Fin N, j ∉ Set.range f → x j = y j
          · rw [ite_pos ho, ite_pos (by simpa [hf0] using h1), ite_pos (ho_iff.mp ho).1,
              ite_pos (ho_iff.mp ho).2]
            congr 1 <;> (funext t; fin_cases t; rfl)
          · rw [ite_neg ho]
            by_cases ho1 : ∀ j : Fin N, j ∉ Set.range emb → x j = y j
            · rw [ite_pos ho1, ite_neg (fun ho2 => ho (ho_iff.mpr ⟨ho1, ho2⟩))]
            · rw [ite_neg ho1]
        · rw [ite_neg h1]
          by_cases hxy : x = y
          · subst hxy
            rw [ite_pos (fun _ _ => rfl), ite_neg (by simpa [hf0] using h1), ite_pos rfl, ite_pos rfl]
          · rw [ite_neg hxy]
            by_cases ho : ∀ j : Fin N, j ∉ Set.range f → x j = y j
            · rw [ite_pos ho, ite_neg (by simpa [hf0] using h1)]
              have hne : (fun t : Fin 2 => x (f t)) ≠ (fun t : Fin 2 => y (f t)) := by
                intro h; apply hxy; funext j
                by_cases hj : j ∈ Set.range f
                · obtain ⟨t, rfl⟩ := hj; exact congrFun h t
                · exact ho j hj
              rw [ite_neg hne]
            · rw [ite_neg ho]
      refine ⟨hspec.1.trans (le_max_left _ _),
        (fsk.synth_steps_le 2 p_g _ hp_g).trans (le_max_left _ _), ?_⟩
      obtain ⟨φ, herr⟩ := hspec.2
      exact ⟨φ, by simpa [compiledCtrlLocalGateWord, evalLocalGate, htarget] using herr⟩
  | two i j hne U hU approx happrox =>
      have hspec := embed_finiteSynth_spec fsk
        (tripleEmb ctrl (emb i) (emb j) (hctrl i) (hctrl j) (emb.injective.ne hne)) p_g hp_g
        (ctrl1DyadicMat (fsk.entryBits 3 p_g) (approx (fsk.entryBits 3 p_g)))
        (ctrl1Mat_mem_unitary hU)
        (decodeDyadicMat_ctrl1_err (by positivity) (happrox _))
      have htarget :
          liftSubsetMat (tripleEmb ctrl (emb i) (emb j) (hctrl i) (hctrl j) (emb.injective.ne hne)) (ctrl1Mat U) =
          ctrlEmbeddedMat ctrl emb (liftSubsetMat (pairEmb i j hne) U) := by
        ext x y
        set f := tripleEmb ctrl (emb i) (emb j) (hctrl i) (hctrl j) (emb.injective.ne hne)
        have hf0 : f 0 = ctrl := rfl
        have hf1 : f 1 = emb i := rfl
        have hf2 : f 2 = emb j := rfl
        simp only [liftSubsetMat, ctrl1Mat, ctrlEmbeddedMat]
        by_cases h1 : x ctrl = 1 ∧ y ctrl = 1
        · rw [ite_pos h1]
          have ho_iff : (∀ u : Fin N, u ∉ Set.range f → x u = y u) ↔
              ((∀ u : Fin N, u ∉ Set.range emb → x u = y u) ∧
                ∀ r : Fin d, r ∉ Set.range (pairEmb i j hne) → x (emb r) = y (emb r)) := by
            constructor
            · intro ho; refine ⟨fun u hu => ?_, fun r hr => ?_⟩
              · by_cases huc : u = ctrl
                · subst huc; exact h1.1.trans h1.2.symm
                · apply ho u; rintro ⟨t, ht⟩; fin_cases t
                  · exact huc (ht.symm.trans hf0)
                  · exact hu ⟨i, hf1.symm.trans ht⟩
                  · exact hu ⟨j, hf2.symm.trans ht⟩
              · have hri : r ≠ i := fun h => hr ⟨0, h.symm⟩
                have hrj : r ≠ j := fun h => hr ⟨1, h.symm⟩
                apply ho (emb r); rintro ⟨t, ht⟩; fin_cases t
                · exact hctrl r (ht.symm.trans hf0).symm
                · exact hri (emb.injective (ht.symm.trans hf1))
                · exact hrj (emb.injective (ht.symm.trans hf2))
            · rintro ⟨ho1, ho2⟩ u hu
              by_cases hue : u ∈ Set.range emb
              · obtain ⟨r, rfl⟩ := hue
                apply ho2 r; rintro ⟨t, ht⟩; fin_cases t
                · exact hu ⟨1, by rw [hf1]; exact congrArg emb ht⟩
                · exact hu ⟨2, by rw [hf2]; exact congrArg emb ht⟩
              · exact ho1 u hue
          by_cases ho : ∀ u : Fin N, u ∉ Set.range f → x u = y u
          · rw [ite_pos ho, ite_pos (by simpa [hf0] using h1), ite_pos (ho_iff.mp ho).1,
              ite_pos (ho_iff.mp ho).2]
            congr 1 <;> (funext t; fin_cases t <;> rfl)
          · rw [ite_neg ho]
            by_cases ho1 : ∀ u : Fin N, u ∉ Set.range emb → x u = y u
            · rw [ite_pos ho1, ite_neg (fun ho2 => ho (ho_iff.mpr ⟨ho1, ho2⟩))]
            · rw [ite_neg ho1]
        · rw [ite_neg h1]
          by_cases hxy : x = y
          · subst hxy
            rw [ite_pos (fun _ _ => rfl), ite_neg (by simpa [hf0] using h1), ite_pos rfl, ite_pos rfl]
          · rw [ite_neg hxy]
            by_cases ho : ∀ u : Fin N, u ∉ Set.range f → x u = y u
            · rw [ite_pos ho, ite_neg (by simpa [hf0] using h1)]
              have hne_s : (fun t : Fin 3 => x (f t)) ≠ (fun t : Fin 3 => y (f t)) := by
                intro h; apply hxy; funext u
                by_cases hu : u ∈ Set.range f
                · obtain ⟨t, rfl⟩ := hu; exact congrFun h t
                · exact ho u hu
              rw [ite_neg hne_s]
            · rw [ite_neg ho]
      refine ⟨hspec.1.trans (le_max_right _ _),
        (fsk.synth_steps_le 3 p_g _ hp_g).trans (le_max_right _ _), ?_⟩
      obtain ⟨φ, herr⟩ := hspec.2
      exact ⟨φ, by simpa [compiledCtrlLocalGateWord, evalLocalGate, htarget] using herr⟩

/-- **Compiled controlled `LocalGateCircuitDesc` word (`compiledCtrlCircuitWord`):**
    Compiles every gate in `C.gates` controlled on `ctrl` using ONLY `g.approx`! -/
def compiledCtrlCircuitWord {a n S N : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (ctrl : Fin N) (emb : Fin (a + n) ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r)
    (C : LocalGateCircuitDesc a n S) : List (CliffordTGate N) :=
  C.gates.flatMap (compiledCtrlLocalGateWord fsk p_g ctrl emb hctrl)

/-- Classical bit-operation count of compiling `compiledCtrlCircuitWord`. -/
def compiledCtrlCircuitSteps {a n S : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (C : LocalGateCircuitDesc a n S) : ℕ :=
  (C.gates.map (compiledCtrlLocalGateSteps fsk p_g)).sum

theorem evalCliffordTWord_compiledCtrlCircuit {a n S N : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (hp_g : 1 ≤ p_g) (ctrl : Fin N) (emb : Fin (a + n) ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r)
    (C : LocalGateCircuitDesc a n S) :
    (compiledCtrlCircuitWord fsk p_g ctrl emb hctrl C).length ≤ S * ctrlLocalGateCount fsk p_g ∧
    compiledCtrlCircuitSteps fsk p_g C ≤ S * ctrlLocalBitOps fsk p_g ∧
    ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) •
          evalCliffordTWord (compiledCtrlCircuitWord fsk p_g ctrl emb hctrl C) -
        ctrlEmbeddedMat ctrl emb (evalLocalCircuitFlat C)‖ ≤
        (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
  have hind : ∀ (gs : List (LocalGate (a + n))),
      (gs.flatMap (compiledCtrlLocalGateWord fsk p_g ctrl emb hctrl)).length ≤
        gs.length * ctrlLocalGateCount fsk p_g ∧
      (gs.map (compiledCtrlLocalGateSteps fsk p_g)).sum ≤ gs.length * ctrlLocalBitOps fsk p_g ∧
      ∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) •
            evalCliffordTWord (gs.flatMap (compiledCtrlLocalGateWord fsk p_g ctrl emb hctrl)) -
          ctrlEmbeddedMat ctrl emb (gs.map evalLocalGate).prod‖ ≤
          (gs.length : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    intro gs; induction gs with
    | nil =>
        refine ⟨by simp, by simp, 0, by simp [evalCliffordTWord, ctrlEmbeddedMat_one]⟩
    | cons g rest ih =>
        obtain ⟨hl_r, hs_r, φ_r, herr_r⟩ := ih
        obtain ⟨hl_g, hs_g, φ_g, herr_g⟩ :=
          evalCliffordTWord_compiledCtrlLocalGate fsk p_g hp_g ctrl emb hctrl g
        have hU_rest : (rest.map evalLocalGate).prod ∈ Matrix.unitaryGroup (QubitVec (a + n)) ℂ := by
          clear hl_r hs_r φ_r herr_r hl_g hs_g φ_g herr_g
          induction rest with
          | nil => exact one_mem _
          | cons g' rest' ih' => exact mul_mem (evalLocalGate_mem_unitary g') ih'
        refine ⟨?_, ?_, φ_g + φ_r, ?_⟩
        · simp only [List.flatMap_cons, List.length_append, List.length_cons]
          calc _ ≤ ctrlLocalGateCount fsk p_g + rest.length * ctrlLocalGateCount fsk p_g := Nat.add_le_add hl_g hl_r
            _ = (rest.length + 1) * ctrlLocalGateCount fsk p_g := by ring
        · simp only [List.map_cons, List.sum_cons, List.length_cons]
          calc _ ≤ ctrlLocalBitOps fsk p_g + rest.length * ctrlLocalBitOps fsk p_g := Nat.add_le_add hs_g hs_r
            _ = (rest.length + 1) * ctrlLocalBitOps fsk p_g := by ring
        · simp only [List.flatMap_cons, List.map_cons, List.prod_cons, List.length_cons]
          rw [ctrlEmbeddedMat_mul ctrl emb hctrl]
          calc _ ≤ (2 : ℝ) ^ (-(p_g : ℝ)) + (rest.length : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) :=
                (phase_word_mul_sub_le _ _ φ_g φ_r (ctrlEmbeddedMat_mem_unitary ctrl emb hctrl hU_rest)).trans
                  (add_le_add herr_g herr_r)
            _ = ((rest.length + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by push_cast; ring
  obtain ⟨hl, hs, φ, herr⟩ := hind C.gates
  have hlenR : (C.gates.length : ℝ) ≤ (S : ℝ) := by exact_mod_cast C.hlen
  exact ⟨hl.trans (Nat.mul_le_mul_right _ C.hlen),
    hs.trans (Nat.mul_le_mul_right _ C.hlen),
    φ, herr.trans (mul_le_mul_of_nonneg_right hlenR (by positivity))⟩

/-- **Address-controlled circuit selector `selectCircuitWord` for arbitrary `M ≥ 1`
    (including non-power-of-two `M`!):**
    On `q_M = Nat.clog 2 M` address qubits `addr` + `q_M` clean ancillas `anc` + `1` clean flag `flag`,
    applies `C i` to `emb` whenever `qubitVecToNat addr = i < M`, and acts as the **EXACT IDENTITY**
    on every padding index `qubitVecToNat addr ≥ M`! -/
def selectCircuitWord {M a n S N : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (q_M : ℕ) (hqM : M ≤ 2 ^ q_M)
    (addr anc : Fin q_M → Fin N) (flag : Fin N) (emb : Fin (a + n) ↪ Fin N)
    (hdisj_aa : ∀ r s, addr r ≠ anc s) (hanc_inj : Function.Injective anc)
    (hf_anc : ∀ s, flag ≠ anc s) (hf_emb : ∀ r, flag ≠ emb r)
    (C : Fin M → LocalGateCircuitDesc a n S) : List (CliffordTGate N) :=
  let _ := hqM
  (List.finRange M).flatMap fun i =>
    let w_m := mcxPatternWord q_M addr anc flag hdisj_aa hanc_inj hf_anc (natToQubitVec q_M i.val)
    adjointCliffordTWord w_m ++ compiledCtrlCircuitWord fsk p_g flag emb hf_emb (C i) ++ w_m

/-- Exact target unitary of `selectCircuitWord` on `QubitVec N` (clean ancillas `anc = 0, flag = 0`). -/
def selectCircuitBranchTarget {M a n S N : ℕ} (q_M : ℕ)
    (addr anc : Fin q_M → Fin N) (flag : Fin N) (emb : Fin (a + n) ↪ Fin N)
    (hdisj_aa : ∀ r s, addr r ≠ anc s) (hanc_inj : Function.Injective anc)
    (hf_anc : ∀ s, flag ≠ anc s) (hf_addr : ∀ r, flag ≠ addr r)
    (C : Fin M → LocalGateCircuitDesc a n S) (i : Fin M) : Matrix (QubitVec N) (QubitVec N) ℂ :=
  let hperm := evalCliffordTWord_mcxPattern q_M addr anc flag hdisj_aa hanc_inj hf_anc hf_addr
    (natToQubitVec q_M i.val)
  let π := Classical.choose hperm
  (permMat π)ᴴ * ctrlEmbeddedMat flag emb (evalLocalCircuitFlat (C i)) * permMat π

def selectCircuitTarget {M a n S N : ℕ} (q_M : ℕ)
    (addr anc : Fin q_M → Fin N) (flag : Fin N) (emb : Fin (a + n) ↪ Fin N)
    (hdisj_aa : ∀ r s, addr r ≠ anc s) (hanc_inj : Function.Injective anc)
    (hf_anc : ∀ s, flag ≠ anc s) (hf_addr : ∀ r, flag ≠ addr r)
    (C : Fin M → LocalGateCircuitDesc a n S) : Matrix (QubitVec N) (QubitVec N) ℂ :=
  ((List.finRange M).map (selectCircuitBranchTarget q_M addr anc flag emb hdisj_aa hanc_inj hf_anc hf_addr C)).prod

/-- Exact clean-ancilla specification of `selectCircuitWord` (works for EVERY `M ≥ 1`, including
    non-power-of-two `M`, with identity on all padding states `qubitVecToNat addr ≥ M`!). -/
theorem evalCliffordTWord_selectCircuit {M a n S N : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (hp_g : 1 ≤ p_g) (q_M : ℕ) (hqM : M ≤ 2 ^ q_M)
    (addr anc : Fin q_M → Fin N) (flag : Fin N) (emb : Fin (a + n) ↪ Fin N)
    (hdisj_aa : ∀ r s, addr r ≠ anc s) (hanc_inj : Function.Injective anc)
    (hf_anc : ∀ s, flag ≠ anc s) (hf_addr : ∀ r, flag ≠ addr r)
    (hf_emb : ∀ r, flag ≠ emb r)
    (haddr_emb : ∀ r s, addr r ≠ emb s) (hanc_emb : ∀ r s, anc r ≠ emb s)
    (C : Fin M → LocalGateCircuitDesc a n S) :
    (selectCircuitWord fsk p_g q_M hqM addr anc flag emb hdisj_aa hanc_inj hf_anc hf_emb C).length ≤
      M * (S * ctrlLocalGateCount fsk p_g + 108 * q_M + 12) ∧
    selectCircuitTarget q_M addr anc flag emb hdisj_aa hanc_inj hf_anc hf_addr C ∈
      Matrix.unitaryGroup (QubitVec N) ℂ ∧
    (∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) •
          evalCliffordTWord (selectCircuitWord fsk p_g q_M hqM addr anc flag emb hdisj_aa hanc_inj hf_anc hf_emb C) -
        selectCircuitTarget q_M addr anc flag emb hdisj_aa hanc_inj hf_anc hf_addr C‖ ≤
        (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) ∧
    -- Exact clean-ancilla entry specification: applies `C i` when `val(addr) = i < M`,
    -- and EXACT IDENTITY when `val(addr) ≥ M` (padding states)!
    (∀ x y : QubitVec N, (∀ r : Fin q_M, x (anc r) = 0) → x flag = 0 →
      selectCircuitTarget q_M addr anc flag emb hdisj_aa hanc_inj hf_anc hf_addr C y x =
        if hlt : qubitVecToNat (fun r => x (addr r)) < M then
          liftSubsetMat emb (evalLocalCircuitFlat (C ⟨qubitVecToNat (fun r => x (addr r)), hlt⟩)) y x
        else if y = x then 1 else 0) := by
  have hbranch_ok : ∀ i : Fin M,
      let w_m := mcxPatternWord q_M addr anc flag hdisj_aa hanc_inj hf_anc (natToQubitVec q_M i.val)
      let w_i := adjointCliffordTWord w_m ++ compiledCtrlCircuitWord fsk p_g flag emb hf_emb (C i) ++ w_m
      w_i.length ≤ S * ctrlLocalGateCount fsk p_g + 108 * q_M + 12 ∧
      selectCircuitBranchTarget q_M addr anc flag emb hdisj_aa hanc_inj hf_anc hf_addr C i ∈
        Matrix.unitaryGroup (QubitVec N) ℂ ∧
      (∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_i -
          selectCircuitBranchTarget q_M addr anc flag emb hdisj_aa hanc_inj hf_anc hf_addr C i‖ ≤
          (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) ∧
      (∀ x y : QubitVec N, (∀ r : Fin q_M, x (anc r) = 0) → x flag = 0 →
        selectCircuitBranchTarget q_M addr anc flag emb hdisj_aa hanc_inj hf_anc hf_addr C i y x =
          if qubitVecToNat (fun r => x (addr r)) = i.val then
            liftSubsetMat emb (evalLocalCircuitFlat (C i)) y x
          else if y = x then 1 else 0) := by
    intro i
    let pat := natToQubitVec q_M i.val
    let hperm := evalCliffordTWord_mcxPattern q_M addr anc flag hdisj_aa hanc_inj hf_anc hf_addr pat
    set π := Classical.choose hperm
    have hπ_spec := Classical.choose_spec hperm
    have hm_len := mcxPatternWord_length_le q_M addr anc flag hdisj_aa hanc_inj hf_anc pat
    have hc_spec := evalCliffordTWord_compiledCtrlCircuit fsk p_g hp_g flag emb hf_emb (C i)
    have hU_ctrl := ctrlEmbeddedMat_mem_unitary flag emb hf_emb (evalLocalCircuitFlat_mem_unitary (C i))
    have hπ_u := permMat_mem_unitary' π
    have hπH_u : (permMat π)ᴴ ∈ Matrix.unitaryGroup (QubitVec N) ℂ := mem_unitaryGroup_conjTranspose hπ_u
    refine ⟨?_, mul_mem (mul_mem hπH_u hU_ctrl) hπ_u, ?_, ?_⟩
    · have hcl := hc_spec.1
      dsimp only [pat] at hm_len
      simp only [List.length_append, adjointCliffordTWord_length]; omega
    · obtain ⟨φ, herr⟩ := hc_spec.2.2
      exact ⟨φ, (permMat_conj_phase_sub_le π _ _ φ hπ_spec.1 _).trans herr⟩
    · intro x y hanc_x hflag_x
      change ((permMat π)ᴴ * ctrlEmbeddedMat flag emb (evalLocalCircuitFlat (C i)) * permMat π) y x = _
      rw [permMat_conj_apply]
      have hmatch_iff : (∀ r : Fin q_M, x (addr r) = pat r) ↔
          qubitVecToNat (fun r => x (addr r)) = i.val := by
        constructor
        · intro h
          have heq : (fun r => x (addr r)) = pat := funext h
          rw [heq, qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hqM)]
        · intro h r
          have heq := natToQubitVec_qubitVecToNat (fun s => x (addr s))
          rw [h] at heq; exact (congrFun heq r).symm
      have hπx : π x = Function.update x flag (if qubitVecToNat (fun r => x (addr r)) = i.val then 1 else 0) := by
        rw [hπ_spec.2 x hanc_x, hflag_x]
        congr 1; by_cases h : qubitVecToNat (fun r => x (addr r)) = i.val
        · rw [ite_pos (hmatch_iff.mpr h), ite_pos h]; decide
        · rw [ite_neg (mt hmatch_iff.mp h), ite_neg h]
      -- Check whether `π y` can match `π x` outside `emb`
      have hS_inj : ∀ z : QubitVec N, (∀ r : Fin q_M, z (anc r) = 0) → ∀ r : Fin q_M, π z (anc r) = 0 := by
        intro z hz r; rw [hπ_spec.2 z hz, Function.update_of_ne (hf_anc r).symm, hz r]
      have hclean_inv : ∀ z : QubitVec N, (∀ r : Fin q_M, π z (anc r) = 0) → ∀ r : Fin q_M, z (anc r) = 0 := by
        intro z hz
        let S : Finset (QubitVec N) := Finset.univ.filter fun u => ∀ r : Fin q_M, u (anc r) = 0
        have hsub : S.image π ⊆ S := by
          intro u hu; rw [Finset.mem_image] at hu; obtain ⟨v, hv, rfl⟩ := hu
          rw [Finset.mem_filter] at hv ⊢; exact ⟨Finset.mem_univ _, hS_inj v hv.2⟩
        have heq : S.image π = S := Finset.eq_of_subset_of_card_le hsub
          (Finset.card_image_of_injective S π.injective).ge
        have hmem : π z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
        rw [← heq, Finset.mem_image] at hmem
        obtain ⟨v, hv, hveq⟩ := hmem
        exact (Finset.mem_filter.mp ((π.injective hveq) ▸ hv)).2
      by_cases hi : qubitVecToNat (fun r => x (addr r)) = i.val
      · rw [ite_pos hi]
        rw [ite_pos hi] at hπx
        by_cases ho : ∀ u : Fin N, u ∉ Set.range emb → y u = x u
        · have hanc_y : ∀ r : Fin q_M, y (anc r) = 0 := fun r => by
            rw [ho (anc r) (fun ⟨s, hs⟩ => hanc_emb r s hs.symm)]; exact hanc_x r
          have hflag_y : y flag = 0 := by rw [ho flag (fun ⟨s, hs⟩ => hf_emb s hs.symm)]; exact hflag_x
          have haddr_y : ∀ r, y (addr r) = x (addr r) := fun r =>
            ho (addr r) (fun ⟨s, hs⟩ => haddr_emb r s hs.symm)
          have hπy : π y = Function.update y flag 1 := by
            rw [hπ_spec.2 y hanc_y, hflag_y]
            simp_rw [haddr_y]
            rw [ite_pos (hmatch_iff.mpr hi)]; rfl
          simp only [ctrlEmbeddedMat, hπy, hπx, Function.update_self, and_self, ↓reduceIte, liftSubsetMat]
          have ho' : ∀ u : Fin N, u ∉ Set.range emb →
              Function.update y flag 1 u = Function.update x flag 1 u := fun u hu => by
            by_cases huf : u = flag
            · subst huf; simp
            · simp [huf, ho u hu]
          rw [ite_pos ho', ite_pos ho]
          congr 1 <;> (funext r; exact Function.update_of_ne (hf_emb r).symm _ _)
        · rw [liftSubsetMat, ite_neg ho]
          simp only [ctrlEmbeddedMat]
          by_cases hf1 : π y flag = 1 ∧ π x flag = 1
          · rw [ite_pos hf1, liftSubsetMat]
            have hnot_ho' : ¬ ∀ u : Fin N, u ∉ Set.range emb → π y u = π x u := by
              intro ho'
              have hanc_y : ∀ r : Fin q_M, y (anc r) = 0 := hclean_inv y (fun r => by
                rw [ho' (anc r) (fun ⟨s, hs⟩ => hanc_emb r s hs.symm), hπx,
                  Function.update_of_ne (hf_anc r).symm, hanc_x r])
              have hπy := hπ_spec.2 y hanc_y
              have hy_ne_f : ∀ u : Fin N, u ≠ flag → u ∉ Set.range emb → y u = x u := fun u huf hue => by
                have h1 := ho' u hue
                rw [hπy, hπx, Function.update_of_ne huf, Function.update_of_ne huf] at h1
                exact h1
              have haddr_y : ∀ r, y (addr r) = x (addr r) := fun r =>
                hy_ne_f (addr r) (hf_addr r).symm (fun ⟨s, hs⟩ => haddr_emb r s hs.symm)
              have hfy : y flag = 0 := by
                have h1 := hf1.1
                rw [hπy, Function.update_self] at h1
                simp_rw [haddr_y] at h1
                rw [ite_pos (hmatch_iff.mpr hi)] at h1
                rcases qbit_cases (y flag) with h | h
                · exact h
                · rw [h] at h1; exact absurd h1 (by decide)
              apply ho; intro u hue
              by_cases huf : u = flag
              · subst huf; rw [hfy, hflag_x]
              · exact hy_ne_f u huf hue
            rw [ite_neg hnot_ho']
          · rw [ite_neg hf1]
            have hne_π : π y ≠ π x := fun h => hf1 ⟨by rw [h, hπx]; simp, by rw [hπx]; simp⟩
            rw [ite_neg hne_π]
      · rw [ite_neg hi]
        rw [ite_neg hi] at hπx
        have hπx_f : π x flag = 0 := by rw [hπx]; simp
        have hnot1 : ¬ (π y flag = 1 ∧ π x flag = 1) := fun h => by rw [hπx_f] at h; exact absurd h.2 (by decide)
        simp only [ctrlEmbeddedMat, ite_neg hnot1, π.injective.eq_iff]
  -- Assemble the `M` branches via `list_word_compile_telescope`
  let steps := (List.finRange M).map fun i =>
    let w_m := mcxPatternWord q_M addr anc flag hdisj_aa hanc_inj hf_anc (natToQubitVec q_M i.val)
    (adjointCliffordTWord w_m ++ compiledCtrlCircuitWord fsk p_g flag emb hf_emb (C i) ++ w_m,
     selectCircuitBranchTarget q_M addr anc flag emb hdisj_aa hanc_inj hf_anc hf_addr C i,
     (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)))
  have htel := list_word_compile_telescope steps (fun s hs => by
    simp only [steps, List.mem_map] at hs
    obtain ⟨i, _, rfl⟩ := hs
    exact ⟨(hbranch_ok i).2.1, (hbranch_ok i).2.2.1⟩)
  have hword_eq : selectCircuitWord fsk p_g q_M hqM addr anc flag emb hdisj_aa hanc_inj hf_anc hf_emb C =
      steps.flatMap Prod.fst := by
    simp [selectCircuitWord, steps, List.flatMap_map]
  have htarg_eq : selectCircuitTarget q_M addr anc flag emb hdisj_aa hanc_inj hf_anc hf_addr C =
      (steps.map fun s => s.2.1).prod := by
    simp [selectCircuitTarget, steps, List.map_map, Function.comp_def]
  have hlen_tot : (selectCircuitWord fsk p_g q_M hqM addr anc flag emb hdisj_aa hanc_inj hf_anc hf_emb C).length ≤
      M * (S * ctrlLocalGateCount fsk p_g + 108 * q_M + 12) := by
    have h1 := list_length_flatMap_le (List.finRange M)
      (fun i =>
        let w_m := mcxPatternWord q_M addr anc flag hdisj_aa hanc_inj hf_anc (natToQubitVec q_M i.val)
        adjointCliffordTWord w_m ++ compiledCtrlCircuitWord fsk p_g flag emb hf_emb (C i) ++ w_m)
      (S * ctrlLocalGateCount fsk p_g + 108 * q_M + 12)
      (fun i _ => (hbranch_ok i).1)
    simpa [selectCircuitWord] using h1
  have hsum_err : (steps.map fun s => s.2.2).sum = (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    simp only [steps, List.map_map, Function.comp_def, List.map_const', List.length_finRange,
      List.sum_replicate, nsmul_eq_mul]
    ring
  refine ⟨hlen_tot, htarg_eq ▸ htel.1, ?_, ?_⟩
  · obtain ⟨φ, herr⟩ := htel.2
    rw [← hword_eq, ← htarg_eq, hsum_err] at herr
    exact ⟨φ, herr⟩
  · -- Prove exact entry action over `List.finRange M` by induction on any nodup list `L`!
    have hind_L : ∀ (L : List (Fin M)), L.Nodup →
        ∀ x y : QubitVec N, (∀ r : Fin q_M, x (anc r) = 0) → x flag = 0 →
          (L.map (selectCircuitBranchTarget q_M addr anc flag emb hdisj_aa hanc_inj hf_anc hf_addr C)).prod y x =
            if h : ∃ i ∈ L, qubitVecToNat (fun r => x (addr r)) = i.val then
              liftSubsetMat emb (evalLocalCircuitFlat (C h.choose)) y x
            else if y = x then 1 else 0 := by
      intro L hnd
      induction L with
      | nil =>
          intro x y _ _
          simp only [List.map_nil, List.prod_nil, Matrix.one_apply, List.not_mem_nil, false_and,
            exists_false, ↓reduceDIte]
      | cons i0 rest ih =>
          rw [List.nodup_cons] at hnd
          intro x y hanc_x hflag_x
          simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
          have hih := ih hnd.2 x
          by_cases h_in_rest : ∃ i ∈ rest, qubitVecToNat (fun r => x (addr r)) = i.val
          · obtain ⟨i1, hi1_mem, hi1_eq⟩ := h_in_rest
            have hne01 : i1.val ≠ i0.val := fun h => hnd.1 ((Fin.ext h) ▸ hi1_mem)
            have hex_cons : ∃ i ∈ i0 :: rest, qubitVecToNat (fun r => x (addr r)) = i.val :=
              ⟨i1, List.mem_cons_of_mem _ hi1_mem, hi1_eq⟩
            have hch_cons : hex_cons.choose = i1 := by
              have hspec := hex_cons.choose_spec
              exact Fin.ext (hspec.2.symm.trans hi1_eq)
            have hch_rest : (⟨i1, hi1_mem, hi1_eq⟩ : ∃ i ∈ rest, qubitVecToNat (fun r => x (addr r)) = i.val).choose = i1 := by
              have hspec := (⟨i1, hi1_mem, hi1_eq⟩ : ∃ i ∈ rest, qubitVecToNat (fun r => x (addr r)) = i.val).choose_spec
              exact Fin.ext (hspec.2.symm.trans hi1_eq)
            rw [dite_pos hex_cons, hch_cons]
            rw [Finset.sum_eq_single y]
            · rw [hih y hanc_x hflag_x, dite_pos ⟨i1, hi1_mem, hi1_eq⟩, hch_rest]
              by_cases ho : ∀ u : Fin N, u ∉ Set.range emb → y u = x u
              · have hanc_y : ∀ r, y (anc r) = 0 := fun r => by
                  rw [ho (anc r) (fun ⟨s, hs⟩ => hanc_emb r s hs.symm)]; exact hanc_x r
                have hflag_y : y flag = 0 := by rw [ho flag (fun ⟨s, hs⟩ => hf_emb s hs.symm)]; exact hflag_x
                have haddr_y : qubitVecToNat (fun r => y (addr r)) = i1.val := by
                  have : (fun r => y (addr r)) = fun r => x (addr r) := funext fun r =>
                    ho (addr r) (fun ⟨s, hs⟩ => haddr_emb r s hs.symm)
                  rw [this, hi1_eq]
                rw [(hbranch_ok i0).2.2.2 y y hanc_y hflag_y, haddr_y, ite_neg hne01, ite_pos rfl, one_mul]
              · rw [liftSubsetMat, ite_neg ho, mul_zero]
            · intro z _ hzy
              rw [hih z hanc_x hflag_x, dite_pos ⟨i1, hi1_mem, hi1_eq⟩, hch_rest]
              by_cases ho : ∀ u : Fin N, u ∉ Set.range emb → z u = x u
              · have hanc_z : ∀ r, z (anc r) = 0 := fun r => by
                  rw [ho (anc r) (fun ⟨s, hs⟩ => hanc_emb r s hs.symm)]; exact hanc_x r
                have hflag_z : z flag = 0 := by rw [ho flag (fun ⟨s, hs⟩ => hf_emb s hs.symm)]; exact hflag_x
                have haddr_z : qubitVecToNat (fun r => z (addr r)) = i1.val := by
                  have : (fun r => z (addr r)) = fun r => x (addr r) := funext fun r =>
                    ho (addr r) (fun ⟨s, hs⟩ => haddr_emb r s hs.symm)
                  rw [this, hi1_eq]
                rw [(hbranch_ok i0).2.2.2 z y hanc_z hflag_z, haddr_z, ite_neg hne01, ite_neg hzy.symm, zero_mul]
              · rw [liftSubsetMat, ite_neg ho, mul_zero]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
          · -- Not in `rest`, so `rest` acts as exact identity `z = x`!
            rw [Finset.sum_eq_single x]
            · rw [hih x hanc_x hflag_x, dite_neg h_in_rest, ite_pos rfl, mul_one,
                (hbranch_ok i0).2.2.2 x y hanc_x hflag_x]
              by_cases hi0 : qubitVecToNat (fun r => x (addr r)) = i0.val
              · have hex_cons : ∃ i ∈ i0 :: rest, qubitVecToNat (fun r => x (addr r)) = i.val :=
                  ⟨i0, List.mem_cons_self, hi0⟩
                have hch : hex_cons.choose = i0 := Fin.ext (hex_cons.choose_spec.2.symm.trans hi0)
                rw [ite_pos hi0, dite_pos hex_cons, hch]
              · have hno : ¬ ∃ i ∈ i0 :: rest, qubitVecToNat (fun r => x (addr r)) = i.val := by
                  rintro ⟨i, hi, heq⟩; rcases List.mem_cons.mp hi with rfl | hi
                  · exact hi0 heq
                  · exact h_in_rest ⟨i, hi, heq⟩
                rw [ite_neg hi0, dite_neg hno]
            · intro z _ hzx
              rw [hih z hanc_x hflag_x, dite_neg h_in_rest, ite_neg hzx, mul_zero]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
    intro x y hanc_x hflag_x
    rw [selectCircuitTarget, hind_L (List.finRange M) (List.nodup_finRange M) x y hanc_x hflag_x]
    by_cases hlt : qubitVecToNat (fun r => x (addr r)) < M
    · have hex : ∃ i ∈ List.finRange M, qubitVecToNat (fun r => x (addr r)) = i.val :=
        ⟨⟨qubitVecToNat (fun r => x (addr r)), hlt⟩, List.mem_finRange _, rfl⟩
      have hch : hex.choose = ⟨qubitVecToNat (fun r => x (addr r)), hlt⟩ :=
        Fin.ext hex.choose_spec.2.symm
      rw [dite_pos hlt, dite_pos hex, hch]
    · have hno : ¬ ∃ i ∈ List.finRange M, qubitVecToNat (fun r => x (addr r)) = i.val := by
        rintro ⟨i, _, heq⟩; exact hlt (heq.symm ▸ i.isLt)
      rw [dite_neg hlt, dite_neg hno]

/-! ### Mandatory Item 05 Regression Tests -/

/-- **Item 05 Mandatory Regression (`non_pow2_select_regression`, `M = 3`, `q_M = 2`):**
    On a non-power-of-two list of `M = 3` local-gate circuits `C : Fin 3 → LocalGateCircuitDesc a n S`,
    `selectCircuitWord` compiles to an actual Clifford+T word of length
    `≤ 3 * (S * ctrlLocalGateCount fsk p_g + 228)` approximating `selectCircuitTarget` within
    `3 * S * 2^{-p_g}`, where `selectCircuitTarget` executes `C 0, C 1, C 2` on indices `0, 1, 2`
    and acts as the **EXACT IDENTITY `I`** on the padding index `3`! -/
theorem non_pow2_select_regression {a n S N : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (addr anc : Fin 2 → Fin N) (flag : Fin N) (emb : Fin (a + n) ↪ Fin N)
    (hdisj_aa : ∀ r s, addr r ≠ anc s) (hanc_inj : Function.Injective anc)
    (hf_anc : ∀ s, flag ≠ anc s) (hf_addr : ∀ r, flag ≠ addr r) (hf_emb : ∀ r, flag ≠ emb r)
    (haddr_emb : ∀ r s, addr r ≠ emb s) (hanc_emb : ∀ r s, anc r ≠ emb s)
    (C : Fin 3 → LocalGateCircuitDesc a n S) :
    let w := selectCircuitWord fsk p_g 2 (by norm_num) addr anc flag emb hdisj_aa hanc_inj hf_anc hf_emb C
    let U := selectCircuitTarget 2 addr anc flag emb hdisj_aa hanc_inj hf_anc hf_addr C
    w.length ≤ 3 * (S * ctrlLocalGateCount fsk p_g + 228) ∧
    (∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w - U‖ ≤
      3 * (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) ∧
    -- On index `i ∈ {0, 1, 2}`: executes `C i`
    (∀ (i : Fin 3) (x y : QubitVec N), (∀ r, x (anc r) = 0) → x flag = 0 →
      qubitVecToNat (fun r => x (addr r)) = i.val →
      U y x = liftSubsetMat emb (evalLocalCircuitFlat (C i)) y x) ∧
    -- On padding index `3` (`addr = (1, 1)`): acts as EXACT IDENTITY `I`!
    (∀ (x y : QubitVec N), (∀ r, x (anc r) = 0) → x flag = 0 →
      qubitVecToNat (fun r => x (addr r)) = 3 →
      U y x = if y = x then 1 else 0) := by
  have h := evalCliffordTWord_selectCircuit fsk p_g hp_g 2 (by norm_num : 3 ≤ 2 ^ 2) addr anc flag emb
    hdisj_aa hanc_inj hf_anc hf_addr hf_emb haddr_emb hanc_emb C
  refine ⟨by simpa using h.1, by simpa using h.2.2.1, ?_, ?_⟩
  · intro i x y hax hfx hidx
    rw [h.2.2.2 x y hax hfx, dite_pos (by omega : qubitVecToNat (fun r => x (addr r)) < 3)]
    have hfin : (⟨qubitVecToNat (fun r => x (addr r)), by omega⟩ : Fin 3) = i := Fin.ext hidx
    rw [hfin]
  · intro x y hax hfx hidx
    rw [h.2.2.2 x y hax hfx, dite_neg (by omega : ¬ qubitVecToNat (fun r => x (addr r)) < 3)]

/-- **Item 05 Mandatory Regression (`perturbed_rotation_regression`):**
    Fix ONE dyadic description oracle `D_hat` (rounding `R_y(0) = I`) and consider TWO DISTINCT
    exact 1-qubit rotations `U₁ = R_y(0) = I` and `U₂ = R_y(2^{-(b+2)}) ≠ U₁` lying in the same
    `2^{-b}` ball around `decode D_hat` (`b := fsk.entryBits 2 p_g`).
    Then:
    1. `U₁ ≠ U₂` (nonzero perturbation: `‖U₂ - U₁‖ > 0`),
    2. Both `LocalGateCircuitDesc 0 1 1` inputs share the SAME finite dyadic description, so
       `compiledCtrlCircuitWord` produces the **EXACT SAME** Clifford+T word `w` for both,
    3. That SAME Clifford+T word `w` meets L2 operator-norm error `≤ 2^{-p_g}` against BOTH
       `ctrlEmbeddedMat U₁` AND `ctrlEmbeddedMat U₂`! -/
theorem perturbed_rotation_regression (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g) :
    let b := fsk.entryBits 2 p_g
    let θ : ℝ := (2 : ℝ) ^ (-((b + 2 : ℕ) : ℝ))
    let U₁ : Matrix (QubitVec 1) (QubitVec 1) ℂ := mat1OfQubit (realRot2 1 0)
    let U₂ : Matrix (QubitVec 1) (QubitVec 1) ℂ := mat1OfQubit (realRot2 (Real.cos θ) (Real.sin θ))
    let emb : Fin (0 + 1) ↪ Fin 2 := ⟨fun _ => (1 : Fin 2), fun a b _ => Fin.ext (by omega)⟩
    let hctrl : ∀ r, (0 : Fin 2) ≠ emb r := fun _ => show (0 : Fin 2) ≠ 1 by decide
    ∃ (C₁ C₂ : LocalGateCircuitDesc 0 1 1),
      evalLocalCircuitFlat C₁ = U₁ ∧
      evalLocalCircuitFlat C₂ = U₂ ∧
      U₁ ≠ U₂ ∧
      compiledCtrlCircuitWord fsk p_g (0 : Fin 2) emb hctrl C₁ =
        compiledCtrlCircuitWord fsk p_g (0 : Fin 2) emb hctrl C₂ ∧
      (∃ φ₁ : ℝ, ‖Complex.exp (Complex.I * (φ₁ : ℂ)) •
          evalCliffordTWord (compiledCtrlCircuitWord fsk p_g (0 : Fin 2) emb hctrl C₁) -
          ctrlEmbeddedMat (0 : Fin 2) emb U₁‖ ≤ (2 : ℝ) ^ (-(p_g : ℝ))) ∧
      (∃ φ₂ : ℝ, ‖Complex.exp (Complex.I * (φ₂ : ℂ)) •
          evalCliffordTWord (compiledCtrlCircuitWord fsk p_g (0 : Fin 2) emb hctrl C₁) -
          ctrlEmbeddedMat (0 : Fin 2) emb U₂‖ ≤ (2 : ℝ) ^ (-(p_g : ℝ))) := by
  intro b θ U₁ U₂ emb hctrl
  let D_hat : ℕ → DyadicMat 1 := fun k => roundNearestMat k U₁
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_le : θ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
    dsimp only [θ]
    rw [Nat.cast_add, Nat.cast_ofNat, neg_add, Real.rpow_add (by norm_num)]
    have h2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    rw [h2, mul_comm]
  have hθ_lt_pi : θ < Real.pi := by
    have h2b : (2 : ℝ) ^ (-(b : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith [Real.pi_gt_three]
  have hU₁_u : U₁ ∈ Matrix.unitaryGroup (QubitVec 1) ℂ :=
    mat1OfQubit_mem_unitary (realRot2_mem_unitary (by norm_num))
  have hU₂_u : U₂ ∈ Matrix.unitaryGroup (QubitVec 1) ℂ :=
    mat1OfQubit_mem_unitary (realRot2_mem_unitary (by rw [Real.cos_sq_add_sin_sq]))
  -- Exact dyadic approximation for `U₁` (all entries are 0 or 1, hence exact at EVERY `k`!)
  have happrox1 : ∀ k x y, ‖decodeDyadicMat k (D_hat k) x y - U₁ x y‖ ≤ (2 : ℝ) ^ (-(k : ℝ)) :=
    fun k x y => decodeDyadicMat_roundNearest_err k U₁ x y
  -- Note: for `U₁` (whose entries are `0` or `1`), `decodeDyadicMat k (D_hat k) x y = U₁ x y` EXACTLY!
  have hD_exact : ∀ k x y, decodeDyadicMat k (D_hat k) x y = U₁ x y := by
    intro k x y
    have hround_int : ∀ z : ℤ, roundNearestReal k (z : ℝ) = z * (2 : ℤ) ^ k := by
      intro z
      unfold roundNearestReal
      have h1 : (z : ℝ) * (2 : ℝ) ^ k + 1 / 2 = ((z * (2 : ℤ) ^ k : ℤ) : ℝ) + 1 / 2 := by push_cast; ring
      rw [h1, Int.floor_eq_iff]
      constructor <;> linarith
    have hdec_int : ∀ z : ℤ, decodeDyadicEntry k (z * (2 : ℤ) ^ k, 0) = (z : ℂ) := by
      intro z
      have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
      simp only [decodeDyadicEntry, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_zero,
        zero_mul, Complex.ofReal_zero, mul_zero, add_zero, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_natCast, mul_assoc, mul_inv_cancel₀ h2, mul_one]
      norm_cast
    have hdec0 : decodeDyadicEntry k (0, 0) = 0 := by simp [decodeDyadicEntry]
    simp only [decodeDyadicMat, D_hat, roundNearestMat, roundNearestComplex, U₁, mat1OfQubit, realRot2,
      Matrix.of_apply]
    rcases qbit_cases (x 0) with hx | hx <;> rcases qbit_cases (y 0) with hy | hy
    · simp only [hx, hy, Complex.ofReal_re, Complex.ofReal_im]
      rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, hround_int 1,
        show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, hround_int 0, zero_mul, hdec_int 1]; norm_num
    · simp only [hx, hy, Complex.ofReal_zero, neg_zero, Complex.zero_re, Complex.zero_im]
      rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, hround_int 0, zero_mul, hdec0]
    · simp only [hx, hy, Complex.ofReal_zero, Complex.zero_re, Complex.zero_im]
      rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, hround_int 0, zero_mul, hdec0]
    · simp only [hx, hy, Complex.ofReal_re, Complex.ofReal_im]
      rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, hround_int 1,
        show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, hround_int 0, zero_mul, hdec_int 1]; norm_num
  -- Entrywise distance `‖U₁ - U₂‖_∞ ≤ θ ≤ (1/4) * 2^{-b} ≤ 2^{-b}`!
  have hU12_entry : ∀ x y : QubitVec 1, ‖U₁ x y - U₂ x y‖ ≤ θ := by
    intro x y
    have hsin : |Real.sin θ| ≤ θ := by
      have := Real.abs_sin_le_abs (x := θ); rwa [abs_of_pos hθ_pos] at this
    have hcos : |1 - Real.cos θ| ≤ θ := by
      have h1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
      have h2 : 1 - Real.cos θ ≤ θ := by
        have hsin2 := Real.sin_sq_add_cos_sq (θ / 2)
        have hcos2 : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
          have := Real.cos_two_mul (θ / 2)
          have htwo : 2 * (θ / 2) = θ := by ring
          rw [htwo] at this; linarith
        have hsh : |Real.sin (θ / 2)| ≤ θ / 2 := by
          have := Real.abs_sin_le_abs (x := θ / 2)
          rwa [abs_of_pos (show 0 < θ / 2 by linarith)] at this
        have hsh_sq : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsh 2
        have hθ1 : θ ≤ 1 := by
          have h2b : (2 : ℝ) ^ (-(b : ℝ)) ≤ 1 := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
            exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
          linarith
        nlinarith
      rwa [abs_of_nonneg h1]
    simp only [U₁, U₂, mat1OfQubit, realRot2, Matrix.of_apply]
    rcases qbit_cases (x 0) with hx | hx <;> rcases qbit_cases (y 0) with hy | hy
    · simp only [hx, hy, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hcos
    · simp only [hx, hy, neg_zero, Complex.ofReal_zero, zero_sub, norm_neg, Complex.norm_real,
        Real.norm_eq_abs]; exact hsin
    · simp only [hx, hy, Complex.ofReal_zero, zero_sub, norm_neg, Complex.norm_real,
        Real.norm_eq_abs]; exact hsin
    · simp only [hx, hy, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hcos
  -- Build a shared dyadic oracle `D_shared` that equals `D_hat b` at `k = b` and rounds `U₂` elsewhere
  -- Wait: for `C₁` and `C₂` to compile to the SAME word at precision `p_g`, they ONLY need to agree
  -- on `approx b` (at `b = fsk.entryBits 2 p_g`), OR even cleaner: `C₂` uses `D_hat` at `k ≤ b`
  -- and `roundNearestMat k U₂` at `k > b`!
  let approx2 : ℕ → DyadicMat 1 := fun k => if k ≤ b then D_hat k else roundNearestMat k U₂
  have happrox2 : ∀ k x y, ‖decodeDyadicMat k (approx2 k) x y - U₂ x y‖ ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
    intro k x y
    dsimp only [approx2]; split_ifs with hk
    · rw [hD_exact k x y]
      have hmono : (2 : ℝ) ^ (-(b : ℝ)) ≤ (2 : ℝ) ^ (-(k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (Int.neg_le_neg (Int.ofNat_le.mpr hk)))
      exact (hU12_entry x y).trans (by linarith)
    · exact decodeDyadicMat_roundNearest_err k U₂ x y
  let C₁ : LocalGateCircuitDesc 0 1 1 :=
    ⟨[.one 0 U₁ hU₁_u D_hat happrox1], by simp, by omega⟩
  let C₂ : LocalGateCircuitDesc 0 1 1 :=
    ⟨[.one 0 U₂ hU₂_u approx2 happrox2], by simp, by omega⟩
  have hev1 : evalLocalCircuitFlat C₁ = U₁ := by
    simp only [evalLocalCircuitFlat, C₁, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Matrix.mul_one, evalLocalGate]
    ext x y; simp only [liftSubsetMat]
    have htriv : ∀ j : Fin (0 + 1), j ∉ Set.range (singleEmb (0 : Fin (0 + 1))) → x j = y j := fun j hj =>
      False.elim (hj ⟨0, Fin.ext (by omega)⟩)
    rw [ite_pos htriv]
    congr 1 <;> (funext i; congr 1; exact Fin.ext (by omega))
  have hev2 : evalLocalCircuitFlat C₂ = U₂ := by
    simp only [evalLocalCircuitFlat, C₂, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Matrix.mul_one, evalLocalGate]
    ext x y; simp only [liftSubsetMat]
    have htriv : ∀ j : Fin (0 + 1), j ∉ Set.range (singleEmb (0 : Fin (0 + 1))) → x j = y j := fun j hj =>
      False.elim (hj ⟨0, Fin.ext (by omega)⟩)
    rw [ite_pos htriv]
    congr 1 <;> (funext i; congr 1; exact Fin.ext (by omega))
  have hU12_ne : U₁ ≠ U₂ := by
    intro h
    have h10 := congrFun (congrFun h (fun _ => 1)) (fun _ => 0)
    simp only [U₁, U₂, mat1OfQubit, realRot2, Matrix.of_apply] at h10
    have hsin0 : Real.sin θ = 0 := by exact_mod_cast h10.symm
    exact (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne' hsin0
  have hsame_word : compiledCtrlCircuitWord fsk p_g (0 : Fin 2) emb hctrl C₁ =
      compiledCtrlCircuitWord fsk p_g (0 : Fin 2) emb hctrl C₂ := by
    simp [compiledCtrlCircuitWord, C₁, C₂, compiledCtrlLocalGateWord, approx2, b]
  have h1 := (evalCliffordTWord_compiledCtrlCircuit fsk p_g hp_g (0 : Fin 2) emb hctrl C₁).2.2
  have h2 := (evalCliffordTWord_compiledCtrlCircuit fsk p_g hp_g (0 : Fin 2) emb hctrl C₂).2.2
  rw [hev1, Nat.cast_one, one_mul] at h1
  rw [hev2, ← hsame_word, Nat.cast_one, one_mul] at h2
  exact ⟨C₁, C₂, hev1, hev2, hU12_ne, hsame_word, h1, h2⟩

end LocalGateCircuitInput

end WUP.GeneralTomography

end
