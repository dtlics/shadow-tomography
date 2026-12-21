import WUP.Foundations.FiniteSolovayKitaevSU2
import WUP.Foundations.CompiledProtocol
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Finite-Input Uniform Multi-Qubit Solovay–Kitaev Synthesis (`WUP.Foundations.FiniteSolovayKitaev`)

Implements the **finite-input uniform multi-qubit ancilla-free Solovay–Kitaev theorem**
(`app_pauli_gates.tex:14–24`, Lemma G.1) on top of `WUP.Foundations.FiniteSolovayKitaevSU2`:

1. **Section 1 — Fixed-Point Barenco 7.1 (`fpCtrlKC`), Two-Level Compilation (`fpTwoLevelToElemC`),
   and Clifford+T Compilation (`fpCompileElemWordC`):**
   - `FPElemGate q` (`single`, `cnot`, exact `pauliX`),
   - Fixed-point ancilla-free `C^k(V)` (`fpCtrlKC`) calling `fpU2SqrtC` and `fpBarenco43C`,
   - Computable involutive CNOT/X permutation reduction `fpTwoLevelPermC` (`≤ 2 * q` gates, zero error),
   - Compilation to `List (CliffordTGate q)` via `fpSynthU2C` + `fpLiftWordC`.
2. **Section 2 — Fixed-Point Givens + Diagonal Decomposition (`fpGivensDecompC`):**
   - Explicit computable binary index equivalence `finQubitEquiv q : Fin (2 ^ q) ≃ (Fin q → Qubit)`,
   - Column-L2 error-preserving fixed-point Givens elimination (exact `G_t` defined from rounded
     dyadic entries so forward column-L2 error is **purely additive** across all `N(N-1)/2` steps!),
   - 3-line unitary upper-triangle balance lemma + diagonal phase extraction.
3. **Section 3 — Uniform Finite-Input Multi-Qubit Synthesis, Lemma G.1, & Regressions:**
   - `finiteEntryBits q p := p + 8 * q + 32`,
   - ONE deterministic algorithm `finiteSynthComp (q p : ℕ) (U_hat : FiniteEntryMat q (finiteEntryBits q p))`
     taking **ONLY `(q, p, U_hat)` (NEVER `U`)**, with genuine step-counted cost `finiteSynthSteps`,
   - `finiteSynth_uniform_spec` (one `U_hat`, uniform over ALL `U ∈ U(2^q)` in its `2^{-b}` ball),
   - Added controls `c` (`controlledFiniteEntryMat`, `controlledUnitaryMat`, `finiteLemAppSynthesis`
     with `0` extra ancillas and POVM TV distortion `≤ 2^{-p}` on every mixed state `ρ` and POVM `M`),
   - `UniformSolovayKitaevSpec`, `uniformSolovayKitaevInstance`, `finiteSolovayKitaevInstance : SolovayKitaevSpec`,
   - Concrete regression proofs: two distinct unitaries `U₁ ≠ U₂` synthesized by the **IDENTICAL** word
     from ONE `U_hat`, non-trivial step-count lower bound (`1000 ≤ finiteSynthSteps`), and controlled-gate
     regression (`c = 1, q = 1, p = 2`).
-/

namespace WUP.Foundations

open BigOperators Matrix
open scoped Matrix.Norms.L2Operator

/-! ## Section 1: Fixed-Point Barenco 7.1, Two-Level Reduction & Clifford+T Compilation -/

section FixedPointMultiQubit

/-- Fixed-point elementary ancilla-free gate on `q` qubits:
    - `single i G_hat`: single-qubit gate given by a `2 × 2` fixed-point complex matrix `G_hat`,
    - `cnot ctrl tgt hne`: exact `CNOT`,
    - `pauliX i`: exact single-qubit `X = H T⁴ H` (zero synthesis error). -/
inductive FPElemGate (q : ℕ) : Type
  | single (i : Fin q) (G_hat : Matrix Qubit Qubit FPC) : FPElemGate q
  | cnot (ctrl tgt : Fin q) (hne : ctrl ≠ tgt) : FPElemGate q
  | pauliX (i : Fin q) : FPElemGate q

/-- Entrywise fixed-point approximation predicate between a list of `FPElemGate q`
    and a parallel list of exact `ElemGate q`. -/
inductive FPElemGateApprox (B : ℕ) (e : ℝ) : {q : ℕ} → FPElemGate q → ElemGate q → Prop
  | single {q : ℕ} (i : Fin q) (G_hat : Matrix Qubit Qubit FPC)
      (G : Matrix Qubit Qubit ℂ) (hG : G ∈ Matrix.unitaryGroup Qubit ℂ)
      (h : ∀ a b : Qubit, ‖decodeFiniteEntry B (G_hat a b) - G a b‖ ≤ e) :
      FPElemGateApprox B e (.single i G_hat) (.single i G hG)
  | cnot {q : ℕ} (c t : Fin q) (hne : c ≠ t) :
      FPElemGateApprox B e (.cnot c t hne) (.cnot c t hne)
  | pauliX {q : ℕ} (i : Fin q) :
      FPElemGateApprox B e (.pauliX i) (.single i pauliX1Mat pauliX1Mat_mem_unitary)

lemma FPElemGateApprox.mono {B : ℕ} {e₁ e₂ : ℝ} (hle : e₁ ≤ e₂)
    {q : ℕ} {gf : FPElemGate q} {ge : ElemGate q}
    (h : FPElemGateApprox B e₁ gf ge) : FPElemGateApprox B e₂ gf ge := by
  cases h with
  | single i Gh G hG h => exact .single i Gh G hG (fun a b => (h a b).trans hle)
  | cnot c t hne => exact .cnot c t hne
  | pauliX i => exact .pauliX i

private lemma qubit_cases (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma ite_true_of {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a :=
  ite_eq_left_iff.mpr fun hn => False.elim (hn h)

private lemma ite_false_of {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b :=
  ite_eq_right_iff.mpr fun hp => False.elim (h hp)

private lemma dite_true_of {p : Prop} [Decidable p] {α : Type} {a : p → α} {b : ¬ p → α} (h : p) :
    (if h' : p then a h' else b h') = a h := by
  simp only [h, ↓reduceDIte]

private lemma dite_false_of {p : Prop} [Decidable p] {α : Type} {a : p → α} {b : ¬ p → α} (h : ¬ p) :
    (if h' : p then a h' else b h') = b h := by
  simp only [h, ↓reduceDIte]

private lemma forall₂_append_of {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h₁ : List.Forall₂ R l₁ r₁) (h₂ : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hr _ ih => exact List.Forall₂.cons hr ih

private lemma forall₂_reverse_of {α β : Type} {R : α → β → Prop} {l : List α} {r : List β}
    (h : List.Forall₂ R l r) : List.Forall₂ R l.reverse r.reverse := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hr _ ih =>
      simpa only [List.reverse_cons] using forall₂_append_of ih (List.Forall₂.cons hr List.Forall₂.nil)

/-- Exact `2 × 2` fixed-point conjugate transpose (zero rounding error). -/
def fpMat2ConjTransposeC (B : ℕ) (M : Matrix Qubit Qubit FPC) :
    SynthComp (Matrix Qubit Qubit FPC) :=
  (fpcConjC B (M 0 0)).bind fun m00 =>
  (fpcConjC B (M 1 0)).bind fun m01 =>
  (fpcConjC B (M 0 1)).bind fun m10 =>
  (fpcConjC B (M 1 1)).bind fun m11 =>
  SynthComp.pure !![m00, m01; m10, m11]

lemma fpMat2ConjTransposeC_steps (B : ℕ) (M : Matrix Qubit Qubit FPC) :
    (fpMat2ConjTransposeC B M).steps = 16 * (B + 16) := by
  simp only [fpMat2ConjTransposeC, fpcConjC, fpNegC, SynthComp.bind_steps, SynthComp.pure_steps]
  ring

lemma fpMat2ConjTransposeC_decode (B : ℕ) (M : Matrix Qubit Qubit FPC) (i j : Qubit) :
    decodeFiniteEntry B ((fpMat2ConjTransposeC B M).val i j) =
      star (decodeFiniteEntry B (M j i)) := by
  fin_cases i <;> fin_cases j <;>
    simp [fpMat2ConjTransposeC, decodeFiniteEntry_conj]

/-- Fixed-point exact `X` matrix `!![0, 1; 1, 0]` at precision `B`. -/
def fpPauliXMat (B : ℕ) : Matrix Qubit Qubit FPC :=
  !![fpcZero, fpcOne B; fpcOne B, fpcZero]

lemma fpPauliXMat_decode (B : ℕ) (i j : Qubit) :
    decodeFiniteEntry B (fpPauliXMat B i j) = pauliX1Mat i j := by
  fin_cases i <;> fin_cases j <;>
    simp [fpPauliXMat, pauliX1Mat, decodeFiniteEntry_zero, decodeFiniteEntry_one]

/-- Exact fixed-point conjugation `X * M * X` swapping `(0,0) ↔ (1,1)` and `(0,1) ↔ (1,0)`. -/
def fpMat2ConjXC (B : ℕ) (M : Matrix Qubit Qubit FPC) : SynthComp (Matrix Qubit Qubit FPC) :=
  ⟨!![M 1 1, M 1 0; M 0 1, M 0 0], 4 * (B + 16)⟩

lemma fpMat2ConjXC_decode (B : ℕ) (M : Matrix Qubit Qubit FPC) (i j : Qubit) :
    decodeFiniteEntry B ((fpMat2ConjXC B M).val i j) =
      (pauliX1Mat * (Matrix.of fun a b => decodeFiniteEntry B (M a b)) * pauliX1Mat) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [fpMat2ConjXC, pauliX1Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]

/-- Helper: `eval1QWord w` matches `Matrix.reindex qubit1Equiv qubit1Equiv (evalCliffordTWord w)`. -/
lemma eval1QWord_eq_reindex (w : List (CliffordTGate 1)) :
    eval1QWord w = Matrix.reindex qubit1Equiv qubit1Equiv (evalCliffordTWord w) := by
  induction w with
  | nil =>
      ext i j
      simp only [eval1QWord, evalCliffordTWord, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.one_apply]
      have hiff : qubit1Equiv.symm i = qubit1Equiv.symm j ↔ i = j := qubit1Equiv.symm.injective.eq_iff
      simp [hiff]
  | cons g gs ih =>
      rw [eval1QWord, evalCliffordTWord, Matrix.reindex_apply,
        ← Matrix.submatrix_mul_equiv (e₂ := qubit1Equiv.symm),
        ← Matrix.reindex_apply, ← Matrix.reindex_apply, ← ih]
      congr 1
      cases g with
      | H i =>
          have hi : i = 0 := Subsingleton.elim i 0; subst hi
          ext a b; fin_cases a <;> fin_cases b <;>
            simp [eval1QGate, evalCliffordTGate, liftSingleQubitGate, qubit1Equiv, hadamard1Mat]
      | T i =>
          have hi : i = 0 := Subsingleton.elim i 0; subst hi
          ext a b; fin_cases a <;> fin_cases b <;>
            simp [eval1QGate, evalCliffordTGate, liftSingleQubitGate, qubit1Equiv, tGate1Mat]
      | Tdag i =>
          have hi : i = 0 := Subsingleton.elim i 0; subst hi
          ext a b; fin_cases a <;> fin_cases b <;>
            simp [eval1QGate, evalCliffordTGate, liftSingleQubitGate, qubit1Equiv, tDagGate1Mat]
      | CNOT c t hne => exact False.elim (hne (Subsingleton.elim c t))

/-- Helper: operator norm of `ctrlGateMat ctrls tgt V₁ - ctrlGateMat ctrls tgt V₂` is at most
    `‖V₁ - V₂‖`. -/
lemma ctrlGateMat_sub_l2_opNorm_le {q : ℕ} (ctrls : List (Fin q)) (tgt : Fin q)
    (V₁ V₂ : Matrix Qubit Qubit ℂ) :
    ‖ctrlGateMat ctrls tgt V₁ - ctrlGateMat ctrls tgt V₂‖ ≤ ‖V₁ - V₂‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (ctrlGateMat ctrls tgt V₁ - ctrlGateMat ctrls tgt V₂) v‖ ≤
    ‖V₁ - V₂‖ * ‖v‖
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (ctrlGateMat ctrls tgt V₁ - ctrlGateMat ctrls tgt V₂) v‖ ^ 2 ≤
      (‖V₁ - V₂‖ * ‖v‖) ^ 2 := by
    let D := ctrlGateMat ctrls tgt V₁ - ctrlGateMat ctrls tgt V₂
    have hD_entry : ∀ x y : Fin q → Qubit,
        D x y = if (∀ j, j ≠ tgt → x j = y j) ∧ (∀ c ∈ ctrls, x c = 1) then (V₁ - V₂) (x tgt) (y tgt) else 0 := by
      intro x y
      dsimp only [D, Matrix.sub_apply, ctrlGateMat]
      split_ifs <;> simp_all
    have hD_vec : ∀ x : Fin q → Qubit,
        (Matrix.toEuclideanCLM (𝕜 := ℂ) D v).ofLp x =
          if ∀ c ∈ ctrls, x c = 1 then
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (V₁ - V₂)
              (WithLp.toLp 2 (fun b : Qubit => v.ofLp (Function.update x tgt b)))).ofLp (x tgt)
          else 0 := by
      intro x
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      by_cases hc : ∀ c ∈ ctrls, x c = 1
      · rw [ite_true_of hc]
        let f : Qubit → (Fin q → Qubit) := fun b => Function.update x tgt b
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun b _ => ?_
            have ho : ∀ j, j ≠ tgt → x j = f b j := fun j hj => by simp [f, hj]
            rw [hD_entry, ite_true_of ⟨ho, hc⟩]
            simp [f]
          · intro a _ b _ hab; simpa [f] using congrFun hab tgt
        · intro y _ hy
          have hnot : ¬ (∀ j, j ≠ tgt → x j = y j) := by
            intro ho; apply hy; rw [Finset.mem_image]
            refine ⟨y tgt, Finset.mem_univ _, funext fun j => ?_⟩
            by_cases hj : j = tgt
            · subst hj; simp [f]
            · simp [f, hj, (ho j hj).symm]
          rw [hD_entry, ite_false_of (fun h => hnot h.1), zero_mul]
      · rw [ite_false_of hc]
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [hD_entry, ite_false_of (fun h => hc h.2), zero_mul]
    -- Partition `Fin q → Qubit` by fibers over `(Fin q → Qubit)` with `tgt` zeroed out
    let proj : (Fin q → Qubit) → (Fin q → Qubit) := fun x => Function.update x tgt 0
    have hfiber : ∀ x : Fin q → Qubit,
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) D v).ofLp (Function.update x tgt 0)‖ ^ 2 +
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) D v).ofLp (Function.update x tgt 1)‖ ^ 2 ≤
        ‖V₁ - V₂‖ ^ 2 * (‖v.ofLp (Function.update x tgt 0)‖ ^ 2 + ‖v.ofLp (Function.update x tgt 1)‖ ^ 2) := by
      intro x
      let vx : EuclideanSpace ℂ Qubit := WithLp.toLp 2 (fun b : Qubit => v.ofLp (Function.update x tgt b))
      have hupd0 : ∀ b : Qubit, Function.update (Function.update x tgt 0) tgt b = Function.update x tgt b :=
        fun b => funext fun j => by by_cases hj : j = tgt <;> simp [hj]
      have hupd1 : ∀ b : Qubit, Function.update (Function.update x tgt 1) tgt b = Function.update x tgt b :=
        fun b => funext fun j => by by_cases hj : j = tgt <;> simp [hj]
      have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (V₁ - V₂) vx‖ ≤ ‖V₁ - V₂‖ * ‖vx‖ := by
        rw [Matrix.l2_opNorm_def]; exact ContinuousLinearMap.le_opNorm _ vx
      have hsq_vx : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (V₁ - V₂) vx).ofLp 0‖ ^ 2 +
          ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (V₁ - V₂) vx).ofLp 1‖ ^ 2 ≤
          ‖V₁ - V₂‖ ^ 2 * (‖v.ofLp (Function.update x tgt 0)‖ ^ 2 + ‖v.ofLp (Function.update x tgt 1)‖ ^ 2) := by
        have hsq' := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two] at hsq'
        simpa only [vx] using hsq'
      by_cases h0 : ∀ c ∈ ctrls, Function.update x tgt 0 c = 1
      · by_cases h1 : ∀ c ∈ ctrls, Function.update x tgt 1 c = 1
        · rw [hD_vec, ite_true_of h0, hD_vec, ite_true_of h1]
          simp only [Function.update_self, hupd0, hupd1]
          exact hsq_vx
        · rw [hD_vec, ite_true_of h0, hD_vec, ite_false_of h1,
            norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
          simp only [Function.update_self, hupd0]
          have hnn : 0 ≤ ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (V₁ - V₂) vx).ofLp 1‖ ^ 2 := sq_nonneg _
          dsimp only [vx] at hsq_vx hnn
          linarith only [hsq_vx, hnn]
      · by_cases h1 : ∀ c ∈ ctrls, Function.update x tgt 1 c = 1
        · rw [hD_vec, ite_false_of h0, hD_vec, ite_true_of h1,
            norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
          simp only [Function.update_self, hupd1]
          have hnn : 0 ≤ ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (V₁ - V₂) vx).ofLp 0‖ ^ 2 := sq_nonneg _
          dsimp only [vx] at hsq_vx hnn
          linarith only [hsq_vx, hnn]
        · rw [hD_vec, ite_false_of h0, hD_vec, ite_false_of h1,
            norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
          positivity
    -- Sum `hfiber x` over all `x : Fin q → Qubit` (double-counts every vector exactly twice!)
    have hdbl : ∀ f : (Fin q → Qubit) → ℝ,
        ∑ x : Fin q → Qubit, (f (Function.update x tgt 0) + f (Function.update x tgt 1)) =
          2 * ∑ x : Fin q → Qubit, f x := by
      intro f
      have hsplit : ∀ b : Qubit, ∑ x : Fin q → Qubit, f (Function.update x tgt b) =
          2 * ∑ x ∈ Finset.univ.filter (fun z : Fin q → Qubit => z tgt = b), f x := by
        intro b
        have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin q → Qubit)))
          (t := Finset.univ.filter (fun z : Fin q → Qubit => z tgt = b))
          (g := fun x => Function.update x tgt b)
          (fun x _ => by simp) (f := fun x => f (Function.update x tgt b))
        rw [← hfib]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hzb : z tgt = b := (Finset.mem_filter.mp hz).2
        have hcard2 : (Finset.univ.filter (fun x : Fin q → Qubit => Function.update x tgt b = z)).card = 2 := by
          have heq : Finset.univ.filter (fun x : Fin q → Qubit => Function.update x tgt b = z) =
              {Function.update z tgt 0, Function.update z tgt 1} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · intro hx
              rcases qubit_cases (x tgt) with h0 | h1
              · left; funext j; by_cases hj : j = tgt
                · subst hj; simp [h0]
                · have := congrFun hx j; simpa [hj] using this
              · right; funext j; by_cases hj : j = tgt
                · subst hj; simp [h1]
                · have := congrFun hx j; simpa [hj] using this
            · rintro (rfl | rfl) <;>
              · funext j; by_cases hj : j = tgt
                · subst hj; simp [hzb]
                · simp [hj]
          rw [heq, Finset.card_pair]
          intro h; have := congrFun h tgt; simp at this
        have hconst : ∑ x ∈ Finset.univ.filter (fun x : Fin q → Qubit => Function.update x tgt b = z),
            f (Function.update x tgt b) =
            ∑ _x ∈ Finset.univ.filter (fun x : Fin q → Qubit => Function.update x tgt b = z), f z :=
          Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
        rw [hconst, Finset.sum_const, hcard2, nsmul_eq_mul]; push_cast; ring
      rw [Finset.sum_add_distrib, hsplit 0, hsplit 1, ← mul_add]
      congr 1
      have hdisj : Disjoint (Finset.univ.filter (fun z : Fin q → Qubit => z tgt = 0))
          (Finset.univ.filter (fun z : Fin q → Qubit => z tgt = 1)) := by
        rw [Finset.disjoint_filter]; intro z _ h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
      rw [← Finset.sum_union hdisj]
      congr 1; ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases qubit_cases (z tgt) with h | h <;> simp [h]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q → Qubit))) fun x _ => hfiber x
    rw [← Finset.mul_sum,
      hdbl (fun z => ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) D v).ofLp z‖ ^ 2),
      hdbl (fun z => ‖v.ofLp z‖ ^ 2)] at hsum
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    linarith only [hsum]
  nlinarith only [hsq, norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (ctrlGateMat ctrls tgt V₁ - ctrlGateMat ctrls tgt V₂) v),
    mul_nonneg (norm_nonneg (V₁ - V₂)) (norm_nonneg v)]

/-- Exact Barenco 4.3 `C^1(V)` word matrix equality for arbitrary `A, B', C ∈ U(2)` with `A * B' * C = 1`. -/
private lemma ctrl1_abc_matrix_eq {q : ℕ} {c t : Fin q} (hne : c ≠ t)
    {A B' C : Matrix Qubit Qubit ℂ} (hA : A ∈ Matrix.unitaryGroup Qubit ℂ)
    (hB' : B' ∈ Matrix.unitaryGroup Qubit ℂ) (hC : C ∈ Matrix.unitaryGroup Qubit ℂ)
    (hABC : A * B' * C = 1) (φ : ℝ) :
    evalElemWord [.single c (phase1Mat φ) (phase1Mat_mem_unitary φ),
      .single t A hA, .cnot c t hne, .single t B' hB', .cnot c t hne, .single t C hC] =
      ctrlGateMat [c] t (Complex.exp (Complex.I * (φ : ℂ)) • (A * pauliX1Mat * B' * pauliX1Mat * C)) := by
  simp only [evalElemWord, evalElemGate, Matrix.mul_one]
  rw [show cnotQubitGate c t = ctrlGateMat [c] t pauliX1Mat from (ctrlGateMat_single_X hne).symm]
  ext x y
  have h1 : ∀ z : Fin q → Qubit,
      (liftSingleQubitGate t B' * (ctrlGateMat [c] t pauliX1Mat * liftSingleQubitGate t C)) z y =
        if ∀ j, j ≠ t → z j = y j then
          if z c = 1 then (B' * pauliX1Mat * C) (z t) (y t) else (B' * C) (z t) (y t)
        else 0 := by
    intro z
    rw [liftSingleQubitGate_mul_left, ctrlGateMat_X_mul_left, ctrlGateMat_X_mul_left]
    have hc_upd : ∀ b : Qubit, Function.update z t b c = z c := fun b => Function.update_of_ne hne _ _
    simp only [List.mem_singleton, forall_eq, hc_upd]
    by_cases hzc : z c = 1
    · simp only [hzc, ↓reduceIte, liftSingleQubitGate, Function.update_self]
      have hiff : ∀ b : Qubit, (∀ j, j ≠ t → Function.update (Function.update z t b) t (1 - b) j = y j) ↔
          (∀ j, j ≠ t → z j = y j) := fun b =>
        forall_congr' fun j => imp_congr_right fun hj => by simp [hj]
      simp only [hiff]
      by_cases ho : ∀ j, j ≠ t → z j = y j
      · rw [ite_true_of ho, ite_true_of ho, ite_true_of ho]
        simp [Matrix.mul_apply, pauliX1Mat, Fin.sum_univ_two]; ring
      · rw [ite_false_of ho, ite_false_of ho, ite_false_of ho]
        simp
    · simp only [hzc, ↓reduceIte, liftSingleQubitGate, Function.update_self]
      have hiff : ∀ b : Qubit, (∀ j, j ≠ t → Function.update z t b j = y j) ↔
          (∀ j, j ≠ t → z j = y j) := fun b =>
        forall_congr' fun j => imp_congr_right fun hj => by simp [hj]
      simp only [hiff]
      by_cases ho : ∀ j, j ≠ t → z j = y j
      · rw [ite_true_of ho, ite_true_of ho, ite_true_of ho]
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · rw [ite_false_of ho, ite_false_of ho, ite_false_of ho]
        simp
  have hphase_x : ∀ b : Qubit, phase1Mat φ (x c) b =
      if x c = b then (if x c = 1 then Complex.exp (Complex.I * (φ : ℂ)) else 1) else 0 := by
    intro b; rcases qubit_cases (x c) with h | h <;> fin_cases b <;> simp [phase1Mat, h]
  have h2 : ∀ z : Fin q → Qubit,
      (liftSingleQubitGate t A * (ctrlGateMat [c] t pauliX1Mat *
        (liftSingleQubitGate t B' * (ctrlGateMat [c] t pauliX1Mat * liftSingleQubitGate t C)))) z y =
        if ∀ j, j ≠ t → z j = y j then
          if z c = 1 then (A * pauliX1Mat * B' * pauliX1Mat * C) (z t) (y t)
          else (A * B' * C) (z t) (y t)
        else 0 := by
    intro z
    rw [liftSingleQubitGate_mul_left, ctrlGateMat_X_mul_left, ctrlGateMat_X_mul_left]
    have hc_upd : ∀ b : Qubit, Function.update z t b c = z c := fun b => Function.update_of_ne hne _ _
    simp only [List.mem_singleton, forall_eq, hc_upd]
    by_cases hzc : z c = 1
    · simp only [hzc, ↓reduceIte, h1, Function.update_self, Function.update_of_ne hne]
      have hiff : ∀ b : Qubit, (∀ j, j ≠ t → Function.update (Function.update z t b) t (1 - b) j = y j) ↔
          (∀ j, j ≠ t → z j = y j) := fun b =>
        forall_congr' fun j => imp_congr_right fun hj => by simp [hj]
      simp only [hiff]
      by_cases ho : ∀ j, j ≠ t → z j = y j
      · rw [ite_true_of ho, ite_true_of ho, ite_true_of ho]
        simp [Matrix.mul_apply, pauliX1Mat, Fin.sum_univ_two]; ring
      · rw [ite_false_of ho, ite_false_of ho, ite_false_of ho]
        simp
    · simp only [hzc, ↓reduceIte, h1, Function.update_self, Function.update_of_ne hne]
      have hiff : ∀ b : Qubit, (∀ j, j ≠ t → Function.update z t b j = y j) ↔
          (∀ j, j ≠ t → z j = y j) := fun b =>
        forall_congr' fun j => imp_congr_right fun hj => by simp [hj]
      simp only [hiff]
      by_cases ho : ∀ j, j ≠ t → z j = y j
      · rw [ite_true_of ho, ite_true_of ho, ite_true_of ho]
        simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      · rw [ite_false_of ho, ite_false_of ho, ite_false_of ho]
        simp
  have htop : (liftSingleQubitGate c (phase1Mat φ) *
      (liftSingleQubitGate t A * (ctrlGateMat [c] t pauliX1Mat *
        (liftSingleQubitGate t B' * (ctrlGateMat [c] t pauliX1Mat * liftSingleQubitGate t C))))) x y =
      ctrlGateMat [c] t (Complex.exp (Complex.I * (φ : ℂ)) • (A * pauliX1Mat * B' * pauliX1Mat * C)) x y := by
    rw [liftSingleQubitGate_mul_left, h2, h2, hphase_x 0, hphase_x 1]
    rcases qubit_cases (x c) with hx0 | hx1
    · have hupd0 : Function.update x c 0 = x := Function.update_eq_self_iff.mpr hx0.symm
      simp only [hx0, ↓reduceIte, show (0 : Qubit) ≠ 1 by decide, zero_mul, add_zero, one_mul,
        hupd0, hABC, ctrlGateMat, List.mem_singleton, forall_eq, Matrix.one_apply]
    · have hupd1 : Function.update x c 1 = x := Function.update_eq_self_iff.mpr hx1.symm
      simp only [hx1, ↓reduceIte, show (1 : Qubit) ≠ 0 by decide, zero_mul, zero_add,
        hupd1, ctrlGateMat, List.mem_singleton, forall_eq, Matrix.smul_apply, smul_eq_mul]
      by_cases ho : ∀ j, j ≠ t → x j = y j
      · rw [ite_true_of ho, ite_true_of ho]
      · rw [ite_false_of ho, ite_false_of ho, mul_zero]
  exact htop

/-- Step-counted fixed-point single-controlled `C^1(V_hat)` via `fpBarenco43C` (6 elementary gates). -/
def fpCtrl1C {q : ℕ} (B B_cut : ℕ) (c t : Fin q) (hne : c ≠ t)
    (V_hat : Matrix Qubit Qubit FPC) : SynthComp (List (FPElemGate q)) :=
  (fpBarenco43C B B_cut V_hat).bind fun res =>
  SynthComp.pure
    [.single c res.2.2.2, .single t res.1, .cnot c t hne,
     .single t res.2.1, .cnot c t hne, .single t res.2.2.1]

lemma fpCtrl1C_len_steps {q : ℕ} (B B_cut : ℕ) (c t : Fin q) (hne : c ≠ t)
    (V_hat : Matrix Qubit Qubit FPC) :
    (fpCtrl1C B B_cut c t hne V_hat).val.length = 6 ∧
    (fpCtrl1C B B_cut c t hne V_hat).steps ≤ 6000 * (B + 16) ^ 2 + 1 := by
  unfold fpCtrl1C
  simp only [SynthComp.bind_val, SynthComp.bind_steps, SynthComp.pure_val, SynthComp.pure_steps,
    add_zero, List.length_cons, List.length_nil]
  exact ⟨trivial, (fpBarenco43C_steps B B_cut V_hat).trans (Nat.le_succ _)⟩

lemma fpCtrl1C_spec {q : ℕ} {B B_cut : ℕ} {c t : Fin q} (hne : c ≠ t)
    {V_hat : Matrix Qubit Qubit FPC} {V : Matrix Qubit Qubit ℂ} {δ : ℝ}
    (hV : V ∈ Matrix.unitaryGroup Qubit ℂ) (hδ0 : 0 ≤ δ) (hBcut1 : 4 ≤ B_cut)
    (hcut_B : B_cut ≤ B)
    (hsmall : δ + (2 : ℝ) ^ (-(B : ℝ)) ≤ (2 : ℝ) ^ (-((2 * B_cut + 24 : ℕ) : ℝ)))
    (happrox : ∀ a b : Qubit, ‖decodeFiniteEntry B (V_hat a b) - V a b‖ ≤ δ) :
    ∃ w_ex : List (ElemGate q),
      List.Forall₂
        (FPElemGateApprox B ((2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
          (δ + (2 : ℝ) ^ (-(B : ℝ)))))
        (fpCtrl1C B B_cut c t hne V_hat).val w_ex ∧
      ‖evalElemWord w_ex - ctrlGateMat [c] t V‖ ≤ 16 * (2 : ℝ) ^ (-(B_cut : ℝ)) := by
  obtain ⟨A, B', C, φ, hA, hB', hC, hABC, hV_err, hAe, hBe, hCe, hPe⟩ :=
    fpBarenco43C_spec hV hδ0 hBcut1 hcut_B hsmall happrox
  refine ⟨[.single c (phase1Mat φ) (phase1Mat_mem_unitary φ),
    .single t A hA, .cnot c t hne, .single t B' hB', .cnot c t hne, .single t C hC], ?_, ?_⟩
  · unfold fpCtrl1C; simp only [SynthComp.bind_val, SynthComp.pure_val]
    exact List.Forall₂.cons (.single c _ _ _ hPe)
      (List.Forall₂.cons (.single t _ _ _ hAe)
      (List.Forall₂.cons (.cnot c t hne)
      (List.Forall₂.cons (.single t _ _ _ hBe)
      (List.Forall₂.cons (.cnot c t hne)
      (List.Forall₂.cons (.single t _ _ _ hCe) List.Forall₂.nil)))))
  · rw [ctrl1_abc_matrix_eq hne hA hB' hC hABC φ]
    exact (ctrlGateMat_sub_l2_opNorm_le [c] t _ V).trans hV_err

/-- Step-counted ancilla-free fixed-point Barenco Lemma 7.1 `C^k(V_hat)` decomposition:
    takes ONLY `(B, B_cut, ctrls, tgt, V_hat)` (zero exact matrices!). -/
def fpCtrlKC {q : ℕ} (B B_cut : ℕ) :
    List (Fin q) → Fin q → Matrix Qubit Qubit FPC → SynthComp (List (FPElemGate q))
  | [], tgt, V_hat => SynthComp.pure [.single tgt V_hat]
  | [c], tgt, V_hat =>
      if h : c ≠ tgt then fpCtrl1C B B_cut c tgt h V_hat else SynthComp.pure []
  | c :: c' :: rest', tgt, V_hat =>
      if h : c ≠ tgt then
        (fpU2SqrtC B V_hat).bind fun W_hat =>
        (fpMat2ConjTransposeC B W_hat).bind fun Wh_hat =>
        (fpCtrl1C B B_cut c tgt h W_hat).bind fun w1 =>
        (fpCtrlKC B B_cut (c' :: rest') c (fpPauliXMat B)).bind fun w2 =>
        (fpCtrl1C B B_cut c tgt h Wh_hat).bind fun w3 =>
        (fpCtrlKC B B_cut (c' :: rest') tgt W_hat).bind fun w5 =>
        ⟨w1 ++ w2 ++ w3 ++ w2 ++ w5, w1.length + w2.length + w3.length + w2.length + w5.length + 1⟩
      else SynthComp.pure []

lemma fpCtrlKC_len_steps {q : ℕ} (B B_cut : ℕ) (ctrls : List (Fin q)) :
    ∀ (tgt : Fin q) (V_hat : Matrix Qubit Qubit FPC),
      (if ctrls.length = 0 then (fpCtrlKC B B_cut ctrls tgt V_hat).val.length ≤ 1
       else (fpCtrlKC B B_cut ctrls tgt V_hat).val.length + 6 ≤ 6 * 3 ^ ctrls.length) ∧
      (fpCtrlKC B B_cut ctrls tgt V_hat).steps ≤ 15000 * 3 ^ ctrls.length * (B + 16) ^ 2 := by
  induction ctrls with
  | nil =>
      intro tgt V_hat
      simp only [fpCtrlKC, SynthComp.pure_val, SynthComp.pure_steps, List.length_nil, ↓reduceIte,
        List.length_singleton, le_refl, pow_zero, mul_one, true_and]
      nlinarith only
  | cons c rest ih =>
      intro tgt V_hat
      cases rest with
      | nil =>
          simp only [fpCtrlKC, List.length_singleton, Nat.one_ne_zero, ↓reduceIte, pow_one]
          split_ifs with h
          · obtain ⟨hl, hs⟩ := fpCtrl1C_len_steps B B_cut c tgt h V_hat
            have hB16 : 1 ≤ B + 16 := by omega
            have hB2 : 1 ≤ (B + 16) ^ 2 := by nlinarith only [hB16]
            refine ⟨by omega, ?_⟩; nlinarith only [hs, hB2]
          · simp only [SynthComp.pure_val, SynthComp.pure_steps, List.length_nil]
            refine ⟨by omega, Nat.zero_le _⟩
      | cons c' rest' =>
          simp only [fpCtrlKC, List.length_cons, Nat.succ_ne_zero, ↓reduceIte]
          split_ifs with h
          · simp only [SynthComp.bind_val, SynthComp.bind_steps]
            set W_hat := (fpU2SqrtC B V_hat).val
            set Wh_hat := (fpMat2ConjTransposeC B W_hat).val
            obtain ⟨hl1, hs1⟩ := fpCtrl1C_len_steps B B_cut c tgt h W_hat
            obtain ⟨hl2, hs2⟩ := ih c (fpPauliXMat B)
            obtain ⟨hl3, hs3⟩ := fpCtrl1C_len_steps B B_cut c tgt h Wh_hat
            obtain ⟨hl5, hs5⟩ := ih tgt W_hat
            have hsq := fpU2SqrtC_steps B V_hat
            have hct := fpMat2ConjTransposeC_steps B W_hat
            simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte] at hl2 hl5 hs2 hs5
            refine ⟨?_, ?_⟩
            · simp only [List.length_append, hl1, hl3, pow_succ]
              omega
            · rw [pow_succ]
              have h3p : 1 ≤ 3 ^ (rest'.length + 1) := Nat.one_le_pow _ 3 (by norm_num)
              have hB16 : 1 ≤ B + 16 := by omega
              have hB2 : 1 ≤ (B + 16) ^ 2 := by nlinarith only [hB16]
              have h16B : 16 * (B + 16) ≤ 16 * (B + 16) ^ 2 := by nlinarith only [hB16]
              have hsum3 : 15000 * 3 ^ (rest'.length + 1) * (B + 16) ^ 2 +
                  15000 * 3 ^ (rest'.length + 1) * (B + 16) ^ 2 +
                  15000 * 3 ^ (rest'.length + 1) * (B + 16) ^ 2 =
                  15000 * (3 ^ (rest'.length + 1) * 3) * (B + 16) ^ 2 := by ring
              have hcat_len :
                  (fpCtrl1C B B_cut c tgt h W_hat).val.length +
                  (fpCtrlKC B B_cut (c' :: rest') c (fpPauliXMat B)).val.length +
                  (fpCtrl1C B B_cut c tgt h Wh_hat).val.length +
                  (fpCtrlKC B B_cut (c' :: rest') c (fpPauliXMat B)).val.length +
                  (fpCtrlKC B B_cut (c' :: rest') tgt W_hat).val.length + 1 ≤
                  18 * 3 ^ (rest'.length + 1) * (B + 16) ^ 2 := by
                have h1 : (fpCtrl1C B B_cut c tgt h W_hat).val.length +
                    (fpCtrlKC B B_cut (c' :: rest') c (fpPauliXMat B)).val.length +
                    (fpCtrl1C B B_cut c tgt h Wh_hat).val.length +
                    (fpCtrlKC B B_cut (c' :: rest') c (fpPauliXMat B)).val.length +
                    (fpCtrlKC B B_cut (c' :: rest') tgt W_hat).val.length + 1 ≤
                    18 * 3 ^ (rest'.length + 1) := by omega
                have h2 : 18 * 3 ^ (rest'.length + 1) ≤ 18 * 3 ^ (rest'.length + 1) * (B + 16) ^ 2 :=
                  Nat.le_mul_of_pos_right _ hB2
                omega
              have hrem : 2500 * (B + 16) ^ 2 + 16 * (B + 16) ^ 2 +
                  (6000 * (B + 16) ^ 2 + 1) + (6000 * (B + 16) ^ 2 + 1) +
                  18 * 3 ^ (rest'.length + 1) * (B + 16) ^ 2 ≤
                  15000 * 3 ^ (rest'.length + 1) * (B + 16) ^ 2 := by
                have h1 : 2500 * (B + 16) ^ 2 + 16 * (B + 16) ^ 2 +
                    (6000 * (B + 16) ^ 2 + 1) + (6000 * (B + 16) ^ 2 + 1) ≤
                    14982 * (B + 16) ^ 2 := by nlinarith only [hB2]
                have h2 : 14982 * (B + 16) ^ 2 ≤ 14982 * 3 ^ (rest'.length + 1) * (B + 16) ^ 2 := by
                  nlinarith only [h3p, hB2]
                have h3 : 14982 * 3 ^ (rest'.length + 1) * (B + 16) ^ 2 +
                    18 * 3 ^ (rest'.length + 1) * (B + 16) ^ 2 =
                    15000 * 3 ^ (rest'.length + 1) * (B + 16) ^ 2 := by ring
                omega
              linarith only [hs1, hs2, hs3, hs5, hsq, hct, h16B, hsum3, hcat_len, hrem]
          · simp only [SynthComp.pure_val, SynthComp.pure_steps, List.length_nil]
            refine ⟨?_, Nat.zero_le _⟩
            have h3p : 1 ≤ 3 ^ (rest'.length + 2) := Nat.one_le_pow _ 3 (by norm_num)
            nlinarith only [h3p]

/-- Exact Barenco Lemma 7.1 matrix identity (publicly exposed here for `fpCtrlKC_spec`). -/
private lemma barenco71_ctrl_eq {q : ℕ} (c : Fin q) (rest : List (Fin q)) (tgt : Fin q)
    (hc_rest : c ∉ rest) (ht_c : tgt ≠ c) (ht_rest : tgt ∉ rest)
    {W V : Matrix Qubit Qubit ℂ} (hWu : W ∈ Matrix.unitaryGroup Qubit ℂ) (hWsq : W * W = V) :
    ctrlGateMat [c] tgt W * ctrlGateMat rest c pauliX1Mat *
      ctrlGateMat [c] tgt Wᴴ * ctrlGateMat rest c pauliX1Mat * ctrlGateMat rest tgt W =
      ctrlGateMat (c :: rest) tgt V := by
  have hWhW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hWu
  have hWhW' : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hWu
  have hiff_upd : ∀ (x y : Fin q → Qubit) (b : Qubit),
      (∀ j, j ≠ tgt → Function.update x tgt b j = y j) ↔ (∀ j, j ≠ tgt → x j = y j) :=
    fun x y b => forall_congr' fun j => imp_congr_right fun hj => by simp [hj]
  have hrest_upd : ∀ (x : Fin q → Qubit) (b : Qubit),
      (∀ u ∈ rest, Function.update x tgt b u = 1) ↔ (∀ u ∈ rest, x u = 1) :=
    fun x b => forall₂_congr fun u hu => by
      rw [Function.update_of_ne (fun (h : u = tgt) => ht_rest (h ▸ hu))]
  have hstep : ∀ (x y : Fin q → Qubit),
      (ctrlGateMat rest c pauliX1Mat * (ctrlGateMat [c] tgt Wᴴ *
        (ctrlGateMat rest c pauliX1Mat * ctrlGateMat rest tgt W))) x y =
      if ∀ j, j ≠ tgt → x j = y j then
        if ∀ u ∈ rest, x u = 1 then
          if x c = 1 then W (x tgt) (y tgt) else if x tgt = y tgt then 1 else 0
        else
          if x c = 1 then Wᴴ (x tgt) (y tgt) else if x tgt = y tgt then 1 else 0
      else 0 := by
    intro x y
    rw [ctrlGateMat_X_mul_left]
    by_cases hr : ∀ u ∈ rest, x u = 1
    · rw [ite_true_of hr]
      have hflip : ∀ u ∈ rest, Function.update x c (1 - x c) u = 1 := fun u hu => by
        rw [Function.update_of_ne (fun (h : u = c) => hc_rest (h ▸ hu))]; exact hr u hu
      rw [ctrlGateMat_mul_left]
      have hxc_c : Function.update x c (1 - x c) c = 1 - x c := Function.update_self _ _ _
      simp only [List.mem_singleton, forall_eq, hxc_c]
      by_cases hxc : x c = 1
      · have h0 : (1 : Qubit) - 1 ≠ 1 := by decide
        have hflip1 : ∀ u ∈ rest, Function.update x c (1 - 1) u = 1 := by simpa [hxc] using hflip
        simp only [hxc, h0, ↓reduceIte]
        rw [ctrlGateMat_X_mul_left, ite_true_of hflip1]
        simp only [Function.update_idem, Function.update_self]
        have hback : (1 : Qubit) - (1 - 1) = x c := by rw [hxc]; decide
        rw [hback, Function.update_eq_self]
        simp only [ctrlGateMat]
        split_ifs <;> simp_all
      · have hx0 : x c = 0 := by rcases qubit_cases (x c) with h | h <;> simp_all
        have h10 : (1 : Qubit) - 0 = 1 := rfl
        simp only [hx0, h10, ↓reduceIte]
        have hev : ∀ b : Qubit,
            (ctrlGateMat rest c pauliX1Mat * ctrlGateMat rest tgt W)
              (Function.update (Function.update x c 1) tgt b) y =
            ctrlGateMat rest tgt W (Function.update x tgt b) y := fun b => by
          rw [ctrlGateMat_X_mul_left]
          have hr1 : ∀ u ∈ rest, Function.update (Function.update x c 1) tgt b u = 1 := fun u hu => by
            rw [Function.update_of_ne (fun (h : u = tgt) => ht_rest (h ▸ hu)),
                Function.update_of_ne (fun (h : u = c) => hc_rest (h ▸ hu))]; exact hr u hu
          rw [ite_true_of hr1]
          have hcomm : Function.update (Function.update (Function.update x c 1) tgt b) c
              (1 - Function.update (Function.update x c 1) tgt b c) = Function.update x tgt b := by
            funext j
            by_cases hjc : j = c
            · subst hjc; simp only [Function.update_self, Function.update_of_ne ht_c.symm, hx0]; decide
            · by_cases hjt : j = tgt
              · subst hjt; simp [ht_c]
              · simp [hjc, hjt]
          rw [hcomm]
        rw [hev 0, hev 1, Function.update_of_ne ht_c]
        simp only [ctrlGateMat, hiff_upd, hrest_upd, Function.update_self]
        rw [ite_true_of hr, ite_true_of hr, ite_true_of hr]
        by_cases ho : ∀ j, j ≠ tgt → x j = y j
        · rw [ite_true_of ho, ite_true_of ho, ite_true_of ho]
          have hprod : Wᴴ (x tgt) 0 * W 0 (y tgt) + Wᴴ (x tgt) 1 * W 1 (y tgt) =
              (Wᴴ * W) (x tgt) (y tgt) := by
            simp [Matrix.mul_apply, Fin.sum_univ_two]
          rw [hprod, hWhW', Matrix.one_apply]
          simp
        · rw [ite_false_of ho, ite_false_of ho, ite_false_of ho]
          simp
    · rw [ite_false_of hr]
      rw [ctrlGateMat_mul_left]
      simp only [List.mem_singleton, forall_eq]
      by_cases hxc : x c = 1
      · simp only [hxc, ↓reduceIte]
        have hev : ∀ b : Qubit,
            (ctrlGateMat rest c pauliX1Mat * ctrlGateMat rest tgt W) (Function.update x tgt b) y =
            if ∀ j, j ≠ tgt → x j = y j then if b = y tgt then 1 else 0 else 0 := fun b => by
          rw [ctrlGateMat_X_mul_left]
          have hnr : ¬ ∀ u ∈ rest, Function.update x tgt b u = 1 := by rwa [hrest_upd]
          rw [ite_false_of hnr]
          simp only [ctrlGateMat, hiff_upd, Function.update_self]
          rw [ite_false_of hnr]
        rw [hev 0, hev 1]
        by_cases ho : ∀ j, j ≠ tgt → x j = y j
        · rw [ite_true_of ho, ite_true_of ho, ite_true_of ho, ite_false_of hr]
          rcases qubit_cases (y tgt) with hy | hy <;> simp [hy]
        · rw [ite_false_of ho, ite_false_of ho, ite_false_of ho]
          simp
      · simp only [hxc, ↓reduceIte]
        rw [ctrlGateMat_X_mul_left, ite_false_of hr]
        simp only [ctrlGateMat, ite_false_of hr]
  ext x y
  have hassoc :
      (ctrlGateMat [c] tgt W * ctrlGateMat rest c pauliX1Mat *
        ctrlGateMat [c] tgt Wᴴ * ctrlGateMat rest c pauliX1Mat * ctrlGateMat rest tgt W) x y =
      (ctrlGateMat [c] tgt W *
        (ctrlGateMat rest c pauliX1Mat * (ctrlGateMat [c] tgt Wᴴ *
          (ctrlGateMat rest c pauliX1Mat * ctrlGateMat rest tgt W)))) x y := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, ctrlGateMat_mul_left]
  simp only [List.mem_singleton, forall_eq]
  by_cases hxc : x c = 1
  · simp only [hxc, ↓reduceIte, hstep, hiff_upd, hrest_upd, Function.update_of_ne ht_c.symm,
      Function.update_self]
    simp only [ctrlGateMat, List.mem_cons, forall_eq_or_imp, hxc, true_and]
    by_cases ho : ∀ j, j ≠ tgt → x j = y j
    · rw [ite_true_of ho, ite_true_of ho, ite_true_of ho]
      by_cases hr : ∀ u ∈ rest, x u = 1
      · rw [ite_true_of hr, ite_true_of hr, ite_true_of hr]
        rw [← hWsq]; simp [Matrix.mul_apply, Fin.sum_univ_two]
      · rw [ite_false_of hr, ite_false_of hr, ite_false_of hr]
        have hprod : W (x tgt) 0 * Wᴴ 0 (y tgt) + W (x tgt) 1 * Wᴴ 1 (y tgt) =
            (W * Wᴴ) (x tgt) (y tgt) := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [hprod, hWhW, Matrix.one_apply]
    · rw [ite_false_of ho, ite_false_of ho, ite_false_of ho]
      simp
  · simp only [hxc, ↓reduceIte, hstep]
    simp only [ctrlGateMat, List.mem_cons, forall_eq_or_imp, hxc, false_and, ↓reduceIte]
    by_cases ho : ∀ j, j ≠ tgt → x j = y j
    · rw [ite_true_of ho, ite_true_of ho]
      by_cases hr : ∀ u ∈ rest, x u = 1 <;> simp [hr]
    · rw [ite_false_of ho, ite_false_of ho]

lemma ctrlGateMat_mem_unitary {q : ℕ} (ctrls : List (Fin q)) (tgt : Fin q)
    (htgt : tgt ∉ ctrls) {V : Matrix Qubit Qubit ℂ} (hV : V ∈ Matrix.unitaryGroup Qubit ℂ) :
    ctrlGateMat ctrls tgt V ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ := by
  have hVV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hct : (ctrlGateMat ctrls tgt V)ᴴ = ctrlGateMat ctrls tgt Vᴴ := by
    ext x y
    simp only [Matrix.conjTranspose_apply, ctrlGateMat]
    by_cases ho : ∀ j, j ≠ tgt → x j = y j
    · have ho' : ∀ j, j ≠ tgt → y j = x j := fun j hj => (ho j hj).symm
      have hiff : (∀ c ∈ ctrls, y c = 1) ↔ (∀ c ∈ ctrls, x c = 1) :=
        forall₂_congr fun c hc => by rw [ho c (fun (h : c = tgt) => htgt (h ▸ hc))]
      rw [ite_true_of ho', ite_true_of ho]
      by_cases hc : ∀ c ∈ ctrls, x c = 1
      · have hcy : ∀ c ∈ ctrls, y c = 1 := hiff.mpr hc
        rw [ite_true_of hcy, ite_true_of hc]
      · have hncy : ¬ ∀ c ∈ ctrls, y c = 1 := fun hy => hc (hiff.mp hy)
        rw [ite_false_of hncy, ite_false_of hc]
        by_cases hxy : x tgt = y tgt
        · simp [hxy]
        · have hyx : y tgt ≠ x tgt := fun h => hxy h.symm
          simp [hxy, hyx]
    · have ho' : ¬ ∀ j, j ≠ tgt → y j = x j := fun h => ho fun j hj => (h j hj).symm
      rw [ite_false_of ho', ite_false_of ho, star_zero]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hct]
  ext x y
  rw [ctrlGateMat_mul_left]
  simp only [ctrlGateMat, Matrix.one_apply]
  have hiff_upd : ∀ b : Qubit,
      (∀ j, j ≠ tgt → Function.update x tgt b j = y j) ↔ (∀ j, j ≠ tgt → x j = y j) :=
    fun b => forall_congr' fun j => imp_congr_right fun hj => by simp [hj]
  have hc_upd : ∀ b : Qubit, (∀ c ∈ ctrls, Function.update x tgt b c = 1) ↔ (∀ c ∈ ctrls, x c = 1) :=
    fun b => forall₂_congr fun c hc => by rw [Function.update_of_ne (fun (h : c = tgt) => htgt (h ▸ hc))]
  by_cases hc : ∀ c ∈ ctrls, x c = 1
  · simp only [hiff_upd, hc_upd, Function.update_self]
    rw [ite_true_of hc, ite_true_of hc, ite_true_of hc]
    by_cases ho : ∀ j, j ≠ tgt → x j = y j
    · rw [ite_true_of ho, ite_true_of ho]
      have hprod : V (x tgt) 0 * Vᴴ 0 (y tgt) + V (x tgt) 1 * Vᴴ 1 (y tgt) =
          (V * Vᴴ) (x tgt) (y tgt) := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hprod, hVV, Matrix.one_apply]
      have hxy : x tgt = y tgt ↔ x = y := ⟨fun h => funext fun j => if hj : j = tgt then hj ▸ h else ho j hj,
        fun h => congrFun h tgt⟩
      simp [hxy]
    · have hxy : x ≠ y := fun h => ho fun j _ => congrFun h j
      rw [ite_false_of ho, ite_false_of ho, ite_false_of hxy]
      simp
  · rw [ite_false_of hc, ite_false_of hc]
    by_cases ho : ∀ j, j ≠ tgt → x j = y j
    · rw [ite_true_of ho]
      have hxy : x tgt = y tgt ↔ x = y := ⟨fun h => funext fun j => if hj : j = tgt then hj ▸ h else ho j hj,
        fun h => congrFun h tgt⟩
      simp [hxy]
    · have hxy : x ≠ y := fun h => ho fun j _ => congrFun h j
      rw [ite_false_of ho, ite_false_of hxy]

/-- Accuracy of fixed-point Barenco Lemma 7.1 `fpCtrlKC`:
    for ANY exact `V ∈ U(2)` within entrywise `δ` of `V_hat`, with `4 ≤ B_cut ≤ B` and
    `2 ^ (20 * ctrls.length) * (δ + 2^{-B}) ≤ 2 ^ (-(2 * B_cut + 24))`, there exists an exact
    elementary word `w_ex` matching `(fpCtrlKC B B_cut ctrls tgt V_hat).val` gate-for-gate to
    entrywise error `≤ 2^24 * 2^{2*B_cut} * 2^{20 * ctrls.length} * (δ + 2^{-B})` and matrix
    error `‖evalElemWord w_ex - ctrlGateMat ctrls tgt V‖ ≤ 16 * (3 ^ ctrls.length - 1) * 2^{-B_cut}`. -/
lemma fpCtrlKC_spec {q : ℕ} {B B_cut : ℕ} (ctrls : List (Fin q)) :
    ctrls.Nodup → ∀ (tgt : Fin q), tgt ∉ ctrls →
      ∀ {V_hat : Matrix Qubit Qubit FPC} {V : Matrix Qubit Qubit ℂ} {δ : ℝ},
      V ∈ Matrix.unitaryGroup Qubit ℂ →
      0 ≤ δ →
      4 ≤ B_cut →
      B_cut ≤ B →
      (2 : ℝ) ^ ((22 * ctrls.length : ℕ) : ℝ) * (δ + (2 : ℝ) ^ (-(B : ℝ))) ≤
        (2 : ℝ) ^ (-((2 * B_cut + 24 : ℕ) : ℝ)) →
      (∀ a b : Qubit, ‖decodeFiniteEntry B (V_hat a b) - V a b‖ ≤ δ) →
      ∃ w_ex : List (ElemGate q),
        List.Forall₂
          (FPElemGateApprox B ((2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
            (2 : ℝ) ^ ((22 * ctrls.length : ℕ) : ℝ) * (δ + (2 : ℝ) ^ (-(B : ℝ)))))
          (fpCtrlKC B B_cut ctrls tgt V_hat).val w_ex ∧
        ‖evalElemWord w_ex - ctrlGateMat ctrls tgt V‖ ≤
          16 * ((3 : ℝ) ^ ctrls.length - 1) * (2 : ℝ) ^ (-(B_cut : ℝ)) := by
  induction ctrls with
  | nil =>
      intro _ tgt _ V_hat V δ hV hδ0 _ _ _ happrox
      refine ⟨[.single tgt V hV], ?_, ?_⟩
      · simp only [fpCtrlKC, SynthComp.pure_val]
        refine List.Forall₂.cons (.single tgt V_hat V hV fun a b => ?_) List.Forall₂.nil
        refine (happrox a b).trans ?_
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) := by
          have ha : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) :=
            Real.one_le_rpow (by norm_num) (by positivity)
          nlinarith only [ha]
        have hε0 : 0 ≤ (2 : ℝ) ^ (-(B : ℝ)) := (two_rpow_neg_pos B).le
        simp only [List.length_nil, mul_zero, Nat.cast_zero, Real.rpow_zero, mul_one]
        nlinarith only [h1, hδ0, hε0]
      · simp only [evalElemWord, evalElemGate, Matrix.mul_one, ctrlGateMat_nil, sub_self, norm_zero,
          List.length_nil, pow_zero, sub_self, mul_zero, zero_mul, le_refl]
  | cons c rest ih =>
      intro hnd tgt htgt V_hat V δ hV hδ0 hBcut1 hcut_B hsmall happrox
      rcases List.nodup_cons.mp hnd with ⟨hc_rest, hnd_rest⟩
      have hne : c ≠ tgt := fun h => htgt (by simp [h])
      have ht_rest : tgt ∉ rest := fun h => htgt (List.mem_cons_of_mem c h)
      cases rest with
      | nil =>
          have hval : (fpCtrlKC B B_cut [c] tgt V_hat).val = (fpCtrl1C B B_cut c tgt hne V_hat).val := by
            dsimp only [fpCtrlKC]; rw [dite_true_of hne]
          rw [hval]
          have hsmall1 : δ + (2 : ℝ) ^ (-(B : ℝ)) ≤ (2 : ℝ) ^ (-((2 * B_cut + 24 : ℕ) : ℝ)) := by
            have h20 : (1 : ℝ) ≤ (2 : ℝ) ^ ((22 * [c].length : ℕ) : ℝ) :=
              Real.one_le_rpow (by norm_num) (by positivity)
            have hnn : 0 ≤ δ + (2 : ℝ) ^ (-(B : ℝ)) := by linarith only [hδ0, two_rpow_neg_pos B]
            nlinarith only [hsmall, h20, hnn]
          obtain ⟨w_ex, hfa, herr⟩ := fpCtrl1C_spec hne hV hδ0 hBcut1 hcut_B hsmall1 happrox
          have hmono_c : (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
                (δ + (2 : ℝ) ^ (-(B : ℝ))) ≤
              (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
                (2 : ℝ) ^ ((22 * [c].length : ℕ) : ℝ) * (δ + (2 : ℝ) ^ (-(B : ℝ))) := by
            have h20 : (1 : ℝ) ≤ (2 : ℝ) ^ ((22 * [c].length : ℕ) : ℝ) :=
              Real.one_le_rpow (by norm_num) (by positivity)
            have hnn : 0 ≤ (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
                (δ + (2 : ℝ) ^ (-(B : ℝ))) := by
              have : 0 ≤ δ + (2 : ℝ) ^ (-(B : ℝ)) := by linarith only [hδ0, two_rpow_neg_pos B]
              positivity
            have hrew : (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
                  (2 : ℝ) ^ ((22 * [c].length : ℕ) : ℝ) * (δ + (2 : ℝ) ^ (-(B : ℝ))) =
                ((2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
                  (δ + (2 : ℝ) ^ (-(B : ℝ)))) * (2 : ℝ) ^ ((22 * [c].length : ℕ) : ℝ) := by ring
            rw [hrew]; nlinarith only [h20, hnn]
          refine ⟨w_ex, hfa.imp fun _ _ h => h.mono hmono_c, ?_⟩
          refine herr.trans ?_
          simp only [List.length_singleton, pow_one]
          have hpos := two_rpow_neg_pos B_cut
          linarith only [hpos]
      | cons c' rest' =>
          set rest1 : List (Fin q) := c' :: rest'
          set k := rest1.length
          have hlen_cons : (c :: rest1).length = k + 1 := rfl
          have hpow_step : (2 : ℝ) ^ ((22 * (k + 1) : ℕ) : ℝ) =
              (2 : ℝ) ^ (22 : ℕ) * (2 : ℝ) ^ ((22 * k : ℕ) : ℝ) := by
            rw [← Real.rpow_natCast (2 : ℝ) 22, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
          have hsmall_k1 : (2 : ℝ) ^ (22 : ℕ) * (2 : ℝ) ^ ((22 * k : ℕ) : ℝ) *
              (δ + (2 : ℝ) ^ (-(B : ℝ))) ≤ (2 : ℝ) ^ (-((2 * B_cut + 24 : ℕ) : ℝ)) := by
            simpa only [hlen_cons, hpow_step] using hsmall
          have hpow20k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((22 * k : ℕ) : ℝ) :=
            Real.one_le_rpow (by norm_num) (by positivity)
          have hεB0 : 0 < (2 : ℝ) ^ (-(B : ℝ)) := two_rpow_neg_pos B
          have hsum_nn : 0 ≤ δ + (2 : ℝ) ^ (-(B : ℝ)) := by linarith only [hδ0, hεB0]
          have hsmall_sqrt : δ + (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 2 ^ 18 := by
            have h1 : (2 : ℝ) ^ (-((2 * B_cut + 24 : ℕ) : ℝ)) ≤ 1 / 2 ^ 18 := by
              rw [show (1 / 2 ^ 18 : ℝ) = (2 : ℝ) ^ (-(18 : ℝ)) by rw [Real.rpow_neg (by norm_num)]; norm_num]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
            nlinarith only [hsmall_k1, hpow20k_ge1, hsum_nn, h1]
          obtain ⟨W, hWu, hWsq, hW_err⟩ := fpU2SqrtC_spec hV hδ0 hsmall_sqrt happrox
          set W_hat := (fpU2SqrtC B V_hat).val with hW_hat_def
          set Wh_hat := (fpMat2ConjTransposeC B W_hat).val with hWh_hat_def
          set δ₁ : ℝ := (2 : ℝ) ^ (21 : ℕ) * (δ + (2 : ℝ) ^ (-(B : ℝ)))
          have hδ₁0 : 0 ≤ δ₁ := by positivity
          have hδ₁_sum : δ₁ + (2 : ℝ) ^ (-(B : ℝ)) ≤ (2 : ℝ) ^ (22 : ℕ) * (δ + (2 : ℝ) ^ (-(B : ℝ))) := by
            dsimp only [δ₁]; nlinarith only [hδ0, hεB0]
          have hWh_u : Wᴴ ∈ Matrix.unitaryGroup Qubit ℂ := by
            rw [Matrix.mem_unitaryGroup_iff']; simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hWu
          have hWh_err : ∀ a b : Qubit, ‖decodeFiniteEntry B (Wh_hat a b) - Wᴴ a b‖ ≤ δ₁ := fun a b => by
            dsimp only [Wh_hat]
            rw [fpMat2ConjTransposeC_decode, Matrix.conjTranspose_apply, ← star_sub, norm_star]
            exact hW_err b a
          have hsmall_w5 : (2 : ℝ) ^ ((22 * k : ℕ) : ℝ) * (δ₁ + (2 : ℝ) ^ (-(B : ℝ))) ≤
              (2 : ℝ) ^ (-((2 * B_cut + 24 : ℕ) : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hδ₁_sum (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((22 * k : ℕ) : ℝ))
            nlinarith only [this, hsmall_k1]
          have hsmall_w1 : δ₁ + (2 : ℝ) ^ (-(B : ℝ)) ≤ (2 : ℝ) ^ (-((2 * B_cut + 24 : ℕ) : ℝ)) := by
            have : 0 ≤ δ₁ + (2 : ℝ) ^ (-(B : ℝ)) := by linarith only [hδ₁0, hεB0]
            nlinarith only [hsmall_w5, hpow20k_ge1, this]
          have hsmall_w2 : (2 : ℝ) ^ ((22 * k : ℕ) : ℝ) * ((0 : ℝ) + (2 : ℝ) ^ (-(B : ℝ))) ≤
              (2 : ℝ) ^ (-((2 * B_cut + 24 : ℕ) : ℝ)) := by
            nlinarith only [hsmall_w5, hδ₁0, hpow20k_ge1]
          -- Call the 4 distinct sub-syntheses (`w1`, `w2` reused twice, `w3`, `w5`)
          obtain ⟨w1_ex, hfa1, herr1⟩ := fpCtrl1C_spec hne hWu hδ₁0 hBcut1 hcut_B hsmall_w1 hW_err
          obtain ⟨w2_ex, hfa2, herr2⟩ := ih hnd_rest c hc_rest (V_hat := fpPauliXMat B) pauliX1Mat_mem_unitary le_rfl hBcut1 hcut_B
            hsmall_w2 (fun a b => by rw [fpPauliXMat_decode, sub_self, norm_zero])
          obtain ⟨w3_ex, hfa3, herr3⟩ := fpCtrl1C_spec hne hWh_u hδ₁0 hBcut1 hcut_B hsmall_w1 hWh_err
          obtain ⟨w5_ex, hfa5, herr5⟩ := ih hnd_rest tgt ht_rest hWu hδ₁0 hBcut1 hcut_B hsmall_w5 hW_err
          -- Common gate error bound
          set E_tot : ℝ := (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
              (2 : ℝ) ^ ((22 * (c :: rest1).length : ℕ) : ℝ) * (δ + (2 : ℝ) ^ (-(B : ℝ)))
          have hE1 : (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
              (δ₁ + (2 : ℝ) ^ (-(B : ℝ))) ≤ E_tot := by
            dsimp only [E_tot]; rw [hlen_cons, hpow_step]
            have h1 : 0 ≤ (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) := by positivity
            have h2 := mul_le_mul_of_nonneg_left hδ₁_sum h1
            have h3 : (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
                ((2 : ℝ) ^ (22 : ℕ) * (δ + (2 : ℝ) ^ (-(B : ℝ)))) ≤
                (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
                ((2 : ℝ) ^ (22 : ℕ) * (2 : ℝ) ^ ((22 * k : ℕ) : ℝ)) * (δ + (2 : ℝ) ^ (-(B : ℝ))) := by
              have hnn : 0 ≤ (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
                  (2 : ℝ) ^ (22 : ℕ) * (δ + (2 : ℝ) ^ (-(B : ℝ))) := by positivity
              nlinarith only [hpow20k_ge1, hnn]
            linarith only [h2, h3]
          have hE5 : (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
              (2 : ℝ) ^ ((22 * k : ℕ) : ℝ) * (δ₁ + (2 : ℝ) ^ (-(B : ℝ))) ≤ E_tot := by
            dsimp only [E_tot]; rw [hlen_cons, hpow_step]
            have h1 : 0 ≤ (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
                (2 : ℝ) ^ ((22 * k : ℕ) : ℝ) := by positivity
            have h2 := mul_le_mul_of_nonneg_left hδ₁_sum h1
            linarith only [h2]
          have hE2 : (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
              (2 : ℝ) ^ ((22 * k : ℕ) : ℝ) * ((0 : ℝ) + (2 : ℝ) ^ (-(B : ℝ))) ≤ E_tot := by
            refine le_trans ?_ hE5
            have h1 : 0 ≤ (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
                (2 : ℝ) ^ ((22 * k : ℕ) : ℝ) := by positivity
            nlinarith only [h1, hδ₁0]
          refine ⟨w1_ex ++ w2_ex ++ w3_ex ++ w2_ex ++ w5_ex, ?_, ?_⟩
          · have hval : (fpCtrlKC B B_cut (c :: rest1) tgt V_hat).val =
                (fpCtrl1C B B_cut c tgt hne W_hat).val ++
                (fpCtrlKC B B_cut rest1 c (fpPauliXMat B)).val ++
                (fpCtrl1C B B_cut c tgt hne Wh_hat).val ++
                (fpCtrlKC B B_cut rest1 c (fpPauliXMat B)).val ++
                (fpCtrlKC B B_cut rest1 tgt W_hat).val := by
              dsimp only [rest1, fpCtrlKC]
              rw [dite_true_of hne]
              simp only [SynthComp.bind_val, ← hW_hat_def, ← hWh_hat_def]
            rw [hval]
            exact forall₂_append_of
              (forall₂_append_of
                (forall₂_append_of
                  (forall₂_append_of (hfa1.imp fun _ _ h => h.mono hE1)
                    (hfa2.imp fun _ _ h => h.mono hE2))
                  (hfa3.imp fun _ _ h => h.mono hE1))
                (hfa2.imp fun _ _ h => h.mono hE2))
              (hfa5.imp fun _ _ h => h.mono hE5)
          · -- 5-factor unitary telescope against `barenco71_ctrl_eq`!
            rw [← barenco71_ctrl_eq c rest1 tgt hc_rest hne.symm ht_rest hWu hWsq]
            simp only [evalElemWord_append]
            have hu1 := ctrlGateMat_mem_unitary [c] tgt (by simp [hne.symm]) hWu
            have hu2 := ctrlGateMat_mem_unitary rest1 c hc_rest pauliX1Mat_mem_unitary
            have hu3 := ctrlGateMat_mem_unitary [c] tgt (by simp [hne.symm]) hWh_u
            have hu5 := ctrlGateMat_mem_unitary rest1 tgt ht_rest hWu
            have he1 := evalElemWord_mem_unitary w1_ex
            have he2 := evalElemWord_mem_unitary w2_ex
            have he3 := evalElemWord_mem_unitary w3_ex
            have he5 := evalElemWord_mem_unitary w5_ex
            have ht12 := unitary_mul_sub_l2_opNorm_le he1 hu2
              (B₁ := ctrlGateMat [c] tgt W) (A₂ := evalElemWord w2_ex)
            have ht123 := unitary_mul_sub_l2_opNorm_le (Submonoid.mul_mem _ he1 he2) hu3
              (B₁ := ctrlGateMat [c] tgt W * ctrlGateMat rest1 c pauliX1Mat) (A₂ := evalElemWord w3_ex)
            have ht1234 := unitary_mul_sub_l2_opNorm_le
              (Submonoid.mul_mem _ (Submonoid.mul_mem _ he1 he2) he3) hu2
              (B₁ := ctrlGateMat [c] tgt W * ctrlGateMat rest1 c pauliX1Mat * ctrlGateMat [c] tgt Wᴴ)
              (A₂ := evalElemWord w2_ex)
            have ht12345 := unitary_mul_sub_l2_opNorm_le
              (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ he1 he2) he3) he2) hu5
              (B₁ := ctrlGateMat [c] tgt W * ctrlGateMat rest1 c pauliX1Mat * ctrlGateMat [c] tgt Wᴴ *
                ctrlGateMat rest1 c pauliX1Mat)
              (A₂ := evalElemWord w5_ex)
            rw [hlen_cons, pow_succ]
            linarith only [ht12, ht123, ht1234, ht12345, herr1, herr2, herr3, herr5]

/-- Computable step-counted permutation fold mapping `a ↦ allOnesExcept t 0` and
    `b ↦ allOnesExcept t 1` (assuming `a t = 0, b t = 1`), using ONLY exact `.cnot` and `.pauliX`. -/
def fpTwoLevelPermAuxC {q : ℕ} (t : Fin q) (a b : Fin q → Qubit) :
    List (Fin q) → SynthComp (List (FPElemGate q))
  | [] => SynthComp.pure []
  | j :: rest =>
      (fpTwoLevelPermAuxC t a b rest).bind fun w_r =>
      let w_c : List (FPElemGate q) :=
        if h : j ≠ t then (if a j = b j then [] else [.cnot t j h.symm]) else []
      let w_x : List (FPElemGate q) := if a j = 0 then [.pauliX j] else []
      ⟨w_x ++ w_c ++ w_r, 4⟩

private lemma fpTwoLevelPermAuxC_spec {q : ℕ} (t : Fin q) (a b : Fin q → Qubit)
    (hat : a t = 0) (hbt : b t = 1) (L : List (Fin q)) :
    L.Nodup → t ∉ L →
    ∃ (w_ex : List (ElemGate q)) (π : (Fin q → Qubit) ≃ (Fin q → Qubit)),
      (fpTwoLevelPermAuxC t a b L).val.length ≤ 2 * L.length ∧
      (fpTwoLevelPermAuxC t a b L).steps ≤ 4 * L.length ∧
      (∀ B e, List.Forall₂ (FPElemGateApprox B e) (fpTwoLevelPermAuxC t a b L).val w_ex) ∧
      evalElemWord w_ex = permMat π ∧
      evalElemWord w_ex.reverse = (permMat π)ᴴ ∧
      (∀ j, j ∉ L → π a j = a j ∧ π b j = b j) ∧
      (∀ j, j ∈ L → π a j = 1 ∧ π b j = 1) := by
  induction L with
  | nil =>
      intro _ _
      refine ⟨[], Equiv.refl _, by simp [fpTwoLevelPermAuxC], by simp [fpTwoLevelPermAuxC],
        fun _ _ => List.Forall₂.nil, by simp [evalElemWord, permMat_one],
        by simp [evalElemWord, permMat_one], fun _ _ => ⟨rfl, rfl⟩, fun _ h => by simp at h⟩
  | cons j rest ih =>
      intro hnd htL
      rcases List.nodup_cons.mp hnd with ⟨hj_rest, hnd_rest⟩
      have hjt : j ≠ t := fun h => htL (by simp [h])
      have ht_rest : t ∉ rest := fun h => htL (List.mem_cons_of_mem j h)
      obtain ⟨w_r_ex, π_r, hlen_r, hst_r, hfa_r, heval_r, hrev_r, hout_r, hin_r⟩ := ih hnd_rest ht_rest
      have hta : π_r a t = 0 := by rw [(hout_r t ht_rest).1, hat]
      have htb : π_r b t = 1 := by rw [(hout_r t ht_rest).2, hbt]
      have hja : π_r a j = a j := (hout_r j hj_rest).1
      have hjb : π_r b j = b j := (hout_r j hj_rest).2
      let w_c_ex : List (ElemGate q) := if a j = b j then [] else [.cnot t j hjt.symm]
      let π_c : (Fin q → Qubit) ≃ (Fin q → Qubit) :=
        if a j = b j then Equiv.refl _ else cnotEquiv t j hjt.symm
      let w_x_ex : List (ElemGate q) := if a j = 0 then [.single j pauliX1Mat pauliX1Mat_mem_unitary] else []
      let π_x : (Fin q → Qubit) ≃ (Fin q → Qubit) :=
        if a j = 0 then flipBitEquiv j else Equiv.refl _
      have hw_c_eval : evalElemWord w_c_ex = permMat π_c := by
        dsimp only [w_c_ex, π_c]; split_ifs
        · simp [evalElemWord, permMat_one]
        · simp only [evalElemWord, evalElemGate, Matrix.mul_one]
          exact cnotQubitGate_eq_permMat t j hjt.symm
      have hw_c_rev : evalElemWord w_c_ex.reverse = (permMat π_c)ᴴ := by
        dsimp only [w_c_ex, π_c]; split_ifs
        · simp [evalElemWord, permMat_one]
        · rw [List.reverse_singleton, permMat_conjTranspose]
          have hsymm : (cnotEquiv t j hjt.symm).symm = cnotEquiv t j hjt.symm := rfl
          rw [hsymm]; simp only [evalElemWord, evalElemGate, Matrix.mul_one]
          exact cnotQubitGate_eq_permMat t j hjt.symm
      have hw_x_eval : evalElemWord w_x_ex = permMat π_x := by
        dsimp only [w_x_ex, π_x]; split_ifs
        · simp [evalElemWord, evalElemGate, liftSingleQubitGate_X_eq_permMat]
        · simp [evalElemWord, permMat_one]
      have hw_x_rev : evalElemWord w_x_ex.reverse = (permMat π_x)ᴴ := by
        dsimp only [w_x_ex, π_x]; split_ifs
        · rw [List.reverse_singleton, permMat_conjTranspose]
          have hsymm : (flipBitEquiv j).symm = flipBitEquiv j := rfl
          rw [hsymm]; simp [evalElemWord, evalElemGate, liftSingleQubitGate_X_eq_permMat]
        · simp [evalElemWord, permMat_one]
      let π_new := (π_r.trans π_c).trans π_x
      have h_other_c : ∀ (z : Fin q → Qubit) (u : Fin q), u ≠ j → π_c z u = z u := fun z u huj => by
        dsimp only [π_c]; split_ifs
        · rfl
        · simp [cnotEquiv, huj]
      have h_other_x : ∀ (z : Fin q → Qubit) (u : Fin q), u ≠ j → π_x z u = z u := fun z u huj => by
        dsimp only [π_x]; split_ifs
        · simp [flipBitEquiv, huj]
        · rfl
      have hj_done : π_new a j = 1 ∧ π_new b j = 1 := by
        have hc_a : π_c (π_r a) j = a j := by
          dsimp only [π_c]; split_ifs
          · exact hja
          · simp [cnotEquiv, hta, hja]
        have hc_b : π_c (π_r b) j = a j := by
          dsimp only [π_c]; split_ifs with hab
          · simp only [Equiv.refl_apply]; rw [hjb, hab]
          · simp only [cnotEquiv, Equiv.coe_fn_mk, ↓reduceIte, htb, hjb]
            rcases qubit_cases (a j) with ha' | ha' <;> rcases qubit_cases (b j) with hb' | hb' <;>
              simp_all
        dsimp only [π_new, Equiv.trans_apply, π_x]; split_ifs with ha0
        · simp [flipBitEquiv, hc_a, hc_b, ha0]
        · have ha1 : a j = 1 := by rcases qubit_cases (a j) with h | h <;> simp_all
          simp [hc_a, hc_b, ha1]
      refine ⟨w_x_ex ++ w_c_ex ++ w_r_ex, π_new, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [fpTwoLevelPermAuxC]
        rw [SynthComp.bind_val, dite_true_of hjt]
        simp only [List.length_append, List.length_cons]
        split_ifs <;> simp <;> omega
      · simp only [fpTwoLevelPermAuxC, SynthComp.bind_steps, List.length_cons]
        omega
      · intro B e
        dsimp only [fpTwoLevelPermAuxC]
        rw [SynthComp.bind_val, dite_true_of hjt]
        have hfa_x : List.Forall₂ (FPElemGateApprox B e)
            (if a j = 0 then [.pauliX j] else []) w_x_ex := by
          dsimp only [w_x_ex]; split_ifs
          · exact List.Forall₂.cons (.pauliX j) List.Forall₂.nil
          · exact List.Forall₂.nil
        have hfa_c : List.Forall₂ (FPElemGateApprox B e)
            (if a j = b j then [] else [.cnot t j hjt.symm]) w_c_ex := by
          dsimp only [w_c_ex]; split_ifs
          · exact List.Forall₂.nil
          · exact List.Forall₂.cons (.cnot t j hjt.symm) List.Forall₂.nil
        exact forall₂_append_of (forall₂_append_of hfa_x hfa_c) (hfa_r B e)
      · rw [evalElemWord_append, evalElemWord_append, hw_x_eval, hw_c_eval, heval_r,
          Matrix.mul_assoc, permMat_mul, permMat_mul]
      · rw [List.reverse_append, List.reverse_append, evalElemWord_append, evalElemWord_append,
          hrev_r, hw_c_rev, hw_x_rev]
        rw [show permMat π_new = permMat π_x * (permMat π_c * permMat π_r) by
          dsimp only [π_new]; rw [permMat_mul, permMat_mul]]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      · intro u hu
        have huj : u ≠ j := fun h => hu (by simp [h])
        have hur : u ∉ rest := fun h => hu (List.mem_cons_of_mem j h)
        dsimp only [π_new, Equiv.trans_apply]
        rw [h_other_x _ u huj, h_other_c _ u huj, h_other_x _ u huj, h_other_c _ u huj]
        exact hout_r u hur
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hur
        · exact hj_done
        · have huj : u ≠ j := fun h => hj_rest (h ▸ hur)
          dsimp only [π_new, Equiv.trans_apply]
          rw [h_other_x _ u huj, h_other_c _ u huj, h_other_x _ u huj, h_other_c _ u huj]
          exact hin_r u hur

/-- Computable step-counted fixed-point 2-level unitary compilation (`a ≠ b`, `q ≥ 1`) into
    `≤ 10 * 3 ^ q` fixed-point elementary gates (zero ancillas, takes ONLY `(B, B_cut, a, b, V_hat)`). -/
def fpTwoLevelToElemC {q : ℕ} (B B_cut : ℕ) (a b : Fin q → Qubit)
    (V_hat : Matrix Qubit Qubit FPC) : SynthComp (List (FPElemGate q)) :=
  match (List.finRange q).find? (fun j => decide (a j ≠ b j)) with
  | none => SynthComp.pure []
  | some t =>
      let ctrls : List (Fin q) := (List.finRange q).filter (fun j => decide (j ≠ t))
      if a t = 0 then
        (fpTwoLevelPermAuxC t a b ctrls).bind fun w_p =>
        (fpCtrlKC B B_cut ctrls t V_hat).bind fun w_c =>
        ⟨w_p.reverse ++ w_c ++ w_p, 4 * q + 1⟩
      else
        (fpMat2ConjXC B V_hat).bind fun V_sw =>
        (fpTwoLevelPermAuxC t b a ctrls).bind fun w_p =>
        (fpCtrlKC B B_cut ctrls t V_sw).bind fun w_c =>
        ⟨w_p.reverse ++ w_c ++ w_p, 4 * q + 1⟩

lemma fpTwoLevelToElemC_len_steps {q : ℕ} (hq : 1 ≤ q) (B B_cut : ℕ)
    (a b : Fin q → Qubit) (V_hat : Matrix Qubit Qubit FPC) :
    (fpTwoLevelToElemC B B_cut a b V_hat).val.length ≤ 10 * 3 ^ q ∧
    (fpTwoLevelToElemC B B_cut a b V_hat).steps ≤ 20000 * 3 ^ q * (B + 16) ^ 2 := by
  have hq3 : ∀ n : ℕ, n ≤ 3 ^ n := fun n => by
    induction n with
    | zero => simp
    | succ m ih => have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num); rw [pow_succ]; omega
  have hq_le := hq3 q
  unfold fpTwoLevelToElemC
  cases hfind : (List.finRange q).find? (fun j => decide (a j ≠ b j)) with
  | none =>
      simp only [SynthComp.pure_val, SynthComp.pure_steps, List.length_nil]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | some t =>
      dsimp only
      set ctrls : List (Fin q) := (List.finRange q).filter (fun j => decide (j ≠ t))
      have hnd : ctrls.Nodup := (List.nodup_finRange q).filter _
      have hclen : ctrls.length ≤ q - 1 := by
        have hfs : ctrls.toFinset = Finset.univ.erase t := by ext j; simp [ctrls]
        rw [← List.toFinset_card_of_nodup hnd, hfs, Finset.card_erase_of_mem (Finset.mem_univ t),
          Finset.card_univ, Fintype.card_fin]
      have h3pow : 3 ^ ctrls.length ≤ 3 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) hclen
      have h3mul : 3 * 3 ^ (q - 1) = 3 ^ q := by
        conv_rhs => rw [show q = (q - 1) + 1 by omega, pow_succ, mul_comm]
      have hperm_bd : ∀ (x y : Fin q → Qubit),
          (fpTwoLevelPermAuxC t x y ctrls).val.length ≤ 2 * ctrls.length ∧
          (fpTwoLevelPermAuxC t x y ctrls).steps ≤ 4 * ctrls.length := by
        intro x y
        clear hfind hclen h3pow h3mul hnd
        induction ctrls with
        | nil => simp [fpTwoLevelPermAuxC]
        | cons j rest ih =>
            simp only [fpTwoLevelPermAuxC, SynthComp.bind_val, SynthComp.bind_steps,
              List.length_append, List.length_cons]
            refine ⟨?_, by omega⟩
            split_ifs <;> simp <;> omega
      split_ifs
      · simp only [SynthComp.bind_val, SynthComp.bind_steps, List.length_append, List.length_reverse]
        obtain ⟨hlp, hsp⟩ := hperm_bd a b
        obtain ⟨hlc, hsc⟩ := fpCtrlKC_len_steps B B_cut ctrls t V_hat
        have h3pos : 1 ≤ 3 ^ ctrls.length := Nat.one_le_pow _ 3 (by norm_num)
        have hlc' : (fpCtrlKC B B_cut ctrls t V_hat).val.length ≤ 6 * 3 ^ ctrls.length := by
          split_ifs at hlc <;> omega
        refine ⟨by omega, ?_⟩
        have hB16 : 1 ≤ B + 16 := by omega
        have hB2 : 1 ≤ (B + 16) ^ 2 := by nlinarith only [hB16]
        have h3q : 1 ≤ 3 ^ q := Nat.one_le_pow q 3 (by norm_num)
        have hsc' : (fpCtrlKC B B_cut ctrls t V_hat).steps ≤ 15000 * 3 ^ q * (B + 16) ^ 2 := by
          have : 3 ^ ctrls.length ≤ 3 ^ q := by omega
          nlinarith only [hsc, this, hB2]
        have hsmall : (fpTwoLevelPermAuxC t a b ctrls).steps + (4 * q + 1) ≤ 5000 * 3 ^ q * (B + 16) ^ 2 := by
          have h1 : (fpTwoLevelPermAuxC t a b ctrls).steps + (4 * q + 1) ≤ 10 * 3 ^ q := by omega
          nlinarith only [h1, hB2, h3q]
        have htot : 15000 * 3 ^ q * (B + 16) ^ 2 + 5000 * 3 ^ q * (B + 16) ^ 2 = 20000 * 3 ^ q * (B + 16) ^ 2 := by ring
        omega
      · simp only [SynthComp.bind_val, SynthComp.bind_steps, List.length_append, List.length_reverse]
        obtain ⟨hlp, hsp⟩ := hperm_bd b a
        obtain ⟨hlc, hsc⟩ := fpCtrlKC_len_steps B B_cut ctrls t (fpMat2ConjXC B V_hat).val
        have h3pos : 1 ≤ 3 ^ ctrls.length := Nat.one_le_pow _ 3 (by norm_num)
        have hlc' : (fpCtrlKC B B_cut ctrls t (fpMat2ConjXC B V_hat).val).val.length ≤
            6 * 3 ^ ctrls.length := by
          split_ifs at hlc <;> omega
        have hcx : (fpMat2ConjXC B V_hat).steps = 4 * (B + 16) := rfl
        refine ⟨by omega, ?_⟩
        have hB16 : 1 ≤ B + 16 := by omega
        have hB2 : 1 ≤ (B + 16) ^ 2 := by nlinarith only [hB16]
        have h3q : 1 ≤ 3 ^ q := Nat.one_le_pow q 3 (by norm_num)
        have h4B : 4 * (B + 16) ≤ 4 * (B + 16) ^ 2 := by nlinarith only [hB16]
        have hsc' : (fpCtrlKC B B_cut ctrls t (fpMat2ConjXC B V_hat).val).steps ≤
            15000 * 3 ^ q * (B + 16) ^ 2 := by
          have : 3 ^ ctrls.length ≤ 3 ^ q := by omega
          nlinarith only [hsc, this, hB2]
        have hsmall : (fpMat2ConjXC B V_hat).steps + (fpTwoLevelPermAuxC t b a ctrls).steps + (4 * q + 1) ≤
            5000 * 3 ^ q * (B + 16) ^ 2 := by
          have h1 : (fpTwoLevelPermAuxC t b a ctrls).steps + (4 * q + 1) ≤ 10 * 3 ^ q := by omega
          have h2 : 10 * 3 ^ q ≤ 10 * 3 ^ q * (B + 16) ^ 2 := by nlinarith only [hB2, h3q]
          have h3 : 4 * (B + 16) ^ 2 ≤ 4 * 3 ^ q * (B + 16) ^ 2 := by nlinarith only [h3q, hB2]
          nlinarith only [hcx, h4B, h1, h2, h3, h3q, hB2]
        have htot : 15000 * 3 ^ q * (B + 16) ^ 2 + 5000 * 3 ^ q * (B + 16) ^ 2 = 20000 * 3 ^ q * (B + 16) ^ 2 := by ring
        omega

/-- Accuracy of fixed-point 2-level compilation `fpTwoLevelToElemC`:
    for ANY exact `V ∈ U(2)` within entrywise `δ` of `V_hat`, with `4 ≤ B_cut ≤ B` and
    `2 ^ (20 * q) * (δ + 2^{-B}) ≤ 2 ^ (-(2 * B_cut + 24))`, there exists an exact elementary
    word `w_ex` matching `(fpTwoLevelToElemC B B_cut a b V_hat).val` gate-for-gate to
    `2^24 * 2^{2*B_cut} * 2^{20*q} * (δ + 2^{-B})` and approximating `twoLevelUnitary a b hab V`
    to L2 operator norm `≤ 16 * 3 ^ q * 2^{-B_cut}`. -/
lemma fpTwoLevelToElemC_spec {q : ℕ} (_hq : 1 ≤ q) {B B_cut : ℕ}
    {a b : Fin q → Qubit} (hab : a ≠ b)
    {V_hat : Matrix Qubit Qubit FPC} {V : Matrix Qubit Qubit ℂ} {δ : ℝ}
    (hV : V ∈ Matrix.unitaryGroup Qubit ℂ) (hδ0 : 0 ≤ δ) (hBcut1 : 4 ≤ B_cut) (hcut_B : B_cut ≤ B)
    (hsmall : (2 : ℝ) ^ ((22 * q : ℕ) : ℝ) * (δ + (2 : ℝ) ^ (-(B : ℝ))) ≤
      (2 : ℝ) ^ (-((2 * B_cut + 24 : ℕ) : ℝ)))
    (happrox : ∀ i j : Qubit, ‖decodeFiniteEntry B (V_hat i j) - V i j‖ ≤ δ) :
    ∃ w_ex : List (ElemGate q),
      List.Forall₂
        (FPElemGateApprox B ((2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
          (2 : ℝ) ^ ((22 * q : ℕ) : ℝ) * (δ + (2 : ℝ) ^ (-(B : ℝ)))))
        (fpTwoLevelToElemC B B_cut a b V_hat).val w_ex ∧
      ‖evalElemWord w_ex - twoLevelUnitary a b hab V‖ ≤
        16 * (3 : ℝ) ^ q * (2 : ℝ) ^ (-(B_cut : ℝ)) := by
  have hdiff : ∃ j ∈ List.finRange q, decide (a j ≠ b j) = true := by
    by_contra h
    push Not at h
    apply hab; funext j
    have hj := h j (List.mem_finRange j)
    simpa [decide_eq_true_iff] using hj
  obtain ⟨t, ht_find⟩ : ∃ t, (List.finRange q).find? (fun j => decide (a j ≠ b j)) = some t := by
    cases hf : (List.finRange q).find? (fun j => decide (a j ≠ b j)) with
    | none =>
        rcases hdiff with ⟨j, hj_mem, hj_p⟩
        have := List.find?_eq_none.mp hf j hj_mem
        simp [hj_p] at this
    | some t => exact ⟨t, rfl⟩
  have htab : a t ≠ b t := of_decide_eq_true (List.find?_some (p := fun j => decide (a j ≠ b j)) ht_find)
  set ctrls : List (Fin q) := (List.finRange q).filter (fun j => decide (j ≠ t))
  have hnd : ctrls.Nodup := (List.nodup_finRange q).filter _
  have ht_c : t ∉ ctrls := by simp [ctrls]
  have hmem : ∀ j : Fin q, j ∈ ctrls ↔ j ≠ t := fun j => by simp [ctrls]
  have hclen : ctrls.length ≤ q := by
    calc ctrls.length ≤ (List.finRange q).length := List.length_filter_le _ _
      _ = q := List.length_finRange
  have hpow_le : (2 : ℝ) ^ ((22 * ctrls.length : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((22 * q : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast Nat.mul_le_mul_left 22 hclen)
  have hεB0 : 0 < (2 : ℝ) ^ (-(B : ℝ)) := two_rpow_neg_pos B
  have hsmall_c : (2 : ℝ) ^ ((22 * ctrls.length : ℕ) : ℝ) * (δ + (2 : ℝ) ^ (-(B : ℝ))) ≤
      (2 : ℝ) ^ (-((2 * B_cut + 24 : ℕ) : ℝ)) :=
    (mul_le_mul_of_nonneg_right hpow_le (by linarith only [hδ0, hεB0])).trans hsmall
  have hcore : ∀ (a' b' : Fin q → Qubit) (hab' : a' ≠ b'), a' t = 0 → b' t = 1 →
      ∀ (Vh' : Matrix Qubit Qubit FPC) (V' : Matrix Qubit Qubit ℂ),
        V' ∈ Matrix.unitaryGroup Qubit ℂ →
        (∀ i j : Qubit, ‖decodeFiniteEntry B (Vh' i j) - V' i j‖ ≤ δ) →
        ∃ w_ex : List (ElemGate q),
          List.Forall₂
            (FPElemGateApprox B ((2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
              (2 : ℝ) ^ ((22 * q : ℕ) : ℝ) * (δ + (2 : ℝ) ^ (-(B : ℝ)))))
            ((fpTwoLevelPermAuxC t a' b' ctrls).val.reverse ++
              (fpCtrlKC B B_cut ctrls t Vh').val ++
              (fpTwoLevelPermAuxC t a' b' ctrls).val) w_ex ∧
          ‖evalElemWord w_ex - twoLevelUnitary a' b' hab' V'‖ ≤
            16 * (3 : ℝ) ^ q * (2 : ℝ) ^ (-(B_cut : ℝ)) := by
    intro a' b' hab' ha0 hb1 Vh' V' hV' happrox'
    obtain ⟨w_p_ex, π, _, _, hfa_p, heval_p, hrev_p, hout, hin⟩ :=
      fpTwoLevelPermAuxC_spec t a' b' ha0 hb1 ctrls hnd ht_c
    have hπa : π a' = allOnesExcept t 0 := by
      funext j; by_cases hjt : j = t
      · subst hjt; simp [allOnesExcept, (hout j ht_c).1, ha0]
      · simp [allOnesExcept, hjt, (hin j ((hmem j).mpr hjt)).1]
    have hπb : π b' = allOnesExcept t 1 := by
      funext j; by_cases hjt : j = t
      · subst hjt; simp [allOnesExcept, (hout j ht_c).2, hb1]
      · simp [allOnesExcept, hjt, (hin j ((hmem j).mpr hjt)).2]
    obtain ⟨w_c_ex, hfa_c, herr_c⟩ := fpCtrlKC_spec ctrls hnd t ht_c hV' hδ0 hBcut1 hcut_B hsmall_c happrox'
    set E_q := (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
        (2 : ℝ) ^ ((22 * q : ℕ) : ℝ) * (δ + (2 : ℝ) ^ (-(B : ℝ)))
    have hE_mono : (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
        (2 : ℝ) ^ ((22 * ctrls.length : ℕ) : ℝ) * (δ + (2 : ℝ) ^ (-(B : ℝ))) ≤ E_q := by
      dsimp only [E_q]
      have h1 : 0 ≤ (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) := by positivity
      have h2 : 0 ≤ δ + (2 : ℝ) ^ (-(B : ℝ)) := by linarith only [hδ0, hεB0]
      have := mul_le_mul_of_nonneg_left hpow_le h1
      exact mul_le_mul_of_nonneg_right this h2
    refine ⟨w_p_ex.reverse ++ w_c_ex ++ w_p_ex, ?_, ?_⟩
    · exact forall₂_append_of
        (forall₂_append_of (forall₂_reverse_of (hfa_p B E_q)) (hfa_c.imp fun _ _ h => h.mono hE_mono))
        (hfa_p B E_q)
    · rw [evalElemWord_append, evalElemWord_append, hrev_p, heval_p]
      have htl : twoLevelUnitary a' b' hab' V' =
          (permMat π)ᴴ * ctrlGateMat ctrls t V' * permMat π := by
        rw [ctrlGateMat_allOthers_eq_twoLevel t ctrls hmem V']
        have h_eq : twoLevelUnitary (allOnesExcept t 0) (allOnesExcept t 1) (allOnesExcept_ne t) V' =
            twoLevelUnitary (π a') (π b') (π.injective.ne hab') V' := by
          congr 1
          · exact hπa.symm
          · exact hπb.symm
        rw [h_eq]; exact (permMat_conj_twoLevel π a' b' hab' V').symm
      rw [htl]
      have hp_u : permMat π ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ := by
        rw [← heval_p]; exact evalElemWord_mem_unitary w_p_ex
      have hph_u : (permMat π)ᴴ ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ := by
        rw [← hrev_p]; exact evalElemWord_mem_unitary w_p_ex.reverse
      have hstep1 := unitary_mul_sub_l2_opNorm_le hph_u (ctrlGateMat_mem_unitary ctrls t ht_c hV')
        (B₁ := (permMat π)ᴴ) (A₂ := evalElemWord w_c_ex)
      rw [sub_self, norm_zero, zero_add] at hstep1
      have hstep2 := unitary_mul_sub_l2_opNorm_le
        (Submonoid.mul_mem _ hph_u (evalElemWord_mem_unitary w_c_ex)) hp_u
        (B₁ := (permMat π)ᴴ * ctrlGateMat ctrls t V') (A₂ := permMat π)
      rw [sub_self, norm_zero, add_zero] at hstep2
      have h3le : (3 : ℝ) ^ ctrls.length ≤ (3 : ℝ) ^ q :=
        pow_le_pow_right₀ (by norm_num) hclen
      have hpos := two_rpow_neg_pos B_cut
      have hbd : 16 * ((3 : ℝ) ^ ctrls.length - 1) * (2 : ℝ) ^ (-(B_cut : ℝ)) ≤
          16 * (3 : ℝ) ^ q * (2 : ℝ) ^ (-(B_cut : ℝ)) := by
        nlinarith only [h3le, hpos]
      exact (hstep2.trans hstep1).trans (herr_c.trans hbd)
  unfold fpTwoLevelToElemC
  rw [ht_find]
  dsimp only
  split_ifs with hat0
  · have hbt1 : b t = 1 := by rcases qubit_cases (b t) with h | h <;> simp_all
    simpa only [SynthComp.bind_val] using hcore a b hab hat0 hbt1 V_hat V hV happrox
  · have hat1 : a t = 1 := by rcases qubit_cases (a t) with h | h <;> simp_all
    have hbt0 : b t = 0 := by rcases qubit_cases (b t) with h | h <;> simp_all
    have hXVX : pauliX1Mat * V * pauliX1Mat ∈ Matrix.unitaryGroup Qubit ℂ :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ pauliX1Mat_mem_unitary hV) pauliX1Mat_mem_unitary
    have hsw_approx : ∀ i j : Qubit,
        ‖decodeFiniteEntry B ((fpMat2ConjXC B V_hat).val i j) - (pauliX1Mat * V * pauliX1Mat) i j‖ ≤ δ := by
      intro i j
      rw [fpMat2ConjXC_decode]
      fin_cases i <;> fin_cases j <;>
        simp [pauliX1Mat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      · exact happrox 1 1
      · exact happrox 1 0
      · exact happrox 0 1
      · exact happrox 0 0
    obtain ⟨w_ex, hfa, herr⟩ := hcore b a hab.symm hbt0 hat1 (fpMat2ConjXC B V_hat).val
      (pauliX1Mat * V * pauliX1Mat) hXVX hsw_approx
    refine ⟨w_ex, ?_, ?_⟩
    · simpa only [SynthComp.bind_val] using hfa
    · rwa [twoLevelUnitary_swap a b hab V]

/-- Step-counted list prepend `w₁ ++ w₂` charging `w₁.length + 1` elementary list-cons steps. -/
def fpPrependC {q : ℕ} (w₁ w₂ : List (CliffordTGate q)) : SynthComp (List (CliffordTGate q)) :=
  ⟨w₁ ++ w₂, w₁.length + 1⟩

/-- Exact Clifford+T word `[H, T, T, T, T, H]` implementing Pauli `X` on qubit `i` (6 gates, 0 error). -/
def fpPauliXWord {q : ℕ} (i : Fin q) : List (CliffordTGate q) :=
  [.H i, .T i, .T i, .T i, .T i, .H i]

lemma evalCliffordTWord_fpPauliXWord {q : ℕ} (i : Fin q) :
    evalCliffordTWord (fpPauliXWord i) = liftSingleQubitGate i pauliX1Mat := by
  have h1 : evalCliffordTWord (fpPauliXWord i) =
      liftSingleQubitGate i (hadamard1Mat * (tGate1Mat * (tGate1Mat * (tGate1Mat * (tGate1Mat * hadamard1Mat))))) := by
    simp only [fpPauliXWord, evalCliffordTWord, evalCliffordTGate, Matrix.mul_one,
      ← liftSingleQubitGate_mul]
  rw [h1]
  congr 1
  simpa only [Matrix.mul_assoc] using hadamard_tPow4_hadamard

/-- Step-counted fixed-point compilation of a single `FPElemGate q` into `List (CliffordTGate q)`. -/
noncomputable def fpCompileElemGateC {q : ℕ} (p_gate B : ℕ) :
    FPElemGate q → SynthComp (List (CliffordTGate q))
  | .single i V_hat => (fpSynthU2C p_gate B V_hat).bind fun w1 => fpLiftWordC i w1
  | .cnot c t hne => fpEmitGateC (.CNOT c t hne)
  | .pauliX i => fpEmitWordC (fpPauliXWord i)

/-- Step-counted fixed-point compilation of `List (FPElemGate q)` into `List (CliffordTGate q)`. -/
noncomputable def fpCompileElemWordC {q : ℕ} (p_gate B : ℕ) :
    List (FPElemGate q) → SynthComp (List (CliffordTGate q))
  | [] => SynthComp.pure []
  | g :: gs =>
      (fpCompileElemGateC p_gate B g).bind fun w_hd =>
      (fpCompileElemWordC p_gate B gs).bind fun w_tl =>
      fpPrependC w_hd w_tl

lemma fpCompileElemWordC_len_steps {q : ℕ} {p_gate : ℕ} (hp : 1 ≤ p_gate) (B : ℕ)
    (w_fp : List (FPElemGate q)) :
    (fpCompileElemWordC p_gate B w_fp).val.length ≤
      w_fp.length * (fpSU2BaseConst * p_gate ^ 4 + 6) ∧
    (fpCompileElemWordC p_gate B w_fp).steps ≤
      w_fp.length * (fpSU2StepConst * p_gate ^ 4 * (B + 16) ^ 2 +
        2 * (fpSU2BaseConst * p_gate ^ 4 + 6) + 8) ∧
    (fpCompileElemWordC p_gate B w_fp).val.length ≤ (fpCompileElemWordC p_gate B w_fp).steps := by
  induction w_fp with
  | nil => simp [fpCompileElemWordC]
  | cons g gs ih =>
      obtain ⟨ih_l, ih_s, ih_ls⟩ := ih
      simp only [fpCompileElemWordC, fpPrependC, SynthComp.bind_val, SynthComp.bind_steps,
        List.length_append, List.length_cons]
      have hgate : (fpCompileElemGateC p_gate B g).val.length ≤ fpSU2BaseConst * p_gate ^ 4 + 6 ∧
          (fpCompileElemGateC p_gate B g).steps ≤
            fpSU2StepConst * p_gate ^ 4 * (B + 16) ^ 2 + (fpSU2BaseConst * p_gate ^ 4 + 6) + 7 ∧
          (fpCompileElemGateC p_gate B g).val.length ≤ (fpCompileElemGateC p_gate B g).steps := by
        cases g with
        | single i V_hat =>
            obtain ⟨hl, hs, _⟩ := fpSynthU2C_len_steps hp B V_hat
            simp only [fpCompileElemGateC, fpLiftWordC, SynthComp.bind_val, SynthComp.bind_steps,
              liftCliffordTWord_length]
            omega
        | cnot c t hne =>
            simp only [fpCompileElemGateC, fpEmitGateC, List.length_singleton]
            refine ⟨by omega, by omega, le_refl _⟩
        | pauliX i =>
            simp only [fpCompileElemGateC, fpEmitWordC, fpPauliXWord, List.length_cons, List.length_nil]
            refine ⟨by omega, by omega, le_refl _⟩
      obtain ⟨hgl, hgs, hgls⟩ := hgate
      refine ⟨?_, ?_, ?_⟩
      · rw [Nat.add_mul, one_mul]; omega
      · rw [Nat.add_mul, one_mul]; omega
      · omega

lemma fpCompileElemWordC_spec {q : ℕ} {p_gate B : ℕ} (hp : 1 ≤ p_gate)
    (hB : 620 * p_gate + fpSU2NetBits + 64 ≤ B)
    {w_fp : List (FPElemGate q)} {w_ex : List (ElemGate q)}
    (hfa : List.Forall₂ (FPElemGateApprox B ((2 : ℝ) ^ (-((600 * p_gate + 32 : ℕ) : ℝ)))) w_fp w_ex) :
    ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (fpCompileElemWordC p_gate B w_fp).val -
        evalElemWord w_ex‖ ≤ (w_fp.length : ℝ) * (2 : ℝ) ^ (-(p_gate : ℝ)) := by
  induction hfa with
  | nil =>
      refine ⟨0, ?_⟩
      simp [fpCompileElemWordC, evalCliffordTWord, evalElemWord]
  | cons hhead htail ih =>
      rename_i gf ge w_fp_tl w_ex_tl
      obtain ⟨φ_tl, htl_err⟩ := ih
      have hhead_spec : ∃ φ_hd : ℝ,
          ‖Complex.exp (Complex.I * (φ_hd : ℂ)) •
              evalCliffordTWord (fpCompileElemGateC p_gate B gf).val -
            evalElemGate ge‖ ≤ (2 : ℝ) ^ (-(p_gate : ℝ)) := by
        cases hhead with
        | single i V_hat V hV happrox =>
            obtain ⟨φ_hd, hφ_hd⟩ := fpSynthU2C_spec hp hB hV happrox
            refine ⟨φ_hd, ?_⟩
            simp only [fpCompileElemGateC, fpLiftWordC, SynthComp.bind_val, evalElemGate]
            rw [evalCliffordTWord_lift, ← eval1QWord_eq_reindex]
            have hsmul : Complex.exp (Complex.I * (φ_hd : ℂ)) •
                  liftSingleQubitGate i (eval1QWord (fpSynthU2C p_gate B V_hat).val) =
                liftSingleQubitGate i (Complex.exp (Complex.I * (φ_hd : ℂ)) •
                  eval1QWord (fpSynthU2C p_gate B V_hat).val) := by
              ext x y; simp only [Matrix.smul_apply, liftSingleQubitGate, smul_eq_mul]
              split_ifs <;> simp
            have hsub : liftSingleQubitGate i (Complex.exp (Complex.I * (φ_hd : ℂ)) •
                  eval1QWord (fpSynthU2C p_gate B V_hat).val) - liftSingleQubitGate i V =
                liftSingleQubitGate i (Complex.exp (Complex.I * (φ_hd : ℂ)) •
                  eval1QWord (fpSynthU2C p_gate B V_hat).val - V) := by
              ext x y; simp only [Matrix.sub_apply, liftSingleQubitGate]; split_ifs <;> simp
            rw [hsmul, hsub]
            exact (liftSingleQubitGate_l2_opNorm_le i _).trans hφ_hd
        | cnot c t hne =>
            refine ⟨0, ?_⟩
            simp only [fpCompileElemGateC, fpEmitGateC, evalCliffordTWord, evalCliffordTGate,
              evalElemGate, Matrix.mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
              one_smul, sub_self, norm_zero]
            exact (two_rpow_neg_pos p_gate).le
        | pauliX i =>
            refine ⟨0, ?_⟩
            simp only [fpCompileElemGateC, fpEmitWordC, evalElemGate, Complex.ofReal_zero, mul_zero,
              Complex.exp_zero, one_smul, evalCliffordTWord_fpPauliXWord, sub_self, norm_zero]
            exact (two_rpow_neg_pos p_gate).le
      obtain ⟨φ_hd, hhd_err⟩ := hhead_spec
      refine ⟨φ_hd + φ_tl, ?_⟩
      simp only [fpCompileElemWordC, fpPrependC, SynthComp.bind_val, evalCliffordTWord_append,
        evalElemWord, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hsplit : Complex.exp (Complex.I * ((φ_hd + φ_tl : ℝ) : ℂ)) •
            (evalCliffordTWord (fpCompileElemGateC p_gate B gf).val *
              evalCliffordTWord (fpCompileElemWordC p_gate B w_fp_tl).val) =
          (Complex.exp (Complex.I * (φ_hd : ℂ)) • evalCliffordTWord (fpCompileElemGateC p_gate B gf).val) *
          (Complex.exp (Complex.I * (φ_tl : ℂ)) • evalCliffordTWord (fpCompileElemWordC p_gate B w_fp_tl).val) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hsplit]
      have hU_hd : Complex.exp (Complex.I * (φ_hd : ℂ)) •
            evalCliffordTWord (fpCompileElemGateC p_gate B gf).val ∈
          Matrix.unitaryGroup (Fin q → Qubit) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          show Complex.exp (Complex.I * (φ_hd : ℂ)) * star (Complex.exp (Complex.I * (φ_hd : ℂ))) = 1 by
            rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
              mul_comm (Complex.I : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num,
          one_smul]
        exact Matrix.mem_unitaryGroup_iff.mp (evalCliffordTWord_mem_unitary _)
      have htel := unitary_mul_sub_l2_opNorm_le hU_hd (evalElemWord_mem_unitary w_ex_tl)
        (B₁ := evalElemGate ge)
        (A₂ := Complex.exp (Complex.I * (φ_tl : ℂ)) • evalCliffordTWord (fpCompileElemWordC p_gate B w_fp_tl).val)
      linarith only [htel, hhd_err, htl_err]

end FixedPointMultiQubit

/-! ## Section 2: Fixed-Point Givens QR Elimination & Diagonal Phase Extraction -/

section FixedPointGivens

/-- Explicit computable binary equivalence `Fin (2 ^ q) ≃ (Fin q → Qubit)`. -/
def finQubitEquiv : (q : ℕ) → Fin (2 ^ q) ≃ (Fin q → Qubit)
  | 0 =>
      { toFun := fun _ => Fin.elim0
        invFun := fun _ => ⟨0, by norm_num⟩
        left_inv := fun k => Fin.ext (by omega)
        right_inv := fun f => funext fun i => Fin.elim0 i }
  | q + 1 =>
      { toFun := fun k =>
          let b : Qubit := ⟨k.val % 2, Nat.mod_lt _ (by norm_num)⟩
          let r : Fin (2 ^ q) := ⟨k.val / 2, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (pow_succ' 2 q))⟩
          Fin.cons (α := fun _ => Qubit) b (finQubitEquiv q r)
        invFun := fun f =>
          let r := (finQubitEquiv q).symm (fun i => f i.succ)
          ⟨(f 0).val + 2 * r.val, by
            have h1 := (f 0).isLt; have h2 := r.isLt
            rw [pow_succ]; omega⟩
        left_inv := fun k => by
          ext; dsimp only
          have hr : (finQubitEquiv q).symm (fun i =>
              Fin.cons (α := fun _ => Qubit) (⟨k.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Qubit)
                (finQubitEquiv q ⟨k.val / 2, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (pow_succ' 2 q))⟩) i.succ) =
              ⟨k.val / 2, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (pow_succ' 2 q))⟩ := by
            simpa only [Fin.cons_succ] using (finQubitEquiv q).symm_apply_apply _
          rw [hr]; simp only [Fin.cons_zero]; omega
        right_inv := fun f => by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.cons_zero]
            ext; dsimp only
            have h0 := (f 0).isLt; omega
          · simp only [Fin.cons_succ]
            have hdiv : ((f 0).val + 2 * ((finQubitEquiv q).symm (fun i => f i.succ)).val) / 2 =
                ((finQubitEquiv q).symm (fun i => f i.succ)).val := by
              have h0 := (f 0).isLt; omega
            have heq : (⟨((f 0).val + 2 * ((finQubitEquiv q).symm (fun i => f i.succ)).val) / 2,
                Nat.div_lt_of_lt_mul (by
                  have h1 := (f 0).isLt
                  have h2 := ((finQubitEquiv q).symm (fun i => f i.succ)).isLt
                  omega)⟩ : Fin (2 ^ q)) =
                (finQubitEquiv q).symm (fun i => f i.succ) := Fin.ext hdiv
            rw [heq, (finQubitEquiv q).apply_symm_apply] }

/-- A fixed-point 2-level unitary specification on `Fin N`. -/
structure FPTwoLevel (N : ℕ) : Type where
  a : Fin N
  b : Fin N
  hab : a ≠ b
  V_hat : Matrix Qubit Qubit FPC

/-- Entrywise approximation predicate between a fixed-point `FPTwoLevel N` and exact `TwoLevelSpec (Fin N)`. -/
def FPTwoLevelApprox (B : ℕ) (e : ℝ) {N : ℕ} (gf : FPTwoLevel N) (ge : TwoLevelSpec (Fin N)) : Prop :=
  gf.a = ge.a ∧ gf.b = ge.b ∧ ∀ i j : Qubit, ‖decodeFiniteEntry B (gf.V_hat i j) - ge.V i j‖ ≤ e

lemma FPTwoLevelApprox.mono {B : ℕ} {e₁ e₂ : ℝ} (hle : e₁ ≤ e₂)
    {N : ℕ} {gf : FPTwoLevel N} {ge : TwoLevelSpec (Fin N)}
    (h : FPTwoLevelApprox B e₁ gf ge) : FPTwoLevelApprox B e₂ gf ge :=
  ⟨h.1, h.2.1, fun i j => (h.2.2 i j).trans hle⟩

/-- Fixed-point `2 × 2` identity matrix at precision `B` (zero rounding error). -/
def fpIdMat2 (B : ℕ) : Matrix Qubit Qubit FPC :=
  !![fpcOne B, fpcZero; fpcZero, fpcOne B]

lemma fpIdMat2_decode (B : ℕ) (i j : Qubit) :
    decodeFiniteEntry B (fpIdMat2 B i j) = (1 : Matrix Qubit Qubit ℂ) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [fpIdMat2, decodeFiniteEntry_zero, decodeFiniteEntry_one]

private lemma fpcNegC_steps (B : ℕ) (z : FPC) : (fpcNegC B z).steps = 8 * (B + 16) := by
  simp only [fpcNegC, fpNegC, SynthComp.bind_steps, SynthComp.pure_steps]; ring

private lemma fpcNegC_decode (B : ℕ) (z : FPC) :
    decodeFiniteEntry B (fpcNegC B z).val = -decodeFiniteEntry B z :=
  decodeFiniteEntry_neg B z

/-- Apply a `2 × 2` fixed-point matrix `G_hat` to a pair `(a, b)` of fixed-point complex numbers. -/
def fpRowPairColC (B : ℕ) (G_hat : Matrix Qubit Qubit FPC) (a b : FPC) : SynthComp (FPC × FPC) :=
  (fpcMulC B (G_hat 0 0) a).bind fun p00 =>
  (fpcMulC B (G_hat 0 1) b).bind fun p01 =>
  (fpcAddC B p00 p01).bind fun r0 =>
  (fpcMulC B (G_hat 1 0) a).bind fun p10 =>
  (fpcMulC B (G_hat 1 1) b).bind fun p11 =>
  (fpcAddC B p10 p11).bind fun r1 =>
  SynthComp.pure (r0, r1)

lemma fpRowPairColC_steps (B : ℕ) (G_hat : Matrix Qubit Qubit FPC) (a b : FPC) :
    (fpRowPairColC B G_hat a b).steps ≤ 600 * (B + 16) ^ 2 := by
  unfold fpRowPairColC
  simp only [SynthComp.bind_steps, SynthComp.pure_steps, fpcMulC, fpcAddC, fpMulC, fpAddC, fpSubC]
  nlinarith only

/-- Step-counted left multiplication of `M_hat` by a 2-level fixed-point matrix on rows `(j, i)`. -/
def fpRowUpdateC {N : ℕ} (B : ℕ) (j i : Fin N) (G_hat : Matrix Qubit Qubit FPC)
    (M_hat : Matrix (Fin N) (Fin N) FPC) : SynthComp (Matrix (Fin N) (Fin N) FPC) :=
  let pairs : Fin N → SynthComp (FPC × FPC) := fun k => fpRowPairColC B G_hat (M_hat j k) (M_hat i k)
  ⟨Matrix.of fun r k =>
     if r = j then (pairs k).val.1
     else if r = i then (pairs k).val.2
     else M_hat r k,
   ∑ k : Fin N, (pairs k).steps⟩

lemma fpRowUpdateC_steps {N : ℕ} (B : ℕ) (j i : Fin N) (G_hat : Matrix Qubit Qubit FPC)
    (M_hat : Matrix (Fin N) (Fin N) FPC) :
    (fpRowUpdateC B j i G_hat M_hat).steps ≤ 600 * N * (B + 16) ^ 2 := by
  dsimp only [fpRowUpdateC]
  calc ∑ k : Fin N, (fpRowPairColC B G_hat (M_hat j k) (M_hat i k)).steps
      ≤ ∑ _k : Fin N, 600 * (B + 16) ^ 2 :=
        Finset.sum_le_sum fun k _ => fpRowPairColC_steps B G_hat (M_hat j k) (M_hat i k)
    _ = N * (600 * (B + 16) ^ 2) := by simp
    _ = 600 * N * (B + 16) ^ 2 := by ring

/-- Single step-counted fixed-point Givens elimination of entry `(i, j)` using rows `(j, i)`.
    Returns `(⟨j, i, hji, Gh_hat⟩, M_hat')` where `G_hat * M_hat ≈ M_hat'` and `Gh_hat = G_hatᴴ`. -/
def fpGivensStepC {N : ℕ} (B B_cut : ℕ) (j i : Fin N) (hji : j ≠ i)
    (M_hat : Matrix (Fin N) (Fin N) FPC) :
    SynthComp (FPTwoLevel N × Matrix (Fin N) (Fin N) FPC) :=
  let a_hat := M_hat j j
  let b_hat := M_hat i j
  let thresh : ℤ := if B_cut ≤ B then (2 : ℤ) ^ (B - B_cut) else 0
  (fpcNormSqC B a_hat).bind fun n2a =>
  (fpcNormSqC B b_hat).bind fun n2b =>
  (fpAddC B n2a n2b).bind fun n2 =>
  (fpSqrtC B n2).bind fun r =>
  (fpCmpLeC B r thresh).bind fun isSmall =>
  if isSmall then
    SynthComp.pure (⟨j, i, hji, fpIdMat2 B⟩, M_hat)
  else
    (fpcConjC B a_hat).bind fun ac =>
    (fpcConjC B b_hat).bind fun bc =>
    (fpcNegC B b_hat).bind fun nb =>
    (fpcDivRealC B ac r).bind fun g00 =>
    (fpcDivRealC B bc r).bind fun g01 =>
    (fpcDivRealC B nb r).bind fun g10 =>
    (fpcDivRealC B a_hat r).bind fun g11 =>
    let G_hat : Matrix Qubit Qubit FPC := !![g00, g01; g10, g11]
    (fpMat2ConjTransposeC B G_hat).bind fun Gh_hat =>
    (fpRowUpdateC B j i G_hat M_hat).bind fun M_hat' =>
    SynthComp.pure (⟨j, i, hji, Gh_hat⟩, M_hat')

lemma fpGivensStepC_steps {N : ℕ} (B B_cut : ℕ) (j i : Fin N) (hji : j ≠ i)
    (M_hat : Matrix (Fin N) (Fin N) FPC) :
    (fpGivensStepC B B_cut j i hji M_hat).steps ≤ (600 * N + 2000) * (B + 16) ^ 2 := by
  have hB16 : 1 ≤ B + 16 := by omega
  have h_ite : ∀ (p : Prop) [Decidable p] {α : Type} (c₁ c₂ : SynthComp α) (k : ℕ),
      c₁.steps ≤ k → c₂.steps ≤ k → (if p then c₁ else c₂).steps ≤ k :=
    fun p _ _ c₁ c₂ k h1 h2 => by split_ifs <;> assumption
  unfold fpGivensStepC
  simp only [SynthComp.bind_steps]
  have hpre : (fpcNormSqC B (M_hat j j)).steps +
      ((fpcNormSqC B (M_hat i j)).steps +
      ((fpAddC B (fpcNormSqC B (M_hat j j)).val (fpcNormSqC B (M_hat i j)).val).steps +
      ((fpSqrtC B (fpAddC B (fpcNormSqC B (M_hat j j)).val (fpcNormSqC B (M_hat i j)).val).val).steps +
       (fpCmpLeC B (fpSqrtC B (fpAddC B (fpcNormSqC B (M_hat j j)).val (fpcNormSqC B (M_hat i j)).val).val).val
         (if B_cut ≤ B then (2 : ℤ) ^ (B - B_cut) else 0)).steps))) ≤
      200 * (B + 16) ^ 2 := by
    simp only [fpcNormSqC, fpMulC, fpAddC, fpSqrtC, fpCmpLeC, SynthComp.bind_steps]
    nlinarith only [hB16]
  have hbr : (if (fpCmpLeC B
        (fpSqrtC B (fpAddC B (fpcNormSqC B (M_hat j j)).val (fpcNormSqC B (M_hat i j)).val).val).val
        (if B_cut ≤ B then (2 : ℤ) ^ (B - B_cut) else 0)).val = true then
      SynthComp.pure (({ a := j, b := i, hab := hji, V_hat := fpIdMat2 B } : FPTwoLevel N), M_hat)
    else
      (fpcConjC B (M_hat j j)).bind fun ac =>
      (fpcConjC B (M_hat i j)).bind fun bc =>
      (fpcNegC B (M_hat i j)).bind fun nb =>
      (fpcDivRealC B ac (fpSqrtC B (fpAddC B (fpcNormSqC B (M_hat j j)).val (fpcNormSqC B (M_hat i j)).val).val).val).bind fun g00 =>
      (fpcDivRealC B bc (fpSqrtC B (fpAddC B (fpcNormSqC B (M_hat j j)).val (fpcNormSqC B (M_hat i j)).val).val).val).bind fun g01 =>
      (fpcDivRealC B nb (fpSqrtC B (fpAddC B (fpcNormSqC B (M_hat j j)).val (fpcNormSqC B (M_hat i j)).val).val).val).bind fun g10 =>
      (fpcDivRealC B (M_hat j j) (fpSqrtC B (fpAddC B (fpcNormSqC B (M_hat j j)).val (fpcNormSqC B (M_hat i j)).val).val).val).bind fun g11 =>
      (fpMat2ConjTransposeC B !![g00, g01; g10, g11]).bind fun Gh_hat =>
      (fpRowUpdateC B j i !![g00, g01; g10, g11] M_hat).bind fun M_hat' =>
      SynthComp.pure (({ a := j, b := i, hab := hji, V_hat := Gh_hat } : FPTwoLevel N), M_hat')).steps ≤
      (600 * N + 1800) * (B + 16) ^ 2 := by
    refine h_ite _ _ _ _ (by simp) ?_
    simp only [SynthComp.bind_steps, SynthComp.pure_steps]
    set r := (fpSqrtC B (fpAddC B (fpcNormSqC B (M_hat j j)).val (fpcNormSqC B (M_hat i j)).val).val).val
    set G_hat : Matrix Qubit Qubit FPC :=
      !![(fpcDivRealC B (fpcConjC B (M_hat j j)).val r).val,
         (fpcDivRealC B (fpcConjC B (M_hat i j)).val r).val;
         (fpcDivRealC B (fpcNegC B (M_hat i j)).val r).val,
         (fpcDivRealC B (M_hat j j) r).val]
    have hupd := fpRowUpdateC_steps B j i G_hat M_hat
    have hct := fpMat2ConjTransposeC_steps B G_hat
    have hneg := fpcNegC_steps B (M_hat i j)
    simp only [fpcConjC, fpcDivRealC, fpNegC, fpDivC, SynthComp.bind_steps, SynthComp.pure_steps]
    have hmul : (600 * N + 1800) * (B + 16) ^ 2 =
        600 * N * (B + 16) ^ 2 + 1800 * (B + 16) ^ 2 := by ring
    nlinarith only [hupd, hct, hneg, hB16, hmul]
  nlinarith only [hpre, hbr]

/-- Auxiliary Euclidean norm triangle inequality on `Fin N → ℂ`. -/
private lemma sqrt_sum_norm_add_le {N : ℕ} (u v : Fin N → ℂ) :
    Real.sqrt (∑ r : Fin N, ‖u r + v r‖ ^ 2) ≤
      Real.sqrt (∑ r : Fin N, ‖u r‖ ^ 2) + Real.sqrt (∑ r : Fin N, ‖v r‖ ^ 2) := by
  have h1 : ‖WithLp.toLp 2 u + WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 u‖ + ‖WithLp.toLp 2 v‖ :=
    norm_add_le _ _
  simpa only [EuclideanSpace.norm_eq, PiLp.add_apply, WithLp.ofLp_add, WithLp.ofLp_toLp] using h1

/-- Auxiliary: multiplying a column by a `2 × 2` unitary on rows `(j, i)` preserves `‖v j‖^2 + ‖v i‖^2`. -/
private lemma unitary2_preserve_sq_sum {G : Matrix Qubit Qubit ℂ}
    (hG : G ∈ Matrix.unitaryGroup Qubit ℂ) (x y : ℂ) :
    ‖G 0 0 * x + G 0 1 * y‖ ^ 2 + ‖G 1 0 * x + G 1 1 * y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hGG : Gᴴ * G = 1 := Matrix.mem_unitaryGroup_iff'.mp hG
  have h00 := congrFun₂ hGG 0 0
  have h01 := congrFun₂ hGG 0 1
  have h10 := congrFun₂ hGG 1 0
  have h11 := congrFun₂ hGG 1 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
    Fin.isValue, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, ↓reduceIte] at h00 h01 h10 h11
  have hnormSq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = starRingEnd ℂ z * z := fun z => by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  have hcast : (((‖G 0 0 * x + G 0 1 * y‖ ^ 2 + ‖G 1 0 * x + G 1 1 * y‖ ^ 2 : ℝ) : ℂ)) =
      (((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ)) := by
    push_cast
    simp only [hnormSq, map_add, map_mul]
    have h00' : starRingEnd ℂ (G 0 0) * G 0 0 + starRingEnd ℂ (G 1 0) * G 1 0 = 1 := by simpa using h00
    have h01' : starRingEnd ℂ (G 0 0) * G 0 1 + starRingEnd ℂ (G 1 0) * G 1 1 = 0 := by simpa using h01
    have h10' : starRingEnd ℂ (G 0 1) * G 0 0 + starRingEnd ℂ (G 1 1) * G 1 0 = 0 := by simpa using h10
    have h11' : starRingEnd ℂ (G 0 1) * G 0 1 + starRingEnd ℂ (G 1 1) * G 1 1 = 1 := by simpa using h11
    linear_combination
      (starRingEnd ℂ x * x) * h00' + (starRingEnd ℂ x * y) * h01' +
      (starRingEnd ℂ y * x) * h10' + (starRingEnd ℂ y * y) * h11'
  exact Complex.ofReal_injective hcast

/-- Exact entrywise and column-L2 accuracy of a single fixed-point Givens step `fpGivensStepC`.
    CRITICAL: the exact `G ∈ U(2)` is constructed from the rounded entries `(decode a_hat, decode b_hat)`,
    so `G_hat` approximates `G` to pure `B_work`-precision (independent of `η`!) AND column-L2 error
    grows purely ADDITIVELY (`η → η + 1024 * 2^{2*B_cut} * 2^{-B}`). -/
lemma fpGivensStepC_spec {N : ℕ} {B B_cut : ℕ} {j i : Fin N} (hji : j ≠ i)
    {M_hat : Matrix (Fin N) (Fin N) FPC} {M : Matrix (Fin N) (Fin N) ℂ} {η : ℝ}
    (hM : M ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hBcut1 : 4 ≤ B_cut) (hcut_B : B_cut ≤ B)
    (hB_small : (2 : ℝ) ^ (-(B : ℝ)) ≤ (2 : ℝ) ^ (-((2 * B_cut + 16 : ℕ) : ℝ)))
    (_hη0 : 0 ≤ η) (hη_le : η ≤ 1 / 4)
    (hcol : ∀ k : Fin N, Real.sqrt (∑ r : Fin N, ‖decodeFiniteEntry B (M_hat r k) - M r k‖ ^ 2) ≤ η) :
    let res := (fpGivensStepC B B_cut j i hji M_hat).val
    ∃ (G : Matrix Qubit Qubit ℂ) (hG : G ∈ Matrix.unitaryGroup Qubit ℂ),
      let M' := twoLevelUnitary j i hji G * M
      let G_spec : TwoLevelSpec (Fin N) :=
        ⟨j, i, hji, Gᴴ, by
          rw [Matrix.mem_unitaryGroup_iff']; simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hG⟩
      FPTwoLevelApprox B (64 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ))) res.1 G_spec ∧
      M' ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
      twoLevelUnitary j i hji Gᴴ * M' = M ∧
      ‖M' i j‖ ≤ 2 * (2 : ℝ) ^ (-(B_cut : ℝ)) + η ∧
      (∀ k : Fin N, Real.sqrt (∑ r : Fin N, ‖decodeFiniteEntry B (res.2 r k) - M' r k‖ ^ 2) ≤
        η + 1024 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ))) ∧
      (∀ r k : Fin N, r ≠ j → r ≠ i → M' r k = M r k) ∧
      (∀ k : Fin N, ‖M' j k‖ ^ 2 + ‖M' i k‖ ^ 2 = ‖M j k‖ ^ 2 + ‖M i k‖ ^ 2) := by
  set εB : ℝ := (2 : ℝ) ^ (-(B : ℝ))
  set εCut : ℝ := (2 : ℝ) ^ (-(B_cut : ℝ))
  have hεB0 : 0 < εB := two_rpow_neg_pos B
  have hεCut0 : 0 < εCut := two_rpow_neg_pos B_cut
  have hεCut_le : εCut ≤ 1 / 16 := by
    dsimp only [εCut]; rw [show (1 / 16 : ℝ) = (2 : ℝ) ^ (-(4 : ℝ)) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (by omega : -(B_cut : ℤ) ≤ -4))
  have hεB_le_cut2 : εB ≤ εCut ^ 2 / 65536 := by
    have h1 : (2 : ℝ) ^ (-((2 * B_cut + 16 : ℕ) : ℝ)) = εCut ^ 2 / 65536 := by
      dsimp only [εCut]
      rw [show (65536 : ℝ) = (2 : ℝ) ^ (16 : ℝ) by norm_num, div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    exact h1 ▸ hB_small
  have hεCut_inv2 : (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) = 1 / εCut ^ 2 := by
    dsimp only [εCut]
    rw [one_div, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; push_cast; ring
  have hM_entry_le1 : ∀ r k : Fin N, ‖M r k‖ ≤ 1 := fun r k => by
    have hUU : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
    have hkk := congrArg Complex.re (congrFun₂ hUU k k)
    rw [Matrix.mul_apply, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at hkk
    have hsum : ∑ s : Fin N, ‖M s k‖ ^ 2 = 1 := by
      rw [← hkk]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hterm : ‖M r k‖ ^ 2 ≤ 1 := by
      rw [← hsum]; exact Finset.single_le_sum (fun s _ => sq_nonneg ‖M s k‖) (Finset.mem_univ r)
    nlinarith only [hterm, norm_nonneg (M r k)]
  have hentry_err : ∀ r k : Fin N, ‖decodeFiniteEntry B (M_hat r k) - M r k‖ ≤ η := fun r k => by
    have h1 := hcol k
    have hsq : ‖decodeFiniteEntry B (M_hat r k) - M r k‖ ^ 2 ≤
        ∑ s : Fin N, ‖decodeFiniteEntry B (M_hat s k) - M s k‖ ^ 2 :=
      Finset.single_le_sum (f := fun s => ‖decodeFiniteEntry B (M_hat s k) - M s k‖ ^ 2)
        (fun s _ => sq_nonneg _) (Finset.mem_univ r)
    calc ‖decodeFiniteEntry B (M_hat r k) - M r k‖
        = Real.sqrt (‖decodeFiniteEntry B (M_hat r k) - M r k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (∑ s : Fin N, ‖decodeFiniteEntry B (M_hat s k) - M s k‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ ≤ η := h1
  have hMh_le : ∀ r k : Fin N, ‖decodeFiniteEntry B (M_hat r k)‖ ≤ 5 / 4 := fun r k => by
    have h1 := norm_sub_norm_le (decodeFiniteEntry B (M_hat r k)) (M r k)
    linarith only [h1, hentry_err r k, hM_entry_le1 r k, hη_le]
  set a_hat := M_hat j j with ha_hat_def
  set b_hat := M_hat i j with hb_hat_def
  set a_d := decodeFiniteEntry B a_hat
  set b_d := decodeFiniteEntry B b_hat
  set r_ex := Real.sqrt (‖a_d‖ ^ 2 + ‖b_d‖ ^ 2)
  set thresh : ℤ := if B_cut ≤ B then (2 : ℤ) ^ (B - B_cut) else 0
  have hthresh_val : dyadic B thresh = εCut := by
    dsimp only [thresh, dyadic, εCut]
    simp only [hcut_B, ↓reduceIte]
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) (B - B_cut), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; rw [Nat.cast_sub hcut_B]; ring
  set n2a := (fpcNormSqC B a_hat).val with hn2a_def
  set n2b := (fpcNormSqC B b_hat).val with hn2b_def
  set n2 := (fpAddC B n2a n2b).val with hn2_def
  set rI := (fpSqrtC B n2).val with hrI_def
  have hn2_nn : 0 ≤ n2 := by
    have h1 : 0 ≤ n2a := by
      simp only [hn2a_def, fpcNormSqC, fpMulC_val, fpAddC_val, SynthComp.bind_val]
      have ha1 : 0 ≤ (a_hat.1 * a_hat.1) / (2 : ℤ) ^ B := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
      have ha2 : 0 ≤ (a_hat.2 * a_hat.2) / (2 : ℤ) ^ B := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
      omega
    have h2 : 0 ≤ n2b := by
      simp only [hn2b_def, fpcNormSqC, fpMulC_val, fpAddC_val, SynthComp.bind_val]
      have hb1 : 0 ≤ (b_hat.1 * b_hat.1) / (2 : ℤ) ^ B := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
      have hb2 : 0 ≤ (b_hat.2 * b_hat.2) / (2 : ℤ) ^ B := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
      omega
    simp only [hn2_def, fpAddC_val]; omega
  have hn2_err : |dyadic B n2 - (‖a_d‖ ^ 2 + ‖b_d‖ ^ 2)| ≤ 4 * εB := by
    have ha := decodeFiniteEntry_normSq_err B a_hat
    have hb := decodeFiniteEntry_normSq_err B b_hat
    have hadd : dyadic B n2 = dyadic B n2a + dyadic B n2b := by
      simp only [hn2_def, fpAddC_val, dyadic_add]
    rw [hadd]
    have htri : dyadic B n2a + dyadic B n2b - (‖a_d‖ ^ 2 + ‖b_d‖ ^ 2) =
        (dyadic B n2a - ‖a_d‖ ^ 2) + (dyadic B n2b - ‖b_d‖ ^ 2) := by ring
    rw [htri]
    exact (abs_add_le _ _).trans (by linarith only [ha, hb])
  have hrI_sqrt : |dyadic B rI - Real.sqrt (dyadic B n2)| ≤ εB := dyadic_sqrt_err B n2 hn2_nn
  by_cases hsmall_r : rI ≤ thresh
  · -- Branch 1: `rI ≤ thresh` → emit identity `1 ∈ U(2)`, leave `M_hat` untouched!
    have hval : (fpGivensStepC B B_cut j i hji M_hat).val = (⟨j, i, hji, fpIdMat2 B⟩, M_hat) := by
      unfold fpGivensStepC
      simp only [SynthComp.bind_val, fpCmpLeC_val]
      have hcond : ((fpSqrtC B (fpAddC B (fpcNormSqC B (M_hat j j)).val (fpcNormSqC B (M_hat i j)).val).val).val ≤
          if B_cut ≤ B then (2 : ℤ) ^ (B - B_cut) else 0) := hsmall_r
      simp only [decide_eq_true hcond, ↓reduceIte, SynthComp.pure_val]
    refine ⟨1, Submonoid.one_mem _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hval]
      refine ⟨rfl, rfl, fun a b => ?_⟩
      simp only [fpIdMat2_decode, Matrix.conjTranspose_one, sub_self, norm_zero]
      positivity
    · simpa [twoLevelUnitary_one] using hM
    · simp [twoLevelUnitary_one]
    · simp only [twoLevelUnitary_one, one_mul]
      have hrI_le : dyadic B rI ≤ εCut := by
        rw [← hthresh_val]; dsimp only [dyadic]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall_r) hεB0.le
      have hsq_le : Real.sqrt (dyadic B n2) ≤ εCut + εB := by
        linarith only [(abs_le.mp hrI_sqrt).1, hrI_le]
      have hn2_le : dyadic B n2 ≤ (εCut + εB) ^ 2 := by
        have hnn : 0 ≤ dyadic B n2 := by
          dsimp only [dyadic]; exact mul_nonneg (by exact_mod_cast hn2_nn) hεB0.le
        rw [← Real.sq_sqrt hnn]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le 2
      have hbd_sq : ‖b_d‖ ^ 2 ≤ (2 * εCut) ^ 2 := by
        have h1 : ‖a_d‖ ^ 2 + ‖b_d‖ ^ 2 ≤ dyadic B n2 + 4 * εB := by linarith only [(abs_le.mp hn2_err).1]
        have ha0 := sq_nonneg ‖a_d‖
        have hεB_le_cut : εB ≤ εCut / 65536 := by nlinarith only [hεB_le_cut2, hεCut_le, hεCut0]
        nlinarith only [h1, hn2_le, ha0, hεB_le_cut2, hεB_le_cut, hεCut0, hεB0]
      have hbd_le : ‖b_d‖ ≤ 2 * εCut := by nlinarith only [hbd_sq, norm_nonneg b_d, hεCut0]
      have htri := norm_sub_le b_d (b_d - M i j)
      have heq : b_d - (b_d - M i j) = M i j := by ring
      rw [heq] at htri
      linarith only [htri, hbd_le, hentry_err i j]
    · intro k; rw [hval]; simp only [twoLevelUnitary_one, one_mul]
      refine (hcol k).trans ?_
      have hnn : 0 ≤ 1024 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * εB := by positivity
      linarith only [hnn]
    · intro r k _ _; simp [twoLevelUnitary_one]
    · intro k; simp [twoLevelUnitary_one]
  · -- Branch 2: `thresh < rI` → exact Givens `G` constructed from rounded `(a_d, b_d)`!
    have hrI_gt : thresh < rI := Int.lt_of_not_ge hsmall_r
    have hrI_pos_int : 0 < rI := by
      have ht0 : 0 ≤ thresh := by dsimp only [thresh]; simp only [hcut_B, ↓reduceIte]; positivity
      omega
    have hrI_ne : rI ≠ 0 := hrI_pos_int.ne'
    have hrI_ge_cut : εCut ≤ dyadic B rI := by
      rw [← hthresh_val]; dsimp only [dyadic]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrI_gt.le) hεB0.le
    have hεB_le_cut : εB ≤ εCut / 65536 := by nlinarith only [hεB_le_cut2, hεCut_le, hεCut0]
    have hsqrt_n2_lo : (3 / 4 : ℝ) * εCut ≤ Real.sqrt (dyadic B n2) := by
      linarith only [(abs_le.mp hrI_sqrt).2, hrI_ge_cut, hεB_le_cut, hεCut0]
    have hn2_ge : (9 / 16 : ℝ) * εCut ^ 2 ≤ dyadic B n2 := by
      have hnn : 0 ≤ dyadic B n2 := by
        dsimp only [dyadic]; exact mul_nonneg (by exact_mod_cast hn2_nn) hεB0.le
      rw [← Real.sq_sqrt hnn]
      have h := pow_le_pow_left₀ (by positivity) hsqrt_n2_lo 2
      nlinarith only [h]
    have hrex_sq_lo : (1 / 2 : ℝ) * εCut ^ 2 ≤ ‖a_d‖ ^ 2 + ‖b_d‖ ^ 2 := by
      linarith only [(abs_le.mp hn2_err).2, hn2_ge, hεB_le_cut2, sq_nonneg εCut]
    have hrex_lo : εCut / 2 ≤ r_ex := by
      dsimp only [r_ex]
      calc εCut / 2 = Real.sqrt ((εCut / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (‖a_d‖ ^ 2 + ‖b_d‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hrex_sq_lo, hεCut0])
    have hrex_pos : 0 < r_ex := lt_of_lt_of_le (by positivity) hrex_lo
    have hrex_sq : r_ex ^ 2 = ‖a_d‖ ^ 2 + ‖b_d‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hrex_ne : (r_ex : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrex_pos.ne'
    have had_le_rex : ‖a_d‖ ≤ r_ex := by
      rw [← Real.sqrt_sq (norm_nonneg a_d)]
      exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg ‖b_d‖])
    have hbd_le_rex : ‖b_d‖ ≤ r_ex := by
      rw [← Real.sqrt_sq (norm_nonneg b_d)]
      exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg ‖a_d‖])
    have hrI_err : |dyadic B rI - r_ex| ≤ 9 * εB / εCut := by
      have hsqrt_diff : |Real.sqrt (dyadic B n2) - r_ex| ≤ 8 * εB / εCut := by
        have hden_pos : 0 < Real.sqrt (dyadic B n2) + r_ex := by linarith only [hsqrt_n2_lo, hrex_lo, hεCut0]
        have hden_ge : εCut / 2 ≤ Real.sqrt (dyadic B n2) + r_ex := by linarith only [hsqrt_n2_lo, hrex_lo, hεCut0]
        have hnn : 0 ≤ dyadic B n2 := by
          dsimp only [dyadic]; exact mul_nonneg (by exact_mod_cast hn2_nn) hεB0.le
        have hprod : (Real.sqrt (dyadic B n2) - r_ex) * (Real.sqrt (dyadic B n2) + r_ex) =
            dyadic B n2 - (‖a_d‖ ^ 2 + ‖b_d‖ ^ 2) := by
          have : Real.sqrt (dyadic B n2) ^ 2 = dyadic B n2 := Real.sq_sqrt hnn
          nlinarith only [this, hrex_sq]
        have habs : |Real.sqrt (dyadic B n2) - r_ex| * (Real.sqrt (dyadic B n2) + r_ex) ≤ 4 * εB := by
          rw [← abs_of_pos hden_pos, ← abs_mul, hprod]; exact hn2_err
        calc |Real.sqrt (dyadic B n2) - r_ex|
            ≤ (4 * εB) / (Real.sqrt (dyadic B n2) + r_ex) := (le_div_iff₀ hden_pos).mpr habs
          _ ≤ (4 * εB) / (εCut / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
          _ = 8 * εB / εCut := by ring
      have htri : dyadic B rI - r_ex = (dyadic B rI - Real.sqrt (dyadic B n2)) + (Real.sqrt (dyadic B n2) - r_ex) := by ring
      rw [htri]
      have hε_le : εB ≤ εB / εCut := by
        rw [le_div_iff₀ hεCut0]; nlinarith only [hεCut_le, hεB0]
      have hsplit : 8 * εB / εCut + εB / εCut = 9 * εB / εCut := by ring
      exact (abs_add_le _ _).trans (by linarith only [hrI_sqrt, hsqrt_diff, hε_le, hsplit])
    -- Define the EXACT Givens unitary `G ∈ U(2)` from `(a_d, b_d)`
    let G : Matrix Qubit Qubit ℂ :=
      !![star a_d / (r_ex : ℂ), star b_d / (r_ex : ℂ);
         -b_d / (r_ex : ℂ), a_d / (r_ex : ℂ)]
    have hG_u : G ∈ Matrix.unitaryGroup Qubit ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext u v
      have hsum_c : a_d * starRingEnd ℂ a_d + b_d * starRingEnd ℂ b_d = ((r_ex : ℂ) * (r_ex : ℂ)) := by
        have h1 : a_d * starRingEnd ℂ a_d = ((‖a_d‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2 : b_d * starRingEnd ℂ b_d = ((‖b_d‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h1, h2, ← Complex.ofReal_add, ← hrex_sq, sq, Complex.ofReal_mul]
      have hrc : starRingEnd ℂ (r_ex : ℂ) = (r_ex : ℂ) := Complex.conj_ofReal r_ex
      fin_cases u <;> fin_cases v <;>
        simp [G, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hrc]
      · field_simp [hrex_ne]; linear_combination hsum_c
      · field_simp [hrex_ne]; ring
      · field_simp [hrex_ne]; ring
      · field_simp [hrex_ne]; linear_combination hsum_c
    -- Fixed-point division error `≤ 16 * 2^{2*B_cut} * εB` for any `zH` with `‖decode zH‖ ≤ r_ex`
    have hdiv_err : ∀ (zH : FPC), ‖decodeFiniteEntry B zH‖ ≤ r_ex →
        ‖decodeFiniteEntry B (fpcDivRealC B zH rI).val - decodeFiniteEntry B zH / (r_ex : ℂ)‖ ≤
          16 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * εB := by
      intro zH hz
      set z := decodeFiniteEntry B zH
      have h1 : ‖decodeFiniteEntry B (fpcDivRealC B zH rI).val - z / (dyadic B rI : ℂ)‖ ≤ 2 * εB :=
        decodeFiniteEntry_divReal_err B zH rI hrI_ne
      have hrI_pos : 0 < dyadic B rI := lt_of_lt_of_le hεCut0 hrI_ge_cut
      have hrI_c_ne : (dyadic B rI : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrI_pos.ne'
      have h2 : ‖z / (dyadic B rI : ℂ) - z / (r_ex : ℂ)‖ ≤ 9 * εB / εCut ^ 2 := by
        have hdiff : z / (dyadic B rI : ℂ) - z / (r_ex : ℂ) =
            z * (((r_ex - dyadic B rI : ℝ) : ℂ) / ((dyadic B rI : ℂ) * (r_ex : ℂ))) := by
          push_cast; field_simp [hrI_c_ne, hrex_ne]
        rw [hdiff, norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hrI_pos, abs_of_pos hrex_pos, abs_sub_comm]
        calc ‖z‖ * (|dyadic B rI - r_ex| / (dyadic B rI * r_ex))
            ≤ r_ex * ((9 * εB / εCut) / (εCut * r_ex)) := by
              refine mul_le_mul hz ?_ (div_nonneg (abs_nonneg _) (mul_nonneg hrI_pos.le hrex_pos.le)) hrex_pos.le
              exact div_le_div₀ (by positivity) hrI_err (by positivity)
                (mul_le_mul_of_nonneg_right hrI_ge_cut hrex_pos.le)
          _ = 9 * εB / εCut ^ 2 := by field_simp [hrex_pos.ne', hεCut0.ne']
      have htri : decodeFiniteEntry B (fpcDivRealC B zH rI).val - z / (r_ex : ℂ) =
          (decodeFiniteEntry B (fpcDivRealC B zH rI).val - z / (dyadic B rI : ℂ)) +
          (z / (dyadic B rI : ℂ) - z / (r_ex : ℂ)) := by ring
      rw [htri, hεCut_inv2]
      have hεCut2_le : εCut ^ 2 ≤ 1 := by nlinarith only [hεCut_le, hεCut0]
      have h2ε : 2 * εB ≤ 2 * εB / εCut ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hεCut0)]; nlinarith only [hεCut2_le, hεB0]
      have h16 : 16 * (1 / εCut ^ 2) * εB = 16 * εB / εCut ^ 2 := by ring
      have h11 : 2 * εB / εCut ^ 2 + 9 * εB / εCut ^ 2 = 11 * εB / εCut ^ 2 := by ring
      have h5 : 16 * εB / εCut ^ 2 - 11 * εB / εCut ^ 2 = 5 * (εB / εCut ^ 2) := by ring
      have hnn : 0 ≤ εB / εCut ^ 2 := by positivity
      exact (norm_add_le _ _).trans (by linarith only [h1, h2, h2ε, h16, h11, h5, hnn])
    set g00 := (fpcDivRealC B (fpcConjC B a_hat).val rI).val with hg00_def
    set g01 := (fpcDivRealC B (fpcConjC B b_hat).val rI).val with hg01_def
    set g10 := (fpcDivRealC B (fpcNegC B b_hat).val rI).val with hg10_def
    set g11 := (fpcDivRealC B a_hat rI).val with hg11_def
    let G_hat : Matrix Qubit Qubit FPC := !![g00, g01; g10, g11]
    set Gh_hat := (fpMat2ConjTransposeC B G_hat).val with hGh_def
    set M_hat' := (fpRowUpdateC B j i G_hat M_hat).val with hMh'_def
    have hval : (fpGivensStepC B B_cut j i hji M_hat).val = (⟨j, i, hji, Gh_hat⟩, M_hat') := by
      have hcmp : (fpCmpLeC B rI (if B_cut ≤ B then (2 : ℤ) ^ (B - B_cut) else 0)).val = false := by
        rw [fpCmpLeC_val]; exact decide_eq_false hsmall_r
      unfold fpGivensStepC
      simp only [SynthComp.bind_val, ← ha_hat_def, ← hb_hat_def,
        ← hn2a_def, ← hn2b_def, ← hn2_def, ← hrI_def, hcmp,
        Bool.false_eq_true, ↓reduceIte, SynthComp.pure_val,
        ← hg00_def, ← hg01_def, ← hg10_def, ← hg11_def]
      rfl
    have hG_hat_err : ∀ u v : Qubit,
        ‖decodeFiniteEntry B (G_hat u v) - G u v‖ ≤
          16 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * εB := by
      intro u v
      fin_cases u <;> fin_cases v
      · simpa [G_hat, G, hg00_def, decodeFiniteEntry_conj] using
          hdiv_err (fpcConjC B a_hat).val (by rw [decodeFiniteEntry_conj, norm_star]; exact had_le_rex)
      · simpa [G_hat, G, hg01_def, decodeFiniteEntry_conj] using
          hdiv_err (fpcConjC B b_hat).val (by rw [decodeFiniteEntry_conj, norm_star]; exact hbd_le_rex)
      · simpa [G_hat, G, hg10_def, fpcNegC_decode] using
          hdiv_err (fpcNegC B b_hat).val (by rw [fpcNegC_decode, norm_neg]; exact hbd_le_rex)
      · simpa [G_hat, G, hg11_def] using hdiv_err a_hat had_le_rex
    have hG_entry_le1 : ∀ u v : Qubit, ‖G u v‖ ≤ 1 := fun u v => by
      fin_cases u <;> fin_cases v <;>
        simp [G, norm_neg, abs_of_pos hrex_pos]
      · exact (div_le_one hrex_pos).mpr had_le_rex
      · exact (div_le_one hrex_pos).mpr hbd_le_rex
      · exact (div_le_one hrex_pos).mpr hbd_le_rex
      · exact (div_le_one hrex_pos).mpr had_le_rex
    refine ⟨G, hG_u, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (1) `Gh_hat` approximates `Gᴴ`
      rw [hval]
      refine ⟨rfl, rfl, fun u v => ?_⟩
      dsimp only [Gh_hat]
      rw [fpMat2ConjTransposeC_decode, Matrix.conjTranspose_apply, ← star_sub, norm_star]
      exact (hG_hat_err v u).trans (by
        have hnn : 0 ≤ (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * εB := by positivity
        linarith only [hnn])
    · -- (2) `M'` is unitary
      exact Submonoid.mul_mem _ (twoLevelUnitary_mem_unitary j i hji hG_u) hM
    · -- (3) `twoLevelUnitary j i hji Gᴴ * M' = M`
      rw [← Matrix.mul_assoc, twoLevelUnitary_mul, ← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff'.mp hG_u, twoLevelUnitary_one, one_mul]
    · -- (4) `‖M' i j‖ ≤ 2 * εCut + η` (in fact `≤ η`!)
      rw [twoLevelUnitary_mul_left]; simp only [hji.symm, ↓reduceIte]
      have hkill : G 1 0 * a_d + G 1 1 * b_d = 0 := by
        simp only [G, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue]
        ring
      have hrew : G 1 0 * M j j + G 1 1 * M i j =
          G 1 0 * (M j j - a_d) + G 1 1 * (M i j - b_d) := by linear_combination hkill
      rw [hrew]
      have hcs : ‖G 1 0‖ * ‖M j j - a_d‖ + ‖G 1 1‖ * ‖M i j - b_d‖ ≤
          Real.sqrt (‖G 1 0‖ ^ 2 + ‖G 1 1‖ ^ 2) *
            Real.sqrt (‖M j j - a_d‖ ^ 2 + ‖M i j - b_d‖ ^ 2) := by
        have hsq : (‖G 1 0‖ * ‖M j j - a_d‖ + ‖G 1 1‖ * ‖M i j - b_d‖) ^ 2 ≤
            (‖G 1 0‖ ^ 2 + ‖G 1 1‖ ^ 2) * (‖M j j - a_d‖ ^ 2 + ‖M i j - b_d‖ ^ 2) := by
          nlinarith only [sq_nonneg (‖G 1 0‖ * ‖M i j - b_d‖ - ‖G 1 1‖ * ‖M j j - a_d‖)]
        calc ‖G 1 0‖ * ‖M j j - a_d‖ + ‖G 1 1‖ * ‖M i j - b_d‖
            = Real.sqrt ((‖G 1 0‖ * ‖M j j - a_d‖ + ‖G 1 1‖ * ‖M i j - b_d‖) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((‖G 1 0‖ ^ 2 + ‖G 1 1‖ ^ 2) * (‖M j j - a_d‖ ^ 2 + ‖M i j - b_d‖ ^ 2)) :=
              Real.sqrt_le_sqrt hsq
          _ = _ := Real.sqrt_mul (by positivity) _
      have hrow1 : ‖G 1 0‖ ^ 2 + ‖G 1 1‖ ^ 2 = 1 := by
        simp only [G, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue, norm_div, norm_neg, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hrex_pos]
        field_simp [hrex_pos.ne']; linarith only [hrex_sq]
      have hsub_col : ‖M j j - a_d‖ ^ 2 + ‖M i j - b_d‖ ^ 2 ≤
          ∑ r : Fin N, ‖decodeFiniteEntry B (M_hat r j) - M r j‖ ^ 2 := by
        have hsub : ({j, i} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun r _ _ => sq_nonneg ‖decodeFiniteEntry B (M_hat r j) - M r j‖)
        rw [Finset.sum_pair hji] at hsum_le
        simpa only [norm_sub_rev] using hsum_le
      have hle_eta : Real.sqrt (‖M j j - a_d‖ ^ 2 + ‖M i j - b_d‖ ^ 2) ≤ η :=
        (Real.sqrt_le_sqrt hsub_col).trans (hcol j)
      have h1 : ‖G 1 0 * (M j j - a_d) + G 1 1 * (M i j - b_d)‖ ≤
          ‖G 1 0‖ * ‖M j j - a_d‖ + ‖G 1 1‖ * ‖M i j - b_d‖ := by
        simpa only [norm_mul] using norm_add_le (G 1 0 * (M j j - a_d)) (G 1 1 * (M i j - b_d))
      rw [hrow1, Real.sqrt_one, one_mul] at hcs
      linarith only [h1, hcs, hle_eta, hεCut0]
    · -- (5) Additive column-L2 error bound!
      intro k
      rw [hval]
      dsimp only [M_hat']
      let E_k : Fin N → ℂ := fun r => decodeFiniteEntry B (M_hat r k) - M r k
      let U_E : Fin N → ℂ := fun r =>
        if r = j then G 0 0 * E_k j + G 0 1 * E_k i
        else if r = i then G 1 0 * E_k j + G 1 1 * E_k i
        else E_k r
      let R_k : Fin N → ℂ := fun r =>
        if r = j then decodeFiniteEntry B ((fpRowPairColC B G_hat (M_hat j k) (M_hat i k)).val.1) -
          (G 0 0 * decodeFiniteEntry B (M_hat j k) + G 0 1 * decodeFiniteEntry B (M_hat i k))
        else if r = i then decodeFiniteEntry B ((fpRowPairColC B G_hat (M_hat j k) (M_hat i k)).val.2) -
          (G 1 0 * decodeFiniteEntry B (M_hat j k) + G 1 1 * decodeFiniteEntry B (M_hat i k))
        else 0
      have hsplit : ∀ r : Fin N,
          decodeFiniteEntry B ((fpRowUpdateC B j i G_hat M_hat).val r k) -
            (twoLevelUnitary j i hji G * M) r k = U_E r + R_k r := fun r => by
        dsimp only [fpRowUpdateC, Matrix.of_apply, U_E, R_k, E_k]
        rw [twoLevelUnitary_mul_left]
        by_cases hrj : r = j
        · subst hrj; simp only [↓reduceIte]; ring
        · by_cases hri : r = i
          · subst hri; simp only [hrj, ↓reduceIte]; ring
          · simp only [hrj, hri, ↓reduceIte]; ring
      have hsum_eq : ∑ r : Fin N, ‖decodeFiniteEntry B ((fpRowUpdateC B j i G_hat M_hat).val r k) -
            (twoLevelUnitary j i hji G * M) r k‖ ^ 2 =
          ∑ r : Fin N, ‖U_E r + R_k r‖ ^ 2 := Finset.sum_congr rfl fun r _ => by rw [hsplit r]
      rw [hsum_eq]
      have htri := sqrt_sum_norm_add_le U_E R_k
      -- `∑ r, ‖U_E r‖^2 = ∑ r, ‖E_k r‖^2` because `G ∈ U(2)`!
      have hUE_eq : ∑ r : Fin N, ‖U_E r‖ ^ 2 = ∑ r : Fin N, ‖E_k r‖ ^ 2 := by
        have hdecomp : ∀ (f : Fin N → ℝ),
            ∑ r : Fin N, f r = (f j + f i) + ∑ r ∈ (Finset.univ.erase j).erase i, f r := fun f => by
          have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ hi_mem]; ring
        rw [hdecomp (fun r => ‖U_E r‖ ^ 2), hdecomp (fun r => ‖E_k r‖ ^ 2)]
        have hji_eq : ‖U_E j‖ ^ 2 + ‖U_E i‖ ^ 2 = ‖E_k j‖ ^ 2 + ‖E_k i‖ ^ 2 := by
          dsimp only [U_E]; simp only [↓reduceIte, hji.symm]
          exact unitary2_preserve_sq_sum hG_u (E_k j) (E_k i)
        have hrest_eq : ∑ r ∈ (Finset.univ.erase j).erase i, ‖U_E r‖ ^ 2 =
            ∑ r ∈ (Finset.univ.erase j).erase i, ‖E_k r‖ ^ 2 :=
          Finset.sum_congr rfl fun r hr => by
            have hri : r ≠ i := (Finset.mem_erase.mp hr).1
            have hrj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            simp only [U_E, hrj, hri, ↓reduceIte]
        rw [hji_eq, hrest_eq]
      -- Bound `‖R_k j‖` and `‖R_k i‖` by `64 * 2^{2*B_cut} * εB`
      have hpair_err : ∀ u : Qubit,
          ‖decodeFiniteEntry B (fpcAddC B
              (fpcMulC B (G_hat u 0) (M_hat j k)).val
              (fpcMulC B (G_hat u 1) (M_hat i k)).val).val -
            (G u 0 * decodeFiniteEntry B (M_hat j k) + G u 1 * decodeFiniteEntry B (M_hat i k))‖ ≤
          64 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * εB := fun u => by
        rw [decodeFiniteEntry_add]
        have hm0 := decodeFiniteEntry_mul_err B (G_hat u 0) (M_hat j k)
        have hm1 := decodeFiniteEntry_mul_err B (G_hat u 1) (M_hat i k)
        have hg0 : ‖(decodeFiniteEntry B (G_hat u 0) - G u 0) * decodeFiniteEntry B (M_hat j k)‖ ≤
            (16 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * εB) * (5 / 4) := by
          rw [norm_mul]
          exact mul_le_mul (hG_hat_err u 0) (hMh_le j k) (norm_nonneg _) (by positivity)
        have hg1 : ‖(decodeFiniteEntry B (G_hat u 1) - G u 1) * decodeFiniteEntry B (M_hat i k)‖ ≤
            (16 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * εB) * (5 / 4) := by
          rw [norm_mul]
          exact mul_le_mul (hG_hat_err u 1) (hMh_le i k) (norm_nonneg _) (by positivity)
        have hrew : decodeFiniteEntry B (fpcMulC B (G_hat u 0) (M_hat j k)).val +
              decodeFiniteEntry B (fpcMulC B (G_hat u 1) (M_hat i k)).val -
              (G u 0 * decodeFiniteEntry B (M_hat j k) + G u 1 * decodeFiniteEntry B (M_hat i k)) =
            ((decodeFiniteEntry B (fpcMulC B (G_hat u 0) (M_hat j k)).val -
                decodeFiniteEntry B (G_hat u 0) * decodeFiniteEntry B (M_hat j k)) +
              (decodeFiniteEntry B (G_hat u 0) - G u 0) * decodeFiniteEntry B (M_hat j k)) +
            ((decodeFiniteEntry B (fpcMulC B (G_hat u 1) (M_hat i k)).val -
                decodeFiniteEntry B (G_hat u 1) * decodeFiniteEntry B (M_hat i k)) +
              (decodeFiniteEntry B (G_hat u 1) - G u 1) * decodeFiniteEntry B (M_hat i k)) := by ring
        rw [hrew]
        have h1ge : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        have hε_le : εB ≤ (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * εB := by nlinarith only [h1ge, hεB0]
        have h2e0 : 0 ≤ (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * εB := by positivity
        calc ‖_‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ ≤ (‖_‖ + ‖_‖) + (‖_‖ + ‖_‖) := add_le_add (norm_add_le _ _) (norm_add_le _ _)
          _ ≤ 64 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * εB := by linarith only [hm0, hm1, hg0, hg1, hε_le, h2e0]
      have hRj : ‖R_k j‖ ≤ 64 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * εB := by
        have hval1 : (fpRowPairColC B G_hat (M_hat j k) (M_hat i k)).val.1 =
            (fpcAddC B (fpcMulC B (G_hat 0 0) (M_hat j k)).val (fpcMulC B (G_hat 0 1) (M_hat i k)).val).val := by
          unfold fpRowPairColC; simp only [SynthComp.bind_val, SynthComp.pure_val]
        simpa only [R_k, ↓reduceIte, hval1] using hpair_err 0
      have hRi : ‖R_k i‖ ≤ 64 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * εB := by
        have hval2 : (fpRowPairColC B G_hat (M_hat j k) (M_hat i k)).val.2 =
            (fpcAddC B (fpcMulC B (G_hat 1 0) (M_hat j k)).val (fpcMulC B (G_hat 1 1) (M_hat i k)).val).val := by
          unfold fpRowPairColC; simp only [SynthComp.bind_val, SynthComp.pure_val]
        simpa only [R_k, hji.symm, ↓reduceIte, hval2] using hpair_err 1
      have hR_sum : ∑ r : Fin N, ‖R_k r‖ ^ 2 = ‖R_k j‖ ^ 2 + ‖R_k i‖ ^ 2 := by
        have hsub : ({j, i} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub (fun r _ hr => by
          have hrj : r ≠ j := fun h => hr (by simp [h])
          have hri : r ≠ i := fun h => hr (by simp [h])
          simp [R_k, hrj, hri]), Finset.sum_pair hji]
      have hR_norm : Real.sqrt (∑ r : Fin N, ‖R_k r‖ ^ 2) ≤
          1024 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * εB := by
        rw [hR_sum]
        set c := (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * εB
        have hc0 : 0 ≤ c := by positivity
        have hsq : ‖R_k j‖ ^ 2 + ‖R_k i‖ ^ 2 ≤ (1024 * c) ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hRj 2
          have h2 := pow_le_pow_left₀ (norm_nonneg _) hRi 2
          nlinarith only [h1, h2, hc0]
        calc Real.sqrt (‖R_k j‖ ^ 2 + ‖R_k i‖ ^ 2)
            ≤ Real.sqrt ((1024 * c) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 1024 * c := Real.sqrt_sq (by positivity)
          _ = 1024 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * εB := by dsimp only [c]; ring
      rw [hUE_eq] at htri
      linarith only [htri, hcol k, hR_norm]
    · -- (6) Other rows untouched
      intro r k hrj hri; rw [twoLevelUnitary_mul_left]; simp only [hrj, hri, ↓reduceIte]
    · -- (7) Squared norm sum on rows `(j, i)` preserved
      intro k
      rw [twoLevelUnitary_mul_left, twoLevelUnitary_mul_left]; simp only [hji.symm, ↓reduceIte]
      exact unitary2_preserve_sq_sum hG_u (M j k) (M i k)

/-- Step-counted inner Givens loop eliminating rows `r < m` strictly below `j` in column `j`. -/
def fpGivensColAuxC {N : ℕ} (B B_cut : ℕ) (j : Fin N) :
    (m : ℕ) → m ≤ N → Matrix (Fin N) (Fin N) FPC →
    SynthComp (List (FPTwoLevel N) × Matrix (Fin N) (Fin N) FPC)
  | 0, _, M_hat => SynthComp.pure ([], M_hat)
  | m + 1, hm, M_hat =>
      (fpGivensColAuxC B B_cut j m (Nat.le_of_succ_le hm) M_hat).bind fun res =>
      let i : Fin N := ⟨m, hm⟩
      if hji : j < i then
        (fpGivensStepC B B_cut j i (ne_of_lt hji) res.2).bind fun step =>
        SynthComp.pure (res.1 ++ [step.1], step.2)
      else
        SynthComp.pure res

/-- Step-counted outer Givens loop eliminating all sub-diagonal entries in columns `0, ..., k - 1`. -/
def fpGivensOuterC {N : ℕ} (B B_cut : ℕ) :
    (k : ℕ) → k ≤ N → Matrix (Fin N) (Fin N) FPC →
    SynthComp (List (FPTwoLevel N) × Matrix (Fin N) (Fin N) FPC)
  | 0, _, M_hat => SynthComp.pure ([], M_hat)
  | k + 1, hk, M_hat =>
      (fpGivensOuterC B B_cut k (Nat.le_of_succ_le hk) M_hat).bind fun res =>
      (fpGivensColAuxC B B_cut ⟨k, hk⟩ N (le_refl N) res.2).bind fun colRes =>
      SynthComp.pure (res.1 ++ colRes.1, colRes.2)

private lemma fpGivensColAuxC_spec {N : ℕ} {B B_cut : ℕ} (j : Fin N)
    (hBcut1 : 4 ≤ B_cut) (hcut_B : B_cut ≤ B)
    (hB_small : (2 : ℝ) ^ (-(B : ℝ)) ≤ (2 : ℝ) ^ (-((2 * B_cut + 16 : ℕ) : ℝ))) :
    ∀ (m : ℕ) (hm : m ≤ N) (M_hat : Matrix (Fin N) (Fin N) FPC) (M : Matrix (Fin N) (Fin N) ℂ)
      (η : ℝ),
      M ∈ Matrix.unitaryGroup (Fin N) ℂ →
      0 ≤ η →
      η + (m : ℝ) * (1024 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ))) ≤ 1 / 4 →
      (∀ k : Fin N, Real.sqrt (∑ r : Fin N, ‖decodeFiniteEntry B (M_hat r k) - M r k‖ ^ 2) ≤ η) →
      let res := (fpGivensColAuxC B B_cut j m hm M_hat).val
      let η' := η + (m : ℝ) * (1024 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ)))
      ∃ (l_ex : List (TwoLevelSpec (Fin N))) (M' : Matrix (Fin N) (Fin N) ℂ),
        res.1.length ≤ m ∧
        (fpGivensColAuxC B B_cut j m hm M_hat).steps ≤ m * (600 * N + 2000) * (B + 16) ^ 2 ∧
        List.Forall₂
          (FPTwoLevelApprox B (64 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ))))
          res.1 l_ex ∧
        M' ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
        evalTwoLevelList l_ex * M' = M ∧
        (∀ k : Fin N, Real.sqrt (∑ r : Fin N, ‖decodeFiniteEntry B (res.2 r k) - M' r k‖ ^ 2) ≤ η') ∧
        (∀ r : Fin N, j < r → r.val < m → ‖M' r j‖ ≤ 2 * (2 : ℝ) ^ (-(B_cut : ℝ)) + η') ∧
        (∀ j' : Fin N, j' < j →
          ∑ r ∈ Finset.univ.filter (fun r : Fin N => j' < r), ‖M' r j'‖ ^ 2 =
          ∑ r ∈ Finset.univ.filter (fun r : Fin N => j' < r), ‖M r j'‖ ^ 2) := by
  set stepErr : ℝ := 1024 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ))
  have hstepErr0 : 0 ≤ stepErr := by positivity
  intro m
  induction m with
  | zero =>
      intro hm M_hat M η hM hη0 _ hcol
      refine ⟨[], M, by simp [fpGivensColAuxC], by simp [fpGivensColAuxC], List.Forall₂.nil, hM,
        by simp [evalTwoLevelList], ?_, fun r _ hr => by omega, fun _ _ => rfl⟩
      simpa [fpGivensColAuxC] using hcol
  | succ m ih =>
      intro hm M_hat M η hM hη0 hη_le hcol
      have hm_le : m ≤ N := Nat.le_of_succ_le hm
      have hη_prev : η + (m : ℝ) * stepErr ≤ 1 / 4 := by
        have : ((m + 1 : ℕ) : ℝ) * stepErr = (m : ℝ) * stepErr + stepErr := by push_cast; ring
        linarith only [hη_le, this, hstepErr0]
      obtain ⟨l1, M1, hl1, hs1, hfa1, hM1, heq1, hcol1, hzero1, hinv1⟩ :=
        ih hm_le M_hat M η hM hη0 hη_prev hcol
      set res1 := (fpGivensColAuxC B B_cut j m hm_le M_hat).val
      set η1 := η + (m : ℝ) * stepErr
      have hη_eq : η + ((m + 1 : ℕ) : ℝ) * stepErr = η1 + stepErr := by dsimp only [η1]; push_cast; ring
      let i : Fin N := ⟨m, hm⟩
      by_cases hji : j < (⟨m, hm⟩ : Fin N)
      · obtain ⟨G, hG, hfa_s, hM2, hundo, hkill, hcol2, hother, hpres⟩ :=
          fpGivensStepC_spec (ne_of_lt hji) hM1 hBcut1 hcut_B hB_small
            (by dsimp only [η1]; linarith only [hη0, mul_nonneg (Nat.cast_nonneg m) hstepErr0])
            hη_prev hcol1
        set G_spec : TwoLevelSpec (Fin N) :=
          ⟨j, i, ne_of_lt hji, Gᴴ, by
            rw [Matrix.mem_unitaryGroup_iff']; simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hG⟩
        set M2 := twoLevelUnitary j i (ne_of_lt hji) G * M1
        have hstep_val : (fpGivensColAuxC B B_cut j (m + 1) hm M_hat).val =
            (res1.1 ++ [(fpGivensStepC B B_cut j i (ne_of_lt hji) res1.2).val.1],
             (fpGivensStepC B B_cut j i (ne_of_lt hji) res1.2).val.2) := by
          dsimp only [fpGivensColAuxC]; rw [SynthComp.bind_val, dite_true_of hji]; rfl
        have hstep_steps : (fpGivensColAuxC B B_cut j (m + 1) hm M_hat).steps =
            (fpGivensColAuxC B B_cut j m hm_le M_hat).steps +
            (fpGivensStepC B B_cut j i (ne_of_lt hji) res1.2).steps := by
          dsimp only [fpGivensColAuxC]; rw [SynthComp.bind_steps, dite_true_of hji]
          simp only [SynthComp.bind_steps, SynthComp.pure_steps, add_zero]; rfl
        refine ⟨l1 ++ [G_spec], M2, ?_, ?_, ?_, hM2, ?_, ?_, ?_, ?_⟩
        · rw [hstep_val]; simp only [List.length_append, List.length_singleton]
          exact Nat.add_le_add_right hl1 1
        · rw [hstep_steps]
          have hst := fpGivensStepC_steps B B_cut j i (ne_of_lt hji) res1.2
          have hmul : (m + 1) * (600 * N + 2000) * (B + 16) ^ 2 =
              m * (600 * N + 2000) * (B + 16) ^ 2 + (600 * N + 2000) * (B + 16) ^ 2 := by ring
          omega
        · rw [hstep_val]
          exact forall₂_append_of hfa1 (List.Forall₂.cons hfa_s List.Forall₂.nil)
        · rw [evalTwoLevelList_append, Matrix.mul_assoc]
          simp only [evalTwoLevelList, Matrix.mul_one, G_spec]
          rw [hundo, heq1]
        · intro k
          rw [hstep_val, hη_eq]; exact hcol2 k
        · intro r hr_gt hr_lt
          rw [hη_eq]
          by_cases hri : r = i
          · subst hri; exact hkill.trans (by linarith only [hstepErr0])
          · have hrj : r ≠ j := (ne_of_lt hr_gt).symm
            have hrm : r.val < m := by
              have : r.val ≠ m := fun h => hri (Fin.ext h)
              omega
            rw [hother r j hrj hri]
            exact (hzero1 r hr_gt hrm).trans (by linarith only [hstepErr0])
        · intro j' hj'
          rw [← hinv1 j' hj']
          set S := Finset.univ.filter (fun r : Fin N => j' < r)
          have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
          have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hj' hji⟩
          have hi_er : i ∈ S.erase j := Finset.mem_erase.mpr ⟨(ne_of_lt hji).symm, hi_mem⟩
          rw [← Finset.add_sum_erase S _ hj_mem, ← Finset.add_sum_erase (S.erase j) _ hi_er,
            ← Finset.add_sum_erase S _ hj_mem, ← Finset.add_sum_erase (S.erase j) _ hi_er,
            ← add_assoc, ← add_assoc, hpres j']
          congr 1
          refine Finset.sum_congr rfl fun r hr => ?_
          have hri : r ≠ i := (Finset.mem_erase.mp hr).1
          have hrj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          rw [hother r j' hrj hri]
      · -- Skip step since `¬ (j < i)`
        have hskip_val : (fpGivensColAuxC B B_cut j (m + 1) hm M_hat).val = res1 := by
          dsimp only [fpGivensColAuxC]; rw [SynthComp.bind_val, dite_false_of hji]; rfl
        have hskip_steps : (fpGivensColAuxC B B_cut j (m + 1) hm M_hat).steps =
            (fpGivensColAuxC B B_cut j m hm_le M_hat).steps := by
          dsimp only [fpGivensColAuxC]; rw [SynthComp.bind_steps, dite_false_of hji]
          simp only [SynthComp.pure_steps, add_zero]
        refine ⟨l1, M1, ?_, ?_, ?_, hM1, heq1, ?_, ?_, hinv1⟩
        · rw [hskip_val]; exact hl1.trans (Nat.le_succ m)
        · rw [hskip_steps]
          exact hs1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ m)))
        · rw [hskip_val]; exact hfa1
        · intro k
          rw [hskip_val, hη_eq]; exact (hcol1 k).trans (by linarith only [hstepErr0])
        · intro r hr_gt hr_lt
          have hrm : r.val < m := by
            by_contra hge
            have hrm_eq : r.val = m := by omega
            have hri : r = ⟨m, hm⟩ := Fin.ext hrm_eq
            exact hji (hri ▸ hr_gt)
          rw [hη_eq]
          exact (hzero1 r hr_gt hrm).trans (by linarith only [hstepErr0])

lemma fpGivensOuterC_spec {N : ℕ} {B B_cut : ℕ}
    (hBcut1 : 4 ≤ B_cut) (hcut_B : B_cut ≤ B)
    (hB_small : (2 : ℝ) ^ (-(B : ℝ)) ≤ (2 : ℝ) ^ (-((2 * B_cut + 16 : ℕ) : ℝ))) :
    ∀ (k : ℕ) (hk : k ≤ N) (M_hat : Matrix (Fin N) (Fin N) FPC) (M : Matrix (Fin N) (Fin N) ℂ)
      (η : ℝ),
      M ∈ Matrix.unitaryGroup (Fin N) ℂ →
      0 ≤ η →
      η + (k * N : ℝ) * (1024 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ))) ≤ 1 / 4 →
      (∀ c : Fin N, Real.sqrt (∑ r : Fin N, ‖decodeFiniteEntry B (M_hat r c) - M r c‖ ^ 2) ≤ η) →
      let res := (fpGivensOuterC B B_cut k hk M_hat).val
      let η' := η + (k * N : ℝ) * (1024 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ)))
      ∃ (l_ex : List (TwoLevelSpec (Fin N))) (D : Matrix (Fin N) (Fin N) ℂ),
        res.1.length ≤ k * N ∧
        (fpGivensOuterC B B_cut k hk M_hat).steps ≤ k * N * (600 * N + 2000) * (B + 16) ^ 2 ∧
        List.Forall₂
          (FPTwoLevelApprox B (64 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ))))
          res.1 l_ex ∧
        D ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
        evalTwoLevelList l_ex * D = M ∧
        (∀ c : Fin N, Real.sqrt (∑ r : Fin N, ‖decodeFiniteEntry B (res.2 r c) - D r c‖ ^ 2) ≤ η') ∧
        (∀ j : Fin N, j.val < k →
          ∑ r ∈ Finset.univ.filter (fun r : Fin N => j < r), ‖D r j‖ ^ 2 ≤
            (N : ℝ) * (2 * (2 : ℝ) ^ (-(B_cut : ℝ)) + η') ^ 2) := by
  set stepErr : ℝ := 1024 * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ))
  have hstepErr0 : 0 ≤ stepErr := by positivity
  intro k
  induction k with
  | zero =>
      intro hk M_hat M η hM hη0 _ hcol
      refine ⟨[], M, by simp [fpGivensOuterC], by simp [fpGivensOuterC], List.Forall₂.nil, hM,
        by simp [evalTwoLevelList], ?_, fun j hj => by omega⟩
      simpa [fpGivensOuterC] using hcol
  | succ k ih =>
      intro hk M_hat M η hM hη0 hη_le hcol
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      have hη_prev : η + (k * N : ℝ) * stepErr ≤ 1 / 4 := by
        have : (((k + 1 : ℕ) : ℝ) * (N : ℝ)) * stepErr = (k * N : ℝ) * stepErr + (N : ℝ) * stepErr := by
          push_cast; ring
        have hnn : 0 ≤ (N : ℝ) * stepErr := by positivity
        linarith only [hη_le, this, hnn]
      obtain ⟨l1, M1, hl1, hs1, hfa1, hM1, heq1, hcol1, hsub1⟩ :=
        ih hk_le M_hat M η hM hη0 hη_prev hcol
      set res1 := (fpGivensOuterC B B_cut k hk_le M_hat).val
      set η1 := η + (k * N : ℝ) * stepErr
      have hη_eq : η + (((k + 1 : ℕ) : ℝ) * (N : ℝ)) * stepErr = η1 + (N : ℝ) * stepErr := by
        dsimp only [η1]; push_cast; ring
      have hη1_le : η1 + (N : ℝ) * stepErr ≤ 1 / 4 := by linarith only [hη_le, hη_eq]
      obtain ⟨l2, D, hl2, hs2, hfa2, hD, heq2, hcol2, hzero2, hinv2⟩ :=
        fpGivensColAuxC_spec ⟨k, hk⟩ hBcut1 hcut_B hB_small N (le_refl N) res1.2 M1 η1 hM1
          (by dsimp only [η1]; linarith only [hη0, mul_nonneg (by positivity : (0 : ℝ) ≤ (k * N : ℝ)) hstepErr0])
          hη1_le hcol1
      refine ⟨l1 ++ l2, D, ?_, ?_, ?_, hD, ?_, ?_, ?_⟩
      · simp only [fpGivensOuterC, SynthComp.bind_val, SynthComp.pure_val, List.length_append]
        change res1.1.length + (fpGivensColAuxC B B_cut ⟨k, hk⟩ N (le_refl N) res1.2).val.1.length ≤ (k + 1) * N
        rw [Nat.add_mul, one_mul]; omega
      · simp only [fpGivensOuterC, SynthComp.bind_steps, SynthComp.pure_steps, add_zero]
        change (fpGivensOuterC B B_cut k hk_le M_hat).steps +
            (fpGivensColAuxC B B_cut ⟨k, hk⟩ N (le_refl N) res1.2).steps ≤
          (k + 1) * N * (600 * N + 2000) * (B + 16) ^ 2
        have hmul : (k + 1) * N * (600 * N + 2000) * (B + 16) ^ 2 =
            k * N * (600 * N + 2000) * (B + 16) ^ 2 + N * (600 * N + 2000) * (B + 16) ^ 2 := by ring
        omega
      · simp only [fpGivensOuterC, SynthComp.bind_val, SynthComp.pure_val]
        exact forall₂_append_of hfa1 hfa2
      · rw [evalTwoLevelList_append, Matrix.mul_assoc, heq2, heq1]
      · intro c
        simp only [fpGivensOuterC, SynthComp.bind_val, SynthComp.pure_val]
        rw [hη_eq]; exact hcol2 c
      · intro j hj
        rw [hη_eq]
        by_cases hjk : j.val < k
        · have hj_lt : j < ⟨k, hk⟩ := hjk
          rw [hinv2 j hj_lt]
          refine (hsub1 j hjk).trans ?_
          have h1 : 2 * (2 : ℝ) ^ (-(B_cut : ℝ)) + η1 ≤
              2 * (2 : ℝ) ^ (-(B_cut : ℝ)) + (η1 + (N : ℝ) * stepErr) := by
            have hnn : 0 ≤ (N : ℝ) * stepErr := by positivity
            linarith only [hnn]
          have hnn0 : 0 ≤ 2 * (2 : ℝ) ^ (-(B_cut : ℝ)) + η1 := by
            dsimp only [η1]; positivity
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn0 h1 2) (Nat.cast_nonneg N)
        · have hjeq : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
          subst hjeq
          have hcard : ((Finset.univ.filter (fun r : Fin N => (⟨k, hk⟩ : Fin N) < r)).card : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
          calc ∑ r ∈ Finset.univ.filter (fun r : Fin N => (⟨k, hk⟩ : Fin N) < r), ‖D r ⟨k, hk⟩‖ ^ 2
              ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin N => (⟨k, hk⟩ : Fin N) < r),
                  (2 * (2 : ℝ) ^ (-(B_cut : ℝ)) + (η1 + (N : ℝ) * stepErr)) ^ 2 :=
                Finset.sum_le_sum fun r hr =>
                  pow_le_pow_left₀ (norm_nonneg _) (hzero2 r (Finset.mem_filter.mp hr).2 r.isLt) 2
            _ = ((Finset.univ.filter (fun r : Fin N => (⟨k, hk⟩ : Fin N) < r)).card : ℝ) *
                  (2 * (2 : ℝ) ^ (-(B_cut : ℝ)) + (η1 + (N : ℝ) * stepErr)) ^ 2 := by simp
            _ ≤ (N : ℝ) * (2 * (2 : ℝ) ^ (-(B_cut : ℝ)) + (η1 + (N : ℝ) * stepErr)) ^ 2 :=
                mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

/-- **3-Line Unitary Upper-Triangle Balance Lemma:**
    For ANY unitary `D ∈ U(N)`, the squared Frobenius norm of the upper-right block
    `(r < c, c ≥ k)` equals the squared Frobenius norm of the lower-left block `(r ≥ k, c < k)`.
    In particular, every off-diagonal entry `(r ≠ c)` is bounded by the sub-diagonal Frobenius norm! -/
private lemma unitary_offdiag_le_subdiag_frob {N : ℕ} {D : Matrix (Fin N) (Fin N) ℂ}
    (hD : D ∈ Matrix.unitaryGroup (Fin N) ℂ) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hsub : ∀ j : Fin N, ∑ r ∈ Finset.univ.filter (fun r : Fin N => j < r), ‖D r j‖ ^ 2 ≤ τ ^ 2 / (N : ℝ)) :
    ∀ r c : Fin N, r ≠ c → ‖D r c‖ ≤ τ := by
  have hDD : D * Dᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD
  have hDhD : Dᴴ * D = 1 := Matrix.mem_unitaryGroup_iff'.mp hD
  have hrow_sum : ∀ r : Fin N, ∑ c : Fin N, ‖D r c‖ ^ 2 = 1 := fun r => by
    have hrr := congrArg Complex.re (congrFun₂ hDD r r)
    rw [Matrix.mul_apply, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at hrr
    rw [← hrr]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hcol_sum : ∀ c : Fin N, ∑ r : Fin N, ‖D r c‖ ^ 2 = 1 := fun c => by
    have hcc := congrArg Complex.re (congrFun₂ hDhD c c)
    rw [Matrix.mul_apply, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at hcc
    rw [← hcc]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have htot_sub : ∑ j : Fin N, ∑ r ∈ Finset.univ.filter (fun r : Fin N => j < r), ‖D r j‖ ^ 2 ≤ τ ^ 2 := by
    by_cases hN0 : N = 0
    · subst hN0; simp [sq_nonneg τ]
    · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
      calc ∑ j : Fin N, ∑ r ∈ Finset.univ.filter (fun r : Fin N => j < r), ‖D r j‖ ^ 2
          ≤ ∑ _j : Fin N, τ ^ 2 / (N : ℝ) := Finset.sum_le_sum fun j _ => hsub j
        _ = (N : ℝ) * (τ ^ 2 / (N : ℝ)) := by simp
        _ = τ ^ 2 := mul_div_cancel₀ _ hNpos.ne'
  intro r c hne
  rcases lt_or_gt_of_ne hne with hrc | hcr
  · -- Upper-triangular entry `r < c`: use the block balance at cut `k = c`!
    set S_lt := Finset.univ.filter (fun x : Fin N => x < c)
    set S_ge := Finset.univ.filter (fun x : Fin N => ¬ x < c)
    have hrows : ∑ x ∈ S_lt, ∑ y : Fin N, ‖D x y‖ ^ 2 = (S_lt.card : ℝ) := by
      simp [hrow_sum]
    have hcols : ∑ y ∈ S_lt, ∑ x : Fin N, ‖D x y‖ ^ 2 = (S_lt.card : ℝ) := by
      simp [hcol_sum]
    have hsplit_r : ∑ x ∈ S_lt, ∑ y : Fin N, ‖D x y‖ ^ 2 =
        (∑ x ∈ S_lt, ∑ y ∈ S_lt, ‖D x y‖ ^ 2) + (∑ x ∈ S_lt, ∑ y ∈ S_ge, ‖D x y‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hsplit_c : ∑ y ∈ S_lt, ∑ x : Fin N, ‖D x y‖ ^ 2 =
        (∑ y ∈ S_lt, ∑ x ∈ S_lt, ‖D x y‖ ^ 2) + (∑ y ∈ S_lt, ∑ x ∈ S_ge, ‖D x y‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hswap : ∑ x ∈ S_lt, ∑ y ∈ S_lt, ‖D x y‖ ^ 2 = ∑ y ∈ S_lt, ∑ x ∈ S_lt, ‖D x y‖ ^ 2 :=
      Finset.sum_comm
    have hbal : ∑ x ∈ S_lt, ∑ y ∈ S_ge, ‖D x y‖ ^ 2 = ∑ y ∈ S_lt, ∑ x ∈ S_ge, ‖D x y‖ ^ 2 := by
      linarith only [hrows, hcols, hsplit_r, hsplit_c, hswap]
    have hterm : ‖D r c‖ ^ 2 ≤ ∑ x ∈ S_lt, ∑ y ∈ S_ge, ‖D x y‖ ^ 2 := by
      have hr_mem : r ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc⟩
      have hc_mem : c ∈ S_ge := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl c⟩
      calc ‖D r c‖ ^ 2 ≤ ∑ y ∈ S_ge, ‖D r y‖ ^ 2 :=
            Finset.single_le_sum (f := fun y => ‖D r y‖ ^ 2) (fun y _ => sq_nonneg _) hc_mem
        _ ≤ ∑ x ∈ S_lt, ∑ y ∈ S_ge, ‖D x y‖ ^ 2 :=
            Finset.single_le_sum (f := fun x => ∑ y ∈ S_ge, ‖D x y‖ ^ 2)
              (fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _) hr_mem
    have hle_tot : ∑ y ∈ S_lt, ∑ x ∈ S_ge, ‖D x y‖ ^ 2 ≤
        ∑ j : Fin N, ∑ x ∈ Finset.univ.filter (fun x : Fin N => j < x), ‖D x j‖ ^ 2 := by
      calc ∑ y ∈ S_lt, ∑ x ∈ S_ge, ‖D x y‖ ^ 2
          ≤ ∑ y ∈ S_lt, ∑ x ∈ Finset.univ.filter (fun x : Fin N => y < x), ‖D x y‖ ^ 2 := by
            refine Finset.sum_le_sum fun y hy => Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun _ _ _ => sq_nonneg _)
            have hyc : y < c := (Finset.mem_filter.mp hy).2
            have hcx : c ≤ x := not_lt.mp (Finset.mem_filter.mp hx).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hyc hcx⟩
        _ ≤ ∑ j : Fin N, ∑ x ∈ Finset.univ.filter (fun x : Fin N => j < x), ‖D x j‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsq : ‖D r c‖ ^ 2 ≤ τ ^ 2 := by linarith only [hterm, hbal, hle_tot, htot_sub]
    nlinarith only [hsq, norm_nonneg (D r c), hτ0]
  · -- Sub-diagonal entry `c < r`
    have hterm : ‖D r c‖ ^ 2 ≤
        ∑ x ∈ Finset.univ.filter (fun x : Fin N => c < x), ‖D x c‖ ^ 2 :=
      Finset.single_le_sum (f := fun x => ‖D x c‖ ^ 2) (fun x _ => sq_nonneg _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr⟩)
    have hle_tot : ∑ x ∈ Finset.univ.filter (fun x : Fin N => c < x), ‖D x c‖ ^ 2 ≤ τ ^ 2 :=
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ c)).trans htot_sub
    nlinarith only [hterm, hle_tot, norm_nonneg (D r c), hτ0]

/-- Step-counted fixed-point unit-circle normalization `z / ‖z‖`. -/
def fpNormUnitC (B : ℕ) (z_hat : FPC) : SynthComp FPC :=
  (fpcNormSqC B z_hat).bind fun nsq =>
  (fpSqrtC B nsq).bind fun r =>
  fpcDivRealC B z_hat r

lemma fpNormUnitC_steps (B : ℕ) (z_hat : FPC) :
    (fpNormUnitC B z_hat).steps ≤ 300 * (B + 16) ^ 2 := by
  have hB16 : 1 ≤ B + 16 := by omega
  unfold fpNormUnitC
  simp only [SynthComp.bind_steps, SynthComp.pure_steps, add_zero, fpcNormSqC, fpSqrtC, fpcDivRealC,
    fpMulC, fpAddC, fpDivC]
  nlinarith only [hB16]

private lemma fpNormUnitC_spec {B : ℕ} {z_hat : FPC}
    (hB : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 256)
    (hlo : (3 / 4 : ℝ) ≤ ‖decodeFiniteEntry B z_hat‖)
    (_hhi : ‖decodeFiniteEntry B z_hat‖ ≤ 5 / 4) :
    let z := decodeFiniteEntry B z_hat
    ‖decodeFiniteEntry B (fpNormUnitC B z_hat).val - z / (‖z‖ : ℂ)‖ ≤
      16 * (2 : ℝ) ^ (-(B : ℝ)) := by
  set εB : ℝ := (2 : ℝ) ^ (-(B : ℝ))
  have hεB0 : 0 < εB := two_rpow_neg_pos B
  set z := decodeFiniteEntry B z_hat
  set nsq := (fpcNormSqC B z_hat).val with hnsq_def
  set rI := (fpSqrtC B nsq).val with hrI_def
  have hnsq_nn : 0 ≤ nsq := by
    simp only [hnsq_def, fpcNormSqC, fpMulC_val, fpAddC_val, SynthComp.bind_val]
    have h1 : 0 ≤ (z_hat.1 * z_hat.1) / (2 : ℤ) ^ B := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
    have h2 : 0 ≤ (z_hat.2 * z_hat.2) / (2 : ℤ) ^ B := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
    omega
  have hnsq_err : |dyadic B nsq - ‖z‖ ^ 2| ≤ 2 * εB := decodeFiniteEntry_normSq_err B z_hat
  have hrI_sqrt : |dyadic B rI - Real.sqrt (dyadic B nsq)| ≤ εB := dyadic_sqrt_err B nsq hnsq_nn
  have hnsq_lo : (1 / 2 : ℝ) ≤ dyadic B nsq := by
    have : (9 / 16 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith only [hlo]
    linarith only [(abs_le.mp hnsq_err).1, this, hB]
  have hsqrt_lo : (1 / 2 : ℝ) ≤ Real.sqrt (dyadic B nsq) := by
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (dyadic B nsq) := Real.sqrt_le_sqrt (by linarith only [hnsq_lo])
  have hsqrt_diff : |Real.sqrt (dyadic B nsq) - ‖z‖| ≤ 2 * εB := by
    have hden_pos : 0 < Real.sqrt (dyadic B nsq) + ‖z‖ := by linarith only [hsqrt_lo, hlo]
    have hden_ge : (1 : ℝ) ≤ Real.sqrt (dyadic B nsq) + ‖z‖ := by linarith only [hsqrt_lo, hlo]
    have hprod : (Real.sqrt (dyadic B nsq) - ‖z‖) * (Real.sqrt (dyadic B nsq) + ‖z‖) =
        dyadic B nsq - ‖z‖ ^ 2 := by
      have : Real.sqrt (dyadic B nsq) ^ 2 = dyadic B nsq := Real.sq_sqrt (by linarith only [hnsq_lo])
      nlinarith only [this]
    have habs : |Real.sqrt (dyadic B nsq) - ‖z‖| * (Real.sqrt (dyadic B nsq) + ‖z‖) ≤ 2 * εB := by
      rw [← abs_of_pos hden_pos, ← abs_mul, hprod]; exact hnsq_err
    nlinarith only [habs, hden_ge, abs_nonneg (Real.sqrt (dyadic B nsq) - ‖z‖)]
  have hrI_err : |dyadic B rI - ‖z‖| ≤ 3 * εB := by
    have htri : dyadic B rI - ‖z‖ = (dyadic B rI - Real.sqrt (dyadic B nsq)) + (Real.sqrt (dyadic B nsq) - ‖z‖) := by ring
    rw [htri]; exact (abs_add_le _ _).trans (by linarith only [hrI_sqrt, hsqrt_diff])
  have hrI_lo : (1 / 2 : ℝ) ≤ dyadic B rI := by linarith only [(abs_le.mp hrI_err).1, hlo, hB]
  have hrI_ne : rI ≠ 0 := by
    intro h0; rw [h0, dyadic_zero] at hrI_lo; linarith
  have hval : (fpNormUnitC B z_hat).val = (fpcDivRealC B z_hat rI).val := by
    unfold fpNormUnitC; simp only [SynthComp.bind_val, ← hnsq_def, ← hrI_def]
  rw [hval]
  have h1 : ‖decodeFiniteEntry B (fpcDivRealC B z_hat rI).val - z / (dyadic B rI : ℂ)‖ ≤ 2 * εB :=
    decodeFiniteEntry_divReal_err B z_hat rI hrI_ne
  have hz_pos : 0 < ‖z‖ := by linarith only [hlo]
  have hrI_pos : 0 < dyadic B rI := by linarith only [hrI_lo]
  have h2 : ‖z / (dyadic B rI : ℂ) - z / (‖z‖ : ℂ)‖ ≤ 6 * εB := by
    have hdiff : z / (dyadic B rI : ℂ) - z / (‖z‖ : ℂ) =
        z * (((‖z‖ - dyadic B rI : ℝ) : ℂ) / ((dyadic B rI : ℂ) * (‖z‖ : ℂ))) := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hrI_pos.ne', Complex.ofReal_ne_zero.mpr hz_pos.ne']
    rw [hdiff, norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hrI_pos, abs_of_pos hz_pos, abs_sub_comm]
    have hcancel : ‖z‖ * (|dyadic B rI - ‖z‖| / (dyadic B rI * ‖z‖)) = |dyadic B rI - ‖z‖| / dyadic B rI := by
      field_simp [hz_pos.ne', hrI_pos.ne']
    rw [hcancel]
    calc |dyadic B rI - ‖z‖| / dyadic B rI ≤ (3 * εB) / (1 / 2) :=
          div_le_div₀ (by positivity) hrI_err (by norm_num) hrI_lo
      _ = 6 * εB := by ring
  have htri : decodeFiniteEntry B (fpcDivRealC B z_hat rI).val - z / (‖z‖ : ℂ) =
      (decodeFiniteEntry B (fpcDivRealC B z_hat rI).val - z / (dyadic B rI : ℂ)) +
      (z / (dyadic B rI : ℂ) - z / (‖z‖ : ℂ)) := by ring
  dsimp only
  rw [htri]
  exact (norm_add_le _ _).trans (by linarith only [h1, h2, hεB0])

/-- Step-counted extraction of `N` diagonal 2-level gates from an almost-diagonal `D_hat` (`2 ≤ N`). -/
def fpDiagDecompAuxC {N : ℕ} (hN : 2 ≤ N) (B : ℕ) (D_hat : Matrix (Fin N) (Fin N) FPC) :
    (k : ℕ) → k ≤ N → SynthComp (List (FPTwoLevel N))
  | 0, _ => SynthComp.pure []
  | k + 1, hk =>
      (fpDiagDecompAuxC hN B D_hat k (Nat.le_of_succ_le hk)).bind fun rest =>
      (fpNormUnitC B (D_hat ⟨k, hk⟩ ⟨k, hk⟩)).bind fun u_k =>
      let tl : FPTwoLevel N :=
        if hk0 : k = 0 then
          ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega,
            !![u_k, fpcZero; fpcZero, fpcOne B]⟩
        else
          ⟨⟨0, by omega⟩, ⟨k, hk⟩, fun h => hk0 (congrArg Fin.val h).symm,
            !![fpcOne B, fpcZero; fpcZero, u_k]⟩
      SynthComp.pure (rest ++ [tl])

/-- Exact accuracy of `fpDiagDecompAuxC`: for `2 ≤ N`, the `N` diagonal 2-level gates approximate
    exact unit-diagonal gates whose product is `Matrix.diagonal θ'` with
    `‖Matrix.diagonal θ' - D‖_entry ≤ τ + 2 * η` and pure `B_work` gate error `≤ 16 * 2^{-B}`! -/
lemma fpDiagDecompC_spec {N : ℕ} (hN : 2 ≤ N) {B : ℕ}
    {D_hat : Matrix (Fin N) (Fin N) FPC} {D : Matrix (Fin N) (Fin N) ℂ} {τ η : ℝ}
    (hD : D ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hB : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 256)
    (hτ0 : 0 ≤ τ) (hη0 : 0 ≤ η)
    (hNτ : (N : ℝ) * τ ≤ 1 / 16) (hη_le : η ≤ 1 / 16)
    (hoff : ∀ r c : Fin N, r ≠ c → ‖D r c‖ ≤ τ)
    (hdiag : ∀ k : Fin N, ‖decodeFiniteEntry B (D_hat k k) - D k k‖ ≤ η) :
    let l_fp := (fpDiagDecompAuxC hN B D_hat N (le_refl N)).val
    ∃ (l_ex : List (TwoLevelSpec (Fin N))) (θ' : Fin N → ℂ),
      l_fp.length = N ∧
      (fpDiagDecompAuxC hN B D_hat N (le_refl N)).steps ≤ 300 * N * (B + 16) ^ 2 ∧
      List.Forall₂ (FPTwoLevelApprox B (16 * (2 : ℝ) ^ (-(B : ℝ)))) l_fp l_ex ∧
      evalTwoLevelList l_ex = Matrix.diagonal θ' ∧
      (∀ r c : Fin N, ‖Matrix.diagonal θ' r c - D r c‖ ≤ τ + 2 * η) := by
  have hDhD : Dᴴ * D = 1 := Matrix.mem_unitaryGroup_iff'.mp hD
  have hcol_sum : ∀ k : Fin N, ∑ r : Fin N, ‖D r k‖ ^ 2 = 1 := fun k => by
    have hkk := congrArg Complex.re (congrFun₂ hDhD k k)
    rw [Matrix.mul_apply, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at hkk
    rw [← hkk]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hD_diag_norm : ∀ k : Fin N, ‖D k k‖ ≤ 1 ∧ 1 - ‖D k k‖ ≤ τ := fun k => by
    have h1 := hcol_sum k
    have hsplit : ∑ r : Fin N, ‖D r k‖ ^ 2 = ‖D k k‖ ^ 2 + ∑ r ∈ Finset.univ.erase k, ‖D r k‖ ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
    have her : ∑ r ∈ Finset.univ.erase k, ‖D r k‖ ^ 2 ≤ (N : ℝ) * τ ^ 2 := by
      have hcard : ((Finset.univ.erase k).card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.card_le_univ _).trans (by simp)
      calc ∑ r ∈ Finset.univ.erase k, ‖D r k‖ ^ 2
          ≤ ∑ _r ∈ Finset.univ.erase k, τ ^ 2 :=
            Finset.sum_le_sum fun r hr => pow_le_pow_left₀ (norm_nonneg _) (hoff r k (Finset.mem_erase.mp hr).1) 2
        _ = ((Finset.univ.erase k).card : ℝ) * τ ^ 2 := by simp
        _ ≤ (N : ℝ) * τ ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg τ)
    have hle1 : ‖D k k‖ ≤ 1 := by
      have hnn := Finset.sum_nonneg (s := Finset.univ.erase k) fun r _ => sq_nonneg ‖D r k‖
      nlinarith only [h1, hsplit, hnn, norm_nonneg (D k k)]
    have h1m : 1 - ‖D k k‖ ≤ 1 - ‖D k k‖ ^ 2 := by nlinarith only [hle1, norm_nonneg (D k k)]
    have hNτ2 : (N : ℝ) * τ ^ 2 ≤ τ := by nlinarith only [hNτ, hτ0]
    exact ⟨hle1, by linarith only [h1m, h1, hsplit, her, hNτ2]⟩
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hτ_le : τ ≤ 1 / 32 := by nlinarith only [hNτ, hNge2, hτ0]
  have hDh_bounds : ∀ k : Fin N, (3 / 4 : ℝ) ≤ ‖decodeFiniteEntry B (D_hat k k)‖ ∧
      ‖decodeFiniteEntry B (D_hat k k)‖ ≤ 5 / 4 := fun k => by
    have hdiff := abs_norm_sub_norm_le (decodeFiniteEntry B (D_hat k k)) (D k k)
    have h1 := (hD_diag_norm k).1
    have h2 := (hD_diag_norm k).2
    have hd := hdiag k
    exact ⟨by linarith only [(abs_le.mp hdiff).1, h2, hτ_le, hη_le, hd],
           by linarith only [(abs_le.mp hdiff).2, h1, hη_le, hd]⟩
  let θ' : Fin N → ℂ := fun k =>
    decodeFiniteEntry B (D_hat k k) / (‖decodeFiniteEntry B (D_hat k k)‖ : ℂ)
  have hθ'_norm : ∀ k : Fin N, ‖θ' k‖ = 1 := fun k => by
    dsimp only [θ']
    have hpos : 0 < ‖decodeFiniteEntry B (D_hat k k)‖ := by linarith only [(hDh_bounds k).1]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_self hpos.ne']
  have hθ'_diag_u : ∀ (a b : ℂ), ‖a‖ = 1 → ‖b‖ = 1 →
      (!![a, 0; 0, b] : Matrix Qubit Qubit ℂ) ∈ Matrix.unitaryGroup Qubit ℂ := fun a b ha hb => by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext u v
    have ha1 : a * starRingEnd ℂ a = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; norm_num
    have hb1 : b * starRingEnd ℂ b = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hb]; norm_num
    fin_cases u <;> fin_cases v <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ha1, hb1]
  have haux : ∀ (m : ℕ) (hm : m ≤ N),
      ∃ l_ex : List (TwoLevelSpec (Fin N)),
        (fpDiagDecompAuxC hN B D_hat m hm).val.length = m ∧
        (fpDiagDecompAuxC hN B D_hat m hm).steps ≤ 300 * m * (B + 16) ^ 2 ∧
        List.Forall₂ (FPTwoLevelApprox B (16 * (2 : ℝ) ^ (-(B : ℝ))))
          (fpDiagDecompAuxC hN B D_hat m hm).val l_ex ∧
        evalTwoLevelList l_ex = Matrix.diagonal (fun idx : Fin N => if idx.val < m then θ' idx else 1) := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨[], by simp [fpDiagDecompAuxC], by simp [fpDiagDecompAuxC], List.Forall₂.nil, ?_⟩
        ext r c; simp [evalTwoLevelList, Matrix.diagonal_apply, Matrix.one_apply]
    | succ m ih =>
        intro hm
        obtain ⟨l1, hl1, hs1, hfa1, heval1⟩ := ih (Nat.le_of_succ_le hm)
        set k : Fin N := ⟨m, hm⟩
        have hnorm_u := fpNormUnitC_spec hB (hDh_bounds k).1 (hDh_bounds k).2
        by_cases hm0 : m = 0
        · subst hm0
          have hk0 : k = ⟨0, by omega⟩ := rfl
          let spec : TwoLevelSpec (Fin N) :=
            ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega,
              !![θ' ⟨0, by omega⟩, 0; 0, 1],
              hθ'_diag_u _ 1 (hθ'_norm _) (by norm_num)⟩
          refine ⟨l1 ++ [spec], ?_, ?_, ?_, ?_⟩
          · simp only [fpDiagDecompAuxC, SynthComp.bind_val, SynthComp.pure_val, List.length_append,
              List.length_singleton, List.length_nil]
          · simp only [fpDiagDecompAuxC, SynthComp.bind_steps, SynthComp.pure_steps, add_zero]
            have hu := fpNormUnitC_steps B (D_hat ⟨0, hm⟩ ⟨0, hm⟩)
            have : 300 * 1 * (B + 16) ^ 2 = 300 * (B + 16) ^ 2 := by ring
            omega
          · simp only [fpDiagDecompAuxC, SynthComp.bind_val, SynthComp.pure_val, ↓reduceDIte]
            refine forall₂_append_of hfa1 (List.Forall₂.cons ⟨rfl, rfl, fun u v => ?_⟩ List.Forall₂.nil)
            fin_cases u <;> fin_cases v
            · simpa [spec, θ', hk0] using hnorm_u
            · simp [spec, decodeFiniteEntry_zero]
            · simp [spec, decodeFiniteEntry_zero]
            · simp [spec, decodeFiniteEntry_one]
          · rw [evalTwoLevelList_append, heval1]
            simp only [evalTwoLevelList, Matrix.mul_one, spec]
            ext r c
            rw [Matrix.diagonal_mul]
            simp only [Matrix.diagonal_apply, twoLevelUnitary, Nat.not_lt_zero, ↓reduceIte, one_mul]
            by_cases hrc : r = c
            · subst hrc
              by_cases hr0 : r = ⟨0, by omega⟩
              · subst hr0; simp
              · have hr0' : ¬ (r.val < 1) := fun h => hr0 (Fin.ext (by dsimp; omega))
                by_cases hr1 : r = ⟨1, by omega⟩ <;> simp [hr0, hr0', hr1]
            · split_ifs <;> simp_all
        · let spec : TwoLevelSpec (Fin N) :=
            ⟨⟨0, by omega⟩, ⟨m, hm⟩, fun h => hm0 (congrArg Fin.val h).symm,
              !![1, 0; 0, θ' ⟨m, hm⟩], hθ'_diag_u 1 _ (by norm_num) (hθ'_norm _)⟩
          refine ⟨l1 ++ [spec], ?_, ?_, ?_, ?_⟩
          · simp only [fpDiagDecompAuxC, SynthComp.bind_val, SynthComp.pure_val, List.length_append,
              List.length_singleton]; omega
          · simp only [fpDiagDecompAuxC, SynthComp.bind_steps, SynthComp.pure_steps, add_zero]
            have hu := fpNormUnitC_steps B (D_hat ⟨m, hm⟩ ⟨m, hm⟩)
            have : 300 * (m + 1) * (B + 16) ^ 2 = 300 * m * (B + 16) ^ 2 + 300 * (B + 16) ^ 2 := by ring
            omega
          · simp only [fpDiagDecompAuxC, SynthComp.bind_val, SynthComp.pure_val, hm0, ↓reduceDIte]
            refine forall₂_append_of hfa1 (List.Forall₂.cons ⟨rfl, rfl, fun u v => ?_⟩ List.Forall₂.nil)
            fin_cases u <;> fin_cases v
            · simp [spec, decodeFiniteEntry_one]
            · simp [spec, decodeFiniteEntry_zero]
            · simp [spec, decodeFiniteEntry_zero]
            · simpa [spec, θ', k] using hnorm_u
          · rw [evalTwoLevelList_append, heval1]
            simp only [evalTwoLevelList, Matrix.mul_one, spec]
            ext r c
            rw [Matrix.diagonal_mul]
            simp only [Matrix.diagonal_apply, twoLevelUnitary]
            by_cases hrc : r = c
            · subst hrc
              by_cases hrm : r = ⟨m, hm⟩
              · subst hrm; simp [hm0]
              · have hiff : r.val < m + 1 ↔ r.val < m := by
                  have : r.val ≠ m := fun h => hrm (Fin.ext (by dsimp; omega))
                  omega
                by_cases hr0 : r = ⟨0, by omega⟩ <;> simp [hrm, hr0, hiff, Nat.pos_of_ne_zero hm0]
            · split_ifs <;> simp_all
  obtain ⟨l_ex, hlen, hst, hfa, heval⟩ := haux N (le_refl N)
  refine ⟨l_ex, θ', hlen, hst, hfa, ?_, ?_⟩
  · rw [heval]; congr 1; funext idx; simp [idx.isLt]
  · intro r c
    by_cases hrc : r = c
    · subst hrc
      simp only [Matrix.diagonal_apply_eq]
      set z := decodeFiniteEntry B (D_hat r r)
      have hz_pos : 0 < ‖z‖ := by linarith only [(hDh_bounds r).1]
      have h1 : ‖z / (‖z‖ : ℂ) - z‖ = |1 - ‖z‖| := by
        have hrew : z / (‖z‖ : ℂ) - z = (((1 - ‖z‖) / ‖z‖ : ℝ) : ℂ) * z := by
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne']
        rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hz_pos]
        field_simp [hz_pos.ne']
      have h2 : |1 - ‖z‖| ≤ (1 - ‖D r r‖) + ‖z - D r r‖ := by
        have hdiff := abs_norm_sub_norm_le z (D r r)
        have htri : 1 - ‖z‖ = (1 - ‖D r r‖) + (‖D r r‖ - ‖z‖) := by ring
        rw [htri]
        have h1m0 : 0 ≤ 1 - ‖D r r‖ := by linarith only [(hD_diag_norm r).1]
        calc |1 - ‖D r r‖ + (‖D r r‖ - ‖z‖)|
            ≤ |1 - ‖D r r‖| + |‖D r r‖ - ‖z‖| := abs_add_le _ _
          _ = (1 - ‖D r r‖) + |‖z‖ - ‖D r r‖| := by rw [abs_of_nonneg h1m0, abs_sub_comm]
          _ ≤ (1 - ‖D r r‖) + ‖z - D r r‖ := by linarith only [hdiff]
      have htri : θ' r - D r r = (z / (‖z‖ : ℂ) - z) + (z - D r r) := by dsimp only [θ', z]; ring
      rw [htri]
      exact (norm_add_le _ _).trans (by linarith only [h1, h2, (hD_diag_norm r).2, hdiag r])
    · simp only [Matrix.diagonal_apply_ne _ hrc, zero_sub, norm_neg]
      exact (hoff r c hrc).trans (by linarith only [hη0])

/-- Step-counted full fixed-point Givens + diagonal 2-level decomposition of an `N × N` matrix (`2 ≤ N`). -/
def fpGivensDecompC {N : ℕ} (hN : 2 ≤ N) (B B_cut : ℕ) (M_hat : Matrix (Fin N) (Fin N) FPC) :
    SynthComp (List (FPTwoLevel N)) :=
  (fpGivensOuterC B B_cut N (le_refl N) M_hat).bind fun res =>
  (fpDiagDecompAuxC hN B res.2 N (le_refl N)).bind fun diagList =>
  SynthComp.pure (res.1 ++ diagList)

lemma fpGivensDecompC_len_steps {N : ℕ} (hN : 2 ≤ N) (B B_cut : ℕ)
    (M_hat : Matrix (Fin N) (Fin N) FPC) :
    (fpGivensDecompC hN B B_cut M_hat).val.length ≤ N ^ 2 + N ∧
    (fpGivensDecompC hN B B_cut M_hat).steps ≤
      (N ^ 2 * (600 * N + 2000) + 300 * N) * (B + 16) ^ 2 := by
  have hcol_bd : ∀ (j : Fin N) (m : ℕ) (hm : m ≤ N) (A : Matrix (Fin N) (Fin N) FPC),
      (fpGivensColAuxC B B_cut j m hm A).val.1.length ≤ m ∧
      (fpGivensColAuxC B B_cut j m hm A).steps ≤ m * (600 * N + 2000) * (B + 16) ^ 2 := by
    intro j m
    induction m with
    | zero => intro _ _; simp [fpGivensColAuxC]
    | succ m ih =>
        intro hm A
        obtain ⟨hl, hs⟩ := ih (Nat.le_of_succ_le hm) A
        simp only [fpGivensColAuxC]
        split_ifs with hji
        · simp only [SynthComp.bind_val, SynthComp.bind_steps, SynthComp.pure_val, SynthComp.pure_steps,
            List.length_append, List.length_singleton, add_zero]
          have hst := fpGivensStepC_steps B B_cut j ⟨m, hm⟩ (ne_of_lt hji)
            (fpGivensColAuxC B B_cut j m (Nat.le_of_succ_le hm) A).val.2
          have hmul : (m + 1) * (600 * N + 2000) * (B + 16) ^ 2 =
              m * (600 * N + 2000) * (B + 16) ^ 2 + (600 * N + 2000) * (B + 16) ^ 2 := by ring
          omega
        · simp only [SynthComp.bind_val, SynthComp.bind_steps, SynthComp.pure_val, SynthComp.pure_steps, add_zero]
          refine ⟨by omega, hs.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ m)))⟩
  have hout_bd : ∀ (k : ℕ) (hk : k ≤ N) (A : Matrix (Fin N) (Fin N) FPC),
      (fpGivensOuterC B B_cut k hk A).val.1.length ≤ k * N ∧
      (fpGivensOuterC B B_cut k hk A).steps ≤ k * N * (600 * N + 2000) * (B + 16) ^ 2 := by
    intro k
    induction k with
    | zero => intro _ _; simp [fpGivensOuterC]
    | succ k ih =>
        intro hk A
        obtain ⟨hl1, hs1⟩ := ih (Nat.le_of_succ_le hk) A
        obtain ⟨hl2, hs2⟩ := hcol_bd ⟨k, hk⟩ N (le_refl N) (fpGivensOuterC B B_cut k _ A).val.2
        simp only [fpGivensOuterC, SynthComp.bind_val, SynthComp.bind_steps, SynthComp.pure_val,
          SynthComp.pure_steps, List.length_append, add_zero]
        have h1 : (k + 1) * N = k * N + N := by ring
        have h2 : (k + 1) * N * (600 * N + 2000) * (B + 16) ^ 2 =
            k * N * (600 * N + 2000) * (B + 16) ^ 2 + N * (600 * N + 2000) * (B + 16) ^ 2 := by ring
        omega
  have hdiag_bd : ∀ (m : ℕ) (hm : m ≤ N) (A : Matrix (Fin N) (Fin N) FPC),
      (fpDiagDecompAuxC hN B A m hm).val.length = m ∧
      (fpDiagDecompAuxC hN B A m hm).steps ≤ 300 * m * (B + 16) ^ 2 := by
    intro m
    induction m with
    | zero => intro _ _; simp [fpDiagDecompAuxC]
    | succ m ih =>
        intro hm A
        obtain ⟨hl, hs⟩ := ih (Nat.le_of_succ_le hm) A
        simp only [fpDiagDecompAuxC, SynthComp.bind_val, SynthComp.bind_steps, SynthComp.pure_val,
          SynthComp.pure_steps, List.length_append, List.length_singleton, add_zero]
        have hu := fpNormUnitC_steps B (A ⟨m, hm⟩ ⟨m, hm⟩)
        have hmul : 300 * (m + 1) * (B + 16) ^ 2 = 300 * m * (B + 16) ^ 2 + 300 * (B + 16) ^ 2 := by ring
        omega
  obtain ⟨hl1, hs1⟩ := hout_bd N (le_refl N) M_hat
  obtain ⟨hl2, hs2⟩ := hdiag_bd N (le_refl N) (fpGivensOuterC B B_cut N (le_refl N) M_hat).val.2
  unfold fpGivensDecompC
  simp only [SynthComp.bind_val, SynthComp.bind_steps, SynthComp.pure_val, SynthComp.pure_steps,
    List.length_append, add_zero]
  have hN2 : N * N = N ^ 2 := (sq N).symm
  refine ⟨by omega, ?_⟩
  nlinarith only [hs1, hs2, hN2]

end FixedPointGivens

/-! ## Section 3: Uniform Finite-Input Multi-Qubit Synthesis, Lemma G.1, & Regressions -/

section UniformFiniteSynthesis

/-- Entry bit precision `O(p)` (for fixed `q`) sufficient for uniform finite-input synthesis. -/
def finiteEntryBits (q p : ℕ) : ℕ := p + 8 * q + 32

/-- Internal Givens sub-diagonal cutoff precision `B_cut_g`. -/
def finiteGivensCutBits (q p : ℕ) : ℕ := p + 4 * q + 16

/-- Internal Barenco 4.3 cutoff precision `B_cut_43`. -/
def finiteBarencoCutBits (q p : ℕ) : ℕ := p + 6 * q + 24

/-- Per-elementary-gate single-qubit synthesis precision `p_gate`. -/
def finiteGatePrecBits (q p : ℕ) : ℕ := p + 6 * q + 16

/-- Internal working fixed-point precision `B_work = O(p + q)` (strictly linear!). -/
noncomputable def finiteWorkBits (q p : ℕ) : ℕ :=
  650 * finiteGatePrecBits q p + 2 * finiteBarencoCutBits q p +
    2 * finiteGivensCutBits q p + 24 * q + fpSU2NetBits + 128

/-- Step-counted rescaling of a `b`-bit `FiniteEntryMat q b` into a `B`-bit fixed-point
    matrix indexed by `Fin (2 ^ q)` via `finQubitEquiv q`. -/
def fpRescaleMatC (q b B : ℕ) (U_hat : FiniteEntryMat q b) :
    SynthComp (Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) FPC) :=
  let reC : Fin (2 ^ q) → Fin (2 ^ q) → SynthComp ℤ :=
    fun r c => fpClampShiftC b B (U_hat (finQubitEquiv q r) (finQubitEquiv q c)).1
  let imC : Fin (2 ^ q) → Fin (2 ^ q) → SynthComp ℤ :=
    fun r c => fpClampShiftC b B (U_hat (finQubitEquiv q r) (finQubitEquiv q c)).2
  ⟨Matrix.of fun r c => ((reC r c).val, (imC r c).val),
   ∑ r : Fin (2 ^ q), ∑ c : Fin (2 ^ q), ((reC r c).steps + (imC r c).steps)⟩

lemma fpRescaleMatC_steps (q b B : ℕ) (U_hat : FiniteEntryMat q b) :
    (fpRescaleMatC q b B U_hat).steps = 32 * (2 ^ q) ^ 2 * (B + 16) := by
  dsimp only [fpRescaleMatC, fpClampShiftC]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

private lemma fpClampShiftC_exact {b B : ℕ} (hbB : b ≤ B) {a : ℤ}
    (hlo : -(2 : ℝ) ≤ dyadic b a) (hhi : dyadic b a ≤ 2) :
    dyadic B (fpClampShiftC b B a).val = dyadic b a := by
  have hcap_lo : -(2 * (2 : ℤ) ^ b) ≤ a := by
    have h1 : (-(2 * (2 : ℤ) ^ b) : ℝ) ≤ (a : ℝ) := by
      have hinv := two_rpow_neg_mul_two_pow b
      dsimp only [dyadic] at hlo
      have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ b)
      have hassoc : (2 : ℝ) ^ b * ((a : ℝ) * (2 : ℝ) ^ (-(b : ℝ))) =
          (a : ℝ) * ((2 : ℝ) ^ b * (2 : ℝ) ^ (-(b : ℝ))) := by ring
      rw [hassoc, hinv, mul_one] at hmul
      push_cast; linarith only [hmul]
    exact_mod_cast h1
  have hcap_hi : a ≤ 2 * (2 : ℤ) ^ b := by
    have h1 : (a : ℝ) ≤ (2 * (2 : ℤ) ^ b : ℝ) := by
      have hinv := two_rpow_neg_mul_two_pow b
      dsimp only [dyadic] at hhi
      have hmul := mul_le_mul_of_nonneg_left hhi (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ b)
      have hassoc : (2 : ℝ) ^ b * ((a : ℝ) * (2 : ℝ) ^ (-(b : ℝ))) =
          (a : ℝ) * ((2 : ℝ) ^ b * (2 : ℝ) ^ (-(b : ℝ))) := by ring
      rw [hassoc, hinv, mul_one] at hmul
      push_cast; linarith only [hmul]
    exact_mod_cast h1
  have hclamp : max (-(2 * (2 : ℤ) ^ b)) (min (2 * (2 : ℤ) ^ b) a) = a := by
    rw [min_eq_right hcap_hi, max_eq_right hcap_lo]
  dsimp only [fpClampShiftC, dyadic]
  rw [hclamp]
  push_cast
  rw [mul_assoc, ← Real.rpow_natCast (2 : ℝ) (B - b), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 2
  have hsub : ((B - b : ℕ) : ℝ) = (B : ℝ) - (b : ℝ) := Nat.cast_sub hbB
  linarith only [hsub]

/-- Step-counted compilation of a list of fixed-point 2-level gates on `Fin (2 ^ q)`
    to `List (FPElemGate q)` via `finQubitEquiv q` and `fpTwoLevelToElemC`. -/
def fpTwoLevelListToElemC (q B B_cut : ℕ) :
    List (FPTwoLevel (2 ^ q)) → SynthComp (List (FPElemGate q))
  | [] => SynthComp.pure []
  | tl :: rest =>
      (fpTwoLevelToElemC B B_cut (finQubitEquiv q tl.a) (finQubitEquiv q tl.b) tl.V_hat).bind fun w_hd =>
      (fpTwoLevelListToElemC q B B_cut rest).bind fun w_tl =>
      ⟨w_hd ++ w_tl, w_hd.length + 1⟩

private lemma fpTwoLevelListToElemC_len_steps {q : ℕ} (hq : 1 ≤ q) (B B_cut : ℕ)
    (l : List (FPTwoLevel (2 ^ q))) :
    (fpTwoLevelListToElemC q B B_cut l).val.length ≤ l.length * (10 * 3 ^ q) ∧
    (fpTwoLevelListToElemC q B B_cut l).steps ≤ l.length * (20012 * 3 ^ q * (B + 16) ^ 2) := by
  induction l with
  | nil => simp [fpTwoLevelListToElemC]
  | cons tl rest ih =>
      obtain ⟨hl_tl, hs_tl⟩ := ih
      obtain ⟨hl_hd, hs_hd⟩ := fpTwoLevelToElemC_len_steps hq B B_cut
        (finQubitEquiv q tl.a) (finQubitEquiv q tl.b) tl.V_hat
      simp only [fpTwoLevelListToElemC, SynthComp.bind_val, SynthComp.bind_steps,
        List.length_append, List.length_cons]
      have hB16 : 1 ≤ B + 16 := by omega
      have hB2 : 1 ≤ (B + 16) ^ 2 := by nlinarith only [hB16]
      have h3q : 1 ≤ 3 ^ q := Nat.one_le_pow q 3 (by norm_num)
      refine ⟨?_, ?_⟩
      · rw [Nat.add_mul, one_mul]; omega
      · rw [Nat.add_mul, one_mul]
        have hstep_hd : (fpTwoLevelToElemC B B_cut (finQubitEquiv q tl.a) (finQubitEquiv q tl.b) tl.V_hat).steps +
            ((fpTwoLevelToElemC B B_cut (finQubitEquiv q tl.a) (finQubitEquiv q tl.b) tl.V_hat).val.length + 1) ≤
            20012 * 3 ^ q * (B + 16) ^ 2 := by
          have h10 : 10 * 3 ^ q + 1 ≤ 12 * 3 ^ q * (B + 16) ^ 2 := by nlinarith only [hB2, h3q]
          have h20012 : 20000 * 3 ^ q * (B + 16) ^ 2 + 12 * 3 ^ q * (B + 16) ^ 2 =
              20012 * 3 ^ q * (B + 16) ^ 2 := by ring
          omega
        omega

private lemma reindex_twoLevelUnitary {d₁ d₂ : Type} [DecidableEq d₁] [DecidableEq d₂]
    (e : d₁ ≃ d₂) (a b : d₁) (hab : a ≠ b) (V : Matrix Qubit Qubit ℂ) :
    Matrix.reindex e e (twoLevelUnitary a b hab V) =
      twoLevelUnitary (e a) (e b) (e.injective.ne hab) V := by
  ext x y
  simp [Matrix.reindex_apply, twoLevelUnitary, e.symm_apply_eq]

private lemma fpTwoLevelListToElemC_spec {q : ℕ} (hq : 1 ≤ q) {B B_cut : ℕ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hBcut1 : 4 ≤ B_cut) (hcut_B : B_cut ≤ B)
    (hsmall : (2 : ℝ) ^ ((22 * q : ℕ) : ℝ) * (δ + (2 : ℝ) ^ (-(B : ℝ))) ≤
      (2 : ℝ) ^ (-((2 * B_cut + 24 : ℕ) : ℝ)))
    {l_fp : List (FPTwoLevel (2 ^ q))} {l_ex : List (TwoLevelSpec (Fin (2 ^ q)))}
    (hfa : List.Forall₂ (FPTwoLevelApprox B δ) l_fp l_ex) :
    ∃ w_ex : List (ElemGate q),
      List.Forall₂
        (FPElemGateApprox B ((2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) *
          (2 : ℝ) ^ ((22 * q : ℕ) : ℝ) * (δ + (2 : ℝ) ^ (-(B : ℝ)))))
        (fpTwoLevelListToElemC q B B_cut l_fp).val w_ex ∧
      ‖evalElemWord w_ex - Matrix.reindex (finQubitEquiv q) (finQubitEquiv q) (evalTwoLevelList l_ex)‖ ≤
        (l_fp.length : ℝ) * (16 * (3 : ℝ) ^ q * (2 : ℝ) ^ (-(B_cut : ℝ))) := by
  induction hfa with
  | nil =>
      refine ⟨[], List.Forall₂.nil, ?_⟩
      have h1 : Matrix.reindex (finQubitEquiv q) (finQubitEquiv q) (1 : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ) = 1 := by
        ext x y; simp [Matrix.reindex_apply, Matrix.one_apply, (finQubitEquiv q).symm.injective.eq_iff]
      simp [evalElemWord, evalTwoLevelList, h1]
  | cons hhead htail ih =>
      rename_i gf ge rest_fp rest_ex
      obtain ⟨w_tl_ex, hfa_tl, herr_tl⟩ := ih
      rcases hhead with ⟨ha_eq, hb_eq, hV_approx⟩
      have hab_q : finQubitEquiv q gf.a ≠ finQubitEquiv q gf.b := (finQubitEquiv q).injective.ne gf.hab
      obtain ⟨w_hd_ex, hfa_hd, herr_hd⟩ :=
        fpTwoLevelToElemC_spec hq hab_q ge.hV hδ0 hBcut1 hcut_B hsmall hV_approx
      refine ⟨w_hd_ex ++ w_tl_ex, ?_, ?_⟩
      · simp only [fpTwoLevelListToElemC, SynthComp.bind_val]
        exact forall₂_append_of hfa_hd hfa_tl
      · simp only [evalElemWord_append, evalTwoLevelList, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hrmul : Matrix.reindex (finQubitEquiv q) (finQubitEquiv q)
              (twoLevelUnitary ge.a ge.b ge.hab ge.V * evalTwoLevelList rest_ex) =
            twoLevelUnitary (finQubitEquiv q gf.a) (finQubitEquiv q gf.b) hab_q ge.V *
              Matrix.reindex (finQubitEquiv q) (finQubitEquiv q) (evalTwoLevelList rest_ex) := by
          rw [Matrix.reindex_apply, ← Matrix.submatrix_mul_equiv (e₂ := (finQubitEquiv q).symm),
            ← Matrix.reindex_apply, ← Matrix.reindex_apply, reindex_twoLevelUnitary]
          congr 2
          · exact congrArg (finQubitEquiv q) ha_eq.symm
          · exact congrArg (finQubitEquiv q) hb_eq.symm
        rw [hrmul]
        have hU_tl : Matrix.reindex (finQubitEquiv q) (finQubitEquiv q) (evalTwoLevelList rest_ex) ∈
            Matrix.unitaryGroup (Fin q → Qubit) ℂ := by
          have hu := Matrix.mem_unitaryGroup_iff.mp (evalTwoLevelList_mem_unitary rest_ex)
          rw [Matrix.star_eq_conjTranspose] at hu
          rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.reindex_apply,
            Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hu]
          ext x y; simp [Matrix.one_apply, (finQubitEquiv q).symm.injective.eq_iff]
        have htel := unitary_mul_sub_l2_opNorm_le (evalElemWord_mem_unitary w_hd_ex) hU_tl
          (B₁ := twoLevelUnitary (finQubitEquiv q gf.a) (finQubitEquiv q gf.b) hab_q ge.V)
          (A₂ := evalElemWord w_tl_ex)
        linarith only [htel, herr_hd, herr_tl]

/-- **ONE Deterministic Uniform Multi-Qubit Clifford+T Synthesis Algorithm (`finiteSynthComp`):**
    Takes ONLY `(q, p, U_hat)` (where `U_hat : FiniteEntryMat q (finiteEntryBits q p)` is a finite
    dyadic integer matrix — NEVER the exact complex unitary `U`!) and computes a genuine
    `List (CliffordTGate q)` (0 extra ancillas!) together with its genuine accumulated elementary
    bit-operation count `steps`. -/
noncomputable def finiteSynthComp (q p : ℕ)
    (U_hat : FiniteEntryMat q (finiteEntryBits q p)) : SynthComp (List (CliffordTGate q)) :=
  if hq : 1 ≤ q then
    let b := finiteEntryBits q p
    let B_g := finiteGivensCutBits q p
    let B_43 := finiteBarencoCutBits q p
    let p_g := finiteGatePrecBits q p
    let B := finiteWorkBits q p
    have hN : 2 ≤ 2 ^ q := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
    (fpRescaleMatC q b B U_hat).bind fun M_hat =>
    (fpGivensDecompC hN B B_g M_hat).bind fun l_2L =>
    (fpTwoLevelListToElemC q B B_43 l_2L).bind fun w_fp =>
    fpCompileElemWordC p_g B w_fp
  else
    ⟨[], 1⟩

/-- The synthesized Clifford+T word (depending ONLY on `(q, p, U_hat)`). -/
noncomputable def finiteSynth (q p : ℕ) (U_hat : FiniteEntryMat q (finiteEntryBits q p)) :
    List (CliffordTGate q) :=
  (finiteSynthComp q p U_hat).val

/-- The genuine elementary bit-operation step count of `finiteSynthComp q p U_hat`. -/
noncomputable def finiteSynthSteps (q p : ℕ) (U_hat : FiniteEntryMat q (finiteEntryBits q p)) : ℕ :=
  (finiteSynthComp q p U_hat).steps

/-- Explicit uniform upper bound on Clifford+T gate count (independent of `U_hat` and `U`). -/
noncomputable def finiteGateCount (q p : ℕ) : ℕ :=
  ((2 ^ q) ^ 2 + 2 ^ q) * (10 * 3 ^ q) * (fpSU2BaseConst * (finiteGatePrecBits q p) ^ 4 + 6)

/-- Explicit uniform upper bound on classical deterministic bit operations (independent of `U_hat` and `U`). -/
noncomputable def finiteBitOps (q p : ℕ) : ℕ :=
  let N := 2 ^ q
  let B := finiteWorkBits q p
  let p_g := finiteGatePrecBits q p
  let L_2L := N ^ 2 + N
  let L_elem := L_2L * (10 * 3 ^ q)
  32 * N ^ 2 * (B + 16) +
    (N ^ 2 * (600 * N + 2000) + 300 * N) * (B + 16) ^ 2 +
    L_2L * (20012 * 3 ^ q * (B + 16) ^ 2) +
    L_elem * (fpSU2StepConst * p_g ^ 4 * (B + 16) ^ 2 + 2 * (fpSU2BaseConst * p_g ^ 4 + 6) + 8) + 1

/-- Universal polynomial exponent (`deg = 10`) for `finiteGateCount`, `finiteEntryBits`, `finiteBitOps`. -/
def finitePolyDeg : ℕ := 10

/-- Universal polynomial constant prefactor for `finiteGateCount`, `finiteEntryBits`, `finiteBitOps`. -/
noncomputable def finiteConstC : ℝ :=
  (10 : ℝ) ^ (16 : ℕ) * ((fpSU2StepConst + fpSU2BaseConst + fpSU2NetBits + 1 : ℕ) : ℝ) ^ 3

lemma finiteConstC_pos : 0 < finiteConstC := by
  dsimp only [finiteConstC]; positivity

private lemma nat_le_two_pow (q : ℕ) : q ≤ 2 ^ q :=
  (Nat.lt_two_pow_self (n := q)).le

lemma finiteEntryBits_linear (q p : ℕ) (hp : 1 ≤ p) :
    (finiteEntryBits q p : ℝ) ≤
      finiteConstC * ((2 ^ q : ℝ) ^ finitePolyDeg) * (p : ℝ) := by
  have hq : (q : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast nat_le_two_pow q
  have h2q1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
  have h2q_pow : (2 : ℝ) ^ q ≤ ((2 : ℝ) ^ q) ^ finitePolyDeg := by
    dsimp only [finitePolyDeg]
    calc (2 : ℝ) ^ q = ((2 : ℝ) ^ q) ^ 1 := (pow_one _).symm
      _ ≤ ((2 : ℝ) ^ q) ^ 10 := pow_le_pow_right₀ h2q1 (by norm_num)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hC : (41 : ℝ) ≤ finiteConstC := by
    dsimp only [finiteConstC]
    have h1 : (1 : ℝ) ≤ ((fpSU2StepConst + fpSU2BaseConst + fpSU2NetBits + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ fpSU2StepConst + fpSU2BaseConst + fpSU2NetBits + 1)
    have h3 : (1 : ℝ) ≤ ((fpSU2StepConst + fpSU2BaseConst + fpSU2NetBits + 1 : ℕ) : ℝ) ^ 3 :=
      one_le_pow₀ h1
    nlinarith only [h3]
  have hlin : (finiteEntryBits q p : ℝ) ≤ 41 * (2 : ℝ) ^ q * (p : ℝ) := by
    dsimp only [finiteEntryBits]; push_cast
    nlinarith only [hq, h2q1, hp1]
  have hstep : 41 * (2 : ℝ) ^ q * (p : ℝ) ≤ finiteConstC * ((2 : ℝ) ^ q) ^ finitePolyDeg * (p : ℝ) := by
    have h1 : 41 * (2 : ℝ) ^ q ≤ finiteConstC * ((2 : ℝ) ^ q) ^ finitePolyDeg :=
      mul_le_mul hC h2q_pow (by positivity) (by linarith only [hC])
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  simpa using hlin.trans hstep

lemma finiteGateCount_poly (q p : ℕ) (hp : 1 ≤ p) :
    (finiteGateCount q p : ℝ) ≤
      finiteConstC * ((2 ^ q : ℝ) ^ finitePolyDeg) * (p : ℝ) ^ finitePolyDeg := by
  have hq : (q : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast nat_le_two_pow q
  have h2q1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h3q : (3 : ℝ) ^ q ≤ ((2 : ℝ) ^ q) ^ 2 := by
    rw [← pow_mul, mul_comm q 2, pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) q
  have hpg : (finiteGatePrecBits q p : ℝ) ≤ 23 * (2 : ℝ) ^ q * (p : ℝ) := by
    dsimp only [finiteGatePrecBits]; push_cast; nlinarith only [hq, h2q1, hp1]
  have hpg4 : (finiteGatePrecBits q p : ℝ) ^ 4 ≤ 23 ^ 4 * ((2 : ℝ) ^ q) ^ 4 * (p : ℝ) ^ 4 := by
    calc (finiteGatePrecBits q p : ℝ) ^ 4
        ≤ (23 * (2 : ℝ) ^ q * (p : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hpg 4
      _ = 23 ^ 4 * ((2 : ℝ) ^ q) ^ 4 * (p : ℝ) ^ 4 := by ring
  set K : ℝ := ((fpSU2StepConst + fpSU2BaseConst + fpSU2NetBits + 1 : ℕ) : ℝ)
  have hK1 : 1 ≤ K := by dsimp only [K]; exact_mod_cast (by omega : 1 ≤ fpSU2StepConst + fpSU2BaseConst + fpSU2NetBits + 1)
  have hbase_le : (fpSU2BaseConst : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast (by omega : fpSU2BaseConst ≤ _)
  have hK_le3 : K ≤ K ^ 3 := by
    have hK2 : K ≤ K ^ 2 := by nlinarith only [hK1]
    nlinarith only [hK1, hK2]
  have h2q4 : (1 : ℝ) ≤ ((2 : ℝ) ^ q) ^ 4 * (p : ℝ) ^ 4 := by
    have ha : (1 : ℝ) ≤ ((2 : ℝ) ^ q) ^ 4 := one_le_pow₀ h2q1
    have hb : (1 : ℝ) ≤ (p : ℝ) ^ 4 := one_le_pow₀ hp1
    nlinarith only [ha, hb]
  have hinner : (fpSU2BaseConst : ℝ) * (finiteGatePrecBits q p : ℝ) ^ 4 + 6 ≤
      (23 ^ 4 + 6) * K * ((2 : ℝ) ^ q) ^ 4 * (p : ℝ) ^ 4 := by
    have hmul : (fpSU2BaseConst : ℝ) * (finiteGatePrecBits q p : ℝ) ^ 4 ≤
        K * (23 ^ 4 * ((2 : ℝ) ^ q) ^ 4 * (p : ℝ) ^ 4) :=
      mul_le_mul hbase_le hpg4 (by positivity) (by positivity)
    nlinarith only [hmul, hK1, h2q4]
  have hN : (((2 ^ q) ^ 2 + 2 ^ q : ℕ) : ℝ) ≤ 2 * ((2 : ℝ) ^ q) ^ 2 := by
    push_cast; nlinarith only [h2q1]
  have houter : (((2 ^ q) ^ 2 + 2 ^ q : ℕ) : ℝ) * (10 * (3 : ℝ) ^ q) ≤ 20 * ((2 : ℝ) ^ q) ^ 4 := by
    have hmul := mul_le_mul hN (mul_le_mul_of_nonneg_left h3q (by norm_num : (0 : ℝ) ≤ 10))
      (by positivity) (by positivity)
    calc _ ≤ (2 * ((2 : ℝ) ^ q) ^ 2) * (10 * ((2 : ℝ) ^ q) ^ 2) := hmul
      _ = 20 * ((2 : ℝ) ^ q) ^ 4 := by ring
  have h2q_8_10 : ((2 : ℝ) ^ q) ^ 8 ≤ ((2 : ℝ) ^ q) ^ 10 := pow_le_pow_right₀ h2q1 (by norm_num)
  have hp_4_10 : (p : ℝ) ^ 4 ≤ (p : ℝ) ^ 10 := pow_le_pow_right₀ hp1 (by norm_num)
  dsimp only [finiteGateCount, finiteConstC, finitePolyDeg]
  push_cast
  push_cast at houter
  have hprod := mul_le_mul houter hinner (by positivity) (by positivity)
  have hsimp : (20 * ((2 : ℝ) ^ q) ^ 4) * ((23 ^ 4 + 6) * K * ((2 : ℝ) ^ q) ^ 4 * (p : ℝ) ^ 4) =
      (20 * (23 ^ 4 + 6)) * K * (((2 : ℝ) ^ q) ^ 8 * (p : ℝ) ^ 4) := by ring
  have hdeg : ((2 : ℝ) ^ q) ^ 8 * (p : ℝ) ^ 4 ≤ ((2 : ℝ) ^ q) ^ 10 * (p : ℝ) ^ 10 :=
    mul_le_mul h2q_8_10 hp_4_10 (by positivity) (by positivity)
  have hconst : (20 * (23 ^ 4 + 6) : ℝ) * K ≤ (10 : ℝ) ^ (16 : ℕ) * K ^ 3 := by
    have hnum : (20 * (23 ^ 4 + 6) : ℝ) ≤ (10 : ℝ) ^ (16 : ℕ) := by norm_num
    exact mul_le_mul hnum hK_le3 (by positivity) (by positivity)
  have hfin := mul_le_mul hconst hdeg (by positivity) (by positivity)
  have hring : (10 : ℝ) ^ (16 : ℕ) * K ^ 3 * (((2 : ℝ) ^ q) ^ 10 * (p : ℝ) ^ 10) =
      (10 : ℝ) ^ (16 : ℕ) * K ^ 3 * ((2 : ℝ) ^ q) ^ 10 * (p : ℝ) ^ 10 := by ring
  have hKcast : (fpSU2StepConst : ℝ) + (fpSU2BaseConst : ℝ) + (fpSU2NetBits : ℝ) + 1 = K := by
    dsimp only [K]; push_cast; ring
  rw [hKcast]
  exact (hprod.trans_eq hsimp).trans (hfin.trans_eq hring)

lemma finiteBitOps_poly (q p : ℕ) (hp : 1 ≤ p) :
    (finiteBitOps q p : ℝ) ≤
      finiteConstC * ((2 ^ q : ℝ) ^ finitePolyDeg) * (p : ℝ) ^ finitePolyDeg := by
  have hq : (q : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast nat_le_two_pow q
  have h2q1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h3q : (3 : ℝ) ^ q ≤ ((2 : ℝ) ^ q) ^ 2 := by
    rw [← pow_mul, mul_comm q 2, pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) q
  set N : ℝ := (2 : ℝ) ^ q
  set K : ℝ := ((fpSU2StepConst + fpSU2BaseConst + fpSU2NetBits + 1 : ℕ) : ℝ)
  have hK1 : 1 ≤ K := by dsimp only [K]; exact_mod_cast (by omega : 1 ≤ fpSU2StepConst + fpSU2BaseConst + fpSU2NetBits + 1)
  have hstep_le : (fpSU2StepConst : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast (by omega : fpSU2StepConst ≤ _)
  have hbase_le : (fpSU2BaseConst : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast (by omega : fpSU2BaseConst ≤ _)
  have hnet_le : (fpSU2NetBits : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast (by omega : fpSU2NetBits ≤ _)
  have hpg : (finiteGatePrecBits q p : ℝ) ≤ 23 * N * (p : ℝ) := by
    dsimp only [finiteGatePrecBits]; push_cast; nlinarith only [hq, h2q1, hp1]
  have hB16 : ((finiteWorkBits q p + 16 : ℕ) : ℝ) ≤ 16000 * K * N * (p : ℝ) := by
    dsimp only [finiteWorkBits, finiteGatePrecBits, finiteBarencoCutBits, finiteGivensCutBits]
    push_cast
    have hqN : (q : ℝ) ≤ N := hq
    have hN1 : (1 : ℝ) ≤ N := h2q1
    have hNp1 : 1 ≤ N * (p : ℝ) := by nlinarith only [hN1, hp1]
    have hKNp : N * (p : ℝ) ≤ K * N * (p : ℝ) := by nlinarith only [hK1, hNp1]
    have hq_le : (q : ℝ) ≤ N * (p : ℝ) := by nlinarith only [hqN, hp1]
    have hp_le : (p : ℝ) ≤ N * (p : ℝ) := by nlinarith only [hN1, hp1]
    have hnet' : (fpSU2NetBits : ℝ) ≤ K * N * (p : ℝ) := by nlinarith only [hnet_le, hNp1, hK1]
    linarith only [hNp1, hKNp, hq_le, hp_le, hnet']
  have hB16_sq : ((finiteWorkBits q p + 16 : ℕ) : ℝ) ^ 2 ≤ 16000 ^ 2 * K ^ 2 * N ^ 2 * (p : ℝ) ^ 2 := by
    calc ((finiteWorkBits q p + 16 : ℕ) : ℝ) ^ 2
        ≤ (16000 * K * N * (p : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB16 2
      _ = 16000 ^ 2 * K ^ 2 * N ^ 2 * (p : ℝ) ^ 2 := by ring
  have hpg4 : (finiteGatePrecBits q p : ℝ) ^ 4 ≤ 23 ^ 4 * N ^ 4 * (p : ℝ) ^ 4 := by
    calc (finiteGatePrecBits q p : ℝ) ^ 4
        ≤ (23 * N * (p : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hpg 4
      _ = 23 ^ 4 * N ^ 4 * (p : ℝ) ^ 4 := by ring
  have hmono : ∀ a b : ℕ, a ≤ 10 → b ≤ 10 → N ^ a * (p : ℝ) ^ b ≤ N ^ 10 * (p : ℝ) ^ 10 := fun a b ha hb =>
    mul_le_mul (pow_le_pow_right₀ h2q1 ha) (pow_le_pow_right₀ hp1 hb) (by positivity) (by positivity)
  have hKpow : ∀ d : ℕ, d ≤ 3 → K ^ d ≤ K ^ 3 := fun d hd => pow_le_pow_right₀ hK1 hd
  set M : ℝ := K ^ 3 * (N ^ 10 * (p : ℝ) ^ 10)
  have hM1 : 1 ≤ M := by
    dsimp only [M]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2q1) (one_le_pow₀ hp1))
  -- Bound each of the 4 additive terms of `finiteBitOps q p` by a numeric constant times `M`
  have ht1 : 32 * N ^ 2 * ((finiteWorkBits q p + 16 : ℕ) : ℝ) ≤ 10 ^ 6 * M := by
    have h1 := mul_le_mul_of_nonneg_left hB16 (by positivity : (0 : ℝ) ≤ 32 * N ^ 2)
    have h2 : 32 * N ^ 2 * (16000 * K * N * (p : ℝ)) = (32 * 16000) * (K ^ 1 * (N ^ 3 * (p : ℝ) ^ 1)) := by ring
    have h3 : K ^ 1 * (N ^ 3 * (p : ℝ) ^ 1) ≤ M :=
      mul_le_mul (hKpow 1 (by norm_num)) (hmono 3 1 (by norm_num) (by norm_num)) (by positivity) (by positivity)
    linarith only [h1, h2, h3, hM1]
  have ht2 : (N ^ 2 * (600 * N + 2000) + 300 * N) * ((finiteWorkBits q p + 16 : ℕ) : ℝ) ^ 2 ≤ 10 ^ 13 * M := by
    have hN3 : N ^ 2 * (600 * N + 2000) + 300 * N ≤ 2900 * N ^ 3 := by nlinarith only [h2q1]
    have h1 := mul_le_mul hN3 hB16_sq (by positivity) (by positivity)
    have h2 : (2900 * N ^ 3) * (16000 ^ 2 * K ^ 2 * N ^ 2 * (p : ℝ) ^ 2) =
        (2900 * 16000 ^ 2) * (K ^ 2 * (N ^ 5 * (p : ℝ) ^ 2)) := by ring
    have h3 : K ^ 2 * (N ^ 5 * (p : ℝ) ^ 2) ≤ M :=
      mul_le_mul (hKpow 2 (by norm_num)) (hmono 5 2 (by norm_num) (by norm_num)) (by positivity) (by positivity)
    linarith only [h1, h2, h3, hM1]
  have ht3 : (N ^ 2 + N) * (20012 * (3 : ℝ) ^ q * ((finiteWorkBits q p + 16 : ℕ) : ℝ) ^ 2) ≤ 10 ^ 14 * M := by
    have hL : N ^ 2 + N ≤ 2 * N ^ 2 := by nlinarith only [h2q1]
    have hr : 20012 * (3 : ℝ) ^ q * ((finiteWorkBits q p + 16 : ℕ) : ℝ) ^ 2 ≤
        20012 * N ^ 2 * (16000 ^ 2 * K ^ 2 * N ^ 2 * (p : ℝ) ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h3q (by norm_num)) hB16_sq (by positivity) (by positivity)
    have h1 := mul_le_mul hL hr (by positivity) (by positivity)
    have h2 : (2 * N ^ 2) * (20012 * N ^ 2 * (16000 ^ 2 * K ^ 2 * N ^ 2 * (p : ℝ) ^ 2)) =
        (2 * 20012 * 16000 ^ 2) * (K ^ 2 * (N ^ 6 * (p : ℝ) ^ 2)) := by ring
    have h3 : K ^ 2 * (N ^ 6 * (p : ℝ) ^ 2) ≤ M :=
      mul_le_mul (hKpow 2 (by norm_num)) (hmono 6 2 (by norm_num) (by norm_num)) (by positivity) (by positivity)
    linarith only [h1, h2, h3, hM1]
  have ht4 : (N ^ 2 + N) * (10 * (3 : ℝ) ^ q) *
      ((fpSU2StepConst : ℝ) * (finiteGatePrecBits q p : ℝ) ^ 4 * ((finiteWorkBits q p + 16 : ℕ) : ℝ) ^ 2 +
        2 * ((fpSU2BaseConst : ℝ) * (finiteGatePrecBits q p : ℝ) ^ 4 + 6) + 8) ≤ 5 * 10 ^ 15 * M := by
    have hLe : (N ^ 2 + N) * (10 * (3 : ℝ) ^ q) ≤ 20 * N ^ 4 := by
      have h1 := mul_le_mul (show N ^ 2 + N ≤ 2 * N ^ 2 by nlinarith only [h2q1])
        (mul_le_mul_of_nonneg_left h3q (by norm_num : (0 : ℝ) ≤ 10)) (by positivity) (by positivity)
      calc _ ≤ (2 * N ^ 2) * (10 * N ^ 2) := h1
        _ = 20 * N ^ 4 := by ring
    have ha : (fpSU2StepConst : ℝ) * (finiteGatePrecBits q p : ℝ) ^ 4 * ((finiteWorkBits q p + 16 : ℕ) : ℝ) ^ 2 ≤
        (23 ^ 4 * 16000 ^ 2) * K ^ 3 * N ^ 6 * (p : ℝ) ^ 6 := by
      have h1 := mul_le_mul (mul_le_mul hstep_le hpg4 (by positivity) (by positivity)) hB16_sq (by positivity) (by positivity)
      calc _ ≤ (K * (23 ^ 4 * N ^ 4 * (p : ℝ) ^ 4)) * (16000 ^ 2 * K ^ 2 * N ^ 2 * (p : ℝ) ^ 2) := h1
        _ = (23 ^ 4 * 16000 ^ 2) * K ^ 3 * N ^ 6 * (p : ℝ) ^ 6 := by ring
    have hb : 2 * ((fpSU2BaseConst : ℝ) * (finiteGatePrecBits q p : ℝ) ^ 4 + 6) + 8 ≤
        (2 * 23 ^ 4 + 20) * K ^ 3 * N ^ 6 * (p : ℝ) ^ 6 := by
      have h1 := mul_le_mul hbase_le hpg4 (by positivity) (by positivity)
      have hK3 : K ≤ K ^ 3 := by
        have hK2 : K ≤ K ^ 2 := by nlinarith only [hK1]
        nlinarith only [hK1, hK2]
      have hN46 : N ^ 4 * (p : ℝ) ^ 4 ≤ N ^ 6 * (p : ℝ) ^ 6 :=
        mul_le_mul (pow_le_pow_right₀ h2q1 (by norm_num)) (pow_le_pow_right₀ hp1 (by norm_num)) (by positivity) (by positivity)
      have h1_6 : 1 ≤ K ^ 3 * N ^ 6 * (p : ℝ) ^ 6 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) (one_le_pow₀ h2q1))
          (one_le_pow₀ hp1)
      have hprod : K * (23 ^ 4 * N ^ 4 * (p : ℝ) ^ 4) ≤ 23 ^ 4 * K ^ 3 * N ^ 6 * (p : ℝ) ^ 6 := by
        have h2 := mul_le_mul hK3 hN46 (by positivity) (by positivity)
        linarith only [h2]
      linarith only [h1, hprod, h1_6]
    have hsum : (fpSU2StepConst : ℝ) * (finiteGatePrecBits q p : ℝ) ^ 4 * ((finiteWorkBits q p + 16 : ℕ) : ℝ) ^ 2 +
        2 * ((fpSU2BaseConst : ℝ) * (finiteGatePrecBits q p : ℝ) ^ 4 + 6) + 8 ≤
        (23 ^ 4 * 16000 ^ 2 + 2 * 23 ^ 4 + 20) * K ^ 3 * N ^ 6 * (p : ℝ) ^ 6 := by
      linarith only [ha, hb]
    have h1 := mul_le_mul hLe hsum (by positivity) (by positivity)
    have h2 : (20 * N ^ 4) * ((23 ^ 4 * 16000 ^ 2 + 2 * 23 ^ 4 + 20) * K ^ 3 * N ^ 6 * (p : ℝ) ^ 6) =
        (20 * (23 ^ 4 * 16000 ^ 2 + 2 * 23 ^ 4 + 20)) * (K ^ 3 * (N ^ 10 * (p : ℝ) ^ 6)) := by ring
    have h3 : K ^ 3 * (N ^ 10 * (p : ℝ) ^ 6) ≤ M :=
      mul_le_mul_of_nonneg_left (hmono 10 6 (le_refl 10) (by norm_num)) (by positivity)
    linarith only [h1, h2, h3, hM1]
  dsimp only [finiteBitOps, finiteConstC, finitePolyDeg]
  push_cast
  have hcast_eq : (finiteWorkBits q p : ℝ) + 16 = ((finiteWorkBits q p + 16 : ℕ) : ℝ) := by push_cast; rfl
  have hKcast : (fpSU2StepConst : ℝ) + (fpSU2BaseConst : ℝ) + (fpSU2NetBits : ℝ) + 1 = K := by
    dsimp only [K]; push_cast; ring
  have hfin : (10 : ℝ) ^ (16 : ℕ) * K ^ 3 * N ^ 10 * (p : ℝ) ^ 10 = (10 : ℝ) ^ (16 : ℕ) * M := by
    dsimp only [M]; ring
  rw [hcast_eq, hKcast, show ((2 : ℝ) ^ q) = N from rfl, hfin]
  linarith only [ht1, ht2, ht3, ht4, hM1]

/-- Deterministic resource bounds for `finiteSynthComp q p U_hat` (holding for EVERY `U_hat`,
    including non-trivial `1000 ≤ finiteSynthSteps` for `q ≥ 1`). -/
lemma finiteSynthComp_resources (q p : ℕ) (hp : 1 ≤ p)
    (U_hat : FiniteEntryMat q (finiteEntryBits q p)) :
    (finiteSynth q p U_hat).length ≤ finiteGateCount q p ∧
    finiteSynthSteps q p U_hat ≤ finiteBitOps q p ∧
    1 ≤ finiteSynthSteps q p U_hat ∧
    (finiteSynth q p U_hat).length ≤ finiteSynthSteps q p U_hat ∧
    (1 ≤ q → 1000 ≤ finiteSynthSteps q p U_hat) := by
  dsimp only [finiteSynth, finiteSynthSteps]
  unfold finiteSynthComp
  split_ifs with hq
  · simp only [SynthComp.bind_val, SynthComp.bind_steps]
    let b := finiteEntryBits q p
    set B_g := finiteGivensCutBits q p
    set B_43 := finiteBarencoCutBits q p
    set p_g := finiteGatePrecBits q p
    set B := finiteWorkBits q p
    have hN : 2 ≤ 2 ^ q := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
    have hpg : 1 ≤ p_g := by dsimp only [p_g, finiteGatePrecBits]; omega
    have hres_s := fpRescaleMatC_steps q b B U_hat
    set M_hat := (fpRescaleMatC q b B U_hat).val
    obtain ⟨hl_2L, hs_2L⟩ := fpGivensDecompC_len_steps hN B B_g M_hat
    set l_2L := (fpGivensDecompC hN B B_g M_hat).val
    obtain ⟨hl_el, hs_el⟩ := fpTwoLevelListToElemC_len_steps hq B B_43 l_2L
    set w_fp := (fpTwoLevelListToElemC q B B_43 l_2L).val
    obtain ⟨hl_ct, hs_ct, hls_ct⟩ := fpCompileElemWordC_len_steps hpg B w_fp
    have hL2L_el : w_fp.length ≤ ((2 ^ q) ^ 2 + 2 ^ q) * (10 * 3 ^ q) :=
      hl_el.trans (Nat.mul_le_mul_right _ hl_2L)
    have hlen : (fpCompileElemWordC p_g B w_fp).val.length ≤ finiteGateCount q p := by
      dsimp only [finiteGateCount]
      exact hl_ct.trans (Nat.mul_le_mul_right _ hL2L_el)
    have hst_2L' : (fpTwoLevelListToElemC q B B_43 l_2L).steps ≤
        ((2 ^ q) ^ 2 + 2 ^ q) * (20012 * 3 ^ q * (B + 16) ^ 2) :=
      hs_el.trans (Nat.mul_le_mul_right _ hl_2L)
    have hst_ct' : (fpCompileElemWordC p_g B w_fp).steps ≤
        ((2 ^ q) ^ 2 + 2 ^ q) * (10 * 3 ^ q) *
          (fpSU2StepConst * p_g ^ 4 * (B + 16) ^ 2 + 2 * (fpSU2BaseConst * p_g ^ 4 + 6) + 8) :=
      hs_ct.trans (Nat.mul_le_mul_right _ hL2L_el)
    have hB_ge : 128 ≤ B := by dsimp only [B, finiteWorkBits]; omega
    have hres_ge : 1000 ≤ (fpRescaleMatC q b B U_hat).steps := by
      rw [hres_s]
      have h4 : 4 ≤ (2 ^ q) ^ 2 := by nlinarith only [hN]
      nlinarith only [h4, hB_ge]
    refine ⟨?_, ?_, ?_, ?_, fun _ => ?_⟩
    · exact hlen
    · dsimp only [finiteBitOps]
      change (fpRescaleMatC q b B U_hat).steps +
        ((fpGivensDecompC hN B B_g M_hat).steps +
        ((fpTwoLevelListToElemC q B B_43 l_2L).steps +
         (fpCompileElemWordC p_g B w_fp).steps)) ≤ _
      dsimp only [b, B, B_g, B_43, p_g] at hres_s hs_2L hst_2L' hst_ct' ⊢
      linarith only [hres_s, hs_2L, hst_2L', hst_ct']
    · change 1 ≤ (fpRescaleMatC q b B U_hat).steps + _
      omega
    · change (fpCompileElemWordC p_g B w_fp).val.length ≤
        (fpRescaleMatC q b B U_hat).steps +
        ((fpGivensDecompC hN B B_g M_hat).steps +
        ((fpTwoLevelListToElemC q B B_43 l_2L).steps +
         (fpCompileElemWordC p_g B w_fp).steps))
      omega
    · change 1000 ≤ (fpRescaleMatC q b B U_hat).steps + _
      omega
  · simp only [List.length_nil]
    refine ⟨Nat.zero_le _, ?_, le_refl 1, Nat.zero_le 1, fun h => False.elim (hq h)⟩
    dsimp only [finiteBitOps]; omega

/-- **MAIN UNIFORM FINITE-INPUT MULTI-QUBIT SOLOVAY–KITAEV THEOREM (`finiteSynth_uniform_spec`):**
    Fix `q, p : ℕ` (`1 ≤ p`) and ONE finite `b`-bit dyadic matrix `U_hat : FiniteEntryMat q (finiteEntryBits q p)`.
    Let `w := finiteSynth q p U_hat` — computed **purely from `(q, p, U_hat)` without ever inspecting `U`**.
    Then:
    1. `w.length ≤ finiteGateCount q p` (zero extra ancillas — lives on `Fin q → Qubit`),
    2. `1 ≤ finiteSynthSteps q p U_hat ≤ finiteBitOps q p` and `w.length ≤ finiteSynthSteps q p U_hat`,
    3. For **EVERY** exact unitary `U ∈ U(2^q)` lying in the `2^{-(finiteEntryBits q p)}` entrywise
       ball around `decodeFiniteMat q (finiteEntryBits q p) U_hat`, the **SAME** word `w` satisfies
       `∃ φ : ℝ, ‖exp(i φ) • evalCliffordTWord w - U‖ ≤ 2^{-p}`! -/
theorem finiteSynth_uniform_spec (q p : ℕ) (hp : 1 ≤ p)
    (U_hat : FiniteEntryMat q (finiteEntryBits q p)) :
    let w := finiteSynth q p U_hat
    w.length ≤ finiteGateCount q p ∧
    finiteSynthSteps q p U_hat ≤ finiteBitOps q p ∧
    1 ≤ finiteSynthSteps q p U_hat ∧
    w.length ≤ finiteSynthSteps q p U_hat ∧
    ∀ (U : Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ),
      U ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ →
      (∀ x y : Fin q → Qubit,
        ‖decodeFiniteMat q (finiteEntryBits q p) U_hat x y - U x y‖ ≤
          (2 : ℝ) ^ (-(finiteEntryBits q p : ℝ))) →
      ∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w - U‖ ≤
          (2 : ℝ) ^ (-(p : ℝ)) := by
  obtain ⟨hlen, hst, hpos, hls, _⟩ := finiteSynthComp_resources q p hp U_hat
  refine ⟨hlen, hst, hpos, hls, ?_⟩
  intro U hU happrox
  by_cases hq : 1 ≤ q
  · let b := finiteEntryBits q p
    set B_g := finiteGivensCutBits q p
    set B_43 := finiteBarencoCutBits q p
    set p_g := finiteGatePrecBits q p
    set B := finiteWorkBits q p
    set N := 2 ^ q
    have hN : 2 ≤ N := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
    have hbB : b ≤ B := by dsimp only [b, B, finiteEntryBits, finiteWorkBits, finiteGatePrecBits]; omega
    have hBg4 : 4 ≤ B_g := by dsimp only [B_g, finiteGivensCutBits]; omega
    have hBgB : B_g ≤ B := by dsimp only [B_g, B, finiteGivensCutBits, finiteWorkBits]; omega
    have hB43_4 : 4 ≤ B_43 := by dsimp only [B_43, finiteBarencoCutBits]; omega
    have hB43B : B_43 ≤ B := by dsimp only [B_43, B, finiteBarencoCutBits, finiteWorkBits]; omega
    have hpg1 : 1 ≤ p_g := by dsimp only [p_g, finiteGatePrecBits]; omega
    have hB_su2 : 620 * p_g + fpSU2NetBits + 64 ≤ B := by
      dsimp only [B, p_g, finiteWorkBits, finiteGatePrecBits]; omega
    have hB_giv : (2 : ℝ) ^ (-(B : ℝ)) ≤ (2 : ℝ) ^ (-((2 * B_g + 16 : ℕ) : ℝ)) :=
      two_rpow_neg_antitone (by dsimp only [B, B_g, finiteWorkBits, finiteGivensCutBits]; omega)
    have hB_256 : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 256 := by
      rw [show (1 / 256 : ℝ) = (2 : ℝ) ^ (-(8 : ℝ)) by norm_num]
      exact two_rpow_neg_antitone (by dsimp only [B, finiteWorkBits]; omega)
    -- Reindex `U` to `Fin N × Fin N`
    let e := finQubitEquiv q
    let M : Matrix (Fin N) (Fin N) ℂ := Matrix.reindex e.symm e.symm U
    have hM_u : M ∈ Matrix.unitaryGroup (Fin N) ℂ := by
      have hUU := Matrix.mem_unitaryGroup_iff.mp hU
      rw [Matrix.star_eq_conjTranspose] at hUU
      dsimp only [M]
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.reindex_apply,
        Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hUU]
      ext r c; simp [Matrix.one_apply, e.injective.eq_iff]
    have hU_entry_le1 : ∀ x y : Fin q → Qubit, ‖U x y‖ ≤ 1 := fun x y => by
      have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
      have hyy := congrArg Complex.re (congrFun₂ hUhU y y)
      rw [Matrix.mul_apply, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at hyy
      have hsum : ∑ z : Fin q → Qubit, ‖U z y‖ ^ 2 = 1 := by
        rw [← hyy]; refine Finset.sum_congr rfl fun z _ => ?_
        rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hterm : ‖U x y‖ ^ 2 ≤ 1 := by
        rw [← hsum]; exact Finset.single_le_sum (f := fun z => ‖U z y‖ ^ 2) (fun z _ => sq_nonneg _) (Finset.mem_univ x)
      nlinarith only [hterm, norm_nonneg (U x y)]
    -- Step 1: Rescaling `U_hat` is exact (clamping is a no-op because `‖decode U_hat‖ ≤ 3/2 ≤ 2`)
    set M_hat := (fpRescaleMatC q b B U_hat).val
    have hM_hat_decode : ∀ r c : Fin N,
        decodeFiniteEntry B (M_hat r c) = decodeFiniteMat q b U_hat (e r) (e c) := by
      intro r c
      have hUh_le : ‖decodeFiniteMat q b U_hat (e r) (e c)‖ ≤ 2 := by
        have h1 := norm_sub_norm_le (decodeFiniteMat q b U_hat (e r) (e c)) (U (e r) (e c))
        have hb_le : (2 : ℝ) ^ (-(b : ℝ)) ≤ 1 := two_rpow_neg_le_one b
        linarith only [h1, happrox (e r) (e c), hU_entry_le1 (e r) (e c), hb_le]
      have hre_abs : |dyadic b (U_hat (e r) (e c)).1| ≤ 2 := by
        calc |dyadic b (U_hat (e r) (e c)).1|
            = |(decodeFiniteMat q b U_hat (e r) (e c)).re| := by simp [decodeFiniteMat, decodeFiniteEntry]
          _ ≤ ‖decodeFiniteMat q b U_hat (e r) (e c)‖ := Complex.abs_re_le_norm _
          _ ≤ 2 := hUh_le
      have him_abs : |dyadic b (U_hat (e r) (e c)).2| ≤ 2 := by
        calc |dyadic b (U_hat (e r) (e c)).2|
            = |(decodeFiniteMat q b U_hat (e r) (e c)).im| := by simp [decodeFiniteMat, decodeFiniteEntry]
          _ ≤ ‖decodeFiniteMat q b U_hat (e r) (e c)‖ := Complex.abs_im_le_norm _
          _ ≤ 2 := hUh_le
      apply Complex.ext
      · simp only [decodeFiniteEntry, decodeFiniteMat, M_hat, fpRescaleMatC, Matrix.of_apply]
        exact fpClampShiftC_exact hbB (abs_le.mp hre_abs).1 (abs_le.mp hre_abs).2
      · simp only [decodeFiniteEntry, decodeFiniteMat, M_hat, fpRescaleMatC, Matrix.of_apply]
        exact fpClampShiftC_exact hbB (abs_le.mp him_abs).1 (abs_le.mp him_abs).2
    -- Initial column-L2 error `η_0 := (N : ℝ) * 2^{-b}`
    set η0 : ℝ := (N : ℝ) * (2 : ℝ) ^ (-(b : ℝ))
    have hη0_nn : 0 ≤ η0 := by positivity
    have hcol0 : ∀ c : Fin N, Real.sqrt (∑ r : Fin N, ‖decodeFiniteEntry B (M_hat r c) - M r c‖ ^ 2) ≤ η0 := by
      intro c
      have hsq : ∑ r : Fin N, ‖decodeFiniteEntry B (M_hat r c) - M r c‖ ^ 2 ≤ η0 ^ 2 := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        calc ∑ r : Fin N, ‖decodeFiniteEntry B (M_hat r c) - M r c‖ ^ 2
            ≤ ∑ _r : Fin N, ((2 : ℝ) ^ (-(b : ℝ))) ^ 2 := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [hM_hat_decode r c]
              have hMrc : M r c = U (e r) (e c) := by
                simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
              rw [hMrc]
              exact pow_le_pow_left₀ (norm_nonneg _) (happrox (e r) (e c)) 2
          _ = (N : ℝ) * ((2 : ℝ) ^ (-(b : ℝ))) ^ 2 := by simp
          _ ≤ ((N : ℝ) * (2 : ℝ) ^ (-(b : ℝ))) ^ 2 := by nlinarith only [hN1, sq_nonneg ((2 : ℝ) ^ (-(b : ℝ)))]
      calc Real.sqrt (∑ r : Fin N, ‖decodeFiniteEntry B (M_hat r c) - M r c‖ ^ 2)
          ≤ Real.sqrt (η0 ^ 2) := Real.sqrt_le_sqrt hsq
        _ = η0 := Real.sqrt_sq hη0_nn
    -- Step 2: Fixed-point Givens outer loop
    set stepErr : ℝ := 1024 * (2 : ℝ) ^ ((2 * B_g : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ))
    set η_fin : ℝ := η0 + ((N : ℝ) * (N : ℝ)) * stepErr
    have hstep_tiny : ((N : ℝ) * (N : ℝ)) * stepErr ≤ (2 : ℝ) ^ (-(b : ℝ)) := by
      dsimp only [stepErr, N]
      have h1 : ((2 ^ q : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ) *
          (1024 * (2 : ℝ) ^ ((2 * B_g : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ))) =
          (2 : ℝ) ^ (((2 * q + 10 + 2 * B_g : ℕ) : ℝ) - (B : ℝ)) := by
        rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num]
        push_cast
        rw [← Real.rpow_natCast 2 q, ← Real.rpow_natCast 2 10,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      rw [h1]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hnat : 2 * q + 10 + 2 * B_g + b ≤ B := by
        dsimp only [b, B, B_g, finiteEntryBits, finiteWorkBits, finiteGivensCutBits, finiteGatePrecBits]; omega
      have hr : ((2 * q + 10 + 2 * B_g + b : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnat
      push_cast at hr ⊢; linarith only [hr]
    have hη_fin_le : η_fin ≤ 2 * (N : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hb0 := two_rpow_neg_pos b
      dsimp only [η_fin, η0]; nlinarith only [hstep_tiny, hN1, hb0]
    have hη_fin_le_16 : η_fin ≤ 1 / 16 := by
      refine hη_fin_le.trans ?_
      have h1 : 2 * (N : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) = (2 : ℝ) ^ ((1 + q : ℝ) - (b : ℝ)) := by
        dsimp only [N]; push_cast
        rw [← Real.rpow_natCast (2 : ℝ) q, show (2 : ℝ) * (2 : ℝ) ^ (q : ℝ) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (q : ℝ) by norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
      rw [h1, show (1 / 16 : ℝ) = (2 : ℝ) ^ (-(4 : ℝ)) by norm_num]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hnat : 1 + q + 4 ≤ b := by dsimp only [b, finiteEntryBits]; omega
      have hr : ((1 + q + 4 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hnat
      push_cast at hr; linarith only [hr]
    obtain ⟨l_giv_ex, D, hl_giv, _, hfa_giv, hD_u, heq_giv, hcol_D, hsub_D⟩ :=
      fpGivensOuterC_spec hBg4 hBgB hB_giv N (le_refl N) M_hat M η0 hM_u hη0_nn
        (by linarith only [hη_fin_le_16]) hcol0
    set D_hat := (fpGivensOuterC B B_g N (le_refl N) M_hat).val.2
    -- Step 3: Upper-triangle balance lemma + diagonal phase extraction
    set τ : ℝ := (N : ℝ) * (2 * (2 : ℝ) ^ (-(B_g : ℝ)) + η_fin)
    have hτ0 : 0 ≤ τ := by dsimp only [τ, η_fin, η0, stepErr]; positivity
    have hD_off : ∀ r c : Fin N, r ≠ c → ‖D r c‖ ≤ τ := by
      refine unitary_offdiag_le_subdiag_frob hD_u hτ0 fun j => ?_
      have h1 := hsub_D j j.isLt
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hτeq : τ ^ 2 / (N : ℝ) = (N : ℝ) * (2 * (2 : ℝ) ^ (-(B_g : ℝ)) + η_fin) ^ 2 := by
        dsimp only [τ]; field_simp [hNpos.ne']
      rw [hτeq]; exact h1
    have hD_diag_err : ∀ k : Fin N, ‖decodeFiniteEntry B (D_hat k k) - D k k‖ ≤ η_fin := fun k => by
      have h1 := hcol_D k
      have hsq : ‖decodeFiniteEntry B (D_hat k k) - D k k‖ ^ 2 ≤
          ∑ r : Fin N, ‖decodeFiniteEntry B (D_hat r k) - D r k‖ ^ 2 :=
        Finset.single_le_sum (f := fun r => ‖decodeFiniteEntry B (D_hat r k) - D r k‖ ^ 2)
          (fun r _ => sq_nonneg _) (Finset.mem_univ k)
      calc ‖decodeFiniteEntry B (D_hat k k) - D k k‖
          = Real.sqrt (‖decodeFiniteEntry B (D_hat k k) - D k k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (∑ r : Fin N, ‖decodeFiniteEntry B (D_hat r k) - D r k‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ ≤ η_fin := h1
    have hN2_Bg : 2 * (N : ℝ) ^ 2 * (2 : ℝ) ^ (-(B_g : ℝ)) ≤ (2 : ℝ) ^ (-(p : ℝ)) / 64 := by
      have h1 : 2 * (N : ℝ) ^ 2 * (2 : ℝ) ^ (-(B_g : ℝ)) = (2 : ℝ) ^ ((1 + 2 * q : ℝ) - (B_g : ℝ)) := by
        dsimp only [N]; push_cast
        rw [← Real.rpow_natCast (2 : ℝ) q, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast
        rw [show (2 : ℝ) * (2 : ℝ) ^ ((q : ℝ) * 2) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((q : ℝ) * 2) by norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have h2 : (2 : ℝ) ^ (-(p : ℝ)) / 64 = (2 : ℝ) ^ (-(p : ℝ) - 6) := by
        rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num, div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          sub_eq_add_neg]
      rw [h1, h2]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hnat : 1 + 2 * q + p + 6 ≤ B_g := by dsimp only [B_g, finiteGivensCutBits]; omega
      have hr : ((1 + 2 * q + p + 6 : ℕ) : ℝ) ≤ (B_g : ℝ) := by exact_mod_cast hnat
      push_cast at hr; linarith only [hr]
    have hN2_η : (N : ℝ) ^ 2 * η_fin ≤ (2 : ℝ) ^ (-(p : ℝ)) / 64 := by
      have h1 : (N : ℝ) ^ 2 * η_fin ≤ 2 * (N : ℝ) ^ 3 * (2 : ℝ) ^ (-(b : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hη_fin_le (sq_nonneg (N : ℝ))
        linarith only [this]
      refine h1.trans ?_
      have h2 : 2 * (N : ℝ) ^ 3 * (2 : ℝ) ^ (-(b : ℝ)) = (2 : ℝ) ^ ((1 + 3 * q : ℝ) - (b : ℝ)) := by
        dsimp only [N]; push_cast
        rw [← Real.rpow_natCast (2 : ℝ) q, ← Real.rpow_natCast _ 3,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast
        rw [show (2 : ℝ) * (2 : ℝ) ^ ((q : ℝ) * 3) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((q : ℝ) * 3) by norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have h3 : (2 : ℝ) ^ (-(p : ℝ)) / 64 = (2 : ℝ) ^ (-(p : ℝ) - 6) := by
        rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num, div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          sub_eq_add_neg]
      rw [h2, h3]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hnat : 1 + 3 * q + p + 6 ≤ b := by dsimp only [b, finiteEntryBits]; omega
      have hr : ((1 + 3 * q + p + 6 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hnat
      push_cast at hr; linarith only [hr]
    have hNτ : (N : ℝ) * τ ≤ (2 : ℝ) ^ (-(p : ℝ)) / 32 := by
      have hrew : (N : ℝ) * τ = 2 * (N : ℝ) ^ 2 * (2 : ℝ) ^ (-(B_g : ℝ)) + (N : ℝ) ^ 2 * η_fin := by
        dsimp only [τ]; ring
      linarith only [hrew, hN2_Bg, hN2_η]
    have hNτ_16 : (N : ℝ) * τ ≤ 1 / 16 := by
      have hp_le : (2 : ℝ) ^ (-(p : ℝ)) ≤ 1 := two_rpow_neg_le_one p
      linarith only [hNτ, hp_le]
    obtain ⟨l_diag_ex, θ', hl_diag, _, hfa_diag, heval_diag, hdiag_entry⟩ :=
      fpDiagDecompC_spec hN hD_u hB_256 hτ0 (by dsimp only [η_fin, η0, stepErr]; positivity)
        hNτ_16 hη_fin_le_16 hD_off hD_diag_err
    -- Combine Givens + diagonal 2-level lists
    set l_2L_fp := (fpGivensDecompC hN B B_g M_hat).val
    set l_2L_ex := l_giv_ex ++ l_diag_ex
    set δ_2L : ℝ := 64 * (2 : ℝ) ^ ((2 * B_g : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ))
    have hδ_2L0 : 0 ≤ δ_2L := by positivity
    have hfa_2L : List.Forall₂ (FPTwoLevelApprox B δ_2L) l_2L_fp l_2L_ex := by
      dsimp only [l_2L_fp, fpGivensDecompC]
      simp only [SynthComp.bind_val, SynthComp.pure_val]
      refine forall₂_append_of hfa_giv (hfa_diag.imp fun _ _ h => h.mono ?_)
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 * B_g : ℕ) : ℝ) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have hpos := two_rpow_neg_pos B
      dsimp only [δ_2L]; nlinarith only [h1, hpos]
    have h2L_len : l_2L_fp.length ≤ N ^ 2 + N := (fpGivensDecompC_len_steps hN B B_g M_hat).1
    -- Spectral error of `evalTwoLevelList l_2L_ex` vs `M` (hence reindexed vs `U`)
    have herr_2L_mat : ‖Matrix.reindex e e (evalTwoLevelList l_2L_ex) - U‖ ≤ (2 : ℝ) ^ (-(p : ℝ)) / 4 := by
      have hre_sub : Matrix.reindex e e (evalTwoLevelList l_2L_ex) - U =
          Matrix.reindex e e (evalTwoLevelList l_2L_ex - M) := by
        ext x y; simp [M, Matrix.reindex_apply]
      rw [hre_sub]
      have hsub_M : evalTwoLevelList l_2L_ex - M = evalTwoLevelList l_giv_ex * (Matrix.diagonal θ' - D) := by
        dsimp only [l_2L_ex]
        rw [evalTwoLevelList_append, heval_diag, Matrix.mul_sub, heq_giv]
      rw [hsub_M]
      have hrmul : Matrix.reindex e e (evalTwoLevelList l_giv_ex * (Matrix.diagonal θ' - D)) =
          Matrix.reindex e e (evalTwoLevelList l_giv_ex) * Matrix.reindex e e (Matrix.diagonal θ' - D) := by
        rw [Matrix.reindex_apply, ← Matrix.submatrix_mul_equiv (e₂ := e.symm)]; rfl
      rw [hrmul]
      have hUgiv : Matrix.reindex e e (evalTwoLevelList l_giv_ex) ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ := by
        have hu := Matrix.mem_unitaryGroup_iff.mp (evalTwoLevelList_mem_unitary l_giv_ex)
        rw [Matrix.star_eq_conjTranspose] at hu
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.reindex_apply,
          Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hu]
        ext x y; simp [Matrix.one_apply, e.symm.injective.eq_iff]
      have hnorm_U : ‖Matrix.reindex e e (evalTwoLevelList l_giv_ex)‖ ≤ 1 :=
        unitary_l2_opNorm_le_one hUgiv
      have hentry_re : ‖Matrix.reindex e e (Matrix.diagonal θ' - D)‖ ≤ (N : ℝ) * (τ + 2 * η_fin) :=
        l2_opNorm_le_card_mul_entry _ (by dsimp only [η_fin, η0, stepErr]; positivity) fun x y =>
          hdiag_entry (e.symm x) (e.symm y)
      have hbound : (N : ℝ) * (τ + 2 * η_fin) ≤ (2 : ℝ) ^ (-(p : ℝ)) / 4 := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        have hNη : (N : ℝ) * η_fin ≤ (N : ℝ) ^ 2 * η_fin := by
          have hnn : 0 ≤ η_fin := by dsimp only [η_fin, η0, stepErr]; positivity
          have hNle : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN1]
          nlinarith only [hNle, hnn]
        have hexp : (N : ℝ) * (τ + 2 * η_fin) = (N : ℝ) * τ + 2 * ((N : ℝ) * η_fin) := by ring
        have hpos_p := two_rpow_neg_pos p
        linarith only [hexp, hNτ, hN2_η, hNη, hpos_p]
      calc ‖Matrix.reindex e e (evalTwoLevelList l_giv_ex) * Matrix.reindex e e (Matrix.diagonal θ' - D)‖
          ≤ ‖Matrix.reindex e e (evalTwoLevelList l_giv_ex)‖ * ‖Matrix.reindex e e (Matrix.diagonal θ' - D)‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * ((N : ℝ) * (τ + 2 * η_fin)) := mul_le_mul hnorm_U hentry_re (norm_nonneg _) (by norm_num)
        _ ≤ (2 : ℝ) ^ (-(p : ℝ)) / 4 := by linarith only [hbound]
    -- Step 4: Compile 2-level gates to elementary gates via `fpTwoLevelListToElemC`
    have hδ_sum : δ_2L + (2 : ℝ) ^ (-(B : ℝ)) ≤ (2 : ℝ) ^ (7 : ℕ) * (2 : ℝ) ^ ((2 * B_g : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 * B_g : ℕ) : ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
      have hpos := two_rpow_neg_pos B
      dsimp only [δ_2L]; nlinarith only [h1, hpos]
    have hsmall_2L : (2 : ℝ) ^ ((22 * q : ℕ) : ℝ) * (δ_2L + (2 : ℝ) ^ (-(B : ℝ))) ≤
        (2 : ℝ) ^ (-((2 * B_43 + 24 : ℕ) : ℝ)) := by
      refine (mul_le_mul_of_nonneg_left hδ_sum (by positivity)).trans ?_
      have h1 : (2 : ℝ) ^ ((22 * q : ℕ) : ℝ) *
          ((2 : ℝ) ^ (7 : ℕ) * (2 : ℝ) ^ ((2 * B_g : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ))) =
          (2 : ℝ) ^ (((22 * q + 7 + 2 * B_g : ℕ) : ℝ) - (B : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) 7, ← mul_assoc, ← mul_assoc,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      rw [h1]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hnat : 22 * q + 7 + 2 * B_g + (2 * B_43 + 24) ≤ B := by
        dsimp only [B, B_g, B_43, finiteWorkBits, finiteGivensCutBits, finiteBarencoCutBits, finiteGatePrecBits]; omega
      have hr : ((22 * q + 7 + 2 * B_g + (2 * B_43 + 24) : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnat
      push_cast at hr ⊢; linarith only [hr]
    obtain ⟨w_ex, hfa_el, herr_el⟩ :=
      fpTwoLevelListToElemC_spec hq hδ_2L0 hB43_4 hB43B hsmall_2L hfa_2L
    set w_fp := (fpTwoLevelListToElemC q B B_43 l_2L_fp).val
    have herr_el_bd : ‖evalElemWord w_ex - Matrix.reindex e e (evalTwoLevelList l_2L_ex)‖ ≤
        (2 : ℝ) ^ (-(p : ℝ)) / 4 := by
      refine herr_el.trans ?_
      have hl_r : (l_2L_fp.length : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * q) := by
        have h1 : l_2L_fp.length ≤ 2 * (2 ^ q) ^ 2 := by
          have : 2 ^ q ≤ (2 ^ q) ^ 2 := by nlinarith only [hN]
          dsimp only [N] at h2L_len; omega
        have h2 : (l_2L_fp.length : ℝ) ≤ ((2 * (2 ^ q) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2; rwa [← pow_mul, mul_comm q 2] at h2
      have h3q : (3 : ℝ) ^ q ≤ (2 : ℝ) ^ (2 * q) := by
        rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) q
      calc (l_2L_fp.length : ℝ) * (16 * (3 : ℝ) ^ q * (2 : ℝ) ^ (-(B_43 : ℝ)))
          ≤ (2 * (2 : ℝ) ^ (2 * q)) * (16 * (2 : ℝ) ^ (2 * q) * (2 : ℝ) ^ (-(B_43 : ℝ))) := by
            gcongr
        _ = (2 : ℝ) ^ (((5 + 4 * q : ℕ) : ℝ) - (B_43 : ℝ)) := by
            have hpow : (2 * (2 : ℝ) ^ (2 * q)) * (16 * (2 : ℝ) ^ (2 * q) * (2 : ℝ) ^ (-(B_43 : ℝ))) =
                (2 : ℝ) ^ (5 : ℕ) * (2 : ℝ) ^ (2 * q) * (2 : ℝ) ^ (2 * q) * (2 : ℝ) ^ (-(B_43 : ℝ)) := by ring
            rw [hpow, ← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_natCast (2 : ℝ) (2 * q),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
        _ ≤ (2 : ℝ) ^ (-(p : ℝ) - 2) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have hnat : 5 + 4 * q + p + 2 ≤ B_43 := by dsimp only [B_43, finiteBarencoCutBits]; omega
            have hr : ((5 + 4 * q + p + 2 : ℕ) : ℝ) ≤ (B_43 : ℝ) := by exact_mod_cast hnat
            push_cast at hr ⊢; linarith only [hr]
        _ = (2 : ℝ) ^ (-(p : ℝ)) / 4 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              sub_eq_add_neg]
    -- Step 5: Compile elementary gates to `CliffordTGate q` via `fpCompileElemWordC`
    have hgate_tol : (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_43 : ℕ) : ℝ) *
        (2 : ℝ) ^ ((22 * q : ℕ) : ℝ) * (δ_2L + (2 : ℝ) ^ (-(B : ℝ))) ≤
        (2 : ℝ) ^ (-((600 * p_g + 32 : ℕ) : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hδ_sum
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_43 : ℕ) : ℝ) * (2 : ℝ) ^ ((22 * q : ℕ) : ℝ))
      refine h1.trans ?_
      have hrew : (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_43 : ℕ) : ℝ) * (2 : ℝ) ^ ((22 * q : ℕ) : ℝ) *
          ((2 : ℝ) ^ (7 : ℕ) * (2 : ℝ) ^ ((2 * B_g : ℕ) : ℝ) * (2 : ℝ) ^ (-(B : ℝ))) =
          (2 : ℝ) ^ (((24 + 2 * B_43 + 22 * q + 7 + 2 * B_g : ℕ) : ℝ) - (B : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) 24, ← Real.rpow_natCast (2 : ℝ) 7]
        simp only [← mul_assoc]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      rw [hrew]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hnat : 24 + 2 * B_43 + 22 * q + 7 + 2 * B_g + (600 * p_g + 32) ≤ B := by
        dsimp only [B, B_g, B_43, p_g, finiteWorkBits, finiteGivensCutBits, finiteBarencoCutBits, finiteGatePrecBits]; omega
      have hr : ((24 + 2 * B_43 + 22 * q + 7 + 2 * B_g + (600 * p_g + 32) : ℕ) : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast hnat
      push_cast at hr ⊢; linarith only [hr]
    obtain ⟨φ, herr_ct⟩ :=
      fpCompileElemWordC_spec hpg1 hB_su2 (hfa_el.imp fun _ _ h => h.mono hgate_tol)
    have herr_ct_bd : ‖Complex.exp (Complex.I * (φ : ℂ)) •
          evalCliffordTWord (fpCompileElemWordC p_g B w_fp).val - evalElemWord w_ex‖ ≤
        (2 : ℝ) ^ (-(p : ℝ)) / 4 := by
      refine herr_ct.trans ?_
      have hwl : w_fp.length ≤ (N ^ 2 + N) * (10 * 3 ^ q) :=
        (fpTwoLevelListToElemC_len_steps hq B B_43 l_2L_fp).1.trans (Nat.mul_le_mul_right _ h2L_len)
      have hwl_r : (w_fp.length : ℝ) ≤ 32 * (2 : ℝ) ^ (4 * q) := by
        have h1 : (w_fp.length : ℝ) ≤ ((N ^ 2 + N : ℕ) : ℝ) * (10 * (3 : ℝ) ^ q) := by exact_mod_cast hwl
        have h2 : ((N ^ 2 + N : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * q) := by
          have : N ^ 2 + N ≤ 2 * (2 ^ q) ^ 2 := by dsimp only [N]; nlinarith only [hN]
          have hr : ((N ^ 2 + N : ℕ) : ℝ) ≤ ((2 * (2 ^ q) ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at hr ⊢; rwa [← pow_mul, mul_comm q 2] at hr
        have h3q : (3 : ℝ) ^ q ≤ (2 : ℝ) ^ (2 * q) := by
          rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) q
        have hprod := mul_le_mul h2 (mul_le_mul_of_nonneg_left h3q (by norm_num : (0 : ℝ) ≤ 10))
          (by positivity) (by positivity)
        have hpow4 : (2 * (2 : ℝ) ^ (2 * q)) * (10 * (2 : ℝ) ^ (2 * q)) = 20 * (2 : ℝ) ^ (4 * q) := by
          rw [show (4 * q : ℕ) = 2 * q + 2 * q by ring, pow_add]; ring
        have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * q) := by positivity
        linarith only [h1, hprod, hpow4, hnn]
      calc (w_fp.length : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))
          ≤ (32 * (2 : ℝ) ^ (4 * q)) * (2 : ℝ) ^ (-(p_g : ℝ)) :=
            mul_le_mul_of_nonneg_right hwl_r (by positivity)
        _ = (2 : ℝ) ^ (((5 + 4 * q : ℕ) : ℝ) - (p_g : ℝ)) := by
            rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 5,
              ← Real.rpow_natCast (2 : ℝ) (4 * q), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
        _ ≤ (2 : ℝ) ^ (-(p : ℝ) - 2) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have hnat : 5 + 4 * q + p + 2 ≤ p_g := by dsimp only [p_g, finiteGatePrecBits]; omega
            have hr : ((5 + 4 * q + p + 2 : ℕ) : ℝ) ≤ (p_g : ℝ) := by exact_mod_cast hnat
            push_cast at hr ⊢; linarith only [hr]
        _ = (2 : ℝ) ^ (-(p : ℝ)) / 4 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              sub_eq_add_neg]
    -- Final triangle inequality combining all 3 stages!
    refine ⟨φ, ?_⟩
    have hw_eq : finiteSynth q p U_hat = (fpCompileElemWordC p_g B w_fp).val := by
      dsimp only [finiteSynth, finiteSynthComp, w_fp, l_2L_fp, M_hat, b, B, B_g, B_43, p_g, N]
      rw [dite_true_of hq]
      simp only [SynthComp.bind_val]
    rw [hw_eq]
    have htri : Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (fpCompileElemWordC p_g B w_fp).val - U =
        ((Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (fpCompileElemWordC p_g B w_fp).val - evalElemWord w_ex) +
          (evalElemWord w_ex - Matrix.reindex e e (evalTwoLevelList l_2L_ex))) +
        (Matrix.reindex e e (evalTwoLevelList l_2L_ex) - U) := by abel
    rw [htri]
    have hpos_p := two_rpow_neg_pos p
    calc ‖_‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (2 : ℝ) ^ (-(p : ℝ)) := by linarith only [herr_ct_bd, herr_el_bd, herr_2L_mat, hpos_p]
  · -- Degenerate `q = 0` case: `U` is `1 × 1` unitary, so `U = exp(i φ) • 1`!
    have hq0 : q = 0 := by omega
    subst hq0
    let z : ℂ := U Fin.elim0 Fin.elim0
    have hz_norm : ‖z‖ = 1 := by
      have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
      have h0 := congrArg Complex.re (congrFun₂ hUhU Fin.elim0 Fin.elim0)
      rw [Matrix.mul_apply,
        Finset.sum_eq_single Fin.elim0
          (fun x _ hx => False.elim (hx (funext fun i => Fin.elim0 i)))
          (fun h => False.elim (h (Finset.mem_univ _))),
        Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Complex.one_re, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re] at h0
      dsimp only [z]
      nlinarith only [h0, norm_nonneg z]
    refine ⟨Complex.arg z, ?_⟩
    have hw0 : finiteSynth 0 p U_hat = [] := by
      dsimp only [finiteSynth, finiteSynthComp]; simp
    rw [hw0]
    have hmat_eq : Complex.exp (Complex.I * (Complex.arg z : ℂ)) •
        evalCliffordTWord ([] : List (CliffordTGate 0)) = U := by
      ext x y
      have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
      have hy : y = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hx; subst hy
      simp only [evalCliffordTWord, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have harg := Complex.norm_mul_exp_arg_mul_I z
      rw [hz_norm, Complex.ofReal_one, one_mul, mul_comm] at harg
      exact harg
    rw [hmat_eq, sub_self, norm_zero]
    exact (two_rpow_neg_pos p).le

/-! ### Added Controls `c` & Uniform Finite-Input Lemma G.1 (`finiteLemAppSynthesis`) -/

/-- Add `c` control qubits to a finite `b`-bit `q`-qubit matrix `U_hat` (computable, 0 extra bits). -/
def controlledFiniteEntryMat (c q b : ℕ) (U_hat : FiniteEntryMat q b) : FiniteEntryMat (c + q) b :=
  Matrix.of fun x y =>
    if ∀ j : Fin c, x (Fin.castAdd q j) = y (Fin.castAdd q j) then
      if ∀ j : Fin c, x (Fin.castAdd q j) = 1 then
        U_hat (fun i => x (Fin.natAdd c i)) (fun i => y (Fin.natAdd c i))
      else
        if ∀ i : Fin q, x (Fin.natAdd c i) = y (Fin.natAdd c i) then fpcOne b else fpcZero
    else fpcZero

/-- Add `c` control qubits to an exact complex `q`-qubit matrix `U`. -/
def controlledUnitaryMat (c : ℕ) {q : ℕ} (U : Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ) :
    Matrix (Fin (c + q) → Qubit) (Fin (c + q) → Qubit) ℂ :=
  Matrix.of fun x y =>
    if ∀ j : Fin c, x (Fin.castAdd q j) = y (Fin.castAdd q j) then
      if ∀ j : Fin c, x (Fin.castAdd q j) = 1 then
        U (fun i => x (Fin.natAdd c i)) (fun i => y (Fin.natAdd c i))
      else
        if ∀ i : Fin q, x (Fin.natAdd c i) = y (Fin.natAdd c i) then 1 else 0
    else 0

lemma decodeFiniteMat_controlled (c q b : ℕ) (U_hat : FiniteEntryMat q b) :
    decodeFiniteMat (c + q) b (controlledFiniteEntryMat c q b U_hat) =
      controlledUnitaryMat c (decodeFiniteMat q b U_hat) := by
  ext x y
  dsimp only [decodeFiniteMat, controlledFiniteEntryMat, controlledUnitaryMat, Matrix.of_apply]
  split_ifs <;> simp [decodeFiniteEntry_one, decodeFiniteEntry_zero]

lemma controlledUnitaryMat_mem_unitary (c : ℕ) {q : ℕ}
    {U : Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ) :
    controlledUnitaryMat c U ∈ Matrix.unitaryGroup (Fin (c + q) → Qubit) ℂ := by
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, controlledUnitaryMat, Matrix.of_apply,
    Matrix.one_apply]
  let splitEquiv : (Fin (c + q) → Qubit) ≃ (Fin c → Qubit) × (Fin q → Qubit) :=
    { toFun := fun z => (fun j => z (Fin.castAdd q j), fun i => z (Fin.natAdd c i))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun z => by
        funext idx; refine Fin.addCases ?_ ?_ idx <;> intro j <;> simp [Fin.append]
      right_inv := fun ⟨a, b⟩ => by ext j <;> simp [Fin.append] }
  refine (Fintype.sum_equiv splitEquiv _ (fun p =>
      (if ∀ j : Fin c, x (Fin.castAdd q j) = p.1 j then
        if ∀ j : Fin c, x (Fin.castAdd q j) = 1 then
          U (fun i => x (Fin.natAdd c i)) p.2
        else if ∀ i : Fin q, x (Fin.natAdd c i) = p.2 i then 1 else 0
      else 0) *
      star (if ∀ j : Fin c, y (Fin.castAdd q j) = p.1 j then
        if ∀ j : Fin c, y (Fin.castAdd q j) = 1 then
          U (fun i => y (Fin.natAdd c i)) p.2
        else if ∀ i : Fin q, y (Fin.natAdd c i) = p.2 i then 1 else 0
      else 0)) (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  by_cases hctrl : ∀ j : Fin c, x (Fin.castAdd q j) = y (Fin.castAdd q j)
  · rw [Finset.sum_eq_single (fun j : Fin c => x (Fin.castAdd q j))]
    · have hy_eq : ∀ j : Fin c, y (Fin.castAdd q j) = x (Fin.castAdd q j) := fun j => (hctrl j).symm
      simp only [hy_eq, implies_true, ↓reduceIte]
      by_cases hall1 : ∀ j : Fin c, x (Fin.castAdd q j) = 1
      · simp only [hall1, implies_true, ↓reduceIte]
        have hxy := congrFun₂ hUU (fun i => x (Fin.natAdd c i)) (fun i => y (Fin.natAdd c i))
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hxy
        rw [hxy]
        have hiff : (fun i : Fin q => x (Fin.natAdd c i)) = (fun i : Fin q => y (Fin.natAdd c i)) ↔ x = y := by
          constructor
          · intro ht; funext idx
            refine Fin.addCases (fun j => hctrl j) (fun i => congrFun ht i) idx
          · intro hxy; subst hxy; rfl
        by_cases h : x = y <;> simp [hiff, h]
      · simp only [hall1, ↓reduceIte]
        rw [Finset.sum_eq_single (fun i : Fin q => x (Fin.natAdd c i))]
        · simp only [implies_true, ↓reduceIte, one_mul]
          have hiff : (∀ i : Fin q, y (Fin.natAdd c i) = x (Fin.natAdd c i)) ↔ x = y := by
            constructor
            · intro ht; funext idx
              refine Fin.addCases (fun j => hctrl j) (fun i => (ht i).symm) idx
            · intro hxy; subst hxy; intro _; rfl
          by_cases h : x = y <;> simp [hiff, h]
        · intro b _ hb
          have hne : ¬ ∀ i : Fin q, x (Fin.natAdd c i) = b i := fun h => hb (funext fun i => (h i).symm)
          simp [hne]
        · simp
    · intro a _ ha
      have hne : ¬ ∀ j : Fin c, x (Fin.castAdd q j) = a j := fun h => ha (funext fun j => (h j).symm)
      refine Finset.sum_eq_zero fun _ _ => ?_; simp [hne]
    · simp
  · have hxy_ne : x ≠ y := fun h => hctrl (by subst h; intro _; rfl)
    simp only [hxy_ne, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : ∀ j : Fin c, x (Fin.castAdd q j) = a j
    · have h2 : ¬ ∀ j : Fin c, y (Fin.castAdd q j) = a j := fun h =>
        hctrl fun j => (h1 j).trans (h j).symm
      simp [h1, h2]
    · simp [h1]

lemma controlledUnitaryMat_entry_approx (c : ℕ) {q : ℕ}
    {U U_hat : Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (happrox : ∀ x y, ‖U_hat x y - U x y‖ ≤ δ) :
    ∀ x y : Fin (c + q) → Qubit,
      ‖controlledUnitaryMat c U_hat x y - controlledUnitaryMat c U x y‖ ≤ δ := by
  intro x y
  dsimp only [controlledUnitaryMat, Matrix.of_apply]
  split_ifs
  · exact happrox _ _
  · simp [hδ]
  · simp [hδ]
  · simp [hδ]

/-- **Uniform Finite-Input Lemma G.1 (`finiteLemAppSynthesis`, `app_pauli_gates.tex:14–24`):**
    Fix `c` controls, `q` target qubits, `p ≥ 1`, and ONE finite `b`-bit matrix
    `U_hat : FiniteEntryMat q (finiteEntryBits (c + q) p)`.
    ONE deterministic Clifford+T word `w := finiteSynth (c + q) p (controlledFiniteEntryMat c q _ U_hat)`
    on the SAME `c + q` qubits (**0 extra ancillas**) satisfies polynomial gate count, linear entry bits,
    genuine step-counted polynomial bit operations, AND simultaneously for **EVERY** exact `U ∈ U(2^q)`
    in the `2^{-b}` entrywise ball of `U_hat`:
    - spectral approximation `≤ 2^{-p}` up to global phase to `controlledUnitaryMat c U`, AND
    - POVM total-variation distortion `≤ 2^{-p}` on **EVERY** mixed state `ρ` and **EVERY** POVM `M`! -/
theorem finiteLemAppSynthesis (c q p : ℕ) (hp : 1 ≤ p)
    (U_hat : FiniteEntryMat q (finiteEntryBits (c + q) p)) :
    let U_hat_c := controlledFiniteEntryMat c q (finiteEntryBits (c + q) p) U_hat
    let w := finiteSynth (c + q) p U_hat_c
    w.length ≤ finiteGateCount (c + q) p ∧
    finiteSynthSteps (c + q) p U_hat_c ≤ finiteBitOps (c + q) p ∧
    1 ≤ finiteSynthSteps (c + q) p U_hat_c ∧
    w.length ≤ finiteSynthSteps (c + q) p U_hat_c ∧
    (finiteGateCount (c + q) p : ℝ) ≤
      finiteConstC * ((2 ^ (c + q) : ℝ) ^ finitePolyDeg) * (p : ℝ) ^ finitePolyDeg ∧
    (finiteEntryBits (c + q) p : ℝ) ≤
      finiteConstC * ((2 ^ (c + q) : ℝ) ^ finitePolyDeg) * (p : ℝ) ∧
    (finiteBitOps (c + q) p : ℝ) ≤
      finiteConstC * ((2 ^ (c + q) : ℝ) ^ finitePolyDeg) * (p : ℝ) ^ finitePolyDeg ∧
    ∀ (U : Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ)
      (hU : U ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ),
      (∀ x y : Fin q → Qubit,
        ‖decodeFiniteMat q (finiteEntryBits (c + q) p) U_hat x y - U x y‖ ≤
          (2 : ℝ) ^ (-(finiteEntryBits (c + q) p : ℝ))) →
      (∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w - controlledUnitaryMat c U‖ ≤
          (2 : ℝ) ^ (-(p : ℝ))) ∧
      ∀ (Y : Type) [Fintype Y] (M : POVM Y (Fin (c + q) → Qubit))
        (ρ : MState (Fin (c + q) → Qubit)),
        tvDist ((directUnitaryPOVM (evalCliffordTWord w) (evalCliffordTWord_mem_unitary w) M).measure ρ)
               ((directUnitaryPOVM (controlledUnitaryMat c U) (controlledUnitaryMat_mem_unitary c hU) M).measure ρ) ≤
          (2 : ℝ) ^ (-(p : ℝ)) := by
  set U_hat_c := controlledFiniteEntryMat c q (finiteEntryBits (c + q) p) U_hat
  obtain ⟨hlen, hst, hpos, hls, hunif⟩ := finiteSynth_uniform_spec (c + q) p hp U_hat_c
  refine ⟨hlen, hst, hpos, hls, finiteGateCount_poly (c + q) p hp,
    finiteEntryBits_linear (c + q) p hp, finiteBitOps_poly (c + q) p hp, ?_⟩
  intro U hU happrox
  have hUc := controlledUnitaryMat_mem_unitary c hU
  have hca : ∀ x y : Fin (c + q) → Qubit,
      ‖decodeFiniteMat (c + q) (finiteEntryBits (c + q) p) U_hat_c x y -
        controlledUnitaryMat c U x y‖ ≤ (2 : ℝ) ^ (-(finiteEntryBits (c + q) p : ℝ)) := by
    rw [decodeFiniteMat_controlled]
    exact controlledUnitaryMat_entry_approx c (two_rpow_neg_pos _).le happrox
  obtain ⟨φ, hφ⟩ := hunif (controlledUnitaryMat c U) hUc hca
  refine ⟨⟨φ, hφ⟩, fun Y _ M ρ => ?_⟩
  exact (directUnitaryPOVM_tvDist_le_opNorm_phase (evalCliffordTWord (finiteSynth (c + q) p U_hat_c))
    (controlledUnitaryMat c U) (evalCliffordTWord_mem_unitary _) hUc M φ ρ).trans hφ

/-! ### `UniformSolovayKitaevSpec` & Conversion to `SolovayKitaevSpec` -/

/-- Uniform finite-input Solovay–Kitaev specification: exposes ONE explicit step-counted algorithm
    `synthComp q p U_hat` taking ONLY a finite `entryBits q p`-bit integer matrix `U_hat`
    (NEVER the exact unitary `U`!). -/
structure UniformSolovayKitaevSpec where
  polyDeg : ℕ
  constC : ℝ
  constC_pos : 0 < constC
  gateCount : ℕ → ℕ → ℕ
  gateCount_poly : ∀ (q p : ℕ), 1 ≤ p →
    (gateCount q p : ℝ) ≤ constC * ((2 ^ q : ℝ) ^ polyDeg) * (p : ℝ) ^ polyDeg
  entryBits : ℕ → ℕ → ℕ
  entryBits_linear : ∀ (q p : ℕ), 1 ≤ p →
    (entryBits q p : ℝ) ≤ constC * ((2 ^ q : ℝ) ^ polyDeg) * (p : ℝ)
  bitOps : ℕ → ℕ → ℕ
  bitOps_poly : ∀ (q p : ℕ), 1 ≤ p →
    (bitOps q p : ℝ) ≤ constC * ((2 ^ q : ℝ) ^ polyDeg) * (p : ℝ) ^ polyDeg
  synthComp : (q p : ℕ) → FiniteEntryMat q (entryBits q p) → SynthComp (List (CliffordTGate q))
  synth_len_le : ∀ (q p : ℕ), 1 ≤ p → ∀ U_hat, (synthComp q p U_hat).val.length ≤ gateCount q p
  synth_steps_le : ∀ (q p : ℕ), 1 ≤ p → ∀ U_hat, (synthComp q p U_hat).steps ≤ bitOps q p
  synth_steps_pos : ∀ (q p : ℕ), 1 ≤ p → ∀ U_hat, 1 ≤ (synthComp q p U_hat).steps
  synth_len_le_steps : ∀ (q p : ℕ), 1 ≤ p → ∀ U_hat,
    (synthComp q p U_hat).val.length ≤ (synthComp q p U_hat).steps
  synth_uniform_approx : ∀ (q p : ℕ), 1 ≤ p →
    ∀ (U_hat : FiniteEntryMat q (entryBits q p)) (U : Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ),
      U ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ →
      (∀ x y, ‖decodeFiniteMat q (entryBits q p) U_hat x y - U x y‖ ≤
        (2 : ℝ) ^ (-(entryBits q p : ℝ))) →
      ∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (synthComp q p U_hat).val - U‖ ≤
          (2 : ℝ) ^ (-(p : ℝ))

/-- Nearest-dyadic rounding of a complex number `z` to `b` fractional bits. -/
noncomputable def roundComplexEntry (b : ℕ) (z : ℂ) : FPC :=
  (⌊z.re * (2 : ℝ) ^ b + 1 / 2⌋, ⌊z.im * (2 : ℝ) ^ b + 1 / 2⌋)

/-- Nearest-dyadic rounding of a complex matrix `U_hat` to a `FiniteEntryMat q b`. -/
noncomputable def roundComplexMat (q b : ℕ) (U_hat : Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ) :
    FiniteEntryMat q b :=
  Matrix.of fun x y => roundComplexEntry b (U_hat x y)

private lemma roundComplexEntry_err (b : ℕ) (z : ℂ) :
    ‖decodeFiniteEntry b (roundComplexEntry b z) - z‖ ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
  have hreal : ∀ r : ℝ, |dyadic b ⌊r * (2 : ℝ) ^ b + 1 / 2⌋ - r| ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by
    intro r
    have hfl1 : (⌊r * (2 : ℝ) ^ b + 1 / 2⌋ : ℝ) ≤ r * (2 : ℝ) ^ b + 1 / 2 := Int.floor_le _
    have hfl2 : r * (2 : ℝ) ^ b + 1 / 2 - 1 < (⌊r * (2 : ℝ) ^ b + 1 / 2⌋ : ℝ) := Int.sub_one_lt_floor _
    have habs : |(⌊r * (2 : ℝ) ^ b + 1 / 2⌋ : ℝ) - r * (2 : ℝ) ^ b| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith only [hfl1, hfl2]
    have hdiff : dyadic b ⌊r * (2 : ℝ) ^ b + 1 / 2⌋ - r =
        ((⌊r * (2 : ℝ) ^ b + 1 / 2⌋ : ℝ) - r * (2 : ℝ) ^ b) * (2 : ℝ) ^ (-(b : ℝ)) := by
      dsimp only [dyadic]
      have hinv := two_rpow_neg_mul_two_pow b
      linear_combination r * hinv
    rw [hdiff, abs_mul, abs_of_pos (two_rpow_neg_pos b)]
    exact mul_le_mul_of_nonneg_right habs (two_rpow_neg_pos b).le
  have hre := hreal z.re
  have him := hreal z.im
  have hsq : ‖decodeFiniteEntry b (roundComplexEntry b z) - z‖ ^ 2 ≤
      ((3 / 4 : ℝ) * (2 : ℝ) ^ (-(b : ℝ))) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [decodeFiniteEntry, roundComplexEntry, Complex.sub_re, Complex.sub_im, ← sq]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hre 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) him 2
    rw [sq_abs] at h1 h2
    have hpos := sq_nonneg ((2 : ℝ) ^ (-(b : ℝ)))
    nlinarith only [h1, h2, hpos]
  have hnn : 0 ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) := by positivity
  nlinarith only [hsq, norm_nonneg (decodeFiniteEntry b (roundComplexEntry b z) - z), hnn]

/-- Convert ANY `UniformSolovayKitaevSpec` into a `SolovayKitaevSpec` (which rounds the complex
    input `U_hat` to `usk.entryBits q p` bits and calls `usk.synthComp`, STILL never inspecting `U`!). -/
noncomputable def UniformSolovayKitaevSpec.toSolovayKitaevSpec (usk : UniformSolovayKitaevSpec) :
    SolovayKitaevSpec where
  polyDeg := usk.polyDeg
  constC := usk.constC + 2
  constC_pos := by linarith only [usk.constC_pos]
  gateCount := usk.gateCount
  gateCount_poly := fun q p hp => by
    refine (usk.gateCount_poly q p hp).trans ?_
    have hnn : 0 ≤ ((2 ^ q : ℝ) ^ usk.polyDeg) * (p : ℝ) ^ usk.polyDeg := by positivity
    nlinarith only [hnn]
  entryBits := fun q p => usk.entryBits q p + 2
  entryBits_linear := fun q p hp => by
    push_cast
    have h1 := usk.entryBits_linear q p hp
    have h2q : (1 : ℝ) ≤ (2 ^ q : ℝ) ^ usk.polyDeg := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    nlinarith only [h1, h2q, hp1]
  bitOps := usk.bitOps
  bitOps_poly := fun q p hp => by
    refine (usk.bitOps_poly q p hp).trans ?_
    have hnn : 0 ≤ ((2 ^ q : ℝ) ^ usk.polyDeg) * (p : ℝ) ^ usk.polyDeg := by positivity
    nlinarith only [hnn]
  synth_approx := fun q p U U_hat hU hp happrox => by
    let U_hat_fin := roundComplexMat q (usk.entryBits q p) U_hat
    have hfin_approx : ∀ x y,
        ‖decodeFiniteMat q (usk.entryBits q p) U_hat_fin x y - U x y‖ ≤
          (2 : ℝ) ^ (-(usk.entryBits q p : ℝ)) := fun x y => by
      have hr : ‖decodeFiniteMat q (usk.entryBits q p) U_hat_fin x y - U_hat x y‖ ≤
          (3 / 4 : ℝ) * (2 : ℝ) ^ (-(usk.entryBits q p : ℝ)) :=
        roundComplexEntry_err (usk.entryBits q p) (U_hat x y)
      have ha : ‖U_hat x y - U x y‖ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(usk.entryBits q p : ℝ)) := by
        refine (happrox x y).trans ?_
        have heq : (2 : ℝ) ^ (-((usk.entryBits q p + 2 : ℕ) : ℝ)) =
            (1 / 4 : ℝ) * (2 : ℝ) ^ (-(usk.entryBits q p : ℝ)) := by
          rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℝ)) by norm_num,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; push_cast; ring
        exact heq.le
      have htri : decodeFiniteMat q (usk.entryBits q p) U_hat_fin x y - U x y =
          (decodeFiniteMat q (usk.entryBits q p) U_hat_fin x y - U_hat x y) + (U_hat x y - U x y) := by ring
      rw [htri]
      exact (norm_add_le _ _).trans (by linarith only [hr, ha])
    obtain ⟨φ, hφ⟩ := usk.synth_uniform_approx q p hp U_hat_fin U hU hfin_approx
    exact ⟨(usk.synthComp q p U_hat_fin).val, φ, usk.synth_len_le q p hp U_hat_fin, hφ⟩

/-- The certified unconditional `UniformSolovayKitaevSpec` instance backed by `finiteSynthComp`. -/
noncomputable def uniformSolovayKitaevInstance : UniformSolovayKitaevSpec where
  polyDeg := finitePolyDeg
  constC := finiteConstC
  constC_pos := finiteConstC_pos
  gateCount := finiteGateCount
  gateCount_poly := finiteGateCount_poly
  entryBits := finiteEntryBits
  entryBits_linear := finiteEntryBits_linear
  bitOps := finiteBitOps
  bitOps_poly := finiteBitOps_poly
  synthComp := finiteSynthComp
  synth_len_le := fun q p hp U_hat => (finiteSynthComp_resources q p hp U_hat).1
  synth_steps_le := fun q p hp U_hat => (finiteSynthComp_resources q p hp U_hat).2.1
  synth_steps_pos := fun q p hp U_hat => (finiteSynthComp_resources q p hp U_hat).2.2.1
  synth_len_le_steps := fun q p hp U_hat => (finiteSynthComp_resources q p hp U_hat).2.2.2.1
  synth_uniform_approx := fun q p hp U_hat U hU happrox =>
    (finiteSynth_uniform_spec q p hp U_hat).2.2.2.2 U hU happrox

/-- Drop-in `SolovayKitaevSpec` instance backed by the uniform finite-input synthesizer. -/
noncomputable def finiteSolovayKitaevInstance : SolovayKitaevSpec :=
  uniformSolovayKitaevInstance.toSolovayKitaevSpec

/-! ### Concrete Regression Tests (Item 01 Uniformity, Step Count, & Controlled Synthesis) -/

private lemma norm_exp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) - Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    congr 2; push_cast; ring
  have hsin : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) - Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) =
      2 * Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hmul1 : ((θ / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((θ / 2 : ℝ) : ℂ) := mul_comm _ _
    rw [hmul1]
    have hI2 : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [hI2]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [h1, hsin, norm_mul, mul_comm (Complex.I : ℂ) _, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hsin_le : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin_le
  linarith only [hsin_le]

private lemma exp_I_ne_one_of_pos_lt_one {θ : ℝ} (hpos : 0 < θ) (hlt : θ < 1) :
    Complex.exp (Complex.I * (θ : ℂ)) ≠ 1 := by
  intro heq
  have him := congrArg Complex.im heq
  rw [mul_comm, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith only [hlt, Real.pi_gt_three])
  linarith only [him, hsin_pos]

/-- **Regression 1 (Uniformity over distinct unitaries under ONE fixed finite `U_hat`):**
    Fix `q = 1, p = 2` and ONE `FiniteEntryMat 1 (finiteEntryBits 1 2)` (`U_hat = I_hat`).
    There exist TWO DISTINCT exact unitaries `U₁ ≠ U₂` both inside `U_hat`'s `2^{-b}` ball such that
    the **IDENTICAL** Clifford+T word `w := finiteSynth 1 2 U_hat` approximates BOTH `U₁` and `U₂`
    up to global phase to L2 operator norm `≤ 2^{-2}`! -/
theorem finiteSynth_uniform_two_unitaries_regression :
    let b := finiteEntryBits 1 2
    let U_hat : FiniteEntryMat 1 b := Matrix.of fun x y => if x = y then fpcOne b else fpcZero
    let w := finiteSynth 1 2 U_hat
    ∃ (U₁ U₂ : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ),
      U₁ ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ ∧
      U₂ ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ ∧
      U₁ ≠ U₂ ∧
      (∀ x y, ‖decodeFiniteMat 1 b U_hat x y - U₁ x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ))) ∧
      (∀ x y, ‖decodeFiniteMat 1 b U_hat x y - U₂ x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ))) ∧
      (∃ φ₁ : ℝ, ‖Complex.exp (Complex.I * (φ₁ : ℂ)) • evalCliffordTWord w - U₁‖ ≤ (2 : ℝ) ^ (-(2 : ℝ))) ∧
      (∃ φ₂ : ℝ, ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • evalCliffordTWord w - U₂‖ ≤ (2 : ℝ) ^ (-(2 : ℝ))) := by
  set b := finiteEntryBits 1 2
  set U_hat : FiniteEntryMat 1 b := Matrix.of fun x y => if x = y then fpcOne b else fpcZero
  set θ : ℝ := (2 : ℝ) ^ (-(b : ℝ)) / 2
  let U₁ : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ := 1
  let U₂ : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ := liftSingleQubitGate 0 (phase1Mat θ)
  have hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ := Submonoid.one_mem _
  have hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ :=
    liftSingleQubitGate_mem_unitary' 0 (phase1Mat_mem_unitary θ)
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt1 : θ < 1 := by
    have : (2 : ℝ) ^ (-(b : ℝ)) ≤ 1 := two_rpow_neg_le_one b
    dsimp only [θ]; linarith only [this]
  have hne : U₁ ≠ U₂ := by
    intro heq
    have h11 := congrFun₂ heq (fun _ => (1 : Qubit)) (fun _ => (1 : Qubit))
    simp [U₁, U₂, liftSingleQubitGate, phase1Mat] at h11
    exact exp_I_ne_one_of_pos_lt_one hθ_pos hθ_lt1 h11.symm
  have hdec : decodeFiniteMat 1 b U_hat = 1 := by
    ext x y; simp only [decodeFiniteMat, U_hat, Matrix.of_apply, Matrix.one_apply]
    split_ifs <;> simp [decodeFiniteEntry_one, decodeFiniteEntry_zero]
  have hap1 : ∀ x y, ‖decodeFiniteMat 1 b U_hat x y - U₁ x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := fun x y => by
    rw [hdec]; simp [U₁]
  have hap2 : ∀ x y, ‖decodeFiniteMat 1 b U_hat x y - U₂ x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := fun x y => by
    rw [hdec]
    by_cases hxy : x = y
    · subst hxy
      simp only [Matrix.one_apply_eq, U₂, liftSingleQubitGate, implies_true, ↓reduceIte]
      rcases qubit_cases (x 0) with hx0 | hx1
      · simp [hx0, phase1Mat]
      · simp only [hx1, phase1Mat]
        rw [norm_sub_rev]
        exact (norm_exp_I_sub_one_le θ).trans (by rw [abs_of_pos hθ_pos]; dsimp only [θ]; linarith only [two_rpow_neg_pos b])
    · have h0ne : x 0 ≠ y 0 := fun h => hxy (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
      simp only [Matrix.one_apply_ne hxy, U₂, liftSingleQubitGate]
      rcases qubit_cases (x 0) with hx0 | hx1 <;> rcases qubit_cases (y 0) with hy0 | hy1
      · exact False.elim (h0ne (by rw [hx0, hy0]))
      · simp [hx0, hy1, phase1Mat]
      · simp [hx1, hy0, phase1Mat]
      · exact False.elim (h0ne (by rw [hx1, hy1]))
  have hunif := (finiteSynth_uniform_spec 1 2 (by norm_num) U_hat).2.2.2.2
  exact ⟨U₁, U₂, hU₁, hU₂, hne, hap1, hap2, hunif U₁ hU₁ hap1, hunif U₂ hU₂ hap2⟩

/-- **Regression 2 (Non-trivial genuine step count):**
    For EVERY `U_hat : FiniteEntryMat 1 (finiteEntryBits 1 1)`, `finiteSynthSteps 1 1 U_hat` is
    at least `1000`, at least the synthesized word length, and at most `finiteBitOps 1 1`. -/
theorem finiteSynth_steps_nontrivial_regression
    (U_hat : FiniteEntryMat 1 (finiteEntryBits 1 1)) :
    1000 ≤ finiteSynthSteps 1 1 U_hat ∧
    (finiteSynth 1 1 U_hat).length ≤ finiteSynthSteps 1 1 U_hat ∧
    finiteSynthSteps 1 1 U_hat ≤ finiteBitOps 1 1 := by
  obtain ⟨_, hst, _, hls, h1000⟩ := finiteSynthComp_resources 1 1 (by norm_num) U_hat
  exact ⟨h1000 (le_refl 1), hls, hst⟩

/-- **Regression 3 (Controlled-gate Lemma G.1 uniformity on `c = 1, q = 1, p = 2`, 0 ancillas):**
    ONE fixed `U_hat` yields ONE 2-qubit Clifford+T word `w` approximating BOTH `C^1(U₁)` and
    `C^1(U₂)` (`U₁ ≠ U₂`) to spectral error `≤ 2^{-2}` and POVM TV distortion `≤ 2^{-2}` on every
    mixed state `ρ` and POVM `M`! -/
theorem finiteLemAppSynthesis_ctrl_regression :
    let b := finiteEntryBits (1 + 1) 2
    let U_hat : FiniteEntryMat 1 b := Matrix.of fun x y => if x = y then fpcOne b else fpcZero
    let w := finiteSynth (1 + 1) 2 (controlledFiniteEntryMat 1 1 b U_hat)
    ∃ (U₁ U₂ : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ)
      (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ)
      (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ),
      U₁ ≠ U₂ ∧
      (∃ φ₁ : ℝ, ‖Complex.exp (Complex.I * (φ₁ : ℂ)) • evalCliffordTWord w - controlledUnitaryMat 1 U₁‖ ≤
        (2 : ℝ) ^ (-(2 : ℝ))) ∧
      (∃ φ₂ : ℝ, ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • evalCliffordTWord w - controlledUnitaryMat 1 U₂‖ ≤
        (2 : ℝ) ^ (-(2 : ℝ))) ∧
      (∀ (Y : Type) [Fintype Y] (M : POVM Y (Fin (1 + 1) → Qubit)) (ρ : MState (Fin (1 + 1) → Qubit)),
        tvDist ((directUnitaryPOVM (evalCliffordTWord w) (evalCliffordTWord_mem_unitary w) M).measure ρ)
               ((directUnitaryPOVM (controlledUnitaryMat 1 U₁) (controlledUnitaryMat_mem_unitary 1 hU₁) M).measure ρ) ≤
          (2 : ℝ) ^ (-(2 : ℝ)) ∧
        tvDist ((directUnitaryPOVM (evalCliffordTWord w) (evalCliffordTWord_mem_unitary w) M).measure ρ)
               ((directUnitaryPOVM (controlledUnitaryMat 1 U₂) (controlledUnitaryMat_mem_unitary 1 hU₂) M).measure ρ) ≤
          (2 : ℝ) ^ (-(2 : ℝ))) := by
  set b := finiteEntryBits (1 + 1) 2
  set U_hat : FiniteEntryMat 1 b := Matrix.of fun x y => if x = y then fpcOne b else fpcZero
  set θ : ℝ := (2 : ℝ) ^ (-(b : ℝ)) / 2
  let U₁ : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ := 1
  let U₂ : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ := liftSingleQubitGate 0 (phase1Mat θ)
  have hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ := Submonoid.one_mem _
  have hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ :=
    liftSingleQubitGate_mem_unitary' 0 (phase1Mat_mem_unitary θ)
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt1 : θ < 1 := by
    have : (2 : ℝ) ^ (-(b : ℝ)) ≤ 1 := two_rpow_neg_le_one b
    dsimp only [θ]; linarith only [this]
  have hne : U₁ ≠ U₂ := by
    intro heq
    have h11 := congrFun₂ heq (fun _ => (1 : Qubit)) (fun _ => (1 : Qubit))
    simp [U₁, U₂, liftSingleQubitGate, phase1Mat] at h11
    exact exp_I_ne_one_of_pos_lt_one hθ_pos hθ_lt1 h11.symm
  have hdec : decodeFiniteMat 1 b U_hat = 1 := by
    ext x y; simp only [decodeFiniteMat, U_hat, Matrix.of_apply, Matrix.one_apply]
    split_ifs <;> simp [decodeFiniteEntry_one, decodeFiniteEntry_zero]
  have hap1 : ∀ x y, ‖decodeFiniteMat 1 b U_hat x y - U₁ x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := fun x y => by
    rw [hdec]; simp [U₁]
  have hap2 : ∀ x y, ‖decodeFiniteMat 1 b U_hat x y - U₂ x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := fun x y => by
    rw [hdec]
    by_cases hxy : x = y
    · subst hxy
      simp only [Matrix.one_apply_eq, U₂, liftSingleQubitGate, implies_true, ↓reduceIte]
      rcases qubit_cases (x 0) with hx0 | hx1
      · simp [hx0, phase1Mat]
      · simp only [hx1, phase1Mat]
        rw [norm_sub_rev]
        exact (norm_exp_I_sub_one_le θ).trans (by rw [abs_of_pos hθ_pos]; dsimp only [θ]; linarith only [two_rpow_neg_pos b])
    · have h0ne : x 0 ≠ y 0 := fun h => hxy (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
      simp only [Matrix.one_apply_ne hxy, U₂, liftSingleQubitGate]
      rcases qubit_cases (x 0) with hx0 | hx1 <;> rcases qubit_cases (y 0) with hy0 | hy1
      · exact False.elim (h0ne (by rw [hx0, hy0]))
      · simp [hx0, hy1, phase1Mat]
      · simp [hx1, hy0, phase1Mat]
      · exact False.elim (h0ne (by rw [hx1, hy1]))
  have hlem := (finiteLemAppSynthesis 1 1 2 (by norm_num) U_hat).2.2.2.2.2.2.2
  obtain ⟨hsp1, htv1⟩ := hlem U₁ hU₁ hap1
  obtain ⟨hsp2, htv2⟩ := hlem U₂ hU₂ hap2
  exact ⟨U₁, U₂, hU₁, hU₂, hne, hsp1, hsp2, fun Y _ M ρ => ⟨htv1 Y M ρ, htv2 Y M ρ⟩⟩

end UniformFiniteSynthesis

end WUP.Foundations
