import WUP.ADAPTGradients.OperationalPropL2
import WUP.ADAPTGradients.HugginsCore
import WUP.GeneralTomography.CompiledProtoCore

/-!
# Operational Coherent Gradient Estimation (`WUP.ADAPTGradients.HugginsCoherentGrad`)

Proves `OperationalCoherentGradSpec` (`[Huggins22, SI Thm. 2 & Thm. 6]`, `app_extensions.tex:389–398`)
as an explicit black-box `StatePrepQueryProgram n (Fin M → ℝ)` with **ZERO axioms** and **ZERO
external coherent-gradient hypotheses**:

1. **Section 1 (`AbstractQueryCircuit`):**
   Abstract black-box query circuits `AbstractQueryStep W n` over any finite work register
   `[Fintype W] [DecidableEq W] [Zero W]`, with exact combinators:
   - `invertSteps`: `evalUnitary (invertSteps l) U = (evalUnitary l U)ᴴ`, exact query count;
   - `repeatSteps`: `evalUnitary (repeatSteps r l) U = (evalUnitary l U) ^ r`, `r * queryCount`;
   - `liftCtrlSteps`: controlled execution on `C × W`, exact query count;
   - `equivSteps`: transport across `W₁ ≃ W₂`, exact query count;
   - `compileToProg`: embeds any `W` into `QubitVec (Nat.clog 2 (Fintype.card W))` preserving `0 ↦ 0`,
     exact `queryCount`, and exact Born-rule event probabilities of `StatePrepQueryProgram`.
2. **Section 2 (`TwoQueryBlockEncoding`):**
   For any `(n M N' m' : ℕ)`, observables `G : Fin M → HermitianMat (QubitVec n) ℂ`, real weights
   `w : Fin (m' + 1) → ℝ` (`0 < ∑ |w r|`), and real step `s > 0`, constructs an explicit **2-query**
   `AbstractQueryStep` sequence `uBlockSteps` (`1 callU + 1 callUAdj` + `0`-query `localU`s) whose
   reindexed unitary `uBlockMat` on `(Qubit × Fin (m' + 1) × QubitVec n) × (Fin M → Fin (N' + 1))`
   has exact `zeroBlock = Matrix.diagonal (fun x => ((∑ r, w r * Im ⟨ψ | exp(i s (r+1) A(x)) | ψ⟩) / S_w : ℝ))`.
3. **Section 3 (`CompiledCleanSimCircuit`):**
   Compiles `WUP.BlockEncoding.cleanSimUnitary (uBlockMat U_prep) t_sim r_sim m_sim` **EXACTLY**
   (matrix equality!) as an `AbstractQueryStep` sequence `cleanSimSteps` with
   `queryCount = 6 * r_sim * m_sim` (using `m_sim` controlled calls to `uBlockSteps` per `taylorSelect`,
   `invertSteps` for `Wᴴ`, and `repeatSteps r_sim` for the `r_sim` OAA steps).
4. **Section 4 (`MedianBoostedQueryCircuit`):**
   Runs `b_med = 2 * k_med + 1` sequential single-run QFT circuits on disjoint grid registers
   `Fin b_med → (Fin M → Fin (N' + 1))` sharing ONE clean `TaylorAnc` + `QubitVec n` workspace via
   `WUP.GeneralTomography.clean_sim_general_anc_of_ge`, proving:
   - exact operational query count `b_med * (6 * r_sim * m_sim)`,
   - exact `L2` state error `≤ (b_med : ℝ) * ξ_sim` against the ideal `b_med`-copy product state,
   - exact Born-rule TV + `WUP.Foundations.lem_median_amp` + union bound over `Fin M` giving
     simultaneous accuracy `≥ 7/8 ≥ 2/3` for EVERY unknown `U_prep`.
5. **Section 5 (`OperationalCoherentGradBuilder`):**
   Handles `M = 0` and `muL2 ≤ ε` with `queryCount = 0`, proves the polylogarithmic query-count
   bound `constC * (muL2 / ε) * (paperLog (max 2 (M * (1 + muL2 / ε)))) ^ logExp`, and exports
   `operationalCoherentGrad_of_core`.
6. **Section 6 (`UnconditionalOperationalCoherentGrad`):**
   Wires `WUP.ADAPTGradients.huggins_single_run_spec` from `WUP.ADAPTGradients.HugginsCore` into
   `hugginsSingleRunCore` and exports **`operationalCoherentGradInstance : OperationalCoherentGradSpec`**
   (100% unconditional — ZERO axioms, ZERO external coherent-gradient hypotheses!).
-/

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.GeneralTomography
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

local instance instDecidableEqTaylorAncHuggins (m : ℕ) (A : Type) [DecidableEq A] :
    DecidableEq (TaylorAnc m A) :=
  @instDecidableEqProd _ _ inferInstance
    (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance inferInstance))

/-! ## Section 1: Abstract Query Circuits, Combinators & Compilation to `StatePrepQueryProgram` -/

section AbstractQueryCircuit

/-- Unitary group is closed under conjugate transpose. -/
lemma unitaryGroup_conjTranspose_mem {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hU' := Matrix.mem_unitaryGroup_iff'.mp hU
  rwa [Matrix.star_eq_conjTranspose] at hU'

/-- Reindex a square matrix along an equivalence `e : α ≃ β` (`M' b₁ b₂ = M (e.symm b₁) (e.symm b₂)`). -/
def reindexMat {α β : Type} (e : α ≃ β) (M : Matrix α α ℂ) : Matrix β β ℂ :=
  Matrix.of fun b₁ b₂ => M (e.symm b₁) (e.symm b₂)

lemma reindexMat_one {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    reindexMat e (1 : Matrix α α ℂ) = 1 := by
  ext b₁ b₂
  simp only [reindexMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : b₁ = b₂
  · subst h; simp
  · have h' : e.symm b₁ ≠ e.symm b₂ := fun hc => h (e.symm.injective hc)
    simp [h, h']

lemma reindexMat_mul {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (A B : Matrix α α ℂ) :
    reindexMat e (A * B) = reindexMat e A * reindexMat e B := by
  ext b₁ b₂
  simp only [reindexMat, Matrix.of_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm

lemma reindexMat_conjTranspose {α β : Type} (e : α ≃ β) (M : Matrix α α ℂ) :
    (reindexMat e M)ᴴ = reindexMat e Mᴴ := by
  ext b₁ b₂
  simp [reindexMat, Matrix.conjTranspose_apply]

lemma reindexMat_pow {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : Matrix α α ℂ) (r : ℕ) :
    reindexMat e (M ^ r) = (reindexMat e M) ^ r := by
  induction r with
  | zero => simp [reindexMat_one]
  | succ r ih => rw [pow_succ, pow_succ, reindexMat_mul, ih]

lemma reindexMat_neg {α β : Type} (e : α ≃ β) (M : Matrix α α ℂ) :
    reindexMat e (-M) = -(reindexMat e M) := by
  ext b₁ b₂; simp [reindexMat]

lemma reindexMat_symm {α β : Type} (e : α ≃ β) (M : Matrix β β ℂ) :
    reindexMat e (reindexMat e.symm M) = M := by
  ext b₁ b₂; simp [reindexMat]

lemma reindexMat_trans {α β γ : Type} (e₁ : α ≃ β) (e₂ : β ≃ γ) (M : Matrix α α ℂ) :
    reindexMat (e₁.trans e₂) M = reindexMat e₂ (reindexMat e₁ M) := by
  ext c₁ c₂; simp [reindexMat]

lemma reindexMat_unitary {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    reindexMat e U ∈ Matrix.unitaryGroup β ℂ := by
  have hU1 : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, reindexMat_conjTranspose,
    ← reindexMat_mul, hU1, reindexMat_one]

/-- Single black-box query circuit step on abstract finite work register `W` and `n`-qubit data. -/
inductive AbstractQueryStep (W : Type) [Fintype W] [DecidableEq W] (n : ℕ) : Type
  | localU (U : Matrix (W × QubitVec n) (W × QubitVec n) ℂ)
      (hU : U ∈ Matrix.unitaryGroup (W × QubitVec n) ℂ)
  | callU
  | callUAdj
  | callCtrlU (ctrl : W → Bool)
  | callCtrlUAdj (ctrl : W → Bool)

/-- Indicator of whether an `AbstractQueryStep` queries `U_prep` / `U_prep†`. -/
def AbstractQueryStep.isQuery {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} :
    AbstractQueryStep W n → Bool
  | .localU _ _ => false
  | .callU => true
  | .callUAdj => true
  | .callCtrlU _ => true
  | .callCtrlUAdj _ => true

/-- Exact unitary semantics of one `AbstractQueryStep`. -/
def AbstractQueryStep.toUnitary {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (step : AbstractQueryStep W n) (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    Matrix (W × QubitVec n) (W × QubitVec n) ℂ :=
  match step with
  | .localU U _ => U
  | .callU => (1 : Matrix W W ℂ) ⊗ₖ U_prep
  | .callUAdj => (1 : Matrix W W ℂ) ⊗ₖ U_prepᴴ
  | .callCtrlU ctrl => ctrlDataUnitary ctrl U_prep
  | .callCtrlUAdj ctrl => ctrlDataUnitary ctrl U_prepᴴ

lemma AbstractQueryStep.toUnitary_mem {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (step : AbstractQueryStep W n) {U_prep : Matrix (QubitVec n) (QubitVec n) ℂ}
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    step.toUnitary U_prep ∈ Matrix.unitaryGroup (W × QubitVec n) ℂ := by
  have hU_adj := unitaryGroup_conjTranspose_mem hU
  cases step with
  | localU _ hV => exact hV
  | callU =>
    rw [AbstractQueryStep.toUnitary, ← ctrlDataUnitary_true]
    exact ctrlDataUnitary_mem_unitary _ hU
  | callUAdj =>
    rw [AbstractQueryStep.toUnitary, ← ctrlDataUnitary_true]
    exact ctrlDataUnitary_mem_unitary _ hU_adj
  | callCtrlU ctrl => exact ctrlDataUnitary_mem_unitary ctrl hU
  | callCtrlUAdj ctrl => exact ctrlDataUnitary_mem_unitary ctrl hU_adj

/-- Exact unitary semantics of a list of `AbstractQueryStep`s (list head applied first). -/
def AbstractQueryStep.evalUnitary {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} :
    List (AbstractQueryStep W n) → Matrix (QubitVec n) (QubitVec n) ℂ →
    Matrix (W × QubitVec n) (W × QubitVec n) ℂ
  | [], _ => 1
  | s :: rest, U_prep => AbstractQueryStep.evalUnitary rest U_prep * s.toUnitary U_prep

lemma AbstractQueryStep.evalUnitary_append {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (l₁ l₂ : List (AbstractQueryStep W n)) (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    AbstractQueryStep.evalUnitary (l₁ ++ l₂) U_prep =
      AbstractQueryStep.evalUnitary l₂ U_prep * AbstractQueryStep.evalUnitary l₁ U_prep := by
  induction l₁ with
  | nil => simp [AbstractQueryStep.evalUnitary]
  | cons s rest ih =>
    simp only [List.cons_append, AbstractQueryStep.evalUnitary, ih, Matrix.mul_assoc]

lemma AbstractQueryStep.evalUnitary_mem {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (steps : List (AbstractQueryStep W n)) {U_prep : Matrix (QubitVec n) (QubitVec n) ℂ}
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    AbstractQueryStep.evalUnitary steps U_prep ∈ Matrix.unitaryGroup (W × QubitVec n) ℂ := by
  induction steps with
  | nil => exact Submonoid.one_mem _
  | cons s rest ih => exact Submonoid.mul_mem _ ih (s.toUnitary_mem hU)

/-- Operational query count of an `AbstractQueryStep` list. -/
def AbstractQueryStep.queryCount {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (steps : List (AbstractQueryStep W n)) : ℕ :=
  (steps.filter AbstractQueryStep.isQuery).length

lemma AbstractQueryStep.queryCount_nil {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} :
    AbstractQueryStep.queryCount ([] : List (AbstractQueryStep W n)) = 0 := rfl

lemma AbstractQueryStep.queryCount_append {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (l₁ l₂ : List (AbstractQueryStep W n)) :
    AbstractQueryStep.queryCount (l₁ ++ l₂) =
      AbstractQueryStep.queryCount l₁ + AbstractQueryStep.queryCount l₂ := by
  simp [AbstractQueryStep.queryCount, List.filter_append]

/-- Stepwise adjoint of an `AbstractQueryStep`. -/
def AbstractQueryStep.invert {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} :
    AbstractQueryStep W n → AbstractQueryStep W n
  | .localU U hU => .localU Uᴴ (unitaryGroup_conjTranspose_mem hU)
  | .callU => .callUAdj
  | .callUAdj => .callU
  | .callCtrlU ctrl => .callCtrlUAdj ctrl
  | .callCtrlUAdj ctrl => .callCtrlU ctrl

lemma AbstractQueryStep.invert_isQuery {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (s : AbstractQueryStep W n) : s.invert.isQuery = s.isQuery := by
  cases s <;> rfl

lemma AbstractQueryStep.invert_toUnitary {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (s : AbstractQueryStep W n) (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    s.invert.toUnitary U_prep = (s.toUnitary U_prep)ᴴ := by
  cases s with
  | localU U _ => rfl
  | callU =>
    simp only [AbstractQueryStep.invert, AbstractQueryStep.toUnitary, ← ctrlDataUnitary_true,
      ctrlDataUnitary_conjTranspose]
  | callUAdj =>
    simp only [AbstractQueryStep.invert, AbstractQueryStep.toUnitary, ← ctrlDataUnitary_true,
      ctrlDataUnitary_conjTranspose, Matrix.conjTranspose_conjTranspose]
  | callCtrlU ctrl =>
    simp only [AbstractQueryStep.invert, AbstractQueryStep.toUnitary, ctrlDataUnitary_conjTranspose]
  | callCtrlUAdj ctrl =>
    simp only [AbstractQueryStep.invert, AbstractQueryStep.toUnitary, ctrlDataUnitary_conjTranspose,
      Matrix.conjTranspose_conjTranspose]

/-- Adjoint circuit obtained by reversing a step list and inverting each step. -/
def invertSteps {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (steps : List (AbstractQueryStep W n)) : List (AbstractQueryStep W n) :=
  (steps.map AbstractQueryStep.invert).reverse

lemma invertSteps_evalUnitary {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (steps : List (AbstractQueryStep W n)) (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    AbstractQueryStep.evalUnitary (invertSteps steps) U_prep =
      (AbstractQueryStep.evalUnitary steps U_prep)ᴴ := by
  induction steps with
  | nil => simp [invertSteps, AbstractQueryStep.evalUnitary]
  | cons s rest ih =>
    simp only [invertSteps, List.map_cons, List.reverse_cons] at ih ⊢
    rw [AbstractQueryStep.evalUnitary_append, AbstractQueryStep.evalUnitary,
      AbstractQueryStep.evalUnitary, AbstractQueryStep.evalUnitary, Matrix.one_mul, ih,
      s.invert_toUnitary, Matrix.conjTranspose_mul]

lemma invertSteps_queryCount {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (steps : List (AbstractQueryStep W n)) :
    AbstractQueryStep.queryCount (invertSteps steps) = AbstractQueryStep.queryCount steps := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    simp only [invertSteps, List.map_cons, List.reverse_cons] at ih ⊢
    rw [AbstractQueryStep.queryCount_append, ih]
    simp only [AbstractQueryStep.queryCount, List.filter_cons, s.invert_isQuery]
    cases s.isQuery <;> simp [Nat.add_comm]

/-- Repeat an `AbstractQueryStep` list `r` times (`evalUnitary = M ^ r`). -/
def repeatSteps {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} :
    ℕ → List (AbstractQueryStep W n) → List (AbstractQueryStep W n)
  | 0, _ => []
  | r + 1, steps => repeatSteps r steps ++ steps

lemma repeatSteps_evalUnitary {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (r : ℕ) (steps : List (AbstractQueryStep W n)) (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    AbstractQueryStep.evalUnitary (repeatSteps r steps) U_prep =
      (AbstractQueryStep.evalUnitary steps U_prep) ^ r := by
  induction r with
  | zero => simp [repeatSteps, AbstractQueryStep.evalUnitary]
  | succ r ih =>
    rw [repeatSteps, AbstractQueryStep.evalUnitary_append, ih, pow_succ']

lemma repeatSteps_queryCount {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (r : ℕ) (steps : List (AbstractQueryStep W n)) :
    AbstractQueryStep.queryCount (repeatSteps r steps) = r * AbstractQueryStep.queryCount steps := by
  induction r with
  | zero => simp [repeatSteps, AbstractQueryStep.queryCount]
  | succ r ih =>
    rw [repeatSteps, AbstractQueryStep.queryCount_append, ih, Nat.succ_mul]

/-- Controlled matrix on `(C × W) × d`: applies `U` on `W × d` when `cond c = true`, else `1`. -/
def liftCtrlMatrix {C W d : Type} [DecidableEq C] [DecidableEq W] [DecidableEq d]
    (cond : C → Bool) (U : Matrix (W × d) (W × d) ℂ) :
    Matrix ((C × W) × d) ((C × W) × d) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 then
      if cond p.1.1 then U (p.1.2, p.2) (q.1.2, q.2)
      else if p.1.2 = q.1.2 ∧ p.2 = q.2 then 1 else 0
    else 0

lemma liftCtrlMatrix_one {C W d : Type} [DecidableEq C] [DecidableEq W] [DecidableEq d]
    (cond : C → Bool) :
    liftCtrlMatrix (C := C) (W := W) (d := d) cond 1 = 1 := by
  ext ⟨⟨c₁, w₁⟩, x₁⟩ ⟨⟨c₂, w₂⟩, x₂⟩
  simp only [liftCtrlMatrix, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hc : c₁ = c₂
  · subst hc; by_cases hw : w₁ = w₂ <;> by_cases hx : x₁ = x₂ <;> cases cond c₁ <;> simp [hw, hx]
  · simp [hc]

lemma liftCtrlMatrix_conjTranspose {C W d : Type} [DecidableEq C] [DecidableEq W] [DecidableEq d]
    (cond : C → Bool) (U : Matrix (W × d) (W × d) ℂ) :
    (liftCtrlMatrix cond U)ᴴ = liftCtrlMatrix cond Uᴴ := by
  ext ⟨⟨c₁, w₁⟩, x₁⟩ ⟨⟨c₂, w₂⟩, x₂⟩
  simp only [liftCtrlMatrix, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases hc : c₁ = c₂
  · subst hc
    simp only [↓reduceIte]
    cases cond c₁
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hw : w₁ = w₂ <;> by_cases hx : x₁ = x₂ <;> simp [hw, hx, eq_comm]
    · simp
  · simp [hc, Ne.symm hc]

lemma liftCtrlMatrix_mul {C W d : Type} [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] [Fintype d] [DecidableEq d]
    (cond : C → Bool) (A B : Matrix (W × d) (W × d) ℂ) :
    liftCtrlMatrix cond A * liftCtrlMatrix cond B = liftCtrlMatrix cond (A * B) := by
  ext ⟨⟨c₁, w₁⟩, x₁⟩ ⟨⟨c₂, w₂⟩, x₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, liftCtrlMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single c₁]
  · simp only [↓reduceIte]
    by_cases hc : c₁ = c₂
    · subst hc
      simp only [↓reduceIte]
      cases cond c₁
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Finset.sum_eq_single w₁]
        · rw [Finset.sum_eq_single x₁]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · simp
        · intro w _ hw
          refine Finset.sum_eq_zero fun x _ => ?_
          simp [Ne.symm hw]
        · simp
      · simp
    · simp only [hc, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · intro c _ hne
    refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun x _ => ?_
    simp [Ne.symm hne]
  · simp

lemma liftCtrlMatrix_unitary {C W d : Type} [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] [Fintype d] [DecidableEq d]
    (cond : C → Bool) {U : Matrix (W × d) (W × d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (W × d) ℂ) :
    liftCtrlMatrix cond U ∈ Matrix.unitaryGroup ((C × W) × d) ℂ := by
  have hU1 : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, liftCtrlMatrix_conjTranspose,
    liftCtrlMatrix_mul, hU1, liftCtrlMatrix_one]

/-- Lift an `AbstractQueryStep W n` to `AbstractQueryStep (C × W) n` controlled on `cond : C → Bool`. -/
def AbstractQueryStep.liftCtrl {C W : Type} [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] {n : ℕ}
    (cond : C → Bool) : AbstractQueryStep W n → AbstractQueryStep (C × W) n
  | .localU U hU => .localU (liftCtrlMatrix cond U) (liftCtrlMatrix_unitary cond hU)
  | .callU => .callCtrlU (fun cw => cond cw.1)
  | .callUAdj => .callCtrlUAdj (fun cw => cond cw.1)
  | .callCtrlU c => .callCtrlU (fun cw => cond cw.1 && c cw.2)
  | .callCtrlUAdj c => .callCtrlUAdj (fun cw => cond cw.1 && c cw.2)

lemma AbstractQueryStep.liftCtrl_isQuery {C W : Type} [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] {n : ℕ} (cond : C → Bool) (s : AbstractQueryStep W n) :
    (s.liftCtrl cond).isQuery = s.isQuery := by
  cases s <;> rfl

lemma AbstractQueryStep.liftCtrl_toUnitary {C W : Type} [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] {n : ℕ} (cond : C → Bool)
    (s : AbstractQueryStep W n) (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    (s.liftCtrl cond).toUnitary U_prep = liftCtrlMatrix cond (s.toUnitary U_prep) := by
  cases s with
  | localU U _ => rfl
  | callU =>
    ext ⟨⟨c₁, w₁⟩, x₁⟩ ⟨⟨c₂, w₂⟩, x₂⟩
    simp only [AbstractQueryStep.liftCtrl, AbstractQueryStep.toUnitary, ctrlDataUnitary,
      liftCtrlMatrix, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hc : c₁ = c₂ <;> by_cases hw : w₁ = w₂ <;> cases cond c₁ <;>
      by_cases hx : x₁ = x₂ <;> simp [hc, hw, hx]
  | callUAdj =>
    ext ⟨⟨c₁, w₁⟩, x₁⟩ ⟨⟨c₂, w₂⟩, x₂⟩
    simp only [AbstractQueryStep.liftCtrl, AbstractQueryStep.toUnitary, ctrlDataUnitary,
      liftCtrlMatrix, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hc : c₁ = c₂ <;> by_cases hw : w₁ = w₂ <;> cases cond c₁ <;>
      by_cases hx : x₁ = x₂ <;> simp [hc, hw, hx]
  | callCtrlU c =>
    ext ⟨⟨c₁, w₁⟩, x₁⟩ ⟨⟨c₂, w₂⟩, x₂⟩
    simp only [AbstractQueryStep.liftCtrl, AbstractQueryStep.toUnitary, ctrlDataUnitary,
      liftCtrlMatrix, Matrix.of_apply, Prod.mk.injEq]
    by_cases hc : c₁ = c₂ <;> by_cases hw : w₁ = w₂ <;> cases cond c₁ <;> cases c w₁ <;>
      by_cases hx : x₁ = x₂ <;> simp [hc, hw, hx]
  | callCtrlUAdj c =>
    ext ⟨⟨c₁, w₁⟩, x₁⟩ ⟨⟨c₂, w₂⟩, x₂⟩
    simp only [AbstractQueryStep.liftCtrl, AbstractQueryStep.toUnitary, ctrlDataUnitary,
      liftCtrlMatrix, Matrix.of_apply, Prod.mk.injEq]
    by_cases hc : c₁ = c₂ <;> by_cases hw : w₁ = w₂ <;> cases cond c₁ <;> cases c w₁ <;>
      by_cases hx : x₁ = x₂ <;> simp [hc, hw, hx]

/-- Lift a step list to `C × W` controlled on `cond : C → Bool`. -/
def liftCtrlSteps {C W : Type} [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W] {n : ℕ}
    (cond : C → Bool) (steps : List (AbstractQueryStep W n)) :
    List (AbstractQueryStep (C × W) n) :=
  steps.map (AbstractQueryStep.liftCtrl cond)

lemma liftCtrlSteps_evalUnitary {C W : Type} [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] {n : ℕ}
    (cond : C → Bool) (steps : List (AbstractQueryStep W n))
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    AbstractQueryStep.evalUnitary (liftCtrlSteps cond steps) U_prep =
      liftCtrlMatrix cond (AbstractQueryStep.evalUnitary steps U_prep) := by
  induction steps with
  | nil => simp [liftCtrlSteps, AbstractQueryStep.evalUnitary, liftCtrlMatrix_one]
  | cons s rest ih =>
    simp only [liftCtrlSteps, List.map_cons, AbstractQueryStep.evalUnitary] at ih ⊢
    rw [ih, s.liftCtrl_toUnitary, liftCtrlMatrix_mul]

lemma liftCtrlSteps_queryCount {C W : Type} [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] {n : ℕ}
    (cond : C → Bool) (steps : List (AbstractQueryStep W n)) :
    AbstractQueryStep.queryCount (liftCtrlSteps cond steps) =
      AbstractQueryStep.queryCount steps := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    simp only [liftCtrlSteps, List.map_cons, AbstractQueryStep.queryCount, List.filter_cons,
      s.liftCtrl_isQuery] at ih ⊢
    cases s.isQuery <;> simp [ih]

/-- Transport an `AbstractQueryStep` across a work-register equivalence `e : W₁ ≃ W₂`. -/
def AbstractQueryStep.equivMap {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {n : ℕ} (e : W₁ ≃ W₂) :
    AbstractQueryStep W₁ n → AbstractQueryStep W₂ n
  | .localU U hU =>
      .localU (reindexMat (e.prodCongr (Equiv.refl (QubitVec n))) U)
        (reindexMat_unitary (e.prodCongr (Equiv.refl (QubitVec n))) hU)
  | .callU => .callU
  | .callUAdj => .callUAdj
  | .callCtrlU c => .callCtrlU (fun w₂ => c (e.symm w₂))
  | .callCtrlUAdj c => .callCtrlUAdj (fun w₂ => c (e.symm w₂))

lemma AbstractQueryStep.equivMap_isQuery {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {n : ℕ} (e : W₁ ≃ W₂) (s : AbstractQueryStep W₁ n) :
    (s.equivMap e).isQuery = s.isQuery := by
  cases s <;> rfl

lemma AbstractQueryStep.equivMap_toUnitary {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {n : ℕ} (e : W₁ ≃ W₂)
    (s : AbstractQueryStep W₁ n) (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    (s.equivMap e).toUnitary U_prep =
      reindexMat (e.prodCongr (Equiv.refl (QubitVec n))) (s.toUnitary U_prep) := by
  cases s with
  | localU U _ => rfl
  | callU =>
    ext ⟨w₁, x₁⟩ ⟨w₂, x₂⟩
    simp only [AbstractQueryStep.equivMap, AbstractQueryStep.toUnitary, reindexMat,
      Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
    by_cases h : w₁ = w₂
    · subst h; simp
    · have h' : e.symm w₁ ≠ e.symm w₂ := fun hc => h (e.symm.injective hc)
      simp [h, h']
  | callUAdj =>
    ext ⟨w₁, x₁⟩ ⟨w₂, x₂⟩
    simp only [AbstractQueryStep.equivMap, AbstractQueryStep.toUnitary, reindexMat,
      Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
    by_cases h : w₁ = w₂
    · subst h; simp
    · have h' : e.symm w₁ ≠ e.symm w₂ := fun hc => h (e.symm.injective hc)
      simp [h, h']
  | callCtrlU c =>
    ext ⟨w₁, x₁⟩ ⟨w₂, x₂⟩
    simp only [AbstractQueryStep.equivMap, AbstractQueryStep.toUnitary, reindexMat,
      ctrlDataUnitary, Matrix.of_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
    by_cases h : w₁ = w₂
    · subst h; simp only [↓reduceIte]; rfl
    · have h' : e.symm w₁ ≠ e.symm w₂ := fun hc => h (e.symm.injective hc)
      simp [h, h']
  | callCtrlUAdj c =>
    ext ⟨w₁, x₁⟩ ⟨w₂, x₂⟩
    simp only [AbstractQueryStep.equivMap, AbstractQueryStep.toUnitary, reindexMat,
      ctrlDataUnitary, Matrix.of_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
    by_cases h : w₁ = w₂
    · subst h; simp only [↓reduceIte]; rfl
    · have h' : e.symm w₁ ≠ e.symm w₂ := fun hc => h (e.symm.injective hc)
      simp [h, h']

/-- Transport a step list across a work-register equivalence `e : W₁ ≃ W₂`. -/
def equivSteps {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {n : ℕ} (e : W₁ ≃ W₂) (steps : List (AbstractQueryStep W₁ n)) :
    List (AbstractQueryStep W₂ n) :=
  steps.map (AbstractQueryStep.equivMap e)

lemma equivSteps_evalUnitary {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {n : ℕ} (e : W₁ ≃ W₂)
    (steps : List (AbstractQueryStep W₁ n)) (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    AbstractQueryStep.evalUnitary (equivSteps e steps) U_prep =
      reindexMat (e.prodCongr (Equiv.refl (QubitVec n)))
        (AbstractQueryStep.evalUnitary steps U_prep) := by
  induction steps with
  | nil => simp [equivSteps, AbstractQueryStep.evalUnitary, reindexMat_one]
  | cons s rest ih =>
    simp only [equivSteps, List.map_cons, AbstractQueryStep.evalUnitary] at ih ⊢
    rw [ih, s.equivMap_toUnitary, ← reindexMat_mul]

lemma equivSteps_queryCount {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {n : ℕ} (e : W₁ ≃ W₂)
    (steps : List (AbstractQueryStep W₁ n)) :
    AbstractQueryStep.queryCount (equivSteps e steps) =
      AbstractQueryStep.queryCount steps := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    simp only [equivSteps, List.map_cons, AbstractQueryStep.queryCount, List.filter_cons,
      s.equivMap_isQuery] at ih ⊢
    cases s.isQuery <;> simp [ih]

/-- Classical left-inverse of an embedding `emb : W ↪ Y`. -/
def invEmb {W Y : Type} (emb : W ↪ Y) (y : Y) : Option W :=
  letI := Classical.propDecidable (∃ w, emb w = y)
  if h : ∃ w, emb w = y then some h.choose else none

lemma invEmb_apply_emb {W Y : Type} (emb : W ↪ Y) (w : W) :
    invEmb emb (emb w) = some w := by
  unfold invEmb
  split_ifs with hex
  · congr 1
    exact emb.injective hex.choose_spec
  · exact False.elim (hex ⟨w, rfl⟩)

lemma invEmb_eq_some_iff {W Y : Type} (emb : W ↪ Y) (y : Y) (w : W) :
    invEmb emb y = some w ↔ emb w = y := by
  constructor
  · intro h
    unfold invEmb at h
    split_ifs at h with hex
    have hw : hex.choose = w := Option.some.inj h
    rw [← hw]
    exact hex.choose_spec
  · intro h; subst h; exact invEmb_apply_emb emb w

lemma invEmb_eq_none_iff {W Y : Type} (emb : W ↪ Y) (y : Y) :
    invEmb emb y = none ↔ ∀ w, emb w ≠ y := by
  constructor
  · intro h w hw
    have hs := (invEmb_eq_some_iff emb y w).mpr hw
    rw [h] at hs; cases hs
  · intro h
    unfold invEmb
    split_ifs with hex
    · rcases hex with ⟨w, hw⟩; exact False.elim (h w hw)
    · rfl

/-- Extend a matrix `U` on `W × d` to `Y × d` along an embedding `emb : W ↪ Y` (identity off range). -/
def extendEmbedU {W Y d : Type} [DecidableEq Y] [DecidableEq d]
    (emb : W ↪ Y) (U : Matrix (W × d) (W × d) ℂ) : Matrix (Y × d) (Y × d) ℂ :=
  Matrix.of fun p q =>
    match invEmb emb p.1, invEmb emb q.1 with
    | some w₁, some w₂ => U (w₁, p.2) (w₂, q.2)
    | none, none => if p = q then 1 else 0
    | _, _ => 0

lemma extendEmbedU_one {W Y d : Type} [DecidableEq W] [DecidableEq Y] [DecidableEq d]
    (emb : W ↪ Y) :
    extendEmbedU (d := d) emb 1 = 1 := by
  ext ⟨y₁, x₁⟩ ⟨y₂, x₂⟩
  simp only [extendEmbedU, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  cases h1 : invEmb emb y₁ with
  | none =>
    cases h2 : invEmb emb y₂ with
    | none => simp
    | some w₂ =>
      have hy : y₁ ≠ y₂ := by
        intro heq; subst heq; rw [h1] at h2; cases h2
      simp [hy]
  | some w₁ =>
    cases h2 : invEmb emb y₂ with
    | none =>
      have hy : y₁ ≠ y₂ := by
        intro heq; subst heq; rw [h1] at h2; cases h2
      simp [hy]
    | some w₂ =>
      have hw : w₁ = w₂ ↔ y₁ = y₂ := by
        have e1 := (invEmb_eq_some_iff emb y₁ w₁).mp h1
        have e2 := (invEmb_eq_some_iff emb y₂ w₂).mp h2
        rw [← e1, ← e2]
        exact ⟨fun h => congrArg emb h, fun h => emb.injective h⟩
      simp [hw]

lemma extendEmbedU_conjTranspose {W Y d : Type} [DecidableEq Y] [DecidableEq d]
    (emb : W ↪ Y) (U : Matrix (W × d) (W × d) ℂ) :
    (extendEmbedU emb U)ᴴ = extendEmbedU emb Uᴴ := by
  ext ⟨y₁, x₁⟩ ⟨y₂, x₂⟩
  simp only [extendEmbedU, Matrix.conjTranspose_apply, Matrix.of_apply]
  cases invEmb emb y₁ <;> cases invEmb emb y₂ <;> simp [eq_comm]

lemma extendEmbedU_mul {W Y d : Type} [Fintype W] [DecidableEq W]
    [Fintype Y] [DecidableEq Y] [Fintype d] [DecidableEq d]
    (emb : W ↪ Y) (A B : Matrix (W × d) (W × d) ℂ) :
    extendEmbedU emb A * extendEmbedU emb B = extendEmbedU emb (A * B) := by
  ext ⟨y₁, x₁⟩ ⟨y₂, x₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, extendEmbedU, Matrix.of_apply]
  cases h1 : invEmb emb y₁ with
  | none =>
    cases h2 : invEmb emb y₂ with
    | none =>
      rw [Finset.sum_eq_single y₁]
      · rw [h1]
        rw [Finset.sum_eq_single x₁]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · simp
      · intro y _ hy
        refine Finset.sum_eq_zero fun x _ => ?_
        cases invEmb emb y <;> simp [Ne.symm hy]
      · simp
    | some w₂ =>
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => ?_
      cases invEmb emb y <;> simp
  | some w₁ =>
    cases h2 : invEmb emb y₂ with
    | none =>
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => ?_
      cases invEmb emb y <;> simp
    | some w₂ =>
      have hterm : ∀ (y : Y) (x : d),
          (match some w₁, invEmb emb y with
            | some a, some b => A (a, x₁) (b, x)
            | none, none => if (y₁, x₁) = (y, x) then 1 else 0
            | _, _ => 0) *
          (match invEmb emb y, some w₂ with
            | some a, some b => B (a, x) (b, x₂)
            | none, none => if (y, x) = (y₂, x₂) then 1 else 0
            | _, _ => 0) =
          (match invEmb emb y with | some w => A (w₁, x₁) (w, x) | none => 0) *
          (match invEmb emb y with | some w => B (w, x) (w₂, x₂) | none => 0) := by
        intro y x; cases invEmb emb y <;> rfl
      simp_rw [hterm]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
      · rw [Finset.sum_image (fun _ _ _ _ h => emb.injective h)]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp [invEmb_apply_emb]
      · intro y _ hy
        have hnone : invEmb emb y = none := by
          rw [invEmb_eq_none_iff]
          intro w hw
          exact hy (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw⟩)
        simp [hnone]

lemma extendEmbedU_unitary {W Y d : Type} [Fintype W] [DecidableEq W]
    [Fintype Y] [DecidableEq Y] [Fintype d] [DecidableEq d]
    (emb : W ↪ Y) {U : Matrix (W × d) (W × d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (W × d) ℂ) :
    extendEmbedU emb U ∈ Matrix.unitaryGroup (Y × d) ℂ := by
  have hU1 : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, extendEmbedU_conjTranspose,
    extendEmbedU_mul, hU1, extendEmbedU_one]

/-- Compile one `AbstractQueryStep W n` into a concrete `QueryStep n workQubits` via `emb`. -/
def AbstractQueryStep.compile {W : Type} [Fintype W] [DecidableEq W] {n workQubits : ℕ}
    (emb : W ↪ QubitVec workQubits) : AbstractQueryStep W n → QueryStep n workQubits
  | .localU U hU => .localUnitary (extendEmbedU emb U) (extendEmbedU_unitary emb hU)
  | .callU => .callCtrlU (fun y => (invEmb emb y).isSome)
  | .callUAdj => .callCtrlUAdj (fun y => (invEmb emb y).isSome)
  | .callCtrlU c => .callCtrlU (fun y => match invEmb emb y with | some w => c w | none => false)
  | .callCtrlUAdj c =>
      .callCtrlUAdj (fun y => match invEmb emb y with | some w => c w | none => false)

lemma AbstractQueryStep.compile_isQuery {W : Type} [Fintype W] [DecidableEq W] {n workQubits : ℕ}
    (emb : W ↪ QubitVec workQubits) (s : AbstractQueryStep W n) :
    (s.compile emb).isQuery = s.isQuery := by
  cases s <;> rfl

lemma AbstractQueryStep.compile_toUnitary {W : Type} [Fintype W] [DecidableEq W] {n workQubits : ℕ}
    (emb : W ↪ QubitVec workQubits) (s : AbstractQueryStep W n)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    (s.compile emb).toUnitary U_prep = extendEmbedU emb (s.toUnitary U_prep) := by
  cases s with
  | localU U _ => rfl
  | callU =>
    ext ⟨y₁, x₁⟩ ⟨y₂, x₂⟩
    simp only [AbstractQueryStep.compile, QueryStep.toUnitary, AbstractQueryStep.toUnitary,
      ctrlDataUnitary, extendEmbedU, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    cases h1 : invEmb emb y₁ with
    | none =>
      cases h2 : invEmb emb y₂ with
      | none => by_cases hy : y₁ = y₂ <;> by_cases hx : x₁ = x₂ <;> simp [hy, hx]
      | some w₂ =>
        have hy : y₁ ≠ y₂ := fun heq => by subst heq; rw [h1] at h2; cases h2
        simp [hy]
    | some w₁ =>
      cases h2 : invEmb emb y₂ with
      | none =>
        have hy : y₁ ≠ y₂ := fun heq => by subst heq; rw [h1] at h2; cases h2
        simp [hy]
      | some w₂ =>
        have hw : w₁ = w₂ ↔ y₁ = y₂ := by
          have e1 := (invEmb_eq_some_iff emb y₁ w₁).mp h1
          have e2 := (invEmb_eq_some_iff emb y₂ w₂).mp h2
          rw [← e1, ← e2]; exact ⟨fun h => congrArg emb h, fun h => emb.injective h⟩
        by_cases hy : y₁ = y₂ <;> simp [hy, hw]
  | callUAdj =>
    ext ⟨y₁, x₁⟩ ⟨y₂, x₂⟩
    simp only [AbstractQueryStep.compile, QueryStep.toUnitary, AbstractQueryStep.toUnitary,
      ctrlDataUnitary, extendEmbedU, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    cases h1 : invEmb emb y₁ with
    | none =>
      cases h2 : invEmb emb y₂ with
      | none => by_cases hy : y₁ = y₂ <;> by_cases hx : x₁ = x₂ <;> simp [hy, hx]
      | some w₂ =>
        have hy : y₁ ≠ y₂ := fun heq => by subst heq; rw [h1] at h2; cases h2
        simp [hy]
    | some w₁ =>
      cases h2 : invEmb emb y₂ with
      | none =>
        have hy : y₁ ≠ y₂ := fun heq => by subst heq; rw [h1] at h2; cases h2
        simp [hy]
      | some w₂ =>
        have hw : w₁ = w₂ ↔ y₁ = y₂ := by
          have e1 := (invEmb_eq_some_iff emb y₁ w₁).mp h1
          have e2 := (invEmb_eq_some_iff emb y₂ w₂).mp h2
          rw [← e1, ← e2]; exact ⟨fun h => congrArg emb h, fun h => emb.injective h⟩
        by_cases hy : y₁ = y₂ <;> simp [hy, hw]
  | callCtrlU c =>
    ext ⟨y₁, x₁⟩ ⟨y₂, x₂⟩
    simp only [AbstractQueryStep.compile, QueryStep.toUnitary, AbstractQueryStep.toUnitary,
      ctrlDataUnitary, extendEmbedU, Matrix.of_apply]
    cases h1 : invEmb emb y₁ with
    | none =>
      cases h2 : invEmb emb y₂ with
      | none => by_cases hy : y₁ = y₂ <;> by_cases hx : x₁ = x₂ <;> simp [hy, hx]
      | some w₂ =>
        have hy : y₁ ≠ y₂ := fun heq => by subst heq; rw [h1] at h2; cases h2
        simp [hy]
    | some w₁ =>
      cases h2 : invEmb emb y₂ with
      | none =>
        have hy : y₁ ≠ y₂ := fun heq => by subst heq; rw [h1] at h2; cases h2
        simp [hy]
      | some w₂ =>
        have hw : w₁ = w₂ ↔ y₁ = y₂ := by
          have e1 := (invEmb_eq_some_iff emb y₁ w₁).mp h1
          have e2 := (invEmb_eq_some_iff emb y₂ w₂).mp h2
          rw [← e1, ← e2]; exact ⟨fun h => congrArg emb h, fun h => emb.injective h⟩
        by_cases hy : y₁ = y₂ <;> cases c w₁ <;> by_cases hx : x₁ = x₂ <;> simp [hy, hw, hx]
  | callCtrlUAdj c =>
    ext ⟨y₁, x₁⟩ ⟨y₂, x₂⟩
    simp only [AbstractQueryStep.compile, QueryStep.toUnitary, AbstractQueryStep.toUnitary,
      ctrlDataUnitary, extendEmbedU, Matrix.of_apply]
    cases h1 : invEmb emb y₁ with
    | none =>
      cases h2 : invEmb emb y₂ with
      | none => by_cases hy : y₁ = y₂ <;> by_cases hx : x₁ = x₂ <;> simp [hy, hx]
      | some w₂ =>
        have hy : y₁ ≠ y₂ := fun heq => by subst heq; rw [h1] at h2; cases h2
        simp [hy]
    | some w₁ =>
      cases h2 : invEmb emb y₂ with
      | none =>
        have hy : y₁ ≠ y₂ := fun heq => by subst heq; rw [h1] at h2; cases h2
        simp [hy]
      | some w₂ =>
        have hw : w₁ = w₂ ↔ y₁ = y₂ := by
          have e1 := (invEmb_eq_some_iff emb y₁ w₁).mp h1
          have e2 := (invEmb_eq_some_iff emb y₂ w₂).mp h2
          rw [← e1, ← e2]; exact ⟨fun h => congrArg emb h, fun h => emb.injective h⟩
        by_cases hy : y₁ = y₂ <;> cases c w₁ <;> by_cases hx : x₁ = x₂ <;> simp [hy, hw, hx]

/-- Compile a list of `AbstractQueryStep W n` into `List (QueryStep n workQubits)`. -/
def compileSteps {W : Type} [Fintype W] [DecidableEq W] {n workQubits : ℕ}
    (emb : W ↪ QubitVec workQubits) (steps : List (AbstractQueryStep W n)) :
    List (QueryStep n workQubits) :=
  steps.map (AbstractQueryStep.compile emb)

lemma compileSteps_evalUnitary {W : Type} [Fintype W] [DecidableEq W] {n workQubits : ℕ}
    (emb : W ↪ QubitVec workQubits) (steps : List (AbstractQueryStep W n))
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    QueryStep.evalUnitary (compileSteps emb steps) U_prep =
      extendEmbedU emb (AbstractQueryStep.evalUnitary steps U_prep) := by
  induction steps with
  | nil => simp [compileSteps, QueryStep.evalUnitary, AbstractQueryStep.evalUnitary, extendEmbedU_one]
  | cons s rest ih =>
    simp only [compileSteps, List.map_cons, QueryStep.evalUnitary, AbstractQueryStep.evalUnitary] at ih ⊢
    rw [ih, s.compile_toUnitary, extendEmbedU_mul]

lemma compileSteps_queryCount {W : Type} [Fintype W] [DecidableEq W] {n workQubits : ℕ}
    (emb : W ↪ QubitVec workQubits) (steps : List (AbstractQueryStep W n)) :
    ((compileSteps emb steps).filter QueryStep.isQuery).length =
      AbstractQueryStep.queryCount steps := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    simp only [compileSteps, List.map_cons, AbstractQueryStep.queryCount, List.filter_cons,
      s.compile_isQuery] at ih ⊢
    cases s.isQuery <;> simp [ih]

/-- Existence of a zero-preserving embedding `W ↪ QubitVec (Nat.clog 2 (Fintype.card W))`. -/
lemma exists_zeroPreserving_emb (W : Type) [Fintype W] [DecidableEq W] [Zero W] :
    ∃ emb : W ↪ QubitVec (Nat.clog 2 (Fintype.card W)), emb 0 = 0 := by
  have hcard : Fintype.card W ≤ Fintype.card (QubitVec (Nat.clog 2 (Fintype.card W))) := by
    have hq : Fintype.card (QubitVec (Nat.clog 2 (Fintype.card W))) =
        2 ^ Nat.clog 2 (Fintype.card W) := by
      simp [QubitVec]
    rw [hq]
    exact Nat.le_pow_clog (by norm_num : 1 < 2) (Fintype.card W)
  obtain ⟨e₀⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨e₀.trans (Equiv.swap (e₀ 0) 0).toEmbedding, ?_⟩
  simp

/-- Compile an abstract query circuit + decoder on `W` into a genuine `StatePrepQueryProgram`. -/
def compileAbstractProg {W : Type} [Fintype W] [DecidableEq W] [Zero W] {n : ℕ} {Out : Type}
    (steps : List (AbstractQueryStep W n)) (decodeW : W × QubitVec n → Out) (defaultOut : Out) :
    StatePrepQueryProgram n Out :=
  let emb := (exists_zeroPreserving_emb W).choose
  { workQubits := Nat.clog 2 (Fintype.card W)
    stepOps := compileSteps emb steps
    decode := fun p =>
      match invEmb emb p.1 with
      | some w => decodeW (w, p.2)
      | none => defaultOut }

lemma compileAbstractProg_queryCount {W : Type} [Fintype W] [DecidableEq W] [Zero W] {n : ℕ}
    {Out : Type} (steps : List (AbstractQueryStep W n)) (decodeW : W × QubitVec n → Out)
    (defaultOut : Out) :
    (compileAbstractProg steps decodeW defaultOut).queryCount =
      AbstractQueryStep.queryCount steps :=
  compileSteps_queryCount _ steps

/-- Exact Born-rule probability equality between a compiled `StatePrepQueryProgram` and its
    underlying abstract unitary evolution on `W × QubitVec n`. -/
lemma compileAbstractProg_probEvent {W : Type} [Fintype W] [DecidableEq W] [Zero W] {n : ℕ}
    {Out : Type} (steps : List (AbstractQueryStep W n)) (decodeW : W × QubitVec n → Out)
    (defaultOut : Out) (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (E : Out → Prop) [DecidablePred (fun p => E ((compileAbstractProg steps decodeW defaultOut).decode p))]
    [DecidablePred (fun p : W × QubitVec n => E (decodeW p))] :
    let prog := compileAbstractProg steps decodeW defaultOut
    let ψW : Ket (W × QubitVec n) :=
      unitaryMulKet (AbstractQueryStep.evalUnitary steps U_prep)
        (AbstractQueryStep.evalUnitary_mem steps hU)
        (ketTensor (stdBasisKet W 0) (stdBasisKet (QubitVec n) 0))
    probEvent (prog.runLaw U_prep hU) (fun z => E (prog.decode z)) =
      probEvent ((stdBasisPOVM (W × QubitVec n)).measure (MState.pure ψW))
        (fun p => E (decodeW p)) := by
  classical
  intro prog ψW
  let emb := (exists_zeroPreserving_emb W).choose
  have hemb0 : emb 0 = 0 := (exists_zeroPreserving_emb W).choose_spec
  have hket_eq : ∀ (y : QubitVec prog.workQubits) (x : QubitVec n),
      (prog.evalKet U_prep hU).vec (y, x) =
        match invEmb emb y with
        | some w => ψW.vec (w, x)
        | none => 0 := by
    intro y x
    change (QueryStep.evalUnitary (compileSteps emb steps) U_prep *ᵥ
        (ketTensor (stdBasisKet (QubitVec prog.workQubits) 0) (stdBasisKet (QubitVec n) 0)).vec)
      (y, x) = _
    rw [compileSteps_evalUnitary]
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : QubitVec (Nat.clog 2 (Fintype.card W)))]
    · rw [Finset.sum_eq_single (0 : QubitVec n)]
      · have h0 : (ketTensor (stdBasisKet (QubitVec (Nat.clog 2 (Fintype.card W))) 0)
            (stdBasisKet (QubitVec n) 0)).vec (0, 0) = 1 := by
          simp [ketTensor, stdBasisKet]
        change extendEmbedU emb (AbstractQueryStep.evalUnitary steps U_prep) (y, x) (0, 0) *
          (ketTensor (stdBasisKet (QubitVec (Nat.clog 2 (Fintype.card W))) 0)
            (stdBasisKet (QubitVec n) 0)).vec (0, 0) = _
        rw [h0, mul_one]
        simp only [extendEmbedU, Matrix.of_apply, ← hemb0, invEmb_apply_emb]
        cases hinv : invEmb emb y with
        | none => rfl
        | some w =>
          change AbstractQueryStep.evalUnitary steps U_prep (w, x) (0, 0) =
            (AbstractQueryStep.evalUnitary steps U_prep *ᵥ
              (ketTensor (stdBasisKet W 0) (stdBasisKet (QubitVec n) 0)).vec) (w, x)
          simp only [Matrix.mulVec, dotProduct]
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (0 : W)]
          · rw [Finset.sum_eq_single (0 : QubitVec n)]
            · simp [ketTensor, stdBasisKet]
            · intro q _ hq; simp [ketTensor, stdBasisKet, hq]
            · simp
          · intro w' _ hw'
            refine Finset.sum_eq_zero fun q _ => ?_
            simp [ketTensor, stdBasisKet, hw']
          · simp
      · intro q _ hq; simp [ketTensor, stdBasisKet, hq]
      · simp
    · intro y' _ hy'
      refine Finset.sum_eq_zero fun q _ => ?_
      change _ * (ketTensor (stdBasisKet (QubitVec (Nat.clog 2 (Fintype.card W))) 0)
        (stdBasisKet (QubitVec n) 0)).vec (y', q) = 0
      simp [ketTensor, stdBasisKet, hy']
    · exact fun h => False.elim (h (Finset.mem_univ _))
  simp only [probEvent, Finset.sum_filter, StatePrepQueryProgram.runLaw_apply,
    stdBasisPOVM_measure_pure]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hsub_lhs :
      (∑ y : QubitVec prog.workQubits, ∑ x : QubitVec n,
        if E (prog.decode (y, x)) then ‖(prog.evalKet U_prep hU).vec (y, x)‖ ^ 2 else 0) =
      ∑ y ∈ Finset.univ.image emb, ∑ x : QubitVec n,
        if E (prog.decode (y, x)) then ‖(prog.evalKet U_prep hU).vec (y, x)‖ ^ 2 else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    refine Finset.sum_eq_zero fun x _ => ?_
    have hnone : invEmb emb y = none := by
      rw [invEmb_eq_none_iff]
      intro w hw; exact hy (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw⟩)
    have hvec := hket_eq y x
    rw [hnone] at hvec
    simp [hvec]
  rw [hsub_lhs, Finset.sum_image (fun _ _ _ _ h => emb.injective h)]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
  have hvec := hket_eq (emb w) x
  rw [invEmb_apply_emb] at hvec
  have hdec : prog.decode (emb w, x) = decodeW (w, x) := by
    change (match invEmb emb (emb w) with | some w' => decodeW (w', x) | none => defaultOut) = _
    rw [invEmb_apply_emb]
  by_cases hE : E (decodeW (w, x))
  · have hE' : E (prog.decode (emb w, x)) := hdec ▸ hE
    simp [hE, hE', hvec]
  · have hE' : ¬ E (prog.decode (emb w, x)) := fun h => hE (hdec ▸ h)
    simp [hE, hE']

end AbstractQueryCircuit

/-! ## Section 2: Exact 2-Query Block-Encoding `uBlockSteps` of the GAW Phase Operator -/

section TwoQueryBlockEncoding

/-- Standard 1-qubit Hadamard matrix on `Qubit = Fin 2`. -/
def hadamardQubit : Matrix Qubit Qubit ℂ :=
  Matrix.of fun i j =>
    if i = 1 ∧ j = 1 then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

lemma hadamardQubit_unitary : hadamardQubit ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change hadamardQubit * hadamardQubitᴴ = 1
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hsqC : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    have h := congrArg Complex.ofReal hsq
    simpa [Complex.ofReal_mul, Complex.ofReal_inv] using h
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [hadamardQubit, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hsqC];
     try norm_num)

lemma hadamardQubit_col0 (b : Qubit) : hadamardQubit b 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  fin_cases b <;> simp [hadamardQubit]

lemma hadamardQubit_conj_row0 (b : Qubit) : hadamardQubitᴴ 0 b = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rw [Matrix.conjTranspose_apply, hadamardQubit_col0]; simp

/-- Normalized amplitude vector `√(|w r| / ∑ |w|)` for LCU over `Fin (m' + 1)`. -/
def lcuAmpVec {m' : ℕ} (w : Fin (m' + 1) → ℝ) : Fin (m' + 1) → ℝ :=
  let S := ∑ r : Fin (m' + 1), |w r|
  fun r => Real.sqrt (|w r| / S)

lemma lcuAmpVec_norm_sq {m' : ℕ} (w : Fin (m' + 1) → ℝ)
    (hS : 0 < ∑ r : Fin (m' + 1), |w r|) :
    ∑ r : Fin (m' + 1), (lcuAmpVec w r) ^ 2 = 1 := by
  have hsq : ∀ r : Fin (m' + 1), (lcuAmpVec w r) ^ 2 = |w r| / ∑ k, |w k| := fun r =>
    Real.sq_sqrt (div_nonneg (abs_nonneg _) hS.le)
  simp_rw [hsq, ← Finset.sum_div]
  exact div_self hS.ne'

/-- Preparation unitary `H_had ⊗ householderPrep (lcuAmpVec w) ⊗ I_grid ⊗ I_data` on
    `(Qubit × Fin (m' + 1) × Grid) × QubitVec n`. -/
def uBlockPrepMat {n m' : ℕ} {Grid : Type} [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) :
    Matrix ((Qubit × Fin (m' + 1) × Grid) × QubitVec n)
           ((Qubit × Fin (m' + 1) × Grid) × QubitVec n) ℂ :=
  let P := householderPrep (lcuAmpVec w)
  Matrix.of fun p q =>
    if p.1.2.2 = q.1.2.2 ∧ p.2 = q.2 then
      hadamardQubit p.1.1 q.1.1 * P p.1.2.1 q.1.2.1
    else 0

lemma uBlockPrepMat_unitary {n m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|) :
    uBlockPrepMat (n := n) (Grid := Grid) w ∈
      Matrix.unitaryGroup ((Qubit × Fin (m' + 1) × Grid) × QubitVec n) ℂ := by
  let P := householderPrep (lcuAmpVec w)
  have hP : P * Pᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp (householderPrep_unitary (lcuAmpVec w) (lcuAmpVec_norm_sq w hS))
  have hH : hadamardQubit * hadamardQubitᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp hadamardQubit_unitary
  rw [Matrix.mem_unitaryGroup_iff]
  change uBlockPrepMat w * (uBlockPrepMat w)ᴴ = 1
  ext ⟨⟨b₁, r₁, g₁⟩, q₁⟩ ⟨⟨b₂, r₂, g₂⟩, q₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, uBlockPrepMat, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases hgq : g₁ = g₂ ∧ q₁ = q₂
  · rcases hgq with ⟨rfl, rfl⟩
    have hfactor :
        ∑ b : Qubit, ∑ r : Fin (m' + 1), ∑ g : Grid, ∑ q : QubitVec n,
          (if g₁ = g ∧ q₁ = q then hadamardQubit b₁ b * P r₁ r else 0) *
          star (if g₁ = g ∧ q₁ = q then hadamardQubit b₂ b * P r₂ r else 0) =
        (∑ b : Qubit, hadamardQubit b₁ b * hadamardQubitᴴ b b₂) *
        (∑ r : Fin (m' + 1), P r₁ r * Pᴴ r r₂) := by
      have hinner : ∀ (b : Qubit) (r : Fin (m' + 1)),
          ∑ g : Grid, ∑ q : QubitVec n,
            (if g₁ = g ∧ q₁ = q then hadamardQubit b₁ b * P r₁ r else 0) *
            star (if g₁ = g ∧ q₁ = q then hadamardQubit b₂ b * P r₂ r else 0) =
          (hadamardQubit b₁ b * hadamardQubitᴴ b b₂) * (P r₁ r * Pᴴ r r₂) := by
        intro b r
        rw [Finset.sum_eq_single g₁]
        · rw [Finset.sum_eq_single q₁]
          · simp only [true_and, ↓reduceIte, star_mul, Matrix.conjTranspose_apply]; ring
          · intro q _ hq; simp [Ne.symm hq]
          · simp
        · intro g _ hg
          refine Finset.sum_eq_zero fun q _ => ?_; simp [Ne.symm hg]
        · simp
      simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfactor]
    have hHb := congrFun₂ hH b₁ b₂
    have hPr := congrFun₂ hP r₁ r₂
    simp only [Matrix.mul_apply, Matrix.one_apply] at hHb hPr
    rw [hHb, hPr]
    by_cases hb : b₁ = b₂ <;> by_cases hr : r₁ = r₂ <;> simp [hb, hr]
  · simp only [show ¬ ((b₁ = b₂ ∧ r₁ = r₂ ∧ g₁ = g₂) ∧ q₁ = q₂) from fun h => hgq ⟨h.1.2.2, h.2⟩,
      ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ =>
      Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases h1 : g₁ = g ∧ q₁ = q
    · have h2 : ¬ (g₂ = g ∧ q₂ = q) := fun h2 => hgq ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
      simp [h1, h2]
    · simp [h1]

/-- Controlled signed unitary selector `SelW` on `(Qubit × Fin (m' + 1) × Grid) × QubitVec n`:
    for `(b = 0, r, g)` applies `(-I * sgn(w r)) • W r g`, and for `(b = 1, r, g)` applies
    `(I * sgn(w r)) • (W r g)ᴴ`. -/
def uBlockSelMat {n m' : ℕ} {Grid : Type} [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ) :
    Matrix ((Qubit × Fin (m' + 1) × Grid) × QubitVec n)
           ((Qubit × Fin (m' + 1) × Grid) × QubitVec n) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      let sgn : ℂ := if 0 ≤ w p.1.2.1 then 1 else -1
      if p.1.1 = 0 then
        (-Complex.I * sgn) * W p.1.2.1 p.1.2.2 p.2 q.2
      else
        (Complex.I * sgn) * (W p.1.2.1 p.1.2.2)ᴴ p.2 q.2
    else 0

lemma uBlockSelMat_unitary {n m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    uBlockSelMat w W ∈ Matrix.unitaryGroup ((Qubit × Fin (m' + 1) × Grid) × QubitVec n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change uBlockSelMat w W * (uBlockSelMat w W)ᴴ = 1
  ext ⟨k₁, q₁⟩ ⟨k₂, q₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, uBlockSelMat, Matrix.of_apply, Matrix.one_apply,
    Prod.mk.injEq]
  rw [Finset.sum_eq_single k₁]
  · simp only [↓reduceIte]
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [↓reduceIte, true_and]
      let sgn : ℂ := if 0 ≤ w k₁.2.1 then 1 else -1
      have hsgn : sgn * star sgn = 1 := by
        dsimp only [sgn]; split_ifs <;> simp
      by_cases hb : k₁.1 = 0
      · simp only [hb, ↓reduceIte]
        have hWu : W k₁.2.1 k₁.2.2 * (W k₁.2.1 k₁.2.2)ᴴ = 1 :=
          (Matrix.mem_unitaryGroup_iff).mp (hW k₁.2.1 k₁.2.2)
        have hq := congrFun₂ hWu q₁ q₂
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hq
        have hsum :
            ∑ q : QubitVec n,
              (-Complex.I * sgn * W k₁.2.1 k₁.2.2 q₁ q) *
              star (-Complex.I * sgn * W k₁.2.1 k₁.2.2 q₂ q) =
            (sgn * star sgn) * ((-Complex.I) * star (-Complex.I)) *
              ∑ q : QubitVec n, W k₁.2.1 k₁.2.2 q₁ q * star (W k₁.2.1 k₁.2.2 q₂ q) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by simp only [star_mul]; ring
        rw [hsum, hsgn, hq]
        have hi : (-Complex.I : ℂ) * star (-Complex.I) = 1 := by simp
        rw [hi, one_mul, one_mul]
      · simp only [hb, ↓reduceIte]
        have hWu : (W k₁.2.1 k₁.2.2)ᴴ * W k₁.2.1 k₁.2.2 = 1 :=
          (Matrix.mem_unitaryGroup_iff').mp (hW k₁.2.1 k₁.2.2)
        have hq := congrFun₂ hWu q₁ q₂
        simp only [Matrix.mul_apply, Matrix.one_apply] at hq
        have hsum :
            ∑ q : QubitVec n,
              (Complex.I * sgn * star (W k₁.2.1 k₁.2.2 q q₁)) *
              star (Complex.I * sgn * star (W k₁.2.1 k₁.2.2 q q₂)) =
            (sgn * star sgn) * (Complex.I * star Complex.I) *
              ∑ q : QubitVec n, (W k₁.2.1 k₁.2.2)ᴴ q₁ q * W k₁.2.1 k₁.2.2 q q₂ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by
            simp only [star_mul, Matrix.conjTranspose_apply, star_star]; ring
        rw [hsum, hsgn, hq]
        have hi : (Complex.I : ℂ) * star Complex.I = 1 := by simp
        rw [hi, one_mul, one_mul]
    · simp only [hk, false_and, ↓reduceIte, Ne.symm hk, star_zero, mul_zero, Finset.sum_const_zero]
  · intro k _ hne
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [Ne.symm hne]
  · simp

/-- Explicit **2-query** `AbstractQueryStep` sequence implementing the LCU block-encoding of
    `diag_g ((∑ r, w r * Im ⟨ψ | W r g | ψ⟩) / ∑ |w|)`. -/
def uBlockSteps {n m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    List (AbstractQueryStep (Qubit × Fin (m' + 1) × Grid) n) :=
  [ .localU (uBlockPrepMat w) (uBlockPrepMat_unitary w hS),
    .callU,
    .localU (uBlockSelMat w W) (uBlockSelMat_unitary w W hW),
    .callUAdj,
    .localU (uBlockPrepMat w)ᴴ (unitaryGroup_conjTranspose_mem (uBlockPrepMat_unitary w hS)) ]

lemma uBlockSteps_queryCount {n m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    AbstractQueryStep.queryCount (uBlockSteps w hS W hW) = 2 := rfl

/-- Canonical equivalence reassociating `(Qubit × Fin (m'+1) × Grid) × QubitVec n` into
    block-encoding layout `(Qubit × Fin (m'+1) × QubitVec n) × Grid`. -/
def beLayoutEquiv (n m' : ℕ) (Grid : Type) :
    (Qubit × Fin (m' + 1) × Grid) × QubitVec n ≃
      (Qubit × Fin (m' + 1) × QubitVec n) × Grid where
  toFun p := ((p.1.1, p.1.2.1, p.2), p.1.2.2)
  invFun q := ((q.1.1, q.1.2.1, q.2), q.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Block-encoding unitary `U_block(U_prep)` on `(Qubit × Fin (m'+1) × QubitVec n) × Grid`. -/
def uBlockMat {n m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    Matrix ((Qubit × Fin (m' + 1) × QubitVec n) × Grid)
           ((Qubit × Fin (m' + 1) × QubitVec n) × Grid) ℂ :=
  reindexMat (beLayoutEquiv n m' Grid)
    (AbstractQueryStep.evalUnitary (uBlockSteps w hS W hW) U_prep)

lemma uBlockMat_unitary {n m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {U_prep : Matrix (QubitVec n) (QubitVec n) ℂ}
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    uBlockMat w hS W hW U_prep ∈
      Matrix.unitaryGroup ((Qubit × Fin (m' + 1) × QubitVec n) × Grid) ℂ :=
  reindexMat_unitary _ (AbstractQueryStep.evalUnitary_mem _ hU)

/-- Exact `zeroBlock` of `uBlockMat`: diagonal with entries
    `(∑ r, w r * Im ⟨ψ | W r g | ψ⟩) / (∑ r, |w r|)` for `ψ = U_prep |0^n⟩`. -/
theorem uBlockMat_zeroBlock {n m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
    zeroBlock (uBlockMat w hS W hW U_prep) =
      Matrix.diagonal (fun g : Grid =>
        (((∑ r : Fin (m' + 1), w r * Complex.im (vecInner ψ.vec (W r g *ᵥ ψ.vec))) /
          (∑ r : Fin (m' + 1), |w r|) : ℝ) : ℂ)) := by
  intro ψ
  let P := householderPrep (lcuAmpVec w)
  have hPnorm := lcuAmpVec_norm_sq w hS
  have hψ_entry : ∀ q : QubitVec n, ψ.vec q = U_prep q 0 := by
    intro q
    change (U_prep *ᵥ (stdBasisKet (QubitVec n) 0).vec) q = U_prep q 0
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (0 : QubitVec n)]
    · simp [stdBasisKet]
    · intro q' _ hq'; simp [stdBasisKet, hq']
    · simp
  -- Step-by-step action of `(I ⊗ U_prep) * uBlockPrepMat w` on `((0, 0, g), 0)`.
  let IKU : Matrix ((Qubit × Fin (m' + 1) × Grid) × QubitVec n)
      ((Qubit × Fin (m' + 1) × Grid) × QubitVec n) ℂ :=
    (1 : Matrix (Qubit × Fin (m' + 1) × Grid) _ ℂ) ⊗ₖ U_prep
  let IKUAdj : Matrix ((Qubit × Fin (m' + 1) × Grid) × QubitVec n)
      ((Qubit × Fin (m' + 1) × Grid) × QubitVec n) ℂ :=
    (1 : Matrix (Qubit × Fin (m' + 1) × Grid) _ ℂ) ⊗ₖ U_prepᴴ
  let PrepM : Matrix ((Qubit × Fin (m' + 1) × Grid) × QubitVec n)
      ((Qubit × Fin (m' + 1) × Grid) × QubitVec n) ℂ :=
    uBlockPrepMat (n := n) (Grid := Grid) w
  have hRight : ∀ (g : Grid) (b : Qubit) (r : Fin (m' + 1)) (g' : Grid) (q : QubitVec n),
      (IKU * PrepM) ((b, r, g'), q) ((0, 0, g), 0) =
      if g' = g then hadamardQubit b 0 * P r 0 * ψ.vec q else 0 := by
    intro g b r g' q
    simp only [IKU, PrepM, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, uBlockPrepMat, Matrix.of_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single g']
        · rw [Finset.sum_eq_single (0 : QubitVec n)]
          · by_cases hg : g' = g
            · subst hg; simp [hψ_entry]; ring
            · simp [hg]
          · intro q' _ hq'; simp [hq']
          · simp
        · intro g'' _ hg''
          refine Finset.sum_eq_zero fun q' _ => ?_; simp [Ne.symm hg'']
        · simp
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun g'' _ => Finset.sum_eq_zero fun q' _ => ?_
        simp [Ne.symm hr']
      · simp
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun g'' _ =>
        Finset.sum_eq_zero fun q' _ => ?_
      simp [Ne.symm hb']
    · simp
  -- Adjoint row `(uBlockPrepMat w)ᴴ * (I ⊗ U_prepᴴ)` at `((0, 0, g), 0)`.
  have hLeft : ∀ (g : Grid) (b : Qubit) (r : Fin (m' + 1)) (g' : Grid) (q : QubitVec n),
      (PrepMᴴ * IKUAdj) ((0, 0, g), 0) ((b, r, g'), q) =
      if g' = g then star (hadamardQubit b 0 * P r 0 * ψ.vec q) else 0 := by
    intro g b r g' q
    have hIKU_conj : IKUᴴ = IKUAdj := by
      simp only [IKU, IKUAdj, ← ctrlDataUnitary_true, ctrlDataUnitary_conjTranspose]
    have hconj : (PrepMᴴ * IKUAdj) = (IKU * PrepM)ᴴ := by
      rw [Matrix.conjTranspose_mul, hIKU_conj]
    rw [hconj, Matrix.conjTranspose_apply, hRight]
    split_ifs <;> simp
  ext g₁ g₂
  change uBlockMat w hS W hW U_prep ((0, 0, 0), g₁) ((0, 0, 0), g₂) = _
  simp only [uBlockMat, reindexMat, beLayoutEquiv, Equiv.coe_fn_symm_mk, Matrix.of_apply]
  have heval : AbstractQueryStep.evalUnitary (uBlockSteps w hS W hW) U_prep =
      (PrepMᴴ * IKUAdj) * uBlockSelMat w W * (IKU * PrepM) := by
    simp only [uBlockSteps, IKU, IKUAdj, PrepM, AbstractQueryStep.evalUnitary,
      AbstractQueryStep.toUnitary, Matrix.one_mul, Matrix.mul_assoc]
  rw [heval]
  -- Expand `(L * Sel * R) ((0,0,g₁),0) ((0,0,g₂),0)`.
  set Lmat := PrepMᴴ * IKUAdj
  set Rmat := IKU * PrepM
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ (k : Qubit × Fin (m' + 1) × Grid) (q₁ : QubitVec n),
      Lmat ((0, 0, g₁), 0) (k, q₁) * (uBlockSelMat w W * Rmat) (k, q₁) ((0, 0, g₂), 0) =
      if k.2.2 = g₁ ∧ k.2.2 = g₂ then
        (if k.1 = 0 then
          star (hadamardQubit 0 0 * P k.2.1 0) * (hadamardQubit 0 0 * P k.2.1 0) *
          (-Complex.I * (if 0 ≤ w k.2.1 then (1 : ℂ) else -1)) *
          (star (ψ.vec q₁) * (W k.2.1 g₁ *ᵥ ψ.vec) q₁)
        else
          star (hadamardQubit 1 0 * P k.2.1 0) * (hadamardQubit 1 0 * P k.2.1 0) *
          (Complex.I * (if 0 ≤ w k.2.1 then (1 : ℂ) else -1)) *
          (star (ψ.vec q₁) * ((W k.2.1 g₁)ᴴ *ᵥ ψ.vec) q₁))
      else 0 := by
    intro ⟨b, r, g⟩ q₁
    rw [hLeft g₁ b r g q₁]
    by_cases hg1 : g = g₁
    · subst hg1
      simp only [↓reduceIte, true_and]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (b, r, g)]
      · simp only [uBlockSelMat, Matrix.of_apply, ↓reduceIte]
        have hR : ∀ q₂, Rmat ((b, r, g), q₂) ((0, 0, g₂), 0) =
            if g = g₂ then hadamardQubit b 0 * P r 0 * ψ.vec q₂ else 0 :=
          fun q₂ => hRight g₂ b r g q₂
        simp_rw [hR]
        by_cases hg2 : g = g₂
        · subst hg2
          simp only [↓reduceIte]
          by_cases hb : b = 0
          · subst hb
            simp only [↓reduceIte, Matrix.mulVec, dotProduct, Finset.mul_sum, star_mul]
            refine Finset.sum_congr rfl fun q₂ _ => by ring
          · have hb1 : b = 1 := by fin_cases b <;> tauto
            subst hb1
            simp only [Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
              Matrix.mulVec, dotProduct, Finset.mul_sum, star_mul]
            refine Finset.sum_congr rfl fun q₂ _ => by ring
        · simp [hg2]
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun q₂ _ => ?_
        simp [uBlockSelMat, Ne.symm hk']
      · simp
    · simp [hg1]
  simp_rw [hterm]
  simp only [Matrix.diagonal_apply]
  by_cases hgg : g₁ = g₂
  · subst hgg
    simp only [↓reduceIte, and_self]
    simp_rw [Fintype.sum_prod_type]
    have hsum_g :
        ∑ b : Qubit, ∑ r : Fin (m' + 1), ∑ g : Grid, ∑ q₁ : QubitVec n,
          (if g = g₁ then
            (if b = 0 then
              star (hadamardQubit 0 0 * P r 0) * (hadamardQubit 0 0 * P r 0) *
              (-Complex.I * (if 0 ≤ w r then (1 : ℂ) else -1)) *
              (star (ψ.vec q₁) * (W r g₁ *ᵥ ψ.vec) q₁)
            else
              star (hadamardQubit 1 0 * P r 0) * (hadamardQubit 1 0 * P r 0) *
              (Complex.I * (if 0 ≤ w r then (1 : ℂ) else -1)) *
              (star (ψ.vec q₁) * ((W r g₁)ᴴ *ᵥ ψ.vec) q₁))
          else 0) =
        ∑ r : Fin (m' + 1),
          ((w r / (∑ k, |w k|) : ℝ) : ℂ) *
            ((Complex.im (vecInner ψ.vec (W r g₁ *ᵥ ψ.vec)) : ℝ) : ℂ) := by
      have hswap : ∀ (b : Qubit) (r : Fin (m' + 1)),
          ∑ g : Grid, ∑ q₁ : QubitVec n,
            (if g = g₁ then
              (if b = 0 then
                star (hadamardQubit 0 0 * P r 0) * (hadamardQubit 0 0 * P r 0) *
                (-Complex.I * (if 0 ≤ w r then (1 : ℂ) else -1)) *
                (star (ψ.vec q₁) * (W r g₁ *ᵥ ψ.vec) q₁)
              else
                star (hadamardQubit 1 0 * P r 0) * (hadamardQubit 1 0 * P r 0) *
                (Complex.I * (if 0 ≤ w r then (1 : ℂ) else -1)) *
                (star (ψ.vec q₁) * ((W r g₁)ᴴ *ᵥ ψ.vec) q₁))
            else 0) =
          if b = 0 then
            star (hadamardQubit 0 0 * P r 0) * (hadamardQubit 0 0 * P r 0) *
            (-Complex.I * (if 0 ≤ w r then (1 : ℂ) else -1)) *
            vecInner ψ.vec (W r g₁ *ᵥ ψ.vec)
          else
            star (hadamardQubit 1 0 * P r 0) * (hadamardQubit 1 0 * P r 0) *
            (Complex.I * (if 0 ≤ w r then (1 : ℂ) else -1)) *
            vecInner ψ.vec ((W r g₁)ᴴ *ᵥ ψ.vec) := by
        intro b r
        rw [Finset.sum_eq_single g₁]
        · simp only [↓reduceIte]
          split_ifs <;> rw [← Finset.mul_sum] <;> rfl
        · intro g _ hg; simp [hg]
        · simp
      have hswap_all :
          (∑ b : Qubit, ∑ r : Fin (m' + 1), ∑ g : Grid, ∑ q₁ : QubitVec n,
            if g = g₁ then
              if b = 0 then
                star (hadamardQubit 0 0 * P r 0) * (hadamardQubit 0 0 * P r 0) *
                (-Complex.I * (if 0 ≤ w r then (1 : ℂ) else -1)) *
                (star (ψ.vec q₁) * (W r g₁ *ᵥ ψ.vec) q₁)
              else
                star (hadamardQubit 1 0 * P r 0) * (hadamardQubit 1 0 * P r 0) *
                (Complex.I * (if 0 ≤ w r then (1 : ℂ) else -1)) *
                (star (ψ.vec q₁) * ((W r g₁)ᴴ *ᵥ ψ.vec) q₁)
            else 0) =
          ∑ b : Qubit, ∑ r : Fin (m' + 1),
            if b = 0 then
              star (hadamardQubit 0 0 * P r 0) * (hadamardQubit 0 0 * P r 0) *
              (-Complex.I * (if 0 ≤ w r then (1 : ℂ) else -1)) *
              vecInner ψ.vec (W r g₁ *ᵥ ψ.vec)
            else
              star (hadamardQubit 1 0 * P r 0) * (hadamardQubit 1 0 * P r 0) *
              (Complex.I * (if 0 ≤ w r then (1 : ℂ) else -1)) *
              vecInner ψ.vec ((W r g₁)ᴴ *ᵥ ψ.vec) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => hswap b r
      rw [hswap_all, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      have hHsq : star (hadamardQubit 0 0) * hadamardQubit 0 0 = (1 / 2 : ℂ) ∧
          star (hadamardQubit 1 0) * hadamardQubit 1 0 = (1 / 2 : ℂ) := by
        have hsqR : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = (1 / 2 : ℝ) := by
          rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        have hsqC : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
          have h := congrArg Complex.ofReal hsqR
          simpa [Complex.ofReal_mul, Complex.ofReal_inv] using h
        simp [hadamardQubit_col0, hsqC]
      have hPsq : star (P r 0) * P r 0 = ((|w r| / ∑ k, |w k| : ℝ) : ℂ) := by
        have hcol : P r 0 = (lcuAmpVec w r : ℂ) := householderPrep_col0 (lcuAmpVec w) hPnorm r
        rw [hcol, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
          lcuAmpVec, Real.sq_sqrt (div_nonneg (abs_nonneg _) hS.le)]
      have hw_sgn : ((|w r| / ∑ k, |w k| : ℝ) : ℂ) * (if 0 ≤ w r then (1 : ℂ) else -1) =
          ((w r / ∑ k, |w k| : ℝ) : ℂ) := by
        split_ifs with hw0
        · rw [abs_of_nonneg hw0, mul_one]
        · rw [abs_of_neg (not_le.mp hw0)]; push_cast; ring
      have hadj_inner : vecInner ψ.vec ((W r g₁)ᴴ *ᵥ ψ.vec) =
          star (vecInner ψ.vec (W r g₁ *ᵥ ψ.vec)) := by
        simp only [vecInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
          star_mul, star_star, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have him : (1 / 2 : ℂ) * (-Complex.I * vecInner ψ.vec (W r g₁ *ᵥ ψ.vec) +
          Complex.I * star (vecInner ψ.vec (W r g₁ *ᵥ ψ.vec))) =
          ((Complex.im (vecInner ψ.vec (W r g₁ *ᵥ ψ.vec)) : ℝ) : ℂ) := by
        set z := vecInner ψ.vec (W r g₁ *ᵥ ψ.vec)
        apply Complex.ext
        · simp; ring
        · simp
      calc star (hadamardQubit 0 0 * P r 0) * (hadamardQubit 0 0 * P r 0) *
              (-Complex.I * (if 0 ≤ w r then (1 : ℂ) else -1)) * vecInner ψ.vec (W r g₁ *ᵥ ψ.vec) +
            star (hadamardQubit 1 0 * P r 0) * (hadamardQubit 1 0 * P r 0) *
              (Complex.I * (if 0 ≤ w r then (1 : ℂ) else -1)) * vecInner ψ.vec ((W r g₁)ᴴ *ᵥ ψ.vec)
          = (star (P r 0) * P r 0 * (if 0 ≤ w r then (1 : ℂ) else -1)) *
              ((star (hadamardQubit 0 0) * hadamardQubit 0 0) * (-Complex.I * vecInner ψ.vec (W r g₁ *ᵥ ψ.vec)) +
               (star (hadamardQubit 1 0) * hadamardQubit 1 0) * (Complex.I * vecInner ψ.vec ((W r g₁)ᴴ *ᵥ ψ.vec))) := by
            simp only [star_mul]; ring
        _ = ((w r / ∑ k, |w k| : ℝ) : ℂ) *
              ((1 / 2 : ℂ) * (-Complex.I * vecInner ψ.vec (W r g₁ *ᵥ ψ.vec) +
                Complex.I * star (vecInner ψ.vec (W r g₁ *ᵥ ψ.vec)))) := by
            rw [hPsq, hw_sgn, hHsq.1, hHsq.2, hadj_inner]; ring
        _ = ((w r / ∑ k, |w k| : ℝ) : ℂ) * ((Complex.im (vecInner ψ.vec (W r g₁ *ᵥ ψ.vec)) : ℝ) : ℂ) := by
            rw [him]
    rw [hsum_g]
    simp_rw [← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => by ring
  · simp only [hgg, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun q₁ _ => ?_
    have hnot : ¬ (k.2.2 = g₁ ∧ k.2.2 = g₂) := fun h => hgg (h.1.symm.trans h.2)
    simp [hnot]

end TwoQueryBlockEncoding

/-! ## Section 3: Exact Compilation of `cleanSimUnitary` into `AbstractQueryStep`s -/

section CompiledCleanSimCircuit

/-- Work register (excluding `QubitVec n`) for clean-workspace simulation of `uBlockMat`:
    `TaylorAnc` prefix `(Fin (m_sim + 2) × Qubit × ZMod (2^(counterBits m_sim)))` paired with
    `uBlockSteps` work register `Qubit × Fin (m' + 1) × Grid`. -/
abbrev SimWorkReg (m_sim m' : ℕ) (Grid : Type) : Type :=
  (Fin (m_sim + 2) × Qubit × ZMod (2 ^ counterBits m_sim)) × (Qubit × Fin (m' + 1) × Grid)

/-- Canonical zero-preserving equivalence between `SimWorkReg m_sim m' Grid × QubitVec n` and
    `TaylorAnc m_sim (Qubit × Fin (m' + 1) × QubitVec n) × Grid`. -/
def simLayoutEquiv (n m_sim m' : ℕ) (Grid : Type) :
    SimWorkReg m_sim m' Grid × QubitVec n ≃
      TaylorAnc m_sim (Qubit × Fin (m' + 1) × QubitVec n) × Grid where
  toFun p := ((p.1.1.1, p.1.1.2.1, (p.1.1.2.2, (p.1.2.1, p.1.2.2.1, p.2))), p.1.2.2.2)
  invFun q := (((q.1.1, q.1.2.1, q.1.2.2.1), (q.1.2.2.2.1, q.1.2.2.2.2.1, q.2)), q.1.2.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Single controlled step on `TaylorAnc m_sim A × d`: when `j < k ≤ m_sim`, applies
    `reusableStep (counterBits m_sim) U_A` on `(ZMod ..., A) × d`; else identity. -/
private def ctrlTaylorStepMat {m_sim : ℕ} {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d] (j : ℕ) (U_A : Matrix (A × d) (A × d) ℂ) :
    Matrix (TaylorAnc m_sim A × d) (TaylorAnc m_sim A × d) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 then
      if j < p.1.1.val ∧ p.1.1.val ≤ m_sim then
        reusableStep (counterBits m_sim) U_A (p.1.2.2, p.2) (q.1.2.2, q.2)
      else if p.1.2.2 = q.1.2.2 ∧ p.2 = q.2 then 1 else 0
    else 0

/-- Controlled `failCounterInc` unitary on `TaylorAnc m_sim A × d` (0 queries, `U_prep`-independent). -/
private def ctrlFailIncMat {m_sim : ℕ} {A d : Type} [DecidableEq A] [Zero A] [DecidableEq d]
    (j : ℕ) : Matrix (TaylorAnc m_sim A × d) (TaylorAnc m_sim A × d) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 then
      if j < p.1.1.val ∧ p.1.1.val ≤ m_sim then
        failCounterInc (counterBits m_sim) (A := A) (d := d) (p.1.2.2, p.2) (q.1.2.2, q.2)
      else if p.1.2.2 = q.1.2.2 ∧ p.2 = q.2 then 1 else 0
    else 0

private lemma ctrlFailIncMat_unitary {m_sim : ℕ} {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d] (j : ℕ) :
    ctrlFailIncMat (m_sim := m_sim) (A := A) (d := d) j ∈
      Matrix.unitaryGroup (TaylorAnc m_sim A × d) ℂ := by
  have hF : failCounterInc (counterBits m_sim) (A := A) (d := d) *
      (failCounterInc (counterBits m_sim) (A := A) (d := d))ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp (failCounterInc_unitary (counterBits m_sim))
  rw [Matrix.mem_unitaryGroup_iff]
  change ctrlFailIncMat j * (ctrlFailIncMat j)ᴴ = 1
  ext ⟨⟨k₁, z₁, w₁⟩, x₁⟩ ⟨⟨k₂, z₂, w₂⟩, x₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  -- Wait: keep `w : ZMod _ × A` intact by expanding only 3 levels!
  change ∑ k : Fin (m_sim + 2), ∑ z : Qubit, ∑ c : ZMod (2 ^ counterBits m_sim), ∑ a : A, ∑ x : d,
      ctrlFailIncMat (m_sim := m_sim) j ((k₁, z₁, w₁), x₁) ((k, z, (c, a)), x) *
      (ctrlFailIncMat (m_sim := m_sim) j)ᴴ ((k, z, (c, a)), x) ((k₂, z₂, w₂), x₂) =
    (1 : Matrix (TaylorAnc m_sim A × d) _ ℂ) ((k₁, z₁, w₁), x₁) ((k₂, z₂, w₂), x₂)
  simp only [Matrix.conjTranspose_apply, ctrlFailIncMat, Matrix.of_apply, Matrix.one_apply,
    Prod.mk.injEq]
  rw [Finset.sum_eq_single k₁]
  · rw [Finset.sum_eq_single z₁]
    · by_cases hkz : k₁ = k₂ ∧ z₁ = z₂
      · rcases hkz with ⟨rfl, rfl⟩
        simp only [true_and, ↓reduceIte]
        by_cases hc : j < k₁.val ∧ k₁.val ≤ m_sim
        · simp only [hc]
          have h1 := congrFun₂ hF (w₁, x₁) (w₂, x₂)
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
            Matrix.one_apply, Prod.mk.injEq] using h1
        · simp only [hc, ↓reduceIte]
          rcases w₁ with ⟨c₁, a₁⟩; rcases w₂ with ⟨c₂, a₂⟩
          rw [Finset.sum_eq_single c₁]
          · rw [Finset.sum_eq_single a₁]
            · rw [Finset.sum_eq_single x₁]
              · by_cases hcc : c₁ = c₂ <;> by_cases ha : a₁ = a₂ <;> by_cases hx : x₁ = x₂
                · subst hcc; subst ha; subst hx; simp
                · subst hcc; subst ha; simp [hx, Ne.symm hx]
                · subst hcc; simp [ha, Ne.symm ha]
                · subst hcc; simp [ha, Ne.symm ha]
                · simp [hcc, Ne.symm hcc]
                · simp [hcc, Ne.symm hcc]
                · simp [hcc, Ne.symm hcc]
                · simp [hcc, Ne.symm hcc]
              · intro x _ hx; simp [Ne.symm hx]
              · simp
            · intro a _ ha
              refine Finset.sum_eq_zero fun x _ => ?_
              simp [Ne.symm ha]
            · simp
          · intro c _ hc'
            refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun x _ => ?_
            simp [Ne.symm hc']
          · simp
      · have hne : ¬ (k₂ = k₁ ∧ z₂ = z₁) := fun h => hkz ⟨h.1.symm, h.2.symm⟩
        simp only [hne, ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero]
        simp [show ¬ ((k₁ = k₂ ∧ z₁ = z₂ ∧ w₁ = w₂) ∧ x₁ = x₂) from fun h => hkz ⟨h.1.1, h.1.2.1⟩]
    · intro z _ hz
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun x _ => ?_; simp [Ne.symm hz]
    · simp
  · intro k _ hk
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun x _ => ?_; simp [Ne.symm hk]
  · simp

/-- Phase + zero-padding unitary on `TaylorAnc m_sim A × d` (0 queries, `U_prep`-independent). -/
private def taylorPhasePadMat {m_sim : ℕ} {A d : Type} [DecidableEq A] [DecidableEq d]
    (x : ℝ) : Matrix (TaylorAnc m_sim A × d) (TaylorAnc m_sim A × d) ℂ :=
  let sgn : ℂ := if 0 ≤ x then 1 else -1
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 ∧ p.1.2.2 = q.1.2.2 ∧ p.2 = q.2 then
      if p.1.1.val ≤ m_sim then
        if p.1.2.1 = q.1.2.1 then (-Complex.I * sgn) ^ p.1.1.val else 0
      else
        (Qubit.X : Matrix Qubit Qubit ℂ) p.1.2.1 q.1.2.1
    else 0

private lemma taylorPhasePadMat_unitary {m_sim : ℕ} {A d : Type} [Fintype A] [DecidableEq A]
    [Fintype d] [DecidableEq d] (x : ℝ) :
    taylorPhasePadMat (m_sim := m_sim) (A := A) (d := d) x ∈
      Matrix.unitaryGroup (TaylorAnc m_sim A × d) ℂ := by
  have hX : (Qubit.X : Matrix Qubit Qubit ℂ) * (Qubit.X : Matrix Qubit Qubit ℂ)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp Qubit.X.2
  let sgn : ℂ := if 0 ≤ x then 1 else -1
  have hph : ∀ k : ℕ, ((-Complex.I * sgn) ^ k) * star ((-Complex.I * sgn) ^ k) = 1 := by
    intro k
    rw [star_pow, ← mul_pow]
    have h1 : (-Complex.I * sgn) * star (-Complex.I * sgn) = 1 := by
      dsimp only [sgn]; split_ifs <;> simp
    rw [h1, one_pow]
  rw [Matrix.mem_unitaryGroup_iff]
  change taylorPhasePadMat x * (taylorPhasePadMat x)ᴴ = 1
  ext ⟨⟨k₁, z₁, w₁⟩, x₁⟩ ⟨⟨k₂, z₂, w₂⟩, x₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum3 : ∀ f : TaylorAnc m_sim A → d → ℂ,
      (∑ p : TaylorAnc m_sim A, ∑ y : d, f p y) =
      ∑ k : Fin (m_sim + 2), ∑ z : Qubit, ∑ w : ZMod (2 ^ counterBits m_sim) × A, ∑ y : d,
        f (k, z, w) y := fun f => by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ => Fintype.sum_prod_type _
  rw [hsum3]
  simp only [Matrix.conjTranspose_apply, taylorPhasePadMat, Matrix.of_apply, Matrix.one_apply,
    Prod.mk.injEq]
  rw [Finset.sum_eq_single k₁]
  · by_cases hkw : k₁ = k₂ ∧ w₁ = w₂ ∧ x₁ = x₂
    · rcases hkw with ⟨rfl, rfl, rfl⟩
      have hinner : ∀ z : Qubit,
          ∑ w : ZMod (2 ^ counterBits m_sim) × A, ∑ y : d,
            (if k₁ = k₁ ∧ w₁ = w ∧ x₁ = y then
              if k₁.val ≤ m_sim then if z₁ = z then (-Complex.I * sgn) ^ k₁.val else 0
              else (Qubit.X : Matrix Qubit Qubit ℂ) z₁ z
            else 0) *
            star (if k₁ = k₁ ∧ w₁ = w ∧ x₁ = y then
              if k₁.val ≤ m_sim then if z₂ = z then (-Complex.I * sgn) ^ k₁.val else 0
              else (Qubit.X : Matrix Qubit Qubit ℂ) z₂ z
            else 0) =
          (if k₁.val ≤ m_sim then
            (if z₁ = z then (-Complex.I * sgn) ^ k₁.val else 0) *
            star (if z₂ = z then (-Complex.I * sgn) ^ k₁.val else 0)
          else
            (Qubit.X : Matrix Qubit Qubit ℂ) z₁ z * star ((Qubit.X : Matrix Qubit Qubit ℂ) z₂ z)) := by
        intro z
        rw [Finset.sum_eq_single w₁]
        · rw [Finset.sum_eq_single x₁]
          · simp only [true_and, ↓reduceIte]
            split_ifs <;> rfl
          · intro y _ hy; simp [Ne.symm hy]
          · simp
        · intro w _ hw
          refine Finset.sum_eq_zero fun y _ => ?_; simp [Ne.symm hw]
        · simp
      refine (Finset.sum_congr rfl fun z _ => hinner z).trans ?_
      by_cases hk : k₁.val ≤ m_sim
      · simp only [hk, ↓reduceIte, true_and, and_true]
        rw [Finset.sum_eq_single z₁]
        · by_cases hz : z₁ = z₂
          · subst hz; simp only [↓reduceIte]; exact hph k₁.val
          · simp [hz, Ne.symm hz]
        · intro z _ hz; simp [Ne.symm hz]
        · simp
      · simp only [hk, ↓reduceIte, true_and, and_true]
        have hXz := congrFun₂ hX z₁ z₂
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hXz
    · have hne : ¬ ((k₁ = k₂ ∧ z₁ = z₂ ∧ w₁ = w₂) ∧ x₁ = x₂) :=
        fun h => hkw ⟨h.1.1, h.1.2.2, h.2⟩
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun w _ =>
        Finset.sum_eq_zero fun y _ => ?_
      by_cases h1 : w₁ = w ∧ x₁ = y
      · have h2 : ¬ (k₂ = k₁ ∧ w₂ = w ∧ x₂ = y) :=
          fun h => hkw ⟨h.1.symm, h1.1.trans h.2.1.symm, h1.2.trans h.2.2.symm⟩
        simp [h2]
      · simp [h1]
  · intro k _ hk
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun w _ =>
      Finset.sum_eq_zero fun y _ => ?_; simp [Ne.symm hk]
  · simp

/-- Exact `t`-step prefix matrix product of `ctrlTaylorStepMat j U_A` for `j = 0, …, t - 1`. -/
private def ctrlTaylorPrefixMat {m_sim : ℕ} {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d] (U_A : Matrix (A × d) (A × d) ℂ) :
    ℕ → Matrix (TaylorAnc m_sim A × d) (TaylorAnc m_sim A × d) ℂ
  | 0 => 1
  | t + 1 => ctrlTaylorStepMat t U_A * ctrlTaylorPrefixMat U_A t

private lemma ctrlTaylorPrefixMat_apply {m_sim : ℕ} {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d] (U_A : Matrix (A × d) (A × d) ℂ) :
    ∀ (t : ℕ) (p q : TaylorAnc m_sim A × d),
      ctrlTaylorPrefixMat (m_sim := m_sim) U_A t p q =
        if p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 then
          if p.1.1.val ≤ m_sim then
            reusableProdAux (counterBits m_sim) (min t p.1.1.val) (fun _ => U_A)
              (p.1.2.2, p.2) (q.1.2.2, q.2)
          else if p.1.2.2 = q.1.2.2 ∧ p.2 = q.2 then 1 else 0
        else 0 := by
  intro t
  induction t with
  | zero =>
    intro ⟨⟨k₁, z₁, w₁⟩, x₁⟩ ⟨⟨k₂, z₂, w₂⟩, x₂⟩
    simp only [ctrlTaylorPrefixMat, Matrix.one_apply, Prod.mk.injEq]
    change (if ((k₁ = k₂ ∧ z₁ = z₂ ∧ w₁ = w₂) ∧ x₁ = x₂) then (1 : ℂ) else 0) =
      if k₁ = k₂ ∧ z₁ = z₂ then
        if k₁.val ≤ m_sim then (1 : Matrix _ _ ℂ) (w₁, x₁) (w₂, x₂)
        else if w₁ = w₂ ∧ x₁ = x₂ then 1 else 0
      else 0
    by_cases hk : k₁ = k₂ <;> by_cases hz : z₁ = z₂ <;> by_cases hkm : k₁.val ≤ m_sim <;>
      by_cases hw : w₁ = w₂ <;> by_cases hx : x₁ = x₂ <;>
      simp [Matrix.one_apply, hk, hz, hw, hx]
  | succ t ih =>
    intro ⟨⟨k₁, z₁, w₁⟩, x₁⟩ ⟨⟨k₂, z₂, w₂⟩, x₂⟩
    rw [ctrlTaylorPrefixMat, Matrix.mul_apply, Fintype.sum_prod_type]
    have hsum3 : ∀ f : TaylorAnc m_sim A → d → ℂ,
        (∑ p : TaylorAnc m_sim A, ∑ y : d, f p y) =
        ∑ k : Fin (m_sim + 2), ∑ z : Qubit, ∑ w : ZMod (2 ^ counterBits m_sim) × A, ∑ y : d,
          f (k, z, w) y := fun f => by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ => Fintype.sum_prod_type _
    rw [hsum3]
    rw [Finset.sum_eq_single k₁]
    · rw [Finset.sum_eq_single z₁]
      · by_cases hkz : k₁ = k₂ ∧ z₁ = z₂
        · rcases hkz with ⟨rfl, rfl⟩
          simp only [true_and, ↓reduceIte]
          by_cases hkm : k₁.val ≤ m_sim
          · simp only [hkm, ↓reduceIte]
            by_cases htk : t < k₁.val
            · have hmin1 : min (t + 1) k₁.val = t + 1 := Nat.min_eq_left (by omega)
              have hmin2 : min t k₁.val = t := Nat.min_eq_left (by omega)
              rw [hmin1]
              have hstep : ∀ (w : ZMod (2 ^ counterBits m_sim) × A) (x : d),
                  ctrlTaylorStepMat (m_sim := m_sim) t U_A ((k₁, z₁, w₁), x₁) ((k₁, z₁, w), x) *
                  ctrlTaylorPrefixMat (m_sim := m_sim) U_A t ((k₁, z₁, w), x) ((k₁, z₁, w₂), x₂) =
                  reusableStep (counterBits m_sim) U_A (w₁, x₁) (w, x) *
                  reusableProdAux (counterBits m_sim) t (fun _ => U_A) (w, x) (w₂, x₂) := by
                intro w x
                rw [ih ((k₁, z₁, w), x) ((k₁, z₁, w₂), x₂), hmin2]
                simp [ctrlTaylorStepMat, hkm, htk]
              refine (Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => hstep w x).trans ?_
              conv_rhs => rw [reusableProdAux, Matrix.mul_apply, Fintype.sum_prod_type]
            · have hmin1 : min (t + 1) k₁.val = k₁.val := Nat.min_eq_right (by omega)
              have hmin2 : min t k₁.val = k₁.val := Nat.min_eq_right (by omega)
              rw [hmin1]
              rw [Finset.sum_eq_single w₁]
              · rw [Finset.sum_eq_single x₁]
                · rw [ih ((k₁, z₁, w₁), x₁) ((k₁, z₁, w₂), x₂), hmin2]
                  simp [ctrlTaylorStepMat, hkm, htk]
                · intro x _ hx; simp [ctrlTaylorStepMat, htk, Ne.symm hx]
                · simp
              · intro w _ hw
                refine Finset.sum_eq_zero fun x _ => ?_
                simp [ctrlTaylorStepMat, htk, Ne.symm hw]
              · simp
          · simp only [hkm, ↓reduceIte]
            rw [Finset.sum_eq_single w₁]
            · rw [Finset.sum_eq_single x₁]
              · rw [ih ((k₁, z₁, w₁), x₁) ((k₁, z₁, w₂), x₂)]
                simp [ctrlTaylorStepMat, hkm]
              · intro x _ hx; simp [ctrlTaylorStepMat, hkm, Ne.symm hx]
              · simp
            · intro w _ hw
              refine Finset.sum_eq_zero fun x _ => ?_
              simp [ctrlTaylorStepMat, hkm, Ne.symm hw]
            · simp
        · simp only [hkz, ↓reduceIte]
          refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun x _ => ?_
          rw [ih ((k₁, z₁, w), x) ((k₂, z₂, w₂), x₂)]
          simp [hkz]
      · intro z _ hz
        refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun x _ => ?_
        simp [ctrlTaylorStepMat, Ne.symm hz]
      · simp
    · intro k _ hk
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun w _ =>
        Finset.sum_eq_zero fun x _ => ?_
      simp [ctrlTaylorStepMat, Ne.symm hk]
    · simp

private lemma taylorSelect_eq_phasePad_mul_prefix {m_sim : ℕ} {A d : Type} [Fintype A] [DecidableEq A]
    [Zero A] [Fintype d] [DecidableEq d] (U_A : Matrix (A × d) (A × d) ℂ) (x : ℝ) :
    taylorSelect (m := m_sim) U_A x =
      taylorPhasePadMat (m_sim := m_sim) x * ctrlTaylorPrefixMat (m_sim := m_sim) U_A m_sim := by
  ext ⟨⟨k₁, z₁, w₁⟩, x₁⟩ ⟨⟨k₂, z₂, w₂⟩, x₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum3 : ∀ f : TaylorAnc m_sim A → d → ℂ,
      (∑ p : TaylorAnc m_sim A, ∑ y : d, f p y) =
      ∑ k : Fin (m_sim + 2), ∑ z : Qubit, ∑ w : ZMod (2 ^ counterBits m_sim) × A, ∑ y : d,
        f (k, z, w) y := fun f => by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ => Fintype.sum_prod_type _
  rw [hsum3]
  rw [Finset.sum_eq_single k₁]
  · by_cases hk : k₁ = k₂
    · subst hk
      by_cases hkm : k₁.val ≤ m_sim
      · rw [Finset.sum_eq_single z₁]
        · rw [Finset.sum_eq_single w₁]
          · rw [Finset.sum_eq_single x₁]
            · rw [ctrlTaylorPrefixMat_apply]
              have hmin : min m_sim k₁.val = k₁.val := Nat.min_eq_right hkm
              rw [hmin]
              by_cases hz : z₁ = z₂
              · subst hz; simp [taylorSelect, taylorPhasePadMat, hkm]
              · simp [taylorSelect, taylorPhasePadMat, hkm, hz]
            · intro y _ hy; simp [taylorPhasePadMat, Ne.symm hy]
            · simp
          · intro w _ hw
            refine Finset.sum_eq_zero fun y _ => ?_; simp [taylorPhasePadMat, Ne.symm hw]
          · simp
        · intro z _ hz
          refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun y _ => ?_
          simp [taylorPhasePadMat, hkm, Ne.symm hz]
        · simp
      · rw [Finset.sum_eq_single z₂]
        · rw [Finset.sum_eq_single w₁]
          · rw [Finset.sum_eq_single x₁]
            · rw [ctrlTaylorPrefixMat_apply]
              by_cases hwx : w₁ = w₂ ∧ x₁ = x₂
              · rcases hwx with ⟨rfl, rfl⟩; simp [taylorSelect, taylorPhasePadMat, hkm]
              · simp [taylorSelect, taylorPhasePadMat, hkm, hwx]
            · intro y _ hy; simp [taylorPhasePadMat, Ne.symm hy]
            · simp
          · intro w _ hw
            refine Finset.sum_eq_zero fun y _ => ?_; simp [taylorPhasePadMat, Ne.symm hw]
          · simp
        · intro z _ hz
          refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun y _ => ?_
          rw [ctrlTaylorPrefixMat_apply]; simp [hz]
        · simp
    · simp only [taylorSelect, Matrix.of_apply, hk, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun w _ =>
        Finset.sum_eq_zero fun y _ => ?_
      rw [ctrlTaylorPrefixMat_apply]; simp [hk]
  · intro k _ hk
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun w _ =>
      Finset.sum_eq_zero fun y _ => ?_
    simp [taylorPhasePadMat, Ne.symm hk]
  · simp

/-- Exact `AbstractQueryStep` sequence implementing `ctrlTaylorStepMat j (uBlockMat U_prep)`:
    `liftCtrlSteps` of `uBlockSteps` (**2 queries**) followed by `ctrlFailIncMat j` (**0 queries**). -/
def ctrlTaylorStepSteps {n m_sim m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ) (j : ℕ) :
    List (AbstractQueryStep (SimWorkReg m_sim m' Grid) n) :=
  let cond : Fin (m_sim + 2) × Qubit × ZMod (2 ^ counterBits m_sim) → Bool :=
    fun c => decide (j < c.1.val ∧ c.1.val ≤ m_sim)
  let failU := reindexMat (simLayoutEquiv n m_sim m' Grid).symm
    (ctrlFailIncMat (m_sim := m_sim) (A := Qubit × Fin (m' + 1) × QubitVec n) (d := Grid) j)
  let hfailU := reindexMat_unitary (simLayoutEquiv n m_sim m' Grid).symm
    (ctrlFailIncMat_unitary (m_sim := m_sim) j)
  liftCtrlSteps cond (uBlockSteps w hS W hW) ++ [.localU failU hfailU]

lemma ctrlTaylorStepSteps_queryCount {n m_sim m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ) (j : ℕ) :
    AbstractQueryStep.queryCount (ctrlTaylorStepSteps (m_sim := m_sim) w hS W hW j) = 2 := by
  rw [ctrlTaylorStepSteps, AbstractQueryStep.queryCount_append, liftCtrlSteps_queryCount,
    uBlockSteps_queryCount]
  rfl

lemma ctrlTaylorStepSteps_evalUnitary {n m_sim m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ) (j : ℕ)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    reindexMat (simLayoutEquiv n m_sim m' Grid)
      (AbstractQueryStep.evalUnitary (ctrlTaylorStepSteps (m_sim := m_sim) w hS W hW j) U_prep) =
    ctrlTaylorStepMat (m_sim := m_sim) j (uBlockMat w hS W hW U_prep) := by
  rw [ctrlTaylorStepSteps, AbstractQueryStep.evalUnitary_append, liftCtrlSteps_evalUnitary,
    AbstractQueryStep.evalUnitary, AbstractQueryStep.evalUnitary, Matrix.one_mul,
    AbstractQueryStep.toUnitary, reindexMat_mul, reindexMat_symm]
  -- Check that `reindexMat simLayoutEquiv (liftCtrlMatrix cond (evalUnitary uBlockSteps))`
  -- matches controlled `liftSharedU (uBlockMat ...)`.
  ext ⟨⟨k₁, z₁, ca₁⟩, g₁⟩ ⟨⟨k₂, z₂, ca₂⟩, g₂⟩
  rcases ca₁ with ⟨c₁, a₁⟩
  rcases ca₂ with ⟨c₂, a₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum3 : ∀ f : TaylorAnc m_sim (Qubit × Fin (m' + 1) × QubitVec n) → Grid → ℂ,
      (∑ p, ∑ g, f p g) =
      ∑ k : Fin (m_sim + 2), ∑ z : Qubit,
        ∑ ca : ZMod (2 ^ counterBits m_sim) × (Qubit × Fin (m' + 1) × QubitVec n), ∑ g : Grid,
        f (k, z, ca) g := fun f => by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ => Fintype.sum_prod_type _
  rw [hsum3]
  rw [Finset.sum_eq_single k₁]
  · rw [Finset.sum_eq_single z₁]
    · by_cases hkz : k₁ = k₂ ∧ z₁ = z₂
      · rcases hkz with ⟨rfl, rfl⟩
        by_cases hc : j < k₁.val ∧ k₁.val ≤ m_sim
        · simp only [ctrlTaylorStepMat, Matrix.of_apply, true_and, hc, ↓reduceIte,
            reusableStep]
          conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun ca _ => Finset.sum_congr rfl fun g _ => ?_
          rcases ca with ⟨c, a⟩
          have h1 : ctrlFailIncMat (m_sim := m_sim) j
              ((k₁, z₁, (c₁, a₁)), g₁) ((k₁, z₁, (c, a)), g) =
            failCounterInc (counterBits m_sim) ((c₁, a₁), g₁) ((c, a), g) := by
            simp [ctrlFailIncMat, hc]
          have h2 : reindexMat (simLayoutEquiv n m_sim m' Grid)
              (liftCtrlMatrix (fun c : Fin (m_sim + 2) × Qubit × ZMod (2 ^ counterBits m_sim) =>
                decide (j < c.1.val ∧ c.1.val ≤ m_sim))
                (AbstractQueryStep.evalUnitary (uBlockSteps w hS W hW) U_prep))
              ((k₁, z₁, (c, a)), g) ((k₁, z₁, (c₂, a₂)), g₂) =
            liftSharedU (uBlockMat w hS W hW U_prep) ((c, a), g) ((c₂, a₂), g₂) := by
            simp only [reindexMat, simLayoutEquiv, Equiv.coe_fn_symm_mk, liftCtrlMatrix,
              liftSharedU, uBlockMat, beLayoutEquiv, Matrix.of_apply, Prod.mk.injEq, true_and]
            by_cases hcc : c = c₂
            · subst hcc; simp [hc]
            · simp [hcc]
          rw [h1, h2]
        · simp only [ctrlTaylorStepMat, Matrix.of_apply, true_and, hc, ↓reduceIte]
          rw [Finset.sum_eq_single (c₁, a₁)]
          · rw [Finset.sum_eq_single g₁]
            · have h1 : ctrlFailIncMat (m_sim := m_sim) j
                  ((k₁, z₁, (c₁, a₁)), g₁) ((k₁, z₁, (c₁, a₁)), g₁) = 1 := by
                simp [ctrlFailIncMat, hc]
              rw [h1, one_mul]
              simp only [reindexMat, simLayoutEquiv, Equiv.coe_fn_symm_mk, liftCtrlMatrix,
                Matrix.of_apply, Prod.mk.injEq, true_and, hc, decide_false, Bool.false_eq_true,
                ↓reduceIte]
              by_cases hcc : c₁ = c₂ <;> by_cases ha : a₁ = a₂ <;> by_cases hg : g₁ = g₂
              · subst hcc; subst ha; subst hg; simp
              · simp [hg]
              · rcases a₁ with ⟨b₁, r₁, q₁⟩; rcases a₂ with ⟨b₂, r₂, q₂⟩
                have hne : ¬ ((b₁ = b₂ ∧ r₁ = r₂ ∧ g₁ = g₂) ∧ q₁ = q₂) := by
                  intro h; exact ha (Prod.ext h.1.1 (Prod.ext h.1.2.1 h.2))
                simp [hcc, ha, hne]
              · simp [hg]
              · simp [hcc]
              · simp [hcc]
              · simp [hcc]
              · simp [hcc]
            · intro g _ hg; simp [ctrlFailIncMat, hc, Ne.symm hg]
            · simp
          · intro ca _ hca
            refine Finset.sum_eq_zero fun g _ => ?_; simp [ctrlFailIncMat, hc, Ne.symm hca]
          · simp
      · simp only [ctrlTaylorStepMat, Matrix.of_apply, hkz, ↓reduceIte]
        refine Finset.sum_eq_zero fun ca _ => Finset.sum_eq_zero fun g _ => ?_
        have hzero : reindexMat (simLayoutEquiv n m_sim m' Grid)
            (liftCtrlMatrix (fun c : Fin (m_sim + 2) × Qubit × ZMod (2 ^ counterBits m_sim) =>
              decide (j < c.1.val ∧ c.1.val ≤ m_sim))
              (AbstractQueryStep.evalUnitary (uBlockSteps w hS W hW) U_prep))
            ((k₁, z₁, ca), g) ((k₂, z₂, (c₂, a₂)), g₂) = 0 := by
          simp only [reindexMat, simLayoutEquiv, Equiv.coe_fn_symm_mk, liftCtrlMatrix,
            Matrix.of_apply, Prod.mk.injEq]
          have hne : ¬ (k₁ = k₂ ∧ z₁ = z₂ ∧ ca.1 = c₂) := fun h => hkz ⟨h.1, h.2.1⟩
          simp [hne]
        rw [hzero, mul_zero]
    · intro z _ hz
      refine Finset.sum_eq_zero fun ca _ => Finset.sum_eq_zero fun g _ => ?_
      simp [ctrlFailIncMat, Ne.symm hz]
    · simp
  · intro k _ hk
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun ca _ =>
      Finset.sum_eq_zero fun g _ => ?_
    simp [ctrlFailIncMat, Ne.symm hk]
  · simp

/-- Exact `AbstractQueryStep` sequence implementing `ctrlTaylorPrefixMat (uBlockMat U_prep) t`. -/
def ctrlTaylorPrefixSteps {n m_sim m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ℕ → List (AbstractQueryStep (SimWorkReg m_sim m' Grid) n)
  | 0 => []
  | t + 1 => ctrlTaylorPrefixSteps w hS W hW t ++ ctrlTaylorStepSteps (m_sim := m_sim) w hS W hW t

lemma ctrlTaylorPrefixSteps_queryCount {n m_sim m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ) (t : ℕ) :
    AbstractQueryStep.queryCount (ctrlTaylorPrefixSteps (m_sim := m_sim) w hS W hW t) = 2 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ctrlTaylorPrefixSteps, AbstractQueryStep.queryCount_append, ih, ctrlTaylorStepSteps_queryCount]
    omega

lemma ctrlTaylorPrefixSteps_evalUnitary {n m_sim m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ) (t : ℕ)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    reindexMat (simLayoutEquiv n m_sim m' Grid)
      (AbstractQueryStep.evalUnitary (ctrlTaylorPrefixSteps (m_sim := m_sim) w hS W hW t) U_prep) =
    ctrlTaylorPrefixMat (m_sim := m_sim) (uBlockMat w hS W hW U_prep) t := by
  induction t with
  | zero =>
    rw [ctrlTaylorPrefixSteps, ctrlTaylorPrefixMat, AbstractQueryStep.evalUnitary, reindexMat_one]
  | succ t ih =>
    rw [ctrlTaylorPrefixSteps, AbstractQueryStep.evalUnitary_append, reindexMat_mul, ih,
      ctrlTaylorStepSteps_evalUnitary, ctrlTaylorPrefixMat]

/-- Exact `AbstractQueryStep` sequence implementing `taylorLCUUnitary (uBlockMat U_prep) x`
    using **exactly `2 * m_sim`** queries. -/
def taylorLCUSteps {n m_sim m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (x : ℝ) (hx : |x| ≤ 1 / 2) :
    List (AbstractQueryStep (SimWorkReg m_sim m' Grid) n) :=
  let e := (simLayoutEquiv n m_sim m' Grid).symm
  let P := householderPrep (taylorAmp x m_sim)
  have hPu : P ∈ Matrix.unitaryGroup (Fin (m_sim + 2)) ℂ :=
    householderPrep_unitary (taylorAmp x m_sim) (taylorAmp_norm_sq hx m_sim)
  let prepM := liftTaylorPrep (A := Qubit × Fin (m' + 1) × QubitVec n) (d := Grid) P
  let prepAdjM := liftTaylorPrep (A := Qubit × Fin (m' + 1) × QubitVec n) (d := Grid) Pᴴ
  let phaseM := taylorPhasePadMat (m_sim := m_sim) (A := Qubit × Fin (m' + 1) × QubitVec n) (d := Grid) x
  let s1 : AbstractQueryStep (SimWorkReg m_sim m' Grid) n :=
    .localU (reindexMat e prepM) (reindexMat_unitary e (liftTaylorPrep_unitary hPu))
  let s2 : AbstractQueryStep (SimWorkReg m_sim m' Grid) n :=
    .localU (reindexMat e phaseM) (reindexMat_unitary e (taylorPhasePadMat_unitary x))
  let s3 : AbstractQueryStep (SimWorkReg m_sim m' Grid) n :=
    .localU (reindexMat e prepAdjM)
      (reindexMat_unitary e (liftTaylorPrep_unitary (unitaryGroup_conjTranspose_mem hPu)))
  (s1 :: ctrlTaylorPrefixSteps (m_sim := m_sim) w hS W hW m_sim) ++ [s2, s3]

lemma taylorLCUSteps_queryCount {n m_sim m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (x : ℝ) (hx : |x| ≤ 1 / 2) :
    AbstractQueryStep.queryCount (taylorLCUSteps (m_sim := m_sim) w hS W hW x hx) = 2 * m_sim := by
  unfold taylorLCUSteps
  rw [AbstractQueryStep.queryCount_append]
  have hcons : ∀ (s : AbstractQueryStep (SimWorkReg m_sim m' Grid) n)
      (l : List (AbstractQueryStep (SimWorkReg m_sim m' Grid) n)),
      s.isQuery = false → AbstractQueryStep.queryCount (s :: l) = AbstractQueryStep.queryCount l :=
    fun s l hs => by simp [AbstractQueryStep.queryCount, hs]
  rw [hcons _ _ rfl, ctrlTaylorPrefixSteps_queryCount]
  rfl

lemma taylorLCUSteps_evalUnitary {n m_sim m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (x : ℝ) (hx : |x| ≤ 1 / 2) (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    reindexMat (simLayoutEquiv n m_sim m' Grid)
      (AbstractQueryStep.evalUnitary (taylorLCUSteps (m_sim := m_sim) w hS W hW x hx) U_prep) =
    taylorLCUUnitary (m := m_sim) (uBlockMat w hS W hW U_prep) x := by
  rw [taylorLCUSteps, AbstractQueryStep.evalUnitary_append]
  simp only [AbstractQueryStep.evalUnitary, AbstractQueryStep.toUnitary, Matrix.one_mul]
  rw [reindexMat_mul, reindexMat_mul, reindexMat_mul,
    reindexMat_symm, reindexMat_symm, reindexMat_symm,
    ctrlTaylorPrefixSteps_evalUnitary,
    taylorLCUUnitary, taylorSelect_eq_phasePad_mul_prefix]
  simp only [Matrix.mul_assoc]

/-- Exact `AbstractQueryStep` sequence implementing `cleanSimUnitary (uBlockMat U_prep) t r m_sim`
    using **exactly `6 * r * m_sim`** queries. -/
def cleanSimSteps {n m_sim m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (t : ℝ) (r : ℕ) (hx : |t / (r : ℝ)| ≤ 1 / 2) :
    List (AbstractQueryStep (SimWorkReg m_sim m' Grid) n) :=
  let e := (simLayoutEquiv n m_sim m' Grid).symm
  let wSteps := taylorLCUSteps (m_sim := m_sim) w hS W hW (t / (r : ℝ)) hx
  let rMat : Matrix (TaylorAnc m_sim (Qubit × Fin (m' + 1) × QubitVec n) × Grid) _ ℂ := cleanReflect
  let rStep : AbstractQueryStep (SimWorkReg m_sim m' Grid) n :=
    .localU (reindexMat e rMat) (reindexMat_unitary e cleanReflect_unitary)
  let negOneU : Matrix (SimWorkReg m_sim m' Grid × QubitVec n) _ ℂ := -(1 : Matrix _ _ ℂ)
  have hNegOne : negOneU ∈ Matrix.unitaryGroup (SimWorkReg m_sim m' Grid × QubitVec n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change (-1) * (-1)ᴴ = 1
    simp
  let stepSteps := wSteps ++ [rStep] ++ invertSteps wSteps ++ [rStep] ++ wSteps ++ [.localU negOneU hNegOne]
  repeatSteps r stepSteps

lemma cleanSimSteps_queryCount {n m_sim m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (t : ℝ) (r : ℕ) (hx : |t / (r : ℝ)| ≤ 1 / 2) :
    AbstractQueryStep.queryCount (cleanSimSteps (m_sim := m_sim) w hS W hW t r hx) =
      6 * r * m_sim := by
  unfold cleanSimSteps
  rw [repeatSteps_queryCount, AbstractQueryStep.queryCount_append, AbstractQueryStep.queryCount_append,
    AbstractQueryStep.queryCount_append, AbstractQueryStep.queryCount_append,
    AbstractQueryStep.queryCount_append, invertSteps_queryCount, taylorLCUSteps_queryCount]
  have hloc : ∀ (U : Matrix (SimWorkReg m_sim m' Grid × QubitVec n) _ ℂ) hU,
      AbstractQueryStep.queryCount [.localU U hU] = 0 := fun _ _ => rfl
  rw [hloc, hloc]
  ring

lemma cleanSimSteps_evalUnitary {n m_sim m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (t : ℝ) (r : ℕ) (hx : |t / (r : ℝ)| ≤ 1 / 2)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    reindexMat (simLayoutEquiv n m_sim m' Grid)
      (AbstractQueryStep.evalUnitary (cleanSimSteps (m_sim := m_sim) w hS W hW t r hx) U_prep) =
    cleanSimUnitary (uBlockMat w hS W hW U_prep) t r m_sim := by
  rw [cleanSimSteps, repeatSteps_evalUnitary, reindexMat_pow, cleanSimUnitary]
  congr 1
  simp only [AbstractQueryStep.evalUnitary_append, AbstractQueryStep.evalUnitary,
    AbstractQueryStep.toUnitary, Matrix.one_mul, invertSteps_evalUnitary,
    reindexMat_mul, reindexMat_neg, reindexMat_one, reindexMat_symm,
    ← reindexMat_conjTranspose, taylorLCUSteps_evalUnitary, cleanSimStepUnitary]
  simp only [Matrix.neg_mul, Matrix.one_mul, Matrix.mul_assoc]

end CompiledCleanSimCircuit

/-! ## Section 4: `b_med`-Run Clean-Reset Median Query Program & Born-Rule Accuracy -/

section MedianBoostedQueryCircuit

/-- Shared clean ancilla core (excluding the `b_med` grid slots and `QubitVec n`). -/
abbrev SimAncCore (m_sim m' : ℕ) : Type :=
  (Fin (m_sim + 2) × Qubit × ZMod (2 ^ counterBits m_sim)) × (Qubit × Fin (m' + 1))

/-- Full work register for `b_med` sequential clean-reset runs on disjoint grid slots. -/
abbrev MultiRunWork (b_med m_sim m' : ℕ) (Grid : Type) : Type :=
  (Fin b_med → Grid) × SimAncCore m_sim m'

local instance instDecidableEqSimAncCoreHuggins (m_sim m' : ℕ) :
    DecidableEq (SimAncCore m_sim m') :=
  @instDecidableEqProd _ _
    (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance inferInstance))
    (@instDecidableEqProd _ _ inferInstance inferInstance)

local instance instDecidableEqMultiRunWorkHuggins (b_med m_sim m' : ℕ) (Grid : Type)
    [DecidableEq Grid] : DecidableEq (MultiRunWork b_med m_sim m' Grid) :=
  @instDecidableEqProd _ _ inferInstance (instDecidableEqSimAncCoreHuggins m_sim m')

local instance instDecidableEqSlotRestHuggins (b_med : ℕ) (i : Fin b_med) (Grid : Type)
    [DecidableEq Grid] : DecidableEq ({j : Fin b_med // j ≠ i} → Grid) :=
  Fintype.decidablePiFintype

/-- Equivalence isolating grid slot `i : Fin b_med` from the other `b_med - 1` slots. -/
def splitSlotEquiv {b_med : ℕ} {Grid : Type} [DecidableEq (Fin b_med)] (i : Fin b_med) :
    (Fin b_med → Grid) ≃ Grid × ({j : Fin b_med // j ≠ i} → Grid) where
  toFun f := (f i, fun j => f j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv f := by funext j; by_cases h : j = i <;> simp [h]
  right_inv p := by
    ext
    · simp
    · rename_i j; simp [j.2]

/-- Work-register equivalence mapping `({j ≠ i} → Grid) × SimWorkReg` to `MultiRunWork`. -/
def slotWorkEquiv {b_med m_sim m' : ℕ} {Grid : Type} (i : Fin b_med) :
    ({j : Fin b_med // j ≠ i} → Grid) × SimWorkReg m_sim m' Grid ≃
      MultiRunWork b_med m_sim m' Grid where
  toFun p := ((splitSlotEquiv i).symm (p.2.2.2.2, p.1), (p.2.1, (p.2.2.1, p.2.2.2.1)))
  invFun q := (fun j => q.1 j.1, (q.2.1, (q.2.2.1, q.2.2.2, q.1 i)))
  left_inv p := by
    rcases p with ⟨rest, ⟨c, ⟨b, r, g⟩⟩⟩
    ext
    · rename_i j; simp [splitSlotEquiv, j.2]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp [splitSlotEquiv]
  right_inv q := by
    rcases q with ⟨f, ⟨c, ⟨b, r⟩⟩⟩
    ext j
    · by_cases h : j = i <;> simp [splitSlotEquiv, h]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

/-- Joint `(MultiRunWork × QubitVec n) ≃ TaylorAnc × (Grid × ({j ≠ i} → Grid))` equivalence
    matching `clean_sim_general_anc_of_ge` with reference `ref = {j ≠ i} → Grid`. -/
def slotCleanEquiv {n b_med m_sim m' : ℕ} {Grid : Type} (i : Fin b_med) :
    MultiRunWork b_med m_sim m' Grid × QubitVec n ≃
      TaylorAnc m_sim (Qubit × Fin (m' + 1) × QubitVec n) ×
        (Grid × ({j : Fin b_med // j ≠ i} → Grid)) where
  toFun p :=
    ((p.1.2.1.1, p.1.2.1.2.1, (p.1.2.1.2.2, (p.1.2.2.1, p.1.2.2.2, p.2))),
      (p.1.1 i, fun j => p.1.1 j.1))
  invFun q :=
    (((splitSlotEquiv i).symm q.2,
      ((q.1.1, q.1.2.1, q.1.2.2.1), (q.1.2.2.2.1, q.1.2.2.2.2.1))),
     q.1.2.2.2.2.2)
  left_inv p := by
    rcases p with ⟨⟨f, ⟨⟨k, z, c⟩, ⟨b, r⟩⟩⟩, q⟩
    ext j
    · by_cases h : j = i <;> simp [splitSlotEquiv, h]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  right_inv q := by
    rcases q with ⟨⟨k, z, ⟨c, ⟨b, r, u⟩⟩⟩, ⟨g, rest⟩⟩
    ext
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp [splitSlotEquiv]
    · rename_i j; simp [splitSlotEquiv, j.2]

/-- Apply a unitary `V` on `Grid` to slot `i : Fin b_med` of `MultiRunWork × QubitVec n` (0 queries). -/
def applySlotGridU {n b_med m_sim m' : ℕ} {Grid : Type} [DecidableEq Grid]
    (i : Fin b_med) (V : Matrix Grid Grid ℂ) :
    Matrix (MultiRunWork b_med m_sim m' Grid × QubitVec n)
           (MultiRunWork b_med m_sim m' Grid × QubitVec n) ℂ :=
  reindexMat (slotCleanEquiv (n := n) (b_med := b_med) (m_sim := m_sim) (m' := m') i).symm
    (Matrix.of fun p q =>
      if p.1 = q.1 ∧ p.2.2 = q.2.2 then V p.2.1 q.2.1 else 0)

lemma applySlotGridU_unitary {n b_med m_sim m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (i : Fin b_med) {V : Matrix Grid Grid ℂ} (hV : V ∈ Matrix.unitaryGroup Grid ℂ) :
    applySlotGridU (n := n) (b_med := b_med) (m_sim := m_sim) (m' := m') i V ∈
      Matrix.unitaryGroup (MultiRunWork b_med m_sim m' Grid × QubitVec n) ℂ := by
  refine reindexMat_unitary _ ?_
  have hVu : V * Vᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hV
  let M : Matrix (TaylorAnc m_sim (Qubit × Fin (m' + 1) × QubitVec n) ×
      (Grid × ({j : Fin b_med // j ≠ i} → Grid)))
      (TaylorAnc m_sim (Qubit × Fin (m' + 1) × QubitVec n) ×
      (Grid × ({j : Fin b_med // j ≠ i} → Grid))) ℂ :=
    Matrix.of fun p q => if p.1 = q.1 ∧ p.2.2 = q.2.2 then V p.2.1 q.2.1 else 0
  rw [Matrix.mem_unitaryGroup_iff]
  change M * Mᴴ = 1
  ext ⟨a₁, g₁, r₁⟩ ⟨a₂, g₂, r₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  conv_lhs => arg 2; ext a; rw [Fintype.sum_prod_type]
  simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single a₁]
  · by_cases har : a₁ = a₂ ∧ r₁ = r₂
    · rcases har with ⟨rfl, rfl⟩
      simp only [true_and, and_true]
      have hinner : ∀ g : Grid,
          ∑ r : {j : Fin b_med // j ≠ i} → Grid,
            (if r₁ = r then V g₁ g else 0) * star (if r₁ = r then V g₂ g else 0) =
          V g₁ g * star (V g₂ g) := by
        intro g
        rw [Finset.sum_eq_single r₁]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · simp
      simp_rw [hinner]
      have hVg := congrFun₂ hVu g₁ g₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hVg
    · have hne : ¬ (a₁ = a₂ ∧ g₁ = g₂ ∧ r₁ = r₂) := fun h => har ⟨h.1, h.2.2⟩
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun r _ => ?_
      by_cases h1 : r₁ = r
      · have h2 : ¬ (a₂ = a₁ ∧ r₂ = r) := fun h => har ⟨h.1.symm, h1.trans h.2.symm⟩
        simp [h2]
      · simp [h1]
  · intro a _ ha
    refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun r _ => ?_
    simp [Ne.symm ha]
  · simp

/-- One slot's `AbstractQueryStep` sequence on `MultiRunWork`:
    `initU` (0 queries) -> `cleanSimSteps` on slot `i` (`6 * r * m_sim` queries) -> `invQFT` (0 queries). -/
def oneSlotSteps {n b_med m_sim m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (t : ℝ) (r_sim : ℕ) (hx : |t / (r_sim : ℝ)| ≤ 1 / 2)
    (invQFT : Matrix Grid Grid ℂ) (hInvQFT : invQFT ∈ Matrix.unitaryGroup Grid ℂ)
    (i : Fin b_med) :
    List (AbstractQueryStep (MultiRunWork b_med m_sim m' Grid) n) :=
  let initStep : AbstractQueryStep (MultiRunWork b_med m_sim m' Grid) n :=
    .localU (applySlotGridU i invQFTᴴ) (applySlotGridU_unitary i (unitaryGroup_conjTranspose_mem hInvQFT))
  let simSteps :=
    equivSteps (slotWorkEquiv (b_med := b_med) (m_sim := m_sim) (m' := m') i)
      (liftCtrlSteps (fun _ : {j : Fin b_med // j ≠ i} → Grid => true)
        (cleanSimSteps (m_sim := m_sim) w hS W hW t r_sim hx))
  let qftStep : AbstractQueryStep (MultiRunWork b_med m_sim m' Grid) n :=
    .localU (applySlotGridU i invQFT) (applySlotGridU_unitary i hInvQFT)
  initStep :: (simSteps ++ [qftStep])

lemma oneSlotSteps_queryCount {n b_med m_sim m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (t : ℝ) (r_sim : ℕ) (hx : |t / (r_sim : ℝ)| ≤ 1 / 2)
    (invQFT : Matrix Grid Grid ℂ) (hInvQFT : invQFT ∈ Matrix.unitaryGroup Grid ℂ)
    (i : Fin b_med) :
    AbstractQueryStep.queryCount
      (oneSlotSteps (m_sim := m_sim) w hS W hW t r_sim hx invQFT hInvQFT i) =
      6 * r_sim * m_sim := by
  unfold oneSlotSteps
  change AbstractQueryStep.queryCount ([_] ++ (_ ++ [_])) = _
  rw [AbstractQueryStep.queryCount_append, AbstractQueryStep.queryCount_append,
    equivSteps_queryCount, liftCtrlSteps_queryCount, cleanSimSteps_queryCount]
  have hloc : ∀ (U : Matrix (MultiRunWork b_med m_sim m' Grid × QubitVec n) _ ℂ) hU,
      AbstractQueryStep.queryCount [.localU U hU] = 0 := fun _ _ => rfl
  rw [hloc, hloc]
  omega

/-- Exact matrix semantics of the `simSteps` portion of `oneSlotSteps` in `slotCleanEquiv` layout:
    equals `liftWorkRef (cleanSimUnitary (uBlockMat U_prep) t r_sim m_sim)`! -/
lemma slotSimSteps_evalUnitary {n b_med m_sim m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (t : ℝ) (r_sim : ℕ) (hx : |t / (r_sim : ℝ)| ≤ 1 / 2) (i : Fin b_med)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    reindexMat (slotCleanEquiv (n := n) (b_med := b_med) (m_sim := m_sim) (m' := m') i)
      (AbstractQueryStep.evalUnitary
        (equivSteps (slotWorkEquiv (b_med := b_med) (m_sim := m_sim) (m' := m') i)
          (liftCtrlSteps (fun _ : {j : Fin b_med // j ≠ i} → Grid => true)
            (cleanSimSteps (m_sim := m_sim) w hS W hW t r_sim hx))) U_prep) =
    liftWorkRef (ref := {j : Fin b_med // j ≠ i} → Grid)
      (cleanSimUnitary (uBlockMat w hS W hW U_prep) t r_sim m_sim) := by
  rw [equivSteps_evalUnitary, liftCtrlSteps_evalUnitary, ← cleanSimSteps_evalUnitary (hx := hx)]
  ext ⟨a₁, g₁, rest₁⟩ ⟨a₂, g₂, rest₂⟩
  simp only [reindexMat, liftWorkRef, liftCtrlMatrix, slotCleanEquiv, slotWorkEquiv, simLayoutEquiv,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.coe_fn_symm_mk, Prod.map_apply, Matrix.of_apply, ↓reduceIte]
  have hsplit : ∀ (g : Grid) (rest : {j : Fin b_med // j ≠ i} → Grid),
      (fun j : {j : Fin b_med // j ≠ i} => (splitSlotEquiv i).symm (g, rest) j.1) = rest ∧
      (splitSlotEquiv i).symm (g, rest) i = g := fun g rest => by
    constructor
    · funext j; simp [splitSlotEquiv, j.2]
    · simp [splitSlotEquiv]
  simp only [(hsplit g₁ rest₁).1, (hsplit g₁ rest₁).2, (hsplit g₂ rest₂).1, (hsplit g₂ rest₂).2]

/-- Prefix of `k` sequential slot runs (`0, 1, …, k - 1`) for `k ≤ b_med`. -/
def multiSlotPrefixSteps {n b_med m_sim m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (t : ℝ) (r_sim : ℕ) (hx : |t / (r_sim : ℝ)| ≤ 1 / 2)
    (invQFT : Matrix Grid Grid ℂ) (hInvQFT : invQFT ∈ Matrix.unitaryGroup Grid ℂ) :
    (k : ℕ) → k ≤ b_med → List (AbstractQueryStep (MultiRunWork b_med m_sim m' Grid) n)
  | 0, _ => []
  | k + 1, hk =>
      multiSlotPrefixSteps w hS W hW t r_sim hx invQFT hInvQFT k (Nat.le_of_succ_le hk) ++
      oneSlotSteps (m_sim := m_sim) w hS W hW t r_sim hx invQFT hInvQFT ⟨k, hk⟩

lemma multiSlotPrefixSteps_queryCount {n b_med m_sim m' : ℕ} {Grid : Type}
    [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (t : ℝ) (r_sim : ℕ) (hx : |t / (r_sim : ℝ)| ≤ 1 / 2)
    (invQFT : Matrix Grid Grid ℂ) (hInvQFT : invQFT ∈ Matrix.unitaryGroup Grid ℂ) :
    ∀ (k : ℕ) (hk : k ≤ b_med),
      AbstractQueryStep.queryCount
        (multiSlotPrefixSteps (m_sim := m_sim) w hS W hW t r_sim hx invQFT hInvQFT k hk) =
      k * (6 * r_sim * m_sim)
  | 0, _ => by simp [multiSlotPrefixSteps, AbstractQueryStep.queryCount]
  | k + 1, hk => by
    rw [multiSlotPrefixSteps, AbstractQueryStep.queryCount_append,
      multiSlotPrefixSteps_queryCount w hS W hW t r_sim hx invQFT hInvQFT k (Nat.le_of_succ_le hk),
      oneSlotSteps_queryCount]
    ring

/-- Helper: reindex a `EuclideanSpace ℂ α` vector along `e : α ≃ β` isometrically. -/
private def reindexEuc {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (v : EuclideanSpace ℂ α) : EuclideanSpace ℂ β :=
  WithLp.toLp 2 (fun b => v.ofLp (e.symm b))

private lemma reindexEuc_norm {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (v : EuclideanSpace ℂ α) : ‖reindexEuc e v‖ = ‖v‖ := by
  simp only [EuclideanSpace.norm_eq, reindexEuc]
  congr 1
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

private lemma reindexEuc_sub {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (u v : EuclideanSpace ℂ α) :
    reindexEuc e (u - v) = reindexEuc e u - reindexEuc e v := by
  ext b; rfl

private lemma reindexEuc_mulVec {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : Matrix α α ℂ) (v : EuclideanSpace ℂ α) :
    reindexEuc e (Matrix.toEuclideanCLM (𝕜 := ℂ) M v) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat e M) (reindexEuc e v) := by
  ext b
  change (M *ᵥ v.ofLp) (e.symm b) = (reindexMat e M *ᵥ (reindexEuc e v).ofLp) b
  simp only [Matrix.mulVec, dotProduct, reindexMat, Matrix.of_apply, reindexEuc]
  exact (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm

/-- Helper: a unitary matrix acts isometrically on `EuclideanSpace ℂ α`. -/
private lemma unitary_toEuclideanCLM_norm {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (v : EuclideanSpace ℂ α) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ = ‖v‖ := by
  have hUu : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hinner : ∀ w : EuclideanSpace ℂ α,
        ((‖w‖ ^ 2 : ℝ) : ℂ) = ∑ i : α, star (w.ofLp i) * w.ofLp i := fun w => by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    apply Complex.ofReal_injective
    rw [hinner, hinner]
    change ∑ i : α, star ((U *ᵥ v.ofLp) i) * (U *ᵥ v.ofLp) i = _
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    calc ∑ i : α, ∑ k : α, ∑ j : α, star (v.ofLp j) * star (U i j) * (U i k * v.ofLp k)
        = ∑ j : α, ∑ k : α, (∑ i : α, Uᴴ j i * U i k) * (star (v.ofLp j) * v.ofLp k) := by
          trans (∑ i : α, ∑ j : α, ∑ k : α, (Uᴴ j i * U i k) * (star (v.ofLp j) * v.ofLp k))
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
              simp [Matrix.conjTranspose_apply]; ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
      _ = ∑ j : α, ∑ k : α, (1 : Matrix α α ℂ) j k * (star (v.ofLp j) * v.ofLp k) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [← Matrix.mul_apply, hUu]
      _ = ∑ j : α, star (v.ofLp j) * v.ofLp j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · simp
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) U v), norm_nonneg v]

/-- Tensor product of unit vectors on `Fin b_med → Grid`: slots `< k` carry `φ_out`, slots `≥ k`
    carry `|0_Grid⟩`, and the shared clean ancilla + data carry `|0_anc, 0^n⟩`. -/
private def idealPrefixEuc {n b_med m_sim m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    [Zero Grid] (φ_out : Grid → ℂ) (k : ℕ) :
    EuclideanSpace ℂ (MultiRunWork b_med m_sim m' Grid × QubitVec n) :=
  WithLp.toLp 2 (fun p =>
    if p.1.2 = 0 ∧ p.2 = 0 then
      ∏ j : Fin b_med, if j.val < k then φ_out (p.1.1 j) else (if p.1.1 j = 0 then 1 else 0)
    else 0)

/-- Ideal slot state `φ_out = invQFT * unitaryEvol H t * invQFTᴴ |0_Grid⟩` is a unit vector. -/
private lemma idealSlotVec_norm_sq {Grid : Type} [Fintype Grid] [DecidableEq Grid] [Zero Grid]
    (H : HermitianMat Grid ℂ) (t : ℝ)
    (invQFT : Matrix Grid Grid ℂ) (hInvQFT : invQFT ∈ Matrix.unitaryGroup Grid ℂ) :
    let φ_out : Grid → ℂ :=
      ((invQFT * unitaryEvol H t * invQFTᴴ) *ᵥ (stdBasisKet Grid 0).vec)
    ∑ g : Grid, ‖φ_out g‖ ^ 2 = 1 := by
  intro φ_out
  have hU : invQFT * unitaryEvol H t * invQFTᴴ ∈ Matrix.unitaryGroup Grid ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hInvQFT (unitaryEvol_unitary H t))
      (unitaryGroup_conjTranspose_mem hInvQFT)
  let e₀ : EuclideanSpace ℂ Grid := WithLp.toLp 2 (stdBasisKet Grid 0).vec
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hs : ∑ g : Grid, ‖e₀.ofLp g‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single (0 : Grid)]
      · simp [e₀, stdBasisKet]
      · intro g _ hg; simp [e₀, stdBasisKet, hg]
      · simp
    rw [hs, Real.sqrt_one]
  have hnorm := unitary_toEuclideanCLM_norm hU e₀
  rw [he₀_norm] at hnorm
  have hsq := congrArg (· ^ 2) hnorm
  rw [EuclideanSpace.norm_sq_eq, one_pow] at hsq
  exact hsq

/-- Product-of-slots `L2` norm is `1` whenever each slot factor has `L2` norm `1`. -/
private lemma prod_slot_norm_eq_one {b_med : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (f : Fin b_med → Grid → ℂ) (hf : ∀ j, ∑ g : Grid, ‖f j g‖ ^ 2 = 1) :
    ‖WithLp.toLp 2 (fun x : Fin b_med → Grid => ∏ j : Fin b_med, f j (x j))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ x : Fin b_med → Grid, ‖∏ j : Fin b_med, f j (x j)‖ ^ 2 = 1 := by
    have hnorm_prod : ∀ x : Fin b_med → Grid,
        ‖∏ j : Fin b_med, f j (x j)‖ ^ 2 = ∏ j : Fin b_med, ‖f j (x j)‖ ^ 2 := fun x => by
      rw [norm_prod, Finset.prod_pow]
    simp_rw [hnorm_prod]
    rw [← Fintype.prod_sum (fun j g => ‖f j g‖ ^ 2)]
    exact Finset.prod_eq_one fun j _ => hf j
  rw [hsq, Real.sqrt_one]

/-- **Main Multi-Slot Clean-Reset `L2` Error Theorem:**
    Running `multiSlotPrefixSteps` for `k ≤ b_med` slots produces a pure state within `L2` distance
    `≤ (k : ℝ) * ξ_sim` of `idealPrefixEuc φ_out k`! -/
theorem multiSlotPrefixSteps_vec_err {n b_med m_sim m' : ℕ} {Grid : Type}
    [Fintype Grid] [DecidableEq Grid] [Zero Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (t : ℝ) (r_sim : ℕ) {ξ_sim : ℝ} (hξ0 : 0 < ξ_sim) (hξ1 : ξ_sim < 1)
    (hr1 : 1 ≤ r_sim) (hrt : 2 * |t| ≤ (r_sim : ℝ))
    (hm : 2 * Real.logb 2 (4 * (r_sim : ℝ) / ξ_sim) ≤ (m_sim : ℝ))
    (invQFT : Matrix Grid Grid ℂ) (hInvQFT : invQFT ∈ Matrix.unitaryGroup Grid ℂ)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (H : HermitianMat Grid ℂ)
    (hH : zeroBlock (uBlockMat w hS W hW U_prep) = H.mat) :
    have hx : |t / (r_sim : ℝ)| ≤ 1 / 2 := by
      have hr_pos : (0 : ℝ) < r_sim := Nat.cast_pos.mpr (by omega)
      rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]; linarith
    let φ_out : Grid → ℂ := ((invQFT * unitaryEvol H t * invQFTᴴ) *ᵥ (stdBasisKet Grid 0).vec)
    ∀ (k : ℕ) (hk : k ≤ b_med),
      let U_pref := AbstractQueryStep.evalUnitary
        (multiSlotPrefixSteps (m_sim := m_sim) w hS W hW t r_sim hx invQFT hInvQFT k hk) U_prep
      let v₀ : EuclideanSpace ℂ (MultiRunWork b_med m_sim m' Grid × QubitVec n) :=
        WithLp.toLp 2 (ketTensor (stdBasisKet (MultiRunWork b_med m_sim m' Grid) 0)
          (stdBasisKet (QubitVec n) 0)).vec
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U_pref v₀ - idealPrefixEuc φ_out k‖ ≤ (k : ℝ) * ξ_sim := by
  intro hx φ_out
  have hclean := clean_sim_general_anc_of_ge (uBlockMat w hS W hW U_prep)
    (uBlockMat_unitary w hS W hW hU) H hH t hξ0 hξ1 hr1 hrt hm
  have hφ_norm := idealSlotVec_norm_sq H t invQFT hInvQFT
  intro k
  induction k with
  | zero =>
    intro hk U_pref v₀
    have hEq : Matrix.toEuclideanCLM (𝕜 := ℂ) U_pref v₀ = idealPrefixEuc φ_out 0 := by
      ext ⟨⟨f, anc⟩, q⟩
      change ((1 : Matrix _ _ ℂ) *ᵥ v₀.ofLp) ((f, anc), q) = _
      rw [Matrix.one_mulVec]
      simp only [v₀, ketTensor, stdBasisKet, idealPrefixEuc, Nat.not_lt_zero, ↓reduceIte]
      by_cases haq : anc = 0 ∧ q = 0
      · rcases haq with ⟨rfl, rfl⟩
        by_cases hf : f = 0
        · subst hf; simp
        · have hex : ∃ j : Fin b_med, f j ≠ 0 := by
            by_contra hall; push Not at hall; exact hf (funext hall)
          rcases hex with ⟨j, hj⟩
          have hprod0 : (∏ i : Fin b_med, if f i = 0 then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
          simp [hf, hprod0]
      · by_cases h1 : f = 0 ∧ anc = 0
        · have hq : q ≠ 0 := fun h => haq ⟨h1.2, h⟩
          simp [h1, hq]
        · have hfa : (f, anc) ≠ 0 := fun h0 => h1 ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
          simp [haq, hfa]
    rw [hEq, sub_self, norm_zero, Nat.cast_zero, zero_mul]
  | succ k ih =>
    intro hk U_pref v₀
    have hk_le : k ≤ b_med := Nat.le_of_succ_le hk
    let i : Fin b_med := ⟨k, hk⟩
    let U_prev := AbstractQueryStep.evalUnitary
      (multiSlotPrefixSteps (m_sim := m_sim) w hS W hW t r_sim hx invQFT hInvQFT k hk_le) U_prep
    let U_slot := AbstractQueryStep.evalUnitary
      (oneSlotSteps (m_sim := m_sim) w hS W hW t r_sim hx invQFT hInvQFT i) U_prep
    have hU_pref_eq : U_pref = U_slot * U_prev := by
      change AbstractQueryStep.evalUnitary
          (multiSlotPrefixSteps (m_sim := m_sim) w hS W hW t r_sim hx invQFT hInvQFT k hk_le ++
           oneSlotSteps (m_sim := m_sim) w hS W hW t r_sim hx invQFT hInvQFT i) U_prep =
        U_slot * U_prev
      rw [AbstractQueryStep.evalUnitary_append]
    have hU_slot_u : U_slot ∈ Matrix.unitaryGroup _ ℂ := AbstractQueryStep.evalUnitary_mem _ hU
    -- Decompose `U_slot = applySlotGridU i invQFT * U_sim_i * applySlotGridU i invQFTᴴ`.
    let U_sim_i := AbstractQueryStep.evalUnitary
      (equivSteps (slotWorkEquiv (b_med := b_med) (m_sim := m_sim) (m' := m') i)
        (liftCtrlSteps (fun _ : {j : Fin b_med // j ≠ i} → Grid => true)
          (cleanSimSteps (m_sim := m_sim) w hS W hW t r_sim hx))) U_prep
    have hU_slot_decomp :
        U_slot = applySlotGridU i invQFT * U_sim_i * applySlotGridU i invQFTᴴ := by
      simp only [U_slot, U_sim_i, oneSlotSteps, AbstractQueryStep.evalUnitary,
        AbstractQueryStep.evalUnitary_append, AbstractQueryStep.toUnitary, Matrix.one_mul,
        Matrix.mul_assoc]
    -- One-step ideal error: `‖U_slot (idealPrefixEuc φ_out k) - idealPrefixEuc φ_out (k+1)‖ ≤ ξ_sim`.
    have hstep_ideal :
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U_slot (idealPrefixEuc φ_out k) -
          idealPrefixEuc φ_out (k + 1)‖ ≤ ξ_sim := by
      let e := slotCleanEquiv (n := n) (b_med := b_med) (m_sim := m_sim) (m' := m') (Grid := Grid) i
      -- Move into `e` coordinates (`TaylorAnc × (Grid × ref)`).
      rw [← reindexEuc_norm e, reindexEuc_sub, reindexEuc_mulVec]
      -- Define the `(Grid × ref)` state after applying `invQFTᴴ` on slot `i`:
      let restVec : ({j : Fin b_med // j ≠ i} → Grid) → ℂ := fun rest =>
        ∏ j : {j : Fin b_med // j ≠ i},
          if j.1.val < k then φ_out (rest j) else (if rest j = 0 then 1 else 0)
      let ψ_mid : EuclideanSpace ℂ (Grid × ({j : Fin b_med // j ≠ i} → Grid)) :=
        WithLp.toLp 2 (fun p =>
          (invQFTᴴ *ᵥ (stdBasisKet Grid 0).vec) p.1 * restVec p.2)
      -- Check `‖ψ_mid‖ = 1`:
      have hψ_mid_norm : ‖ψ_mid‖ = 1 := by
        have hinit_norm : ∑ g : Grid, ‖(invQFTᴴ *ᵥ (stdBasisKet Grid 0).vec) g‖ ^ 2 = 1 := by
          -- Direct unitary invariance of `invQFTᴴ` on `|0⟩`!
          let e₀ : EuclideanSpace ℂ Grid := WithLp.toLp 2 (stdBasisKet Grid 0).vec
          have he₀ : ‖e₀‖ = 1 := by
            rw [EuclideanSpace.norm_eq]
            have hs : ∑ g : Grid, ‖e₀.ofLp g‖ ^ 2 = 1 := by
              rw [Finset.sum_eq_single (0 : Grid)]
              · simp [e₀, stdBasisKet]
              · intro g _ hg; simp [e₀, stdBasisKet, hg]
              · simp
            rw [hs, Real.sqrt_one]
          have hn := unitary_toEuclideanCLM_norm (unitaryGroup_conjTranspose_mem hInvQFT) e₀
          rw [he₀] at hn
          have hsq := congrArg (· ^ 2) hn
          rw [EuclideanSpace.norm_sq_eq] at hsq
          simpa [e₀] using hsq
        have hrest_norm : ∑ r : {j : Fin b_med // j ≠ i} → Grid, ‖restVec r‖ ^ 2 = 1 := by
          have hnorm_prod : ∀ r : {j : Fin b_med // j ≠ i} → Grid,
              ‖restVec r‖ ^ 2 = ∏ j : {j : Fin b_med // j ≠ i},
                ‖if j.1.val < k then φ_out (r j) else (if r j = 0 then (1 : ℂ) else 0)‖ ^ 2 :=
            fun r => by simp only [restVec, norm_prod, Finset.prod_pow]
          simp_rw [hnorm_prod]
          rw [show (∑ r : {j : Fin b_med // j ≠ i} → Grid,
              ∏ j : {j : Fin b_med // j ≠ i},
                ‖if j.1.val < k then φ_out (r j) else (if r j = 0 then (1 : ℂ) else 0)‖ ^ 2) =
              ∏ j : {j : Fin b_med // j ≠ i}, ∑ g : Grid,
                ‖if j.1.val < k then φ_out g else (if g = 0 then (1 : ℂ) else 0)‖ ^ 2 from
            (Fintype.prod_sum (fun (j : {j : Fin b_med // j ≠ i}) (g : Grid) =>
              ‖if j.1.val < k then φ_out g else (if g = 0 then (1 : ℂ) else 0)‖ ^ 2)).symm]
          refine Finset.prod_eq_one fun j _ => ?_
          by_cases hjk : j.1.val < k
          · simp only [hjk, ↓reduceIte]; exact hφ_norm
          · simp only [hjk, ↓reduceIte]
            rw [Finset.sum_eq_single (0 : Grid)]
            · simp
            · intro g _ hg; simp [hg]
            · simp
        rw [EuclideanSpace.norm_eq]
        have hsq : ∑ p : Grid × ({j : Fin b_med // j ≠ i} → Grid), ‖ψ_mid.ofLp p‖ ^ 2 = 1 := by
          rw [Fintype.sum_prod_type]
          simp only [ψ_mid, norm_mul, mul_pow, ← Finset.mul_sum, hrest_norm, mul_one, hinit_norm]
        rw [hsq, Real.sqrt_one]
      -- Verify `reindexEuc e (applySlotGridU i invQFTᴴ (idealPrefixEuc φ_out k)) = embedClean ψ_mid`:
      have hinit_eq :
          Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat e (applySlotGridU i invQFTᴴ))
            (reindexEuc e (idealPrefixEuc φ_out k)) = embedClean ψ_mid := by
        ext ⟨a, g, rest⟩
        simp only [e, applySlotGridU, reindexMat_symm]
        change ((Matrix.of fun p q => if p.1 = q.1 ∧ p.2.2 = q.2.2 then invQFTᴴ p.2.1 q.2.1 else 0) *ᵥ
            (reindexEuc e (idealPrefixEuc φ_out k)).ofLp) (a, g, rest) =
          (embedClean ψ_mid).ofLp (a, g, rest)
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, embedClean]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · rw [Fintype.sum_prod_type]
          have hinner : ∀ g' : Grid,
              ∑ r' : {j : Fin b_med // j ≠ i} → Grid,
                (if rest = r' then invQFTᴴ g g' else 0) *
                (reindexEuc e (idealPrefixEuc φ_out k)).ofLp (a, g', r') =
              invQFTᴴ g g' * (reindexEuc e (idealPrefixEuc φ_out k)).ofLp (a, g', rest) := by
            intro g'
            rw [Finset.sum_eq_single rest]
            · simp
            · intro r' _ hr'; simp [Ne.symm hr']
            · simp
          simp_rw [true_and, hinner]
          by_cases ha : a = 0
          · subst ha
            simp only [↓reduceIte, ψ_mid]
            have h0_at : ∀ g' : Grid,
                (reindexEuc e (idealPrefixEuc φ_out k)).ofLp (0, g', rest) =
                  (if g' = 0 then (1 : ℂ) else 0) * restVec rest := by
              intro g'
              simp only [reindexEuc, idealPrefixEuc, e, slotCleanEquiv, Equiv.coe_fn_symm_mk]
              have hzero_cond :
                  (((0 : Fin (m_sim + 2)), (0 : Qubit), (0 : ZMod (2 ^ counterBits m_sim))),
                    ((0 : Qubit), (0 : Fin (m' + 1)))) = (0 : SimAncCore m_sim m') ∧
                  (0 : QubitVec n) = 0 := ⟨rfl, rfl⟩
              simp only [Prod.fst_zero, Prod.snd_zero, hzero_cond, and_self, ↓reduceIte]
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
              have hi_lt : ¬ (i.val < k) := by simp [i]
              have hgi : (splitSlotEquiv i).symm (g', rest) i = g' := by simp [splitSlotEquiv]
              simp only [hi_lt, ↓reduceIte, hgi]
              congr 1
              rw [Finset.prod_subtype (Finset.univ.erase i) (p := fun j => j ≠ i) (fun j => by simp)]
              refine Finset.prod_congr rfl fun j _ => ?_
              have hj : (splitSlotEquiv i).symm (g', rest) j.1 = rest j := by
                simp [splitSlotEquiv, j.2]
              simp only [hj]
            simp_rw [h0_at]
            rw [Finset.sum_eq_single (0 : Grid)]
            · simp only [↓reduceIte, one_mul, Matrix.mulVec, dotProduct]
              rw [Finset.sum_eq_single (0 : Grid)]
              · simp [stdBasisKet]
              · intro g' _ hg'; simp [stdBasisKet, hg']
              · simp
            · intro g' _ hg'; simp [hg']
            · simp
          · simp only [ha, ↓reduceIte]
            refine Finset.sum_eq_zero fun g' _ => ?_
            have hnz : (reindexEuc e (idealPrefixEuc φ_out k)).ofLp (a, g', rest) = 0 := by
              simp only [reindexEuc, idealPrefixEuc, e, slotCleanEquiv, Equiv.coe_fn_symm_mk]
              have hnot0 : ¬ ((((a.1, a.2.1, a.2.2.1), (a.2.2.2.1, a.2.2.2.2.1)) =
                  (0 : SimAncCore m_sim m')) ∧ a.2.2.2.2.2 = 0) := by
                intro h
                apply ha
                rcases a with ⟨k', z', ⟨c', ⟨b', r', q'⟩⟩⟩
                rcases h with ⟨h1, h2⟩
                have hk' : k' = 0 := congrArg (fun x => x.1.1) h1
                have hz' : z' = 0 := congrArg (fun x => x.1.2.1) h1
                have hc' : c' = 0 := congrArg (fun x => x.1.2.2) h1
                have hb' : b' = 0 := congrArg (fun x => x.2.1) h1
                have hr' : r' = 0 := congrArg (fun x => x.2.2) h1
                subst hk'; subst hz'; subst hc'; subst hb'; subst hr'; subst h2; rfl
              split_ifs with h
              · exfalso; exact hnot0 h
              · rfl
            rw [hnz, mul_zero]
        · intro a' _ ha'
          refine Finset.sum_eq_zero fun y _ => ?_
          simp [Ne.symm ha']
        · simp
      -- Verify `invQFT_i (embedClean (liftRef (unitaryEvol H t) ψ_mid)) = reindexEuc e (idealPrefixEuc φ_out (k+1))`:
      let QFT_e : Matrix
          (TaylorAnc m_sim (Qubit × Fin (m' + 1) × QubitVec n) × (Grid × ({j : Fin b_med // j ≠ i} → Grid)))
          (TaylorAnc m_sim (Qubit × Fin (m' + 1) × QubitVec n) × (Grid × ({j : Fin b_med // j ≠ i} → Grid))) ℂ :=
        Matrix.of fun p q => if p.1 = q.1 ∧ p.2.2 = q.2.2 then invQFT p.2.1 q.2.1 else 0
      have hQFT_e_eq : reindexMat e (applySlotGridU i invQFT) = QFT_e := by
        ext p q
        simp only [e, applySlotGridU, reindexMat_symm, QFT_e, Matrix.of_apply]
      have hQFT_e_u : QFT_e ∈ Matrix.unitaryGroup _ ℂ := by
        rw [← hQFT_e_eq]; exact reindexMat_unitary e (applySlotGridU_unitary i hInvQFT)
      have hfinal_eq :
          Matrix.toEuclideanCLM (𝕜 := ℂ) QFT_e
            (embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (unitaryEvol H t)) ψ_mid)) =
          reindexEuc e (idealPrefixEuc φ_out (k + 1)) := by
        ext ⟨a, g, rest⟩
        change (QFT_e *ᵥ (embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (unitaryEvol H t)) ψ_mid)).ofLp)
            (a, g, rest) = _
        simp only [Matrix.mulVec, dotProduct, QFT_e, Matrix.of_apply]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · rw [Fintype.sum_prod_type]
          have hinner : ∀ g' : Grid,
              ∑ r' : {j : Fin b_med // j ≠ i} → Grid,
                (if rest = r' then invQFT g g' else 0) *
                (embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (unitaryEvol H t)) ψ_mid)).ofLp
                  (a, g', r') =
              invQFT g g' *
                (embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (unitaryEvol H t)) ψ_mid)).ofLp
                  (a, g', rest) := by
            intro g'
            rw [Finset.sum_eq_single rest]
            · simp
            · intro r' _ hr'; simp [Ne.symm hr']
            · simp
          simp_rw [true_and, hinner]
          by_cases ha : a = 0
          · subst ha
            have hmid_val : ∀ g' : Grid,
                (embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (unitaryEvol H t)) ψ_mid)).ofLp
                  ((0 : TaylorAnc m_sim (Qubit × Fin (m' + 1) × QubitVec n)), g', rest) =
                (unitaryEvol H t *ᵥ (invQFTᴴ *ᵥ (stdBasisKet Grid 0).vec)) g' * restVec rest := by
              intro g'
              simp only [embedClean, ↓reduceIte]
              change (liftRef (unitaryEvol H t) *ᵥ ψ_mid.ofLp) (g', rest) = _
              simp only [Matrix.mulVec, dotProduct, liftRef, Matrix.of_apply, Fintype.sum_prod_type]
              have hr' : ∀ g'' : Grid,
                  ∑ r'' : {j : Fin b_med // j ≠ i} → Grid,
                    (if rest = r'' then unitaryEvol H t g' g'' else 0) * ψ_mid.ofLp (g'', r'') =
                  unitaryEvol H t g' g'' * (invQFTᴴ *ᵥ (stdBasisKet Grid 0).vec) g'' * restVec rest := by
                intro g''
                rw [Finset.sum_eq_single rest]
                · simp only [↓reduceIte, ψ_mid]; ring
                · intro r'' _ hr''; simp [Ne.symm hr'']
                · simp
              simp_rw [hr', ← Finset.sum_mul]
              rfl
            simp_rw [hmid_val, ← mul_assoc]
            rw [← Finset.sum_mul]
            have hφ_g : (∑ g' : Grid, invQFT g g' *
                (unitaryEvol H t *ᵥ (invQFTᴴ *ᵥ (stdBasisKet Grid 0).vec)) g') = φ_out g := by
              change (invQFT *ᵥ (unitaryEvol H t *ᵥ (invQFTᴴ *ᵥ (stdBasisKet Grid 0).vec))) g = _
              simp only [φ_out, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            rw [hφ_g]
            simp only [reindexEuc, idealPrefixEuc, e, slotCleanEquiv, Equiv.coe_fn_symm_mk]
            have hzero_cond :
                (((0 : Fin (m_sim + 2)), (0 : Qubit), (0 : ZMod (2 ^ counterBits m_sim))),
                  ((0 : Qubit), (0 : Fin (m' + 1)))) = (0 : SimAncCore m_sim m') ∧
                (0 : QubitVec n) = 0 := ⟨rfl, rfl⟩
            simp only [Prod.fst_zero, Prod.snd_zero, hzero_cond, and_self, ↓reduceIte]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            have hi_lt : i.val < k + 1 := by simp [i]
            have hgi : (splitSlotEquiv i).symm (g, rest) i = g := by simp [splitSlotEquiv]
            simp only [hi_lt, ↓reduceIte, hgi]
            congr 1
            rw [Finset.prod_subtype (Finset.univ.erase i) (p := fun j => j ≠ i) (fun j => by simp)]
            refine Finset.prod_congr rfl fun j _ => ?_
            have hjk_iff : j.1.val < k + 1 ↔ j.1.val < k := by
              have hne : j.1.val ≠ k := fun h => j.2 (Fin.ext h)
              omega
            have hj : (splitSlotEquiv i).symm (g, rest) j.1 = rest j := by
              simp [splitSlotEquiv, j.2]
            simp only [hj, hjk_iff]
          · have hL : ∑ g' : Grid, invQFT g g' *
                (embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (unitaryEvol H t)) ψ_mid)).ofLp
                  (a, g', rest) = 0 := by
              refine Finset.sum_eq_zero fun g' _ => by simp [embedClean, ha]
            rw [hL]
            symm
            simp only [reindexEuc, idealPrefixEuc, e, slotCleanEquiv, Equiv.coe_fn_symm_mk]
            have hnot0 : ¬ ((((a.1, a.2.1, a.2.2.1), (a.2.2.2.1, a.2.2.2.2.1)) =
                (0 : SimAncCore m_sim m')) ∧ a.2.2.2.2.2 = 0) := by
              intro h
              apply ha
              rcases a with ⟨k', z', ⟨c', ⟨b', r', q'⟩⟩⟩
              rcases h with ⟨h1, h2⟩
              have hk' : k' = 0 := congrArg (fun x => x.1.1) h1
              have hz' : z' = 0 := congrArg (fun x => x.1.2.1) h1
              have hc' : c' = 0 := congrArg (fun x => x.1.2.2) h1
              have hb' : b' = 0 := congrArg (fun x => x.2.1) h1
              have hr' : r' = 0 := congrArg (fun x => x.2.2) h1
              subst hk'; subst hz'; subst hc'; subst hb'; subst hr'; subst h2; rfl
            split_ifs with h
            · exfalso; exact hnot0 h
            · rfl
        · intro a' _ ha'
          refine Finset.sum_eq_zero fun y _ => ?_
          simp [Ne.symm ha']
        · simp
      -- Combine using `hU_slot_decomp`, `slotSimSteps_evalUnitary`, `hQFT_e_u`, and `hclean.2`!
      have hsim_e : reindexMat e U_sim_i =
          liftWorkRef (ref := {j : Fin b_med // j ≠ i} → Grid)
            (cleanSimUnitary (uBlockMat w hS W hW U_prep) t r_sim m_sim) :=
        slotSimSteps_evalUnitary (m_sim := m_sim) w hS W hW t r_sim hx i U_prep
      have hclm_mul : ∀ {α : Type} [Fintype α] [DecidableEq α] (A B : Matrix α α ℂ)
          (v : EuclideanSpace ℂ α),
          Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B) v =
            Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) := by
        intro α _ _ A B v; ext z
        exact (congrFun (Matrix.mulVec_mulVec v.ofLp A B) z).symm
      rw [hU_slot_decomp, reindexMat_mul, reindexMat_mul, hQFT_e_eq, hsim_e, ← hfinal_eq,
        hclm_mul, hclm_mul, hinit_eq, ← map_sub, unitary_toEuclideanCLM_norm hQFT_e_u]
      exact hclean.2 ψ_mid hψ_mid_norm
    -- Telescoping triangle inequality!
    rw [hU_pref_eq]
    have hcomp : Matrix.toEuclideanCLM (𝕜 := ℂ) (U_slot * U_prev) v₀ =
        Matrix.toEuclideanCLM (𝕜 := ℂ) U_slot (Matrix.toEuclideanCLM (𝕜 := ℂ) U_prev v₀) := by
      ext z; exact (congrFun (Matrix.mulVec_mulVec v₀.ofLp U_slot U_prev) z).symm
    rw [hcomp]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (Matrix.toEuclideanCLM (𝕜 := ℂ) U_slot (Matrix.toEuclideanCLM (𝕜 := ℂ) U_prev v₀))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) U_slot (idealPrefixEuc φ_out k))
      (idealPrefixEuc φ_out (k + 1))
    rw [← map_sub, unitary_toEuclideanCLM_norm hU_slot_u] at htri
    have hih := ih hk_le
    push_cast
    linarith only [htri, hih, hstep_ideal]

/-- Elementary Born-rule event probability perturbation bound for pure states in `EuclideanSpace`:
    `|∑_{z : P z} ‖u z‖^2 - ∑_{z : P z} ‖v z‖^2| ≤ ‖u - v‖` whenever `‖u‖ = 1` and `‖v‖ = 1`. -/
lemma pure_event_prob_sub_le_norm {α : Type} [Fintype α] [DecidableEq α]
    (u v : EuclideanSpace ℂ α) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (P : α → Prop) [DecidablePred P] :
    |(∑ z : α, if P z then ‖u.ofLp z‖ ^ 2 else 0) -
      (∑ z : α, if P z then ‖v.ofLp z‖ ^ 2 else 0)| ≤ ‖u - v‖ := by
  -- Use `|∑_{P} (a - b)| ≤ (1/2) * ∑_all |a - b|` (since `∑_all a = ∑_all b = 1`).
  have hsum_u : ∑ z : α, ‖u.ofLp z‖ ^ 2 = 1 := by
    have := congrArg (· ^ 2) hu; rwa [EuclideanSpace.norm_sq_eq, one_pow] at this
  have hsum_v : ∑ z : α, ‖v.ofLp z‖ ^ 2 = 1 := by
    have := congrArg (· ^ 2) hv; rwa [EuclideanSpace.norm_sq_eq, one_pow] at this
  have hhalf :
      |(∑ z : α, if P z then ‖u.ofLp z‖ ^ 2 else 0) -
        (∑ z : α, if P z then ‖v.ofLp z‖ ^ 2 else 0)| ≤
      (1 / 2 : ℝ) * ∑ z : α, |‖u.ofLp z‖ ^ 2 - ‖v.ofLp z‖ ^ 2| := by
    have hcomp :
        (∑ z : α, if P z then ‖u.ofLp z‖ ^ 2 else 0) -
          (∑ z : α, if P z then ‖v.ofLp z‖ ^ 2 else 0) =
        -((∑ z : α, if ¬ P z then ‖u.ofLp z‖ ^ 2 else 0) -
          (∑ z : α, if ¬ P z then ‖v.ofLp z‖ ^ 2 else 0)) := by
      have h1 : ∀ f : α → ℝ,
          (∑ z : α, if P z then f z else 0) + (∑ z : α, if ¬ P z then f z else 0) = ∑ z, f z := by
        intro f; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => by by_cases h : P z <;> simp [h]
      have hu1 := h1 (fun z => ‖u.ofLp z‖ ^ 2)
      have hv1 := h1 (fun z => ‖v.ofLp z‖ ^ 2)
      linarith
    have hb1 : |(∑ z : α, if P z then ‖u.ofLp z‖ ^ 2 else 0) -
        (∑ z : α, if P z then ‖v.ofLp z‖ ^ 2 else 0)| ≤
        ∑ z : α, if P z then |‖u.ofLp z‖ ^ 2 - ‖v.ofLp z‖ ^ 2| else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      by_cases h : P z <;> simp [h]
    have hb2 : |(∑ z : α, if P z then ‖u.ofLp z‖ ^ 2 else 0) -
        (∑ z : α, if P z then ‖v.ofLp z‖ ^ 2 else 0)| ≤
        ∑ z : α, if ¬ P z then |‖u.ofLp z‖ ^ 2 - ‖v.ofLp z‖ ^ 2| else 0 := by
      rw [hcomp, abs_neg, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      by_cases h : P z <;> simp [h]
    have hadd : (∑ z : α, if P z then |‖u.ofLp z‖ ^ 2 - ‖v.ofLp z‖ ^ 2| else 0) +
        (∑ z : α, if ¬ P z then |‖u.ofLp z‖ ^ 2 - ‖v.ofLp z‖ ^ 2| else 0) =
        ∑ z : α, |‖u.ofLp z‖ ^ 2 - ‖v.ofLp z‖ ^ 2| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => by by_cases h : P z <;> simp [h]
    linarith
  refine hhalf.trans ?_
  -- Cauchy-Schwarz: `∑ |‖u z‖² - ‖v z‖²| ≤ ‖u - v‖ * √(∑ (‖u z‖ + ‖v z‖)²) ≤ 2 ‖u - v‖`.
  have hpoint : ∀ z : α, |‖u.ofLp z‖ ^ 2 - ‖v.ofLp z‖ ^ 2| ≤
      ‖u.ofLp z - v.ofLp z‖ * (‖u.ofLp z‖ + ‖v.ofLp z‖) := fun z => by
    have hfac : ‖u.ofLp z‖ ^ 2 - ‖v.ofLp z‖ ^ 2 = (‖u.ofLp z‖ - ‖v.ofLp z‖) * (‖u.ofLp z‖ + ‖v.ofLp z‖) := by ring
    have hadd_nn : 0 ≤ ‖u.ofLp z‖ + ‖v.ofLp z‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [hfac, abs_mul, abs_of_nonneg hadd_nn]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) hadd_nn
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun z : α => ‖u.ofLp z - v.ofLp z‖) (fun z : α => ‖u.ofLp z‖ + ‖v.ofLp z‖)
  have hsum_diff : ∑ z : α, ‖u.ofLp z - v.ofLp z‖ ^ 2 = ‖u - v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  have hsum_add : ∑ z : α, (‖u.ofLp z‖ + ‖v.ofLp z‖) ^ 2 ≤ 4 := by
    calc ∑ z : α, (‖u.ofLp z‖ + ‖v.ofLp z‖) ^ 2
        ≤ ∑ z : α, (2 * ‖u.ofLp z‖ ^ 2 + 2 * ‖v.ofLp z‖ ^ 2) :=
          Finset.sum_le_sum fun z _ => by nlinarith [sq_nonneg (‖u.ofLp z‖ - ‖v.ofLp z‖)]
      _ = 2 * (∑ z : α, ‖u.ofLp z‖ ^ 2) + 2 * (∑ z : α, ‖v.ofLp z‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 4 := by rw [hsum_u, hsum_v]; norm_num
  have hsq_le : (∑ z : α, |‖u.ofLp z‖ ^ 2 - ‖v.ofLp z‖ ^ 2|) ^ 2 ≤ (2 * ‖u - v‖) ^ 2 := by
    have h1 : ∑ z : α, |‖u.ofLp z‖ ^ 2 - ‖v.ofLp z‖ ^ 2| ≤
        ∑ z : α, ‖u.ofLp z - v.ofLp z‖ * (‖u.ofLp z‖ + ‖v.ofLp z‖) :=
      Finset.sum_le_sum fun z _ => hpoint z
    have hnn1 : 0 ≤ ∑ z : α, |‖u.ofLp z‖ ^ 2 - ‖v.ofLp z‖ ^ 2| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : (∑ z : α, |‖u.ofLp z‖ ^ 2 - ‖v.ofLp z‖ ^ 2|) ^ 2 ≤
        (∑ z : α, ‖u.ofLp z - v.ofLp z‖ * (‖u.ofLp z‖ + ‖v.ofLp z‖)) ^ 2 :=
      pow_le_pow_left₀ hnn1 h1 2
    calc (∑ z : α, |‖u.ofLp z‖ ^ 2 - ‖v.ofLp z‖ ^ 2|) ^ 2
        ≤ (∑ z : α, ‖u.ofLp z - v.ofLp z‖ ^ 2) * (∑ z : α, (‖u.ofLp z‖ + ‖v.ofLp z‖) ^ 2) :=
          h2.trans hcs
      _ ≤ ‖u - v‖ ^ 2 * 4 := by
          rw [hsum_diff]; exact mul_le_mul_of_nonneg_left hsum_add (sq_nonneg _)
      _ = (2 * ‖u - v‖) ^ 2 := by ring
  nlinarith [norm_nonneg (u - v), Finset.sum_nonneg (s := Finset.univ)
    (fun z _ => abs_nonneg (‖u.ofLp z‖ ^ 2 - ‖v.ofLp z‖ ^ 2))]

/-- Under `idealPrefixEuc φ_out b_med`, the Born-rule probability of any event depending only on
    `grids : Fin b_med → Grid` equals its probability under the i.i.d. product distribution
    `probProdPi (fun _ => singleDist)`. -/
private lemma idealPrefixEuc_prob_eq_prodPi {n b_med m_sim m' : ℕ} {Grid : Type}
    [Fintype Grid] [DecidableEq Grid] [Zero Grid]
    (φ_out : Ket Grid) (E : (Fin b_med → Grid) → Prop) [DecidablePred E] :
    (∑ p : MultiRunWork b_med m_sim m' Grid × QubitVec n,
      if E p.1.1 then ‖(idealPrefixEuc (n := n) (b_med := b_med) (m_sim := m_sim) (m' := m')
        φ_out.vec b_med).ofLp p‖ ^ 2 else 0) =
    probEvent (probProdPi (fun _ : Fin b_med =>
      (stdBasisPOVM Grid).measure (MState.pure φ_out))) E := by
  rw [probEvent, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single (0 : SimAncCore m_sim m')]
  · rw [Finset.sum_eq_single (0 : QubitVec n)]
    · by_cases hE : E f
      · simp only [hE, ↓reduceIte, idealPrefixEuc, and_self, probProdPi]
        have hlt : ∀ j : Fin b_med, j.val < b_med := fun j => j.isLt
        simp only [hlt, ↓reduceIte]
        have hprod : ‖∏ j : Fin b_med, φ_out.vec (f j)‖ ^ 2 =
            ∏ j : Fin b_med, ‖φ_out.vec (f j)‖ ^ 2 := by
          rw [norm_prod, Finset.prod_pow]
        rw [hprod]
        change _ = (∏ j : Fin b_med, ((stdBasisPOVM Grid).measure (MState.pure φ_out) (f j) : ℝ))
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [stdBasisPOVM_measure_pure]
      · simp [hE]
    · intro q _ hq; simp [idealPrefixEuc, hq]
    · simp
  · intro anc _ hanc
    refine Finset.sum_eq_zero fun q _ => ?_; simp [idealPrefixEuc, hanc]
  · simp

private lemma probEvent_const_true {α : Type} [Fintype α] (p : ProbDistribution α) :
    probEvent p (fun _ => True) = 1 := by
  simp only [probEvent, Finset.filter_true]
  exact p.2

/-- **End-to-End Median-Boosted Query Program Theorem:**
    Given ANY single-run GAW phase-estimation parameters (`N'`, `m'`, `w`, `W`, `invQFT`, `t`, `R`)
    whose ideal single-run Born-rule measurement estimates each coordinate `j : Fin M` within `ε`
    with failure probability `≤ 1 / 8`, produces ONE state-independent `StatePrepQueryProgram`
    with exact operational query count `b_med * (6 * r_sim * m_sim)` (`b_med = 2 * (Nat.clog 2 M + 1) + 1`)
    achieving simultaneous `≤ ε` error on ALL `M` coordinates with probability `≥ 7 / 8 ≥ 2 / 3`
    for EVERY unknown `U_prep`! -/
theorem build_median_query_program {n M N' m' : ℕ} (_hM : 1 ≤ M)
    (G : Fin M → HermitianMat (QubitVec n) ℂ)
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → (Fin M → Fin (N' + 1)) → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r x, W r x ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (t_sim : ℝ) (r_sim m_sim : ℕ)
    (invQFT : Matrix (Fin M → Fin (N' + 1)) (Fin M → Fin (N' + 1)) ℂ)
    (hInvQFT : invQFT ∈ Matrix.unitaryGroup (Fin M → Fin (N' + 1)) ℂ)
    (decodeCoord : Fin (N' + 1) → ℝ)
    {ε : ℝ}
    (hr1 : 1 ≤ r_sim) (hrt : 2 * |t_sim| ≤ (r_sim : ℝ))
    (hm : 2 * Real.logb 2 (4 * (r_sim : ℝ) / (1 / (16 * ((2 * (Nat.clog 2 M + 1) + 1 : ℕ) : ℝ)))) ≤
      (m_sim : ℝ))
    (hsingle : ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
      (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
      let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
      let H_diag : HermitianMat (Fin M → Fin (N' + 1)) ℂ :=
        ⟨Matrix.diagonal (fun x =>
          (((∑ r : Fin (m' + 1), w r * Complex.im (vecInner ψ.vec (W r x *ᵥ ψ.vec))) /
            (∑ r : Fin (m' + 1), |w r|) : ℝ) : ℂ)),
         by change (Matrix.diagonal _)ᴴ = Matrix.diagonal _
            rw [Matrix.diagonal_conjTranspose]; congr 1; funext x; simp⟩
      let φ_out : Ket (Fin M → Fin (N' + 1)) :=
        unitaryMulKet (invQFT * unitaryEvol H_diag t_sim * invQFTᴴ)
          (Submonoid.mul_mem _ (Submonoid.mul_mem _ hInvQFT (unitaryEvol_unitary H_diag t_sim))
            (unitaryGroup_conjTranspose_mem hInvQFT))
          (stdBasisKet (Fin M → Fin (N' + 1)) 0)
      ∀ j : Fin M,
        probEvent ((stdBasisPOVM (Fin M → Fin (N' + 1))).measure (MState.pure φ_out))
          (fun x => ε < |decodeCoord (x j) - (MState.pure ψ).exp_val (G j)|) ≤ 1 / 8) :
    let k_med := Nat.clog 2 M + 1
    let b_med := 2 * k_med + 1
    ∃ prog : StatePrepQueryProgram n (Fin M → ℝ),
      prog.queryCount = b_med * (6 * r_sim * m_sim) ∧
      ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
        (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_prep hU) (fun z =>
          ∀ j : Fin M, |prog.decode z j - (MState.pure ψ).exp_val (G j)| ≤ ε) := by
  classical
  intro k_med b_med
  let Grid := Fin M → Fin (N' + 1)
  have hx : |t_sim / (r_sim : ℝ)| ≤ 1 / 2 := by
    have hr_pos : (0 : ℝ) < r_sim := Nat.cast_pos.mpr (by omega)
    rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]; linarith
  let steps := multiSlotPrefixSteps (b_med := b_med) (m_sim := m_sim) w hS W hW
    t_sim r_sim hx invQFT hInvQFT b_med le_rfl
  let decodeW : MultiRunWork b_med m_sim m' Grid × QubitVec n → (Fin M → ℝ) :=
    fun p j => realMedian (fun i : Fin b_med => decodeCoord (p.1.1 i j))
  let prog := compileAbstractProg steps decodeW (fun _ => 0)
  refine ⟨prog, ?_, ?_⟩
  · rw [compileAbstractProg_queryCount, multiSlotPrefixSteps_queryCount]
  · intro U_prep hU ψ
    let H_diag : HermitianMat Grid ℂ :=
      ⟨Matrix.diagonal (fun x =>
        (((∑ r : Fin (m' + 1), w r * Complex.im (vecInner ψ.vec (W r x *ᵥ ψ.vec))) /
          (∑ r : Fin (m' + 1), |w r|) : ℝ) : ℂ)),
       by change (Matrix.diagonal _)ᴴ = Matrix.diagonal _
          rw [Matrix.diagonal_conjTranspose]; congr 1; funext x; simp⟩
    have hH_block : zeroBlock (uBlockMat w hS W hW U_prep) = H_diag.mat :=
      uBlockMat_zeroBlock w hS W hW U_prep hU
    let φ_out : Ket Grid :=
      unitaryMulKet (invQFT * unitaryEvol H_diag t_sim * invQFTᴴ)
        (Submonoid.mul_mem _ (Submonoid.mul_mem _ hInvQFT (unitaryEvol_unitary H_diag t_sim))
          (unitaryGroup_conjTranspose_mem hInvQFT))
        (stdBasisKet Grid 0)
    -- Event `GoodOut est := ∀ j, |est j - ⟨G j⟩_ψ| ≤ ε`, `BadOut := ¬ GoodOut`.
    let gVal : Fin M → ℝ := fun j => (MState.pure ψ).exp_val (G j)
    let GoodGrid : (Fin b_med → Grid) → Prop :=
      fun f => ∀ j : Fin M, |realMedian (fun i : Fin b_med => decodeCoord (f i j)) - gVal j| ≤ ε
    let BadGrid : (Fin b_med → Grid) → Prop :=
      fun f => ∃ j : Fin M, ε < |realMedian (fun i : Fin b_med => decodeCoord (f i j)) - gVal j|
    -- Step 1: Translate `prog.runLaw` event probability to `steps` on `MultiRunWork × QubitVec n`.
    have hcomp_prob := compileAbstractProg_probEvent steps decodeW (fun _ => 0) U_prep hU
      (fun est => ∀ j : Fin M, |est j - gVal j| ≤ ε)
    -- Step 2: Compare actual `ψW` against `idealPrefixEuc φ_out.vec b_med` via `multiSlotPrefixSteps_vec_err`.
    let ξ_sim : ℝ := 1 / (16 * (b_med : ℝ))
    have hb_ge3 : (3 : ℝ) ≤ (b_med : ℝ) := by
      have : 3 ≤ b_med := by dsimp only [b_med, k_med]; omega
      exact_mod_cast this
    have hξ0 : 0 < ξ_sim := by dsimp only [ξ_sim]; positivity
    have hξ1 : ξ_sim < 1 := by
      dsimp only [ξ_sim]; rw [div_lt_one (by positivity)]; linarith
    have herr := multiSlotPrefixSteps_vec_err (b_med := b_med) (m_sim := m_sim) w hS W hW
      t_sim r_sim hξ0 hξ1 hr1 hrt hm invQFT hInvQFT U_prep hU H_diag hH_block b_med le_rfl
    have hbξ : (b_med : ℝ) * ξ_sim = 1 / 16 := by
      dsimp only [ξ_sim]; field_simp [show (b_med : ℝ) ≠ 0 by linarith]
    let U_all := AbstractQueryStep.evalUnitary steps U_prep
    let v₀ : EuclideanSpace ℂ (MultiRunWork b_med m_sim m' Grid × QubitVec n) :=
      WithLp.toLp 2 (ketTensor (stdBasisKet (MultiRunWork b_med m_sim m' Grid) 0)
        (stdBasisKet (QubitVec n) 0)).vec
    let u_act := Matrix.toEuclideanCLM (𝕜 := ℂ) U_all v₀
    let v_id := idealPrefixEuc (n := n) (b_med := b_med) (m_sim := m_sim) (m' := m') φ_out.vec b_med
    have hu_norm : ‖u_act‖ = 1 := by
      rw [unitary_toEuclideanCLM_norm (AbstractQueryStep.evalUnitary_mem steps hU)]
      rw [EuclideanSpace.norm_eq]
      have hs : ∑ p : MultiRunWork b_med m_sim m' Grid × QubitVec n, ‖v₀.ofLp p‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single ((0, 0) : MultiRunWork b_med m_sim m' Grid × QubitVec n)]
        · simp [v₀, ketTensor, stdBasisKet]
        · intro p _ hp
          rcases p with ⟨w', q'⟩
          have hne : w' ≠ 0 ∨ q' ≠ 0 := by
            by_contra hall; push Not at hall; exact hp (Prod.ext hall.1 hall.2)
          rcases hne with hw' | hq'
          · simp [v₀, ketTensor, stdBasisKet, hw']
          · simp [v₀, ketTensor, stdBasisKet, hq']
        · simp
      rw [hs, Real.sqrt_one]
    have hv_norm : ‖v_id‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hprob1 := idealPrefixEuc_prob_eq_prodPi (n := n) (b_med := b_med) (m_sim := m_sim)
        (m' := m') φ_out (fun _ => True)
      simp only [↓reduceIte, probEvent_const_true] at hprob1
      rw [hprob1, Real.sqrt_one]
    have htv := pure_event_prob_sub_le_norm u_act v_id hu_norm hv_norm (fun p => GoodGrid p.1.1)
    have hact_eq :
        probEvent (prog.runLaw U_prep hU) (fun z => ∀ j : Fin M, |prog.decode z j - gVal j| ≤ ε) =
        ∑ p : MultiRunWork b_med m_sim m' Grid × QubitVec n,
          if GoodGrid p.1.1 then ‖u_act.ofLp p‖ ^ 2 else 0 := by
      rw [hcomp_prob, probEvent, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [stdBasisPOVM_measure_pure, GoodGrid, decodeW]
      rfl
    have hid_eq := idealPrefixEuc_prob_eq_prodPi (n := n) (b_med := b_med) (m_sim := m_sim)
      (m' := m') φ_out GoodGrid
    -- Step 3: Bound `BadGrid` probability under `probProdPi` via `lem_median_amp` + union bound!
    let singleDist := (stdBasisPOVM Grid).measure (MState.pure φ_out)
    let prodDist := probProdPi (fun _ : Fin b_med => singleDist)
    have hbad_coord : ∀ j : Fin M,
        probEvent prodDist
          (fun f => ε < |realMedian (fun i : Fin b_med => decodeCoord (f i j)) - gVal j|) ≤
        (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k_med := by
      intro j
      have hfail_j : ∀ _i : Fin b_med,
          probEvent singleDist (fun x => ε < |decodeCoord (x j) - gVal j|) ≤ 1 / 8 :=
        fun _ => hsingle U_prep hU j
      have hamp := lem_median_amp k_med (fun _ : Fin b_med => singleDist)
        (fun _ x => ε < |decodeCoord (x j) - gVal j|) (by norm_num : (0 : ℝ) ≤ 1 / 8) hfail_j
      have hmono :
          probEvent prodDist
            (fun f => ε < |realMedian (fun i : Fin b_med => decodeCoord (f i j)) - gVal j|) ≤
          probEvent prodDist
            (fun f => k_med + 1 ≤
              (Finset.univ.filter (fun i : Fin b_med => ε < |decodeCoord (f i j) - gVal j|)).card) := by
        apply probEvent_mono
        intro f hf
        by_contra hlt
        push Not at hlt
        have hcomp_card :
            (Finset.univ.filter (fun i : Fin b_med => ε < |decodeCoord (f i j) - gVal j|)).card +
            (Finset.univ.filter (fun i : Fin b_med => ¬ (ε < |decodeCoord (f i j) - gVal j|))).card =
            2 * k_med + 1 := by
          simp only [Finset.card_filter, ← Finset.sum_add_distrib]
          have h1 : ∀ i : Fin b_med,
              (if ε < |decodeCoord (f i j) - gVal j| then 1 else 0) +
              (if ¬ (ε < |decodeCoord (f i j) - gVal j|) then 1 else 0) = 1 := by
            intro i; by_cases h : ε < |decodeCoord (f i j) - gVal j| <;> simp [h]
          simp_rw [h1]; simp [b_med]
        have hgood_ge : k_med + 1 ≤
            (Finset.univ.filter (fun i : Fin b_med => ¬ (ε < |decodeCoord (f i j) - gVal j|))).card := by
          omega
        have hsub : Finset.univ.filter (fun i : Fin b_med => ¬ (ε < |decodeCoord (f i j) - gVal j|)) ⊆
            Finset.univ.filter (fun i : Fin b_med =>
              gVal j - ε ≤ decodeCoord (f i j) ∧ decodeCoord (f i j) ≤ gVal j + ε) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi ⊢
          have habs := abs_le.mp hi
          exact ⟨by linarith, by linarith⟩
        have hmed := median_mem_Icc_of_strict_majority
          (fun i : Fin b_med => decodeCoord (f i j)) (hgood_ge.trans (Finset.card_le_card hsub))
        have habs_med : |realMedian (fun i : Fin b_med => decodeCoord (f i j)) - gVal j| ≤ ε :=
          abs_le.mpr ⟨by linarith [hmed.1], by linarith [hmed.2]⟩
        linarith
      refine hmono.trans (hamp.trans ?_)
      have halg : (2 : ℝ) ^ (2 * k_med) * (1 / 8 : ℝ) ^ (k_med + 1) =
          (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k_med := by
        rw [pow_succ, pow_mul]
        have h4 : ((2 : ℝ) ^ 2) ^ k_med * (1 / 8 : ℝ) ^ k_med = (1 / 2 : ℝ) ^ k_med := by
          rw [← mul_pow]; norm_num
        calc ((2 : ℝ) ^ 2) ^ k_med * ((1 / 8 : ℝ) ^ k_med * (1 / 8 : ℝ))
            = (1 / 8 : ℝ) * (((2 : ℝ) ^ 2) ^ k_med * (1 / 8 : ℝ) ^ k_med) := by ring
          _ = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k_med := by rw [h4]
      exact halg.le
    have hbad_all : probEvent prodDist BadGrid ≤ 1 / 16 := by
      have hunion := probEvent_biUnion_le prodDist (Finset.univ : Finset (Fin M))
        (fun j f => ε < |realMedian (fun i : Fin b_med => decodeCoord (f i j)) - gVal j|)
      have hbad_eq : probEvent prodDist BadGrid =
          probEvent prodDist (fun f => ∃ j ∈ (Finset.univ : Finset (Fin M)),
            ε < |realMedian (fun i : Fin b_med => decodeCoord (f i j)) - gVal j|) := by
        simp [BadGrid]
      rw [hbad_eq]
      refine hunion.trans ((Finset.sum_le_sum fun j _ => hbad_coord j).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpow_ge : 2 * M ≤ 2 ^ k_med := by
        dsimp only [k_med]
        rw [pow_succ']
        exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by norm_num : 1 < 2) M)
      have hpow_geR : 2 * (M : ℝ) ≤ (2 : ℝ) ^ k_med := by exact_mod_cast hpow_ge
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k_med := by positivity
      have hinv : (1 / 2 : ℝ) ^ k_med = ((2 : ℝ) ^ k_med)⁻¹ := by
        rw [one_div, inv_pow]
      rw [hinv]
      have hdiv : (M : ℝ) * ((1 / 8 : ℝ) * ((2 : ℝ) ^ k_med)⁻¹) ≤ 1 / 16 := by
        rw [show (M : ℝ) * ((1 / 8 : ℝ) * ((2 : ℝ) ^ k_med)⁻¹) =
            (M : ℝ) / (8 * (2 : ℝ) ^ k_med) by ring]
        rw [div_le_iff₀ (by positivity)]
        linarith
      exact hdiv
    have hgood_id : 15 / 16 ≤ probEvent prodDist GoodGrid := by
      have hcompl : probEvent prodDist GoodGrid + probEvent prodDist BadGrid = 1 := by
        simp only [probEvent, Finset.sum_filter, ← Finset.sum_add_distrib]
        have hpt : ∀ f : Fin b_med → Grid,
            (if GoodGrid f then (prodDist f : ℝ) else 0) +
            (if BadGrid f then (prodDist f : ℝ) else 0) = (prodDist f : ℝ) := by
          intro f
          by_cases hG : GoodGrid f
          · have hB : ¬ BadGrid f := by
              rintro ⟨j, hj⟩; exact not_le.mpr hj (hG j)
            simp [hG, hB]
          · have hB : BadGrid f := by
              dsimp only [GoodGrid] at hG; push Not at hG; exact hG
            simp [hG, hB]
        simp_rw [hpt]
        exact prodDist.2
      linarith
    -- Step 4: Subtract TV error `≤ 1 / 16` -> `≥ 14 / 16 = 7 / 8 ≥ 2 / 3`!
    rw [hact_eq]
    have hdiff : probEvent prodDist GoodGrid -
        (∑ p : MultiRunWork b_med m_sim m' Grid × QubitVec n,
          if GoodGrid p.1.1 then ‖u_act.ofLp p‖ ^ 2 else 0) ≤ 1 / 16 := by
      rw [← hid_eq]
      have h1 := (le_abs_self _).trans ((abs_sub_comm _ _).le.trans htv)
      exact h1.trans (herr.trans hbξ.le)
    linarith

end MedianBoostedQueryCircuit

/-! ## Section 5: Generic Builder `operationalCoherentGrad_of_core` (Edge Cases + Query Algebra) -/

section OperationalCoherentGradBuilder

/-- Single-run analytical core interface matching `WUP.ADAPTGradients.HugginsCore`. -/
structure HugginsSingleRunCore : Type 1 where
  coreConst : ℝ
  coreConst_pos : 0 < coreConst
  coreLogExp : ℕ
  single_run_spec : ∀ {n M : ℕ} (_hM : 1 ≤ M)
    (G : Fin M → HermitianMat (QubitVec n) ℂ)
    (μ : Fin M → ℝ) (_hG : ∀ j, ‖(G j).mat‖ ≤ μ j) (_hμ : ∀ j, 0 ≤ μ j)
    {ε : ℝ} (_hε : 0 < ε)
    (_hmu_gt : ε < Real.sqrt (∑ j : Fin M, (μ j) ^ 2)),
    ∃ (N' m' : ℕ)
      (w : Fin (m' + 1) → ℝ)
      (W : Fin (m' + 1) → (Fin M → Fin (N' + 1)) → Matrix (QubitVec n) (QubitVec n) ℂ)
      (t_sim : ℝ)
      (invQFT : Matrix (Fin M → Fin (N' + 1)) (Fin M → Fin (N' + 1)) ℂ)
      (hInvQFT : invQFT ∈ Matrix.unitaryGroup (Fin M → Fin (N' + 1)) ℂ)
      (decodeCoord : Fin (N' + 1) → ℝ),
      0 < (∑ r : Fin (m' + 1), |w r|) ∧
      (∀ r x, W r x ∈ Matrix.unitaryGroup (QubitVec n) ℂ) ∧
      (let muL2 := Real.sqrt (∑ j : Fin M, (μ j) ^ 2)
       |t_sim| ≤ coreConst * (muL2 / ε) *
         (paperLog (max 2 ((M : ℝ) * (1 + muL2 / ε)))) ^ coreLogExp) ∧
      ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
        let H_diag : HermitianMat (Fin M → Fin (N' + 1)) ℂ :=
          ⟨Matrix.diagonal (fun x =>
            (((∑ r : Fin (m' + 1), w r * Complex.im (vecInner ψ.vec (W r x *ᵥ ψ.vec))) /
              (∑ r : Fin (m' + 1), |w r|) : ℝ) : ℂ)),
           by change (Matrix.diagonal _)ᴴ = Matrix.diagonal _
              rw [Matrix.diagonal_conjTranspose]; congr 1; funext x; simp⟩
        let φ_out : Ket (Fin M → Fin (N' + 1)) :=
          unitaryMulKet (invQFT * unitaryEvol H_diag t_sim * invQFTᴴ)
            (Submonoid.mul_mem _ (Submonoid.mul_mem _ hInvQFT (unitaryEvol_unitary H_diag t_sim))
              (unitaryGroup_conjTranspose_mem hInvQFT))
            (stdBasisKet (Fin M → Fin (N' + 1)) 0)
        ∀ j : Fin M,
          probEvent ((stdBasisPOVM (Fin M → Fin (N' + 1))).measure (MState.pure φ_out))
            (fun x => ε < |decodeCoord (x j) - (MState.pure ψ).exp_val (G j)|) ≤ 1 / 8

/-- Helper: `|(MState.pure ψ).exp_val H| ≤ ‖H.mat‖` for any pure state `ψ` and Hermitian `H`. -/
private lemma pure_exp_val_abs_le_opNorm {n : ℕ} (ψ : Ket (QubitVec n))
    (H : HermitianMat (QubitVec n) ℂ) :
    |(MState.pure ψ).exp_val H| ≤ ‖H.mat‖ := by
  -- Direct Rayleigh-quotient bound via Cauchy-Schwarz on `ψ`!
  have hexp : (MState.pure ψ).exp_val H = RCLike.re (vecInner ψ.vec (H.mat *ᵥ ψ.vec)) := by
    change RCLike.re ((MState.pure ψ).M.mat * H.mat).trace = _
    simp only [MState.pure, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      vecInner, Matrix.mulVec, dotProduct, Finset.mul_sum]
    have htr :
        ∑ i : QubitVec n, ∑ j : QubitVec n, (ψ.vec i * star (ψ.vec j)) * H.mat j i =
        ∑ j : QubitVec n, ∑ i : QubitVec n, star (ψ.vec j) * (H.mat j i * ψ.vec i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    change RCLike.re (∑ i, ∑ j, (ψ.vec i * star (ψ.vec j)) * H.mat j i) = _
    rw [htr]
  rw [hexp]
  let v : EuclideanSpace ℂ (QubitVec n) := WithLp.toLp 2 ψ.vec
  have hv_norm : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ x : QubitVec n, ‖ψ.vec x‖ ^ 2 = 1 := by
      have h1 : ∀ x : QubitVec n, ‖ψ.vec x‖ ^ 2 = Complex.normSq (ψ x) := fun x => by
        rw [Complex.normSq_eq_norm_sq]; rfl
      simp_rw [h1]; exact ψ.normalized
    rw [show (∑ x : QubitVec n, ‖v.ofLp x‖ ^ 2) = 1 from hsq, Real.sqrt_one]
  let w : EuclideanSpace ℂ (QubitVec n) := Matrix.toEuclideanCLM (𝕜 := ℂ) H.mat v
  have hinner_eq : vecInner ψ.vec (H.mat *ᵥ ψ.vec) = @inner ℂ _ _ v w := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [w, v, RCLike.inner_apply, mul_comm]
  calc |RCLike.re (vecInner ψ.vec (H.mat *ᵥ ψ.vec))|
      ≤ ‖vecInner ψ.vec (H.mat *ᵥ ψ.vec)‖ := Complex.abs_re_le_norm _
    _ = ‖@inner ℂ _ _ v w‖ := by rw [hinner_eq]
    _ ≤ ‖v‖ * ‖w‖ := norm_inner_le_norm v w
    _ = ‖w‖ := by rw [hv_norm, one_mul]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H.mat‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
    _ = ‖H.mat‖ := by rw [hv_norm, mul_one]; rfl

/-- Pure algebraic helper bounding `b_med * (6 * r_sim * m_sim)` cleanly with zero local `let` blowup. -/
private lemma huggins_query_count_bound
    (C_core : ℝ) (hC_pos : 0 < C_core) (d_core : ℕ)
    (M r_sim m_sim : ℕ) (hM : 1 ≤ M)
    (X PL t_abs : ℝ) (hX1 : 1 < X) (hPL1 : 1 ≤ PL)
    (hM_le : (M : ℝ) ≤ max 2 ((M : ℝ) * (1 + X)))
    (hX_le : X ≤ max 2 ((M : ℝ) * (1 + X)))
    (hPL_eq : PL = paperLog (max 2 ((M : ℝ) * (1 + X))))
    (ht_le : t_abs ≤ C_core * X * PL ^ d_core)
    (hr_eq : r_sim = max 1 ⌈2 * t_abs⌉₊)
    (hm_eq : m_sim = ⌈2 * Real.logb 2 (4 * (r_sim : ℝ) /
      (1 / (16 * ((2 * (Nat.clog 2 M + 1) + 1 : ℕ) : ℝ))))⌉₊) :
    let k_med := Nat.clog 2 M + 1
    let b_med := 2 * k_med + 1
    let C_final : ℝ := 500000 * (1 + C_core) * (1 + (d_core : ℝ)) * (1 + Real.logb 2 (1 + C_core))
    ((b_med * (6 * r_sim * m_sim) : ℕ) : ℝ) ≤ C_final * X * PL ^ (d_core + 2) := by
  intro k_med b_med C_final
  set L : ℝ := max 2 ((M : ℝ) * (1 + X))
  have hL_ge2 : (2 : ℝ) ≤ L := le_max_left 2 _
  have hL_pos : 0 < L := by linarith only [hL_ge2]
  have hlog2_L_le_PL : Real.logb 2 L ≤ PL := by
    rw [hPL_eq]; exact logb_two_le_paperLog L
  -- Helper: `PL ≤ L` since `L ≥ 2` and `log_2 L ≤ L`.
  have hPL_le_L : PL ≤ L := by
    rw [hPL_eq]; unfold paperLog
    apply max_le
    · linarith only [hL_ge2]
    · have hhalf : Real.log (L / 2) ≤ L / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by linarith only [hL_ge2])
      have hlogL : Real.log L = Real.log (L / 2) + Real.log 2 := by
        rw [← Real.log_mul (by linarith only [hL_ge2]) (by norm_num)]; ring_nf
      have hln2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlnL_le : Real.log L ≤ L / 2 := by linarith only [hhalf, hlogL, hln2_lt1]
      rw [Real.logb, div_le_iff₀ (by linarith only [hln2_ge])]
      nlinarith only [hlnL_le, hln2_ge, hL_ge2]
  -- Step 1: Bound `b_med ≤ 10 * PL`.
  have hclog_le : (Nat.clog 2 M : ℝ) ≤ PL + 1 := by
    by_cases hM1 : M ≤ 1
    · have h0 : Nat.clog 2 M = 0 := Nat.clog_of_right_le_one hM1 _
      rw [h0]; norm_num; linarith only [hPL1]
    · have hM2 : 2 ≤ M := by omega
      have hprev : 2 ^ (Nat.clog 2 M - 1) < M :=
        Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega)
      have hprevR : (2 : ℝ) ^ (Nat.clog 2 M - 1) ≤ (M : ℝ) := by exact_mod_cast hprev.le
      have hlog_prev : ((Nat.clog 2 M - 1 : ℕ) : ℝ) ≤ Real.logb 2 (M : ℝ) := by
        have h1 : Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 M - 1)) = ((Nat.clog 2 M - 1 : ℕ) : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        rw [← h1]
        exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hprevR
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hlog_M : Real.logb 2 (M : ℝ) ≤ Real.logb 2 L :=
        Real.logb_le_logb_of_le (by norm_num) hM_pos hM_le
      have hsub : (Nat.clog 2 M : ℝ) - 1 ≤ ((Nat.clog 2 M - 1 : ℕ) : ℝ) := by
        have hpos : 1 ≤ Nat.clog 2 M := Nat.clog_pos (by norm_num) (by omega)
        rw [Nat.cast_sub hpos]; simp
      linarith only [hlog_prev, hlog_M, hlog2_L_le_PL, hsub]
  have hb_le : (b_med : ℝ) ≤ 10 * PL := by
    have hb_eq : (b_med : ℝ) = 2 * (Nat.clog 2 M : ℝ) + 3 := by
      dsimp only [b_med, k_med]; push_cast; ring
    linarith only [hb_eq, hclog_le, hPL1]
  -- Step 2: Bound `r_sim ≤ 4 * (1 + C_core) * X * PL ^ d_core`.
  have hPL_pow_ge1 : (1 : ℝ) ≤ PL ^ d_core := one_le_pow₀ hPL1
  have hXPL_ge1 : (1 : ℝ) ≤ X * PL ^ d_core := by nlinarith only [hX1, hPL_pow_ge1]
  have h1C_ge1 : (1 : ℝ) ≤ 1 + C_core := by linarith only [hC_pos]
  have hr_le : (r_sim : ℝ) ≤ 4 * (1 + C_core) * X * PL ^ d_core := by
    rw [hr_eq]; push_cast
    apply max_le
    · nlinarith only [hXPL_ge1, h1C_ge1]
    · have hceil : (⌈2 * t_abs⌉₊ : ℝ) ≤ 2 * (C_core * X * PL ^ d_core) + 1 := by
        by_cases h0 : 0 ≤ 2 * t_abs
        · have h1 := (Nat.ceil_lt_add_one h0).le
          linarith only [h1, ht_le]
        · have : ⌈2 * t_abs⌉₊ = 0 := Nat.ceil_eq_zero.mpr (le_of_not_ge h0)
          rw [this]; norm_num
          have hnn : 0 ≤ C_core * X * PL ^ d_core := by positivity
          linarith only [hnn]
      nlinarith only [hceil, hXPL_ge1, hC_pos]
  have hr_pos : (1 : ℝ) ≤ (r_sim : ℝ) := by
    rw [hr_eq]; exact_mod_cast le_max_left 1 ⌈2 * t_abs⌉₊
  -- Step 3: Bound `logb 2 (64 * b_med * r_sim) ≤ 32 * (1 + d_core) * (1 + logb 2 (1 + C_core)) * PL`.
  have hb_pos : (1 : ℝ) ≤ (b_med : ℝ) := by
    have : 1 ≤ b_med := by dsimp only [b_med]; omega
    exact_mod_cast this
  have harg_eq : 4 * (r_sim : ℝ) / (1 / (16 * (b_med : ℝ))) = 64 * (b_med : ℝ) * (r_sim : ℝ) := by
    field_simp; ring
  have harg_le : 64 * (b_med : ℝ) * (r_sim : ℝ) ≤
      ((2 : ℝ) ^ (12 : ℕ) * (1 + C_core)) * L ^ (d_core + 2) := by
    have hPL_d1 : PL ^ (d_core + 1) ≤ L ^ (d_core + 1) :=
      pow_le_pow_left₀ (by linarith only [hPL1]) hPL_le_L (d_core + 1)
    have h1 : (b_med : ℝ) * (r_sim : ℝ) ≤
        (10 * PL) * (4 * (1 + C_core) * X * PL ^ d_core) :=
      mul_le_mul hb_le hr_le (by linarith only [hr_pos]) (by linarith only [hPL1])
    have hmul_br : 64 * (b_med : ℝ) * (r_sim : ℝ) ≤
        2560 * (1 + C_core) * (X * PL ^ (d_core + 1)) := by
      have hpow : PL * PL ^ d_core = PL ^ (d_core + 1) := (pow_succ' PL d_core).symm
      calc 64 * (b_med : ℝ) * (r_sim : ℝ)
          = 64 * ((b_med : ℝ) * (r_sim : ℝ)) := by ring
        _ ≤ 64 * ((10 * PL) * (4 * (1 + C_core) * X * PL ^ d_core)) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 2560 * (1 + C_core) * (X * (PL * PL ^ d_core)) := by ring
        _ = 2560 * (1 + C_core) * (X * PL ^ (d_core + 1)) := by rw [hpow]
    have hXPL_le : X * PL ^ (d_core + 1) ≤ L ^ (d_core + 2) := by
      calc X * PL ^ (d_core + 1)
          ≤ L * L ^ (d_core + 1) :=
            mul_le_mul hX_le hPL_d1 (by positivity) hL_pos.le
        _ = L ^ (d_core + 2) := (pow_succ' L (d_core + 1)).symm
    have h2560 : (2560 : ℝ) * (1 + C_core) ≤ (2 : ℝ) ^ (12 : ℕ) * (1 + C_core) := by
      have : (2560 : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ) := by norm_num
      nlinarith only [this, h1C_ge1]
    exact hmul_br.trans (mul_le_mul h2560 hXPL_le (by positivity) (by positivity))
  have hlog_arg : Real.logb 2 (64 * (b_med : ℝ) * (r_sim : ℝ)) ≤
      12 + Real.logb 2 (1 + C_core) + ((d_core + 2 : ℕ) : ℝ) * PL := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) harg_le
    have h212 : Real.logb 2 ((2 : ℝ) ^ (12 : ℕ)) = 12 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    have hLd : Real.logb 2 (L ^ (d_core + 2)) = ((d_core + 2 : ℕ) : ℝ) * Real.logb 2 L :=
      Real.logb_pow 2 L (d_core + 2)
    have hrhs : Real.logb 2 (((2 : ℝ) ^ (12 : ℕ) * (1 + C_core)) * L ^ (d_core + 2)) =
        12 + Real.logb 2 (1 + C_core) + ((d_core + 2 : ℕ) : ℝ) * Real.logb 2 L := by
      rw [Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by positivity) (by positivity), h212, hLd]
    rw [hrhs] at h1
    have h2 : ((d_core + 2 : ℕ) : ℝ) * Real.logb 2 L ≤ ((d_core + 2 : ℕ) : ℝ) * PL :=
      mul_le_mul_of_nonneg_left hlog2_L_le_PL (Nat.cast_nonneg _)
    linarith only [h1, h2]
  have hlogC_nn : 0 ≤ Real.logb 2 (1 + C_core) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith only [hC_pos])
  have hm_le : (m_sim : ℝ) ≤ 32 * (1 + (d_core : ℝ)) * (1 + Real.logb 2 (1 + C_core)) * PL := by
    rw [hm_eq, harg_eq]
    have harg_ge1 : (1 : ℝ) ≤ 64 * (b_med : ℝ) * (r_sim : ℝ) := by
      nlinarith only [hb_pos, hr_pos]
    have hlog_nn : 0 ≤ Real.logb 2 (64 * (b_med : ℝ) * (r_sim : ℝ)) :=
      Real.logb_nonneg (by norm_num) harg_ge1
    have hceil : (⌈2 * Real.logb 2 (64 * (b_med : ℝ) * (r_sim : ℝ))⌉₊ : ℝ) ≤
        2 * Real.logb 2 (64 * (b_med : ℝ) * (r_sim : ℝ)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    set D1 : ℝ := 1 + (d_core : ℝ)
    set LC : ℝ := 1 + Real.logb 2 (1 + C_core)
    have hD1 : 1 ≤ D1 := by dsimp only [D1]; linarith [Nat.cast_nonneg (α := ℝ) d_core]
    have hLC : 1 ≤ LC := by dsimp only [LC]; linarith only [hlogC_nn]
    have hDLC : 1 ≤ D1 * LC := one_le_mul_of_one_le_of_one_le hD1 hLC
    have hDLCP : 1 ≤ D1 * LC * PL := one_le_mul_of_one_le_of_one_le hDLC hPL1
    have hLC_le : LC ≤ D1 * LC * PL := by
      calc LC = 1 * LC * 1 := by ring
        _ ≤ D1 * LC * PL := mul_le_mul (mul_le_mul_of_nonneg_right hD1 (by linarith only [hLC]))
            hPL1 zero_le_one (by positivity)
    have hDP_le : D1 * PL ≤ D1 * LC * PL := by
      calc D1 * PL = D1 * 1 * PL := by ring
        _ ≤ D1 * LC * PL := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLC (by linarith only [hD1])) (by linarith only [hPL1])
    have hPL_le : PL ≤ D1 * LC * PL := by
      calc PL = 1 * PL := (one_mul _).symm
        _ ≤ (D1 * LC) * PL := mul_le_mul_of_nonneg_right hDLC (by linarith only [hPL1])
    have hd2 : ((d_core + 2 : ℕ) : ℝ) * PL = (D1 + 1) * PL := by dsimp only [D1]; push_cast; ring
    rw [hd2] at hlog_arg
    have hbound : 2 * (12 + (LC - 1) + (D1 + 1) * PL) + 1 ≤ 32 * D1 * LC * PL := by
      have : (D1 + 1) * PL = D1 * PL + PL := by ring
      linarith only [hDLCP, hLC_le, hDP_le, hPL_le, this]
    have hlog_sub : Real.logb 2 (1 + C_core) = LC - 1 := by dsimp only [LC]; ring
    rw [hlog_sub] at hlog_arg
    linarith only [hceil, hlog_arg, hbound]
  -- Step 4: Multiply `b_med * 6 * r_sim * m_sim`!
  push_cast
  have hbr : (b_med : ℝ) * (6 * (r_sim : ℝ)) ≤ 240 * (1 + C_core) * X * PL ^ (d_core + 1) := by
    have h1 : (b_med : ℝ) * (r_sim : ℝ) ≤
        (10 * PL) * (4 * (1 + C_core) * X * PL ^ d_core) :=
      mul_le_mul hb_le hr_le (by linarith only [hr_pos]) (by linarith only [hPL1])
    have hpow : PL * PL ^ d_core = PL ^ (d_core + 1) := (pow_succ' PL d_core).symm
    calc (b_med : ℝ) * (6 * (r_sim : ℝ))
        = 6 * ((b_med : ℝ) * (r_sim : ℝ)) := by ring
      _ ≤ 6 * ((10 * PL) * (4 * (1 + C_core) * X * PL ^ d_core)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 240 * (1 + C_core) * X * (PL * PL ^ d_core) := by ring
      _ = 240 * (1 + C_core) * X * PL ^ (d_core + 1) := by rw [hpow]
  have hprod : ((b_med : ℝ) * (6 * (r_sim : ℝ))) * (m_sim : ℝ) ≤
      (240 * (1 + C_core) * X * PL ^ (d_core + 1)) *
      (32 * (1 + (d_core : ℝ)) * (1 + Real.logb 2 (1 + C_core)) * PL) :=
    mul_le_mul hbr hm_le (Nat.cast_nonneg _) (by positivity)
  have hrhs_eq :
      (240 * (1 + C_core) * X * PL ^ (d_core + 1)) *
      (32 * (1 + (d_core : ℝ)) * (1 + Real.logb 2 (1 + C_core)) * PL) =
      (7680 * (1 + C_core) * (1 + (d_core : ℝ)) * (1 + Real.logb 2 (1 + C_core))) *
      X * PL ^ (d_core + 2) := by
    rw [pow_succ (a := PL) (n := d_core + 1)]; ring
  have h7680_le :
      (7680 * (1 + C_core) * (1 + (d_core : ℝ)) * (1 + Real.logb 2 (1 + C_core))) *
        X * PL ^ (d_core + 2) ≤
      C_final * X * PL ^ (d_core + 2) := by
    dsimp only [C_final]
    have htail : 0 ≤ (1 + C_core) * (1 + (d_core : ℝ)) * (1 + Real.logb 2 (1 + C_core)) *
        X * PL ^ (d_core + 2) := by positivity
    nlinarith only [htail]
  calc (b_med : ℝ) * (6 * (r_sim : ℝ) * (m_sim : ℝ))
      = ((b_med : ℝ) * (6 * (r_sim : ℝ))) * (m_sim : ℝ) := by ring
    _ ≤ _ := hprod
    _ = _ := hrhs_eq
    _ ≤ C_final * X * PL ^ (d_core + 2) := h7680_le

/-- **Generic Operational Coherent Gradient Constructor (`operationalCoherentGrad_of_core`):**
    Given ANY `HugginsSingleRunCore` (single-run analytical GAW + QFT phase-estimation guarantee),
    produces a full `OperationalCoherentGradSpec` with **ZERO axioms** and **ZERO external
    hypotheses**! -/
def operationalCoherentGrad_of_core (core : HugginsSingleRunCore) : OperationalCoherentGradSpec where
  logExp := core.coreLogExp + 2
  constC := 500000 * (1 + core.coreConst) * (1 + (core.coreLogExp : ℝ)) *
    (1 + Real.logb 2 (1 + core.coreConst))
  constC_pos := by
    have hlogC : 0 ≤ Real.logb 2 (1 + core.coreConst) :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith [core.coreConst_pos])
    have h1 : 0 < 1 + core.coreConst := by linarith [core.coreConst_pos]
    have h2 : 0 < 1 + (core.coreLogExp : ℝ) := by positivity
    have h3 : 0 < 1 + Real.logb 2 (1 + core.coreConst) := by linarith
    positivity
  estimate := by
    intro n M G μ hG hμ ε hε
    set muL2 : ℝ := Real.sqrt (∑ j : Fin M, (μ j) ^ 2)
    have hmuL2_nn : 0 ≤ muL2 := Real.sqrt_nonneg _
    have hC_pos : 0 < 500000 * (1 + core.coreConst) * (1 + (core.coreLogExp : ℝ)) *
        (1 + Real.logb 2 (1 + core.coreConst)) := by
      have hlogC : 0 ≤ Real.logb 2 (1 + core.coreConst) :=
        Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith [core.coreConst_pos])
      have h1 : 0 < 1 + core.coreConst := by linarith [core.coreConst_pos]
      have h2 : 0 < 1 + (core.coreLogExp : ℝ) := by positivity
      have h3 : 0 < 1 + Real.logb 2 (1 + core.coreConst) := by linarith
      positivity
    -- Edge case 1: `M = 0` -> trivial `0`-query program!
    by_cases hM0 : M = 0
    · let prog0 : StatePrepQueryProgram n (Fin M → ℝ) :=
        { workQubits := 0, stepOps := [], decode := fun _ _ => 0 }
      refine ⟨prog0, ?_, ?_⟩
      · have hq0 : prog0.queryCount = 0 := rfl
        rw [hq0, Nat.cast_zero]
        have hPL_nn : 0 ≤ paperLog (max 2 ((M : ℝ) * (1 + muL2 / ε))) :=
          le_trans zero_le_one (paperLog_ge_one _)
        positivity
      · intro U_prep hU ψ
        calc (2 / 3 : ℝ) ≤ 1 := by norm_num
          _ = probEvent (prog0.runLaw U_prep hU) (fun _ => True) := (probEvent_const_true _).symm
          _ ≤ probEvent (prog0.runLaw U_prep hU)
                (fun z => ∀ j : Fin M, |prog0.decode z j - (MState.pure ψ).exp_val (G j)| ≤ ε) :=
              probEvent_mono _ fun _ _ j => (hM0 ▸ j).elim0
    -- Edge case 2: `muL2 ≤ ε` -> every `|⟨G j⟩_ψ| ≤ μ j ≤ muL2 ≤ ε`, so `0`-query program returning `0` succeeds with prob 1!
    by_cases hsmall : muL2 ≤ ε
    · let prog0 : StatePrepQueryProgram n (Fin M → ℝ) :=
        { workQubits := 0, stepOps := [], decode := fun _ _ => 0 }
      refine ⟨prog0, ?_, ?_⟩
      · have hq0 : prog0.queryCount = 0 := rfl
        rw [hq0, Nat.cast_zero]
        have hPL_nn : 0 ≤ paperLog (max 2 ((M : ℝ) * (1 + muL2 / ε))) :=
          le_trans zero_le_one (paperLog_ge_one _)
        positivity
      · intro U_prep hU ψ
        have hall : ∀ j : Fin M, |(0 : ℝ) - (MState.pure ψ).exp_val (G j)| ≤ ε := fun j => by
          rw [zero_sub, abs_neg]
          have hsq : (μ j) ^ 2 ≤ ∑ k : Fin M, (μ k) ^ 2 :=
            Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
          have hμ_le : μ j ≤ muL2 := by
            rw [← Real.sqrt_sq (hμ j)]
            exact Real.sqrt_le_sqrt hsq
          exact (pure_exp_val_abs_le_opNorm ψ (G j)).trans ((hG j).trans (hμ_le.trans hsmall))
        calc (2 / 3 : ℝ) ≤ 1 := by norm_num
          _ = probEvent (prog0.runLaw U_prep hU) (fun _ => True) := (probEvent_const_true _).symm
          _ ≤ probEvent (prog0.runLaw U_prep hU)
                (fun z => ∀ j : Fin M, |prog0.decode z j - (MState.pure ψ).exp_val (G j)| ≤ ε) :=
              probEvent_mono _ fun _ _ => hall
    -- Main regime: `1 ≤ M` and `ε < muL2`!
    have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
    have hmu_gt : ε < muL2 := not_le.mp hsmall
    obtain ⟨N', m', w, W, t_sim, invQFT, hInvQFT, decodeCoord, hS, hW, ht_le, hsingle⟩ :=
      core.single_run_spec hM1 G μ hG hμ hε hmu_gt
    let k_med := Nat.clog 2 M + 1
    let b_med := 2 * k_med + 1
    let r_sim : ℕ := max 1 ⌈2 * |t_sim|⌉₊
    let m_sim : ℕ := ⌈2 * Real.logb 2 (4 * (r_sim : ℝ) / (1 / (16 * (b_med : ℝ))))⌉₊
    have hr1 : 1 ≤ r_sim := le_max_left 1 _
    have hrt : 2 * |t_sim| ≤ (r_sim : ℝ) :=
      (Nat.le_ceil (2 * |t_sim|)).trans (by exact_mod_cast le_max_right 1 ⌈2 * |t_sim|⌉₊)
    have hm : 2 * Real.logb 2 (4 * (r_sim : ℝ) / (1 / (16 * (b_med : ℝ)))) ≤ (m_sim : ℝ) :=
      Nat.le_ceil _
    obtain ⟨prog, hq_eq, hacc⟩ :=
      build_median_query_program hM1 G w hS W hW t_sim r_sim m_sim invQFT hInvQFT decodeCoord
        hr1 hrt hm hsingle
    refine ⟨prog, ?_, hacc⟩
    rw [hq_eq]
    have hX1 : 1 < muL2 / ε := (one_lt_div hε).mpr hmu_gt
    have hPL1 : 1 ≤ paperLog (max 2 ((M : ℝ) * (1 + muL2 / ε))) := paperLog_ge_one _
    have hM_le : (M : ℝ) ≤ max 2 ((M : ℝ) * (1 + muL2 / ε)) := by
      have h1 : (M : ℝ) ≤ (M : ℝ) * (1 + muL2 / ε) := by
        nlinarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
      exact h1.trans (le_max_right 2 _)
    have hX_le : muL2 / ε ≤ max 2 ((M : ℝ) * (1 + muL2 / ε)) := by
      have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      have h1 : muL2 / ε ≤ (M : ℝ) * (1 + muL2 / ε) := by nlinarith
      exact h1.trans (le_max_right 2 _)
    exact huggins_query_count_bound core.coreConst core.coreConst_pos core.coreLogExp
      M r_sim m_sim hM1 (muL2 / ε) (paperLog (max 2 ((M : ℝ) * (1 + muL2 / ε)))) |t_sim|
      hX1 hPL1 hM_le hX_le rfl ht_le rfl rfl

end OperationalCoherentGradBuilder

/-! ## Section 6: Unconditional `OperationalCoherentGradSpec` Instance (`operationalCoherentGradInstance`) -/

section UnconditionalOperationalCoherentGrad

/-- Concrete `HugginsSingleRunCore` instantiated unconditionally from
    `WUP.ADAPTGradients.huggins_single_run_spec` (`WUP.ADAPTGradients.HugginsCore`). -/
def hugginsSingleRunCore : HugginsSingleRunCore where
  coreConst := hugginsCoreConst
  coreConst_pos := hugginsCoreConst_pos
  coreLogExp := hugginsCoreLogExp
  single_run_spec := by
    intro n M hM G μ hG hμ ε hε hmu_gt
    obtain ⟨N, m, hN, hm, s, t_eff, R, hs, ht, hR, hres, hprob⟩ :=
      huggins_single_run_spec hM G μ hG hμ hε hmu_gt
    obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hSw_ge1 : 1 ≤ gawWeightSum (m' + 1) := gawWeightSum_ge_one hm
    have hSw_pos : 0 < ∑ r : Fin (m' + 1), |gawWeight (m' + 1) r| :=
      lt_of_lt_of_le zero_lt_one hSw_ge1
    let t_sim : ℝ := -(t_eff * gawWeightSum (m' + 1) / s)
    refine ⟨N', m', gawWeight (m' + 1),
      fun r x => unitaryEvol (hugginsGridOp G x) (-(s * ((r.val + 1 : ℕ) : ℝ))),
      t_sim, hugginsInvQFT M (N' + 1), hugginsInvQFT_unitary hN,
      hugginsDecodeCoord (N' + 1) R, hSw_pos, fun r x => unitaryEvol_unitary _ _, ?_, ?_⟩
    · have ht_nn : 0 ≤ t_eff * gawWeightSum (m' + 1) / s := by positivity
      dsimp only [t_sim]
      rw [abs_neg, abs_of_nonneg ht_nn]
      exact hres
    · intro U_prep hU ψ H_diag φ_out j
      have hevol_eq :
          unitaryEvol H_diag t_sim =
          unitaryEvol (hugginsDiagHerm (gawPhaseVal G ψ (m' + 1) s)) (-t_eff) := by
        unfold unitaryEvol
        congr 1
        ext x y
        simp only [Matrix.smul_apply, smul_eq_mul]
        change (-Complex.I * (t_sim : ℂ)) *
            Matrix.diagonal (fun z =>
              (((∑ r : Fin (m' + 1), gawWeight (m' + 1) r *
                Complex.im (vecInner ψ.vec
                  (unitaryEvol (hugginsGridOp G z) (-(s * ((r.val + 1 : ℕ) : ℝ))) *ᵥ ψ.vec))) /
                (∑ r : Fin (m' + 1), |gawWeight (m' + 1) r|) : ℝ) : ℂ)) x y =
          (-Complex.I * ((-t_eff : ℝ) : ℂ)) *
            Matrix.diagonal (fun z => (gawPhaseVal G ψ (m' + 1) s z : ℂ)) x y
        simp only [Matrix.diagonal_apply]
        by_cases hxy : x = y
        · subst hxy
          simp only [↓reduceIte, t_sim]
          have hSw_ne : (gawWeightSum (m' + 1) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (by linarith)
          have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
          have hphase_eq :
              (gawPhaseVal G ψ (m' + 1) s x : ℂ) =
              ((s : ℂ)⁻¹) *
                ((∑ r : Fin (m' + 1), gawWeight (m' + 1) r *
                  Complex.im (vecInner ψ.vec
                    (unitaryEvol (hugginsGridOp G x) (-(s * ((r.val + 1 : ℕ) : ℝ))) *ᵥ ψ.vec)) : ℝ) : ℂ) := by
            unfold gawPhaseVal
            have hR : (∑ r : Fin (m' + 1), gawWeight (m' + 1) r * (1 / s) *
                Complex.im (vecInner ψ.vec
                  (unitaryEvol (hugginsGridOp G x) (-(s * ((r.val + 1 : ℕ) : ℝ))) *ᵥ ψ.vec))) =
              s⁻¹ * ∑ r : Fin (m' + 1), gawWeight (m' + 1) r *
                Complex.im (vecInner ψ.vec
                  (unitaryEvol (hugginsGridOp G x) (-(s * ((r.val + 1 : ℕ) : ℝ))) *ᵥ ψ.vec)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
            rw [hR, Complex.ofReal_mul, Complex.ofReal_inv]
          rw [hphase_eq]
          have hSw_def : (∑ r : Fin (m' + 1), |gawWeight (m' + 1) r|) = gawWeightSum (m' + 1) := rfl
          rw [hSw_def]
          push_cast
          field_simp [hSw_ne, hs_ne]
        · simp [hxy]
      have hU_run :
          hugginsInvQFT M (N' + 1) *
            unitaryEvol (hugginsDiagHerm (gawPhaseVal G ψ (m' + 1) s)) (-t_eff) ∈
          Matrix.unitaryGroup (Fin M → Fin (N' + 1)) ℂ :=
        Submonoid.mul_mem _ (hugginsInvQFT_unitary hN) (unitaryEvol_unitary _ _)
      have hφ_eq : φ_out = unitaryMulKet _ hU_run (hugginsUniformKet M (N' + 1) hN) := by
        ext x
        change ((hugginsInvQFT M (N' + 1) * unitaryEvol H_diag t_sim * (hugginsInvQFT M (N' + 1))ᴴ) *ᵥ
            (stdBasisKet (Fin M → Fin (N' + 1)) 0).vec) x =
          ((hugginsInvQFT M (N' + 1) *
              unitaryEvol (hugginsDiagHerm (gawPhaseVal G ψ (m' + 1) s)) (-t_eff)) *ᵥ
            (hugginsUniformKet M (N' + 1) hN).vec) x
        rw [hevol_eq, ← Matrix.mulVec_mulVec]
        have hzero : (stdBasisKet (Fin M → Fin (N' + 1)) 0).vec =
            (stdBasisKet (Fin M → Fin (N' + 1)) (fun _ => ⟨0, hN⟩)).vec := rfl
        rw [hzero, hugginsInvQFT_adj_zero hN]
      rw [hφ_eq]
      exact (hprob ψ j hU_run).trans (by norm_num)

/-- **Unconditional Operational Coherent Gradient Estimation (`operationalCoherentGradInstance`,
    `[Huggins22, SI Thm. 2 & Thm. 6]`, `app_extensions.tex:389–398`):**
    100% from-scratch proof of `OperationalCoherentGradSpec` with **ZERO axioms**, **ZERO
    `sorry`s**, and **ZERO external coherent-gradient hypotheses**, ready for direct instantiation
    of `prop_gradient_cost_operational operationalCoherentGradInstance` in `UnconditionalMain`! -/
def operationalCoherentGradInstance : OperationalCoherentGradSpec :=
  operationalCoherentGrad_of_core hugginsSingleRunCore

end UnconditionalOperationalCoherentGrad

end WUP.ADAPTGradients
