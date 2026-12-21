import WUP.ADAPTGradients
import WUP.Foundations.CompiledProtocol

/-!
# Operational Proposition L.2 — Black-Box State-Preparation Query Circuits (`WUP.ADAPTGradients.OperationalPropL2`)

Upgrades the coherent-query branch of Proposition L.2 (`prop:gradient-cost`,
`app_extensions.tex:125–141, 389–464`) from the non-operational `CoherentGradOracleSpec`
to an explicit black-box oracle circuit model `StatePrepQueryProgram`:

1. **`StatePrepQueryProgram n Out`** (`Section 1`):
   Explicit black-box quantum query circuit over `workQubits` ancilla qubits and `n` data qubits,
   consisting of a fixed list `stepOps : List (QueryStep n workQubits)` of:
   - known `U_prep`-independent unitaries on `QubitVec workQubits × QubitVec n`,
   - black-box calls to `U_prep` (`I ⊗ U_prep`) and `U_prep†` (`I ⊗ U_prep†`),
   - controlled black-box calls `c-U_prep` and `c-U_prep†` controlled on arbitrary predicates
     `ctrl : QubitVec workQubits → Bool`,
   followed by computational-basis measurement (`stdBasisPOVM`) and classical post-processing
   `decode : QubitVec workQubits × QubitVec n → Out`.
   The exact operational query count `prog.queryCount` counts all oracle calls in `stepOps`, and
   `evalKet_eq_of_queryCount_zero` / `runLaw_eq_of_queryCount_zero` / `queryCount_pos_of_separate`
   prove mathematically that a `0`-query program cannot depend on `U_prep` at all.

2. **`OperationalCoherentGradSpec`** (`Section 2`):
   Faithful operational specification of `[Huggins22, SI Thm. 2 & Thm. 6]` (`app_extensions.tex:389–398`):
   quantifies over `(n, M, G, μ, hG, hμ, ε, hε)` FIRST, exhibits ONE state-independent
   `prog : StatePrepQueryProgram n (Fin M → ℝ)` with
   `prog.queryCount ≤ constC * (‖μ‖_2 / ε) * (paperLog (max 2 (M * (1 + ‖μ‖_2 / ε)))) ^ logExp`,
   and THEN quantifies over EVERY unknown state-preparation unitary `U_prep ∈ unitaryGroup (QubitVec n) ℂ`
   preparing `ψ = U_prep |0^n⟩`. Also proves `statePrepUnitaryOfKet` (every `Ket (QubitVec n)` is
   prepared from `|0^n⟩` by an explicit Householder unitary).

3. **Adversary Bridge Directly on `StatePrepQueryProgram`** (`Section 3`):
   Compiles ANY `prog : StatePrepQueryProgram n (FullExcPool n → ℝ)` with `Q = prog.queryCount`
   into the exact controlled-oracle adversary circuit `advCircuitUnitary` on the reflection family
   `singleStateReflection (basisKet 0) (ψ s)`, proving `prop_gradient_cost_query_lb_operational`:
   any `prog` achieving `≤ ε` error with probability `≥ 2 / 3` on every `U_s` of the variance-promise
   family MUST use `prog.queryCount ≥ ((1 - √(8/9)) / (40 √2)) * L * min (d / ε) (n √n)` queries.

4. **Operational Proposition L.2 (`prop_gradient_cost_operational`, `Section 4`)**:
   Full 5-part Proposition L.2 combining zero-cost `d ≤ ε/2`, unconditional `Ω(L^2)` / `Õ(L^2)`
   trial-copy bounds, unconditional operational `Ω(L min(d/ε, n^{3/2}))` query lower bound on
   `StatePrepQueryProgram`, and matching `Õ(L min(d/ε, n^{3/2}))` query upper bound via
   unconditional `prop_gradient_cost_query_ub` (`d/ε ≤ n^{3/2}`) and state-independent operational
   `prop_gradient_cost_query_ub_operational` (`n^{3/2} < d/ε`) wired with `fermionic_pool_mu_l2_bound`.
-/

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations WUP.FermionicPool
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: Operational Black-Box State-Preparation Query Circuits -/

section QueryCircuitModel

/-- Controlled action of a data-register matrix `U` controlled on a classical predicate
    `ctrl : w → Bool` on the work register `w`: acts as `U` on `d` when `ctrl y = true`
    and as `1` on `d` when `ctrl y = false`. -/
def ctrlDataUnitary {w d : Type} [Fintype w] [DecidableEq w] [Fintype d] [DecidableEq d]
    (ctrl : w → Bool) (U : Matrix d d ℂ) : Matrix (w × d) (w × d) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      if ctrl p.1 then U p.2 q.2 else if p.2 = q.2 then 1 else 0
    else 0

lemma ctrlDataUnitary_true {w d : Type} [Fintype w] [DecidableEq w] [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) :
    ctrlDataUnitary (w := w) (fun _ => true) U = (1 : Matrix w w ℂ) ⊗ₖ U := by
  ext ⟨y₁, x₁⟩ ⟨y₂, x₂⟩
  simp only [ctrlDataUnitary, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma ctrlDataUnitary_conjTranspose {w d : Type} [Fintype w] [DecidableEq w] [Fintype d] [DecidableEq d]
    (ctrl : w → Bool) (U : Matrix d d ℂ) :
    (ctrlDataUnitary ctrl U)ᴴ = ctrlDataUnitary ctrl Uᴴ := by
  ext ⟨y₁, x₁⟩ ⟨y₂, x₂⟩
  simp only [ctrlDataUnitary, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases hy : y₁ = y₂
  · subst hy
    simp only [↓reduceIte]
    cases hc : ctrl y₁
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hx : x₁ = x₂ <;> simp [hx, eq_comm]
    · simp
  · have hy' : y₂ ≠ y₁ := Ne.symm hy
    simp [hy, hy']

lemma ctrlDataUnitary_one {w d : Type} [Fintype w] [DecidableEq w] [Fintype d] [DecidableEq d]
    (ctrl : w → Bool) :
    ctrlDataUnitary ctrl (1 : Matrix d d ℂ) = 1 := by
  ext ⟨y₁, x₁⟩ ⟨y₂, x₂⟩
  simp only [ctrlDataUnitary, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hy : y₁ = y₂
  · subst hy; by_cases hx : x₁ = x₂ <;> cases ctrl y₁ <;> simp [hx]
  · simp [hy]

lemma ctrlDataUnitary_mul {w d : Type} [Fintype w] [DecidableEq w] [Fintype d] [DecidableEq d]
    (ctrl : w → Bool) (U V : Matrix d d ℂ) :
    ctrlDataUnitary ctrl U * ctrlDataUnitary ctrl V = ctrlDataUnitary ctrl (U * V) := by
  ext ⟨y₁, x₁⟩ ⟨y₂, x₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, ctrlDataUnitary, Matrix.of_apply]
  rw [Finset.sum_eq_single y₁]
  · simp only [↓reduceIte]
    by_cases hy : y₁ = y₂
    · subst hy
      simp only [↓reduceIte]
      cases hc : ctrl y₁
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Finset.sum_eq_single x₁]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · simp
      · simp
    · simp only [hy, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · intro y _ hy
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [Ne.symm hy]
  · simp

lemma ctrlDataUnitary_mem_unitary {w d : Type} [Fintype w] [DecidableEq w] [Fintype d] [DecidableEq d]
    (ctrl : w → Bool) {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) :
    ctrlDataUnitary ctrl U ∈ Matrix.unitaryGroup (w × d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU
  rw [ctrlDataUnitary_conjTranspose, ctrlDataUnitary_mul, hU, ctrlDataUnitary_one]

/-- Single elementary step in an operational black-box state-preparation query circuit
    acting on `(workQubits + n)` qubits (`QubitVec workQubits × QubitVec n`). -/
inductive QueryStep (n workQubits : ℕ) : Type
  /-- Fixed `U_prep`-independent unitary on the joint work+data register. -/
  | localUnitary
      (U : Matrix (QubitVec workQubits × QubitVec n) (QubitVec workQubits × QubitVec n) ℂ)
      (hU : U ∈ Matrix.unitaryGroup (QubitVec workQubits × QubitVec n) ℂ)
  /-- Uncontrolled black-box call `I_work ⊗ U_prep`. -/
  | callU
  /-- Uncontrolled black-box inverse call `I_work ⊗ U_prep†`. -/
  | callUAdj
  /-- Controlled black-box call `c-U_prep` controlled on `ctrl : QubitVec workQubits → Bool`. -/
  | callCtrlU (ctrl : QubitVec workQubits → Bool)
  /-- Controlled black-box inverse call `c-U_prep†` controlled on `ctrl : QubitVec workQubits → Bool`. -/
  | callCtrlUAdj (ctrl : QubitVec workQubits → Bool)

/-- Indicator of whether a `QueryStep` makes a black-box query to `U_prep` / `U_prep†`. -/
def QueryStep.isQuery {n w : ℕ} : QueryStep n w → Bool
  | .localUnitary _ _ => false
  | .callU => true
  | .callUAdj => true
  | .callCtrlU _ => true
  | .callCtrlUAdj _ => true

/-- Exact unitary semantics of a single `QueryStep` given the black-box unitary `U_prep`. -/
def QueryStep.toUnitary {n w : ℕ} (step : QueryStep n w)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    Matrix (QubitVec w × QubitVec n) (QubitVec w × QubitVec n) ℂ :=
  match step with
  | .localUnitary U _ => U
  | .callU => (1 : Matrix (QubitVec w) (QubitVec w) ℂ) ⊗ₖ U_prep
  | .callUAdj => (1 : Matrix (QubitVec w) (QubitVec w) ℂ) ⊗ₖ U_prepᴴ
  | .callCtrlU ctrl => ctrlDataUnitary ctrl U_prep
  | .callCtrlUAdj ctrl => ctrlDataUnitary ctrl U_prepᴴ

lemma QueryStep.toUnitary_mem {n w : ℕ} (step : QueryStep n w)
    {U_prep : Matrix (QubitVec n) (QubitVec n) ℂ}
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    step.toUnitary U_prep ∈ Matrix.unitaryGroup (QubitVec w × QubitVec n) ℂ := by
  have hU_adj : U_prepᴴ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have hU' := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at hU'
  cases step with
  | localUnitary U hV => exact hV
  | callU =>
    rw [QueryStep.toUnitary, ← ctrlDataUnitary_true]
    exact ctrlDataUnitary_mem_unitary _ hU
  | callUAdj =>
    rw [QueryStep.toUnitary, ← ctrlDataUnitary_true]
    exact ctrlDataUnitary_mem_unitary _ hU_adj
  | callCtrlU ctrl => exact ctrlDataUnitary_mem_unitary ctrl hU
  | callCtrlUAdj ctrl => exact ctrlDataUnitary_mem_unitary ctrl hU_adj

/-- Total unitary of a sequence of `QueryStep`s executed in list order (`head` applied first,
    `last` applied last): `evalUnitary [s₁, s₂, …, s_L] U = s_L.toUnitary U * … * s₁.toUnitary U`. -/
def QueryStep.evalUnitary {n w : ℕ} :
    List (QueryStep n w) → Matrix (QubitVec n) (QubitVec n) ℂ →
    Matrix (QubitVec w × QubitVec n) (QubitVec w × QubitVec n) ℂ
  | [], _ => 1
  | s :: rest, U_prep => QueryStep.evalUnitary rest U_prep * s.toUnitary U_prep

lemma QueryStep.evalUnitary_append {n w : ℕ} (l₁ l₂ : List (QueryStep n w))
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    QueryStep.evalUnitary (l₁ ++ l₂) U_prep =
      QueryStep.evalUnitary l₂ U_prep * QueryStep.evalUnitary l₁ U_prep := by
  induction l₁ with
  | nil => simp [QueryStep.evalUnitary]
  | cons s rest ih =>
    simp only [List.cons_append, QueryStep.evalUnitary, ih, Matrix.mul_assoc]

lemma QueryStep.evalUnitary_mem {n w : ℕ} (steps : List (QueryStep n w))
    {U_prep : Matrix (QubitVec n) (QubitVec n) ℂ}
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    QueryStep.evalUnitary steps U_prep ∈ Matrix.unitaryGroup (QubitVec w × QubitVec n) ℂ := by
  induction steps with
  | nil => exact Submonoid.one_mem _
  | cons s rest ih => exact Submonoid.mul_mem _ ih (s.toUnitary_mem hU)

/-- Operational black-box quantum query circuit parameterized BEFORE seeing the unknown
    state-preparation unitary `U_prep`. Runs `stepOps` from `|0⟩_work ⊗ |0⟩_data`, measures in the
    computational basis (`stdBasisPOVM`), and applies classical post-processing `decode`. -/
structure StatePrepQueryProgram (n : ℕ) (Out : Type) : Type where
  /-- Number of ancilla/work qubits alongside the `n`-qubit data register. -/
  workQubits : ℕ
  /-- Fixed list of known unitaries and black-box `U_prep` / `U_prep†` (possibly controlled) calls. -/
  stepOps : List (QueryStep n workQubits)
  /-- Classical decoder mapping computational-basis measurement outcomes to `Out`. -/
  decode : QubitVec workQubits × QubitVec n → Out

/-- Exact operational query count: number of black-box `U_prep` / `U_prep†` calls in `stepOps`. -/
def StatePrepQueryProgram.queryCount {n : ℕ} {Out : Type}
    (prog : StatePrepQueryProgram n Out) : ℕ :=
  (prog.stepOps.filter QueryStep.isQuery).length

/-- Exact final pure quantum state produced by running `prog` with black-box unitary `U_prep`
    from the computational all-zero state `|0⟩_work ⊗ |0⟩_data`. -/
def StatePrepQueryProgram.evalKet {n : ℕ} {Out : Type}
    (prog : StatePrepQueryProgram n Out)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    Ket (QubitVec prog.workQubits × QubitVec n) :=
  unitaryMulKet (QueryStep.evalUnitary prog.stepOps U_prep)
    (QueryStep.evalUnitary_mem prog.stepOps hU)
    (ketTensor (stdBasisKet (QubitVec prog.workQubits) 0) (stdBasisKet (QubitVec n) 0))

/-- Exact Born-rule measurement law produced by running `prog` with `U_prep` and measuring the
    joint `(workQubits + n)`-qubit register in the computational basis `stdBasisPOVM`. -/
def StatePrepQueryProgram.runLaw {n : ℕ} {Out : Type}
    (prog : StatePrepQueryProgram n Out)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ProbDistribution (QubitVec prog.workQubits × QubitVec n) :=
  (stdBasisPOVM (QubitVec prog.workQubits × QubitVec n)).measure
    (MState.pure (prog.evalKet U_prep hU))

lemma StatePrepQueryProgram.runLaw_apply {n : ℕ} {Out : Type}
    (prog : StatePrepQueryProgram n Out)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (z : QubitVec prog.workQubits × QubitVec n) :
    (prog.runLaw U_prep hU z : ℝ) = ‖(prog.evalKet U_prep hU).vec z‖ ^ 2 :=
  stdBasisPOVM_measure_pure (prog.evalKet U_prep hU) z

/-- Post-compose the classical decoder of a `StatePrepQueryProgram` without changing the quantum
    circuit, `workQubits`, `queryCount`, `evalKet`, or `runLaw`. -/
def StatePrepQueryProgram.mapDecode {n : ℕ} {Out Out' : Type}
    (f : Out → Out') (prog : StatePrepQueryProgram n Out) :
    StatePrepQueryProgram n Out' where
  workQubits := prog.workQubits
  stepOps := prog.stepOps
  decode := fun z => f (prog.decode z)

lemma StatePrepQueryProgram.mapDecode_queryCount {n : ℕ} {Out Out' : Type}
    (f : Out → Out') (prog : StatePrepQueryProgram n Out) :
    (prog.mapDecode f).queryCount = prog.queryCount := rfl

lemma StatePrepQueryProgram.mapDecode_runLaw {n : ℕ} {Out Out' : Type}
    (f : Out → Out') (prog : StatePrepQueryProgram n Out)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    (prog.mapDecode f).runLaw U_prep hU = prog.runLaw U_prep hU := rfl

/-- **Zero-query blindness (`evalKet`):** any `StatePrepQueryProgram` with `prog.queryCount = 0`
    produces the exact same final state for EVERY state-preparation unitary `U_prep`. -/
theorem StatePrepQueryProgram.evalKet_eq_of_queryCount_zero {n : ℕ} {Out : Type}
    (prog : StatePrepQueryProgram n Out) (hq0 : prog.queryCount = 0)
    (U₁ U₂ : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    prog.evalKet U₁ hU₁ = prog.evalKet U₂ hU₂ := by
  have hsteps : ∀ steps : List (QueryStep n prog.workQubits),
      (steps.filter QueryStep.isQuery).length = 0 →
      QueryStep.evalUnitary steps U₁ = QueryStep.evalUnitary steps U₂ := by
    intro steps
    induction steps with
    | nil => intro _; rfl
    | cons s rest ih =>
      intro hlen
      cases s with
      | localUnitary V hV =>
        simp only [List.filter, QueryStep.isQuery] at hlen
        simp only [QueryStep.evalUnitary, QueryStep.toUnitary, ih hlen]
      | callU => simp [List.filter, QueryStep.isQuery] at hlen
      | callUAdj => simp [List.filter, QueryStep.isQuery] at hlen
      | callCtrlU _ => simp [List.filter, QueryStep.isQuery] at hlen
      | callCtrlUAdj _ => simp [List.filter, QueryStep.isQuery] at hlen
  have hmat := hsteps prog.stepOps hq0
  cases prog
  ext z
  simp [StatePrepQueryProgram.evalKet, unitaryMulKet, hmat]

/-- **Zero-query blindness (`runLaw`):** a `0`-query `StatePrepQueryProgram` induces the exact
    same output distribution on all state-preparation unitaries `U_prep`. -/
theorem StatePrepQueryProgram.runLaw_eq_of_queryCount_zero {n : ℕ} {Out : Type}
    (prog : StatePrepQueryProgram n Out) (hq0 : prog.queryCount = 0)
    (U₁ U₂ : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    prog.runLaw U₁ hU₁ = prog.runLaw U₂ hU₂ := by
  simp only [StatePrepQueryProgram.runLaw, prog.evalKet_eq_of_queryCount_zero hq0 U₁ U₂ hU₁ hU₂]

/-- **Zero-query impossibility for distinguishing unitaries:** if a `StatePrepQueryProgram`
    accepts disjoint events `E₁, E₂` with probabilities `> 1/2` and `≥ 1/2` on `U₁` and `U₂`,
    it MUST make at least `1` operational query (`1 ≤ prog.queryCount`). -/
theorem StatePrepQueryProgram.queryCount_pos_of_separate {n : ℕ} {Out : Type}
    (prog : StatePrepQueryProgram n Out)
    (U₁ U₂ : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (E₁ E₂ : Out → Prop) [DecidablePred (fun z => E₁ (prog.decode z))]
    [DecidablePred (fun z => E₂ (prog.decode z))]
    (hdisj : ∀ y, ¬ (E₁ y ∧ E₂ y))
    (h1 : 1 / 2 < probEvent (prog.runLaw U₁ hU₁) (fun z => E₁ (prog.decode z)))
    (h2 : 1 / 2 ≤ probEvent (prog.runLaw U₂ hU₂) (fun z => E₂ (prog.decode z))) :
    1 ≤ prog.queryCount := by
  by_contra hlt
  have hq0 : prog.queryCount = 0 := by omega
  have hlaw : prog.runLaw U₂ hU₂ = prog.runLaw U₁ hU₁ :=
    prog.runLaw_eq_of_queryCount_zero hq0 U₂ U₁ hU₂ hU₁
  rw [hlaw] at h2
  have hsub : probEvent (prog.runLaw U₁ hU₁) (fun z => E₂ (prog.decode z)) ≤
      probEvent (prog.runLaw U₁ hU₁) (fun z => ¬ E₁ (prog.decode z)) :=
    probEvent_mono _ fun z hz he1 => hdisj (prog.decode z) ⟨he1, hz⟩
  rw [probEvent_compl] at hsub
  linarith

end QueryCircuitModel

/-! ## Section 2: Explicit Householder State Preparation & `OperationalCoherentGradSpec` -/

section OperationalSpec

lemma stdBasisKet_eq_basisKet {α : Type} [Fintype α] [DecidableEq α] (x : α) :
    stdBasisKet α x = basisKet x := by
  ext y
  change (stdBasisKet α x).vec y = (basisKet x).vec y
  simp [stdBasisKet, basisKet, basisVec, eq_comm]

/-- Explicit Householder unitary `U_prep` preparing any pure state `ψ : Ket (QubitVec n)`
    from the computational vacuum `|0^n⟩`:
    choose unimodular phase `α` with `star α * ψ_0 = -‖ψ_0‖ ≤ 0`, set `v = α |0^n⟩ - |ψ⟩`
    (so `‖v‖^2 = 2 + 2‖ψ_0‖ ≥ 2 > 0`), and take `U_prep = α • (I - (2 / ‖v‖^2) |v⟩⟨v|)`. -/
def statePrepUnitaryOfKet {n : ℕ} (ψ : Ket (QubitVec n)) :
    Matrix (QubitVec n) (QubitVec n) ℂ :=
  let c : ℂ := ψ.vec 0
  let α : ℂ := if c = 0 then 1 else -(c / (‖c‖ : ℂ))
  let e₀ : QubitVec n → ℂ := (stdBasisKet (QubitVec n) 0).vec
  let v : QubitVec n → ℂ := fun x => α * e₀ x - ψ.vec x
  let nv : ℝ := 2 + 2 * ‖c‖
  α • (1 - ((2 / nv : ℝ) : ℂ) • Matrix.vecMulVec v (star v))

private lemma statePrep_phase_props {n : ℕ} (ψ : Ket (QubitVec n)) :
    let c : ℂ := ψ.vec 0
    let α : ℂ := if c = 0 then 1 else -(c / (‖c‖ : ℂ))
    star α * α = 1 ∧ star α * c = -((‖c‖ : ℝ) : ℂ) ∧ α * star c = -((‖c‖ : ℝ) : ℂ) := by
  intro c α
  by_cases hc : c = 0
  · simp [α, hc]
  · have hnc : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    have hnc_c : ((‖c‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnc
    have hmul : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hα : α = -(c / (‖c‖ : ℂ)) := ite_eq_right hc
    have h2 : star α * c = -((‖c‖ : ℝ) : ℂ) := by
      rw [hα, star_neg, star_div₀, Complex.star_def, Complex.conj_ofReal, neg_mul, div_mul_eq_mul_div,
        ← Complex.star_def, hmul]
      have hsq : ((‖c‖ ^ 2 : ℝ) : ℂ) = ((‖c‖ : ℝ) : ℂ) * ((‖c‖ : ℝ) : ℂ) := by push_cast; ring
      rw [hsq, mul_div_cancel_right₀ _ hnc_c]
    refine ⟨?_, h2, ?_⟩
    · rw [hα, star_neg, star_div₀, Complex.star_def, Complex.conj_ofReal, neg_mul_neg]
      rw [div_mul_div_comm, ← Complex.star_def, hmul]
      have hsq : ((‖c‖ : ℝ) : ℂ) * ((‖c‖ : ℝ) : ℂ) = ((‖c‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsq, div_self (by rw [← hsq]; exact mul_ne_zero hnc_c hnc_c)]
    · have h := congrArg star h2
      rw [star_mul, star_star, star_neg, Complex.star_def, Complex.conj_ofReal, mul_comm] at h
      exact h

lemma statePrepUnitaryOfKet_mem {n : ℕ} (ψ : Ket (QubitVec n)) :
    statePrepUnitaryOfKet ψ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
  let c : ℂ := ψ.vec 0
  let α : ℂ := if c = 0 then 1 else -(c / (‖c‖ : ℂ))
  let e₀ : QubitVec n → ℂ := (stdBasisKet (QubitVec n) 0).vec
  let v : QubitVec n → ℂ := fun x => α * e₀ x - ψ.vec x
  let nv : ℝ := 2 + 2 * ‖c‖
  have hph := statePrep_phase_props ψ
  have hnv_pos : 0 < nv := by dsimp only [nv]; positivity
  have hnv_ne : (nv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnv_pos.ne'
  have hv_inner : vecInner v v = (nv : ℂ) := by
    have he0_norm : ∑ x : QubitVec n, star (e₀ x) * e₀ x = 1 := by
      rw [Finset.sum_eq_single (0 : QubitVec n)]
      · simp [e₀, stdBasisKet]
      · intro x _ hx; simp [e₀, stdBasisKet, hx]
      · simp
    have hψ_norm : ∑ x : QubitVec n, star (ψ.vec x) * ψ.vec x = 1 := by
      have h2 : ∀ x : QubitVec n, star (ψ.vec x) * ψ.vec x = (Complex.normSq (ψ x) : ℂ) := fun x => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]; rfl
      simp_rw [h2, ← Complex.ofReal_sum]
      exact congrArg Complex.ofReal ψ.normalized
    have hcross : ∑ x : QubitVec n, star (e₀ x) * ψ.vec x = c := by
      rw [Finset.sum_eq_single (0 : QubitVec n)]
      · simp [e₀, stdBasisKet, c]
      · intro x _ hx; simp [e₀, stdBasisKet, hx]
      · simp
    have hcross' : ∑ x : QubitVec n, star (ψ.vec x) * e₀ x = star c := by
      rw [Finset.sum_eq_single (0 : QubitVec n)]
      · simp [e₀, stdBasisKet, c]
      · intro x _ hx; simp [e₀, stdBasisKet, hx]
      · simp
    have hsum : vecInner v v =
        (star α * α) * (∑ x, star (e₀ x) * e₀ x) -
        (star α) * (∑ x, star (e₀ x) * ψ.vec x) -
        α * (∑ x, star (ψ.vec x) * e₀ x) +
        (∑ x, star (ψ.vec x) * ψ.vec x) := by
      simp only [vecInner, v, star_sub, star_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsum, he0_norm, hψ_norm, hcross, hcross', hph.1, mul_one, hph.2.1, hph.2.2]
    dsimp only [nv]; push_cast; ring
  let P : Matrix (QubitVec n) (QubitVec n) ℂ := Matrix.vecMulVec v (star v)
  have hP_herm : Pᴴ = P := by
    ext x y; simp [P, Matrix.vecMulVec_apply, mul_comm]
  have hP_sq : P * P = (nv : ℂ) • P := by
    ext x y
    simp only [Matrix.mul_apply, P, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.star_apply]
    have : ∑ z : QubitVec n, v x * star (v z) * (v z * star (v y)) =
        (∑ z : QubitVec n, star (v z) * v z) * (v x * star (v y)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => by ring
    rw [this, show (∑ z : QubitVec n, star (v z) * v z) = vecInner v v from rfl, hv_inner]
  let R : Matrix (QubitVec n) (QubitVec n) ℂ := 1 - ((2 / nv : ℝ) : ℂ) • P
  have hR_herm : Rᴴ = R := by
    dsimp only [R]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hP_herm,
      Complex.star_def, Complex.conj_ofReal]
  have hR_sq : R * R = 1 := by
    dsimp only [R]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hP_sq, smul_smul, smul_smul]
    have hcoeff : ((2 / nv : ℝ) : ℂ) * ((2 / nv : ℝ) : ℂ) * (nv : ℂ) =
        ((2 / nv : ℝ) : ℂ) + ((2 / nv : ℝ) : ℂ) := by
      push_cast; field_simp [hnv_ne]; ring
    rw [hcoeff, add_smul]
    abel
  rw [Matrix.mem_unitaryGroup_iff']
  change (α • R)ᴴ * (α • R) = 1
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hph.1, one_smul, hR_herm, hR_sq]

lemma statePrepUnitaryOfKet_apply_zero {n : ℕ} (ψ : Ket (QubitVec n)) :
    unitaryMulKet (statePrepUnitaryOfKet ψ) (statePrepUnitaryOfKet_mem ψ)
      (stdBasisKet (QubitVec n) 0) = ψ := by
  let c : ℂ := ψ.vec 0
  let α : ℂ := if c = 0 then 1 else -(c / (‖c‖ : ℂ))
  let e₀ : QubitVec n → ℂ := (stdBasisKet (QubitVec n) 0).vec
  let v : QubitVec n → ℂ := fun x => α * e₀ x - ψ.vec x
  let nv : ℝ := 2 + 2 * ‖c‖
  have hph := statePrep_phase_props ψ
  have hnv_pos : 0 < nv := by dsimp only [nv]; positivity
  have hnv_ne : (nv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnv_pos.ne'
  ext x
  change (statePrepUnitaryOfKet ψ *ᵥ e₀) x = ψ.vec x
  have hdot : (Matrix.vecMulVec v (star v) *ᵥ e₀) x = v x * star (v 0) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [Finset.sum_eq_single (0 : QubitVec n)]
    · simp [e₀, stdBasisKet]
    · intro y _ hy; simp [e₀, stdBasisKet, hy]
    · simp
  have hmul : (statePrepUnitaryOfKet ψ *ᵥ e₀) x =
      α * (e₀ x - ((2 / nv : ℝ) : ℂ) * (v x * star (v 0))) := by
    change ((α • (1 - ((2 / nv : ℝ) : ℂ) • Matrix.vecMulVec v (star v))) *ᵥ e₀) x = _
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hdot]
  rw [hmul]
  have hv0 : star (v 0) = star α - star c := by
    simp [v, e₀, stdBasisKet, c]
  have hα_sv0 : α * star (v 0) = ((nv / 2 : ℝ) : ℂ) := by
    rw [hv0, mul_sub, mul_comm α (star α), hph.1, hph.2.2]
    dsimp only [nv]; push_cast; ring
  have hcancel : α * (((2 / nv : ℝ) : ℂ) * (v x * star (v 0))) = v x := by
    calc α * (((2 / nv : ℝ) : ℂ) * (v x * star (v 0)))
        = ((2 / nv : ℝ) : ℂ) * (α * star (v 0)) * v x := by ring
      _ = ((2 / nv : ℝ) : ℂ) * ((nv / 2 : ℝ) : ℂ) * v x := by rw [hα_sv0]
      _ = 1 * v x := by
          congr 1; push_cast; field_simp [hnv_ne]
      _ = v x := one_mul _
  calc α * (e₀ x - ((2 / nv : ℝ) : ℂ) * (v x * star (v 0)))
      = α * e₀ x - α * (((2 / nv : ℝ) : ℂ) * (v x * star (v 0))) := mul_sub _ _ _
    _ = α * e₀ x - v x := by rw [hcancel]
    _ = ψ.vec x := by dsimp only [v]; ring

/-- **Operational Coherent Gradient Estimation Specification (`[Huggins22, SI Thm. 2 & Thm. 6]`,
    `app_extensions.tex:389–398`):**
    Upgrades `CoherentGradOracleSpec` to a genuine black-box quantum query circuit model:
    - Quantifies over `(n, M, G, μ, hG, hμ, ε, hε)` FIRST;
    - Exhibits ONE state-independent `prog : StatePrepQueryProgram n (Fin M → ℝ)` whose exact
      operational query count obeys
      `prog.queryCount ≤ constC * (‖μ‖_2 / ε) * (paperLog (max 2 (M * (1 + ‖μ‖_2 / ε)))) ^ logExp`;
    - THEN quantifies over EVERY unknown state-preparation unitary
      `U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ` preparing `ψ = U_prep |0^n⟩`, guaranteeing
      Born-rule probability `≥ 2 / 3` of simultaneous `≤ ε` error on all `M` expectations.
    Unlike `CoherentGradOracleSpec`, `Q = 0` cheating is mathematically impossible (certified by
    `StatePrepQueryProgram.runLaw_eq_of_queryCount_zero` and `queryCount_pos_of_separate`).
    Never postulated as an `axiom`. -/
structure OperationalCoherentGradSpec : Type 1 where
  /-- Polylogarithmic exponent in `M` and `‖μ‖_2 / ε`. -/
  logExp : ℕ
  /-- Universal constant prefactor in the operational query bound. -/
  constC : ℝ
  constC_pos : 0 < constC
  /-- Given `n` qubits, `M` known Hermitian observables `G : Fin M → HermitianMat (QubitVec n) ℂ`
      with operator-norm bounds `‖(G j).mat‖ ≤ μ j` (`0 ≤ μ j`), and accuracy `ε > 0`,
      there exists ONE state-independent black-box `StatePrepQueryProgram n (Fin M → ℝ)` with
      operational query count `Õ(‖μ‖_2 / ε)` that simultaneously estimates every
      `(MState.pure (U_prep |0^n⟩)).exp_val (G j)` within `ε` with probability `≥ 2 / 3`
      for EVERY state-preparation unitary `U_prep`. -/
  estimate : ∀ (n M : ℕ) (G : Fin M → HermitianMat (QubitVec n) ℂ) (μ : Fin M → ℝ)
    (_hG : ∀ j : Fin M, ‖(G j).mat‖ ≤ μ j)
    (_hμ : ∀ j : Fin M, 0 ≤ μ j)
    (ε : ℝ) (_hε : 0 < ε),
    ∃ prog : StatePrepQueryProgram n (Fin M → ℝ),
      let muL2 := Real.sqrt (∑ j : Fin M, (μ j) ^ 2)
      (prog.queryCount : ℝ) ≤ constC * (muL2 / ε) *
        (paperLog (max 2 ((M : ℝ) * (1 + muL2 / ε)))) ^ logExp ∧
      ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
        (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_prep hU) (fun z =>
          ∀ j : Fin M, |prog.decode z j - (MState.pure ψ).exp_val (G j)| ≤ ε)

/-- Scaled-observable specialization of `OperationalCoherentGradSpec`: given unit-norm
    observables `‖(O j).mat‖ ≤ 1` and weights `μ j ≥ 0`, estimates `μ j * ⟨O j⟩_ψ` with
    one state-independent `StatePrepQueryProgram`. -/
lemma OperationalCoherentGradSpec.estimateNormalized (coh : OperationalCoherentGradSpec)
    (n M : ℕ) (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ j : Fin M, ‖(O j).mat‖ ≤ 1)
    (μ : Fin M → ℝ) (hμ : ∀ j : Fin M, 0 ≤ μ j) (ε : ℝ) (hε : 0 < ε) :
    ∃ prog : StatePrepQueryProgram n (Fin M → ℝ),
      let muL2 := Real.sqrt (∑ j : Fin M, (μ j) ^ 2)
      (prog.queryCount : ℝ) ≤ coh.constC * (muL2 / ε) *
        (paperLog (max 2 ((M : ℝ) * (1 + muL2 / ε)))) ^ coh.logExp ∧
      ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
        (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_prep hU) (fun z =>
          ∀ j : Fin M, |prog.decode z j - μ j * (MState.pure ψ).exp_val (O j)| ≤ ε) := by
  let G : Fin M → HermitianMat (QubitVec n) ℂ := fun j => μ j • O j
  have hG : ∀ j : Fin M, ‖(G j).mat‖ ≤ μ j := fun j => by
    change ‖((μ j : ℂ) • (O j).mat)‖ ≤ μ j
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ j)]
    calc μ j * ‖(O j).mat‖ ≤ μ j * 1 := mul_le_mul_of_nonneg_left (hO j) (hμ j)
      _ = μ j := mul_one _
  rcases coh.estimate n M G μ hG hμ ε hε with ⟨prog, hQ, hacc⟩
  refine ⟨prog, hQ, fun U_prep hU => ?_⟩
  refine (hacc U_prep hU).trans (probEvent_mono _ fun z hz j => ?_)
  have hj := hz j
  have hexp : (MState.pure (unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0))).exp_val (G j) =
      μ j * (MState.pure (unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0))).exp_val (O j) := by
    simp [G, MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
  rwa [hexp] at hj

end OperationalSpec

/-! ## Section 3: Exact Adversary Bridge — Operational Query Lower Bound on `StatePrepQueryProgram` -/

section OperationalAdversaryBridge

/-- Single-state reflection unitary `R_ψ = I - (|vac⟩ - |ψ⟩)(⟨vac| - ⟨ψ|)` mapping `|vac⟩ ↦ |ψ⟩`
    whenever `⟨vac | ψ⟩ = 0` (`app_extensions.tex:449`). -/
def singleStateReflection {n : ℕ} (vac ψ : Ket (QubitVec n)) :
    Matrix (QubitVec n) (QubitVec n) ℂ :=
  1 - Matrix.vecMulVec (vac.vec - ψ.vec) (star (vac.vec - ψ.vec))

lemma singleStateReflection_hermitian {n : ℕ} (vac ψ : Ket (QubitVec n)) :
    (singleStateReflection vac ψ)ᴴ = singleStateReflection vac ψ := by
  ext x y
  simp [singleStateReflection, Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]

lemma singleStateReflection_mem_unitary {n : ℕ} {vac ψ : Ket (QubitVec n)}
    (horth : vecInner vac.vec ψ.vec = 0) :
    singleStateReflection vac ψ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
  let v : QubitVec n → ℂ := vac.vec - ψ.vec
  have hv_inner : vecInner v v = 2 := by
    have h1 : vecInner vac.vec vac.vec = 1 := by
      have h2 : ∀ x, star (vac.vec x) * vac.vec x = (Complex.normSq (vac x) : ℂ) := fun x => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]; rfl
      simp only [vecInner]; simp_rw [h2, ← Complex.ofReal_sum]; exact congrArg Complex.ofReal vac.normalized
    have h2 : vecInner ψ.vec ψ.vec = 1 := by
      have h3 : ∀ x, star (ψ.vec x) * ψ.vec x = (Complex.normSq (ψ x) : ℂ) := fun x => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]; rfl
      simp only [vecInner]; simp_rw [h3, ← Complex.ofReal_sum]; exact congrArg Complex.ofReal ψ.normalized
    have horth' : vecInner ψ.vec vac.vec = 0 := by
      have h := congrArg star horth
      rw [star_zero] at h
      rw [← h, vecInner, vecInner, star_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [star_mul, star_star, mul_comm]
    have hexp : vecInner v v =
        vecInner vac.vec vac.vec - vecInner vac.vec ψ.vec - vecInner ψ.vec vac.vec + vecInner ψ.vec ψ.vec := by
      simp only [vecInner, v, Pi.sub_apply, star_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hexp, h1, h2, horth, horth']; ring
  let P : Matrix (QubitVec n) (QubitVec n) ℂ := Matrix.vecMulVec v (star v)
  have hP_sq : P * P = (2 : ℂ) • P := by
    ext x y
    simp only [Matrix.mul_apply, P, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply]
    have : ∑ z : QubitVec n, v x * star (v z) * (v z * star (v y)) =
        (∑ z : QubitVec n, star (v z) * v z) * (v x * star (v y)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => by ring
    rw [this, show (∑ z : QubitVec n, star (v z) * v z) = vecInner v v from rfl, hv_inner]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, singleStateReflection_hermitian]
  change (1 - P) * (1 - P) = 1
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
    hP_sq, two_smul]
  abel

lemma singleStateReflection_apply_vac {n : ℕ} {vac ψ : Ket (QubitVec n)}
    (horth : vecInner vac.vec ψ.vec = 0) :
    unitaryMulKet (singleStateReflection vac ψ) (singleStateReflection_mem_unitary horth) vac = ψ := by
  let v : QubitVec n → ℂ := vac.vec - ψ.vec
  have h1 : vecInner vac.vec vac.vec = 1 := by
    have h2 : ∀ x, star (vac.vec x) * vac.vec x = (Complex.normSq (vac x) : ℂ) := fun x => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]; rfl
    simp only [vecInner]; simp_rw [h2, ← Complex.ofReal_sum]; exact congrArg Complex.ofReal vac.normalized
  have horth' : vecInner ψ.vec vac.vec = 0 := by
    have h := congrArg star horth
    rw [star_zero] at h
    rw [← h, vecInner, vecInner, star_sum]
    refine Finset.sum_congr rfl fun x _ => by rw [star_mul, star_star, mul_comm]
  have hv_vac : vecInner v vac.vec = 1 := by
    have hexp : vecInner v vac.vec = vecInner vac.vec vac.vec - vecInner ψ.vec vac.vec := by
      simp only [vecInner, v, Pi.sub_apply, star_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hexp, h1, horth', sub_zero]
  ext x
  change ((1 - Matrix.vecMulVec v (star v)) *ᵥ vac.vec) x = ψ.vec x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  have hdot : (Matrix.vecMulVec v (star v) *ᵥ vac.vec) x = v x * vecInner v vac.vec := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, vecInner,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hdot, hv_vac, mul_one]
  dsimp only [v, Pi.sub_apply]; ring

lemma advOracleU_apply_eq_singleStateReflection {n k : ℕ}
    (vac : Ket (QubitVec n)) (ψ : QubitVec k → Ket (QubitVec n))
    (s₁ s₂ : QubitVec k) (x₁ x₂ : QubitVec n) :
    advOracleU vac ψ (s₁, x₁) (s₂, x₂) =
      if s₁ = s₂ then singleStateReflection vac (ψ s₁) x₁ x₂ else 0 := by
  simp only [advOracleU, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
    advIsoV, Matrix.conjTranspose_apply, Matrix.of_apply, Prod.mk.injEq,
    singleStateReflection, Matrix.vecMulVec_apply, Pi.star_apply, Pi.sub_apply]
  by_cases hs : s₁ = s₂
  · subst hs
    simp only [↓reduceIte, true_and]
    rw [Finset.sum_eq_single s₁]
    · simp
    · intro s _ hs'; simp [Ne.symm hs']
    · simp
  · simp only [hs, false_and, ↓reduceIte, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases h1 : s₁ = s
    · subst h1; simp [Ne.symm hs]
    · simp [h1]

/-- Swap the factor order `(w × d) ↔ (d × w)` of a matrix. -/
private def swapMat {w d : Type} [Fintype w] [DecidableEq w] [Fintype d] [DecidableEq d]
    (U : Matrix (w × d) (w × d) ℂ) : Matrix (d × w) (d × w) ℂ :=
  Matrix.of fun p q => U (p.2, p.1) (q.2, q.1)

private lemma swapMat_mem_unitary {w d : Type} [Fintype w] [DecidableEq w] [Fintype d] [DecidableEq d]
    {U : Matrix (w × d) (w × d) ℂ} (hU : U ∈ Matrix.unitaryGroup (w × d) ℂ) :
    swapMat U ∈ Matrix.unitaryGroup (d × w) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU ⊢
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  have hent := congrFun (congrFun hU (y₁, x₁)) (y₂, x₂)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
    Fintype.sum_prod_type] at hent ⊢
  simp only [swapMat, Matrix.of_apply]
  rw [Finset.sum_comm]
  simpa only [and_comm] using hent

/-- Multiply the final local unitary `Vloc (Fin.last Q)` of `advCircuitUnitary Q O Vloc` on the
    left by `U_sw`, multiplying the entire circuit unitary on the left by `I_k ⊗ U_sw`. -/
private lemma advCircuitUnitary_mul_last {k : ℕ} {d w : Type}
    [Fintype d] [DecidableEq d] [Fintype w] [DecidableEq w]
    (Q : ℕ) (O : Fin Q → Matrix (QubitVec k × (d × w)) (QubitVec k × (d × w)) ℂ)
    (Vloc : Fin (Q + 1) → Matrix (d × w) (d × w) ℂ)
    (U_sw : Matrix (d × w) (d × w) ℂ) :
    advCircuitUnitary Q O (Fin.lastCases (U_sw * Vloc (Fin.last Q)) (fun t => Vloc t.castSucc)) =
      ((1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ U_sw) * advCircuitUnitary Q O Vloc := by
  cases Q with
  | zero =>
    simp only [advCircuitUnitary]
    have h0 : Fin.lastCases (U_sw * Vloc (Fin.last 0)) (fun t => Vloc t.castSucc) 0 =
        U_sw * Vloc 0 := Fin.lastCases_last
    rw [h0, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  | succ Q' =>
    simp only [advCircuitUnitary]
    have hlast : Fin.lastCases (U_sw * Vloc (Fin.last (Q' + 1))) (fun t => Vloc t.castSucc)
        (Fin.last (Q' + 1)) = U_sw * Vloc (Fin.last (Q' + 1)) := Fin.lastCases_last
    have hcast : (fun t : Fin (Q' + 1) =>
        Fin.lastCases (U_sw * Vloc (Fin.last (Q' + 1))) (fun t => Vloc t.castSucc) t.castSucc) =
        fun t => Vloc t.castSucc := by
      funext t; exact Fin.lastCases_castSucc t
    rw [hlast, hcast, ← Matrix.mul_assoc ((1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ U_sw),
      ← Matrix.mul_assoc ((1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ U_sw),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Exact compilation of ANY list of `QueryStep`s into an alternating `advCircuitUnitary`
    with `Q = (steps.filter isQuery).length` oracle queries, whose `s`-th slice equals
    `QueryStep.evalUnitary steps (singleStateReflection vac (ψ s))` up to `(w × d) ↔ (d × w)` swap! -/
private lemma steps_compile_to_advCircuit {n w k : ℕ}
    (vac : Ket (QubitVec n)) (ψ : QubitVec k → Ket (QubitVec n))
    (steps : List (QueryStep n w)) :
    ∃ (ctrl : Fin ((steps.filter QueryStep.isQuery).length) → QubitVec w → Bool)
      (Vloc : Fin ((steps.filter QueryStep.isQuery).length + 1) →
        Matrix (QubitVec n × QubitVec w) (QubitVec n × QubitVec w) ℂ),
      (∀ t, Vloc t ∈ Matrix.unitaryGroup (QubitVec n × QubitVec w) ℂ) ∧
      ∀ (s s' : QubitVec k) (x x₀ : QubitVec n) (y y₀ : QubitVec w),
        (advCircuitUnitary (steps.filter QueryStep.isQuery).length
            (fun t => advControlledOracle vac ψ (ctrl t)) Vloc)
          (s', (x, y)) (s, (x₀, y₀)) =
        if s' = s then
          (QueryStep.evalUnitary steps (singleStateReflection vac (ψ s))) (y, x) (y₀, x₀)
        else 0 := by
  induction steps using List.reverseRecOn with
  | nil =>
    refine ⟨Fin.elim0, fun _ => 1, fun _ => Submonoid.one_mem _, ?_⟩
    intro s s' x x₀ y y₀
    simp only [List.filter_nil, List.length_nil, advCircuitUnitary, QueryStep.evalUnitary,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hs : s' = s
    · subst hs; by_cases hx : x = x₀ <;> by_cases hy : y = y₀ <;> simp [hx, hy]
    · simp [hs]
  | append_singleton l step ih =>
    rcases ih with ⟨ctrl, Vloc, hVloc, hslice⟩
    have hquery_step : ∀ (st : QueryStep n w) (c_step : QubitVec w → Bool),
        st.isQuery = true →
        (∀ s, st.toUnitary (singleStateReflection vac (ψ s)) =
          ctrlDataUnitary c_step (singleStateReflection vac (ψ s))) →
        ∃ (ctrl' : Fin (((l ++ [st]).filter QueryStep.isQuery).length) → QubitVec w → Bool)
          (Vloc' : Fin (((l ++ [st]).filter QueryStep.isQuery).length + 1) →
            Matrix (QubitVec n × QubitVec w) (QubitVec n × QubitVec w) ℂ),
          (∀ t, Vloc' t ∈ Matrix.unitaryGroup (QubitVec n × QubitVec w) ℂ) ∧
          ∀ (s s' : QubitVec k) (x x₀ : QubitVec n) (y y₀ : QubitVec w),
            (advCircuitUnitary ((l ++ [st]).filter QueryStep.isQuery).length
                (fun t => advControlledOracle vac ψ (ctrl' t)) Vloc')
              (s', (x, y)) (s, (x₀, y₀)) =
            if s' = s then
              (QueryStep.evalUnitary (l ++ [st]) (singleStateReflection vac (ψ s))) (y, x) (y₀, x₀)
            else 0 := by
      intro st c_step hq hmat_step
      have hlen : ((l ++ [st]).filter QueryStep.isQuery).length =
          (l.filter QueryStep.isQuery).length + 1 := by
        simp [List.filter_append, hq]
      rw [hlen]
      let Q := (l.filter QueryStep.isQuery).length
      let ctrl' : Fin (Q + 1) → QubitVec w → Bool := Fin.snoc ctrl c_step
      let Vloc' : Fin (Q + 2) → Matrix (QubitVec n × QubitVec w) (QubitVec n × QubitVec w) ℂ :=
        Fin.snoc Vloc 1
      have hVloc' : ∀ t, Vloc' t ∈ Matrix.unitaryGroup (QubitVec n × QubitVec w) ℂ := fun t => by
        refine Fin.lastCases ?_ (fun t' => ?_) t
        · simp only [Vloc', Fin.snoc_last]; exact Submonoid.one_mem _
        · simp only [Vloc', Fin.snoc_castSucc]; exact hVloc _
      have hVlast : Vloc' (Fin.last (Q + 1)) = 1 := by simp [Vloc']
      have hVcast : (fun t : Fin (Q + 1) => Vloc' t.castSucc) = Vloc := by funext t; simp [Vloc']
      have hclast : ctrl' (Fin.last Q) = c_step := by simp [ctrl']
      have hccast : ∀ t : Fin Q, ctrl' t.castSucc = ctrl t := fun t => by simp [ctrl']
      refine ⟨ctrl', Vloc', hVloc', ?_⟩
      intro s s' x x₀ y y₀
      change (advCircuitUnitary (Q + 1) (fun t => advControlledOracle vac ψ (ctrl' t)) Vloc')
          (s', (x, y)) (s, (x₀, y₀)) = _
      simp only [advCircuitUnitary, hVlast, hVcast, hclast, hccast,
        Matrix.one_kronecker_one, Matrix.one_mul, QueryStep.evalUnitary_append,
        QueryStep.evalUnitary, hmat_step s]
      simp only [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single s']
      · by_cases hs : s' = s
        · subst hs
          simp only [↓reduceIte]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun x₁ _ => ?_
          rw [hslice s' s' x₁ x₀ y₁ y₀]
          simp only [↓reduceIte, advControlledOracle, ctrlDataUnitary, Matrix.of_apply,
            advOracleU_apply_eq_singleStateReflection]
          by_cases hy : y = y₁ <;> cases c_step y <;> simp [hy]
        · simp only [hs, ↓reduceIte]
          refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun y₁ _ => ?_
          rw [hslice s s' x₁ x₀ y₁ y₀]; simp [hs]
      · intro s₁ _ hs₁
        refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun y₁ _ => ?_
        have hzero : advControlledOracle vac ψ c_step (s', (x, y)) (s₁, (x₁, y₁)) = 0 := by
          simp only [advControlledOracle, Matrix.of_apply, advOracleU_apply_eq_singleStateReflection,
            Ne.symm hs₁, ↓reduceIte, false_and, ite_self]
        rw [hzero, zero_mul]
      · simp
    cases step with
    | localUnitary U hU =>
      have hlen : ((l ++ [QueryStep.localUnitary U hU]).filter QueryStep.isQuery).length =
          (l.filter QueryStep.isQuery).length := by
        simp [List.filter_append, QueryStep.isQuery]
      rw [hlen]
      let Q := (l.filter QueryStep.isQuery).length
      let U_sw := swapMat U
      have hU_sw : U_sw ∈ Matrix.unitaryGroup (QubitVec n × QubitVec w) ℂ := swapMat_mem_unitary hU
      let Vloc' : Fin (Q + 1) → Matrix (QubitVec n × QubitVec w) (QubitVec n × QubitVec w) ℂ :=
        Fin.lastCases (U_sw * Vloc (Fin.last Q)) (fun t => Vloc t.castSucc)
      have hVloc' : ∀ t, Vloc' t ∈ Matrix.unitaryGroup (QubitVec n × QubitVec w) ℂ := by
        intro t
        refine Fin.lastCases ?_ (fun t' => ?_) t
        · simp only [Vloc', Fin.lastCases_last]; exact Submonoid.mul_mem _ hU_sw (hVloc _)
        · simp only [Vloc', Fin.lastCases_castSucc]; exact hVloc _
      refine ⟨ctrl, Vloc', hVloc', ?_⟩
      intro s s' x x₀ y y₀
      rw [advCircuitUnitary_mul_last, QueryStep.evalUnitary_append]
      simp only [QueryStep.evalUnitary, Matrix.one_mul, QueryStep.toUnitary,
        Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single s']
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
        by_cases hs : s' = s
        · subst hs
          simp only [↓reduceIte]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun x₁ _ => ?_
          rw [hslice s' s' x₁ x₀ y₁ y₀]
          simp [U_sw, swapMat]
        · simp only [hs, ↓reduceIte]
          refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun y₁ _ => ?_
          rw [hslice s s' x₁ x₀ y₁ y₀]
          simp [hs]
      · intro s₁ _ hs₁
        refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun y₁ _ => ?_
        simp [Matrix.kroneckerMap_apply, Ne.symm hs₁]
      · simp
    | callU => exact hquery_step .callU (fun _ => true) rfl (fun _ => (ctrlDataUnitary_true _).symm)
    | callUAdj => exact hquery_step .callUAdj (fun _ => true) rfl (fun _ => by
        simp only [QueryStep.toUnitary, singleStateReflection_hermitian]
        exact (ctrlDataUnitary_true _).symm)
    | callCtrlU c => exact hquery_step (.callCtrlU c) c rfl (fun _ => rfl)
    | callCtrlUAdj c => exact hquery_step (.callCtrlUAdj c) c rfl (fun _ => by
        simp only [QueryStep.toUnitary, singleStateReflection_hermitian])

/-- Diagonal `±1` sign-readout observable `B_e` on `QubitVec n × QubitVec prog.workQubits`
    extracting `sgn(prog.decode (y, x) e)` (`app_extensions.tex:438`). -/
def progSignObs {n : ℕ} (prog : StatePrepQueryProgram n (FullExcPool n → ℝ))
    (e : FullExcPool n) :
    HermitianMat (QubitVec n × QubitVec prog.workQubits) ℂ :=
  ⟨Matrix.diagonal (fun p : QubitVec n × QubitVec prog.workQubits =>
      if 0 ≤ prog.decode (p.2, p.1) e then (1 : ℂ) else -1), by
    change (Matrix.diagonal _ : Matrix _ _ ℂ)ᴴ = Matrix.diagonal _
    rw [Matrix.diagonal_conjTranspose]
    congr 1; funext p
    by_cases h : 0 ≤ prog.decode (p.2, p.1) e <;> simp [h]⟩

lemma progSignObs_norm_le_one {n : ℕ} (prog : StatePrepQueryProgram n (FullExcPool n → ℝ))
    (e : FullExcPool n) : ‖(progSignObs prog e).mat‖ ≤ 1 := by
  have hu : (progSignObs prog e).mat ∈ Matrix.unitaryGroup (QubitVec n × QubitVec prog.workQubits) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    change (Matrix.diagonal _ : Matrix _ _ ℂ)ᴴ * Matrix.diagonal _ = 1
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; funext p
    by_cases h : 0 ≤ prog.decode (p.2, p.1) e <;> simp [h]
  exact unitary_l2_opNorm_le_one hu

private lemma pauliZ_entry {k : ℕ} (j : Fin k) (s t : QubitVec k) :
    pauliMat (singleQubitPauli j .Z) s t = if s = t then (qSign (s j) : ℂ) else 0 := by
  have h := congrFun (singleQubitPauli_Z_mulVec_basis j t) s
  simp only [Matrix.mulVec, dotProduct, basisVec, Pi.smul_apply, smul_eq_mul] at h
  rw [Finset.sum_eq_single t] at h
  · simp only [↓reduceIte, mul_one] at h
    rw [h]
    by_cases hst : s = t
    · subst hst; simp
    · simp [hst]
  · intro u _ hu; simp [hu]
  · simp

/-- Explicit `2^k`-state reflection preparation oracle family `U_s = R_{ψ_s}` for Proposition L.2
    mapping `|0^n⟩ ↦ |ψ_s⟩` (`app_extensions.tex:449`). -/
def varFamPrepUnitary (n : ℕ) (hn : 4 ≤ n) (k : ℕ) (idxOf : Fin (k + 1) ↪ DoubleIdx n)
    (θ b : ℝ) (hb : 0 < b) (hk_b : (k : ℝ) ≤ b ^ 2) (s : QubitVec k) :
    Matrix (QubitVec n) (QubitVec n) ℂ :=
  singleStateReflection (basisKet (0 : QubitVec n)) (varFamKet n hn k idxOf θ b hb hk_b s)

/-- **Operational Coherent Query Lower Bound Directly on `StatePrepQueryProgram`
    (`prop:gradient-cost`, `app_extensions.tex:125–141, 435–464`):**
    For `n ≥ 6`, `0 < lamH`, `ε / 2 < d ≤ lamH`, and `H_lb = lamH • Z_0`, there exists an explicit
    family of `2^k` reflection state-preparation unitaries `U_s ∈ unitaryGroup (QubitVec n) ℂ`
    preparing pure states `ψ_s = U_s |0^n⟩` with exact variance `Δ_{H_lb}(ψ_s) = d`, such that
    ANY `StatePrepQueryProgram n (FullExcPool n → ℝ)` achieving simultaneous `≤ ε` error across
    `FullExcPool n` with Born-rule probability `≥ 2 / 3` on every `U_s` MUST make at least
    `((1 - √(8/9)) / (40 √2)) * (lamH / ε) * min (d / ε) (n √n)` operational queries! -/
theorem prop_gradient_cost_query_lb_operational
    (n : ℕ) (hn : 6 ≤ n) {lamH d ε : ℝ} (hlam : 0 < lamH)
    (hd_le : d ≤ lamH) (hε : 0 < ε) (hd_gt : ε / 2 < d) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 6) hn
    let L := lamH / ε
    let H_lb : HermitianMat (QubitVec n) ℂ := lamH • pauliHerm (singleQubitPauli ⟨0, hn0⟩ .Z)
    let b : ℝ := max 1 (d / ε)
    let hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let θ : ℝ := Real.arcsin (d / lamH) / 2
    let k : ℕ := min (Fintype.card (DoubleIdx n) - 1) (Nat.floor (b ^ 2))
    ∃ (hk_b : (k : ℝ) ≤ b ^ 2) (idxOf : Fin (k + 1) ↪ DoubleIdx n)
      (hU_s : ∀ s, varFamPrepUnitary n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b s ∈
        Matrix.unitaryGroup (QubitVec n) ℂ),
      let ψ : QubitVec k → Ket (QubitVec n) :=
        fun s => varFamKet n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b s
      let U_s : QubitVec k → Matrix (QubitVec n) (QubitVec n) ℂ :=
        varFamPrepUnitary n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b
      (∀ s, unitaryMulKet (U_s s) (hU_s s) (stdBasisKet (QubitVec n) 0) = ψ s) ∧
      (∀ s, vecNorm ((H_lb.mat - ((MState.pure (ψ s)).exp_val H_lb : ℂ) • 1) *ᵥ (ψ s).vec) = d) ∧
      ∀ (prog : StatePrepQueryProgram n (FullExcPool n → ℝ)),
        (∀ s : QubitVec k,
          (2 / 3 : ℝ) ≤ probEvent (prog.runLaw (U_s s) (hU_s s)) (fun z =>
            ∀ e : FullExcPool n, |prog.decode z e - (MState.pure (ψ s)).exp_val (poolCommOp H_lb e)| ≤ ε)) →
        ((1 - Real.sqrt (8 / 9)) / (40 * Real.sqrt 2)) * L *
          min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ (prog.queryCount : ℝ) := by
  intro hn0 L H_lb b hb θ k
  have hd_pos : 0 < d := lt_trans (by positivity) hd_gt
  have hε_lt : ε < 2 * d := by linarith
  have hcard_cub := card_doubleIdx_ge_cubic n hn
  have hk_r : k + 1 ≤ Fintype.card (DoubleIdx n) := by
    have h1 : k ≤ Fintype.card (DoubleIdx n) - 1 := Nat.min_le_left _ _
    have h2 := hcard_cub.1
    omega
  have hk_b : (k : ℝ) ≤ b ^ 2 := by
    have h1 : (k : ℝ) ≤ (Nat.floor (b ^ 2) : ℝ) := by exact_mod_cast Nat.min_le_right _ _
    exact h1.trans (Nat.floor_le (by positivity))
  -- Lower bound `Real.sqrt k ≥ (1 / 10) * min (d / ε) (n * √n)`.
  have hsqrt_k : (1 / 10 : ℝ) * min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ Real.sqrt (k : ℝ) := by
    set m := min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ))
    have hm0 : 0 ≤ m := le_min (div_nonneg hd_pos.le hε.le) (by positivity)
    have hm_sq_le_k : (m / 10) ^ 2 ≤ (k : ℝ) := by
      have hm_le_d : m ≤ d / ε := min_le_left _ _
      have hm_le_n : m ≤ (n : ℝ) * Real.sqrt (n : ℝ) := min_le_right _ _
      have hm2_d : m ^ 2 ≤ (d / ε) ^ 2 := pow_le_pow_left₀ hm0 hm_le_d 2
      have hm2_n : m ^ 2 ≤ (n : ℝ) ^ 3 := by
        have h1 : m ^ 2 ≤ ((n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := pow_le_pow_left₀ hm0 hm_le_n 2
        have h2 : ((n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) ^ 3 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
        linarith
      rcases le_total (Fintype.card (DoubleIdx n) - 1) (Nat.floor (b ^ 2)) with hle | hle
      · have hk_eq : k = Fintype.card (DoubleIdx n) - 1 := Nat.min_eq_left hle
        have hr_cub : (n : ℝ) ^ 3 ≤ 96 * (k : ℝ) := by rw [hk_eq]; exact_mod_cast hcard_cub.2
        nlinarith [hm2_n, hr_cub]
      · have hk_eq : k = Nat.floor (b ^ 2) := Nat.min_eq_right hle
        have hb2_ge1 : (1 : ℝ) ≤ b ^ 2 := one_le_pow₀ (le_max_left _ _)
        have hfl_ge : b ^ 2 / 2 ≤ (k : ℝ) := by
          rw [hk_eq]
          have hlt := Nat.lt_floor_add_one (b ^ 2)
          have hfl_ge1 : (1 : ℝ) ≤ (Nat.floor (b ^ 2) : ℝ) := by
            have : 1 ≤ Nat.floor (b ^ 2) := Nat.le_floor (by simpa using hb2_ge1)
            exact_mod_cast this
          linarith
        have hd_le_b : (d / ε) ^ 2 ≤ b ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hd_pos.le hε.le) (le_max_right _ _) 2
        nlinarith [hm2_d, hd_le_b, hfl_ge]
    calc (1 / 10 : ℝ) * m = m / 10 := by ring
      _ = Real.sqrt ((m / 10) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt hm_sq_le_k
  rcases fermionic_variance_family n (by omega) hlam hd_pos hd_le hε hε_lt k hk_r hk_b with
    ⟨_, idxOf, hvac, hvar, ⟨hgap, hderiv⟩, ha_pos, _, haL, _, hdiff, _⟩
  let ψ : QubitVec k → Ket (QubitVec n) := fun s => varFamKet n (by omega) k idxOf θ b hb hk_b s
  let U_s : QubitVec k → Matrix (QubitVec n) (QubitVec n) ℂ := fun s =>
    singleStateReflection (basisKet (0 : QubitVec n)) (ψ s)
  have hvac' : ∀ s, vecInner (basisKet (0 : QubitVec n)).vec (ψ s).vec = 0 := hvac
  have hU_s : ∀ s, U_s s ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun s =>
    singleStateReflection_mem_unitary (hvac' s)
  have hprep : ∀ s, unitaryMulKet (U_s s) (hU_s s) (stdBasisKet (QubitVec n) 0) = ψ s := fun s => by
    rw [stdBasisKet_eq_basisKet]
    exact singleStateReflection_apply_vac (hvac' s)
  refine ⟨hk_b, idxOf, hU_s, hprep, hvar, ?_⟩
  -- Adversary commutator lower bound on `ψ`
  let D : Fin k → (QubitVec n → ℂ) := fun j => doubleKetVec n hn0 (idxOf j.castSucc)
  have hact := doubleExcOp_actions n (by omega)
  have hadv := adversary_reflection_commutator_lb (basisKet (0 : QubitVec n)) ψ D ha_pos
    hvac (fun j => hact.1 _)
    (fun i j hij => hact.2.1 _ _ (fun h => hij (Fin.castSucc_injective k (idxOf.injective h))))
    hdiff
  intro prog hsucc
  -- Compile `prog.stepOps` into `advCircuitUnitary prog.queryCount O Vloc`
  rcases steps_compile_to_advCircuit (basisKet (0 : QubitVec n)) ψ prog.stepOps with
    ⟨ctrl, Vloc, hVloc, hslice⟩
  let Q := prog.queryCount
  let O : Fin Q → Matrix (QubitVec k × (QubitVec n × QubitVec prog.workQubits))
      (QubitVec k × (QubitVec n × QubitVec prog.workQubits)) ℂ :=
    fun t => advControlledOracle (basisKet (0 : QubitVec n)) ψ (ctrl t)
  have hO_u : ∀ t, O t ∈ Matrix.unitaryGroup _ ℂ := fun t => (hadv.2.2.1 (ctrl t)).1
  have hO_c : ∀ t, ‖(advHiddenW k ⊗ₖ (1 : Matrix (QubitVec n × QubitVec prog.workQubits)
        (QubitVec n × QubitVec prog.workQubits) ℂ)) * O t -
      O t * (advHiddenW k ⊗ₖ (1 : Matrix (QubitVec n × QubitVec prog.workQubits)
        (QubitVec n × QubitVec prog.workQubits) ℂ))‖ ≤
      4 * (Real.sin θ / b) * Real.sqrt (2 * (k : ℝ)) :=
    fun t => (hadv.2.2.1 (ctrl t)).2
  let φ₀ : Ket (QubitVec n × QubitVec prog.workQubits) :=
    ketTensor (stdBasisKet (QubitVec n) 0) (stdBasisKet (QubitVec prog.workQubits) 0)
  let B : Fin k → HermitianMat (QubitVec n × QubitVec prog.workQubits) ℂ := fun j =>
    progSignObs prog (Sum.inr (doubleIdxToPool hn0 (idxOf j.castSucc)))
  have hB_norm : ∀ j, ‖(B j).mat‖ ≤ 1 := fun j => progSignObs_norm_le_one prog _
  let Ψ_final := unitaryMulKet (advCircuitUnitary Q O Vloc)
    (advCircuitUnitary_mem Q O Vloc hO_u hVloc) (ketTensor (advPlusKet k) φ₀)
  -- Express every entry of `Ψ_final` directly in terms of `prog.evalKet (U_s s) (hU_s s)`.
  have hΨ_entry : ∀ (s : QubitVec k) (x : QubitVec n) (y : QubitVec prog.workQubits),
      Ψ_final.vec (s, (x, y)) =
        (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * (prog.evalKet (U_s s) (hU_s s)).vec (y, x) := by
    intro s x y
    change (advCircuitUnitary Q O Vloc *ᵥ (ketTensor (advPlusKet k) φ₀).vec) (s, (x, y)) = _
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single (0 : QubitVec n)]
      · rw [Finset.sum_eq_single (0 : QubitVec prog.workQubits)]
        · have hsl := hslice s s x 0 y 0
          simp only [↓reduceIte] at hsl
          change (advCircuitUnitary Q O Vloc) (s, (x, y)) (s, (0, 0)) * _ = _
          dsimp only [Q, StatePrepQueryProgram.queryCount, O]
          rw [hsl]
          have hinit : (ketTensor (advPlusKet k) φ₀).vec (s, (0, 0)) =
              (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) := by
            simp [ketTensor, advPlusKet, φ₀, stdBasisKet]
          rw [hinit, mul_comm]
          congr 1
          change (QueryStep.evalUnitary prog.stepOps (U_s s)) (y, x) (0, 0) =
            (QueryStep.evalUnitary prog.stepOps (U_s s) *ᵥ
              (ketTensor (stdBasisKet (QubitVec prog.workQubits) 0) (stdBasisKet (QubitVec n) 0)).vec) (y, x)
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (0 : QubitVec prog.workQubits)]
          · rw [Finset.sum_eq_single (0 : QubitVec n)]
            · simp [ketTensor, stdBasisKet]
            · intro x₁ _ hx₁; simp [ketTensor, stdBasisKet, hx₁]
            · simp
          · intro y₁ _ hy₁
            refine Finset.sum_eq_zero fun x₁ _ => ?_
            simp [ketTensor, stdBasisKet, hy₁]
          · simp
        · intro y₁ _ hy₁; simp [ketTensor, φ₀, stdBasisKet, hy₁]
        · simp
      · intro x₁ _ hx₁
        refine Finset.sum_eq_zero fun y₁ _ => ?_
        simp [ketTensor, φ₀, stdBasisKet, hx₁]
      · simp
    · intro s₁ _ hs₁
      refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun y₁ _ => ?_
      have hsl := hslice s₁ s x x₁ y y₁
      simp only [Ne.symm hs₁, ↓reduceIte] at hsl
      change (advCircuitUnitary Q O Vloc) (s, (x, y)) (s₁, (x₁, y₁)) * _ = 0
      dsimp only [Q, StatePrepQueryProgram.queryCount, O]
      rw [hsl, zero_mul]
    · simp
  -- Show `(1 / 3) ≤ ⟨Ψ_final | Z_j ⊗ B_j | Ψ_final⟩` for every `j : Fin k`.
  have hcorr : ∀ j : Fin k, (1 / 3 : ℝ) ≤ (MState.pure Ψ_final).exp_val
      ((pauliHerm (singleQubitPauli j .Z)).kronecker (B j)) := by
    intro j
    let e_j : FullExcPool n := Sum.inr (doubleIdxToPool hn0 (idxOf j.castSucc))
    have hderiv_j : ∀ s : QubitVec k,
        (MState.pure (ψ s)).exp_val (poolCommOp H_lb e_j) = 2 * d * qSign (s j) / b := fun s => by
      have hd := (hderiv s j).1
      have heq_op : poolCommOp H_lb e_j =
          ⟨H_lb.mat * (doubleExcOp n hn0 (idxOf j.castSucc) - (doubleExcOp n hn0 (idxOf j.castSucc))ᴴ) -
            (doubleExcOp n hn0 (idxOf j.castSucc) - (doubleExcOp n hn0 (idxOf j.castSucc))ᴴ) * H_lb.mat, by
            change (H_lb.mat * (doubleExcOp n hn0 (idxOf j.castSucc) - (doubleExcOp n hn0 (idxOf j.castSucc))ᴴ) -
              (doubleExcOp n hn0 (idxOf j.castSucc) - (doubleExcOp n hn0 (idxOf j.castSucc))ᴴ) * H_lb.mat)ᴴ = _
            simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, H_lb.H.eq,
              Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub]
            abel⟩ := by
        apply HermitianMat.ext_iff.mpr
        change H_lb.mat * (poolExcOp e_j - (poolExcOp e_j)ᴴ) -
          (poolExcOp e_j - (poolExcOp e_j)ᴴ) * H_lb.mat = _
        dsimp only [e_j]
        rw [poolExcOp_doubleIdxToPool hn0 (idxOf j.castSucc)]
        rfl
      rw [heq_op]; exact hd
    -- Compute `⟨Ψ_final | Z_j ⊗ B_j | Ψ_final⟩` explicitly as the average over `s : QubitVec k`.
    rw [pure_exp_val_eq_vecInner_re]
    have hZ_B_mul : ∀ (s : QubitVec k) (p : QubitVec n × QubitVec prog.workQubits),
        (((pauliHerm (singleQubitPauli j .Z)).kronecker (B j)).mat *ᵥ Ψ_final.vec) (s, p) =
          ((qSign (s j) : ℂ) * (if 0 ≤ prog.decode (p.2, p.1) e_j then (1 : ℂ) else -1)) *
            Ψ_final.vec (s, p) := by
      intro s p
      have hB_entry : ∀ q : QubitVec n × QubitVec prog.workQubits,
          (B j).mat p q = if p = q then (if 0 ≤ prog.decode (p.2, p.1) e_j then (1 : ℂ) else -1) else 0 := fun q => by
        change Matrix.diagonal _ p q = _
        rw [Matrix.diagonal_apply]
      change ((pauliMat (singleQubitPauli j .Z) ⊗ₖ (B j).mat) *ᵥ Ψ_final.vec) (s, p) = _
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single p.1]
        · rw [Finset.sum_eq_single p.2]
          · rw [pauliZ_entry, hB_entry]; simp
          · intro y₁ _ hy₁
            rw [hB_entry]
            have hne : p ≠ (p.1, y₁) := fun h => hy₁ (congrArg Prod.snd h).symm
            simp [hne]
          · simp
        · intro x₁ _ hx₁
          refine Finset.sum_eq_zero fun y₁ _ => ?_
          rw [hB_entry]
          have hne : p ≠ (x₁, y₁) := fun h => hx₁ (congrArg Prod.fst h).symm
          simp [hne]
        · simp
      · intro s₁ _ hs₁
        refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun y₁ _ => ?_
        rw [pauliZ_entry]; simp [Ne.symm hs₁]
      · simp
    have hexp_eq : (vecInner Ψ_final.vec
          (((pauliHerm (singleQubitPauli j .Z)).kronecker (B j)).mat *ᵥ Ψ_final.vec)).re =
        ((2 : ℝ) ^ k)⁻¹ * ∑ s : QubitVec k, ∑ z : QubitVec prog.workQubits × QubitVec n,
          (qSign (s j) * (if 0 ≤ prog.decode z e_j then (1 : ℝ) else -1)) *
            (prog.runLaw (U_s s) (hU_s s) z : ℝ) := by
      have hpos2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      simp only [vecInner, Complex.re_sum, Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hZ_B_mul s (x, y), hΨ_entry s x y, prog.runLaw_apply (U_s s) (hU_s s) (y, x)]
      have hsc : star ((((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * (prog.evalKet (U_s s) (hU_s s)).vec (y, x)) *
            (((qSign (s j) : ℂ) * (if 0 ≤ prog.decode (y, x) e_j then (1 : ℂ) else -1)) *
              ((((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * (prog.evalKet (U_s s) (hU_s s)).vec (y, x))) =
          ((((2 : ℝ) ^ k)⁻¹ * (qSign (s j) * (if 0 ≤ prog.decode (y, x) e_j then (1 : ℝ) else -1)) *
              ‖(prog.evalKet (U_s s) (hU_s s)).vec (y, x)‖ ^ 2 : ℝ) : ℂ) := by
        have hsq : (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) =
            ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos2k.le]
        have hnorm : star ((prog.evalKet (U_s s) (hU_s s)).vec (y, x)) *
              (prog.evalKet (U_s s) (hU_s s)).vec (y, x) =
            ((‖(prog.evalKet (U_s s) (hU_s s)).vec (y, x)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hsign : ((qSign (s j) : ℂ) * (if 0 ≤ prog.decode (y, x) e_j then (1 : ℂ) else -1)) =
            ((qSign (s j) * (if 0 ≤ prog.decode (y, x) e_j then (1 : ℝ) else -1) : ℝ) : ℂ) := by
          split_ifs <;> simp
        rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hsign]
        calc star ((prog.evalKet (U_s s) (hU_s s)).vec (y, x)) *
                (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) *
                (((qSign (s j) * (if 0 ≤ prog.decode (y, x) e_j then (1 : ℝ) else -1) : ℝ) : ℂ) *
                  ((((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * (prog.evalKet (U_s s) (hU_s s)).vec (y, x)))
            = ((((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ)) *
                ((qSign (s j) * (if 0 ≤ prog.decode (y, x) e_j then (1 : ℝ) else -1) : ℝ) : ℂ) *
                (star ((prog.evalKet (U_s s) (hU_s s)).vec (y, x)) *
                  (prog.evalKet (U_s s) (hU_s s)).vec (y, x)) := by ring
          _ = ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
                ((qSign (s j) * (if 0 ≤ prog.decode (y, x) e_j then (1 : ℝ) else -1) : ℝ) : ℂ) *
                ((‖(prog.evalKet (U_s s) (hU_s s)).vec (y, x)‖ ^ 2 : ℝ) : ℂ) := by rw [hsq, hnorm]
          _ = _ := by push_cast; ring
      rw [hsc, Complex.ofReal_re]; ring
    rw [hexp_eq]
    -- Bound each `s` term below by `1 / 3`.
    have hterm : ∀ s : QubitVec k,
        (1 / 3 : ℝ) ≤ ∑ z : QubitVec prog.workQubits × QubitVec n,
          (qSign (s j) * (if 0 ≤ prog.decode z e_j then (1 : ℝ) else -1)) *
            (prog.runLaw (U_s s) (hU_s s) z : ℝ) := by
      intro s
      let good : QubitVec prog.workQubits × QubitVec n → Prop := fun z =>
        ∀ e : FullExcPool n, |prog.decode z e - (MState.pure (ψ s)).exp_val (poolCommOp H_lb e)| ≤ ε
      have hgood_sign : ∀ z, good z →
          qSign (s j) * (if 0 ≤ prog.decode z e_j then (1 : ℝ) else -1) = 1 := by
        intro z hz
        have hzj := hz e_j
        rw [hderiv_j s] at hzj
        have hpos_val : 0 < 2 * d / b := lt_trans hε hgap
        rcases Fin.cases (motive := fun q : Qubit => q = 0 ∨ q = 1) (Or.inl rfl)
            (fun i => Or.inr (Fin.eq_zero i ▸ rfl)) (s j) with h0 | h1
        · have hqs : qSign (s j) = 1 := by simp [qSign, h0]
          rw [hqs] at hzj ⊢
          have hdec_pos : 0 ≤ prog.decode z e_j := by
            have := (abs_le.mp hzj).1
            have : 2 * d * 1 / b = 2 * d / b := by ring
            linarith
          simp [hdec_pos]
        · have hqs : qSign (s j) = -1 := by simp [qSign, h1]
          rw [hqs] at hzj ⊢
          have hdec_neg : ¬ 0 ≤ prog.decode z e_j := by
            have := (abs_le.mp hzj).2
            have : 2 * d * (-1) / b = -(2 * d / b) := by ring
            linarith
          simp [hdec_neg]
      have hterm_lb : ∀ z,
          (if good z then (1 : ℝ) else -1) * (prog.runLaw (U_s s) (hU_s s) z : ℝ) ≤
            (qSign (s j) * (if 0 ≤ prog.decode z e_j then (1 : ℝ) else -1)) *
              (prog.runLaw (U_s s) (hU_s s) z : ℝ) := by
        intro z
        refine mul_le_mul_of_nonneg_right ?_ (prob_nonneg _ z)
        by_cases hgz : good z
        · simp [hgz, hgood_sign z hgz]
        · simp only [hgz, ↓reduceIte]
          have hqs : qSign (s j) = 1 ∨ qSign (s j) = -1 := by
            unfold qSign; split_ifs <;> simp
          rcases hqs with h | h <;> split_ifs <;> linarith
      have hsplit : ∑ z : QubitVec prog.workQubits × QubitVec n,
            (if good z then (1 : ℝ) else -1) * (prog.runLaw (U_s s) (hU_s s) z : ℝ) =
          2 * probEvent (prog.runLaw (U_s s) (hU_s s)) good - 1 := by
        have h1 : ∀ z, (if good z then (1 : ℝ) else -1) * (prog.runLaw (U_s s) (hU_s s) z : ℝ) =
            2 * ((if good z then (1 : ℝ) else 0) * (prog.runLaw (U_s s) (hU_s s) z : ℝ)) -
              (prog.runLaw (U_s s) (hU_s s) z : ℝ) := by
          intro z; split_ifs <;> ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, (prog.runLaw (U_s s) (hU_s s)).normalized]
        congr 2
        rw [probEvent_eq_expect]
        simp only [probExpect]
        refine Finset.sum_congr rfl fun z _ => mul_comm _ _
      have hge := Finset.sum_le_sum (s := Finset.univ) fun z _ => hterm_lb z
      rw [hsplit] at hge
      have hs23 : (2 / 3 : ℝ) ≤ probEvent (prog.runLaw (U_s s) (hU_s s)) good := hsucc s
      linarith
    have hcard : Fintype.card (QubitVec k) = 2 ^ k := by simp [QubitVec]
    have hpos2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc (1 / 3 : ℝ) = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * (1 / 3 : ℝ)) := by field_simp [hpos2k.ne']
      _ = ((2 : ℝ) ^ k)⁻¹ * ∑ _s : QubitVec k, (1 / 3 : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hterm s) (inv_nonneg.mpr hpos2k.le)
  have hq1 := (hadv.2.2.2 Q φ₀ O hO_u hO_c Vloc hVloc B hB_norm hcorr).2 L (div_pos hlam hε) haL
  have hconst_pos : 0 < (1 - Real.sqrt (8 / 9)) / (4 * Real.sqrt 2) := by
    have hsqrt_lt : Real.sqrt (8 / 9) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; norm_num
    positivity
  have hL0 : 0 ≤ L := by dsimp only [L]; positivity
  have h2 : ((1 - Real.sqrt (8 / 9)) / (4 * Real.sqrt 2)) * L *
      ((1 / 10 : ℝ) * min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ))) ≤
      ((1 - Real.sqrt (8 / 9)) / (4 * Real.sqrt 2)) * L * Real.sqrt (k : ℝ) :=
    mul_le_mul_of_nonneg_left hsqrt_k (mul_nonneg hconst_pos.le hL0)
  have hEq : ((1 - Real.sqrt (8 / 9)) / (4 * Real.sqrt 2)) * L *
      ((1 / 10 : ℝ) * min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ))) =
      ((1 - Real.sqrt (8 / 9)) / (40 * Real.sqrt 2)) * L *
      min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
  linarith [h2, hq1, hEq]

end OperationalAdversaryBridge

/-! ## Section 4: Operational Coherent Query Upper Bound & Full `prop_gradient_cost_operational` -/

section OperationalHeadlines

/-- **Operational Coherent Gradient Query Upper Bound (`Õ(L n^{3/2})` branch):**
    Wires `OperationalCoherentGradSpec` with our from-scratch proved `fermionic_pool_mu_l2_bound`
    (`‖μ‖_2 ≤ 10 n √n λ_H`) to construct ONE state-independent black-box
    `prog : StatePrepQueryProgram n (FullExcPool n → ℝ)` BEFORE seeing `U_prep`, whose exact
    operational query count is `Õ(L n^{3/2})` and which simultaneously estimates every
    `⟨[H, F_e - F_e†]⟩_ψ` within `ε` with probability `≥ 2 / 3` for EVERY state-preparation
    unitary `U_prep`. -/
theorem prop_gradient_cost_query_ub_operational (coh : OperationalCoherentGradSpec)
    {n : ℕ} (hn : 1 ≤ n) (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε : ℝ} (hε : 0 < ε) :
    let L := H.lambdaH / ε
    ∃ prog : StatePrepQueryProgram n (FullExcPool n → ℝ),
      (prog.queryCount : ℝ) ≤ (10 * coh.constC) * L * ((n : ℝ) * Real.sqrt (n : ℝ)) *
        (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp ∧
      ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
        (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_prep hU) (fun z =>
          ∀ e : FullExcPool n, |prog.decode z e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε) := by
  intro L
  let K := Fintype.card (FullExcPool n)
  let ePool : Fin K ≃ FullExcPool n := (Fintype.equivFin (FullExcPool n)).symm
  let G : Fin K → HermitianMat (QubitVec n) ℂ := fun j => poolCommOp H.mat (ePool j)
  let μ : Fin K → ℝ := fun j => poolAnticommWeight H (ePool j)
  have hmu := fermionic_pool_mu_l2_bound hn H
  have hG_bd : ∀ j : Fin K, ‖(G j).mat‖ ≤ μ j := fun j => hmu.2.1 (ePool j)
  have hμ_nn : ∀ j : Fin K, 0 ≤ μ j := fun j => (hmu.1 (ePool j)).1
  rcases coh.estimate n K G μ hG_bd hμ_nn ε hε with ⟨rawProg, hQ_bd, hacc⟩
  have hsum_eq : ∑ j : Fin K, (μ j) ^ 2 = ∑ e : FullExcPool n, (poolAnticommWeight H e) ^ 2 :=
    Equiv.sum_comp ePool (fun e => (poolAnticommWeight H e) ^ 2)
  set muL2 := Real.sqrt (∑ j : Fin K, (μ j) ^ 2)
  have hmuL2_le : muL2 ≤ 10 * (n : ℝ) * Real.sqrt (n : ℝ) * H.lambdaH := by
    dsimp only [muL2]; rw [hsum_eq]; exact hmu.2.2.2.2
  have hmuL2_div : muL2 / ε ≤ 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have h1 : muL2 / ε ≤ (10 * (n : ℝ) * Real.sqrt (n : ℝ) * H.lambdaH) / ε :=
      div_le_div_of_nonneg_right hmuL2_le hε.le
    have h2 : (10 * (n : ℝ) * Real.sqrt (n : ℝ) * H.lambdaH) / ε =
        10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)) := by dsimp only [L]; ring
    linarith
  have hK_le : (K : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast card_fullExcPool_le n hn
  have harg_le : max 2 ((K : ℝ) * (1 + muL2 / ε)) ≤
      max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))) := by
    apply max_le_max_left
    have hnn1 : 0 ≤ 1 + muL2 / ε := by positivity
    exact mul_le_mul hK_le (by linarith) hnn1 (by positivity)
  have hlog_le : paperLog (max 2 ((K : ℝ) * (1 + muL2 / ε))) ≤
      paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ))))) :=
    paperLog_mono (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)) harg_le
  refine ⟨rawProg.mapDecode (fun v e => v (ePool.symm e)), ?_, fun U_prep hU => ?_⟩
  · rw [StatePrepQueryProgram.mapDecode_queryCount]
    have hC := coh.constC_pos.le
    have hpow_le := pow_le_pow_left₀ (paperLog_pos _).le hlog_le coh.logExp
    calc (rawProg.queryCount : ℝ)
        ≤ coh.constC * (muL2 / ε) * (paperLog (max 2 ((K : ℝ) * (1 + muL2 / ε)))) ^ coh.logExp := hQ_bd
      _ ≤ coh.constC * (10 * L * ((n : ℝ) * Real.sqrt (n : ℝ))) *
            (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmuL2_div hC) hpow_le
            (pow_nonneg (paperLog_pos _).le _) (by positivity)
      _ = (10 * coh.constC) * L * ((n : ℝ) * Real.sqrt (n : ℝ)) *
            (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp := by ring
  · rw [StatePrepQueryProgram.mapDecode_runLaw]
    refine (hacc U_prep hU).trans (probEvent_mono _ fun z hz e => ?_)
    have h := hz (ePool.symm e)
    simpa only [StatePrepQueryProgram.mapDecode, G, ePool.apply_symm_apply e] using h

/-- **Operational Proposition L.2 (`prop_gradient_cost_operational`, `prop:gradient-cost`,
    `app_extensions.tex:125–141, 389–464`):**
    Complete tight characterization of both trial-copy (`Θ̃(L^2)`) and operational coherent-query
    (`Θ̃(L min(d / ε, n^{3/2}))`) complexity for estimating all signed derivatives of `FullExcPool n`
    under variance promise `Δ_H ≤ d`:
    1. **`d ≤ ε / 2` (Zero-cost regime):** deterministic `0` achieves `≤ ε` error on every
       `H : FermionicObjective n` and pure state `ψ` with `Δ_H ≤ d`.
    2. **`ε / 2 < d` — Copy Lower Bound (`Ω(L^2)`):** unconditional `L^2 / 36 ≤ N` on the known
       1-body `H_lb = lamH • Z_0` with exact variance `Δ_{H_lb} = d`.
    3. **`ε / 2 < d` — Copy Upper Bound (`Õ(L^2)`):** unconditional state-independent
       `O(L^2 (paperLog n)^4 paperLog(3 n))` trial copies via `table3_large_batch_ub`.
    4. **`ε / 2 < d` — Operational Query Lower Bound (`Ω(L min(d/ε, n^{3/2}))`):** unconditional
       adversary lower bound directly on EVERY `prog : StatePrepQueryProgram n (FullExcPool n → ℝ)`
       (`prop_gradient_cost_query_lb_operational`) on the known 1-body `H_lb = lamH • Z_0` with
       exact variance `Δ_{H_lb} = d`.
    5. **`ε / 2 < d` — Operational Query Upper Bound (`Õ(L min(d/ε, n^{3/2}))`):**
       - When `d / ε ≤ n √n`: ONE state-independent unconditional `TwoStageGradProtocol`
         (`prop_gradient_cost_query_ub`, zero external specs);
       - When `n √n < d / ε`: ONE state-independent operational `StatePrepQueryProgram`
         (`prop_gradient_cost_query_ub_operational`) constructed BEFORE seeing `U_prep` via
         `coh : OperationalCoherentGradSpec` + proved `fermionic_pool_mu_l2_bound` (eliminating
         both the `∀ ψ ∃ Q` quantifier inversion and any `Q = 0` loophole!). -/
theorem prop_gradient_cost_operational (coh : OperationalCoherentGradSpec)
    (n : ℕ) (hn : 6 ≤ n) {lamH d ε : ℝ} (hlam : 0 < lamH) (_hd0 : 0 ≤ d)
    (hd_le : d ≤ lamH) (hε : 0 < ε) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 6) hn
    let L := lamH / ε
    let H_lb : HermitianMat (QubitVec n) ℂ := lamH • pauliHerm (singleQubitPauli ⟨0, hn0⟩ .Z)
    (d ≤ ε / 2 →
      ∀ (H : FermionicObjective n) (ψ : Ket (QubitVec n)),
        vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ d →
        ∀ e : FullExcPool n, |(0 : ℝ) - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε) ∧
    (ε / 2 < d →
      let b : ℝ := max 1 (d / ε)
      let hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let θ : ℝ := Real.arcsin (d / lamH) / 2
      let k : ℕ := min (Fintype.card (DoubleIdx n) - 1) (Nat.floor (b ^ 2))
      (∃ (hk1_b : ((1 : ℕ) : ℝ) ≤ b ^ 2) (idxOf : Fin 2 ↪ DoubleIdx n),
        let ψ : QubitVec 1 → Ket (QubitVec n) :=
          fun s => varFamKet n (Nat.le_trans (by decide : 4 ≤ 6) hn) 1 idxOf θ b hb hk1_b s
        let commOp : Fin 1 → HermitianMat (QubitVec n) ℂ := fun j =>
          poolCommOp H_lb (Sum.inr (doubleIdxToPool hn0 (idxOf j.castSucc)))
        (∀ s, vecNorm ((H_lb.mat - ((MState.pure (ψ s)).exp_val H_lb : ℂ) • 1) *ᵥ (ψ s).vec) = d) ∧
        ∀ {Out : Type} [Fintype Out] [DecidableEq Out] (est : Out → Fin 1 → ℝ)
          {B N : ℕ} (P : AdaptiveBatchProtocol (QubitVec n) Out B),
          (∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ N) →
          (∀ s : QubitVec 1,
            2 / 3 ≤ probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure (ψ s)))
              (fun out => ∀ j : Fin 1, |est out j - (MState.pure (ψ s)).exp_val (commOp j)| ≤ ε)) →
          L ^ 2 / 36 ≤ (N : ℝ)) ∧
      (∀ (H : FermionicObjective n), H.lambdaH = lamH →
        ∃ (B : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (FullExcPool n → ℝ) B),
          (∀ τ : P.Transcript,
            (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
              (268912 * generalTomoOracle.constC) * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog (3 * (n : ℝ))) ∧
          (B : ℝ) ≤ (38416 * generalTomoOracle.constC) * L ^ 2 * (paperLog (n : ℝ)) ^ 4 ∧
          ∀ (ρ : MState (QubitVec n)),
            (2 / 3 : ℝ) ≤ probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
              ∀ e : FullExcPool n, |AdaptiveBatchProtocol.transcriptOut τ e - ρ.exp_val (poolCommOp H.mat e)| ≤ ε)) ∧
      (∃ (hk_b : (k : ℝ) ≤ b ^ 2) (idxOf : Fin (k + 1) ↪ DoubleIdx n)
         (hU_s : ∀ s, varFamPrepUnitary n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b s ∈
           Matrix.unitaryGroup (QubitVec n) ℂ),
        let ψ : QubitVec k → Ket (QubitVec n) :=
          fun s => varFamKet n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b s
        let U_s : QubitVec k → Matrix (QubitVec n) (QubitVec n) ℂ :=
          varFamPrepUnitary n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b
        (∀ s, unitaryMulKet (U_s s) (hU_s s) (stdBasisKet (QubitVec n) 0) = ψ s) ∧
        (∀ s, vecNorm ((H_lb.mat - ((MState.pure (ψ s)).exp_val H_lb : ℂ) • 1) *ᵥ (ψ s).vec) = d) ∧
        ∀ (prog : StatePrepQueryProgram n (FullExcPool n → ℝ)),
          (∀ s : QubitVec k,
            (2 / 3 : ℝ) ≤ probEvent (prog.runLaw (U_s s) (hU_s s)) (fun z =>
              ∀ e : FullExcPool n, |prog.decode z e - (MState.pure (ψ s)).exp_val (poolCommOp H_lb e)| ≤ ε)) →
          ((1 - Real.sqrt (8 / 9)) / (40 * Real.sqrt 2)) * L *
            min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ (prog.queryCount : ℝ)) ∧
      (∀ (H : FermionicObjective n), H.lambdaH = lamH →
        ∀ (a_H : ℕ) (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
          (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat.mat) 1 0),
          let QBound_min : ℝ := (518616000000 * (1 + generalTomoOracle.constC) + 10 * coh.constC) * L *
            min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) *
            ((paperLog (n : ℝ)) ^ 5 +
              (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp)
          let hV_id : ∀ _ : Fin 1, (1 : Matrix (QubitVec n) (QubitVec n) ℂ) ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
            fun _ => Submonoid.one_mem _
          (d / ε ≤ (n : ℝ) * Real.sqrt (n : ℝ) →
            ∃ P_prot : TwoStageGradProtocol n (FullExcPool n → ℝ),
              (∀ τ : P_prot.Transcript, (P_prot.totalQueries τ : ℝ) ≤ QBound_min) ∧
              ∀ (ψ : Ket (QubitVec n)),
                vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ d →
                (2 / 3 : ℝ) ≤ probEvent (P_prot.runLaw U_H hBE_H.1 finDirac0 (fun _ => 1) hV_id ψ) (fun τ =>
                  ∀ e : FullExcPool n, |P_prot.output τ e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε)) ∧
          ((n : ℝ) * Real.sqrt (n : ℝ) < d / ε →
            ∃ prog : StatePrepQueryProgram n (FullExcPool n → ℝ),
              (prog.queryCount : ℝ) ≤ QBound_min ∧
              ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
                (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
                let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
                vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ d →
                (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_prep hU) (fun z =>
                  ∀ e : FullExcPool n, |prog.decode z e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε)))) := by
  intro hn0 L H_lb
  constructor
  · -- Part 1: `d ≤ ε / 2` zero-cost branch.
    intro hd_small H ψ hΔ e
    rw [zero_sub, abs_neg]
    have h1 := poolCommOp_pure_abs_le_two_Delta H.mat ψ e
    linarith
  · -- Parts 2–5: `ε / 2 < d`.
    intro hd_gt b hb θ k
    have hd_pos : 0 < d := lt_trans (by positivity) hd_gt
    have hε_lt : ε < 2 * d := by linarith
    have hL_gt_half : 1 / 2 < L := by
      dsimp only [L]
      rw [div_lt_div_iff₀ (by norm_num) hε]
      linarith [hd_le]
    have hcard_cub := card_doubleIdx_ge_cubic n hn
    -- Part 2: Copy lower bound `L^2 / 36 ≤ N`.
    have hPart2 : ∃ (hk1_b : ((1 : ℕ) : ℝ) ≤ b ^ 2) (idxOf : Fin 2 ↪ DoubleIdx n),
        let ψ : QubitVec 1 → Ket (QubitVec n) := fun s => varFamKet n (by omega) 1 idxOf θ b hb hk1_b s
        let commOp : Fin 1 → HermitianMat (QubitVec n) ℂ := fun j =>
          poolCommOp H_lb (Sum.inr (doubleIdxToPool hn0 (idxOf j.castSucc)))
        (∀ s, vecNorm ((H_lb.mat - ((MState.pure (ψ s)).exp_val H_lb : ℂ) • 1) *ᵥ (ψ s).vec) = d) ∧
        ∀ {Out : Type} [Fintype Out] [DecidableEq Out] (est : Out → Fin 1 → ℝ)
          {B N : ℕ} (P : AdaptiveBatchProtocol (QubitVec n) Out B),
          (∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ N) →
          (∀ s : QubitVec 1,
            2 / 3 ≤ probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure (ψ s)))
              (fun out => ∀ j : Fin 1, |est out j - (MState.pure (ψ s)).exp_val (commOp j)| ≤ ε)) →
          L ^ 2 / 36 ≤ (N : ℝ) := by
      have hk1_b : ((1 : ℕ) : ℝ) ≤ b ^ 2 := by
        have hb1 : (1 : ℝ) ≤ b := le_max_left _ _
        simpa using one_le_pow₀ hb1 (n := 2)
      rcases variance_promise_copy_lb n (by omega) hlam hd_pos hd_le hε hε_lt
          zero_lt_one hcard_cub.1 hk1_b with ⟨idxOf, hvar, _, hlb⟩
      refine ⟨hk1_b, idxOf, hvar, ?_⟩
      intro Out _ _ est B N P hle hacc
      refine hlb est P hle fun s => ?_
      refine (hacc s).trans (probEvent_mono _ fun out hg j => ?_)
      have heq_op : poolCommOp H_lb (Sum.inr (doubleIdxToPool hn0 (idxOf j.castSucc))) =
          ⟨H_lb.mat * (doubleExcOp n hn0 (idxOf j.castSucc) - (doubleExcOp n hn0 (idxOf j.castSucc))ᴴ) -
            (doubleExcOp n hn0 (idxOf j.castSucc) - (doubleExcOp n hn0 (idxOf j.castSucc))ᴴ) * H_lb.mat, by
            change (H_lb.mat * (doubleExcOp n hn0 (idxOf j.castSucc) - (doubleExcOp n hn0 (idxOf j.castSucc))ᴴ) -
              (doubleExcOp n hn0 (idxOf j.castSucc) - (doubleExcOp n hn0 (idxOf j.castSucc))ᴴ) * H_lb.mat)ᴴ = _
            simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, H_lb.H.eq,
              Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub]
            abel⟩ := by
        apply HermitianMat.ext_iff.mpr
        change H_lb.mat * (poolExcOp (Sum.inr (doubleIdxToPool hn0 (idxOf j.castSucc))) -
            (poolExcOp (Sum.inr (doubleIdxToPool hn0 (idxOf j.castSucc))))ᴴ) -
          (poolExcOp (Sum.inr (doubleIdxToPool hn0 (idxOf j.castSucc))) -
            (poolExcOp (Sum.inr (doubleIdxToPool hn0 (idxOf j.castSucc))))ᴴ) * H_lb.mat = _
        rw [poolExcOp_doubleIdxToPool hn0 (idxOf j.castSucc)]
        rfl
      have hj := hg j
      dsimp only at hj ⊢
      rwa [heq_op] at hj
    -- Part 3: Unconditional state-independent copy upper bound `O(L^2 (paperLog n)^4 paperLog(3 n))`.
    have hPart3 : ∀ (H : FermionicObjective n), H.lambdaH = lamH →
        ∃ (B : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (FullExcPool n → ℝ) B),
          (∀ τ : P.Transcript,
            (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
              (268912 * generalTomoOracle.constC) * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog (3 * (n : ℝ))) ∧
          (B : ℝ) ≤ (38416 * generalTomoOracle.constC) * L ^ 2 * (paperLog (n : ℝ)) ^ 4 ∧
          ∀ (ρ : MState (QubitVec n)),
            (2 / 3 : ℝ) ≤ probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
              ∀ e : FullExcPool n, |AdaptiveBatchProtocol.transcriptOut τ e - ρ.exp_val (poolCommOp H.mat e)| ≤ ε) := by
      intro H hH_lam
      have hlamH : 0 < H.lambdaH := by rwa [hH_lam]
      have hL_gt : 1 / 4 < H.lambdaH / ε := by rw [hH_lam]; linarith [hL_gt_half]
      rcases table3_large_batch_ub (by omega) H hlamH hε hL_gt
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num) with
        ⟨B, P, hN_bd, hB_bd, hacc⟩
      have h3n : (n : ℝ) / (1 / 3 : ℝ) = 3 * (n : ℝ) := by ring
      have h23 : (1 - 1 / 3 : ℝ) = 2 / 3 := by norm_num
      refine ⟨B, P, fun τ => ?_, ?_, fun ρ => ?_⟩
      · have h := hN_bd τ; rwa [hH_lam, h3n] at h
      · rwa [hH_lam] at hB_bd
      · have h := hacc ρ; rwa [h23] at h
    -- Part 4: Operational query lower bound directly on `StatePrepQueryProgram`.
    have hPart4 := prop_gradient_cost_query_lb_operational n hn hlam hd_le hε hd_gt
    -- Part 5: Operational query upper bound (`TwoStageGradProtocol` + `StatePrepQueryProgram`).
    have hPart5 : ∀ (H : FermionicObjective n), H.lambdaH = lamH →
        ∀ (a_H : ℕ) (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
          (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat.mat) 1 0),
          let QBound_min : ℝ := (518616000000 * (1 + generalTomoOracle.constC) + 10 * coh.constC) * L *
            min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) *
            ((paperLog (n : ℝ)) ^ 5 +
              (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp)
          let hV_id : ∀ _ : Fin 1, (1 : Matrix (QubitVec n) (QubitVec n) ℂ) ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
            fun _ => Submonoid.one_mem _
          (d / ε ≤ (n : ℝ) * Real.sqrt (n : ℝ) →
            ∃ P_prot : TwoStageGradProtocol n (FullExcPool n → ℝ),
              (∀ τ : P_prot.Transcript, (P_prot.totalQueries τ : ℝ) ≤ QBound_min) ∧
              ∀ (ψ : Ket (QubitVec n)),
                vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ d →
                (2 / 3 : ℝ) ≤ probEvent (P_prot.runLaw U_H hBE_H.1 finDirac0 (fun _ => 1) hV_id ψ) (fun τ =>
                  ∀ e : FullExcPool n, |P_prot.output τ e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε)) ∧
          ((n : ℝ) * Real.sqrt (n : ℝ) < d / ε →
            ∃ prog : StatePrepQueryProgram n (FullExcPool n → ℝ),
              (prog.queryCount : ℝ) ≤ QBound_min ∧
              ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
                (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
                let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
                vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ d →
                (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_prep hU) (fun z =>
                  ∀ e : FullExcPool n, |prog.decode z e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε)) := by
      intro H hH_lam a_H U_H hBE_H QBound_min hV_id
      have hlamH : 0 < H.lambdaH := by rwa [hH_lam]
      have hC1 : 0 ≤ 518616000000 * (1 + generalTomoOracle.constC) := by
        have := generalTomoOracle.constC_pos; positivity
      have hC2 : 0 ≤ 10 * coh.constC := by have := coh.constC_pos; positivity
      have hP1 : 0 ≤ (paperLog (n : ℝ)) ^ 5 := pow_nonneg (paperLog_pos _).le 5
      have hP2 : 0 ≤ (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp :=
        pow_nonneg (paperLog_pos _).le _
      have hL0 : 0 ≤ L := by dsimp only [L]; positivity
      constructor
      · intro hcmp
        have hmin : min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) = d / ε := min_eq_left hcmp
        have hBE' : IsBlockEncoding U_H (((H.lambdaH⁻¹ : ℝ) : ℂ) • H.mat.mat) 1 0 := by rwa [hH_lam]
        rcases prop_gradient_cost_query_ub (by omega) H hlamH U_H hBE' hε hd_gt with
          ⟨P_prot, hQ, hacc⟩
        refine ⟨P_prot, fun τ => ?_, hacc⟩
        have hQτ := hQ τ; rw [hH_lam] at hQτ
        dsimp only [QBound_min]; rw [hmin]
        have hd0' : 0 ≤ d / ε := div_nonneg hd_pos.le hε.le
        have hA : (518616000000 * (1 + generalTomoOracle.constC)) * (paperLog (n : ℝ)) ^ 5 ≤
            (518616000000 * (1 + generalTomoOracle.constC) + 10 * coh.constC) *
              ((paperLog (n : ℝ)) ^ 5 +
                (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp) :=
          mul_le_mul (by linarith) (by linarith) hP1 (by linarith)
        have hmul := mul_le_mul_of_nonneg_right hA (mul_nonneg hL0 hd0')
        linarith
      · intro hcmp
        have hmin : min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) = (n : ℝ) * Real.sqrt (n : ℝ) :=
          min_eq_right hcmp.le
        rcases prop_gradient_cost_query_ub_operational coh (by omega) H hlamH hε with
          ⟨prog, hQ, hacc⟩
        rw [hH_lam] at hQ
        refine ⟨prog, ?_, fun U_prep hU _ => hacc U_prep hU⟩
        dsimp only [QBound_min]; rw [hmin]
        have hn0' : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by positivity
        have hA : (10 * coh.constC) *
              (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp ≤
            (518616000000 * (1 + generalTomoOracle.constC) + 10 * coh.constC) *
              ((paperLog (n : ℝ)) ^ 5 +
                (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp) :=
          mul_le_mul (by linarith) (by linarith) hP2 (by linarith)
        have hmul := mul_le_mul_of_nonneg_right hA (mul_nonneg hL0 hn0')
        linarith
    exact ⟨hPart2, hPart3, hPart4, hPart5⟩

end OperationalHeadlines

end WUP.ADAPTGradients
