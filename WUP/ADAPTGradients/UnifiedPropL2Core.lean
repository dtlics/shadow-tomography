import WUP.ADAPTGradients.HugginsCoherentGrad

/-!
# Unified Preparation-Oracle Core (`WUP.ADAPTGradients.UnifiedPropL2Core`)

Shared foundation for **Items 11 and 21** of Proposition L.2 (`prop:gradient-cost`,
`app_extensions.tex:125–141, 389–464`):

1. **Section 1 (`UncontrolledQueryModel`):**
   - `UncontrolledQueryStep n w` (`localUnitary`, `callU`, `callUAdj` — ZERO controlled unknown calls!),
   - `UncontrolledStatePrepProgram n Out` with exact `evalUnitary`, `evalKet`, `runLaw`, `queryCount`,
   - Faithful embedding `toStatePrepQueryProgram : UncontrolledStatePrepProgram n Out → StatePrepQueryProgram n Out`
     preserving `evalUnitary`, `evalKet`, `runLaw`, `queryCount`, and `decode`,
   - `UncontrolledAbstractStep W n` (`localU`, `callU`, `callUAdj`) with combinators
     `invertSteps`, `repeatSteps`, `equivSteps`, `liftIdSteps`, exact 2-query conjugation
     `conjCtrlUAdjSteps` / `conjCtrlUSteps` (`(I ⊗ U†) · ctrl(W) · (I ⊗ U)` where the inactive
     branch cancels cleanly to `I`), and `compileUncontrolledAbstractProg`.

2. **Section 2 (`UncontrolledHugginsEngine`):**
   - Formal `Decontrollable` peephole compiler translating any conjugated-control-only
     `List (AbstractQueryStep W n)` into `List (UncontrolledAbstractStep W n)` with exact
     `queryCount` preservation and **exact matrix equality** for every `U_prep ∈ unitaryGroup`,
   - Proves `decontrollable_multiSlotPrefixSteps` directly on `HugginsCoherentGrad.multiSlotPrefixSteps`,
   - Exports `build_median_uncontrolled_program`, `operationalCoherentGrad_uncontrolled`, and
     `prop_gradient_cost_query_ub_uncontrolled_high` returning `UncontrolledStatePrepProgram n (FullExcPool n → ℝ)`.

3. **Section 3 (`FermionicObjectiveBlockEncoding`):**
   - Derives an explicit Hermitian LCU block encoding `U_H ∈ unitaryGroup (QubitVec a_H × QubitVec n) ℂ`
     (`IsBlockEncoding U_H ((λ_H⁻¹ : ℂ) • H.mat) 1 0`) directly from any known
     `H : FermionicObjective n` with `0 < H.lambdaH` as a free known unitary operation.

4. **Section 4 (`AdaptiveProtocolStinespring`):**
   - Compresses ANY `P : AdaptiveBatchProtocol d Out B` with copy cap `∀ t, transcriptCopies t ≤ N`
     into ONE global `POVM P.Transcript (Fin N → d)` with exact Born-rule equality on `ρ ⊗ᴹ^ N`,
   - Constructs the explicit closed-form Halmos/Stinespring Hermitian unitary dilation
     `[I - V Vᴴ, V ; Vᴴ, 0]` on `(α × H) ⊕ H` for ANY `Λ : POVM α H`, proving exact Born-rule
     marginal equality for every purification `|Φ⟩` of `ρ` (`0` queries!).
-/

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations WUP.FermionicPool WUP.BlockEncoding WUP.GeneralTomography
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

local instance instDecidableEqTaylorAncUnified (m : ℕ) (A : Type) [DecidableEq A] :
    DecidableEq (TaylorAnc m A) :=
  @instDecidableEqProd _ _ inferInstance
    (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance inferInstance))

local instance instDecidableEqSimAncCoreUnified (m_sim m' : ℕ) :
    DecidableEq (SimAncCore m_sim m') :=
  @instDecidableEqProd _ _
    (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance inferInstance))
    (@instDecidableEqProd _ _ inferInstance inferInstance)

local instance instDecidableEqMultiRunWorkUnified (b_med m_sim m' : ℕ) (Grid : Type)
    [DecidableEq Grid] : DecidableEq (MultiRunWork b_med m_sim m' Grid) :=
  @instDecidableEqProd _ _ inferInstance (instDecidableEqSimAncCoreUnified m_sim m')

/-! ## Section 1: Uncontrolled State-Preparation Query Model -/

section UncontrolledQueryModel

/-- Single elementary step in an **uncontrolled** black-box state-preparation query circuit:
    ONLY known `U_prep`-independent unitaries and ordinary uncontrolled calls `I ⊗ U_prep` /
    `I ⊗ U_prep†` (no `callCtrlU` / `callCtrlUAdj`!). -/
inductive UncontrolledQueryStep (n workQubits : ℕ) : Type
  | localUnitary
      (U : Matrix (QubitVec workQubits × QubitVec n) (QubitVec workQubits × QubitVec n) ℂ)
      (hU : U ∈ Matrix.unitaryGroup (QubitVec workQubits × QubitVec n) ℂ)
  | callU
  | callUAdj

/-- Indicator of whether an `UncontrolledQueryStep` queries `U_prep` or `U_prep†`. -/
def UncontrolledQueryStep.isQuery {n w : ℕ} : UncontrolledQueryStep n w → Bool
  | .localUnitary _ _ => false
  | .callU => true
  | .callUAdj => true

/-- Faithful embedding into `QueryStep n w`. -/
def UncontrolledQueryStep.toQueryStep {n w : ℕ} : UncontrolledQueryStep n w → QueryStep n w
  | .localUnitary U hU => .localUnitary U hU
  | .callU => .callU
  | .callUAdj => .callUAdj

lemma UncontrolledQueryStep.toQueryStep_isQuery {n w : ℕ} (s : UncontrolledQueryStep n w) :
    s.toQueryStep.isQuery = s.isQuery := by
  cases s <;> rfl

/-- Exact unitary semantics of one `UncontrolledQueryStep`. -/
def UncontrolledQueryStep.toUnitary {n w : ℕ} (step : UncontrolledQueryStep n w)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    Matrix (QubitVec w × QubitVec n) (QubitVec w × QubitVec n) ℂ :=
  match step with
  | .localUnitary U _ => U
  | .callU => (1 : Matrix (QubitVec w) (QubitVec w) ℂ) ⊗ₖ U_prep
  | .callUAdj => (1 : Matrix (QubitVec w) (QubitVec w) ℂ) ⊗ₖ U_prepᴴ

lemma UncontrolledQueryStep.toQueryStep_toUnitary {n w : ℕ} (s : UncontrolledQueryStep n w)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    s.toQueryStep.toUnitary U_prep = s.toUnitary U_prep := by
  cases s <;> rfl

lemma UncontrolledQueryStep.toUnitary_mem {n w : ℕ} (step : UncontrolledQueryStep n w)
    {U_prep : Matrix (QubitVec n) (QubitVec n) ℂ}
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    step.toUnitary U_prep ∈ Matrix.unitaryGroup (QubitVec w × QubitVec n) ℂ := by
  rw [← step.toQueryStep_toUnitary]
  exact step.toQueryStep.toUnitary_mem hU

/-- Sequential composition of `UncontrolledQueryStep`s (first element applied first). -/
def UncontrolledQueryStep.evalUnitary {n w : ℕ} :
    List (UncontrolledQueryStep n w) → Matrix (QubitVec n) (QubitVec n) ℂ →
      Matrix (QubitVec w × QubitVec n) (QubitVec w × QubitVec n) ℂ
  | [], _ => 1
  | step :: rest, U_prep =>
      UncontrolledQueryStep.evalUnitary rest U_prep * step.toUnitary U_prep

lemma UncontrolledQueryStep.toQueryStep_evalUnitary {n w : ℕ}
    (steps : List (UncontrolledQueryStep n w)) (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    QueryStep.evalUnitary (steps.map UncontrolledQueryStep.toQueryStep) U_prep =
      UncontrolledQueryStep.evalUnitary steps U_prep := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, QueryStep.evalUnitary, UncontrolledQueryStep.evalUnitary, ih,
      UncontrolledQueryStep.toQueryStep_toUnitary]

lemma UncontrolledQueryStep.evalUnitary_mem {n w : ℕ}
    (steps : List (UncontrolledQueryStep n w))
    {U_prep : Matrix (QubitVec n) (QubitVec n) ℂ}
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    UncontrolledQueryStep.evalUnitary steps U_prep ∈
      Matrix.unitaryGroup (QubitVec w × QubitVec n) ℂ := by
  rw [← UncontrolledQueryStep.toQueryStep_evalUnitary]
  exact QueryStep.evalUnitary_mem _ hU

/-- **Uncontrolled Black-Box State-Preparation Query Program (`UncontrolledStatePrepProgram`):**
    Uses ONLY known `U_prep`-independent unitaries and ordinary uncontrolled `U_prep` / `U_prep†`
    oracle calls (zero controlled unknown oracle calls), followed by computational-basis
    measurement and classical decoding. -/
structure UncontrolledStatePrepProgram (n : ℕ) (Out : Type) : Type where
  workQubits : ℕ
  stepOps : List (UncontrolledQueryStep n workQubits)
  decode : QubitVec workQubits × QubitVec n → Out

namespace UncontrolledStatePrepProgram

/-- Exact operational query count (number of uncontrolled `U_prep` / `U_prep†` calls). -/
def queryCount {n : ℕ} {Out : Type} (prog : UncontrolledStatePrepProgram n Out) : ℕ :=
  (prog.stepOps.filter UncontrolledQueryStep.isQuery).length

/-- Faithful embedding into `StatePrepQueryProgram n Out`. -/
def toStatePrepQueryProgram {n : ℕ} {Out : Type}
    (prog : UncontrolledStatePrepProgram n Out) : StatePrepQueryProgram n Out where
  workQubits := prog.workQubits
  stepOps := prog.stepOps.map UncontrolledQueryStep.toQueryStep
  decode := prog.decode

/-- Exact output pure state `evalUnitary stepOps U_prep |0^w, 0^n⟩`. -/
def evalKet {n : ℕ} {Out : Type} (prog : UncontrolledStatePrepProgram n Out)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    Ket (QubitVec prog.workQubits × QubitVec n) :=
  unitaryMulKet (UncontrolledQueryStep.evalUnitary prog.stepOps U_prep)
    (UncontrolledQueryStep.evalUnitary_mem prog.stepOps hU)
    (ketTensor (stdBasisKet (QubitVec prog.workQubits) 0) (stdBasisKet (QubitVec n) 0))

/-- Exact Born-rule measurement outcome distribution on computational-basis readout. -/
def runLaw {n : ℕ} {Out : Type} (prog : UncontrolledStatePrepProgram n Out)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ProbDistribution (QubitVec prog.workQubits × QubitVec n) :=
  (stdBasisPOVM (QubitVec prog.workQubits × QubitVec n)).measure
    (MState.pure (prog.evalKet U_prep hU))

lemma toStatePrepQueryProgram_queryCount {n : ℕ} {Out : Type}
    (prog : UncontrolledStatePrepProgram n Out) :
    prog.toStatePrepQueryProgram.queryCount = prog.queryCount := by
  unfold StatePrepQueryProgram.queryCount queryCount toStatePrepQueryProgram
  rw [List.filter_map]
  simp only [List.length_map]
  congr 1
  exact List.filter_congr fun s _ => s.toQueryStep_isQuery

lemma toStatePrepQueryProgram_evalKet {n : ℕ} {Out : Type}
    (prog : UncontrolledStatePrepProgram n Out)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    prog.toStatePrepQueryProgram.evalKet U_prep hU = prog.evalKet U_prep hU := by
  ext z
  change (QueryStep.evalUnitary (prog.stepOps.map UncontrolledQueryStep.toQueryStep) U_prep *ᵥ
    (ketTensor (stdBasisKet (QubitVec prog.workQubits) 0) (stdBasisKet (QubitVec n) 0)).vec) z =
    (UncontrolledQueryStep.evalUnitary prog.stepOps U_prep *ᵥ
    (ketTensor (stdBasisKet (QubitVec prog.workQubits) 0) (stdBasisKet (QubitVec n) 0)).vec) z
  rw [UncontrolledQueryStep.toQueryStep_evalUnitary]

lemma toStatePrepQueryProgram_runLaw {n : ℕ} {Out : Type}
    (prog : UncontrolledStatePrepProgram n Out)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    prog.toStatePrepQueryProgram.runLaw U_prep hU = prog.runLaw U_prep hU := by
  unfold StatePrepQueryProgram.runLaw runLaw
  exact congrArg (fun k => (stdBasisPOVM _).measure (MState.pure k))
    (toStatePrepQueryProgram_evalKet prog U_prep hU)

lemma toStatePrepQueryProgram_decode {n : ℕ} {Out : Type}
    (prog : UncontrolledStatePrepProgram n Out) :
    prog.toStatePrepQueryProgram.decode = prog.decode := rfl

lemma runLaw_apply {n : ℕ} {Out : Type} (prog : UncontrolledStatePrepProgram n Out)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (z : QubitVec prog.workQubits × QubitVec n) :
    (prog.runLaw U_prep hU z : ℝ) = ‖(prog.evalKet U_prep hU).vec z‖ ^ 2 := by
  unfold runLaw
  exact stdBasisPOVM_measure_pure (prog.evalKet U_prep hU) z

/-- Classical post-processing of an `UncontrolledStatePrepProgram`. -/
def mapDecode {n : ℕ} {Out Out' : Type} (f : Out → Out')
    (prog : UncontrolledStatePrepProgram n Out) : UncontrolledStatePrepProgram n Out' where
  workQubits := prog.workQubits
  stepOps := prog.stepOps
  decode := fun z => f (prog.decode z)

lemma mapDecode_queryCount {n : ℕ} {Out Out' : Type} (f : Out → Out')
    (prog : UncontrolledStatePrepProgram n Out) :
    (prog.mapDecode f).queryCount = prog.queryCount := rfl

lemma mapDecode_runLaw {n : ℕ} {Out Out' : Type} (f : Out → Out')
    (prog : UncontrolledStatePrepProgram n Out)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    (prog.mapDecode f).runLaw U_prep hU = prog.runLaw U_prep hU := rfl

/-- Zero-query constant-output `UncontrolledStatePrepProgram`. -/
def constOut (n : ℕ) {Out : Type} (z₀ : Out) : UncontrolledStatePrepProgram n Out where
  workQubits := 0
  stepOps := []
  decode := fun _ => z₀

lemma constOut_queryCount (n : ℕ) {Out : Type} (z₀ : Out) :
    (constOut n z₀).queryCount = 0 := rfl

lemma constOut_probEvent_eq_one (n : ℕ) {Out : Type} (z₀ : Out)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (E : Out → Prop) [DecidablePred E] (hE : E z₀) :
    probEvent ((constOut n z₀).runLaw U_prep hU) (fun z => E ((constOut n z₀).decode z)) = 1 := by
  unfold probEvent
  rw [Finset.sum_filter]
  trans ∑ x : QubitVec 0 × QubitVec n, ((constOut n z₀).runLaw U_prep hU x : ℝ)
  · refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rfl
    · exact absurd hE h
  · exact ((constOut n z₀).runLaw U_prep hU).normalized

end UncontrolledStatePrepProgram

/-- Abstract uncontrolled query circuit step on ANY finite work register `W` and `n`-qubit data
    (strictly `.localU`, `.callU`, `.callUAdj` — zero controlled oracle constructors). -/
inductive UncontrolledAbstractStep (W : Type) [Fintype W] [DecidableEq W] (n : ℕ) : Type
  | localU (U : Matrix (W × QubitVec n) (W × QubitVec n) ℂ)
      (hU : U ∈ Matrix.unitaryGroup (W × QubitVec n) ℂ)
  | callU
  | callUAdj

namespace UncontrolledAbstractStep

/-- Indicator of whether an `UncontrolledAbstractStep` queries `U_prep` or `U_prep†`. -/
def isQuery {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} :
    UncontrolledAbstractStep W n → Bool
  | .localU _ _ => false
  | .callU => true
  | .callUAdj => true

/-- Faithful embedding into `AbstractQueryStep W n`. -/
def toAbstract {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} :
    UncontrolledAbstractStep W n → AbstractQueryStep W n
  | .localU U hU => .localU U hU
  | .callU => .callU
  | .callUAdj => .callUAdj

lemma toAbstract_isQuery {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (s : UncontrolledAbstractStep W n) : s.toAbstract.isQuery = s.isQuery := by
  cases s <;> rfl

/-- Exact unitary semantics of one `UncontrolledAbstractStep`. -/
def toUnitary {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (step : UncontrolledAbstractStep W n) (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    Matrix (W × QubitVec n) (W × QubitVec n) ℂ :=
  match step with
  | .localU U _ => U
  | .callU => (1 : Matrix W W ℂ) ⊗ₖ U_prep
  | .callUAdj => (1 : Matrix W W ℂ) ⊗ₖ U_prepᴴ

lemma toAbstract_toUnitary {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (s : UncontrolledAbstractStep W n) (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    s.toAbstract.toUnitary U_prep = s.toUnitary U_prep := by
  cases s <;> rfl

lemma toUnitary_mem {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (step : UncontrolledAbstractStep W n) {U_prep : Matrix (QubitVec n) (QubitVec n) ℂ}
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    step.toUnitary U_prep ∈ Matrix.unitaryGroup (W × QubitVec n) ℂ := by
  rw [← step.toAbstract_toUnitary]
  exact step.toAbstract.toUnitary_mem hU

/-- Sequential composition of `UncontrolledAbstractStep`s (first element applied first). -/
def evalUnitary {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} :
    List (UncontrolledAbstractStep W n) → Matrix (QubitVec n) (QubitVec n) ℂ →
      Matrix (W × QubitVec n) (W × QubitVec n) ℂ
  | [], _ => 1
  | s :: rest, U_prep => evalUnitary rest U_prep * s.toUnitary U_prep

/-- Exact query count of an `UncontrolledAbstractStep` list. -/
def queryCount {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (steps : List (UncontrolledAbstractStep W n)) : ℕ :=
  (steps.filter isQuery).length

lemma toAbstract_evalUnitary {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (steps : List (UncontrolledAbstractStep W n))
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    AbstractQueryStep.evalUnitary (steps.map toAbstract) U_prep =
      evalUnitary steps U_prep := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, AbstractQueryStep.evalUnitary, evalUnitary, ih, toAbstract_toUnitary]

lemma toAbstract_queryCount {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (steps : List (UncontrolledAbstractStep W n)) :
    AbstractQueryStep.queryCount (steps.map toAbstract) = queryCount steps := by
  unfold AbstractQueryStep.queryCount queryCount
  rw [List.filter_map]
  simp only [List.length_map]
  congr 1
  exact List.filter_congr fun s _ => s.toAbstract_isQuery

lemma evalUnitary_append {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (l₁ l₂ : List (UncontrolledAbstractStep W n))
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    evalUnitary (l₁ ++ l₂) U_prep = evalUnitary l₂ U_prep * evalUnitary l₁ U_prep := by
  rw [← toAbstract_evalUnitary, List.map_append, AbstractQueryStep.evalUnitary_append,
    toAbstract_evalUnitary, toAbstract_evalUnitary]

lemma evalUnitary_mem {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (steps : List (UncontrolledAbstractStep W n))
    {U_prep : Matrix (QubitVec n) (QubitVec n) ℂ}
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    evalUnitary steps U_prep ∈ Matrix.unitaryGroup (W × QubitVec n) ℂ := by
  rw [← toAbstract_evalUnitary]
  exact AbstractQueryStep.evalUnitary_mem _ hU

lemma queryCount_append {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (l₁ l₂ : List (UncontrolledAbstractStep W n)) :
    queryCount (l₁ ++ l₂) = queryCount l₁ + queryCount l₂ := by
  simp [queryCount, List.filter_append]

/-- Invert one `UncontrolledAbstractStep`. -/
def invert {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} :
    UncontrolledAbstractStep W n → UncontrolledAbstractStep W n
  | .localU U hU => .localU Uᴴ (unitaryGroup_conjTranspose_mem hU)
  | .callU => .callUAdj
  | .callUAdj => .callU

lemma invert_toUnitary {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (s : UncontrolledAbstractStep W n) (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    s.invert.toUnitary U_prep = (s.toUnitary U_prep)ᴴ := by
  cases s with
  | localU U _ => rfl
  | callU =>
    simp only [invert, toUnitary, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  | callUAdj =>
    simp only [invert, toUnitary, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose]

/-- Invert a sequence of `UncontrolledAbstractStep`s. -/
def invertSteps {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (steps : List (UncontrolledAbstractStep W n)) : List (UncontrolledAbstractStep W n) :=
  (steps.map invert).reverse

lemma invertSteps_queryCount {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (steps : List (UncontrolledAbstractStep W n)) :
    queryCount (invertSteps steps) = queryCount steps := by
  unfold invertSteps queryCount
  rw [List.filter_reverse, List.length_reverse, List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun s _ => ?_
  cases s <;> rfl

lemma invertSteps_evalUnitary {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (steps : List (UncontrolledAbstractStep W n)) (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    evalUnitary (invertSteps steps) U_prep = (evalUnitary steps U_prep)ᴴ := by
  induction steps with
  | nil => simp [invertSteps, evalUnitary]
  | cons s rest ih =>
    simp only [invertSteps, List.map_cons, List.reverse_cons, evalUnitary_append, evalUnitary,
      Matrix.one_mul, Matrix.conjTranspose_mul]
    change s.invert.toUnitary U_prep * evalUnitary (invertSteps rest) U_prep = _
    rw [ih, invert_toUnitary]

/-- Repeat an `UncontrolledAbstractStep` sequence `r` times. -/
def repeatSteps {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (r : ℕ) (steps : List (UncontrolledAbstractStep W n)) :
    List (UncontrolledAbstractStep W n) :=
  match r with
  | 0 => []
  | r' + 1 => repeatSteps r' steps ++ steps

lemma repeatSteps_queryCount {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (r : ℕ) (steps : List (UncontrolledAbstractStep W n)) :
    queryCount (repeatSteps r steps) = r * queryCount steps := by
  induction r with
  | zero => simp [repeatSteps, queryCount]
  | succ r' ih =>
    rw [repeatSteps, queryCount_append, ih, Nat.succ_mul]

lemma repeatSteps_evalUnitary {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (r : ℕ) (steps : List (UncontrolledAbstractStep W n))
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    evalUnitary (repeatSteps r steps) U_prep = (evalUnitary steps U_prep) ^ r := by
  induction r with
  | zero => rfl
  | succ r' ih =>
    rw [repeatSteps, evalUnitary_append, ih, pow_succ']

/-- Transport an `UncontrolledAbstractStep` along an equivalence `e : W₁ ≃ W₂`. -/
def equivStep {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂] {n : ℕ}
    (e : W₁ ≃ W₂) : UncontrolledAbstractStep W₁ n → UncontrolledAbstractStep W₂ n
  | .localU U hU =>
      .localU (reindexMat (e.prodCongr (Equiv.refl (QubitVec n))) U)
        (reindexMat_unitary (e.prodCongr (Equiv.refl (QubitVec n))) hU)
  | .callU => .callU
  | .callUAdj => .callUAdj

/-- Transport a list of `UncontrolledAbstractStep`s along `e : W₁ ≃ W₂`. -/
def equivSteps {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂] {n : ℕ}
    (e : W₁ ≃ W₂) (steps : List (UncontrolledAbstractStep W₁ n)) :
    List (UncontrolledAbstractStep W₂ n) :=
  steps.map (equivStep e)

lemma equivSteps_queryCount {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {n : ℕ}
    (e : W₁ ≃ W₂) (steps : List (UncontrolledAbstractStep W₁ n)) :
    queryCount (equivSteps e steps) = queryCount steps := by
  unfold equivSteps queryCount
  rw [List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun s _ => ?_
  cases s <;> rfl

lemma equivStep_toUnitary {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {n : ℕ}
    (e : W₁ ≃ W₂) (s : UncontrolledAbstractStep W₁ n)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    (equivStep e s).toUnitary U_prep =
      reindexMat (e.prodCongr (Equiv.refl (QubitVec n))) (s.toUnitary U_prep) := by
  cases s with
  | localU U _ => rfl
  | callU =>
    ext ⟨w₁, x₁⟩ ⟨w₂, x₂⟩
    simp only [equivStep, toUnitary, reindexMat, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
      Equiv.refl_apply, Prod.map_apply]
    by_cases hw : w₁ = w₂
    · subst hw; simp
    · have hw' : e.symm w₁ ≠ e.symm w₂ := fun h => hw (e.symm.injective h)
      simp [hw, hw']
  | callUAdj =>
    ext ⟨w₁, x₁⟩ ⟨w₂, x₂⟩
    simp only [equivStep, toUnitary, reindexMat, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
      Equiv.refl_apply, Prod.map_apply]
    by_cases hw : w₁ = w₂
    · subst hw; simp
    · have hw' : e.symm w₁ ≠ e.symm w₂ := fun h => hw (e.symm.injective h)
      simp [hw, hw']

lemma equivSteps_evalUnitary {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {n : ℕ}
    (e : W₁ ≃ W₂) (steps : List (UncontrolledAbstractStep W₁ n))
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    evalUnitary (equivSteps e steps) U_prep =
      reindexMat (e.prodCongr (Equiv.refl (QubitVec n))) (evalUnitary steps U_prep) := by
  induction steps with
  | nil => simp [equivSteps, evalUnitary, reindexMat_one]
  | cons s rest ih =>
    change evalUnitary (equivSteps e rest) U_prep * (equivStep e s).toUnitary U_prep =
      reindexMat (e.prodCongr (Equiv.refl (QubitVec n)))
        (evalUnitary rest U_prep * s.toUnitary U_prep)
    rw [ih, equivStep_toUnitary, ← reindexMat_mul]

/-- Unconditional tensor lift `I_C ⊗ step` to `C × W` (ZERO controlled oracle calls!). -/
def liftIdStep {C W : Type} [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W] {n : ℕ} :
    UncontrolledAbstractStep W n → UncontrolledAbstractStep (C × W) n
  | .localU U hU =>
      .localU (liftCtrlMatrix (fun _ : C => true) U)
        (liftCtrlMatrix_unitary (fun _ : C => true) hU)
  | .callU => .callU
  | .callUAdj => .callUAdj

/-- Unconditional tensor lift of a list of `UncontrolledAbstractStep`s to `C × W`. -/
def liftIdSteps {C W : Type} [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W] {n : ℕ}
    (steps : List (UncontrolledAbstractStep W n)) : List (UncontrolledAbstractStep (C × W) n) :=
  steps.map liftIdStep

lemma liftIdSteps_queryCount {C W : Type} [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] {n : ℕ}
    (steps : List (UncontrolledAbstractStep W n)) :
    queryCount (liftIdSteps (C := C) steps) = queryCount steps := by
  unfold liftIdSteps queryCount
  rw [List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun s _ => ?_
  cases s <;> rfl

lemma liftIdStep_toUnitary {C W : Type} [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] {n : ℕ}
    (s : UncontrolledAbstractStep W n) (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    (liftIdStep (C := C) s).toUnitary U_prep =
      liftCtrlMatrix (fun _ : C => true) (s.toUnitary U_prep) := by
  cases s with
  | localU U _ => rfl
  | callU =>
    ext ⟨⟨c₁, w₁⟩, x₁⟩ ⟨⟨c₂, w₂⟩, x₂⟩
    simp only [liftIdStep, toUnitary, liftCtrlMatrix, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq, ↓reduceIte]
    by_cases hc : c₁ = c₂ <;> by_cases hw : w₁ = w₂ <;> simp [hc, hw]
  | callUAdj =>
    ext ⟨⟨c₁, w₁⟩, x₁⟩ ⟨⟨c₂, w₂⟩, x₂⟩
    simp only [liftIdStep, toUnitary, liftCtrlMatrix, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq, ↓reduceIte]
    by_cases hc : c₁ = c₂ <;> by_cases hw : w₁ = w₂ <;> simp [hc, hw]

lemma liftIdSteps_evalUnitary {C W : Type} [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] {n : ℕ}
    (steps : List (UncontrolledAbstractStep W n))
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    evalUnitary (liftIdSteps (C := C) steps) U_prep =
      liftCtrlMatrix (fun _ : C => true) (evalUnitary steps U_prep) := by
  induction steps with
  | nil => simp [liftIdSteps, evalUnitary, liftCtrlMatrix_one]
  | cons s rest ih =>
    change evalUnitary (liftIdSteps (C := C) rest) U_prep * (liftIdStep (C := C) s).toUnitary U_prep =
      liftCtrlMatrix (fun _ : C => true) (evalUnitary rest U_prep * s.toUnitary U_prep)
    rw [ih, liftIdStep_toUnitary, ← liftCtrlMatrix_mul]

/-- Predicate asserting that a unitary `M` on `W × QubitVec n` acts as the identity on every
    sector `w` where `c w = false` (and preserves `c w = false` vs `c w = true`!). -/
def IsCtrlIdentityOnFalse {W : Type} [DecidableEq W] {n : ℕ}
    (c : W → Bool) (M : Matrix (W × QubitVec n) (W × QubitVec n) ℂ) : Prop :=
  (∀ w₁ w₂ x₁ x₂, c w₁ = false → M (w₁, x₁) (w₂, x₂) = if w₁ = w₂ ∧ x₁ = x₂ then 1 else 0) ∧
  (∀ w₁ w₂ x₁ x₂, c w₂ = false → M (w₁, x₁) (w₂, x₂) = if w₁ = w₂ ∧ x₁ = x₂ then 1 else 0)

lemma isCtrlIdentityOnFalse_conjTranspose {W : Type} [DecidableEq W] {n : ℕ}
    {c : W → Bool} {M : Matrix (W × QubitVec n) (W × QubitVec n) ℂ}
    (hM : IsCtrlIdentityOnFalse c M) : IsCtrlIdentityOnFalse c Mᴴ := by
  refine ⟨fun w₁ w₂ x₁ x₂ h1 => ?_, fun w₁ w₂ x₁ x₂ h2 => ?_⟩
  · rw [Matrix.conjTranspose_apply, hM.2 w₂ w₁ x₂ x₁ h1]
    by_cases hw : w₁ = w₂ <;> by_cases hx : x₁ = x₂ <;> simp [hw, hx, eq_comm]
  · rw [Matrix.conjTranspose_apply, hM.1 w₂ w₁ x₂ x₁ h2]
    by_cases hw : w₁ = w₂ <;> by_cases hx : x₁ = x₂ <;> simp [hw, hx, eq_comm]

lemma isCtrlIdentityOnFalse_liftCtrl {C W : Type} [DecidableEq C] [DecidableEq W] {n : ℕ}
    (cond : C → Bool) (M : Matrix (W × QubitVec n) (W × QubitVec n) ℂ) :
    IsCtrlIdentityOnFalse (fun cw : C × W => cond cw.1) (liftCtrlMatrix cond M) := by
  refine ⟨fun ⟨c₁, w₁⟩ ⟨c₂, w₂⟩ x₁ x₂ h1 => ?_, fun ⟨c₁, w₁⟩ ⟨c₂, w₂⟩ x₁ x₂ h2 => ?_⟩
  · simp only [liftCtrlMatrix, Matrix.of_apply, Prod.mk.injEq]
    by_cases hc : c₁ = c₂
    · subst hc; simp [h1]
    · simp [hc]
  · simp only [liftCtrlMatrix, Matrix.of_apply, Prod.mk.injEq]
    by_cases hc : c₁ = c₂
    · subst hc; simp [h2]
    · simp [hc]

lemma isCtrlIdentityOnFalse_liftTrue {C W : Type} [DecidableEq C] [DecidableEq W] {n : ℕ}
    {c : W → Bool} {M : Matrix (W × QubitVec n) (W × QubitVec n) ℂ}
    (hM : IsCtrlIdentityOnFalse c M) :
    IsCtrlIdentityOnFalse (fun cw : C × W => c cw.2)
      (liftCtrlMatrix (fun _ : C => true) M) := by
  refine ⟨fun ⟨c₁, w₁⟩ ⟨c₂, w₂⟩ x₁ x₂ h1 => ?_, fun ⟨c₁, w₁⟩ ⟨c₂, w₂⟩ x₁ x₂ h2 => ?_⟩
  · simp only [liftCtrlMatrix, Matrix.of_apply, ↓reduceIte, Prod.mk.injEq]
    by_cases hc : c₁ = c₂
    · subst hc; rw [hM.1 w₁ w₂ x₁ x₂ h1]; simp
    · simp [hc]
  · simp only [liftCtrlMatrix, Matrix.of_apply, ↓reduceIte, Prod.mk.injEq]
    by_cases hc : c₁ = c₂
    · subst hc; rw [hM.2 w₁ w₂ x₁ x₂ h2]; simp
    · simp [hc]

lemma isCtrlIdentityOnFalse_equiv {W₁ W₂ : Type} [DecidableEq W₁] [DecidableEq W₂] {n : ℕ}
    (e : W₁ ≃ W₂) {c : W₁ → Bool} {M : Matrix (W₁ × QubitVec n) (W₁ × QubitVec n) ℂ}
    (hM : IsCtrlIdentityOnFalse c M) :
    IsCtrlIdentityOnFalse (fun w => c (e.symm w))
      (reindexMat (e.prodCongr (Equiv.refl (QubitVec n))) M) := by
  refine ⟨fun w₁ w₂ x₁ x₂ h1 => ?_, fun w₁ w₂ x₁ x₂ h2 => ?_⟩
  · simp only [reindexMat, Matrix.of_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
    rw [hM.1 (e.symm w₁) (e.symm w₂) x₁ x₂ h1]
    simp [e.symm.injective.eq_iff]
  · simp only [reindexMat, Matrix.of_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
    rw [hM.2 (e.symm w₁) (e.symm w₂) x₁ x₂ h2]
    simp [e.symm.injective.eq_iff]

/-- **Core Uncontrolled Conjugation Theorem (`U† · M · U = ctrl(U†) · M · ctrl(U)`):**
    Whenever `M` acts as the identity on all sectors with `c w = false`, sandwiching `M`
    between **uncontrolled** `I ⊗ U` and `I ⊗ U†` produces the EXACT SAME unitary matrix as
    sandwiching `M` between controlled `c-U` and `c-U†` (on `c w = false`, `U† · I · U = I`)! -/
theorem uncontrolled_conj_eq_ctrl_conj {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (c : W → Bool) (M : Matrix (W × QubitVec n) (W × QubitVec n) ℂ)
    (hM : IsCtrlIdentityOnFalse c M)
    {U : Matrix (QubitVec n) (QubitVec n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ((1 : Matrix W W ℂ) ⊗ₖ Uᴴ) * M * ((1 : Matrix W W ℂ) ⊗ₖ U) =
      ctrlDataUnitary c Uᴴ * M * ctrlDataUnitary c U := by
  have hUhU : Uᴴ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hU; rwa [Matrix.star_eq_conjTranspose] at h
  ext ⟨w₁, x₁⟩ ⟨w₂, x₂⟩
  -- Compute LHS entry `(w₁, x₁), (w₂, x₂)` = `∑ x, ∑ x', Uᴴ x₁ x * M (w₁, x) (w₂, x') * U x' x₂`.
  have hlhs : (((1 : Matrix W W ℂ) ⊗ₖ Uᴴ) * M * ((1 : Matrix W W ℂ) ⊗ₖ U)) (w₁, x₁) (w₂, x₂) =
      ∑ x : QubitVec n, ∑ x' : QubitVec n, Uᴴ x₁ x * M (w₁, x) (w₂, x') * U x' x₂ := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single w₂]
    · simp only [↓reduceIte, one_mul]
      have h1 : ∀ x' : QubitVec n,
          (∑ w : W, ∑ x : QubitVec n, ((if w₁ = w then (1 : ℂ) else 0) * Uᴴ x₁ x) * M (w, x) (w₂, x')) =
          ∑ x : QubitVec n, Uᴴ x₁ x * M (w₁, x) (w₂, x') := fun x' => by
        rw [Finset.sum_eq_single w₁]
        · simp
        · intro w _ hw; refine Finset.sum_eq_zero fun x _ => by simp [Ne.symm hw]
        · simp
      simp_rw [h1, Finset.sum_mul]
      rw [Finset.sum_comm]
    · intro w _ hw; refine Finset.sum_eq_zero fun x' _ => by simp [hw]
    · simp
  -- Compute RHS entry `(w₁, x₁), (w₂, x₂)`.
  have hrhs : (ctrlDataUnitary c Uᴴ * M * ctrlDataUnitary c U) (w₁, x₁) (w₂, x₂) =
      ∑ x : QubitVec n, ∑ x' : QubitVec n,
        (if c w₁ = true then Uᴴ x₁ x else if x₁ = x then 1 else 0) *
        M (w₁, x) (w₂, x') *
        (if c w₂ = true then U x' x₂ else if x' = x₂ then 1 else 0) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, ctrlDataUnitary, Matrix.of_apply]
    rw [Finset.sum_eq_single w₂]
    · simp only [↓reduceIte]
      have h1 : ∀ x' : QubitVec n,
          (∑ w : W, ∑ x : QubitVec n,
            (if w₁ = w then if c w₁ = true then Uᴴ x₁ x else if x₁ = x then 1 else 0 else 0) *
              M (w, x) (w₂, x')) =
          ∑ x : QubitVec n,
            (if c w₁ = true then Uᴴ x₁ x else if x₁ = x then 1 else 0) * M (w₁, x) (w₂, x') := fun x' => by
        rw [Finset.sum_eq_single w₁]
        · simp
        · intro w _ hw; refine Finset.sum_eq_zero fun x _ => by simp [Ne.symm hw]
        · simp
      simp_rw [h1, Finset.sum_mul]
      rw [Finset.sum_comm]
    · intro w _ hw; refine Finset.sum_eq_zero fun x' _ => by simp [hw]
    · simp
  rw [hlhs, hrhs]
  cases hc1 : c w₁ <;> cases hc2 : c w₂
  · -- Both false: `M (w₁, x) (w₂, x') = δ_{w₁,w₂} δ_{x,x'}`.
    have hM_eq : ∀ x x', M (w₁, x) (w₂, x') = if w₁ = w₂ ∧ x = x' then 1 else 0 :=
      fun x x' => hM.1 w₁ w₂ x x' hc1
    simp_rw [hM_eq]
    by_cases hw : w₁ = w₂
    · subst hw
      simp only [true_and]
      have hL : (∑ x : QubitVec n, ∑ x' : QubitVec n,
          Uᴴ x₁ x * (if x = x' then (1 : ℂ) else 0) * U x' x₂) = (1 : Matrix (QubitVec n) _ ℂ) x₁ x₂ := by
        have hinner : ∀ x : QubitVec n,
            (∑ x' : QubitVec n, Uᴴ x₁ x * (if x = x' then (1 : ℂ) else 0) * U x' x₂) =
            Uᴴ x₁ x * U x x₂ := fun x => by
          rw [Finset.sum_eq_single x]
          · simp
          · intro x' _ hx'; simp [Ne.symm hx']
          · simp
        simp_rw [hinner]
        exact congrFun₂ hUhU x₁ x₂
      have hR : (∑ x : QubitVec n, ∑ x' : QubitVec n,
          (if x₁ = x then (1 : ℂ) else 0) * (if x = x' then (1 : ℂ) else 0) *
            (if x' = x₂ then (1 : ℂ) else 0)) = (1 : Matrix (QubitVec n) _ ℂ) x₁ x₂ := by
        rw [Finset.sum_eq_single x₁]
        · rw [Finset.sum_eq_single x₁]
          · simp [Matrix.one_apply]
          · intro x' _ hx'; simp [Ne.symm hx']
          · simp
        · intro x _ hx; refine Finset.sum_eq_zero fun x' _ => by simp [Ne.symm hx]
        · simp
      rw [hL]
      simpa only [Bool.false_eq_true, ↓reduceIte] using hR.symm
    · simp [hw]
  · -- `c w₁ = false`, `c w₂ = true`: `w₁ ≠ w₂`, so `M = 0` on both sides!
    have hne : w₁ ≠ w₂ := fun h => by subst h; rw [hc1] at hc2; cases hc2
    have hM0 : ∀ x x', M (w₁, x) (w₂, x') = 0 := fun x x' => by rw [hM.1 w₁ w₂ x x' hc1]; simp [hne]
    simp [hM0]
  · -- `c w₁ = true`, `c w₂ = false`: `w₁ ≠ w₂`, so `M = 0` on both sides!
    have hne : w₁ ≠ w₂ := fun h => by subst h; rw [hc1] at hc2; cases hc2
    have hM0 : ∀ x x', M (w₁, x) (w₂, x') = 0 := fun x x' => by rw [hM.2 w₁ w₂ x x' hc2]; simp [hne]
    simp [hM0]
  · -- Both true: identical summands!
    simp

/-- Exact 2-query uncontrolled conjugation `[.callU, .localU (liftCtrlMatrix cond M), .callUAdj]`. -/
def conjCtrlUAdjSteps {C W : Type} [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] {n : ℕ}
    (cond : C → Bool)
    (M : Matrix (W × QubitVec n) (W × QubitVec n) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (W × QubitVec n) ℂ) :
    List (UncontrolledAbstractStep (C × W) n) :=
  [ .callU,
    .localU (liftCtrlMatrix cond M) (liftCtrlMatrix_unitary cond hM),
    .callUAdj ]

lemma conjCtrlUAdjSteps_queryCount {C W : Type} [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] {n : ℕ}
    (cond : C → Bool)
    (M : Matrix (W × QubitVec n) (W × QubitVec n) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (W × QubitVec n) ℂ) :
    queryCount (conjCtrlUAdjSteps cond M hM) = 2 := rfl

lemma conjCtrlUAdjSteps_evalUnitary {C W : Type} [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] {n : ℕ}
    (cond : C → Bool)
    (M : Matrix (W × QubitVec n) (W × QubitVec n) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (W × QubitVec n) ℂ)
    {U_prep : Matrix (QubitVec n) (QubitVec n) ℂ}
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    evalUnitary (conjCtrlUAdjSteps cond M hM) U_prep =
      liftCtrlMatrix cond
        (((1 : Matrix W W ℂ) ⊗ₖ U_prepᴴ) * M * ((1 : Matrix W W ℂ) ⊗ₖ U_prep)) := by
  have h1 := uncontrolled_conj_eq_ctrl_conj (fun cw : C × W => cond cw.1)
    (liftCtrlMatrix cond M) (isCtrlIdentityOnFalse_liftCtrl cond M) hU
  have h2 : ctrlDataUnitary (fun cw : C × W => cond cw.1) U_prepᴴ =
      liftCtrlMatrix cond ((1 : Matrix W W ℂ) ⊗ₖ U_prepᴴ) := by
    ext ⟨⟨c₁, w₁⟩, x₁⟩ ⟨⟨c₂, w₂⟩, x₂⟩
    simp only [ctrlDataUnitary, liftCtrlMatrix, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hc : c₁ = c₂ <;> by_cases hw : w₁ = w₂ <;> cases cond c₁ <;>
      by_cases hx : x₁ = x₂ <;> simp [hc, hw, hx]
  have h3 : ctrlDataUnitary (fun cw : C × W => cond cw.1) U_prep =
      liftCtrlMatrix cond ((1 : Matrix W W ℂ) ⊗ₖ U_prep) := by
    ext ⟨⟨c₁, w₁⟩, x₁⟩ ⟨⟨c₂, w₂⟩, x₂⟩
    simp only [ctrlDataUnitary, liftCtrlMatrix, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hc : c₁ = c₂ <;> by_cases hw : w₁ = w₂ <;> cases cond c₁ <;>
      by_cases hx : x₁ = x₂ <;> simp [hc, hw, hx]
  simp only [conjCtrlUAdjSteps, evalUnitary, Matrix.one_mul, toUnitary]
  rw [h1, h2, h3, liftCtrlMatrix_mul, liftCtrlMatrix_mul]

/-- Exact 2-query uncontrolled conjugation `[.callUAdj, .localU (liftCtrlMatrix cond M), .callU]`. -/
def conjCtrlUSteps {C W : Type} [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] {n : ℕ}
    (cond : C → Bool)
    (M : Matrix (W × QubitVec n) (W × QubitVec n) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (W × QubitVec n) ℂ) :
    List (UncontrolledAbstractStep (C × W) n) :=
  [ .callUAdj,
    .localU (liftCtrlMatrix cond M) (liftCtrlMatrix_unitary cond hM),
    .callU ]

lemma conjCtrlUSteps_queryCount {C W : Type} [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] {n : ℕ}
    (cond : C → Bool)
    (M : Matrix (W × QubitVec n) (W × QubitVec n) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (W × QubitVec n) ℂ) :
    queryCount (conjCtrlUSteps cond M hM) = 2 := rfl

lemma conjCtrlUSteps_evalUnitary {C W : Type} [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] {n : ℕ}
    (cond : C → Bool)
    (M : Matrix (W × QubitVec n) (W × QubitVec n) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (W × QubitVec n) ℂ)
    {U_prep : Matrix (QubitVec n) (QubitVec n) ℂ}
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    evalUnitary (conjCtrlUSteps cond M hM) U_prep =
      liftCtrlMatrix cond
        (((1 : Matrix W W ℂ) ⊗ₖ U_prep) * M * ((1 : Matrix W W ℂ) ⊗ₖ U_prepᴴ)) := by
  have h := conjCtrlUAdjSteps_evalUnitary cond M hM (unitaryGroup_conjTranspose_mem hU)
  simpa only [conjCtrlUAdjSteps, conjCtrlUSteps, evalUnitary, toUnitary,
    Matrix.conjTranspose_conjTranspose] using h

/-- Embedding of any finite work type `[Fintype W] [DecidableEq W] [Zero W]` into
    `QubitVec (Nat.clog 2 (Fintype.card W))` mapping `0 ↦ 0`. -/
lemma exists_embed_work_zero_uc {W : Type} [Fintype W] [DecidableEq W] [Zero W] :
    ∃ emb : W ↪ QubitVec (Nat.clog 2 (Fintype.card W)), emb 0 = 0 := by
  let w := Nat.clog 2 (Fintype.card W)
  have hle : Fintype.card W ≤ Fintype.card (QubitVec w) := by
    have h1 : Fintype.card W ≤ 2 ^ w := Nat.le_pow_clog (by norm_num) (Fintype.card W)
    have h2 : Fintype.card (QubitVec w) = 2 ^ w := by simp [QubitVec]
    omega
  let e0 : W ↪ QubitVec w :=
    (Fintype.equivFin W).toEmbedding.trans
      ((Fin.castLEOrderEmb hle).toEmbedding.trans
        (Fintype.equivFin (QubitVec w)).symm.toEmbedding)
  refine ⟨e0.trans (Equiv.swap (e0 0) (0 : QubitVec w)).toEmbedding, ?_⟩
  simp

/-- Compile one `UncontrolledAbstractStep W n` along `emb : W ↪ QubitVec w` into
    `UncontrolledQueryStep n w` (preserving `isQuery` and zero controls). -/
def compileStep {W : Type} [Fintype W] [DecidableEq W] {n w : ℕ}
    (emb : W ↪ QubitVec w) : UncontrolledAbstractStep W n → UncontrolledQueryStep n w
  | .localU U hU => .localUnitary (extendEmbedU emb U) (extendEmbedU_unitary emb hU)
  | .callU => .callU
  | .callUAdj => .callUAdj

lemma compileStep_isQuery {W : Type} [Fintype W] [DecidableEq W] {n w : ℕ}
    (emb : W ↪ QubitVec w) (s : UncontrolledAbstractStep W n) :
    (compileStep emb s).isQuery = s.isQuery := by
  cases s <;> rfl

lemma compileStep_toUnitary_emb {W : Type} [Fintype W] [DecidableEq W] {n w : ℕ}
    (emb : W ↪ QubitVec w) (s : UncontrolledAbstractStep W n)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    (∀ (w₁ w₂ : W) (x₁ x₂ : QubitVec n),
      (compileStep emb s).toUnitary U_prep (emb w₁, x₁) (emb w₂, x₂) =
        s.toUnitary U_prep (w₁, x₁) (w₂, x₂)) ∧
    (∀ (y : QubitVec w) (w₂ : W) (x₁ x₂ : QubitVec n),
      invEmb emb y = none →
      (compileStep emb s).toUnitary U_prep (y, x₁) (emb w₂, x₂) = 0) := by
  cases s with
  | localU U hU =>
    refine ⟨fun w₁ w₂ x₁ x₂ => ?_, fun y w₂ x₁ x₂ hy => ?_⟩
    · simp [compileStep, UncontrolledQueryStep.toUnitary, toUnitary, extendEmbedU, invEmb_apply_emb]
    · simp [compileStep, UncontrolledQueryStep.toUnitary, extendEmbedU, hy, invEmb_apply_emb]
  | callU =>
    refine ⟨fun w₁ w₂ x₁ x₂ => ?_, fun y w₂ x₁ x₂ hy => ?_⟩
    · simp [compileStep, UncontrolledQueryStep.toUnitary, toUnitary, Matrix.kroneckerMap_apply,
        Matrix.one_apply, emb.injective.eq_iff]
    · have hne : y ≠ emb w₂ := fun h => by rw [h, invEmb_apply_emb] at hy; cases hy
      simp [compileStep, UncontrolledQueryStep.toUnitary, Matrix.kroneckerMap_apply, hne]
  | callUAdj =>
    refine ⟨fun w₁ w₂ x₁ x₂ => ?_, fun y w₂ x₁ x₂ hy => ?_⟩
    · simp [compileStep, UncontrolledQueryStep.toUnitary, toUnitary, Matrix.kroneckerMap_apply,
        Matrix.one_apply, emb.injective.eq_iff]
    · have hne : y ≠ emb w₂ := fun h => by rw [h, invEmb_apply_emb] at hy; cases hy
      simp [compileStep, UncontrolledQueryStep.toUnitary, Matrix.kroneckerMap_apply, hne]

lemma compileSteps_evalUnitary_emb {W : Type} [Fintype W] [DecidableEq W] {n w : ℕ}
    (emb : W ↪ QubitVec w) (steps : List (UncontrolledAbstractStep W n))
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    (∀ (w₁ w₂ : W) (x₁ x₂ : QubitVec n),
      UncontrolledQueryStep.evalUnitary (steps.map (compileStep emb)) U_prep (emb w₁, x₁) (emb w₂, x₂) =
        evalUnitary steps U_prep (w₁, x₁) (w₂, x₂)) ∧
    (∀ (y : QubitVec w) (w₂ : W) (x₁ x₂ : QubitVec n),
      invEmb emb y = none →
      UncontrolledQueryStep.evalUnitary (steps.map (compileStep emb)) U_prep (y, x₁) (emb w₂, x₂) = 0) := by
  induction steps with
  | nil =>
    refine ⟨fun w₁ w₂ x₁ x₂ => ?_, fun y w₂ x₁ x₂ hy => ?_⟩
    · simp [UncontrolledQueryStep.evalUnitary, evalUnitary, Matrix.one_apply, Prod.mk.injEq,
        emb.injective.eq_iff]
    · have hne : y ≠ emb w₂ := fun h => by rw [h, invEmb_apply_emb] at hy; cases hy
      simp [UncontrolledQueryStep.evalUnitary, hne]
  | cons s rest ih =>
    have hs := compileStep_toUnitary_emb emb s U_prep
    refine ⟨fun w₁ w₂ x₁ x₂ => ?_, fun y w₂ x₁ x₂ hy => ?_⟩
    · change (UncontrolledQueryStep.evalUnitary (rest.map (compileStep emb)) U_prep *
        (compileStep emb s).toUnitary U_prep) (emb w₁, x₁) (emb w₂, x₂) =
        (evalUnitary rest U_prep * s.toUnitary U_prep) (w₁, x₁) (w₂, x₂)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type]
      have hsub :
          (∑ y : QubitVec w, ∑ x : QubitVec n,
            UncontrolledQueryStep.evalUnitary (rest.map (compileStep emb)) U_prep (emb w₁, x₁) (y, x) *
              (compileStep emb s).toUnitary U_prep (y, x) (emb w₂, x₂)) =
          ∑ y ∈ Finset.univ.image emb, ∑ x : QubitVec n,
            UncontrolledQueryStep.evalUnitary (rest.map (compileStep emb)) U_prep (emb w₁, x₁) (y, x) *
              (compileStep emb s).toUnitary U_prep (y, x) (emb w₂, x₂) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        refine Finset.sum_eq_zero fun x _ => ?_
        have hnone : invEmb emb y = none := by
          rw [invEmb_eq_none_iff]
          intro w₀ hw₀; exact hy (Finset.mem_image.mpr ⟨w₀, Finset.mem_univ w₀, hw₀⟩)
        rw [hs.2 y w₂ x x₂ hnone, mul_zero]
      rw [hsub, Finset.sum_image (fun _ _ _ _ h => emb.injective h)]
      refine Finset.sum_congr rfl fun w₀ _ => Finset.sum_congr rfl fun x _ => ?_
      rw [ih.1 w₁ w₀ x₁ x, hs.1 w₀ w₂ x x₂]
    · change (UncontrolledQueryStep.evalUnitary (rest.map (compileStep emb)) U_prep *
        (compileStep emb s).toUnitary U_prep) (y, x₁) (emb w₂, x₂) = 0
      simp only [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun x _ => ?_
      cases hinv : invEmb emb y' with
      | none => rw [hs.2 y' w₂ x x₂ hinv, mul_zero]
      | some w' =>
        have hy' : y' = emb w' := ((invEmb_eq_some_iff emb y' w').mp hinv).symm
        rw [hy', ih.2 y w' x₁ x hy, zero_mul]

/-- Compile an `UncontrolledAbstractStep W n` circuit into a concrete
    `UncontrolledStatePrepProgram n Out` with `workQubits = Nat.clog 2 (Fintype.card W)`! -/
def compileUncontrolledAbstractProg {W : Type} [Fintype W] [DecidableEq W] [Zero W]
    {n : ℕ} {Out : Type}
    (steps : List (UncontrolledAbstractStep W n))
    (decodeW : W × QubitVec n → Out) (defaultOut : Out) :
    UncontrolledStatePrepProgram n Out :=
  let w := Nat.clog 2 (Fintype.card W)
  let emb : W ↪ QubitVec w := Classical.choose (exists_embed_work_zero_uc (W := W))
  { workQubits := w
    stepOps := steps.map (compileStep emb)
    decode := fun p =>
      match invEmb emb p.1 with
      | some w₀ => decodeW (w₀, p.2)
      | none => defaultOut }

lemma compileUncontrolledAbstractProg_queryCount {W : Type} [Fintype W]
    [DecidableEq W] [Zero W] {n : ℕ} {Out : Type}
    (steps : List (UncontrolledAbstractStep W n))
    (decodeW : W × QubitVec n → Out) (defaultOut : Out) :
    (compileUncontrolledAbstractProg steps decodeW defaultOut).queryCount = queryCount steps := by
  unfold compileUncontrolledAbstractProg UncontrolledStatePrepProgram.queryCount queryCount
  rw [List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun s _ => compileStep_isQuery _ s

lemma compileUncontrolledAbstractProg_probEvent {W : Type} [Fintype W]
    [DecidableEq W] [Zero W] {n : ℕ} {Out : Type}
    (steps : List (UncontrolledAbstractStep W n))
    (decodeW : W × QubitVec n → Out) (defaultOut : Out)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (E : Out → Prop) [DecidablePred E] :
    probEvent ((compileUncontrolledAbstractProg steps decodeW defaultOut).runLaw U_prep hU)
      (fun z => E ((compileUncontrolledAbstractProg steps decodeW defaultOut).decode z)) =
    ∑ p : W × QubitVec n,
      if E (decodeW p) then
        ‖(evalUnitary steps U_prep *ᵥ
            (ketTensor (stdBasisKet W 0) (stdBasisKet (QubitVec n) 0)).vec) p‖ ^ 2
      else 0 := by
  classical
  let w := Nat.clog 2 (Fintype.card W)
  let emb : W ↪ QubitVec w := Classical.choose (exists_embed_work_zero_uc (W := W))
  have hemb0 : emb 0 = 0 := Classical.choose_spec (exists_embed_work_zero_uc (W := W))
  let prog := compileUncontrolledAbstractProg steps decodeW defaultOut
  have hcomp := compileSteps_evalUnitary_emb emb steps U_prep
  have hket_eq : ∀ (y : QubitVec w) (x : QubitVec n),
      (prog.evalKet U_prep hU).vec (y, x) =
        match invEmb emb y with
        | some w₀ => (evalUnitary steps U_prep *ᵥ
            (ketTensor (stdBasisKet W 0) (stdBasisKet (QubitVec n) 0)).vec) (w₀, x)
        | none => 0 := by
    intro y x
    change (UncontrolledQueryStep.evalUnitary (steps.map (compileStep emb)) U_prep *ᵥ
      (ketTensor (stdBasisKet (QubitVec w) 0) (stdBasisKet (QubitVec n) 0)).vec) (y, x) = _
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : QubitVec w)]
    · rw [Finset.sum_eq_single (0 : QubitVec n)]
      · have h0 : (ketTensor (stdBasisKet (QubitVec w) 0) (stdBasisKet (QubitVec n) 0)).vec (0, 0) = 1 := by
          simp [ketTensor, stdBasisKet]
        rw [h0, mul_one, ← hemb0]
        cases hinv : invEmb emb y with
        | none => exact hcomp.2 y 0 x 0 hinv
        | some w₀ =>
          have hy : y = emb w₀ := ((invEmb_eq_some_iff emb y w₀).mp hinv).symm
          rw [hy, hcomp.1 w₀ 0 x 0]
          symm
          dsimp only
          rw [Finset.sum_eq_single (0 : W)]
          · rw [Finset.sum_eq_single (0 : QubitVec n)]
            · simp [ketTensor, stdBasisKet]
            · intro q _ hq; simp [ketTensor, stdBasisKet, hq]
            · simp
          · intro w' _ hw'; refine Finset.sum_eq_zero fun q _ => by simp [ketTensor, stdBasisKet, hw']
          · simp
      · intro q _ hq; simp [ketTensor, stdBasisKet, hq]
      · simp
    · intro y' _ hy'; refine Finset.sum_eq_zero fun q _ => by simp [ketTensor, stdBasisKet, hy']
    · simp
  change ∑ p ∈ Finset.univ.filter (fun z => E (prog.decode z)), (prog.runLaw U_prep hU p : ℝ) = _
  rw [Finset.sum_filter]
  simp_rw [UncontrolledStatePrepProgram.runLaw_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hsub_lhs :
      (∑ y : QubitVec w, ∑ x : QubitVec n,
        if E (prog.decode (y, x)) then ‖(prog.evalKet U_prep hU).vec (y, x)‖ ^ 2 else 0) =
      ∑ y ∈ Finset.univ.image emb, ∑ x : QubitVec n,
        if E (prog.decode (y, x)) then ‖(prog.evalKet U_prep hU).vec (y, x)‖ ^ 2 else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    refine Finset.sum_eq_zero fun x _ => ?_
    have hnone : invEmb emb y = none := by
      rw [invEmb_eq_none_iff]
      intro w₀ hw₀; exact hy (Finset.mem_image.mpr ⟨w₀, Finset.mem_univ w₀, hw₀⟩)
    have hvec := hket_eq y x
    rw [hnone] at hvec
    simp [hvec]
  trans (∑ y ∈ Finset.univ.image emb, ∑ x : QubitVec n,
      if E (prog.decode (y, x)) then ‖(prog.evalKet U_prep hU).vec (y, x)‖ ^ 2 else 0)
  · exact hsub_lhs
  rw [Finset.sum_image (fun _ _ _ _ h => emb.injective h)]
  refine Finset.sum_congr rfl fun w₀ _ => Finset.sum_congr rfl fun x _ => ?_
  have hvec := hket_eq (emb w₀) x
  rw [invEmb_apply_emb] at hvec
  have hdec : prog.decode (emb w₀, x) = decodeW (w₀, x) := by
    change (match invEmb emb (emb w₀) with | some w' => decodeW (w', x) | none => defaultOut) = _
    rw [invEmb_apply_emb]
  by_cases hE : E (decodeW (w₀, x))
  · have hE' : E (prog.decode (emb w₀, x)) := hdec ▸ hE
    simp [hE, hE', hvec]
  · have hE' : ¬ E (prog.decode (emb w₀, x)) := fun h => hE (hdec ▸ h)
    simp [hE, hE']

end UncontrolledAbstractStep

end UncontrolledQueryModel

/-! ## Section 2: Uncontrolled High-Variance Huggins Coherent Gradient Engine -/

section UncontrolledHugginsEngine

open UncontrolledAbstractStep

/-- Structural characterization of `List (AbstractQueryStep W n)` circuits whose controlled oracle
    calls occur ONLY in cancellable conjugations (`[.callCtrlU c, .localU M, .callCtrlUAdj c]` with
    `IsCtrlIdentityOnFalse c M`), hence compile **losslessly** into `List (UncontrolledAbstractStep W n)`
    with identical `queryCount` and identical unitary matrix for EVERY `U_prep ∈ unitaryGroup`! -/
def IsDecontrollable {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (steps : List (AbstractQueryStep W n)) : Prop :=
  ∃ usteps : List (UncontrolledAbstractStep W n),
    queryCount usteps = AbstractQueryStep.queryCount steps ∧
    ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ),
      U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ →
      evalUnitary usteps U_prep = AbstractQueryStep.evalUnitary steps U_prep

lemma isDecontrollable_nil {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} :
    IsDecontrollable ([] : List (AbstractQueryStep W n)) :=
  ⟨[], rfl, fun _ _ => rfl⟩

lemma isDecontrollable_localU {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (U : Matrix (W × QubitVec n) (W × QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (W × QubitVec n) ℂ) :
    IsDecontrollable ([AbstractQueryStep.localU U hU] : List (AbstractQueryStep W n)) :=
  ⟨[.localU U hU], rfl, fun _ _ => rfl⟩

lemma isDecontrollable_append {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    {l₁ l₂ : List (AbstractQueryStep W n)}
    (h₁ : IsDecontrollable l₁) (h₂ : IsDecontrollable l₂) :
    IsDecontrollable (l₁ ++ l₂) := by
  rcases h₁ with ⟨u₁, hq₁, he₁⟩
  rcases h₂ with ⟨u₂, hq₂, he₂⟩
  refine ⟨u₁ ++ u₂, ?_, fun U hU => ?_⟩
  · rw [queryCount_append, AbstractQueryStep.queryCount_append, hq₁, hq₂]
  · rw [evalUnitary_append, AbstractQueryStep.evalUnitary_append, he₁ U hU, he₂ U hU]

lemma isDecontrollable_cons_localU {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (U : Matrix (W × QubitVec n) (W × QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (W × QubitVec n) ℂ)
    {rest : List (AbstractQueryStep W n)} (hrest : IsDecontrollable rest) :
    IsDecontrollable (AbstractQueryStep.localU U hU :: rest) :=
  isDecontrollable_append (isDecontrollable_localU U hU) hrest

lemma isDecontrollable_invertSteps {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    {l : List (AbstractQueryStep W n)} (hl : IsDecontrollable l) :
    IsDecontrollable (WUP.ADAPTGradients.invertSteps l) := by
  rcases hl with ⟨u, hq, he⟩
  refine ⟨UncontrolledAbstractStep.invertSteps u, ?_, fun U hU => ?_⟩
  · rw [UncontrolledAbstractStep.invertSteps_queryCount, WUP.ADAPTGradients.invertSteps_queryCount, hq]
  · rw [UncontrolledAbstractStep.invertSteps_evalUnitary, WUP.ADAPTGradients.invertSteps_evalUnitary, he U hU]

lemma isDecontrollable_repeatSteps {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (r : ℕ) {l : List (AbstractQueryStep W n)} (hl : IsDecontrollable l) :
    IsDecontrollable (WUP.ADAPTGradients.repeatSteps r l) := by
  rcases hl with ⟨u, hq, he⟩
  refine ⟨UncontrolledAbstractStep.repeatSteps r u, ?_, fun U hU => ?_⟩
  · rw [UncontrolledAbstractStep.repeatSteps_queryCount, WUP.ADAPTGradients.repeatSteps_queryCount, hq]
  · rw [UncontrolledAbstractStep.repeatSteps_evalUnitary, WUP.ADAPTGradients.repeatSteps_evalUnitary, he U hU]

lemma isDecontrollable_equivSteps {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {n : ℕ}
    (e : W₁ ≃ W₂) {l : List (AbstractQueryStep W₁ n)} (hl : IsDecontrollable l) :
    IsDecontrollable (WUP.ADAPTGradients.equivSteps e l) := by
  rcases hl with ⟨u, hq, he⟩
  refine ⟨UncontrolledAbstractStep.equivSteps e u, ?_, fun U hU => ?_⟩
  · rw [UncontrolledAbstractStep.equivSteps_queryCount, WUP.ADAPTGradients.equivSteps_queryCount, hq]
  · rw [UncontrolledAbstractStep.equivSteps_evalUnitary, WUP.ADAPTGradients.equivSteps_evalUnitary, he U hU]

lemma isDecontrollable_liftTrue {C W : Type} [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] {n : ℕ}
    {l : List (AbstractQueryStep W n)} (hl : IsDecontrollable l) :
    IsDecontrollable (liftCtrlSteps (fun _ : C => true) l) := by
  rcases hl with ⟨u, hq, he⟩
  refine ⟨liftIdSteps (C := C) u, ?_, fun U hU => ?_⟩
  · rw [liftIdSteps_queryCount, liftCtrlSteps_queryCount, hq]
  · rw [liftIdSteps_evalUnitary, liftCtrlSteps_evalUnitary, he U hU]

/-- `liftCtrlSteps cond (uBlockSteps w hS W hW)` is `IsDecontrollable` via our 2-query
    uncontrolled conjugation `conjCtrlUAdjSteps`! -/
lemma isDecontrollable_ctrl_uBlock {C : Type} [Fintype C] [DecidableEq C]
    {n m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (cond : C → Bool)
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    IsDecontrollable (liftCtrlSteps cond (uBlockSteps w hS W hW)) := by
  let hP := uBlockPrepMat_unitary (n := n) (Grid := Grid) w hS
  let hSmat := uBlockSelMat_unitary w W hW
  let usteps : List (UncontrolledAbstractStep (C × (Qubit × Fin (m' + 1) × Grid)) n) :=
    [ .localU (liftCtrlMatrix cond (uBlockPrepMat (n := n) (Grid := Grid) w))
        (liftCtrlMatrix_unitary cond hP) ] ++
    conjCtrlUAdjSteps cond (uBlockSelMat w W) hSmat ++
    [ .localU (liftCtrlMatrix cond (uBlockPrepMat (n := n) (Grid := Grid) w)ᴴ)
        (liftCtrlMatrix_unitary cond (unitaryGroup_conjTranspose_mem hP)) ]
  refine ⟨usteps, ?_, fun U hU => ?_⟩
  · rw [liftCtrlSteps_queryCount, uBlockSteps_queryCount]; rfl
  · dsimp only [usteps]
    rw [evalUnitary_append, evalUnitary_append,
      conjCtrlUAdjSteps_evalUnitary cond (uBlockSelMat w W) hSmat hU]
    simp only [evalUnitary, Matrix.one_mul, toUnitary]
    rw [liftCtrlSteps_evalUnitary]
    simp only [uBlockSteps, AbstractQueryStep.evalUnitary, Matrix.one_mul,
      AbstractQueryStep.toUnitary]
    simp only [← liftCtrlMatrix_mul, Matrix.mul_assoc]

lemma isDecontrollable_ctrlTaylorStepSteps {n m_sim m' : ℕ} {Grid : Type}
    [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ) (j : ℕ) :
    IsDecontrollable (ctrlTaylorStepSteps (m_sim := m_sim) w hS W hW j) := by
  unfold ctrlTaylorStepSteps
  exact isDecontrollable_append (isDecontrollable_ctrl_uBlock _ w hS W hW)
    (isDecontrollable_localU _ _)

lemma isDecontrollable_ctrlTaylorPrefixSteps {n m_sim m' : ℕ} {Grid : Type}
    [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ) (t : ℕ) :
    IsDecontrollable (ctrlTaylorPrefixSteps (m_sim := m_sim) w hS W hW t) := by
  induction t with
  | zero => exact isDecontrollable_nil
  | succ t ih =>
    unfold ctrlTaylorPrefixSteps
    exact isDecontrollable_append ih (isDecontrollable_ctrlTaylorStepSteps w hS W hW t)

lemma isDecontrollable_cleanSimSteps {n m_sim m' : ℕ} {Grid : Type}
    [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (t : ℝ) (r : ℕ) (hx : |t / (r : ℝ)| ≤ 1 / 2) :
    IsDecontrollable (cleanSimSteps (m_sim := m_sim) w hS W hW t r hx) := by
  unfold cleanSimSteps
  dsimp only
  refine isDecontrollable_repeatSteps r ?_
  refine isDecontrollable_append ?_ (isDecontrollable_localU _ _)
  refine isDecontrollable_append ?_ ?_
  · refine isDecontrollable_append ?_ (isDecontrollable_localU _ _)
    refine isDecontrollable_append ?_ (isDecontrollable_invertSteps ?_)
    · refine isDecontrollable_append ?_ (isDecontrollable_localU _ _)
      exact isDecontrollable_append
        (isDecontrollable_append (isDecontrollable_localU _ _)
          (isDecontrollable_ctrlTaylorPrefixSteps w hS W hW m_sim))
        (isDecontrollable_cons_localU _ _ (isDecontrollable_localU _ _))
    · exact isDecontrollable_append
        (isDecontrollable_append (isDecontrollable_localU _ _)
          (isDecontrollable_ctrlTaylorPrefixSteps w hS W hW m_sim))
        (isDecontrollable_cons_localU _ _ (isDecontrollable_localU _ _))
  · exact isDecontrollable_append
      (isDecontrollable_append (isDecontrollable_localU _ _)
        (isDecontrollable_ctrlTaylorPrefixSteps w hS W hW m_sim))
      (isDecontrollable_cons_localU _ _ (isDecontrollable_localU _ _))

lemma isDecontrollable_oneSlotSteps {n b_med m_sim m' : ℕ} {Grid : Type}
    [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (t : ℝ) (r_sim : ℕ) (hx : |t / (r_sim : ℝ)| ≤ 1 / 2)
    (invQFT : Matrix Grid Grid ℂ) (hInvQFT : invQFT ∈ Matrix.unitaryGroup Grid ℂ)
    (i : Fin b_med) :
    IsDecontrollable (oneSlotSteps (m_sim := m_sim) w hS W hW t r_sim hx invQFT hInvQFT i) := by
  unfold oneSlotSteps
  exact isDecontrollable_cons_localU _ _
    (isDecontrollable_append
      (isDecontrollable_equivSteps _
        (isDecontrollable_liftTrue (isDecontrollable_cleanSimSteps w hS W hW t r_sim hx)))
      (isDecontrollable_localU _ _))

lemma isDecontrollable_multiSlotPrefixSteps {n b_med m_sim m' : ℕ} {Grid : Type}
    [Fintype Grid] [DecidableEq Grid]
    (w : Fin (m' + 1) → ℝ) (hS : 0 < ∑ r : Fin (m' + 1), |w r|)
    (W : Fin (m' + 1) → Grid → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hW : ∀ r g, W r g ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (t : ℝ) (r_sim : ℕ) (hx : |t / (r_sim : ℝ)| ≤ 1 / 2)
    (invQFT : Matrix Grid Grid ℂ) (hInvQFT : invQFT ∈ Matrix.unitaryGroup Grid ℂ)
    (k : ℕ) (hk : k ≤ b_med) :
    IsDecontrollable (multiSlotPrefixSteps (m_sim := m_sim) w hS W hW t r_sim hx invQFT hInvQFT k hk) := by
  induction k with
  | zero => exact isDecontrollable_nil
  | succ k ih =>
    unfold multiSlotPrefixSteps
    exact isDecontrollable_append (ih (Nat.le_of_succ_le hk))
      (isDecontrollable_oneSlotSteps w hS W hW t r_sim hx invQFT hInvQFT ⟨k, hk⟩)

private def idealPrefixEucUC {n b_med m_sim m' : ℕ} {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    [Zero Grid] (φ_out : Grid → ℂ) (k : ℕ) :
    EuclideanSpace ℂ (MultiRunWork b_med m_sim m' Grid × QubitVec n) :=
  WithLp.toLp 2 (fun p =>
    if p.1.2 = 0 ∧ p.2 = 0 then
      ∏ j : Fin b_med, if j.val < k then φ_out (p.1.1 j) else (if p.1.1 j = 0 then 1 else 0)
    else 0)

private lemma idealPrefixEuc_prob_eq_prodPi_uc {n b_med m_sim m' : ℕ} {Grid : Type}
    [Fintype Grid] [DecidableEq Grid] [Zero Grid]
    (φ_out : Ket Grid) (E : (Fin b_med → Grid) → Prop) [DecidablePred E] :
    (∑ p : MultiRunWork b_med m_sim m' Grid × QubitVec n,
      if E p.1.1 then ‖(idealPrefixEucUC (n := n) (b_med := b_med) (m_sim := m_sim) (m' := m')
        φ_out.vec b_med).ofLp p‖ ^ 2 else 0) =
    probEvent (probProdPi (fun _ : Fin b_med =>
      (stdBasisPOVM Grid).measure (MState.pure φ_out))) E := by
  unfold probEvent
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single (0 : SimAncCore m_sim m')]
  · rw [Finset.sum_eq_single (0 : QubitVec n)]
    · by_cases hE : E f
      · simp only [hE, ↓reduceIte, idealPrefixEucUC, and_self, probProdPi]
        have hlt : ∀ j : Fin b_med, j.val < b_med := fun j => j.isLt
        simp only [hlt, ↓reduceIte]
        rw [norm_prod, ← Finset.prod_pow]
        change _ = (∏ j : Fin b_med, ((stdBasisPOVM Grid).measure (MState.pure φ_out) (f j) : ℝ))
        refine Finset.prod_congr rfl fun j _ => by rw [stdBasisPOVM_measure_pure]
      · simp [hE]
    · intro q _ hq; simp [idealPrefixEucUC, hq]
    · simp
  · intro anc _ hanc
    refine Finset.sum_eq_zero fun q _ => by simp [idealPrefixEucUC, hanc]
  · simp

/-- **End-to-End Uncontrolled Median-Boosted Coherent Gradient Program:**
    Identical query count `b_med * (6 * r_sim * m_sim)` and `≥ 2/3` accuracy guarantee to
    `build_median_query_program`, using ONLY `UncontrolledStatePrepProgram` (ZERO controlled
    unknown calls!). -/
theorem build_median_uncontrolled_program {n M N' m' : ℕ} (_hM : 1 ≤ M)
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
    ∃ prog : UncontrolledStatePrepProgram n (Fin M → ℝ),
      prog.queryCount = b_med * (6 * r_sim * m_sim) ∧
      ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
        (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_prep hU) (fun z =>
          ∀ j : Fin M, |prog.decode z j - (MState.pure ψ).exp_val (G j)| ≤ ε) := by
  intro k_med b_med
  let Grid := Fin M → Fin (N' + 1)
  have hx : |t_sim / (r_sim : ℝ)| ≤ 1 / 2 := by
    have hr_pos : (0 : ℝ) < r_sim := Nat.cast_pos.mpr (by omega)
    rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]; linarith
  obtain ⟨steps, hq_steps, heval_steps⟩ :=
    isDecontrollable_multiSlotPrefixSteps (b_med := b_med) (m_sim := m_sim) w hS W hW
      t_sim r_sim hx invQFT hInvQFT b_med le_rfl
  let decodeW : MultiRunWork b_med m_sim m' Grid × QubitVec n → (Fin M → ℝ) :=
    fun p j => realMedian (fun i : Fin b_med => decodeCoord (p.1.1 i j))
  let prog := compileUncontrolledAbstractProg steps decodeW (fun _ => 0)
  refine ⟨prog, ?_, ?_⟩
  · rw [compileUncontrolledAbstractProg_queryCount, hq_steps, multiSlotPrefixSteps_queryCount]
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
    let ξ_sim : ℝ := 1 / (16 * (b_med : ℝ))
    have hξ0 : 0 < ξ_sim := by dsimp only [ξ_sim, b_med]; positivity
    have hξ1 : ξ_sim < 1 := by
      dsimp only [ξ_sim, b_med]
      rw [div_lt_one (by positivity)]
      have : (1 : ℝ) ≤ (2 * k_med + 1 : ℕ) := by exact_mod_cast (show 1 ≤ 2 * k_med + 1 by omega)
      linarith
    have hvec_err_orig := multiSlotPrefixSteps_vec_err (b_med := b_med) (m_sim := m_sim) w hS W hW
      t_sim r_sim hξ0 hξ1 hr1 hrt hm invQFT hInvQFT U_prep hU H_diag hH_block b_med le_rfl
    let u_euc : EuclideanSpace ℂ (MultiRunWork b_med m_sim m' Grid × QubitVec n) :=
      WithLp.toLp 2 (evalUnitary steps U_prep *ᵥ
        (ketTensor (stdBasisKet (MultiRunWork b_med m_sim m' Grid) 0) (stdBasisKet (QubitVec n) 0)).vec)
    let v_euc : EuclideanSpace ℂ (MultiRunWork b_med m_sim m' Grid × QubitVec n) :=
      idealPrefixEucUC (n := n) (b_med := b_med) (m_sim := m_sim) (m' := m') φ_out.vec b_med
    have hu_norm : ‖u_euc‖ = 1 := by
      have hU_mem := evalUnitary_mem steps hU
      have hket : vecNormSq (evalUnitary steps U_prep *ᵥ
          (ketTensor (stdBasisKet (MultiRunWork b_med m_sim m' Grid) 0)
            (stdBasisKet (QubitVec n) 0)).vec) = 1 := by
        rw [vecNormSq_unitary_mulVec hU_mem]
        exact vecNormSq_ket _
      have hsq : ‖u_euc‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; exact hket
      nlinarith [norm_nonneg u_euc]
    have hv_norm : ‖v_euc‖ = 1 := by
      have hsq : ‖v_euc‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have h1 := idealPrefixEuc_prob_eq_prodPi_uc (n := n) (b_med := b_med) (m_sim := m_sim)
          (m' := m') φ_out (fun _ => True)
        simp only [↓reduceIte, probEvent, Finset.filter_true] at h1
        rw [h1]
        exact (probProdPi (fun _ : Fin b_med =>
          (stdBasisPOVM Grid).measure (MState.pure φ_out))).normalized
      nlinarith [norm_nonneg v_euc]
    have hdiff_le : ‖u_euc - v_euc‖ ≤ 1 / 16 := by
      have hφ_eq : φ_out.vec =
          (invQFT * unitaryEvol H_diag t_sim * invQFTᴴ) *ᵥ (stdBasisKet Grid 0).vec := rfl
      have hle : ‖u_euc - v_euc‖ ≤ (b_med : ℝ) * ξ_sim := by
        dsimp only [u_euc, v_euc]; rw [heval_steps U_prep hU, hφ_eq]; exact hvec_err_orig
      have hb_pos : (0 : ℝ) < b_med := Nat.cast_pos.mpr (by dsimp only [b_med]; omega)
      have hprod : (b_med : ℝ) * ξ_sim = 1 / 16 := by
        dsimp only [ξ_sim]; field_simp [hb_pos.ne']
      linarith
    classical
    let GoodOut : (Fin M → ℝ) → Prop := fun est =>
      ∀ j : Fin M, |est j - (MState.pure ψ).exp_val (G j)| ≤ ε
    let GoodGrid : (Fin b_med → Grid) → Prop := fun f =>
      ∀ j : Fin M, |realMedian (fun i : Fin b_med => decodeCoord (f i j)) -
        (MState.pure ψ).exp_val (G j)| ≤ ε
    have hprog_eq : probEvent (prog.runLaw U_prep hU) (fun z => GoodOut (prog.decode z)) =
        ∑ p : MultiRunWork b_med m_sim m' Grid × QubitVec n,
          if GoodGrid p.1.1 then ‖u_euc.ofLp p‖ ^ 2 else 0 :=
      compileUncontrolledAbstractProg_probEvent steps decodeW (fun _ => 0) U_prep hU GoodOut
    have htv := pure_event_prob_sub_le_norm u_euc v_euc hu_norm hv_norm (fun p => GoodGrid p.1.1)
    have hideal_eq :
        (∑ p : MultiRunWork b_med m_sim m' Grid × QubitVec n,
          if GoodGrid p.1.1 then ‖v_euc.ofLp p‖ ^ 2 else 0) =
        probEvent (probProdPi (fun _ : Fin b_med =>
          (stdBasisPOVM Grid).measure (MState.pure φ_out))) GoodGrid :=
      idealPrefixEuc_prob_eq_prodPi_uc φ_out GoodGrid
    let singleDist := (stdBasisPOVM Grid).measure (MState.pure φ_out)
    let prodDist := probProdPi (fun _ : Fin b_med => singleDist)
    let gVal : Fin M → ℝ := fun j => (MState.pure ψ).exp_val (G j)
    have hfail_j : ∀ j : Fin M,
        probEvent prodDist (fun f =>
          ε < |realMedian (fun i : Fin b_med => decodeCoord (f i j)) - gVal j|) ≤
        (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k_med := by
      intro j
      have hamp := lem_median_amp k_med (fun _ : Fin b_med => singleDist)
        (fun _ x => ε < |decodeCoord (x j) - gVal j|) (by norm_num : (0 : ℝ) ≤ 1 / 8)
        (fun _ => hsingle U_prep hU j)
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
              (if ¬ (ε < |decodeCoord (f i j) - gVal j|) then 1 else 0) = 1 := fun i => by
            by_cases h : ε < |decodeCoord (f i j) - gVal j| <;> simp [h]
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
    have hunion : probEvent prodDist (fun f => ¬ GoodGrid f) ≤
        (M : ℝ) * ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k_med) := by
      have hbi := probEvent_biUnion_le prodDist (Finset.univ : Finset (Fin M))
        (fun j f => ε < |realMedian (fun i : Fin b_med => decodeCoord (f i j)) - gVal j|)
      have hmono : probEvent prodDist (fun f => ¬ GoodGrid f) ≤
          probEvent prodDist (fun f => ∃ j ∈ (Finset.univ : Finset (Fin M)),
            ε < |realMedian (fun i : Fin b_med => decodeCoord (f i j)) - gVal j|) :=
        probEvent_mono prodDist fun f hf => by
          simp only [GoodGrid, not_forall, not_le] at hf
          rcases hf with ⟨j, hj⟩
          exact ⟨j, Finset.mem_univ j, hj⟩
      calc probEvent prodDist (fun f => ¬ GoodGrid f)
          ≤ ∑ j : Fin M, probEvent prodDist (fun f =>
              ε < |realMedian (fun i : Fin b_med => decodeCoord (f i j)) - gVal j|) :=
            hmono.trans hbi
        _ ≤ ∑ _j : Fin M, (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k_med := Finset.sum_le_sum fun j _ => hfail_j j
        _ = (M : ℝ) * ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k_med) := by simp
    have hM_quarter : (M : ℝ) * ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k_med) ≤ 1 / 16 := by
      have hclog : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num) M
      have hclogR : (M : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 M := by exact_mod_cast hclog
      have hpow_eq : (1 / 2 : ℝ) ^ k_med = ((2 : ℝ) ^ Nat.clog 2 M)⁻¹ * (1 / 2 : ℝ) := by
        dsimp only [k_med]; rw [pow_succ, one_div, inv_pow]
      rw [hpow_eq]
      have hdiv : (M : ℝ) * ((2 : ℝ) ^ Nat.clog 2 M)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hclogR
      linarith
    have hcompl := probEvent_compl prodDist GoodGrid
    have hideal_ge : 15 / 16 ≤ probEvent prodDist GoodGrid := by linarith
    have hdiff_abs := (abs_le.mp htv).1
    rw [hprog_eq]
    linarith [hideal_eq, hdiff_abs, hdiff_le, hideal_ge]

private lemma huggins_query_count_bound_uc
    (C_core : ℝ) (hC_pos : 0 < C_core) (d_core : ℕ)
    (M r_sim m_sim : ℕ) (hM : 1 ≤ M)
    (X PL t_abs : ℝ) (hX1 : 1 < X) (hPL1 : 1 ≤ PL)
    (hM_le : (M : ℝ) ≤ max 2 ((M : ℝ) * (1 + X)))
    (hX_le : X ≤ max 2 ((M : ℝ) * (1 + X)))
    (hPL_eq : PL = paperLog (max 2 ((M : ℝ) * (1 + X))))
    (ht_le : t_abs ≤ C_core * X * PL ^ d_core)
    (hr_eq : r_sim = max 1 ⌈2 * t_abs⌉₊)
    (hm_eq : m_sim = ⌈2 * Real.logb 2 (4 * (r_sim : ℝ) / (1 / (16 * ((2 * (Nat.clog 2 M + 1) + 1 : ℕ) : ℝ))))⌉₊) :
    let k_med := Nat.clog 2 M + 1
    let b_med := 2 * k_med + 1
    let C_final := 500000 * (1 + C_core) * (1 + (d_core : ℝ)) * (1 + Real.logb 2 (1 + C_core))
    ((b_med * (6 * r_sim * m_sim) : ℕ) : ℝ) ≤ C_final * X * PL ^ (d_core + 2) := by
  intro k_med b_med C_final
  set L : ℝ := max 2 ((M : ℝ) * (1 + X))
  have hL_ge2 : (2 : ℝ) ≤ L := le_max_left 2 _
  have hL_pos : (0 : ℝ) < L := by linarith only [hL_ge2]
  have hlog2_L_le_PL : Real.logb 2 L ≤ PL := by
    rw [hPL_eq, paperLog]; exact le_max_right 1 _
  have hPL_le_L : PL ≤ L := by
    rw [hPL_eq, paperLog]
    apply max_le (by linarith only [hL_ge2])
    have hln2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hln2_hi : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_half : Real.log (L / 2) ≤ L / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hlog_L : Real.log L = Real.log (L / 2) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    nlinarith only [hln2_lo, hln2_hi, hlog_half, hlog_L, hL_ge2]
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
          ≤ L * L ^ (d_core + 1) := mul_le_mul hX_le hPL_d1 (by positivity) hL_pos.le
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
    have harg_ge1 : (1 : ℝ) ≤ 64 * (b_med : ℝ) * (r_sim : ℝ) := by nlinarith only [hb_pos, hr_pos]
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

/-- **Unconditional Uncontrolled Coherent Gradient Estimation (`operationalCoherentGrad_uncontrolled`):**
    Exact zero-control upgrade of `operationalCoherentGradInstance` (`[Huggins22, SI Thm. 2 & 6]`):
    for EVERY `(n, M, G, μ, ε)`, constructs ONE state-independent
    `UncontrolledStatePrepProgram n (Fin M → ℝ)` using ONLY ordinary `U` and `U†` calls (ZERO
    controlled unknown calls!), with the exact same polylogarithmic query bound and `≥ 2/3`
    simultaneous accuracy on every unknown `U_prep`! -/
theorem operationalCoherentGrad_uncontrolled :
    let coh := operationalCoherentGradInstance
    ∀ (n M : ℕ) (G : Fin M → HermitianMat (QubitVec n) ℂ) (μ : Fin M → ℝ)
      (_hG : ∀ j : Fin M, ‖(G j).mat‖ ≤ μ j) (_hμ : ∀ j : Fin M, 0 ≤ μ j)
      (ε : ℝ) (_hε : 0 < ε),
      ∃ prog : UncontrolledStatePrepProgram n (Fin M → ℝ),
        let muL2 := Real.sqrt (∑ j : Fin M, (μ j) ^ 2)
        (prog.queryCount : ℝ) ≤ coh.constC * (muL2 / ε) *
          (paperLog (max 2 ((M : ℝ) * (1 + muL2 / ε)))) ^ coh.logExp ∧
        ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
          (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
          let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
          (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_prep hU) (fun z =>
            ∀ j : Fin M, |prog.decode z j - (MState.pure ψ).exp_val (G j)| ≤ ε) := by
  intro coh n M G μ hG hμ ε hε
  set core := hugginsSingleRunCore
  set muL2 : ℝ := Real.sqrt (∑ j : Fin M, (μ j) ^ 2)
  have hmuL2_nn : 0 ≤ muL2 := Real.sqrt_nonneg _
  have hC_pos : 0 < coh.constC := coh.constC_pos
  by_cases hM0 : M = 0
  · refine ⟨UncontrolledStatePrepProgram.constOut n (fun _ => 0), ?_, ?_⟩
    · rw [UncontrolledStatePrepProgram.constOut_queryCount, Nat.cast_zero]
      have hPL_nn : 0 ≤ paperLog (max 2 ((M : ℝ) * (1 + muL2 / ε))) :=
        le_trans zero_le_one (paperLog_ge_one _)
      positivity
    · intro U_prep hU ψ
      have h1 := UncontrolledStatePrepProgram.constOut_probEvent_eq_one n (fun _ : Fin M => (0 : ℝ))
        U_prep hU (fun est => ∀ j : Fin M, |est j - (MState.pure ψ).exp_val (G j)| ≤ ε)
        (fun j => (hM0 ▸ j).elim0)
      linarith
  by_cases hsmall : muL2 ≤ ε
  · refine ⟨UncontrolledStatePrepProgram.constOut n (fun _ => 0), ?_, ?_⟩
    · rw [UncontrolledStatePrepProgram.constOut_queryCount, Nat.cast_zero]
      have hPL_nn : 0 ≤ paperLog (max 2 ((M : ℝ) * (1 + muL2 / ε))) :=
        le_trans zero_le_one (paperLog_ge_one _)
      positivity
    · intro U_prep hU ψ
      have hall : ∀ j : Fin M, |(0 : ℝ) - (MState.pure ψ).exp_val (G j)| ≤ ε := fun j => by
        rw [zero_sub, abs_neg]
        have hsq : (μ j) ^ 2 ≤ ∑ k : Fin M, (μ k) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have hμ_le : μ j ≤ muL2 := by
          rw [← Real.sqrt_sq (hμ j)]; exact Real.sqrt_le_sqrt hsq
        exact (exp_val_abs_le_opNorm (MState.pure ψ) (G j)).trans ((hG j).trans (hμ_le.trans hsmall))
      have h1 := UncontrolledStatePrepProgram.constOut_probEvent_eq_one n (fun _ : Fin M => (0 : ℝ))
        U_prep hU (fun est => ∀ j : Fin M, |est j - (MState.pure ψ).exp_val (G j)| ≤ ε) hall
      linarith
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
    build_median_uncontrolled_program hM1 G w hS W hW t_sim r_sim m_sim invQFT hInvQFT
      decodeCoord hr1 hrt hm hsingle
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
  exact huggins_query_count_bound_uc core.coreConst core.coreConst_pos core.coreLogExp
    M r_sim m_sim hM1 (muL2 / ε) (paperLog (max 2 ((M : ℝ) * (1 + muL2 / ε)))) |t_sim|
    hX1 hPL1 hM_le hX_le rfl ht_le rfl rfl

/-- **High-Variance Branch (`Õ(L n^{3/2})`) in the Uncontrolled Preparation-Oracle Model:**
    Specializes `operationalCoherentGrad_uncontrolled` to `FullExcPool n` via
    `fermionic_pool_mu_l2_bound`, returning ONE state-independent
    `UncontrolledStatePrepProgram n (FullExcPool n → ℝ)`! -/
theorem prop_gradient_cost_query_ub_uncontrolled_high
    {n : ℕ} (hn : 1 ≤ n) (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε : ℝ} (hε : 0 < ε) :
    let coh := operationalCoherentGradInstance
    let L := H.lambdaH / ε
    ∃ prog : UncontrolledStatePrepProgram n (FullExcPool n → ℝ),
      (prog.queryCount : ℝ) ≤ (10 * coh.constC) * L * ((n : ℝ) * Real.sqrt (n : ℝ)) *
        (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp ∧
      ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
        (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_prep hU) (fun z =>
          ∀ e : FullExcPool n, |prog.decode z e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε) := by
  intro coh L
  let K := Fintype.card (FullExcPool n)
  let ePool : Fin K ≃ FullExcPool n := (Fintype.equivFin (FullExcPool n)).symm
  let G : Fin K → HermitianMat (QubitVec n) ℂ := fun j => poolCommOp H.mat (ePool j)
  let μ : Fin K → ℝ := fun j => poolAnticommWeight H (ePool j)
  have hbound := fermionic_pool_mu_l2_bound hn H
  have hG : ∀ j : Fin K, ‖(G j).mat‖ ≤ μ j := fun j => hbound.2.1 (ePool j)
  have hμ : ∀ j : Fin K, 0 ≤ μ j := fun j => (hbound.1 (ePool j)).1
  obtain ⟨progK, hqK, haccK⟩ := operationalCoherentGrad_uncontrolled n K G μ hG hμ ε hε
  refine ⟨progK.mapDecode (fun v e => v (ePool.symm e)), ?_, ?_⟩
  · rw [UncontrolledStatePrepProgram.mapDecode_queryCount]
    have hsum_eq : ∑ j : Fin K, (μ j) ^ 2 = ∑ e : FullExcPool n, (poolAnticommWeight H e) ^ 2 :=
      Equiv.sum_comp ePool (fun e => (poolAnticommWeight H e) ^ 2)
    have hmuL2_le : Real.sqrt (∑ j : Fin K, (μ j) ^ 2) ≤ 10 * (n : ℝ) * Real.sqrt (n : ℝ) * H.lambdaH := by
      rw [hsum_eq]; exact hbound.2.2.2.2
    have hdiv_le : Real.sqrt (∑ j : Fin K, (μ j) ^ 2) / ε ≤ 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      calc Real.sqrt (∑ j : Fin K, (μ j) ^ 2) / ε
          ≤ (10 * (n : ℝ) * Real.sqrt (n : ℝ) * H.lambdaH) / ε :=
            div_le_div_of_nonneg_right hmuL2_le hε.le
        _ = 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)) := by dsimp only [L]; ring
    have hK_le : (K : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast card_fullExcPool_le n hn
    have hmuL2_nn : 0 ≤ Real.sqrt (∑ j : Fin K, (μ j) ^ 2) / ε :=
      div_nonneg (Real.sqrt_nonneg _) hε.le
    have harg_le : max 2 ((K : ℝ) * (1 + Real.sqrt (∑ j : Fin K, (μ j) ^ 2) / ε)) ≤
        max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))) := by
      refine max_le_max_left 2 ?_
      exact mul_le_mul hK_le (by linarith) (by linarith) (by positivity)
    have hlog_le : paperLog (max 2 ((K : ℝ) * (1 + Real.sqrt (∑ j : Fin K, (μ j) ^ 2) / ε))) ≤
        paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ))))) :=
      paperLog_mono (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)) harg_le
    have hpow_le : (paperLog (max 2 ((K : ℝ) * (1 + Real.sqrt (∑ j : Fin K, (μ j) ^ 2) / ε)))) ^ coh.logExp ≤
        (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp :=
      pow_le_pow_left₀ (paperLog_pos _).le hlog_le coh.logExp
    have hC := coh.constC_pos.le
    calc (progK.queryCount : ℝ)
        ≤ coh.constC * (Real.sqrt (∑ j : Fin K, (μ j) ^ 2) / ε) *
            (paperLog (max 2 ((K : ℝ) * (1 + Real.sqrt (∑ j : Fin K, (μ j) ^ 2) / ε)))) ^ coh.logExp := hqK
      _ ≤ coh.constC * (10 * L * ((n : ℝ) * Real.sqrt (n : ℝ))) *
            (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le hC) hpow_le
            (pow_nonneg (paperLog_pos _).le _) (by positivity)
      _ = (10 * coh.constC) * L * ((n : ℝ) * Real.sqrt (n : ℝ)) *
            (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp := by ring
  · intro U_prep hU ψ
    rw [UncontrolledStatePrepProgram.mapDecode_runLaw]
    refine (haccK U_prep hU).trans (probEvent_mono _ fun z hz e => ?_)
    have h := hz (ePool.symm e)
    simpa only [UncontrolledStatePrepProgram.mapDecode, G, ePool.apply_symm_apply] using h

end UncontrolledHugginsEngine

/-! ## Section 3: Explicit Hermitian LCU Block Encoding Derived from Known `FermionicObjective n` -/

section FermionicObjectiveBlockEncoding

/-- **Explicit Hermitian LCU Block Encoding of ANY Known `FermionicObjective n`:**
    Given any `H : FermionicObjective n` with `0 < H.lambdaH`, derives a concrete ancilla count
    `a_H = Nat.clog 2 (max 1 (Fintype.card H.ι))` and an explicit known unitary
    `U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ` that is simultaneously unitary,
    Hermitian, and an exact error-`0` scale-`1` block encoding of `λ_H⁻¹ H.mat`! -/
theorem fermionicObjective_lcu_block_encoding {n : ℕ}
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH) :
    let a_H : ℕ := Nat.clog 2 (max 1 (Fintype.card H.ι))
    ∃ (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ),
      U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ ∧
      U_H.IsHermitian ∧
      IsBlockEncoding U_H (((H.lambdaH⁻¹ : ℝ) : ℂ) • H.mat.mat) 1 0 := by
  intro a_H
  let A := Fintype.card H.ι
  let eIdx : Fin A ≃ H.ι := (Fintype.equivFin H.ι).symm
  let c : Fin A → ℝ := fun a => H.coeff (eIdx a)
  let Q : Fin A → Matrix (QubitVec n) (QubitVec n) ℂ := fun a => majoranaWord n (H.supp (eIdx a))
  have hlam_eq : ∑ a : Fin A, |c a| = H.lambdaH :=
    Equiv.sum_comp eIdx (fun x => |H.coeff x|)
  have hQ_herm : ∀ a : Fin A, (Q a)ᴴ = Q a := fun a => majoranaWord_hermitian n (H.supp (eIdx a))
  have hQ_sq : ∀ a : Fin A, Q a * Q a = 1 := fun a => majoranaWord_sq_one n (H.supp (eIdx a))
  have hle_pow : A ≤ Fintype.card (QubitVec a_H) := by
    have h1 : max 1 A ≤ 2 ^ a_H := Nat.le_pow_clog (by norm_num) _
    have h2 : A ≤ max 1 A := le_max_right _ _
    have hc : Fintype.card (QubitVec a_H) = 2 ^ a_H := by simp [QubitVec]
    omega
  let emb : Fin A ↪ QubitVec a_H :=
    (Fin.castLEOrderEmb hle_pow).toEmbedding.trans (Fintype.equivFin (QubitVec a_H)).symm.toEmbedding
  let α : Ket (QubitVec a_H) :=
    ⟨fun q => ∑ a : Fin A, if emb a = q then ((Real.sqrt (|c a| / H.lambdaH) : ℝ) : ℂ) else 0, by
      have hterm : ∀ q : QubitVec a_H,
          ‖∑ a : Fin A, if emb a = q then ((Real.sqrt (|c a| / H.lambdaH) : ℝ) : ℂ) else 0‖ ^ 2 =
          ∑ a : Fin A, if emb a = q then |c a| / H.lambdaH else 0 := by
        intro q
        by_cases hq : ∃ a : Fin A, emb a = q
        · rcases hq with ⟨a₀, ha₀⟩
          rw [Finset.sum_eq_single a₀, Finset.sum_eq_single a₀]
          · simp only [ha₀, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.sqrt_nonneg _)]
            exact Real.sq_sqrt (div_nonneg (abs_nonneg _) hlam.le)
          · intro a _ ha
            have hne : emb a ≠ q := fun he => ha (emb.injective (he.trans ha₀.symm))
            simp [hne]
          · intro h; exact (h (Finset.mem_univ a₀)).elim
          · intro a _ ha
            have hne : emb a ≠ q := fun he => ha (emb.injective (he.trans ha₀.symm))
            simp [hne]
          · intro h; exact (h (Finset.mem_univ a₀)).elim
        · push Not at hq
          have h0 : (∑ a : Fin A, if emb a = q then ((Real.sqrt (|c a| / H.lambdaH) : ℝ) : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun a _ => by simp [hq a]
          have h0' : (∑ a : Fin A, if emb a = q then |c a| / H.lambdaH else 0) = 0 :=
            Finset.sum_eq_zero fun a _ => by simp [hq a]
          rw [h0, h0']; simp
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hinner : ∀ a : Fin A,
          (∑ q : QubitVec a_H, if emb a = q then |c a| / H.lambdaH else 0) = |c a| / H.lambdaH := by
        intro a
        rw [Finset.sum_eq_single (emb a)]
        · simp
        · intro q _ hq; simp [Ne.symm hq]
        · simp
      simp_rw [hinner, ← Finset.sum_div, hlam_eq]
      exact div_self hlam.ne'⟩
  let V : Matrix (QubitVec a_H) (QubitVec a_H) ℂ := statePrepUnitaryOfKet α
  have hV_unit : V ∈ Matrix.unitaryGroup (QubitVec a_H) ℂ := statePrepUnitaryOfKet_mem α
  have hV_col0 : ∀ q : QubitVec a_H, V q 0 = α.vec q := fun q => by
    have h := congrFun (congrArg Ket.vec (statePrepUnitaryOfKet_apply_zero α)) q
    simpa [unitaryMulKet, Matrix.mulVec, dotProduct, stdBasisKet] using h
  let selBlock : QubitVec a_H → Matrix (QubitVec n) (QubitVec n) ℂ := fun q =>
    if hq : ∃ a : Fin A, emb a = q then
      let a := Classical.choose hq
      let sgn : ℂ := if 0 ≤ c a then 1 else -1
      sgn • Q a
    else 1
  have hsel_herm : ∀ q, (selBlock q)ᴴ = selBlock q := fun q => by
    dsimp only [selBlock]
    by_cases hq : ∃ a : Fin A, emb a = q
    · simp only [hq, ↓reduceDIte]
      set a := Classical.choose hq
      rw [Matrix.conjTranspose_smul, hQ_herm a]
      by_cases hc : 0 ≤ c a <;> simp [hc]
    · simp [hq]
  have hsel_sq : ∀ q, selBlock q * selBlock q = 1 := fun q => by
    dsimp only [selBlock]
    by_cases hq : ∃ a : Fin A, emb a = q
    · simp only [hq, ↓reduceDIte]
      set a := Classical.choose hq
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQ_sq a]
      by_cases hc : 0 ≤ c a <;> simp [hc]
    · simp [hq]
  let SEL : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ :=
    Matrix.of fun p₁ p₂ => if p₁.1 = p₂.1 then selBlock p₁.1 p₁.2 p₂.2 else 0
  have hSEL_herm : SELᴴ = SEL := by
    ext ⟨q₁, x₁⟩ ⟨q₂, x₂⟩
    simp only [SEL, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hq : q₁ = q₂
    · subst hq; simp only [↓reduceIte]; exact congrFun₂ (hsel_herm q₁) x₁ x₂
    · simp [hq, Ne.symm hq]
  have hSEL_unit : SEL ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hSEL_herm]
    ext ⟨q₁, x₁⟩ ⟨q₂, x₂⟩
    simp only [SEL, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.one_apply,
      Prod.mk.injEq]
    rw [Finset.sum_eq_single q₁]
    · simp only [↓reduceIte]
      by_cases hq : q₁ = q₂
      · subst hq; simp only [↓reduceIte, true_and]
        exact congrFun₂ (hsel_sq q₁) x₁ x₂
      · simp [hq]
    · intro q _ hq; refine Finset.sum_eq_zero fun x _ => by simp [Ne.symm hq]
    · simp
  let PREP : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ :=
    V ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)
  have hPREP_unit : PREP ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hV1 : V * Vᴴ = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff).mp hV_unit; rwa [Matrix.star_eq_conjTranspose] at h
    simp only [PREP, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hV1, Matrix.one_mul, Matrix.one_kronecker_one]
  let U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ :=
    PREPᴴ * SEL * PREP
  have hU_unit : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (unitaryGroup_conjTranspose_mem hPREP_unit) hSEL_unit)
      hPREP_unit
  have hU_herm : U_H.IsHermitian := by
    change (PREPᴴ * SEL * PREP)ᴴ = PREPᴴ * SEL * PREP
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hSEL_herm, Matrix.mul_assoc]
  have hzb : zeroBlock U_H = (((H.lambdaH⁻¹ : ℝ) : ℂ) • H.mat.mat) := by
    ext x₁ x₂
    simp only [zeroBlock, U_H, PREP, SEL, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply]
    have hinner : ∀ (q : QubitVec a_H) (x : QubitVec n),
        (∑ q' : QubitVec a_H, ∑ x' : QubitVec n,
          (star (V q' 0) * if x₁ = x' then (1 : ℂ) else 0) *
            (if q' = q then selBlock q' x' x else 0)) =
        star (V q 0) * selBlock q x₁ x := by
      intro q x
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single x₁]
        · simp
        · intro x' _ hx'; simp [Ne.symm hx']
        · simp
      · intro q' _ hq'; refine Finset.sum_eq_zero fun x' _ => by simp [hq']
      · simp
    simp_rw [hinner]
    have hsum_q : ∀ q : QubitVec a_H,
        (∑ x : QubitVec n, (star (V q 0) * selBlock q x₁ x) *
          (V q 0 * if x = x₂ then (1 : ℂ) else 0)) =
        (star (α.vec q) * α.vec q) * selBlock q x₁ x₂ := by
      intro q
      rw [Finset.sum_eq_single x₂]
      · simp only [↓reduceIte, mul_one, hV_col0 q]; ring
      · intro x _ hx; simp [hx]
      · simp
    simp_rw [hsum_q]
    have hq_val : ∀ q : QubitVec a_H,
        (star (α.vec q) * α.vec q) * selBlock q x₁ x₂ =
        ∑ a : Fin A, if emb a = q then (((H.lambdaH⁻¹ : ℝ) : ℂ) * ((c a : ℝ) : ℂ)) * Q a x₁ x₂ else 0 := by
      intro q
      by_cases hq : ∃ a : Fin A, emb a = q
      · rcases hq with ⟨a₀, ha₀⟩
        have hch : Classical.choose (⟨a₀, ha₀⟩ : ∃ a : Fin A, emb a = q) = a₀ :=
          emb.injective ((Classical.choose_spec (⟨a₀, ha₀⟩ : ∃ a : Fin A, emb a = q)).trans ha₀.symm)
        have hαq : α.vec q = ((Real.sqrt (|c a₀| / H.lambdaH) : ℝ) : ℂ) := by
          change (∑ a : Fin A, if emb a = q then ((Real.sqrt (|c a| / H.lambdaH) : ℝ) : ℂ) else 0) = _
          rw [Finset.sum_eq_single a₀]
          · simp [ha₀]
          · intro a _ ha; simp [show emb a ≠ q from fun h => ha (emb.injective (h.trans ha₀.symm))]
          · simp
        have hselq : selBlock q = (if 0 ≤ c a₀ then (1 : ℂ) else -1) • Q a₀ := by
          have hex : ∃ a : Fin A, emb a = q := ⟨a₀, ha₀⟩
          simp only [selBlock, hex, ↓reduceDIte, hch]
        rw [Finset.sum_eq_single a₀]
        · simp only [ha₀, ↓reduceIte, hαq, hselq, Matrix.smul_apply, smul_eq_mul,
            Complex.star_def, Complex.conj_ofReal]
          have hsq : (((Real.sqrt (|c a₀| / H.lambdaH) : ℝ) : ℂ) *
              ((Real.sqrt (|c a₀| / H.lambdaH) : ℝ) : ℂ)) = (((|c a₀| / H.lambdaH : ℝ) : ℂ)) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (abs_nonneg _) hlam.le)]
          rw [hsq]
          by_cases hc0 : 0 ≤ c a₀
          · simp only [hc0, ↓reduceIte, abs_of_nonneg hc0, one_mul]
            push_cast; ring
          · simp only [hc0, ↓reduceIte, abs_of_neg (not_le.mp hc0)]
            push_cast; ring
        · intro a _ ha; simp [show emb a ≠ q from fun h => ha (emb.injective (h.trans ha₀.symm))]
        · simp
      · push Not at hq
        have hα0 : α.vec q = 0 := by
          change (∑ a : Fin A, if emb a = q then ((Real.sqrt (|c a| / H.lambdaH) : ℝ) : ℂ) else 0) = 0
          exact Finset.sum_eq_zero fun a _ => by simp [hq a]
        have hrhs0 : (∑ a : Fin A, if emb a = q then (((H.lambdaH⁻¹ : ℝ) : ℂ) * ((c a : ℝ) : ℂ)) * Q a x₁ x₂ else 0) = 0 :=
          Finset.sum_eq_zero fun a _ => by simp [hq a]
        rw [hα0, hrhs0]; simp
    simp_rw [hq_val]
    rw [Finset.sum_comm]
    have hswap : ∀ a : Fin A,
        (∑ q : QubitVec a_H, if emb a = q then (((H.lambdaH⁻¹ : ℝ) : ℂ) * ((c a : ℝ) : ℂ)) * Q a x₁ x₂ else 0) =
        (((H.lambdaH⁻¹ : ℝ) : ℂ) * ((c a : ℝ) : ℂ)) * Q a x₁ x₂ := by
      intro a
      rw [Finset.sum_eq_single (emb a)]
      · simp
      · intro q _ hq; simp [Ne.symm hq]
      · simp
    simp_rw [hswap]
    have hH_mat : H.mat.mat x₁ x₂ = ∑ a : Fin A, ((c a : ℝ) : ℂ) * Q a x₁ x₂ := by
      change (∑ x : H.ι, H.coeff x • majoranaWordHerm n (H.supp x)).mat x₁ x₂ = _
      rw [HermitianMat.mat_finset_sum]
      simp only [Matrix.sum_apply, HermitianMat.mat_smul, majoranaWordHerm_mat, Matrix.smul_apply,
        Complex.real_smul]
      exact (Equiv.sum_comp eIdx (fun x => ((H.coeff x : ℝ) : ℂ) * majoranaWord n (H.supp x) x₁ x₂)).symm
    rw [Matrix.smul_apply, smul_eq_mul, hH_mat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  refine ⟨U_H, hU_unit, hU_herm, hU_unit, ?_⟩
  rw [hzb]
  simp

end FermionicObjectiveBlockEncoding

/-! ## Section 4: Global-POVM Compression & Closed-Form Halmos Stinespring Unitary Dilation -/

section AdaptiveProtocolStinespring

/-- Positive-semidefinite matrix square root via the spectral theorem:
    for any `hA : A.PosSemidef`, `psdSqrt A hA` is Hermitian and squares to `A`. -/
def psdSqrt {d : Type} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℂ) (hA : A.PosSemidef) : Matrix d d ℂ :=
  let U : Matrix d d ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix d d ℂ)
  U * Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) * Uᴴ

lemma psdSqrt_hermitian {d : Type} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℂ) (hA : A.PosSemidef) :
    (psdSqrt A hA)ᴴ = psdSqrt A hA := by
  unfold psdSqrt
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2; ext i j
  simp only [Matrix.diagonal_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]

lemma psdSqrt_mul_self {d : Type} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℂ) (hA : A.PosSemidef) :
    psdSqrt A hA * psdSqrt A hA = A := by
  unfold psdSqrt
  set U : Matrix d d ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix d d ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup d ℂ := hA.isHermitian.eigenvectorUnitary.2
  have hUhU : Uᴴ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hU_mem; rwa [Matrix.star_eq_conjTranspose] at h
  have hmul :
      U * Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) * Uᴴ *
      (U * Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    calc U * Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
            ((Uᴴ * U) *
              Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ))) * Uᴴ := by
          rw [hUhU, Matrix.one_mul]
      _ = U * Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          simp only [Matrix.diagonal_apply]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
          · simp [hij]
  rw [hmul]
  have hspec : A = U * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hA.isHermitian.spectral_theorem
  exact hspec.symm

/-- Stinespring Kraus isometry `V : Matrix (α × H) H ℂ` for a POVM `Λ : POVM α H`:
    block `a` is `psdSqrt (Λ.mats a).mat (HermitianMat.zero_le_iff.mp (Λ.nonneg a))`. -/
def povmKrausIso {α H : Type} [Fintype α] [DecidableEq α] [Fintype H] [DecidableEq H]
    (Λ : POVM α H) : Matrix (α × H) H ℂ :=
  Matrix.of fun p h =>
    psdSqrt (Λ.mats p.1).mat (HermitianMat.zero_le_iff.mp (Λ.nonneg p.1)) p.2 h

lemma povmKrausIso_isometry {α H : Type} [Fintype α] [DecidableEq α] [Fintype H] [DecidableEq H]
    (Λ : POVM α H) :
    (povmKrausIso Λ)ᴴ * povmKrausIso Λ = 1 := by
  ext h₁ h₂
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, povmKrausIso,
    Matrix.of_apply]
  have hterm : ∀ a : α,
      (∑ h : H, star (psdSqrt (Λ.mats a).mat (HermitianMat.zero_le_iff.mp (Λ.nonneg a)) h h₁) *
        psdSqrt (Λ.mats a).mat (HermitianMat.zero_le_iff.mp (Λ.nonneg a)) h h₂) =
      (Λ.mats a).mat h₁ h₂ := by
    intro a
    have hmul : (psdSqrt (Λ.mats a).mat (HermitianMat.zero_le_iff.mp (Λ.nonneg a)))ᴴ *
        psdSqrt (Λ.mats a).mat (HermitianMat.zero_le_iff.mp (Λ.nonneg a)) = (Λ.mats a).mat := by
      rw [psdSqrt_hermitian, psdSqrt_mul_self]
    exact congrFun₂ hmul h₁ h₂
  simp_rw [hterm]
  have hnorm : (∑ a : α, (Λ.mats a).mat) = (1 : Matrix H H ℂ) := by
    have h := congrArg HermitianMat.mat Λ.normalized
    rwa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] at h
  have h1 := congrFun₂ hnorm h₁ h₂
  simpa only [Matrix.sum_apply] using h1

/-- **Explicit Closed-Form Halmos Stinespring Unitary Dilation (`0` queries!):**
    On `(α × H) ⊕ H`, the explicit 2×2 Hermitian block matrix
    `U_Λ = [I - V Vᴴ, V ; Vᴴ, 0]` (where `V = povmKrausIso Λ`) is unitary (`U_Λᴴ = U_Λ`,
    `U_Λ * U_Λ = 1`), and maps `Sum.inr |φ⟩ ↦ Sum.inl (V |φ⟩)`! -/
def halmosStinespringUnitary {α H : Type} [Fintype α] [DecidableEq α] [Fintype H] [DecidableEq H]
    (Λ : POVM α H) : Matrix ((α × H) ⊕ H) ((α × H) ⊕ H) ℂ :=
  let V := povmKrausIso Λ
  Matrix.fromBlocks (1 - V * Vᴴ) V Vᴴ 0

lemma halmosStinespringUnitary_unitary {α H : Type} [Fintype α] [DecidableEq α]
    [Fintype H] [DecidableEq H] (Λ : POVM α H) :
    halmosStinespringUnitary Λ ∈ Matrix.unitaryGroup ((α × H) ⊕ H) ℂ := by
  set V := povmKrausIso Λ
  have hIso : Vᴴ * V = 1 := povmKrausIso_isometry Λ
  have hP2 : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
    calc (V * Vᴴ) * (V * Vᴴ) = V * ((Vᴴ * V) * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [hIso, Matrix.one_mul]
  have hHerm : (halmosStinespringUnitary Λ)ᴴ = halmosStinespringUnitary Λ := by
    unfold halmosStinespringUnitary
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hHerm]
  unfold halmosStinespringUnitary
  rw [Matrix.fromBlocks_multiply]
  have h11 : (1 - V * Vᴴ) * (1 - V * Vᴴ) + V * Vᴴ = (1 : Matrix (α × H) (α × H) ℂ) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hP2]
    abel
  have h12 : (1 - V * Vᴴ) * V + V * (0 : Matrix H H ℂ) = 0 := by
    rw [Matrix.mul_zero, add_zero, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hIso,
      Matrix.mul_one, sub_self]
  have h21 : Vᴴ * (1 - V * Vᴴ) + (0 : Matrix H H ℂ) * Vᴴ = 0 := by
    rw [Matrix.zero_mul, add_zero, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hIso,
      Matrix.one_mul, sub_self]
  have h22 : Vᴴ * V + (0 : Matrix H H ℂ) * (0 : Matrix H H ℂ) = 1 := by
    rw [Matrix.zero_mul, add_zero, hIso]
  rw [h11, h12, h21, h22]
  exact Matrix.fromBlocks_one

/-- Exact Born-rule marginal identity for `halmosStinespringUnitary Λ` applied on any purification
    `Φ : Ket (Anc × H)` of `ρ : MState H`:
    - marginal probability of `(Sum.inl (a, ·))` is **EXACTLY `(Λ.measure ρ a : ℝ)`**,
    - probability of landing in `Sum.inr` is **EXACTLY `0`**! -/
theorem halmosStinespring_marginal_prob {Anc α H : Type} [Fintype Anc] [DecidableEq Anc]
    [Fintype α] [DecidableEq α] [Fintype H] [DecidableEq H]
    (Λ : POVM α H) (Φ : Ket (Anc × H)) (ρ : MState H)
    (hpur : ∀ h₁ h₂ : H, ρ.m h₁ h₂ = ∑ anc : Anc, Φ.vec (anc, h₁) * star (Φ.vec (anc, h₂))) :
    let v_in : Anc × ((α × H) ⊕ H) → ℂ := fun p =>
      match p.2 with
      | Sum.inl _ => 0
      | Sum.inr h => Φ.vec (p.1, h)
    let v_out : Anc × ((α × H) ⊕ H) → ℂ :=
      ((1 : Matrix Anc Anc ℂ) ⊗ₖ halmosStinespringUnitary Λ) *ᵥ v_in
    (∀ a : α, (∑ anc : Anc, ∑ h : H, ‖v_out (anc, Sum.inl (a, h))‖ ^ 2) = (Λ.measure ρ a : ℝ)) ∧
    (∀ anc : Anc, ∀ h : H, v_out (anc, Sum.inr h) = 0) := by
  intro v_in v_out
  have hout_inl : ∀ (anc : Anc) (a : α) (h : H),
      v_out (anc, Sum.inl (a, h)) =
        ∑ h' : H, psdSqrt (Λ.mats a).mat (HermitianMat.zero_le_iff.mp (Λ.nonneg a)) h h' *
          Φ.vec (anc, h') := by
    intro anc a h
    simp only [v_out, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single anc]
    · simp only [↓reduceIte, one_mul, Fintype.sum_sum_type]
      have hleft : (∑ p : α × H, halmosStinespringUnitary Λ (Sum.inl (a, h)) (Sum.inl p) *
          v_in (anc, Sum.inl p)) = 0 := Finset.sum_eq_zero fun _ _ => by simp [v_in]
      rw [hleft, zero_add]
      refine Finset.sum_congr rfl fun h' _ => ?_
      simp [halmosStinespringUnitary, povmKrausIso, v_in]
    · intro anc' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · simp
  have hout_inr : ∀ (anc : Anc) (h : H), v_out (anc, Sum.inr h) = 0 := by
    intro anc h
    simp only [v_out, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single anc]
    · simp only [↓reduceIte, one_mul, Fintype.sum_sum_type]
      have hleft : (∑ p : α × H, halmosStinespringUnitary Λ (Sum.inr h) (Sum.inl p) *
          v_in (anc, Sum.inl p)) = 0 := Finset.sum_eq_zero fun _ _ => by simp [v_in]
      have hright : (∑ h' : H, halmosStinespringUnitary Λ (Sum.inr h) (Sum.inr h') *
          v_in (anc, Sum.inr h')) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [halmosStinespringUnitary]
      rw [hleft, hright, add_zero]
    · intro anc' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · simp
  refine ⟨fun a => ?_, hout_inr⟩
  set K := psdSqrt (Λ.mats a).mat (HermitianMat.zero_le_iff.mp (Λ.nonneg a))
  have hKK : Kᴴ * K = (Λ.mats a).mat := by rw [psdSqrt_hermitian, psdSqrt_mul_self]
  have hre : (Λ.measure ρ a : ℝ) = Complex.re ((Λ.mats a).mat * ρ.m).trace :=
    (HermitianMat.inner_eq_re_trace (Λ.mats a) ρ.M).symm
  rw [hre]
  have hC : (((∑ anc : Anc, ∑ h : H, ‖v_out (anc, Sum.inl (a, h))‖ ^ 2 : ℝ) : ℂ)) =
      ((Λ.mats a).mat * ρ.m).trace := by
    have hnorm_eq : ∀ (anc : Anc) (h : H),
        ((‖v_out (anc, Sum.inl (a, h))‖ ^ 2 : ℝ) : ℂ) =
        ∑ h₁ : H, ∑ h₂ : H,
          (Kᴴ h₂ h * K h h₁) * (Φ.vec (anc, h₁) * star (Φ.vec (anc, h₂))) := by
      intro anc h
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hout_inl anc a h]
      change (∑ h₁ : H, K h h₁ * Φ.vec (anc, h₁)) *
        starRingEnd ℂ (∑ h₂ : H, K h h₂ * Φ.vec (anc, h₂)) = _
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def]
      ring
    simp only [Complex.ofReal_sum]
    simp_rw [hnorm_eq]
    rw [Finset.sum_comm]
    calc ∑ h : H, ∑ anc : Anc, ∑ h₁ : H, ∑ h₂ : H,
            (Kᴴ h₂ h * K h h₁) * (Φ.vec (anc, h₁) * star (Φ.vec (anc, h₂)))
        = ∑ h₁ : H, ∑ h₂ : H,
            (∑ h : H, Kᴴ h₂ h * K h h₁) * (∑ anc : Anc, Φ.vec (anc, h₁) * star (Φ.vec (anc, h₂))) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          trans (∑ h : H, ∑ h₁ : H, ∑ h₂ : H, ∑ anc : Anc,
              Kᴴ h₂ h * K h h₁ * (Φ.vec (anc, h₁) * star (Φ.vec (anc, h₂))))
          · refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h₁ _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ h₁ : H, ∑ h₂ : H, (Λ.mats a).mat h₂ h₁ * ρ.m h₁ h₂ := by
          refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
          rw [← hpur h₁ h₂]
          have h1 := congrFun₂ hKK h₂ h₁
          simp only [Matrix.mul_apply] at h1
          rw [h1]
      _ = ((Λ.mats a).mat * ρ.m).trace := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
          rw [Finset.sum_comm]
  exact congrArg Complex.re hC

/-- Splitting equivalence `Fin (k + r) ≃ Fin k ⊕ Fin r` lifted to function spaces
    `(Fin (k + r) → d) ≃ (Fin k → d) × (Fin r → d)`. -/
def splitCopyFunEquiv (d : Type) (k r : ℕ) :
    (Fin (k + r) → d) ≃ (Fin k → d) × (Fin r → d) where
  toFun f := (fun i => f (Fin.castAdd r i), fun j => f (Fin.natAdd k j))
  invFun p i := if h : i.val < k then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - k, by omega⟩
  left_inv f := by
    funext i
    by_cases h : i.val < k
    · simp only [h, ↓reduceDIte]; congr 1
    · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    ext i
    · simp [Fin.castAdd]
    · simp [Fin.natAdd]

/-- Tensor product of two PSD Hermitian matrices `A` on `d₁` and `B` on `d₂`, reindexed along
    `e : d ≃ d₁ × d₂`. -/
def kronHermReindex {d d₁ d₂ : Type} [Fintype d] [DecidableEq d]
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (e : d ≃ d₁ × d₂) (A : HermitianMat d₁ ℂ) (B : HermitianMat d₂ ℂ) :
    HermitianMat d ℂ :=
  ⟨reindexMat e.symm (A.mat ⊗ₖ B.mat), by
    change (reindexMat e.symm (A.mat ⊗ₖ B.mat))ᴴ = reindexMat e.symm (A.mat ⊗ₖ B.mat)
    rw [reindexMat_conjTranspose, Matrix.conjTranspose_kronecker, A.H.eq, B.H.eq]⟩

lemma kronHermReindex_posSemidef {d d₁ d₂ : Type} [Fintype d] [DecidableEq d]
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (e : d ≃ d₁ × d₂) {A : HermitianMat d₁ ℂ} {B : HermitianMat d₂ ℂ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ kronHermReindex e A B := by
  let KA := psdSqrt A.mat (HermitianMat.zero_le_iff.mp hA)
  let KB := psdSqrt B.mat (HermitianMat.zero_le_iff.mp hB)
  let K : Matrix d d ℂ := reindexMat e.symm (KA ⊗ₖ KB)
  have hK_herm : Kᴴ = K := by
    simp only [K, reindexMat_conjTranspose, Matrix.conjTranspose_kronecker,
      KA, KB, psdSqrt_hermitian]
  have hK_sq : Kᴴ * K = (kronHermReindex e A B).mat := by
    rw [hK_herm]
    simp only [K, ← reindexMat_mul, ← Matrix.mul_kronecker_mul, KA, KB, psdSqrt_mul_self]
    rfl
  rw [HermitianMat.zero_le_iff, ← hK_sq]
  exact Matrix.posSemidef_conjTranspose_mul_self K

/-- **Global-POVM Compression of ANY `AdaptiveBatchProtocol` (`0` queries!):**
    Compresses ANY `P : AdaptiveBatchProtocol d Out B` whose transcripts all consume at most `N`
    copies (`∀ t, transcriptCopies t ≤ N`) into ONE global `POVM P.Transcript (Fin N → d)`. -/
def protocolToGlobalPOVM {d : Type} [Fintype d] [DecidableEq d] {Out : Type} {B : ℕ} :
    (P : AdaptiveBatchProtocol d Out B) → (N : ℕ) →
    (∀ t : P.Transcript, AdaptiveBatchProtocol.transcriptCopies t ≤ N) →
    POVM P.Transcript (Fin N → d)
  | .halt _, N, _ =>
      { mats := fun _ => 1
        nonneg := fun _ => HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one
        normalized := by
          change ∑ _ : PUnit, (1 : HermitianMat (Fin N → d) ℂ) = 1
          simp }
  | .step k hk m hm Λ next, N, hN =>
      have hkN : k ≤ N := by
        have hne : ∀ (Q : AdaptiveBatchProtocol d Out B), Nonempty Q.Transcript := by
          intro Q; induction Q with
          | halt _ => exact ⟨PUnit.unit⟩
          | step _ _ _ hm' _ _ ih => exact ⟨⟨⟨0, hm'⟩, Classical.choice (ih ⟨0, hm'⟩)⟩⟩
        obtain ⟨t₀⟩ := hne (next ⟨0, hm⟩)
        have h := hN ⟨⟨0, hm⟩, t₀⟩
        change k + AdaptiveBatchProtocol.transcriptCopies t₀ ≤ N at h
        omega
      let eN : (Fin N → d) ≃ (Fin k → d) × (Fin (N - k) → d) :=
        (Equiv.arrowCongr (finCongr (by omega : N = k + (N - k))) (Equiv.refl d)).trans
          (splitCopyFunEquiv d k (N - k))
      let subPOVM : (y : Fin m) → POVM (next y).Transcript (Fin (N - k) → d) := fun y =>
        protocolToGlobalPOVM (next y) (N - k) (fun t => by
          have h := hN ⟨y, t⟩
          change k + AdaptiveBatchProtocol.transcriptCopies t ≤ N at h
          omega)
      { mats := fun p => kronHermReindex eN (Λ.mats p.1) ((subPOVM p.1).mats p.2)
        nonneg := fun p => kronHermReindex_posSemidef eN (Λ.nonneg p.1) ((subPOVM p.1).nonneg p.2)
        normalized := by
          apply Subtype.ext
          change (∑ p : Σ y : Fin m, (next y).Transcript,
            kronHermReindex eN (Λ.mats p.1) ((subPOVM p.1).mats p.2)).mat =
            (1 : HermitianMat (Fin N → d) ℂ).mat
          rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
          change ∑ p : Σ y : Fin m, (next y).Transcript,
            reindexMat eN.symm ((Λ.mats p.1).mat ⊗ₖ ((subPOVM p.1).mats p.2).mat) = 1
          rw [Fintype.sum_sigma]
          have hinner : ∀ y : Fin m,
              (∑ t : (next y).Transcript,
                reindexMat eN.symm ((Λ.mats y).mat ⊗ₖ ((subPOVM y).mats t).mat)) =
              reindexMat eN.symm ((Λ.mats y).mat ⊗ₖ (1 : Matrix (Fin (N - k) → d) (Fin (N - k) → d) ℂ)) := by
            intro y
            have hsub : (∑ t : (next y).Transcript, ((subPOVM y).mats t).mat) = 1 := by
              have h := congrArg HermitianMat.mat (subPOVM y).normalized
              rwa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] at h
            ext f₁ f₂
            simp only [Matrix.sum_apply, reindexMat, Matrix.of_apply, Matrix.kroneckerMap_apply,
              Equiv.symm_symm, ← Finset.mul_sum]
            have h1 := congrFun₂ hsub (eN f₁).2 (eN f₂).2
            simp only [Matrix.sum_apply] at h1
            rw [h1]
          simp_rw [hinner]
          have hΛ : (∑ y : Fin m, (Λ.mats y).mat) = 1 := by
            have h := congrArg HermitianMat.mat Λ.normalized
            rwa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] at h
          ext f₁ f₂
          simp only [Matrix.sum_apply, reindexMat, Matrix.of_apply, Matrix.kroneckerMap_apply,
            Equiv.symm_symm, ← Finset.sum_mul, Matrix.one_apply]
          have h1 := congrFun₂ hΛ (eN f₁).1 (eN f₂).1
          simp only [Matrix.sum_apply, Matrix.one_apply] at h1
          rw [h1]
          by_cases hf : f₁ = f₂
          · subst hf; simp
          · have hne : eN f₁ ≠ eN f₂ := fun h => hf (eN.injective h)
            by_cases h1eq : (eN f₁).1 = (eN f₂).1
            · have h2ne : (eN f₁).2 ≠ (eN f₂).2 := fun h2 => hne (Prod.ext h1eq h2)
              simp [hf, h1eq, h2ne]
            · simp [hf, h1eq] }

/-- **Exact Born-Rule Equivalence of `protocolToGlobalPOVM`:**
    Measuring `protocolToGlobalPOVM P N hN` on `ρ ⊗ᴹ^ N` yields the **EXACT SAME** transcript
    distribution as running `P` adaptively against `AdaptiveBatchProtocol.iidSupply ρ`! -/
theorem protocolToGlobalPOVM_measure_eq {d : Type} [Fintype d] [DecidableEq d] {Out : Type} {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (N : ℕ)
    (hN : ∀ t : P.Transcript, AdaptiveBatchProtocol.transcriptCopies t ≤ N)
    (ρ : MState d) (t : P.Transcript) :
    ((protocolToGlobalPOVM P N hN).measure (ρ ⊗ᴹ^ N) t : ℝ) =
      (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ) t : ℝ) := by
  induction P generalizing N with
  | halt out =>
    have hlhs : ((protocolToGlobalPOVM (.halt out) N hN).measure (ρ ⊗ᴹ^ N) t : ℝ) =
        Complex.re (((protocolToGlobalPOVM (.halt out) N hN).mats t).mat * (ρ ⊗ᴹ^ N).m).trace :=
      (HermitianMat.inner_eq_re_trace _ (ρ ⊗ᴹ^ N).M).symm
    rw [hlhs]
    have hm1 : ((protocolToGlobalPOVM (.halt out) N hN).mats t).mat = 1 := rfl
    have htr : (ρ ⊗ᴹ^ N).m.trace = 1 := by simp
    rw [hm1, Matrix.one_mul, htr]
    have hnorm := ((AdaptiveBatchProtocol.halt (d := d) (B := B) out).transcriptLaw
      (AdaptiveBatchProtocol.iidSupply ρ)).normalized
    have hsum : (∑ u : (AdaptiveBatchProtocol.halt (d := d) (B := B) out).Transcript,
        (((AdaptiveBatchProtocol.halt (d := d) (B := B) out).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply ρ)) u : ℝ)) =
        (((AdaptiveBatchProtocol.halt (d := d) (B := B) out).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply ρ)) t : ℝ) := by
      cases t
      change ∑ u : PUnit, _ = _
      simp
    rw [hsum] at hnorm
    rw [hnorm]; simp
  | step k hk m hm Λ next ih =>
    rcases t with ⟨y, t'⟩
    have hkN : k ≤ N := by
      have h := hN ⟨y, t'⟩
      change k + AdaptiveBatchProtocol.transcriptCopies t' ≤ N at h
      omega
    let hNsub : ∀ u : (next y).Transcript, AdaptiveBatchProtocol.transcriptCopies u ≤ N - k := fun u => by
      have h := hN ⟨y, u⟩
      change k + AdaptiveBatchProtocol.transcriptCopies u ≤ N at h
      omega
    let eN : (Fin N → d) ≃ (Fin k → d) × (Fin (N - k) → d) :=
      (Equiv.arrowCongr (finCongr (by omega : N = k + (N - k))) (Equiv.refl d)).trans
        (splitCopyFunEquiv d k (N - k))
    have hρ_split : ∀ f₁ f₂ : Fin N → d,
        (ρ ⊗ᴹ^ N).m f₁ f₂ =
          (ρ ⊗ᴹ^ k).m (eN f₁).1 (eN f₂).1 * (ρ ⊗ᴹ^ (N - k)).m (eN f₁).2 (eN f₂).2 := by
      intro f₁ f₂
      change (∏ i : Fin N, ρ.m (f₁ i) (f₂ i)) =
        (∏ i : Fin k, ρ.m ((eN f₁).1 i) ((eN f₂).1 i)) *
        (∏ j : Fin (N - k), ρ.m ((eN f₁).2 j) ((eN f₂).2 j))
      let eIdx : Fin k ⊕ Fin (N - k) ≃ Fin N :=
        finSumFinEquiv.trans (finCongr (by omega : k + (N - k) = N))
      rw [← Equiv.prod_comp eIdx (fun i => ρ.m (f₁ i) (f₂ i)), Fintype.prod_sum_type]
      rfl
    have htr_lhs : (((protocolToGlobalPOVM (.step k hk m hm Λ next) N hN).mats ⟨y, t'⟩).mat *
        (ρ ⊗ᴹ^ N).m).trace =
        (((Λ.mats y).mat * (ρ ⊗ᴹ^ k).m).trace) *
        ((((protocolToGlobalPOVM (next y) (N - k) hNsub).mats t').mat * (ρ ⊗ᴹ^ (N - k)).m).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      have hmat_eq : ∀ f₁ f₂ : Fin N → d,
          (((protocolToGlobalPOVM (.step k hk m hm Λ next) N hN).mats ⟨y, t'⟩).mat f₁ f₂) =
          (Λ.mats y).mat (eN f₁).1 (eN f₂).1 *
            ((protocolToGlobalPOVM (next y) (N - k) hNsub).mats t').mat (eN f₁).2 (eN f₂).2 :=
        fun _ _ => rfl
      simp_rw [hmat_eq, hρ_split]
      rw [← Equiv.sum_comp eN.symm]
      simp_rw [← Equiv.sum_comp eN.symm, Equiv.apply_symm_apply, Fintype.sum_prod_type]
      let fA : (Fin k → d) → (Fin k → d) → ℂ := fun a₁ a₂ =>
        (Λ.mats y).mat a₁ a₂ * (ρ ⊗ᴹ^ k).m a₂ a₁
      let fB : (Fin (N - k) → d) → (Fin (N - k) → d) → ℂ := fun b₁ b₂ =>
        ((protocolToGlobalPOVM (next y) (N - k) hNsub).mats t').mat b₁ b₂ *
          (ρ ⊗ᴹ^ (N - k)).m b₂ b₁
      calc ∑ a₁ : Fin k → d, ∑ b₁ : Fin (N - k) → d, ∑ a₂ : Fin k → d, ∑ b₂ : Fin (N - k) → d,
            (Λ.mats y).mat a₁ a₂ *
              ((protocolToGlobalPOVM (next y) (N - k) hNsub).mats t').mat b₁ b₂ *
              ((ρ ⊗ᴹ^ k).m a₂ a₁ * (ρ ⊗ᴹ^ (N - k)).m b₂ b₁)
          = ∑ a₁ : Fin k → d, ∑ b₁ : Fin (N - k) → d,
              (∑ a₂ : Fin k → d, fA a₁ a₂) * (∑ b₂ : Fin (N - k) → d, fB b₁ b₂) := by
            refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => by
              dsimp only [fA, fB]; ring
        _ = (∑ a₁ : Fin k → d, ∑ a₂ : Fin k → d, fA a₁ a₂) *
            (∑ b₁ : Fin (N - k) → d, ∑ b₂ : Fin (N - k) → d, fB b₁ b₂) :=
            (Finset.sum_mul_sum _ _ _ _).symm
    have htr1 : ((Λ.mats y).mat * (ρ ⊗ᴹ^ k).m).trace = ((Λ.measure (ρ ⊗ᴹ^ k) y : ℝ) : ℂ) :=
      (HermitianMat.inner_eq_trace_rc (Λ.mats y) (ρ ⊗ᴹ^ k).M).symm
    have htr2 : (((protocolToGlobalPOVM (next y) (N - k) hNsub).mats t').mat * (ρ ⊗ᴹ^ (N - k)).m).trace =
        (((protocolToGlobalPOVM (next y) (N - k) hNsub).measure (ρ ⊗ᴹ^ (N - k)) t' : ℝ) : ℂ) :=
      (HermitianMat.inner_eq_trace_rc ((protocolToGlobalPOVM (next y) (N - k) hNsub).mats t')
        (ρ ⊗ᴹ^ (N - k)).M).symm
    have hlhs : ((protocolToGlobalPOVM (.step k hk m hm Λ next) N hN).measure (ρ ⊗ᴹ^ N) ⟨y, t'⟩ : ℝ) =
        Complex.re (((protocolToGlobalPOVM (.step k hk m hm Λ next) N hN).mats ⟨y, t'⟩).mat *
          (ρ ⊗ᴹ^ N).m).trace :=
      (HermitianMat.inner_eq_re_trace _ (ρ ⊗ᴹ^ N).M).symm
    rw [hlhs, htr_lhs, htr1, htr2, ← Complex.ofReal_mul, Complex.ofReal_re, ih y (N - k) hNsub t']
    rfl

end AdaptiveProtocolStinespring

end WUP.ADAPTGradients

end
