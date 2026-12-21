import WUP.LowerBounds.MeasurableTransfer
import WUP.FermionicPool.PoolAndWeylTight

/-!
# Full-Scope Lower-Bound Closures Core (`WUP.LowerBounds.FullScopeClosuresCore`)

Core companion to `WUP.LowerBounds.FullScopeClosures` covering:
1. **Section 1 — `TRANSCRIPT` (Lemma I.3, `app_symmetric.tex:20–32, 63–70`):**
   - Exposes the entire stopped classical transcript `(τ, y_0, ..., y_{τ-1})` in
     `StoppedTranscript P.Ω := Σ t : ℕ, Hist P.Ω t` (explicitly excluding any post-stop tail) via
     `MeasurableAdaptiveProtocol.withStoppedTranscript`.
   - Proves exact measurability, unchanged stopping time / supply / path measure / expected copies,
     post-stop tail independence (`stoppedTranscript_tail_indep`), and literal total-variation
     bounds (`sSup` over ALL measurable stopped-transcript events) for both general
     (`lem_sym_transfer_stopped_transcript_measurable`) and real-eigenbasis
     (`lem_sym_transfer_real_stopped_transcript_measurable`) random-phase ensembles.
   - Concrete regression `regression_transcript_same_decision_diff_stop`: two trajectories yielding
     the exact same decision (`true`) at distinct stopping times (`1 ≠ 2`), plus a post-stop-tail
     perturbation leaving the stopped transcript unchanged.
2. **Section 2 — `SHORT` (Proposition K.2 / Table 3 caption, `sec_applications.tex:178–184`, `app_pool_lower.tex:6–21`):**
   - Transfers ALL SIX measurable lower bounds (unrestricted, `B = 1`, and general `B`-dependent
     converse for BOTH full-list magnitude estimation and `4 ε`-gap selection) directly onto the
     macro-free elementary short-preparation family `ElemShortCircuitUniformHF n (C_circ * n ^ K_circ)`
     (`prop_pool_batches_short_elem_measurable`), promising protocol success **ONLY** on that
     elementary family.
3. **Section 3A — `D8` & Measurable Complete-Group Transfer Engine (`app_qubits.tex:30–38, 70–76`):**
   - Measurable direct `3 ε / 2` list decoder `qubitListDecode` and exact-`ε` unrestricted lower
     bound for all `4 ≤ L` (`qubit_pool_unrestricted_signed_list_lb_exact_eps_measurable`,
     `regression_D8_qubit_L4_measurable`).
   - `CompleteGroupCompatibleMeasurable`, `ResolvesCompleteGroupMeasurable`,
     `IsMeasurableCompleteGroupProtocol`, `IsMeasurableResolvingCompleteGroupProtocol`, and
     structure-preserving backward-induction transfer `measurable_completeGroup_to_finite_transfer`.
-/

noncomputable section

namespace WUP.LowerBounds

open BigOperators Finset Function MeasureTheory ProbabilityTheory WUP.Foundations WUP.FermionicPool
open scoped ENNReal NNReal ComplexOrder Matrix HermitianMat InnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: `TRANSCRIPT` — Literal Stopped-Transcript Lemma I.3 (`app_symmetric.tex`) -/

section TranscriptClosure

/-- The stopped classical transcript space `(τ, y_0, ..., y_{τ-1})` for a protocol with per-round
    outcome spaces `Ω : ℕ → Type`: a finite stopping time tag `t : ℕ` paired with the round-`t`
    prefix `Hist Ω t` (explicitly excluding any post-stop tail `s > t`). -/
abbrev StoppedTranscript (Ω : ℕ → Type) : Type := Σ t : ℕ, Hist Ω t

/-- Canonical disjoint-union σ-algebra on `StoppedTranscript Ω = Σ t : ℕ, Hist Ω t`:
    a subset `E` is measurable iff every stopping-time slice `{h | ⟨t, h⟩ ∈ E}` is measurable
    in `Hist Ω t`. -/
@[instance_reducible]
def measurableSpaceStoppedTranscript (Ω : ℕ → Type) (inst : ∀ t, MeasurableSpace (Ω t)) :
    MeasurableSpace (StoppedTranscript Ω) :=
  ⨅ t : ℕ,
    MeasurableSpace.map (Sigma.mk t)
      (@MeasurableSpace.pi (Finset.Iic t) (fun i => StepSpace Ω i.1)
        (fun i => instMeasurableSpaceStepSpace Ω (inst := inst) i.1))

/-- Measurability predicate for stopped-transcript events of `P`. -/
abbrev MeasurableStoppedTranscriptSet {d Out : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] {B : ℕ} (P : MeasurableAdaptiveProtocol d Out B)
    (E : Set (StoppedTranscript P.Ω)) : Prop :=
  @MeasurableSet (StoppedTranscript P.Ω)
    (measurableSpaceStoppedTranscript P.Ω P.instMeas) E

lemma measurableStoppedTranscriptSet_iff {d Out : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] {B : ℕ} (P : MeasurableAdaptiveProtocol d Out B)
    (E : Set (StoppedTranscript P.Ω)) :
    MeasurableStoppedTranscriptSet P E ↔
      ∀ t : ℕ, @MeasurableSet (Hist P.Ω t)
        (@MeasurableSpace.pi (Finset.Iic t) (fun i => StepSpace P.Ω i.1)
          (fun i => instMeasurableSpaceStepSpace P.Ω (inst := P.instMeas) i.1))
        (Sigma.mk t ⁻¹' E) := by
  unfold MeasurableStoppedTranscriptSet measurableSpaceStoppedTranscript
  rw [MeasurableSpace.measurableSet_iInf]
  rfl

lemma measurable_sigmaMk_stoppedTranscript (Ω : ℕ → Type) (inst : ∀ t, MeasurableSpace (Ω t))
    (t : ℕ) :
    @Measurable (Hist Ω t) (StoppedTranscript Ω)
      (@MeasurableSpace.pi (Finset.Iic t) (fun i => StepSpace Ω i.1)
        (fun i => instMeasurableSpaceStepSpace Ω (inst := inst) i.1))
      (measurableSpaceStoppedTranscript Ω inst)
      (Sigma.mk t) := fun s hs =>
  (iInf_le (fun k : ℕ =>
    MeasurableSpace.map (Sigma.mk k)
      (@MeasurableSpace.pi (Finset.Iic k) (fun i => StepSpace Ω i.1)
        (fun i => instMeasurableSpaceStepSpace Ω (inst := inst) i.1))) t) s hs

lemma measurable_sigmaFst_stoppedTranscript {d Out : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] {B : ℕ} (P : MeasurableAdaptiveProtocol d Out B) (A : Set ℕ) :
    MeasurableStoppedTranscriptSet P (Sigma.fst ⁻¹' A) := by
  rw [measurableStoppedTranscriptSet_iff]
  intro t
  by_cases ht : t ∈ A
  · have hpre : Sigma.mk t ⁻¹' (Sigma.fst ⁻¹' A) = (Set.univ : Set (Hist P.Ω t)) := by
      ext h; simp [ht]
    rw [hpre]; exact MeasurableSet.univ
  · have hpre : Sigma.mk t ⁻¹' (Sigma.fst ⁻¹' A) = (∅ : Set (Hist P.Ω t)) := by
      ext h; simp [ht]
    rw [hpre]; exact MeasurableSet.empty

/-- Expose the entire stopped classical transcript `(τ, ω|_τ)` as the reported output of `P`,
    keeping the per-round outcome spaces, halting rule, batch sizes, and POVMs verbatim. -/
def MeasurableAdaptiveProtocol.withStoppedTranscript {d Out : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] {B : ℕ}
    (P : MeasurableAdaptiveProtocol d Out B) :
    @MeasurableAdaptiveProtocol d _ _ (StoppedTranscript P.Ω)
      (measurableSpaceStoppedTranscript P.Ω P.instMeas) B where
  Ω := P.Ω
  instMeas := P.instMeas
  defaultOut := ⟨0, rootHist P.Ω⟩
  shouldHalt := P.shouldHalt
  measurable_shouldHalt := P.measurable_shouldHalt
  haltOut := fun t h => ⟨t, h⟩
  measurable_haltOut := fun t => measurable_sigmaMk_stoppedTranscript P.Ω P.instMeas t
  batchSize := P.batchSize
  batchSize_le := P.batchSize_le
  measurable_batchSize := P.measurable_batchSize
  povm := P.povm
  measurable_povm := P.measurable_povm

/-- `withStoppedTranscript` preserves step kernels, path measure, stopping time, copy counts,
    termination, and finiteness identically, while reporting `⟨t, ω|_t⟩` whenever `P` halts at `t`. -/
lemma MeasurableAdaptiveProtocol.withStoppedTranscript_props {d Out : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] {B : ℕ}
    (P : MeasurableAdaptiveProtocol d Out B) (S : AdaptiveBatchProtocol.BatchSupply d B) :
    (∀ t, P.withStoppedTranscript.stepKernel S t = P.stepKernel S t) ∧
    P.withStoppedTranscript.pathMeasure S = P.pathMeasure S ∧
    (∀ ω : Path P.Ω, P.withStoppedTranscript.stoppingTime ω = P.stoppingTime ω) ∧
    (∀ ω : Path P.Ω, P.withStoppedTranscript.totalCopies ω = P.totalCopies ω) ∧
    (P.withStoppedTranscript.terminatesAS S ↔ P.terminatesAS S) ∧
    (P.withStoppedTranscript.hasFiniteCopies S ↔ P.hasFiniteCopies S) ∧
    P.withStoppedTranscript.expectedCopiesSupply S = P.expectedCopiesSupply S ∧
    (∀ (t : ℕ) (ω : Path P.Ω), P.haltsAt t ω = true →
      P.withStoppedTranscript.stoppedOut ω = ⟨t, Preorder.frestrictLe t ω⟩) := by
  refine ⟨fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl, Iff.rfl, Iff.rfl, rfl, ?_⟩
  intro t ω hhalt
  exact P.withStoppedTranscript.stoppedOut_of_haltsAt hhalt

/-- **Post-stop tail independence:** if `P` halts at round `t` along `ω₁` and trajectory `ω₂`
    agrees with `ω₁` on all rounds `s ≤ t`, then `P` also halts at round `t` along `ω₂` and
    produces the EXACT same stopped transcript `⟨t, ω₁|_t⟩`, completely independent of any
    post-stop tail `s > t`! -/
lemma MeasurableAdaptiveProtocol.stoppedTranscript_tail_indep {d Out : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] {B : ℕ}
    (P : MeasurableAdaptiveProtocol d Out B) {t : ℕ} {ω₁ ω₂ : Path P.Ω}
    (hhalt : P.haltsAt t ω₁ = true)
    (hpref : ∀ s : ℕ, s ≤ t → ω₁ s = ω₂ s) :
    P.haltsAt t ω₂ = true ∧
    P.withStoppedTranscript.stoppedOut ω₁ = P.withStoppedTranscript.stoppedOut ω₂ := by
  have hrestr : ∀ s : ℕ, s ≤ t → Preorder.frestrictLe s ω₁ = Preorder.frestrictLe s ω₂ := by
    intro s hst
    funext ⟨k, hk⟩
    exact hpref k (le_trans (Finset.mem_Iic.mp hk) hst)
  have hhalt₂ : P.haltsAt t ω₂ = true := by
    unfold MeasurableAdaptiveProtocol.haltsAt at hhalt ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_range] at hhalt ⊢
    refine ⟨?_, fun s hs => ?_⟩
    · rw [← hrestr t le_rfl]; exact hhalt.1
    · rw [← hrestr s (le_of_lt hs)]; exact hhalt.2 s hs
  refine ⟨hhalt₂, ?_⟩
  rw [P.withStoppedTranscript.stoppedOut_of_haltsAt hhalt,
    P.withStoppedTranscript.stoppedOut_of_haltsAt hhalt₂]
  change (⟨t, Preorder.frestrictLe t ω₁⟩ : StoppedTranscript P.Ω) = ⟨t, Preorder.frestrictLe t ω₂⟩
  rw [hrestr t le_rfl]

/-- Probability of any stopped-transcript event `E : Set (StoppedTranscript P.Ω)` under supply `S`. -/
def MeasurableAdaptiveProtocol.stoppedTranscriptProb {d Out : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] {B : ℕ}
    (P : MeasurableAdaptiveProtocol d Out B) (S : AdaptiveBatchProtocol.BatchSupply d B)
    (E : Set (StoppedTranscript P.Ω)) : ℝ :=
  P.withStoppedTranscript.eventProb S E

/-- Helper: supremum bound from uniform pointwise event bound (nonempty via `∅`). -/
private lemma sSup_event_diff_le {α : Type} (m : MeasurableSpace α)
    (p q : Set α → ℝ) {C : ℝ}
    (hbound : ∀ E : Set α, @MeasurableSet α m E → |p E - q E| ≤ C) :
    sSup {r : ℝ | ∃ E : Set α, @MeasurableSet α m E ∧ r = |p E - q E|} ≤ C := by
  refine csSup_le ?_ ?_
  · exact ⟨|p ∅ - q ∅|, ∅, @MeasurableSet.empty α m, rfl⟩
  · rintro r ⟨E, hE, rfl⟩
    exact hbound E hE

/-- **Lemma I.3 — Literal Stopped-Transcript TV Transfer (`app_symmetric.tex:20–32, 63–70`):**
    For ANY `MeasurableAdaptiveProtocol d Out B` with total copies `≤ m` along every trajectory,
    the averaged stopped classical transcript law `(τ, y_0, ..., y_{τ-1})` (excluding post-stop tails)
    under `randPhaseState ρ s` lies within `(1/2) m^2 h + (exp(m^2 h / 2) - 1)` in **total
    variation** (`sSup` over ALL measurable stopped-transcript events `E : Set (StoppedTranscript P.Ω)`)
    of the stopped transcript law under `symSupply ρ`! -/
theorem lem_sym_transfer_stopped_transcript_measurable {d Out : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] {B m : ℕ}
    (ρ : MState d)
    (P : MeasurableAdaptiveProtocol d Out B)
    (hterm_sym : P.terminatesAS (symSupply ρ))
    (hterm_pure : ∀ s : d → Bool,
      P.terminatesAS (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)))
    (hcap : ∀ ω : Path P.Ω, P.totalCopies ω ≤ (m : ENNReal)) :
    let h := ‖ρ.m‖
    (∀ A : HermitianMat d ℂ, ‖A.mat‖ ≤ 1 →
      probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => (randPhaseState ρ s).exp_val A) = ρ.exp_val A ∧
      probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => ((randPhaseState ρ s).exp_val A - ρ.exp_val A) ^ 2) ≤ 2 * h) ∧
    (∀ {E : Set (StoppedTranscript P.Ω)}, MeasurableStoppedTranscriptSet P E →
      |probExpect (ProbDistribution.uniform (α := d → Bool))
          (fun s => P.stoppedTranscriptProb (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)) E) -
        P.stoppedTranscriptProb (symSupply ρ) E| ≤
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 * h + (Real.exp ((m : ℝ) ^ 2 * h / 2) - 1)) ∧
    sSup {r : ℝ | ∃ E : Set (StoppedTranscript P.Ω), MeasurableStoppedTranscriptSet P E ∧
      r = |probExpect (ProbDistribution.uniform (α := d → Bool))
            (fun s => P.stoppedTranscriptProb (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)) E) -
          P.stoppedTranscriptProb (symSupply ρ) E|} ≤
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 * h + (Real.exp ((m : ℝ) ^ 2 * h / 2) - 1) := by
  intro h
  have hmain := @lem_sym_transfer_measurable d (StoppedTranscript P.Ω) _ _
    (measurableSpaceStoppedTranscript P.Ω P.instMeas) B m ρ P.withStoppedTranscript
    hterm_sym hterm_pure hcap
  refine ⟨hmain.1, fun hE => hmain.2 hE, ?_⟩
  exact sSup_event_diff_le (measurableSpaceStoppedTranscript P.Ω P.instMeas)
    (fun E => probExpect (ProbDistribution.uniform (α := d → Bool))
      (fun s => P.stoppedTranscriptProb (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)) E))
    (fun E => P.stoppedTranscriptProb (symSupply ρ) E)
    (fun _ hE => hmain.2 hE)

/-- **Lemma I.3 (Real-Eigenbasis Version) — Literal Stopped-Transcript TV Transfer:**
    Same exact zero-slack stopped-transcript total-variation transfer for real symmetric states `ρ`
    and real random-phase pure states `realRandPhaseKet ρ hreal s`. -/
theorem lem_sym_transfer_real_stopped_transcript_measurable {d Out : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] {B m : ℕ}
    (ρ : MState d) (hreal : IsRealMatrix ρ.m)
    (P : MeasurableAdaptiveProtocol d Out B)
    (hterm_sym : P.terminatesAS (symSupply ρ))
    (hterm_pure : ∀ s : d → Bool,
      P.terminatesAS (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))))
    (hcap : ∀ ω : Path P.Ω, P.totalCopies ω ≤ (m : ENNReal)) :
    let h := ‖ρ.m‖
    (∀ s : d → Bool, IsRealKet (realRandPhaseKet ρ hreal s)) ∧
    (∀ A : HermitianMat d ℂ, ‖A.mat‖ ≤ 1 →
      probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => (MState.pure (realRandPhaseKet ρ hreal s)).exp_val A) = ρ.exp_val A ∧
      probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => ((MState.pure (realRandPhaseKet ρ hreal s)).exp_val A - ρ.exp_val A) ^ 2) ≤ 2 * h) ∧
    (∀ {E : Set (StoppedTranscript P.Ω)}, MeasurableStoppedTranscriptSet P E →
      |probExpect (ProbDistribution.uniform (α := d → Bool))
          (fun s => P.stoppedTranscriptProb (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))) E) -
        P.stoppedTranscriptProb (symSupply ρ) E| ≤
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 * h + (Real.exp ((m : ℝ) ^ 2 * h / 2) - 1)) ∧
    sSup {r : ℝ | ∃ E : Set (StoppedTranscript P.Ω), MeasurableStoppedTranscriptSet P E ∧
      r = |probExpect (ProbDistribution.uniform (α := d → Bool))
            (fun s => P.stoppedTranscriptProb (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))) E) -
          P.stoppedTranscriptProb (symSupply ρ) E|} ≤
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 * h + (Real.exp ((m : ℝ) ^ 2 * h / 2) - 1) := by
  intro h
  have hmain := @lem_sym_transfer_real_measurable d (StoppedTranscript P.Ω) _ _
    (measurableSpaceStoppedTranscript P.Ω P.instMeas) B m ρ hreal P.withStoppedTranscript
    hterm_sym hterm_pure hcap
  refine ⟨hmain.1, hmain.2.1, fun hE => hmain.2.2 hE, ?_⟩
  exact sSup_event_diff_le (measurableSpaceStoppedTranscript P.Ω P.instMeas)
    (fun E => probExpect (ProbDistribution.uniform (α := d → Bool))
      (fun s => P.stoppedTranscriptProb (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))) E))
    (fun E => P.stoppedTranscriptProb (symSupply ρ) E)
    (fun _ hE => hmain.2.2 hE)

private lemma compBasis1QubitMat_herm (y : Fin 2) :
    (Matrix.diagonal (fun f : Fin 1 → Qubit => if f 0 = y then (1 : ℂ) else 0)) ∈
      selfAdjoint (Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ) := by
  rw [selfAdjoint.mem_iff]
  ext x z
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : x = z
  · subst h
    by_cases h0 : x 0 = y <;> simp [h0]
  · simp [h, Ne.symm h]

def compBasis1QubitMat (y : Fin 2) : HermitianMat (Fin 1 → Qubit) ℂ :=
  ⟨Matrix.diagonal (fun f : Fin 1 → Qubit => if f 0 = y then (1 : ℂ) else 0),
    compBasis1QubitMat_herm y⟩

/-- 1-qubit computational-basis measurement POVM on `Fin 1 → Qubit` with outcomes `Fin 2`. -/
def compBasis1QubitPOVM : POVM (Fin 2) (Fin 1 → Qubit) where
  mats := compBasis1QubitMat
  nonneg := fun y => by
    rw [HermitianMat.zero_le_iff]
    exact Matrix.PosSemidef.diagonal fun f => by split_ifs <;> norm_num
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    ext x z
    change (∑ y : Fin 2, (compBasis1QubitMat y).mat) x z = _
    simp only [compBasis1QubitMat, Matrix.sum_apply, Matrix.one_apply, Fin.sum_univ_two]
    by_cases h : x = z
    · subst h
      simp only [↓reduceIte]
      by_cases h0 : x 0 = 0
      · simp [h0]
      · have h1 : x 0 = 1 := Fin.ext (by
          have hlt := (x 0).isLt
          have hne : (x 0).val ≠ 0 := fun hv => h0 (Fin.ext hv)
          omega)
        simp [h1]
    · simp [h]

/-- Concrete 1-qubit test protocol for `TRANSCRIPT` Check:
    - Round 0: measures `compBasis1QubitPOVM` (1 copy).
    - Round 1: halts with decision `true` if round-0 outcome was `0`; otherwise takes a second
      `compBasis1QubitPOVM` shot (1 copy).
    - Round `t ≥ 2`: always halts with the EXACT SAME decision `true`.
    Every trajectory uses `≤ 2` copies and ALWAYS outputs `true`, yet stopping time `τ ∈ {1, 2}`
    depends strictly on the measured state! -/
def sameDecisionDiffStopProtocol : MeasurableAdaptiveProtocol Qubit Bool 1 where
  Ω := fun _ => Fin 2
  instMeas := fun _ => inferInstance
  defaultOut := true
  shouldHalt := fun t h =>
    match t with
    | 0 => false
    | 1 => decide ((h ⟨1, Finset.mem_Iic.mpr le_rfl⟩ : Fin 2) = 0)
    | _ + 2 => true
  measurable_shouldHalt := fun t => by
    cases t with
    | zero => exact measurable_const
    | succ t' =>
        cases t' with
        | zero =>
            exact (Measurable.of_discrete (f := fun y : Fin 2 => decide (y = 0))).comp
              (measurable_pi_apply (⟨1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 1))
        | succ _ => exact measurable_const
  haltOut := fun _ _ => true
  measurable_haltOut := fun _ => measurable_const
  batchSize := fun _ _ => 1
  batchSize_le := fun _ _ => le_rfl
  measurable_batchSize := fun _ => measurable_const
  povm := fun _ _ => MeasurablePOVM.ofDiscrete compBasis1QubitPOVM
  measurable_povm := fun _ _ _ _ _ _ => by
    split_ifs <;> exact measurable_const

/-- **Concrete `TRANSCRIPT` Check (the paper correspondence review):**
    Verifies on `sameDecisionDiffStopProtocol`:
    1. Two concrete paths `ω₁, ω₂` produce the EXACT same decision (`true`) at distinct stopping
       times (`1 ≠ 2`), so their stopped transcripts are distinct and separated by the measurable
       stopped-transcript event `E_t1 := {x | x.1 = 1}`.
    2. A third path `ω₁'` agreeing with `ω₁` on `s ≤ 1` and differing on the post-stop tail `s = 2`
       produces the EXACT same stopped transcript (`stoppedTranscript_tail_indep`).
    3. Every trajectory terminates by round 2 with `totalCopies ≤ 2`, so decision-only event `{true}`
       has probability `1` for every state, while `lem_sym_transfer_stopped_transcript_measurable`
       applies directly at `m = 2` to EVERY measurable stopped-transcript event (including `E_t1`)! -/
theorem regression_transcript_same_decision_diff_stop :
    let P := sameDecisionDiffStopProtocol
    let ω₁ : Path P.Ω := fun s => match s with | 0 => PUnit.unit | _ + 1 => (0 : Fin 2)
    let ω₂ : Path P.Ω := fun s => match s with | 0 => PUnit.unit | _ + 1 => (1 : Fin 2)
    let ω₁' : Path P.Ω := fun s => match s with | 0 => PUnit.unit | 1 => (0 : Fin 2) | _ + 2 => (1 : Fin 2)
    let E_t1 : Set (StoppedTranscript P.Ω) := {x | x.1 = 1}
    P.stoppedOut ω₁ = true ∧ P.stoppedOut ω₂ = true ∧
    P.stoppingTime ω₁ = (1 : ℕ∞) ∧ P.stoppingTime ω₂ = (2 : ℕ∞) ∧
    P.withStoppedTranscript.stoppedOut ω₁ ≠ P.withStoppedTranscript.stoppedOut ω₂ ∧
    P.withStoppedTranscript.stoppedOut ω₁ ∈ E_t1 ∧ P.withStoppedTranscript.stoppedOut ω₂ ∉ E_t1 ∧
    ω₁ 2 ≠ ω₁' 2 ∧ P.withStoppedTranscript.stoppedOut ω₁ = P.withStoppedTranscript.stoppedOut ω₁' ∧
    MeasurableStoppedTranscriptSet P E_t1 ∧
    (∀ ω : Path P.Ω, P.totalCopies ω ≤ (2 : ENNReal)) ∧
    (∀ S : AdaptiveBatchProtocol.BatchSupply Qubit 1, P.terminatesAS S) ∧
    (∀ S : AdaptiveBatchProtocol.BatchSupply Qubit 1, P.eventProb S {true} = 1) ∧
    (∀ ρ : MState Qubit,
      |probExpect (ProbDistribution.uniform (α := Qubit → Bool))
          (fun s => P.stoppedTranscriptProb (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)) E_t1) -
        P.stoppedTranscriptProb (symSupply ρ) E_t1| ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ 2 * ‖ρ.m‖ + (Real.exp ((2 : ℝ) ^ 2 * ‖ρ.m‖ / 2) - 1)) := by
  intro P ω₁ ω₂ ω₁' E_t1
  have hh1 : P.haltsAt 1 ω₁ = true := by
    unfold MeasurableAdaptiveProtocol.haltsAt
    simp [P, sameDecisionDiffStopProtocol, ω₁]
  have hh2 : P.haltsAt 2 ω₂ = true := by
    unfold MeasurableAdaptiveProtocol.haltsAt
    simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_range]
    refine ⟨rfl, fun s hs => ?_⟩
    interval_cases s <;> simp [P, sameDecisionDiffStopProtocol, ω₂]
  have hst1 : P.stoppingTime ω₁ = (1 : ℕ∞) := (P.stoppingTime_eq_coe_iff 1 ω₁).mpr hh1
  have hst2 : P.stoppingTime ω₂ = (2 : ℕ∞) := (P.stoppingTime_eq_coe_iff 2 ω₂).mpr hh2
  have ho1 : P.stoppedOut ω₁ = true := by rw [P.stoppedOut_of_haltsAt hh1]; rfl
  have ho2 : P.stoppedOut ω₂ = true := by rw [P.stoppedOut_of_haltsAt hh2]; rfl
  have htr1 : P.withStoppedTranscript.stoppedOut ω₁ = ⟨1, Preorder.frestrictLe 1 ω₁⟩ :=
    P.withStoppedTranscript.stoppedOut_of_haltsAt hh1
  have htr2 : P.withStoppedTranscript.stoppedOut ω₂ = ⟨2, Preorder.frestrictLe 2 ω₂⟩ :=
    P.withStoppedTranscript.stoppedOut_of_haltsAt hh2
  have hne_tr : P.withStoppedTranscript.stoppedOut ω₁ ≠ P.withStoppedTranscript.stoppedOut ω₂ := by
    rw [htr1, htr2]; intro h; have := congrArg Sigma.fst h; simp at this
  have htail : P.withStoppedTranscript.stoppedOut ω₁ = P.withStoppedTranscript.stoppedOut ω₁' :=
    (P.stoppedTranscript_tail_indep hh1 (fun s hs => by
      interval_cases s <;> rfl)).2
  have hE_meas : MeasurableStoppedTranscriptSet P E_t1 :=
    measurable_sigmaFst_stoppedTranscript P {1}
  have hcap : ∀ ω : Path P.Ω, P.totalCopies ω ≤ (2 : ENNReal) := by
    intro ω
    rw [P.totalCopies_eq_iSup_copiesBefore]
    refine iSup_le fun T => ?_
    have hzero : ∀ t : ℕ, 2 ≤ t → P.stepCopies t ω = 0 := fun t ht => by
      unfold MeasurableAdaptiveProtocol.stepCopies
      have hnot : ¬ ∀ s ∈ Finset.range (t + 1), P.shouldHalt s (Preorder.frestrictLe s ω) = false := by
        intro hall
        have h2 := hall 2 (Finset.mem_range.mpr (by omega))
        simp [P, sameDecisionDiffStopProtocol] at h2
      simp only [hnot, ↓reduceIte]
    have hle : P.copiesBefore T ω ≤ 2 := by
      unfold MeasurableAdaptiveProtocol.copiesBefore
      calc ∑ t ∈ Finset.range T, P.stepCopies t ω
          ≤ ∑ t ∈ Finset.range (max T 2), P.stepCopies t ω :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left T 2))
        _ = ∑ t ∈ Finset.range 2, P.stepCopies t ω := by
            symm
            refine Finset.sum_subset (Finset.range_mono (le_max_right T 2)) fun t _ ht => ?_
            exact hzero t (by simp [Finset.mem_range] at ht; omega)
        _ = P.stepCopies 0 ω + P.stepCopies 1 ω := by simp [Finset.sum_range_succ]
        _ ≤ 1 + 1 := by
            apply Nat.add_le_add <;> (unfold MeasurableAdaptiveProtocol.stepCopies; split_ifs <;> simp [P, sameDecisionDiffStopProtocol])
        _ = 2 := by norm_num
    exact_mod_cast hle
  have hterm : ∀ S : AdaptiveBatchProtocol.BatchSupply Qubit 1, P.terminatesAS S := by
    intro S
    unfold MeasurableAdaptiveProtocol.terminatesAS
    have hall : {ω : Path P.Ω | P.stoppingTime ω < ⊤} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hle2 : P.stoppingTime ω ≤ (2 : ℕ∞) := iInf₂_le 2 (by rfl)
      exact lt_of_le_of_lt hle2 (ENat.natCast_lt_top 2)
    rw [hall, measure_univ]
  have hev_true : ∀ S : AdaptiveBatchProtocol.BatchSupply Qubit 1, P.eventProb S {true} = 1 := by
    intro S
    unfold MeasurableAdaptiveProtocol.eventProb
    have hall : {ω : Path P.Ω | P.stoppingTime ω < ⊤ ∧ P.stoppedOut ω ∈ ({true} : Set Bool)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      have hle2 : P.stoppingTime ω ≤ (2 : ℕ∞) := iInf₂_le 2 (by rfl)
      refine ⟨lt_of_le_of_lt hle2 (ENat.natCast_lt_top 2), ?_⟩
      unfold MeasurableAdaptiveProtocol.stoppedOut
      cases P.stoppingTime ω <;> rfl
    rw [hall, measure_univ, ENNReal.toReal_one]
  refine ⟨ho1, ho2, hst1, hst2, hne_tr, by rw [htr1]; rfl, by rw [htr2]; simp [E_t1],
    by show (0 : Fin 2) ≠ (1 : Fin 2); decide, htail, hE_meas, hcap, hterm, hev_true, fun ρ => ?_⟩
  exact (lem_sym_transfer_stopped_transcript_measurable ρ P (hterm _) (fun s => hterm _) hcap).2.1 hE_meas

end TranscriptClosure

/-! ## Section 2: `SHORT` — Measurable Table 3 / K.2 Lower Bounds on Elementary Short-Prep Family -/

section ShortElementaryMeasurable

/-- General finite-index 3-run median lift for arbitrary finite index type `κ` (`κ → ℝ`). -/
private lemma lift_finite_pi_lb_local {d κ : Type} [Fintype d] [DecidableEq d] [Fintype κ] {B : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : MeasurableAdaptiveProtocol d (κ → ℝ) B)
    (ρ : ι → MState d) (μ : ι → κ → ℝ) {ε δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hterm : ∀ i, P.terminatesAS (AdaptiveBatchProtocol.iidSupply (ρ i)))
    (hfin : ∀ i, P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply (ρ i)))
    (hsucc : ∀ i, 1 - δ ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply (ρ i))
      {v | ∀ k : κ, |v k - μ i k| ≤ ε})
    {η : ℝ} (hη : 0 < η) :
    ∃ P_fin : AdaptiveBatchProtocol d (κ → ℝ) B,
      (∀ i, 1 - δ ≤ @probEvent _ _ (P_fin.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => ∀ k : κ, |AdaptiveBatchProtocol.transcriptOut τ k - μ i k| ≤ ε)
        (Classical.decPred _)) ∧
      (∀ i, P_fin.expectedCopies (ρ i) ≤ 3 * (P.expectedCopies (ρ i) + η)) := by
  classical
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let gTo : (κ → ℝ) → (Fin (Fintype.card κ) → ℝ) := fun v j => v (e.symm j)
  have hgTo : Measurable gTo := measurable_pi_iff.mpr fun j => measurable_pi_apply (e.symm j)
  let P' := P.mapOut gTo hgTo
  have hprops := fun i => P.mapOut_props gTo hgTo (AdaptiveBatchProtocol.iidSupply (ρ i))
  have hsucc' : ∀ i, 1 - δ ≤ P'.eventProb (AdaptiveBatchProtocol.iidSupply (ρ i))
      {w | ∀ j : Fin (Fintype.card κ), |w j - μ i (e.symm j)| ≤ ε} := fun i => by
    rw [(hprops i).2.2.2.2.2]
    refine (hsucc i).trans_eq ?_
    congr 1; ext v
    change (∀ k : κ, |v k - μ i k| ≤ ε) ↔ ∀ j : Fin (Fintype.card κ), |v (e.symm j) - μ i (e.symm j)| ≤ ε
    exact ⟨fun h j => h (e.symm j), fun h k => by simpa [e.symm_apply_apply] using h (e k)⟩
  obtain ⟨Q', hQ'_acc, hQ'_cop⟩ := lift_finite_vector_lb P' ρ (fun i j => μ i (e.symm j))
    hδ0 hδ1 (fun i => (hprops i).2.1.mpr (hterm i)) (fun i => (hprops i).2.2.1.mpr (hfin i)) hsucc' hη
  let gBack : (Fin (Fintype.card κ) → ℝ) → (κ → ℝ) := fun w k => w (e k)
  refine ⟨protocolMapOut gBack Q', fun i => ?_, fun i => ?_⟩
  · have hmap := @protocolMapOut_event_and_copies _ _ _ _ _ B gBack Q' (ρ i)
      (fun v => ∀ k : κ, |v k - μ i k| ≤ ε) (Classical.decPred _)
    have hev_eq : @probEvent _ _ ((protocolMapOut gBack Q').transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => ∀ k : κ, |AdaptiveBatchProtocol.transcriptOut τ k - μ i k| ≤ ε) (Classical.decPred _) =
      @probEvent _ _ (Q'.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => ∀ j : Fin (Fintype.card κ), |AdaptiveBatchProtocol.transcriptOut τ j - μ i (e.symm j)| ≤ ε)
        (Classical.decPred _) := by
      have h1 : @protocolEventProb _ _ _ _ B (protocolMapOut gBack Q') (ρ i)
          (fun v => ∀ k : κ, |v k - μ i k| ≤ ε) (Classical.decPred _) =
        @protocolEventProb _ _ _ _ B Q' (ρ i)
          (fun w => ∀ k : κ, |gBack w k - μ i k| ≤ ε) (Classical.decPred _) := hmap.1
      change @protocolEventProb _ _ _ _ B (protocolMapOut gBack Q') (ρ i)
        (fun v => ∀ k : κ, |v k - μ i k| ≤ ε) (Classical.decPred _) = _
      rw [h1]
      unfold protocolEventProb probEvent
      congr 1; ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, gBack]
      exact ⟨fun h j => by simpa [e.apply_symm_apply] using h (e.symm j),
        fun h k => by simpa [e.symm_apply_apply] using h (e k)⟩
    rw [hev_eq]; exact hQ'_acc i
  · have hmap := @protocolMapOut_event_and_copies _ _ _ _ _ B gBack Q' (ρ i) (fun _ => True) (Classical.decPred _)
    rw [hmap.2]
    exact (hQ'_cop i).trans_eq (by
      change 3 * (P'.expectedCopiesSupply (AdaptiveBatchProtocol.iidSupply (ρ i)) + η) = _
      rw [(hprops i).2.2.2.2.1]; rfl)

/-- Factor any `PoolEnsembleTransfer` at `m₀_max = ⌊M_cap⌋` into an explicit FINITE subset
    `Set.range ketAt ⊆ Fam` valid simultaneously for all `m₀ ≤ M_cap`. -/
private lemma pool_finFam_transfer {n d : ℕ} {lamH ε δ u M_cap : ℝ}
    {Fam : Set (Ket (HalfFilled n))}
    (htrans_max : PoolEnsembleTransfer n d (Nat.floor M_cap) lamH ε δ u Fam) :
    ∃ (FinIdx : Type) (_ : Fintype FinIdx) (ketAt : FinIdx → Ket (HalfFilled n)),
      (∀ p : FinIdx, ketAt p ∈ Fam) ∧
      (∀ m₀ : ℕ, (m₀ : ℝ) ≤ M_cap → PoolEnsembleTransfer n d m₀ lamH ε δ u (Set.range ketAt)) := by
  classical
  let codeToW : (StarDouble n → Fin 3) → (StarDouble n → ℝ) := fun c s =>
    match c s with | 0 => 0 | 1 => u | 2 => 2 * u
  let FinAdm := {c : StarDouble n → Fin 3 // AdmissiblePoolWeight n d u (codeToW c)}
  let Ωc : FinAdm → Type := fun c => (htrans_max (codeToW c.1) c.2).choose
  let instFc : ∀ c : FinAdm, Fintype (Ωc c) := fun c => (htrans_max (codeToW c.1) c.2).choose_spec.choose
  let μc : ∀ c : FinAdm, @ProbDistribution (Ωc c) (instFc c) := fun c =>
    (htrans_max (codeToW c.1) c.2).choose_spec.choose_spec.choose
  let ψc : ∀ c : FinAdm, Ωc c → Ket (HalfFilled n) := fun c =>
    (htrans_max (codeToW c.1) c.2).choose_spec.choose_spec.choose_spec.choose
  have hspec_c := fun c : FinAdm =>
    (htrans_max (codeToW c.1) c.2).choose_spec.choose_spec.choose_spec.choose_spec
  let : ∀ c : FinAdm, Fintype (Ωc c) := instFc
  refine ⟨Σ c : FinAdm, Ωc c, inferInstance, fun p => ψc p.1 p.2, fun p => (hspec_c p.1).1 p.2, ?_⟩
  intro m₀ hm₀ w hadm
  let c0 : StarDouble n → Fin 3 := fun s => if w s = 0 then 0 else if w s = u then 1 else 2
  have hcw : w = codeToW c0 := by
    funext s; dsimp only [codeToW, c0]
    rcases hadm.2.1 s with h0 | h1 | h2
    · rw [ite_eq_left h0]; exact h0
    · by_cases h0 : w s = 0
      · rw [ite_eq_left h0]; exact h0
      · rw [ite_eq_right h0, ite_eq_left h1]; exact h1
    · by_cases h0 : w s = 0
      · rw [ite_eq_left h0]; exact h0
      · by_cases hu1 : w s = u
        · rw [ite_eq_right h0, ite_eq_left hu1]; exact hu1
        · rw [ite_eq_right h0, ite_eq_right hu1]; exact h2
  have hm₀_le_max : m₀ ≤ Nat.floor M_cap := Nat.le_floor hm₀
  revert hadm
  rw [hcw]
  intro hadm
  let c : FinAdm := ⟨c0, hadm⟩
  refine ⟨Ωc c, instFc c, μc c, ψc c, fun ω => ⟨⟨c, ω⟩, rfl⟩, (hspec_c c).2.1,
    fun B_any Out Q hle => (hspec_c c).2.2 B_any Out Q (fun τ => (hle τ).trans hm₀_le_max)⟩

private lemma short_prep_cost_le_local {n K d m₀ act : ℕ} {C_poly L δ : ℝ}
    (hn64 : 64 ≤ n) (hCK : C_poly ≤ (K : ℝ)) (hd_n : d ≤ n) (hact : act ≤ d)
    (hL : 192 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (hL_poly : L ≤ (n : ℝ) ^ C_poly) (hδ_poly : δ⁻¹ ≤ (n : ℝ) ^ C_poly)
    (hm₀_le : (m₀ : ℝ) ≤ 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2) :
    (2 * max m₀ 2 * (d + 1) + 14) * n ≤ 100000 * n ^ (3 * K + 8) ∧
    (n + 1) * (n * (n / 2 + 1) + 1) + 180 * (act + 1) * (2 * max m₀ 2 * (d + 1)) * n ^ 2 ≤
      100000 * n ^ (3 * K + 8) := by
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hL_le : L ≤ (n : ℝ) ^ K :=
    hL_poly.trans (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hnR1 hCK)
  have hδi_le : δ⁻¹ ≤ (n : ℝ) ^ K :=
    hδ_poly.trans (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hnR1 hCK)
  have hlog_le : 1 + Real.log ((n : ℝ) / δ) ≤ 2 * (n : ℝ) ^ (K + 1) := by
    have h1 : Real.log ((n : ℝ) / δ) ≤ (n : ℝ) / δ := by
      have := Real.log_le_sub_one_of_pos (div_pos hnR_pos hδ0); linarith
    have h2 : (n : ℝ) / δ ≤ (n : ℝ) ^ (K + 1) := by
      rw [div_eq_mul_inv, pow_succ']; exact mul_le_mul_of_nonneg_left hδi_le hnR_pos.le
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (K + 1) := one_le_pow₀ hnR1
    linarith
  have hM_le : 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2 ≤ 52 * (n : ℝ) ^ (3 * K + 3) := by
    have hL2 : L ^ 2 ≤ (n : ℝ) ^ (2 * K) := by
      calc L ^ 2 ≤ ((n : ℝ) ^ K) ^ 2 := pow_le_pow_left₀ (by linarith) hL_le 2
        _ = (n : ℝ) ^ (2 * K) := by rw [← pow_mul]; ring_nf
    have h1 : 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) ≤ 50 * (n : ℝ) ^ (3 * K + 3) := by
      have hnn : 0 ≤ 1 + Real.log ((n : ℝ) / δ) := by
        have : 1 ≤ (n : ℝ) / δ := by rw [one_le_div hδ0]; linarith
        linarith [Real.log_nonneg this]
      calc _ ≤ 25 * (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * K) * (2 * (n : ℝ) ^ (K + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by positivity)) hlog_le hnn (by positivity)
        _ = 50 * (n : ℝ) ^ (3 * K + 3) := by
            rw [show (n : ℝ) ^ (3 * K + 3) = (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * K) * (n : ℝ) ^ (K + 1) by
              rw [← pow_add, ← pow_add]; congr 1; omega]; ring
    have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) ^ (3 * K + 3) := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ (3 * K + 3) := one_le_pow₀ hnR1; linarith
    linarith
  have hmax_le : (max m₀ 2 : ℕ) ≤ 52 * n ^ (3 * K + 3) := by
    have hR : ((max m₀ 2 : ℕ) : ℝ) ≤ ((52 * n ^ (3 * K + 3) : ℕ) : ℝ) := by
      push_cast [Nat.cast_max]
      apply max_le (hm₀_le.trans hM_le)
      have : (1 : ℝ) ≤ (n : ℝ) ^ (3 * K + 3) := one_le_pow₀ hnR1; linarith
    exact_mod_cast hR
  have hT_le : 2 * max m₀ 2 * (d + 1) ≤ 208 * n ^ (3 * K + 4) := by
    have hd1 : d + 1 ≤ 2 * n := by omega
    calc 2 * max m₀ 2 * (d + 1) ≤ 2 * (52 * n ^ (3 * K + 3)) * (2 * n) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hmax_le) hd1
      _ = 208 * (n ^ (3 * K + 3) * n) := by ring
      _ = 208 * n ^ (3 * K + 4) := by rw [← pow_succ]
  have hdicke : (n + 1) * (n * (n / 2 + 1) + 1) ≤ 10 * n ^ 3 := by
    have h1 : n + 1 ≤ 2 * n := by omega
    have hdiv : n / 2 + 1 ≤ n := by omega
    have h2 : n * (n / 2 + 1) + 1 ≤ 2 * n ^ 2 := by
      calc n * (n / 2 + 1) + 1 ≤ n * n + n * n := Nat.add_le_add (Nat.mul_le_mul_left n hdiv) (by nlinarith)
        _ = 2 * n ^ 2 := by ring
    calc (n + 1) * (n * (n / 2 + 1) + 1) ≤ (2 * n) * (2 * n ^ 2) := Nat.mul_le_mul h1 h2
      _ = 4 * n ^ 3 := by ring
      _ ≤ 10 * n ^ 3 := by omega
  have hphase : (act + 1) * (2 * max m₀ 2 * (d + 1)) * n ^ 2 ≤ 416 * n ^ (3 * K + 7) := by
    have hs1 : act + 1 ≤ 2 * n := by omega
    calc (act + 1) * (2 * max m₀ 2 * (d + 1)) * n ^ 2
        ≤ (2 * n) * (208 * n ^ (3 * K + 4)) * n ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hs1 hT_le)
      _ = 416 * (n ^ (3 * K + 4) * n * n ^ 2) := by ring
      _ = 416 * n ^ (3 * K + 7) := by
          rw [show n ^ (3 * K + 7) = n ^ (3 * K + 4) * n * n ^ 2 by rw [← pow_succ, ← pow_add]]
  have hn1_le : n ≤ n ^ (3 * K + 8) := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ (3 * K + 8) := Nat.pow_le_pow_right hn_pos (by omega)
  have hn3_le : n ^ 3 ≤ n ^ (3 * K + 8) := Nat.pow_le_pow_right hn_pos (by omega)
  have hn5_le : n ^ (3 * K + 5) ≤ n ^ (3 * K + 8) := Nat.pow_le_pow_right hn_pos (by omega)
  have hn7_le : n ^ (3 * K + 7) ≤ n ^ (3 * K + 8) := Nat.pow_le_pow_right hn_pos (by omega)
  have hanc : (2 * max m₀ 2 * (d + 1) + 14) * n ≤ 208 * n ^ (3 * K + 5) + 14 * n := by
    have hmul : (2 * max m₀ 2 * (d + 1)) * n ≤ 208 * n ^ (3 * K + 5) := by
      calc (2 * max m₀ 2 * (d + 1)) * n ≤ (208 * n ^ (3 * K + 4)) * n := Nat.mul_le_mul_right n hT_le
        _ = 208 * (n ^ (3 * K + 4) * n) := by ring
        _ = 208 * n ^ (3 * K + 5) := by rw [← pow_succ]
    nlinarith
  have h180 : 180 * (act + 1) * (2 * max m₀ 2 * (d + 1)) * n ^ 2 ≤ 180 * (416 * n ^ (3 * K + 7)) := by
    have heq : 180 * (act + 1) * (2 * max m₀ 2 * (d + 1)) * n ^ 2 =
        180 * ((act + 1) * (2 * max m₀ 2 * (d + 1)) * n ^ 2) := by ring
    rw [heq]; exact Nat.mul_le_mul_left 180 hphase
  constructor <;> omega

/-- `PoolEnsembleTransfer` directly into `ShortCircuitUniformHF n (100000 * n ^ (3 * K + 8))`
    built exclusively from public lemmas in `WUP.FermionicPool.Lower`. -/
private lemma short_prep_transfer_local {n K d m₀ e_q : ℕ} {C_poly lamH ε δ : ℝ}
    (hn64 : 64 ≤ n) (hCK : C_poly ≤ (K : ℝ)) (hd_n : d ≤ n) (hd_q : d ≤ 2 ^ e_q)
    (he_q : e_q + 2 ≤ n) (hlam : 0 < lamH) (hε : 0 < ε) (hL : 192 ≤ lamH / ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (hL_poly : lamH / ε ≤ (n : ℝ) ^ C_poly) (hδ_poly : δ⁻¹ ≤ (n : ℝ) ^ C_poly)
    (hm₀_le : (m₀ : ℝ) ≤ 25 * (n : ℝ) ^ 2 * (lamH / ε) ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2)
    (hcap3 : (25 * (n : ℝ) ^ 2 * (lamH / ε) ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2) ^ 2 *
        (5 + (n : ℝ) ^ 2) / (Fintype.card (HalfFilled n) : ℝ) ≤ δ / 64)
    (hcap4 : 16 * ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) * (lamH / ε) ^ 2 *
        ((64 + 16 * (n : ℝ) ^ 2) / (Fintype.card (HalfFilled n) : ℝ)) ≤ δ / 64) :
    PoolEnsembleTransfer n d m₀ lamH ε δ (1 / (2 * ((2 : ℝ) ^ e_q) ^ 2))
      (ShortCircuitUniformHF n (100000 * n ^ (3 * K + 8))) := by
  intro w hadm
  set L : ℝ := lamH / ε
  have hn_pos : 0 < n := by omega
  have hW_lt : ∑ s : StarDouble n, |w s| < 1 := by linarith only [hadm.2.2]
  obtain ⟨spec, hspec_card, hspec_w⟩ := exists_coloredMatchingSpec (e_q := e_q) hd_q w hadm.1 hadm.2.1
  set M_cap : ℝ := 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2
  set D : ℝ := (Fintype.card (HalfFilled n) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (card_halfFilled_pos n)
  set T : ℕ := 2 * max m₀ 2 * (d + 1)
  have hT1 : 1 ≤ T := by
    have : 2 ≤ max m₀ 2 := le_max_right m₀ 2
    dsimp only [T]; nlinarith
  have hTm : 2 * m₀ * (spec.active.card + 1) ≤ T :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (le_max_left m₀ 2)) (Nat.add_le_add_right hspec_card 1)
  have hT2 : 4 * (spec.active.card + 1) ≤ T := by
    have h1 : 4 ≤ 2 * max m₀ 2 := by have := le_max_right m₀ 2; omega
    exact Nat.mul_le_mul h1 (Nat.add_le_add_right hspec_card 1)
  have hcosts := short_prep_cost_le_local hn64 hCK hd_n hspec_card hL hδ0 hδ1 hL_poly hδ_poly hm₀_le
  have hanc_bound : phaseWorkAncillas n e_q T ≤ 100000 * n ^ (3 * K + 8) :=
    (phaseWorkAncillas_le (by omega) he_q).trans hcosts.1
  have hgate_bound : ∀ c : Fin T → GaloisField 2 n,
      totalDickeCost (dickePrepCircuit n) + (matchedPhaseCircuit hn_pos he_q spec c).length ≤
        100000 * n ^ (3 * K + 8) := fun c =>
    (Nat.add_le_add (dickePrepCircuit_cost_le n)
      (matchedPhaseCircuit_length_le (by omega) hT1 he_q spec c)).trans hcosts.2
  have hW_spec38 : ∑ s : StarDouble n, |spec.weight s| ≤ 3 / 8 := by rw [hspec_w]; exact hadm.2.2
  have hW_spec_lt : ∑ s : StarDouble n, |spec.weight s| < 1 := by rw [hspec_w]; exact hW_lt
  refine ⟨Fin T → GaloisField 2 n, inferInstance, ProbDistribution.uniform,
    fun c => matchedPhaseKet spec (polyMatchRec hn_pos he_q c), ?_, ?_, ?_⟩
  · intro c
    refine ⟨matchedPhaseKet_isReal spec _, matchedPhaseKet_uniform_prob spec _,
      dickePrepCircuit n, phaseWorkAncillas n e_q T, matchedPhaseCircuit hn_pos he_q spec c,
      hanc_bound, hgate_bound c, ?_, ?_⟩
    · simpa only [card_halfFilled] using evalDickeCircuit_dickePrep n
    · intro x s'
      rw [evalRealCircuit_matchedPhaseCircuit hn_pos he_q spec c x s']
      split_ifs
      · dsimp only [matchedPhaseKet]
        rw [← Complex.ofReal_mul]
        congr 1
        have hsqrt_ne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
        field_simp [hsqrt_ne]
      · rfl
  · let ρ := perturbState n w hW_lt (card_halfFilled_pos n)
    have hρ_eq : ρ = perturbState n spec.weight hW_spec_lt (card_halfFilled_pos n) := by
      apply MState.ext; ext x y; simp [ρ, perturbState, hspec_w]
    have hper_g : ∀ g : PoolGate n,
        probEvent (ProbDistribution.uniform (α := Fin T → GaloisField 2 n)) (fun c =>
          ε < |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (matchedPhaseKet spec (polyMatchRec hn_pos he_q c)))) -
            poolDeriv n lamH g (embedHalfFilledState ρ)|) ≤
        16 * L ^ 2 * ((64 + 16 * (n : ℝ) ^ 2) / D) := by
      intro g
      let A_raw : HermitianMat (HalfFilled n) ℂ := sectorRestrictHerm n (poolGradOp n lamH g)
      let A : HermitianMat (HalfFilled n) ℂ := (2 * lamH)⁻¹ • A_raw
      have hA_norm : ‖A.mat‖ ≤ 1 := by
        have hraw := (poolGradOp_norm_le hn_pos lamH g).2
        rw [abs_of_pos hlam] at hraw
        change ‖((2 * lamH)⁻¹ : ℝ) • A_raw.mat‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
        have := mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * lamH))
        rwa [inv_mul_cancel₀ (by positivity : (2 * lamH : ℝ) ≠ 0)] at this
      have hvarA := matchedPhase_exp_val_var_le hn_pos he_q spec hT2 hW_spec38 A hA_norm
      have hexp_diff : ∀ c : Fin T → GaloisField 2 n,
          poolDeriv n lamH g (MState.pure (embedHalfFilledKet (matchedPhaseKet spec (polyMatchRec hn_pos he_q c)))) -
            poolDeriv n lamH g (embedHalfFilledState ρ) =
          (2 * lamH) * ((MState.pure (matchedPhaseKet spec (polyMatchRec hn_pos he_q c))).exp_val A -
            (perturbState n spec.weight hW_spec_lt (card_halfFilled_pos n)).exp_val A) := by
        intro c
        unfold poolDeriv; rw [exp_val_embedHalfFilledKet, exp_val_embedHalfFilledState, hρ_eq]
        have h1 : ∀ σ : MState (HalfFilled n), σ.exp_val A = (2 * lamH)⁻¹ * σ.exp_val A_raw := fun σ => by
          change ⟪σ.M, (2 * lamH)⁻¹ • A_raw⟫_ℝ = _; rw [real_inner_smul_right]; rfl
        rw [h1, h1, ← mul_sub, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * lamH : ℝ) ≠ 0), one_mul]
      have hvar : probExpect (ProbDistribution.uniform (α := Fin T → GaloisField 2 n)) (fun c =>
          (poolDeriv n lamH g (MState.pure (embedHalfFilledKet (matchedPhaseKet spec (polyMatchRec hn_pos he_q c)))) -
            poolDeriv n lamH g (embedHalfFilledState ρ)) ^ 2) ≤
          4 * lamH ^ 2 * ((32 + 8 * (n : ℝ) ^ 2) / D) := by
        simp_rw [hexp_diff, mul_pow, probExpect_smul]
        have hsc : (spec.active.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (hspec_card.trans hd_n)) 2
        calc 2 ^ 2 * lamH ^ 2 * _ ≤ 2 ^ 2 * lamH ^ 2 * ((32 + 8 * (spec.active.card : ℝ) ^ 2) / D) :=
              mul_le_mul_of_nonneg_left hvarA (by positivity)
          _ ≤ 2 ^ 2 * lamH ^ 2 * ((32 + 8 * (n : ℝ) ^ 2) / D) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith only [hsc]) hD_pos.le) (by positivity)
          _ = 4 * lamH ^ 2 * ((32 + 8 * (n : ℝ) ^ 2) / D) := by ring
      have hmarkov := markov_nonneg (ProbDistribution.uniform (α := Fin T → GaloisField 2 n))
        (f := fun c => (poolDeriv n lamH g (MState.pure (embedHalfFilledKet (matchedPhaseKet spec (polyMatchRec hn_pos he_q c)))) -
          poolDeriv n lamH g (embedHalfFilledState ρ)) ^ 2)
        (fun _ => sq_nonneg _) (sq_pos_of_pos hε)
      have hsub : probEvent (ProbDistribution.uniform (α := Fin T → GaloisField 2 n)) (fun c =>
            ε < |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (matchedPhaseKet spec (polyMatchRec hn_pos he_q c)))) -
              poolDeriv n lamH g (embedHalfFilledState ρ)|) ≤
          probEvent (ProbDistribution.uniform (α := Fin T → GaloisField 2 n)) (fun c =>
            ε ^ 2 ≤ (poolDeriv n lamH g (MState.pure (embedHalfFilledKet (matchedPhaseKet spec (polyMatchRec hn_pos he_q c)))) -
              poolDeriv n lamH g (embedHalfFilledState ρ)) ^ 2) := by
        refine probEvent_mono _ fun c hc => ?_
        have hsq := pow_le_pow_left₀ hε.le hc.le 2; rwa [sq_abs] at hsq
      calc probEvent _ _ ≤ _ := hsub.trans hmarkov
        _ ≤ (4 * lamH ^ 2 * ((32 + 8 * (n : ℝ) ^ 2) / D)) / ε ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg ε)
        _ = 4 * L ^ 2 * ((32 + 8 * (n : ℝ) ^ 2) / D) := by dsimp only [L]; rw [div_pow]; ring
        _ ≤ 16 * L ^ 2 * ((32 + 8 * (n : ℝ) ^ 2) / D) :=
            mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg L]) (by positivity)
        _ ≤ 16 * L ^ 2 * ((64 + 16 * (n : ℝ) ^ 2) / D) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith only [sq_nonneg (n : ℝ)]) hD_pos.le) (by positivity)
    calc probEvent (ProbDistribution.uniform (α := Fin T → GaloisField 2 n)) (fun c =>
            ∃ g : PoolGate n, ε < |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (matchedPhaseKet spec (polyMatchRec hn_pos he_q c)))) -
              poolDeriv n lamH g (embedHalfFilledState ρ)|)
        ≤ probEvent (ProbDistribution.uniform (α := Fin T → GaloisField 2 n)) (fun c =>
            ∃ g ∈ (Finset.univ : Finset (PoolGate n)),
              ε < |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (matchedPhaseKet spec (polyMatchRec hn_pos he_q c)))) -
                poolDeriv n lamH g (embedHalfFilledState ρ)|) :=
          probEvent_mono _ fun _ ⟨g, hg⟩ => ⟨g, Finset.mem_univ g, hg⟩
      _ ≤ ∑ g : PoolGate n, probEvent (ProbDistribution.uniform (α := Fin T → GaloisField 2 n)) (fun c =>
            ε < |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (matchedPhaseKet spec (polyMatchRec hn_pos he_q c)))) -
              poolDeriv n lamH g (embedHalfFilledState ρ)|) :=
          probEvent_biUnion_le _ Finset.univ _
      _ ≤ ∑ _g : PoolGate n, (16 * L ^ 2 * ((64 + 16 * (n : ℝ) ^ 2) / D)) :=
          Finset.sum_le_sum fun g _ => hper_g g
      _ = (Fintype.card (PoolGate n) : ℝ) * (16 * L ^ 2 * ((64 + 16 * (n : ℝ) ^ 2) / D)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) * (16 * L ^ 2 * ((64 + 16 * (n : ℝ) ^ 2) / D)) := by
          have hc : (Fintype.card (PoolGate n) : ℝ) ≤ (n : ℝ) ^ 4 + (n : ℝ) ^ 2 := by
            exact_mod_cast card_poolGate_le n
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 16 * ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) * L ^ 2 * ((64 + 16 * (n : ℝ) ^ 2) / D) := by ring
      _ ≤ δ / 64 := hcap4
  · intro B_any Out Q hle
    let ρ := perturbState n w hW_lt (card_halfFilled_pos n)
    have hρ_eq : ρ = perturbState n spec.weight hW_spec_lt (card_halfFilled_pos n) := by
      apply MState.ext; ext x y; simp [ρ, perturbState, hspec_w]
    have htr := sym_transfer_of_moment_traceNorm ρ
      (ProbDistribution.uniform (α := Fin T → GaloisField 2 n))
      (fun c => matchedPhaseKet spec (polyMatchRec hn_pos he_q c)) Q hle
    have htn := matchedPhase_moment_traceNorm (t := m₀) hn_pos he_q spec hTm hW_spec_lt
    dsimp only at htn
    rw [← hρ_eq] at htn
    have hρ_norm : ‖ρ.m‖ ≤ 2 / D :=
      (perturbState_opNorm_le n w hW_lt (card_halfFilled_pos n)).trans
        (div_le_div_of_nonneg_right (by linarith only [hadm.2.2]) hD_pos.le)
    have hm2_le : (m₀ : ℝ) ^ 2 ≤ M_cap ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m₀) hm₀_le 2
    have hZ_le : symPartition m₀ ρ - 1 ≤ 2 * (m₀ : ℝ) ^ 2 / D := by
      have h1 : symPartition m₀ ρ ≤ Real.exp ((m₀ : ℝ) ^ 2 / D) := by
        have hcyc := (sym_cycle_count_bound m₀ ρ).2.1.trans (sym_cycle_count_bound m₀ ρ).2.2
        exact hcyc.trans (Real.exp_le_exp.mpr (by
          have h2 : (m₀ : ℝ) ^ 2 * ‖ρ.m‖ / 2 ≤ (m₀ : ℝ) ^ 2 * (2 / D) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_norm (sq_nonneg _)) (by norm_num)
          linarith only [h2, show (m₀ : ℝ) ^ 2 * (2 / D) / 2 = (m₀ : ℝ) ^ 2 / D by ring]))
      have hsmall : (m₀ : ℝ) ^ 2 / D ≤ 1 / 2 := by
        have h1 : (m₀ : ℝ) ^ 2 / D ≤ M_cap ^ 2 / D := div_le_div_of_nonneg_right hm2_le hD_pos.le
        have h2 : M_cap ^ 2 / D ≤ M_cap ^ 2 * (5 + (n : ℝ) ^ 2) / D :=
          div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg M_cap, sq_nonneg (n : ℝ)]) hD_pos.le
        linarith only [h1, h2, hcap3, hδ1]
      have hpos : 0 < 1 - (m₀ : ℝ) ^ 2 / D := by linarith only [hsmall]
      have hneg := Real.add_one_le_exp (-((m₀ : ℝ) ^ 2 / D))
      rw [Real.exp_neg] at hneg
      have hinv : Real.exp ((m₀ : ℝ) ^ 2 / D) ≤ (1 - (m₀ : ℝ) ^ 2 / D)⁻¹ := by
        simpa [inv_inv] using (inv_le_inv₀ (inv_pos.mpr (Real.exp_pos _)) hpos).mpr (by linarith only [hneg])
      have halg : (1 - (m₀ : ℝ) ^ 2 / D)⁻¹ ≤ 1 + 2 * ((m₀ : ℝ) ^ 2 / D) := by
        rw [inv_le_iff_one_le_mul₀' hpos]
        nlinarith only [sq_nonneg ((m₀ : ℝ) ^ 2 / D), show (0 : ℝ) ≤ (m₀ : ℝ) ^ 2 / D by positivity, hsmall]
      linarith only [h1.trans (hinv.trans halg), show 2 * ((m₀ : ℝ) ^ 2 / D) = 2 * (m₀ : ℝ) ^ 2 / D by ring]
    have hsc_le : (spec.active.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (hspec_card.trans hd_n)) 2
    have hmm1 : (m₀ : ℝ) * ((m₀ : ℝ) - 1) ≤ (m₀ : ℝ) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) m₀]
    have hbound : (1 / 2 : ℝ) * (((m₀ : ℝ) * ((m₀ : ℝ) - 1) * (1 + (spec.active.card : ℝ) ^ 2) / D +
          (symPartition m₀ ρ - 1)) + (symPartition m₀ ρ - 1)) ≤ δ / 64 := by
      have h1 : (m₀ : ℝ) * ((m₀ : ℝ) - 1) * (1 + (spec.active.card : ℝ) ^ 2) / D ≤
          (m₀ : ℝ) ^ 2 * (1 + (n : ℝ) ^ 2) / D := by
        apply div_le_div_of_nonneg_right _ hD_pos.le
        calc (m₀ : ℝ) * ((m₀ : ℝ) - 1) * (1 + (spec.active.card : ℝ) ^ 2)
            ≤ (m₀ : ℝ) ^ 2 * (1 + (spec.active.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hmm1 (by positivity)
          _ ≤ (m₀ : ℝ) ^ 2 * (1 + (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (by linarith only [hsc_le]) (sq_nonneg _)
      calc _ ≤ (1 / 2 : ℝ) * ((m₀ : ℝ) ^ 2 * (1 + (n : ℝ) ^ 2) / D + 4 * (m₀ : ℝ) ^ 2 / D) := by
              linarith only [h1, hZ_le, show 4 * (m₀ : ℝ) ^ 2 / D = 2 * (2 * (m₀ : ℝ) ^ 2 / D) by ring]
        _ = (1 / 2 : ℝ) * ((m₀ : ℝ) ^ 2 * (5 + (n : ℝ) ^ 2) / D) := by ring
        _ ≤ (m₀ : ℝ) ^ 2 * (5 + (n : ℝ) ^ 2) / D := by
            have : 0 ≤ (m₀ : ℝ) ^ 2 * (5 + (n : ℝ) ^ 2) / D := by positivity
            linarith only [this]
        _ ≤ M_cap ^ 2 * (5 + (n : ℝ) ^ 2) / D :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm2_le (by positivity)) hD_pos.le
        _ ≤ δ / 64 := hcap3
    linarith only [htr, htn, hbound]

/-- **Table 3 / Proposition K.2 Measurable Short-Preparation Lower Bounds (`SHORT`,
    `sec_applications.tex:178–184`, `app_pool_lower.tex:6–21`):**
    Combines unrestricted `MeasurableAdaptiveProtocol`s (arbitrary continuous/atomless per-round
    readouts and random stopping times) with the strictly weaker promise that success and copy
    bounds hold **ONLY** on the macro-free elementary short-preparation family
    `ElemFam := ElemShortCircuitUniformHF n (C_circ * n ^ K_circ)` (uniform half-filled real pure
    states prepared directly from `|0^{n + a_tot}⟩` by polynomial-size `{H, X, Z, CNOT, Toffoli, Ry}`
    circuits with clean ancillas)!
    Proves ALL SIX Table 3 & `eq:block-converse` lower bounds:
    1. Full-list magnitude estimation (`IsPoolListMagProtocolMeasurable ... ElemFam`): unrestricted,
       `B = 1`, and general `B`-dependent converse.
    2. Promised-`4 ε`-gap gate selection (`IsPoolGapSelectProtocolMeasurable ... ElemFam`):
       unrestricted, `B = 1` (`n^2 L^2 log(1/δ)`), and general `B`-dependent converse. -/
theorem prop_pool_batches_short_elem_measurable (C_poly : ℝ) (hC : 0 ≤ C_poly) :
    ∃ (n₀ C_circ K_circ : ℕ) (c_pool : ℝ), 0 < c_pool ∧
      ∀ {n B : ℕ}, n₀ ≤ n → Even n → 1 ≤ B →
        ∀ {lamH ε δ N : ℝ},
          0 < lamH → 0 < ε → 192 ≤ lamH / ε → 0 < δ → δ ≤ 1 / 3 →
          lamH / ε ≤ (n : ℝ) ^ C_poly → δ⁻¹ ≤ (n : ℝ) ^ C_poly → 0 ≤ N →
          let L := lamH / ε
          let s := min (n : ℝ) L
          let ElemFam := ElemShortCircuitUniformHF n (C_circ * n ^ K_circ)
          (∀ P : MeasurableAdaptiveProtocol (QubitVec n) (PoolGate n → ℝ) B,
            IsPoolListMagProtocolMeasurable n B lamH ε δ N ElemFam P →
            c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
            (B = 1 → c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (s / δ) ≤ N) ∧
            c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ)) ≤ N) ∧
          (∀ [MeasurableSpace (PoolGate n)] [MeasurableSingletonClass (PoolGate n)]
              (P : MeasurableAdaptiveProtocol (QubitVec n) (PoolGate n) B),
            IsPoolGapSelectProtocolMeasurable n B lamH ε δ N ElemFam P →
            c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
            (B = 1 → c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ) ≤ N) ∧
            c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ)) ≤ N) := by
  classical
  obtain ⟨n₀, hn₀64, hn₀⟩ := exists_n0_pool_poly C_poly hC
  set K : ℕ := Nat.ceil C_poly
  have hCK : C_poly ≤ (K : ℝ) := Nat.le_ceil C_poly
  refine ⟨n₀, 375 * 100000 + 18, 3 * K + 8, (1 : ℝ) / (3 * (10 : ℝ) ^ 22), by positivity, ?_⟩
  intro n B hn heven hB1 lamH ε δ N hlam hε hL hδ0 hδ1 hL_poly hδ_poly hN_nn
  set L := lamH / ε
  have hn64 : 64 ≤ n := le_trans hn₀64 hn
  rcases hn₀ n hn L δ hL hδ0 hδ1 hL_poly hδ_poly with ⟨hcap1, _, hcap3, hcap4, hcap5, hcap6⟩
  set e_q : ℕ := Nat.log 2 (Nat.floor (Real.sqrt (L / 48)))
  set q : ℕ := 2 ^ e_q
  set u : ℝ := 1 / (2 * ((2 : ℝ) ^ e_q) ^ 2)
  set d : ℕ := min n q
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (L / 48) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hfl2 : 2 ≤ Nat.floor (Real.sqrt (L / 48)) := Nat.le_floor hsqrt2
  have hq_le_fl : q ≤ Nat.floor (Real.sqrt (L / 48)) := Nat.pow_log_le_self 2 (by omega)
  have hfl_lt_2q : Nat.floor (Real.sqrt (L / 48)) < 2 * q := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.floor (Real.sqrt (L / 48)))
    simpa [q, e_q, pow_succ, mul_comm] using h
  have hq_ge2 : 2 ≤ q := by
    have he1 : 1 ≤ e_q := by
      have h := Nat.log_mono_right (b := 2) hfl2
      have hlog2 : Nat.log 2 2 = 1 := by decide
      rw [hlog2] at h; exact h
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e_q := Nat.pow_le_pow_right (by norm_num) he1
  have hq_le_sqrt : ((2 : ℝ) ^ e_q) ≤ Real.sqrt (L / 48) := by
    calc ((2 : ℝ) ^ e_q) = (q : ℝ) := by norm_cast
      _ ≤ (Nat.floor (Real.sqrt (L / 48)) : ℝ) := by exact_mod_cast hq_le_fl
      _ ≤ Real.sqrt (L / 48) := Nat.floor_le (Real.sqrt_nonneg _)
  have hsqrt_lt_2q : Real.sqrt (L / 48) < 2 * ((2 : ℝ) ^ e_q) := by
    have h1 : Real.sqrt (L / 48) < (Nat.floor (Real.sqrt (L / 48)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (Nat.floor (Real.sqrt (L / 48)) : ℝ) + 1 ≤ 2 * (q : ℝ) := by exact_mod_cast hfl_lt_2q
    have h3 : (q : ℝ) = (2 : ℝ) ^ e_q := by norm_cast
    linarith
  have hu_lo : 24 / L ≤ u := by
    have hq2 : ((2 : ℝ) ^ e_q) ^ 2 ≤ L / 48 := by
      calc ((2 : ℝ) ^ e_q) ^ 2 ≤ (Real.sqrt (L / 48)) ^ 2 := pow_le_pow_left₀ (by positivity) hq_le_sqrt 2
        _ = L / 48 := Real.sq_sqrt (by linarith)
    dsimp only [u]; rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
  have hu_hi : u ≤ 96 / L := by
    have hq2 : L / 48 < 4 * ((2 : ℝ) ^ e_q) ^ 2 := by
      have h1 : (Real.sqrt (L / 48)) ^ 2 < (2 * ((2 : ℝ) ^ e_q)) ^ 2 :=
        pow_lt_pow_left₀ hsqrt_lt_2q (Real.sqrt_nonneg _) (by norm_num)
      rw [Real.sq_sqrt (by linarith)] at h1
      linarith [show (2 * ((2 : ℝ) ^ e_q)) ^ 2 = 4 * ((2 : ℝ) ^ e_q) ^ 2 by ring]
    dsimp only [u]; rw [div_le_div_iff₀ (by positivity) (by linarith)]; linarith
  have hu8 : u ≤ 1 / 8 := by
    have hq2R : (2 : ℝ) ≤ (2 : ℝ) ^ e_q := by exact_mod_cast hq_ge2
    dsimp only [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hd2 : 2 ≤ d := le_min (by omega) hq_ge2
  have hd_n : d ≤ n := min_le_left _ _
  have hd_q : d ≤ q := min_le_right _ _
  have hdu : (d : ℝ) * u ≤ 1 / 4 := by
    have hdR : (d : ℝ) ≤ (2 : ℝ) ^ e_q := by exact_mod_cast hd_q
    have hq2R : (2 : ℝ) ≤ (2 : ℝ) ^ e_q := by exact_mod_cast hq_ge2
    dsimp only [u]
    calc (d : ℝ) * (1 / (2 * ((2 : ℝ) ^ e_q) ^ 2))
        ≤ ((2 : ℝ) ^ e_q) * (1 / (2 * ((2 : ℝ) ^ e_q) ^ 2)) := mul_le_mul_of_nonneg_right hdR (by positivity)
      _ = 1 / (2 * (2 : ℝ) ^ e_q) := by field_simp [show ((2 : ℝ) ^ e_q) ≠ 0 by positivity]
      _ ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hd_cond : d = n ∨ L / 192 ≤ (d : ℝ) ^ 2 := by
    by_cases h : n ≤ q
    · left; exact min_eq_left h
    · right
      have hdeq : d = q := min_eq_right (le_of_not_ge h)
      rw [hdeq]
      have hqR : (q : ℝ) = (2 : ℝ) ^ e_q := by norm_cast
      rw [hqR]
      have h1 : (Real.sqrt (L / 48)) ^ 2 < (2 * ((2 : ℝ) ^ e_q)) ^ 2 :=
        pow_lt_pow_left₀ hsqrt_lt_2q (Real.sqrt_nonneg _) (by norm_num)
      rw [Real.sq_sqrt (by linarith)] at h1
      linarith [show (2 * ((2 : ℝ) ^ e_q)) ^ 2 = 4 * ((2 : ℝ) ^ e_q) ^ 2 by ring]
  set M_cap : ℝ := 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2
  set m₀_max : ℕ := Nat.floor M_cap
  have hm₀_max_le : (m₀_max : ℝ) ≤ M_cap := by
    refine Nat.floor_le ?_
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) / δ) := Real.log_nonneg (by
      rw [one_le_div hδ0]
      have hn64R : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
      linarith only [hn64R, hδ1])
    positivity
  have htrans_short : PoolEnsembleTransfer n d m₀_max lamH ε δ u
      (ShortCircuitUniformHF n (100000 * n ^ (3 * K + 8))) :=
    short_prep_transfer_local hn64 hCK hd_n hd_q hcap6 hlam hε hL hδ0 hδ1 hL_poly hδ_poly
      hm₀_max_le hcap3 hcap4
  have hShort_sub_Elem : ShortCircuitUniformHF n (100000 * n ^ (3 * K + 8)) ⊆
      ElemShortCircuitUniformHF n ((375 * 100000 + 18) * n ^ (3 * K + 8)) := by
    intro ψ hψ
    rcases shortCircuitUniformHF_subset_elem (by omega : 1 ≤ n) hψ with
      ⟨hreal, hunif, a_tot, prep, ha, hlen, hev⟩
    have hn_le_pow : n ≤ n ^ (3 * K + 8) := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ (3 * K + 8) := Nat.pow_le_pow_right (by omega) (by omega)
    have hbud : 375 * (100000 * n ^ (3 * K + 8)) + 5 * n + 13 ≤
        (375 * 100000 + 18) * n ^ (3 * K + 8) := by nlinarith
    exact ⟨hreal, hunif, a_tot, prep, ha.trans hbud, hlen.trans hbud, hev⟩
  -- Factor `htrans_short` through an explicit FINITE subset `FinElemFam ⊆ ElemFam`:
  obtain ⟨FinIdx, instFinIdx, ketAt, hket_short, htrans_fin⟩ := pool_finFam_transfer htrans_short
  let : Fintype FinIdx := instFinIdx
  let FinElemFam : Set (Ket (HalfFilled n)) := Set.range ketAt
  have hFin_sub : FinElemFam ⊆ ElemShortCircuitUniformHF n ((375 * 100000 + 18) * n ^ (3 * K + 8)) := by
    rintro ψ ⟨p, rfl⟩; exact hShort_sub_Elem (hket_short p)
  have hpool_base := fun {N' : ℝ} (hN'_nn : 0 ≤ N') =>
    pool_batches_of_transfer heven hn64 hB1 (L := L) rfl hL hlam hε hδ0 hδ1
      hu_lo hu_hi hu8 hd2 hd_n hdu hd_cond hN'_nn ⟨hcap1, hcap5⟩ htrans_fin
  constructor
  · -- Part (1): Full-list magnitude estimation promised ONLY on `ElemFam`:
    intro P hP
    have h3 : ∀ η : ℝ, 0 < η →
        ((1 : ℝ) / (10 : ℝ) ^ 22) * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ 3 * (N + η) ∧
        (B = 1 → ((1 : ℝ) / (10 : ℝ) ^ 22) * (n : ℝ) ^ 2 * L ^ 2 * Real.log (min (n : ℝ) L / δ) ≤ 3 * (N + η)) ∧
        ((1 : ℝ) / (10 : ℝ) ^ 22) * (L ^ 2 * Real.log ((n : ℝ) / δ) +
          min (n : ℝ) L ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ)) ≤ 3 * (N + η) := by
      intro η hη
      obtain ⟨P_fin, hacc, hcop⟩ := lift_finite_pi_lb_local P
        (fun p : FinIdx => MState.pure (embedHalfFilledKet (ketAt p)))
        (fun p g => |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (ketAt p)))|)
        hδ0 (by linarith only [hδ1])
        (fun p => (hP (ketAt p) (hFin_sub ⟨p, rfl⟩)).1)
        (fun p => (hP (ketAt p) (hFin_sub ⟨p, rfl⟩)).2.1)
        (fun p => (hP (ketAt p) (hFin_sub ⟨p, rfl⟩)).2.2.2) hη
      have hP_fin : IsPoolListMagProtocol n B lamH ε δ (3 * (N + η)) FinElemFam P_fin := by
        rintro ψ ⟨p, rfl⟩
        have hN_le := (hP (ketAt p) (hFin_sub ⟨p, rfl⟩)).2.2.1
        refine ⟨(hcop p).trans (by linarith only [hN_le]), ?_⟩
        convert hacc p
      exact (hpool_base (by linarith only [hN_nn, hη])).1 P_fin hP_fin
    refine ⟨?_, ?_, ?_⟩
    · apply le_of_forall_pos_le_add; intro η hη; have h := (h3 η hη).1; linarith only [h]
    · intro hB1'; apply le_of_forall_pos_le_add; intro η hη; have h := (h3 η hη).2.1 hB1'; linarith only [h]
    · apply le_of_forall_pos_le_add; intro η hη; have h := (h3 η hη).2.2; linarith only [h]
  · -- Part (2): Promised-`4 ε`-gap selection promised ONLY on `ElemFam`:
    intro _ _ P hP
    let GapIdx := {p : FinIdx // HasPoolGap n lamH ε (MState.pure (embedHalfFilledKet (ketAt p)))}
    let gStar : GapIdx → PoolGate n := fun p => p.2.choose
    have huniq : ∀ (p : GapIdx) (out : PoolGate n),
        (∀ g : PoolGate n, |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (ketAt p.1)))| - ε ≤
          |poolDeriv n lamH out (MState.pure (embedHalfFilledKet (ketAt p.1)))|) →
        out = gStar p := by
      intro p out hopt
      by_contra hne
      have hgap := p.2.choose_spec out hne
      have hle := hopt (gStar p)
      linarith only [hgap, hle, hε]
    have h3 : ∀ η : ℝ, 0 < η →
        ((1 : ℝ) / (10 : ℝ) ^ 22) * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ 3 * (N + η) ∧
        (B = 1 → ((1 : ℝ) / (10 : ℝ) ^ 22) * (n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ) ≤ 3 * (N + η)) ∧
        ((1 : ℝ) / (10 : ℝ) ^ 22) * (L ^ 2 * Real.log ((n : ℝ) / δ) +
          min (n : ℝ) L ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (min (n : ℝ) L * δ)) / (B : ℝ)) ≤ 3 * (N + η) := by
      intro η hη
      obtain ⟨P_fin, hacc, hcop⟩ := lift_finite_unique_lb P
        (fun p : GapIdx => MState.pure (embedHalfFilledKet (ketAt p.1)))
        gStar hδ0 (by linarith only [hδ1])
        (fun p => (hP (ketAt p.1) (hFin_sub ⟨p.1, rfl⟩) p.2).1)
        (fun p => (hP (ketAt p.1) (hFin_sub ⟨p.1, rfl⟩) p.2).2.1)
        (fun p => (hP (ketAt p.1) (hFin_sub ⟨p.1, rfl⟩) p.2).2.2.2.trans (by
          unfold MeasurableAdaptiveProtocol.eventProb
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω ⟨h1, h2⟩ => ⟨h1, huniq p _ h2⟩))) hη
      have hP_fin : IsPoolGapSelectProtocol n B lamH ε δ (3 * (N + η)) FinElemFam P_fin := by
        intro ψ hψ
        rcases hψ with ⟨p, rfl⟩
        dsimp only
        intro hgap
        let pg : GapIdx := ⟨p, hgap⟩
        have hN_le := (hP (ketAt p) (hFin_sub ⟨p, rfl⟩) hgap).2.2.1
        refine ⟨(hcop pg).trans (by linarith only [hN_le]), ?_⟩
        refine (hacc pg).trans (by
          have hm := @probEvent_mono _ _ (P_fin.transcriptLaw (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet (ketAt p)))))
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ = gStar pg)
            (fun τ => ∀ g : PoolGate n,
              |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (ketAt p)))| - ε ≤
                |poolDeriv n lamH (AdaptiveBatchProtocol.transcriptOut τ) (MState.pure (embedHalfFilledKet (ketAt p)))|)
            (Classical.decPred _) (Classical.decPred _)
            (fun τ hτ g => by
              rw [hτ]
              by_cases hge : g = gStar pg
              · rw [hge]; linarith only [hε]
              · have := pg.2.choose_spec g hge; linarith only [this, hε])
          convert hm)
      exact (hpool_base (by linarith only [hN_nn, hη])).2 P_fin hP_fin
    refine ⟨?_, ?_, ?_⟩
    · apply le_of_forall_pos_le_add; intro η hη; have h := (h3 η hη).1; linarith only [h]
    · intro hB1'; apply le_of_forall_pos_le_add; intro η hη; have h := (h3 η hη).2.1 hB1'; linarith only [h]
    · apply le_of_forall_pos_le_add; intro η hη; have h := (h3 η hη).2.2; linarith only [h]

/-- **Concrete `SHORT` Check:** Confirms the strictly weaker elementary-family promise
    (`ElemShortCircuitUniformHF ⊆ RealHF`, uniform half-filled probabilities, literal `4 ε` gap). -/
theorem regression_short_elem_promise_spec (n G : ℕ) (lamH ε : ℝ) (ρ : MState (QubitVec n)) :
    (∀ ψ ∈ ElemShortCircuitUniformHF n G,
      IsRealKet ψ ∧ ∀ x : HalfFilled n, ‖ψ.vec x‖ ^ 2 = (Fintype.card (HalfFilled n) : ℝ)⁻¹) ∧
    (HasPoolGap n lamH ε ρ ↔
      ∃ g_star : PoolGate n, ∀ g : PoolGate n, g ≠ g_star →
        |poolDeriv n lamH g ρ| + 4 * ε ≤ |poolDeriv n lamH g_star ρ|) :=
  ⟨fun _ hψ => ⟨hψ.1, hψ.2.1⟩, Iff.rfl⟩

end ShortElementaryMeasurable

/-! ## Section 3: `QUBIT` & `D8` — Exact-`ε` (`4 ≤ L`) & Complete-Group Measurable Lower Bounds -/

section QubitPoolMeasurableClosures

/-- **Measurability of `qubitListDecode` (`D8`):**
    `qubitListDecode hn ε` depends on `est : PauliString n → ℝ` solely through the FINITE Boolean
    threshold pattern `jl ↦ decide ((3/2) * ε < |est (hardAltQ hn jl.1 jl.2)|)` on the finite type
    `Fin (hardR n) × Fin (hardR n) → Bool`, hence is Borel-to-discrete measurable! -/
lemma measurable_qubitListDecode {n : ℕ} (hn : 20 ≤ n) (ε : ℝ)
    [MeasurableSpace (PauliString n)] [DiscreteMeasurableSpace (PauliString n)] :
    Measurable (qubitListDecode hn ε) := by
  classical
  let Pat := (Fin (hardR n) × Fin (hardR n)) → Bool
  let patOf : (PauliString n → ℝ) → Pat := fun est jl =>
    decide ((3 / 2 : ℝ) * ε < |est (hardAltQ hn jl.1 jl.2)|)
  have hpat_meas : Measurable patOf := by
    refine measurable_pi_iff.mpr fun jl => ?_
    have hset : MeasurableSet {est : PauliString n → ℝ | (3 / 2 : ℝ) * ε < |est (hardAltQ hn jl.1 jl.2)|} :=
      (continuous_abs.measurable.comp (measurable_pi_apply (hardAltQ hn jl.1 jl.2))) measurableSet_Ioi
    have hrew : (fun est : PauliString n → ℝ => decide ((3 / 2 : ℝ) * ε < |est (hardAltQ hn jl.1 jl.2)|)) =
        fun est => if (3 / 2 : ℝ) * ε < |est (hardAltQ hn jl.1 jl.2)| then true else false := by
      funext est; by_cases h : (3 / 2 : ℝ) * ε < |est (hardAltQ hn jl.1 jl.2)| <;> simp [h]
    rw [hrew]
    exact Measurable.ite hset measurable_const measurable_const
  have hpat_eq : ∀ est₁ est₂ : PauliString n → ℝ, patOf est₁ = patOf est₂ →
      qubitListDecode hn ε est₁ = qubitListDecode hn ε est₂ := by
    intro est₁ est₂ hpeq
    have hpred : (fun jl : Fin (hardR n) × Fin (hardR n) => (3 / 2 : ℝ) * ε < |est₁ (hardAltQ hn jl.1 jl.2)|) =
        (fun jl : Fin (hardR n) × Fin (hardR n) => (3 / 2 : ℝ) * ε < |est₂ (hardAltQ hn jl.1 jl.2)|) := by
      funext jl
      have hdec := congrFun hpeq jl
      dsimp only [patOf] at hdec
      exact propext ⟨fun h => of_decide_eq_true (hdec ▸ decide_eq_true h),
        fun h => of_decide_eq_true (hdec.symm ▸ decide_eq_true h)⟩
    unfold qubitListDecode
    have hcong : ∀ (p q : Fin (hardR n) × Fin (hardR n) → Prop)
        (d₁ : Decidable (∃ jl, p jl)) (d₂ : Decidable (∃ jl, q jl)) (_ : p = q),
        (@dite _ (∃ jl, p jl) d₁ (fun h => hardAltQ hn (Classical.choose h).1 (Classical.choose h).2) (fun _ => hardRefQ hn)) =
        (@dite _ (∃ jl, q jl) d₂ (fun h => hardAltQ hn (Classical.choose h).1 (Classical.choose h).2) (fun _ => hardRefQ hn)) := by
      rintro p _ d₁ d₂ rfl
      cases Subsingleton.elim d₁ d₂; rfl
    exact hcong _ _ _ _ hpred
  let decodePat : Pat → PauliString n := fun p =>
    if h : ∃ est : PauliString n → ℝ, patOf est = p then
      qubitListDecode hn ε (Classical.choose h)
    else
      hardRefQ hn
  have hfactor : qubitListDecode hn ε = decodePat ∘ patOf := by
    funext est
    simp only [decodePat, Function.comp_apply]
    have hex : ∃ e : PauliString n → ℝ, patOf e = patOf est := ⟨est, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact (hpat_eq _ _ (Classical.choose_spec hex)).symm
  rw [hfactor]
  exact Measurable.of_discrete.comp hpat_meas

/-- Explicit-witness finite hard-family unrestricted lower bound returning `jl : Fin r × Fin r`
    directly at `hardAltState hn hα0 hα jl.1 jl.2` (works for all `4 ≤ L`). -/
private lemma qubit_hard_family_unrestricted_lb_jl {n : ℕ} (hn : 20 ≤ n) {lamH ε δ : ℝ}
    (hlamH : 0 < lamH) (hε : 0 < ε) (hL : 4 ≤ lamH / ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) (B : ℕ) :
    let L := lamH / ε
    have hα0 : 0 ≤ 3 / (2 * L) := by have : 0 < L := div_pos hlamH hε; positivity
    have hα : 2 * (3 / (2 * L)) ≤ 3 / 4 := by
      have hLpos : 0 < L := div_pos hlamH hε
      rw [show 2 * (3 / (2 * L)) = 3 / L by field_simp [hLpos.ne'], div_le_iff₀ hLpos]; linarith
    ∀ (P : AdaptiveBatchProtocol (QubitVec n) (PauliString n) B),
      (1 - δ ≤ @probEvent _ _ (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply (hardRefState hn hα0 hα)))
        (fun t => AdaptiveBatchProtocol.transcriptOut t = hardRefQ hn) (Classical.decPred _)) →
      (∀ j l : Fin (hardR n),
        1 - δ ≤ @probEvent _ _ (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply (hardAltState hn hα0 hα j l)))
          (fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn j l) (Classical.decPred _)) →
      ∃ jl : Fin (hardR n) × Fin (hardR n),
        (1 / 200 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) ≤
          P.expectedCopies (hardAltState hn hα0 hα jl.1 jl.2) := by
  classical
  intro L hα0 hα P href_hit halt_hit
  have hLpos : 0 < L := div_pos hlamH hε
  let α : ℝ := 3 / (2 * L)
  let ρRef := hardRefState hn hα0 hα
  let ρAlt (j l : Fin (hardR n)) := hardAltState hn hα0 hα j l
  have hr2 : 2 ≤ hardR n := hardR_ge_two hn
  have hr_pos : (0 : ℝ) < (hardR n : ℝ) := by exact_mod_cast (by omega : 0 < hardR n)
  let lawRef := P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρRef)
  have href_hit' : 1 - δ ≤ probEvent lawRef (fun t => AdaptiveBatchProtocol.transcriptOut t = hardRefQ hn) := by
    convert href_hit
  have hsum_alt : ∑ jl : Fin (hardR n) × Fin (hardR n),
      probEvent lawRef (fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2) ≤ δ := by
    have hsum_eq : ∑ jl : Fin (hardR n) × Fin (hardR n),
        probEvent lawRef (fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2) =
        probEvent lawRef (fun t => ∃ jl : Fin (hardR n) × Fin (hardR n),
          AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2) := by
      rw [probEvent_eq_expect]; simp_rw [probEvent_eq_expect]; unfold probExpect
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum]; congr 1
      by_cases hex : ∃ jl : Fin (hardR n) × Fin (hardR n),
          AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2
      · rcases hex with ⟨jl₀, hjl₀⟩
        simp only [show ∃ jl : Fin (hardR n) × Fin (hardR n),
          AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2 from ⟨jl₀, hjl₀⟩, ↓reduceIte]
        rw [Finset.sum_eq_single jl₀]
        · simp [hjl₀]
        · intro jl _ hne
          have hne' : AdaptiveBatchProtocol.transcriptOut t ≠ hardAltQ hn jl.1 jl.2 := fun h =>
            hne (Prod.ext (hardAltQ_injective hn (h.symm.trans hjl₀)).1
              (hardAltQ_injective hn (h.symm.trans hjl₀)).2)
          simp [hne']
        · simp
      · simp only [hex, ↓reduceIte]
        exact Finset.sum_eq_zero fun jl _ => by
          simp [show AdaptiveBatchProtocol.transcriptOut t ≠ hardAltQ hn jl.1 jl.2 from fun h => hex ⟨jl, h⟩]
    rw [hsum_eq]
    have hsub : probEvent lawRef (fun t => ∃ jl : Fin (hardR n) × Fin (hardR n),
          AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2) ≤
        probEvent lawRef (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t = hardRefQ hn)) :=
      probEvent_mono _ fun t ⟨jl, hjl⟩ => by rw [hjl]; exact (hardRefQ_ne_hardAltQ hn jl.1 jl.2).symm
    rw [probEvent_compl] at hsub; linarith only [hsub, href_hit']
  have hex_jl : ∃ jl : Fin (hardR n) × Fin (hardR n),
      probEvent lawRef (fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2) ≤
        δ / (hardR n : ℝ) ^ 2 := by
    by_contra hall; push Not at hall
    have hgt : (Finset.univ : Finset (Fin (hardR n) × Fin (hardR n))).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hgt fun jl _ => hall jl
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, ← sq, mul_div_cancel₀ _ (pow_ne_zero 2 hr_pos.ne')] at hlt
    linarith only [hlt, hsum_alt]
  rcases hex_jl with ⟨⟨j, l⟩, hb_le⟩
  refine ⟨⟨j, l⟩, ?_⟩
  let lawAlt := P.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρAlt j l))
  have hac_step : ∀ (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → QubitVec n)),
      AbsCont (Λ.measure (AdaptiveBatchProtocol.iidSupply (ρAlt j l) k hk))
              (Λ.measure (AdaptiveBatchProtocol.iidSupply ρRef k hk)) := by
    intro k _ m Λ
    change AbsCont (Λ.measure ((hardAltState hn hα0 hα j l) ⊗ᴹ^ k))
      (Λ.measure ((hardRefState hn hα0 hα) ⊗ᴹ^ k))
    unfold hardAltState hardRefState
    rw [povm_measure_diagBasisState_pow, povm_measure_diagBasisState_pow]
    refine probMix_absCont (fun x hx0 => ?_) _
    rw [probProdPi_apply] at hx0
    rcases Finset.prod_eq_zero_iff.mp hx0 with ⟨c, _, hc0⟩
    exact False.elim ((hardRefDist_pos hn hα0 hα (x c)).ne' hc0)
  have hkl_step : ∀ (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → QubitVec n)),
      klDiv (Λ.measure (AdaptiveBatchProtocol.iidSupply (ρAlt j l) k hk))
            (Λ.measure (AdaptiveBatchProtocol.iidSupply ρRef k hk)) ≤ (4 * α ^ 2) * (k : ℝ) := by
    intro k _ m Λ
    change klDiv (Λ.measure ((hardAltState hn hα0 hα j l) ⊗ᴹ^ k))
      (Λ.measure ((hardRefState hn hα0 hα) ⊗ᴹ^ k)) ≤ _
    unfold hardAltState hardRefState
    rw [povm_measure_diagBasisState_pow, povm_measure_diagBasisState_pow]
    have hac1 : AbsCont (hardAltDist hn hα0 hα j l) (hardRefDist hn hα0 hα) :=
      fun x h0 => False.elim ((hardRefDist_pos hn hα0 hα x).ne' h0)
    have hac_k : AbsCont (probProdPi (fun _ : Fin k => hardAltDist hn hα0 hα j l))
        (probProdPi (fun _ : Fin k => hardRefDist hn hα0 hα)) := by
      intro x hx0; rw [probProdPi_apply] at hx0
      rcases Finset.prod_eq_zero_iff.mp hx0 with ⟨c, _, hc0⟩
      exact False.elim ((hardRefDist_pos hn hα0 hα (x c)).ne' hc0)
    calc klDiv _ _ ≤ klDiv (probProdPi (fun _ : Fin k => hardAltDist hn hα0 hα j l))
          (probProdPi (fun _ : Fin k => hardRefDist hn hα0 hα)) := klDiv_probMix_le hac_k _
      _ = (k : ℝ) * klDiv (hardAltDist hn hα0 hα j l) (hardRefDist hn hα0 hα) := klDiv_probProdPi_const hac1 k
      _ ≤ (k : ℝ) * (4 * α ^ 2) := mul_le_mul_of_nonneg_left (klDiv_hardAlt_hardRef_le hn hα0 hα j l) (Nat.cast_nonneg k)
      _ = (4 * α ^ 2) * (k : ℝ) := mul_comm _ _
  have hchain := AdaptiveBatchProtocol.adaptive_kl_chain_rule P
    (AdaptiveBatchProtocol.iidSupply (ρAlt j l)) (AdaptiveBatchProtocol.iidSupply ρRef)
    (4 * α ^ 2) hac_step hkl_step
  have hac_full := AdaptiveBatchProtocol.transcriptLaw_absCont P
    (AdaptiveBatchProtocol.iidSupply (ρAlt j l)) (AdaptiveBatchProtocol.iidSupply ρRef) hac_step
  let E : AdaptiveBatchProtocol.Transcript P → Prop := fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn j l
  have hdpi := binary_dpi_kl hac_full E
  set a := probEvent lawAlt E
  set b := probEvent lawRef E
  have ha_ge : (2 / 3 : ℝ) ≤ a := by
    have h1 : 1 - δ ≤ a := by convert halt_hit j l
    linarith only [h1, hδ1]
  have ha_le1 : a ≤ 1 := probEvent_le_one _ _
  have hb_pos : 0 < b := by
    apply lt_of_le_of_ne (probEvent_nonneg _ _)
    intro h0
    have hq0 : ∀ t ∈ Finset.univ.filter E, (lawRef t : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => prob_nonneg _ _).mp h0.symm
    have ha0 : a = 0 := Finset.sum_eq_zero fun t ht => hac_full t (hq0 t ht)
    linarith only [ha0, ha_ge]
  have hr2_ge4 : (4 : ℝ) ≤ (hardR n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (hardR n : ℝ) := by exact_mod_cast hr2
    nlinarith only [this]
  have hb_lt1 : b < 1 := by
    have : δ / (hardR n : ℝ) ^ 2 ≤ (1 / 3) / 4 := div_le_div₀ (by norm_num) hδ1 (by norm_num) hr2_ge4
    linarith only [hb_le, this]
  have hbin := binaryKL_ge_mul_log_inv (by linarith only [ha_ge]) ha_le1 hb_pos hb_lt1
  have hinv_ge : (hardR n : ℝ) ^ 2 / δ ≤ 1 / b := by
    rw [div_le_div_iff₀ hδ0 hb_pos, one_mul, ← le_div_iff₀' (pow_pos hr_pos 2)]
    exact hb_le
  have hlog_b := Real.log_le_log (by positivity) hinv_ge
  have h8_le : (8 : ℝ) ≤ (hardR n : ℝ) ^ 2 / δ := by rw [le_div_iff₀ hδ0]; nlinarith only [hr2_ge4, hδ1]
  have hlog2_le : Real.log 2 ≤ (1 / 3 : ℝ) * Real.log ((hardR n : ℝ) ^ 2 / δ) := by
    have h := Real.log_le_log (by norm_num) h8_le
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h; push_cast at h; linarith only [h]
  have hnd_sq : (n : ℝ) / δ ≤ ((hardR n : ℝ) ^ 2 / δ) ^ 2 := by
    have hn12 : (n : ℝ) ≤ 12 * (hardR n : ℝ) := by exact_mod_cast n_le_twelve_hardR hn
    have hr2' : (2 : ℝ) ≤ (hardR n : ℝ) := by exact_mod_cast hr2
    rw [div_pow, div_le_div_iff₀ hδ0 (pow_pos hδ0 2)]
    have h12 : 12 * δ ≤ (hardR n : ℝ) ^ 3 := by nlinarith only [hr2', hδ1, sq_nonneg ((hardR n : ℝ) - 2)]
    calc (n : ℝ) * δ ^ 2 ≤ (12 * (hardR n : ℝ)) * δ ^ 2 := mul_le_mul_of_nonneg_right hn12 (sq_nonneg δ)
      _ = (12 * δ) * ((hardR n : ℝ) * δ) := by ring
      _ ≤ (hardR n : ℝ) ^ 3 * ((hardR n : ℝ) * δ) := mul_le_mul_of_nonneg_right h12 (mul_nonneg hr_pos.le hδ0.le)
      _ = ((hardR n : ℝ) ^ 2) ^ 2 * δ := by ring
  have hlog_nd : Real.log ((n : ℝ) / δ) ≤ 2 * Real.log ((hardR n : ℝ) ^ 2 / δ) := by
    have h := Real.log_le_log (by positivity) hnd_sq
    rw [Real.log_pow] at h; push_cast at h; linarith only [h]
  have hpl_le : paperLog ((n : ℝ) / δ) ≤ 2 * Real.log ((n : ℝ) / δ) := by
    have hnd_ge2 : (2 : ℝ) ≤ (n : ℝ) / δ := by
      have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [le_div_iff₀ hδ0]; nlinarith only [this, hδ1]
    have hlogb_ge1 : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) / δ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hnd_ge2
    unfold paperLog
    rw [max_eq_right hlogb_ge1, Real.logb]
    have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have he4 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by have := real_exp_one_le_four; linarith only [this]
      have hlog := Real.log_le_log (Real.exp_pos 1) he4
      rw [Real.log_exp, Real.log_pow] at hlog; push_cast at hlog; linarith only [hlog]
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) / δ) := Real.log_nonneg (by linarith only [hnd_ge2])
    nlinarith only [hln2_ge, hlog_nn]
  have hlow : (1 / 12 : ℝ) * paperLog ((n : ℝ) / δ) ≤ binaryKL a b := by
    have hlog_nn : 0 ≤ Real.log ((hardR n : ℝ) ^ 2 / δ) := Real.log_nonneg (by linarith only [h8_le])
    have ha_mul := mul_le_mul ha_ge hlog_b hlog_nn (by linarith only [ha_ge])
    linarith only [hbin, ha_mul, hlog2_le, hlog_nd, hpl_le]
  have hrate : 4 * α ^ 2 = 9 / L ^ 2 := by dsimp [α]; field_simp [hLpos.ne']; ring
  rw [hrate] at hchain
  have hcomb : (1 / 12 : ℝ) * paperLog ((n : ℝ) / δ) ≤ (9 / L ^ 2) * P.expectedCopies (ρAlt j l) :=
    hlow.trans (hdpi.trans hchain)
  have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg L)
  have hsimp : L ^ 2 * ((9 / L ^ 2) * P.expectedCopies (ρAlt j l)) = 9 * P.expectedCopies (ρAlt j l) := by
    field_simp [hLpos.ne']
  rw [hsimp] at hmul
  have hnn : 0 ≤ L ^ 2 * paperLog ((n : ℝ) / δ) := mul_nonneg (sq_nonneg L) (paperLog_pos _).le
  linarith only [hmul, hnn]

/-- **Unrestricted-Batch Exact-`ε` Signed-List Lower Bound for ALL `4 ≤ L` (`QUBIT` + `D8`,
    `app_qubits.tex:30–68`):**
    Transfers the direct `3 ε / 2` hard-family decoder `qubitListDecode` to ANY
    `MeasurableAdaptiveProtocol (QubitVec n) (PauliString n → ℝ) B` accurate to **EXACT `ε`**
    (NOT `ε / 2`!), closing the `4 ≤ L < 8` interval (`D8`) with success promised ONLY on the
    finite hard family `{hardRefState} ∪ {hardAltState j l}`! -/
theorem qubit_pool_unrestricted_signed_list_lb_exact_eps_measurable {n : ℕ} (hn : 20 ≤ n)
    {lamH ε δ : ℝ} (hlamH : 0 < lamH) (hε : 0 < ε) (hL : 4 ≤ lamH / ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) (B : ℕ)
    (P : MeasurableAdaptiveProtocol (QubitVec n) (PauliString n → ℝ) B) :
    let H := hardZ0Obj (by omega) lamH
    let L := lamH / ε
    let α : ℝ := 3 / (2 * L)
    have hα0 : 0 ≤ α := by positivity
    have hα : 2 * α ≤ 3 / 4 := by
      dsimp [α, L]; have hLp : 0 < lamH / ε := div_pos hlamH hε
      rw [show 2 * (3 / (2 * (lamH / ε))) = 3 / (lamH / ε) by field_simp [hLp.ne'],
        div_le_iff₀ hLp]; linarith
    (P.terminatesAS (AdaptiveBatchProtocol.iidSupply (hardRefState hn hα0 hα)) ∧
     P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply (hardRefState hn hα0 hα)) ∧
     1 - δ ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply (hardRefState hn hα0 hα))
       {est | ∀ Q ∈ qubitPoolSet (evenSpin n), |est Q - H.grad (hardRefState hn hα0 hα) Q| ≤ ε}) →
    (∀ j l : Fin (hardR n),
     P.terminatesAS (AdaptiveBatchProtocol.iidSupply (hardAltState hn hα0 hα j l)) ∧
     P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply (hardAltState hn hα0 hα j l)) ∧
     1 - δ ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply (hardAltState hn hα0 hα j l))
       {est | ∀ Q ∈ qubitPoolSet (evenSpin n), |est Q - H.grad (hardAltState hn hα0 hα j l) Q| ≤ ε}) →
    ∃ jl : Fin (hardR n) × Fin (hardR n),
      (1 / 600 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) ≤
        P.expectedCopies (hardAltState hn hα0 hα jl.1 jl.2) := by
  classical
  intro H L α hα0 hα hRef hAlt
  let : MeasurableSpace (PauliString n) := ⊤
  have : DiscreteMeasurableSpace (PauliString n) := ⟨fun _ => trivial⟩
  have : MeasurableSingletonClass (PauliString n) := ⟨fun _ => trivial⟩
  let P_dec := P.mapOut (qubitListDecode hn ε) (measurable_qubitListDecode hn ε)
  let ρFam : Option (Fin (hardR n) × Fin (hardR n)) → MState (QubitVec n)
    | none => hardRefState hn hα0 hα
    | some jl => hardAltState hn hα0 hα jl.1 jl.2
  let targ : Option (Fin (hardR n) × Fin (hardR n)) → PauliString n
    | none => hardRefQ hn
    | some jl => hardAltQ hn jl.1 jl.2
  set LB : ℝ := (1 / 200 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ)
  have hLB_div : (1 / 600 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) = LB / 3 := by dsimp only [LB]; ring
  have hprops := fun a => P.mapOut_props (qubitListDecode hn ε) (measurable_qubitListDecode hn ε)
    (AdaptiveBatchProtocol.iidSupply (ρFam a))
  have hsucc_dec : ∀ a : Option (Fin (hardR n) × Fin (hardR n)),
      1 - δ ≤ P_dec.eventProb (AdaptiveBatchProtocol.iidSupply (ρFam a)) {targ a} := by
    rintro (_ | ⟨j, l⟩)
    · rw [(hprops none).2.2.2.2.2]
      refine hRef.2.2.trans ?_
      unfold MeasurableAdaptiveProtocol.eventProb
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω ⟨h1, h2⟩ =>
        ⟨h1, qubitListDecode_hardRef hn hlamH hε hL h2⟩)
    · rw [(hprops (some (j, l))).2.2.2.2.2]
      refine (hAlt j l).2.2.trans ?_
      unfold MeasurableAdaptiveProtocol.eventProb
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω ⟨h1, h2⟩ =>
        ⟨h1, qubitListDecode_hardAlt hn hlamH hε hL j l h2⟩)
  obtain ⟨jl, hjl⟩ := exists_ge_div_three_of_forall_eta
      (fun jl : Fin (hardR n) × Fin (hardR n) => P.expectedCopies (ρFam (some jl))) LB fun η hη => by
    obtain ⟨Q, hQ_acc, hQ_cop⟩ := lift_finite_unique_lb P_dec ρFam targ hδ0 (by linarith only [hδ1])
      (fun a => (hprops a).2.1.mpr (by cases a with | none => exact hRef.1 | some jl => exact (hAlt jl.1 jl.2).1))
      (fun a => (hprops a).2.2.1.mpr (by cases a with | none => exact hRef.2.1 | some jl => exact (hAlt jl.1 jl.2).2.1))
      hsucc_dec hη
    obtain ⟨jl, hjl⟩ := qubit_hard_family_unrestricted_lb_jl hn hlamH hε hL hδ0 hδ1 B Q
      (hQ_acc none) (fun j l => hQ_acc (some (j, l)))
    refine ⟨jl, hjl.trans ((hQ_cop (some jl)).trans_eq ?_)⟩
    change 3 * (P_dec.expectedCopiesSupply (AdaptiveBatchProtocol.iidSupply (ρFam (some jl))) + η) = _
    rw [(hprops (some jl)).2.2.2.2.1]; rfl
  exact ⟨jl, by rwa [hLB_div]⟩

/-! ### Measurable Complete-Group Restricted Protocols (`QUBIT`, `app_qubits.tex:70–108`) -/

/-- Cast a `MeasurablePOVM Ω (Fin k₁ → d)` along an equality `hk : k₁ = k₂`. -/
def MeasurablePOVM.castBatch {Ω d : Type} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (M : MeasurablePOVM Ω (Fin k₁ → d)) :
    MeasurablePOVM Ω (Fin k₂ → d) :=
  hk ▸ M

lemma MeasurablePOVM.castBatch_pushforward_measure {Ω d : Type} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] {B k₁ k₂ m : ℕ} (hk : k₁ = k₂) (hk₁ : k₁ ≤ B) (hk₂ : k₂ ≤ B)
    (M : MeasurablePOVM Ω (Fin k₁ → d)) (f : Ω → Fin m) (hf : Measurable f)
    (S : AdaptiveBatchProtocol.BatchSupply d B) (a : Fin m) :
    ENNReal.ofReal (((M.castBatch hk).pushforward f hf).measure (S k₂ hk₂) a : ℝ) =
      M.bornMeasure (S k₁ hk₁) (f ⁻¹' {a}) := by
  subst hk
  exact M.pushforward_measure_apply f hf (S k₁ hk₁) a

/-- Every `0`-copy `MState (Fin 0 → d)` equals `MState.uniform` (1-dimensional Hilbert space). -/
private lemma mstate_fin0_eq_uniform {d : Type} [Fintype d] [DecidableEq d]
    (σ : MState (Fin 0 → d)) : σ = MState.uniform (d := Fin 0 → d) := by
  have h_one : ∀ τ : MState (Fin 0 → d), τ.m Fin.elim0 Fin.elim0 = 1 := by
    intro τ
    have htr_eq : (τ.m).trace = τ.m Fin.elim0 Fin.elim0 := by
      change ∑ z : Fin 0 → d, τ.m z z = τ.m Fin.elim0 Fin.elim0
      rw [Fintype.sum_eq_single Fin.elim0 (fun z hz => absurd (funext fun i => Fin.elim0 i) hz)]
    have hre : (τ.m Fin.elim0 Fin.elim0).re = 1 := by
      have h1 := τ.tr
      rw [HermitianMat.trace_eq_re_trace] at h1
      have h2 : (τ.M.mat).trace = τ.m Fin.elim0 Fin.elim0 := htr_eq
      rwa [h2] at h1
    have him : (τ.m Fin.elim0 Fin.elim0).im = 0 := by
      have hs : (τ.m)ᴴ Fin.elim0 Fin.elim0 = τ.m Fin.elim0 Fin.elim0 :=
        congrFun₂ τ.M.H.eq Fin.elim0 Fin.elim0
      rw [Matrix.conjTranspose_apply, Complex.star_def] at hs
      have := congrArg Complex.im hs
      simp only [Complex.conj_im] at this
      linarith
    exact Complex.ext hre him
  apply MState.ext; apply HermitianMat.ext; ext x y
  have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
  have hy : y = Fin.elim0 := funext fun i => Fin.elim0 i
  subst hx; subst hy
  exact (h_one σ).trans (h_one _).symm

/-- Measurable complete-commuting-group compatibility for a generalized 1-copy POVM `Λ`:
    `a` is a nonidentity term of `H` with nonzero coefficient, and EVERY measurable effect
    `Λ.effect A` commutes with every nonzero commutator `Q P_a` for all permitted weight-4 words
    `Q` in group `(qEx, isY)`. -/
def CompleteGroupCompatibleMeasurable {n : ℕ} (spin : Fin n → Bool) (H : PauliObjective n)
    (a : H.ι) (qEx : Fin n) (isY : Bool) {Ω : Type} [MeasurableSpace Ω]
    (Λ : MeasurablePOVM Ω (Fin 1 → QubitVec n)) : Prop :=
  H.coeff a ≠ 0 ∧ H.pauli a ≠ (fun _ => .I) ∧
  ∀ (Q : PauliString n), IsWeight4GroupWord spin qEx isY Q →
    pauliSymplectic Q (H.pauli a) = 1 →
    ∀ (A : Set Ω), MeasurableSet A →
      let E := (Λ.effect A).mat.submatrix (equivFin1 (QubitVec n)).symm (equivFin1 (QubitVec n)).symm
      let C := pauliMat Q * pauliMat (H.pauli a)
      E * C = C * E

/-- Genuine measurable eigenspace resolution (`app_qubits.tex:70–77`):
    a generalized 1-copy POVM `Λ` on an arbitrary measurable space `(Ω, ℳ)` resolves the complete
    commuting group `(qEx, isY)` at nonidentity pivot `a` (`H.coeff a ≠ 0`) with **arbitrary
    measurable refinements inside each joint eigenspace** iff there is a measurable eigenspace
    reading map `eigOf : Ω → (G → Bool)` such that for every joint eigenspace label `σ`, every
    measurable subset `A ⊆ eigOf ⁻¹' {σ}`, and every nonzero commutator `K_Q = i Q P_a` in the
    group, the effect `E_A` lies strictly in the `σ Q`-eigenspace of `K_Q` (`E_A * K_Q = ± E_A`). -/
def ResolvesCompleteGroupMeasurable {n : ℕ} (spin : Fin n → Bool) (H : PauliObjective n)
    (a : H.ι) (qEx : Fin n) (isY : Bool) {Ω : Type} [MeasurableSpace Ω]
    (Λ : MeasurablePOVM Ω (Fin 1 → QubitVec n)) : Prop :=
  H.coeff a ≠ 0 ∧ H.pauli a ≠ (fun _ => .I) ∧
  let G := (qubitPoolSet spin).filter
    (fun Q => IsQubitGroupWord spin qEx isY Q ∧ pauliSymplectic Q (H.pauli a) = 1)
  ∃ eigOf : Ω → (G → Bool), Measurable eigOf ∧
    ∀ (σ : G → Bool) (A : Set Ω), MeasurableSet A → A ⊆ eigOf ⁻¹' {σ} →
      ∀ (Q : G),
        let hanti : pauliSymplectic Q.1 (H.pauli a) = 1 := (Finset.mem_filter.mp Q.2).2.2
        let E := (Λ.effect A).mat.submatrix (equivFin1 (QubitVec n)).symm (equivFin1 (QubitVec n)).symm
        E * (pauliCommutatorHerm Q.1 (H.pauli a) hanti).mat =
          (if σ Q then (1 : ℂ) else -1) • E

/-- Helper: finite-union additivity of `MeasurablePOVM.effect`. -/
private lemma MeasurablePOVM.effect_biUnion_finset {Ω α ι : Type} [MeasurableSpace Ω]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (M : MeasurablePOVM Ω α) (s : ι → Set Ω)
    (hmeas : ∀ i, MeasurableSet (s i))
    (hdisj : Pairwise (Disjoint on s)) :
    M.effect (⋃ i : ι, s i) = ∑ i : ι, M.effect (s i) := by
  apply hermitian_eq_of_forall_mstate_exp_val
  intro σ
  have hsum : σ.exp_val (∑ i : ι, M.effect (s i)) = ∑ i : ι, σ.exp_val (M.effect (s i)) := by
    simp [MState.exp_val, inner_sum]
  rw [hsum]
  have hμ := measure_iUnion hdisj hmeas (μ := M.bornMeasure σ)
  have hmeasU : MeasurableSet (⋃ i : ι, s i) := MeasurableSet.iUnion hmeas
  rw [M.bornMeasure_apply σ hmeasU, tsum_fintype] at hμ
  have hrew : ∀ i : ι, M.bornMeasure σ (s i) = ENNReal.ofReal (σ.exp_val (M.effect (s i))) :=
    fun i => M.bornMeasure_apply σ (hmeas i)
  simp_rw [hrew] at hμ
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => M.exp_val_effect_nonneg σ (hmeas i))] at hμ
  have h1 := congrArg ENNReal.toReal hμ
  rw [ENNReal.toReal_ofReal (M.exp_val_effect_nonneg σ hmeasU),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => M.exp_val_effect_nonneg σ (hmeas i))] at h1
  exact h1

/-- Every `ResolvesCompleteGroupMeasurable` POVM (allowing arbitrary continuous/discrete measurable
    refinements inside each joint eigenspace!) is `CompleteGroupCompatibleMeasurable`. -/
lemma ResolvesCompleteGroupMeasurable.toCompatible {n : ℕ} {spin : Fin n → Bool} {H : PauliObjective n}
    {a : H.ι} {qEx : Fin n} {isY : Bool} {Ω : Type} [MeasurableSpace Ω]
    {Λ : MeasurablePOVM Ω (Fin 1 → QubitVec n)}
    (hres : ResolvesCompleteGroupMeasurable spin H a qEx isY Λ) :
    CompleteGroupCompatibleMeasurable spin H a qEx isY Λ := by
  rcases hres with ⟨hca, hpa, eigOf, heig_meas, heig_prop⟩
  refine ⟨hca, hpa, fun Q hQ4 hanti A hA => ?_⟩
  let G := (qubitPoolSet spin).filter
    (fun Q' => IsQubitGroupWord spin qEx isY Q' ∧ pauliSymplectic Q' (H.pauli a) = 1)
  have hQG : Q ∈ G := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ4.1.1⟩, hQ4.1, hanti⟩
  let qG : G := ⟨Q, hQG⟩
  let s : (G → Bool) → Set Ω := fun σ => A ∩ eigOf ⁻¹' {σ}
  have hs_meas : ∀ σ, MeasurableSet (s σ) := fun σ =>
    hA.inter (heig_meas (MeasurableSet.singleton σ))
  have hs_disj : Pairwise (Disjoint on s) := by
    intro σ₁ σ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hA_eq : A = ⋃ σ : G → Bool, s σ := by
    ext ω; simp only [Set.mem_iUnion, s, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨eigOf ω, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  have hEff_eq : Λ.effect A = ∑ σ : G → Bool, Λ.effect (s σ) := by
    rw [hA_eq]; exact Λ.effect_biUnion_finset s hs_meas hs_disj
  let C := pauliMat Q * pauliMat (H.pauli a)
  have hpiece : ∀ σ : G → Bool,
      let Eσ := (Λ.effect (s σ)).mat.submatrix (equivFin1 (QubitVec n)).symm (equivFin1 (QubitVec n)).symm
      Eσ * C = C * Eσ := by
    intro σ Eσ
    have heig := heig_prop σ (s σ) (hs_meas σ) Set.inter_subset_right qG
    let K := (pauliCommutatorHerm Q (H.pauli a) hanti).mat
    have hEH : Eσᴴ = Eσ := by
      ext u v
      change star ((Λ.effect (s σ)).mat ((equivFin1 (QubitVec n)).symm v) ((equivFin1 (QubitVec n)).symm u)) = _
      simpa [Eσ, Matrix.conjTranspose_apply] using
        congrFun₂ (Λ.effect (s σ)).H.eq ((equivFin1 (QubitVec n)).symm u) ((equivFin1 (QubitVec n)).symm v)
    have hKH : Kᴴ = K := (pauliCommutatorHerm Q (H.pauli a) hanti).H.eq
    have hleft : K * Eσ = (if σ qG then (1 : ℂ) else -1) • Eσ := by
      have h := congrArg Matrix.conjTranspose heig
      rw [Matrix.conjTranspose_mul, hKH, hEH, Matrix.conjTranspose_smul, hEH] at h
      have hs : star (if σ qG then (1 : ℂ) else -1) = (if σ qG then (1 : ℂ) else -1) := by
        cases σ qG <;> simp
      rwa [hs] at h
    have hcommK : Eσ * K = K * Eσ := heig.trans hleft.symm
    change Eσ * (Complex.I • C) = (Complex.I • C) * Eσ at hcommK
    rw [Matrix.mul_smul, Matrix.smul_mul] at hcommK
    exact smul_right_injective _ Complex.I_ne_zero hcommK
  have hE_sum : (Λ.effect A).mat.submatrix (equivFin1 (QubitVec n)).symm (equivFin1 (QubitVec n)).symm =
      ∑ σ : G → Bool, (Λ.effect (s σ)).mat.submatrix (equivFin1 (QubitVec n)).symm (equivFin1 (QubitVec n)).symm := by
    rw [hEff_eq, HermitianMat.mat_finset_sum]
    ext u v; simp [Matrix.sum_apply]
  dsimp only
  rw [hE_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => hpiece σ

/-- Pushing a `CompleteGroupCompatibleMeasurable` POVM forward along ANY finite measurable
    partition `f : Ω → Fin m` preserves `CompleteGroupCompatible`! -/
lemma CompleteGroupCompatibleMeasurable.pushforward {n : ℕ} {spin : Fin n → Bool} {H : PauliObjective n}
    {a : H.ι} {qEx : Fin n} {isY : Bool} {Ω : Type} [MeasurableSpace Ω]
    {Λ : MeasurablePOVM Ω (Fin 1 → QubitVec n)}
    (hc : CompleteGroupCompatibleMeasurable spin H a qEx isY Λ)
    {m : ℕ} (f : Ω → Fin m) (hf : Measurable f) :
    CompleteGroupCompatible spin H a qEx isY (Λ.pushforward f hf) :=
  ⟨hc.1, hc.2.1, fun Q hQ4 hanti y => hc.2.2 Q hQ4 hanti (f ⁻¹' {y}) (hf (MeasurableSet.singleton y))⟩

/-- A `MeasurableAdaptiveProtocol (QubitVec n) Out 1` is a **measurable complete-group protocol**
    iff every quantum shot (`P.batchSize t h = 1`) is compatible with some eligible complete
    commuting group `(a, qEx, isY)` of `(spin, H)` (with arbitrary `0`-copy classical randomization
    and arbitrary measurable/random stopping rules unrestricted!). -/
def IsMeasurableCompleteGroupProtocol {n : ℕ} (spin : Fin n → Bool) (H : PauliObjective n)
    {Out : Type} [MeasurableSpace Out]
    (P : MeasurableAdaptiveProtocol (QubitVec n) Out 1) : Prop :=
  ∀ (t : ℕ) (h : Hist P.Ω t) (h1 : P.batchSize t h = 1),
    ∃ (a : H.ι) (qEx : Fin n) (isY : Bool),
      CompleteGroupCompatibleMeasurable spin H a qEx isY ((P.povm t h).castBatch h1)

/-- Strictly stronger resolving version: every quantum shot genuinely resolves the joint
    eigenspaces of some eligible complete commuting group `(a, qEx, isY)` with arbitrary
    measurable refinements inside each joint eigenspace. -/
def IsMeasurableResolvingCompleteGroupProtocol {n : ℕ} (spin : Fin n → Bool) (H : PauliObjective n)
    {Out : Type} [MeasurableSpace Out]
    (P : MeasurableAdaptiveProtocol (QubitVec n) Out 1) : Prop :=
  ∀ (t : ℕ) (h : Hist P.Ω t) (h1 : P.batchSize t h = 1),
    ∃ (a : H.ι) (qEx : Fin n) (isY : Bool),
      ResolvesCompleteGroupMeasurable spin H a qEx isY ((P.povm t h).castBatch h1)

lemma IsMeasurableResolvingCompleteGroupProtocol.toCompat {n : ℕ} {spin : Fin n → Bool}
    {H : PauliObjective n} {Out : Type} [MeasurableSpace Out]
    {P : MeasurableAdaptiveProtocol (QubitVec n) Out 1}
    (hres : IsMeasurableResolvingCompleteGroupProtocol spin H P) :
    IsMeasurableCompleteGroupProtocol spin H P := fun t h h1 => by
  rcases hres t h h1 with ⟨a, qEx, isY, hr⟩
  exact ⟨a, qEx, isY, hr.toCompatible⟩

lemma IsMeasurableCompleteGroupProtocol.mapOut {n : ℕ} {spin : Fin n → Bool} {H : PauliObjective n}
    {Out Out' : Type} [MeasurableSpace Out] [MeasurableSpace Out']
    {P : MeasurableAdaptiveProtocol (QubitVec n) Out 1}
    (hP : IsMeasurableCompleteGroupProtocol spin H P) (g : Out → Out') (hg : Measurable g) :
    IsMeasurableCompleteGroupProtocol spin H (P.mapOut g hg) := hP

private lemma abs_sub_le_of_quant_eq_local {x y δ : ℝ} {K : ℕ}
    (hδ : 0 < δ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hxK : x ≤ (K : ℝ) * δ) (hyK : y ≤ (K : ℝ) * δ)
    (hq : min K (Nat.floor (x / δ)) = min K (Nat.floor (y / δ))) :
    |x - y| ≤ δ := by
  by_cases hkx : Nat.floor (x / δ) < K
  · have hky : Nat.floor (y / δ) < K := by
      by_contra hge; push Not at hge
      rw [min_eq_right hkx.le, min_eq_left hge] at hq
      omega
    rw [min_eq_right hkx.le, min_eq_right hky.le] at hq
    have hx1 : (Nat.floor (x / δ) : ℝ) ≤ x / δ := Nat.floor_le (div_nonneg hx0 hδ.le)
    have hx2 : x / δ < (Nat.floor (x / δ) : ℝ) + 1 := Nat.lt_floor_add_one (x / δ)
    have hy1 : (Nat.floor (x / δ) : ℝ) ≤ y / δ := hq ▸ Nat.floor_le (div_nonneg hy0 hδ.le)
    have hy2 : y / δ < (Nat.floor (x / δ) : ℝ) + 1 := hq ▸ Nat.lt_floor_add_one (y / δ)
    have hdiff : |x / δ - y / δ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmul : |(x / δ - y / δ) * δ| ≤ 1 * δ := by
      rw [abs_mul, abs_of_pos hδ]; exact mul_le_mul_of_nonneg_right hdiff hδ.le
    rw [sub_mul, div_mul_cancel₀ _ hδ.ne', div_mul_cancel₀ _ hδ.ne', one_mul] at hmul
    exact hmul
  · push Not at hkx
    have hky : K ≤ Nat.floor (y / δ) := by
      by_contra hlt; push Not at hlt
      rw [min_eq_left hkx, min_eq_right hlt.le] at hq; omega
    have hx1 : (K : ℝ) ≤ x / δ := le_trans (by exact_mod_cast hkx) (Nat.floor_le (div_nonneg hx0 hδ.le))
    have hy1 : (K : ℝ) ≤ y / δ := le_trans (by exact_mod_cast hky) (Nat.floor_le (div_nonneg hy0 hδ.le))
    have hx_eq : x = (K : ℝ) * δ := le_antisymm hxK ((le_div_iff₀ hδ).mp hx1)
    have hy_eq : y = (K : ℝ) * δ := le_antisymm hyK ((le_div_iff₀ hδ).mp hy1)
    rw [hx_eq, hy_eq, sub_self, abs_zero]; exact hδ.le

private lemma measurable_natFloor_local : Measurable (Nat.floor : ℝ → ℕ) := by
  refine measurable_to_countable' fun n => ?_
  cases n with
  | zero =>
      have hset : (Nat.floor : ℝ → ℕ) ⁻¹' {0} = Set.Iio (1 : ℝ) := by ext x; simp
      rw [hset]; exact measurableSet_Iio
  | succ m =>
      have hset : (Nat.floor : ℝ → ℕ) ⁻¹' {m + 1} = Set.Ico ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ) := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
        constructor
        · intro h
          have hpos : 0 ≤ x := by by_contra hlt; push Not at hlt; rw [Nat.floor_of_nonpos hlt.le] at h; omega
          have h1 : ((m + 1 : ℕ) : ℝ) ≤ x := h ▸ Nat.floor_le hpos
          have h2 : x < ((m + 1 : ℕ) : ℝ) + 1 := h ▸ Nat.lt_floor_add_one x
          exact ⟨h1, by push_cast at h2 ⊢; linarith⟩
        · rintro ⟨h1, h2⟩
          exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) h1)).mpr ⟨h1, by push_cast at h2 ⊢; linarith⟩
      rw [hset]; exact measurableSet_Ico

/-- **Structure-Preserving Backward-Induction Finite-Catalog Transfer for Complete-Group Protocols:**
    Discretizes ANY `IsMeasurableCompleteGroupProtocol spin H P` into a finite catalog of
    genuine `CompleteGroupProtocol n spin H Out` trees (using `.coin` on `batchSize = 0` and
    `.step` with `CompleteGroupCompatible` on `batchSize = 1`)! -/
private lemma completeGroup_finite_catalog_approx {n : ℕ} {spin : Fin n → Bool}
    {H : PauliObjective n} {Out : Type} [MeasurableSpace Out]
    (P : MeasurableAdaptiveProtocol (QubitVec n) Out 1)
    (hCG : IsMeasurableCompleteGroupProtocol spin H P)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : ι → AdaptiveBatchProtocol.BatchSupply (QubitVec n) 1)
    (E : ι → Set Out) (hE : ∀ i, MeasurableSet (E i))
    {δ_step : ℝ} (hδ : 0 < δ_step) :
    ∀ (rem t : ℕ),
      ∃ (N : ℕ) (_hN : 0 < N) (Q : Fin N → CompleteGroupProtocol n spin H Out)
        (idx : Hist P.Ω t → Fin N),
        Measurable idx ∧
        (∀ a τ, AdaptiveBatchProtocol.transcriptCopies (P := (Q a).toAdaptiveBatch) τ ≤ rem) ∧
        ∀ (h : Hist P.Ω t) (i : ι),
          |@probEvent _ _ ((Q (idx h)).toAdaptiveBatch.transcriptLaw (S i))
              (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) -
            (P.remEventProb (S i) (E i) rem t h).toReal| ≤ (rem : ℝ) * δ_step ∧
          (Q (idx h)).toAdaptiveBatch.expectedCopiesSupply (S i) ≤
            (P.remExpectedCopies (S i) rem t h).toReal + (rem : ℝ) * δ_step
  | 0, t => by
      classical
      let G := ι → Bool
      let eG : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
      have hcard : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
      let yOf (h : Hist P.Ω t) : Out := if P.shouldHalt t h then P.haltOut t h else P.defaultOut
      let patOf (h : Hist P.Ω t) : G := fun i => decide (yOf h ∈ E i)
      have hpat_meas : Measurable patOf := by
        refine measurable_pi_iff.mpr fun i => ?_
        have hcond : MeasurableSet {h : Hist P.Ω t | P.shouldHalt t h = true} :=
          (P.measurable_shouldHalt t) (MeasurableSet.singleton true)
        have hy_meas : Measurable yOf :=
          Measurable.ite hcond (P.measurable_haltOut t) measurable_const
        have hrew : (fun h : Hist P.Ω t => decide (yOf h ∈ E i)) =
            fun h => if yOf h ∈ E i then true else false := by
          funext h; by_cases hm : yOf h ∈ E i <;> simp [hm]
        rw [hrew]; exact Measurable.ite (hy_meas (hE i)) measurable_const measurable_const
      let Q_cell (g : G) : CompleteGroupProtocol n spin H Out :=
        if hex : ∃ h : Hist P.Ω t, patOf h = g then .halt (yOf (Classical.choose hex))
        else .halt P.defaultOut
      let Q : Fin (Fintype.card G) → CompleteGroupProtocol n spin H Out := fun a => Q_cell (eG.symm a)
      let idx : Hist P.Ω t → Fin (Fintype.card G) := fun h => eG (patOf h)
      refine ⟨Fintype.card G, hcard, Q, idx, Measurable.of_discrete.comp hpat_meas, ?_, ?_⟩
      · intro a τ
        by_cases hex : ∃ h : Hist P.Ω t, patOf h = eG.symm a
        · have hQa : Q a = .halt (yOf (Classical.choose hex)) := by simp [Q, Q_cell, hex]
          have hQa' : (Q a).toAdaptiveBatch = .halt (yOf (Classical.choose hex)) := by rw [hQa]; rfl
          revert τ; rw [hQa']; intro τ; simp [AdaptiveBatchProtocol.transcriptCopies]
        · have hQa : Q a = .halt P.defaultOut := by simp [Q, Q_cell, hex]
          have hQa' : (Q a).toAdaptiveBatch = .halt P.defaultOut := by rw [hQa]; rfl
          revert τ; rw [hQa']; intro τ; simp [AdaptiveBatchProtocol.transcriptCopies]
      · intro h i
        have hex : ∃ h' : Hist P.Ω t, patOf h' = patOf h := ⟨h, rfl⟩
        let h' := Classical.choose hex
        have hpat_eq : patOf h' = patOf h := Classical.choose_spec hex
        have hmem_iff : (yOf h' ∈ E i) ↔ (yOf h ∈ E i) := by
          have := congrFun hpat_eq i
          simpa [patOf, decide_eq_decide] using this
        have hQ_eq : (Q (idx h)).toAdaptiveBatch = .halt (yOf h') := by
          have h1 : Q (idx h) = .halt (yOf h') := by
            simp only [Q, idx, eG.symm_apply_apply, Q_cell, hex, ↓reduceDIte, h']
          rw [h1]; rfl
        have hpe : @probEvent _ _ ((Q (idx h)).toAdaptiveBatch.transcriptLaw (S i))
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) =
            if yOf h' ∈ E i then (1 : ℝ) else 0 := by
          rw [hQ_eq, probEvent_eq_expect, probExpect]
          change ∑ u : PUnit, (((AdaptiveBatchProtocol.halt (yOf h') :
              AdaptiveBatchProtocol (QubitVec n) Out 1).transcriptLaw (S i)) u : ℝ) *
            (if yOf h' ∈ E i then (1 : ℝ) else 0) = _
          rw [Fintype.sum_unique]
          have h1 : (((AdaptiveBatchProtocol.halt (yOf h') :
              AdaptiveBatchProtocol (QubitVec n) Out 1).transcriptLaw (S i)) PUnit.unit : ℝ) = 1 := by
            have hn := ((AdaptiveBatchProtocol.halt (yOf h') :
              AdaptiveBatchProtocol (QubitVec n) Out 1).transcriptLaw (S i)).normalized
            change ∑ u : PUnit, _ = 1 at hn; rwa [Fintype.sum_unique] at hn
          rw [h1, one_mul]
        have hce : (Q (idx h)).toAdaptiveBatch.expectedCopiesSupply (S i) = 0 := by
          rw [hQ_eq]; unfold AdaptiveBatchProtocol.expectedCopiesSupply probExpect
          refine Finset.sum_eq_zero fun τ _ => by simp [AdaptiveBatchProtocol.transcriptCopies]
        constructor
        · rw [hpe]; simp only [MeasurableAdaptiveProtocol.remEventProb, Nat.cast_zero, zero_mul]
          by_cases hsh : P.shouldHalt t h = true
          · simp only [yOf, hsh, ↓reduceIte] at hmem_iff ⊢
            by_cases hm : P.haltOut t h ∈ E i <;> simp [hm, hmem_iff]
          · simp only [yOf, hsh, Bool.false_eq_true, ↓reduceIte] at hmem_iff ⊢
            by_cases hm : P.defaultOut ∈ E i <;> simp [hm, hmem_iff]
        · rw [hce]; simp [MeasurableAdaptiveProtocol.remExpectedCopies]
  | rem + 1, t => by
      classical
      rcases completeGroup_finite_catalog_approx P hCG S E hE hδ rem (t + 1) with
        ⟨N_next, hN_next, Q_next, idx_next, hidx_meas, hQ_copies, hQ_ih⟩
      let f_h (h : Hist P.Ω t) : P.Ω t → Fin N_next := fun ω => idx_next (extendHist t h ω)
      have hf_meas : ∀ h : Hist P.Ω t, Measurable (f_h h) := fun h =>
        hidx_meas.comp ((measurable_extendHist t).comp (measurable_const.prodMk measurable_id))
      -- Build one-step `CompleteGroupProtocol` `R h` for EVERY history `h : Hist P.Ω t`!
      let R (h : Hist P.Ω t) : CompleteGroupProtocol n spin H Out :=
        if P.shouldHalt t h then .halt (P.haltOut t h)
        else if h1 : P.batchSize t h = 1 then
          let cg := hCG t h h1
          let a := cg.choose
          let qEx := cg.choose_spec.choose
          let isY := cg.choose_spec.choose_spec.choose
          let hc := cg.choose_spec.choose_spec.choose_spec
          .step a qEx isY N_next hN_next
            (((P.povm t h).castBatch h1).pushforward (f_h h) (hf_meas h))
            (hc.pushforward (f_h h) (hf_meas h))
            Q_next
        else
          have h0 : P.batchSize t h = 0 := by have := P.batchSize_le t h; omega
          let p0 : ProbDistribution (Fin N_next) :=
            (((P.povm t h).castBatch h0).pushforward (f_h h) (hf_meas h)).measure
              (MState.uniform (d := Fin 0 → QubitVec n))
          .coin N_next hN_next p0 Q_next
      have hR_copies : ∀ (h : Hist P.Ω t) (τ : AdaptiveBatchProtocol.Transcript (R h).toAdaptiveBatch),
          AdaptiveBatchProtocol.transcriptCopies τ ≤ rem + 1 := by
        intro h τ
        by_cases hsh : P.shouldHalt t h = true
        · have hR : (R h).toAdaptiveBatch = .halt (P.haltOut t h) := by
            have : R h = .halt (P.haltOut t h) := by simp [R, hsh]
            rw [this]; rfl
          revert τ; rw [hR]; intro τ; simp [AdaptiveBatchProtocol.transcriptCopies]
        · by_cases h1 : P.batchSize t h = 1
          · have hR : (R h).toAdaptiveBatch =
                .step 1 le_rfl N_next hN_next
                  (((P.povm t h).castBatch h1).pushforward (f_h h) (hf_meas h))
                  (fun a => (Q_next a).toAdaptiveBatch) := by
              dsimp only [R]; simp only [hsh, Bool.false_eq_true, ↓reduceIte, h1, ↓reduceDIte]; rfl
            revert τ; rw [hR]; rintro ⟨a, τ'⟩
            change 1 + AdaptiveBatchProtocol.transcriptCopies τ' ≤ rem + 1
            have := hQ_copies a τ'; omega
          · have h0 : P.batchSize t h = 0 := by have := P.batchSize_le t h; omega
            have hR : (R h).toAdaptiveBatch =
                .step 0 (by omega) N_next hN_next
                  (classicalCoinPOVM ((((P.povm t h).castBatch h0).pushforward (f_h h) (hf_meas h)).measure
                    (MState.uniform (d := Fin 0 → QubitVec n))))
                  (fun a => (Q_next a).toAdaptiveBatch) := by
              dsimp only [R]; simp only [hsh, Bool.false_eq_true, ↓reduceIte, h1, ↓reduceDIte]; rfl
            revert τ; rw [hR]; rintro ⟨a, τ'⟩
            change 0 + AdaptiveBatchProtocol.transcriptCopies τ' ≤ rem + 1
            have := hQ_copies a τ'; omega
      let p_vec (h : Hist P.Ω t) (i : ι) : ℝ :=
        @probEvent _ _ ((R h).toAdaptiveBatch.transcriptLaw (S i))
          (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _)
      let c_vec (h : Hist P.Ω t) (i : ι) : ℝ :=
        (R h).toAdaptiveBatch.expectedCopiesSupply (S i)
      -- Exact step-distribution formulas for `p_vec` and `c_vec`:
      have hp_vec_eq : ∀ (h : Hist P.Ω t) (i : ι),
          p_vec h i =
            if P.shouldHalt t h then (if P.haltOut t h ∈ E i then (1 : ℝ) else 0)
            else ∑ a : Fin N_next,
              ((P.stepKernel (S i) t h) (f_h h ⁻¹' {a})).toReal *
                @probEvent _ _ ((Q_next a).toAdaptiveBatch.transcriptLaw (S i))
                  (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) := by
        intro h i; dsimp only [p_vec]
        by_cases hsh : P.shouldHalt t h = true
        · have hR : (R h).toAdaptiveBatch = .halt (P.haltOut t h) := by
            have : R h = .halt (P.haltOut t h) := by simp [R, hsh]
            rw [this]; rfl
          rw [hR]; simp only [hsh, ↓reduceIte]
          rw [probEvent_eq_expect, probExpect]
          change ∑ u : PUnit, (((AdaptiveBatchProtocol.halt (P.haltOut t h) :
              AdaptiveBatchProtocol (QubitVec n) Out 1).transcriptLaw (S i)) u : ℝ) *
            (if P.haltOut t h ∈ E i then (1 : ℝ) else 0) = _
          rw [Fintype.sum_unique]
          have h1 : (((AdaptiveBatchProtocol.halt (P.haltOut t h) :
              AdaptiveBatchProtocol (QubitVec n) Out 1).transcriptLaw (S i)) PUnit.unit : ℝ) = 1 := by
            have hn := ((AdaptiveBatchProtocol.halt (P.haltOut t h) :
              AdaptiveBatchProtocol (QubitVec n) Out 1).transcriptLaw (S i)).normalized
            change ∑ u : PUnit, _ = 1 at hn; rwa [Fintype.sum_unique] at hn
          rw [h1, one_mul]
        · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : P.batchSize t h = 1
          · have hR : (R h).toAdaptiveBatch =
                .step 1 le_rfl N_next hN_next
                  (((P.povm t h).castBatch h1).pushforward (f_h h) (hf_meas h))
                  (fun a => (Q_next a).toAdaptiveBatch) := by
              dsimp only [R]; simp only [hsh, Bool.false_eq_true, ↓reduceIte, h1, ↓reduceDIte]; rfl
            rw [hR, probEvent_eq_expect, probExpect, AdaptiveBatchProtocol.sum_transcript_step]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hstep_m : ((((P.povm t h).castBatch h1).pushforward (f_h h) (hf_meas h)).measure (S i 1 le_rfl) a : ℝ) =
                ((P.stepKernel (S i) t h) (f_h h ⁻¹' {a})).toReal := by
              have hof := (P.povm t h).castBatch_pushforward_measure h1 (P.batchSize_le t h) le_rfl
                (f_h h) (hf_meas h) (S i) a
              have := congrArg ENNReal.toReal hof
              rwa [ENNReal.toReal_ofReal (prob_nonneg _ _)] at this
            rw [probEvent_eq_expect, probExpect, Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ' _ => ?_
            change ((((P.povm t h).castBatch h1).pushforward (f_h h) (hf_meas h)).measure (S i 1 le_rfl) a : ℝ) *
              ((Q_next a).toAdaptiveBatch.transcriptLaw (S i) τ' : ℝ) * _ = _
            rw [hstep_m]; simp only [AdaptiveBatchProtocol.transcriptOut]
            by_cases hmem : AdaptiveBatchProtocol.transcriptOut τ' ∈ E i <;> simp [hmem]
          · have h0 : P.batchSize t h = 0 := by have := P.batchSize_le t h; omega
            let p0 : ProbDistribution (Fin N_next) :=
              (((P.povm t h).castBatch h0).pushforward (f_h h) (hf_meas h)).measure
                (MState.uniform (d := Fin 0 → QubitVec n))
            have hR : (R h).toAdaptiveBatch =
                .step 0 (by omega) N_next hN_next (classicalCoinPOVM p0)
                  (fun a => (Q_next a).toAdaptiveBatch) := by
              have : R h = .coin N_next hN_next p0 Q_next := by simp [R, hsh, h1, p0]
              rw [this]; rfl
            rw [hR, probEvent_eq_expect, probExpect, AdaptiveBatchProtocol.sum_transcript_step]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hstep_m : ((classicalCoinPOVM p0).measure (S i 0 (by omega)) a : ℝ) =
                ((P.stepKernel (S i) t h) (f_h h ⁻¹' {a})).toReal := by
              rw [classicalCoinPOVM_measure]
              have huni : MState.uniform (d := Fin 0 → QubitVec n) = S i 0 (by omega) :=
                (mstate_fin0_eq_uniform (S i 0 (by omega))).symm
              change ((((P.povm t h).castBatch h0).pushforward (f_h h) (hf_meas h)).measure
                (MState.uniform (d := Fin 0 → QubitVec n)) a : ℝ) = _
              rw [huni]
              have hof := (P.povm t h).castBatch_pushforward_measure h0 (P.batchSize_le t h) (by omega)
                (f_h h) (hf_meas h) (S i) a
              have := congrArg ENNReal.toReal hof
              rwa [ENNReal.toReal_ofReal (prob_nonneg _ _)] at this
            rw [probEvent_eq_expect, probExpect, Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ' _ => ?_
            change ((classicalCoinPOVM p0).measure (S i 0 (by omega)) a : ℝ) *
              ((Q_next a).toAdaptiveBatch.transcriptLaw (S i) τ' : ℝ) * _ = _
            rw [hstep_m]; simp only [AdaptiveBatchProtocol.transcriptOut]
            by_cases hmem : AdaptiveBatchProtocol.transcriptOut τ' ∈ E i <;> simp [hmem]
      have hc_vec_eq : ∀ (h : Hist P.Ω t) (i : ι),
          c_vec h i =
            if P.shouldHalt t h then (0 : ℝ)
            else (P.batchSize t h : ℝ) +
              ∑ a : Fin N_next,
                ((P.stepKernel (S i) t h) (f_h h ⁻¹' {a})).toReal *
                  (Q_next a).toAdaptiveBatch.expectedCopiesSupply (S i) := by
        intro h i; dsimp only [c_vec]
        by_cases hsh : P.shouldHalt t h = true
        · have hR : (R h).toAdaptiveBatch = .halt (P.haltOut t h) := by
            have : R h = .halt (P.haltOut t h) := by simp [R, hsh]
            rw [this]; rfl
          rw [hR]; simp only [hsh, ↓reduceIte]
          unfold AdaptiveBatchProtocol.expectedCopiesSupply probExpect
          refine Finset.sum_eq_zero fun τ _ => by simp [AdaptiveBatchProtocol.transcriptCopies]
        · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
          have hstep_exp : ∀ (k : ℕ) (hk : k ≤ 1) (Λ : POVM (Fin N_next) (Fin k → QubitVec n)),
              (AdaptiveBatchProtocol.step k hk N_next hN_next Λ
                (fun a => (Q_next a).toAdaptiveBatch)).expectedCopiesSupply (S i) =
              (k : ℝ) + ∑ a : Fin N_next, (Λ.measure (S i k hk) a : ℝ) *
                (Q_next a).toAdaptiveBatch.expectedCopiesSupply (S i) := by
            intro k hk Λ
            unfold AdaptiveBatchProtocol.expectedCopiesSupply
            rw [probExpect, AdaptiveBatchProtocol.sum_transcript_step]
            have hper : ∀ a : Fin N_next,
                ∑ τ' : AdaptiveBatchProtocol.Transcript (Q_next a).toAdaptiveBatch,
                  ((Λ.measure (S i k hk) a : ℝ) * ((Q_next a).toAdaptiveBatch.transcriptLaw (S i) τ' : ℝ)) *
                    ((k + AdaptiveBatchProtocol.transcriptCopies τ' : ℕ) : ℝ) =
                (Λ.measure (S i k hk) a : ℝ) * (k : ℝ) +
                (Λ.measure (S i k hk) a : ℝ) * (Q_next a).toAdaptiveBatch.expectedCopiesSupply (S i) := by
              intro a; simp only [Nat.cast_add, mul_add, Finset.sum_add_distrib]
              congr 1
              · have : ∑ τ', ((Λ.measure (S i k hk) a : ℝ) *
                    ((Q_next a).toAdaptiveBatch.transcriptLaw (S i) τ' : ℝ)) * (k : ℝ) =
                    (Λ.measure (S i k hk) a : ℝ) * (k : ℝ) *
                      ∑ τ', ((Q_next a).toAdaptiveBatch.transcriptLaw (S i) τ' : ℝ) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                rw [this, ((Q_next a).toAdaptiveBatch.transcriptLaw (S i)).normalized, mul_one]
              · unfold AdaptiveBatchProtocol.expectedCopiesSupply probExpect
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            change ∑ a, ∑ τ', ((Λ.measure (S i k hk) a : ℝ) *
              ((Q_next a).toAdaptiveBatch.transcriptLaw (S i) τ' : ℝ)) *
              ((k + AdaptiveBatchProtocol.transcriptCopies τ' : ℕ) : ℝ) = _
            simp_rw [hper, Finset.sum_add_distrib, ← Finset.sum_mul,
              (Λ.measure (S i k hk)).normalized, one_mul]; rfl
          by_cases h1 : P.batchSize t h = 1
          · have hR : (R h).toAdaptiveBatch =
                .step 1 le_rfl N_next hN_next
                  (((P.povm t h).castBatch h1).pushforward (f_h h) (hf_meas h))
                  (fun a => (Q_next a).toAdaptiveBatch) := by
              dsimp only [R]; simp only [hsh, Bool.false_eq_true, ↓reduceIte, h1, ↓reduceDIte]; rfl
            have h1R : (P.batchSize t h : ℝ) = 1 := by exact_mod_cast h1
            rw [hR, hstep_exp]; rw [h1R]; simp only [Nat.cast_one]
            congr 1; refine Finset.sum_congr rfl fun a _ => ?_
            congr 1
            have hof := (P.povm t h).castBatch_pushforward_measure h1 (P.batchSize_le t h) le_rfl
              (f_h h) (hf_meas h) (S i) a
            have := congrArg ENNReal.toReal hof
            rwa [ENNReal.toReal_ofReal (prob_nonneg _ _)] at this
          · have h0 : P.batchSize t h = 0 := by have := P.batchSize_le t h; omega
            let p0 : ProbDistribution (Fin N_next) :=
              (((P.povm t h).castBatch h0).pushforward (f_h h) (hf_meas h)).measure
                (MState.uniform (d := Fin 0 → QubitVec n))
            have hR : (R h).toAdaptiveBatch =
                .step 0 (by omega) N_next hN_next (classicalCoinPOVM p0)
                  (fun a => (Q_next a).toAdaptiveBatch) := by
              have : R h = .coin N_next hN_next p0 Q_next := by simp [R, hsh, h1, p0]
              rw [this]; rfl
            have h0R : (P.batchSize t h : ℝ) = 0 := by exact_mod_cast h0
            rw [hR, hstep_exp]; rw [h0R]; simp only [Nat.cast_zero]
            congr 1; refine Finset.sum_congr rfl fun a _ => ?_
            congr 1
            rw [classicalCoinPOVM_measure]
            have huni : MState.uniform (d := Fin 0 → QubitVec n) = S i 0 (by omega) :=
              (mstate_fin0_eq_uniform (S i 0 (by omega))).symm
            change ((((P.povm t h).castBatch h0).pushforward (f_h h) (hf_meas h)).measure
              (MState.uniform (d := Fin 0 → QubitVec n)) a : ℝ) = _
            rw [huni]
            have hof := (P.povm t h).castBatch_pushforward_measure h0 (P.batchSize_le t h) (by omega)
              (f_h h) (hf_meas h) (S i) a
            have := congrArg ENNReal.toReal hof
            rwa [ENNReal.toReal_ofReal (prob_nonneg _ _)] at this
      -- Step error of `R h` vs `remEventProb` and `remExpectedCopies` is `≤ rem * δ_step`:
      have hR_err : ∀ (h : Hist P.Ω t) (i : ι),
          |p_vec h i - (P.remEventProb (S i) (E i) (rem + 1) t h).toReal| ≤ (rem : ℝ) * δ_step ∧
          c_vec h i ≤ (P.remExpectedCopies (S i) (rem + 1) t h).toReal + (rem : ℝ) * δ_step := by
        intro h i
        rw [hp_vec_eq h i, hc_vec_eq h i]
        simp only [MeasurableAdaptiveProtocol.remEventProb, MeasurableAdaptiveProtocol.remExpectedCopies]
        by_cases hsh : P.shouldHalt t h = true
        · simp only [hsh, ↓reduceIte]
          have h1 : (if P.haltOut t h ∈ E i then (1 : ENNReal) else 0).toReal =
              if P.haltOut t h ∈ E i then (1 : ℝ) else 0 := by
            by_cases hm : P.haltOut t h ∈ E i <;> simp [hm]
          rw [h1, sub_self, abs_zero]
          exact ⟨by positivity, by simp; positivity⟩
        · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
          let μ := P.stepKernel (S i) t h
          have hsum_int : ∀ (val : Fin N_next → ℝ),
              ∑ a : Fin N_next, (μ (f_h h ⁻¹' {a})).toReal * val a =
                ∫ ω, val (f_h h ω) ∂μ := by
            intro val
            have hpt_sum : ∀ ω : P.Ω t,
                val (f_h h ω) = ∑ a : Fin N_next, (f_h h ⁻¹' {a}).indicator (fun _ => val a) ω := by
              intro ω; rw [Finset.sum_eq_single (f_h h ω)]
              · simp
              · intro a _ ha; exact Set.indicator_of_notMem (by simp [ha.symm]) _
              · simp
            simp_rw [hpt_sum]
            rw [integral_finsetSum _ fun a _ =>
              (integrable_const (val a)).indicator (hf_meas h (MeasurableSet.singleton a))]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [integral_indicator_const _ (hf_meas h (MeasurableSet.singleton a)), smul_eq_mul]; rfl
          constructor
          · rw [hsum_int]
            have hrem_int :
                (∫⁻ ω, P.remEventProb (S i) (E i) rem (t + 1) (extendHist t h ω) ∂μ).toReal =
                ∫ ω, (P.remEventProb (S i) (E i) rem (t + 1) (extendHist t h ω)).toReal ∂μ := by
              have hmeas_g : Measurable (fun ω : P.Ω t =>
                  P.remEventProb (S i) (E i) rem (t + 1) (extendHist t h ω)) :=
                (P.measurable_remEventProb (S i) (hE i) rem (t + 1)).comp
                  ((measurable_extendHist t).comp (measurable_const.prodMk measurable_id))
              exact (integral_toReal hmeas_g.aemeasurable (Filter.Eventually.of_forall fun ω =>
                lt_of_le_of_lt (P.remEventProb_le_one _ _ _ _ _) ENNReal.one_lt_top)).symm
            rw [hrem_int]
            have hint1 : Integrable (fun ω : P.Ω t =>
                @probEvent _ _ ((Q_next (f_h h ω)).toAdaptiveBatch.transcriptLaw (S i))
                  (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _)) μ := by
              exact Integrable.of_bound
                (((Measurable.of_discrete (f := fun a : Fin N_next =>
                    @probEvent _ _ ((Q_next a).toAdaptiveBatch.transcriptLaw (S i))
                      (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _))).comp
                  (hf_meas h)).aestronglyMeasurable) 1
                (Filter.Eventually.of_forall fun _ => by
                  rw [Real.norm_of_nonneg (probEvent_nonneg _ _)]; exact probEvent_le_one _ _)
            have hint2 : Integrable (fun ω : P.Ω t =>
                (P.remEventProb (S i) (E i) rem (t + 1) (extendHist t h ω)).toReal) μ := by
              have hmeas_g : Measurable (fun ω : P.Ω t =>
                  (P.remEventProb (S i) (E i) rem (t + 1) (extendHist t h ω)).toReal) :=
                ENNReal.measurable_toReal.comp ((P.measurable_remEventProb (S i) (hE i) rem (t + 1)).comp
                  ((measurable_extendHist t).comp (measurable_const.prodMk measurable_id)))
              exact Integrable.of_bound hmeas_g.aestronglyMeasurable 1
                (Filter.Eventually.of_forall fun ω => by
                  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
                  calc (P.remEventProb (S i) (E i) rem (t + 1) (extendHist t h ω)).toReal
                      ≤ (1 : ENNReal).toReal := ENNReal.toReal_mono ENNReal.one_ne_top (P.remEventProb_le_one _ _ _ _ _)
                    _ = 1 := ENNReal.toReal_one)
            rw [← integral_sub hint1 hint2]
            calc |∫ ω, (@probEvent _ _ ((Q_next (f_h h ω)).toAdaptiveBatch.transcriptLaw (S i))
                    (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) -
                  (P.remEventProb (S i) (E i) rem (t + 1) (extendHist t h ω)).toReal) ∂μ|
                ≤ ∫ ω, |@probEvent _ _ ((Q_next (f_h h ω)).toAdaptiveBatch.transcriptLaw (S i))
                    (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) -
                  (P.remEventProb (S i) (E i) rem (t + 1) (extendHist t h ω)).toReal| ∂μ :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _, ((rem : ℝ) * δ_step) ∂μ :=
                  integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                    (integrable_const _) (Filter.Eventually.of_forall fun ω => (hQ_ih (extendHist t h ω) i).1)
              _ = (rem : ℝ) * δ_step := by simp [μ]
          · rw [hsum_int]
            have hrem_int :
                ((P.batchSize t h : ENNReal) +
                  ∫⁻ ω, P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω) ∂μ).toReal =
                (P.batchSize t h : ℝ) +
                  ∫ ω, (P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω)).toReal ∂μ := by
              have hfin_int : ∫⁻ ω, P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω) ∂μ ≠ ⊤ :=
                ne_top_of_le_ne_top (ENNReal.natCast_ne_top (rem * 1)) <|
                  (lintegral_mono fun ω => P.remExpectedCopies_le _ _ _ _).trans (by simp [μ, measure_univ])
              rw [ENNReal.toReal_add (ENNReal.natCast_ne_top _) hfin_int, ENNReal.toReal_natCast]
              congr 1
              have hmeas_g : Measurable (fun ω : P.Ω t =>
                  P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω)) :=
                (P.measurable_remExpectedCopies (S i) rem (t + 1)).comp
                  ((measurable_extendHist t).comp (measurable_const.prodMk measurable_id))
              exact (integral_toReal hmeas_g.aemeasurable
                (Filter.Eventually.of_forall fun ω =>
                  lt_of_le_of_lt (P.remExpectedCopies_le _ _ _ _) (ENNReal.natCast_lt_top _))).symm
            rw [hrem_int, add_assoc]
            refine add_le_add le_rfl ?_
            have hint1 : Integrable (fun ω : P.Ω t =>
                (Q_next (f_h h ω)).toAdaptiveBatch.expectedCopiesSupply (S i)) μ := by
              refine Integrable.of_bound
                (((Measurable.of_discrete (f := fun a : Fin N_next =>
                    (Q_next a).toAdaptiveBatch.expectedCopiesSupply (S i))).comp (hf_meas h)).aestronglyMeasurable)
                (rem : ℝ) (Filter.Eventually.of_forall fun ω => ?_)
              unfold AdaptiveBatchProtocol.expectedCopiesSupply
              rw [Real.norm_of_nonneg (probExpect_nonneg _ fun _ => Nat.cast_nonneg _)]
              calc probExpect ((Q_next (f_h h ω)).toAdaptiveBatch.transcriptLaw (S i))
                      (fun τ => (AdaptiveBatchProtocol.transcriptCopies τ : ℝ))
                  ≤ probExpect ((Q_next (f_h h ω)).toAdaptiveBatch.transcriptLaw (S i)) (fun _ => (rem : ℝ)) :=
                    probExpect_mono _ fun τ => by exact_mod_cast hQ_copies (f_h h ω) τ
                _ = (rem : ℝ) := probExpect_const _ _
            have hint2_base : Integrable (fun ω : P.Ω t =>
                (P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω)).toReal) μ := by
              have hmeas_g : Measurable (fun ω : P.Ω t =>
                  (P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω)).toReal) :=
                ENNReal.measurable_toReal.comp ((P.measurable_remExpectedCopies (S i) rem (t + 1)).comp
                  ((measurable_extendHist t).comp (measurable_const.prodMk measurable_id)))
              exact Integrable.of_bound hmeas_g.aestronglyMeasurable ((rem * 1 : ℕ) : ℝ)
                (Filter.Eventually.of_forall fun ω => by
                  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
                  calc (P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω)).toReal
                      ≤ (((rem * 1 : ℕ) : ENNReal)).toReal :=
                        ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (P.remExpectedCopies_le _ _ _ _)
                    _ = ((rem * 1 : ℕ) : ℝ) := ENNReal.toReal_natCast _)
            calc ∫ ω, (Q_next (f_h h ω)).toAdaptiveBatch.expectedCopiesSupply (S i) ∂μ
                ≤ ∫ ω, ((P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω)).toReal + (rem : ℝ) * δ_step) ∂μ :=
                  integral_mono hint1 (hint2_base.add (integrable_const _)) fun ω => (hQ_ih (extendHist t h ω) i).2
              _ = (∫ ω, (P.remExpectedCopies (S i) rem (t + 1) (extendHist t h ω)).toReal ∂μ) +
                    (rem : ℝ) * δ_step := by rw [integral_add hint2_base (integrable_const _)]; simp [μ]
      -- Measurability of `p_vec` and `c_vec`:
      have hcell_meas : ∀ (i : ι) (a : Fin N_next),
          Measurable (fun h : Hist P.Ω t => ((P.stepKernel (S i) t h) (f_h h ⁻¹' {a})).toReal) := by
        intro i a
        have heq : (fun h : Hist P.Ω t => (P.stepKernel (S i) t h) (f_h h ⁻¹' {a})) =
            fun h => ∫⁻ ω, (if idx_next (extendHist t h ω) = a then (1 : ENNReal) else 0)
              ∂(P.stepKernel (S i) t h) := by
          funext h
          rw [← lintegral_indicator_one (hf_meas h (MeasurableSet.singleton a))]
          refine lintegral_congr fun ω => by by_cases hω : idx_next (extendHist t h ω) = a <;> simp [f_h, hω]
        refine ENNReal.measurable_toReal.comp ?_; rw [heq]
        have hpair : Measurable (fun p : Hist P.Ω t × P.Ω t =>
            if idx_next (extendHist t p.1 p.2) = a then (1 : ENNReal) else 0) :=
          Measurable.ite ((hidx_meas.comp (measurable_extendHist t)) (MeasurableSet.singleton a))
            measurable_const measurable_const
        exact hpair.lintegral_kernel_prod_right
      have hp_meas : ∀ i : ι, Measurable (fun h : Hist P.Ω t => p_vec h i) := by
        intro i
        have hrew : (fun h : Hist P.Ω t => p_vec h i) = fun h =>
            if P.shouldHalt t h then (if P.haltOut t h ∈ E i then (1 : ℝ) else 0)
            else ∑ a : Fin N_next, ((P.stepKernel (S i) t h) (f_h h ⁻¹' {a})).toReal *
              @probEvent _ _ ((Q_next a).toAdaptiveBatch.transcriptLaw (S i))
                (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) :=
          funext fun h => hp_vec_eq h i
        rw [hrew]
        exact Measurable.ite ((P.measurable_shouldHalt t) (MeasurableSet.singleton true))
          (Measurable.ite ((P.measurable_haltOut t) (hE i)) measurable_const measurable_const)
          (Finset.measurable_sum Finset.univ fun a _ => (hcell_meas i a).mul measurable_const)
      have hc_meas : ∀ i : ι, Measurable (fun h : Hist P.Ω t => c_vec h i) := by
        intro i
        have hrew : (fun h : Hist P.Ω t => c_vec h i) = fun h =>
            if P.shouldHalt t h then (0 : ℝ)
            else (P.batchSize t h : ℝ) +
              ∑ a : Fin N_next, ((P.stepKernel (S i) t h) (f_h h ⁻¹' {a})).toReal *
                (Q_next a).toAdaptiveBatch.expectedCopiesSupply (S i) :=
          funext fun h => hc_vec_eq h i
        rw [hrew]
        exact Measurable.ite ((P.measurable_shouldHalt t) (MeasurableSet.singleton true))
          measurable_const
          ((measurable_from_top.comp (P.measurable_batchSize t)).add
            (Finset.measurable_sum Finset.univ fun a _ => (hcell_meas i a).mul measurable_const))
      -- Quantize `(p_vec h, c_vec h)` into a finite grid `G`:
      let K_p : ℕ := Nat.ceil (1 / δ_step)
      let K_c : ℕ := Nat.ceil (((rem + 1 : ℕ) : ℝ) / δ_step)
      let G := (ι → Fin (K_p + 1)) × (ι → Fin (K_c + 1))
      let eG : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
      have hcard : 0 < Fintype.card G :=
        Fintype.card_pos_iff.mpr ⟨(fun _ => ⟨0, Nat.succ_pos _⟩, fun _ => ⟨0, Nat.succ_pos _⟩)⟩
      let gridOf (h : Hist P.Ω t) : G :=
        (fun i => ⟨min K_p (Nat.floor (p_vec h i / δ_step)), Nat.lt_succ_of_le (min_le_left _ _)⟩,
         fun i => ⟨min K_c (Nat.floor (c_vec h i / δ_step)), Nat.lt_succ_of_le (min_le_left _ _)⟩)
      have hgrid_meas : Measurable gridOf := by
        refine (measurable_pi_iff.mpr fun i => ?_).prodMk (measurable_pi_iff.mpr fun i => ?_)
        · exact (Measurable.of_discrete (f := fun m : ℕ =>
              (⟨min K_p m, Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (K_p + 1)))).comp
            (measurable_natFloor_local.comp ((hp_meas i).div_const δ_step))
        · exact (Measurable.of_discrete (f := fun m : ℕ =>
              (⟨min K_c m, Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (K_c + 1)))).comp
            (measurable_natFloor_local.comp ((hc_meas i).div_const δ_step))
      let Q_cell (g : G) : CompleteGroupProtocol n spin H Out :=
        if hex : ∃ h : Hist P.Ω t, gridOf h = g then R (Classical.choose hex) else .halt P.defaultOut
      let Q : Fin (Fintype.card G) → CompleteGroupProtocol n spin H Out := fun a => Q_cell (eG.symm a)
      let idx : Hist P.Ω t → Fin (Fintype.card G) := fun h => eG (gridOf h)
      refine ⟨Fintype.card G, hcard, Q, idx, Measurable.of_discrete.comp hgrid_meas, ?_, ?_⟩
      · intro a τ
        by_cases hex : ∃ h : Hist P.Ω t, gridOf h = eG.symm a
        · have hQa : (Q a).toAdaptiveBatch = (R (Classical.choose hex)).toAdaptiveBatch := by
            have : Q a = R (Classical.choose hex) := by simp [Q, Q_cell, hex]
            rw [this]
          revert τ; rw [hQa]; exact hR_copies _
        · have hQa : (Q a).toAdaptiveBatch = .halt P.defaultOut := by
            have : Q a = .halt P.defaultOut := by simp [Q, Q_cell, hex]
            rw [this]; rfl
          revert τ; rw [hQa]; intro τ; simp [AdaptiveBatchProtocol.transcriptCopies]
      · intro h i
        have hex : ∃ h' : Hist P.Ω t, gridOf h' = gridOf h := ⟨h, rfl⟩
        let h' := Classical.choose hex
        have hgrid_eq : gridOf h' = gridOf h := Classical.choose_spec hex
        have hQ_eq : Q (idx h) = R h' := by
          simp only [Q, idx, eG.symm_apply_apply, Q_cell, hex, ↓reduceDIte, h']
        rw [hQ_eq]
        have hp_q : min K_p (Nat.floor (p_vec h' i / δ_step)) =
            min K_p (Nat.floor (p_vec h i / δ_step)) :=
          congrArg Fin.val (congrFun (congrArg Prod.fst hgrid_eq) i)
        have hc_q : min K_c (Nat.floor (c_vec h' i / δ_step)) =
            min K_c (Nat.floor (c_vec h i / δ_step)) :=
          congrArg Fin.val (congrFun (congrArg Prod.snd hgrid_eq) i)
        have hKp_bd : ∀ u : Hist P.Ω t, p_vec u i ≤ (K_p : ℝ) * δ_step := fun u =>
          (probEvent_le_one _ _).trans ((div_le_iff₀ hδ).mp (Nat.le_ceil _))
        have hKc_bd : ∀ u : Hist P.Ω t, c_vec u i ≤ (K_c : ℝ) * δ_step := fun u => by
          have h1 : c_vec u i ≤ ((rem + 1 : ℕ) : ℝ) := by
            unfold c_vec AdaptiveBatchProtocol.expectedCopiesSupply
            calc probExpect ((R u).toAdaptiveBatch.transcriptLaw (S i))
                    (fun τ => (AdaptiveBatchProtocol.transcriptCopies τ : ℝ))
                ≤ probExpect ((R u).toAdaptiveBatch.transcriptLaw (S i)) (fun _ => ((rem + 1 : ℕ) : ℝ)) :=
                  probExpect_mono _ fun τ => by exact_mod_cast hR_copies u τ
              _ = ((rem + 1 : ℕ) : ℝ) := probExpect_const _ _
          exact h1.trans ((div_le_iff₀ hδ).mp (Nat.le_ceil _))
        have hp_diff : |p_vec h' i - p_vec h i| ≤ δ_step :=
          abs_sub_le_of_quant_eq_local hδ (probEvent_nonneg _ _) (probEvent_nonneg _ _)
            (hKp_bd h') (hKp_bd h) hp_q
        have hc_diff : |c_vec h' i - c_vec h i| ≤ δ_step :=
          abs_sub_le_of_quant_eq_local hδ (probExpect_nonneg _ fun _ => Nat.cast_nonneg _)
            (probExpect_nonneg _ fun _ => Nat.cast_nonneg _) (hKc_bd h') (hKc_bd h) hc_q
        have herr := hR_err h i
        constructor
        · change |p_vec h' i - (P.remEventProb (S i) (E i) (rem + 1) t h).toReal| ≤ _
          have htri := abs_sub_le (p_vec h' i) (p_vec h i)
            (P.remEventProb (S i) (E i) (rem + 1) t h).toReal
          push_cast; linarith
        · change c_vec h' i ≤ _
          have hc_le : c_vec h' i ≤ c_vec h i + δ_step := by linarith [(abs_le.mp hc_diff).2]
          push_cast; linarith

/-- **Master Structure-Preserving Complete-Group Measurable-to-Finite Transfer (`QUBIT`):**
    Approximates ANY almost-surely terminating `IsMeasurableCompleteGroupProtocol spin H P` with
    finite expected copies on a finite supply family `S : ι → BatchSupply (QubitVec n) 1` by a
    genuine FINITE `CompleteGroupProtocol n spin H Out` within any `η > 0` in both decision-event
    probabilities and expected copies! -/
theorem measurable_completeGroup_to_finite_transfer {n : ℕ} {spin : Fin n → Bool}
    {H : PauliObjective n} {Out : Type} [MeasurableSpace Out]
    (P : MeasurableAdaptiveProtocol (QubitVec n) Out 1)
    (hCG : IsMeasurableCompleteGroupProtocol spin H P)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : ι → AdaptiveBatchProtocol.BatchSupply (QubitVec n) 1)
    (E : ι → Set Out) (hE : ∀ i, MeasurableSet (E i))
    (hterm : ∀ i, P.terminatesAS (S i))
    (hfin : ∀ i, P.hasFiniteCopies (S i))
    {η : ℝ} (hη : 0 < η) :
    ∃ Q_fin : CompleteGroupProtocol n spin H Out,
      ∀ i : ι,
        |@probEvent _ _ (Q_fin.toAdaptiveBatch.transcriptLaw (S i))
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) -
          P.eventProb (S i) (E i)| ≤ η ∧
        Q_fin.toAdaptiveBatch.expectedCopiesSupply (S i) ≤ P.expectedCopiesSupply (S i) + η := by
  classical
  have hT_each : ∀ i : ι, ∃ T : ℕ,
      (P.pathMeasure (S i) {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))}).toReal ≤ η / 2 := by
    intro i
    have hsup : ⨆ T : ℕ, P.pathMeasure (S i) {ω | P.stoppingTime ω ≤ (T : ℕ∞)} = 1 := by
      have hmono : Monotone (fun T : ℕ => ({ω : Path P.Ω | P.stoppingTime ω ≤ (T : ℕ∞)} : Set (Path P.Ω))) :=
        fun _ _ hT _ h => Set.mem_ofPred.mpr (le_trans (Set.mem_ofPred.mp h) (Nat.cast_le.mpr hT))
      rw [← hmono.measure_iUnion, ← P.haltSet_eq_iUnion]
      exact hterm i
    have hlt : ENNReal.ofReal (1 - η / 2) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by linarith)
    rw [← hsup, lt_iSup_iff] at hlt
    rcases hlt with ⟨T, hT⟩
    refine ⟨T, ?_⟩
    have hcompl :
        P.pathMeasure (S i) {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))} +
          P.pathMeasure (S i) {ω | P.stoppingTime ω ≤ (T : ℕ∞)} = 1 := by
      have := measure_add_measure_compl (P.measurableSet_halt_le T) (μ := P.pathMeasure (S i))
      rw [measure_univ] at this; rwa [add_comm] at this
    have hsum :
        (P.pathMeasure (S i) {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))}).toReal +
          (P.pathMeasure (S i) {ω | P.stoppingTime ω ≤ (T : ℕ∞)}).toReal = 1 := by
      have := congrArg ENNReal.toReal hcompl
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
    have hge : 1 - η / 2 ≤ (P.pathMeasure (S i) {ω | P.stoppingTime ω ≤ (T : ℕ∞)}).toReal := by
      by_cases h1 : 1 - η / 2 ≤ 0
      · exact h1.trans ENNReal.toReal_nonneg
      · push Not at h1
        have := ENNReal.toReal_mono (measure_ne_top _ _) hT.le
        rwa [ENNReal.toReal_ofReal h1.le] at this
    linarith
  choose T_i hT_i using hT_each
  let T : ℕ := Finset.univ.sup T_i
  have hT_all : ∀ i : ι,
      (P.pathMeasure (S i) {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))}).toReal ≤ η / 2 := by
    intro i
    have hle : T_i i ≤ T := Finset.le_sup (f := T_i) (Finset.mem_univ i)
    have hsub : {ω : Path P.Ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))} ⊆
        {ω : Path P.Ω | ¬ (P.stoppingTime ω ≤ (T_i i : ℕ∞))} :=
      fun ω h h1 => h (h1.trans (Nat.cast_le.mpr hle))
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans (hT_i i)
  let δ_step : ℝ := η / (2 * ((T : ℝ) + 1))
  have hδ : 0 < δ_step := by positivity
  rcases completeGroup_finite_catalog_approx P hCG S E hE hδ T 0 with ⟨N, hN, Q, idx, _, _, hQ⟩
  refine ⟨Q (idx (rootHist P.Ω)), fun i => ?_⟩
  rcases hQ (rootHist P.Ω) i with ⟨hp, hc⟩
  have hTδ : (T : ℝ) * δ_step ≤ η / 2 := by
    dsimp only [δ_step]
    have hpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have htail := P.remEventProb_zero_sub_le (S i) (hE i) (hterm i) T
  have hcop := P.remExpectedCopies_zero_le (S i) (hfin i) T
  constructor
  · have htri := abs_sub_le
      (@probEvent _ _ ((Q (idx (rootHist P.Ω))).toAdaptiveBatch.transcriptLaw (S i))
          (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _))
      (P.remEventProb (S i) (E i) T 0 (rootHist P.Ω)).toReal
      (P.eventProb (S i) (E i))
    linarith [htri, hp, htail, hT_all i, hTδ]
  · linarith [hc, hcop, hTδ]


end QubitPoolMeasurableClosures

end WUP.LowerBounds
