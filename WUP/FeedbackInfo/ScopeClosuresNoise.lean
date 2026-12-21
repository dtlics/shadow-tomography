import WUP.FeedbackInfo.ScopeClosuresCore
import WUP.FeedbackInfo.Noise

/-!
# Measurable Feedback Information Bound — Lemma D.1 (`WUP.FeedbackInfo.ScopeClosuresNoise`)

Closes `PUBLIC` Part B (Lemma D.1, `sec_information.tex:88–184`) by lifting
`ReplayStepSpec`, `StopPrefix`, `prefixAvg`, `rowReplayOp`, `lem_feedback_noise`, and
`feedback_martingale_remainder` from finite `[Fintype Ω]` / `[Fintype Stop]` / constant `T_op`
to:
- arbitrary measurable probability spaces `(Ω, [MeasurableSpace Ω], pub : Measure Ω, [IsProbabilityMeasure pub])`,
- arbitrary measurable stop spaces `(Stop, [MeasurableSpace Stop], q : Measure Stop, [IsProbabilityMeasure q])`,
- arbitrary measurable integrable stop-dependent Hermitian tests `T_op : Stop → HermitianMat d ℂ`
  (zero continuity hypotheses on `τ` or `T_op`).

Exports:
1. `probDistMeasure`, `probDistMeasure_isProb`, `integral_probDistMeasure`,
   `integrable_probDistMeasure` (exact embedding of any finite `ProbDistribution` into a
   genuine `IsProbabilityMeasure` on `MeasurableSpace ⊤`).
2. `MeasReplayStepSpec`, `MeasStopPrefix`, `measPrefixMeasure`, `measPrefixState`,
   `measPrefixAvg`, `measSlotStop`, `measPrefixTake`, measure-preserving projections &
   cross-slot independence (`measPrefixAvg_slotFun`, `measPrefixAvg_slotPair_mul`).
3. `measStepAvg_field_young_bound`, `measStepAvg_holevo_gain_bound`,
   `measStepAvg_target_update_sq` (supporting stop-dependent measurable `T_op`),
   `measRowReplayOp`, `measRowReplayOp_mean_and_second_moment`.
4. `lem_feedback_noise_measurable`: full Lemma D.1 on general measurable public & stop
   probability spaces with measurable stop-dependent Hermitian tests.
5. `feedback_martingale_remainder_measurable`: martingale remainder bound on arbitrary
   measurable probability spaces `(Ω, μ)`.
-/

noncomputable section

namespace WUP.FeedbackInfo

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

/-! ## Section 1: Finite `ProbDistribution` as a Genuine `IsProbabilityMeasure` -/

section ProbDistMeasure

/-- Exact Borel/discrete measure on `MeasurableSpace ⊤` induced by a finite `ProbDistribution`. -/
def probDistMeasure {α : Type} [Fintype α] (p : ProbDistribution α) :
    @Measure α ⊤ :=
  letI : MeasurableSpace α := ⊤
  ∑ a : α, ENNReal.ofReal (p a : ℝ) • Measure.dirac a

lemma probDistMeasure_isProb {α : Type} [Fintype α] (p : ProbDistribution α) :
    @IsProbabilityMeasure α ⊤ (probDistMeasure p) := by
  let : MeasurableSpace α := ⊤
  refine ⟨?_⟩
  unfold probDistMeasure
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => prob_nonneg p a)]
  have h1 : ∑ a : α, (p a : ℝ) = 1 := by exact_mod_cast p.normalized
  rw [h1, ENNReal.ofReal_one]

lemma integrable_probDistMeasure {α : Type} [Fintype α] (p : ProbDistribution α) (f : α → ℝ) :
    letI : MeasurableSpace α := ⊤
    Integrable f (probDistMeasure p) := by
  let : MeasurableSpace α := ⊤
  have : IsProbabilityMeasure (probDistMeasure p) := probDistMeasure_isProb p
  have hmeas : Measurable f := fun _ _ => trivial
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ a : α, ‖f a‖ ≤ B := by
    by_cases hne : (Finset.univ : Finset α).Nonempty
    · refine ⟨Finset.univ.sup' hne (fun a => ‖f a‖), fun a => Finset.le_sup' (fun x => ‖f x‖) (Finset.mem_univ a)⟩
    · refine ⟨0, fun a => absurd ⟨a, Finset.mem_univ a⟩ hne⟩
  exact Integrable.of_bound hmeas.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

lemma integral_probDistMeasure {α : Type} [Fintype α] (p : ProbDistribution α) (f : α → ℝ) :
    letI : MeasurableSpace α := ⊤
    ∫ a, f a ∂(probDistMeasure p) = ∑ a : α, (p a : ℝ) * f a := by
  let : MeasurableSpace α := ⊤
  unfold probDistMeasure
  have hmeas : Measurable f := fun _ _ => trivial
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ a : α, ‖f a‖ ≤ B := by
    by_cases hne : (Finset.univ : Finset α).Nonempty
    · refine ⟨Finset.univ.sup' hne (fun a => ‖f a‖), fun a => Finset.le_sup' (fun x => ‖f x‖) (Finset.mem_univ a)⟩
    · refine ⟨0, fun a => absurd ⟨a, Finset.mem_univ a⟩ hne⟩
  have hint : ∀ a ∈ (Finset.univ : Finset α),
      Integrable f (ENNReal.ofReal (p a : ℝ) • Measure.dirac a) := fun a _ =>
    (Integrable.of_bound hmeas.aestronglyMeasurable B (Filter.Eventually.of_forall hB)).smul_measure
      ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_smul_measure, integral_dirac' _ _ hmeas.stronglyMeasurable,
    ENNReal.toReal_ofReal (prob_nonneg p a), smul_eq_mul]

end ProbDistMeasure

/-! ## Section 2: General Measurable Replay Steps (`MeasReplayStepSpec`) & Product Stop Measure -/

/-- General measurable single replay step in Lemma D.1:
    either Option (i) (uniform-stop Hamiltonian evolution on `(Ioc 0 1, volume.restrict (Ioc 0 1))`)
    or Option (ii) (arbitrary measurable probability stop space `(Stop, instMeas, q, hq)` with
    measurable state family `τ`). -/
inductive MeasReplayStepSpec (k m : ℕ) (d : Type) [Fintype d] [DecidableEq d] where
  | field (σ₀ : MState d) (H₀ : HermitianMat d ℂ) (lam : ℝ)
          (x : Fin m → SignVec k → ℝ) (T_op : Fin m → HermitianMat d ℂ)
          (α : SignVec k → ℝ)
  | holevo (Stop : Type) (instMeas : MeasurableSpace Stop)
           (q : @Measure Stop instMeas) (hq : @IsProbabilityMeasure Stop instMeas q)
           (τ : Stop → SignVec k → MState d)
           (hτ_meas : ∀ s a b, @Measurable Stop ℂ instMeas _ (fun t => (τ t s).m a b))

namespace MeasReplayStepSpec

variable {k m : ℕ} {d : Type} [Fintype d] [DecidableEq d]

/-- Stop-parameter space for one measurable replay step. -/
@[reducible] def StopType : MeasReplayStepSpec k m d → Type
  | .field _ _ _ _ _ _ => ℝ
  | .holevo Stop _ _ _ _ _ => Stop

/-- Measurable space instance on `StopType`. -/
instance instMeasStopType (spec : MeasReplayStepSpec k m d) : MeasurableSpace spec.StopType :=
  match spec with
  | .field _ _ _ _ _ _ => inferInstanceAs (MeasurableSpace ℝ)
  | .holevo _ instMeas _ _ _ _ => instMeas

/-- Probability measure on `StopType` (`volume.restrict (Ioc 0 1)` for `.field`, `q` for `.holevo`). -/
def stopMeasure : (spec : MeasReplayStepSpec k m d) → Measure spec.StopType
  | .field _ _ _ _ _ _ => volume.restrict (Ioc (0 : ℝ) 1)
  | .holevo _ _ q _ _ _ => q

/-- Every `MeasReplayStepSpec` carries a genuine `IsProbabilityMeasure`. -/
instance instProbStopMeasure (spec : MeasReplayStepSpec k m d) :
    IsProbabilityMeasure spec.stopMeasure := by
  cases spec with
  | field _ _ _ _ _ _ => exact ⟨by simp [stopMeasure, Real.volume_Ioc]⟩
  | holevo _ _ _ hq _ _ => exact hq

/-- Every `MeasReplayStepSpec` has a nonempty stop space (since its stop measure is a probability measure). -/
instance instNonemptyStopType (spec : MeasReplayStepSpec k m d) : Nonempty spec.StopType := by
  by_contra h
  have hemp : (Set.univ : Set spec.StopType) = ∅ := by ext x; exact absurd ⟨x⟩ h
  have h1 : spec.stopMeasure Set.univ = 1 := IsProbabilityMeasure.measure_univ
  rw [hemp, measure_empty] at h1
  exact zero_ne_one h1

/-- Replay state at stop `t` and sign vector `s`. -/
def stateAt : (spec : MeasReplayStepSpec k m d) → spec.StopType → SignVec k → MState d
  | .field σ₀ H₀ lam x T_op α, t, s =>
      evolveState (ReplayStepSpec.fieldH σ₀ H₀ lam x T_op α s) t σ₀
  | .holevo _ _ _ _ τ _, t, s => τ t s

/-- Predicate distinguishing `.holevo` steps from `.field` steps. -/
def isHolevo : MeasReplayStepSpec k m d → Prop
  | .field _ _ _ _ _ _ => False
  | .holevo _ _ _ _ _ _ => True

/-- Entrywise measurability of `stateAt` for any `MeasReplayStepSpec`. -/
lemma stateAt_meas (spec : MeasReplayStepSpec k m d) (s : SignVec k) (a b : d) :
    Measurable (fun t : spec.StopType => (spec.stateAt t s).m a b) := by
  cases spec with
  | field σ₀ H₀ lam x T_op α =>
    have hcont : Continuous (fun t : ℝ =>
        (evolveState (ReplayStepSpec.fieldH σ₀ H₀ lam x T_op α s) t σ₀).m) := by
      have heq : (fun t : ℝ =>
          (evolveState (ReplayStepSpec.fieldH σ₀ H₀ lam x T_op α s) t σ₀).m) =
          fun t => unitaryEvol (ReplayStepSpec.fieldH σ₀ H₀ lam x T_op α s) t * σ₀.m *
            (unitaryEvol (ReplayStepSpec.fieldH σ₀ H₀ lam x T_op α s) t)ᴴ :=
        funext fun t => evolveState_mat _ t σ₀
      rw [heq]
      have hU := continuous_unitaryEvol_entrywise (ReplayStepSpec.fieldH σ₀ H₀ lam x T_op α s)
      have hUH : Continuous (fun t =>
          (unitaryEvol (ReplayStepSpec.fieldH σ₀ H₀ lam x T_op α s) t)ᴴ) :=
        continuous_pi fun i => continuous_pi fun j =>
          Complex.continuous_conj.comp ((continuous_apply i).comp ((continuous_apply j).comp hU))
      exact continuousOn_univ.mp (continuousOn_matrix_mul'
        (continuousOn_matrix_mul' hU.continuousOn continuousOn_const) hUH.continuousOn)
    exact ((continuous_apply b).comp ((continuous_apply a).comp hcont)).measurable
  | holevo _ _ _ _ _ hτ_meas => exact hτ_meas s a b

/-- Unified single-step expectation as Bochner integral over `spec.stopMeasure`. -/
def stepAvg (spec : MeasReplayStepSpec k m d) (f : spec.StopType → ℝ) : ℝ :=
  ∫ t, f t ∂spec.stopMeasure

lemma stepAvg_const (spec : MeasReplayStepSpec k m d) (c : ℝ) :
    spec.stepAvg (fun _ => c) = c := by
  unfold stepAvg
  rw [integral_const, probReal_univ, one_smul]

lemma stepAvg_smul (spec : MeasReplayStepSpec k m d) (c : ℝ) (f : spec.StopType → ℝ) :
    spec.stepAvg (fun t => c * f t) = c * spec.stepAvg f :=
  integral_const_mul c f

lemma stepAvg_add (spec : MeasReplayStepSpec k m d) {f g : spec.StopType → ℝ}
    (hf : Integrable f spec.stopMeasure) (hg : Integrable g spec.stopMeasure) :
    spec.stepAvg (fun t => f t + g t) = spec.stepAvg f + spec.stepAvg g :=
  integral_add hf hg

lemma stepAvg_sub (spec : MeasReplayStepSpec k m d) {f g : spec.StopType → ℝ}
    (hf : Integrable f spec.stopMeasure) (hg : Integrable g spec.stopMeasure) :
    spec.stepAvg (fun t => f t - g t) = spec.stepAvg f - spec.stepAvg g :=
  integral_sub hf hg

lemma stepAvg_finsetSum {ι : Type} (spec : MeasReplayStepSpec k m d) (s : Finset ι)
    (f : ι → spec.StopType → ℝ) (hf : ∀ i ∈ s, Integrable (f i) spec.stopMeasure) :
    spec.stepAvg (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, spec.stepAvg (f i) :=
  integral_finsetSum s hf

lemma stepAvg_mono (spec : MeasReplayStepSpec k m d) {f g : spec.StopType → ℝ}
    (hf : Integrable f spec.stopMeasure) (hg : Integrable g spec.stopMeasure)
    (hfg : ∀ t, f t ≤ g t) :
    spec.stepAvg f ≤ spec.stepAvg g :=
  integral_mono hf hg hfg

lemma stepAvg_nonneg (spec : MeasReplayStepSpec k m d) {f : spec.StopType → ℝ}
    (hnn : ∀ t, 0 ≤ f t) :
    0 ≤ spec.stepAvg f :=
  integral_nonneg hnn

lemma stepAvg_field_eq_interval (σ₀ : MState d) (H₀ : HermitianMat d ℂ) (lam : ℝ)
    (x : Fin m → SignVec k → ℝ) (T_op : Fin m → HermitianMat d ℂ) (α : SignVec k → ℝ)
    (f : ℝ → ℝ) :
    (MeasReplayStepSpec.field σ₀ H₀ lam x T_op α).stepAvg f = ∫ t in (0 : ℝ)..1, f t := by
  unfold stepAvg stopMeasure
  exact (intervalIntegral.integral_of_le zero_le_one).symm

end MeasReplayStepSpec

/-- Embed any finite-stop `ReplayStepSpec` into a `MeasReplayStepSpec` with identical `stepAvg`. -/
def ReplayStepSpec.toMeas {k m : ℕ} {d : Type} [Fintype d] [DecidableEq d] :
    ReplayStepSpec k m d → MeasReplayStepSpec k m d
  | .field σ₀ H₀ lam x T_op α => MeasReplayStepSpec.field σ₀ H₀ lam x T_op α
  | .holevo Stop instFin q τ =>
      letI := instFin
      MeasReplayStepSpec.holevo Stop ⊤ (probDistMeasure q) (probDistMeasure_isProb q)
        τ (fun _ _ _ _ _ => trivial)

/-! ### Product Stop Prefix Space & Measure-Preserving Projections -/

/-- Prefix of measurable replay stops for steps `0, ..., r - 1`. -/
def MeasStopPrefix {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) : ℕ → Type
  | 0 => Unit
  | r + 1 => MeasStopPrefix specs r × (specs r).StopType

instance instMeasStopPrefix {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) : ∀ r, MeasurableSpace (MeasStopPrefix specs r)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | r + 1 =>
      letI := instMeasStopPrefix specs r
      inferInstanceAs (MeasurableSpace (MeasStopPrefix specs r × (specs r).StopType))

/-- Product probability measure on `MeasStopPrefix specs r`. -/
def measPrefixMeasure {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) : ∀ r, Measure (MeasStopPrefix specs r)
  | 0 => Measure.dirac ()
  | r + 1 => (measPrefixMeasure specs r).prod (specs r).stopMeasure

instance instProbMeasPrefixMeasure {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) :
    ∀ r, IsProbabilityMeasure (measPrefixMeasure specs r)
  | 0 => Measure.dirac.isProbabilityMeasure
  | r + 1 =>
      letI := instProbMeasPrefixMeasure specs r
      Measure.prod.instIsProbabilityMeasure (measPrefixMeasure specs r) (specs r).stopMeasure

/-- Product replay state of the first `r` measurable replays at stop prefix `tp` and signs `s`. -/
def measPrefixState {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) :
    ∀ r, MeasStopPrefix specs r → SignVec k → MState (ReplayReg d r)
  | 0 => fun _ _ => unitMState
  | r + 1 => fun tp s => measPrefixState specs r tp.1 s ⊗ᴹ (specs r).stateAt tp.2 s

/-- Unified expectation over `MeasStopPrefix specs r` as Bochner integral over `measPrefixMeasure`. -/
def measPrefixAvg {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) (r : ℕ) (f : MeasStopPrefix specs r → ℝ) : ℝ :=
  ∫ tp, f tp ∂(measPrefixMeasure specs r)

/-- Extract stop `j < r` from a measurable stop prefix `tp : MeasStopPrefix specs r`. -/
def measSlotStop {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) (j : ℕ) :
    ∀ r, j < r → MeasStopPrefix specs r → (specs j).StopType
  | 0, hj, _ => absurd hj (Nat.not_lt_zero j)
  | r + 1, hj, tp =>
      if h : j = r then h ▸ tp.2
      else measSlotStop specs j r (by omega) tp.1

/-- Slot `j` replay state extracted from a measurable stop prefix `tp`. -/
def measSlotStateAt {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) {r : ℕ} (tp : MeasStopPrefix specs r) (j : ℕ) :
    SignVec k → MState (d j) :=
  if hj : j < r then (specs j).stateAt (measSlotStop specs j r hj tp) else
    (specs j).stateAt (Classical.arbitrary (specs j).StopType)

/-- Truncate a length-`r` measurable stop prefix to length `m ≤ r`. -/
def measPrefixTake {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) (n : ℕ) :
    ∀ {r}, n ≤ r → MeasStopPrefix specs r → MeasStopPrefix specs n
  | 0, hn, tp => by
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      subst hn0; exact tp
  | r + 1, hn, tp =>
      if h : n = r + 1 then h ▸ tp
      else measPrefixTake specs n (by omega) tp.1

lemma measPrefixTake_self {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) (r : ℕ) (tp : MeasStopPrefix specs r) :
    measPrefixTake specs r le_rfl tp = tp := by
  cases r with
  | zero => rfl
  | succ r => simp [measPrefixTake]

lemma measPrefixTake_succ {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) (j : ℕ) {r : ℕ} (hj : j < r)
    (tp : MeasStopPrefix specs r) :
    measPrefixTake specs (j + 1) hj tp =
      (measPrefixTake specs j (Nat.le_of_lt hj) tp, measSlotStop specs j r hj tp) := by
  induction r with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ r ih =>
    by_cases h : j = r
    · subst h
      have hne : j ≠ j + 1 := Nat.ne_of_lt (Nat.lt_succ_self j)
      simp only [measPrefixTake, measSlotStop, hne, ↓reduceDIte, measPrefixTake_self]
      rfl
    · have hlt : j < r := by omega
      have hne1 : j + 1 ≠ r + 1 := by omega
      have hne0 : j ≠ r + 1 := by omega
      simp only [measPrefixTake, measSlotStop, hne1, hne0, h, ↓reduceDIte]
      exact ih hlt tp.1

lemma replayPrefix_measSlotStateAt {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) {r : ℕ} (tp : MeasStopPrefix specs r) :
    ∀ n (hn : n ≤ r) (s : SignVec k),
      replayPrefix (measSlotStateAt specs tp) n s =
        measPrefixState specs n (measPrefixTake specs n hn tp) s
  | 0, _, _ => rfl
  | n + 1, hn, s => by
    change replayPrefix (measSlotStateAt specs tp) n s ⊗ᴹ measSlotStateAt specs tp n s =
      measPrefixState specs n (measPrefixTake specs (n + 1) hn tp).1 s ⊗ᴹ
        (specs n).stateAt (measPrefixTake specs (n + 1) hn tp).2 s
    rw [replayPrefix_measSlotStateAt specs tp n (Nat.le_of_lt hn) s,
      measPrefixTake_succ specs n hn tp]
    have hlt : n < r := Nat.lt_of_succ_le hn
    simp only [measSlotStateAt, hlt, ↓reduceDIte]

lemma replayGamma_measSlotStateAt {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (p : ProbDistribution (SignVec k)) (specs : ∀ j, MeasReplayStepSpec k m (d j))
    {r : ℕ} (tp : MeasStopPrefix specs r) (j : ℕ) (hj : j < r) (x : SignVec k → ℝ) :
    replayGamma p (measSlotStateAt specs tp) j x =
      replayGain p (measPrefixState specs j (measPrefixTake specs j (Nat.le_of_lt hj) tp))
        ((specs j).stateAt (measSlotStop specs j r hj tp)) x := by
  unfold replayGamma
  have h1 : replayPrefix (measSlotStateAt specs tp) j =
      measPrefixState specs j (measPrefixTake specs j (Nat.le_of_lt hj) tp) :=
    funext fun s => replayPrefix_measSlotStateAt specs tp j (Nat.le_of_lt hj) s
  have h2 : measSlotStateAt specs tp j = (specs j).stateAt (measSlotStop specs j r hj tp) := by
    funext s; simp [measSlotStateAt, hj]
  rw [h1, h2]

lemma measPrefixState_meas {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) :
    ∀ r (s : SignVec k) (a b : ReplayReg d r),
      Measurable (fun tp : MeasStopPrefix specs r => (measPrefixState specs r tp s).m a b)
  | 0, _, _, _ => measurable_const
  | r + 1, s, a, b => by
    change Measurable (fun tp : MeasStopPrefix specs r × (specs r).StopType =>
      (measPrefixState specs r tp.1 s).m a.1 b.1 * ((specs r).stateAt tp.2 s).m a.2 b.2)
    exact ((measPrefixState_meas specs r s a.1 b.1).comp measurable_fst).mul
      (((specs r).stateAt_meas s a.2 b.2).comp measurable_snd)

lemma measPrefixTake_measurePreserving {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) (n : ℕ) :
    ∀ {r} (hn : n ≤ r),
      MeasurePreserving (measPrefixTake specs n hn)
        (measPrefixMeasure specs r) (measPrefixMeasure specs n)
  | 0, hn => by
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      subst hn0
      exact MeasurePreserving.id _
  | r + 1, hn => by
      by_cases h : n = r + 1
      · subst h
        have heq : measPrefixTake specs (r + 1) hn = id := funext (measPrefixTake_self specs (r + 1))
        rw [heq]; exact MeasurePreserving.id _
      · have heq : measPrefixTake specs n hn =
            measPrefixTake specs n (by omega) ∘ Prod.fst := funext fun tp => by
          simp only [measPrefixTake, h, ↓reduceDIte]; rfl
        rw [heq]
        exact (measPrefixTake_measurePreserving specs n (by omega)).comp measurePreserving_fst

lemma measSlotStop_measurePreserving {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) (j : ℕ) :
    ∀ r (hj : j < r),
      MeasurePreserving (measSlotStop specs j r hj)
        (measPrefixMeasure specs r) (specs j).stopMeasure
  | 0, hj => absurd hj (Nat.not_lt_zero j)
  | r + 1, hj => by
      by_cases h : j = r
      · subst h
        have heq : measSlotStop specs j (j + 1) hj = Prod.snd := funext fun tp => by
          simp [measSlotStop]
        rw [heq]; exact measurePreserving_snd
      · have heq : measSlotStop specs j (r + 1) hj =
            measSlotStop specs j r (by omega) ∘ Prod.fst := funext fun tp => by
          simp only [measSlotStop, h, ↓reduceDIte]; rfl
        rw [heq]
        exact (measSlotStop_measurePreserving specs j r (by omega)).comp measurePreserving_fst

lemma measSlotPair_measurePreserving {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    ∀ r (h₁ : j₁ < r) (h₂ : j₂ < r),
      MeasurePreserving
        (fun tp : MeasStopPrefix specs r =>
          (measSlotStop specs j₁ r h₁ tp, measSlotStop specs j₂ r h₂ tp))
        (measPrefixMeasure specs r)
        ((specs j₁).stopMeasure.prod (specs j₂).stopMeasure)
  | 0, h₁, _ => absurd h₁ (Nat.not_lt_zero j₁)
  | r + 1, h₁, h₂ => by
      by_cases heq1 : j₁ = r
      · subst heq1
        have hlt2 : j₂ < j₁ := by omega
        have hfun : (fun tp : MeasStopPrefix specs (j₁ + 1) =>
            (measSlotStop specs j₁ (j₁ + 1) h₁ tp, measSlotStop specs j₂ (j₁ + 1) h₂ tp)) =
            Prod.swap ∘ Prod.map (measSlotStop specs j₂ j₁ hlt2) id := funext fun tp => by
          simp only [measSlotStop, Ne.symm hne, ↓reduceDIte]; rfl
        rw [hfun]
        exact (Measure.measurePreserving_swap).comp
          ((measSlotStop_measurePreserving specs j₂ j₁ hlt2).prod (MeasurePreserving.id _))
      · by_cases heq2 : j₂ = r
        · subst heq2
          have hlt1 : j₁ < j₂ := by omega
          have hfun : (fun tp : MeasStopPrefix specs (j₂ + 1) =>
              (measSlotStop specs j₁ (j₂ + 1) h₁ tp, measSlotStop specs j₂ (j₂ + 1) h₂ tp)) =
              Prod.map (measSlotStop specs j₁ j₂ hlt1) id := funext fun tp => by
            simp only [measSlotStop, hne, ↓reduceDIte]; rfl
          rw [hfun]
          exact (measSlotStop_measurePreserving specs j₁ j₂ hlt1).prod (MeasurePreserving.id _)
        · have hlt1 : j₁ < r := by omega
          have hlt2 : j₂ < r := by omega
          have hfun : (fun tp : MeasStopPrefix specs (r + 1) =>
              (measSlotStop specs j₁ (r + 1) h₁ tp, measSlotStop specs j₂ (r + 1) h₂ tp)) =
              (fun tp : MeasStopPrefix specs r =>
                (measSlotStop specs j₁ r hlt1 tp, measSlotStop specs j₂ r hlt2 tp)) ∘ Prod.fst :=
            funext fun tp => by simp only [measSlotStop, heq1, heq2, ↓reduceDIte]; rfl
          rw [hfun]
          exact (measSlotPair_measurePreserving specs hne r hlt1 hlt2).comp measurePreserving_fst

lemma measurePreserving_integral_comp {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {g : α → β} (hg : MeasurePreserving g μ ν)
    {f : β → ℝ} (hf : AEStronglyMeasurable f ν) :
    ∫ x, f (g x) ∂μ = ∫ y, f y ∂ν := by
  have h1 := integral_map hg.measurable.aemeasurable (by rwa [hg.map_eq])
  rw [hg.map_eq] at h1
  exact h1.symm

lemma measPrefixAvg_prefixTake {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) (n : ℕ) {r : ℕ} (hn : n ≤ r)
    {f : MeasStopPrefix specs n → ℝ} (hf : AEStronglyMeasurable f (measPrefixMeasure specs n)) :
    measPrefixAvg specs r (fun tp => f (measPrefixTake specs n hn tp)) =
      measPrefixAvg specs n f :=
  measurePreserving_integral_comp (measPrefixTake_measurePreserving specs n hn) hf

lemma measPrefixAvg_slotFun {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) (j r : ℕ) (hj : j < r)
    {f : (specs j).StopType → ℝ} (hf : AEStronglyMeasurable f (specs j).stopMeasure) :
    measPrefixAvg specs r (fun tp => f (measSlotStop specs j r hj tp)) =
      (specs j).stepAvg f :=
  measurePreserving_integral_comp (measSlotStop_measurePreserving specs j r hj) hf

lemma measPrefixAvg_slotPair_mul {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂)
    (r : ℕ) (h₁ : j₁ < r) (h₂ : j₂ < r)
    {f₁ : (specs j₁).StopType → ℝ} {f₂ : (specs j₂).StopType → ℝ}
    (hf₁ : Integrable f₁ (specs j₁).stopMeasure) (hf₂ : Integrable f₂ (specs j₂).stopMeasure) :
    measPrefixAvg specs r
        (fun tp => f₁ (measSlotStop specs j₁ r h₁ tp) * f₂ (measSlotStop specs j₂ r h₂ tp)) =
      (specs j₁).stepAvg f₁ * (specs j₂).stepAvg f₂ := by
  have hmp := measSlotPair_measurePreserving specs hne r h₁ h₂
  have hprod_int : Integrable (fun p : (specs j₁).StopType × (specs j₂).StopType => f₁ p.1 * f₂ p.2)
      ((specs j₁).stopMeasure.prod (specs j₂).stopMeasure) := hf₁.mul_prod hf₂
  have hcomp := measurePreserving_integral_comp hmp hprod_int.aestronglyMeasurable
  exact hcomp.trans (integral_prod_mul f₁ f₂)

lemma measPrefixAvg_succ {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) (r : ℕ)
    {f : MeasStopPrefix specs (r + 1) → ℝ}
    (hf : Integrable f (measPrefixMeasure specs (r + 1))) :
    measPrefixAvg specs (r + 1) f =
      measPrefixAvg specs r (fun tp => (specs r).stepAvg (fun t => f (tp, t))) :=
  integral_prod f hf

/-! ### Trace Identities on `measPrefixState` & Measurability of `replayRisk` / `replayGain` -/

private lemma trace_prod_mul_eq {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] {S Q : Matrix (d₁ × d₂) (d₁ × d₂) ℂ}
    (S₁ Q₁ : Matrix d₁ d₁ ℂ) (S₂ Q₂ : Matrix d₂ d₂ ℂ)
    (hS : S = S₁ ⊗ₖ S₂) (hQ : Q = Q₁ ⊗ₖ Q₂) :
    (S * Q).trace = (S₁ * Q₁).trace * (S₂ * Q₂).trace := by
  rw [hS, hQ, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

private lemma trace_prod_mul3_eq {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] {S Q R : Matrix (d₁ × d₂) (d₁ × d₂) ℂ}
    (S₁ Q₁ R₁ : Matrix d₁ d₁ ℂ) (S₂ Q₂ R₂ : Matrix d₂ d₂ ℂ)
    (hS : S = S₁ ⊗ₖ S₂) (hQ : Q = Q₁ ⊗ₖ Q₂) (hR : R = R₁ ⊗ₖ R₂) :
    (S * (Q * R)).trace = (S₁ * (Q₁ * R₁)).trace * (S₂ * (Q₂ * R₂)).trace := by
  rw [hS, hQ, hR, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

lemma trace_measPrefixState_liftOp {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) (j : ℕ) (A : Matrix (d j) (d j) ℂ) :
    ∀ r (hj : j < r) (tp : MeasStopPrefix specs r) (s : SignVec k),
      ((measPrefixState specs r tp s).m * liftReplayOp j A r hj).trace =
        (((specs j).stateAt (measSlotStop specs j r hj tp) s).m * A).trace
  | 0, hj, _, _ => absurd hj (Nat.not_lt_zero j)
  | r + 1, hj, ⟨tp1, t⟩, s => by
    by_cases h : j = r
    · subst h
      have hS : ((measPrefixState specs (j + 1) (tp1, t) s).m :
          Matrix (ReplayReg d j × d j) (ReplayReg d j × d j) ℂ) =
          (measPrefixState specs j tp1 s).m ⊗ₖ ((specs j).stateAt t s).m := rfl
      have htr := trace_prod_mul_eq _ (1 : Matrix (ReplayReg d j) (ReplayReg d j) ℂ) _ A
        hS (liftReplayOp_succ_eq j A hj)
      rw [Matrix.mul_one, (measPrefixState specs j tp1 s).tr', one_mul] at htr
      exact htr.trans (by simp [measSlotStop])
    · have hS : ((measPrefixState specs (r + 1) (tp1, t) s).m :
          Matrix (ReplayReg d r × d r) (ReplayReg d r × d r) ℂ) =
          (measPrefixState specs r tp1 s).m ⊗ₖ ((specs r).stateAt t s).m := rfl
      have htr := trace_prod_mul_eq _ (liftReplayOp j A r (by omega)) _ (1 : Matrix (d r) (d r) ℂ)
        hS (liftReplayOp_succ_ne j A hj h)
      rw [Matrix.mul_one, ((specs r).stateAt t s).tr', mul_one] at htr
      exact htr.trans (by
        simp only [measSlotStop, h, ↓reduceDIte]
        exact trace_measPrefixState_liftOp specs j A r (by omega) tp1 s)

lemma trace_measPrefixState_liftOp_mul_ne {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec k m (d j)) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂)
    (A₁ : Matrix (d j₁) (d j₁) ℂ) (A₂ : Matrix (d j₂) (d j₂) ℂ) :
    ∀ r (h₁ : j₁ < r) (h₂ : j₂ < r) (tp : MeasStopPrefix specs r) (s : SignVec k),
      ((measPrefixState specs r tp s).m *
          (liftReplayOp j₁ A₁ r h₁ * liftReplayOp j₂ A₂ r h₂)).trace =
        (((specs j₁).stateAt (measSlotStop specs j₁ r h₁ tp) s).m * A₁).trace *
        (((specs j₂).stateAt (measSlotStop specs j₂ r h₂ tp) s).m * A₂).trace
  | 0, h₁, _, _, _ => absurd h₁ (Nat.not_lt_zero j₁)
  | r + 1, h₁, h₂, ⟨tp1, t⟩, s => by
    have hS : ((measPrefixState specs (r + 1) (tp1, t) s).m :
        Matrix (ReplayReg d r × d r) (ReplayReg d r × d r) ℂ) =
        (measPrefixState specs r tp1 s).m ⊗ₖ ((specs r).stateAt t s).m := rfl
    by_cases heq1 : j₁ = r
    · have hne2 : j₂ ≠ r := fun hc => hne (heq1.trans hc.symm)
      subst heq1
      have htr := trace_prod_mul3_eq _ (1 : Matrix (ReplayReg d j₁) (ReplayReg d j₁) ℂ)
        (liftReplayOp j₂ A₂ j₁ (by omega)) _ A₁ (1 : Matrix (d j₁) (d j₁) ℂ)
        hS (liftReplayOp_succ_eq j₁ A₁ h₁) (liftReplayOp_succ_ne j₂ A₂ h₂ hne2)
      rw [Matrix.one_mul, Matrix.mul_one] at htr
      exact htr.trans (by
        simp only [measSlotStop, hne2, ↓reduceDIte]
        rw [trace_measPrefixState_liftOp specs j₂ A₂ j₁ (by omega) tp1 s, mul_comm])
    · by_cases heq2 : j₂ = r
      · subst heq2
        have htr := trace_prod_mul3_eq _ (liftReplayOp j₁ A₁ j₂ (by omega))
          (1 : Matrix (ReplayReg d j₂) (ReplayReg d j₂) ℂ) _ (1 : Matrix (d j₂) (d j₂) ℂ) A₂
          hS (liftReplayOp_succ_ne j₁ A₁ h₁ heq1) (liftReplayOp_succ_eq j₂ A₂ h₂)
        rw [Matrix.mul_one, Matrix.one_mul] at htr
        exact htr.trans (by
          simp only [measSlotStop, heq1, ↓reduceDIte]
          rw [trace_measPrefixState_liftOp specs j₁ A₁ j₂ (by omega) tp1 s])
      · have htr := trace_prod_mul3_eq _ (liftReplayOp j₁ A₁ r (by omega))
          (liftReplayOp j₂ A₂ r (by omega)) _ (1 : Matrix (d r) (d r) ℂ) (1 : Matrix (d r) (d r) ℂ)
          hS (liftReplayOp_succ_ne j₁ A₁ h₁ heq1) (liftReplayOp_succ_ne j₂ A₂ h₂ heq2)
        rw [Matrix.mul_one, Matrix.mul_one, ((specs r).stateAt t s).tr', mul_one] at htr
        exact htr.trans (by
          simp only [measSlotStop, heq1, heq2, ↓reduceDIte]
          exact trace_measPrefixState_liftOp_mul_ne specs hne A₁ A₂ r (by omega) (by omega) tp1 s)

lemma measurable_replayRisk_of_measurable {k : ℕ} {α d : Type} [MeasurableSpace α]
    [Fintype d] [DecidableEq d] (p : ProbDistribution (SignVec k))
    (τ : α → SignVec k → MState d)
    (hτ_meas : ∀ s i j, Measurable (fun a => (τ a s).m i j))
    (x : SignVec k → ℝ) :
    Measurable (fun a => replayRisk p (τ a) x) := by
  have hprod_meas : ∀ (s : SignVec k) (i j : QubitVec k × d),
      Measurable (fun ah : α × ℝ => (recState k ah.2 s ⊗ᴹ τ ah.1 s).m i j) := by
    intro s i j
    change Measurable (fun ah : α × ℝ => (recState k ah.2 s).m i.1 j.1 * (τ ah.1 s).m i.2 j.2)
    have hrec : Continuous (fun h : ℝ => (recState k h s).m i.1 j.1) :=
      (continuous_apply j.1).comp ((continuous_apply i.1).comp (continuous_recState_mat k s))
    exact (hrec.measurable.comp measurable_snd).mul ((hτ_meas s i.2 j.2).comp measurable_fst)
  have hpgm : Measurable (fun ah : α × ℝ =>
      3 * ah.2 ^ 2 * pgmRisk p (fun s => recState k ah.2 s ⊗ᴹ τ ah.1 s) x) :=
    (measurable_const.mul (measurable_snd.pow_const 2)).mul
      (measurable_pgmRisk_of_measurable p _ hprod_meas x)
  have heq : (fun a => replayRisk p (τ a) x) =
      fun a => ∫ h in Ioc (0 : ℝ) 1, 3 * h ^ 2 * pgmRisk p (fun s => recState k h s ⊗ᴹ τ a s) x :=
    funext fun a => by unfold replayRisk; rw [intervalIntegral.integral_of_le zero_le_one]
  rw [heq]
  exact hpgm.stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_replayRisk_measPrefix {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (p : ProbDistribution (SignVec k)) (specs : ∀ j, MeasReplayStepSpec k m (d j))
    (r : ℕ) (x : SignVec k → ℝ) :
    Measurable (fun tp : MeasStopPrefix specs r => replayRisk p (measPrefixState specs r tp) x) :=
  measurable_replayRisk_of_measurable p (measPrefixState specs r) (measPrefixState_meas specs r) x

lemma integrable_replayRisk_measPrefix {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (p : ProbDistribution (SignVec k)) (specs : ∀ j, MeasReplayStepSpec k m (d j))
    (r : ℕ) (x : SignVec k → ℝ) :
    Integrable (fun tp : MeasStopPrefix specs r => replayRisk p (measPrefixState specs r tp) x)
      (measPrefixMeasure specs r) := by
  refine Integrable.of_bound (measurable_replayRisk_measPrefix p specs r x).aestronglyMeasurable
    (probExpect p (fun s => (x s) ^ 2)) (Filter.Eventually.of_forall fun tp => ?_)
  have hnn := (replayRisk_hasPSDBilin p (measPrefixState specs r tp)).nonneg x
  have hle := (lem_gain_quad_form p (measPrefixState specs r tp) (fun _ => unitMState)).2.2 x
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle

lemma measurable_replayGain_measPrefix {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (p : ProbDistribution (SignVec k)) (specs : ∀ j, MeasReplayStepSpec k m (d j))
    (j' : ℕ) (x : SignVec k → ℝ) :
    Measurable (fun tp : MeasStopPrefix specs (j' + 1) =>
      replayGain p (measPrefixState specs j' tp.1) ((specs j').stateAt tp.2) x) :=
  ((measurable_replayRisk_measPrefix p specs j' x).comp measurable_fst).sub
    (measurable_replayRisk_measPrefix p specs (j' + 1) x)

lemma integrable_replayGain_measPrefix {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (p : ProbDistribution (SignVec k)) (specs : ∀ j, MeasReplayStepSpec k m (d j))
    (j' : ℕ) (x : SignVec k → ℝ) :
    Integrable (fun tp : MeasStopPrefix specs (j' + 1) =>
      replayGain p (measPrefixState specs j' tp.1) ((specs j').stateAt tp.2) x)
      (measPrefixMeasure specs (j' + 1)) := by
  refine Integrable.of_bound (measurable_replayGain_measPrefix p specs j' x).aestronglyMeasurable
    (probExpect p (fun s => (x s) ^ 2)) (Filter.Eventually.of_forall fun tp => ?_)
  have hnn := (replayGain_hasPSDBilin p (measPrefixState specs j' tp.1) ((specs j').stateAt tp.2)).nonneg x
  have hle : replayGain p (measPrefixState specs j' tp.1) ((specs j').stateAt tp.2) x ≤
      probExpect p (fun s => (x s) ^ 2) := by
    unfold replayGain
    have h1 := (lem_gain_quad_form p (measPrefixState specs j' tp.1) (fun _ => unitMState)).2.2 x
    have h2 := (replayRisk_hasPSDBilin p (fun s => measPrefixState specs j' tp.1 s ⊗ᴹ (specs j').stateAt tp.2 s)).nonneg x
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle

lemma integrable_replayRiskBilin_measPrefix {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (p : ProbDistribution (SignVec k)) (specs : ∀ j, MeasReplayStepSpec k m (d j))
    (r : ℕ) (x y : SignVec k → ℝ) :
    Integrable (fun tp : MeasStopPrefix specs r =>
        replayRiskBilin p (measPrefixState specs r tp) x y)
      (measPrefixMeasure specs r) := by
  unfold replayRiskBilin
  exact ((integrable_replayRisk_measPrefix p specs r (fun s => x s + y s)).sub
    (integrable_replayRisk_measPrefix p specs r (fun s => x s - y s))).div_const 4

/-- Basis expansion of `measPrefixAvg (replayRisk ... x)` over `SignVec k` (isolating `x` from `tp`). -/
lemma measPrefixAvg_replayRisk_basis_expand {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (p : ProbDistribution (SignVec k)) (specs : ∀ j, MeasReplayStepSpec k m (d j))
    (r : ℕ) (x : SignVec k → ℝ) :
    let e : SignVec k → SignVec k → ℝ := fun s₁ sv => if sv = s₁ then 1 else 0
    measPrefixAvg specs r (fun tp => replayRisk p (measPrefixState specs r tp) x) =
      ∑ s₁ : SignVec k, ∑ s₂ : SignVec k, x s₁ * x s₂ *
        measPrefixAvg specs r (fun tp => replayRiskBilin p (measPrefixState specs r tp) (e s₁) (e s₂)) := by
  intro e
  have hpt : ∀ tp : MeasStopPrefix specs r,
      replayRisk p (measPrefixState specs r tp) x =
        ∑ s₁ : SignVec k, ∑ s₂ : SignVec k, x s₁ * x s₂ *
          replayRiskBilin p (measPrefixState specs r tp) (e s₁) (e s₂) := by
    intro tp
    have hQ := replayRisk_hasPSDBilin p (measPrefixState specs r tp)
    have hx_eq : x = fun sv => ∑ s : SignVec k, x s * e s sv := funext fun sv => by
      rw [Finset.sum_eq_single sv]
      · simp [e]
      · intro s _ hs; simp [e, Ne.symm hs]
      · simp
    conv_lhs => rw [← hQ.diag, hx_eq]
    rw [hQ.finset_sum_left Finset.univ (fun s sv => x s * e s sv)]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [hQ.finset_sum_right Finset.univ _ (fun s sv => x s * e s sv)]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    rw [hQ.smul_left (x s₁) (e s₁), hQ.smul_right (x s₂) (e s₁) (e s₂)]; ring
  unfold measPrefixAvg
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ (fun s₁ _ =>
    integrable_finsetSum Finset.univ (fun s₂ _ =>
      (integrable_replayRiskBilin_measPrefix p specs r (e s₁) (e s₂)).const_mul (x s₁ * x s₂)))]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  rw [integral_finsetSum Finset.univ (fun s₂ _ =>
    (integrable_replayRiskBilin_measPrefix p specs r (e s₁) (e s₂)).const_mul (x s₁ * x s₂))]
  refine Finset.sum_congr rfl fun s₂ _ => integral_const_mul _ _

/-! ## Section 3: Single-Step Wrappers & Stop-Dependent `measRowReplayOp` -/

section MeasStepHelpers

private lemma trace_mstate_mul_sq_nonneg' {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A : Matrix d d ℂ) (hA : Aᴴ = A) :
    0 ≤ (ρ.m * (A * A)).trace.re := by
  have hpsd : (A * A).PosSemidef := by
    nth_rw 1 [← hA]; exact Matrix.posSemidef_conjTranspose_mul_self A
  let AM : HermitianMat d ℂ := ⟨A * A, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hpsd.isHermitian.eq⟩
  have hM : 0 ≤ ⟪ρ.M, AM⟫ := HermitianMat.inner_ge_zero ρ.nonneg (HermitianMat.zero_le_iff.mpr hpsd)
  rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex] at hM
  exact hM

private lemma trace_mstate_mul_herm_im' {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A : HermitianMat d ℂ) :
    (ρ.m * A.mat).trace.im = 0 := by
  have hρH : ρ.mᴴ = ρ.m := ρ.M.H
  have hAH : A.matᴴ = A.mat := A.H
  have hstar : star (ρ.m * A.mat).trace = (ρ.m * A.mat).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hAH, hρH, Matrix.trace_mul_comm]
  have him : -(ρ.m * A.mat).trace.im = (ρ.m * A.mat).trace.im := by
    simpa [Complex.star_def] using congrArg Complex.im hstar
  linarith

/-- Pointwise Option (i) field entropy-prediction + Young bound for a `MeasReplayStepSpec`. -/
lemma measStepAvg_field_young_bound {k m : ℕ} {d d_prev : Type}
    [Fintype d] [DecidableEq d] [Fintype d_prev] [DecidableEq d_prev]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev)
    (spec : MeasReplayStepSpec k m d)
    (σ₀ : MState d) (H₀ : HermitianMat d ℂ) (x : Fin m → SignVec k → ℝ)
    (T_op : Fin m → HermitianMat d ℂ) (α : SignVec k → ℝ)
    {C_coeff γ ξ : ℝ} (hCcoeff : 0 ≤ C_coeff) (hγ : 0 < γ) (hξ : 0 < ξ)
    (hsp : spec = MeasReplayStepSpec.field σ₀ H₀ (32 * ξ ^ 2 / γ) x T_op α) :
    (C_coeff / 32) * (γ ^ 2 / ξ ^ 2) *
      (∑ a : Fin k, spec.stepAvg (fun t => replayGain p τ_prev (spec.stateAt t) (signCoord a))) ≤
    18 * C_coeff ^ 2 * γ ^ 2 *
      spec.stepAvg (fun t =>
        ∑ i : Fin m, ∑ sv : SignVec k, (p sv : ℝ) *
          (((spec.stateAt t sv).m * ((T_op i).mat * (T_op i).mat)).trace.re)) +
    (1 / 6) * ∑ i : Fin m, spec.stepAvg (fun t => replayGain p τ_prev (spec.stateAt t) (x i)) := by
  subst hsp
  simp_rw [MeasReplayStepSpec.stepAvg_field_eq_interval]
  exact stepAvg_field_young_bound p τ_prev
    (ReplayStepSpec.field σ₀ H₀ (32 * ξ ^ 2 / γ) x T_op α)
    σ₀ H₀ x T_op α hCcoeff hγ hξ rfl

/-- Pointwise Option (ii) Holevo gain bound for any measurable `.holevo` `MeasReplayStepSpec`. -/
lemma measStepAvg_holevo_gain_bound {k m : ℕ} {d d_prev : Type}
    [Fintype d] [DecidableEq d] [Fintype d_prev] [DecidableEq d_prev]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev)
    (spec : MeasReplayStepSpec k m d) (hholevo : spec.isHolevo)
    (hhol_int : Integrable (fun t => WUP.InfoGain.holevoInfo p (spec.stateAt t)) spec.stopMeasure) :
    ∑ a : Fin k, spec.stepAvg (fun t => replayGain p τ_prev (spec.stateAt t) (signCoord a)) ≤
      (3 / Real.pi) * spec.stepAvg (fun t => WUP.InfoGain.holevoInfo p (spec.stateAt t)) := by
  cases spec with
  | field _ _ _ _ _ _ => exact absurd hholevo id
  | holevo Stop instMeas q hq τ hτ_meas =>
    let := instMeas; let := hq
    have hgain_int : ∀ a : Fin k,
        Integrable (fun t : Stop => replayGain p τ_prev (τ t) (signCoord a)) q := fun a => by
      have hmeas : Measurable (fun t : Stop => replayGain p τ_prev (τ t) (signCoord a)) :=
        measurable_const.sub (measurable_replayRisk_of_measurable p (fun t s => τ_prev s ⊗ᴹ τ t s)
          (fun s i j => measurable_const.mul (hτ_meas s i.2 j.2)) (signCoord a))
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t => ?_)
      have hnn := (replayGain_hasPSDBilin p τ_prev (τ t)).nonneg (signCoord a)
      have hle : replayGain p τ_prev (τ t) (signCoord a) ≤ 1 := by
        unfold replayGain
        have h1 := (lem_gain_quad_form p τ_prev (fun _ => unitMState)).2.2 (signCoord a)
        have hsq : probExpect p (fun s => (signCoord a s) ^ 2) = 1 := by
          have h1s : (fun s : SignVec k => (signCoord a s) ^ 2) = fun _ => 1 := funext fun s => by
            unfold signCoord; cases s a <;> simp [signVal]
          rw [h1s, probExpect_const]
        have h2 := (replayRisk_hasPSDBilin p (fun s => τ_prev s ⊗ᴹ τ t s)).nonneg (signCoord a)
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hle
    have hL_int : Integrable (fun t : Stop => ∑ a : Fin k, replayGain p τ_prev (τ t) (signCoord a)) q :=
      integrable_finsetSum Finset.univ fun a _ => hgain_int a
    have hb := lem_gain_holevo_bound_measurable q p (fun _ => τ_prev) τ hL_int hhol_int
    change ∑ a : Fin k, ∫ t, replayGain p τ_prev (τ t) (signCoord a) ∂q ≤
      (3 / Real.pi) * ∫ t, WUP.InfoGain.holevoInfo p (τ t) ∂q
    rw [← integral_finsetSum Finset.univ fun a _ => hgain_int a]
    exact hb

/-- Unified measurable target-update second-moment bound for ANY `MeasReplayStepSpec` and ANY
    measurable integrable stop-dependent Hermitian test `T_op : spec.StopType → HermitianMat d ℂ`
    (zero continuity hypothesis on `T_op`!). -/
lemma measStepAvg_target_update_sq {k m : ℕ} {d d_prev : Type}
    [Fintype d] [DecidableEq d] [Fintype d_prev] [DecidableEq d_prev]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev)
    (spec : MeasReplayStepSpec k m d) (c_sc : ℝ)
    (T_op : spec.StopType → HermitianMat d ℂ)
    (x y : SignVec k → ℝ)
    (hT_mean_int : ∀ sv : SignVec k,
      Integrable (fun t => ((spec.stateAt t sv).m * (T_op t).mat).trace.re) spec.stopMeasure)
    (hT_sq_int : ∀ sv : SignVec k,
      Integrable (fun t => ((spec.stateAt t sv).m * ((T_op t).mat * (T_op t).mat)).trace.re)
        spec.stopMeasure)
    (hunb : ∀ sv : SignVec k, spec.stepAvg (fun t => ((spec.stateAt t sv).m * (T_op t).mat).trace.re) = y sv) :
    spec.stepAvg (fun t => replayRisk p (fun sv => τ_prev sv ⊗ᴹ spec.stateAt t sv)
        (fun sv => x sv + c_sc * y sv)) ≤
      replayRisk p τ_prev x +
      c_sc ^ 2 * spec.stepAvg (fun t => ∑ sv : SignVec k, (p sv : ℝ) *
        ((spec.stateAt t sv).m * ((T_op t).mat * (T_op t).mat)).trace.re) := by
  let Umat : spec.StopType → Matrix d d ℂ := fun t => (c_sc : ℂ) • (T_op t).mat
  have hUherm : ∀ t, (Umat t)ᴴ = Umat t := fun t => by
    dsimp only [Umat]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (T_op t).H]
  have hU_mean_eq : ∀ sv t, ((spec.stateAt t sv).m * Umat t).trace.re =
      c_sc * ((spec.stateAt t sv).m * (T_op t).mat).trace.re := fun sv t => by
    dsimp only [Umat]
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hU_mean_int : ∀ sv : SignVec k,
      Integrable (fun t => ((spec.stateAt t sv).m * Umat t).trace.re) spec.stopMeasure := fun sv => by
    simp_rw [hU_mean_eq sv]; exact (hT_mean_int sv).const_mul c_sc
  have hunbU : ∀ sv : SignVec k,
      ∫ t, ((spec.stateAt t sv).m * Umat t).trace.re ∂spec.stopMeasure = c_sc * y sv := fun sv => by
    simp_rw [hU_mean_eq sv]; rw [integral_const_mul]; exact congrArg (c_sc * ·) (hunb sv)
  have hpt_var : ∀ t, ∑ sv : SignVec k, (p sv : ℝ) *
        ((spec.stateAt t sv).m * ((Umat t - ((c_sc * y sv : ℝ) : ℂ) • 1) *
          (Umat t - ((c_sc * y sv : ℝ) : ℂ) • 1))).trace.re =
      c_sc ^ 2 * (∑ sv : SignVec k, (p sv : ℝ) *
        ((spec.stateAt t sv).m * ((T_op t).mat * (T_op t).mat)).trace.re) -
      (∑ sv : SignVec k, ((p sv : ℝ) * (2 * c_sc * y sv * c_sc)) *
        ((spec.stateAt t sv).m * (T_op t).mat).trace.re) +
      ∑ sv : SignVec k, (p sv : ℝ) * (c_sc * y sv) ^ 2 := by
    intro t
    have hterm : ∀ sv : SignVec k,
        ((spec.stateAt t sv).m * ((Umat t - ((c_sc * y sv : ℝ) : ℂ) • 1) *
          (Umat t - ((c_sc * y sv : ℝ) : ℂ) • 1))).trace.re =
        c_sc ^ 2 * ((spec.stateAt t sv).m * ((T_op t).mat * (T_op t).mat)).trace.re -
        (2 * c_sc * y sv * c_sc) * ((spec.stateAt t sv).m * (T_op t).mat).trace.re +
        (c_sc * y sv) ^ 2 := by
      intro sv
      have hexp : (Umat t - ((c_sc * y sv : ℝ) : ℂ) • 1) * (Umat t - ((c_sc * y sv : ℝ) : ℂ) • 1) =
          ((c_sc ^ 2 : ℝ) : ℂ) • ((T_op t).mat * (T_op t).mat) -
          ((2 * c_sc * y sv * c_sc : ℝ) : ℂ) • (T_op t).mat +
          (((c_sc * y sv) ^ 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
        dsimp only [Umat]
        simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, smul_smul]
        ext a b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
        by_cases hab : a = b <;> simp [hab] <;> ring
      rw [hexp, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
        Complex.add_re, Complex.sub_re, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, (spec.stateAt t sv).tr', mul_one]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [hterm, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; congr 1 <;> refine Finset.sum_congr rfl fun sv _ => by ring
  let g1 : spec.StopType → ℝ := fun t => c_sc ^ 2 * ∑ sv : SignVec k, (p sv : ℝ) *
    ((spec.stateAt t sv).m * ((T_op t).mat * (T_op t).mat)).trace.re
  let g2 : spec.StopType → ℝ := fun t => ∑ sv : SignVec k, ((p sv : ℝ) * (2 * c_sc * y sv * c_sc)) *
    ((spec.stateAt t sv).m * (T_op t).mat).trace.re
  let g3 : spec.StopType → ℝ := fun _ => ∑ sv : SignVec k, (p sv : ℝ) * (c_sc * y sv) ^ 2
  have hg1_int : Integrable g1 spec.stopMeasure :=
    (integrable_finsetSum Finset.univ fun sv _ => (hT_sq_int sv).const_mul (p sv : ℝ)).const_mul _
  have hg2_int : Integrable g2 spec.stopMeasure :=
    integrable_finsetSum Finset.univ fun sv _ => (hT_mean_int sv).const_mul _
  have hg3_int : Integrable g3 spec.stopMeasure := integrable_const _
  have hU_var_int : Integrable (fun t => ∑ sv : SignVec k, (p sv : ℝ) *
      ((spec.stateAt t sv).m * ((Umat t - ((c_sc * y sv : ℝ) : ℂ) • 1) *
        (Umat t - ((c_sc * y sv : ℝ) : ℂ) • 1))).trace.re) spec.stopMeasure := by
    have heq : (fun t => ∑ sv : SignVec k, (p sv : ℝ) *
        ((spec.stateAt t sv).m * ((Umat t - ((c_sc * y sv : ℝ) : ℂ) • 1) *
          (Umat t - ((c_sc * y sv : ℝ) : ℂ) • 1))).trace.re) =
        fun t => g1 t - g2 t + g3 t := funext hpt_var
    rw [heq]; exact (hg1_int.sub hg2_int).add hg3_int
  have hlem := lem_gain_target_update_measurable spec.stopMeasure p τ_prev spec.stateAt
    spec.stateAt_meas Umat hUherm x (fun sv => c_sc * y sv) hU_mean_int hU_var_int hunbU
  have hvar_eq : (∫ t, ∑ sv : SignVec k, (p sv : ℝ) *
        ((spec.stateAt t sv).m * ((Umat t - ((c_sc * y sv : ℝ) : ℂ) • 1) *
          (Umat t - ((c_sc * y sv : ℝ) : ℂ) • 1))).trace.re ∂spec.stopMeasure) =
      c_sc ^ 2 * spec.stepAvg (fun t => ∑ sv : SignVec k, (p sv : ℝ) *
        ((spec.stateAt t sv).m * ((T_op t).mat * (T_op t).mat)).trace.re) -
      ∑ sv : SignVec k, (p sv : ℝ) * (c_sc * y sv) ^ 2 := by
    have heq : (fun t => ∑ sv : SignVec k, (p sv : ℝ) *
        ((spec.stateAt t sv).m * ((Umat t - ((c_sc * y sv : ℝ) : ℂ) • 1) *
          (Umat t - ((c_sc * y sv : ℝ) : ℂ) • 1))).trace.re) =
        fun t => g1 t - g2 t + g3 t := funext hpt_var
    rw [heq, integral_add (f := fun t => g1 t - g2 t) (g := g3) (hg1_int.sub hg2_int) hg3_int,
      integral_sub (f := g1) (g := g2) hg1_int hg2_int]
    have h1 : ∫ t, g1 t ∂spec.stopMeasure = c_sc ^ 2 * spec.stepAvg (fun t => ∑ sv : SignVec k,
        (p sv : ℝ) * ((spec.stateAt t sv).m * ((T_op t).mat * (T_op t).mat)).trace.re) :=
      integral_const_mul _ _
    have h2 : ∫ t, g2 t ∂spec.stopMeasure = 2 * ∑ sv : SignVec k, (p sv : ℝ) * (c_sc * y sv) ^ 2 := by
      dsimp only [g2]
      rw [integral_finsetSum Finset.univ (fun sv _ => (hT_mean_int sv).const_mul _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun sv _ => ?_
      rw [integral_const_mul]; change _ * spec.stepAvg _ = _; rw [hunb sv]; ring
    have h3 : ∫ t, g3 t ∂spec.stopMeasure = ∑ sv : SignVec k, (p sv : ℝ) * (c_sc * y sv) ^ 2 := by
      dsimp only [g3]; rw [integral_const, probReal_univ, one_smul]
    rw [h1, h2, h3]; ring
  have hnn : 0 ≤ ∑ sv : SignVec k, (p sv : ℝ) * (c_sc * y sv) ^ 2 :=
    Finset.sum_nonneg fun sv _ => mul_nonneg (prob_nonneg p sv) (sq_nonneg _)
  change (∫ t, _ ∂spec.stopMeasure) ≤ _
  linarith

/-- Stop-dependent row-wise aggregate Hermitian observable `Y_full(q, i; tp)` on
    `ReplayReg d (rowLast q)` supporting arbitrary measurable stop-dependent tests `T_op`. -/
def measRowReplayOp {r g K m : ℕ} {γ : ℝ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec K m (d j))
    (f0 : ℝ) (T_op : ∀ j, (specs j).StopType → HermitianMat (d j) ℂ)
    (q : Fin (g + 1)) (tp : MeasStopPrefix specs (rowLast r g γ q).val) :
    Matrix (ReplayReg d (rowLast r g γ q).val) (ReplayReg d (rowLast r g γ q).val) ℂ :=
  (((rotp r g γ 0 q * f0 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)) +
    ∑ j' : Fin (rowLast r g γ q).val,
      ((rotp r g γ ⟨j'.val + 1, by omega⟩ q : ℝ) : ℂ) •
        liftReplayOp j'.val
          (T_op j'.val (measSlotStop specs j'.val (rowLast r g γ q).val j'.isLt tp)).mat
          (rowLast r g γ q).val j'.isLt

lemma measRowReplayOp_herm {r g K m : ℕ} {γ : ℝ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec K m (d j))
    (f0 : ℝ) (T_op : ∀ j, (specs j).StopType → HermitianMat (d j) ℂ)
    (q : Fin (g + 1)) (tp : MeasStopPrefix specs (rowLast r g γ q).val) :
    (measRowReplayOp (r := r) (g := g) (γ := γ) specs f0 T_op q tp)ᴴ =
      measRowReplayOp (r := r) (g := g) (γ := γ) specs f0 T_op q tp := by
  unfold measRowReplayOp
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    liftReplayOp_herm j'.val _ (T_op j'.val _).H]

/-- Mean, integrability, and second-moment bounds for stop-dependent `measRowReplayOp` under
    the independent product stop measure `measPrefixMeasure`. -/
lemma measRowReplayOp_mean_and_second_moment {r g K m : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, MeasReplayStepSpec K m (d j))
    (T_op : ∀ j, (specs j).StopType → HermitianMat (d j) ℂ)
    (f : Fin (g * rotStep r γ + 1) → ℝ) (q : Fin (g + 1)) (s : SignVec K)
    (hT_mean_int : ∀ j' : Fin (rowLast r g γ q).val,
      Integrable (fun t => (((specs j'.val).stateAt t s).m * (T_op j'.val t).mat).trace.re)
        (specs j'.val).stopMeasure)
    (hT_sq_int : ∀ j' : Fin (rowLast r g γ q).val,
      Integrable (fun t => (((specs j'.val).stateAt t s).m *
          ((T_op j'.val t).mat * (T_op j'.val t).mat)).trace.re)
        (specs j'.val).stopMeasure)
    (hmean : ∀ j' : Fin (rowLast r g γ q).val,
      (specs j'.val).stepAvg (fun t =>
        (((specs j'.val).stateAt t s).m * (T_op j'.val t).mat).trace.re) =
        f ⟨j'.val + 1, by omega⟩) :
    let rq := (rowLast r g γ q).val
    let Q : MeasStopPrefix specs rq → Matrix (ReplayReg d rq) (ReplayReg d rq) ℂ :=
      measRowReplayOp (r := r) (g := g) (γ := γ) specs (f 0) T_op q
    let FT_q : ℝ := ∑ k : Fin (g * rotStep r γ + 1), rotp r g γ k q * f k
    Integrable (fun tp => ((measPrefixState specs rq tp s).m * Q tp).trace.re)
      (measPrefixMeasure specs rq) ∧
    Integrable (fun tp => ((measPrefixState specs rq tp s).m * (Q tp * Q tp)).trace.re)
      (measPrefixMeasure specs rq) ∧
    measPrefixAvg specs rq (fun tp => ((measPrefixState specs rq tp s).m * Q tp).trace.re) = FT_q ∧
    measPrefixAvg specs rq (fun tp => ((measPrefixState specs rq tp s).m * (Q tp * Q tp)).trace.re) ≤
      FT_q ^ 2 + ∑ j' : Fin rq, (rotp r g γ ⟨j'.val + 1, by omega⟩ q) ^ 2 *
        (specs j'.val).stepAvg (fun t =>
          (((specs j'.val).stateAt t s).m *
            ((T_op j'.val t).mat * (T_op j'.val t).mat)).trace.re) := by
  intro rq Q FT_q
  let p := rotp r g γ
  let T := g * rotStep r γ
  have hFT_eq : FT_q = p 0 q * f 0 +
      ∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * f ⟨j'.val + 1, by omega⟩ := by
    dsimp only [FT_q]
    have hzero : ∀ k : Fin (T + 1), k ∉ Finset.univ.filter (fun k : Fin (T + 1) => k ≤ rowLast r g γ q) →
        p k q * f k = 0 := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
      have hpk0 : p k q = 0 := by
        by_contra hne
        exact absurd (mem_rowSupp_le_rowLast hg hgr hγ0 hγ1 q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
          (not_le.mpr hk)
      rw [hpk0, zero_mul]
    rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun k _ hk => hzero k hk)]
    let Spos := Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k ≤ rowLast r g γ q)
    have hsplit : Finset.univ.filter (fun k : Fin (T + 1) => k ≤ rowLast r g γ q) = insert 0 Spos := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Spos,
        Fin.ext_iff, Fin.val_zero, Fin.le_def]; omega
    have hnot0 : (0 : Fin (T + 1)) ∉ Spos := by simp [Spos]
    rw [hsplit, Finset.sum_insert hnot0]
    congr 1
    refine (Finset.sum_bij (fun (j' : Fin rq) _ => (⟨j'.val + 1, by omega⟩ : Fin (T + 1)))
      (fun j' _ => by
        simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        exact ⟨Nat.succ_pos _, j'.isLt⟩)
      (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun k hk => by
        simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hk
        exact ⟨⟨k.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ => rfl)).symm
  let X : Fin rq → MeasStopPrefix specs rq → ℝ := fun j' tp =>
    (((specs j'.val).stateAt (measSlotStop specs j'.val rq j'.isLt tp) s).m *
      (T_op j'.val (measSlotStop specs j'.val rq j'.isLt tp)).mat).trace.re
  let X2 : Fin rq → MeasStopPrefix specs rq → ℝ := fun j' tp =>
    (((specs j'.val).stateAt (measSlotStop specs j'.val rq j'.isLt tp) s).m *
      ((T_op j'.val (measSlotStop specs j'.val rq j'.isLt tp)).mat *
        (T_op j'.val (measSlotStop specs j'.val rq j'.isLt tp)).mat)).trace.re
  have hX_int : ∀ j' : Fin rq, Integrable (X j') (measPrefixMeasure specs rq) := fun j' =>
    (measSlotStop_measurePreserving specs j'.val rq j'.isLt).integrable_comp_of_integrable
      (hT_mean_int j')
  have hX2_int : ∀ j' : Fin rq, Integrable (X2 j') (measPrefixMeasure specs rq) := fun j' =>
    (measSlotStop_measurePreserving specs j'.val rq j'.isLt).integrable_comp_of_integrable
      (hT_sq_int j')
  have hX_pair_int : ∀ (j₁ j₂ : Fin rq), j₁ ≠ j₂ →
      Integrable (fun tp => X j₁ tp * X j₂ tp) (measPrefixMeasure specs rq) := fun j₁ j₂ hne => by
    have hne' : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
    have hmp := measSlotPair_measurePreserving specs hne' rq j₁.isLt j₂.isLt
    exact hmp.integrable_comp_of_integrable ((hT_mean_int j₁).mul_prod (hT_mean_int j₂))
  have hQ_exp : (fun tp : MeasStopPrefix specs rq => ((measPrefixState specs rq tp s).m * Q tp).trace.re) =
      fun tp => p 0 q * f 0 + ∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * X j' tp := by
    funext tp; dsimp only [Q, measRowReplayOp, X]
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul, (measPrefixState specs rq tp s).tr', mul_one, Complex.ofReal_re,
      Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, trace_measPrefixState_liftOp]
  have hQ_int : Integrable (fun tp => ((measPrefixState specs rq tp s).m * Q tp).trace.re)
      (measPrefixMeasure specs rq) := by
    rw [hQ_exp]
    exact (integrable_const _).add
      (integrable_finsetSum Finset.univ fun j' _ => (hX_int j').const_mul _)
  have hMean : measPrefixAvg specs rq (fun tp => ((measPrefixState specs rq tp s).m * Q tp).trace.re) =
      FT_q := by
    unfold measPrefixAvg
    rw [hQ_exp, integral_add (integrable_const _)
        (integrable_finsetSum Finset.univ fun j' _ => (hX_int j').const_mul _),
      integral_const, probReal_univ, one_smul,
      integral_finsetSum Finset.univ (fun j' _ => (hX_int j').const_mul _), hFT_eq]
    congr 1; refine Finset.sum_congr rfl fun j' _ => ?_
    rw [integral_const_mul]
    congr 1
    exact (measPrefixAvg_slotFun specs j'.val rq j'.isLt (hT_mean_int j').aestronglyMeasurable).trans
      (hmean j')
  have hQ2_exp : (fun tp : MeasStopPrefix specs rq =>
        ((measPrefixState specs rq tp s).m * (Q tp * Q tp)).trace.re) =
      fun tp => (p 0 q * f 0) ^ 2 +
        2 * (p 0 q * f 0) * (∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * X j' tp) +
        ∑ j₁ : Fin rq, ∑ j₂ : Fin rq,
          (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
            if j₁ = j₂ then X2 j₁ tp else X j₁ tp * X j₂ tp := by
    funext tp; set c0 : ℝ := p 0 q * f 0
    let S_op : Matrix (ReplayReg d rq) (ReplayReg d rq) ℂ :=
      ∑ j' : Fin rq, ((p ⟨j'.val + 1, by omega⟩ q : ℝ) : ℂ) •
        liftReplayOp j'.val (T_op j'.val (measSlotStop specs j'.val rq j'.isLt tp)).mat rq j'.isLt
    have hQ2 : Q tp * Q tp =
        ((c0 ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) + ((2 * c0 : ℝ) : ℂ) • S_op + S_op * S_op := by
      have hQeq : Q tp = ((c0 : ℂ) • (1 : Matrix _ _ ℂ)) + S_op := rfl
      rw [hQeq]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
      by_cases hab : a = b <;> simp [hab] <;> ring
    rw [hQ2, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Complex.add_re,
      Complex.add_re, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
      (measPrefixState specs rq tp s).tr', mul_one, Complex.ofReal_re]
    have htrS : ((measPrefixState specs rq tp s).m * (((2 * c0 : ℝ) : ℂ) • S_op)).trace.re =
        2 * c0 * ∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * X j' tp := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      congr 1; dsimp only [S_op]; rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, trace_measPrefixState_liftOp]
    have htrS2 : ((measPrefixState specs rq tp s).m * (S_op * S_op)).trace.re =
        ∑ j₁ : Fin rq, ∑ j₂ : Fin rq,
          (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
            if j₁ = j₂ then X2 j₁ tp else X j₁ tp * X j₂ tp := by
      dsimp only [S_op]; rw [Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      by_cases h12 : j₁ = j₂
      · subst h12; simp only [↓reduceIte, liftReplayOp_mul_self, trace_measPrefixState_liftOp, X2]
      · have hne : j₁.val ≠ j₂.val := fun h => h12 (Fin.ext h)
        simp only [h12, ↓reduceIte, trace_measPrefixState_liftOp_mul_ne specs hne]
        rw [Complex.mul_re,
          trace_mstate_mul_herm_im' ((specs j₁.val).stateAt (measSlotStop specs j₁.val rq j₁.isLt tp) s)
            (T_op j₁.val (measSlotStop specs j₁.val rq j₁.isLt tp)),
          trace_mstate_mul_herm_im' ((specs j₂.val).stateAt (measSlotStop specs j₂.val rq j₂.isLt tp) s)
            (T_op j₂.val (measSlotStop specs j₂.val rq j₂.isLt tp)),
          mul_zero, sub_zero]
    rw [htrS, htrS2]
  have hint_pair : ∀ j₁ j₂ : Fin rq,
      Integrable (fun tp => (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
        if j₁ = j₂ then X2 j₁ tp else X j₁ tp * X j₂ tp) (measPrefixMeasure specs rq) := fun j₁ j₂ => by
    by_cases h12 : j₁ = j₂
    · simp only [h12, ↓reduceIte]; exact (hX2_int j₂).const_mul _
    · simp only [h12, ↓reduceIte]; exact (hX_pair_int j₁ j₂ h12).const_mul _
  have hint_c : Integrable (fun _ : MeasStopPrefix specs rq => (p 0 q * f 0) ^ 2)
      (measPrefixMeasure specs rq) := integrable_const _
  have hint_lin : Integrable (fun tp => 2 * (p 0 q * f 0) *
      ∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * X j' tp) (measPrefixMeasure specs rq) :=
    (integrable_finsetSum Finset.univ fun j' _ => (hX_int j').const_mul _).const_mul _
  have hint_quad : Integrable (fun tp => ∑ j₁ : Fin rq, ∑ j₂ : Fin rq,
      (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
        if j₁ = j₂ then X2 j₁ tp else X j₁ tp * X j₂ tp) (measPrefixMeasure specs rq) :=
    integrable_finsetSum Finset.univ fun j₁ _ =>
      integrable_finsetSum Finset.univ fun j₂ _ => hint_pair j₁ j₂
  have hQ2_int : Integrable (fun tp => ((measPrefixState specs rq tp s).m * (Q tp * Q tp)).trace.re)
      (measPrefixMeasure specs rq) := by
    rw [hQ2_exp]; exact (hint_c.add hint_lin).add hint_quad
  refine ⟨hQ_int, hQ2_int, hMean, ?_⟩
  unfold measPrefixAvg
  rw [hQ2_exp,
    integral_add (f := fun tp => (p 0 q * f 0) ^ 2 +
        2 * (p 0 q * f 0) * ∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * X j' tp)
      (g := fun tp => ∑ j₁ : Fin rq, ∑ j₂ : Fin rq,
        (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
          if j₁ = j₂ then X2 j₁ tp else X j₁ tp * X j₂ tp)
      (hint_c.add hint_lin) hint_quad,
    integral_add (f := fun _ => (p 0 q * f 0) ^ 2)
      (g := fun tp => 2 * (p 0 q * f 0) * ∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * X j' tp)
      hint_c hint_lin,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum Finset.univ (fun j' _ => (hX_int j').const_mul _),
    integral_finsetSum Finset.univ (fun j₁ _ => integrable_finsetSum Finset.univ fun j₂ _ => hint_pair j₁ j₂)]
  have hlin_eval : ∑ j' : Fin rq, ∫ tp, p ⟨j'.val + 1, by omega⟩ q * X j' tp ∂(measPrefixMeasure specs rq) =
      ∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * f ⟨j'.val + 1, by omega⟩ :=
    Finset.sum_congr rfl fun j' _ => by
      rw [integral_const_mul]
      congr 1
      exact (measPrefixAvg_slotFun specs j'.val rq j'.isLt (hT_mean_int j').aestronglyMeasurable).trans
        (hmean j')
  have hquad_eval : ∑ j₁ : Fin rq, ∫ tp, (∑ j₂ : Fin rq,
        (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
          if j₁ = j₂ then X2 j₁ tp else X j₁ tp * X j₂ tp) ∂(measPrefixMeasure specs rq) =
      (∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * f ⟨j'.val + 1, by omega⟩) ^ 2 +
      ∑ j' : Fin rq, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
        ((specs j'.val).stepAvg (fun t =>
          (((specs j'.val).stateAt t s).m *
            ((T_op j'.val t).mat * (T_op j'.val t).mat)).trace.re) -
          (f ⟨j'.val + 1, by omega⟩) ^ 2) := by
    have hterm : ∀ j₁ j₂ : Fin rq,
        ∫ tp, ((p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
          if j₁ = j₂ then X2 j₁ tp else X j₁ tp * X j₂ tp) ∂(measPrefixMeasure specs rq) =
        (p ⟨j₁.val + 1, by omega⟩ q * f ⟨j₁.val + 1, by omega⟩) *
        (p ⟨j₂.val + 1, by omega⟩ q * f ⟨j₂.val + 1, by omega⟩) +
        if j₁ = j₂ then (p ⟨j₁.val + 1, by omega⟩ q) ^ 2 *
          ((specs j₁.val).stepAvg (fun t =>
            (((specs j₁.val).stateAt t s).m *
              ((T_op j₁.val t).mat * (T_op j₁.val t).mat)).trace.re) -
            (f ⟨j₁.val + 1, by omega⟩) ^ 2) else 0 := by
      intro j₁ j₂
      rw [integral_const_mul]
      by_cases h12 : j₁ = j₂
      · subst h12; simp only [↓reduceIte]
        have h2 := measPrefixAvg_slotFun specs j₁.val rq j₁.isLt (hT_sq_int j₁).aestronglyMeasurable
        change _ * measPrefixAvg specs rq (X2 j₁) = _
        rw [h2]; ring
      · simp only [h12, ↓reduceIte, add_zero]
        have hne : j₁.val ≠ j₂.val := fun h => h12 (Fin.ext h)
        have hprod := measPrefixAvg_slotPair_mul specs hne rq j₁.isLt j₂.isLt
          (hT_mean_int j₁) (hT_mean_int j₂)
        change _ * measPrefixAvg specs rq (fun tp => X j₁ tp * X j₂ tp) = _
        rw [hprod, hmean j₁, hmean j₂]; ring
    have hsum_j₁ : ∀ j₁ : Fin rq,
        ∫ tp, (∑ j₂ : Fin rq, (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
          if j₁ = j₂ then X2 j₁ tp else X j₁ tp * X j₂ tp) ∂(measPrefixMeasure specs rq) =
        ∑ j₂ : Fin rq, ((p ⟨j₁.val + 1, by omega⟩ q * f ⟨j₁.val + 1, by omega⟩) *
            (p ⟨j₂.val + 1, by omega⟩ q * f ⟨j₂.val + 1, by omega⟩) +
          if j₁ = j₂ then (p ⟨j₁.val + 1, by omega⟩ q) ^ 2 *
            ((specs j₁.val).stepAvg (fun t =>
              (((specs j₁.val).stateAt t s).m *
                ((T_op j₁.val t).mat * (T_op j₁.val t).mat)).trace.re) -
              (f ⟨j₁.val + 1, by omega⟩) ^ 2) else 0) := fun j₁ => by
      rw [integral_finsetSum Finset.univ fun j₂ _ => hint_pair j₁ j₂]
      exact Finset.sum_congr rfl fun j₂ _ => hterm j₁ j₂
    simp_rw [hsum_j₁, Finset.sum_add_distrib]
    congr 1
    · rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j₁ _ => (Finset.mul_sum _ _ _).symm
    · refine Finset.sum_congr rfl fun j₁ _ => by simp
  rw [hlin_eval, hquad_eval]
  have hsq_FT : FT_q ^ 2 = (p 0 q * f 0) ^ 2 +
      2 * (p 0 q * f 0) * (∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * f ⟨j'.val + 1, by omega⟩) +
      (∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * f ⟨j'.val + 1, by omega⟩) ^ 2 := by
    rw [hFT_eq]; ring
  have hdrop : ∑ j' : Fin rq, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
        ((specs j'.val).stepAvg (fun t =>
          (((specs j'.val).stateAt t s).m *
            ((T_op j'.val t).mat * (T_op j'.val t).mat)).trace.re) -
          (f ⟨j'.val + 1, by omega⟩) ^ 2) ≤
      ∑ j' : Fin rq, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
        (specs j'.val).stepAvg (fun t =>
          (((specs j'.val).stateAt t s).m *
            ((T_op j'.val t).mat * (T_op j'.val t).mat)).trace.re) :=
    Finset.sum_le_sum fun j' _ => mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (f ⟨j'.val + 1, by omega⟩)]) (sq_nonneg _)
  linarith

end MeasStepHelpers

/-! ## Section 4: General Measurable Lemma D.1 (`lem_feedback_noise_measurable`) -/

section MeasFeedbackNoise

/-- Public-averaged replay risk `E_pub[E_tp[V_r(X)]]` over a general measurable probability space `(Ω, pub)`. -/
def measAvgRisk {K m : ℕ} {Ω : Type} [MeasurableSpace Ω] (pub : Measure Ω)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, MeasReplayStepSpec K m (d ω j)) (r : ℕ)
    (X : Ω → SignVec K → ℝ) : ℝ :=
  ∫ ω, measPrefixAvg (specs ω) r (fun tp =>
    replayRisk (uniformSigns K) (measPrefixState (specs ω) r tp) (X ω)) ∂pub

/-- Public-averaged single-step replay gain `E_pub[E_tp[Γ_{j'}(X)]]` over `(Ω, pub)`. -/
def measAvgGain {K m : ℕ} {Ω : Type} [MeasurableSpace Ω] (pub : Measure Ω)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, MeasReplayStepSpec K m (d ω j)) (j' : ℕ)
    (X : Ω → SignVec K → ℝ) : ℝ :=
  ∫ ω, measPrefixAvg (specs ω) (j' + 1) (fun tp =>
    replayGain (uniformSigns K) (measPrefixState (specs ω) j' tp.1)
      ((specs ω j').stateAt tp.2) (X ω)) ∂pub

lemma integrable_measPrefixAvg_replayRisk_of_L2 {K m : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (pub : Measure Ω)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, MeasReplayStepSpec K m (d ω j)) (r : ℕ)
    (hB_meas : ∀ x : SignVec K → ℝ, AEStronglyMeasurable (fun ω =>
      measPrefixAvg (specs ω) r (fun tp =>
        replayRisk (uniformSigns K) (measPrefixState (specs ω) r tp) x)) pub)
    (X : Ω → SignVec K → ℝ)
    (hX_meas : ∀ sv, AEStronglyMeasurable (fun ω => X ω sv) pub)
    (hX_sq : ∀ sv, Integrable (fun ω => (X ω sv) ^ 2) pub) :
    Integrable (fun ω => measPrefixAvg (specs ω) r (fun tp =>
      replayRisk (uniformSigns K) (measPrefixState (specs ω) r tp) (X ω))) pub := by
  let e : SignVec K → SignVec K → ℝ := fun s₁ sv => if sv = s₁ then 1 else 0
  have hB_bilin : ∀ s₁ s₂ : SignVec K, AEStronglyMeasurable (fun ω =>
      measPrefixAvg (specs ω) r (fun tp =>
        replayRiskBilin (uniformSigns K) (measPrefixState (specs ω) r tp) (e s₁) (e s₂))) pub := by
    intro s₁ s₂
    have heq : (fun ω => measPrefixAvg (specs ω) r (fun tp =>
          replayRiskBilin (uniformSigns K) (measPrefixState (specs ω) r tp) (e s₁) (e s₂))) =
        fun ω => (measPrefixAvg (specs ω) r (fun tp =>
            replayRisk (uniformSigns K) (measPrefixState (specs ω) r tp) (fun sv => e s₁ sv + e s₂ sv)) -
          measPrefixAvg (specs ω) r (fun tp =>
            replayRisk (uniformSigns K) (measPrefixState (specs ω) r tp) (fun sv => e s₁ sv - e s₂ sv))) / 4 := by
      funext ω; unfold measPrefixAvg replayRiskBilin
      rw [integral_div, integral_sub (integrable_replayRisk_measPrefix _ _ _ _)
        (integrable_replayRisk_measPrefix _ _ _ _)]
    rw [heq]
    simp_rw [div_eq_mul_inv]
    exact ((hB_meas _).sub (hB_meas _)).mul_const _
  have hmeas : AEStronglyMeasurable (fun ω => measPrefixAvg (specs ω) r (fun tp =>
      replayRisk (uniformSigns K) (measPrefixState (specs ω) r tp) (X ω))) pub := by
    have heq : (fun ω => measPrefixAvg (specs ω) r (fun tp =>
          replayRisk (uniformSigns K) (measPrefixState (specs ω) r tp) (X ω))) =
        fun ω => ∑ s₁ : SignVec K, ∑ s₂ : SignVec K, X ω s₁ * X ω s₂ *
          measPrefixAvg (specs ω) r (fun tp =>
            replayRiskBilin (uniformSigns K) (measPrefixState (specs ω) r tp) (e s₁) (e s₂)) :=
      funext fun ω => measPrefixAvg_replayRisk_basis_expand (uniformSigns K) (specs ω) r (X ω)
    rw [heq]
    convert Finset.aestronglyMeasurable_sum Finset.univ (fun s₁ _ =>
      Finset.aestronglyMeasurable_sum Finset.univ fun s₂ _ =>
        ((hX_meas s₁).mul (hX_meas s₂)).mul (hB_bilin s₁ s₂)) using 1
    ext ω; simp [Finset.sum_apply]
  have hdom : Integrable (fun ω => ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * (X ω sv) ^ 2) pub :=
    integrable_finsetSum Finset.univ fun sv _ => (hX_sq sv).const_mul _
  refine Integrable.mono' hdom hmeas (Filter.Eventually.of_forall fun ω => ?_)
  have hnn : 0 ≤ measPrefixAvg (specs ω) r (fun tp =>
      replayRisk (uniformSigns K) (measPrefixState (specs ω) r tp) (X ω)) :=
    integral_nonneg fun tp => (replayRisk_hasPSDBilin _ _).nonneg _
  have hle : measPrefixAvg (specs ω) r (fun tp =>
      replayRisk (uniformSigns K) (measPrefixState (specs ω) r tp) (X ω)) ≤
      ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * (X ω sv) ^ 2 := by
    have h1 := integral_mono (integrable_replayRisk_measPrefix (uniformSigns K) (specs ω) r (X ω))
      (integrable_const (probExpect (uniformSigns K) (fun sv => (X ω sv) ^ 2)))
      (fun tp => (lem_gain_quad_form (uniformSigns K) (measPrefixState (specs ω) r tp) (fun _ => unitMState)).2.2 (X ω))
    rw [integral_const, probReal_univ, one_smul] at h1
    exact h1
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle

lemma integrable_measPrefixAvg_replayGain_of_L2 {K m : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (pub : Measure Ω)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, MeasReplayStepSpec K m (d ω j)) (j' : ℕ)
    (hB_meas : ∀ r' ∈ ({j', j' + 1} : Finset ℕ), ∀ x : SignVec K → ℝ, AEStronglyMeasurable (fun ω =>
      measPrefixAvg (specs ω) r' (fun tp =>
        replayRisk (uniformSigns K) (measPrefixState (specs ω) r' tp) x)) pub)
    (X : Ω → SignVec K → ℝ)
    (hX_meas : ∀ sv, AEStronglyMeasurable (fun ω => X ω sv) pub)
    (hX_sq : ∀ sv, Integrable (fun ω => (X ω sv) ^ 2) pub) :
    Integrable (fun ω => measPrefixAvg (specs ω) (j' + 1) (fun tp =>
      replayGain (uniformSigns K) (measPrefixState (specs ω) j' tp.1)
        ((specs ω j').stateAt tp.2) (X ω))) pub := by
  have heq : (fun ω => measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain (uniformSigns K) (measPrefixState (specs ω) j' tp.1)
          ((specs ω j').stateAt tp.2) (X ω))) =
      fun ω => measPrefixAvg (specs ω) j' (fun tp =>
          replayRisk (uniformSigns K) (measPrefixState (specs ω) j' tp) (X ω)) -
        measPrefixAvg (specs ω) (j' + 1) (fun tp =>
          replayRisk (uniformSigns K) (measPrefixState (specs ω) (j' + 1) tp) (X ω)) := by
    funext ω
    unfold measPrefixAvg replayGain
    have h1 : Integrable (fun tp : MeasStopPrefix (specs ω) (j' + 1) =>
        replayRisk (uniformSigns K) (measPrefixState (specs ω) j' tp.1) (X ω))
        (measPrefixMeasure (specs ω) (j' + 1)) :=
      measurePreserving_fst.integrable_comp_of_integrable
        (integrable_replayRisk_measPrefix (uniformSigns K) (specs ω) j' (X ω))
    have h2 : Integrable (fun tp : MeasStopPrefix (specs ω) (j' + 1) =>
        replayRisk (uniformSigns K) (measPrefixState (specs ω) (j' + 1) tp) (X ω))
        (measPrefixMeasure (specs ω) (j' + 1)) :=
      integrable_replayRisk_measPrefix (uniformSigns K) (specs ω) (j' + 1) (X ω)
    have hsub : (fun tp : MeasStopPrefix (specs ω) (j' + 1) =>
          replayRisk (uniformSigns K) (measPrefixState (specs ω) j' tp.1) (X ω) -
            replayRisk (uniformSigns K) (fun s => measPrefixState (specs ω) j' tp.1 s ⊗ᴹ (specs ω j').stateAt tp.2 s) (X ω)) =
        fun tp : MeasStopPrefix (specs ω) (j' + 1) =>
          replayRisk (uniformSigns K) (measPrefixState (specs ω) j' tp.1) (X ω) -
            replayRisk (uniformSigns K) (measPrefixState (specs ω) (j' + 1) tp) (X ω) := rfl
    rw [hsub, integral_sub h1 h2]
    congr 1
    exact measurePreserving_integral_comp measurePreserving_fst
      (measurable_replayRisk_measPrefix (uniformSigns K) (specs ω) j' (X ω)).aestronglyMeasurable
  rw [heq]
  exact (integrable_measPrefixAvg_replayRisk_of_L2 pub specs j' (hB_meas j' (by simp)) X hX_meas hX_sq).sub
    (integrable_measPrefixAvg_replayRisk_of_L2 pub specs (j' + 1) (hB_meas (j' + 1) (by simp)) X hX_meas hX_sq)

lemma measAvgGain_eq_sub {K m : ℕ} {Ω : Type} [MeasurableSpace Ω] (pub : Measure Ω)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, MeasReplayStepSpec K m (d ω j)) (j' : ℕ)
    (X : Ω → SignVec K → ℝ)
    (h1 : Integrable (fun ω => measPrefixAvg (specs ω) j' (fun tp =>
      replayRisk (uniformSigns K) (measPrefixState (specs ω) j' tp) (X ω))) pub)
    (h2 : Integrable (fun ω => measPrefixAvg (specs ω) (j' + 1) (fun tp =>
      replayRisk (uniformSigns K) (measPrefixState (specs ω) (j' + 1) tp) (X ω))) pub) :
    measAvgGain pub specs j' X = measAvgRisk pub specs j' X - measAvgRisk pub specs (j' + 1) X := by
  unfold measAvgGain measAvgRisk
  rw [← integral_sub h1 h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only [Pi.sub_apply]
  unfold measPrefixAvg replayGain
  have hi1 : Integrable (fun tp : MeasStopPrefix (specs ω) (j' + 1) =>
      replayRisk (uniformSigns K) (measPrefixState (specs ω) j' tp.1) (X ω))
      (measPrefixMeasure (specs ω) (j' + 1)) :=
    measurePreserving_fst.integrable_comp_of_integrable
      (integrable_replayRisk_measPrefix (uniformSigns K) (specs ω) j' (X ω))
  have hi2 : Integrable (fun tp : MeasStopPrefix (specs ω) (j' + 1) =>
      replayRisk (uniformSigns K) (measPrefixState (specs ω) (j' + 1) tp) (X ω))
      (measPrefixMeasure (specs ω) (j' + 1)) :=
    integrable_replayRisk_measPrefix (uniformSigns K) (specs ω) (j' + 1) (X ω)
  have hsub : (fun tp : MeasStopPrefix (specs ω) (j' + 1) =>
        replayRisk (uniformSigns K) (measPrefixState (specs ω) j' tp.1) (X ω) -
          replayRisk (uniformSigns K) (fun s => measPrefixState (specs ω) j' tp.1 s ⊗ᴹ (specs ω j').stateAt tp.2 s) (X ω)) =
      fun tp : MeasStopPrefix (specs ω) (j' + 1) =>
        replayRisk (uniformSigns K) (measPrefixState (specs ω) j' tp.1) (X ω) -
          replayRisk (uniformSigns K) (measPrefixState (specs ω) (j' + 1) tp) (X ω) := rfl
  rw [hsub, integral_sub hi1 hi2]
  congr 1
  exact measurePreserving_integral_comp measurePreserving_fst
    (measurable_replayRisk_measPrefix (uniformSigns K) (specs ω) j' (X ω)).aestronglyMeasurable

lemma measAvgRisk_nonneg {K m : ℕ} {Ω : Type} [MeasurableSpace Ω] (pub : Measure Ω)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, MeasReplayStepSpec K m (d ω j)) (r : ℕ) (X : Ω → SignVec K → ℝ) :
    0 ≤ measAvgRisk pub specs r X :=
  integral_nonneg fun _ω => integral_nonneg fun _tp => (replayRisk_hasPSDBilin _ _).nonneg _

lemma measAvgGain_nonneg {K m : ℕ} {Ω : Type} [MeasurableSpace Ω] (pub : Measure Ω)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, MeasReplayStepSpec K m (d ω j)) (j' : ℕ) (X : Ω → SignVec K → ℝ) :
    0 ≤ measAvgGain pub specs j' X :=
  integral_nonneg fun _ω => integral_nonneg fun _tp => (replayGain_hasPSDBilin _ _ _).nonneg _

lemma measAvgRisk_le_L2 {K m : ℕ} {Ω : Type} [MeasurableSpace Ω] (pub : Measure Ω)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, MeasReplayStepSpec K m (d ω j)) (r : ℕ) (X : Ω → SignVec K → ℝ)
    (hL : Integrable (fun ω => measPrefixAvg (specs ω) r (fun tp =>
      replayRisk (uniformSigns K) (measPrefixState (specs ω) r tp) (X ω))) pub)
    (hR : Integrable (fun ω => ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * (X ω sv) ^ 2) pub) :
    measAvgRisk pub specs r X ≤
      ∫ ω, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * (X ω sv) ^ 2 ∂pub := by
  refine integral_mono hL hR fun ω => ?_
  have h1 := integral_mono (integrable_replayRisk_measPrefix (uniformSigns K) (specs ω) r (X ω))
    (integrable_const (probExpect (uniformSigns K) (fun sv => (X ω sv) ^ 2)))
    (fun tp => (lem_gain_quad_form (uniformSigns K) (measPrefixState (specs ω) r tp) (fun _ => unitMState)).2.2 (X ω))
  rw [integral_const, probReal_univ, one_smul] at h1
  exact h1

private def signNoise {T K m : ℕ} {Ω : Type}
    (stepOf : Fin K → Fin (T + 1)) (coordOf : Fin K → Fin m) (coeff : Ω → Fin K → ℝ)
    (ω : Ω) (k : Fin (T + 1)) (i : Fin m) (sv : SignVec K) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
    coeff ω a * signCoord a sv

private def rowNoise {r g K m : ℕ} {γ : ℝ} {Ω : Type}
    (stepOf : Fin K → Fin (g * rotStep r γ + 1)) (coordOf : Fin K → Fin m) (coeff : Ω → Fin K → ℝ)
    (ω : Ω) (q : Fin (g + 1)) (i : Fin m) (sv : SignVec K) : ℝ :=
  ∑ k ∈ rowSupp r g γ q, rotp r g γ k q * signNoise stepOf coordOf coeff ω k i sv

private lemma aestronglyMeasurable_finset_sum {ι Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : Finset ι) (g : ι → Ω → ℝ) (hg : ∀ x ∈ S, AEStronglyMeasurable (g x) μ) :
    AEStronglyMeasurable (fun ω => ∑ x ∈ S, g x ω) μ := by
  have heq : (fun ω => ∑ x ∈ S, g x ω) = ∑ x ∈ S, g x := funext fun ω => (Finset.sum_apply ω S g).symm
  rw [heq]; exact Finset.aestronglyMeasurable_sum S hg

private lemma integrable_sq_finset_sum {ι Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : Finset ι) (g : ι → Ω → ℝ)
    (hgm : ∀ x ∈ S, AEStronglyMeasurable (g x) μ)
    (hgsq : ∀ x ∈ S, Integrable (fun ω => (g x ω) ^ 2) μ) :
    Integrable (fun ω => (∑ x ∈ S, g x ω) ^ 2) μ := by
  have hdom : Integrable (fun ω => (S.card : ℝ) * ∑ x ∈ S, (g x ω) ^ 2) μ :=
    (integrable_finsetSum S hgsq).const_mul (S.card : ℝ)
  refine Integrable.mono' hdom ((aestronglyMeasurable_finset_sum S g hgm).pow 2)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun x => g x ω)
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using hcs

private lemma integrable_mul_of_L2 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hfsq : Integrable (fun ω => (f ω) ^ 2) μ) (hgsq : Integrable (fun ω => (g ω) ^ 2) μ) :
    Integrable (fun ω => f ω * g ω) μ := by
  refine Integrable.mono' (hfsq.add hgsq) (hfm.mul hgm) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_le]; dsimp only [Pi.add_apply]
  constructor <;> nlinarith [sq_nonneg (f ω - g ω), sq_nonneg (f ω + g ω)]

/-- Step 1 of `lem_feedback_noise_measurable`: bounding active row-noise gains by `signCoord` gains. -/
private lemma mfb_step1_row_gain_le
    {r g K m : ℕ} {γ Λ : ℝ} {B : ℕ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hΛ : 1 ≤ Λ) (hB : Λ * (rotStep r γ : ℝ) ≤ (B : ℝ))
    {Ω : Type} [MeasurableSpace Ω] (pub : Measure Ω)
    (stepOf : Fin K → Fin (g * rotStep r γ + 1)) (coordOf : Fin K → Fin m) (coeff : Ω → Fin K → ℝ)
    (u ξ : Fin (g * rotStep r γ + 1) → ℝ)
    (hξ_pos : ∀ k, 0 < ξ k) (hξ_le_u : ∀ k, ξ k ≤ u k)
    (hξ_mono : Monotone ξ)
    (hξ_step : ∀ k j, k < j → pathGram (rotp r g γ) j k ≠ 0 → ξ j ≤ 2 * ξ k)
    (C_coeff : ℝ) (hCcoeff : 0 ≤ C_coeff)
    (hcoeff_sq : ∀ ω k i,
      ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i), (coeff ω a) ^ 2 ≤
        C_coeff / ((u k) ^ 2 * ((if k.val = 0 then rotStep r γ * B else B : ℕ) : ℝ)))
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, MeasReplayStepSpec K m (d ω j))
    (hcausal : ∀ ω (j' : ℕ), j' < g * rotStep r γ → ∀ (a : Fin K),
      j' + 1 ≤ (stepOf a).val → ∀ t s,
        (specs ω j').stateAt t (flipSign a s) = (specs ω j').stateAt t s)
    (j' : ℕ) (hj : j' < g * rotStep r γ)
    (hnRow_int : ∀ q : Fin (g + 1), ∀ i : Fin m, Integrable (fun ω =>
      measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain (uniformSigns K) (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2)
          (rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff ω q i))) pub)
    (hsign_int : ∀ a : Fin K, Integrable (fun ω =>
      measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain (uniformSigns K) (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2)
          (signCoord a))) pub) :
    let nRow := rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff
    Λ * (∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
          ∑ i : Fin m, measAvgGain pub specs j' (fun ω => nRow ω q i)) ≤
      (C_coeff / 32) * (γ ^ 2 / (ξ ⟨j' + 1, Nat.succ_lt_succ hj⟩) ^ 2) *
        ∑ a : Fin K, measAvgGain pub specs j' (fun _ => signCoord a) := by
  intro nRow
  let p_unif := uniformSigns K
  let s := rotStep r γ
  let T := g * s
  let p := rotp r g γ
  let jFin : Fin (T + 1) := ⟨j' + 1, Nat.succ_lt_succ hj⟩
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hξj_pos : 0 < ξ jFin := hξ_pos jFin
  have hpt : ∀ (ω : Ω) (tp : MeasStopPrefix (specs ω) (j' + 1)),
      Λ * (∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
            ∑ i : Fin m, replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i)) ≤
        (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) *
          ∑ a : Fin K, replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a) := by
    intro ω tp
    set τp := measPrefixState (specs ω) j' tp.1
    set τB := (specs ω j').stateAt tp.2
    have hQ := replayGain_hasPSDBilin p_unif τp τB
    have hfut : ∀ (a : Fin K), j' + 1 ≤ (stepOf a).val → replayGain p_unif τp τB (signCoord a) = 0 := by
      intro a ha
      have hprev : ∀ sv, τp (flipSign a sv) = τp sv := by
        have hgen : ∀ n (hn : n ≤ j') (tp' : MeasStopPrefix (specs ω) n) (sv : SignVec K),
            measPrefixState (specs ω) n tp' (flipSign a sv) = measPrefixState (specs ω) n tp' sv := by
          intro n; induction n with
          | zero => intro _ _ _; rfl
          | succ n ih =>
            intro hn tp' sv
            change measPrefixState (specs ω) n tp'.1 (flipSign a sv) ⊗ᴹ (specs ω n).stateAt tp'.2 (flipSign a sv) =
              measPrefixState (specs ω) n tp'.1 sv ⊗ᴹ (specs ω n).stateAt tp'.2 sv
            rw [ih (Nat.le_of_lt hn) tp'.1 sv, hcausal ω n (by omega) a (by omega) tp'.2 sv]
        exact hgen j' le_rfl tp.1
      exact replayGain_future_sign_eq_zero τp τB a hprev (hcausal ω j' hj a ha tp.2)
    have hqi : ∀ (q : Fin (g + 1)), j' < (rowLast r g γ q).val → ∀ (i : Fin m),
        replayGain p_unif τp τB (nRow ω q i) ≤
          ((C_coeff / (64 * Λ)) * (γ ^ 2 / (ξ jFin) ^ 2)) *
            ∑ k ∈ rowSupp r g γ q,
              ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
                replayGain p_unif τp τB (signCoord a) := by
      intro q hqj i
      let S_act := (rowSupp r g γ q).filter (fun k : Fin (T + 1) => k.val < j' + 1)
      have hn_split : nRow ω q i = fun sv =>
          (∑ k ∈ (rowSupp r g γ q).filter (fun k : Fin (T + 1) => ¬ k.val < j' + 1),
            ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
              (p k q * coeff ω a) * signCoord a sv) +
          (∑ k ∈ S_act, ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
            (p k q * coeff ω a) * signCoord a sv) := by
        funext sv; dsimp only [nRow, rowNoise, signNoise]
        have h1 : ∀ k : Fin (T + 1), rotp r g γ k q * ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
              coeff ω a * signCoord a sv =
            ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
              (p k q * coeff ω a) * signCoord a sv := fun k => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by dsimp only [p]; ring
        simp_rw [h1]; conv_rhs => rw [add_comm]
        exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have hfut_zero : replayGain p_unif τp τB (fun sv =>
            ∑ k ∈ (rowSupp r g γ q).filter (fun k : Fin (T + 1) => ¬ k.val < j' + 1),
              ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
                (p k q * coeff ω a) * signCoord a sv) = 0 := by
        have heq1 : (fun sv => ∑ k ∈ (rowSupp r g γ q).filter (fun k : Fin (T + 1) => ¬ k.val < j' + 1),
              ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
                (p k q * coeff ω a) * signCoord a sv) =
            fun sv => ∑ k ∈ (rowSupp r g γ q).filter (fun k : Fin (T + 1) => ¬ k.val < j' + 1),
              (1 : ℝ) * ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
                (p k q * coeff ω a) * signCoord a sv := funext fun sv => by
          simp_rw [one_mul]
        rw [heq1]
        refine hQ.zero_of_finset_sum _ (fun _ => (1 : ℝ)) _ fun k hk => ?_
        have hkge : j' + 1 ≤ k.val := by
          have := (Finset.mem_filter.mp hk).2; omega
        refine hQ.zero_of_finset_sum _ (fun a => p k q * coeff ω a) (fun a => signCoord a) fun a ha => ?_
        have hstep_a : stepOf a = k := (Finset.mem_filter.mp ha).2.1
        exact hfut a (by rw [hstep_a]; exact hkge)
      rw [hn_split, hQ.add_eq_of_zero hfut_zero]
      let A_act : Finset (Fin K) :=
        S_act.biUnion (fun k => Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i))
      have hdisj : Set.PairwiseDisjoint (↑S_act : Set (Fin (T + 1)))
          (fun k => Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i)) := by
        intro k₁ _ k₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]
        intro a ha1 ha2; exact hne ((Finset.mem_filter.mp ha1).2.1.symm.trans (Finset.mem_filter.mp ha2).2.1)
      have hrew_bi : (fun sv => ∑ k ∈ S_act,
            ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
              (p k q * coeff ω a) * signCoord a sv) =
          fun sv => ∑ a ∈ A_act, (p (stepOf a) q * coeff ω a) * signCoord a sv := by
        funext sv; dsimp only [A_act]; rw [Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a ha => ?_
        rw [(Finset.mem_filter.mp ha).2.1]
      rw [hrew_bi]
      have hcs := hQ.finset_sum_weighted_le A_act (fun a => p (stepOf a) q * coeff ω a) signCoord
      have hwt_le : ∑ a ∈ A_act, (p (stepOf a) q * coeff ω a) ^ 2 ≤
          (C_coeff / (64 * Λ)) * (γ ^ 2 / (ξ jFin) ^ 2) := by
        dsimp only [A_act]; rw [Finset.sum_biUnion hdisj]
        have hk_bound : ∀ k ∈ S_act,
            ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
              (p (stepOf a) q * coeff ω a) ^ 2 ≤
            (4 * C_coeff / (ξ jFin) ^ 2) * ((p k q) ^ 2 / ((if k.val = 0 then s * B else B : ℕ) : ℝ)) := by
          intro k hk
          have hk_supp : k ∈ rowSupp r g γ q := (Finset.mem_filter.mp hk).1
          have hk_lt : k.val < j' + 1 := (Finset.mem_filter.mp hk).2
          have hξ_ratio : ξ jFin ≤ 2 * ξ k :=
            scale_le_two_mul_of_mem_rowSupp hg hgr hγ0 hγ1 hξ_pos hξ_mono hξ_step q hk_supp
              (by simpa [Fin.le_def, jFin] using hqj)
          have huk_pos : 0 < u k := lt_of_lt_of_le (hξ_pos k) (hξ_le_u k)
          have hBk_pos : (0 : ℝ) < ((if k.val = 0 then s * B else B : ℕ) : ℝ) := by
            have hs_pos : 0 < s := (rotStep_bounds (le_trans hg hgr) hγ0 hγ1).1
            have hB_pos : 0 < B := by
              have : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le (mul_pos hΛ_pos (Nat.cast_pos.mpr hs_pos)) hB
              exact Nat.cast_pos.mp this
            split_ifs <;> positivity
          have hu_inv : 1 / (u k) ^ 2 ≤ 4 / (ξ jFin) ^ 2 := by
            have h1 : (ξ jFin) ^ 2 ≤ 4 * (u k) ^ 2 := by
              have hle : ξ jFin ≤ 2 * u k := hξ_ratio.trans (by linarith [hξ_le_u k])
              nlinarith [hξj_pos, huk_pos]
            rw [div_le_div_iff₀ (sq_pos_of_pos huk_pos) (sq_pos_of_pos hξj_pos)]; linarith
          calc ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
                  (p (stepOf a) q * coeff ω a) ^ 2
              = (p k q) ^ 2 * ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
                  (coeff ω a) ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => ?_
                rw [(Finset.mem_filter.mp ha).2.1, mul_pow]
            _ ≤ (p k q) ^ 2 * (C_coeff / ((u k) ^ 2 * ((if k.val = 0 then s * B else B : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left (hcoeff_sq ω k i) (sq_nonneg _)
            _ = (C_coeff * (1 / (u k) ^ 2)) * ((p k q) ^ 2 / ((if k.val = 0 then s * B else B : ℕ) : ℝ)) := by
                field_simp [huk_pos.ne', hBk_pos.ne']
            _ ≤ (C_coeff * (4 / (ξ jFin) ^ 2)) * ((p k q) ^ 2 / ((if k.val = 0 then s * B else B : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_inv hCcoeff) (by positivity)
            _ = (4 * C_coeff / (ξ jFin) ^ 2) * ((p k q) ^ 2 / ((if k.val = 0 then s * B else B : ℕ) : ℝ)) := by ring
        calc ∑ k ∈ S_act, ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
                (p (stepOf a) q * coeff ω a) ^ 2
            ≤ ∑ k ∈ S_act, (4 * C_coeff / (ξ jFin) ^ 2) * ((p k q) ^ 2 / ((if k.val = 0 then s * B else B : ℕ) : ℝ)) :=
              Finset.sum_le_sum hk_bound
          _ = (4 * C_coeff / (ξ jFin) ^ 2) * ∑ k ∈ S_act, (p k q) ^ 2 / ((if k.val = 0 then s * B else B : ℕ) : ℝ) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (4 * C_coeff / (ξ jFin) ^ 2) * ∑ k ∈ rowSupp r g γ q, (p k q) ^ 2 / ((if k.val = 0 then s * B else B : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
                (by positivity)
          _ ≤ (4 * C_coeff / (ξ jFin) ^ 2) * (γ ^ 2 / (256 * Λ)) :=
              mul_le_mul_of_nonneg_left (rotp_row_sum_sq_div_B hg hgr hγ0 hγ1 hΛ_pos hB q) (by positivity)
          _ = (C_coeff / (64 * Λ)) * (γ ^ 2 / (ξ jFin) ^ 2) := by ring
      have hgain_sub : ∑ a ∈ A_act, replayGain p_unif τp τB (signCoord a) ≤
          ∑ k ∈ rowSupp r g γ q,
            ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
              replayGain p_unif τp τB (signCoord a) := by
        dsimp only [A_act]; rw [Finset.sum_biUnion hdisj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => Finset.sum_nonneg fun _ _ => hQ.nonneg _
      exact hcs.trans ((mul_le_mul_of_nonneg_right hwt_le (Finset.sum_nonneg fun _ _ => hQ.nonneg _)).trans
        (mul_le_mul_of_nonneg_left hgain_sub (by positivity)))
    have hsum_qi : ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
          ∑ i : Fin m, replayGain p_unif τp τB (nRow ω q i) ≤
        ((C_coeff / (64 * Λ)) * (γ ^ 2 / (ξ jFin) ^ 2)) *
          ∑ q : Fin (g + 1), ∑ i : Fin m, ∑ k ∈ rowSupp r g γ q,
            ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
              replayGain p_unif τp τB (signCoord a) := by
      calc ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
              ∑ i : Fin m, replayGain p_unif τp τB (nRow ω q i)
          ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
              ∑ i : Fin m, ((C_coeff / (64 * Λ)) * (γ ^ 2 / (ξ jFin) ^ 2)) *
                ∑ k ∈ rowSupp r g γ q,
                  ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
                    replayGain p_unif τp τB (signCoord a) :=
            Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun i _ => hqi q (Finset.mem_filter.mp hq).2 i
        _ = ((C_coeff / (64 * Λ)) * (γ ^ 2 / (ξ jFin) ^ 2)) *
              ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
                ∑ i : Fin m, ∑ k ∈ rowSupp r g γ q,
                  ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
                    replayGain p_unif τp τB (signCoord a) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hQ.nonneg _)
            (by positivity)
    have hrow_card : ∑ q : Fin (g + 1), ∑ i : Fin m, ∑ k ∈ rowSupp r g γ q,
          ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
            replayGain p_unif τp τB (signCoord a) ≤
        2 * ∑ a : Fin K, replayGain p_unif τp τB (signCoord a) := by
      have hre : ∑ q : Fin (g + 1), ∑ i : Fin m, ∑ k ∈ rowSupp r g γ q,
            ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
              replayGain p_unif τp τB (signCoord a) =
          ∑ a : Fin K, (((Finset.univ.filter (fun q : Fin (g + 1) => p (stepOf a) q ≠ 0)).card : ℝ) *
            replayGain p_unif τp τB (signCoord a)) := by
        have hstep1 : ∀ q : Fin (g + 1),
            ∑ i : Fin m, ∑ k ∈ rowSupp r g γ q,
              ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
                replayGain p_unif τp τB (signCoord a) =
            ∑ a : Fin K, if p (stepOf a) q ≠ 0 then replayGain p_unif τp τB (signCoord a) else 0 := fun q => by
          rw [Finset.sum_comm]
          have hfib : ∀ k ∈ rowSupp r g γ q,
              ∑ i : Fin m, ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
                replayGain p_unif τp τB (signCoord a) =
              ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k),
                replayGain p_unif τp τB (signCoord a) := fun k _ => by
            have h1 := Finset.sum_fiberwise_of_maps_to
              (s := Finset.univ.filter (fun a : Fin K => stepOf a = k))
              (t := Finset.univ) (g := coordOf) (fun _ _ => Finset.mem_univ _)
              (fun a => replayGain p_unif τp τB (signCoord a))
            rw [← h1]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr ?_ (fun _ _ => rfl)
            ext a; simp [Finset.mem_filter]
          rw [Finset.sum_congr rfl hfib, ← Finset.sum_biUnion]
          · have hS : (rowSupp r g γ q).biUnion (fun k => Finset.univ.filter (fun a : Fin K => stepOf a = k)) =
                Finset.univ.filter (fun a : Fin K => p (stepOf a) q ≠ 0) := by
              ext a; simp only [Finset.mem_biUnion, rowSupp, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨_, h1, h2⟩ => h2 ▸ h1, fun h => ⟨stepOf a, h, rfl⟩⟩
            rw [hS, Finset.sum_filter]
          · intro k₁ _ k₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]
            intro a ha1 ha2; exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
        simp_rw [hstep1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hre, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (hQ.nonneg _)
      exact_mod_cast rotp_step_row_card_le_two hg hgr hγ0 hγ1 (stepOf a)
    have hcomb := (mul_le_mul_of_nonneg_left hsum_qi hΛ_pos.le).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrow_card (by positivity)) hΛ_pos.le)
    have hcoef : Λ * ((C_coeff / (64 * Λ)) * (γ ^ 2 / (ξ jFin) ^ 2) *
        (2 * ∑ a : Fin K, replayGain p_unif τp τB (signCoord a))) =
        (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) *
          ∑ a : Fin K, replayGain p_unif τp τB (signCoord a) := by
      field_simp [hΛ_pos.ne', hξj_pos.ne']; ring
    linarith
  have hω : ∀ ω : Ω,
      Λ * (∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
            ∑ i : Fin m, measPrefixAvg (specs ω) (j' + 1) (fun tp =>
              replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i))) ≤
        (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) *
          ∑ a : Fin K, measPrefixAvg (specs ω) (j' + 1) (fun tp =>
            replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a)) := by
    intro ω
    have hL_int : Integrable (fun tp => Λ * ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
        ∑ i : Fin m, replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i))
        (measPrefixMeasure (specs ω) (j' + 1)) :=
      (integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun i _ =>
        integrable_replayGain_measPrefix p_unif (specs ω) j' (nRow ω q i)).const_mul Λ
    have hR_int : Integrable (fun tp => (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) *
        ∑ a : Fin K, replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a))
        (measPrefixMeasure (specs ω) (j' + 1)) :=
      (integrable_finsetSum _ fun a _ =>
        integrable_replayGain_measPrefix p_unif (specs ω) j' (signCoord a)).const_mul _
    have hm := integral_mono hL_int hR_int (hpt ω)
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum _ (fun q _ => integrable_finsetSum _ fun i _ =>
        integrable_replayGain_measPrefix p_unif (specs ω) j' (nRow ω q i)),
      integral_finsetSum _ (fun a _ =>
        integrable_replayGain_measPrefix p_unif (specs ω) j' (signCoord a))] at hm
    have hinner : ∀ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
        ∫ tp, (∑ i : Fin m, replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i))
          ∂(measPrefixMeasure (specs ω) (j' + 1)) =
        ∑ i : Fin m, measPrefixAvg (specs ω) (j' + 1) (fun tp =>
          replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i)) := fun q _ =>
      integral_finsetSum _ fun i _ => integrable_replayGain_measPrefix p_unif (specs ω) j' (nRow ω q i)
    rw [Finset.sum_congr rfl hinner] at hm
    exact hm
  have hpub_L : Integrable (fun ω => Λ * ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
      ∑ i : Fin m, measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i))) pub :=
    (integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun i _ => hnRow_int q i).const_mul Λ
  have hpub_R : Integrable (fun ω => (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) *
      ∑ a : Fin K, measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a))) pub :=
    (integrable_finsetSum _ fun a _ => hsign_int a).const_mul _
  have hm := integral_mono hpub_L hpub_R hω
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun q _ => integrable_finsetSum _ fun i _ => hnRow_int q i),
    integral_finsetSum _ (fun a _ => hsign_int a)] at hm
  have hinner : ∀ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
      ∫ ω, (∑ i : Fin m, measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i))) ∂pub =
      ∑ i : Fin m, measAvgGain pub specs j' (fun ω => nRow ω q i) := fun q _ =>
    integral_finsetSum _ fun i _ => hnRow_int q i
  rw [Finset.sum_congr rfl hinner] at hm
  exact hm

/-- Step 3 of `lem_feedback_noise_measurable`: causal decomposition of `Γ_{j'}(ĉ_j)`. -/
private lemma mfb_step3_cHat_decomp
    {r g K m : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {Ω : Type} [MeasurableSpace Ω] (pub : Measure Ω)
    (stepOf : Fin K → Fin (g * rotStep r γ + 1)) (coordOf : Fin K → Fin m) (coeff : Ω → Fin K → ℝ)
    (b : Fin m → ℝ)
    (f β z : Ω → Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ)
    (hf0_const : ∀ ω i s₁ s₂, f ω 0 i s₁ = f ω 0 i s₂)
    (hβ0_const : ∀ ω i s₁ s₂, β ω 0 i s₁ = β ω 0 i s₂)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, MeasReplayStepSpec K m (d ω j))
    (hcausal : ∀ ω (j' : ℕ), j' < g * rotStep r γ → ∀ (a : Fin K),
      j' + 1 ≤ (stepOf a).val → ∀ t s, (specs ω j').stateAt t (flipSign a s) = (specs ω j').stateAt t s)
    (j' : ℕ) (hj : j' < g * rotStep r γ)
    (hcHat_int : ∀ i : Fin m, Integrable (fun ω =>
      measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain (uniformSigns K) (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2)
          (fun sv => pathPred (rotp r g γ) (fun k i' =>
            b i' + f ω k i' sv + β ω k i' sv + signNoise stepOf coordOf coeff ω k i' sv + z ω k i' sv)
            ⟨j' + 1, by omega⟩ i))) pub)
    (hnRow_int : ∀ q : Fin (g + 1), ∀ i : Fin m, Integrable (fun ω =>
      measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain (uniformSigns K) (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2)
          (rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff ω q i))) pub)
    (hdVec_int : ∀ k : Fin (g * rotStep r γ + 1), ∀ i : Fin m, Integrable (fun ω =>
      measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain (uniformSigns K) (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2)
          (fun sv => z ω k i sv + if 0 < k.val then β ω k i sv else 0))) pub)
    (hF'_int : ∀ q : Fin (g + 1), ∀ i : Fin m, Integrable (fun ω =>
      measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain (uniformSigns K) (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2)
          (fun sv => ∑ k ∈ Finset.univ.filter (fun k : Fin (g * rotStep r γ + 1) => 0 < k.val ∧ k.val ≤ j'),
            rotp r g γ k q * f ω k i sv))) pub) :
    let p := rotp r g γ
    let s := rotStep r γ
    let T := g * s
    let n := signNoise stepOf coordOf coeff
    let y : Ω → Fin (T + 1) → Fin m → SignVec K → ℝ := fun ω k i sv =>
      b i + f ω k i sv + β ω k i sv + n ω k i sv + z ω k i sv
    let dVec : Ω → Fin (T + 1) → Fin m → SignVec K → ℝ := fun ω k i sv =>
      z ω k i sv + if 0 < k.val then β ω k i sv else 0
    let F' : Ω → Fin (g + 1) → Fin m → SignVec K → ℝ := fun ω q i sv =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j'), p k q * f ω k i sv
    ∑ i : Fin m, measAvgGain pub specs j' (fun ω sv => pathPred p (fun k i' => y ω k i' sv) ⟨j' + 1, by omega⟩ i) ≤
      3 * (∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
            ∑ i : Fin m, measAvgGain pub specs j' (fun ω => rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff ω q i)) +
      3 * (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
        vecNormSq (p k) * ∑ i : Fin m, measAvgGain pub specs j' (fun ω => dVec ω k i) +
      3 * ∑ q : Fin (g + 1), ∑ i : Fin m, measAvgGain pub specs j' (fun ω => F' ω q i) := by
  intro p s T n y dVec F'
  let p_unif := uniformSigns K
  let jFin : Fin (T + 1) := ⟨j' + 1, Nat.succ_lt_succ hj⟩
  have hj_pos : 0 < jFin.val := Nat.succ_pos j'
  have hgeom := rotp_step_geom hg hgr hγ0 hγ1 jFin hj_pos
  have hw_pos : 0 < pathWeight p jFin := lt_of_lt_of_le (by positivity) hgeom.2.2.2.2.1
  have hnormSq_div_w : vecNormSq (p jFin) / (pathWeight p jFin) ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hw_pos)]
    have hnn : 0 ≤ vecNormSq (p jFin) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 := sq_le_sq' (by linarith [Real.sqrt_nonneg (vecNormSq (p jFin))]) hgeom.2.2.2.2.2.2.1
    rwa [Real.sq_sqrt hnn] at h1
  let nRow := rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff
  have hpt : ∀ (ω : Ω) (tp : MeasStopPrefix (specs ω) (j' + 1)) (i : Fin m),
      let τp := measPrefixState (specs ω) j' tp.1
      let τB := (specs ω j').stateAt tp.2
      replayGain p_unif τp τB (fun sv => pathPred p (fun k i' => y ω k i' sv) jFin i) ≤
        3 * (∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
              replayGain p_unif τp τB (nRow ω q i)) +
        3 * (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
          vecNormSq (p k) * replayGain p_unif τp τB (dVec ω k i) +
        3 * ∑ q : Fin (g + 1), replayGain p_unif τp τB (F' ω q i) := by
    intro ω tp i τp τB
    have hQ := replayGain_hasPSDBilin p_unif τp τB
    have hfut0 : ∀ a : Fin K, j' + 1 ≤ (stepOf a).val → replayGain p_unif τp τB (signCoord a) = 0 := by
      intro a ha
      have hprev_inv : ∀ (r' : ℕ) (hr' : r' ≤ j') (tp' : MeasStopPrefix (specs ω) r') (sv : SignVec K),
          measPrefixState (specs ω) r' tp' (flipSign a sv) = measPrefixState (specs ω) r' tp' sv := by
        intro r'; induction r' with
        | zero => intro _ _ _; rfl
        | succ r' ih =>
          intro hr' tp' sv; dsimp only [measPrefixState]
          rw [ih (by omega) tp'.1 sv, hcausal ω r' (by omega) a (by omega) tp'.2 sv]
      exact replayGain_future_sign_eq_zero τp τB a (fun sv => hprev_inv j' le_rfl tp.1 sv)
        (fun sv => hcausal ω j' hj a ha tp.2 sv)
    let Term1 : SignVec K → ℝ := fun sv =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k < jFin ∧ pathGram p jFin k ≠ 0),
        pathCoeff p jFin k * dVec ω k i sv
    let Term2 : SignVec K → ℝ := fun sv =>
      -(1 / pathWeight p jFin) * ∑ q : Fin (g + 1), p jFin q * F' ω q i sv
    let Term3 : SignVec K → ℝ := fun sv =>
      -(1 / pathWeight p jFin) *
        ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
          p jFin q * nRow ω q i sv
    let c0_val : ℝ := b i + pathCoeff p jFin 0 * (f ω 0 i (fun _ => false) + β ω 0 i (fun _ => false))
    let Fut : SignVec K → ℝ := fun sv =>
      (1 / pathWeight p jFin) *
        ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
          p jFin q * ∑ k ∈ (rowSupp r g γ q).filter (fun k : Fin (T + 1) => jFin ≤ k),
            p k q * n ω k i sv
    have hdecomp_sv : ∀ sv : SignVec K,
        pathPred p (fun k i' => y ω k i' sv) jFin i = c0_val + Fut sv + (Term1 sv + Term2 sv + Term3 sv) := by
      intro sv; unfold pathPred
      have ha_sum := pathCoeff_sum_eq_one p jFin hw_pos.ne'
      have hlt_eq : Finset.univ.filter (· < jFin) =
          insert 0 (Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j')) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, Fin.ext_iff, Fin.val_zero, jFin]; omega
      have hnot0 : (0 : Fin (T + 1)) ∉ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j') := by simp
      have hT1 : Term1 sv = ∑ k ∈ Finset.univ.filter (· < jFin), pathCoeff p jFin k * dVec ω k i sv := by
        dsimp only [Term1]
        refine Finset.sum_subset (fun k hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.1) ?_
        intro k hk hnot; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hnot
        have hK0 : pathGram p jFin k = 0 := by by_contra hne; exact hnot ⟨hk, hne⟩
        simp [pathCoeff, hK0]
      have hT2 : Term2 sv = ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j'),
          pathCoeff p jFin k * f ω k i sv := by
        dsimp only [Term2, F']; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold pathCoeff pathGram vecDot
        rw [neg_div, neg_mul, Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q _ => by ring
      have hT3_Fut : Fut sv + Term3 sv = ∑ k ∈ Finset.univ.filter (· < jFin), pathCoeff p jFin k * n ω k i sv := by
        have hsub_q : ∀ q : Fin (g + 1),
            (∑ k ∈ (rowSupp r g γ q).filter (fun k => jFin ≤ k), p k q * n ω k i sv) -
            (∑ k ∈ rowSupp r g γ q, p k q * n ω k i sv) =
            -(∑ k ∈ (rowSupp r g γ q).filter (fun k => k < jFin), p k q * n ω k i sv) := by
          intro q
          have hpart := Finset.sum_filter_add_sum_filter_not (rowSupp r g γ q) (fun k => k < jFin)
            (fun k => p k q * n ω k i sv)
          have hnot_lt : (rowSupp r g γ q).filter (fun k => ¬ k < jFin) =
              (rowSupp r g γ q).filter (fun k => jFin ≤ k) := by ext k; simp [not_lt]
          rw [hnot_lt] at hpart; linarith
        have hcomb : Fut sv + Term3 sv =
            (1 / pathWeight p jFin) *
              ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
                p jFin q * -(∑ k ∈ (rowSupp r g γ q).filter (fun k => k < jFin), p k q * n ω k i sv) := by
          dsimp only [Fut, Term3, nRow, rowNoise]
          rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun q _ => ?_; rw [← mul_sub, hsub_q q]
        rw [hcomb]
        have hdrop_q : ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
              p jFin q * -(∑ k ∈ (rowSupp r g γ q).filter (fun k => k < jFin), p k q * n ω k i sv) =
            ∑ q : Fin (g + 1), p jFin q * -(∑ k ∈ Finset.univ.filter (· < jFin), p k q * n ω k i sv) := by
          calc ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
                p jFin q * -(∑ k ∈ (rowSupp r g γ q).filter (fun k => k < jFin), p k q * n ω k i sv)
              = ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
                p jFin q * -(∑ k ∈ Finset.univ.filter (· < jFin), p k q * n ω k i sv) := by
                refine Finset.sum_congr rfl fun q _ => ?_; congr 1; congr 1
                refine Finset.sum_subset (fun k hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.2) ?_
                intro k hk hnot; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowSupp] at hk hnot
                have hpk0 : p k q = 0 := by by_contra hne; exact hnot ⟨hne, hk⟩
                rw [hpk0, zero_mul]
            _ = ∑ q : Fin (g + 1), p jFin q * -(∑ k ∈ Finset.univ.filter (· < jFin), p k q * n ω k i sv) := by
                refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
                have hpj0 : p jFin q = 0 := by
                  by_contra hne
                  have hle := mem_rowSupp_le_rowLast hg hgr hγ0 hγ1 q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
                  rw [Fin.le_def] at hle; dsimp [jFin] at hle; omega
                rw [hpj0, zero_mul]
        rw [hdrop_q]
        calc (1 / pathWeight p jFin) * ∑ q : Fin (g + 1), p jFin q * -(∑ k ∈ Finset.univ.filter (· < jFin), p k q * n ω k i sv)
            = ∑ q : Fin (g + 1), ∑ k ∈ Finset.univ.filter (· < jFin),
                (-(1 / pathWeight p jFin) * (p jFin q * p k q)) * n ω k i sv := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
              rw [mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ k ∈ Finset.univ.filter (· < jFin), ∑ q : Fin (g + 1),
                (-(1 / pathWeight p jFin) * (p jFin q * p k q)) * n ω k i sv := Finset.sum_comm
          _ = ∑ k ∈ Finset.univ.filter (· < jFin), pathCoeff p jFin k * n ω k i sv := by
              refine Finset.sum_congr rfl fun k _ => ?_
              unfold pathCoeff pathGram vecDot
              rw [neg_div, neg_mul, Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun q _ => by ring
      rw [hT1, hT2]
      have hstep_sum : ∑ k ∈ Finset.univ.filter (· < jFin), pathCoeff p jFin k * y ω k i sv =
          (∑ k ∈ Finset.univ.filter (· < jFin), pathCoeff p jFin k) * b i +
          (∑ k ∈ Finset.univ.filter (· < jFin), pathCoeff p jFin k * (f ω k i sv + (if k.val = 0 then β ω 0 i sv else 0))) +
          (∑ k ∈ Finset.univ.filter (· < jFin), pathCoeff p jFin k * dVec ω k i sv) +
          (∑ k ∈ Finset.univ.filter (· < jFin), pathCoeff p jFin k * n ω k i sv) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [y, dVec]
        by_cases hk0 : k.val = 0
        · have hk : k = 0 := Fin.ext hk0; subst hk; simp; ring
        · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0; simp only [hk0, hkpos, ↓reduceIte]; ring
      have hfirst : ∑ k ∈ Finset.univ.filter (· < jFin), pathCoeff p jFin k * (f ω k i sv + (if k.val = 0 then β ω 0 i sv else 0)) =
          pathCoeff p jFin 0 * (f ω 0 i (fun _ => false) + β ω 0 i (fun _ => false)) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j'), pathCoeff p jFin k * f ω k i sv := by
        rw [hlt_eq, Finset.sum_insert hnot0]
        simp only [Fin.val_zero, ↓reduceIte]
        rw [hf0_const ω i sv (fun _ => false), hβ0_const ω i sv (fun _ => false)]
        congr 1; refine Finset.sum_congr rfl fun k hk => ?_
        have hkpos : 0 < k.val := (Finset.mem_filter.mp hk).2.1
        simp [hkpos.ne']
      rw [hstep_sum, ha_sum, one_mul, hfirst]
      dsimp only [c0_val]; linarith [hT3_Fut]
    have hFut_zero : replayGain p_unif τp τB Fut = 0 := by
      dsimp only [Fut]; rw [hQ.scale]
      suffices h0 : replayGain p_unif τp τB (fun sv =>
          ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
            p jFin q * ∑ k ∈ (rowSupp r g γ q).filter (fun k : Fin (T + 1) => jFin ≤ k), p k q * n ω k i sv) = 0 by
        rw [h0, mul_zero]
      refine hQ.zero_of_finset_sum _ (fun q => p jFin q) _ fun q _ => ?_
      refine hQ.zero_of_finset_sum _ (fun k => p k q) (fun k => n ω k i) fun k hk => ?_
      have hkge : j' + 1 ≤ k.val := (Finset.mem_filter.mp hk).2
      refine hQ.zero_of_finset_sum _ (fun a => coeff ω a) (fun a => signCoord a) fun a ha => ?_
      have hstep_a : stepOf a = k := (Finset.mem_filter.mp ha).2.1
      exact hfut0 a (by rw [hstep_a]; exact hkge)
    have hdrop : replayGain p_unif τp τB (fun sv => pathPred p (fun k i' => y ω k i' sv) jFin i) =
        replayGain p_unif τp τB (fun sv => Term1 sv + Term2 sv + Term3 sv) := by
      have h1 : (fun sv => pathPred p (fun k i' => y ω k i' sv) jFin i) =
          fun sv => (Fut sv + (Term1 sv + Term2 sv + Term3 sv)) + c0_val :=
        funext fun sv => by rw [hdecomp_sv sv]; ring
      rw [h1, replayGain_add_const, hQ.add_eq_of_zero hFut_zero]
    rw [hdrop]
    have h3sum := hQ.three_sum_le Term1 Term2 Term3
    have hB3 : replayGain p_unif τp τB Term3 ≤
        ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
          replayGain p_unif τp τB (nRow ω q i) := by
      dsimp only [Term3]; rw [hQ.scale]
      have hcs := hQ.finset_sum_weighted_le
        (Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val))
        (fun q => p jFin q) (fun q => nRow ω q i)
      have hsum_p : ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
          (p jFin q) ^ 2 ≤ vecNormSq (p jFin) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      have hnn_sum : 0 ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
          replayGain p_unif τp τB (nRow ω q i) := Finset.sum_nonneg fun _ _ => hQ.nonneg _
      calc (-(1 / pathWeight p jFin)) ^ 2 * _
          ≤ (vecNormSq (p jFin) / (pathWeight p jFin) ^ 2) *
              ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
                replayGain p_unif τp τB (nRow ω q i) := by
            calc (-(1 / pathWeight p jFin)) ^ 2 * _
                = (1 / (pathWeight p jFin) ^ 2) * _ := by ring
              _ ≤ (1 / (pathWeight p jFin) ^ 2) * (vecNormSq (p jFin) *
                    ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
                      replayGain p_unif τp τB (nRow ω q i)) :=
                  mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hsum_p hnn_sum))
                    (by positivity)
              _ = _ := by ring
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hnormSq_div_w hnn_sum
        _ = _ := one_mul _
    have hB2 : replayGain p_unif τp τB Term2 ≤ ∑ q : Fin (g + 1), replayGain p_unif τp τB (F' ω q i) := by
      dsimp only [Term2]; rw [hQ.scale]
      have hcs := hQ.finset_sum_weighted_le Finset.univ (fun q => p jFin q) (fun q => F' ω q i)
      have hnn_sum : 0 ≤ ∑ q : Fin (g + 1), replayGain p_unif τp τB (F' ω q i) := Finset.sum_nonneg fun _ _ => hQ.nonneg _
      calc (-(1 / pathWeight p jFin)) ^ 2 * _
          ≤ (vecNormSq (p jFin) / (pathWeight p jFin) ^ 2) * ∑ q : Fin (g + 1), replayGain p_unif τp τB (F' ω q i) := by
            calc (-(1 / pathWeight p jFin)) ^ 2 * _
                = (1 / (pathWeight p jFin) ^ 2) * _ := by ring
              _ ≤ (1 / (pathWeight p jFin) ^ 2) * (vecNormSq (p jFin) *
                    ∑ q : Fin (g + 1), replayGain p_unif τp τB (F' ω q i)) :=
                  mul_le_mul_of_nonneg_left hcs (by positivity)
              _ = _ := by ring
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hnormSq_div_w hnn_sum
        _ = _ := one_mul _
    have hB1 : replayGain p_unif τp τB Term1 ≤
        (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
          vecNormSq (p k) * replayGain p_unif τp τB (dVec ω k i) := by
      let Snb := Finset.univ.filter (fun k : Fin (T + 1) => k < jFin ∧ pathGram p jFin k ≠ 0)
      rw [show Term1 = fun sv => ∑ k ∈ Snb, (1 : ℝ) * (fun sv' => pathCoeff p jFin k * dVec ω k i sv') sv from
        funext fun sv => by simp [Term1, Snb]]
      have hcs := hQ.finset_sum_weighted_le Snb (fun _ => (1 : ℝ)) (fun k sv => pathCoeff p jFin k * dVec ω k i sv)
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hcard : (Snb.card : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast rotp_prev_neighbors_card_le hg hgr hγ0 hγ1 jFin hj_pos
      have hsum_le : ∑ k ∈ Snb, replayGain p_unif τp τB (fun sv => pathCoeff p jFin k * dVec ω k i sv) ≤
          ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
            vecNormSq (p k) * replayGain p_unif τp τB (dVec ω k i) := by
        calc ∑ k ∈ Snb, replayGain p_unif τp τB (fun sv => pathCoeff p jFin k * dVec ω k i sv)
            = ∑ k ∈ Snb, (pathCoeff p jFin k) ^ 2 * replayGain p_unif τp τB (dVec ω k i) :=
              Finset.sum_congr rfl fun k _ => hQ.scale _ _
          _ ≤ ∑ k ∈ Snb, vecNormSq (p k) * replayGain p_unif τp τB (dVec ω k i) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (by
                have habs := rotp_abs_pathCoeff_le_norm hg hgr hγ0 hγ1 jFin k hj_pos
                have hnn : 0 ≤ vecNormSq (p k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
                have hsq : (pathCoeff p jFin k) ^ 2 ≤ (Real.sqrt (vecNormSq (p k))) ^ 2 := by
                  refine sq_le_sq.mpr ?_
                  rwa [abs_of_nonneg (Real.sqrt_nonneg _)]
                rwa [Real.sq_sqrt hnn] at hsq) (hQ.nonneg _)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk => by simp only [Snb, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, jFin] at hk ⊢; exact hk.1)
              (fun k _ _ => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hQ.nonneg _))
      exact hcs.trans ((mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => hQ.nonneg _)).trans
        (mul_le_mul_of_nonneg_left hsum_le (by positivity)))
    linarith
  have hE_i : ∀ i : Fin m,
      measAvgGain pub specs j' (fun ω sv => pathPred p (fun k i' => y ω k i' sv) jFin i) ≤
        3 * (∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
              measAvgGain pub specs j' (fun ω => nRow ω q i)) +
        3 * (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
          vecNormSq (p k) * measAvgGain pub specs j' (fun ω => dVec ω k i) +
        3 * ∑ q : Fin (g + 1), measAvgGain pub specs j' (fun ω => F' ω q i) := by
    intro i
    have hω_i : ∀ ω : Ω,
        measPrefixAvg (specs ω) (j' + 1) (fun tp =>
          replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2)
            (fun sv => pathPred p (fun k i' => y ω k i' sv) jFin i)) ≤
        3 * (∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
              measPrefixAvg (specs ω) (j' + 1) (fun tp =>
                replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i))) +
        3 * (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
          vecNormSq (p k) * measPrefixAvg (specs ω) (j' + 1) (fun tp =>
            replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (dVec ω k i)) +
        3 * ∑ q : Fin (g + 1), measPrefixAvg (specs ω) (j' + 1) (fun tp =>
          replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (F' ω q i)) := by
      intro ω
      let fA : MeasStopPrefix (specs ω) (j' + 1) → ℝ := fun tp =>
        3 * ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
          replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i)
      let fB : MeasStopPrefix (specs ω) (j' + 1) → ℝ := fun tp =>
        3 * (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
          vecNormSq (p k) * replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (dVec ω k i)
      let fC : MeasStopPrefix (specs ω) (j' + 1) → ℝ := fun tp =>
        3 * ∑ q : Fin (g + 1), replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (F' ω q i)
      have hfA : Integrable fA (measPrefixMeasure (specs ω) (j' + 1)) :=
        (integrable_finsetSum _ fun q _ => integrable_replayGain_measPrefix p_unif (specs ω) j' (nRow ω q i)).const_mul 3
      have hfB : Integrable fB (measPrefixMeasure (specs ω) (j' + 1)) :=
        (integrable_finsetSum _ fun k _ => (integrable_replayGain_measPrefix p_unif (specs ω) j' (dVec ω k i)).const_mul _).const_mul _
      have hfC : Integrable fC (measPrefixMeasure (specs ω) (j' + 1)) :=
        (integrable_finsetSum _ fun q _ => integrable_replayGain_measPrefix p_unif (specs ω) j' (F' ω q i)).const_mul 3
      have hm : measPrefixAvg (specs ω) (j' + 1) (fun tp =>
            replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2)
              (fun sv => pathPred p (fun k i' => y ω k i' sv) jFin i)) ≤
          ∫ tp, (fA tp + fB tp + fC tp) ∂(measPrefixMeasure (specs ω) (j' + 1)) :=
        integral_mono (integrable_replayGain_measPrefix p_unif (specs ω) j' _)
          ((hfA.add hfB).add hfC) (fun tp => hpt ω tp i)
      rw [integral_add (f := fun tp => fA tp + fB tp) (g := fC) (hfA.add hfB) hfC,
        integral_add (f := fA) (g := fB) hfA hfB] at hm
      have hA_eq : ∫ tp, fA tp ∂(measPrefixMeasure (specs ω) (j' + 1)) =
          3 * ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
            measPrefixAvg (specs ω) (j' + 1) (fun tp =>
              replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i)) := by
        dsimp only [fA]; rw [integral_const_mul,
          integral_finsetSum _ (fun q _ => integrable_replayGain_measPrefix p_unif (specs ω) j' (nRow ω q i))]; rfl
      have hB_eq : ∫ tp, fB tp ∂(measPrefixMeasure (specs ω) (j' + 1)) =
          3 * (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
            vecNormSq (p k) * measPrefixAvg (specs ω) (j' + 1) (fun tp =>
              replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (dVec ω k i)) := by
        dsimp only [fB]; rw [integral_const_mul,
          integral_finsetSum _ (fun k _ => (integrable_replayGain_measPrefix p_unif (specs ω) j' (dVec ω k i)).const_mul _)]
        congr 1; refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
      have hC_eq : ∫ tp, fC tp ∂(measPrefixMeasure (specs ω) (j' + 1)) =
          3 * ∑ q : Fin (g + 1), measPrefixAvg (specs ω) (j' + 1) (fun tp =>
            replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (F' ω q i)) := by
        dsimp only [fC]; rw [integral_const_mul,
          integral_finsetSum _ (fun q _ => integrable_replayGain_measPrefix p_unif (specs ω) j' (F' ω q i))]; rfl
      rw [hA_eq, hB_eq, hC_eq] at hm; exact hm
    let gA : Ω → ℝ := fun ω => 3 * ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
      measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i))
    let gB : Ω → ℝ := fun ω => 3 * (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
      vecNormSq (p k) * measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (dVec ω k i))
    let gC : Ω → ℝ := fun ω => 3 * ∑ q : Fin (g + 1), measPrefixAvg (specs ω) (j' + 1) (fun tp =>
      replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (F' ω q i))
    have hgA : Integrable gA pub := (integrable_finsetSum _ fun q _ => hnRow_int q i).const_mul 3
    have hgB : Integrable gB pub := (integrable_finsetSum _ fun k _ => (hdVec_int k i).const_mul _).const_mul _
    have hgC : Integrable gC pub := (integrable_finsetSum _ fun q _ => hF'_int q i).const_mul 3
    have hm : measAvgGain pub specs j' (fun ω sv => pathPred p (fun k i' => y ω k i' sv) jFin i) ≤
        ∫ ω, (gA ω + gB ω + gC ω) ∂pub :=
      integral_mono (hcHat_int i) ((hgA.add hgB).add hgC) hω_i
    rw [integral_add (f := fun ω => gA ω + gB ω) (g := gC) (hgA.add hgB) hgC,
      integral_add (f := gA) (g := gB) hgA hgB] at hm
    have hA_eq : ∫ ω, gA ω ∂pub = 3 * ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
        measAvgGain pub specs j' (fun ω => nRow ω q i) := by
      dsimp only [gA]; rw [integral_const_mul, integral_finsetSum _ fun q _ => hnRow_int q i]; rfl
    have hB_eq : ∫ ω, gB ω ∂pub = 3 * (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
        vecNormSq (p k) * measAvgGain pub specs j' (fun ω => dVec ω k i) := by
      dsimp only [gB]; rw [integral_const_mul, integral_finsetSum _ fun k _ => (hdVec_int k i).const_mul _]
      congr 1; refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    have hC_eq : ∫ ω, gC ω ∂pub = 3 * ∑ q : Fin (g + 1), measAvgGain pub specs j' (fun ω => F' ω q i) := by
      dsimp only [gC]; rw [integral_const_mul, integral_finsetSum _ fun q _ => hF'_int q i]; rfl
    rw [hA_eq, hB_eq, hC_eq] at hm; exact hm
  calc ∑ i : Fin m, measAvgGain pub specs j' (fun ω sv => pathPred p (fun k i' => y ω k i' sv) jFin i)
      ≤ _ := Finset.sum_le_sum fun i _ => hE_i i
    _ = _ := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · congr 1
        · congr 1; exact Finset.sum_comm
        · congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      · congr 1; exact Finset.sum_comm

/-- Step 4 of `lem_feedback_noise_measurable`: telescoping the remainder + bias gains over `(Ω, pub)`. -/
private lemma mfb_step4_dVec_sum
    {r g K m : ℕ} {γ Λ : ℝ} {B : ℕ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hΛ : 1 ≤ Λ) (hB : Λ * (rotStep r γ : ℝ) ≤ (B : ℝ))
    {Ω : Type} [MeasurableSpace Ω] (pub : Measure Ω)
    (u : Fin (g * rotStep r γ + 1) → ℝ) (u_star C_su : ℝ)
    (hu_pos : ∀ k, 0 < u k) (hu_le : ∀ k, u k ≤ u_star)
    (hsu : (rotStep r γ : ℝ) * u_star ^ 2 ≤ C_su) (_hCsu : 0 ≤ C_su)
    (β z : Ω → Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ)
    (W : ℝ) (E : Fin (g * rotStep r γ + 1) → ℝ) (C_z C_β : ℝ)
    (hE0 : E 0 = W) (hW_nn : 0 ≤ W) (hE_nn : ∀ k, 0 ≤ E k) (hCz : 0 ≤ C_z) (hCβ : 0 ≤ C_β)
    (hz_meas : ∀ k i sv, AEStronglyMeasurable (fun ω => z ω k i sv) pub)
    (hβ_meas : ∀ k i sv, AEStronglyMeasurable (fun ω => β ω k i sv) pub)
    (hz_sq_int : ∀ k i sv, Integrable (fun ω => (z ω k i sv) ^ 2) pub)
    (hβ_sq_int : ∀ k i sv, Integrable (fun ω => (β ω k i sv) ^ 2) pub)
    (hz_L2 : ∀ k,
      ((if k.val = 0 then rotStep r γ * B else B : ℕ) : ℝ) *
        (∫ ω, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * ∑ i : Fin m, (z ω k i sv) ^ 2 ∂pub) ≤
        C_z * E k)
    (hβ_L2 : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val →
      (∫ ω, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * ∑ i : Fin m, (β ω j i sv) ^ 2 ∂pub) ≤
        C_β * (u j) ^ 4 * E j)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, MeasReplayStepSpec K m (d ω j))
    (hdVec_risk_int : ∀ (r' : ℕ), r' ≤ g * rotStep r γ → ∀ k i, Integrable (fun ω =>
      measPrefixAvg (specs ω) r' (fun tp =>
        replayRisk (uniformSigns K) (measPrefixState (specs ω) r' tp)
          (fun sv => z ω k i sv + if 0 < k.val then β ω k i sv else 0))) pub) :
    let s := rotStep r γ
    let T := g * s
    let p := rotp r g γ
    let dVec : Ω → Fin (T + 1) → Fin m → SignVec K → ℝ := fun ω k i sv =>
      z ω k i sv + if 0 < k.val then β ω k i sv else 0
    let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
    ∑ j' ∈ Finset.range T, (s : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
        vecNormSq (p k) * ∑ i : Fin m, measAvgGain pub specs j' (fun ω => dVec ω k i) ≤
      (C_z / 512 + C_β * C_su ^ 2 / 512) * γ ^ 2 * D := by
  intro s T p dVec D
  set p_unif := uniformSigns K
  have hr1 : 1 ≤ r := le_trans hg hgr
  obtain ⟨hs_pos_nat, hs_ge, _⟩ := rotStep_bounds hr1 hγ0 hγ1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos_nat
  have hB_pos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le (mul_pos (lt_of_lt_of_le zero_lt_one hΛ) hs_pos) hB
  have hdVec_sq_int : ∀ k i sv, Integrable (fun ω => (dVec ω k i sv) ^ 2) pub := fun k i sv => by
    by_cases hk : 0 < k.val
    · have hdom : Integrable (fun ω => 2 * (z ω k i sv) ^ 2 + 2 * (β ω k i sv) ^ 2) pub :=
        ((hz_sq_int k i sv).const_mul 2).add ((hβ_sq_int k i sv).const_mul 2)
      have hmeas : AEStronglyMeasurable (fun ω => (dVec ω k i sv) ^ 2) pub := by
        have heq : (fun ω => (dVec ω k i sv) ^ 2) = fun ω => (z ω k i sv + β ω k i sv) ^ 2 :=
          funext fun ω => by dsimp only [dVec]; simp only [hk, ↓reduceIte]
        rw [heq]; exact ((hz_meas k i sv).add (hβ_meas k i sv)).pow 2
      refine Integrable.mono' hdom hmeas (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [dVec, Pi.add_apply]; simp only [hk, ↓reduceIte]
      nlinarith [sq_nonneg (z ω k i sv - β ω k i sv)]
    · have heq : (fun ω => (dVec ω k i sv) ^ 2) = fun ω => (z ω k i sv) ^ 2 := funext fun ω => by
        dsimp only [dVec]; simp only [hk, ↓reduceIte, add_zero]
      rw [heq]; exact hz_sq_int k i sv
  have hswap : ∑ j' ∈ Finset.range T, (s : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
        vecNormSq (p k) * ∑ i : Fin m, measAvgGain pub specs j' (fun ω => dVec ω k i) =
      ∑ k : Fin (T + 1), (s : ℝ) * vecNormSq (p k) *
        ∑ i : Fin m, ∑ j' ∈ (Finset.range T).filter (fun j' => k.val ≤ j'),
          measAvgGain pub specs j' (fun ω => dVec ω k i) := by
    calc ∑ j' ∈ Finset.range T, (s : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
          vecNormSq (p k) * ∑ i : Fin m, measAvgGain pub specs j' (fun ω => dVec ω k i)
        = ∑ j' ∈ Finset.range T, ∑ k : Fin (T + 1),
            if k.val ≤ j' then (s : ℝ) * vecNormSq (p k) * ∑ i : Fin m, measAvgGain pub specs j' (fun ω => dVec ω k i) else 0 := by
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hiff : k.val < j' + 1 ↔ k.val ≤ j' := by omega
          by_cases hkj : k.val ≤ j'
          · simp only [eq_true (hiff.mpr hkj), eq_true hkj, ↓reduceIte]; ring
          · simp only [eq_false (mt hiff.mp hkj), eq_false hkj, ↓reduceIte]
      _ = ∑ k : Fin (T + 1), ∑ j' ∈ Finset.range T,
            if k.val ≤ j' then (s : ℝ) * vecNormSq (p k) * ∑ i : Fin m, measAvgGain pub specs j' (fun ω => dVec ω k i) else 0 :=
          Finset.sum_comm
      _ = ∑ k : Fin (T + 1), (s : ℝ) * vecNormSq (p k) *
            ∑ i : Fin m, ∑ j' ∈ (Finset.range T).filter (fun j' => k.val ≤ j'),
              measAvgGain pub specs j' (fun ω => dVec ω k i) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_comm]
  rw [hswap]
  have htele : ∀ (k : Fin (T + 1)) (i : Fin m),
      ∑ j' ∈ (Finset.range T).filter (fun j' => k.val ≤ j'), measAvgGain pub specs j' (fun ω => dVec ω k i) ≤
        ∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) * (dVec ω k i sv) ^ 2 ∂pub := by
    intro k i
    rw [show (Finset.range T).filter (fun j' => k.val ≤ j') = Finset.Ico k.val T by
      ext j'; simp [Finset.mem_Ico, and_comm]]
    have htele_eq : ∀ n : ℕ, k.val ≤ n → n ≤ T →
        ∑ j' ∈ Finset.Ico k.val n, measAvgGain pub specs j' (fun ω => dVec ω k i) =
          measAvgRisk pub specs k.val (fun ω => dVec ω k i) - measAvgRisk pub specs n (fun ω => dVec ω k i) := by
      intro n hkn hnT; induction n with
      | zero =>
        have hk0 : k.val = 0 := by omega
        simp [hk0]
      | succ n ih =>
        by_cases hkn' : k.val ≤ n
        · rw [Finset.sum_Ico_succ_top hkn', ih hkn' (by omega),
            measAvgGain_eq_sub pub specs n (fun ω => dVec ω k i)
              (hdVec_risk_int n (by dsimp only [T, s] at hnT; omega) k i)
              (hdVec_risk_int (n + 1) (by dsimp only [T, s] at hnT; exact hnT) k i)]
          ring
        · have hkeq : k.val = n + 1 := by omega
          simp [hkeq]
    rw [htele_eq T (Nat.lt_succ_iff.mp k.isLt) le_rfl]
    have hL2 := measAvgRisk_le_L2 pub specs k.val (fun ω => dVec ω k i)
      (hdVec_risk_int k.val (Nat.lt_succ_iff.mp k.isLt) k i)
      (integrable_finsetSum Finset.univ fun sv _ => (hdVec_sq_int k i sv).const_mul _)
    linarith [measAvgRisk_nonneg pub specs T (fun ω => dVec ω k i), hL2]
  have hstep1 : ∑ k : Fin (T + 1), (s : ℝ) * vecNormSq (p k) *
        ∑ i : Fin m, ∑ j' ∈ (Finset.range T).filter (fun j' => k.val ≤ j'), measAvgGain pub specs j' (fun ω => dVec ω k i) ≤
      ∑ k : Fin (T + 1), (s : ℝ) * vecNormSq (p k) *
        (∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (dVec ω k i sv) ^ 2 ∂pub) := by
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg hs_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    calc _ ≤ ∑ i : Fin m, ∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) * (dVec ω k i sv) ^ 2 ∂pub :=
          Finset.sum_le_sum fun i _ => htele k i
      _ = ∫ ω, ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) * (dVec ω k i sv) ^ 2 ∂pub :=
          (integral_finsetSum Finset.univ fun i _ =>
            integrable_finsetSum Finset.univ fun sv _ => (hdVec_sq_int k i sv).const_mul _).symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun ω => by
          dsimp only; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun sv _ => (Finset.mul_sum _ _ _).symm)
  have hsplit : (Finset.univ : Finset (Fin (T + 1))) =
      insert 0 (Finset.univ.filter fun k : Fin (T + 1) => 0 < k.val) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff, Fin.val_zero]; exact Nat.eq_zero_or_pos k.val
  have hnot0 : (0 : Fin (T + 1)) ∉ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val) := by simp
  refine hstep1.trans ?_
  rw [hsplit, Finset.sum_insert hnot0]
  have h0_le : (s : ℝ) * vecNormSq (p 0) *
        (∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (dVec ω 0 i sv) ^ 2 ∂pub) ≤
      (C_z / 512 + C_β * C_su ^ 2 / 512) * γ ^ 2 * ((s : ℝ) * W) := by
    have hd0 : ∀ ω i sv, dVec ω 0 i sv = z ω 0 i sv := fun _ _ _ => by simp [dVec]
    simp_rw [hd0]
    have hz0 := hz_L2 0; simp only [Fin.val_zero, ↓reduceIte, hE0] at hz0
    have hL2_le : (∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (z ω 0 i sv) ^ 2 ∂pub) ≤
        C_z * W / ((s : ℝ) * (B : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hs_pos hB_pos)]
      have hcast : ((s * B : ℕ) : ℝ) = (s : ℝ) * (B : ℝ) := by push_cast; rfl
      change ((s * B : ℕ) : ℝ) * _ ≤ _ at hz0
      rw [hcast] at hz0
      linarith
    rw [rotp_zero_normSq]
    have hs2 : 65536 * (r : ℝ) ^ 2 ≤ γ ^ 2 * (s : ℝ) ^ 2 := by
      have h1 : 256 * (r : ℝ) ≤ γ * (s : ℝ) := by
        have := mul_le_mul_of_nonneg_left hs_ge hγ0.le
        have hmul : γ * (256 * ((r : ℝ) / γ)) = 256 * (r : ℝ) := by field_simp [hγ0.ne']
        linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    have hs_le_B : (s : ℝ) ≤ (B : ℝ) := by nlinarith
    calc (s : ℝ) * (16 * (r : ℝ) ^ 2) * _
        ≤ (s : ℝ) * (16 * (r : ℝ) ^ 2) * (C_z * W / ((s : ℝ) * (B : ℝ))) :=
          mul_le_mul_of_nonneg_left hL2_le (by positivity)
      _ = (16 * (r : ℝ) ^ 2 / (B : ℝ)) * (C_z * W) := by field_simp [hs_pos.ne', hB_pos.ne']
      _ ≤ (16 * (γ ^ 2 * (s : ℝ) ^ 2 / 65536) / (s : ℝ)) * (C_z * W) := by gcongr; linarith
      _ = (C_z / 4096) * γ ^ 2 * ((s : ℝ) * W) := by field_simp [hs_pos.ne']; ring
      _ ≤ (C_z / 512 + C_β * C_su ^ 2 / 512) * γ ^ 2 * ((s : ℝ) * W) := by
          have : C_z / 4096 ≤ C_z / 512 + C_β * C_su ^ 2 / 512 := by
            have : 0 ≤ C_β * C_su ^ 2 / 512 := by positivity
            linarith
          gcongr
  have hpos_le : ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val),
        (s : ℝ) * vecNormSq (p k) *
          (∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (dVec ω k i sv) ^ 2 ∂pub) ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val),
        (C_z / 512 + C_β * C_su ^ 2 / 512) * γ ^ 2 * E k := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hkpos : 0 < k.val := (Finset.mem_filter.mp hk).2
    have hnorm := (rotp_step_geom hg hgr hγ0 hγ1 k hkpos).2.2.2.1
    have hpk_sq : vecNormSq (p k) ≤ γ ^ 2 / 1024 := by
      have hnn : 0 ≤ vecNormSq (p k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 := sq_le_sq' (by linarith [Real.sqrt_nonneg (vecNormSq (p k))]) hnorm
      rw [Real.sq_sqrt hnn] at h1; linarith
    have hd_sq : (∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (dVec ω k i sv) ^ 2 ∂pub) ≤
        2 * (C_z * E k / (B : ℝ)) + 2 * (C_β * (u k) ^ 4 * E k) := by
      have hz_sum_int : Integrable (fun ω => ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (z ω k i sv) ^ 2) pub :=
        integrable_finsetSum Finset.univ fun sv _ =>
          (integrable_finsetSum Finset.univ fun i _ => hz_sq_int k i sv).const_mul _
      have hβ_sum_int : Integrable (fun ω => ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (β ω k i sv) ^ 2) pub :=
        integrable_finsetSum Finset.univ fun sv _ =>
          (integrable_finsetSum Finset.univ fun i _ => hβ_sq_int k i sv).const_mul _
      have hd_sum_int : Integrable (fun ω => ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (dVec ω k i sv) ^ 2) pub :=
        integrable_finsetSum Finset.univ fun sv _ =>
          (integrable_finsetSum Finset.univ fun i _ => hdVec_sq_int k i sv).const_mul _
      have hsum2 : (∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (dVec ω k i sv) ^ 2 ∂pub) ≤
          2 * (∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (z ω k i sv) ^ 2 ∂pub) +
          2 * (∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (β ω k i sv) ^ 2 ∂pub) := by
        have hm := integral_mono hd_sum_int ((hz_sum_int.const_mul 2).add (hβ_sum_int.const_mul 2))
          fun ω => by
            have hpt : ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (dVec ω k i sv) ^ 2 ≤
                ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (2 * (z ω k i sv) ^ 2 + 2 * (β ω k i sv) ^ 2) :=
              Finset.sum_le_sum fun sv _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i _ => by
                  dsimp only [dVec]; simp only [hkpos, ↓reduceIte]
                  nlinarith [sq_nonneg (z ω k i sv - β ω k i sv)]) (prob_nonneg p_unif sv)
            refine hpt.trans (le_of_eq ?_)
            dsimp only [Pi.add_apply]
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
            congr 1 <;> (rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun sv _ => by ring)
        dsimp only [Pi.add_apply] at hm
        rw [integral_add (f := fun ω => 2 * ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (z ω k i sv) ^ 2)
            (g := fun ω => 2 * ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (β ω k i sv) ^ 2)
            (hz_sum_int.const_mul 2) (hβ_sum_int.const_mul 2),
          integral_const_mul, integral_const_mul] at hm
        exact hm
      have hzk := hz_L2 k; simp only [hkpos.ne', ↓reduceIte] at hzk
      have hzk_div : (∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (z ω k i sv) ^ 2 ∂pub) ≤
          C_z * E k / (B : ℝ) := (le_div_iff₀ hB_pos).mpr (by linarith)
      linarith [hβ_L2 k hkpos]
    have hs_div_B : (s : ℝ) / (B : ℝ) ≤ 1 :=
      (div_le_one hB_pos).mpr ((le_mul_of_one_le_left hs_pos.le hΛ).trans hB)
    have hs_u4 : (s : ℝ) * (u k) ^ 4 ≤ C_su ^ 2 := by
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos_nat
      have huk_4 : (u k) ^ 4 ≤ u_star ^ 4 := pow_le_pow_left₀ (hu_pos k).le (hu_le k) 4
      have h1 : (s : ℝ) * (u k) ^ 4 ≤ (s : ℝ) * u_star ^ 4 := mul_le_mul_of_nonneg_left huk_4 hs_pos.le
      have h2 : (s : ℝ) * u_star ^ 4 ≤ ((s : ℝ) * u_star ^ 2) ^ 2 := by
        have hrew : ((s : ℝ) * u_star ^ 2) ^ 2 = (s : ℝ) * ((s : ℝ) * u_star ^ 4) := by ring
        rw [hrew]; exact le_mul_of_one_le_left (mul_nonneg hs_pos.le (by positivity)) hs1
      exact h1.trans (h2.trans (pow_le_pow_left₀ (mul_nonneg hs_pos.le (sq_nonneg _)) hsu 2))
    calc (s : ℝ) * vecNormSq (p k) * _
        ≤ (s : ℝ) * (γ ^ 2 / 1024) * (2 * (C_z * E k / (B : ℝ)) + 2 * (C_β * (u k) ^ 4 * E k)) := by
          have hnn1 : 0 ≤ ∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (dVec ω k i sv) ^ 2 ∂pub :=
            integral_nonneg fun ω => Finset.sum_nonneg fun sv _ => mul_nonneg (prob_nonneg p_unif sv)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpk_sq hs_pos.le) hnn1).trans
            (mul_le_mul_of_nonneg_left hd_sq (by positivity))
      _ = ((s : ℝ) / (B : ℝ)) * (C_z / 512) * γ ^ 2 * E k + ((s : ℝ) * (u k) ^ 4) * (C_β / 512) * γ ^ 2 * E k := by
          field_simp [hB_pos.ne']; ring
      _ ≤ 1 * (C_z / 512) * γ ^ 2 * E k + C_su ^ 2 * (C_β / 512) * γ ^ 2 * E k := by
          have := hE_nn k; gcongr
      _ = (C_z / 512 + C_β * C_su ^ 2 / 512) * γ ^ 2 * E k := by ring
  rw [← Finset.mul_sum] at hpos_le; dsimp only [D]; linarith

/-- Step 5 of `lem_feedback_noise_measurable`: midpoint telescoping for `F'` supporting
    measurable stop-dependent tests `T_op`. -/
private lemma mfb_step5_F'_sum
    {r g K m : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {Ω : Type} [MeasurableSpace Ω] (pub : Measure Ω)
    (f : Ω → Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ)
    (W : ℝ) (E : Fin (g * rotStep r γ + 1) → ℝ) (C_T : ℝ)
    (hW_nn : 0 ≤ W) (_hE_nn : ∀ k, 0 ≤ E k) (hCT : 0 ≤ C_T)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, MeasReplayStepSpec K m (d ω j))
    (T_op : ∀ ω j, (specs ω j).StopType → Fin m → HermitianMat (d ω j) ℂ)
    (hT_mean_int : ∀ ω (j' : ℕ) (_hj : j' < g * rotStep r γ) (i : Fin m) (sv : SignVec K),
      Integrable (fun t => (((specs ω j').stateAt t sv).m * (T_op ω j' t i).mat).trace.re)
        (specs ω j').stopMeasure)
    (hT_sq_int : ∀ ω (j' : ℕ) (_hj : j' < g * rotStep r γ) (i : Fin m) (sv : SignVec K),
      Integrable (fun t => (((specs ω j').stateAt t sv).m *
        ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re)
        (specs ω j').stopMeasure)
    (hT_sq_pub_int : ∀ (j' : ℕ) (_hj : j' < g * rotStep r γ) (i : Fin m) (sv : SignVec K),
      Integrable (fun ω => (specs ω j').stepAvg (fun t =>
        (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re)) pub)
    (hF'_risk_int : ∀ (r' : ℕ), r' ≤ g * rotStep r γ → ∀ q i, Integrable (fun ω =>
      measPrefixAvg (specs ω) r' (fun tp =>
        replayRisk (uniformSigns K) (measPrefixState (specs ω) r' tp)
          (fun sv => ∑ k ∈ Finset.univ.filter (fun k : Fin (g * rotStep r γ + 1) => 0 < k.val ∧ k.val ≤ r'),
            rotp r g γ k q * f ω k i sv))) pub)
    (hF'_gain_int : ∀ (j' : ℕ) (_hj : j' < g * rotStep r γ) q i, Integrable (fun ω =>
      measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain (uniformSigns K) (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2)
          (fun sv => ∑ k ∈ Finset.univ.filter (fun k : Fin (g * rotStep r γ + 1) => 0 < k.val ∧ k.val ≤ j'),
            rotp r g γ k q * f ω k i sv))) pub)
    (hdrift_mean : ∀ ω (j' : ℕ) (hj : j' < g * rotStep r γ) (i : Fin m) (sv : SignVec K),
      (specs ω j').stepAvg (fun t => (((specs ω j').stateAt t sv).m * (T_op ω j' t i).mat).trace.re) =
        f ω ⟨j' + 1, by omega⟩ i sv)
    (hdrift_sq : ∀ (j' : ℕ) (hj : j' < g * rotStep r γ),
      (∫ ω, (specs ω j').stepAvg (fun t =>
        ∑ i : Fin m, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
          (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re) ∂pub) ≤
        C_T * E ⟨j' + 1, by omega⟩) :
    let s := rotStep r γ
    let T := g * s
    let p := rotp r g γ
    let F' : Ω → ℕ → Fin (g + 1) → Fin m → SignVec K → ℝ := fun ω r' q i sv =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ r'), p k q * f ω k i sv
    let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
    ∑ j' ∈ Finset.range T, ∑ q : Fin (g + 1), ∑ i : Fin m, measAvgGain pub specs j' (fun ω => F' ω j' q i) ≤
      (C_T / 256) * γ ^ 2 * D := by
  intro s T p F' D
  set p_unif := uniformSigns K
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (rotStep_bounds (le_trans hg hgr) hγ0 hγ1).1
  have hT_sq_i_int : ∀ (j' : ℕ) (hj : j' < T) (i : Fin m),
      Integrable (fun ω => (specs ω j').stepAvg (fun t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
        (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re)) pub := by
    intro j' hj i
    have heq : (fun ω => (specs ω j').stepAvg (fun t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
          (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re)) =
        fun ω => ∑ sv : SignVec K, (p_unif sv : ℝ) * (specs ω j').stepAvg (fun t =>
          (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re) :=
      funext fun ω => by
        rw [MeasReplayStepSpec.stepAvg_finsetSum (specs ω j') Finset.univ _
          (fun sv _ => (hT_sq_int ω j' hj i sv).const_mul _)]
        exact Finset.sum_congr rfl fun sv _ => MeasReplayStepSpec.stepAvg_smul _ _ _
    rw [heq]
    exact integrable_finsetSum Finset.univ fun sv _ => (hT_sq_pub_int j' hj i sv).const_mul _
  have hmid_step : ∀ (j' : ℕ) (hj : j' < T) (q : Fin (g + 1)) (i : Fin m),
      2 * measAvgRisk pub specs (j' + 1) (fun ω => F' ω (j' + 1) q i) ≤
        2 * measAvgRisk pub specs j' (fun ω => F' ω j' q i) -
        measAvgGain pub specs j' (fun ω => F' ω j' q i) +
        4 * (p ⟨j' + 1, Nat.succ_lt_succ hj⟩ q) ^ 2 *
          ∫ ω, (specs ω j').stepAvg (fun t =>
            ∑ sv : SignVec K, (p_unif sv : ℝ) *
              (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re) ∂pub := by
    intro j' hj q i
    let jFin : Fin (T + 1) := ⟨j' + 1, Nat.succ_lt_succ hj⟩
    have hF_step : ∀ ω sv, F' ω (j' + 1) q i sv = F' ω j' q i sv + p jFin q * f ω jFin i sv := fun ω sv => by
      dsimp only [F']
      have hset : Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j' + 1) =
          insert jFin (Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j')) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, jFin]; omega
      have hnot : jFin ∉ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j') := by simp [jFin]
      rw [hset, Finset.sum_insert hnot, add_comm]
    have hpt_ω : ∀ (ω : Ω) (tp : MeasStopPrefix (specs ω) j'),
        2 * (specs ω j').stepAvg (fun t => replayRisk p_unif (measPrefixState (specs ω) (j' + 1) (tp, t)) (F' ω (j' + 1) q i)) ≤
        2 * replayRisk p_unif (measPrefixState (specs ω) j' tp) (F' ω j' q i) -
          (specs ω j').stepAvg (fun t => replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) (F' ω j' q i)) +
          4 * (p jFin q) ^ 2 * (specs ω j').stepAvg (fun t =>
            ∑ sv : SignVec K, (p_unif sv : ℝ) *
              (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re) := by
      intro ω tp
      let xF := F' ω j' q i
      have h2z : (fun sv => 2 * F' ω (j' + 1) q i sv - xF sv) = fun sv => xF sv + (2 * p jFin q) * f ω jFin i sv := by
        funext sv; rw [hF_step ω sv]; dsimp [xF]; ring
      have hupd := measStepAvg_target_update_sq p_unif (measPrefixState (specs ω) j' tp) (specs ω j')
        (2 * p jFin q) (fun t => T_op ω j' t i) xF (fun sv => f ω jFin i sv)
        (hT_mean_int ω j' hj i) (hT_sq_int ω j' hj i) (hdrift_mean ω j' hj i)
      have hmid_t : ∀ t : (specs ω j').StopType,
          2 * replayRisk p_unif (measPrefixState (specs ω) (j' + 1) (tp, t)) (F' ω (j' + 1) q i) ≤
            replayRisk p_unif (measPrefixState (specs ω) (j' + 1) (tp, t)) xF +
            replayRisk p_unif (measPrefixState (specs ω) (j' + 1) (tp, t)) (fun sv => xF sv + (2 * p jFin q) * f ω jFin i sv) := by
        intro t; rw [← h2z]
        exact (replayRisk_hasPSDBilin p_unif (measPrefixState (specs ω) (j' + 1) (tp, t))).midpoint_le xF _
      have hint_t : ∀ (y : SignVec K → ℝ),
          Integrable (fun t : (specs ω j').StopType =>
            replayRisk p_unif (measPrefixState (specs ω) (j' + 1) (tp, t)) y) (specs ω j').stopMeasure := fun y => by
        have hm : Measurable (fun t : (specs ω j').StopType =>
            replayRisk p_unif (measPrefixState (specs ω) (j' + 1) (tp, t)) y) :=
          (measurable_replayRisk_measPrefix p_unif (specs ω) (j' + 1) y).comp
            ((measurable_const (a := tp)).prodMk measurable_id)
        refine Integrable.of_bound hm.aestronglyMeasurable (probExpect p_unif fun sv => (y sv) ^ 2)
          (Filter.Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg ((replayRisk_hasPSDBilin _ _).nonneg _)]
        exact (lem_gain_quad_form p_unif _ (fun _ => unitMState)).2.2 y
      have havg_mid : (specs ω j').stepAvg (fun t =>
            2 * replayRisk p_unif (measPrefixState (specs ω) (j' + 1) (tp, t)) (F' ω (j' + 1) q i)) ≤
          (specs ω j').stepAvg (fun t =>
            replayRisk p_unif (measPrefixState (specs ω) (j' + 1) (tp, t)) xF +
            replayRisk p_unif (measPrefixState (specs ω) (j' + 1) (tp, t))
              (fun sv => xF sv + (2 * p jFin q) * f ω jFin i sv)) :=
        MeasReplayStepSpec.stepAvg_mono (specs ω j')
          ((hint_t (F' ω (j' + 1) q i)).const_mul 2)
          ((hint_t xF).add (hint_t (fun sv => xF sv + (2 * p jFin q) * f ω jFin i sv)))
          hmid_t
      rw [MeasReplayStepSpec.stepAvg_smul,
        MeasReplayStepSpec.stepAvg_add (specs ω j') (hint_t xF)
          (hint_t (fun sv => xF sv + (2 * p jFin q) * f ω jFin i sv))] at havg_mid
      have hsub_eq : (specs ω j').stepAvg (fun t =>
            replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) xF) =
          replayRisk p_unif (measPrefixState (specs ω) j' tp) xF -
            (specs ω j').stepAvg (fun t => replayRisk p_unif (measPrefixState (specs ω) (j' + 1) (tp, t)) xF) := by
        change (specs ω j').stepAvg (fun t => replayRisk p_unif (measPrefixState (specs ω) j' tp) xF -
          replayRisk p_unif (measPrefixState (specs ω) (j' + 1) (tp, t)) xF) = _
        rw [MeasReplayStepSpec.stepAvg_sub (specs ω j') (integrable_const _) (hint_t xF),
          MeasReplayStepSpec.stepAvg_const]
      have hsq4 : (2 * p jFin q) ^ 2 = 4 * (p jFin q) ^ 2 := by ring
      rw [hsq4] at hupd
      change (specs ω j').stepAvg (fun t => replayRisk p_unif (measPrefixState (specs ω) (j' + 1) (tp, t))
          (fun sv => xF sv + (2 * p jFin q) * f ω jFin i sv)) ≤ _ at hupd
      linarith
    have hω_avg : ∀ ω : Ω,
        2 * measPrefixAvg (specs ω) (j' + 1) (fun tp => replayRisk p_unif (measPrefixState (specs ω) (j' + 1) tp) (F' ω (j' + 1) q i)) ≤
        2 * measPrefixAvg (specs ω) j' (fun tp => replayRisk p_unif (measPrefixState (specs ω) j' tp) (F' ω j' q i)) -
        measPrefixAvg (specs ω) (j' + 1) (fun tp =>
          replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (F' ω j' q i)) +
        4 * (p jFin q) ^ 2 * (specs ω j').stepAvg (fun t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
          (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re) := by
      intro ω
      have hL_int : Integrable (fun tp : MeasStopPrefix (specs ω) j' =>
          (specs ω j').stepAvg (fun t => replayRisk p_unif (measPrefixState (specs ω) (j' + 1) (tp, t)) (F' ω (j' + 1) q i)))
          (measPrefixMeasure (specs ω) j') :=
        (integrable_replayRisk_measPrefix p_unif (specs ω) (j' + 1) (F' ω (j' + 1) q i)).integral_prod_left
      have hG_int : Integrable (fun tp : MeasStopPrefix (specs ω) j' =>
          (specs ω j').stepAvg (fun t => replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) (F' ω j' q i)))
          (measPrefixMeasure (specs ω) j') :=
        (integrable_replayGain_measPrefix p_unif (specs ω) j' (F' ω j' q i)).integral_prod_left
      have hR_int : Integrable (fun tp : MeasStopPrefix (specs ω) j' =>
          replayRisk p_unif (measPrefixState (specs ω) j' tp) (F' ω j' q i))
          (measPrefixMeasure (specs ω) j') :=
        integrable_replayRisk_measPrefix p_unif (specs ω) j' (F' ω j' q i)
      let cT : ℝ := 4 * (p jFin q) ^ 2 * (specs ω j').stepAvg (fun t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
        (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re)
      have hmono : (∫ tp, 2 * (specs ω j').stepAvg (fun t =>
              replayRisk p_unif (measPrefixState (specs ω) (j' + 1) (tp, t)) (F' ω (j' + 1) q i))
            ∂(measPrefixMeasure (specs ω) j')) ≤
          ∫ tp, (2 * replayRisk p_unif (measPrefixState (specs ω) j' tp) (F' ω j' q i) -
            (specs ω j').stepAvg (fun t =>
              replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) (F' ω j' q i)) + cT)
            ∂(measPrefixMeasure (specs ω) j') :=
        integral_mono (hL_int.const_mul 2) (((hR_int.const_mul 2).sub hG_int).add (integrable_const cT)) (hpt_ω ω)
      rw [integral_const_mul,
        integral_add (f := fun tp => 2 * replayRisk p_unif (measPrefixState (specs ω) j' tp) (F' ω j' q i) -
            (specs ω j').stepAvg (fun t =>
              replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) (F' ω j' q i)))
          (g := fun _ => cT) ((hR_int.const_mul 2).sub hG_int) (integrable_const cT),
        integral_sub (f := fun tp => 2 * replayRisk p_unif (measPrefixState (specs ω) j' tp) (F' ω j' q i))
          (g := fun tp => (specs ω j').stepAvg (fun t =>
            replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) (F' ω j' q i)))
          (hR_int.const_mul 2) hG_int,
        integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
      rw [measPrefixAvg_succ (specs ω) j' (integrable_replayRisk_measPrefix p_unif (specs ω) (j' + 1) _),
        measPrefixAvg_succ (specs ω) j' (integrable_replayGain_measPrefix p_unif (specs ω) j' _)]
      exact hmono
    let fL : Ω → ℝ := fun ω => 2 * measPrefixAvg (specs ω) (j' + 1) (fun tp =>
      replayRisk p_unif (measPrefixState (specs ω) (j' + 1) tp) (F' ω (j' + 1) q i))
    let fR1 : Ω → ℝ := fun ω => 2 * measPrefixAvg (specs ω) j' (fun tp =>
      replayRisk p_unif (measPrefixState (specs ω) j' tp) (F' ω j' q i))
    let fR2 : Ω → ℝ := fun ω => measPrefixAvg (specs ω) (j' + 1) (fun tp =>
      replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (F' ω j' q i))
    let fR3 : Ω → ℝ := fun ω => 4 * (p jFin q) ^ 2 * (specs ω j').stepAvg (fun t => ∑ sv : SignVec K,
      (p_unif sv : ℝ) * (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re)
    have hfL : Integrable fL pub := (hF'_risk_int (j' + 1) hj q i).const_mul 2
    have hfR1 : Integrable fR1 pub := (hF'_risk_int j' (Nat.le_of_lt hj) q i).const_mul 2
    have hfR2 : Integrable fR2 pub := hF'_gain_int j' hj q i
    have hfR3 : Integrable fR3 pub := (hT_sq_i_int j' hj i).const_mul _
    have hm : (∫ ω, fL ω ∂pub) ≤ ∫ ω, (fR1 ω - fR2 ω + fR3 ω) ∂pub :=
      integral_mono hfL ((hfR1.sub hfR2).add hfR3) hω_avg
    rw [integral_add (f := fun ω => fR1 ω - fR2 ω) (g := fR3) (hfR1.sub hfR2) hfR3,
      integral_sub (f := fR1) (g := fR2) hfR1 hfR2] at hm
    dsimp only [fL, fR1, fR2, fR3] at hm
    rw [integral_const_mul, integral_const_mul, integral_const_mul] at hm
    exact hm
  have htele_qi : ∀ (q : Fin (g + 1)) (i : Fin m),
      ∑ j' ∈ Finset.range T, measAvgGain pub specs j' (fun ω => F' ω j' q i) ≤
        ∑ j' : Fin T, 4 * (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ q) ^ 2 *
          ∫ ω, (specs ω j'.val).stepAvg (fun t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re) ∂pub := by
    intro q i
    let rhsTerm : ℕ → ℝ := fun j' =>
      if h : j' < T then
        4 * (p ⟨j' + 1, Nat.succ_lt_succ h⟩ q) ^ 2 *
          ∫ ω, (specs ω j').stepAvg (fun t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re) ∂pub
      else 0
    have hgen : ∀ n : ℕ, n ≤ T →
        2 * measAvgRisk pub specs n (fun ω => F' ω n q i) +
          ∑ j' ∈ Finset.range n, measAvgGain pub specs j' (fun ω => F' ω j' q i) ≤
        ∑ j' ∈ Finset.range n, rhsTerm j' := by
      intro n hn; induction n with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        have hEV0 : measAvgRisk pub specs 0 (fun ω => F' ω 0 q i) = 0 := by
          unfold measAvgRisk
          refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω => ?_)
          have hF0 : F' ω 0 q i = fun _ => 0 := funext fun sv => by
            dsimp only [F']; refine Finset.sum_eq_zero fun k hk => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega
          dsimp only [Pi.zero_apply]; rw [hF0]
          unfold measPrefixAvg
          have hzero : (fun tp : MeasStopPrefix (specs ω) 0 =>
              replayRisk (uniformSigns K) (measPrefixState (specs ω) 0 tp) (fun _ => 0)) =
              fun _ => 0 := funext fun _ => (replayRisk_hasPSDBilin p_unif _).zero
          rw [hzero, integral_zero]
        linarith
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hnt : n < T := Nat.lt_of_succ_le hn
        have hrhs_n : rhsTerm n = 4 * (p ⟨n + 1, Nat.succ_lt_succ hnt⟩ q) ^ 2 *
            ∫ ω, (specs ω n).stepAvg (fun t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
              (((specs ω n).stateAt t sv).m * ((T_op ω n t i).mat * (T_op ω n t i).mat)).trace.re) ∂pub := by
          dsimp only [rhsTerm]; simp only [hnt, ↓reduceDIte]
        rw [hrhs_n]
        linarith [hmid_step n hnt q i, ih (Nat.le_of_succ_le hn)]
    have hfin : ∑ j' ∈ Finset.range T, rhsTerm j' =
        ∑ j' : Fin T, 4 * (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ q) ^ 2 *
          ∫ ω, (specs ω j'.val).stepAvg (fun t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re) ∂pub := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j' _ => by dsimp only [rhsTerm]; simp only [j'.isLt, ↓reduceDIte]
    linarith [hgen T le_rfl, measAvgRisk_nonneg pub specs T (fun ω => F' ω T q i), hfin]
  have hsum_inner : ∀ q : Fin (g + 1),
      ∑ i : Fin m, ∑ j' : Fin T, 4 * (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ q) ^ 2 *
        (∫ ω, (specs ω j'.val).stepAvg (fun t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
          (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re) ∂pub) =
      ∑ j' : Fin T, 4 * (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ q) ^ 2 *
        ∫ ω, (specs ω j'.val).stepAvg (fun t => ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
          (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re) ∂pub := by
    intro q; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [← integral_finsetSum Finset.univ (fun i _ => hT_sq_i_int j'.val j'.isLt i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    exact (MeasReplayStepSpec.stepAvg_finsetSum (specs ω j'.val) Finset.univ
      (fun i t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
        (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re)
      (fun i _ => integrable_finsetSum Finset.univ fun sv _ => (hT_sq_int ω j'.val j'.isLt i sv).const_mul _)).symm
  calc ∑ j' ∈ Finset.range T, ∑ q : Fin (g + 1), ∑ i : Fin m, measAvgGain pub specs j' (fun ω => F' ω j' q i)
      = ∑ q : Fin (g + 1), ∑ i : Fin m, ∑ j' ∈ Finset.range T, measAvgGain pub specs j' (fun ω => F' ω j' q i) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ ≤ ∑ q : Fin (g + 1), ∑ j' : Fin T, 4 * (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ q) ^ 2 *
          ∫ ω, (specs ω j'.val).stepAvg (fun t => ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re) ∂pub := by
        refine Finset.sum_le_sum fun q _ => (Finset.sum_le_sum fun i _ => htele_qi q i).trans (le_of_eq (hsum_inner q))
    _ = ∑ j' : Fin T, 4 * vecNormSq (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) *
          ∫ ω, (specs ω j'.val).stepAvg (fun t => ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re) ∂pub := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl
    _ ≤ ∑ j' : Fin T, 4 * (γ ^ 2 / 1024) * (C_T * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) := by
        refine Finset.sum_le_sum fun j' _ => ?_
        have hnorm := (rotp_step_geom hg hgr hγ0 hγ1 ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (Nat.succ_pos j'.val)).2.2.2.1
        have hpk_sq : vecNormSq (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) ≤ γ ^ 2 / 1024 := by
          have hnn : 0 ≤ vecNormSq (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have h1 := sq_le_sq' (by linarith [Real.sqrt_nonneg (vecNormSq (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩))]) hnorm
          rw [Real.sq_sqrt hnn] at h1; linarith
        have hnn_tr : 0 ≤ ∫ ω, (specs ω j'.val).stepAvg (fun t =>
            ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
              (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re) ∂pub :=
          integral_nonneg fun ω => MeasReplayStepSpec.stepAvg_nonneg (specs ω j'.val) fun t =>
            Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun sv _ => mul_nonneg (prob_nonneg p_unif sv)
              (trace_mstate_mul_sq_nonneg' ((specs ω j'.val).stateAt t sv) (T_op ω j'.val t i).mat (T_op ω j'.val t i).H)
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpk_sq (by norm_num)) hnn_tr).trans
          (mul_le_mul_of_nonneg_left (hdrift_sq j'.val j'.isLt) (by positivity))
    _ ≤ (C_T / 256) * γ ^ 2 * D := by
        have hpull : ∑ j' : Fin T, 4 * (γ ^ 2 / 1024) * (C_T * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) =
            (C_T / 256) * γ ^ 2 * ∑ j' : Fin T, E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => by ring
        rw [hpull]
        have hsum_E : ∑ j' : Fin T, E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j :=
          Finset.sum_bij (fun j' _ => (⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ : Fin (T + 1)))
            (fun j' _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.succ_pos j'.val)
            (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun j hj => ⟨⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega⟩, Finset.mem_univ _,
              Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
            (fun _ _ => rfl)
        rw [hsum_E]
        exact mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith [mul_nonneg hs_pos.le hW_nn]) (by positivity)

/-- Step 7 of `lem_feedback_noise_measurable`: two-stage Cauchy–Schwarz information-Rademacher
    pairing for each `(q, i)`, supporting stop-dependent measurable `T_op` and arbitrary `(Ω, pub)`. -/
private lemma mfb_step7_pair_qi
    {r g K m : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {Ω : Type} [MeasurableSpace Ω] (pub : Measure Ω)
    (stepOf : Fin K → Fin (g * rotStep r γ + 1)) (coordOf : Fin K → Fin m) (coeff : Ω → Fin K → ℝ)
    (f : Ω → Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ)
    (hf0_const : ∀ ω i s₁ s₂, f ω 0 i s₁ = f ω 0 i s₂)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, MeasReplayStepSpec K m (d ω j))
    (T_op : ∀ ω j, (specs ω j).StopType → Fin m → HermitianMat (d ω j) ℂ)
    (hT_mean_int : ∀ ω (j' : ℕ) (_hj : j' < g * rotStep r γ) (i : Fin m) (sv : SignVec K),
      Integrable (fun t => (((specs ω j').stateAt t sv).m * (T_op ω j' t i).mat).trace.re)
        (specs ω j').stopMeasure)
    (hT_sq_int : ∀ ω (j' : ℕ) (_hj : j' < g * rotStep r γ) (i : Fin m) (sv : SignVec K),
      Integrable (fun t => (((specs ω j').stateAt t sv).m *
        ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re)
        (specs ω j').stopMeasure)
    (hdrift_mean : ∀ ω (j' : ℕ) (hj : j' < g * rotStep r γ) (i : Fin m) (sv : SignVec K),
      (specs ω j').stepAvg (fun t => (((specs ω j').stateAt t sv).m * (T_op ω j' t i).mat).trace.re) =
        f ω ⟨j' + 1, by omega⟩ i sv)
    (q : Fin (g + 1)) (i : Fin m)
    (hA_int : Integrable (fun ω => ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
      driftMatrix (rotp r g γ) (fun k i' => f ω k i' sv) ⟨g * rotStep r γ, Nat.lt_succ_self _⟩ q i *
        rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff ω q i sv) pub)
    (hB_int : Integrable (fun ω => ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
      ((driftMatrix (rotp r g γ) (fun k i' => f ω k i' sv) ⟨g * rotStep r γ, Nat.lt_succ_self _⟩ q i) ^ 2 +
        ∑ j' : Fin (rowLast r g γ q).val, (rotp r g γ ⟨j'.val + 1, by omega⟩ q) ^ 2 *
          (specs ω j'.val).stepAvg (fun t =>
            (((specs ω j'.val).stateAt t sv).m *
              ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re))) pub)
    (hnRow_gain_int : ∀ j' ∈ Finset.range (rowLast r g γ q).val, Integrable (fun ω =>
      measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain (uniformSigns K) (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2)
          (rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff ω q i))) pub) :
    let p := rotp r g γ
    let T := g * rotStep r γ
    let p_unif := uniformSigns K
    let nRow := rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff
    (∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) *
        driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i * nRow ω q i sv ∂pub) ^ 2 ≤
      (4 * Real.exp 8) *
        (∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) *
          ((driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 +
            ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
              (specs ω j'.val).stepAvg (fun t =>
                (((specs ω j'.val).stateAt t sv).m *
                  ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re)) ∂pub) *
        (∑ j' ∈ Finset.range (rowLast r g γ q).val, measAvgGain pub specs j' (fun ω => nRow ω q i)) := by
  intro p T p_unif nRow
  set rq := (rowLast r g γ q).val
  let dCoeff : Ω → Fin K → ℝ := fun ω a =>
    if stepOf a ∈ rowSupp r g γ q ∧ coordOf a = i then p (stepOf a) q * coeff ω a else 0
  have hnRow_lin : ∀ ω sv, nRow ω q i sv = ∑ a : Fin K, dCoeff ω a * signCoord a sv := by
    intro ω sv; dsimp only [nRow, rowNoise, signNoise, dCoeff]
    have hbi : ∑ k ∈ rowSupp r g γ q, p k q *
          ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i), coeff ω a * signCoord a sv =
        ∑ k ∈ rowSupp r g γ q, ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
          (p (stepOf a) q * coeff ω a) * signCoord a sv := by
      refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2.1]; ring
    rw [hbi, ← Finset.sum_biUnion]
    · have hS : (rowSupp r g γ q).biUnion
          (fun k => Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i)) =
          Finset.univ.filter (fun a : Fin K => stepOf a ∈ rowSupp r g γ q ∧ coordOf a = i) := by
        ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h1, h2, h3⟩ => ⟨h2 ▸ h1, h3⟩, fun ⟨h1, h2⟩ => ⟨stepOf a, h1, rfl, h2⟩⟩
      rw [hS, Finset.sum_filter]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    · intro k₁ _ k₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro a ha1 ha2
      exact hne ((Finset.mem_filter.mp ha1).2.1.symm.trans (Finset.mem_filter.mp ha2).2.1)
  have hFT_eq : ∀ ω sv, driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i =
      ∑ k : Fin (T + 1), p k q * f ω k i sv := fun ω sv => by
    unfold driftMatrix; congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]; exact Nat.lt_succ_iff.mp k.isLt
  -- Stage 1: For each fixed `ω`, apply `integral_sq_le_mul_of_pointwise_sq` over `measPrefixMeasure (specs ω) rq`!
  have hω_sq : ∀ ω : Ω,
      (∑ sv : SignVec K, (p_unif sv : ℝ) *
        driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i * nRow ω q i sv) ^ 2 ≤
      (4 * Real.exp 8) *
        (∑ sv : SignVec K, (p_unif sv : ℝ) *
          ((driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 +
            ∑ j' : Fin rq, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
              (specs ω j'.val).stepAvg (fun t =>
                (((specs ω j'.val).stateAt t sv).m *
                  ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re))) *
        (∑ j' ∈ Finset.range rq, measPrefixAvg (specs ω) (j' + 1) (fun tp =>
          replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i))) := by
    intro ω
    let Qop : MeasStopPrefix (specs ω) rq → Matrix (ReplayReg (d ω) rq) (ReplayReg (d ω) rq) ℂ :=
      measRowReplayOp (r := r) (g := g) (γ := γ) (specs ω) (f ω 0 i (fun _ => false))
        (fun j t => T_op ω j t i) q
    have hQop_herm : ∀ tp, (Qop tp)ᴴ = Qop tp := fun tp => measRowReplayOp_herm _ _ _ q tp
    let aFun : MeasStopPrefix (specs ω) rq → ℝ := fun tp =>
      ∑ sv : SignVec K, (p_unif sv : ℝ) * nRow ω q i sv * ((measPrefixState (specs ω) rq tp sv).m * Qop tp).trace.re
    let bFun : MeasStopPrefix (specs ω) rq → ℝ := fun tp =>
      ∑ sv : SignVec K, (p_unif sv : ℝ) * ((measPrefixState (specs ω) rq tp sv).m * (Qop tp * Qop tp)).trace.re
    let cFun : MeasStopPrefix (specs ω) rq → ℝ := fun tp =>
      ∑ j' ∈ Finset.range rq, replayGamma p_unif (measSlotStateAt (specs ω) tp) j' (nRow ω q i)
    have hms_sv : ∀ sv : SignVec K,
        Integrable (fun tp => ((measPrefixState (specs ω) rq tp sv).m * Qop tp).trace.re) (measPrefixMeasure (specs ω) rq) ∧
        Integrable (fun tp => ((measPrefixState (specs ω) rq tp sv).m * (Qop tp * Qop tp)).trace.re) (measPrefixMeasure (specs ω) rq) ∧
        measPrefixAvg (specs ω) rq (fun tp => ((measPrefixState (specs ω) rq tp sv).m * Qop tp).trace.re) =
          driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i ∧
        measPrefixAvg (specs ω) rq (fun tp => ((measPrefixState (specs ω) rq tp sv).m * (Qop tp * Qop tp)).trace.re) ≤
          (driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 +
            ∑ j' : Fin rq, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
              (specs ω j'.val).stepAvg (fun t =>
                (((specs ω j'.val).stateAt t sv).m *
                  ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re) := by
      intro sv
      have hQ_sv : Qop = measRowReplayOp (r := r) (g := g) (γ := γ) (specs ω) (f ω 0 i sv)
          (fun j t => T_op ω j t i) q := by
        funext tp; dsimp only [Qop]; rw [hf0_const ω i (fun _ => false) sv]
      rw [hQ_sv, hFT_eq ω sv]
      exact measRowReplayOp_mean_and_second_moment hg hgr hγ0 hγ1 (specs ω) (fun j t => T_op ω j t i)
        (fun k => f ω k i sv) q sv
        (fun j' => hT_mean_int ω j'.val (by have := j'.isLt; have := (rowLast r g γ q).isLt; omega) i sv)
        (fun j' => hT_sq_int ω j'.val (by have := j'.isLt; have := (rowLast r g γ q).isLt; omega) i sv)
        (fun j' => hdrift_mean ω j'.val (by have := j'.isLt; have := (rowLast r g γ q).isLt; omega) i sv)
    have ha_int : Integrable aFun (measPrefixMeasure (specs ω) rq) :=
      integrable_finsetSum Finset.univ fun sv _ => (hms_sv sv).1.const_mul _
    have hb_int : Integrable bFun (measPrefixMeasure (specs ω) rq) :=
      integrable_finsetSum Finset.univ fun sv _ => (hms_sv sv).2.1.const_mul _
    have hc_term_int : ∀ j' ∈ Finset.range rq,
        Integrable (fun tp : MeasStopPrefix (specs ω) rq =>
          replayGamma p_unif (measSlotStateAt (specs ω) tp) j' (nRow ω q i))
          (measPrefixMeasure (specs ω) rq) := fun j' hj' => by
      have hlt : j' < rq := Finset.mem_range.mp hj'
      have heq : (fun tp : MeasStopPrefix (specs ω) rq =>
            replayGamma p_unif (measSlotStateAt (specs ω) tp) j' (nRow ω q i)) =
          fun tp => replayGain p_unif (measPrefixState (specs ω) j' (measPrefixTake (specs ω) (j' + 1) hlt tp).1)
            ((specs ω j').stateAt (measPrefixTake (specs ω) (j' + 1) hlt tp).2) (nRow ω q i) := funext fun tp => by
        rw [replayGamma_measSlotStateAt p_unif (specs ω) tp j' hlt, measPrefixTake_succ (specs ω) j' hlt tp]
      rw [heq]
      exact (measPrefixTake_measurePreserving (specs ω) (j' + 1) hlt).integrable_comp_of_integrable
        (integrable_replayGain_measPrefix p_unif (specs ω) j' (nRow ω q i))
    have hc_int : Integrable cFun (measPrefixMeasure (specs ω) rq) :=
      integrable_finsetSum (Finset.range rq) hc_term_int
    have hpt_rad : ∀ tp : MeasStopPrefix (specs ω) rq,
        (aFun tp) ^ 2 ≤ (4 * Real.exp 8) * bFun tp * cFun tp := by
      intro tp
      have hrad := lem_gain_information_rademacher (r := rq) (ProbDistribution.constant ())
        (fun _ => measSlotStateAt (specs ω) tp) (fun _ => dCoeff ω) (fun _ => Qop tp) (fun _ => hQop_herm tp)
      simp [ProbDistribution.constant] at hrad
      have hpre : ∀ sv, replayPrefix (measSlotStateAt (specs ω) tp) rq sv = measPrefixState (specs ω) rq tp sv := fun sv => by
        rw [replayPrefix_measSlotStateAt (specs ω) tp rq le_rfl sv, measPrefixTake_self]
      dsimp only [aFun, bFun, cFun, p_unif]
      simp_rw [← hnRow_lin ω] at hrad
      simpa only [hpre] using hrad
    have hcs := integral_sq_le_mul_of_pointwise_sq (measPrefixMeasure (specs ω) rq)
      (by positivity : 0 ≤ 4 * Real.exp 8) ha_int hb_int hc_int
      (fun tp => Finset.sum_nonneg fun sv _ => mul_nonneg (prob_nonneg p_unif sv)
        (trace_mstate_mul_sq_nonneg' (measPrefixState (specs ω) rq tp sv) (Qop tp) (hQop_herm tp)))
      (fun tp => Finset.sum_nonneg fun j' hj' => by
        rw [replayGamma_measSlotStateAt p_unif (specs ω) tp j' (Finset.mem_range.mp hj')]
        exact (replayGain_hasPSDBilin p_unif _ _).nonneg _)
      hpt_rad
    have hA_ev : ∫ tp, aFun tp ∂(measPrefixMeasure (specs ω) rq) =
        ∑ sv : SignVec K, (p_unif sv : ℝ) *
          driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i * nRow ω q i sv := by
      dsimp only [aFun]
      rw [integral_finsetSum Finset.univ fun sv _ => (hms_sv sv).1.const_mul _]
      refine Finset.sum_congr rfl fun sv _ => ?_
      rw [integral_const_mul]; change _ * measPrefixAvg (specs ω) rq _ = _; rw [(hms_sv sv).2.2.1]; ring
    have hB_ev : ∫ tp, bFun tp ∂(measPrefixMeasure (specs ω) rq) ≤
        ∑ sv : SignVec K, (p_unif sv : ℝ) *
          ((driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 +
            ∑ j' : Fin rq, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
              (specs ω j'.val).stepAvg (fun t =>
                (((specs ω j'.val).stateAt t sv).m *
                  ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re)) := by
      dsimp only [bFun]
      rw [integral_finsetSum Finset.univ fun sv _ => (hms_sv sv).2.1.const_mul _]
      refine Finset.sum_le_sum fun sv _ => ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hms_sv sv).2.2.2 (prob_nonneg p_unif sv)
    have hC_ev : ∫ tp, cFun tp ∂(measPrefixMeasure (specs ω) rq) =
        ∑ j' ∈ Finset.range rq, measPrefixAvg (specs ω) (j' + 1) (fun tp =>
          replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i)) := by
      dsimp only [cFun]
      rw [integral_finsetSum (Finset.range rq) hc_term_int]
      refine Finset.sum_congr rfl fun j' hj' => ?_
      have hlt : j' < rq := Finset.mem_range.mp hj'
      have heq : (fun tp : MeasStopPrefix (specs ω) rq =>
            replayGamma p_unif (measSlotStateAt (specs ω) tp) j' (nRow ω q i)) =
          fun tp => replayGain p_unif (measPrefixState (specs ω) j' (measPrefixTake (specs ω) (j' + 1) hlt tp).1)
            ((specs ω j').stateAt (measPrefixTake (specs ω) (j' + 1) hlt tp).2) (nRow ω q i) := funext fun tp => by
        rw [replayGamma_measSlotStateAt p_unif (specs ω) tp j' hlt, measPrefixTake_succ (specs ω) j' hlt tp]
      rw [heq]
      exact measPrefixAvg_prefixTake (specs ω) (j' + 1) hlt
        (measurable_replayGain_measPrefix p_unif (specs ω) j' (nRow ω q i)).aestronglyMeasurable
    rw [hA_ev, hC_ev] at hcs
    have hC_nn : 0 ≤ ∑ j' ∈ Finset.range rq, measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i)) :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => (replayGain_hasPSDBilin _ _ _).nonneg _
    exact hcs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_ev (by positivity)) hC_nn)
  -- Stage 2: Apply `integral_sq_le_mul_of_pointwise_sq` over `(Ω, pub)`!
  have hC_sum_int : Integrable (fun ω => ∑ j' ∈ Finset.range rq, measPrefixAvg (specs ω) (j' + 1) (fun tp =>
      replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i))) pub :=
    integrable_finsetSum (Finset.range rq) hnRow_gain_int
  have hpub_cs := integral_sq_le_mul_of_pointwise_sq pub (by positivity : 0 ≤ 4 * Real.exp 8)
    hA_int hB_int hC_sum_int
    (fun ω => Finset.sum_nonneg fun sv _ => mul_nonneg (prob_nonneg p_unif sv)
      (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j' _ => mul_nonneg (sq_nonneg _)
        (MeasReplayStepSpec.stepAvg_nonneg (specs ω j'.val) fun t =>
          trace_mstate_mul_sq_nonneg' ((specs ω j'.val).stateAt t sv) (T_op ω j'.val t i).mat (T_op ω j'.val t i).H))))
    (fun ω => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => (replayGain_hasPSDBilin _ _ _).nonneg _)
    hω_sq
  rw [integral_finsetSum (Finset.range rq) hnRow_gain_int] at hpub_cs
  exact hpub_cs

/-- Step 2 of `lem_feedback_noise_measurable`: combining Step 1 with Option (i)/(ii) at each `j' < T`. -/
private lemma mfb_step2_block_bound
    {r g K m : ℕ} {γ Λ : ℝ} {B : ℕ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hΛ : 1 ≤ Λ) (hB : Λ * (rotStep r γ : ℝ) ≤ (B : ℝ))
    {Ω : Type} [MeasurableSpace Ω] (pub : Measure Ω)
    (stepOf : Fin K → Fin (g * rotStep r γ + 1)) (coordOf : Fin K → Fin m) (coeff : Ω → Fin K → ℝ)
    (u ξ : Fin (g * rotStep r γ + 1) → ℝ)
    (hξ_pos : ∀ k, 0 < ξ k) (hξ_le_u : ∀ k, ξ k ≤ u k)
    (hξ_mono : Monotone ξ)
    (hξ_step : ∀ k j, k < j → pathGram (rotp r g γ) j k ≠ 0 → ξ j ≤ 2 * ξ k)
    (C_coeff C_T C_hol : ℝ) (hCcoeff : 0 ≤ C_coeff)
    (hcoeff_sq : ∀ ω k i,
      ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i), (coeff ω a) ^ 2 ≤
        C_coeff / ((u k) ^ 2 * ((if k.val = 0 then rotStep r γ * B else B : ℕ) : ℝ)))
    (y : Ω → Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ)
    (E : Fin (g * rotStep r γ + 1) → ℝ) (hE_nn : ∀ k, 0 ≤ E k)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, MeasReplayStepSpec K m (d ω j))
    (T_op : ∀ ω j, (specs ω j).StopType → Fin m → HermitianMat (d ω j) ℂ)
    (hcausal : ∀ ω (j' : ℕ), j' < g * rotStep r γ → ∀ (a : Fin K),
      j' + 1 ≤ (stepOf a).val → ∀ t s, (specs ω j').stateAt t (flipSign a s) = (specs ω j').stateAt t s)
    (j' : ℕ) (hj : j' < g * rotStep r γ)
    (hnRow_gain_int : ∀ q i, Integrable (fun ω => measPrefixAvg (specs ω) (j' + 1) (fun tp =>
      replayGain (uniformSigns K) (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2)
        (rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff ω q i))) pub)
    (hsign_gain_int : ∀ a, Integrable (fun ω => measPrefixAvg (specs ω) (j' + 1) (fun tp =>
      replayGain (uniformSigns K) (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2)
        (signCoord a))) pub)
    (hcHat_gain_int : ∀ i, Integrable (fun ω => measPrefixAvg (specs ω) (j' + 1) (fun tp =>
      replayGain (uniformSigns K) (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2)
        (fun sv => pathPred (rotp r g γ) (fun k i' => y ω k i' sv) ⟨j' + 1, Nat.succ_lt_succ hj⟩ i))) pub)
    (hT_sq_all_int : Integrable (fun ω => (specs ω j').stepAvg (fun t =>
      ∑ i : Fin m, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
        (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re)) pub)
    (hdrift_sq_j : (∫ ω, (specs ω j').stepAvg (fun t =>
      ∑ i : Fin m, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
        (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re) ∂pub) ≤
      C_T * E ⟨j' + 1, Nat.succ_lt_succ hj⟩)
    (hopt_j :
      (∀ ω, ∃ σ₀ H₀ α T_field,
        specs ω j' = MeasReplayStepSpec.field σ₀ H₀
          (32 * (ξ ⟨j' + 1, Nat.succ_lt_succ hj⟩) ^ 2 / γ)
          (fun i s => pathPred (rotp r g γ) (fun k i' => y ω k i' s) ⟨j' + 1, Nat.succ_lt_succ hj⟩ i)
          T_field α ∧
        (∀ t : (specs ω j').StopType, T_op ω j' t = T_field)) ∨
      ((∀ ω, (specs ω j').isHolevo) ∧
        (∀ ω, Integrable (fun t => WUP.InfoGain.holevoInfo (uniformSigns K) ((specs ω j').stateAt t))
          (specs ω j').stopMeasure) ∧
        Integrable (fun ω => (specs ω j').stepAvg (fun t =>
          WUP.InfoGain.holevoInfo (uniformSigns K) ((specs ω j').stateAt t))) pub ∧
        (∫ ω, (specs ω j').stepAvg (fun t =>
          WUP.InfoGain.holevoInfo (uniformSigns K) ((specs ω j').stateAt t)) ∂pub) ≤
          C_hol * (ξ ⟨j' + 1, Nat.succ_lt_succ hj⟩) ^ 2 * E ⟨j' + 1, Nat.succ_lt_succ hj⟩)) :
    let p := rotp r g γ
    let C1 : ℝ := max (18 * C_coeff ^ 2 * C_T) (C_coeff * C_hol / 32)
    Λ * (∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
          ∑ i : Fin m, measAvgGain pub specs j' (fun ω => rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff ω q i)) ≤
      C1 * γ ^ 2 * E ⟨j' + 1, Nat.succ_lt_succ hj⟩ +
        (1 / 6) * ∑ i : Fin m, measAvgGain pub specs j'
          (fun ω sv => pathPred p (fun k i' => y ω k i' sv) ⟨j' + 1, Nat.succ_lt_succ hj⟩ i) := by
  intro p C1
  let p_unif := uniformSigns K
  let jFin : Fin (g * rotStep r γ + 1) := ⟨j' + 1, Nat.succ_lt_succ hj⟩
  let R_j : ℝ := ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
    ∑ i : Fin m, measAvgGain pub specs j' (fun ω => rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff ω q i)
  let G_j : ℝ := ∑ a : Fin K, measAvgGain pub specs j' (fun _ => signCoord a)
  have hξj_pos : 0 < ξ jFin := hξ_pos jFin
  have hR := mfb_step1_row_gain_le hg hgr hγ0 hγ1 hΛ hB pub stepOf coordOf coeff u ξ
    hξ_pos hξ_le_u hξ_mono hξ_step C_coeff hCcoeff hcoeff_sq specs hcausal j' hj
    hnRow_gain_int hsign_gain_int
  rcases hopt_j with hfield | ⟨hholevo, hhol_stop_int, hhol_pub_int, hhol_bound⟩
  · let cHat : Ω → Fin m → SignVec K → ℝ := fun ω i sv => pathPred p (fun k i' => y ω k i' sv) jFin i
    have hω_pt : ∀ ω : Ω,
        (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) *
          ∑ a : Fin K, measPrefixAvg (specs ω) (j' + 1) (fun tp =>
            replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a)) ≤
        18 * C_coeff ^ 2 * γ ^ 2 * (specs ω j').stepAvg (fun t =>
          ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re) +
        (1 / 6) * ∑ i : Fin m, measPrefixAvg (specs ω) (j' + 1) (fun tp =>
          replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (cHat ω i)) := by
      intro ω
      obtain ⟨σ₀, H₀, α, T_field, hsp, hTeq⟩ := hfield ω
      have htp : ∀ tp : MeasStopPrefix (specs ω) j',
          (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) *
            ∑ a : Fin K, (specs ω j').stepAvg (fun t =>
              replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) (signCoord a)) ≤
          18 * C_coeff ^ 2 * γ ^ 2 * (specs ω j').stepAvg (fun t =>
            ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
              (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re) +
          (1 / 6) * ∑ i : Fin m, (specs ω j').stepAvg (fun t =>
            replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) (cHat ω i)) := by
        intro tp
        simp_rw [hTeq]
        exact measStepAvg_field_young_bound p_unif (measPrefixState (specs ω) j' tp) (specs ω j')
          σ₀ H₀ (cHat ω) T_field α hCcoeff hγ0 hξj_pos hsp
      have hL_a : ∀ a : Fin K, Integrable (fun tp : MeasStopPrefix (specs ω) j' =>
          (specs ω j').stepAvg (fun t =>
            replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) (signCoord a)))
          (measPrefixMeasure (specs ω) j') := fun a =>
        (integrable_replayGain_measPrefix p_unif (specs ω) j' (signCoord a)).integral_prod_left
      have hR2_i : ∀ i : Fin m, Integrable (fun tp : MeasStopPrefix (specs ω) j' =>
          (specs ω j').stepAvg (fun t =>
            replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) (cHat ω i)))
          (measPrefixMeasure (specs ω) j') := fun i =>
        (integrable_replayGain_measPrefix p_unif (specs ω) j' (cHat ω i)).integral_prod_left
      have hL_tp : Integrable (fun tp : MeasStopPrefix (specs ω) j' =>
          (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) *
            ∑ a : Fin K, (specs ω j').stepAvg (fun t =>
              replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) (signCoord a)))
          (measPrefixMeasure (specs ω) j') :=
        (integrable_finsetSum Finset.univ fun a _ => hL_a a).const_mul _
      have hR2_tp : Integrable (fun tp : MeasStopPrefix (specs ω) j' =>
          (1 / 6) * ∑ i : Fin m, (specs ω j').stepAvg (fun t =>
            replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) (cHat ω i)))
          (measPrefixMeasure (specs ω) j') :=
        (integrable_finsetSum Finset.univ fun i _ => hR2_i i).const_mul _
      let cE : ℝ := 18 * C_coeff ^ 2 * γ ^ 2 * (specs ω j').stepAvg (fun t =>
        ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
          (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re)
      have hm : (∫ tp, ((C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) *
            ∑ a : Fin K, (specs ω j').stepAvg (fun t =>
              replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) (signCoord a)))
            ∂(measPrefixMeasure (specs ω) j')) ≤
          ∫ tp, (cE + (1 / 6) * ∑ i : Fin m, (specs ω j').stepAvg (fun t =>
            replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) (cHat ω i)))
            ∂(measPrefixMeasure (specs ω) j') :=
        integral_mono hL_tp ((integrable_const cE).add hR2_tp) htp
      rw [integral_const_mul, integral_finsetSum Finset.univ (fun a _ => hL_a a),
        integral_add (f := fun _ => cE)
          (g := fun tp => (1 / 6) * ∑ i : Fin m, (specs ω j').stepAvg (fun t =>
            replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) (cHat ω i)))
          (integrable_const cE) hR2_tp,
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_finsetSum Finset.univ (fun i _ => hR2_i i)] at hm
      have hsucc_a : ∀ a : Fin K,
          (∫ tp, (specs ω j').stepAvg (fun t =>
            replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) (signCoord a))
            ∂(measPrefixMeasure (specs ω) j')) =
          measPrefixAvg (specs ω) (j' + 1) (fun tp =>
            replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a)) :=
        fun a => (measPrefixAvg_succ (specs ω) j' (integrable_replayGain_measPrefix p_unif (specs ω) j' (signCoord a))).symm
      have hsucc_i : ∀ i : Fin m,
          (∫ tp, (specs ω j').stepAvg (fun t =>
            replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) (cHat ω i))
            ∂(measPrefixMeasure (specs ω) j')) =
          measPrefixAvg (specs ω) (j' + 1) (fun tp =>
            replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (cHat ω i)) :=
        fun i => (measPrefixAvg_succ (specs ω) j' (integrable_replayGain_measPrefix p_unif (specs ω) j' (cHat ω i))).symm
      simp_rw [hsucc_a, hsucc_i] at hm
      exact hm
    have hpub_L : Integrable (fun ω => (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) *
        ∑ a : Fin K, measPrefixAvg (specs ω) (j' + 1) (fun tp =>
          replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a))) pub :=
      (integrable_finsetSum Finset.univ fun a _ => hsign_gain_int a).const_mul _
    have hpub_R1 : Integrable (fun ω => 18 * C_coeff ^ 2 * γ ^ 2 * (specs ω j').stepAvg (fun t =>
        ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
          (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re)) pub :=
      hT_sq_all_int.const_mul _
    have hpub_R2 : Integrable (fun ω => (1 / 6) * ∑ i : Fin m, measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (cHat ω i))) pub :=
      (integrable_finsetSum Finset.univ fun i _ => hcHat_gain_int i).const_mul _
    have hmono : (∫ ω, ((C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) *
          ∑ a : Fin K, measPrefixAvg (specs ω) (j' + 1) (fun tp =>
            replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a))) ∂pub) ≤
        ∫ ω, ((18 * C_coeff ^ 2 * γ ^ 2 * (specs ω j').stepAvg (fun t =>
            ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
              (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re)) +
          (1 / 6) * ∑ i : Fin m, measPrefixAvg (specs ω) (j' + 1) (fun tp =>
            replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (cHat ω i))) ∂pub :=
      integral_mono hpub_L (hpub_R1.add hpub_R2) hω_pt
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun a _ => hsign_gain_int a),
      integral_add (f := fun ω => 18 * C_coeff ^ 2 * γ ^ 2 * (specs ω j').stepAvg (fun t =>
          ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re))
        (g := fun ω => (1 / 6) * ∑ i : Fin m, measPrefixAvg (specs ω) (j' + 1) (fun tp =>
          replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (cHat ω i)))
        hpub_R1 hpub_R2,
      integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ (fun i _ => hcHat_gain_int i)] at hmono
    have hsq := mul_le_mul_of_nonneg_left hdrift_sq_j (by positivity : 0 ≤ 18 * C_coeff ^ 2 * γ ^ 2)
    have hC1 : 18 * C_coeff ^ 2 * C_T ≤ C1 := le_max_left _ _
    have hE_ge0 : 0 ≤ γ ^ 2 * E jFin := mul_nonneg (sq_nonneg _) (hE_nn jFin)
    change (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) * G_j ≤
        18 * C_coeff ^ 2 * γ ^ 2 * (∫ ω, (specs ω j').stepAvg (fun t =>
          ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re) ∂pub) +
        (1 / 6) * ∑ i : Fin m, measAvgGain pub specs j'
          (fun ω sv => pathPred p (fun k i' => y ω k i' sv) jFin i) at hmono
    change Λ * R_j ≤ (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) * G_j at hR
    change Λ * R_j ≤ _
    nlinarith
  · have hG_le_hol : G_j ≤ (3 / Real.pi) * ∫ ω, (specs ω j').stepAvg
        (fun t => WUP.InfoGain.holevoInfo p_unif ((specs ω j').stateAt t)) ∂pub := by
      have hω_hol : ∀ ω : Ω,
          ∑ a : Fin K, measPrefixAvg (specs ω) (j' + 1) (fun tp =>
            replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a)) ≤
          (3 / Real.pi) * (specs ω j').stepAvg
            (fun t => WUP.InfoGain.holevoInfo p_unif ((specs ω j').stateAt t)) := by
        intro ω
        have hL_a : ∀ a : Fin K, Integrable (fun tp : MeasStopPrefix (specs ω) j' =>
            (specs ω j').stepAvg (fun t =>
              replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) (signCoord a)))
            (measPrefixMeasure (specs ω) j') := fun a =>
          (integrable_replayGain_measPrefix p_unif (specs ω) j' (signCoord a)).integral_prod_left
        have hL_tp : Integrable (fun tp : MeasStopPrefix (specs ω) j' =>
            ∑ a : Fin K, (specs ω j').stepAvg (fun t =>
              replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) (signCoord a)))
            (measPrefixMeasure (specs ω) j') :=
          integrable_finsetSum Finset.univ fun a _ => hL_a a
        have hm := integral_mono hL_tp
          (integrable_const ((3 / Real.pi) * (specs ω j').stepAvg
            (fun t => WUP.InfoGain.holevoInfo p_unif ((specs ω j').stateAt t))))
          (fun tp => measStepAvg_holevo_gain_bound p_unif (measPrefixState (specs ω) j' tp)
            (specs ω j') (hholevo ω) (hhol_stop_int ω))
        rw [integral_finsetSum Finset.univ (fun a _ => hL_a a),
          integral_const, probReal_univ, one_smul] at hm
        have hsucc_a : ∀ a : Fin K,
            (∫ tp, (specs ω j').stepAvg (fun t =>
              replayGain p_unif (measPrefixState (specs ω) j' tp) ((specs ω j').stateAt t) (signCoord a))
              ∂(measPrefixMeasure (specs ω) j')) =
            measPrefixAvg (specs ω) (j' + 1) (fun tp =>
              replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a)) :=
          fun a => (measPrefixAvg_succ (specs ω) j' (integrable_replayGain_measPrefix p_unif (specs ω) j' (signCoord a))).symm
        simp_rw [hsucc_a] at hm; exact hm
      have hm := integral_mono (integrable_finsetSum Finset.univ fun a _ => hsign_gain_int a)
        (hhol_pub_int.const_mul (3 / Real.pi)) hω_hol
      rw [integral_finsetSum Finset.univ (fun a _ => hsign_gain_int a), integral_const_mul] at hm
      exact hm
    have h3pi : 3 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    have hhol_nn : 0 ≤ ∫ ω, (specs ω j').stepAvg
        (fun t => WUP.InfoGain.holevoInfo p_unif ((specs ω j').stateAt t)) ∂pub := by
      have h1 : 0 ≤ G_j := Finset.sum_nonneg fun _ _ => measAvgGain_nonneg pub specs j' _
      have hpos : 0 < 3 / Real.pi := div_pos (by norm_num) Real.pi_pos
      nlinarith
    have hG_le : G_j ≤ C_hol * (ξ jFin) ^ 2 * E jFin :=
      hG_le_hol.trans ((mul_le_mul_of_nonneg_right h3pi hhol_nn).trans (by linarith))
    have hmul := mul_le_mul_of_nonneg_left hG_le (by positivity : 0 ≤ (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2))
    have hsimp : (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) * (C_hol * (ξ jFin) ^ 2 * E jFin) =
        (C_coeff * C_hol / 32) * γ ^ 2 * E jFin := by field_simp [hξj_pos.ne']
    rw [hsimp] at hmul
    have hC1 : C_coeff * C_hol / 32 ≤ C1 := le_max_right _ _
    have hΓ_nn : 0 ≤ ∑ i : Fin m, measAvgGain pub specs j'
        (fun ω sv => pathPred p (fun k i' => y ω k i' sv) jFin i) :=
      Finset.sum_nonneg fun _ _ => measAvgGain_nonneg pub specs j' _
    have hE_ge0 : 0 ≤ γ ^ 2 * E jFin := mul_nonneg (sq_nonneg _) (hE_nn jFin)
    change Λ * R_j ≤ (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) * G_j at hR
    change Λ * R_j ≤ _
    nlinarith

/-- **Lemma D.1 (`lem_feedback_noise_measurable`, `lem:feedback-noise`, `sec_information.tex:104–273`)**:
    General measurable probability-space & measurable stop-space lift of `lem_feedback_noise`:
    works for ANY measurable public probability space `(Ω, [MeasurableSpace Ω], pub, [IsProbabilityMeasure pub])`,
    ANY measurable replay step family `specs : ∀ ω j, MeasReplayStepSpec K m (d ω j)` (including
    uncountable/continuous stop spaces in Option (ii)), and ANY measurable integrable stop-dependent
    Hermitian drift tests `T_op : ∀ ω j, (specs ω j).StopType → Fin m → HermitianMat (d ω j) ℂ`
    (zero `[Fintype Ω]`, zero `[Fintype Stop]`, zero continuity on `T_op`!). -/
theorem lem_feedback_noise_measurable
    {r g K m : ℕ} {γ Λ : ℝ} {B : ℕ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hΛ : 1 ≤ Λ) (hB : Λ * (rotStep r γ : ℝ) ≤ (B : ℝ))
    {Ω : Type} [MeasurableSpace Ω] (pub : Measure Ω) [IsProbabilityMeasure pub]
    (stepOf : Fin K → Fin (g * rotStep r γ + 1))
    (coordOf : Fin K → Fin m)
    (coeff : Ω → Fin K → ℝ)
    (u ξ : Fin (g * rotStep r γ + 1) → ℝ) (u_star C_su : ℝ)
    (hu_pos : ∀ k, 0 < u k) (hu_le : ∀ k, u k ≤ u_star)
    (hsu : (rotStep r γ : ℝ) * u_star ^ 2 ≤ C_su) (hCsu : 0 ≤ C_su)
    (hξ_pos : ∀ k, 0 < ξ k) (hξ_le_u : ∀ k, ξ k ≤ u k)
    (hξ_mono : Monotone ξ)
    (hξ_step : ∀ k j, k < j → pathGram (rotp r g γ) j k ≠ 0 → ξ j ≤ 2 * ξ k)
    (C_coeff C_z C_β C_T C_hol : ℝ)
    (hCcoeff : 0 ≤ C_coeff) (hCz : 0 ≤ C_z) (hCβ : 0 ≤ C_β) (hCT : 0 ≤ C_T) (_hChol : 0 ≤ C_hol)
    (hcoeff_meas : ∀ a : Fin K, AEStronglyMeasurable (fun ω => coeff ω a) pub)
    (hcoeff_sq : ∀ ω k i,
      ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i), (coeff ω a) ^ 2 ≤
        C_coeff / ((u k) ^ 2 * ((if k.val = 0 then rotStep r γ * B else B : ℕ) : ℝ)))
    (b : Fin m → ℝ)
    (f β z : Ω → Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ)
    (hf0_const : ∀ ω i s₁ s₂, f ω 0 i s₁ = f ω 0 i s₂)
    (hβ0_const : ∀ ω i s₁ s₂, β ω 0 i s₁ = β ω 0 i s₂)
    (hf_meas : ∀ k i sv, AEStronglyMeasurable (fun ω => f ω k i sv) pub)
    (hf_sq_int : ∀ k i sv, Integrable (fun ω => (f ω k i sv) ^ 2) pub)
    (hβ_meas : ∀ k i sv, AEStronglyMeasurable (fun ω => β ω k i sv) pub)
    (hβ_sq_int : ∀ k i sv, Integrable (fun ω => (β ω k i sv) ^ 2) pub)
    (hz_meas : ∀ k i sv, AEStronglyMeasurable (fun ω => z ω k i sv) pub)
    (hz_sq_int : ∀ k i sv, Integrable (fun ω => (z ω k i sv) ^ 2) pub)
    (W : ℝ) (E : Fin (g * rotStep r γ + 1) → ℝ)
    (hE0 : E 0 = W) (hW_nn : 0 ≤ W) (hE_nn : ∀ k, 0 ≤ E k)
    (hz_L2 : ∀ k,
      ((if k.val = 0 then rotStep r γ * B else B : ℕ) : ℝ) *
        (∫ ω, ∑ s : SignVec K, (uniformSigns K s : ℝ) * ∑ i : Fin m, (z ω k i s) ^ 2 ∂pub) ≤
        C_z * E k)
    (hβ_L2 : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val →
      (∫ ω, ∑ s : SignVec K, (uniformSigns K s : ℝ) * ∑ i : Fin m, (β ω j i s) ^ 2 ∂pub) ≤
        C_β * (u j) ^ 4 * E j)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, MeasReplayStepSpec K m (d ω j))
    (hB_meas : ∀ (r' : ℕ), r' ≤ g * rotStep r γ → ∀ x : SignVec K → ℝ,
      AEStronglyMeasurable (fun ω => measPrefixAvg (specs ω) r' (fun tp =>
        replayRisk (uniformSigns K) (measPrefixState (specs ω) r' tp) x)) pub)
    (T_op : ∀ ω j, (specs ω j).StopType → Fin m → HermitianMat (d ω j) ℂ)
    (hT_mean_int : ∀ ω (j' : ℕ) (_hj : j' < g * rotStep r γ) (i : Fin m) (sv : SignVec K),
      Integrable (fun t => (((specs ω j').stateAt t sv).m * (T_op ω j' t i).mat).trace.re)
        (specs ω j').stopMeasure)
    (hT_sq_int : ∀ ω (j' : ℕ) (_hj : j' < g * rotStep r γ) (i : Fin m) (sv : SignVec K),
      Integrable (fun t => (((specs ω j').stateAt t sv).m *
        ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re)
        (specs ω j').stopMeasure)
    (hT_sq_pub_int : ∀ (j' : ℕ) (_hj : j' < g * rotStep r γ) (i : Fin m) (sv : SignVec K),
      Integrable (fun ω => (specs ω j').stepAvg (fun t =>
        (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re)) pub)
    (hcausal : ∀ ω (j' : ℕ), j' < g * rotStep r γ → ∀ (a : Fin K),
      j' + 1 ≤ (stepOf a).val → ∀ t s,
        (specs ω j').stateAt t (flipSign a s) = (specs ω j').stateAt t s)
    (hdrift_mean : ∀ ω (j' : ℕ) (hj : j' < g * rotStep r γ) (i : Fin m) (s : SignVec K),
      (specs ω j').stepAvg (fun t =>
        (((specs ω j').stateAt t s).m * (T_op ω j' t i).mat).trace.re) =
        f ω ⟨j' + 1, by omega⟩ i s)
    (hdrift_sq : ∀ (j' : ℕ) (hj : j' < g * rotStep r γ),
      (∫ ω, (specs ω j').stepAvg (fun t =>
        ∑ i : Fin m, ∑ s : SignVec K, (uniformSigns K s : ℝ) *
          (((specs ω j').stateAt t s).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re) ∂pub) ≤
        C_T * E ⟨j' + 1, by omega⟩)
    (hopt : ∀ (j' : ℕ) (hj : j' < g * rotStep r γ),
      let p := rotp r g γ
      let n : Ω → Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ := fun ω k i s =>
        ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
          coeff ω a * signCoord a s
      let y : Ω → Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ := fun ω k i s =>
        b i + f ω k i s + β ω k i s + n ω k i s + z ω k i s
      (∀ ω, ∃ σ₀ H₀ α T_field,
        specs ω j' = MeasReplayStepSpec.field σ₀ H₀ (32 * (ξ ⟨j' + 1, by omega⟩) ^ 2 / γ)
          (fun i s => pathPred p (fun k i' => y ω k i' s) ⟨j' + 1, by omega⟩ i)
          T_field α ∧
        (∀ t, T_op ω j' t = T_field)) ∨
      ((∀ ω, (specs ω j').isHolevo) ∧
       (∀ ω, Integrable (fun t => WUP.InfoGain.holevoInfo (uniformSigns K) ((specs ω j').stateAt t))
         (specs ω j').stopMeasure) ∧
       Integrable (fun ω => (specs ω j').stepAvg
         (fun t => WUP.InfoGain.holevoInfo (uniformSigns K) ((specs ω j').stateAt t))) pub ∧
       (∫ ω, (specs ω j').stepAvg
         (fun t => WUP.InfoGain.holevoInfo (uniformSigns K) ((specs ω j').stateAt t)) ∂pub) ≤
         C_hol * (ξ ⟨j' + 1, by omega⟩) ^ 2 * E ⟨j' + 1, by omega⟩)) :
    let s := rotStep r γ
    let T := g * s
    let p := rotp r g γ
    let p_unif := uniformSigns K
    let n : Ω → Fin (T + 1) → Fin m → SignVec K → ℝ := fun ω k i s =>
      ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
        coeff ω a * signCoord a s
    let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
    let A : ℝ := ∫ ω, ∑ s : SignVec K, (p_unif s : ℝ) *
      frobSq (driftMatrix p (fun k i => f ω k i s) ⟨T, Nat.lt_succ_self T⟩) ∂pub
    let C_corr : ℝ := |∫ ω, ∑ s : SignVec K, (p_unif s : ℝ) *
      ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (fun k i' => f ω k i' s) ⟨T, Nat.lt_succ_self T⟩ q i *
          ∑ k : Fin (T + 1), p k q * n ω k i s ∂pub|
    C_corr ≤ feedbackNoiseConst C_coeff C_z C_β C_su C_T C_hol * γ *
      Real.sqrt ((A + γ ^ 2 * D) * D / Λ) := by
  intro s T p p_unif n D A C_corr
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (rotStep_bounds (le_trans hg hgr) hγ0 hγ1).1
  let nRow := rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff
  let C1 : ℝ := max (18 * C_coeff ^ 2 * C_T) (C_coeff * C_hol / 32)
  let CR : ℝ := C1 + C_z / 512 + C_β * C_su ^ 2 / 512 + C_T / 512
  let R_gain : ℕ → ℝ := fun j' =>
    ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
      ∑ i : Fin m, measAvgGain pub specs j' (fun ω => nRow ω q i)
  let y : Ω → Fin (T + 1) → Fin m → SignVec K → ℝ := fun ω k i sv =>
    b i + f ω k i sv + β ω k i sv + n ω k i sv + z ω k i sv
  -- Derive `L²(pub)` integrability for `coeff`, `n`, `nRow`, `dVec`, `F'`, `y`, `cHat`, `FT`
  have hcoeff_sq_int : ∀ a : Fin K, Integrable (fun ω => (coeff ω a) ^ 2) pub := fun a => by
    let k := stepOf a
    let i := coordOf a
    let M_c : ℝ := C_coeff / ((u k) ^ 2 * ((if k.val = 0 then s * B else B : ℕ) : ℝ))
    refine Integrable.of_bound ((hcoeff_meas a).pow 2) M_c (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hmem : a ∈ Finset.univ.filter (fun a' : Fin K => stepOf a' = k ∧ coordOf a' = i) := by simp [k, i]
    exact (Finset.single_le_sum (f := fun a' => (coeff ω a') ^ 2) (fun _ _ => sq_nonneg _) hmem).trans
      (hcoeff_sq ω k i)
  have hn_meas : ∀ k i sv, AEStronglyMeasurable (fun ω => n ω k i sv) pub := fun k i sv =>
    aestronglyMeasurable_finset_sum _ (fun a ω => coeff ω a * signCoord a sv) fun a _ =>
      (hcoeff_meas a).mul_const _
  have hn_sq_int : ∀ k i sv, Integrable (fun ω => (n ω k i sv) ^ 2) pub := fun k i sv =>
    integrable_sq_finset_sum _ (fun a ω => coeff ω a * signCoord a sv)
      (fun a _ => (hcoeff_meas a).mul_const _)
      (fun a _ => by
        have heq : (fun ω => (coeff ω a * signCoord a sv) ^ 2) = fun ω => (coeff ω a) ^ 2 := funext fun ω => by
          rw [mul_pow]; unfold signCoord; cases sv a <;> simp [signVal]
        rw [heq]; exact hcoeff_sq_int a)
  have hnRow_meas : ∀ q i sv, AEStronglyMeasurable (fun ω => nRow ω q i sv) pub := fun q i sv =>
    aestronglyMeasurable_finset_sum _ (fun k ω => p k q * n ω k i sv) fun k _ => (hn_meas k i sv).const_mul _
  have hnRow_sq_int : ∀ q i sv, Integrable (fun ω => (nRow ω q i sv) ^ 2) pub := fun q i sv =>
    integrable_sq_finset_sum _ (fun k ω => p k q * n ω k i sv)
      (fun k _ => (hn_meas k i sv).const_mul _)
      (fun k _ => by
        have heq : (fun ω => (p k q * n ω k i sv) ^ 2) = fun ω => (p k q) ^ 2 * (n ω k i sv) ^ 2 :=
          funext fun _ => mul_pow _ _ _
        rw [heq]; exact (hn_sq_int k i sv).const_mul _)
  have hdVec_meas : ∀ k i sv, AEStronglyMeasurable (fun ω => z ω k i sv + if 0 < k.val then β ω k i sv else 0) pub := by
    intro k i sv; by_cases hk : 0 < k.val
    · simp only [hk, ↓reduceIte]; exact (hz_meas k i sv).add (hβ_meas k i sv)
    · simp only [hk, ↓reduceIte, add_zero]; exact hz_meas k i sv
  have hdVec_sq_int : ∀ k i sv, Integrable (fun ω => (z ω k i sv + if 0 < k.val then β ω k i sv else 0) ^ 2) pub := by
    intro k i sv; by_cases hk : 0 < k.val
    · simp only [hk, ↓reduceIte]
      have hdom : Integrable (fun ω => 2 * (z ω k i sv) ^ 2 + 2 * (β ω k i sv) ^ 2) pub :=
        ((hz_sq_int k i sv).const_mul 2).add ((hβ_sq_int k i sv).const_mul 2)
      refine Integrable.mono' hdom (((hz_meas k i sv).add (hβ_meas k i sv)).pow 2)
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (z ω k i sv - β ω k i sv)]
    · simp only [hk, ↓reduceIte, add_zero]; exact hz_sq_int k i sv
  have hF'_meas : ∀ r' q i sv, AEStronglyMeasurable (fun ω =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ r'), p k q * f ω k i sv) pub :=
    fun r' q i sv => aestronglyMeasurable_finset_sum _ (fun k ω => p k q * f ω k i sv)
      fun k _ => (hf_meas k i sv).const_mul _
  have hF'_sq_int : ∀ r' q i sv, Integrable (fun ω =>
      (∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ r'), p k q * f ω k i sv) ^ 2) pub :=
    fun r' q i sv => integrable_sq_finset_sum _ (fun k ω => p k q * f ω k i sv)
      (fun k _ => (hf_meas k i sv).const_mul _)
      (fun k _ => by
        have heq : (fun ω => (p k q * f ω k i sv) ^ 2) = fun ω => (p k q) ^ 2 * (f ω k i sv) ^ 2 :=
          funext fun _ => mul_pow _ _ _
        rw [heq]; exact (hf_sq_int k i sv).const_mul _)
  have hy_meas : ∀ k i sv, AEStronglyMeasurable (fun ω => y ω k i sv) pub := fun k i sv =>
    (((aestronglyMeasurable_const.add (hf_meas k i sv)).add (hβ_meas k i sv)).add (hn_meas k i sv)).add (hz_meas k i sv)
  have hy_sq_int : ∀ k i sv, Integrable (fun ω => (y ω k i sv) ^ 2) pub := fun k i sv => by
    let g5 : Fin 5 → Ω → ℝ := fun idx ω => match idx with
      | 0 => b i | 1 => f ω k i sv | 2 => β ω k i sv | 3 => n ω k i sv | 4 => z ω k i sv
    have heq : (fun ω => (y ω k i sv) ^ 2) = fun ω => (∑ idx : Fin 5, g5 idx ω) ^ 2 := funext fun ω => by
      simp [Fin.sum_univ_five, g5, y]
    rw [heq]
    refine integrable_sq_finset_sum Finset.univ g5
      (fun idx _ => by fin_cases idx <;> simp [g5, aestronglyMeasurable_const, hf_meas, hβ_meas, hn_meas, hz_meas])
      (fun idx _ => by fin_cases idx <;> simp [g5, hf_sq_int, hβ_sq_int, hn_sq_int, hz_sq_int])
  have hcHat_meas : ∀ (j' : ℕ) (hj : j' < T) (i : Fin m) (sv : SignVec K),
      AEStronglyMeasurable (fun ω => pathPred p (fun k i' => y ω k i' sv) ⟨j' + 1, Nat.succ_lt_succ hj⟩ i) pub :=
    fun j' hj i sv => aestronglyMeasurable_finset_sum _
      (fun k ω => pathCoeff p ⟨j' + 1, Nat.succ_lt_succ hj⟩ k * y ω k i sv) fun k _ => (hy_meas k i sv).const_mul _
  have hcHat_sq_int : ∀ (j' : ℕ) (hj : j' < T) (i : Fin m) (sv : SignVec K),
      Integrable (fun ω => (pathPred p (fun k i' => y ω k i' sv) ⟨j' + 1, Nat.succ_lt_succ hj⟩ i) ^ 2) pub :=
    fun j' hj i sv => integrable_sq_finset_sum _ (fun k ω => pathCoeff p ⟨j' + 1, Nat.succ_lt_succ hj⟩ k * y ω k i sv)
      (fun k _ => (hy_meas k i sv).const_mul _)
      (fun k _ => by
        have heq : (fun ω => (pathCoeff p ⟨j' + 1, Nat.succ_lt_succ hj⟩ k * y ω k i sv) ^ 2) =
            fun ω => (pathCoeff p ⟨j' + 1, Nat.succ_lt_succ hj⟩ k) ^ 2 * (y ω k i sv) ^ 2 := funext fun _ => mul_pow _ _ _
        rw [heq]; exact (hy_sq_int k i sv).const_mul _)
  have hFT_meas : ∀ q i sv, AEStronglyMeasurable (fun ω =>
      driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) pub := fun q i sv =>
    aestronglyMeasurable_finset_sum _ (fun k ω => p k q * f ω k i sv) fun k _ => (hf_meas k i sv).const_mul _
  have hFT_sq_int : ∀ q i sv, Integrable (fun ω =>
      (driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2) pub := fun q i sv =>
    integrable_sq_finset_sum _ (fun k ω => p k q * f ω k i sv)
      (fun k _ => (hf_meas k i sv).const_mul _)
      (fun k _ => by
        have heq : (fun ω => (p k q * f ω k i sv) ^ 2) = fun ω => (p k q) ^ 2 * (f ω k i sv) ^ 2 :=
          funext fun _ => mul_pow _ _ _
        rw [heq]; exact (hf_sq_int k i sv).const_mul _)
  have hFT_nRow_int : ∀ q i sv, Integrable (fun ω =>
      driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i * nRow ω q i sv) pub := fun q i sv =>
    integrable_mul_of_L2 (hFT_meas q i sv) (hnRow_meas q i sv) (hFT_sq_int q i sv) (hnRow_sq_int q i sv)
  have hB_pair : ∀ (j' : ℕ), j' < T → ∀ r' ∈ ({j', j' + 1} : Finset ℕ), ∀ x : SignVec K → ℝ,
      AEStronglyMeasurable (fun ω => measPrefixAvg (specs ω) r' (fun tp =>
        replayRisk p_unif (measPrefixState (specs ω) r' tp) x)) pub := fun j' hj r' hr' x => by
    have hrle : r' ≤ T := by simp only [Finset.mem_insert, Finset.mem_singleton] at hr'; omega
    exact hB_meas r' hrle x
  have hsign_gain_int : ∀ (j' : ℕ) (hj : j' < T) (a : Fin K),
      Integrable (fun ω => measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a))) pub :=
    fun j' hj a => integrable_measPrefixAvg_replayGain_of_L2 pub specs j' (hB_pair j' hj) (fun _ => signCoord a)
      (fun _ => aestronglyMeasurable_const) (fun _ => integrable_const _)
  have hnRow_gain_int : ∀ (j' : ℕ) (hj : j' < T) (q : Fin (g + 1)) (i : Fin m),
      Integrable (fun ω => measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i))) pub :=
    fun j' hj q i => integrable_measPrefixAvg_replayGain_of_L2 pub specs j' (hB_pair j' hj) (fun ω => nRow ω q i)
      (hnRow_meas q i) (hnRow_sq_int q i)
  have hdVec_risk_int : ∀ (r' : ℕ), r' ≤ T → ∀ k i, Integrable (fun ω =>
      measPrefixAvg (specs ω) r' (fun tp =>
        replayRisk p_unif (measPrefixState (specs ω) r' tp) (fun sv => z ω k i sv + if 0 < k.val then β ω k i sv else 0))) pub :=
    fun r' hr' k i => integrable_measPrefixAvg_replayRisk_of_L2 pub specs r' (hB_meas r' hr')
      (fun ω sv => z ω k i sv + if 0 < k.val then β ω k i sv else 0) (hdVec_meas k i) (hdVec_sq_int k i)
  have hdVec_gain_int : ∀ (j' : ℕ) (hj : j' < T) (k : Fin (T + 1)) (i : Fin m),
      Integrable (fun ω => measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2)
          (fun sv => z ω k i sv + if 0 < k.val then β ω k i sv else 0))) pub :=
    fun j' hj k i => integrable_measPrefixAvg_replayGain_of_L2 pub specs j' (hB_pair j' hj)
      (fun ω sv => z ω k i sv + if 0 < k.val then β ω k i sv else 0) (hdVec_meas k i) (hdVec_sq_int k i)
  have hF'_risk_int : ∀ (r' : ℕ), r' ≤ T → ∀ q i, Integrable (fun ω =>
      measPrefixAvg (specs ω) r' (fun tp =>
        replayRisk p_unif (measPrefixState (specs ω) r' tp)
          (fun sv => ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ r'), p k q * f ω k i sv))) pub :=
    fun r' hr' q i => integrable_measPrefixAvg_replayRisk_of_L2 pub specs r' (hB_meas r' hr') _
      (hF'_meas r' q i) (hF'_sq_int r' q i)
  have hF'_gain_int : ∀ (j' : ℕ) (hj : j' < T) (q : Fin (g + 1)) (i : Fin m),
      Integrable (fun ω => measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2)
          (fun sv => ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j'), p k q * f ω k i sv))) pub :=
    fun j' hj q i => integrable_measPrefixAvg_replayGain_of_L2 pub specs j' (hB_pair j' hj) _
      (hF'_meas j' q i) (hF'_sq_int j' q i)
  have hcHat_gain_int : ∀ (j' : ℕ) (hj : j' < T) (i : Fin m),
      Integrable (fun ω => measPrefixAvg (specs ω) (j' + 1) (fun tp =>
        replayGain p_unif (measPrefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2)
          (fun sv => pathPred p (fun k i' => y ω k i' sv) ⟨j' + 1, Nat.succ_lt_succ hj⟩ i))) pub :=
    fun j' hj i => integrable_measPrefixAvg_replayGain_of_L2 pub specs j' (hB_pair j' hj) _
      (hcHat_meas j' hj i) (hcHat_sq_int j' hj i)
  have hT_sq_all_int : ∀ (j' : ℕ) (hj : j' < T),
      Integrable (fun ω => (specs ω j').stepAvg (fun t => ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
        (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re)) pub := fun j' hj => by
    have heq : (fun ω => (specs ω j').stepAvg (fun t => ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
          (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re)) =
        fun ω => ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) * (specs ω j').stepAvg (fun t =>
          (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re) := funext fun ω => by
      rw [MeasReplayStepSpec.stepAvg_finsetSum (specs ω j') Finset.univ _ (fun i _ =>
        integrable_finsetSum Finset.univ fun sv _ => (hT_sq_int ω j' hj i sv).const_mul _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MeasReplayStepSpec.stepAvg_finsetSum (specs ω j') Finset.univ _ (fun sv _ =>
        (hT_sq_int ω j' hj i sv).const_mul _)]
      exact Finset.sum_congr rfl fun sv _ => MeasReplayStepSpec.stepAvg_smul _ _ _
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun sv _ =>
      (hT_sq_pub_int j' hj i sv).const_mul _
  -- Step 2: Combine Step 1 + Option (i)/(ii) at each `j' < T`
  have hblock : ∀ (j' : ℕ) (hj : j' < T),
      Λ * R_gain j' ≤ C1 * γ ^ 2 * E ⟨j' + 1, Nat.succ_lt_succ hj⟩ +
        (1 / 6) * ∑ i : Fin m, measAvgGain pub specs j'
          (fun ω sv => pathPred p (fun k i' => y ω k i' sv) ⟨j' + 1, Nat.succ_lt_succ hj⟩ i) :=
    fun j' hj => mfb_step2_block_bound hg hgr hγ0 hγ1 hΛ hB pub stepOf coordOf coeff u ξ
      hξ_pos hξ_le_u hξ_mono hξ_step C_coeff C_T C_hol hCcoeff hcoeff_sq y E hE_nn specs T_op
      hcausal j' hj (hnRow_gain_int j' hj) (hsign_gain_int j' hj) (hcHat_gain_int j' hj)
      (hT_sq_all_int j' hj) (hdrift_sq j' hj) (hopt j' hj)
  -- Step 6: Combine Steps 2–5
  have hsum_dVec := mfb_step4_dVec_sum hg hgr hγ0 hγ1 hΛ hB pub u u_star C_su hu_pos hu_le hsu hCsu
    β z W E C_z C_β hE0 hW_nn hE_nn hCz hCβ hz_meas hβ_meas hz_sq_int hβ_sq_int hz_L2 hβ_L2
    specs hdVec_risk_int
  have hsum_F' := mfb_step5_F'_sum hg hgr hγ0 hγ1 pub f W E C_T hW_nn hE_nn hCT specs T_op
    hT_mean_int hT_sq_int hT_sq_pub_int hF'_risk_int hF'_gain_int hdrift_mean hdrift_sq
  have hsum_R_bound : ∑ j' ∈ Finset.range T, R_gain j' ≤ (2 * CR / Λ) * γ ^ 2 * D := by
    have hper : ∀ j' : Fin T,
        (Λ / 2) * R_gain j'.val ≤
          C1 * γ ^ 2 * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ +
          (s : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j'.val + 1),
            vecNormSq (p k) * ∑ i : Fin m, measAvgGain pub specs j'.val
              (fun ω sv => z ω k i sv + if 0 < k.val then β ω k i sv else 0) +
          (1 / 2) * ∑ q : Fin (g + 1), ∑ i : Fin m, measAvgGain pub specs j'.val (fun ω sv =>
            ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j'.val), p k q * f ω k i sv) := by
      intro j'
      have h1 := hblock j'.val j'.isLt
      have h2 := mfb_step3_cHat_decomp hg hgr hγ0 hγ1 pub stepOf coordOf coeff b f β z
        hf0_const hβ0_const specs hcausal j'.val j'.isLt
        (hcHat_gain_int j'.val j'.isLt) (hnRow_gain_int j'.val j'.isLt)
        (hdVec_gain_int j'.val j'.isLt) (hF'_gain_int j'.val j'.isLt)
      have hR_nn : 0 ≤ R_gain j'.val := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        measAvgGain_nonneg pub specs j'.val _
      dsimp only [y, n] at h1
      dsimp only [signNoise, rowNoise] at h2
      change Λ * R_gain j'.val ≤ _ at h1
      change _ ≤ 3 * R_gain j'.val + 3 * (2 * (s : ℝ)) * _ + 3 * _ at h2
      have hhalf : (Λ / 2) * R_gain j'.val ≤ (Λ - 1 / 2) * R_gain j'.val :=
        mul_le_mul_of_nonneg_right (by linarith) hR_nn
      linarith
    have hsum_all := Finset.sum_le_sum fun j' (_ : j' ∈ Finset.univ) => hper j'
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_all
    have hsum_F_pull : ∑ j' : Fin T, (1 / 2 : ℝ) * ∑ q : Fin (g + 1), ∑ i : Fin m, measAvgGain pub specs j'.val (fun ω sv =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j'.val), p k q * f ω k i sv) =
        (1 / 2 : ℝ) * ∑ j' ∈ Finset.range T, ∑ q : Fin (g + 1), ∑ i : Fin m, measAvgGain pub specs j' (fun ω sv =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j'), p k q * f ω k i sv) := by
      rw [← Finset.mul_sum,
        Fin.sum_univ_eq_sum_range (fun j' => ∑ q : Fin (g + 1), ∑ i : Fin m, measAvgGain pub specs j' (fun ω sv =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j'), p k q * f ω k i sv))]
    rw [hsum_F_pull, Fin.sum_univ_eq_sum_range R_gain,
      Fin.sum_univ_eq_sum_range (fun j' => (s : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
        vecNormSq (p k) * ∑ i : Fin m, measAvgGain pub specs j' (fun ω sv => z ω k i sv + if 0 < k.val then β ω k i sv else 0))] at hsum_all
    have hsum_E : ∑ j' : Fin T, C1 * γ ^ 2 * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ ≤ C1 * γ ^ 2 * D := by
      rw [← Finset.mul_sum]
      have hsum_pos : ∑ j' : Fin T, E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j :=
        Finset.sum_bij (fun j' _ => (⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ : Fin (T + 1)))
          (fun j' _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.succ_pos j'.val)
          (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j hj => ⟨⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega⟩, Finset.mem_univ _,
            Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
          (fun _ _ => rfl)
      rw [hsum_pos]
      have hC1_nn : 0 ≤ C1 := le_trans (by positivity) (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith [mul_nonneg hs_pos.le hW_nn]) (by positivity)
    have hcomb : (Λ / 2) * ∑ j' ∈ Finset.range T, R_gain j' ≤ CR * γ ^ 2 * D := by
      dsimp only [CR]; linarith [hsum_all, hsum_E, hsum_dVec, hsum_F']
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 / Λ)
    have hL : (2 / Λ) * ((Λ / 2) * ∑ j' ∈ Finset.range T, R_gain j') = ∑ j' ∈ Finset.range T, R_gain j' := by
      field_simp [hΛ_pos.ne']
    have hR : (2 / Λ) * (CR * γ ^ 2 * D) = (2 * CR / Λ) * γ ^ 2 * D := by ring
    linarith
  -- Step 8: Sum `mfb_step7_pair_qi` over `(q, i)` via discrete Cauchy–Schwarz
  let Bqi : Fin (g + 1) × Fin m → ℝ := fun qi =>
    ∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) *
      ((driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ qi.1 qi.2) ^ 2 +
        ∑ j' : Fin (rowLast r g γ qi.1).val, (p ⟨j'.val + 1, by omega⟩ qi.1) ^ 2 *
          (specs ω j'.val).stepAvg (fun t =>
            (((specs ω j'.val).stateAt t sv).m *
              ((T_op ω j'.val t qi.2).mat * (T_op ω j'.val t qi.2).mat)).trace.re)) ∂pub
  let Cqi : Fin (g + 1) × Fin m → ℝ := fun qi =>
    ∑ j' ∈ Finset.range (rowLast r g γ qi.1).val, measAvgGain pub specs j' (fun ω => nRow ω qi.1 qi.2)
  have hBqi_nn : ∀ qi, 0 ≤ Bqi qi := fun qi =>
    integral_nonneg fun ω => Finset.sum_nonneg fun sv _ => mul_nonneg (prob_nonneg p_unif sv)
      (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j' _ => mul_nonneg (sq_nonneg _)
        (MeasReplayStepSpec.stepAvg_nonneg (specs ω j'.val) fun t =>
          trace_mstate_mul_sq_nonneg' ((specs ω j'.val).stateAt t sv) (T_op ω j'.val t qi.2).mat (T_op ω j'.val t qi.2).H)))
  have hCqi_nn : ∀ qi, 0 ≤ Cqi qi := fun qi => Finset.sum_nonneg fun _ _ => measAvgGain_nonneg pub specs _ _
  have hAqi_int : ∀ (q : Fin (g + 1)) (i : Fin m), Integrable (fun ω =>
      ∑ sv : SignVec K, (p_unif sv : ℝ) *
        driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i * nRow ω q i sv) pub := fun q i =>
    integrable_finsetSum Finset.univ fun sv _ => by
      have heq : (fun ω => (p_unif sv : ℝ) * driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i * nRow ω q i sv) =
          fun ω => (p_unif sv : ℝ) * (driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i * nRow ω q i sv) :=
        funext fun _ => mul_assoc _ _ _
      rw [heq]; exact (hFT_nRow_int q i sv).const_mul _
  have hBqi_int : ∀ (q : Fin (g + 1)) (i : Fin m), Integrable (fun ω =>
      ∑ sv : SignVec K, (p_unif sv : ℝ) *
        ((driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 +
          ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
            (specs ω j'.val).stepAvg (fun t =>
              (((specs ω j'.val).stateAt t sv).m *
                ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re))) pub := fun q i =>
    integrable_finsetSum Finset.univ fun sv _ =>
      ((hFT_sq_int q i sv).add (integrable_finsetSum Finset.univ fun j' _ =>
        (hT_sq_pub_int j'.val (by have := j'.isLt; have := (rowLast r g γ q).isLt; omega) i sv).const_mul _)).const_mul _
  have hC_eq : C_corr = |∑ q : Fin (g + 1), ∑ i : Fin m,
      ∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) *
        driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i * nRow ω q i sv ∂pub| := by
    dsimp only [C_corr]; congr 1
    have hinner : ∀ ω sv q i, ∑ k : Fin (T + 1), p k q * n ω k i sv = nRow ω q i sv := fun ω sv q i => by
      dsimp only [nRow, rowNoise, signNoise]; symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
      simp only [rowSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk; rw [hk, zero_mul]
    simp_rw [hinner]
    have hpt : (fun ω => ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ q : Fin (g + 1), ∑ i : Fin m,
          driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i * nRow ω q i sv) =
        fun ω => ∑ q : Fin (g + 1), ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
          driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i * nRow ω q i sv := funext fun ω => by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_congr rfl fun sv _ => by ring
    rw [hpt, integral_finsetSum Finset.univ (fun q _ => integrable_finsetSum Finset.univ fun i _ => hAqi_int q i)]
    exact Finset.sum_congr rfl fun q _ => integral_finsetSum Finset.univ fun i _ => hAqi_int q i
  have hC_sq : C_corr ^ 2 ≤ (4 * Real.exp 8) * (∑ qi : Fin (g + 1) × Fin m, Bqi qi) *
      (∑ qi : Fin (g + 1) × Fin m, Cqi qi) := by
    have htri : C_corr ≤ ∑ qi : Fin (g + 1) × Fin m,
        |∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) *
          driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ qi.1 qi.2 * nRow ω qi.1 qi.2 sv ∂pub| := by
      rw [hC_eq, ← Fintype.sum_prod_type']; exact Finset.abs_sum_le_sum_abs _ _
    have hsum_le : C_corr ≤ Real.sqrt (4 * Real.exp 8) *
        ∑ qi : Fin (g + 1) × Fin m, Real.sqrt (Bqi qi) * Real.sqrt (Cqi qi) := by
      refine htri.trans ((Finset.sum_le_sum fun qi _ => ?_).trans (le_of_eq (Finset.mul_sum _ _ _).symm))
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (hBqi_nn qi), ← Real.sqrt_mul (by positivity)]
      have h := mfb_step7_pair_qi hg hgr hγ0 hγ1 pub stepOf coordOf coeff f hf0_const specs T_op
        hT_mean_int hT_sq_int hdrift_mean qi.1 qi.2 (hAqi_int qi.1 qi.2) (hBqi_int qi.1 qi.2)
        (fun j' hj' => hnRow_gain_int j' (lt_of_lt_of_le (Finset.mem_range.mp hj')
          (Nat.lt_succ_iff.mp (rowLast r g γ qi.1).isLt)) qi.1 qi.2)
      have heq : 4 * Real.exp 8 * (Bqi qi * Cqi qi) = 4 * Real.exp 8 * Bqi qi * Cqi qi := by ring
      rw [heq]; exact Real.sqrt_le_sqrt h
    have hsq1 : C_corr ^ 2 ≤ (Real.sqrt (4 * Real.exp 8) *
        ∑ qi : Fin (g + 1) × Fin m, Real.sqrt (Bqi qi) * Real.sqrt (Cqi qi)) ^ 2 := by
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))]
      exact hsum_le
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq1
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun qi : Fin (g + 1) × Fin m => Real.sqrt (Bqi qi))
      (fun qi : Fin (g + 1) × Fin m => Real.sqrt (Cqi qi))
    simp_rw [Real.sq_sqrt (hBqi_nn _), Real.sq_sqrt (hCqi_nn _)] at hcs
    calc C_corr ^ 2 ≤ (4 * Real.exp 8) * (∑ qi, Real.sqrt (Bqi qi) * Real.sqrt (Cqi qi)) ^ 2 := hsq1
      _ ≤ (4 * Real.exp 8) * ((∑ qi, Bqi qi) * (∑ qi, Cqi qi)) := mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (4 * Real.exp 8) * (∑ qi, Bqi qi) * (∑ qi, Cqi qi) := by ring
  have hsum_Cqi : ∑ qi : Fin (g + 1) × Fin m, Cqi qi = ∑ j' ∈ Finset.range T, R_gain j' := by
    rw [Fintype.sum_prod_type]; dsimp only [Cqi, R_gain]
    have h1 : ∀ q : Fin (g + 1),
        ∑ i : Fin m, ∑ j' ∈ Finset.range (rowLast r g γ q).val, measAvgGain pub specs j' (fun ω => nRow ω q i) =
        ∑ j' ∈ Finset.range T, if j' < (rowLast r g γ q).val then ∑ i : Fin m, measAvgGain pub specs j' (fun ω => nRow ω q i) else 0 := by
      intro q; rw [Finset.sum_comm, ← Finset.sum_filter]; congr 1; ext j'
      have hle : (rowLast r g γ q).val ≤ T := Nat.lt_succ_iff.mp (rowLast r g γ q).isLt
      simp only [Finset.mem_range, Finset.mem_filter]; omega
    simp_rw [h1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j' _ => (Finset.sum_filter _ _).symm
  have hsum_Bqi : ∑ qi : Fin (g + 1) × Fin m, Bqi qi ≤ A + (C_T / 1024) * γ ^ 2 * D := by
    rw [Fintype.sum_prod_type]; dsimp only [Bqi]
    have hsplit_qi : ∀ (q : Fin (g + 1)) (i : Fin m),
        (∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) *
          ((driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 +
            ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
              (specs ω j'.val).stepAvg (fun t =>
                (((specs ω j'.val).stateAt t sv).m *
                  ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re)) ∂pub) =
        (∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) *
          (driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 ∂pub) +
        (∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) *
          ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
            (specs ω j'.val).stepAvg (fun t =>
              (((specs ω j'.val).stateAt t sv).m *
                ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re) ∂pub) := fun q i => by
      have hi1 : Integrable (fun ω => ∑ sv : SignVec K, (p_unif sv : ℝ) *
          (driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2) pub :=
        integrable_finsetSum Finset.univ fun sv _ => (hFT_sq_int q i sv).const_mul _
      have hi2 : Integrable (fun ω => ∑ sv : SignVec K, (p_unif sv : ℝ) *
          ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
            (specs ω j'.val).stepAvg (fun t =>
              (((specs ω j'.val).stateAt t sv).m *
                ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re)) pub :=
        integrable_finsetSum Finset.univ fun sv _ => (integrable_finsetSum Finset.univ fun j' _ =>
          (hT_sq_pub_int j'.val (by have := j'.isLt; have := (rowLast r g γ q).isLt; omega) i sv).const_mul _).const_mul _
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp_rw [mul_add, Finset.sum_add_distrib]
    simp_rw [hsplit_qi, Finset.sum_add_distrib]
    have hA_part : ∑ q : Fin (g + 1), ∑ i : Fin m, ∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) *
          (driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 ∂pub = A := by
      dsimp only [A, frobSq]
      have hinner : ∀ q : Fin (g + 1),
          (∑ i : Fin m, ∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 ∂pub) =
          ∫ ω, ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 ∂pub := fun q =>
        (integral_finsetSum Finset.univ fun i _ =>
          integrable_finsetSum Finset.univ fun sv _ => (hFT_sq_int q i sv).const_mul _).symm
      simp_rw [hinner]
      rw [← integral_finsetSum Finset.univ (fun q _ => integrable_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun sv _ => (hFT_sq_int q i sv).const_mul _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      have h1 : ∀ q : Fin (g + 1),
          ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 =
          ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m,
            (driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 := fun q => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun sv _ => (Finset.mul_sum _ _ _).symm
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun sv _ => (Finset.mul_sum _ _ _).symm
    have hL_part : ∑ q : Fin (g + 1), ∑ i : Fin m, ∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) *
          ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
            (specs ω j'.val).stepAvg (fun t =>
              (((specs ω j'.val).stateAt t sv).m *
                ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re) ∂pub ≤
        (C_T / 1024) * γ ^ 2 * D := by
      have hq_rew : ∀ q : Fin (g + 1),
          ∑ i : Fin m, ∫ ω, ∑ sv : SignVec K, (p_unif sv : ℝ) *
            ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
              (specs ω j'.val).stepAvg (fun t =>
                (((specs ω j'.val).stateAt t sv).m *
                  ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re) ∂pub =
          ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
            ∫ ω, (specs ω j'.val).stepAvg (fun t =>
              ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
                (((specs ω j'.val).stateAt t sv).m *
                  ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re) ∂pub := by
        intro q
        have hlt_j' : ∀ j' : Fin (rowLast r g γ q).val, j'.val < T := fun j' =>
          lt_of_lt_of_le j'.isLt (Nat.lt_succ_iff.mp (rowLast r g γ q).isLt)
        rw [← integral_finsetSum Finset.univ (fun i _ =>
          integrable_finsetSum Finset.univ fun sv _ =>
            (integrable_finsetSum Finset.univ fun j' _ =>
              (hT_sq_pub_int j'.val (hlt_j' j') i sv).const_mul _).const_mul _)]
        have hpt : (fun ω => ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
              ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
                (specs ω j'.val).stepAvg (fun t =>
                  (((specs ω j'.val).stateAt t sv).m *
                    ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re)) =
            fun ω => ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
              (specs ω j'.val).stepAvg (fun t =>
                ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
                  (((specs ω j'.val).stateAt t sv).m *
                    ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re) := funext fun ω => by
          have h1 : ∀ i : Fin m,
              ∑ sv : SignVec K, (p_unif sv : ℝ) *
                ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
                  (specs ω j'.val).stepAvg (fun t =>
                    (((specs ω j'.val).stateAt t sv).m *
                      ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re) =
              ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
                (specs ω j'.val).stepAvg (fun t =>
                  ∑ sv : SignVec K, (p_unif sv : ℝ) *
                    (((specs ω j'.val).stateAt t sv).m *
                      ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re) := fun i => by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ => ?_
            rw [MeasReplayStepSpec.stepAvg_finsetSum (specs ω j'.val) Finset.univ
              (fun sv t => (p_unif sv : ℝ) * (((specs ω j'.val).stateAt t sv).m *
                ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re)
              (fun sv _ => (hT_sq_int ω j'.val (hlt_j' j') i sv).const_mul _), Finset.mul_sum]
            refine Finset.sum_congr rfl fun sv _ => by rw [MeasReplayStepSpec.stepAvg_smul]; ring
          simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ => ?_
          rw [← Finset.mul_sum]; congr 1
          exact (MeasReplayStepSpec.stepAvg_finsetSum (specs ω j'.val) Finset.univ
            (fun i t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
              (((specs ω j'.val).stateAt t sv).m *
                ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re)
            (fun i _ => integrable_finsetSum Finset.univ fun sv _ =>
              (hT_sq_int ω j'.val (hlt_j' j') i sv).const_mul _)).symm
        rw [hpt, integral_finsetSum Finset.univ (fun j' _ => (hT_sq_all_int j'.val (hlt_j' j')).const_mul _)]
        exact Finset.sum_congr rfl fun j' _ => integral_const_mul _ _
      simp_rw [hq_rew]
      have hterm_q : ∀ q : Fin (g + 1),
          ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
            ∫ ω, (specs ω j'.val).stepAvg (fun t =>
              ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
                (((specs ω j'.val).stateAt t sv).m *
                  ((T_op ω j'.val t i).mat * (T_op ω j'.val t i).mat)).trace.re) ∂pub ≤
          ∑ j' : Fin T, (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ q) ^ 2 *
            (C_T * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) := by
        intro q
        have h1 : _ ≤ ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
            (C_T * E ⟨j'.val + 1, by omega⟩) :=
          Finset.sum_le_sum fun j' _ => mul_le_mul_of_nonneg_left
            (hdrift_sq j'.val (by have := j'.isLt; have := (rowLast r g γ q).isLt; omega)) (sq_nonneg _)
        refine h1.trans ?_
        let gq : ℕ → ℝ := fun n => if h : n < T then
          (p ⟨n + 1, Nat.succ_lt_succ h⟩ q) ^ 2 * (C_T * E ⟨n + 1, Nat.succ_lt_succ h⟩) else 0
        have hL_eq : ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
            (C_T * E ⟨j'.val + 1, by omega⟩) = ∑ n ∈ Finset.range (rowLast r g γ q).val, gq n := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j' _ => ?_
          have hlt : j'.val < T := lt_of_lt_of_le j'.isLt (Nat.lt_succ_iff.mp (rowLast r g γ q).isLt)
          dsimp only [gq]; simp only [hlt, ↓reduceDIte]
        have hR_eq : ∑ n ∈ Finset.range T, gq n =
            ∑ j' : Fin T, (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ q) ^ 2 *
              (C_T * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun j' _ => by dsimp only [gq]; simp only [j'.isLt, ↓reduceDIte]
        rw [hL_eq, ← hR_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.lt_succ_iff.mp (rowLast r g γ q).isLt))
          fun n hn _ => by
            dsimp only [gq]; simp only [Finset.mem_range.mp hn, ↓reduceDIte]
            exact mul_nonneg (sq_nonneg _) (mul_nonneg hCT (hE_nn _))
      calc ∑ q : Fin (g + 1), _
          ≤ ∑ q : Fin (g + 1), ∑ j' : Fin T, (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ q) ^ 2 *
              (C_T * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) :=
            Finset.sum_le_sum fun q _ => hterm_q q
        _ = ∑ j' : Fin T, vecNormSq (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) *
              (C_T * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j' _ => (Finset.sum_mul _ _ _).symm
        _ ≤ ∑ j' : Fin T, (γ ^ 2 / 1024) * (C_T * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) :=
            Finset.sum_le_sum fun j' _ => mul_le_mul_of_nonneg_right (by
              have hnorm := (rotp_step_geom hg hgr hγ0 hγ1 ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (Nat.succ_pos j'.val)).2.2.2.1
              have hnn : 0 ≤ vecNormSq (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) := Finset.sum_nonneg fun _ _ => sq_nonneg _
              have h1 := sq_le_sq' (by linarith [Real.sqrt_nonneg (vecNormSq (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩))]) hnorm
              rw [Real.sq_sqrt hnn] at h1; linarith) (mul_nonneg hCT (hE_nn _))
        _ ≤ (C_T / 1024) * γ ^ 2 * D := by
            have hpull : ∑ j' : Fin T, (γ ^ 2 / 1024) * (C_T * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) =
                (C_T / 1024) * γ ^ 2 * ∑ j' : Fin T, E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            rw [hpull]
            have hsum_pos : ∑ j' : Fin T, E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ =
                ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j :=
              Finset.sum_bij (fun j' _ => (⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ : Fin (T + 1)))
                (fun j' _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.succ_pos j'.val)
                (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                (fun j hj => ⟨⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega⟩, Finset.mem_univ _,
                  Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
                (fun _ _ => rfl)
            rw [hsum_pos]
            exact mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith [mul_nonneg hs_pos.le hW_nn]) (by positivity)
    exact add_le_add (le_of_eq hA_part) hL_part
  -- Final square-root assembly
  have hA_nn : 0 ≤ A := integral_nonneg fun ω => Finset.sum_nonneg fun sv _ => mul_nonneg (prob_nonneg p_unif sv)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hD_nn : 0 ≤ D := add_nonneg (mul_nonneg hs_pos.le hW_nn) (Finset.sum_nonneg fun k _ => hE_nn k)
  have hCR_nn : 0 ≤ CR := by
    have : 0 ≤ C1 := le_trans (by positivity) (le_max_left _ _); dsimp only [CR]; positivity
  have hB_max : A + (C_T / 1024) * γ ^ 2 * D ≤ max 1 (C_T / 1024) * (A + γ ^ 2 * D) := by
    calc A + (C_T / 1024) * γ ^ 2 * D
        ≤ max 1 (C_T / 1024) * A + max 1 (C_T / 1024) * (γ ^ 2 * D) := by
          refine add_le_add (le_mul_of_one_le_left hA_nn (le_max_left _ _)) ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (sq_nonneg γ) hD_nn)
      _ = max 1 (C_T / 1024) * (A + γ ^ 2 * D) := by ring
  have hC_sq_final : C_corr ^ 2 ≤
      (feedbackNoiseConst C_coeff C_z C_β C_su C_T C_hol * γ * Real.sqrt ((A + γ ^ 2 * D) * D / Λ)) ^ 2 := by
    have hM_nn : 0 ≤ max 1 (C_T / 1024) := le_trans zero_le_one (le_max_left _ _)
    have hconst_nn : 0 ≤ 8 * Real.exp 8 * max 1 (C_T / 1024) * CR :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 8).le) hM_nn) hCR_nn
    have hrad_nn : 0 ≤ (A + γ ^ 2 * D) * D / Λ :=
      div_nonneg (mul_nonneg (add_nonneg hA_nn (mul_nonneg (sq_nonneg γ) hD_nn)) hD_nn) hΛ_pos.le
    unfold feedbackNoiseConst; dsimp only
    rw [mul_pow, mul_pow, Real.sq_sqrt hconst_nn, Real.sq_sqrt hrad_nn]
    rw [hsum_Cqi] at hC_sq
    have hsum_R_nn : 0 ≤ ∑ j' ∈ Finset.range T, R_gain j' :=
      Finset.sum_nonneg fun j' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => measAvgGain_nonneg pub specs j' _
    have h_alg : ∀ a d cr m_ct : ℝ,
        (4 * Real.exp 8) * (m_ct * (a + γ ^ 2 * d)) * ((2 * cr / Λ) * γ ^ 2 * d) =
          8 * Real.exp 8 * m_ct * cr * γ ^ 2 * ((a + γ ^ 2 * d) * d / Λ) := fun a d cr m_ct => by
      field_simp [hΛ_pos.ne']; ring
    calc C_corr ^ 2
        ≤ (4 * Real.exp 8) * (∑ qi, Bqi qi) * (∑ j' ∈ Finset.range T, R_gain j') := hC_sq
      _ ≤ (4 * Real.exp 8) * (max 1 (C_T / 1024) * (A + γ ^ 2 * D)) * ((2 * CR / Λ) * γ ^ 2 * D) :=
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hsum_Bqi.trans hB_max) (mul_nonneg (by norm_num) (Real.exp_pos 8).le))
            hsum_R_nn).trans
            (mul_le_mul_of_nonneg_left hsum_R_bound
              (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 8).le)
                (mul_nonneg hM_nn (add_nonneg hA_nn (mul_nonneg (sq_nonneg γ) hD_nn)))))
      _ = 8 * Real.exp 8 * max 1 (C_T / 1024) * CR * γ ^ 2 * ((A + γ ^ 2 * D) * D / Λ) :=
          h_alg A D CR (max 1 (C_T / 1024))
  have h1 := Real.sqrt_le_sqrt hC_sq_final
  have hR_nn : 0 ≤ feedbackNoiseConst C_coeff C_z C_β C_su C_T C_hol * γ * Real.sqrt ((A + γ ^ 2 * D) * D / Λ) :=
    mul_nonneg (mul_nonneg (by unfold feedbackNoiseConst; exact Real.sqrt_nonneg _) hγ0.le) (Real.sqrt_nonneg _)
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq hR_nn] at h1

/-- **Measurable martingale remainder bound (`sec_information.tex:63–71`)**:
    On an arbitrary measurable probability space `(Ω, [MeasurableSpace Ω], μ, [IsProbabilityMeasure μ])`,
    when `z_k` are `L²(μ)` martingale differences (pairwise orthogonal across `k ≠ k'`) obeying
    `B_k * ∫ ‖z_k‖² ∂μ ≤ C_z E_k`, the inner product with `F_T` satisfies
    `|∫ ⟨F_T, ∑_k p_k ⊗ z_k⟩ ∂μ| ≤ √(C_z / 1024) * γ * √(A D / B)`. -/
theorem feedback_martingale_remainder_measurable
    {r g m : ℕ} {γ : ℝ} {B : ℕ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hB_pos : 0 < B)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f z : Ω → Fin (g * rotStep r γ + 1) → Fin m → ℝ)
    (W : ℝ) (E : Fin (g * rotStep r γ + 1) → ℝ) (C_z : ℝ)
    (hE0 : E 0 = W) (hW_nn : 0 ≤ W) (hE_nn : ∀ k, 0 ≤ E k) (hCz : 0 ≤ C_z)
    (hf_meas : ∀ k i, AEStronglyMeasurable (fun ω => f ω k i) μ)
    (hz_meas : ∀ k i, AEStronglyMeasurable (fun ω => z ω k i) μ)
    (hf_sq_int : ∀ k i, Integrable (fun ω => (f ω k i) ^ 2) μ)
    (hz_sq_int : ∀ k i, Integrable (fun ω => (z ω k i) ^ 2) μ)
    (hz_orth : ∀ k₁ k₂ : Fin (g * rotStep r γ + 1), k₁ ≠ k₂ → ∀ i : Fin m,
      ∫ ω, z ω k₁ i * z ω k₂ i ∂μ = 0)
    (hz_L2 : ∀ k : Fin (g * rotStep r γ + 1),
      ((if k.val = 0 then rotStep r γ * B else B : ℕ) : ℝ) *
        (∫ ω, ∑ i : Fin m, (z ω k i) ^ 2 ∂μ) ≤ C_z * E k) :
    let s := rotStep r γ
    let T := g * s
    let p := rotp r g γ
    let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
    let A : ℝ := ∫ ω, frobSq (driftMatrix p (f ω) ⟨T, Nat.lt_succ_self T⟩) ∂μ
    |∫ ω, ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (f ω) ⟨T, Nat.lt_succ_self T⟩ q i * ∑ k : Fin (T + 1), p k q * z ω k i ∂μ| ≤
      Real.sqrt (C_z / 1024) * γ * Real.sqrt (A * D / (B : ℝ)) := by
  intro s T p D A
  have hr1 : 1 ≤ r := le_trans hg hgr
  obtain ⟨hs_pos_nat, hs_ge, _⟩ := rotStep_bounds hr1 hγ0 hγ1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos_nat
  have hB_r : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  have hFT_meas : ∀ q i, AEStronglyMeasurable (fun ω => driftMatrix p (f ω) ⟨T, Nat.lt_succ_self T⟩ q i) μ :=
    fun q i => aestronglyMeasurable_finset_sum _ (fun k ω => p k q * f ω k i) fun k _ => (hf_meas k i).const_mul _
  have hFT_sq_int : ∀ q i, Integrable (fun ω => (driftMatrix p (f ω) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2) μ :=
    fun q i => integrable_sq_finset_sum _ (fun k ω => p k q * f ω k i)
      (fun k _ => (hf_meas k i).const_mul _)
      (fun k _ => by
        have heq : (fun ω => (p k q * f ω k i) ^ 2) = fun ω => (p k q) ^ 2 * (f ω k i) ^ 2 :=
          funext fun _ => mul_pow _ _ _
        rw [heq]; exact (hf_sq_int k i).const_mul _)
  have hZ_meas : ∀ q i, AEStronglyMeasurable (fun ω => ∑ k : Fin (T + 1), p k q * z ω k i) μ :=
    fun q i => aestronglyMeasurable_finset_sum _ (fun k ω => p k q * z ω k i) fun k _ => (hz_meas k i).const_mul _
  have hZ_sq_int : ∀ q i, Integrable (fun ω => (∑ k : Fin (T + 1), p k q * z ω k i) ^ 2) μ :=
    fun q i => integrable_sq_finset_sum _ (fun k ω => p k q * z ω k i)
      (fun k _ => (hz_meas k i).const_mul _)
      (fun k _ => by
        have heq : (fun ω => (p k q * z ω k i) ^ 2) = fun ω => (p k q) ^ 2 * (z ω k i) ^ 2 :=
          funext fun _ => mul_pow _ _ _
        rw [heq]; exact (hz_sq_int k i).const_mul _)
  have hzz_int : ∀ k₁ k₂ i, Integrable (fun ω => z ω k₁ i * z ω k₂ i) μ := fun k₁ k₂ i =>
    integrable_mul_of_L2 (hz_meas k₁ i) (hz_meas k₂ i) (hz_sq_int k₁ i) (hz_sq_int k₂ i)
  have hA_int : Integrable (fun ω => frobSq (driftMatrix p (f ω) ⟨T, Nat.lt_succ_self T⟩)) μ :=
    integrable_finsetSum Finset.univ fun q _ => integrable_finsetSum Finset.univ fun i _ => hFT_sq_int q i
  have hBz_int : Integrable (fun ω => ∑ q : Fin (g + 1), ∑ i : Fin m,
      (∑ k : Fin (T + 1), p k q * z ω k i) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun q _ => integrable_finsetSum Finset.univ fun i _ => hZ_sq_int q i
  have hlhs_int : Integrable (fun ω => ∑ q : Fin (g + 1), ∑ i : Fin m,
      driftMatrix p (f ω) ⟨T, Nat.lt_succ_self T⟩ q i * ∑ k : Fin (T + 1), p k q * z ω k i) μ :=
    integrable_finsetSum Finset.univ fun q _ => integrable_finsetSum Finset.univ fun i _ =>
      integrable_mul_of_L2 (hFT_meas q i) (hZ_meas q i) (hFT_sq_int q i) (hZ_sq_int q i)
  let lhs := ∫ ω, ∑ q : Fin (g + 1), ∑ i : Fin m,
    driftMatrix p (f ω) ⟨T, Nat.lt_succ_self T⟩ q i * ∑ k : Fin (T + 1), p k q * z ω k i ∂μ
  let Bz := ∫ ω, ∑ q : Fin (g + 1), ∑ i : Fin m, (∑ k : Fin (T + 1), p k q * z ω k i) ^ 2 ∂μ
  have hcs : lhs ^ 2 ≤ A * Bz := by
    have hpt : ∀ ω : Ω,
        (∑ q : Fin (g + 1), ∑ i : Fin m,
          driftMatrix p (f ω) ⟨T, Nat.lt_succ_self T⟩ q i * ∑ k : Fin (T + 1), p k q * z ω k i) ^ 2 ≤
        1 * frobSq (driftMatrix p (f ω) ⟨T, Nat.lt_succ_self T⟩) *
          (∑ q : Fin (g + 1), ∑ i : Fin m, (∑ k : Fin (T + 1), p k q * z ω k i) ^ 2) := by
      intro ω; rw [one_mul]; unfold frobSq
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun qi : Fin (g + 1) × Fin m => driftMatrix p (f ω) ⟨T, Nat.lt_succ_self T⟩ qi.1 qi.2)
        (fun qi : Fin (g + 1) × Fin m => ∑ k : Fin (T + 1), p k qi.1 * z ω k qi.2)
    have h1 := integral_sq_le_mul_of_pointwise_sq μ (zero_le_one : (0 : ℝ) ≤ 1) hlhs_int hA_int hBz_int
      (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hpt
    simpa only [one_mul] using h1
  have hBz_orth : Bz = ∑ k : Fin (T + 1), vecNormSq (p k) * ∫ ω, ∑ i : Fin m, (z ω k i) ^ 2 ∂μ := by
    dsimp only [Bz]
    have hexp : (fun ω => ∑ q : Fin (g + 1), ∑ i : Fin m, (∑ k : Fin (T + 1), p k q * z ω k i) ^ 2) =
        fun ω => ∑ q : Fin (g + 1), ∑ i : Fin m,
          ∑ k₁ : Fin (T + 1), ∑ k₂ : Fin (T + 1), p k₁ q * p k₂ q * (z ω k₁ i * z ω k₂ i) := funext fun ω => by
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => ?_
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k₂ _ => by ring
    rw [hexp,
      integral_finsetSum Finset.univ (fun q _ => integrable_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun k₁ _ => integrable_finsetSum Finset.univ fun k₂ _ =>
          (hzz_int k₁ k₂ i).const_mul _)]
    have hswap : ∀ q : Fin (g + 1),
        (∫ ω, ∑ i : Fin m, ∑ k₁ : Fin (T + 1), ∑ k₂ : Fin (T + 1), p k₁ q * p k₂ q * (z ω k₁ i * z ω k₂ i) ∂μ) =
        ∑ i : Fin m, ∑ k₁ : Fin (T + 1), ∑ k₂ : Fin (T + 1),
          p k₁ q * p k₂ q * ∫ ω, z ω k₁ i * z ω k₂ i ∂μ := fun q => by
      rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ fun k₁ _ =>
        integrable_finsetSum Finset.univ fun k₂ _ => (hzz_int k₁ k₂ i).const_mul _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum Finset.univ (fun k₁ _ => integrable_finsetSum Finset.univ fun k₂ _ =>
        (hzz_int k₁ k₂ i).const_mul _)]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [integral_finsetSum Finset.univ (fun k₂ _ => (hzz_int k₁ k₂ i).const_mul _)]
      exact Finset.sum_congr rfl fun k₂ _ => integral_const_mul _ _
    have hq_all : ∑ q : Fin (g + 1),
        (∫ ω, ∑ i : Fin m, ∑ k₁ : Fin (T + 1), ∑ k₂ : Fin (T + 1), p k₁ q * p k₂ q * (z ω k₁ i * z ω k₂ i) ∂μ) =
        ∑ q : Fin (g + 1), ∑ i : Fin m, ∑ k₁ : Fin (T + 1), ∑ k₂ : Fin (T + 1),
          p k₁ q * p k₂ q * ∫ ω, z ω k₁ i * z ω k₂ i ∂μ :=
      Finset.sum_congr rfl fun q _ => hswap q
    rw [hq_all]
    have hdiag : ∀ q i k₁,
        ∑ k₂ : Fin (T + 1), p k₁ q * p k₂ q * ∫ ω, z ω k₁ i * z ω k₂ i ∂μ =
          (p k₁ q) ^ 2 * ∫ ω, (z ω k₁ i) ^ 2 ∂μ := fun q i k₁ => by
      rw [Finset.sum_eq_single k₁]
      · congr 1
        · ring
        · exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (sq _).symm)
      · intro k₂ _ hne; rw [hz_orth k₁ k₂ hne.symm i, mul_zero]
      · simp
    simp_rw [hdiag]; rw [Finset.sum_comm]
    have h1 : ∀ i : Fin m, ∑ q : Fin (g + 1), ∑ k₁ : Fin (T + 1), (p k₁ q) ^ 2 * ∫ ω, (z ω k₁ i) ^ 2 ∂μ =
        ∑ k₁ : Fin (T + 1), vecNormSq (p k₁) * ∫ ω, (z ω k₁ i) ^ 2 ∂μ := fun i => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k₁ _ => (Finset.sum_mul _ _ _).symm
    simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [← Finset.mul_sum]; congr 1
    exact (integral_finsetSum Finset.univ fun i _ => hz_sq_int k₁ i).symm
  have hBz_le : Bz ≤ (C_z / 1024) * γ ^ 2 * D / (B : ℝ) := by
    rw [hBz_orth]
    have hsplit : (Finset.univ : Finset (Fin (T + 1))) =
        insert 0 (Finset.univ.filter fun k : Fin (T + 1) => 0 < k.val) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
        Fin.ext_iff, Fin.val_zero]; exact Nat.eq_zero_or_pos k.val
    have hnot0 : (0 : Fin (T + 1)) ∉ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val) := by simp
    rw [hsplit, Finset.sum_insert hnot0]
    have h0 : vecNormSq (p 0) * (∫ ω, ∑ i : Fin m, (z ω 0 i) ^ 2 ∂μ) ≤
        (C_z / 1024) * γ ^ 2 * ((s : ℝ) * W) / (B : ℝ) := by
      rw [rotp_zero_normSq]; have hz0 := hz_L2 0; simp only [Fin.val_zero, ↓reduceIte, hE0] at hz0
      have hdiv0 : (∫ ω, ∑ i : Fin m, (z ω 0 i) ^ 2 ∂μ) ≤ C_z * W / ((s : ℝ) * (B : ℝ)) := by
        rw [le_div_iff₀ (mul_pos hs_pos hB_r)]
        have hcast : ((s * B : ℕ) : ℝ) = (s : ℝ) * (B : ℝ) := by push_cast; rfl
        change ((s * B : ℕ) : ℝ) * _ ≤ _ at hz0
        rw [hcast] at hz0
        linarith
      have hs2 : 65536 * (r : ℝ) ^ 2 ≤ γ ^ 2 * (s : ℝ) ^ 2 := by
        have h1 : 256 * (r : ℝ) ≤ γ * (s : ℝ) := by
          have := mul_le_mul_of_nonneg_left hs_ge hγ0.le
          have hmul : γ * (256 * ((r : ℝ) / γ)) = 256 * (r : ℝ) := by field_simp [hγ0.ne']
          linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      calc 16 * (r : ℝ) ^ 2 * _ ≤ 16 * (r : ℝ) ^ 2 * (C_z * W / ((s : ℝ) * (B : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv0 (by positivity)
        _ ≤ 16 * (γ ^ 2 * (s : ℝ) ^ 2 / 65536) * (C_z * W / ((s : ℝ) * (B : ℝ))) := by gcongr; linarith
        _ = (C_z / 4096) * γ ^ 2 * ((s : ℝ) * W) / (B : ℝ) := by field_simp [hs_pos.ne', hB_r.ne']; ring
        _ ≤ (C_z / 1024) * γ ^ 2 * ((s : ℝ) * W) / (B : ℝ) := by
            have : C_z / 4096 ≤ C_z / 1024 := by linarith
            gcongr
    have hpos : ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val),
          vecNormSq (p k) * (∫ ω, ∑ i : Fin m, (z ω k i) ^ 2 ∂μ) ≤
        (C_z / 1024) * γ ^ 2 * (∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val), E k) / (B : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkpos : 0 < k.val := (Finset.mem_filter.mp hk).2
      have hnorm := (rotp_step_geom hg hgr hγ0 hγ1 k hkpos).2.2.2.1
      have hpk_sq : vecNormSq (p k) ≤ γ ^ 2 / 1024 := by
        have hnn : 0 ≤ vecNormSq (p k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h1 := sq_le_sq' (by linarith [Real.sqrt_nonneg (vecNormSq (p k))]) hnorm
        rw [Real.sq_sqrt hnn] at h1; linarith
      have hzk := hz_L2 k; simp only [hkpos.ne', ↓reduceIte] at hzk
      have hdivk : (∫ ω, ∑ i : Fin m, (z ω k i) ^ 2 ∂μ) ≤ C_z * E k / (B : ℝ) :=
        (le_div_iff₀ hB_r).mpr (by linarith)
      have hnn_E : 0 ≤ ∫ ω, ∑ i : Fin m, (z ω k i) ^ 2 ∂μ :=
        integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc vecNormSq (p k) * _ ≤ (γ ^ 2 / 1024) * (C_z * E k / (B : ℝ)) :=
            (mul_le_mul_of_nonneg_right hpk_sq hnn_E).trans (mul_le_mul_of_nonneg_left hdivk (by positivity))
        _ = (C_z / 1024) * γ ^ 2 * E k / (B : ℝ) := by ring
    dsimp only [D]
    have hadd : (C_z / 1024) * γ ^ 2 * ((s : ℝ) * W) / (B : ℝ) +
        (C_z / 1024) * γ ^ 2 * (∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val), E k) / (B : ℝ) =
        (C_z / 1024) * γ ^ 2 * ((s : ℝ) * W + ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val), E k) / (B : ℝ) := by ring
    linarith
  have hA_nn : 0 ≤ A := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD_nn : 0 ≤ D := add_nonneg (mul_nonneg hs_pos.le hW_nn) (Finset.sum_nonneg fun k _ => hE_nn k)
  have hsq : lhs ^ 2 ≤ (Real.sqrt (C_z / 1024) * γ * Real.sqrt (A * D / (B : ℝ))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    calc lhs ^ 2 ≤ A * ((C_z / 1024) * γ ^ 2 * D / (B : ℝ)) := hcs.trans (mul_le_mul_of_nonneg_left hBz_le hA_nn)
      _ = C_z / 1024 * γ ^ 2 * (A * D / (B : ℝ)) := by ring
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h1

end MeasFeedbackNoise

end WUP.FeedbackInfo
