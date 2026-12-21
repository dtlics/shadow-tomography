import WUP.FeedbackInfo.ScopeClosuresCore
import WUP.FeedbackInfo.ScopeClosuresNoise
import WUP.FeedbackInfo.RatesGeneralAveraged

/-!
# Wave 1 Structural Scope Closures: `REUSE`, `STOP`, `PUBLIC` (`WUP.FeedbackInfo.ScopeClosures`)

Transitively re-exports:
- `WUP.FeedbackInfo.ScopeClosuresCore`:
  - `REUSE` (Proposition C.1): `prop_reuse_pauli`, `check_reuse_pauli_exported`.
  - `STOP` (Lemmas A.5 & A.2): `dysonPropagator`, `lem_occupation_time_dependent`,
    `lem_occupation_dyson`, `check_stop_time_varying_coupling`,
    `nonincreasing_stop_work_measurable`, `lem_conservation_any_nonincreasing_density`,
    `check_stop_step_density_half`.
  - `PUBLIC` Part A (Lemma D.2): `lem_gain_information_rademacher_measurable`,
    `lem_gain_holevo_bound_measurable`, `lem_gain_entropy_prediction_measurable`,
    `lem_gain_target_update_measurable`, `lem_gain_target_update_public_measurable`,
    `lem_gain_measurable`, `thresholdTestZX`, `check_public_threshold_test_continuous_stop`.
- `WUP.FeedbackInfo.ScopeClosuresNoise`:
  - `PUBLIC` Part B (Lemma D.1 & martingale remainder): `probDistMeasure`,
    `MeasReplayStepSpec`, `MeasStopPrefix`, `measPrefixMeasure`, `measPrefixAvg`,
    `measStepAvg_field_young_bound`, `measStepAvg_holevo_gain_bound`,
    `measStepAvg_target_update_sq`, `measRowReplayOp_mean_and_second_moment`,
    `lem_feedback_noise_measurable`, `feedback_martingale_remainder_measurable`.

And closes `PUBLIC` Part C (Proposition C.2, `sec_estimator.tex:185–242`):
1. `MeasAdaptiveSignCoupling`: arbitrary measurable public-randomness probability space
   `(Ω_pub, [MeasurableSpace Ω_pub], pub, [IsProbabilityMeasure pub])` with measurable
   `uBit ∈ [0, 2]`, measurable discrete history `decodeHist`, measurable `decodeD' ∈ [-1, 1]`,
   and exact Bochner-integral law & orthogonality (`AdaptiveSignCoupling.toMeas` embeds any
   finite coupling).
2. `MeasStepReplayOption`: arbitrary measurable stop probability space `(Stop, instMeas, q, hq)`
   with measurable state family `τ` and **stop-dependent** measurable integrable Hermitian tests
   `T_op : Stop → Fin m → HermitianMat d_rep ℂ` (no continuity hypothesis on `τ` or `T_op`;
   `StepReplayOption.toMeas` embeds any finite option).
3. `FeedbackProtocol.measCoupledYPast` and `prop_feedback_rates_general_measurable`: derives
   all three Proposition C.2 guarantees (`mBar` drift, `hBar` drift, and uniform conditional
   sub-Gaussian tail) assuming ONLY the actual coupled-history `asc.pub`-averaged measurable
   Holevo bound.
4. `prop_feedback_rates_general_measurable_of_finite`: finite-space corollary via `.toMeas`.
5. Concrete non-finite / discontinuous checks:
   - `check_public_measurable_option_threshold_test` (continuous `Stop = ℝ` + discontinuous
     `thresholdTestZX`),
   - `check_public_continuous_pub_martingale_remainder` (uncountable `Ω = ℝ`),
   - `check_public_continuous_pub_and_stop_lem_feedback_noise` (uncountable `Ω = ℝ`,
     uncountable `Stop = ℝ`, AND discontinuous `thresholdTestZX` simultaneously).
-/

noncomputable section

namespace WUP.FeedbackInfo

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

/-! ## Section 1: General Measurable Adaptive Sign Coupling (`MeasAdaptiveSignCoupling`) -/

section MeasAdaptiveSignCoupling

/-- General measurable coupled representation of a length-`K` adaptive sign-and-cell process
    on an arbitrary measurable probability space `(Ω_pub, instMeas, pub, hpub)` crossed with
    `uniformSigns K` (dropping `[Fintype Ω_pub]`). -/
structure MeasAdaptiveSignCoupling (K : ℕ) (M_cell : ℕ → ℕ)
    (hM : ∀ a, 0 < M_cell a)
    (μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ)
    (hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1) where
  Ω_pub : Type
  instMeas : MeasurableSpace Ω_pub
  pub : @Measure Ω_pub instMeas
  hpub : @IsProbabilityMeasure Ω_pub instMeas pub
  uBit : Ω_pub → Fin K → ℝ
  huBit_meas : ∀ a, @Measurable Ω_pub ℝ instMeas _ (fun ω => uBit ω a)
  huBit_bounds : ∀ ω a, 0 ≤ uBit ω a ∧ uBit ω a ≤ 2
  decodeHist : ∀ n, n ≤ K → Ω_pub → SignVec K → DepPrefix (BitCellOut M_cell) n
  hdecode_meas : ∀ (n : ℕ) (hn : n ≤ K) (sv : SignVec K) (h : DepPrefix (BitCellOut M_cell) n),
    @MeasurableSet Ω_pub instMeas {ω | decodeHist n hn ω sv = h}
  decodeD' : Fin K → Ω_pub → SignVec K → ℝ
  hdecodeD'_meas : ∀ a sv, @Measurable Ω_pub ℝ instMeas _ (fun ω => decodeD' a ω sv)
  hdecode_succ : ∀ (n : ℕ) (hn : n < K) (ω : Ω_pub) (sv : SignVec K),
    (decodeHist (n + 1) hn ω sv).1 = decodeHist n (Nat.le_of_lt hn) ω sv
  hdecode_causal : ∀ (n : ℕ) (hn : n ≤ K) (ω : Ω_pub) (a : Fin K), n ≤ a.val → ∀ (sv : SignVec K),
    decodeHist n hn ω (flipSign a sv) = decodeHist n hn ω sv
  hdecode_Z : ∀ (a : Fin K) (ω : Ω_pub) (sv : SignVec K),
    let h_pre := decodeHist a.val (Nat.le_of_lt a.isLt) ω sv
    let y_a := signVal (decodeHist (a.val + 1) a.isLt ω sv).2.1
    couplingZ (μ_fun a.val h_pre) y_a (decodeD' a ω sv) = signCoord a sv * uBit ω a
  hdecode_D'_bounds : ∀ (a : Fin K) (ω : Ω_pub) (sv : SignVec K),
    -1 ≤ decodeD' a ω sv ∧ decodeD' a ω sv ≤ 1
  hdecode_round_err : ∀ (a : Fin K) (ω : Ω_pub) (sv : SignVec K),
    |cellMidpoint (M_cell a.val) (decodeHist (a.val + 1) a.isLt ω sv).2.2 - decodeD' a ω sv| ≤
      1 / (M_cell a.val : ℝ)
  hdecode_law : ∀ (n : ℕ) (hn : n ≤ K) (F : DepPrefix (BitCellOut M_cell) n → ℝ),
    letI := instMeas
    ∫ ω, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * F (decodeHist n hn ω sv) ∂pub =
      probExpect (depPathLaw (fun a h => bitCellKernel (M_cell a) (hM a) (μ_fun a h) (hμ a h).1 (hμ a h).2) n) F
  hD'_orth_past : ∀ (a : Fin K) (G : Ω_pub → SignVec K → ℝ),
    (letI := instMeas; ∀ sv, Integrable (fun ω => G ω sv) pub) →
    (∀ ω sv ω' sv',
      (∀ b : Fin K, b.val < a.val → uBit ω b = uBit ω' b ∧ sv b = sv' b ∧ decodeD' b ω sv = decodeD' b ω' sv') →
      decodeHist a.val (Nat.le_of_lt a.isLt) ω sv = decodeHist a.val (Nat.le_of_lt a.isLt) ω' sv' →
      (decodeHist (a.val + 1) a.isLt ω sv).2.1 = (decodeHist (a.val + 1) a.isLt ω' sv').2.1 →
      G ω sv = G ω' sv') →
    letI := instMeas
    ∫ ω, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * (G ω sv * decodeD' a ω sv) ∂pub = 0
  hround_orth_past : ∀ (a : Fin K) (G : Ω_pub → SignVec K → ℝ),
    (letI := instMeas; ∀ sv, Integrable (fun ω => G ω sv) pub) →
    (∀ ω sv ω' sv',
      (∀ b : Fin K, b.val < a.val → uBit ω b = uBit ω' b ∧ sv b = sv' b) →
      decodeHist (a.val + 1) a.isLt ω sv = decodeHist (a.val + 1) a.isLt ω' sv' →
      G ω sv = G ω' sv') →
    letI := instMeas
    ∫ ω, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
      (G ω sv * (cellMidpoint (M_cell a.val) (decodeHist (a.val + 1) a.isLt ω sv).2.2 - decodeD' a ω sv)) ∂pub = 0
  hstep_cond_expect : ∀ (n : ℕ) (hn : n < K) (G : Ω_pub → SignVec K → ℝ)
      (F : DepPrefix (BitCellOut M_cell) (n + 1) → ℝ),
    (letI := instMeas; ∀ sv, Integrable (fun ω => G ω sv) pub) →
    (∀ ω sv ω' sv',
      (∀ b : Fin K, b.val < n → uBit ω b = uBit ω' b ∧ sv b = sv' b) →
      decodeHist n (Nat.le_of_lt hn) ω sv = decodeHist n (Nat.le_of_lt hn) ω' sv' →
      G ω sv = G ω' sv') →
    letI := instMeas
    ∫ ω, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * (G ω sv * F (decodeHist (n + 1) hn ω sv)) ∂pub =
    ∫ ω, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
      (G ω sv * probExpect (bitCellKernel (M_cell n) (hM n) (μ_fun n (decodeHist n (Nat.le_of_lt hn) ω sv))
        (hμ n _).1 (hμ n _).2) (fun yc => F (decodeHist n (Nat.le_of_lt hn) ω sv, yc))) ∂pub

namespace MeasAdaptiveSignCoupling

lemma decodeHist_take {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ) :
    ∀ {n : ℕ} (hn : n ≤ K) (j : ℕ) (hjn : j ≤ n) (ω : asc.Ω_pub) (sv : SignVec K),
      depTake j hjn (asc.decodeHist n hn ω sv) = asc.decodeHist j (le_trans hjn hn) ω sv
  | 0, hn, j, hjn, ω, sv => by
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjn
      subst hj0; rfl
  | n + 1, hn, j, hjn, ω, sv => by
      by_cases h : j = n + 1
      · subst h; exact depTake_self (n + 1) (asc.decodeHist (n + 1) hn ω sv)
      · have hle : j ≤ n := by omega
        rcases h_eq : asc.decodeHist (n + 1) hn ω sv with ⟨h_pre, x⟩
        have h1 : h_pre = asc.decodeHist n (Nat.le_of_lt hn) ω sv := by
          have := asc.hdecode_succ n hn ω sv; rw [h_eq] at this; exact this
        rw [depTake_succ_ne j hjn h h_pre x, h1]
        exact asc.decodeHist_take (Nat.le_of_lt hn) j hle ω sv

/-- Any real-valued function factoring through the full discrete sign-history map
    `ω ↦ (fun sv => asc.decodeHist K le_rfl ω sv)` is measurable on `(asc.Ω_pub, asc.instMeas)`. -/
lemma measurable_comp_decodeHist_all {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ)
    (Φ : (SignVec K → DepPrefix (BitCellOut M_cell) K) → ℝ) :
    letI := asc.instMeas
    Measurable (fun ω : asc.Ω_pub => Φ (fun sv => asc.decodeHist K le_rfl ω sv)) := by
  let := asc.instMeas
  classical
  intro s _hs
  have hpre : (fun ω : asc.Ω_pub => Φ (fun sv => asc.decodeHist K le_rfl ω sv)) ⁻¹' s =
      ⋃ φ ∈ (Finset.univ : Finset (SignVec K → DepPrefix (BitCellOut M_cell) K)).filter (fun φ => Φ φ ∈ s),
        ⋂ sv : SignVec K, {ω : asc.Ω_pub | asc.decodeHist K le_rfl ω sv = φ sv} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hω
      exact ⟨fun sv => asc.decodeHist K le_rfl ω sv, hω, fun _ => rfl⟩
    · rintro ⟨φ, hφ, heq⟩
      have hfun : (fun sv => asc.decodeHist K le_rfl ω sv) = φ := funext heq
      rwa [hfun]
  rw [hpre]
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun φ _ => ?_
  exact MeasurableSet.iInter fun sv => asc.hdecode_meas K le_rfl sv (φ sv)

/-- Any real-valued function factoring through the full discrete sign-history map is bounded. -/
lemma bounded_comp_decodeHist_all {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ)
    (Φ : (SignVec K → DepPrefix (BitCellOut M_cell) K) → ℝ) :
    ∃ B : ℝ, ∀ ω : asc.Ω_pub, ‖Φ (fun sv => asc.decodeHist K le_rfl ω sv)‖ ≤ B := by
  by_cases hne : (Finset.univ : Finset (SignVec K → DepPrefix (BitCellOut M_cell) K)).Nonempty
  · refine ⟨Finset.univ.sup' hne (fun φ => ‖Φ φ‖), fun ω =>
      Finset.le_sup' (fun φ => ‖Φ φ‖) (Finset.mem_univ (fun sv => asc.decodeHist K le_rfl ω sv))⟩
  · refine ⟨0, fun ω => absurd ⟨fun sv => asc.decodeHist K le_rfl ω sv, Finset.mem_univ _⟩ hne⟩

/-- Any real-valued function factoring through the full discrete sign-history map is integrable
    with respect to `asc.pub`. -/
lemma integrable_comp_decodeHist_all {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ)
    (Φ : (SignVec K → DepPrefix (BitCellOut M_cell) K) → ℝ) :
    letI := asc.instMeas
    Integrable (fun ω : asc.Ω_pub => Φ (fun sv => asc.decodeHist K le_rfl ω sv)) asc.pub := by
  let := asc.instMeas
  let := asc.hpub
  obtain ⟨B, hB⟩ := asc.bounded_comp_decodeHist_all Φ
  exact Integrable.of_bound (asc.measurable_comp_decodeHist_all Φ).aestronglyMeasurable B
    (Filter.Eventually.of_forall hB)

/-- Any real-valued function factoring through `asc.decodeHist n hn ω sv` is measurable. -/
lemma measurable_comp_decodeHist {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ)
    (n : ℕ) (hn : n ≤ K) (sv : SignVec K) (Φ : DepPrefix (BitCellOut M_cell) n → ℝ) :
    letI := asc.instMeas
    Measurable (fun ω : asc.Ω_pub => Φ (asc.decodeHist n hn ω sv)) := by
  let := asc.instMeas
  have heq : (fun ω : asc.Ω_pub => Φ (asc.decodeHist n hn ω sv)) =
      fun ω => Φ (depTake n hn (asc.decodeHist K le_rfl ω sv)) :=
    funext fun ω => by rw [asc.decodeHist_take le_rfl n hn ω sv]
  rw [heq]
  exact asc.measurable_comp_decodeHist_all (fun φ => Φ (depTake n hn (φ sv)))

/-- Multi-step conditional expectation on `MeasAdaptiveSignCoupling` via induction on `d`. -/
lemma hblock_cond_expect {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ) :
    ∀ (m d : ℕ) (hmd : m + d ≤ K) (G : asc.Ω_pub → SignVec K → ℝ)
      (F : DepPrefix (BitCellOut M_cell) (m + d) → ℝ),
      (letI := asc.instMeas; ∀ sv, Integrable (fun ω => G ω sv) asc.pub) →
      (∀ ω sv ω' sv',
        (∀ b : Fin K, b.val < m → asc.uBit ω b = asc.uBit ω' b ∧ sv b = sv' b) →
        asc.decodeHist m (by omega) ω sv = asc.decodeHist m (by omega) ω' sv' →
        G ω sv = G ω' sv') →
      letI := asc.instMeas
      ∫ ω, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * (G ω sv * F (asc.decodeHist (m + d) hmd ω sv)) ∂asc.pub =
      ∫ ω, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
        (G ω sv * depTailExpect (fun a h => bitCellKernel (M_cell a) (hM a) (μ_fun a h) (hμ a h).1 (hμ a h).2)
          m d (asc.decodeHist m (by omega) ω sv) F) ∂asc.pub
  | _, 0, _, _, _, _, _ => rfl
  | m, d + 1, hmd, G, F, hG_int, hG => by
      let := asc.instMeas
      have hG' : ∀ ω sv ω' sv',
          (∀ b : Fin K, b.val < m + d → asc.uBit ω b = asc.uBit ω' b ∧ sv b = sv' b) →
          asc.decodeHist (m + d) (by omega) ω sv = asc.decodeHist (m + d) (by omega) ω' sv' →
          G ω sv = G ω' sv' := fun ω sv ω' sv' hagree hhist =>
        hG ω sv ω' sv' (fun b hb => hagree b (by omega)) (by
          rw [← asc.decodeHist_take (by omega) m (Nat.le_add_right m d) ω sv,
            ← asc.decodeHist_take (by omega) m (Nat.le_add_right m d) ω' sv', hhist])
      have hstep := asc.hstep_cond_expect (m + d) hmd G F hG_int hG'
      change ∫ ω, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
          (G ω sv * F (asc.decodeHist ((m + d) + 1) hmd ω sv)) ∂asc.pub = _
      rw [hstep]
      exact asc.hblock_cond_expect m d (by omega) G
        (fun h' => probExpect (bitCellKernel (M_cell (m + d)) (hM (m + d)) (μ_fun (m + d) h')
          (hμ (m + d) h').1 (hμ (m + d) h').2) (fun yc => F (h', yc)))
        hG_int hG

end MeasAdaptiveSignCoupling

/-- Exact embedding of any finite `AdaptiveSignCoupling` into `MeasAdaptiveSignCoupling`
    via `probDistMeasure`. -/
def AdaptiveSignCoupling.toMeas {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : AdaptiveSignCoupling K M_cell hM μ_fun hμ) :
    MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ where
  Ω_pub := asc.Ω_pub
  instMeas := ⊤
  pub := letI := asc.instFin; probDistMeasure asc.pub
  hpub := letI := asc.instFin; probDistMeasure_isProb asc.pub
  uBit := asc.uBit
  huBit_meas := fun _ _ _ => trivial
  huBit_bounds := asc.huBit_bounds
  decodeHist := asc.decodeHist
  hdecode_meas := fun _ _ _ _ => trivial
  decodeD' := asc.decodeD'
  hdecodeD'_meas := fun _ _ _ _ => trivial
  hdecode_succ := asc.hdecode_succ
  hdecode_causal := asc.hdecode_causal
  hdecode_Z := asc.hdecode_Z
  hdecode_D'_bounds := asc.hdecode_D'_bounds
  hdecode_round_err := asc.hdecode_round_err
  hdecode_law := fun n hn F => by
    let := asc.instFin
    rw [integral_probDistMeasure asc.pub]
    have h1 := asc.hdecode_law n hn F
    rw [probExpect_bind] at h1
    exact h1
  hD'_orth_past := fun a G _ hG => by
    let := asc.instFin
    rw [integral_probDistMeasure asc.pub]
    have h1 := asc.hD'_orth_past a G hG
    rw [probExpect_bind] at h1
    exact h1
  hround_orth_past := fun a G _ hG => by
    let := asc.instFin
    rw [integral_probDistMeasure asc.pub]
    have h1 := asc.hround_orth_past a G hG
    rw [probExpect_bind] at h1
    exact h1
  hstep_cond_expect := fun n hn G F _ hG => by
    let := asc.instFin
    rw [integral_probDistMeasure asc.pub, integral_probDistMeasure asc.pub]
    have h1 := asc.hstep_cond_expect n hn G F hG
    rw [probExpect_bind, probExpect_bind] at h1
    exact h1

end MeasAdaptiveSignCoupling

/-! ## Section 2: General Measurable Replay Options (`MeasStepReplayOption`) -/

section MeasStepReplayOption

/-- General measurable replay option for step `j > 0` in Proposition C.2:
    either Option (i) (uniform-stop Hamiltonian evolution `H₀ + ∑_i ((32 ξ_j² / γ) ĉ_i) T_i + α(ĉ) I`)
    or Option (ii) (arbitrary measurable probability stop space `(Stop, instMeas, q, hq)` with
    measurable state family `τ` and measurable integrable **stop-dependent** Hermitian tests `T_op`). -/
inductive MeasStepReplayOption (j_val m : ℕ) (ξ_j γ : ℝ)
    (d_rep : Type) [Fintype d_rep] [DecidableEq d_rep] where
  | field (σ₀ : MState d_rep) (H₀ : HermitianMat d_rep ℂ)
          (T_op : Fin m → HermitianMat d_rep ℂ)
          (α : (Fin m → ℝ) → ℝ)
  | holevo (Stop : Type) (instMeas : MeasurableSpace Stop)
           (q : @Measure Stop instMeas) (hq : @IsProbabilityMeasure Stop instMeas q)
           (τ : Stop → (Fin j_val → Fin m → ℝ) → MState d_rep)
           (hτ_meas : ∀ y_past a b, @Measurable Stop ℂ instMeas _ (fun t => (τ t y_past).m a b))
           (T_op : Stop → Fin m → HermitianMat d_rep ℂ)
           (hT_mean_int : ∀ y_past i,
             letI := instMeas
             Integrable (fun t => ((τ t y_past).m * (T_op t i).mat).trace.re) q)
           (hT_sq_int : ∀ y_past i,
             letI := instMeas
             Integrable (fun t => ((τ t y_past).m * ((T_op t i).mat * (T_op t i).mat)).trace.re) q)

namespace MeasStepReplayOption

/-- Convert a `MeasStepReplayOption` into a `MeasReplayStepSpec K m d_rep` driven by a coupled path `y`. -/
def toMeasReplayStepSpec {r g K m : ℕ} {γ : ℝ}
    (j : Fin (g * rotStep r γ + 1)) (ξ_j : ℝ)
    {d_rep : Type} [Fintype d_rep] [DecidableEq d_rep]
    (opt : MeasStepReplayOption j.val m ξ_j γ d_rep)
    (y : Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ) :
    MeasReplayStepSpec K m d_rep :=
  match opt with
  | .field σ₀ H₀ T_op α =>
    MeasReplayStepSpec.field σ₀ H₀ (32 * ξ_j ^ 2 / γ)
      (fun i s => pathPred (rotp r g γ) (fun k i' => y k i' s) j i)
      T_op
      (fun s => α (pathPred (rotp r g γ) (fun k i' => y k i' s) j))
  | .holevo Stop instMeas q hq τ hτ_meas _ _ _ =>
    MeasReplayStepSpec.holevo Stop instMeas q hq
      (fun t s => τ t (fun k i => y ⟨k.val, by omega⟩ i s))
      (fun s a b => hτ_meas _ a b)

/-- Stop-dependent Hermitian drift operator `T_op t i` on the `StopType` of `toMeasReplayStepSpec`. -/
def stopDriftOp {r g K m : ℕ} {γ : ℝ}
    (j : Fin (g * rotStep r γ + 1)) (ξ_j : ℝ)
    {d_rep : Type} [Fintype d_rep] [DecidableEq d_rep]
    (opt : MeasStepReplayOption j.val m ξ_j γ d_rep)
    (y : Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ) :
    (opt.toMeasReplayStepSpec (r := r) (g := g) (γ := γ) j ξ_j y).StopType →
      Fin m → HermitianMat d_rep ℂ :=
  match opt with
  | .field _ _ T_op _ => fun _ => T_op
  | .holevo _ _ _ _ _ _ T_op _ _ => T_op

/-- Single-step drift mean `E_t[Tr(ρ_t T_{t,i})]` at fixed past readout history `y_past`. -/
def avgDriftMean {r g m : ℕ} {γ : ℝ}
    (j : Fin (g * rotStep r γ + 1)) (ξ_j : ℝ)
    {d_rep : Type} [Fintype d_rep] [DecidableEq d_rep]
    (opt : MeasStepReplayOption j.val m ξ_j γ d_rep)
    (y_past : Fin j.val → Fin m → ℝ) (i : Fin m) : ℝ :=
  match opt with
  | .field σ₀ H₀ T_op α =>
    let y_ext : Fin (g * rotStep r γ + 1) → Fin m → ℝ :=
      fun k i' => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i' else 0
    let cHat := pathPred (rotp r g γ) y_ext j
    let H := H₀ + (∑ i' : Fin m, ((32 * ξ_j ^ 2 / γ) * cHat i') • T_op i') + α cHat • (1 : HermitianMat d_rep ℂ)
    ∫ t in (0 : ℝ)..1, ((evolveState H t σ₀).m * (T_op i).mat).trace.re
  | .holevo _ instMeas q _ τ _ T_op _ _ =>
    letI := instMeas
    ∫ t, ((τ t y_past).m * (T_op t i).mat).trace.re ∂q

/-- Single-step drift second moment `E_t[Tr(ρ_t T_{t,i}²)]` at fixed past readout history `y_past`. -/
def avgDriftSq {r g m : ℕ} {γ : ℝ}
    (j : Fin (g * rotStep r γ + 1)) (ξ_j : ℝ)
    {d_rep : Type} [Fintype d_rep] [DecidableEq d_rep]
    (opt : MeasStepReplayOption j.val m ξ_j γ d_rep)
    (y_past : Fin j.val → Fin m → ℝ) (i : Fin m) : ℝ :=
  match opt with
  | .field σ₀ H₀ T_op α =>
    let y_ext : Fin (g * rotStep r γ + 1) → Fin m → ℝ :=
      fun k i' => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i' else 0
    let cHat := pathPred (rotp r g γ) y_ext j
    let H := H₀ + (∑ i' : Fin m, ((32 * ξ_j ^ 2 / γ) * cHat i') • T_op i') + α cHat • (1 : HermitianMat d_rep ℂ)
    ∫ t in (0 : ℝ)..1, ((evolveState H t σ₀).m * ((T_op i).mat * (T_op i).mat)).trace.re
  | .holevo _ instMeas q _ τ _ T_op _ _ =>
    letI := instMeas
    ∫ t, ((τ t y_past).m * ((T_op t i).mat * (T_op t i).mat)).trace.re ∂q

lemma stopDriftOp_mean_int {r g K m : ℕ} {γ : ℝ}
    (j : Fin (g * rotStep r γ + 1)) (ξ_j : ℝ)
    {d_rep : Type} [Fintype d_rep] [DecidableEq d_rep]
    (opt : MeasStepReplayOption j.val m ξ_j γ d_rep)
    (y : Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ)
    (i : Fin m) (sv : SignVec K) :
    let spec := opt.toMeasReplayStepSpec (r := r) (g := g) (γ := γ) j ξ_j y
    Integrable (fun t => ((spec.stateAt t sv).m * (opt.stopDriftOp (r := r) (g := g) (γ := γ) j ξ_j y t i).mat).trace.re)
      spec.stopMeasure := by
  cases opt with
  | field σ₀ H₀ T_op α =>
    let spec_f : ReplayStepSpec K m d_rep := ReplayStepSpec.field σ₀ H₀ (32 * ξ_j ^ 2 / γ)
      (fun i' s => pathPred (rotp r g γ) (fun k i'' => y k i'' s) j i') T_op
      (fun s => α (pathPred (rotp r g γ) (fun k i'' => y k i'' s) j))
    have hcont : Continuous (fun t : ℝ => ((spec_f.stateAt t sv).m * (T_op i).mat).trace.re) :=
      continuous_stateAt_trace spec_f sv (T_op i).mat
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  | holevo Stop instMeas q hq τ hτ_meas T_op hT_mean_int _ =>
    let := instMeas; let := hq
    exact hT_mean_int _ i

lemma stopDriftOp_sq_int {r g K m : ℕ} {γ : ℝ}
    (j : Fin (g * rotStep r γ + 1)) (ξ_j : ℝ)
    {d_rep : Type} [Fintype d_rep] [DecidableEq d_rep]
    (opt : MeasStepReplayOption j.val m ξ_j γ d_rep)
    (y : Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ)
    (i : Fin m) (sv : SignVec K) :
    let spec := opt.toMeasReplayStepSpec (r := r) (g := g) (γ := γ) j ξ_j y
    Integrable (fun t => ((spec.stateAt t sv).m *
      ((opt.stopDriftOp (r := r) (g := g) (γ := γ) j ξ_j y t i).mat *
       (opt.stopDriftOp (r := r) (g := g) (γ := γ) j ξ_j y t i).mat)).trace.re)
      spec.stopMeasure := by
  cases opt with
  | field σ₀ H₀ T_op α =>
    let spec_f : ReplayStepSpec K m d_rep := ReplayStepSpec.field σ₀ H₀ (32 * ξ_j ^ 2 / γ)
      (fun i' s => pathPred (rotp r g γ) (fun k i'' => y k i'' s) j i') T_op
      (fun s => α (pathPred (rotp r g γ) (fun k i'' => y k i'' s) j))
    have hcont : Continuous (fun t : ℝ => ((spec_f.stateAt t sv).m * ((T_op i).mat * (T_op i).mat)).trace.re) :=
      continuous_stateAt_trace spec_f sv ((T_op i).mat * (T_op i).mat)
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  | holevo Stop instMeas q hq τ hτ_meas T_op _ hT_sq_int =>
    let := instMeas; let := hq
    exact hT_sq_int _ i

end MeasStepReplayOption

/-- Exact embedding of any finite `StepReplayOption` into `MeasStepReplayOption` via `probDistMeasure`. -/
def StepReplayOption.toMeas {j_val m : ℕ} {ξ_j γ : ℝ}
    {d_rep : Type} [Fintype d_rep] [DecidableEq d_rep] :
    StepReplayOption j_val m ξ_j γ d_rep → MeasStepReplayOption j_val m ξ_j γ d_rep
  | .field σ₀ H₀ T_op α => MeasStepReplayOption.field σ₀ H₀ T_op α
  | .holevo Stop instFin q τ T_op =>
      letI := instFin
      MeasStepReplayOption.holevo Stop ⊤ (probDistMeasure q) (probDistMeasure_isProb q)
        τ (fun _ _ _ _ _ => trivial) (fun _ => T_op)
        (fun y_past i => integrable_probDistMeasure q (fun t => ((τ t y_past).m * (T_op i).mat).trace.re))
        (fun y_past i => integrable_probDistMeasure q (fun t => ((τ t y_past).m * ((T_op i).mat * (T_op i).mat)).trace.re))

lemma StepReplayOption.toMeas_avgDriftMean {r g m : ℕ} {γ : ℝ}
    (j : Fin (g * rotStep r γ + 1)) (ξ_j : ℝ)
    {d_rep : Type} [Fintype d_rep] [DecidableEq d_rep]
    (opt : StepReplayOption j.val m ξ_j γ d_rep)
    (y_past : Fin j.val → Fin m → ℝ) (i : Fin m) :
    opt.toMeas.avgDriftMean (r := r) (g := g) (γ := γ) j ξ_j y_past i =
      opt.avgExpVal (r := r) (g := g) (γ := γ) j ξ_j y_past (opt.driftOp i).mat := by
  cases opt with
  | field σ₀ H₀ T_op α => rfl
  | holevo Stop instFin q τ T_op =>
    let := instFin
    exact integral_probDistMeasure q (fun t => ((τ t y_past).m * (T_op i).mat).trace.re)

lemma StepReplayOption.toMeas_avgDriftSq {r g m : ℕ} {γ : ℝ}
    (j : Fin (g * rotStep r γ + 1)) (ξ_j : ℝ)
    {d_rep : Type} [Fintype d_rep] [DecidableEq d_rep]
    (opt : StepReplayOption j.val m ξ_j γ d_rep)
    (y_past : Fin j.val → Fin m → ℝ) (i : Fin m) :
    opt.toMeas.avgDriftSq (r := r) (g := g) (γ := γ) j ξ_j y_past i =
      opt.avgExpVal (r := r) (g := g) (γ := γ) j ξ_j y_past ((opt.driftOp i).mat * (opt.driftOp i).mat) := by
  cases opt with
  | field σ₀ H₀ T_op α => rfl
  | holevo Stop instFin q τ T_op =>
    let := instFin
    exact integral_probDistMeasure q (fun t => ((τ t y_past).m * ((T_op i).mat * (T_op i).mat)).trace.re)

end MeasStepReplayOption

/-! ## Section 3: Actual Coupled Past History & Measurable Coupling Engine -/

section MeasFeedbackRatesEngine

/-- Actual coupled past readout history `y_{<j}` realized along a `MeasAdaptiveSignCoupling asc`
    at public-randomness outcome `ω : asc.Ω_pub` and sign vector `sv : SignVec P.totalBits`. -/
def FeedbackProtocol.measCoupledYPast {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (ω : asc.Ω_pub) (sv : SignVec P.totalBits) (j : Fin (g * rotStep r γ + 1)) :
    Fin j.val → Fin m → ℝ :=
  P.yPastOf (P.bitToStepEquiv (asc.decodeHist P.totalBits le_rfl ω sv)) j

/-- Joint expectation `E_{ω ~ asc.pub, sv ~ uniformSigns K}[F ω sv]` as a Bochner integral. -/
private def mExpect {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ)
    (F : asc.Ω_pub → SignVec K → ℝ) : ℝ :=
  letI := asc.instMeas
  ∫ ω, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * F ω sv ∂asc.pub

/-- Product probability measure `asc.pub ⊗ probDistMeasure (uniformSigns K)` on `asc.Ω_pub × SignVec K`. -/
private def mJointMeasure {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ) :
    @Measure (asc.Ω_pub × SignVec K) (@Prod.instMeasurableSpace _ _ asc.instMeas ⊤) :=
  letI := asc.instMeas
  letI : MeasurableSpace (SignVec K) := ⊤
  asc.pub.prod (probDistMeasure (uniformSigns K))

private lemma mJointMeasure_isProb {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ) :
    @IsProbabilityMeasure (asc.Ω_pub × SignVec K)
      (@Prod.instMeasurableSpace _ _ asc.instMeas ⊤) (mJointMeasure asc) := by
  let := asc.instMeas
  let := asc.hpub
  let : MeasurableSpace (SignVec K) := ⊤
  have : IsProbabilityMeasure (probDistMeasure (uniformSigns K)) := probDistMeasure_isProb (uniformSigns K)
  exact Measure.prod.instIsProbabilityMeasure asc.pub (probDistMeasure (uniformSigns K))

private lemma integrable_mJoint_of_slice {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ)
    (F : asc.Ω_pub → SignVec K → ℝ)
    (hF_meas : letI := asc.instMeas; ∀ sv, Measurable (fun ω => F ω sv))
    (hF_bd : ∀ sv, ∃ C : ℝ, ∀ ω, ‖F ω sv‖ ≤ C) :
    letI := asc.instMeas
    letI : MeasurableSpace (SignVec K) := ⊤
    Integrable (fun p : asc.Ω_pub × SignVec K => F p.1 p.2) (mJointMeasure asc) := by
  let := asc.instMeas
  let : MeasurableSpace (SignVec K) := ⊤
  have : IsProbabilityMeasure (mJointMeasure asc) := mJointMeasure_isProb asc
  have hmeas : Measurable (fun p : asc.Ω_pub × SignVec K => F p.1 p.2) := by
    intro s hs
    have hpre : (fun p : asc.Ω_pub × SignVec K => F p.1 p.2) ⁻¹' s =
        ⋃ sv : SignVec K, ((fun ω => F ω sv) ⁻¹' s) ×ˢ ({sv} : Set (SignVec K)) := by
      ext ⟨ω, sv⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨sv, h, rfl⟩, fun ⟨sv', h, heq⟩ => by subst heq; exact h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun sv => (hF_meas sv hs).prod trivial
  choose C hC using hF_bd
  have hne : (Finset.univ : Finset (SignVec K)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Finset.univ.sup' hne C)
    (Filter.Eventually.of_forall fun ⟨ω, sv⟩ => (hC sv ω).trans (Finset.le_sup' C (Finset.mem_univ sv)))

private lemma mExpect_eq_integral_mJoint {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ)
    (F : asc.Ω_pub → SignVec K → ℝ)
    (hF_int : letI := asc.instMeas; letI : MeasurableSpace (SignVec K) := ⊤;
      Integrable (fun p : asc.Ω_pub × SignVec K => F p.1 p.2) (mJointMeasure asc)) :
    letI := asc.instMeas
    letI : MeasurableSpace (SignVec K) := ⊤
    ∫ p, F p.1 p.2 ∂(mJointMeasure asc) = mExpect asc F := by
  let := asc.instMeas
  let : MeasurableSpace (SignVec K) := ⊤
  have := asc.hpub
  have : IsProbabilityMeasure (probDistMeasure (uniformSigns K)) := probDistMeasure_isProb (uniformSigns K)
  dsimp only [mJointMeasure, mExpect]
  rw [integral_prod (fun p : asc.Ω_pub × SignVec K => F p.1 p.2) hF_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  exact integral_probDistMeasure (uniformSigns K) (fun sv => F ω sv)

private lemma mExpect_const {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ) (c : ℝ) :
    mExpect asc (fun _ _ => c) = c := by
  let := asc.instMeas; let := asc.hpub
  unfold mExpect
  have h1 : (fun _ω : asc.Ω_pub => ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * c) = fun _ => c :=
    funext fun _ => by
      rw [← Finset.sum_mul]
      have hnorm : ∑ sv : SignVec K, (uniformSigns K sv : ℝ) = 1 := by exact_mod_cast (uniformSigns K).normalized
      rw [hnorm, one_mul]
  rw [h1, integral_const, probReal_univ, one_smul]

private lemma mExpect_smul {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ) (c : ℝ) (F : asc.Ω_pub → SignVec K → ℝ) :
    mExpect asc (fun ω sv => c * F ω sv) = c * mExpect asc F := by
  let := asc.instMeas
  unfold mExpect
  have h1 : (fun ω => ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * (c * F ω sv)) =
      fun ω => c * ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * F ω sv := funext fun ω => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun sv _ => by ring
  rw [h1, integral_const_mul]

private lemma mExpect_add {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ) {F G : asc.Ω_pub → SignVec K → ℝ}
    (hF : letI := asc.instMeas; ∀ sv, Integrable (fun ω => F ω sv) asc.pub)
    (hG : letI := asc.instMeas; ∀ sv, Integrable (fun ω => G ω sv) asc.pub) :
    mExpect asc (fun ω sv => F ω sv + G ω sv) = mExpect asc F + mExpect asc G := by
  let := asc.instMeas
  unfold mExpect
  have h1 : (fun ω => ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * (F ω sv + G ω sv)) =
      fun ω => (∑ sv : SignVec K, (uniformSigns K sv : ℝ) * F ω sv) +
        (∑ sv : SignVec K, (uniformSigns K sv : ℝ) * G ω sv) := funext fun ω => by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h1, integral_add
    (f := fun ω => ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * F ω sv)
    (g := fun ω => ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * G ω sv)
    (integrable_finsetSum Finset.univ fun sv _ => (hF sv).const_mul _)
    (integrable_finsetSum Finset.univ fun sv _ => (hG sv).const_mul _)]

private lemma mExpect_sub {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ) {F G : asc.Ω_pub → SignVec K → ℝ}
    (hF : letI := asc.instMeas; ∀ sv, Integrable (fun ω => F ω sv) asc.pub)
    (hG : letI := asc.instMeas; ∀ sv, Integrable (fun ω => G ω sv) asc.pub) :
    mExpect asc (fun ω sv => F ω sv - G ω sv) = mExpect asc F - mExpect asc G := by
  let := asc.instMeas
  unfold mExpect
  have h1 : (fun ω => ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * (F ω sv - G ω sv)) =
      fun ω => (∑ sv : SignVec K, (uniformSigns K sv : ℝ) * F ω sv) -
        (∑ sv : SignVec K, (uniformSigns K sv : ℝ) * G ω sv) := funext fun ω => by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [h1, integral_sub
    (f := fun ω => ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * F ω sv)
    (g := fun ω => ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * G ω sv)
    (integrable_finsetSum Finset.univ fun sv _ => (hF sv).const_mul _)
    (integrable_finsetSum Finset.univ fun sv _ => (hG sv).const_mul _)]

private lemma mExpect_finsetSum {ι : Type} {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ) (S : Finset ι)
    (F : ι → asc.Ω_pub → SignVec K → ℝ)
    (hF : letI := asc.instMeas; ∀ x ∈ S, ∀ sv, Integrable (fun ω => F x ω sv) asc.pub) :
    mExpect asc (fun ω sv => ∑ x ∈ S, F x ω sv) = ∑ x ∈ S, mExpect asc (F x) := by
  let := asc.instMeas
  unfold mExpect
  have h1 : (fun ω => ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * ∑ x ∈ S, F x ω sv) =
      fun ω => ∑ x ∈ S, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * F x ω sv := funext fun ω => by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [h1, integral_finsetSum S fun x hx => integrable_finsetSum Finset.univ fun sv _ => (hF x hx sv).const_mul _]

private lemma mExpect_mono {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ) {F G : asc.Ω_pub → SignVec K → ℝ}
    (hF : letI := asc.instMeas; ∀ sv, Integrable (fun ω => F ω sv) asc.pub)
    (hG : letI := asc.instMeas; ∀ sv, Integrable (fun ω => G ω sv) asc.pub)
    (hle : ∀ ω sv, F ω sv ≤ G ω sv) :
    mExpect asc F ≤ mExpect asc G := by
  let := asc.instMeas
  exact integral_mono
    (integrable_finsetSum Finset.univ fun sv _ => (hF sv).const_mul _)
    (integrable_finsetSum Finset.univ fun sv _ => (hG sv).const_mul _)
    (fun ω => Finset.sum_le_sum fun sv _ => mul_le_mul_of_nonneg_left (hle ω sv) (prob_nonneg _ sv))

private lemma mExpect_nonneg {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ) {F : asc.Ω_pub → SignVec K → ℝ}
    (hnn : ∀ ω sv, 0 ≤ F ω sv) : 0 ≤ mExpect asc F := by
  let := asc.instMeas
  exact integral_nonneg fun ω => Finset.sum_nonneg fun sv _ => mul_nonneg (prob_nonneg _ sv) (hnn ω sv)

/-! ### Coupled Process Abbreviations & Bounded-Measurability Lemmas -/

private abbrev mTrOf {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (ω : asc.Ω_pub) (sv : SignVec P.totalBits) : DepPrefix P.StepOut (g * rotStep r γ + 1) :=
  P.bitToStepEquiv (asc.decodeHist P.totalBits le_rfl ω sv)

private abbrev mCoeff {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (ω : asc.Ω_pub) (a : Fin P.totalBits) : ℝ :=
  let k := P.bitStep a
  let i := P.bitCoord a
  P.d_mult k i * asc.uBit ω a /
    (2 * P.u k * (P.B_nat k.val : ℝ) * Real.sqrt (P.N_cnt k.val i : ℝ))

private abbrev mNVal {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (ω : asc.Ω_pub) (k : Fin (g * rotStep r γ + 1)) (i : Fin m) (sv : SignVec P.totalBits) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin P.totalBits => P.bitStep a = k ∧ P.bitCoord a = i),
    mCoeff P asc ω a * signCoord a sv

private abbrev mYVal {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (ω : asc.Ω_pub) (k : Fin (g * rotStep r γ + 1)) (i : Fin m) (sv : SignVec P.totalBits) : ℝ :=
  P.yOf (mTrOf P asc ω sv) k i

private abbrev mZVal {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (ω : asc.Ω_pub) (k : Fin (g * rotStep r γ + 1)) (i : Fin m) (sv : SignVec P.totalBits) : ℝ :=
  mYVal P asc ω k i sv - P.hVal k (P.yPastOf (mTrOf P asc ω sv) k) i - mNVal P asc ω k i sv

private abbrev mWShot {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val)) (i : Fin m)
    (ω : asc.Ω_pub) (sv : SignVec P.totalBits) : ℝ :=
  (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
    (∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
      (signVal (depGet k.val k.isLt (mTrOf P asc ω sv) l q).1 +
       cellMidpoint (P.M_shot k.val q) (depGet k.val k.isLt (mTrOf P asc ω sv) l q).2 -
       signCoord (P.bitIdx k l q) sv * asc.uBit ω (P.bitIdx k l q))) -
  probExpect (P.shotLaw k (P.yPastOf (mTrOf P asc ω sv) k)) (fun y => P.shotSignSum k.val y i)

private lemma m_hBk_pos {r g m B : ℕ} {γ : ℝ} (hs_pos : 0 < (rotStep r γ : ℝ)) (hB_r : 0 < (B : ℝ))
    (P : FeedbackProtocol r g m B γ) (k : Fin (g * rotStep r γ + 1)) :
    (0 : ℝ) < (P.B_nat k.val : ℝ) := by
  unfold FeedbackProtocol.B_nat; split_ifs
  · push_cast; exact mul_pos hs_pos hB_r
  · exact hB_r

private lemma m_integrable_of_bd {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (hbd : ∃ C : ℝ, ∀ ω, ‖f ω‖ ≤ C) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hbd
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private lemma m_bd_add {Ω : Type} {f g : Ω → ℝ}
    (hf : ∃ C : ℝ, ∀ ω, ‖f ω‖ ≤ C) (hg : ∃ C : ℝ, ∀ ω, ‖g ω‖ ≤ C) :
    ∃ C : ℝ, ∀ ω, ‖f ω + g ω‖ ≤ C := by
  obtain ⟨C1, hC1⟩ := hf; obtain ⟨C2, hC2⟩ := hg
  exact ⟨C1 + C2, fun ω => (norm_add_le _ _).trans (add_le_add (hC1 ω) (hC2 ω))⟩

private lemma m_bd_sub {Ω : Type} {f g : Ω → ℝ}
    (hf : ∃ C : ℝ, ∀ ω, ‖f ω‖ ≤ C) (hg : ∃ C : ℝ, ∀ ω, ‖g ω‖ ≤ C) :
    ∃ C : ℝ, ∀ ω, ‖f ω - g ω‖ ≤ C := by
  obtain ⟨C1, hC1⟩ := hf; obtain ⟨C2, hC2⟩ := hg
  exact ⟨C1 + C2, fun ω => (norm_sub_le _ _).trans (add_le_add (hC1 ω) (hC2 ω))⟩

private lemma m_bd_mul {Ω : Type} {f g : Ω → ℝ}
    (hf : ∃ C : ℝ, ∀ ω, ‖f ω‖ ≤ C) (hg : ∃ C : ℝ, ∀ ω, ‖g ω‖ ≤ C) :
    ∃ C : ℝ, ∀ ω, ‖f ω * g ω‖ ≤ C := by
  obtain ⟨C1, hC1⟩ := hf; obtain ⟨C2, hC2⟩ := hg
  have h1 : ∀ ω, 0 ≤ C1 := fun ω => (norm_nonneg _).trans (hC1 ω)
  by_cases hne : Nonempty Ω
  · rcases hne with ⟨ω₀⟩
    refine ⟨C1 * C2, fun ω => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hC1 ω) (hC2 ω) (norm_nonneg _) (h1 ω₀)
  · exact ⟨0, fun ω => absurd ⟨ω⟩ hne⟩

private lemma m_bd_const {Ω : Type} (c : ℝ) : ∃ C : ℝ, ∀ _ω : Ω, ‖c‖ ≤ C :=
  ⟨‖c‖, fun _ => le_rfl⟩

private lemma m_bd_sq {Ω : Type} {f : Ω → ℝ}
    (hf : ∃ C : ℝ, ∀ ω, ‖f ω‖ ≤ C) : ∃ C : ℝ, ∀ ω, ‖(f ω) ^ 2‖ ≤ C := by
  obtain ⟨C, hC⟩ := m_bd_mul hf hf
  exact ⟨C, fun ω => by rw [sq]; exact hC ω⟩

private lemma m_bd_finsetSum {ι Ω : Type} (S : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ x ∈ S, ∃ C : ℝ, ∀ ω, ‖f x ω‖ ≤ C) :
    ∃ C : ℝ, ∀ ω, ‖∑ x ∈ S, f x ω‖ ≤ C := by
  classical
  have hC : ∀ x : ι, ∃ C : ℝ, x ∈ S → ∀ ω, ‖f x ω‖ ≤ C := fun x => by
    by_cases hx : x ∈ S
    · obtain ⟨C, h⟩ := hf x hx; exact ⟨C, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose C hC using hC
  exact ⟨∑ x ∈ S, C x, fun ω => (norm_sum_le S _).trans (Finset.sum_le_sum fun x hx => hC x hx ω)⟩

private lemma m_uBit_bd {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ) (a : Fin K) :
    ∃ C : ℝ, ∀ ω, ‖asc.uBit ω a‖ ≤ C :=
  ⟨2, fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (asc.huBit_bounds ω a).1]; exact (asc.huBit_bounds ω a).2⟩

private lemma m_decodeD'_bd {K : ℕ} {M_cell : ℕ → ℕ} {hM : ∀ a, 0 < M_cell a}
    {μ_fun : ∀ a, DepPrefix (BitCellOut M_cell) a → ℝ}
    {hμ : ∀ a h, -1 ≤ μ_fun a h ∧ μ_fun a h ≤ 1}
    (asc : MeasAdaptiveSignCoupling K M_cell hM μ_fun hμ) (a : Fin K) (sv : SignVec K) :
    ∃ C : ℝ, ∀ ω, ‖asc.decodeD' a ω sv‖ ≤ C :=
  ⟨1, fun ω => by rw [Real.norm_eq_abs, abs_le]; exact asc.hdecode_D'_bounds a ω sv⟩

private lemma m_mCoeff_meas {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (a : Fin P.totalBits) :
    letI := asc.instMeas
    Measurable (fun ω => mCoeff P asc ω a) := by
  let := asc.instMeas
  exact (measurable_const.mul (asc.huBit_meas a)).div_const _

private lemma m_mCoeff_bd {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (a : Fin P.totalBits) :
    ∃ C : ℝ, ∀ ω, ‖mCoeff P asc ω a‖ ≤ C := by
  have heq : ∀ ω, mCoeff P asc ω a =
      (P.d_mult (P.bitStep a) (P.bitCoord a) /
        (2 * P.u (P.bitStep a) * (P.B_nat (P.bitStep a).val : ℝ) *
          Real.sqrt (P.N_cnt (P.bitStep a).val (P.bitCoord a) : ℝ))) * asc.uBit ω a :=
    fun ω => by dsimp only [mCoeff]; ring
  simp_rw [heq]
  exact m_bd_mul (m_bd_const _) (m_uBit_bd asc a)

private lemma m_mNVal_meas {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (i : Fin m) (sv : SignVec P.totalBits) :
    letI := asc.instMeas
    Measurable (fun ω => mNVal P asc ω k i sv) := by
  let := asc.instMeas
  exact Finset.measurable_sum _ fun a _ => (m_mCoeff_meas P asc a).mul_const _

private lemma m_mNVal_bd {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (i : Fin m) (sv : SignVec P.totalBits) :
    ∃ C : ℝ, ∀ ω, ‖mNVal P asc ω k i sv‖ ≤ C :=
  m_bd_finsetSum _ _ fun a _ => m_bd_mul (m_mCoeff_bd P asc a) (m_bd_const _)

private lemma m_mZVal_meas {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (i : Fin m) (sv : SignVec P.totalBits) :
    letI := asc.instMeas
    Measurable (fun ω => mZVal P asc ω k i sv) := by
  let := asc.instMeas
  have h1 := asc.measurable_comp_decodeHist P.totalBits le_rfl sv
    (fun h => P.yOf (P.bitToStepEquiv h) k i - P.hVal k (P.yPastOf (P.bitToStepEquiv h) k) i)
  exact h1.sub (m_mNVal_meas P asc k i sv)

private lemma m_mZVal_bd {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (i : Fin m) (sv : SignVec P.totalBits) :
    ∃ C : ℝ, ∀ ω, ‖mZVal P asc ω k i sv‖ ≤ C := by
  have h1 := asc.bounded_comp_decodeHist_all
    (fun φ => P.yOf (P.bitToStepEquiv (φ sv)) k i - P.hVal k (P.yPastOf (P.bitToStepEquiv (φ sv)) k) i)
  exact m_bd_sub h1 (m_mNVal_bd P asc k i sv)

private lemma m_mWShot_meas {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val)) (i : Fin m) (sv : SignVec P.totalBits) :
    letI := asc.instMeas
    Measurable (fun ω => mWShot P asc k l i ω sv) := by
  let := asc.instMeas
  have h1 : Measurable (fun ω => (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
      ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
        (signVal (depGet k.val k.isLt (mTrOf P asc ω sv) l q).1 +
         cellMidpoint (P.M_shot k.val q) (depGet k.val k.isLt (mTrOf P asc ω sv) l q).2 -
         signCoord (P.bitIdx k l q) sv * asc.uBit ω (P.bitIdx k l q))) :=
    measurable_const.mul (Finset.measurable_sum _ fun q _ =>
      (asc.measurable_comp_decodeHist P.totalBits le_rfl sv fun h =>
        signVal (depGet k.val k.isLt (P.bitToStepEquiv h) l q).1 +
        cellMidpoint (P.M_shot k.val q) (depGet k.val k.isLt (P.bitToStepEquiv h) l q).2).sub
      (measurable_const.mul (asc.huBit_meas (P.bitIdx k l q))))
  have h2 := asc.measurable_comp_decodeHist P.totalBits le_rfl sv
    (fun h => probExpect (P.shotLaw k (P.yPastOf (P.bitToStepEquiv h) k)) (fun y => P.shotSignSum k.val y i))
  exact h1.sub h2

private lemma m_mWShot_bd {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val)) (i : Fin m) (sv : SignVec P.totalBits) :
    ∃ C : ℝ, ∀ ω, ‖mWShot P asc k l i ω sv‖ ≤ C := by
  have h1 : ∃ C : ℝ, ∀ ω, ‖(1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
      ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
        (signVal (depGet k.val k.isLt (mTrOf P asc ω sv) l q).1 +
         cellMidpoint (P.M_shot k.val q) (depGet k.val k.isLt (mTrOf P asc ω sv) l q).2 -
         signCoord (P.bitIdx k l q) sv * asc.uBit ω (P.bitIdx k l q))‖ ≤ C :=
    m_bd_mul (m_bd_const _) (m_bd_finsetSum
      (Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i)) _ fun q _ =>
      m_bd_sub
        (asc.bounded_comp_decodeHist_all fun φ =>
          signVal (depGet k.val k.isLt (P.bitToStepEquiv (φ sv)) l q).1 +
          cellMidpoint (P.M_shot k.val q) (depGet k.val k.isLt (P.bitToStepEquiv (φ sv)) l q).2)
        (m_bd_mul (m_bd_const _) (m_uBit_bd asc (P.bitIdx k l q))))
  have h2 := asc.bounded_comp_decodeHist_all fun φ =>
    probExpect (P.shotLaw k (P.yPastOf (P.bitToStepEquiv (φ sv)) k)) (fun y => P.shotSignSum k.val y i)
  exact m_bd_sub h1 h2

private lemma m_hlaw_tr {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (F : DepPrefix P.StepOut (g * rotStep r γ + 1) → ℝ) :
    mExpect asc (fun ω sv => F (mTrOf P asc ω sv)) = probExpect P.stepLaw F := by
  dsimp only [mExpect, mTrOf]
  rw [asc.hdecode_law P.totalBits le_rfl (fun h => F (P.bitToStepEquiv h))]
  exact P.probExpect_bitLaw_eq_stepLaw F

private lemma m_hyPast_prefix {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (ω : asc.Ω_pub) (sv : SignVec P.totalBits) :
    P.yPastOf (mTrOf P asc ω sv) k =
      P.yPastOfPrefix (Nat.le_of_lt k.isLt)
        (P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt)
          (asc.decodeHist (P.stepStart k.val) (P.stepStart_mono (Nat.le_of_lt k.isLt)) ω sv)) := by
  funext j i
  dsimp only [FeedbackProtocol.yPastOf, FeedbackProtocol.yOf, FeedbackProtocol.yPastOfPrefix, mTrOf,
    FeedbackProtocol.bitToStepEquiv, Equiv.coe_fn_mk]
  rw [P.depGet_bitToStepPrefix le_rfl j.val (by omega),
    P.depGet_bitToStepPrefix (Nat.le_of_lt k.isLt) j.val j.isLt]
  congr 1; funext l q; unfold FeedbackProtocol.extractStepOut; dsimp only
  rw [← asc.decodeHist_take le_rfl (P.stepStart k.val) (P.stepStart_mono (Nat.le_of_lt k.isLt)) ω sv,
    depGet_depTake]

private lemma m_hyOf_prefix {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (ω : asc.Ω_pub) (sv : SignVec P.totalBits) (i : Fin m) :
    P.yOf (mTrOf P asc ω sv) k i =
      P.stepReadout k (P.extractStepOut k le_rfl
        (asc.decodeHist (P.stepStart (k.val + 1)) (P.stepStart_mono k.isLt) ω sv)) i := by
  dsimp only [FeedbackProtocol.yOf, mTrOf, FeedbackProtocol.bitToStepEquiv, Equiv.coe_fn_mk]
  rw [P.depGet_bitToStepPrefix le_rfl k.val k.isLt]
  congr 1; funext l q; unfold FeedbackProtocol.extractStepOut; dsimp only
  rw [← asc.decodeHist_take le_rfl (P.stepStart (k.val + 1)) (P.stepStart_mono k.isLt) ω sv,
    depGet_depTake]

private lemma m_hcoeff_sq {r g m B : ℕ} {γ : ℝ}
    (hs_pos : 0 < (rotStep r γ : ℝ)) (hB_r : 0 < (B : ℝ))
    (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (ω : asc.Ω_pub) (k : Fin (g * rotStep r γ + 1)) (i : Fin m) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin P.totalBits => P.bitStep a = k ∧ P.bitCoord a = i),
      (mCoeff P asc ω a) ^ 2 ≤
      4 / ((P.u k) ^ 2 * ((if k.val = 0 then rotStep r γ * B else B : ℕ) : ℝ)) := by
  let s := rotStep r γ
  let T := g * s
  let K := P.totalBits
  have hset_ki : (Finset.univ.filter (fun a : Fin K => P.bitStep a = k ∧ P.bitCoord a = i)) =
      ((Finset.univ : Finset (Fin (P.B_nat k.val))) ×ˢ
        (Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i))).image
        (fun lq => P.bitIdx k lq.1 lq.2) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨hk, hci⟩
      refine ⟨(Fin.cast (by rw [hk]) (P.bitShot a), Fin.cast (by rw [hk]) (P.bitPos a)), ?_, ?_⟩
      · have hgen : ∀ (k' : Fin (T + 1)) (q' : Fin (P.S_shot k'.val)) (hk' : k' = k),
            P.shotCoord k'.val q' = i → P.shotCoord k.val (Fin.cast (by rw [hk']) q') = i := by
          intro k' q' hk' hq'; subst k'; exact hq'
        exact hgen (P.bitStep a) (P.bitPos a) hk hci
      · conv_rhs => rw [← P.bitIdx_eta a]
        have hgen : ∀ (k' : Fin (T + 1)) (l' : Fin (P.B_nat k'.val)) (q' : Fin (P.S_shot k'.val))
            (hk' : k' = k),
            P.bitIdx k (Fin.cast (by rw [hk']) l') (Fin.cast (by rw [hk']) q') = P.bitIdx k' l' q' := by
          intro k' l' q' hk'; subst k'; rfl
        exact hgen (P.bitStep a) (P.bitShot a) (P.bitPos a) hk
    · rintro ⟨⟨l, q⟩, hq, rfl⟩
      exact ⟨P.bitStep_bitIdx k l q, by rw [P.bitCoord_bitIdx]; exact hq⟩
  have hinj_ki : ∀ (x y : Fin (P.B_nat k.val) × Fin (P.S_shot k.val)),
      P.bitIdx k x.1 x.2 = P.bitIdx k y.1 y.2 → x = y := fun ⟨l₁, q₁⟩ ⟨l₂, q₂⟩ heq => by
    have hl : l₁.val = l₂.val := by
      have h1 := congrArg (fun x => (P.bitShot x).val) heq
      simpa only [P.bitShot_bitIdx_val] using h1
    have hq : q₁.val = q₂.val := by
      have h2 := congrArg (fun x => (P.bitPos x).val) heq
      simpa only [P.bitPos_bitIdx_val] using h2
    exact Prod.ext (Fin.ext hl) (Fin.ext hq)
  have hcard_filt : (Finset.univ.filter (fun a : Fin K => P.bitStep a = k ∧ P.bitCoord a = i)).card =
      P.B_nat k.val * P.N_cnt k.val i := by
    rw [hset_ki, Finset.card_image_of_injective _ hinj_ki]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, P.card_filter_shotCoord]
  have hN_pos : (0 : ℝ) < (P.N_cnt k.val i : ℝ) := Nat.cast_pos.mpr (P.hN_cnt k.val i)
  have hterm : ∀ a ∈ Finset.univ.filter (fun a : Fin K => P.bitStep a = k ∧ P.bitCoord a = i),
      (mCoeff P asc ω a) ^ 2 ≤ 4 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2 * (P.N_cnt k.val i : ℝ)) := by
    intro a ha
    have hk : P.bitStep a = k := (Finset.mem_filter.mp ha).2.1
    have hi : P.bitCoord a = i := (Finset.mem_filter.mp ha).2.2
    dsimp only [mCoeff]; rw [hk, hi]
    have hd_sq : (P.d_mult k i) ^ 2 ≤ 4 := by
      have := P.hd_mult_bound k i; rw [abs_le] at this; nlinarith
    have hu_sq : (asc.uBit ω a) ^ 2 ≤ 4 := by
      have := asc.huBit_bounds ω a; nlinarith
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]
    have hnum : (P.d_mult k i) ^ 2 * (asc.uBit ω a) ^ 2 ≤ 16 := by nlinarith [sq_nonneg (P.d_mult k i), sq_nonneg (asc.uBit ω a)]
    have hden_pos : 0 < 2 ^ 2 * (P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2 * (P.N_cnt k.val i : ℝ) := by
      have := P.hu_pos k; have := m_hBk_pos hs_pos hB_r P k; positivity
    calc (P.d_mult k i) ^ 2 * (asc.uBit ω a) ^ 2 /
          (2 ^ 2 * (P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2 * (P.N_cnt k.val i : ℝ))
        ≤ 16 / (2 ^ 2 * (P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2 * (P.N_cnt k.val i : ℝ)) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ = 4 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2 * (P.N_cnt k.val i : ℝ)) := by ring
  calc ∑ a ∈ Finset.univ.filter (fun a : Fin K => P.bitStep a = k ∧ P.bitCoord a = i), (mCoeff P asc ω a) ^ 2
      ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fin K => P.bitStep a = k ∧ P.bitCoord a = i),
          4 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2 * (P.N_cnt k.val i : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ((P.B_nat k.val * P.N_cnt k.val i : ℕ) : ℝ) *
          (4 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2 * (P.N_cnt k.val i : ℝ))) := by
        rw [Finset.sum_const, hcard_filt, nsmul_eq_mul]
    _ = 4 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ)) := by
        push_cast; have := P.hu_pos k; have := m_hBk_pos hs_pos hB_r P k; field_simp [this.ne', hN_pos.ne']
    _ = 4 / ((P.u k) ^ 2 * ((if k.val = 0 then rotStep r γ * B else B : ℕ) : ℝ)) := rfl

private lemma m_hz_eq_W {r g m B : ℕ} {γ : ℝ}
    (hs_pos : 0 < (rotStep r γ : ℝ)) (hB_r : 0 < (B : ℝ))
    (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (ω : asc.Ω_pub) (k : Fin (g * rotStep r γ + 1)) (i : Fin m) (sv : SignVec P.totalBits) :
    mZVal P asc ω k i sv = (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ))) *
      ∑ l : Fin (P.B_nat k.val), mWShot P asc k l i ω sv := by
  let s := rotStep r γ
  let T := g * s
  let K := P.totalBits
  have hn_eq : mNVal P asc ω k i sv =
      (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ))) *
        ∑ l : Fin (P.B_nat k.val), (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
          ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
            signCoord (P.bitIdx k l q) sv * asc.uBit ω (P.bitIdx k l q) := by
    dsimp only [mNVal]
    rw [Finset.mul_sum]
    have hbij : ∑ a ∈ Finset.univ.filter (fun a : Fin K => P.bitStep a = k ∧ P.bitCoord a = i),
          mCoeff P asc ω a * signCoord a sv =
        ∑ lq ∈ (Finset.univ : Finset (Fin (P.B_nat k.val))) ×ˢ
          (Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i)),
          mCoeff P asc ω (P.bitIdx k lq.1 lq.2) * signCoord (P.bitIdx k lq.1 lq.2) sv := by
      have hset : (Finset.univ.filter (fun a : Fin K => P.bitStep a = k ∧ P.bitCoord a = i)) =
          ((Finset.univ : Finset (Fin (P.B_nat k.val))) ×ˢ
            (Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i))).image
            (fun lq => P.bitIdx k lq.1 lq.2) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product]
        constructor
        · rintro ⟨hk, hci⟩
          refine ⟨(Fin.cast (by rw [hk]) (P.bitShot a), Fin.cast (by rw [hk]) (P.bitPos a)), ?_, ?_⟩
          · have hgen : ∀ (k' : Fin (T + 1)) (q' : Fin (P.S_shot k'.val)) (hk' : k' = k),
                P.shotCoord k'.val q' = i → P.shotCoord k.val (Fin.cast (by rw [hk']) q') = i := by
              intro k' q' hk' hq'; subst k'; exact hq'
            exact hgen (P.bitStep a) (P.bitPos a) hk hci
          · conv_rhs => rw [← P.bitIdx_eta a]
            have hgen : ∀ (k' : Fin (T + 1)) (l' : Fin (P.B_nat k'.val)) (q' : Fin (P.S_shot k'.val))
                (hk' : k' = k),
                P.bitIdx k (Fin.cast (by rw [hk']) l') (Fin.cast (by rw [hk']) q') = P.bitIdx k' l' q' := by
              intro k' l' q' hk'; subst k'; rfl
            exact hgen (P.bitStep a) (P.bitShot a) (P.bitPos a) hk
        · rintro ⟨⟨l, q⟩, hq, rfl⟩
          exact ⟨P.bitStep_bitIdx k l q, by rw [P.bitCoord_bitIdx]; exact hq⟩
      rw [hset, Finset.sum_image]
      intro ⟨l₁, q₁⟩ _ ⟨l₂, q₂⟩ _ heq
      have hl : l₁.val = l₂.val := by
        have h1 := congrArg (fun x => (P.bitShot x).val) heq
        simpa only [P.bitShot_bitIdx_val] using h1
      have hq : q₁.val = q₂.val := by
        have h2 := congrArg (fun x => (P.bitPos x).val) heq
        simpa only [P.bitPos_bitIdx_val] using h2
      exact Prod.ext (Fin.ext hl) (Fin.ext hq)
    rw [hbij, Finset.sum_product]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hci : P.shotCoord k.val q = i := (Finset.mem_filter.mp hq).2
    dsimp only [mCoeff]; rw [P.bitStep_bitIdx, P.bitCoord_bitIdx, hci]; ring
  dsimp only [mZVal, mYVal, FeedbackProtocol.yOf, FeedbackProtocol.stepReadout,
    FeedbackProtocol.shotReadoutSum, FeedbackProtocol.hVal, mWShot]
  rw [hn_eq]
  have hBk_ne : (P.B_nat k.val : ℝ) ≠ 0 := (m_hBk_pos hs_pos hB_r P k).ne'
  have hu_ne : P.u k ≠ 0 := (P.hu_pos k).ne'
  have hconst : P.d_mult k i / (2 * P.u k) *
        probExpect (P.shotLaw k (P.yPastOf (mTrOf P asc ω sv) k)) (fun y => P.shotSignSum k.val y i) =
      (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ))) *
        ∑ _l : Fin (P.B_nat k.val),
          probExpect (P.shotLaw k (P.yPastOf (mTrOf P asc ω sv) k)) (fun y => P.shotSignSum k.val y i) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hBk_ne, hu_ne]
  rw [hconst, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun l _ => ?_
  rw [sub_right_comm, ← mul_sub, ← Finset.sum_sub_distrib]

private lemma m_hW_orth {r g m B : ℕ} {γ : ℝ}
    (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val)) (i : Fin m)
    (G : asc.Ω_pub → SignVec P.totalBits → ℝ)
    (hG_meas : letI := asc.instMeas; ∀ sv, Measurable (fun ω => G ω sv))
    (hG_bd : ∀ sv, ∃ C : ℝ, ∀ ω, ‖G ω sv‖ ≤ C)
    (hG : ∀ ω sv ω' sv',
        (∀ b : Fin P.totalBits, b.val < P.stepStart k.val + l.val * P.S_shot k.val →
          asc.uBit ω b = asc.uBit ω' b ∧ sv b = sv' b) →
        asc.decodeHist (P.stepStart k.val + l.val * P.S_shot k.val) (by
          have h1 := P.stepStart_mono k.isLt; rw [P.stepStart_succ] at h1
          have h2 : l.val * P.S_shot k.val ≤ P.stepBits k.val := Nat.mul_le_mul_right _ (Nat.le_of_lt l.isLt)
          dsimp only [FeedbackProtocol.totalBits] at h1 ⊢; omega) ω sv =
        asc.decodeHist (P.stepStart k.val + l.val * P.S_shot k.val) (by
          have h1 := P.stepStart_mono k.isLt; rw [P.stepStart_succ] at h1
          have h2 : l.val * P.S_shot k.val ≤ P.stepBits k.val := Nat.mul_le_mul_right _ (Nat.le_of_lt l.isLt)
          dsimp only [FeedbackProtocol.totalBits] at h1 ⊢; omega) ω' sv' →
        G ω sv = G ω' sv') :
    mExpect asc (fun ω sv => G ω sv * mWShot P asc k l i ω sv) = 0 := by
  let := asc.instMeas; let := asc.hpub
  let K := P.totalBits
  let m₀ := P.stepStart k.val + l.val * P.S_shot k.val
  have hmd : m₀ + P.S_shot k.val ≤ K := by
    have h1 : (l.val + 1) * P.S_shot k.val ≤ P.stepBits k.val := Nat.mul_le_mul_right _ l.isLt
    have h2 : P.stepStart (k.val + 1) ≤ K := P.stepStart_mono k.isLt
    rw [P.stepStart_succ] at h2
    have h3 : (l.val + 1) * P.S_shot k.val = l.val * P.S_shot k.val + P.S_shot k.val := by ring
    dsimp only [m₀]; omega
  let H_part : DepPrefix (BitCellOut P.M_flat) (m₀ + P.S_shot k.val) → ℝ := fun h' =>
    let h_step_k := P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt)
      (depTake (P.stepStart k.val) (by dsimp only [m₀]; omega) h')
    let Q := P.shotLaw k (P.yPastOfPrefix (Nat.le_of_lt k.isLt) h_step_k)
    (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
      (∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
        let yc := depGet (m₀ + q.val) (by omega) h'
        (signVal yc.1 + cellMidpoint (P.M_shot k.val q) (Fin.cast (P.M_flat_bitIdx k l q) yc.2))) -
    probExpect Q (fun y => P.shotSignSum k.val y i)
  let Z_part : asc.Ω_pub → SignVec K → ℝ := fun ω sv =>
    (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
      ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
        signCoord (P.bitIdx k l q) sv * asc.uBit ω (P.bitIdx k l q)
  have hW_split : ∀ ω sv,
      mWShot P asc k l i ω sv = H_part (asc.decodeHist (m₀ + P.S_shot k.val) hmd ω sv) - Z_part ω sv := by
    intro ω sv
    have hy_eq : P.yPastOf (mTrOf P asc ω sv) k = P.yPastOfPrefix (Nat.le_of_lt k.isLt)
        (P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt)
          (depTake (P.stepStart k.val) (by dsimp only [m₀]; omega) (asc.decodeHist (m₀ + P.S_shot k.val) hmd ω sv))) := by
      rw [m_hyPast_prefix P asc k ω sv, asc.decodeHist_take hmd (P.stepStart k.val) (by dsimp only [m₀]; omega) ω sv]
    have hget_eq : ∀ q : Fin (P.S_shot k.val),
        depGet k.val k.isLt (mTrOf P asc ω sv) l q =
          let yc := depGet (m₀ + q.val) (by omega) (asc.decodeHist (m₀ + P.S_shot k.val) hmd ω sv)
          (yc.1, Fin.cast (P.M_flat_bitIdx k l q) yc.2) := fun q => by
      dsimp only [mTrOf, FeedbackProtocol.bitToStepEquiv, Equiv.coe_fn_mk]
      rw [P.depGet_bitToStepPrefix le_rfl k.val k.isLt]
      unfold FeedbackProtocol.extractStepOut; dsimp only
      rw [← asc.decodeHist_take le_rfl (m₀ + P.S_shot k.val) hmd ω sv, depGet_depTake]; rfl
    dsimp only [mWShot, H_part, Z_part]
    rw [hy_eq]; simp_rw [hget_eq, Finset.sum_sub_distrib, mul_sub]; ring
  have hG_int : ∀ sv, Integrable (fun ω => G ω sv) asc.pub := fun sv =>
    m_integrable_of_bd (hG_meas sv) (hG_bd sv)
  have hGH_int : ∀ sv, Integrable (fun ω => G ω sv * H_part (asc.decodeHist (m₀ + P.S_shot k.val) hmd ω sv)) asc.pub := fun sv => by
    refine m_integrable_of_bd ((hG_meas sv).mul (asc.measurable_comp_decodeHist _ hmd sv H_part))
      (m_bd_mul (hG_bd sv) ?_)
    have heq : ∀ ω, H_part (asc.decodeHist (m₀ + P.S_shot k.val) hmd ω sv) =
        H_part (depTake _ hmd (asc.decodeHist K le_rfl ω sv)) :=
      fun ω => by rw [asc.decodeHist_take le_rfl _ hmd ω sv]
    simp_rw [heq]; exact asc.bounded_comp_decodeHist_all fun φ => H_part (depTake _ hmd (φ sv))
  have hGZ_int : ∀ sv, Integrable (fun ω => G ω sv * Z_part ω sv) asc.pub := fun sv =>
    m_integrable_of_bd
      ((hG_meas sv).mul (measurable_const.mul (Finset.measurable_sum _ fun q _ =>
        measurable_const.mul (asc.huBit_meas (P.bitIdx k l q)))))
      (m_bd_mul (hG_bd sv) (m_bd_mul (m_bd_const _)
        (m_bd_finsetSum _ _ fun q _ => m_bd_mul (m_bd_const _) (m_uBit_bd asc (P.bitIdx k l q)))))
  have h1 : mExpect asc (fun ω sv => G ω sv * mWShot P asc k l i ω sv) =
      mExpect asc (fun ω sv => G ω sv * H_part (asc.decodeHist (m₀ + P.S_shot k.val) hmd ω sv)) -
      mExpect asc (fun ω sv => G ω sv * Z_part ω sv) := by
    simp_rw [hW_split, mul_sub]; exact mExpect_sub asc hGH_int hGZ_int
  rw [h1]
  have hH_zero : mExpect asc (fun ω sv => G ω sv * H_part (asc.decodeHist (m₀ + P.S_shot k.val) hmd ω sv)) = 0 := by
    unfold mExpect
    rw [asc.hblock_cond_expect m₀ (P.S_shot k.val) hmd G H_part hG_int hG]
    have htail0 : ∀ h_m : DepPrefix (BitCellOut P.M_flat) m₀,
        depTailExpect P.bitKernel m₀ (P.S_shot k.val) h_m H_part = 0 := by
      intro h_m
      let h_step_k := P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt)
        (depTake (P.stepStart k.val) (Nat.le_add_right _ _) h_m)
      let Q := P.shotLaw k (P.yPastOfPrefix (Nat.le_of_lt k.isLt) h_step_k)
      have hcongr := depTailExpect_congr P.bitKernel m₀ (P.S_shot k.val) h_m
        (F := H_part)
        (G := fun h' =>
          (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
            (∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
              let yc := depGet (m₀ + q.val) (by omega) h'
              (signVal yc.1 + cellMidpoint (P.M_shot k.val q) (Fin.cast (P.M_flat_bitIdx k l q) yc.2))) -
          probExpect Q (fun y => P.shotSignSum k.val y i))
        (fun h' hh' => by
          dsimp only [H_part, Q, h_step_k]
          have ht : depTake (P.stepStart k.val) (by dsimp only [m₀]; omega) h' =
              depTake (P.stepStart k.val) (Nat.le_add_right _ _) h_m := by
            rw [← hh', depTake_depTake]
          rw [ht])
      rw [hcongr]
      have hshot := P.depTailExpect_shot k l h_m (fun s =>
        P.shotReadoutSum k.val s i - probExpect Q (fun y => P.shotSignSum k.val y i))
      dsimp only [FeedbackProtocol.shotReadoutSum] at hshot
      rw [hshot, probExpect_sub, probExpect_const]
      have hread : probExpect (P.oneShotDist k.val Q) (fun s =>
          (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
            ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
              (signVal (s q).1 + cellMidpoint (P.M_shot k.val q) (s q).2)) =
          probExpect Q (fun y => P.shotSignSum k.val y i) := by
        have hsplit : (fun s : P.ShotVal k.val =>
            (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
              ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
                (signVal (s q).1 + cellMidpoint (P.M_shot k.val q) (s q).2)) =
            fun s => P.shotSignSum k.val (fun q => (s q).1) i +
              (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
                ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
                  cellMidpoint (P.M_shot k.val q) (s q).2 := funext fun s => by
          unfold FeedbackProtocol.shotSignSum; rw [Finset.sum_add_distrib, mul_add]
        rw [hsplit, probExpect_add, P.probExpect_oneShotDist_sign k.val Q (fun y => P.shotSignSum k.val y i),
          probExpect_smul]
        have hcell0 : probExpect (P.oneShotDist k.val Q) (fun s =>
            ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
              cellMidpoint (P.M_shot k.val q) (s q).2) = 0 := by
          unfold probExpect
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_eq_zero fun q _ => P.probExpect_oneShotDist_cellMidpoint k.val Q q
        rw [hcell0, mul_zero, add_zero]
      rw [hread, sub_self]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω => ?_)
    exact Finset.sum_eq_zero fun sv _ => by
      change (uniformSigns K sv : ℝ) * (G ω sv * depTailExpect P.bitKernel m₀ (P.S_shot k.val)
        (asc.decodeHist m₀ (by omega) ω sv) H_part) = 0
      rw [htail0, mul_zero, mul_zero]
  have hZ_zero : mExpect asc (fun ω sv => G ω sv * Z_part ω sv) = 0 := by
    unfold mExpect
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only [Z_part]
    simp_rw [mul_left_comm (G ω _), Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun q _ => ?_
    let a : Fin K := P.bitIdx k l q
    have ha_ge : m₀ ≤ a.val := by dsimp only [a, m₀, FeedbackProtocol.bitIdx]; omega
    have hG_inv : ∀ sv : SignVec K, G ω (flipSign a sv) = G ω sv := fun sv =>
      hG ω (flipSign a sv) ω sv
        (fun b hb => ⟨rfl, by unfold flipSign; simp [show b ≠ a by intro h; subst h; omega]⟩)
        (asc.hdecode_causal m₀ (by omega) ω a ha_ge sv)
    have hneg : ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
          ((1 / Real.sqrt (P.N_cnt k.val i : ℝ)) * (G ω sv * (signCoord a sv * asc.uBit ω a))) =
        - ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
          ((1 / Real.sqrt (P.N_cnt k.val i : ℝ)) * (G ω sv * (signCoord a sv * asc.uBit ω a))) := by
      conv_lhs => rw [← Equiv.sum_comp (flipSignEquiv a)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun sv _ => ?_
      have hu : (uniformSigns K (flipSign a sv) : ℝ) = (uniformSigns K sv : ℝ) := rfl
      have hs : signCoord a (flipSign a sv) = -signCoord a sv := by
        unfold signCoord flipSign; simp; cases sv a <;> simp [signVal]
      change (uniformSigns K (flipSign a sv) : ℝ) *
          ((1 / Real.sqrt (P.N_cnt k.val i : ℝ)) * (G ω (flipSign a sv) * (signCoord a (flipSign a sv) * asc.uBit ω a))) = _
      rw [hu, hG_inv sv, hs]; ring
    linarith
  rw [hH_zero, hZ_zero, sub_zero]

private lemma m_hz_orth {r g m B : ℕ} {γ : ℝ}
    (hs_pos : 0 < (rotStep r γ : ℝ)) (hB_r : 0 < (B : ℝ))
    (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k₁ k₂ : Fin (g * rotStep r γ + 1)) (hne : k₁ ≠ k₂) (i : Fin m) :
    mExpect asc (fun ω sv => mZVal P asc ω k₁ i sv * mZVal P asc ω k₂ i sv) = 0 := by
  let := asc.instMeas; let := asc.hpub
  let s := rotStep r γ
  let T := g * s
  let K := P.totalBits
  have hlt : ∀ k₁ k₂ : Fin (T + 1), k₁ < k₂ → ∀ i : Fin m,
      mExpect asc (fun ω sv => mZVal P asc ω k₁ i sv * mZVal P asc ω k₂ i sv) = 0 := by
    intro k₁ k₂ hk12 i
    have hsum : (fun ω sv => mZVal P asc ω k₁ i sv * mZVal P asc ω k₂ i sv) =
        fun ω sv => ∑ l : Fin (P.B_nat k₂.val),
          (mZVal P asc ω k₁ i sv * (P.d_mult k₂ i / (2 * P.u k₂ * (P.B_nat k₂.val : ℝ)))) *
            mWShot P asc k₂ l i ω sv := funext fun ω => funext fun sv => by
      rw [m_hz_eq_W hs_pos hB_r P asc ω k₂ i sv, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hsum, mExpect_finsetSum asc Finset.univ
      (fun l ω sv => (mZVal P asc ω k₁ i sv * (P.d_mult k₂ i / (2 * P.u k₂ * (P.B_nat k₂.val : ℝ)))) *
        mWShot P asc k₂ l i ω sv)
      (fun l _ sv =>
        m_integrable_of_bd (((m_mZVal_meas P asc k₁ i sv).mul_const _).mul (m_mWShot_meas P asc k₂ l i sv))
          (m_bd_mul (m_bd_mul (m_mZVal_bd P asc k₁ i sv) (m_bd_const _)) (m_mWShot_bd P asc k₂ l i sv)))]
    refine Finset.sum_eq_zero fun l _ => ?_
    refine m_hW_orth P asc k₂ l i
      (fun ω sv => mZVal P asc ω k₁ i sv * (P.d_mult k₂ i / (2 * P.u k₂ * (P.B_nat k₂.val : ℝ))))
      (fun sv => (m_mZVal_meas P asc k₁ i sv).mul_const _)
      (fun sv => m_bd_mul (m_mZVal_bd P asc k₁ i sv) (m_bd_const _)) ?_
    intro ω sv ω' sv' hagree hhist
    congr 1
    have hle_K : P.stepStart k₂.val + l.val * P.S_shot k₂.val ≤ K := by
      have h1 := P.stepStart_mono k₂.isLt; rw [P.stepStart_succ] at h1
      have h2 : l.val * P.S_shot k₂.val ≤ P.stepBits k₂.val := Nat.mul_le_mul_right _ (Nat.le_of_lt l.isLt)
      dsimp only [K, T, s, FeedbackProtocol.totalBits] at h1 ⊢; omega
    have hk1_le : P.stepStart (k₁.val + 1) ≤ P.stepStart k₂.val + l.val * P.S_shot k₂.val :=
      le_trans (P.stepStart_mono hk12) (Nat.le_add_right _ _)
    have htake1 : asc.decodeHist (P.stepStart (k₁.val + 1)) (P.stepStart_mono k₁.isLt) ω sv =
        asc.decodeHist (P.stepStart (k₁.val + 1)) (P.stepStart_mono k₁.isLt) ω' sv' := by
      rw [← asc.decodeHist_take hle_K (P.stepStart (k₁.val + 1)) hk1_le ω sv,
        ← asc.decodeHist_take hle_K (P.stepStart (k₁.val + 1)) hk1_le ω' sv', hhist]
    have htake0 : asc.decodeHist (P.stepStart k₁.val) (P.stepStart_mono (Nat.le_of_lt k₁.isLt)) ω sv =
        asc.decodeHist (P.stepStart k₁.val) (P.stepStart_mono (Nat.le_of_lt k₁.isLt)) ω' sv' := by
      rw [← asc.decodeHist_take (P.stepStart_mono k₁.isLt) (P.stepStart k₁.val) (P.stepStart_mono (Nat.le_succ k₁.val)) ω sv,
        ← asc.decodeHist_take (P.stepStart_mono k₁.isLt) (P.stepStart k₁.val) (P.stepStart_mono (Nat.le_succ k₁.val)) ω' sv', htake1]
    have hy_eq : mYVal P asc ω k₁ i sv = mYVal P asc ω' k₁ i sv' := by
      dsimp only [mYVal]; rw [m_hyOf_prefix P asc k₁ ω sv i, m_hyOf_prefix P asc k₁ ω' sv' i, htake1]
    have hh_eq : P.hVal k₁ (P.yPastOf (mTrOf P asc ω sv) k₁) i = P.hVal k₁ (P.yPastOf (mTrOf P asc ω' sv') k₁) i := by
      rw [m_hyPast_prefix P asc k₁ ω sv, m_hyPast_prefix P asc k₁ ω' sv', htake0]
    have hn_eq : mNVal P asc ω k₁ i sv = mNVal P asc ω' k₁ i sv' := by
      dsimp only [mNVal]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hstep_a : P.bitStep a = k₁ := (Finset.mem_filter.mp ha).2.1
      have ha_lt : a.val < P.stepStart k₂.val + l.val * P.S_shot k₂.val := by
        have := (P.bitStep_spec a).2; rw [hstep_a] at this; omega
      have h := hagree a ha_lt
      dsimp only [mCoeff, signCoord]; rw [h.1, h.2]
    dsimp only [mZVal]; rw [hy_eq, hh_eq, hn_eq]
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt k₁ k₂ h i
  · rw [show (fun ω sv => mZVal P asc ω k₁ i sv * mZVal P asc ω k₂ i sv) =
        fun ω sv => mZVal P asc ω k₂ i sv * mZVal P asc ω k₁ i sv from funext fun _ => funext fun _ => mul_comm _ _]
    exact hlt k₂ k₁ h i

private lemma m_hmu_sq_le {r g m B : ℕ} {γ : ℝ}
    (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val))
    (q : Fin (P.S_shot k.val)) (c : ℝ) :
    let μ_at : Fin (P.S_shot k.val) → asc.Ω_pub → SignVec P.totalBits → ℝ := fun q ω sv =>
      P.muFlat (P.bitIdx k l q).val (asc.decodeHist (P.bitIdx k l q).val (Nat.le_of_lt (P.bitIdx k l q).isLt) ω sv)
    mExpect asc (fun ω sv => (μ_at q ω sv - c) ^ 2) ≤
      probExpect P.stepLaw (fun h =>
        let Q := P.shotLaw k (P.yPastOf h k)
        probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - c) ^ 2)) := by
  let := asc.instMeas; let := asc.hpub
  let s := rotStep r γ
  let T := g * s
  let K := P.totalBits
  let m₀ := P.stepStart k.val + l.val * P.S_shot k.val
  have hmd : m₀ + P.S_shot k.val ≤ K := by
    have h1 : (l.val + 1) * P.S_shot k.val ≤ P.stepBits k.val := Nat.mul_le_mul_right _ l.isLt
    have h2 : P.stepStart (k.val + 1) ≤ K := P.stepStart_mono k.isLt
    rw [P.stepStart_succ] at h2
    have h3 : (l.val + 1) * P.S_shot k.val = l.val * P.S_shot k.val + P.S_shot k.val := by ring
    dsimp only [m₀]; omega
  intro μ_at
  let a := P.bitIdx k l q
  have ha_le : a.val ≤ m₀ + P.S_shot k.val := by dsimp only [a, m₀, FeedbackProtocol.bitIdx]; omega
  let F_q : DepPrefix (BitCellOut P.M_flat) (m₀ + P.S_shot k.val) → ℝ :=
    fun h' => (P.muFlat a.val (depTake a.val ha_le h') - c) ^ 2
  have h1 : mExpect asc (fun ω sv => (μ_at q ω sv - c) ^ 2) =
      mExpect asc (fun ω sv => (1 : ℝ) * F_q (asc.decodeHist (m₀ + P.S_shot k.val) hmd ω sv)) := by
    congr 1; funext ω sv; rw [one_mul]; dsimp only [μ_at, F_q]
    rw [asc.decodeHist_take hmd a.val ha_le ω sv]
  rw [h1]
  have hblock : mExpect asc (fun ω sv => (1 : ℝ) * F_q (asc.decodeHist (m₀ + P.S_shot k.val) hmd ω sv)) =
      mExpect asc (fun ω sv => (1 : ℝ) * depTailExpect P.bitKernel m₀ (P.S_shot k.val)
        (asc.decodeHist m₀ (by omega) ω sv) F_q) :=
    asc.hblock_cond_expect m₀ (P.S_shot k.val) hmd (fun _ _ => 1) F_q
      (fun _ => integrable_const 1) (fun _ _ _ _ _ _ => rfl)
  rw [hblock]
  have htail : ∀ h_m : DepPrefix (BitCellOut P.M_flat) m₀,
      let h_step_k := P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt)
        (depTake (P.stepStart k.val) (Nat.le_add_right _ _) h_m)
      let Q := P.shotLaw k (P.yPastOfPrefix (Nat.le_of_lt k.isLt) h_step_k)
      depTailExpect P.bitKernel m₀ (P.S_shot k.val) h_m F_q ≤
      probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - c) ^ 2) := by
    intro h_m h_step_k Q
    have hcongr := depTailExpect_congr P.bitKernel m₀ (P.S_shot k.val) h_m
      (F := F_q)
      (G := fun h' => (signPrefMean Q q.isLt (fun t : Fin q.val => (depGet (m₀ + t.val) (by omega) h').1) - c) ^ 2)
      (fun h' hh' => by
        dsimp only [F_q]
        congr 2; unfold FeedbackProtocol.muFlat
        simp only [a.isLt, ↓reduceDIte]
        have hstep_eq : P.bitStep a = k := P.bitStep_bitIdx k l q
        have hshot_eq : (P.bitShot a).val = l.val := P.bitShot_bitIdx_val k l q
        have hpos_eq : (P.bitPos a).val = q.val := P.bitPos_bitIdx_val k l q
        have hgen : ∀ (k' : Fin (T + 1)) (l' : Fin (P.B_nat k'.val)) (q' : Fin (P.S_shot k'.val))
            (hk'_le : P.stepStart k'.val ≤ a.val)
            (ht_lt : ∀ t : Fin q'.val, P.stepStart k'.val + l'.val * P.S_shot k'.val + t.val < a.val),
            k' = k → l'.val = l.val → q'.val = q.val →
            signPrefMean
              (P.shotLaw k' (P.yPastOfPrefix (Nat.le_of_lt k'.isLt)
                (P.bitToStepPrefix k'.val (Nat.le_of_lt k'.isLt)
                  (depTake (P.stepStart k'.val) hk'_le (depTake a.val ha_le h')))))
              q'.isLt
              (fun t : Fin q'.val => (depGet (P.stepStart k'.val + l'.val * P.S_shot k'.val + t.val) (ht_lt t)
                (depTake a.val ha_le h')).1) =
            signPrefMean Q q.isLt (fun t : Fin q.val => (depGet (m₀ + t.val) (by omega) h').1) := by
          intro k' l' q' hk'_le ht_lt hk' hl' hq'
          subst k'
          have hl_fin : l' = l := Fin.ext hl'
          have hq_fin : q' = q := Fin.ext hq'
          subst l'; subst q'
          have hhist_eq : P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt)
              (depTake (P.stepStart k.val) hk'_le (depTake a.val ha_le h')) = h_step_k := by
            dsimp only [h_step_k]; rw [depTake_depTake, ← hh', depTake_depTake]
          have hpre_eq : (fun t : Fin q.val => (depGet (P.stepStart k.val + l.val * P.S_shot k.val + t.val) (ht_lt t)
              (depTake a.val ha_le h')).1) =
              (fun t : Fin q.val => (depGet (m₀ + t.val) (by omega) h').1) := by
            funext t; rw [depGet_depTake]
          rw [hhist_eq, hpre_eq]
        exact hgen (P.bitStep a) (P.bitShot a) (P.bitPos a) _ _ hstep_eq hshot_eq hpos_eq)
    rw [hcongr]
    have hshot := P.depTailExpect_shot k l h_m (fun s =>
      (signPrefMean Q q.isLt (fun t : Fin q.val => (s ⟨t.val, by omega⟩).1) - c) ^ 2)
    rw [hshot, P.probExpect_oneShotDist_sign k.val Q
      (fun y => (signPrefMean Q q.isLt (fun t : Fin q.val => y ⟨t.val, by omega⟩) - c) ^ 2)]
    exact signPrefMean_sq_le_signFullMean Q q c
  have hL_int : ∀ sv, Integrable (fun ω => (1 : ℝ) * depTailExpect P.bitKernel m₀ (P.S_shot k.val)
      (asc.decodeHist m₀ (by omega) ω sv) F_q) asc.pub := fun sv => by
    have heq : (fun ω => (1 : ℝ) * depTailExpect P.bitKernel m₀ (P.S_shot k.val)
          (asc.decodeHist m₀ (by omega) ω sv) F_q) =
        fun ω => depTailExpect P.bitKernel m₀ (P.S_shot k.val)
          (depTake m₀ (by omega) (asc.decodeHist K le_rfl ω sv)) F_q :=
      funext fun ω => by rw [one_mul, asc.decodeHist_take le_rfl m₀ (by omega) ω sv]
    rw [heq]
    exact asc.integrable_comp_decodeHist_all (fun φ =>
      depTailExpect P.bitKernel m₀ (P.S_shot k.val) (depTake m₀ (by omega) (φ sv)) F_q)
  have hR_int : ∀ sv, Integrable (fun ω =>
      let h_step_k := P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt)
        (depTake (P.stepStart k.val) (Nat.le_add_right _ _) (asc.decodeHist m₀ (by omega) ω sv))
      let Q := P.shotLaw k (P.yPastOfPrefix (Nat.le_of_lt k.isLt) h_step_k)
      probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - c) ^ 2)) asc.pub := fun sv => by
    have heq : (fun ω =>
        let h_step_k := P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt)
          (depTake (P.stepStart k.val) (Nat.le_add_right _ _) (asc.decodeHist m₀ (by omega) ω sv))
        let Q := P.shotLaw k (P.yPastOfPrefix (Nat.le_of_lt k.isLt) h_step_k)
        probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - c) ^ 2)) =
      fun ω =>
        let Q := P.shotLaw k (P.yPastOf (P.bitToStepEquiv (asc.decodeHist K le_rfl ω sv)) k)
        probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - c) ^ 2) :=
      funext fun ω => by
        rw [m_hyPast_prefix P asc k ω sv, asc.decodeHist_take (by omega) (P.stepStart k.val) (Nat.le_add_right _ _) ω sv]
    rw [heq]
    exact asc.integrable_comp_decodeHist_all (fun φ =>
      let Q := P.shotLaw k (P.yPastOf (P.bitToStepEquiv (φ sv)) k)
      probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - c) ^ 2))
  calc mExpect asc (fun ω sv => 1 * depTailExpect P.bitKernel m₀ (P.S_shot k.val)
          (asc.decodeHist m₀ (by omega) ω sv) F_q)
      ≤ mExpect asc (fun ω sv =>
          let h_step_k := P.bitToStepPrefix k.val (Nat.le_of_lt k.isLt)
            (depTake (P.stepStart k.val) (Nat.le_add_right _ _) (asc.decodeHist m₀ (by omega) ω sv))
          let Q := P.shotLaw k (P.yPastOfPrefix (Nat.le_of_lt k.isLt) h_step_k)
          probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - c) ^ 2)) :=
        mExpect_mono asc hL_int hR_int fun ω sv => by rw [one_mul]; exact htail _
    _ = mExpect asc (fun ω sv =>
          let Q := P.shotLaw k (P.yPastOf (mTrOf P asc ω sv) k)
          probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - c) ^ 2)) := by
        congr 1; funext ω sv
        rw [m_hyPast_prefix P asc k ω sv, asc.decodeHist_take (by omega) (P.stepStart k.val) (Nat.le_add_right _ _) ω sv]
    _ = probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - c) ^ 2)) :=
        m_hlaw_tr P asc (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - c) ^ 2))

private def mMuAt {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val))
    (q : Fin (P.S_shot k.val)) (ω : asc.Ω_pub) (sv : SignVec P.totalBits) : ℝ :=
  P.muFlat (P.bitIdx k l q).val
    (asc.decodeHist (P.bitIdx k l q).val (Nat.le_of_lt (P.bitIdx k l q).isLt) ω sv)

private def mYAt {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val))
    (q : Fin (P.S_shot k.val)) (ω : asc.Ω_pub) (sv : SignVec P.totalBits) : ℝ :=
  signVal (asc.decodeHist ((P.bitIdx k l q).val + 1) (P.bitIdx k l q).isLt ω sv).2.1

private def mD'At {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val))
    (q : Fin (P.S_shot k.val)) (ω : asc.Ω_pub) (sv : SignVec P.totalBits) : ℝ :=
  asc.decodeD' (P.bitIdx k l q) ω sv

private def mErrAt {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val))
    (q : Fin (P.S_shot k.val)) (ω : asc.Ω_pub) (sv : SignVec P.totalBits) : ℝ :=
  cellMidpoint (P.M_flat (P.bitIdx k l q).val)
    (asc.decodeHist ((P.bitIdx k l q).val + 1) (P.bitIdx k l q).isLt ω sv).2.2 -
  mD'At P asc k l q ω sv

private def mA1 {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val))
    (d' : Fin (P.S_shot k.val) → ℝ) (i : Fin m)
    (ω : asc.Ω_pub) (sv : SignVec P.totalBits) : ℝ :=
  (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
    ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
      (mMuAt P asc k l q ω sv - d' q)

private def mA2 {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val)) (i : Fin m)
    (ω : asc.Ω_pub) (sv : SignVec P.totalBits) : ℝ :=
  (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
    ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
      (-mMuAt P asc k l q ω sv * mYAt P asc k l q ω sv * mD'At P asc k l q ω sv)

private def mA3 {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val)) (i : Fin m)
    (ω : asc.Ω_pub) (sv : SignVec P.totalBits) : ℝ :=
  (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) *
    ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
      mErrAt P asc k l q ω sv

private lemma m_mMuAt_meas {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val))
    (q : Fin (P.S_shot k.val)) (sv : SignVec P.totalBits) :
    letI := asc.instMeas
    Measurable (fun ω => mMuAt P asc k l q ω sv) :=
  asc.measurable_comp_decodeHist (P.bitIdx k l q).val (Nat.le_of_lt (P.bitIdx k l q).isLt) sv
    (fun h => P.muFlat (P.bitIdx k l q).val h)

private lemma m_mMuAt_bd {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val))
    (q : Fin (P.S_shot k.val)) (sv : SignVec P.totalBits) :
    ∃ C : ℝ, ∀ ω, ‖mMuAt P asc k l q ω sv‖ ≤ C :=
  ⟨1, fun ω => by rw [Real.norm_eq_abs, abs_le]; exact P.hmuFlat _ _⟩

private lemma m_mYAt_meas {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val))
    (q : Fin (P.S_shot k.val)) (sv : SignVec P.totalBits) :
    letI := asc.instMeas
    Measurable (fun ω => mYAt P asc k l q ω sv) :=
  asc.measurable_comp_decodeHist ((P.bitIdx k l q).val + 1) (P.bitIdx k l q).isLt sv
    (fun h => signVal h.2.1)

private lemma m_mYAt_bd {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val))
    (q : Fin (P.S_shot k.val)) (sv : SignVec P.totalBits) :
    ∃ C : ℝ, ∀ ω, ‖mYAt P asc k l q ω sv‖ ≤ C :=
  ⟨1, fun ω => by
    dsimp only [mYAt]
    cases (asc.decodeHist ((P.bitIdx k l q).val + 1) (P.bitIdx k l q).isLt ω sv).2.1 <;> simp [signVal]⟩

private lemma m_mA1_sq_int {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val))
    (d' : Fin (P.S_shot k.val) → ℝ) (i : Fin m) (sv : SignVec P.totalBits) :
    letI := asc.instMeas
    Integrable (fun ω => (mA1 P asc k l d' i ω sv) ^ 2) asc.pub := by
  let := asc.instMeas; let := asc.hpub
  refine m_integrable_of_bd
    ((measurable_const.mul (Finset.measurable_sum _ fun q _ => (m_mMuAt_meas P asc k l q sv).sub measurable_const)).pow_const 2)
    (m_bd_sq (m_bd_mul (m_bd_const _) (m_bd_finsetSum _ _ fun q _ => m_bd_sub (m_mMuAt_bd P asc k l q sv) (m_bd_const _))))

private lemma m_mA2_sq_int {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val))
    (i : Fin m) (sv : SignVec P.totalBits) :
    letI := asc.instMeas
    Integrable (fun ω => (mA2 P asc k l i ω sv) ^ 2) asc.pub := by
  let := asc.instMeas; let := asc.hpub
  refine m_integrable_of_bd
    ((measurable_const.mul (Finset.measurable_sum _ fun q _ =>
      (((m_mMuAt_meas P asc k l q sv).neg).mul (m_mYAt_meas P asc k l q sv)).mul
        (asc.hdecodeD'_meas (P.bitIdx k l q) sv))).pow_const 2)
    (m_bd_sq (m_bd_mul (m_bd_const _) (m_bd_finsetSum _ _ fun q _ =>
      m_bd_mul (m_bd_mul ⟨1, fun ω => by rw [norm_neg, Real.norm_eq_abs, abs_le]; exact P.hmuFlat _ _⟩
        (m_mYAt_bd P asc k l q sv)) (m_decodeD'_bd asc (P.bitIdx k l q) sv))))

private lemma m_mA3_sq_int {r g m B : ℕ} {γ : ℝ} (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val))
    (i : Fin m) (sv : SignVec P.totalBits) :
    letI := asc.instMeas
    Integrable (fun ω => (mA3 P asc k l i ω sv) ^ 2) asc.pub := by
  let := asc.instMeas; let := asc.hpub
  refine m_integrable_of_bd
    ((measurable_const.mul (Finset.measurable_sum _ fun q _ =>
      (asc.measurable_comp_decodeHist ((P.bitIdx k l q).val + 1) (P.bitIdx k l q).isLt sv
        (fun h => cellMidpoint (P.M_flat (P.bitIdx k l q).val) h.2.2)).sub
        (asc.hdecodeD'_meas (P.bitIdx k l q) sv))).pow_const 2)
    (m_bd_sq (m_bd_mul (m_bd_const _) (m_bd_finsetSum _ _ fun q _ =>
      ⟨1 / (P.M_flat (P.bitIdx k l q).val : ℝ), fun ω => by
        rw [Real.norm_eq_abs]; exact asc.hdecode_round_err (P.bitIdx k l q) ω sv⟩)))

private lemma m_hcoord_A1_le {r g m B : ℕ} {γ : ℝ}
    (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val))
    (d' : Fin (P.S_shot k.val) → ℝ) (i : Fin m) :
    mExpect asc (fun ω sv => (mA1 P asc k l d' i ω sv) ^ 2) ≤
      probExpect P.stepLaw (fun h =>
        let Q := P.shotLaw k (P.yPastOf h k)
        ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
          probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - d' q) ^ 2)) := by
  let := asc.instMeas; let := asc.hpub
  let S_i := Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i)
  have hS_i_card : S_i.card = P.N_cnt k.val i := P.card_filter_shotCoord k.val i
  have hN_pos : (0 : ℝ) < (P.N_cnt k.val i : ℝ) := Nat.cast_pos.mpr (P.hN_cnt k.val i)
  have hμc_int : ∀ q sv, Integrable (fun ω => (mMuAt P asc k l q ω sv - d' q) ^ 2) asc.pub := fun q sv =>
    m_integrable_of_bd (((m_mMuAt_meas P asc k l q sv).sub measurable_const).pow_const 2)
      (m_bd_sq (m_bd_sub (m_mMuAt_bd P asc k l q sv) (m_bd_const _)))
  have hpt : ∀ ω sv, (mA1 P asc k l d' i ω sv) ^ 2 ≤ ∑ q ∈ S_i, (mMuAt P asc k l q ω sv - d' q) ^ 2 := fun ω sv => by
    dsimp only [mA1]
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hN_pos.le]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_i (fun _ => (1 : ℝ)) (fun q => mMuAt P asc k l q ω sv - d' q)
    simp only [one_mul, one_pow, Finset.sum_const, hS_i_card, nsmul_eq_mul, mul_one] at hcs
    rw [inv_mul_le_iff₀ hN_pos]; exact hcs
  calc mExpect asc (fun ω sv => (mA1 P asc k l d' i ω sv) ^ 2)
      ≤ mExpect asc (fun ω sv => ∑ q ∈ S_i, (mMuAt P asc k l q ω sv - d' q) ^ 2) :=
        mExpect_mono asc (m_mA1_sq_int P asc k l d' i) (fun sv => integrable_finsetSum S_i fun q _ => hμc_int q sv) hpt
    _ = ∑ q ∈ S_i, mExpect asc (fun ω sv => (mMuAt P asc k l q ω sv - d' q) ^ 2) :=
        mExpect_finsetSum asc S_i (fun q ω sv => (mMuAt P asc k l q ω sv - d' q) ^ 2) fun q _ sv => hμc_int q sv
    _ ≤ ∑ q ∈ S_i, probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - d' q) ^ 2)) :=
        Finset.sum_le_sum fun q _ => m_hmu_sq_le P asc k l q (d' q)
    _ = probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          ∑ q ∈ S_i, probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - d' q) ^ 2)) := by
        unfold probExpect; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]

private lemma m_hcoord_A2_le {r g m B : ℕ} {γ : ℝ}
    (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val)) (i : Fin m) :
    mExpect asc (fun ω sv => (mA2 P asc k l i ω sv) ^ 2) ≤
      probExpect P.stepLaw (fun h =>
        let Q := P.shotLaw k (P.yPastOf h k)
        ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
          probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1)) ^ 2 / (P.N_cnt k.val i : ℝ))) := by
  let := asc.instMeas; let := asc.hpub
  let S_i := Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i)
  have hN_pos : (0 : ℝ) < (P.N_cnt k.val i : ℝ) := Nat.cast_pos.mpr (P.hN_cnt k.val i)
  have hA2_term_meas : ∀ q sv, Measurable (fun ω => -mMuAt P asc k l q ω sv * mYAt P asc k l q ω sv * mD'At P asc k l q ω sv) :=
    fun q sv => (((m_mMuAt_meas P asc k l q sv).neg).mul (m_mYAt_meas P asc k l q sv)).mul (asc.hdecodeD'_meas (P.bitIdx k l q) sv)
  have hA2_term_bd : ∀ q sv, ∃ C : ℝ, ∀ ω, ‖-mMuAt P asc k l q ω sv * mYAt P asc k l q ω sv * mD'At P asc k l q ω sv‖ ≤ C :=
    fun q sv => m_bd_mul (m_bd_mul ⟨1, fun ω => by rw [norm_neg, Real.norm_eq_abs, abs_le]; exact P.hmuFlat _ _⟩
      (m_mYAt_bd P asc k l q sv)) (m_decodeD'_bd asc (P.bitIdx k l q) sv)
  have hcross : ∀ q₁ q₂ : Fin (P.S_shot k.val), q₁ < q₂ →
      mExpect asc (fun ω sv =>
        (-mMuAt P asc k l q₁ ω sv * mYAt P asc k l q₁ ω sv * mD'At P asc k l q₁ ω sv) *
        (-mMuAt P asc k l q₂ ω sv * mYAt P asc k l q₂ ω sv * mD'At P asc k l q₂ ω sv)) = 0 := by
    intro q₁ q₂ hq12
    let a₁ := P.bitIdx k l q₁
    let a₂ := P.bitIdx k l q₂
    have ha12 : a₁.val < a₂.val := by dsimp only [a₁, a₂, FeedbackProtocol.bitIdx]; omega
    have hrew : (fun ω sv =>
        (-mMuAt P asc k l q₁ ω sv * mYAt P asc k l q₁ ω sv * mD'At P asc k l q₁ ω sv) *
        (-mMuAt P asc k l q₂ ω sv * mYAt P asc k l q₂ ω sv * mD'At P asc k l q₂ ω sv)) =
        fun ω sv => ((-mMuAt P asc k l q₁ ω sv * mYAt P asc k l q₁ ω sv * mD'At P asc k l q₁ ω sv) *
          (-mMuAt P asc k l q₂ ω sv * mYAt P asc k l q₂ ω sv)) * asc.decodeD' a₂ ω sv :=
      funext fun _ => funext fun _ => by dsimp only [mD'At, a₂]; ring
    rw [hrew]; unfold mExpect
    refine asc.hD'_orth_past a₂
      (fun ω sv => (-mMuAt P asc k l q₁ ω sv * mYAt P asc k l q₁ ω sv * mD'At P asc k l q₁ ω sv) *
        (-mMuAt P asc k l q₂ ω sv * mYAt P asc k l q₂ ω sv))
      (fun sv => m_integrable_of_bd
        ((hA2_term_meas q₁ sv).mul (((m_mMuAt_meas P asc k l q₂ sv).neg).mul (m_mYAt_meas P asc k l q₂ sv)))
        (m_bd_mul (hA2_term_bd q₁ sv)
          (m_bd_mul ⟨1, fun ω => by rw [norm_neg, Real.norm_eq_abs, abs_le]; exact P.hmuFlat _ _⟩ (m_mYAt_bd P asc k l q₂ sv))))
      fun ω sv ω' sv' hagree hhist hy2 => ?_
    have h1 := hagree a₁ ha12
    have ht1 : asc.decodeHist a₁.val (Nat.le_of_lt a₁.isLt) ω sv =
        asc.decodeHist a₁.val (Nat.le_of_lt a₁.isLt) ω' sv' := by
      rw [← asc.decodeHist_take (Nat.le_of_lt a₂.isLt) a₁.val (Nat.le_of_lt ha12) ω sv,
        ← asc.decodeHist_take (Nat.le_of_lt a₂.isLt) a₁.val (Nat.le_of_lt ha12) ω' sv', hhist]
    have ht1s : asc.decodeHist (a₁.val + 1) a₁.isLt ω sv =
        asc.decodeHist (a₁.val + 1) a₁.isLt ω' sv' := by
      rw [← asc.decodeHist_take (Nat.le_of_lt a₂.isLt) (a₁.val + 1) ha12 ω sv,
        ← asc.decodeHist_take (Nat.le_of_lt a₂.isLt) (a₁.val + 1) ha12 ω' sv', hhist]
    dsimp only [mMuAt, mYAt, mD'At]
    rw [ht1, ht1s, h1.2.2, hhist, hy2]
  have hA2_prod_int : ∀ q₁ q₂ sv, Integrable (fun ω =>
      (-mMuAt P asc k l q₁ ω sv * mYAt P asc k l q₁ ω sv * mD'At P asc k l q₁ ω sv) *
      (-mMuAt P asc k l q₂ ω sv * mYAt P asc k l q₂ ω sv * mD'At P asc k l q₂ ω sv)) asc.pub := fun q₁ q₂ sv =>
    m_integrable_of_bd ((hA2_term_meas q₁ sv).mul (hA2_term_meas q₂ sv))
      (m_bd_mul (hA2_term_bd q₁ sv) (hA2_term_bd q₂ sv))
  have hA2_orth : mExpect asc (fun ω sv => (mA2 P asc k l i ω sv) ^ 2) =
      (1 / (P.N_cnt k.val i : ℝ)) * ∑ q ∈ S_i,
        mExpect asc (fun ω sv => (-mMuAt P asc k l q ω sv * mYAt P asc k l q ω sv * mD'At P asc k l q ω sv) ^ 2) := by
    have hexp : (fun ω sv => (mA2 P asc k l i ω sv) ^ 2) = fun ω sv => (1 / (P.N_cnt k.val i : ℝ)) *
        ∑ q₁ ∈ S_i, ∑ q₂ ∈ S_i,
          (-mMuAt P asc k l q₁ ω sv * mYAt P asc k l q₁ ω sv * mD'At P asc k l q₁ ω sv) *
          (-mMuAt P asc k l q₂ ω sv * mYAt P asc k l q₂ ω sv * mD'At P asc k l q₂ ω sv) := funext fun ω => funext fun sv => by
      dsimp only [mA2]
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hN_pos.le, ← one_div, sq, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun q₁ _ => Finset.mul_sum _ _ _
    rw [hexp, mExpect_smul]; congr 1
    rw [mExpect_finsetSum asc S_i
      (fun q₁ ω sv => ∑ q₂ ∈ S_i,
        (-mMuAt P asc k l q₁ ω sv * mYAt P asc k l q₁ ω sv * mD'At P asc k l q₁ ω sv) *
        (-mMuAt P asc k l q₂ ω sv * mYAt P asc k l q₂ ω sv * mD'At P asc k l q₂ ω sv))
      (fun q₁ _ sv => integrable_finsetSum S_i fun q₂ _ => hA2_prod_int q₁ q₂ sv)]
    refine Finset.sum_congr rfl fun q₁ hq1 => ?_
    rw [mExpect_finsetSum asc S_i
      (fun q₂ ω sv =>
        (-mMuAt P asc k l q₁ ω sv * mYAt P asc k l q₁ ω sv * mD'At P asc k l q₁ ω sv) *
        (-mMuAt P asc k l q₂ ω sv * mYAt P asc k l q₂ ω sv * mD'At P asc k l q₂ ω sv))
      (fun q₂ _ sv => hA2_prod_int q₁ q₂ sv), Finset.sum_eq_single q₁]
    · congr 1; funext ω sv; ring
    · intro q₂ _ hne
      rcases lt_or_gt_of_ne hne with h | h
      · rw [show (fun ω sv => (-mMuAt P asc k l q₁ ω sv * mYAt P asc k l q₁ ω sv * mD'At P asc k l q₁ ω sv) *
            (-mMuAt P asc k l q₂ ω sv * mYAt P asc k l q₂ ω sv * mD'At P asc k l q₂ ω sv)) =
          fun ω sv => (-mMuAt P asc k l q₂ ω sv * mYAt P asc k l q₂ ω sv * mD'At P asc k l q₂ ω sv) *
            (-mMuAt P asc k l q₁ ω sv * mYAt P asc k l q₁ ω sv * mD'At P asc k l q₁ ω sv) from funext fun _ => funext fun _ => mul_comm _ _]
        exact hcross q₂ q₁ h
      · exact hcross q₁ q₂ h
    · intro hnot; exact absurd hq1 hnot
  rw [hA2_orth]
  have hdiag : ∀ q ∈ S_i,
      mExpect asc (fun ω sv => (-mMuAt P asc k l q ω sv * mYAt P asc k l q ω sv * mD'At P asc k l q ω sv) ^ 2) ≤
      probExpect P.stepLaw (fun h =>
        let Q := P.shotLaw k (P.yPastOf h k)
        probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1)) ^ 2)) := by
    intro q _
    have hpt : ∀ ω sv, (-mMuAt P asc k l q ω sv * mYAt P asc k l q ω sv * mD'At P asc k l q ω sv) ^ 2 ≤
        (mMuAt P asc k l q ω sv - 0) ^ 2 := fun ω sv => by
      have hY : (mYAt P asc k l q ω sv) ^ 2 = 1 := by
        dsimp only [mYAt]
        cases (asc.decodeHist ((P.bitIdx k l q).val + 1) (P.bitIdx k l q).isLt ω sv).2.1 <;> simp [signVal]
      have hD : (mD'At P asc k l q ω sv) ^ 2 ≤ 1 := by
        have := asc.hdecode_D'_bounds (P.bitIdx k l q) ω sv; dsimp only [mD'At]; nlinarith
      calc (-mMuAt P asc k l q ω sv * mYAt P asc k l q ω sv * mD'At P asc k l q ω sv) ^ 2
          = (mMuAt P asc k l q ω sv) ^ 2 * (mYAt P asc k l q ω sv) ^ 2 * (mD'At P asc k l q ω sv) ^ 2 := by ring
        _ ≤ (mMuAt P asc k l q ω sv) ^ 2 * 1 * 1 := by rw [hY]; nlinarith [sq_nonneg (mMuAt P asc k l q ω sv)]
        _ = (mMuAt P asc k l q ω sv - 0) ^ 2 := by ring
    have hL_i : ∀ sv, Integrable (fun ω => (-mMuAt P asc k l q ω sv * mYAt P asc k l q ω sv * mD'At P asc k l q ω sv) ^ 2) asc.pub := fun sv =>
      m_integrable_of_bd ((hA2_term_meas q sv).pow_const 2) (m_bd_sq (hA2_term_bd q sv))
    have hR_i : ∀ sv, Integrable (fun ω => (mMuAt P asc k l q ω sv - 0) ^ 2) asc.pub := fun sv =>
      m_integrable_of_bd (((m_mMuAt_meas P asc k l q sv).sub measurable_const).pow_const 2)
        (m_bd_sq (m_bd_sub (m_mMuAt_bd P asc k l q sv) (m_bd_const 0)))
    exact (mExpect_mono asc hL_i hR_i hpt).trans (by dsimp only [mMuAt]; simpa only [sub_zero] using m_hmu_sq_le P asc k l q 0)
  calc (1 / (P.N_cnt k.val i : ℝ)) * ∑ q ∈ S_i,
          mExpect asc (fun ω sv => (-mMuAt P asc k l q ω sv * mYAt P asc k l q ω sv * mD'At P asc k l q ω sv) ^ 2)
      ≤ (1 / (P.N_cnt k.val i : ℝ)) * ∑ q ∈ S_i, probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdiag) (by positivity)
    _ = probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          ∑ q ∈ S_i, probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1)) ^ 2 / (P.N_cnt k.val i : ℝ))) := by
        unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ =>
          Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun y _ => by ring

private lemma m_hcoord_A3_le {r g m B : ℕ} {γ : ℝ}
    (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val)) (i : Fin m) :
    mExpect asc (fun ω sv => (mA3 P asc k l i ω sv) ^ 2) ≤
      (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) := by
  let := asc.instMeas; let := asc.hpub
  let S_i := Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i)
  have hS_i_card : S_i.card = P.N_cnt k.val i := P.card_filter_shotCoord k.val i
  have hN_pos : (0 : ℝ) < (P.N_cnt k.val i : ℝ) := Nat.cast_pos.mpr (P.hN_cnt k.val i)
  have hpt : ∀ ω sv, (mA3 P asc k l i ω sv) ^ 2 ≤ (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) := fun ω sv => by
    dsimp only [mA3]
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hN_pos.le]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_i (fun _ => (1 : ℝ)) (fun q => mErrAt P asc k l q ω sv)
    simp only [one_mul, one_pow, Finset.sum_const, hS_i_card, nsmul_eq_mul, mul_one] at hcs
    have herr : ∑ q ∈ S_i, (mErrAt P asc k l q ω sv) ^ 2 ≤
        (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) := by
      calc ∑ q ∈ S_i, (mErrAt P asc k l q ω sv) ^ 2
          ≤ ∑ _q ∈ S_i, (1 / (P.M_cell k.val i : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hci : P.shotCoord k.val q = i := (Finset.mem_filter.mp hq).2
            have he := asc.hdecode_round_err (P.bitIdx k l q) ω sv
            have hMeq : P.M_flat (P.bitIdx k l q).val = P.M_cell k.val i := by
              rw [P.M_flat_bitIdx k l q]; unfold FeedbackProtocol.M_shot; rw [hci]
            have he' : |mErrAt P asc k l q ω sv| ≤ 1 / (P.M_cell k.val i : ℝ) :=
              calc |mErrAt P asc k l q ω sv| ≤ 1 / (P.M_flat (P.bitIdx k l q).val : ℝ) := he
                _ = 1 / (P.M_cell k.val i : ℝ) := by rw [hMeq]
            exact sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (P.M_cell k.val i : ℝ))])
        _ = (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) := by
            rw [Finset.sum_const, hS_i_card, nsmul_eq_mul]; ring
    calc (P.N_cnt k.val i : ℝ)⁻¹ * (∑ q ∈ S_i, mErrAt P asc k l q ω sv) ^ 2
        ≤ (P.N_cnt k.val i : ℝ)⁻¹ * ((P.N_cnt k.val i : ℝ) * ∑ q ∈ S_i, (mErrAt P asc k l q ω sv) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hN_pos.le)
      _ = ∑ q ∈ S_i, (mErrAt P asc k l q ω sv) ^ 2 := by field_simp [hN_pos.ne']
      _ ≤ (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) := herr
  exact (mExpect_mono asc (m_mA3_sq_int P asc k l i) (fun _ => integrable_const _) hpt).trans
    (le_of_eq (mExpect_const asc _))

private lemma m_hcoord_L2 {r g m B : ℕ} {γ : ℝ}
    (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (k : Fin (g * rotStep r γ + 1)) (l : Fin (P.B_nat k.val))
    (d' : Fin (P.S_shot k.val) → ℝ) (i : Fin m) :
    mExpect asc (fun ω sv => (mWShot P asc k l i ω sv) ^ 2) ≤
      3 * (probExpect P.stepLaw (fun h =>
            let Q := P.shotLaw k (P.yPastOf h k)
            ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
              probExpect Q (fun y =>
                let μ := signFullMean Q q (fun r' => y r'.1)
                (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val i : ℝ))) +
           (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2)) := by
  let := asc.instMeas; let := asc.hpub
  let K := P.totalBits
  let m₀ := P.stepStart k.val + l.val * P.S_shot k.val
  have hmd : m₀ + P.S_shot k.val ≤ K := by
    have h1 : (l.val + 1) * P.S_shot k.val ≤ P.stepBits k.val := Nat.mul_le_mul_right _ l.isLt
    have h2 : P.stepStart (k.val + 1) ≤ K := P.stepStart_mono k.isLt
    rw [P.stepStart_succ] at h2
    have h3 : (l.val + 1) * P.S_shot k.val = l.val * P.S_shot k.val + P.S_shot k.val := by ring
    dsimp only [m₀]; omega
  let S_i := Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i)
  let c_past : asc.Ω_pub → SignVec K → ℝ := fun ω sv =>
    probExpect (P.shotLaw k (P.yPastOf (mTrOf P asc ω sv) k)) (fun y => P.shotSignSum k.val y i) -
    (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) * ∑ q ∈ S_i, d' q
  let X_shot : asc.Ω_pub → SignVec K → ℝ := fun ω sv =>
    (1 / Real.sqrt (P.N_cnt k.val i : ℝ)) * ∑ q ∈ S_i,
      (signVal (depGet k.val k.isLt (mTrOf P asc ω sv) l q).1 +
       cellMidpoint (P.M_shot k.val q) (depGet k.val k.isLt (mTrOf P asc ω sv) l q).2 -
       signCoord (P.bitIdx k l q) sv * asc.uBit ω (P.bitIdx k l q) - d' q)
  have hc_meas : ∀ sv, Measurable (fun ω => c_past ω sv) := fun sv =>
    (asc.measurable_comp_decodeHist K le_rfl sv fun h =>
      probExpect (P.shotLaw k (P.yPastOf (P.bitToStepEquiv h) k)) (fun y => P.shotSignSum k.val y i)).sub measurable_const
  have hc_bd : ∀ sv, ∃ C : ℝ, ∀ ω, ‖c_past ω sv‖ ≤ C := fun sv =>
    m_bd_sub (asc.bounded_comp_decodeHist_all fun φ =>
      probExpect (P.shotLaw k (P.yPastOf (P.bitToStepEquiv (φ sv)) k)) (fun y => P.shotSignSum k.val y i))
      (m_bd_const _)
  have hWX : ∀ ω sv, mWShot P asc k l i ω sv = X_shot ω sv - c_past ω sv := fun ω sv => by
    dsimp only [mWShot, X_shot, c_past, S_i]
    simp_rw [Finset.sum_sub_distrib, mul_sub]; ring
  have hX_meas : ∀ sv, Measurable (fun ω => X_shot ω sv) := fun sv => by
    have heq : (fun ω => X_shot ω sv) = fun ω => mWShot P asc k l i ω sv + c_past ω sv :=
      funext fun ω => by linarith [hWX ω sv]
    rw [heq]; exact (m_mWShot_meas P asc k l i sv).add (hc_meas sv)
  have hX_bd : ∀ sv, ∃ C : ℝ, ∀ ω, ‖X_shot ω sv‖ ≤ C := fun sv => by
    have heq : ∀ ω, X_shot ω sv = mWShot P asc k l i ω sv + c_past ω sv :=
      fun ω => by linarith [hWX ω sv]
    simp_rw [heq]; exact m_bd_add (m_mWShot_bd P asc k l i sv) (hc_bd sv)
  have hc_orth : mExpect asc (fun ω sv => c_past ω sv * mWShot P asc k l i ω sv) = 0 := by
    refine m_hW_orth P asc k l i c_past hc_meas hc_bd fun ω sv ω' sv' _ hhist => ?_
    dsimp only [c_past]
    rw [m_hyPast_prefix P asc k ω sv, m_hyPast_prefix P asc k ω' sv']
    have hm₀_le : P.stepStart k.val + l.val * P.S_shot k.val ≤ K := by dsimp only [m₀] at hmd; omega
    have ht : asc.decodeHist (P.stepStart k.val) (P.stepStart_mono (Nat.le_of_lt k.isLt)) ω sv =
        asc.decodeHist (P.stepStart k.val) (P.stepStart_mono (Nat.le_of_lt k.isLt)) ω' sv' := by
      rw [← asc.decodeHist_take hm₀_le (P.stepStart k.val) (Nat.le_add_right _ _) ω sv,
        ← asc.decodeHist_take hm₀_le (P.stepStart k.val) (Nat.le_add_right _ _) ω' sv', hhist]
    rw [ht]
  have hX2_int : ∀ sv, Integrable (fun ω => (X_shot ω sv) ^ 2) asc.pub := fun sv =>
    m_integrable_of_bd ((hX_meas sv).pow_const 2) (m_bd_sq (hX_bd sv))
  have hW_le_X : mExpect asc (fun ω sv => (mWShot P asc k l i ω sv) ^ 2) ≤
      mExpect asc (fun ω sv => (X_shot ω sv) ^ 2) := by
    have hdiff : ∀ ω sv, (X_shot ω sv) ^ 2 - (mWShot P asc k l i ω sv) ^ 2 =
        2 * (c_past ω sv * mWShot P asc k l i ω sv) + (c_past ω sv) ^ 2 := fun ω sv => by
      rw [hWX ω sv]; ring
    have hW2_int : ∀ sv, Integrable (fun ω => (mWShot P asc k l i ω sv) ^ 2) asc.pub := fun sv =>
      m_integrable_of_bd ((m_mWShot_meas P asc k l i sv).pow_const 2) (m_bd_sq (m_mWShot_bd P asc k l i sv))
    have hcW_int : ∀ sv, Integrable (fun ω => 2 * (c_past ω sv * mWShot P asc k l i ω sv)) asc.pub := fun sv =>
      (m_integrable_of_bd ((hc_meas sv).mul (m_mWShot_meas P asc k l i sv))
        (m_bd_mul (hc_bd sv) (m_mWShot_bd P asc k l i sv))).const_mul 2
    have hc2_int : ∀ sv, Integrable (fun ω => (c_past ω sv) ^ 2) asc.pub := fun sv =>
      m_integrable_of_bd ((hc_meas sv).pow_const 2) (m_bd_sq (hc_bd sv))
    have hE : mExpect asc (fun ω sv => (X_shot ω sv) ^ 2) -
        mExpect asc (fun ω sv => (mWShot P asc k l i ω sv) ^ 2) =
        2 * mExpect asc (fun ω sv => c_past ω sv * mWShot P asc k l i ω sv) +
          mExpect asc (fun ω sv => (c_past ω sv) ^ 2) := by
      rw [← mExpect_sub asc hX2_int hW2_int]
      simp_rw [hdiff]
      rw [mExpect_add asc hcW_int hc2_int, mExpect_smul]
    rw [hc_orth, mul_zero, zero_add] at hE
    linarith [mExpect_nonneg asc (fun ω sv => sq_nonneg (c_past ω sv))]
  have hX_split : ∀ ω sv, X_shot ω sv = mA1 P asc k l d' i ω sv + mA2 P asc k l i ω sv + mA3 P asc k l i ω sv := by
    intro ω sv
    dsimp only [X_shot, mA1, mA2, mA3]
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun q _ => ?_
    let a := P.bitIdx k l q
    have hdisc := coupling_discrepancy_identity (mMuAt P asc k l q ω sv) (mYAt P asc k l q ω sv) (mD'At P asc k l q ω sv)
      (cellMidpoint (P.M_flat a.val) (asc.decodeHist (a.val + 1) a.isLt ω sv).2.2)
    have hZ := asc.hdecode_Z a ω sv
    have hget_a : depGet k.val k.isLt (mTrOf P asc ω sv) l q =
        ((asc.decodeHist (a.val + 1) a.isLt ω sv).2.1,
         Fin.cast (P.M_flat_bitIdx k l q) (asc.decodeHist (a.val + 1) a.isLt ω sv).2.2) := by
      have hpair_eq : depGet a.val a.isLt (asc.decodeHist K le_rfl ω sv) =
          (asc.decodeHist (a.val + 1) a.isLt ω sv).2 := by
        have h1 := depGet_depTake a.val (Nat.lt_succ_self a.val) a.isLt (asc.decodeHist K le_rfl ω sv)
        rw [asc.decodeHist_take le_rfl (a.val + 1) a.isLt ω sv] at h1
        rcases h_eq : asc.decodeHist (a.val + 1) a.isLt ω sv with ⟨h_pre, x⟩
        rw [h_eq, depGet_succ_eq] at h1
        exact h1.symm
      dsimp only [mTrOf, FeedbackProtocol.bitToStepEquiv, Equiv.coe_fn_mk]
      rw [P.depGet_bitToStepPrefix le_rfl k.val k.isLt]
      change ((depGet a.val a.isLt (asc.decodeHist K le_rfl ω sv)).1,
        Fin.cast (P.M_flat_bitIdx k l q) (depGet a.val a.isLt (asc.decodeHist K le_rfl ω sv)).2) = _
      rw [hpair_eq]
    have hcell_eq : cellMidpoint (P.M_shot k.val q)
        (Fin.cast (P.M_flat_bitIdx k l q) (asc.decodeHist (a.val + 1) a.isLt ω sv).2.2) =
        cellMidpoint (P.M_flat a.val) (asc.decodeHist (a.val + 1) a.isLt ω sv).2.2 := by
      unfold cellMidpoint
      rw [Fin.val_cast]; congr 2
      exact congrArg (Nat.cast (R := ℝ)) (P.M_flat_bitIdx k l q).symm
    rw [hget_a]; dsimp only; rw [hcell_eq]
    change mYAt P asc k l q ω sv + cellMidpoint (P.M_flat a.val) (asc.decodeHist (a.val + 1) a.isLt ω sv).2.2 -
      signCoord a sv * asc.uBit ω a - d' q = _
    rw [← hZ]; dsimp only [mErrAt, mMuAt, mYAt, mD'At, a] at hdisc ⊢; linarith
  have hX_sq_le : mExpect asc (fun ω sv => (X_shot ω sv) ^ 2) ≤
      3 * (mExpect asc (fun ω sv => (mA1 P asc k l d' i ω sv) ^ 2) +
           mExpect asc (fun ω sv => (mA2 P asc k l i ω sv) ^ 2) +
           mExpect asc (fun ω sv => (mA3 P asc k l i ω sv) ^ 2)) := by
    have h1 := m_mA1_sq_int P asc k l d' i
    have h2 := m_mA2_sq_int P asc k l i
    have h3 := m_mA3_sq_int P asc k l i
    have h12 : ∀ sv, Integrable (fun ω => (mA1 P asc k l d' i ω sv) ^ 2 + (mA2 P asc k l i ω sv) ^ 2) asc.pub :=
      fun sv => (h1 sv).add (h2 sv)
    rw [← mExpect_add asc h1 h2, ← mExpect_add asc h12 h3, ← mExpect_smul]
    refine mExpect_mono asc hX2_int
      (fun sv => ((h12 sv).add (h3 sv)).const_mul 3) fun ω sv => ?_
    rw [hX_split ω sv]
    nlinarith [sq_nonneg (mA1 P asc k l d' i ω sv - mA2 P asc k l i ω sv),
      sq_nonneg (mA2 P asc k l i ω sv - mA3 P asc k l i ω sv),
      sq_nonneg (mA3 P asc k l i ω sv - mA1 P asc k l d' i ω sv)]
  have hadd12 : probExpect P.stepLaw (fun h =>
        let Q := P.shotLaw k (P.yPastOf h k)
        ∑ q ∈ S_i, probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - d' q) ^ 2)) +
      probExpect P.stepLaw (fun h =>
        let Q := P.shotLaw k (P.yPastOf h k)
        ∑ q ∈ S_i, probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1)) ^ 2 / (P.N_cnt k.val i : ℝ))) =
      probExpect P.stepLaw (fun h =>
        let Q := P.shotLaw k (P.yPastOf h k)
        ∑ q ∈ S_i, probExpect Q (fun y =>
          (signFullMean Q q (fun r' => y r'.1) - d' q) ^ 2 +
            (signFullMean Q q (fun r' => y r'.1)) ^ 2 / (P.N_cnt k.val i : ℝ))) := by
    rw [← probExpect_add]; congr 1; funext h
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ => (probExpect_add _ _ _).symm
  have hsum_le : mExpect asc (fun ω sv => (mA1 P asc k l d' i ω sv) ^ 2) +
      mExpect asc (fun ω sv => (mA2 P asc k l i ω sv) ^ 2) +
      mExpect asc (fun ω sv => (mA3 P asc k l i ω sv) ^ 2) ≤
      probExpect P.stepLaw (fun h =>
        let Q := P.shotLaw k (P.yPastOf h k)
        ∑ q ∈ S_i, probExpect Q (fun y =>
          (signFullMean Q q (fun r' => y r'.1) - d' q) ^ 2 +
            (signFullMean Q q (fun r' => y r'.1)) ^ 2 / (P.N_cnt k.val i : ℝ))) +
      (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) := by
    rw [← hadd12]
    exact add_le_add (add_le_add (m_hcoord_A1_le P asc k l d' i) (m_hcoord_A2_le P asc k l i))
      (m_hcoord_A3_le P asc k l i)
  exact (hW_le_X.trans hX_sq_le).trans (mul_le_mul_of_nonneg_left hsum_le (by norm_num))

private lemma m_hz_L2 {r g m B : ℕ} {γ : ℝ}
    (hs_pos : 0 < (rotStep r γ : ℝ)) (hB_r : 0 < (B : ℝ))
    (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (W C_noise : ℝ) (E : Fin (g * rotStep r γ + 1) → ℝ)
    (hW_le_E : ∀ k, W ≤ E k)
    (hnoise_cond : ∀ k : Fin (g * rotStep r γ + 1),
      ∃ d' : Fin (P.S_shot k.val) → ℝ,
        probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
            let μ := signFullMean Q q (fun r' => y r'.1)
            (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ))) ≤
          C_noise * (P.u k) ^ 2 * E k)
    (hmesh : ∀ k : Fin (g * rotStep r γ + 1),
      ∑ i : Fin m, (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) ≤ (P.u k) ^ 2 * W)
    (k : Fin (g * rotStep r γ + 1)) :
    ((if k.val = 0 then rotStep r γ * B else B : ℕ) : ℝ) *
      mExpect asc (fun ω sv => ∑ i : Fin m, (mZVal P asc ω k i sv) ^ 2) ≤ (3 * (C_noise + 1)) * E k := by
  let := asc.instMeas; let := asc.hpub
  let s := rotStep r γ
  let T := g * s
  let K := P.totalBits
  let C_z : ℝ := 3 * (C_noise + 1)
  obtain ⟨d', hd'_bound⟩ := hnoise_cond k
  have hW_prod_int : ∀ i l₁ l₂ sv, Integrable (fun ω => mWShot P asc k l₁ i ω sv * mWShot P asc k l₂ i ω sv) asc.pub :=
    fun i l₁ l₂ sv => m_integrable_of_bd ((m_mWShot_meas P asc k l₁ i sv).mul (m_mWShot_meas P asc k l₂ i sv))
      (m_bd_mul (m_mWShot_bd P asc k l₁ i sv) (m_mWShot_bd P asc k l₂ i sv))
  have hW2_int : ∀ i l sv, Integrable (fun ω => (mWShot P asc k l i ω sv) ^ 2) asc.pub := fun i l sv => by
    have heq : (fun ω => (mWShot P asc k l i ω sv) ^ 2) = fun ω => mWShot P asc k l i ω sv * mWShot P asc k l i ω sv :=
      funext fun _ => sq _
    rw [heq]; exact hW_prod_int i l l sv
  have hZ2_int : ∀ i sv, Integrable (fun ω => (mZVal P asc ω k i sv) ^ 2) asc.pub := fun i sv =>
    m_integrable_of_bd ((m_mZVal_meas P asc k i sv).pow_const 2) (m_bd_sq (m_mZVal_bd P asc k i sv))
  have hshot_L2 : ∀ l : Fin (P.B_nat k.val),
      mExpect asc (fun ω sv => ∑ i : Fin m, (mWShot P asc k l i ω sv) ^ 2) ≤
        C_z * (P.u k) ^ 2 * E k := by
    intro l
    rw [mExpect_finsetSum asc Finset.univ _ fun i _ sv => hW2_int i l sv]
    have hfib : ∑ i : Fin m, probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
            probExpect Q (fun y =>
              let μ := signFullMean Q q (fun r' => y r'.1)
              (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val i : ℝ))) =
        probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
            let μ := signFullMean Q q (fun r' => y r'.1)
            (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ))) := by
      unfold probExpect; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.mul_sum]; congr 1
      have hcong : ∀ i : Fin m,
          ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
            probExpect (P.shotLaw k (P.yPastOf h k)) (fun y =>
              let μ := signFullMean (P.shotLaw k (P.yPastOf h k)) q (fun r' => y r'.1)
              (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val i : ℝ)) =
          ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
            probExpect (P.shotLaw k (P.yPastOf h k)) (fun y =>
              let μ := signFullMean (P.shotLaw k (P.yPastOf h k)) q (fun r' => y r'.1)
              (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ)) := fun i =>
        Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
      refine (Finset.sum_congr rfl fun i _ => hcong i).trans ?_
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    calc ∑ i : Fin m, mExpect asc (fun ω sv => (mWShot P asc k l i ω sv) ^ 2)
        ≤ ∑ i : Fin m, 3 * (probExpect P.stepLaw (fun h =>
              let Q := P.shotLaw k (P.yPastOf h k)
              ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
                probExpect Q (fun y =>
                  let μ := signFullMean Q q (fun r' => y r'.1)
                  (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val i : ℝ))) +
            (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2)) := Finset.sum_le_sum fun i _ => m_hcoord_L2 P asc k l d' i
      _ = 3 * (probExpect P.stepLaw (fun h =>
              let Q := P.shotLaw k (P.yPastOf h k)
              ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
                let μ := signFullMean Q q (fun r' => y r'.1)
                (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ))) +
            ∑ i : Fin m, (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hfib]
      _ ≤ 3 * (C_noise * (P.u k) ^ 2 * E k + (P.u k) ^ 2 * W) :=
          mul_le_mul_of_nonneg_left (add_le_add hd'_bound (hmesh k)) (by norm_num)
      _ ≤ 3 * (C_noise * (P.u k) ^ 2 * E k + (P.u k) ^ 2 * E k) := by gcongr; exact hW_le_E k
      _ = C_z * (P.u k) ^ 2 * E k := by dsimp only [C_z]; ring
  have hW_shot_orth : ∀ (i : Fin m) (l₁ l₂ : Fin (P.B_nat k.val)), l₁ ≠ l₂ →
      mExpect asc (fun ω sv => mWShot P asc k l₁ i ω sv * mWShot P asc k l₂ i ω sv) = 0 := by
    have hlt : ∀ (i : Fin m) (l₁ l₂ : Fin (P.B_nat k.val)), l₁ < l₂ →
        mExpect asc (fun ω sv => mWShot P asc k l₁ i ω sv * mWShot P asc k l₂ i ω sv) = 0 := by
      intro i l₁ l₂ hl12
      refine m_hW_orth P asc k l₂ i (mWShot P asc k l₁ i)
        (m_mWShot_meas P asc k l₁ i) (m_mWShot_bd P asc k l₁ i) fun ω sv ω' sv' hagree hhist => ?_
      have hm2_le : P.stepStart k.val + l₂.val * P.S_shot k.val ≤ K := by
        have h2 := P.stepStart_mono k.isLt; rw [P.stepStart_succ] at h2
        have h3 : l₂.val * P.S_shot k.val ≤ P.stepBits k.val := Nat.mul_le_mul_right _ (Nat.le_of_lt l₂.isLt)
        dsimp only [K, T, s, FeedbackProtocol.totalBits] at h2 ⊢; omega
      have hm1_le : P.stepStart k.val + (l₁.val + 1) * P.S_shot k.val ≤ P.stepStart k.val + l₂.val * P.S_shot k.val :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hl12) _
      have hm0_le : P.stepStart k.val ≤ P.stepStart k.val + l₂.val * P.S_shot k.val := Nat.le_add_right _ _
      have htake0 : asc.decodeHist (P.stepStart k.val) (P.stepStart_mono (Nat.le_of_lt k.isLt)) ω sv =
          asc.decodeHist (P.stepStart k.val) (P.stepStart_mono (Nat.le_of_lt k.isLt)) ω' sv' := by
        rw [← asc.decodeHist_take hm2_le (P.stepStart k.val) hm0_le ω sv,
          ← asc.decodeHist_take hm2_le (P.stepStart k.val) hm0_le ω' sv', hhist]
      dsimp only [mWShot]
      rw [m_hyPast_prefix P asc k ω sv, m_hyPast_prefix P asc k ω' sv', htake0]
      congr 2; refine Finset.sum_congr rfl fun q _ => ?_
      let a := P.bitIdx k l₁ q
      have ha_lt : a.val < P.stepStart k.val + l₂.val * P.S_shot k.val := by
        have h1 : l₁.val * P.S_shot k.val + q.val < (l₁.val + 1) * P.S_shot k.val := by
          have : (l₁.val + 1) * P.S_shot k.val = l₁.val * P.S_shot k.val + P.S_shot k.val := by ring
          omega
        dsimp only [a, FeedbackProtocol.bitIdx]; omega
      have h1 := hagree a ha_lt
      have hget : depGet k.val k.isLt (mTrOf P asc ω sv) l₁ q = depGet k.val k.isLt (mTrOf P asc ω' sv') l₁ q := by
        have hpair_eq : depGet a.val a.isLt (asc.decodeHist K le_rfl ω sv) =
            depGet a.val a.isLt (asc.decodeHist K le_rfl ω' sv') := by
          rw [← depGet_depTake a.val ha_lt hm2_le (asc.decodeHist K le_rfl ω sv),
            ← depGet_depTake a.val ha_lt hm2_le (asc.decodeHist K le_rfl ω' sv'),
            asc.decodeHist_take le_rfl (P.stepStart k.val + l₂.val * P.S_shot k.val) hm2_le ω sv,
            asc.decodeHist_take le_rfl (P.stepStart k.val + l₂.val * P.S_shot k.val) hm2_le ω' sv', hhist]
        dsimp only [mTrOf, FeedbackProtocol.bitToStepEquiv, Equiv.coe_fn_mk]
        rw [P.depGet_bitToStepPrefix le_rfl k.val k.isLt, P.depGet_bitToStepPrefix le_rfl k.val k.isLt]
        change ((depGet a.val a.isLt (asc.decodeHist K le_rfl ω sv)).1,
          Fin.cast (P.M_flat_bitIdx k l₁ q) (depGet a.val a.isLt (asc.decodeHist K le_rfl ω sv)).2) =
          ((depGet a.val a.isLt (asc.decodeHist K le_rfl ω' sv')).1,
          Fin.cast (P.M_flat_bitIdx k l₁ q) (depGet a.val a.isLt (asc.decodeHist K le_rfl ω' sv')).2)
        rw [hpair_eq]
      rw [hget]; dsimp only [signCoord]; rw [h1.1, h1.2]
    intro i l₁ l₂ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt i l₁ l₂ h
    · rw [show (fun ω sv => mWShot P asc k l₁ i ω sv * mWShot P asc k l₂ i ω sv) =
          fun ω sv => mWShot P asc k l₂ i ω sv * mWShot P asc k l₁ i ω sv from funext fun _ => funext fun _ => mul_comm _ _]
      exact hlt i l₂ l₁ h
  have hz_i_sq : ∀ i : Fin m,
      mExpect asc (fun ω sv => (mZVal P asc ω k i sv) ^ 2) ≤
        (1 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2)) *
          ∑ l : Fin (P.B_nat k.val), mExpect asc (fun ω sv => (mWShot P asc k l i ω sv) ^ 2) := by
    intro i
    have hexp : mExpect asc (fun ω sv => (mZVal P asc ω k i sv) ^ 2) =
        (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ))) ^ 2 *
          ∑ l : Fin (P.B_nat k.val), mExpect asc (fun ω sv => (mWShot P asc k l i ω sv) ^ 2) := by
      have h1 : (fun ω sv => (mZVal P asc ω k i sv) ^ 2) =
          fun ω sv => (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ))) ^ 2 *
            ∑ l₁ : Fin (P.B_nat k.val), ∑ l₂ : Fin (P.B_nat k.val),
              mWShot P asc k l₁ i ω sv * mWShot P asc k l₂ i ω sv := funext fun ω => funext fun sv => by
        rw [m_hz_eq_W hs_pos hB_r P asc ω k i sv, mul_pow]
        congr 1; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun l₁ _ => Finset.mul_sum _ _ _
      rw [h1, mExpect_smul]; congr 1
      rw [mExpect_finsetSum asc Finset.univ _ (fun l₁ _ sv => integrable_finsetSum Finset.univ fun l₂ _ => hW_prod_int i l₁ l₂ sv)]
      refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [mExpect_finsetSum asc Finset.univ _ (fun l₂ _ sv => hW_prod_int i l₁ l₂ sv), Finset.sum_eq_single l₁]
      · congr 1; funext ω sv; ring
      · intro l₂ _ hne; exact hW_shot_orth i l₁ l₂ hne.symm
      · simp
    rw [hexp]
    have hcoef : (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ))) ^ 2 ≤
        1 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2) := by
      have hd_sq : (P.d_mult k i) ^ 2 ≤ 4 := by
        have := P.hd_mult_bound k i; rw [abs_le] at this; nlinarith
      have hden_pos : 0 < 4 * (P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2 := by
        have := P.hu_pos k; have := m_hBk_pos hs_pos hB_r P k; positivity
      calc (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ))) ^ 2
          = (P.d_mult k i) ^ 2 / (4 * (P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2) := by ring
        _ ≤ 4 / (4 * (P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2) := div_le_div_of_nonneg_right hd_sq hden_pos.le
        _ = 1 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2) := by ring
    exact mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun _ _ => mExpect_nonneg asc fun _ _ => sq_nonneg _)
  rw [mExpect_finsetSum asc Finset.univ _ fun i _ sv => hZ2_int i sv]
  calc ((if k.val = 0 then rotStep r γ * B else B : ℕ) : ℝ) *
          ∑ i : Fin m, mExpect asc (fun ω sv => (mZVal P asc ω k i sv) ^ 2)
      ≤ (P.B_nat k.val : ℝ) * ∑ i : Fin m, (1 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ) ^ 2)) *
          ∑ l : Fin (P.B_nat k.val), mExpect asc (fun ω sv => (mWShot P asc k l i ω sv) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hz_i_sq i) (m_hBk_pos hs_pos hB_r P k).le
    _ = (1 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ))) *
          ∑ l : Fin (P.B_nat k.val), mExpect asc (fun ω sv => ∑ i : Fin m, (mWShot P asc k l i ω sv) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hswap : ∀ l : Fin (P.B_nat k.val),
            ∑ i : Fin m, mExpect asc (fun ω sv => (mWShot P asc k l i ω sv) ^ 2) =
            mExpect asc (fun ω sv => ∑ i : Fin m, (mWShot P asc k l i ω sv) ^ 2) := fun l =>
          (mExpect_finsetSum asc Finset.univ _ fun i _ sv => hW2_int i l sv).symm
        simp_rw [hswap]
        have hBne := (m_hBk_pos hs_pos hB_r P k).ne'; have hune := (P.hu_pos k).ne'
        field_simp [hBne, hune]
    _ ≤ (1 / ((P.u k) ^ 2 * (P.B_nat k.val : ℝ))) *
          ∑ _l : Fin (P.B_nat k.val), C_z * (P.u k) ^ 2 * E k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hshot_L2 l) (by positivity)
    _ = C_z * E k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hBne := (m_hBk_pos hs_pos hB_r P k).ne'; have hune := (P.hu_pos k).ne'
        field_simp [hBne, hune]

private lemma m_hfuture_zero {r g m B : ℕ} {γ : ℝ}
    (hs_pos : 0 < (rotStep r γ : ℝ)) (hB_r : 0 < (B : ℝ))
    (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (b : Fin m → ℝ)
    (j k : Fin (g * rotStep r γ + 1)) (hjk : j ≤ k) (i : Fin m) :
    probExpect P.stepLaw (fun h =>
      (m_step j (P.yPastOf h j) i - b i) * (P.yOf h k i - P.hVal k (P.yPastOf h k) i)) = 0 := by
  let := asc.instMeas; let := asc.hpub
  let s := rotStep r γ
  let T := g * s
  let K := P.totalBits
  let f_val : asc.Ω_pub → Fin (T + 1) → Fin m → SignVec K → ℝ :=
    fun ω k' i' sv => m_step k' (P.yPastOf (mTrOf P asc ω sv) k') i' - b i'
  have hf_meas : ∀ sv, Measurable (fun ω => f_val ω j i sv) := fun sv =>
    asc.measurable_comp_decodeHist K le_rfl sv fun h => m_step j (P.yPastOf (P.bitToStepEquiv h) j) i - b i
  have hf_bd : ∀ sv, ∃ C : ℝ, ∀ ω, ‖f_val ω j i sv‖ ≤ C := fun sv =>
    asc.bounded_comp_decodeHist_all fun φ => m_step j (P.yPastOf (P.bitToStepEquiv (φ sv)) j) i - b i
  rw [← m_hlaw_tr P asc]
  have hdecomp : ∀ ω sv, P.yOf (mTrOf P asc ω sv) k i - P.hVal k (P.yPastOf (mTrOf P asc ω sv) k) i =
      mNVal P asc ω k i sv + mZVal P asc ω k i sv := fun ω sv => by dsimp only [mZVal, mYVal]; ring
  have h1 : mExpect asc (fun ω sv => (m_step j (P.yPastOf (mTrOf P asc ω sv) j) i - b i) *
        (P.yOf (mTrOf P asc ω sv) k i - P.hVal k (P.yPastOf (mTrOf P asc ω sv) k) i)) =
      mExpect asc (fun ω sv => f_val ω j i sv * mNVal P asc ω k i sv) +
      mExpect asc (fun ω sv => f_val ω j i sv * mZVal P asc ω k i sv) := by
    have hFN_int : ∀ sv, Integrable (fun ω => f_val ω j i sv * mNVal P asc ω k i sv) asc.pub := fun sv =>
      m_integrable_of_bd ((hf_meas sv).mul (m_mNVal_meas P asc k i sv))
        (m_bd_mul (hf_bd sv) (m_mNVal_bd P asc k i sv))
    have hFZ_int : ∀ sv, Integrable (fun ω => f_val ω j i sv * mZVal P asc ω k i sv) asc.pub := fun sv =>
      m_integrable_of_bd ((hf_meas sv).mul (m_mZVal_meas P asc k i sv))
        (m_bd_mul (hf_bd sv) (m_mZVal_bd P asc k i sv))
    rw [← mExpect_add asc hFN_int hFZ_int]
    congr 1; funext ω sv; rw [hdecomp]; dsimp only [f_val]; ring
  rw [h1]
  have hf_dep : ∀ (l : Fin (P.B_nat k.val)) ω sv ω' sv',
      (∀ b : Fin K, b.val < P.stepStart k.val + l.val * P.S_shot k.val → asc.uBit ω b = asc.uBit ω' b ∧ sv b = sv' b) →
      asc.decodeHist (P.stepStart k.val + l.val * P.S_shot k.val) (by
        have h2 := P.stepStart_mono k.isLt; rw [P.stepStart_succ] at h2
        have h3 : l.val * P.S_shot k.val ≤ P.stepBits k.val := Nat.mul_le_mul_right _ (Nat.le_of_lt l.isLt)
        dsimp only [K, T, s, FeedbackProtocol.totalBits] at h2 ⊢; omega) ω sv =
      asc.decodeHist (P.stepStart k.val + l.val * P.S_shot k.val) (by
        have h2 := P.stepStart_mono k.isLt; rw [P.stepStart_succ] at h2
        have h3 : l.val * P.S_shot k.val ≤ P.stepBits k.val := Nat.mul_le_mul_right _ (Nat.le_of_lt l.isLt)
        dsimp only [K, T, s, FeedbackProtocol.totalBits] at h2 ⊢; omega) ω' sv' →
      f_val ω j i sv = f_val ω' j i sv' := by
    intro l ω sv ω' sv' _ hhist
    dsimp only [f_val]; rw [m_hyPast_prefix P asc j ω sv, m_hyPast_prefix P asc j ω' sv']
    have hle_K : P.stepStart k.val + l.val * P.S_shot k.val ≤ K := by
      have h2 := P.stepStart_mono k.isLt; rw [P.stepStart_succ] at h2
      have h3 : l.val * P.S_shot k.val ≤ P.stepBits k.val := Nat.mul_le_mul_right _ (Nat.le_of_lt l.isLt)
      dsimp only [K, T, s, FeedbackProtocol.totalBits] at h2 ⊢; omega
    have hj_le : P.stepStart j.val ≤ P.stepStart k.val + l.val * P.S_shot k.val :=
      le_trans (P.stepStart_mono hjk) (Nat.le_add_right _ _)
    have ht : asc.decodeHist (P.stepStart j.val) (P.stepStart_mono (Nat.le_of_lt j.isLt)) ω sv =
        asc.decodeHist (P.stepStart j.val) (P.stepStart_mono (Nat.le_of_lt j.isLt)) ω' sv' := by
      rw [← asc.decodeHist_take hle_K (P.stepStart j.val) hj_le ω sv,
        ← asc.decodeHist_take hle_K (P.stepStart j.val) hj_le ω' sv', hhist]
    rw [ht]
  have hfn0 : mExpect asc (fun ω sv => f_val ω j i sv * mNVal P asc ω k i sv) = 0 := by
    unfold mExpect
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only [mNVal]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hstep_a : P.bitStep a = k := (Finset.mem_filter.mp ha).2.1
    have ha_ge : P.stepStart j.val ≤ a.val := by
      have := (P.bitStep_spec a).1; rw [hstep_a] at this
      exact le_trans (P.stepStart_mono hjk) this
    have hf_inv : ∀ sv : SignVec K, f_val ω j i (flipSign a sv) = f_val ω j i sv := fun sv => by
      dsimp only [f_val]; rw [m_hyPast_prefix P asc j ω (flipSign a sv), m_hyPast_prefix P asc j ω sv,
        asc.hdecode_causal (P.stepStart j.val) _ ω a ha_ge sv]
    have hneg : ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * (f_val ω j i sv * (mCoeff P asc ω a * signCoord a sv)) =
        - ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * (f_val ω j i sv * (mCoeff P asc ω a * signCoord a sv)) := by
      conv_lhs => rw [← Equiv.sum_comp (flipSignEquiv a)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun sv _ => ?_
      have hu : (uniformSigns K (flipSign a sv) : ℝ) = (uniformSigns K sv : ℝ) := rfl
      have hs : signCoord a (flipSign a sv) = -signCoord a sv := by
        unfold signCoord flipSign; simp; cases sv a <;> simp [signVal]
      change (uniformSigns K (flipSign a sv) : ℝ) *
          (f_val ω j i (flipSign a sv) * (mCoeff P asc ω a * signCoord a (flipSign a sv))) = _
      rw [hu, hf_inv sv, hs]; ring
    linarith
  have hfz0 : mExpect asc (fun ω sv => f_val ω j i sv * mZVal P asc ω k i sv) = 0 := by
    have hsum : (fun ω sv => f_val ω j i sv * mZVal P asc ω k i sv) =
        fun ω sv => ∑ l : Fin (P.B_nat k.val),
          (f_val ω j i sv * (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ)))) *
            mWShot P asc k l i ω sv := funext fun ω => funext fun sv => by
      rw [m_hz_eq_W hs_pos hB_r P asc ω k i sv, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hsum, mExpect_finsetSum asc Finset.univ
      (fun l ω sv => (f_val ω j i sv * (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ)))) *
        mWShot P asc k l i ω sv)
      (fun l _ sv =>
        m_integrable_of_bd (((hf_meas sv).mul_const _).mul (m_mWShot_meas P asc k l i sv))
          (m_bd_mul (m_bd_mul (hf_bd sv) (m_bd_const _)) (m_mWShot_bd P asc k l i sv)))]
    refine Finset.sum_eq_zero fun l _ =>
      m_hW_orth P asc k l i (fun ω sv => f_val ω j i sv * (P.d_mult k i / (2 * P.u k * (P.B_nat k.val : ℝ))))
        (fun sv => (hf_meas sv).mul_const _)
        (fun sv => m_bd_mul (hf_bd sv) (m_bd_const _))
        (fun ω sv ω' sv' hagree hhist => by rw [hf_dep l ω sv ω' sv' hagree hhist])
  rw [hfn0, hfz0, add_zero]

private lemma m_hN_le {r g m B : ℕ} {γ : ℝ}
    (hs_pos : 0 < (rotStep r γ : ℝ)) (hB_r : 0 < (B : ℝ))
    (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (b : Fin m → ℝ)
    (hm0 : ∀ y_past, m_step 0 y_past = b) :
    let T := g * rotStep r γ
    let p := rotp r g γ
    let f_step : DepPrefix P.StepOut (T + 1) → Fin (T + 1) → Fin m → ℝ :=
      fun h k i => m_step k (P.yPastOf h k) i - b i
    let f_val : asc.Ω_pub → Fin (T + 1) → Fin m → SignVec P.totalBits → ℝ :=
      fun ω k i sv => m_step k (P.yPastOf (mTrOf P asc ω sv) k) i - b i
    let C_corr : ℝ := |mExpect asc (fun ω sv =>
      ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
          ∑ k : Fin (T + 1), p k q * mNVal P asc ω k i sv)|
    let Rem : ℝ := |mExpect asc (fun ω sv =>
      ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
          ∑ k : Fin (T + 1), p k q * mZVal P asc ω k i sv)|
    2 * |∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
      ∑ k ∈ Finset.univ.filter (· < j),
        pathGram p j k * probExpect P.stepLaw (fun h =>
          vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i))| ≤
      2 * C_corr + 2 * Rem := by
  let := asc.instMeas; let := asc.hpub
  intro T p f_step f_val C_corr Rem
  have hfull_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (· < j),
          pathGram p j k * probExpect P.stepLaw (fun h =>
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) =
      probExpect P.stepLaw (fun h => ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩ q i *
          ∑ k : Fin (T + 1), p k q * (P.yOf h k i - P.hVal k (P.yPastOf h k) i)) := by
    have hstep1 : ∀ j : Fin (T + 1),
        ∑ k ∈ Finset.univ.filter (· < j),
          pathGram p j k * probExpect P.stepLaw (fun h =>
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) =
        ∑ k : Fin (T + 1),
          pathGram p j k * probExpect P.stepLaw (fun h =>
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) := fun j => by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnot => ?_
      have hjk : j ≤ k := by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; exact hnot
      have h0 : probExpect P.stepLaw (fun h => vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) = 0 := by
        unfold vecDot probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun i _ => m_hfuture_zero hs_pos hB_r P asc m_step b j k hjk i
      rw [h0, mul_zero]
    simp_rw [hstep1]
    have h0_row : ∑ k : Fin (T + 1), pathGram p 0 k * probExpect P.stepLaw (fun h =>
        vecDot (f_step h 0) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have : ∀ h i, f_step h 0 i = 0 := fun h i => by dsimp only [f_step]; rw [hm0]; ring
        have h0 : probExpect P.stepLaw (fun h => vecDot (f_step h 0) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) = 0 := by
          unfold vecDot; simp_rw [this, zero_mul, Finset.sum_const_zero]; exact probExpect_const _ 0
        rw [h0, mul_zero]
    have hadd0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          ∑ k : Fin (T + 1), pathGram p j k * probExpect P.stepLaw (fun h =>
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) =
        ∑ j : Fin (T + 1), ∑ k : Fin (T + 1), pathGram p j k * probExpect P.stepLaw (fun h =>
          vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) := by
      have hsplit : (Finset.univ : Finset (Fin (T + 1))) =
          insert 0 (Finset.univ.filter fun j : Fin (T + 1) => 0 < j.val) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
          Fin.ext_iff, Fin.val_zero]; exact Nat.eq_zero_or_pos j.val
      symm
      calc ∑ j : Fin (T + 1), ∑ k : Fin (T + 1), pathGram p j k * probExpect P.stepLaw (fun h =>
              vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i))
          = ∑ j ∈ insert 0 (Finset.univ.filter fun j : Fin (T + 1) => 0 < j.val),
              ∑ k : Fin (T + 1), pathGram p j k * probExpect P.stepLaw (fun h =>
                vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) :=
            Finset.sum_congr hsplit fun _ _ => rfl
        _ = _ := by rw [Finset.sum_insert (by simp), h0_row, zero_add]
    rw [hadd0]
    unfold probExpect
    have hpull_h : ∑ j : Fin (T + 1), ∑ k : Fin (T + 1), pathGram p j k *
          ∑ h : DepPrefix P.StepOut (T + 1), (P.stepLaw h : ℝ) *
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i) =
        ∑ h : DepPrefix P.StepOut (T + 1), (P.stepLaw h : ℝ) *
          ∑ j : Fin (T + 1), ∑ k : Fin (T + 1), pathGram p j k *
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i) := by
      trans ∑ j : Fin (T + 1), ∑ h : DepPrefix P.StepOut (T + 1),
          (P.stepLaw h : ℝ) * ∑ k : Fin (T + 1), pathGram p j k *
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => by ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
    rw [hpull_h]
    refine Finset.sum_congr rfl fun h _ => ?_; congr 1
    unfold driftMatrix pathGram vecDot
    have hall : Finset.univ.filter (· ≤ (⟨T, Nat.lt_succ_self T⟩ : Fin (g * rotStep r γ + 1))) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
      exact Nat.lt_succ_iff.mp j.isLt
    dsimp only
    have hR_eq :
        (∑ q : Fin (g + 1), ∑ i : Fin m,
          (∑ j ∈ Finset.univ.filter (· ≤ (⟨T, Nat.lt_succ_self T⟩ : Fin (g * rotStep r γ + 1))),
            p j q * f_step h j i) *
            ∑ k : Fin (T + 1), p k q * (P.yOf h k i - P.hVal k (P.yPastOf h k) i)) =
        ∑ q : Fin (g + 1), ∑ i : Fin m,
          (∑ j : Fin (T + 1), p j q * f_step h j i) *
            ∑ k : Fin (T + 1), p k q * (P.yOf h k i - P.hVal k (P.yPastOf h k) i) :=
      Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by rw [hall]
    rw [hR_eq]
    calc ∑ j : Fin (T + 1), ∑ k : Fin (T + 1),
            (∑ q : Fin (g + 1), p j q * p k q) *
              ∑ i : Fin m, f_step h j i * (P.yOf h k i - P.hVal k (P.yPastOf h k) i)
        = ∑ j : Fin (T + 1), ∑ k : Fin (T + 1), ∑ q : Fin (g + 1), ∑ i : Fin m,
            (p j q * f_step h j i) * (p k q * (P.yOf h k i - P.hVal k (P.yPastOf h k) i)) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ q : Fin (g + 1), ∑ i : Fin m,
            (∑ j : Fin (T + 1), p j q * f_step h j i) *
              ∑ k : Fin (T + 1), p k q * (P.yOf h k i - P.hVal k (P.yPastOf h k) i) := by
          conv_rhs =>
            arg 2; ext q; arg 2; ext i; rw [Finset.sum_mul]
            arg 2; ext j; rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
          conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hfull_eq, ← m_hlaw_tr P asc]
  have hFT_meas : ∀ q i sv, Measurable (fun ω => driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) :=
    fun q i sv => asc.measurable_comp_decodeHist P.totalBits le_rfl sv
      (fun h => driftMatrix p (f_step (P.bitToStepEquiv h)) ⟨T, Nat.lt_succ_self T⟩ q i)
  have hFT_bd : ∀ q i sv, ∃ C : ℝ, ∀ ω, ‖driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i‖ ≤ C :=
    fun q i sv => asc.bounded_comp_decodeHist_all
      (fun φ => driftMatrix p (f_step (P.bitToStepEquiv (φ sv))) ⟨T, Nat.lt_succ_self T⟩ q i)
  have hN_int : ∀ sv, Integrable (fun ω => ∑ q : Fin (g + 1), ∑ i : Fin m,
      driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
        ∑ k : Fin (T + 1), p k q * mNVal P asc ω k i sv) asc.pub := fun sv =>
    integrable_finsetSum Finset.univ fun q _ => integrable_finsetSum Finset.univ fun i _ =>
      m_integrable_of_bd ((hFT_meas q i sv).mul (Finset.measurable_sum Finset.univ fun k _ =>
        measurable_const.mul (m_mNVal_meas P asc k i sv)))
        (m_bd_mul (hFT_bd q i sv) (m_bd_finsetSum Finset.univ _ fun k _ =>
          m_bd_mul ⟨_, fun _ => le_rfl⟩ (m_mNVal_bd P asc k i sv)))
  have hZ_int : ∀ sv, Integrable (fun ω => ∑ q : Fin (g + 1), ∑ i : Fin m,
      driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
        ∑ k : Fin (T + 1), p k q * mZVal P asc ω k i sv) asc.pub := fun sv =>
    integrable_finsetSum Finset.univ fun q _ => integrable_finsetSum Finset.univ fun i _ =>
      m_integrable_of_bd ((hFT_meas q i sv).mul (Finset.measurable_sum Finset.univ fun k _ =>
        measurable_const.mul (m_mZVal_meas P asc k i sv)))
        (m_bd_mul (hFT_bd q i sv) (m_bd_finsetSum Finset.univ _ fun k _ =>
          m_bd_mul ⟨_, fun _ => le_rfl⟩ (m_mZVal_bd P asc k i sv)))
  have hsplit_nz : mExpect asc (fun ω sv => ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (f_step (mTrOf P asc ω sv)) ⟨T, Nat.lt_succ_self T⟩ q i *
          ∑ k : Fin (T + 1), p k q * (P.yOf (mTrOf P asc ω sv) k i - P.hVal k (P.yPastOf (mTrOf P asc ω sv) k) i)) =
      mExpect asc (fun ω sv => ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
          ∑ k : Fin (T + 1), p k q * mNVal P asc ω k i sv) +
      mExpect asc (fun ω sv => ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
          ∑ k : Fin (T + 1), p k q * mZVal P asc ω k i sv) := by
    have hpt : (fun ω sv => ∑ q : Fin (g + 1), ∑ i : Fin m,
          driftMatrix p (f_step (mTrOf P asc ω sv)) ⟨T, Nat.lt_succ_self T⟩ q i *
            ∑ k : Fin (T + 1), p k q * (P.yOf (mTrOf P asc ω sv) k i - P.hVal k (P.yPastOf (mTrOf P asc ω sv) k) i)) =
        fun ω sv => (∑ q : Fin (g + 1), ∑ i : Fin m,
          driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
            ∑ k : Fin (T + 1), p k q * mNVal P asc ω k i sv) +
        (∑ q : Fin (g + 1), ∑ i : Fin m,
          driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
            ∑ k : Fin (T + 1), p k q * mZVal P asc ω k i sv) := funext fun ω => funext fun sv => by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [mZVal, mYVal]; ring
    rw [hpt, mExpect_add asc hN_int hZ_int]
  rw [hsplit_nz]
  have htri := abs_add_le
    (mExpect asc (fun ω sv => ∑ q : Fin (g + 1), ∑ i : Fin m,
      driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
        ∑ k : Fin (T + 1), p k q * mNVal P asc ω k i sv))
    (mExpect asc (fun ω sv => ∑ q : Fin (g + 1), ∑ i : Fin m,
      driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
        ∑ k : Fin (T + 1), p k q * mZVal P asc ω k i sv))
  linarith


private lemma m_opt_causal {r g m B : ℕ} {γ : ℝ}
    (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (ω : asc.Ω_pub) (j' : ℕ) (hj' : j' < g * rotStep r γ)
    (ξ_j : ℝ) {d_j : Type} [Fintype d_j] [DecidableEq d_j]
    (opt : MeasStepReplayOption (j' + 1) m ξ_j γ d_j)
    (a : Fin P.totalBits) (ha : j' + 1 ≤ (P.bitStep a).val)
    (t : (opt.toMeasReplayStepSpec (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ ξ_j (mYVal P asc ω)).StopType)
    (sv : SignVec P.totalBits) :
    (opt.toMeasReplayStepSpec (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ ξ_j (mYVal P asc ω)).stateAt t (flipSign a sv) =
      (opt.toMeasReplayStepSpec (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ ξ_j (mYVal P asc ω)).stateAt t sv := by
  have hy_eq : ∀ (s' : SignVec P.totalBits) (k : Fin (g * rotStep r γ + 1)), k.val < j' + 1 → ∀ i : Fin m,
      mYVal P asc ω k i (flipSign a s') = mYVal P asc ω k i s' := fun s' k hk i => by
    dsimp only [mYVal]; rw [m_hyOf_prefix P asc k ω (flipSign a s') i, m_hyOf_prefix P asc k ω s' i]
    have ha_ge : P.stepStart (k.val + 1) ≤ a.val := by
      have h1 := (P.bitStep_spec a).1
      exact le_trans (P.stepStart_mono (by omega)) h1
    rw [asc.hdecode_causal (P.stepStart (k.val + 1)) _ ω a ha_ge s']
  have hpred_eq : pathPred (rotp r g γ) (fun k i => mYVal P asc ω k i (flipSign a sv)) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ =
      pathPred (rotp r g γ) (fun k i => mYVal P asc ω k i sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ := by
    funext i; unfold pathPred; refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k.val < j' + 1 := (Finset.mem_filter.mp hk).2
    dsimp only; rw [hy_eq sv k hlt i]
  cases opt with
  | field σ₀ H₀ T_op' α' =>
    dsimp only [MeasStepReplayOption.toMeasReplayStepSpec, MeasReplayStepSpec.stateAt, ReplayStepSpec.fieldH]
    have h1 : ∀ i, pathPred (rotp r g γ) (fun k i' => mYVal P asc ω k i' (flipSign a sv)) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i =
        pathPred (rotp r g γ) (fun k i' => mYVal P asc ω k i' sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i :=
      fun i => congrFun hpred_eq i
    simp_rw [h1, hpred_eq]
  | holevo Stop instMeas q hq τ hτ_meas T_op' hT_m hT_sq =>
    dsimp only [MeasStepReplayOption.toMeasReplayStepSpec, MeasReplayStepSpec.stateAt]
    congr 1; funext k i; exact hy_eq sv ⟨k.val, lt_trans k.isLt (Nat.succ_lt_succ hj')⟩ k.isLt i

private lemma m_opt_drift_mean {r g m B : ℕ} {γ : ℝ}
    (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (ω : asc.Ω_pub) (j' : ℕ) (hj' : j' < g * rotStep r γ)
    (ξ_j : ℝ) {d_j : Type} [Fintype d_j] [DecidableEq d_j]
    (opt : MeasStepReplayOption (j' + 1) m ξ_j γ d_j)
    (i : Fin m) (sv : SignVec P.totalBits) :
    let spec := opt.toMeasReplayStepSpec (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ ξ_j (mYVal P asc ω)
    spec.stepAvg (fun t =>
      ((spec.stateAt t sv).m * (opt.stopDriftOp (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ ξ_j (mYVal P asc ω) t i).mat).trace.re) =
      opt.avgDriftMean (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ ξ_j
        (P.yPastOf (mTrOf P asc ω sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩) i := by
  have hpred_match : pathPred (rotp r g γ) (fun k i' => mYVal P asc ω k i' sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ =
      pathPred (rotp r g γ) (fun k i' => if hk : k.val < j' + 1 then P.yPastOf (mTrOf P asc ω sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ ⟨k.val, hk⟩ i' else 0) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ := by
    funext i'; unfold pathPred; refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k.val < j' + 1 := (Finset.mem_filter.mp hk).2
    simp [hlt, mYVal, FeedbackProtocol.yPastOf]
  cases opt with
  | field σ₀ H₀ T_op' α' =>
    dsimp only [MeasStepReplayOption.toMeasReplayStepSpec, MeasStepReplayOption.stopDriftOp,
      MeasStepReplayOption.avgDriftMean]
    rw [MeasReplayStepSpec.stepAvg_field_eq_interval]
    dsimp only [MeasReplayStepSpec.stateAt, ReplayStepSpec.fieldH]
    have h1' : ∀ i', pathPred (rotp r g γ) (fun k i'' => mYVal P asc ω k i'' sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i' =
        pathPred (rotp r g γ) (fun k i'' => if hk : k.val < j' + 1 then P.yPastOf (mTrOf P asc ω sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ ⟨k.val, hk⟩ i'' else 0) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i' :=
      fun i' => congrFun hpred_match i'
    simp_rw [h1', hpred_match]
  | holevo Stop instMeas q hq τ hτ_meas T_op' hT_m hT_sq =>
    rfl

private lemma m_opt_drift_sq {r g m B : ℕ} {γ : ℝ}
    (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (ω : asc.Ω_pub) (j' : ℕ) (hj' : j' < g * rotStep r γ)
    (ξ_j : ℝ) {d_j : Type} [Fintype d_j] [DecidableEq d_j]
    (opt : MeasStepReplayOption (j' + 1) m ξ_j γ d_j)
    (i : Fin m) (sv : SignVec P.totalBits) :
    let spec := opt.toMeasReplayStepSpec (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ ξ_j (mYVal P asc ω)
    let T := opt.stopDriftOp (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ ξ_j (mYVal P asc ω)
    spec.stepAvg (fun t =>
      ((spec.stateAt t sv).m * ((T t i).mat * (T t i).mat)).trace.re) =
      opt.avgDriftSq (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ ξ_j
        (P.yPastOf (mTrOf P asc ω sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩) i := by
  have hpred_match : pathPred (rotp r g γ) (fun k i' => mYVal P asc ω k i' sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ =
      pathPred (rotp r g γ) (fun k i' => if hk : k.val < j' + 1 then P.yPastOf (mTrOf P asc ω sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ ⟨k.val, hk⟩ i' else 0) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ := by
    funext i'; unfold pathPred; refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k.val < j' + 1 := (Finset.mem_filter.mp hk).2
    simp [hlt, mYVal, FeedbackProtocol.yPastOf]
  cases opt with
  | field σ₀ H₀ T_op' α' =>
    dsimp only [MeasStepReplayOption.toMeasReplayStepSpec, MeasStepReplayOption.stopDriftOp,
      MeasStepReplayOption.avgDriftSq]
    rw [MeasReplayStepSpec.stepAvg_field_eq_interval]
    dsimp only [MeasReplayStepSpec.stateAt, ReplayStepSpec.fieldH]
    have h1' : ∀ i', pathPred (rotp r g γ) (fun k i'' => mYVal P asc ω k i'' sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i' =
        pathPred (rotp r g γ) (fun k i'' => if hk : k.val < j' + 1 then P.yPastOf (mTrOf P asc ω sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ ⟨k.val, hk⟩ i'' else 0) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i' :=
      fun i' => congrFun hpred_match i'
    simp_rw [h1', hpred_match]
  | holevo Stop instMeas q hq τ hτ_meas T_op' hT_m hT_sq =>
    rfl

private lemma m_opt_hopt {r g m B : ℕ} {γ : ℝ}
    (P : FeedbackProtocol r g m B γ)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (j' : ℕ) (hj' : j' < g * rotStep r γ) (ξ_j C_hol E_j : ℝ)
    {d_rep : Type} [Fintype d_rep] [DecidableEq d_rep]
    (opt : MeasStepReplayOption (j' + 1) m ξ_j γ d_rep)
    (b : Fin m → ℝ)
    (f_val β_val : asc.Ω_pub → Fin (g * rotStep r γ + 1) → Fin m → SignVec P.totalBits → ℝ)
    (hy_decomp : ∀ ω k i sv,
      b i + f_val ω k i sv + β_val ω k i sv + mNVal P asc ω k i sv + mZVal P asc ω k i sv =
        mYVal P asc ω k i sv)
    (hopt_hol : ∀ (Stop : Type) (instMeas : MeasurableSpace Stop)
      (q : @Measure Stop instMeas) (hq : @IsProbabilityMeasure Stop instMeas q)
      (τ : Stop → (Fin (j' + 1) → Fin m → ℝ) → MState d_rep)
      (hτ_meas : ∀ y_past a b, @Measurable Stop ℂ instMeas _ (fun t => (τ t y_past).m a b))
      (T_op : Stop → Fin m → HermitianMat d_rep ℂ)
      (hT_mean_int : ∀ y_past i,
        letI := instMeas
        Integrable (fun t => ((τ t y_past).m * (T_op t i).mat).trace.re) q)
      (hT_sq_int : ∀ y_past i,
        letI := instMeas
        Integrable (fun t => ((τ t y_past).m * ((T_op t i).mat * (T_op t i).mat)).trace.re) q),
      opt = MeasStepReplayOption.holevo Stop instMeas q hq τ hτ_meas T_op hT_mean_int hT_sq_int →
      letI := asc.instMeas
      letI := instMeas
      (∀ ω, Integrable (fun t => WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
        (fun sv => τ t (P.measCoupledYPast asc ω sv ⟨j' + 1, Nat.succ_lt_succ hj'⟩))) q) ∧
      (∫ ω, (∫ t, WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
        (fun sv => τ t (P.measCoupledYPast asc ω sv ⟨j' + 1, Nat.succ_lt_succ hj'⟩)) ∂q) ∂asc.pub) ≤
        C_hol * ξ_j ^ 2 * E_j) :
    letI := asc.instMeas
    let y_phi : (SignVec P.totalBits → DepPrefix (BitCellOut P.M_flat) P.totalBits) →
        Fin (g * rotStep r γ + 1) → Fin m → SignVec P.totalBits → ℝ :=
      fun φ k i sv => P.yOf (P.bitToStepEquiv (φ sv)) k i
    let sp : asc.Ω_pub → MeasReplayStepSpec P.totalBits m d_rep := fun ω =>
      opt.toMeasReplayStepSpec (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ ξ_j
        (y_phi (fun sv' => asc.decodeHist P.totalBits le_rfl ω sv'))
    let Tp : ∀ ω, (sp ω).StopType → Fin m → HermitianMat d_rep ℂ := fun ω =>
      opt.stopDriftOp (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩ ξ_j
        (y_phi (fun sv' => asc.decodeHist P.totalBits le_rfl ω sv'))
    (∀ ω, ∃ (σ₀ : MState d_rep) (H₀ : HermitianMat d_rep ℂ) (α : SignVec P.totalBits → ℝ)
        (T_field : Fin m → HermitianMat d_rep ℂ),
      sp ω = MeasReplayStepSpec.field σ₀ H₀ (32 * ξ_j ^ 2 / γ)
        (fun i sv => pathPred (rotp r g γ)
          (fun k i' => b i' + f_val ω k i' sv + β_val ω k i' sv + mNVal P asc ω k i' sv + mZVal P asc ω k i' sv)
          ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i)
        T_field α ∧
      (∀ t, Tp ω t = T_field)) ∨
    ((∀ ω, (sp ω).isHolevo) ∧
     (∀ ω, Integrable (fun t => WUP.InfoGain.holevoInfo (uniformSigns P.totalBits) ((sp ω).stateAt t))
       (sp ω).stopMeasure) ∧
     Integrable (fun ω => (sp ω).stepAvg
       (fun t => WUP.InfoGain.holevoInfo (uniformSigns P.totalBits) ((sp ω).stateAt t))) asc.pub ∧
     (∫ ω, (sp ω).stepAvg
       (fun t => WUP.InfoGain.holevoInfo (uniformSigns P.totalBits) ((sp ω).stateAt t)) ∂asc.pub) ≤
       C_hol * ξ_j ^ 2 * E_j) := by
  let := asc.instMeas
  cases opt with
  | field σ₀ H₀ T_op' α' =>
    left; intro ω
    refine ⟨σ₀, H₀, fun sv => α' (pathPred (rotp r g γ) (fun k i' => mYVal P asc ω k i' sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩),
      T_op', ?_, fun _ => rfl⟩
    dsimp only [MeasStepReplayOption.toMeasReplayStepSpec]
    congr 1; funext i sv
    have hy_fn : (fun k i' => mYVal P asc ω k i' sv) =
        (fun k i' => b i' + f_val ω k i' sv + β_val ω k i' sv + mNVal P asc ω k i' sv + mZVal P asc ω k i' sv) :=
      funext fun k => funext fun i' => (hy_decomp ω k i' sv).symm
    exact congrArg (fun fn => pathPred (rotp r g γ) fn ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i) hy_fn
  | holevo Stop instMeas q hq τ hτ_meas T_op' hT_m hT_sq =>
    right
    have hhol := hopt_hol Stop instMeas q hq τ hτ_meas T_op' hT_m hT_sq rfl
    dsimp only [MeasStepReplayOption.toMeasReplayStepSpec, MeasReplayStepSpec.isHolevo,
      MeasReplayStepSpec.stepAvg, MeasReplayStepSpec.stopMeasure, MeasReplayStepSpec.stateAt]
    refine ⟨fun _ => trivial, hhol.1, ?_, hhol.2⟩
    exact asc.integrable_comp_decodeHist_all (fun φ =>
      letI := instMeas
      ∫ t, WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
        (fun sv => τ t (P.yPastOf (P.bitToStepEquiv (φ sv)) ⟨j' + 1, Nat.succ_lt_succ hj'⟩)) ∂q)

private lemma m_hC_le {r g m B : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hs_pos : 0 < (rotStep r γ : ℝ)) (hB_r : 0 < (B : ℝ))
    (P : FeedbackProtocol r g m B γ)
    (ξ : Fin (g * rotStep r γ + 1) → ℝ) (u_star : ℝ)
    (hu_le : ∀ k, P.u k ≤ u_star)
    (hξ_pos : ∀ k, 0 < ξ k) (hξ_le_u : ∀ k, ξ k ≤ P.u k)
    (hξ_mono : Monotone ξ)
    (hξ_step : ∀ k j, k < j → pathGram (rotp r g γ) j k ≠ 0 → ξ j ≤ 2 * ξ k)
    (b : Fin m → ℝ) (v W C_noise C_β C_T C_hol Λ : ℝ)
    (hW_nn : 0 ≤ W) (hCnoise : 0 ≤ C_noise) (hCβ : 0 ≤ C_β) (hCT : 0 ≤ C_T) (hChol : 0 ≤ C_hol)
    (hΛ : 1 ≤ Λ) (hB : Λ * (rotStep r γ : ℝ) ≤ (B : ℝ))
    (hsu : (rotStep r γ : ℝ) * u_star ^ 2 ≤ 1 / (16 * (1 + C_β)))
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (hm0 : ∀ y_past, m_step 0 y_past = b)
    (V_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → ℝ)
    (hV_ge : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val → ∀ y_past, v ≤ V_step j y_past)
    (hβ_bound : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val →
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      probExpect P.stepLaw (fun h =>
        vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) ≤
        C_β * (P.u j) ^ 4 * E_j)
    (hnoise_cond : ∀ (k : Fin (g * rotStep r γ + 1)),
      let E_k : ℝ := if k.val = 0 then W
        else W + probExpect P.stepLaw (fun h =>
          V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
      ∃ d' : Fin (P.S_shot k.val) → ℝ,
        probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
            let μ := signFullMean Q q (fun r' => y r'.1)
            (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ))) ≤
          C_noise * (P.u k) ^ 2 * E_k)
    (hmesh : ∀ (k : Fin (g * rotStep r γ + 1)),
      ∑ i : Fin m, (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) ≤ (P.u k) ^ 2 * W)
    {d_rep : Fin (g * rotStep r γ) → Type}
    [∀ j', Fintype (d_rep j')] [∀ j', DecidableEq (d_rep j')]
    (opts : ∀ j' : Fin (g * rotStep r γ),
      MeasStepReplayOption (j'.val + 1) m (ξ ⟨j'.val + 1, by omega⟩) γ (d_rep j'))
    (hopt_mean : ∀ (j' : Fin (g * rotStep r γ)) (y_past : Fin (j'.val + 1) → Fin m → ℝ) (i : Fin m),
      (opts j').avgDriftMean (r := r) (g := g) (γ := γ) ⟨j'.val + 1, by omega⟩
        (ξ ⟨j'.val + 1, by omega⟩) y_past i =
        m_step ⟨j'.val + 1, by omega⟩ y_past i - b i)
    (hopt_sq : ∀ (j' : Fin (g * rotStep r γ)),
      let j : Fin (g * rotStep r γ + 1) := ⟨j'.val + 1, by omega⟩
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      probExpect P.stepLaw (fun h =>
        ∑ i : Fin m, (opts j').avgDriftSq (r := r) (g := g) (γ := γ) j (ξ j) (P.yPastOf h j) i) ≤
        C_T * E_j)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (hopt_hol : ∀ (j' : Fin (g * rotStep r γ)) (Stop : Type) (instMeas : MeasurableSpace Stop)
      (q : @Measure Stop instMeas) (hq : @IsProbabilityMeasure Stop instMeas q)
      (τ : Stop → (Fin (j'.val + 1) → Fin m → ℝ) → MState (d_rep j'))
      (hτ_meas : ∀ y_past a b, @Measurable Stop ℂ instMeas _ (fun t => (τ t y_past).m a b))
      (T_op : Stop → Fin m → HermitianMat (d_rep j') ℂ)
      (hT_mean_int : ∀ y_past i,
        letI := instMeas
        Integrable (fun t => ((τ t y_past).m * (T_op t i).mat).trace.re) q)
      (hT_sq_int : ∀ y_past i,
        letI := instMeas
        Integrable (fun t => ((τ t y_past).m * ((T_op t i).mat * (T_op t i).mat)).trace.re) q),
      opts j' = MeasStepReplayOption.holevo Stop instMeas q hq τ hτ_meas T_op hT_mean_int hT_sq_int →
      let j : Fin (g * rotStep r γ + 1) := ⟨j'.val + 1, by omega⟩
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      letI := asc.instMeas
      letI := instMeas
      (∀ ω, Integrable (fun t => WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
        (fun sv => τ t (P.measCoupledYPast asc ω sv j))) q) ∧
      (∫ ω, (∫ t, WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
        (fun sv => τ t (P.measCoupledYPast asc ω sv j)) ∂q) ∂asc.pub) ≤
        C_hol * (ξ j) ^ 2 * E_j) :
    let s := rotStep r γ
    let T := g * s
    let p := rotp r g γ
    let C_z : ℝ := 3 * (C_noise + 1)
    let C_su : ℝ := 1 / (16 * (1 + C_β))
    let E : Fin (T + 1) → ℝ := fun k =>
      if k.val = 0 then W
      else W + probExpect P.stepLaw (fun h =>
        V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
    let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
    let f_step : DepPrefix P.StepOut (T + 1) → Fin (T + 1) → Fin m → ℝ :=
      fun h k i => m_step k (P.yPastOf h k) i - b i
    let A : ℝ := probExpect P.stepLaw (fun h => frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩))
    let f_val : asc.Ω_pub → Fin (T + 1) → Fin m → SignVec P.totalBits → ℝ :=
      fun ω k i sv => m_step k (P.yPastOf (mTrOf P asc ω sv) k) i - b i
    |mExpect asc (fun ω sv =>
      ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
          ∑ k : Fin (T + 1), p k q * mNVal P asc ω k i sv)| ≤
      feedbackNoiseConst 4 C_z C_β C_su C_T C_hol * γ * Real.sqrt ((A + γ ^ 2 * D) * D / Λ) := by
  let := asc.instMeas
  let := asc.hpub
  intro s T p C_z C_su E D f_step A f_val
  let K := P.totalBits
  let β_val : asc.Ω_pub → Fin (T + 1) → Fin m → SignVec K → ℝ :=
    fun ω k i sv => P.hVal k (P.yPastOf (mTrOf P asc ω sv) k) i - m_step k (P.yPastOf (mTrOf P asc ω sv) k) i
  have hCz_nn : 0 ≤ C_z := by dsimp only [C_z]; positivity
  have hCsu_nn : 0 ≤ C_su := by dsimp only [C_su]; positivity
  have hE0 : E 0 = W := rfl
  have he_nn : ∀ (j : Fin (T + 1)), 0 < j.val → ∀ h,
      0 ≤ V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i) := fun j hj h =>
    add_nonneg (sub_nonneg.mpr (hV_ge j hj _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hW_le_E : ∀ k : Fin (T + 1), W ≤ E k := fun k => by
    dsimp only [E]; split_ifs with hk0
    · exact le_rfl
    · linarith [probExpect_nonneg P.stepLaw (he_nn k (Nat.pos_of_ne_zero hk0))]
  have hE_nn : ∀ k : Fin (T + 1), 0 ≤ E k := fun k => le_trans hW_nn (hW_le_E k)
  have hnoise_cond' : ∀ k : Fin (T + 1),
      ∃ d' : Fin (P.S_shot k.val) → ℝ,
        probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
            let μ := signFullMean Q q (fun r' => y r'.1)
            (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ))) ≤
          C_noise * (P.u k) ^ 2 * E k := hnoise_cond
  have hy_decomp : ∀ ω k i sv,
      b i + f_val ω k i sv + β_val ω k i sv + mNVal P asc ω k i sv + mZVal P asc ω k i sv =
        mYVal P asc ω k i sv := fun _ _ _ _ => by dsimp only [f_val, β_val, mZVal]; ring
  -- Factor `specs` and `T_op` through the finite discrete full history map `φ : SignVec K → DepPrefix ... K`
  let y_phi : (SignVec K → DepPrefix (BitCellOut P.M_flat) K) → Fin (T + 1) → Fin m → SignVec K → ℝ :=
    fun φ k i sv => P.yOf (P.bitToStepEquiv (φ sv)) k i
  let d_of : ∀ (j' : ℕ), Decidable (j' < g * rotStep r γ) → Type := fun j' h =>
    match h with
    | Decidable.isTrue hj' => d_rep ⟨j', hj'⟩
    | Decidable.isFalse _ => Unit
  let instFin_of : ∀ (j' : ℕ) (h : Decidable (j' < g * rotStep r γ)), Fintype (d_of j' h) := fun j' h =>
    match h with
    | Decidable.isTrue _ => inferInstance
    | Decidable.isFalse _ => inferInstance
  let instDec_of : ∀ (j' : ℕ) (h : Decidable (j' < g * rotStep r γ)), DecidableEq (d_of j' h) := fun j' h =>
    match h with
    | Decidable.isTrue _ => inferInstance
    | Decidable.isFalse _ => inferInstance
  let specs_phi_of : ∀ (φ : SignVec K → DepPrefix (BitCellOut P.M_flat) K) (j' : ℕ)
      (h : Decidable (j' < g * rotStep r γ)),
      @MeasReplayStepSpec K m (d_of j' h) (instFin_of j' h) (instDec_of j' h) := fun φ j' h =>
    match h with
    | Decidable.isTrue hj' => (opts ⟨j', hj'⟩).toMeasReplayStepSpec (r := r) (g := g) (γ := γ)
        ⟨j' + 1, Nat.succ_lt_succ hj'⟩ (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) (y_phi φ)
    | Decidable.isFalse _ => MeasReplayStepSpec.holevo Unit inferInstance (Measure.dirac ())
        Measure.dirac.isProbabilityMeasure
        (fun _ _ => MState.pure ({ vec := fun _ => 1, normalized' := by simp } : Ket Unit))
        (fun _ _ _ => measurable_const)
  let T_phi_of : ∀ (φ : SignVec K → DepPrefix (BitCellOut P.M_flat) K) (j' : ℕ)
      (h : Decidable (j' < g * rotStep r γ)),
      (specs_phi_of φ j' h).StopType → Fin m → HermitianMat (d_of j' h) ℂ := fun φ j' h =>
    match h with
    | Decidable.isTrue hj' => (opts ⟨j', hj'⟩).stopDriftOp (r := r) (g := g) (γ := γ)
        ⟨j' + 1, Nat.succ_lt_succ hj'⟩ (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) (y_phi φ)
    | Decidable.isFalse _ => fun _ _ => 0
  let d_ext : asc.Ω_pub → ℕ → Type := fun _ j' => d_of j' (Nat.decLt j' (g * rotStep r γ))
  let instFin_ext : ∀ ω j', Fintype (d_ext ω j') := fun _ j' => instFin_of j' (Nat.decLt j' (g * rotStep r γ))
  let instDec_ext : ∀ ω j', DecidableEq (d_ext ω j') := fun _ j' => instDec_of j' (Nat.decLt j' (g * rotStep r γ))
  let specs_phi : ∀ (φ : SignVec K → DepPrefix (BitCellOut P.M_flat) K) (j' : ℕ),
      @MeasReplayStepSpec K m (d_of j' (Nat.decLt j' (g * rotStep r γ)))
        (instFin_of j' (Nat.decLt j' (g * rotStep r γ))) (instDec_of j' (Nat.decLt j' (g * rotStep r γ))) :=
    fun φ j' => specs_phi_of φ j' (Nat.decLt j' (g * rotStep r γ))
  let T_phi : ∀ (φ : SignVec K → DepPrefix (BitCellOut P.M_flat) K) (j' : ℕ),
      (specs_phi φ j').StopType → Fin m → HermitianMat (d_of j' (Nat.decLt j' (g * rotStep r γ))) ℂ :=
    fun φ j' => T_phi_of φ j' (Nat.decLt j' (g * rotStep r γ))
  let specs : ∀ ω j', @MeasReplayStepSpec K m (d_ext ω j') (instFin_ext ω j') (instDec_ext ω j') :=
    fun ω j' => specs_phi (fun sv => asc.decodeHist K le_rfl ω sv) j'
  let T_op : ∀ ω j', (specs ω j').StopType → Fin m → HermitianMat (d_ext ω j') ℂ :=
    fun ω j' => T_phi (fun sv => asc.decodeHist K le_rfl ω sv) j'
  have hdec_elim : ∀ (j' : ℕ) (hj' : j' < g * rotStep r γ)
      (Q : Decidable (j' < g * rotStep r γ) → Prop),
      Q (Decidable.isTrue hj') → Q (Nat.decLt j' (g * rotStep r γ)) := fun j' hj' Q hQ => by
    have h : Nat.decLt j' (g * rotStep r γ) = Decidable.isTrue hj' := by
      cases Nat.decLt j' (g * rotStep r γ) with
      | isFalse hno => exact absurd hj' hno
      | isTrue _ => rfl
    rw [h]; exact hQ
  have hA_asc : ∫ ω, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
      frobSq (driftMatrix (rotp r g γ) (fun k i => f_val ω k i sv) ⟨g * rotStep r γ, Nat.lt_succ_self _⟩) ∂asc.pub = A :=
    m_hlaw_tr P asc (fun h => frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩))
  have hfb := @lem_feedback_noise_measurable r g K m γ Λ B hg hgr hγ0 hγ1 hΛ hB asc.Ω_pub asc.instMeas asc.pub asc.hpub
    P.bitStep P.bitCoord (mCoeff P asc) P.u ξ u_star C_su P.hu_pos hu_le hsu hCsu_nn
    hξ_pos hξ_le_u hξ_mono hξ_step 4 C_z C_β C_T C_hol (by norm_num) hCz_nn hCβ hCT hChol
    (fun a => (m_mCoeff_meas P asc a).aestronglyMeasurable)
    (m_hcoeff_sq hs_pos hB_r P asc) b f_val β_val (mZVal P asc)
    (fun ω i s₁ s₂ => by dsimp only [f_val]; rw [hm0, hm0])
    (fun ω i s₁ s₂ => by dsimp only [β_val]; rw [hm0, hm0]; congr 2; funext j; exact Fin.elim0 j)
    (fun k i sv => (asc.measurable_comp_decodeHist_all (fun φ => m_step k (P.yPastOf (P.bitToStepEquiv (φ sv)) k) i - b i)).aestronglyMeasurable)
    (fun k i sv => asc.integrable_comp_decodeHist_all (fun φ => (m_step k (P.yPastOf (P.bitToStepEquiv (φ sv)) k) i - b i) ^ 2))
    (fun k i sv => (asc.measurable_comp_decodeHist_all (fun φ => P.hVal k (P.yPastOf (P.bitToStepEquiv (φ sv)) k) i - m_step k (P.yPastOf (P.bitToStepEquiv (φ sv)) k) i)).aestronglyMeasurable)
    (fun k i sv => asc.integrable_comp_decodeHist_all (fun φ => (P.hVal k (P.yPastOf (P.bitToStepEquiv (φ sv)) k) i - m_step k (P.yPastOf (P.bitToStepEquiv (φ sv)) k) i) ^ 2))
    (fun k i sv => (m_mZVal_meas P asc k i sv).aestronglyMeasurable)
    (fun k i sv => m_integrable_of_bd ((m_mZVal_meas P asc k i sv).pow_const 2)
      (m_bd_sq (m_mZVal_bd P asc k i sv)))
    W E hE0 hW_nn hE_nn (m_hz_L2 hs_pos hB_r P asc W C_noise E hW_le_E hnoise_cond' hmesh)
    (fun j hj => by
      have h1 := hβ_bound j hj; dsimp only at h1; rw [← m_hlaw_tr P asc] at h1
      have hE_eq : E j = W + probExpect P.stepLaw (fun h =>
          V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i)) := by
        dsimp only [E]; simp [hj.ne']
      rw [hE_eq]; exact h1)
    d_ext instFin_ext instDec_ext specs
    -- hB_meas (automatic via discrete factorization `specs_phi`!)
    (fun r' _ x => (asc.measurable_comp_decodeHist_all (fun φ =>
      measPrefixAvg (specs_phi φ) r' (fun tp => replayRisk (uniformSigns K) (measPrefixState (specs_phi φ) r' tp) x))).aestronglyMeasurable)
    T_op
    -- hT_mean_int
    (fun ω j' hj' i sv => hdec_elim j' hj'
      (fun dec =>
        letI := instFin_of j' dec; letI := instDec_of j' dec
        Integrable (fun t => (((specs_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec).stateAt t sv).m *
          (T_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec t i).mat).trace.re)
          (specs_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec).stopMeasure)
      ((opts ⟨j', hj'⟩).stopDriftOp_mean_int (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩
        (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) (mYVal P asc ω) i sv))
    -- hT_sq_int
    (fun ω j' hj' i sv => hdec_elim j' hj'
      (fun dec =>
        letI := instFin_of j' dec; letI := instDec_of j' dec
        Integrable (fun t => (((specs_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec).stateAt t sv).m *
          ((T_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec t i).mat *
           (T_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec t i).mat)).trace.re)
          (specs_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec).stopMeasure)
      ((opts ⟨j', hj'⟩).stopDriftOp_sq_int (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩
        (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) (mYVal P asc ω) i sv))
    -- hT_sq_pub_int (automatic via discrete factorization `specs_phi`/`T_phi`!)
    (fun j' _ i sv => asc.integrable_comp_decodeHist_all (fun φ =>
      (specs_phi φ j').stepAvg (fun t => (((specs_phi φ j').stateAt t sv).m *
        ((T_phi φ j' t i).mat * (T_phi φ j' t i).mat)).trace.re)))
    -- hcausal
    (fun ω j' hj' a ha => hdec_elim j' hj'
      (fun dec =>
        letI := instFin_of j' dec; letI := instDec_of j' dec
        ∀ t sv, (specs_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec).stateAt t (flipSign a sv) =
          (specs_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec).stateAt t sv)
      (fun t sv => m_opt_causal P asc ω j' hj' (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) (opts ⟨j', hj'⟩) a ha t sv))
    -- hdrift_mean
    (fun ω j' hj' i sv => hdec_elim j' hj'
      (fun dec =>
        letI := instFin_of j' dec; letI := instDec_of j' dec
        (specs_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec).stepAvg (fun t =>
          (((specs_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec).stateAt t sv).m *
            (T_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec t i).mat).trace.re) =
          f_val ω ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i sv)
      (by
        rw [m_opt_drift_mean P asc ω j' hj' (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) (opts ⟨j', hj'⟩) i sv]
        exact hopt_mean ⟨j', hj'⟩ (P.yPastOf (mTrOf P asc ω sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩) i))
    -- hdrift_sq
    (fun j' hj' => by
      have h1 := hopt_sq ⟨j', hj'⟩; dsimp only at h1
      rw [← m_hlaw_tr P asc] at h1
      have hE_eq : E ⟨j' + 1, Nat.succ_lt_succ hj'⟩ = W + probExpect P.stepLaw (fun h =>
          V_step ⟨j' + 1, Nat.succ_lt_succ hj'⟩ (P.yPastOf h ⟨j' + 1, Nat.succ_lt_succ hj'⟩) - v +
            vecNormSq (fun i => m_step ⟨j' + 1, Nat.succ_lt_succ hj'⟩ (P.yPastOf h ⟨j' + 1, Nat.succ_lt_succ hj'⟩) i - b i)) := by
        dsimp only [E]; simp
      rw [← hE_eq] at h1
      refine le_trans (le_of_eq ?_) h1
      dsimp only [mExpect]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      refine hdec_elim j' hj'
        (fun dec =>
          letI := instFin_of j' dec; letI := instDec_of j' dec
          (specs_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec).stepAvg (fun t =>
            ∑ i : Fin m, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
              (((specs_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec).stateAt t sv).m *
                ((T_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec t i).mat *
                 (T_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec t i).mat)).trace.re) =
            ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * ∑ i : Fin m,
              (opts ⟨j', hj'⟩).avgDriftSq (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩
                (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) (P.yPastOf (mTrOf P asc ω sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩) i) ?_
      dsimp only [specs_phi_of, T_phi_of, d_of, instFin_of, instDec_of]
      have hsq_i := fun i sv => (opts ⟨j', hj'⟩).stopDriftOp_sq_int (r := r) (g := g) (γ := γ)
        ⟨j' + 1, Nat.succ_lt_succ hj'⟩ (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) (mYVal P asc ω) i sv
      rw [MeasReplayStepSpec.stepAvg_finsetSum _ Finset.univ _ (fun i _ =>
        integrable_finsetSum Finset.univ fun sv _ => (hsq_i i sv).const_mul _)]
      have hinner : ∀ i : Fin m,
          ((opts ⟨j', hj'⟩).toMeasReplayStepSpec (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩
            (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) (y_phi (fun sv' => asc.decodeHist K le_rfl ω sv'))).stepAvg (fun t =>
            ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
              ((((opts ⟨j', hj'⟩).toMeasReplayStepSpec (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩
                (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) (y_phi (fun sv' => asc.decodeHist K le_rfl ω sv'))).stateAt t sv).m *
                (((opts ⟨j', hj'⟩).stopDriftOp (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩
                  (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) (y_phi (fun sv' => asc.decodeHist K le_rfl ω sv')) t i).mat *
                 ((opts ⟨j', hj'⟩).stopDriftOp (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩
                  (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) (y_phi (fun sv' => asc.decodeHist K le_rfl ω sv')) t i).mat)).trace.re) =
          ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
            (opts ⟨j', hj'⟩).avgDriftSq (r := r) (g := g) (γ := γ) ⟨j' + 1, Nat.succ_lt_succ hj'⟩
              (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) (P.yPastOf (mTrOf P asc ω sv) ⟨j' + 1, Nat.succ_lt_succ hj'⟩) i := fun i => by
        rw [MeasReplayStepSpec.stepAvg_finsetSum _ Finset.univ _ (fun sv _ => (hsq_i i sv).const_mul _)]
        refine Finset.sum_congr rfl fun sv _ => ?_
        rw [MeasReplayStepSpec.stepAvg_smul]
        congr 1
        exact m_opt_drift_sq P asc ω j' hj' (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) (opts ⟨j', hj'⟩) i sv
      rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_comm]
      exact Finset.sum_congr rfl fun sv _ => (Finset.mul_sum _ _ _).symm)
    -- hopt
    (fun j' hj' => hdec_elim j' hj'
      (fun dec =>
        letI := instFin_of j' dec; letI := instDec_of j' dec
        (∀ ω, ∃ (σ₀ : @MState (d_of j' dec) (instFin_of j' dec) (instDec_of j' dec))
            (H₀ : HermitianMat (d_of j' dec) ℂ) (α : SignVec K → ℝ) (T_field : Fin m → HermitianMat (d_of j' dec) ℂ),
          specs_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec =
            @MeasReplayStepSpec.field K m (d_of j' dec) (instFin_of j' dec) (instDec_of j' dec) σ₀ H₀
              (32 * (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) ^ 2 / γ)
              (fun i sv => pathPred (rotp r g γ)
                (fun k i' => b i' + f_val ω k i' sv + β_val ω k i' sv + mNVal P asc ω k i' sv + mZVal P asc ω k i' sv)
                ⟨j' + 1, Nat.succ_lt_succ hj'⟩ i)
              T_field α ∧
          (∀ t, T_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec t = T_field)) ∨
        ((∀ ω, (specs_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec).isHolevo) ∧
         (∀ ω, Integrable (fun t => WUP.InfoGain.holevoInfo (uniformSigns K)
           ((specs_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec).stateAt t))
           (specs_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec).stopMeasure) ∧
         Integrable (fun ω => (specs_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec).stepAvg
           (fun t => WUP.InfoGain.holevoInfo (uniformSigns K)
             ((specs_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec).stateAt t))) asc.pub ∧
         (∫ ω, (specs_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec).stepAvg
           (fun t => WUP.InfoGain.holevoInfo (uniformSigns K)
             ((specs_phi_of (fun sv' => asc.decodeHist K le_rfl ω sv') j' dec).stateAt t)) ∂asc.pub) ≤
           C_hol * (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) ^ 2 * E ⟨j' + 1, Nat.succ_lt_succ hj'⟩))
      (by
        dsimp only [specs_phi_of, T_phi_of, d_of, instFin_of, instDec_of]
        exact m_opt_hopt P asc j' hj' (ξ ⟨j' + 1, Nat.succ_lt_succ hj'⟩) C_hol
          (E ⟨j' + 1, Nat.succ_lt_succ hj'⟩) (opts ⟨j', hj'⟩) b f_val β_val hy_decomp
          (fun Stop instMeas q hq τ hτ_meas T_op' hT_m hT_sq heq => by
            have h := hopt_hol ⟨j', hj'⟩ Stop instMeas q hq τ hτ_meas T_op' hT_m hT_sq heq
            dsimp only [E]; simp only [Nat.succ_ne_zero, ↓reduceIte]; exact h)))
  dsimp only at hfb
  rw [hA_asc] at hfb
  exact hfb

/-! ### Parts 2–4 Pure `P.stepLaw` Helpers & Main Theorem `prop_feedback_rates_general_measurable` -/

private lemma sum_Ico_sub_telescope_meas (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (f (t + 1) - f t) = f b - f a := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; simp
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hab', ih hab']; ring

private lemma m_hpt_sum {r g m B : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (P : FeedbackProtocol r g m B γ)
    (b : Fin m → ℝ) (V_ω v W : ℝ)
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (hm0 : ∀ y_past, m_step 0 y_past = b)
    (V_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → ℝ)
    (hV_ge : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val → ∀ y_past, v ≤ V_step j y_past)
    (hΔ_bound : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val → ∀ (y_past : Fin j.val → Fin m → ℝ),
      let y_ext : Fin (g * rotStep r γ + 1) → Fin m → ℝ :=
        fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
      let cHat := pathPred (rotp r g γ) y_ext j
      let Δ_j := (V_step j y_past + ∑ i : Fin m, (m_step j y_past i - cHat i) ^ 2) -
        (V_ω + ∑ i : Fin m, (b i - cHat i) ^ 2)
      let e_j := V_step j y_past - v + vecNormSq (fun i => m_step j y_past i - b i)
      Δ_j ≤ γ * (W + e_j) / 8)
    (h : DepPrefix P.StepOut (g * rotStep r γ + 1)) :
    let s := rotStep r γ
    let T := g * s
    let p := rotp r g γ
    let f_step : DepPrefix P.StepOut (T + 1) → Fin (T + 1) → Fin m → ℝ :=
      fun h k i => m_step k (P.yPastOf h k) i - b i
    let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
    frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩) +
    (27 / 32 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
      pathWeight p j * (V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)) ≤
    (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
      pathWeight p j * (V_ω - v + γ * W / 8)) -
    2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
      ∑ k ∈ Finset.univ.filter (· < j),
        pathGram p j k * vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i) -
    2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
      pathGram p j 0 * vecDot (f_step h j) β₀ -
    2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
      ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
        pathGram p j k * vecDot (f_step h j)
          (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i) := by
  intro s T p f_step β₀
  have hsched := circular_rotation_schedule r g γ hg hgr hγ0 hγ1
  have he_nn : ∀ (j : Fin (T + 1)), 0 < j.val → ∀ h',
      0 ≤ V_step j (P.yPastOf h' j) - v + vecNormSq (fun i => m_step j (P.yPastOf h' j) i - b i) := fun j hj h' =>
    add_nonneg (sub_nonneg.mpr (hV_ge j hj _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hstep_j : ∀ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
      frobSq (driftMatrix p (f_step h) j) - frobSq (driftMatrix p (f_step h) ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) +
        (27 / 32 : ℝ) * (pathWeight p j * (V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j))) ≤
      pathWeight p j * (V_ω - v + γ * W / 8) -
      2 * ∑ k ∈ Finset.univ.filter (· < j),
        pathGram p j k * vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i) -
      2 * (pathGram p j 0 * vecDot (f_step h j) β₀) -
      2 * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
        pathGram p j k * vecDot (f_step h j)
          (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i) := by
    intro j hj
    have hjpos : 0 < j.val := (Finset.mem_filter.mp hj).2
    have hgeom := hsched.2.1 j hjpos
    have hw_pos : 0 < pathWeight p j := lt_of_lt_of_le (by positivity) hgeom.2.2.2.2.1
    have hp_sq_le : vecNormSq (p j) ≤ pathWeight p j / 32 := hgeom.2.2.2.2.2.2.2.1
    have haff := affine_path_unified_bound p b (fun k => m_step k (P.yPastOf h k)) (P.yOf h)
      j hjpos hw_pos.ne' V_ω (V_step j (P.yPastOf h j))
    have hpred_eq : pathPred (rotp r g γ) (P.yOf h) j =
        pathPred (rotp r g γ) (fun k i => if hk : k.val < j.val then P.yPastOf h j ⟨k.val, hk⟩ i else 0) j := by
      funext i; unfold pathPred; refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : k.val < j.val := (Finset.mem_filter.mp hk).2
      simp [hlt, FeedbackProtocol.yPastOf]
    have hΔ := hΔ_bound j hjpos (P.yPastOf h j)
    dsimp only at hΔ; rw [← hpred_eq] at hΔ
    have he_ge_f : vecNormSq (f_step h j) ≤ V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j) := by
      linarith [hV_ge j hjpos (P.yPastOf h j)]
    have he_nn' : 0 ≤ V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j) := he_nn j hjpos h
    have hsplit_k : ∑ k ∈ Finset.univ.filter (· < j),
          pathGram p j k * vecDot (f_step h j) (fun i => P.yOf h k i - m_step k (P.yPastOf h k) i) =
        (∑ k ∈ Finset.univ.filter (· < j),
          pathGram p j k * vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) +
        pathGram p j 0 * vecDot (f_step h j) β₀ +
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
          pathGram p j k * vecDot (f_step h j)
            (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i) := by
      have hadd : ∀ k : Fin (T + 1),
          vecDot (f_step h j) (fun i => P.yOf h k i - m_step k (P.yPastOf h k) i) =
          vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i) +
          vecDot (f_step h j) (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i) := fun k => by
        unfold vecDot; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hadd, mul_add, Finset.sum_add_distrib]; rw [add_assoc]; congr 1
      have hfilt_split : Finset.univ.filter (· < j) =
          insert 0 (Finset.univ.filter fun k : Fin (T + 1) => 0 < k.val ∧ k < j) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.val_zero, Fin.lt_def]
        constructor
        · intro hk; rcases Nat.eq_zero_or_pos k.val with h0 | hp
          · left; exact h0
          · right; exact ⟨hp, hk⟩
        · rintro (h0 | ⟨_, hk⟩)
          · omega
          · exact hk
      have hnot0 : (0 : Fin (T + 1)) ∉ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j) := by simp
      rw [hfilt_split, Finset.sum_insert hnot0]; congr 1; congr 1
      have hβ0_eq : (fun i => P.hVal 0 (P.yPastOf h 0) i - m_step 0 (P.yPastOf h 0) i) = β₀ := by
        funext i; dsimp only [β₀]; rw [hm0]; congr 2; funext x; exact Fin.elim0 x
      rw [hβ0_eq]
    dsimp only at haff; rw [hsplit_k] at haff
    have hfn_nn : 0 ≤ vecNormSq (f_step h j) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : vecNormSq (p j) * vecNormSq (f_step h j) ≤
        (pathWeight p j / 32) * (V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)) :=
      mul_le_mul hp_sq_le he_ge_f hfn_nn (by positivity)
    have h2 : pathWeight p j * ((V_step j (P.yPastOf h j) + ∑ i : Fin m, (m_step j (P.yPastOf h j) i - pathPred p (P.yOf h) j i) ^ 2) -
        (V_ω + ∑ i : Fin m, (b i - pathPred p (P.yOf h) j i) ^ 2)) ≤
        pathWeight p j * (γ * W / 8) + (1 / 8 : ℝ) * (pathWeight p j * (V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j))) := by
      have hΔw := mul_le_mul_of_nonneg_left hΔ hw_pos.le
      have hγ_le : pathWeight p j * (γ * (V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)) / 8) ≤
          (1 / 8 : ℝ) * (pathWeight p j * (V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j))) := by
        nlinarith [mul_nonneg hw_pos.le he_nn']
      linarith
    dsimp only [f_step] at haff ⊢; linarith
  have hF0 : frobSq (driftMatrix p (f_step h) 0) = 0 := by
    unfold frobSq driftMatrix
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun i _ => ?_
    have hle0 : Finset.univ.filter (· ≤ (0 : Fin (T + 1))) = {0} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff, Fin.val_zero]; omega
    rw [hle0, Finset.sum_singleton]; dsimp only [f_step]; rw [hm0]; simp
  have htele_F : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        (frobSq (driftMatrix p (f_step h) j) - frobSq (driftMatrix p (f_step h) ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)) =
      frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩) := by
    let gF : ℕ → ℝ := fun t => if ht : t < T + 1 then frobSq (driftMatrix p (f_step h) ⟨t, ht⟩) else 0
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          (frobSq (driftMatrix p (f_step h) j) - frobSq (driftMatrix p (f_step h) ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)) =
        ∑ t ∈ Finset.Ico 0 T, (gF (t + 1) - gF t) := by
      refine Finset.sum_bij (fun j _ => j.val - 1)
        (fun j hj => Finset.mem_Ico.mpr ⟨Nat.zero_le _, by have := (Finset.mem_filter.mp hj).2; have := j.isLt; dsimp only [T, s] at *; omega⟩)
        (fun j₁ hj₁ j₂ hj₂ heq => Fin.ext (by
          have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2; omega))
        (fun t ht => ⟨⟨t + 1, by have := (Finset.mem_Ico.mp ht).2; dsimp only [T, s] at *; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos t⟩, by simp⟩)
        (fun j hj => by
          have hjpos := (Finset.mem_filter.mp hj).2
          have hjlt : j.val - 1 + 1 < T + 1 := by have := j.isLt; dsimp only [T, s] at *; omega
          have hjlt2 : j.val - 1 < T + 1 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
          dsimp only [gF]; simp only [hjlt, hjlt2, ↓reduceDIte]
          congr 1; exact congrArg (fun x => frobSq (driftMatrix p (f_step h) x)) (Fin.ext (by dsimp only; omega)))
    rw [hbij, sum_Ico_sub_telescope_meas gF (Nat.zero_le T)]
    dsimp only [gF]; simp only [Nat.lt_succ_self T, Nat.zero_lt_succ T, ↓reduceDIte]
    change frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩) - frobSq (driftMatrix p (f_step h) 0) = _
    rw [hF0, sub_zero]
  have hsum := Finset.sum_le_sum hstep_j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, htele_F] at hsum
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  exact hsum

private lemma m_hβ0_term {r g m B : ℕ} {γ : ℝ}
    (P : FeedbackProtocol r g m B γ) (b : Fin m → ℝ)
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (hm0 : ∀ y_past, m_step 0 y_past = b) :
    let s := rotStep r γ
    let T := g * s
    let p := rotp r g γ
    let f_step : DepPrefix P.StepOut (T + 1) → Fin (T + 1) → Fin m → ℝ :=
      fun h k i => m_step k (P.yPastOf h k) i - b i
    let A : ℝ := probExpect P.stepLaw (fun h => frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩))
    let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
    probExpect P.stepLaw (fun h =>
      -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        pathGram p j 0 * vecDot (f_step h j) β₀)) ≤
      (1 / 4 : ℝ) * A + 64 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
  intro s T p f_step A β₀
  have hpt_β0 : ∀ h : DepPrefix P.StepOut (T + 1),
      -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        pathGram p j 0 * vecDot (f_step h j) β₀) ≤
      (1 / 4 : ℝ) * frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩) +
        64 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
    intro h
    have hinner_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          pathGram p j 0 * vecDot (f_step h j) β₀ =
        ∑ q : Fin (g + 1), ∑ i : Fin m,
          driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩ q i * (p 0 q * β₀ i) := by
      have hall : Finset.univ.filter (· ≤ (⟨T, Nat.lt_succ_self T⟩ : Fin (g * rotStep r γ + 1))) = Finset.univ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
        exact Nat.lt_succ_iff.mp k.isLt
      have hadd0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            pathGram p j 0 * vecDot (f_step h j) β₀ =
          ∑ j : Fin (T + 1), pathGram p j 0 * vecDot (f_step h j) β₀ := by
        have hsplit : (Finset.univ : Finset (Fin (T + 1))) =
            insert 0 (Finset.univ.filter fun j : Fin (T + 1) => 0 < j.val) := by
          ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
            Fin.ext_iff, Fin.val_zero]; exact Nat.eq_zero_or_pos j.val
        have h0 : vecDot (f_step h 0) β₀ = 0 := by
          unfold vecDot; refine Finset.sum_eq_zero fun i _ => ?_
          dsimp only [f_step]; rw [hm0]; ring
        conv_rhs => rw [hsplit, Finset.sum_insert (by simp), h0, mul_zero, zero_add]
      rw [hadd0]; unfold driftMatrix pathGram vecDot
      rw [Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by rw [hall]]
      calc ∑ j : Fin (T + 1), (∑ q : Fin (g + 1), p j q * p 0 q) * ∑ i : Fin m, f_step h j i * β₀ i
          = ∑ j : Fin (T + 1), ∑ q : Fin (g + 1), ∑ i : Fin m, (p j q * f_step h j i) * (p 0 q * β₀ i) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ q : Fin (g + 1), ∑ i : Fin m, (∑ j : Fin (T + 1), p j q * f_step h j i) * (p 0 q * β₀ i) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    rw [hinner_eq]
    have hp0_norm : ∑ q : Fin (g + 1), ∑ i : Fin m, (p 0 q * β₀ i) ^ 2 = 16 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
      have h1 : ∑ q : Fin (g + 1), ∑ i : Fin m, (p 0 q * β₀ i) ^ 2 = vecNormSq (p 0) * vecNormSq β₀ := by
        unfold vecNormSq; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1, rotp_zero_normSq]
    have hamgm : ∀ q i, -(2 * (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩ q i * (p 0 q * β₀ i))) ≤
        (1 / 4 : ℝ) * (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 + 4 * (p 0 q * β₀ i) ^ 2 :=
      fun q i => by nlinarith [sq_nonneg ((1 / 2 : ℝ) * driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩ q i + 2 * (p 0 q * β₀ i))]
    have hsum : ∑ q : Fin (g + 1), ∑ i : Fin m, -(2 * (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩ q i * (p 0 q * β₀ i))) ≤
        ∑ q : Fin (g + 1), ∑ i : Fin m, ((1 / 4 : ℝ) * (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 + 4 * (p 0 q * β₀ i) ^ 2) :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun i _ => hamgm q i
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    rw [hp0_norm] at hsum
    have h64 : 4 * (16 * (r : ℝ) ^ 2 * vecNormSq β₀) = 64 * (r : ℝ) ^ 2 * vecNormSq β₀ := by ring
    unfold frobSq; linarith
  calc probExpect P.stepLaw (fun h => -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          pathGram p j 0 * vecDot (f_step h j) β₀))
      ≤ probExpect P.stepLaw (fun h => (1 / 4 : ℝ) * frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩) +
          64 * (r : ℝ) ^ 2 * vecNormSq β₀) := probExpect_mono P.stepLaw hpt_β0
    _ = (1 / 4 : ℝ) * A + 64 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
        rw [probExpect_add, probExpect_smul, probExpect_const]

private lemma m_hβk_term {r g m B : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hs_pos : 0 < (rotStep r γ : ℝ))
    (P : FeedbackProtocol r g m B γ)
    (u_star : ℝ) (hu_le : ∀ k, P.u k ≤ u_star)
    (b : Fin m → ℝ) (v W C_β : ℝ)
    (hW_nn : 0 ≤ W) (hCβ : 0 ≤ C_β)
    (hsu : (rotStep r γ : ℝ) * u_star ^ 2 ≤ 1 / (16 * (1 + C_β)))
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (V_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → ℝ)
    (hV_ge : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val → ∀ y_past, v ≤ V_step j y_past)
    (hβ_bound : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val →
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      probExpect P.stepLaw (fun h =>
        vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) ≤
        C_β * (P.u j) ^ 4 * E_j) :
    let s := rotStep r γ
    let T := g * s
    let p := rotp r g γ
    let C_su : ℝ := 1 / (16 * (1 + C_β))
    let E : Fin (T + 1) → ℝ := fun k =>
      if k.val = 0 then W
      else W + probExpect P.stepLaw (fun h =>
        V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
    let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
    let f_step : DepPrefix P.StepOut (T + 1) → Fin (T + 1) → Fin m → ℝ :=
      fun h k i => m_step k (P.yPastOf h k) i - b i
    probExpect P.stepLaw (fun h =>
      -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
          pathGram p j k * vecDot (f_step h j)
            (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))) ≤
      ((1 + C_β) / 512) * γ ^ 2 * C_su * D := by
  intro s T p C_su E D f_step
  have hsched := circular_rotation_schedule r g γ hg hgr hγ0 hγ1
  have hu_star_pos : 0 < u_star := lt_of_lt_of_le (P.hu_pos 0) (hu_le 0)
  have hCsu_nn : 0 ≤ C_su := by dsimp only [C_su]; positivity
  have he_nn : ∀ (j : Fin (T + 1)), 0 < j.val → ∀ h,
      0 ≤ V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i) := fun j hj h =>
    add_nonneg (sub_nonneg.mpr (hV_ge j hj _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hW_le_E : ∀ k : Fin (T + 1), W ≤ E k := fun k => by
    dsimp only [E]; split_ifs with hk0
    · exact le_rfl
    · linarith [probExpect_nonneg P.stepLaw (he_nn k (Nat.pos_of_ne_zero hk0))]
  have hE_nn : ∀ k : Fin (T + 1), 0 ≤ E k := fun k => le_trans hW_nn (hW_le_E k)
  have hpair : ∀ (j k : Fin (T + 1)), 0 < j.val → 0 < k.val → k < j →
      probExpect P.stepLaw (fun h =>
        -(2 * (pathGram p j k * vecDot (f_step h j)
          (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)))) ≤
      if pathGram p j k = 0 then 0
      else (γ ^ 2 / 1024) * u_star ^ 2 * (E j + C_β * E k) := by
    intro j k hjpos hkpos _
    split_ifs with hK0
    · simp [hK0, probExpect_const]
    · have hK_abs : |pathGram p j k| ≤ γ ^ 2 / 1024 := by
        have hnorm_j := (hsched.2.1 j hjpos).2.2.2.1
        have hnorm_k := (hsched.2.1 k hkpos).2.2.2.1
        have hcs : |pathGram p j k| ≤ Real.sqrt (vecNormSq (p j)) * Real.sqrt (vecNormSq (p k)) := by
          unfold pathGram vecDot vecNormSq
          have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (p j) (p k)
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact Real.sqrt_le_sqrt hsq
        calc |pathGram p j k|
            ≤ Real.sqrt (vecNormSq (p j)) * Real.sqrt (vecNormSq (p k)) := hcs
          _ ≤ (γ / 32) * (γ / 32) := mul_le_mul hnorm_j hnorm_k (Real.sqrt_nonneg _) (by positivity)
          _ = γ ^ 2 / 1024 := by ring
      have hpt : ∀ h : DepPrefix P.StepOut (T + 1),
          -(2 * (pathGram p j k * vecDot (f_step h j)
            (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))) ≤
          (γ ^ 2 / 1024) * (u_star ^ 2 * vecNormSq (f_step h j) +
            (u_star ^ 2)⁻¹ * vecNormSq (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)) := by
        intro h
        have h2dot : 2 * |vecDot (f_step h j) (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)| ≤
            u_star ^ 2 * vecNormSq (f_step h j) +
            (u_star ^ 2)⁻¹ * vecNormSq (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i) := by
          unfold vecDot vecNormSq
          have htri := Finset.abs_sum_le_sum_abs (fun i => f_step h j i * (P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)) Finset.univ
          calc 2 * |∑ i : Fin m, f_step h j i * (P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)|
              ≤ ∑ i : Fin m, 2 * |f_step h j i * (P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)| := by
                rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left htri (by norm_num)
            _ ≤ ∑ i : Fin m, (u_star ^ 2 * (f_step h j i) ^ 2 +
                  (u_star ^ 2)⁻¹ * (P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i) ^ 2) := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [abs_mul]
                have hsq := sq_nonneg (u_star * |f_step h j i| - u_star⁻¹ * |P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i|)
                have hcancel : u_star * u_star⁻¹ = 1 := mul_inv_cancel₀ hu_star_pos.ne'
                have hinv2 : (u_star⁻¹) ^ 2 = (u_star ^ 2)⁻¹ := inv_pow u_star 2
                have hid : (u_star * |f_step h j i| - u_star⁻¹ * |P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i|) ^ 2 =
                    u_star ^ 2 * |f_step h j i| ^ 2 + (u_star⁻¹) ^ 2 * |P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i| ^ 2 -
                    2 * (u_star * u_star⁻¹) * (|f_step h j i| * |P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i|) := by ring
                rw [hcancel, mul_one, hinv2, sq_abs, sq_abs] at hid; linarith
            _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have h1 : -(2 * (pathGram p j k * vecDot (f_step h j)
            (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))) ≤
            |pathGram p j k| * (2 * |vecDot (f_step h j)
              (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)|) := by
          have hle := neg_le_abs (2 * (pathGram p j k * vecDot (f_step h j)
            (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)))
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle; linarith
        exact h1.trans (mul_le_mul hK_abs h2dot (by positivity) (by positivity))
      have hEj_ge : probExpect P.stepLaw (fun h => vecNormSq (f_step h j)) ≤ E j := by
        have hE_eq : E j = W + probExpect P.stepLaw (fun h =>
            V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)) := by
          dsimp only [E, f_step]; simp [hjpos.ne']
        rw [hE_eq]
        have h1 := probExpect_mono P.stepLaw fun h => show vecNormSq (f_step h j) ≤
            V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j) by linarith [hV_ge j hjpos (P.yPastOf h j)]
        linarith
      have hβk_ge : (u_star ^ 2)⁻¹ * probExpect P.stepLaw (fun h =>
            vecNormSq (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)) ≤
          C_β * u_star ^ 2 * E k := by
        have h1 := hβ_bound k hkpos
        have hEk_eq : E k = W + probExpect P.stepLaw (fun h =>
            V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i)) := by
          dsimp only [E]; simp [hkpos.ne']
        rw [← hEk_eq] at h1
        have hu4 : (P.u k) ^ 4 ≤ u_star ^ 4 := pow_le_pow_left₀ (P.hu_pos k).le (hu_le k) 4
        calc (u_star ^ 2)⁻¹ * probExpect P.stepLaw (fun h =>
                vecNormSq (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))
            ≤ (u_star ^ 2)⁻¹ * (C_β * (P.u k) ^ 4 * E k) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ (u_star ^ 2)⁻¹ * (C_β * u_star ^ 4 * E k) := by gcongr; exact hE_nn k
          _ = C_β * u_star ^ 2 * E k := by field_simp [hu_star_pos.ne']
      calc probExpect P.stepLaw (fun h => -(2 * (pathGram p j k * vecDot (f_step h j)
              (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))))
          ≤ probExpect P.stepLaw (fun h => (γ ^ 2 / 1024) * (u_star ^ 2 * vecNormSq (f_step h j) +
              (u_star ^ 2)⁻¹ * vecNormSq (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))) :=
            probExpect_mono P.stepLaw hpt
        _ = (γ ^ 2 / 1024) * (u_star ^ 2 * probExpect P.stepLaw (fun h => vecNormSq (f_step h j)) +
              (u_star ^ 2)⁻¹ * probExpect P.stepLaw (fun h =>
                vecNormSq (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))) := by
            rw [probExpect_smul, probExpect_add, probExpect_smul, probExpect_smul]
        _ ≤ (γ ^ 2 / 1024) * (u_star ^ 2 * E j + C_β * u_star ^ 2 * E k) := by gcongr
        _ = (γ ^ 2 / 1024) * u_star ^ 2 * (E j + C_β * E k) := by ring
  have hpull : probExpect P.stepLaw (fun h =>
        -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
            pathGram p j k * vecDot (f_step h j)
              (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
          probExpect P.stepLaw (fun h =>
            -(2 * (pathGram p j k * vecDot (f_step h j)
              (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)))) := by
    unfold probExpect
    have h1 : ∀ h, (P.stepLaw h : ℝ) * -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
          pathGram p j k * vecDot (f_step h j) (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
            (P.stepLaw h : ℝ) * -(2 * (pathGram p j k * vecDot (f_step h j)
              (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))) := fun h => by
      rw [mul_neg, ← mul_assoc, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [h1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [hpull]
  have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
          probExpect P.stepLaw (fun h =>
            -(2 * (pathGram p j k * vecDot (f_step h j)
              (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)))) ≤
      (γ ^ 2 / 1024) * u_star ^ 2 *
        ((∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
              if pathGram p j k = 0 then (0 : ℝ) else E j) +
         C_β * (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
              if pathGram p j k = 0 then (0 : ℝ) else E k)) := by
    have h1 := Finset.sum_le_sum (s := Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val)) fun j hj =>
      Finset.sum_le_sum (s := Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j)) fun k hk =>
        hpair j k (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2
    refine h1.trans (le_of_eq ?_)
    rw [mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  have hpart1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
          (if pathGram p j k = 0 then (0 : ℝ) else E j) ≤
      (2 * (s : ℝ)) * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjpos := (Finset.mem_filter.mp hj).2
    have hsub : (Finset.univ.filter fun k : Fin (T + 1) => (0 < k.val ∧ k < j) ∧ pathGram p j k ≠ 0) ⊆
        (Finset.univ.filter fun k : Fin (T + 1) => k < j ∧ pathGram p j k ≠ 0) :=
      fun k hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact ⟨hk.1.2, hk.2⟩
    have hrew : ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
          (if pathGram p j k = 0 then (0 : ℝ) else E j) =
        ((Finset.univ.filter fun k : Fin (T + 1) => (0 < k.val ∧ k < j) ∧ pathGram p j k ≠ 0).card : ℝ) * E j := by
      have hite : ∀ k, (if pathGram p j k = 0 then (0 : ℝ) else E j) =
          if pathGram p j k ≠ 0 then E j else 0 := fun k => by by_cases h : pathGram p j k = 0 <;> simp [h]
      simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1; exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by ext k; simp [and_assoc]))
    rw [hrew]
    have hcard : ((Finset.univ.filter fun k : Fin (T + 1) => (0 < k.val ∧ k < j) ∧ pathGram p j k ≠ 0).card : ℝ) ≤
        2 * (s : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (rotp_prev_neighbors_card_le hg hgr hγ0 hγ1 j hjpos)
    exact mul_le_mul_of_nonneg_right hcard (hE_nn j)
  have hpart2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
          (if pathGram p j k = 0 then (0 : ℝ) else E k) ≤
      (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val), E k := by
    have hswap : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
            (if pathGram p j k = 0 then (0 : ℝ) else E k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => k < j),
            (if pathGram p j k = 0 then (0 : ℝ) else E k) := by
      trans ∑ j : Fin (T + 1), ∑ k : Fin (T + 1),
          if 0 < j.val ∧ 0 < k.val ∧ k < j then (if pathGram p j k = 0 then (0 : ℝ) else E k) else 0
      · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun k _ => by simp [hj]
        · exact (Finset.sum_eq_zero fun k _ => by simp [hj]).symm
      · rw [Finset.sum_comm, Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with hk
        · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hkj : k < j
          · have hjpos : 0 < j.val := lt_trans hk hkj; simp [hk, hkj, hjpos]
          · simp [hkj]
        · exact Finset.sum_eq_zero fun j _ => by simp [hk]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkpos := (Finset.mem_filter.mp hk).2
    have hrew : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => k < j),
          (if pathGram p j k = 0 then (0 : ℝ) else E k) =
        ((Finset.univ.filter fun j : Fin (T + 1) => k < j ∧ pathGram p j k ≠ 0).card : ℝ) * E k := by
      have hite : ∀ j, (if pathGram p j k = 0 then (0 : ℝ) else E k) =
          if pathGram p j k ≠ 0 then E k else 0 := fun j => by by_cases h : pathGram p j k = 0 <;> simp [h]
      simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1; exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by ext j; simp))
    rw [hrew]
    have hcard : ((Finset.univ.filter fun j : Fin (T + 1) => k < j ∧ pathGram p j k ≠ 0).card : ℝ) ≤
        2 * (s : ℝ) := by
      exact_mod_cast rotp_next_neighbors_card_le hg hgr hγ0 hγ1 k hkpos
    exact mul_le_mul_of_nonneg_right hcard (hE_nn k)
  have hsumE_le_D : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j ≤ D := by
    dsimp only [D]; linarith [mul_nonneg hs_pos.le hW_nn]
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
          probExpect P.stepLaw (fun h =>
            -(2 * (pathGram p j k * vecDot (f_step h j)
              (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))))
      ≤ (γ ^ 2 / 1024) * u_star ^ 2 *
          ((2 * (s : ℝ)) * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j +
           C_β * ((2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val), E k)) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left (add_le_add hpart1 (mul_le_mul_of_nonneg_left hpart2 hCβ)) (by positivity))
    _ = ((1 + C_β) / 512) * γ ^ 2 * ((s : ℝ) * u_star ^ 2) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j := by ring
    _ ≤ ((1 + C_β) / 512) * γ ^ 2 * C_su * D := by
        have hc : 0 ≤ ((1 + C_β) / 512) * γ ^ 2 := by positivity
        have h1 : ((1 + C_β) / 512) * γ ^ 2 * ((s : ℝ) * u_star ^ 2) ≤ ((1 + C_β) / 512) * γ ^ 2 * C_su :=
          mul_le_mul_of_nonneg_left hsu hc
        exact mul_le_mul h1 hsumE_le_D (Finset.sum_nonneg fun j _ => hE_nn j) (mul_nonneg hc hCsu_nn)

private lemma m_part3_A_mBar {r g m B : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (P : FeedbackProtocol r g m B γ)
    (b : Fin m → ℝ) (V_ω v W C_β : ℝ)
    (hv_le : v ≤ V_ω) (hW_nn : 0 ≤ W) (hCβ : 0 ≤ C_β)
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (V_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → ℝ)
    (hV_ge : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val → ∀ y_past, v ≤ V_step j y_past)
    (hrow_noise :
      let s := rotStep r γ
      let T := g * s
      let p := rotp r g γ
      let E : Fin (T + 1) → ℝ := fun k =>
        if k.val = 0 then W
        else W + probExpect P.stepLaw (fun h =>
          V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
      let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
      let f_step : DepPrefix P.StepOut (T + 1) → Fin (T + 1) → Fin m → ℝ :=
        fun h k i => m_step k (P.yPastOf h k) i - b i
      let A : ℝ := probExpect P.stepLaw (fun h => frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩))
      2 * |∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (· < j),
          pathGram p j k * probExpect P.stepLaw (fun h =>
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i))| ≤
        (1 / 8192 : ℝ) * (A + γ ^ 2 * D))
    (htele :
      let s := rotStep r γ
      let T := g * s
      let p := rotp r g γ
      let C_su : ℝ := 1 / (16 * (1 + C_β))
      let E : Fin (T + 1) → ℝ := fun k =>
        if k.val = 0 then W
        else W + probExpect P.stepLaw (fun h =>
          V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
      let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
      let f_step : DepPrefix P.StepOut (T + 1) → Fin (T + 1) → Fin m → ℝ :=
        fun h k i => m_step k (P.yPastOf h k) i - b i
      let A : ℝ := probExpect P.stepLaw (fun h => frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩))
      let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
      A + (27 / 32 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          pathWeight p j * probExpect P.stepLaw (fun h =>
            V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)) ≤
        (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          pathWeight p j * (V_ω - v + γ * W / 8)) +
        2 * |∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          ∑ k ∈ Finset.univ.filter (· < j),
            pathGram p j k * probExpect P.stepLaw (fun h =>
              vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i))| +
        ((1 / 4 : ℝ) * A + 64 * (r : ℝ) ^ 2 * vecNormSq β₀) +
        ((1 + C_β) / 512) * γ ^ 2 * C_su * D) :
    let s := rotStep r γ
    let T := g * s
    let E : Fin (T + 1) → ℝ := fun k =>
      if k.val = 0 then W
      else W + probExpect P.stepLaw (fun h =>
        V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
    let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
    let mBar : DepPrefix P.StepOut (T + 1) → Fin m → ℝ := fun h i =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        P.piWeight j * m_step j (P.yPastOf h j) i
    let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
    γ ^ 2 * D ≤ 37888 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 131072 * (r : ℝ) ^ 2 * vecNormSq β₀ ∧
    probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) ≤
      9 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 32 * vecNormSq β₀ := by
  intro s T E D mBar β₀
  let p := rotp r g γ
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hs_pos_nat, _, hs_le⟩ := rotStep_bounds hr1 hγ0 hγ1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos_nat
  let C_su : ℝ := 1 / (16 * (1 + C_β))
  let f_step : DepPrefix P.StepOut (T + 1) → Fin (T + 1) → Fin m → ℝ :=
    fun h k i => m_step k (P.yPastOf h k) i - b i
  let A : ℝ := probExpect P.stepLaw (fun h => frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩))
  have hA_nn : 0 ≤ A := probExpect_nonneg P.stepLaw fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he_nn : ∀ (j : Fin (T + 1)), 0 < j.val → ∀ h,
      0 ≤ V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i) := fun j hj h =>
    add_nonneg (sub_nonneg.mpr (hV_ge j hj _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsched := circular_rotation_schedule r g γ hg hgr hγ0 hγ1
  have hL_ge : (2 * r : ℝ) ≤ rotP r g γ ⟨T, Nat.lt_succ_self T⟩ ⟨g, Nat.lt_succ_self g⟩ := hsched.2.2.2.1
  let sum_e : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
    probExpect P.stepLaw (fun h => V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j))
  have hsum_e_nn : 0 ≤ sum_e := Finset.sum_nonneg fun j hj =>
    probExpect_nonneg P.stepLaw (he_nn j (Finset.mem_filter.mp hj).2)
  have hcard_pos : (Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val)).card = T := by
    have hsplit : (Finset.univ : Finset (Fin (T + 1))) =
        insert 0 (Finset.univ.filter fun j : Fin (T + 1) => 0 < j.val) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
        Fin.ext_iff, Fin.val_zero]; exact Nat.eq_zero_or_pos j.val
    have h1 := congrArg Finset.card hsplit
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem (by simp)] at h1; omega
  have hD_eq : D = ((s : ℝ) + (T : ℝ)) * W + sum_e := by
    dsimp only [D, sum_e]
    have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j =
        (T : ℝ) * W + sum_e := by
      have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          E j = W + probExpect P.stepLaw (fun h => V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)) :=
        fun j hj => by dsimp only [E, f_step]; simp [(Finset.mem_filter.mp hj).2.ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, hcard_pos, nsmul_eq_mul]
    rw [h1]; ring
  have hLHS_lower : (27 / 32768 : ℝ) * γ * sum_e ≤
      (27 / 32 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        pathWeight p j * probExpect P.stepLaw (fun h => V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)) := by
    dsimp only [sum_e]; rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjpos := (Finset.mem_filter.mp hj).2
    have hw_ge : γ / 1024 ≤ pathWeight p j := (hsched.2.1 j hjpos).2.2.2.2.1
    have hnn := probExpect_nonneg P.stepLaw (he_nn j hjpos)
    calc (27 / 32768 : ℝ) * (γ * probExpect P.stepLaw (fun h => V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)))
        = (27 / 32 : ℝ) * ((γ / 1024) * probExpect P.stepLaw (fun h => V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j))) := by ring
      _ ≤ (27 / 32 : ℝ) * (pathWeight p j * probExpect P.stepLaw (fun h => V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j))) := by gcongr
  have hsum_w_le : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        pathWeight p j * (V_ω - v + γ * W / 8) ≤
      17 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) := by
    have hV_nn : 0 ≤ V_ω - v + γ * W / 8 := by nlinarith [hv_le, hγ0, hW_nn]
    have hsum_w : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), pathWeight p j ≤
        17 * (g : ℝ) * (r : ℝ) := by
      have hw_j : ∀ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          pathWeight p j ≤ 13 * (r : ℝ) / (s : ℝ) := by
        intro j hj
        have hjpos : 0 < j.val := (Finset.mem_filter.mp hj).2
        have hprops := hsched.2.1 j hjpos
        have hcoords := rotp_step_coords hg hgr hγ0 hγ1 j hjpos
        let q := (j.val - 1) / s
        let R := rotRadius r q
        have hq_lt : q < g := hcoords.1
        have hR_le : R ≤ 4 * (r : ℝ) := hcoords.2.2.2.2.1
        have hp_coords := hcoords.2.2.2.2.2.2.1
        let q0 : Fin (g + 1) := ⟨q, by omega⟩
        let q1 : Fin (g + 1) := ⟨q + 1, by omega⟩
        have hq01 : q0 ≠ q1 := fun hc => by have := congrArg Fin.val hc; dsimp [q0, q1] at this; omega
        have hl1_eq : vecL1 (p j) = |p j q0| + |p j q1| := by
          unfold vecL1
          rw [← Finset.sum_subset (show ({q0, q1} : Finset (Fin (g + 1))) ⊆ Finset.univ from Finset.subset_univ _)]
          · rw [Finset.sum_pair hq01]
          · intro c _ hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hc0 : c.val ≠ q := fun hc => hnot.1 (Fin.ext hc)
            have hc1 : c.val ≠ q + 1 := fun hc => hnot.2 (Fin.ext hc)
            dsimp only [p, q, s] at hc0 hc1 ⊢; rw [hp_coords c]; simp [hc0, hc1]
        have hsq_eq : vecNormSq (p j) = (p j q0) ^ 2 + (p j q1) ^ 2 := by
          unfold vecNormSq
          rw [← Finset.sum_subset (show ({q0, q1} : Finset (Fin (g + 1))) ⊆ Finset.univ from Finset.subset_univ _)]
          · rw [Finset.sum_pair hq01]
          · intro c _ hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hc0 : c.val ≠ q := fun hc => hnot.1 (Fin.ext hc)
            have hc1 : c.val ≠ q + 1 := fun hc => hnot.2 (Fin.ext hc)
            dsimp only [p, q, s] at hc0 hc1 ⊢; rw [hp_coords c]; simp [hc0, hc1]
        have hl1_le_norm : vecL1 (p j) ≤ (3 / 2 : ℝ) * Real.sqrt (vecNormSq (p j)) := by
          have hvn : 0 ≤ vecNormSq (p j) := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hsq : (|p j q0| + |p j q1|) ^ 2 ≤ ((3 / 2 : ℝ) * Real.sqrt (vecNormSq (p j))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hvn, hsq_eq]
            have h1 : 0 ≤ (|p j q0| - |p j q1|) ^ 2 := sq_nonneg _
            have h2 : 0 ≤ (p j q0) ^ 2 + (p j q1) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
            have hid : ((3 / 2 : ℝ) ^ 2) * ((p j q0) ^ 2 + (p j q1) ^ 2) - (|p j q0| + |p j q1|) ^ 2 =
                (|p j q0| - |p j q1|) ^ 2 + (1 / 4 : ℝ) * ((p j q0) ^ 2 + (p j q1) ^ 2) := by
              rw [show (p j q0) ^ 2 = |p j q0| ^ 2 from (sq_abs _).symm,
                  show (p j q1) ^ 2 = |p j q1| ^ 2 from (sq_abs _).symm]; ring
            linarith
          rw [hl1_eq]
          have hnn1 : 0 ≤ |p j q0| + |p j q1| := add_nonneg (abs_nonneg _) (abs_nonneg _)
          have hnn2 : 0 ≤ (3 / 2 : ℝ) * Real.sqrt (vecNormSq (p j)) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
          rw [← Real.sqrt_sq hnn1, ← Real.sqrt_sq hnn2]; exact Real.sqrt_le_sqrt hsq
        have hnorm_le : Real.sqrt (vecNormSq (p j)) ≤ 8 * (r : ℝ) / (s : ℝ) := by
          exact hprops.2.2.1.trans (div_le_div_of_nonneg_right (show 2 * R ≤ 8 * (r : ℝ) by linarith) hs_pos.le)
        have hw_eq : pathWeight p j = vecL1 (p j) + vecNormSq (p j) / 2 := hprops.1
        have hw_sq : vecNormSq (p j) ≤ pathWeight p j / 32 := hprops.2.2.2.2.2.2.2.1
        have h12 : (3 / 2 : ℝ) * (8 * (r : ℝ) / (s : ℝ)) = 12 * ((r : ℝ) / (s : ℝ)) := by ring
        have h13 : 13 * (r : ℝ) / (s : ℝ) = 13 * ((r : ℝ) / (s : ℝ)) := by ring
        linarith [show (0 : ℝ) ≤ (r : ℝ) / (s : ℝ) by positivity]
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), pathWeight p j
          ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), (13 * (r : ℝ) / (s : ℝ)) :=
            Finset.sum_le_sum hw_j
        _ = (T : ℝ) * (13 * (r : ℝ) / (s : ℝ)) := by rw [Finset.sum_const, hcard_pos, nsmul_eq_mul]
        _ = 13 * (g : ℝ) * (r : ℝ) := by dsimp only [T]; push_cast; field_simp [hs_pos.ne']
        _ ≤ 17 * (g : ℝ) * (r : ℝ) := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) g) hr_pos.le]
    rw [← Finset.sum_mul]
    calc (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), pathWeight p j) * (V_ω - v + γ * W / 8)
        ≤ (17 * (g : ℝ) * (r : ℝ)) * (V_ω - v + γ * W / 8) := mul_le_mul_of_nonneg_right hsum_w hV_nn
      _ ≤ 17 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) := by
          have hgr_nn : 0 ≤ 17 * (g : ℝ) * (r : ℝ) := by positivity
          have hγW_nn : 0 ≤ γ * W := mul_nonneg hγ0.le hW_nn
          exact mul_le_mul_of_nonneg_left (by linarith) hgr_nn
  have hCsu_cancel : ((1 + C_β) / 512) * C_su = 1 / 8192 := by
    dsimp only [C_su]; field_simp [(show (0 : ℝ) < 1 + C_β by linarith).ne']; ring
  have hγ2_sT : γ ^ 2 * ((s : ℝ) + (T : ℝ)) * W ≤ 1024 * (g : ℝ) * (r : ℝ) * (γ * W) := by
    have hsγ : (s : ℝ) * γ ≤ 512 * (r : ℝ) := by
      have := mul_le_mul_of_nonneg_right hs_le hγ0.le; rwa [mul_assoc, div_mul_cancel₀ _ hγ0.ne'] at this
    have hg1 : (1 : ℝ) + (g : ℝ) ≤ 2 * (g : ℝ) := by
      have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      linarith
    have hT_eq : (s : ℝ) + (T : ℝ) = (1 + (g : ℝ)) * (s : ℝ) := by dsimp only [T]; push_cast; ring
    rw [hT_eq]
    calc γ ^ 2 * ((1 + (g : ℝ)) * (s : ℝ)) * W
        = (1 + (g : ℝ)) * ((s : ℝ) * γ) * (γ * W) := by ring
      _ ≤ (2 * (g : ℝ)) * (512 * (r : ℝ)) * (γ * W) := by gcongr
      _ = 1024 * (g : ℝ) * (r : ℝ) * (γ * W) := by ring
  have hγ2_sum_e : γ ^ 2 * sum_e ≤ γ * sum_e := mul_le_mul_of_nonneg_right (by nlinarith) hsum_e_nn
  have habsorb : (1 / 2 : ℝ) * A + (1 / 2048 : ℝ) * γ * sum_e ≤
      18 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 64 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
    have hD_expand : (1 / 4096 : ℝ) * (γ ^ 2 * D) ≤
        (1024 / 4096 : ℝ) * (g : ℝ) * (r : ℝ) * (γ * W) + (1 / 4096 : ℝ) * (γ * sum_e) := by
      rw [hD_eq, mul_add]
      have h1 : γ ^ 2 * (((s : ℝ) + (T : ℝ)) * W) ≤ 1024 * (g : ℝ) * (r : ℝ) * (γ * W) := by
        simpa only [mul_assoc] using hγ2_sT
      linarith
    have hcoeff_eq : ((1 + C_β) / 512) * γ ^ 2 * C_su * D = (1 / 8192 : ℝ) * (γ ^ 2 * D) := by
      calc ((1 + C_β) / 512) * γ ^ 2 * C_su * D = (((1 + C_β) / 512) * C_su) * (γ ^ 2 * D) := by ring
        _ = (1 / 8192 : ℝ) * (γ ^ 2 * D) := by rw [hCsu_cancel]
    have hg_r_W : (1024 / 4096 : ℝ) * (g : ℝ) * (r : ℝ) * (γ * W) ≤
        (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) := by
      have hnn1 : 0 ≤ (g : ℝ) * (r : ℝ) := by positivity
      have hnn2 : 0 ≤ γ * W := mul_nonneg hγ0.le hW_nn
      calc (1024 / 4096 : ℝ) * (g : ℝ) * (r : ℝ) * (γ * W)
          = (g : ℝ) * (r : ℝ) * ((1024 / 4096 : ℝ) * (γ * W)) := by ring
        _ ≤ (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) := mul_le_mul_of_nonneg_left (by linarith [hv_le]) hnn1
    have h1 : (27 / 32768 : ℝ) * γ * sum_e = (27 / 32768 : ℝ) * (γ * sum_e) := by ring
    have h2 : (1 / 2048 : ℝ) * γ * sum_e = (1 / 2048 : ℝ) * (γ * sum_e) := by ring
    have h3 : 0 ≤ γ * sum_e := mul_nonneg hγ0.le hsum_e_nn
    have h4 : (1 / 8192 : ℝ) * (A + γ ^ 2 * D) = (1 / 8192 : ℝ) * A + (1 / 8192 : ℝ) * (γ ^ 2 * D) := by ring
    have h5 : 17 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) =
        18 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) := by ring
    linarith [htele, hrow_noise, hLHS_lower, hsum_w_le, hD_expand, hcoeff_eq, hg_r_W, hA_nn, h1, h2, h3, h4, h5]
  have hA_bound : A ≤ 36 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 128 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
    have hnn : 0 ≤ (1 / 2048 : ℝ) * γ * sum_e := by positivity
    have hhalf : (1 / 2 : ℝ) * A ≤ 18 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 64 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
      linarith [habsorb, hnn]
    have hmul := mul_le_mul_of_nonneg_left hhalf (by norm_num : (0 : ℝ) ≤ 2)
    have hL : 2 * ((1 / 2 : ℝ) * A) = A := by ring
    have hR : 2 * (18 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 64 * (r : ℝ) ^ 2 * vecNormSq β₀) =
        36 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 128 * (r : ℝ) ^ 2 * vecNormSq β₀ := by ring
    linarith
  have hγ2D_bound : γ ^ 2 * D ≤
      37888 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 131072 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
    have hγ_sum_e : γ * sum_e ≤ 36864 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 131072 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
      have hpart : (1 / 2048 : ℝ) * γ * sum_e ≤ 18 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 64 * (r : ℝ) ^ 2 * vecNormSq β₀ := by
        linarith [habsorb, hA_nn]
      have hmul := mul_le_mul_of_nonneg_left hpart (by norm_num : (0 : ℝ) ≤ 2048)
      have hL : 2048 * ((1 / 2048 : ℝ) * γ * sum_e) = γ * sum_e := by ring
      have hR : 2048 * (18 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 64 * (r : ℝ) ^ 2 * vecNormSq β₀) =
          36864 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 131072 * (r : ℝ) ^ 2 * vecNormSq β₀ := by ring
      linarith
    have h1024 : 1024 * (g : ℝ) * (r : ℝ) * (γ * W) ≤ 1024 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) :=
      mul_le_mul_of_nonneg_left (by linarith [hv_le]) (by positivity)
    rw [hD_eq, mul_add]
    have h1 : γ ^ 2 * (((s : ℝ) + (T : ℝ)) * W) ≤ 1024 * (g : ℝ) * (r : ℝ) * (γ * W) := by
      simpa only [mul_assoc] using hγ2_sT
    have hsum : 1024 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 36864 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) =
        37888 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) := by ring
    linarith [h1, h1024, hγ2_sum_e, hγ_sum_e, hsum]
  have hmBar_bound : probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) ≤
      9 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 32 * vecNormSq β₀ := by
    have h4r2 : 4 * (r : ℝ) ^ 2 * probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) ≤ A := by
      have hL2 : 4 * (r : ℝ) ^ 2 ≤ (rotP r g γ ⟨T, Nat.lt_succ_self T⟩ ⟨g, Nat.lt_succ_self g⟩) ^ 2 := by
        nlinarith [hL_ge, hr_pos]
      have hpt : ∀ h : DepPrefix P.StepOut (T + 1),
          4 * (r : ℝ) ^ 2 * vecNormSq (fun i => mBar h i - b i) ≤
            frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩) := fun h => by
        have hrow := rotp_final_row_mean_sq_le hg hgr hγ0 hγ1 b (fun k => m_step k (P.yPastOf h k))
        exact (mul_le_mul_of_nonneg_right hL2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hrow
      rw [← probExpect_smul]; exact probExpect_mono P.stepLaw hpt
    have hdiv := div_le_div_of_nonneg_right (h4r2.trans hA_bound) (show (0 : ℝ) ≤ 4 * (r : ℝ) ^ 2 by positivity)
    have hL_simp : 4 * (r : ℝ) ^ 2 * probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) / (4 * (r : ℝ) ^ 2) =
        probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) := by field_simp [hr_pos.ne']
    have hR_simp : (36 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 128 * (r : ℝ) ^ 2 * vecNormSq β₀) / (4 * (r : ℝ) ^ 2) =
        9 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 32 * vecNormSq β₀ := by field_simp [hr_pos.ne']; ring
    linarith
  exact ⟨hγ2D_bound, hmBar_bound⟩

private lemma m_part3_hBar {r g m B : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (P : FeedbackProtocol r g m B γ)
    (u_star : ℝ) (hu_le : ∀ k, P.u k ≤ u_star)
    (b : Fin m → ℝ) (V_ω v W C_β : ℝ)
    (hv_le : v ≤ V_ω) (hW_nn : 0 ≤ W) (hCβ : 0 ≤ C_β)
    (hsu : (rotStep r γ : ℝ) * u_star ^ 2 ≤ 1 / (16 * (1 + C_β)))
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (V_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → ℝ)
    (hV_ge : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val → ∀ y_past, v ≤ V_step j y_past)
    (hβ_bound : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val →
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      probExpect P.stepLaw (fun h =>
        vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) ≤
        C_β * (P.u j) ^ 4 * E_j)
    (hγ2D_bound :
      let s := rotStep r γ
      let T := g * s
      let E : Fin (T + 1) → ℝ := fun k =>
        if k.val = 0 then W
        else W + probExpect P.stepLaw (fun h =>
          V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
      let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
      let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
      γ ^ 2 * D ≤ 37888 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 131072 * (r : ℝ) ^ 2 * vecNormSq β₀)
    (hmBar_bound :
      let s := rotStep r γ
      let T := g * s
      let mBar : DepPrefix P.StepOut (T + 1) → Fin m → ℝ := fun h i =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          P.piWeight j * m_step j (P.yPastOf h j) i
      let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
      probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) ≤
        9 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 32 * vecNormSq β₀) :
    let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
    probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - b i)) ≤
      20 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 68 * vecNormSq β₀ := by
  intro β₀
  let s := rotStep r γ
  let T := g * s
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hs_pos_nat, hs_ge, _⟩ := rotStep_bounds hr1 hγ0 hγ1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos_nat
  let C_su : ℝ := 1 / (16 * (1 + C_β))
  let E : Fin (T + 1) → ℝ := fun k =>
    if k.val = 0 then W
    else W + probExpect P.stepLaw (fun h =>
      V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
  let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
  let mBar : DepPrefix P.StepOut (T + 1) → Fin m → ℝ := fun h i =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
      P.piWeight j * m_step j (P.yPastOf h j) i
  have he_nn : ∀ (j : Fin (T + 1)), 0 < j.val → ∀ h,
      0 ≤ V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i) := fun j hj h =>
    add_nonneg (sub_nonneg.mpr (hV_ge j hj _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hW_le_E : ∀ k : Fin (T + 1), W ≤ E k := fun k => by
    dsimp only [E]; split_ifs with hk0
    · exact le_rfl
    · linarith [probExpect_nonneg P.stepLaw (he_nn k (Nat.pos_of_ne_zero hk0))]
  have hE_nn : ∀ k : Fin (T + 1), 0 ≤ E k := fun k => le_trans hW_nn (hW_le_E k)
  have hD_nn : 0 ≤ D := add_nonneg (mul_nonneg hs_pos.le hW_nn) (Finset.sum_nonneg fun k _ => hE_nn k)
  have hsched := circular_rotation_schedule r g γ hg hgr hγ0 hγ1
  have hpi_bounds := hsched.2.2.2.2.2.1
  have hpi_sum := hsched.2.2.2.2.2.2
  have hdiff_bound : probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - mBar h i)) ≤
      ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 2 * vecNormSq β₀ := by
    have hjensen : ∀ h : DepPrefix P.StepOut (T + 1),
        vecNormSq (fun i => P.hBar h i - mBar h i) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            P.piWeight j * vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i) := by
      intro h
      have hcoord : ∀ i : Fin m, (P.hBar h i - mBar h i) ^ 2 ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            P.piWeight j * (P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i) ^ 2 := by
        intro i
        have hsub : P.hBar h i - mBar h i = ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            Real.sqrt (P.piWeight j) * (Real.sqrt (P.piWeight j) * (P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) := by
          dsimp only [FeedbackProtocol.hBar, mBar]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hpnn : 0 ≤ P.piWeight j := (hpi_bounds j (Finset.mem_filter.mp hj).2).1
          rw [← mul_assoc, Real.mul_self_sqrt hpnn]; ring
        rw [hsub]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val))
          (fun j => Real.sqrt (P.piWeight j))
          (fun j => Real.sqrt (P.piWeight j) * (P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i))
        have hsum1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), (Real.sqrt (P.piWeight j)) ^ 2 = 1 := by
          have h1 : ∀ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
              (Real.sqrt (P.piWeight j)) ^ 2 = P.piWeight j := fun j hj => by
            have hpnn : 0 ≤ P.piWeight j := (hpi_bounds j (Finset.mem_filter.mp hj).2).1
            exact Real.sq_sqrt hpnn
          rw [Finset.sum_congr rfl h1]; exact hpi_sum
        have hsum2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            (Real.sqrt (P.piWeight j) * (P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) ^ 2 =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
              P.piWeight j * (P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i) ^ 2 :=
          Finset.sum_congr rfl fun j hj => by
            have hpnn : 0 ≤ P.piWeight j := (hpi_bounds j (Finset.mem_filter.mp hj).2).1
            rw [mul_pow, Real.sq_sqrt hpnn]
        rw [hsum1, one_mul, hsum2] at hcs; exact hcs
      unfold vecNormSq
      calc ∑ i : Fin m, (P.hBar h i - mBar h i) ^ 2
          ≤ ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
              P.piWeight j * (P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i) ^ 2 :=
            Finset.sum_le_sum fun i _ => hcoord i
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
              P.piWeight j * ∑ i : Fin m, (P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i) ^ 2 := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    have hE_jen : probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - mBar h i)) ≤
        (4 * C_β * u_star ^ 4 / (s : ℝ)) * D := by
      calc probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - mBar h i))
          ≤ probExpect P.stepLaw (fun h => ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
              P.piWeight j * vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) :=
            probExpect_mono P.stepLaw hjensen
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
              P.piWeight j * probExpect P.stepLaw (fun h =>
                vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) := by
            unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => by ring
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
              (4 / (s : ℝ)) * (C_β * u_star ^ 4 * E j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjpos := (Finset.mem_filter.mp hj).2
            have h1 := hβ_bound j hjpos
            have hEj_eq : E j = W + probExpect P.stepLaw (fun h =>
                V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i)) := by
              dsimp only [E]; simp [hjpos.ne']
            rw [← hEj_eq] at h1
            have hu4 : (P.u j) ^ 4 ≤ u_star ^ 4 := pow_le_pow_left₀ (P.hu_pos j).le (hu_le j) 4
            have h2 : probExpect P.stepLaw (fun h =>
                vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) ≤
                C_β * u_star ^ 4 * E j := h1.trans (by gcongr; exact hE_nn j)
            exact mul_le_mul (hpi_bounds j hjpos).2 h2
              (probExpect_nonneg P.stepLaw fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (4 * C_β * u_star ^ 4 / (s : ℝ)) *
              ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (4 * C_β * u_star ^ 4 / (s : ℝ)) * D := by
            gcongr; dsimp only [D]; linarith [mul_nonneg hs_pos.le hW_nn]
    have hcoef : 4 * C_β * u_star ^ 4 / (s : ℝ) ≤ (1 / 65536 : ℝ) * (γ ^ 2 / (r : ℝ) ^ 2) := by
      have hCβ_rat : C_β * C_su ^ 2 ≤ 1 / 1024 := by
        dsimp only [C_su]
        have h1 : 4 * C_β ≤ (1 + C_β) ^ 2 := by
          have hsq : 0 ≤ (1 + C_β) ^ 2 - 4 * C_β := by
            rw [show (1 + C_β) ^ 2 - 4 * C_β = (1 - C_β) ^ 2 by ring]; exact sq_nonneg _
          linarith
        have hpos : (0 : ℝ) < (1 + C_β) ^ 2 := by positivity
        calc C_β * (1 / (16 * (1 + C_β))) ^ 2
            = (4 * C_β) / (1024 * (1 + C_β) ^ 2) := by
              have h1 : (1 / (16 * (1 + C_β))) ^ 2 = 4 / (1024 * (1 + C_β) ^ 2) := by
                rw [div_pow, one_pow, mul_pow, div_eq_div_iff (by positivity) (by positivity)]; ring
              rw [h1]; ring
          _ ≤ (1 + C_β) ^ 2 / (1024 * (1 + C_β) ^ 2) := by gcongr
          _ = 1 / 1024 := by field_simp [hpos.ne']
      have hs_inv3 : 1 / (s : ℝ) ^ 3 ≤ (γ ^ 2 / (r : ℝ) ^ 2) / 65536 := by
        have h1 : 256 * (r : ℝ) / γ ≤ (s : ℝ) := by simpa only [mul_div_assoc'] using hs_ge
        have h2 : (256 * (r : ℝ) / γ) ^ 2 ≤ (s : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        have h3 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos_nat
        have h4 : (65536 * (r : ℝ) ^ 2 / γ ^ 2) ≤ (s : ℝ) ^ 3 := by
          calc 65536 * (r : ℝ) ^ 2 / γ ^ 2 = (256 * (r : ℝ) / γ) ^ 2 := by ring
            _ ≤ (s : ℝ) ^ 2 := h2
            _ = (s : ℝ) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (s : ℝ) ^ 2 * (s : ℝ) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
            _ = (s : ℝ) ^ 3 := by ring
        rw [div_le_div_iff₀ (by positivity : 0 < (s : ℝ) ^ 3) (by positivity : (0 : ℝ) < 65536)]
        have hmul := mul_le_mul_of_nonneg_right h4 (show 0 ≤ γ ^ 2 / (r : ℝ) ^ 2 by positivity)
        have hsimp : (65536 * (r : ℝ) ^ 2 / γ ^ 2) * (γ ^ 2 / (r : ℝ) ^ 2) = 65536 := by
          field_simp [hγ0.ne', hr_pos.ne']
        linarith
      calc 4 * C_β * u_star ^ 4 / (s : ℝ)
          = 4 * (C_β * ((s : ℝ) * u_star ^ 2) ^ 2) * (1 / (s : ℝ) ^ 3) := by field_simp [hs_pos.ne']
        _ ≤ 4 * (C_β * C_su ^ 2) * ((γ ^ 2 / (r : ℝ) ^ 2) / 65536) := by
            have hsu2 : ((s : ℝ) * u_star ^ 2) ^ 2 ≤ C_su ^ 2 := pow_le_pow_left₀ (by positivity) hsu 2
            have h1 : C_β * ((s : ℝ) * u_star ^ 2) ^ 2 ≤ C_β * C_su ^ 2 := mul_le_mul_of_nonneg_left hsu2 hCβ
            have h2 : 4 * (C_β * ((s : ℝ) * u_star ^ 2) ^ 2) ≤ 4 * (C_β * C_su ^ 2) := by linarith
            exact mul_le_mul h2 hs_inv3 (by positivity) (by positivity)
        _ ≤ 4 * (1 / 1024) * ((γ ^ 2 / (r : ℝ) ^ 2) / 65536) := by gcongr
        _ ≤ (1 / 65536 : ℝ) * (γ ^ 2 / (r : ℝ) ^ 2) := by linarith [show 0 ≤ γ ^ 2 / (r : ℝ) ^ 2 by positivity]
    calc probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - mBar h i))
        ≤ ((1 / 65536 : ℝ) * (γ ^ 2 / (r : ℝ) ^ 2)) * D := hE_jen.trans (mul_le_mul_of_nonneg_right hcoef hD_nn)
      _ = (γ ^ 2 * D) / (65536 * (r : ℝ) ^ 2) := by ring
      _ ≤ (37888 * (g : ℝ) * (r : ℝ) * (V_ω - v + γ * W) + 131072 * (r : ℝ) ^ 2 * vecNormSq β₀) /
            (65536 * (r : ℝ) ^ 2) := div_le_div_of_nonneg_right hγ2D_bound (by positivity)
      _ = (37888 / 65536 : ℝ) * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 2 * vecNormSq β₀ := by
          field_simp [hr_pos.ne']; ring
      _ ≤ ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 2 * vecNormSq β₀ := by
          have hnn1 : 0 ≤ ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) :=
            mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr hv_le) (mul_nonneg hγ0.le hW_nn))
          linarith
  have htri : probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - b i)) ≤
      2 * probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) +
      2 * probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - mBar h i)) := by
    rw [← probExpect_smul, ← probExpect_smul, ← probExpect_add]
    refine probExpect_mono P.stepLaw fun h => ?_
    unfold vecNormSq; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : 0 ≤ 2 * (mBar h i - b i) ^ 2 + 2 * (P.hBar h i - mBar h i) ^ 2 - (P.hBar h i - b i) ^ 2 := by
      rw [show 2 * (mBar h i - b i) ^ 2 + 2 * (P.hBar h i - mBar h i) ^ 2 - (P.hBar h i - b i) ^ 2 =
        ((P.hBar h i - mBar h i) - (mBar h i - b i)) ^ 2 by ring]
      exact sq_nonneg _
    linarith
  linarith

private lemma m_part4_tail {r g m B : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hs_pos : 0 < (rotStep r γ : ℝ)) (hB_r : 0 < (B : ℝ))
    (P : FeedbackProtocol r g m B γ)
    (u_star C_sg : ℝ) (hu_star_pos : 0 < u_star) (hCsg : 0 < C_sg)
    (hu_last : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val →
      (j.val - 1) / rotStep r γ = g - 1 → P.u j = u_star)
    (hsubg : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val →
      (j.val - 1) / rotStep r γ = g - 1 →
      ∀ (y_past : Fin j.val → Fin m → ℝ) (i : Fin m) (t : ℝ),
        let Q := P.shotLaw j y_past
        let μ := probExpect Q (fun y => P.shotSignSum j.val y i)
        probExpect Q (fun y => Real.exp (t * (P.shotSignSum j.val y i - μ))) ≤
          Real.exp (C_sg * t ^ 2)) :
    ∀ (i : Fin m) {θ : ℝ}, 0 ≤ θ →
      probEvent P.stepLaw (fun h => θ ≤ |P.hHat u_star h i - P.hBar h i|) ≤
        2 * Real.exp (-(B : ℝ) * (rotStep r γ : ℝ) * u_star ^ 2 * θ ^ 2 / (4 * C_sg)) := by
  let s := rotStep r γ
  let T := g * s
  intro i θ hθ
  let X_az : ∀ k : ℕ, DepPrefix P.StepOut k → P.StepOut k → ℝ := fun k h_pre out =>
    if hk : 0 < k ∧ k < T + 1 then
      let j : Fin (T + 1) := ⟨k, hk.2⟩
      let Q := P.shotLaw j (P.yPastOfPrefix (Nat.le_of_lt hk.2) h_pre)
      let μ := probExpect Q (fun y => P.shotSignSum k y i)
      (P.piWeight j / (2 * u_star * (B : ℝ))) *
        ∑ l : Fin (P.B_nat k), (P.shotSignSum k (fun q => (out l q).1) i - μ)
    else 0
  let v_az : ℕ → ℝ := fun k =>
    if hk : 0 < k ∧ k < T + 1 then
      C_sg * (P.piWeight ⟨k, hk.2⟩) ^ 2 / (4 * (B : ℝ) * u_star ^ 2)
    else 0
  have hsum_eq : ∀ h : DepPrefix P.StepOut (T + 1),
      depSum X_az (T + 1) h = P.hHat u_star h i - P.hBar h i := by
    intro h
    have hgen : ∀ n (hn : n ≤ T + 1) (h' : DepPrefix P.StepOut n),
        depSum X_az n h' = ∑ j : Fin (T + 1),
          if hj : 0 < j.val ∧ j.val < n then
            (P.piWeight j / (2 * u_star * (B : ℝ))) *
              ∑ l : Fin (P.B_nat j.val),
                (P.shotSignSum j.val (fun q => (depGet j.val hj.2 h' l q).1) i -
                 probExpect (P.shotLaw j (P.yPastOfPrefix (Nat.le_of_lt j.isLt)
                   (depTake j.val (Nat.le_of_lt hj.2) h'))) (fun y => P.shotSignSum j.val y i))
          else 0 := by
      intro n
      induction n with
      | zero => intro _ _; simp [depSum]
      | succ n ih =>
        intro hn h'
        change depSum X_az n h'.1 + X_az n h'.1 h'.2 = _
        rw [ih (Nat.le_of_lt hn) h'.1]
        by_cases hn0 : n = 0
        · subst hn0; dsimp only [X_az]
          have h0 : ¬ (0 < 0 ∧ 0 < T + 1) := by omega
          simp only [h0, ↓reduceDIte, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : ¬ (0 < j.val ∧ j.val < 0) := by omega
          have h2 : ¬ (0 < j.val ∧ j.val < 1) := by omega
          simp only [h1, h2, ↓reduceDIte]
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
          have hn_lt : n < T + 1 := hn
          let jn : Fin (T + 1) := ⟨n, hn_lt⟩
          conv_lhs => arg 1; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jn)]
          conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jn)]
          have hjn_notlt : ¬ (jn.val < n) := by simp [jn]
          have hjn_in : 0 < jn.val ∧ jn.val < n + 1 := by simp [jn, hn_pos]
          simp only [hjn_notlt, and_false, hjn_in, and_self, ↓reduceDIte, zero_add]
          rw [add_comm]; congr 1
          · dsimp only [X_az]; simp only [hn_pos, hn_lt, and_self, ↓reduceDIte]
            congr 1; refine Finset.sum_congr rfl fun l _ => ?_
            dsimp only [jn]
            change _ = P.shotSignSum n (fun q => (depGet n (Nat.lt_succ_self n) (h'.1, h'.2) l q).1) i -
              probExpect (P.shotLaw ⟨n, hn_lt⟩ (P.yPastOfPrefix (Nat.le_of_lt hn_lt)
                (depTake n (Nat.le_succ n) (h'.1, h'.2)))) (fun y => P.shotSignSum n y i)
            rw [depGet_succ_eq n (Nat.lt_succ_self n) h'.1 h'.2,
              depTake_succ_ne n (Nat.le_succ n) (Nat.ne_of_lt (Nat.lt_succ_self n)) h'.1 h'.2, depTake_self]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hjne : j.val ≠ n := fun hc => (Finset.mem_erase.mp hj).1 (Fin.ext hc)
            by_cases hlt : 0 < j.val ∧ j.val < n
            · have hlt' : 0 < j.val ∧ j.val < n + 1 := ⟨hlt.1, Nat.lt_succ_of_lt hlt.2⟩
              simp only [hlt, hlt', and_self, ↓reduceDIte]
              congr 1; refine Finset.sum_congr rfl fun l _ => ?_
              change _ = P.shotSignSum j.val (fun q => (depGet j.val hlt'.2 (h'.1, h'.2) l q).1) i -
                probExpect (P.shotLaw j (P.yPastOfPrefix (Nat.le_of_lt j.isLt)
                  (depTake j.val (Nat.le_of_lt hlt'.2) (h'.1, h'.2)))) (fun y => P.shotSignSum j.val y i)
              rw [depGet_succ_ne j.val hlt'.2 hjne h'.1 h'.2,
                depTake_succ_ne j.val (Nat.le_of_lt hlt'.2) (by omega) h'.1 h'.2]
            · have hlt' : ¬ (0 < j.val ∧ j.val < n + 1) := by omega
              simp only [hlt, hlt', ↓reduceDIte]
    rw [hgen (T + 1) le_rfl h]
    have hfilt_eq : (∑ j : Fin (T + 1),
          if hj : 0 < j.val ∧ j.val < T + 1 then
            (P.piWeight j / (2 * u_star * (B : ℝ))) *
              ∑ l : Fin (P.B_nat j.val),
                (P.shotSignSum j.val (fun q => (depGet j.val hj.2 h l q).1) i -
                 probExpect (P.shotLaw j (P.yPastOfPrefix (Nat.le_of_lt j.isLt)
                   (depTake j.val (Nat.le_of_lt hj.2) h))) (fun y => P.shotSignSum j.val y i))
          else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          (P.piWeight j / (2 * u_star * (B : ℝ))) *
            ∑ l : Fin (P.B_nat j.val),
              (P.shotSignSum j.val (fun q => (depGet j.val j.isLt h l q).1) i -
               probExpect (P.shotLaw j (P.yPastOfPrefix (Nat.le_of_lt j.isLt)
                 (depTake j.val (Nat.le_of_lt j.isLt) h))) (fun y => P.shotSignSum j.val y i)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : 0 < j.val
      · simp only [hj, j.isLt, and_self, ↓reduceDIte, ↓reduceIte]
      · simp only [hj, false_and, ↓reduceDIte, ↓reduceIte]
    rw [hfilt_eq]
    dsimp only [FeedbackProtocol.hHat, FeedbackProtocol.hBar]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjpos : 0 < j.val := (Finset.mem_filter.mp hj).2
    have hBj : P.B_nat j.val = B := by unfold FeedbackProtocol.B_nat; simp [hjpos.ne']
    rw [Finset.sum_sub_distrib, mul_sub]; congr 1
    have hy_eq : P.yPastOfPrefix (Nat.le_of_lt j.isLt) (depTake j.val (Nat.le_of_lt j.isLt) h) = P.yPastOf h j := by
      rw [P.yPastOfPrefix_take (Nat.le_of_lt j.isLt) le_rfl h]; rfl
    rw [hy_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hBj, nsmul_eq_mul]
    by_cases hpi0 : P.piWeight j = 0
    · simp [hpi0]
    · have hp_ne : rotp r g γ j ⟨g, Nat.lt_succ_self g⟩ ≠ 0 := fun h0 => hpi0 (by unfold FeedbackProtocol.piWeight; simp [h0])
      have hturn := rotp_pi_support hg hgr hγ0 hγ1 j hjpos hp_ne
      have hu_eq : P.u j = u_star := hu_last j hjpos hturn
      have hd_eq : P.d_mult j i = 1 := P.hd_mult_pos j hjpos i
      unfold FeedbackProtocol.hVal; rw [hu_eq, hd_eq]; field_simp [hu_star_pos.ne', hB_r.ne']
  have hmgf : ∀ (t : ℝ) (k : ℕ) (h_pre : DepPrefix P.StepOut k),
      probExpect (P.stepKernel k h_pre) (fun out => Real.exp (t * X_az k h_pre out)) ≤
        Real.exp (v_az k * t ^ 2) := by
    intro t k h_pre; dsimp only [X_az, v_az]
    by_cases hk : 0 < k ∧ k < T + 1
    · simp only [hk, and_self, ↓reduceDIte]
      let j : Fin (T + 1) := ⟨k, hk.2⟩
      let Q := P.shotLaw j (P.yPastOfPrefix (Nat.le_of_lt hk.2) h_pre)
      let μ := probExpect Q (fun y => P.shotSignSum k y i)
      have hBk : P.B_nat k = B := by unfold FeedbackProtocol.B_nat; simp [hk.1.ne']
      by_cases hpi0 : P.piWeight j = 0
      · dsimp only [j] at hpi0
        simp only [hpi0, zero_div, zero_mul, Real.exp_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
        rw [probExpect_const]
      · have hp_ne : rotp r g γ j ⟨g, Nat.lt_succ_self g⟩ ≠ 0 := fun h0 => hpi0 (by unfold FeedbackProtocol.piWeight; simp [h0])
        have hturn := rotp_pi_support hg hgr hγ0 hγ1 j hk.1 hp_ne
        let c_t : ℝ := t * (P.piWeight j / (2 * u_star * (B : ℝ)))
        have hexp_prod : (fun out : P.StepOut k => Real.exp (t * ((P.piWeight j / (2 * u_star * (B : ℝ))) *
              ∑ l : Fin (P.B_nat k), (P.shotSignSum k (fun q => (out l q).1) i - μ)))) =
            fun out => ∏ l : Fin (P.B_nat k), Real.exp (c_t * (P.shotSignSum k (fun q => (out l q).1) i - μ)) :=
          funext fun out => by rw [← mul_assoc, Finset.mul_sum, Real.exp_sum]
        rw [hexp_prod]; unfold FeedbackProtocol.stepKernel
        have hk_lt : k < g * rotStep r γ + 1 := hk.2
        simp only [hk_lt, ↓reduceDIte]
        rw [probExpect_prodPi_prod (fun _ : Fin (P.B_nat k) => P.oneShotDist k Q)
          (fun _ s => Real.exp (c_t * (P.shotSignSum k (fun q => (s q).1) i - μ)))]
        have hone : ∀ _l : Fin (P.B_nat k),
            probExpect (P.oneShotDist k Q) (fun s => Real.exp (c_t * (P.shotSignSum k (fun q => (s q).1) i - μ))) ≤
              Real.exp (C_sg * c_t ^ 2) := fun _ => by
          rw [P.probExpect_oneShotDist_sign k Q (fun y => Real.exp (c_t * (P.shotSignSum k y i - μ)))]
          exact hsubg j hk.1 hturn (P.yPastOfPrefix (Nat.le_of_lt hk.2) h_pre) i c_t
        calc ∏ l : Fin (P.B_nat k), probExpect (P.oneShotDist k Q)
                (fun s => Real.exp (c_t * (P.shotSignSum k (fun q => (s q).1) i - μ)))
            ≤ ∏ _l : Fin (P.B_nat k), Real.exp (C_sg * c_t ^ 2) := by
              induction (Finset.univ : Finset (Fin (P.B_nat k))) using Finset.cons_induction with
              | empty => simp
              | cons a s ha ih =>
                rw [Finset.prod_cons, Finset.prod_cons]
                exact mul_le_mul (hone a) ih (Finset.prod_nonneg fun _ _ => probExpect_nonneg _ fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
          _ = Real.exp ((P.B_nat k : ℝ) * (C_sg * c_t ^ 2)) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          _ = Real.exp (C_sg * (P.piWeight j) ^ 2 / (4 * (B : ℝ) * u_star ^ 2) * t ^ 2) := by
              rw [hBk]; congr 1; dsimp only [c_t]; field_simp [hB_r.ne', hu_star_pos.ne']; ring
    · simp only [hk, ↓reduceDIte, mul_zero, zero_mul, Real.exp_zero, probExpect_const, le_refl]
  let V_az : ℝ := C_sg / ((B : ℝ) * (s : ℝ) * u_star ^ 2)
  have hV_pos : 0 < V_az := by dsimp only [V_az]; positivity
  have hsumV : ∑ k ∈ Finset.range (T + 1), v_az k ≤ V_az := by
    have hrew : ∑ k ∈ Finset.range (T + 1), v_az k =
        (C_sg / (4 * (B : ℝ) * u_star ^ 2)) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), (P.piWeight j) ^ 2 := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range v_az (T + 1), Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [v_az]
      by_cases hj : 0 < j.val
      · simp only [hj, j.isLt, and_self, ↓reduceDIte, ↓reduceIte]; ring
      · simp [hj]
    rw [hrew]
    calc (C_sg / (4 * (B : ℝ) * u_star ^ 2)) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), (P.piWeight j) ^ 2
        ≤ (C_sg / (4 * (B : ℝ) * u_star ^ 2)) * (4 / (s : ℝ)) :=
          mul_le_mul_of_nonneg_left (rotp_pi_sq_sum_le hg hgr hγ0 hγ1) (by positivity)
      _ = V_az := by dsimp only [V_az]; field_simp [hB_r.ne', hs_pos.ne', hu_star_pos.ne']
  have haz := depAzuma_subgaussian_tail P.stepKernel X_az v_az (T + 1) hmgf hV_pos hsumV hθ
  have hev_le : probEvent P.stepLaw (fun h => θ ≤ |P.hHat u_star h i - P.hBar h i|) ≤
      probEvent P.stepLaw (fun h => θ ≤ |depSum X_az (T + 1) h|) :=
    probEvent_mono P.stepLaw fun h hh => by rw [hsum_eq h]; exact hh
  refine (hev_le.trans haz).trans (le_of_eq ?_)
  congr 2; dsimp only [V_az, s]; field_simp [hB_r.ne', hs_pos.ne', hu_star_pos.ne', hCsg.ne']

/-- **Proposition C.2 & Lemma D.1 (General Measurable Public & Stop Space Interface, `PUBLIC` Closure):**
    Works over ANY measurable public-randomness probability space `(asc.Ω_pub, asc.instMeas, asc.pub, asc.hpub)`,
    ANY measurable stop probability spaces `(Stop, instMeas, q, hq)` in Option (ii), and ANY measurable
    integrable stop-dependent Hermitian drift tests `T_op : Stop → Fin m → HermitianMat d_rep ℂ`,
    assuming ONLY the coupled-history `asc.pub`-averaged measurable Holevo bound
    `∫ ω, (∫ t, I_Hol(χ : τ_t(y_{<j}(ω, χ))) ∂q) ∂asc.pub ≤ C_hol ξ_j² E_j`
    (zero `[Fintype Ω_pub]`, zero `[Fintype Stop]`, zero continuity on `τ` or `T_op`). -/
theorem prop_feedback_rates_general_measurable
    {r g m B : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (P : FeedbackProtocol r g m B γ)
    (ξ : Fin (g * rotStep r γ + 1) → ℝ) (u_star : ℝ)
    (hu_le : ∀ k, P.u k ≤ u_star)
    (hu_last : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val →
      (j.val - 1) / rotStep r γ = g - 1 → P.u j = u_star)
    (hξ_pos : ∀ k, 0 < ξ k) (hξ_le_u : ∀ k, ξ k ≤ P.u k)
    (hξ_mono : Monotone ξ)
    (hξ_step : ∀ k j, k < j → pathGram (rotp r g γ) j k ≠ 0 → ξ j ≤ 2 * ξ k)
    (b : Fin m → ℝ) (V_ω v W : ℝ)
    (hv_le : v ≤ V_ω) (hW_nn : 0 ≤ W)
    (C_noise C_β C_T C_hol C_sg Λ : ℝ)
    (hCnoise : 0 ≤ C_noise) (hCβ : 0 ≤ C_β) (hCT : 0 ≤ C_T) (hChol : 0 ≤ C_hol) (hCsg : 0 < C_sg)
    (hu_star_sq : u_star ^ 2 ≤ γ / (8192 * (1 + C_β) * (r : ℝ)))
    (hΛ_ge : feedbackGeneralLambda C_noise C_β C_T C_hol ≤ Λ)
    (hB : Λ * (rotStep r γ : ℝ) ≤ (B : ℝ))
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (hm0 : ∀ y_past, m_step 0 y_past = b)
    (V_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → ℝ)
    (hV_ge : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val → ∀ y_past, v ≤ V_step j y_past)
    (hΔ_bound : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val → ∀ (y_past : Fin j.val → Fin m → ℝ),
      let y_ext : Fin (g * rotStep r γ + 1) → Fin m → ℝ :=
        fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
      let cHat := pathPred (rotp r g γ) y_ext j
      let Δ_j := (V_step j y_past + ∑ i : Fin m, (m_step j y_past i - cHat i) ^ 2) -
        (V_ω + ∑ i : Fin m, (b i - cHat i) ^ 2)
      let e_j := V_step j y_past - v + vecNormSq (fun i => m_step j y_past i - b i)
      Δ_j ≤ γ * (W + e_j) / 8)
    (hβ_bound : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val →
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      probExpect P.stepLaw (fun h =>
        vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) ≤
        C_β * (P.u j) ^ 4 * E_j)
    (hnoise_cond : ∀ (k : Fin (g * rotStep r γ + 1)),
      let E_k : ℝ := if k.val = 0 then W
        else W + probExpect P.stepLaw (fun h =>
          V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
      ∃ d' : Fin (P.S_shot k.val) → ℝ,
        probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
            let μ := signFullMean Q q (fun r' => y r'.1)
            (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ))) ≤
          C_noise * (P.u k) ^ 2 * E_k)
    (hmesh : ∀ (k : Fin (g * rotStep r γ + 1)),
      ∑ i : Fin m, (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) ≤ (P.u k) ^ 2 * W)
    {d_rep : Fin (g * rotStep r γ) → Type}
    [∀ j', Fintype (d_rep j')] [∀ j', DecidableEq (d_rep j')]
    (opts : ∀ j' : Fin (g * rotStep r γ),
      MeasStepReplayOption (j'.val + 1) m (ξ ⟨j'.val + 1, by omega⟩) γ (d_rep j'))
    (hopt_mean : ∀ (j' : Fin (g * rotStep r γ)) (y_past : Fin (j'.val + 1) → Fin m → ℝ) (i : Fin m),
      (opts j').avgDriftMean (r := r) (g := g) (γ := γ) ⟨j'.val + 1, by omega⟩
        (ξ ⟨j'.val + 1, by omega⟩) y_past i =
        m_step ⟨j'.val + 1, by omega⟩ y_past i - b i)
    (hopt_sq : ∀ (j' : Fin (g * rotStep r γ)),
      let j : Fin (g * rotStep r γ + 1) := ⟨j'.val + 1, by omega⟩
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      probExpect P.stepLaw (fun h =>
        ∑ i : Fin m, (opts j').avgDriftSq (r := r) (g := g) (γ := γ) j (ξ j) (P.yPastOf h j) i) ≤
        C_T * E_j)
    (asc : MeasAdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (hopt_hol : ∀ (j' : Fin (g * rotStep r γ)) (Stop : Type) (instMeas : MeasurableSpace Stop)
      (q : @Measure Stop instMeas) (hq : @IsProbabilityMeasure Stop instMeas q)
      (τ : Stop → (Fin (j'.val + 1) → Fin m → ℝ) → MState (d_rep j'))
      (hτ_meas : ∀ y_past a b, @Measurable Stop ℂ instMeas _ (fun t => (τ t y_past).m a b))
      (T_op : Stop → Fin m → HermitianMat (d_rep j') ℂ)
      (hT_mean_int : ∀ y_past i,
        letI := instMeas
        Integrable (fun t => ((τ t y_past).m * (T_op t i).mat).trace.re) q)
      (hT_sq_int : ∀ y_past i,
        letI := instMeas
        Integrable (fun t => ((τ t y_past).m * ((T_op t i).mat * (T_op t i).mat)).trace.re) q),
      opts j' = MeasStepReplayOption.holevo Stop instMeas q hq τ hτ_meas T_op hT_mean_int hT_sq_int →
      let j : Fin (g * rotStep r γ + 1) := ⟨j'.val + 1, by omega⟩
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      letI := asc.instMeas
      letI := instMeas
      (∀ ω, Integrable (fun t => WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
        (fun sv => τ t (P.measCoupledYPast asc ω sv j))) q) ∧
      (∫ ω, (∫ t, WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
        (fun sv => τ t (P.measCoupledYPast asc ω sv j)) ∂q) ∂asc.pub) ≤
        C_hol * (ξ j) ^ 2 * E_j)
    (hsubg : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val →
      (j.val - 1) / rotStep r γ = g - 1 →
      ∀ (y_past : Fin j.val → Fin m → ℝ) (i : Fin m) (t : ℝ),
        let Q := P.shotLaw j y_past
        let μ := probExpect Q (fun y => P.shotSignSum j.val y i)
        probExpect Q (fun y => Real.exp (t * (P.shotSignSum j.val y i - μ))) ≤
          Real.exp (C_sg * t ^ 2)) :
    let s := rotStep r γ
    let T := g * s
    let mBar : DepPrefix P.StepOut (T + 1) → Fin m → ℝ := fun h i =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        P.piWeight j * m_step j (P.yPastOf h j) i
    let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
    probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) ≤
      9 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 32 * vecNormSq β₀ ∧
    probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - b i)) ≤
      20 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 68 * vecNormSq β₀ ∧
    (∀ (i : Fin m) {θ : ℝ}, 0 ≤ θ →
      probEvent P.stepLaw (fun h => θ ≤ |P.hHat u_star h i - P.hBar h i|) ≤
        2 * Real.exp (-(B : ℝ) * (s : ℝ) * u_star ^ 2 * θ ^ 2 / (4 * C_sg))) := by
  intro s T mBar β₀
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hs_pos_nat, _, hs_le⟩ := rotStep_bounds hr1 hγ0 hγ1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos_nat
  have hΛ : 1 ≤ Λ := le_trans (le_max_left _ _) hΛ_ge
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hB_r : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le (mul_pos hΛ_pos hs_pos) hB
  have hB_pos : 0 < B := Nat.cast_pos.mp hB_r
  have hu_star_pos : 0 < u_star := lt_of_lt_of_le (P.hu_pos 0) (hu_le 0)
  let C_z : ℝ := 3 * (C_noise + 1)
  let C_su : ℝ := 1 / (16 * (1 + C_β))
  have hCz_nn : 0 ≤ C_z := by dsimp only [C_z]; positivity
  have hsu : (s : ℝ) * u_star ^ 2 ≤ C_su := by
    calc (s : ℝ) * u_star ^ 2
        ≤ (512 * ((r : ℝ) / γ)) * (γ / (8192 * (1 + C_β) * (r : ℝ))) :=
          mul_le_mul hs_le hu_star_sq (sq_nonneg u_star) (by positivity)
      _ = 1 / (16 * (1 + C_β)) := by field_simp [hγ0.ne', hr_pos.ne', (show (0 : ℝ) < 1 + C_β by linarith).ne']; ring
  let p := rotp r g γ
  let E : Fin (T + 1) → ℝ := fun k =>
    if k.val = 0 then W
    else W + probExpect P.stepLaw (fun h =>
      V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
  have hE0 : E 0 = W := rfl
  have he_nn : ∀ (j : Fin (T + 1)), 0 < j.val → ∀ h,
      0 ≤ V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i) := fun j hj h =>
    add_nonneg (sub_nonneg.mpr (hV_ge j hj _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hW_le_E : ∀ k : Fin (T + 1), W ≤ E k := fun k => by
    dsimp only [E]; split_ifs with hk0
    · exact le_rfl
    · linarith [probExpect_nonneg P.stepLaw (he_nn k (Nat.pos_of_ne_zero hk0))]
  have hE_nn : ∀ k : Fin (T + 1), 0 ≤ E k := fun k => le_trans hW_nn (hW_le_E k)
  let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
  let f_step : DepPrefix P.StepOut (T + 1) → Fin (T + 1) → Fin m → ℝ :=
    fun h k i => m_step k (P.yPastOf h k) i - b i
  let A : ℝ := probExpect P.stepLaw (fun h => frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩))
  have hA_nn : 0 ≤ A := probExpect_nonneg P.stepLaw fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD_nn : 0 ≤ D := add_nonneg (mul_nonneg hs_pos.le hW_nn) (Finset.sum_nonneg fun k _ => hE_nn k)
  -- PART 1: Row-noise bound via `m_hN_le`, `m_hC_le`, `feedback_martingale_remainder_measurable`
  have hrow_noise :
      2 * |∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (· < j),
          pathGram p j k * probExpect P.stepLaw (fun h =>
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i))| ≤
      (1 / 8192 : ℝ) * (A + γ ^ 2 * D) := by
    let := asc.instMeas
    let : MeasurableSpace (SignVec P.totalBits) := ⊤
    have : IsProbabilityMeasure (mJointMeasure asc) := mJointMeasure_isProb asc
    let K := P.totalBits
    let f_val : asc.Ω_pub → Fin (T + 1) → Fin m → SignVec K → ℝ :=
      fun ω k i sv => m_step k (P.yPastOf (mTrOf P asc ω sv) k) i - b i
    have hN_le := m_hN_le hs_pos hB_r P asc m_step b hm0
    have hC_le := m_hC_le hg hgr hγ0 hγ1 hs_pos hB_r P ξ u_star hu_le hξ_pos hξ_le_u hξ_mono hξ_step
      b v W C_noise C_β C_T C_hol Λ hW_nn hCnoise hCβ hCT hChol hΛ hB hsu
      m_step hm0 V_step hV_ge hβ_bound hnoise_cond hmesh opts hopt_mean hopt_sq asc hopt_hol
    have hf_s_meas : ∀ k i sv, Measurable (fun ω => f_val ω k i sv) := fun k i sv =>
      asc.measurable_comp_decodeHist_all (fun φ => m_step k (P.yPastOf (P.bitToStepEquiv (φ sv)) k) i - b i)
    have hf_s_bd : ∀ k i sv, ∃ C : ℝ, ∀ ω, ‖f_val ω k i sv‖ ≤ C := fun k i sv =>
      asc.bounded_comp_decodeHist_all (fun φ => m_step k (P.yPastOf (P.bitToStepEquiv (φ sv)) k) i - b i)
    have hR_le : |mExpect asc (fun ω sv => ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
          ∑ k : Fin (T + 1), p k q * mZVal P asc ω k i sv)| ≤
        Real.sqrt (C_z / 1024) * γ * Real.sqrt (A * D / (B : ℝ)) := by
      have hrem := feedback_martingale_remainder_measurable (r := r) (g := g) (m := m) (γ := γ) (B := B)
        hg hgr hγ0 hγ1 hB_pos (mJointMeasure asc)
        (fun x k i => f_val x.1 k i x.2) (fun x k i => mZVal P asc x.1 k i x.2)
        W E C_z hE0 hW_nn hE_nn hCz_nn
        (fun k i => (integrable_mJoint_of_slice asc (fun ω sv => f_val ω k i sv) (hf_s_meas k i) (hf_s_bd k i)).aestronglyMeasurable)
        (fun k i => (integrable_mJoint_of_slice asc (fun ω sv => mZVal P asc ω k i sv)
          (m_mZVal_meas P asc k i) (m_mZVal_bd P asc k i)).aestronglyMeasurable)
        (fun k i => integrable_mJoint_of_slice asc (fun ω sv => (f_val ω k i sv) ^ 2)
          (fun sv => (hf_s_meas k i sv).pow_const 2)
          (fun sv => m_bd_sq (hf_s_bd k i sv)))
        (fun k i => integrable_mJoint_of_slice asc (fun ω sv => (mZVal P asc ω k i sv) ^ 2)
          (fun sv => (m_mZVal_meas P asc k i sv).pow_const 2)
          (fun sv => m_bd_sq (m_mZVal_bd P asc k i sv)))
        (fun k₁ k₂ hne i => by
          rw [mExpect_eq_integral_mJoint asc (fun ω sv => mZVal P asc ω k₁ i sv * mZVal P asc ω k₂ i sv)
            (integrable_mJoint_of_slice asc _
              (fun sv => (m_mZVal_meas P asc k₁ i sv).mul (m_mZVal_meas P asc k₂ i sv))
              (fun sv => m_bd_mul (m_mZVal_bd P asc k₁ i sv) (m_mZVal_bd P asc k₂ i sv)))]
          exact m_hz_orth hs_pos hB_r P asc k₁ k₂ hne i)
        (fun k => by
          rw [mExpect_eq_integral_mJoint asc (fun ω sv => ∑ i : Fin m, (mZVal P asc ω k i sv) ^ 2)
            (integrable_mJoint_of_slice asc _
              (fun sv => Finset.measurable_sum Finset.univ fun i _ => (m_mZVal_meas P asc k i sv).pow_const 2)
              (fun sv => m_bd_finsetSum Finset.univ _ fun i _ => m_bd_sq (m_mZVal_bd P asc k i sv)))]
          exact m_hz_L2 hs_pos hB_r P asc W C_noise E hW_le_E hnoise_cond hmesh k)
      have hA_eq : (∫ x, frobSq (driftMatrix p (fun k i => f_val x.1 k i x.2) ⟨T, Nat.lt_succ_self T⟩) ∂(mJointMeasure asc)) = A := by
        rw [mExpect_eq_integral_mJoint asc (fun ω sv => frobSq (driftMatrix p (fun k i => f_val ω k i sv) ⟨T, Nat.lt_succ_self T⟩))
          (integrable_mJoint_of_slice asc _
            (fun sv => asc.measurable_comp_decodeHist_all (fun φ => frobSq (driftMatrix p (f_step (P.bitToStepEquiv (φ sv))) ⟨T, Nat.lt_succ_self T⟩)))
            (fun sv => asc.bounded_comp_decodeHist_all (fun φ => frobSq (driftMatrix p (f_step (P.bitToStepEquiv (φ sv))) ⟨T, Nat.lt_succ_self T⟩))))]
        exact m_hlaw_tr P asc (fun h => frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩))
      have hLHS_eq : (∫ x, ∑ q : Fin (g + 1), ∑ i : Fin m,
            driftMatrix p (fun k i' => f_val x.1 k i' x.2) ⟨T, Nat.lt_succ_self T⟩ q i *
              ∑ k : Fin (T + 1), p k q * mZVal P asc x.1 k i x.2 ∂(mJointMeasure asc)) =
          mExpect asc (fun ω sv => ∑ q : Fin (g + 1), ∑ i : Fin m,
            driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
              ∑ k : Fin (T + 1), p k q * mZVal P asc ω k i sv) := by
        let G_lhs : asc.Ω_pub → SignVec K → ℝ := fun ω sv =>
          ∑ q : Fin (g + 1), ∑ i : Fin m,
            driftMatrix p (fun k i' => f_val ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
              ∑ k : Fin (T + 1), p k q * mZVal P asc ω k i sv
        refine mExpect_eq_integral_mJoint asc G_lhs (integrable_mJoint_of_slice asc G_lhs ?_ ?_)
        · intro sv
          exact Finset.measurable_sum Finset.univ fun q _ => Finset.measurable_sum Finset.univ fun i _ =>
            (asc.measurable_comp_decodeHist_all (fun φ => driftMatrix p (f_step (P.bitToStepEquiv (φ sv))) ⟨T, Nat.lt_succ_self T⟩ q i)).mul
              (Finset.measurable_sum Finset.univ fun k _ => measurable_const.mul (m_mZVal_meas P asc k i sv))
        · intro sv
          exact m_bd_finsetSum Finset.univ _ fun q _ => m_bd_finsetSum Finset.univ _ fun i _ =>
            m_bd_mul (asc.bounded_comp_decodeHist_all (fun φ => driftMatrix p (f_step (P.bitToStepEquiv (φ sv))) ⟨T, Nat.lt_succ_self T⟩ q i))
              (m_bd_finsetSum Finset.univ _ fun k _ => m_bd_mul (m_bd_const _) (m_mZVal_bd P asc k i sv))
      dsimp only at hrem
      rw [hLHS_eq, hA_eq] at hrem
      exact hrem
    have hB_ge_Λ : Λ ≤ (B : ℝ) := by
      have h1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos_nat
      nlinarith
    have hCfb_nn : 0 ≤ feedbackNoiseConst 4 C_z C_β C_su C_T C_hol := by
      unfold feedbackNoiseConst; exact Real.sqrt_nonneg _
    have hcomb := feedback_row_noise_bound hA_nn hD_nn hγ0.le hΛ hB_ge_Λ hCfb_nn hCz_nn hN_le hC_le hR_le
    have hfrac : (2 * feedbackNoiseConst 4 C_z C_β C_su C_T C_hol + Real.sqrt (C_z / 1024)) / Real.sqrt Λ ≤ 1 / 8192 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hΛ_pos)]
      have h1 : (8192 * (2 * feedbackNoiseConst 4 C_z C_β C_su C_T C_hol + Real.sqrt (C_z / 1024))) ^ 2 ≤ Λ :=
        le_trans (le_max_right _ _) hΛ_ge
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by positivity)] at h2; linarith
    exact hcomb.trans (mul_le_mul_of_nonneg_right hfrac (by positivity))
  -- PART 2: Telescope via `m_hpt_sum`, `m_hβ0_term`, `m_hβk_term`
  have htele : A + (27 / 32 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        pathWeight p j * probExpect P.stepLaw (fun h =>
          V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)) ≤
      (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        pathWeight p j * (V_ω - v + γ * W / 8)) +
      2 * |∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        ∑ k ∈ Finset.univ.filter (· < j),
          pathGram p j k * probExpect P.stepLaw (fun h =>
            vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i))| +
      ((1 / 4 : ℝ) * A + 64 * (r : ℝ) ^ 2 * vecNormSq β₀) +
      ((1 + C_β) / 512) * γ ^ 2 * C_su * D := by
    have hE_pt := probExpect_mono P.stepLaw (m_hpt_sum hg hgr hγ0 hγ1 P b V_ω v W m_step hm0 V_step hV_ge hΔ_bound)
    have hβ0_term := m_hβ0_term P b m_step hm0
    have hβk_term := m_hβk_term hg hgr hγ0 hγ1 hs_pos P u_star hu_le b v W C_β hW_nn hCβ hsu m_step V_step hV_ge hβ_bound
    have hLHS_eq : probExpect P.stepLaw (fun h =>
          frobSq (driftMatrix p (f_step h) ⟨T, Nat.lt_succ_self T⟩) +
          (27 / 32 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            pathWeight p j * (V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j))) =
        A + (27 / 32 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          pathWeight p j * probExpect P.stepLaw (fun h =>
            V_step j (P.yPastOf h j) - v + vecNormSq (f_step h j)) := by
      rw [probExpect_add, probExpect_smul]; congr 2
      unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => by ring
    rw [hLHS_eq] at hE_pt
    have hRHS_split : probExpect P.stepLaw (fun h =>
          (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            pathWeight p j * (V_ω - v + γ * W / 8)) -
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            ∑ k ∈ Finset.univ.filter (· < j),
              pathGram p j k * vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i) -
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            pathGram p j 0 * vecDot (f_step h j) β₀ -
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
              pathGram p j k * vecDot (f_step h j)
                (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          pathWeight p j * (V_ω - v + γ * W / 8)) -
        2 * (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          ∑ k ∈ Finset.univ.filter (· < j),
            pathGram p j k * probExpect P.stepLaw (fun h =>
              vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i))) +
        probExpect P.stepLaw (fun h => -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          pathGram p j 0 * vecDot (f_step h j) β₀)) +
        probExpect P.stepLaw (fun h => -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
          ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
            pathGram p j k * vecDot (f_step h j)
              (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i))) := by
      have hrew : ∀ h : DepPrefix P.StepOut (T + 1),
          (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            pathWeight p j * (V_ω - v + γ * W / 8)) -
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            ∑ k ∈ Finset.univ.filter (· < j),
              pathGram p j k * vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i) -
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            pathGram p j 0 * vecDot (f_step h j) β₀ -
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
              pathGram p j k * vecDot (f_step h j)
                (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i) =
          ((∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            pathWeight p j * (V_ω - v + γ * W / 8)) -
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            ∑ k ∈ Finset.univ.filter (· < j),
              pathGram p j k * vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)) +
          -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            pathGram p j 0 * vecDot (f_step h j) β₀) +
          -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k < j),
              pathGram p j k * vecDot (f_step h j)
                (fun i => P.hVal k (P.yPastOf h k) i - m_step k (P.yPastOf h k) i)) := fun _ => by ring
      simp_rw [hrew, probExpect_add, probExpect_sub, probExpect_const, probExpect_smul]
      congr 3; congr 1
      unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => by ring
    rw [hRHS_split] at hE_pt
    have hneg_abs := neg_le_abs (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
      ∑ k ∈ Finset.univ.filter (· < j),
        pathGram p j k * probExpect P.stepLaw (fun h =>
          vecDot (f_step h j) (fun i => P.yOf h k i - P.hVal k (P.yPastOf h k) i)))
    linarith
  -- PART 3 & PART 4
  obtain ⟨hγ2D_bound, hmBar_bound⟩ := m_part3_A_mBar hg hgr hγ0 hγ1 P b V_ω v W C_β hv_le hW_nn hCβ
    m_step V_step hV_ge hrow_noise htele
  have hhBar_bound := m_part3_hBar hg hgr hγ0 hγ1 P u_star hu_le b V_ω v W C_β hv_le hW_nn hCβ hsu
    m_step V_step hV_ge hβ_bound hγ2D_bound hmBar_bound
  exact ⟨hmBar_bound, hhBar_bound, m_part4_tail hg hgr hγ0 hγ1 hs_pos hB_r P u_star C_sg hu_star_pos hCsg hu_last hsubg⟩

/-- Finite-space recovery: embeds any finite `AdaptiveSignCoupling` and finite `StepReplayOption`
    family directly into `prop_feedback_rates_general_measurable` via `.toMeas`. -/
theorem prop_feedback_rates_general_measurable_of_finite
    {r g m B : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (P : FeedbackProtocol r g m B γ)
    (ξ : Fin (g * rotStep r γ + 1) → ℝ) (u_star : ℝ)
    (hu_le : ∀ k, P.u k ≤ u_star)
    (hu_last : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val →
      (j.val - 1) / rotStep r γ = g - 1 → P.u j = u_star)
    (hξ_pos : ∀ k, 0 < ξ k) (hξ_le_u : ∀ k, ξ k ≤ P.u k)
    (hξ_mono : Monotone ξ)
    (hξ_step : ∀ k j, k < j → pathGram (rotp r g γ) j k ≠ 0 → ξ j ≤ 2 * ξ k)
    (b : Fin m → ℝ) (V_ω v W : ℝ)
    (hv_le : v ≤ V_ω) (hW_nn : 0 ≤ W)
    (C_noise C_β C_T C_hol C_sg Λ : ℝ)
    (hCnoise : 0 ≤ C_noise) (hCβ : 0 ≤ C_β) (hCT : 0 ≤ C_T) (hChol : 0 ≤ C_hol) (hCsg : 0 < C_sg)
    (hu_star_sq : u_star ^ 2 ≤ γ / (8192 * (1 + C_β) * (r : ℝ)))
    (hΛ_ge : feedbackGeneralLambda C_noise C_β C_T C_hol ≤ Λ)
    (hB : Λ * (rotStep r γ : ℝ) ≤ (B : ℝ))
    (m_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ)
    (hm0 : ∀ y_past, m_step 0 y_past = b)
    (V_step : ∀ j : Fin (g * rotStep r γ + 1), (Fin j.val → Fin m → ℝ) → ℝ)
    (hV_ge : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val → ∀ y_past, v ≤ V_step j y_past)
    (hΔ_bound : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val → ∀ (y_past : Fin j.val → Fin m → ℝ),
      let y_ext : Fin (g * rotStep r γ + 1) → Fin m → ℝ :=
        fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
      let cHat := pathPred (rotp r g γ) y_ext j
      let Δ_j := (V_step j y_past + ∑ i : Fin m, (m_step j y_past i - cHat i) ^ 2) -
        (V_ω + ∑ i : Fin m, (b i - cHat i) ^ 2)
      let e_j := V_step j y_past - v + vecNormSq (fun i => m_step j y_past i - b i)
      Δ_j ≤ γ * (W + e_j) / 8)
    (hβ_bound : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val →
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      probExpect P.stepLaw (fun h =>
        vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) ≤
        C_β * (P.u j) ^ 4 * E_j)
    (hnoise_cond : ∀ (k : Fin (g * rotStep r γ + 1)),
      let E_k : ℝ := if k.val = 0 then W
        else W + probExpect P.stepLaw (fun h =>
          V_step k (P.yPastOf h k) - v + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
      ∃ d' : Fin (P.S_shot k.val) → ℝ,
        probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
            let μ := signFullMean Q q (fun r' => y r'.1)
            (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ))) ≤
          C_noise * (P.u k) ^ 2 * E_k)
    (hmesh : ∀ (k : Fin (g * rotStep r γ + 1)),
      ∑ i : Fin m, (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) ≤ (P.u k) ^ 2 * W)
    {d_rep : Fin (g * rotStep r γ) → Type}
    [∀ j', Fintype (d_rep j')] [∀ j', DecidableEq (d_rep j')]
    (opts : ∀ j' : Fin (g * rotStep r γ),
      StepReplayOption (j'.val + 1) m (ξ ⟨j'.val + 1, by omega⟩) γ (d_rep j'))
    (hopt_mean : ∀ (j' : Fin (g * rotStep r γ)) (y_past : Fin (j'.val + 1) → Fin m → ℝ) (i : Fin m),
      (opts j').avgExpVal (r := r) (g := g) (γ := γ) ⟨j'.val + 1, by omega⟩
        (ξ ⟨j'.val + 1, by omega⟩) y_past ((opts j').driftOp i).mat =
        m_step ⟨j'.val + 1, by omega⟩ y_past i - b i)
    (hopt_sq : ∀ (j' : Fin (g * rotStep r γ)),
      let j : Fin (g * rotStep r γ + 1) := ⟨j'.val + 1, by omega⟩
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      probExpect P.stepLaw (fun h =>
        ∑ i : Fin m, (opts j').avgExpVal (r := r) (g := g) (γ := γ) j (ξ j)
          (P.yPastOf h j) (((opts j').driftOp i).mat * ((opts j').driftOp i).mat)) ≤
        C_T * E_j)
    (asc : AdaptiveSignCoupling P.totalBits P.M_flat P.hM_flat P.muFlat P.hmuFlat)
    (hopt_hol : ∀ (j' : Fin (g * rotStep r γ)) (Stop : Type) (instFin : Fintype Stop)
      (q : @ProbDistribution Stop instFin)
      (τ : Stop → (Fin (j'.val + 1) → Fin m → ℝ) → MState (d_rep j'))
      (T_op : Fin m → HermitianMat (d_rep j') ℂ),
      opts j' = StepReplayOption.holevo Stop instFin q τ T_op →
      let j : Fin (g * rotStep r γ + 1) := ⟨j'.val + 1, by omega⟩
      let E_j : ℝ := W + probExpect P.stepLaw (fun h =>
        V_step j (P.yPastOf h j) - v + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))
      let _ := asc.instFin
      let _ := instFin
      ∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) *
        ∑ t : Stop, (q t : ℝ) * WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
          (fun sv => τ t (P.coupledYPast asc ω sv j)) ≤
        C_hol * (ξ j) ^ 2 * E_j)
    (hsubg : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val →
      (j.val - 1) / rotStep r γ = g - 1 →
      ∀ (y_past : Fin j.val → Fin m → ℝ) (i : Fin m) (t : ℝ),
        let Q := P.shotLaw j y_past
        let μ := probExpect Q (fun y => P.shotSignSum j.val y i)
        probExpect Q (fun y => Real.exp (t * (P.shotSignSum j.val y i - μ))) ≤
          Real.exp (C_sg * t ^ 2)) :
    let s := rotStep r γ
    let T := g * s
    let mBar : DepPrefix P.StepOut (T + 1) → Fin m → ℝ := fun h i =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        P.piWeight j * m_step j (P.yPastOf h j) i
    let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
    probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) ≤
      9 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 32 * vecNormSq β₀ ∧
    probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - b i)) ≤
      20 * ((g : ℝ) / (r : ℝ)) * (V_ω - v + γ * W) + 68 * vecNormSq β₀ ∧
    (∀ (i : Fin m) {θ : ℝ}, 0 ≤ θ →
      probEvent P.stepLaw (fun h => θ ≤ |P.hHat u_star h i - P.hBar h i|) ≤
        2 * Real.exp (-(B : ℝ) * (s : ℝ) * u_star ^ 2 * θ ^ 2 / (4 * C_sg))) := by
  refine prop_feedback_rates_general_measurable hg hgr hγ0 hγ1 P ξ u_star hu_le hu_last
    hξ_pos hξ_le_u hξ_mono hξ_step b V_ω v W hv_le hW_nn
    C_noise C_β C_T C_hol C_sg Λ hCnoise hCβ hCT hChol hCsg hu_star_sq hΛ_ge hB
    m_step hm0 V_step hV_ge hΔ_bound hβ_bound hnoise_cond hmesh
    (fun j' => (opts j').toMeas)
    (fun j' y_past i => by
      rw [StepReplayOption.toMeas_avgDriftMean]
      exact hopt_mean j' y_past i)
    (fun j' => by
      have h1 := hopt_sq j'
      dsimp only at h1 ⊢
      have heq : (fun h => ∑ i : Fin m, (opts j').toMeas.avgDriftSq (r := r) (g := g) (γ := γ)
            ⟨j'.val + 1, by omega⟩ (ξ ⟨j'.val + 1, by omega⟩) (P.yPastOf h ⟨j'.val + 1, by omega⟩) i) =
          fun h => ∑ i : Fin m, (opts j').avgExpVal (r := r) (g := g) (γ := γ)
            ⟨j'.val + 1, by omega⟩ (ξ ⟨j'.val + 1, by omega⟩) (P.yPastOf h ⟨j'.val + 1, by omega⟩)
            (((opts j').driftOp i).mat * ((opts j').driftOp i).mat) := funext fun h =>
        Finset.sum_congr rfl fun i _ => StepReplayOption.toMeas_avgDriftSq _ _ _ _ _
      rwa [heq])
    asc.toMeas ?_ hsubg
  intro j' Stop instMeas q hq τ hτ_meas T_op hT_m hT_sq heq
  cases hopt_j : opts j' with
  | field σ₀ H₀ T_op' α' =>
    rw [hopt_j] at heq; simp only [StepReplayOption.toMeas] at heq; cases heq
  | holevo Stop' instFin' q' τ' T_op' =>
    rw [hopt_j] at heq; dsimp only [StepReplayOption.toMeas] at heq
    cases heq
    let := asc.instFin
    let := instFin'
    refine ⟨fun ω => integrable_probDistMeasure q' _, ?_⟩
    have hinner : ∀ ω : asc.Ω_pub,
        (letI : MeasurableSpace Stop := ⊤
         ∫ t, WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
           (fun sv => τ t (P.measCoupledYPast asc.toMeas ω sv ⟨j'.val + 1, by omega⟩)) ∂(probDistMeasure q')) =
        ∑ t : Stop, (q' t : ℝ) * WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
          (fun sv => τ t (P.coupledYPast asc ω sv ⟨j'.val + 1, by omega⟩)) := fun ω =>
      integral_probDistMeasure q' _
    change (letI : MeasurableSpace asc.Ω_pub := ⊤
      ∫ ω, (letI : MeasurableSpace Stop := ⊤
        ∫ t, WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
          (fun sv => τ t (P.measCoupledYPast asc.toMeas ω sv ⟨j'.val + 1, by omega⟩)) ∂(probDistMeasure q'))
        ∂(probDistMeasure asc.pub)) ≤ _
    rw [integral_probDistMeasure asc.pub]
    simp_rw [hinner]
    exact hopt_hol j' Stop instFin' q' τ T_op' hopt_j

end MeasFeedbackRatesEngine

/-! ## Section 4: Concrete Non-Finite & Discontinuous `PUBLIC` Verification Checks -/

section PublicConcreteChecks

private def ket0State : MState Qubit :=
  MState.pure ({ vec := fun q => if q = 0 then 1 else 0, normalized' := by simp [Fin.sum_univ_two] } : Ket Qubit)

private def thresholdTestZXHerm (t : ℝ) : HermitianMat Qubit ℂ :=
  ⟨thresholdTestZX t, thresholdTestZX_herm t⟩

private def scaledThresholdTestZXHerm (c t : ℝ) : HermitianMat Qubit ℂ :=
  ⟨((c : ℝ) : ℂ) • thresholdTestZX t, by
    show (((c : ℝ) : ℂ) • thresholdTestZX t)ᴴ = ((c : ℝ) : ℂ) • thresholdTestZX t
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, thresholdTestZX_herm t]⟩

private lemma ket0State_m_entry (i j : Qubit) :
    ket0State.m i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  change (if i = 0 then (1 : ℂ) else 0) * star (if j = 0 then (1 : ℂ) else 0) = _
  fin_cases i <;> fin_cases j <;> simp

private lemma ket0State_trace_Z : (ket0State.m * pauli1Mat Pauli1.Z).trace.re = 1 := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, ket0State_m_entry, pauli1Mat, Qubit.Z]

private lemma ket0State_trace_X : (ket0State.m * pauli1Mat Pauli1.X).trace.re = 0 := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, ket0State_m_entry, pauli1Mat, Qubit.X]

private lemma thresholdTestZX_sq_one (t : ℝ) : thresholdTestZX t * thresholdTestZX t = 1 := by
  unfold thresholdTestZX; split_ifs <;> exact pauli1Mat_sq_one _

private lemma ket0State_trace_thresholdTestZX (t : ℝ) :
    (ket0State.m * thresholdTestZX t).trace.re = if t ≤ (1 / 2 : ℝ) then 1 else 0 := by
  unfold thresholdTestZX; split_ifs
  · exact ket0State_trace_Z
  · exact ket0State_trace_X

private lemma ket0State_trace_thresholdTestZX_sq (t : ℝ) :
    (ket0State.m * (thresholdTestZX t * thresholdTestZX t)).trace.re = 1 := by
  rw [thresholdTestZX_sq_one, Matrix.mul_one, ket0State.tr', Complex.one_re]

private lemma integral_indicator_le_half :
    ∫ t, (if t ≤ (1 / 2 : ℝ) then (1 : ℝ) else 0) ∂(volume.restrict (Ioc (0 : ℝ) 1)) = 1 / 2 := by
  have hind : (fun t : ℝ => if t ≤ (1 / 2 : ℝ) then (1 : ℝ) else 0) =
      Set.indicator (Iic (1 / 2 : ℝ)) (fun _ => (1 : ℝ)) := funext fun t => by
    simp [Set.indicator, Set.mem_Iic]
  rw [hind, integral_indicator measurableSet_Iic, setIntegral_const, Measure.real_def,
    Measure.restrict_apply measurableSet_Iic]
  have hinter : Iic (1 / 2 : ℝ) ∩ Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) (1 / 2) := by
    ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc]; constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [hinter, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
  norm_num

private lemma holevoInfo_const_state {k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (p : ProbDistribution (SignVec k)) (σ : MState d) :
    WUP.InfoGain.holevoInfo p (fun _ => σ) = 0 := by
  unfold WUP.InfoGain.holevoInfo
  have hmix : mixState p (fun _ => σ) = σ := by
    apply MState.ext_m
    rw [mixState_mat]
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.sum_mul]
    have hnorm : ∑ s : SignVec k, ((p s : ℝ) : ℂ) = 1 := by
      have h1 : ∑ s : SignVec k, (p s : ℝ) = 1 := by exact_mod_cast p.normalized
      exact_mod_cast h1
    rw [hnorm, one_mul]
  rw [hmix, ← Finset.sum_mul]
  have hnorm : ∑ s : SignVec k, (p s : ℝ) = 1 := by exact_mod_cast p.normalized
  rw [hnorm, one_mul, sub_self]

/-- Concrete check 1 of `PUBLIC` Part C:
    `MeasStepReplayOption.holevo` on the uncountable continuous stop space `(ℝ, volume.restrict (Ioc 0 1))`
    with the strictly discontinuous stop-dependent Hermitian test `T_op t 0 = thresholdTestZXHerm t`
    (`Z` for `t ≤ 1/2`, `X` for `t > 1/2`):
    proves `Infinite ℝ`, `¬ Continuous (fun t => (T_op t 0).mat)`, exact `avgDriftMean = 1/2`,
    and exact `avgDriftSq = 1`. -/
theorem check_public_measurable_option_threshold_test :
    let q : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    have hq : IsProbabilityMeasure q := ⟨by simp [q, Real.volume_Ioc]⟩
    let T_op : ℝ → Fin 1 → HermitianMat Qubit ℂ := fun t _ => thresholdTestZXHerm t
    let hT_mean : ∀ (_y : Fin 1 → Fin 1 → ℝ) (_i : Fin 1),
        Integrable (fun t => (ket0State.m * (T_op t 0).mat).trace.re) q := fun _ _ => by
      have heq : (fun t => (ket0State.m * (T_op t 0).mat).trace.re) = fun t => if t ≤ (1 / 2 : ℝ) then (1 : ℝ) else 0 :=
        funext ket0State_trace_thresholdTestZX
      rw [heq]
      refine Integrable.of_bound
        (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun t => by split_ifs <;> norm_num)
    let hT_sq : ∀ (_y : Fin 1 → Fin 1 → ℝ) (_i : Fin 1),
        Integrable (fun t => (ket0State.m * ((T_op t 0).mat * (T_op t 0).mat)).trace.re) q := fun _ _ => by
      have heq : (fun t => (ket0State.m * ((T_op t 0).mat * (T_op t 0).mat)).trace.re) = fun _ => (1 : ℝ) :=
        funext ket0State_trace_thresholdTestZX_sq
      rw [heq]; exact integrable_const 1
    let opt : MeasStepReplayOption 1 1 1 1 Qubit :=
      MeasStepReplayOption.holevo ℝ inferInstance q hq (fun _ _ => ket0State)
        (fun _ _ _ => measurable_const) T_op
        (fun y i => by fin_cases i; exact hT_mean y 0)
        (fun y i => by fin_cases i; exact hT_sq y 0)
    Infinite ℝ ∧
    ¬ Continuous (fun t => (T_op t 0).mat) ∧
    opt.avgDriftMean (r := 1) (g := 1) (γ := 1) ⟨1, by
      have hs : 0 < rotStep 1 1 := (rotStep_bounds le_rfl zero_lt_one le_rfl).1; omega⟩ 1 (fun _ _ => 0) 0 = 1 / 2 ∧
    opt.avgDriftSq (r := 1) (g := 1) (γ := 1) ⟨1, by
      have hs : 0 < rotStep 1 1 := (rotStep_bounds le_rfl zero_lt_one le_rfl).1; omega⟩ 1 (fun _ _ => 0) 0 = 1 := by
  refine ⟨inferInstance, thresholdTestZX_not_continuous, ?_, ?_⟩
  · dsimp only [MeasStepReplayOption.avgDriftMean]
    have heq : (fun t => (ket0State.m * (thresholdTestZXHerm t).mat).trace.re) = fun t => if t ≤ (1 / 2 : ℝ) then (1 : ℝ) else 0 :=
      funext ket0State_trace_thresholdTestZX
    rw [heq]; exact integral_indicator_le_half
  · dsimp only [MeasStepReplayOption.avgDriftSq]
    have heq : (fun t => (ket0State.m * ((thresholdTestZXHerm t).mat * (thresholdTestZXHerm t).mat)).trace.re) = fun _ => (1 : ℝ) :=
      funext ket0State_trace_thresholdTestZX_sq
    rw [heq, integral_const]
    have hq : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioc]⟩
    rw [probReal_univ, one_smul]

/-- Concrete check 2 of `PUBLIC`:
    `feedback_martingale_remainder_measurable` instantiated on the uncountable continuous
    probability space `(ℝ, volume.restrict (Ioc 0 1))` with continuous `ω`-varying drift `f`
    and non-zero discontinuous orthogonal remainder `z ω 0 0 = ±1`. -/
theorem check_public_continuous_pub_martingale_remainder :
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    let s := rotStep 1 1
    let T := 1 * s
    let p := rotp 1 1 1
    let f : ℝ → Fin (T + 1) → Fin 1 → ℝ := fun ω k _ => if k.val = 0 then 0 else if ω ∈ Ioc (0 : ℝ) 1 then ω else 0
    let z : ℝ → Fin (T + 1) → Fin 1 → ℝ := fun ω k _ => if k.val = 0 then (if ω ≤ (1 / 2 : ℝ) then 1 else -1) else 0
    let E : Fin (T + 1) → ℝ := fun _ => 1
    let D : ℝ := (s : ℝ) * 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
    let A : ℝ := ∫ ω, frobSq (driftMatrix p (f ω) ⟨T, Nat.lt_succ_self T⟩) ∂μ
    Infinite ℝ ∧
    IsProbabilityMeasure μ ∧
    |∫ ω, ∑ q : Fin 2, ∑ i : Fin 1,
        driftMatrix p (f ω) ⟨T, Nat.lt_succ_self T⟩ q i * ∑ k : Fin (T + 1), p k q * z ω k i ∂μ| ≤
      Real.sqrt ((s : ℝ) / 1024) * 1 * Real.sqrt (A * D / (1 : ℝ)) := by
  intro μ s T p f z E D A
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hf_meas : ∀ k i, Measurable (fun ω => f ω k i) := fun k _ => by
    dsimp only [f]; split_ifs
    · exact measurable_const
    · exact Measurable.ite measurableSet_Ioc measurable_id measurable_const
  have hf_bd : ∀ k i, ∀ ω, ‖f ω k i‖ ≤ 1 := fun k _ ω => by
    dsimp only [f]; split_ifs with h1 h2
    · norm_num
    · rw [Real.norm_eq_abs, abs_of_nonneg h2.1.le]; exact h2.2
    · norm_num
  have hz_meas : ∀ k i, Measurable (fun ω => z ω k i) := fun k _ => by
    dsimp only [z]; split_ifs
    · exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const
    · exact measurable_const
  have hz_bd : ∀ k i, ∀ ω, ‖z ω k i‖ ≤ 1 := fun k _ ω => by
    dsimp only [z]; split_ifs <;> norm_num
  refine ⟨inferInstance, hμ, ?_⟩
  have hrem := feedback_martingale_remainder_measurable (r := 1) (g := 1) (m := 1) (γ := 1) (B := 1)
    le_rfl le_rfl zero_lt_one le_rfl Nat.one_pos μ f z
    1 E (s : ℝ) rfl zero_le_one (fun _ => zero_le_one) (Nat.cast_nonneg _)
    (fun k i => (hf_meas k i).aestronglyMeasurable)
    (fun k i => (hz_meas k i).aestronglyMeasurable)
    (fun k i => Integrable.of_bound ((hf_meas k i).pow_const 2).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := hf_bd k i ω; rw [Real.norm_eq_abs] at h1; nlinarith [abs_nonneg (f ω k i), sq_abs (f ω k i)]))
    (fun k i => Integrable.of_bound ((hz_meas k i).pow_const 2).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := hz_bd k i ω; rw [Real.norm_eq_abs] at h1; nlinarith [abs_nonneg (z ω k i), sq_abs (z ω k i)]))
    (fun k₁ k₂ hne _ => by
      have h0 : ∀ ω, z ω k₁ 0 * z ω k₂ 0 = 0 := fun ω => by
        dsimp only [z]
        by_cases h1 : k₁.val = 0
        · have h2 : k₂.val ≠ 0 := fun hk2 => hne (Fin.ext (by omega))
          simp [h1, h2]
        · simp [h1]
      have hfun : (fun ω => z ω k₁ 0 * z ω k₂ 0) = fun _ => 0 := funext h0
      rw [hfun, integral_zero])
    (fun k => by
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceIte, mul_one, E]
        have h1 : ∀ ω, ∑ i : Fin 1, (z ω k i) ^ 2 = 1 := fun ω => by
          rw [Fin.sum_univ_one]; dsimp only [z]; simp only [hk, ↓reduceIte]; split_ifs <;> norm_num
        simp_rw [h1]
        rw [integral_const, probReal_univ, one_smul, mul_one]
      · simp only [hk, ↓reduceIte, Nat.cast_one, one_mul, E, mul_one]
        have h0 : ∀ ω, ∑ i : Fin 1, (z ω k i) ^ 2 = 0 := fun ω => by
          rw [Fin.sum_univ_one]; dsimp only [z]; simp [hk]
        simp_rw [h0, integral_zero]; exact Nat.cast_nonneg _)
  simpa only [Nat.cast_one] using hrem

/-- Concrete check 3 of `PUBLIC`:
    `lem_feedback_noise_measurable` instantiated simultaneously on:
    - uncountable continuous public space `(ℝ, volume.restrict (Ioc 0 1))`,
    - uncountable continuous stop space `(ℝ, volume.restrict (Ioc 0 1))`,
    - strictly discontinuous stop- and public-dependent Hermitian test
      `T_op ω j t 0 = scaledThresholdTestZXHerm (if ω ∈ Ioc 0 1 then ω else 0) t`,
    - non-zero `ω`-varying `coeff ω 0` and non-zero `ω`-varying drift `f ω k 0 sv = ω / 2`. -/
theorem check_public_continuous_pub_and_stop_lem_feedback_noise :
    let pub : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    let s := rotStep 1 1
    let T := 1 * s
    let p := rotp 1 1 1
    let stepOf : Fin 1 → Fin (T + 1) := fun _ => 0
    let coordOf : Fin 1 → Fin 1 := fun _ => 0
    let coeff : ℝ → Fin 1 → ℝ := fun ω _ => if ω ∈ Ioc (0 : ℝ) 1 then ω / (s : ℝ) else 0
    let f : ℝ → Fin (T + 1) → Fin 1 → SignVec 1 → ℝ := fun ω k _ _ =>
      if k.val = 0 then 0 else if ω ∈ Ioc (0 : ℝ) 1 then ω / 2 else 0
    let n : ℝ → Fin (T + 1) → Fin 1 → SignVec 1 → ℝ := fun ω k i sv =>
      ∑ a ∈ Finset.univ.filter (fun a : Fin 1 => stepOf a = k ∧ coordOf a = i), coeff ω a * signCoord a sv
    let E : Fin (T + 1) → ℝ := fun _ => 1
    let D : ℝ := (s : ℝ) * 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
    let A : ℝ := ∫ ω, ∑ sv : SignVec 1, (uniformSigns 1 sv : ℝ) *
      frobSq (driftMatrix p (fun k i => f ω k i sv) ⟨T, Nat.lt_succ_self T⟩) ∂pub
    Infinite ℝ ∧
    IsProbabilityMeasure pub ∧
    ¬ Continuous thresholdTestZX ∧
    |∫ ω, ∑ sv : SignVec 1, (uniformSigns 1 sv : ℝ) *
      ∑ q : Fin 2, ∑ i : Fin 1,
        driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i *
          ∑ k : Fin (T + 1), p k q * n ω k i sv ∂pub| ≤
      feedbackNoiseConst 1 0 0 (s : ℝ) 1 0 * 1 * Real.sqrt ((A + 1 ^ 2 * D) * D / 1) := by
  intro pub s T p stepOf coordOf coeff f n E D A
  have hpub : IsProbabilityMeasure pub := ⟨by simp [pub, Real.volume_Ioc]⟩
  have hs_pos_nat : 0 < s := (rotStep_bounds le_rfl zero_lt_one le_rfl).1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos_nat
  let w : ℝ → ℝ := fun ω => if ω ∈ Ioc (0 : ℝ) 1 then ω else 0
  have hw_meas : Measurable w := Measurable.ite measurableSet_Ioc measurable_id measurable_const
  have hw_bd : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1 := fun ω => by
    dsimp only [w]; split_ifs with h
    · exact ⟨h.1.le, h.2⟩
    · exact ⟨le_rfl, zero_le_one⟩
  let spec0 : MeasReplayStepSpec 1 1 Qubit :=
    MeasReplayStepSpec.holevo ℝ inferInstance pub hpub (fun _ _ => ket0State) (fun _ _ _ => measurable_const)
  let specs : ∀ (_ω : ℝ) (_j : ℕ), MeasReplayStepSpec 1 1 Qubit := fun _ _ => spec0
  let T_op : ∀ (ω : ℝ) (j : ℕ), (specs ω j).StopType → Fin 1 → HermitianMat Qubit ℂ :=
    fun ω _ t _ => scaledThresholdTestZXHerm (w ω) t
  have hT_mean_eq : ∀ ω j t sv,
      (((specs ω j).stateAt t sv).m * (T_op ω j t 0).mat).trace.re =
        w ω * (if t ≤ (1 / 2 : ℝ) then 1 else 0) := fun ω j t sv => by
    have hmat : (T_op ω j t 0).mat = ((w ω : ℝ) : ℂ) • thresholdTestZX t := rfl
    have hst : ((specs ω j).stateAt t sv).m = ket0State.m := rfl
    rw [hmat, hst, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      ket0State_trace_thresholdTestZX]
  have hT_sq_eq : ∀ ω j t sv,
      (((specs ω j).stateAt t sv).m * ((T_op ω j t 0).mat * (T_op ω j t 0).mat)).trace.re = (w ω) ^ 2 := fun ω j t sv => by
    have hmat : (T_op ω j t 0).mat = ((w ω : ℝ) : ℂ) • thresholdTestZX t := rfl
    have hst : ((specs ω j).stateAt t sv).m = ket0State.m := rfl
    rw [hmat, hst, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, ket0State_trace_thresholdTestZX_sq, mul_one, sq]
  refine ⟨inferInstance, hpub, thresholdTestZX_not_continuous, ?_⟩
  have hfb := @lem_feedback_noise_measurable 1 1 1 1 1 1 s
    le_rfl le_rfl zero_lt_one le_rfl le_rfl (by rw [one_mul])
    ℝ inferInstance pub hpub stepOf coordOf coeff
    (fun _ => 1) (fun _ => 1) 1 (s : ℝ)
    (fun _ => zero_lt_one) (fun _ => le_rfl) (by rw [one_pow, mul_one]) (Nat.cast_nonneg _)
    (fun _ => zero_lt_one) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ _ => by norm_num)
    1 0 0 1 0 zero_le_one le_rfl le_rfl zero_le_one le_rfl
    (fun a => by
      have heq : (fun ω => coeff ω a) = fun ω => w ω / (s : ℝ) :=
        funext fun ω => by dsimp only [coeff, w]; split_ifs <;> simp
      rw [heq]; exact (hw_meas.div_const (s : ℝ)).aestronglyMeasurable)
    (fun ω k i => by
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      by_cases hk : k.val = 0
      · have hk0 : k = 0 := Fin.ext hk; subst hk0
        have hfilt : (Finset.univ.filter (fun a : Fin 1 => stepOf a = 0 ∧ coordOf a = 0)) = Finset.univ := by
          ext a; fin_cases a; simp [stepOf, coordOf]
        rw [hfilt, Fin.sum_univ_one]
        simp only [Fin.val_zero, ↓reduceIte, one_pow, one_mul, Nat.cast_mul]
        have hle : (coeff ω 0) ^ 2 ≤ 1 / ((s : ℝ) * (s : ℝ)) := by
          have heq : coeff ω 0 = w ω / (s : ℝ) := by dsimp only [coeff, w]; split_ifs <;> simp
          rw [heq, div_pow, sq (s : ℝ)]
          exact div_le_div_of_nonneg_right (by have := hw_bd ω; nlinarith) (by positivity)
        exact hle
      · have hemp : (Finset.univ.filter (fun a : Fin 1 => stepOf a = k ∧ coordOf a = 0)) = ∅ := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h; exact hk (by rw [← h.1]; rfl)
        rw [hemp, Finset.sum_empty]; positivity)
    (fun _ => 0) f (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun k _ _ => by
      dsimp only [f]; split_ifs
      · exact aestronglyMeasurable_const
      · have heq : (fun ω => if ω ∈ Ioc (0 : ℝ) 1 then ω / 2 else 0) = fun ω => w ω / 2 :=
          funext fun ω => by dsimp only [w]; split_ifs <;> simp
        rw [heq]; exact (hw_meas.div_const 2).aestronglyMeasurable)
    (fun k _ _ => by
      dsimp only [f]; split_ifs
      · simp only [zero_pow (by norm_num : 2 ≠ 0)]; exact integrable_const (0 : ℝ)
      · have h1 : (fun ω => (if ω ∈ Ioc (0 : ℝ) 1 then ω / 2 else 0) ^ 2) = fun ω => (w ω / 2) ^ 2 :=
          funext fun ω => by dsimp only [w]; split_ifs <;> simp
        rw [h1]
        exact Integrable.of_bound ((hw_meas.div_const 2).pow_const 2).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have := hw_bd ω; nlinarith))
    (fun _ _ _ => aestronglyMeasurable_const) (fun _ _ _ => integrable_const _)
    (fun _ _ _ => aestronglyMeasurable_const) (fun _ _ _ => integrable_const _)
    1 E rfl zero_le_one (fun _ => zero_le_one)
    (fun _ => by simp only [zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero, zero_mul, integral_zero]; exact le_rfl)
    (fun _ _ => by simp only [zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero, zero_mul, integral_zero]; exact le_rfl)
    (fun _ _ => Qubit) (fun _ _ => inferInstance) (fun _ _ => inferInstance) specs
    (fun r' _ x => by
      change AEStronglyMeasurable (fun _ : ℝ => measPrefixAvg (fun _ => spec0) r'
        (fun tp => replayRisk (uniformSigns 1) (measPrefixState (fun _ => spec0) r' tp) x)) pub
      exact aestronglyMeasurable_const)
    T_op
    (fun ω j' _ i sv => by
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      have heq : (fun t => (((specs ω j').stateAt t sv).m * (T_op ω j' t 0).mat).trace.re) =
          fun t => w ω * (if t ≤ (1 / 2 : ℝ) then (1 : ℝ) else 0) := funext fun t => hT_mean_eq ω j' t sv
      change Integrable (fun t => (((specs ω j').stateAt t sv).m * (T_op ω j' t 0).mat).trace.re) (specs ω j').stopMeasure
      rw [heq]
      dsimp only [specs, spec0, MeasReplayStepSpec.stopMeasure]
      refine (Integrable.of_bound
        (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun t => by split_ifs <;> norm_num)).const_mul (w ω))
    (fun ω j' _ i sv => by
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      have heq : (fun t => (((specs ω j').stateAt t sv).m * ((T_op ω j' t 0).mat * (T_op ω j' t 0).mat)).trace.re) =
          fun _ => (w ω) ^ 2 := funext fun t => hT_sq_eq ω j' t sv
      change Integrable (fun t => (((specs ω j').stateAt t sv).m * ((T_op ω j' t 0).mat * (T_op ω j' t 0).mat)).trace.re) (specs ω j').stopMeasure
      rw [heq]
      dsimp only [specs, spec0, MeasReplayStepSpec.stopMeasure]
      exact integrable_const _)
    (fun j' _ i sv => by
      fin_cases i; dsimp only
      have heq : (fun ω => (specs ω j').stepAvg (fun t =>
            (((specs ω j').stateAt t sv).m * ((T_op ω j' t 0).mat * (T_op ω j' t 0).mat)).trace.re)) =
          fun ω => (w ω) ^ 2 := funext fun ω => by
        dsimp only [MeasReplayStepSpec.stepAvg, specs, spec0, MeasReplayStepSpec.stopMeasure]
        have hpt : (fun t => (((specs ω j').stateAt t sv).m * ((T_op ω j' t 0).mat * (T_op ω j' t 0).mat)).trace.re) =
            fun _ => (w ω) ^ 2 := funext fun t => hT_sq_eq ω j' t sv
        change ∫ t, (((specs ω j').stateAt t sv).m * ((T_op ω j' t 0).mat * (T_op ω j' t 0).mat)).trace.re ∂pub = _
        rw [hpt, integral_const, probReal_univ, one_smul]
      change Integrable (fun ω => (specs ω j').stepAvg (fun t =>
        (((specs ω j').stateAt t sv).m * ((T_op ω j' t 0).mat * (T_op ω j' t 0).mat)).trace.re)) pub
      rw [heq]
      exact Integrable.of_bound (hw_meas.pow_const 2).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; have := hw_bd ω; nlinarith))
    (fun _ _ _ _ _ _ _ => rfl)
    (fun ω j' _ i sv => by
      fin_cases i; dsimp only
      change (specs ω j').stepAvg (fun t => (((specs ω j').stateAt t sv).m * (T_op ω j' t 0).mat).trace.re) = _
      have heq : (fun t => (((specs ω j').stateAt t sv).m * (T_op ω j' t 0).mat).trace.re) =
          fun t => w ω * (if t ≤ (1 / 2 : ℝ) then (1 : ℝ) else 0) := funext fun t => hT_mean_eq ω j' t sv
      rw [heq]; dsimp only [MeasReplayStepSpec.stepAvg, specs, spec0, MeasReplayStepSpec.stopMeasure]
      rw [integral_const_mul, integral_indicator_le_half]
      dsimp only [f, w]; simp only [Nat.succ_ne_zero, ↓reduceIte]; split_ifs <;> ring)
    (fun j' _ => by
      have heq : (fun ω => (specs ω j').stepAvg (fun t =>
            ∑ i : Fin 1, ∑ sv : SignVec 1, (uniformSigns 1 sv : ℝ) *
              (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re)) =
          fun ω => (w ω) ^ 2 := funext fun ω => by
        have hpt : (fun t => ∑ i : Fin 1, ∑ sv : SignVec 1, (uniformSigns 1 sv : ℝ) *
              (((specs ω j').stateAt t sv).m * ((T_op ω j' t i).mat * (T_op ω j' t i).mat)).trace.re) =
            fun _ => (w ω) ^ 2 := funext fun t => by
          rw [Fin.sum_univ_one]
          simp_rw [hT_sq_eq ω j' t _]
          rw [← Finset.sum_mul]
          have hnorm : ∑ sv : SignVec 1, (uniformSigns 1 sv : ℝ) = 1 := by exact_mod_cast (uniformSigns 1).normalized
          rw [hnorm, one_mul]
        rw [hpt]; dsimp only [MeasReplayStepSpec.stepAvg, specs, spec0, MeasReplayStepSpec.stopMeasure]
        rw [integral_const, probReal_univ, one_smul]
      rw [heq]
      have hle : ∫ ω, (w ω) ^ 2 ∂pub ≤ ∫ _ω, (1 : ℝ) ∂pub :=
        integral_mono
          (Integrable.of_bound (hw_meas.pow_const 2).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; have := hw_bd ω; nlinarith))
          (integrable_const 1)
          (fun ω => by have := hw_bd ω; nlinarith)
      rw [integral_const, probReal_univ, one_smul] at hle
      simpa only [E, one_mul] using hle)
    (fun j' _ => by
      right
      have h0_t : ∀ ω : ℝ, (fun t => WUP.InfoGain.holevoInfo (uniformSigns 1) ((specs ω j').stateAt t)) = fun _ => 0 :=
        fun _ => funext fun _ => holevoInfo_const_state (uniformSigns 1) ket0State
      have h0_ω : (fun ω => (specs ω j').stepAvg (fun t => WUP.InfoGain.holevoInfo (uniformSigns 1) ((specs ω j').stateAt t))) =
          fun _ => 0 := funext fun ω => by
        rw [h0_t ω]; dsimp only [MeasReplayStepSpec.stepAvg, specs, spec0, MeasReplayStepSpec.stopMeasure]
        exact integral_zero _ _
      refine ⟨fun _ => trivial,
        fun ω => by
          rw [h0_t ω]
          dsimp only [specs, spec0, MeasReplayStepSpec.stopMeasure]
          exact integrable_const (0 : ℝ),
        by rw [h0_ω]; exact integrable_const (0 : ℝ),
        by rw [h0_ω, integral_zero]; simp⟩)
  exact hfb

end PublicConcreteChecks

end WUP.FeedbackInfo
