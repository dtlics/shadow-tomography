import WUP.FermionicPool.LowerStopping

/-!
# Fermionic Excitation-Pool Batch Lower Bounds (`WUP.FermionicPool.LowerBatches`)

Section 4 of Appendix K.5 (`app_pool_lower.tex`) and Table 3 (`sec_applications.tex` L149–197)
of *What Uncertainty Protects*:
- **Section 4 (`prop_pool_batches`, Proposition K.2):**
  - Sector protocol restriction (`restrictProtocolToSector`), budget truncation (`truncateProtocol`),
    and single-block collapse (`collapseToSingleStep`).
  - Task specifications for full-list magnitude estimation (`IsPoolListMagProtocol`, implied by signed
    list estimation `IsPoolSignedListProtocol`) and promised-gap gate selection (`HasPoolGap`,
    `IsPoolGapSelectProtocol`), without imposing any budget or success requirement on `S = ∅` for
    selection.
  - Unified transfer interface `PoolEnsembleTransfer` covering BOTH random-phase real eigenbases
    (Prop. K.2) and polynomial-size real-circuit colored-matching states (App. K.6).
  - All 4 lower-bound engines:
    1. Unrestricted batch lower bound `Ω(L^2 log(n/δ))` via `sym_hs_moment` (`eq:sym-hs`).
    2. Deletion lower bound `Ω(n^2 L^2 log(s/δ))` (`B = 1`) and `Ω(s^2 L^2 log(s/δ) / B)` (`B ≥ 2`)
       via `adaptive_kl_chain_rule_avg` + `edge_kl_bound` + `binary_dpi_kl` + `binaryKL_ge_gap`.
    3. Maximizer-change lower bound `Ω(n^2 L^2 log(1/δ))` (`B = 1`) and `Ω(s^2 L^2 log(1/δ) / B)`
       via `edge_kl_bound` (`t = 2 u`).
    4. Hellinger stopping-time lower bound `Ω(L^4 log(n/L) / B)` (`B ≥ 2, L ≤ n`) via
       `hellinger_stopping_nonlinear` (`eq:nonlinear`).
  - Master **`prop_pool_batches` (Proposition K.2)**: ALL 4 Table 3 lower bounds, unrestricted
    `Ω(L^2 log(n/δ))`, and general batch converse `N = Ω(L^2 log(n/δ) + N_2 / B)` (`eq:block-converse`).
- **Section 5 (`pool_short_prep_circuits`, Appendix K.6):**
  - Power-of-two color count `q ∈ (√(L/48)/2, √(L/48)]`, `u = 1/(2 q^2) ∈ [24/L, 96/L)`, `d = min n q`.
  - Active colored matching graph on `HalfFilled n` with `O(m_* d)`-wise independent polynomial records
    over `GaloisField 2 n`, yielding real pure states `matchedPhaseKet` with **uniform** half-filled
    occupation probabilities `‖ψ_x‖^2 = 1 / D`.
  - Exact entrywise moment agreement `V_t = symWeight t ρ` on pairwise distance-`> 2` rows and
    trace-norm bound `‖V_t - W_t(ρ)‖_1 = O(t^2 (1 + d^2) / D)`.
  - Explicit polynomial-size real-rotation Dicke-state preparation circuit (`√(1 - a/b), √(a/b)`
    rotations + reversible particle counter) and reversible real phase kickback.
  - Master **`pool_short_prep_circuits`**: all Table 3 and `eq:block-converse` lower bounds persist
    on this explicit family of polynomial-size real-circuit uniform-probability pure states.
-/

noncomputable section

namespace WUP.FermionicPool

open BigOperators Finset WUP.Foundations WUP.LowerBounds
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder Matrix HermitianMat

/-! ## Section 4.1: Protocol Lifting, Budget Truncation, and Single-Block Collapse -/

section ProtocolReductions

/-- `k`-fold tensor product of the sector isometry `sectorEmbed n : QubitVec n × HalfFilled n → ℂ`. -/
def sectorEmbedPow (n k : ℕ) : Matrix (Fin k → QubitVec n) (Fin k → HalfFilled n) ℂ :=
  fun x y => ∏ b : Fin k, sectorEmbed n (x b) (y b)

lemma sectorEmbedPow_isometry (n k : ℕ) :
    (sectorEmbedPow n k)ᴴ * sectorEmbedPow n k = 1 := by
  ext y₁ y₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ x : Fin k → QubitVec n,
      (sectorEmbedPow n k)ᴴ y₁ x * sectorEmbedPow n k x y₂ =
        ∏ b : Fin k, (sectorEmbed n)ᴴ (y₁ b) (x b) * sectorEmbed n (x b) (y₂ b) := by
    intro x
    simp only [Matrix.conjTranspose_apply, sectorEmbedPow, star_prod, ← Finset.prod_mul_distrib]
  have hsum_eq : ∑ x : Fin k → QubitVec n,
      (sectorEmbedPow n k)ᴴ y₁ x * sectorEmbedPow n k x y₂ =
      ∏ b : Fin k, ∑ u : QubitVec n, (sectorEmbed n)ᴴ (y₁ b) u * sectorEmbed n u (y₂ b) := by
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun x _ => hterm x
  rw [hsum_eq]
  have hfac : ∀ b : Fin k,
      ∑ u : QubitVec n, (sectorEmbed n)ᴴ (y₁ b) u * sectorEmbed n u (y₂ b) =
        if y₁ b = y₂ b then 1 else 0 := by
    intro b
    have h := congrFun (congrFun (sectorEmbed_isometry n) (y₁ b)) (y₂ b)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [hfac]
  by_cases h : y₁ = y₂
  · subst h; simp
  · rw [ite_eq_right h]
    have hne : ∃ b : Fin k, y₁ b ≠ y₂ b := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hne with ⟨b₀, hb₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ b₀) (ite_eq_right hb₀)

/-- Restrict a `k`-copy POVM on `QubitVec n` to the half-filled sector via `(sectorEmbed n)^{⊗ k}`. -/
def restrictBatchPOVM {n k mOut : ℕ} (Λ : POVM (Fin mOut) (Fin k → QubitVec n)) :
    POVM (Fin mOut) (Fin k → HalfFilled n) where
  mats y := (Λ.mats y).conj (sectorEmbedPow n k)ᴴ
  nonneg y := HermitianMat.conj_nonneg (sectorEmbedPow n k)ᴴ (Λ.nonneg y)
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    have hterm : ∀ y : Fin mOut, ((Λ.mats y).conj (sectorEmbedPow n k)ᴴ).mat =
        (sectorEmbedPow n k)ᴴ * (Λ.mats y).mat * sectorEmbedPow n k := fun y => by
      rw [HermitianMat.conj_apply_mat, Matrix.conjTranspose_conjTranspose]
    simp_rw [hterm]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    have hsum : ∑ y : Fin mOut, (Λ.mats y).mat = 1 := by
      have h := congrArg HermitianMat.mat Λ.normalized
      simpa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] using h
    rw [hsum, Matrix.mul_one, sectorEmbedPow_isometry]

lemma restrictBatchPOVM_measure_iid {n k mOut : ℕ}
    (Λ : POVM (Fin mOut) (Fin k → QubitVec n)) (σ : MState (HalfFilled n)) :
    (restrictBatchPOVM Λ).measure (σ ⊗ᴹ^ k) = Λ.measure ((embedHalfFilledState σ) ⊗ᴹ^ k) := by
  ext y
  change ((((Λ.mats y).conj (sectorEmbedPow n k)ᴴ).mat * (σ ⊗ᴹ^ k).m).trace).re =
    (((Λ.mats y).mat * ((embedHalfFilledState σ) ⊗ᴹ^ k).m).trace).re
  congr 1
  rw [HermitianMat.conj_apply_mat, Matrix.conjTranspose_conjTranspose]
  have hst : sectorEmbedPow n k * (σ ⊗ᴹ^ k).m * (sectorEmbedPow n k)ᴴ =
      ((embedHalfFilledState σ) ⊗ᴹ^ k).m := by
    ext x₁ x₂
    change ∑ z : Fin k → HalfFilled n,
        (∑ w : Fin k → HalfFilled n,
          (∏ b, sectorEmbed n (x₁ b) (w b)) * (∏ b, σ.m (w b) (z b))) *
        star (∏ b, sectorEmbed n (x₂ b) (z b)) =
      ∏ b : Fin k, (sectorEmbed n * σ.m * (sectorEmbed n)ᴴ) (x₁ b) (x₂ b)
    have hlhs : ∀ z : Fin k → HalfFilled n,
        (∑ w : Fin k → HalfFilled n,
          (∏ b, sectorEmbed n (x₁ b) (w b)) * (∏ b, σ.m (w b) (z b))) *
        star (∏ b, sectorEmbed n (x₂ b) (z b)) =
        ∏ b : Fin k, (∑ w : HalfFilled n, sectorEmbed n (x₁ b) w * σ.m w (z b)) *
          star (sectorEmbed n (x₂ b) (z b)) := by
      intro z
      have h1 : (∑ w : Fin k → HalfFilled n,
          (∏ b, sectorEmbed n (x₁ b) (w b)) * (∏ b, σ.m (w b) (z b))) =
          ∏ b : Fin k, ∑ w : HalfFilled n, sectorEmbed n (x₁ b) w * σ.m w (z b) := by
        rw [Fintype.prod_sum]
        exact Finset.sum_congr rfl fun w _ => (Finset.prod_mul_distrib).symm
      rw [h1, star_prod, ← Finset.prod_mul_distrib]
    have hsum2 : ∑ z : Fin k → HalfFilled n,
        (∑ w : Fin k → HalfFilled n,
          (∏ b, sectorEmbed n (x₁ b) (w b)) * (∏ b, σ.m (w b) (z b))) *
        star (∏ b, sectorEmbed n (x₂ b) (z b)) =
        ∏ b : Fin k, ∑ z : HalfFilled n,
          (∑ w : HalfFilled n, sectorEmbed n (x₁ b) w * σ.m w z) *
            star (sectorEmbed n (x₂ b) z) := by
      rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun z _ => hlhs z
    rw [hsum2]
    refine Finset.prod_congr rfl fun b _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  calc (((sectorEmbedPow n k)ᴴ * (Λ.mats y).mat * sectorEmbedPow n k) * (σ ⊗ᴹ^ k).m).trace
      = ((sectorEmbedPow n k)ᴴ * ((Λ.mats y).mat * (sectorEmbedPow n k * (σ ⊗ᴹ^ k).m))).trace := by
        simp only [Matrix.mul_assoc]
    _ = (((Λ.mats y).mat * (sectorEmbedPow n k * (σ ⊗ᴹ^ k).m)) * (sectorEmbedPow n k)ᴴ).trace :=
        Matrix.trace_mul_comm _ _
    _ = ((Λ.mats y).mat * (sectorEmbedPow n k * (σ ⊗ᴹ^ k).m * (sectorEmbedPow n k)ᴴ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((Λ.mats y).mat * ((embedHalfFilledState σ) ⊗ᴹ^ k).m).trace := by rw [hst]

lemma embedHalfFilledState_pure {n : ℕ} (ψ : Ket (HalfFilled n)) :
    embedHalfFilledState (MState.pure ψ) = MState.pure (embedHalfFilledKet ψ) := by
  apply MState.ext
  ext x y
  change (sectorEmbed n * (MState.pure ψ).m * (sectorEmbed n)ᴴ) x y =
    (embedHalfFilledKet ψ).vec x * star ((embedHalfFilledKet ψ).vec y)
  rw [Matrix.mul_apply]
  have h1 : ∀ z : HalfFilled n, (sectorEmbed n * (MState.pure ψ).m) x z =
      (embedHalfFilledKet ψ).vec x * star (ψ.vec z) := fun z => by
    rw [Matrix.mul_apply]
    simp only [sectorEmbed, Matrix.of_apply]
    by_cases hx : occCount x = n / 2
    · refine (Finset.sum_eq_single (⟨x, hx⟩ : HalfFilled n) (fun w _ hw => ?_)
        (fun h => absurd (Finset.mem_univ _) h)).trans ?_
      · have hne : x ≠ w.val := fun hc => hw (Subtype.ext hc.symm)
        simp [hne]
      · have hm : (MState.pure ψ).m ⟨x, hx⟩ z = ψ.vec ⟨x, hx⟩ * star (ψ.vec z) := rfl
        rw [hm]; simp [embedHalfFilledKet, hx]
    · rw [Finset.sum_eq_zero]
      · simp [embedHalfFilledKet, hx]
      · intro w _
        have hne : x ≠ w.val := fun hc => hx (hc ▸ w.property)
        simp [hne]
  simp_rw [h1]
  simp only [Matrix.conjTranspose_apply, sectorEmbed, Matrix.of_apply]
  by_cases hy : occCount y = n / 2
  · refine (Finset.sum_eq_single (⟨y, hy⟩ : HalfFilled n) (fun z _ hz => ?_)
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    · have hne : y ≠ z.val := fun hc => hz (Subtype.ext hc.symm)
      simp [hne]
    · simp [embedHalfFilledKet, hy]
  · rw [Finset.sum_eq_zero]
    · simp [embedHalfFilledKet, hy]
    · intro z _
      have hne : y ≠ z.val := fun hc => hy (hc ▸ z.property)
      simp [hne]

/-- Lift an event predicate `E : Out → Prop` to `Option Out`, returning `False` on `none`. -/
def liftOptionPred {Out : Type} (E : Out → Prop) : Option Out → Prop
  | some o => E o
  | none => False

instance instDecidableLiftOptionPred {Out : Type} (E : Out → Prop) [DecidablePred E] :
    (x : Option Out) → Decidable (liftOptionPred E x)
  | some o => inferInstanceAs (Decidable (E o))
  | none => isFalse id

/-- Restrict an `n`-qubit adaptive batch protocol to the half-filled sector `HalfFilled n`. -/
def restrictProtocolToSector {n B : ℕ} {Out : Type} :
    AdaptiveBatchProtocol (QubitVec n) Out B → AdaptiveBatchProtocol (HalfFilled n) Out B
  | .halt out => .halt out
  | .step k hk mOut hmOut Λ next =>
      .step k hk mOut hmOut (restrictBatchPOVM Λ) (fun y => restrictProtocolToSector (next y))

/-- Exact bijection between transcripts of a protocol and its half-filled sector restriction. -/
def restrictTranscriptEquiv {n B : ℕ} {Out : Type} :
    (P : AdaptiveBatchProtocol (QubitVec n) Out B) →
    AdaptiveBatchProtocol.Transcript (restrictProtocolToSector P) ≃
      AdaptiveBatchProtocol.Transcript P
  | .halt _ => Equiv.refl PUnit
  | .step _ _ _ _ _ next =>
      Equiv.sigmaCongrRight (fun y => restrictTranscriptEquiv (next y))

lemma restrictTranscriptEquiv_out {n B : ℕ} {Out : Type} :
    ∀ (P : AdaptiveBatchProtocol (QubitVec n) Out B)
      (τ : AdaptiveBatchProtocol.Transcript (restrictProtocolToSector P)),
      AdaptiveBatchProtocol.transcriptOut (restrictTranscriptEquiv P τ) =
        AdaptiveBatchProtocol.transcriptOut τ
  | .halt _, _ => rfl
  | .step _ _ _ _ _ next, ⟨y, τ'⟩ => restrictTranscriptEquiv_out (next y) τ'

lemma restrictTranscriptEquiv_copies {n B : ℕ} {Out : Type} :
    ∀ (P : AdaptiveBatchProtocol (QubitVec n) Out B)
      (τ : AdaptiveBatchProtocol.Transcript (restrictProtocolToSector P)),
      AdaptiveBatchProtocol.transcriptCopies (restrictTranscriptEquiv P τ) =
        AdaptiveBatchProtocol.transcriptCopies τ
  | .halt _, _ => rfl
  | .step k _ _ _ _ next, ⟨y, τ'⟩ => by
      change k + AdaptiveBatchProtocol.transcriptCopies (restrictTranscriptEquiv (next y) τ') =
        k + AdaptiveBatchProtocol.transcriptCopies τ'
      rw [restrictTranscriptEquiv_copies (next y) τ']

lemma restrictProtocolToSector_transcriptLaw {n B : ℕ} {Out : Type} :
    ∀ (P : AdaptiveBatchProtocol (QubitVec n) Out B) (σ : MState (HalfFilled n))
      (τ : AdaptiveBatchProtocol.Transcript (restrictProtocolToSector P)),
      (AdaptiveBatchProtocol.transcriptLaw P
        (AdaptiveBatchProtocol.iidSupply (embedHalfFilledState σ))
        (restrictTranscriptEquiv P τ) : ℝ) =
      (AdaptiveBatchProtocol.transcriptLaw (restrictProtocolToSector P)
        (AdaptiveBatchProtocol.iidSupply σ) τ : ℝ)
  | .halt _, _, PUnit.unit => rfl
  | .step k hk mOut hmOut Λ next, σ, ⟨y, τ'⟩ => by
      change (Λ.measure ((embedHalfFilledState σ) ⊗ᴹ^ k) y : ℝ) *
          (AdaptiveBatchProtocol.transcriptLaw (next y)
            (AdaptiveBatchProtocol.iidSupply (embedHalfFilledState σ))
            (restrictTranscriptEquiv (next y) τ') : ℝ) =
        ((restrictBatchPOVM Λ).measure (σ ⊗ᴹ^ k) y : ℝ) *
          (AdaptiveBatchProtocol.transcriptLaw (restrictProtocolToSector (next y))
            (AdaptiveBatchProtocol.iidSupply σ) τ' : ℝ)
      rw [restrictBatchPOVM_measure_iid, restrictProtocolToSector_transcriptLaw (next y) σ τ']

lemma restrictProtocolToSector_expectedCopies {n B : ℕ} {Out : Type}
    (P : AdaptiveBatchProtocol (QubitVec n) Out B) (σ : MState (HalfFilled n)) :
    AdaptiveBatchProtocol.expectedCopies (restrictProtocolToSector P) σ =
      AdaptiveBatchProtocol.expectedCopies P (embedHalfFilledState σ) := by
  unfold AdaptiveBatchProtocol.expectedCopies AdaptiveBatchProtocol.expectedCopiesSupply probExpect
  rw [← Equiv.sum_comp (restrictTranscriptEquiv P)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  dsimp only
  rw [restrictProtocolToSector_transcriptLaw, restrictTranscriptEquiv_copies]

lemma restrictProtocolToSector_event {n B : ℕ} {Out : Type}
    (P : AdaptiveBatchProtocol (QubitVec n) Out B) (σ : MState (HalfFilled n))
    (E : Out → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (restrictProtocolToSector P)
        (AdaptiveBatchProtocol.iidSupply σ))
        (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw P
        (AdaptiveBatchProtocol.iidSupply (embedHalfFilledState σ)))
        (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) := by
  unfold probEvent
  simp only [Finset.sum_filter]
  rw [← Equiv.sum_comp (restrictTranscriptEquiv P)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [restrictProtocolToSector_transcriptLaw, restrictTranscriptEquiv_out]

/-- Truncate an adaptive batch protocol at total copy cap `m₀` (with remaining budget `rem ≤ m₀`),
    narrowing the batch-size bound to `min B m₀` and returning `none` upon aborting before any
    step that would exceed `rem` (`app_pool_lower.tex` L77–80). -/
def truncateProtocol {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (m₀ : ℕ) : (rem : ℕ) → rem ≤ m₀ →
    AdaptiveBatchProtocol d Out B → AdaptiveBatchProtocol d (Option Out) (min B m₀)
  | _, _, .halt out => .halt (some out)
  | rem, hrem, .step k hk mOut hmOut Λ next =>
      if hkr : k ≤ rem then
        .step k (le_min hk (hkr.trans hrem)) mOut hmOut Λ
          (fun y => truncateProtocol m₀ (rem - k) (by omega) (next y))
      else
        .halt none

private lemma truncateProtocol_step_pos {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (m₀ rem : ℕ) (hrem : rem ≤ m₀) {k : ℕ} (hk : k ≤ B) (mOut : ℕ) (hmOut : 0 < mOut)
    (Λ : POVM (Fin mOut) (Fin k → d)) (next : Fin mOut → AdaptiveBatchProtocol d Out B)
    (hkr : k ≤ rem) :
    truncateProtocol m₀ rem hrem (.step k hk mOut hmOut Λ next) =
      .step k (le_min hk (hkr.trans hrem)) mOut hmOut Λ
        (fun y => truncateProtocol m₀ (rem - k) (by omega) (next y)) := by
  dsimp only [truncateProtocol]; rw [dite_eq_left hkr]

private lemma truncateProtocol_step_neg {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (m₀ rem : ℕ) (hrem : rem ≤ m₀) {k : ℕ} (hk : k ≤ B) (mOut : ℕ) (hmOut : 0 < mOut)
    (Λ : POVM (Fin mOut) (Fin k → d)) (next : Fin mOut → AdaptiveBatchProtocol d Out B)
    (hkr : ¬ k ≤ rem) :
    truncateProtocol m₀ rem hrem (.step k hk mOut hmOut Λ next) = .halt none := by
  dsimp only [truncateProtocol]; rw [dite_eq_right hkr]

private lemma batch_transcriptCopies_heq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B} (hP : P₁ = P₂)
    {τ₁ : P₁.Transcript} {τ₂ : P₂.Transcript} (hτ : HEq τ₁ τ₂) :
    AdaptiveBatchProtocol.transcriptCopies τ₁ = AdaptiveBatchProtocol.transcriptCopies τ₂ := by
  subst hP; cases eq_of_heq hτ; rfl

private lemma batch_transcriptOut_heq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B} (hP : P₁ = P₂)
    {τ₁ : P₁.Transcript} {τ₂ : P₂.Transcript} (hτ : HEq τ₁ τ₂) :
    AdaptiveBatchProtocol.transcriptOut τ₁ = AdaptiveBatchProtocol.transcriptOut τ₂ := by
  subst hP; cases eq_of_heq hτ; rfl

private lemma batch_heq_of_eq_arg {α : Type*} {β : α → Type*} (f : ∀ a, β a) {a₁ a₂ : α} (h : a₁ = a₂) :
    HEq (f a₁) (f a₂) := by
  subst h; exact HEq.rfl

private lemma batch_probMap_cast_eq {α d Out : Type} [Fintype α] [Fintype d] [DecidableEq d] {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B} (hP : P₁ = P₂)
    (f : α → P₁.Transcript) (g : α → P₂.Transcript)
    (hfg : ∀ a, HEq (f a) (g a))
    (p : ProbDistribution α) (q : ProbDistribution P₁.Transcript) (q' : ProbDistribution P₂.Transcript)
    (hq : HEq q q') (h : probMap g p = q') :
    probMap f p = q := by
  subst hP
  have hfg' : f = g := funext fun a => eq_of_heq (hfg a)
  have hq' : q = q' := eq_of_heq hq
  rw [hfg', hq']; exact h

private lemma batch_probDistribution_punit_eq_one (p : ProbDistribution PUnit) (x : PUnit) :
    (p x : ℝ) = 1 := by
  have h := p.normalized
  rw [Fintype.sum_unique] at h
  rwa [Subsingleton.elim x default]

lemma truncateProtocol_copies_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (m₀ : ℕ) : ∀ (rem : ℕ) (hrem : rem ≤ m₀) (P : AdaptiveBatchProtocol d Out B)
      (τ : AdaptiveBatchProtocol.Transcript (truncateProtocol m₀ rem hrem P)),
      AdaptiveBatchProtocol.transcriptCopies τ ≤ rem
  | _, _, .halt _, _ => Nat.zero_le _
  | rem, hrem, .step k hk mOut hmOut Λ next, τ => by
      by_cases hkr : k ≤ rem
      · have hP := truncateProtocol_step_pos m₀ rem hrem hk mOut hmOut Λ next hkr
        let σ : AdaptiveBatchProtocol.Transcript
            (.step k (le_min hk (hkr.trans hrem)) mOut hmOut Λ
              (fun y => truncateProtocol m₀ (rem - k) (by omega) (next y))) :=
          cast (congrArg AdaptiveBatchProtocol.Transcript hP) τ
        have hcp : AdaptiveBatchProtocol.transcriptCopies τ = AdaptiveBatchProtocol.transcriptCopies σ :=
          batch_transcriptCopies_heq hP (cast_heq (congrArg AdaptiveBatchProtocol.Transcript hP) τ).symm
        rcases σ with ⟨y, τ'⟩
        have hih := truncateProtocol_copies_le m₀ (rem - k) (by omega) (next y) τ'
        have hstep : AdaptiveBatchProtocol.transcriptCopies
            (P := .step k (le_min hk (hkr.trans hrem)) mOut hmOut Λ
              (fun y => truncateProtocol m₀ (rem - k) (by omega) (next y))) ⟨y, τ'⟩ =
            k + AdaptiveBatchProtocol.transcriptCopies τ' := rfl
        omega
      · have hP := truncateProtocol_step_neg m₀ rem hrem hk mOut hmOut Λ next hkr
        let σ : AdaptiveBatchProtocol.Transcript
            (AdaptiveBatchProtocol.halt (d := d) (B := min B m₀) (none : Option Out)) :=
          cast (congrArg AdaptiveBatchProtocol.Transcript hP) τ
        have hcp : AdaptiveBatchProtocol.transcriptCopies τ = AdaptiveBatchProtocol.transcriptCopies σ :=
          batch_transcriptCopies_heq hP (cast_heq (congrArg AdaptiveBatchProtocol.Transcript hP) τ).symm
        have h0 : AdaptiveBatchProtocol.transcriptCopies σ = 0 := rfl
        omega

/-- Natural projection of a transcript of `P` to a transcript of `truncateProtocol m₀ rem hrem P`. -/
def truncProject {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (m₀ : ℕ) : (rem : ℕ) → (hrem : rem ≤ m₀) → {P : AdaptiveBatchProtocol d Out B} →
    AdaptiveBatchProtocol.Transcript P →
    AdaptiveBatchProtocol.Transcript (truncateProtocol m₀ rem hrem P)
  | _, _, .halt _, PUnit.unit => PUnit.unit
  | rem, hrem, .step k hk mOut hmOut Λ next, ⟨y, τ'⟩ =>
      if hkr : k ≤ rem then
        cast (congrArg AdaptiveBatchProtocol.Transcript
          (truncateProtocol_step_pos m₀ rem hrem hk mOut hmOut Λ next hkr).symm)
          (⟨y, truncProject m₀ (rem - k) (by omega) τ'⟩ :
            AdaptiveBatchProtocol.Transcript (.step k (le_min hk (hkr.trans hrem)) mOut hmOut Λ
              (fun y => truncateProtocol m₀ (rem - k) (by omega) (next y))))
      else
        cast (congrArg AdaptiveBatchProtocol.Transcript
          (truncateProtocol_step_neg m₀ rem hrem hk mOut hmOut Λ next hkr).symm)
          (PUnit.unit : AdaptiveBatchProtocol.Transcript
            (AdaptiveBatchProtocol.halt (d := d) (B := min B m₀) (none : Option Out)))

private lemma truncProject_step_pos_heq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (m₀ rem : ℕ) (hrem : rem ≤ m₀) {k : ℕ} (hk : k ≤ B) (mOut : ℕ) (hmOut : 0 < mOut)
    (Λ : POVM (Fin mOut) (Fin k → d)) (next : Fin mOut → AdaptiveBatchProtocol d Out B)
    (y : Fin mOut) (τ' : (next y).Transcript) (hkr : k ≤ rem) :
    HEq (truncProject m₀ rem hrem (P := .step k hk mOut hmOut Λ next) ⟨y, τ'⟩)
      (⟨y, truncProject m₀ (rem - k) (by omega) τ'⟩ :
        AdaptiveBatchProtocol.Transcript (.step k (le_min hk (hkr.trans hrem)) mOut hmOut Λ
          (fun y => truncateProtocol m₀ (rem - k) (by omega) (next y)))) := by
  dsimp only [truncProject]
  rw [dite_eq_left hkr]
  exact cast_heq _ _

private lemma truncProject_step_neg_heq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (m₀ rem : ℕ) (hrem : rem ≤ m₀) {k : ℕ} (hk : k ≤ B) (mOut : ℕ) (hmOut : 0 < mOut)
    (Λ : POVM (Fin mOut) (Fin k → d)) (next : Fin mOut → AdaptiveBatchProtocol d Out B)
    (y : Fin mOut) (τ' : (next y).Transcript) (hkr : ¬ k ≤ rem) :
    HEq (truncProject m₀ rem hrem (P := .step k hk mOut hmOut Λ next) ⟨y, τ'⟩)
      (PUnit.unit : AdaptiveBatchProtocol.Transcript
        (AdaptiveBatchProtocol.halt (d := d) (B := min B m₀) (none : Option Out))) := by
  dsimp only [truncProject]
  rw [dite_eq_right hkr]
  exact cast_heq _ _

lemma truncProject_out_of_copies_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (m₀ : ℕ) : ∀ (rem : ℕ) (hrem : rem ≤ m₀) (P : AdaptiveBatchProtocol d Out B)
      (τ : AdaptiveBatchProtocol.Transcript P),
      AdaptiveBatchProtocol.transcriptCopies τ ≤ rem →
      AdaptiveBatchProtocol.transcriptOut (truncProject m₀ rem hrem τ) =
        some (AdaptiveBatchProtocol.transcriptOut τ)
  | _, _, .halt _, PUnit.unit, _ => rfl
  | rem, hrem, .step k hk mOut hmOut Λ next, ⟨y, τ'⟩, hle => by
      have hkr : k ≤ rem := by
        simp only [AdaptiveBatchProtocol.transcriptCopies] at hle; omega
      have hle' : AdaptiveBatchProtocol.transcriptCopies τ' ≤ rem - k := by
        simp only [AdaptiveBatchProtocol.transcriptCopies] at hle; omega
      rw [batch_transcriptOut_heq
        (truncateProtocol_step_pos m₀ rem hrem hk mOut hmOut Λ next hkr)
        (truncProject_step_pos_heq m₀ rem hrem hk mOut hmOut Λ next y τ' hkr)]
      exact truncProject_out_of_copies_le m₀ (rem - k) (by omega) (next y) τ' hle'

lemma truncProject_out_eq_some_imp {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (m₀ : ℕ) : ∀ (rem : ℕ) (hrem : rem ≤ m₀) (P : AdaptiveBatchProtocol d Out B)
      (τ : AdaptiveBatchProtocol.Transcript P) (out : Out),
      AdaptiveBatchProtocol.transcriptOut (truncProject m₀ rem hrem τ) = some out →
      AdaptiveBatchProtocol.transcriptOut τ = out
  | _, _, .halt o, PUnit.unit, out, h => Option.some.inj h
  | rem, hrem, .step k hk mOut hmOut Λ next, ⟨y, τ'⟩, out, h => by
      by_cases hkr : k ≤ rem
      · rw [batch_transcriptOut_heq
          (truncateProtocol_step_pos m₀ rem hrem hk mOut hmOut Λ next hkr)
          (truncProject_step_pos_heq m₀ rem hrem hk mOut hmOut Λ next y τ' hkr)] at h
        exact truncProject_out_eq_some_imp m₀ (rem - k) (by omega) (next y) τ' out h
      · rw [batch_transcriptOut_heq
          (truncateProtocol_step_neg m₀ rem hrem hk mOut hmOut Λ next hkr)
          (truncProject_step_neg_heq m₀ rem hrem hk mOut hmOut Λ next y τ' hkr)] at h
        simp [AdaptiveBatchProtocol.transcriptOut] at h

lemma truncProject_out_none_imp_lt {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (m₀ : ℕ) : ∀ (rem : ℕ) (hrem : rem ≤ m₀) (P : AdaptiveBatchProtocol d Out B)
      (τ : AdaptiveBatchProtocol.Transcript P),
      AdaptiveBatchProtocol.transcriptOut (truncProject m₀ rem hrem τ) = none →
      rem < AdaptiveBatchProtocol.transcriptCopies τ
  | _, _, .halt _, PUnit.unit, h => by cases h
  | rem, hrem, .step k hk mOut hmOut Λ next, ⟨y, τ'⟩, h => by
      by_cases hkr : k ≤ rem
      · rw [batch_transcriptOut_heq
          (truncateProtocol_step_pos m₀ rem hrem hk mOut hmOut Λ next hkr)
          (truncProject_step_pos_heq m₀ rem hrem hk mOut hmOut Λ next y τ' hkr)] at h
        have hih := truncProject_out_none_imp_lt m₀ (rem - k) (by omega) (next y) τ' h
        simp only [AdaptiveBatchProtocol.transcriptCopies]; omega
      · simp only [AdaptiveBatchProtocol.transcriptCopies]; omega

/-- Restrict a batch supply from batch size `B` to `min B m₀`. -/
def narrowSupply {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} (m₀ : ℕ)
    (supply : AdaptiveBatchProtocol.BatchSupply d B) :
    AdaptiveBatchProtocol.BatchSupply d (min B m₀) :=
  fun k hk => supply k (le_trans hk (min_le_left B m₀))

lemma probMap_truncProject {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (m₀ : ℕ) (supply : AdaptiveBatchProtocol.BatchSupply d B) :
    ∀ (rem : ℕ) (hrem : rem ≤ m₀) (P : AdaptiveBatchProtocol d Out B),
      probMap (truncProject m₀ rem hrem (P := P)) (AdaptiveBatchProtocol.transcriptLaw P supply) =
        AdaptiveBatchProtocol.transcriptLaw (truncateProtocol m₀ rem hrem P) (narrowSupply m₀ supply)
  | _, _, .halt out => by
      refine batch_probMap_cast_eq
        (P₂ := AdaptiveBatchProtocol.halt (d := d) (B := min B m₀) (some out))
        rfl _ (fun _ => PUnit.unit)
        (fun (a : PUnit) => by rcases a with ⟨⟩; exact HEq.rfl) _ _
        (AdaptiveBatchProtocol.transcriptLaw (.halt (some out)) (narrowSupply m₀ supply)) HEq.rfl ?_
      ext τ; rcases τ with ⟨⟩
      refine (probMap_apply _ _ _).trans ?_
      have hfilt : (Finset.univ : Finset PUnit).filter (fun _ => PUnit.unit = PUnit.unit) = Finset.univ := by
        ext; simp
      change ∑ x ∈ Finset.univ.filter (fun _ : PUnit => PUnit.unit = PUnit.unit),
        (AdaptiveBatchProtocol.transcriptLaw (.halt out) supply x : ℝ) = _
      rw [hfilt, Fintype.sum_unique]
      have h1 := batch_probDistribution_punit_eq_one (AdaptiveBatchProtocol.transcriptLaw (.halt out) supply) default
      have h2 := batch_probDistribution_punit_eq_one
        (AdaptiveBatchProtocol.transcriptLaw (.halt (some out)) (narrowSupply m₀ supply)) PUnit.unit
      exact h1.trans h2.symm
  | rem, hrem, .step k hk mOut hmOut Λ next => by
      by_cases hkr : k ≤ rem
      · have hP := truncateProtocol_step_pos m₀ rem hrem hk mOut hmOut Λ next hkr
        let P_next : AdaptiveBatchProtocol d (Option Out) (min B m₀) :=
          .step k (le_min hk (hkr.trans hrem)) mOut hmOut Λ
            (fun y => truncateProtocol m₀ (rem - k) (by omega) (next y))
        refine batch_probMap_cast_eq hP _
          (fun (x : AdaptiveBatchProtocol.Transcript (.step k hk mOut hmOut Λ next)) =>
            (⟨x.1, truncProject m₀ (rem - k) (by omega) x.2⟩ : P_next.Transcript))
          (fun (x : AdaptiveBatchProtocol.Transcript (.step k hk mOut hmOut Λ next)) =>
            truncProject_step_pos_heq m₀ rem hrem hk mOut hmOut Λ next x.1 x.2 hkr)
          _ _ (AdaptiveBatchProtocol.transcriptLaw P_next (narrowSupply m₀ supply))
          (batch_heq_of_eq_arg (fun Q => AdaptiveBatchProtocol.transcriptLaw Q (narrowSupply m₀ supply)) hP) ?_
        ext ⟨y, σ⟩
        refine (probMap_apply _ _ _).trans ?_
        have hih := probMap_truncProject m₀ supply (rem - k) (by omega) (next y)
        have hsum_eq : ∑ x ∈ Finset.univ.filter
              (fun x : AdaptiveBatchProtocol.Transcript (.step k hk mOut hmOut Λ next) =>
                (⟨x.1, truncProject m₀ (rem - k) (by omega) x.2⟩ : P_next.Transcript) = ⟨y, σ⟩),
              (AdaptiveBatchProtocol.transcriptLaw (.step k hk mOut hmOut Λ next) supply x : ℝ) =
            (Λ.measure (supply k hk) y : ℝ) *
              (probMap (truncProject m₀ (rem - k) (by omega) (P := next y))
                (AdaptiveBatchProtocol.transcriptLaw (next y) supply) σ : ℝ) := by
          rw [probMap_apply, Finset.mul_sum, Finset.sum_filter, AdaptiveBatchProtocol.sum_transcript_step]
          rw [Finset.sum_eq_single y]
          · rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun t _ => ?_
            have heq : ((⟨y, truncProject m₀ (rem - k) (by omega) t⟩ : P_next.Transcript) = ⟨y, σ⟩) ↔
                (truncProject m₀ (rem - k) (by omega) (P := next y) t = σ) := by simp
            by_cases hc : truncProject m₀ (rem - k) (by omega) (P := next y) t = σ
            · rw [ite_eq_left (heq.mpr hc), ite_eq_left hc]; rfl
            · rw [ite_eq_right (mt heq.mp hc), ite_eq_right hc]
          · intro y' _ hy'
            refine Finset.sum_eq_zero fun t _ => ?_
            have hne : (⟨y', truncProject m₀ (rem - k) (by omega) t⟩ : P_next.Transcript) ≠ ⟨y, σ⟩ := by
              intro h; exact hy' (congrArg Sigma.fst h)
            rw [ite_eq_right hne]
          · simp
        exact hsum_eq.trans (by rw [hih]; rfl)
      · have hP := truncateProtocol_step_neg m₀ rem hrem hk mOut hmOut Λ next hkr
        refine batch_probMap_cast_eq hP _ (fun _ => PUnit.unit)
          (fun (x : AdaptiveBatchProtocol.Transcript (.step k hk mOut hmOut Λ next)) =>
            truncProject_step_neg_heq m₀ rem hrem hk mOut hmOut Λ next x.1 x.2 hkr)
          _ _ (AdaptiveBatchProtocol.transcriptLaw (.halt none) (narrowSupply m₀ supply))
          (batch_heq_of_eq_arg (fun Q => AdaptiveBatchProtocol.transcriptLaw Q (narrowSupply m₀ supply)) hP) ?_
        ext τ; rcases τ with ⟨⟩
        refine (probMap_apply _ _ _).trans ?_
        have hfilt : Finset.univ.filter
            (fun _ : AdaptiveBatchProtocol.Transcript (.step k hk mOut hmOut Λ next) =>
              PUnit.unit = PUnit.unit) = Finset.univ := by ext; simp
        change ∑ x ∈ Finset.univ.filter (fun _ : AdaptiveBatchProtocol.Transcript (.step k hk mOut hmOut Λ next) =>
          PUnit.unit = PUnit.unit), _ = _
        rw [hfilt, (AdaptiveBatchProtocol.transcriptLaw (.step k hk mOut hmOut Λ next) supply).normalized]
        exact (batch_probDistribution_punit_eq_one
          (AdaptiveBatchProtocol.transcriptLaw (.halt none) (narrowSupply m₀ supply)) PUnit.unit).symm

lemma truncateProtocol_good_prob {d Out : Type} [Fintype d] [DecidableEq d] {B m₀ : ℕ}
    (hm₀ : 1 ≤ m₀) (P : AdaptiveBatchProtocol d Out B)
    (supply : AdaptiveBatchProtocol.BatchSupply d B)
    {N δ : ℝ} (hN : AdaptiveBatchProtocol.expectedCopiesSupply P supply ≤ N)
    (hm₀_ge : 24 * N ≤ (m₀ : ℝ))
    (Good : Out → Prop) [DecidablePred Good]
    (hgood : 1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P supply)
      (fun τ => Good (AdaptiveBatchProtocol.transcriptOut τ))) :
    1 - δ - 1 / 24 ≤
      probEvent (AdaptiveBatchProtocol.transcriptLaw (truncateProtocol m₀ m₀ le_rfl P)
        (narrowSupply m₀ supply))
        (fun τ => liftOptionPred Good (AdaptiveBatchProtocol.transcriptOut τ)) := by
  let P_tr := truncateProtocol m₀ m₀ le_rfl P
  let f := truncProject m₀ m₀ le_rfl (P := P)
  let E_tr : AdaptiveBatchProtocol.Transcript P_tr → Prop := fun τ =>
    liftOptionPred Good (AdaptiveBatchProtocol.transcriptOut τ)
  rw [← probMap_truncProject m₀ supply m₀ le_rfl P, probEvent_eq_expect, probExpect_map,
    ← probEvent_eq_expect]
  -- Event `Good (out τ) ∧ copies τ ≤ m₀` implies `E_tr (f τ)`!
  have hsub : probEvent (AdaptiveBatchProtocol.transcriptLaw P supply)
      (fun τ => Good (AdaptiveBatchProtocol.transcriptOut τ) ∧
        AdaptiveBatchProtocol.transcriptCopies τ ≤ m₀) ≤
      probEvent (AdaptiveBatchProtocol.transcriptLaw P supply) (fun τ => E_tr (f τ)) := by
    refine probEvent_mono _ fun τ ⟨hg, hle⟩ => ?_
    dsimp only [E_tr, f]
    rw [truncProject_out_of_copies_le m₀ m₀ le_rfl P τ hle]
    exact hg
  -- Markov bound on `Pr[m₀ < copies τ] ≤ E[copies] / m₀ ≤ N / (24 N) = 1 / 24`!
  have hmarkov : probEvent (AdaptiveBatchProtocol.transcriptLaw P supply)
      (fun τ => ¬ AdaptiveBatchProtocol.transcriptCopies τ ≤ m₀) ≤ 1 / 24 := by
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
    have h1 : probEvent (AdaptiveBatchProtocol.transcriptLaw P supply)
        (fun τ => ¬ AdaptiveBatchProtocol.transcriptCopies τ ≤ m₀) ≤
        probEvent (AdaptiveBatchProtocol.transcriptLaw P supply)
          (fun τ => (m₀ : ℝ) ≤ (AdaptiveBatchProtocol.transcriptCopies τ : ℝ)) := by
      refine probEvent_mono _ fun τ h => ?_
      exact_mod_cast (by omega : m₀ ≤ AdaptiveBatchProtocol.transcriptCopies τ)
    have h2 := markov_nonneg (AdaptiveBatchProtocol.transcriptLaw P supply)
      (f := fun τ => (AdaptiveBatchProtocol.transcriptCopies τ : ℝ))
      (fun _ => Nat.cast_nonneg _) hm₀_pos
    have h3 : AdaptiveBatchProtocol.expectedCopiesSupply P supply / (m₀ : ℝ) ≤ 1 / 24 := by
      rw [div_le_div_iff₀ hm₀_pos (by norm_num : (0 : ℝ) < 24)]
      have hN_nn : 0 ≤ N := le_trans (probExpect_nonneg _ fun _ => Nat.cast_nonneg _) hN
      linarith
    exact (h1.trans h2).trans h3
  -- Union bound: `Pr[Good] ≤ Pr[Good ∧ copies ≤ m₀] + Pr[¬ copies ≤ m₀]`.
  have hunion : probEvent (AdaptiveBatchProtocol.transcriptLaw P supply)
      (fun τ => Good (AdaptiveBatchProtocol.transcriptOut τ)) ≤
      probEvent (AdaptiveBatchProtocol.transcriptLaw P supply)
        (fun τ => Good (AdaptiveBatchProtocol.transcriptOut τ) ∧
          AdaptiveBatchProtocol.transcriptCopies τ ≤ m₀) +
      probEvent (AdaptiveBatchProtocol.transcriptLaw P supply)
        (fun τ => ¬ AdaptiveBatchProtocol.transcriptCopies τ ≤ m₀) := by
    calc probEvent (AdaptiveBatchProtocol.transcriptLaw P supply)
            (fun τ => Good (AdaptiveBatchProtocol.transcriptOut τ))
        ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P supply)
            (fun τ => (Good (AdaptiveBatchProtocol.transcriptOut τ) ∧
                AdaptiveBatchProtocol.transcriptCopies τ ≤ m₀) ∨
              ¬ AdaptiveBatchProtocol.transcriptCopies τ ≤ m₀) := by
          refine probEvent_mono _ fun τ hg => ?_
          by_cases h : AdaptiveBatchProtocol.transcriptCopies τ ≤ m₀
          · exact Or.inl ⟨hg, h⟩
          · exact Or.inr h
      _ ≤ _ := probEvent_union_le _ _ _
  linarith

lemma truncateProtocol_bad_prob {d Out : Type} [Fintype d] [DecidableEq d] {B m₀ : ℕ}
    (P : AdaptiveBatchProtocol d Out B)
    (supply : AdaptiveBatchProtocol.BatchSupply d B)
    {δ : ℝ} (Bad : Out → Prop) [DecidablePred Bad]
    (hbad : probEvent (AdaptiveBatchProtocol.transcriptLaw P supply)
      (fun τ => Bad (AdaptiveBatchProtocol.transcriptOut τ)) ≤ δ) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (truncateProtocol m₀ m₀ le_rfl P)
        (narrowSupply m₀ supply))
        (fun τ => liftOptionPred Bad (AdaptiveBatchProtocol.transcriptOut τ)) ≤ δ := by
  let P_tr := truncateProtocol m₀ m₀ le_rfl P
  let f := truncProject m₀ m₀ le_rfl (P := P)
  rw [← probMap_truncProject m₀ supply m₀ le_rfl P, probEvent_eq_expect, probExpect_map,
    ← probEvent_eq_expect]
  refine (probEvent_mono _ fun τ h => ?_).trans hbad
  cases ho : AdaptiveBatchProtocol.transcriptOut (truncProject m₀ m₀ le_rfl τ) with
  | none => rw [ho] at h; exact False.elim h
  | some o =>
      rw [ho] at h
      have heq := truncProject_out_eq_some_imp m₀ m₀ le_rfl P τ o ho
      rwa [heq]

/-- Collapse any protocol `P` whose transcripts consume at most `m₀` copies into a single
    `m₀`-copy POVM protocol (`app_pool_lower.tex` L97, L134) using `transcriptEffect`. -/
def collapseToSingleStep {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (m₀ : ℕ)
    (hle : ∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ m₀) :
    AdaptiveBatchProtocol d (AdaptiveBatchProtocol.Transcript P) m₀ :=
  let mCard := Fintype.card (AdaptiveBatchProtocol.Transcript P)
  have hmCard : 0 < mCard := Fintype.card_pos_iff.mpr (transcript_nonempty P)
  let e := Fintype.equivFin (AdaptiveBatchProtocol.Transcript P)
  let Λ_all : POVM (Fin mCard) (Fin m₀ → d) :=
    { mats := fun i => transcriptEffect P m₀ hle (e.symm i)
      nonneg := fun i => transcriptEffect_nonneg P m₀ hle (e.symm i)
      normalized := by
        rw [Equiv.sum_comp e.symm (fun τ => transcriptEffect P m₀ hle τ)]
        exact transcriptEffect_sum_eq_one P m₀ hle }
  .step m₀ le_rfl mCard hmCard Λ_all (fun i => .halt (e.symm i))

lemma collapseToSingleStep_copies_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (m₀ : ℕ)
    (hle : ∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ m₀)
    (τ : AdaptiveBatchProtocol.Transcript (collapseToSingleStep P m₀ hle)) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤ m₀ := by
  rcases τ with ⟨i, ⟨⟩⟩
  simp [collapseToSingleStep, AdaptiveBatchProtocol.transcriptCopies]

private lemma probEvent_congr {α : Type} [Fintype α] (p : ProbDistribution α)
    {E₁ E₂ : α → Prop} [DecidablePred E₁] [DecidablePred E₂]
    (h : ∀ x, E₁ x ↔ E₂ x) :
    probEvent p E₁ = probEvent p E₂ := by
  unfold probEvent
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : E₁ x
  · rw [ite_eq_left hx, ite_eq_left ((h x).mp hx)]
  · rw [ite_eq_right hx, ite_eq_right (fun h2 => hx ((h x).mpr h2))]

lemma collapseToSingleStep_ensemble_event {d Out Ω : Type} [Fintype d] [DecidableEq d] [Fintype Ω]
    {B : ℕ} (P : AdaptiveBatchProtocol d Out B) (m₀ : ℕ)
    (hle : ∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ m₀)
    (μ : ProbDistribution Ω) (ψ : Ω → Ket d)
    (E : AdaptiveBatchProtocol.Transcript P → Prop) [DecidablePred E] :
    probEvent (ensembleTranscriptLaw (collapseToSingleStep P m₀ hle) μ ψ)
        (fun τ' => E (AdaptiveBatchProtocol.transcriptOut τ')) =
      probEvent (ensembleTranscriptLaw P μ ψ) E := by
  let e := Fintype.equivFin (AdaptiveBatchProtocol.Transcript P)
  have hunit_heq : ∀ (j₁ j₂ : Fin (Fintype.card (AdaptiveBatchProtocol.Transcript P))) (_ : j₁ = j₂)
      (u₁ : (AdaptiveBatchProtocol.halt (d := d) (B := m₀) (e.symm j₁)).Transcript)
      (u₂ : (AdaptiveBatchProtocol.halt (d := d) (B := m₀) (e.symm j₂)).Transcript), HEq u₁ u₂ := by
    rintro j _ rfl u₁ u₂; cases u₁; cases u₂; rfl
  let eqv : AdaptiveBatchProtocol.Transcript (collapseToSingleStep P m₀ hle) ≃
      AdaptiveBatchProtocol.Transcript P :=
    { toFun := fun ⟨i, _⟩ => e.symm i
      invFun := fun τ => ⟨e τ, PUnit.unit⟩
      left_inv := fun ⟨i, u⟩ => by
        cases u
        exact Sigma.ext (e.apply_symm_apply i) (hunit_heq _ _ (e.apply_symm_apply i) _ _)
      right_inv := fun τ => by simp }
  have hout : ∀ τ' : AdaptiveBatchProtocol.Transcript (collapseToSingleStep P m₀ hle),
      AdaptiveBatchProtocol.transcriptOut τ' = eqv τ' := by
    rintro ⟨i, u⟩; cases u; rfl
  have hlaw : ∀ τ' : AdaptiveBatchProtocol.Transcript (collapseToSingleStep P m₀ hle),
      (ensembleTranscriptLaw (collapseToSingleStep P m₀ hle) μ ψ τ' : ℝ) =
        (ensembleTranscriptLaw P μ ψ (eqv τ') : ℝ) := by
    rintro ⟨i, u⟩
    cases u
    unfold ensembleTranscriptLaw probExpect
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1
    dsimp only
    have h1 : ((AdaptiveBatchProtocol.transcriptLaw (AdaptiveBatchProtocol.halt (B := m₀) (e.symm i))
        (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω)))) PUnit.unit : ℝ) = 1 :=
      batch_probDistribution_punit_eq_one _ PUnit.unit
    change (⟪transcriptEffect P m₀ hle (e.symm i), ((MState.pure (ψ ω)) ⊗ᴹ^ m₀).M⟫_ℝ *
      ((AdaptiveBatchProtocol.transcriptLaw (AdaptiveBatchProtocol.halt (B := m₀) (e.symm i))
        (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω)))) PUnit.unit : ℝ)) =
      (AdaptiveBatchProtocol.transcriptLaw P
        (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω))) (e.symm i) : ℝ)
    rw [h1, mul_one, real_inner_comm]
    exact (transcriptEffect_prob_iid P m₀ hle (MState.pure (ψ ω)) (e.symm i)).symm
  unfold probEvent
  simp only [Finset.sum_filter]
  rw [← Equiv.sum_comp eqv]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  rw [hout τ', hlaw τ']

private lemma collapseToSingleStep_measure_event {d Out : Type} [Fintype d] [DecidableEq d]
    {B : ℕ} (P : AdaptiveBatchProtocol d Out B) (m₀ : ℕ)
    (hle : ∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ m₀)
    (ρ : MState d)
    (F : AdaptiveBatchProtocol.Transcript P → Prop) [DecidablePred F] :
    let e := Fintype.equivFin (AdaptiveBatchProtocol.Transcript P)
    let Λ_all : POVM (Fin (Fintype.card (AdaptiveBatchProtocol.Transcript P))) (Fin m₀ → d) :=
      { mats := fun i => transcriptEffect P m₀ hle (e.symm i)
        nonneg := fun i => transcriptEffect_nonneg P m₀ hle (e.symm i)
        normalized := by
          rw [Equiv.sum_comp e.symm (fun τ => transcriptEffect P m₀ hle τ)]
          exact transcriptEffect_sum_eq_one P m₀ hle }
    probEvent (Λ_all.measure (symState m₀ ρ)) (fun i => F (e.symm i)) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw (collapseToSingleStep P m₀ hle) (symSupply ρ))
        (fun τ' => F (AdaptiveBatchProtocol.transcriptOut τ')) := by
  intro e Λ_all
  let eqv : AdaptiveBatchProtocol.Transcript (collapseToSingleStep P m₀ hle) ≃
      Fin (Fintype.card (AdaptiveBatchProtocol.Transcript P)) :=
    { toFun := fun ⟨i, _⟩ => i
      invFun := fun i => ⟨i, PUnit.unit⟩
      left_inv := fun ⟨i, u⟩ => by cases u; rfl
      right_inv := fun _ => rfl }
  unfold probEvent
  simp only [Finset.sum_filter]
  rw [← Equiv.sum_comp eqv]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  rcases τ' with ⟨i, u⟩
  cases u
  have h1 : ((AdaptiveBatchProtocol.transcriptLaw (AdaptiveBatchProtocol.halt (B := m₀) (e.symm i))
      (symSupply ρ)) PUnit.unit : ℝ) = 1 :=
    batch_probDistribution_punit_eq_one _ PUnit.unit
  have hprob : (Λ_all.measure (symState m₀ ρ) i : ℝ) =
      (AdaptiveBatchProtocol.transcriptLaw (collapseToSingleStep P m₀ hle) (symSupply ρ) ⟨i, PUnit.unit⟩ : ℝ) := by
    change (Λ_all.measure (symState m₀ ρ) i : ℝ) =
      (Λ_all.measure (symState m₀ ρ) i : ℝ) *
        ((AdaptiveBatchProtocol.transcriptLaw (AdaptiveBatchProtocol.halt (B := m₀) (e.symm i))
          (symSupply ρ)) PUnit.unit : ℝ)
    rw [h1, mul_one]
  change (if F (e.symm i) then (Λ_all.measure (symState m₀ ρ) i : ℝ) else 0) =
    if F (e.symm i) then (AdaptiveBatchProtocol.transcriptLaw (collapseToSingleStep P m₀ hle) (symSupply ρ) ⟨i, PUnit.unit⟩ : ℝ) else 0
  rw [hprob]

end ProtocolReductions

/-! ## Section 4.2: Pool Tasks & Unified Pure-Ensemble Transfer Interface -/

section PoolTasksAndTransfer

/-- **Full-list magnitude estimation task (`prop:pool-batches`, Table 3):**
    Protocol `P` on `n` qubits with batch size `≤ B` estimates all `|⟨[H_{Z_0}, F_g - F_g†]⟩|`
    to additive error `ε` with probability `≥ 1 - δ` and expected copy count `≤ N` on every
    half-filled pure state `embedHalfFilledKet ψ` with `ψ ∈ Fam`. -/
def IsPoolListMagProtocol (n B : ℕ) (lamH ε δ N : ℝ)
    (Fam : Set (Ket (HalfFilled n)))
    (P : AdaptiveBatchProtocol (QubitVec n) (PoolGate n → ℝ) B) : Prop :=
  ∀ ψ : Ket (HalfFilled n), ψ ∈ Fam →
    let ρ := MState.pure (embedHalfFilledKet ψ)
    AdaptiveBatchProtocol.expectedCopies P ρ ≤ N ∧
    1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ∀ g : PoolGate n,
        |AdaptiveBatchProtocol.transcriptOut τ g - (|poolDeriv n lamH g ρ|)| ≤ ε)

/-- **Full-list signed estimation task:** estimates every signed derivative `⟨[H_{Z_0}, F_g - F_g†]⟩`
    to error `ε` with confidence `1 - δ` and expected copies `≤ N`. -/
def IsPoolSignedListProtocol (n B : ℕ) (lamH ε δ N : ℝ)
    (Fam : Set (Ket (HalfFilled n)))
    (P : AdaptiveBatchProtocol (QubitVec n) (PoolGate n → ℝ) B) : Prop :=
  ∀ ψ : Ket (HalfFilled n), ψ ∈ Fam →
    let ρ := MState.pure (embedHalfFilledKet ψ)
    AdaptiveBatchProtocol.expectedCopies P ρ ≤ N ∧
    1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ∀ g : PoolGate n,
        |AdaptiveBatchProtocol.transcriptOut τ g - poolDeriv n lamH g ρ| ≤ ε)

/-- Post-processing a signed-list estimator by taking coordinatewise magnitudes solves the
    magnitude-list task with identical copy cost and batch size. -/
def absPostProcess {n B : ℕ} :
    AdaptiveBatchProtocol (QubitVec n) (PoolGate n → ℝ) B →
    AdaptiveBatchProtocol (QubitVec n) (PoolGate n → ℝ) B
  | .halt est => .halt (fun g => |est g|)
  | .step k hk mOut hmOut Λ next => .step k hk mOut hmOut Λ (fun y => absPostProcess (next y))

lemma isPoolListMag_of_signedList {n B : ℕ} {lamH ε δ N : ℝ}
    {Fam : Set (Ket (HalfFilled n))}
    {P : AdaptiveBatchProtocol (QubitVec n) (PoolGate n → ℝ) B}
    (hP : IsPoolSignedListProtocol n B lamH ε δ N Fam P) :
    IsPoolListMagProtocol n B lamH ε δ N Fam (absPostProcess P) := by
  have heq : ∀ (Q : AdaptiveBatchProtocol (QubitVec n) (PoolGate n → ℝ) B),
      ∃ e : AdaptiveBatchProtocol.Transcript (absPostProcess Q) ≃ AdaptiveBatchProtocol.Transcript Q,
        (∀ τ, AdaptiveBatchProtocol.transcriptCopies (e τ) = AdaptiveBatchProtocol.transcriptCopies τ) ∧
        (∀ (τ : AdaptiveBatchProtocol.Transcript (absPostProcess Q)) (g : PoolGate n),
          AdaptiveBatchProtocol.transcriptOut (P := absPostProcess Q) τ g =
            |AdaptiveBatchProtocol.transcriptOut (P := Q) (e τ) g|) ∧
        (∀ supply τ, (AdaptiveBatchProtocol.transcriptLaw (absPostProcess Q) supply τ : ℝ) =
          (AdaptiveBatchProtocol.transcriptLaw Q supply (e τ) : ℝ)) := by
    intro Q
    induction Q with
    | halt est =>
        exact ⟨Equiv.refl PUnit, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    | step k hk mOut hmOut Λ next ih =>
        choose e hcp hout hlaw using ih
        refine ⟨Equiv.sigmaCongrRight e, ?_, ?_, ?_⟩
        · rintro ⟨y, τ'⟩; change k + _ = k + _; rw [hcp y τ']
        · rintro ⟨y, τ'⟩ g; exact hout y τ' g
        · intro supply ⟨y, τ'⟩
          change (Λ.measure (supply k hk) y : ℝ) * _ = (Λ.measure (supply k hk) y : ℝ) * _
          rw [hlaw y supply τ']
  rcases heq P with ⟨e, hcp, hout, hlaw⟩
  intro ψ hψ
  rcases hP ψ hψ with ⟨hN, hsucc⟩
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ hN
    unfold AdaptiveBatchProtocol.expectedCopies AdaptiveBatchProtocol.expectedCopiesSupply probExpect
    rw [← Equiv.sum_comp e.symm]
    refine le_of_eq (Finset.sum_congr rfl fun τ _ => ?_)
    dsimp only
    rw [hlaw, ← hcp (e.symm τ), e.apply_symm_apply]
  · refine hsucc.trans ?_
    unfold probEvent
    simp only [Finset.sum_filter]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [hlaw]
    by_cases h : ∀ g : PoolGate n,
        |AdaptiveBatchProtocol.transcriptOut (e τ) g -
          poolDeriv n lamH g (MState.pure (embedHalfFilledKet ψ))| ≤ ε
    · have h' : ∀ g : PoolGate n,
          |AdaptiveBatchProtocol.transcriptOut τ g -
            (|poolDeriv n lamH g (MState.pure (embedHalfFilledKet ψ))|)| ≤ ε := fun g => by
        rw [hout τ g]
        exact (abs_abs_sub_abs_le_abs_sub _ _).trans (h g)
      rw [ite_eq_left h, ite_eq_left h']
    · rw [ite_eq_right h]
      split_ifs
      · exact prob_nonneg _ _
      · exact le_rfl

/-- **Promised `4 ε` maximizer gap (`prop:pool-batches`, `app_pool_lower.tex` L13–15):**
    there is a unique pool gate `g*` whose derivative magnitude exceeds every other pool gate's
    derivative magnitude by at least `4 ε`. -/
def HasPoolGap (n : ℕ) (lamH ε : ℝ) (ρ : MState (QubitVec n)) : Prop :=
  ∃ g_star : PoolGate n, ∀ g : PoolGate n, g ≠ g_star →
    |poolDeriv n lamH g ρ| + 4 * ε ≤ |poolDeriv n lamH g_star ρ|

/-- **Promised-gap gate selection task (`prop:pool-batches`, Table 3):**
    For every `ψ ∈ Fam` satisfying `HasPoolGap n lamH ε (pure (embedHalfFilledKet ψ))`,
    protocol `P` uses expected copies `≤ N` and outputs a gate within `ε` of the maximum
    magnitude with probability `≥ 1 - δ`. Crucially, NO budget or success condition is imposed
    on states lacking a `4 ε` gap (such as the `S = ∅` reference state, `app_pool_lower.tex` L93–95). -/
def IsPoolGapSelectProtocol (n B : ℕ) (lamH ε δ N : ℝ)
    (Fam : Set (Ket (HalfFilled n)))
    (P : AdaptiveBatchProtocol (QubitVec n) (PoolGate n) B) : Prop :=
  ∀ ψ : Ket (HalfFilled n), ψ ∈ Fam →
    let ρ := MState.pure (embedHalfFilledKet ψ)
    HasPoolGap n lamH ε ρ →
      AdaptiveBatchProtocol.expectedCopies P ρ ≤ N ∧
      1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∀ g : PoolGate n,
          |poolDeriv n lamH g ρ| - ε ≤
            |poolDeriv n lamH (AdaptiveBatchProtocol.transcriptOut τ) ρ|)

/-- Admissible perturbation weight vectors used across all four lower-bound constructions
    (deletion, maximizer change, unrestricted, and stopping time): support size `≤ d`,
    nonzero entries in `{u, 2 u}`, and `ℓ_1` norm `≤ 3 / 8`. -/
def AdmissiblePoolWeight (n d : ℕ) (u : ℝ) (w : StarDouble n → ℝ) : Prop :=
  (Finset.univ.filter (fun s : StarDouble n => w s ≠ 0)).card ≤ d ∧
  (∀ s : StarDouble n, w s = 0 ∨ w s = u ∨ w s = 2 * u) ∧
  ∑ s : StarDouble n, |w s| ≤ 3 / 8

private lemma setWeight_abs_sum {n : ℕ} (S : Finset (StarDouble n)) {u : ℝ} (hu : 0 ≤ u) :
    ∑ s : StarDouble n, |setWeight S u s| = (S.card : ℝ) * u := by
  have h1 : ∀ s : StarDouble n, |setWeight S u s| = if s ∈ S then u else 0 := fun s => by
    unfold setWeight; split_ifs <;> simp [abs_of_nonneg hu]
  simp_rw [h1]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hf : Finset.univ.filter (fun s : StarDouble n => s ∈ S) = S := by ext s; simp
  rw [hf]

private lemma addWeight_abs_sum_le {n : ℕ} (w : StarDouble n → ℝ) (j : StarDouble n) {t : ℝ} (ht : 0 ≤ t) :
    ∑ s : StarDouble n, |addWeight w j t s| ≤ (∑ s : StarDouble n, |w s|) + t := by
  unfold addWeight
  calc ∑ s, |w s + if s = j then t else 0|
      ≤ ∑ s, (|w s| + |if s = j then t else 0|) := Finset.sum_le_sum fun s _ => abs_add_le _ _
    _ = (∑ s, |w s|) + ∑ s, if s = j then |t| else 0 := by
        rw [Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
    _ = (∑ s, |w s|) + t := by simp [abs_of_nonneg ht]

private lemma singleWeight_abs_sum {n : ℕ} (a : StarDouble n) {u : ℝ} (hu : 0 ≤ u) :
    ∑ s : StarDouble n, |singleWeight a u s| = u := by
  have h1 : ∀ s : StarDouble n, |singleWeight a u s| = if s = a then u else 0 := fun s => by
    unfold singleWeight; split_ifs <;> simp [abs_of_nonneg hu]
  simp_rw [h1]
  simp

private lemma singleWeight_admissible {n d : ℕ} (hd1 : 1 ≤ d)
    {u : ℝ} (hu_pos : 0 < u) (hu8 : u ≤ 1 / 8) (a : StarDouble n) :
    AdmissiblePoolWeight n d u (singleWeight a u) := by
  refine ⟨?_, ?_, ?_⟩
  · have hf : Finset.univ.filter (fun s : StarDouble n => singleWeight a u s ≠ 0) = {a} := by
      ext s
      rw [Finset.mem_filter]
      simp [singleWeight, hu_pos.ne']
    rw [hf, Finset.card_singleton]; exact hd1
  · intro s; unfold singleWeight; split_ifs; exact Or.inr (Or.inl rfl); exact Or.inl rfl
  · rw [singleWeight_abs_sum a hu_pos.le]; linarith

private lemma addWeight_singleWeight_admissible {n d : ℕ} (hd2 : 2 ≤ d)
    {u : ℝ} (hu_pos : 0 < u) (hu8 : u ≤ 1 / 8) (a j : StarDouble n) (hj : j ≠ a) :
    AdmissiblePoolWeight n d u (addWeight (singleWeight a u) j (2 * u)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hf : Finset.univ.filter
        (fun s : StarDouble n => addWeight (singleWeight a u) j (2 * u) s ≠ 0) = {a, j} := by
      ext s
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        addWeight, singleWeight]
      by_cases hsa : s = a
      · subst hsa; simp [hj.symm, hu_pos.ne']
      · by_cases hsj : s = j
        · subst hsj; simp [hsa, mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hu_pos.ne']
        · simp [hsa, hsj]
    rw [hf, Finset.card_pair hj.symm]; exact hd2
  · intro s; unfold addWeight singleWeight
    by_cases hsa : s = a
    · subst hsa; simp [hj.symm]
    · by_cases hsj : s = j
      · subst hsj; simp [hsa]
      · simp [hsa, hsj]
  · have hsum : ∑ s : StarDouble n, |addWeight (singleWeight a u) j (2 * u) s| = 3 * u := by
      have h1 : ∀ s : StarDouble n, |addWeight (singleWeight a u) j (2 * u) s| =
          (if s = a then u else 0) + (if s = j then 2 * u else 0) := fun s => by
        unfold addWeight singleWeight
        by_cases hsa : s = a
        · subst hsa; simp [hj.symm, abs_of_pos hu_pos]
        · by_cases hsj : s = j
          · subst hsj; simp [hsa, abs_of_pos (by positivity : 0 < 2 * u)]
          · simp [hsa, hsj]
      simp_rw [h1]
      rw [Finset.sum_add_distrib]
      simp
      ring
    linarith

/-- **Unified pure-state ensemble transfer interface:**
    For every admissible perturbation weight `w`, supplies a probability distribution `(μ, ψ)`
    over pure states in `Fam` with:
    1. Good-draw derivative concentration within `ε` on all `PoolGate n`, failure `≤ δ / 64`.
    2. Universal `≤ m₀`-copy adaptive-protocol TV transfer against `symSupply (perturbState w)`,
       error `≤ δ / 64` (simultaneously covering batch protocols AND single-block collapse). -/
def PoolEnsembleTransfer (n d m₀ : ℕ) (lamH ε δ u : ℝ)
    (Fam : Set (Ket (HalfFilled n))) : Prop :=
  ∀ (w : StarDouble n → ℝ) (hadm : AdmissiblePoolWeight n d u w),
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : ProbDistribution Ω) (ψ : Ω → Ket (HalfFilled n)),
      (∀ ω : Ω, ψ ω ∈ Fam) ∧
      (have hW : ∑ s : StarDouble n, |w s| < 1 := by linarith [hadm.2.2]
       probEvent μ (fun ω => ∃ g : PoolGate n,
         ε < |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (ψ ω))) -
           poolDeriv n lamH g (embedHalfFilledState (perturbState n w hW (card_halfFilled_pos n)))|) ≤
         δ / 64) ∧
      (∀ (B_any : ℕ) (Out : Type) (Q : AdaptiveBatchProtocol (HalfFilled n) Out B_any),
        (∀ τ : AdaptiveBatchProtocol.Transcript Q, AdaptiveBatchProtocol.transcriptCopies τ ≤ m₀) →
        have hW : ∑ s : StarDouble n, |w s| < 1 := by linarith [hadm.2.2]
        tvDist (ensembleTranscriptLaw Q μ ψ)
          (AdaptiveBatchProtocol.transcriptLaw Q
            (symSupply (perturbState n w hW (card_halfFilled_pos n)))) ≤ δ / 64)

/-- Threshold decoder for full-list magnitude estimates: returns the set of mode-0 doubles whose
    estimated magnitude is at least `3 ε` (`app_pool_lower.tex` L61–63). -/
def decodeThresholdSet {n : ℕ} (ε : ℝ) (est : PoolGate n → ℝ) : Finset (StarDouble n) :=
  Finset.univ.filter (fun s : StarDouble n => 3 * ε ≤ |est s.toPoolGate|)

/-- On any good draw of a reference state `ρ_w` with `w s ∈ {0, u, 2u}` and `u ≥ 24/L`, every
    active mode-0 double has `|deriv| > 5 ε`, every inactive pool gate has `|deriv| ≤ ε`, so:
    - `decodeThresholdSet ε est` recovers `active(w)` whenever `est` is `ε`-accurate. -/
lemma good_draw_threshold_recovery {n : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {lamH ε u : ℝ} (hlam : 0 < lamH) (hε : 0 < ε) (hu : 24 / (lamH / ε) ≤ u)
    (w : StarDouble n → ℝ) (hW : ∑ s : StarDouble n, |w s| < 1)
    (hvals : ∀ s : StarDouble n, w s = 0 ∨ w s = u ∨ w s = 2 * u)
    (ψ : Ket (HalfFilled n))
    (hgood : ∀ g : PoolGate n,
      |poolDeriv n lamH g (MState.pure (embedHalfFilledKet ψ)) -
        poolDeriv n lamH g (embedHalfFilledState (perturbState n w hW (card_halfFilled_pos n)))| ≤ ε)
    (est : PoolGate n → ℝ)
    (hest : ∀ g : PoolGate n,
      |est g - (|poolDeriv n lamH g (MState.pure (embedHalfFilledKet ψ))|)| ≤ ε) :
    decodeThresholdSet ε est = Finset.univ.filter (fun s : StarDouble n => w s ≠ 0) := by
  have hu_pos : 0 < u := by
    have hL_pos : 0 < lamH / ε := div_pos hlam hε
    exact lt_of_lt_of_le (div_pos (by norm_num) hL_pos) hu
  ext s
  simp only [decodeThresholdSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 := hgood s.toPoolGate
  have h2 := hest s.toPoolGate
  have htri : |est s.toPoolGate -
      (|poolDeriv n lamH s.toPoolGate (embedHalfFilledState (perturbState n w hW (card_halfFilled_pos n)))|)| ≤
      2 * ε := by
    calc |est s.toPoolGate - (|poolDeriv n lamH s.toPoolGate (embedHalfFilledState _)|)|
        ≤ |est s.toPoolGate - (|poolDeriv n lamH s.toPoolGate (MState.pure (embedHalfFilledKet ψ))|)| +
          |(|poolDeriv n lamH s.toPoolGate (MState.pure (embedHalfFilledKet ψ))|) -
            (|poolDeriv n lamH s.toPoolGate (embedHalfFilledState _)|)| := abs_sub_le _ _ _
      _ ≤ ε + |poolDeriv n lamH s.toPoolGate (MState.pure (embedHalfFilledKet ψ)) -
            poolDeriv n lamH s.toPoolGate (embedHalfFilledState _)| :=
          add_le_add h2 (abs_abs_sub_abs_le_abs_sub _ _)
      _ ≤ 2 * ε := by linarith
  rcases hvals s with hs0 | hsu | hs2u
  · -- Inactive: reference derivative = 0, so `|est| ≤ 2 ε < 3 ε`.
    have href0 : poolDeriv n lamH s.toPoolGate
        (embedHalfFilledState (perturbState n w hW (card_halfFilled_pos n))) = 0 := by
      rw [perturbState_poolDeriv_starDouble heven hn lamH w hW s, hs0, mul_zero]
    rw [href0, abs_zero, sub_zero] at htri
    constructor
    · intro hge; linarith
    · intro hne; exact absurd hs0 hne
  · -- Active (`w s = u`): reference derivative `> 6 ε`, so `|est| > 4 ε ≥ 3 ε`.
    have hgt := perturbState_poolDeriv_active_gt heven hn hlam hε hu w hW s (by linarith)
    have habs : |est s.toPoolGate| ≥
        |poolDeriv n lamH s.toPoolGate (embedHalfFilledState (perturbState n w hW (card_halfFilled_pos n)))| -
        2 * ε := by
      have := abs_sub_abs_le_abs_sub
        (|poolDeriv n lamH s.toPoolGate (embedHalfFilledState (perturbState n w hW (card_halfFilled_pos n)))|)
        (est s.toPoolGate)
      rw [abs_abs, abs_sub_comm] at this
      linarith
    have hpos_ref : 6 * ε < |poolDeriv n lamH s.toPoolGate
        (embedHalfFilledState (perturbState n w hW (card_halfFilled_pos n)))| := by
      rw [abs_of_pos (by linarith)]; exact hgt
    constructor
    · intro _; rw [hsu]; exact hu_pos.ne'
    · intro _; linarith
  · -- Active (`w s = 2 u`): reference derivative `> 6 ε`, so `|est| > 4 ε ≥ 3 ε`.
    have hgt := perturbState_poolDeriv_active_gt heven hn hlam hε hu w hW s (by linarith)
    have habs : |est s.toPoolGate| ≥
        |poolDeriv n lamH s.toPoolGate (embedHalfFilledState (perturbState n w hW (card_halfFilled_pos n)))| -
        2 * ε := by
      have := abs_sub_abs_le_abs_sub
        (|poolDeriv n lamH s.toPoolGate (embedHalfFilledState (perturbState n w hW (card_halfFilled_pos n)))|)
        (est s.toPoolGate)
      rw [abs_abs, abs_sub_comm] at this
      linarith
    have hpos_ref : 6 * ε < |poolDeriv n lamH s.toPoolGate
        (embedHalfFilledState (perturbState n w hW (card_halfFilled_pos n)))| := by
      rw [abs_of_pos (by linarith)]; exact hgt
    constructor
    · intro _; rw [hs2u]; positivity
    · intro _; linarith

/-- On a good draw of `singleWeight a u` (`S = {a}`) or `addWeight (singleWeight a u) j (2u)`
    (`j ≠ a`), the pure state has a promised `> 4 ε` gap with unique maximizer `s_star.toPoolGate`,
    AND any gate within `ε` of maximum magnitude MUST equal `s_star.toPoolGate`! -/
lemma good_draw_gap_and_unique_max {n : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {lamH ε u : ℝ} (hlam : 0 < lamH) (hε : 0 < ε) (hu : 24 / (lamH / ε) ≤ u)
    (w : StarDouble n → ℝ) (hW : ∑ s : StarDouble n, |w s| < 1)
    (s_star : StarDouble n) (hw_ge : u ≤ w s_star)
    (hgap_w : ∀ s : StarDouble n, s ≠ s_star → u ≤ w s_star - |w s|)
    (ψ : Ket (HalfFilled n))
    (hgood : ∀ g : PoolGate n,
      |poolDeriv n lamH g (MState.pure (embedHalfFilledKet ψ)) -
        poolDeriv n lamH g (embedHalfFilledState (perturbState n w hW (card_halfFilled_pos n)))| ≤ ε) :
    HasPoolGap n lamH ε (MState.pure (embedHalfFilledKet ψ)) ∧
    (∀ g : PoolGate n,
      (∀ h : PoolGate n,
        |poolDeriv n lamH h (MState.pure (embedHalfFilledKet ψ))| - ε ≤
          |poolDeriv n lamH g (MState.pure (embedHalfFilledKet ψ))|) →
      g = s_star.toPoolGate) := by
  let ρ_ψ := MState.pure (embedHalfFilledKet ψ)
  let ρ_w := embedHalfFilledState (perturbState n w hW (card_halfFilled_pos n))
  have hu_pos : 0 < u := lt_of_lt_of_le (div_pos (by norm_num) (div_pos hlam hε)) hu
  have hw_nn : 0 ≤ w s_star := le_trans hu_pos.le hw_ge
  have hα : (1 / 8 : ℝ) < (2 * Nat.choose (n - 4) (n / 2 - 2) : ℝ) / (Fintype.card (HalfFilled n) : ℝ) := by
    rw [card_halfFilled]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using (half_filling_overlap_gt_eighth heven hn).2
  set α : ℝ := (2 * Nat.choose (n - 4) (n / 2 - 2) : ℝ) / (Fintype.card (HalfFilled n) : ℝ)
  have hα_pos : 0 < α := by linarith
  have h2αu_gt : 6 * ε < 2 * lamH * α * u := by
    have hL : 24 * ε ≤ lamH * u := by
      have h1 := mul_le_mul_of_nonneg_left hu (div_pos hlam hε).le
      rw [mul_div_cancel₀ _ (div_pos hlam hε).ne'] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 hε.le
      have h3 : lamH / ε * u * ε = lamH * u := by field_simp [hε.ne']
      linarith
    have hlu : 0 < 2 * lamH * u := by positivity
    nlinarith
  have hstar_ref : poolDeriv n lamH s_star.toPoolGate ρ_w = 2 * lamH * α * w s_star :=
    perturbState_poolDeriv_starDouble heven hn lamH w hW s_star
  have hgap_ref : ∀ g : PoolGate n, g ≠ s_star.toPoolGate →
      |poolDeriv n lamH g ρ_w| + 6 * ε < |poolDeriv n lamH s_star.toPoolGate ρ_w| := by
    intro g hne
    rw [hstar_ref, abs_of_nonneg (show 0 ≤ 2 * lamH * α * w s_star by positivity)]
    by_cases hex : ∃ s : StarDouble n, g = s.toPoolGate
    · rcases hex with ⟨s, rfl⟩
      have hsne : s ≠ s_star := fun hc => hne (congrArg StarDouble.toPoolGate hc)
      have hs_ref : poolDeriv n lamH s.toPoolGate ρ_w = 2 * lamH * α * w s :=
        perturbState_poolDeriv_starDouble heven hn lamH w hW s
      rw [hs_ref, abs_mul, abs_of_pos (by positivity : 0 < 2 * lamH * α)]
      have hmul : 2 * lamH * α * u ≤ 2 * lamH * α * (w s_star - |w s|) :=
        mul_le_mul_of_nonneg_left (hgap_w s hsne) (by positivity)
      linarith
    · push Not at hex
      rw [perturbState_poolDeriv_other hn lamH w hW g hex, abs_zero, zero_add]
      have hmul : 2 * lamH * α * u ≤ 2 * lamH * α * w s_star :=
        mul_le_mul_of_nonneg_left hw_ge (by positivity)
      linarith
  have hgap_ψ : ∀ g : PoolGate n, g ≠ s_star.toPoolGate →
      |poolDeriv n lamH g ρ_ψ| + 4 * ε < |poolDeriv n lamH s_star.toPoolGate ρ_ψ| := by
    intro g hne
    have h1 := (abs_abs_sub_abs_le_abs_sub (poolDeriv n lamH g ρ_ψ) (poolDeriv n lamH g ρ_w)).trans (hgood g)
    have h2 := (abs_abs_sub_abs_le_abs_sub (poolDeriv n lamH s_star.toPoolGate ρ_ψ)
      (poolDeriv n lamH s_star.toPoolGate ρ_w)).trans (hgood s_star.toPoolGate)
    have href := hgap_ref g hne
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
  refine ⟨⟨s_star.toPoolGate, fun g hne => (hgap_ψ g hne).le⟩, fun g hopt => ?_⟩
  by_contra hne
  have h1 := hgap_ψ g hne
  have h2 := hopt s_star.toPoolGate
  linarith

/-- On a good draw with a unique maximizer `s_star`, any `ε`-accurate magnitude list `est`
    uniquely identifies `s_star` as the strict argmax among `StarDouble n`! -/
lemma good_draw_list_identifies_max {n : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {lamH ε u : ℝ} (hlam : 0 < lamH) (hε : 0 < ε) (hu : 24 / (lamH / ε) ≤ u)
    (w : StarDouble n → ℝ) (hW : ∑ s : StarDouble n, |w s| < 1)
    (s_star : StarDouble n) (hw_ge : u ≤ w s_star)
    (hgap_w : ∀ s : StarDouble n, s ≠ s_star → u ≤ w s_star - |w s|)
    (ψ : Ket (HalfFilled n))
    (hgood : ∀ g : PoolGate n,
      |poolDeriv n lamH g (MState.pure (embedHalfFilledKet ψ)) -
        poolDeriv n lamH g (embedHalfFilledState (perturbState n w hW (card_halfFilled_pos n)))| ≤ ε)
    (est : PoolGate n → ℝ)
    (hest : ∀ g : PoolGate n,
      |est g - (|poolDeriv n lamH g (MState.pure (embedHalfFilledKet ψ))|)| ≤ ε) :
    ∀ s : StarDouble n, s ≠ s_star → |est s.toPoolGate| < |est s_star.toPoolGate| := by
  let ρ_ψ := MState.pure (embedHalfFilledKet ψ)
  have hgap := (good_draw_gap_and_unique_max heven hn hlam hε hu w hW s_star hw_ge hgap_w ψ hgood).1
  -- Actually `|est g|` is within `ε` of `|deriv_ψ g|`, and the gap on `ρ_ψ` is `≥ 4 ε`!
  rcases hgap with ⟨g0, hg0⟩
  have hg0_eq : g0 = s_star.toPoolGate := by
    have huniq := (good_draw_gap_and_unique_max heven hn hlam hε hu w hW s_star hw_ge hgap_w ψ hgood).2
    refine huniq g0 fun h => ?_
    by_cases he : h = g0
    · subst he; linarith
    · linarith [hg0 h he]
  subst hg0_eq
  intro s hsne
  have hne : s.toPoolGate ≠ s_star.toPoolGate := fun h => hsne (StarDouble.toPoolGate_injective h)
  have h1 := (abs_abs_sub_abs_le_abs_sub (est s.toPoolGate) |poolDeriv n lamH s.toPoolGate ρ_ψ|).trans
    (hest s.toPoolGate)
  have h2 := (abs_abs_sub_abs_le_abs_sub (est s_star.toPoolGate) |poolDeriv n lamH s_star.toPoolGate ρ_ψ|).trans
    (hest s_star.toPoolGate)
  rw [abs_abs] at h1 h2
  have h3 := hg0 s.toPoolGate hne
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]

/-- Helper: lift pointwise pure-state protocol event lower/upper bounds through `PoolEnsembleTransfer`
    to the symmetric-batch law `symSupply (perturbState w)` (works for BOTH `P_tr` and `collapseToSingleStep`!). -/
lemma transfer_event_bounds {n B m₀ d : ℕ} {Out : Type}
    {lamH ε δ u N : ℝ} {Fam : Set (Ket (HalfFilled n))}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (hm₀ : 1 ≤ m₀) (hm₀_ge : 24 * N ≤ (m₀ : ℝ))
    (P : AdaptiveBatchProtocol (QubitVec n) Out B)
    (w : StarDouble n → ℝ) (hadm : AdmissiblePoolWeight n d u w)
    (htrans : PoolEnsembleTransfer n d m₀ lamH ε δ u Fam)
    (Good Bad : Out → Prop) [DecidablePred Good] [DecidablePred Bad]
    (hgood_pure : ∀ ψ : Ket (HalfFilled n), ψ ∈ Fam →
      (∀ g : PoolGate n,
        |poolDeriv n lamH g (MState.pure (embedHalfFilledKet ψ)) -
          poolDeriv n lamH g (embedHalfFilledState
            (perturbState n w (by linarith [hadm.2.2]) (card_halfFilled_pos n)))| ≤ ε) →
      let ρ := MState.pure (embedHalfFilledKet ψ)
      AdaptiveBatchProtocol.expectedCopies P ρ ≤ N ∧
      1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => Good (AdaptiveBatchProtocol.transcriptOut τ)) ∧
      probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => Bad (AdaptiveBatchProtocol.transcriptOut τ)) ≤ δ) :
    let P_sec := restrictProtocolToSector P
    let P_tr := truncateProtocol m₀ m₀ le_rfl P_sec
    let hle := truncateProtocol_copies_le m₀ m₀ le_rfl P_sec
    let ρ_w := perturbState n w (by linarith [hadm.2.2]) (card_halfFilled_pos n)
    let E_good : AdaptiveBatchProtocol.Transcript P_tr → Prop := fun τ =>
      liftOptionPred Good (AdaptiveBatchProtocol.transcriptOut τ)
    let E_bad : AdaptiveBatchProtocol.Transcript P_tr → Prop := fun τ =>
      liftOptionPred Bad (AdaptiveBatchProtocol.transcriptOut τ)
    (3 / 5 ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply ρ_w)) E_good ∧
     probEvent (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply ρ_w)) E_bad ≤ 5 * δ / 4) ∧
    (3 / 5 ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw (collapseToSingleStep P_tr m₀ hle) (symSupply ρ_w))
        (fun τ' => E_good (AdaptiveBatchProtocol.transcriptOut τ')) ∧
     probEvent (AdaptiveBatchProtocol.transcriptLaw (collapseToSingleStep P_tr m₀ hle) (symSupply ρ_w))
        (fun τ' => E_bad (AdaptiveBatchProtocol.transcriptOut τ')) ≤ 5 * δ / 4) := by
  intro P_sec P_tr hle ρ_w E_good E_bad
  rcases htrans w hadm with ⟨Ω, hFΩ, μ, ψ, hFam, hgood_prob, htv⟩
  have hW : ∑ s : StarDouble n, |w s| < 1 := by linarith [hadm.2.2]
  let isGoodDraw : Ω → Prop := fun ω => ∀ g : PoolGate n,
    |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (ψ ω))) -
      poolDeriv n lamH g (embedHalfFilledState ρ_w)| ≤ ε
  have hbad_draw : probEvent μ (fun ω => ¬ isGoodDraw ω) ≤ δ / 64 := by
    refine le_trans ?_ hgood_prob
    refine probEvent_mono _ fun ω hnot => ?_
    dsimp only [isGoodDraw] at hnot
    push Not at hnot
    exact hnot
  -- Ensemble event probabilities for `P_tr`:
  have hens_good : 1 - δ - 1 / 24 - δ / 64 ≤
      probEvent (ensembleTranscriptLaw P_tr μ ψ) E_good := by
    have hrew : probEvent (ensembleTranscriptLaw P_tr μ ψ) E_good =
        probExpect μ (fun ω =>
          probEvent (AdaptiveBatchProtocol.transcriptLaw P_tr
            (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω)))) E_good) := by
      unfold probEvent probExpect
      simp only [Finset.sum_filter]
      change ∑ τ : AdaptiveBatchProtocol.Transcript P_tr,
          (if E_good τ then ∑ ω : Ω, (μ ω : ℝ) *
            (AdaptiveBatchProtocol.transcriptLaw P_tr
              (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω))) τ : ℝ) else 0) = _
      have h1 : ∀ τ : AdaptiveBatchProtocol.Transcript P_tr,
          (if E_good τ then ∑ ω : Ω, (μ ω : ℝ) *
            (AdaptiveBatchProtocol.transcriptLaw P_tr
              (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω))) τ : ℝ) else 0) =
          ∑ ω : Ω, (μ ω : ℝ) * (if E_good τ then
            (AdaptiveBatchProtocol.transcriptLaw P_tr
              (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω))) τ : ℝ) else 0) := fun τ => by
        by_cases h : E_good τ
        · simp [h]
        · simp [h]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => by rw [Finset.mul_sum]
    rw [hrew]
    have hpt : ∀ ω : Ω,
        (if isGoodDraw ω then (1 - δ - 1 / 24 : ℝ) else 0) ≤
          probEvent (AdaptiveBatchProtocol.transcriptLaw P_tr
            (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω)))) E_good := by
      intro ω
      by_cases hg : isGoodDraw ω
      · rw [ite_eq_left hg]
        rcases hgood_pure (ψ ω) (hFam ω) hg with ⟨hN_ω, hG_ω, _⟩
        have hN_sec : AdaptiveBatchProtocol.expectedCopies P_sec (MState.pure (ψ ω)) ≤ N := by
          rw [restrictProtocolToSector_expectedCopies, embedHalfFilledState_pure]; exact hN_ω
        have hG_sec : 1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P_sec
            (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω))))
            (fun τ => Good (AdaptiveBatchProtocol.transcriptOut τ)) := by
          rw [restrictProtocolToSector_event, embedHalfFilledState_pure]; exact hG_ω
        exact truncateProtocol_good_prob hm₀ P_sec
          (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω))) hN_sec hm₀_ge Good hG_sec
      · rw [ite_eq_right hg]; exact probEvent_nonneg _ _
    have hlb : (1 - δ - 1 / 24) * probEvent μ isGoodDraw ≤
        probExpect μ (fun ω =>
          probEvent (AdaptiveBatchProtocol.transcriptLaw P_tr
            (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω)))) E_good) := by
      calc (1 - δ - 1 / 24) * probEvent μ isGoodDraw
          = probExpect μ (fun ω => if isGoodDraw ω then (1 - δ - 1 / 24 : ℝ) else 0) := by
            unfold probExpect probEvent
            simp only [Finset.sum_filter]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => ?_
            split_ifs <;> ring
        _ ≤ _ := probExpect_mono _ hpt
    have hgd : 1 - δ / 64 ≤ probEvent μ isGoodDraw := by
      have hc := probEvent_compl μ isGoodDraw
      linarith
    have hpos : (0 : ℝ) ≤ 1 - δ - 1 / 24 := by linarith
    nlinarith [probEvent_nonneg μ isGoodDraw]
  have hens_bad : probEvent (ensembleTranscriptLaw P_tr μ ψ) E_bad ≤ δ + δ / 64 := by
    have hrew : probEvent (ensembleTranscriptLaw P_tr μ ψ) E_bad =
        probExpect μ (fun ω =>
          probEvent (AdaptiveBatchProtocol.transcriptLaw P_tr
            (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω)))) E_bad) := by
      unfold probEvent probExpect
      simp only [Finset.sum_filter]
      change ∑ τ : AdaptiveBatchProtocol.Transcript P_tr,
          (if E_bad τ then ∑ ω : Ω, (μ ω : ℝ) *
            (AdaptiveBatchProtocol.transcriptLaw P_tr
              (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω))) τ : ℝ) else 0) = _
      have h1 : ∀ τ : AdaptiveBatchProtocol.Transcript P_tr,
          (if E_bad τ then ∑ ω : Ω, (μ ω : ℝ) *
            (AdaptiveBatchProtocol.transcriptLaw P_tr
              (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω))) τ : ℝ) else 0) =
          ∑ ω : Ω, (μ ω : ℝ) * (if E_bad τ then
            (AdaptiveBatchProtocol.transcriptLaw P_tr
              (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω))) τ : ℝ) else 0) := fun τ => by
        by_cases h : E_bad τ <;> simp [h]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => by rw [Finset.mul_sum]
    rw [hrew]
    have hpt : ∀ ω : Ω,
        probEvent (AdaptiveBatchProtocol.transcriptLaw P_tr
          (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω)))) E_bad ≤
        δ + (if ¬ isGoodDraw ω then (1 : ℝ) else 0) := by
      intro ω
      by_cases hg : isGoodDraw ω
      · rw [ite_eq_right (not_not.mpr hg), add_zero]
        rcases hgood_pure (ψ ω) (hFam ω) hg with ⟨_, _, hB_ω⟩
        have hB_sec : probEvent (AdaptiveBatchProtocol.transcriptLaw P_sec
            (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω))))
            (fun τ => Bad (AdaptiveBatchProtocol.transcriptOut τ)) ≤ δ := by
          rw [restrictProtocolToSector_event, embedHalfFilledState_pure]; exact hB_ω
        exact truncateProtocol_bad_prob P_sec
          (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω))) Bad hB_sec
      · rw [ite_eq_left hg]
        linarith [probEvent_le_one (AdaptiveBatchProtocol.transcriptLaw P_tr
          (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω)))) E_bad]
    calc probExpect μ _
        ≤ probExpect μ (fun ω => δ + (if ¬ isGoodDraw ω then (1 : ℝ) else 0)) :=
          probExpect_mono _ hpt
      _ = δ + probEvent μ (fun ω => ¬ isGoodDraw ω) := by
          rw [probExpect_add, probExpect_const, probEvent_eq_expect]
      _ ≤ δ + δ / 64 := by linarith
  -- Apply TV transfer to `P_tr` and to `collapseToSingleStep P_tr m₀ hle`!
  have htv_tr := htv (min B m₀) (Option Out) P_tr hle
  have htv_col := htv m₀ (AdaptiveBatchProtocol.Transcript P_tr)
    (collapseToSingleStep P_tr m₀ hle) (collapseToSingleStep_copies_le P_tr m₀ hle)
  have hdiff_tr_g := abs_event_diff_le_tvDist (ensembleTranscriptLaw P_tr μ ψ)
    (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply ρ_w)) E_good
  have hdiff_tr_b := abs_event_diff_le_tvDist (ensembleTranscriptLaw P_tr μ ψ)
    (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply ρ_w)) E_bad
  have hdiff_col_g := abs_event_diff_le_tvDist
    (ensembleTranscriptLaw (collapseToSingleStep P_tr m₀ hle) μ ψ)
    (AdaptiveBatchProtocol.transcriptLaw (collapseToSingleStep P_tr m₀ hle) (symSupply ρ_w))
    (fun τ' => E_good (AdaptiveBatchProtocol.transcriptOut τ'))
  have hdiff_col_b := abs_event_diff_le_tvDist
    (ensembleTranscriptLaw (collapseToSingleStep P_tr m₀ hle) μ ψ)
    (AdaptiveBatchProtocol.transcriptLaw (collapseToSingleStep P_tr m₀ hle) (symSupply ρ_w))
    (fun τ' => E_bad (AdaptiveBatchProtocol.transcriptOut τ'))
  rw [collapseToSingleStep_ensemble_event P_tr m₀ hle μ ψ E_good] at hdiff_col_g
  rw [collapseToSingleStep_ensemble_event P_tr m₀ hle μ ψ E_bad] at hdiff_col_b
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith [(abs_le.mp hdiff_tr_g).2]
  · linarith [(abs_le.mp hdiff_tr_b).1]
  · linarith [(abs_le.mp hdiff_col_g).2]
  · linarith [(abs_le.mp hdiff_col_b).1]

end PoolTasksAndTransfer

/-! ## Section 4.3: Large-`n` Threshold, Four Lower-Bound Engines, and Proposition K.2 -/

section PoolLowerEngines

private lemma real_exp_one_le_three : Real.exp 1 ≤ 3 := by
  have hneg := Real.add_one_le_exp (-(1 / 6 : ℝ))
  rw [Real.exp_neg] at hneg
  have h16 : Real.exp (1 / 6) ≤ 6 / 5 := by
    have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos (1 / 6 : ℝ)).le
    rw [mul_inv_cancel₀ (Real.exp_pos (1 / 6 : ℝ)).ne'] at hmul
    linarith
  have hpow : Real.exp 1 = (Real.exp (1 / 6)) ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  calc (Real.exp (1 / 6)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le h16 6
    _ ≤ 3 := by norm_num

private lemma real_exp_nine_le : Real.exp 9 ≤ 20000 := by
  have h9 : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h9]
  calc (Real.exp 1) ^ 9 ≤ (3 : ℝ) ^ 9 := pow_le_pow_left₀ (Real.exp_pos 1).le real_exp_one_le_three 9
    _ ≤ 20000 := by norm_num

private lemma outcomeState_avg_exp_val {d X : Type*} [Fintype d] [DecidableEq d] [Fintype X]
    (ω : MState d) (Λ : POVM X d) (A : HermitianMat d ℂ) :
    probExpect (Λ.measure ω) (fun y =>
      if hp : 0 < ω.exp_val (Λ.mats y) then
        (outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val A
      else 0) = ω.exp_val A := by
  have havg := congrArg (fun M => ⟪M, A⟫_ℝ) (outcomeState_avg_eq_ref ω Λ)
  rw [sum_inner] at havg
  change _ = ⟪ω.M, A⟫_ℝ
  rw [← havg]
  unfold probExpect
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  by_cases hp : 0 < ω.exp_val (Λ.mats y)
  · rw [dite_eq_left hp, dite_eq_left hp, real_inner_smul_left]; rfl
  · rw [dite_eq_right hp, dite_eq_right hp, inner_zero_left, mul_zero]

/-- Elementary exponential-beats-polynomial helper: for every `K : ℕ` and `A : ℝ`,
    `∃ n₀ : ℕ, ∀ n ≥ n₀, A * (n : ℝ) ^ K ≤ (2 : ℝ) ^ n / (n + 1 : ℝ)`. -/
lemma exists_pow_two_div_ge_poly (K : ℕ) (A : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A * (n : ℝ) ^ K ≤ (2 : ℝ) ^ n / ((n : ℝ) + 1) := by
  have htend : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ (K + 1)) / (2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt (K + 1) (by norm_num : (1 : ℝ) < 2)
  set C : ℝ := max 1 (2 * |A| + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hev := (Metric.tendsto_atTop.mp htend) C⁻¹ (inv_pos.mpr hC_pos)
  rcases hev with ⟨N₀, hN₀⟩
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  have hN : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdist := hN₀ n hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have h1 : (n : ℝ) ^ (K + 1) / (2 : ℝ) ^ n ≤ C⁻¹ := hdist.le
  have h2 : C * (n : ℝ) ^ (K + 1) ≤ (2 : ℝ) ^ n := by
    have hmul := mul_le_mul_of_nonneg_left h1 hC_pos.le
    rw [mul_inv_cancel₀ hC_pos.ne'] at hmul
    rw [← mul_div_assoc, div_le_iff₀ h2pos] at hmul
    linarith
  have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hC_ge : 2 * A ≤ C := by
    have hA : A ≤ |A| := le_abs_self A
    exact le_trans (by linarith) (le_max_right 1 _)
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) + 1)]
  calc A * (n : ℝ) ^ K * ((n : ℝ) + 1)
      ≤ |A| * (n : ℝ) ^ K * (2 * (n : ℝ)) := by
        have hA1 : A * (n : ℝ) ^ K ≤ |A| * (n : ℝ) ^ K :=
          mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
        have hA2 : |A| * (n : ℝ) ^ K * ((n : ℝ) + 1) ≤ |A| * (n : ℝ) ^ K * (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hn1 (by positivity)
        have hA3 : A * (n : ℝ) ^ K * ((n : ℝ) + 1) ≤ |A| * (n : ℝ) ^ K * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hA1 (by positivity)
        exact hA3.trans hA2
    _ = (2 * |A|) * (n : ℝ) ^ (K + 1) := by rw [pow_succ]; ring
    _ ≤ C * (n : ℝ) ^ (K + 1) :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right 1 _)) (by positivity)
    _ ≤ (2 : ℝ) ^ n := h2

/-- Elementary log comparison (`app_pool_lower.tex` L197, L280):
    whenever `2 ≤ d`, `0 < δ ≤ 1 / 3`, `s = min n L`, and EITHER `d = n` OR `(d : ℝ)^2 ≥ L / 192`
    (satisfied by BOTH Prop. K.2 `d = min n ⌊L/96⌋` and App. K.6 `d = min n q`),
    we have `(1 / 5) * log(s / δ) ≤ log(d / δ)`. -/
lemma log_d_div_delta_ge {n d : ℕ} {L δ : ℝ}
    (hd2 : 2 ≤ d) (hL : 192 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (hd_cond : d = n ∨ L / 192 ≤ (d : ℝ) ^ 2) :
    (1 / 5 : ℝ) * Real.log (min (n : ℝ) L / δ) ≤ Real.log ((d : ℝ) / δ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hdd_ge6 : (6 : ℝ) ≤ (d : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]; linarith
  rcases hd_cond with rfl | hd_sq
  · have hs_le : min (d : ℝ) L / δ ≤ (d : ℝ) / δ :=
      div_le_div_of_nonneg_right (min_le_left _ _) hδ0.le
    have hs_pos : 0 < min (d : ℝ) L / δ := div_pos (lt_min hd_pos (by linarith)) hδ0
    have hlog_le : Real.log (min (d : ℝ) L / δ) ≤ Real.log ((d : ℝ) / δ) :=
      Real.log_le_log hs_pos hs_le
    have hlog_nn : 0 ≤ Real.log ((d : ℝ) / δ) := Real.log_nonneg (by linarith)
    linarith
  · have hs_le_L : min (n : ℝ) L ≤ L := min_le_right _ _
    have hpow : min (n : ℝ) L / δ ≤ ((d : ℝ) / δ) ^ 5 := by
      have h1 : min (n : ℝ) L / δ ≤ 192 * (d : ℝ) ^ 2 / δ :=
        div_le_div_of_nonneg_right (by linarith) hδ0.le
      have h2 : (192 : ℝ) * (d : ℝ) ^ 2 / δ ≤ 64 * ((d : ℝ) / δ) ^ 2 := by
        have h3 : (3 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
        have h4 : (192 : ℝ) * (d : ℝ) ^ 2 / δ = 64 * ((d : ℝ) ^ 2 / δ) * 3 := by ring
        rw [h4]
        calc 64 * ((d : ℝ) ^ 2 / δ) * 3
            ≤ 64 * ((d : ℝ) ^ 2 / δ) * (1 / δ) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = 64 * ((d : ℝ) / δ) ^ 2 := by ring
      have h3 : (64 : ℝ) ≤ ((d : ℝ) / δ) ^ 3 := by
        calc (64 : ℝ) ≤ 6 ^ 3 := by norm_num
          _ ≤ ((d : ℝ) / δ) ^ 3 := pow_le_pow_left₀ (by norm_num) hdd_ge6 3
      calc min (n : ℝ) L / δ
          ≤ 64 * ((d : ℝ) / δ) ^ 2 := h1.trans h2
        _ ≤ ((d : ℝ) / δ) ^ 3 * ((d : ℝ) / δ) ^ 2 :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = ((d : ℝ) / δ) ^ 5 := by ring
    by_cases hs_pos : 0 < min (n : ℝ) L / δ
    · have hlog := Real.log_le_log hs_pos hpow
      rw [Real.log_pow] at hlog
      push_cast at hlog
      linarith
    · have hlog_le0 : Real.log (min (n : ℝ) L / δ) ≤ 0 := by
        have hle0 : min (n : ℝ) L / δ ≤ 0 := not_lt.mp hs_pos
        have hge0 : 0 ≤ min (n : ℝ) L / δ :=
          div_nonneg (le_min (Nat.cast_nonneg n) (by linarith)) hδ0.le
        rw [le_antisymm hle0 hge0, Real.log_zero]
      have hlog_nn : 0 ≤ Real.log ((d : ℝ) / δ) := Real.log_nonneg (by linarith)
      linarith

/-- Binary KL lower bound for our deletion & maximizer-change regimes:
    if `3 / 5 ≤ p ≤ 1`, `0 < q ≤ 5 * δ / (4 * k)` with `1 ≤ k`, `0 < δ ≤ 1 / 3`, then
    `(1 / 252) * Real.log (k / δ) ≤ binaryKL p q`. -/
lemma binaryKL_pool_ge {p q δ k : ℝ}
    (hp1 : p ≤ 1) (hp : 3 / 5 ≤ p) (hq0 : 0 < q) (hk1 : 1 ≤ k)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) (hq : q ≤ 5 * δ / (4 * k)) :
    (1 / 252 : ℝ) * Real.log (k / δ) ≤ binaryKL p q := by
  have hk_pos : 0 < k := by linarith
  have hq_le : q ≤ 5 / 12 := by
    calc q ≤ 5 * δ / (4 * k) := hq
      _ ≤ 5 * (1 / 3) / (4 * 1) := by
          have h1 : 5 * δ ≤ 5 * (1 / 3) := by linarith
          have h2 : (4 : ℝ) * 1 ≤ 4 * k := by linarith
          exact div_le_div₀ (by norm_num) h1 (by norm_num) h2
      _ = 5 / 12 := by norm_num
  have hq1 : q < 1 := by linarith
  have hgap := binaryKL_ge_gap (by linarith : 0 ≤ p) hp1 hq0 hq1 (by linarith : 1 / 6 ≤ p - q)
  have hlog : (1 / 2 : ℝ) * Real.log (k / δ) ≤ Real.log (1 / q) := by
    have hkd : (3 : ℝ) ≤ k / δ := by rw [le_div_iff₀ hδ0]; linarith
    have h1q : 4 * k / (5 * δ) ≤ 1 / q := by
      rw [div_le_div_iff₀ (by positivity) hq0, one_mul]
      have := (le_div_iff₀ (by positivity : 0 < 4 * k)).mp hq
      linarith
    have hsq : k / δ ≤ (1 / q) ^ 2 := by
      have h1 : (4 * k / (5 * δ)) ^ 2 = (16 / 25 : ℝ) * (k / δ) * (k / δ) := by ring
      calc k / δ ≤ (16 / 25 : ℝ) * 3 * (k / δ) := by linarith
        _ ≤ (16 / 25 : ℝ) * (k / δ) * (k / δ) := by
            have : (16 / 25 : ℝ) * 3 ≤ (16 / 25 : ℝ) * (k / δ) := by linarith
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = (4 * k / (5 * δ)) ^ 2 := h1.symm
        _ ≤ (1 / q) ^ 2 := pow_le_pow_left₀ (by positivity) h1q 2
    have hle := Real.log_le_log (div_pos hk_pos hδ0) hsq
    rw [Real.log_pow] at hle
    push_cast at hle
    linarith
  linarith

private lemma unrestricted_second_moment_le {n m₀ : ℕ} {Out : Type} [Fintype Out]
    (ρ_a ρ_aj : MState (HalfFilled n)) (Jop : HermitianMat (HalfFilled n) ℂ) {u : ℝ}
    (hu_pos : 0 < u) (hu8 : u ≤ 1 / 8)
    (hJ_norm : ‖Jop.mat‖ ≤ 2) (hJ_tr : ρ_a.exp_val Jop = 0)
    (hconj : (ρ_a.M.sqrt : Matrix _ _ ℂ) * (1 + ((2 * u : ℝ) : ℂ) • Jop.mat) * (ρ_a.M.sqrt : Matrix _ _ ℂ) = ρ_aj.m)
    (hρ_a_norm : ‖ρ_a.m‖ ≤ 2 / (Fintype.card (HalfFilled n) : ℝ))
    (hm₀D : 25 * (m₀ : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ≤ 1 / 10)
    (hz_ge : 1 / 2 ≤ symPartition m₀ ρ_aj / symPartition m₀ ρ_a)
    (Λ : POVM (Fin (Fintype.card Out)) (Fin m₀ → HalfFilled n)) :
    let ω := symState m₀ ρ_a
    let p_a := Λ.measure ω
    let q_aj := Λ.measure (symState m₀ ρ_aj)
    (∑ y : Fin (Fintype.card Out), if (p_a y : ℝ) = 0 then 0 else (q_aj y : ℝ) ^ 2 / (p_a y : ℝ)) ≤
      8 * (1 + 16 * u ^ 2) ^ m₀ := by
  intro ω p_a q_aj
  set D : ℝ := (Fintype.card (HalfFilled n) : ℝ)
  set z : ℝ := symPartition m₀ ρ_aj / symPartition m₀ ρ_a
  have hz_pos : 0 < z := by linarith
  have hle_T : (∑ y : Fin (Fintype.card Out), if (p_a y : ℝ) = 0 then 0 else (q_aj y : ℝ) ^ 2 / (p_a y : ℝ)) ≤
      z⁻¹ ^ 2 * ω.exp_val ((tensorPerturbHerm m₀ Jop (2 * u)) ^ 2) := by
    have havg : probExpect p_a (fun y =>
        if hp : 0 < ω.exp_val (Λ.mats y) then
          (outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val ((tensorPerturbHerm m₀ Jop (2 * u)) ^ 2)
        else 0) = ω.exp_val ((tensorPerturbHerm m₀ Jop (2 * u)) ^ 2) := by
      simpa [p_a] using outcomeState_avg_exp_val ω Λ ((tensorPerturbHerm m₀ Jop (2 * u)) ^ 2)
    rw [← havg, probExpect, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have hp_eq : (p_a y : ℝ) = ω.exp_val (Λ.mats y) := real_inner_comm _ _
    have hq_eq : (q_aj y : ℝ) = (symState m₀ ρ_aj).exp_val (Λ.mats y) := real_inner_comm _ _
    by_cases hp0 : (p_a y : ℝ) = 0
    · rw [ite_eq_left hp0, hp0, zero_mul, mul_zero]
    · rw [ite_eq_right hp0]
      have hp_pos : 0 < ω.exp_val (Λ.mats y) := by
        rw [← hp_eq]; exact lt_of_le_of_ne (prob_nonneg p_a y) (Ne.symm hp0)
      rw [dite_eq_left hp_pos]
      have hrat := (sym_likelihood_ratio m₀ ρ_a ρ_aj Jop (2 * u) hconj).2.2 (Λ.mats y) (Λ.nonneg y) hp_pos
      rw [← hp_eq, ← hq_eq] at hrat
      have hq_sq : (q_aj y : ℝ) ^ 2 / (p_a y : ℝ) =
          (p_a y : ℝ) * ((q_aj y : ℝ) / (p_a y : ℝ)) ^ 2 := by
        field_simp [hp0]
      rw [hq_sq, hrat, div_eq_mul_inv, mul_pow]
      have hms := mstate_exp_val_sq_le (outcomeState ω (Λ.mats y) (Λ.nonneg y) hp_pos)
        (tensorPerturbHerm m₀ Jop (2 * u))
      have hmul : (outcomeState ω (Λ.mats y) (Λ.nonneg y) hp_pos).exp_val (tensorPerturbHerm m₀ Jop (2 * u)) ^ 2 *
            z⁻¹ ^ 2 ≤
          (outcomeState ω (Λ.mats y) (Λ.nonneg y) hp_pos).exp_val ((tensorPerturbHerm m₀ Jop (2 * u)) ^ 2) *
            z⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_right hms (sq_nonneg _)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (prob_nonneg p_a y)
      linarith
  have hhs := sym_hs_moment m₀ ρ_a Jop ((2 * u : ℝ) : ℂ) hJ_tr hJ_norm (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith)
  have hT_eq : ω.exp_val ((tensorPerturbHerm m₀ Jop (2 * u)) ^ 2) =
      ((symState m₀ ρ_a).m * ((tensorPerturb m₀ Jop ((2 * u : ℝ) : ℂ))ᴴ *
        tensorPerturb m₀ Jop ((2 * u : ℝ) : ℂ))).trace.re := by
    change (ω.m * ((tensorPerturbHerm m₀ Jop (2 * u)) ^ 2).mat).trace.re = _
    congr 2; rw [HermitianMat.mat_pow, sq]
    have hH : (tensorPerturb m₀ Jop ((2 * u : ℝ) : ℂ))ᴴ = tensorPerturb m₀ Jop ((2 * u : ℝ) : ℂ) :=
      (tensorPerturbHerm m₀ Jop (2 * u)).H.eq
    change (symState m₀ ρ_a).m *
      (tensorPerturb m₀ Jop ((2 * u : ℝ) : ℂ) * tensorPerturb m₀ Jop ((2 * u : ℝ) : ℂ)) = _
    rw [hH]
  rw [hT_eq] at hle_T
  have hw_norm : ‖((2 * u : ℝ) : ℂ)‖ ^ 2 = 4 * u ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; ring
  rw [hw_norm] at hhs
  have hexp_le2 : Real.exp (25 * (m₀ : ℝ) ^ 2 * ‖ρ_a.m‖ / 2) ≤ 2 := by
    have harg : 25 * (m₀ : ℝ) ^ 2 * ‖ρ_a.m‖ / 2 ≤ 1 / 10 := by
      calc 25 * (m₀ : ℝ) ^ 2 * ‖ρ_a.m‖ / 2
          ≤ 25 * (m₀ : ℝ) ^ 2 * (2 / D) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_a_norm (by positivity)) (by norm_num)
        _ = 25 * (m₀ : ℝ) ^ 2 / D := by ring
        _ ≤ 1 / 10 := hm₀D
    have h1 : Real.exp (25 * (m₀ : ℝ) ^ 2 * ‖ρ_a.m‖ / 2) ≤ Real.exp (1 / 10) := Real.exp_le_exp.mpr harg
    have hneg := Real.add_one_le_exp (-(1 / 10 : ℝ))
    rw [Real.exp_neg] at hneg
    have h2 : Real.exp (1 / 10) ≤ 10 / 9 := by
      have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos (1 / 10 : ℝ)).le
      rw [mul_inv_cancel₀ (Real.exp_pos (1 / 10 : ℝ)).ne'] at hmul
      linarith
    linarith
  have hzinv : z⁻¹ ^ 2 ≤ 4 := by
    have h1 : z⁻¹ ≤ 2 := by rw [inv_le_comm₀ hz_pos (by norm_num)]; linarith
    nlinarith only [h1, inv_nonneg.mpr hz_pos.le]
  have hhs2 : ((symState m₀ ρ_a).m * ((tensorPerturb m₀ Jop ((2 * u : ℝ) : ℂ))ᴴ *
      tensorPerturb m₀ Jop ((2 * u : ℝ) : ℂ))).trace.re ≤ 2 * (1 + 16 * u ^ 2) ^ m₀ := by
    calc _ ≤ (1 + 4 * (4 * u ^ 2)) ^ m₀ * Real.exp (25 * (m₀ : ℝ) ^ 2 * ‖ρ_a.m‖ / 2) := hhs
      _ ≤ (1 + 16 * u ^ 2) ^ m₀ * 2 := by
          rw [show 1 + 4 * (4 * u ^ 2) = 1 + 16 * u ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left hexp_le2 (by positivity)
      _ = 2 * (1 + 16 * u ^ 2) ^ m₀ := by ring
  calc _ ≤ z⁻¹ ^ 2 * _ := hle_T
    _ ≤ 4 * (2 * (1 + 16 * u ^ 2) ^ m₀) :=
        mul_le_mul hzinv hhs2 (mstate_trace_conjTranspose_mul_nonneg _ _) (by norm_num)
    _ = 8 * (1 + 16 * u ^ 2) ^ m₀ := by ring

private lemma unrestricted_pool_lb_finish {n m₀ : ℕ}
    (hn : 60 ≤ n) {L δ u N J_card : ℝ}
    (hL : 192 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (hu_pos : 0 < u) (hu_hi : u ≤ 96 / L) (hu8 : u ≤ 1 / 8)
    (hN_nn : 0 ≤ N) (hm₀ : m₀ = max 1 (Nat.ceil (24 * N)))
    (hJ_card : (n : ℝ) ^ 3 / 128 ≤ J_card) (hJ_pos : 0 < J_card)
    (hmain : (9 / 25 : ℝ) ≤ (10 * δ / J_card) * Real.exp (16 * (m₀ : ℝ) * u ^ 2)) :
    1 / 24 ≤ N ∧ (1 / 7100000 : ℝ) * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N := by
  have hn60 : (60 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : (60 : ℝ) * 60 ≤ (n : ℝ) ^ 2 := by nlinarith only [hn60]
  have hnd_le : (n : ℝ) / δ ≤ Real.exp (16 * (m₀ : ℝ) * u ^ 2) := by
    have h1 : (9 / 250 : ℝ) * J_card / δ ≤ Real.exp (16 * (m₀ : ℝ) * u ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hmain (show (0 : ℝ) ≤ J_card / (10 * δ) by positivity)
      have hrew : J_card / (10 * δ) * (10 * δ / J_card * Real.exp (16 * (m₀ : ℝ) * u ^ 2)) =
          Real.exp (16 * (m₀ : ℝ) * u ^ 2) := by field_simp [hJ_pos.ne', hδ0.ne']
      have hcoef : J_card / (10 * δ) * (9 / 25 : ℝ) = (9 / 250 : ℝ) * J_card / δ := by ring
      rw [hrew, hcoef] at hmul
      exact hmul
    have h2 : (n : ℝ) / δ ≤ (9 / 250 : ℝ) * J_card / δ := by
      apply div_le_div_of_nonneg_right _ hδ0.le
      have hn3 : (60 : ℝ) * 60 * (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith only [hn60, hn2]
      calc (n : ℝ) ≤ (9 / 32000 : ℝ) * (n : ℝ) ^ 3 := by linarith only [hn3, hn60]
        _ = (9 / 250 : ℝ) * ((n : ℝ) ^ 3 / 128) := by ring
        _ ≤ (9 / 250 : ℝ) * J_card := mul_le_mul_of_nonneg_left hJ_card (by norm_num)
    exact h2.trans h1
  have hlog : Real.log ((n : ℝ) / δ) ≤ 16 * (m₀ : ℝ) * u ^ 2 := by
    have h := Real.log_le_log (div_pos (by linarith only [hn60]) hδ0) hnd_le
    rwa [Real.log_exp] at h
  have hN_ge : 1 / 24 ≤ N := by
    by_contra hlt; push Not at hlt
    have hm1 : m₀ = 1 := by
      rw [hm₀]
      have hc : Nat.ceil (24 * N) ≤ 1 := Nat.ceil_le.mpr (by push_cast; linarith only [hlt])
      omega
    rw [hm1, Nat.cast_one, mul_one] at hlog
    have hnd_big : Real.exp 1 ≤ (n : ℝ) / δ := by
      have h180 : (180 : ℝ) ≤ (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; linarith only [hn60, hδ1]
      have he3 : Real.exp 1 ≤ 3 := real_exp_one_le_three
      linarith only [h180, he3]
    have hlog1 : 1 ≤ Real.log ((n : ℝ) / δ) := by
      have := Real.log_le_log (Real.exp_pos 1) hnd_big
      rwa [Real.log_exp] at this
    nlinarith only [hlog, hlog1, hu_pos, hu8]
  have hm₀_le : (m₀ : ℝ) ≤ 48 * N := by
    rw [hm₀]
    have h1 : 1 ≤ Nat.ceil (24 * N) := by
      have : (1 : ℝ) ≤ 24 * N := by linarith only [hN_ge]
      exact Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := (Nat.ceil_eq_zero.mp h0); linarith only [this, hN_ge])
    rw [max_eq_right h1]
    have hceil : (Nat.ceil (24 * N) : ℝ) < 24 * N + 1 := Nat.ceil_lt_add_one (by linarith only [hN_nn])
    linarith only [hceil, hN_ge]
  have hu_sq : u ^ 2 ≤ 9216 / L ^ 2 := by
    calc u ^ 2 ≤ (96 / L) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_hi 2
      _ = 9216 / L ^ 2 := by ring
  have h1 : Real.log ((n : ℝ) / δ) ≤ 768 * N * (9216 / L ^ 2) := by
    calc Real.log ((n : ℝ) / δ) ≤ 16 * (m₀ : ℝ) * u ^ 2 := hlog
      _ ≤ 16 * (48 * N) * (9216 / L ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm₀_le (by norm_num)) hu_sq (sq_nonneg u) (by positivity)
      _ = 768 * N * (9216 / L ^ 2) := by ring
  have hL2_pos : 0 < L ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left h1 hL2_pos.le
  rw [show L ^ 2 * (768 * N * (9216 / L ^ 2)) = 7077888 * N by field_simp [hL2_pos.ne']; ring] at hmul
  exact ⟨hN_ge, by linarith only [hmul, hN_nn]⟩

private lemma unrestricted_pool_lb_core {n m₀ : ℕ} {Out : Type} [Fintype Out]
    (heven : Even n) (hn : 60 ≤ n)
    {L δ u N : ℝ} (hL : 192 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (hu_lo : 24 / L ≤ u) (hu_hi : u ≤ 96 / L) (hu8 : u ≤ 1 / 8)
    (hN_nn : 0 ≤ N) (hm₀ : m₀ = max 1 (Nat.ceil (24 * N)))
    (hm₀D : 25 * (m₀ : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ≤ 1 / 10)
    (Λ : POVM (Fin (Fintype.card Out)) (Fin m₀ → HalfFilled n))
    (a : StarDouble n)
    (E : StarDouble n → Fin (Fintype.card Out) → Prop) [∀ j, DecidablePred (E j)]
    (hdisj : ∀ y, ∀ j₁ j₂ : StarDouble n, E j₁ y → E j₂ y → j₁ = j₂)
    (hWa : ∑ s : StarDouble n, |singleWeight a u s| < 1)
    (hWaj : ∀ j : StarDouble n, ∑ s : StarDouble n, |addWeight (singleWeight a u) j (2 * u) s| < 1)
    (hbad_a : probEvent (Λ.measure (symState m₀ (perturbState n (singleWeight a u) hWa (card_halfFilled_pos n))))
      (fun y => ∃ j : StarDouble n, j ≠ a ∧ E j y) ≤ 5 * δ / 4)
    (hsucc_j : ∀ j : StarDouble n, j ≠ a →
      3 / 5 ≤ probEvent
        (Λ.measure (symState m₀ (perturbState n (addWeight (singleWeight a u) j (2 * u)) (hWaj j) (card_halfFilled_pos n))))
        (E j)) :
    1 / 24 ≤ N ∧ (1 / 7100000 : ℝ) * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N := by
  set D : ℝ := (Fintype.card (HalfFilled n) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (card_halfFilled_pos n)
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
  let ρ_a := perturbState n (singleWeight a u) hWa (card_halfFilled_pos n)
  let ω := symState m₀ ρ_a
  let p_a := Λ.measure ω
  -- Pigeonhole over `j ≠ a`: since `E j` are pairwise disjoint, `∑_{j ≠ a} p_a(E j) ≤ 5 δ / 4`!
  let J : Finset (StarDouble n) := Finset.univ.erase a
  have hr_bounds := card_starDouble_bounds heven (by omega : 8 ≤ n)
  have hJ_card : (n : ℝ) ^ 3 / 128 ≤ (J.card : ℝ) := by
    have hcard : J.card = Fintype.card (StarDouble n) - 1 := by
      simp [J, Finset.card_erase_of_mem]
    have hge2 : 2 ≤ Fintype.card (StarDouble n) := hr_bounds.1
    have hcast : (J.card : ℝ) = (Fintype.card (StarDouble n) : ℝ) - 1 := by
      rw [hcard, Nat.cast_sub (by omega : 1 ≤ Fintype.card (StarDouble n)), Nat.cast_one]
    rw [hcast]
    have hn3 : (128 : ℝ) ≤ (n : ℝ) ^ 3 := by
      have hn60 : (60 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn2 : (60 : ℝ) * 60 ≤ (n : ℝ) ^ 2 := by nlinarith only [hn60]
      nlinarith only [hn60, hn2]
    linarith [hr_bounds.2.1]
  have hJ_pos : (0 : ℝ) < (J.card : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) ^ 3 / 128 := by positivity
    linarith
  have hJ_ne : J.Nonempty := Finset.card_pos.mp (by exact_mod_cast hJ_pos)
  have hsum_Ej : ∑ j ∈ J, probEvent p_a (E j) ≤ 5 * δ / 4 := by
    have hle : ∑ j ∈ J, probEvent p_a (E j) ≤ probEvent p_a (fun y => ∃ j : StarDouble n, j ≠ a ∧ E j y) := by
      unfold probEvent
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hex : ∃ j : StarDouble n, j ≠ a ∧ E j y
      · rw [ite_eq_left hex]
        rcases hex with ⟨j₀, hj₀ne, hj₀E⟩
        have hj₀J : j₀ ∈ J := Finset.mem_erase.mpr ⟨hj₀ne, Finset.mem_univ _⟩
        rw [Finset.sum_eq_single j₀]
        · rw [ite_eq_left hj₀E]
        · intro j _ hjj₀
          have hnot : ¬ E j y := fun h => hjj₀ (hdisj y j j₀ h hj₀E)
          rw [ite_eq_right hnot]
        · intro hc; exact absurd hj₀J hc
      · rw [ite_eq_right hex]
        have h0 : ∑ j ∈ J, (if E j y then (p_a y : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjne : j ≠ a := (Finset.mem_erase.mp hj).1
          have hnot : ¬ E j y := fun h => hex ⟨j, hjne, h⟩
          rw [ite_eq_right hnot]
        rw [h0]
    exact hle.trans hbad_a
  -- Pick `j₀ ∈ J` minimizing `probEvent p_a (E j)` so `p_a(E j₀) ≤ (5 δ / 4) / J.card`!
  obtain ⟨j₀, hj₀J, hj₀_min⟩ := Finset.exists_min_image J (fun j => probEvent p_a (E j)) hJ_ne
  have hj₀ne : j₀ ≠ a := (Finset.mem_erase.mp hj₀J).1
  have hpa_le : probEvent p_a (E j₀) ≤ (5 * δ / 4) / (J.card : ℝ) := by
    rw [le_div_iff₀ hJ_pos]
    calc probEvent p_a (E j₀) * (J.card : ℝ)
        = ∑ _j ∈ J, probEvent p_a (E j₀) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ J, probEvent p_a (E j) := Finset.sum_le_sum fun j hj => hj₀_min j hj
      _ ≤ 5 * δ / 4 := hsum_Ej
  -- Set up symmetric likelihood ratio `q = Λ.measure (symState m₀ ρ_{a, j₀})`!
  let ρ_aj := perturbState n (addWeight (singleWeight a u) j₀ (2 * u)) (hWaj j₀) (card_halfFilled_pos n)
  let q_aj := Λ.measure (symState m₀ ρ_aj)
  have hR_lo : (1 / 2 : ℝ) • (1 : HermitianMat (HalfFilled n) ℂ) ≤ perturbOp n (singleWeight a u) := by
    have hsum_w : ∑ s : StarDouble n, |singleWeight a u s| = u := singleWeight_abs_sum a hu_pos.le
    have h1 := (perturbOp_bounds n (singleWeight a u)).1
    rw [hsum_w] at h1
    have h2 : (1 / 2 : ℝ) • (1 : HermitianMat (HalfFilled n) ℂ) ≤ (1 - u) • 1 := by
      rw [← sub_nonneg, ← sub_smul]; exact smul_nonneg (by linarith) zero_le_one
    exact h2.trans h1
  have hR_pd : (perturbOp n (singleWeight a u)).mat.PosDef := perturbOp_posDef n _ hWa
  have hρR : (perturbOp n (singleWeight a u)).mat = (D : ℂ) • ρ_a.m := by
    ext x y
    simp only [ρ_a, perturbState, MState.m, HermitianMat.mat_smul, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hD_pos.ne', Complex.ofReal_one, one_mul]
  have hρ_add : ρ_aj.m = ρ_a.m + (((2 * u) / D : ℝ) : ℂ) • (starG n j₀).mat := by
    ext x y
    simp only [ρ_aj, ρ_a, perturbState, MState.m, perturbOp, addWeight,
      HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_one,
      HermitianMat.mat_finset_sum, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Complex.real_smul, smul_eq_mul]
    have hsplit : ∑ s : StarDouble n,
          (((singleWeight a u s + if s = j₀ then 2 * u else 0 : ℝ) : ℂ) * (starG n s).mat x y) =
        (∑ s : StarDouble n, ((singleWeight a u s : ℝ) : ℂ) * (starG n s).mat x y) +
          ((2 * u : ℝ) : ℂ) * (starG n j₀).mat x y := by
      simp_rw [Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro s _ hs; simp [hs]
      · simp
    rw [hsplit]; dsimp only [D]; push_cast; rw [div_eq_mul_inv]; ring
  let Jop := relPerturbOp (perturbOp n (singleWeight a u)) (starG n j₀)
  have hJ_norm : ‖Jop.mat‖ ≤ 2 := by
    have h1 := relPerturbOp_norm_le (perturbOp n (singleWeight a u)) (starG n j₀)
      (by norm_num : (0 : ℝ) < 1 / 2) hR_lo (starG_norm_le_one j₀)
    linarith [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
  have hJ_tr : ρ_a.exp_val Jop = 0 :=
    relPerturbOp_trace_zero hD_pos ρ_a (perturbOp n (singleWeight a u)) (starG n j₀)
      hρR hR_pd (starG_trace_zero j₀)
  have hconj : ρ_a.M.sqrt.mat * ((1 : Matrix _ _ ℂ) + ((2 * u : ℝ) : ℂ) • Jop.mat) * ρ_a.M.sqrt.mat = ρ_aj.m :=
    relPerturbOp_conj_eq hD_pos ρ_a ρ_aj (perturbOp n (singleWeight a u)) (starG n j₀) hρR hR_pd hρ_add
  have hρ_a_norm : ‖ρ_a.m‖ ≤ 2 / D := by
    have h1 := perturbState_opNorm_le n (singleWeight a u) hWa (card_halfFilled_pos n)
    have hsum_w : ∑ s : StarDouble n, |singleWeight a u s| = u := singleWeight_abs_sum a hu_pos.le
    rw [hsum_w] at h1
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) hD_pos.le)
  have hz_ge : 1 / 2 ≤ symPartition m₀ ρ_aj / symPartition m₀ ρ_a := by
    have hZ1 : 1 ≤ symPartition m₀ ρ_aj := (sym_cycle_count_bound m₀ ρ_aj).1
    have hZa_le : symPartition m₀ ρ_a ≤ Real.exp ((m₀ : ℝ) ^ 2 / D) := by
      have h1 := (sym_cycle_count_bound m₀ ρ_a).2.1.trans (sym_cycle_count_bound m₀ ρ_a).2.2
      exact h1.trans (Real.exp_le_exp.mpr (by
        have h2 : (m₀ : ℝ) ^ 2 * ‖ρ_a.m‖ / 2 ≤ (m₀ : ℝ) ^ 2 * (2 / D) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_a_norm (sq_nonneg _)) (by norm_num)
        linarith [show (m₀ : ℝ) ^ 2 * (2 / D) / 2 = (m₀ : ℝ) ^ 2 / D by ring]))
    have hZa_le2 : symPartition m₀ ρ_a ≤ 2 := by
      have hm₀D' : (m₀ : ℝ) ^ 2 / D ≤ 1 / 250 := by rw [mul_div_assoc] at hm₀D; linarith
      have hexp : Real.exp ((m₀ : ℝ) ^ 2 / D) ≤ 2 := by
        have hpos : 0 < 1 - (m₀ : ℝ) ^ 2 / D := by linarith
        have hneg := Real.add_one_le_exp (-((m₀ : ℝ) ^ 2 / D))
        rw [Real.exp_neg] at hneg
        have hinv : Real.exp ((m₀ : ℝ) ^ 2 / D) ≤ (1 - (m₀ : ℝ) ^ 2 / D)⁻¹ := by
          have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos ((m₀ : ℝ) ^ 2 / D)).le
          rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
          rw [← one_div, le_div_iff₀ hpos]
          linarith
        have h2 : (1 - (m₀ : ℝ) ^ 2 / D)⁻¹ ≤ 2 := by
          rw [inv_le_iff_one_le_mul₀' hpos]; linarith
        exact hinv.trans h2
      linarith
    have hZa_pos : 0 < symPartition m₀ ρ_a := by linarith [(sym_cycle_count_bound m₀ ρ_a).1]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hZa_pos]
    linarith
  set z := symPartition m₀ ρ_aj / symPartition m₀ ρ_a
  have hz_pos : 0 < z := by linarith
  -- Cauchy-Schwarz: `(3/5)^2 ≤ p_a(E j₀) * ∑_{p_a y > 0} q_aj(y)^2 / p_a(y)`!
  have hac := (symState_perturb_absCont m₀ ρ_a ρ_aj Jop hJ_norm (by rw [abs_of_pos (by positivity)]; linarith) hconj Λ).2
  have hcs : (3 / 5 : ℝ) ^ 2 ≤ probEvent p_a (E j₀) *
      ∑ y : Fin (Fintype.card Out), if (p_a y : ℝ) = 0 then 0 else (q_aj y : ℝ) ^ 2 / (p_a y : ℝ) := by
    have hq_ge : 3 / 5 ≤ ∑ y : Fin (Fintype.card Out), if E j₀ y then (q_aj y : ℝ) else 0 := by
      have h := hsucc_j j₀ hj₀ne
      unfold probEvent at h
      simpa only [Finset.sum_filter] using h
    have hrew : ∑ y : Fin (Fintype.card Out), (if E j₀ y then (q_aj y : ℝ) else 0) =
        ∑ y : Fin (Fintype.card Out),
          (if E j₀ y then Real.sqrt (p_a y : ℝ) else 0) *
          (if (p_a y : ℝ) = 0 then 0 else (q_aj y : ℝ) / Real.sqrt (p_a y : ℝ)) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hE : E j₀ y
      · rw [ite_eq_left hE, ite_eq_left hE]
        by_cases hp0 : (p_a y : ℝ) = 0
        · rw [ite_eq_left hp0, mul_zero, hac y hp0]
        · rw [ite_eq_right hp0]
          have hp_pos : 0 < (p_a y : ℝ) := lt_of_le_of_ne (prob_nonneg p_a y) (Ne.symm hp0)
          rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hp_pos).ne']
      · rw [ite_eq_right hE, ite_eq_right hE, zero_mul]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y : Fin (Fintype.card Out) => if E j₀ y then Real.sqrt (p_a y : ℝ) else 0)
      (fun y : Fin (Fintype.card Out) => if (p_a y : ℝ) = 0 then 0 else (q_aj y : ℝ) / Real.sqrt (p_a y : ℝ))
    have h1 : (∑ y : Fin (Fintype.card Out), (if E j₀ y then Real.sqrt (p_a y : ℝ) else 0) ^ 2) =
        probEvent p_a (E j₀) := by
      unfold probEvent
      simp only [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hE : E j₀ y
      · rw [ite_eq_left hE, ite_eq_left hE, Real.sq_sqrt (prob_nonneg p_a y)]
      · rw [ite_eq_right hE, ite_eq_right hE, zero_pow two_ne_zero]
    have h2 : (∑ y : Fin (Fintype.card Out),
        (if (p_a y : ℝ) = 0 then 0 else (q_aj y : ℝ) / Real.sqrt (p_a y : ℝ)) ^ 2) =
        ∑ y : Fin (Fintype.card Out), if (p_a y : ℝ) = 0 then 0 else (q_aj y : ℝ) ^ 2 / (p_a y : ℝ) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hp0 : (p_a y : ℝ) = 0
      · rw [ite_eq_left hp0, ite_eq_left hp0, zero_pow two_ne_zero]
      · rw [ite_eq_right hp0, ite_eq_right hp0, div_pow, Real.sq_sqrt (prob_nonneg p_a y)]
    rw [h1, h2, ← hrew] at hsq
    calc (3 / 5 : ℝ) ^ 2 ≤ (∑ y, if E j₀ y then (q_aj y : ℝ) else 0) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hq_ge 2
      _ ≤ _ := hsq
  -- Bound second moment `∑ q^2 / p ≤ 8 * (1 + 16 u^2)^{m₀}` via `unrestricted_second_moment_le`:
  have h2nd : (∑ y : Fin (Fintype.card Out), if (p_a y : ℝ) = 0 then 0 else (q_aj y : ℝ) ^ 2 / (p_a y : ℝ)) ≤
      8 * (1 + 16 * u ^ 2) ^ m₀ :=
    unrestricted_second_moment_le ρ_a ρ_aj Jop hu_pos hu8 hJ_norm hJ_tr hconj hρ_a_norm hm₀D hz_ge Λ
  -- Combine `hcs`, `hpa_le`, and `h2nd`: `(9 / 25) ≤ (10 δ / J.card) * exp(16 m₀ u^2)`!
  have hexp_pow : (1 + 16 * u ^ 2) ^ m₀ ≤ Real.exp (16 * (m₀ : ℝ) * u ^ 2) := by
    calc (1 + 16 * u ^ 2) ^ m₀
        ≤ (Real.exp (16 * u ^ 2)) ^ m₀ :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (16 * u ^ 2)]) m₀
      _ = Real.exp ((m₀ : ℝ) * (16 * u ^ 2)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (16 * (m₀ : ℝ) * u ^ 2) := by ring_nf
  have hmain : (9 / 25 : ℝ) ≤ (10 * δ / (J.card : ℝ)) * Real.exp (16 * (m₀ : ℝ) * u ^ 2) := by
    calc (9 / 25 : ℝ) = (3 / 5 : ℝ) ^ 2 := by norm_num
      _ ≤ probEvent p_a (E j₀) * _ := hcs
      _ ≤ ((5 * δ / 4) / (J.card : ℝ)) * (8 * (1 + 16 * u ^ 2) ^ m₀) :=
          mul_le_mul hpa_le h2nd
            (Finset.sum_nonneg fun y _ => by split_ifs; exact le_rfl; exact div_nonneg (sq_nonneg _) (prob_nonneg p_a y))
            (by positivity)
      _ = (10 * δ / (J.card : ℝ)) * (1 + 16 * u ^ 2) ^ m₀ := by ring
      _ ≤ (10 * δ / (J.card : ℝ)) * Real.exp (16 * (m₀ : ℝ) * u ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_pow (by positivity)
  exact unrestricted_pool_lb_finish hn hL hδ0 hδ1 hu_pos hu_hi hu8 hN_nn hm₀ hJ_card hJ_pos hmain

/-- **Engine 1 — Unrestricted Batch Lower Bound (`app_pool_lower.tex` L126–145):**
    For ANY batch size `B ≥ 1`, ANY `u ∈ [24 / L, 96 / L]` (`u ≤ 1 / 8`), and ANY protocol
    whose maximizer-change single-block symmetric laws satisfy `P_{a,j}(E_j) ≥ 3/5` and
    `∑_{j ≠ a} P_a(E_j) ≤ 5 δ / 4` (satisfied by BOTH list-mag and gap-select!):
    `N ≥ (1 / 7100000) * L^2 * log(n / δ)`. -/
theorem unrestricted_pool_lb {n m₀ : ℕ} {Out : Type} [Fintype Out]
    (heven : Even n) (hn : 60 ≤ n)
    {L δ u N : ℝ} (hL : 192 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (hu_lo : 24 / L ≤ u) (hu_hi : u ≤ 96 / L) (hu8 : u ≤ 1 / 8)
    (hN_nn : 0 ≤ N) (hm₀ : m₀ = max 1 (Nat.ceil (24 * N)))
    (hm₀D : 25 * (m₀ : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ≤ 1 / 10)
    (Λ : POVM (Fin (Fintype.card Out)) (Fin m₀ → HalfFilled n))
    (a : StarDouble n)
    (E : StarDouble n → Fin (Fintype.card Out) → Prop) [∀ j, DecidablePred (E j)]
    (hdisj : ∀ y, ∀ j₁ j₂ : StarDouble n, E j₁ y → E j₂ y → j₁ = j₂)
    (hWa : ∑ s : StarDouble n, |singleWeight a u s| < 1)
    (hWaj : ∀ j : StarDouble n, ∑ s : StarDouble n, |addWeight (singleWeight a u) j (2 * u) s| < 1)
    (hbad_a : probEvent (Λ.measure (symState m₀ (perturbState n (singleWeight a u) hWa (card_halfFilled_pos n))))
      (fun y => ∃ j : StarDouble n, j ≠ a ∧ E j y) ≤ 5 * δ / 4)
    (hsucc_j : ∀ j : StarDouble n, j ≠ a →
      3 / 5 ≤ probEvent
        (Λ.measure (symState m₀ (perturbState n (addWeight (singleWeight a u) j (2 * u)) (hWaj j) (card_halfFilled_pos n))))
        (E j)) :
    (1 / 7100000 : ℝ) * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N :=
  (unrestricted_pool_lb_core heven hn hL hδ0 hδ1 hu_lo hu_hi hu8 hN_nn hm₀ hm₀D Λ a E
    hdisj hWa hWaj hbad_a hsucc_j).2

/-- Helper: for `k = 0`, `Fin 0 → HalfFilled n` is a subsingleton, so every `MState` on it is equal,
    hence `klDiv (Λ.measure (symState 0 ρ₁)) (Λ.measure (symState 0 ρ₂)) = 0`! -/
lemma symState_zero_eq {d : Type*} [Fintype d] [DecidableEq d] (ρ₁ ρ₂ : MState d) :
    symState 0 ρ₁ = symState 0 ρ₂ := by
  apply MState.ext; ext x y
  have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
  have hy : y = Fin.elim0 := funext fun i => Fin.elim0 i
  subst hx hy
  have htr1 : ((symState 0 ρ₁).m Fin.elim0 Fin.elim0).re = 1 := by
    have h := (symState 0 ρ₁).tr
    change (∑ a : Fin 0 → d, (symState 0 ρ₁).m a a).re = 1 at h
    rw [Fintype.sum_unique, Subsingleton.elim default Fin.elim0] at h
    exact h
  have htr2 : ((symState 0 ρ₂).m Fin.elim0 Fin.elim0).re = 1 := by
    have h := (symState 0 ρ₂).tr
    change (∑ a : Fin 0 → d, (symState 0 ρ₂).m a a).re = 1 at h
    rw [Fintype.sum_unique, Subsingleton.elim default Fin.elim0] at h
    exact h
  have him1 : ((symState 0 ρ₁).m Fin.elim0 Fin.elim0).im = 0 := by
    have h := congrFun₂ (symState 0 ρ₁).Hermitian.eq Fin.elim0 Fin.elim0
    simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
    have := congrArg Complex.im h; simp at this; linarith
  have him2 : ((symState 0 ρ₂).m Fin.elim0 Fin.elim0).im = 0 := by
    have h := congrFun₂ (symState 0 ρ₂).Hermitian.eq Fin.elim0 Fin.elim0
    simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
    have := congrArg Complex.im h; simp at this; linarith
  change (symState 0 ρ₁).m Fin.elim0 Fin.elim0 = (symState 0 ρ₂).m Fin.elim0 Fin.elim0
  exact Complex.ext (by rw [htr1, htr2]) (by rw [him1, him2])

/-- Helper: per-step KL bound over all `k ≤ B'` (including `k = 0`) using `edge_kl_bound`! -/
lemma edge_kl_step_all_k {n B' k mOut : ℕ} (hkB : k ≤ B')
    (w : StarDouble n → ℝ) (hW : ∑ s : StarDouble n, |w s| ≤ 3 / 8)
    {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 4) (hBt : (B' : ℝ) * t ^ 2 ≤ 1 / 8)
    (hBD : 25 * (B' : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ≤ 1)
    (J_elig : Finset (StarDouble n)) (hJne : J_elig.Nonempty)
    (Λ : POVM (Fin mOut) (Fin k → HalfFilled n)) :
    let hW_lt : ∑ s : StarDouble n, |w s| < 1 := by linarith
    let ρ := perturbState n w hW_lt (card_halfFilled_pos n)
    let hW'_lt : ∀ j : StarDouble n, ∑ s : StarDouble n, |addWeight w j t s| < 1 := fun j => by
      have htri : ∑ s : StarDouble n, |addWeight w j t s| ≤ (∑ s : StarDouble n, |w s|) + t := by
        calc ∑ s : StarDouble n, |w s + if s = j then t else 0|
            ≤ ∑ s : StarDouble n, (|w s| + |if s = j then t else 0|) :=
              Finset.sum_le_sum fun s _ => abs_add_le _ _
          _ = (∑ s : StarDouble n, |w s|) + ∑ s : StarDouble n, if s = j then |t| else 0 := by
              rw [Finset.sum_add_distrib]; congr 1
              refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
          _ = (∑ s : StarDouble n, |w s|) + t := by simp [abs_of_pos ht0]
      linarith
    (∀ j ∈ J_elig, AbsCont (Λ.measure (symState k ρ))
      (Λ.measure (symState k (perturbState n (addWeight w j t) (hW'_lt j) (card_halfFilled_pos n))))) ∧
    ((J_elig.card : ℝ)⁻¹) * ∑ j ∈ J_elig,
        klDiv (Λ.measure (symState k ρ))
          (Λ.measure (symState k (perturbState n (addWeight w j t) (hW'_lt j) (card_halfFilled_pos n)))) ≤
      (435 * (B' : ℝ) * t ^ 2 * (n : ℝ) / (J_elig.card : ℝ) +
        if B' ≤ 1 then 0 else
          72 * Real.exp 9 * (B' : ℝ) * t ^ 4 +
          2304 * (B' : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2) * (k : ℝ) := by
  intro hW_lt ρ hW'_lt
  by_cases hk0 : k = 0
  · subst hk0
    have hsame : ∀ j : StarDouble n,
        symState 0 (perturbState n (addWeight w j t) (hW'_lt j) (card_halfFilled_pos n)) = symState 0 ρ :=
      fun j => symState_zero_eq _ _
    refine ⟨fun j _ => by rw [hsame j]; exact absCont_refl _, ?_⟩
    have h0 : ∑ j ∈ J_elig, klDiv (Λ.measure (symState 0 ρ))
        (Λ.measure (symState 0 (perturbState n (addWeight w j t) (hW'_lt j) (card_halfFilled_pos n)))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hsame j]
      unfold klDiv
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : (Λ.measure (symState 0 ρ) y : ℝ) = 0
      · simp [hy]
      · simp [hy]
    rw [h0, mul_zero, Nat.cast_zero, mul_zero]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hkR : (k : ℝ) ≤ (B' : ℝ) := by exact_mod_cast hkB
    have hkt : (k : ℝ) * t ^ 2 ≤ 1 / 8 := by nlinarith [sq_nonneg t]
    have hkD : 25 * (k : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ≤ 1 := by
      have hD_pos : (0 : ℝ) < Fintype.card (HalfFilled n) := Nat.cast_pos.mpr (card_halfFilled_pos n)
      have hk2 : (k : ℝ) ^ 2 ≤ (B' : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact (div_le_div_of_nonneg_right (by linarith) hD_pos.le).trans hBD
    have hkl := edge_kl_bound hk1 w hW ht0 ht hkt hkD J_elig hJne Λ
    have hac : ∀ j ∈ J_elig, AbsCont (Λ.measure (symState k ρ))
        (Λ.measure (symState k (perturbState n (addWeight w j t) (hW'_lt j) (card_halfFilled_pos n)))) := by
      intro j _
      set D : ℝ := (Fintype.card (HalfFilled n) : ℝ)
      have hD_pos : 0 < D := Nat.cast_pos.mpr (card_halfFilled_pos n)
      have hR_lo : (1 / 2 : ℝ) • (1 : HermitianMat (HalfFilled n) ℂ) ≤ perturbOp n w := by
        have h1 := (perturbOp_bounds n w).1
        have h2 : (1 / 2 : ℝ) • (1 : HermitianMat (HalfFilled n) ℂ) ≤ (1 - ∑ s, |w s|) • 1 := by
          rw [← sub_nonneg, ← sub_smul]; exact smul_nonneg (by linarith) zero_le_one
        exact h2.trans h1
      have hR_pd : (perturbOp n w).mat.PosDef := perturbOp_posDef n w hW_lt
      have hρR : (perturbOp n w).mat = (D : ℂ) • ρ.m := by
        ext x y; simp only [ρ, perturbState, MState.m, HermitianMat.mat_smul, Matrix.smul_apply,
          Complex.real_smul, smul_eq_mul]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hD_pos.ne', Complex.ofReal_one, one_mul]
      have hρ' : (perturbState n (addWeight w j t) (hW'_lt j) (card_halfFilled_pos n)).m =
          ρ.m + ((t / D : ℝ) : ℂ) • (starG n j).mat := by
        ext x y
        simp only [ρ, perturbState, MState.m, perturbOp, addWeight,
          HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_one,
          HermitianMat.mat_finset_sum, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
          Complex.real_smul, smul_eq_mul]
        have hsp : ∑ s : StarDouble n,
              (((w s + if s = j then t else 0 : ℝ) : ℂ) * (starG n s).mat x y) =
            (∑ s : StarDouble n, ((w s : ℝ) : ℂ) * (starG n s).mat x y) +
              ((t : ℝ) : ℂ) * (starG n j).mat x y := by
          simp_rw [Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
          congr 1; rw [Finset.sum_eq_single j]; simp; (intro s _ hs; simp [hs]); simp
        rw [hsp]; dsimp only [D]; push_cast; rw [div_eq_mul_inv]; ring
      let Jop := relPerturbOp (perturbOp n w) (starG n j)
      have hJ_norm : ‖Jop.mat‖ ≤ 2 := by
        have h1 := relPerturbOp_norm_le (perturbOp n w) (starG n j)
          (by norm_num : (0 : ℝ) < 1 / 2) hR_lo (starG_norm_le_one j)
        linarith [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
      have hconj := relPerturbOp_conj_eq hD_pos ρ _ (perturbOp n w) (starG n j) hρR hR_pd hρ'
      exact (symState_perturb_absCont k ρ _ Jop hJ_norm (by rw [abs_of_pos ht0]; exact ht) hconj Λ).1
    refine ⟨hac, hkl.trans ?_⟩
    have hk2 : (k : ℝ) ^ 2 ≤ (B' : ℝ) * (k : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hlin_le : 435 * (k : ℝ) ^ 2 * t ^ 2 * (n : ℝ) / (J_elig.card : ℝ) ≤
        435 * (B' : ℝ) * t ^ 2 * (n : ℝ) / (J_elig.card : ℝ) * (k : ℝ) := by
      have h1 : 435 * (k : ℝ) ^ 2 * t ^ 2 * (n : ℝ) ≤ 435 * ((B' : ℝ) * (k : ℝ)) * t ^ 2 * (n : ℝ) := by
        have hnn : 0 ≤ 435 * t ^ 2 * (n : ℝ) := by positivity
        nlinarith
      have hJ_nn : (0 : ℝ) ≤ (J_elig.card : ℝ) := Nat.cast_nonneg _
      have h2 := div_le_div_of_nonneg_right h1 hJ_nn
      linarith [show 435 * ((B' : ℝ) * (k : ℝ)) * t ^ 2 * (n : ℝ) / (J_elig.card : ℝ) =
        435 * (B' : ℝ) * t ^ 2 * (n : ℝ) / (J_elig.card : ℝ) * (k : ℝ) by ring]
    rw [add_mul]
    apply add_le_add hlin_le
    by_cases hB1 : B' ≤ 1
    · have hk_eq1 : k = 1 := by omega
      simp [hB1, hk_eq1]
    · rw [ite_eq_right hB1]
      by_cases hk_eq1 : k = 1
      · rw [ite_eq_left hk_eq1]; positivity
      · rw [ite_eq_right hk_eq1]
        have hk4 : (k : ℝ) ^ 4 ≤ (B' : ℝ) ^ 3 * (k : ℝ) := by
          have hk3 : (k : ℝ) ^ 3 ≤ (B' : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg k) hkR 3
          have := mul_le_mul_of_nonneg_right hk3 (Nat.cast_nonneg (α := ℝ) k)
          linarith [show (k : ℝ) ^ 3 * (k : ℝ) = (k : ℝ) ^ 4 by ring]
        rw [add_mul]
        apply add_le_add
        · have : 0 ≤ 72 * Real.exp 9 * t ^ 4 := by positivity
          nlinarith
        · have hD2_pos : 0 < (Fintype.card (HalfFilled n) : ℝ) ^ 2 := by
            have : (0 : ℝ) < (Fintype.card (HalfFilled n) : ℝ) := Nat.cast_pos.mpr (card_halfFilled_pos n)
            positivity
          have h1 : 2304 * (k : ℝ) ^ 4 ≤ 2304 * ((B' : ℝ) ^ 3 * (k : ℝ)) := by linarith
          have h2 := div_le_div_of_nonneg_right h1 hD2_pos.le
          linarith [show 2304 * ((B' : ℝ) ^ 3 * (k : ℝ)) / (Fintype.card (HalfFilled n) : ℝ) ^ 2 =
            2304 * (B' : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2 * (k : ℝ) by ring]

private lemma deletion_pool_lb_finish {n B m₀ d : ℕ}
    (hn : 44 ≤ n) (hB1 : 1 ≤ B) (hd_n : d ≤ n) (hd_lt_r : d < Fintype.card (StarDouble n))
    (hr_lo : (n : ℝ) ^ 3 / 64 ≤ (Fintype.card (StarDouble n) : ℝ))
    {δ u L N : ℝ} (hL : 192 ≤ L)
    (hu_pos : 0 < u) (hu_hi : u ≤ 96 / L)
    (hN_ge : 1 / 24 ≤ N) (hm₀_pos : 1 ≤ m₀) (hm₀_le : (m₀ : ℝ) ≤ 48 * N)
    (hD_abs : 2304 * ((min B m₀ : ℕ) : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ^ 2 ≤ u ^ 4)
    (hmaster :
      let B' : ℕ := min B m₀
      let rate_kl : ℝ :=
        435 * (B' : ℝ) * u ^ 2 * (n : ℝ) / ((Fintype.card (StarDouble n) - (d - 1) : ℕ) : ℝ) +
        if B' ≤ 1 then 0 else
          72 * Real.exp 9 * (B' : ℝ) * u ^ 4 +
          2304 * (B' : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2
      (1 / 1260 : ℝ) * Real.log (min (n : ℝ) L / δ) ≤ rate_kl * (m₀ : ℝ)) :
    let s := min (n : ℝ) L
    (B = 1 → (1 / (10 ^ 14 : ℝ)) * (n : ℝ) ^ 2 * L ^ 2 * Real.log (s / δ) ≤ N) ∧
    (2 ≤ B → (1 / (10 ^ 19 : ℝ)) * s ^ 2 * L ^ 2 * Real.log (s / δ) / (B : ℝ) ≤ N) := by
  intro s
  set B' : ℕ := min B m₀
  set rate_kl : ℝ :=
    435 * (B' : ℝ) * u ^ 2 * (n : ℝ) / ((Fintype.card (StarDouble n) - (d - 1) : ℕ) : ℝ) +
    if B' ≤ 1 then 0 else
      72 * Real.exp 9 * (B' : ℝ) * u ^ 4 +
      2304 * (B' : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2
  have hJ_lb : (n : ℝ) ^ 3 / 128 ≤ ((Fintype.card (StarDouble n) - (d - 1) : ℕ) : ℝ) := by
    have hcast : ((Fintype.card (StarDouble n) - (d - 1) : ℕ) : ℝ) =
        (Fintype.card (StarDouble n) : ℝ) - ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : d - 1 ≤ Fintype.card (StarDouble n))]
    rw [hcast]
    have hd_le_n : ((d - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : d - 1 ≤ n)
    have hn44 : (44 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : (44 : ℝ) * 44 ≤ (n : ℝ) ^ 2 := by nlinarith only [hn44]
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 3 / 128 := by nlinarith only [hn44, hn2]
    linarith only [hr_lo, hd_le_n, h1]
  have hu2_le : u ^ 2 ≤ 9216 / L ^ 2 := by
    calc u ^ 2 ≤ (96 / L) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_hi 2
      _ = 9216 / L ^ 2 := by ring
  have hN0 : 0 ≤ N := by linarith only [hN_ge]
  constructor
  · intro hB_eq1
    have hB'1 : B' = 1 := by
      change min B m₀ = 1; rw [hB_eq1]; exact min_eq_left hm₀_pos
    have hrate_le : rate_kl ≤ 55680 * (9216 / L ^ 2) / (n : ℝ) ^ 2 := by
      have h1 : rate_kl = 435 * (1 : ℝ) * u ^ 2 * (n : ℝ) / ((Fintype.card (StarDouble n) - (d - 1) : ℕ) : ℝ) := by
        simp [rate_kl, hB'1]
      rw [h1, mul_one]
      calc 435 * u ^ 2 * (n : ℝ) / ((Fintype.card (StarDouble n) - (d - 1) : ℕ) : ℝ)
          ≤ 435 * u ^ 2 * (n : ℝ) / ((n : ℝ) ^ 3 / 128) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hJ_lb
        _ = 55680 * u ^ 2 / (n : ℝ) ^ 2 := by
            have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            field_simp [hn_ne]; ring
        _ ≤ 55680 * (9216 / L ^ 2) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu2_le (by norm_num)) (by positivity)
    have hbound : (1 / 1260 : ℝ) * Real.log (s / δ) ≤
        (55680 * (9216 / L ^ 2) / (n : ℝ) ^ 2) * (48 * N) :=
      hmaster.trans (mul_le_mul hrate_le hm₀_le (Nat.cast_nonneg m₀) (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hbound (show (0 : ℝ) ≤ (n : ℝ) ^ 2 * L ^ 2 by positivity)
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hL_ne : L ≠ 0 := by linarith only [hL]
    rw [show (n : ℝ) ^ 2 * L ^ 2 * (55680 * (9216 / L ^ 2) / (n : ℝ) ^ 2 * (48 * N)) =
        24631050240 * N by field_simp [hn_ne, hL_ne]; ring] at hmul
    have hrew : (1 / (10 ^ 14 : ℝ)) * (n : ℝ) ^ 2 * L ^ 2 * Real.log (s / δ) =
        ((1260 : ℝ) / 10 ^ 14) * ((n : ℝ) ^ 2 * L ^ 2 * ((1 / 1260 : ℝ) * Real.log (s / δ))) := by ring
    have hcoef : ((1260 : ℝ) / 10 ^ 14) * (24631050240 * N) ≤ N := by nlinarith only [hN0]
    nlinarith only [hmul, hrew, hcoef]
  · intro hB2
    have hB'_le : (B' : ℝ) ≤ (B : ℝ) := by exact_mod_cast (min_le_left B m₀)
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have he9 : Real.exp 9 ≤ 20000 := by
      have he1 : Real.exp 1 ≤ 3 := real_exp_one_le_three
      have h9 : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h9]
      calc (Real.exp 1) ^ 9 ≤ (3 : ℝ) ^ 9 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 9
        _ ≤ 20000 := by norm_num
    have hlin_term : 435 * (B' : ℝ) * u ^ 2 * (n : ℝ) / ((Fintype.card (StarDouble n) - (d - 1) : ℕ) : ℝ) ≤
        (B : ℝ) * (55680 * u ^ 2 / (n : ℝ) ^ 2) := by
      calc 435 * (B' : ℝ) * u ^ 2 * (n : ℝ) / ((Fintype.card (StarDouble n) - (d - 1) : ℕ) : ℝ)
          ≤ 435 * (B' : ℝ) * u ^ 2 * (n : ℝ) / ((n : ℝ) ^ 3 / 128) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hJ_lb
        _ = (B' : ℝ) * (55680 * u ^ 2 / (n : ℝ) ^ 2) := by
            have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            field_simp [hn_ne]; ring
        _ ≤ (B : ℝ) * (55680 * u ^ 2 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hB'_le (by positivity)
    have hquad_term : (if B' ≤ 1 then (0 : ℝ) else
        72 * Real.exp 9 * (B' : ℝ) * u ^ 4 + 2304 * (B' : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2) ≤
        (B : ℝ) * (1440001 * u ^ 4) := by
      by_cases hB'1 : B' ≤ 1
      · rw [ite_eq_left hB'1]; positivity
      · rw [ite_eq_right hB'1]
        have hD_term : 2304 * (B' : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2 ≤ (B' : ℝ) * u ^ 4 := by
          have := mul_le_mul_of_nonneg_left hD_abs (Nat.cast_nonneg (α := ℝ) B')
          have hrew : (B' : ℝ) * (2304 * (B' : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ^ 2) =
              2304 * (B' : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2 := by ring
          linarith only [this, hrew]
        have h1 : 72 * Real.exp 9 * (B' : ℝ) * u ^ 4 ≤ 1440000 * (B' : ℝ) * u ^ 4 := by
          have hnn : 0 ≤ (B' : ℝ) * u ^ 4 := by positivity
          nlinarith only [he9, hnn]
        calc 72 * Real.exp 9 * (B' : ℝ) * u ^ 4 + 2304 * (B' : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2
            ≤ (B' : ℝ) * (1440001 * u ^ 4) := by linarith only [h1, hD_term]
          _ ≤ (B : ℝ) * (1440001 * u ^ 4) := mul_le_mul_of_nonneg_right hB'_le (by positivity)
    have hs_pos : 0 < s := lt_min (by exact_mod_cast (by omega : 0 < n)) (by linarith only [hL])
    have hu4_le : u ^ 4 ≤ (9216 ^ 2 : ℝ) / L ^ 4 := by
      have h1 := pow_le_pow_left₀ (sq_nonneg u) hu2_le 2
      simpa [← pow_mul, div_pow] using h1
    have hinv_n : 1 / (n : ℝ) ^ 2 ≤ 1 / s ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hs_pos)
        (pow_le_pow_left₀ hs_pos.le (min_le_left _ _) 2)
    have hinv_L : 1 / L ^ 2 ≤ 1 / s ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hs_pos)
        (pow_le_pow_left₀ hs_pos.le (min_le_right _ _) 2)
    have hrate_le : rate_kl ≤ (B : ℝ) * (123 * (10 ^ 12 : ℝ)) / (s ^ 2 * L ^ 2) := by
      have hterm1 : 55680 * u ^ 2 / (n : ℝ) ^ 2 ≤ 55680 * 9216 / (s ^ 2 * L ^ 2) := by
        calc 55680 * u ^ 2 / (n : ℝ) ^ 2
            = 55680 * u ^ 2 * (1 / (n : ℝ) ^ 2) := by ring
          _ ≤ 55680 * (9216 / L ^ 2) * (1 / s ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hu2_le (by norm_num)) hinv_n (by positivity) (by positivity)
          _ = 55680 * 9216 / (s ^ 2 * L ^ 2) := by ring
      have hterm2 : 1440001 * u ^ 4 ≤ 1440001 * (9216 ^ 2 : ℝ) / (s ^ 2 * L ^ 2) := by
        calc 1440001 * u ^ 4
            ≤ 1440001 * ((9216 ^ 2 : ℝ) / L ^ 4) := mul_le_mul_of_nonneg_left hu4_le (by norm_num)
          _ = 1440001 * (9216 ^ 2 : ℝ) / L ^ 2 * (1 / L ^ 2) := by ring
          _ ≤ 1440001 * (9216 ^ 2 : ℝ) / L ^ 2 * (1 / s ^ 2) :=
              mul_le_mul_of_nonneg_left hinv_L (by positivity)
          _ = 1440001 * (9216 ^ 2 : ℝ) / (s ^ 2 * L ^ 2) := by ring
      have hsum : 55680 * u ^ 2 / (n : ℝ) ^ 2 + 1440001 * u ^ 4 ≤
          (123 * (10 ^ 12 : ℝ)) / (s ^ 2 * L ^ 2) := by
        calc _ ≤ (55680 * 9216 + 1440001 * (9216 ^ 2 : ℝ)) / (s ^ 2 * L ^ 2) := by
              rw [add_div]; exact add_le_add hterm1 hterm2
          _ ≤ (123 * (10 ^ 12 : ℝ)) / (s ^ 2 * L ^ 2) :=
              div_le_div_of_nonneg_right (by norm_num) (by positivity)
      calc rate_kl ≤ (B : ℝ) * (55680 * u ^ 2 / (n : ℝ) ^ 2) + (B : ℝ) * (1440001 * u ^ 4) :=
            add_le_add hlin_term hquad_term
        _ = (B : ℝ) * (55680 * u ^ 2 / (n : ℝ) ^ 2 + 1440001 * u ^ 4) := by ring
        _ ≤ (B : ℝ) * ((123 * (10 ^ 12 : ℝ)) / (s ^ 2 * L ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum hB_pos.le
        _ = (B : ℝ) * (123 * (10 ^ 12 : ℝ)) / (s ^ 2 * L ^ 2) := by ring
    have hbound : (1 / 1260 : ℝ) * Real.log (s / δ) ≤
        ((B : ℝ) * (123 * (10 ^ 12 : ℝ)) / (s ^ 2 * L ^ 2)) * (48 * N) :=
      hmaster.trans (mul_le_mul hrate_le hm₀_le (Nat.cast_nonneg m₀) (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hbound (show (0 : ℝ) ≤ s ^ 2 * L ^ 2 / (B : ℝ) by positivity)
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hL_ne : L ≠ 0 := by linarith only [hL]
    have hB_ne : (B : ℝ) ≠ 0 := hB_pos.ne'
    rw [show s ^ 2 * L ^ 2 / (B : ℝ) * ((B : ℝ) * (123 * (10 ^ 12 : ℝ)) / (s ^ 2 * L ^ 2) * (48 * N)) =
        (5904 * (10 ^ 12 : ℝ)) * N by field_simp [hs_ne, hL_ne, hB_ne]; ring] at hmul
    have hrew : s ^ 2 * L ^ 2 / (B : ℝ) * ((1 / 1260 : ℝ) * Real.log (s / δ)) =
        (1 / 1260 : ℝ) * (s ^ 2 * L ^ 2 * Real.log (s / δ) / (B : ℝ)) := by ring
    have hrew2 : (1 / (10 ^ 19 : ℝ)) * s ^ 2 * L ^ 2 * Real.log (s / δ) / (B : ℝ) =
        (1 / (10 ^ 19 : ℝ)) * (s ^ 2 * L ^ 2 * Real.log (s / δ) / (B : ℝ)) := by ring
    have hcoef : (1260 : ℝ) * (5904 * (10 ^ 12 : ℝ)) ≤ (10 ^ 19 : ℝ) := by norm_num
    nlinarith only [hmul, hrew, hrew2, hcoef, hN0]

/-- **Engine 2 — Deletion Lower Bound for Full-List Magnitude Estimation (`app_pool_lower.tex` L185–201):**
    Compares uniform `|S| = d - 1` against `S ∪ {j}` (`j ∉ S`) via `adaptive_kl_chain_rule_avg`
    + `edge_kl_step_all_k` + `binary_dpi_kl` + `binaryKL_pool_ge`:
    - For `B = 1`: `N ≥ c * n^2 * L^2 * log(s / δ)`.
    - For `2 ≤ B` with `(min B m₀) * u^2 ≤ 1/32`: `N ≥ c * s^2 * L^2 * log(s / δ) / B`. -/
theorem deletion_pool_lb {n B m₀ d : ℕ}
    (heven : Even n) (hn : 44 ≤ n) (hB1 : 1 ≤ B)
    {lamH ε δ u L N : ℝ} (hL_def : L = lamH / ε) (hL : 192 ≤ L) (hlam : 0 < lamH) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (hu_lo : 24 / L ≤ u) (hu_hi : u ≤ 96 / L) (hu8 : u ≤ 1 / 8)
    (hd2 : 2 ≤ d) (hd_n : d ≤ n) (hdu : (d : ℝ) * u ≤ 1 / 4)
    (hd_cond : d = n ∨ L / 192 ≤ (d : ℝ) ^ 2)
    (hN_ge : 1 / 24 ≤ N) (hm₀ : m₀ = max 1 (Nat.ceil (24 * N)))
    (hBu : ((min B m₀ : ℕ) : ℝ) * u ^ 2 ≤ 1 / 8)
    (hBD : 25 * ((min B m₀ : ℕ) : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ≤ 1)
    (hD_abs : 2304 * ((min B m₀ : ℕ) : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ^ 2 ≤ u ^ 4)
    {Fam : Set (Ket (HalfFilled n))}
    (P : AdaptiveBatchProtocol (QubitVec n) (PoolGate n → ℝ) B)
    (hP : IsPoolListMagProtocol n B lamH ε δ N Fam P)
    (htrans : PoolEnsembleTransfer n d m₀ lamH ε δ u Fam) :
    let s := min (n : ℝ) L
    (B = 1 → (1 / (10 ^ 14 : ℝ)) * (n : ℝ) ^ 2 * L ^ 2 * Real.log (s / δ) ≤ N) ∧
    (2 ≤ B → (1 / (10 ^ 19 : ℝ)) * s ^ 2 * L ^ 2 * Real.log (s / δ) / (B : ℝ) ≤ N) := by
  intro s
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
  have hm₀_pos : 1 ≤ m₀ := by rw [hm₀]; exact le_max_left _ _
  have hm₀_ge : 24 * N ≤ (m₀ : ℝ) := by
    rw [hm₀]; exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 (Nat.ceil (24 * N)))
  have hm₀_le : (m₀ : ℝ) ≤ 48 * N := by
    rw [hm₀]
    have h1 : 1 ≤ Nat.ceil (24 * N) := Nat.one_le_iff_ne_zero.mpr fun h0 => by
      have := Nat.ceil_eq_zero.mp h0; linarith
    rw [max_eq_right h1]
    have hceil : (Nat.ceil (24 * N) : ℝ) < 24 * N + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  set B' : ℕ := min B m₀
  let P_sec := restrictProtocolToSector P
  let P_tr := truncateProtocol m₀ m₀ le_rfl P_sec
  have hle_tr := truncateProtocol_copies_le m₀ m₀ le_rfl P_sec
  -- Set of all `(d - 1)`-subsets `S` and `d`-subsets `T` of `StarDouble n`.
  let Sd1 : Finset (Finset (StarDouble n)) := Finset.univ.powersetCard (d - 1)
  let Sd : Finset (Finset (StarDouble n)) := Finset.univ.powersetCard d
  have hr_bounds := card_starDouble_bounds heven (by omega : 8 ≤ n)
  have hd_lt_r : d < Fintype.card (StarDouble n) := by
    have hn44 : (44 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : (44 : ℝ) * 44 ≤ (n : ℝ) ^ 2 := by nlinarith
    have h1 : (n : ℝ) < (n : ℝ) ^ 3 / 64 := by nlinarith
    have h2 : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_n
    exact_mod_cast (lt_of_le_of_lt h2 (lt_of_lt_of_le h1 hr_bounds.2.1))
  have hSd1_ne : Sd1.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard := congrArg Finset.card hemp
    rw [Finset.card_powersetCard, Finset.card_univ, Finset.card_empty] at hcard
    exact absurd hcard (Nat.choose_pos (by omega : d - 1 ≤ Fintype.card (StarDouble n))).ne'
  have hSd_ne : Sd.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard := congrArg Finset.card hemp
    rw [Finset.card_powersetCard, Finset.card_univ, Finset.card_empty] at hcard
    exact absurd hcard (Nat.choose_pos (by omega : d ≤ Fintype.card (StarDouble n))).ne'
  -- Admissibility of `setWeight S u` for any `|S| ≤ d`:
  have hadm_set : ∀ S : Finset (StarDouble n), S.card ≤ d → AdmissiblePoolWeight n d u (setWeight S u) := by
    intro S hSc
    refine ⟨?_, ?_, ?_⟩
    · have hf : Finset.univ.filter (fun s : StarDouble n => setWeight S u s ≠ 0) = S := by
        ext s; rw [Finset.mem_filter]; simp [setWeight, hu_pos.ne']
      rw [hf]; exact hSc
    · intro s; unfold setWeight; split_ifs; exact Or.inr (Or.inl rfl); exact Or.inl rfl
    · rw [setWeight_abs_sum S hu_pos.le]
      have hScR : (S.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hSc
      nlinarith
  have hW_set : ∀ S : Finset (StarDouble n), S.card ≤ d → ∑ s : StarDouble n, |setWeight S u s| < 1 :=
    fun S hSc => by linarith [(hadm_set S hSc).2.2]
  -- For EVERY `S` with `|S| ≤ d`, `transfer_event_bounds` gives `P_S(decode = S) ≥ 3/5` and `P_S(decode ≠ S) ≤ 5δ/4`!
  have hsym_set : ∀ (S : Finset (StarDouble n)) (hSc : S.card ≤ d),
      let ρS := perturbState n (setWeight S u) (hW_set S hSc) (card_halfFilled_pos n)
      3 / 5 ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply ρS))
        (fun τ => liftOptionPred (fun est => decodeThresholdSet ε est = S) (AdaptiveBatchProtocol.transcriptOut τ)) ∧
      probEvent (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply ρS))
        (fun τ => liftOptionPred (fun est => decodeThresholdSet ε est ≠ S) (AdaptiveBatchProtocol.transcriptOut τ)) ≤
        5 * δ / 4 := by
    intro S hSc
    have htr := transfer_event_bounds hδ0 hδ1 hm₀_pos hm₀_ge P (setWeight S u) (hadm_set S hSc) htrans
      (fun est => decodeThresholdSet ε est = S) (fun est => decodeThresholdSet ε est ≠ S)
      (fun ψ hψ hgood => by
        rcases hP ψ hψ with ⟨hN_ψ, hsucc_ψ⟩
        have hact : Finset.univ.filter (fun s : StarDouble n => setWeight S u s ≠ 0) = S := by
          ext s; rw [Finset.mem_filter]; simp [setWeight, hu_pos.ne']
        have hgood_dec : ∀ est : PoolGate n → ℝ,
            (∀ g : PoolGate n, |est g - (|poolDeriv n lamH g (MState.pure (embedHalfFilledKet ψ))|)| ≤ ε) →
            decodeThresholdSet ε est = S := fun est hest => by
          rw [← hact]
          exact good_draw_threshold_recovery heven (by omega) hlam hε
            (show 24 / (lamH / ε) ≤ u by rw [← hL_def]; exact hu_lo)
            (setWeight S u) (hW_set S hSc) (hadm_set S hSc).2.1 ψ hgood est hest
        refine ⟨hN_ψ, hsucc_ψ.trans (probEvent_mono _ fun τ hτ => hgood_dec _ hτ), ?_⟩
        have hcompl := probEvent_compl (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
          (fun τ => decodeThresholdSet ε (AdaptiveBatchProtocol.transcriptOut τ) = S)
        have hge : 1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
            (fun τ => decodeThresholdSet ε (AdaptiveBatchProtocol.transcriptOut τ) = S) :=
          hsucc_ψ.trans (probEvent_mono _ fun τ hτ => hgood_dec _ hτ)
        linarith)
    exact htr.1
  -- Build the finite edge type `Edge := {e : Finset (StarDouble n) × StarDouble n // e.1 ∈ Sd1 ∧ e.2 ∉ e.1}`!
  let Edge := {e : Finset (StarDouble n) × StarDouble n // e.1 ∈ Sd1 ∧ e.2 ∉ e.1}
  have hEdge_card : Fintype.card Edge = Sd1.card * (Fintype.card (StarDouble n) - (d - 1)) := by
    let e_sig : Edge ≃ Σ S : {S // S ∈ Sd1}, {j : StarDouble n // j ∉ S.1} :=
      { toFun := fun ⟨⟨S, j⟩, hS, hj⟩ => ⟨⟨S, hS⟩, ⟨j, hj⟩⟩
        invFun := fun ⟨⟨S, hS⟩, ⟨j, hj⟩⟩ => ⟨⟨S, j⟩, hS, hj⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e_sig, Fintype.card_sigma]
    have hfib : ∀ S : {S // S ∈ Sd1}, Fintype.card {j : StarDouble n // j ∉ S.1} =
        Fintype.card (StarDouble n) - (d - 1) := fun ⟨S, hS⟩ => by
      have hSc : S.card = d - 1 := (Finset.mem_powersetCard.mp hS).2
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hSc]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  have hEdge_pos : 0 < Fintype.card Edge := by
    rw [hEdge_card]
    exact Nat.mul_pos (Finset.card_pos.mpr hSd1_ne) (by omega)
  have : Nonempty Edge := Fintype.card_pos_iff.mp hEdge_pos
  -- Joint distributions `P_base` and `P_ext` on `Edge × Transcript P_tr`:
  let ρ_base : Edge → MState (HalfFilled n) := fun e =>
    perturbState n (setWeight e.1.1 u) (hW_set e.1.1 (by have := (Finset.mem_powersetCard.mp e.2.1).2; omega))
      (card_halfFilled_pos n)
  let ρ_ext : Edge → MState (HalfFilled n) := fun e =>
    perturbState n (setWeight (insert e.1.2 e.1.1) u)
      (hW_set _ (by
        have hSc := (Finset.mem_powersetCard.mp e.2.1).2
        rw [Finset.card_insert_of_notMem e.2.2]; omega))
      (card_halfFilled_pos n)
  have hadd_eq_ins : ∀ e : Edge, addWeight (setWeight e.1.1 u) e.1.2 u = setWeight (insert e.1.2 e.1.1) u := by
    intro ⟨⟨S, j⟩, _, hj⟩
    funext s
    simp only [addWeight, setWeight, Finset.mem_insert]
    by_cases hsj : s = j
    · subst hsj; simp [hj]
    · by_cases hsS : s ∈ S <;> simp [hsj, hsS]
  let P_base : ProbDistribution (Edge × AdaptiveBatchProtocol.Transcript P_tr) :=
    ProbDistribution.mk'
      (fun ⟨e, τ⟩ => (ProbDistribution.uniform e : ℝ) *
        (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_base e)) τ : ℝ))
      (fun ⟨e, τ⟩ => mul_nonneg (prob_nonneg _ e) (prob_nonneg _ τ))
      (by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, (AdaptiveBatchProtocol.transcriptLaw P_tr _).normalized, mul_one]
        exact (ProbDistribution.uniform (α := Edge)).normalized)
  let P_ext : ProbDistribution (Edge × AdaptiveBatchProtocol.Transcript P_tr) :=
    ProbDistribution.mk'
      (fun ⟨e, τ⟩ => (ProbDistribution.uniform e : ℝ) *
        (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_ext e)) τ : ℝ))
      (fun ⟨e, τ⟩ => mul_nonneg (prob_nonneg _ e) (prob_nonneg _ τ))
      (by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, (AdaptiveBatchProtocol.transcriptLaw P_tr _).normalized, mul_one]
        exact (ProbDistribution.uniform (α := Edge)).normalized)
  -- Per-edge KL average upper bound via `adaptive_kl_chain_rule_avg` + `edge_kl_step_all_k`!
  set rate_kl : ℝ :=
    435 * (B' : ℝ) * u ^ 2 * (n : ℝ) / ((Fintype.card (StarDouble n) - (d - 1) : ℕ) : ℝ) +
    if B' ≤ 1 then 0 else
      72 * Real.exp 9 * (B' : ℝ) * u ^ 4 +
      2304 * (B' : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2
  have havg_kl : klDiv P_base P_ext ≤ rate_kl * (m₀ : ℝ) ∧ AbsCont P_base P_ext := by
    have hstep_S : ∀ S : {S // S ∈ Sd1},
        let J_S : Finset (StarDouble n) := Finset.univ \ S.1
        have hJ_card : J_S.card = Fintype.card (StarDouble n) - (d - 1) := by
          have hSc := (Finset.mem_powersetCard.mp S.2).2
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hSc]
        have hJ_ne : J_S.Nonempty := Finset.card_pos.mp (by rw [hJ_card]; omega)
        letI : Nonempty {j : StarDouble n // j ∉ S.1} := by
          obtain ⟨j, hj⟩ := hJ_ne; exact ⟨⟨j, (Finset.mem_sdiff.mp hj).2⟩⟩
        (∀ j : {j : StarDouble n // j ∉ S.1},
          AbsCont (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_base ⟨⟨S.1, j.1⟩, S.2, j.2⟩)))
            (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_ext ⟨⟨S.1, j.1⟩, S.2, j.2⟩)))) ∧
        probExpect (ProbDistribution.uniform (α := {j : StarDouble n // j ∉ S.1})) (fun j =>
          klDiv (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_base ⟨⟨S.1, j.1⟩, S.2, j.2⟩)))
            (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_ext ⟨⟨S.1, j.1⟩, S.2, j.2⟩)))) ≤
          rate_kl * (m₀ : ℝ) := by
      intro S J_S hJ_card hJ_ne
      have : Nonempty {j : StarDouble n // j ∉ S.1} := by
        obtain ⟨j, hj⟩ := hJ_ne; exact ⟨⟨j, (Finset.mem_sdiff.mp hj).2⟩⟩
      have hSc_le : S.1.card ≤ d := by have := (Finset.mem_powersetCard.mp S.2).2; omega
      have hW_S : ∑ s : StarDouble n, |setWeight S.1 u s| ≤ 3 / 8 := (hadm_set S.1 hSc_le).2.2
      have hstep_all : ∀ (k : ℕ) (hk : k ≤ B') (mOut : ℕ) (Λ : POVM (Fin mOut) (Fin k → HalfFilled n)),
          (∀ j : {j : StarDouble n // j ∉ S.1},
            AbsCont (Λ.measure (symState k (ρ_base ⟨⟨S.1, j.1⟩, S.2, j.2⟩)))
              (Λ.measure (symState k (ρ_ext ⟨⟨S.1, j.1⟩, S.2, j.2⟩)))) ∧
          probExpect (ProbDistribution.uniform (α := {j : StarDouble n // j ∉ S.1})) (fun j =>
            klDiv (Λ.measure (symState k (ρ_base ⟨⟨S.1, j.1⟩, S.2, j.2⟩)))
              (Λ.measure (symState k (ρ_ext ⟨⟨S.1, j.1⟩, S.2, j.2⟩)))) ≤ rate_kl * (k : ℝ) := by
        intro k hk mOut Λ
        have hkl := edge_kl_step_all_k hk (setWeight S.1 u) hW_S hu_pos (by linarith) hBu hBD J_S hJ_ne Λ
        have hρ_eq : ∀ j : {j : StarDouble n // j ∉ S.1},
            ρ_ext ⟨⟨S.1, j.1⟩, S.2, j.2⟩ =
              perturbState n (addWeight (setWeight S.1 u) j.1 u) (by
                rw [hadd_eq_ins ⟨⟨S.1, j.1⟩, S.2, j.2⟩]
                exact hW_set _ (by rw [Finset.card_insert_of_notMem j.2]; have := (Finset.mem_powersetCard.mp S.2).2; omega))
              (card_halfFilled_pos n) := by
          intro j; apply MState.ext; ext x y
          simp [ρ_ext, perturbState, hadd_eq_ins ⟨⟨S.1, j.1⟩, S.2, j.2⟩]
        refine ⟨fun j => ?_, ?_⟩
        · rw [hρ_eq j]; exact hkl.1 j.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, j.2⟩)
        · have hrew : probExpect (ProbDistribution.uniform (α := {j : StarDouble n // j ∉ S.1})) (fun j =>
              klDiv (Λ.measure (symState k (ρ_base ⟨⟨S.1, j.1⟩, S.2, j.2⟩)))
                (Λ.measure (symState k (ρ_ext ⟨⟨S.1, j.1⟩, S.2, j.2⟩)))) =
            ((J_S.card : ℝ)⁻¹) * ∑ j ∈ J_S,
              klDiv (Λ.measure (symState k (perturbState n (setWeight S.1 u) (by linarith) (card_halfFilled_pos n))))
                (Λ.measure (symState k (perturbState n (addWeight (setWeight S.1 u) j u)
                  (by linarith [addWeight_abs_sum_le (setWeight S.1 u) j hu_pos.le])
                  (card_halfFilled_pos n)))) := by
            unfold probExpect
            have hcard_eq : Fintype.card {j : StarDouble n // j ∉ S.1} = J_S.card := by
              rw [hJ_card, Fintype.card_subtype_compl, Fintype.card_coe, (Finset.mem_powersetCard.mp S.2).2]
            simp_rw [ProbDistribution.uniform_def, Finset.card_univ, hcard_eq, ← Finset.mul_sum, one_div]
            congr 1
            refine Finset.sum_bij (fun j _ => j.1)
              (fun j _ => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, j.2⟩)
              (fun j₁ _ j₂ _ h => Subtype.ext h)
              (fun j hj => ⟨⟨j, (Finset.mem_sdiff.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
              (fun j _ => by rw [hρ_eq j])
          rw [hrew, hJ_card]
          have hbound := hkl.2
          rw [hJ_card] at hbound
          exact hbound
      let s₀ := symSupply (perturbState n (setWeight S.1 u) (hW_set S.1 hSc_le) (card_halfFilled_pos n)) (B := B')
      let s₁ : {j : StarDouble n // j ∉ S.1} → AdaptiveBatchProtocol.BatchSupply (HalfFilled n) B' :=
        fun j => symSupply (ρ_ext ⟨⟨S.1, j.1⟩, S.2, j.2⟩)
      have hchain := AdaptiveBatchProtocol.adaptive_kl_chain_rule_avg
        (ProbDistribution.uniform (α := {j : StarDouble n // j ∉ S.1})) P_tr s₀ s₁ rate_kl
        (fun j k hk mOut Λ => (hstep_all k hk mOut Λ).1 j)
        (fun k hk mOut Λ => (hstep_all k hk mOut Λ).2)
      have hexp_le : AdaptiveBatchProtocol.expectedCopiesSupply P_tr s₀ ≤ (m₀ : ℝ) := by
        unfold AdaptiveBatchProtocol.expectedCopiesSupply
        calc probExpect (AdaptiveBatchProtocol.transcriptLaw P_tr s₀)
              (fun τ => (AdaptiveBatchProtocol.transcriptCopies τ : ℝ))
            ≤ probExpect (AdaptiveBatchProtocol.transcriptLaw P_tr s₀) (fun _ => (m₀ : ℝ)) :=
              probExpect_mono _ fun τ => by exact_mod_cast hle_tr τ
          _ = (m₀ : ℝ) := probExpect_const _ _
      have hrate_nn : 0 ≤ rate_kl := by
        dsimp only [rate_kl]; apply add_nonneg (by positivity); split_ifs <;> positivity
      refine ⟨fun j => AdaptiveBatchProtocol.transcriptLaw_absCont P_tr s₀ (s₁ j)
          (fun k hk mOut Λ => (hstep_all k hk mOut Λ).1 j),
        hchain.trans (mul_le_mul_of_nonneg_left hexp_le hrate_nn)⟩
    have hac_joint : AbsCont P_base P_ext := by
      rintro ⟨e, τ⟩ h0
      change (ProbDistribution.uniform e : ℝ) *
          (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_ext e)) τ : ℝ) = 0 at h0
      have hu_ne : (ProbDistribution.uniform e : ℝ) ≠ 0 := by
        rw [ProbDistribution.uniform_def, one_div]
        exact inv_ne_zero (Nat.cast_ne_zero.mpr hEdge_pos.ne')
      have hτ0 : (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_ext e)) τ : ℝ) = 0 :=
        (mul_eq_zero.mp h0).resolve_left hu_ne
      have hτ0' := (hstep_S ⟨e.1.1, e.2.1⟩).1 ⟨e.1.2, e.2.2⟩ τ hτ0
      change (ProbDistribution.uniform e : ℝ) *
        (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_base e)) τ : ℝ) = 0
      rw [hτ0', mul_zero]
    -- `klDiv P_base P_ext = E_e[klDiv (P_{base,e}) (P_{ext,e})]`!
    have hkl_eq : klDiv P_base P_ext =
        probExpect (ProbDistribution.uniform (α := Edge)) (fun e =>
          klDiv (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_base e)))
            (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_ext e)))) := by
      unfold klDiv probExpect
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hu_ne : (ProbDistribution.uniform e : ℝ) ≠ 0 := by
        rw [ProbDistribution.uniform_def, one_div]
        exact inv_ne_zero (Nat.cast_ne_zero.mpr hEdge_pos.ne')
      change (if (ProbDistribution.uniform e : ℝ) *
            (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_base e)) τ : ℝ) = 0 then 0
          else ((ProbDistribution.uniform e : ℝ) *
            (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_base e)) τ : ℝ)) *
            Real.log (((ProbDistribution.uniform e : ℝ) *
              (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_base e)) τ : ℝ)) /
              ((ProbDistribution.uniform e : ℝ) *
              (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_ext e)) τ : ℝ)))) = _
      by_cases hτ : (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_base e)) τ : ℝ) = 0
      · simp [hτ]
      · have hprod_ne : (ProbDistribution.uniform e : ℝ) *
            (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_base e)) τ : ℝ) ≠ 0 :=
          mul_ne_zero hu_ne hτ
        rw [ite_eq_right hprod_ne, ite_eq_right hτ, mul_div_mul_left _ _ hu_ne, mul_assoc]
    refine ⟨?_, hac_joint⟩
    rw [hkl_eq]
    -- Average over `S ∈ Sd1`, then `j ∉ S`:
    let e_sig : Edge ≃ Σ S : {S // S ∈ Sd1}, {j : StarDouble n // j ∉ S.1} :=
      { toFun := fun ⟨⟨S, j⟩, hS, hj⟩ => ⟨⟨S, hS⟩, ⟨j, hj⟩⟩
        invFun := fun ⟨⟨S, hS⟩, ⟨j, hj⟩⟩ => ⟨⟨S, j⟩, hS, hj⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    unfold probExpect
    rw [← Equiv.sum_comp e_sig.symm, Fintype.sum_sigma]
    have havg_S : ∀ S : {S // S ∈ Sd1},
        ∑ j : {j : StarDouble n // j ∉ S.1},
          (ProbDistribution.uniform (e_sig.symm ⟨S, j⟩) : ℝ) *
            klDiv (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_base (e_sig.symm ⟨S, j⟩))))
              (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_ext (e_sig.symm ⟨S, j⟩)))) ≤
        ((Sd1.card : ℝ)⁻¹) * (rate_kl * (m₀ : ℝ)) := by
      intro S
      have hcard_j : Fintype.card {j : StarDouble n // j ∉ S.1} = Fintype.card (StarDouble n) - (d - 1) := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, (Finset.mem_powersetCard.mp S.2).2]
      have : Nonempty {j : StarDouble n // j ∉ S.1} := Fintype.card_pos_iff.mp (by rw [hcard_j]; omega)
      have hfac : ∀ j : {j : StarDouble n // j ∉ S.1},
          (ProbDistribution.uniform (e_sig.symm ⟨S, j⟩) : ℝ) =
          (Sd1.card : ℝ)⁻¹ * (ProbDistribution.uniform (α := {j : StarDouble n // j ∉ S.1}) j : ℝ) := by
        intro j
        rw [ProbDistribution.uniform_def, ProbDistribution.uniform_def, Finset.card_univ, Finset.card_univ,
          hEdge_card, hcard_j]
        push_cast; rw [one_div, one_div, mul_inv]
      simp_rw [hfac, mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hstep_S S).2 (inv_nonneg.mpr (Nat.cast_nonneg _))
    calc ∑ S : {S // S ∈ Sd1}, _
        ≤ ∑ _S : {S // S ∈ Sd1}, ((Sd1.card : ℝ)⁻¹) * (rate_kl * (m₀ : ℝ)) :=
          Finset.sum_le_sum fun S _ => havg_S S
      _ = (Sd1.card : ℝ) * ((Sd1.card : ℝ)⁻¹ * (rate_kl * (m₀ : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = rate_kl * (m₀ : ℝ) := by
          rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hSd1_ne).ne'), one_mul]
  -- Binary DPI on the event `E_del(e, τ) := (out τ = some est ∧ decodeThresholdSet ε est = e.1.1)`!
  let E_del : Edge × AdaptiveBatchProtocol.Transcript P_tr → Prop := fun ⟨e, τ⟩ =>
    liftOptionPred (fun est => decodeThresholdSet ε est = e.1.1) (AdaptiveBatchProtocol.transcriptOut τ)
  have hp_ge : 3 / 5 ≤ probEvent P_base E_del := by
    unfold probEvent
    simp only [Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ e : Edge,
        (3 / 5 : ℝ) * (ProbDistribution.uniform e : ℝ) ≤
          ∑ τ : AdaptiveBatchProtocol.Transcript P_tr,
            if E_del (e, τ) then (P_base (e, τ) : ℝ) else 0 := by
      intro e
      have hsc : e.1.1.card ≤ d := by have := (Finset.mem_powersetCard.mp e.2.1).2; omega
      have hge := (hsym_set e.1.1 hsc).1
      have heq : (∑ τ : AdaptiveBatchProtocol.Transcript P_tr,
            if E_del (e, τ) then (P_base (e, τ) : ℝ) else 0) =
          (ProbDistribution.uniform e : ℝ) *
            probEvent (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_base e)))
              (fun τ => liftOptionPred (fun est => decodeThresholdSet ε est = e.1.1)
                (AdaptiveBatchProtocol.transcriptOut τ)) := by
        unfold probEvent
        simp only [Finset.sum_filter]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases h : E_del (e, τ)
        · rw [ite_eq_left h, ite_eq_left h]; rfl
        · rw [ite_eq_right h, ite_eq_right h, mul_zero]
      rw [heq]
      linarith [mul_le_mul_of_nonneg_left hge (prob_nonneg (ProbDistribution.uniform (α := Edge)) e)]
    calc (3 / 5 : ℝ) = ∑ e : Edge, (3 / 5 : ℝ) * (ProbDistribution.uniform e : ℝ) := by
          rw [← Finset.mul_sum, (ProbDistribution.uniform (α := Edge)).normalized, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun e _ => h1 e
  have hq_le : probEvent P_ext E_del ≤ 5 * δ / (4 * (d : ℝ)) := by
    -- Bijection `Edge ≃ Σ T : {T // T ∈ Sd}, {j // j ∈ T.1}` (`(S, j) ↦ (insert j S, j)`):
    let e_T : Edge ≃ Σ T : {T // T ∈ Sd}, {j : StarDouble n // j ∈ T.1} :=
      { toFun := fun ⟨⟨S, j⟩, hS, hj⟩ =>
          ⟨⟨insert j S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem hj]; have := (Finset.mem_powersetCard.mp hS).2; omega⟩⟩,
           ⟨j, Finset.mem_insert_self j S⟩⟩
        invFun := fun ⟨⟨T, hT⟩, ⟨j, hj⟩⟩ =>
          ⟨⟨T.erase j, j⟩,
           Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
             have hTc : T.card = d := (Finset.mem_powersetCard.mp hT).2
             change (T.erase j).card = d - 1
             rw [Finset.card_erase_of_mem hj, hTc]⟩,
           Finset.notMem_erase j T⟩
        left_inv := fun ⟨⟨S, j⟩, _, hj⟩ => by ext; simp [Finset.erase_insert hj]; rfl
        right_inv := fun ⟨⟨T, _⟩, ⟨j, hj⟩⟩ => by ext; simp [Finset.insert_erase hj]; rfl }
    have hcard_E : Fintype.card Edge = Sd.card * d := by
      rw [Fintype.card_congr e_T, Fintype.card_sigma]
      have hfib : ∀ T : {T // T ∈ Sd}, Fintype.card {j : StarDouble n // j ∈ T.1} = d := fun ⟨T, hT⟩ => by
        rw [Fintype.card_coe]; exact (Finset.mem_powersetCard.mp hT).2
      simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    unfold probEvent
    simp only [Finset.sum_filter]
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp e_T.symm, Fintype.sum_sigma]
    have hper_T : ∀ T : {T // T ∈ Sd},
        ∑ j : {j : StarDouble n // j ∈ T.1}, ∑ τ : AdaptiveBatchProtocol.Transcript P_tr,
          (if E_del (e_T.symm ⟨T, j⟩, τ) then (P_ext (e_T.symm ⟨T, j⟩, τ) : ℝ) else 0) ≤
        ((Sd.card : ℝ) * (d : ℝ))⁻¹ * (5 * δ / 4) := by
      intro T
      have hTc : T.1.card ≤ d := le_of_eq (Finset.mem_powersetCard.mp T.2).2
      have hbadT := (hsym_set T.1 hTc).2
      have hρ_T : ∀ j : {j : StarDouble n // j ∈ T.1},
          ρ_ext (e_T.symm ⟨T, j⟩) = perturbState n (setWeight T.1 u) (hW_set T.1 hTc) (card_halfFilled_pos n) := by
        intro j; apply MState.ext; ext x y
        simp [ρ_ext, e_T, Finset.insert_erase j.2]
      have hu_val : ∀ j : {j : StarDouble n // j ∈ T.1},
          (ProbDistribution.uniform (e_T.symm ⟨T, j⟩) : ℝ) = ((Sd.card : ℝ) * (d : ℝ))⁻¹ := by
        intro j; rw [ProbDistribution.uniform_def, Finset.card_univ, hcard_E, one_div]; push_cast; rfl
      have hrew : ∑ j : {j : StarDouble n // j ∈ T.1}, ∑ τ : AdaptiveBatchProtocol.Transcript P_tr,
            (if E_del (e_T.symm ⟨T, j⟩, τ) then (P_ext (e_T.symm ⟨T, j⟩, τ) : ℝ) else 0) =
          ((Sd.card : ℝ) * (d : ℝ))⁻¹ *
            ∑ τ : AdaptiveBatchProtocol.Transcript P_tr,
              ∑ j : {j : StarDouble n // j ∈ T.1},
                (if liftOptionPred (fun est => decodeThresholdSet ε est = T.1.erase j.1)
                    (AdaptiveBatchProtocol.transcriptOut τ)
                  then (AdaptiveBatchProtocol.transcriptLaw P_tr
                    (symSupply (perturbState n (setWeight T.1 u) (hW_set T.1 hTc) (card_halfFilled_pos n))) τ : ℝ)
                  else 0) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (if liftOptionPred (fun est => decodeThresholdSet ε est = T.1.erase j.1)
            (AdaptiveBatchProtocol.transcriptOut τ)
          then (ProbDistribution.uniform (e_T.symm ⟨T, j⟩) : ℝ) *
            (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_ext (e_T.symm ⟨T, j⟩))) τ : ℝ)
          else 0) = _
        rw [hu_val j, hρ_T j]
        split_ifs <;> ring
      rw [hrew]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ hbadT
      unfold probEvent
      simp only [Finset.sum_filter]
      refine Finset.sum_le_sum fun τ _ => ?_
      cases ho : AdaptiveBatchProtocol.transcriptOut τ with
      | none => simp [liftOptionPred]
      | some est =>
          by_cases hne : decodeThresholdSet ε est ≠ T.1
          · rw [ite_eq_left (show liftOptionPred (fun est => decodeThresholdSet ε est ≠ T.1) (some est) from hne)]
            by_cases hex : ∃ j : {j : StarDouble n // j ∈ T.1}, decodeThresholdSet ε est = T.1.erase j.1
            · rcases hex with ⟨j₀, hj₀⟩
              refine (Finset.sum_eq_single j₀ (fun j _ hjj₀ => ?_) (by simp)).le.trans ?_
              · have hne_er : ¬ liftOptionPred (fun est => decodeThresholdSet ε est = T.1.erase j.1) (some est) := by
                  change decodeThresholdSet ε est ≠ T.1.erase j.1
                  rw [hj₀]; intro heq
                  have hmem : j.1 ∈ T.1.erase j₀.1 := Finset.mem_erase.mpr ⟨fun h => hjj₀ (Subtype.ext h), j.2⟩
                  rw [heq] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
                exact ite_eq_right hne_er
              · rw [ite_eq_left (show liftOptionPred (fun est => decodeThresholdSet ε est = T.1.erase j₀.1) (some est) from hj₀)]
            · push Not at hex
              refine le_trans (le_of_eq (Finset.sum_eq_zero fun j _ => ?_)) (prob_nonneg _ _)
              exact ite_eq_right (show ¬ liftOptionPred (fun est => decodeThresholdSet ε est = T.1.erase j.1) (some est)
                from hex j)
          · rw [ite_eq_right (show ¬ liftOptionPred (fun est => decodeThresholdSet ε est ≠ T.1) (some est) from hne)]
            push Not at hne
            refine le_of_eq (Finset.sum_eq_zero fun j _ => ite_eq_right ?_)
            change decodeThresholdSet ε est ≠ T.1.erase j.1
            rw [hne]; intro heq
            have hmem : (j : StarDouble n) ∈ T.1 := j.2
            set x : StarDouble n := j.1
            rw [heq] at hmem
            exact (Finset.mem_erase.mp hmem).1 rfl
    calc ∑ T : {T // T ∈ Sd}, _
        ≤ ∑ _T : {T // T ∈ Sd}, ((Sd.card : ℝ) * (d : ℝ))⁻¹ * (5 * δ / 4) :=
          Finset.sum_le_sum fun T _ => hper_T T
      _ = (Sd.card : ℝ) * (((Sd.card : ℝ) * (d : ℝ))⁻¹ * (5 * δ / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = 5 * δ / (4 * (d : ℝ)) := by
          have hSd_ne0 : (Sd.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hSd_ne).ne'
          field_simp [hSd_ne0]
  -- Check `0 < probEvent P_ext E_del` (follows from `AbsCont P_base P_ext` and `hp_ge`!):
  have hq_pos : 0 < probEvent P_ext E_del := by
    by_contra h0
    have hq0 : probEvent P_ext E_del = 0 := le_antisymm (not_lt.mp h0) (probEvent_nonneg _ _)
    have hp0 : probEvent P_base E_del = 0 := by
      unfold probEvent at hq0 ⊢
      simp only [Finset.sum_filter] at hq0 ⊢
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hE : E_del x
      · rw [ite_eq_left hE]
        have hx0 : (P_ext x : ℝ) = 0 := by
          have hle := Finset.single_le_sum
            (f := fun y => if E_del y then (P_ext y : ℝ) else 0)
            (fun y _ => by split_ifs; exact prob_nonneg _ y; exact le_rfl) (Finset.mem_univ x)
          rw [ite_eq_left hE] at hle
          rw [hq0] at hle
          exact le_antisymm hle (prob_nonneg _ x)
        exact havg_kl.2 x hx0
      · rw [ite_eq_right hE]
    linarith
  -- Combine `binary_dpi_kl` + `binaryKL_pool_ge` + `log_d_div_delta_ge`!
  have hdpi := binary_dpi_kl havg_kl.2 E_del
  have hkl_lb := binaryKL_pool_ge (probEvent_le_one P_base E_del) hp_ge hq_pos
    (by exact_mod_cast (by omega : 1 ≤ d) : (1 : ℝ) ≤ (d : ℝ)) hδ0 hδ1 hq_le
  have hlog_s := log_d_div_delta_ge hd2 hL hδ0 hδ1 hd_cond
  have hmaster : (1 / 1260 : ℝ) * Real.log (s / δ) ≤ rate_kl * (m₀ : ℝ) := by
    have h1 := hkl_lb.trans (hdpi.trans havg_kl.1)
    linarith only [h1, hlog_s]
  exact deletion_pool_lb_finish hn hB1 hd_n hd_lt_r hr_bounds.2.1 hL hu_pos hu_hi
    hN_ge hm₀_pos hm₀_le hD_abs hmaster

private lemma maxchange_pool_lb_finish {n B m₀ : ℕ}
    (hn : 44 ≤ n) (hr_ge1 : 1 ≤ Fintype.card (StarDouble n))
    (hr_lo : (n : ℝ) ^ 3 / 64 ≤ (Fintype.card (StarDouble n) : ℝ))
    {δ u L N : ℝ} (hL : 192 ≤ L)
    (hu_pos : 0 < u) (hu_hi : u ≤ 96 / L)
    (hN_ge : 1 / 24 ≤ N) (hm₀_pos : 1 ≤ m₀) (hm₀_le : (m₀ : ℝ) ≤ 48 * N)
    (hD_abs : 2304 * ((min B m₀ : ℕ) : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ^ 2 ≤ u ^ 4)
    {J_card : ℕ} (hJ_card : J_card = Fintype.card (StarDouble n) - 1)
    (hmaster :
      let B' : ℕ := min B m₀
      let rate_kl : ℝ :=
        435 * (B' : ℝ) * (2 * u) ^ 2 * (n : ℝ) / (J_card : ℝ) +
        if B' ≤ 1 then 0 else
          72 * Real.exp 9 * (B' : ℝ) * (2 * u) ^ 4 +
          2304 * (B' : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2
      (1 / 252 : ℝ) * Real.log (1 / δ) ≤ rate_kl * (m₀ : ℝ)) :
    let s := min (n : ℝ) L
    (B = 1 → (1 / (10 ^ 14 : ℝ)) * (n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ) ≤ N) ∧
    (2 ≤ B → (1 / (10 ^ 20 : ℝ)) * s ^ 2 * L ^ 2 * Real.log (1 / δ) / (B : ℝ) ≤ N) := by
  intro s
  set B' : ℕ := min B m₀
  set rate_kl : ℝ :=
    435 * (B' : ℝ) * (2 * u) ^ 2 * (n : ℝ) / (J_card : ℝ) +
    if B' ≤ 1 then 0 else
      72 * Real.exp 9 * (B' : ℝ) * (2 * u) ^ 4 +
      2304 * (B' : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2
  have hJ_lb : (n : ℝ) ^ 3 / 128 ≤ (J_card : ℝ) := by
    rw [hJ_card, Nat.cast_sub hr_ge1, Nat.cast_one]
    have hn44 : (44 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : (44 : ℝ) * 44 ≤ (n : ℝ) ^ 2 := by nlinarith only [hn44]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 / 128 := by nlinarith only [hn44, hn2]
    linarith only [hr_lo, h1]
  have hu2_le : u ^ 2 ≤ 9216 / L ^ 2 := by
    calc u ^ 2 ≤ (96 / L) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_hi 2
      _ = 9216 / L ^ 2 := by ring
  have hN0 : 0 ≤ N := by linarith only [hN_ge]
  constructor
  · intro hB_eq1
    have hB'1 : B' = 1 := by change min B m₀ = 1; rw [hB_eq1]; exact min_eq_left hm₀_pos
    have hrate_le : rate_kl ≤ 222720 * (9216 / L ^ 2) / (n : ℝ) ^ 2 := by
      have h1 : rate_kl = 435 * (1 : ℝ) * (2 * u) ^ 2 * (n : ℝ) / (J_card : ℝ) := by
        simp [rate_kl, hB'1]
      rw [h1]
      calc 435 * (1 : ℝ) * (2 * u) ^ 2 * (n : ℝ) / (J_card : ℝ)
          ≤ 435 * (1 : ℝ) * (2 * u) ^ 2 * (n : ℝ) / ((n : ℝ) ^ 3 / 128) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hJ_lb
        _ = 222720 * u ^ 2 / (n : ℝ) ^ 2 := by
            have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            field_simp [hn_ne]; ring
        _ ≤ 222720 * (9216 / L ^ 2) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu2_le (by norm_num)) (by positivity)
    have hbound := hmaster.trans (mul_le_mul hrate_le hm₀_le (Nat.cast_nonneg m₀) (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hbound (show (0 : ℝ) ≤ (n : ℝ) ^ 2 * L ^ 2 by positivity)
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hL_ne : L ≠ 0 := by linarith only [hL]
    rw [show (n : ℝ) ^ 2 * L ^ 2 * (222720 * (9216 / L ^ 2) / (n : ℝ) ^ 2 * (48 * N)) =
        98524200960 * N by field_simp [hn_ne, hL_ne]; ring] at hmul
    have hrew : (n : ℝ) ^ 2 * L ^ 2 * ((1 / 252 : ℝ) * Real.log (1 / δ)) =
        (1 / 252 : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ)) := by ring
    have hcoef : (252 : ℝ) * 98524200960 ≤ (10 ^ 14 : ℝ) := by norm_num
    nlinarith only [hmul, hrew, hcoef, hN0]
  · intro hB2
    have hB'_le : (B' : ℝ) ≤ (B : ℝ) := by exact_mod_cast (min_le_left B m₀)
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have he9 : Real.exp 9 ≤ 20000 := by
      have he1 : Real.exp 1 ≤ 3 := real_exp_one_le_three
      have h9 : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h9]; calc (Real.exp 1) ^ 9 ≤ (3 : ℝ) ^ 9 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 9
        _ ≤ 20000 := by norm_num
    have hlin_term : 435 * (B' : ℝ) * (2 * u) ^ 2 * (n : ℝ) / (J_card : ℝ) ≤
        (B : ℝ) * (222720 * u ^ 2 / (n : ℝ) ^ 2) := by
      calc 435 * (B' : ℝ) * (2 * u) ^ 2 * (n : ℝ) / (J_card : ℝ)
          ≤ 435 * (B' : ℝ) * (2 * u) ^ 2 * (n : ℝ) / ((n : ℝ) ^ 3 / 128) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hJ_lb
        _ = (B' : ℝ) * (222720 * u ^ 2 / (n : ℝ) ^ 2) := by
            have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            field_simp [hn_ne]; ring
        _ ≤ (B : ℝ) * (222720 * u ^ 2 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hB'_le (by positivity)
    have hquad_term : (if B' ≤ 1 then (0 : ℝ) else
        72 * Real.exp 9 * (B' : ℝ) * (2 * u) ^ 4 + 2304 * (B' : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2) ≤
        (B : ℝ) * (23040001 * u ^ 4) := by
      by_cases hB'1 : B' ≤ 1
      · rw [ite_eq_left hB'1]; positivity
      · rw [ite_eq_right hB'1]
        have hD_term : 2304 * (B' : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2 ≤ (B' : ℝ) * u ^ 4 := by
          have := mul_le_mul_of_nonneg_left hD_abs (Nat.cast_nonneg (α := ℝ) B')
          have hrew : (B' : ℝ) * (2304 * (B' : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ^ 2) =
              2304 * (B' : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2 := by ring
          linarith only [this, hrew]
        have h1 : 72 * Real.exp 9 * (B' : ℝ) * (2 * u) ^ 4 ≤ 23040000 * (B' : ℝ) * u ^ 4 := by
          have h2u4 : (2 * u) ^ 4 = 16 * u ^ 4 := by ring
          rw [h2u4]
          have hnn : 0 ≤ (B' : ℝ) * u ^ 4 := by positivity
          nlinarith only [he9, hnn]
        calc _ ≤ (B' : ℝ) * (23040001 * u ^ 4) := by linarith only [h1, hD_term]
          _ ≤ (B : ℝ) * (23040001 * u ^ 4) := mul_le_mul_of_nonneg_right hB'_le (by positivity)
    have hs_pos : 0 < s := lt_min (by exact_mod_cast (by omega : 0 < n)) (by linarith only [hL])
    have hu4_le : u ^ 4 ≤ (9216 ^ 2 : ℝ) / L ^ 4 := by
      have h1 := pow_le_pow_left₀ (sq_nonneg u) hu2_le 2
      simpa [← pow_mul, div_pow] using h1
    have hinv_n : 1 / (n : ℝ) ^ 2 ≤ 1 / s ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hs_pos) (pow_le_pow_left₀ hs_pos.le (min_le_left _ _) 2)
    have hinv_L : 1 / L ^ 2 ≤ 1 / s ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hs_pos) (pow_le_pow_left₀ hs_pos.le (min_le_right _ _) 2)
    have hrate_le : rate_kl ≤ (B : ℝ) * (2 * (10 ^ 15 : ℝ)) / (s ^ 2 * L ^ 2) := by
      have hterm1 : 222720 * u ^ 2 / (n : ℝ) ^ 2 ≤ 222720 * 9216 / (s ^ 2 * L ^ 2) := by
        calc 222720 * u ^ 2 / (n : ℝ) ^ 2 = 222720 * u ^ 2 * (1 / (n : ℝ) ^ 2) := by ring
          _ ≤ 222720 * (9216 / L ^ 2) * (1 / s ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hu2_le (by norm_num)) hinv_n (by positivity) (by positivity)
          _ = 222720 * 9216 / (s ^ 2 * L ^ 2) := by ring
      have hterm2 : 23040001 * u ^ 4 ≤ 23040001 * (9216 ^ 2 : ℝ) / (s ^ 2 * L ^ 2) := by
        calc 23040001 * u ^ 4 ≤ 23040001 * ((9216 ^ 2 : ℝ) / L ^ 4) := mul_le_mul_of_nonneg_left hu4_le (by norm_num)
          _ = 23040001 * (9216 ^ 2 : ℝ) / L ^ 2 * (1 / L ^ 2) := by ring
          _ ≤ 23040001 * (9216 ^ 2 : ℝ) / L ^ 2 * (1 / s ^ 2) := mul_le_mul_of_nonneg_left hinv_L (by positivity)
          _ = 23040001 * (9216 ^ 2 : ℝ) / (s ^ 2 * L ^ 2) := by ring
      have hsum : 222720 * u ^ 2 / (n : ℝ) ^ 2 + 23040001 * u ^ 4 ≤ (2 * (10 ^ 15 : ℝ)) / (s ^ 2 * L ^ 2) := by
        calc _ ≤ (222720 * 9216 + 23040001 * (9216 ^ 2 : ℝ)) / (s ^ 2 * L ^ 2) := by
              rw [add_div]; exact add_le_add hterm1 hterm2
          _ ≤ (2 * (10 ^ 15 : ℝ)) / (s ^ 2 * L ^ 2) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      calc rate_kl ≤ (B : ℝ) * (222720 * u ^ 2 / (n : ℝ) ^ 2) + (B : ℝ) * (23040001 * u ^ 4) :=
            add_le_add hlin_term hquad_term
        _ = (B : ℝ) * (222720 * u ^ 2 / (n : ℝ) ^ 2 + 23040001 * u ^ 4) := by ring
        _ ≤ (B : ℝ) * ((2 * (10 ^ 15 : ℝ)) / (s ^ 2 * L ^ 2)) := mul_le_mul_of_nonneg_left hsum hB_pos.le
        _ = (B : ℝ) * (2 * (10 ^ 15 : ℝ)) / (s ^ 2 * L ^ 2) := by ring
    have hbound := hmaster.trans (mul_le_mul hrate_le hm₀_le (Nat.cast_nonneg m₀) (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hbound (show (0 : ℝ) ≤ s ^ 2 * L ^ 2 / (B : ℝ) by positivity)
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hL_ne : L ≠ 0 := by linarith only [hL]
    have hB_ne : (B : ℝ) ≠ 0 := hB_pos.ne'
    rw [show s ^ 2 * L ^ 2 / (B : ℝ) * ((B : ℝ) * (2 * (10 ^ 15 : ℝ)) / (s ^ 2 * L ^ 2) * (48 * N)) =
        (96 * (10 ^ 15 : ℝ)) * N by field_simp [hs_ne, hL_ne, hB_ne]; ring] at hmul
    have hrew : s ^ 2 * L ^ 2 / (B : ℝ) * ((1 / 252 : ℝ) * Real.log (1 / δ)) =
        (1 / 252 : ℝ) * (s ^ 2 * L ^ 2 * Real.log (1 / δ) / (B : ℝ)) := by ring
    have hrew2 : (1 / (10 ^ 20 : ℝ)) * s ^ 2 * L ^ 2 * Real.log (1 / δ) / (B : ℝ) =
        (1 / (10 ^ 20 : ℝ)) * (s ^ 2 * L ^ 2 * Real.log (1 / δ) / (B : ℝ)) := by ring
    have hcoef : (252 : ℝ) * (96 * (10 ^ 15 : ℝ)) ≤ (10 ^ 20 : ℝ) := by norm_num
    nlinarith only [hmul, hrew, hrew2, hcoef, hN0]

/-- **Engine 3 — Maximizer-Change Lower Bound for Promised-Gap Selection (`app_pool_lower.tex` L202–207):**
    Compares base `S = {a}` (`u G_a`) against `u G_a + 2 u G_j` (`j ≠ a`) via
    `adaptive_kl_chain_rule_avg` + `edge_kl_step_all_k` (`t = 2 u`) + `binary_dpi_kl` + `binaryKL_pool_ge`:
    - For `B = 1`: `N ≥ c * n^2 * L^2 * log(1 / δ)`.
    - For `2 ≤ B` with `(min B m₀) * (2 u)^2 ≤ 1 / 8`: `N ≥ c * s^2 * L^2 * log(1 / δ) / B`. -/
theorem maxchange_pool_lb {n B m₀ d : ℕ}
    (heven : Even n) (hn : 44 ≤ n) (hB1 : 1 ≤ B)
    {lamH ε δ u L N : ℝ} (hL_def : L = lamH / ε) (hL : 192 ≤ L) (hlam : 0 < lamH) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (hu_lo : 24 / L ≤ u) (hu_hi : u ≤ 96 / L) (hu8 : u ≤ 1 / 8)
    (hd2 : 2 ≤ d)
    (hN_ge : 1 / 24 ≤ N) (hm₀ : m₀ = max 1 (Nat.ceil (24 * N)))
    (hBu2 : ((min B m₀ : ℕ) : ℝ) * (2 * u) ^ 2 ≤ 1 / 8)
    (hBD : 25 * ((min B m₀ : ℕ) : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ≤ 1)
    (hD_abs : 2304 * ((min B m₀ : ℕ) : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ^ 2 ≤ u ^ 4)
    {Fam : Set (Ket (HalfFilled n))}
    (P : AdaptiveBatchProtocol (QubitVec n) (PoolGate n) B)
    (hP : IsPoolGapSelectProtocol n B lamH ε δ N Fam P)
    (htrans : PoolEnsembleTransfer n d m₀ lamH ε δ u Fam) :
    let s := min (n : ℝ) L
    (B = 1 → (1 / (10 ^ 14 : ℝ)) * (n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ) ≤ N) ∧
    (2 ≤ B → (1 / (10 ^ 20 : ℝ)) * s ^ 2 * L ^ 2 * Real.log (1 / δ) / (B : ℝ) ≤ N) := by
  intro s
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
  have hm₀_pos : 1 ≤ m₀ := by rw [hm₀]; exact le_max_left _ _
  have hm₀_ge : 24 * N ≤ (m₀ : ℝ) := by
    rw [hm₀]; exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 (Nat.ceil (24 * N)))
  have hm₀_le : (m₀ : ℝ) ≤ 48 * N := by
    rw [hm₀]
    have h1 : 1 ≤ Nat.ceil (24 * N) := Nat.one_le_iff_ne_zero.mpr fun h0 => by
      have := Nat.ceil_eq_zero.mp h0; linarith
    rw [max_eq_right h1]
    have hceil : (Nat.ceil (24 * N) : ℝ) < 24 * N + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  set B' : ℕ := min B m₀
  let P_sec := restrictProtocolToSector P
  let P_tr := truncateProtocol m₀ m₀ le_rfl P_sec
  have hle_tr := truncateProtocol_copies_le m₀ m₀ le_rfl P_sec
  have hr_bounds := card_starDouble_bounds heven (by omega : 8 ≤ n)
  obtain ⟨a⟩ : Nonempty (StarDouble n) := Fintype.card_pos_iff.mp (by omega)
  let J : Finset (StarDouble n) := Finset.univ.erase a
  have hJ_card : J.card = Fintype.card (StarDouble n) - 1 := by simp [J, Finset.card_erase_of_mem]
  have hJ_ne : J.Nonempty := Finset.card_pos.mp (by rw [hJ_card]; omega)
  have : Nonempty {j : StarDouble n // j ≠ a} := by
    obtain ⟨j, hj⟩ := hJ_ne; exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩⟩
  have hadm_a : AdmissiblePoolWeight n d u (singleWeight a u) :=
    singleWeight_admissible (by omega) hu_pos hu8 a
  have hWa : ∑ s : StarDouble n, |singleWeight a u s| < 1 := by linarith [hadm_a.2.2]
  have hadm_aj : ∀ j : StarDouble n, j ≠ a → AdmissiblePoolWeight n d u (addWeight (singleWeight a u) j (2 * u)) :=
    fun j hj => addWeight_singleWeight_admissible hd2 hu_pos hu8 a j hj
  have hWaj : ∀ j : StarDouble n, j ≠ a →
      ∑ s : StarDouble n, |addWeight (singleWeight a u) j (2 * u) s| < 1 :=
    fun j hj => by linarith [(hadm_aj j hj).2.2]
  let ρ_a := perturbState n (singleWeight a u) hWa (card_halfFilled_pos n)
  let ρ_aj : {j : StarDouble n // j ≠ a} → MState (HalfFilled n) :=
    fun j => perturbState n (addWeight (singleWeight a u) j.1 (2 * u)) (hWaj j.1 j.2) (card_halfFilled_pos n)
  -- Symmetric event probabilities: `P_a(out = some a) ≥ 3/5` and `P_{a,j}(out = some a) ≤ 5 δ / 4`!
  let E_a : AdaptiveBatchProtocol.Transcript P_tr → Prop := fun τ =>
    liftOptionPred (fun g => g = a.toPoolGate) (AdaptiveBatchProtocol.transcriptOut τ)
  have hpa_ge : 3 / 5 ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply ρ_a)) E_a := by
    have htr := transfer_event_bounds hδ0 hδ1 hm₀_pos hm₀_ge P (singleWeight a u) hadm_a htrans
      (fun g => g = a.toPoolGate) (fun g => g ≠ a.toPoolGate)
      (fun ψ hψ hgood => by
        have hgap := good_draw_gap_and_unique_max heven (by omega) hlam hε
          (show 24 / (lamH / ε) ≤ u by rw [← hL_def]; exact hu_lo)
          (singleWeight a u) hWa a (by simp [singleWeight])
          (fun s hs => by simp [singleWeight, hs]) ψ hgood
        rcases hP ψ hψ hgap.1 with ⟨hN_ψ, hsucc_ψ⟩
        have hgood_eq : 1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ = a.toPoolGate) :=
          hsucc_ψ.trans (probEvent_mono _ fun τ hτ => hgap.2 _ hτ)
        refine ⟨hN_ψ, hgood_eq, ?_⟩
        have hc := probEvent_compl (AdaptiveBatchProtocol.transcriptLaw P
          (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
          (fun τ => AdaptiveBatchProtocol.transcriptOut τ = a.toPoolGate)
        linarith)
    exact htr.1.1
  have hpaj_le : ∀ j : {j : StarDouble n // j ≠ a},
      probEvent (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_aj j))) E_a ≤ 5 * δ / 4 := by
    intro j
    have htr := transfer_event_bounds hδ0 hδ1 hm₀_pos hm₀_ge P
      (addWeight (singleWeight a u) j.1 (2 * u)) (hadm_aj j.1 j.2) htrans
      (fun g => g = j.1.toPoolGate) (fun g => g = a.toPoolGate)
      (fun ψ hψ hgood => by
        have hgap := good_draw_gap_and_unique_max heven (by omega) hlam hε
          (show 24 / (lamH / ε) ≤ u by rw [← hL_def]; exact hu_lo)
          (addWeight (singleWeight a u) j.1 (2 * u)) (hWaj j.1 j.2) j.1
          (by unfold addWeight singleWeight; simp [j.2]; linarith)
          (fun s hs => by
            unfold addWeight singleWeight
            by_cases hsa : s = a
            · subst hsa; simp [j.2, j.2.symm, abs_of_pos hu_pos]; linarith
            · simp [j.2, hsa, hs]; linarith) ψ hgood
        rcases hP ψ hψ hgap.1 with ⟨hN_ψ, hsucc_ψ⟩
        have hgood_eq : 1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ = j.1.toPoolGate) :=
          hsucc_ψ.trans (probEvent_mono _ fun τ hτ => hgap.2 _ hτ)
        refine ⟨hN_ψ, hgood_eq, ?_⟩
        have hne_a : ∀ g : PoolGate n, g = a.toPoolGate → g ≠ j.1.toPoolGate := fun g hga hgj =>
          j.2 (StarDouble.toPoolGate_injective (hgj.symm.trans hga))
        have hle := probEvent_mono (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
          (fun τ (h : AdaptiveBatchProtocol.transcriptOut τ = a.toPoolGate) => hne_a _ h)
        have hc := probEvent_compl (AdaptiveBatchProtocol.transcriptLaw P
          (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
          (fun τ => AdaptiveBatchProtocol.transcriptOut τ = j.1.toPoolGate)
        linarith)
    exact htr.1.2
  -- Averaged adaptive KL chain rule with `t = 2 u`!
  have hWa_le : ∑ s : StarDouble n, |singleWeight a u s| ≤ 3 / 8 := hadm_a.2.2
  set rate_kl : ℝ :=
    435 * (B' : ℝ) * (2 * u) ^ 2 * (n : ℝ) / ((J.card : ℕ) : ℝ) +
    if B' ≤ 1 then 0 else
      72 * Real.exp 9 * (B' : ℝ) * (2 * u) ^ 4 +
      2304 * (B' : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2
  have hstep_all : ∀ (k : ℕ) (hk : k ≤ B') (mOut : ℕ) (Λ : POVM (Fin mOut) (Fin k → HalfFilled n)),
      (∀ j : {j : StarDouble n // j ≠ a},
        AbsCont (Λ.measure (symState k ρ_a)) (Λ.measure (symState k (ρ_aj j)))) ∧
      probExpect (ProbDistribution.uniform (α := {j : StarDouble n // j ≠ a})) (fun j =>
        klDiv (Λ.measure (symState k ρ_a)) (Λ.measure (symState k (ρ_aj j)))) ≤ rate_kl * (k : ℝ) := by
    intro k hk mOut Λ
    have hkl := edge_kl_step_all_k hk (singleWeight a u) hWa_le (by positivity : 0 < 2 * u)
      (by linarith) hBu2 hBD J hJ_ne Λ
    refine ⟨fun j => hkl.1 j.1 (Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩), ?_⟩
    have hrew : probExpect (ProbDistribution.uniform (α := {j : StarDouble n // j ≠ a})) (fun j =>
          klDiv (Λ.measure (symState k ρ_a)) (Λ.measure (symState k (ρ_aj j)))) =
        ((J.card : ℝ)⁻¹) * ∑ j ∈ J,
          klDiv (Λ.measure (symState k ρ_a))
            (Λ.measure (symState k (perturbState n (addWeight (singleWeight a u) j (2 * u))
              (by linarith [addWeight_abs_sum_le (singleWeight a u) j (by positivity : 0 ≤ 2 * u), hWa_le])
              (card_halfFilled_pos n)))) := by
      unfold probExpect
      have hcard_eq : Fintype.card {j : StarDouble n // j ≠ a} = J.card := by
        rw [hJ_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      simp_rw [ProbDistribution.uniform_def, Finset.card_univ, hcard_eq, ← Finset.mul_sum, one_div]
      congr 1
      refine Finset.sum_bij (fun j _ => j.1)
        (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h => Subtype.ext h)
        (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ => rfl)
    rw [hrew]; exact hkl.2
  have hchain := AdaptiveBatchProtocol.adaptive_kl_chain_rule_avg
    (ProbDistribution.uniform (α := {j : StarDouble n // j ≠ a})) P_tr
    (symSupply ρ_a) (fun j => symSupply (ρ_aj j)) rate_kl
    (fun j k hk mOut Λ => (hstep_all k hk mOut Λ).1 j)
    (fun k hk mOut Λ => (hstep_all k hk mOut Λ).2)
  have hexp_le : AdaptiveBatchProtocol.expectedCopiesSupply P_tr (symSupply ρ_a) ≤ (m₀ : ℝ) := by
    unfold AdaptiveBatchProtocol.expectedCopiesSupply
    calc probExpect (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply ρ_a))
          (fun τ => (AdaptiveBatchProtocol.transcriptCopies τ : ℝ))
        ≤ probExpect (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply ρ_a)) (fun _ => (m₀ : ℝ)) :=
          probExpect_mono _ fun τ => by exact_mod_cast hle_tr τ
      _ = (m₀ : ℝ) := probExpect_const _ _
  have hrate_nn : 0 ≤ rate_kl := by
    dsimp only [rate_kl]; apply add_nonneg (by positivity); split_ifs <;> positivity
  have havg_kl : probExpect (ProbDistribution.uniform (α := {j : StarDouble n // j ≠ a})) (fun j =>
      klDiv (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply ρ_a))
        (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_aj j)))) ≤ rate_kl * (m₀ : ℝ) :=
    hchain.trans (mul_le_mul_of_nonneg_left hexp_le hrate_nn)
  -- For EVERY `j ≠ a`, `binary_dpi_kl` + `binaryKL_pool_ge` gives `(1/252) log(1/δ) ≤ klDiv P_a P_{a,j}`!
  have hper_j : ∀ j : {j : StarDouble n // j ≠ a},
      (1 / 252 : ℝ) * Real.log (1 / δ) ≤
        klDiv (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply ρ_a))
          (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_aj j))) := by
    intro j
    have hac_j := AdaptiveBatchProtocol.transcriptLaw_absCont P_tr (symSupply ρ_a) (symSupply (ρ_aj j))
      (fun k hk mOut Λ => (hstep_all k hk mOut Λ).1 j)
    have hq_pos : 0 < probEvent (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_aj j))) E_a := by
      by_contra h0
      have hq0 : probEvent (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_aj j))) E_a = 0 :=
        le_antisymm (not_lt.mp h0) (probEvent_nonneg _ _)
      have hp0 : probEvent (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply ρ_a)) E_a = 0 := by
        unfold probEvent at hq0 ⊢
        simp only [Finset.sum_filter] at hq0 ⊢
        refine Finset.sum_eq_zero fun τ _ => ?_
        by_cases hE : E_a τ
        · rw [ite_eq_left hE]
          have hle := Finset.single_le_sum
            (f := fun τ' => if E_a τ' then
              (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_aj j)) τ' : ℝ) else 0)
            (fun τ' _ => by split_ifs; exact prob_nonneg _ τ'; exact le_rfl) (Finset.mem_univ τ)
          rw [ite_eq_left hE] at hle
          rw [hq0] at hle
          exact hac_j τ (le_antisymm hle (prob_nonneg _ τ))
        · rw [ite_eq_right hE]
      linarith
    have hdpi := binary_dpi_kl hac_j E_a
    have hkl_lb := binaryKL_pool_ge (probEvent_le_one _ E_a) hpa_ge hq_pos le_rfl hδ0 hδ1
      (by simpa using hpaj_le j)
    exact hkl_lb.trans hdpi
  have hmaster : (1 / 252 : ℝ) * Real.log (1 / δ) ≤ rate_kl * (m₀ : ℝ) := by
    calc (1 / 252 : ℝ) * Real.log (1 / δ)
        = probExpect (ProbDistribution.uniform (α := {j : StarDouble n // j ≠ a}))
            (fun _ => (1 / 252 : ℝ) * Real.log (1 / δ)) := (probExpect_const _ _).symm
      _ ≤ probExpect (ProbDistribution.uniform (α := {j : StarDouble n // j ≠ a})) (fun j =>
            klDiv (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply ρ_a))
              (AdaptiveBatchProtocol.transcriptLaw P_tr (symSupply (ρ_aj j)))) :=
          probExpect_mono _ hper_j
      _ ≤ rate_kl * (m₀ : ℝ) := havg_kl
  exact maxchange_pool_lb_finish hn (by omega : 1 ≤ Fintype.card (StarDouble n)) hr_bounds.2.1
    hL hu_pos hu_hi hN_ge hm₀_pos hm₀_le hD_abs hJ_card hmaster

/-- **Engine 4 — Stopping-Time Nonlinear Lower Bound (`app_pool_lower.tex` L208–260):**
    When `2 ≤ B`, `L ≤ n`, `136534 ≤ n / L`, and `B' * u^2 ≤ 1 / 32`, applies
    `hellinger_stopping_nonlinear` to recover `Ω(L^4 log(n / L) / B)` for BOTH list and selection! -/
theorem stopping_pool_lb {n B m₀ : ℕ} {Out : Type}
    (heven : Even n) (hn : 44 ≤ n) (hB2 : 2 ≤ B)
    {u L N : ℝ} (hL : 192 ≤ L) (hLn : 136534 * L ≤ (n : ℝ))
    (hu_lo : 24 / L ≤ u) (hu_hi : u ≤ 96 / L) (hu8 : u ≤ 1 / 8)
    (hN_ge : 1 / 24 ≤ N) (hm₀ : m₀ = max 1 (Nat.ceil (24 * N)))
    (hBu : ((min B m₀ : ℕ) : ℝ) * u ^ 2 ≤ 1 / 32)
    (hBD : 25 * ((min B m₀ : ℕ) : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ≤ 1)
    (hD_abs : 128 * ((min B m₀ : ℕ) : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ^ 2 ≤ u ^ 4)
    (P_tr : AdaptiveBatchProtocol (HalfFilled n) Out (min B m₀))
    (hle : ∀ τ : AdaptiveBatchProtocol.Transcript P_tr, AdaptiveBatchProtocol.transcriptCopies τ ≤ m₀)
    (names : StarDouble n → Out → Prop) [∀ j, DecidablePred (names j)]
    (hdisj : ∀ out : Out, ∀ j₁ j₂ : StarDouble n, names j₁ out → names j₂ out → j₁ = j₂)
    (hsucc : ∀ j : StarDouble n,
      have hW : ∑ s : StarDouble n, |singleWeight j u s| < 1 := by
        have := singleWeight_abs_sum j (lt_of_lt_of_le (by positivity) hu_lo).le
        linarith
      3 / 5 ≤ probEvent
        (AdaptiveBatchProtocol.transcriptLaw P_tr
          (symSupply (perturbState n (singleWeight j u) hW (card_halfFilled_pos n))))
        (fun τ => names j (AdaptiveBatchProtocol.transcriptOut τ))) :
    (1 / (10 ^ 15 : ℝ)) * L ^ 4 * Real.log ((n : ℝ) / L) / (B : ℝ) ≤ N := by
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
  let B' : ℕ := min B m₀
  have hB'_le : (B' : ℝ) ≤ (B : ℝ) := by exact_mod_cast (min_le_left B m₀)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hm₀_le : (m₀ : ℝ) ≤ 48 * N := by
    rw [hm₀]
    have h1 : 1 ≤ Nat.ceil (24 * N) := Nat.one_le_iff_ne_zero.mpr fun h0 => by
      have := Nat.ceil_eq_zero.mp h0; linarith
    rw [max_eq_right h1]
    have hceil : (Nat.ceil (24 * N) : ℝ) < 24 * N + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hstop := hellinger_stopping_nonlinear heven (by omega) P_tr hle hu_pos hu8 hBu hBD names hdisj hsucc
  set x : ℝ := (m₀ : ℝ) * (B' : ℝ) * u ^ 4
  have hx_nn : 0 ≤ x := by positivity
  have he9 : Real.exp 9 ≤ 20000 := by
    have he1 : Real.exp 1 ≤ 3 := real_exp_one_le_three
    have h9 : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h9]; calc (Real.exp 1) ^ 9 ≤ (3 : ℝ) ^ 9 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 9
      _ ≤ 20000 := by norm_num
  have hexp_le : Real.exp (if B' ≤ 1 then 0 else
      (4 * Real.exp 9) * (m₀ : ℝ) * (B' : ℝ) * u ^ 4 +
      128 * (m₀ : ℝ) * (B' : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2) ≤
      Real.exp (80001 * x) := by
    apply Real.exp_le_exp.mpr
    by_cases hB'1 : B' ≤ 1
    · rw [ite_eq_left hB'1]; positivity
    · rw [ite_eq_right hB'1]
      have h1 : (4 * Real.exp 9) * (m₀ : ℝ) * (B' : ℝ) * u ^ 4 ≤ 80000 * x := by
        dsimp only [x]; nlinarith [show 0 ≤ (m₀ : ℝ) * (B' : ℝ) * u ^ 4 by positivity]
      have h2 : 128 * (m₀ : ℝ) * (B' : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2 ≤ x := by
        have := mul_le_mul_of_nonneg_left hD_abs (show (0 : ℝ) ≤ (m₀ : ℝ) * (B' : ℝ) by positivity)
        dsimp only [x]
        linarith [show (m₀ : ℝ) * (B' : ℝ) * (128 * (B' : ℝ) ^ 2 / (Fintype.card (HalfFilled n) : ℝ) ^ 2) =
          128 * (m₀ : ℝ) * (B' : ℝ) ^ 3 / (Fintype.card (HalfFilled n) : ℝ) ^ 2 by ring]
      linarith
  have h14 : (1 / 4 : ℝ) ≤ Real.exp (80001 * x) * (64 / (n : ℝ) ^ 3 + 76800 * x / ((n : ℝ) ^ 2 * u ^ 2)) := by
    have hrew : 76800 * (m₀ : ℝ) * (B' : ℝ) * u ^ 2 / (n : ℝ) ^ 2 =
        76800 * x / ((n : ℝ) ^ 2 * u ^ 2) := by
      dsimp only [x]; field_simp [hu_pos.ne']
    rw [← hrew]
    exact hstop.trans (mul_le_mul_of_nonneg_right hexp_le (by positivity))
  -- Split into the two summands: at least one is `≥ 1 / 8`!
  have hlog_x : Real.log ((n : ℝ) / L) ≤ 80002 * x := by
    have hsum_split : (1 / 8 : ℝ) ≤ Real.exp (80001 * x) * (64 / (n : ℝ) ^ 3) ∨
        (1 / 8 : ℝ) ≤ Real.exp (80001 * x) * (76800 * x / ((n : ℝ) ^ 2 * u ^ 2)) := by
      rw [mul_add] at h14
      by_contra h; push Not at h; linarith
    rcases hsum_split with hcase1 | hcase2
    · -- Case 1: `exp(80001 x) ≥ n^3 / 512 ≥ n / L`!
      have hn44 : (44 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hge : (n : ℝ) / L ≤ Real.exp (80001 * x) := by
        have h1 : (n : ℝ) ^ 3 / 512 ≤ Real.exp (80001 * x) := by
          have hmul := mul_le_mul_of_nonneg_left hcase1 (show (0 : ℝ) ≤ (n : ℝ) ^ 3 / 64 by positivity)
          have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          rw [show (n : ℝ) ^ 3 / 64 * (Real.exp (80001 * x) * (64 / (n : ℝ) ^ 3)) =
              Real.exp (80001 * x) by field_simp [hn_ne]] at hmul
          linarith [show (n : ℝ) ^ 3 / 64 * (1 / 8 : ℝ) = (n : ℝ) ^ 3 / 512 by ring]
        have h2 : (n : ℝ) / L ≤ (n : ℝ) ^ 3 / 512 := by
          have hL1 : (n : ℝ) / L ≤ (n : ℝ) := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          have hn2sq : (44 : ℝ) * 44 ≤ (n : ℝ) ^ 2 := by nlinarith
          have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 3 / 512 := by nlinarith
          exact hL1.trans hn2
        exact h2.trans h1
      have hlog := Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < n)) (by linarith)) hge
      rw [Real.log_exp] at hlog
      linarith
    · -- Case 2: `exp(80002 x) ≥ x * exp(80001 x) ≥ n^2 u^2 / 614400 ≥ n / L`!
      have hxe : x * Real.exp (80001 * x) ≤ Real.exp (80002 * x) := by
        calc x * Real.exp (80001 * x)
            ≤ Real.exp x * Real.exp (80001 * x) :=
              mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x]) (Real.exp_pos _).le
          _ = Real.exp (x + 80001 * x) := (Real.exp_add _ _).symm
          _ = Real.exp (80002 * x) := by ring_nf
      have hnu : 24 * ((n : ℝ) / L) ≤ (n : ℝ) * u := by
        calc 24 * ((n : ℝ) / L) = (n : ℝ) * (24 / L) := by ring
          _ ≤ (n : ℝ) * u := mul_le_mul_of_nonneg_left hu_lo (Nat.cast_nonneg n)
      have hnu2 : 576 * ((n : ℝ) / L) ^ 2 ≤ (n : ℝ) ^ 2 * u ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hnu 2
        linarith [show (24 * ((n : ℝ) / L)) ^ 2 = 576 * ((n : ℝ) / L) ^ 2 by ring,
          show ((n : ℝ) * u) ^ 2 = (n : ℝ) ^ 2 * u ^ 2 by ring]
      have hge : (n : ℝ) / L ≤ Real.exp (80002 * x) := by
        have h1 : (n : ℝ) ^ 2 * u ^ 2 / 614400 ≤ x * Real.exp (80001 * x) := by
          have hmul := mul_le_mul_of_nonneg_left hcase2 (show (0 : ℝ) ≤ (n : ℝ) ^ 2 * u ^ 2 / 76800 by positivity)
          have hne : (n : ℝ) ^ 2 * u ^ 2 ≠ 0 := by positivity
          rw [show (n : ℝ) ^ 2 * u ^ 2 / 76800 * (Real.exp (80001 * x) * (76800 * x / ((n : ℝ) ^ 2 * u ^ 2))) =
              x * Real.exp (80001 * x) by field_simp [hne]] at hmul
          linarith [show (n : ℝ) ^ 2 * u ^ 2 / 76800 * (1 / 8 : ℝ) = (n : ℝ) ^ 2 * u ^ 2 / 614400 by ring]
        have h2 : (n : ℝ) / L ≤ (n : ℝ) ^ 2 * u ^ 2 / 614400 := by
          have hr : (136534 : ℝ) ≤ (n : ℝ) / L := by rw [le_div_iff₀ (by linarith)]; linarith
          have h3 : (n : ℝ) / L ≤ 576 * ((n : ℝ) / L) ^ 2 / 614400 := by nlinarith
          exact h3.trans (div_le_div_of_nonneg_right hnu2 (by norm_num))
        exact h2.trans (h1.trans hxe)
      have hlog := Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < n)) (by linarith)) hge
      rwa [Real.log_exp] at hlog
  -- Unpack `x = m₀ B' u^4 ≤ 48 N * B * (96^4 / L^4)`!
  have hu4_le : u ^ 4 ≤ (96 ^ 4 : ℝ) / L ^ 4 := by
    have h1 := pow_le_pow_left₀ hu_pos.le hu_hi 4
    simpa [div_pow] using h1
  have hx_le : x ≤ (48 * N) * (B : ℝ) * ((96 ^ 4 : ℝ) / L ^ 4) := by
    dsimp only [x]
    exact mul_le_mul (mul_le_mul hm₀_le hB'_le (Nat.cast_nonneg B') (by positivity))
      hu4_le (by positivity) (by positivity)
  have hbound : Real.log ((n : ℝ) / L) ≤ 80002 * (48 * N * (B : ℝ) * ((96 ^ 4 : ℝ) / L ^ 4)) := by
    have := mul_le_mul_of_nonneg_left hx_le (by norm_num : (0 : ℝ) ≤ 80002)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hbound (show (0 : ℝ) ≤ L ^ 4 / (B : ℝ) by positivity)
  have hL_ne : L ≠ 0 := by linarith
  have hB_ne : (B : ℝ) ≠ 0 := hB_pos.ne'
  rw [show L ^ 4 / (B : ℝ) * (80002 * (48 * N * (B : ℝ) * ((96 ^ 4 : ℝ) / L ^ 4))) =
      (80002 * 48 * (96 ^ 4 : ℝ)) * N by field_simp [hL_ne, hB_ne]] at hmul
  have hN0 : 0 ≤ N := by linarith
  have hcoef : (80002 * 48 * (96 ^ 4 : ℝ)) ≤ (10 ^ 15 : ℝ) := by norm_num
  have hmul2 : L ^ 4 * Real.log ((n : ℝ) / L) / (B : ℝ) ≤ (10 ^ 15 : ℝ) * N := by
    have hrew : L ^ 4 / (B : ℝ) * Real.log ((n : ℝ) / L) = L ^ 4 * Real.log ((n : ℝ) / L) / (B : ℝ) := by ring
    nlinarith only [hmul, hrew, hcoef, hN0]
  have hrew2 : (1 / (10 ^ 15 : ℝ)) * L ^ 4 * Real.log ((n : ℝ) / L) / (B : ℝ) =
      (1 / (10 ^ 15 : ℝ)) * (L ^ 4 * Real.log ((n : ℝ) / L) / (B : ℝ)) := by ring
  linarith

/-- Explicit large-`n` threshold lemma for any polynomial upper bound `L, δ⁻¹ ≤ n ^ C_poly`
    (`app_pool_lower.tex` L4–5, L92). Ensures `D = C(n, n/2)`
    dominates every polynomial factor in both Prop. K.2 AND App. K.6! -/
lemma exists_n0_pool_poly (C_poly : ℝ) (hC : 0 ≤ C_poly) :
    ∃ n₀ : ℕ, 64 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ (L δ : ℝ), 192 ≤ L → 0 < δ → δ ≤ 1 / 3 →
        L ≤ (n : ℝ) ^ C_poly → δ⁻¹ ≤ (n : ℝ) ^ C_poly →
        let D : ℝ := Fintype.card (HalfFilled n)
        let M_cap : ℝ := 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2
        25 * M_cap ^ 2 / D ≤ 1 / 10 ∧
        (1 / 2 : ℝ) * M_cap ^ 2 * (2 / D) + (Real.exp (M_cap ^ 2 * (2 / D) / 2) - 1) ≤ δ / 64 ∧
        M_cap ^ 2 * (5 + (n : ℝ) ^ 2) / D ≤ δ / 64 ∧
        16 * ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) * L ^ 2 * ((64 + 16 * (n : ℝ) ^ 2) / D) ≤ δ / 64 ∧
        2304 * M_cap ^ 2 / D ^ 2 ≤ (24 / L) ^ 4 ∧
        Nat.log 2 (Nat.floor (Real.sqrt (L / 48))) + 2 ≤ n := by
  have _ := hC
  set K : ℕ := Nat.ceil C_poly
  have hCK : C_poly ≤ (K : ℝ) := Nat.le_ceil C_poly
  -- Bound `D = choose n (n/2) ≥ 2^n / (n + 1)` against `A * n^(12 K + 20)`!
  obtain ⟨n₁, hn₁⟩ := exists_pow_two_div_ge_poly (12 * K + 20) (10 ^ 12 : ℝ)
  refine ⟨max n₁ 64, le_max_right _ _, fun n hn L δ hL hδ0 hδ1 hL_poly hδ_poly => ?_⟩
  intro D M_cap
  have hn64 : 64 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnR64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
  have hD_ge : (10 ^ 12 : ℝ) * (n : ℝ) ^ (12 * K + 20) ≤ D := by
    have h1 := hn₁ n hn1
    have h2 : (2 : ℝ) ^ n / ((n : ℝ) + 1) ≤ D := by
      dsimp only [D]; rw [card_halfFilled]; exact choose_half_ge_pow_div n
    exact h1.trans h2
  have hD_pos : 0 < D := by
    have : (0 : ℝ) < (10 ^ 12 : ℝ) * (n : ℝ) ^ (12 * K + 20) := by positivity
    linarith
  have hL_le : L ≤ (n : ℝ) ^ K :=
    hL_poly.trans (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hnR1 hCK)
  have hδi_le : δ⁻¹ ≤ (n : ℝ) ^ K :=
    hδ_poly.trans (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hnR1 hCK)
  have hlog_le : 1 + Real.log ((n : ℝ) / δ) ≤ 2 * (n : ℝ) ^ (K + 1) := by
    have h1 : Real.log ((n : ℝ) / δ) ≤ (n : ℝ) / δ := by
      have hpos : (0 : ℝ) < (n : ℝ) / δ := div_pos (by linarith) hδ0
      linarith [Real.log_le_sub_one_of_pos hpos]
    have h2 : (n : ℝ) / δ ≤ (n : ℝ) ^ (K + 1) := by
      rw [div_eq_mul_inv, pow_succ']
      exact mul_le_mul_of_nonneg_left hδi_le (by linarith)
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (K + 1) := one_le_pow₀ hnR1
    linarith
  have hM_le : M_cap ≤ 52 * (n : ℝ) ^ (3 * K + 3) := by
    dsimp only [M_cap]
    have h1 : 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) ≤
        50 * (n : ℝ) ^ (3 * K + 3) := by
      have hL2 : L ^ 2 ≤ (n : ℝ) ^ (2 * K) := by
        calc L ^ 2 ≤ ((n : ℝ) ^ K) ^ 2 := pow_le_pow_left₀ (by linarith) hL_le 2
          _ = (n : ℝ) ^ (2 * K) := by rw [← pow_mul]; ring_nf
      calc 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ))
          ≤ 25 * (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * K) * (2 * (n : ℝ) ^ (K + 1)) := by
            have hnn1 : 0 ≤ 1 + Real.log ((n : ℝ) / δ) := by
              have : 1 ≤ (n : ℝ) / δ := by rw [one_le_div hδ0]; linarith
              linarith [Real.log_nonneg this]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by positivity)) hlog_le hnn1 (by positivity)
        _ = 50 * (n : ℝ) ^ (3 * K + 3) := by
            rw [show (n : ℝ) ^ (3 * K + 3) = (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * K) * (n : ℝ) ^ (K + 1) by
              rw [← pow_add, ← pow_add]; congr 1; omega]
            ring
    have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) ^ (3 * K + 3) := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ (3 * K + 3) := one_le_pow₀ hnR1
      linarith
    linarith
  have hM_nn : 0 ≤ M_cap := by
    dsimp only [M_cap]
    have h1 : 1 ≤ (n : ℝ) / δ := by rw [one_le_div hδ0]; linarith
    have := Real.log_nonneg h1
    positivity
  have hM2_le : M_cap ^ 2 ≤ 2704 * (n : ℝ) ^ (6 * K + 6) := by
    calc M_cap ^ 2 ≤ (52 * (n : ℝ) ^ (3 * K + 3)) ^ 2 := pow_le_pow_left₀ hM_nn hM_le 2
      _ = 2704 * (n : ℝ) ^ (6 * K + 6) := by
          have h52 : (52 : ℝ) ^ 2 = 2704 := by norm_num
          rw [mul_pow, h52, ← pow_mul]; congr 2; omega
  have hpow_mono : ∀ a b : ℕ, a ≤ b → (n : ℝ) ^ a ≤ (n : ℝ) ^ b := fun a b hab =>
    pow_le_pow_right₀ hnR1 hab
  have hD_big_M : M_cap ^ 2 * (5 + (n : ℝ) ^ 2) / D ≤ δ / 1000 := by
    rw [div_le_iff₀ hD_pos]
    have h1 : M_cap ^ 2 * (5 + (n : ℝ) ^ 2) ≤ 10 ^ 5 * (n : ℝ) ^ (6 * K + 8) := by
      have h5n : 5 + (n : ℝ) ^ 2 ≤ 6 * (n : ℝ) ^ 2 := by nlinarith
      calc M_cap ^ 2 * (5 + (n : ℝ) ^ 2)
          ≤ (2704 * (n : ℝ) ^ (6 * K + 6)) * (6 * (n : ℝ) ^ 2) :=
            mul_le_mul hM2_le h5n (by positivity) (by positivity)
        _ = 16224 * (n : ℝ) ^ (6 * K + 8) := by rw [show (n : ℝ) ^ (6 * K + 8) = (n : ℝ) ^ (6 * K + 6) * (n : ℝ) ^ 2 by rw [← pow_add]]; ring
        _ ≤ 10 ^ 5 * (n : ℝ) ^ (6 * K + 8) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have h2 : (10 ^ 5 : ℝ) * (n : ℝ) ^ (6 * K + 8) ≤ (δ / 1000) * ((10 ^ 12 : ℝ) * (n : ℝ) ^ (12 * K + 20)) := by
      have hδ_ge : ((n : ℝ) ^ K)⁻¹ ≤ δ := by
        rw [inv_le_comm₀ (by positivity) hδ0]; exact hδi_le
      calc (10 ^ 5 : ℝ) * (n : ℝ) ^ (6 * K + 8)
          = (10 ^ 5 : ℝ) * (n : ℝ) ^ (6 * K + 8) * (((n : ℝ) ^ K)⁻¹ * (n : ℝ) ^ K) := by
              rw [inv_mul_cancel₀ (by positivity), mul_one]
        _ ≤ (10 ^ 5 : ℝ) * (n : ℝ) ^ (6 * K + 8) * (δ * (n : ℝ) ^ K) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ_ge (by positivity)) (by positivity)
        _ = (δ / 1000) * ((10 ^ 8 : ℝ) * (n : ℝ) ^ (7 * K + 8)) := by
              rw [show (n : ℝ) ^ (7 * K + 8) = (n : ℝ) ^ (6 * K + 8) * (n : ℝ) ^ K by rw [← pow_add]; congr 1; omega]
              ring
        _ ≤ (δ / 1000) * ((10 ^ 12 : ℝ) * (n : ℝ) ^ (12 * K + 20)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (by norm_num) (hpow_mono _ _ (by omega)) (by positivity) (by positivity)) (by positivity)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hD_ge (by positivity)))
  have hM2D : M_cap ^ 2 / D ≤ δ / 5000 := by
    have h5 : (5 : ℝ) ≤ 5 + (n : ℝ) ^ 2 := by nlinarith
    have h1 : 5 * (M_cap ^ 2 / D) ≤ M_cap ^ 2 * (5 + (n : ℝ) ^ 2) / D := by
      rw [← mul_div_assoc, mul_comm 5]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (sq_nonneg _)) hD_pos.le
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `25 M_cap^2 / D ≤ 1 / 10`
    rw [mul_div_assoc]; linarith
  · -- (2) `(1/2) M_cap^2 (2/D) + (exp(M_cap^2 (2/D) / 2) - 1) ≤ δ / 64`
    have hx : M_cap ^ 2 * (2 / D) / 2 = M_cap ^ 2 / D := by ring
    have h1 : (1 / 2 : ℝ) * M_cap ^ 2 * (2 / D) = M_cap ^ 2 / D := by ring
    rw [hx, h1]
    have hsmall : M_cap ^ 2 / D ≤ 1 / 2 := by linarith
    have hexp : Real.exp (M_cap ^ 2 / D) - 1 ≤ 2 * (M_cap ^ 2 / D) := by
      have hpos : 0 < 1 - M_cap ^ 2 / D := by linarith
      have hneg := Real.add_one_le_exp (-(M_cap ^ 2 / D))
      rw [Real.exp_neg] at hneg
      have hinv : Real.exp (M_cap ^ 2 / D) ≤ (1 - M_cap ^ 2 / D)⁻¹ := by
        have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos (M_cap ^ 2 / D)).le
        rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
        rw [← one_div, le_div_iff₀ hpos]
        linarith
      have halg : (1 - M_cap ^ 2 / D)⁻¹ ≤ 1 + 2 * (M_cap ^ 2 / D) := by
        rw [inv_le_iff_one_le_mul₀' hpos]
        nlinarith [sq_nonneg (M_cap ^ 2 / D), show 0 ≤ M_cap ^ 2 / D by positivity]
      linarith
    linarith
  · -- (3) `M_cap^2 * (5 + n^2) / D ≤ δ / 64`
    linarith
  · -- (4) `16 (n^4 + n^2) L^2 ((64 + 16 n^2) / D) ≤ δ / 64`
    have h1 : 16 * ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) * L ^ 2 * ((64 + 16 * (n : ℝ) ^ 2) / D) ≤
        (10 ^ 5 : ℝ) * (n : ℝ) ^ (2 * K + 6) / D := by
      have hL2 : L ^ 2 ≤ (n : ℝ) ^ (2 * K) := by
        calc L ^ 2 ≤ ((n : ℝ) ^ K) ^ 2 := pow_le_pow_left₀ (by linarith) hL_le 2
          _ = (n : ℝ) ^ (2 * K) := by rw [← pow_mul]; ring_nf
      have hn42 : (n : ℝ) ^ 4 + (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 4 := by
        linarith [hpow_mono 2 4 (by omega)]
      have h20 : 64 + 16 * (n : ℝ) ^ 2 ≤ 17 * (n : ℝ) ^ 2 := by nlinarith
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hD_pos.le
      calc 16 * ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) * L ^ 2 * (64 + 16 * (n : ℝ) ^ 2)
          ≤ 16 * (2 * (n : ℝ) ^ 4) * (n : ℝ) ^ (2 * K) * (17 * (n : ℝ) ^ 2) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hn42 (by norm_num)) hL2 (by positivity) (by positivity))
              h20 (by positivity) (by positivity)
        _ = 544 * (n : ℝ) ^ (2 * K + 6) := by
            rw [show (n : ℝ) ^ (2 * K + 6) = (n : ℝ) ^ 4 * (n : ℝ) ^ (2 * K) * (n : ℝ) ^ 2 by
              rw [← pow_add, ← pow_add]; congr 1; omega]
            ring
        _ ≤ (10 ^ 5 : ℝ) * (n : ℝ) ^ (2 * K + 6) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    refine h1.trans ?_
    rw [div_le_iff₀ hD_pos]
    have hδ_ge : ((n : ℝ) ^ K)⁻¹ ≤ δ := by rw [inv_le_comm₀ (by positivity) hδ0]; exact hδi_le
    calc (10 ^ 5 : ℝ) * (n : ℝ) ^ (2 * K + 6)
        = (10 ^ 5 : ℝ) * (n : ℝ) ^ (2 * K + 6) * (((n : ℝ) ^ K)⁻¹ * (n : ℝ) ^ K) := by
            rw [inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (10 ^ 5 : ℝ) * (n : ℝ) ^ (2 * K + 6) * (δ * (n : ℝ) ^ K) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ_ge (by positivity)) (by positivity)
      _ = (δ / 64) * ((64 * 10 ^ 5 : ℝ) * (n : ℝ) ^ (3 * K + 6)) := by
            rw [show (n : ℝ) ^ (3 * K + 6) = (n : ℝ) ^ (2 * K + 6) * (n : ℝ) ^ K by rw [← pow_add]; congr 1; omega]
            ring
      _ ≤ (δ / 64) * ((10 ^ 12 : ℝ) * (n : ℝ) ^ (12 * K + 20)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (by norm_num) (hpow_mono _ _ (by omega)) (by positivity) (by positivity)) (by positivity)
      _ ≤ (δ / 64) * D := mul_le_mul_of_nonneg_left hD_ge (by positivity)
  · -- (5) `2304 M_cap^2 / D^2 ≤ (24 / L)^4`
    have hL4 : L ^ 4 ≤ (n : ℝ) ^ (4 * K) := by
      calc L ^ 4 ≤ ((n : ℝ) ^ K) ^ 4 := pow_le_pow_left₀ (by linarith) hL_le 4
        _ = (n : ℝ) ^ (4 * K) := by rw [← pow_mul]; ring_nf
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hD_pos) (by positivity)]
    have hD2 : (10 ^ 24 : ℝ) * (n : ℝ) ^ (24 * K + 40) ≤ D ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hD_ge 2
      simpa [mul_pow, ← pow_mul] using hsq.trans' (by
        have : ((10 ^ 12 : ℝ) * (n : ℝ) ^ (12 * K + 20)) ^ 2 = (10 ^ 24 : ℝ) * (n : ℝ) ^ (24 * K + 40) := by
          have h10 : ((10 ^ 12 : ℝ)) ^ 2 = (10 ^ 24 : ℝ) := by norm_num
          rw [mul_pow, h10, ← pow_mul]; congr 2; omega
        exact this.ge)
    calc 2304 * M_cap ^ 2 * L ^ 4
        ≤ 2304 * (2704 * (n : ℝ) ^ (6 * K + 6)) * (n : ℝ) ^ (4 * K) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM2_le (by norm_num)) hL4 (by positivity) (by positivity)
      _ = (2304 * 2704 : ℝ) * (n : ℝ) ^ (10 * K + 6) := by
          rw [show (n : ℝ) ^ (10 * K + 6) = (n : ℝ) ^ (6 * K + 6) * (n : ℝ) ^ (4 * K) by rw [← pow_add]; congr 1; omega]; ring
      _ ≤ (24 ^ 4 : ℝ) * ((10 ^ 24 : ℝ) * (n : ℝ) ^ (24 * K + 40)) := by
          rw [← mul_assoc]
          exact mul_le_mul (by norm_num) (hpow_mono _ _ (by omega)) (by positivity) (by positivity)
      _ ≤ (24 ^ 4 : ℝ) * D ^ 2 := mul_le_mul_of_nonneg_left hD2 (by norm_num)
  · -- (6) `Nat.log 2 ⌊√(L / 48)⌋ + 2 ≤ n` (for App. K.6 `e_q + 2 ≤ n`!)
    have hfl_le : (Nat.floor (Real.sqrt (L / 48)) : ℝ) ≤ (2 : ℝ) ^ (n - 2) := by
      have h1 : (Nat.floor (Real.sqrt (L / 48)) : ℝ) ≤ Real.sqrt (L / 48) :=
        Nat.floor_le (Real.sqrt_nonneg _)
      have h2 : Real.sqrt (L / 48) ≤ L := by
        have hsq : L / 48 ≤ L ^ 2 := by nlinarith
        calc Real.sqrt (L / 48) ≤ Real.sqrt (L ^ 2) := Real.sqrt_le_sqrt hsq
          _ = L := Real.sqrt_sq (by linarith)
      have h3 : (n : ℝ) ^ K ≤ (2 : ℝ) ^ (n - 2) := by
        have h2n := hn₁ n hn1
        have hpow_split : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
          have : n = 2 + (n - 2) := by omega
          conv_lhs => rw [this, pow_add]; norm_num
        have hmul := mul_le_mul_of_nonneg_right h2n (show (0 : ℝ) ≤ (n : ℝ) + 1 by linarith)
        rw [div_mul_cancel₀ _ (by linarith : (n : ℝ) + 1 ≠ 0), hpow_split] at hmul
        have h4 : 4 * (n : ℝ) ^ K ≤ (10 ^ 12 : ℝ) * (n : ℝ) ^ (12 * K + 20) * ((n : ℝ) + 1) := by
          have h1' : (n : ℝ) ^ K ≤ (n : ℝ) ^ (12 * K + 20) := hpow_mono K (12 * K + 20) (by omega)
          have h2' : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
          nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ)) K]
        linarith
      exact h1.trans (h2.trans (hL_le.trans h3))
    have hnat : Nat.floor (Real.sqrt (L / 48)) < 2 ^ (n - 1) := by
      have hlt : (Nat.floor (Real.sqrt (L / 48)) : ℝ) < (2 : ℝ) ^ (n - 1) := by
        have h2 : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
          have : n - 1 = 1 + (n - 2) := by omega
          rw [this, pow_add, pow_one]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - 2) := by positivity
        linarith
      exact_mod_cast hlt
    have hlog_lt : Nat.log 2 (Nat.floor (Real.sqrt (L / 48))) < n - 1 :=
      (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) (by
        have h2 := sqrt_div_48_ge_two hL
        have hfl2 : 2 ≤ Nat.floor (Real.sqrt (L / 48)) := Nat.le_floor h2
        omega)).mpr hnat
    omega

private lemma pool_batches_big_N {n B : ℕ} (hn : 64 ≤ n) (hB1 : 1 ≤ B)
    {δ L N : ℝ} (hL : 192 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (hN_big : (n : ℝ) ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N) :
    let s := min (n : ℝ) L
    let c_pool : ℝ := (1 : ℝ) / (10 : ℝ) ^ 22
    (c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
     c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (s / δ) ≤ N ∧
     c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ)) ≤ N) ∧
    (c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
     c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ) ≤ N ∧
     c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ)) ≤ N) := by
  intro s c_pool
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hB1R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith only [hB1R]
  have hs_pos : 0 < s := lt_min (by linarith only [hn1]) (by linarith only [hL])
  have hs_le_n : s ≤ (n : ℝ) := min_le_left _ _
  have hs2_le_n2 : s ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hs_pos.le hs_le_n 2
  have hlog_nd_pos : 0 < Real.log ((n : ℝ) / δ) := by
    apply Real.log_pos; rw [one_lt_div hδ0]
    have : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [this, hδ1]
  have hlog_sd_pos : 0 < Real.log (s / δ) := by
    apply Real.log_pos; rw [one_lt_div hδ0]
    have hs64 : (64 : ℝ) ≤ s := le_min (by exact_mod_cast hn) (by linarith only [hL])
    linarith only [hs64, hδ1]
  have hlog_1d_pos : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith only [hδ1])
  have hlog_sd_le : Real.log (s / δ) ≤ Real.log ((n : ℝ) / δ) :=
    Real.log_le_log (div_pos hs_pos hδ0) (div_le_div_of_nonneg_right hs_le_n hδ0.le)
  have hlog_1d_le : Real.log (1 / δ) ≤ Real.log ((n : ℝ) / δ) :=
    Real.log_le_log (div_pos zero_lt_one hδ0) (div_le_div_of_nonneg_right hn1 hδ0.le)
  have hlog_nsd_le : Real.log ((n : ℝ) / (s * δ)) ≤ Real.log ((n : ℝ) / δ) := by
    have hs1 : (1 : ℝ) ≤ s := le_min hn1 (by linarith only [hL])
    apply Real.log_le_log (div_pos (by linarith only [hn1]) (mul_pos hs_pos hδ0))
    rw [div_le_div_iff₀ (mul_pos hs_pos hδ0) hδ0]
    have h1 : δ ≤ s * δ := by nlinarith only [hs1, hδ0]
    exact mul_le_mul_of_nonneg_left h1 (by linarith only [hn1])
  have hc1 : c_pool ≤ 1 / 2 := by dsimp only [c_pool]; norm_num
  have hc_nn : 0 ≤ c_pool := by dsimp only [c_pool]; positivity
  have h1 : L ^ 2 * Real.log ((n : ℝ) / δ) ≤ (n : ℝ) ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) := by
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
    have hnn := mul_nonneg (sq_nonneg L) hlog_nd_pos.le
    nlinarith only [hn2, hnn]
  have h2 : s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ) ≤ (n : ℝ) ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) := by
    calc s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ)
        ≤ s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hB1R
      _ = s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) := div_one _
      _ ≤ (n : ℝ) ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs2_le_n2 (sq_nonneg L)) hlog_nd_pos.le
  have h3 : s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ) ≤ (n : ℝ) ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) := by
    calc s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ)
        ≤ s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_nsd_le (by positivity)) hB_pos.le
      _ ≤ _ := h2
  have hnn_main : 0 ≤ (n : ℝ) ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) := by positivity
  have hnn_L : 0 ≤ L ^ 2 * Real.log ((n : ℝ) / δ) := mul_nonneg (sq_nonneg L) hlog_nd_pos.le
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · nlinarith only [hc1, hc_nn, h1, hN_big, hnn_L]
  · have hsd : (n : ℝ) ^ 2 * L ^ 2 * Real.log (s / δ) ≤ (n : ℝ) ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) :=
      mul_le_mul_of_nonneg_left hlog_sd_le (by positivity)
    have hnn_sd : 0 ≤ (n : ℝ) ^ 2 * L ^ 2 * Real.log (s / δ) := by positivity
    nlinarith only [hc1, hc_nn, hsd, hN_big, hnn_sd]
  · nlinarith only [hc1, hc_nn, h1, h2, hN_big, hnn_main]
  · nlinarith only [hc1, hc_nn, h1, hN_big, hnn_L]
  · have h1d : (n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ) ≤ (n : ℝ) ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) :=
      mul_le_mul_of_nonneg_left hlog_1d_le (by positivity)
    have hnn_1d : 0 ≤ (n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ) := by positivity
    nlinarith only [hc1, hc_nn, h1d, hN_big, hnn_1d]
  · nlinarith only [hc1, hc_nn, h1, h3, hN_big, hnn_main]

private lemma pool_batches_log_nL_le_n2 {n : ℕ} (hn : 64 ≤ n) {L : ℝ} (hL : 192 ≤ L) (hLn : L ≤ (n : ℝ)) :
    L ^ 2 * Real.log ((n : ℝ) / L) ≤ (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 : Real.log ((n : ℝ) / L) ≤ (n : ℝ) / L := by
    have := Real.log_le_sub_one_of_pos (div_pos hn_pos (by linarith only [hL]))
    linarith only [this]
  calc L ^ 2 * Real.log ((n : ℝ) / L)
      ≤ L ^ 2 * ((n : ℝ) / L) := mul_le_mul_of_nonneg_left h1 (sq_nonneg L)
    _ = L * (n : ℝ) := by field_simp [show L ≠ 0 by linarith only [hL]]
    _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hLn (Nat.cast_nonneg n)
    _ = (n : ℝ) ^ 2 := (sq _).symm

private lemma pool_batches_m0_cap {n B : ℕ} (hn : 64 ≤ n) {δ u L N : ℝ}
    (hL : 192 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) (hu_lo : 24 / L ≤ u) (hN_nn : 0 ≤ N)
    (hD_caps :
      let D : ℝ := Fintype.card (HalfFilled n)
      let M_cap : ℝ := 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2
      25 * M_cap ^ 2 / D ≤ 1 / 10 ∧
      2304 * M_cap ^ 2 / D ^ 2 ≤ (24 / L) ^ 4)
    (hN_lt : N < (n : ℝ) ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ)) :
    let D : ℝ := Fintype.card (HalfFilled n)
    let M_cap : ℝ := 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2
    let m₀ := max 1 (Nat.ceil (24 * N))
    (m₀ : ℝ) ≤ M_cap ∧
    25 * (m₀ : ℝ) ^ 2 / D ≤ 1 / 10 ∧
    25 * ((min B m₀ : ℕ) : ℝ) ^ 2 / D ≤ 1 ∧
    2304 * ((min B m₀ : ℕ) : ℝ) ^ 2 / D ^ 2 ≤ u ^ 4 ∧
    128 * ((min B m₀ : ℕ) : ℝ) ^ 2 / D ^ 2 ≤ u ^ 4 := by
  intro D M_cap m₀
  have hlog_nd_pos : 0 < Real.log ((n : ℝ) / δ) := by
    apply Real.log_pos; rw [one_lt_div hδ0]
    have : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [this, hδ1]
  have hm₀_le : (m₀ : ℝ) ≤ M_cap := by
    have hceil : (Nat.ceil (24 * N) : ℝ) < 24 * N + 1 := Nat.ceil_lt_add_one (by linarith only [hN_nn])
    have hm1 : (m₀ : ℝ) ≤ max (1 : ℝ) (24 * N + 1) := by
      dsimp only [m₀]; rw [Nat.cast_max, Nat.cast_one]; exact max_le_max_left (1 : ℝ) hceil.le
    have hmax : max (1 : ℝ) (24 * N + 1) = 24 * N + 1 := max_eq_right (by linarith only [hN_nn])
    rw [hmax] at hm1
    dsimp only [M_cap]
    have hnn1 : (0 : ℝ) ≤ (n : ℝ) ^ 2 * L ^ 2 := by positivity
    nlinarith only [hm1, hN_lt, hlog_nd_pos, hnn1]
  have hB'm₀ : ((min B m₀ : ℕ) : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (min_le_right B m₀)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (card_halfFilled_pos n)
  have hm2 : (m₀ : ℝ) ^ 2 ≤ M_cap ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m₀) hm₀_le 2
  have hB'2 : ((min B m₀ : ℕ) : ℝ) ^ 2 ≤ M_cap ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hB'm₀.trans hm₀_le) 2
  have h24u4 : (24 / L) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by positivity) hu_lo 4
  have h128 : 128 * ((min B m₀ : ℕ) : ℝ) ^ 2 ≤ 2304 * M_cap ^ 2 := by
    nlinarith only [hB'2, sq_nonneg M_cap]
  refine ⟨hm₀_le, ?_, ?_, ?_, ?_⟩
  · exact (div_le_div_of_nonneg_right (by linarith only [hm2]) hD_pos.le).trans hD_caps.1
  · exact (div_le_div_of_nonneg_right (by linarith only [hB'2]) hD_pos.le).trans (hD_caps.1.trans (by norm_num))
  · exact ((div_le_div_of_nonneg_right (by linarith only [hB'2]) (sq_pos_of_pos hD_pos).le).trans hD_caps.2).trans h24u4
  · exact ((div_le_div_of_nonneg_right h128 (sq_pos_of_pos hD_pos).le).trans hD_caps.2).trans h24u4

private lemma pool_batches_large_B {n B : ℕ} (hn : 64 ≤ n) (hB1 : 1 ≤ B)
    {δ L N : ℝ} (hL : 192 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (hunr : (1 / (7100000 : ℝ)) * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N)
    (hB_big : L ^ 2 / 294912 ≤ (B : ℝ)) :
    let s := min (n : ℝ) L
    let c_pool : ℝ := (1 : ℝ) / (10 : ℝ) ^ 22
    c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ)) ≤ N ∧
    c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ)) ≤ N := by
  intro s c_pool
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hs_pos : 0 < s := lt_min (by linarith only [hn1]) (by linarith only [hL])
  have hlog_nd_pos : 0 < Real.log ((n : ℝ) / δ) := by
    apply Real.log_pos; rw [one_lt_div hδ0]
    have : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [this, hδ1]
  have hsL2 : s ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hs_pos.le (min_le_right _ _) 2
  have hdiv : s ^ 2 / (B : ℝ) ≤ 294912 := by
    rw [div_le_iff₀ hB_pos]
    calc s ^ 2 ≤ L ^ 2 := hsL2
      _ = 294912 * (L ^ 2 / 294912) := by ring
      _ ≤ 294912 * (B : ℝ) := mul_le_mul_of_nonneg_left hB_big (by norm_num)
  have hterm1 : s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ) ≤
      294912 * (L ^ 2 * Real.log ((n : ℝ) / δ)) := by
    rw [show s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ) =
      (s ^ 2 / (B : ℝ)) * (L ^ 2 * Real.log ((n : ℝ) / δ)) by ring]
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  have hlog_nsd_le : Real.log ((n : ℝ) / (s * δ)) ≤ Real.log ((n : ℝ) / δ) := by
    have hs1 : (1 : ℝ) ≤ s := le_min hn1 (by linarith only [hL])
    apply Real.log_le_log (div_pos (by linarith only [hn1]) (mul_pos hs_pos hδ0))
    rw [div_le_div_iff₀ (mul_pos hs_pos hδ0) hδ0]
    have h1 : δ ≤ s * δ := by nlinarith only [hs1, hδ0]
    exact mul_le_mul_of_nonneg_left h1 (by linarith only [hn1])
  have hterm2 : s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ) ≤
      294912 * (L ^ 2 * Real.log ((n : ℝ) / δ)) := by
    calc s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ)
        ≤ s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_nsd_le (by positivity)) hB_pos.le
      _ ≤ _ := hterm1
  have hc_small : c_pool * 294913 ≤ 1 / (7100000 : ℝ) := by dsimp only [c_pool]; norm_num
  have hc_nn : 0 ≤ c_pool := by dsimp only [c_pool]; positivity
  have hnn : 0 ≤ L ^ 2 * Real.log ((n : ℝ) / δ) := mul_nonneg (sq_nonneg L) hlog_nd_pos.le
  constructor
  · nlinarith only [hunr, hterm1, hc_small, hc_nn, hnn]
  · nlinarith only [hunr, hterm2, hc_small, hc_nn, hnn]

private lemma pool_batches_listMag_of_transfer {n B d : ℕ}
    (heven : Even n) (hn : 64 ≤ n) (hB1 : 1 ≤ B)
    {lamH ε δ u L N : ℝ} (hL_def : L = lamH / ε) (hL : 192 ≤ L) (hlam : 0 < lamH) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (hu_lo : 24 / L ≤ u) (hu_hi : u ≤ 96 / L) (hu8 : u ≤ 1 / 8)
    (hd2 : 2 ≤ d) (hd_n : d ≤ n) (hdu : (d : ℝ) * u ≤ 1 / 4)
    (hd_cond : d = n ∨ L / 192 ≤ (d : ℝ) ^ 2)
    (hN_nn : 0 ≤ N)
    {Fam : Set (Ket (HalfFilled n))}
    (hD_caps :
      let D : ℝ := Fintype.card (HalfFilled n)
      let M_cap : ℝ := 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2
      25 * M_cap ^ 2 / D ≤ 1 / 10 ∧
      2304 * M_cap ^ 2 / D ^ 2 ≤ (24 / L) ^ 4)
    (htrans_all : ∀ m₀ : ℕ, (m₀ : ℝ) ≤ 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2 →
      PoolEnsembleTransfer n d m₀ lamH ε δ u Fam)
    (P : AdaptiveBatchProtocol (QubitVec n) (PoolGate n → ℝ) B)
    (hP : IsPoolListMagProtocol n B lamH ε δ N Fam P) :
    let s := min (n : ℝ) L
    let c_pool : ℝ := (1 : ℝ) / (10 : ℝ) ^ 22
    c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
    (B = 1 → c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (s / δ) ≤ N) ∧
    c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ)) ≤ N := by
  intro s c_pool
  by_cases hN_big : (n : ℝ) ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N
  · rcases (pool_batches_big_N hn hB1 hL hδ0 hδ1 hN_big).1 with ⟨h1, h2, h3⟩
    exact ⟨h1, fun _ => h2, h3⟩
  · push Not at hN_big
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hlog_nd_pos : 0 < Real.log ((n : ℝ) / δ) := by
      apply Real.log_pos; rw [one_lt_div hδ0]
      have : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [this, hδ1]
    have hlog_sd_pos : 0 < Real.log (s / δ) := by
      apply Real.log_pos; rw [one_lt_div hδ0]
      have hs64 : (64 : ℝ) ≤ s := le_min (by exact_mod_cast hn) (by linarith only [hL])
      linarith only [hs64, hδ1]
    set m₀ : ℕ := max 1 (Nat.ceil (24 * N))
    rcases pool_batches_m0_cap (B := B) hn hL hδ0 hδ1 hu_lo hN_nn hD_caps hN_big with
      ⟨hm₀_le_cap, hm₀D, hBD, hD_abs, hD_abs2⟩
    have htrans := htrans_all m₀ hm₀_le_cap
    have hm₀_pos : 1 ≤ m₀ := le_max_left _ _
    have hm₀_ge : 24 * N ≤ (m₀ : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 (Nat.ceil (24 * N)))
    let P_sec := restrictProtocolToSector P
    let P_tr := truncateProtocol m₀ m₀ le_rfl P_sec
    have hle_tr := truncateProtocol_copies_le m₀ m₀ le_rfl P_sec
    have hr_bounds := card_starDouble_bounds heven (by omega : 8 ≤ n)
    obtain ⟨a⟩ : Nonempty (StarDouble n) := Fintype.card_pos_iff.mp (by omega)
    have hadm_a : AdmissiblePoolWeight n d u (singleWeight a u) :=
      singleWeight_admissible (by omega) hu_pos hu8 a
    have hWa : ∑ s : StarDouble n, |singleWeight a u s| < 1 := by linarith [hadm_a.2.2]
    have hadm_aj : ∀ j : StarDouble n, j ≠ a →
        AdmissiblePoolWeight n d u (addWeight (singleWeight a u) j (2 * u)) :=
      fun j hj => addWeight_singleWeight_admissible hd2 hu_pos hu8 a j hj
    have hWaj : ∀ j : StarDouble n, ∑ s : StarDouble n, |addWeight (singleWeight a u) j (2 * u) s| < 1 := by
      intro j
      have htri : ∑ s : StarDouble n, |addWeight (singleWeight a u) j (2 * u) s| ≤
          (∑ s : StarDouble n, |singleWeight a u s|) + 2 * u := by
        calc ∑ s, |singleWeight a u s + if s = j then 2 * u else 0|
            ≤ ∑ s, (|singleWeight a u s| + |if s = j then 2 * u else 0|) := Finset.sum_le_sum fun s _ => abs_add_le _ _
          _ = (∑ s, |singleWeight a u s|) + ∑ s, if s = j then |2 * u| else 0 := by
              rw [Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
          _ = (∑ s, |singleWeight a u s|) + 2 * u := by simp [abs_of_pos (by positivity : 0 < 2 * u)]
      linarith [hadm_a.2.2]
    let e_tr := Fintype.equivFin (AdaptiveBatchProtocol.Transcript P_tr)
    let Λ_all : POVM (Fin (Fintype.card (AdaptiveBatchProtocol.Transcript P_tr))) (Fin m₀ → HalfFilled n) :=
      { mats := fun i => transcriptEffect P_tr m₀ hle_tr (e_tr.symm i)
        nonneg := fun i => transcriptEffect_nonneg P_tr m₀ hle_tr (e_tr.symm i)
        normalized := by
          rw [Equiv.sum_comp e_tr.symm (fun τ => transcriptEffect P_tr m₀ hle_tr τ)]
          exact transcriptEffect_sum_eq_one P_tr m₀ hle_tr }
    let isStrictMax : StarDouble n → (PoolGate n → ℝ) → Prop :=
      fun j est => ∀ t : StarDouble n, t ≠ j → |est t.toPoolGate| < |est j.toPoolGate|
    let E_unr : StarDouble n → Fin (Fintype.card (AdaptiveBatchProtocol.Transcript P_tr)) → Prop :=
      fun j i => liftOptionPred (isStrictMax j) (AdaptiveBatchProtocol.transcriptOut (e_tr.symm i))
    have hdisj_unr : ∀ i j₁ j₂, E_unr j₁ i → E_unr j₂ i → j₁ = j₂ := by
      intro i j₁ j₂ h1 h2; dsimp only [E_unr] at h1 h2
      cases ho : AdaptiveBatchProtocol.transcriptOut (e_tr.symm i) with
      | none => rw [ho] at h1; exact False.elim h1
      | some est =>
          rw [ho] at h1 h2; by_contra hne
          have hlt1 := h1 j₂ (Ne.symm hne)
          have hlt2 := h2 j₁ hne
          linarith only [hlt1, hlt2]
    have hbad_a_unr : probEvent (Λ_all.measure (symState m₀
        (perturbState n (singleWeight a u) hWa (card_halfFilled_pos n))))
        (fun i => ∃ j : StarDouble n, j ≠ a ∧ E_unr j i) ≤ 5 * δ / 4 := by
      have htr := transfer_event_bounds hδ0 hδ1 hm₀_pos hm₀_ge P (singleWeight a u) hadm_a htrans
        (isStrictMax a) (fun est => ∃ j : StarDouble n, j ≠ a ∧ isStrictMax j est)
        (fun ψ hψ hgood => by
          rcases hP ψ hψ with ⟨hN_ψ, hsucc_ψ⟩
          have hgood_max : 1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P
              (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
              (fun τ => isStrictMax a (AdaptiveBatchProtocol.transcriptOut τ)) :=
            hsucc_ψ.trans (probEvent_mono _ fun τ hτ =>
              good_draw_list_identifies_max heven (by omega) hlam hε (show 24 / (lamH / ε) ≤ u by rw [← hL_def]; exact hu_lo)
                (singleWeight a u) hWa a (by simp [singleWeight])
                (fun t ht => by simp [singleWeight, ht]) ψ hgood _ hτ)
          refine ⟨hN_ψ, hgood_max, ?_⟩
          have hdisj' : ∀ est, (∃ j : StarDouble n, j ≠ a ∧ isStrictMax j est) → ¬ isStrictMax a est := by
            rintro est ⟨j, hja, hj⟩ ha; linarith [hj a hja.symm, ha j hja]
          have hle := probEvent_mono (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
            (fun τ (h : ∃ j : StarDouble n, j ≠ a ∧ isStrictMax j (AdaptiveBatchProtocol.transcriptOut τ)) =>
              hdisj' _ h)
          have hc := probEvent_compl (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
            (fun τ => isStrictMax a (AdaptiveBatchProtocol.transcriptOut τ))
          linarith only [hgood_max, hle, hc])
      rw [probEvent_congr _
        (E₂ := fun i => liftOptionPred (fun est => ∃ j : StarDouble n, j ≠ a ∧ isStrictMax j est)
          (AdaptiveBatchProtocol.transcriptOut (e_tr.symm i)))
        (fun i => by
          dsimp only [E_unr]
          cases AdaptiveBatchProtocol.transcriptOut (e_tr.symm i) <;> simp [liftOptionPred]),
        collapseToSingleStep_measure_event P_tr m₀ hle_tr _
          (F := fun τ => liftOptionPred (fun est => ∃ j : StarDouble n, j ≠ a ∧ isStrictMax j est)
            (AdaptiveBatchProtocol.transcriptOut τ))]
      exact htr.2.2
    have hsucc_j_unr : ∀ j : StarDouble n, j ≠ a →
        3 / 5 ≤ probEvent (Λ_all.measure (symState m₀
          (perturbState n (addWeight (singleWeight a u) j (2 * u)) (hWaj j) (card_halfFilled_pos n))))
          (E_unr j) := by
      intro j hj
      have htr := transfer_event_bounds hδ0 hδ1 hm₀_pos hm₀_ge P
        (addWeight (singleWeight a u) j (2 * u)) (hadm_aj j hj) htrans
        (isStrictMax j) (fun est => ¬ isStrictMax j est)
        (fun ψ hψ hgood => by
          rcases hP ψ hψ with ⟨hN_ψ, hsucc_ψ⟩
          have hgood_max : 1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P
              (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
              (fun τ => isStrictMax j (AdaptiveBatchProtocol.transcriptOut τ)) :=
            hsucc_ψ.trans (probEvent_mono _ fun τ hτ =>
              good_draw_list_identifies_max heven (by omega) hlam hε (show 24 / (lamH / ε) ≤ u by rw [← hL_def]; exact hu_lo)
                (addWeight (singleWeight a u) j (2 * u)) (hWaj j) j
                (by unfold addWeight singleWeight; simp [hj]; linarith)
                (fun t ht => by
                  unfold addWeight singleWeight
                  by_cases hta : t = a
                  · subst hta; simp [hj, hj.symm, abs_of_pos hu_pos]; linarith
                  · simp [hj, hta, ht]; linarith) ψ hgood _ hτ)
          refine ⟨hN_ψ, hgood_max, ?_⟩
          have hc := probEvent_compl (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
            (fun τ => isStrictMax j (AdaptiveBatchProtocol.transcriptOut τ))
          linarith only [hgood_max, hc])
      rw [probEvent_congr _
        (E₂ := fun i => liftOptionPred (isStrictMax j) (AdaptiveBatchProtocol.transcriptOut (e_tr.symm i)))
        (fun _ => Iff.rfl),
        collapseToSingleStep_measure_event P_tr m₀ hle_tr _
          (F := fun τ => liftOptionPred (isStrictMax j) (AdaptiveBatchProtocol.transcriptOut τ))]
      exact htr.2.1
    rcases unrestricted_pool_lb_core heven (by omega) hL hδ0 hδ1 hu_lo hu_hi hu8 hN_nn rfl hm₀D Λ_all a E_unr
        hdisj_unr hWa hWaj hbad_a_unr hsucc_j_unr with ⟨hN_ge, hunr⟩
    have hc_unr : c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N := by
      have hc1 : c_pool ≤ 1 / (7100000 : ℝ) := by dsimp only [c_pool]; norm_num
      have hnn := mul_nonneg (sq_nonneg L) hlog_nd_pos.le
      nlinarith only [hunr, hc1, hnn]
    refine ⟨hc_unr, ?_, ?_⟩
    · intro hB_eq1
      have hBu : ((min B m₀ : ℕ) : ℝ) * u ^ 2 ≤ 1 / 8 := by
        have : min B m₀ = 1 := by rw [hB_eq1]; exact min_eq_left hm₀_pos
        rw [this, Nat.cast_one, one_mul]; nlinarith only [hu_pos, hu8]
      have hdel := (deletion_pool_lb heven (by omega) hB1 hL_def hL hlam hε hδ0 hδ1
        hu_lo hu_hi hu8 hd2 hd_n hdu hd_cond hN_ge rfl hBu hBD hD_abs P hP htrans).1 hB_eq1
      have hc1 : c_pool ≤ 1 / (10 ^ 14 : ℝ) := by dsimp only [c_pool]; norm_num
      have hnn := mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) ^ 2 * L ^ 2 by positivity) hlog_sd_pos.le
      nlinarith only [hdel, hc1, hnn]
    · by_cases hB_eq1 : B = 1
      · have hBu : ((min B m₀ : ℕ) : ℝ) * u ^ 2 ≤ 1 / 8 := by
          have : min B m₀ = 1 := by rw [hB_eq1]; exact min_eq_left hm₀_pos
          rw [this, Nat.cast_one, one_mul]; nlinarith only [hu_pos, hu8]
        have hdel := (deletion_pool_lb heven (by omega) hB1 hL_def hL hlam hε hδ0 hδ1
          hu_lo hu_hi hu8 hd2 hd_n hdu hd_cond hN_ge rfl hBu hBD hD_abs P hP htrans).1 hB_eq1
        have hdom : s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ) ≤
            2 * ((n : ℝ) ^ 2 * L ^ 2 * Real.log (s / δ)) := by
          rw [hB_eq1, Nat.cast_one, div_one]
          by_cases hLn : L ≤ (n : ℝ)
          · have hsL : s = L := min_eq_right hLn
            have hsplit : Real.log ((n : ℝ) / δ) = Real.log (L / δ) + Real.log ((n : ℝ) / L) := by
              rw [← Real.log_mul (div_pos (by linarith only [hL]) hδ0).ne'
                (div_pos (show (0 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 0 < n)) (by linarith only [hL])).ne']
              congr 1; field_simp [show L ≠ 0 by linarith only [hL], hδ0.ne']
            rw [hsL, hsplit, mul_add]
            have h1 : L ^ 2 * L ^ 2 * Real.log (L / δ) ≤ (n : ℝ) ^ 2 * L ^ 2 * Real.log (L / δ) := by
              have hL2 : L ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith only [hL]) hLn 2
              have hlog_nn : 0 ≤ Real.log (L / δ) := by rw [← hsL]; exact hlog_sd_pos.le
              have hnn := mul_nonneg (sq_nonneg L) hlog_nn
              nlinarith only [hL2, hnn]
            have h2 : L ^ 2 * L ^ 2 * Real.log ((n : ℝ) / L) ≤ (n : ℝ) ^ 2 * L ^ 2 * Real.log (L / δ) := by
              have hlog1 : (1 : ℝ) ≤ Real.log (L / δ) := by
                have h1' : Real.exp 1 ≤ L / δ := by
                  have he3 : Real.exp 1 ≤ 3 := real_exp_one_le_three
                  have h576 : (576 : ℝ) ≤ L / δ := by rw [le_div_iff₀ hδ0]; linarith only [hL, hδ1]
                  linarith only [he3, h576]
                have := Real.log_le_log (Real.exp_pos 1) h1'; rwa [Real.log_exp] at this
              have h3 := pool_batches_log_nL_le_n2 hn hL hLn
              calc L ^ 2 * L ^ 2 * Real.log ((n : ℝ) / L)
                  = (L ^ 2 * Real.log ((n : ℝ) / L)) * L ^ 2 := by ring
                _ ≤ (n : ℝ) ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg L)
                _ ≤ (n : ℝ) ^ 2 * L ^ 2 * Real.log (L / δ) := by
                    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 * L ^ 2 := by positivity
                    nlinarith only [hlog1, hnn]
            linarith only [h1, h2]
          · push Not at hLn
            have hsn : s = (n : ℝ) := min_eq_left hLn.le
            rw [hsn]
            have hnn := mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) ^ 2 * L ^ 2 by positivity) hlog_nd_pos.le
            linarith only [hnn]
        have hc_small : c_pool ≤ 1 / (3 * (10 ^ 14 : ℝ)) := by dsimp only [c_pool]; norm_num
        have hc_nn : 0 ≤ c_pool := by dsimp only [c_pool]; positivity
        have hnn1 := mul_nonneg (sq_nonneg L) hlog_nd_pos.le
        have hnn2 := mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) ^ 2 * L ^ 2 by positivity) hlog_sd_pos.le
        nlinarith only [hunr, hdel, hdom, hc_small, hc_nn, hnn1, hnn2]
      · have hB2 : 2 ≤ B := by omega
        by_cases hB_big : L ^ 2 / 294912 ≤ (B : ℝ)
        · exact (pool_batches_large_B hn hB1 hL hδ0 hδ1 hunr hB_big).1
        · push Not at hB_big
          have hBu32 : ((min B m₀ : ℕ) : ℝ) * u ^ 2 ≤ 1 / 32 := by
            have hB'B : ((min B m₀ : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (min_le_left B m₀)
            have hu2 : u ^ 2 ≤ 9216 / L ^ 2 := by
              calc u ^ 2 ≤ (96 / L) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_hi 2
                _ = 9216 / L ^ 2 := by ring
            calc ((min B m₀ : ℕ) : ℝ) * u ^ 2
                ≤ (B : ℝ) * (9216 / L ^ 2) := mul_le_mul hB'B hu2 (sq_nonneg u) hB_pos.le
              _ ≤ (L ^ 2 / 294912) * (9216 / L ^ 2) := mul_le_mul_of_nonneg_right hB_big.le (by positivity)
              _ = 1 / 32 := by field_simp [show L ≠ 0 by linarith only [hL]]; norm_num
          have hdel2 := (deletion_pool_lb heven (by omega) hB1 hL_def hL hlam hε hδ0 hδ1
            hu_lo hu_hi hu8 hd2 hd_n hdu hd_cond hN_ge rfl (by linarith only [hBu32]) hBD hD_abs P hP htrans).2 hB2
          have hs2_bound : (1 / (5 * 10 ^ 19 : ℝ)) * s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ) ≤ N := by
            by_cases hLn_big : 136534 * L ≤ (n : ℝ)
            · have hsL : s = L := min_eq_right (by linarith only [hLn_big, hL])
              have hstop := stopping_pool_lb heven (by omega) hB2 hL hLn_big hu_lo hu_hi hu8
                hN_ge rfl hBu32 hBD hD_abs2 P_tr hle_tr
                (fun j out => liftOptionPred (fun est => decodeThresholdSet ε est = {j}) out)
                (fun out j₁ j₂ h1 h2 => by
                  cases out with
                  | none => exact False.elim h1
                  | some est => exact Finset.singleton_injective (h1.symm.trans h2))
                (fun j => by
                  have hadm_j : AdmissiblePoolWeight n d u (singleWeight j u) :=
                    singleWeight_admissible (by omega) hu_pos hu8 j
                  have hWj : ∑ s : StarDouble n, |singleWeight j u s| < 1 := by linarith [hadm_j.2.2]
                  have htr := transfer_event_bounds hδ0 hδ1 hm₀_pos hm₀_ge P (singleWeight j u) hadm_j htrans
                    (fun est => decodeThresholdSet ε est = {j}) (fun est => decodeThresholdSet ε est ≠ {j})
                    (fun ψ hψ hgood => by
                      rcases hP ψ hψ with ⟨hN_ψ, hsucc_ψ⟩
                      have hact : Finset.univ.filter (fun s : StarDouble n => singleWeight j u s ≠ 0) = {j} := by
                        ext s; simp [singleWeight, hu_pos.ne']
                      have hgood_dec : 1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P
                          (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
                          (fun τ => decodeThresholdSet ε (AdaptiveBatchProtocol.transcriptOut τ) = {j}) :=
                        hsucc_ψ.trans (probEvent_mono _ fun τ hτ => by
                          rw [← hact]
                          exact good_draw_threshold_recovery heven (by omega) hlam hε (show 24 / (lamH / ε) ≤ u by rw [← hL_def]; exact hu_lo)
                            (singleWeight j u) hWj hadm_j.2.1 ψ hgood _ hτ)
                      refine ⟨hN_ψ, hgood_dec, ?_⟩
                      have hc := probEvent_compl (AdaptiveBatchProtocol.transcriptLaw P
                        (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
                        (fun τ => decodeThresholdSet ε (AdaptiveBatchProtocol.transcriptOut τ) = {j})
                      linarith only [hgood_dec, hc])
                  exact htr.1.1)
              have hsplit : Real.log ((n : ℝ) / δ) = Real.log (L / δ) + Real.log ((n : ℝ) / L) := by
                rw [← Real.log_mul (div_pos (by linarith only [hL]) hδ0).ne'
                  (div_pos (show (0 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 0 < n)) (by linarith only [hL])).ne']
                congr 1; field_simp [show L ≠ 0 by linarith only [hL], hδ0.ne']
              rw [show min (n : ℝ) L = L from hsL] at hdel2
              rw [hsL, hsplit]
              have hrew : (1 / (5 * 10 ^ 19 : ℝ)) * L ^ 2 * L ^ 2 * (Real.log (L / δ) + Real.log ((n : ℝ) / L)) / (B : ℝ) =
                  (1 / 5 : ℝ) * ((1 / (10 ^ 19 : ℝ)) * L ^ 2 * L ^ 2 * Real.log (L / δ) / (B : ℝ)) +
                  (1 / (5 * 10 ^ 4 : ℝ)) * ((1 / (10 ^ 15 : ℝ)) * L ^ 4 * Real.log ((n : ℝ) / L) / (B : ℝ)) := by ring
              have hnn_stop : (0 : ℝ) ≤ (1 / (10 ^ 15 : ℝ)) * L ^ 4 * Real.log ((n : ℝ) / L) / (B : ℝ) := by
                have : 0 ≤ Real.log ((n : ℝ) / L) :=
                  Real.log_nonneg (by rw [one_le_div (by linarith only [hL])]; linarith only [hLn_big, hL])
                positivity
              nlinarith only [hdel2, hstop, hrew, hnn_stop, hN_nn]
            · push Not at hLn_big
              have hlog_ratio : Real.log ((n : ℝ) / δ) ≤ 4 * Real.log (s / δ) := by
                by_cases hLn : L ≤ (n : ℝ)
                · have hsL : s = L := min_eq_right hLn
                  rw [hsL]
                  have hpow : (n : ℝ) / δ ≤ (L / δ) ^ 4 := by
                    have hL3 : (136534 : ℝ) ≤ (L / δ) ^ 3 := by
                      have h576 : (576 : ℝ) ≤ L / δ := by rw [le_div_iff₀ hδ0]; linarith only [hL, hδ1]
                      calc (136534 : ℝ) ≤ 576 ^ 3 := by norm_num
                        _ ≤ (L / δ) ^ 3 := pow_le_pow_left₀ (by norm_num) h576 3
                    calc (n : ℝ) / δ ≤ (136534 * L) / δ := div_le_div_of_nonneg_right hLn_big.le hδ0.le
                      _ = 136534 * (L / δ) := by ring
                      _ ≤ (L / δ) ^ 3 * (L / δ) := mul_le_mul_of_nonneg_right hL3 (by positivity)
                      _ = (L / δ) ^ 4 := by ring
                  have hle := Real.log_le_log (div_pos (show (0 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 0 < n)) hδ0) hpow
                  rw [Real.log_pow] at hle; push_cast at hle; exact hle
                · push Not at hLn
                  have hsn : s = (n : ℝ) := min_eq_left hLn.le
                  rw [hsn]; linarith only [hlog_nd_pos]
              have hmul := mul_le_mul_of_nonneg_left hlog_ratio
                (show (0 : ℝ) ≤ (1 / (5 * 10 ^ 19 : ℝ)) * s ^ 2 * L ^ 2 / (B : ℝ) by positivity)
              have hrew1 : (1 / (5 * 10 ^ 19 : ℝ)) * s ^ 2 * L ^ 2 / (B : ℝ) * Real.log ((n : ℝ) / δ) =
                  (1 / (5 * 10 ^ 19 : ℝ)) * s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ) := by ring
              have hrew2 : (1 / (5 * 10 ^ 19 : ℝ)) * s ^ 2 * L ^ 2 / (B : ℝ) * (4 * Real.log (s / δ)) =
                  (4 / 5 : ℝ) * ((1 / (10 ^ 19 : ℝ)) * s ^ 2 * L ^ 2 * Real.log (s / δ) / (B : ℝ)) := by ring
              linarith only [hmul, hrew1, hrew2, hdel2, hN_nn]
          have hA : c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ)) ≤ N / 2 := by
            have hcA : c_pool ≤ (1 / 2 : ℝ) * (1 / (7100000 : ℝ)) := by dsimp only [c_pool]; norm_num
            have hnn1 := mul_nonneg (sq_nonneg L) hlog_nd_pos.le
            have hrewA : (1 / (7100000 : ℝ)) * L ^ 2 * Real.log ((n : ℝ) / δ) =
                (1 / (7100000 : ℝ)) * (L ^ 2 * Real.log ((n : ℝ) / δ)) := by ring
            nlinarith only [hunr, hrewA, hcA, hnn1]
          have hB : c_pool * (s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ)) ≤ N / 2 := by
            have hcB : c_pool ≤ (1 / 2 : ℝ) * (1 / (5 * 10 ^ 19 : ℝ)) := by dsimp only [c_pool]; norm_num
            have hnn2 : (0 : ℝ) ≤ s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ) := by positivity
            have hrewB : (1 / (5 * 10 ^ 19 : ℝ)) * s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ) =
                (1 / (5 * 10 ^ 19 : ℝ)) * (s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ)) := by ring
            nlinarith only [hs2_bound, hrewB, hcB, hnn2]
          rw [mul_add]
          linarith only [hA, hB]

private lemma pool_batches_gapSelect_of_transfer {n B d : ℕ}
    (heven : Even n) (hn : 64 ≤ n) (hB1 : 1 ≤ B)
    {lamH ε δ u L N : ℝ} (hL_def : L = lamH / ε) (hL : 192 ≤ L) (hlam : 0 < lamH) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (hu_lo : 24 / L ≤ u) (hu_hi : u ≤ 96 / L) (hu8 : u ≤ 1 / 8)
    (hd2 : 2 ≤ d)
    (hN_nn : 0 ≤ N)
    {Fam : Set (Ket (HalfFilled n))}
    (hD_caps :
      let D : ℝ := Fintype.card (HalfFilled n)
      let M_cap : ℝ := 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2
      25 * M_cap ^ 2 / D ≤ 1 / 10 ∧
      2304 * M_cap ^ 2 / D ^ 2 ≤ (24 / L) ^ 4)
    (htrans_all : ∀ m₀ : ℕ, (m₀ : ℝ) ≤ 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2 →
      PoolEnsembleTransfer n d m₀ lamH ε δ u Fam)
    (P : AdaptiveBatchProtocol (QubitVec n) (PoolGate n) B)
    (hP : IsPoolGapSelectProtocol n B lamH ε δ N Fam P) :
    let s := min (n : ℝ) L
    let c_pool : ℝ := (1 : ℝ) / (10 : ℝ) ^ 22
    c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
    (B = 1 → c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ) ≤ N) ∧
    c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ)) ≤ N := by
  intro s c_pool
  by_cases hN_big : (n : ℝ) ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N
  · rcases (pool_batches_big_N hn hB1 hL hδ0 hδ1 hN_big).2 with ⟨h1, h2, h3⟩
    exact ⟨h1, fun _ => h2, h3⟩
  · push Not at hN_big
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
    have hs_pos : 0 < s := lt_min (by exact_mod_cast (by omega : 0 < n)) (by linarith only [hL])
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hlog_nd_pos : 0 < Real.log ((n : ℝ) / δ) := by
      apply Real.log_pos; rw [one_lt_div hδ0]
      have : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [this, hδ1]
    have hlog_1d_pos : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith only [hδ1])
    set m₀ : ℕ := max 1 (Nat.ceil (24 * N))
    rcases pool_batches_m0_cap (B := B) hn hL hδ0 hδ1 hu_lo hN_nn hD_caps hN_big with
      ⟨hm₀_le_cap, hm₀D, hBD, hD_abs, hD_abs2⟩
    have htrans := htrans_all m₀ hm₀_le_cap
    have hm₀_pos : 1 ≤ m₀ := le_max_left _ _
    have hm₀_ge : 24 * N ≤ (m₀ : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 (Nat.ceil (24 * N)))
    let P_sec := restrictProtocolToSector P
    let P_tr := truncateProtocol m₀ m₀ le_rfl P_sec
    have hle_tr := truncateProtocol_copies_le m₀ m₀ le_rfl P_sec
    have hr_bounds := card_starDouble_bounds heven (by omega : 8 ≤ n)
    obtain ⟨a⟩ : Nonempty (StarDouble n) := Fintype.card_pos_iff.mp (by omega)
    have hadm_a : AdmissiblePoolWeight n d u (singleWeight a u) :=
      singleWeight_admissible (by omega) hu_pos hu8 a
    have hWa : ∑ s : StarDouble n, |singleWeight a u s| < 1 := by linarith [hadm_a.2.2]
    have hadm_aj : ∀ j : StarDouble n, j ≠ a →
        AdmissiblePoolWeight n d u (addWeight (singleWeight a u) j (2 * u)) :=
      fun j hj => addWeight_singleWeight_admissible hd2 hu_pos hu8 a j hj
    have hWaj : ∀ j : StarDouble n, ∑ s : StarDouble n, |addWeight (singleWeight a u) j (2 * u) s| < 1 := by
      intro j
      have htri : ∑ s : StarDouble n, |addWeight (singleWeight a u) j (2 * u) s| ≤
          (∑ s : StarDouble n, |singleWeight a u s|) + 2 * u := by
        calc ∑ s, |singleWeight a u s + if s = j then 2 * u else 0|
            ≤ ∑ s, (|singleWeight a u s| + |if s = j then 2 * u else 0|) := Finset.sum_le_sum fun s _ => abs_add_le _ _
          _ = (∑ s, |singleWeight a u s|) + ∑ s, if s = j then |2 * u| else 0 := by
              rw [Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
          _ = (∑ s, |singleWeight a u s|) + 2 * u := by simp [abs_of_pos (by positivity : 0 < 2 * u)]
      linarith [hadm_a.2.2]
    let e_tr := Fintype.equivFin (AdaptiveBatchProtocol.Transcript P_tr)
    let Λ_all : POVM (Fin (Fintype.card (AdaptiveBatchProtocol.Transcript P_tr))) (Fin m₀ → HalfFilled n) :=
      { mats := fun i => transcriptEffect P_tr m₀ hle_tr (e_tr.symm i)
        nonneg := fun i => transcriptEffect_nonneg P_tr m₀ hle_tr (e_tr.symm i)
        normalized := by
          rw [Equiv.sum_comp e_tr.symm (fun τ => transcriptEffect P_tr m₀ hle_tr τ)]
          exact transcriptEffect_sum_eq_one P_tr m₀ hle_tr }
    let E_unr : StarDouble n → Fin (Fintype.card (AdaptiveBatchProtocol.Transcript P_tr)) → Prop :=
      fun j i => AdaptiveBatchProtocol.transcriptOut (e_tr.symm i) = some j.toPoolGate
    have hdisj_unr : ∀ i j₁ j₂, E_unr j₁ i → E_unr j₂ i → j₁ = j₂ := fun i j₁ j₂ h1 h2 =>
      StarDouble.toPoolGate_injective (Option.some.inj (h1.symm.trans h2))
    have hbad_a_unr : probEvent (Λ_all.measure (symState m₀
        (perturbState n (singleWeight a u) hWa (card_halfFilled_pos n))))
        (fun i => ∃ j : StarDouble n, j ≠ a ∧ E_unr j i) ≤ 5 * δ / 4 := by
      have htr := transfer_event_bounds hδ0 hδ1 hm₀_pos hm₀_ge P (singleWeight a u) hadm_a htrans
        (fun g => g = a.toPoolGate) (fun g => ∃ j : StarDouble n, j ≠ a ∧ g = j.toPoolGate)
        (fun ψ hψ hgood => by
          have hgap := good_draw_gap_and_unique_max heven (by omega) hlam hε (show 24 / (lamH / ε) ≤ u by rw [← hL_def]; exact hu_lo)
            (singleWeight a u) hWa a (by simp [singleWeight])
            (fun t ht => by simp [singleWeight, ht]) ψ hgood
          rcases hP ψ hψ hgap.1 with ⟨hN_ψ, hsucc_ψ⟩
          have hgood_eq : 1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P
              (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
              (fun τ => AdaptiveBatchProtocol.transcriptOut τ = a.toPoolGate) :=
            hsucc_ψ.trans (probEvent_mono _ fun τ hτ => hgap.2 _ hτ)
          refine ⟨hN_ψ, hgood_eq, ?_⟩
          have hle := probEvent_mono (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
            (F := fun τ => ¬ AdaptiveBatchProtocol.transcriptOut τ = a.toPoolGate)
            (fun τ (h : ∃ j : StarDouble n, j ≠ a ∧ AdaptiveBatchProtocol.transcriptOut τ = j.toPoolGate) => by
              rcases h with ⟨j, hja, heq⟩; intro hc; exact hja (StarDouble.toPoolGate_injective (heq.symm.trans hc)))
          have hc := probEvent_compl (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ = a.toPoolGate)
          linarith only [hgood_eq, hle, hc])
      rw [probEvent_congr _
        (E₂ := fun i => liftOptionPred (fun g => ∃ j : StarDouble n, j ≠ a ∧ g = j.toPoolGate)
          (AdaptiveBatchProtocol.transcriptOut (e_tr.symm i)))
        (fun i => by
          dsimp only [E_unr]
          cases AdaptiveBatchProtocol.transcriptOut (e_tr.symm i) <;> simp [liftOptionPred]),
        collapseToSingleStep_measure_event P_tr m₀ hle_tr _
          (F := fun τ => liftOptionPred (fun g => ∃ j : StarDouble n, j ≠ a ∧ g = j.toPoolGate)
            (AdaptiveBatchProtocol.transcriptOut τ))]
      exact htr.2.2
    have hsucc_j_unr : ∀ j : StarDouble n, j ≠ a →
        3 / 5 ≤ probEvent (Λ_all.measure (symState m₀
          (perturbState n (addWeight (singleWeight a u) j (2 * u)) (hWaj j) (card_halfFilled_pos n))))
          (E_unr j) := by
      intro j hj
      have htr := transfer_event_bounds hδ0 hδ1 hm₀_pos hm₀_ge P
        (addWeight (singleWeight a u) j (2 * u)) (hadm_aj j hj) htrans
        (fun g => g = j.toPoolGate) (fun g => g ≠ j.toPoolGate)
        (fun ψ hψ hgood => by
          have hgap := good_draw_gap_and_unique_max heven (by omega) hlam hε (show 24 / (lamH / ε) ≤ u by rw [← hL_def]; exact hu_lo)
            (addWeight (singleWeight a u) j (2 * u)) (hWaj j) j
            (by unfold addWeight singleWeight; simp [hj]; linarith)
            (fun t ht => by
              unfold addWeight singleWeight
              by_cases hta : t = a
              · subst hta; simp [hj, hj.symm, abs_of_pos hu_pos]; linarith
              · simp [hj, hta, ht]; linarith) ψ hgood
          rcases hP ψ hψ hgap.1 with ⟨hN_ψ, hsucc_ψ⟩
          have hgood_eq : 1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P
              (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
              (fun τ => AdaptiveBatchProtocol.transcriptOut τ = j.toPoolGate) :=
            hsucc_ψ.trans (probEvent_mono _ fun τ hτ => hgap.2 _ hτ)
          refine ⟨hN_ψ, hgood_eq, ?_⟩
          have hc := probEvent_compl (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ = j.toPoolGate)
          linarith only [hgood_eq, hc])
      rw [probEvent_congr _
        (E₂ := fun i => liftOptionPred (fun g => g = j.toPoolGate)
          (AdaptiveBatchProtocol.transcriptOut (e_tr.symm i)))
        (fun i => by
          dsimp only [E_unr]
          cases AdaptiveBatchProtocol.transcriptOut (e_tr.symm i) <;> simp [liftOptionPred]),
        collapseToSingleStep_measure_event P_tr m₀ hle_tr _
          (F := fun τ => liftOptionPred (fun g => g = j.toPoolGate) (AdaptiveBatchProtocol.transcriptOut τ))]
      exact htr.2.1
    rcases unrestricted_pool_lb_core heven (by omega) hL hδ0 hδ1 hu_lo hu_hi hu8 hN_nn rfl hm₀D Λ_all a E_unr
        hdisj_unr hWa hWaj hbad_a_unr hsucc_j_unr with ⟨hN_ge, hunr⟩
    have hc_unr : c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N := by
      have hc1 : c_pool ≤ 1 / (7100000 : ℝ) := by dsimp only [c_pool]; norm_num
      have hnn := mul_nonneg (sq_nonneg L) hlog_nd_pos.le
      nlinarith only [hunr, hc1, hnn]
    refine ⟨hc_unr, ?_, ?_⟩
    · intro hB_eq1
      have hBu2 : ((min B m₀ : ℕ) : ℝ) * (2 * u) ^ 2 ≤ 1 / 8 := by
        have : min B m₀ = 1 := by rw [hB_eq1]; exact min_eq_left hm₀_pos
        rw [this, Nat.cast_one, one_mul]; nlinarith only [hu_pos, hu8]
      have hsel := (maxchange_pool_lb heven (by omega) hB1 hL_def hL hlam hε hδ0 hδ1
        hu_lo hu_hi hu8 hd2 hN_ge rfl hBu2 hBD hD_abs P hP htrans).1 hB_eq1
      have hc1 : c_pool ≤ 1 / (10 ^ 14 : ℝ) := by dsimp only [c_pool]; norm_num
      have hnn := mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) ^ 2 * L ^ 2 by positivity) hlog_1d_pos.le
      nlinarith only [hsel, hc1, hnn]
    · by_cases hB_eq1 : B = 1
      · have hBu2 : ((min B m₀ : ℕ) : ℝ) * (2 * u) ^ 2 ≤ 1 / 8 := by
          have : min B m₀ = 1 := by rw [hB_eq1]; exact min_eq_left hm₀_pos
          rw [this, Nat.cast_one, one_mul]; nlinarith only [hu_pos, hu8]
        have hsel := (maxchange_pool_lb heven (by omega) hB1 hL_def hL hlam hε hδ0 hδ1
          hu_lo hu_hi hu8 hd2 hN_ge rfl hBu2 hBD hD_abs P hP htrans).1 hB_eq1
        have hdom : s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ) ≤
            2 * ((n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ)) := by
          rw [hB_eq1, Nat.cast_one, div_one]
          by_cases hLn : L ≤ (n : ℝ)
          · have hsL : s = L := min_eq_right hLn
            have hsplit : Real.log ((n : ℝ) / (L * δ)) = Real.log (1 / δ) + Real.log ((n : ℝ) / L) := by
              rw [← Real.log_mul (div_pos zero_lt_one hδ0).ne'
                (div_pos (show (0 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 0 < n)) (by linarith only [hL])).ne']
              congr 1; field_simp [show L ≠ 0 by linarith only [hL], hδ0.ne']
            rw [hsL, hsplit, mul_add]
            have h1 : L ^ 2 * L ^ 2 * Real.log (1 / δ) ≤ (n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ) := by
              have hL2 : L ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith only [hL]) hLn 2
              have hnn := mul_nonneg (sq_nonneg L) hlog_1d_pos.le
              nlinarith only [hL2, hnn]
            have h2 : L ^ 2 * L ^ 2 * Real.log ((n : ℝ) / L) ≤ (n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ) := by
              have hlog1 : (1 : ℝ) ≤ Real.log (1 / δ) := by
                have h1' : Real.exp 1 ≤ 1 / δ := by
                  have he3 : Real.exp 1 ≤ 3 := real_exp_one_le_three
                  have h3 : (3 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith only [hδ1]
                  linarith only [he3, h3]
                have := Real.log_le_log (Real.exp_pos 1) h1'; rwa [Real.log_exp] at this
              have h3 := pool_batches_log_nL_le_n2 hn hL hLn
              calc L ^ 2 * L ^ 2 * Real.log ((n : ℝ) / L)
                  = (L ^ 2 * Real.log ((n : ℝ) / L)) * L ^ 2 := by ring
                _ ≤ (n : ℝ) ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg L)
                _ ≤ (n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ) := by
                    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 * L ^ 2 := by positivity
                    nlinarith only [hlog1, hnn]
            linarith only [h1, h2]
          · push Not at hLn
            have hsn : s = (n : ℝ) := min_eq_left hLn.le
            have heq : (n : ℝ) / ((n : ℝ) * δ) = 1 / δ := by
              have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
              field_simp [hn_ne, hδ0.ne']
            rw [hsn, heq]
            have hnn := mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) ^ 2 * L ^ 2 by positivity) hlog_1d_pos.le
            linarith only [hnn]
        have hc_small : c_pool ≤ 1 / (3 * (10 ^ 14 : ℝ)) := by dsimp only [c_pool]; norm_num
        have hc_nn : 0 ≤ c_pool := by dsimp only [c_pool]; positivity
        have hnn1 := mul_nonneg (sq_nonneg L) hlog_nd_pos.le
        have hnn2 := mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) ^ 2 * L ^ 2 by positivity) hlog_1d_pos.le
        nlinarith only [hunr, hsel, hdom, hc_small, hc_nn, hnn1, hnn2]
      · have hB2 : 2 ≤ B := by omega
        by_cases hB_big : L ^ 2 / 294912 ≤ (B : ℝ)
        · exact (pool_batches_large_B hn hB1 hL hδ0 hδ1 hunr hB_big).2
        · push Not at hB_big
          have hBu32 : ((min B m₀ : ℕ) : ℝ) * u ^ 2 ≤ 1 / 32 := by
            have hB'B : ((min B m₀ : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (min_le_left B m₀)
            have hu2 : u ^ 2 ≤ 9216 / L ^ 2 := by
              calc u ^ 2 ≤ (96 / L) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_hi 2
                _ = 9216 / L ^ 2 := by ring
            calc ((min B m₀ : ℕ) : ℝ) * u ^ 2
                ≤ (B : ℝ) * (9216 / L ^ 2) := mul_le_mul hB'B hu2 (sq_nonneg u) hB_pos.le
              _ ≤ (L ^ 2 / 294912) * (9216 / L ^ 2) := mul_le_mul_of_nonneg_right hB_big.le (by positivity)
              _ = 1 / 32 := by field_simp [show L ≠ 0 by linarith only [hL]]; norm_num
          have hBu2 : ((min B m₀ : ℕ) : ℝ) * (2 * u) ^ 2 ≤ 1 / 8 := by
            have hrew : ((min B m₀ : ℕ) : ℝ) * (2 * u) ^ 2 = 4 * (((min B m₀ : ℕ) : ℝ) * u ^ 2) := by ring
            linarith only [hBu32, hrew]
          have hsel2 := (maxchange_pool_lb heven (by omega) hB1 hL_def hL hlam hε hδ0 hδ1
            hu_lo hu_hi hu8 hd2 hN_ge rfl hBu2 hBD hD_abs P hP htrans).2 hB2
          have hs2_bound : (1 / (15 * 10 ^ 20 : ℝ)) * s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ) ≤ N := by
            by_cases hLn_big : 136534 * L ≤ (n : ℝ)
            · have hsL : s = L := min_eq_right (by linarith only [hLn_big, hL])
              have hstop := stopping_pool_lb heven (by omega) hB2 hL hLn_big hu_lo hu_hi hu8
                hN_ge rfl hBu32 hBD hD_abs2 P_tr hle_tr
                (fun j out => out = some j.toPoolGate)
                (fun out j₁ j₂ h1 h2 => StarDouble.toPoolGate_injective (Option.some.inj (h1.symm.trans h2)))
                (fun j => by
                  have hadm_j : AdmissiblePoolWeight n d u (singleWeight j u) :=
                    singleWeight_admissible (by omega) hu_pos hu8 j
                  have hWj : ∑ s : StarDouble n, |singleWeight j u s| < 1 := by linarith [hadm_j.2.2]
                  have htr := transfer_event_bounds hδ0 hδ1 hm₀_pos hm₀_ge P (singleWeight j u) hadm_j htrans
                    (fun g => g = j.toPoolGate) (fun g => g ≠ j.toPoolGate)
                    (fun ψ hψ hgood => by
                      have hgap := good_draw_gap_and_unique_max heven (by omega) hlam hε (show 24 / (lamH / ε) ≤ u by rw [← hL_def]; exact hu_lo)
                        (singleWeight j u) hWj j (by simp [singleWeight])
                        (fun t ht => by simp [singleWeight, ht]) ψ hgood
                      rcases hP ψ hψ hgap.1 with ⟨hN_ψ, hsucc_ψ⟩
                      have hgood_eq : 1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P
                          (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
                          (fun τ => AdaptiveBatchProtocol.transcriptOut τ = j.toPoolGate) :=
                        hsucc_ψ.trans (probEvent_mono _ fun τ hτ => hgap.2 _ hτ)
                      refine ⟨hN_ψ, hgood_eq, ?_⟩
                      have hc := probEvent_compl (AdaptiveBatchProtocol.transcriptLaw P
                        (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ))))
                        (fun τ => AdaptiveBatchProtocol.transcriptOut τ = j.toPoolGate)
                      linarith only [hgood_eq, hc])
                  dsimp only
                  rw [probEvent_congr _
                    (E₂ := fun τ => liftOptionPred (fun g => g = j.toPoolGate)
                      (AdaptiveBatchProtocol.transcriptOut τ))
                    (fun τ => by
                      cases AdaptiveBatchProtocol.transcriptOut τ <;> simp [liftOptionPred])]
                  exact htr.1.1)
              have hsplit : Real.log ((n : ℝ) / (L * δ)) = Real.log (1 / δ) + Real.log ((n : ℝ) / L) := by
                rw [← Real.log_mul (div_pos zero_lt_one hδ0).ne'
                  (div_pos (show (0 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 0 < n)) (by linarith only [hL])).ne']
                congr 1; field_simp [show L ≠ 0 by linarith only [hL], hδ0.ne']
              rw [show min (n : ℝ) L = L from hsL] at hsel2
              rw [hsL, hsplit]
              have hrew : (1 / (15 * 10 ^ 20 : ℝ)) * L ^ 2 * L ^ 2 * (Real.log (1 / δ) + Real.log ((n : ℝ) / L)) / (B : ℝ) =
                  (1 / 15 : ℝ) * ((1 / (10 ^ 20 : ℝ)) * L ^ 2 * L ^ 2 * Real.log (1 / δ) / (B : ℝ)) +
                  (1 / (15 * 10 ^ 5 : ℝ)) * ((1 / (10 ^ 15 : ℝ)) * L ^ 4 * Real.log ((n : ℝ) / L) / (B : ℝ)) := by ring
              have hnn_stop : (0 : ℝ) ≤ (1 / (10 ^ 15 : ℝ)) * L ^ 4 * Real.log ((n : ℝ) / L) / (B : ℝ) := by
                have : 0 ≤ Real.log ((n : ℝ) / L) :=
                  Real.log_nonneg (by rw [one_le_div (by linarith only [hL])]; linarith only [hLn_big, hL])
                positivity
              nlinarith only [hsel2, hstop, hrew, hnn_stop, hN_nn]
            · push Not at hLn_big
              have hlog_ratio : Real.log ((n : ℝ) / (s * δ)) ≤ 13 * Real.log (1 / δ) := by
                by_cases hLn : L ≤ (n : ℝ)
                · have hsL : s = L := min_eq_right hLn
                  rw [hsL]
                  have hpow : (n : ℝ) / (L * δ) ≤ (1 / δ) ^ 13 := by
                    have h312 : (136534 : ℝ) ≤ (1 / δ) ^ 12 := by
                      have h3 : (3 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith only [hδ1]
                      calc (136534 : ℝ) ≤ 3 ^ 12 := by norm_num
                        _ ≤ (1 / δ) ^ 12 := pow_le_pow_left₀ (by norm_num) h3 12
                    calc (n : ℝ) / (L * δ) ≤ (136534 * L) / (L * δ) :=
                          div_le_div_of_nonneg_right hLn_big.le (by positivity)
                      _ = 136534 * (1 / δ) := by field_simp [show L ≠ 0 by linarith only [hL], hδ0.ne']
                      _ ≤ (1 / δ) ^ 12 * (1 / δ) := mul_le_mul_of_nonneg_right h312 (by positivity)
                      _ = (1 / δ) ^ 13 := by ring
                  have hle := Real.log_le_log
                    (div_pos (show (0 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 0 < n)) (by positivity)) hpow
                  rw [Real.log_pow] at hle; push_cast at hle; exact hle
                · push Not at hLn
                  have hsn : s = (n : ℝ) := min_eq_left hLn.le
                  have heq : (n : ℝ) / ((n : ℝ) * δ) = 1 / δ := by
                    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
                    field_simp [hn_ne, hδ0.ne']
                  rw [hsn, heq]; linarith only [hlog_1d_pos]
              have hmul := mul_le_mul_of_nonneg_left hlog_ratio
                (show (0 : ℝ) ≤ (1 / (15 * 10 ^ 20 : ℝ)) * s ^ 2 * L ^ 2 / (B : ℝ) by positivity)
              have hrew1 : (1 / (15 * 10 ^ 20 : ℝ)) * s ^ 2 * L ^ 2 / (B : ℝ) * Real.log ((n : ℝ) / (s * δ)) =
                  (1 / (15 * 10 ^ 20 : ℝ)) * s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ) := by ring
              have hrew2 : (1 / (15 * 10 ^ 20 : ℝ)) * s ^ 2 * L ^ 2 / (B : ℝ) * (13 * Real.log (1 / δ)) =
                  (13 / 15 : ℝ) * ((1 / (10 ^ 20 : ℝ)) * s ^ 2 * L ^ 2 * Real.log (1 / δ) / (B : ℝ)) := by ring
              linarith only [hmul, hrew1, hrew2, hsel2, hN_nn]
          have hlog_nsd_nn : 0 ≤ Real.log ((n : ℝ) / (s * δ)) := by
            apply Real.log_nonneg; rw [one_le_div (mul_pos hs_pos hδ0)]
            have hs_le_n : s ≤ (n : ℝ) := min_le_left _ _
            nlinarith only [hs_le_n, hδ1, hs_pos, hδ0]
          have hA : c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ)) ≤ N / 2 := by
            have hcA : c_pool ≤ (1 / 2 : ℝ) * (1 / (7100000 : ℝ)) := by dsimp only [c_pool]; norm_num
            have hnn1 := mul_nonneg (sq_nonneg L) hlog_nd_pos.le
            have hrewA : (1 / (7100000 : ℝ)) * L ^ 2 * Real.log ((n : ℝ) / δ) =
                (1 / (7100000 : ℝ)) * (L ^ 2 * Real.log ((n : ℝ) / δ)) := by ring
            nlinarith only [hunr, hrewA, hcA, hnn1]
          have hB : c_pool * (s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ)) ≤ N / 2 := by
            have hcB : c_pool ≤ (1 / 2 : ℝ) * (1 / (15 * 10 ^ 20 : ℝ)) := by dsimp only [c_pool]; norm_num
            have hnn2 : (0 : ℝ) ≤ s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ) := by positivity
            have hrewB : (1 / (15 * 10 ^ 20 : ℝ)) * s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ) =
                (1 / (15 * 10 ^ 20 : ℝ)) * (s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ)) := by ring
            nlinarith only [hs2_bound, hrewB, hcB, hnn2]
          rw [mul_add]
          linarith only [hA, hB]

/-- **Unified Master Lower Bound Engine (`pool_batches_of_transfer`):**
    Combines all 4 engines (unrestricted, deletion, maximizer change, stopping time) for ANY
    pure-state family `Fam` admitting a `PoolEnsembleTransfer` witness!
    Used verbatim by BOTH `prop_pool_batches` (Prop. K.2) and `pool_short_prep_circuits` (App. K.6). -/
theorem pool_batches_of_transfer {n B d : ℕ}
    (heven : Even n) (hn : 64 ≤ n) (hB1 : 1 ≤ B)
    {lamH ε δ u L N : ℝ} (hL_def : L = lamH / ε) (hL : 192 ≤ L) (hlam : 0 < lamH) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (hu_lo : 24 / L ≤ u) (hu_hi : u ≤ 96 / L) (hu8 : u ≤ 1 / 8)
    (hd2 : 2 ≤ d) (hd_n : d ≤ n) (hdu : (d : ℝ) * u ≤ 1 / 4)
    (hd_cond : d = n ∨ L / 192 ≤ (d : ℝ) ^ 2)
    (hN_nn : 0 ≤ N)
    {Fam : Set (Ket (HalfFilled n))}
    (hD_caps :
      let D : ℝ := Fintype.card (HalfFilled n)
      let M_cap : ℝ := 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2
      25 * M_cap ^ 2 / D ≤ 1 / 10 ∧
      2304 * M_cap ^ 2 / D ^ 2 ≤ (24 / L) ^ 4)
    (htrans_all : ∀ m₀ : ℕ, (m₀ : ℝ) ≤ 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2 →
      PoolEnsembleTransfer n d m₀ lamH ε δ u Fam) :
    let s := min (n : ℝ) L
    let c_pool : ℝ := (1 : ℝ) / (10 : ℝ) ^ 22
    (∀ P : AdaptiveBatchProtocol (QubitVec n) (PoolGate n → ℝ) B,
      IsPoolListMagProtocol n B lamH ε δ N Fam P →
      c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
      (B = 1 → c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (s / δ) ≤ N) ∧
      c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ)) ≤ N) ∧
    (∀ P : AdaptiveBatchProtocol (QubitVec n) (PoolGate n) B,
      IsPoolGapSelectProtocol n B lamH ε δ N Fam P →
      c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
      (B = 1 → c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ) ≤ N) ∧
      c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ)) ≤ N) :=
  ⟨fun P hP => pool_batches_listMag_of_transfer heven hn hB1 hL_def hL hlam hε hδ0 hδ1
      hu_lo hu_hi hu8 hd2 hd_n hdu hd_cond hN_nn hD_caps htrans_all P hP,
   fun P hP => pool_batches_gapSelect_of_transfer heven hn hB1 hL_def hL hlam hε hδ0 hδ1
      hu_lo hu_hi hu8 hd2 hN_nn hD_caps htrans_all P hP⟩

/-- **Real-eigenbasis transfer witness (`lem_sym_transfer_real` → `PoolEnsembleTransfer`):**
    Establishes `PoolEnsembleTransfer` on the family of ALL real half-filled pure states `{ψ | IsRealKet ψ}`. -/
lemma realRandPhase_poolEnsembleTransfer {n d m₀ : ℕ}
    (hn : 1 ≤ n) {lamH ε δ u : ℝ} (hlam : 0 < lamH) (hε : 0 < ε)
    (hD_tv :
      let D : ℝ := Fintype.card (HalfFilled n)
      (1 / 2 : ℝ) * (m₀ : ℝ) ^ 2 * (2 / D) + (Real.exp ((m₀ : ℝ) ^ 2 * (2 / D) / 2) - 1) ≤ δ / 64)
    (hD_good :
      let D : ℝ := Fintype.card (HalfFilled n)
      16 * ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) * (lamH / ε) ^ 2 * (1 / D) ≤ δ / 64) :
    PoolEnsembleTransfer n d m₀ lamH ε δ u {ψ : Ket (HalfFilled n) | IsRealKet ψ} := by
  intro w hadm
  have hW : ∑ s : StarDouble n, |w s| < 1 := by linarith [hadm.2.2]
  let ρ := perturbState n w hW (card_halfFilled_pos n)
  have hreal : IsRealMatrix ρ.m := perturbState_isReal n w hW (card_halfFilled_pos n)
  set D : ℝ := (Fintype.card (HalfFilled n) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (card_halfFilled_pos n)
  have hρ_norm : ‖ρ.m‖ ≤ 2 / D :=
    (perturbState_opNorm_le n w hW (card_halfFilled_pos n)).trans
      (div_le_div_of_nonneg_right (by linarith [hadm.2.2]) hD_pos.le)
  refine ⟨HalfFilled n → Bool, inferInstance, ProbDistribution.uniform, realRandPhaseKet ρ hreal,
    fun s => realRandPhaseKet_isReal ρ hreal s, ?_, ?_⟩
  · -- Good-draw concentration via Chebyshev (`lem_sym_transfer_real`) + union bound over `PoolGate n`!
    have hper_g : ∀ g : PoolGate n,
        probEvent (ProbDistribution.uniform (α := HalfFilled n → Bool)) (fun s =>
          ε < |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (realRandPhaseKet ρ hreal s))) -
            poolDeriv n lamH g (embedHalfFilledState ρ)|) ≤ 16 * (lamH / ε) ^ 2 / D := by
      intro g
      let A_raw : HermitianMat (HalfFilled n) ℂ := sectorRestrictHerm n (poolGradOp n lamH g)
      let A : HermitianMat (HalfFilled n) ℂ := (2 * lamH)⁻¹ • A_raw
      have hA_norm : ‖A.mat‖ ≤ 1 := by
        have hraw := (poolGradOp_norm_le (by omega) lamH g).2
        rw [abs_of_pos hlam] at hraw
        change ‖((2 * lamH)⁻¹ : ℝ) • A_raw.mat‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
        have := mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * lamH))
        rwa [inv_mul_cancel₀ (by positivity : (2 * lamH : ℝ) ≠ 0)] at this
      have htr_real := (lem_sym_transfer_real (m := 0) ρ hreal (.halt PUnit.unit : AdaptiveBatchProtocol _ PUnit 0)
        (fun _ => Nat.zero_le 0)).2.1 A hA_norm
      have hexp_diff : ∀ s : HalfFilled n → Bool,
          poolDeriv n lamH g (MState.pure (embedHalfFilledKet (realRandPhaseKet ρ hreal s))) -
            poolDeriv n lamH g (embedHalfFilledState ρ) =
          (2 * lamH) * ((MState.pure (realRandPhaseKet ρ hreal s)).exp_val A - ρ.exp_val A) := by
        intro s
        unfold poolDeriv
        rw [exp_val_embedHalfFilledKet, exp_val_embedHalfFilledState]
        have h1 : (MState.pure (realRandPhaseKet ρ hreal s)).exp_val A =
            (2 * lamH)⁻¹ * (MState.pure (realRandPhaseKet ρ hreal s)).exp_val A_raw := by
          change ⟪_, (2 * lamH)⁻¹ • A_raw⟫_ℝ = _; rw [real_inner_smul_right]; rfl
        have h2 : ρ.exp_val A = (2 * lamH)⁻¹ * ρ.exp_val A_raw := by
          change ⟪_, (2 * lamH)⁻¹ • A_raw⟫_ℝ = _; rw [real_inner_smul_right]; rfl
        rw [h1, h2]
        have hne : (2 * lamH : ℝ) ≠ 0 := by positivity
        field_simp [hne]; rfl
      have hvar : probExpect (ProbDistribution.uniform (α := HalfFilled n → Bool)) (fun s =>
          (poolDeriv n lamH g (MState.pure (embedHalfFilledKet (realRandPhaseKet ρ hreal s))) -
            poolDeriv n lamH g (embedHalfFilledState ρ)) ^ 2) ≤ 16 * lamH ^ 2 / D := by
        simp_rw [hexp_diff, mul_pow, probExpect_smul]
        rw [← mul_pow]
        calc (2 * lamH) ^ 2 * probExpect (ProbDistribution.uniform (α := HalfFilled n → Bool))
              (fun s => ((MState.pure (realRandPhaseKet ρ hreal s)).exp_val A - ρ.exp_val A) ^ 2)
            ≤ (2 * lamH) ^ 2 * (2 * ‖ρ.m‖) := mul_le_mul_of_nonneg_left htr_real.2 (sq_nonneg _)
          _ ≤ (2 * lamH) ^ 2 * (2 * (2 / D)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ_norm (by norm_num)) (sq_nonneg _)
          _ = 16 * lamH ^ 2 / D := by ring
      have hmarkov := markov_nonneg (ProbDistribution.uniform (α := HalfFilled n → Bool))
        (f := fun s => (poolDeriv n lamH g (MState.pure (embedHalfFilledKet (realRandPhaseKet ρ hreal s))) -
          poolDeriv n lamH g (embedHalfFilledState ρ)) ^ 2)
        (fun _ => sq_nonneg _) (sq_pos_of_pos hε)
      have hsub : probEvent (ProbDistribution.uniform (α := HalfFilled n → Bool)) (fun s =>
            ε < |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (realRandPhaseKet ρ hreal s))) -
              poolDeriv n lamH g (embedHalfFilledState ρ)|) ≤
          probEvent (ProbDistribution.uniform (α := HalfFilled n → Bool)) (fun s =>
            ε ^ 2 ≤ (poolDeriv n lamH g (MState.pure (embedHalfFilledKet (realRandPhaseKet ρ hreal s))) -
              poolDeriv n lamH g (embedHalfFilledState ρ)) ^ 2) := by
        refine probEvent_mono _ fun s hs => ?_
        have hsq := pow_le_pow_left₀ hε.le hs.le 2
        rwa [sq_abs] at hsq
      calc probEvent _ _ ≤ _ := hsub.trans hmarkov
        _ ≤ (16 * lamH ^ 2 / D) / ε ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg ε)
        _ = 16 * (lamH / ε) ^ 2 / D := by rw [div_pow]; ring
    calc probEvent (ProbDistribution.uniform (α := HalfFilled n → Bool)) (fun s =>
            ∃ g : PoolGate n, ε < |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (realRandPhaseKet ρ hreal s))) -
              poolDeriv n lamH g (embedHalfFilledState ρ)|)
        ≤ probEvent (ProbDistribution.uniform (α := HalfFilled n → Bool)) (fun s =>
            ∃ g ∈ (Finset.univ : Finset (PoolGate n)),
              ε < |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (realRandPhaseKet ρ hreal s))) -
                poolDeriv n lamH g (embedHalfFilledState ρ)|) :=
          probEvent_mono _ fun _ ⟨g, hg⟩ => ⟨g, Finset.mem_univ g, hg⟩
      _ ≤ ∑ g : PoolGate n, probEvent (ProbDistribution.uniform (α := HalfFilled n → Bool)) (fun s =>
            ε < |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (realRandPhaseKet ρ hreal s))) -
              poolDeriv n lamH g (embedHalfFilledState ρ)|) :=
          probEvent_biUnion_le _ Finset.univ _
      _ ≤ ∑ _g : PoolGate n, (16 * (lamH / ε) ^ 2 / D) := Finset.sum_le_sum fun g _ => hper_g g
      _ = (Fintype.card (PoolGate n) : ℝ) * (16 * (lamH / ε) ^ 2 / D) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) * (16 * (lamH / ε) ^ 2 / D) := by
          have hc : (Fintype.card (PoolGate n) : ℝ) ≤ (n : ℝ) ^ 4 + (n : ℝ) ^ 2 := by
            exact_mod_cast card_poolGate_le n
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 16 * ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) * (lamH / ε) ^ 2 * (1 / D) := by ring
      _ ≤ δ / 64 := hD_good
  · -- Universal `≤ m₀`-copy TV transfer from `lem_sym_transfer_real`!
    intro B_any Out Q hle
    have htr := (lem_sym_transfer_real ρ hreal Q hle).2.2
    have h1 : (1 / 2 : ℝ) * (m₀ : ℝ) ^ 2 * ‖ρ.m‖ ≤ (1 / 2 : ℝ) * (m₀ : ℝ) ^ 2 * (2 / D) :=
      mul_le_mul_of_nonneg_left hρ_norm (by positivity)
    have h2 : Real.exp ((m₀ : ℝ) ^ 2 * ‖ρ.m‖ / 2) ≤ Real.exp ((m₀ : ℝ) ^ 2 * (2 / D) / 2) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_norm (sq_nonneg _)) (by norm_num))
    linarith

/-- **Proposition K.2 (`prop:pool-batches`, `app_pool_lower.tex` L9–21, Table 3 `sec_applications.tex` L163–187):**
    Even for `H = λ_H Z_0` and unknown real pure states of `n / 2` particles, ALL lower bounds of
    Table 3 AND the general batch converse `N = Ω(L^2 log(n/δ) + N_2 / B)` (`eq:block-converse`)
    hold unconditionally for:
    1. Estimating the full list of derivative magnitudes (hence also the signed list), and
    2. Selecting one gate within `ε` of the maximum magnitude under a promised `4 ε` gap. -/
theorem prop_pool_batches (C_poly : ℝ) (hC : 0 ≤ C_poly) :
    ∃ (n₀ : ℕ) (c_pool : ℝ), 0 < c_pool ∧
      ∀ {n B : ℕ}, n₀ ≤ n → Even n → 1 ≤ B →
        ∀ {lamH ε δ N : ℝ},
          0 < lamH → 0 < ε → 192 ≤ lamH / ε → 0 < δ → δ ≤ 1 / 3 →
          lamH / ε ≤ (n : ℝ) ^ C_poly → δ⁻¹ ≤ (n : ℝ) ^ C_poly → 0 ≤ N →
          let L := lamH / ε
          let s := min (n : ℝ) L
          let RealHF : Set (Ket (HalfFilled n)) := {ψ | IsRealKet ψ}
          (∀ P : AdaptiveBatchProtocol (QubitVec n) (PoolGate n → ℝ) B,
            IsPoolListMagProtocol n B lamH ε δ N RealHF P →
            c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
            (B = 1 → c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (s / δ) ≤ N) ∧
            c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ)) ≤ N) ∧
          (∀ P : AdaptiveBatchProtocol (QubitVec n) (PoolGate n) B,
            IsPoolGapSelectProtocol n B lamH ε δ N RealHF P →
            c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
            (B = 1 → c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ) ≤ N) ∧
            c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ)) ≤ N) := by
  obtain ⟨n₀, hn₀64, hn₀⟩ := exists_n0_pool_poly C_poly hC
  refine ⟨n₀, (1 : ℝ) / (10 : ℝ) ^ 22, by positivity, ?_⟩
  intro n B hn heven hB1 lamH ε δ N hlam hε hL hδ0 hδ1 hL_poly hδ_poly hN_nn
  set L := lamH / ε
  rcases hn₀ n hn L δ hL hδ0 hδ1 hL_poly hδ_poly with ⟨hcap1, hcap2, _, hcap4, hcap5, _⟩
  set u : ℝ := 24 / L
  set d : ℕ := min n (Nat.floor (L / 96))
  have hfl2 : 2 ≤ Nat.floor (L / 96) := Nat.le_floor (by linarith)
  have hd2 : 2 ≤ d := le_min (by omega) hfl2
  have hd_n : d ≤ n := min_le_left _ _
  have hdu : (d : ℝ) * u ≤ 1 / 4 := by
    have hd_fl : (d : ℝ) ≤ L / 96 := le_trans (by exact_mod_cast min_le_right n _) (Nat.floor_le (by linarith))
    dsimp only [u]
    calc (d : ℝ) * (24 / L) ≤ (L / 96) * (24 / L) := mul_le_mul_of_nonneg_right hd_fl (by positivity)
      _ = 1 / 4 := by field_simp [show L ≠ 0 by linarith]; norm_num
  have hd_cond : d = n ∨ L / 192 ≤ (d : ℝ) ^ 2 := by
    by_cases h : n ≤ Nat.floor (L / 96)
    · left; exact min_eq_left h
    · right
      have hdeq : d = Nat.floor (L / 96) := min_eq_right (le_of_not_ge h)
      rw [hdeq]
      have hfl_ge : L / 192 ≤ (Nat.floor (L / 96) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (L / 96)
        have hge2 : (2 : ℝ) ≤ L / 96 := by linarith
        linarith
      have h1 : (1 : ℝ) ≤ (Nat.floor (L / 96) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.floor (L / 96))
      nlinarith
  have htrans_all : ∀ m₀ : ℕ, (m₀ : ℝ) ≤ 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2 →
      PoolEnsembleTransfer n d m₀ lamH ε δ u {ψ : Ket (HalfFilled n) | IsRealKet ψ} := by
    intro m₀ hm₀_le
    set D : ℝ := (Fintype.card (HalfFilled n) : ℝ)
    set M_cap : ℝ := 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2
    have hD_pos : 0 < D := Nat.cast_pos.mpr (card_halfFilled_pos n)
    have hm2 : (m₀ : ℝ) ^ 2 ≤ M_cap ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m₀) hm₀_le 2
    have htv_m : (1 / 2 : ℝ) * (m₀ : ℝ) ^ 2 * (2 / D) + (Real.exp ((m₀ : ℝ) ^ 2 * (2 / D) / 2) - 1) ≤ δ / 64 := by
      have h1 : (1 / 2 : ℝ) * (m₀ : ℝ) ^ 2 * (2 / D) ≤ (1 / 2 : ℝ) * M_cap ^ 2 * (2 / D) := by
        have : 0 ≤ (1 / 2 : ℝ) * (2 / D) := by positivity
        nlinarith
      have h2 : Real.exp ((m₀ : ℝ) ^ 2 * (2 / D) / 2) ≤ Real.exp (M_cap ^ 2 * (2 / D) / 2) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm2 (by positivity)) (by norm_num))
      linarith
    have hgood_m : 16 * ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) * (lamH / ε) ^ 2 * (1 / D) ≤ δ / 64 := by
      have h20 : (1 : ℝ) / D ≤ (64 + 16 * (n : ℝ) ^ 2) / D :=
        div_le_div_of_nonneg_right (by nlinarith) hD_pos.le
      calc 16 * ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) * L ^ 2 * (1 / D)
          ≤ 16 * ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) * L ^ 2 * ((64 + 16 * (n : ℝ) ^ 2) / D) :=
            mul_le_mul_of_nonneg_left h20 (by positivity)
        _ ≤ δ / 64 := hcap4
    exact realRandPhase_poolEnsembleTransfer (by omega) hlam hε htv_m hgood_m
  exact pool_batches_of_transfer heven (le_trans hn₀64 hn) hB1 rfl hL hlam hε hδ0 hδ1
    le_rfl (div_le_div_of_nonneg_right (by norm_num) (by linarith))
    (by rw [div_le_iff₀ (by linarith)]; linarith)
    hd2 hd_n hdu hd_cond hN_nn ⟨hcap1, hcap5⟩ htrans_all

end PoolLowerEngines

end WUP.FermionicPool
