import WUP.ADAPTGradients.DiscussionAndTables
import WUP.ADAPTGradients.GradientsAndPaths
import WUP.ADAPTGradients.UnifiedPropL2
import WUP.ADAPTGradients.RecycledCalAndL1

/-!
# Paper Claims Closure Core (`TABLES`, `TRIAL` Core)

Self-contained core closure for the `TABLES` and `TRIAL` Core v26 correspondence findings from
the paper correspondence review (using ONLY the 116 already-certified `WUP.*` modules,
zero edits to any existing file; `PATH` Core lives in `WUP.ADAPTGradients.PaperClaimsClosurePath`):

1. **Section 1 (`TABLES` — `app_extensions.tex:332–401, 466–495`):**
   - `EligibleCitedTomoContract`: class-restricted external shadow-tomography baseline contract
     requiring accuracy ONLY on eligible observable families (e.g. `IsFlaggedFermionicDegLe4`),
     with transparent external literature rate predicates (`IsMatchgateRate`,
     `IsFermionicColoringRate`, `IsBellSignsRate` — zero `axiom`s).
   - `table4_eligible_cited_deduction`, `table4_all_three_cited_rows_fermionic`,
     `table5_eligible_cited_deduction`, `table5_all_three_cited_rows_fermionic`, and
     `table5_crossover_in_allowed_interval` (verifying `x = M^(1/6)` and `x = √M` inside `[1, L]`).
   - `restrictedShiftShotDist` & `table4_restricted_shifts_simultaneous_experiment`:
     actual quantum shot experiment connecting restricted parameter-shift draws (`pauliPOVM` on
     `R_±(Q_j) ρ R_±(Q_j)†`) with threshold skipping directly to the simultaneous `≥ 1 - δ`
     Hoeffding error event in total shots `(8 ln(2 M / δ) + 4) β² S₂ / ε²`.
   - `ContCoherentStep` / `ContCoherentProgram` & `table5_continuous_uccsd_coherent_from_indexed_suffix`:
     builds the `r = 0` continuous UCCSD coherent purification directly from permitted `U_ref`,
     `U_ref†`, coherently indexed suffix `W_idx`, `W_idx†`, and `U_H`, counting exact oracle calls
     `Õ(√M β L)` and bounding BOTH Riemann time-grid bias (`≤ ε / 2`) AND coherent estimation
     (`≤ ε / 2`) against the actual continuous `HasDerivAt` derivative `contTiedTarget`.

2. **Section 2 (`TRIAL` Core — `app_gradients.tex:65–77`, `sec_applications.tex:98–112`):**
   - `unflaggedShiftPullback` & `costedSeqTwoRun`: unflagged `n`-qubit reversed-shift protocol
     running Theorem 1 separately on `ρ_+` and `ρ_-` at `δ / 2` each, subtracting and rescaling.
   - `thm_trial_copy_unflagged_2n_pauli`: unconditional unflagged `≤ 2n`-qubit Theorem 1 reduction
     (strictly `2n`, NOT `2(n+1)`) accommodating output size `B_tied` in classical work + `O(N n)`
     shift gates + `B ≤ 2` + simultaneous `≥ 1 - δ` accuracy.
   - `regression_TRIAL_unflagged_2n_two_cols_tied`: concrete `n = 2, M = 2, B_tied = 3` check
     exercising two nonzero columns, three tied rows, and strict `2n = 4 < 6 = 2(n+1)` width.
-/

open BigOperators Complex Matrix WUP.Foundations WUP.WeakMeasurement WUP.GeneralTomography
open WUP.PauliTomography WUP.FermionicPool
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

namespace WUP.ADAPTGradients

noncomputable section

/-! ## Section 1 (`TABLES`): Class-Specialized Cited Contracts, Restricted-Shift Experiment,
    & Continuous Indexed-Suffix Coherent Purification (`app_extensions.tex:332–401, 466–495`) -/

section TablesClosure

/-! ### 1.1 Observable-Class-Restricted External Baseline Contracts -/

/-- A Pauli string `P : PauliString n` is a fermionic Majorana word of degree at most `4`
    (even parity, `≤ 4` Majorana operators, up to sign `±1`). -/
def IsMajoranaDegLe4 {n : ℕ} (P : PauliString n) : Prop :=
  ∃ (S : Finset (Fin (2 * n))) (σ : ℝ),
    (σ = 1 ∨ σ = -1) ∧ Even S.card ∧ S.card ≤ 4 ∧
    majoranaWord n S = (σ : ℂ) • pauliMat P

/-- A list of flagged Pauli observables on `n + 1` qubits is in the eligible fermionic
    degree-≤4 class (`-Y ⊗ P_j` with `P_j` a degree-≤4 Majorana word). -/
def IsFlaggedFermionicDegLe4 {n M : ℕ} (Q : Fin M → PauliString (n + 1)) : Prop :=
  ∀ j : Fin M, ∃ P : PauliString n, Q j = Fin.cons Pauli1.Y P ∧ IsMajoranaDegLe4 P

/-- Every canonical Majorana word of even degree `≤ 4` yields a `IsMajoranaDegLe4` Pauli string. -/
lemma isMajoranaDegLe4_of_even_le4 {n : ℕ} (S : Finset (Fin (2 * n)))
    (heven : Even S.card) (hle : S.card ≤ 4) :
    ∃ (σ : ℝ) (P : PauliString n),
      (σ = 1 ∨ σ = -1) ∧ majoranaWord n S = (σ : ℂ) • pauliMat P ∧ IsMajoranaDegLe4 P := by
  obtain ⟨σ, P, hσ, hmat⟩ := majoranaWord_eq_sign_pauliMat n S
  exact ⟨σ, P, hσ, hmat, ⟨S, σ, hσ, heven, hle, hmat⟩⟩

/-- **Class-Specialized External Literature Baseline Contract (`app_extensions.tex:351–358`):**
    Unlike the unrestricted `CitedBaselineTomoContract`, `run` requires accuracy ONLY on
    observable lists satisfying the predicate `Eligible Q` (e.g., `IsFlaggedFermionicDegLe4`
    for matchgates `[WHLB23]` and fermionic coloring `[KGKB24, JJSW25]`).
    Explicitly external — NEVER an `axiom`. -/
structure EligibleCitedTomoContract (n M : ℕ)
    (Eligible : (Fin M → PauliString (n + 1)) → Prop) where
  batchOf : ℝ → ℝ → ℕ
  copiesOf : ℝ → ℝ → ℝ
  copiesOf_nonneg : ∀ α δ, 0 < α → 0 < δ → 0 ≤ copiesOf α δ
  copiesOf_mono : ∀ {α₁ α₂ δ}, 1 ≤ α₁ → α₁ ≤ α₂ → 0 < δ → copiesOf α₁ δ ≤ copiesOf α₂ δ
  batchOf_mono : ∀ {α₁ α₂ δ}, 1 ≤ α₁ → α₁ ≤ α₂ → 0 < δ → batchOf α₁ δ ≤ batchOf α₂ δ
  run : ∀ (Q : Fin M → PauliString (n + 1)) (_hElig : Eligible Q)
      {α δ : ℝ} (_hα : 1 ≤ α) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
    ∃ (Prot : AdaptiveBatchProtocol (QubitVec (n + 1)) (Fin M → ℝ) (batchOf α δ)),
      (∀ τ : AdaptiveBatchProtocol.Transcript Prot,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤ copiesOf α δ) ∧
      ∀ ρ : MState (QubitVec (n + 1)),
        1 - δ ≤ protocolEventProb Prot ρ (fun est =>
          ∀ j : Fin M, |est j - ρ.exp_val (pauliHerm (Q j))| ≤ 1 / α)

/-- External literature rate specification for Matchgates (`[WHLB23]`):
    `B = 1`, `copies ≤ C_mg * n² * α² * paperLog(M / δ)` on eligible degree-≤4 flagged words. -/
def IsMatchgateRate {n M : ℕ} {E : (Fin M → PauliString (n + 1)) → Prop}
    (C_mg : ℝ) (base : EligibleCitedTomoContract n M E) : Prop :=
  0 < C_mg ∧ ∀ α δ, 1 ≤ α → 0 < δ →
    base.batchOf α δ = 1 ∧
    base.copiesOf α δ ≤ C_mg * (n : ℝ) ^ 2 * α ^ 2 * paperLog ((M : ℝ) / δ)

/-- External literature rate specification for Fermionic Coloring (`[KGKB24, JJSW25]`):
    `B = 2`, `copies ≤ C_fc * α⁶ * paperLog(M / δ)` on eligible degree-≤4 flagged words. -/
def IsFermionicColoringRate {n M : ℕ} {E : (Fin M → PauliString (n + 1)) → Prop}
    (C_fc : ℝ) (base : EligibleCitedTomoContract n M E) : Prop :=
  0 < C_fc ∧ ∀ α δ, 1 ≤ α → 0 < δ →
    base.batchOf α δ = 2 ∧
    base.copiesOf α δ ≤ C_fc * α ^ 6 * paperLog ((M : ℝ) / δ)

/-- External literature rate specification for Bell + Collective Sign Tests (`[HKP21]`):
    `B ≤ C_b * α² * paperLog(M / δ)`, `copies ≤ C_s * α⁴ * paperLog(M / δ)`. -/
def IsBellSignsRate {n M : ℕ} {E : (Fin M → PauliString (n + 1)) → Prop}
    (C_b C_s : ℝ) (base : EligibleCitedTomoContract n M E) : Prop :=
  0 < C_b ∧ 0 < C_s ∧ ∀ α δ, 1 ≤ α → 0 < δ →
    (base.batchOf α δ : ℝ) ≤ C_b * α ^ 2 * paperLog ((M : ℝ) / δ) ∧
    base.copiesOf α δ ≤ C_s * α ^ 4 * paperLog ((M : ℝ) / δ)

lemma l2_opNorm_unitary_le_one_core {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) : ‖U‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have hsq : ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) U) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact (vecNormSq_unitary_mulVec hU v.ofLp).le
  nlinarith [norm_nonneg v, norm_nonneg (((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) U) v)]

/-- **Class-Specialized Table 4 Shifted-Mixture Deduction (`app_extensions.tex:351–381`):**
    Requires the external baseline `base` to work ONLY on observable lists satisfying `Eligible`,
    and proves exact recovery of tied gradients `∑_j β_mat b j * gradDir H ρ (pauliHerm (P j))`
    on `liftFlagState (revShiftFlagState c P_H hlam ρ)`. -/
theorem table4_eligible_cited_deduction {n M T_H B_tied : ℕ}
    {Eligible : (Fin M → PauliString (n + 1)) → Prop}
    (base : EligibleCitedTomoContract n M Eligible)
    (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|)
    (P : Fin M → PauliString n)
    (hElig : Eligible (fun j => Fin.cons Pauli1.Y (P j)))
    (β_mat : Fin B_tied → Fin M → ℝ) {β ε δ : ℝ}
    (hβ : 1 ≤ β) (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    (hε : 0 < ε) (hL : 1 ≤ (∑ l : Fin T_H, |c l|) / ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let lamH : ℝ := ∑ l : Fin T_H, |c l|
    let H : HermitianMat (QubitVec n) ℂ :=
      h0 • (1 : HermitianMat (QubitVec n) ℂ) + ∑ l : Fin T_H, c l • pauliHerm (P_H l)
    let L := lamH / ε
    let α := β * L
    ∃ (Prot : AdaptiveBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) (base.batchOf α δ)),
      (∀ τ : AdaptiveBatchProtocol.Transcript Prot,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤ base.copiesOf α δ) ∧
      ∀ (ρ : MState (QubitVec n)),
        1 - δ ≤ protocolEventProb Prot (liftFlagState (revShiftFlagState c P_H hlam ρ)) (fun out =>
          ∀ b : Fin B_tied,
            |out b - ∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (P j))| ≤ ε) := by
  intro lamH H L α
  have hα : 1 ≤ α := one_le_mul_of_one_le_of_one_le hβ hL
  let Q : Fin M → PauliString (n + 1) := fun j => Fin.cons Pauli1.Y (P j)
  obtain ⟨rawProt, hcopies, hacc⟩ := base.run Q hElig hα hδ0 hδ1
  let post : (Fin M → ℝ) → Fin B_tied → ℝ := fun est b => ∑ j : Fin M, β_mat b j * (-(lamH * est j))
  refine ⟨extMapProtocolOut post rawProt, ?_, ?_⟩
  · intro τ
    rcases extMapProtocolOut_copies post rawProt τ with ⟨τ₀, hτ₀⟩
    rw [hτ₀]; exact hcopies τ₀
  · intro ρ
    rw [extMapProtocolOut_event_prob]
    refine le_trans (hacc (liftFlagState (revShiftFlagState c P_H hlam ρ)))
      (probEvent_mono _ fun τ hτ b => ?_)
    have hshift := (direct_reverse_shift_identity h0 c P_H hlam ρ).2.1
    have hgrad_eq : ∀ j : Fin M,
        gradDir H ρ (pauliHerm (P j)) =
          -(lamH * (liftFlagState (revShiftFlagState c P_H hlam ρ)).exp_val (pauliHerm (Q j))) := by
      intro j
      have h1 := hshift (pauliHerm (P j))
      have h2 := liftFlagState_exp_val (revShiftFlagState c P_H hlam ρ) (negYFlagOp (pauliHerm (P j)))
      rw [liftFlagHerm_negY_pauli (P j)] at h2
      have hneg : (liftFlagState (revShiftFlagState c P_H hlam ρ)).exp_val (-(pauliHerm (Q j))) =
          -((liftFlagState (revShiftFlagState c P_H hlam ρ)).exp_val (pauliHerm (Q j))) := by
        rw [MState.exp_val, MState.exp_val, inner_neg_right]
      have hdiv : -((liftFlagState (revShiftFlagState c P_H hlam ρ)).exp_val (pauliHerm (Q j))) =
          gradDir H ρ (pauliHerm (P j)) / lamH := by
        rw [← hneg, h2]; exact h1
      have hlam_ne : lamH ≠ 0 := hlam.ne'
      have hmul := congrArg (lamH * ·) hdiv
      have hrhs : lamH * (gradDir H ρ (pauliHerm (P j)) / lamH) = gradDir H ρ (pauliHerm (P j)) := by
        field_simp [hlam_ne]
      linarith
    dsimp only [post]
    simp_rw [hgrad_eq]
    rw [← Finset.sum_sub_distrib]
    have hrew : ∀ j : Fin M,
        β_mat b j * (-(lamH * AdaptiveBatchProtocol.transcriptOut τ j)) -
          β_mat b j * (-(lamH * (liftFlagState (revShiftFlagState c P_H hlam ρ)).exp_val (pauliHerm (Q j)))) =
        -(β_mat b j * lamH * (AdaptiveBatchProtocol.transcriptOut τ j -
          (liftFlagState (revShiftFlagState c P_H hlam ρ)).exp_val (pauliHerm (Q j)))) :=
      fun _ => by ring
    simp_rw [hrew, Finset.sum_neg_distrib, abs_neg]
    have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
    calc |∑ j : Fin M, β_mat b j * lamH * (AdaptiveBatchProtocol.transcriptOut τ j -
            (liftFlagState (revShiftFlagState c P_H hlam ρ)).exp_val (pauliHerm (Q j)))|
        ≤ ∑ j : Fin M, |β_mat b j * lamH * (AdaptiveBatchProtocol.transcriptOut τ j -
            (liftFlagState (revShiftFlagState c P_H hlam ρ)).exp_val (pauliHerm (Q j)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin M, |β_mat b j| * (lamH * (1 / α)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul, abs_of_pos hlam, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hτ j) hlam.le) (abs_nonneg _)
      _ = (∑ j : Fin M, |β_mat b j|) * (lamH * (1 / α)) := by rw [← Finset.sum_mul]
      _ ≤ β * (lamH * (1 / α)) := mul_le_mul_of_nonneg_right (hβ_row b) (by positivity)
      _ = ε := by
          have hlam_ne : lamH ≠ 0 := hlam.ne'
          simp only [α, L]; field_simp [hβpos.ne', hlam_ne, hε.ne']

/-- **Table 4 All Three Cited Rows Explicitly Derived on Eligible Fermionic Degree-≤4 Words
    (`app_extensions.tex:351–381`, `tab:chemistry-adapt`):**
    Specializes `table4_eligible_cited_deduction` to `IsFlaggedFermionicDegLe4` and explicitly
    derives the exact printed `(n, L, M, δ)` scaling of all three cited external rows:
    1. Matchgates (`[WHLB23]`): `B = 1`, copies `≤ C_mg · β² · n² · L² · log(M/δ)`;
    2. Fermionic coloring (`[KGKB24, JJSW25]`): `B = 2`, copies `≤ C_fc · β⁶ · L⁶ · log(M/δ)`;
    3. Bell + sign tests (`[HKP21]`): `B ≤ C_b · β² · L² · log(M/δ)`, copies `≤ C_s · β⁴ · L⁴ · log(M/δ)`. -/
theorem table4_all_three_cited_rows_fermionic {n M T_H B_tied : ℕ}
    (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|)
    (P : Fin M → PauliString n) (hDeg : ∀ j : Fin M, IsMajoranaDegLe4 (P j))
    (β_mat : Fin B_tied → Fin M → ℝ) {β ε δ : ℝ}
    (hβ : 1 ≤ β) (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    (hε : 0 < ε) (hL : 1 ≤ (∑ l : Fin T_H, |c l|) / ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {C_mg C_fc C_b C_s : ℝ}
    (mgBase : EligibleCitedTomoContract n M IsFlaggedFermionicDegLe4)
    (hMG : IsMatchgateRate C_mg mgBase)
    (fcBase : EligibleCitedTomoContract n M IsFlaggedFermionicDegLe4)
    (hFC : IsFermionicColoringRate C_fc fcBase)
    (bsBase : EligibleCitedTomoContract n M IsFlaggedFermionicDegLe4)
    (hBS : IsBellSignsRate C_b C_s bsBase) :
    let lamH : ℝ := ∑ l : Fin T_H, |c l|
    let H : HermitianMat (QubitVec n) ℂ :=
      h0 • (1 : HermitianMat (QubitVec n) ℂ) + ∑ l : Fin T_H, c l • pauliHerm (P_H l)
    let L := lamH / ε
    let σ := fun ρ => liftFlagState (revShiftFlagState c P_H hlam ρ)
    let ok := fun (ρ : MState (QubitVec n)) (out : Fin B_tied → ℝ) =>
      ∀ b : Fin B_tied, |out b - ∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (P j))| ≤ ε
    -- Row 2 (Matchgates `[WHLB23]`): `B = 1`, `O(n² L² log(M/δ))`
    (∃ (P_mg : AdaptiveBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) 1),
      (∀ τ : AdaptiveBatchProtocol.Transcript P_mg, (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
        C_mg * β ^ 2 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((M : ℝ) / δ)) ∧
      (∀ ρ, 1 - δ ≤ protocolEventProb P_mg (σ ρ) (ok ρ))) ∧
    -- Row 3 (Fermionic coloring `[KGKB24, JJSW25]`): `B = 2`, `O(L⁶ log(M/δ))`
    (∃ (P_fc : AdaptiveBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) 2),
      (∀ τ : AdaptiveBatchProtocol.Transcript P_fc, (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
        C_fc * β ^ 6 * L ^ 6 * paperLog ((M : ℝ) / δ)) ∧
      (∀ ρ, 1 - δ ≤ protocolEventProb P_fc (σ ρ) (ok ρ))) ∧
    -- Row 4 (Bell + collective signs `[HKP21]`): `B = O(L² log(M/δ))`, `O(L⁴ log(M/δ))`
    (∃ (B_bs : ℕ) (P_bs : AdaptiveBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B_bs),
      (B_bs : ℝ) ≤ C_b * β ^ 2 * L ^ 2 * paperLog ((M : ℝ) / δ) ∧
      (∀ τ : AdaptiveBatchProtocol.Transcript P_bs, (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
        C_s * β ^ 4 * L ^ 4 * paperLog ((M : ℝ) / δ)) ∧
      (∀ ρ, 1 - δ ≤ protocolEventProb P_bs (σ ρ) (ok ρ))) := by
  intro lamH H L σ ok
  have hElig : IsFlaggedFermionicDegLe4 (fun j => Fin.cons Pauli1.Y (P j)) :=
    fun j => ⟨P j, rfl, hDeg j⟩
  have hα : 1 ≤ β * L := one_le_mul_of_one_le_of_one_le hβ hL
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨P0, hcp, hacc⟩ :=
      table4_eligible_cited_deduction mgBase h0 c P_H hlam P hElig β_mat hβ hβ_row hε hL hδ0 hδ1
    obtain ⟨hB1, hC_le⟩ := hMG.2 (β * L) δ hα hδ0
    refine ⟨liftBatchBound (le_of_eq hB1) P0, ?_, ?_⟩
    · intro τ
      obtain ⟨τ₀, hτ₀⟩ := liftBatchBound_copies (le_of_eq hB1) P0 τ
      calc (AdaptiveBatchProtocol.transcriptCopies τ : ℝ)
          = (AdaptiveBatchProtocol.transcriptCopies τ₀ : ℝ) := by rw [hτ₀]
        _ ≤ mgBase.copiesOf (β * L) δ := hcp τ₀
        _ ≤ C_mg * (n : ℝ) ^ 2 * (β * L) ^ 2 * paperLog ((M : ℝ) / δ) := hC_le
        _ = C_mg * β ^ 2 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((M : ℝ) / δ) := by ring
    · intro ρ
      rw [liftBatchBound_event_prob (le_of_eq hB1) P0]
      exact hacc ρ
  · obtain ⟨P0, hcp, hacc⟩ :=
      table4_eligible_cited_deduction fcBase h0 c P_H hlam P hElig β_mat hβ hβ_row hε hL hδ0 hδ1
    obtain ⟨hB2, hC_le⟩ := hFC.2 (β * L) δ hα hδ0
    refine ⟨liftBatchBound (le_of_eq hB2) P0, ?_, ?_⟩
    · intro τ
      obtain ⟨τ₀, hτ₀⟩ := liftBatchBound_copies (le_of_eq hB2) P0 τ
      calc (AdaptiveBatchProtocol.transcriptCopies τ : ℝ)
          = (AdaptiveBatchProtocol.transcriptCopies τ₀ : ℝ) := by rw [hτ₀]
        _ ≤ fcBase.copiesOf (β * L) δ := hcp τ₀
        _ ≤ C_fc * (β * L) ^ 6 * paperLog ((M : ℝ) / δ) := hC_le
        _ = C_fc * β ^ 6 * L ^ 6 * paperLog ((M : ℝ) / δ) := by ring
    · intro ρ
      rw [liftBatchBound_event_prob (le_of_eq hB2) P0]
      exact hacc ρ
  · obtain ⟨P0, hcp, hacc⟩ :=
      table4_eligible_cited_deduction bsBase h0 c P_H hlam P hElig β_mat hβ hβ_row hε hL hδ0 hδ1
    obtain ⟨hB_le, hC_le⟩ := hBS.2.2 (β * L) δ hα hδ0
    refine ⟨bsBase.batchOf (β * L) δ, P0, ?_, ?_, hacc⟩
    · calc (bsBase.batchOf (β * L) δ : ℝ)
          ≤ C_b * (β * L) ^ 2 * paperLog ((M : ℝ) / δ) := hB_le
        _ = C_b * β ^ 2 * L ^ 2 * paperLog ((M : ℝ) / δ) := by ring
    · intro τ
      calc (AdaptiveBatchProtocol.transcriptCopies τ : ℝ)
          ≤ bsBase.copiesOf (β * L) δ := hcp τ
        _ ≤ C_s * (β * L) ^ 4 * paperLog ((M : ℝ) / δ) := hC_le
        _ = C_s * β ^ 4 * L ^ 4 * paperLog ((M : ℝ) / δ) := by ring

private lemma stage2_clipped_tied_err_le_core {M : ℕ} {β_row m raw : Fin M → ℝ}
    {β T ε τ η f_tilde f_true : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hβ : 1 ≤ β) (hτ_eq : τ = ε / (2 * β * T))
    (hβ_row : ∑ j : Fin M, |β_row j| ≤ β)
    (hft0 : 0 ≤ f_tilde) (hft_η : f_tilde * η ≤ τ / 4) (hft_err : |f_tilde - f_true| ≤ τ / 16)
    (hm_le1 : ∀ j : Fin M, |m j| ≤ 1)
    (hraw_err : ∀ j : Fin M, |raw j - m j| ≤ η) :
    |∑ j : Fin M, β_row j * (T * f_tilde * max (-1) (min 1 (raw j))) -
      ∑ j : Fin M, β_row j * (T * f_true * m j)| ≤ ε / 2 := by
  have hτ : 0 < τ := by rw [hτ_eq]; positivity
  have hdiff : ∑ j : Fin M, β_row j * (T * f_tilde * max (-1) (min 1 (raw j))) -
        ∑ j : Fin M, β_row j * (T * f_true * m j) =
      ∑ j : Fin M, β_row j * (T * (f_tilde * max (-1) (min 1 (raw j)) - f_true * m j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  have hcoord : ∀ j : Fin M,
      |f_tilde * max (-1) (min 1 (raw j)) - f_true * m j| ≤ (5 / 16 : ℝ) * τ := by
    intro j
    have hm_err : |max (-1) (min 1 (raw j)) - m j| ≤ η :=
      (abs_clip_sub_le (hm_le1 j)).trans (hraw_err j)
    have hsplit : f_tilde * max (-1) (min 1 (raw j)) - f_true * m j =
        f_tilde * (max (-1) (min 1 (raw j)) - m j) + (f_tilde - f_true) * m j := by ring
    rw [hsplit]
    calc |f_tilde * (max (-1) (min 1 (raw j)) - m j) + (f_tilde - f_true) * m j|
        ≤ |f_tilde * (max (-1) (min 1 (raw j)) - m j)| + |(f_tilde - f_true) * m j| := abs_add_le _ _
      _ = f_tilde * |max (-1) (min 1 (raw j)) - m j| + |f_tilde - f_true| * |m j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hft0]
      _ ≤ f_tilde * η + (τ / 16) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hm_err hft0)
            (mul_le_mul hft_err (hm_le1 j) (abs_nonneg _) (by positivity))
      _ ≤ τ / 4 + τ / 16 := by linarith only [hft_η]
      _ = (5 / 16 : ℝ) * τ := by ring
  calc |∑ j : Fin M, β_row j * (T * (f_tilde * max (-1) (min 1 (raw j)) - f_true * m j))|
      ≤ ∑ j : Fin M, |β_row j * (T * (f_tilde * max (-1) (min 1 (raw j)) - f_true * m j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin M, |β_row j| * (T * ((5 / 16 : ℝ) * τ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul, abs_of_pos hT]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcoord j) hT.le) (abs_nonneg _)
    _ = (∑ j : Fin M, |β_row j|) * (T * ((5 / 16 : ℝ) * τ)) := by rw [← Finset.sum_mul]
    _ ≤ β * (T * ((5 / 16 : ℝ) * τ)) := mul_le_mul_of_nonneg_right hβ_row (by positivity)
    _ = (5 / 32 : ℝ) * ε := by
        rw [hτ_eq]; have hβ0 : β ≠ 0 := by linarith only [hβ]
        field_simp [hT.ne', hβ0]; ring
    _ ≤ ε / 2 := by linarith

/-- **Class-Specialized Table 5 Amplified-Suffix Deduction (`app_extensions.tex:357–358, 475–495`):**
    Same operational `TwoStageGradProtocol` on `ampSuffixState` with proved Grover preparation
    cost `4 (2 r + 1) ≤ 24 β (L / x)`, requiring ONLY `Eligible (fun j => Fin.cons Pauli1.Y (P j))`. -/
theorem table5_eligible_cited_deduction {n M a_H B_tied : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {Eligible : (Fin M → PauliString (n + 1)) → Prop}
    (base : EligibleCitedTomoContract n M Eligible) (hM : 1 ≤ M)
    (H : HermitianMat (QubitVec n) ℂ) {lamH : ℝ} (hlam : 0 < lamH)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (P : Fin M → PauliString n)
    (hElig : Eligible (fun j => Fin.cons Pauli1.Y (P j)))
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {T : ℝ} (hT : 0 < T)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let L := lamH * T / ε
    ∃ P_prot : TwoStageGradProtocol n (Fin B_tied → ℝ),
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (pauliHerm (P j)))))
        1 - δ ≤ probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          P_prot.batchSize τ ≤ base.batchOf (24 * β * x) (δ / 4) ∧
          (P_prot.totalQueries τ : ℝ) ≤
            1441792 * β * L * paperLog ((M : ℝ) / δ) +
              24 * β * (L / x) * base.copiesOf (24 * β * x) (δ / 4) ∧
          (∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2)) := by
  intro L
  have hP_norm : ∀ j : Fin M, ‖(pauliHerm (P j)).mat‖ ≤ 1 := fun j => by
    rw [pauliHerm_mat]; exact l2_opNorm_unitary_le_one_core (pauliMat_unitary (P j))
  let τ_thr : ℝ := ε / (2 * β * T)
  have hτ : 0 < τ_thr := by dsimp only [τ_thr]; positivity
  let A : ℝ := lamH / τ_thr
  have hA_eq : A = 2 * β * L := by
    dsimp only [A, τ_thr, L]
    have hβ0 : β ≠ 0 := by linarith
    field_simp [hε.ne', hT.ne', hβ0]
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hδ4_pos : 0 < δ / 4 := by positivity
  have hδ4_lt : δ / 4 < 1 / 2 := by linarith
  by_cases hA_le : A ≤ 1
  · refine ⟨TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0), fun ψ => ?_⟩
    intro E Δ x target
    have hAA := grover_residual_aa_identity H hlam U_H hBE_H ψ
    have hΔ_le_τ : Δ ≤ τ_thr := hAA.2.1.2.2.1.trans ((div_le_one hτ).mp hA_le)
    have hx_ge1 : 1 ≤ x := le_max_left _ _
    have hok : ∀ τ : (TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).Transcript,
        (TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).batchSize τ ≤
          base.batchOf (24 * β * x) (δ / 4) ∧
        ((TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).totalQueries τ : ℝ) ≤
          1441792 * β * L * paperLog ((M : ℝ) / δ) +
            24 * β * (L / x) * base.copiesOf (24 * β * x) (δ / 4) ∧
        ∀ b : Fin B_tied, |(TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).output τ b - target b| ≤ ε / 2 := by
      intro τ
      rw [TwoStageGradProtocol.constZero_totalQueries, TwoStageGradProtocol.constZero_output, Nat.cast_zero]
      have hM_pos := paperLog_pos ((M : ℝ) / δ)
      have hcp_nn : 0 ≤ base.copiesOf (24 * β * x) (δ / 4) :=
        base.copiesOf_nonneg _ _ (by positivity) hδ4_pos
      refine ⟨Nat.zero_le _, by positivity, fun b => ?_⟩
      rw [zero_sub, abs_neg]
      calc |target b|
          ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ (fun j => pauliHerm (P j)) hP_norm
            p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
        _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_le_τ (by positivity)
        _ = ε / 2 := by
          dsimp only [τ_thr]
          have hβ0 : β ≠ 0 := by linarith
          field_simp [hT.ne', hβ0]
    have h1 : probEvent ((TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).runLaw
        U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).batchSize τ ≤
            base.batchOf (24 * β * x) (δ / 4) ∧
          ((TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).totalQueries τ : ℝ) ≤
            1441792 * β * L * paperLog ((M : ℝ) / δ) +
              24 * β * (L / x) * base.copiesOf (24 * β * x) (δ / 4) ∧
          ∀ b : Fin B_tied,
            |(TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).output τ b - target b| ≤ ε / 2) = 1 := by
      unfold probEvent
      rw [Finset.filter_true_of_mem (fun τ _ => hok τ)]
      exact (TwoStageGradProtocol.runLaw _ _ _ _ _ _ _).normalized
    rw [h1]; linarith
  push Not at hA_le
  let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
  let M_grid := 2 ^ m_bits
  let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
  let CalType := Fin (2 * k_med + 1) → Fin M_grid
  let t_hat : CalType → ℝ := fun runs => max 0 (min (1 / 2) (realMedian (fun i => circTurnDist (runs i))))
  let liftedP : Fin M → PauliString (n + 1) := fun j => Fin.cons Pauli1.Y (P j)
  have hstage2 : ∀ runs : CalType,
      ∃ (r_r B_r : ℕ) (prot_r : AdaptiveBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B_r),
        (1 / 4 < A * t_hat runs →
          let r := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
          let k := 2 * r + 1
          let f_tilde := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
          let y := Nat.ceil (f_tilde / τ_thr)
          let α_r : ℝ := 4 * (y : ℝ)
          r_r = r ∧ B_r = base.batchOf α_r (δ / 4) ∧
          (∀ t : prot_r.Transcript,
            (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤ base.copiesOf α_r (δ / 4)) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            (∀ raw : Fin M → ℝ,
              (∀ i : Fin M, |raw i - ρ.exp_val (pauliHerm (liftedP i))| ≤ 1 / α_r) →
              E (fun b => ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (-(raw j)))))) →
            1 - δ / 4 ≤ protocolEventProb prot_r ρ E) ∧
        (A * t_hat runs ≤ 1 / 4 →
          r_r = 0 ∧ B_r = 0 ∧ (∀ t : prot_r.Transcript, AdaptiveBatchProtocol.transcriptCopies t = 0) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            E (fun _ => 0) → protocolEventProb prot_r ρ E = 1) := by
    intro runs
    have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
    have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
    by_cases hbig : 1 / 4 < A * t_hat runs
    · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
      let k : ℕ := 2 * r + 1
      let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
      let y : ℕ := Nat.ceil (f_tilde / τ_thr)
      let α_r : ℝ := 4 * (y : ℝ)
      have hprops0 := (calib_least_odd_props hε hT hβ hlam (le_refl (0 : ℝ)) hlam.le hA_le hth_lo hth_hi hbig).1
      have hy_ge1 : 1 ≤ y := hprops0.2.2.2.1
      have hα_ge1 : 1 ≤ α_r := by
        dsimp only [α_r]; have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge1
        linarith
      obtain ⟨rawProt, hNt_bd, hacc_t⟩ := base.run liftedP hElig hα_ge1 hδ4_pos hδ4_lt
      let postProc : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
        ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (-(raw j))))
      refine ⟨r, base.batchOf α_r (δ / 4), extMapProtocolOut postProc rawProt, ?_, ?_⟩
      · intro _
        refine ⟨rfl, rfl, fun t => ?_, fun ρ E _ hE => ?_⟩
        · rcases extMapProtocolOut_copies postProc rawProt t with ⟨t₀, ht₀⟩
          rw [ht₀]; exact hNt_bd t₀
        · rw [extMapProtocolOut_event_prob]
          exact (hacc_t ρ).trans (probEvent_mono _ fun t ht => hE _ ht)
      · intro hle; linarith
    · push Not at hbig
      refine ⟨0, 0, .halt (fun _ => 0),
        fun hgt => (not_lt_of_ge hbig hgt).elim,
        fun _ => ⟨rfl, rfl, fun t => by cases t; rfl,
          fun ρ E _ hE => by rw [protocolEventProb_halt]; simp [hE]⟩⟩
  choose rOf batchOf protOf hbig_of hsmall_of using hstage2
  let P_prot : TwoStageGradProtocol n (Fin B_tied → ℝ) :=
    { m_bits := m_bits, k_med := k_med, rOf := rOf, batchOf := batchOf,
      liveQubitsOf := fun runs => (batchOf runs) * (n + 1) + a_H, protOf := protOf }
  refine ⟨P_prot, fun ψ => ?_⟩
  intro E Δ x target
  have hAA := grover_residual_aa_identity H hlam U_H hBE_H ψ
  have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _
  have hΔ_le : Δ ≤ lamH := hAA.2.1.2.2.1
  have ht0 : 0 ≤ Real.arcsin (Δ / lamH) / Real.pi := hAA.2.1.2.2.2.1
  have ht1 : Real.arcsin (Δ / lamH) / Real.pi ≤ 1 / 2 := hAA.2.1.2.2.2.2.1
  have hQPE := grover_qpe_calibration H hlam hA_le hδ0 U_H hBE_H ψ
  let t : ℝ := Real.arcsin (Δ / lamH) / Real.pi
  have hx_ge1 : 1 ≤ x := le_max_left _ _
  let QBound : ℝ := 1441792 * β * L * paperLog ((M : ℝ) / δ) +
    24 * β * (L / x) * base.copiesOf (24 * β * x) (δ / 4)
  have hQ_cal_bd : (P_prot.calQueries : ℝ) ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := by
    have hmed_bd := two_mul_clog_ceil_four_div_le hδ0 hδ1
    have hlog_mono : paperLog (1 / δ) ≤ paperLog ((M : ℝ) / δ) :=
      WUP.Foundations.paperLog_mono (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hM) hδ0.le)
    have hqpe_q := hQPE.2.2
    change (((4 * ((2 * k_med + 1) * (M_grid - 1)) : ℕ) : ℝ)) ≤ _
    rw [Nat.cast_mul, Nat.cast_mul]
    have hA_pos : 0 < A := lt_trans zero_lt_one hA_le
    calc (4 : ℝ) * (((2 * k_med + 1 : ℕ) : ℝ) * ((M_grid - 1 : ℕ) : ℝ))
        ≤ 4 * (((2 * k_med + 1 : ℕ) : ℝ) * (16384 * A)) := by
          have h1 := hqpe_q; rw [Nat.cast_mul] at h1; linarith
      _ ≤ 4 * ((11 * paperLog ((M : ℝ) / δ)) * (16384 * A)) := by
          have hle : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) := by linarith
          gcongr
      _ = 1441792 * β * L * paperLog ((M : ℝ) / δ) := by rw [hA_eq]; ring
  let Good : P_prot.CalRuns → Prop := fun runs => |t_hat runs - t| ≤ 1 / (1024 * A)
  let Bad : P_prot.Transcript → Prop := fun τ =>
    ¬ (P_prot.batchSize τ ≤ base.batchOf (24 * β * x) (δ / 4) ∧
       (P_prot.totalQueries τ : ℝ) ≤ QBound ∧
       ∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2)
  have hcal_fail : probEvent (qpeCalDist U_H hBE_H.1 P_prot.m_bits P_prot.k_med ψ) (fun runs => ¬ Good runs) ≤ δ / 4 := by
    refine (probEvent_mono _ fun runs hng => ?_).trans hQPE.2.1
    have hgt : 1 / (1024 * A) < |t_hat runs - t| := by dsimp only [Good] at hng; linarith
    exact lt_of_lt_of_le hgt (abs_clip0_half_sub_le ht0 ht1)
  have hcond_fail : ∀ runs : P_prot.CalRuns, Good runs →
      probEvent ((P_prot.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩) ≤ δ / 4 := by
    intro runs hgood
    have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
    have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
    by_cases hbig : 1 / 4 < A * t_hat runs
    · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
      let k : ℕ := 2 * r + 1
      let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
      let y : ℕ := Nat.ceil (f_tilde / τ_thr)
      let α_r : ℝ := 4 * (y : ℝ)
      rcases hbig_of runs hbig with ⟨hr_eq, hB_eq, hN_tr, hacc_r⟩
      have hprops := calib_least_odd_props hε hT hβ hlam hΔ0 hΔ_le hA_le hth_lo hth_hi hbig
      rcases hprops.2 hgood with ⟨⟨hΔ_pos, _⟩, hk_bd, hsin_kt, _, ⟨_, hft_err⟩, hy_bd⟩
      have hy_ge1 : 1 ≤ y := hprops.1.2.2.2.1
      have hα_ge1 : 1 ≤ α_r := by
        dsimp only [α_r]; have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge1
        linarith
      have hα_le : α_r ≤ 24 * β * x := by
        dsimp only [α_r]; have hy_bd' : (y : ℝ) ≤ 6 * β * x := hy_bd; linarith only [hy_bd']
      have hB_le : ∀ tr : (P_prot.protOf runs).Transcript,
          P_prot.batchSize ⟨runs, tr⟩ ≤ base.batchOf (24 * β * x) (δ / 4) := fun _ => by
        change batchOf runs ≤ base.batchOf (24 * β * x) (δ / 4)
        rw [hB_eq]; exact base.batchOf_mono hα_ge1 hα_le hδ4_pos
      have hQ_all : ∀ tr : (P_prot.protOf runs).Transcript, (P_prot.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
        intro tr
        have hNt' : (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ base.copiesOf (24 * β * x) (δ / 4) :=
          (hN_tr tr).trans (base.copiesOf_mono hα_ge1 hα_le hδ4_pos)
        have hk_bd' : (k : ℝ) ≤ 6 * β * (L / x) := hk_bd
        have h4k_bd : ((4 * k : ℕ) : ℝ) ≤ 24 * β * (L / x) := by push_cast; linarith only [hk_bd']
        have htomo_q : ((4 * (2 * P_prot.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤
            24 * β * (L / x) * base.copiesOf (24 * β * x) (δ / 4) := by
          change ((4 * (2 * rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤ _
          rw [hr_eq, Nat.cast_mul]
          exact mul_le_mul h4k_bd hNt' (Nat.cast_nonneg _) (by positivity)
        change ((P_prot.calQueries + 4 * (2 * P_prot.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤ QBound
        rw [Nat.cast_add]; dsimp only [QBound]; linarith
      let ρ_tomo := ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf r ψ
      have hSigma : ∀ D : HermitianMat (QubitVec n) ℂ,
          (lamH * calibRatio k t) * (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r))).exp_val
            (negYFlagOp D) = gradDir H (MState.pure ψ) D := by
        intro D
        rw [partialTraceAncilla_exp_val, (hAA.2.2 r D).2.1 hΔ_pos]
        have hsin_t : Real.sin (Real.pi * t) = Δ / lamH := hAA.2.1.2.2.2.2.2
        have hsin_kt' : 1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * t) := hsin_kt
        have hsin_k_ne : Real.sin (Real.pi * (k : ℝ) * t) ≠ 0 := by linarith only [hsin_kt']
        unfold calibRatio; rw [hsin_t]
        change lamH * (Δ / lamH / Real.sin (Real.pi * (k : ℝ) * t)) *
          (Real.sin (Real.pi * (k : ℝ) * t) / Δ * gradDir H (MState.pure ψ) D) = _
        field_simp [hlam.ne', hΔ_pos.ne', hsin_k_ne]
      have hcommon := grad_common_suffix_identity H (MState.pure ψ)
        (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r)))
        (lamH * calibRatio k t) T hSigma p_suf V_suf hV_suf
      have hmean : ∀ j : Fin M,
          T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (pauliHerm (P j)))) =
          T * (lamH * calibRatio k t) * (-(ρ_tomo.exp_val (pauliHerm (liftedP j)))) := by
        intro j
        rw [hcommon (pauliHerm (P j)), ← liftFlagState_exp_val _ (negYFlagOp (pauliHerm (P j))),
          liftFlagHerm_negY_pauli (P j)]
        change T * (lamH * calibRatio k t) * ρ_tomo.exp_val (-(pauliHerm (liftedP j))) = _
        rw [MState.exp_val, MState.exp_val, inner_neg_right]
      have hsucc : 1 - δ / 4 ≤ probEvent ((P_prot.protOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
          (fun tr => ¬ Bad ⟨runs, tr⟩) := by
        have hstate : ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ = ρ_tomo := by
          dsimp only [P_prot, ρ_tomo]; rw [hr_eq]
        rw [hstate]
        let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
        have hacc' : 1 - δ / 4 ≤ protocolEventProb (P_prot.protOf runs) ρ_tomo E_est := by
          refine hacc_r ρ_tomo E_est fun raw hraw b => ?_
          have htarg_eq : target b =
              ∑ j : Fin M, β_mat b j * (T * (lamH * calibRatio k t) * (-(ρ_tomo.exp_val (pauliHerm (liftedP j))))) := by
            dsimp only [target]; simp_rw [hmean]
          rw [htarg_eq]
          have hft_η : f_tilde * (1 / α_r) ≤ τ_thr / 4 := by
            dsimp only [α_r]
            have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            have hft_le_yt : f_tilde ≤ (y : ℝ) * τ_thr := (div_le_iff₀ hτ).mp (Nat.le_ceil _)
            linarith only [hft_le_yt]
          exact stage2_clipped_tied_err_le_core hT hε hβ rfl (hβ_row b)
            (le_trans (by positivity) hprops.1.2.2.1.1) hft_η hft_err
            (fun j => by
              rw [abs_neg]
              exact (exp_val_abs_le_opNorm ρ_tomo (pauliHerm (liftedP j))).trans (by
                rw [pauliHerm_mat]; exact l2_opNorm_unitary_le_one_core (pauliMat_unitary (liftedP j))))
            (fun j => by
              have h1 : -(raw j) - -(ρ_tomo.exp_val (pauliHerm (liftedP j))) =
                  -(raw j - ρ_tomo.exp_val (pauliHerm (liftedP j))) := by ring
              rw [h1, abs_neg]; exact hraw j)
        exact hacc'.trans (probEvent_mono _ fun tr htr => by
          rw [not_not]; exact ⟨hB_le tr, hQ_all tr, htr⟩)
      have hcompl := probEvent_compl ((P_prot.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩)
      linarith only [hsucc, hcompl]
    · push Not at hbig
      rcases hsmall_of runs hbig with ⟨_, hB0, hcp0, hout0⟩
      have hcal := (calibration_ratio_deriv_bound hτ hlam le_rfl (by linarith only [hτ]) hA_le hΔ0 hΔ_le hgood).1 hbig
      have hΔ_lt_τ : Δ < τ_thr := lt_of_le_of_lt hcal.1 hcal.2
      have hB_le : ∀ tr : (P_prot.protOf runs).Transcript,
          P_prot.batchSize ⟨runs, tr⟩ ≤ base.batchOf (24 * β * x) (δ / 4) := fun _ => by
        change batchOf runs ≤ base.batchOf (24 * β * x) (δ / 4)
        rw [hB0]; exact Nat.zero_le _
      have hQ_all : ∀ tr : (P_prot.protOf runs).Transcript, (P_prot.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
        intro tr
        have hzero_tr : P_prot.totalQueries ⟨runs, tr⟩ = P_prot.calQueries := by
          dsimp only [TwoStageGradProtocol.totalQueries]; rw [hcp0 tr]; simp
        rw [hzero_tr]
        have hcp_nn : 0 ≤ base.copiesOf (24 * β * x) (δ / 4) :=
          base.copiesOf_nonneg _ _ (by positivity) hδ4_pos
        dsimp only [QBound]
        have h2 : 0 ≤ 24 * β * (L / x) * base.copiesOf (24 * β * x) (δ / 4) := by positivity
        linarith
      have hsucc : 1 ≤ probEvent ((P_prot.protOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
          (fun tr => ¬ Bad ⟨runs, tr⟩) := by
        let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
        have h0_ok : E_est (fun _ => 0) := fun b => by
          dsimp only [E_est]
          rw [zero_sub, abs_neg]
          calc |target b|
              ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ (fun j => pauliHerm (P j)) hP_norm
                p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
            _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_lt_τ.le (by positivity)
            _ = ε / 2 := by
              dsimp only [τ_thr]
              have hβ0 : β ≠ 0 := by linarith
              field_simp [hT.ne', hβ0]
        have h1 : protocolEventProb (P_prot.protOf runs)
            (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ) E_est = 1 :=
          hout0 _ E_est h0_ok
        calc (1 : ℝ)
            = protocolEventProb (P_prot.protOf runs)
                (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ) E_est := h1.symm
          _ ≤ probEvent ((P_prot.protOf runs).transcriptLaw
                (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
                (fun tr => ¬ Bad ⟨runs, tr⟩) := probEvent_mono _ fun tr htr => by
                  rw [not_not]; exact ⟨hB_le tr, hQ_all tr, htr⟩
      have hcompl := probEvent_compl ((P_prot.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩)
      linarith only [hsucc, hcompl, hδ0]
  have hbad_le : probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad ≤ δ / 4 + δ / 4 :=
    probEvent_bindSigma_le _ _ Good Bad (by positivity) hcal_fail hcond_fail
  have hcompl := probEvent_compl (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad
  have hnn : probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ => ¬ Bad τ) =
      probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
        P_prot.batchSize τ ≤ base.batchOf (24 * β * x) (δ / 4) ∧
        (P_prot.totalQueries τ : ℝ) ≤ QBound ∧
        ∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2) := by
    unfold probEvent; refine Finset.sum_congr ?_ fun _ _ => rfl; ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad, not_not]
  rw [← hnn, hcompl]; linarith only [hbad_le, hδ0]

/-- **Table 5 All Three Cited Rows Explicitly Derived on Eligible Fermionic Degree-≤4 Words
    (`app_extensions.tex:357–358, 475–495`, `tab:chemistry-uccsd`):**
    Specializes `table5_eligible_cited_deduction` to `IsFlaggedFermionicDegLe4` and derives the
    exact printed `(n, L, x, M, δ)` scaling of all three cited external rows:
    1. Matchgates (`[WHLB23]`): `B ≤ 1`, queries `O(n² L x log(M/δ))`;
    2. Fermionic coloring (`[KGKB24, JJSW25]`): `B ≤ 2`, queries `O(L x⁵ log(M/δ))`;
    3. Bell + sign tests (`[HKP21]`): `B = O(x² log(M/δ))`, queries `O(L x³ log(M/δ))`. -/
theorem table5_all_three_cited_rows_fermionic {n M a_H B_tied : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hM : 1 ≤ M)
    (H : HermitianMat (QubitVec n) ℂ) {lamH : ℝ} (hlam : 0 < lamH)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (P : Fin M → PauliString n) (hDeg : ∀ j : Fin M, IsMajoranaDegLe4 (P j))
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {T : ℝ} (hT : 0 < T)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {C_mg C_fc C_b C_s : ℝ}
    (mgBase : EligibleCitedTomoContract n M IsFlaggedFermionicDegLe4)
    (hMG : IsMatchgateRate C_mg mgBase)
    (fcBase : EligibleCitedTomoContract n M IsFlaggedFermionicDegLe4)
    (hFC : IsFermionicColoringRate C_fc fcBase)
    (bsBase : EligibleCitedTomoContract n M IsFlaggedFermionicDegLe4)
    (hBS : IsBellSignsRate C_b C_s bsBase) :
    let L := lamH * T / ε
    let target : Ket (QubitVec n) → Fin B_tied → ℝ := fun ψ b =>
      ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
        gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (pauliHerm (P j)))))
    -- Matchgates: `B ≤ 1`, `O(L log(M/δ) + n² L x log(4M/δ))`
    (∃ P_mg : TwoStageGradProtocol n (Fin B_tied → ℝ),
      ∀ ψ : Ket (QubitVec n),
        let Δ := vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        1 - δ ≤ probEvent (P_mg.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          P_mg.batchSize τ ≤ 1 ∧
          (P_mg.totalQueries τ : ℝ) ≤
            1441792 * β * L * paperLog ((M : ℝ) / δ) +
              (24 ^ 3 : ℝ) * C_mg * β ^ 3 * (n : ℝ) ^ 2 * L * x * paperLog (4 * (M : ℝ) / δ) ∧
          (∀ b : Fin B_tied, |P_mg.output τ b - target ψ b| ≤ ε / 2))) ∧
    -- Fermionic coloring: `B ≤ 2`, `O(L log(M/δ) + L x⁵ log(4M/δ))`
    (∃ P_fc : TwoStageGradProtocol n (Fin B_tied → ℝ),
      ∀ ψ : Ket (QubitVec n),
        let Δ := vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        1 - δ ≤ probEvent (P_fc.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          P_fc.batchSize τ ≤ 2 ∧
          (P_fc.totalQueries τ : ℝ) ≤
            1441792 * β * L * paperLog ((M : ℝ) / δ) +
              (24 ^ 7 : ℝ) * C_fc * β ^ 7 * L * x ^ 5 * paperLog (4 * (M : ℝ) / δ) ∧
          (∀ b : Fin B_tied, |P_fc.output τ b - target ψ b| ≤ ε / 2))) ∧
    -- Bell + sign tests: `B ≤ O(x² log(4M/δ))`, `O(L log(M/δ) + L x³ log(4M/δ))`
    (∃ P_bs : TwoStageGradProtocol n (Fin B_tied → ℝ),
      ∀ ψ : Ket (QubitVec n),
        let Δ := vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        1 - δ ≤ probEvent (P_bs.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_bs.batchSize τ : ℝ) ≤ (24 ^ 2 : ℝ) * C_b * β ^ 2 * x ^ 2 * paperLog (4 * (M : ℝ) / δ) ∧
          (P_bs.totalQueries τ : ℝ) ≤
            1441792 * β * L * paperLog ((M : ℝ) / δ) +
              (24 ^ 5 : ℝ) * C_s * β ^ 5 * L * x ^ 3 * paperLog (4 * (M : ℝ) / δ) ∧
          (∀ b : Fin B_tied, |P_bs.output τ b - target ψ b| ≤ ε / 2))) := by
  intro L target
  have hElig : IsFlaggedFermionicDegLe4 (fun j => Fin.cons Pauli1.Y (P j)) :=
    fun j => ⟨P j, rfl, hDeg j⟩
  have hδ4_pos : 0 < δ / 4 := by positivity
  have hdiv4 : (M : ℝ) / (δ / 4) = 4 * (M : ℝ) / δ := by field_simp [hδ0.ne']
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨P_mg, hmg⟩ := table5_eligible_cited_deduction mgBase hM H hlam U_H hBE_H P hElig
      p_suf V_suf hV_suf hT β_mat hβ hβ_row hε hδ0 hδ1
    refine ⟨P_mg, fun ψ => ?_⟩
    intro Δ x
    have hx1 : 1 ≤ x := le_max_left _ _
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hα : 1 ≤ 24 * β * x := by nlinarith
    obtain ⟨hB1, hC_le⟩ := hMG.2 (24 * β * x) (δ / 4) hα hδ4_pos
    rw [hdiv4] at hC_le
    refine (hmg ψ).trans (probEvent_mono _ fun τ ⟨hB, hQ, hacc⟩ => ⟨?_, ?_, hacc⟩)
    · rwa [hB1] at hB
    · have hmul : 24 * β * (L / x) * mgBase.copiesOf (24 * β * x) (δ / 4) ≤
          (24 ^ 3 : ℝ) * C_mg * β ^ 3 * (n : ℝ) ^ 2 * L * x * paperLog (4 * (M : ℝ) / δ) := by
        calc 24 * β * (L / x) * mgBase.copiesOf (24 * β * x) (δ / 4)
            ≤ 24 * β * (L / x) * (C_mg * (n : ℝ) ^ 2 * (24 * β * x) ^ 2 * paperLog (4 * (M : ℝ) / δ)) :=
              mul_le_mul_of_nonneg_left hC_le (by positivity)
          _ = (24 ^ 3 : ℝ) * C_mg * β ^ 3 * (n : ℝ) ^ 2 * L * x * paperLog (4 * (M : ℝ) / δ) := by
              field_simp [hx0.ne']
      linarith
  · obtain ⟨P_fc, hfc⟩ := table5_eligible_cited_deduction fcBase hM H hlam U_H hBE_H P hElig
      p_suf V_suf hV_suf hT β_mat hβ hβ_row hε hδ0 hδ1
    refine ⟨P_fc, fun ψ => ?_⟩
    intro Δ x
    have hx1 : 1 ≤ x := le_max_left _ _
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hα : 1 ≤ 24 * β * x := by nlinarith
    obtain ⟨hB2, hC_le⟩ := hFC.2 (24 * β * x) (δ / 4) hα hδ4_pos
    rw [hdiv4] at hC_le
    refine (hfc ψ).trans (probEvent_mono _ fun τ ⟨hB, hQ, hacc⟩ => ⟨?_, ?_, hacc⟩)
    · rwa [hB2] at hB
    · have hmul : 24 * β * (L / x) * fcBase.copiesOf (24 * β * x) (δ / 4) ≤
          (24 ^ 7 : ℝ) * C_fc * β ^ 7 * L * x ^ 5 * paperLog (4 * (M : ℝ) / δ) := by
        calc 24 * β * (L / x) * fcBase.copiesOf (24 * β * x) (δ / 4)
            ≤ 24 * β * (L / x) * (C_fc * (24 * β * x) ^ 6 * paperLog (4 * (M : ℝ) / δ)) :=
              mul_le_mul_of_nonneg_left hC_le (by positivity)
          _ = (24 ^ 7 : ℝ) * C_fc * β ^ 7 * L * x ^ 5 * paperLog (4 * (M : ℝ) / δ) := by
              field_simp [hx0.ne']
      linarith
  · obtain ⟨P_bs, hbs⟩ := table5_eligible_cited_deduction bsBase hM H hlam U_H hBE_H P hElig
      p_suf V_suf hV_suf hT β_mat hβ hβ_row hε hδ0 hδ1
    refine ⟨P_bs, fun ψ => ?_⟩
    intro Δ x
    have hx1 : 1 ≤ x := le_max_left _ _
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hα : 1 ≤ 24 * β * x := by nlinarith
    obtain ⟨hB_le, hC_le⟩ := hBS.2.2 (24 * β * x) (δ / 4) hα hδ4_pos
    rw [hdiv4] at hB_le hC_le
    refine (hbs ψ).trans (probEvent_mono _ fun τ ⟨hB, hQ, hacc⟩ => ⟨?_, ?_, hacc⟩)
    · calc (P_bs.batchSize τ : ℝ)
          ≤ (bsBase.batchOf (24 * β * x) (δ / 4) : ℝ) := by exact_mod_cast hB
        _ ≤ C_b * (24 * β * x) ^ 2 * paperLog (4 * (M : ℝ) / δ) := hB_le
        _ = (24 ^ 2 : ℝ) * C_b * β ^ 2 * x ^ 2 * paperLog (4 * (M : ℝ) / δ) := by ring
    · have hmul : 24 * β * (L / x) * bsBase.copiesOf (24 * β * x) (δ / 4) ≤
          (24 ^ 5 : ℝ) * C_s * β ^ 5 * L * x ^ 3 * paperLog (4 * (M : ℝ) / δ) := by
        calc 24 * β * (L / x) * bsBase.copiesOf (24 * β * x) (δ / 4)
            ≤ 24 * β * (L / x) * (C_s * (24 * β * x) ^ 4 * paperLog (4 * (M : ℝ) / δ)) :=
              mul_le_mul_of_nonneg_left hC_le (by positivity)
          _ = (24 ^ 5 : ℝ) * C_s * β ^ 5 * L * x ^ 3 * paperLog (4 * (M : ℝ) / δ) := by
              field_simp [hx0.ne']
      linarith

/-- **Table 5 Crossover Points Inside the Allowed Interval `[1, L]` (`app_extensions.tex:492–493`):**
    Verifies both stated crossover points `x₁ = M^(1/6)` (Amplified Pauli `L x³` vs coherent `L √M`)
    and `x₂ = √M` (Amplified General Retained `L x` vs coherent `L √M`) explicitly lie inside `[1, L]`
    when `M^(1/6) ≤ L` and `√M ≤ L` respectively, with `x₁ ≤ x₂`. -/
theorem table5_crossover_in_allowed_interval {M L : ℝ} (hM : 1 ≤ M) (hL : 1 ≤ L) :
    let x₁ : ℝ := M ^ ((1 : ℝ) / 6)
    let x₂ : ℝ := Real.sqrt M
    (1 ≤ x₁ ∧ x₁ ≤ x₂) ∧
    (x₁ ≤ L → x₁ ∈ Set.Icc (1 : ℝ) L ∧ L * x₁ ^ 3 = L * Real.sqrt M ∧
      ∀ x ∈ Set.Icc (1 : ℝ) L, L * x ^ 3 ≤ L * Real.sqrt M ↔ x ≤ x₁) ∧
    (x₂ ≤ L → x₂ ∈ Set.Icc (1 : ℝ) L ∧ L * x₂ = L * Real.sqrt M ∧
      ∀ x ∈ Set.Icc (1 : ℝ) L, L * x ≤ L * Real.sqrt M ↔ x ≤ x₂) := by
  intro x₁ x₂
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hx1_ge1 : 1 ≤ x₁ := Real.one_le_rpow hM (by norm_num)
  have hx1_le_x2 : x₁ ≤ x₂ := by
    dsimp only [x₁, x₂]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  have hcross := table5_coherent_crossover_points hM0 hL0
  refine ⟨⟨hx1_ge1, hx1_le_x2⟩, fun h1 => ?_, fun h2 => ?_⟩
  · refine ⟨⟨hx1_ge1, h1⟩, hcross.1, fun x hx => hcross.2.1 x (le_trans zero_le_one hx.1)⟩
  · refine ⟨⟨le_trans hx1_ge1 hx1_le_x2, h2⟩, rfl, fun x hx => hcross.2.2 x (le_trans zero_le_one hx.1)⟩

/-! ### 1.2 Actual Restricted-Shift Quantum Shot Experiment & Simultaneous Hoeffding Event
    (`app_extensions.tex:383–395`, Table 4 Row 1) -/

/-- Exact anticommuting index set `A_Q = {a : Fin A | {Q, P_a} = 0}` for restricted shifts. -/
def restrictedShiftSet {n A : ℕ} (P : Fin A → PauliString n) (Q : PauliString n) : Finset (Fin A) :=
  Finset.univ.filter (fun a : Fin A => pauliSymplectic Q (P a) = 1)

/-- Exact anticommuting weight `μ_Q = ∑_{a ∈ A_Q} |c_a|` for restricted shifts. -/
def restrictedShiftWeight {n A : ℕ} (c : Fin A → ℝ) (P : Fin A → PauliString n)
    (Q : PauliString n) : ℝ :=
  ∑ a ∈ restrictedShiftSet P Q, |c a|

/-- Exact shifted unitary `R_±(Q) = (1 ∓ i Q) / √2` for restricted parameter shifts. -/
def restrictedShiftUnit {n : ℕ} (Q : PauliString n) (t : Bool) :
    Matrix (QubitVec n) (QubitVec n) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 + (if t then -Complex.I else Complex.I) • pauliMat Q)

lemma restrictedShiftUnit_mem_unitary {n : ℕ} (Q : PauliString n) (t : Bool) :
    restrictedShiftUnit Q t ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
  have h := restricted_shift_unbiased (n := n) (A := 0) Fin.elim0 Fin.elim0 Q (MState.uniform (d := QubitVec n))
  rcases h with ⟨hUp, hUm, _⟩
  cases t
  · simpa [restrictedShiftUnit] using hUm
  · have heq : restrictedShiftUnit Q true = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 - Complex.I • pauliMat Q) := by
      simp [restrictedShiftUnit, sub_eq_add_neg]
    rwa [heq]

/-- **Single-Shot Restricted Parameter-Shift Quantum Law (`app_extensions.tex:383–390`):**
    Independently draws fair sign `t ∈ {true, false}`, anticommuting Hamiltonian term `a ∈ A_Q`
    with probability `|c_a| / μ_Q`, prepares `R_t(Q) ρ R_t(Q)†`, and measures `pauliPOVM (P a)`
    yielding outcome `y : Qubit`. -/
def restrictedShiftShotDist {n A : ℕ} (c : Fin A → ℝ) (P : Fin A → PauliString n)
    (Q : PauliString n) (hμ : 0 < restrictedShiftWeight c P Q) (ρ : MState (QubitVec n)) :
    ProbDistribution (Bool × Fin A × Qubit) :=
  let termDist : ProbDistribution (Fin A) :=
    ProbDistribution.mk' (fun a => if a ∈ restrictedShiftSet P Q then |c a| / restrictedShiftWeight c P Q else 0)
      (fun a => by split_ifs <;> positivity)
      (by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hf : Finset.univ.filter (fun a : Fin A => a ∈ restrictedShiftSet P Q) = restrictedShiftSet P Q := by
          ext a; simp
        rw [hf, ← Finset.sum_div]
        exact div_self hμ.ne')
  ProbDistribution.mk'
    (fun out =>
      (1 / 2 : ℝ) * (termDist out.2.1 : ℝ) *
        ((WUP.PauliTomography.pauliPOVM (P out.2.1)).measure
          (unitaryConjState (restrictedShiftUnit Q out.1) (restrictedShiftUnit_mem_unitary Q out.1) ρ)
          out.2.2 : ℝ))
    (fun out => mul_nonneg (mul_nonneg (by norm_num) (prob_nonneg termDist out.2.1))
      (prob_nonneg _ out.2.2))
    (by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hmeas : ∀ (t : Bool) (a : Fin A),
          ∑ y : Qubit, (1 / 2 : ℝ) * (termDist a : ℝ) *
            ((WUP.PauliTomography.pauliPOVM (P a)).measure
              (unitaryConjState (restrictedShiftUnit Q t) (restrictedShiftUnit_mem_unitary Q t) ρ) y : ℝ) =
          (1 / 2 : ℝ) * (termDist a : ℝ) := fun t a => by
        rw [← Finset.mul_sum]
        have hm : ∑ y : Qubit, ((WUP.PauliTomography.pauliPOVM (P a)).measure
            (unitaryConjState (restrictedShiftUnit Q t) (restrictedShiftUnit_mem_unitary Q t) ρ) y : ℝ) = 1 := by
          exact_mod_cast ((WUP.PauliTomography.pauliPOVM (P a)).measure _).normalized
        rw [hm, mul_one]
      simp_rw [hmeas]
      have hterm : ∑ a : Fin A, (termDist a : ℝ) = 1 := by exact_mod_cast termDist.normalized
      have hsum_t : ∀ _t : Bool, ∑ a : Fin A, (1 / 2 : ℝ) * (termDist a : ℝ) = 1 / 2 := fun _ => by
        rw [← Finset.mul_sum, hterm, mul_one]
      rw [Fintype.sum_bool, hsum_t true]; norm_num)

/-- Single-shot bounded estimator `t · sgn(c_a) · μ_Q · y ∈ [-μ_Q, μ_Q]` for restricted shifts. -/
def restrictedShiftShotEst {n A : ℕ} (c : Fin A → ℝ) (P : Fin A → PauliString n)
    (Q : PauliString n) (out : Bool × Fin A × Qubit) : ℝ :=
  (if out.1 then (1 : ℝ) else -1) * coeffSign (c out.2.1) * restrictedShiftWeight c P Q *
    (if out.2.2 = 0 then (1 : ℝ) else -1)

lemma restrictedShiftShotEst_bounds {n A : ℕ} (c : Fin A → ℝ) (P : Fin A → PauliString n)
    (Q : PauliString n) (out : Bool × Fin A × Qubit) :
    -restrictedShiftWeight c P Q ≤ restrictedShiftShotEst c P Q out ∧
    restrictedShiftShotEst c P Q out ≤ restrictedShiftWeight c P Q := by
  rcases out with ⟨t, a, y⟩
  have hμ0 : 0 ≤ restrictedShiftWeight c P Q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcs : coeffSign (c a) = 1 ∨ coeffSign (c a) = -1 := by
    unfold coeffSign; split_ifs <;> simp
  unfold restrictedShiftShotEst
  rcases hcs with hc | hc <;> cases t <;> fin_cases y <;> simp [hc] <;> linarith

/-- **Exact Single-Shot Unbiasedness of the Restricted-Shift Quantum Experiment:**
    `E_{out ~ restrictedShiftShotDist}[restrictedShiftShotEst out] = gradDir H ρ (pauliHerm Q)`. -/
theorem restrictedShiftShotDist_expect_eq {n A : ℕ}
    (c : Fin A → ℝ) (P : Fin A → PauliString n) (Q : PauliString n)
    (hμ : 0 < restrictedShiftWeight c P Q) (ρ : MState (QubitVec n)) :
    let H : HermitianMat (QubitVec n) ℂ := ∑ a : Fin A, c a • pauliHerm (P a)
    probExpect (restrictedShiftShotDist c P Q hμ ρ) (restrictedShiftShotEst c P Q) =
      gradDir H ρ (pauliHerm Q) := by
  intro H
  obtain ⟨hUp, hUm, hgrad, _⟩ := restricted_shift_unbiased c P Q ρ
  have hUp_eq : unitaryConjState (restrictedShiftUnit Q true) (restrictedShiftUnit_mem_unitary Q true) ρ =
      unitaryConjState ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 - Complex.I • pauliMat Q)) hUp ρ := by
    have hu : restrictedShiftUnit Q true = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 - Complex.I • pauliMat Q) := by
      simp [restrictedShiftUnit, sub_eq_add_neg]
    have hgen : ∀ (U₁ U₂ : Matrix (QubitVec n) (QubitVec n) ℂ) (h₁ : U₁ ∈ Matrix.unitaryGroup _ ℂ)
        (h₂ : U₂ ∈ Matrix.unitaryGroup _ ℂ), U₁ = U₂ → unitaryConjState U₁ h₁ ρ = unitaryConjState U₂ h₂ ρ := by
      rintro U₁ _ h₁ h₂ rfl; rfl
    exact hgen _ _ _ _ hu
  have hUm_eq : unitaryConjState (restrictedShiftUnit Q false) (restrictedShiftUnit_mem_unitary Q false) ρ =
      unitaryConjState ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 + Complex.I • pauliMat Q)) hUm ρ := by
    have hu : restrictedShiftUnit Q false = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 + Complex.I • pauliMat Q) := by
      simp [restrictedShiftUnit]
    have hgen : ∀ (U₁ U₂ : Matrix (QubitVec n) (QubitVec n) ℂ) (h₁ : U₁ ∈ Matrix.unitaryGroup _ ℂ)
        (h₂ : U₂ ∈ Matrix.unitaryGroup _ ℂ), U₁ = U₂ → unitaryConjState U₁ h₁ ρ = unitaryConjState U₂ h₂ ρ := by
      rintro U₁ _ h₁ h₂ rfl; rfl
    exact hgen _ _ _ _ hu
  unfold probExpect restrictedShiftShotDist restrictedShiftShotEst
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hinner : ∀ (t : Bool) (a : Fin A),
      ∑ y : Qubit,
        ((1 / 2 : ℝ) * (if a ∈ restrictedShiftSet P Q then |c a| / restrictedShiftWeight c P Q else 0) *
          ((WUP.PauliTomography.pauliPOVM (P a)).measure
            (unitaryConjState (restrictedShiftUnit Q t) (restrictedShiftUnit_mem_unitary Q t) ρ) y : ℝ)) *
        ((if t then (1 : ℝ) else -1) * coeffSign (c a) * restrictedShiftWeight c P Q *
          (if y = 0 then (1 : ℝ) else -1)) =
      (1 / 2 : ℝ) * (if a ∈ restrictedShiftSet P Q then c a else 0) * (if t then (1 : ℝ) else -1) *
        (unitaryConjState (restrictedShiftUnit Q t) (restrictedShiftUnit_mem_unitary Q t) ρ).exp_val (pauliHerm (P a)) := by
    intro t a
    have hexp := WUP.PauliTomography.pauliPOVM_expect
      (unitaryConjState (restrictedShiftUnit Q t) (restrictedShiftUnit_mem_unitary Q t) ρ) (P a)
    unfold probExpect at hexp
    have hfac : ∀ y : Qubit,
        ((1 / 2 : ℝ) * (if a ∈ restrictedShiftSet P Q then |c a| / restrictedShiftWeight c P Q else 0) *
          ((WUP.PauliTomography.pauliPOVM (P a)).measure
            (unitaryConjState (restrictedShiftUnit Q t) (restrictedShiftUnit_mem_unitary Q t) ρ) y : ℝ)) *
        ((if t then (1 : ℝ) else -1) * coeffSign (c a) * restrictedShiftWeight c P Q *
          (if y = 0 then (1 : ℝ) else -1)) =
        ((1 / 2 : ℝ) * (if a ∈ restrictedShiftSet P Q then |c a| / restrictedShiftWeight c P Q else 0) *
          (if t then (1 : ℝ) else -1) * coeffSign (c a) * restrictedShiftWeight c P Q) *
        (((WUP.PauliTomography.pauliPOVM (P a)).measure
            (unitaryConjState (restrictedShiftUnit Q t) (restrictedShiftUnit_mem_unitary Q t) ρ) y : ℝ) *
          (if y = 0 then (1 : ℝ) else -1)) := fun _ => by ring
    simp_rw [hfac, ← Finset.mul_sum, hexp]
    by_cases ha : a ∈ restrictedShiftSet P Q
    · simp only [ha, ↓reduceIte]
      have hcs : |c a| * coeffSign (c a) = c a := by
        unfold coeffSign
        by_cases hc : 0 ≤ c a
        · rw [ite_eq_left hc, abs_of_nonneg hc, mul_one]
        · rw [ite_eq_right hc, abs_of_neg (lt_of_not_ge hc)]; ring
      have hcancel : (1 / 2 : ℝ) * (|c a| / restrictedShiftWeight c P Q) * (if t then (1 : ℝ) else -1) *
          coeffSign (c a) * restrictedShiftWeight c P Q =
          (1 / 2 : ℝ) * c a * (if t then (1 : ℝ) else -1) := by
        field_simp [hμ.ne']; linarith [hcs]
      rw [hcancel]
    · simp [ha]
  change ∑ t : Bool, ∑ a : Fin A, ∑ y : Qubit,
      ((1 / 2 : ℝ) * (if a ∈ restrictedShiftSet P Q then |c a| / restrictedShiftWeight c P Q else 0) *
        ((WUP.PauliTomography.pauliPOVM (P a)).measure
          (unitaryConjState (restrictedShiftUnit Q t) (restrictedShiftUnit_mem_unitary Q t) ρ) y : ℝ)) *
      ((if t then (1 : ℝ) else -1) * coeffSign (c a) * restrictedShiftWeight c P Q *
        (if y = 0 then (1 : ℝ) else -1)) = _
  simp_rw [hinner]
  rw [Fintype.sum_bool, ← Finset.sum_add_distrib, hgrad, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hmem : a ∈ restrictedShiftSet P Q ↔ pauliSymplectic Q (P a) = 1 := by
    simp [restrictedShiftSet]
  by_cases ha : pauliSymplectic Q (P a) = 1
  · simp only [ha, hmem.mpr ha, ↓reduceIte, Bool.false_eq_true, hUp_eq, hUm_eq]; ring
  · simp [ha, show a ∉ restrictedShiftSet P Q from fun h => ha (hmem.mp h)]

lemma probMap_probProdPi_eval_core {m : ℕ}
    {α : Fin m → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (p : ∀ i, ProbDistribution (α i)) (j : Fin m) :
    probMap (fun f : ∀ i, α i => f j) (probProdPi p) = p j := by
  ext a
  rw [probMap_apply]
  let e : (α j × (∀ i : {i : Fin m // i ≠ j}, α i.1)) ≃ (∀ i, α i) :=
    { toFun := fun q i => if hi : i = j then hi ▸ q.1 else q.2 ⟨i, hi⟩
      invFun := fun f => (f j, fun i => f i.1)
      left_inv := fun ⟨x, r⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by simp [hi])
      right_inv := fun f => funext fun i => by
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi] }
  have hsum : ∑ f ∈ Finset.univ.filter (fun f : ∀ i, α i => f j = a), (probProdPi p f : ℝ) =
      ∑ r : ∀ i : {i : Fin m // i ≠ j}, α i.1, (probProdPi p (e (a, r)) : ℝ) := by
    refine Finset.sum_bij (fun f _ => (e.symm f).2) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro f₁ hf₁ f₂ hf₂ h
      have h1 : f₁ j = a := (Finset.mem_filter.mp hf₁).2
      have h2 : f₂ j = a := (Finset.mem_filter.mp hf₂).2
      funext i
      by_cases hi : i = j
      · subst hi; rw [h1, h2]
      · exact congrFun h ⟨i, hi⟩
    · intro r _
      refine ⟨e (a, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩, by
        funext ⟨i, hi⟩; simp [e, hi]⟩
    · intro f hf
      have h1 : f j = a := (Finset.mem_filter.mp hf).2
      have heq : f = e (a, (e.symm f).2) := by
        funext i; by_cases hi : i = j
        · subst hi; simp [e, h1]
        · simp [e, hi]
      conv_lhs => rw [heq]
  have hprod : ∀ r : ∀ i : {i : Fin m // i ≠ j}, α i.1,
      (probProdPi p (e (a, r)) : ℝ) = (p j a : ℝ) * ∏ i : {i : Fin m // i ≠ j}, (p i.1 (r i) : ℝ) := fun r => by
    change ∏ i : Fin m, (p i (e (a, r) i) : ℝ) = _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp [e]
    · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => by simpa using congrArg Subtype.val h)
        (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩)
        (fun i hi => by simp [e, (Finset.mem_erase.mp hi).1])
  have hnorm_rest : ∑ r : ∀ i : {i : Fin m // i ≠ j}, α i.1,
      ∏ i : {i : Fin m // i ≠ j}, (p i.1 (r i) : ℝ) = 1 := by
    rw [← Fintype.prod_sum (fun (i : {i : Fin m // i ≠ j}) (x : α i.1) => (p i.1 x : ℝ))]
    exact Finset.prod_eq_one fun i _ => by exact_mod_cast (p i.1).normalized
  change ∑ f ∈ Finset.univ.filter (fun f : ∀ i, α i => f j = a), (probProdPi p f : ℝ) = (p j a : ℝ)
  rw [hsum]
  simp_rw [hprod, ← Finset.mul_sum, hnorm_rest, mul_one]

/-- **Table 4 Row 1 Simultaneous Restricted-Shift Quantum Experiment (`app_extensions.tex:383–395`):**
    Connects the actual threshold-skipped quantum parameter-shift shot experiment
    (`N_j = ⌈2 β² μ̂_j² ln(2 M / δ) / ε²⌉` i.i.d. draws from `restrictedShiftShotDist` on active
    coordinates `μ̂_j > ε / β`, `0` shots on skipped coordinates) directly to the simultaneous
    `≥ 1 - δ` error event across ALL `B_tied` tied derivatives in total shots
    `∑_j N_j ≤ (8 ln(2 M / δ) + 4) β² S₂ / ε²`. -/
theorem table4_restricted_shifts_simultaneous_experiment {n A M B_tied : ℕ} (hM : 1 ≤ M)
    (c : Fin A → ℝ) (P : Fin A → PauliString n) (Q : Fin M → PauliString n)
    (β_mat : Fin B_tied → Fin M → ℝ) (μ_hat : Fin M → ℝ) {ε β δ S₂ : ℝ}
    (hε : 0 < ε) (hβ : 0 < β) (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hlo : ∀ j : Fin M, restrictedShiftWeight c P (Q j) ≤ μ_hat j)
    (hhi : ∀ j : Fin M, μ_hat j ≤ restrictedShiftWeight c P (Q j) + ε / (2 * β))
    (hS₂ : ∑ j : Fin M, (restrictedShiftWeight c P (Q j)) ^ 2 ≤ S₂) :
    let H : HermitianMat (QubitVec n) ℂ := ∑ a : Fin A, c a • pauliHerm (P a)
    let N_j : Fin M → ℕ := fun j =>
      if ε / β < μ_hat j then
        Nat.ceil (2 * β ^ 2 * (μ_hat j) ^ 2 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2)
      else 0
    -- Total shots bound
    ((∑ j : Fin M, (N_j j : ℝ)) ≤ (8 * Real.log (2 * (M : ℝ) / δ) + 4) * β ^ 2 * S₂ / ε ^ 2) ∧
    -- Concrete quantum shot experiment & simultaneous `≥ 1 - δ` Hoeffding error event for every `ρ`
    ∃ (Record : Type) (_ : Fintype Record) (_ : DecidableEq Record)
      (expLaw : MState (QubitVec n) → ProbDistribution Record)
      (decode : Record → Fin B_tied → ℝ),
      ∀ (ρ : MState (QubitVec n)),
        1 - δ ≤ probEvent (expLaw ρ) (fun rec =>
          ∀ b : Fin B_tied,
            |decode rec b - ∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (Q j))| ≤ ε) := by
  classical
  intro H N_j
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have h2Md : 1 < 2 * (M : ℝ) / δ := by
    rw [one_lt_div hδ0]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hlog_pos : 0 < Real.log (2 * (M : ℝ) / δ) := Real.log_pos h2Md
  have hgrad_le : ∀ (ρ : MState (QubitVec n)) (j : Fin M),
      |gradDir H ρ (pauliHerm (Q j))| ≤ restrictedShiftWeight c P (Q j) := fun ρ j =>
    (restricted_shift_unbiased c P (Q j) ρ).2.2.2
  have hshot_bd := hoeffding_threshold_skipped_shots hM
    (fun j => restrictedShiftWeight c P (Q j))
    (fun j => gradDir H (MState.uniform (d := QubitVec n)) (pauliHerm (Q j)))
    μ_hat hε hβ hδ0 hδ1 (fun j => hgrad_le _ j) hlo hhi hS₂
  refine ⟨hshot_bd.2.2, ?_⟩
  let CoordRec : Fin M → Type := fun j => Fin (N_j j) → (Bool × Fin A × Qubit)
  let Record : Type := ∀ j : Fin M, CoordRec j
  have hact_pos : ∀ j : Fin M, ε / β < μ_hat j → 0 < restrictedShiftWeight c P (Q j) := fun j hact =>
    ((threshold_skip_mu_estimation hε hβ (hgrad_le (MState.uniform (d := QubitVec n)) j)
      (hlo j) (hhi j)).2 hact).2
  have hNj_pos : ∀ j : Fin M, ε / β < μ_hat j → 1 ≤ N_j j := fun j hact => by
    dsimp only [N_j]; rw [ite_eq_left hact]
    have hμ0 : 0 < μ_hat j := lt_trans (div_pos hε hβ) hact
    have harg : 0 < 2 * β ^ 2 * (μ_hat j) ^ 2 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2 := by positivity
    exact Nat.ceil_pos.mpr harg
  let coordDist : MState (QubitVec n) → (j : Fin M) → ProbDistribution (CoordRec j) := fun ρ j =>
    if hact : ε / β < μ_hat j then
      probProdPi fun _ : Fin (N_j j) => restrictedShiftShotDist c P (Q j) (hact_pos j hact) ρ
    else
      ProbDistribution.constant (fun i => (by
        have h0 : N_j j = 0 := by dsimp only [N_j]; rw [ite_eq_right hact]
        exact (h0 ▸ i).elim0))
  let expLaw : MState (QubitVec n) → ProbDistribution Record := fun ρ => probProdPi (coordDist ρ)
  let coordEst : (j : Fin M) → CoordRec j → ℝ := fun j shots =>
    if _hact : ε / β < μ_hat j then
      ((N_j j : ℝ)⁻¹) * ∑ q : Fin (N_j j), restrictedShiftShotEst c P (Q j) (shots q)
    else 0
  let decode : Record → Fin B_tied → ℝ := fun rec b =>
    ∑ j : Fin M, β_mat b j * coordEst j (rec j)
  refine ⟨Record, inferInstance, inferInstance, expLaw, decode, fun ρ => ?_⟩
  let badCoord : Fin M → Record → Prop := fun j rec =>
    ε / β < |coordEst j (rec j) - gradDir H ρ (pauliHerm (Q j))|
  have hper_j : ∀ j : Fin M, probEvent (expLaw ρ) (badCoord j) ≤ δ / (M : ℝ) := by
    intro j
    by_cases hact : ε / β < μ_hat j
    · have hμpos := hact_pos j hact
      have hN1 := hNj_pos j hact
      have hμ_ge : -restrictedShiftWeight c P (Q j) < restrictedShiftWeight c P (Q j) := by linarith
      have hmap := probMap_probProdPi_eval_core (coordDist ρ) j
      have hmarg : probEvent (expLaw ρ) (badCoord j) =
          probEvent (probProdPi fun _ : Fin (N_j j) => restrictedShiftShotDist c P (Q j) hμpos ρ)
            (fun shots => ε / β < |((N_j j : ℝ)⁻¹) *
              (∑ q : Fin (N_j j), restrictedShiftShotEst c P (Q j) (shots q)) -
              gradDir H ρ (pauliHerm (Q j))|) := by
        dsimp only [expLaw, badCoord]
        have hpull : probEvent (probProdPi (coordDist ρ))
              (fun rec : Record => ε / β < |coordEst j (rec j) - gradDir H ρ (pauliHerm (Q j))|) =
            probEvent (probMap (fun f : Record => f j) (probProdPi (coordDist ρ)))
              (fun shots : CoordRec j => ε / β < |coordEst j shots - gradDir H ρ (pauliHerm (Q j))|) := by
          convert (probEvent_map (fun f : Record => f j) (probProdPi (coordDist ρ))
            (fun shots : CoordRec j => ε / β < |coordEst j shots - gradDir H ρ (pauliHerm (Q j))|)).symm
        rw [hpull, hmap]
        dsimp only [coordDist, coordEst]
        simp only [hact, ↓reduceDIte]
        rfl
      rw [hmarg]
      have hexp := restrictedShiftShotDist_expect_eq c P (Q j) hμpos ρ
      have hmono : probEvent (probProdPi fun _ : Fin (N_j j) => restrictedShiftShotDist c P (Q j) hμpos ρ)
            (fun shots => ε / β < |((N_j j : ℝ)⁻¹) *
              (∑ q : Fin (N_j j), restrictedShiftShotEst c P (Q j) (shots q)) -
              gradDir H ρ (pauliHerm (Q j))|) ≤
          probEvent (probProdPi fun _ : Fin (N_j j) => restrictedShiftShotDist c P (Q j) hμpos ρ)
            (fun shots => ε / β ≤ |((N_j j : ℝ)⁻¹) *
              (∑ q : Fin (N_j j), restrictedShiftShotEst c P (Q j) (shots q)) -
              ((N_j j : ℝ)⁻¹) * ∑ _q : Fin (N_j j),
                probExpect (restrictedShiftShotDist c P (Q j) hμpos ρ) (restrictedShiftShotEst c P (Q j))|) := by
        refine probEvent_mono _ fun shots hsh => ?_
        have havg : ((N_j j : ℝ)⁻¹) * ∑ _q : Fin (N_j j),
              probExpect (restrictedShiftShotDist c P (Q j) hμpos ρ) (restrictedShiftShotEst c P (Q j)) =
            gradDir H ρ (pauliHerm (Q j)) := by
          rw [hexp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
        rw [havg]; exact hsh.le
      refine hmono.trans ?_
      have hhoeff := hoeffding_avg hN1
        (fun _ : Fin (N_j j) => restrictedShiftShotDist c P (Q j) hμpos ρ)
        (fun _ => restrictedShiftShotEst c P (Q j))
        hμ_ge (fun _ out => restrictedShiftShotEst_bounds c P (Q j) out) (div_pos hε hβ).le
      refine hhoeff.trans ?_
      have hdiff_eq : restrictedShiftWeight c P (Q j) - -restrictedShiftWeight c P (Q j) =
          2 * restrictedShiftWeight c P (Q j) := by ring
      rw [hdiff_eq]
      exact (hshot_bd.2.1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hact⟩)).2
    · have hskip : |0 - gradDir H ρ (pauliHerm (Q j))| ≤ ε / β :=
        (threshold_skip_mu_estimation hε hβ (hgrad_le ρ j) (hlo j) (hhi j)).1 (not_lt.mp hact)
      have hzero : probEvent (expLaw ρ) (badCoord j) = 0 := by
        unfold probEvent
        refine Finset.sum_eq_zero fun rec hrec => ?_
        exfalso
        have hbad := (Finset.mem_filter.mp hrec).2
        dsimp only [badCoord, coordEst] at hbad
        rw [dite_eq_right hact] at hbad
        linarith
      rw [hzero]; positivity
  have hunion : probEvent (expLaw ρ) (fun rec => ∃ j : Fin M, badCoord j rec) ≤ δ := by
    have hbi := probEvent_biUnion_le (expLaw ρ) (Finset.univ : Finset (Fin M)) badCoord
    have hrew : probEvent (expLaw ρ) (fun rec => ∃ j : Fin M, badCoord j rec) =
        probEvent (expLaw ρ) (fun rec => ∃ j ∈ (Finset.univ : Finset (Fin M)), badCoord j rec) :=
      le_antisymm
        (probEvent_mono _ fun rec ⟨j, hj⟩ => ⟨j, Finset.mem_univ j, hj⟩)
        (probEvent_mono _ fun rec ⟨j, _, hj⟩ => ⟨j, hj⟩)
    calc probEvent (expLaw ρ) (fun rec => ∃ j : Fin M, badCoord j rec)
        ≤ ∑ j : Fin M, probEvent (expLaw ρ) (badCoord j) := hrew ▸ hbi
      _ ≤ ∑ _j : Fin M, (δ / (M : ℝ)) := Finset.sum_le_sum fun j _ => hper_j j
      _ = δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hMne]
  have hcompl := probEvent_compl (expLaw ρ) (fun rec => ∃ j : Fin M, badCoord j rec)
  have hgood_imp : probEvent (expLaw ρ) (fun rec => ¬ ∃ j : Fin M, badCoord j rec) ≤
      probEvent (expLaw ρ) (fun rec =>
        ∀ b : Fin B_tied,
          |decode rec b - ∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (Q j))| ≤ ε) := by
    refine probEvent_mono _ fun rec hgood b => ?_
    have hall : ∀ j : Fin M, |coordEst j (rec j) - gradDir H ρ (pauliHerm (Q j))| ≤ ε / β :=
      fun j => not_lt.mp fun hlt => hgood ⟨j, hlt⟩
    dsimp only [decode]
    rw [← Finset.sum_sub_distrib]
    have hrew : ∀ j : Fin M,
        β_mat b j * coordEst j (rec j) - β_mat b j * gradDir H ρ (pauliHerm (Q j)) =
          β_mat b j * (coordEst j (rec j) - gradDir H ρ (pauliHerm (Q j))) := fun _ => by ring
    simp_rw [hrew]
    calc |∑ j : Fin M, β_mat b j * (coordEst j (rec j) - gradDir H ρ (pauliHerm (Q j)))|
        ≤ ∑ j : Fin M, |β_mat b j * (coordEst j (rec j) - gradDir H ρ (pauliHerm (Q j)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin M, |β_mat b j| * (ε / β) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hall j) (abs_nonneg _)
      _ = (∑ j : Fin M, |β_mat b j|) * (ε / β) := (Finset.sum_mul _ _ _).symm
      _ ≤ β * (ε / β) := mul_le_mul_of_nonneg_right (hβ_row b) (div_pos hε hβ).le
      _ = ε := by field_simp [hβ.ne']
  linarith

/-! ### 1.3 Continuous UCCSD Coherent Estimation Built Directly from Permitted Oracles
    `(U_ref, U_ref†, W_idx, W_idx†, U_H, U_H†)` (`app_extensions.tex:466–474`, Table 5 Row 2) -/

/-- **Explicit Multi-Oracle Step for Continuous UCCSD Coherent Estimation (`app_extensions.tex:466–474`):**
    Unlike an opaque purification oracle `U_pur`, every query to the reference state preparation
    `U_ref`/`U_ref†` is explicitly counted alongside known time-grid Hadamards and indexed-suffix
    evolution `W_idx`/`W_idx†`. -/
inductive ContCoherentStep (n k_suf w : ℕ) : Type
  | localUnitary (U : Matrix (QubitVec w × QubitVec (k_suf + n)) (QubitVec w × QubitVec (k_suf + n)) ℂ)
      (hU : U ∈ Matrix.unitaryGroup _ ℂ)
  | callURef       -- applies `I_w ⊗ (I_{k_suf} ⊗ U_ref)`
  | callURefAdj    -- applies `I_w ⊗ (I_{k_suf} ⊗ U_ref†)`

namespace ContCoherentStep

def isURefQuery {n k_suf w : ℕ} : ContCoherentStep n k_suf w → Bool
  | .localUnitary _ _ => false
  | .callURef => true
  | .callURefAdj => true

/-- Canonical equivalence splitting a `(k_suf + n)`-qubit register into prefix (`k_suf`) and data (`n`). -/
def splitPrefixEquiv (k_suf n : ℕ) : (QubitVec k_suf × QubitVec n) ≃ QubitVec (k_suf + n) where
  toFun := fun p => Fin.append p.1 p.2
  invFun := fun x => (fun i => x (Fin.castAdd n i), fun i => x (Fin.natAdd k_suf i))
  left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => by simp [Fin.append_left])
    (funext fun _ => by simp [Fin.append_right])
  right_inv := fun x => funext fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

/-- Lifts an `n`-qubit unitary `U_ref` onto the data register of `QubitVec (k_suf + n)`
    while acting as identity on the `k_suf`-qubit coherent time-grid register. -/
def liftURefMat {n k_suf : ℕ} (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ) :
    Matrix (QubitVec (k_suf + n)) (QubitVec (k_suf + n)) ℂ :=
  Matrix.reindex (splitPrefixEquiv k_suf n) (splitPrefixEquiv k_suf n)
    ((1 : Matrix (QubitVec k_suf) (QubitVec k_suf) ℂ) ⊗ₖ U_ref)

lemma liftURefMat_mem_unitary {n k_suf : ℕ}
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    liftURefMat (k_suf := k_suf) U_ref ∈ Matrix.unitaryGroup (QubitVec (k_suf + n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  unfold liftURefMat
  rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]
  have hu : U_ref * U_refᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU_ref
  rw [hu, Matrix.one_kronecker_one]
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.one_apply]
  simp [(splitPrefixEquiv k_suf n).symm.injective.eq_iff]

lemma liftURefMat_conjTranspose {n k_suf : ℕ} (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ) :
    (liftURefMat (k_suf := k_suf) U_ref)ᴴ = liftURefMat (k_suf := k_suf) U_refᴴ := by
  unfold liftURefMat
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- Coherent uniform time-grid Hadamard layer `H^{⊗ k_suf} ⊗ I_n` on `QubitVec (k_suf + n)`
    (pure known local gates — ZERO `U_ref` queries!). -/
def timeGridHadMat (k_suf n : ℕ) :
    Matrix (QubitVec (k_suf + n)) (QubitVec (k_suf + n)) ℂ :=
  let hadWord : List (CliffordTGate k_suf) := (List.finRange k_suf).map CliffordTGate.H
  Matrix.reindex (splitPrefixEquiv k_suf n) (splitPrefixEquiv k_suf n)
    (evalCliffordTWord hadWord ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))

lemma timeGridHadMat_mem_unitary (k_suf n : ℕ) :
    timeGridHadMat k_suf n ∈ Matrix.unitaryGroup (QubitVec (k_suf + n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  unfold timeGridHadMat
  rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]
  have hu : evalCliffordTWord ((List.finRange k_suf).map CliffordTGate.H) *
      (evalCliffordTWord ((List.finRange k_suf).map CliffordTGate.H))ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff).mp (evalCliffordTWord_mem_unitary ((List.finRange k_suf).map CliffordTGate.H))
  rw [hu, Matrix.one_kronecker_one]
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.one_apply]
  simp [(splitPrefixEquiv k_suf n).symm.injective.eq_iff]

/-- Matrix of a single `ContCoherentStep` on `QubitVec w × QubitVec (k_suf + n)`. -/
def toUnitary {n k_suf w : ℕ}
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ) :
    ContCoherentStep n k_suf w →
    Matrix (QubitVec w × QubitVec (k_suf + n)) (QubitVec w × QubitVec (k_suf + n)) ℂ
  | .localUnitary U _ => U
  | .callURef => (1 : Matrix (QubitVec w) (QubitVec w) ℂ) ⊗ₖ liftURefMat (k_suf := k_suf) U_ref
  | .callURefAdj => (1 : Matrix (QubitVec w) (QubitVec w) ℂ) ⊗ₖ liftURefMat (k_suf := k_suf) U_refᴴ

lemma toUnitary_mem {n k_suf w : ℕ}
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (s : ContCoherentStep n k_suf w) :
    s.toUnitary U_ref ∈ Matrix.unitaryGroup (QubitVec w × QubitVec (k_suf + n)) ℂ := by
  cases s with
  | localUnitary U hU => exact hU
  | callURef =>
      exact WUP.PauliTomography.kronecker_mem_unitary (Submonoid.one_mem _)
        (liftURefMat_mem_unitary U_ref hU_ref)
  | callURefAdj =>
      have hAdj : U_refᴴ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU_ref
      exact WUP.PauliTomography.kronecker_mem_unitary (Submonoid.one_mem _)
        (liftURefMat_mem_unitary U_refᴴ hAdj)

/-- Sequential composition of `ContCoherentStep`s (first element applied first, matching
    `UncontrolledQueryStep.evalUnitary`). -/
def evalUnitary {n k_suf w : ℕ}
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ) :
    List (ContCoherentStep n k_suf w) →
    Matrix (QubitVec w × QubitVec (k_suf + n)) (QubitVec w × QubitVec (k_suf + n)) ℂ
  | [] => 1
  | s :: rest => evalUnitary U_ref rest * s.toUnitary U_ref

lemma evalUnitary_append {n k_suf w : ℕ}
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ)
    (xs ys : List (ContCoherentStep n k_suf w)) :
    evalUnitary U_ref (xs ++ ys) = evalUnitary U_ref ys * evalUnitary U_ref xs := by
  induction xs with
  | nil => simp [evalUnitary]
  | cons s rest ih => simp [evalUnitary, ih, Matrix.mul_assoc]

lemma evalUnitary_mem {n k_suf w : ℕ}
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (steps : List (ContCoherentStep n k_suf w)) :
    evalUnitary U_ref steps ∈ Matrix.unitaryGroup (QubitVec w × QubitVec (k_suf + n)) ℂ := by
  induction steps with
  | nil => exact Submonoid.one_mem _
  | cons s rest ih => exact Submonoid.mul_mem _ ih (toUnitary_mem U_ref hU_ref s)

end ContCoherentStep

/-- Explicit continuous-UCCSD coherent query program built directly over `U_ref` / `U_ref†`
    (zero supplied opaque purification oracle `U_pur`!). -/
structure ContCoherentProgram (n k_suf : ℕ) (Out : Type) where
  workQubits : ℕ
  stepOps : List (ContCoherentStep n k_suf workQubits)
  decode : (QubitVec workQubits × QubitVec (k_suf + n)) → Out

namespace ContCoherentProgram

def uRefQueryCount {n k_suf : ℕ} {Out : Type} (prog : ContCoherentProgram n k_suf Out) : ℕ :=
  (prog.stepOps.filter ContCoherentStep.isURefQuery).length

def evalKet {n k_suf : ℕ} {Out : Type} (prog : ContCoherentProgram n k_suf Out)
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    Ket (QubitVec prog.workQubits × QubitVec (k_suf + n)) :=
  unitaryMulKet (ContCoherentStep.evalUnitary U_ref prog.stepOps)
    (ContCoherentStep.evalUnitary_mem U_ref hU_ref prog.stepOps)
    (ketTensor (stdBasisKet (QubitVec prog.workQubits) 0) (stdBasisKet (QubitVec (k_suf + n)) 0))

def runLaw {n k_suf : ℕ} {Out : Type} (prog : ContCoherentProgram n k_suf Out)
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ProbDistribution (QubitVec prog.workQubits × QubitVec (k_suf + n)) :=
  (stdBasisPOVM (QubitVec prog.workQubits × QubitVec (k_suf + n))).measure
    (MState.pure (prog.evalKet U_ref hU_ref))

end ContCoherentProgram

/-- Compiles any `UncontrolledStatePrepProgram (k_suf + n) Out` running on the purification
    `U_pur_cont = (H^{⊗ k_suf} ⊗ I_n) · (I_{k_suf} ⊗ U_ref)` into a `ContCoherentProgram n k_suf Out`
    using the **EXACT SAME** number of `U_ref`/`U_ref†` queries (`1` per `callU`/`callUAdj`)! -/
def compileUncontrolledToContCoherent {n k_suf : ℕ} {Out : Type}
    (prog : UncontrolledStatePrepProgram (k_suf + n) Out) :
    ContCoherentProgram n k_suf Out where
  workQubits := prog.workQubits
  stepOps :=
    let hadLocal : ContCoherentStep n k_suf prog.workQubits :=
      .localUnitary ((1 : Matrix (QubitVec prog.workQubits) (QubitVec prog.workQubits) ℂ) ⊗ₖ
          ContCoherentStep.timeGridHadMat k_suf n)
        (WUP.PauliTomography.kronecker_mem_unitary (Submonoid.one_mem _)
          (ContCoherentStep.timeGridHadMat_mem_unitary k_suf n))
    let hadAdjLocal : ContCoherentStep n k_suf prog.workQubits :=
      .localUnitary ((1 : Matrix (QubitVec prog.workQubits) (QubitVec prog.workQubits) ℂ) ⊗ₖ
          (ContCoherentStep.timeGridHadMat k_suf n)ᴴ)
        (WUP.PauliTomography.kronecker_mem_unitary (Submonoid.one_mem _)
          (by
            rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
            simpa [Matrix.star_eq_conjTranspose] using
              (Matrix.mem_unitaryGroup_iff').mp (ContCoherentStep.timeGridHadMat_mem_unitary k_suf n)))
    (prog.stepOps.map fun s => match s with
      | .localUnitary U hU => [.localUnitary U hU]
      | .callU => [.callURef, hadLocal]
      | .callUAdj => [hadAdjLocal, .callURefAdj]).flatten
  decode := prog.decode

lemma compileUncontrolledToContCoherent_queryCount {n k_suf : ℕ} {Out : Type}
    (prog : UncontrolledStatePrepProgram (k_suf + n) Out) :
    (compileUncontrolledToContCoherent prog).uRefQueryCount = prog.queryCount := by
  unfold compileUncontrolledToContCoherent ContCoherentProgram.uRefQueryCount
    UncontrolledStatePrepProgram.queryCount
  dsimp only
  let f : UncontrolledQueryStep (k_suf + n) prog.workQubits → List (ContCoherentStep n k_suf prog.workQubits) :=
    fun s => match s with
      | .localUnitary U hU => [.localUnitary U hU]
      | .callU => [.callURef, .localUnitary ((1 : Matrix _ _ ℂ) ⊗ₖ ContCoherentStep.timeGridHadMat k_suf n)
          (WUP.PauliTomography.kronecker_mem_unitary (Submonoid.one_mem _)
            (ContCoherentStep.timeGridHadMat_mem_unitary k_suf n))]
      | .callUAdj => [.localUnitary ((1 : Matrix _ _ ℂ) ⊗ₖ (ContCoherentStep.timeGridHadMat k_suf n)ᴴ)
          (WUP.PauliTomography.kronecker_mem_unitary (Submonoid.one_mem _)
            (by
              rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
              simpa [Matrix.star_eq_conjTranspose] using
                (Matrix.mem_unitaryGroup_iff').mp (ContCoherentStep.timeGridHadMat_mem_unitary k_suf n))),
          .callURefAdj]
  change ((prog.stepOps.map f).flatten.filter ContCoherentStep.isURefQuery).length =
    (prog.stepOps.filter UncontrolledQueryStep.isQuery).length
  induction prog.stepOps with
  | nil => rfl
  | cons s rest ih =>
      rw [List.map_cons, List.flatten_cons, List.filter_append, List.length_append, ih]
      cases s <;>
        (simp only [f, ContCoherentStep.isURefQuery, UncontrolledQueryStep.isQuery, List.filter_cons,
          List.filter_nil, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]; omega)

lemma compileUncontrolledToContCoherent_runLaw {n k_suf : ℕ} {Out : Type}
    (prog : UncontrolledStatePrepProgram (k_suf + n) Out)
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    let U_pur := ContCoherentStep.timeGridHadMat k_suf n * ContCoherentStep.liftURefMat (k_suf := k_suf) U_ref
    let hU_pur : U_pur ∈ Matrix.unitaryGroup (QubitVec (k_suf + n)) ℂ :=
      Submonoid.mul_mem _ (ContCoherentStep.timeGridHadMat_mem_unitary k_suf n)
        (ContCoherentStep.liftURefMat_mem_unitary U_ref hU_ref)
    (compileUncontrolledToContCoherent prog).runLaw U_ref hU_ref = prog.runLaw U_pur hU_pur := by
  intro U_pur hU_pur
  have heval : ContCoherentStep.evalUnitary U_ref (compileUncontrolledToContCoherent prog).stepOps =
      UncontrolledQueryStep.evalUnitary prog.stepOps U_pur := by
    unfold compileUncontrolledToContCoherent
    dsimp only
    induction prog.stepOps with
    | nil => rfl
    | cons s rest ih =>
        simp only [List.map_cons, List.flatten_cons, ContCoherentStep.evalUnitary_append, ih,
          UncontrolledQueryStep.evalUnitary]
        congr 1
        cases s with
        | localUnitary U hU =>
            simp [ContCoherentStep.evalUnitary, ContCoherentStep.toUnitary, UncontrolledQueryStep.toUnitary]
        | callU =>
            simp only [ContCoherentStep.evalUnitary, ContCoherentStep.toUnitary, Matrix.one_mul,
              UncontrolledQueryStep.toUnitary, U_pur]
            rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
        | callUAdj =>
            simp only [ContCoherentStep.evalUnitary, ContCoherentStep.toUnitary, Matrix.one_mul,
              UncontrolledQueryStep.toUnitary, U_pur, Matrix.conjTranspose_mul,
              ContCoherentStep.liftURefMat_conjTranspose]
            rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  unfold ContCoherentProgram.runLaw UncontrolledStatePrepProgram.runLaw
    ContCoherentProgram.evalKet UncontrolledStatePrepProgram.evalKet
  congr 2
  apply Ket.ext; intro x
  change (ContCoherentStep.evalUnitary U_ref (compileUncontrolledToContCoherent prog).stepOps *ᵥ _) x = _
  rw [heval]; rfl

private lemma hadWord_apply_zero (k_suf : ℕ) (q : QubitVec k_suf) :
    (evalCliffordTWord ((List.finRange k_suf).map CliffordTGate.H) *ᵥ (stdBasisKet (QubitVec k_suf) 0).vec) q =
      ((Real.sqrt ((2 ^ k_suf : ℕ) : ℝ))⁻¹ : ℝ) := by
  have hgen : ∀ (L : List (Fin k_suf)), L.Nodup →
      ∀ (x : QubitVec k_suf),
        (evalCliffordTWord (L.map CliffordTGate.H) *ᵥ (stdBasisKet (QubitVec k_suf) 0).vec) x =
          if (∀ i : Fin k_suf, i ∉ L → x i = 0) then
            (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ L.length)
          else 0 := by
    intro L hnd
    induction L with
    | nil =>
        intro x
        simp only [List.map_nil, evalCliffordTWord, Matrix.one_mulVec, stdBasisKet,
          List.not_mem_nil, not_false_eq_true, forall_const, List.length_nil, pow_zero]
        by_cases hx : x = 0
        · subst hx; simp
        · have hnex : ¬ ∀ i : Fin k_suf, x i = 0 := fun h => hx (funext h)
          simp [hx, hnex]
    | cons a rest ih =>
        rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_rest⟩
        intro x
        simp only [List.map_cons, evalCliffordTWord, ← Matrix.mulVec_mulVec]
        have hstep : (evalCliffordTGate (CliffordTGate.H a) *ᵥ
            (evalCliffordTWord (rest.map CliffordTGate.H) *ᵥ (stdBasisKet (QubitVec k_suf) 0).vec)) x =
            ∑ y : QubitVec k_suf, evalCliffordTGate (CliffordTGate.H a) x y *
              (evalCliffordTWord (rest.map CliffordTGate.H) *ᵥ (stdBasisKet (QubitVec k_suf) 0).vec) y := rfl
        rw [hstep]
        simp_rw [ih hnd_rest]
        let x0 : QubitVec k_suf := Function.update x a 0
        let x1 : QubitVec k_suf := Function.update x a 1
        have hsupp : ∀ y : QubitVec k_suf, y ≠ x0 → y ≠ x1 →
            evalCliffordTGate (CliffordTGate.H a) x y = 0 := by
          intro y hy0 hy1
          change liftSingleQubitGate a hadamard1Mat x y = 0
          unfold liftSingleQubitGate
          rw [ite_eq_right]
          intro hoth
          have hya : y a = 0 ∨ y a = 1 := by
            generalize hq : y a = q; fin_cases q <;> simp
          rcases hya with h0 | h1
          · apply hy0; funext i
            by_cases hi : i = a
            · subst hi; simp [x0, h0]
            · simp [x0, hi, (hoth i hi).symm]
          · apply hy1; funext i
            by_cases hi : i = a
            · subst hi; simp [x1, h1]
            · simp [x1, hi, (hoth i hi).symm]
        have hsum2 : ∑ y : QubitVec k_suf, evalCliffordTGate (CliffordTGate.H a) x y *
              (if ∀ i, i ∉ rest → y i = 0 then (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ rest.length) else 0) =
            evalCliffordTGate (CliffordTGate.H a) x x0 *
              (if ∀ i, i ∉ rest → x0 i = 0 then (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ rest.length) else 0) +
            evalCliffordTGate (CliffordTGate.H a) x x1 *
              (if ∀ i, i ∉ rest → x1 i = 0 then (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ rest.length) else 0) := by
          have hne01 : x0 ≠ x1 := fun h => by
            have := congrFun h a; simp [x0, x1] at this
          rw [← Finset.sum_subset (Finset.subset_univ ({x0, x1} : Finset (QubitVec k_suf)))]
          · rw [Finset.sum_pair hne01]
          · intro y _ hy
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
            rw [hsupp y hy.1 hy.2, zero_mul]
        rw [hsum2]
        have hx1_fail : ¬ ∀ i, i ∉ rest → x1 i = 0 := fun h => by
          have := h a ha_not; simp [x1] at this
        rw [ite_eq_right hx1_fail, mul_zero, add_zero]
        have hcond : (∀ i, i ∉ rest → x0 i = 0) ↔ (∀ i, i ∉ a :: rest → x i = 0) := by
          constructor
          · intro h i hi
            have hne : i ≠ a := fun he => hi (by simp [he])
            have hnr : i ∉ rest := fun hr => hi (by simp [hr])
            simpa [x0, hne] using h i hnr
          · intro h i hi
            by_cases hia : i = a
            · subst hia; simp [x0]
            · rw [show x0 i = x i by simp [x0, hia]]
              exact h i (by simp [hia, hi])
        by_cases hall : ∀ i, i ∉ a :: rest → x i = 0
        · rw [ite_eq_left hall, ite_eq_left (hcond.mpr hall)]
          have hH : evalCliffordTGate (CliffordTGate.H a) x x0 = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
            change liftSingleQubitGate a hadamard1Mat x x0 = _
            unfold liftSingleQubitGate
            rw [ite_eq_left (fun j hj => by simp [x0, hj])]
            simp only [x0, Function.update_self]
            generalize hxa : x a = q; fin_cases q <;> simp [hadamard1Mat]
          rw [hH, List.length_cons, pow_succ']
        · rw [ite_eq_right hall, ite_eq_right (fun h => hall (hcond.mp h)), mul_zero]
  have h1 := hgen (List.finRange k_suf) (List.nodup_finRange k_suf) q
  have hall : ∀ i : Fin k_suf, i ∉ List.finRange k_suf → q i = 0 := fun i hi => (hi (List.mem_finRange i)).elim
  rw [ite_eq_left hall, List.length_finRange] at h1
  rw [h1]
  have hpow_aux : ∀ k : ℕ, (Real.sqrt 2) ^ k = Real.sqrt ((2 ^ k : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity), ih]
  have hpow : ((Real.sqrt 2 : ℝ)⁻¹ : ℝ) ^ k_suf = (Real.sqrt ((2 ^ k_suf : ℕ) : ℝ))⁻¹ := by
    rw [inv_pow, hpow_aux k_suf]
  exact_mod_cast hpow

/-- **Table 5 Row 2 — Continuous UCCSD Coherent Estimation Built Directly from Permitted Oracles
    `U_ref`, `U_ref†`, and Coherently Indexed Suffix `W_idx`, `W_idx†` (`app_extensions.tex:466–495`):**
    1. Constructs the `r = 0` coherent time-grid purification `U_pur = (H^{⊗ k_suf} ⊗ I_n)(I ⊗ U_ref)`
       explicitly as a `ContCoherentProgram n k_suf (Fin B_tied → ℝ)` (ZERO supplied `U_pur`!),
       requiring ONLY `U_ref` and `U_ref†` queries alongside the known coherently indexed suffix
       `W_idx = ∑_s |s⟩⟨s| ⊗ contGridSuffix H₀ T k_suf s` and `W_idx†`.
    2. Chooses time-grid resolution `k_suf = ⌈log₂(4 β T² λ_H κ / ε)⌉` so Riemann grid bias is
       `≤ ε / 2` (`continuous_suffix_grid_bias_le`), and runs uncontrolled coherent gradient
       estimation at accuracy `ε / 2`.
    3. Achieves `uRefQueryCount ≤ Õ(√M · β · L)` (`= Õ(n² L)` for `M = Θ(n⁴)`) AND simultaneous
       error `≤ ε` against the **ACTUAL continuous `HasDerivAt` derivative `contTiedTarget`**
       with probability `≥ 2 / 3`, working even at `Δ_H = 0`! -/
theorem table5_continuous_uccsd_coherent_from_indexed_suffix
    {n M B_tied : ℕ} (hM : 1 ≤ M)
    (H H₀ : HermitianMat (QubitVec n) ℂ) {lamH kappa T : ℝ}
    (hlam : 0 < lamH) (hH : ‖H.mat‖ ≤ lamH)
    (hkappa : 0 < kappa) (hH₀ : ‖H₀.mat‖ ≤ kappa) (hT : 0 < T)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε : ℝ} (hε : 0 < ε) :
    let k_suf : ℕ := max 1 (Nat.clog 2 (max 1 (Nat.ceil (4 * β * T ^ 2 * lamH * kappa / ε))))
    let L : ℝ := lamH * T / ε
    let coh := operationalCoherentGradInstance
    ∃ (W_idx : Matrix (QubitVec (k_suf + n)) (QubitVec (k_suf + n)) ℂ)
      (G_norm : Fin M → HermitianMat (QubitVec (k_suf + n)) ℂ)
      (prog : ContCoherentProgram n k_suf (Fin B_tied → ℝ)),
      -- Indexed suffix `W_idx` is unitary and `‖G_norm j‖ ≤ 1`
      (W_idx ∈ Matrix.unitaryGroup (QubitVec (k_suf + n)) ℂ) ∧
      (∀ j, ‖(G_norm j).mat‖ ≤ 1) ∧
      -- Exact `U_ref` / `U_ref†` query bound `Õ(√M · β · L)`
      ((prog.uRefQueryCount : ℝ) ≤ coh.constC * (2 * Real.sqrt (M : ℝ) * (β * L)) *
        (paperLog (max 2 ((M : ℝ) * (1 + 2 * Real.sqrt (M : ℝ) * (β * L))))) ^ coh.logExp) ∧
      -- Simultaneous `≤ ε` accuracy against the ACTUAL continuous `HasDerivAt` derivative for EVERY `U_ref`
      ∀ (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        let U_evol := unitaryEvol H₀ T * U_ref
        let hU_evol : U_evol ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
          Submonoid.mul_mem _ (unitaryEvol_unitary H₀ T) hU_ref
        let ψ_evol := unitaryMulKet U_evol hU_evol (zeroQubitKet n)
        -- (a) Exact `HasDerivAt` link for every tied coordinate `b`
        (∀ b : Fin B_tied,
          let Q_tied : HermitianMat (QubitVec n) ℂ := ∑ j : Fin M, β_mat b j • Q j
          let K : ℝ → HermitianMat (QubitVec n) ℂ := fun θ => H₀ + (θ / 2 : ℝ) • Q_tied
          let U : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun θ => unitaryEvol (K θ) T * U_ref
          let hU : ∀ θ, U θ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun θ =>
            Submonoid.mul_mem _ (unitaryEvol_unitary (K θ) T) hU_ref
          HasDerivAt
            (fun θ : ℝ => (unitaryConjState (U θ) (hU θ) (MState.pure (zeroQubitKet n))).exp_val H)
            (contTiedTarget H H₀ Q β_mat T (MState.pure ψ_evol) b) 0) ∧
        -- (b) `≥ 2/3` simultaneous accuracy on the ACTUAL continuous derivative `contTiedTarget`
        --     when `U_prep_state = U_evol` prepares `|ψ_evol⟩`
        ((2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_evol hU_evol) (fun z =>
          ∀ b : Fin B_tied,
            |prog.decode z b - contTiedTarget H H₀ Q β_mat T (MState.pure ψ_evol) b| ≤ ε)) := by
  intro k_suf L coh
  let G_pts : ℕ := 2 ^ k_suf
  have hG_pos : 0 < G_pts := Nat.two_pow_pos k_suf
  let eqv : (QubitVec k_suf × QubitVec n) ≃ QubitVec (k_suf + n) :=
    ContCoherentStep.splitPrefixEquiv k_suf n
  let qEquiv : QubitVec k_suf ≃ Fin G_pts := WUP.ADAPTGradients.finTwoPowEquiv k_suf
  let V_suf : Fin G_pts → Matrix (QubitVec n) (QubitVec n) ℂ := contGridSuffix H₀ T k_suf
  have hV_suf : ∀ s : Fin G_pts, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
    contGridSuffix_unitary H₀ T k_suf
  let W_idx : Matrix (QubitVec (k_suf + n)) (QubitVec (k_suf + n)) ℂ :=
    Matrix.reindex eqv eqv (WeakMeasurement.blockDiag (fun q => V_suf (qEquiv q)))
  have hW_u : W_idx ∈ Matrix.unitaryGroup (QubitVec (k_suf + n)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    unfold W_idx
    rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    have hbd : WeakMeasurement.blockDiag (fun q => V_suf (qEquiv q)) *
        (WeakMeasurement.blockDiag (fun q => V_suf (qEquiv q)))ᴴ = 1 := by
      ext ⟨q₁, a⟩ ⟨q₂, b⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q₁]
      · simp only [WeakMeasurement.blockDiag, Matrix.of_apply, Matrix.conjTranspose_apply, ↓reduceIte]
        by_cases hq : q₁ = q₂
        · subst hq
          have hu := congrFun₂ ((Matrix.mem_unitaryGroup_iff).mp (hV_suf (qEquiv q₁))) a b
          rw [Matrix.star_eq_conjTranspose] at hu
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
        · simp [hq, Ne.symm hq]
      · intro q _ hqq; refine Finset.sum_eq_zero fun w _ => by simp [WeakMeasurement.blockDiag, Ne.symm hqq]
      · intro h; exact (h (Finset.mem_univ q₁)).elim
    rw [hbd]; ext x y; simp [Matrix.one_apply]
  let H_ext : HermitianMat (QubitVec (k_suf + n)) ℂ :=
    ⟨Matrix.reindex eqv eqv ((1 : Matrix (QubitVec k_suf) (QubitVec k_suf) ℂ) ⊗ₖ H.mat), by
      change (Matrix.reindex eqv eqv _)ᴴ = _
      rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, H.H]⟩
  let Q_ext : Fin M → HermitianMat (QubitVec (k_suf + n)) ℂ := fun j =>
    ⟨Matrix.reindex eqv eqv ((1 : Matrix (QubitVec k_suf) (QubitVec k_suf) ℂ) ⊗ₖ (Q j).mat), by
      change (Matrix.reindex eqv eqv _)ᴴ = _
      rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, (Q j).H]⟩
  let G_norm : Fin M → HermitianMat (QubitVec (k_suf + n)) ℂ := fun j =>
    lamH⁻¹ • hermCommutator (unitaryConjHerm W_idx (Q_ext j)) H_ext
  have hG_block : ∀ j : Fin M,
      (G_norm j).mat = Matrix.reindex eqv eqv (WeakMeasurement.blockDiag (fun q : QubitVec k_suf =>
        (lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf (qEquiv q)) (Q j)) H).mat)) := by
    intro j
    have h1 : ∀ (A : Matrix (QubitVec n) (QubitVec n) ℂ),
        (1 : Matrix (QubitVec k_suf) (QubitVec k_suf) ℂ) ⊗ₖ A = WeakMeasurement.blockDiag (fun _ => A) := by
      intro A; ext ⟨q₁, a⟩ ⟨q₂, b⟩
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, WeakMeasurement.blockDiag]
    have hbd_mul : ∀ (f g : QubitVec k_suf → Matrix (QubitVec n) (QubitVec n) ℂ),
        WeakMeasurement.blockDiag f * WeakMeasurement.blockDiag g =
          WeakMeasurement.blockDiag (fun q => f q * g q) := by
      intro f g; ext ⟨q₁, a⟩ ⟨q₂, b⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q₁]
      · simp only [WeakMeasurement.blockDiag, Matrix.of_apply, ↓reduceIte]
        by_cases hq : q₁ = q₂
        · subst hq; simp [Matrix.mul_apply]
        · simp [hq]
      · intro q _ hqq; refine Finset.sum_eq_zero fun _ _ => by simp [WeakMeasurement.blockDiag, Ne.symm hqq]
      · intro h; exact (h (Finset.mem_univ q₁)).elim
    have hQmat : (unitaryConjHerm W_idx (Q_ext j)).mat =
        Matrix.reindex eqv eqv (WeakMeasurement.blockDiag fun q =>
          (unitaryConjHerm (V_suf (qEquiv q)) (Q j)).mat) := by
      change W_idx * (Matrix.reindex eqv eqv ((1 : Matrix (QubitVec k_suf) (QubitVec k_suf) ℂ) ⊗ₖ (Q j).mat)) * W_idxᴴ = _
      dsimp only [W_idx]
      rw [h1 (Q j).mat, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        WeakMeasurement.blockDiag_conjTranspose, hbd_mul, hbd_mul]
      rfl
    change (lamH⁻¹ • hermCommutator (unitaryConjHerm W_idx (Q_ext j)) H_ext).mat = _
    rw [HermitianMat.mat_smul, hermCommutator_mat, hQmat]
    change (lamH⁻¹ : ℝ) • ((Complex.I / 2 : ℂ) •
      (Matrix.reindex eqv eqv (WeakMeasurement.blockDiag fun q => (unitaryConjHerm (V_suf (qEquiv q)) (Q j)).mat) *
        Matrix.reindex eqv eqv ((1 : Matrix (QubitVec k_suf) (QubitVec k_suf) ℂ) ⊗ₖ H.mat) -
      Matrix.reindex eqv eqv ((1 : Matrix (QubitVec k_suf) (QubitVec k_suf) ℂ) ⊗ₖ H.mat) *
        Matrix.reindex eqv eqv (WeakMeasurement.blockDiag fun q => (unitaryConjHerm (V_suf (qEquiv q)) (Q j)).mat))) = _
    rw [h1 H.mat, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hbd_mul, hbd_mul]
    ext x y
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.submatrix_apply,
      WeakMeasurement.blockDiag, Matrix.of_apply, Complex.real_smul, smul_eq_mul]
    by_cases hq : (eqv.symm x).1 = (eqv.symm y).1
    · simp only [hq, ↓reduceIte, HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul,
        hermCommutator_mat, Matrix.sub_apply, smul_eq_mul]
    · simp [hq]
  have hG_norm : ∀ j : Fin M, ‖(G_norm j).mat‖ ≤ 1 := by
    intro j
    rw [hG_block j]
    have hblock : ∀ q : QubitVec k_suf,
        ‖(lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf (qEquiv q)) (Q j)) H).mat‖ ≤ 1 := fun q => by
      rw [HermitianMat.mat_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]
      have hcomm : ‖(hermCommutator (unitaryConjHerm (V_suf (qEquiv q)) (Q j)) H).mat‖ ≤ lamH := by
        rw [hermCommutator_mat, norm_smul, norm_div, Complex.norm_I, norm_ofNat, one_div]
        have hq1 : ‖(unitaryConjHerm (V_suf (qEquiv q)) (Q j)).mat‖ ≤ 1 :=
          (unitaryConjHerm_norm_le _ (hV_suf _) (Q j)).trans (hQ j)
        have h1 : ‖(unitaryConjHerm (V_suf (qEquiv q)) (Q j)).mat * H.mat‖ ≤ lamH := by
          calc ‖(unitaryConjHerm (V_suf (qEquiv q)) (Q j)).mat * H.mat‖
              ≤ ‖(unitaryConjHerm (V_suf (qEquiv q)) (Q j)).mat‖ * ‖H.mat‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ 1 * lamH := mul_le_mul hq1 hH (norm_nonneg _) zero_le_one
            _ = lamH := one_mul _
        have h2 : ‖H.mat * (unitaryConjHerm (V_suf (qEquiv q)) (Q j)).mat‖ ≤ lamH := by
          calc ‖H.mat * (unitaryConjHerm (V_suf (qEquiv q)) (Q j)).mat‖
              ≤ ‖H.mat‖ * ‖(unitaryConjHerm (V_suf (qEquiv q)) (Q j)).mat‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ lamH * 1 := mul_le_mul hH hq1 (norm_nonneg _) hlam.le
            _ = lamH := mul_one _
        have hsub : ‖(unitaryConjHerm (V_suf (qEquiv q)) (Q j)).mat * H.mat -
            H.mat * (unitaryConjHerm (V_suf (qEquiv q)) (Q j)).mat‖ ≤ 2 * lamH := by
          linarith [norm_sub_le ((unitaryConjHerm (V_suf (qEquiv q)) (Q j)).mat * H.mat)
            (H.mat * (unitaryConjHerm (V_suf (qEquiv q)) (Q j)).mat)]
        linarith
      calc lamH⁻¹ * ‖(hermCommutator (unitaryConjHerm (V_suf (qEquiv q)) (Q j)) H).mat‖
          ≤ lamH⁻¹ * lamH := mul_le_mul_of_nonneg_left hcomm (inv_pos.mpr hlam).le
        _ = 1 := inv_mul_cancel₀ hlam.ne'
    -- Bound operator norm of reindexed blockDiag by 1 via Euclidean vector norm
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    rw [one_mul]
    let fBig := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
      (Matrix.reindex eqv eqv (WeakMeasurement.blockDiag fun q =>
        (lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf (qEquiv q)) (Q j)) H).mat))
    have hsq : ‖fBig u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      change ∑ x : QubitVec (k_suf + n), ‖((Matrix.reindex eqv eqv (WeakMeasurement.blockDiag fun q =>
            (lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf (qEquiv q)) (Q j)) H).mat)) *ᵥ u.ofLp) x‖ ^ 2 ≤
          ∑ x : QubitVec (k_suf + n), ‖u.ofLp x‖ ^ 2
      rw [← Equiv.sum_comp eqv, ← Equiv.sum_comp eqv, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun q _ => ?_
      let slice : EuclideanSpace ℂ (QubitVec n) := WithLp.toLp 2 (fun a => u.ofLp (eqv (q, a)))
      have hact : ∀ a : QubitVec n,
          ((Matrix.reindex eqv eqv (WeakMeasurement.blockDiag fun q' =>
            (lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf (qEquiv q')) (Q j)) H).mat)) *ᵥ u.ofLp) (eqv (q, a)) =
          ((lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf (qEquiv q)) (Q j)) H).mat *ᵥ slice.ofLp) a := by
        intro a
        rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp eqv, Fintype.sum_prod_type, Finset.sum_eq_single q]
        · simp [Matrix.reindex_apply, WeakMeasurement.blockDiag, slice, Matrix.mulVec, dotProduct]
        · intro q' _ hq'; refine Finset.sum_eq_zero fun _ _ => by
            simp [Matrix.reindex_apply, WeakMeasurement.blockDiag, Ne.symm hq']
        · intro h; exact (h (Finset.mem_univ q)).elim
      simp_rw [hact]
      let fSlice := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
        (lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf (qEquiv q)) (Q j)) H).mat
      have hnorm : ‖fSlice slice‖ ≤ ‖fSlice‖ * ‖slice‖ := ContinuousLinearMap.le_opNorm fSlice slice
      have h1 : ‖fSlice slice‖ ≤ ‖slice‖ := by
        have hle : ‖fSlice‖ ≤ 1 := by
          have hb := hblock q; rw [Matrix.l2_opNorm_def] at hb; exact hb
        calc ‖fSlice slice‖ ≤ ‖fSlice‖ * ‖slice‖ := hnorm
          _ ≤ 1 * ‖slice‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ = ‖slice‖ := one_mul _
      have hsq' : ‖fSlice slice‖ ^ 2 ≤ ‖slice‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      simpa [EuclideanSpace.norm_sq_eq, slice, fSlice] using hsq'
    change ‖fBig u‖ ≤ ‖u‖
    nlinarith [norm_nonneg u, norm_nonneg (fBig u)]
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hLpos : 0 < L := by positivity
  let ε_norm : ℝ := (2 * β * L)⁻¹
  have hε_norm : 0 < ε_norm := by positivity
  obtain ⟨prog0, hq0, hacc0⟩ := operationalCoherentGrad_uncontrolled (k_suf + n) M G_norm
    (fun _ => (1 : ℝ)) hG_norm (fun _ => zero_le_one) ε_norm hε_norm
  let progUnc : UncontrolledStatePrepProgram (k_suf + n) (Fin B_tied → ℝ) :=
    prog0.mapDecode (fun est b => ∑ j : Fin M, β_mat b j * (lamH * T * est j))
  let prog : ContCoherentProgram n k_suf (Fin B_tied → ℝ) :=
    compileUncontrolledToContCoherent progUnc
  have hmu2 : Real.sqrt (∑ _j : Fin M, (1 : ℝ) ^ 2) = Real.sqrt (M : ℝ) := by simp
  have hq_bd : (prog.uRefQueryCount : ℝ) ≤ coh.constC * (2 * Real.sqrt (M : ℝ) * (β * L)) *
      (paperLog (max 2 ((M : ℝ) * (1 + 2 * Real.sqrt (M : ℝ) * (β * L))))) ^ coh.logExp := by
    rw [compileUncontrolledToContCoherent_queryCount, UncontrolledStatePrepProgram.mapDecode_queryCount]
    rw [hmu2] at hq0
    have hdiv : Real.sqrt (M : ℝ) / ε_norm = 2 * Real.sqrt (M : ℝ) * (β * L) := by
      dsimp only [ε_norm]; field_simp [hβpos.ne', hLpos.ne']
    rwa [hdiv] at hq0
  refine ⟨W_idx, G_norm, prog, hW_u, hG_norm, hq_bd, ?_⟩
  intro U_ref hU_ref U_evol hU_evol ψ_evol
  refine ⟨fun b => contTiedTarget_hasDerivAt H H₀ Q β_mat T U_ref hU_ref b, ?_⟩
  let U_pur := ContCoherentStep.timeGridHadMat k_suf n * ContCoherentStep.liftURefMat (k_suf := k_suf) U_evol
  have hU_pur : U_pur ∈ Matrix.unitaryGroup (QubitVec (k_suf + n)) ℂ :=
    Submonoid.mul_mem _ (ContCoherentStep.timeGridHadMat_mem_unitary k_suf n)
      (ContCoherentStep.liftURefMat_mem_unitary U_evol hU_evol)
  let Φ := unitaryMulKet U_pur hU_pur (stdBasisKet (QubitVec (k_suf + n)) 0)
  have hΦ_vec : ∀ (q : QubitVec k_suf) (a : QubitVec n),
      Φ.vec (eqv (q, a)) = (((Real.sqrt (G_pts : ℝ))⁻¹ : ℝ) : ℂ) * ψ_evol.vec a := by
    intro q a
    change (U_pur *ᵥ (stdBasisKet (QubitVec (k_suf + n)) 0).vec) (eqv (q, a)) = _
    dsimp only [U_pur, ContCoherentStep.timeGridHadMat, ContCoherentStep.liftURefMat]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp eqv, Fintype.sum_prod_type]
    have h0_eq : ∀ (r : QubitVec k_suf) (b : QubitVec n),
        (stdBasisKet (QubitVec (k_suf + n)) 0).vec (eqv (r, b)) =
          (stdBasisKet (QubitVec k_suf) 0).vec r * (zeroQubitKet n).vec b := by
      intro r b
      simp only [stdBasisKet, zeroQubitKet]
      have hiff : eqv (r, b) = 0 ↔ r = 0 ∧ b = 0 := by
        constructor
        · intro h
          refine ⟨funext fun i => ?_, funext fun i => ?_⟩
          · have := congrFun h (Fin.castAdd n i); simpa [eqv, ContCoherentStep.splitPrefixEquiv, Fin.append_left] using this
          · have := congrFun h (Fin.natAdd k_suf i); simpa [eqv, ContCoherentStep.splitPrefixEquiv, Fin.append_right] using this
        · rintro ⟨rfl, rfl⟩
          funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
            simp [eqv, ContCoherentStep.splitPrefixEquiv, Fin.append_left, Fin.append_right]
      by_cases h : eqv (r, b) = 0
      · rcases hiff.mp h with ⟨rfl, rfl⟩; simp [h]
      · rw [ite_eq_right h]
        by_cases hr : r = 0
        · have hb : b ≠ 0 := fun hb => h (hiff.mpr ⟨hr, hb⟩)
          simp [hr, hb]
        · simp [hr]
    simp_rw [Matrix.submatrix_apply, show (ContCoherentStep.splitPrefixEquiv k_suf n).symm (eqv (q, a)) = (q, a) from
      eqv.symm_apply_apply (q, a), show ∀ p, (ContCoherentStep.splitPrefixEquiv k_suf n).symm (eqv p) = p from
      fun p => eqv.symm_apply_apply p, Matrix.kroneckerMap_apply, h0_eq]
    have hfac : ∀ (r : QubitVec k_suf) (b : QubitVec n),
        evalCliffordTWord ((List.finRange k_suf).map CliffordTGate.H) q r * U_evol a b *
          ((stdBasisKet (QubitVec k_suf) 0).vec r * (zeroQubitKet n).vec b) =
        (evalCliffordTWord ((List.finRange k_suf).map CliffordTGate.H) q r * (stdBasisKet (QubitVec k_suf) 0).vec r) *
          (U_evol a b * (zeroQubitKet n).vec b) := fun _ _ => by ring
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
    have h1 := hadWord_apply_zero k_suf q
    change (∑ r : QubitVec k_suf, evalCliffordTWord ((List.finRange k_suf).map CliffordTGate.H) q r *
        (stdBasisKet (QubitVec k_suf) 0).vec r) *
      (∑ b : QubitVec n, U_evol a b * (zeroQubitKet n).vec b) = _
    rw [show (∑ r : QubitVec k_suf, evalCliffordTWord ((List.finRange k_suf).map CliffordTGate.H) q r *
          (stdBasisKet (QubitVec k_suf) 0).vec r) = (((Real.sqrt (G_pts : ℝ))⁻¹ : ℝ) : ℂ) from h1]
    rfl
  have hexp_eq : ∀ j : Fin M,
      (MState.pure Φ).exp_val (G_norm j) =
        lamH⁻¹ * probExpect (finUniformDist G_pts hG_pos) (fun s =>
          gradDir H (MState.pure ψ_evol) (unitaryConjHerm (V_suf s) (Q j))) := by
    intro j
    rw [pure_exp_val_eq_vecInner_re, hG_block j]
    unfold vecInner
    rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
    have hmul_row : ∀ (q : QubitVec k_suf) (a : QubitVec n),
        ((Matrix.reindex eqv eqv (WeakMeasurement.blockDiag fun r =>
          (lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf (qEquiv r)) (Q j)) H).mat)) *ᵥ Φ.vec) (eqv (q, a)) =
        (((Real.sqrt (G_pts : ℝ))⁻¹ : ℝ) : ℂ) *
          ((lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf (qEquiv q)) (Q j)) H).mat *ᵥ ψ_evol.vec) a := by
      intro q a
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp eqv, Fintype.sum_prod_type, Finset.sum_eq_single q]
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          WeakMeasurement.blockDiag, Matrix.of_apply, ↓reduceIte]
        simp_rw [hΦ_vec q]
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      · intro r _ hr; refine Finset.sum_eq_zero fun b _ => by
          simp [Matrix.reindex_apply, WeakMeasurement.blockDiag, Ne.symm hr]
      · intro h; exact (h (Finset.mem_univ q)).elim
    simp_rw [hmul_row, hΦ_vec, star_mul]
    have hsq : star ((((Real.sqrt (G_pts : ℝ))⁻¹ : ℝ) : ℂ)) * (((Real.sqrt (G_pts : ℝ))⁻¹ : ℝ) : ℂ) =
        (((G_pts : ℝ)⁻¹ : ℝ) : ℂ) := by
      simp only [Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast (by
        rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg G_pts)])
    have hfac : ∀ (q : QubitVec k_suf) (a : QubitVec n),
        star (ψ_evol.vec a) * star ((((Real.sqrt (G_pts : ℝ))⁻¹ : ℝ) : ℂ)) *
          ((((Real.sqrt (G_pts : ℝ))⁻¹ : ℝ) : ℂ) *
            ((lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf (qEquiv q)) (Q j)) H).mat *ᵥ ψ_evol.vec) a) =
        (((G_pts : ℝ)⁻¹ : ℝ) : ℂ) *
          (star (ψ_evol.vec a) *
            ((lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf (qEquiv q)) (Q j)) H).mat *ᵥ ψ_evol.vec) a) := fun q a => by
      calc _ = (star ((((Real.sqrt (G_pts : ℝ))⁻¹ : ℝ) : ℂ)) * (((Real.sqrt (G_pts : ℝ))⁻¹ : ℝ) : ℂ)) *
            (star (ψ_evol.vec a) *
              ((lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf (qEquiv q)) (Q j)) H).mat *ᵥ ψ_evol.vec) a) := by ring
        _ = _ := by rw [hsq]
    simp_rw [hfac, ← Finset.mul_sum]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum,
      Finset.mul_sum]
    rw [Equiv.sum_comp qEquiv (fun s => (G_pts : ℝ)⁻¹ * (∑ a : QubitVec n, star (ψ_evol.vec a) *
      ((lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf s) (Q j)) H).mat *ᵥ ψ_evol.vec) a).re)]
    unfold probExpect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hexp_s : (∑ a : QubitVec n, star (ψ_evol.vec a) *
        ((lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf s) (Q j)) H).mat *ᵥ ψ_evol.vec) a).re =
        lamH⁻¹ * gradDir H (MState.pure ψ_evol) (unitaryConjHerm (V_suf s) (Q j)) := by
      have h := pure_exp_val_eq_vecInner_re ψ_evol (lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf s) (Q j)) H)
      rw [MState.exp_val_smul] at h; exact h.symm
    have hunif : (finUniformDist G_pts hG_pos s : ℝ) = (G_pts : ℝ)⁻¹ := finUniformDist_apply hG_pos s
    rw [hexp_s, hunif]; ring
  -- Riemann time-grid bias `≤ ε / 2`
  have hgrid_bias : ∀ b : Fin B_tied,
      |contTiedTarget H H₀ Q β_mat T (MState.pure ψ_evol) b -
        contGridTiedTarget H H₀ Q β_mat T k_suf (MState.pure ψ_evol) b| ≤ ε / 2 := by
    intro b
    have hΔ_le : vecNorm ((H.mat - ((MState.pure ψ_evol).exp_val H : ℂ) • 1) *ᵥ ψ_evol.vec) ≤ lamH := by
      have hE := (MState.pure ψ_evol).exp_val H
      have hsq : vecNorm ((H.mat - ((MState.pure ψ_evol).exp_val H : ℂ) • 1) *ᵥ ψ_evol.vec) ^ 2 ≤
          vecNorm (H.mat *ᵥ ψ_evol.vec) ^ 2 := by
        -- `‖(H - ⟨H⟩ I) ψ‖² = ‖H ψ‖² - ⟨H⟩² ≤ ‖H ψ‖²`
        have hexp_re : ((vecInner ψ_evol.vec (H.mat *ᵥ ψ_evol.vec)).re) = (MState.pure ψ_evol).exp_val H :=
          (pure_exp_val_eq_vecInner_re ψ_evol H).symm
        have hexp_im : (vecInner ψ_evol.vec (H.mat *ᵥ ψ_evol.vec)).im = 0 := by
          have hconj : star (vecInner ψ_evol.vec (H.mat *ᵥ ψ_evol.vec)) =
              vecInner ψ_evol.vec (H.mat *ᵥ ψ_evol.vec) := by
            unfold vecInner
            simp only [Complex.star_def, map_sum, map_mul, starRingEnd_self_apply]
            have hmv_star : ∀ x : QubitVec n,
                starRingEnd ℂ ((H.mat *ᵥ ψ_evol.vec) x) =
                  ∑ y : QubitVec n, starRingEnd ℂ (H.mat x y) * starRingEnd ℂ (ψ_evol.vec y) := fun x => by
              simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
            simp_rw [hmv_star, Finset.mul_sum]
            rw [Finset.sum_comm]
            have hrh : ∀ x : QubitVec n,
                starRingEnd ℂ (ψ_evol.vec x) * (H.mat *ᵥ ψ_evol.vec) x =
                  ∑ y : QubitVec n, starRingEnd ℂ (ψ_evol.vec x) * (H.mat x y * ψ_evol.vec y) := fun x => by
              simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
            conv_rhs => arg 2; ext x; rw [hrh x]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            have hHxy : starRingEnd ℂ (H.mat y x) = H.mat x y := by
              have := congrFun₂ H.H.eq x y
              simpa [Matrix.conjTranspose_apply] using this
            rw [hHxy]; ring
          have him := congrArg Complex.im hconj
          simp at him; linarith
        have hinner_eq : vecInner ψ_evol.vec (H.mat *ᵥ ψ_evol.vec) =
            (((MState.pure ψ_evol).exp_val H : ℝ) : ℂ) :=
          Complex.ext hexp_re hexp_im
        have hnorm1 : vecNormSq ψ_evol.vec = 1 := vecNormSq_ket ψ_evol
        rw [vecNorm_sq, vecNorm_sq]
        have hexpand : vecNormSq ((H.mat - ((MState.pure ψ_evol).exp_val H : ℂ) • 1) *ᵥ ψ_evol.vec) =
            vecNormSq (H.mat *ᵥ ψ_evol.vec) - ((MState.pure ψ_evol).exp_val H) ^ 2 := by
          have hmv : (H.mat - ((MState.pure ψ_evol).exp_val H : ℂ) • 1) *ᵥ ψ_evol.vec =
              H.mat *ᵥ ψ_evol.vec - ((MState.pure ψ_evol).exp_val H : ℂ) • ψ_evol.vec := by
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
          rw [hmv]
          have hsub : vecNormSq (H.mat *ᵥ ψ_evol.vec - ((MState.pure ψ_evol).exp_val H : ℂ) • ψ_evol.vec) =
              (vecInner (H.mat *ᵥ ψ_evol.vec - ((MState.pure ψ_evol).exp_val H : ℂ) • ψ_evol.vec)
                (H.mat *ᵥ ψ_evol.vec - ((MState.pure ψ_evol).exp_val H : ℂ) • ψ_evol.vec)).re := by
            unfold vecNormSq vecInner
            rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          rw [hsub]
          have hbilin : vecInner (H.mat *ᵥ ψ_evol.vec - ((MState.pure ψ_evol).exp_val H : ℂ) • ψ_evol.vec)
                (H.mat *ᵥ ψ_evol.vec - ((MState.pure ψ_evol).exp_val H : ℂ) • ψ_evol.vec) =
              vecInner (H.mat *ᵥ ψ_evol.vec) (H.mat *ᵥ ψ_evol.vec) -
              ((MState.pure ψ_evol).exp_val H : ℂ) * vecInner ψ_evol.vec (H.mat *ᵥ ψ_evol.vec) -
              ((MState.pure ψ_evol).exp_val H : ℂ) * star (vecInner ψ_evol.vec (H.mat *ᵥ ψ_evol.vec)) +
              (((MState.pure ψ_evol).exp_val H : ℂ) * ((MState.pure ψ_evol).exp_val H : ℂ)) *
                vecInner ψ_evol.vec ψ_evol.vec := by
            unfold vecInner
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, Complex.star_def,
              Complex.conj_ofReal, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
              starRingEnd_self_apply]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hbilin, hinner_eq]
          have hvv1 : (vecInner (H.mat *ᵥ ψ_evol.vec) (H.mat *ᵥ ψ_evol.vec)).re = vecNormSq (H.mat *ᵥ ψ_evol.vec) := by
            unfold vecNormSq vecInner; rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          have hvv2 : (vecInner ψ_evol.vec ψ_evol.vec).re = 1 := by
            rw [← hnorm1]; unfold vecNormSq vecInner; rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          have hvv2_im : (vecInner ψ_evol.vec ψ_evol.vec).im = 0 := by
            unfold vecInner; rw [Complex.im_sum]
            refine Finset.sum_eq_zero fun x _ => ?_
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
          have hvv2_c : vecInner ψ_evol.vec ψ_evol.vec = 1 := Complex.ext hvv2 hvv2_im
          rw [hvv2_c, mul_one]
          simp only [Complex.add_re, Complex.sub_re, hvv1, Complex.star_def, Complex.conj_ofReal,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          ring
        rw [hexpand]; nlinarith [sq_nonneg ((MState.pure ψ_evol).exp_val H)]
      have hHψ : vecNorm (H.mat *ᵥ ψ_evol.vec) ≤ lamH := by
        let v : EuclideanSpace ℂ (QubitVec n) := WithLp.toLp 2 ψ_evol.vec
        let fH := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) H.mat
        have hclm : ‖fH v‖ ≤ ‖fH‖ * ‖v‖ := ContinuousLinearMap.le_opNorm fH v
        have hfH : ‖fH‖ = ‖H.mat‖ := by rw [Matrix.l2_opNorm_def]
        have hnv : ‖v‖ = 1 := by
          have hsq : ‖v‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq]; exact vecNormSq_ket ψ_evol
          nlinarith [norm_nonneg v]
        have hHv : ‖fH v‖ = vecNorm (H.mat *ᵥ ψ_evol.vec) := by
          have hsq : ‖fH v‖ ^ 2 = vecNorm (H.mat *ᵥ ψ_evol.vec) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, vecNorm_sq]; rfl
          nlinarith [norm_nonneg (fH v), vecNorm_nonneg (H.mat *ᵥ ψ_evol.vec)]
        rw [hfH, hnv, mul_one, hHv] at hclm
        exact hclm.trans hH
      nlinarith [vecNorm_nonneg ((H.mat - ((MState.pure ψ_evol).exp_val H : ℂ) • 1) *ᵥ ψ_evol.vec),
        vecNorm_nonneg (H.mat *ᵥ ψ_evol.vec)]
    have hG_ge : 4 * β * T ^ 2 * lamH * kappa / ε ≤ (G_pts : ℝ) := by
      have h1 : max 1 (Nat.ceil (4 * β * T ^ 2 * lamH * kappa / ε)) ≤ G_pts := by
        dsimp only [G_pts, k_suf]
        exact (Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))
      have h2 : (Nat.ceil (4 * β * T ^ 2 * lamH * kappa / ε) : ℝ) ≤ (G_pts : ℝ) := by
        exact_mod_cast (le_max_right 1 _).trans h1
      exact (Nat.le_ceil _).trans h2
    unfold contTiedTarget contGridTiedTarget
    rw [← Finset.sum_sub_distrib]
    have hGR : (0 : ℝ) < (G_pts : ℝ) := Nat.cast_pos.mpr hG_pos
    calc |∑ j : Fin M, (β_mat b j *
            (∫ s in (0 : ℝ)..T, gradDir H (MState.pure ψ_evol) (unitaryConjHerm (unitaryEvol H₀ (T - s)) (Q j))) -
          β_mat b j *
            (T * probExpect (finUniformDist G_pts hG_pos)
              (fun i => gradDir H (MState.pure ψ_evol) (unitaryConjHerm (V_suf i) (Q j)))))|
        ≤ ∑ j : Fin M, |β_mat b j| * (2 * T ^ 2 * lamH * kappa / (G_pts : ℝ)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [← mul_sub, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hgb := continuous_suffix_grid_bias_le H H₀ (Q j) (hQ j) ψ_evol hT hG_pos
          refine hgb.trans (div_le_div_of_nonneg_right ?_ hGR.le)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hΔ_le (by positivity)) hH₀
            (norm_nonneg _) (by positivity)
      _ = (∑ j : Fin M, |β_mat b j|) * (2 * T ^ 2 * lamH * kappa / (G_pts : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ β * (2 * T ^ 2 * lamH * kappa / (G_pts : ℝ)) :=
          mul_le_mul_of_nonneg_right (hβ_row b) (by positivity)
      _ ≤ ε / 2 := by
          rw [← mul_div_assoc, div_le_div_iff₀ hGR (by norm_num : (0 : ℝ) < 2)]
          have hmul := (div_le_iff₀ hε).mp hG_ge
          linarith
  -- Combine coherent estimation (`≤ ε / 2`) + Riemann grid bias (`≤ ε / 2`) ≤ `ε`!
  rw [compileUncontrolledToContCoherent_runLaw progUnc U_evol hU_evol,
    UncontrolledStatePrepProgram.mapDecode_runLaw]
  refine (hacc0 U_pur hU_pur).trans (probEvent_mono _ fun z hz b => ?_)
  have hest_err : |prog.decode z b - contGridTiedTarget H H₀ Q β_mat T k_suf (MState.pure ψ_evol) b| ≤ ε / 2 := by
    change |∑ j : Fin M, β_mat b j * (lamH * T * prog0.decode z j) -
        ∑ j : Fin M, β_mat b j * (T * probExpect (finUniformDist G_pts hG_pos)
          (fun i => gradDir H (MState.pure ψ_evol) (unitaryConjHerm (V_suf i) (Q j))))| ≤ ε / 2
    rw [← Finset.sum_sub_distrib]
    have hdiff_j : ∀ j : Fin M,
        β_mat b j * (lamH * T * prog0.decode z j) -
          β_mat b j * (T * probExpect (finUniformDist G_pts hG_pos)
            (fun i => gradDir H (MState.pure ψ_evol) (unitaryConjHerm (V_suf i) (Q j)))) =
        β_mat b j * (lamH * T) * (prog0.decode z j - (MState.pure Φ).exp_val (G_norm j)) := fun j => by
      rw [hexp_eq j]; field_simp [hlam.ne']
    simp_rw [hdiff_j]
    calc |∑ j : Fin M, β_mat b j * (lamH * T) * (prog0.decode z j - (MState.pure Φ).exp_val (G_norm j))|
        ≤ ∑ j : Fin M, |β_mat b j| * (lamH * T * ε_norm) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_mul, abs_of_pos (mul_pos hlam hT), mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hz j) (mul_pos hlam hT).le) (abs_nonneg _)
      _ = (∑ j : Fin M, |β_mat b j|) * (lamH * T * ε_norm) := (Finset.sum_mul _ _ _).symm
      _ ≤ β * (lamH * T * ε_norm) := mul_le_mul_of_nonneg_right (hβ_row b) (by positivity)
      _ = ε / 2 := by
          simp only [ε_norm, L]
          field_simp [hβpos.ne', hlam.ne', hT.ne', hε.ne']
  calc |prog.decode z b - contTiedTarget H H₀ Q β_mat T (MState.pure ψ_evol) b|
      ≤ |prog.decode z b - contGridTiedTarget H H₀ Q β_mat T k_suf (MState.pure ψ_evol) b| +
          |contGridTiedTarget H H₀ Q β_mat T k_suf (MState.pure ψ_evol) b -
            contTiedTarget H H₀ Q β_mat T (MState.pure ψ_evol) b| := abs_sub_le _ _ _
    _ = |prog.decode z b - contGridTiedTarget H H₀ Q β_mat T k_suf (MState.pure ψ_evol) b| +
          |contTiedTarget H H₀ Q β_mat T (MState.pure ψ_evol) b -
            contGridTiedTarget H H₀ Q β_mat T k_suf (MState.pure ψ_evol) b| := by
        rw [abs_sub_comm (contGridTiedTarget H H₀ Q β_mat T k_suf (MState.pure ψ_evol) b)
          (contTiedTarget H H₀ Q β_mat T (MState.pure ψ_evol) b)]
    _ ≤ ε / 2 + ε / 2 := add_le_add hest_err (hgrid_bias b)
    _ = ε := by ring

end TablesClosure

/-! ## Section 3 (`TRIAL` Core): Unflagged `≤ 2n`-Qubit Two-Mixture Theorem 1 Reduction
    & Concrete Multi-Column Tied-Row Regression (`app_gradients.tex:65–77`, `sec_applications.tex:98–112`) -/

section TrialUnflaggedCore

/-- Maps the output of a `CostedBatchProtocol`, charging `extraBitOps` at every leaf and taking
    the `max` with `extraPeak` live qubits (used for sequential qubit reuse). -/
def costedMapOut {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (f : Out₁ → Out₂) (extraBitOps extraPeak : ℕ) :
    CostedBatchProtocol d Out₁ B → CostedBatchProtocol d Out₂ B
  | .halt out bOp lq => .halt (f out) (bOp + extraBitOps) (max lq extraPeak)
  | .step k hk m hm Λ gOp oOp bOp lq next =>
      .step k hk m hm Λ gOp oOp bOp (max lq extraPeak) (fun y => costedMapOut f extraBitOps extraPeak (next y))

private def costedMapOutEquiv {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (f : Out₁ → Out₂) (eB eQ : ℕ) :
    (P : CostedBatchProtocol d Out₁ B) → P.Transcript ≃ (costedMapOut f eB eQ P).Transcript
  | .halt _ _ _ => Equiv.refl PUnit
  | .step _ _ _ _ _ _ _ _ _ next =>
      { toFun := fun ⟨y, t⟩ => ⟨y, costedMapOutEquiv f eB eQ (next y) t⟩
        invFun := fun ⟨y, t⟩ => ⟨y, (costedMapOutEquiv f eB eQ (next y)).symm t⟩
        left_inv := fun ⟨y, t⟩ => Sigma.ext rfl (heq_of_eq ((costedMapOutEquiv f eB eQ (next y)).left_inv t))
        right_inv := fun ⟨y, t⟩ => Sigma.ext rfl (heq_of_eq ((costedMapOutEquiv f eB eQ (next y)).right_inv t)) }

private lemma costedMapOut_resources {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (f : Out₁ → Out₂) (eB eQ : ℕ) :
    ∀ (P : CostedBatchProtocol d Out₁ B) (τ : P.Transcript),
      let τ' := costedMapOutEquiv f eB eQ P τ
      CostedBatchProtocol.transcriptOut τ' = f (CostedBatchProtocol.transcriptOut τ) ∧
      CostedBatchProtocol.transcriptCopies τ' = CostedBatchProtocol.transcriptCopies τ ∧
      CostedBatchProtocol.transcriptGates τ' = CostedBatchProtocol.transcriptGates τ ∧
      CostedBatchProtocol.transcriptOracleCalls τ' = CostedBatchProtocol.transcriptOracleCalls τ ∧
      CostedBatchProtocol.transcriptBitOps τ' = CostedBatchProtocol.transcriptBitOps τ + eB ∧
      CostedBatchProtocol.transcriptPeakQubits τ' = max (CostedBatchProtocol.transcriptPeakQubits τ) eQ
  | .halt _ _ _, PUnit.unit => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | .step k _ _ _ _ gOp oOp bOp lq next, ⟨y, t⟩ => by
      obtain ⟨ho, hc, hg, hor, hb, hq⟩ := costedMapOut_resources f eB eQ (next y) t
      refine ⟨ho, ?_, ?_, ?_, ?_, ?_⟩
      · change k + CostedBatchProtocol.transcriptCopies (costedMapOutEquiv f eB eQ (next y) t) =
          k + CostedBatchProtocol.transcriptCopies t; rw [hc]
      · change gOp + CostedBatchProtocol.transcriptGates (costedMapOutEquiv f eB eQ (next y) t) =
          gOp + CostedBatchProtocol.transcriptGates t; rw [hg]
      · change oOp + CostedBatchProtocol.transcriptOracleCalls (costedMapOutEquiv f eB eQ (next y) t) =
          oOp + CostedBatchProtocol.transcriptOracleCalls t; rw [hor]
      · change bOp + CostedBatchProtocol.transcriptBitOps (costedMapOutEquiv f eB eQ (next y) t) =
          (bOp + CostedBatchProtocol.transcriptBitOps t) + eB; rw [hb]; omega
      · change max (max lq eQ) (CostedBatchProtocol.transcriptPeakQubits (costedMapOutEquiv f eB eQ (next y) t)) =
          max (max lq (CostedBatchProtocol.transcriptPeakQubits t)) eQ
        rw [hq]; omega

private lemma costedMapOut_law {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (f : Out₁ → Out₂) (eB eQ : ℕ) :
    ∀ (P : CostedBatchProtocol d Out₁ B) (sup : AdaptiveBatchProtocol.BatchSupply d B) (τ : P.Transcript),
      ((costedMapOut f eB eQ P).transcriptLaw sup (costedMapOutEquiv f eB eQ P τ) : ℝ) =
        (P.transcriptLaw sup τ : ℝ)
  | .halt _ _ _, _, PUnit.unit => rfl
  | .step k hk _ _ Λ _ _ _ _ next, sup, ⟨y, t⟩ => by
      change (Λ.measure (sup k hk) y : ℝ) *
          ((costedMapOut f eB eQ (next y)).transcriptLaw sup (costedMapOutEquiv f eB eQ (next y) t) : ℝ) =
        (Λ.measure (sup k hk) y : ℝ) * ((next y).transcriptLaw sup t : ℝ)
      rw [costedMapOut_law f eB eQ (next y) sup t]

/-- **Sequential Two-Run Composition with Exact Qubit Reuse (`costedSeqTwoRun`):**
    Runs `P₁` to completion, disposes its qubits, then runs `P₂` reusing the SAME qubit register
    (`transcriptPeakQubits = max lq₁ lq₂`), finally combining outputs `(out₁, out₂) ↦ combine out₁ out₂`
    at classical bit-op cost `postBitOps`. -/
def costedSeqTwoRun {d Out₁ Out₂ Out₃ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P₁ : CostedBatchProtocol d Out₁ B) (P₂ : CostedBatchProtocol d Out₂ B)
    (combine : Out₁ → Out₂ → Out₃) (postBitOps : ℕ) :
    CostedBatchProtocol d Out₃ B :=
  match P₁ with
  | .halt out₁ b₁ lq₁ => costedMapOut (fun out₂ => combine out₁ out₂) (b₁ + postBitOps) lq₁ P₂
  | .step k hk m hm Λ g o b lq next =>
      .step k hk m hm Λ g o b lq (fun y => costedSeqTwoRun (next y) P₂ combine postBitOps)

private def costedSeqTwoRunEquiv {d Out₁ Out₂ Out₃ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P₂ : CostedBatchProtocol d Out₂ B) (combine : Out₁ → Out₂ → Out₃) (postBitOps : ℕ) :
    (P₁ : CostedBatchProtocol d Out₁ B) →
      (P₁.Transcript × P₂.Transcript) ≃ (costedSeqTwoRun P₁ P₂ combine postBitOps).Transcript
  | .halt out₁ b₁ lq₁ =>
      { toFun := fun ⟨_, t₂⟩ => costedMapOutEquiv (fun out₂ => combine out₁ out₂) (b₁ + postBitOps) lq₁ P₂ t₂
        invFun := fun t => (PUnit.unit, (costedMapOutEquiv (fun out₂ => combine out₁ out₂) (b₁ + postBitOps) lq₁ P₂).symm t)
        left_inv := fun ⟨_, t₂⟩ => Prod.ext rfl ((costedMapOutEquiv _ _ _ P₂).left_inv t₂)
        right_inv := fun t => (costedMapOutEquiv _ _ _ P₂).right_inv t }
  | .step _ _ _ _ _ _ _ _ _ next =>
      { toFun := fun ⟨⟨y, t₁⟩, t₂⟩ => ⟨y, costedSeqTwoRunEquiv P₂ combine postBitOps (next y) (t₁, t₂)⟩
        invFun := fun ⟨y, t⟩ =>
          let p := (costedSeqTwoRunEquiv P₂ combine postBitOps (next y)).symm t
          (⟨y, p.1⟩, p.2)
        left_inv := fun ⟨⟨y, t₁⟩, t₂⟩ => by
          simp only [Equiv.symm_apply_apply]
        right_inv := fun ⟨y, t⟩ => by
          exact Sigma.ext rfl (heq_of_eq ((costedSeqTwoRunEquiv P₂ combine postBitOps (next y)).right_inv t)) }

lemma costedSeqTwoRun_resources {d Out₁ Out₂ Out₃ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P₂ : CostedBatchProtocol d Out₂ B) (combine : Out₁ → Out₂ → Out₃) (postBitOps : ℕ) :
    ∀ (P₁ : CostedBatchProtocol d Out₁ B) (τ : (costedSeqTwoRun P₁ P₂ combine postBitOps).Transcript),
      ∃ (τ₁ : P₁.Transcript) (τ₂ : P₂.Transcript),
        CostedBatchProtocol.transcriptOut τ = combine (CostedBatchProtocol.transcriptOut τ₁) (CostedBatchProtocol.transcriptOut τ₂) ∧
        CostedBatchProtocol.transcriptCopies τ =
          CostedBatchProtocol.transcriptCopies τ₁ + CostedBatchProtocol.transcriptCopies τ₂ ∧
        CostedBatchProtocol.transcriptGates τ =
          CostedBatchProtocol.transcriptGates τ₁ + CostedBatchProtocol.transcriptGates τ₂ ∧
        CostedBatchProtocol.transcriptOracleCalls τ =
          CostedBatchProtocol.transcriptOracleCalls τ₁ + CostedBatchProtocol.transcriptOracleCalls τ₂ ∧
        CostedBatchProtocol.transcriptBitOps τ =
          CostedBatchProtocol.transcriptBitOps τ₁ + CostedBatchProtocol.transcriptBitOps τ₂ + postBitOps ∧
        CostedBatchProtocol.transcriptPeakQubits τ =
          max (CostedBatchProtocol.transcriptPeakQubits τ₁) (CostedBatchProtocol.transcriptPeakQubits τ₂)
  | .halt out₁ b₁ lq₁, τ => by
      let τ₂ := (costedMapOutEquiv (fun out₂ => combine out₁ out₂) (b₁ + postBitOps) lq₁ P₂).symm τ
      have hτ : costedMapOutEquiv (fun out₂ => combine out₁ out₂) (b₁ + postBitOps) lq₁ P₂ τ₂ = τ :=
        (costedMapOutEquiv _ _ _ P₂).apply_symm_apply τ
      obtain ⟨ho, hc, hg, hor, hb, hq⟩ := costedMapOut_resources (fun out₂ => combine out₁ out₂) (b₁ + postBitOps) lq₁ P₂ τ₂
      rw [hτ] at ho hc hg hor hb hq
      refine ⟨PUnit.unit, τ₂, ho, ?_, ?_, ?_, ?_, ?_⟩
      · exact hc.trans (Nat.zero_add _).symm
      · exact hg.trans (Nat.zero_add _).symm
      · exact hor.trans (Nat.zero_add _).symm
      · exact hb.trans (by
          change CostedBatchProtocol.transcriptBitOps τ₂ + (b₁ + postBitOps) =
            b₁ + CostedBatchProtocol.transcriptBitOps τ₂ + postBitOps
          omega)
      · exact hq.trans (Nat.max_comm _ _)
  | .step k _ _ _ _ gOp oOp bOp lq next, ⟨y, t⟩ => by
      obtain ⟨t₁, t₂, ho, hc, hg, hor, hb, hq⟩ := costedSeqTwoRun_resources P₂ combine postBitOps (next y) t
      refine ⟨⟨y, t₁⟩, t₂, ho, ?_, ?_, ?_, ?_, ?_⟩
      · change k + CostedBatchProtocol.transcriptCopies t = (k + CostedBatchProtocol.transcriptCopies t₁) + _; omega
      · change gOp + CostedBatchProtocol.transcriptGates t = (gOp + CostedBatchProtocol.transcriptGates t₁) + _; omega
      · change oOp + CostedBatchProtocol.transcriptOracleCalls t = (oOp + CostedBatchProtocol.transcriptOracleCalls t₁) + _; omega
      · change bOp + CostedBatchProtocol.transcriptBitOps t = (bOp + CostedBatchProtocol.transcriptBitOps t₁) + _ + _; omega
      · change max lq (CostedBatchProtocol.transcriptPeakQubits t) =
          max (max lq (CostedBatchProtocol.transcriptPeakQubits t₁)) (CostedBatchProtocol.transcriptPeakQubits t₂)
        rw [hq]; omega

private lemma costedSeqTwoRun_law {d Out₁ Out₂ Out₃ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P₂ : CostedBatchProtocol d Out₂ B) (combine : Out₁ → Out₂ → Out₃) (postBitOps : ℕ)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) :
    ∀ (P₁ : CostedBatchProtocol d Out₁ B) (τ₁ : P₁.Transcript) (τ₂ : P₂.Transcript),
      ((costedSeqTwoRun P₁ P₂ combine postBitOps).transcriptLaw sup
        (costedSeqTwoRunEquiv P₂ combine postBitOps P₁ (τ₁, τ₂)) : ℝ) =
      (P₁.transcriptLaw sup τ₁ : ℝ) * (P₂.transcriptLaw sup τ₂ : ℝ)
  | .halt out₁ b₁ lq₁, PUnit.unit, τ₂ => by
      have h1 : ((CostedBatchProtocol.halt (B := B) out₁ b₁ lq₁ : CostedBatchProtocol d Out₁ B).transcriptLaw sup PUnit.unit : ℝ) = 1 := by
        have hnorm := ((CostedBatchProtocol.halt (B := B) out₁ b₁ lq₁ : CostedBatchProtocol d Out₁ B).transcriptLaw sup).normalized
        have hsum : ∑ x : PUnit, (((CostedBatchProtocol.halt (B := B) out₁ b₁ lq₁ : CostedBatchProtocol d Out₁ B).transcriptLaw sup) x : ℝ) = 1 := by
          exact_mod_cast hnorm
        simpa [Fintype.sum_unique] using hsum
      rw [h1, one_mul]
      exact costedMapOut_law (fun out₂ => combine out₁ out₂) (b₁ + postBitOps) lq₁ P₂ sup τ₂
  | .step k hk _ _ Λ _ _ _ _ next, ⟨y, t₁⟩, τ₂ => by
      change (Λ.measure (sup k hk) y : ℝ) *
          ((costedSeqTwoRun (next y) P₂ combine postBitOps).transcriptLaw sup
            (costedSeqTwoRunEquiv P₂ combine postBitOps (next y) (t₁, τ₂)) : ℝ) =
        ((Λ.measure (sup k hk) y : ℝ) * ((next y).transcriptLaw sup t₁ : ℝ)) * (P₂.transcriptLaw sup τ₂ : ℝ)
      rw [costedSeqTwoRun_law P₂ combine postBitOps sup (next y) t₁ τ₂, mul_assoc]

private lemma costedSeqTwoRun_out_equiv {d Out₁ Out₂ Out₃ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P₂ : CostedBatchProtocol d Out₂ B) (combine : Out₁ → Out₂ → Out₃) (postBitOps : ℕ) :
    ∀ (P₁ : CostedBatchProtocol d Out₁ B) (τ₁ : P₁.Transcript) (τ₂ : P₂.Transcript),
      CostedBatchProtocol.transcriptOut (costedSeqTwoRunEquiv P₂ combine postBitOps P₁ (τ₁, τ₂)) =
        combine (CostedBatchProtocol.transcriptOut τ₁) (CostedBatchProtocol.transcriptOut τ₂)
  | .halt out₁ b₁ lq₁, PUnit.unit, τ₂ =>
      (costedMapOut_resources (fun out₂ => combine out₁ out₂) (b₁ + postBitOps) lq₁ P₂ τ₂).1
  | .step _ _ _ _ _ _ _ _ _ next, ⟨y, t₁⟩, τ₂ =>
      costedSeqTwoRun_out_equiv P₂ combine postBitOps (next y) t₁ τ₂

/-- Exact independent-product lower bound on `costedSeqTwoRun`: if `E₁(out₁) ∧ E₂(out₂) → E₃(combine out₁ out₂)`,
    then `Pr[E₃(out)] ≥ Pr[E₁(out₁)] · Pr[E₂(out₂)]`. -/
lemma costedSeqTwoRun_event_prob_ge_mul {d Out₁ Out₂ Out₃ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P₁ : CostedBatchProtocol d Out₁ B) (P₂ : CostedBatchProtocol d Out₂ B)
    (combine : Out₁ → Out₂ → Out₃) (postBitOps : ℕ)
    (sup : AdaptiveBatchProtocol.BatchSupply d B)
    (E₁ : Out₁ → Prop) (E₂ : Out₂ → Prop) (E₃ : Out₃ → Prop)
    [DecidablePred E₁] [DecidablePred E₂] [DecidablePred E₃]
    (himp : ∀ x y, E₁ x → E₂ y → E₃ (combine x y)) :
    probEvent (P₁.transcriptLaw sup) (fun τ₁ => E₁ (CostedBatchProtocol.transcriptOut τ₁)) *
      probEvent (P₂.transcriptLaw sup) (fun τ₂ => E₂ (CostedBatchProtocol.transcriptOut τ₂)) ≤
    probEvent ((costedSeqTwoRun P₁ P₂ combine postBitOps).transcriptLaw sup)
      (fun τ => E₃ (CostedBatchProtocol.transcriptOut τ)) := by
  let eqv := costedSeqTwoRunEquiv P₂ combine postBitOps P₁
  have hprod_eq :
      probEvent (P₁.transcriptLaw sup) (fun τ₁ => E₁ (CostedBatchProtocol.transcriptOut τ₁)) *
        probEvent (P₂.transcriptLaw sup) (fun τ₂ => E₂ (CostedBatchProtocol.transcriptOut τ₂)) =
      ∑ p : P₁.Transcript × P₂.Transcript,
        if E₁ (CostedBatchProtocol.transcriptOut p.1) ∧ E₂ (CostedBatchProtocol.transcriptOut p.2) then
          ((costedSeqTwoRun P₁ P₂ combine postBitOps).transcriptLaw sup (eqv p) : ℝ)
        else 0 := by
    unfold probEvent
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ => ?_
    rw [costedSeqTwoRun_law P₂ combine postBitOps sup P₁ τ₁ τ₂]
    by_cases h1 : E₁ (CostedBatchProtocol.transcriptOut τ₁) <;>
      by_cases h2 : E₂ (CostedBatchProtocol.transcriptOut τ₂) <;> simp [h1, h2]
  have hrhs_eq :
      probEvent ((costedSeqTwoRun P₁ P₂ combine postBitOps).transcriptLaw sup)
        (fun τ => E₃ (CostedBatchProtocol.transcriptOut τ)) =
      ∑ p : P₁.Transcript × P₂.Transcript,
        if E₃ (combine (CostedBatchProtocol.transcriptOut p.1) (CostedBatchProtocol.transcriptOut p.2)) then
          ((costedSeqTwoRun P₁ P₂ combine postBitOps).transcriptLaw sup (eqv p) : ℝ)
        else 0 := by
    unfold probEvent
    rw [Finset.sum_filter, ← Equiv.sum_comp eqv]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [costedSeqTwoRun_out_equiv P₂ combine postBitOps P₁ p.1 p.2]
  rw [hprod_eq, hrhs_eq]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases h12 : E₁ (CostedBatchProtocol.transcriptOut p.1) ∧ E₂ (CostedBatchProtocol.transcriptOut p.2)
  · rw [ite_eq_left h12, ite_eq_left (himp _ _ h12.1 h12.2)]
  · rw [ite_eq_right h12]
    split_ifs
    · exact prob_nonneg _ _
    · exact le_rfl

/-- Exact `n`-qubit Clifford+T circuit for the unflagged reversed-shift unitary `R_{ℓ, b}`
    (length `≤ 8 n + 2`, ZERO flag qubit!). -/
def unflaggedShiftWord {n T_H : ℕ} (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (b : Bool) (l : Fin T_H) : List (CliffordTGate n) :=
  pauliPiOver4Word (P_H l) (decide (0 < WUP.LowerBounds.boolSign b * coeffSign (c l)))

lemma unflaggedShiftWord_length_le {n T_H : ℕ} (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (b : Bool) (l : Fin T_H) :
    (unflaggedShiftWord c P_H b l).length ≤ 8 * n + 2 :=
  pauliPiOver4Word_length_le _ _

lemma unflaggedShift_isoMixture_eq_revShiftRho {n T_H : ℕ}
    (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n) (hlam : 0 < ∑ l : Fin T_H, |c l|)
    (b : Bool) (ρ : MState (QubitVec n)) :
    let K : Fin T_H → Matrix (QubitVec n) (QubitVec n) ℂ :=
      fun l => evalCliffordTWord (unflaggedShiftWord c P_H b l)
    let hK : ∀ l, (K l)ᴴ * K l = 1 := fun l => by
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary (unflaggedShiftWord c P_H b l))
    isoMixtureState (revShiftDist c hlam) K hK ρ = revShiftRho c P_H hlam ρ b := by
  intro K hK
  apply MState.ext_m
  change isoMixtureMat (revShiftDist c hlam) K ρ = (revShiftRho c P_H hlam ρ b).m
  unfold isoMixtureMat revShiftRho
  rw [mixMState_m]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have h1 := congrArg MState.m (unitaryConjState_pauliPiOver4_eq (c l) (P_H l) b ρ)
  simpa [K, unflaggedShiftWord, unitaryConjState_m] using h1

/-- **Unflagged `≤ 2n`-Qubit Trial-Copy Theorem 1 Reduction (`TRIAL`, `app_gradients.tex:65–77`,
    `sec_applications.tex:98–112`):**
    Runs unconditional Theorem 1 (`thm_main_pauli_fully_unconditional`) directly on `n` qubits
    (NO flag qubit!) TWICE sequentially — first on `ρ_+ = revShiftRho c P_H hlam ρ true` at
    failure `δ / 2`, then reusing the SAME `≤ 2n` qubits on `ρ_- = revShiftRho c P_H hlam ρ false`
    at failure `δ / 2`, subtracting and forming all `B_tied` tied rows:
    - Batch size **`B ≤ 2`**;
    - Peak live qubits **`≤ 2 * n`** (strictly `2n`, NOT `2 * (n + 1)`!);
    - Total copies `≤ 2 * constC * (max 1 (β L))⁴ * paperLog (2 + d₀) * paperLog (2 M / δ)`;
    - Total executed work explicitly accommodates output size `B_tied` (`+ B_tied * (2 * M + 1) + 2 * M`),
      per-copy `pauliPiOver4Word` shifts (`+ copies * (8 * n + 2)`), and per-copy classical
      term-index draws (`+ copies * (Nat.clog 2 (max 2 T_H) + 1)`);
    - Simultaneous error `≤ ε` across all `B_tied` tied rows with probability `≥ 1 - δ` on EVERY `ρ`. -/
theorem thm_trial_copy_unflagged_2n_pauli :
    ∃ (constC : ℝ) (polyDeg : ℕ) (timeConst : ℝ),
      0 < constC ∧ 0 < timeConst ∧
      ∀ {n M T_H B_tied : ℕ} (_hM : 2 ≤ M)
        (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
        (_hlam : 0 < ∑ l : Fin T_H, |c l|)
        (Q : Fin M → PauliString n)
        (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (_hβ : 1 ≤ β)
        (_hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
        {ε δ : ℝ} (_hε : 0 < ε) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
        let H : HermitianMat (QubitVec n) ℂ := h0 • 1 + ∑ l : Fin T_H, c l • pauliHerm (P_H l)
        let lamH : ℝ := ∑ l : Fin T_H, |c l|
        let L : ℝ := lamH / ε
        let d₀ : ℕ := (pauliCommMatrix Q).rank / 2
        ∃ (B : ℕ) (prot : CostedBatchProtocol (QubitVec n) (Fin B_tied → ℝ) B),
          B ≤ 2 ∧
          (∀ τ : prot.Transcript,
            (prot.transcriptCopies τ : ℝ) ≤
              2 * constC * (max 1 (β * L)) ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog (2 * (M : ℝ) / δ)) ∧
          (∀ τ : prot.Transcript, prot.transcriptPeakQubits τ ≤ 2 * n) ∧
          (∀ τ : prot.Transcript,
            (prot.transcriptWork τ : ℝ) ≤
              2 * timeConst * ((n : ℝ) + (M : ℝ) + max 1 (β * L) + paperLog (2 / δ)) ^ polyDeg +
                ((B_tied * (2 * M + 1) + 2 * M : ℕ) : ℝ) +
                (prot.transcriptCopies τ : ℝ) * ((8 * n + 2 + (Nat.clog 2 (max 2 T_H) + 1) : ℕ) : ℝ)) ∧
          ∀ (ρ : MState (QubitVec n)),
            1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
              ∀ b : Fin B_tied,
                |CostedBatchProtocol.transcriptOut τ b -
                  ∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (Q j))| ≤ ε) := by
  obtain ⟨constC, polyDeg, timeConst, hC0, hT0, hmain⟩ := thm_main_pauli_fully_unconditional
  refine ⟨constC, polyDeg, timeConst, hC0, hT0, ?_⟩
  intro n M T_H B_tied hM h0 c P_H hlam Q β_mat β hβ hβ_row ε δ hε hδ0 hδ1 H lamH L d₀
  -- Case 1: `β * L ≤ 1` — zero-copy early return (`0 ≤ 2 * n` qubits!)
  by_cases hsmall : β * L ≤ 1
  · refine ⟨0, .halt (fun _ => 0) 0 0, by omega, ?_, ?_, ?_, ?_⟩
    · intro τ
      rw [show CostedBatchProtocol.transcriptCopies τ = 0 from rfl, Nat.cast_zero]
      have := (paperLog_ge_one (2 + (d₀ : ℝ))).trans' zero_le_one
      have := (paperLog_ge_one (2 * (M : ℝ) / δ)).trans' zero_le_one
      have : (0 : ℝ) ≤ max 1 (β * L) := le_trans zero_le_one (le_max_left _ _)
      positivity
    · intro τ; rw [show CostedBatchProtocol.transcriptPeakQubits τ = 0 from rfl]; exact Nat.zero_le _
    · intro τ
      rw [show CostedBatchProtocol.transcriptWork τ = 0 from rfl,
        show CostedBatchProtocol.transcriptCopies τ = 0 from rfl,
        Nat.cast_zero, zero_mul, add_zero]
      have := (paperLog_ge_one (2 / δ)).trans' zero_le_one
      have : (0 : ℝ) ≤ max 1 (β * L) := le_trans zero_le_one (le_max_left _ _)
      positivity
    · intro ρ
      have hok : ∀ b : Fin B_tied, |(0 : ℝ) - ∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (Q j))| ≤ ε := fun b => by
        rw [zero_sub, abs_neg]
        calc |∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (Q j))|
            ≤ ∑ j : Fin M, |β_mat b j * gradDir H ρ (pauliHerm (Q j))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin M, |β_mat b j| * lamH := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (gradDir_abs_le_lamH h0 c P_H hlam ρ _
                (by rw [pauliHerm_mat]; exact l2_opNorm_unitary_le_one_core (pauliMat_unitary (Q j)))) (abs_nonneg _)
          _ = (∑ j : Fin M, |β_mat b j|) * lamH := by rw [← Finset.sum_mul]
          _ ≤ β * lamH := mul_le_mul_of_nonneg_right (hβ_row b) hlam.le
          _ = (β * L) * ε := by dsimp only [L]; field_simp [hε.ne']
          _ ≤ ε := by nlinarith
      have h1 : probEvent ((CostedBatchProtocol.halt (B := 0) (fun _ : Fin B_tied => (0 : ℝ)) 0 0).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => ∀ b : Fin B_tied,
              |CostedBatchProtocol.transcriptOut τ b - ∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (Q j))| ≤ ε) = 1 := by
        unfold probEvent; rw [Finset.filter_true_of_mem (fun τ _ => by cases τ; exact hok)]
        exact (CostedBatchProtocol.transcriptLaw _ _).normalized
      rw [h1]; linarith
  -- Case 2: `1 < β * L` — sequential unflagged runs on `ρ_+` and `ρ_-` at failure `δ / 2` each!
  push Not at hsmall
  have hmax1 : max 1 (β * L) = β * L := max_eq_right hsmall.le
  let ε_eff : ℝ := (β * L)⁻¹
  have hε0' : 0 < ε_eff := by dsimp only [ε_eff]; positivity
  have hε1' : ε_eff < 1 := by dsimp only [ε_eff]; exact inv_lt_one_of_one_lt₀ hsmall
  have hδ2_pos : 0 < δ / 2 := by positivity
  have hδ2_lt : δ / 2 < 1 / 2 := by linarith
  obtain ⟨B, rawProt, _, hB2, _, hcp_raw, hq_raw, _, hwork_raw, hacc_raw⟩ :=
    hmain n M hM Q ε_eff (δ / 2) hε0' hε1' hδ2_pos hδ2_lt
  let drawBits : ℕ := Nat.clog 2 (max 2 T_H) + 1
  let postBits : ℕ := B_tied * (2 * M + 1) + 2 * M
  let Kplus : Fin T_H → Matrix (QubitVec n) (QubitVec n) ℂ :=
    fun l => evalCliffordTWord (unflaggedShiftWord c P_H true l)
  let hKplus : ∀ l, (Kplus l)ᴴ * Kplus l = 1 := fun l => by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary (unflaggedShiftWord c P_H true l))
  let Kminus : Fin T_H → Matrix (QubitVec n) (QubitVec n) ℂ :=
    fun l => evalCliffordTWord (unflaggedShiftWord c P_H false l)
  let hKminus : ∀ l, (Kminus l)ᴴ * Kminus l = 1 := fun l => by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary (unflaggedShiftWord c P_H false l))
  let protPlus : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B :=
    costedPullbackProtocol (revShiftDist c hlam) Kplus hKplus id (8 * n + 2) drawBits 0 0 rawProt
  let protMinus : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B :=
    costedPullbackProtocol (revShiftDist c hlam) Kminus hKminus id (8 * n + 2) drawBits 0 0 rawProt
  let combine : (Fin M → ℝ) → (Fin M → ℝ) → (Fin B_tied → ℝ) := fun eP eM b =>
    ∑ j : Fin M, β_mat b j * ((lamH / 2) * (eP j - eM j))
  let prot : CostedBatchProtocol (QubitVec n) (Fin B_tied → ℝ) B :=
    costedSeqTwoRun protPlus protMinus combine postBits
  have hdivM : (M : ℝ) / (δ / 2) = 2 * (M : ℝ) / δ := by field_simp [hδ0.ne']
  have hdiv1 : 1 / (δ / 2) = 2 / δ := by field_simp [hδ0.ne']
  have hεinv : ε_eff⁻¹ = β * L := by dsimp only [ε_eff]; rw [inv_inv]
  refine ⟨B, prot, hB2, ?_, ?_, ?_, ?_⟩
  · intro τ; rw [hmax1]
    obtain ⟨τ₁, τ₂, _, hcp_s, _, _, _, _⟩ := costedSeqTwoRun_resources protMinus combine postBits protPlus τ
    obtain ⟨r₁, hc₁, _, _, _, _⟩ := costedPullbackProtocol_resources _ _ _ _ _ _ _ _ rawProt τ₁
    obtain ⟨r₂, hc₂, _, _, _, _⟩ := costedPullbackProtocol_resources _ _ _ _ _ _ _ _ rawProt τ₂
    have h1 := hcp_raw r₁
    have h2 := hcp_raw r₂
    rw [hεinv, hdivM] at h1 h2
    rw [hcp_s, hc₁, hc₂, Nat.cast_add]
    linarith
  · intro τ
    obtain ⟨τ₁, τ₂, _, _, _, _, _, hq_s⟩ := costedSeqTwoRun_resources protMinus combine postBits protPlus τ
    obtain ⟨r₁, _, _, _, _, hq₁⟩ := costedPullbackProtocol_resources _ _ _ _ _ _ _ _ rawProt τ₁
    obtain ⟨r₂, _, _, _, _, hq₂⟩ := costedPullbackProtocol_resources _ _ _ _ _ _ _ _ rawProt τ₂
    rw [hq_s, hq₁, hq₂, Nat.add_zero, Nat.add_zero]
    exact max_le (hq_raw r₁) (hq_raw r₂)
  · intro τ; rw [hmax1]
    obtain ⟨τ₁, τ₂, _, hcp_s, hg_s, ho_s, hb_s, _⟩ := costedSeqTwoRun_resources protMinus combine postBits protPlus τ
    obtain ⟨r₁, hc₁, hg₁, ho₁, hb₁, _⟩ := costedPullbackProtocol_resources _ _ _ _ _ _ _ _ rawProt τ₁
    obtain ⟨r₂, hc₂, hg₂, ho₂, hb₂, _⟩ := costedPullbackProtocol_resources _ _ _ _ _ _ _ _ rawProt τ₂
    have hw_eq : CostedBatchProtocol.transcriptWork τ =
        CostedBatchProtocol.transcriptWork r₁ + CostedBatchProtocol.transcriptWork r₂ + postBits +
          CostedBatchProtocol.transcriptCopies τ * (8 * n + 2 + drawBits) := by
      unfold CostedBatchProtocol.transcriptWork
      rw [hg_s, ho_s, hb_s, hg₁, hg₂, ho₁, ho₂, hb₁, hb₂, hcp_s, hc₁, hc₂]
      ring
    rw [hw_eq, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    have hw1 := hwork_raw r₁
    have hw2 := hwork_raw r₂
    rw [hεinv, hdiv1] at hw1 hw2
    linarith
  · intro ρ
    let ρP := revShiftRho c P_H hlam ρ true
    let ρM := revShiftRho c P_H hlam ρ false
    let E₁ : (Fin M → ℝ) → Prop := fun eP => ∀ j : Fin M, |eP j - ρP.exp_val (pauliHerm (Q j))| ≤ ε_eff
    let E₂ : (Fin M → ℝ) → Prop := fun eM => ∀ j : Fin M, |eM j - ρM.exp_val (pauliHerm (Q j))| ≤ ε_eff
    let E₃ : (Fin B_tied → ℝ) → Prop := fun out =>
      ∀ b : Fin B_tied, |out b - ∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (Q j))| ≤ ε
    classical
    have himp : ∀ eP eM, E₁ eP → E₂ eM → E₃ (combine eP eM) := by
      intro eP eM h1 h2 b
      have hdir := (direct_reverse_shift_identity h0 c P_H hlam ρ).2.2
      have hlam_ne : lamH ≠ 0 := hlam.ne'
      have hgrad_eq : ∀ j : Fin M,
          gradDir H ρ (pauliHerm (Q j)) =
            (lamH / 2) * (ρP.exp_val (pauliHerm (Q j)) - ρM.exp_val (pauliHerm (Q j))) := fun j => by
        have h := hdir (pauliHerm (Q j))
        change (1 / 2 : ℝ) * (ρP.exp_val (pauliHerm (Q j)) - ρM.exp_val (pauliHerm (Q j))) =
          gradDir H ρ (pauliHerm (Q j)) / lamH at h
        have hm := congrArg (lamH * ·) h
        have hrhs : lamH * (gradDir H ρ (pauliHerm (Q j)) / lamH) = gradDir H ρ (pauliHerm (Q j)) := by
          field_simp [hlam_ne]
        linarith
      dsimp only [combine]
      simp_rw [hgrad_eq]
      rw [← Finset.sum_sub_distrib]
      have hrew : ∀ j : Fin M,
          β_mat b j * (lamH / 2 * (eP j - eM j)) -
            β_mat b j * (lamH / 2 * (ρP.exp_val (pauliHerm (Q j)) - ρM.exp_val (pauliHerm (Q j)))) =
          β_mat b j * (lamH / 2) *
            ((eP j - ρP.exp_val (pauliHerm (Q j))) - (eM j - ρM.exp_val (pauliHerm (Q j)))) := fun _ => by ring
      simp_rw [hrew]
      have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
      calc |∑ j : Fin M, β_mat b j * (lamH / 2) *
              ((eP j - ρP.exp_val (pauliHerm (Q j))) - (eM j - ρM.exp_val (pauliHerm (Q j))))|
          ≤ ∑ j : Fin M, |β_mat b j * (lamH / 2) *
              ((eP j - ρP.exp_val (pauliHerm (Q j))) - (eM j - ρM.exp_val (pauliHerm (Q j))))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin M, |β_mat b j| * (lamH * ε_eff) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul, abs_of_pos (div_pos hlam two_pos)]
            have hdiff : |(eP j - ρP.exp_val (pauliHerm (Q j))) - (eM j - ρM.exp_val (pauliHerm (Q j)))| ≤
                2 * ε_eff := by
              have := abs_sub (eP j - ρP.exp_val (pauliHerm (Q j))) (eM j - ρM.exp_val (pauliHerm (Q j)))
              linarith [h1 j, h2 j]
            have hmul : lamH / 2 * |(eP j - ρP.exp_val (pauliHerm (Q j))) - (eM j - ρM.exp_val (pauliHerm (Q j)))| ≤
                lamH * ε_eff := by nlinarith
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
        _ = (∑ j : Fin M, |β_mat b j|) * (lamH * ε_eff) := (Finset.sum_mul _ _ _).symm
        _ ≤ β * (lamH * ε_eff) := mul_le_mul_of_nonneg_right (hβ_row b) (by positivity)
        _ = ε := by simp only [ε_eff, L]; field_simp [hβpos.ne', hlam_ne, hε.ne']
    have hP1 : 1 - δ / 2 ≤ probEvent (protPlus.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ₁ => E₁ (CostedBatchProtocol.transcriptOut τ₁)) := by
      dsimp only [protPlus]
      rw [costedPullbackProtocol_event_prob (E := E₁)]
      rw [unflaggedShift_isoMixture_eq_revShiftRho c P_H hlam true ρ]
      exact hacc_raw ρP
    have hP2 : 1 - δ / 2 ≤ probEvent (protMinus.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ₂ => E₂ (CostedBatchProtocol.transcriptOut τ₂)) := by
      dsimp only [protMinus]
      rw [costedPullbackProtocol_event_prob (E := E₂)]
      rw [unflaggedShift_isoMixture_eq_revShiftRho c P_H hlam false ρ]
      exact hacc_raw ρM
    have hmul := costedSeqTwoRun_event_prob_ge_mul protPlus protMinus combine postBits
      (AdaptiveBatchProtocol.iidSupply ρ) E₁ E₂ E₃ himp
    have hle1 : 1 - δ ≤ (1 - δ / 2) * (1 - δ / 2) := by nlinarith [sq_nonneg δ]
    have h1nn : 0 ≤ 1 - δ / 2 := by linarith
    exact hle1.trans ((mul_le_mul hP1 hP2 h1nn (le_trans h1nn hP1)).trans hmul)

/-- **Concrete `TRIAL` Regression (`n = 2`, `M = 2` nonzero columns, `B_tied = 3` distinct tied rows,
    strictly distinguishing unflagged `2n = 4` from flagged `2(n+1) = 6`):**
    Exercises `H = Z₀ I₁ + 2 I₀ Z₁`, `Q 0 = Y₀ I₁`, `Q 1 = I₀ Y₁`, `β_mat = ![![1/2, 1/2], ![1, 0], ![1/3, -2/3]]`,
    on `|++⟩ = |+⟩ ⊗ |+⟩`, verifying:
    1. Both columns are genuinely nonzero and distinct: `g₀ = -1`, `g₁ = -2`;
    2. All three tied rows are genuinely nonzero and distinct: `-3/2`, `-1`, `+1`;
    3. `thm_trial_copy_unflagged_2n_pauli` delivers an unflagged protocol with `B ≤ 2`,
       **`peakQubits ≤ 4 < 6 = 2 * (2 + 1)`** (strictly separating `2n` from `2(n+1)`!),
       explicitly charging `B_tied` post-processing ops and `(8 * 2 + 2) = 18` shift gates per copy,
       and `≥ 3/4` simultaneous accuracy `≤ 1/4` across all 3 tied rows! -/
theorem regression_TRIAL_unflagged_2n_two_cols_tied :
    let P_H : Fin 2 → PauliString 2 := ![Fin.cons .Z (Fin.cons .I Fin.elim0), Fin.cons .I (Fin.cons .Z Fin.elim0)]
    let c : Fin 2 → ℝ := ![1, 2]
    let H : HermitianMat (QubitVec 2) ℂ := (0 : ℝ) • 1 + ∑ l : Fin 2, c l • pauliHerm (P_H l)
    let Q : Fin 2 → PauliString 2 := ![Fin.cons .Y (Fin.cons .I Fin.elim0), Fin.cons .I (Fin.cons .Y Fin.elim0)]
    let β_mat : Fin 3 → Fin 2 → ℝ := ![![(1 / 2 : ℝ), 1 / 2], ![1, 0], ![1 / 3, -(2 / 3)]]
    let ketPP : Ket (QubitVec 2) :=
      ⟨fun _ => (1 / 2 : ℂ), by
        have hcard : Fintype.card (QubitVec 2) = 4 := by decide
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        norm_num⟩
    let ρ : MState (QubitVec 2) := MState.pure ketPP
    -- (1) Both columns are genuinely nonzero & distinct: `g₀ = -1`, `g₁ = -2`
    (gradDir H ρ (pauliHerm (Q 0)) = -1 ∧ gradDir H ρ (pauliHerm (Q 1)) = -2) ∧
    -- (2) All three tied rows are genuinely nonzero & distinct: `-3/2, -1, 1`
    ((∑ j : Fin 2, β_mat 0 j * gradDir H ρ (pauliHerm (Q j))) = -(3 / 2) ∧
     (∑ j : Fin 2, β_mat 1 j * gradDir H ρ (pauliHerm (Q j))) = -1 ∧
     (∑ j : Fin 2, β_mat 2 j * gradDir H ρ (pauliHerm (Q j))) = 1) ∧
    -- (3) Unflagged `≤ 2n = 4 < 6 = 2(n+1)` protocol succeeding with `≥ 3/4` at `ε = 1/4, δ = 1/4`
    (∃ (B : ℕ) (prot : CostedBatchProtocol (QubitVec 2) (Fin 3 → ℝ) B),
      B ≤ 2 ∧
      (∀ τ : prot.Transcript, prot.transcriptPeakQubits τ ≤ 4 ∧ prot.transcriptPeakQubits τ < 2 * (2 + 1)) ∧
      (3 / 4 : ℝ) ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
        ∀ b : Fin 3,
          |CostedBatchProtocol.transcriptOut τ b - ∑ j : Fin 2, β_mat b j * gradDir H ρ (pauliHerm (Q j))| ≤ 1 / 4)) := by
  intro P_H c H Q β_mat ketPP ρ
  have hsum2 : ∀ (f : QubitVec 2 → ℂ), ∑ z : QubitVec 2, f z =
      f (Fin.cons 0 (Fin.cons 0 Fin.elim0)) + f (Fin.cons 0 (Fin.cons 1 Fin.elim0)) +
      f (Fin.cons 1 (Fin.cons 0 Fin.elim0)) + f (Fin.cons 1 (Fin.cons 1 Fin.elim0)) := by
    intro f
    let e : (Qubit × Qubit) ≃ QubitVec 2 :=
      { toFun := fun p => Fin.cons p.1 (Fin.cons p.2 Fin.elim0)
        invFun := fun v => (v 0, v 1)
        left_inv := fun ⟨a, b⟩ => rfl
        right_inv := fun v => funext fun i => by fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp [e, Fin.sum_univ_two]; ring
  have hpauli2 : ∀ (p q : Pauli1) (x y : QubitVec 2),
      pauliMat (Fin.cons p (Fin.cons q Fin.elim0)) x y =
        pauli1Mat p (x 0) (y 0) * pauli1Mat q (x 1) (y 1) := fun p q x y => by
    unfold pauliMat
    rw [Matrix.of_apply, Fin.prod_univ_two]
    rfl
  have hc0 : ∀ a b : Qubit, (Fin.cons a (Fin.cons b Fin.elim0) : QubitVec 2) 0 = a := fun _ _ => rfl
  have hc1 : ∀ a b : Qubit, (Fin.cons a (Fin.cons b Fin.elim0) : QubitVec 2) 1 = b := fun _ _ => rfl
  have hmul2 : ∀ (p₁ q₁ p₂ q₂ : Pauli1) (x y : QubitVec 2),
      (pauliMat (Fin.cons p₁ (Fin.cons q₁ Fin.elim0)) *
        pauliMat (Fin.cons p₂ (Fin.cons q₂ Fin.elim0))) x y =
      (pauli1Mat p₁ * pauli1Mat p₂) (x 0) (y 0) * (pauli1Mat q₁ * pauli1Mat q₂) (x 1) (y 1) := by
    intro p₁ q₁ p₂ q₂ x y
    rw [Matrix.mul_apply, hsum2, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hpauli2, hc0, hc1]
    ring
  have hYZ : pauli1Mat .Y * pauli1Mat .Z - pauli1Mat .Z * pauli1Mat .Y = (2 * Complex.I) • pauli1Mat .X := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z] <;> ring
  have hI1 : pauli1Mat .I = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [pauli1Mat]
  -- Compute `gradDir H ρ (pauliHerm (Q 0)) = -1` and `gradDir H ρ (pauliHerm (Q 1)) = -2` directly
  have hQ0_mat : pauliMat (Q 0) * pauliMat (P_H 0) - pauliMat (P_H 0) * pauliMat (Q 0) =
      (2 * Complex.I) • pauliMat (Fin.cons .X (Fin.cons .I Fin.elim0)) := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Q, P_H, Matrix.cons_val_zero,
      hmul2, hpauli2, hI1, Matrix.one_mul]
    have h1 := congrFun₂ hYZ (x 0) (y 0)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1
    rw [← sub_mul, h1]; ring
  have hQ0_comm1 : pauliMat (Q 0) * pauliMat (P_H 1) - pauliMat (P_H 1) * pauliMat (Q 0) = 0 := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.zero_apply, Q, P_H, Matrix.cons_val_zero, Matrix.cons_val_one,
      hmul2, hI1, Matrix.one_mul, Matrix.mul_one, sub_self]
  have hQ1_comm0 : pauliMat (Q 1) * pauliMat (P_H 0) - pauliMat (P_H 0) * pauliMat (Q 1) = 0 := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.zero_apply, Q, P_H, Matrix.cons_val_zero, Matrix.cons_val_one,
      hmul2, hI1, Matrix.one_mul, Matrix.mul_one, sub_self]
  have hQ1_mat : pauliMat (Q 1) * pauliMat (P_H 1) - pauliMat (P_H 1) * pauliMat (Q 1) =
      (2 * Complex.I) • pauliMat (Fin.cons .I (Fin.cons .X Fin.elim0)) := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Q, P_H, Matrix.cons_val_one,
      Matrix.cons_val_zero, hmul2, hpauli2, hI1, Matrix.one_mul]
    have h1 := congrFun₂ hYZ (x 1) (y 1)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1
    rw [← mul_sub, h1]; ring
  have hH_mat : H.mat = pauliMat (P_H 0) + (2 : ℂ) • pauliMat (P_H 1) := by
    change ((0 : ℝ) • (1 : HermitianMat (QubitVec 2) ℂ) + ∑ l : Fin 2, c l • pauliHerm (P_H l)).mat = _
    rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Fin.sum_univ_two]
    ext x y; simp [c, pauliHerm_mat, Complex.real_smul]
  have hcomm0 : (hermCommutator (pauliHerm (Q 0)) H).mat = -(pauliMat (Fin.cons .X (Fin.cons .I Fin.elim0))) := by
    rw [hermCommutator_mat, pauliHerm_mat, hH_mat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    have hsub : pauliMat (Q 0) * pauliMat (P_H 0) + (2 : ℂ) • (pauliMat (Q 0) * pauliMat (P_H 1)) -
        (pauliMat (P_H 0) * pauliMat (Q 0) + (2 : ℂ) • (pauliMat (P_H 1) * pauliMat (Q 0))) =
        (pauliMat (Q 0) * pauliMat (P_H 0) - pauliMat (P_H 0) * pauliMat (Q 0)) +
        (2 : ℂ) • (pauliMat (Q 0) * pauliMat (P_H 1) - pauliMat (P_H 1) * pauliMat (Q 0)) := by
      ext x y; simp; ring
    rw [hsub, hQ0_mat, hQ0_comm1, smul_zero, add_zero, smul_smul]
    have hcoeff : (Complex.I / 2 : ℂ) * (2 * Complex.I) = -1 := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination hI2
    rw [hcoeff, neg_one_smul]
  have hcomm1 : (hermCommutator (pauliHerm (Q 1)) H).mat =
      (-2 : ℂ) • pauliMat (Fin.cons .I (Fin.cons .X Fin.elim0)) := by
    rw [hermCommutator_mat, pauliHerm_mat, hH_mat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    have hsub : pauliMat (Q 1) * pauliMat (P_H 0) + (2 : ℂ) • (pauliMat (Q 1) * pauliMat (P_H 1)) -
        (pauliMat (P_H 0) * pauliMat (Q 1) + (2 : ℂ) • (pauliMat (P_H 1) * pauliMat (Q 1))) =
        (pauliMat (Q 1) * pauliMat (P_H 0) - pauliMat (P_H 0) * pauliMat (Q 1)) +
        (2 : ℂ) • (pauliMat (Q 1) * pauliMat (P_H 1) - pauliMat (P_H 1) * pauliMat (Q 1)) := by
      ext x y; simp; ring
    rw [hsub, hQ1_comm0, hQ1_mat, zero_add, smul_smul, smul_smul]
    have hcoeff : (Complex.I / 2 : ℂ) * (2 : ℂ) * (2 * Complex.I) = -2 := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination 2 * hI2
    rw [hcoeff]
  have hXI_ket : pauliMat (Fin.cons .X (Fin.cons .I Fin.elim0)) *ᵥ ketPP.vec = ketPP.vec := by
    funext x
    rw [Matrix.mulVec, dotProduct, hsum2]
    simp only [hpauli2, hc0, hc1, ketPP]
    generalize hx0 : x 0 = a; generalize hx1 : x 1 = b
    fin_cases a <;> fin_cases b <;> simp [pauli1Mat, Qubit.X, Matrix.one_apply]
  have hIX_ket : pauliMat (Fin.cons .I (Fin.cons .X Fin.elim0)) *ᵥ ketPP.vec = ketPP.vec := by
    funext x
    rw [Matrix.mulVec, dotProduct, hsum2]
    simp only [hpauli2, hc0, hc1, ketPP]
    generalize hx0 : x 0 = a; generalize hx1 : x 1 = b
    fin_cases a <;> fin_cases b <;> simp [pauli1Mat, Qubit.X, Matrix.one_apply]
  have hket_self : vecInner ketPP.vec ketPP.vec = 1 := by
    unfold vecInner; rw [hsum2]; simp [ketPP]; norm_num
  have hg0 : gradDir H ρ (pauliHerm (Q 0)) = -1 := by
    unfold gradDir
    rw [pure_exp_val_eq_vecInner_re, hcomm0, Matrix.neg_mulVec, hXI_ket]
    have hneg : vecInner ketPP.vec (-ketPP.vec) = -vecInner ketPP.vec ketPP.vec := by
      unfold vecInner; simp [Finset.sum_neg_distrib]
    rw [hneg, hket_self]; simp
  have hg1 : gradDir H ρ (pauliHerm (Q 1)) = -2 := by
    unfold gradDir
    rw [pure_exp_val_eq_vecInner_re, hcomm1, Matrix.smul_mulVec, hIX_ket]
    have hsm : vecInner ketPP.vec ((-2 : ℂ) • ketPP.vec) = (-2 : ℂ) * vecInner ketPP.vec ketPP.vec := by
      unfold vecInner; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by simp; ring
    rw [hsm, hket_self]; simp
  refine ⟨⟨hg0, hg1⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_two, β_mat, hg0, hg1] <;> norm_num
  · obtain ⟨constC, polyDeg, timeConst, _, _, hthm⟩ := thm_trial_copy_unflagged_2n_pauli
    have hlam : 0 < ∑ l : Fin 2, |c l| := by simp [Fin.sum_univ_two, c]; norm_num
    have hβ_row : ∀ b : Fin 3, ∑ j : Fin 2, |β_mat b j| ≤ 1 := fun b => by
      fin_cases b <;> simp [Fin.sum_univ_two, β_mat] <;> norm_num
    obtain ⟨B, prot, hB2, _, hq2n, _, hacc⟩ :=
      hthm (n := 2) (M := 2) (T_H := 2) (B_tied := 3) (by omega) 0 c P_H hlam Q β_mat
        (β := 1) le_rfl hβ_row (ε := 1 / 4) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨B, prot, hB2, fun τ => ⟨hq2n τ, lt_of_le_of_lt (hq2n τ) (by omega)⟩, ?_⟩
    have h := hacc ρ
    have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rwa [h34] at h

end TrialUnflaggedCore

end

end WUP.ADAPTGradients
