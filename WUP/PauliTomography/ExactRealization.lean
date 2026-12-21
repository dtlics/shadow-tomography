import WUP.PauliTomography.ExactRealizationCore

/-!
# Exact Pauli Tomography Realization, Regressions R2/R3 & E.4 Variant (`WUP.PauliTomography.ExactRealization`)

Closes **Items 02, 04, 22** and **Regressions R2 & R3** for Main Theorem 1 (`compiledPauliMainCosted`)
and Proposition E.4 (`compiledPairMainCosted`) instantiated with the certified uniform finite-input
Solovay–Kitaev compiler `finiteSolovayKitaevInstance` (`WUP.Foundations.FiniteSolovayKitaev`), the
Word-RAM bit-cost model `WUP.Foundations.RAMBitModel`, and the exact controllers & Clifford+T
measurement circuits from `WUP.PauliTomography.ExactRealizationCore`:

1. **Computable Inputs & Item 22 Rules:**
   - `pauliList_R2` (`1`-qubit `[X, Z]`), `pauliList_R3` (`4`-qubit `65` distinct non-identity
     strings with `pauliList_R3 0 = ZIII`),
   - `pairFirstRepVote` (paper's first-position representative rule, `app_full_pair.tex:47`) vs.
     `pairRandSlotVote` (the randomized uniform-slot rule proved in `pairVotingLoopProto` /
     `compiledPairVotingLoopCosted`), plus `pairNextVoteCounts`.
2. **Regression R2 (`regression_R2_pauli_direct_schedule`):**
   - Derives `L = 2, M₀ = 2, d₀ = 1, a = 1/8, J = 4, K_dir = 10240, b = 3` DIRECTLY from
     `PairNoCapParams` and the actual schedules in `compiledPauliMainCosted` / `compiledPairMainCosted`,
   - Proves `(M₀ : ℝ) ≤ a⁻¹ ^ 2` (enters direct branch), `5119 / 5120` is non-dyadic and reachable
     with strictly positive probability `((1 / 2) ^ 10240) ^ 3 > 0` on `MState.uniform`,
   - Realizes the exact `b = 3` median `5119 / 5120` via `ramPauliDirectMedian` on common denominator
     `10240` with proved `RAMCost.totalOps`.
3. **Regression R3 (`regression_R3_large_pauli_schedule`):**
   - Derives `L = 65, M₀ = 65, a = 1/8, J = H = 16, ν = 4, T = 64, k = 1, m_max = 130` directly
     from `PairNoCapParams` & `pauli_countsketch_width_le_two_n`, proves `65 > 64` (large branch active),
   - Derives Main 1 `L_max = 2^6166`, `p_bits_main ≥ 6296 > 296` and E.4 `pauliS (1/8) = 2^32`,
     `t_min ≤ 2^(-35)`, `pairN (1/8) ≥ 2^100`, `C_loop ≥ 64 * 18 * 2^100 * 64`,
     `B_coin ≥ 64 * 130 * 2^32 * 2^35`, `p_bits_pair ≥ 326 > 296`,
   - Instantiates `ramSampleCDF_RAM`, `ramSampleCDF_Oracle`, and `ramUnifGridSample` at BOTH actual
     widths `p_bits_main` and `p_bits_pair` (zero `W_cap = 296` cap!),
   - Tests BOTH an active pilot (`p_pilot = 1/4`, `ramPilotActiveCheck = true`, `ramPilotMagFloor = 8`,
     `m₀ ≥ 65`) AND an empty active set (`activeMask = fun _ => false`, `m₀ = 0`, immediate `.halt`
     with `0` copies and `0` voting rounds in BOTH Main 1 and E.4).
4. **Items 02 & 04 — Finite-Record Simulation Relations & Cumulative Polynomial Work:**
   - `PauliInitSim`, `PauliDirectBranchSim`, `PauliLargeBranchSim`, `PairLargeBranchSim`,
     `PauliMainRealizationSim`, `PairMainRealizationSim`,
   - `thm_main_pauli_exact_realization` (Main Theorem 1 on `compiledPauliMainCosted finiteSolovayKitaevInstance`),
   - `prop_pair_nocap_exact_realization` (Proposition E.4 on `compiledPairMainCosted finiteSolovayKitaevInstance`,
     all `n : ℕ`, with ALL headline copy, qubit, zero-oracle, cumulative work, and accuracy bounds
     proved directly on that exact protocol).
5. **Item 22 — E.4 Repeated-Label Rule Contrast & Concrete Disagreeing-Votes Trace:**
   - `pairFirstRepVote_eq_pairRandSlotVote_of_cnt_le_one`,
   - `pair_repeated_label_disagreeing_votes_trace` (concrete `r_cnt = 2` repeated `X`, tracing BOTH
     `(some true, some false)` and `(some true, none)` through `passedSet`, `missedSet`, `roundVote`,
     and `voteCounts`),
   - `prop_pair_nocap_randomized_slot_variant`.
-/

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 0 (Computable): Concrete R2/R3 Inputs & Item 22 Repeated-Label Rules -/

section ComputablePauliRegressions

/-- Concrete R2 observable list: 1-qubit `P = (X, Z)`. -/
def pauliList_R2 : Fin 2 → PauliString 1 :=
  ![fun _ => Pauli1.X, fun _ => Pauli1.Z]

/-- Base-4 digit to single-qubit Pauli (`0 ↦ I, 1 ↦ Z, 2 ↦ X, 3 ↦ Y`). -/
def pauli1OfMod4 : ℕ → Pauli1
  | 0 => .I
  | 1 => .Z
  | 2 => .X
  | _ => .Y

/-- Inverse base-4 digit encoding (`I ↦ 0, Z ↦ 1, X ↦ 2, Y ↦ 3`). -/
def pauli1ToMod4 : Pauli1 → ℕ
  | .I => 0
  | .Z => 1
  | .X => 2
  | .Y => 3

/-- Concrete R3 observable list: `65` distinct non-identity 4-qubit Pauli strings,
    starting at `pauliList_R3 0 = ![Z, I, I, I]` (`ZIII`). -/
def pauliList_R3 (i : Fin 65) : PauliString 4 :=
  fun j => pauli1OfMod4 (((i.val + 1) / 4 ^ j.val) % 4)

/-- Paper's first-position representative rule (`app_full_pair.tex:47`, matching Main 1):
    for a label `l` with `r_cnt i > 0` positions, reads slot `0`. -/
def pairFirstRepVote {L M₀ m₀ : ℕ} (r_cnt : Fin M₀ → ℕ)
    (ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀)
    (voteSign : Fin m₀ → Option Bool) (l : Fin L) : Option Bool :=
  if hl : l.val < M₀ then
    let i : Fin M₀ := ⟨l.val, hl⟩
    if hr : 0 < r_cnt i then
      voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
    else none
  else none

/-- Proved randomized-slot rule (`pairVotingLoopProto` / `compiledPairVotingLoopCosted`):
    for a label `l` with `r_cnt i > 0` positions, reads the uniformly drawn slot `picks i`. -/
def pairRandSlotVote {L M₀ m₀ : ℕ} (r_cnt : Fin M₀ → ℕ)
    (ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀)
    (voteSign : Fin m₀ → Option Bool)
    (picks : ∀ i : Fin M₀, Fin (max 1 (r_cnt i))) (l : Fin L) : Option Bool :=
  if hl : l.val < M₀ then
    let i : Fin M₀ := ⟨l.val, hl⟩
    if hr : 0 < r_cnt i then
      let t' : Fin (r_cnt i) := ⟨(picks i).val, by have := (picks i).isLt; omega⟩
      voteSign (ePos ⟨i, t'⟩)
    else none
  else none

/-- Exact vote-count update matching `pairVotingLoopProto` and `compiledPairVotingLoopCosted`:
    increments `voteCounts i` by `1` whenever label `i` received a non-`none` vote (or is inactive/pad). -/
def pairNextVoteCounts {L M₀ : ℕ} (activeMask : Fin L → Bool)
    (voteCounts : Fin M₀ → ℕ) (roundVote : Fin L → Option Bool) : Fin M₀ → ℕ :=
  fun i =>
    voteCounts i +
      if (if hi : i.val < L then
            if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
          else true) then 1 else 0

end ComputablePauliRegressions

/-! ## Section 1: Schedule Parameter Uniqueness & Regression R2 (`regression_R2_pauli_direct_schedule`) -/

noncomputable section PauliExactRealizationProofs

private lemma pauli1ToMod4_ofMod4 {m : ℕ} (hm : m < 4) : pauli1ToMod4 (pauli1OfMod4 m) = m := by
  interval_cases m <;> rfl

/-- Exact base-4 digit reconstruction for `pauliList_R3`: recovers `i.val + 1` uniquely. -/
private lemma pauliList_R3_reconstruct (i : Fin 65) :
    ∑ j : Fin 4, pauli1ToMod4 (pauliList_R3 i j) * 4 ^ j.val = i.val + 1 := by
  have hlt : ∀ j : Fin 4, ((i.val + 1) / 4 ^ j.val) % 4 < 4 := fun _ => Nat.mod_lt _ (by norm_num)
  simp only [pauliList_R3]
  have hrew : ∀ j : Fin 4, pauli1ToMod4 (pauli1OfMod4 (((i.val + 1) / 4 ^ j.val) % 4)) * 4 ^ j.val =
      (((i.val + 1) / 4 ^ j.val) % 4) * 4 ^ j.val := fun j => by
    rw [pauli1ToMod4_ofMod4 (hlt j)]
  simp_rw [hrew]
  rw [Fin.sum_univ_four]
  have hi : i.val + 1 < 256 := by omega
  change ((i.val + 1) / 1 % 4) * 1 + ((i.val + 1) / 4 % 4) * 4 +
      ((i.val + 1) / 16 % 4) * 16 + ((i.val + 1) / 64 % 4) * 64 = i.val + 1
  omega

lemma pauliList_R3_zero_eq_ZIII :
    pauliList_R3 0 = ![Pauli1.Z, Pauli1.I, Pauli1.I, Pauli1.I] := by
  funext j; fin_cases j <;> rfl

lemma pauliList_R3_injective : Function.Injective pauliList_R3 := by
  intro i₁ i₂ h
  have h1 := pauliList_R3_reconstruct i₁
  have h2 := pauliList_R3_reconstruct i₂
  rw [h] at h1
  exact Fin.ext (by omega)

lemma pauliList_R3_ne_pauliId (i : Fin 65) : pauliList_R3 i ≠ pauliId 4 := by
  intro h
  have h1 := pauliList_R3_reconstruct i
  rw [h] at h1
  simp [pauliId, pauli1ToMod4] at h1

lemma pauliList_R3_labelSet_card :
    ((Finset.univ.image pauliList_R3).erase (pauliId 4)).card = 65 := by
  have hnot : pauliId 4 ∉ Finset.univ.image pauliList_R3 := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact pauliList_R3_ne_pauliId
  rw [Finset.erase_eq_of_notMem hnot, Finset.card_image_of_injective _ pauliList_R3_injective,
    Finset.card_univ, Fintype.card_fin]

lemma pauliList_R2_labelSet_card :
    ((Finset.univ.image pauliList_R2).erase (pauliId 1)).card = 2 := by
  have hinj : Function.Injective pauliList_R2 := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (have h0 := congrFun h 0; simp [pauliList_R2] at h0)
  have hnot : pauliId 1 ∉ Finset.univ.image pauliList_R2 := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have h0 := congrFun hi 0
    fin_cases i <;> simp [pauliList_R2, pauliId] at h0
  rw [Finset.erase_eq_of_notMem hnot, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin]

lemma pauliList_R2_commMatrix_rank :
    (pauliCommMatrix pauliList_R2).rank = 2 := by
  have hspec := ramPauliDedupMapAndRank_spec 1 2 pauliList_R2
  have hrk_eq : (ramPauliDedupMapAndRank 1 2 pauliList_R2).val.rank = 2 := by decide
  rw [← hspec.2.2.2.2.2.2.1, hrk_eq]

/-- Parameter uniqueness for `a = 1 / 8` when `ε = 1 / 2`. -/
lemma pairNoCapParams_a_eq_one_eighth {M d : ℕ} {ε : ℝ} (prm : PairNoCapParams M d ε)
    (hε : ε = 1 / 2) :
    prm.aExp = 3 ∧ prm.a = 1 / 8 := by
  have hle : (2 : ℝ) ^ (-(prm.aExp : ℤ)) ≤ (1 / 2 : ℝ) / 4 := by
    have h := prm.ha_le; rw [prm.ha_eq] at h; linarith only [h, hε]
  have hge : (1 / 2 : ℝ) / 8 < (2 : ℝ) ^ (-(prm.aExp : ℤ)) := by
    have h := prm.ha_ge; rw [prm.ha_eq] at h; linarith only [h, hε]
  have hExp : prm.aExp = 3 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (2 : ℝ) ^ (-(2 : ℤ)) ≤ (2 : ℝ) ^ (-(prm.aExp : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at h1 hle; linarith
    · have h1 : (2 : ℝ) ^ (-(prm.aExp : ℤ)) ≤ (2 : ℝ) ^ (-(4 : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at h1 hge; linarith
  refine ⟨hExp, ?_⟩
  rw [prm.ha_eq, hExp]; norm_num

/-- Parameter uniqueness for `H = 16, hExp = 2, ν = 4` whenever `1 + d ≤ 2 ^ 16`. -/
lemma pairNoCapParams_H_eq_16 {M d : ℕ} {ε : ℝ} (prm : PairNoCapParams M d ε)
    (hd : 1 + d ≤ 2 ^ 16) :
    prm.hExp = 2 ∧ prm.H = 16 ∧ prm.ν = 4 := by
  have hlog : Real.logb 2 (1 + (d : ℝ)) ≤ 16 := by
    have hle : (1 + (d : ℝ)) ≤ (2 : ℝ) ^ (16 : ℕ) := by exact_mod_cast hd
    calc Real.logb 2 (1 + (d : ℝ))
        ≤ Real.logb 2 ((2 : ℝ) ^ (16 : ℕ)) := Real.logb_le_logb_of_le one_lt_two (by positivity) hle
      _ = 16 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
  have hmax : max (16 : ℝ) (Real.logb 2 (1 + (d : ℝ))) = 16 := max_eq_left hlog
  have hhExp : prm.hExp = 2 := by
    by_contra hne
    have hgt : 2 < prm.hExp := by have := prm.hhExp_ge2; omega
    have hmin := prm.hH_min 2 hgt
    rw [hmax] at hmin; norm_num at hmin
  exact ⟨hhExp, by rw [prm.hH_eq, hhExp]; norm_num, by rw [prm.hν_eq, hhExp]; norm_num⟩

/-- Parameter uniqueness for `J = 4, jExp = 1` when `M = 2`. -/
lemma pairNoCapParams_J_eq_4 {M d : ℕ} {ε : ℝ} (prm : PairNoCapParams M d ε) (hM : M = 2) :
    prm.jExp = 1 ∧ prm.J = 4 := by
  have hM₀ : prm.M₀ = 2 := by rw [prm.hM₀_eq, hM]; rfl
  have hJ_lt := prm.hJ_lt
  rw [hM₀, prm.hJ_eq] at hJ_lt
  push_cast at hJ_lt
  have hlog3 : Real.logb 2 (2 * (2 : ℝ) + 2) < 3 := by
    have hlt : (2 * (2 : ℝ) + 2) < (2 : ℝ) ^ (3 : ℕ) := by norm_num
    have := Real.logb_lt_logb one_lt_two (by norm_num) hlt
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at this
  have h12 : ((4 ^ prm.jExp : ℕ) : ℝ) < 12 := by push_cast; linarith
  have hjExp : prm.jExp = 1 := by
    have h1 := prm.hjExp_pos
    by_contra hne
    have hge2 : 2 ≤ prm.jExp := by omega
    have h16 : (16 : ℝ) ≤ ((4 ^ prm.jExp : ℕ) : ℝ) := by
      have : 4 ^ 2 ≤ 4 ^ prm.jExp := Nat.pow_le_pow_right (by norm_num) hge2
      exact_mod_cast this
    linarith
  exact ⟨hjExp, by rw [prm.hJ_eq, hjExp]; norm_num⟩

/-- Parameter uniqueness for `J = 16, jExp = 2` when `M = 65`. -/
lemma pairNoCapParams_J_eq_16 {M d : ℕ} {ε : ℝ} (prm : PairNoCapParams M d ε) (hM : M = 65) :
    prm.jExp = 2 ∧ prm.J = 16 := by
  have hM₀ : prm.M₀ = 65 := by rw [prm.hM₀_eq, hM]; rfl
  have hJ_ge := prm.hJ_ge
  have hJ_lt := prm.hJ_lt
  rw [hM₀, prm.hJ_eq] at hJ_ge hJ_lt
  push_cast at hJ_ge hJ_lt
  have hlog_lo : (7 : ℝ) < Real.logb 2 (2 * (65 : ℝ) + 2) := by
    have hlt : (2 : ℝ) ^ (7 : ℕ) < 2 * (65 : ℝ) + 2 := by norm_num
    have := Real.logb_lt_logb one_lt_two (by positivity) hlt
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at this
  have hlog_hi : Real.logb 2 (2 * (65 : ℝ) + 2) < 8 := by
    have hlt : 2 * (65 : ℝ) + 2 < (2 : ℝ) ^ (8 : ℕ) := by norm_num
    have := Real.logb_lt_logb one_lt_two (by norm_num) hlt
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at this
  have hjExp : prm.jExp = 2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle1 : prm.jExp ≤ 1 := by omega
      have h4 : ((4 ^ prm.jExp : ℕ) : ℝ) ≤ 4 := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 4) hle1
      push_cast at h4; linarith
    · have hge3 : 3 ≤ prm.jExp := by omega
      have h64 : (64 : ℝ) ≤ ((4 ^ prm.jExp : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 4) hge3
      push_cast at h64; linarith
  exact ⟨hjExp, by rw [prm.hJ_eq, hjExp]; norm_num⟩

/-- For any non-identity Pauli string `P`, measuring `pauliPOVM P` on the maximally mixed state
    `MState.uniform` gives outcome probability `1 / 2` for both `0` and `1`. -/
lemma pauliPOVM_measure_uniform {n : ℕ} {P : PauliString n} (hP : P ≠ pauliId n) (b : Qubit) :
    ((pauliPOVM P).measure (MState.uniform (d := QubitVec n)) b : ℝ) = 1 / 2 := by
  have hcard : (Fintype.card (QubitVec n) : ℝ) = (2 : ℝ) ^ n := by
    simp [QubitVec, Fintype.card_fin]
  have hu : (MState.uniform (d := QubitVec n)).M =
      ((2 : ℝ) ^ n)⁻¹ • (1 : HermitianMat (QubitVec n) ℂ) := by
    apply Subtype.ext
    ext x y
    change (MState.uniform (d := QubitVec n)).m x y = _
    simp only [MState.uniform, MState.ofClassical, MState.m, HermitianMat.diagonal,
      ProbDistribution.uniform_def, one_div]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  have htr_P : ⟪pauliHerm P, (1 : HermitianMat (QubitVec n) ℂ)⟫ = 0 := by
    rw [HermitianMat.inner_eq_re_trace, pauliHerm_mat, HermitianMat.mat_one, mul_one,
      pauliMat_trace]
    have hne : P ≠ fun _ => Pauli1.I := hP
    simp [hne]
  have htr_1 : ⟪(1 : HermitianMat (QubitVec n) ℂ), (1 : HermitianMat (QubitVec n) ℂ)⟫ = (2 : ℝ) ^ n := by
    rw [HermitianMat.inner_eq_re_trace, HermitianMat.mat_one, mul_one, Matrix.trace_one,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_cast
  change ⟪(pauliPOVM P).mats b, (MState.uniform (d := QubitVec n)).M⟫ = 1 / 2
  rw [hu, inner_smul_right]
  have h2pos : (2 : ℝ) ^ n ≠ 0 := by positivity
  fin_cases b
  · change ((2 : ℝ) ^ n)⁻¹ * ⟪(1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) + pauliHerm P), 1⟫ = 1 / 2
    rw [inner_smul_left, inner_add_left, htr_1, htr_P, add_zero]
    simp only [conj_trivial]
    field_simp [h2pos]
  · change ((2 : ℝ) ^ n)⁻¹ * ⟪(1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) - pauliHerm P), 1⟫ = 1 / 2
    rw [inner_smul_left, inner_sub_left, htr_1, htr_P, sub_zero]
    simp only [conj_trivial]
    field_simp [h2pos]

/-- `5119 / 5120` is NOT a dyadic rational (has an odd prime factor `5` in reduced denominator `5120`). -/
lemma five_thousand_one_nineteen_not_dyadic :
    ∀ (k : ℤ) (m : ℕ), (5119 : ℝ) / 5120 ≠ (k : ℝ) / (2 : ℝ) ^ m := by
  intro k m heq
  have h2pos : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hR : (5119 : ℝ) * (2 : ℝ) ^ m = (k : ℝ) * 5120 := by
    have := (div_eq_div_iff (by norm_num : (5120 : ℝ) ≠ 0) h2pos).mp heq
    linarith
  have hZ : (5119 : ℤ) * (2 : ℤ) ^ m = k * 5120 := by exact_mod_cast hR
  have hk_nonneg : 0 ≤ k := by
    have h2Z : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
    nlinarith
  have hN : 5119 * 2 ^ m = k.toNat * 5120 := by
    rw [← Int.toNat_of_nonneg hk_nonneg] at hZ
    exact_mod_cast hZ
  have h5_dvd : 5 ∣ 5119 * 2 ^ m := ⟨k.toNat * 1024, by omega⟩
  have h5_prime : Nat.Prime 5 := by decide
  rcases h5_prime.dvd_mul.mp h5_dvd with h5119 | h2m
  · omega
  · have h5_2 : 5 ∣ 2 := h5_prime.dvd_of_dvd_pow h2m
    omega

/-- **Regression R2 (`regression_R2_pauli_direct_schedule`):**
    On 1-qubit `P = (X, Z)`, `M = 2`, `ε = 1/2`, `δ = 1/4`:
    1. Derives `L = 2`, `M₀ = 2`, `d₀ = 1`, `a = 1/8`, `J = 4`, `K_dir = 10240`, `Fδ = 3`,
       `kMed = 1`, `b = 3` directly from the ACTUAL `PairNoCapParams` / `compiledPauliMainCosted` /
       `compiledPairMainCosted` schedules, and proves `(M₀ : ℝ) ≤ a⁻¹ ^ 2` (enters the direct branch!).
    2. Exhibits the single-minus-sign shot record `res1Neg : Fin 10240 → Qubit` yielding
       non-dyadic empirical mean `5119 / 5120` with strictly positive probability
       `(1 / 2) ^ 10240 > 0` per run and `((1 / 2) ^ 10240) ^ 3 > 0` across all `b = 3` runs on
       `MState.uniform`.
    3. Realizes the exact `b = 3` coordinatewise `realMedian` (`= 5119 / 5120`) on the common
       denominator `10240` via `ramPauliDirectMedian` at width `w = 14` (`10240 < 2^14`), with
       proved `RAMCost.totalOps` bound! -/
theorem regression_R2_pauli_direct_schedule :
    let labelSet : Finset (PauliString 1) := (Finset.univ.image pauliList_R2).erase (pauliId 1)
    let L := labelSet.card
    let M₀ := max 2 L
    let d₀ := (pauliCommMatrix pauliList_R2).rank / 2
    let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
      (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2))
      (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    let K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
    let Fδ : ℕ := 1 + Nat.ceil (Real.logb 2 (1 / (1 / 4 : ℝ)))
    let kMed : ℕ := (Fδ / prm.J) / 2 + 1
    let b : ℕ := 2 * kMed + 1
    let res1Neg : Fin 10240 → Qubit := fun s => if s.val = 0 then 1 else 0
    let dedup := (ramPauliDedupMapAndRank 1 2 pauliList_R2).val
    -- (1) Exact schedule parameters from `PairNoCapParams` / `compiledPauliMainCosted` / `compiledPairMainCosted`
    L = 2 ∧ M₀ = 2 ∧ d₀ = 1 ∧ prm.a = 1 / 8 ∧ prm.J = 4 ∧
    (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2 ∧ K_dir = 10240 ∧ Fδ = 3 ∧ kMed = 1 ∧ b = 3 ∧
    -- (2) Non-dyadic reachable outcome `5119 / 5120` on `MState.uniform` across all 3 runs
    ((10240 : ℝ)⁻¹ * ∑ s : Fin 10240, (if res1Neg s = 0 then (1 : ℝ) else -1) = 5119 / 5120) ∧
    (∀ (k : ℤ) (m : ℕ), (5119 : ℝ) / 5120 ≠ (k : ℝ) / (2 : ℝ) ^ m) ∧
    ((∏ s : Fin 10240, ((pauliPOVM (pauliList_R2 0)).measure (MState.uniform (d := QubitVec 1)) (res1Neg s) : ℝ)) ^ 3 =
      ((1 / 2 : ℝ) ^ 10240) ^ 3 ∧ 0 < ((1 / 2 : ℝ) ^ 10240) ^ 3) ∧
    -- (3) Exact common-denominator Word-RAM median (`ramPauliDirectMedian`) = `realMedian` = `5119 / 5120`
    dedup.L = 2 ∧
    (let runRes : Fin 3 → Fin dedup.L → Fin 10240 → Qubit := fun _ _ => res1Neg
     (intWordToInt ((ramPauliDirectMedian 2 dedup.L 10240 1 14 dedup.revMap runRes).val 0) : ℝ) / 10240 = 5119 / 5120 ∧
     (intWordToInt ((ramPauliDirectMedian 2 dedup.L 10240 1 14 dedup.revMap runRes).val 0) : ℝ) / 10240 =
       realMedian (k := 1) (fun _ : Fin 3 => (5119 : ℝ) / 5120) ∧
     (ramPauliDirectMedian 2 dedup.L 10240 1 14 dedup.revMap runRes).cost.totalOps ≤ 5000000) := by
  intro labelSet L M₀ d₀ prm K_dir Fδ kMed b res1Neg dedup
  have hL : L = 2 := pauliList_R2_labelSet_card
  have hM₀ : M₀ = 2 := by dsimp only [M₀]; rw [hL]; rfl
  have hd₀ : d₀ = 1 := by dsimp only [d₀]; rw [pauliList_R2_commMatrix_rank]
  have ha_eq : prm.a = 1 / 8 := (pairNoCapParams_a_eq_one_eighth prm (min_self _)).2
  have hJ_eq : prm.J = 4 := (pairNoCapParams_J_eq_4 prm hM₀).2
  have hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2 := by
    rw [ha_eq]
    have hM₀R : (M₀ : ℝ) = 2 := by exact_mod_cast hM₀
    rw [hM₀R]; norm_num
  have hKdir : K_dir = 10240 := by
    dsimp only [K_dir]; rw [hJ_eq, ha_eq]
    have h40 : 40 * ((4 : ℕ) : ℝ) / (1 / 8 : ℝ) ^ 2 = ((10240 : ℕ) : ℝ) := by norm_num
    rw [h40, Nat.ceil_natCast]; norm_num
  have hFδ : Fδ = 3 := by
    dsimp only [Fδ]
    have hlog : Real.logb 2 (1 / (1 / 4 : ℝ)) = (2 : ℕ) := by
      have : (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
    rw [hlog, Nat.ceil_natCast]
  have hkMed : kMed = 1 := by dsimp only [kMed]; rw [hFδ, hJ_eq]
  have hb : b = 3 := by dsimp only [b]; rw [hkMed]
  have hmean : (10240 : ℝ)⁻¹ * ∑ s : Fin 10240, (if res1Neg s = 0 then (1 : ℝ) else -1) = 5119 / 5120 := by
    have h0 : (if res1Neg (0 : Fin 10240) = 0 then (1 : ℝ) else -1) = -1 := by
      simp [res1Neg]
    have hrest : ∑ s ∈ Finset.univ.erase (0 : Fin 10240), (if res1Neg s = 0 then (1 : ℝ) else -1) =
        ∑ _s ∈ Finset.univ.erase (0 : Fin 10240), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hne : s.val ≠ 0 := fun h => (Finset.mem_erase.mp hs).1 (Fin.ext h)
      simp only [res1Neg, hne, ↓reduceIte]
    have hsplit : ∑ s : Fin 10240, (if res1Neg s = 0 then (1 : ℝ) else -1) =
        (-1 : ℝ) + ∑ _s ∈ Finset.univ.erase (0 : Fin 10240), (1 : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 10240)), h0, hrest]
    rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  have hprob : (∏ s : Fin 10240, ((pauliPOVM (pauliList_R2 0)).measure (MState.uniform (d := QubitVec 1)) (res1Neg s) : ℝ)) ^ 3 =
      ((1 / 2 : ℝ) ^ 10240) ^ 3 := by
    have hne : pauliList_R2 0 ≠ pauliId 1 := fun h => by
      have := congrFun h 0; simp [pauliList_R2, pauliId] at this
    have hterm : ∀ s : Fin 10240,
        ((pauliPOVM (pauliList_R2 0)).measure (MState.uniform (d := QubitVec 1)) (res1Neg s) : ℝ) = 1 / 2 :=
      fun s => pauliPOVM_measure_uniform hne (res1Neg s)
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdedup_spec := ramPauliDedupMapAndRank_spec 1 2 pauliList_R2
  have hdedup_L : dedup.L = 2 := by
    have h1 : dedup.L = ((Finset.univ.image pauliList_R2).erase (pauliId 1)).card := hdedup_spec.1
    rw [h1]; exact pauliList_R2_labelSet_card
  have hrev0 : ∃ l0 : Fin dedup.L, dedup.revMap 0 = some l0 := by
    cases hrm : dedup.revMap 0 with
    | none =>
        have hId := (hdedup_spec.2.2.2.1 0).mpr hrm
        have h0 := congrFun hId 0
        simp [pauliList_R2] at h0
    | some l0 => exact ⟨l0, rfl⟩
  refine ⟨hL, hM₀, hd₀, ha_eq, hJ_eq, hsmall, hKdir, hFδ, hkMed, hb,
    hmean, five_thousand_one_nineteen_not_dyadic, ⟨hprob, by positivity⟩, hdedup_L, ?_⟩
  dsimp only
  set runRes : Fin 3 → Fin dedup.L → Fin 10240 → Qubit := fun _ _ => res1Neg
  have hmed_eq := ramPauliDirectMedian_eq_realMedian (n := 1) (M := 2) (L := dedup.L) (K_dir := 10240)
    (kMed := 1) (w := 14) (by norm_num) (by norm_num) pauliList_R2 dedup.revMap
    hdedup_spec.2.2.2.1 runRes 0
  push_cast at hmed_eq
  obtain ⟨l0, hl0⟩ := hrev0
  have hmed_eq2 : (intWordToInt ((ramPauliDirectMedian 2 dedup.L 10240 1 14 dedup.revMap runRes).val 0) : ℝ) / 10240 =
      realMedian (k := 1) (fun _ : Fin 3 => (5119 : ℝ) / 5120) := by
    rw [hmed_eq]
    congr 1; funext r; simp only [hl0, runRes]; exact hmean
  have hmed_const : realMedian (k := 1) (fun _ : Fin 3 => (5119 : ℝ) / 5120) = 5119 / 5120 := by
    have hsort : (List.ofFn (fun _ : Fin 3 => (5119 : ℝ) / 5120)).mergeSort (fun a b => decide (a ≤ b)) =
        [(5119 : ℝ) / 5120, 5119 / 5120, 5119 / 5120] := by
      have hof : List.ofFn (fun _ : Fin 3 => (5119 : ℝ) / 5120) =
          [(5119 : ℝ) / 5120, 5119 / 5120, 5119 / 5120] := rfl
      rw [hof]
      have hpw : ([(5119 : ℝ) / 5120, 5119 / 5120, 5119 / 5120]).Pairwise (fun a b => decide (a ≤ b) = true) := by simp
      exact List.mergeSort_of_pairwise hpw
    unfold realMedian
    rw [hsort]
    rfl
  have hcost := ramPauliDirectMedian_totalOps_le 2 dedup.L 10240 1 14 dedup.revMap runRes
  dsimp only at hcost
  have hclog10240 : Nat.clog 2 (max 2 10240) ≤ 14 := by
    rw [max_eq_right (by norm_num)]
    exact Nat.clog_le_of_le_pow (by norm_num)
  have hclog3 : Nat.clog 2 (max 2 (2 * 1 + 1)) ≤ 2 := by
    have : max 2 (2 * 1 + 1) = 3 := by norm_num
    rw [this]; exact Nat.clog_le_of_le_pow (by norm_num)
  have hclog2 : Nat.clog 2 (max 2 2) ≤ 1 := by
    have : max 2 2 = 2 := by norm_num
    rw [this]; exact Nat.clog_le_of_le_pow (by norm_num)
  refine ⟨by rw [hmed_eq2, hmed_const], hmed_eq2, ?_⟩
  have hm1 : max 1 (Nat.clog 2 (max 2 10240) + 1) ≤ 15 := by omega
  have hm2 : max 1 (Nat.clog 2 (max 2 2) + (14 + 2)) ≤ 17 := by omega
  have hm3 : max 1 (Nat.clog 2 (max 2 (2 * 1 + 1)) + 2 * (14 + 2)) ≤ 34 := by omega
  have hm4 : max 1 (Nat.clog 2 (max 2 2) + (Nat.clog 2 (max 2 2) + 1)) ≤ 3 := by omega
  have hm5 : max 1 (Nat.clog 2 (max 2 (2 * 1 + 1)) + (14 + 2)) ≤ 18 := by omega
  refine hcost.trans ?_
  rw [hdedup_L]
  calc (2 * 1 + 1) *
          (2 * (10240 * (max 1 (Nat.clog 2 (max 2 10240) + 1) + 4 * 14 + 1) + 16 * (14 + 2) +
            max 1 (Nat.clog 2 (max 2 2) + (14 + 2))) +
            max 1 (Nat.clog 2 (max 2 (2 * 1 + 1)) + 2 * (14 + 2))) +
        2 * (max 1 (Nat.clog 2 (max 2 2) + (Nat.clog 2 (max 2 2) + 1)) +
            (2 * 1 + 1) * (max 1 (Nat.clog 2 (max 2 (2 * 1 + 1)) + 2 * (14 + 2)) +
              max 1 (Nat.clog 2 (max 2 2) + (14 + 2)) +
              max 1 (Nat.clog 2 (max 2 (2 * 1 + 1)) + (14 + 2))) +
            ((2 * 1 + 1) ^ 2 * (10 * (14 + 2) + 2 + 2 * max 1 (Nat.clog 2 (max 2 (2 * 1 + 1)) + (14 + 2))) +
              (2 * 1 + 2) * max 1 (Nat.clog 2 (max 2 (2 * 1 + 1)) + (14 + 2))) +
            max 1 (Nat.clog 2 (max 2 2) + (14 + 2)))
      ≤ (2 * 1 + 1) * (2 * (10240 * (15 + 4 * 14 + 1) + 16 * (14 + 2) + 17) + 34) +
        2 * (3 + (2 * 1 + 1) * (34 + 17 + 18) +
             ((2 * 1 + 1) ^ 2 * (10 * (14 + 2) + 2 + 2 * 18) + (2 * 1 + 2) * 18) + 17) := by
        gcongr
    _ ≤ 5000000 := by norm_num

/-! ## Section 2: Regression R3 — Large Pauli Schedule, Uncapped CDF/Grid & Active/Empty Pilot -/

lemma pauliSlotCount_R3_eq :
    pauliSlotCount 130 1 (pauliC1 * (1 / 8 : ℝ)) = 2 ^ 6166 := by
  obtain ⟨_, m, hm_eq, hm_le, hm_min⟩ := pauliSlotCount_spec (m := 130) (k := 1) (by norm_num) (pauliC1 * (1 / 8 : ℝ))
  have hu2 : (pauliC1 * (1 / 8 : ℝ)) ^ 2 = (2 : ℝ) ^ (-38 : ℤ) := by
    unfold pauliC1; norm_num
  have h32z : 32 * pauliZeta * ((1 : ℕ) : ℝ) = (2 : ℝ) ^ (-6195 : ℤ) := by
    unfold pauliZeta
    rw [Nat.cast_one, mul_one, show (32 : ℝ) = (2 : ℝ) ^ (5 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    rfl
  have h4pow : ∀ k : ℕ, ((4 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ ((2 * k : ℕ) : ℤ) := fun k => by
    rw [zpow_natCast]; norm_cast; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hm_eq_3083 : m = 3083 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2m : 2 * m ≤ 6164 := by omega
      rw [hm_eq, hu2, h32z, h4pow m, div_le_iff₀ (by positivity)] at hm_le
      have h1 : (2 : ℝ) ^ (-6195 : ℤ) * (2 : ℝ) ^ ((2 * m : ℕ) : ℤ) ≤
          (2 : ℝ) ^ (-6195 : ℤ) * (2 : ℝ) ^ (6164 : ℤ) :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast h2m)) (by positivity)
      have h2 : (2 : ℝ) ^ (-6195 : ℤ) * (2 : ℝ) ^ (6164 : ℤ) = (2 : ℝ) ^ (-31 : ℤ) := by
        rw [← zpow_add₀ (by norm_num)]; rfl
      have h3 : (128 : ℝ) * (2 : ℝ) ^ (-38 : ℤ) = (2 : ℝ) ^ (-31 : ℤ) := by
        rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; rfl
      have h4 : (128 : ℝ) * (2 : ℝ) ^ (-38 : ℤ) < (130 : ℝ) * (2 : ℝ) ^ (-38 : ℤ) :=
        mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      push_cast at hm_le h1; linarith
    · have hmin := hm_min 3083 hgt
      rw [hu2, h32z, h4pow 3083, lt_div_iff₀ (by positivity)] at hmin
      have h1 : (2 : ℝ) ^ (-6195 : ℤ) * (2 : ℝ) ^ ((2 * 3083 : ℕ) : ℤ) = (2 : ℝ) ^ (-29 : ℤ) := by
        rw [← zpow_add₀ (by norm_num)]; norm_num
      have h2 : (130 : ℝ) * (2 : ℝ) ^ (-38 : ℤ) ≤ (2 : ℝ) ^ (9 : ℤ) * (2 : ℝ) ^ (-38 : ℤ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have h3 : (2 : ℝ) ^ (9 : ℤ) * (2 : ℝ) ^ (-38 : ℤ) = (2 : ℝ) ^ (-29 : ℤ) := by
        rw [← zpow_add₀ (by norm_num)]; rfl
      push_cast at hmin h1; linarith
  rw [hm_eq, hm_eq_3083, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]

lemma pauliS_one_eighth_eq : pauliS (1 / 8 : ℝ) = 2 ^ 32 := by
  unfold pauliS rotStep pauliR
  have h8 : (1 : ℝ) / (1 / 8 : ℝ) = (8 : ℕ) := by norm_num
  rw [h8, Nat.ceil_natCast]
  have hr : max 1 (2 ^ 18 * 8 ^ 2) = 2 ^ 24 := by norm_num
  rw [hr, div_one, Nat.ceil_natCast]
  norm_num

lemma pauliStartStrength_R3_le :
    pauliStartStrength 16 130 (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (-35 : ℤ) := by
  have h := (pauliStartStrength_spec (H := 16) (m₀ := 130) (a := 1 / 8) (by norm_num) (by norm_num) (by norm_num)).2.1
  calc pauliStartStrength 16 130 (1 / 8 : ℝ)
      ≤ pauliC1 * min ((1 / 8 : ℝ) * (2 : ℝ) ^ (-(16 : ℤ))) (1 / Real.sqrt 130) := h
    _ ≤ pauliC1 * ((1 / 8 : ℝ) * (2 : ℝ) ^ (-(16 : ℤ))) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) pauliC1_pos.le
    _ = (2 : ℝ) ^ (-35 : ℤ) := by unfold pauliC1; norm_num

lemma pairN_one_eighth_ge : 2 ^ 100 ≤ pairN (1 / 8 : ℝ) := by
  unfold pairN pairB
  rw [pauliS_one_eighth_eq]
  have hΛ : 2 ^ 36 ≤ Nat.ceil pairLambda := by
    exact_mod_cast pairLambda_ge_2_36.trans (Nat.le_ceil pairLambda)
  have hb : 2 ^ 36 * 2 ^ 32 ≤ max 1 (Nat.ceil pairLambda * 2 ^ 32) :=
    (Nat.mul_le_mul_right (2 ^ 32) hΛ).trans (le_max_right _ _)
  rw [show (100:ℕ) = 32 + (36 + 32) from rfl, pow_add, pow_add]
  exact Nat.mul_le_mul_left (2 ^ 32) hb

/-- Helper: if `2 ^ e < y`, then `e + 1 ≤ max 1 (Nat.ceil (Real.logb 2 y))`. -/
private lemma ceil_logb_ge_of_two_pow_lt {e : ℕ} {y : ℝ} (hy : (2 : ℝ) ^ e < y) :
    e + 1 ≤ max 1 (Nat.ceil (Real.logb 2 y)) := by
  refine le_trans ?_ (le_max_right 1 _)
  have hlt : (e : ℝ) < Real.logb 2 y := by
    have h := Real.logb_lt_logb one_lt_two (by positivity) hy
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
  have hceil : (e : ℝ) < (Nat.ceil (Real.logb 2 y) : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil _)
  exact Nat.succ_le_of_lt (by exact_mod_cast hceil)

/-- Empty-active-set early-halt lemma for Main 1 (`compiledPauliVotingLoopProto`):
    when `activeMask = fun _ => false`, `m₀ = 0` triggers immediate 0-copy `.halt`! -/
lemma compiledPauliVotingLoopProto_empty_active (sk : SolovayKitaevSpec)
    {n L : ℕ} (labels : Fin L → PauliString n)
    (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (k : ℕ) (hk : 1 ≤ k) (p_pilot : Fin L → ℝ)
    {α_pulse ε_cs : ℝ} (hα : 0 < α_pulse) (hε_cs : 0 < ε_cs)
    (p_bits tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ) :
    compiledPauliVotingLoopProto sk labels R hR a ha_pos ha_le ha_pow k hk
      p_pilot (fun _ => false) hα hε_cs p_bits (tLeft + 1) voteCounts =
      .halt (fun _ _ => none) := by
  have hm0 : ¬ (1 ≤ ∑ i : Fin (max 2 L),
      if hi : i.val < L then
        if (fun _ : Fin L => false) ⟨i.val, hi⟩ = true then
          pauliPositionCount (max 2 L) (fun j => ((2 : ℝ) ^ (-(2 * ((2 : ℤ) ^ R)))) ^ (voteCounts j)) i
        else 0
      else 0) := by simp
  unfold compiledPauliVotingLoopProto
  exact dite_eq_right hm0

/-- Empty-active-set early-halt lemma for Proposition E.4 (`compiledPairVotingLoopCosted`):
    when `activeMask = fun _ => false`, `m₀ = 0` triggers immediate 0-copy, 0-work `.halt`! -/
lemma compiledPairVotingLoopCosted_empty_active (sk : SolovayKitaevSpec)
    {n L : ℕ} (labels : Fin L → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (p_pilot : Fin L → ℝ)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ) :
    compiledPairVotingLoopCosted sk labels R a ha_pos ha_le ha_pow
      p_pilot (fun _ => false) hα p_bits (tLeft + 1) voteCounts =
      .halt (fun _ _ => none) 0 0 := by
  have hm0 : ¬ (1 ≤ ∑ i : Fin (max 2 L),
      if hi : i.val < L then
        if (fun _ : Fin L => false) ⟨i.val, hi⟩ = true then
          pauliPositionCount (max 2 L) (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))) ^ (voteCounts j)) i
        else 0
      else 0) := by simp
  unfold compiledPairVotingLoopCosted
  exact dite_eq_right hm0

/-- **Regression R3 (`regression_R3_large_pauli_schedule`):**
    On `n = 4`, `M = 65` distinct non-identity strings `pauliList_R3` (with `pauliList_R3 0 = ZIII`),
    `ε = 1 / 2`, `δ = 1 / 4`:
    1. Derives `L = 65, M₀ = 65, a = 1/8, J = H = 16, ν = 4, T = 64, k = 1, m_max = 130`, and
       proves `¬ ((M₀ : ℝ) ≤ a⁻¹ ^ 2)` (`65 > 64`, large branch active in BOTH Main 1 & E.4!).
    2. Derives Main 1 `L_max = 2^6166` and `6296 ≤ p_bits_main` (`> 296`), and E.4
       `pauliS (1/8) = 2^32`, `t_min ≤ 2^(-35)`, `2^100 ≤ pairN (1/8)`,
       `64 * 18 * 2^100 * 64 ≤ C_loop_pair`, `64 * 130 * 2^32 * 2^35 ≤ B_coin_pair`, and
       `326 ≤ p_bits_pair` (`> 296`) directly from the exact formulas in `compiledPauliRunCosted`
       and `compiledPairRunCosted`!
    3. Instantiates `ramSampleCDF_RAM`, `ramSampleCDF_Oracle`, and `ramUnifGridSample` at BOTH
       actual schedule widths `p_bits_main` and `p_bits_pair` (zero `W_cap = 296` cap!) with proved
       `RAMCost.totalOps` and exact sampling distributions!
    4. Tests BOTH:
       - **Active pilot:** all-zero Bell outcomes on `ZIII = pauliList_R3 0` (`p_pilot = 1/4 ≥ 1/32`)
         give `ramPilotActiveCheck = true`, `ramPilotMagFloor = 8 = Int.floor (2 * √(1/4) / (1/8))`,
         and `1 ≤ m₀` under the actual `pilotZero`-derived `activeMask` (active voting loop entered!), AND
       - **Empty active set:** `activeMask = fun _ => false` gives `m₀ = 0`, immediate `.halt`
         with `0` copies and `0` voting rounds in BOTH Main 1 (`compiledPauliVotingLoopProto`)
         and E.4 (`compiledPairVotingLoopCosted`)! -/
theorem regression_R3_large_pauli_schedule :
    let labelSet : Finset (PauliString 4) := (Finset.univ.image pauliList_R3).erase (pauliId 4)
    let L := labelSet.card
    let eL := labelSet.pauliLabelOrder
    let labels : Fin L → PauliString 4 := fun l => (eL.symm l).1
    let M₀ := max 2 L
    let d₀ := (pauliCommMatrix pauliList_R3).rank / 2
    let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
      (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2))
      (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    let a := prm.a
    let J := prm.J
    let R := prm.hExp
    let ν := prm.ν
    let T := 16 * J / ν
    let k := (pauli_countsketch_width_le_two_n (show 4 ≤ 4 by omega)).choose_spec.choose
    let m_max := 2 * M₀
    let t_min := pauliStartStrength ((2 ^ R) ^ 2) m_max a
    -- Main 1 actual schedule quantities (`CompiledRuntime.lean:2799–2815`)
    let L_max := pauliSlotCount m_max k (pauliC1 * a)
    let M_max := max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min))
    let C_loop_main : ℕ := max 1 (T * (11 * pauliN a * (2 ^ R) ^ 3))
    let D_max_main : ℝ := 64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let B_coin_main : ℝ := (pauliS a : ℝ) + (L_max : ℝ) + D_max_main +
      (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) + 2 * (L_max : ℝ) * (m_max : ℝ)
    let p_bits_main : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop_main : ℝ) * (B_coin_main + 1) * (2 : ℝ) ^ (8 * J))))
    -- E.4 actual schedule quantities (`PairCompiled.lean:2081–2090`)
    let C_loop_pair : ℕ := max 1 (T * (18 * pairN a * (2 ^ R) ^ 3))
    let B_coin_pair : ℝ := (pauliS a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
      pairVerifFieldBound a m_max t_min 1 + (m_max : ℝ) / 2
    let p_bits_pair : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop_pair : ℝ) * (B_coin_pair + 1) * (2 : ℝ) ^ (8 * J))))
    -- (1) Exact schedule parameters & large branch active
    pauliList_R3 0 = ![Pauli1.Z, Pauli1.I, Pauli1.I, Pauli1.I] ∧
    L = 65 ∧ M₀ = 65 ∧ a = 1 / 8 ∧ J = 16 ∧ prm.H = 16 ∧ ν = 4 ∧ T = 64 ∧ k = 1 ∧ m_max = 130 ∧
    ¬ ((M₀ : ℝ) ≤ a⁻¹ ^ 2) ∧
    -- (2) Main 1 & E.4 exact lower bounds exceeding legacy `W_cap = 296`
    L_max = 2 ^ 6166 ∧ 6296 ≤ p_bits_main ∧ 296 < p_bits_main ∧
    pauliS a = 2 ^ 32 ∧ t_min ≤ (2 : ℝ) ^ (-35 : ℤ) ∧ 2 ^ 100 ≤ pairN a ∧
    64 * 18 * 2 ^ 100 * 64 ≤ C_loop_pair ∧
    (64 : ℝ) * 130 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 35 ≤ B_coin_pair ∧
    326 ≤ p_bits_pair ∧ 296 < p_bits_pair ∧
    -- (3) Uncapped actual-width Word-RAM CDF & grid samplers at `p_bits_main` and `p_bits_pair`
    (∀ (D : ℕ) (hD : 0 < D) (F_main : Fin (D + 1) → BitWord (p_bits_main + 1)) (coin : BitWord p_bits_main),
      (ramSampleCDF_RAM D p_bits_main hD F_main coin).cost.totalOps ≤
        16 * Nat.clog 2 (max 2 D) * (p_bits_main + Nat.clog 2 (max 2 D) + 2) ∧
      (ramSampleCDF_Oracle D p_bits_main hD (fun j => RAMComp.pure (F_main j)) coin).cost.totalOps ≤
        Nat.clog 2 (max 2 D) * (0 + 16 * (p_bits_main + Nat.clog 2 (max 2 D) + 2)) ∧
      (ramUnifGridSample p_bits_main coin).cost.totalOps = p_bits_main) ∧
    (∀ (D : ℕ) (hD : 0 < D) (F_pair : Fin (D + 1) → BitWord (p_bits_pair + 1)) (coin : BitWord p_bits_pair),
      (ramSampleCDF_RAM D p_bits_pair hD F_pair coin).cost.totalOps ≤
        16 * Nat.clog 2 (max 2 D) * (p_bits_pair + Nat.clog 2 (max 2 D) + 2) ∧
      (ramSampleCDF_Oracle D p_bits_pair hD (fun j => RAMComp.pure (F_pair j)) coin).cost.totalOps ≤
        Nat.clog 2 (max 2 D) * (0 + 16 * (p_bits_pair + Nat.clog 2 (max 2 D) + 2)) ∧
      (ramUnifGridSample p_bits_pair coin).cost.totalOps = p_bits_pair) ∧
    -- (4a) Active pilot (`pilotZero` → on `ZIII`, `p_pilot = 1/4 ≥ 1/32`, `active = true`, `magFloor = 8`, `m₀ ≥ 1`)
    (let V_J := pauliV a J
     let w_p := Nat.clog 2 (V_J + 1)
     let pilotZero : Fin V_J → Fin 4 → Qubit × Qubit := fun _ _ => (0, 0)
     let activeMaskZero : Fin L → Bool := fun l =>
       (ramPilotActiveCheck V_J prm.aExp w_p (ramBellPilotTally V_J w_p (labels l) pilotZero).val).val
     (∃ l0 : Fin L,
       labels l0 = pauliList_R3 0 ∧
       activeMaskZero l0 = true ∧
       wordToNat (ramPilotMagFloor V_J prm.aExp w_p (prm.aExp + 1)
         (ramBellPilotTally V_J w_p (labels l0) pilotZero).val).val = 8) ∧
     1 ≤ ∑ i : Fin M₀,
       if hi : i.val < L then
         if activeMaskZero ⟨i.val, hi⟩ = true then
           pauliPositionCount M₀ (fun _ => ((2 : ℝ) ^ (-(2 * (ν : ℤ)))) ^ (0 : ℕ)) i
         else 0
       else 0) ∧
    -- (4b) Empty active set (`activeMask = fun _ => false` → `m₀ = 0`, immediate 0-copy `.halt` in BOTH Main 1 and E.4!)
    (let emptyMask : Fin L → Bool := fun _ => false
     let zeroPilot : Fin L → ℝ := fun _ => 0
     let ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
     have ha_le : a ≤ 1 / 8 := le_trans prm.ha_le (by norm_num)
     have hk1 : 1 ≤ k := (pauli_countsketch_width_le_two_n (show 4 ≤ 4 by omega)).choose_spec.choose_spec.2.1
     compiledPauliVotingLoopProto finiteSolovayKitaevInstance labels R prm.hhExp_ge2 a prm.ha_pos ha_le ha_pow
       k hk1 zeroPilot emptyMask (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) p_bits_main T (fun _ => 0) =
       .halt (fun _ _ => none) ∧
     compiledPairVotingLoopCosted finiteSolovayKitaevInstance labels R a prm.ha_pos ha_le ha_pow
       zeroPilot emptyMask (by norm_num : (0 : ℝ) < 1) p_bits_pair T (fun _ => 0) =
       .halt (fun _ _ => none) 0 0) := by
  intro labelSet L eL labels M₀ d₀ prm a J R ν T k m_max t_min L_max M_max
    C_loop_main D_max_main B_coin_main p_bits_main C_loop_pair B_coin_pair p_bits_pair
  have hL : L = 65 := pauliList_R3_labelSet_card
  have hM₀ : M₀ = 65 := by dsimp only [M₀]; rw [hL]; rfl
  have hd₀_le : 1 + d₀ ≤ 2 ^ 16 := by
    have hrank_le : (pauliCommMatrix pauliList_R3).rank ≤ 65 := by
      simpa using Matrix.rank_le_card_height (pauliCommMatrix pauliList_R3)
    dsimp only [d₀]; omega
  have ha_pair := pairNoCapParams_a_eq_one_eighth prm (min_self _)
  have haExp : prm.aExp = 3 := ha_pair.1
  have ha : a = 1 / 8 := ha_pair.2
  have hJ : J = 16 := (pairNoCapParams_J_eq_16 prm hM₀).2
  have hH_all := pairNoCapParams_H_eq_16 prm hd₀_le
  have hR : R = 2 := hH_all.1
  have hH : prm.H = 16 := hH_all.2.1
  have hν : ν = 4 := hH_all.2.2
  have hT : T = 64 := by dsimp only [T]; rw [hJ, hν]
  have hk_eq : k = 1 := by
    have hk_spec := (pauli_countsketch_width_le_two_n (show 4 ≤ 4 by omega)).choose_spec.choose_spec
    have h1 : 1 ≤ k := hk_spec.2.1
    have h4 : 4 * k ≤ 4 := hk_spec.2.2.2.1
    omega
  have hm_max : m_max = 130 := by dsimp only [m_max]; rw [hM₀]
  have hlarge : ¬ ((M₀ : ℝ) ≤ a⁻¹ ^ 2) := by
    rw [ha]
    have hM₀R : (M₀ : ℝ) = 65 := by exact_mod_cast hM₀
    rw [hM₀R]; norm_num
  have hL_max : L_max = 2 ^ 6166 := by
    dsimp only [L_max]; rw [hm_max, hk_eq, ha]; exact pauliSlotCount_R3_eq
  have ht_min_pos : 0 < t_min :=
    (pauliStartStrength_spec (Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num)))
      (by omega) prm.ha_pos).1
  have ht_min_le : t_min ≤ (2 : ℝ) ^ (-35 : ℤ) := by
    dsimp only [t_min]; rw [hR, hm_max, ha]
    have h16 : (2 ^ 2) ^ 2 = 16 := by norm_num
    rw [h16]; exact pauliStartStrength_R3_le
  have hpS : pauliS a = 2 ^ 32 := by rw [ha]; exact pauliS_one_eighth_eq
  have hpN : 2 ^ 100 ≤ pairN a := by rw [ha]; exact pairN_one_eighth_ge
  have hC_main_ge1 : (1 : ℝ) ≤ (C_loop_main : ℝ) := by exact_mod_cast le_max_left 1 _
  have hB_main_ge : ((2 ^ 6166 : ℕ) : ℝ) < B_coin_main + 1 := by
    have hD_nn : 0 ≤ D_max_main := by dsimp only [D_max_main]; positivity
    have hL_le : (L_max : ℝ) ≤ B_coin_main := by
      dsimp only [B_coin_main]
      have h1 : 0 ≤ (pauliS a : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) := by positivity
      have h3 : 0 ≤ 2 * (L_max : ℝ) * (m_max : ℝ) := by positivity
      linarith only [hD_nn, h1, h2, h3]
    rw [hL_max] at hL_le
    linarith only [hL_le]
  have hp_main_ge : 6296 ≤ p_bits_main := by
    dsimp only [p_bits_main]
    rw [hJ]
    refine ceil_logb_ge_of_two_pow_lt (e := 6295) ?_
    have hprod : (2 : ℝ) ^ 6295 = 2 * 1 * ((2 ^ 6166 : ℕ) : ℝ) * (2 : ℝ) ^ (8 * 16) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, mul_one,
        show (2 : ℝ) * (2 : ℝ) ^ 6166 = (2 : ℝ) ^ (1 + 6166) by rw [pow_add, pow_one], ← pow_add]
    rw [hprod]
    have h1a : 2 * 1 * ((2 ^ 6166 : ℕ) : ℝ) ≤ 2 * (C_loop_main : ℝ) * ((2 ^ 6166 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_main_ge1 (by norm_num)) (by positivity)
    have h1b : 2 * (C_loop_main : ℝ) * ((2 ^ 6166 : ℕ) : ℝ) < 2 * (C_loop_main : ℝ) * (B_coin_main + 1) :=
      mul_lt_mul_of_pos_left hB_main_ge (by linarith only [hC_main_ge1])
    exact mul_lt_mul_of_pos_right (lt_of_le_of_lt h1a h1b) (by positivity)
  have hC_pair_ge : 64 * 18 * 2 ^ 100 * 64 ≤ C_loop_pair := by
    dsimp only [C_loop_pair]
    refine le_trans ?_ (le_max_right 1 _)
    rw [hT, hR]
    calc 64 * 18 * 2 ^ 100 * 64 = 64 * (18 * 2 ^ 100 * (2 ^ 2) ^ 3) := by ring
      _ ≤ 64 * (18 * pairN a * (2 ^ 2) ^ 3) := by gcongr
  have hB_pair_ge : (64 : ℝ) * 130 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 35 ≤ B_coin_pair := by
    have hvf : (64 : ℝ) * 130 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 35 ≤ pairVerifFieldBound a m_max t_min 1 := by
      unfold pairVerifFieldBound
      rw [hm_max, hpS]
      have hinv : (2 : ℝ) ^ (35 : ℤ) ≤ t_min⁻¹ := by
        have h := inv_anti₀ ht_min_pos ht_min_le
        rwa [← _root_.zpow_neg, neg_neg] at h
      have hinvN : (2 : ℝ) ^ (35 : ℕ) ≤ t_min⁻¹ := by simpa using hinv
      rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
      have heq : (64 : ℝ) * 130 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 35 =
          (64 * (1 : ℝ) ^ 2 * 130 * (2 : ℝ) ^ 32) * (2 : ℝ) ^ 35 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hinvN (by positivity)
    dsimp only [B_coin_pair]
    have hnn1 : 0 ≤ (pauliS a : ℝ) := Nat.cast_nonneg _
    have hnn2 : 0 ≤ (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) := by positivity
    have hnn3 : 0 ≤ (m_max : ℝ) / 2 := by positivity
    linarith only [hvf, hnn1, hnn2, hnn3]
  have hp_pair_ge : 326 ≤ p_bits_pair := by
    dsimp only [p_bits_pair]
    rw [hJ]
    refine ceil_logb_ge_of_two_pow_lt (e := 325) ?_
    have hC_R' : (64 : ℝ) * 18 * (2 : ℝ) ^ 100 * 64 ≤ (C_loop_pair : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hC_pair_ge
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
    have hB_R' : (64 : ℝ) * 130 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 35 < B_coin_pair + 1 := by linarith only [hB_pair_ge]
    have hconst : (2 : ℝ) ^ 325 ≤
        2 * ((64 : ℝ) * 18 * (2 : ℝ) ^ 100 * 64) * ((64 : ℝ) * 130 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 35) * (2 : ℝ) ^ (8 * 16) := by
      have hpow : (2 : ℝ) ^ 325 = (2 : ℝ) ^ 30 * ((2 : ℝ) ^ 100 * ((2 : ℝ) ^ 32 * (2 : ℝ) ^ 35 * (2 : ℝ) ^ (8 * 16))) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      have hfac : 2 * ((64 : ℝ) * 18 * (2 : ℝ) ^ 100 * 64) *
          ((64 : ℝ) * 130 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 35) * (2 : ℝ) ^ (8 * 16) =
          (2 * 64 * 18 * 64 * 64 * 130 : ℝ) * ((2 : ℝ) ^ 100 * ((2 : ℝ) ^ 32 * (2 : ℝ) ^ 35 * (2 : ℝ) ^ (8 * 16))) := by
        ring
      rw [hpow, hfac]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hC_pos : (0 : ℝ) < (C_loop_pair : ℝ) := lt_of_lt_of_le (by positivity) hC_R'
    have h1a : 2 * ((64 : ℝ) * 18 * (2 : ℝ) ^ 100 * 64) * ((64 : ℝ) * 130 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 35) ≤
        2 * (C_loop_pair : ℝ) * ((64 : ℝ) * 130 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 35) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_R' (by norm_num)) (by positivity)
    have h1b : 2 * (C_loop_pair : ℝ) * ((64 : ℝ) * 130 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 35) <
        2 * (C_loop_pair : ℝ) * (B_coin_pair + 1) :=
      mul_lt_mul_of_pos_left hB_R' (by linarith only [hC_pos])
    exact lt_of_le_of_lt hconst (mul_lt_mul_of_pos_right (lt_of_le_of_lt h1a h1b) (by positivity))
  refine ⟨pauliList_R3_zero_eq_ZIII, hL, hM₀, ha, hJ, hH, hν, hT, hk_eq, hm_max, hlarge,
    hL_max, hp_main_ge, by omega, hpS, ht_min_le, hpN, hC_pair_ge, hB_pair_ge,
    hp_pair_ge, by omega, ?_, ?_, ?_, ?_⟩
  · -- (3a) Uncapped actual-width CDF/grid samplers at `p_bits_main`
    intro D hD F_main coin
    refine ⟨(ramSampleCDF_RAM_cost D p_bits_main hD F_main coin).2.2.2.2,
      ramSampleCDF_Oracle_totalOps_le D p_bits_main hD _ 0 (fun _ => le_rfl) coin,
      ramUnifGridSample_totalOps p_bits_main coin⟩
  · -- (3b) Uncapped actual-width CDF/grid samplers at `p_bits_pair`
    intro D hD F_pair coin
    refine ⟨(ramSampleCDF_RAM_cost D p_bits_pair hD F_pair coin).2.2.2.2,
      ramSampleCDF_Oracle_totalOps_le D p_bits_pair hD _ 0 (fun _ => le_rfl) coin,
      ramUnifGridSample_totalOps p_bits_pair coin⟩
  · -- (4a) Active pilot (`pilotZero` → on `ZIII`, `p_pilot = 1/4`, `active = true`, `magFloor = 8`, `m₀ ≥ 1`)
    dsimp only
    set V_J := pauliV a J
    set w_p := Nat.clog 2 (V_J + 1)
    have hVJ_pos : 1 ≤ V_J := le_max_left 1 _
    have hVJ_lt : V_J < 2 ^ w_p := lt_of_lt_of_le (Nat.lt_succ_self V_J) (Nat.le_pow_clog (by norm_num) _)
    set pilotZero : Fin V_J → Fin 4 → Qubit × Qubit := fun _ _ => (0, 0)
    have hmem0 : pauliList_R3 0 ∈ labelSet :=
      Finset.mem_erase.mpr ⟨pauliList_R3_ne_pauliId 0, Finset.mem_image_of_mem pauliList_R3 (Finset.mem_univ 0)⟩
    set l0 : Fin L := eL ⟨pauliList_R3 0, hmem0⟩
    have hl0_eq : labels l0 = pauliList_R3 0 := by
      dsimp only [labels, l0]; rw [Equiv.symm_apply_apply]
    have hbellZ : bellPauliSign (labels l0) (fun _ => (0, 0)) = 1 := by
      rw [hl0_eq, pauliList_R3_zero_eq_ZIII]
      unfold bellPauliSign
      refine Finset.prod_eq_one fun j _ => ?_
      fin_cases j <;> rfl
    have hact := ramPilotActiveCheck_eq_decide V_J prm.aExp w_p hVJ_pos hVJ_lt (labels l0) pilotZero
    have hmag := ramPilotMagFloor_eq_floor V_J prm.aExp w_p (prm.aExp + 1) hVJ_pos hVJ_lt le_rfl (labels l0) pilotZero
    dsimp only at hact hmag
    have hp_val : (V_J : ℝ)⁻¹ * ∑ s' : Fin V_J, bellPauliSign (labels l0) (pilotZero s') / 4 = 1 / 4 := by
      have hVposR : (0 : ℝ) < (V_J : ℝ) := by exact_mod_cast hVJ_pos
      simp_rw [pilotZero, hbellZ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hVposR.ne']
    rw [hp_val] at hact hmag
    have hact_true : (ramPilotActiveCheck V_J prm.aExp w_p
        (ramBellPilotTally V_J w_p (labels l0) pilotZero).val).val = true := by
      rw [hact, haExp]; norm_num
    have hmag_8 : wordToNat (ramPilotMagFloor V_J prm.aExp w_p (prm.aExp + 1)
        (ramBellPilotTally V_J w_p (labels l0) pilotZero).val).val = 8 := by
      have h8 : Int.floor (2 * Real.sqrt (1 / 4 : ℝ) / (2 : ℝ) ^ (-(prm.aExp : ℤ))) = (8 : ℤ) := by
        rw [haExp]
        have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hsqrt]
        have hval : 2 * (1 / 2 : ℝ) / (2 : ℝ) ^ (-((3 : ℕ) : ℤ)) = (8 : ℤ) := by norm_num
        rw [hval, Int.floor_intCast]
      rw [h8] at hmag
      exact Int.ofNat.inj hmag
    refine ⟨⟨l0, hl0_eq, hact_true, hmag_8⟩, ?_⟩
    set i0 : Fin M₀ := ⟨l0.val, by have := l0.isLt; omega⟩
    have hsingle : (if hi : i0.val < L then
        if (ramPilotActiveCheck V_J prm.aExp w_p (ramBellPilotTally V_J w_p (labels ⟨i0.val, hi⟩) pilotZero).val).val = true then
          pauliPositionCount M₀ (fun _ => ((2 : ℝ) ^ (-(2 * (ν : ℤ)))) ^ (0 : ℕ)) i0
        else 0
      else 0) ≥ 1 := by
      have hi0 : i0.val < L := l0.isLt
      rw [dite_eq_left hi0]
      have hfin : (⟨i0.val, hi0⟩ : Fin L) = l0 := Fin.ext rfl
      rw [hfin, ite_eq_left hact_true]
      have hsum_eq : ∑ _i : Fin M₀, (1 : ℝ) = (M₀ : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hsum_pos : (0 : ℝ) < ∑ _i : Fin M₀, (1 : ℝ) := by
        rw [hsum_eq]; exact_mod_cast (show 0 < M₀ by omega)
      have hpc := (pauliPositionCount_spec (show 1 ≤ M₀ by omega) (fun _ => (1 : ℝ))
        (fun _ => zero_le_one) hsum_pos).1 i0
      have hM₀_ne : (M₀ : ℝ) ≠ 0 := by exact_mod_cast (show M₀ ≠ 0 by omega)
      rw [hsum_eq, mul_div_cancel_right₀ _ hM₀_ne] at hpc
      have hpcN : 1 ≤ pauliPositionCount M₀ (fun _ => (1 : ℝ)) i0 := by exact_mod_cast hpc
      simpa only [pow_zero] using hpcN
    have hle_sum := Finset.single_le_sum (s := Finset.univ)
      (f := fun i : Fin M₀ =>
        if hi : i.val < L then
          if (ramPilotActiveCheck V_J prm.aExp w_p (ramBellPilotTally V_J w_p (labels ⟨i.val, hi⟩) pilotZero).val).val = true then
            pauliPositionCount M₀ (fun _ => ((2 : ℝ) ^ (-(2 * (ν : ℤ)))) ^ (0 : ℕ)) i
          else 0
        else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
    omega
  · -- (4b) Empty active set (`activeMask = fun _ => false` → immediate `.halt` in BOTH Main 1 & E.4)
    dsimp only
    have hT_succ : T = 63 + 1 := by omega
    rw [hT_succ]
    exact ⟨compiledPauliVotingLoopProto_empty_active finiteSolovayKitaevInstance labels R prm.hhExp_ge2
        a prm.ha_pos _ ⟨prm.aExp, prm.ha_eq⟩ k _ (fun _ => 0) (by norm_num) (by norm_num) p_bits_main 63 (fun _ => 0),
      compiledPairVotingLoopCosted_empty_active finiteSolovayKitaevInstance labels R
        a prm.ha_pos _ ⟨prm.aExp, prm.ha_eq⟩ (fun _ => 0) (by norm_num) p_bits_pair 63 (fun _ => 0)⟩

/-! ## Section 3: Finite-Record Simulation Relations & Cumulative Work (Items 02 & 04) -/

/-- **Initialization Simulation Relation (`PauliInitSim`, Item 02 & 04):**
    connects input list `P : Fin M → PauliString n` to the computable Word-RAM deduplication,
    ordered non-identity label list, reverse map, and `GF(2)` commutation rank
    `ramPauliDedupMapAndRank n M P`. -/
structure PauliInitSim {n M : ℕ} (P : Fin M → PauliString n) where
  res : PauliDedupResult n M
  hres_eq : res = (ramPauliDedupMapAndRank n M P).val
  initRAMOps : ℕ
  hinitRAMOps_eq : initRAMOps = (ramPauliDedupMapAndRank n M P).cost.totalOps
  labelEquiv : Fin res.L ≃ Fin ((Finset.univ.image P).erase (pauliId n)).card
  hlabels : ∀ a : Fin res.L,
    res.labels a = (((Finset.univ.image P).erase (pauliId n)).pauliLabelOrder.symm (labelEquiv a)).1
  hmapBack : ∀ (est : Fin ((Finset.univ.image P).erase (pauliId n)).card → ℝ) (i : Fin M),
    (match res.revMap i with | none => (1 : ℝ) | some a => est (labelEquiv a)) =
      (if hId : P i = pauliId n then (1 : ℝ)
       else est (((Finset.univ.image P).erase (pauliId n)).pauliLabelOrder
         ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩))
  hrank : res.rank = (pauliCommMatrix P).rank

/-- Canonical `PauliInitSim` constructor proved directly from `ramPauliDedupMapAndRank_spec`
    and `pauli_order_invariance_mapBack`. -/
def mkPauliInitSim {n M : ℕ} (P : Fin M → PauliString n) : PauliInitSim P :=
  let hord := pauli_order_invariance_mapBack n M P
  let hspec := ramPauliDedupMapAndRank_spec n M P
  { res := (ramPauliDedupMapAndRank n M P).val
    hres_eq := rfl
    initRAMOps := (ramPauliDedupMapAndRank n M P).cost.totalOps
    hinitRAMOps_eq := rfl
    labelEquiv := hord.choose
    hlabels := hord.choose_spec.1
    hmapBack := hord.choose_spec.2
    hrank := hspec.2.2.2.2.2.2.1 }

/-- **Direct-Branch Finite-Record Simulation Relation (`PauliDirectBranchSim`, Item 02, 04, R2):**
    certifies that EVERY shot of the direct branch (`M₀ ≤ a⁻¹ ^ 2`) is realized by the concrete
    `n`-qubit Clifford+T basis-change circuit `pauliBasisChangeWord` (`≤ 3 n` gates, `0` ancillas)
    + `ramPauliSupportParity` (`≤ 2 n` ops), and that ALL `b = 2 * kMed + 1` runs' direct empirical
    means and final coordinatewise `realMedian` are computed EXACTLY on common denominator `K_dir`
    by `ramPauliDirectMedian` at fitting word width `w_dir` (`K_dir < 2 ^ w_dir`), charging actual
    Clifford+T gates + `RAMCost.totalOps`! -/
structure PauliDirectBranchSim {n M : ℕ} (P : Fin M → PauliString n)
    (init : PauliInitSim P) (K_dir kMed : ℕ) where
  w_dir : ℕ
  hw_fit : K_dir < 2 ^ w_dir
  /-- Exact Clifford+T direct measurement realization on every deduplicated label. -/
  hclifford_len : ∀ a : Fin init.res.L, (pauliBasisChangeWord (init.res.labels a)).length ≤ 3 * n
  hclifford_povm : ∀ a : Fin init.res.L,
    directPauliCliffordTPOVM (init.res.labels a) = pauliPOVM (init.res.labels a)
  hclifford_law : ∀ (a : Fin init.res.L) (ρ : MState (QubitVec n)),
    probMap (fun x => (ramPauliSupportParity (init.res.labels a) x).val)
      ((directUnitaryPOVM (evalCliffordTWord (pauliBasisChangeWord (init.res.labels a)))
        (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec n))).measure ρ) =
      (pauliPOVM (init.res.labels a)).measure ρ
  /-- Exact common-denominator Word-RAM median on EVERY reachable direct-branch shot record `runRes`. -/
  hmedian_exact : ∀ (runRes : Fin (2 * kMed + 1) → Fin init.res.L → Fin K_dir → Qubit) (i : Fin M),
    (intWordToInt ((ramPauliDirectMedian M init.res.L K_dir kMed w_dir init.res.revMap runRes).val i) : ℝ) /
        (K_dir : ℝ) =
      realMedian (k := kMed) fun r : Fin (2 * kMed + 1) =>
        match init.res.revMap i with
        | none => (1 : ℝ)
        | some l => (K_dir : ℝ)⁻¹ * ∑ s : Fin K_dir, if runRes r l s = 0 then (1 : ℝ) else -1
  /-- Total Word-RAM + Clifford+T gate budget dominating EVERY reachable shot record `runRes`. -/
  directRealizedOps : ℕ
  hdirect_ops_le : ∀ (runRes : Fin (2 * kMed + 1) → Fin init.res.L → Fin K_dir → Qubit),
    (2 * kMed + 1) * init.res.L * K_dir * (3 * n + 2 * n) +
      (ramPauliDirectMedian M init.res.L K_dir kMed w_dir init.res.revMap runRes).cost.totalOps ≤
      directRealizedOps

/-- Explicit closed-form upper bound on direct-branch Clifford+T + Word-RAM operations. -/
def pauliDirectOpsBound (n M L K_dir kMed : ℕ) : ℕ :=
  let w_dir := Nat.clog 2 (K_dir + 1)
  let addrM := Nat.clog 2 (max 2 M)
  let addrL := Nat.clog 2 (max 2 L)
  let addrB := Nat.clog 2 (max 2 (2 * kMed + 1))
  let wordW := w_dir + 2
  let tallyCost := K_dir * (max 1 (Nat.clog 2 (max 2 K_dir) + 1) + 4 * w_dir + 1) + 16 * (w_dir + 2)
  let medCost := (2 * kMed + 1) ^ 2 * (10 * wordW + 2 + 2 * max 1 (addrB + wordW)) +
    (2 * kMed + 2) * max 1 (addrB + wordW)
  let ramBound :=
    (2 * kMed + 1) * (L * (tallyCost + max 1 (addrL + wordW)) + max 1 (addrB + L * wordW)) +
    M * (max 1 (addrM + (addrL + 1)) +
         (2 * kMed + 1) * (max 1 (addrB + L * wordW) + max 1 (addrL + wordW) + max 1 (addrB + wordW)) +
         medCost + max 1 (addrM + wordW))
  (2 * kMed + 1) * L * K_dir * (3 * n + 2 * n) + ramBound

/-- Canonical `PauliDirectBranchSim` constructor proved for EVERY `K_dir ≥ 1` and `kMed`. -/
def mkPauliDirectBranchSim {n M : ℕ} (P : Fin M → PauliString n)
    (init : PauliInitSim P) (K_dir kMed : ℕ) (hKpos : 1 ≤ K_dir) :
    PauliDirectBranchSim P init K_dir kMed :=
  let w_dir := Nat.clog 2 (K_dir + 1)
  have hw_fit : K_dir < 2 ^ w_dir :=
    lt_of_lt_of_le (Nat.lt_succ_self K_dir) (Nat.le_pow_clog (by norm_num) _)
  { w_dir := w_dir
    hw_fit := hw_fit
    hclifford_len := fun a => pauliBasisChangeWord_length_le (init.res.labels a)
    hclifford_povm := fun a => directPauliCliffordTPOVM_eq_pauliPOVM (init.res.labels a)
    hclifford_law := fun a ρ => directPauliCliffordT_measure_eq_pauliPOVM (init.res.labels a) ρ
    hmedian_exact := fun runRes i => by
      have hspec := ramPauliDedupMapAndRank_spec n M P
      have hnone : ∀ j, P j = pauliId n ↔ init.res.revMap j = none := by
        rw [init.hres_eq]; exact hspec.2.2.2.1
      rw [ramPauliDirectMedian_eq_realMedian hKpos hw_fit P init.res.revMap hnone runRes i]
      congr 1; funext r; cases init.res.revMap i <;> rfl
    directRealizedOps := pauliDirectOpsBound n M init.res.L K_dir kMed
    hdirect_ops_le := fun runRes =>
      Nat.add_le_add_left (ramPauliDirectMedian_totalOps_le M init.res.L K_dir kMed w_dir init.res.revMap runRes) _ }

lemma mkPauliDirectBranchSim_ops {n M : ℕ} (P : Fin M → PauliString n)
    (init : PauliInitSim P) (K_dir kMed : ℕ) (hKpos : 1 ≤ K_dir) :
    (mkPauliDirectBranchSim P init K_dir kMed hKpos).directRealizedOps =
      pauliDirectOpsBound n M init.res.L K_dir kMed := rfl

/-- **Large-Branch Finite-Record Simulation Relation (`PauliLargeBranchSim`, Items 02 & 04):**
    certifies EVERY phase, Clifford+T readout, Word-RAM controller, and reachable continuation
    of the large branch (`M₀ > a⁻¹ ^ 2`):
    1. **Clifford+T measurement, probe prep & probe/CountSketch readouts (Item 04):**
       - `bellMeasWord n` (`= 2 n` gates, `0` ancillas, `bellMeasCliffordTPOVM n = bellPOVM n`),
       - `probePlusPrepWord m` (`= m` H gates, `0` ancillas, prepares `ketPlusAll m` from `|0^m⟩`),
       - `probeYReadoutWord m` (`= 3 m` `[H, T†, T†]` gates, `0` ancillas, `probeYCliffordTPOVM = probeYPOVM`,
         realizing `compiledWeakMeasPOVM` end-to-end),
       - `countSketchBinMeasWord k_cs` (`= 10 k_cs` gates, `0` ancillas, realizing `binMeasKet` /
         `binMeasProj` / `generalSlotKraus` on `4 k_cs + n ≤ 2 n` live qubits with probe reset/reuse).
    2. **Bell pilot & inner-loop integer controllers (Items 02 & 04):**
       - `ramBellPilotTally`, `ramPilotActiveCheck` (`= decide (2 a² ≤ p_pilot)`),
         `ramPilotMagFloor` (`= Int.floor (2 √p_pilot / a)`),
       - `ramBellComparePassCheck` (`= decide (p_pos / 2 ≤ |zNew|)`, exact cross-multiplication),
       - `ramPairTerminalVoteCheck` (`= (passed, voteSign)` matching `PairCompiledCore.lean:2178–2184`),
       - `ramCountSketchVoteDecision` at `w_y` (`V_ν * L_slot < 2 ^ w_y`),
       - uncapped `ramSampleCDF_RAM` & `ramUnifGridSample` at the ACTUAL schedule width `p_bits`.
    3. **Voting majority & end-to-end `b`-run common-denominator integer median (Item 02):**
       - `ramVotingTallyAndMajority` at `w_T` (`T < 2 ^ w_T`),
       - `ramLargeBranchFinalMedian` encoding EVERY reachable large-branch single-run output
         (`1`, `0`, or `± a * Int.floor (2 √p_pilot / a)`) into `BitWord (aExp + 3)` via
         `ramLargeRunOutputWord` and computing exact coordinatewise `realMedian` via `ramIntMedian`.
    4. **Complete summed realized ops (`largeRealizedRAMOps`):** sums ALL executed `RAMComp` calls
       (pilot, `C_loop` CDF/grid samples, `C_loop * m_max` inner Bell-compare & terminal vote checks,
       Main-1 `T * m_max` CountSketch vote decisions, voting majority, end-to-end final median)
       PLUS probe prep & probe/CountSketch readout Clifford+T gates across ALL `2 * kMed + 1` runs! -/
structure PauliLargeBranchSim {n M : ℕ} (P : Fin M → PauliString n)
    (init : PauliInitSim P)
    (aExp V_J T kMed p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs : ℕ)
    (isMain1 : Bool) where
  w_pilot : ℕ
  hw_pilot_fit : V_J < 2 ^ w_pilot
  w_e : ℕ
  hw_e_fit : V_ν < 2 ^ w_e
  w_m : ℕ
  hw_m_fit : aExp + 1 ≤ w_m
  w_T : ℕ
  hw_T_fit : T < 2 ^ w_T
  w_y : ℕ
  hw_y_fit : V_ν * L_slot < 2 ^ w_y
  /-- Concrete `2n`-qubit Clifford+T Bell measurement circuit (`= 2n` gates, `0` ancillas). -/
  hbell_len : (bellMeasWord n).length = 2 * n
  hbell_povm : bellMeasCliffordTPOVM n = bellPOVM n
  hbell_law : ∀ ρ σ : MState (QubitVec n),
    (bellMeasCliffordTPOVM n).measure (ρ ⊗ᴹ σ) = (bellPOVM n).measure (ρ ⊗ᴹ σ)
  /-- Concrete Clifford+T probe `|+⟩^{⊗ m}` preparation (`m` H gates, `0` ancillas). -/
  hprobe_prep_len : ∀ m : ℕ, (probePlusPrepWord m).length = m
  hprobe_prep_pure : ∀ m : ℕ,
    mstateConj (evalCliffordTWord (probePlusPrepWord m))
      (evalCliffordTWord_mem_unitary _) (MState.pure (stdBasisKet (QubitVec m) (fun _ => 0))) =
      MState.pure (ketPlusAll m)
  /-- Concrete Clifford+T probe Y-basis readout (`3m` `[H, T†, T†]` gates, `0` ancillas). -/
  hprobeY_len : ∀ m : ℕ, (probeYReadoutWord m).length = 3 * m
  hprobeY_povm : ∀ (m : ℕ) (d : Type) [Fintype d] [DecidableEq d],
    probeYCliffordTPOVM m d = probeYPOVM m d
  hweak_meas_cliffordT : ∀ {m q : ℕ} {d : Type} [Fintype d] [DecidableEq d]
      (e : (QubitVec m × d) ≃ QubitVec q) (w : List (CliffordTGate q)) (ω : MState d),
    (compiledWeakMeasPOVM e w).measure ω =
      (probeYCliffordTPOVM m d).measure
        (mstateConj (Matrix.reindex e.symm e.symm (evalCliffordTWord w))
          (reindex_mem_unitary e (evalCliffordTWord_mem_unitary w))
          (mstateConj (evalCliffordTWord (probePlusPrepWord m))
            (evalCliffordTWord_mem_unitary _)
            (MState.pure (stdBasisKet (QubitVec m) (fun _ => 0))) ⊗ᴹ ω))
  /-- Concrete Clifford+T CountSketch bin-measurement readout (`10 k_cs` gates, `0` ancillas,
      reusing `4 k_cs` probes on `4 k_cs + n ≤ 2 n` live qubits across all `L` slots). -/
  hcs_bin_len : (countSketchBinMeasWord k_cs).length = 10 * k_cs
  hcs_bin_mats : ∀ o : QubitVec (4 * k_cs),
    ((directUnitaryPOVM (evalCliffordTWord (countSketchBinMeasWord k_cs))
      (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec (4 * k_cs)))).mats o).mat =
      binMeasProj k_cs o
  hcs_slot_kraus : ∀ (U : Matrix (QubitVec (4 * k_cs) × QubitVec n) (QubitVec (4 * k_cs) × QubitVec n) ℂ)
      (o : QubitVec (4 * k_cs)) (x y : QubitVec n),
    generalSlotKraus U o x y =
      ∑ z_p : QubitVec (4 * k_cs),
        evalCliffordTWord (countSketchBinMeasWord k_cs) o z_p *
        ∑ z_in : QubitVec (4 * k_cs),
          U (z_p, x) (z_in, y) *
          (evalCliffordTWord (probePlusPrepWord (4 * k_cs)) *ᵥ
            (stdBasisKet (QubitVec (4 * k_cs)) (fun _ => 0)).vec) z_in
  hcs_slot_born : ∀ (U : Matrix (QubitVec (4 * k_cs) × QubitVec n) (QubitVec (4 * k_cs) × QubitVec n) ℂ)
      (hU : U ∈ Matrix.unitaryGroup (QubitVec (4 * k_cs) × QubitVec n) ℂ)
      (ρ : MState (QubitVec n)) (o : QubitVec (4 * k_cs)),
    (((countSketchBinCliffordTPOVM k_cs (QubitVec n)).measure
      (mstateConj U hU
        (mstateConj (evalCliffordTWord (probePlusPrepWord (4 * k_cs)))
          (evalCliffordTWord_mem_unitary _)
          (MState.pure (stdBasisKet (QubitVec (4 * k_cs)) (fun _ => 0))) ⊗ᴹ ρ)) o : ℝ) : ℂ) =
      (generalSlotKraus U o * ρ.m * (generalSlotKraus U o)ᴴ).trace
  hcs_probe_reuse : 4 * k_cs ≤ n →
    4 * k_cs + n ≤ 2 * n ∧
    (probePlusPrepWord (4 * k_cs)).length + (countSketchBinMeasWord k_cs).length = 14 * k_cs
  /-- Exact Bell pilot activation & magnitude floor on EVERY reachable pilot outcome record. -/
  hpilot_active : ∀ (pilotOuts : Fin V_J → Fin n → Qubit × Qubit) (l : Fin init.res.L),
    (ramPilotActiveCheck V_J aExp w_pilot
      (ramBellPilotTally V_J w_pilot (init.res.labels l) pilotOuts).val).val =
    decide (2 * ((2 : ℝ) ^ (-(aExp : ℤ))) ^ 2 ≤
      (V_J : ℝ)⁻¹ * ∑ s' : Fin V_J, bellPauliSign (init.res.labels l) (pilotOuts s') / 4)
  hpilot_mag : ∀ (pilotOuts : Fin V_J → Fin n → Qubit × Qubit) (l : Fin init.res.L),
    ((wordToNat (ramPilotMagFloor V_J aExp w_pilot w_m
      (ramBellPilotTally V_J w_pilot (init.res.labels l) pilotOuts).val).val : ℕ) : ℤ) =
    Int.floor (2 * Real.sqrt ((V_J : ℝ)⁻¹ * ∑ s' : Fin V_J, bellPauliSign (init.res.labels l) (pilotOuts s') / 4) /
      (2 : ℝ) ^ (-(aExp : ℤ)))
  /-- Exact inner-loop Bell-comparison pass check (`p_pos / 2 ≤ |zNew|`, zero division/rounding). -/
  hbell_compare_pass : ∀ (V_E : ℕ) (_hVE : 1 ≤ V_E) (_hVE_le : V_E ≤ V_ν)
      (Q : PauliString n)
      (pilotOuts : Fin V_J → Fin n → Qubit × Qubit)
      (bellOuts : Fin V_E → Fin n → Qubit × Qubit),
    (ramBellComparePassCheck V_J V_E w_pilot w_e
      (ramBellPilotTally V_J w_pilot Q pilotOuts).val
      (ramBellPilotTally V_E w_e Q bellOuts).val).val =
      decide (((V_J : ℝ)⁻¹ * ∑ s' : Fin V_J, bellPauliSign Q (pilotOuts s') / 4) / 2 ≤
        |(V_E : ℝ)⁻¹ * ∑ r' : Fin V_E, bellPauliSign Q (bellOuts r') / 4|)
  /-- Exact E.4 terminal vote check (`PairCompiledCore.lean:2178–2184`, zero division/rounding). -/
  hpair_terminal_vote : ∀ (V_E : ℕ) (_hVE : 1 ≤ V_E) (_hVE_le : V_E ≤ V_ν)
      {u : ℝ} (_hu : 0 < u) (Q : PauliString n)
      (pilotOuts : Fin V_J → Fin n → Qubit × Qubit)
      (bellOuts : Fin V_E → Fin n → Qubit × Qubit)
      (trReads vReads : Fin V_E → Qubit),
    let p_pos : ℝ := (V_J : ℝ)⁻¹ * ∑ s' : Fin V_J, bellPauliSign Q (pilotOuts s') / 4
    let zNew : ℝ := (V_E : ℝ)⁻¹ * ∑ r' : Fin V_E, bellPauliSign Q (bellOuts r') / 4
    let htr_hat : ℝ := (V_E : ℝ)⁻¹ * ∑ r' : Fin V_E, WUP.WeakMeasurement.qubitSign (trReads r') / (2 * u)
    let hv_hat : ℝ := (V_E : ℝ)⁻¹ * ∑ r' : Fin V_E, WUP.WeakMeasurement.qubitSign (vReads r') / (2 * u)
    let passed : Bool := decide (p_pos / 2 ≤ |zNew| ∧ 0 < htr_hat * ((p_pos / zNew) * hv_hat))
    let res := (ramPairTerminalVoteCheck V_J V_E w_pilot w_e
      (ramBellPilotTally V_J w_pilot Q pilotOuts).val
      (ramBellPilotTally V_E w_e Q bellOuts).val
      (ramQubitReadoutTally V_E w_e trReads).val
      (ramQubitReadoutTally V_E w_e vReads).val).val
    res.1 = passed ∧ res.2 = (if passed then some (decide (0 ≤ htr_hat)) else none)
  /-- Exact CountSketch readout decision at fitting width `w_y` (Y-bins, counter bins, ties). -/
  hcs_vote : ∀ {m_act k_act : ℕ} (_hL : 1 ≤ L_slot) (w_z : ℕ) (zPN : BitWord w_z × BitWord w_z)
      {D_z : ℝ} (_hDz : 0 < D_z) (reads : Fin V_ν → Fin L_slot → SlotOutcome m_act k_act) (q : Fin m_act),
    (ramCountSketchVoteDecision V_ν L_slot w_z w_y zPN reads q).val =
      decide (0 ≤ (((wordToNat zPN.1 : ℝ) - (wordToNat zPN.2 : ℝ)) / D_z) *
        ∑ s' : Fin V_ν, hashedYOut L_slot (reads s') q)
  /-- Exact `T`-round majority vote at fitting width `w_T`. -/
  hvoting_maj : ∀ (roundVotes : Fin T → Fin init.res.L → Option Bool) (l : Fin init.res.L),
    (ramVotingTallyAndMajority init.res.L T w_T roundVotes).val l =
      decide ((Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card ≤
              (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card)
  /-- Uncapped actual-width Word-RAM CDF & dyadic-grid sampling at `p_bits`. -/
  hcdf_ram : ∀ (D : ℕ) (hD : 0 < D) (F : Fin (D + 1) → BitWord (p_bits + 1))
      (_h0 : wordToNat (F 0) = 0) (_h1 : wordToNat (F (Fin.last D)) = 2 ^ p_bits)
      (_hmono : ∀ j : Fin D, wordToNat (F j.castSucc) ≤ wordToNat (F j.succ))
      (coin : BitWord p_bits),
    (ramSampleCDF_RAM D p_bits hD F coin).cost.totalOps ≤
      16 * Nat.clog 2 (max 2 D) * (p_bits + Nat.clog 2 (max 2 D) + 2)
  hgrid_unif : ∀ (coin : BitWord p_bits),
    (ramUnifGridSample p_bits coin).cost.totalOps = p_bits ∧
    probMap (fun c => (ramUnifGridSample p_bits c).val) (ramUnifBitWordDist p_bits) =
      ramUnifFinDist (2 ^ p_bits) (Nat.two_pow_pos p_bits)
  /-- End-to-end `b`-run large-branch output word encoding (`ramLargeRunOutputWord`) into
      `ramIntMedian kMed (aExp + 3)` matching `CompiledRuntime.lean:2822–2829` & `PairCompiled.lean:2032–2041`! -/
  hfinal_median : ∀ (pilotRuns : Fin (2 * kMed + 1) → Fin V_J → Fin n → Qubit × Qubit)
      (voteRuns : Fin (2 * kMed + 1) → Fin T → Fin init.res.L → Option Bool) (i : Fin M),
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let p_pilot : Fin (2 * kMed + 1) → Fin init.res.L → ℝ := fun r l =>
      (V_J : ℝ)⁻¹ * ∑ s' : Fin V_J, bellPauliSign (init.res.labels l) (pilotRuns r s') / 4
    let activeRuns : Fin (2 * kMed + 1) → Fin init.res.L → Bool := fun r l =>
      (ramPilotActiveCheck V_J aExp w_pilot
        (ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).val).val
    let magRuns : Fin (2 * kMed + 1) → Fin init.res.L → BitWord (aExp + 1) := fun r l =>
      (ramPilotMagFloor V_J aExp w_pilot (aExp + 1)
        (ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).val).val
    let majRuns : Fin (2 * kMed + 1) → Fin init.res.L → Bool := fun r l =>
      (ramVotingTallyAndMajority init.res.L T w_T (voteRuns r)).val l
    (intWordToInt ((ramLargeBranchFinalMedian M init.res.L aExp kMed init.res.revMap
        activeRuns magRuns majRuns).val i) : ℝ) / ((2 ^ aExp : ℕ) : ℝ) =
      realMedian (k := kMed) fun r : Fin (2 * kMed + 1) =>
        match init.res.revMap i with
        | none => (1 : ℝ)
        | some l =>
            if decide (2 * a ^ 2 ≤ p_pilot r l) = false then (0 : ℝ)
            else
              let posVotes := (Finset.univ.filter fun t' : Fin T => voteRuns r t' l = some true).card
              let negVotes := (Finset.univ.filter fun t' : Fin T => voteRuns r t' l = some false).card
              (if negVotes ≤ posVotes then (1 : ℝ) else -1) *
                (a * (Int.floor (2 * Real.sqrt (p_pilot r l) / a) : ℝ))
  /-- Complete classical Word-RAM + Bell/probe/CountSketch Clifford+T budget summed over EVERY
      executed call across ALL `b = 2 * kMed + 1` runs! -/
  largeRealizedRAMOps : ℕ
  hlarge_ram_ops_le :
    ∀ (pilotRuns : Fin (2 * kMed + 1) → Fin V_J → Fin n → Qubit × Qubit)
      (voteRuns : Fin (2 * kMed + 1) → Fin T → Fin init.res.L → Option Bool)
      (cdfD : Fin (2 * kMed + 1) → Fin C_loop → ℕ)
      (hcdfD_pos : ∀ r c, 0 < cdfD r c)
      (_ : ∀ r c, cdfD r c ≤ B_coin_nat)
      (cdfF : ∀ r c, Fin (cdfD r c + 1) → BitWord (p_bits + 1))
      (cdfCoin gridCoin : Fin (2 * kMed + 1) → Fin C_loop → BitWord p_bits)
      (cmpVE : Fin (2 * kMed + 1) → Fin C_loop → ℕ)
      (_ : ∀ r c, cmpVE r c ≤ V_ν)
      (cmpP : Fin (2 * kMed + 1) → Fin C_loop → Fin m_max → PauliString n)
      (cmpPPN : Fin (2 * kMed + 1) → Fin C_loop → Fin m_max → BitWord w_pilot × BitWord w_pilot)
      (cmpBell : ∀ r c, Fin (cmpVE r c) → Fin n → Qubit × Qubit)
      (trReads vReads : ∀ r c, Fin m_max → Fin (cmpVE r c) → Qubit)
      (csZPN : Fin (2 * kMed + 1) → Fin T → Fin m_max → BitWord w_e × BitWord w_e)
      (csReads : Fin (2 * kMed + 1) → Fin T → Fin V_ν → Fin L_slot → SlotOutcome m_max k_cs),
      let activeRuns : Fin (2 * kMed + 1) → Fin init.res.L → Bool := fun r l =>
        (ramPilotActiveCheck V_J aExp w_pilot
          (ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).val).val
      let magRuns : Fin (2 * kMed + 1) → Fin init.res.L → BitWord (aExp + 1) := fun r l =>
        (ramPilotMagFloor V_J aExp w_pilot (aExp + 1)
          (ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).val).val
      let majRuns : Fin (2 * kMed + 1) → Fin init.res.L → Bool := fun r l =>
        (ramVotingTallyAndMajority init.res.L T w_T (voteRuns r)).val l
      (∑ r : Fin (2 * kMed + 1),
        (V_J * (bellMeasWord n).length +
         (∑ l : Fin init.res.L,
           ((ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).cost.totalOps +
            (ramPilotActiveCheck V_J aExp w_pilot
              (ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).val).cost.totalOps +
            (ramPilotMagFloor V_J aExp w_pilot w_m
              (ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).val).cost.totalOps)) +
         (∑ c : Fin C_loop,
           ((ramSampleCDF_RAM (cdfD r c) p_bits (hcdfD_pos r c) (cdfF r c) (cdfCoin r c)).cost.totalOps +
            (ramUnifGridSample p_bits (gridCoin r c)).cost.totalOps)) +
         (∑ c : Fin C_loop,
           ((probePlusPrepWord m_max).length + (probeYReadoutWord m_max).length +
            ∑ j : Fin m_max,
              let zTally := ramBellPilotTally (cmpVE r c) w_e (cmpP r c j) (cmpBell r c)
              let trTally := ramQubitReadoutTally (cmpVE r c) w_e (trReads r c j)
              let vTally := ramQubitReadoutTally (cmpVE r c) w_e (vReads r c j)
              zTally.cost.totalOps +
              (ramBellComparePassCheck V_J (cmpVE r c) w_pilot w_e (cmpPPN r c j) zTally.val).cost.totalOps +
              trTally.cost.totalOps + vTally.cost.totalOps +
              (ramPairTerminalVoteCheck V_J (cmpVE r c) w_pilot w_e (cmpPPN r c j)
                zTally.val trTally.val vTally.val).cost.totalOps)) +
         (if isMain1 then
            ∑ t : Fin T,
              (L_slot * ((probePlusPrepWord (4 * k_cs)).length + (countSketchBinMeasWord k_cs).length) +
               ∑ q : Fin m_max,
                 (ramCountSketchVoteDecision V_ν L_slot w_e w_y (csZPN r t q) (csReads r t) q).cost.totalOps)
          else 0) +
         (ramVotingTallyAndMajority init.res.L T w_T (voteRuns r)).cost.totalOps)) +
      (ramLargeBranchFinalMedian M init.res.L aExp kMed init.res.revMap
        activeRuns magRuns majRuns).cost.totalOps ≤
      largeRealizedRAMOps

private lemma ramBellPilotTally_totalOps_le {n : ℕ} (V_J w : ℕ)
    (P : PauliString n) (pilotOuts : Fin V_J → Fin n → Qubit × Qubit) :
    (ramBellPilotTally V_J w P pilotOuts).cost.totalOps ≤
      V_J * (max 1 (Nat.clog 2 (max 2 V_J) + 2 * n) +
        n * (2 * max 1 (Nat.clog 2 (max 2 n) + 2) + 3) + 4 * w + 1) := by
  unfold ramBellPilotTally
  refine ramUnitTallyPair_totalOps_le V_J w _
    (max 1 (Nat.clog 2 (max 2 V_J) + 2 * n) + n * (2 * max 1 (Nat.clog 2 (max 2 n) + 2) + 3))
    fun s => ?_
  rw [RAMComp.bind_cost, RAMCost.add_totalOps]
  simp only [RAMComp.ramReadFin, RAMCost.oneRead_totalOps]
  exact Nat.add_le_add le_rfl (ramBellPauliSignBit_totalOps_le P (pilotOuts s))

/-- Explicit closed-form upper bound on ALL large-branch executed Word-RAM + Clifford+T
    measurement/probe/CountSketch operations across all `2 * kMed + 1` runs. -/
def pauliLargeRAMOpsBound
    (n M L aExp V_J T kMed p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs : ℕ)
    (isMain1 : Bool) : ℕ :=
  let w_pilot := Nat.clog 2 (V_J + 1)
  let w_e := Nat.clog 2 (V_ν + 1)
  let w_m := aExp + 1
  let w_T := Nat.clog 2 (T + 1)
  let w_y := Nat.clog 2 (V_ν * L_slot + 1)
  let tallyOp := V_J * (max 1 (Nat.clog 2 (max 2 V_J) + 2 * n) +
      n * (2 * max 1 (Nat.clog 2 (max 2 n) + 2) + 3) + 4 * w_pilot + 1)
  let w_cmp := w_pilot + 2 * aExp + 4
  let actOp := 16 * w_cmp ^ 2 + 16 * w_cmp + 16 * w_pilot + 1
  let w_v := Nat.clog 2 (max 2 (V_J + 1))
  let w_s := max w_pilot (2 * aExp + 1)
  let w_t := 2 * w_s
  let w_p := max w_v (2 * w_m)
  let w_c := max (2 * w_p) w_t
  let magOp := 16 * w_s ^ 2 + 17 * w_pilot + w_m * (16 * w_m ^ 2 + 16 * w_p ^ 2 + 8 * w_c + 9 * w_m)
  let logB := Nat.clog 2 (max 2 B_coin_nat)
  let sampOp := C_loop * (16 * logB * (p_bits + logB + 2) + p_bits)
  let w_mul := max (Nat.clog 2 (max 2 (V_ν + 1)))
    (max (Nat.clog 2 (max 2 (2 * V_J + 1))) (max w_pilot w_e))
  let bellTallyE := V_ν * (max 1 (Nat.clog 2 (max 2 V_ν) + 2 * n) +
      n * (2 * max 1 (Nat.clog 2 (max 2 n) + 2) + 3) + 4 * w_e + 1)
  let qReadTallyE := V_ν * (max 1 (Nat.clog 2 (max 2 V_ν) + 1) + 4 * w_e + 1)
  let cmpOp := 32 * w_mul ^ 2 + 16 * w_mul + 16 * w_pilot + 25 * w_e + 3
  let termOp := 32 * w_mul ^ 2 + 16 * w_mul + 32 * w_pilot + 73 * w_e + 18
  let innerCheckOp := C_loop * (4 * m_max + m_max * (bellTallyE + cmpOp + 2 * qReadTallyE + termOp))
  let addrV := Nat.clog 2 (max 2 V_ν)
  let addrLS := Nat.clog 2 (max 2 L_slot)
  let addrMmax := Nat.clog 2 (max 2 m_max)
  let wBin := Nat.clog 2 (max 2 (4 * k_cs + 1))
  let slotCost := max 1 (addrMmax + wBin) + 2 * max 1 (addrMmax + 1) + max 1 (wBin + 1) + 8 * wBin + 3
  let csOneOp := V_ν * (max 1 (addrV + 1) + L_slot * (max 1 (addrLS + 1) + slotCost + 4 * w_y + 1)) +
      11 * w_e + 16 * w_y + 2
  let csOp := if isMain1 then T * (L_slot * (14 * k_cs) + m_max * csOneOp) else 0
  let addrL := Nat.clog 2 (max 2 L)
  let addrT := Nat.clog 2 (max 2 T)
  let voteOp := L * (T * (max 1 (addrT + 1) + max 1 (addrL + 2) + 4 * w_T) + 8 * w_T + max 1 (addrL + 1))
  let addrM := Nat.clog 2 (max 2 M)
  let addrB := Nat.clog 2 (max 2 (2 * kMed + 1))
  let wordW := aExp + 3
  let encOp := 2 * max 1 (addrL + 1) + max 1 (addrL + (aExp + 1)) + 34 * wordW
  let medOp := (2 * kMed + 1) ^ 2 * (10 * wordW + 2 + 2 * max 1 (addrB + wordW)) +
      (2 * kMed + 2) * max 1 (addrB + wordW)
  let finalMedOp := M * (max 1 (addrM + (addrL + 1)) + (2 * kMed + 1) * (encOp + max 1 (addrB + wordW)) +
      medOp + max 1 (addrM + wordW))
  (2 * kMed + 1) * (V_J * (2 * n) + L * (tallyOp + actOp + magOp) + sampOp + innerCheckOp + csOp + voteOp) +
    finalMedOp

/-- Canonical `PauliLargeBranchSim` constructor proved for EVERY schedule tuple. -/
def mkPauliLargeBranchSim {n M : ℕ} (P : Fin M → PauliString n)
    (init : PauliInitSim P)
    (aExp V_J T kMed p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs : ℕ)
    (hVpos : 1 ≤ V_J) (isMain1 : Bool) :
    PauliLargeBranchSim P init aExp V_J T kMed p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs isMain1 :=
  let w_pilot := Nat.clog 2 (V_J + 1)
  have hw_p : V_J < 2 ^ w_pilot :=
    lt_of_lt_of_le (Nat.lt_succ_self V_J) (Nat.le_pow_clog (by norm_num) _)
  let w_e := Nat.clog 2 (V_ν + 1)
  have hw_e : V_ν < 2 ^ w_e :=
    lt_of_lt_of_le (Nat.lt_succ_self V_ν) (Nat.le_pow_clog (by norm_num) _)
  let w_m := aExp + 1
  let w_T := Nat.clog 2 (T + 1)
  have hw_T : T < 2 ^ w_T :=
    lt_of_lt_of_le (Nat.lt_succ_self T) (Nat.le_pow_clog (by norm_num) _)
  let w_y := Nat.clog 2 (V_ν * L_slot + 1)
  have hw_y : V_ν * L_slot < 2 ^ w_y :=
    lt_of_lt_of_le (Nat.lt_succ_self (V_ν * L_slot)) (Nat.le_pow_clog (by norm_num) _)
  let L := init.res.L
  { w_pilot := w_pilot
    hw_pilot_fit := hw_p
    w_e := w_e
    hw_e_fit := hw_e
    w_m := w_m
    hw_m_fit := le_rfl
    w_T := w_T
    hw_T_fit := hw_T
    w_y := w_y
    hw_y_fit := hw_y
    hbell_len := bellMeasWord_length n
    hbell_povm := bellMeasCliffordTPOVM_eq_bellPOVM n
    hbell_law := bellMeasCliffordT_measure_eq_bellPOVM n
    hprobe_prep_len := probePlusPrepWord_length
    hprobe_prep_pure := evalCliffordTWord_probePlusPrepWord_pure
    hprobeY_len := probeYReadoutWord_length
    hprobeY_povm := probeYCliffordTPOVM_eq_probeYPOVM
    hweak_meas_cliffordT := fun e w ω => compiledWeakMeasPOVM_eq_cliffordT_prep_readout e w ω
    hcs_bin_len := countSketchBinMeasWord_length k_cs
    hcs_bin_mats := countSketchBinCliffordTPOVM_mats_eq_binMeasProj k_cs
    hcs_slot_kraus := generalSlotKraus_eq_cliffordT_prep_readout
    hcs_slot_born := generalSlotKraus_born_eq_cliffordT
    hcs_probe_reuse := countSketch_probe_reuse_liveQubits_le
    hpilot_active := fun pilotOuts l =>
      ramPilotActiveCheck_eq_decide V_J aExp w_pilot hVpos hw_p (init.res.labels l) pilotOuts
    hpilot_mag := fun pilotOuts l =>
      ramPilotMagFloor_eq_floor V_J aExp w_pilot w_m hVpos hw_p le_rfl (init.res.labels l) pilotOuts
    hbell_compare_pass := fun V_E hVE hVE_le Q pilotOuts bellOuts =>
      ramBellComparePassCheck_eq_decide V_J V_E w_pilot w_e hVpos hVE hw_p (lt_of_le_of_lt hVE_le hw_e)
        Q pilotOuts bellOuts
    hpair_terminal_vote := fun V_E hVE hVE_le {_} hu Q pilotOuts bellOuts trReads vReads =>
      ramPairTerminalVoteCheck_eq_decide V_J V_E w_pilot w_e hVpos hVE hw_p (lt_of_le_of_lt hVE_le hw_e)
        hu Q pilotOuts bellOuts trReads vReads
    hcs_vote := fun {_ _} hL w_z zPN {_} hDz reads q =>
      ramCountSketchVoteDecision_eq_decide V_ν L_slot w_z w_y hL hw_y zPN hDz reads q
    hvoting_maj := fun roundVotes l => ramVotingTallyAndMajority_val L T w_T hw_T roundVotes l
    hcdf_ram := fun D hD F _ _ _ coin => (ramSampleCDF_RAM_cost D p_bits hD F coin).2.2.2.2
    hgrid_unif := fun coin => ⟨ramUnifGridSample_totalOps p_bits coin, ramUnifGridSample_probMap_eq p_bits⟩
    hfinal_median := fun pilotRuns voteRuns i => by
      have h := ramLargeBranchFinalMedian_eq_realMedian (aExp := aExp) hVpos hw_p hw_T
        init.res.labels init.res.revMap pilotRuns voteRuns i
      dsimp only at h ⊢
      exact h.trans (congrArg (realMedian (k := kMed)) (funext fun r => by
        cases init.res.revMap i with
        | none => rfl
        | some l => dsimp only))
    largeRealizedRAMOps := pauliLargeRAMOpsBound n M init.res.L aExp V_J T kMed p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs isMain1
    hlarge_ram_ops_le := fun pilotRuns voteRuns cdfD hcdfD_pos hcdfD_le cdfF cdfCoin gridCoin
        cmpVE hcmpVE_le cmpP cmpPPN cmpBell trReads vReads csZPN csReads => by
      let tallyOp := V_J * (max 1 (Nat.clog 2 (max 2 V_J) + 2 * n) +
          n * (2 * max 1 (Nat.clog 2 (max 2 n) + 2) + 3) + 4 * w_pilot + 1)
      let w_cmp := w_pilot + 2 * aExp + 4
      let actOp := 16 * w_cmp ^ 2 + 16 * w_cmp + 16 * w_pilot + 1
      let w_v := Nat.clog 2 (max 2 (V_J + 1))
      let w_s := max w_pilot (2 * aExp + 1)
      let w_t := 2 * w_s
      let w_p := max w_v (2 * w_m)
      let w_c := max (2 * w_p) w_t
      let magOp := 16 * w_s ^ 2 + 17 * w_pilot + w_m * (16 * w_m ^ 2 + 16 * w_p ^ 2 + 8 * w_c + 9 * w_m)
      let logB := Nat.clog 2 (max 2 B_coin_nat)
      let sampOp := C_loop * (16 * logB * (p_bits + logB + 2) + p_bits)
      let w_mul := max (Nat.clog 2 (max 2 (V_ν + 1)))
        (max (Nat.clog 2 (max 2 (2 * V_J + 1))) (max w_pilot w_e))
      let bellTallyE := V_ν * (max 1 (Nat.clog 2 (max 2 V_ν) + 2 * n) +
          n * (2 * max 1 (Nat.clog 2 (max 2 n) + 2) + 3) + 4 * w_e + 1)
      let qReadTallyE := V_ν * (max 1 (Nat.clog 2 (max 2 V_ν) + 1) + 4 * w_e + 1)
      let cmpOp := 32 * w_mul ^ 2 + 16 * w_mul + 16 * w_pilot + 25 * w_e + 3
      let termOp := 32 * w_mul ^ 2 + 16 * w_mul + 32 * w_pilot + 73 * w_e + 18
      let innerCheckOp := C_loop * (4 * m_max + m_max * (bellTallyE + cmpOp + 2 * qReadTallyE + termOp))
      let addrV := Nat.clog 2 (max 2 V_ν)
      let addrLS := Nat.clog 2 (max 2 L_slot)
      let addrMmax := Nat.clog 2 (max 2 m_max)
      let wBin := Nat.clog 2 (max 2 (4 * k_cs + 1))
      let slotCost := max 1 (addrMmax + wBin) + 2 * max 1 (addrMmax + 1) + max 1 (wBin + 1) + 8 * wBin + 3
      let csOneOp := V_ν * (max 1 (addrV + 1) + L_slot * (max 1 (addrLS + 1) + slotCost + 4 * w_y + 1)) +
          11 * w_e + 16 * w_y + 2
      let csOp := if isMain1 then T * (L_slot * (14 * k_cs) + m_max * csOneOp) else 0
      let addrL := Nat.clog 2 (max 2 L)
      let addrT := Nat.clog 2 (max 2 T)
      let voteOp := L * (T * (max 1 (addrT + 1) + max 1 (addrL + 2) + 4 * w_T) + 8 * w_T + max 1 (addrL + 1))
      let addrM := Nat.clog 2 (max 2 M)
      let addrB := Nat.clog 2 (max 2 (2 * kMed + 1))
      let wordW := aExp + 3
      let encOp := 2 * max 1 (addrL + 1) + max 1 (addrL + (aExp + 1)) + 34 * wordW
      let medOp := (2 * kMed + 1) ^ 2 * (10 * wordW + 2 + 2 * max 1 (addrB + wordW)) +
          (2 * kMed + 2) * max 1 (addrB + wordW)
      let finalMedOp := M * (max 1 (addrM + (addrL + 1)) + (2 * kMed + 1) * (encOp + max 1 (addrB + wordW)) +
          medOp + max 1 (addrM + wordW))
      have hrun : ∀ r : Fin (2 * kMed + 1),
          V_J * (bellMeasWord n).length +
          (∑ l : Fin L,
            ((ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).cost.totalOps +
             (ramPilotActiveCheck V_J aExp w_pilot
               (ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).val).cost.totalOps +
             (ramPilotMagFloor V_J aExp w_pilot w_m
               (ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).val).cost.totalOps)) +
          (∑ c : Fin C_loop,
            ((ramSampleCDF_RAM (cdfD r c) p_bits (hcdfD_pos r c) (cdfF r c) (cdfCoin r c)).cost.totalOps +
             (ramUnifGridSample p_bits (gridCoin r c)).cost.totalOps)) +
          (∑ c : Fin C_loop,
            ((probePlusPrepWord m_max).length + (probeYReadoutWord m_max).length +
             ∑ j : Fin m_max,
               let zTally := ramBellPilotTally (cmpVE r c) w_e (cmpP r c j) (cmpBell r c)
               let trTally := ramQubitReadoutTally (cmpVE r c) w_e (trReads r c j)
               let vTally := ramQubitReadoutTally (cmpVE r c) w_e (vReads r c j)
               zTally.cost.totalOps +
               (ramBellComparePassCheck V_J (cmpVE r c) w_pilot w_e (cmpPPN r c j) zTally.val).cost.totalOps +
               trTally.cost.totalOps + vTally.cost.totalOps +
               (ramPairTerminalVoteCheck V_J (cmpVE r c) w_pilot w_e (cmpPPN r c j)
                 zTally.val trTally.val vTally.val).cost.totalOps)) +
          (if isMain1 then
             ∑ t : Fin T,
               (L_slot * ((probePlusPrepWord (4 * k_cs)).length + (countSketchBinMeasWord k_cs).length) +
                ∑ q : Fin m_max,
                  (ramCountSketchVoteDecision V_ν L_slot w_e w_y (csZPN r t q) (csReads r t) q).cost.totalOps)
           else 0) +
          (ramVotingTallyAndMajority L T w_T (voteRuns r)).cost.totalOps ≤
          V_J * (2 * n) + L * (tallyOp + actOp + magOp) + sampOp + innerCheckOp + csOp + voteOp := fun r => by
        have hbell_eq : V_J * (bellMeasWord n).length = V_J * (2 * n) := by rw [bellMeasWord_length]
        have hsumL : ∑ l : Fin L,
            ((ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).cost.totalOps +
             (ramPilotActiveCheck V_J aExp w_pilot
               (ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).val).cost.totalOps +
             (ramPilotMagFloor V_J aExp w_pilot w_m
               (ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).val).cost.totalOps) ≤
            L * (tallyOp + actOp + magOp) := by
          calc _ ≤ ∑ _l : Fin L, (tallyOp + actOp + magOp) := Finset.sum_le_sum fun l _ => by
                have h1 := ramBellPilotTally_totalOps_le V_J w_pilot (init.res.labels l) (pilotRuns r)
                have h2 := ramPilotActiveCheck_totalOps_le V_J aExp w_pilot
                  (ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).val
                have h3 := ramPilotMagFloor_totalOps_le V_J aExp w_pilot w_m
                  (ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).val
                exact Nat.add_le_add (Nat.add_le_add h1 h2) h3
            _ = _ := by simp
        have hsamp : ∑ c : Fin C_loop,
            ((ramSampleCDF_RAM (cdfD r c) p_bits (hcdfD_pos r c) (cdfF r c) (cdfCoin r c)).cost.totalOps +
             (ramUnifGridSample p_bits (gridCoin r c)).cost.totalOps) ≤ sampOp := by
          calc _ ≤ ∑ _c : Fin C_loop, (16 * logB * (p_bits + logB + 2) + p_bits) := Finset.sum_le_sum fun c _ => by
                have h1 := (ramSampleCDF_RAM_cost (cdfD r c) p_bits (hcdfD_pos r c) (cdfF r c) (cdfCoin r c)).2.2.2.2
                have h2 := ramUnifGridSample_totalOps p_bits (gridCoin r c)
                have hlog : Nat.clog 2 (max 2 (cdfD r c)) ≤ logB :=
                  Nat.clog_mono_right 2 (max_le_max_left 2 (hcdfD_le r c))
                have h1' : 16 * Nat.clog 2 (max 2 (cdfD r c)) * (p_bits + Nat.clog 2 (max 2 (cdfD r c)) + 2) ≤
                    16 * logB * (p_bits + logB + 2) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 16 hlog) (by omega)
                omega
            _ = sampOp := by simp [sampOp]
        have hinner : ∑ c : Fin C_loop,
            ((probePlusPrepWord m_max).length + (probeYReadoutWord m_max).length +
             ∑ j : Fin m_max,
               let zTally := ramBellPilotTally (cmpVE r c) w_e (cmpP r c j) (cmpBell r c)
               let trTally := ramQubitReadoutTally (cmpVE r c) w_e (trReads r c j)
               let vTally := ramQubitReadoutTally (cmpVE r c) w_e (vReads r c j)
               zTally.cost.totalOps +
               (ramBellComparePassCheck V_J (cmpVE r c) w_pilot w_e (cmpPPN r c j) zTally.val).cost.totalOps +
               trTally.cost.totalOps + vTally.cost.totalOps +
               (ramPairTerminalVoteCheck V_J (cmpVE r c) w_pilot w_e (cmpPPN r c j)
                 zTally.val trTally.val vTally.val).cost.totalOps) ≤ innerCheckOp := by
          calc _ ≤ ∑ _c : Fin C_loop, (4 * m_max + m_max * (bellTallyE + cmpOp + 2 * qReadTallyE + termOp)) :=
              Finset.sum_le_sum fun c _ => by
                have hVE := hcmpVE_le r c
                have hcl1 : Nat.clog 2 (max 2 (cmpVE r c)) ≤ Nat.clog 2 (max 2 V_ν) :=
                  Nat.clog_mono_right 2 (max_le_max_left 2 hVE)
                have hcl2 : Nat.clog 2 (max 2 (cmpVE r c + 1)) ≤ Nat.clog 2 (max 2 (V_ν + 1)) :=
                  Nat.clog_mono_right 2 (max_le_max_left 2 (Nat.add_le_add_right hVE 1))
                have hwm : max (Nat.clog 2 (max 2 (cmpVE r c + 1)))
                    (max (Nat.clog 2 (max 2 (2 * V_J + 1))) (max w_pilot w_e)) ≤ w_mul :=
                  max_le_max_right _ hcl2
                have hpr : (probePlusPrepWord m_max).length + (probeYReadoutWord m_max).length = 4 * m_max := by
                  rw [probePlusPrepWord_length, probeYReadoutWord_length]; omega
                rw [hpr]
                refine Nat.add_le_add le_rfl ?_
                calc _ ≤ ∑ _j : Fin m_max, (bellTallyE + cmpOp + 2 * qReadTallyE + termOp) :=
                    Finset.sum_le_sum fun j _ => by
                      have hz := ramBellPilotTally_totalOps_le (cmpVE r c) w_e (cmpP r c j) (cmpBell r c)
                      have hz' : (ramBellPilotTally (cmpVE r c) w_e (cmpP r c j) (cmpBell r c)).cost.totalOps ≤ bellTallyE :=
                        hz.trans (Nat.mul_le_mul hVE (by
                          have hm : max 1 (Nat.clog 2 (max 2 (cmpVE r c)) + 2 * n) ≤
                              max 1 (Nat.clog 2 (max 2 V_ν) + 2 * n) :=
                            max_le_max_left 1 (Nat.add_le_add_right hcl1 _)
                          omega))
                      have htr := ramQubitReadoutTally_totalOps_le (cmpVE r c) w_e (trReads r c j)
                      have htr' : (ramQubitReadoutTally (cmpVE r c) w_e (trReads r c j)).cost.totalOps ≤ qReadTallyE :=
                        htr.trans (Nat.mul_le_mul hVE (by
                          have hm : max 1 (Nat.clog 2 (max 2 (cmpVE r c)) + 1) ≤
                              max 1 (Nat.clog 2 (max 2 V_ν) + 1) :=
                            max_le_max_left 1 (Nat.add_le_add_right hcl1 1)
                          omega))
                      have hv := ramQubitReadoutTally_totalOps_le (cmpVE r c) w_e (vReads r c j)
                      have hv' : (ramQubitReadoutTally (cmpVE r c) w_e (vReads r c j)).cost.totalOps ≤ qReadTallyE :=
                        hv.trans (Nat.mul_le_mul hVE (by
                          have hm : max 1 (Nat.clog 2 (max 2 (cmpVE r c)) + 1) ≤
                              max 1 (Nat.clog 2 (max 2 V_ν) + 1) :=
                            max_le_max_left 1 (Nat.add_le_add_right hcl1 1)
                          omega))
                      let zTally := ramBellPilotTally (cmpVE r c) w_e (cmpP r c j) (cmpBell r c)
                      let trTally := ramQubitReadoutTally (cmpVE r c) w_e (trReads r c j)
                      let vTally := ramQubitReadoutTally (cmpVE r c) w_e (vReads r c j)
                      have hcmp := ramBellComparePassCheck_totalOps_le V_J (cmpVE r c) w_pilot w_e (cmpPPN r c j) zTally.val
                      have hcmp' : (ramBellComparePassCheck V_J (cmpVE r c) w_pilot w_e (cmpPPN r c j) zTally.val).cost.totalOps ≤ cmpOp := by
                        have hsq : (max (Nat.clog 2 (max 2 (cmpVE r c + 1)))
                            (max (Nat.clog 2 (max 2 (2 * V_J + 1))) (max w_pilot w_e))) ^ 2 ≤ w_mul ^ 2 :=
                          Nat.pow_le_pow_left hwm 2
                        dsimp only [cmpOp] at *; omega
                      have hterm := ramPairTerminalVoteCheck_totalOps_le V_J (cmpVE r c) w_pilot w_e (cmpPPN r c j) zTally.val trTally.val vTally.val
                      have hterm' : (ramPairTerminalVoteCheck V_J (cmpVE r c) w_pilot w_e (cmpPPN r c j) zTally.val trTally.val vTally.val).cost.totalOps ≤ termOp := by
                        have hsq : (max (Nat.clog 2 (max 2 (cmpVE r c + 1)))
                            (max (Nat.clog 2 (max 2 (2 * V_J + 1))) (max w_pilot w_e))) ^ 2 ≤ w_mul ^ 2 :=
                          Nat.pow_le_pow_left hwm 2
                        dsimp only [termOp] at *; omega
                      change zTally.cost.totalOps +
                        (ramBellComparePassCheck V_J (cmpVE r c) w_pilot w_e (cmpPPN r c j) zTally.val).cost.totalOps +
                        trTally.cost.totalOps + vTally.cost.totalOps +
                        (ramPairTerminalVoteCheck V_J (cmpVE r c) w_pilot w_e (cmpPPN r c j) zTally.val trTally.val vTally.val).cost.totalOps ≤ _
                      change zTally.cost.totalOps ≤ bellTallyE at hz'
                      change trTally.cost.totalOps ≤ qReadTallyE at htr'
                      change vTally.cost.totalOps ≤ qReadTallyE at hv'
                      omega
                  _ = _ := by simp
            _ = innerCheckOp := by simp [innerCheckOp]
        have hcs : (if isMain1 then
             ∑ t : Fin T,
               (L_slot * ((probePlusPrepWord (4 * k_cs)).length + (countSketchBinMeasWord k_cs).length) +
                ∑ q : Fin m_max,
                  (ramCountSketchVoteDecision V_ν L_slot w_e w_y (csZPN r t q) (csReads r t) q).cost.totalOps)
           else 0) ≤ csOp := by
          dsimp only [csOp]
          split_ifs
          · calc _ ≤ ∑ _t : Fin T, (L_slot * (14 * k_cs) + m_max * csOneOp) := Finset.sum_le_sum fun t _ => by
                  have hpr : (probePlusPrepWord (4 * k_cs)).length + (countSketchBinMeasWord k_cs).length = 14 * k_cs := by
                    rw [probePlusPrepWord_length, countSketchBinMeasWord_length]; omega
                  rw [hpr]
                  refine Nat.add_le_add le_rfl ?_
                  calc _ ≤ ∑ _q : Fin m_max, csOneOp := Finset.sum_le_sum fun q _ =>
                        ramCountSketchVoteDecision_totalOps_le V_ν L_slot w_e w_y (csZPN r t q) (csReads r t) q
                    _ = _ := by simp
              _ = _ := by simp
          · exact le_rfl
        have hv : (ramVotingTallyAndMajority L T w_T (voteRuns r)).cost.totalOps ≤ voteOp :=
          ramVotingTallyAndMajority_totalOps_le L T w_T (voteRuns r)
        rw [hbell_eq]
        omega
      have h1 : ∑ r : Fin (2 * kMed + 1),
          (V_J * (bellMeasWord n).length +
           (∑ l : Fin L,
             ((ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).cost.totalOps +
              (ramPilotActiveCheck V_J aExp w_pilot
                (ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).val).cost.totalOps +
              (ramPilotMagFloor V_J aExp w_pilot w_m
                (ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).val).cost.totalOps)) +
           (∑ c : Fin C_loop,
             ((ramSampleCDF_RAM (cdfD r c) p_bits (hcdfD_pos r c) (cdfF r c) (cdfCoin r c)).cost.totalOps +
              (ramUnifGridSample p_bits (gridCoin r c)).cost.totalOps)) +
           (∑ c : Fin C_loop,
             ((probePlusPrepWord m_max).length + (probeYReadoutWord m_max).length +
              ∑ j : Fin m_max,
                let zTally := ramBellPilotTally (cmpVE r c) w_e (cmpP r c j) (cmpBell r c)
                let trTally := ramQubitReadoutTally (cmpVE r c) w_e (trReads r c j)
                let vTally := ramQubitReadoutTally (cmpVE r c) w_e (vReads r c j)
                zTally.cost.totalOps +
                (ramBellComparePassCheck V_J (cmpVE r c) w_pilot w_e (cmpPPN r c j) zTally.val).cost.totalOps +
                trTally.cost.totalOps + vTally.cost.totalOps +
                (ramPairTerminalVoteCheck V_J (cmpVE r c) w_pilot w_e (cmpPPN r c j)
                  zTally.val trTally.val vTally.val).cost.totalOps)) +
           (if isMain1 then
              ∑ t : Fin T,
                (L_slot * ((probePlusPrepWord (4 * k_cs)).length + (countSketchBinMeasWord k_cs).length) +
                 ∑ q : Fin m_max,
                   (ramCountSketchVoteDecision V_ν L_slot w_e w_y (csZPN r t q) (csReads r t) q).cost.totalOps)
            else 0) +
           (ramVotingTallyAndMajority L T w_T (voteRuns r)).cost.totalOps) ≤
          (2 * kMed + 1) * (V_J * (2 * n) + L * (tallyOp + actOp + magOp) + sampOp + innerCheckOp + csOp + voteOp) := by
        calc _ ≤ ∑ _r : Fin (2 * kMed + 1),
              (V_J * (2 * n) + L * (tallyOp + actOp + magOp) + sampOp + innerCheckOp + csOp + voteOp) :=
              Finset.sum_le_sum fun r _ => hrun r
          _ = _ := by simp
      have h2 := ramLargeBranchFinalMedian_totalOps_le M L aExp kMed init.res.revMap
        (fun r l => (ramPilotActiveCheck V_J aExp w_pilot
          (ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).val).val)
        (fun r l => (ramPilotMagFloor V_J aExp w_pilot (aExp + 1)
          (ramBellPilotTally V_J w_pilot (init.res.labels l) (pilotRuns r)).val).val)
        (fun r l => (ramVotingTallyAndMajority L T w_T (voteRuns r)).val l)
      exact Nat.add_le_add h1 h2 }

lemma mkPauliLargeBranchSim_ops {n M : ℕ} (P : Fin M → PauliString n)
    (init : PauliInitSim P)
    (aExp V_J T kMed p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs : ℕ)
    (hVpos : 1 ≤ V_J) (isMain1 : Bool) :
    (mkPauliLargeBranchSim P init aExp V_J T kMed p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs hVpos isMain1).largeRealizedRAMOps =
      pauliLargeRAMOpsBound n M init.res.L aExp V_J T kMed p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs isMain1 := rfl

/-- Polynomial `clog` helper: if `(m : ℝ) ≤ 2 ^ a * X ^ b` with `1 ≤ X`, then
    `(Nat.clog 2 m : ℝ) ≤ a + b * (X + 1)`. -/
private lemma clog_two_le_of_le_pow_mul {m a b : ℕ} {X : ℝ} (hX : 1 ≤ X)
    (hm : (m : ℝ) ≤ (2 : ℝ) ^ a * X ^ b) :
    (Nat.clog 2 m : ℝ) ≤ (a : ℝ) + (b : ℝ) * (X + 1) := by
  set c := Nat.ceil X
  have hc_ge : X ≤ (c : ℝ) := Nat.le_ceil X
  have hc_lt : (c : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hX_pow : X ^ b ≤ ((2 ^ c : ℕ) : ℝ) ^ b := by
    refine pow_le_pow_left₀ (by linarith) ?_ b
    have h1 : (c : ℝ) ≤ ((2 ^ c : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
    linarith
  have hm_nat : m ≤ 2 ^ (a + b * c) := by
    have hR : (m : ℝ) ≤ ((2 ^ (a + b * c) : ℕ) : ℝ) := by
      calc (m : ℝ) ≤ (2 : ℝ) ^ a * X ^ b := hm
        _ ≤ (2 : ℝ) ^ a * ((2 ^ c : ℕ) : ℝ) ^ b := mul_le_mul_of_nonneg_left hX_pow (by positivity)
        _ = ((2 ^ (a + b * c) : ℕ) : ℝ) := by push_cast; rw [← pow_mul, mul_comm c b, ← pow_add]
    exact_mod_cast hR
  have hcl : Nat.clog 2 m ≤ a + b * c := Nat.clog_le_of_le_pow hm_nat
  have hclR : (Nat.clog 2 m : ℝ) ≤ (a : ℝ) + (b : ℝ) * (c : ℝ) := by exact_mod_cast hcl
  nlinarith [Nat.cast_nonneg (α := ℝ) b]

/-- Polynomial helper: for `1 ≤ X` and `y ≤ C * X ^ d` (`C ≥ 0`), `Nat.ceil y ≤ (C + 1) * X ^ d`. -/
private lemma ceil_le_poly {X y C : ℝ} {d : ℕ} (hX : 1 ≤ X) (hC : 0 ≤ C) (hy : y ≤ C * X ^ d) :
    (Nat.ceil y : ℝ) ≤ (C + 1) * X ^ d := by
  have hXd : 1 ≤ X ^ d := one_le_pow₀ hX
  by_cases hy0 : y ≤ 0
  · rw [Nat.ceil_eq_zero.mpr hy0]; simp; positivity
  · have hlt := Nat.ceil_lt_add_one (le_of_not_ge hy0)
    nlinarith

/-- Polynomial helper: `Nat.clog 2 m ≤ m` for every `m : ℕ`. -/
private lemma exact_clog_two_le_self (m : ℕ) : Nat.clog 2 m ≤ m :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-- Polynomial helper: for `1 ≤ y`, `Real.logb 2 y ≤ y`. -/
private lemma exact_logb_two_le_self {y : ℝ} (hy : 1 ≤ y) : Real.logb 2 y ≤ y := by
  have hy0 : 0 < y := by linarith only [hy]
  have hln2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hln2_pos : 0 < Real.log 2 := by linarith only [hln2]
  rw [Real.logb, div_le_iff₀ hln2_pos]
  have hsub : Real.log (y / 2) ≤ y / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hdiv : Real.log (y / 2) = Real.log y - Real.log 2 := Real.log_div hy0.ne' (by norm_num)
  nlinarith only [hln2, hsub, hdiv, hy]

private lemma exact_log_poly {X : ℝ} (hX1 : 1 ≤ X) (A : ℝ) (e : ℕ) (hA1 : 1 ≤ A) :
    Real.logb 2 (A * X ^ e) ≤ (A + (e : ℝ)) * X := by
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
  have h1 : Real.logb 2 A ≤ A := exact_logb_two_le_self hA1
  have h2 : Real.logb 2 X ≤ X := exact_logb_two_le_self hX1
  have he : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  nlinarith only [h1, h2, hX1, hA1, he]

private lemma directRealizedOps_poly (n M L K_dir kMed : ℕ) (X : ℝ)
    (hX_ge4 : 4 ≤ X) (hn_X : (n : ℝ) ≤ X) (hM_X : (M : ℝ) ≤ X) (hL_X : (L : ℝ) ≤ X)
    (hb_le : ((2 * kMed + 1 : ℕ) : ℝ) ≤ 6 * X) (hKdir_le : (K_dir : ℝ) ≤ 2 ^ 18 * X ^ 3)
    (hclogM : (Nat.clog 2 (max 2 M) : ℝ) ≤ X) (hclogL : (Nat.clog 2 (max 2 L) : ℝ) ≤ X)
    (hclogB : (Nat.clog 2 (max 2 (2 * kMed + 1)) : ℝ) ≤ 6 * X)
    (hclogK_plus : (Nat.clog 2 (K_dir + 1) : ℝ) ≤ 25 * X)
    (hclogK : (Nat.clog 2 (max 2 K_dir) : ℝ) ≤ 25 * X) :
    (pauliDirectOpsBound n M L K_dir kMed : ℝ) ≤ 2 ^ 35 * X ^ 7 := by
  let w_dir := Nat.clog 2 (K_dir + 1)
  let addrM := Nat.clog 2 (max 2 M)
  let addrL := Nat.clog 2 (max 2 L)
  let addrB := Nat.clog 2 (max 2 (2 * kMed + 1))
  let wordW := w_dir + 2
  let tallyCost := K_dir * (max 1 (Nat.clog 2 (max 2 K_dir) + 1) + 4 * w_dir + 1) + 16 * (w_dir + 2)
  let medCost := (2 * kMed + 1) ^ 2 * (10 * wordW + 2 + 2 * max 1 (addrB + wordW)) +
    (2 * kMed + 2) * max 1 (addrB + wordW)
  let ramBound :=
    (2 * kMed + 1) * (L * (tallyCost + max 1 (addrL + wordW)) + max 1 (addrB + L * wordW)) +
    M * (max 1 (addrM + (addrL + 1)) +
         (2 * kMed + 1) * (max 1 (addrB + L * wordW) + max 1 (addrL + wordW) + max 1 (addrB + wordW)) +
         medCost + max 1 (addrM + wordW))
  have htop : pauliDirectOpsBound n M L K_dir kMed = (2 * kMed + 1) * L * K_dir * (3 * n + 2 * n) + ramBound := rfl
  rw [htop]
  have hX1 : (1 : ℝ) ≤ X := by linarith only [hX_ge4]
  have hX_mono : ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → X ^ a₁ ≤ X ^ a₂ := fun h => pow_le_pow_right₀ hX1 h
  have hX1_pow : ∀ k : ℕ, (1 : ℝ) ≤ X ^ k := fun k => one_le_pow₀ hX1
  have hX12 : X ≤ X ^ 2 := by simpa only [pow_one] using hX_mono (show 1 ≤ 2 by omega)
  have hX13 : X ≤ X ^ 3 := by simpa only [pow_one] using hX_mono (show 1 ≤ 3 by omega)
  have hX14 : X ≤ X ^ 4 := by simpa only [pow_one] using hX_mono (show 1 ≤ 4 by omega)
  have hX23 : X ^ 2 ≤ X ^ 3 := hX_mono (by omega)
  have hX25 : X ^ 2 ≤ X ^ 5 := hX_mono (by omega)
  have hX47 : X ^ 4 ≤ X ^ 7 := hX_mono (by omega)
  have hX67 : X ^ 6 ≤ X ^ 7 := hX_mono (by omega)
  have hwordW : (wordW : ℝ) ≤ 26 * X := by dsimp only [wordW, w_dir]; push_cast; linarith only [hclogK_plus, hX_ge4]
  have hmK : ((max 1 (Nat.clog 2 (max 2 K_dir) + 1) : ℕ) : ℝ) ≤ 26 * X := by
    rw [Nat.cast_max]; push_cast
    exact max_le (by linarith only [hX1]) (by linarith only [hclogK, hX1])
  have hmLW : ((max 1 (addrL + wordW) : ℕ) : ℝ) ≤ 27 * X := by
    rw [Nat.cast_max]; push_cast
    exact max_le (by linarith only [hX1]) (by linarith only [hclogL, hwordW])
  have hmBLW : ((max 1 (addrB + L * wordW) : ℕ) : ℝ) ≤ 32 * X ^ 2 := by
    rw [Nat.cast_max]; push_cast
    refine max_le (by linarith only [hX1_pow 2]) ?_
    have hLw := mul_le_mul hL_X hwordW (Nat.cast_nonneg _) (by positivity)
    have hX2 : X * (26 * X) = 26 * X ^ 2 := by ring
    linarith only [hclogB, hLw, hX2, hX12]
  have hmBW : ((max 1 (addrB + wordW) : ℕ) : ℝ) ≤ 32 * X := by
    rw [Nat.cast_max]; push_cast
    exact max_le (by linarith only [hX1]) (by linarith only [hclogB, hwordW])
  have hmML : ((max 1 (addrM + (addrL + 1)) : ℕ) : ℝ) ≤ 4 * X := by
    rw [Nat.cast_max]; push_cast
    exact max_le (by linarith only [hX1]) (by linarith only [hclogM, hclogL, hX1])
  have hmMW : ((max 1 (addrM + wordW) : ℕ) : ℝ) ≤ 27 * X := by
    rw [Nat.cast_max]; push_cast
    exact max_le (by linarith only [hX1]) (by linarith only [hclogM, hwordW])
  have htally : (tallyCost : ℝ) ≤ 2 ^ 26 * X ^ 4 := by
    have hdef : (tallyCost : ℝ) = (K_dir : ℝ) * (((max 1 (Nat.clog 2 (max 2 K_dir) + 1) : ℕ) : ℝ) + 4 * (w_dir : ℝ) + 1) + 16 * ((w_dir : ℝ) + 2) := by
      dsimp only [tallyCost]; push_cast; ring
    rw [hdef]
    have hpar : ((max 1 (Nat.clog 2 (max 2 K_dir) + 1) : ℕ) : ℝ) + 4 * (w_dir : ℝ) + 1 ≤ 130 * X := by
      linarith only [hmK, hclogK_plus, hX1]
    have hmul := mul_le_mul hKdir_le hpar (by positivity) (by positivity)
    have hX4 : 2 ^ 18 * X ^ 3 * (130 * X) = 130 * 2 ^ 18 * X ^ 4 := by ring
    have h16w : 16 * ((w_dir : ℝ) + 2) ≤ 416 * X ^ 4 := by
      have hw : (w_dir : ℝ) + 2 ≤ 26 * X := by linarith only [hclogK_plus, hX_ge4]
      linarith only [hw, hX14]
    linarith only [hmul, hX4, h16w, hX1_pow 4]
  have hmed : (medCost : ℝ) ≤ 2 ^ 15 * X ^ 3 := by
    have hdef : (medCost : ℝ) = ((2 * kMed + 1 : ℕ) : ℝ) ^ 2 * (10 * (wordW : ℝ) + 2 + 2 * ((max 1 (addrB + wordW) : ℕ) : ℝ)) +
        ((2 * kMed + 2 : ℕ) : ℝ) * ((max 1 (addrB + wordW) : ℕ) : ℝ) := by
      dsimp only [medCost]; push_cast; ring
    rw [hdef]
    have hb2 : ((2 * kMed + 1 : ℕ) : ℝ) ^ 2 ≤ 36 * X ^ 2 := by
      have ha := pow_le_pow_left₀ (Nat.cast_nonneg _) hb_le 2
      have hb : (6 * X) ^ 2 = 36 * X ^ 2 := by ring
      linarith only [ha, hb]
    have hpar : 10 * (wordW : ℝ) + 2 + 2 * ((max 1 (addrB + wordW) : ℕ) : ℝ) ≤ 330 * X := by
      linarith only [hwordW, hmBW, hX1]
    have ht1 := mul_le_mul hb2 hpar (by positivity) (by positivity)
    have hb2p : ((2 * kMed + 2 : ℕ) : ℝ) ≤ 7 * X := by push_cast at hb_le ⊢; linarith only [hb_le, hX1]
    have ht2 := mul_le_mul hb2p hmBW (Nat.cast_nonneg _) (by positivity)
    have hX3 : 36 * X ^ 2 * (330 * X) = 11880 * X ^ 3 := by ring
    have hX2 : 7 * X * (32 * X) = 224 * X ^ 2 := by ring
    linarith only [ht1, ht2, hX3, hX2, hX23, hX1_pow 3]
  have hq_term : ((2 * kMed + 1 : ℕ) : ℝ) * (L : ℝ) * (K_dir : ℝ) * (3 * (n : ℝ) + 2 * (n : ℝ)) ≤
      2 ^ 25 * X ^ 6 := by
    have h1 := mul_le_mul hb_le hL_X (Nat.cast_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hKdir_le (Nat.cast_nonneg _) (by positivity)
    have h3 := mul_le_mul h2 (show 3 * (n : ℝ) + 2 * (n : ℝ) ≤ 5 * X by linarith only [hn_X]) (by positivity) (by positivity)
    have hX6 : 6 * X * X * (2 ^ 18 * X ^ 3) * (5 * X) = 30 * 2 ^ 18 * X ^ 6 := by ring
    linarith only [h3, hX6, hX1_pow 6]
  have hpart1 : ((2 * kMed + 1 : ℕ) : ℝ) * ((L : ℝ) * ((tallyCost : ℝ) + ((max 1 (addrL + wordW) : ℕ) : ℝ)) +
      ((max 1 (addrB + L * wordW) : ℕ) : ℝ)) ≤ 2 ^ 31 * X ^ 6 := by
    have hinner : (tallyCost : ℝ) + ((max 1 (addrL + wordW) : ℕ) : ℝ) ≤ 2 ^ 27 * X ^ 4 := by
      linarith only [htally, hmLW, hX14, hX1_pow 4]
    have hL_in := mul_le_mul hL_X hinner (by positivity) (by positivity)
    have hL_in2 : (L : ℝ) * ((tallyCost : ℝ) + ((max 1 (addrL + wordW) : ℕ) : ℝ)) +
        ((max 1 (addrB + L * wordW) : ℕ) : ℝ) ≤ 2 ^ 28 * X ^ 5 := by
      have hX5 : X * (2 ^ 27 * X ^ 4) = 2 ^ 27 * X ^ 5 := by ring
      linarith only [hL_in, hX5, hmBLW, hX25, hX1_pow 5]
    have hmul := mul_le_mul hb_le hL_in2 (by positivity) (by positivity)
    have hX6 : 6 * X * (2 ^ 28 * X ^ 5) = 6 * 2 ^ 28 * X ^ 6 := by ring
    linarith only [hmul, hX6, hX1_pow 6]
  have hpart2 : (M : ℝ) * (((max 1 (addrM + (addrL + 1)) : ℕ) : ℝ) +
      ((2 * kMed + 1 : ℕ) : ℝ) * (((max 1 (addrB + L * wordW) : ℕ) : ℝ) + ((max 1 (addrL + wordW) : ℕ) : ℝ) +
        ((max 1 (addrB + wordW) : ℕ) : ℝ)) + (medCost : ℝ) + ((max 1 (addrM + wordW) : ℕ) : ℝ)) ≤
      2 ^ 18 * X ^ 4 := by
    have h3m : ((max 1 (addrB + L * wordW) : ℕ) : ℝ) + ((max 1 (addrL + wordW) : ℕ) : ℝ) +
        ((max 1 (addrB + wordW) : ℕ) : ℝ) ≤ 91 * X ^ 2 := by
      linarith only [hmBLW, hmLW, hmBW, hX12]
    have hb3 := mul_le_mul hb_le h3m (by positivity) (by positivity)
    have hX3 : 6 * X * (91 * X ^ 2) = 546 * X ^ 3 := by ring
    have htot : ((max 1 (addrM + (addrL + 1)) : ℕ) : ℝ) +
        ((2 * kMed + 1 : ℕ) : ℝ) * (((max 1 (addrB + L * wordW) : ℕ) : ℝ) + ((max 1 (addrL + wordW) : ℕ) : ℝ) +
          ((max 1 (addrB + wordW) : ℕ) : ℝ)) + (medCost : ℝ) + ((max 1 (addrM + wordW) : ℕ) : ℝ) ≤
        2 ^ 16 * X ^ 3 := by
      linarith only [hmML, hb3, hX3, hmed, hmMW, hX13, hX1_pow 3]
    have hMtot := mul_le_mul hM_X htot (by positivity) (by positivity)
    have hX4 : X * (2 ^ 16 * X ^ 3) = 2 ^ 16 * X ^ 4 := by ring
    linarith only [hMtot, hX4, hX1_pow 4]
  have hram : (ramBound : ℝ) ≤ 2 ^ 31 * X ^ 6 + 2 ^ 18 * X ^ 4 := by
    have hdef : (ramBound : ℝ) =
        ((2 * kMed + 1 : ℕ) : ℝ) * ((L : ℝ) * ((tallyCost : ℝ) + ((max 1 (addrL + wordW) : ℕ) : ℝ)) +
          ((max 1 (addrB + L * wordW) : ℕ) : ℝ)) +
        (M : ℝ) * (((max 1 (addrM + (addrL + 1)) : ℕ) : ℝ) +
          ((2 * kMed + 1 : ℕ) : ℝ) * (((max 1 (addrB + L * wordW) : ℕ) : ℝ) + ((max 1 (addrL + wordW) : ℕ) : ℝ) +
            ((max 1 (addrB + wordW) : ℕ) : ℝ)) + (medCost : ℝ) + ((max 1 (addrM + wordW) : ℕ) : ℝ)) := by
      dsimp only [ramBound]; push_cast; ring
    linarith only [hdef, hpart1, hpart2]
  have hfull : (((2 * kMed + 1) * L * K_dir * (3 * n + 2 * n) + ramBound : ℕ) : ℝ) =
      ((2 * kMed + 1 : ℕ) : ℝ) * (L : ℝ) * (K_dir : ℝ) * (3 * (n : ℝ) + 2 * (n : ℝ)) + (ramBound : ℝ) := by
    push_cast; ring
  linarith only [hfull, hq_term, hram, hX67, hX47, hX1_pow 7]

/-- Polynomial `clog` helper for an arbitrary constant `C : ℝ`:
    if `(m : ℝ) ≤ C * X ^ d` with `1 ≤ X`, then `(Nat.clog 2 m : ℝ) ≤ Nat.clog 2 (Nat.ceil C) + d * (X + 1)`. -/
private lemma clog_two_le_of_le_const_mul {m d : ℕ} {C X : ℝ} (hX : 1 ≤ X)
    (hm : (m : ℝ) ≤ C * X ^ d) :
    (Nat.clog 2 m : ℝ) ≤ (Nat.clog 2 (Nat.ceil C) : ℝ) + (d : ℝ) * (X + 1) := by
  have hC_le : C ≤ (2 : ℝ) ^ Nat.clog 2 (Nat.ceil C) := by
    have h1 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have h2 : Nat.ceil C ≤ 2 ^ Nat.clog 2 (Nat.ceil C) := Nat.le_pow_clog (by norm_num) _
    exact h1.trans (by exact_mod_cast h2)
  exact clog_two_le_of_le_pow_mul hX (hm.trans (mul_le_mul_of_nonneg_right hC_le (by positivity)))

/-- Part 1 of large-branch realized ops polynomial bound: pilot + voting + end-to-end final median. -/
private lemma largeRealized_pilot_vote_med_poly (n M L aExp V_J T kMed : ℕ) (X : ℝ)
    (hX_ge4 : 4 ≤ X) (hn_X : (n : ℝ) ≤ X) (hM_X : (M : ℝ) ≤ X) (hL_X : (L : ℝ) ≤ X)
    (haExp_le : (aExp : ℝ) ≤ 16 * X) (hb_le : ((2 * kMed + 1 : ℕ) : ℝ) ≤ 6 * X)
    (hT_le : (T : ℝ) ≤ 256 * X) (hVJ_le : (V_J : ℝ) ≤ 2 ^ 65 * X ^ 5)
    (hclogM : (Nat.clog 2 (max 2 M) : ℝ) ≤ X)
    (hclogL : (Nat.clog 2 (max 2 L) : ℝ) ≤ X) (hclogB : (Nat.clog 2 (max 2 (2 * kMed + 1)) : ℝ) ≤ 6 * X)
    (hclogV_plus : (Nat.clog 2 (V_J + 1) : ℝ) ≤ 30 * X)
    (hclogV_max : (Nat.clog 2 (max 2 (V_J + 1)) : ℝ) ≤ 30 * X)
    (hclogV : (Nat.clog 2 (max 2 V_J) : ℝ) ≤ 30 * X)
    (hclogN : (Nat.clog 2 (max 2 n) : ℝ) ≤ 2 * X)
    (hclogT : (Nat.clog 2 (max 2 T) : ℝ) ≤ 256 * X)
    (hwT_le : (Nat.clog 2 (T + 1) : ℝ) ≤ 257 * X) :
    let w_pilot := Nat.clog 2 (V_J + 1)
    let w_m := aExp + 1
    let w_T := Nat.clog 2 (T + 1)
    let tallyOp := V_J * (max 1 (Nat.clog 2 (max 2 V_J) + 2 * n) +
        n * (2 * max 1 (Nat.clog 2 (max 2 n) + 2) + 3) + 4 * w_pilot + 1)
    let w_cmp := w_pilot + 2 * aExp + 4
    let actOp := 16 * w_cmp ^ 2 + 16 * w_cmp + 16 * w_pilot + 1
    let w_v := Nat.clog 2 (max 2 (V_J + 1))
    let w_s := max w_pilot (2 * aExp + 1)
    let w_t := 2 * w_s
    let w_p := max w_v (2 * w_m)
    let w_c := max (2 * w_p) w_t
    let magOp := 16 * w_s ^ 2 + 17 * w_pilot + w_m * (16 * w_m ^ 2 + 16 * w_p ^ 2 + 8 * w_c + 9 * w_m)
    let addrL := Nat.clog 2 (max 2 L)
    let addrT := Nat.clog 2 (max 2 T)
    let voteOp := L * (T * (max 1 (addrT + 1) + max 1 (addrL + 2) + 4 * w_T) + 8 * w_T + max 1 (addrL + 1))
    let addrM := Nat.clog 2 (max 2 M)
    let addrB := Nat.clog 2 (max 2 (2 * kMed + 1))
    let wordW := aExp + 3
    let encOp := 2 * max 1 (addrL + 1) + max 1 (addrL + (aExp + 1)) + 34 * wordW
    let medOp := (2 * kMed + 1) ^ 2 * (10 * wordW + 2 + 2 * max 1 (addrB + wordW)) +
        (2 * kMed + 2) * max 1 (addrB + wordW)
    let finalMedOp := M * (max 1 (addrM + (addrL + 1)) + (2 * kMed + 1) * (encOp + max 1 (addrB + wordW)) +
        medOp + max 1 (addrM + wordW))
    ((V_J * (2 * n) + L * (tallyOp + actOp + magOp) + voteOp : ℕ) : ℝ) ≤ 2 ^ 75 * X ^ 8 ∧
    (finalMedOp : ℝ) ≤ 2 ^ 17 * X ^ 4 := by
  intro w_pilot w_m w_T tallyOp w_cmp actOp w_v w_s w_t w_p w_c magOp addrL addrT voteOp addrM addrB wordW encOp medOp finalMedOp
  have hX1 : (1 : ℝ) ≤ X := by linarith only [hX_ge4]
  have hX_mono : ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → X ^ a₁ ≤ X ^ a₂ := fun h => pow_le_pow_right₀ hX1 h
  have hX1_pow : ∀ k : ℕ, (1 : ℝ) ≤ X ^ k := fun k => one_le_pow₀ hX1
  have hX12 : X ≤ X ^ 2 := by simpa only [pow_one] using hX_mono (show 1 ≤ 2 by omega)
  have hX13 : X ≤ X ^ 3 := by simpa only [pow_one] using hX_mono (show 1 ≤ 3 by omega)
  have hX23 : X ^ 2 ≤ X ^ 3 := hX_mono (by omega)
  have hX27 : X ^ 2 ≤ X ^ 7 := hX_mono (by omega)
  have hX37 : X ^ 3 ≤ X ^ 7 := hX_mono (by omega)
  have hX38 : X ^ 3 ≤ X ^ 8 := hX_mono (by omega)
  have hX68 : X ^ 6 ≤ X ^ 8 := hX_mono (by omega)
  have hwm_le : (w_m : ℝ) ≤ 17 * X := by dsimp only [w_m]; push_cast; linarith only [haExp_le, hX1]
  have hwcmp_le : (w_cmp : ℝ) ≤ 66 * X := by dsimp only [w_cmp, w_pilot]; push_cast; linarith only [hclogV_plus, haExp_le, hX_ge4]
  have hws_le : (w_s : ℝ) ≤ 34 * X := by
    dsimp only [w_s, w_pilot]; rw [Nat.cast_max]; push_cast
    exact max_le (by linarith only [hclogV_plus]) (by linarith only [haExp_le, hX1])
  have hwp2_le : (w_p : ℝ) ≤ 34 * X := by
    dsimp only [w_p, w_v]; rw [Nat.cast_max]; push_cast
    exact max_le (by linarith only [hclogV_max]) (by linarith only [hwm_le])
  have hwc_le : (w_c : ℝ) ≤ 68 * X := by
    dsimp only [w_c, w_t]; rw [Nat.cast_max]; push_cast
    exact max_le (by linarith only [hwp2_le]) (by linarith only [hws_le])
  have hmV2n : ((max 1 (Nat.clog 2 (max 2 V_J) + 2 * n) : ℕ) : ℝ) ≤ 32 * X := by
    rw [Nat.cast_max]; push_cast
    exact max_le (by linarith only [hX1]) (by linarith only [hclogV, hn_X])
  have hmN2 : ((max 1 (Nat.clog 2 (max 2 n) + 2) : ℕ) : ℝ) ≤ 4 * X := by
    rw [Nat.cast_max]; push_cast
    exact max_le (by linarith only [hX1]) (by linarith only [hclogN, hX1])
  have hmT1 : ((max 1 (addrT + 1) : ℕ) : ℝ) ≤ 257 * X := by
    rw [Nat.cast_max]; push_cast
    exact max_le (by linarith only [hX1]) (by linarith only [hclogT, hX1])
  have hmL2 : ((max 1 (addrL + 2) : ℕ) : ℝ) ≤ 3 * X := by
    rw [Nat.cast_max]; push_cast
    exact max_le (by linarith only [hX1]) (by linarith only [hclogL, hX1])
  have hmL1 : ((max 1 (addrL + 1) : ℕ) : ℝ) ≤ 2 * X := by
    rw [Nat.cast_max]; push_cast
    exact max_le (by linarith only [hX1]) (by linarith only [hclogL, hX1])
  have hmBa : ((max 1 (addrB + wordW) : ℕ) : ℝ) ≤ 25 * X := by
    dsimp only [wordW]; rw [Nat.cast_max]; push_cast
    exact max_le (by linarith only [hX1]) (by linarith only [hclogB, haExp_le, hX1])
  have htallyOp : (tallyOp : ℝ) ≤ 2 ^ 73 * X ^ 7 := by
    have hdef : (tallyOp : ℝ) = (V_J : ℝ) * (((max 1 (Nat.clog 2 (max 2 V_J) + 2 * n) : ℕ) : ℝ) +
        (n : ℝ) * (2 * ((max 1 (Nat.clog 2 (max 2 n) + 2) : ℕ) : ℝ) + 3) + 4 * (w_pilot : ℝ) + 1) := by
      dsimp only [tallyOp]; push_cast; ring
    rw [hdef]
    have hn2 := mul_le_mul hn_X (show 2 * ((max 1 (Nat.clog 2 (max 2 n) + 2) : ℕ) : ℝ) + 3 ≤ 11 * X by
      linarith only [hmN2, hX1]) (by positivity) (by positivity)
    have hX2eq : X * (11 * X) = 11 * X ^ 2 := by ring
    have hpar : ((max 1 (Nat.clog 2 (max 2 V_J) + 2 * n) : ℕ) : ℝ) +
        (n : ℝ) * (2 * ((max 1 (Nat.clog 2 (max 2 n) + 2) : ℕ) : ℝ) + 3) + 4 * (w_pilot : ℝ) + 1 ≤
        2 ^ 8 * X ^ 2 := by
      linarith only [hmV2n, hn2, hX2eq, hclogV_plus, hX12, hX1_pow 2]
    have hmul := mul_le_mul hVJ_le hpar (by positivity) (by positivity)
    have hX7 : (2 : ℝ) ^ 65 * X ^ 5 * (2 ^ 8 * X ^ 2) = 2 ^ 73 * X ^ 7 := by ring
    linarith only [hmul, hX7]
  have hactOp : (actOp : ℝ) ≤ 2 ^ 18 * X ^ 2 := by
    have hdef : (actOp : ℝ) = 16 * (w_cmp : ℝ) ^ 2 + 16 * (w_cmp : ℝ) + 16 * (w_pilot : ℝ) + 1 := by
      dsimp only [actOp]; push_cast; ring
    rw [hdef]
    have hsq : (w_cmp : ℝ) ^ 2 ≤ 66 ^ 2 * X ^ 2 := by
      have ha := pow_le_pow_left₀ (Nat.cast_nonneg _) hwcmp_le 2
      have hb : (66 * X) ^ 2 = 66 ^ 2 * X ^ 2 := by ring
      linarith only [ha, hb]
    linarith only [hsq, hwcmp_le, hclogV_plus, hX12, hX1_pow 2]
  have hmagOp : (magOp : ℝ) ≤ 2 ^ 20 * X ^ 3 := by
    have hdef : (magOp : ℝ) = 16 * (w_s : ℝ) ^ 2 + 17 * (w_pilot : ℝ) +
        (w_m : ℝ) * (16 * (w_m : ℝ) ^ 2 + 16 * (w_p : ℝ) ^ 2 + 8 * (w_c : ℝ) + 9 * (w_m : ℝ)) := by
      dsimp only [magOp]; push_cast; ring
    rw [hdef]
    have hws2 : (w_s : ℝ) ^ 2 ≤ 34 ^ 2 * X ^ 2 := by
      have ha := pow_le_pow_left₀ (Nat.cast_nonneg _) hws_le 2
      have hb : (34 * X) ^ 2 = 34 ^ 2 * X ^ 2 := by ring
      linarith only [ha, hb]
    have hwm2 : (w_m : ℝ) ^ 2 ≤ 17 ^ 2 * X ^ 2 := by
      have ha := pow_le_pow_left₀ (Nat.cast_nonneg _) hwm_le 2
      have hb : (17 * X) ^ 2 = 17 ^ 2 * X ^ 2 := by ring
      linarith only [ha, hb]
    have hwp2sq : (w_p : ℝ) ^ 2 ≤ 34 ^ 2 * X ^ 2 := by
      have ha := pow_le_pow_left₀ (Nat.cast_nonneg _) hwp2_le 2
      have hb : (34 * X) ^ 2 = 34 ^ 2 * X ^ 2 := by ring
      linarith only [ha, hb]
    have hinner : 16 * (w_m : ℝ) ^ 2 + 16 * (w_p : ℝ) ^ 2 + 8 * (w_c : ℝ) + 9 * (w_m : ℝ) ≤ 24000 * X ^ 2 := by
      linarith only [hwm2, hwp2sq, hwc_le, hwm_le, hX12, hX1_pow 2]
    have hmul := mul_le_mul hwm_le hinner (by positivity) (by positivity)
    have hX3 : 17 * X * (24000 * X ^ 2) = 408000 * X ^ 3 := by ring
    linarith only [hws2, hclogV_plus, hmul, hX3, hX23, hX13, hX1_pow 3]
  have hvoteOp : (voteOp : ℝ) ≤ 2 ^ 19 * X ^ 3 := by
    have hdef : (voteOp : ℝ) = (L : ℝ) * ((T : ℝ) * (((max 1 (addrT + 1) : ℕ) : ℝ) +
        ((max 1 (addrL + 2) : ℕ) : ℝ) + 4 * (w_T : ℝ)) + 8 * (w_T : ℝ) + ((max 1 (addrL + 1) : ℕ) : ℝ)) := by
      dsimp only [voteOp]; push_cast; ring
    rw [hdef]
    have hTmul := mul_le_mul hT_le (show ((max 1 (addrT + 1) : ℕ) : ℝ) +
        ((max 1 (addrL + 2) : ℕ) : ℝ) + 4 * (w_T : ℝ) ≤ 1288 * X by
      linarith only [hmT1, hmL2, hwT_le]) (by positivity) (by positivity)
    have hX2 : 256 * X * (1288 * X) = 329728 * X ^ 2 := by ring
    have hinner : (T : ℝ) * (((max 1 (addrT + 1) : ℕ) : ℝ) + ((max 1 (addrL + 2) : ℕ) : ℝ) + 4 * (w_T : ℝ)) +
        8 * (w_T : ℝ) + ((max 1 (addrL + 1) : ℕ) : ℝ) ≤ 340000 * X ^ 2 := by
      linarith only [hTmul, hX2, hwT_le, hmL1, hX12, hX1_pow 2]
    have hLmul := mul_le_mul hL_X hinner (by positivity) (by positivity)
    have hX3 : X * (340000 * X ^ 2) = 340000 * X ^ 3 := by ring
    linarith only [hLmul, hX3, hX1_pow 3]
  have hmedOp : (medOp : ℝ) ≤ 2 ^ 15 * X ^ 3 := by
    have hdef : (medOp : ℝ) = ((2 * kMed + 1 : ℕ) : ℝ) ^ 2 * (10 * ((aExp : ℝ) + 3) + 2 +
        2 * ((max 1 (addrB + wordW) : ℕ) : ℝ)) +
        ((2 * kMed + 2 : ℕ) : ℝ) * ((max 1 (addrB + wordW) : ℕ) : ℝ) := by
      dsimp only [medOp, wordW]; push_cast; ring
    rw [hdef]
    have hb2 : ((2 * kMed + 1 : ℕ) : ℝ) ^ 2 ≤ 36 * X ^ 2 := by
      have ha := pow_le_pow_left₀ (Nat.cast_nonneg _) hb_le 2
      have hb : (6 * X) ^ 2 = 36 * X ^ 2 := by ring
      linarith only [ha, hb]
    have hpar : 10 * ((aExp : ℝ) + 3) + 2 + 2 * ((max 1 (addrB + wordW) : ℕ) : ℝ) ≤ 240 * X := by
      linarith only [haExp_le, hmBa, hX_ge4]
    have ht1 := mul_le_mul hb2 hpar (by positivity) (by positivity)
    have hb2p : ((2 * kMed + 2 : ℕ) : ℝ) ≤ 7 * X := by push_cast at hb_le ⊢; linarith only [hb_le, hX1]
    have ht2 := mul_le_mul hb2p hmBa (Nat.cast_nonneg _) (by positivity)
    have hX3 : 36 * X ^ 2 * (240 * X) = 8640 * X ^ 3 := by ring
    have hX2 : 7 * X * (25 * X) = 175 * X ^ 2 := by ring
    linarith only [ht1, ht2, hX3, hX2, hX23, hX1_pow 3]
  have hfinalMed : (finalMedOp : ℝ) ≤ 2 ^ 17 * X ^ 4 := by
    have hmLa : ((max 1 (addrL + (aExp + 1)) : ℕ) : ℝ) ≤ 18 * X := by
      rw [Nat.cast_max]; push_cast; exact max_le (by linarith only [hX1]) (by linarith only [hclogL, haExp_le, hX1])
    have hmML : ((max 1 (addrM + (addrL + 1)) : ℕ) : ℝ) ≤ 3 * X := by
      rw [Nat.cast_max]; push_cast; exact max_le (by linarith only [hX1]) (by linarith only [hclogM, hclogL, hX1])
    have hmMw : ((max 1 (addrM + wordW) : ℕ) : ℝ) ≤ 20 * X := by
      dsimp only [wordW]; rw [Nat.cast_max]; push_cast
      exact max_le (by linarith only [hX1]) (by linarith only [hclogM, haExp_le, hX1])
    have henc : (encOp : ℝ) ≤ 700 * X := by
      have hdef : (encOp : ℝ) = 2 * ((max 1 (addrL + 1) : ℕ) : ℝ) + ((max 1 (addrL + (aExp + 1)) : ℕ) : ℝ) +
          34 * ((aExp : ℝ) + 3) := by dsimp only [encOp, wordW]; push_cast; ring
      linarith only [hdef, hmL1, hmLa, haExp_le, hX_ge4]
    have hbenc := mul_le_mul hb_le (show (encOp : ℝ) + ((max 1 (addrB + wordW) : ℕ) : ℝ) ≤ 725 * X by
      linarith only [henc, hmBa]) (by positivity) (by positivity)
    have hX2 : 6 * X * (725 * X) = 4350 * X ^ 2 := by ring
    have hinner : ((max 1 (addrM + (addrL + 1)) : ℕ) : ℝ) +
        ((2 * kMed + 1 : ℕ) : ℝ) * ((encOp : ℝ) + ((max 1 (addrB + wordW) : ℕ) : ℝ)) +
        (medOp : ℝ) + ((max 1 (addrM + wordW) : ℕ) : ℝ) ≤ 2 ^ 16 * X ^ 3 := by
      linarith only [hmML, hbenc, hX2, hmedOp, hmMw, hX13, hX23, hX1_pow 3]
    have hdef : (finalMedOp : ℝ) = (M : ℝ) * (((max 1 (addrM + (addrL + 1)) : ℕ) : ℝ) +
        ((2 * kMed + 1 : ℕ) : ℝ) * ((encOp : ℝ) + ((max 1 (addrB + wordW) : ℕ) : ℝ)) +
        (medOp : ℝ) + ((max 1 (addrM + wordW) : ℕ) : ℝ)) := by
      dsimp only [finalMedOp]; push_cast; ring
    have hMmul := mul_le_mul hM_X hinner (by positivity) (by positivity)
    have hX4 : X * (2 ^ 16 * X ^ 3) = 2 ^ 16 * X ^ 4 := by ring
    linarith only [hdef, hMmul, hX4, hX1_pow 4]
  refine ⟨?_, hfinalMed⟩
  have hsum3 : (tallyOp : ℝ) + (actOp : ℝ) + (magOp : ℝ) ≤ 2 ^ 74 * X ^ 7 := by
    linarith only [htallyOp, hactOp, hmagOp, hX27, hX37, hX1_pow 7]
  have hLsum3 := mul_le_mul hL_X hsum3 (by positivity) (by positivity)
  have hV2n := mul_le_mul hVJ_le (show 2 * (n : ℝ) ≤ 2 * X by linarith only [hn_X]) (by positivity) (by positivity)
  have hX8 : X * (2 ^ 74 * X ^ 7) = 2 ^ 74 * X ^ 8 := by ring
  have hX6 : 2 ^ 65 * X ^ 5 * (2 * X) = 2 ^ 66 * X ^ 6 := by ring
  push_cast
  linarith only [hLsum3, hX8, hV2n, hX6, hvoteOp, hX68, hX38, hX1_pow 8]

/-- Part 2 of large-branch realized ops polynomial bound: inner sampling + Bell-compare/E.4 terminal vote + CountSketch. -/
private lemma largeRealized_samp_inner_cs_poly
    (n V_J T p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs : ℕ) (isMain1 : Bool) (K K_log X : ℝ)
    (hK : 1 ≤ K) (hKlog : 1 ≤ K_log) (hX_ge4 : 4 ≤ X)
    (hn_X : (n : ℝ) ≤ X) (hm_max_X : (m_max : ℝ) ≤ 2 * X) (hk_cs_X : (k_cs : ℝ) ≤ X)
    (hT_le : (T : ℝ) ≤ 256 * X)
    (hVν_le : (V_ν : ℝ) ≤ 2 ^ 68 * X ^ 5)
    (hLslot_le : (L_slot : ℝ) ≤ K * X) (hCloop_le : (C_loop : ℝ) ≤ K * X ^ 6)
    (hpbits_le : (p_bits : ℝ) ≤ K * X)
    (hclogN : (Nat.clog 2 (max 2 n) : ℝ) ≤ 2 * X)
    (hclogV_plus : (Nat.clog 2 (V_J + 1) : ℝ) ≤ 30 * X)
    (hclog2VJ : (Nat.clog 2 (max 2 (2 * V_J + 1)) : ℝ) ≤ 32 * X)
    (hclogVν_plus : (Nat.clog 2 (V_ν + 1) : ℝ) ≤ 35 * X)
    (hclogVν_max : (Nat.clog 2 (max 2 (V_ν + 1)) : ℝ) ≤ 35 * X)
    (hclogVν : (Nat.clog 2 (max 2 V_ν) : ℝ) ≤ 35 * X)
    (hlogB : (Nat.clog 2 (max 2 B_coin_nat) : ℝ) ≤ K_log * X)
    (haddrLS : (Nat.clog 2 (max 2 L_slot) : ℝ) ≤ K_log * X)
    (hwy_le : (Nat.clog 2 (V_ν * L_slot + 1) : ℝ) ≤ K_log * X)
    (haddrMmax : (Nat.clog 2 (max 2 m_max) : ℝ) ≤ 2 * X)
    (hwBin : (Nat.clog 2 (max 2 (4 * k_cs + 1)) : ℝ) ≤ 5 * X) :
    let w_pilot := Nat.clog 2 (V_J + 1)
    let w_e := Nat.clog 2 (V_ν + 1)
    let w_y := Nat.clog 2 (V_ν * L_slot + 1)
    let logB := Nat.clog 2 (max 2 B_coin_nat)
    let sampOp := C_loop * (16 * logB * (p_bits + logB + 2) + p_bits)
    let w_mul := max (Nat.clog 2 (max 2 (V_ν + 1)))
      (max (Nat.clog 2 (max 2 (2 * V_J + 1))) (max w_pilot w_e))
    let bellTallyE := V_ν * (max 1 (Nat.clog 2 (max 2 V_ν) + 2 * n) +
        n * (2 * max 1 (Nat.clog 2 (max 2 n) + 2) + 3) + 4 * w_e + 1)
    let qReadTallyE := V_ν * (max 1 (Nat.clog 2 (max 2 V_ν) + 1) + 4 * w_e + 1)
    let cmpOp := 32 * w_mul ^ 2 + 16 * w_mul + 16 * w_pilot + 25 * w_e + 3
    let termOp := 32 * w_mul ^ 2 + 16 * w_mul + 32 * w_pilot + 73 * w_e + 18
    let innerCheckOp := C_loop * (4 * m_max + m_max * (bellTallyE + cmpOp + 2 * qReadTallyE + termOp))
    let addrV := Nat.clog 2 (max 2 V_ν)
    let addrLS := Nat.clog 2 (max 2 L_slot)
    let addrMmax := Nat.clog 2 (max 2 m_max)
    let wBin := Nat.clog 2 (max 2 (4 * k_cs + 1))
    let slotCost := max 1 (addrMmax + wBin) + 2 * max 1 (addrMmax + 1) + max 1 (wBin + 1) + 8 * wBin + 3
    let csOneOp := V_ν * (max 1 (addrV + 1) + L_slot * (max 1 (addrLS + 1) + slotCost + 4 * w_y + 1)) +
        11 * w_e + 16 * w_y + 2
    let csOp := if isMain1 then T * (L_slot * (14 * k_cs) + m_max * csOneOp) else 0
    ((sampOp + innerCheckOp + csOp : ℕ) : ℝ) ≤ 2 ^ 87 * K ^ 2 * K_log ^ 2 * X ^ 14 := by
  intro w_pilot w_e w_y logB sampOp w_mul bellTallyE qReadTallyE cmpOp termOp innerCheckOp
    addrV addrLS addrMmax wBin slotCost csOneOp csOp
  have hX1 : (1 : ℝ) ≤ X := by linarith only [hX_ge4]
  have hX_mono : ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → X ^ a₁ ≤ X ^ a₂ := fun h => pow_le_pow_right₀ hX1 h
  have hX1_pow : ∀ k : ℕ, (1 : ℝ) ≤ X ^ k := fun k => one_le_pow₀ hX1
  have hK2 : K ≤ K ^ 2 := by nlinarith only [hK]
  have hKl2 : K_log ≤ K_log ^ 2 := by nlinarith only [hKlog]
  have hKKl : (1 : ℝ) ≤ K * K_log := by nlinarith only [hK, hKlog]
  have hK2Kl2 : K * K_log ≤ K ^ 2 * K_log ^ 2 := mul_le_mul hK2 hKl2 (by positivity) (by positivity)
  have hK1Kl2 : K ≤ K ^ 2 * K_log ^ 2 := by nlinarith only [hK2, hKl2, hK, hKlog]
  have hX12 : X ≤ X ^ 2 := by simpa only [pow_one] using hX_mono (show 1 ≤ 2 by omega)
  have hX27 : X ^ 2 ≤ X ^ 7 := hX_mono (by omega)
  have hX67 : X ^ 6 ≤ X ^ 7 := hX_mono (by omega)
  have hX814 : X ^ 8 ≤ X ^ 14 := hX_mono (by omega)
  have hX914 : X ^ 9 ≤ X ^ 14 := hX_mono (by omega)
  -- (A) `sampOp ≤ 2^7 * K^2 * K_log^2 * X^8`
  have hsamp : (sampOp : ℝ) ≤ 2 ^ 7 * K ^ 2 * K_log ^ 2 * X ^ 8 := by
    have hdef : (sampOp : ℝ) = (C_loop : ℝ) * (16 * (logB : ℝ) * ((p_bits : ℝ) + (logB : ℝ) + 2) + (p_bits : ℝ)) := by
      dsimp only [sampOp]; push_cast; ring
    rw [hdef]
    have hsum : (p_bits : ℝ) + (logB : ℝ) + 2 ≤ 4 * K * K_log * X := by
      have h1 : K ≤ K * K_log := by nlinarith only [hK, hKlog]
      have h2 : K_log ≤ K * K_log := by nlinarith only [hK, hKlog]
      nlinarith only [hpbits_le, hlogB, h1, h2, hKKl, hX_ge4]
    have h16 := mul_le_mul (mul_le_mul_of_nonneg_left hlogB (by norm_num : (0 : ℝ) ≤ 16)) hsum (by positivity) (by positivity)
    have h16eq : 16 * (K_log * X) * (4 * K * K_log * X) = 64 * K * K_log ^ 2 * X ^ 2 := by ring
    have hp2 : (p_bits : ℝ) ≤ K * K_log ^ 2 * X ^ 2 := by
      have h1 : (p_bits : ℝ) ≤ K * X ^ 2 := hpbits_le.trans (mul_le_mul_of_nonneg_left hX12 (by positivity))
      have h2 : (1 : ℝ) ≤ K_log ^ 2 := by nlinarith only [hKlog]
      nlinarith only [h1, h2, show 0 ≤ K * X ^ 2 by positivity]
    have hinner : 16 * (logB : ℝ) * ((p_bits : ℝ) + (logB : ℝ) + 2) + (p_bits : ℝ) ≤ 65 * K * K_log ^ 2 * X ^ 2 := by
      linarith only [h16, h16eq, hp2]
    have hmul := mul_le_mul hCloop_le hinner (by positivity) (by positivity)
    have hX8 : K * X ^ 6 * (65 * K * K_log ^ 2 * X ^ 2) = 65 * K ^ 2 * K_log ^ 2 * X ^ 8 := by ring
    nlinarith only [hmul, hX8, show 0 ≤ K ^ 2 * K_log ^ 2 * X ^ 8 by positivity]
  -- (B) `innerCheckOp ≤ 2^80 * K * X^14`
  have hinnerCheck : (innerCheckOp : ℝ) ≤ 2 ^ 80 * K * X ^ 14 := by
    have hwm : (w_mul : ℝ) ≤ 35 * X := by
      dsimp only [w_mul, w_pilot, w_e]; rw [Nat.cast_max, Nat.cast_max, Nat.cast_max]
      exact max_le hclogVν_max (max_le (by linarith only [hclog2VJ, hX1]) (max_le (by linarith only [hclogV_plus, hX1]) hclogVν_plus))
    have hwm2 : (w_mul : ℝ) ^ 2 ≤ 35 ^ 2 * X ^ 2 := by
      have ha := pow_le_pow_left₀ (Nat.cast_nonneg _) hwm 2
      have hb : (35 * X) ^ 2 = 35 ^ 2 * X ^ 2 := by ring
      linarith only [ha, hb]
    have hmN2 : ((max 1 (Nat.clog 2 (max 2 n) + 2) : ℕ) : ℝ) ≤ 4 * X := by
      rw [Nat.cast_max]; push_cast; exact max_le (by linarith only [hX1]) (by linarith only [hclogN, hX1])
    have hmV2n : ((max 1 (Nat.clog 2 (max 2 V_ν) + 2 * n) : ℕ) : ℝ) ≤ 37 * X := by
      rw [Nat.cast_max]; push_cast; exact max_le (by linarith only [hX1]) (by linarith only [hclogVν, hn_X])
    have hmV1 : ((max 1 (Nat.clog 2 (max 2 V_ν) + 1) : ℕ) : ℝ) ≤ 36 * X := by
      rw [Nat.cast_max]; push_cast; exact max_le (by linarith only [hX1]) (by linarith only [hclogVν, hX1])
    have hbellE : (bellTallyE : ℝ) ≤ 2 ^ 76 * X ^ 7 := by
      have hdef : (bellTallyE : ℝ) = (V_ν : ℝ) * (((max 1 (Nat.clog 2 (max 2 V_ν) + 2 * n) : ℕ) : ℝ) +
          (n : ℝ) * (2 * ((max 1 (Nat.clog 2 (max 2 n) + 2) : ℕ) : ℝ) + 3) + 4 * (w_e : ℝ) + 1) := by
        dsimp only [bellTallyE]; push_cast; ring
      rw [hdef]
      have hn2 := mul_le_mul hn_X (show 2 * ((max 1 (Nat.clog 2 (max 2 n) + 2) : ℕ) : ℝ) + 3 ≤ 11 * X by
        linarith only [hmN2, hX1]) (by positivity) (by positivity)
      have hX2 : X * (11 * X) = 11 * X ^ 2 := by ring
      have hpar : ((max 1 (Nat.clog 2 (max 2 V_ν) + 2 * n) : ℕ) : ℝ) +
          (n : ℝ) * (2 * ((max 1 (Nat.clog 2 (max 2 n) + 2) : ℕ) : ℝ) + 3) + 4 * (w_e : ℝ) + 1 ≤
          2 ^ 8 * X ^ 2 := by linarith only [hmV2n, hn2, hX2, hclogVν_plus, hX12, hX1_pow 2]
      have hmul := mul_le_mul hVν_le hpar (by positivity) (by positivity)
      have hX7 : (2 : ℝ) ^ 68 * X ^ 5 * (2 ^ 8 * X ^ 2) = 2 ^ 76 * X ^ 7 := by ring
      linarith only [hmul, hX7]
    have hqRead : (qReadTallyE : ℝ) ≤ 2 ^ 76 * X ^ 6 := by
      have hdef : (qReadTallyE : ℝ) = (V_ν : ℝ) * (((max 1 (Nat.clog 2 (max 2 V_ν) + 1) : ℕ) : ℝ) + 4 * (w_e : ℝ) + 1) := by
        dsimp only [qReadTallyE]; push_cast; ring
      rw [hdef]
      have hpar : ((max 1 (Nat.clog 2 (max 2 V_ν) + 1) : ℕ) : ℝ) + 4 * (w_e : ℝ) + 1 ≤ 2 ^ 8 * X := by
        linarith only [hmV1, hclogVν_plus, hX1]
      have hmul := mul_le_mul hVν_le hpar (by positivity) (by positivity)
      have hX6 : (2 : ℝ) ^ 68 * X ^ 5 * (2 ^ 8 * X) = 2 ^ 76 * X ^ 6 := by ring
      linarith only [hmul, hX6]
    have hcmp : (cmpOp : ℝ) ≤ 2 ^ 18 * X ^ 2 := by
      have hdef : (cmpOp : ℝ) = 32 * (w_mul : ℝ) ^ 2 + 16 * (w_mul : ℝ) + 16 * (w_pilot : ℝ) + 25 * (w_e : ℝ) + 3 := by
        dsimp only [cmpOp]; push_cast; ring
      linarith only [hdef, hwm2, hwm, hclogV_plus, hclogVν_plus, hX12, hX1_pow 2]
    have hterm : (termOp : ℝ) ≤ 2 ^ 18 * X ^ 2 := by
      have hdef : (termOp : ℝ) = 32 * (w_mul : ℝ) ^ 2 + 16 * (w_mul : ℝ) + 32 * (w_pilot : ℝ) + 73 * (w_e : ℝ) + 18 := by
        dsimp only [termOp]; push_cast; ring
      linarith only [hdef, hwm2, hwm, hclogV_plus, hclogVν_plus, hX12, hX1_pow 2]
    have hsumJ : (bellTallyE : ℝ) + (cmpOp : ℝ) + 2 * (qReadTallyE : ℝ) + (termOp : ℝ) ≤ 2 ^ 78 * X ^ 7 := by
      linarith only [hbellE, hcmp, hqRead, hterm, hX27, hX67, hX1_pow 7]
    have hmJ := mul_le_mul hm_max_X hsumJ (by positivity) (by positivity)
    have hX8 : 2 * X * (2 ^ 78 * X ^ 7) = 2 ^ 79 * X ^ 8 := by ring
    have h4m : 4 * (m_max : ℝ) ≤ 8 * X ^ 8 := by
      have hX18 : X ≤ X ^ 8 := by simpa only [pow_one] using hX_mono (show 1 ≤ 8 by omega)
      linarith only [hm_max_X, hX18]
    have hperC : 4 * (m_max : ℝ) + (m_max : ℝ) * ((bellTallyE : ℝ) + (cmpOp : ℝ) + 2 * (qReadTallyE : ℝ) + (termOp : ℝ)) ≤
        2 ^ 80 * X ^ 8 := by linarith only [h4m, hmJ, hX8, hX1_pow 8]
    have hdef : (innerCheckOp : ℝ) = (C_loop : ℝ) * (4 * (m_max : ℝ) + (m_max : ℝ) *
        ((bellTallyE : ℝ) + (cmpOp : ℝ) + 2 * (qReadTallyE : ℝ) + (termOp : ℝ))) := by
      dsimp only [innerCheckOp]; push_cast; ring
    have hmul := mul_le_mul hCloop_le hperC (by positivity) (by positivity)
    have hX14 : K * X ^ 6 * (2 ^ 80 * X ^ 8) = 2 ^ 80 * K * X ^ 14 := by ring
    linarith only [hdef, hmul, hX14]
  -- (C) `csOp ≤ 2^86 * K * K_log * X^9`
  have hcs : (csOp : ℝ) ≤ 2 ^ 86 * K * K_log * X ^ 9 := by
    dsimp only [csOp]
    split_ifs
    · have hmV1 : ((max 1 (addrV + 1) : ℕ) : ℝ) ≤ 36 * X := by
        rw [Nat.cast_max]; push_cast; exact max_le (by linarith only [hX1]) (by linarith only [hclogVν, hX1])
      have hmLS1 : ((max 1 (addrLS + 1) : ℕ) : ℝ) ≤ 2 * K_log * X := by
        rw [Nat.cast_max]; push_cast; exact max_le (by nlinarith only [hKlog, hX1]) (by nlinarith only [haddrLS, hKlog, hX1])
      have hslot : (slotCost : ℝ) ≤ 65 * X := by
        have hm1 : ((max 1 (addrMmax + wBin) : ℕ) : ℝ) ≤ 7 * X := by
          rw [Nat.cast_max]; push_cast; exact max_le (by linarith only [hX1]) (by linarith only [haddrMmax, hwBin])
        have hm2 : ((max 1 (addrMmax + 1) : ℕ) : ℝ) ≤ 3 * X := by
          rw [Nat.cast_max]; push_cast; exact max_le (by linarith only [hX1]) (by linarith only [haddrMmax, hX1])
        have hm3 : ((max 1 (wBin + 1) : ℕ) : ℝ) ≤ 6 * X := by
          rw [Nat.cast_max]; push_cast; exact max_le (by linarith only [hX1]) (by linarith only [hwBin, hX1])
        have hdef : (slotCost : ℝ) = ((max 1 (addrMmax + wBin) : ℕ) : ℝ) + 2 * ((max 1 (addrMmax + 1) : ℕ) : ℝ) +
            ((max 1 (wBin + 1) : ℕ) : ℝ) + 8 * (wBin : ℝ) + 3 := by dsimp only [slotCost]; push_cast; ring
        linarith only [hdef, hm1, hm2, hm3, hwBin, hX1]
      have hcsOne : (csOneOp : ℝ) ≤ 2 ^ 76 * K * K_log * X ^ 7 := by
        have hdef : (csOneOp : ℝ) = (V_ν : ℝ) * (((max 1 (addrV + 1) : ℕ) : ℝ) +
            (L_slot : ℝ) * (((max 1 (addrLS + 1) : ℕ) : ℝ) + (slotCost : ℝ) + 4 * (w_y : ℝ) + 1)) +
            11 * (w_e : ℝ) + 16 * (w_y : ℝ) + 2 := by dsimp only [csOneOp]; push_cast; ring
        rw [hdef]
        have hparL : ((max 1 (addrLS + 1) : ℕ) : ℝ) + (slotCost : ℝ) + 4 * (w_y : ℝ) + 1 ≤ 72 * K_log * X := by
          nlinarith only [hmLS1, hslot, hwy_le, hKlog, hX1]
        have hLm := mul_le_mul hLslot_le hparL (by positivity) (by positivity)
        have hLmeq : K * X * (72 * K_log * X) = 72 * K * K_log * X ^ 2 := by ring
        have hparV : ((max 1 (addrV + 1) : ℕ) : ℝ) +
            (L_slot : ℝ) * (((max 1 (addrLS + 1) : ℕ) : ℝ) + (slotCost : ℝ) + 4 * (w_y : ℝ) + 1) ≤
            128 * K * K_log * X ^ 2 := by
          nlinarith only [hmV1, hLm, hLmeq, hKKl, hX12]
        have hVm := mul_le_mul hVν_le hparV (by positivity) (by positivity)
        have hVmeq : (2 : ℝ) ^ 68 * X ^ 5 * (128 * K * K_log * X ^ 2) = 2 ^ 75 * K * K_log * X ^ 7 := by ring
        have htail : 11 * (w_e : ℝ) + 16 * (w_y : ℝ) + 2 ≤ 405 * K * K_log * X ^ 7 := by
          have h1 : 11 * (w_e : ℝ) ≤ 385 * K * K_log * X ^ 7 := by
            have hX17 : X ≤ X ^ 7 := by simpa only [pow_one] using hX_mono (show 1 ≤ 7 by omega)
            nlinarith only [hclogVν_plus, hKKl, hX17]
          have h2 : 16 * (w_y : ℝ) ≤ 16 * K * K_log * X ^ 7 := by
            have hX17 : X ≤ X ^ 7 := by simpa only [pow_one] using hX_mono (show 1 ≤ 7 by omega)
            have hwy7 : (w_y : ℝ) ≤ K_log * X ^ 7 :=
              hwy_le.trans (mul_le_mul_of_nonneg_left hX17 (by positivity))
            nlinarith only [hwy7, hK, show 0 ≤ K_log * X ^ 7 by positivity]
          nlinarith only [h1, h2, hKKl, hX1_pow 7]
        nlinarith only [hVm, hVmeq, htail, show 0 ≤ K * K_log * X ^ 7 by positivity]
      have hLk := mul_le_mul hLslot_le (show 14 * (k_cs : ℝ) ≤ 14 * X by linarith only [hk_cs_X]) (by positivity) (by positivity)
      have hmCs := mul_le_mul hm_max_X hcsOne (by positivity) (by positivity)
      have hX8 : 2 * X * (2 ^ 76 * K * K_log * X ^ 7) = 2 ^ 77 * K * K_log * X ^ 8 := by ring
      have hLk8 : (L_slot : ℝ) * (14 * (k_cs : ℝ)) ≤ 14 * K * K_log * X ^ 8 := by
        have hX28 : X ^ 2 ≤ X ^ 8 := hX_mono (by omega)
        have h1 : K * X * (14 * X) = 14 * K * X ^ 2 := by ring
        have h2 : 14 * K * X ^ 2 ≤ 14 * K * X ^ 8 := mul_le_mul_of_nonneg_left hX28 (by positivity)
        have h3 : 14 * K * X ^ 8 ≤ (14 * K * X ^ 8) * K_log := le_mul_of_one_le_right (by positivity) hKlog
        linarith only [hLk, h1, h2, h3]
      have hperT : (L_slot : ℝ) * (14 * (k_cs : ℝ)) + (m_max : ℝ) * (csOneOp : ℝ) ≤ 2 ^ 78 * K * K_log * X ^ 8 := by
        nlinarith only [hLk8, hmCs, hX8, show 0 ≤ K * K_log * X ^ 8 by positivity]
      have hTm := mul_le_mul hT_le hperT (by positivity) (by positivity)
      have hX9 : 256 * X * (2 ^ 78 * K * K_log * X ^ 8) = 2 ^ 86 * K * K_log * X ^ 9 := by ring
      push_cast; linarith only [hTm, hX9]
    · simp; positivity
  push_cast
  have h1 : (sampOp : ℝ) ≤ 2 ^ 7 * K ^ 2 * K_log ^ 2 * X ^ 14 :=
    hsamp.trans (mul_le_mul_of_nonneg_left hX814 (by positivity))
  have h2 : (innerCheckOp : ℝ) ≤ 2 ^ 80 * K ^ 2 * K_log ^ 2 * X ^ 14 := by
    calc (innerCheckOp : ℝ) ≤ 2 ^ 80 * K * X ^ 14 := hinnerCheck
      _ ≤ 2 ^ 80 * (K ^ 2 * K_log ^ 2) * X ^ 14 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1Kl2 (by positivity)) (by positivity)
      _ = 2 ^ 80 * K ^ 2 * K_log ^ 2 * X ^ 14 := by ring
  have h3 : (csOp : ℝ) ≤ 2 ^ 86 * K ^ 2 * K_log ^ 2 * X ^ 14 := by
    calc (csOp : ℝ) ≤ 2 ^ 86 * (K * K_log) * X ^ 9 := by linarith only [hcs]
      _ ≤ 2 ^ 86 * (K ^ 2 * K_log ^ 2) * X ^ 14 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hK2Kl2 (by positivity)) hX914 (by positivity) (by positivity)
      _ = 2 ^ 86 * K ^ 2 * K_log ^ 2 * X ^ 14 := by ring
  nlinarith only [h1, h2, h3, show 0 ≤ K ^ 2 * K_log ^ 2 * X ^ 14 by positivity]

/-- Full large-branch realized ops polynomial bound combining Parts 1 and 2 (`≤ 2^91 K^2 K_log^2 X^15`). -/
private lemma largeRealizedRAMOps_poly
    (n M L aExp V_J T kMed p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs : ℕ)
    (isMain1 : Bool) (K K_log X : ℝ)
    (hK : 1 ≤ K) (hKlog : 1 ≤ K_log) (hX_ge4 : 4 ≤ X)
    (hn_X : (n : ℝ) ≤ X) (hM_X : (M : ℝ) ≤ X) (hL_X : (L : ℝ) ≤ X)
    (hm_max_X : (m_max : ℝ) ≤ 2 * X) (hk_cs_X : (k_cs : ℝ) ≤ X)
    (haExp_le : (aExp : ℝ) ≤ 16 * X) (hb_le : ((2 * kMed + 1 : ℕ) : ℝ) ≤ 6 * X)
    (hT_le : (T : ℝ) ≤ 256 * X) (hVJ_le : (V_J : ℝ) ≤ 2 ^ 65 * X ^ 5)
    (hVν_le : (V_ν : ℝ) ≤ 2 ^ 68 * X ^ 5)
    (hLslot_le : (L_slot : ℝ) ≤ K * X) (hCloop_le : (C_loop : ℝ) ≤ K * X ^ 6)
    (hpbits_le : (p_bits : ℝ) ≤ K * X)
    (hclogM : (Nat.clog 2 (max 2 M) : ℝ) ≤ X) (hclogL : (Nat.clog 2 (max 2 L) : ℝ) ≤ X)
    (hclogB : (Nat.clog 2 (max 2 (2 * kMed + 1)) : ℝ) ≤ 6 * X)
    (hclogV_plus : (Nat.clog 2 (V_J + 1) : ℝ) ≤ 30 * X)
    (hclogV_max : (Nat.clog 2 (max 2 (V_J + 1)) : ℝ) ≤ 30 * X)
    (hclogV : (Nat.clog 2 (max 2 V_J) : ℝ) ≤ 30 * X)
    (hclog2VJ : (Nat.clog 2 (max 2 (2 * V_J + 1)) : ℝ) ≤ 32 * X)
    (hclogVν_plus : (Nat.clog 2 (V_ν + 1) : ℝ) ≤ 35 * X)
    (hclogVν_max : (Nat.clog 2 (max 2 (V_ν + 1)) : ℝ) ≤ 35 * X)
    (hclogVν : (Nat.clog 2 (max 2 V_ν) : ℝ) ≤ 35 * X)
    (hclogN : (Nat.clog 2 (max 2 n) : ℝ) ≤ 2 * X)
    (hclogT : (Nat.clog 2 (max 2 T) : ℝ) ≤ 256 * X)
    (hwT_le : (Nat.clog 2 (T + 1) : ℝ) ≤ 257 * X)
    (hlogB : (Nat.clog 2 (max 2 B_coin_nat) : ℝ) ≤ K_log * X)
    (haddrLS : (Nat.clog 2 (max 2 L_slot) : ℝ) ≤ K_log * X)
    (hwy_le : (Nat.clog 2 (V_ν * L_slot + 1) : ℝ) ≤ K_log * X)
    (haddrMmax : (Nat.clog 2 (max 2 m_max) : ℝ) ≤ 2 * X)
    (hwBin : (Nat.clog 2 (max 2 (4 * k_cs + 1)) : ℝ) ≤ 5 * X) :
    (pauliLargeRAMOpsBound n M L aExp V_J T kMed p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs isMain1 : ℝ) ≤
      2 ^ 91 * K ^ 2 * K_log ^ 2 * X ^ 15 := by
  have hX1 : (1 : ℝ) ≤ X := by linarith only [hX_ge4]
  have hX814 : X ^ 8 ≤ X ^ 14 := pow_le_pow_right₀ hX1 (by omega)
  have hX415 : X ^ 4 ≤ X ^ 15 := pow_le_pow_right₀ hX1 (by omega)
  have hK2Kl2_ge1 : (1 : ℝ) ≤ K ^ 2 * K_log ^ 2 := by
    have h1 : (1 : ℝ) ≤ K ^ 2 := by nlinarith only [hK]
    have h2 : (1 : ℝ) ≤ K_log ^ 2 := by nlinarith only [hKlog]
    nlinarith only [h1, h2]
  obtain ⟨hpv, hfm⟩ := largeRealized_pilot_vote_med_poly n M L aExp V_J T kMed X hX_ge4 hn_X hM_X hL_X
    haExp_le hb_le hT_le hVJ_le hclogM hclogL hclogB hclogV_plus hclogV_max hclogV hclogN hclogT hwT_le
  have hsic := largeRealized_samp_inner_cs_poly n V_J T p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs
    isMain1 K K_log X hK hKlog hX_ge4 hn_X hm_max_X hk_cs_X hT_le hVν_le hLslot_le hCloop_le hpbits_le
    hclogN hclogV_plus hclog2VJ hclogVν_plus hclogVν_max hclogVν hlogB haddrLS hwy_le haddrMmax hwBin
  -- Reassemble the two halves cleanly via `let`-bound `rfl` + `omega` (zero term expansion!)
  let w_pilot := Nat.clog 2 (V_J + 1)
  let w_e := Nat.clog 2 (V_ν + 1)
  let w_m := aExp + 1
  let w_T := Nat.clog 2 (T + 1)
  let w_y := Nat.clog 2 (V_ν * L_slot + 1)
  let tallyOp := V_J * (max 1 (Nat.clog 2 (max 2 V_J) + 2 * n) +
      n * (2 * max 1 (Nat.clog 2 (max 2 n) + 2) + 3) + 4 * w_pilot + 1)
  let w_cmp := w_pilot + 2 * aExp + 4
  let actOp := 16 * w_cmp ^ 2 + 16 * w_cmp + 16 * w_pilot + 1
  let w_v := Nat.clog 2 (max 2 (V_J + 1))
  let w_s := max w_pilot (2 * aExp + 1)
  let w_t := 2 * w_s
  let w_p := max w_v (2 * w_m)
  let w_c := max (2 * w_p) w_t
  let magOp := 16 * w_s ^ 2 + 17 * w_pilot + w_m * (16 * w_m ^ 2 + 16 * w_p ^ 2 + 8 * w_c + 9 * w_m)
  let logB := Nat.clog 2 (max 2 B_coin_nat)
  let sampOp := C_loop * (16 * logB * (p_bits + logB + 2) + p_bits)
  let w_mul := max (Nat.clog 2 (max 2 (V_ν + 1)))
    (max (Nat.clog 2 (max 2 (2 * V_J + 1))) (max w_pilot w_e))
  let bellTallyE := V_ν * (max 1 (Nat.clog 2 (max 2 V_ν) + 2 * n) +
      n * (2 * max 1 (Nat.clog 2 (max 2 n) + 2) + 3) + 4 * w_e + 1)
  let qReadTallyE := V_ν * (max 1 (Nat.clog 2 (max 2 V_ν) + 1) + 4 * w_e + 1)
  let cmpOp := 32 * w_mul ^ 2 + 16 * w_mul + 16 * w_pilot + 25 * w_e + 3
  let termOp := 32 * w_mul ^ 2 + 16 * w_mul + 32 * w_pilot + 73 * w_e + 18
  let innerCheckOp := C_loop * (4 * m_max + m_max * (bellTallyE + cmpOp + 2 * qReadTallyE + termOp))
  let addrV := Nat.clog 2 (max 2 V_ν)
  let addrLS := Nat.clog 2 (max 2 L_slot)
  let addrMmax := Nat.clog 2 (max 2 m_max)
  let wBin := Nat.clog 2 (max 2 (4 * k_cs + 1))
  let slotCost := max 1 (addrMmax + wBin) + 2 * max 1 (addrMmax + 1) + max 1 (wBin + 1) + 8 * wBin + 3
  let csOneOp := V_ν * (max 1 (addrV + 1) + L_slot * (max 1 (addrLS + 1) + slotCost + 4 * w_y + 1)) +
      11 * w_e + 16 * w_y + 2
  let csOp := if isMain1 then T * (L_slot * (14 * k_cs) + m_max * csOneOp) else 0
  let addrL := Nat.clog 2 (max 2 L)
  let addrT := Nat.clog 2 (max 2 T)
  let voteOp := L * (T * (max 1 (addrT + 1) + max 1 (addrL + 2) + 4 * w_T) + 8 * w_T + max 1 (addrL + 1))
  let addrM := Nat.clog 2 (max 2 M)
  let addrB := Nat.clog 2 (max 2 (2 * kMed + 1))
  let wordW := aExp + 3
  let encOp := 2 * max 1 (addrL + 1) + max 1 (addrL + (aExp + 1)) + 34 * wordW
  let medOp := (2 * kMed + 1) ^ 2 * (10 * wordW + 2 + 2 * max 1 (addrB + wordW)) +
      (2 * kMed + 2) * max 1 (addrB + wordW)
  let finalMedOp := M * (max 1 (addrM + (addrL + 1)) + (2 * kMed + 1) * (encOp + max 1 (addrB + wordW)) +
      medOp + max 1 (addrM + wordW))
  have hnat : pauliLargeRAMOpsBound n M L aExp V_J T kMed p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs isMain1 =
      (2 * kMed + 1) * ((V_J * (2 * n) + L * (tallyOp + actOp + magOp) + voteOp) + (sampOp + innerCheckOp + csOp)) +
      finalMedOp := by
    change (2 * kMed + 1) * (V_J * (2 * n) + L * (tallyOp + actOp + magOp) + sampOp + innerCheckOp + csOp + voteOp) +
        finalMedOp = _
    congr 1; congr 1; omega
  rw [hnat, Nat.cast_add, Nat.cast_mul,
    Nat.cast_add (V_J * (2 * n) + L * (tallyOp + actOp + magOp) + voteOp) (sampOp + innerCheckOp + csOp)]
  have hpv14 : ((V_J * (2 * n) + L * (tallyOp + actOp + magOp) + voteOp : ℕ) : ℝ) ≤
      2 ^ 75 * K ^ 2 * K_log ^ 2 * X ^ 14 :=
    hpv.trans (mul_le_mul (by nlinarith only [hK2Kl2_ge1]) hX814 (by positivity) (by positivity))
  have hperRun : ((V_J * (2 * n) + L * (tallyOp + actOp + magOp) + voteOp : ℕ) : ℝ) +
      ((sampOp + innerCheckOp + csOp : ℕ) : ℝ) ≤ 2 ^ 88 * K ^ 2 * K_log ^ 2 * X ^ 14 := by
    have hsum := add_le_add hpv14 hsic
    nlinarith only [hsum, show 0 ≤ K ^ 2 * K_log ^ 2 * X ^ 14 by positivity]
  have hbMul := mul_le_mul hb_le hperRun (by positivity) (by positivity)
  have hX15 : 6 * X * (2 ^ 88 * K ^ 2 * K_log ^ 2 * X ^ 14) = 6 * 2 ^ 88 * K ^ 2 * K_log ^ 2 * X ^ 15 := by ring
  have hfm15 : (finalMedOp : ℝ) ≤ 2 ^ 17 * K ^ 2 * K_log ^ 2 * X ^ 15 :=
    hfm.trans (mul_le_mul (by nlinarith only [hK2Kl2_ge1]) hX415 (by positivity) (by positivity))
  nlinarith only [hbMul, hX15, hfm15, show 0 ≤ K ^ 2 * K_log ^ 2 * X ^ 15 by positivity]

/-- Scalar schedule parameter polynomial bounds for `pauli_realized_ram_ops_poly`. -/
private lemma pauli_realized_params_poly {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
    let L := labelSet.card
    let M₀ := max 2 L
    let d₀ := (pauliCommMatrix P).rank / 2
    let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
      (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    let Fδ : ℕ := 1 + Nat.ceil (Real.logb 2 (1 / δ))
    let kMed : ℕ := (Fδ / prm.J) / 2 + 1
    let K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
    let V_J := pauliV prm.a prm.J
    let T := 16 * prm.J / prm.ν
    let X : ℝ := (n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)
    L ≤ M ∧ (prm.aExp : ℝ) ≤ 16 * X ∧ ((2 * kMed + 1 : ℕ) : ℝ) ≤ 6 * X ∧
    (T : ℝ) ≤ 256 * X ∧ (K_dir : ℝ) ≤ 2 ^ 18 * X ^ 3 ∧ (V_J : ℝ) ≤ 2 ^ 65 * X ^ 5 := by
  intro labelSet L M₀ d₀ prm Fδ kMed K_dir V_J T X
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hεinv_gt1 : (1 : ℝ) < ε⁻¹ := one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩
  have hpl_ge1 : (1 : ℝ) ≤ paperLog (1 / δ) := paperLog_ge_one _
  have hX_ge4 : (4 : ℝ) ≤ X := by dsimp only [X]; linarith only [hn0, hM_r, hεinv_gt1, hpl_ge1]
  have hX1 : (1 : ℝ) ≤ X := by linarith only [hX_ge4]
  have hX1_pow : ∀ k : ℕ, (1 : ℝ) ≤ X ^ k := fun k => one_le_pow₀ hX1
  have hM_X : (M : ℝ) ≤ X := by dsimp only [X]; linarith only [hn0, hεinv_gt1, hpl_ge1]
  have hεX : ε⁻¹ ≤ X := by dsimp only [X]; linarith only [hn0, hM_r, hpl_ge1]
  have hplX : paperLog (1 / δ) ≤ X := by dsimp only [X]; linarith only [hn0, hM_r, hεinv_gt1]
  have hL_le_M : L ≤ M := (Finset.card_le_card (Finset.erase_subset _ _)).trans
    (by simpa using Finset.card_image_le (f := P) (s := Finset.univ))
  have hM₀_le_M : M₀ ≤ M := max_le hM hL_le_M
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_inv_le : prm.a⁻¹ ≤ 16 * X := by
    have h1 : min ε (1 / 2) / 8 < prm.a := prm.ha_ge
    have hmin : ε / 2 ≤ min ε (1 / 2) := le_min (by linarith only [hε0]) (by linarith only [hε1])
    have h := inv_anti₀ (by positivity) (show ε / 16 ≤ prm.a by linarith only [h1, hmin])
    rw [inv_div] at h
    have hdiv : (16 : ℝ) / ε = 16 * ε⁻¹ := div_eq_mul_inv 16 ε
    linarith only [h, hdiv, hεX]
  have haExp_le : (prm.aExp : ℝ) ≤ 16 * X := by
    have hpow : ((2 ^ prm.aExp : ℕ) : ℝ) = prm.a⁻¹ := by
      rw [prm.ha_eq, _root_.zpow_neg, zpow_natCast, inv_inv]; norm_cast
    have hle : (prm.aExp : ℝ) ≤ ((2 ^ prm.aExp : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
    linarith only [hle, hpow, ha_inv_le]
  have hJ_le : (prm.J : ℝ) ≤ 16 * X := by
    have hM₀_R : (prm.M₀ : ℝ) ≤ X := by
      rw [prm.hM₀_eq]; exact le_trans (by exact_mod_cast max_le hM hM₀_le_M) hM_X
    have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * X := by linarith only [hM₀_R, hX1]
    have hlb : Real.logb 2 (2 * (prm.M₀ : ℝ) + 2) ≤ 4 * X :=
      (Real.logb_le_logb_of_le one_lt_two (by positivity) h2M).trans
        (exact_logb_two_le_self (by linarith only [hX1]))
    linarith only [prm.hJ_lt, hlb]
  have hFδ_le : (Fδ : ℝ) ≤ 4 * X := by
    have h1δ : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith only [hδ1]
    have hlog_le : Real.logb 2 (1 / δ) ≤ paperLog (1 / δ) := logb_two_le_paperLog _
    have hlog_nn : 0 ≤ Real.logb 2 (1 / δ) := Real.logb_nonneg one_lt_two (by linarith only [h1δ])
    have hceil := Nat.ceil_lt_add_one hlog_nn
    dsimp only [Fδ]; push_cast; linarith only [hceil, hlog_le, hplX, hX_ge4]
  have hb_le : ((2 * kMed + 1 : ℕ) : ℝ) ≤ 6 * X := by
    have hb_nat : 2 * kMed + 1 ≤ Fδ + 3 := by
      dsimp only [kMed]; have := Nat.div_le_self Fδ prm.J; omega
    have hb_R : ((2 * kMed + 1 : ℕ) : ℝ) ≤ (Fδ : ℝ) + 3 := by exact_mod_cast hb_nat
    linarith only [hb_R, hFδ_le, hX_ge4]
  have hT_le : (T : ℝ) ≤ 256 * X := by
    have hT_R : (T : ℝ) ≤ 16 * (prm.J : ℝ) := by exact_mod_cast Nat.div_le_self (16 * prm.J) prm.ν
    linarith only [hT_R, hJ_le]
  have hKdir_le : (K_dir : ℝ) ≤ 2 ^ 18 * X ^ 3 := by
    dsimp only [K_dir]
    have harg : 40 * (prm.J : ℝ) / prm.a ^ 2 ≤ 40 * 16 * 256 * X ^ 3 := by
      rw [div_eq_mul_inv, ← inv_pow]
      have ha2 : prm.a⁻¹ ^ 2 ≤ 256 * X ^ 2 := by
        have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_le 2
        have h2 : (16 * X) ^ 2 = 256 * X ^ 2 := by ring
        linarith only [h1, h2]
      have hmul := mul_le_mul hJ_le ha2 (by positivity) (by positivity)
      have h3 : (16 * X) * (256 * X ^ 2) = 16 * 256 * X ^ 3 := by ring
      linarith only [hmul, h3]
    have hc := ceil_le_poly hX1 (by positivity : (0 : ℝ) ≤ 40 * 16 * 256) harg
    rw [Nat.cast_max]; push_cast
    exact max_le (by linarith only [hX1_pow 3]) (by linarith only [hc, hX1_pow 3])
  have hVJ_le : (V_J : ℝ) ≤ 2 ^ 65 * X ^ 5 := by
    dsimp only [V_J, pauliV]
    have harg : (4096 : ℝ) * (prm.J : ℝ) / ((pauliC1 * prm.a) * prm.a) ^ 2 ≤
        4096 * 16 * (65536 : ℝ) ^ 2 * 16 ^ 4 * X ^ 5 := by
      have hden : ((pauliC1 * prm.a) * prm.a) ^ 2 = ((65536 : ℝ) ^ 2)⁻¹ * (prm.a⁻¹ ^ 4)⁻¹ := by
        unfold pauliC1; field_simp [ha_pos.ne']
      rw [hden, div_eq_mul_inv, mul_inv, inv_inv, inv_inv]
      have ha4 : prm.a⁻¹ ^ 4 ≤ 16 ^ 4 * X ^ 4 := by
        have h1 : prm.a⁻¹ ^ 4 ≤ (16 * X) ^ 4 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_le 4
        rwa [mul_pow] at h1
      have hJ4 := mul_le_mul hJ_le ha4 (by positivity) (by positivity)
      have hX5 : (16 * X) * (16 ^ 4 * X ^ 4) = 16 * 16 ^ 4 * X ^ 5 := by ring
      have hJ4' : (prm.J : ℝ) * prm.a⁻¹ ^ 4 ≤ 16 * 16 ^ 4 * X ^ 5 := by linarith only [hJ4, hX5]
      calc (4096 : ℝ) * (prm.J : ℝ) * ((65536 : ℝ) ^ 2 * prm.a⁻¹ ^ 4)
          = (4096 * (65536 : ℝ) ^ 2) * ((prm.J : ℝ) * prm.a⁻¹ ^ 4) := by ring
        _ ≤ (4096 * (65536 : ℝ) ^ 2) * (16 * 16 ^ 4 * X ^ 5) :=
            mul_le_mul_of_nonneg_left hJ4' (by positivity)
        _ = 4096 * 16 * (65536 : ℝ) ^ 2 * 16 ^ 4 * X ^ 5 := by ring
    have hc := ceil_le_poly hX1 (by positivity) harg
    rw [Nat.cast_max]; push_cast
    exact max_le (by linarith only [hX1_pow 5]) (by linarith only [hc, hX1_pow 5])
  exact ⟨hL_le_M, haExp_le, hb_le, hT_le, hKdir_le, hVJ_le⟩

/-- `Nat.clog 2` width bounds derived from scalar parameter bounds. -/
private lemma pauli_realized_clogs_poly (n M L K_dir V_J T kMed : ℕ) (X : ℝ)
    (hM : 2 ≤ M) (hL_le_M : L ≤ M) (hX_ge4 : 4 ≤ X) (hn_X : (n : ℝ) ≤ X) (hM_X : (M : ℝ) ≤ X)
    (hb_le : ((2 * kMed + 1 : ℕ) : ℝ) ≤ 6 * X) (hT_le : (T : ℝ) ≤ 256 * X)
    (hKdir_le : (K_dir : ℝ) ≤ 2 ^ 18 * X ^ 3) (hVJ_le : (V_J : ℝ) ≤ 2 ^ 65 * X ^ 5) :
    (Nat.clog 2 (max 2 M) : ℝ) ≤ X ∧ (Nat.clog 2 (max 2 L) : ℝ) ≤ X ∧
    (Nat.clog 2 (max 2 (2 * kMed + 1)) : ℝ) ≤ 6 * X ∧
    (Nat.clog 2 (K_dir + 1) : ℝ) ≤ 25 * X ∧ (Nat.clog 2 (max 2 K_dir) : ℝ) ≤ 25 * X ∧
    (Nat.clog 2 (V_J + 1) : ℝ) ≤ 30 * X ∧ (Nat.clog 2 (max 2 (V_J + 1)) : ℝ) ≤ 30 * X ∧
    (Nat.clog 2 (max 2 V_J) : ℝ) ≤ 30 * X ∧ (Nat.clog 2 (max 2 n) : ℝ) ≤ 2 * X ∧
    (Nat.clog 2 (max 2 T) : ℝ) ≤ 256 * X ∧ (Nat.clog 2 (T + 1) : ℝ) ≤ 257 * X := by
  have hX1 : (1 : ℝ) ≤ X := by linarith only [hX_ge4]
  have hX1_pow : ∀ k : ℕ, (1 : ℝ) ≤ X ^ k := fun k => one_le_pow₀ hX1
  have hclogM : (Nat.clog 2 (max 2 M) : ℝ) ≤ X := by
    have hle : Nat.clog 2 (max 2 M) ≤ M := (exact_clog_two_le_self _).trans (max_le hM le_rfl)
    exact (by exact_mod_cast hle : (Nat.clog 2 (max 2 M) : ℝ) ≤ M).trans hM_X
  have hclogL : (Nat.clog 2 (max 2 L) : ℝ) ≤ X := by
    have hle : Nat.clog 2 (max 2 L) ≤ M := (exact_clog_two_le_self _).trans (max_le hM hL_le_M)
    exact (by exact_mod_cast hle : (Nat.clog 2 (max 2 L) : ℝ) ≤ M).trans hM_X
  have hclogB : (Nat.clog 2 (max 2 (2 * kMed + 1)) : ℝ) ≤ 6 * X := by
    have h1 : (Nat.clog 2 (max 2 (2 * kMed + 1)) : ℝ) ≤ ((max 2 (2 * kMed + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (exact_clog_two_le_self _)
    rw [Nat.cast_max] at h1; push_cast at h1; push_cast at hb_le
    exact h1.trans (max_le (by linarith only [hX_ge4]) hb_le)
  have hclogK_plus : (Nat.clog 2 (K_dir + 1) : ℝ) ≤ 25 * X := by
    have hle : ((K_dir + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 19 * X ^ 3 := by
      push_cast; linarith only [hKdir_le, hX1_pow 3]
    have h := clog_two_le_of_le_pow_mul hX1 hle
    push_cast at h; linarith only [h, hX_ge4]
  have hclogK : (Nat.clog 2 (max 2 K_dir) : ℝ) ≤ 25 * X := by
    have hle : ((max 2 K_dir : ℕ) : ℝ) ≤ (2 : ℝ) ^ 19 * X ^ 3 := by
      rw [Nat.cast_max]; push_cast
      exact max_le (by linarith only [hX1_pow 3]) (by linarith only [hKdir_le, hX1_pow 3])
    have h := clog_two_le_of_le_pow_mul hX1 hle
    push_cast at h; linarith only [h, hX_ge4]
  have hclogV_plus : (Nat.clog 2 (V_J + 1) : ℝ) ≤ 30 * X := by
    have hle : ((V_J + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 66 * X ^ 5 := by
      push_cast; linarith only [hVJ_le, hX1_pow 5]
    have h := clog_two_le_of_le_pow_mul hX1 hle
    push_cast at h; linarith only [h, hX_ge4]
  have hclogV_max : (Nat.clog 2 (max 2 (V_J + 1)) : ℝ) ≤ 30 * X := by
    have hle : ((max 2 (V_J + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ 66 * X ^ 5 := by
      rw [Nat.cast_max]; push_cast
      exact max_le (by linarith only [hX1_pow 5]) (by linarith only [hVJ_le, hX1_pow 5])
    have h := clog_two_le_of_le_pow_mul hX1 hle
    push_cast at h; linarith only [h, hX_ge4]
  have hclogV : (Nat.clog 2 (max 2 V_J) : ℝ) ≤ 30 * X := by
    have hle : ((max 2 V_J : ℕ) : ℝ) ≤ (2 : ℝ) ^ 66 * X ^ 5 := by
      rw [Nat.cast_max]; push_cast
      exact max_le (by linarith only [hX1_pow 5]) (by linarith only [hVJ_le, hX1_pow 5])
    have h := clog_two_le_of_le_pow_mul hX1 hle
    push_cast at h; linarith only [h, hX_ge4]
  have hclogN : (Nat.clog 2 (max 2 n) : ℝ) ≤ 2 * X := by
    have h1 : (Nat.clog 2 (max 2 n) : ℝ) ≤ ((max 2 n : ℕ) : ℝ) :=
      Nat.cast_le.mpr (exact_clog_two_le_self _)
    rw [Nat.cast_max] at h1; push_cast at h1
    exact h1.trans (max_le (by linarith only [hX_ge4]) (by linarith only [hn_X, hX1]))
  have hclogT : (Nat.clog 2 (max 2 T) : ℝ) ≤ 256 * X := by
    have h1 : (Nat.clog 2 (max 2 T) : ℝ) ≤ ((max 2 T : ℕ) : ℝ) :=
      Nat.cast_le.mpr (exact_clog_two_le_self _)
    rw [Nat.cast_max] at h1; push_cast at h1
    exact h1.trans (max_le (by linarith only [hX_ge4]) hT_le)
  have hwT_le : (Nat.clog 2 (T + 1) : ℝ) ≤ 257 * X := by
    have h1 : (Nat.clog 2 (T + 1) : ℝ) ≤ ((T + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (exact_clog_two_le_self (T + 1))
    push_cast at h1; linarith only [h1, hT_le, hX1]
  exact ⟨hclogM, hclogL, hclogB, hclogK_plus, hclogK, hclogV_plus, hclogV_max, hclogV, hclogN, hclogT, hwT_le⟩

/-- Extra `Nat.clog 2` width bounds for Gap 2 inner-loop / CountSketch controllers. -/
private lemma pauli_realized_extra_clogs_poly
    (V_J V_ν L_slot B_coin_nat m_max k_cs : ℕ) (K X : ℝ)
    (hK : 1 ≤ K) (hX_ge4 : 4 ≤ X)
    (hm_max_X : (m_max : ℝ) ≤ 2 * X) (hk_cs_X : (k_cs : ℝ) ≤ X)
    (hVJ_le : (V_J : ℝ) ≤ 2 ^ 65 * X ^ 5) (hVν_le : (V_ν : ℝ) ≤ 2 ^ 68 * X ^ 5)
    (hLslot_le : (L_slot : ℝ) ≤ K * X) (hBcoin_le : (B_coin_nat : ℝ) ≤ K * X ^ 9) :
    let K_log : ℝ := (Nat.clog 2 (Nat.ceil K) : ℝ) + 120
    (Nat.clog 2 (max 2 (2 * V_J + 1)) : ℝ) ≤ 32 * X ∧
    (Nat.clog 2 (V_ν + 1) : ℝ) ≤ 35 * X ∧
    (Nat.clog 2 (max 2 (V_ν + 1)) : ℝ) ≤ 35 * X ∧
    (Nat.clog 2 (max 2 V_ν) : ℝ) ≤ 35 * X ∧
    (Nat.clog 2 (max 2 B_coin_nat) : ℝ) ≤ K_log * X ∧
    (Nat.clog 2 (max 2 L_slot) : ℝ) ≤ K_log * X ∧
    (Nat.clog 2 (V_ν * L_slot + 1) : ℝ) ≤ K_log * X ∧
    (Nat.clog 2 (max 2 m_max) : ℝ) ≤ 2 * X ∧
    (Nat.clog 2 (max 2 (4 * k_cs + 1)) : ℝ) ≤ 5 * X := by
  intro K_log
  have hX1 : (1 : ℝ) ≤ X := by linarith only [hX_ge4]
  have hX1_pow : ∀ k : ℕ, (1 : ℝ) ≤ X ^ k := fun k => one_le_pow₀ hX1
  have hclogK_nn : (0 : ℝ) ≤ (Nat.clog 2 (Nat.ceil K) : ℝ) := Nat.cast_nonneg _
  have hclog2VJ : (Nat.clog 2 (max 2 (2 * V_J + 1)) : ℝ) ≤ 32 * X := by
    have hle : ((max 2 (2 * V_J + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ 67 * X ^ 5 := by
      rw [Nat.cast_max]; push_cast
      exact max_le (by linarith only [hX1_pow 5]) (by linarith only [hVJ_le, hX1_pow 5])
    have h := clog_two_le_of_le_pow_mul hX1 hle
    push_cast at h; linarith only [h, hX_ge4]
  have hclogVν_plus : (Nat.clog 2 (V_ν + 1) : ℝ) ≤ 35 * X := by
    have hle : ((V_ν + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 69 * X ^ 5 := by
      push_cast; linarith only [hVν_le, hX1_pow 5]
    have h := clog_two_le_of_le_pow_mul hX1 hle
    push_cast at h; linarith only [h, hX_ge4]
  have hclogVν_max : (Nat.clog 2 (max 2 (V_ν + 1)) : ℝ) ≤ 35 * X := by
    have hle : ((max 2 (V_ν + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ 69 * X ^ 5 := by
      rw [Nat.cast_max]; push_cast
      exact max_le (by linarith only [hX1_pow 5]) (by linarith only [hVν_le, hX1_pow 5])
    have h := clog_two_le_of_le_pow_mul hX1 hle
    push_cast at h; linarith only [h, hX_ge4]
  have hclogVν : (Nat.clog 2 (max 2 V_ν) : ℝ) ≤ 35 * X := by
    have hle : ((max 2 V_ν : ℕ) : ℝ) ≤ (2 : ℝ) ^ 69 * X ^ 5 := by
      rw [Nat.cast_max]; push_cast
      exact max_le (by linarith only [hX1_pow 5]) (by linarith only [hVν_le, hX1_pow 5])
    have h := clog_two_le_of_le_pow_mul hX1 hle
    push_cast at h; linarith only [h, hX_ge4]
  have hlogB : (Nat.clog 2 (max 2 B_coin_nat) : ℝ) ≤ K_log * X := by
    have h2K : (2 : ℝ) ≤ K * X ^ 9 := by
      have h9 : (4 : ℝ) ≤ X ^ 9 := by
        have h1 : X ^ 1 ≤ X ^ 9 := pow_le_pow_right₀ hX1 (by omega)
        rw [pow_one] at h1; linarith only [h1, hX_ge4]
      nlinarith only [hK, h9]
    have hle : ((max 2 B_coin_nat : ℕ) : ℝ) ≤ K * X ^ 9 := by
      rw [Nat.cast_max]; push_cast; exact max_le h2K hBcoin_le
    have h := clog_two_le_of_le_const_mul hX1 hle
    push_cast at h; dsimp only [K_log]; nlinarith only [h, hX1, hX_ge4, hclogK_nn]
  have haddrLS : (Nat.clog 2 (max 2 L_slot) : ℝ) ≤ K_log * X := by
    have hle : ((max 2 L_slot : ℕ) : ℝ) ≤ K * X ^ 1 := by
      rw [Nat.cast_max]; push_cast; rw [pow_one]; exact max_le (by nlinarith only [hK, hX_ge4]) hLslot_le
    have h := clog_two_le_of_le_const_mul hX1 hle
    push_cast at h; dsimp only [K_log]; nlinarith only [h, hX1, hX_ge4, hclogK_nn]
  have hwy_le : (Nat.clog 2 (V_ν * L_slot + 1) : ℝ) ≤ K_log * X := by
    have hK_pow : K ≤ (2 : ℝ) ^ Nat.clog 2 (Nat.ceil K) :=
      (Nat.le_ceil K).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) (Nat.ceil K))
    have hle1 : ((V_ν * L_slot + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 69 * K * X ^ 6 := by
      push_cast
      have hm := mul_le_mul hVν_le hLslot_le (Nat.cast_nonneg _) (by positivity)
      have heq : (2 : ℝ) ^ 68 * X ^ 5 * (K * X) = (2 : ℝ) ^ 68 * K * X ^ 6 := by ring
      have hKX6 : (1 : ℝ) ≤ K * X ^ 6 := by nlinarith only [hK, hX1_pow 6]
      linarith only [hm, heq, hKX6]
    have hle2 : ((V_ν * L_slot + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (69 + Nat.clog 2 (Nat.ceil K)) * X ^ 6 := by
      refine hle1.trans ?_
      rw [pow_add]
      have h1 := mul_le_mul_of_nonneg_left hK_pow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 69)
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have h := clog_two_le_of_le_pow_mul hX1 hle2
    push_cast at h; dsimp only [K_log]; nlinarith only [h, hX1, hX_ge4, hclogK_nn]
  have haddrMmax : (Nat.clog 2 (max 2 m_max) : ℝ) ≤ 2 * X := by
    have h1 : (Nat.clog 2 (max 2 m_max) : ℝ) ≤ ((max 2 m_max : ℕ) : ℝ) :=
      Nat.cast_le.mpr (exact_clog_two_le_self _)
    rw [Nat.cast_max] at h1; push_cast at h1
    exact h1.trans (max_le (by linarith only [hX_ge4]) hm_max_X)
  have hwBin : (Nat.clog 2 (max 2 (4 * k_cs + 1)) : ℝ) ≤ 5 * X := by
    have h1 : (Nat.clog 2 (max 2 (4 * k_cs + 1)) : ℝ) ≤ ((max 2 (4 * k_cs + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (exact_clog_two_le_self _)
    rw [Nat.cast_max] at h1; push_cast at h1
    exact h1.trans (max_le (by linarith only [hX_ge4]) (by linarith only [hk_cs_X, hX1]))
  exact ⟨hclog2VJ, hclogVν_plus, hclogVν_max, hclogVν, hlogB, haddrLS, hwy_le, haddrMmax, hwBin⟩

/-- Abstract-parameter polynomial combiner (no `Classical.choice` in scope, keeping heartbeats minimal). -/
private lemma pauli_realized_ram_ops_poly_of_params
    {n M L aExp K_dir V_J T kMed p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs : ℕ}
    (P : Fin M → PauliString n) (isMain1 : Bool) (K X : ℝ)
    (hM : 2 ≤ M) (hL_le_M : L ≤ M) (hK : 1 ≤ K) (hX_ge4 : 4 ≤ X)
    (hn_X : (n : ℝ) ≤ X) (hM_X : (M : ℝ) ≤ X)
    (haExp_le : (aExp : ℝ) ≤ 16 * X) (hb_le : ((2 * kMed + 1 : ℕ) : ℝ) ≤ 6 * X)
    (hT_le : (T : ℝ) ≤ 256 * X) (hKdir_le : (K_dir : ℝ) ≤ 2 ^ 18 * X ^ 3)
    (hVJ_le : (V_J : ℝ) ≤ 2 ^ 65 * X ^ 5)
    (hm_max_X : (m_max : ℝ) ≤ 2 * X) (hk_cs_X : (k_cs : ℝ) ≤ X)
    (hVν_le : (V_ν : ℝ) ≤ 2 ^ 68 * X ^ 5)
    (hLslot_le : (L_slot : ℝ) ≤ K * X) (hCloop_le : (C_loop : ℝ) ≤ K * X ^ 6)
    (hBcoin_le : (B_coin_nat : ℝ) ≤ K * X ^ 9) (hpbits_le : (p_bits : ℝ) ≤ K * X) :
    let K_log : ℝ := (Nat.clog 2 (Nat.ceil K) : ℝ) + 120
    (((ramPauliDedupMapAndRank n M P).cost.totalOps +
      pauliDirectOpsBound n M L K_dir kMed +
      pauliLargeRAMOpsBound n M L aExp V_J T kMed p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs isMain1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ 93 * K ^ 2 * K_log ^ 2 * X ^ 15 := by
  intro K_log
  have hX1 : (1 : ℝ) ≤ X := by linarith only [hX_ge4]
  have hX1_pow : ∀ k : ℕ, (1 : ℝ) ≤ X ^ k := fun k => one_le_pow₀ hX1
  have hL_X : (L : ℝ) ≤ X := le_trans (by exact_mod_cast hL_le_M) hM_X
  have hKlog_ge1 : (1 : ℝ) ≤ K_log := by dsimp only [K_log]; linarith only [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (Nat.ceil K))]
  have hK2Kl2_ge1 : (1 : ℝ) ≤ K ^ 2 * K_log ^ 2 := by
    have h1 : (1 : ℝ) ≤ K ^ 2 := by nlinarith only [hK]
    have h2 : (1 : ℝ) ≤ K_log ^ 2 := by nlinarith only [hKlog_ge1]
    exact one_le_mul_of_one_le_of_one_le h1 h2
  obtain ⟨hclogM, hclogL, hclogB, hclogK_plus, hclogK, hclogV_plus, hclogV_max, hclogV, hclogN, hclogT, hwT_le⟩ :=
    pauli_realized_clogs_poly n M L K_dir V_J T kMed X hM hL_le_M hX_ge4 hn_X hM_X hb_le hT_le hKdir_le hVJ_le
  obtain ⟨hclog2VJ, hclogVν_plus, hclogVν_max, hclogVν, hlogB, haddrLS, hwy_le, haddrMmax, hwBin⟩ :=
    pauli_realized_extra_clogs_poly V_J V_ν L_slot B_coin_nat m_max k_cs K X hK hX_ge4
      hm_max_X hk_cs_X hVJ_le hVν_le hLslot_le hBcoin_le
  have hX415 : X ^ 4 ≤ X ^ 15 := pow_le_pow_right₀ hX1 (by omega)
  have hX715 : X ^ 7 ≤ X ^ 15 := pow_le_pow_right₀ hX1 (by omega)
  have hinit_le : ((ramPauliDedupMapAndRank n M P).cost.totalOps : ℝ) ≤ 2 ^ 12 * X ^ 4 := by
    have h2 : ((ramPauliDedupMapAndRank n M P).cost.totalOps : ℝ) ≤
        50 * ((M : ℝ) + 1) ^ 3 * ((Nat.clog 2 (max 2 M) : ℝ) + (n : ℝ) + 2) := by
      exact_mod_cast ramPauliDedupMapAndRank_totalOps_le n M P
    have hM1 : (M : ℝ) + 1 ≤ 2 * X := by linarith only [hM_X, hX1]
    have hM1_3 : ((M : ℝ) + 1) ^ 3 ≤ 8 * X ^ 3 := by
      have ha := pow_le_pow_left₀ (by positivity) hM1 3
      have hb : (2 * X) ^ 3 = 8 * X ^ 3 := by ring
      linarith only [ha, hb]
    have hK' : (Nat.clog 2 (max 2 M) : ℝ) + (n : ℝ) + 2 ≤ 4 * X := by linarith only [hclogM, hn_X, hX1]
    have hmul := mul_le_mul hM1_3 hK' (by positivity) (by positivity)
    have hX4 : 8 * X ^ 3 * (4 * X) = 32 * X ^ 4 := by ring
    exact h2.trans (by linarith only [hmul, hX4, hX1_pow 4])
  have hdir_le : (pauliDirectOpsBound n M L K_dir kMed : ℝ) ≤ 2 ^ 35 * X ^ 7 :=
    directRealizedOps_poly n M L K_dir kMed X hX_ge4 hn_X hM_X
      hL_X hb_le hKdir_le hclogM hclogL hclogB hclogK_plus hclogK
  have hlg_le : (pauliLargeRAMOpsBound n M L aExp V_J T kMed p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs isMain1 : ℝ) ≤
      2 ^ 91 * K ^ 2 * K_log ^ 2 * X ^ 15 :=
    largeRealizedRAMOps_poly n M L aExp V_J T kMed p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs
      isMain1 K K_log X hK hKlog_ge1 hX_ge4 hn_X hM_X hL_X hm_max_X hk_cs_X
      haExp_le hb_le hT_le hVJ_le hVν_le hLslot_le hCloop_le hpbits_le
      hclogM hclogL hclogB hclogV_plus hclogV_max hclogV hclog2VJ hclogVν_plus hclogVν_max hclogVν
      hclogN hclogT hwT_le hlogB haddrLS hwy_le haddrMmax hwBin
  rw [Nat.cast_add, Nat.cast_add]
  refine (add_le_add (add_le_add hinit_le hdir_le) hlg_le).trans ?_
  set Y : ℝ := K ^ 2 * K_log ^ 2 * X ^ 15
  have hY_nn : 0 ≤ Y := by positivity
  have h1 : (2 : ℝ) ^ 12 * X ^ 4 ≤ (2 : ℝ) ^ 91 * Y := by
    calc (2 : ℝ) ^ 12 * X ^ 4 ≤ ((2 : ℝ) ^ 91 * (K ^ 2 * K_log ^ 2)) * X ^ 15 :=
          mul_le_mul (by nlinarith only [hK2Kl2_ge1]) hX415 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ 91 * Y := by dsimp only [Y]; ring
  have h2 : (2 : ℝ) ^ 35 * X ^ 7 ≤ (2 : ℝ) ^ 91 * Y := by
    calc (2 : ℝ) ^ 35 * X ^ 7 ≤ ((2 : ℝ) ^ 91 * (K ^ 2 * K_log ^ 2)) * X ^ 15 :=
          mul_le_mul (by nlinarith only [hK2Kl2_ge1]) hX715 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ 91 * Y := by dsimp only [Y]; ring
  have hlg_Y : (2 : ℝ) ^ 91 * K ^ 2 * K_log ^ 2 * X ^ 15 = (2 : ℝ) ^ 91 * Y := by dsimp only [Y]; ring
  have hgoal_Y : (2 : ℝ) ^ 93 * K ^ 2 * K_log ^ 2 * X ^ 15 = (2 : ℝ) ^ 93 * Y := by dsimp only [Y]; ring
  rw [hlg_Y, hgoal_Y]
  linarith only [h1, h2, hY_nn]

/-- Polynomial upper bound on `(ramPauliDedupMapAndRank n M P).cost.totalOps +
    pauliDirectOpsBound + pauliLargeRAMOpsBound` for BOTH Main 1 and E.4! -/
private lemma pauli_realized_ram_ops_poly {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs : ℕ) (isMain1 : Bool) (K : ℝ)
    (hK : 1 ≤ K)
    (hm_max_X : (m_max : ℝ) ≤ 2 * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)))
    (hk_cs_X : (k_cs : ℝ) ≤ (n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ))
    (hVν_le : (V_ν : ℝ) ≤ 2 ^ 68 * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ 5)
    (hLslot_le : (L_slot : ℝ) ≤ K * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)))
    (hCloop_le : (C_loop : ℝ) ≤ K * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ 6)
    (hBcoin_le : (B_coin_nat : ℝ) ≤ K * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ 9)
    (hpbits_le : (p_bits : ℝ) ≤ K * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ))) :
    let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
    let L := labelSet.card
    let M₀ := max 2 L
    let d₀ := (pauliCommMatrix P).rank / 2
    let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
      (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    let Fδ : ℕ := 1 + Nat.ceil (Real.logb 2 (1 / δ))
    let kMed : ℕ := (Fδ / prm.J) / 2 + 1
    let K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
    let V_J := pauliV prm.a prm.J
    let T := 16 * prm.J / prm.ν
    let X : ℝ := (n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)
    let K_log : ℝ := (Nat.clog 2 (Nat.ceil K) : ℝ) + 120
    (((ramPauliDedupMapAndRank n M P).cost.totalOps +
      pauliDirectOpsBound n M L K_dir kMed +
      pauliLargeRAMOpsBound n M L prm.aExp V_J T kMed p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs isMain1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ 93 * K ^ 2 * K_log ^ 2 * X ^ 15 := by
  intro labelSet L M₀ d₀ prm Fδ kMed K_dir V_J T X K_log
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hεinv_gt1 : (1 : ℝ) < ε⁻¹ := one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩
  have hpl_ge1 : (1 : ℝ) ≤ paperLog (1 / δ) := paperLog_ge_one _
  have hX_ge4 : (4 : ℝ) ≤ X := by dsimp only [X]; linarith only [hn0, hM_r, hεinv_gt1, hpl_ge1]
  have hn_X : (n : ℝ) ≤ X := by dsimp only [X]; linarith only [hM_r, hεinv_gt1, hpl_ge1]
  have hM_X : (M : ℝ) ≤ X := by dsimp only [X]; linarith only [hn0, hεinv_gt1, hpl_ge1]
  obtain ⟨hL_le_M, haExp_le, hb_le, hT_le, hKdir_le, hVJ_le⟩ :=
    pauli_realized_params_poly hM P hε0 hε1 hδ0 hδ1
  exact pauli_realized_ram_ops_poly_of_params P isMain1 K X hM hL_le_M hK hX_ge4 hn_X hM_X
    haExp_le hb_le hT_le hKdir_le hVJ_le hm_max_X hk_cs_X hVν_le hLslot_le hCloop_le hBcoin_le hpbits_le

/-- Shared schedule bounds for BOTH Main 1 and E.4 extra Gap 2 parameters (`m_max`, `V_ν`,
    `t_min⁻¹`, `pauliS`, `T * (2^hExp)^3`, `2^(8*J)`, `a⁻¹^4`), parameterized cleanly by `prm` and `X`. -/
private lemma pauli_shared_extra_bounds {M M₀ d₀ : ℕ} {ε X : ℝ}
    (prm : PairNoCapParams M₀ d₀ (min ε (1 / 2)))
    (hM : 2 ≤ M) (hM₀_ge2 : 2 ≤ M₀) (hM₀_le_M : M₀ ≤ M) (hd₀_le_M : d₀ ≤ M)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hX_ge4 : 4 ≤ X) (hM_X : (M : ℝ) ≤ X) (hεX : ε⁻¹ ≤ X) :
    let T := 16 * prm.J / prm.ν
    let m_max := 2 * M₀
    let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
    (m_max : ℝ) ≤ 2 * X ∧
    (pauliV prm.a prm.ν : ℝ) ≤ 2 ^ 68 * X ^ 5 ∧
    t_min⁻¹ ≤ ((2 : ℝ) ^ 73 / pauliC1) * X ^ 5 ∧
    (pauliS prm.a : ℝ) ≤ (256 * (2 : ℝ) ^ 18 * 256) * X ^ 2 ∧
    (T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 32768 * X ^ 2 ∧
    (2 : ℝ) ^ (8 * prm.J) ≤ (4 * X) ^ 32 ∧
    prm.a⁻¹ ^ 4 ≤ 65536 * X ^ 4 ∧
    0 < t_min := by
  intro T m_max t_min
  have hX1 : (1 : ℝ) ≤ X := by linarith only [hX_ge4]
  have hX1_pow : ∀ k : ℕ, (1 : ℝ) ≤ X ^ k := fun k => one_le_pow₀ hX1
  have hM₀_X : (M₀ : ℝ) ≤ X := le_trans (by exact_mod_cast hM₀_le_M) hM_X
  have hm_max_X : (m_max : ℝ) ≤ 2 * X := by dsimp only [m_max]; push_cast; linarith only [hM₀_X]
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_le8 : prm.a ≤ 1 / 8 := le_trans prm.ha_le (by linarith only [min_le_right ε (1 / 2 : ℝ)])
  have ha_inv_X : prm.a⁻¹ ≤ 16 * X := by
    have h1 : min ε (1 / 2) / 8 < prm.a := prm.ha_ge
    have hmin : ε / 2 ≤ min ε (1 / 2) := le_min (by linarith only [hε0]) (by linarith only [hε1])
    have h := inv_anti₀ (by positivity) (show ε / 16 ≤ prm.a by linarith only [h1, hmin])
    rw [inv_div] at h
    linarith only [h, show (16 : ℝ) / ε = 16 * ε⁻¹ from div_eq_mul_inv 16 ε, hεX]
  have ha2_X : prm.a⁻¹ ^ 2 ≤ 256 * X ^ 2 := by
    have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_X 2
    rw [mul_pow, show (16 : ℝ) ^ 2 = 256 by norm_num] at h1; exact h1
  have ha4_X : prm.a⁻¹ ^ 4 ≤ 65536 * X ^ 4 := by
    have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_X 4
    rw [mul_pow, show (16 : ℝ) ^ 4 = 65536 by norm_num] at h1; exact h1
  have h2M_le : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * X := by
    have h1 : (prm.M₀ : ℝ) ≤ X := by
      rw [prm.hM₀_eq]; exact le_trans (by exact_mod_cast max_le hM hM₀_le_M) hM_X
    linarith only [h1, hX1]
  have hJ_le : (prm.J : ℝ) ≤ 16 * X := by
    have hlb : Real.logb 2 (2 * (prm.M₀ : ℝ) + 2) ≤ 4 * X :=
      (Real.logb_le_logb_of_le one_lt_two (by positivity) h2M_le).trans
        (exact_logb_two_le_self (by linarith only [hX1]))
    linarith only [prm.hJ_lt, hlb]
  have hH_X : (prm.H : ℝ) ≤ 128 * X := by
    have h2d_X : 2 + (d₀ : ℝ) ≤ 2 * X := by
      have hd_M : (d₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd₀_le_M
      linarith only [hd_M, hM_X, hX_ge4]
    have hpl_X : paperLog (2 + (d₀ : ℝ)) ≤ 2 * X := by
      unfold paperLog
      exact max_le (by linarith only [hX1]) ((Real.logb_le_logb_of_le one_lt_two (by positivity) h2d_X).trans
        (exact_logb_two_le_self (by linarith only [hX1])))
    linarith only [prm.hH_le, hpl_X]
  have hν_le_H : prm.ν ≤ prm.H := by
    rw [prm.hν_eq, prm.hH_eq]
    have hsq : 4 ^ prm.hExp = (2 ^ prm.hExp) ^ 2 := by rw [← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
    rw [hsq, sq]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ 2 (by norm_num))
  have hν_X : (prm.ν : ℝ) ≤ 128 * X := le_trans (by exact_mod_cast hν_le_H) hH_X
  have hVν_le : (pauliV prm.a prm.ν : ℝ) ≤ 2 ^ 68 * X ^ 5 := by
    unfold pauliV
    have harg : (4096 : ℝ) * (prm.ν : ℝ) / ((pauliC1 * prm.a) * prm.a) ^ 2 ≤
        4096 * 128 * (65536 : ℝ) ^ 2 * 65536 * X ^ 5 := by
      have hden : ((pauliC1 * prm.a) * prm.a) ^ 2 = ((65536 : ℝ) ^ 2)⁻¹ * (prm.a⁻¹ ^ 4)⁻¹ := by
        unfold pauliC1; field_simp [ha_pos.ne']
      rw [hden, div_eq_mul_inv, mul_inv, inv_inv, inv_inv]
      have hν4 := mul_le_mul hν_X ha4_X (by positivity) (by positivity)
      have hX5 : (128 * X) * (65536 * X ^ 4) = 128 * 65536 * X ^ 5 := by ring
      have hν4' : (prm.ν : ℝ) * prm.a⁻¹ ^ 4 ≤ 128 * 65536 * X ^ 5 := by linarith only [hν4, hX5]
      calc (4096 : ℝ) * (prm.ν : ℝ) * ((65536 : ℝ) ^ 2 * prm.a⁻¹ ^ 4)
          = (4096 * (65536 : ℝ) ^ 2) * ((prm.ν : ℝ) * prm.a⁻¹ ^ 4) := by ring
        _ ≤ (4096 * (65536 : ℝ) ^ 2) * (128 * 65536 * X ^ 5) :=
            mul_le_mul_of_nonneg_left hν4' (by positivity)
        _ = 4096 * 128 * (65536 : ℝ) ^ 2 * 65536 * X ^ 5 := by ring
    have hc := ceil_le_poly hX1 (by positivity) harg
    rw [Nat.cast_max]; push_cast
    exact max_le (by linarith only [hX1_pow 5]) (by linarith only [hc, hX1_pow 5])
  have h2H_X : (2 : ℝ) ^ prm.H ≤ (2 : ℝ) ^ 68 * X ^ 4 := by
    have hR2 : 2 ≤ prm.hExp := prm.hhExp_ge2
    have hlt := prm.hH_min (prm.hExp - 1) (by omega)
    have hH_div : (prm.H : ℝ) = 4 * ((4 ^ (prm.hExp - 1) : ℕ) : ℝ) := by
      have : prm.H = 4 * 4 ^ (prm.hExp - 1) := by
        calc prm.H = 4 ^ prm.hExp := prm.hH_eq
          _ = 4 ^ ((prm.hExp - 1) + 1) := by congr 1; omega
          _ = 4 * 4 ^ (prm.hExp - 1) := pow_succ' 4 (prm.hExp - 1)
      exact_mod_cast this
    have hH_ub : (prm.H : ℝ) ≤ max 64 (4 * Real.logb 2 (1 + (d₀ : ℝ))) := by
      rcases max_cases (16 : ℝ) (Real.logb 2 (1 + (d₀ : ℝ))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm] at hlt; exact le_trans (by linarith only [hH_div, hlt]) (le_max_left _ _)
      · rw [hm] at hlt; exact le_trans (by linarith only [hH_div, hlt]) (le_max_right _ _)
    have h1d_X : 1 + (d₀ : ℝ) ≤ 2 * X := by
      have hd_M : (d₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd₀_le_M
      linarith only [hd_M, hM_X, hX1]
    have hpow_max : (2 : ℝ) ^ (prm.H : ℝ) ≤ max ((2 : ℝ) ^ (64 : ℝ)) ((2 : ℝ) ^ (4 * Real.logb 2 (1 + (d₀ : ℝ)))) := by
      rcases le_max_iff.mp hH_ub with h1 | h2
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two h1) (le_max_left _ _)
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two h2) (le_max_right _ _)
    have hright_le : (2 : ℝ) ^ (4 * Real.logb 2 (1 + (d₀ : ℝ))) ≤ (2 * X) ^ 4 := by
      rw [mul_comm 4, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) h1d_X 4
    have hleft_le : (2 : ℝ) ^ (64 : ℝ) ≤ (2 : ℝ) ^ 68 * X ^ 4 := by
      rw [show (2 : ℝ) ^ (64 : ℝ) = (2 : ℝ) ^ (64 : ℕ) by norm_num]
      nlinarith only [hX1_pow 4, show (0 : ℝ) < (2 : ℝ) ^ 64 by positivity,
        show (2 : ℝ) ^ 68 = 16 * (2 : ℝ) ^ 64 by norm_num]
    have hright_le2 : (2 * X) ^ 4 ≤ (2 : ℝ) ^ 68 * X ^ 4 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [← Real.rpow_natCast]; exact hpow_max.trans (max_le hleft_le (hright_le.trans hright_le2))
  have hH1 : 1 ≤ (2 ^ prm.hExp) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow prm.hExp 2 (by norm_num))
  have hm_max_pos : 1 ≤ m_max := by dsimp only [m_max]; omega
  have hts := pauliStartStrength_spec hH1 hm_max_pos ha_pos
  have ht_min_pos : 0 < t_min := hts.1
  have htmin_inv_X : t_min⁻¹ ≤ ((2 : ℝ) ^ 73 / pauliC1) * X ^ 5 := by
    have hgt : pauliC1 * min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)) < 2 * t_min := by
      have hH_eq : (2 ^ prm.hExp) ^ 2 = prm.H := by
        rw [prm.hH_eq, ← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
      simpa [t_min, hH_eq] using hts.2.2.1
    have hmin_pos : 0 < min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)) := by
      have : (0 : ℝ) < (m_max : ℝ) := Nat.cast_pos.mpr hm_max_pos
      exact lt_min (by positivity) (by positivity)
    have hinv_le : t_min⁻¹ ≤ (2 / pauliC1) * (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹ := by
      have h1 := inv_anti₀ (mul_pos pauliC1_pos hmin_pos) hgt.le
      rw [mul_inv, mul_inv] at h1
      have h2 : t_min⁻¹ ≤ 2 * (pauliC1⁻¹ * (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹) := by
        linarith only [h1]
      simpa [div_eq_mul_inv, mul_assoc] using h2
    have hmax_inv : (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹ ≤ (2 : ℝ) ^ 72 * X ^ 5 := by
      rcases min_cases (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm, mul_inv, _root_.zpow_neg, inv_inv, zpow_natCast]
        calc prm.a⁻¹ * (2 : ℝ) ^ prm.H
            ≤ (16 * X) * ((2 : ℝ) ^ 68 * X ^ 4) := mul_le_mul ha_inv_X h2H_X (by positivity) (by positivity)
          _ = (2 : ℝ) ^ 72 * X ^ 5 := by ring
      · rw [hm, one_div, inv_inv]
        have h1 : (1 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm_max_pos
        have hsq : Real.sqrt (m_max : ℝ) ≤ (m_max : ℝ) := by
          nlinarith only [h1, Real.sq_sqrt (by linarith only [h1] : (0 : ℝ) ≤ (m_max : ℝ)), Real.sqrt_nonneg (m_max : ℝ)]
        have hX5 : X ≤ X ^ 5 := by simpa only [pow_one] using pow_le_pow_right₀ hX1 (show 1 ≤ 5 by omega)
        nlinarith only [hsq, hm_max_X, hX5, hX1]
    calc t_min⁻¹ ≤ (2 / pauliC1) * ((2 : ℝ) ^ 72 * X ^ 5) :=
          hinv_le.trans (mul_le_mul_of_nonneg_left hmax_inv (by have := pauliC1_pos; positivity))
      _ = ((2 : ℝ) ^ 73 / pauliC1) * X ^ 5 := by ring
  have hs_a_X : (pauliS prm.a : ℝ) ≤ (256 * (2 : ℝ) ^ 18 * 256) * X ^ 2 := by
    have hpb := pauliParams_bounds ha_pos ha_le8 ⟨prm.aExp, prm.ha_eq⟩
    have hs_eq : (pauliS prm.a : ℝ) = 256 * (pauliR prm.a : ℝ) := by
      unfold pauliS rotStep; rw [div_one, Nat.ceil_natCast]; push_cast; ring
    rw [hs_eq, hpb.2.1, div_eq_mul_inv, ← inv_pow]
    calc 256 * ((2 : ℝ) ^ 18 * prm.a⁻¹ ^ 2)
        ≤ 256 * ((2 : ℝ) ^ 18 * (256 * X ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha2_X (by positivity)) (by norm_num)
      _ = (256 * (2 : ℝ) ^ 18 * 256) * X ^ 2 := by ring
  have hTν_X : (T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 32768 * X ^ 2 := by
    have hTν : ((T : ℕ) : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (prm.H : ℝ) := by
      have hH_eq : prm.H = (2 ^ prm.hExp) ^ 2 := by rw [prm.hH_eq, ← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
      have hmul : T * (2 ^ prm.hExp) ^ 3 ≤ 16 * prm.J * prm.H := by
        rw [hH_eq, show (2 ^ prm.hExp) ^ 3 = prm.ν * (2 ^ prm.hExp) ^ 2 by rw [prm.hν_eq]; ring, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self (16 * prm.J) prm.ν)
      exact_mod_cast hmul
    calc (T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (prm.H : ℝ) := hTν
      _ ≤ 16 * (16 * X) * (128 * X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hJ_le (by norm_num)) hH_X (Nat.cast_nonneg _) (by positivity)
      _ = 32768 * X ^ 2 := by ring
  have h2J_poly : (2 : ℝ) ^ (8 * prm.J) ≤ (4 * X) ^ 32 := by
    have hlt : (8 * prm.J : ℝ) ≤ 32 * Real.logb 2 (4 * X) := by
      have h1 : Real.logb 2 (2 * (prm.M₀ : ℝ) + 2) ≤ Real.logb 2 (4 * X) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) h2M_le
      linarith only [prm.hJ_lt, h1]
    calc (2 : ℝ) ^ (8 * prm.J)
        = (2 : ℝ) ^ ((8 * prm.J : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ (32 * Real.logb 2 (4 * X)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; exact hlt)
      _ = ((2 : ℝ) ^ (Real.logb 2 (4 * X))) ^ (32 : ℕ) := by
          rw [show (32 : ℝ) * Real.logb 2 (4 * X) = Real.logb 2 (4 * X) * ((32 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ = (4 * X) ^ 32 := by rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  exact ⟨hm_max_X, hVν_le, htmin_inv_X, hs_a_X, hTν_X, h2J_poly, ha4_X, ht_min_pos⟩

private def main1RealKL : ℝ := 1 + 1 / (4 * pauliZeta)
private def main1RealKtmin : ℝ := (2 : ℝ) ^ 73 / pauliC1
private def main1RealKS : ℝ := 256 * (2 : ℝ) ^ 18 * 256
private def main1RealKC : ℝ := max 1 (32768 * 11 * (2 ^ 55 * pauliLambda) * 65536)
private def main1RealKM : ℝ := 1 + main1RealKL * main1RealKtmin
private def main1RealKD : ℝ := 128 * main1RealKS * main1RealKL * main1RealKtmin + 4
private def main1RealKB : ℝ :=
  main1RealKS + main1RealKL + main1RealKD + 2 * main1RealKL * main1RealKM + 4 * main1RealKL + 1
private def main1RealKpb : ℝ := 1 + 2 * main1RealKC * main1RealKB * (4 : ℝ) ^ 32 + 47
private def main1RealK : ℝ := max (max main1RealKL main1RealKC) (max main1RealKB main1RealKpb)

private lemma main1RealK_ge_one : 1 ≤ main1RealK :=
  le_trans (le_max_left 1 _) (le_trans (le_max_right _ _) (le_max_left _ _))

/-- Main-1 schedule extra bounds (`k_cs`, `L_max`, `C_loop`, `max 1 ⌈B_coin⌉`, `p_bits`)
    under universal constant `main1RealK`. -/
private lemma pauli_main1_extra_bounds {n M M₀ d₀ : ℕ} {ε X : ℝ}
    (prm : PairNoCapParams M₀ d₀ (min ε (1 / 2)))
    (hM : 2 ≤ M) (hM₀_ge2 : 2 ≤ M₀) (hM₀_le_M : M₀ ≤ M) (hd₀_le_M : d₀ ≤ M)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hX_ge4 : 4 ≤ X)
    (hn_X : (n : ℝ) ≤ X) (hM_X : (M : ℝ) ≤ X) (hεX : ε⁻¹ ≤ X) :
    let T := 16 * prm.J / prm.ν
    let k_cs : ℕ := if h4 : 4 ≤ n then (pauli_countsketch_width_le_two_n h4).choose_spec.choose else 1
    let L_max : ℕ := pauliSlotCount (2 * M₀) k_cs (pauliC1 * prm.a)
    let t_min : ℝ := pauliStartStrength ((2 ^ prm.hExp) ^ 2) (2 * M₀) prm.a
    let M_max : ℕ := max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min))
    let C_loop : ℕ := max 1 (T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3))
    let D_max : ℝ := 64 * ((2 * M₀ : ℕ) : ℝ) * (pauliS prm.a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * ((2 * M₀ : ℕ) : ℝ)
    let B_coin : ℝ := (pauliS prm.a : ℝ) + (L_max : ℝ) + D_max +
      ((2 * M₀ : ℕ) : ℝ) * (L_max : ℝ) * (M_max : ℝ) + 2 * (L_max : ℝ) * ((2 * M₀ : ℕ) : ℝ)
    let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
    (k_cs : ℝ) ≤ X ∧
    (L_max : ℝ) ≤ main1RealK * X ∧
    (C_loop : ℝ) ≤ main1RealK * X ^ 6 ∧
    ((max 1 (Nat.ceil B_coin) : ℕ) : ℝ) ≤ main1RealK * X ^ 9 ∧
    (p_bits : ℝ) ≤ main1RealK * X := by
  intro T k_cs L_max t_min M_max C_loop D_max B_coin p_bits
  have hX1 : (1 : ℝ) ≤ X := by linarith only [hX_ge4]
  have hX_mono : ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → X ^ a₁ ≤ X ^ a₂ := fun h => pow_le_pow_right₀ hX1 h
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_le8 : prm.a ≤ 1 / 8 := le_trans prm.ha_le (by linarith only [min_le_right ε (1 / 2 : ℝ)])
  have hpb := pauliParams_bounds ha_pos ha_le8 ⟨prm.aExp, prm.ha_eq⟩
  obtain ⟨hm_max_X, _, htmin_inv_X, hs_a_X, hTν_X, h2J_poly, ha4_X, ht_min_pos⟩ :=
    pauli_shared_extra_bounds prm hM hM₀_ge2 hM₀_le_M hd₀_le_M hε0 hε1 hX_ge4 hM_X hεX
  change t_min⁻¹ ≤ main1RealKtmin * X ^ 5 at htmin_inv_X
  change (pauliS prm.a : ℝ) ≤ main1RealKS * X ^ 2 at hs_a_X
  have hKL_pos : 0 < main1RealKL := by have := pauliZeta_pos; unfold main1RealKL; positivity
  have hKtmin_pos : 0 < main1RealKtmin := by have := pauliC1_pos; unfold main1RealKtmin; positivity
  have hKS_pos : 0 < main1RealKS := by unfold main1RealKS; positivity
  have hKC_ge1 : 1 ≤ main1RealKC := le_max_left 1 _
  have hKM_pos : 0 < main1RealKM := by unfold main1RealKM; positivity
  have hKD_pos : 0 < main1RealKD := by unfold main1RealKD; positivity
  have hKB_ge1 : 1 ≤ main1RealKB := by unfold main1RealKB; linarith only [hKS_pos, hKL_pos, hKD_pos, show 0 < 2 * main1RealKL * main1RealKM by positivity]
  have hk1 : 1 ≤ k_cs := by
    dsimp only [k_cs]; split_ifs with h4
    · exact (pauli_countsketch_width_le_two_n h4).choose_spec.choose_spec.2.1
    · omega
  have hk_cs_X : (k_cs : ℝ) ≤ X := by
    dsimp only [k_cs]; split_ifs with h4
    · have h4k : 4 * (pauli_countsketch_width_le_two_n h4).choose_spec.choose ≤ n :=
        (pauli_countsketch_width_le_two_n h4).choose_spec.choose_spec.2.2.2.1
      exact le_trans (by exact_mod_cast (by omega : (pauli_countsketch_width_le_two_n h4).choose_spec.choose ≤ n)) hn_X
    · push_cast; linarith only [hX1]
  have hL_max_pos : 1 ≤ L_max := (pauliSlotCount_spec hk1 _).1
  have hL_max_X : (L_max : ℝ) ≤ main1RealKL * X := by
    obtain ⟨eL, heL_eq, _, heL_min⟩ := (pauliSlotCount_spec (m := 2 * M₀) hk1 (pauliC1 * prm.a)).2
    by_cases he0 : eL = 0
    · dsimp only [L_max]; rw [heL_eq, he0]; norm_num
      have hKL1 : (1 : ℝ) ≤ main1RealKL := by unfold main1RealKL; exact le_add_of_nonneg_right (by have := pauliZeta_pos; positivity)
      nlinarith only [hKL1, hX1]
    · have hprev := heL_min (eL - 1) (by omega)
      have h4eq : ((4 ^ eL : ℕ) : ℝ) = 4 * ((4 ^ (eL - 1) : ℕ) : ℝ) := by
        have : 4 ^ eL = 4 * 4 ^ (eL - 1) := by
          calc 4 ^ eL = 4 ^ ((eL - 1) + 1) := by congr 1; omega
            _ = 4 * 4 ^ (eL - 1) := pow_succ' 4 (eL - 1)
        exact_mod_cast this
      have hca : (pauliC1 * prm.a) ^ 2 ≤ 1 := by
        have h1 : 0 ≤ pauliC1 * prm.a := mul_nonneg pauliC1_pos.le ha_pos.le
        have h2 : pauliC1 * prm.a ≤ 1 := by unfold pauliC1; linarith only [ha_le8]
        nlinarith only [h1, h2]
      have hk1r : (1 : ℝ) ≤ (k_cs : ℝ) := by exact_mod_cast hk1
      have hzpos : 0 < pauliZeta := pauliZeta_pos
      have hdiv_lt : ((4 ^ (eL - 1) : ℕ) : ℝ) < ((2 * M₀ : ℕ) : ℝ) * (pauliC1 * prm.a) ^ 2 / (32 * pauliZeta * (k_cs : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]
        have hlt' := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((4 ^ (eL - 1) : ℕ) : ℝ))).mp hprev
        linarith only [hlt']
      have hL4 : (L_max : ℝ) ≤ 4 * (((2 * M₀ : ℕ) : ℝ) / (32 * pauliZeta)) := by
        dsimp only [L_max]; rw [heL_eq, h4eq]
        have hnum : ((2 * M₀ : ℕ) : ℝ) * (pauliC1 * prm.a) ^ 2 ≤ ((2 * M₀ : ℕ) : ℝ) := by
          nlinarith only [hca, Nat.cast_nonneg (α := ℝ) (2 * M₀)]
        have hden : 32 * pauliZeta ≤ 32 * pauliZeta * (k_cs : ℝ) := by nlinarith only [hzpos, hk1r]
        have hstep := (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden)
        linarith only [hdiv_lt, hstep]
      calc (L_max : ℝ) ≤ 4 * ((2 * X) / (32 * pauliZeta)) :=
            hL4.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm_max_X (by positivity)) (by norm_num))
        _ = (1 / (4 * pauliZeta)) * X := by ring
        _ ≤ main1RealKL * X := by unfold main1RealKL; nlinarith only [hX1]
  have hsqrtL_X : Real.sqrt (L_max : ℝ) ≤ main1RealKL * X := by
    have h1 : (1 : ℝ) ≤ (L_max : ℝ) := by exact_mod_cast hL_max_pos
    have hsq : Real.sqrt (L_max : ℝ) ≤ (L_max : ℝ) := by
      nlinarith only [h1, Real.sq_sqrt (by linarith only [h1] : (0 : ℝ) ≤ (L_max : ℝ)), Real.sqrt_nonneg (L_max : ℝ)]
    exact hsq.trans hL_max_X
  have hC_loop_X : (C_loop : ℝ) ≤ main1RealKC * X ^ 6 := by
    have hpauliLam_pos : (0 : ℝ) < pauliLambda := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hN_X : (pauliN prm.a : ℝ) ≤ (2 ^ 55 * pauliLambda) * 65536 * X ^ 4 := by
      have h1 : (pauliN prm.a : ℝ) ≤ (2 ^ 55 * pauliLambda) * prm.a⁻¹ ^ 4 := hpb.2.2.2.2.2.1
      have h2 := h1.trans (mul_le_mul_of_nonneg_left ha4_X (by positivity))
      linarith only [h2]
    have hprod : ((T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3) : ℕ) : ℝ) ≤ main1RealKC * X ^ 6 := by
      push_cast
      calc (T : ℝ) * (11 * (pauliN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3)
          = 11 * (pauliN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) := by push_cast; ring
        _ ≤ 11 * ((2 ^ 55 * pauliLambda) * 65536 * X ^ 4) * (32768 * X ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hN_X (by norm_num)) hTν_X (by positivity) (by positivity)
        _ = (32768 * 11 * (2 ^ 55 * pauliLambda) * 65536) * X ^ 6 := by ring
        _ ≤ main1RealKC * X ^ 6 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    dsimp only [C_loop]
    rcases max_cases 1 (T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; push_cast; exact one_le_mul_of_one_le_of_one_le hKC_ge1 (one_le_pow₀ (n := 6) hX1)
    · rw [hm]; exact hprod
  have hD_max_X : D_max ≤ main1RealKD * X ^ 9 := by
    dsimp only [D_max]; rw [div_eq_mul_inv]
    have h1 : 64 * ((2 * M₀ : ℕ) : ℝ) * (pauliS prm.a : ℝ) * Real.sqrt (L_max : ℝ) * t_min⁻¹ ≤
        64 * (2 * X) * (main1RealKS * X ^ 2) * (main1RealKL * X) * (main1RealKtmin * X ^ 5) :=
      mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hm_max_X (by norm_num)) hs_a_X
        (Nat.cast_nonneg _) (by positivity)) hsqrtL_X (Real.sqrt_nonneg _) (by positivity))
        htmin_inv_X (inv_nonneg.mpr ht_min_pos.le) (by positivity)
    have h2 : 2 * ((2 * M₀ : ℕ) : ℝ) ≤ 4 * X ^ 9 := by
      have hX19 : X ≤ X ^ 9 := by simpa only [pow_one] using hX_mono (show 1 ≤ 9 by omega)
      linarith only [hm_max_X, hX19]
    have h3 : 64 * (2 * X) * (main1RealKS * X ^ 2) * (main1RealKL * X) * (main1RealKtmin * X ^ 5) + 4 * X ^ 9 =
        main1RealKD * X ^ 9 := by unfold main1RealKD; ring
    linarith only [h1, h2, h3]
  have hM_max_X : (M_max : ℝ) ≤ main1RealKM * X ^ 6 := by
    have hceil : (M_max : ℝ) ≤ Real.sqrt (L_max : ℝ) * t_min⁻¹ + 1 := by
      dsimp only [M_max]
      rcases max_cases 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [show 0 ≤ Real.sqrt (L_max : ℝ) * t_min⁻¹ by positivity]
      · rw [hm]; have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.sqrt (L_max : ℝ) / t_min)).le
        rwa [div_eq_mul_inv] at h1
    have hprod : Real.sqrt (L_max : ℝ) * t_min⁻¹ ≤ (main1RealKL * main1RealKtmin) * X ^ 6 := by
      calc Real.sqrt (L_max : ℝ) * t_min⁻¹ ≤ (main1RealKL * X) * (main1RealKtmin * X ^ 5) :=
            mul_le_mul hsqrtL_X htmin_inv_X (inv_nonneg.mpr ht_min_pos.le) (by positivity)
        _ = (main1RealKL * main1RealKtmin) * X ^ 6 := by ring
    have h16 : (1 : ℝ) ≤ X ^ 6 := one_le_pow₀ hX1
    calc (M_max : ℝ) ≤ (main1RealKL * main1RealKtmin) * X ^ 6 + 1 := by linarith only [hceil, hprod]
      _ ≤ (main1RealKL * main1RealKtmin) * X ^ 6 + X ^ 6 := by linarith only [h16]
      _ = main1RealKM * X ^ 6 := by unfold main1RealKM; ring
  have hB_coin_X : B_coin + 1 ≤ main1RealKB * X ^ 9 := by
    have h1 : (pauliS prm.a : ℝ) ≤ main1RealKS * X ^ 9 :=
      hs_a_X.trans (mul_le_mul_of_nonneg_left (hX_mono (by omega)) hKS_pos.le)
    have h2 : (L_max : ℝ) ≤ main1RealKL * X ^ 9 :=
      hL_max_X.trans (mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hX_mono (show 1 ≤ 9 by omega)) hKL_pos.le)
    have h3 : ((2 * M₀ : ℕ) : ℝ) * (L_max : ℝ) * (M_max : ℝ) ≤ 2 * main1RealKL * main1RealKM * X ^ 9 := by
      calc ((2 * M₀ : ℕ) : ℝ) * (L_max : ℝ) * (M_max : ℝ)
          ≤ (2 * X) * (main1RealKL * X) * (main1RealKM * X ^ 6) :=
            mul_le_mul (mul_le_mul hm_max_X hL_max_X (Nat.cast_nonneg _) (by positivity)) hM_max_X (Nat.cast_nonneg _) (by positivity)
        _ = 2 * main1RealKL * main1RealKM * X ^ 8 := by ring
        _ ≤ 2 * main1RealKL * main1RealKM * X ^ 9 := mul_le_mul_of_nonneg_left (hX_mono (by omega)) (by positivity)
    have h4 : 2 * (L_max : ℝ) * ((2 * M₀ : ℕ) : ℝ) ≤ 4 * main1RealKL * X ^ 9 := by
      calc 2 * (L_max : ℝ) * ((2 * M₀ : ℕ) : ℝ)
          ≤ 2 * (main1RealKL * X) * (2 * X) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL_max_X (by norm_num)) hm_max_X (Nat.cast_nonneg _) (by positivity)
        _ = 4 * main1RealKL * X ^ 2 := by ring
        _ ≤ 4 * main1RealKL * X ^ 9 := mul_le_mul_of_nonneg_left (hX_mono (by omega)) (by positivity)
    have hsum : B_coin + 1 ≤
        (main1RealKS + main1RealKL + main1RealKD + 2 * main1RealKL * main1RealKM + 4 * main1RealKL + 1) * X ^ 9 := by
      dsimp only [B_coin]
      have h19 : (1 : ℝ) ≤ X ^ 9 := one_le_pow₀ hX1
      linarith only [h1, h2, hD_max_X, h3, h4, h19]
    exact hsum
  have hB_nn : 0 ≤ B_coin := by dsimp only [B_coin, D_max]; positivity
  have hBnat_X : ((max 1 (Nat.ceil B_coin) : ℕ) : ℝ) ≤ main1RealKB * X ^ 9 := by
    rw [Nat.cast_max]; push_cast
    exact max_le (one_le_mul_of_one_le_of_one_le hKB_ge1 (one_le_pow₀ (n := 9) hX1))
      ((Nat.ceil_lt_add_one hB_nn).le.trans hB_coin_X)
  have hp_bits_X : (p_bits : ℝ) ≤ main1RealKpb * X := by
    have harg_ge1 : 1 ≤ 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J) := by
      have hC1 : (1 : ℝ) ≤ (C_loop : ℝ) := Nat.one_le_cast.mpr (Nat.le_max_left 1 _)
      have hB1 : (1 : ℝ) ≤ B_coin + 1 := by linarith only [hB_nn]
      have h2J1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * prm.J) := one_le_pow₀ (by norm_num)
      nlinarith only [hC1, hB1, h2J1, mul_le_mul hC1 hB1 (by norm_num) (by linarith only [hC1])]
    have hceil : (p_bits : ℝ) ≤ Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)) + 1 := by
      dsimp only [p_bits]
      have hnn := Real.logb_nonneg one_lt_two harg_ge1
      rcases max_cases 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [hnn]
      · rw [hm]; exact (Nat.ceil_lt_add_one hnn).le
    have harg_ub : 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J) ≤
        (2 * main1RealKC * main1RealKB * (4 : ℝ) ^ 32) * X ^ 47 := by
      calc 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)
          ≤ 2 * (main1RealKC * X ^ 6) * (main1RealKB * X ^ 9) * (4 * X) ^ 32 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC_loop_X (by norm_num)) hB_coin_X
              (by linarith only [hB_nn]) (by positivity)) h2J_poly (by positivity) (by positivity)
        _ = (2 * main1RealKC * main1RealKB * (4 : ℝ) ^ 32) * X ^ 47 := by ring
    have h2C_ge1 : (1 : ℝ) ≤ 2 * main1RealKC * main1RealKB * (4 : ℝ) ^ 32 := by
      have hCB : (1 : ℝ) ≤ main1RealKC * main1RealKB := one_le_mul_of_one_le_of_one_le hKC_ge1 hKB_ge1
      have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ 32 := by norm_num
      nlinarith only [hCB, h4]
    have hlb := (Real.logb_le_logb_of_le one_lt_two (by positivity) harg_ub).trans
      (exact_log_poly hX1 (2 * main1RealKC * main1RealKB * (4 : ℝ) ^ 32) 47 h2C_ge1)
    push_cast at hlb
    calc (p_bits : ℝ) ≤ (2 * main1RealKC * main1RealKB * (4 : ℝ) ^ 32 + 47) * X + 1 := by linarith only [hceil, hlb]
      _ ≤ (2 * main1RealKC * main1RealKB * (4 : ℝ) ^ 32 + 47) * X + X := by linarith only [hX1]
      _ = main1RealKpb * X := by unfold main1RealKpb; ring
  refine ⟨hk_cs_X, ?_, ?_, ?_, ?_⟩
  · exact hL_max_X.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (by positivity))
  · exact hC_loop_X.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (by positivity))
  · exact hBnat_X.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (by positivity))
  · exact hp_bits_X.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity))

/-- **Complete Finite-Record Realization Bundle for Main Theorem 1 & Proposition E.4 (`PauliMainRealizationSim`):**
    packages initialization (`PauliInitSim`), direct-branch realization (`PauliDirectBranchSim`),
    large-branch realization (`PauliLargeBranchSim`), uniform finite-input Solovay–Kitaev synthesis
    (`UniformSolovayKitaevSpec` = `uniformSolovayKitaevInstance`), AND exact empty-active-set
    early-halt invariance into ONE structure tied directly to `P : Fin M → PauliString n`! -/
structure PauliMainRealizationSim {n M : ℕ} (P : Fin M → PauliString n)
    (aExp K_dir V_J T kMed p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs : ℕ) (isMain1 : Bool) where
  init : PauliInitSim P
  directSim : PauliDirectBranchSim P init K_dir kMed
  largeSim : PauliLargeBranchSim P init aExp V_J T kMed p_bits V_ν L_slot C_loop B_coin_nat m_max k_cs isMain1
  skUniform : UniformSolovayKitaevSpec
  hsk_eq : skUniform.toSolovayKitaevSpec = finiteSolovayKitaevInstance
  totalRealizedRAMOps : ℕ
  htotal_eq : totalRealizedRAMOps =
    init.initRAMOps + directSim.directRealizedOps + largeSim.largeRealizedRAMOps

/-- **Main Theorem 1 — Full Exact Word-RAM + Uniform Finite-Input Clifford+T Realization
    (`thm_main_pauli_exact_realization`, Items 01, 02, 04, R2, R3):**
    Fixes ONE state-independent protocol `prot := compiledPauliMainCosted finiteSolovayKitaevInstance`
    with `B = 2` copies per batch, and proves simultaneously for EVERY `n, M ≥ 2, P, ε ∈ (0, 1), δ ∈ (0, 1/2)`:
    1. Complete finite-record simulation `sim : PauliMainRealizationSim P ... true` tying EVERY
       controller (`ramPauliDedupMapAndRank`, `ramPauliSupportParity`, `ramPauliDirectTally`,
       `ramPauliDirectMedian`, `ramBellPilotTally`, `ramPilotActiveCheck`, `ramPilotMagFloor`,
       `ramQubitReadoutTally`, `ramBellComparePassCheck`, `ramPairTerminalVoteCheck`,
       `ramCountSketchVoteDecision`, `ramVotingTallyAndMajority`, `ramSampleCDF_RAM`,
       `ramUnifGridSample`, `ramLargeRunOutputWord`, `ramLargeBranchFinalMedian`, `ramIntMedian`),
       concrete Clifford+T preparation & measurement words (`pauliBasisChangeWord`, `bellMeasWord`,
       `probePlusPrepWord`, `probeYReadoutWord`, `countSketchBinMeasWord`, with `4k + n ≤ 2n`
       CountSketch probe reset/reuse), and uniform finite-input Solovay–Kitaev synthesis
       (`uniformSolovayKitaevInstance`) to `prot` at fitting widths/shapes with exact output laws!
    2. Worst-case copy bound `≤ constC * ε⁻¹ ^ 4 * paperLog (2 + d₀) * paperLog (M / δ)`,
    3. Peak live qubits `≤ 2 * n` (`0` extra ancillas),
    4. Zero oracle calls `= 0`,
    5. **Cumulative polynomial work** summing BOTH `prot.transcriptWork τ` (Clifford+T gates +
       uniform SK bit-ops + executed classical bit-ops) AND `sim.totalRealizedRAMOps` (ALL Word-RAM
       preprocessing, direct/pilot/sampling/inner-check/CountSketch/voting/end-to-end-median operations
       plus probe prep & readout gates) `≤ timeConst * X ^ polyDeg`,
    6. Uniform Born-rule simultaneous accuracy `≥ 1 - δ` on EVERY `ρ : MState (QubitVec n)`! -/
theorem thm_main_pauli_exact_realization :
    ∃ (constC : ℝ) (polyDeg : ℕ) (timeConst : ℝ),
      0 < constC ∧ 0 < timeConst ∧
      ∀ (n M : ℕ) (hM : 2 ≤ M) (P : Fin M → PauliString n)
        (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2),
        let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
        let L := labelSet.card
        let M₀ := max 2 L
        let d₀ : ℕ := (pauliCommMatrix P).rank / 2
        let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
          (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
        let Fδ : ℕ := 1 + Nat.ceil (Real.logb 2 (1 / δ))
        let kMed : ℕ := (Fδ / prm.J) / 2 + 1
        let K_dir : ℕ := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
        let V_J : ℕ := pauliV prm.a prm.J
        let T : ℕ := 16 * prm.J / prm.ν
        let k_cs : ℕ := if h4 : 4 ≤ n then (pauli_countsketch_width_le_two_n h4).choose_spec.choose else 1
        let L_max : ℕ := pauliSlotCount (2 * M₀) k_cs (pauliC1 * prm.a)
        let t_min : ℝ := pauliStartStrength ((2 ^ prm.hExp) ^ 2) (2 * M₀) prm.a
        let M_max : ℕ := max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min))
        let C_loop : ℕ := max 1 (T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3))
        let D_max : ℝ := 64 * ((2 * M₀ : ℕ) : ℝ) * (pauliS prm.a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * ((2 * M₀ : ℕ) : ℝ)
        let B_coin : ℝ := (pauliS prm.a : ℝ) + (L_max : ℝ) + D_max +
          ((2 * M₀ : ℕ) : ℝ) * (L_max : ℝ) * (M_max : ℝ) + 2 * (L_max : ℝ) * ((2 * M₀ : ℕ) : ℝ)
        let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
        let V_ν : ℕ := pauliV prm.a prm.ν
        let B_coin_nat : ℕ := max 1 (Nat.ceil B_coin)
        let prot := compiledPauliMainCosted finiteSolovayKitaevInstance hM P ε δ hε0 hε1 hδ0 hδ1
        ∃ (sim : PauliMainRealizationSim P prm.aExp K_dir V_J T kMed p_bits V_ν L_max C_loop B_coin_nat (2 * M₀) k_cs true),
          (∀ τ : prot.Transcript,
            (prot.transcriptCopies τ : ℝ) ≤
              constC * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)) ∧
          (∀ τ : prot.Transcript, prot.transcriptPeakQubits τ ≤ 2 * n) ∧
          (∀ τ : prot.Transcript, prot.transcriptOracleCalls τ = 0) ∧
          (∀ τ : prot.Transcript,
            ((prot.transcriptWork τ + sim.totalRealizedRAMOps : ℕ) : ℝ) ≤
              timeConst * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg) ∧
          ∀ (ρ : MState (QubitVec n)),
            1 - δ ≤ probEvent (prot.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
              ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  let w := pauliTomoCompiledFullWitness finiteSolovayKitaevInstance
  let K_log : ℝ := (Nat.clog 2 (Nat.ceil main1RealK) : ℝ) + 120
  let C_ram : ℝ := (2 : ℝ) ^ 93 * main1RealK ^ 2 * K_log ^ 2
  have hCram_nn : 0 ≤ C_ram := by dsimp only [C_ram, K_log]; positivity
  refine ⟨w.constC, max w.polyDeg 15, w.timeConst + C_ram, w.constC_pos,
    by linarith only [w.timeConst_pos, hCram_nn], ?_⟩
  intro n M hM P ε δ hε0 hε1 hδ0 hδ1 labelSet L M₀ d₀ prm Fδ kMed K_dir V_J T k_cs L_max
    t_min M_max C_loop D_max B_coin p_bits V_ν B_coin_nat prot
  let init := mkPauliInitSim P
  let dirSim := mkPauliDirectBranchSim P init K_dir kMed (show 1 ≤ K_dir from Nat.le_max_left 1 _)
  let lgSim := mkPauliLargeBranchSim P init prm.aExp V_J T kMed p_bits V_ν L_max C_loop B_coin_nat (2 * M₀) k_cs
    (show 1 ≤ V_J from Nat.le_max_left 1 _) true
  let sim : PauliMainRealizationSim P prm.aExp K_dir V_J T kMed p_bits V_ν L_max C_loop B_coin_nat (2 * M₀) k_cs true :=
    { init := init
      directSim := dirSim
      largeSim := lgSim
      skUniform := uniformSolovayKitaevInstance
      hsk_eq := rfl
      totalRealizedRAMOps := init.initRAMOps + dirSim.directRealizedOps + lgSim.largeRealizedRAMOps
      htotal_eq := rfl }
  refine ⟨sim,
    w.copies_le hM P ε δ hε0 hε1 hδ0 hδ1,
    w.peakQubits_le hM P ε δ hε0 hε1 hδ0 hδ1,
    w.oracleCalls_eq_zero hM P ε δ hε0 hε1 hδ0 hδ1,
    fun τ => ?_,
    w.accuracy_ge hM P ε δ hε0 hε1 hδ0 hδ1⟩
  set X : ℝ := (n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)
  have hX1 : 1 ≤ X := by
    have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hε1' : 1 < ε⁻¹ := one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩
    have hpl : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
    dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw_le : (prot.transcriptWork τ : ℝ) ≤ w.timeConst * X ^ w.polyDeg :=
    w.work_le hM P ε δ hε0 hε1 hδ0 hδ1 τ
  have hresL : init.res.L = L := by rw [init.hres_eq]; exact (ramPauliDedupMapAndRank_spec n M P).1
  have hsim_eq : sim.totalRealizedRAMOps =
      (ramPauliDedupMapAndRank n M P).cost.totalOps +
      pauliDirectOpsBound n M L K_dir kMed +
      pauliLargeRAMOpsBound n M L prm.aExp V_J T kMed p_bits V_ν L_max C_loop B_coin_nat (2 * M₀) k_cs true := by
    have h1 : init.initRAMOps = (ramPauliDedupMapAndRank n M P).cost.totalOps := init.hinitRAMOps_eq
    have h2 : dirSim.directRealizedOps = pauliDirectOpsBound n M init.res.L K_dir kMed :=
      mkPauliDirectBranchSim_ops P init K_dir kMed _
    have h3 : lgSim.largeRealizedRAMOps =
        pauliLargeRAMOpsBound n M init.res.L prm.aExp V_J T kMed p_bits V_ν L_max C_loop B_coin_nat (2 * M₀) k_cs true :=
      mkPauliLargeBranchSim_ops P init prm.aExp V_J T kMed p_bits V_ν L_max C_loop B_coin_nat (2 * M₀) k_cs _ true
    rw [sim.htotal_eq]
    change init.initRAMOps + dirSim.directRealizedOps + lgSim.largeRealizedRAMOps = _
    rw [h1, h2, h3, hresL]
  have hram_le : (sim.totalRealizedRAMOps : ℝ) ≤ C_ram * X ^ 15 := by
    rw [hsim_eq]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hε1' : 1 < ε⁻¹ := one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩
    have hpl : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
    have hX_ge4 : 4 ≤ X := by dsimp only [X]; linarith only [hn0, hM_r, hε1', hpl]
    have hn_X : (n : ℝ) ≤ X := by dsimp only [X]; linarith only [hM_r, hε1', hpl]
    have hM_X : (M : ℝ) ≤ X := by dsimp only [X]; linarith only [hn0, hε1', hpl]
    have hεX : ε⁻¹ ≤ X := by dsimp only [X]; linarith only [hn0, hM_r, hpl]
    have hL_le_M : L ≤ M := (Finset.card_le_card (Finset.erase_subset _ _)).trans
      (by simpa using Finset.card_image_le (f := P) (s := Finset.univ))
    have hM₀_le_M : M₀ ≤ M := max_le hM hL_le_M
    have hd₀_le_M : d₀ ≤ M := by have := pauliCommMatrix_rank_le P; dsimp only [d₀]; omega
    obtain ⟨hm_max_X, hVν_le, _, _, _, _, _, _⟩ :=
      pauli_shared_extra_bounds prm hM (by omega) hM₀_le_M hd₀_le_M hε0 hε1 hX_ge4 hM_X hεX
    obtain ⟨hk_cs_X, hLslot_le, hCloop_le, hBcoin_le, hpbits_le⟩ :=
      pauli_main1_extra_bounds prm hM (by omega) hM₀_le_M hd₀_le_M hε0 hε1 hX_ge4 hn_X hM_X hεX
    exact pauli_realized_ram_ops_poly hM P hε0 hε1 hδ0 hδ1
      p_bits V_ν L_max C_loop B_coin_nat (2 * M₀) k_cs true main1RealK main1RealK_ge_one
      hm_max_X hk_cs_X hVν_le hLslot_le hCloop_le hBcoin_le hpbits_le
  have hp1 : X ^ w.polyDeg ≤ X ^ max w.polyDeg 15 := pow_le_pow_right₀ hX1 (le_max_left _ _)
  have hp2 : X ^ 15 ≤ X ^ max w.polyDeg 15 := pow_le_pow_right₀ hX1 (le_max_right _ _)
  push_cast
  calc (prot.transcriptWork τ : ℝ) + (sim.totalRealizedRAMOps : ℝ)
      ≤ w.timeConst * X ^ w.polyDeg + C_ram * X ^ 15 := add_le_add hw_le hram_le
    _ ≤ w.timeConst * X ^ max w.polyDeg 15 + C_ram * X ^ max w.polyDeg 15 :=
        add_le_add (mul_le_mul_of_nonneg_left hp1 w.timeConst_pos.le)
                   (mul_le_mul_of_nonneg_left hp2 hCram_nn)
    _ = (w.timeConst + C_ram) * X ^ max w.polyDeg 15 := by ring

/-! ### Direct Certification of `compiledPairMainCosted` (Zero-Oracle + Full Resource & Accuracy Bounds) -/

private lemma costedTranscriptOracleCalls_eq_zero_of_eq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P₁ P₂ : CostedBatchProtocol d Out B} (h : P₁ = P₂)
    (h₂ : ∀ τ : P₂.Transcript, P₂.transcriptOracleCalls τ = 0) :
    ∀ τ : P₁.Transcript, P₁.transcriptOracleCalls τ = 0 := by
  subst h; exact h₂

private lemma costedTranscriptCopies_le_of_eq' {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P₁ P₂ : CostedBatchProtocol d Out B} (h : P₁ = P₂) (C : ℕ)
    (h₂ : ∀ τ : P₂.Transcript, P₂.transcriptCopies τ ≤ C) :
    ∀ τ : P₁.Transcript, P₁.transcriptCopies τ ≤ C := by
  subst h; exact h₂

private lemma costedTranscriptCopies_real_le_of_proto_eq' {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B} (h : P₁ = P₂) {C : ℝ}
    (h₂ : ∀ τ : P₂.Transcript, (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤ C) :
    ∀ τ : P₁.Transcript, (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤ C := by
  subst h; exact h₂

private lemma costedTranscriptPeakQubits_le_of_eq' {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P₁ P₂ : CostedBatchProtocol d Out B} (h : P₁ = P₂) (Q : ℕ)
    (h₂ : ∀ τ : P₂.Transcript, P₂.transcriptPeakQubits τ ≤ Q) :
    ∀ τ : P₁.Transcript, P₁.transcriptPeakQubits τ ≤ Q := by
  subst h; exact h₂

private lemma costedTranscriptWork_le_of_eq' {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P₁ P₂ : CostedBatchProtocol d Out B} (h : P₁ = P₂) (C : ℕ)
    (h₂ : ∀ τ : P₂.Transcript, P₂.transcriptWork τ ≤ C) :
    ∀ τ : P₁.Transcript, P₁.transcriptWork τ ≤ C := by
  subst h; exact h₂

private lemma costedBind_oracleCalls_eq_zero {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
    (hP : ∀ τ : P.Transcript, P.transcriptOracleCalls τ = 0)
    (hf : ∀ a (τ : (f a).Transcript), (f a).transcriptOracleCalls τ = 0) :
    ∀ τ : (P.costedBind f).Transcript, (P.costedBind f).transcriptOracleCalls τ = 0 := fun τ => by
  rw [CostedBatchProtocol.costedBind_transcriptOracleCalls,
    hP (CostedBatchProtocol.costedBindTranscriptEquiv P f τ).1,
    hf _ (CostedBatchProtocol.costedBindTranscriptEquiv P f τ).2]

private lemma costedMap_oracleCalls_eq_zero {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : α → β) (b q : ℕ) (P : CostedBatchProtocol d α B)
    (hP : ∀ τ : P.Transcript, P.transcriptOracleCalls τ = 0) :
    ∀ τ : (CostedBatchProtocol.costedMap g b q P).Transcript,
      (CostedBatchProtocol.costedMap g b q P).transcriptOracleCalls τ = 0 := fun τ =>
  Nat.eq_zero_of_le_zero (CostedBatchProtocol.costedMap_transcriptOracleCalls_le g b q P (fun t => (hP t).le) τ)

private lemma costedRepeat_oracleCalls_eq_zero {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (N : ℕ) (P : CostedBatchProtocol d α B)
    (hP : ∀ τ : P.Transcript, P.transcriptOracleCalls τ = 0) :
    ∀ τ : (CostedBatchProtocol.costedRepeat N P).Transcript,
      (CostedBatchProtocol.costedRepeat N P).transcriptOracleCalls τ = 0 := fun τ => by
  have h := CostedBatchProtocol.costedRepeat_transcriptOracleCalls_le N P (C := 0) (fun t => (hP t).le) τ
  simpa using h

private lemma costedSeq_oracleCalls_eq_zero {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (N : ℕ) (Ps : Fin N → CostedBatchProtocol d α B)
    (hP : ∀ i (τ : (Ps i).Transcript), (Ps i).transcriptOracleCalls τ = 0) :
    ∀ τ : (CostedBatchProtocol.costedSeq N Ps).Transcript,
      (CostedBatchProtocol.costedSeq N Ps).transcriptOracleCalls τ = 0 := fun τ => by
  have h := CostedBatchProtocol.costedSeq_transcriptOracleCalls_le N Ps (fun _ => 0) (fun i t => (hP i t).le) τ
  simpa using h

private lemma costedDepSeq_oracleCalls_eq_zero {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (N : ℕ) {α : Fin N → Type} (Ps : ∀ i : Fin N, CostedBatchProtocol d (α i) B)
    (hP : ∀ i (τ : (Ps i).Transcript), (Ps i).transcriptOracleCalls τ = 0) :
    ∀ τ : (CostedBatchProtocol.costedDepSeq N Ps).Transcript,
      (CostedBatchProtocol.costedDepSeq N Ps).transcriptOracleCalls τ = 0 := fun τ => by
  have h := CostedBatchProtocol.costedDepSeq_transcriptOracleCalls_le N Ps (fun _ => 0) (fun i t => (hP i t).le) τ
  simpa using h

private lemma addEntryCost_oracleCalls_eq_zero {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (b q : ℕ) (P : CostedBatchProtocol d α B)
    (hP : ∀ τ : P.Transcript, P.transcriptOracleCalls τ = 0) :
    ∀ τ : (CostedBatchProtocol.addEntryCost b q P).Transcript,
      (CostedBatchProtocol.addEntryCost b q P).transcriptOracleCalls τ = 0 := fun τ => by
  rw [CostedBatchProtocol.addEntryCost_transcriptOracleCalls]
  exact hP _

private lemma constRandCosted_oracleCalls_eq_zero {d : Type} [Fintype d] [DecidableEq d] {B k : ℕ}
    (hk : 0 < k) (p : ProbDistribution (Fin k)) (b q : ℕ) :
    ∀ τ : (constRandCosted (d := d) (B := B) hk p b q).Transcript,
      (constRandCosted (d := d) (B := B) hk p b q).transcriptOracleCalls τ = 0 := fun τ => by
  rcases τ with ⟨_, ⟨⟩⟩; rfl

private lemma singleCopyCosted_oracleCalls_zero {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [Nonempty Out] (Λ : POVM Out d) (g b q : ℕ) :
    ∀ τ : (singleCopyCosted Λ g 0 b q).Transcript,
      (singleCopyCosted Λ g 0 b q).transcriptOracleCalls τ = 0 := fun τ => by
  rcases τ with ⟨_, ⟨⟩⟩; simp [singleCopyCosted, CostedBatchProtocol.transcriptOracleCalls]

private lemma twoCopyCosted_oracleCalls_zero {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [Nonempty Out] (Λ : POVM Out (d × d)) (g b q : ℕ) :
    ∀ τ : (twoCopyCosted Λ g 0 b q).Transcript,
      (twoCopyCosted Λ g 0 b q).transcriptOracleCalls τ = 0 := fun τ => by
  rcases τ with ⟨_, ⟨⟩⟩; simp [twoCopyCosted, CostedBatchProtocol.transcriptOracleCalls]

private lemma compiledOffsetCellsCosted_oracleCalls {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (S : ℕ) (M_s : Fin S → ℕ) (hM : ∀ q, 0 < M_s q) (p_bits : ℕ)
      (τ : (compiledOffsetCellsCosted (d := d) (B := B) S M_s hM p_bits).Transcript),
      CostedBatchProtocol.transcriptOracleCalls τ = 0
  | 0, _, _, _, ⟨⟩ => rfl
  | S + 1, M_s, hM, p_bits, τ =>
      costedTranscriptOracleCalls_eq_zero_of_eq (by rfl)
        (costedBind_oracleCalls_eq_zero _ _
          (compiledOffsetCellsCosted_oracleCalls S (fun q => M_s q.castSucc) (fun q => hM q.castSucc) p_bits)
          (fun _ => costedMap_oracleCalls_eq_zero _ 0 0 _ (constRandCosted_oracleCalls_eq_zero _ _ _ _))) τ

private lemma costedDepPathPair_oracleCalls {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (α : ℕ → Type) (stepP : ∀ k : ℕ, DepPrefix α k → CostedBatchProtocol d (α k) B)
    (hstep : ∀ k pref (τ : (stepP k pref).Transcript), CostedBatchProtocol.transcriptOracleCalls τ = 0) :
    ∀ (K : ℕ) (τ : (costedDepPathPair α stepP K).Transcript),
      CostedBatchProtocol.transcriptOracleCalls τ = 0
  | 0, ⟨⟩ => rfl
  | K + 1, τ =>
      costedTranscriptOracleCalls_eq_zero_of_eq (by rfl)
        (costedBind_oracleCalls_eq_zero _ _
          (costedDepPathPair_oracleCalls α stepP hstep K)
          (fun pref => costedMap_oracleCalls_eq_zero _ 0 0 _ (hstep K pref))) τ

private lemma compiledPairTrainCircuit_readout_oracleCalls {n m : ℕ} (C : CompiledPairTrainCircuit n m)
    (sk : SolovayKitaevSpec) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    ∀ τ : (C.compiledReadoutCosted sk hα p_bits).Transcript,
      CostedBatchProtocol.transcriptOracleCalls τ = 0 :=
  costedTranscriptOracleCalls_eq_zero_of_eq (by rfl)
    (costedBind_oracleCalls_eq_zero _ _ (constRandCosted_oracleCalls_eq_zero _ _ _ _)
      (fun _ => twoCopyCosted_oracleCalls_zero _ _ _ _))

private lemma compiledPairVerifCircuit_readout_oracleCalls {n m : ℕ} (C : CompiledPairVerifCircuit n m)
    (sk : SolovayKitaevSpec) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    ∀ τ : (C.compiledReadoutCosted sk hα p_bits).Transcript,
      CostedBatchProtocol.transcriptOracleCalls τ = 0 :=
  costedTranscriptOracleCalls_eq_zero_of_eq (by rfl)
    (costedBind_oracleCalls_eq_zero _ _ (constRandCosted_oracleCalls_eq_zero _ _ _ _)
      (fun _ => singleCopyCosted_oracleCalls_zero _ _ _ _))

private lemma compiledPairVerifCircuit_bellCompare_oracleCalls {n m : ℕ} (C : CompiledPairVerifCircuit n m)
    (sk : SolovayKitaevSpec) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    ∀ τ : (C.compiledBellCompareCosted sk hα p_bits).Transcript,
      CostedBatchProtocol.transcriptOracleCalls τ = 0 :=
  costedTranscriptOracleCalls_eq_zero_of_eq (by rfl)
    (costedBind_oracleCalls_eq_zero _ _ (constRandCosted_oracleCalls_eq_zero _ _ _ _)
      (fun _ => costedBind_oracleCalls_eq_zero _ _ (constRandCosted_oracleCalls_eq_zero _ _ _ _)
        (fun _ => costedBind_oracleCalls_eq_zero _ _ (constRandCosted_oracleCalls_eq_zero _ _ _ _)
          (fun _ => twoCopyCosted_oracleCalls_zero _ _ _ _))))

private lemma compiledPairTransitionStepCosted_oracleCalls (sk : SolovayKitaevSpec)
    {n m G : ℕ} (hm : 1 ≤ m) (a u : ℝ) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (cbun : CompiledPairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ) (k' : ℕ)
    (pref : DepPrefix (pairTransitionStepV a u cbun.toIdeal) k') :
    ∀ τ : (compiledPairTransitionStepCosted sk hm a u hα p_bits cbun p_pos z_prev k' pref).Transcript,
      CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  by_cases hk0 : k' = 0
  · refine costedTranscriptOracleCalls_eq_zero_of_eq (by unfold compiledPairTransitionStepCosted; exact dite_eq_left hk0) ?_
    exact costedMap_oracleCalls_eq_zero _ 0 0 _
      (costedRepeat_oracleCalls_eq_zero _ _
        (costedBind_oracleCalls_eq_zero _ _
          (costedDepSeq_oracleCalls_eq_zero G _ (fun g' => compiledPairVerifCircuit_readout_oracleCalls (cbun.circ g') sk hα p_bits))
          (fun _ => costedMap_oracleCalls_eq_zero _ _ 0 _ (compiledOffsetCellsCosted_oracleCalls _ _ _ p_bits))))
  · by_cases hk_lt : k' < 2 * rotStep (pauliR a) 1 + 1
    · by_cases hks : k' ≤ rotStep (pauliR a) 1
      · refine costedTranscriptOracleCalls_eq_zero_of_eq
          (by unfold compiledPairTransitionStepCosted; rw [dite_eq_right hk0, dite_eq_left hk_lt, ite_eq_left hks]) ?_
        exact addEntryCost_oracleCalls_eq_zero _ 0 _
          (costedMap_oracleCalls_eq_zero _ 0 0 _
            (costedRepeat_oracleCalls_eq_zero _ _
              (costedBind_oracleCalls_eq_zero _ _ (twoCopyCosted_oracleCalls_zero _ _ _ _)
                (fun _ => costedMap_oracleCalls_eq_zero _ _ 0 _ (compiledOffsetCellsCosted_oracleCalls _ _ _ p_bits)))))
      · refine costedTranscriptOracleCalls_eq_zero_of_eq
          (by unfold compiledPairTransitionStepCosted; rw [dite_eq_right hk0, dite_eq_left hk_lt, ite_eq_right hks]) ?_
        exact addEntryCost_oracleCalls_eq_zero _ 0 _
          (costedMap_oracleCalls_eq_zero _ 0 0 _
            (costedRepeat_oracleCalls_eq_zero _ _
              (costedBind_oracleCalls_eq_zero _ _ (singleCopyCosted_oracleCalls_zero _ _ _ _)
                (fun _ => costedMap_oracleCalls_eq_zero _ _ 0 _ (compiledOffsetCellsCosted_oracleCalls _ _ _ p_bits)))))
    · refine costedTranscriptOracleCalls_eq_zero_of_eq
        (by unfold compiledPairTransitionStepCosted; rw [dite_eq_right hk0, dite_eq_right hk_lt]) ?_
      exact costedMap_oracleCalls_eq_zero _ 0 0 _
        (costedRepeat_oracleCalls_eq_zero _ _
          (costedMap_oracleCalls_eq_zero _ _ 0 _ (compiledOffsetCellsCosted_oracleCalls _ _ _ p_bits)))

private lemma compiledPairTransitionCosted_oracleCalls (sk : SolovayKitaevSpec)
    {n m G : ℕ} (hm : 1 ≤ m) (a u : ℝ) (hu : 0 < u) (E : ℕ) (isFinal : Bool)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (cbun : CompiledPairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ) :
    ∀ τ : (compiledPairTransitionCosted sk hm a u hu E isFinal ha_pos ha_le ha_pow hα p_bits cbun p_pos z_prev).Transcript,
      CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  refine costedTranscriptOracleCalls_eq_zero_of_eq (by rfl)
    (costedBind_oracleCalls_eq_zero _ _
      (costedDepPathPair_oracleCalls _ _
        (compiledPairTransitionStepCosted_oracleCalls sk hm a u hα p_bits cbun p_pos z_prev) _)
      (fun _ => costedBind_oracleCalls_eq_zero _ _
        (costedRepeat_oracleCalls_eq_zero _ _ (compiledPairVerifCircuit_bellCompare_oracleCalls _ sk hα p_bits))
        (fun _ => ?_)))
  cases isFinal with
  | false => exact fun τ => CostedBatchProtocol.transcriptOracleCalls_halt _ _ _ τ
  | true =>
      exact costedBind_oracleCalls_eq_zero _ _
        (costedRepeat_oracleCalls_eq_zero _ _ (compiledPairTrainCircuit_readout_oracleCalls _ sk hα p_bits))
        (fun _ => costedMap_oracleCalls_eq_zero _ _ 0 _
          (costedRepeat_oracleCalls_eq_zero _ _ (compiledPairVerifCircuit_readout_oracleCalls _ sk hα p_bits)))

private lemma compiledPairRetrySubCosted_oracleCalls (sk : SolovayKitaevSpec)
    {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (p_pos : Fin m₀ → ℝ)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    ∀ (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (cst : CompiledPairRetryState n m₀)
      (τ : (compiledPairRetrySubCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits r idx isFinal E_end cst).Transcript),
      CostedBatchProtocol.transcriptOracleCalls τ = 0
  | 0, idx, isFinal, E_end, cst => by
      by_cases hne : cst.active.Nonempty
      · set H := (2 ^ R) ^ 2
        set t_cur := pauliScheduleStrength H m₀ a idx
        by_cases hwf : (∀ g : Fin cst.groups.length, (cst.groups.get g).2.u = t_cur) ∧
            (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
              (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
              hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂)
        · refine costedTranscriptOracleCalls_eq_zero_of_eq
            (by unfold compiledPairRetrySubCosted; rw [dite_eq_left hne, dite_eq_left hwf]) ?_
          exact costedMap_oracleCalls_eq_zero _ m₀ 0 _
            (compiledPairTransitionCosted_oracleCalls sk _ a _ _ E_end isFinal ha_pos ha_le ha_pow hα p_bits _ _ _)
        · refine costedTranscriptOracleCalls_eq_zero_of_eq
            (by unfold compiledPairRetrySubCosted; rw [dite_eq_left hne, dite_eq_right hwf]) ?_
          exact fun τ => CostedBatchProtocol.transcriptOracleCalls_halt _ _ _ τ
      · refine costedTranscriptOracleCalls_eq_zero_of_eq
          (by unfold compiledPairRetrySubCosted; exact dite_eq_right hne) ?_
        exact fun τ => CostedBatchProtocol.transcriptOracleCalls_halt _ _ _ τ
  | r + 1, idx, isFinal, E_end, cst => by
      have hQ : ∀ (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : CompiledPairRetryState n m₀),
          ∀ tq : (compiledPairRetryQuarterCosted
            (compiledPairRetrySubCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits r)
            qIdx qFin qE curSt).Transcript,
          CostedBatchProtocol.transcriptOracleCalls tq = 0 := fun qIdx qFin qE curSt => by
        by_cases hne : curSt.active.Nonempty
        · refine costedTranscriptOracleCalls_eq_zero_of_eq
            (by unfold compiledPairRetryQuarterCosted; exact ite_eq_left hne) ?_
          exact costedBind_oracleCalls_eq_zero _ _
            (compiledPairRetrySubCosted_oracleCalls sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits r qIdx qFin qE curSt)
            (fun _ => costedMap_oracleCalls_eq_zero _ m₀ 0 _
              (compiledPairRetrySubCosted_oracleCalls sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits r qIdx qFin qE _))
        · refine costedTranscriptOracleCalls_eq_zero_of_eq
            (by unfold compiledPairRetryQuarterCosted; exact ite_eq_right hne) ?_
          exact fun τ => CostedBatchProtocol.transcriptOracleCalls_halt _ _ _ τ
      refine costedTranscriptOracleCalls_eq_zero_of_eq (by rfl) ?_
      exact costedBind_oracleCalls_eq_zero _ _ (hQ idx false (2 ^ (r + 1)) cst)
        (fun _ => costedBind_oracleCalls_eq_zero _ _ (hQ _ false (2 ^ (r + 1)) _)
          (fun _ => costedBind_oracleCalls_eq_zero _ _ (hQ _ false (2 ^ (r + 1)) _)
            (fun _ => costedMap_oracleCalls_eq_zero _ m₀ 0 _ (hQ _ isFinal E_end _))))

private lemma compiledPairRoundCosted_oracleCalls (sk : SolovayKitaevSpec)
    {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (p_pos : Fin m₀ → ℝ)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (τ : (compiledPairRoundCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  refine costedTranscriptOracleCalls_eq_zero_of_eq (by unfold compiledPairRoundCosted; rfl) ?_ τ
  exact costedBind_oracleCalls_eq_zero _ _
    (costedRepeat_oracleCalls_eq_zero _ _ (compiledPairVerifCircuit_bellCompare_oracleCalls _ sk hα p_bits))
    (fun _ => costedMap_oracleCalls_eq_zero _ _ 0 _
      (compiledPairRetrySubCosted_oracleCalls sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits R 0 true (2 ^ R) _))

private lemma compiledPairVotingLoopCosted_oracleCalls (sk : SolovayKitaevSpec)
    {n L : ℕ} (labels : Fin L → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    ∀ (tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ)
      (τ : (compiledPairVotingLoopCosted sk labels R a ha_pos ha_le ha_pow p_pilot activeMask hα p_bits tLeft voteCounts).Transcript),
      CostedBatchProtocol.transcriptOracleCalls τ = 0
  | 0, _ => fun ⟨⟩ => rfl
  | tLeft + 1, voteCounts => by
      by_cases hm₀ : 1 ≤ ∑ i : Fin (max 2 L),
          if hi : i.val < L then
            if activeMask ⟨i.val, hi⟩ = true then
              pauliPositionCount (max 2 L) (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))) ^ (voteCounts j)) i
            else 0
          else 0
      · refine costedTranscriptOracleCalls_eq_zero_of_eq
          (by unfold compiledPairVotingLoopCosted; exact dite_eq_left hm₀) ?_
        exact costedBind_oracleCalls_eq_zero _ _
          (compiledPairRoundCosted_oracleCalls sk _ R a ha_pos ha_le ha_pow hm₀ _ hα p_bits)
          (fun _ => costedBind_oracleCalls_eq_zero _ _ (compiledOffsetCellsCosted_oracleCalls _ _ _ p_bits)
            (fun _ => costedMap_oracleCalls_eq_zero _ _ 0 _
              (compiledPairVotingLoopCosted_oracleCalls sk labels R a ha_pos ha_le ha_pow p_pilot activeMask hα p_bits tLeft _)))
      · refine costedTranscriptOracleCalls_eq_zero_of_eq
          (by unfold compiledPairVotingLoopCosted; exact dite_eq_right hm₀) ?_
        exact fun τ => CostedBatchProtocol.transcriptOracleCalls_halt _ _ _ τ

/-- Exact zero-oracle theorem directly for `compiledPairMainCosted`! -/
theorem compiledPairMainCosted_oracleCalls_eq_zero (sk : SolovayKitaevSpec)
    {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (τ : (compiledPairMainCosted sk hM P ε δ hε0 hε1 hδ0 hδ1).Transcript) :
    (compiledPairMainCosted sk hM P ε δ hε0 hε1 hδ0 hδ1).transcriptOracleCalls τ = 0 := by
  refine costedTranscriptOracleCalls_eq_zero_of_eq (by rfl)
    (costedMap_oracleCalls_eq_zero _ _ 0 _
      (costedRepeat_oracleCalls_eq_zero _ _ ?_)) τ
  set labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  set M₀ := max 2 labelSet.card
  set d₀ := (pauliCommMatrix P).rank / 2
  set prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  by_cases hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2
  · refine costedTranscriptOracleCalls_eq_zero_of_eq
      (by unfold compiledPairRunCosted; exact dite_eq_left hsmall) ?_
    exact costedMap_oracleCalls_eq_zero _ _ 0 _
      (costedSeq_oracleCalls_eq_zero _ _ (fun _ =>
        costedRepeat_oracleCalls_eq_zero _ _ (singleCopyCosted_oracleCalls_zero _ _ _ _)))
  · refine costedTranscriptOracleCalls_eq_zero_of_eq
      (by unfold compiledPairRunCosted; exact dite_eq_right hsmall) ?_
    exact costedBind_oracleCalls_eq_zero _ _
      (costedRepeat_oracleCalls_eq_zero _ _ (twoCopyCosted_oracleCalls_zero _ _ _ _))
      (fun _ => costedMap_oracleCalls_eq_zero _ _ 0 _
        (compiledPairVotingLoopCosted_oracleCalls sk _ _ _ _ _ _ _ _ _ _ _ _))

/-! ### Direct Single-Protocol Certification of `compiledPairMainCosted` (Eliminating Existential `P_costed` Gap) -/

private lemma toProtocol_costedBind_eq' {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B) :
    (CostedBatchProtocol.costedBind P f).toProtocol =
      protoBind P.toProtocol (fun a => (f a).toProtocol) :=
  (CostedBatchProtocol.toProtocol_costedBind P f).trans (batchBind_eq_protoBind _ _)

private lemma toProtocol_costedMap_eq' {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : α → β) (b q : ℕ) (P : CostedBatchProtocol d α B) :
    (CostedBatchProtocol.costedMap g b q P).toProtocol = protoMap g P.toProtocol :=
  (CostedBatchProtocol.toProtocol_costedMap g b q P).trans (batchMap_eq_protoMap _ _)

private lemma toProtocol_costedRepeat_eq' {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (N : ℕ) (P : CostedBatchProtocol d α B) :
    (CostedBatchProtocol.costedRepeat N P).toProtocol = protoRepeat N P.toProtocol :=
  (CostedBatchProtocol.toProtocol_costedRepeat N P).trans (batchRepeat_eq_protoRepeat _ _)

private lemma toProtocol_costedSeq_eq' {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (N : ℕ) (Ps : Fin N → CostedBatchProtocol d α B) :
    (CostedBatchProtocol.costedSeq N Ps).toProtocol = protoSeq N (fun i => (Ps i).toProtocol) :=
  (CostedBatchProtocol.toProtocol_costedSeq N Ps).trans (batchSeq_eq_protoSeq _ _)

private noncomputable def exactPairPilotProb {n L : ℕ} (labels : Fin L → PauliString n)
    (V_J : ℕ) (pilotOuts : Fin V_J → Fin n → Qubit × Qubit) : Fin L → ℝ :=
  fun l => (V_J : ℝ)⁻¹ * ∑ s' : Fin V_J, bellPauliSign (labels l) (pilotOuts s') / 4

private noncomputable def exactPairActiveMask {n L : ℕ} (labels : Fin L → PauliString n)
    (a : ℝ) (V_J : ℕ) (pilotOuts : Fin V_J → Fin n → Qubit × Qubit) : Fin L → Bool :=
  fun l => decide (2 * a ^ 2 ≤ exactPairPilotProb labels V_J pilotOuts l)

private noncomputable def exactPairPost {n M : ℕ} (P : Fin M → PauliString n)
    (a : ℝ) (V_J T : ℕ) (pilotOuts : Fin V_J → Fin n → Qubit × Qubit)
    (roundVotes : Fin T → Fin ((Finset.univ.image P).erase (pauliId n)).card → Option Bool) : Fin M → ℝ :=
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let eL := labelSet.pauliLabelOrder
  let labels : Fin labelSet.card → PauliString n := fun l => (eL.symm l).1
  let p_pilot := exactPairPilotProb labels V_J pilotOuts
  let activeMask := exactPairActiveMask labels a V_J pilotOuts
  fun i =>
    if hId : P i = pauliId n then 1
    else
      let l := eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩
      if activeMask l = false then 0
      else
        let posVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card
        let negVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card
        let sgn : ℝ := if negVotes ≤ posVotes then 1 else -1
        sgn * (a * (Int.floor (2 * Real.sqrt (p_pilot l) / a) : ℝ))

private def exPairKV : ℝ := 8192 / pauliC1 ^ 2
private def exPairKN : ℝ := (2 : ℝ) ^ 55 * pairLambda * 65536
private def exPairKS : ℝ := 256 * (2 : ℝ) ^ 18 * 256
private def exPairKtmin : ℝ := (2 / pauliC1) * (2 : ℝ) ^ 72
private def exPairKC : ℝ := max 1 (18 * exPairKN * 32768)
private def exPairKvf : ℝ := 128 * exPairKS * exPairKtmin
private def exPairKcMax : ℝ := 4 * exPairKS * exPairKtmin
private def exPairKD : ℝ := max (2 * (4 + 16 * exPairKcMax ^ 2 + 16 * exPairKcMax + 1)) (exPairKvf + 1)
private def exPairKB : ℝ := exPairKS + 2 * (exPairKtmin + 1) + exPairKvf + 2
private def exPairKα : ℝ := 2 * exPairKC * (4 : ℝ) ^ 32
private def exPairKpb : ℝ := 2 * exPairKC * exPairKB * (4 : ℝ) ^ 32 + 47
private def exPairKR : ℝ := exPairKD + exPairKD ^ 2 * exPairKα + 1
private def exPairKpmax : ℝ := 24 * exPairKR * exPairKα + 108
private def exPairKpulse (sk : SolovayKitaevSpec) : ℝ :=
  12 * exPairKR * (32 + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * exPairKpmax ^ sk.polyDeg) + 1
private def exPairKwu (sk : SolovayKitaevSpec) : ℝ :=
  (exPairKS * exPairKpb + exPairKpb) + (2 * ((exPairKtmin + 1) * exPairKpb + exPairKpb) + 2) +
    ((2 * exPairKS + 1) * 2 * exPairKpb) + (2 + 6 * exPairKpb + 12 + exPairKpb) + 3 * exPairKpulse sk
private def exPairKrun (sk : SolovayKitaevSpec) : ℝ :=
  4 * exPairKV * 16 * 65536 + exPairKC * (exPairKwu sk + 2) +
    256 * (4 * exPairKpb + 1) + (exPairKV * 16 * 65536 + 257)
private def exPairPolyDeg (sk : SolovayKitaevSpec) : ℕ := sk.polyDeg + 77
private def exPairTimeConst (sk : SolovayKitaevSpec) : ℝ :=
  max (2 * (100 * 65536)) (6 * exPairKrun sk + 36)

private lemma exPairKV_pos : 0 < exPairKV := by have := pauliC1_pos; unfold exPairKV; positivity
private lemma exPairKN_pos : 0 < exPairKN := by have := pairLambda_pos; unfold exPairKN; positivity
private lemma exPairKS_pos : 0 < exPairKS := by unfold exPairKS; positivity
private lemma exPairKtmin_pos : 0 < exPairKtmin := by have := pauliC1_pos; unfold exPairKtmin; positivity
private lemma exPairKC_pos : 0 < exPairKC := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
private lemma exPairKvf_pos : 0 < exPairKvf := by have := exPairKS_pos; have := exPairKtmin_pos; unfold exPairKvf; positivity
private lemma exPairKcMax_pos : 0 < exPairKcMax := by have := exPairKS_pos; have := exPairKtmin_pos; unfold exPairKcMax; positivity
private lemma exPairKD_pos : 0 < exPairKD := lt_of_lt_of_le (by have := exPairKvf_pos; positivity) (le_max_right _ _)
private lemma exPairKB_pos : 0 < exPairKB := by have := exPairKS_pos; have := exPairKtmin_pos; have := exPairKvf_pos; unfold exPairKB; positivity
private lemma exPairKα_pos : 0 < exPairKα := by have := exPairKC_pos; unfold exPairKα; positivity
private lemma exPairKpb_pos : 0 < exPairKpb := by have := exPairKC_pos; have := exPairKB_pos; unfold exPairKpb; positivity
private lemma exPairKR_pos : 0 < exPairKR := by have := exPairKD_pos; have := exPairKα_pos; unfold exPairKR; positivity
private lemma exPairKpmax_pos : 0 < exPairKpmax := by have := exPairKR_pos; have := exPairKα_pos; unfold exPairKpmax; positivity
private lemma exPairKpulse_pos (sk : SolovayKitaevSpec) : 0 < exPairKpulse sk := by
  have := exPairKR_pos; have := exPairKpmax_pos; have := sk.constC_pos; unfold exPairKpulse; positivity
private lemma exPairKwu_pos (sk : SolovayKitaevSpec) : 0 < exPairKwu sk := by
  have := exPairKS_pos; have := exPairKpb_pos; have := exPairKtmin_pos; have := exPairKpulse_pos sk; unfold exPairKwu; positivity
private lemma exPairKrun_pos (sk : SolovayKitaevSpec) : 0 < exPairKrun sk := by
  have := exPairKV_pos; have := exPairKC_pos; have := exPairKwu_pos sk; have := exPairKpb_pos; unfold exPairKrun; positivity
private lemma exPairTimeConst_pos (sk : SolovayKitaevSpec) : 0 < exPairTimeConst sk :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private lemma exPauliPulseWorkBound_poly_le (sk : SolovayKitaevSpec) {q K : ℕ} {D α X : ℝ}
    (hX1 : 1 ≤ X) (hq : (q : ℝ) ≤ 4 * X) (hK1 : 1 ≤ K) (hK : (K : ℝ) ≤ 12 * X)
    (hD0 : 0 ≤ D) (hD : D ≤ exPairKD * X ^ 15)
    (hα0 : 0 < α) (hα1 : 1 ≤ α⁻¹) (hα_inv : α⁻¹ ≤ exPairKα * X ^ 38) :
    (pauliPulseWorkBound sk q K D α : ℝ) ≤ exPairKpulse sk * X ^ (sk.polyDeg + 70) := by
  have hX_mono : ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → X ^ a₁ ≤ X ^ a₂ := fun h => pow_le_pow_right₀ hX1 h
  have := exPairKD_pos; have := exPairKα_pos; have := exPairKR_pos; have := exPairKpmax_pos
  set Rmax : ℕ := max 1 (Nat.ceil (max D (D ^ 2 / α)))
  set pmax : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (Rmax : ℝ) * (K : ℝ) / α)))
  have hR_le : (Rmax : ℝ) ≤ exPairKR * X ^ 68 := by
    have harg_nn : 0 ≤ max D (D ^ 2 / α) := le_trans hD0 (le_max_left _ _)
    have hceil : (Rmax : ℝ) ≤ max D (D ^ 2 / α) + 1 := by
      dsimp only [Rmax]
      rcases max_cases 1 (Nat.ceil (max D (D ^ 2 / α))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith
      · rw [hm]; exact (Nat.ceil_lt_add_one harg_nn).le
    have hD68 : D ≤ exPairKD * X ^ 68 := hD.trans (mul_le_mul_of_nonneg_left (hX_mono (by omega)) exPairKD_pos.le)
    have hD2α : D ^ 2 / α ≤ exPairKD ^ 2 * exPairKα * X ^ 68 := by
      rw [div_eq_mul_inv]
      calc D ^ 2 * α⁻¹ ≤ (exPairKD * X ^ 15) ^ 2 * (exPairKα * X ^ 38) :=
            mul_le_mul (pow_le_pow_left₀ hD0 hD 2) hα_inv (inv_nonneg.mpr hα0.le) (by positivity)
        _ = exPairKD ^ 2 * exPairKα * X ^ 68 := by ring
    have hmx : max D (D ^ 2 / α) ≤ (exPairKD + exPairKD ^ 2 * exPairKα) * X ^ 68 := by
      refine max_le ?_ ?_
      · have : 0 ≤ exPairKD ^ 2 * exPairKα * X ^ 68 := by positivity
        linarith
      · have : 0 ≤ exPairKD * X ^ 68 := by positivity
        linarith
    have h168 : (1 : ℝ) ≤ X ^ 68 := one_le_pow₀ hX1
    unfold exPairKR; linarith
  have hp_le : (pmax : ℝ) ≤ exPairKpmax * X := by
    have hR1 : (1 : ℝ) ≤ (Rmax : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
    have hK1r : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1
    have harg_ge1 : 1 ≤ 2 * (Rmax : ℝ) * (K : ℝ) / α := by
      rw [div_eq_mul_inv]
      nlinarith [mul_le_mul hR1 hK1r (by norm_num) (by linarith)]
    have hceil : (pmax : ℝ) ≤ Real.logb 2 (2 * (Rmax : ℝ) * (K : ℝ) * α⁻¹) + 1 := by
      dsimp only [pmax]
      rw [div_eq_mul_inv]
      have hnn : 0 ≤ Real.logb 2 (2 * (Rmax : ℝ) * (K : ℝ) * α⁻¹) :=
        Real.logb_nonneg one_lt_two (by rwa [← div_eq_mul_inv])
      rcases max_cases 1 (Nat.ceil (Real.logb 2 (2 * (Rmax : ℝ) * (K : ℝ) * α⁻¹))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith
      · rw [hm]; exact (Nat.ceil_lt_add_one hnn).le
    have harg_ub : 2 * (Rmax : ℝ) * (K : ℝ) * α⁻¹ ≤ (24 * exPairKR * exPairKα) * X ^ 107 := by
      calc 2 * (Rmax : ℝ) * (K : ℝ) * α⁻¹
          ≤ 2 * (exPairKR * X ^ 68) * (12 * X) * (exPairKα * X ^ 38) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hR_le (by norm_num)) hK (Nat.cast_nonneg _) (by positivity))
              hα_inv (inv_nonneg.mpr hα0.le) (by positivity)
        _ = (24 * exPairKR * exPairKα) * X ^ 107 := by ring
    have h24_ge1 : (1 : ℝ) ≤ 24 * exPairKR * exPairKα := by
      have hKR1 : 1 ≤ exPairKR := by unfold exPairKR; linarith [show 0 ≤ exPairKD + exPairKD ^ 2 * exPairKα by positivity]
      have hKα1 : 1 ≤ exPairKα := by
        have hKC1 : 1 ≤ exPairKC := le_max_left 1 _
        unfold exPairKα; nlinarith [show (1 : ℝ) ≤ (4 : ℝ) ^ 32 by norm_num]
      nlinarith
    have hlb := (Real.logb_le_logb_of_le one_lt_two (by positivity) harg_ub).trans
      (exact_log_poly hX1 (24 * exPairKR * exPairKα) 107 h24_ge1)
    unfold exPairKpmax; push_cast at hlb; linarith
  have hinner : 8 * (q : ℝ) + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (pmax : ℝ) ^ sk.polyDeg ≤
      (32 + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * exPairKpmax ^ sk.polyDeg) * X ^ (sk.polyDeg + 1) := by
    have hppow : (pmax : ℝ) ^ sk.polyDeg ≤ exPairKpmax ^ sk.polyDeg * X ^ sk.polyDeg := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le sk.polyDeg
    have hX1p : X ≤ X ^ (sk.polyDeg + 1) := by simpa only [pow_one] using hX_mono (show 1 ≤ sk.polyDeg + 1 by omega)
    have hXp : X ^ sk.polyDeg ≤ X ^ (sk.polyDeg + 1) := hX_mono (by omega)
    have hC0 := sk.constC_pos
    have ht1 : 8 * (q : ℝ) ≤ 32 * X ^ (sk.polyDeg + 1) := by nlinarith
    have ht2 : 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (pmax : ℝ) ^ sk.polyDeg ≤
        (2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * exPairKpmax ^ sk.polyDeg) * X ^ (sk.polyDeg + 1) := by
      calc 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (pmax : ℝ) ^ sk.polyDeg
          ≤ 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (exPairKpmax ^ sk.polyDeg * X ^ sk.polyDeg) :=
            mul_le_mul_of_nonneg_left hppow (by positivity)
        _ ≤ 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (exPairKpmax ^ sk.polyDeg * X ^ (sk.polyDeg + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXp (by positivity)) (by positivity)
        _ = (2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * exPairKpmax ^ sk.polyDeg) * X ^ (sk.polyDeg + 1) := by ring
    linarith
  have hprod : (Rmax : ℝ) * (K : ℝ) * (8 * (q : ℝ) + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (pmax : ℝ) ^ sk.polyDeg) ≤
      (12 * exPairKR * (32 + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * exPairKpmax ^ sk.polyDeg)) * X ^ (sk.polyDeg + 70) := by
    have hC0 := sk.constC_pos
    calc (Rmax : ℝ) * (K : ℝ) * (8 * (q : ℝ) + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (pmax : ℝ) ^ sk.polyDeg)
        ≤ ((exPairKR * X ^ 68) * (12 * X)) *
          ((32 + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * exPairKpmax ^ sk.polyDeg) * X ^ (sk.polyDeg + 1)) :=
          mul_le_mul (mul_le_mul hR_le hK (Nat.cast_nonneg _) (by positivity)) hinner (by positivity) (by positivity)
      _ = (12 * exPairKR * (32 + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * exPairKpmax ^ sk.polyDeg)) * X ^ (sk.polyDeg + 70) := by
          rw [show sk.polyDeg + 70 = 68 + 1 + (sk.polyDeg + 1) by omega, pow_add, pow_add, pow_one]; ring
  have hceil_out : (pauliPulseWorkBound sk q K D α : ℝ) ≤
      (Rmax : ℝ) * (K : ℝ) * (8 * (q : ℝ) + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (pmax : ℝ) ^ sk.polyDeg) + 1 := by
    unfold pauliPulseWorkBound
    exact (Nat.ceil_lt_add_one (by have := sk.constC_pos; positivity)).le
  have h1p : (1 : ℝ) ≤ X ^ (sk.polyDeg + 70) := one_le_pow₀ hX1
  unfold exPairKpulse; linarith

private lemma exPair_branch1_work (sk : SolovayKitaevSpec) {n M L b J : ℕ} {a X : ℝ}
    (hX4 : 4 ≤ X) (hJ1 : 1 ≤ J) (ha_pos : 0 < a) (ha_le8 : a ≤ 1 / 8)
    (ha_inv_X : a⁻¹ ≤ 16 * X) (hJ_le : (J : ℝ) ≤ 16 * X)
    (hb_le : (b : ℝ) ≤ 6 * X) (hL_X : (L : ℝ) ≤ X) (hM_X : (M : ℝ) ≤ X) (hn_X : (n : ℝ) ≤ X) :
    let K_dir := max 1 (Nat.ceil (40 * (J : ℝ) / a ^ 2))
    ((b * (L * (K_dir * (9 * n)) + (M * K_dir + M)) + M * b * b : ℕ) : ℝ) ≤
      exPairTimeConst sk * X ^ exPairPolyDeg sk := by
  intro K_dir
  have hX1 : 1 ≤ X := by linarith only [hX4]
  have hK_le : (K_dir : ℝ) ≤ 80 * (J : ℝ) * a⁻¹ ^ 2 := by
    have hbig : (1 : ℝ) ≤ 40 * (J : ℝ) / a ^ 2 := by
      have hJ1r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
      rw [one_le_div (sq_pos_of_pos ha_pos)]; nlinarith only [ha_pos, ha_le8, hJ1r]
    have hce : (K_dir : ℝ) ≤ 40 * (J : ℝ) / a ^ 2 + 1 := by
      dsimp only [K_dir]
      have hpos : 1 ≤ Nat.ceil (40 * (J : ℝ) / a ^ 2) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith only [hbig])).ne'
      rw [max_eq_right hpos]; exact (Nat.ceil_lt_add_one (by linarith only [hbig])).le
    rw [div_eq_mul_inv, ← inv_pow] at hce hbig; linarith only [hce, hbig]
  have hK_X : (K_dir : ℝ) ≤ 80 * (16 * X) * (256 * X ^ 2) := by
    have ha2 : a⁻¹ ^ 2 ≤ 256 * X ^ 2 := by
      have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_X 2
      rw [mul_pow, show (16 : ℝ) ^ 2 = 256 by norm_num] at h1; exact h1
    exact hK_le.trans (mul_le_mul (mul_le_mul_of_nonneg_left hJ_le (by norm_num)) ha2 (by positivity) (by positivity))
  have hwork7 : ((b * (L * (K_dir * (9 * n)) + (M * K_dir + M)) + M * b * b : ℕ) : ℝ) ≤
      (2 * (100 * 65536)) * X ^ 7 := by
    push_cast
    have h1 : (L : ℝ) * ((K_dir : ℝ) * (9 * (n : ℝ))) ≤ X * ((80 * (16 * X) * (256 * X ^ 2)) * (9 * X)) :=
      mul_le_mul hL_X (mul_le_mul hK_X (by linarith only [hn_X]) (by positivity) (by positivity))
        (by positivity) (by positivity)
    have h2 : (M : ℝ) * (K_dir : ℝ) ≤ X * (80 * (16 * X) * (256 * X ^ 2)) :=
      mul_le_mul hM_X hK_X (Nat.cast_nonneg _) (by positivity)
    have h3 : (M : ℝ) * (b : ℝ) * (b : ℝ) ≤ X * (6 * X) * (6 * X) :=
      mul_le_mul (mul_le_mul hM_X hb_le (Nat.cast_nonneg _) (by positivity)) hb_le (Nat.cast_nonneg _) (by positivity)
    have hX15 : X ≤ X ^ 5 := by simpa only [pow_one] using pow_le_pow_right₀ hX1 (show 1 ≤ 5 by omega)
    have hX45 : X ^ 4 ≤ X ^ 5 := pow_le_pow_right₀ hX1 (by omega)
    have hX37 : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ hX1 (by omega)
    have hinner : (L : ℝ) * ((K_dir : ℝ) * (9 * (n : ℝ))) + ((M : ℝ) * (K_dir : ℝ) + (M : ℝ)) ≤ 3276801 * X ^ 5 := by
      have h1' : X * ((80 * (16 * X) * (256 * X ^ 2)) * (9 * X)) = 2949120 * X ^ 5 := by ring
      have h2' : X * (80 * (16 * X) * (256 * X ^ 2)) = 327680 * X ^ 4 := by ring
      linarith only [h1, h2, h1', h2', hM_X, hX15, hX45]
    have hb_in : (b : ℝ) * ((L : ℝ) * ((K_dir : ℝ) * (9 * (n : ℝ))) + ((M : ℝ) * (K_dir : ℝ) + (M : ℝ))) ≤
        (6 * X) * (3276801 * X ^ 5) :=
      mul_le_mul hb_le hinner (by positivity) (by positivity)
    have h6 : (6 * X) * (3276801 * X ^ 5) = 19660806 * X ^ 6 := by ring
    have h3' : X * (6 * X) * (6 * X) = 36 * X ^ 3 := by ring
    have hX67 : 19660806 * X ^ 6 + 36 * X ^ 3 ≤ (2 * (100 * 65536)) * X ^ 7 := by
      have h4_le : (19660806 : ℝ) * X ^ 6 + 36 * X ^ 7 ≤ (2 * (100 * 65536)) * X ^ 7 := by
        rw [show (2 * (100 * 65536) : ℝ) * X ^ 7 = (2 * (100 * 65536) * X) * X ^ 6 by ring]
        have h36 : (36 : ℝ) * X ^ 7 = (36 * X) * X ^ 6 := by ring
        rw [h36]
        have : 19660806 + 36 * X ≤ 2 * (100 * 65536) * X := by linarith only [hX4]
        nlinarith [show (0 : ℝ) < X ^ 6 by positivity]
      linarith only [h4_le, hX37]
    linarith only [hb_in, h6, h3, h3', hX67]
  have hpow : X ^ 7 ≤ X ^ exPairPolyDeg sk := pow_le_pow_right₀ hX1 (by unfold exPairPolyDeg; omega)
  exact hwork7.trans (mul_le_mul (le_max_left _ _) hpow (by positivity) (exPairTimeConst_pos sk).le)

private lemma exPair_branch2_work (sk : SolovayKitaevSpec) {n M L M₀ d₀ b : ℕ} {ε X : ℝ}
    (prm : PairNoCapParams M₀ d₀ (min ε (1 / 2)))
    (hM₀_ge2 : 2 ≤ M₀) (hL_le_M : L ≤ M) (hM₀_le_M : M₀ ≤ M) (hd₀_le_M : d₀ ≤ M)
    (hX4 : 4 ≤ X) (hM_X : (M : ℝ) ≤ X) (hn_X : (n : ℝ) ≤ X)
    (hεinv_X : ε⁻¹ ≤ X) (hb_le : (b : ℝ) ≤ 6 * X)
    (ha_le8 : prm.a ≤ 1 / 8) (ha_inv_le : prm.a⁻¹ ≤ 16 * ε⁻¹)
    (hJ_le : (prm.J : ℝ) ≤ 16 * X) (h2J_poly : (2 : ℝ) ^ (8 * prm.J) ≤ (4 * X) ^ 32) :
    let m_max := 2 * M₀
    let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
    let T := 16 * prm.J / prm.ν
    let C_loop : ℕ := max 1 (T * (18 * pairN prm.a * (2 ^ prm.hExp) ^ 3))
    let B_coin : ℝ := (pauliS prm.a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
      pairVerifFieldBound prm.a m_max t_min 1 + (m_max : ℝ) / 2
    let α_pulse : ℝ := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ))
    let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
    let W_u := pairWorkUnit sk n m_max prm.a t_min 1 α_pulse p_bits
    let V_J := pauliV prm.a prm.J
    ((b * (V_J * (4 * n) +
        (T * ((9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) * (W_u + m_max) + 4 * M₀ * p_bits + M₀) +
          (L * V_J + M * T + M))) + M * b * b : ℕ) : ℝ) ≤
      exPairTimeConst sk * X ^ exPairPolyDeg sk := by
  intro m_max t_min T C_loop B_coin α_pulse p_bits W_u V_J
  have hX1 : 1 ≤ X := by linarith only [hX4]
  have hX_mono : ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → X ^ a₁ ≤ X ^ a₂ := fun h => pow_le_pow_right₀ hX1 h
  have := exPairKV_pos; have := exPairKN_pos; have := exPairKS_pos; have := exPairKtmin_pos
  have := exPairKC_pos; have := exPairKvf_pos; have := exPairKcMax_pos; have := exPairKD_pos
  have := exPairKB_pos; have := exPairKα_pos; have := exPairKpb_pos; have := exPairKR_pos
  have := exPairKpmax_pos; have := exPairKpulse_pos sk; have := exPairKwu_pos sk; have := exPairKrun_pos sk
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_pow : ∃ e : ℕ, prm.a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
  have hpb := pairParams_bounds ha_pos ha_le8 ha_pow
  have hJ1 : 1 ≤ prm.J := by rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have hH1 : 1 ≤ (2 ^ prm.hExp) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow prm.hExp 2 (by norm_num))
  have hm_max_pos : 1 ≤ m_max := by dsimp only [m_max]; omega
  have ht_min_pos : 0 < t_min := (pauliStartStrength_spec hH1 hm_max_pos ha_pos).1
  have hM0_X : (M₀ : ℝ) ≤ X := le_trans (by exact_mod_cast hM₀_le_M) hM_X
  have hL_X : (L : ℝ) ≤ X := le_trans (by exact_mod_cast hL_le_M) hM_X
  have hm_max_X : (m_max : ℝ) ≤ 2 * X := by dsimp only [m_max]; push_cast; linarith only [hM0_X]
  have ha_inv_X : prm.a⁻¹ ≤ 16 * X := ha_inv_le.trans (by linarith only [hεinv_X])
  have ha2_X : prm.a⁻¹ ^ 2 ≤ 256 * X ^ 2 := by
    have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_X 2
    rw [mul_pow, show (16 : ℝ) ^ 2 = 256 by norm_num] at h1; exact h1
  have ha4_X : prm.a⁻¹ ^ 4 ≤ 65536 * X ^ 4 := by
    have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_X 4
    rw [mul_pow, show (16 : ℝ) ^ 4 = 65536 by norm_num] at h1; exact h1
  have h2H_X : (2 : ℝ) ^ prm.H ≤ (2 : ℝ) ^ 68 * X ^ 4 := by
    have hR2 : 2 ≤ prm.hExp := prm.hhExp_ge2
    have hlt := prm.hH_min (prm.hExp - 1) (by omega)
    have hH_div : (prm.H : ℝ) = 4 * ((4 ^ (prm.hExp - 1) : ℕ) : ℝ) := by
      have : prm.H = 4 * 4 ^ (prm.hExp - 1) := by
        calc prm.H = 4 ^ prm.hExp := prm.hH_eq
          _ = 4 ^ ((prm.hExp - 1) + 1) := by congr 1; omega
          _ = 4 * 4 ^ (prm.hExp - 1) := pow_succ' 4 (prm.hExp - 1)
      exact_mod_cast this
    have hH_ub : (prm.H : ℝ) ≤ max 64 (4 * Real.logb 2 (1 + (d₀ : ℝ))) := by
      rcases max_cases (16 : ℝ) (Real.logb 2 (1 + (d₀ : ℝ))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm] at hlt; exact le_trans (by linarith only [hH_div, hlt]) (le_max_left _ _)
      · rw [hm] at hlt; exact le_trans (by linarith only [hH_div, hlt]) (le_max_right _ _)
    have h1d_X : 1 + (d₀ : ℝ) ≤ 2 * X := by
      have hd_M : (d₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd₀_le_M
      linarith only [hd_M, hM_X, hX1]
    have hpow_max : (2 : ℝ) ^ (prm.H : ℝ) ≤ max ((2 : ℝ) ^ (64 : ℝ)) ((2 : ℝ) ^ (4 * Real.logb 2 (1 + (d₀ : ℝ)))) := by
      rcases le_max_iff.mp hH_ub with h1 | h2
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two h1) (le_max_left _ _)
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two h2) (le_max_right _ _)
    have hright_le : (2 : ℝ) ^ (4 * Real.logb 2 (1 + (d₀ : ℝ))) ≤ (2 * X) ^ 4 := by
      rw [mul_comm 4, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) h1d_X 4
    have hleft_le : (2 : ℝ) ^ (64 : ℝ) ≤ (2 : ℝ) ^ 68 * X ^ 4 := by
      rw [show (2 : ℝ) ^ (64 : ℝ) = (2 : ℝ) ^ (64 : ℕ) by norm_num]
      nlinarith only [one_le_pow₀ (n := 4) hX1, show (0 : ℝ) < (2 : ℝ) ^ 64 by positivity,
        show (2 : ℝ) ^ 68 = 16 * (2 : ℝ) ^ 64 by norm_num]
    have hright_le2 : (2 * X) ^ 4 ≤ (2 : ℝ) ^ 68 * X ^ 4 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [← Real.rpow_natCast]; exact hpow_max.trans (max_le hleft_le (hright_le.trans hright_le2))
  have htmin_inv_X : t_min⁻¹ ≤ exPairKtmin * X ^ 5 := by
    have hts := pauliStartStrength_spec hH1 hm_max_pos ha_pos
    have hgt : pauliC1 * min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)) < 2 * t_min := by
      have hH_eq : (2 ^ prm.hExp) ^ 2 = prm.H := by
        rw [prm.hH_eq, ← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
      simpa [t_min, hH_eq] using hts.2.2.1
    have hmin_pos : 0 < min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)) := by
      have : (0 : ℝ) < (m_max : ℝ) := Nat.cast_pos.mpr hm_max_pos
      exact lt_min (by positivity) (by positivity)
    have hinv_le : t_min⁻¹ ≤ (2 / pauliC1) * (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹ := by
      have h1 := inv_anti₀ (mul_pos pauliC1_pos hmin_pos) hgt.le
      rw [mul_inv, mul_inv] at h1
      have h2 : t_min⁻¹ ≤ 2 * (pauliC1⁻¹ * (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹) := by
        linarith only [h1]
      simpa [div_eq_mul_inv, mul_assoc] using h2
    have hmax_inv : (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹ ≤ (2 : ℝ) ^ 72 * X ^ 5 := by
      rcases min_cases (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm, mul_inv, _root_.zpow_neg, inv_inv, zpow_natCast]
        calc prm.a⁻¹ * (2 : ℝ) ^ prm.H
            ≤ (16 * X) * ((2 : ℝ) ^ 68 * X ^ 4) := mul_le_mul ha_inv_X h2H_X (by positivity) (by positivity)
          _ = (2 : ℝ) ^ 72 * X ^ 5 := by ring
      · rw [hm, one_div, inv_inv]
        have h1 : (1 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm_max_pos
        have hsq : Real.sqrt (m_max : ℝ) ≤ (m_max : ℝ) := by
          nlinarith only [h1, Real.sq_sqrt (by linarith only [h1] : (0 : ℝ) ≤ (m_max : ℝ)), Real.sqrt_nonneg (m_max : ℝ)]
        have hX5 : X ≤ X ^ 5 := by simpa only [pow_one] using hX_mono (show 1 ≤ 5 by omega)
        nlinarith only [hsq, hm_max_X, hX5, hX1]
    calc t_min⁻¹ ≤ (2 / pauliC1) * ((2 : ℝ) ^ 72 * X ^ 5) :=
          hinv_le.trans (mul_le_mul_of_nonneg_left hmax_inv (by have := pauliC1_pos; positivity))
      _ = exPairKtmin * X ^ 5 := by unfold exPairKtmin; ring
  have hs_a_X : (pauliS prm.a : ℝ) ≤ exPairKS * X ^ 2 := by
    have hs_eq : (pauliS prm.a : ℝ) = 256 * (pauliR prm.a : ℝ) := by
      unfold pauliS rotStep; rw [div_one, Nat.ceil_natCast]; push_cast; ring
    rw [hs_eq, hpb.2.1, div_eq_mul_inv, ← inv_pow]
    calc 256 * ((2 : ℝ) ^ 18 * prm.a⁻¹ ^ 2)
        ≤ 256 * ((2 : ℝ) ^ 18 * (256 * X ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha2_X (by positivity)) (by norm_num)
      _ = exPairKS * X ^ 2 := by unfold exPairKS; ring
  have hN_X : (pairN prm.a : ℝ) ≤ exPairKN * X ^ 4 := by
    calc (pairN prm.a : ℝ) ≤ (2 : ℝ) ^ 55 * pairLambda * prm.a⁻¹ ^ 4 := hpb.2.2.2.2.2.1
      _ ≤ (2 : ℝ) ^ 55 * pairLambda * (65536 * X ^ 4) :=
          mul_le_mul_of_nonneg_left ha4_X (by have := pairLambda_pos; positivity)
      _ = exPairKN * X ^ 4 := by unfold exPairKN; ring
  have hVJ_X : (V_J : ℝ) ≤ exPairKV * 16 * 65536 * X ^ 5 := by
    have hV_ub : (V_J : ℝ) ≤ exPairKV * (prm.J : ℝ) * prm.a⁻¹ ^ 4 := (hpb.2.2.2.2.2.2 prm.J hJ1).2
    calc (V_J : ℝ) ≤ exPairKV * (prm.J : ℝ) * prm.a⁻¹ ^ 4 := hV_ub
      _ ≤ exPairKV * (16 * X) * (65536 * X ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hJ_le exPairKV_pos.le) ha4_X (by positivity) (by positivity)
      _ = exPairKV * 16 * 65536 * X ^ 5 := by ring
  have hT_X : (T : ℝ) ≤ 256 * X := by
    have hT_le : T ≤ 16 * prm.J := Nat.div_le_self (16 * prm.J) prm.ν
    have hT_r : (T : ℝ) ≤ 16 * (prm.J : ℝ) := by exact_mod_cast hT_le
    linarith only [hT_r, hJ_le]
  have hTν_X : (T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 32768 * X ^ 2 := by
    have hH_X : (prm.H : ℝ) ≤ 128 * X := by
      have h2d_X : 2 + (d₀ : ℝ) ≤ 2 * X := by
        have hd_M : (d₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd₀_le_M
        linarith only [hd_M, hM_X, hX4]
      have hpl_X : paperLog (2 + (d₀ : ℝ)) ≤ 2 * X := by
        unfold paperLog
        exact max_le (by linarith only [hX1]) ((Real.logb_le_logb_of_le one_lt_two (by positivity) h2d_X).trans
          (exact_logb_two_le_self (by linarith only [hX1])))
      linarith only [prm.hH_le, hpl_X]
    have hTν : ((T : ℕ) : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (prm.H : ℝ) := by
      have hH_eq : prm.H = (2 ^ prm.hExp) ^ 2 := by rw [prm.hH_eq, ← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
      have hmul : T * (2 ^ prm.hExp) ^ 3 ≤ 16 * prm.J * prm.H := by
        rw [hH_eq, show (2 ^ prm.hExp) ^ 3 = prm.ν * (2 ^ prm.hExp) ^ 2 by rw [prm.hν_eq]; ring, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self (16 * prm.J) prm.ν)
      exact_mod_cast hmul
    calc (T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (prm.H : ℝ) := hTν
      _ ≤ 16 * (16 * X) * (128 * X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hJ_le (by norm_num)) hH_X (Nat.cast_nonneg _) (by positivity)
      _ = 32768 * X ^ 2 := by ring
  have hC_loop_X : (C_loop : ℝ) ≤ exPairKC * X ^ 6 := by
    have hKC1 : (1 : ℝ) ≤ exPairKC := le_max_left 1 _
    have hprod : ((T * (18 * pairN prm.a * (2 ^ prm.hExp) ^ 3) : ℕ) : ℝ) ≤ exPairKC * X ^ 6 := by
      push_cast
      calc (T : ℝ) * (18 * (pairN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3)
          = 18 * (pairN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) := by push_cast; ring
        _ ≤ 18 * (exPairKN * X ^ 4) * (32768 * X ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hN_X (by norm_num)) hTν_X (by positivity) (by positivity)
        _ = (18 * exPairKN * 32768) * X ^ 6 := by ring
        _ ≤ exPairKC * X ^ 6 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    dsimp only [C_loop]
    rcases max_cases 1 (T * (18 * pairN prm.a * (2 ^ prm.hExp) ^ 3)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; push_cast; nlinarith only [hKC1, one_le_pow₀ (n := 6) hX1]
    · rw [hm]; exact hprod
  have hM_max_X : ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) ≤ (exPairKtmin + 1) * X ^ 5 := by
    have hceil : ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) ≤ t_min⁻¹ + 1 := by
      rcases max_cases 1 (Nat.ceil (1 / t_min)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [inv_pos.mpr ht_min_pos]
      · rw [hm]; have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / t_min)).le
        linarith only [h1, show 1 / t_min = t_min⁻¹ from one_div t_min]
    have h15 : (1 : ℝ) ≤ X ^ 5 := one_le_pow₀ hX1
    nlinarith only [hceil, htmin_inv_X, h15]
  have hvf_X : pairVerifFieldBound prm.a m_max t_min 1 ≤ exPairKvf * X ^ 8 := by
    unfold pairVerifFieldBound; rw [one_pow, mul_one, div_eq_mul_inv]
    calc 64 * (m_max : ℝ) * (pauliS prm.a : ℝ) * t_min⁻¹
        ≤ 64 * (2 * X) * (exPairKS * X ^ 2) * (exPairKtmin * X ^ 5) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hm_max_X (by norm_num)) hs_a_X
            (Nat.cast_nonneg _) (by positivity)) htmin_inv_X (inv_nonneg.mpr ht_min_pos.le) (by positivity)
      _ = exPairKvf * X ^ 8 := by unfold exPairKvf; ring
  have hcMax_X : 4 * (pauliS prm.a : ℝ) / t_min ≤ exPairKcMax * X ^ 7 := by
    rw [div_eq_mul_inv]
    calc 4 * (pauliS prm.a : ℝ) * t_min⁻¹
        ≤ 4 * (exPairKS * X ^ 2) * (exPairKtmin * X ^ 5) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs_a_X (by norm_num)) htmin_inv_X
            (inv_nonneg.mpr ht_min_pos.le) (by positivity)
      _ = exPairKcMax * X ^ 7 := by unfold exPairKcMax; ring
  have hB_coin_X : B_coin + 1 ≤ exPairKB * X ^ 8 := by
    have h1 : (pauliS prm.a : ℝ) ≤ exPairKS * X ^ 8 := hs_a_X.trans (mul_le_mul_of_nonneg_left (hX_mono (by omega)) exPairKS_pos.le)
    have h2 : (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) ≤ 2 * (exPairKtmin + 1) * X ^ 8 := by
      have hM_eq : (max 1 (Nat.ceil (1 / t_min)) : ℝ) = ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) := by push_cast; rfl
      rw [hM_eq]
      calc (m_max : ℝ) * ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ)
          ≤ (2 * X) * ((exPairKtmin + 1) * X ^ 5) := mul_le_mul hm_max_X hM_max_X (Nat.cast_nonneg _) (by positivity)
        _ = 2 * (exPairKtmin + 1) * X ^ 6 := by ring
        _ ≤ 2 * (exPairKtmin + 1) * X ^ 8 := mul_le_mul_of_nonneg_left (hX_mono (by omega)) (by positivity)
    have h3 : (m_max : ℝ) / 2 + 1 ≤ 2 * X ^ 8 := by
      have hX18 : X ≤ X ^ 8 := by simpa only [pow_one] using hX_mono (show 1 ≤ 8 by omega)
      have h18 : (1 : ℝ) ≤ X ^ 8 := one_le_pow₀ hX1
      linarith only [hm_max_X, hX18, h18]
    dsimp only [B_coin]; unfold exPairKB; linarith only [h1, h2, hvf_X, h3]
  have h8J : (8 * (prm.J : ℤ)) = ((8 * prm.J : ℕ) : ℤ) := by push_cast; rfl
  have hα_pos : 0 < α_pulse := by
    have : (0 : ℝ) < (C_loop : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
    dsimp only [α_pulse]; positivity
  have hα_eq : α_pulse⁻¹ = 2 * (C_loop : ℝ) * (2 : ℝ) ^ (8 * prm.J) := by
    dsimp only [α_pulse]; rw [h8J, div_eq_mul_inv, mul_inv, inv_inv, _root_.zpow_neg, inv_inv, zpow_natCast]; ring
  have hα_ge1 : 1 ≤ α_pulse⁻¹ := by
    have hC1 : (1 : ℝ) ≤ (C_loop : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
    have h2J1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * prm.J) := one_le_pow₀ (by norm_num)
    rw [hα_eq]; nlinarith only [hC1, h2J1]
  have hα_inv_X : α_pulse⁻¹ ≤ exPairKα * X ^ 38 := by
    rw [hα_eq]
    calc 2 * (C_loop : ℝ) * (2 : ℝ) ^ (8 * prm.J)
        ≤ 2 * (exPairKC * X ^ 6) * (4 * X) ^ 32 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hC_loop_X (by norm_num)) h2J_poly (by positivity) (by positivity)
      _ = exPairKα * X ^ 38 := by unfold exPairKα; ring
  have hp_bits_X : (p_bits : ℝ) ≤ exPairKpb * X := by
    have hB_nn : 0 ≤ B_coin := by dsimp only [B_coin, pairVerifFieldBound]; positivity
    have harg_ge1 : 1 ≤ 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J) := by
      have hC1 : (1 : ℝ) ≤ (C_loop : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
      have hB1 : (1 : ℝ) ≤ B_coin + 1 := by linarith only [hB_nn]
      have h2J1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * prm.J) := one_le_pow₀ (by norm_num)
      nlinarith only [hC1, hB1, h2J1, mul_le_mul hC1 hB1 (by norm_num) (by linarith only [hC1])]
    have hceil : (p_bits : ℝ) ≤ Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)) + 1 := by
      dsimp only [p_bits]
      have hnn := Real.logb_nonneg one_lt_two harg_ge1
      rcases max_cases 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [hnn]
      · rw [hm]; exact (Nat.ceil_lt_add_one hnn).le
    have harg_ub : 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J) ≤
        (2 * exPairKC * exPairKB * (4 : ℝ) ^ 32) * X ^ 46 := by
      calc 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)
          ≤ 2 * (exPairKC * X ^ 6) * (exPairKB * X ^ 8) * (4 * X) ^ 32 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC_loop_X (by norm_num)) hB_coin_X
              (by linarith only [hB_nn]) (by positivity)) h2J_poly (by positivity) (by positivity)
        _ = (2 * exPairKC * exPairKB * (4 : ℝ) ^ 32) * X ^ 46 := by ring
    have h2C_ge1 : (1 : ℝ) ≤ 2 * exPairKC * exPairKB * (4 : ℝ) ^ 32 := by
      have hKC1 : (1 : ℝ) ≤ exPairKC := le_max_left 1 _
      have hKB1 : (1 : ℝ) ≤ exPairKB := by unfold exPairKB; linarith [show 0 ≤ exPairKS + 2 * (exPairKtmin + 1) + exPairKvf by positivity]
      nlinarith only [hKC1, hKB1, mul_le_mul hKC1 hKB1 (by norm_num) (by linarith only [hKC1]), show (1 : ℝ) ≤ (4 : ℝ) ^ 32 by norm_num]
    have hlb := (Real.logb_le_logb_of_le one_lt_two (by positivity) harg_ub).trans
      (exact_log_poly hX1 (2 * exPairKC * exPairKB * (4 : ℝ) ^ 32) 46 h2C_ge1)
    unfold exPairKpb; push_cast at hlb; linarith only [hceil, hlb, hX1]
  have hWu_X : (W_u : ℝ) ≤ exPairKwu sk * X ^ (sk.polyDeg + 70) := by
    let cMax : ℝ := 4 * (pauliS prm.a : ℝ) / t_min
    let D_tr : ℝ := (m_max : ℝ) * (4 * (1 : ℝ) ^ 2 + 16 * (1 : ℝ) ^ 2 * cMax ^ 2 +
      16 * (1 : ℝ) ^ 2 * cMax + 1 / 2)
    let D_v : ℝ := pairVerifFieldBound prm.a m_max t_min 1 + 1 * (m_max : ℝ) / 2
    have hDtr_le : D_tr ≤ exPairKD * X ^ 15 := by
      have hc0 : 0 ≤ cMax := by dsimp only [cMax]; positivity
      have hc2 : cMax ^ 2 ≤ exPairKcMax ^ 2 * X ^ 14 := by
        calc cMax ^ 2 ≤ (exPairKcMax * X ^ 7) ^ 2 := pow_le_pow_left₀ hc0 hcMax_X 2
          _ = exPairKcMax ^ 2 * X ^ 14 := by ring
      have hc1 : cMax ≤ exPairKcMax * X ^ 14 := hcMax_X.trans (mul_le_mul_of_nonneg_left (hX_mono (by omega)) exPairKcMax_pos.le)
      have h14 : (1 : ℝ) ≤ X ^ 14 := one_le_pow₀ hX1
      have hin : 4 * (1 : ℝ) ^ 2 + 16 * (1 : ℝ) ^ 2 * cMax ^ 2 + 16 * (1 : ℝ) ^ 2 * cMax + 1 / 2 ≤
          (4 + 16 * exPairKcMax ^ 2 + 16 * exPairKcMax + 1) * X ^ 14 := by
        nlinarith only [hc2, hc1, h14]
      calc D_tr ≤ (2 * X) * ((4 + 16 * exPairKcMax ^ 2 + 16 * exPairKcMax + 1) * X ^ 14) :=
            mul_le_mul hm_max_X hin (by positivity) (by positivity)
        _ = (2 * (4 + 16 * exPairKcMax ^ 2 + 16 * exPairKcMax + 1)) * X ^ 15 := by ring
        _ ≤ exPairKD * X ^ 15 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hDv_le : D_v ≤ exPairKD * X ^ 15 := by
      have hX18 : X ≤ X ^ 8 := by simpa only [pow_one] using hX_mono (show 1 ≤ 8 by omega)
      have h8 : D_v ≤ (exPairKvf + 1) * X ^ 8 := by dsimp only [D_v]; linarith only [hvf_X, hm_max_X, hX18]
      calc D_v ≤ (exPairKvf + 1) * X ^ 8 := h8
        _ ≤ (exPairKvf + 1) * X ^ 15 := mul_le_mul_of_nonneg_left (hX_mono (by omega)) (by positivity)
        _ ≤ exPairKD * X ^ 15 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hWtr := exPauliPulseWorkBound_poly_le sk hX1
      (q := 2 * n + m_max) (by push_cast; linarith only [hn_X, hm_max_X])
      (K := 6 * m_max) (by omega) (by push_cast; linarith only [hm_max_X])
      (by dsimp only [D_tr, cMax]; positivity) hDtr_le hα_pos hα_ge1 hα_inv_X
    have hWv := exPauliPulseWorkBound_poly_le sk hX1
      (q := n + m_max) (by push_cast; linarith only [hn_X, hm_max_X])
      (K := 2 * m_max) (by omega) (by push_cast; linarith only [hm_max_X])
      (by dsimp only [D_v, pairVerifFieldBound]; positivity) hDv_le hα_pos hα_ge1 hα_inv_X
    have hWbr := exPauliPulseWorkBound_poly_le sk hX1
      (q := n) (by linarith only [hn_X, hX1])
      (K := m_max) hm_max_pos (by linarith only [hm_max_X, hX1])
      (by dsimp only [D_v, pairVerifFieldBound]; positivity) hDv_le hα_pos hα_ge1 hα_inv_X
    have hdeg : ∀ {k : ℕ}, k ≤ 7 → X ^ k ≤ X ^ (sk.polyDeg + 70) := fun hk => hX_mono (by omega)
    dsimp only [W_u, pairWorkUnit]
    push_cast
    have ht1 : (pauliS prm.a : ℝ) * (p_bits : ℝ) + (p_bits : ℝ) ≤ (exPairKS * exPairKpb + exPairKpb) * X ^ (sk.polyDeg + 70) := by
      have h1 : (pauliS prm.a : ℝ) * (p_bits : ℝ) ≤ (exPairKS * exPairKpb) * X ^ (sk.polyDeg + 70) := by
        calc (pauliS prm.a : ℝ) * (p_bits : ℝ) ≤ (exPairKS * X ^ 2) * (exPairKpb * X) :=
              mul_le_mul hs_a_X hp_bits_X (Nat.cast_nonneg _) (by positivity)
          _ = (exPairKS * exPairKpb) * X ^ 3 := by ring
          _ ≤ (exPairKS * exPairKpb) * X ^ (sk.polyDeg + 70) := mul_le_mul_of_nonneg_left (hdeg (by omega)) (by positivity)
      have h2 : (p_bits : ℝ) ≤ exPairKpb * X ^ (sk.polyDeg + 70) := by
        have hX1p : X ≤ X ^ (sk.polyDeg + 70) := by simpa only [pow_one] using hdeg (k := 1) (by omega)
        exact hp_bits_X.trans (mul_le_mul_of_nonneg_left hX1p exPairKpb_pos.le)
      linarith only [h1, h2]
    have ht2 : (m_max : ℝ) * (((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) * (p_bits : ℝ) + (p_bits : ℝ)) + (m_max : ℝ) ≤
        (2 * ((exPairKtmin + 1) * exPairKpb + exPairKpb) + 2) * X ^ (sk.polyDeg + 70) := by
      have hMp : ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) * (p_bits : ℝ) ≤ ((exPairKtmin + 1) * exPairKpb) * X ^ 6 := by
        calc _ ≤ ((exPairKtmin + 1) * X ^ 5) * (exPairKpb * X) := mul_le_mul hM_max_X hp_bits_X (Nat.cast_nonneg _) (by positivity)
          _ = ((exPairKtmin + 1) * exPairKpb) * X ^ 6 := by ring
      have hp6 : (p_bits : ℝ) ≤ exPairKpb * X ^ 6 := by
        have hX16 : X ≤ X ^ 6 := by simpa only [pow_one] using hX_mono (show 1 ≤ 6 by omega)
        exact hp_bits_X.trans (mul_le_mul_of_nonneg_left hX16 exPairKpb_pos.le)
      have hin : ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) * (p_bits : ℝ) + (p_bits : ℝ) ≤
          ((exPairKtmin + 1) * exPairKpb + exPairKpb) * X ^ 6 := by linarith only [hMp, hp6]
      have hmul : (m_max : ℝ) * (((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) * (p_bits : ℝ) + (p_bits : ℝ)) ≤
          (2 * ((exPairKtmin + 1) * exPairKpb + exPairKpb)) * X ^ (sk.polyDeg + 70) := by
        calc _ ≤ (2 * X) * (((exPairKtmin + 1) * exPairKpb + exPairKpb) * X ^ 6) := mul_le_mul hm_max_X hin (by positivity) (by positivity)
          _ = (2 * ((exPairKtmin + 1) * exPairKpb + exPairKpb)) * X ^ 7 := by ring
          _ ≤ (2 * ((exPairKtmin + 1) * exPairKpb + exPairKpb)) * X ^ (sk.polyDeg + 70) :=
              mul_le_mul_of_nonneg_left (hdeg (by omega)) (by positivity)
      have hm_p : (m_max : ℝ) ≤ 2 * X ^ (sk.polyDeg + 70) := by
        have hX1p : X ≤ X ^ (sk.polyDeg + 70) := by simpa only [pow_one] using hdeg (k := 1) (by omega)
        linarith only [hm_max_X, hX1p]
      linarith only [hmul, hm_p]
    have ht3 : (2 * (pauliS prm.a : ℝ) + 1) * (m_max : ℝ) * (p_bits : ℝ) ≤
        ((2 * exPairKS + 1) * 2 * exPairKpb) * X ^ (sk.polyDeg + 70) := by
      have h2s : 2 * (pauliS prm.a : ℝ) + 1 ≤ (2 * exPairKS + 1) * X ^ 2 := by
        nlinarith only [hs_a_X, one_le_pow₀ (n := 2) hX1]
      calc (2 * (pauliS prm.a : ℝ) + 1) * (m_max : ℝ) * (p_bits : ℝ)
          ≤ ((2 * exPairKS + 1) * X ^ 2) * (2 * X) * (exPairKpb * X) :=
            mul_le_mul (mul_le_mul h2s hm_max_X (Nat.cast_nonneg _) (by positivity)) hp_bits_X (Nat.cast_nonneg _) (by positivity)
        _ = ((2 * exPairKS + 1) * 2 * exPairKpb) * X ^ 4 := by ring
        _ ≤ ((2 * exPairKS + 1) * 2 * exPairKpb) * X ^ (sk.polyDeg + 70) :=
            mul_le_mul_of_nonneg_left (hdeg (by omega)) (by positivity)
    have ht4 : (m_max : ℝ) * (n : ℝ) + 3 * (m_max : ℝ) * (p_bits : ℝ) + 4 * (n : ℝ) + 4 * (m_max : ℝ) + (p_bits : ℝ) ≤
        (2 + 6 * exPairKpb + 12 + exPairKpb) * X ^ (sk.polyDeg + 70) := by
      have hmn : (m_max : ℝ) * (n : ℝ) ≤ 2 * X ^ (sk.polyDeg + 70) := by
        calc _ ≤ (2 * X) * X := mul_le_mul hm_max_X hn_X (Nat.cast_nonneg _) (by positivity)
          _ = 2 * X ^ 2 := by ring
          _ ≤ 2 * X ^ (sk.polyDeg + 70) := mul_le_mul_of_nonneg_left (hdeg (by omega)) (by norm_num)
      have hmp : 3 * (m_max : ℝ) * (p_bits : ℝ) ≤ (6 * exPairKpb) * X ^ (sk.polyDeg + 70) := by
        calc _ ≤ 3 * (2 * X) * (exPairKpb * X) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hm_max_X (by norm_num)) hp_bits_X (Nat.cast_nonneg _) (by positivity)
          _ = (6 * exPairKpb) * X ^ 2 := by ring
          _ ≤ (6 * exPairKpb) * X ^ (sk.polyDeg + 70) := mul_le_mul_of_nonneg_left (hdeg (by omega)) (by positivity)
      have hX1p : X ≤ X ^ (sk.polyDeg + 70) := by simpa only [pow_one] using hdeg (k := 1) (by omega)
      have hp1 : (p_bits : ℝ) ≤ exPairKpb * X ^ (sk.polyDeg + 70) :=
        hp_bits_X.trans (mul_le_mul_of_nonneg_left hX1p exPairKpb_pos.le)
      linarith only [hmn, hmp, hn_X, hm_max_X, hp1, hX1p]
    have hMmax_eq : (max (1 : ℝ) (Nat.ceil (1 / t_min) : ℝ)) = ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hMmax_eq]
    change (pauliS prm.a : ℝ) * (p_bits : ℝ) + (p_bits : ℝ) +
      ((m_max : ℝ) * (((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) * (p_bits : ℝ) + (p_bits : ℝ)) + (m_max : ℝ)) +
      (2 * (pauliS prm.a : ℝ) + 1) * (m_max : ℝ) * (p_bits : ℝ) +
      ((m_max : ℝ) * (n : ℝ) + 3 * (m_max : ℝ) * (p_bits : ℝ) + 4 * (n : ℝ) + 4 * (m_max : ℝ) + (p_bits : ℝ)) +
      (pauliPulseWorkBound sk (2 * n + m_max) (6 * m_max) D_tr α_pulse : ℝ) +
      (pauliPulseWorkBound sk (n + m_max) (2 * m_max) D_v α_pulse : ℝ) +
      (pauliPulseWorkBound sk n m_max D_v α_pulse : ℝ) ≤ exPairKwu sk * X ^ (sk.polyDeg + 70)
    unfold exPairKwu; linarith only [ht1, ht2, ht3, ht4, hWtr, hWv, hWbr]
  have hsingle_X : ((V_J * (4 * n) +
        (T * ((9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) * (W_u + m_max) + 4 * M₀ * p_bits + M₀) +
          (L * V_J + M * T + M)) : ℕ) : ℝ) ≤ exPairKrun sk * X ^ (sk.polyDeg + 76) := by
    push_cast
    have h1 : (V_J : ℝ) * (4 * (n : ℝ)) ≤ (4 * exPairKV * 16 * 65536) * X ^ (sk.polyDeg + 76) := by
      have hm : (V_J : ℝ) * (4 * (n : ℝ)) ≤ (exPairKV * 16 * 65536 * X ^ 5) * (4 * X) :=
        mul_le_mul hVJ_X (by linarith only [hn_X]) (by positivity) (by positivity)
      have heq : (exPairKV * 16 * 65536 * X ^ 5) * (4 * X) = (4 * exPairKV * 16 * 65536) * X ^ 6 := by ring
      exact hm.trans (heq.le.trans (mul_le_mul_of_nonneg_left (hX_mono (by omega)) (by positivity)))
    have h2 : (T : ℝ) * ((9 * (pairN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3) * ((W_u : ℝ) + (m_max : ℝ))) ≤
        exPairKC * (exPairKwu sk + 2) * X ^ (sk.polyDeg + 76) := by
      have hT9 : (T : ℝ) * (9 * (pairN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3) ≤ (C_loop : ℝ) := by
        have hnat : T * (9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) ≤ C_loop := by
          dsimp only [C_loop]
          refine le_trans ?_ (le_max_right 1 _)
          exact Nat.mul_le_mul_left T (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
        exact_mod_cast hnat
      have hWm : (W_u : ℝ) + (m_max : ℝ) ≤ (exPairKwu sk + 2) * X ^ (sk.polyDeg + 70) := by
        have hX1p : X ≤ X ^ (sk.polyDeg + 70) := by simpa only [pow_one] using hX_mono (show 1 ≤ sk.polyDeg + 70 by omega)
        linarith only [hWu_X, hm_max_X, hX1p]
      calc (T : ℝ) * ((9 * (pairN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3) * ((W_u : ℝ) + (m_max : ℝ)))
          = ((T : ℝ) * (9 * (pairN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3)) * ((W_u : ℝ) + (m_max : ℝ)) := by ring
        _ ≤ (exPairKC * X ^ 6) * ((exPairKwu sk + 2) * X ^ (sk.polyDeg + 70)) :=
            mul_le_mul (hT9.trans hC_loop_X) hWm (by positivity) (by positivity)
        _ = exPairKC * (exPairKwu sk + 2) * X ^ (sk.polyDeg + 76) := by
            rw [show sk.polyDeg + 76 = 6 + (sk.polyDeg + 70) by omega, pow_add]; ring
    have h3 : (T : ℝ) * (4 * (M₀ : ℝ) * (p_bits : ℝ) + (M₀ : ℝ)) ≤
        (256 * (4 * exPairKpb + 1)) * X ^ (sk.polyDeg + 76) := by
      have hin : 4 * (M₀ : ℝ) * (p_bits : ℝ) + (M₀ : ℝ) ≤ (4 * exPairKpb + 1) * X ^ 2 := by
        have hmp : 4 * (M₀ : ℝ) * (p_bits : ℝ) ≤ 4 * X * (exPairKpb * X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM0_X (by norm_num)) hp_bits_X (Nat.cast_nonneg _) (by positivity)
        have hX12 : X ≤ X ^ 2 := by simpa only [pow_one] using hX_mono (show 1 ≤ 2 by omega)
        have h4eq : 4 * X * (exPairKpb * X) = 4 * exPairKpb * X ^ 2 := by ring
        linarith only [hmp, h4eq, hM0_X, hX12]
      calc (T : ℝ) * (4 * (M₀ : ℝ) * (p_bits : ℝ) + (M₀ : ℝ))
          ≤ (256 * X) * ((4 * exPairKpb + 1) * X ^ 2) := mul_le_mul hT_X hin (by positivity) (by positivity)
        _ = (256 * (4 * exPairKpb + 1)) * X ^ 3 := by ring
        _ ≤ (256 * (4 * exPairKpb + 1)) * X ^ (sk.polyDeg + 76) :=
            mul_le_mul_of_nonneg_left (hX_mono (by omega)) (by positivity)
    have h4 : (L : ℝ) * (V_J : ℝ) + (M : ℝ) * (T : ℝ) + (M : ℝ) ≤
        (exPairKV * 16 * 65536 + 257) * X ^ (sk.polyDeg + 76) := by
      have hLV : (L : ℝ) * (V_J : ℝ) ≤ X * (exPairKV * 16 * 65536 * X ^ 5) :=
        mul_le_mul hL_X hVJ_X (Nat.cast_nonneg _) (by positivity)
      have hMT : (M : ℝ) * (T : ℝ) ≤ X * (256 * X) := mul_le_mul hM_X hT_X (Nat.cast_nonneg _) (by positivity)
      have hX6 := hX_mono (show 6 ≤ sk.polyDeg + 76 by omega)
      have hX2 := hX_mono (show 2 ≤ sk.polyDeg + 76 by omega)
      have hX1p : X ≤ X ^ (sk.polyDeg + 76) := by simpa only [pow_one] using hX_mono (show 1 ≤ sk.polyDeg + 76 by omega)
      have hLV' : X * (exPairKV * 16 * 65536 * X ^ 5) = (exPairKV * 16 * 65536) * X ^ 6 := by ring
      have hMT' : X * (256 * X) = 256 * X ^ 2 := by ring
      nlinarith only [hLV, hLV', hMT, hMT', hM_X, hX6, hX2, hX1p, exPairKV_pos]
    have hsplit : (T : ℝ) * ((9 * (pairN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3) * ((W_u : ℝ) + (m_max : ℝ)) +
          4 * (M₀ : ℝ) * (p_bits : ℝ) + (M₀ : ℝ)) =
        (T : ℝ) * ((9 * (pairN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3) * ((W_u : ℝ) + (m_max : ℝ))) +
        (T : ℝ) * (4 * (M₀ : ℝ) * (p_bits : ℝ) + (M₀ : ℝ)) := by ring
    rw [hsplit]; unfold exPairKrun; linarith only [h1, h2, h3, h4]
  have htot : ((b * (V_J * (4 * n) +
        (T * ((9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) * (W_u + m_max) + 4 * M₀ * p_bits + M₀) +
          (L * V_J + M * T + M))) + M * b * b : ℕ) : ℝ) ≤
      (6 * exPairKrun sk + 36) * X ^ (sk.polyDeg + 77) := by
    have hcast : ((b * (V_J * (4 * n) +
          (T * ((9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) * (W_u + m_max) + 4 * M₀ * p_bits + M₀) +
            (L * V_J + M * T + M))) + M * b * b : ℕ) : ℝ) =
        (b : ℝ) * ((V_J * (4 * n) +
          (T * ((9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) * (W_u + m_max) + 4 * M₀ * p_bits + M₀) +
            (L * V_J + M * T + M)) : ℕ) : ℝ) + (M : ℝ) * (b : ℝ) * (b : ℝ) := by push_cast; ring
    rw [hcast]
    have hb1 : (b : ℝ) * ((V_J * (4 * n) +
          (T * ((9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) * (W_u + m_max) + 4 * M₀ * p_bits + M₀) +
            (L * V_J + M * T + M)) : ℕ) : ℝ) ≤ (6 * exPairKrun sk) * X ^ (sk.polyDeg + 77) := by
      calc _ ≤ (6 * X) * (exPairKrun sk * X ^ (sk.polyDeg + 76)) :=
            mul_le_mul hb_le hsingle_X (Nat.cast_nonneg _) (by positivity)
        _ = (6 * exPairKrun sk) * X ^ (sk.polyDeg + 77) := by
            rw [show sk.polyDeg + 77 = (sk.polyDeg + 76) + 1 by omega, pow_succ]; ring
    have hb2 : (M : ℝ) * (b : ℝ) * (b : ℝ) ≤ 36 * X ^ (sk.polyDeg + 77) := by
      calc (M : ℝ) * (b : ℝ) * (b : ℝ) ≤ X * (6 * X) * (6 * X) :=
            mul_le_mul (mul_le_mul hM_X hb_le (Nat.cast_nonneg _) (by positivity)) hb_le (Nat.cast_nonneg _) (by positivity)
        _ = 36 * X ^ 3 := by ring
        _ ≤ 36 * X ^ (sk.polyDeg + 77) := mul_le_mul_of_nonneg_left (hX_mono (by omega)) (by norm_num)
    linarith only [hb1, hb2]
  exact htot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma exPair_branch2_combine_spec {n M L V_J T : ℕ}
    {P_pil : CostedBatchProtocol (QubitVec n) (Fin V_J → Fin n → Qubit × Qubit) 2}
    {P_pil_id : AdaptiveBatchProtocol (QubitVec n) (Fin V_J → Fin n → Qubit × Qubit) 2}
    (hpil_eq : P_pil.toProtocol = P_pil_id)
    (K_lp : (Fin V_J → Fin n → Qubit × Qubit) → CostedBatchProtocol (QubitVec n) (Fin T → Fin L → Option Bool) 2)
    (K_lp_id : (Fin V_J → Fin n → Qubit × Qubit) → AdaptiveBatchProtocol (QubitVec n) (Fin T → Fin L → Option Bool) 2)
    (post : (Fin V_J → Fin n → Qubit × Qubit) → (Fin T → Fin L → Option Bool) → (Fin M → ℝ))
    (postBitOps C_pil C_lp Q_pk W_pil W_lp : ℕ) (ε_tv : ℝ)
    (hC_pil : ∀ τ : P_pil.Transcript, P_pil.transcriptCopies τ ≤ C_pil)
    (hC_lp : ∀ po (τ : (K_lp po).Transcript), (K_lp po).transcriptCopies τ ≤ C_lp)
    (hQ_pil : ∀ τ : P_pil.Transcript, P_pil.transcriptPeakQubits τ ≤ Q_pk)
    (hQ_lp : ∀ po (τ : (K_lp po).Transcript), (K_lp po).transcriptPeakQubits τ ≤ Q_pk)
    (hW_pil : ∀ τ : P_pil.Transcript, P_pil.transcriptWork τ ≤ W_pil)
    (hW_lp : ∀ po (τ : (K_lp po).Transcript), (K_lp po).transcriptWork τ ≤ W_lp)
    (hTV_lp : ∀ ρ po, ProtoOutTVLe id (K_lp po).toProtocol (K_lp_id po) (AdaptiveBatchProtocol.iidSupply ρ) ε_tv) :
    let P_all := CostedBatchProtocol.costedBind P_pil fun po =>
      CostedBatchProtocol.costedMap (post po) postBitOps 0 (K_lp po)
    (∀ τ : P_all.Transcript, P_all.transcriptCopies τ ≤ C_pil + C_lp) ∧
    (∀ τ : P_all.Transcript, P_all.transcriptPeakQubits τ ≤ Q_pk) ∧
    (∀ τ : P_all.Transcript, P_all.transcriptWork τ ≤ W_pil + (W_lp + postBitOps)) ∧
    (∀ ρ : MState (QubitVec n),
      ProtoOutTVLe id P_all.toProtocol
        (protoBind P_pil_id fun po => protoMap (post po) (K_lp_id po))
        (AdaptiveBatchProtocol.iidSupply ρ) ε_tv) := by
  intro P_all
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ
    exact CostedBatchProtocol.costedBind_transcriptCopies_le P_pil _ hC_pil
      (fun po τl => CostedBatchProtocol.costedMap_transcriptCopies_le (post po) postBitOps 0 (K_lp po) (hC_lp po) τl) τ
  · intro τ
    exact (CostedBatchProtocol.costedBind_transcriptPeakQubits_le P_pil _ hQ_pil
      (fun po τl => (CostedBatchProtocol.costedMap_transcriptPeakQubits_le (post po) postBitOps 0 (K_lp po) (hQ_lp po) τl).trans
        (max_le le_rfl (Nat.zero_le _))) τ).trans (max_le le_rfl le_rfl)
  · intro τ
    exact CostedBatchProtocol.costedBind_transcriptWork_le P_pil _ hW_pil
      (fun po τl => CostedBatchProtocol.costedMap_transcriptWork_le (post po) postBitOps 0 (K_lp po) (hW_lp po) τl) τ
  · intro ρ
    dsimp only [P_all]
    rw [toProtocol_costedBind_eq', hpil_eq]
    refine (ProtoOutTVLe.protoBindVal (ProtoOutTVLe.refl P_pil_id (AdaptiveBatchProtocol.iidSupply ρ)) fun po => ?_).mono (by rw [zero_add])
    dsimp only [id_eq]
    rw [toProtocol_costedMap_eq']
    exact ProtoOutTVLe.protoMap (π' := id) (hTV_lp ρ po) (fun _ => rfl)

private lemma exCompiledPairRunCosted_branch2_spec (sk : SolovayKitaevSpec)
    {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
    let L := labelSet.card
    let M₀ := max 2 L
    let d₀ := (pauliCommMatrix P).rank / 2
    let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
      (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    let m_max := 2 * M₀
    let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
    let T := 16 * prm.J / prm.ν
    let C_loop : ℕ := max 1 (T * (18 * pairN prm.a * (2 ^ prm.hExp) ^ 3))
    let B_coin : ℝ := (pauliS prm.a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
      pairVerifFieldBound prm.a m_max t_min 1 + (m_max : ℝ) / 2
    let α_pulse : ℝ := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ))
    let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
    let W_u := pairWorkUnit sk n m_max prm.a t_min 1 α_pulse p_bits
    let V_J := pauliV prm.a prm.J
    ¬ ((M₀ : ℝ) ≤ prm.a⁻¹ ^ 2) →
    let P_run := compiledPairRunCosted sk hM P ε hε0 hε1
    (∀ τ : P_run.Transcript,
      (P_run.transcriptCopies τ : ℝ) ≤
        ((2 : ℝ) ^ 90 * pairLambda) * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) ∧
    (∀ τ : P_run.Transcript, P_run.transcriptPeakQubits τ ≤ 2 * n + 2 * M) ∧
    (∀ τ : P_run.Transcript, P_run.transcriptWork τ ≤
      V_J * (4 * n) +
        (T * ((9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) * (W_u + m_max) + 4 * M₀ * p_bits + M₀) +
          (L * V_J + M * T + M))) ∧
    (∀ ρ : MState (QubitVec n),
      ProtoOutTVLe id P_run.toProtocol (pairRunProto hM P ε hε0 hε1)
        (AdaptiveBatchProtocol.iidSupply ρ) ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))))) := by
  intro labelSet L M₀ d₀ prm m_max t_min T C_loop B_coin α_pulse p_bits W_u V_J hsmall P_run
  let eL := labelSet.pauliLabelOrder
  let labels : Fin L → PauliString n := fun l => (eL.symm l).1
  have hL_le_M : L ≤ M := (Finset.card_le_card (Finset.erase_subset _ _)).trans
    (by simpa using Finset.card_image_le (f := P) (s := Finset.univ))
  have hM₀_le_M : M₀ ≤ M := max_le hM hL_le_M
  have hJ1 : 1 ≤ prm.J := by rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have hR2 : 2 ≤ prm.hExp := prm.hhExp_ge2
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_le8 : prm.a ≤ 1 / 8 := le_trans prm.ha_le (by linarith only [min_le_right ε (1 / 2 : ℝ)])
  have ha_pow : ∃ e : ℕ, prm.a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
  have hH1 : 1 ≤ (2 ^ prm.hExp) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow prm.hExp 2 (by norm_num))
  have hm_max_pos : 1 ≤ m_max := by dsimp only [m_max, M₀]; omega
  have ht_min_pos : 0 < t_min := (pauliStartStrength_spec hH1 hm_max_pos ha_pos).1
  have hα_pos : 0 < α_pulse := by
    have : (0 : ℝ) < (C_loop : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
    dsimp only [α_pulse]; positivity
  have hpb := pairParams_bounds ha_pos ha_le8 ha_pow
  have ha_inv_le : prm.a⁻¹ ≤ 16 * ε⁻¹ := by
    have h1 : min ε (1 / 2) / 8 < prm.a := prm.ha_ge
    have hmin : ε / 2 ≤ min ε (1 / 2) := le_min (by linarith only [hε0]) (by linarith only [hε1])
    have h := inv_anti₀ (by positivity) (show ε / 16 ≤ prm.a by linarith only [h1, hmin])
    rw [inv_div] at h; linarith only [h, show (16 : ℝ) / ε = 16 * ε⁻¹ from div_eq_mul_inv 16 ε]
  have ha4 : prm.a⁻¹ ^ 4 ≤ (16 : ℝ) ^ 4 * ε⁻¹ ^ 4 := by
    calc prm.a⁻¹ ^ 4 ≤ (16 * ε⁻¹) ^ 4 := pow_le_pow_left₀ (by positivity) ha_inv_le 4
      _ = 16 ^ 4 * ε⁻¹ ^ 4 := by ring
  let P_pil := CostedBatchProtocol.costedRepeat V_J (bellPilotCosted n)
  let K_lp : (Fin V_J → Fin n → Qubit × Qubit) →
      CostedBatchProtocol (QubitVec n) (Fin T → Fin L → Option Bool) 2 :=
    fun pilotOuts => compiledPairVotingLoopCosted sk labels prm.hExp prm.a ha_pos ha_le8 ha_pow
      (exactPairPilotProb labels V_J pilotOuts) (exactPairActiveMask labels prm.a V_J pilotOuts)
      hα_pos p_bits T (fun _ : Fin M₀ => 0)
  let P_pil_id := protoRepeat V_J (bellPilotStep n)
  let K_lp_id : (Fin V_J → Fin n → Qubit × Qubit) →
      AdaptiveBatchProtocol (QubitVec n) (Fin T → Fin L → Option Bool) 2 :=
    fun pilotOuts => pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow
      (exactPairPilotProb labels V_J pilotOuts) (exactPairActiveMask labels prm.a V_J pilotOuts)
      T (fun _ : Fin M₀ => 0)
  let post := exactPairPost P prm.a V_J T
  have hc_eq : P_run =
      CostedBatchProtocol.costedBind P_pil fun po =>
        CostedBatchProtocol.costedMap (post po) (L * V_J + M * T + M) 0 (K_lp po) := by
    dsimp only [P_run, compiledPairRunCosted]
    rw [dite_eq_right hsmall]
    rfl
  have hi_eq : pairRunProto hM P ε hε0 hε1 =
      protoBind P_pil_id fun po => protoMap (post po) (K_lp_id po) := by
    dsimp only [pairRunProto]
    rw [dite_eq_right hsmall]
    refine congrArg (protoBind P_pil_id) ?_
    funext po
    refine congr (congrArg protoMap ?_) ?_
    · funext roundVotes i; rfl
    · exact congrArg₂
        (fun p m => pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow p m T (fun _ : Fin M₀ => 0))
        rfl rfl
  have hact_pos : ∀ (pilotOuts : Fin V_J → Fin n → Qubit × Qubit) (l : Fin L),
      exactPairActiveMask labels prm.a V_J pilotOuts l = true →
      0 < exactPairPilotProb labels V_J pilotOuts l :=
    fun _ _ hl => lt_of_lt_of_le (by positivity) (of_decide_eq_true hl)
  have hloop_spec := fun pilotOuts =>
    compiledPairVotingLoopCosted_spec sk labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow
      (exactPairPilotProb labels V_J pilotOuts)
      (exactPairActiveMask labels prm.a V_J pilotOuts)
      (hact_pos pilotOuts) hα_pos p_bits T (fun _ : Fin M₀ => 0)
  have htv_budget : (T : ℝ) * (((18 * pairN prm.a * (2 ^ prm.hExp) ^ 3 : ℕ) : ℝ) *
      pairCopyTVErr prm.a m_max t_min 1 α_pulse p_bits) ≤ (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) := by
    have hC_ge : (T : ℝ) * ((18 * pairN prm.a * (2 ^ prm.hExp) ^ 3 : ℕ) : ℝ) ≤ (C_loop : ℝ) := by
      have : T * (18 * pairN prm.a * (2 ^ prm.hExp) ^ 3) ≤ C_loop := le_max_right 1 _
      exact_mod_cast this
    have hC_pos : (0 : ℝ) < (C_loop : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
    have hB_nn : 0 ≤ B_coin := by dsimp only [B_coin, pairVerifFieldBound]; positivity
    have hB1_ne : B_coin + 1 ≠ 0 := by linarith only [hB_nn]
    have h8J : (8 * (prm.J : ℤ)) = ((8 * prm.J : ℕ) : ℤ) := by push_cast; rfl
    have h2p_le : (2 : ℝ) ^ (-(p_bits : ℝ)) ≤ (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ) * (B_coin + 1)) := by
      have hp_ge : Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)) ≤ (p_bits : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
      have hpow : 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J) ≤ (2 : ℝ) ^ (p_bits : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le one_le_two hp_ge
        rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at this
      rw [h8J, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← one_div, _root_.zpow_neg, zpow_natCast,
        div_eq_mul_inv ((2 : ℝ) ^ (8 * prm.J))⁻¹, ← mul_inv, ← one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
      linarith only [hpow]
    have hpart1 : (C_loop : ℝ) * (B_coin * (2 : ℝ) ^ (-(p_bits : ℝ))) ≤ (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 := by
      have h2 : (2 : ℝ) * (C_loop : ℝ) * (B_coin + 1) = 2 * ((C_loop : ℝ) * (B_coin + 1)) := by ring
      calc (C_loop : ℝ) * (B_coin * (2 : ℝ) ^ (-(p_bits : ℝ)))
          ≤ (C_loop : ℝ) * ((B_coin + 1) * ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ) * (B_coin + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only [hB_nn]) h2p_le (by positivity) (by linarith only [hB_nn])) hC_pos.le
        _ = ((C_loop : ℝ) * (B_coin + 1)) * ((C_loop : ℝ) * (B_coin + 1))⁻¹ * ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2) := by
            rw [h2, ← div_div, div_eq_mul_inv]; ring
        _ = (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 := by rw [mul_inv_cancel₀ (mul_ne_zero hC_pos.ne' hB1_ne), one_mul]
    have hpart2 : (C_loop : ℝ) * α_pulse = (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 := by
      dsimp only [α_pulse]
      calc (C_loop : ℝ) * ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ)))
          = ((C_loop : ℝ) * (C_loop : ℝ)⁻¹) * ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2) := by rw [div_eq_mul_inv, mul_inv]; ring
        _ = (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 := by rw [mul_inv_cancel₀ hC_pos.ne', one_mul]
    have herr_nn : 0 ≤ pairCopyTVErr prm.a m_max t_min 1 α_pulse p_bits := by
      unfold pairCopyTVErr pairVerifFieldBound; positivity
    calc (T : ℝ) * (((18 * pairN prm.a * (2 ^ prm.hExp) ^ 3 : ℕ) : ℝ) *
          pairCopyTVErr prm.a m_max t_min 1 α_pulse p_bits)
        = ((T : ℝ) * ((18 * pairN prm.a * (2 ^ prm.hExp) ^ 3 : ℕ) : ℝ)) *
          pairCopyTVErr prm.a m_max t_min 1 α_pulse p_bits := by ring
      _ ≤ (C_loop : ℝ) * pairCopyTVErr prm.a m_max t_min 1 α_pulse p_bits := mul_le_mul_of_nonneg_right hC_ge herr_nn
      _ = (C_loop : ℝ) * (B_coin * (2 : ℝ) ^ (-(p_bits : ℝ))) + (C_loop : ℝ) * α_pulse := by
          unfold pairCopyTVErr; dsimp only [B_coin]; ring
      _ ≤ (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 + (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 := by linarith only [hpart1, hpart2]
      _ = (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) := by ring
  have hcomb := exPair_branch2_combine_spec
    (P_pil := P_pil)
    (P_pil_id := P_pil_id)
    (by rw [toProtocol_costedRepeat_eq', bellPilotCosted_toProtocol])
    K_lp K_lp_id post
    (L * V_J + M * T + M) (2 * V_J) (T * (9 * pairN prm.a * (2 ^ prm.hExp) ^ 3)) (2 * n + 2 * M)
    (V_J * (4 * n)) (T * ((9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) * (W_u + m_max) + 4 * M₀ * p_bits + M₀))
    ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))))
    (fun τp => (CostedBatchProtocol.costedRepeat_transcriptCopies_le V_J _
      (fun τb => (bellPilotCosted_copies n τb).le) τp).trans_eq (by ring))
    (fun pilotOuts => (hloop_spec pilotOuts).1)
    (fun τp => CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le V_J _
      (fun τb => (bellPilotCosted_peakQubits n τb).le.trans (by omega)) τp)
    (fun pilotOuts τv => ((hloop_spec pilotOuts).2.1 τv).trans (by omega))
    (fun τp => CostedBatchProtocol.costedRepeat_transcriptWork_le V_J _
      (fun τb => (bellPilotCosted_work n τb).le) τp)
    (fun pilotOuts => (hloop_spec pilotOuts).2.2.1)
    (fun ρ pilotOuts => ((hloop_spec pilotOuts).2.2.2 ρ).mono htv_budget)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ
    have hnat : P_run.transcriptCopies τ ≤ 2 * V_J + T * (9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) :=
      costedTranscriptCopies_le_of_eq' hc_eq _ hcomb.1 τ
    have hpl_ge1 : 1 ≤ paperLog (2 + (d₀ : ℝ)) := paperLog_ge_one _
    have hTν3 : (T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (prm.H : ℝ) := by
      have hH_eq : prm.H = (2 ^ prm.hExp) ^ 2 := by rw [prm.hH_eq, ← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
      have hmul : T * (2 ^ prm.hExp) ^ 3 ≤ 16 * prm.J * prm.H := by
        rw [hH_eq, show (2 ^ prm.hExp) ^ 3 = prm.ν * (2 ^ prm.hExp) ^ 2 by rw [prm.hν_eq]; ring, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self (16 * prm.J) prm.ν)
      exact_mod_cast hmul
    have htot_r : (P_run.transcriptCopies τ : ℝ) ≤
        2 * (V_J : ℝ) + 9 * (pairN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) := by
      have h1 : (P_run.transcriptCopies τ : ℝ) ≤
          2 * (V_J : ℝ) + (T : ℝ) * (9 * (pairN prm.a : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) := by
        exact_mod_cast hnat
      linarith only [h1]
    have hVJ_fac : 2 * (V_J : ℝ) ≤ (16384 / pauliC1 ^ 2) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
      have h1 := (hpb.2.2.2.2.2.2 prm.J hJ1).2
      have hnn : 0 ≤ (16384 / pauliC1 ^ 2) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) := by have := pauliC1_pos; positivity
      have h2 : 2 * (V_J : ℝ) ≤ (16384 / pauliC1 ^ 2) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) := by
        have hrew : 2 * (8192 / pauliC1 ^ 2 * (prm.J : ℝ) * prm.a⁻¹ ^ 4) =
            (16384 / pauliC1 ^ 2) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) := by ring
        linarith only [h1, hrew]
      nlinarith only [h2, hnn, hpl_ge1]
    have hloop_r : 9 * (pairN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) ≤
        (144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
      calc 9 * (pairN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3)
          ≤ 9 * ((2 : ℝ) ^ 55 * pairLambda * prm.a⁻¹ ^ 4) * (16 * (prm.J : ℝ) * (64 * paperLog (2 + (d₀ : ℝ)))) := by
            have hT2 : (T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (64 * paperLog (2 + (d₀ : ℝ))) :=
              hTν3.trans (mul_le_mul_of_nonneg_left prm.hH_le (by positivity))
            exact mul_le_mul (mul_le_mul_of_nonneg_left hpb.2.2.2.2.2.1 (by norm_num)) hT2
              (by positivity) (by have := pairLambda_pos; positivity)
        _ = (144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by ring
    have hconst_sum : (16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * (16 : ℝ) ^ 4 ≤
        (2 : ℝ) ^ 90 * pairLambda := by
      have h1 : 16384 / pauliC1 ^ 2 = (2 : ℝ) ^ 46 := by unfold pauliC1; norm_num
      rw [h1]; nlinarith [pairLambda_ge_2_36]
    calc (P_run.transcriptCopies τ : ℝ)
        ≤ (16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
          linarith only [htot_r, hVJ_fac, hloop_r]
      _ ≤ (16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * ((16 : ℝ) ^ 4 * ε⁻¹ ^ 4) * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha4
            (by have := pauliC1_pos; have := pairLambda_pos; positivity)) (Nat.cast_nonneg _)) (by linarith only [hpl_ge1])
      _ = ((16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * (16 : ℝ) ^ 4) * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by ring
      _ ≤ ((2 : ℝ) ^ 90 * pairLambda) * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_sum (by positivity))
            (Nat.cast_nonneg _)) (by linarith only [hpl_ge1])
  · intro τ
    exact costedTranscriptPeakQubits_le_of_eq' hc_eq (2 * n + 2 * M) hcomb.2.1 τ
  · intro τ
    exact costedTranscriptWork_le_of_eq' hc_eq _ hcomb.2.2.1 τ
  · intro ρ
    exact ProtoOutTVLe.of_proto_eq (congrArg CostedBatchProtocol.toProtocol hc_eq) hi_eq (hcomb.2.2.2 ρ)

/-- **Direct Single-Protocol Specification for `compiledPairMainCosted` (`compiledPairMainCosted_full_spec`):**
    Proves ALL FIVE headline bounds (copies, peak live qubits `≤ 2 * n + 2 * M`, ZERO oracle calls,
    polynomial executed work, and uniform Born-rule simultaneous accuracy `≥ 1 - δ` for every `ρ`)
    directly on the SINGLE CONCRETE PROTOCOL `compiledPairMainCosted sk hM P ε δ hε0 hε1 hδ0 hδ1`! -/
theorem compiledPairMainCosted_full_spec (sk : SolovayKitaevSpec) :
    ∃ (constC : ℝ) (polyDeg : ℕ) (timeConst : ℝ),
      0 < constC ∧ 0 < timeConst ∧
      ∀ (n M : ℕ) (hM : 2 ≤ M) (P : Fin M → PauliString n)
        (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2),
        let d₀ : ℕ := (pauliCommMatrix P).rank / 2
        let prot := compiledPairMainCosted sk hM P ε δ hε0 hε1 hδ0 hδ1
        (∀ τ : prot.Transcript,
          (prot.transcriptCopies τ : ℝ) ≤
            constC * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)) ∧
        (∀ τ : prot.Transcript, prot.transcriptPeakQubits τ ≤ 2 * n + 2 * M) ∧
        (∀ τ : prot.Transcript, prot.transcriptOracleCalls τ = 0) ∧
        (∀ τ : prot.Transcript,
          (prot.transcriptWork τ : ℝ) ≤
            timeConst * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg) ∧
        ∀ (ρ : MState (QubitVec n)),
          1 - δ ≤ probEvent (prot.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  obtain ⟨C_pair, hCpair_pos, hrun⟩ := prop_pair_run
  let C_single : ℝ := max C_pair ((2 : ℝ) ^ 90 * pairLambda)
  have hCsing_pos : 0 < C_single := lt_of_lt_of_le hCpair_pos (le_max_left _ _)
  refine ⟨52 * C_single, exPairPolyDeg sk, exPairTimeConst sk, by positivity, exPairTimeConst_pos sk, ?_⟩
  intro n M hM P ε δ hε0 hε1 hδ0 hδ1 d₀ prot
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
  let M₀ := max 2 L
  let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  let Fδ : ℕ := 1 + Nat.ceil (Real.logb 2 (1 / δ))
  let kMed : ℕ := (Fδ / prm.J) / 2 + 1
  let b : ℕ := 2 * kMed + 1
  let singleComp := compiledPairRunCosted sk hM P ε hε0 hε1
  have hrun_spec := hrun hM P hε0 hε1
  have hJ1 : 1 ≤ prm.J := by rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have hL_le_M : L ≤ M := (Finset.card_le_card (Finset.erase_subset _ _)).trans
    (by simpa using Finset.card_image_le (f := P) (s := Finset.univ))
  have hM₀_le_M : M₀ ≤ M := max_le hM hL_le_M
  have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_le8 : prm.a ≤ 1 / 8 := le_trans prm.ha_le (by linarith only [min_le_right ε (1 / 2 : ℝ)])
  have ha_inv_le : prm.a⁻¹ ≤ 16 * ε⁻¹ := by
    have h1 : min ε (1 / 2) / 8 < prm.a := prm.ha_ge
    have hmin : ε / 2 ≤ min ε (1 / 2) := le_min (by linarith only [hε0]) (by linarith only [hε1])
    have h := inv_anti₀ (by positivity) (show ε / 16 ≤ prm.a by linarith only [h1, hmin])
    rw [inv_div] at h; linarith only [h, show (16 : ℝ) / ε = 16 * ε⁻¹ from div_eq_mul_inv 16 ε]
  have hsingle_copies : ∀ τs : singleComp.Transcript,
      (singleComp.transcriptCopies τs : ℝ) ≤
        C_single * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
    intro τs
    by_cases hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2
    · have hto : singleComp.toProtocol = pairRunProto hM P ε hε0 hε1 := by
        dsimp only [singleComp, compiledPairRunCosted, pairRunProto]
        rw [dite_eq_left hsmall, dite_eq_left hsmall, toProtocol_costedMap_eq', toProtocol_costedSeq_eq']
        congr 1; congr 1; funext l
        rw [toProtocol_costedRepeat_eq', pauliDirectStepCosted_toProtocol]
      have h1 : (singleComp.transcriptCopies τs : ℝ) ≤
          C_pair * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) :=
        costedTranscriptCopies_real_le_of_proto_eq' hto hrun_spec.1 τs
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (Nat.cast_nonneg _)) (paperLog_pos _).le)
    · exact ((exCompiledPairRunCosted_branch2_spec sk hM P hε0 hε1 hsmall).1 τs).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Nat.cast_nonneg _)) (paperLog_pos _).le)
  refine ⟨?_, ?_, compiledPairMainCosted_oracleCalls_eq_zero sk hM P ε δ hε0 hε1 hδ0 hδ1, ?_, ?_⟩
  · -- (1) Copy bound
    intro τ
    have h1_div_δ_ge2 : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith only [hδ1]
    have hpLog_ge1 : 1 ≤ paperLog ((M : ℝ) / δ) := paperLog_ge_one _
    have hlogb_M_le : Real.logb 2 (M : ℝ) ≤ paperLog ((M : ℝ) / δ) :=
      (Real.logb_le_logb_of_le one_lt_two (by positivity)
        (show (M : ℝ) ≤ (M : ℝ) / δ by rw [le_div_iff₀ hδ0]; nlinarith only [hM_r, hδ0, hδ1])).trans (logb_two_le_paperLog _)
    have hlogb_invδ_le : Real.logb 2 (1 / δ) ≤ paperLog ((M : ℝ) / δ) :=
      (Real.logb_le_logb_of_le one_lt_two (by positivity)
        (show 1 / δ ≤ (M : ℝ) / δ by rw [div_le_div_iff₀ hδ0 hδ0]; nlinarith only [hM_r, hδ0])).trans (logb_two_le_paperLog _)
    have hJ_bound : (prm.J : ℝ) ≤ 16 * paperLog ((M : ℝ) / δ) := by
      have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * (M : ℝ) := by
        have h1 : (prm.M₀ : ℝ) ≤ (M : ℝ) := by rw [prm.hM₀_eq]; exact_mod_cast max_le hM hM₀_le_M
        linarith only [h1, hM_r]
      have hlb : Real.logb 2 (2 * (prm.M₀ : ℝ) + 2) ≤ 4 * paperLog ((M : ℝ) / δ) := by
        calc Real.logb 2 (2 * (prm.M₀ : ℝ) + 2)
            ≤ Real.logb 2 (4 * (M : ℝ)) := Real.logb_le_logb_of_le one_lt_two (by positivity) h2M
          _ = Real.logb 2 4 + Real.logb 2 (M : ℝ) := Real.logb_mul (by norm_num) (by positivity)
          _ = 2 + Real.logb 2 (M : ℝ) := by
              congr 1; rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
                Real.logb_self_eq_one one_lt_two]; norm_num
          _ ≤ 4 * paperLog ((M : ℝ) / δ) := by linarith only [hpLog_ge1, hlogb_M_le]
      linarith only [prm.hJ_lt, hlb]
    have hFδ_bound : (Fδ : ℝ) ≤ 4 * paperLog ((M : ℝ) / δ) := by
      have hlt : (Nat.ceil (Real.logb 2 (1 / δ)) : ℝ) < Real.logb 2 (1 / δ) + 1 :=
        Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two (by linarith only [h1_div_δ_ge2]))
      dsimp only [Fδ]; push_cast; linarith only [hlt, hlogb_invδ_le, hpLog_ge1]
    have hpl_pos : 0 < paperLog (2 + (d₀ : ℝ)) := paperLog_pos _
    let C_s : ℕ := Nat.floor (C_single * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)))
    have hCs_le : (C_s : ℝ) ≤ C_single * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) :=
      Nat.floor_le (by positivity)
    have hCs_cap : ∀ τs : singleComp.Transcript, singleComp.transcriptCopies τs ≤ C_s :=
      fun τs => Nat.le_floor (hsingle_copies τs)
    have hcop_nat : prot.transcriptCopies τ ≤ b * C_s :=
      CostedBatchProtocol.costedMap_transcriptCopies_le _ _ 0 _
        (CostedBatchProtocol.costedRepeat_transcriptCopies_le b singleComp hCs_cap) τ
    have hbJ_le : (b : ℝ) * (prm.J : ℝ) ≤ 52 * paperLog ((M : ℝ) / δ) := by
      have hb_nat : b ≤ Fδ / prm.J + 3 := by dsimp only [b, kMed]; omega
      have hnat : b * prm.J ≤ 3 * prm.J + Fδ := by
        have h1 : b * prm.J ≤ (Fδ / prm.J) * prm.J + 3 * prm.J := by
          calc b * prm.J ≤ (Fδ / prm.J + 3) * prm.J := Nat.mul_le_mul_right _ hb_nat
            _ = (Fδ / prm.J) * prm.J + 3 * prm.J := by ring
        have := Nat.div_mul_le_self Fδ prm.J; omega
      have hr : (b : ℝ) * (prm.J : ℝ) ≤ 3 * (prm.J : ℝ) + (Fδ : ℝ) := by exact_mod_cast hnat
      linarith only [hr, hJ_bound, hFδ_bound]
    calc (prot.transcriptCopies τ : ℝ)
        ≤ (b : ℝ) * (C_s : ℝ) := by exact_mod_cast hcop_nat
      _ ≤ (b : ℝ) * (C_single * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left hCs_le (Nat.cast_nonneg b)
      _ = (C_single * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ))) * ((b : ℝ) * (prm.J : ℝ)) := by ring
      _ ≤ (C_single * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ))) * (52 * paperLog ((M : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_left hbJ_le (by positivity)
      _ = 52 * C_single * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by ring
  · -- (2) Peak live qubits `≤ 2 * n + 2 * M`
    intro τ
    have hsingle_peak : ∀ τs : singleComp.Transcript, singleComp.transcriptPeakQubits τs ≤ 2 * n + 2 * M := by
      intro τs
      by_cases hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2
      · have hc_b1 : singleComp =
            CostedBatchProtocol.costedMap (fun res : Fin L → Fin (max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))) → Qubit =>
              fun i : Fin M => if hId : P i = pauliId n then 1
                else ((max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2)) : ℕ) : ℝ)⁻¹ *
                  ∑ s', if res (labelSet.pauliLabelOrder ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩) s' = 0 then (1 : ℝ) else -1)
              (M * max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2)) + M) 0
              (CostedBatchProtocol.costedSeq L fun l =>
                CostedBatchProtocol.costedRepeat (max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2)))
                  (pauliDirectStepCosted (labelSet.pauliLabelOrder.symm l).1)) := by
          dsimp only [singleComp, compiledPairRunCosted]; exact dite_eq_left hsmall
        exact costedTranscriptPeakQubits_le_of_eq' hc_b1 (2 * n + 2 * M) (fun τ' =>
          (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ _ 0 _
            (CostedBatchProtocol.costedSeq_transcriptPeakQubits_le L _ (2 * n + 2 * M) (fun l =>
              CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le _ _ (fun τ1 =>
                (pauliDirectStepCosted_peakQubits _ τ1).le.trans (by omega)))) τ').trans
            (max_le le_rfl (Nat.zero_le _))) τs
      · exact (exCompiledPairRunCosted_branch2_spec sk hM P hε0 hε1 hsmall).2.1 τs
    exact (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ _ 0 _
      (CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le b singleComp hsingle_peak) τ).trans
      (max_le le_rfl (Nat.zero_le _))
  · -- (4) Executed work
    intro τ
    let X : ℝ := (n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)
    have hX_ge4 : 4 ≤ X := by
      have hε_gt1 : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
      have hpl1 : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      dsimp only [X]; linarith only [hM_r, hε_gt1, hpl1, hn0]
    have hX_ge1 : 1 ≤ X := by linarith only [hX_ge4]
    have hM_X : (M : ℝ) ≤ X := by
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hεp : 0 < ε⁻¹ := inv_pos.mpr hε0
      have hplp : 0 < paperLog (1 / δ) := paperLog_pos _
      dsimp only [X]; linarith only [hn0, hεp, hplp]
    have hn_X : (n : ℝ) ≤ X := by
      have hεp : 0 < ε⁻¹ := inv_pos.mpr hε0
      have hplp : 0 < paperLog (1 / δ) := paperLog_pos _
      dsimp only [X]; linarith only [hM_r, hεp, hplp]
    have hεinv_X : ε⁻¹ ≤ X := by
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hplp : 0 < paperLog (1 / δ) := paperLog_pos _
      dsimp only [X]; linarith only [hn0, hM_r, hplp]
    have hplδ_X : paperLog (1 / δ) ≤ X := by
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hεp : 0 < ε⁻¹ := inv_pos.mpr hε0
      dsimp only [X]; linarith only [hn0, hM_r, hεp]
    have hFδ_le_4pl : (Fδ : ℝ) ≤ 4 * paperLog (1 / δ) := by
      have h1 : 1 < 1 / δ := by rw [one_lt_div hδ0]; linarith only [hδ1]
      have hlt : (Nat.ceil (Real.logb 2 (1 / δ)) : ℝ) < Real.logb 2 (1 / δ) + 1 :=
        Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two h1.le)
      dsimp only [Fδ]; push_cast; linarith only [hlt, logb_two_le_paperLog (1 / δ), paperLog_ge_one (1 / δ)]
    have hb_le_6X : (b : ℝ) ≤ 6 * X := by
      have hb_nat : b ≤ Fδ + 3 := by dsimp only [b, kMed]; have := Nat.div_le_self Fδ prm.J; omega
      have hb_r : (b : ℝ) ≤ (Fδ : ℝ) + 3 := by exact_mod_cast hb_nat
      linarith only [hb_r, hFδ_le_4pl, hplδ_X, hX_ge4]
    have hd₀_le_M : d₀ ≤ M := by have := pauliCommMatrix_rank_le P; dsimp only [d₀]; omega
    have hJ_le : (prm.J : ℝ) ≤ 16 * X := by
      have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * X := by
        have h1 : (prm.M₀ : ℝ) ≤ (M : ℝ) := by rw [prm.hM₀_eq]; exact_mod_cast max_le hM hM₀_le_M
        linarith only [h1, hM_X, hX_ge1]
      have h1 : Real.logb 2 (2 * (prm.M₀ : ℝ) + 2) ≤ 4 * X :=
        (Real.logb_le_logb_of_le one_lt_two (by positivity) h2M).trans (exact_logb_two_le_self (by linarith only [hX_ge1]))
      linarith only [prm.hJ_lt, h1]
    have h2J_poly : (2 : ℝ) ^ (8 * prm.J) ≤ (4 * X) ^ 32 := by
      have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * X := by
        have h1 : (prm.M₀ : ℝ) ≤ (M : ℝ) := by rw [prm.hM₀_eq]; exact_mod_cast max_le hM hM₀_le_M
        linarith only [h1, hM_X, hX_ge1]
      have hlt : (8 * prm.J : ℝ) ≤ 32 * Real.logb 2 (4 * X) := by
        have h1 := Real.logb_le_logb_of_le one_lt_two (by positivity) h2M
        linarith only [prm.hJ_lt, h1]
      calc (2 : ℝ) ^ (8 * prm.J)
          = (2 : ℝ) ^ ((8 * prm.J : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ (32 * Real.logb 2 (4 * X)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; exact hlt)
        _ = ((2 : ℝ) ^ (Real.logb 2 (4 * X))) ^ (32 : ℕ) := by
            rw [show (32 : ℝ) * Real.logb 2 (4 * X) = Real.logb 2 (4 * X) * ((32 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_mul (by norm_num), Real.rpow_natCast]
        _ = (4 * X) ^ 32 := by rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    by_cases hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2
    · let K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
      have hc_b1 : singleComp =
          CostedBatchProtocol.costedMap (fun res : Fin L → Fin K_dir → Qubit =>
            fun i : Fin M => if hId : P i = pauliId n then 1
              else (K_dir : ℝ)⁻¹ * ∑ s', if res (labelSet.pauliLabelOrder ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩) s' = 0 then (1 : ℝ) else -1)
            (M * K_dir + M) 0
            (CostedBatchProtocol.costedSeq L fun l =>
              CostedBatchProtocol.costedRepeat K_dir (pauliDirectStepCosted (labelSet.pauliLabelOrder.symm l).1)) := by
        dsimp only [singleComp, compiledPairRunCosted]; exact dite_eq_left hsmall
      have hsingle_w : ∀ τs : singleComp.Transcript,
          singleComp.transcriptWork τs ≤ L * (K_dir * (9 * n)) + (M * K_dir + M) := fun τs =>
        costedTranscriptWork_le_of_eq' hc_b1 _ (fun τ' =>
          CostedBatchProtocol.costedMap_transcriptWork_le _ _ 0 _ (fun τseq =>
            (CostedBatchProtocol.costedSeq_transcriptWork_le L _ (fun _ => K_dir * (9 * n)) (fun l =>
              CostedBatchProtocol.costedRepeat_transcriptWork_le K_dir _ (fun τ1 =>
                (pauliDirectStepCosted_work _ τ1).le)) τseq).trans_eq (by simp)) τ') τs
      have htot_nat : prot.transcriptWork τ ≤ b * (L * (K_dir * (9 * n)) + (M * K_dir + M)) + M * b * b :=
        CostedBatchProtocol.costedMap_transcriptWork_le _ _ 0 _
          (CostedBatchProtocol.costedRepeat_transcriptWork_le b singleComp hsingle_w) τ
      have hL_X : (L : ℝ) ≤ X := le_trans (by exact_mod_cast hL_le_M) hM_X
      have ha_inv_X : prm.a⁻¹ ≤ 16 * X := ha_inv_le.trans (by linarith only [hεinv_X])
      exact (Nat.cast_le.mpr htot_nat).trans
        (exPair_branch1_work sk hX_ge4 hJ1 ha_pos ha_le8 ha_inv_X hJ_le hb_le_6X hL_X hM_X hn_X)
    · have hsingle_w := (exCompiledPairRunCosted_branch2_spec sk hM P hε0 hε1 hsmall).2.2.1
      have htot_nat := CostedBatchProtocol.costedMap_transcriptWork_le _ (M * b * b) 0 _
        (CostedBatchProtocol.costedRepeat_transcriptWork_le b singleComp hsingle_w) τ
      exact (Nat.cast_le.mpr htot_nat).trans
        (exPair_branch2_work sk prm (show 2 ≤ M₀ by dsimp only [M₀]; omega) hL_le_M hM₀_le_M hd₀_le_M
          hX_ge4 hM_X hn_X hεinv_X hb_le_6X ha_le8 ha_inv_le hJ_le h2J_poly)
  · -- (5) Uniform Born-rule simultaneous accuracy `≥ 1 - δ`
    intro ρ
    let truth : Fin M → ℝ := fun i => ρ.exp_val (pauliHerm (P i))
    have hsingle_tv : ProtoOutTVLe id singleComp.toProtocol (pairRunProto hM P ε hε0 hε1)
        (AdaptiveBatchProtocol.iidSupply ρ) ((2 : ℝ) ^ (-(8 * (prm.J : ℤ)))) := by
      by_cases hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2
      · have hto : singleComp.toProtocol = pairRunProto hM P ε hε0 hε1 := by
          dsimp only [singleComp, compiledPairRunCosted, pairRunProto]
          rw [dite_eq_left hsmall, dite_eq_left hsmall, toProtocol_costedMap_eq', toProtocol_costedSeq_eq']
          congr 1; congr 1; funext l
          rw [toProtocol_costedRepeat_eq', pauliDirectStepCosted_toProtocol]
        rw [hto]; exact (ProtoOutTVLe.refl _ _).mono (by positivity)
      · exact (exCompiledPairRunCosted_branch2_spec sk hM P hε0 hε1 hsmall).2.2.2 ρ
    have hsingle_out : probEvent (singleComp.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - truth i|) ≤
        5 * (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) := by
      have htv_ev := hsingle_tv.probEvent_le (fun est : Fin M → ℝ => ∃ i : Fin M, ε < |est i - truth i|)
      have hideal := hrun_spec.2 ρ
      dsimp only [id_eq] at htv_ev
      linarith only [htv_ev, hideal]
    have hamp := (pauli_median_amplification hJ1 hδ0 hδ1
      (singleComp.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => AdaptiveBatchProtocol.transcriptOut τ) truth hsingle_out).2.2
    have hbad_lt : probEvent (prot.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - truth i|) < δ := by
      have hprot_to : prot.toProtocol =
          protoMap (fun (xs : Fin b → Fin M → ℝ) (i : Fin M) => realMedian (fun r : Fin b => xs r i))
            (protoRepeat b singleComp.toProtocol) := by
        dsimp only [prot, compiledPairMainCosted]
        rw [toProtocol_costedMap_eq', toProtocol_costedRepeat_eq']
      rw [hprot_to,
        protoMap_probEvent_out (E := fun est : Fin M → ℝ => ∃ i : Fin M, ε < |est i - truth i|),
        protoRepeat_probEvent_out b singleComp.toProtocol (AdaptiveBatchProtocol.iidSupply ρ)
          (fun xs => ∃ i : Fin M, ε < |realMedian (fun r : Fin b => xs r i) - truth i|)]
      exact hamp
    have hcompl := probEvent_compl (prot.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - truth i| ≤ ε)
    have hnot_eq : probEvent (prot.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ¬ ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - truth i| ≤ ε) =
        probEvent (prot.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - truth i|) := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le]
    rw [hnot_eq] at hcompl
    linarith only [hcompl, hbad_lt]

private def pairRealK : ℝ := max (max exPairKC exPairKB) exPairKpb

private lemma pairRealK_ge_one : 1 ≤ pairRealK :=
  le_trans (le_max_left 1 _) (le_trans (le_max_left _ _) (le_max_left _ _))

/-- E.4 schedule extra bounds (`C_loop`, `max 1 ⌈B_coin⌉`, `p_bits`) under universal constant `pairRealK`. -/
private lemma pauli_pair_extra_bounds {M M₀ d₀ : ℕ} {ε X : ℝ}
    (prm : PairNoCapParams M₀ d₀ (min ε (1 / 2)))
    (hM : 2 ≤ M) (hM₀_ge2 : 2 ≤ M₀) (hM₀_le_M : M₀ ≤ M) (hd₀_le_M : d₀ ≤ M)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hX_ge4 : 4 ≤ X) (hM_X : (M : ℝ) ≤ X) (hεX : ε⁻¹ ≤ X) :
    let T := 16 * prm.J / prm.ν
    let m_max : ℕ := 2 * M₀
    let t_min : ℝ := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
    let C_loop : ℕ := max 1 (T * (18 * pairN prm.a * (2 ^ prm.hExp) ^ 3))
    let B_coin : ℝ := (pauliS prm.a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
      pairVerifFieldBound prm.a m_max t_min 1 + (m_max : ℝ) / 2
    let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
    (C_loop : ℝ) ≤ pairRealK * X ^ 6 ∧
    ((max 1 (Nat.ceil B_coin) : ℕ) : ℝ) ≤ pairRealK * X ^ 9 ∧
    (p_bits : ℝ) ≤ pairRealK * X := by
  intro T m_max t_min C_loop B_coin p_bits
  have hX1 : (1 : ℝ) ≤ X := by linarith only [hX_ge4]
  have hX_mono : ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → X ^ a₁ ≤ X ^ a₂ := fun h => pow_le_pow_right₀ hX1 h
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_le8 : prm.a ≤ 1 / 8 := le_trans prm.ha_le (by linarith only [min_le_right ε (1 / 2 : ℝ)])
  have hpb := pairParams_bounds ha_pos ha_le8 ⟨prm.aExp, prm.ha_eq⟩
  obtain ⟨hm_max_X, _, htmin_inv_X0, hs_a_X, hTν_X, h2J_poly, ha4_X, ht_min_pos⟩ :=
    pauli_shared_extra_bounds prm hM hM₀_ge2 hM₀_le_M hd₀_le_M hε0 hε1 hX_ge4 hM_X hεX
  have htmin_inv_X : t_min⁻¹ ≤ exPairKtmin * X ^ 5 :=
    htmin_inv_X0.trans_eq (by unfold exPairKtmin; ring)
  change (pauliS prm.a : ℝ) ≤ exPairKS * X ^ 2 at hs_a_X
  have := exPairKN_pos; have := exPairKS_pos; have := exPairKtmin_pos; have := exPairKvf_pos
  have hKC1 : 1 ≤ exPairKC := le_max_left 1 _
  have hKB1 : 1 ≤ exPairKB := by unfold exPairKB; linarith only [show 0 < exPairKS + 2 * (exPairKtmin + 1) + exPairKvf by positivity]
  have hN_X : (pairN prm.a : ℝ) ≤ exPairKN * X ^ 4 := by
    calc (pairN prm.a : ℝ) ≤ (2 : ℝ) ^ 55 * pairLambda * prm.a⁻¹ ^ 4 := hpb.2.2.2.2.2.1
      _ ≤ (2 : ℝ) ^ 55 * pairLambda * (65536 * X ^ 4) :=
          mul_le_mul_of_nonneg_left ha4_X (by have := pairLambda_pos; positivity)
      _ = exPairKN * X ^ 4 := by unfold exPairKN; ring
  have hC_loop_X : (C_loop : ℝ) ≤ exPairKC * X ^ 6 := by
    have hprod : ((T * (18 * pairN prm.a * (2 ^ prm.hExp) ^ 3) : ℕ) : ℝ) ≤ exPairKC * X ^ 6 := by
      push_cast
      calc (T : ℝ) * (18 * (pairN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3)
          = 18 * (pairN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) := by push_cast; ring
        _ ≤ 18 * (exPairKN * X ^ 4) * (32768 * X ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hN_X (by norm_num)) hTν_X (by positivity) (by positivity)
        _ = (18 * exPairKN * 32768) * X ^ 6 := by ring
        _ ≤ exPairKC * X ^ 6 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    dsimp only [C_loop]
    rcases max_cases 1 (T * (18 * pairN prm.a * (2 ^ prm.hExp) ^ 3)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; push_cast; exact one_le_mul_of_one_le_of_one_le hKC1 (one_le_pow₀ (n := 6) hX1)
    · rw [hm]; exact hprod
  have hM_max_X : ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) ≤ (exPairKtmin + 1) * X ^ 5 := by
    have hceil : ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) ≤ t_min⁻¹ + 1 := by
      rcases max_cases 1 (Nat.ceil (1 / t_min)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [inv_pos.mpr ht_min_pos]
      · rw [hm]; have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / t_min)).le
        linarith only [h1, show 1 / t_min = t_min⁻¹ from one_div t_min]
    have h15 : (1 : ℝ) ≤ X ^ 5 := one_le_pow₀ hX1
    calc ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) ≤ exPairKtmin * X ^ 5 + 1 := by linarith only [hceil, htmin_inv_X]
      _ ≤ exPairKtmin * X ^ 5 + X ^ 5 := by linarith only [h15]
      _ = (exPairKtmin + 1) * X ^ 5 := by ring
  have hvf_X : pairVerifFieldBound prm.a m_max t_min 1 ≤ exPairKvf * X ^ 8 := by
    unfold pairVerifFieldBound; rw [one_pow, mul_one, div_eq_mul_inv]
    calc 64 * (m_max : ℝ) * (pauliS prm.a : ℝ) * t_min⁻¹
        ≤ 64 * (2 * X) * (exPairKS * X ^ 2) * (exPairKtmin * X ^ 5) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hm_max_X (by norm_num)) hs_a_X
            (Nat.cast_nonneg _) (by positivity)) htmin_inv_X (inv_nonneg.mpr ht_min_pos.le) (by positivity)
      _ = exPairKvf * X ^ 8 := by unfold exPairKvf; ring
  have hB_coin_X : B_coin + 1 ≤ exPairKB * X ^ 8 := by
    have h1 : (pauliS prm.a : ℝ) ≤ exPairKS * X ^ 8 :=
      hs_a_X.trans (mul_le_mul_of_nonneg_left (hX_mono (by omega)) exPairKS_pos.le)
    have h2 : (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) ≤ 2 * (exPairKtmin + 1) * X ^ 8 := by
      have hM_eq : (max 1 (Nat.ceil (1 / t_min)) : ℝ) = ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) := by push_cast; rfl
      rw [hM_eq]
      calc (m_max : ℝ) * ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ)
          ≤ (2 * X) * ((exPairKtmin + 1) * X ^ 5) := mul_le_mul hm_max_X hM_max_X (Nat.cast_nonneg _) (by positivity)
        _ = 2 * (exPairKtmin + 1) * X ^ 6 := by ring
        _ ≤ 2 * (exPairKtmin + 1) * X ^ 8 := mul_le_mul_of_nonneg_left (hX_mono (by omega)) (by positivity)
    have h3 : (m_max : ℝ) / 2 + 1 ≤ 2 * X ^ 8 := by
      have hX18 : X ≤ X ^ 8 := by simpa only [pow_one] using hX_mono (show 1 ≤ 8 by omega)
      linarith only [hm_max_X, hX18, one_le_pow₀ (n := 8) hX1]
    have hsum : B_coin + 1 ≤ (exPairKS + 2 * (exPairKtmin + 1) + exPairKvf + 2) * X ^ 8 := by
      dsimp only [B_coin]; linarith only [h1, h2, hvf_X, h3]
    exact hsum
  have hB_nn : 0 ≤ B_coin := by dsimp only [B_coin, pairVerifFieldBound]; positivity
  have hBnat_X : ((max 1 (Nat.ceil B_coin) : ℕ) : ℝ) ≤ exPairKB * X ^ 9 := by
    rw [Nat.cast_max]; push_cast
    refine max_le (one_le_mul_of_one_le_of_one_le hKB1 (one_le_pow₀ (n := 9) hX1)) ?_
    exact ((Nat.ceil_lt_add_one hB_nn).le.trans hB_coin_X).trans
      (mul_le_mul_of_nonneg_left (hX_mono (by omega)) exPairKB_pos.le)
  have hp_bits_X : (p_bits : ℝ) ≤ exPairKpb * X := by
    have harg_ge1 : 1 ≤ 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J) := by
      have hC1 : (1 : ℝ) ≤ (C_loop : ℝ) := Nat.one_le_cast.mpr (Nat.le_max_left 1 _)
      have hB1 : (1 : ℝ) ≤ B_coin + 1 := by linarith only [hB_nn]
      have h2J1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * prm.J) := one_le_pow₀ (by norm_num)
      nlinarith only [hC1, hB1, h2J1, mul_le_mul hC1 hB1 (by norm_num) (by linarith only [hC1])]
    have hceil : (p_bits : ℝ) ≤ Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)) + 1 := by
      dsimp only [p_bits]
      have hnn := Real.logb_nonneg one_lt_two harg_ge1
      rcases max_cases 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [hnn]
      · rw [hm]; exact (Nat.ceil_lt_add_one hnn).le
    have harg_ub : 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J) ≤
        (2 * exPairKC * exPairKB * (4 : ℝ) ^ 32) * X ^ 46 := by
      calc 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)
          ≤ 2 * (exPairKC * X ^ 6) * (exPairKB * X ^ 8) * (4 * X) ^ 32 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC_loop_X (by norm_num)) hB_coin_X
              (by linarith only [hB_nn]) (by positivity)) h2J_poly (by positivity) (by positivity)
        _ = (2 * exPairKC * exPairKB * (4 : ℝ) ^ 32) * X ^ 46 := by ring
    have h2C_ge1 : (1 : ℝ) ≤ 2 * exPairKC * exPairKB * (4 : ℝ) ^ 32 := by
      have hCB : (1 : ℝ) ≤ exPairKC * exPairKB := one_le_mul_of_one_le_of_one_le hKC1 hKB1
      have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ 32 := by norm_num
      nlinarith only [hCB, h4]
    have hlb := (Real.logb_le_logb_of_le one_lt_two (by positivity) harg_ub).trans
      (exact_log_poly hX1 (2 * exPairKC * exPairKB * (4 : ℝ) ^ 32) 46 h2C_ge1)
    push_cast at hlb
    calc (p_bits : ℝ) ≤ (2 * exPairKC * exPairKB * (4 : ℝ) ^ 32 + 46) * X + 1 := by linarith only [hceil, hlb]
      _ ≤ (2 * exPairKC * exPairKB * (4 : ℝ) ^ 32 + 46) * X + X := by linarith only [hX1]
      _ = exPairKpb * X := by unfold exPairKpb; ring
  refine ⟨?_, ?_, ?_⟩
  · exact hC_loop_X.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (by positivity))
  · exact hBnat_X.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (by positivity))
  · exact hp_bits_X.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Proposition E.4 — Full Exact Word-RAM + Uniform Finite-Input Clifford+T Realization
    (`prop_pair_nocap_exact_realization`, Items 01, 02, 04, 22, R2, R3):**
    Fixes ONE state-independent protocol `prot := compiledPairMainCosted finiteSolovayKitaevInstance`
    with `B = 2` copies per batch for ALL `n : ℕ` (no `4 ≤ n` CountSketch restriction!), `M ≥ 2`,
    `P : Fin M → PauliString n`, `ε ∈ (0, 1)`, `δ ∈ (0, 1/2)`:
    1. Complete finite-record simulation `sim : PauliMainRealizationSim P ... false` tying EVERY
       controller (`ramPauliDedupMapAndRank`, `ramPauliSupportParity`, `ramPauliDirectTally`,
       `ramPauliDirectMedian`, `ramBellPilotTally`, `ramPilotActiveCheck`, `ramPilotMagFloor`,
       `ramQubitReadoutTally`, `ramBellComparePassCheck`, `ramPairTerminalVoteCheck`,
       `ramVotingTallyAndMajority`, `ramSampleCDF_RAM`, `ramUnifGridSample`,
       `ramLargeRunOutputWord`, `ramLargeBranchFinalMedian`, `ramIntMedian`) with the TRUE E.4
       verification sample size `V_ν := pauliV prm.a prm.ν`, concrete Clifford+T preparation &
       measurement words (`pauliBasisChangeWord`, `bellMeasWord`, `probePlusPrepWord`,
       `probeYReadoutWord`), and uniform finite-input Solovay–Kitaev synthesis
       (`uniformSolovayKitaevInstance`) to `prot`,
    2. Worst-case copy bound `≤ constC * ε⁻¹ ^ 4 * paperLog (2 + d₀) * paperLog (M / δ)`,
    3. Peak live qubits `≤ 2 * n + 2 * M`,
    4. Zero oracle calls `= 0`,
    5. **Cumulative polynomial work** `prot.transcriptWork τ + sim.totalRealizedRAMOps ≤ timeConst * X ^ polyDeg`,
    6. Uniform Born-rule simultaneous accuracy `≥ 1 - δ` on EVERY `ρ : MState (QubitVec n)`! -/
theorem prop_pair_nocap_exact_realization :
    ∃ (constC : ℝ) (polyDeg : ℕ) (timeConst : ℝ),
      0 < constC ∧ 0 < timeConst ∧
      ∀ (n M : ℕ) (hM : 2 ≤ M) (P : Fin M → PauliString n)
        (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2),
        let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
        let L := labelSet.card
        let M₀ := max 2 L
        let d₀ : ℕ := (pauliCommMatrix P).rank / 2
        let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
          (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
        let Fδ : ℕ := 1 + Nat.ceil (Real.logb 2 (1 / δ))
        let kMed : ℕ := (Fδ / prm.J) / 2 + 1
        let K_dir : ℕ := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
        let V_J : ℕ := pauliV prm.a prm.J
        let V_ν : ℕ := pauliV prm.a prm.ν
        let T : ℕ := 16 * prm.J / prm.ν
        let m_max : ℕ := 2 * M₀
        let t_min : ℝ := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
        let C_loop : ℕ := max 1 (T * (18 * pairN prm.a * (2 ^ prm.hExp) ^ 3))
        let B_coin : ℝ := (pauliS prm.a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
          pairVerifFieldBound prm.a m_max t_min 1 + (m_max : ℝ) / 2
        let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
        let B_coin_nat : ℕ := max 1 (Nat.ceil B_coin)
        let prot := compiledPairMainCosted finiteSolovayKitaevInstance hM P ε δ hε0 hε1 hδ0 hδ1
        ∃ (sim : PauliMainRealizationSim P prm.aExp K_dir V_J T kMed p_bits V_ν 1 C_loop B_coin_nat m_max 1 false),
          (∀ τ : prot.Transcript,
            (prot.transcriptCopies τ : ℝ) ≤
              constC * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)) ∧
          (∀ τ : prot.Transcript, prot.transcriptPeakQubits τ ≤ 2 * n + 2 * M) ∧
          (∀ τ : prot.Transcript, prot.transcriptOracleCalls τ = 0) ∧
          (∀ τ : prot.Transcript,
            ((prot.transcriptWork τ + sim.totalRealizedRAMOps : ℕ) : ℝ) ≤
              timeConst * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg) ∧
          ∀ (ρ : MState (QubitVec n)),
            1 - δ ≤ probEvent (prot.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
              ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  obtain ⟨constC, polyDeg, timeConst, hC_pos, hT_pos, hpair⟩ :=
    compiledPairMainCosted_full_spec finiteSolovayKitaevInstance
  let K_log : ℝ := (Nat.clog 2 (Nat.ceil pairRealK) : ℝ) + 120
  let C_ram : ℝ := (2 : ℝ) ^ 93 * pairRealK ^ 2 * K_log ^ 2
  have hCram_nn : 0 ≤ C_ram := by dsimp only [C_ram, K_log]; positivity
  refine ⟨constC, max polyDeg 15, timeConst + C_ram, hC_pos, by linarith only [hT_pos, hCram_nn], ?_⟩
  intro n M hM P ε δ hε0 hε1 hδ0 hδ1 labelSet L M₀ d₀ prm Fδ kMed K_dir V_J V_ν T m_max t_min
    C_loop B_coin p_bits B_coin_nat prot
  obtain ⟨hcop, hq, horc, hwork, hacc⟩ := hpair n M hM P ε δ hε0 hε1 hδ0 hδ1
  let init := mkPauliInitSim P
  let dirSim := mkPauliDirectBranchSim P init K_dir kMed (show 1 ≤ K_dir from Nat.le_max_left 1 _)
  let lgSim := mkPauliLargeBranchSim P init prm.aExp V_J T kMed p_bits V_ν 1 C_loop B_coin_nat m_max 1
    (show 1 ≤ V_J from Nat.le_max_left 1 _) false
  let sim : PauliMainRealizationSim P prm.aExp K_dir V_J T kMed p_bits V_ν 1 C_loop B_coin_nat m_max 1 false :=
    { init := init
      directSim := dirSim
      largeSim := lgSim
      skUniform := uniformSolovayKitaevInstance
      hsk_eq := rfl
      totalRealizedRAMOps := init.initRAMOps + dirSim.directRealizedOps + lgSim.largeRealizedRAMOps
      htotal_eq := rfl }
  refine ⟨sim, hcop, hq, horc, fun τ => ?_, hacc⟩
  set X : ℝ := (n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)
  have hX1 : 1 ≤ X := by
    have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hε1' : 1 < ε⁻¹ := one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩
    have hpl : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
    dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw_le : (prot.transcriptWork τ : ℝ) ≤ timeConst * X ^ polyDeg := hwork τ
  have hresL : init.res.L = L := by rw [init.hres_eq]; exact (ramPauliDedupMapAndRank_spec n M P).1
  have hsim_eq : sim.totalRealizedRAMOps =
      (ramPauliDedupMapAndRank n M P).cost.totalOps +
      pauliDirectOpsBound n M L K_dir kMed +
      pauliLargeRAMOpsBound n M L prm.aExp V_J T kMed p_bits V_ν 1 C_loop B_coin_nat m_max 1 false := by
    have h1 : init.initRAMOps = (ramPauliDedupMapAndRank n M P).cost.totalOps := init.hinitRAMOps_eq
    have h2 : dirSim.directRealizedOps = pauliDirectOpsBound n M init.res.L K_dir kMed :=
      mkPauliDirectBranchSim_ops P init K_dir kMed _
    have h3 : lgSim.largeRealizedRAMOps =
        pauliLargeRAMOpsBound n M init.res.L prm.aExp V_J T kMed p_bits V_ν 1 C_loop B_coin_nat m_max 1 false :=
      mkPauliLargeBranchSim_ops P init prm.aExp V_J T kMed p_bits V_ν 1 C_loop B_coin_nat m_max 1 _ false
    rw [sim.htotal_eq]
    change init.initRAMOps + dirSim.directRealizedOps + lgSim.largeRealizedRAMOps = _
    rw [h1, h2, h3, hresL]
  have hram_le : (sim.totalRealizedRAMOps : ℝ) ≤ C_ram * X ^ 15 := by
    rw [hsim_eq]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hε1' : 1 < ε⁻¹ := one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩
    have hpl : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
    have hX_ge4 : 4 ≤ X := by dsimp only [X]; linarith only [hn0, hM_r, hε1', hpl]
    have hM_X : (M : ℝ) ≤ X := by dsimp only [X]; linarith only [hn0, hε1', hpl]
    have hεX : ε⁻¹ ≤ X := by dsimp only [X]; linarith only [hn0, hM_r, hpl]
    have hL_le_M : L ≤ M := (Finset.card_le_card (Finset.erase_subset _ _)).trans
      (by simpa using Finset.card_image_le (f := P) (s := Finset.univ))
    have hM₀_le_M : M₀ ≤ M := max_le hM hL_le_M
    have hd₀_le_M : d₀ ≤ M := by have := pauliCommMatrix_rank_le P; dsimp only [d₀]; omega
    obtain ⟨hm_max_X, hVν_le, _, _, _, _, _, _⟩ :=
      pauli_shared_extra_bounds prm hM (by omega) hM₀_le_M hd₀_le_M hε0 hε1 hX_ge4 hM_X hεX
    obtain ⟨hCloop_le, hBcoin_le, hpbits_le⟩ :=
      pauli_pair_extra_bounds prm hM (by omega) hM₀_le_M hd₀_le_M hε0 hε1 hX_ge4 hM_X hεX
    have h1X : ((1 : ℕ) : ℝ) ≤ X := by push_cast; exact hX1
    have h1KX : ((1 : ℕ) : ℝ) ≤ pairRealK * X := by
      push_cast; exact one_le_mul_of_one_le_of_one_le pairRealK_ge_one hX1
    exact pauli_realized_ram_ops_poly hM P hε0 hε1 hδ0 hδ1
      p_bits V_ν 1 C_loop B_coin_nat m_max 1 false pairRealK pairRealK_ge_one
      hm_max_X h1X hVν_le h1KX hCloop_le hBcoin_le hpbits_le
  have hp1 : X ^ polyDeg ≤ X ^ max polyDeg 15 := pow_le_pow_right₀ hX1 (le_max_left _ _)
  have hp2 : X ^ 15 ≤ X ^ max polyDeg 15 := pow_le_pow_right₀ hX1 (le_max_right _ _)
  push_cast
  calc (prot.transcriptWork τ : ℝ) + (sim.totalRealizedRAMOps : ℝ)
      ≤ timeConst * X ^ polyDeg + C_ram * X ^ 15 := add_le_add hw_le hram_le
    _ ≤ timeConst * X ^ max polyDeg 15 + C_ram * X ^ max polyDeg 15 :=
        add_le_add (mul_le_mul_of_nonneg_left hp1 hT_pos.le)
                   (mul_le_mul_of_nonneg_left hp2 hCram_nn)
    _ = (timeConst + C_ram) * X ^ max polyDeg 15 := by ring

/-! ## Section 4: Item 22 — E.4 Repeated-Label Rule Contrast & Disagreeing-Votes Trace -/

/-- When every label has at most `1` copy (`r_cnt i ≤ 1`), the paper's first-position representative
    rule `pairFirstRepVote` and the proved randomized-slot rule `pairRandSlotVote` are identical! -/
theorem pairFirstRepVote_eq_pairRandSlotVote_of_cnt_le_one {L M₀ m₀ : ℕ}
    (r_cnt : Fin M₀ → ℕ) (hcnt : ∀ i : Fin M₀, r_cnt i ≤ 1)
    (ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀)
    (voteSign : Fin m₀ → Option Bool)
    (picks : ∀ i : Fin M₀, Fin (max 1 (r_cnt i))) (l : Fin L) :
    pairFirstRepVote r_cnt ePos voteSign l = pairRandSlotVote r_cnt ePos voteSign picks l := by
  unfold pairFirstRepVote pairRandSlotVote
  by_cases hl : l.val < M₀
  · rw [dite_eq_left hl, dite_eq_left hl]
    by_cases hr : 0 < r_cnt ⟨l.val, hl⟩
    · rw [dite_eq_left hr, dite_eq_left hr]
      have hrc1 : r_cnt ⟨l.val, hl⟩ = 1 := by have := hcnt ⟨l.val, hl⟩; omega
      have hmax1 : max 1 (r_cnt ⟨l.val, hl⟩) = 1 := by omega
      have hval0 : (picks ⟨l.val, hl⟩).val = 0 := by
        have hlt : (picks ⟨l.val, hl⟩).val < 1 := lt_of_lt_of_eq (picks ⟨l.val, hl⟩).isLt hmax1
        omega
      have hfin : (⟨0, hr⟩ : Fin (r_cnt ⟨l.val, hl⟩)) =
          ⟨(picks ⟨l.val, hl⟩).val, by have := (picks ⟨l.val, hl⟩).isLt; omega⟩ :=
        Fin.ext hval0.symm
      exact congrArg voteSign (congrArg ePos
        (congrArg (Sigma.mk (α := Fin M₀) (β := fun i => Fin (r_cnt i)) ⟨l.val, hl⟩) hfin))
    · rw [dite_eq_right hr, dite_eq_right hr]
  · rw [dite_eq_right hl, dite_eq_right hl]

/-- **Item 22 Concrete Disagreeing-Votes Trace (`pair_repeated_label_disagreeing_votes_trace`):**
    On a concrete repeated label (`L = 1`, `M₀ = 2`, `labels 0 = X`, `r_cnt 0 = 2`, `r_cnt 1 = 0`,
    `m₀ = 2`, so BOTH positions `q₀ = ePos ⟨0, 0⟩` and `q₁ = ePos ⟨0, 1⟩` carry the SAME Pauli
    label `X`):
    - **Trace A (Both pass with disagreeing signs: `q₀ ↦ some true`, `q₁ ↦ some false`):**
      - Exact retry-tree partition (`compiledPairRetrySubCosted` L642–654): `passedSet = {q₀, q₁}`,
        `missedSet = ∅`.
      - Paper's first-representative rule `pairFirstRepVote` outputs `some true` deterministically.
      - Proved randomized-slot rule `pairRandSlotVote` outputs `some true` when `picks 0 = 0` and
        `some false` when `picks 0 = 1` (**explicitly pathwise distinct!**).
      - Both picks satisfy `(roundVote 0).isSome = true`, so `pairNextVoteCounts` increments
        `voteCounts 0` from `0` to `1`.
    - **Trace B (One passes `q₀ ↦ some true`, one misses `q₁ ↦ none`):**
      - Exact retry-tree partition: `passedSet = {q₀}` (carried forward in `passedState.active`),
        `missedSet = {q₁}` (passed to the next retry attempt inside `compiledPairRetryQuarterCosted`!).
      - Paper's first-representative rule `pairFirstRepVote` outputs `some true` and increments
        `voteCounts 0` from `0` to `1`.
      - Proved randomized-slot rule `pairRandSlotVote`:
        - on `picks 0 = 0`: outputs `some true`, incrementing `voteCounts 0` to `1`,
        - on `picks 0 = 1`: outputs `none`, keeping `voteCounts 0 = 0` (which gives strictly larger
          multiplicative voting weight `w_0 = Q_inv2^0 = 1 > Q_inv2^1` in the next voting round!). -/
theorem pair_repeated_label_disagreeing_votes_trace :
    let r_cnt : Fin 2 → ℕ := ![2, 0]
    let ePos : (Σ i : Fin 2, Fin (r_cnt i)) ≃ Fin 2 :=
      { toFun := fun p => match p with
          | ⟨⟨0, _⟩, j⟩ => j
          | ⟨⟨1, _⟩, j⟩ => Fin.elim0 j
        invFun := fun q => ⟨0, q⟩
        left_inv := fun p => by
          rcases p with ⟨i, j⟩
          fin_cases i
          · rfl
          · exact Fin.elim0 j
        right_inv := fun _ => rfl }
    let activeMask : Fin 1 → Bool := fun _ => true
    let initCounts : Fin 2 → ℕ := fun _ => 0
    let pick0 : ∀ i : Fin 2, Fin (max 1 (r_cnt i)) := fun i => ⟨0, by fin_cases i <;> decide⟩
    let pick1 : ∀ i : Fin 2, Fin (max 1 (r_cnt i)) := fun i =>
      match i with
      | ⟨0, _⟩ => ⟨1, by show 1 < max 1 2; decide⟩
      | ⟨1, _⟩ => ⟨0, by show 0 < max 1 0; decide⟩
    -- Trace A: both positions pass (`passed = ![true, true]`), disagreeing signs (`some true` vs `some false`)
    let voteA : Fin 2 → Option Bool := ![some true, some false]
    let passedA : Finset (Fin 2) := Finset.univ.filter fun q => (![true, true] : Fin 2 → Bool) q = true
    let missedA : Finset (Fin 2) := Finset.univ \ passedA
    -- Trace B: position 0 passes (`some true`), position 1 misses (`none`)
    let voteB : Fin 2 → Option Bool := ![some true, none]
    let passedB : Finset (Fin 2) := Finset.univ.filter fun q => (![true, false] : Fin 2 → Bool) q = true
    let missedB : Finset (Fin 2) := Finset.univ \ passedB
    -- Trace A conclusions:
    passedA = Finset.univ ∧ missedA = ∅ ∧
    pairFirstRepVote (L := 1) r_cnt ePos voteA 0 = some true ∧
    pairRandSlotVote (L := 1) r_cnt ePos voteA pick0 0 = some true ∧
    pairRandSlotVote (L := 1) r_cnt ePos voteA pick1 0 = some false ∧
    pairRandSlotVote (L := 1) r_cnt ePos voteA pick0 0 ≠ pairRandSlotVote (L := 1) r_cnt ePos voteA pick1 0 ∧
    pairNextVoteCounts activeMask initCounts (pairRandSlotVote (L := 1) r_cnt ePos voteA pick0) 0 = 1 ∧
    pairNextVoteCounts activeMask initCounts (pairRandSlotVote (L := 1) r_cnt ePos voteA pick1) 0 = 1 ∧
    -- Trace B conclusions:
    passedB = {0} ∧ missedB = {1} ∧
    pairFirstRepVote (L := 1) r_cnt ePos voteB 0 = some true ∧
    pairNextVoteCounts activeMask initCounts (pairFirstRepVote (L := 1) r_cnt ePos voteB) 0 = 1 ∧
    pairRandSlotVote (L := 1) r_cnt ePos voteB pick0 0 = some true ∧
    pairRandSlotVote (L := 1) r_cnt ePos voteB pick1 0 = none ∧
    pairNextVoteCounts activeMask initCounts (pairRandSlotVote (L := 1) r_cnt ePos voteB pick0) 0 = 1 ∧
    pairNextVoteCounts activeMask initCounts (pairRandSlotVote (L := 1) r_cnt ePos voteB pick1) 0 = 0 ∧
    -- Strictly higher voting weight `Q_inv2^0 > Q_inv2^1` when `pick1` misses!
    ∀ (R : ℕ), ((2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))) ^ (1 : ℕ) < ((2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))) ^ (0 : ℕ) := by
  intro r_cnt ePos activeMask initCounts pick0 pick1 voteA passedA missedA voteB passedB missedB
  refine ⟨?_, ?_, rfl, rfl, rfl, by decide, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · ext q; fin_cases q <;> decide
  · ext q; fin_cases q <;> decide
  · ext q; fin_cases q <;> decide
  · ext q; fin_cases q <;> decide
  · intro R
    simp only [pow_one, pow_zero]
    have hpos : (0 : ℤ) < 2 * (2 ^ R : ℤ) := by positivity
    have hlt : -(2 * (2 ^ R : ℤ)) < 0 := by omega
    calc (2 : ℝ) ^ (-(2 * (2 ^ R : ℤ))) < (2 : ℝ) ^ (0 : ℤ) := zpow_lt_zpow_right₀ one_lt_two hlt
      _ = 1 := zpow_zero 2

/-- **Item 22 Existence-Variant Certification (`prop_pair_nocap_randomized_slot_variant`):**
    Explicitly certifies that the proved E.4 voting loop (`compiledPairVotingLoopCosted`) implements
    the randomized uniform-slot rule `pairRandSlotVote` (via `compiledOffsetCellsCosted`, agreeing
    with `pairFirstRepVote` whenever `r_cnt i ≤ 1`, and differing pathwise on disagreeing
    repeated-label positions per `pair_repeated_label_disagreeing_votes_trace`), and that the SINGLE
    concrete protocol `compiledPairMainCosted finiteSolovayKitaevInstance` satisfies ALL FIVE headline
    Proposition E.4 resource, zero-oracle, polynomial work, and uniform Born-rule accuracy bounds! -/
theorem prop_pair_nocap_randomized_slot_variant :
    -- (1) Exact identification of `compiledPairVotingLoopCosted` with `pairRandSlotVote` + `pairNextVoteCounts`
    (∀ (sk : SolovayKitaevSpec) {n L : ℕ} (labels : Fin L → PauliString n)
      (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
      (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
      (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool)
      {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ),
      let M₀ := max 2 L
      let r_cnt : Fin M₀ → ℕ := fun i =>
        if hi : i.val < L then
          if activeMask ⟨i.val, hi⟩ = true then
            pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))) ^ (voteCounts j)) i
          else 0
        else 0
      (hm₀ : 1 ≤ ∑ i : Fin M₀, r_cnt i) →
      let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin (∑ i : Fin M₀, r_cnt i) :=
        Fintype.pauliRowsOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
      let P_pos : Fin (∑ i : Fin M₀, r_cnt i) → PauliString n := fun q =>
        if hi : (ePos.symm q).1.val < L then labels ⟨(ePos.symm q).1.val, hi⟩ else pauliId n
      let p_pos : Fin (∑ i : Fin M₀, r_cnt i) → ℝ := fun q =>
        if hi : (ePos.symm q).1.val < L then p_pilot ⟨(ePos.symm q).1.val, hi⟩ else 1
      compiledPairVotingLoopCosted sk labels R a ha_pos ha_le ha_pow p_pilot activeMask hα p_bits (tLeft + 1) voteCounts =
        CostedBatchProtocol.costedBind
          (compiledPairRoundCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits)
          fun roundOut =>
            CostedBatchProtocol.costedBind
              (compiledOffsetCellsCosted (B := 2) M₀ (fun i => max 1 (r_cnt i)) (fun _ => le_max_left 1 _) p_bits)
              fun picks =>
                let roundVote := pairRandSlotVote r_cnt ePos roundOut.voteSign picks
                let nextCounts := pairNextVoteCounts activeMask voteCounts roundVote
                CostedBatchProtocol.costedMap (fun rest => Fin.cons roundVote rest) M₀ 0
                  (compiledPairVotingLoopCosted sk labels R a ha_pos ha_le ha_pow p_pilot
                    activeMask hα p_bits tLeft nextCounts)) ∧
    -- (2) All 5 headline Proposition E.4 bounds hold unconditionally on `compiledPairMainCosted finiteSolovayKitaevInstance`
    (∃ (constC : ℝ) (polyDeg : ℕ) (timeConst : ℝ),
      0 < constC ∧ 0 < timeConst ∧
      ∀ (n M : ℕ) (hM : 2 ≤ M) (P : Fin M → PauliString n)
        (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2),
        let d₀ : ℕ := (pauliCommMatrix P).rank / 2
        let prot := compiledPairMainCosted finiteSolovayKitaevInstance hM P ε δ hε0 hε1 hδ0 hδ1
        (∀ τ : prot.Transcript,
          (prot.transcriptCopies τ : ℝ) ≤
            constC * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)) ∧
        (∀ τ : prot.Transcript, prot.transcriptPeakQubits τ ≤ 2 * n + 2 * M) ∧
        (∀ τ : prot.Transcript, prot.transcriptOracleCalls τ = 0) ∧
        (∀ τ : prot.Transcript,
          (prot.transcriptWork τ : ℝ) ≤
            timeConst * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg) ∧
        ∀ (ρ : MState (QubitVec n)),
          1 - δ ≤ probEvent (prot.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε)) := by
  refine ⟨?_, compiledPairMainCosted_full_spec finiteSolovayKitaevInstance⟩
  intro sk n L labels R a ha_pos ha_le ha_pow p_pilot activeMask α_pulse hα p_bits tLeft voteCounts
    M₀ r_cnt hm₀ ePos P_pos p_pos
  dsimp only [compiledPairVotingLoopCosted, pairRandSlotVote, pairNextVoteCounts]
  exact dite_eq_left hm₀

end PauliExactRealizationProofs

end WUP.PauliTomography

