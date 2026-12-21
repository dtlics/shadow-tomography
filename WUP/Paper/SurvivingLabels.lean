import WUP.PauliTomography.MainCore

/-!
# Proposition E.3 with the denominator from the submitted manuscript

In the large-list branch, only labels surviving the Bell pilot enter the sum
in `eq:pauli-positions`. The empty set of survivors gives a halt with no probes.
The protocol still uses the original deduplicated budget M₀. The counters outside
the mask are bookkeeping for the auxiliary potential in `RoundSpec` and never
affect an allocation.

This supplement specializes the protocol and proof of `prop_pauli_run` in `MainCore`.
It uses the same physical retry tree, synchronized Bell comparisons, sign bound
and majority theorem. It concerns ideal protocols only.
-/

noncomputable section

namespace WUP.PauliTomography.SurvivingLabels

open BigOperators Matrix MeasureTheory Set
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

section Allocation

variable {L M₀ : ℕ} (active : Fin L → Bool) (w : Fin M₀ → ℝ)

/-- The surviving labels as a subset of the padded index type. -/
def survivors (M₀ : ℕ) (active : Fin L → Bool) : Finset (Fin M₀) :=
  Finset.univ.filter fun i => if h : i.val < L then active ⟨i.val,h⟩ else false

/-- Set every inactive weight to zero *before* summing the denominator. -/
def weight (i : Fin M₀) : ℝ :=
  if i ∈ survivors M₀ active then w i else 0

def positions (M₀ : ℕ) (active : Fin L → Bool) (w : Fin M₀ → ℝ) : Fin M₀ → ℕ :=
  pauliPositionCount M₀ (weight active w)

theorem total_weight :
    (∑ i, weight active w i) = ∑ i ∈ survivors M₀ active, w i := by
  simp only [weight, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem positions_eq (i : Fin M₀) :
    positions M₀ active w i =
      if i ∈ survivors M₀ active then
        Nat.ceil ((M₀ : ℝ) * w i / ∑ j ∈ survivors M₀ active, w j)
      else 0 := by
  unfold positions pauliPositionCount
  rw [total_weight]
  by_cases hi : i ∈ survivors M₀ active <;> simp [weight, hi]

theorem allocation (hM : 1 ≤ M₀) (hw : ∀ i, 0 ≤ w i) :
    (∀ i, weight active w i ≤ (positions M₀ active w i : ℝ) *
      (∑ j, weight active w j) / (M₀ : ℝ)) ∧
    ∑ i, positions M₀ active w i ≤ 2 * M₀ := by
  have hn : ∀ i, 0 ≤ weight active w i := by
    intro i
    unfold weight
    split <;> simp [hw]
  by_cases h : 0 < ∑ i, weight active w i
  · exact pauliPositionCount_spec hM _ hn h
  have hz : ∀ i, weight active w i = 0 := fun i =>
    le_antisymm ((Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)).trans
      (not_lt.mp h)) (hn i)
  simp [positions, pauliPositionCount, hz]

/-- Transfer the bound to the larger potential used by the existing majority lemma.
There are still no positions for inactive labels. -/
private lemma allocation_aux (hM : 1 ≤ M₀) (hw : ∀ i, 0 ≤ w i) :
    (∀ (i : Fin M₀) (hi : i.val < L), active ⟨i.val,hi⟩ = true →
      w i ≤ (positions M₀ active w i : ℝ) * (∑ j, w j) / (M₀ : ℝ)) ∧
    ∑ i, positions M₀ active w i ≤ 2 * M₀ := by
  obtain ⟨h,ht⟩ := allocation active w hM hw
  refine ⟨fun i hi ha => ?_, ht⟩
  have hwi : weight active w i = w i := by simp [weight, survivors, hi, ha]
  have hs : ∑ j, weight active w j ≤ ∑ j, w j := by
    refine Finset.sum_le_sum fun j _ => ?_
    unfold weight
    split <;> simp [hw]
  exact hwi.symm.le.trans ((h i).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))

/-- Given the past, a miss contributes all positions of its label. Only the
expected number of missed positions is needed. This contraction is for the
actual surviving weight, without the auxiliary counters used below. -/
theorem contraction {Ω : Type*} [Fintype Ω] (μ : ProbDistribution Ω)
    (hM : 1 ≤ M₀) (hw : ∀ i, 0 ≤ w i) (q : ℝ) (hq : 0 ≤ q)
    (pass : Ω → Fin M₀ → Bool)
    (hmiss : probExpect μ (fun ω => ∑ i : Fin M₀,
        if pass ω i then 0 else (positions M₀ active w i : ℝ)) ≤
        q * ((∑ i, positions M₀ active w i : ℕ) : ℝ)) :
    probExpect μ (fun ω => ∑ i,
      weight active w i * (if pass ω i then q else 1)) ≤
      3 * q * ∑ i, weight active w i := by
  let W := ∑ i, weight active w i
  have hw' : ∀ i, 0 ≤ weight active w i := by
    intro i
    unfold weight
    split <;> simp [hw]
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => hw' i
  have hM' : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM
  obtain ⟨hcost,htotal⟩ := allocation active w hM hw
  have hpt : ∀ ω, (∑ i, weight active w i * (if pass ω i then q else 1)) ≤
      q * W + (W / M₀) * ∑ i, if pass ω i then 0 else (positions M₀ active w i : ℝ) := by
    intro ω
    unfold W
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    cases hp : pass ω i
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      refine (hcost i).trans ?_
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hq (hw' i)))
      exact le_of_eq (by ring)
    · simp [mul_comm]
  refine (probExpect_mono μ hpt).trans ?_
  rw [probExpect_add, probExpect_const, probExpect_smul]
  have ht : ((∑ i, positions M₀ active w i : ℕ) : ℝ) ≤ 2 * (M₀ : ℝ) := by
    exact_mod_cast htotal
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hmiss.trans (mul_le_mul_of_nonneg_left ht hq)) (div_nonneg hW hM'.le))).trans_eq ?_
  change q * W + W / M₀ * (q * (2 * (M₀ : ℝ))) = 3 * q * W
  field_simp
  ring

end Allocation

/-- Adaptive `T`-round weighted-voting loop on `M₀_act` screened labels (`sec_pauli_core.tex:255–298`),
    accumulating `(voted, voteSign)` over `T` rounds of `pauliRoundProto`. -/
def votingLoop {n L : ℕ} (labels : Fin L → PauliString n)
    (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (k : ℕ) (hk : 1 ≤ k) (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool) :
    (tLeft : ℕ) → (voteCounts : Fin (max 2 L) → ℕ) →
      AdaptiveBatchProtocol (QubitVec n) (Fin tLeft → Fin L → Option Bool) 2
  | 0, _ => .halt Fin.elim0
  | tLeft + 1, voteCounts =>
      let M₀ := max 2 L
      let ν := 2 ^ R
      let Q_inv2 : ℝ := (2 : ℝ) ^ (-(2 * (ν : ℤ)))
      let w : Fin M₀ → ℝ := fun i => Q_inv2 ^ (voteCounts i)
      let r_cnt : Fin M₀ → ℕ := fun i =>
        if hi : i.val < L then
          if activeMask ⟨i.val, hi⟩ = true then positions M₀ activeMask w i else 0
        else 0
      let m₀ := ∑ i : Fin M₀, r_cnt i
      if hm₀ : 1 ≤ m₀ then
        let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀ :=
          Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
        let P_pos : Fin m₀ → PauliString n := fun q =>
          let i := (ePos.symm q).1
          if hi : i.val < L then labels ⟨i.val, hi⟩ else pauliId n
        let p_pos : Fin m₀ → ℝ := fun q =>
          let i := (ePos.symm q).1
          if hi : i.val < L then p_pilot ⟨i.val, hi⟩ else 1
        protoBind (pauliRoundProto P_pos R hR a ha_pos ha_le ha_pow hm₀ k hk p_pos) fun roundOut =>
          -- Each active label uses its first position's vote (all positions of label `l` share Bell comparisons)
          let roundVote : Fin L → Option Bool := fun l =>
            if hl : l.val < M₀ then
              let i : Fin M₀ := ⟨l.val, hl⟩
              if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
              else none
            else none
          let nextCounts : Fin M₀ → ℕ := fun i =>
            voteCounts i +
              if (if hi : i.val < L then
                    if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                  else true) then 1 else 0
          protoMap (fun rest => Fin.cons roundVote rest)
            (votingLoop labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask tLeft nextCounts)
      else
        .halt (fun _ _ => none)

lemma votingLoop_succ_pos {n L : ℕ} (labels : Fin L → PauliString n)
    (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (k : ℕ) (hk : 1 ≤ k) (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool)
    (tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ)
    (hm₀ : 1 ≤ ∑ i : Fin (max 2 L),
      if hi : i.val < L then
        if activeMask ⟨i.val, hi⟩ = true then
          positions (max 2 L) activeMask (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))) ^ (voteCounts j)) i
        else 0
      else 0) :
    let M₀ := max 2 L
    let ν := 2 ^ R
    let Q_inv2 : ℝ := (2 : ℝ) ^ (-(2 * (ν : ℤ)))
    let w : Fin M₀ → ℝ := fun i => Q_inv2 ^ (voteCounts i)
    let r_cnt : Fin M₀ → ℕ := fun i =>
      if hi : i.val < L then
        if activeMask ⟨i.val, hi⟩ = true then positions M₀ activeMask w i else 0
      else 0
    let m₀ := ∑ i : Fin M₀, r_cnt i
    let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀ :=
      Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
    let P_pos : Fin m₀ → PauliString n := fun q =>
      let i := (ePos.symm q).1
      if hi : i.val < L then labels ⟨i.val, hi⟩ else pauliId n
    let p_pos : Fin m₀ → ℝ := fun q =>
      let i := (ePos.symm q).1
      if hi : i.val < L then p_pilot ⟨i.val, hi⟩ else 1
    votingLoop labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask (tLeft + 1) voteCounts =
      protoBind (pauliRoundProto P_pos R hR a ha_pos ha_le ha_pow hm₀ k hk p_pos) fun roundOut =>
        let roundVote : Fin L → Option Bool := fun l =>
          if hl : l.val < M₀ then
            let i : Fin M₀ := ⟨l.val, hl⟩
            if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
            else none
          else none
        let nextCounts : Fin M₀ → ℕ := fun i =>
          voteCounts i +
            if (if hi : i.val < L then
                  if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                else true) then 1 else 0
        protoMap (fun rest => Fin.cons roundVote rest)
          (votingLoop labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask tLeft nextCounts) := by
  dsimp only [votingLoop]; exact dite_eq_left hm₀

lemma votingLoop_succ_neg {n L : ℕ} (labels : Fin L → PauliString n)
    (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (k : ℕ) (hk : 1 ≤ k) (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool)
    (tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ)
    (hm₀ : ¬ (1 ≤ ∑ i : Fin (max 2 L),
      if hi : i.val < L then
        if activeMask ⟨i.val, hi⟩ = true then
          positions (max 2 L) activeMask (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))) ^ (voteCounts j)) i
        else 0
      else 0)) :
    votingLoop labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask (tLeft + 1) voteCounts =
      .halt (fun _ _ => none) := by
  dsimp only [votingLoop]; exact dite_eq_right hm₀

/-- **One full ideal Pauli run (`runProto`, Proposition E.3, `sec_pauli_core.tex:14–38, 251–302`):**
    Deduplicates `P : Fin M → PauliString n` (answering `pauliId n` as `1`), runs direct readings
    if `M₀ ≤ a⁻²`, or Bell pilot + `T = 16 J / ν` weighted-voting rounds of `pauliRoundProto`
    if `M₀ > a⁻²`, returning an estimate in `Fin M → ℝ` with batch size `B ≤ 2`. -/
def runProto {n M : ℕ} (_hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1) :
    AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2 :=
  -- Canonical deduplicated non-identity label list `labels : Fin L → PauliString n`
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
  let eL := labelSet.pauliLabelOrder
  let labels : Fin L → PauliString n := fun l => (eL.symm l).1
  let d := (pauliCommMatrix P).rank / 2
  -- Canonical accuracy parameter `a = 2^(-aExp) ≤ min(ε/4, 1/8)` (so `a > ε/16` and `a⁻¹^2 ≥ 64`)
  let eps_eff := min ε (1 / 2)
  have heps0 : 0 < eps_eff := lt_min hε0 (by norm_num)
  have heps1 : eps_eff < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ max 2 L by omega) d heps0 heps1)
  let M₀ := max 2 L
  let a := prm.a
  let J := prm.J
  let R := prm.hExp
  let ν := prm.ν
  let T := 16 * J / ν
  let mapBack : (Fin L → ℝ) → (Fin M → ℝ) := fun est i =>
    if hId : P i = pauliId n then 1
    else
      have hmem : P i ∈ labelSet := Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩
      est (eL ⟨P i, hmem⟩)
  if hsmall : (M₀ : ℝ) ≤ a⁻¹ ^ 2 then
    -- Direct single-copy Pauli measurement branch (`B = 1 ≤ 2`)
    let K_dir := max 1 (Nat.ceil (40 * (J : ℝ) / a ^ 2))
    protoMap (fun res : Fin L → Fin K_dir → Qubit =>
      mapBack fun l => (K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, if res l s' = 0 then (1 : ℝ) else -1)
      (protoSeq L fun l => protoRepeat K_dir (pauliDirectStep (labels l)))
  else
    -- Large-list branch (`M₀ > a⁻² ≥ 64` → `4 ≤ n` automatically)
    if hcond : 4 ≤ n ∧ 2 ≤ R then
      let k := (pauli_countsketch_width_le_two_n hcond.1).choose_spec.choose
      have hk : 1 ≤ k := (pauli_countsketch_width_le_two_n hcond.1).choose_spec.choose_spec.2.1
      have ha_pos : 0 < a := prm.ha_pos
      have ha_le : a ≤ 1 / 8 := le_trans prm.ha_le (by linarith [min_le_right ε (1 / 2 : ℝ)])
      have ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
      let V_J := pauliV a J
      protoBind (protoRepeat V_J (bellPilotStep n)) fun pilotOuts =>
        let p_pilot : Fin L → ℝ := fun l =>
          (V_J : ℝ)⁻¹ * ∑ s' : Fin V_J, bellPauliSign (labels l) (pilotOuts s') / 4
        let activeMask : Fin L → Bool := fun l => decide (2 * a ^ 2 ≤ p_pilot l)
        protoMap (fun roundVotes : Fin T → Fin L → Option Bool =>
          mapBack fun l =>
            if activeMask l = false then 0
            else
              let posVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card
              let negVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card
              let sgn : ℝ := if negVotes ≤ posVotes then 1 else -1
              sgn * (a * (Int.floor (2 * Real.sqrt (p_pilot l) / a) : ℝ)))
          (votingLoop labels R hcond.2 a ha_pos ha_le ha_pow k hk p_pilot activeMask T (fun _ : Fin (max 2 L) => 0))
    else
      .halt (fun _ => 0)

set_option maxHeartbeats 4200000 in
/-- **Proposition E.3 (`prop:pauli-run`, `sec_pauli_core.tex:251–302`):**
    For the ideal protocol `runProto` we obtain
    1. A deterministic copy bound `≤ C_run * ε⁻¹^4 * J * paperLog (2 + d)` (for universal `C_run > 0`),
    2. Failure probability `≤ 4 * 2^(-8 J)` for simultaneous estimation on any state. -/
theorem prop_surviving_run :
    ∃ (C_run : ℝ), 0 < C_run ∧
    ∀ {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
      {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1),
      let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
      let L := labelSet.card
      let d := (pauliCommMatrix P).rank / 2
      let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ max 2 L by omega) d
        (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
      let prot := runProto hM P ε hε0 hε1
      -- (1) Deterministic copy bound along every transcript
      (∀ τ : AdaptiveBatchProtocol.Transcript prot,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d : ℝ))) ∧
      -- (2) Single-run failure probability `≤ 4 * 2^(-8 J)` on every state `ρ`.
      ∀ (ρ : MState (QubitVec n)),
        probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))|) ≤
          4 * (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) := by
  let C_V : ℝ := 8192 / pauliC1 ^ 2
  let C_N : ℝ := 2 ^ 55 * pauliLambda
  let C_run : ℝ := (max 80 (2 * C_V + 176 * C_N)) * 65536 * 68
  have hCrun_pos : 0 < C_run := by
    have h1 : 0 < pauliLambda := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have h2 : 0 < pauliC1 := pauliC1_pos
    have h3 : (0 : ℝ) < max 80 (2 * C_V + 176 * C_N) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    dsimp only [C_run]; positivity
  obtain ⟨C₀,hC₀,hdirect⟩ := prop_pauli_run
  refine ⟨max C₀ C_run, hC₀.trans_le (le_max_left _ _), ?_⟩
  intro n M hM P ε hε0 hε1 labelSet L d prm prot
  have hM0_ge2 : 2 ≤ max 2 L := by omega
  have heps0 : 0 < min ε (1 / 2) := lt_min hε0 (by norm_num)
  have heps1 : min ε (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let M₀ := max 2 L
  let eL := labelSet.pauliLabelOrder
  let labels : Fin L → PauliString n := fun l => (eL.symm l).1
  have hlabels_inj : Function.Injective labels := fun l₁ l₂ h => eL.symm.injective (Subtype.ext h)
  have hlabels_ne_id : ∀ l : Fin L, labels l ≠ pauliId n := fun l => (Finset.mem_erase.mp (eL.symm l).2).1
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_le_eps : prm.a ≤ min ε (1 / 2) / 4 := prm.ha_le
  have ha_le8 : prm.a ≤ 1 / 8 := le_trans ha_le_eps (by linarith [min_le_right ε (1 / 2 : ℝ)])
  have ha_ge_eps16 : ε / 16 ≤ prm.a := by
    have h1 : min ε (1 / 2) / 8 < prm.a := prm.ha_ge
    rcases le_total ε (1 / 2) with h | h
    · have hm := min_eq_left h; linarith
    · have hm := min_eq_right h; linarith
  have ha_pow : ∃ e : ℕ, prm.a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
  have hpb := pauliParams_bounds ha_pos ha_le8 ha_pow
  have hJ_ge1 : 1 ≤ prm.J := by rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have hMJ : 2 * M₀ + 2 ≤ 2 ^ prm.J := by
    have h1 := prm.hJ_ge
    have h2 : Real.logb 2 (2 * (M₀ : ℝ) + 2) ≤ (prm.J : ℝ) := by simpa [prm.hM₀_eq, M₀] using h1
    have h3 : 2 * (M₀ : ℝ) + 2 ≤ (2 : ℝ) ^ (prm.J : ℝ) := by
      have := (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp h2; exact this
    rw [Real.rpow_natCast] at h3; exact_mod_cast h3
  have hpow_z : (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) = (2 : ℝ) ^ (-(8 * (prm.J : ℝ))) := by
    rw [← Real.rpow_intCast]; congr 1; push_cast; ring
  have hlog_ge1 : 1 ≤ paperLog (2 + (d : ℝ)) := by
    unfold paperLog; exact le_max_left 1 _
  have hlog2_le : 64 + 4 * Real.logb 2 (2 + (d : ℝ)) ≤ 68 * paperLog (2 + (d : ℝ)) := by
    have hlb : Real.logb 2 (2 + (d : ℝ)) ≤ paperLog (2 + (d : ℝ)) := by
      unfold paperLog; exact le_max_right 1 _
    linarith
  -- Split on small-list (`M₀ ≤ a⁻²`) vs large-list (`M₀ > a⁻²`) branch.
  by_cases hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2
  · -- The direct branch does not involve any allocation.
    have heq : prot = pauliRunProto hM P ε hε0 hε1 := by
      dsimp only [prot, runProto, pauliRunProto]
      refine Eq.trans (dite_eq_left hsmall) ?_
      symm
      exact dite_eq_left hsmall
    have hd := hdirect hM P hε0 hε1
    rw [heq]
    refine ⟨fun τ => (hd.1 τ).trans ?_, hd.2⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (Nat.cast_nonneg _)) (zero_le_one.trans hlog_ge1)
  · -- Large list (`M₀ > a⁻² ≥ 64` → `4 ≤ n`, `16 ≤ J`, `H ≤ J`, `ν ∣ J`.)
    push Not at hsmall
    have ha_inv_sq64 : (64 : ℝ) ≤ prm.a⁻¹ ^ 2 := by
      have h8 : (8 : ℝ) ≤ prm.a⁻¹ := by rw [le_inv_comm₀ (by norm_num) ha_pos]; simpa [one_div] using ha_le8
      nlinarith
    have hM0_gt64 : 64 < M₀ := by exact_mod_cast (lt_of_le_of_lt ha_inv_sq64 hsmall)
    have hscr_all := fun ρ => pauli_pilot_screening ρ (fun _ => 1) P labels hlabels_inj hlabels_ne_id
      ⟨prm.jExp, prm.hjExp_pos, prm.hJ_eq⟩ hMJ heps0 (min_le_right _ _) ha_pos ha_le_eps
      pauliEta0_pos pauliEta0_le pauliC1_pos pauliC1_le (le_max_left 1 _)
      (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _)))
      (le_max_left 1 _) (hpb.2.2.2.2.2.2 prm.J hJ_ge1).1
    -- Extract deterministic `4 ≤ n`, `M₀ < 4^n`, `2^(-n) < a`, `16 ≤ J` using any dummy state (pure `|0^n⟩`).
    have hlarge : M₀ < 4 ^ n ∧ 4 ≤ n ∧ (2 : ℝ) ^ (-(n : ℝ)) < prm.a ∧ 16 ≤ prm.J :=
      (hscr_all (MState.pure (ketZeroAll n))).2.1 hsmall
    obtain ⟨hM₀_lt, hn4, ha_gt_2n, hJ16⟩ := hlarge
    have h2d_le_M0 : 2 * d ≤ max 2 L := by
      have hrank_eq := pauliCommMatrix_rank_spec P
      obtain ⟨d', hd'_eq, hd'_le⟩ := hrank_eq
      have hd_eq : d = d' := by dsimp only [d]; omega
      have hlab_rank : (pauliCommMatrix labels).rank = (pauliCommMatrix P).rank := by
        refine le_antisymm (pauliCommMatrix_labels_rank_le P labels fun l => by
          have := (Finset.mem_erase.mp (eL.symm l).2).2
          rcases Finset.mem_image.mp this with ⟨i, _, hi⟩; exact ⟨i, hi.symm⟩) ?_
        -- Every non-identity `P i` is in `labels`, and `pauliId` gives zero rows/cols.
        let B_mat : Matrix (Fin M) (Fin L) (ZMod 2) := Matrix.of fun i l =>
          if hId : P i = pauliId n then 0 else if labels l = P i then 1 else 0
        have hfac : pauliCommMatrix P = B_mat * (pauliCommMatrix labels * B_matᵀ) := by
          ext i₁ i₂
          simp only [Matrix.mul_apply, Matrix.transpose_apply, B_mat, Matrix.of_apply]
          by_cases h1 : P i₁ = pauliId n
          · simp [h1, pauliCommMatrix, pauliSymplectic_pauliId_left]
          · have hm1 : P i₁ ∈ labelSet := Finset.mem_erase.mpr ⟨h1, Finset.mem_image_of_mem P (Finset.mem_univ i₁)⟩
            let l₁ := eL ⟨P i₁, hm1⟩
            rw [Finset.sum_eq_single l₁]
            · simp only [dite_eq_right h1, show labels l₁ = P i₁ by simp [labels, l₁, eL], ↓reduceIte, one_mul]
              by_cases h2 : P i₂ = pauliId n
              · simp [h2, pauliCommMatrix, pauliSymplectic, pauliId, pauli1Symplectic, pauli1X, pauli1Z]
              · have hm2 : P i₂ ∈ labelSet := Finset.mem_erase.mpr ⟨h2, Finset.mem_image_of_mem P (Finset.mem_univ i₂)⟩
                let l₂ := eL ⟨P i₂, hm2⟩
                rw [Finset.sum_eq_single l₂]
                · simp [h2, pauliCommMatrix, show labels l₁ = P i₁ by simp [labels, l₁, eL],
                    show labels l₂ = P i₂ by simp [labels, l₂, eL]]
                · intro l' _ hne
                  have hne_p : labels l' ≠ P i₂ := fun heq => hne (hlabels_inj (heq.trans (by simp [labels, l₂, eL])))
                  simp [h2, hne_p]
                · intro hm; exact False.elim (hm (Finset.mem_univ _))
            · intro l' _ hne
              have hne_p : labels l' ≠ P i₁ := fun heq => hne (hlabels_inj (heq.trans (by simp [labels, l₁, eL])))
              simp [h1, hne_p]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
        rw [hfac]
        exact (Matrix.rank_mul_le_right B_mat _).trans (Matrix.rank_mul_le_left _ B_matᵀ)
      have hlab_spec := pauliCommMatrix_rank_spec labels
      rcases hlab_spec with ⟨dL, hdL_eq, hdL_le⟩
      have : 2 * d = 2 * dL := by rw [hd_eq, ← hd'_eq, ← hlab_rank, hdL_eq]
      have : 2 * d ≤ L := by omega
      omega
    have hrank_div := pairNoCapParams_rank_div prm h2d_le_M0
    have hν_ge4 : 4 ≤ prm.ν := hrank_div.2.1
    have hR2 : 2 ≤ prm.hExp := prm.hhExp_ge2
    have hcond : 4 ≤ n ∧ 2 ≤ prm.hExp := ⟨hn4, hR2⟩
    have hdiv_ν : prm.ν ∣ prm.J := (hrank_div.2.2 (by simpa [prm.hM₀_eq, M₀] using hM0_gt64)).2.2
    have hH_le_J : prm.H ≤ prm.J := (hrank_div.2.2 (by simpa [prm.hM₀_eq, M₀] using hM0_gt64)).2.1
    let T := 16 * prm.J / prm.ν
    have hνT : prm.ν * T = 16 * prm.J := Nat.mul_div_cancel' (dvd_mul_of_dvd_right hdiv_ν 16)
    have h4T : 4 ∣ T := by
      rcases hdiv_ν with ⟨q, hq⟩
      have hT_eq : T = 16 * q := by
        dsimp only [T]; rw [hq, ← mul_assoc, mul_comm 16 prm.ν, mul_assoc]
        exact Nat.mul_div_cancel_left _ (by omega)
      rw [hT_eq]; exact ⟨4 * q, by ring⟩
    have hH_eq_ν2 : prm.H = (2 ^ prm.hExp) ^ 2 := by
      rw [prm.hH_eq, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hν_eq : prm.ν = 2 ^ prm.hExp := prm.hν_eq
    have hH_lt : (prm.H : ℝ) < 4 * max (16 : ℝ) (Real.logb 2 (1 + (d : ℝ))) := by
      have hmin := prm.hH_min (prm.hExp - 1) (by omega)
      have hpow : (prm.H : ℝ) = 4 * ((4 ^ (prm.hExp - 1) : ℕ) : ℝ) := by
        rw [prm.hH_eq]
        have h1 : 4 ^ prm.hExp = 4 * 4 ^ (prm.hExp - 1) := by
          conv_lhs => rw [show prm.hExp = (prm.hExp - 1) + 1 by omega, pow_succ, mul_comm]
        rw [h1]; push_cast; rfl
      linarith
    have h2H : (1 + (d : ℝ)) ≤ (2 : ℝ) ^ ((2 ^ prm.hExp) ^ 2) := by
      rw [← hH_eq_ν2]
      have h2 : Real.logb 2 (1 + (d : ℝ)) ≤ (prm.H : ℝ) := le_trans (le_max_right _ _) prm.hH_ge
      have h3 := (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp h2
      rwa [Real.rpow_natCast] at h3
    have hH_le_4n : (2 ^ prm.hExp) ^ 2 ≤ 4 * max 16 n := by
      rw [← hH_eq_ν2]
      have hd_le_n : d ≤ n := by
        obtain ⟨d', hd'_eq, hd'_le⟩ := pauliCommMatrix_rank_spec P
        have : d = d' := by dsimp only [d]; omega
        omega
      have hlog_le_n : Real.logb 2 (1 + (d : ℝ)) ≤ (n : ℝ) := by
        have h1 : 1 + (d : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
          rw [Real.rpow_natCast]
          have hnat : 1 + d ≤ 2 ^ n := by
            have := Nat.lt_two_pow_self (n := n); omega
          exact_mod_cast hnat
        exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr h1
      have : (prm.H : ℝ) < 4 * (max 16 n : ℝ) := by
        calc (prm.H : ℝ) < 4 * max 16 (Real.logb 2 (1 + (d : ℝ))) := hH_lt
          _ ≤ 4 * max 16 (n : ℝ) := mul_le_mul_of_nonneg_left (max_le_max_left 16 hlog_le_n) (by norm_num)
          _ = 4 * (max 16 n : ℝ) := by rfl
      exact_mod_cast this.le
    have hν2_bd : ((prm.ν ^ 2 : ℕ) : ℝ) ≤ 64 + 4 * Real.logb 2 (2 + (d : ℝ)) := by
      rw [hν_eq, ← hH_eq_ν2]
      have hlog_mono : Real.logb 2 (1 + (d : ℝ)) ≤ Real.logb 2 (2 + (d : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      have hmax : max 16 (Real.logb 2 (1 + (d : ℝ))) ≤ 16 + Real.logb 2 (2 + (d : ℝ)) := by
        refine max_le (by linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) d] : (1 : ℝ) ≤ 2 + (d : ℝ))]) (by linarith)
      linarith
    have hrank_P : (pauliCommMatrix P).rank = 2 * d := by
      obtain ⟨d', hd', _⟩ := pauliCommMatrix_rank_spec P
      dsimp only [d]; omega
    let k_cs := (pauli_countsketch_width_le_two_n hn4).choose_spec.choose
    have hk_cs_spec := (pauli_countsketch_width_le_two_n hn4).choose_spec.choose_spec
    have hk1 : 1 ≤ k_cs := hk_cs_spec.2.1
    have hn_lt_8k : (n : ℝ) < 8 * (k_cs : ℝ) := by linarith [hk_cs_spec.2.2.1]
    -- Copies used by `votingLoop` are `≤ tLeft * 11 * pauliN prm.a * prm.ν ^ 3`
    have hloop_copies : ∀ (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool) (tLeft : ℕ) (vc : Fin M₀ → ℕ)
        (τ : AdaptiveBatchProtocol.Transcript (votingLoop labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc)),
        AdaptiveBatchProtocol.transcriptCopies τ ≤ tLeft * (11 * pauliN prm.a * prm.ν ^ 3) := by
      intro p_pilot activeMask tLeft; induction tLeft with
      | zero => intro _ _; simp [votingLoop, AdaptiveBatchProtocol.transcriptCopies]
      | succ tLeft ih =>
        intro vc
        by_cases hm₀ : 1 ≤ ∑ i : Fin M₀, if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
            positions M₀ activeMask (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0
        · refine transcriptCopies_le_nat_of_proto_eq
            (votingLoop_succ_pos labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc hm₀)
            _ fun τ => ?_
          refine (protoBind_transcriptCopies_le (C₁ := 11 * pauliN prm.a * prm.ν ^ 3)
            (C₂ := tLeft * (11 * pauliN prm.a * prm.ν ^ 3)) _ _ (fun τr => ?_) (fun _ τrest => by
            rw [protoMap_transcriptCopies]; exact ih _ _) τ).trans_eq (by ring)
          have hw_nn : ∀ i : Fin M₀, 0 ≤ ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc i :=
            fun _ => by positivity
          have hpc_spec := allocation_aux activeMask
            (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) (show 1 ≤ M₀ by omega) hw_nn
          have hm₀_le : (∑ i : Fin M₀, if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
              positions M₀ activeMask (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0) ≤ 2 * M₀ :=
            (Finset.sum_le_sum fun i _ => by split_ifs <;> omega).trans hpc_spec.2
          let r_cnt : Fin M₀ → ℕ := fun i =>
            if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
              positions M₀ activeMask (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0
          let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin (∑ i : Fin M₀, r_cnt i) :=
            Fintype.pauliRowsOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
          have hrt := (lem_retry_tree hn4 hM hm₀ hR2 P hrank_P
            (fun q => let i := (ePos.symm q).1; if hi : i.val < L then labels ⟨i.val, hi⟩ else pauliId n)
            (fun q => by
              dsimp only; split_ifs with hi
              · have := (Finset.mem_erase.mp (eL.symm ⟨_, hi⟩).2).2
                rcases Finset.mem_image.mp this with ⟨j, _, hj⟩; exact ⟨j, hj.symm⟩
              · exfalso; have := (ePos.symm q).2.isLt; simp [r_cnt, hi] at this)
            prm.a ha_pos ha_le8 ha_pow M₀ hM₀_lt hm₀_le ha_gt_2n h2H hH_le_4n k_cs hk1 hn_lt_8k _).1 τr
          simpa [hν_eq] using hrt
        · refine transcriptCopies_le_nat_of_proto_eq
            (votingLoop_succ_neg labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc hm₀)
            _ fun _ => by simp [AdaptiveBatchProtocol.transcriptCopies]
    have hprot2 : prot = protoBind (protoRepeat (pauliV prm.a prm.J) (bellPilotStep n)) fun pilotOuts =>
        let p_pilot : Fin L → ℝ := fun l =>
          (pauliV prm.a prm.J : ℝ)⁻¹ * ∑ s' : Fin (pauliV prm.a prm.J), bellPauliSign (labels l) (pilotOuts s') / 4
        let activeMask : Fin L → Bool := fun l => decide (2 * prm.a ^ 2 ≤ p_pilot l)
        protoMap (fun roundVotes : Fin T → Fin L → Option Bool =>
          fun i : Fin M =>
            if hId : P i = pauliId n then (1 : ℝ)
            else
              let l := eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩
              if activeMask l = false then 0
              else
                let posVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card
                let negVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card
                let sgn : ℝ := if negVotes ≤ posVotes then 1 else -1
                sgn * (prm.a * (Int.floor (2 * Real.sqrt (p_pilot l) / prm.a) : ℝ)))
          (votingLoop labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask T (fun _ : Fin M₀ => 0)) := by
      dsimp only [prot, runProto]
      rw [dite_eq_right (not_le.mpr hsmall), dite_eq_left hcond]
    refine ⟨?_, ?_⟩
    · -- (1) Copy bound `≤ C_run * ε⁻¹^4 * J * paperLog(2 + d)`
      refine transcriptCopies_le_of_proto_eq hprot2 _ fun τ => ?_
      have htot := protoBind_transcriptCopies_le (C₁ := pauliV prm.a prm.J * 2)
        (C₂ := T * (11 * pauliN prm.a * prm.ν ^ 3)) _ _ (fun τp =>
        (protoRepeat_copies_le (pauliV prm.a prm.J) (bellPilotStep n) (C := 2)
          (fun τb => (twoCopyStep_copies _ τb).le) τp))
        (fun pilotOuts τl => by rw [protoMap_transcriptCopies]; exact hloop_copies _ _ T (fun _ => 0) _) τ
      have hcap_le : ((pauliV prm.a prm.J * 2 + T * (11 * pauliN prm.a * prm.ν ^ 3) : ℕ) : ℝ) ≤
          pauliRunCopyCap M₀ prm.J prm.ν T (pauliN prm.a) (pauliV prm.a prm.J) prm.a := by
        unfold pauliRunCopyCap; rw [ite_eq_right (not_le.mpr hsmall)]; push_cast; ring_nf; exact le_rfl
      have hdummy : RoundSpec Unit M₀ prm.J prm.ν T :=
        { μ := ProbDistribution.constant ()
          voted := fun _ _ _ => true
          wrongVote := fun _ _ _ => false
          hwrong_implies_voted := fun _ _ _ h => by simp at h
          hweight_step := fun t => by
            simp only [probExpect, Fintype.sum_unique, probConst_self, one_mul, and_true]
            have hcard : (Finset.univ.filter fun s : Fin T => s.val < t.val + 1).card =
                (Finset.univ.filter fun s : Fin T => s.val < t.val).card + 1 := by
              have hsub : (Finset.univ.filter fun s : Fin T => s.val < t.val + 1) =
                  insert t (Finset.univ.filter fun s : Fin T => s.val < t.val) := by
                ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
                constructor
                · intro h; by_cases heq : s.val = t.val
                  · left; exact Fin.ext heq
                  · right; omega
                · rintro (rfl | h) <;> omega
              rw [hsub, Finset.card_insert_of_notMem (by simp)]
            rw [hcard]
            simp only [pow_succ', ← Finset.mul_sum]
            have hnn : 0 ≤ (2 : ℝ) ^ (-(2 * (prm.ν : ℤ))) *
                ∑ i : Fin M₀, ((2 : ℝ) ^ (-(2 * (prm.ν : ℤ)))) ^ (Finset.univ.filter fun s : Fin T => s.val < t.val).card :=
              mul_nonneg (zpow_nonneg (by norm_num) _)
                (Finset.sum_nonneg fun _ _ => pow_nonneg (zpow_nonneg (by norm_num) _) _)
            linarith
          hwrong_subset := fun _ S hS => by
            have hpos : 0 < T / 4 := by
              have : 4 ≤ T := by
                have h1 : prm.ν * T = 16 * prm.J := hνT
                have h2 : prm.ν ≤ prm.J := by
                  have hν2 : prm.ν ≤ prm.H := by rw [hH_eq_ν2, ← hν_eq]; exact Nat.le_self_pow (by norm_num) _
                  omega
                nlinarith
              omega
            have hne : S.Nonempty := Finset.card_pos.mp (by omega)
            rcases hne with ⟨t₀, ht₀⟩
            have h0 : probEvent (ProbDistribution.constant ()) (fun _ : Unit => ∀ t ∈ S, false = true) = 0 := by
              unfold probEvent
              rw [Finset.filter_eq_empty_iff.mpr (fun _ _ h => by simpa using h t₀ ht₀), Finset.sum_empty]
            rw [h0]; positivity }
      have hcap_bd := (prop_pauli_run_of_round (show 1 ≤ M₀ by omega) hJ_ge1 hν_ge4 hMJ hνT h4T hdummy).2.2.2
        (pauliN prm.a) (pauliV prm.a prm.J) (ε / 2) prm.a C_N C_V d (by linarith) (by linarith)
        (by dsimp only [C_N]; have hLam : (0 : ℝ) < pauliLambda := lt_of_lt_of_le (by positivity) (le_max_right (feedbackGeneralLambda 8 1 2 pauliCHol) ((2 : ℝ) ^ 36)); positivity)
        (by dsimp only [C_V]; have := pauliC1_pos; positivity)
        hpb.2.2.2.2.2.1 (hpb.2.2.2.2.2.2 prm.J hJ_ge1).2 hν2_bd
      have htot_r : (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          ((pauliV prm.a prm.J * 2 + T * (11 * pauliN prm.a * prm.ν ^ 3) : ℕ) : ℝ) := by exact_mod_cast htot
      have hfin_le : (max 40 (2 * C_V + 176 * C_N)) * 4096 * (ε / 2)⁻¹ ^ 4 * (prm.J : ℝ) *
            (64 + 4 * Real.logb 2 (2 + (d : ℝ))) ≤
          C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d : ℝ)) := by
        have h1 : (ε / 2)⁻¹ ^ 4 = 16 * ε⁻¹ ^ 4 := by rw [inv_div, div_pow, div_eq_mul_inv, inv_pow]; ring
        have h2 : max 40 (2 * C_V + 176 * C_N) ≤ max 80 (2 * C_V + 176 * C_N) := max_le_max_right _ (by norm_num)
        rw [h1]
        have hnn1 : 0 ≤ 4096 * (16 * ε⁻¹ ^ 4) * (prm.J : ℝ) := by positivity
        have hnn2 : 0 ≤ 64 + 4 * Real.logb 2 (2 + (d : ℝ)) := by
          have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) d] : (1 : ℝ) ≤ 2 + (d : ℝ))
          linarith
        have hmax80 : 0 ≤ max 80 (2 * C_V + 176 * C_N) := le_trans (by norm_num) (le_max_left _ _)
        have hA : max 40 (2 * C_V + 176 * C_N) * (4096 * (16 * ε⁻¹ ^ 4) * (prm.J : ℝ)) ≤
            max 80 (2 * C_V + 176 * C_N) * (4096 * (16 * ε⁻¹ ^ 4) * (prm.J : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 hnn1
        have hB := mul_le_mul hA hlog2_le hnn2 (mul_nonneg hmax80 hnn1)
        calc (max 40 (2 * C_V + 176 * C_N)) * 4096 * (16 * ε⁻¹ ^ 4) * (prm.J : ℝ) *
              (64 + 4 * Real.logb 2 (2 + (d : ℝ)))
            = (max 40 (2 * C_V + 176 * C_N) * (4096 * (16 * ε⁻¹ ^ 4) * (prm.J : ℝ))) *
              (64 + 4 * Real.logb 2 (2 + (d : ℝ))) := by ring
          _ ≤ (max 80 (2 * C_V + 176 * C_N) * (4096 * (16 * ε⁻¹ ^ 4) * (prm.J : ℝ))) *
              (68 * paperLog (2 + (d : ℝ))) := hB
          _ = C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d : ℝ)) := by dsimp only [C_run]; ring
      refine (htot_r.trans (hcap_le.trans (hcap_bd.trans hfin_le))).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (Nat.cast_nonneg _)) (zero_le_one.trans hlog_ge1)
    · -- (2) Single-run failure probability `≤ 4 * 2^(-8 J)` via `pauli_pilot_screening` + `prop_pauli_run_of_round`.
      intro ρ
      have hscr := hscr_all ρ
      rw [probEvent_eq_of_proto_eq hprot2 (AdaptiveBatchProtocol.iidSupply ρ)
        (fun out => ∃ i : Fin M, ε < |out i - ρ.exp_val (pauliHerm (P i))|),
        protoBind_probEvent_out (E := fun out : Fin M → ℝ => ∃ i : Fin M, ε < |out i - ρ.exp_val (pauliHerm (P i))|)]
      have hpilot_ok_bound : ∀ pilotOuts : Fin (pauliV prm.a prm.J) → (Fin n → Qubit × Qubit),
          let p_pilot : Fin L → ℝ := fun l =>
            (pauliV prm.a prm.J : ℝ)⁻¹ * ∑ s' : Fin (pauliV prm.a prm.J), bellPauliSign (labels l) (pilotOuts s') / 4
          let activeMask : Fin L → Bool := fun l => decide (2 * prm.a ^ 2 ≤ p_pilot l)
          (∀ l : Fin L, |p_pilot l - (ρ.exp_val (singleTestOp (labels l))) ^ 2| ≤ pauliEta0 * prm.a ^ 2) →
          probEvent (AdaptiveBatchProtocol.transcriptLaw (protoMap (fun (roundVotes : Fin T → Fin L → Option Bool) (i : Fin M) =>
                if hId : P i = pauliId n then (1 : ℝ)
                else
                  let l := eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩
                  if activeMask l = false then 0
                  else
                    let posVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card
                    let negVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card
                    let sgn : ℝ := if negVotes ≤ posVotes then 1 else -1
                    sgn * (prm.a * (Int.floor (2 * Real.sqrt (p_pilot l) / prm.a) : ℝ)))
              (votingLoop labels prm.hExp hR2
                prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask T (fun _ : Fin M₀ => 0)))
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ₂ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ₂ i - ρ.exp_val (pauliHerm (P i))|) ≤
          (2 : ℝ) ^ (-(8 * (prm.J : ℝ))) := by
        intro pilotOuts p_pilot activeMask hpil_ok
        let loopP := votingLoop labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask T (fun _ : Fin M₀ => 0)
        rw [protoMap_probEvent_out (E := fun out : Fin M → ℝ => ∃ i : Fin M, ε < |out i - ρ.exp_val (pauliHerm (P i))|)]
        let bLab : Fin L → ℝ := fun l => ρ.exp_val (singleTestOp (labels l))
        let votedFn : AdaptiveBatchProtocol.Transcript loopP → Fin T → Fin M₀ → Bool := fun τ t' i =>
          if hi : i.val < L then
            if activeMask ⟨i.val, hi⟩ = true then (AdaptiveBatchProtocol.transcriptOut τ t' ⟨i.val, hi⟩).isSome
            else true
          else true
        let wrongFn : AdaptiveBatchProtocol.Transcript loopP → Fin T → Fin M₀ → Bool := fun τ t' i =>
          if hi : i.val < L then
            if activeMask ⟨i.val, hi⟩ = true then
              decide (AdaptiveBatchProtocol.transcriptOut τ t' ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0)))
            else false
          else false
        -- Direct weight-contraction induction on `tLeft` and `k_r` (`0 ≤ k_r < tLeft`).
        have hweight_ind : ∀ (tLeft : ℕ) (vc : Fin M₀ → ℕ) (k_r : ℕ) (_hkr : k_r < tLeft),
            probExpect (AdaptiveBatchProtocol.transcriptLaw
                (votingLoop labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc)
                (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ => ∑ i : Fin M₀, ((2 : ℝ) ^ (-(2 * (prm.ν : ℤ)))) ^ (vc i +
                (Finset.univ.filter fun s : Fin tLeft => s.val < k_r + 1 ∧
                  (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                    (AdaptiveBatchProtocol.transcriptOut τ s ⟨i.val, hi⟩).isSome else true else true) = true).card)) ≤
            3 * (2 : ℝ) ^ (-(2 * (prm.ν : ℤ))) * probExpect (AdaptiveBatchProtocol.transcriptLaw
                (votingLoop labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc)
                (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ => ∑ i : Fin M₀, ((2 : ℝ) ^ (-(2 * (prm.ν : ℤ)))) ^ (vc i +
                (Finset.univ.filter fun s : Fin tLeft => s.val < k_r ∧
                  (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                    (AdaptiveBatchProtocol.transcriptOut τ s ⟨i.val, hi⟩).isSome else true else true) = true).card)) := by
          intro tLeft; induction tLeft with
          | zero => intro _ _ hkr; omega
          | succ tLeft ih =>
            intro vc k_r hkr
            let Q_inv2 : ℝ := (2 : ℝ) ^ (-(2 * (prm.ν : ℤ)))
            have hQ2_pos : 0 < Q_inv2 := by positivity
            have hQ2_eq : (2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ))) = Q_inv2 := by simp [Q_inv2, hν_eq]
            set wVec : Fin M₀ → ℝ := fun i => Q_inv2 ^ vc i
            set W_sum : ℝ := ∑ i : Fin M₀, wVec i
            have hw_nn : ∀ i : Fin M₀, 0 ≤ wVec i := fun _ => pow_nonneg hQ2_pos.le _
            have hW_pos : 0 < W_sum := by
              have h0 : (⟨0, by omega⟩ : Fin M₀) ∈ (Finset.univ : Finset (Fin M₀)) := Finset.mem_univ _
              exact lt_of_lt_of_le (pow_pos hQ2_pos (vc ⟨0, by omega⟩))
                (Finset.single_le_sum (fun j _ => hw_nn j) h0)
            have hpc := allocation_aux activeMask wVec (show 1 ≤ M₀ by omega) hw_nn
            have hpc_pos : ∀ (i : Fin M₀) (hi : i.val < L), activeMask ⟨i.val,hi⟩ = true →
                1 ≤ positions M₀ activeMask wVec i := fun i hi ha => by
              have hi := hpc.1 i hi ha
              have hw_pos : 0 < wVec i := pow_pos hQ2_pos (vc i)
              by_contra h0; have hz : positions M₀ activeMask wVec i = 0 := by omega
              rw [hz] at hi; simp at hi; linarith
            by_cases hk0 : k_r = 0
            · subst hk0
              by_cases hm₀ : 1 ≤ ∑ i : Fin M₀, if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                  positions M₀ activeMask (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0
              · let r_cnt : Fin M₀ → ℕ := fun i =>
                  if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                    positions M₀ activeMask (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0
                let m₀ : ℕ := ∑ i : Fin M₀, r_cnt i
                let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀ :=
                  Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
                let P_round : Fin m₀ → PauliString n := fun q =>
                  let i := (ePos.symm q).1
                  if hi : i.val < L then labels ⟨i.val, hi⟩ else pauliId n
                let p_round : Fin m₀ → ℝ := fun q =>
                  let i := (ePos.symm q).1
                  if hi : i.val < L then p_pilot ⟨i.val, hi⟩ else 1
                have hlp_eq := votingLoop_succ_pos labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc hm₀
                rw [probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                    probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 0 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card))]
                have hm₀_le : m₀ ≤ 2 * M₀ := by
                  have hw_eq : (fun j : Fin M₀ => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) = wVec :=
                    funext fun j => by dsimp only [wVec]; rw [hQ2_eq]
                  dsimp only [m₀, r_cnt]
                  rw [hw_eq]
                  exact (Finset.sum_le_sum fun i _ => by split_ifs <;> omega).trans hpc.2
                have hRHS_eq : probExpect (AdaptiveBatchProtocol.transcriptLaw
                      (protoBind (pauliRoundProto P_round prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow hm₀ k_cs hk1 p_round)
                        fun o =>
                          let roundVote : Fin L → Option Bool := fun l =>
                            if hl : l.val < M₀ then
                              let i : Fin M₀ := ⟨l.val, hl⟩
                              if hr : 0 < r_cnt i then o.voteSign (ePos ⟨i, ⟨0, hr⟩⟩) else none
                            else none
                          let nextCounts : Fin M₀ → ℕ := fun i =>
                            vc i + if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true else true) then 1 else 0
                          protoMap (fun rest => @Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote rest)
                            (votingLoop labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft nextCounts))
                      (AdaptiveBatchProtocol.iidSupply ρ))
                    (fun τ => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                      (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 0 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (AdaptiveBatchProtocol.transcriptOut τ s ⟨i.val, hi⟩).isSome else true else true) = true).card)) = W_sum := by
                  simp [W_sum, wVec, probExpect_const]
                rw [hRHS_eq]
                rw [protoBind_probExpect_out (g := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                  ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                    (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                      (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card))]
                have hinner_const : ∀ τr : AdaptiveBatchProtocol.Transcript (pauliRoundProto P_round prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow hm₀ k_cs hk1 p_round),
                    let roundVote : Fin L → Option Bool := fun l =>
                      if hl : l.val < M₀ then
                        let i : Fin M₀ := ⟨l.val, hl⟩
                        if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩) else none
                      else none
                    let nextCounts : Fin M₀ → ℕ := fun i =>
                      vc i + if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true else true) then 1 else 0
                    probExpect (AdaptiveBatchProtocol.transcriptLaw
                        (protoMap (fun rest => @Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote rest)
                          (votingLoop labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft nextCounts))
                        (AdaptiveBatchProtocol.iidSupply ρ))
                      (fun τrest => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            (AdaptiveBatchProtocol.transcriptOut τrest s ⟨i.val, hi⟩).isSome
                          else true else true) = true).card)) =
                    ∑ i : Fin M₀, Q_inv2 ^ vc i *
                      (if hi : i.val < L then
                        if activeMask ⟨i.val, hi⟩ = true then
                          if (if hr : 0 < r_cnt i then
                            (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                          else none).isSome then Q_inv2 else 1
                        else Q_inv2
                      else Q_inv2) := by
                  intro τr roundVote nextCounts
                  have hconst : ∀ τrest : AdaptiveBatchProtocol.Transcript
                        (protoMap (fun rest => @Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote rest)
                          (votingLoop labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft nextCounts)),
                      (∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            (AdaptiveBatchProtocol.transcriptOut τrest s ⟨i.val, hi⟩).isSome
                          else true else true) = true).card)) =
                      ∑ i : Fin M₀, Q_inv2 ^ vc i *
                        (if hi : i.val < L then
                          if activeMask ⟨i.val, hi⟩ = true then
                            if (if hr : 0 < r_cnt i then
                              (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                            else none).isSome then Q_inv2 else 1
                          else Q_inv2
                        else Q_inv2) := fun τrest => by
                    obtain ⟨τ_sub, hτ_sub⟩ := protoMap_transcriptOut_exists
                      (fun rest => @Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote rest)
                      (votingLoop labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft nextCounts) τrest
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [hτ_sub]
                    have hcard_eq : (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            (@Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote (AdaptiveBatchProtocol.transcriptOut τ_sub) s ⟨i.val, hi⟩).isSome
                          else true else true) = true).card =
                        if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                          (if hr : 0 < r_cnt i then
                            (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                          else none).isSome else true else true) = true then 1 else 0 := by
                      have hset : (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            (@Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote (AdaptiveBatchProtocol.transcriptOut τ_sub) s ⟨i.val, hi⟩).isSome
                          else true else true) = true) =
                          if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            (if hr : 0 < r_cnt i then
                              (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                            else none).isSome else true else true) = true then {0} else ∅ := by
                        ext s; by_cases hs0 : s = 0
                        · subst hs0
                          have hrv : ∀ hi : i.val < L, roundVote ⟨i.val, hi⟩ =
                              if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩) else none := fun hi => by
                            simp only [roundVote, dite_eq_left i.isLt, Fin.eta]
                          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, Nat.zero_lt_succ, Fin.cons_zero]
                          by_cases hi : i.val < L
                          · simp only [dite_eq_left hi, hrv hi]
                            by_cases hact : activeMask ⟨i.val, hi⟩ = true
                            · simp only [hact, ↓reduceIte]
                              by_cases hsm : (if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩) else none).isSome = true
                              · simp [hsm]
                              · simp [hsm]
                            · simp [hact]
                          · simp [dite_eq_right hi]
                        · have h1 : ¬ s.val < 1 := by intro h; exact hs0 (Fin.ext (by change s.val = 0; omega))
                          split_ifs <;> simp [hs0]
                      rw [hset]; split_ifs <;> simp
                    rw [hcard_eq]
                    by_cases hi : i.val < L
                    · simp only [dite_eq_left hi]
                      by_cases hact : activeMask ⟨i.val, hi⟩ = true
                      · simp only [hact, ↓reduceIte]
                        by_cases hs : (if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩) else none).isSome = true
                        · simp [hs, pow_add, pow_one]
                        · simp [hs]
                      · simp [hact, pow_add, pow_one]
                    · simp [dite_eq_right hi, pow_add, pow_one]
                  simp_rw [hconst, probExpect_const]
                have hpt_w : ∀ τr : AdaptiveBatchProtocol.Transcript (pauliRoundProto P_round prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow hm₀ k_cs hk1 p_round),
                    (∑ i : Fin M₀, Q_inv2 ^ vc i *
                      (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                        if (if hr : 0 < r_cnt i then
                          (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                        else none).isSome then Q_inv2 else 1 else Q_inv2 else Q_inv2)) ≤
                    Q_inv2 * W_sum + (W_sum / (M₀ : ℝ)) * ((AdaptiveBatchProtocol.transcriptOut τr).missed.card : ℝ) := by
                  intro τr
                  have hall_miss : ∀ (i : Fin M₀) (hi : i.val < L), activeMask ⟨i.val, hi⟩ = true →
                      (if hr : 0 < r_cnt i then
                        (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                      else none).isSome = false →
                      ∀ (t' : Fin (r_cnt i)),
                        ePos ⟨i, t'⟩ ∈ (AdaptiveBatchProtocol.transcriptOut τr).missed := by
                    intro i hi hact hnone t'
                    have hpos_i : 0 < r_cnt i := Nat.pos_of_ne_zero (by have := t'.isLt; omega)
                    have hv0 : ((AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hpos_i⟩⟩)).isSome = false := by
                      simpa [dite_eq_left hpos_i] using hnone
                    obtain ⟨τ_bell, τ_map, hτr_out⟩ := protoBind_transcriptOut_exists _ _ τr
                    let ν_r := 2 ^ prm.hExp
                    let H_r := ν_r ^ 2
                    have hHr1 : 1 ≤ H_r := Nat.one_le_pow 2 ν_r (Nat.one_le_pow prm.hExp 2 (by norm_num))
                    let C₀_r := coldStartCircuit P_round H_r prm.a hHr1 hm₀ ha_pos k_cs hk1
                    let V_νr := pauliV prm.a ν_r
                    let bellOuts := AdaptiveBatchProtocol.transcriptOut τ_bell
                    let z₀ : Fin m₀ → ℝ := fun q => (V_νr : ℝ)⁻¹ * ∑ s' : Fin V_νr, bellPauliSign (P_round q) (bellOuts s') / 4
                    let passed₀ : Finset (Fin m₀) := Finset.univ.filter fun q => p_round q / 2 ≤ |z₀ q|
                    let missed₀ : Finset (Fin m₀) := Finset.univ \ passed₀
                    let initSt : RetryTreeState n m₀ :=
                      { active := passed₀, groups := [⟨m₀, C₀_r⟩], assign := fun q _ => ⟨⟨0, by simp⟩, q⟩, zPrev := z₀ }
                    obtain ⟨τ_sub, hτ_map⟩ := protoMap_transcriptOut_exists
                      (fun o : RetryTreeOut n m₀ => { o with missed := missed₀ ∪ o.missed })
                      (retryTreeSubProto P_round prm.hExp prm.a ha_pos ha_le8 ha_pow hm₀ k_cs hk1 p_round prm.hExp 0 true ν_r initSt) τ_map
                    have hout_eq : AdaptiveBatchProtocol.transcriptOut τr =
                        { AdaptiveBatchProtocol.transcriptOut τ_sub with missed := missed₀ ∪ (AdaptiveBatchProtocol.transcriptOut τ_sub).missed } :=
                      hτr_out.trans hτ_map
                    rw [hout_eq] at hv0 ⊢
                    simp only [Finset.mem_union]
                    set q0 := ePos ⟨i, ⟨0, hpos_i⟩⟩
                    set qt := ePos ⟨i, t'⟩
                    have hP_eq : P_round q0 = P_round qt := by simp [P_round, q0, qt, Equiv.symm_apply_apply]
                    have hp_eq : p_round q0 = p_round qt := by simp [p_round, q0, qt, Equiv.symm_apply_apply]
                    have hz0_eq : z₀ q0 = z₀ qt := by dsimp only [z₀]; rw [hP_eq]
                    have hinit_iff : q0 ∈ passed₀ ↔ qt ∈ passed₀ := by simp [passed₀, Finset.mem_filter, hp_eq, hz0_eq]
                    have hsync := retryTreeSubProto_sync P_round prm.hExp prm.a ha_pos ha_le8 ha_pow hm₀ k_cs hk1 p_round hP_eq hp_eq
                      prm.hExp 0 true ν_r initSt hinit_iff τ_sub
                    by_cases h0 : q0 ∈ passed₀
                    · right
                      have hnot_p : q0 ∉ (AdaptiveBatchProtocol.transcriptOut τ_sub).passedState.active := fun hc => by
                        have := (hsync.2.2.1 rfl).mpr hc; rw [hv0] at this; exact Bool.noConfusion this
                      have hq0_m : q0 ∈ (AdaptiveBatchProtocol.transcriptOut τ_sub).missed := by
                        have hmem : q0 ∈ (AdaptiveBatchProtocol.transcriptOut τ_sub).passedState.active ∪ (AdaptiveBatchProtocol.transcriptOut τ_sub).missed := by
                          rw [hsync.2.2.2]; exact h0
                        exact (Finset.mem_union.mp hmem).resolve_left hnot_p
                      exact hsync.2.1.mp hq0_m
                    · left; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hc => h0 (hinit_iff.mpr hc)⟩
                  have hcard_ge : ∑ i : Fin M₀, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      if (if hr : 0 < r_cnt i then
                        (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                      else none).isSome = false then
                        (r_cnt i : ℝ) else 0 else 0 else 0) ≤
                      ((AdaptiveBatchProtocol.transcriptOut τr).missed.card : ℝ) := by
                    have hnat : (∑ i : Fin M₀, if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                        if (if hr : 0 < r_cnt i then
                          (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                        else none).isSome = false then
                          r_cnt i else 0 else 0 else 0) ≤
                        (AdaptiveBatchProtocol.transcriptOut τr).missed.card := by
                      let badSet : Finset (Fin m₀) := Finset.univ.filter fun q =>
                        let i := (ePos.symm q).1
                        if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                          (if hr : 0 < r_cnt i then
                            (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                          else none).isSome = false
                        else False else False
                      have hsub : badSet ⊆ (AdaptiveBatchProtocol.transcriptOut τr).missed := by
                        intro q hq
                        have hf := (Finset.mem_filter.mp hq).2
                        generalize hsq : ePos.symm q = it at hf
                        cases it with | mk i t' =>
                          dsimp only at hf
                          by_cases hi : i.val < L
                          · by_cases hact : activeMask ⟨i.val, hi⟩ = true
                            · simp only [dite_eq_left hi, ite_eq_left hact] at hf
                              have hq_eq : q = ePos ⟨i, t'⟩ := by rw [← hsq, Equiv.apply_symm_apply]
                              rw [hq_eq]; exact hall_miss i hi hact hf t'
                            · simp only [dite_eq_left hi, ite_eq_right hact] at hf
                          · simp only [dite_eq_right hi] at hf
                      have hle := Finset.card_le_card hsub
                      have hcard_eq : badSet.card = ∑ i : Fin M₀, if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                          if (if hr : 0 < r_cnt i then
                            (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                          else none).isSome = false then
                            r_cnt i else 0 else 0 else 0 := by
                        dsimp only [badSet]
                        rw [Finset.card_filter, ← Equiv.sum_comp ePos, Fintype.sum_sigma]
                        refine Finset.sum_congr rfl fun i _ => ?_
                        have hinner : ∀ x : Fin (r_cnt i),
                            (if (let i' := (ePos.symm (ePos ⟨i, x⟩)).1
                              if hi : i'.val < L then if activeMask ⟨i'.val, hi⟩ = true then
                                (if hr : 0 < r_cnt i' then
                                  (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i', ⟨0, hr⟩⟩)
                                else none).isSome = false
                              else False else False) then 1 else 0) =
                            (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                              if (if hr : 0 < r_cnt i then
                                (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                              else none).isSome = false then 1 else 0 else 0 else 0) := fun x => by
                          have heq : (ePos.symm (ePos ⟨i, x⟩)).1 = i := by rw [Equiv.symm_apply_apply]
                          dsimp only
                          rw [heq]
                          by_cases hi : i.val < L
                          · by_cases hact : activeMask ⟨i.val, hi⟩ = true
                            · by_cases hnone : (if hr : 0 < r_cnt i then
                                  (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                                else none).isSome = false
                              · simp [dite_eq_left hi, ite_eq_left hact, hnone]
                              · simp [dite_eq_left hi, hnone]
                            · simp [dite_eq_left hi, ite_eq_right hact]
                          · simp [dite_eq_right hi]
                        simp_rw [hinner]
                        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
                        by_cases hi : i.val < L
                        · by_cases hact : activeMask ⟨i.val, hi⟩ = true
                          · by_cases hnone : (if hr : 0 < r_cnt i then
                                (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                              else none).isSome = false
                            · simp [dite_eq_left hi, ite_eq_left hact, hnone]
                            · simp [dite_eq_left hi, hnone]
                          · simp [dite_eq_left hi, ite_eq_right hact]
                        · simp [dite_eq_right hi]
                      omega
                    have hcast : ((∑ i : Fin M₀, if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                        if (if hr : 0 < r_cnt i then
                          (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                        else none).isSome = false then
                          r_cnt i else 0 else 0 else 0 : ℕ) : ℝ) =
                      ∑ i : Fin M₀, if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                        if (if hr : 0 < r_cnt i then
                          (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                        else none).isSome = false then
                          (r_cnt i : ℝ) else 0 else 0 else 0 := by
                      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
                    rw [← hcast]; exact_mod_cast hnat
                  have hsum_split : (∑ i : Fin M₀, Q_inv2 ^ vc i *
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                          if (if hr : 0 < r_cnt i then
                            (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                          else none).isSome then Q_inv2 else 1 else Q_inv2 else Q_inv2)) ≤
                      Q_inv2 * W_sum +
                      (W_sum / (M₀ : ℝ)) * ∑ i : Fin M₀, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                        if (if hr : 0 < r_cnt i then
                          (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                        else none).isSome = false then
                          (r_cnt i : ℝ) else 0 else 0 else 0) := by
                    dsimp only [W_sum, wVec]
                    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_le_sum fun i _ => ?_
                    by_cases hi : i.val < L
                    · by_cases hact : activeMask ⟨i.val, hi⟩ = true
                      · by_cases hs : (if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩) else none).isSome = true
                        · simp only [dite_eq_left hi, ite_eq_left hact, hs, ↓reduceIte, Bool.true_eq_false, mul_zero, add_zero]
                          linarith
                        · have hfalse : (if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩) else none).isSome = false :=
                            Bool.eq_false_iff.mpr hs
                          simp only [dite_eq_left hi, ite_eq_left hact, hfalse, Bool.false_eq_true, ↓reduceIte, mul_one]
                          have hrc_eq : r_cnt i = positions M₀ activeMask (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i := by
                            dsimp only [r_cnt]; simp [hi, hact]
                          have hle_pc : wVec i ≤ (r_cnt i : ℝ) * W_sum / (M₀ : ℝ) := by
                            rw [hrc_eq]; simpa [hQ2_eq, wVec, W_sum] using hpc.1 i hi hact
                          have h1 : wVec i ≤ (W_sum / (M₀ : ℝ)) * (r_cnt i : ℝ) := by
                            linarith [show (r_cnt i : ℝ) * W_sum / (M₀ : ℝ) = (W_sum / (M₀ : ℝ)) * (r_cnt i : ℝ) by ring]
                          dsimp only [wVec, W_sum] at h1
                          linarith [mul_nonneg hQ2_pos.le (pow_nonneg hQ2_pos.le (vc i))]
                      · simp only [dite_eq_left hi, ite_eq_right hact, mul_zero, add_zero]; linarith
                    · simp only [dite_eq_right hi, mul_zero, add_zero]; linarith
                  exact hsum_split.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcard_ge (div_nonneg hW_pos.le (Nat.cast_nonneg M₀))))
                refine (probExpect_mono _ fun τr => (hinner_const τr).le.trans (hpt_w τr)).trans ?_
                rw [probExpect_add, probExpect_const, probExpect_smul]
                have hrt := (lem_retry_tree hn4 hM hm₀ hR2 P hrank_P P_round (fun q => by
                  dsimp only [P_round]; split_ifs with hi
                  · have := (Finset.mem_erase.mp (eL.symm ⟨_, hi⟩).2).2
                    rcases Finset.mem_image.mp this with ⟨j, _, hj⟩; exact ⟨j, hj.symm⟩
                  · exfalso; have := (ePos.symm q).2.isLt; dsimp only [r_cnt] at this; simp [hi] at this)
                  prm.a ha_pos ha_le8 ha_pow M₀ hM₀_lt hm₀_le ha_gt_2n h2H hH_le_4n k_cs hk1 hn_lt_8k p_round).2 ρ
                  (fun q => by
                    dsimp only [P_round, p_round]; split_ifs with hi
                    · have hact_i : activeMask ⟨(ePos.symm q).1.val, hi⟩ = true := by
                        by_contra hna; have := (ePos.symm q).2.isLt; dsimp only [r_cnt] at this; simp [hi, hna] at this
                      exact ⟨hpil_ok _, of_decide_eq_true hact_i⟩
                    · exfalso; have := (ePos.symm q).2.isLt; dsimp only [r_cnt] at this; simp [hi] at this)
                have hm₀_r : (m₀ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hm₀_le
                have hQ_m : (W_sum / (M₀ : ℝ)) * (Q_inv2 * (m₀ : ℝ)) ≤ 2 * Q_inv2 * W_sum := by
                  have hM0_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (by omega)
                  calc (W_sum / (M₀ : ℝ)) * (Q_inv2 * (m₀ : ℝ)) ≤ (W_sum / (M₀ : ℝ)) * (Q_inv2 * (2 * (M₀ : ℝ))) :=
                        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm₀_r hQ2_pos.le) (div_nonneg hW_pos.le (Nat.cast_nonneg M₀))
                    _ = 2 * Q_inv2 * W_sum := by field_simp [hM0_pos.ne']
                have hmiss_bd : probExpect (AdaptiveBatchProtocol.transcriptLaw (pauliRoundProto P_round prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow hm₀ k_cs hk1 p_round) (AdaptiveBatchProtocol.iidSupply ρ))
                    (fun τr => ((AdaptiveBatchProtocol.transcriptOut τr).missed.card : ℝ)) ≤ Q_inv2 * (m₀ : ℝ) := by
                  rw [← hQ2_eq]; exact hrt.1
                have hmul_bd : (W_sum / (M₀ : ℝ)) * probExpect (AdaptiveBatchProtocol.transcriptLaw
                      (pauliRoundProto P_round prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow hm₀ k_cs hk1 p_round)
                      (AdaptiveBatchProtocol.iidSupply ρ))
                    (fun τr => ((AdaptiveBatchProtocol.transcriptOut τr).missed.card : ℝ)) ≤ 2 * Q_inv2 * W_sum :=
                  (mul_le_mul_of_nonneg_left hmiss_bd (div_nonneg hW_pos.le (Nat.cast_nonneg M₀))).trans hQ_m
                change Q_inv2 * W_sum + (W_sum / (M₀ : ℝ)) * probExpect _ _ ≤ 3 * Q_inv2 * W_sum
                linarith [hmul_bd]
              · -- `m₀ = 0`: no active labels (`activeMask l = false` for all `l`).
                have hlp_eq := votingLoop_succ_neg labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc hm₀
                rw [probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                    probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 0 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card))]
                have hno_act : ∀ l : Fin L, activeMask l = false := by
                  intro l; by_contra hna
                  have htr : activeMask l = true := Bool.eq_true_of_not_eq_false hna
                  let i : Fin M₀ := ⟨l.val, lt_of_lt_of_le l.isLt (le_max_right 2 L)⟩
                  have hpc1 : 1 ≤ positions M₀ activeMask (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i := by
                    simpa [hQ2_eq, wVec] using hpc_pos i l.isLt htr
                  have hge1 : 1 ≤ ∑ j : Fin M₀, if hj : j.val < L then if activeMask ⟨j.val, hj⟩ = true then
                      positions M₀ activeMask (fun j' => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j') j else 0 else 0 := by
                    refine le_trans hpc1 (le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
                    simp [i, htr]
                  exact hm₀ hge1
                rw [halt_probExpect (f := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                    ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                      (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                  halt_probExpect (f := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                    ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                      (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 0 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card))]
                simp only [Option.isSome_none]
                have h1 : ∀ i : Fin M₀, (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                    (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then false else true else true) = true).card = 1 := fun i => by
                  have hset : (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                      (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then false else true else true) = true) = {0} := by
                    ext s; by_cases hs0 : s = 0
                    · subst hs0; simp [hno_act]
                    · have h1 : ¬ s.val < 1 := by intro h; exact hs0 (Fin.ext (by change s.val = 0; omega))
                      simp [hs0]
                  rw [hset]; simp
                have hsum1 : (∑ i : Fin M₀, Q_inv2 ^ (vc i + (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                    (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then false else true else true) = true).card)) =
                    ∑ i : Fin M₀, Q_inv2 ^ vc i * Q_inv2 :=
                  Finset.sum_congr rfl fun i _ => by rw [h1 i, pow_add, pow_one]
                have hsum0 : (∑ i : Fin M₀, Q_inv2 ^ (vc i + (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 0 ∧
                    (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then false else true else true) = true).card)) =
                    ∑ i : Fin M₀, Q_inv2 ^ vc i :=
                  Finset.sum_congr rfl fun i _ => by
                    have h0 : (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 0 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then false else true else true) = true) = ∅ := by
                      ext s; simp
                    rw [h0, Finset.card_empty, add_zero]
                rw [hsum1, hsum0, ← Finset.sum_mul]
                have hnn : 0 ≤ (∑ i : Fin M₀, Q_inv2 ^ vc i) * Q_inv2 :=
                  mul_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (by dsimp only [Q_inv2]; positivity) _) (by dsimp only [Q_inv2]; positivity)
                linarith
            · -- `k_r > 0`: write `k_r = k' + 1`, condition on round 0 and apply IH `ih nextCounts k'`.
              obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
              by_cases hm₀ : 1 ≤ ∑ i : Fin M₀, if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                  positions M₀ activeMask (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0
              · have hlp_eq := votingLoop_succ_pos labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc hm₀
                rw [probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 2 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                    probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card))]
                rw [protoBind_probExpect_out (g := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                      ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 2 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                    protoBind_probExpect_out (g := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                      ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                    ← probExpect_smul]
                refine probExpect_mono _ fun τr => ?_
                let r_cnt : Fin M₀ → ℕ := fun i =>
                  if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                    positions M₀ activeMask (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0
                let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin (∑ i : Fin M₀, r_cnt i) :=
                  Fintype.pauliRowsOfCardEq (by simp [Fintype.card_sigma])
                let roundVote : Fin L → Option Bool := fun l =>
                  if hl : l.val < M₀ then
                    let i : Fin M₀ := ⟨l.val, hl⟩
                    if hr : 0 < r_cnt i then
                      (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                    else none
                  else none
                let nextCounts : Fin M₀ → ℕ := fun i =>
                  vc i + if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true else true) then 1 else 0
                have hshift : ∀ (m_lim : ℕ) (τrest : AdaptiveBatchProtocol.Transcript (votingLoop labels prm.hExp hR2
                    prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft nextCounts)),
                    (∑ i : Fin M₀, Q_inv2 ^ (vc i +
                      (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < m_lim + 1 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                          (@Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote (AdaptiveBatchProtocol.transcriptOut τrest) s ⟨i.val, hi⟩).isSome
                        else true else true) = true).card)) =
                    (∑ i : Fin M₀, Q_inv2 ^ (nextCounts i +
                      (Finset.univ.filter fun s : Fin tLeft => s.val < m_lim ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                          (AdaptiveBatchProtocol.transcriptOut τrest s ⟨i.val, hi⟩).isSome
                        else true else true) = true).card)) := by
                  intro m_lim τrest
                  refine Finset.sum_congr rfl fun i _ => ?_
                  congr 1
                  let S_tail : Finset (Fin tLeft) := Finset.univ.filter fun s : Fin tLeft => s.val < m_lim ∧
                    (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      (AdaptiveBatchProtocol.transcriptOut τrest s ⟨i.val, hi⟩).isSome else true else true) = true
                  let S_all : Finset (Fin (tLeft + 1)) := Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < m_lim + 1 ∧
                    (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      (@Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote (AdaptiveBatchProtocol.transcriptOut τrest) s ⟨i.val, hi⟩).isSome else true else true) = true
                  have hcard_split : S_all.card = (if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      (roundVote ⟨i.val, hi⟩).isSome else true else true) = true then 1 else 0) + S_tail.card := by
                    by_cases hb0 : (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                        (roundVote ⟨i.val, hi⟩).isSome else true else true) = true
                    · have hset : S_all = insert 0 (S_tail.image Fin.succ) := by
                        ext s; refine Fin.cases ?_ (fun s' => ?_) s
                        · simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                            Finset.mem_image, Fin.val_zero, Nat.zero_lt_succ, Fin.cons_zero, hb0, true_or]
                        · simp only [S_all, S_tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                            Finset.mem_image, Fin.val_succ, Nat.succ_lt_succ_iff, Fin.cons_succ, Fin.succ_ne_zero,
                            false_or, Fin.succ_inj, exists_eq_right]
                      rw [hset, Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]),
                        Finset.card_image_of_injective _ (Fin.succ_injective tLeft), ite_eq_left hb0]; omega
                    · have hset : S_all = S_tail.image Fin.succ := by
                        ext s; refine Fin.cases ?_ (fun s' => ?_) s
                        · simp only [S_all, Finset.mem_filter, Finset.mem_univ, Finset.mem_image,
                            Fin.val_zero, Nat.zero_lt_succ, Fin.cons_zero, hb0, Fin.succ_ne_zero,
                            and_false, exists_false, Bool.false_eq_true]
                        · simp only [S_all, S_tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                            Fin.val_succ, Nat.succ_lt_succ_iff, Fin.cons_succ, Fin.succ_inj, exists_eq_right]
                      rw [hset, Finset.card_image_of_injective _ (Fin.succ_injective tLeft), ite_eq_right hb0]; omega
                  change vc i + S_all.card = nextCounts i + S_tail.card
                  dsimp only [nextCounts]; rw [hcard_split]; omega
                have hmap_eq : ∀ m_lim,
                    probExpect (AdaptiveBatchProtocol.transcriptLaw (protoMap (fun rest => @Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote rest)
                      (votingLoop labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft nextCounts))
                      (AdaptiveBatchProtocol.iidSupply ρ))
                      (fun τm => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < m_lim + 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            (AdaptiveBatchProtocol.transcriptOut τm s ⟨i.val, hi⟩).isSome else true else true) = true).card)) =
                    probExpect (AdaptiveBatchProtocol.transcriptLaw
                      (votingLoop labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft nextCounts)
                      (AdaptiveBatchProtocol.iidSupply ρ))
                      (fun τrest => ∑ i : Fin M₀, Q_inv2 ^ (nextCounts i +
                        (Finset.univ.filter fun s : Fin tLeft => s.val < m_lim ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            (AdaptiveBatchProtocol.transcriptOut τrest s ⟨i.val, hi⟩).isSome else true else true) = true).card)) := fun m_lim => by
                  rw [protoMap_probExpect_out (h := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                    ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                      (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < m_lim + 1 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                          (out s ⟨i.val, hi⟩).isSome else true else true) = true).card))]
                  exact Finset.sum_congr rfl fun τrest _ => congrArg _ (hshift m_lim τrest)
                rw [hmap_eq (k' + 1), hmap_eq k']
                exact ih nextCounts k' (by omega)
              · have hlp_eq := votingLoop_succ_neg labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc hm₀
                rw [probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 2 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                    probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card))]
                rw [halt_probExpect (f := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                    ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                      (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 2 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                  halt_probExpect (f := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                    ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                      (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 1 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card))]
                simp only [Option.isSome_none]
                have hno_act : ∀ l : Fin L, activeMask l = false := by
                  intro l; by_contra hna
                  have htr : activeMask l = true := Bool.eq_true_of_not_eq_false hna
                  let i : Fin M₀ := ⟨l.val, lt_of_lt_of_le l.isLt (le_max_right 2 L)⟩
                  have hpc1 : 1 ≤ positions M₀ activeMask (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i := by
                    simpa [hQ2_eq, wVec] using hpc_pos i l.isLt htr
                  have hge1 : 1 ≤ ∑ j : Fin M₀, if hj : j.val < L then if activeMask ⟨j.val, hj⟩ = true then
                      positions M₀ activeMask (fun j' => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j') j else 0 else 0 := by
                    refine le_trans hpc1 (le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
                    simp [i, htr]
                  exact hm₀ hge1
                have hcard_m : ∀ (m_lim : ℕ), m_lim ≤ tLeft + 1 → ∀ i : Fin M₀,
                    (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < m_lim ∧
                      (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then false else true else true) = true).card = m_lim := by
                  intro m_lim hm i
                  have h1 : (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < m_lim ∧
                      (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then false else true else true) = true) =
                      Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < m_lim := by
                    ext s; simp [hno_act]
                  rw [h1]
                  let e : Fin m_lim ≃ {s : Fin (tLeft + 1) // s.val < m_lim} :=
                    { toFun := fun x => ⟨⟨x.val, lt_of_lt_of_le x.isLt hm⟩, x.isLt⟩
                      invFun := fun ⟨s, hs⟩ => ⟨s.val, hs⟩
                      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
                  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]
                simp_rw [hcard_m (k' + 2) (by omega), hcard_m (k' + 1) (by omega)]
                have hterm : ∀ x : Fin M₀, Q_inv2 ^ (vc x + (k' + 2)) = Q_inv2 * Q_inv2 ^ (vc x + (k' + 1)) := fun x => by
                  rw [pow_add, pow_add, pow_succ']; ring
                simp_rw [hterm]
                rw [← Finset.mul_sum]
                have hnn : 0 ≤ Q_inv2 * ∑ i : Fin M₀, Q_inv2 ^ (vc i + (k' + 1)) :=
                  mul_nonneg (by dsimp only [Q_inv2]; positivity)
                    (Finset.sum_nonneg fun _ _ => pow_nonneg (by dsimp only [Q_inv2]; positivity) _)
                linarith
        -- Sequential wrong-vote subset bound by induction on `tLeft`.
        have hwrong_ind : ∀ (tLeft : ℕ) (vc : Fin M₀ → ℕ) (i : Fin M₀) (S : Finset (Fin tLeft)),
            probEvent (AdaptiveBatchProtocol.transcriptLaw
                (votingLoop labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc)
                (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ => ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                decide (AdaptiveBatchProtocol.transcriptOut τ s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true) ≤
            ((2 : ℝ) ^ (-(100 * (prm.ν : ℤ)))) ^ S.card := by
          intro tLeft; induction tLeft with
          | zero =>
            intro vc i S
            have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
            subst hS; simp [probEvent_le_one]
          | succ tLeft ih =>
            intro vc i S
            by_cases hm₀ : 1 ≤ ∑ j : Fin M₀, if hj : j.val < L then if activeMask ⟨j.val, hj⟩ = true then
                positions M₀ activeMask (fun j' => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j') j else 0 else 0
            · have hlp_eq := votingLoop_succ_pos labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc hm₀
              rw [probEvent_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                    (fun out => ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      decide (out s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true),
                  protoBind_probEvent_out (E := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                    ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      decide (out s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true)]
              let S_tail : Finset (Fin tLeft) := Finset.univ.filter fun s : Fin tLeft => s.succ ∈ S
              by_cases h0 : (0 : Fin (tLeft + 1)) ∈ S
              · have hcardS : S.card = S_tail.card + 1 := by
                  have hdisj : S = insert 0 (S_tail.image Fin.succ) := by
                    ext s; refine Fin.cases ?_ (fun s' => ?_) s
                    · simp [h0]
                    · simp [S_tail]
                  rw [hdisj, Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]),
                    Finset.card_image_of_injective _ (Fin.succ_injective tLeft)]
                rw [hcardS, pow_succ']
                let r_cnt : Fin M₀ → ℕ := fun j =>
                  if hj : j.val < L then if activeMask ⟨j.val, hj⟩ = true then
                    positions M₀ activeMask (fun j' => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j') j else 0 else 0
                let ePos : (Σ j : Fin M₀, Fin (r_cnt j)) ≃ Fin (∑ j : Fin M₀, r_cnt j) :=
                  Fintype.pauliRowsOfCardEq (by simp [Fintype.card_sigma])
                have hinner : ∀ τr : AdaptiveBatchProtocol.Transcript (pauliRoundProto
                    (fun q : Fin (∑ j : Fin M₀, r_cnt j) =>
                      if hj : (ePos.symm q).1.val < L then labels ⟨(ePos.symm q).1.val, hj⟩ else pauliId n)
                    prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow hm₀ k_cs hk1
                    (fun q : Fin (∑ j : Fin M₀, r_cnt j) =>
                      if hj : (ePos.symm q).1.val < L then p_pilot ⟨(ePos.symm q).1.val, hj⟩ else 1)),
                    let roundVote : Fin L → Option Bool := fun l =>
                      if hl : l.val < M₀ then
                        let i' : Fin M₀ := ⟨l.val, hl⟩
                        if hr : 0 < r_cnt i' then (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i', ⟨0, hr⟩⟩)
                        else none
                      else none
                    let nextCounts : Fin M₀ → ℕ := fun i' =>
                      vc i' + if (if hi : i'.val < L then if activeMask ⟨i'.val, hi⟩ = true then (roundVote ⟨i'.val, hi⟩).isSome else true else true) then 1 else 0
                    probEvent (AdaptiveBatchProtocol.transcriptLaw
                        (protoMap (fun rest => @Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote rest)
                          (votingLoop labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft nextCounts))
                        (AdaptiveBatchProtocol.iidSupply ρ))
                    (fun τrest => ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      decide (AdaptiveBatchProtocol.transcriptOut τrest s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true) ≤
                    (if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      decide ((if hr : 0 < r_cnt i then
                        (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩) else none) =
                        some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true then (1 : ℝ) else 0) *
                    ((2 : ℝ) ^ (-(100 * (prm.ν : ℤ)))) ^ S_tail.card := by
                  intro τr roundVote nextCounts
                  rw [protoMap_probEvent_out (E := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                    ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      decide (out s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true)]
                  by_cases hwr0 : (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      decide ((if hr : 0 < r_cnt i then
                        (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩) else none) =
                        some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true
                  · rw [ite_eq_left hwr0, one_mul]
                    refine (probEvent_mono _ fun τrest hall s hs => ?_).trans (ih nextCounts i S_tail)
                    have hs' := hall s.succ (Finset.mem_filter.mp hs).2
                    simpa [Fin.cons_succ] using hs'
                  · rw [ite_eq_right hwr0, zero_mul]
                    have h0_ev : probEvent (AdaptiveBatchProtocol.transcriptLaw
                        (votingLoop labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft nextCounts)
                        (AdaptiveBatchProtocol.iidSupply ρ))
                        (fun τrest => ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                          decide (@Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote (AdaptiveBatchProtocol.transcriptOut τrest) s ⟨i.val, hi⟩ =
                            some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true) = 0 := by
                      refine Finset.sum_eq_zero fun τrest hτ => ?_
                      exfalso; have hall := (Finset.mem_filter.mp hτ).2
                      exact hwr0 (by simpa [Fin.cons_zero, roundVote, dite_eq_left i.isLt] using hall 0 h0)
                    rw [h0_ev]
                refine (probExpect_mono _ hinner).trans ?_
                rw [probExpect_mul_const, ← probEvent_eq_expect]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                by_cases hi : i.val < L
                · by_cases hact : activeMask ⟨i.val, hi⟩ = true
                  · let w_vc : Fin M₀ → ℝ := fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j
                    have hw_nn : ∀ j : Fin M₀, 0 ≤ w_vc j := fun _ => by dsimp only [w_vc]; positivity
                    have hpc_i := allocation_aux activeMask w_vc (show 1 ≤ M₀ by omega) hw_nn
                    have hpos_i : 0 < positions M₀ activeMask w_vc i := by
                      have h1 := hpc_i.1 i hi hact
                      have hw_pos : 0 < w_vc i := by dsimp only [w_vc]; positivity
                      by_contra h0; have hz : positions M₀ activeMask w_vc i = 0 := by omega
                      rw [hz] at h1; simp at h1; linarith
                    have hm₀_le : (∑ j : Fin M₀, if hj : j.val < L then if activeMask ⟨j.val, hj⟩ = true then positions M₀ activeMask w_vc j else 0 else 0) ≤ 2 * M₀ :=
                      (Finset.sum_le_sum fun j _ => by split_ifs <;> omega).trans hpc_i.2
                    let P_r : Fin (∑ j : Fin M₀, r_cnt j) → PauliString n := fun q =>
                      if hj : (ePos.symm q).1.val < L then labels ⟨(ePos.symm q).1.val, hj⟩ else pauliId n
                    let p_r : Fin (∑ j : Fin M₀, r_cnt j) → ℝ := fun q =>
                      if hj : (ePos.symm q).1.val < L then p_pilot ⟨(ePos.symm q).1.val, hj⟩ else 1
                    have hrt := (lem_retry_tree hn4 hM hm₀ hR2 P hrank_P P_r (fun q => by
                      dsimp only [P_r]; split_ifs with hj
                      · have := (Finset.mem_erase.mp (eL.symm ⟨_, hj⟩).2).2
                        rcases Finset.mem_image.mp this with ⟨j', _, hj'⟩; exact ⟨j', hj'.symm⟩
                      · exfalso; have := (ePos.symm q).2.isLt; dsimp only [r_cnt] at this; simp [hj] at this)
                      prm.a ha_pos ha_le8 ha_pow M₀ hM₀_lt hm₀_le ha_gt_2n h2H hH_le_4n k_cs hk1 hn_lt_8k p_r).2 ρ
                      (fun q => by
                        dsimp only [P_r, p_r]; split_ifs with hj
                        · have hact_j : activeMask ⟨(ePos.symm q).1.val, hj⟩ = true := by
                            by_contra hna; have := (ePos.symm q).2.isLt; dsimp only [r_cnt] at this; simp [hj, hna] at this
                          exact ⟨hpil_ok _, of_decide_eq_true hact_j⟩
                        · exfalso; have := (ePos.symm q).2.isLt; dsimp only [r_cnt] at this; simp [hj] at this)
                    have hpos_r : 0 < r_cnt i := by
                      dsimp only [r_cnt]; rw [dite_eq_left hi, ite_eq_left hact]; exact hpos_i
                    have hwr := hrt.2 (ePos ⟨i, ⟨0, hpos_r⟩⟩)
                    simp only [dite_eq_left hi, ite_eq_left hact, dite_eq_left hpos_r, decide_eq_true_eq]
                    simpa [P_r, hi, hν_eq, bLab, Equiv.symm_apply_apply] using hwr
                  · simp [hi, hact, probEvent]; positivity
                · simp [hi, probEvent]; positivity
              · have hcardS : S.card = S_tail.card := by
                  have hdisj : S = S_tail.image Fin.succ := by
                    ext s; refine Fin.cases ?_ (fun s' => ?_) s
                    · simp [h0, Fin.succ_ne_zero]
                    · simp [S_tail]
                  rw [hdisj, Finset.card_image_of_injective _ (Fin.succ_injective tLeft)]
                rw [hcardS]
                refine (probExpect_mono _ fun τr => ?_).trans_eq (probExpect_const _ _)
                dsimp only
                rw [protoMap_probEvent_out (E := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                  ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                    decide (out s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true)]
                refine (probEvent_mono _ fun τrest hall s hs => ?_).trans (ih _ i S_tail)
                simpa [Fin.cons_succ] using hall s.succ (Finset.mem_filter.mp hs).2
            · have hlp_eq := votingLoop_succ_neg labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc hm₀
              rw [probEvent_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                    (fun out => ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      decide (out s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true)]
              by_cases hS : S.Nonempty
              · rcases hS with ⟨s₀, hs₀⟩
                have h0 : probEvent (AdaptiveBatchProtocol.transcriptLaw
                      (AdaptiveBatchProtocol.halt (B := 2) (fun (_ : Fin (tLeft + 1)) (_ : Fin L) => (none : Option Bool)))
                      (AdaptiveBatchProtocol.iidSupply ρ))
                    (fun τ => ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      decide (AdaptiveBatchProtocol.transcriptOut τ s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true) = 0 := by
                  refine Finset.sum_eq_zero fun τ hτ => ?_
                  exfalso; have := (Finset.mem_filter.mp hτ).2 s₀ hs₀
                  simp [AdaptiveBatchProtocol.transcriptOut] at this
                rw [h0]; positivity
              · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, pow_zero]
                exact probEvent_le_one _ _
        -- Assemble `RoundSpec` and invoke `prop_pauli_run_of_round`.
        let rSpec : RoundSpec (AdaptiveBatchProtocol.Transcript loopP) M₀ prm.J prm.ν T :=
          { μ := AdaptiveBatchProtocol.transcriptLaw loopP (AdaptiveBatchProtocol.iidSupply ρ)
            voted := votedFn
            wrongVote := wrongFn
            hwrong_implies_voted := fun τ t' i hwr => by
              dsimp only [votedFn, wrongFn] at hwr ⊢
              split_ifs at hwr ⊢ with hi hact
              · rw [decide_eq_true_eq] at hwr; simp [hwr]
            hweight_step := fun t' => by
              simpa [votedFn, loopP] using hweight_ind T (fun _ : Fin M₀ => 0) t'.val t'.isLt
            hwrong_subset := fun i S hS => by
              simpa [wrongFn, loopP, hS] using hwrong_ind T (fun _ : Fin M₀ => 0) i S }
        -- The joint failure event includes a survivor getting fewer than T/2 votes.
        -- Padded or inactive indices always vote and never contribute an error.
        have hrun := (prop_pauli_run_of_round (show 1 ≤ M₀ by omega) hJ_ge1 hν_ge4 hMJ hνT h4T rSpec).2.2.1
        refine (probEvent_mono _ fun τ ⟨i, hi⟩ => ?_).trans hrun
        by_cases hId : P i = pauliId n
        · exfalso
          have h1 : ρ.exp_val (pauliHerm (P i)) = 1 := by rw [hId]; exact pauliHerm_pauliId_exp_val ρ
          simp only [dite_eq_left hId, h1, sub_self, abs_zero] at hi; linarith
        · have hmem : P i ∈ labelSet := Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩
          let l : Fin L := eL ⟨P i, hmem⟩
          have hlab : labels l = P i := by simp [labels, l, eL]
          have hscr5 := hscr.2.2.2.2 l (p_pilot l) (by simpa [singleTestOp] using hpil_ok l)
          by_cases hact : activeMask l = false
          · exfalso
            have hp_lt : p_pilot l < 2 * prm.a ^ 2 := by
              have : ¬ (2 * prm.a ^ 2 ≤ p_pilot l) := by simpa [activeMask, decide_eq_false_iff_not] using hact
              exact lt_of_not_ge this
            have hmu := (hscr5.1 hp_lt).2
            rw [dite_eq_right hId] at hi
            dsimp only at hi
            have heL_eq : eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩ = l := rfl
            rw [heL_eq, hact] at hi
            simp only [↓reduceIte, zero_sub, abs_neg, ← hlab] at hi
            linarith [min_le_left ε (1 / 2 : ℝ)]
          · have hact_t : activeMask l = true := Bool.eq_true_of_not_eq_false hact
            have hp_ge : 2 * prm.a ^ 2 ≤ p_pilot l := by
              simpa [activeMask, decide_eq_true_eq] using hact_t
            have h5 := hscr5.2 hp_ge
            let idx : Fin M₀ := ⟨l.val, lt_of_lt_of_le l.isLt (le_max_right 2 L)⟩
            refine ⟨idx, ?_⟩
            by_contra hgood; push Not at hgood
            rcases hgood with ⟨hv_ge, hwr_lt⟩
            let posVotes := (Finset.univ.filter fun t' : Fin T => AdaptiveBatchProtocol.transcriptOut τ t' l = some true).card
            let negVotes := (Finset.univ.filter fun t' : Fin T => AdaptiveBatchProtocol.transcriptOut τ t' l = some false).card
            have hv_eq : (Finset.univ.filter fun t' : Fin T => rSpec.voted τ t' idx = true).card = posVotes + negVotes := by
              have hdisj : Disjoint
                  (Finset.univ.filter fun t' : Fin T => AdaptiveBatchProtocol.transcriptOut τ t' l = some true)
                  (Finset.univ.filter fun t' : Fin T => AdaptiveBatchProtocol.transcriptOut τ t' l = some false) :=
                Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2
              rw [← Finset.card_union_of_disjoint hdisj]
              congr 1; ext t'
              simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, rSpec, votedFn,
                idx, dite_eq_left l.isLt, hact_t, ↓reduceIte]
              cases AdaptiveBatchProtocol.transcriptOut τ t' l with
              | none => simp
              | some b => cases b <;> simp
            have hsgn_eq : (if negVotes ≤ posVotes then (1 : ℝ) else -1) =
                (if 0 ≤ ρ.exp_val ((1 / 2 : ℝ) • pauliHerm (labels l)) then (1 : ℝ) else -1) := by
              by_cases hb0 : 0 ≤ bLab l
              · have hnotlt : ¬ bLab l < 0 := not_lt.mpr hb0
                have hwr_eq : (Finset.univ.filter fun t' : Fin T => rSpec.wrongVote τ t' idx = true).card = negVotes := by
                  congr 1; ext t'
                  simp [rSpec, wrongFn, idx, dite_eq_left l.isLt, hact_t, hnotlt]
                have hneg_lt_pos : negVotes < posVotes := by omega
                rw [ite_eq_left hneg_lt_pos.le, ite_eq_left (by simpa [bLab, singleTestOp] using hb0)]
              · have hlt : bLab l < 0 := lt_of_not_ge hb0
                have hwr_eq : (Finset.univ.filter fun t' : Fin T => rSpec.wrongVote τ t' idx = true).card = posVotes := by
                  congr 1; ext t'
                  simp [rSpec, wrongFn, idx, dite_eq_left l.isLt, hact_t, hlt]
                have hpos_lt_neg : posVotes < negVotes := by omega
                rw [ite_eq_right (not_le.mpr hpos_lt_neg), ite_eq_right (by simpa [bLab, singleTestOp] using hb0)]
            rw [dite_eq_right hId] at hi
            dsimp only at hi
            have heL_eq : eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩ = l := rfl
            rw [heL_eq, hact_t] at hi
            simp only [Bool.true_eq_false, ↓reduceIte, ← hlab] at hi
            change ε < |(if negVotes ≤ posVotes then (1 : ℝ) else -1) *
              (prm.a * (Int.floor (2 * Real.sqrt (p_pilot l) / prm.a) : ℝ)) - ρ.exp_val (pauliHerm (labels l))| at hi
            rw [hsgn_eq] at hi
            linarith [h5.2.2.2, min_le_left ε (1 / 2 : ℝ)]
      -- Combine pilot failure (`< 2^(-8 J)`) + conditioned voting failure (`≤ 2^(-8 J)`).
      have hsplit : ∀ (τp : AdaptiveBatchProtocol.Transcript (protoRepeat (pauliV prm.a prm.J) (bellPilotStep n))),
          let p_pilot : Fin L → ℝ := fun l =>
            (pauliV prm.a prm.J : ℝ)⁻¹ * ∑ s' : Fin (pauliV prm.a prm.J),
              bellPauliSign (labels l) (AdaptiveBatchProtocol.transcriptOut τp s') / 4
          let activeMask : Fin L → Bool := fun l => decide (2 * prm.a ^ 2 ≤ p_pilot l)
          probEvent (AdaptiveBatchProtocol.transcriptLaw (protoMap (fun (roundVotes : Fin T → Fin L → Option Bool) (i : Fin M) =>
                if hId : P i = pauliId n then (1 : ℝ)
                else
                  let l := eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩
                  if activeMask l = false then 0
                  else
                    let posVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card
                    let negVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card
                    let sgn : ℝ := if negVotes ≤ posVotes then 1 else -1
                    sgn * (prm.a * (Int.floor (2 * Real.sqrt (p_pilot l) / prm.a) : ℝ)))
              (votingLoop labels prm.hExp hR2
                prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask T (fun _ : Fin M₀ => 0)))
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ₂ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ₂ i - ρ.exp_val (pauliHerm (P i))|) ≤
          (if ∃ l : Fin L, pauliEta0 * prm.a ^ 2 ≤
              |p_pilot l - (ρ.exp_val (singleTestOp (labels l))) ^ 2| then (1 : ℝ) else 0) +
          (2 : ℝ) ^ (-(8 * (prm.J : ℝ))) := fun τp => by
        dsimp only
        by_cases hbad : ∃ l : Fin L, pauliEta0 * prm.a ^ 2 ≤
            |(pauliV prm.a prm.J : ℝ)⁻¹ * ∑ s' : Fin (pauliV prm.a prm.J),
              bellPauliSign (labels l) (AdaptiveBatchProtocol.transcriptOut τp s') / 4 -
              (ρ.exp_val (singleTestOp (labels l))) ^ 2|
        · rw [ite_eq_left hbad]
          exact (probEvent_le_one _ _).trans (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(8 * (prm.J : ℝ))) by positivity])
        · rw [ite_eq_right hbad, zero_add]
          push Not at hbad
          exact hpilot_ok_bound (AdaptiveBatchProtocol.transcriptOut τp) (fun l => (hbad l).le)
      refine (probExpect_mono _ hsplit).trans ?_
      rw [probExpect_add, probExpect_const, ← probEvent_eq_expect]
      have hout_pil : AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV prm.a prm.J) (bellPilotStep n))
            (AdaptiveBatchProtocol.iidSupply ρ) =
          probProdPi fun _ : Fin (pauliV prm.a prm.J) => (bellPOVM n).measure (ρ ⊗ᴹ ρ) := by
        rw [protoRepeat_outputLaw]
        exact congrArg probProdPi (funext fun _ => twoCopyStep_outputLaw (bellPOVM n) ρ)
      have hpil_prob : probEvent (AdaptiveBatchProtocol.transcriptLaw (protoRepeat (pauliV prm.a prm.J) (bellPilotStep n))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τp => ∃ l : Fin L, pauliEta0 * prm.a ^ 2 ≤
            |(pauliV prm.a prm.J : ℝ)⁻¹ * ∑ s' : Fin (pauliV prm.a prm.J),
              bellPauliSign (labels l) (AdaptiveBatchProtocol.transcriptOut τp s') / 4 -
              (ρ.exp_val (singleTestOp (labels l))) ^ 2|) <
          (2 : ℝ) ^ (-(8 * (prm.J : ℝ))) := by
        let badPil : (Fin (pauliV prm.a prm.J) → (Fin n → Qubit × Qubit)) → Prop := fun xs =>
          ∃ l : Fin L, pauliEta0 * prm.a ^ 2 ≤
            |(pauliV prm.a prm.J : ℝ)⁻¹ * ∑ s' : Fin (pauliV prm.a prm.J),
              bellPauliSign (labels l) (xs s') / 4 - (ρ.exp_val (singleTestOp (labels l))) ^ 2|
        have hrew : probEvent (AdaptiveBatchProtocol.transcriptLaw (protoRepeat (pauliV prm.a prm.J) (bellPilotStep n))
              (AdaptiveBatchProtocol.iidSupply ρ)) (fun τp => badPil (AdaptiveBatchProtocol.transcriptOut τp)) =
            probEvent (AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV prm.a prm.J) (bellPilotStep n))
              (AdaptiveBatchProtocol.iidSupply ρ)) badPil := by
          rw [probEvent_eq_expect, probEvent_eq_expect, AdaptiveBatchProtocol.outputLaw,
            probExpect_map (f := fun xs => if badPil xs then (1 : ℝ) else 0)]
        change probEvent _ (fun τp => badPil (AdaptiveBatchProtocol.transcriptOut τp)) < _
        rw [hrew, hout_pil]
        simpa [badPil, singleTestOp] using hscr.2.2.2.1.2
      rw [hpow_z]
      linarith [hpil_prob, show (0 : ℝ) < (2 : ℝ) ^ (-(8 * (prm.J : ℝ))) by positivity]


end WUP.PauliTomography.SurvivingLabels
