import WUP.PauliTomography.PairRetryTree

/-!
# Two-Copy Empirical-Square Pauli Shadow Tomography (WUP.PauliTomography.PairNoCap)

Unconditional, zero-oracle formalization of **Proposition E.4** (prop:pair-nocap,
app_full_pair.tex:6–56): Section 4.4 (pairVotingLoopProto, pairRunProto,
prop_pair_run, prop_pair_nocap, and register-linked pair_nocap_register_width_le)
re-exporting WUP.PauliTomography.PairRetryTree and WUP.PauliTomography.PairNoCapCore.
-/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 4.4: Adaptive Weighted Voting, Single Run & Proposition E.4 (`prop_pair_nocap`) -/

section PropPairNoCap

private lemma offsetCellsProto_outputLaw_eq_prodPi {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (S : ℕ) (M_s : Fin S → ℕ) (hM : ∀ q, 0 < M_s q) (sup : AdaptiveBatchProtocol.BatchSupply d B) :
    AdaptiveBatchProtocol.outputLaw (offsetCellsProto (d := d) (B := B) S M_s hM) sup =
      probProdPi (fun q : Fin S => @unifProb (Fin (M_s q)) _ ⟨⟨0, hM q⟩⟩) := by
  ext c
  rw [offsetCellsProto_outputLaw, probProdPi_apply]
  refine Finset.prod_congr rfl fun q _ => ?_
  simp [unifProb, ProbDistribution.mk', one_div]

/-- Adaptive `T`-round weighted-voting loop for PairNoCap (`app_full_pair.tex:48–54`):
    runs `pairRoundProto` on `m₀ = ∑ r_cnt i` positions, then draws an independent uniform
    0-copy random slot `u_i ∈ Fin (r_cnt i)` for each active label `i` via `offsetCellsProto`. -/
def pairVotingLoopProto {n L : ℕ} (labels : Fin L → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool) :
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
          if activeMask ⟨i.val, hi⟩ = true then pauliPositionCount M₀ w i else 0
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
        protoBind (pairRoundProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos) fun roundOut =>
          protoBind (offsetCellsProto (B := 2) M₀ (fun i => max 1 (r_cnt i)) (fun _ => le_max_left 1 _)) fun picks =>
            let roundVote : Fin L → Option Bool := fun l =>
              if hl : l.val < M₀ then
                let i : Fin M₀ := ⟨l.val, hl⟩
                if hr : 0 < r_cnt i then
                  let t' : Fin (r_cnt i) := ⟨(picks i).val, by have := (picks i).isLt; omega⟩
                  roundOut.voteSign (ePos ⟨i, t'⟩)
                else none
              else none
            let nextCounts : Fin M₀ → ℕ := fun i =>
              voteCounts i +
                if (if hi : i.val < L then
                      if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                    else true) then 1 else 0
            protoMap (fun rest => Fin.cons roundVote rest)
              (pairVotingLoopProto labels R a ha_pos ha_le ha_pow p_pilot activeMask tLeft nextCounts)
      else
        .halt (fun _ _ => none)

lemma pairVotingLoopProto_succ_pos {n L : ℕ} (labels : Fin L → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool)
    (tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ)
    (hm₀ : 1 ≤ ∑ i : Fin (max 2 L),
      if hi : i.val < L then
        if activeMask ⟨i.val, hi⟩ = true then
          pauliPositionCount (max 2 L) (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))) ^ (voteCounts j)) i
        else 0
      else 0) :
    let M₀ := max 2 L
    let r_cnt : Fin M₀ → ℕ := fun i =>
      if hi : i.val < L then
        if activeMask ⟨i.val, hi⟩ = true then
          pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))) ^ (voteCounts j)) i
        else 0
      else 0
    let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin (∑ i : Fin M₀, r_cnt i) :=
      Fintype.pauliRowsOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
    let P_pos : Fin (∑ i : Fin M₀, r_cnt i) → PauliString n := fun q =>
      if hi : (ePos.symm q).1.val < L then labels ⟨(ePos.symm q).1.val, hi⟩ else pauliId n
    let p_pos : Fin (∑ i : Fin M₀, r_cnt i) → ℝ := fun q =>
      if hi : (ePos.symm q).1.val < L then p_pilot ⟨(ePos.symm q).1.val, hi⟩ else 1
    pairVotingLoopProto labels R a ha_pos ha_le ha_pow p_pilot activeMask (tLeft + 1) voteCounts =
      protoBind (pairRoundProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos) (fun roundOut =>
        protoBind (offsetCellsProto (B := 2) M₀ (fun i => max 1 (r_cnt i)) (fun _ => le_max_left 1 _)) fun picks =>
          let roundVote : Fin L → Option Bool := fun l =>
            if hl : l.val < M₀ then
              let i : Fin M₀ := ⟨l.val, hl⟩
              if hr : 0 < r_cnt i then
                roundOut.voteSign (ePos ⟨i, ⟨(picks i).val, by have := (picks i).isLt; omega⟩⟩)
              else none
            else none
          let nextCounts : Fin M₀ → ℕ := fun i =>
            voteCounts i +
              if (if hi : i.val < L then
                    if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                  else true) then 1 else 0
          protoMap (fun rest => Fin.cons roundVote rest)
            (pairVotingLoopProto labels R a ha_pos ha_le ha_pow p_pilot activeMask tLeft nextCounts)) := by
  dsimp only [pairVotingLoopProto]; exact dite_eq_left hm₀

lemma pairVotingLoopProto_succ_neg {n L : ℕ} (labels : Fin L → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool)
    (tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ)
    (hm₀ : ¬ 1 ≤ ∑ i : Fin (max 2 L),
      if hi : i.val < L then
        if activeMask ⟨i.val, hi⟩ = true then
          pauliPositionCount (max 2 L) (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))) ^ (voteCounts j)) i
        else 0
      else 0) :
    pairVotingLoopProto labels R a ha_pos ha_le ha_pow p_pilot activeMask (tLeft + 1) voteCounts =
      .halt (fun _ _ => none) := by
  dsimp only [pairVotingLoopProto]; exact dite_eq_right hm₀

/-- Full single-run PairNoCap protocol (`app_full_pair.tex:6–56`):
    direct single-copy Pauli measurements if `M₀ ≤ a⁻²`, or Bell pilot + `T = 16 J / ν`
    weighted-voting rounds of `pairRoundProto` if `M₀ > a⁻²` (works for ALL `n : ℕ`!). -/
def pairRunProto {n M : ℕ} (_hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1) :
    AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2 :=
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
  let eL := labelSet.pauliLabelOrder
  let labels : Fin L → PauliString n := fun l => (eL.symm l).1
  let d := (pauliCommMatrix P).rank / 2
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
  if _hsmall : (M₀ : ℝ) ≤ a⁻¹ ^ 2 then
    let K_dir := max 1 (Nat.ceil (40 * (J : ℝ) / a ^ 2))
    protoMap (fun res : Fin L → Fin K_dir → Qubit =>
      mapBack fun l => (K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, if res l s' = 0 then (1 : ℝ) else -1)
      (protoSeq L fun l => protoRepeat K_dir (pauliDirectStep (labels l)))
  else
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
        (pairVotingLoopProto labels R a ha_pos ha_le ha_pow p_pilot activeMask T (fun _ : Fin (max 2 L) => 0))

set_option maxHeartbeats 2400000 in
/-- **Single-run two-copy empirical-square theorem (`app_full_pair.tex:48–56`):**
    for ALL `n : ℕ`, `M ≥ 2`, `P : Fin M → PauliString n`, `ε ∈ (0, 1)`, `pairRunProto` uses
    `≤ C_pair * ε⁻¹^4 * J * paperLog (2 + d₀)` copies (`B ≤ 2`) and fails with probability
    `< 4 * 2^(-8 J)` on EVERY `n`-qubit state `ρ`! -/
theorem prop_pair_run :
    ∃ (C_pair : ℝ), 0 < C_pair ∧
    ∀ {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
      {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1),
      let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
      let M₀ := max 2 labelSet.card
      let d₀ := (pauliCommMatrix P).rank / 2
      let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
        (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
      let prot := pairRunProto hM P ε hε0 hε1
      (∀ τ : AdaptiveBatchProtocol.Transcript prot,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          C_pair * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) ∧
      ∀ (ρ : MState (QubitVec n)),
        probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))|) <
          4 * (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) := by
  classical
  let C_pair : ℝ := (2 : ℝ) ^ 90 * pairLambda
  refine ⟨C_pair, by have := pairLambda_pos; positivity, ?_⟩
  intro n M hM P ε hε0 hε1 labelSet M₀ d₀ prm prot
  let L := labelSet.card
  let eL := labelSet.pauliLabelOrder
  let labels : Fin L → PauliString n := fun l => (eL.symm l).1
  let eps_eff := min ε (1 / 2)
  have heps0 : 0 < eps_eff := lt_min hε0 (by norm_num)
  have heps1 : eps_eff < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_le8 : prm.a ≤ 1 / 8 := le_trans prm.ha_le (by linarith [min_le_right ε (1 / 2 : ℝ)])
  have ha_pow : ∃ e : ℕ, prm.a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
  have hM₀_ge2 : 2 ≤ M₀ := le_max_left 2 L
  have hJ_ge1 : 1 ≤ prm.J := by rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have hR2 : 2 ≤ prm.hExp := prm.hhExp_ge2
  have hν_eq : prm.ν = 2 ^ prm.hExp := prm.hν_eq
  have hH_eq : prm.H = prm.ν ^ 2 := by
    rw [prm.hH_eq, prm.hν_eq, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hν_ge4 : 4 ≤ prm.ν := by
    rw [hν_eq]; calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ prm.hExp := Nat.pow_le_pow_right (by norm_num) hR2
  have ha_inv_le : prm.a⁻¹ ≤ 16 * ε⁻¹ := by
    have hgt : ε / 16 < prm.a := by
      have hmin : ε / 2 ≤ eps_eff := le_min (by linarith) (by linarith)
      linarith [prm.ha_ge]
    rw [inv_le_comm₀ ha_pos (by positivity)]
    have hrew : (16 * ε⁻¹)⁻¹ = ε / 16 := by field_simp [hε0.ne']
    rw [hrew]; exact hgt.le
  have hpb := pairParams_bounds ha_pos ha_le8 ha_pow
  have hpl_ge1 : 1 ≤ paperLog (2 + (d₀ : ℝ)) := paperLog_ge_one _
  have h2d_eq : (pauliCommMatrix P).rank = 2 * d₀ := by
    obtain ⟨k, hk⟩ := pauliCommMatrix_rank_even P
    dsimp only [d₀]; omega
  have h2d_le_L : 2 * d₀ ≤ M₀ := by
    have hrank_lab : (pauliCommMatrix labels).rank = (pauliCommMatrix P).rank := by
      apply le_antisymm
      · exact pauliCommMatrix_labels_rank_le P labels (fun l => by
          have := (Finset.mem_erase.mp (eL.symm l).2).2
          rcases Finset.mem_image.mp this with ⟨i, _, hi⟩; exact ⟨i, hi.symm⟩)
      · let A : Matrix (Fin M) (Fin L) (ZMod 2) := Matrix.of fun i l =>
          if hId : P i = pauliId n then 0
          else if l = eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩ then 1 else 0
        have hfac : pauliCommMatrix P = A * (pauliCommMatrix labels * Aᵀ) := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.of_apply]
          by_cases hi : P i = pauliId n
          · simp only [dite_eq_left hi, zero_mul, Finset.sum_const_zero]
            simp only [pauliCommMatrix, Matrix.of_apply, hi, pauliSymplectic_pauliId_left]
          · simp only [dite_eq_right hi]
            let li := eL ⟨P i, Finset.mem_erase.mpr ⟨hi, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩
            rw [Finset.sum_eq_single li]
            · dsimp only [li]; simp only [↓reduceIte, one_mul]
              by_cases hj : P j = pauliId n
              · simp only [dite_eq_left hj, mul_zero, Finset.sum_const_zero]
                simp only [pauliCommMatrix, Matrix.of_apply, hj]
                rw [pauliSymplectic_symm, pauliSymplectic_pauliId_left]
              · simp only [dite_eq_right hj]
                let lj := eL ⟨P j, Finset.mem_erase.mpr ⟨hj, Finset.mem_image_of_mem P (Finset.mem_univ j)⟩⟩
                rw [Finset.sum_eq_single lj]
                · simp [pauliCommMatrix, labels, lj]
                · intro l₂ _ hne
                  have hne' : l₂ ≠ eL ⟨P j, Finset.mem_erase.mpr ⟨hj, Finset.mem_image_of_mem P (Finset.mem_univ j)⟩⟩ := hne
                  simp [hne']
                · intro hm; exact False.elim (hm (Finset.mem_univ _))
            · intro l₁ _ hne
              have hne' : l₁ ≠ eL ⟨P i, Finset.mem_erase.mpr ⟨hi, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩ := hne
              simp [hne']
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
        rw [hfac]; exact (Matrix.rank_mul_le_right A _).trans (Matrix.rank_mul_le_left _ Aᵀ)
    have hle_L : (pauliCommMatrix labels).rank ≤ L := by
      have h := Matrix.rank_le_height (pauliCommMatrix labels)
      simpa [Fintype.card_fin] using h
    have : 2 * d₀ ≤ L := by omega
    exact this.trans (le_max_right 2 L)
  have hpow_z : (2 : ℝ) ^ (-(8 * (prm.J : ℝ))) = (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) := by
    rw [← Real.rpow_intCast]; congr 1; push_cast; ring
  by_cases hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2
  · -- Branch 1: Small list `M₀ ≤ a⁻²` (direct single-copy Pauli measurements!)
    let K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
    have hprot_eq : prot =
        protoMap (fun res : Fin L → Fin K_dir → Qubit =>
          fun i : Fin M =>
            if hId : P i = pauliId n then (1 : ℝ)
            else
              let l := eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩
              (K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, if res l s' = 0 then (1 : ℝ) else -1)
          (protoSeq L fun l => protoRepeat K_dir (pauliDirectStep (labels l))) := by
      dsimp only [prot, pairRunProto]; exact dite_eq_left hsmall
    constructor
    · intro τ
      have hcap : AdaptiveBatchProtocol.transcriptCopies τ ≤ L * K_dir := by
        refine transcriptCopies_le_nat_of_proto_eq hprot_eq (L * K_dir) (fun τ' => ?_) τ
        rw [protoMap_transcriptCopies]
        exact (protoSeq_copies_le L _ (fun _ => K_dir)
          (fun l τl => (protoRepeat_copies_le K_dir (pauliDirectStep (labels l))
            (fun τ1 => (singleCopyStep_copies _ τ1).le) τl).trans_eq (by ring)) _).trans_eq (by simp)
      have hK_le : (K_dir : ℝ) ≤ 41 * (prm.J : ℝ) * prm.a⁻¹ ^ 2 := by
        have hbig : (1 : ℝ) ≤ 40 * (prm.J : ℝ) / prm.a ^ 2 := by
          have hJ1 : (1 : ℝ) ≤ (prm.J : ℝ) := by exact_mod_cast hJ_ge1
          rw [le_div_iff₀ (sq_pos_of_pos ha_pos)]; nlinarith [ha_pos, ha_le8]
        have hpos : 1 ≤ Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
        dsimp only [K_dir]; rw [max_eq_right hpos]
        have hlt := (Nat.ceil_lt_add_one (by linarith : 0 ≤ 40 * (prm.J : ℝ) / prm.a ^ 2)).le
        have hrew : 40 * (prm.J : ℝ) / prm.a ^ 2 = 40 * (prm.J : ℝ) * prm.a⁻¹ ^ 2 := by field_simp [ha_pos.ne']
        rw [hrew] at hlt ⊢
        have h1 : (1 : ℝ) ≤ (prm.J : ℝ) * prm.a⁻¹ ^ 2 := by
          have hJ1 : (1 : ℝ) ≤ (prm.J : ℝ) := by exact_mod_cast hJ_ge1
          have ha1 : (1 : ℝ) ≤ prm.a⁻¹ := (one_le_inv₀ ha_pos).mpr (by linarith)
          nlinarith [sq_nonneg prm.a⁻¹]
        linarith
      have hL_le : (L : ℝ) ≤ prm.a⁻¹ ^ 2 := le_trans (by exact_mod_cast le_max_right 2 L) hsmall
      have ha4 : prm.a⁻¹ ^ 4 ≤ (16 : ℝ) ^ 4 * ε⁻¹ ^ 4 := by
        calc prm.a⁻¹ ^ 4 ≤ (16 * ε⁻¹) ^ 4 := pow_le_pow_left₀ (by positivity) ha_inv_le 4
          _ = 16 ^ 4 * ε⁻¹ ^ 4 := by ring
      have htr_r : (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤ (L : ℝ) * (K_dir : ℝ) := by exact_mod_cast hcap
      calc (AdaptiveBatchProtocol.transcriptCopies τ : ℝ)
          ≤ (L : ℝ) * (K_dir : ℝ) := htr_r
        _ ≤ prm.a⁻¹ ^ 2 * (41 * (prm.J : ℝ) * prm.a⁻¹ ^ 2) :=
            mul_le_mul hL_le hK_le (Nat.cast_nonneg _) (by positivity)
        _ = 41 * prm.a⁻¹ ^ 4 * (prm.J : ℝ) := by ring
        _ ≤ 41 * (16 ^ 4 * ε⁻¹ ^ 4) * (prm.J : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha4 (by norm_num)) (Nat.cast_nonneg _)
        _ ≤ C_pair * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
            have hC : 41 * (16 : ℝ) ^ 4 ≤ C_pair := by
              dsimp only [C_pair]; nlinarith [pairLambda_ge_2_36]
            have hfac : 0 ≤ ε⁻¹ ^ 4 * (prm.J : ℝ) := by positivity
            calc 41 * (16 ^ 4 * ε⁻¹ ^ 4) * (prm.J : ℝ)
                = (41 * (16 : ℝ) ^ 4) * (ε⁻¹ ^ 4 * (prm.J : ℝ)) * 1 := by ring
              _ ≤ C_pair * (ε⁻¹ ^ 4 * (prm.J : ℝ)) * paperLog (2 + (d₀ : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hC hfac) hpl_ge1 (by norm_num)
                    (by have := pairLambda_pos; dsimp only [C_pair]; positivity)
              _ = C_pair * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by ring
    · intro ρ
      rw [probEvent_eq_of_proto_eq hprot_eq (AdaptiveBatchProtocol.iidSupply ρ)
            (fun est => ∃ i : Fin M, ε < |est i - ρ.exp_val (pauliHerm (P i))|),
          protoMap_probEvent_out (E := fun est : Fin M → ℝ => ∃ i : Fin M, ε < |est i - ρ.exp_val (pauliHerm (P i))|),
          probEvent_transcript_eq_output (E := fun res : Fin L → Fin K_dir → Qubit =>
            ∃ i : Fin M, ε < |(if hId : P i = pauliId n then (1 : ℝ)
              else (K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, if res (eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩) s' = 0 then (1 : ℝ) else -1) -
              ρ.exp_val (pauliHerm (P i))|),
          protoSeq_outputLaw]
      let μ_dir := probProdPi fun l : Fin L =>
        AdaptiveBatchProtocol.outputLaw (protoRepeat K_dir (pauliDirectStep (labels l))) (AdaptiveBatchProtocol.iidSupply ρ)
      have hsub : probEvent μ_dir (fun res => ∃ i : Fin M, ε < |(if hId : P i = pauliId n then (1 : ℝ)
            else (K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, if res (eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩) s' = 0 then (1 : ℝ) else -1) -
            ρ.exp_val (pauliHerm (P i))|) ≤
          probEvent μ_dir (fun res => ∃ l : Fin L, ε < |(K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, (if res l s' = 0 then (1 : ℝ) else -1) -
            ρ.exp_val (pauliHerm (labels l))|) := by
        refine probEvent_mono μ_dir fun res ⟨i, hi⟩ => ?_
        by_cases hId : P i = pauliId n
        · exfalso
          have h1 : ρ.exp_val (pauliHerm (P i)) = 1 := by rw [hId]; exact pauliHerm_pauliId_exp_val ρ
          simp only [dite_eq_left hId, h1, sub_self, abs_zero] at hi; linarith
        · refine ⟨eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩, ?_⟩
          simp only [dite_eq_right hId] at hi
          have hlab : labels (eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩) = P i := by
            simp [labels, eL]
          rwa [hlab]
      have hunion : probEvent μ_dir (fun res => ∃ l : Fin L, ε < |(K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, (if res l s' = 0 then (1 : ℝ) else -1) -
            ρ.exp_val (pauliHerm (labels l))|) ≤
          ∑ l : Fin L, probEvent (AdaptiveBatchProtocol.outputLaw (protoRepeat K_dir (pauliDirectStep (labels l))) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun xs => ε < |(K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, (if xs s' = 0 then (1 : ℝ) else -1) - ρ.exp_val (pauliHerm (labels l))|) := by
        have h1 : probEvent μ_dir (fun res => ∃ l : Fin L, ε < |(K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, (if res l s' = 0 then (1 : ℝ) else -1) -
              ρ.exp_val (pauliHerm (labels l))|) ≤
            ∑ l : Fin L, probEvent μ_dir (fun res => ε < |(K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, (if res l s' = 0 then (1 : ℝ) else -1) -
              ρ.exp_val (pauliHerm (labels l))|) := by
          rw [probEvent_eq_expect]
          simp_rw [probEvent_eq_expect]
          have hpt : ∀ res : Fin L → Fin K_dir → Qubit,
              (if ∃ l : Fin L, ε < |(K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, (if res l s' = 0 then (1 : ℝ) else -1) - ρ.exp_val (pauliHerm (labels l))| then (1 : ℝ) else 0) ≤
              ∑ l : Fin L, if ε < |(K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, (if res l s' = 0 then (1 : ℝ) else -1) - ρ.exp_val (pauliHerm (labels l))| then (1 : ℝ) else 0 := fun res => by
            split_ifs with hex
            · rcases hex with ⟨l₀, hl₀⟩
              calc (1 : ℝ) = if ε < |(K_dir : ℝ)⁻¹ * ∑ s', (if res l₀ s' = 0 then (1 : ℝ) else -1) - ρ.exp_val (pauliHerm (labels l₀))| then (1 : ℝ) else 0 := (ite_eq_left hl₀).symm
                _ ≤ _ := Finset.single_le_sum (f := fun l : Fin L => if ε < |(K_dir : ℝ)⁻¹ * ∑ s', (if res l s' = 0 then (1 : ℝ) else -1) - ρ.exp_val (pauliHerm (labels l))| then (1 : ℝ) else 0)
                    (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ l₀)
            · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          refine (probExpect_mono μ_dir hpt).trans_eq ?_
          unfold probExpect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        refine h1.trans_eq (Finset.sum_congr rfl fun l _ => ?_)
        rw [probEvent_eq_expect, probEvent_eq_expect]
        exact pair_probExpect_prodPi_coord (fun j => AdaptiveBatchProtocol.outputLaw (protoRepeat K_dir (pauliDirectStep (labels j))) (AdaptiveBatchProtocol.iidSupply ρ)) l
          (fun x : Fin K_dir → Qubit => if ε < |(K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, (if x s' = 0 then (1 : ℝ) else -1) - ρ.exp_val (pauliHerm (labels l))| then (1 : ℝ) else 0)
      have hper_l : ∀ l : Fin L,
          probEvent (AdaptiveBatchProtocol.outputLaw (protoRepeat K_dir (pauliDirectStep (labels l))) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun xs => ε < |(K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, (if xs s' = 0 then (1 : ℝ) else -1) - ρ.exp_val (pauliHerm (labels l))|) ≤
          2 * Real.exp (-20 * (prm.J : ℝ)) := fun l => by
        rw [protoRepeat_outputLaw]
        have hstep_law : AdaptiveBatchProtocol.outputLaw (pauliDirectStep (labels l)) (AdaptiveBatchProtocol.iidSupply ρ) =
            (pauliPOVM (labels l)).measure ρ := singleCopyStep_outputLaw (pauliPOVM (labels l)) ρ
        simp_rw [hstep_law]
        have hmean : probExpect ((pauliPOVM (labels l)).measure ρ) (fun b : Qubit => if b = 0 then (1 : ℝ) else -1) =
            ρ.exp_val (pauliHerm (labels l)) :=
          pauliPOVM_expect ρ (labels l)
        have hK_pos : 0 < K_dir := le_max_left 1 _
        have hK_rpos : (0 : ℝ) < (K_dir : ℝ) := Nat.cast_pos.mpr hK_pos
        have hhoef := hoeffding_finset_two_sided (fun _ : Fin K_dir => (pauliPOVM (labels l)).measure ρ)
          (fun _ b => if b = 0 then (1 : ℝ) else -1) (fun _ => -1) (fun _ => 1)
          (fun _ b => by split_ifs <;> norm_num) (t := (K_dir : ℝ) * ε) (by positivity)
          (by simp [Finset.sum_const, nsmul_eq_mul]; positivity)
        have hmono : probEvent (probProdPi fun _ : Fin K_dir => (pauliPOVM (labels l)).measure ρ)
              (fun xs => ε < |(K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, (if xs s' = 0 then (1 : ℝ) else -1) - ρ.exp_val (pauliHerm (labels l))|) ≤
            probEvent (probProdPi fun _ : Fin K_dir => (pauliPOVM (labels l)).measure ρ)
              (fun xs => (K_dir : ℝ) * ε ≤ |∑ s' : Fin K_dir, ((if xs s' = 0 then (1 : ℝ) else -1) - probExpect ((pauliPOVM (labels l)).measure ρ) (fun b => if b = 0 then (1 : ℝ) else -1))|) := by
          refine probEvent_mono _ fun xs hlt => ?_
          rw [hmean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hrew : (∑ s' : Fin K_dir, if xs s' = 0 then (1 : ℝ) else -1) - (K_dir : ℝ) * ρ.exp_val (pauliHerm (labels l)) =
              (K_dir : ℝ) * ((K_dir : ℝ)⁻¹ * (∑ s' : Fin K_dir, if xs s' = 0 then (1 : ℝ) else -1) - ρ.exp_val (pauliHerm (labels l))) := by
            field_simp [hK_rpos.ne']
          rw [hrew, abs_mul, abs_of_pos hK_rpos]
          exact mul_le_mul_of_nonneg_left hlt.le hK_rpos.le
        refine (hmono.trans hhoef).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hsum4 : ∑ _s' : Fin K_dir, ((1 : ℝ) - -1) ^ 2 = 4 * (K_dir : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        rw [hsum4]
        have hK_ge : 40 * (prm.J : ℝ) / prm.a ^ 2 ≤ (K_dir : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
        have hε_ge : 4 * prm.a ≤ ε := by linarith [prm.ha_le, min_le_left ε (1 / 2 : ℝ)]
        have hε2_ge : 16 * prm.a ^ 2 ≤ ε ^ 2 := by nlinarith [ha_pos]
        have hrew : -2 * ((K_dir : ℝ) * ε) ^ 2 / (4 * (K_dir : ℝ)) = -(K_dir : ℝ) * ε ^ 2 / 2 := by
          field_simp [hK_rpos.ne']; ring
        rw [hrew]
        have hKε2 : 40 * (prm.J : ℝ) ≤ (K_dir : ℝ) * prm.a ^ 2 := (div_le_iff₀ (sq_pos_of_pos ha_pos)).mp hK_ge
        nlinarith [hKε2, hε2_ge, hK_rpos]
      have hL_le_2J : (L : ℝ) ≤ (2 : ℝ) ^ prm.J / 2 := by
        have h1 : 2 * (prm.M₀ : ℝ) + 2 ≤ (2 : ℝ) ^ (prm.J : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le one_le_two prm.hJ_ge
          rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at this
        rw [Real.rpow_natCast] at h1
        have hLM : (L : ℝ) ≤ (prm.M₀ : ℝ) := by
          rw [prm.hM₀_eq]; exact_mod_cast (le_max_right 2 L).trans (le_max_right 2 M₀)
        linarith
      have hexp_le : Real.exp (-20 * (prm.J : ℝ)) ≤ (2 : ℝ) ^ (-(20 * (prm.J : ℤ))) := by
        have hln2 : Real.log 2 < 1 := lt_trans log_two_lt_seven_tenths (by norm_num)
        have h2 : (2 : ℝ) ^ (-(20 * (prm.J : ℤ))) = Real.exp (-(20 * (prm.J : ℝ) * Real.log 2)) := by
          rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          push_cast; ring_nf
        rw [h2]; exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) prm.J])
      calc probEvent _ _ ≤ ∑ l : Fin L, 2 * Real.exp (-20 * (prm.J : ℝ)) :=
            (hsub.trans hunion).trans (Finset.sum_le_sum fun l _ => hper_l l)
        _ = (L : ℝ) * (2 * Real.exp (-20 * (prm.J : ℝ))) := by simp
        _ ≤ ((2 : ℝ) ^ prm.J / 2) * (2 * (2 : ℝ) ^ (-(20 * (prm.J : ℤ)))) :=
            mul_le_mul hL_le_2J (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (-(19 * (prm.J : ℤ))) := by
            rw [show ((2 : ℝ) ^ prm.J / 2) * (2 * (2 : ℝ) ^ (-(20 * (prm.J : ℤ)))) =
              (2 : ℝ) ^ prm.J * (2 : ℝ) ^ (-(20 * (prm.J : ℤ))) by ring,
              ← zpow_natCast (2 : ℝ) prm.J, ← zpow_add₀ (by norm_num)]
            congr 1; ring
        _ < 4 * (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) := by
            have hle : (2 : ℝ) ^ (-(19 * (prm.J : ℤ))) ≤ (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) :=
              zpow_le_zpow_right₀ one_le_two (by omega)
            linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) by positivity]
  · -- Branch 2: Large list `M₀ > a⁻² ≥ 64` (NO `4 ≤ n` restriction needed for PairNoCap!)
    push Not at hsmall
    have hM64 : 64 < M₀ := by
      have ha_inv8 : (8 : ℝ) ≤ prm.a⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) ha_pos]; linarith [ha_le8]
      have h64 : (64 : ℝ) < (M₀ : ℝ) := by nlinarith
      exact_mod_cast h64
    have hM₀_prm : prm.M₀ = M₀ := prm.hM₀_eq.trans (max_eq_right hM₀_ge2)
    have h2d_le_M : 2 * d₀ ≤ M₀ := h2d_le_L
    have hdiv := pairNoCapParams_rank_div prm h2d_le_M
    have hJ16 : 16 ≤ prm.J := (hdiv.2.2 (by rwa [hM₀_prm])).1
    have hHJ : prm.H ≤ prm.J := (hdiv.2.2 (by rwa [hM₀_prm])).2.1
    have hν_dvd : prm.ν ∣ prm.J := (hdiv.2.2 (by rwa [hM₀_prm])).2.2
    let T := 16 * prm.J / prm.ν
    have hνT : prm.ν * T = 16 * prm.J := Nat.mul_div_cancel' (dvd_mul_of_dvd_right hν_dvd 16)
    have h4T : 4 ∣ T := by
      obtain ⟨q, hq⟩ := hν_dvd
      refine ⟨4 * q, ?_⟩
      have hν_pos : 0 < prm.ν := by omega
      dsimp only [T]
      rw [hq, show 16 * (prm.ν * q) = prm.ν * (4 * (4 * q)) by ring, Nat.mul_div_cancel_left _ hν_pos]
    have h2H : (d₀ : ℝ) ≤ (2 : ℝ) ^ ((2 ^ prm.hExp) ^ 2) := by
      have hlog : Real.logb 2 (1 + (d₀ : ℝ)) ≤ (prm.H : ℝ) := le_trans (le_max_right _ _) prm.hH_ge
      have h1 : 1 + (d₀ : ℝ) ≤ (2 : ℝ) ^ (prm.H : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le one_le_two hlog
        rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at this
      rw [Real.rpow_natCast, hH_eq, hν_eq] at h1
      linarith
    have hprot_eq : prot =
        protoBind (protoRepeat (pauliV prm.a prm.J) (bellPilotStep n)) (fun pilotOuts =>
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
            (pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask T (fun _ : Fin M₀ => 0))) := by
      dsimp only [prot, pairRunProto]; rw [dite_eq_right (not_le.mpr hsmall)]
    constructor
    · -- (1) Copy bound `≤ C_pair * ε⁻¹^4 * J * paperLog (2 + d₀)`
      intro τ
      have hloop_cap : ∀ (p_pil : Fin L → ℝ) (act : Fin L → Bool) (tLeft : ℕ) (vc : Fin M₀ → ℕ)
          (τl : AdaptiveBatchProtocol.Transcript (pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pil act tLeft vc)),
          AdaptiveBatchProtocol.transcriptCopies τl ≤ tLeft * (9 * pairN prm.a * prm.ν ^ 3) := by
        intro p_pil act tLeft; induction tLeft with
        | zero => intro vc τl; cases τl; change 0 ≤ _; exact Nat.zero_le _
        | succ tLeft ih =>
          intro vc τl
          by_cases hm₀ : 1 ≤ ∑ i : Fin M₀, if hi : i.val < L then if act ⟨i.val, hi⟩ = true then
              pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0
          · refine (transcriptCopies_le_nat_of_proto_eq
              (pairVotingLoopProto_succ_pos labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pil act tLeft vc hm₀)
              (9 * pairN prm.a * prm.ν ^ 3 + tLeft * (9 * pairN prm.a * prm.ν ^ 3)) (fun τ' => ?_) τl).trans_eq (by ring)
            refine protoBind_transcriptCopies_le _ _ (fun τr => ?_) (fun _ τ2 => ?_) τ'
            · let r_c : Fin M₀ → ℕ := fun i =>
                if hi : i.val < L then if act ⟨i.val, hi⟩ = true then
                  pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0
              let eP : (Σ i : Fin M₀, Fin (r_c i)) ≃ Fin (∑ i : Fin M₀, r_c i) :=
                Fintype.pauliRowsOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
              let P_r : Fin (∑ i : Fin M₀, r_c i) → PauliString n := fun q =>
                if hi : (eP.symm q).1.val < L then labels ⟨(eP.symm q).1.val, hi⟩ else pauliId n
              let p_r : Fin (∑ i : Fin M₀, r_c i) → ℝ := fun q =>
                if hi : (eP.symm q).1.val < L then p_pil ⟨(eP.symm q).1.val, hi⟩ else 1
              exact (lem_pair_retry_tree hm₀ hR2 P h2d_eq P_r (fun q => by
                dsimp only [P_r]; split_ifs with hi
                · have := (Finset.mem_erase.mp (eL.symm ⟨_, hi⟩).2).2
                  rcases Finset.mem_image.mp this with ⟨j, _, hj⟩; exact ⟨j, hj.symm⟩
                · exfalso; have := (eP.symm q).2.isLt; dsimp only [r_c] at this; simp [hi] at this)
                prm.a ha_pos ha_le8 ha_pow h2H p_r).1 τr |>.1.trans_eq (by rw [hν_eq])
            · refine (protoBind_transcriptCopies_le _ _ (fun τp => (offsetCellsProto_copies _ _ _ τp).le)
                (fun _ τrest => by rw [protoMap_transcriptCopies]; exact ih _ _) τ2).trans_eq (by omega)
          · have h0 : AdaptiveBatchProtocol.transcriptCopies τl ≤ 0 :=
              transcriptCopies_le_nat_of_proto_eq
                (pairVotingLoopProto_succ_neg labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pil act tLeft vc hm₀)
                0 (fun _ => le_rfl) τl
            omega
      have htot_nat : AdaptiveBatchProtocol.transcriptCopies τ ≤
          2 * pauliV prm.a prm.J + T * (9 * pairN prm.a * prm.ν ^ 3) := by
        refine transcriptCopies_le_nat_of_proto_eq hprot_eq _ (fun τ' => ?_) τ
        refine protoBind_transcriptCopies_le _ _ (fun τp => ?_) (fun _ τv => ?_) τ'
        · exact (protoRepeat_copies_le (pauliV prm.a prm.J) (bellPilotStep n)
            (fun τ1 => (twoCopyStep_copies _ τ1).le) τp).trans_eq (by ring)
        · rw [protoMap_transcriptCopies]; exact hloop_cap _ _ T _ _
      have htot_r : (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          2 * (pauliV prm.a prm.J : ℝ) + (T : ℝ) * (9 * (pairN prm.a : ℝ) * (prm.ν : ℝ) ^ 3) := by
        exact_mod_cast htot_nat
      have hVJ_le : 2 * (pauliV prm.a prm.J : ℝ) ≤ (16384 / pauliC1 ^ 2) * (prm.J : ℝ) * prm.a⁻¹ ^ 4 := by
        have h1 := (hpb.2.2.2.2.2.2 prm.J hJ_ge1).2
        linarith [show 2 * ((8192 / pauliC1 ^ 2) * (prm.J : ℝ) * prm.a⁻¹ ^ 4) =
          (16384 / pauliC1 ^ 2) * (prm.J : ℝ) * prm.a⁻¹ ^ 4 by ring]
      have hTν3 : (T : ℝ) * (prm.ν : ℝ) ^ 3 = 16 * (prm.J : ℝ) * (prm.H : ℝ) := by
        have h1 : (prm.ν : ℝ) * (T : ℝ) = 16 * (prm.J : ℝ) := by exact_mod_cast hνT
        have h2 : (prm.H : ℝ) = (prm.ν : ℝ) ^ 2 := by exact_mod_cast hH_eq
        calc (T : ℝ) * (prm.ν : ℝ) ^ 3 = ((prm.ν : ℝ) * (T : ℝ)) * (prm.ν : ℝ) ^ 2 := by ring
          _ = 16 * (prm.J : ℝ) * (prm.H : ℝ) := by rw [h1, h2]
      have hloop_r : (T : ℝ) * (9 * (pairN prm.a : ℝ) * (prm.ν : ℝ) ^ 3) ≤
          (144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
        calc (T : ℝ) * (9 * (pairN prm.a : ℝ) * (prm.ν : ℝ) ^ 3)
            = 9 * (pairN prm.a : ℝ) * ((T : ℝ) * (prm.ν : ℝ) ^ 3) := by ring
          _ = 144 * (pairN prm.a : ℝ) * (prm.J : ℝ) * (prm.H : ℝ) := by rw [hTν3]; ring
          _ ≤ 144 * ((2 : ℝ) ^ 55 * pairLambda * prm.a⁻¹ ^ 4) * (prm.J : ℝ) * (64 * paperLog (2 + (d₀ : ℝ))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpb.2.2.2.2.2.1 (by norm_num)) (Nat.cast_nonneg _))
                prm.hH_le (Nat.cast_nonneg _) (by have := pairLambda_pos; positivity)
          _ = (144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by ring
      have ha4 : prm.a⁻¹ ^ 4 ≤ (16 : ℝ) ^ 4 * ε⁻¹ ^ 4 := by
        calc prm.a⁻¹ ^ 4 ≤ (16 * ε⁻¹) ^ 4 := pow_le_pow_left₀ (by positivity) ha_inv_le 4
          _ = 16 ^ 4 * ε⁻¹ ^ 4 := by ring
      have hconst_sum : (16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * (16 : ℝ) ^ 4 ≤ C_pair := by
        have h1 : 16384 / pauliC1 ^ 2 = (2 : ℝ) ^ 46 := by unfold pauliC1; norm_num
        rw [h1]; dsimp only [C_pair]; nlinarith [pairLambda_ge_2_36]
      have hVJ_fac : 2 * (pauliV prm.a prm.J : ℝ) ≤ (16384 / pauliC1 ^ 2) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
        have hnn : 0 ≤ (16384 / pauliC1 ^ 2) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) := by have := pauliC1_pos; positivity
        nlinarith [hVJ_le, hpl_ge1]
      have hsum_a4 : (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          (16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
        linarith
      calc (AdaptiveBatchProtocol.transcriptCopies τ : ℝ)
          ≤ (16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := hsum_a4
        _ ≤ (16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * (16 ^ 4 * ε⁻¹ ^ 4) * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha4 ?_) (Nat.cast_nonneg _)) (by linarith)
            have := pauliC1_pos; have := pairLambda_pos; positivity
        _ = ((16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * (16 : ℝ) ^ 4) * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by ring
        _ ≤ C_pair * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_sum (by positivity)) (Nat.cast_nonneg _)) (by linarith)
    · -- (2) Statistical error `< 4 * 2^(-8 J)` via `bell_pilot_screening` + `prop_pauli_run_of_round`!
      intro ρ
      rw [probEvent_eq_of_proto_eq hprot_eq (AdaptiveBatchProtocol.iidSupply ρ)
            (fun est => ∃ i : Fin M, ε < |est i - ρ.exp_val (pauliHerm (P i))|),
          protoBind_probEvent_out (E := fun est : Fin M → ℝ => ∃ i : Fin M, ε < |est i - ρ.exp_val (pauliHerm (P i))|)]
      have hJ_nat : 2 * max 2 L + 2 ≤ 2 ^ prm.J := by
        have h1 : 2 * (prm.M₀ : ℝ) + 2 ≤ (2 : ℝ) ^ (prm.J : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le one_le_two prm.hJ_ge
          rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at this
        rw [Real.rpow_natCast, hM₀_prm] at h1
        exact_mod_cast h1
      have hscr := pauli_pilot_screening ρ (fun _ => 1) P labels
        (fun l₁ l₂ h => by
          have : (eL.symm l₁ : {Q : PauliString n // Q ∈ labelSet}).1 = (eL.symm l₂).1 := h
          exact eL.symm.injective (Subtype.ext this))
        (fun l => (Finset.mem_erase.mp (eL.symm l).2).1)
        ⟨prm.jExp, prm.hjExp_pos, prm.hJ_eq⟩ hJ_nat
        (lt_min hε0 (by norm_num)) (min_le_right _ _) ha_pos
        (show prm.a ≤ eps_eff / 4 by linarith [prm.ha_le])
        pauliEta0_pos pauliEta0_le pauliC1_pos pauliC1_le
        (K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2)))
        (le_max_left 1 _) (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _)))
        (le_max_left 1 _) (hpb.2.2.2.2.2.2 prm.J hJ_ge1).1
      have hpilot_ok_bound : ∀ (pilotOuts : Fin (pauliV prm.a prm.J) → (Fin n → Qubit × Qubit)),
          let p_pilot : Fin L → ℝ := fun l =>
            (pauliV prm.a prm.J : ℝ)⁻¹ * ∑ s' : Fin (pauliV prm.a prm.J), bellPauliSign (labels l) (pilotOuts s') / 4
          let activeMask : Fin L → Bool := fun l => decide (2 * prm.a ^ 2 ≤ p_pilot l)
          (∀ l : Fin L, |p_pilot l - (ρ.exp_val (singleTestOp (labels l))) ^ 2| ≤ pauliEta0 * prm.a ^ 2) →
          probEvent (AdaptiveBatchProtocol.transcriptLaw
              (protoMap (fun (roundVotes : Fin T → Fin L → Option Bool) (i : Fin M) =>
                if hId : P i = pauliId n then (1 : ℝ)
                else
                  let l := eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩
                  if activeMask l = false then 0
                  else
                    let posVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card
                    let negVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card
                    let sgn : ℝ := if negVotes ≤ posVotes then 1 else -1
                    sgn * (prm.a * (Int.floor (2 * Real.sqrt (p_pilot l) / prm.a) : ℝ)))
                (pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask T (fun _ : Fin M₀ => 0)))
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))|) ≤
          (2 : ℝ) ^ (-(8 * (prm.J : ℝ))) := by
        intro pilotOuts p_pilot activeMask hpil_ok
        let loopP := pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask T (fun _ : Fin M₀ => 0)
        rw [protoMap_probEvent_out (E := fun est : Fin M → ℝ => ∃ i : Fin M, ε < |est i - ρ.exp_val (pauliHerm (P i))|)]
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
        let Q_inv2 : ℝ := ((2 : ℝ) ^ prm.ν) ^ (-(2 : ℤ))
        have hQ2_eq : ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) = Q_inv2 := by
          have hν_z : (prm.ν : ℤ) = (2 ^ prm.hExp : ℤ) := by exact_mod_cast hν_eq
          dsimp only [Q_inv2]; rw [← hν_z, ← zpow_natCast (2 : ℝ) prm.ν, ← _root_.zpow_mul]; congr 1; ring
        have hQ2_pos : 0 < Q_inv2 := by dsimp only [Q_inv2]; positivity
        -- Weight decay induction on `tLeft`!
        have hweight_ind : ∀ (tLeft : ℕ) (vc : Fin M₀ → ℕ) (k_r : ℕ), k_r < tLeft →
            probExpect (AdaptiveBatchProtocol.transcriptLaw
                (pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask tLeft vc)
                (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                (Finset.univ.filter fun s : Fin tLeft => s.val < k_r + 1 ∧
                  (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                    (AdaptiveBatchProtocol.transcriptOut τ s ⟨i.val, hi⟩).isSome else true else true) = true).card)) ≤
            3 * Q_inv2 * probExpect (AdaptiveBatchProtocol.transcriptLaw
                (pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask tLeft vc)
                (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                (Finset.univ.filter fun s : Fin tLeft => s.val < k_r ∧
                  (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                    (AdaptiveBatchProtocol.transcriptOut τ s ⟨i.val, hi⟩).isSome else true else true) = true).card)) := by
          intro tLeft; induction tLeft with
          | zero => intro _ k_r hk; omega
          | succ tLeft ih =>
            intro vc k_r hk_lt
            let wVec : Fin M₀ → ℝ := fun i => Q_inv2 ^ (vc i)
            let W_sum : ℝ := ∑ i : Fin M₀, wVec i
            have hw_nn : ∀ i : Fin M₀, 0 ≤ wVec i := fun i => by dsimp only [wVec]; positivity
            have hW_pos : 0 < W_sum := by
              have h0 : (⟨0, by omega⟩ : Fin M₀) ∈ Finset.univ := Finset.mem_univ _
              exact lt_of_lt_of_le (by dsimp only [wVec]; positivity) (Finset.single_le_sum (fun i _ => hw_nn i) h0)
            have hpc := pauliPositionCount_spec (show 1 ≤ M₀ by omega) wVec hw_nn hW_pos
            have hpc_pos : ∀ i : Fin M₀, 1 ≤ pauliPositionCount M₀ wVec i := fun i => by
              have h1 := hpc.1 i
              have hw_pos : 0 < wVec i := by dsimp only [wVec]; positivity
              by_contra h0; have hz : pauliPositionCount M₀ wVec i = 0 := by omega
              rw [hz] at h1; simp at h1; linarith
            by_cases hk0 : k_r = 0
            · subst hk0
              by_cases hm₀ : 1 ≤ ∑ i : Fin M₀, if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                  pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0
              · have hlp_eq := pairVotingLoopProto_succ_pos labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask tLeft vc hm₀
                rw [probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                    probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 0 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card))]
                let r_cnt : Fin M₀ → ℕ := fun i =>
                  if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                    pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0
                let m₀ := ∑ i : Fin M₀, r_cnt i
                let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀ :=
                  Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
                let P_round : Fin m₀ → PauliString n := fun q =>
                  if hi : (ePos.symm q).1.val < L then labels ⟨(ePos.symm q).1.val, hi⟩ else pauliId n
                let p_round : Fin m₀ → ℝ := fun q =>
                  if hi : (ePos.symm q).1.val < L then p_pilot ⟨(ePos.symm q).1.val, hi⟩ else 1
                have hm₀_le : m₀ ≤ 2 * M₀ := by
                  have hw_eq : (fun j : Fin M₀ => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) = wVec :=
                    funext fun j => by dsimp only [wVec]; rw [hQ2_eq]
                  dsimp only [m₀, r_cnt]; rw [hw_eq]
                  exact (Finset.sum_le_sum fun i _ => by split_ifs <;> omega).trans hpc.2
                have hRHS_eq : probExpect (AdaptiveBatchProtocol.transcriptLaw
                      (protoBind (pairRoundProto P_round prm.hExp prm.a ha_pos ha_le8 ha_pow hm₀ p_round) fun roundOut =>
                        protoBind (offsetCellsProto (B := 2) M₀ (fun i => max 1 (r_cnt i)) (fun _ => le_max_left 1 _)) fun picks =>
                          let roundVote : Fin L → Option Bool := fun l =>
                            if hl : l.val < M₀ then
                              let i : Fin M₀ := ⟨l.val, hl⟩
                              if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨(picks i).val, by have := (picks i).isLt; omega⟩⟩) else none
                            else none
                          let nextCounts : Fin M₀ → ℕ := fun i =>
                            vc i + if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true else true) then 1 else 0
                          protoMap (fun rest => @Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote rest)
                            (pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask tLeft nextCounts))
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
                have hrt_all := lem_pair_retry_tree hm₀ hR2 P h2d_eq P_round (fun q => by
                  dsimp only [P_round]; split_ifs with hi
                  · have := (Finset.mem_erase.mp (eL.symm ⟨_, hi⟩).2).2
                    rcases Finset.mem_image.mp this with ⟨j, _, hj⟩; exact ⟨j, hj.symm⟩
                  · exfalso; have := (ePos.symm q).2.isLt; dsimp only [r_cnt] at this; simp [hi] at this)
                  prm.a ha_pos ha_le8 ha_pow h2H p_round
                -- Condition on `τr`, average over uniform independent `picks` from `offsetCellsProto`!
                have hper_r : ∀ τr : AdaptiveBatchProtocol.Transcript (pairRoundProto P_round prm.hExp prm.a ha_pos ha_le8 ha_pow hm₀ p_round),
                    let roundOut := AdaptiveBatchProtocol.transcriptOut τr
                    probExpect (AdaptiveBatchProtocol.transcriptLaw
                        (protoBind (offsetCellsProto (B := 2) M₀ (fun i => max 1 (r_cnt i)) (fun _ => le_max_left 1 _)) fun picks =>
                          let roundVote : Fin L → Option Bool := fun l =>
                            if hl : l.val < M₀ then
                              let i : Fin M₀ := ⟨l.val, hl⟩
                              if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨(picks i).val, by have := (picks i).isLt; omega⟩⟩) else none
                            else none
                          let nextCounts : Fin M₀ → ℕ := fun i =>
                            vc i + if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true else true) then 1 else 0
                          protoMap (fun rest => @Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote rest)
                            (pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask tLeft nextCounts))
                        (AdaptiveBatchProtocol.iidSupply ρ))
                      (fun τ2 => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (AdaptiveBatchProtocol.transcriptOut τ2 s ⟨i.val, hi⟩).isSome else true else true) = true).card)) ≤
                    Q_inv2 * W_sum + (W_sum / (M₀ : ℝ)) * (roundOut.missed.card : ℝ) := by
                  intro τr roundOut
                  rw [protoBind_probExpect_out (g := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                    ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                      (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card))]
                  let f_p : AdaptiveBatchProtocol.Transcript (offsetCellsProto (d := QubitVec n) (B := 2) M₀ (fun i => max 1 (r_cnt i)) (fun _ => le_max_left 1 _)) → ℝ :=
                    fun τp =>
                      let picks := AdaptiveBatchProtocol.transcriptOut τp
                      let roundVote : Fin L → Option Bool := fun l =>
                        if hl : l.val < M₀ then
                          let i : Fin M₀ := ⟨l.val, hl⟩
                          if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨(picks i).val, by have := (picks i).isLt; omega⟩⟩) else none
                        else none
                      let nextCounts : Fin M₀ → ℕ := fun i =>
                        vc i + if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true else true) then 1 else 0
                      probExpect (AdaptiveBatchProtocol.transcriptLaw
                          (protoMap (fun rest => @Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote rest)
                            (pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask tLeft nextCounts))
                          (AdaptiveBatchProtocol.iidSupply ρ))
                        (fun τrest => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                          (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                            (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (AdaptiveBatchProtocol.transcriptOut τrest s ⟨i.val, hi⟩).isSome else true else true) = true).card))
                  have hconst_p : ∀ τp : AdaptiveBatchProtocol.Transcript (offsetCellsProto (d := QubitVec n) (B := 2) M₀ (fun i => max 1 (r_cnt i)) (fun _ => le_max_left 1 _)),
                      let picks := AdaptiveBatchProtocol.transcriptOut τp
                      f_p τp =
                      ∑ i : Fin M₀, Q_inv2 ^ vc i *
                        (if hi : i.val < L then
                          if activeMask ⟨i.val, hi⟩ = true then
                            if (if hr : 0 < r_cnt i then
                              roundOut.voteSign (ePos ⟨i, ⟨(picks i).val, by have := (picks i).isLt; omega⟩⟩)
                            else none).isSome then Q_inv2 else 1
                          else Q_inv2
                        else Q_inv2) := by
                    intro τp picks
                    dsimp only [f_p]
                    let roundVote : Fin L → Option Bool := fun l =>
                      if hl : l.val < M₀ then
                        let i : Fin M₀ := ⟨l.val, hl⟩
                        if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨(picks i).val, by have := (picks i).isLt; omega⟩⟩) else none
                      else none
                    let nextCounts : Fin M₀ → ℕ := fun i =>
                      vc i + if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true else true) then 1 else 0
                    have hpt : ∀ τrest : AdaptiveBatchProtocol.Transcript (protoMap (fun rest => @Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote rest)
                        (pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask tLeft nextCounts)),
                        (∑ i : Fin M₀, Q_inv2 ^ (vc i +
                          (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                            (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (AdaptiveBatchProtocol.transcriptOut τrest s ⟨i.val, hi⟩).isSome else true else true) = true).card)) =
                        ∑ i : Fin M₀, Q_inv2 ^ vc i *
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            if (if hr : 0 < r_cnt i then
                              roundOut.voteSign (ePos ⟨i, ⟨(picks i).val, by have := (picks i).isLt; omega⟩⟩)
                            else none).isSome then Q_inv2 else 1 else Q_inv2 else Q_inv2) := fun τrest => by
                      obtain ⟨τ_sub, hτ_sub⟩ := protoMap_transcriptOut_exists _ _ τrest
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [hτ_sub]
                      have hset : (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            (@Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote (AdaptiveBatchProtocol.transcriptOut τ_sub) s ⟨i.val, hi⟩).isSome
                          else true else true) = true) =
                          if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            (if hr : 0 < r_cnt i then
                              roundOut.voteSign (ePos ⟨i, ⟨(picks i).val, by have := (picks i).isLt; omega⟩⟩)
                            else none).isSome else true else true) = true then {0} else ∅ := by
                        ext s; by_cases hs0 : s = 0
                        · subst hs0
                          have hrv : ∀ hi : i.val < L, roundVote ⟨i.val, hi⟩ =
                              if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨(picks i).val, by have := (picks i).isLt; omega⟩⟩) else none := fun hi => by
                            simp only [roundVote, dite_eq_left i.isLt, Fin.eta]
                          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, Nat.zero_lt_succ, Fin.cons_zero]
                          by_cases hi : i.val < L
                          · simp only [dite_eq_left hi, hrv hi]
                            by_cases hact : activeMask ⟨i.val, hi⟩ = true
                            · simp only [hact, ↓reduceIte]
                              by_cases hsm : (if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨(picks i).val, by have := (picks i).isLt; omega⟩⟩) else none).isSome = true
                              · simp [hsm]
                              · simp [hsm]
                            · simp [hact]
                          · simp [dite_eq_right hi]
                        · have h1 : ¬ s.val < 1 := by intro h; exact hs0 (Fin.ext (by change s.val = 0; omega))
                          split_ifs <;> simp [hs0]
                      rw [hset]
                      by_cases hi : i.val < L
                      · simp only [dite_eq_left hi]
                        by_cases hact : activeMask ⟨i.val, hi⟩ = true
                        · simp only [hact, ↓reduceIte]
                          by_cases hs : (if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨(picks i).val, by have := (picks i).isLt; omega⟩⟩) else none).isSome = true
                          · simp [hs, pow_add, pow_one]
                          · simp [hs]
                        · simp [hact, pow_add, pow_one]
                      · simp [dite_eq_right hi, pow_add, pow_one]
                    simp_rw [hpt, probExpect_const]
                  have heq_p : probExpect (AdaptiveBatchProtocol.transcriptLaw (offsetCellsProto (d := QubitVec n) (B := 2) M₀ (fun i => max 1 (r_cnt i)) (fun _ => le_max_left 1 _))
                        (AdaptiveBatchProtocol.iidSupply ρ)) f_p =
                      ∑ i : Fin M₀, Q_inv2 ^ vc i *
                        probExpect (@unifProb (Fin (max 1 (r_cnt i))) _ ⟨⟨0, by omega⟩⟩) (fun u =>
                          if hi : i.val < L then
                            if activeMask ⟨i.val, hi⟩ = true then
                              if (if hr : 0 < r_cnt i then
                                roundOut.voteSign (ePos ⟨i, ⟨u.val, by have := u.isLt; omega⟩⟩)
                              else none).isSome then Q_inv2 else 1
                            else Q_inv2
                          else Q_inv2) := by
                    have h1 : probExpect (AdaptiveBatchProtocol.transcriptLaw (offsetCellsProto (d := QubitVec n) (B := 2) M₀ (fun i => max 1 (r_cnt i)) (fun _ => le_max_left 1 _))
                          (AdaptiveBatchProtocol.iidSupply ρ)) f_p =
                        probExpect (AdaptiveBatchProtocol.outputLaw (offsetCellsProto (d := QubitVec n) (B := 2) M₀ (fun i => max 1 (r_cnt i)) (fun _ => le_max_left 1 _))
                          (AdaptiveBatchProtocol.iidSupply ρ))
                          (fun picks => ∑ i : Fin M₀, Q_inv2 ^ vc i *
                            (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                              if (if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨(picks i).val, by have := (picks i).isLt; omega⟩⟩) else none).isSome
                              then Q_inv2 else 1 else Q_inv2 else Q_inv2)) := by
                      rw [← probExpect_transcript_eq_output]
                      exact Finset.sum_congr rfl fun τp _ => congrArg _ (hconst_p τp)
                    rw [h1, offsetCellsProto_outputLaw_eq_prodPi]
                    have hswap : probExpect (probProdPi fun i : Fin M₀ => @unifProb (Fin (max 1 (r_cnt i))) _ ⟨⟨0, by omega⟩⟩)
                          (fun picks => ∑ i : Fin M₀, Q_inv2 ^ vc i *
                            (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                              if (if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨(picks i).val, by have := (picks i).isLt; omega⟩⟩) else none).isSome
                              then Q_inv2 else 1 else Q_inv2 else Q_inv2)) =
                        ∑ i : Fin M₀, Q_inv2 ^ vc i * probExpect (probProdPi fun j : Fin M₀ => @unifProb (Fin (max 1 (r_cnt j))) _ ⟨⟨0, by omega⟩⟩)
                          (fun picks => if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            if (if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨(picks i).val, by have := (picks i).isLt; omega⟩⟩) else none).isSome
                            then Q_inv2 else 1 else Q_inv2 else Q_inv2) := by
                      unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun i _ => ?_
                      exact Finset.sum_congr rfl fun _ _ => by ring
                    rw [hswap]
                    exact Finset.sum_congr rfl fun i _ => congrArg _
                      (pair_probExpect_prodPi_coord (fun j : Fin M₀ => @unifProb (Fin (max 1 (r_cnt j))) _ ⟨⟨0, by omega⟩⟩) i
                        (fun u => if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                          if (if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨u.val, by have := u.isLt; omega⟩⟩) else none).isSome
                          then Q_inv2 else 1 else Q_inv2 else Q_inv2))
                  change probExpect _ f_p ≤ _
                  rw [heq_p]
                  have hterm : ∀ i : Fin M₀,
                      Q_inv2 ^ vc i *
                        probExpect (@unifProb (Fin (max 1 (r_cnt i))) _ ⟨⟨0, by omega⟩⟩) (fun u =>
                          if hi : i.val < L then
                            if activeMask ⟨i.val, hi⟩ = true then
                              if (if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨u.val, by have := u.isLt; omega⟩⟩) else none).isSome
                              then Q_inv2 else 1
                            else Q_inv2
                          else Q_inv2) ≤
                      Q_inv2 * wVec i + (W_sum / (M₀ : ℝ)) *
                        ∑ t' : Fin (r_cnt i), if ePos ⟨i, t'⟩ ∈ roundOut.missed then (1 : ℝ) else 0 := fun i => by
                    by_cases hi : i.val < L
                    · by_cases hact : activeMask ⟨i.val, hi⟩ = true
                      · have hrc_eq : r_cnt i = pauliPositionCount M₀ wVec i := by
                          dsimp only [r_cnt]; rw [dite_eq_left hi, ite_eq_left hact]
                          congr 1; funext j; dsimp only [wVec]; rw [hQ2_eq]
                        have hr_pos : 0 < r_cnt i := by rw [hrc_eq]; exact hpc_pos i
                        have hmax_eq : max 1 (r_cnt i) = r_cnt i := max_eq_right hr_pos
                        have hpt_u : ∀ u : Fin (max 1 (r_cnt i)),
                            (if hi' : i.val < L then if activeMask ⟨i.val, hi'⟩ = true then
                              if (if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨u.val, by have := u.isLt; omega⟩⟩) else none).isSome
                              then Q_inv2 else 1 else Q_inv2 else Q_inv2) ≤
                            Q_inv2 + if ePos ⟨i, ⟨u.val, by have := u.isLt; omega⟩⟩ ∈ roundOut.missed then (1 : ℝ) else 0 := fun u => by
                          simp only [dite_eq_left hi, ite_eq_left hact, dite_eq_left hr_pos]
                          by_cases hv : (roundOut.voteSign (ePos ⟨i, ⟨u.val, by have := u.isLt; omega⟩⟩)).isSome = true <;>
                            by_cases hm : ePos ⟨i, ⟨u.val, by have := u.isLt; omega⟩⟩ ∈ roundOut.missed
                          · rw [ite_eq_left hv, ite_eq_left hm]; linarith
                          · rw [ite_eq_left hv, ite_eq_right hm]; linarith
                          · rw [ite_eq_right hv, ite_eq_left hm]; linarith [hQ2_pos]
                          · exfalso
                            have hfalse : (roundOut.voteSign (ePos ⟨i, ⟨u.val, by have := u.isLt; omega⟩⟩)).isSome = false :=
                              Bool.eq_false_iff.mpr hv
                            exact hm ((hrt_all.1 τr).2 _ hfalse)
                        have hexp_le : probExpect (@unifProb (Fin (max 1 (r_cnt i))) _ ⟨⟨0, by omega⟩⟩) (fun u =>
                              if hi' : i.val < L then if activeMask ⟨i.val, hi'⟩ = true then
                                if (if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨u.val, by have := u.isLt; omega⟩⟩) else none).isSome
                                then Q_inv2 else 1 else Q_inv2 else Q_inv2) ≤
                            Q_inv2 + (r_cnt i : ℝ)⁻¹ * ∑ t' : Fin (r_cnt i), if ePos ⟨i, t'⟩ ∈ roundOut.missed then (1 : ℝ) else 0 := by
                          refine (probExpect_mono _ hpt_u).trans ?_
                          rw [probExpect_add, probExpect_const]
                          refine add_le_add le_rfl (le_of_eq ?_)
                          unfold probExpect
                          have hsum_eq : (∑ u : Fin (max 1 (r_cnt i)),
                              ((@unifProb (Fin (max 1 (r_cnt i))) _ ⟨⟨0, by omega⟩⟩ u : _) : ℝ) *
                                (if ePos ⟨i, ⟨u.val, by have := u.isLt; omega⟩⟩ ∈ roundOut.missed then (1 : ℝ) else 0)) =
                              ∑ u : Fin (max 1 (r_cnt i)),
                                (r_cnt i : ℝ)⁻¹ * (if ePos ⟨i, ⟨u.val, by have := u.isLt; omega⟩⟩ ∈ roundOut.missed then (1 : ℝ) else 0) :=
                            Finset.sum_congr rfl fun _ _ => congrArg (· * _) (by
                              change (Fintype.card (Fin (max 1 (r_cnt i))) : ℝ)⁻¹ = _
                              rw [Fintype.card_fin, hmax_eq])
                          rw [hsum_eq, ← Finset.mul_sum]
                          congr 1
                          refine Finset.sum_bij (fun u _ => (⟨u.val, by have := u.isLt; omega⟩ : Fin (r_cnt i)))
                            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                            (fun t' _ => ⟨⟨t'.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
                        have hle_pc : wVec i * (r_cnt i : ℝ)⁻¹ ≤ W_sum / (M₀ : ℝ) := by
                          have h1 := hpc.1 i; rw [← hrc_eq] at h1
                          have hr_rpos : (0 : ℝ) < (r_cnt i : ℝ) := Nat.cast_pos.mpr hr_pos
                          rw [mul_inv_le_iff₀ hr_rpos]
                          linarith [show W_sum / (M₀ : ℝ) * (r_cnt i : ℝ) = (r_cnt i : ℝ) * W_sum / (M₀ : ℝ) by ring]
                        have hsum_nn : 0 ≤ ∑ t' : Fin (r_cnt i), if ePos ⟨i, t'⟩ ∈ roundOut.missed then (1 : ℝ) else 0 :=
                          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
                        calc Q_inv2 ^ vc i * probExpect _ _
                            ≤ wVec i * (Q_inv2 + (r_cnt i : ℝ)⁻¹ * ∑ t' : Fin (r_cnt i), if ePos ⟨i, t'⟩ ∈ roundOut.missed then (1 : ℝ) else 0) :=
                              mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hQ2_pos.le _)
                          _ = Q_inv2 * wVec i + (wVec i * (r_cnt i : ℝ)⁻¹) * ∑ t' : Fin (r_cnt i), if ePos ⟨i, t'⟩ ∈ roundOut.missed then (1 : ℝ) else 0 := by ring
                          _ ≤ Q_inv2 * wVec i + (W_sum / (M₀ : ℝ)) * ∑ t' : Fin (r_cnt i), if ePos ⟨i, t'⟩ ∈ roundOut.missed then (1 : ℝ) else 0 :=
                              add_le_add le_rfl (mul_le_mul_of_nonneg_right hle_pc hsum_nn)
                      · simp only [dite_eq_left hi, ite_eq_right hact, probExpect_const]
                        have hnn : 0 ≤ (W_sum / (M₀ : ℝ)) * ∑ t' : Fin (r_cnt i), if ePos ⟨i, t'⟩ ∈ roundOut.missed then (1 : ℝ) else 0 :=
                          mul_nonneg (div_nonneg hW_pos.le (Nat.cast_nonneg M₀)) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
                        dsimp only [wVec]; linarith
                    · simp only [dite_eq_right hi, probExpect_const]
                      have hnn : 0 ≤ (W_sum / (M₀ : ℝ)) * ∑ t' : Fin (r_cnt i), if ePos ⟨i, t'⟩ ∈ roundOut.missed then (1 : ℝ) else 0 :=
                        mul_nonneg (div_nonneg hW_pos.le (Nat.cast_nonneg M₀)) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
                      dsimp only [wVec]; linarith
                  have hsum_card : ∑ i : Fin M₀, ∑ t' : Fin (r_cnt i), (if ePos ⟨i, t'⟩ ∈ roundOut.missed then (1 : ℝ) else 0) =
                      (roundOut.missed.card : ℝ) := by
                    rw [← Fintype.sum_sigma (f := fun p : Σ i : Fin M₀, Fin (r_cnt i) =>
                        if ePos p ∈ roundOut.missed then (1 : ℝ) else 0), ← Equiv.sum_comp ePos.symm]
                    simp only [Equiv.apply_symm_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                    congr 2; ext q; simp
                  calc ∑ i : Fin M₀, _ ≤ ∑ i : Fin M₀, (Q_inv2 * wVec i + (W_sum / (M₀ : ℝ)) * ∑ t' : Fin (r_cnt i), if ePos ⟨i, t'⟩ ∈ roundOut.missed then (1 : ℝ) else 0) :=
                        Finset.sum_le_sum fun i _ => hterm i
                    _ = Q_inv2 * W_sum + (W_sum / (M₀ : ℝ)) * (roundOut.missed.card : ℝ) := by
                        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_card]
                refine (probExpect_mono _ hper_r).trans ?_
                rw [probExpect_add, probExpect_const, probExpect_smul]
                have hrt := hrt_all.2 ρ (fun q => by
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
                have hmiss_bd : probExpect (AdaptiveBatchProtocol.transcriptLaw (pairRoundProto P_round prm.hExp prm.a ha_pos ha_le8 ha_pow hm₀ p_round) (AdaptiveBatchProtocol.iidSupply ρ))
                    (fun τr => ((AdaptiveBatchProtocol.transcriptOut τr).missed.card : ℝ)) ≤ Q_inv2 * (m₀ : ℝ) := by
                  rw [← hQ2_eq]; exact hrt.1
                change Q_inv2 * W_sum + (W_sum / (M₀ : ℝ)) *
                  probExpect (AdaptiveBatchProtocol.transcriptLaw (pairRoundProto P_round prm.hExp prm.a ha_pos ha_le8 ha_pow hm₀ p_round) (AdaptiveBatchProtocol.iidSupply ρ))
                    (fun τr => ((AdaptiveBatchProtocol.transcriptOut τr).missed.card : ℝ)) ≤ 3 * Q_inv2 * W_sum
                have hWM_nn : 0 ≤ W_sum / (M₀ : ℝ) := div_nonneg hW_pos.le (Nat.cast_nonneg M₀)
                nlinarith [hmiss_bd, hQ_m, hQ2_pos, hWM_nn]
              · have hlp_eq := pairVotingLoopProto_succ_neg labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask tLeft vc hm₀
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
                  have hpc1 : 1 ≤ pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i := by
                    have hw_eq : (fun j : Fin M₀ => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) = wVec :=
                      funext fun j => by dsimp only [wVec]; rw [hQ2_eq]
                    rw [hw_eq]; exact hpc_pos i
                  have hge1 : 1 ≤ ∑ j : Fin M₀, if hj : j.val < L then if activeMask ⟨j.val, hj⟩ = true then
                      pauliPositionCount M₀ (fun j' => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j') j else 0 else 0 := by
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
                    · simp [hs0]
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
                  mul_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg hQ2_pos.le _) hQ2_pos.le
                linarith
            · -- `k_r = k' + 1`: condition on round 0 + picks, invoke `ih nextCounts k'`!
              obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
              by_cases hm₀ : 1 ≤ ∑ i : Fin M₀, if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                  pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0
              · have hlp_eq := pairVotingLoopProto_succ_pos labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask tLeft vc hm₀
                rw [probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 2 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                    probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card))]
                rw [protoBind_probExpect_out (g := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                      ∑ i : Fin M₀, Q_inv2 ^ (vc i + (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 2 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                    protoBind_probExpect_out (g := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                      ∑ i : Fin M₀, Q_inv2 ^ (vc i + (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 1 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                    ← probExpect_smul]
                refine probExpect_mono _ fun τr => ?_
                rw [protoBind_probExpect_out (g := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                      ∑ i : Fin M₀, Q_inv2 ^ (vc i + (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 2 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                    protoBind_probExpect_out (g := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                      ∑ i : Fin M₀, Q_inv2 ^ (vc i + (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 1 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                    ← probExpect_smul]
                refine probExpect_mono _ fun τp => ?_
                let r_cnt : Fin M₀ → ℕ := fun i =>
                  if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                    pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0
                let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin (∑ i : Fin M₀, r_cnt i) :=
                  Fintype.pauliRowsOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
                let roundVote : Fin L → Option Bool := fun l =>
                  if hl : l.val < M₀ then
                    let i : Fin M₀ := ⟨l.val, hl⟩
                    if hr : 0 < r_cnt i then
                      (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨(AdaptiveBatchProtocol.transcriptOut τp i).val,
                        by have hlt := (AdaptiveBatchProtocol.transcriptOut τp i).isLt; dsimp only [M₀, L, r_cnt] at hr hlt ⊢; omega⟩⟩)
                    else none
                  else none
                let nextCounts : Fin M₀ → ℕ := fun i =>
                  vc i + if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true else true) then 1 else 0
                have hshift : ∀ (m_lim : ℕ) (τrest : AdaptiveBatchProtocol.Transcript (pairVotingLoopProto labels prm.hExp
                    prm.a ha_pos ha_le8 ha_pow p_pilot activeMask tLeft nextCounts)),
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
                      (pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask tLeft nextCounts))
                      (AdaptiveBatchProtocol.iidSupply ρ))
                      (fun τm => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < m_lim + 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            (AdaptiveBatchProtocol.transcriptOut τm s ⟨i.val, hi⟩).isSome else true else true) = true).card)) =
                    probExpect (AdaptiveBatchProtocol.transcriptLaw
                      (pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask tLeft nextCounts)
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
              · have hlp_eq := pairVotingLoopProto_succ_neg labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask tLeft vc hm₀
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
                  have hpc1 : 1 ≤ pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i := by
                    have hw_eq : (fun j : Fin M₀ => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) = wVec :=
                      funext fun j => by dsimp only [wVec]; rw [hQ2_eq]
                    rw [hw_eq]; exact hpc_pos i
                  have hge1 : 1 ≤ ∑ j : Fin M₀, if hj : j.val < L then if activeMask ⟨j.val, hj⟩ = true then
                      pauliPositionCount M₀ (fun j' => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j') j else 0 else 0 := by
                    refine le_trans hpc1 (le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
                    simp [i, htr]
                  exact hm₀ hge1
                have hcard_m : ∀ (m_lim : ℕ), m_lim ≤ tLeft + 1 → ∀ i : Fin M₀,
                    (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < m_lim ∧
                      (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then false else true else true) = true).card = m_lim := by
                  intro m_lim hm i
                  have h1 : (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < m_lim ∧
                      (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then false else true else true) = true) =
                      Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < m_lim := by ext s; simp [hno_act]
                  rw [h1]
                  let e : Fin m_lim ≃ {s : Fin (tLeft + 1) // s.val < m_lim} :=
                    { toFun := fun x => ⟨⟨x.val, lt_of_lt_of_le x.isLt hm⟩, x.isLt⟩
                      invFun := fun ⟨s, hs⟩ => ⟨s.val, hs⟩
                      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
                  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]
                simp_rw [hcard_m (k' + 2) (by omega), hcard_m (k' + 1) (by omega)]
                have hterm : ∀ x : Fin M₀, Q_inv2 ^ (vc x + (k' + 2)) = Q_inv2 * Q_inv2 ^ (vc x + (k' + 1)) := fun x => by
                  rw [pow_add, pow_add, pow_succ']; ring
                simp_rw [hterm]; rw [← Finset.mul_sum]
                have hnn : 0 ≤ Q_inv2 * ∑ i : Fin M₀, Q_inv2 ^ (vc i + (k' + 1)) :=
                  mul_nonneg hQ2_pos.le (Finset.sum_nonneg fun _ _ => pow_nonneg hQ2_pos.le _)
                linarith
        -- Sequential wrong-vote subset bound by induction on `tLeft`!
        have hwrong_ind : ∀ (tLeft : ℕ) (vc : Fin M₀ → ℕ) (i : Fin M₀) (S : Finset (Fin tLeft)),
            probEvent (AdaptiveBatchProtocol.transcriptLaw
                (pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask tLeft vc)
                (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ => ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                decide (AdaptiveBatchProtocol.transcriptOut τ s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true) ≤
            ((2 : ℝ) ^ (-(100 * (prm.ν : ℤ)))) ^ S.card := by
          intro tLeft; induction tLeft with
          | zero => intro vc i S; have hS : S = ∅ := Finset.eq_empty_of_isEmpty S; subst hS; simp [probEvent_le_one]
          | succ tLeft ih =>
            intro vc i S
            by_cases hm₀ : 1 ≤ ∑ j : Fin M₀, if hj : j.val < L then if activeMask ⟨j.val, hj⟩ = true then
                pauliPositionCount M₀ (fun j' => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j') j else 0 else 0
            · have hlp_eq := pairVotingLoopProto_succ_pos labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask tLeft vc hm₀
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
                    pauliPositionCount M₀ (fun j' => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j') j else 0 else 0
                let ePos : (Σ j : Fin M₀, Fin (r_cnt j)) ≃ Fin (∑ j : Fin M₀, r_cnt j) :=
                  Fintype.pauliRowsOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
                have hinner_r : ∀ τr : AdaptiveBatchProtocol.Transcript (pairRoundProto
                    (fun q : Fin (∑ j : Fin M₀, r_cnt j) =>
                      if hj : (ePos.symm q).1.val < L then labels ⟨(ePos.symm q).1.val, hj⟩ else pauliId n)
                    prm.hExp prm.a ha_pos ha_le8 ha_pow hm₀
                    (fun q : Fin (∑ j : Fin M₀, r_cnt j) =>
                      if hj : (ePos.symm q).1.val < L then p_pilot ⟨(ePos.symm q).1.val, hj⟩ else 1)),
                    probEvent (AdaptiveBatchProtocol.transcriptLaw
                        (protoBind (offsetCellsProto (B := 2) M₀ (fun j => max 1 (r_cnt j)) (fun _ => le_max_left 1 _)) fun picks =>
                          let roundVote : Fin L → Option Bool := fun l =>
                            if hl : l.val < M₀ then
                              let j : Fin M₀ := ⟨l.val, hl⟩
                              if hr : 0 < r_cnt j then (AdaptiveBatchProtocol.transcriptOut τr).voteSign
                                (ePos ⟨j, ⟨(picks j).val, by have := (picks j).isLt; omega⟩⟩) else none
                            else none
                          let nextCounts : Fin M₀ → ℕ := fun j =>
                            vc j + if (if hj : j.val < L then if activeMask ⟨j.val, hj⟩ = true then (roundVote ⟨j.val, hj⟩).isSome else true else true) then 1 else 0
                          protoMap (fun rest => @Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote rest)
                            (pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask tLeft nextCounts))
                        (AdaptiveBatchProtocol.iidSupply ρ))
                      (fun τ2 => ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                        decide (AdaptiveBatchProtocol.transcriptOut τ2 s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true) ≤
                    probExpect (@unifProb (Fin (max 1 (r_cnt i))) _ ⟨⟨0, by omega⟩⟩) (fun u =>
                      if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                        decide ((if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign
                          (ePos ⟨i, ⟨u.val, by have := u.isLt; omega⟩⟩) else none) = some (decide (bLab ⟨i.val, hi⟩ < 0)))
                        else false else false) = true then (1 : ℝ) else 0) *
                    ((2 : ℝ) ^ (-(100 * (prm.ν : ℤ)))) ^ S_tail.card := by
                  intro τr
                  rw [protoBind_probEvent_out (E := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                    ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      decide (out s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true)]
                  have hper_p : ∀ τp : AdaptiveBatchProtocol.Transcript (offsetCellsProto (d := QubitVec n) (B := 2) M₀ (fun j => max 1 (r_cnt j)) (fun _ => le_max_left 1 _)),
                      let picks := AdaptiveBatchProtocol.transcriptOut τp
                      let roundVote : Fin L → Option Bool := fun l =>
                        if hl : l.val < M₀ then
                          let j : Fin M₀ := ⟨l.val, hl⟩
                          if hr : 0 < r_cnt j then (AdaptiveBatchProtocol.transcriptOut τr).voteSign
                            (ePos ⟨j, ⟨(picks j).val, by have := (picks j).isLt; omega⟩⟩) else none
                        else none
                      let nextCounts : Fin M₀ → ℕ := fun j =>
                        vc j + if (if hj : j.val < L then if activeMask ⟨j.val, hj⟩ = true then (roundVote ⟨j.val, hj⟩).isSome else true else true) then 1 else 0
                      probEvent (AdaptiveBatchProtocol.transcriptLaw
                          (protoMap (fun rest => @Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote rest)
                            (pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask tLeft nextCounts))
                          (AdaptiveBatchProtocol.iidSupply ρ))
                        (fun τrest => ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                          decide (AdaptiveBatchProtocol.transcriptOut τrest s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true) ≤
                      (if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                        decide ((if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign
                          (ePos ⟨i, ⟨(picks i).val, by have := (picks i).isLt; omega⟩⟩) else none) = some (decide (bLab ⟨i.val, hi⟩ < 0)))
                        else false else false) = true then (1 : ℝ) else 0) *
                      ((2 : ℝ) ^ (-(100 * (prm.ν : ℤ)))) ^ S_tail.card := by
                    intro τp picks roundVote nextCounts
                    rw [protoMap_probEvent_out (E := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                      ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                        decide (out s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true)]
                    by_cases hwr0 : (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                        decide ((if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign
                          (ePos ⟨i, ⟨(picks i).val, by have := (picks i).isLt; omega⟩⟩) else none) = some (decide (bLab ⟨i.val, hi⟩ < 0)))
                        else false else false) = true
                    · rw [ite_eq_left hwr0, one_mul]
                      refine (probEvent_mono _ fun τrest hall s hs => ?_).trans (ih nextCounts i S_tail)
                      simpa [Fin.cons_succ] using hall s.succ (Finset.mem_filter.mp hs).2
                    · rw [ite_eq_right hwr0, zero_mul]
                      have h0_ev : probEvent (AdaptiveBatchProtocol.transcriptLaw
                            (pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask tLeft nextCounts)
                            (AdaptiveBatchProtocol.iidSupply ρ))
                          (fun τrest => ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            decide (@Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote (AdaptiveBatchProtocol.transcriptOut τrest) s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0)))
                            else false else false) = true) = 0 := by
                        refine Finset.sum_eq_zero fun τrest hτ => ?_
                        exfalso; have hall := (Finset.mem_filter.mp hτ).2
                        exact hwr0 (by simpa [Fin.cons_zero, roundVote, dite_eq_left i.isLt] using hall 0 h0)
                      rw [h0_ev]
                  refine (probExpect_mono _ hper_p).trans_eq ?_
                  rw [probExpect_mul_const,
                    probExpect_transcript_eq_output (f := fun picks : (j : Fin M₀) → Fin (max 1 (r_cnt j)) =>
                      if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                        decide ((if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign
                          (ePos ⟨i, ⟨(picks i).val, by have := (picks i).isLt; omega⟩⟩) else none) = some (decide (bLab ⟨i.val, hi⟩ < 0)))
                        else false else false) = true then (1 : ℝ) else 0),
                    offsetCellsProto_outputLaw_eq_prodPi,
                    pair_probExpect_prodPi_coord (fun j : Fin M₀ => @unifProb (Fin (max 1 (r_cnt j))) _ ⟨⟨0, by omega⟩⟩) i
                      (fun u : Fin (max 1 (r_cnt i)) =>
                        if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                          decide ((if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign
                            (ePos ⟨i, ⟨u.val, by have := u.isLt; omega⟩⟩) else none) = some (decide (bLab ⟨i.val, hi⟩ < 0)))
                          else false else false) = true then (1 : ℝ) else 0)]
                refine (probExpect_mono _ hinner_r).trans ?_
                rw [probExpect_mul_const]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                by_cases hi : i.val < L
                · by_cases hact : activeMask ⟨i.val, hi⟩ = true
                  · let w_vc : Fin M₀ → ℝ := fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j
                    have hw_nn : ∀ j : Fin M₀, 0 ≤ w_vc j := fun _ => by dsimp only [w_vc]; positivity
                    have hW_pos : 0 < ∑ j : Fin M₀, w_vc j :=
                      lt_of_lt_of_le (by dsimp only [w_vc]; positivity) (Finset.single_le_sum (fun j _ => hw_nn j) (Finset.mem_univ i))
                    have hpc_i := pauliPositionCount_spec (show 1 ≤ M₀ by omega) w_vc hw_nn hW_pos
                    have hpos_i : 0 < r_cnt i := by
                      dsimp only [r_cnt]; rw [dite_eq_left hi, ite_eq_left hact]
                      change 0 < pauliPositionCount M₀ w_vc i
                      have h1 := hpc_i.1 i
                      by_contra h0; have hz : pauliPositionCount M₀ w_vc i = 0 := by omega
                      rw [hz] at h1; simp at h1
                      have : (0 : ℝ) < w_vc i := by dsimp only [w_vc]; positivity
                      linarith
                    let P_r : Fin (∑ j : Fin M₀, r_cnt j) → PauliString n := fun q =>
                      if hj : (ePos.symm q).1.val < L then labels ⟨(ePos.symm q).1.val, hj⟩ else pauliId n
                    let p_r : Fin (∑ j : Fin M₀, r_cnt j) → ℝ := fun q =>
                      if hj : (ePos.symm q).1.val < L then p_pilot ⟨(ePos.symm q).1.val, hj⟩ else 1
                    have hrt := (lem_pair_retry_tree hm₀ hR2 P h2d_eq P_r (fun q => by
                      dsimp only [P_r]; split_ifs with hj
                      · have := (Finset.mem_erase.mp (eL.symm ⟨_, hj⟩).2).2
                        rcases Finset.mem_image.mp this with ⟨j', _, hj'⟩; exact ⟨j', hj'.symm⟩
                      · exfalso; have := (ePos.symm q).2.isLt; dsimp only [r_cnt] at this; simp [hj] at this)
                      prm.a ha_pos ha_le8 ha_pow h2H p_r).2 ρ (fun q => by
                      dsimp only [P_r, p_r]; split_ifs with hj
                      · have hact_j : activeMask ⟨(ePos.symm q).1.val, hj⟩ = true := by
                          by_contra hna; have := (ePos.symm q).2.isLt; dsimp only [r_cnt] at this; simp [hj, hna] at this
                        exact ⟨hpil_ok _, of_decide_eq_true hact_j⟩
                      · exfalso; have := (ePos.symm q).2.isLt; dsimp only [r_cnt] at this; simp [hj] at this)
                    -- Swap `probExpect` over `τr` and `unifProb` over `u`!
                    have hswap : probExpect (AdaptiveBatchProtocol.transcriptLaw (pairRoundProto P_r prm.hExp prm.a ha_pos ha_le8 ha_pow hm₀ p_r) (AdaptiveBatchProtocol.iidSupply ρ))
                          (fun τr => probExpect (@unifProb (Fin (max 1 (r_cnt i))) _ ⟨⟨0, by omega⟩⟩) (fun u =>
                            if (if hi' : i.val < L then if activeMask ⟨i.val, hi'⟩ = true then
                              decide ((if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign
                                (ePos ⟨i, ⟨u.val, by have := u.isLt; omega⟩⟩) else none) = some (decide (bLab ⟨i.val, hi'⟩ < 0)))
                              else false else false) = true then (1 : ℝ) else 0)) =
                        probExpect (@unifProb (Fin (max 1 (r_cnt i))) _ ⟨⟨0, by omega⟩⟩) (fun u =>
                          probEvent (AdaptiveBatchProtocol.transcriptLaw (pairRoundProto P_r prm.hExp prm.a ha_pos ha_le8 ha_pow hm₀ p_r) (AdaptiveBatchProtocol.iidSupply ρ))
                            (fun τr => (AdaptiveBatchProtocol.transcriptOut τr).voteSign
                              (ePos ⟨i, ⟨u.val, by have := u.isLt; omega⟩⟩) = some (decide (bLab ⟨i.val, hi⟩ < 0)))) := by
                      unfold probExpect
                      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun u _ => ?_
                      rw [probEvent_eq_expect]; unfold probExpect; rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun τr _ => ?_
                      simp only [dite_eq_left hi, ite_eq_left hact, dite_eq_left hpos_i, decide_eq_true_eq]
                      ring
                    rw [hswap]
                    refine (probExpect_mono _ fun u => ?_).trans_eq (probExpect_const _ _)
                    have hwr := hrt.2 (ePos ⟨i, ⟨u.val, by have := u.isLt; omega⟩⟩)
                    simpa [P_r, hi, hν_eq, bLab, Equiv.symm_apply_apply] using hwr
                  · simp only [dite_eq_left hi, ite_eq_right hact, Bool.false_eq_true, ↓reduceIte, probExpect_const]; positivity
                · simp only [dite_eq_right hi, Bool.false_eq_true, ↓reduceIte, probExpect_const]; positivity
              · have hcardS : S.card = S_tail.card := by
                  have hdisj : S = S_tail.image Fin.succ := by
                    ext s; refine Fin.cases ?_ (fun s' => ?_) s
                    · simp [h0, Fin.succ_ne_zero]
                    · simp [S_tail]
                  rw [hdisj, Finset.card_image_of_injective _ (Fin.succ_injective tLeft)]
                rw [hcardS]
                refine (probExpect_mono _ fun τr => ?_).trans_eq (probExpect_const _ _)
                rw [protoBind_probEvent_out (E := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                  ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                    decide (out s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true)]
                refine (probExpect_mono _ fun τp => ?_).trans_eq (probExpect_const _ _)
                rw [protoMap_probEvent_out (E := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                  ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                    decide (out s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true)]
                refine (probEvent_mono _ fun τrest hall s hs => ?_).trans (ih _ i S_tail)
                simpa [Fin.cons_succ] using hall s.succ (Finset.mem_filter.mp hs).2
            · have hlp_eq := pairVotingLoopProto_succ_neg labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask tLeft vc hm₀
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
        let rSpec : RoundSpec (AdaptiveBatchProtocol.Transcript loopP) M₀ prm.J prm.ν T :=
          { μ := AdaptiveBatchProtocol.transcriptLaw loopP (AdaptiveBatchProtocol.iidSupply ρ)
            voted := votedFn
            wrongVote := wrongFn
            hwrong_implies_voted := fun τ t' i hwr => by
              dsimp only [votedFn, wrongFn] at hwr ⊢
              split_ifs at hwr ⊢ with hi hact
              · rw [decide_eq_true_eq] at hwr; simp [hwr]
            hweight_step := fun t' => by
              have hQ2_spec : Q_inv2 = (2 : ℝ) ^ (-(2 * (prm.ν : ℤ))) := by
                dsimp only [Q_inv2]; rw [← zpow_natCast (2 : ℝ) prm.ν, ← _root_.zpow_mul]; congr 1; ring
              have h := hweight_ind T (fun _ : Fin M₀ => 0) t'.val t'.isLt
              simp only [zero_add] at h
              change probExpect _ (fun ω => ∑ i : Fin M₀, ((2 : ℝ) ^ (-(2 * (prm.ν : ℤ)))) ^ _) ≤
                3 * (2 : ℝ) ^ (-(2 * (prm.ν : ℤ))) * probExpect _ (fun ω => ∑ i : Fin M₀, ((2 : ℝ) ^ (-(2 * (prm.ν : ℤ)))) ^ _)
              rw [← hQ2_spec]
              exact h
            hwrong_subset := fun i S hS => by simpa [wrongFn, loopP, hS] using hwrong_ind T (fun _ : Fin M₀ => 0) i S }
        have hrun := (prop_pauli_run_of_round (show 1 ≤ M₀ by omega) hJ_ge1 hν_ge4 hJ_nat hνT h4T rSpec).2.2.1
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
            rw [dite_eq_right hId] at hi; dsimp only at hi
            have heL_eq : eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩ = l := rfl
            rw [heL_eq, hact] at hi
            simp only [↓reduceIte, zero_sub, abs_neg, ← hlab] at hi
            linarith [min_le_left ε (1 / 2 : ℝ)]
          · have hact_t : activeMask l = true := Bool.eq_true_of_not_eq_false hact
            have hp_ge : 2 * prm.a ^ 2 ≤ p_pilot l := by simpa [activeMask, decide_eq_true_eq] using hact_t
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
                  congr 1; ext t'; simp [rSpec, wrongFn, idx, dite_eq_left l.isLt, hact_t, hnotlt]
                have hneg_lt_pos : negVotes < posVotes := by omega
                rw [ite_eq_left hneg_lt_pos.le, ite_eq_left (by simpa [bLab, singleTestOp] using hb0)]
              · have hlt : bLab l < 0 := lt_of_not_ge hb0
                have hwr_eq : (Finset.univ.filter fun t' : Fin T => rSpec.wrongVote τ t' idx = true).card = posVotes := by
                  congr 1; ext t'; simp [rSpec, wrongFn, idx, dite_eq_left l.isLt, hact_t, hlt]
                have hpos_lt_neg : posVotes < negVotes := by omega
                rw [ite_eq_right (not_le.mpr hpos_lt_neg), ite_eq_right (by simpa [bLab, singleTestOp] using hb0)]
            rw [dite_eq_right hId] at hi; dsimp only at hi
            have heL_eq : eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩ = l := rfl
            rw [heL_eq, hact_t] at hi
            simp only [Bool.true_eq_false, ↓reduceIte, ← hlab] at hi
            change ε < |(if negVotes ≤ posVotes then (1 : ℝ) else -1) *
              (prm.a * (Int.floor (2 * Real.sqrt (p_pilot l) / prm.a) : ℝ)) - ρ.exp_val (pauliHerm (labels l))| at hi
            rw [hsgn_eq] at hi
            linarith [h5.2.2.2, min_le_left ε (1 / 2 : ℝ)]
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
              (pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow p_pilot activeMask T (fun _ : Fin M₀ => 0)))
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
      refine (probExpect_mono _ hsplit).trans_lt ?_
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
      rw [hpow_z] at hpil_prob ⊢
      linarith [hpil_prob, show (0 : ℝ) < (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) by positivity]

/-- **Proposition E.4 (`prop:pair-nocap`, `app_full_pair.tex:6–56`):**
    Two-copy empirical-square training on `R_i = (1/4)(P_i ⊗ I + I ⊗ P_i)` (`pairTestOp`)
    with single-copy verification on `R'_i = (1/2) P_i` (`singleTestOp`) and batch size
    `B ≤ 2` estimates all `M` Pauli expectations to additive error `ε` with failure
    probability `≤ δ` in `O(ε⁻⁴ log(2 + d₀) log(M / δ))` copies, 100% unconditionally
    and state-independently. (See `pair_nocap_register_width_le` below for the register-linked
    `2 n + m ≤ 2 n + 2 M` live-qubit bound: one probe per active position beyond `2 n` data
    qubits.) -/
theorem prop_pair_nocap :
    ∃ (constC : ℝ), 0 < constC ∧
    ∀ (n M : ℕ) (_hM : 2 ≤ M) (P : Fin M → PauliString n)
      (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
      let d₀ : ℕ := (pauliCommMatrix P).rank / 2
      ∃ (B : ℕ) (prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B),
        (∀ τ : prot.Transcript,
          (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
            constC * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)) ∧
        B ≤ 2 ∧
        ∀ (ρ : MState (QubitVec n)),
          1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  obtain ⟨C_pair, hC_pos, hrun⟩ := prop_pair_run
  refine ⟨52 * C_pair, by positivity, ?_⟩
  intro n M hM P ε δ hε0 hε1 hδ0 hδ1 d₀
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
  let M₀ := max 2 L
  let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  let Fδ : ℕ := 1 + Nat.ceil (Real.logb 2 (1 / δ))
  let kMed : ℕ := (Fδ / prm.J) / 2 + 1
  let b : ℕ := 2 * kMed + 1
  let singleProt := pairRunProto hM P ε hε0 hε1
  let prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2 :=
    protoMap (fun (xs : Fin b → Fin M → ℝ) (i : Fin M) => realMedian (fun r : Fin b => xs r i))
      (protoRepeat b singleProt)
  have hrun_spec := hrun hM P hε0 hε1
  have hJ1 : 1 ≤ prm.J := by rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have hL_le_M : L ≤ M := by
    calc L ≤ (Finset.univ.image P).card := Finset.card_le_card (Finset.erase_subset _ _)
      _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
      _ = M := Fintype.card_fin M
  have hM₀_le_M : M₀ ≤ M := max_le hM hL_le_M
  have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h1_div_δ_ge2 : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hpLog_ge1 : 1 ≤ paperLog ((M : ℝ) / δ) := paperLog_ge_one _
  have hlogb_M_le : Real.logb 2 (M : ℝ) ≤ paperLog ((M : ℝ) / δ) :=
    (Real.logb_le_logb_of_le one_lt_two (by positivity) (show (M : ℝ) ≤ (M : ℝ) / δ by rw [le_div_iff₀ hδ0]; nlinarith)).trans
      (logb_two_le_paperLog _)
  have hlogb_invδ_le : Real.logb 2 (1 / δ) ≤ paperLog ((M : ℝ) / δ) :=
    (Real.logb_le_logb_of_le one_lt_two (by positivity) (show 1 / δ ≤ (M : ℝ) / δ by rw [div_le_div_iff₀ hδ0 hδ0]; nlinarith)).trans
      (logb_two_le_paperLog _)
  have hJ_bound : (prm.J : ℝ) ≤ 16 * paperLog ((M : ℝ) / δ) := by
    have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * (M : ℝ) := by
      have h1 : (prm.M₀ : ℝ) ≤ (M : ℝ) := by rw [prm.hM₀_eq]; exact_mod_cast max_le hM hM₀_le_M
      linarith
    have hlb : Real.logb 2 (2 * (prm.M₀ : ℝ) + 2) ≤ 4 * paperLog ((M : ℝ) / δ) := by
      calc Real.logb 2 (2 * (prm.M₀ : ℝ) + 2)
          ≤ Real.logb 2 (4 * (M : ℝ)) := Real.logb_le_logb_of_le one_lt_two (by positivity) h2M
        _ = Real.logb 2 4 + Real.logb 2 (M : ℝ) := Real.logb_mul (by norm_num) (by positivity)
        _ = 2 + Real.logb 2 (M : ℝ) := by
            congr 1; rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
              Real.logb_self_eq_one one_lt_two]; norm_num
        _ ≤ 4 * paperLog ((M : ℝ) / δ) := by linarith
    linarith [prm.hJ_lt]
  have hFδ_bound : (Fδ : ℝ) ≤ 4 * paperLog ((M : ℝ) / δ) := by
    have hlt : (Nat.ceil (Real.logb 2 (1 / δ)) : ℝ) < Real.logb 2 (1 / δ) + 1 :=
      Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two (by linarith))
    dsimp only [Fδ]; push_cast; linarith
  refine ⟨2, prot, ?_, le_rfl, ?_⟩
  · intro τ
    dsimp only [prot] at τ
    rw [protoMap_transcriptCopies]
    have hpl_pos : 0 < paperLog (2 + (d₀ : ℝ)) := paperLog_pos _
    have hcap_nat : ∃ C_s : ℕ, (C_s : ℝ) ≤ C_pair * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) ∧
        ∀ τs : AdaptiveBatchProtocol.Transcript singleProt, AdaptiveBatchProtocol.transcriptCopies τs ≤ C_s := by
      refine ⟨Nat.floor (C_pair * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))),
        Nat.floor_le (by positivity), fun τs => Nat.le_floor (hrun_spec.1 τs)⟩
    rcases hcap_nat with ⟨C_s, hCs_le, hCs_cap⟩
    have hrep_le : AdaptiveBatchProtocol.transcriptCopies (protoBindTranscriptEquiv _ _ τ).1 ≤ b * C_s :=
      protoRepeat_copies_le b singleProt hCs_cap _
    have hbJ_le : (b : ℝ) * (prm.J : ℝ) ≤ 3 * (prm.J : ℝ) + (Fδ : ℝ) := by
      have hb_nat : b ≤ Fδ / prm.J + 3 := by dsimp only [b, kMed]; omega
      have hnat : b * prm.J ≤ 3 * prm.J + Fδ := by
        calc b * prm.J ≤ (Fδ / prm.J + 3) * prm.J := Nat.mul_le_mul_right _ hb_nat
          _ = (Fδ / prm.J) * prm.J + 3 * prm.J := by ring
          _ ≤ Fδ + 3 * prm.J := Nat.add_le_add_right (Nat.div_mul_le_self Fδ prm.J) _
          _ = 3 * prm.J + Fδ := by omega
      exact_mod_cast hnat
    have hbJ_pl : (b : ℝ) * (prm.J : ℝ) ≤ 52 * paperLog ((M : ℝ) / δ) := by linarith
    calc (AdaptiveBatchProtocol.transcriptCopies (protoBindTranscriptEquiv _ _ τ).1 : ℝ)
        ≤ (b : ℝ) * (C_s : ℝ) := by exact_mod_cast hrep_le
      _ ≤ (b : ℝ) * (C_pair * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left hCs_le (Nat.cast_nonneg _)
      _ = C_pair * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * ((b : ℝ) * (prm.J : ℝ)) := by ring
      _ ≤ C_pair * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * (52 * paperLog ((M : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_left hbJ_pl (by positivity)
      _ = 52 * C_pair * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by ring
  · intro ρ
    classical
    let law_s := AdaptiveBatchProtocol.transcriptLaw singleProt (AdaptiveBatchProtocol.iidSupply ρ)
    have hsingle : probEvent law_s (fun τs => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τs i - ρ.exp_val (pauliHerm (P i))|) ≤
        5 * (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) := by
      have h4 := hrun_spec.2 ρ
      linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) by positivity]
    have hmed := (pauli_median_amplification hJ1 hδ0 hδ1 law_s
      (fun τs => AdaptiveBatchProtocol.transcriptOut τs) (fun i => ρ.exp_val (pauliHerm (P i))) hsingle).2.2
    have hfail_eq : probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))|) =
        probEvent (probProdPi fun _ : Fin b => law_s)
          (fun xs => ∃ i : Fin M, ε < |realMedian (fun r : Fin b => AdaptiveBatchProtocol.transcriptOut (xs r) i) - ρ.exp_val (pauliHerm (P i))|) := by
      dsimp only [prot]
      rw [protoMap_probEvent_out (E := fun est : Fin M → ℝ => ∃ i : Fin M, ε < |est i - ρ.exp_val (pauliHerm (P i))|)]
      exact protoRepeat_probEvent_out b singleProt (AdaptiveBatchProtocol.iidSupply ρ)
        (fun xs : Fin b → Fin M → ℝ => ∃ i : Fin M, ε < |realMedian (fun r : Fin b => xs r i) - ρ.exp_val (pauliHerm (P i))|)
    have hcomp := probEvent_compl (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε)
    have hneg_eq : probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ¬ ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) =
        probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))|) :=
      le_antisymm
        (probEvent_mono _ fun τ h => by push Not at h; exact h)
        (probEvent_mono _ fun τ h => by push Not; exact h)
    rw [hneg_eq, hfail_eq] at hcomp
    linarith

/-- **Register-linked live-qubit bound for Proposition E.4 (`app_full_pair.tex:8–9, 55`):**
    In every round of `pairVotingLoopProto` on `L ≤ M` deduplicated Pauli labels (`2 ≤ M`),
    the active position count satisfies `m₀ ≤ 2 * M₀ ≤ 2 * M`, so every two-copy empirical-square
    training weak measurement on `QubitVec m × (QubitVec n × QubitVec n)` (`m ≤ m₀`) acts on a
    register canonically equivalent to `QubitVec (2 * n + m)` with `2 * n + m ≤ 2 * n + 2 * M`
    live qubits (one probe qubit per active position beyond the `2 n` data qubits), and every
    single-copy verification / cold-start pulse acts on `QubitVec m × QubitVec n ≃ QubitVec (n + m)`. -/
theorem pair_nocap_register_width_le {n M L R : ℕ} (hM : 2 ≤ M) (hL : L ≤ M)
    (activeMask : Fin L → Bool) (voteCounts : Fin (max 2 L) → ℕ) :
    let M₀ := max 2 L
    let Q_inv2 : ℝ := (2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))
    let w : Fin M₀ → ℝ := fun i => Q_inv2 ^ (voteCounts i)
    let r_cnt : Fin M₀ → ℕ := fun i =>
      if hi : i.val < L then
        if activeMask ⟨i.val, hi⟩ = true then pauliPositionCount M₀ w i else 0
      else 0
    let m₀ := ∑ i : Fin M₀, r_cnt i
    m₀ ≤ 2 * M ∧
    ∀ m : ℕ, m ≤ m₀ →
      Nonempty ((QubitVec m × (QubitVec n × QubitVec n)) ≃ QubitVec (2 * n + m)) ∧
      Nonempty ((QubitVec m × QubitVec n) ≃ QubitVec (n + m)) ∧
      2 * n + m ≤ 2 * n + 2 * M := by
  intro M₀ Q_inv2 w r_cnt m₀
  have hM₀_ge2 : 2 ≤ M₀ := le_max_left 2 L
  have hM₀_le : M₀ ≤ M := max_le hM hL
  have hw_pos : ∀ i : Fin M₀, 0 < w i := fun i => by dsimp only [w, Q_inv2]; positivity
  have hW_pos : 0 < ∑ j : Fin M₀, w j :=
    Finset.sum_pos (fun j _ => hw_pos j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hpc := (pauliPositionCount_spec (show 1 ≤ M₀ by omega) w (fun i => (hw_pos i).le) hW_pos).2
  have hm₀_le : m₀ ≤ 2 * M := by
    calc m₀ ≤ ∑ i : Fin M₀, pauliPositionCount M₀ w i :=
          Finset.sum_le_sum fun i _ => by
            dsimp only [r_cnt]; split_ifs <;> omega
      _ ≤ 2 * M₀ := hpc
      _ ≤ 2 * M := Nat.mul_le_mul_left 2 hM₀_le
  refine ⟨hm₀_le, fun m hm => ?_⟩
  have ePair : (QubitVec n × QubitVec n) ≃ QubitVec (2 * n) :=
    ((Equiv.sumArrowEquivProdArrow (α := Fin n) (β := Fin n) (γ := Qubit)).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Qubit))).trans
      (Equiv.arrowCongr (finCongr (by omega : n + n = 2 * n)) (Equiv.refl Qubit))
  have eTrain : (QubitVec m × (QubitVec n × QubitVec n)) ≃ QubitVec (2 * n + m) :=
    ((Equiv.prodComm (QubitVec m) (QubitVec n × QubitVec n)).trans
      (Equiv.prodCongr ePair (Equiv.refl (QubitVec m)))).trans
      ((Equiv.sumArrowEquivProdArrow (α := Fin (2 * n)) (β := Fin m) (γ := Qubit)).symm.trans
        (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Qubit)))
  have eVerif : (QubitVec m × QubitVec n) ≃ QubitVec (n + m) :=
    (Equiv.prodComm (QubitVec m) (QubitVec n)).trans
      ((Equiv.sumArrowEquivProdArrow (α := Fin n) (β := Fin m) (γ := Qubit)).symm.trans
        (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Qubit)))
  exact ⟨⟨eTrain⟩, ⟨eVerif⟩, by omega⟩

end PropPairNoCap

end WUP.PauliTomography




