import WUP.PauliTomography.StructuralE4Retry
import WUP.PauliTomography.PairCompiled

/-! Paired E.4 voting with integer weights, exact Bell tallies and rounded position draws. -/
noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 2400000

structure E4RoundFamily (n : ℕ) where
  Out : ℕ → Type
  run : ∀ {m : ℕ}, (Fin m → PauliString n) → 1 ≤ m → (Fin m → RatPair) →
    AdaptiveBatchProtocol (QubitVec n) (Out m) 2
  project : ∀ {m : ℕ}, Out m → PairRetryOut n m

def E4RoundFamily.Spec {n : ℕ} (F : E4RoundFamily n) (R m_max : ℕ) (a : ℝ)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (err_copy : ℝ) : Prop :=
  ∀ {m : ℕ} (P : Fin m → PauliString n) (hm : 1 ≤ m), m ≤ m_max →
    ∀ (p : Fin m → RatPair), (∀ i, 0 < (p i).toReal) →
    let rd := F.run P hm p
    (∀ τ : AdaptiveBatchProtocol.Transcript rd, AdaptiveBatchProtocol.transcriptCopies τ ≤ 9 * pairN a * (2 ^ R) ^ 3) ∧
    ∀ ρ : MState (QubitVec n),
      ProtoOutTVLe F.project rd
        (pairRoundProto P R a ha_pos ha_le ha_pow hm (fun j => (p j).toReal))
        (AdaptiveBatchProtocol.iidSupply ρ) (((9 * pairN a * (2 ^ R) ^ 3 : ℕ) : ℝ) * err_copy)

private lemma e4_pauliS_ge_one {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ))) : 1 ≤ pauliS a := by
  have hR := (pairParams_bounds ha_pos ha_le ha_pow).2.1
  have hR1 : 1 ≤ pauliR a := by
    have : (1 : ℝ) ≤ (pauliR a : ℝ) := by
      rw [hR, one_le_div (sq_pos_of_pos ha_pos)]; nlinarith [ha_pos, ha_le]
    exact_mod_cast this
  unfold pauliS rotStep
  rw [div_one, Nat.ceil_natCast]
  omega

private lemma e4_pairN_ge_one {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ))) : 1 ≤ pairN a := by
  have hS := e4_pauliS_ge_one ha_pos ha_le ha_pow
  have hB : 1 ≤ pairB a := le_max_left 1 _
  unfold pairN; nlinarith

private def pickLaw {D : ℕ} (h : 0 < D) (p : ℕ) :=
  probMap (fun u : BitWord p =>
    (ramSampleCDF_RAM D p h (cumTableNatToWords (unifCumTableNat D p) p) u).val)
    (ramUnifBitWordDist p)

def detPairPicks {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    (S : ℕ) → (M_s : Fin S → ℕ) → (∀ q, 0 < M_s q) → (p_bits : ℕ) →
      AdaptiveBatchProtocol d (∀ q : Fin S, Fin (M_s q)) B
  | 0, _, _, _ => .halt (fun q => Fin.elim0 q)
  | S + 1, M_s, hM, p_bits =>
      have : Nonempty (Fin (M_s (Fin.last S))) := ⟨⟨0, hM (Fin.last S)⟩⟩
      protoBind (detPairPicks S (fun q => M_s q.castSucc) (fun q => hM q.castSucc) p_bits) fun pref =>
        protoMap (fun last => Fin.snoc pref last)
          (protoConstRand (hM (Fin.last S)) (pickLaw (hM (Fin.last S)) p_bits))

lemma detPairPicks_eq {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (S : ℕ) (Ms : Fin S → ℕ) (h : ∀ q, 0 < Ms q) (p : ℕ),
      detPairPicks (d := d) (B := B) S Ms h p = compiledOffsetCellsProto S Ms h p
  | 0, _, _, _ => rfl
  | S+1, Ms, h, p => by
    dsimp only [detPairPicks, compiledOffsetCellsProto]
    have : Nonempty (Fin (Ms (Fin.last S))) := ⟨⟨0, h (Fin.last S)⟩⟩
    have he : pickLaw (h (Fin.last S)) p = WUP.GeneralTomography.roundCumProbDist (unifProb (α := Fin (Ms (Fin.last S)))) p :=
      ramSampleCDF_RAM_unifCumTable_eq_roundCumProbDist _ _
    rw [detPairPicks_eq S]
    exact congrArg (protoBind _) (funext fun pref => by rw [he])

private def detCount {M : ℕ} (ν : ℕ) (v : Fin M → ℕ) :=
  pauliPosCountInt M ν (∑ j, v j) v

private lemma detCount_eq {M : ℕ} (h : 1 ≤ M) (ν : ℕ) (v : Fin M → ℕ) :
    detCount ν v = pauliPositionCount M (fun j => ((2 : ℝ) ^ (-(2 * (ν : ℤ)))) ^ (v j)) :=
  funext fun i => pauliPosCountInt_eq_pauliPositionCount h v
    (fun j => Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) i

private def e4VoteStep {n L tLeft : ℕ} (labels : Fin L → PauliString n)
    (F : E4RoundFamily n) (p_bits : ℕ)
    (p_pilot : Fin L → RatPair) (activeMask : Fin L → Bool)
    (voteCounts r_cnt : Fin (max 2 L) → ℕ)
    (tail : (Fin (max 2 L) → ℕ) → AdaptiveBatchProtocol (QubitVec n) (Fin tLeft → Fin L → Option Bool) 2) :
    AdaptiveBatchProtocol (QubitVec n) (Fin (tLeft + 1) → Fin L → Option Bool) 2 :=
      let m₀ := ∑ i : Fin (max 2 L), r_cnt i
      if hm₀ : 1 ≤ m₀ then
        let ePos : (Σ i : Fin (max 2 L), Fin (r_cnt i)) ≃ Fin m₀ :=
          Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
        let P_pos : Fin m₀ → PauliString n := fun q =>
          let i := (ePos.symm q).1
          if hi : i.val < L then labels ⟨i.val, hi⟩ else pauliId n
        let p_pos : Fin m₀ → RatPair := fun q =>
          let i := (ePos.symm q).1
          if hi : i.val < L then p_pilot ⟨i.val, hi⟩ else RatPair.ofNat 1
        protoBind (F.run P_pos hm₀ p_pos) fun roundOut =>
          protoBind (detPairPicks (B := 2) (max 2 L) (fun i => max 1 (r_cnt i)) (fun _ => le_max_left 1 _) p_bits) fun picks =>
            let roundVote : Fin L → Option Bool := fun l =>
              if hl : l.val < (max 2 L) then
                let i : Fin (max 2 L) := ⟨l.val, hl⟩
                if hr : 0 < r_cnt i then
                  let t' : Fin (r_cnt i) := ⟨(picks i).val, by have := (picks i).isLt; omega⟩
                  (F.project roundOut).voteSign (ePos ⟨i, t'⟩)
                else none
              else none
            let nextCounts : Fin (max 2 L) → ℕ := fun i =>
              voteCounts i +
                if (if hi : i.val < L then
                      if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                    else true) then 1 else 0
            protoMap (fun rest => Fin.cons roundVote rest)
              (tail nextCounts)
      else
        .halt (fun _ _ => none)

def detPairVotingLoopProto {n L : ℕ} (labels : Fin L → PauliString n)
    (F : E4RoundFamily n) (R p_bits : ℕ)
    (p_pilot : Fin L → RatPair) (activeMask : Fin L → Bool) :
    (tLeft : ℕ) → (voteCounts : Fin (max 2 L) → ℕ) →
      AdaptiveBatchProtocol (QubitVec n) (Fin tLeft → Fin L → Option Bool) 2
  | 0, _ => .halt Fin.elim0
  | tLeft + 1, voteCounts =>
      let M₀ := max 2 L
      let ν := 2 ^ R
      let r_cnt : Fin M₀ → ℕ := fun i =>
        if hi : i.val < L then
          if activeMask ⟨i.val, hi⟩ = true then detCount ν voteCounts i else 0
        else 0
      e4VoteStep labels F p_bits p_pilot activeMask voteCounts r_cnt
        (detPairVotingLoopProto labels F R p_bits p_pilot activeMask tLeft)

lemma detPairVotingLoopProto_succ_pos {n L : ℕ} (labels : Fin L → PauliString n)
    (F : E4RoundFamily n) (R p_bits : ℕ)
    (p_pilot : Fin L → RatPair) (activeMask : Fin L → Bool)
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
    let p_pos : Fin (∑ i : Fin M₀, r_cnt i) → RatPair := fun q =>
      if hi : (ePos.symm q).1.val < L then p_pilot ⟨(ePos.symm q).1.val, hi⟩ else RatPair.ofNat 1
    detPairVotingLoopProto labels F R p_bits p_pilot activeMask (tLeft + 1) voteCounts =
      protoBind (F.run P_pos hm₀ p_pos) (fun roundOut =>
        protoBind (compiledOffsetCellsProto (B := 2) M₀ (fun i => max 1 (r_cnt i)) (fun _ => le_max_left 1 _) p_bits) fun picks =>
          let roundVote : Fin L → Option Bool := fun l =>
            if hl : l.val < M₀ then
              let i : Fin M₀ := ⟨l.val, hl⟩
              if hr : 0 < r_cnt i then
                (F.project roundOut).voteSign (ePos ⟨i, ⟨(picks i).val, by have := (picks i).isLt; omega⟩⟩)
              else none
            else none
          let nextCounts : Fin M₀ → ℕ := fun i =>
            voteCounts i +
              if (if hi : i.val < L then
                    if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                  else true) then 1 else 0
          protoMap (fun rest => Fin.cons roundVote rest)
            (detPairVotingLoopProto labels F R p_bits p_pilot activeMask tLeft nextCounts)) := by
  rw [detPairVotingLoopProto]
  simp only [detCount_eq (show 1 ≤ max 2 L by omega), Nat.cast_pow, Nat.cast_ofNat]
  dsimp only [e4VoteStep]
  rw [dite_eq_left hm₀]
  simp only [detPairPicks_eq]

lemma detPairVotingLoopProto_succ_neg {n L : ℕ} (labels : Fin L → PauliString n)
    (F : E4RoundFamily n) (R p_bits : ℕ)
    (p_pilot : Fin L → RatPair) (activeMask : Fin L → Bool)
    (tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ)
    (hm₀ : ¬ 1 ≤ ∑ i : Fin (max 2 L),
      if hi : i.val < L then
        if activeMask ⟨i.val, hi⟩ = true then
          pauliPositionCount (max 2 L) (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))) ^ (voteCounts j)) i
        else 0
      else 0) :
    detPairVotingLoopProto labels F R p_bits p_pilot activeMask (tLeft + 1) voteCounts =
      .halt (fun _ _ => none) := by
  rw [detPairVotingLoopProto]
  simp only [detCount_eq (show 1 ≤ max 2 L by omega), Nat.cast_pow, Nat.cast_ofNat]
  dsimp only [e4VoteStep]
  exact dite_eq_right hm₀

theorem detPairVotingLoopProto_spec
    {n L : ℕ} (labels : Fin L → PauliString n) (F : E4RoundFamily n)
    (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (p_pilot : Fin L → RatPair) (activeMask : Fin L → Bool)
    (hact_pos : ∀ l : Fin L, activeMask l = true → 0 < (p_pilot l).toReal)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    let M₀ := max 2 L
    let m_max := 2 * M₀
    let ν := 2 ^ R
    let H := ν ^ 2
    let t_min := pauliStartStrength H m_max a
    let err_copy := pairCopyTVErr a m_max t_min 1 α_pulse p_bits
    F.Spec R m_max a ha_pos ha_le ha_pow err_copy →
    ∀ (tLeft : ℕ) (voteCounts : Fin M₀ → ℕ),
      let P_lp := detPairVotingLoopProto labels F R p_bits p_pilot
        activeMask tLeft voteCounts
      (∀ τ : AdaptiveBatchProtocol.Transcript P_lp, AdaptiveBatchProtocol.transcriptCopies τ ≤ tLeft * (9 * pairN a * ν ^ 3)) ∧
      (∀ ρ : MState (QubitVec n),
        ProtoOutTVLe id P_lp
          (pairVotingLoopProto labels R a ha_pos ha_le ha_pow (fun l => (p_pilot l).toReal) activeMask tLeft voteCounts)
          (AdaptiveBatchProtocol.iidSupply ρ)
          ((tLeft : ℝ) * (((18 * pairN a * ν ^ 3 : ℕ) : ℝ) * err_copy))) := by
  intro M₀ m_max ν H t_min err_copy hF
  have hν4 : 4 ≤ ν := by
    dsimp only [ν]; calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
  have hN1 : 1 ≤ pairN a := e4_pairN_ge_one ha_pos ha_le ha_pow
  have hH1 : 1 ≤ H := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
  have hm_max_pos : 1 ≤ m_max := by dsimp only [m_max, M₀]; omega
  have ht_min_pos : 0 < t_min := (pauliStartStrength_spec hH1 hm_max_pos ha_pos).1
  have herr_nn : 0 ≤ err_copy := by dsimp only [err_copy, pairCopyTVErr, pairVerifFieldBound]; positivity
  intro tLeft; induction tLeft with
  | zero =>
      intro voteCounts P_lp
      refine ⟨fun _ => Nat.zero_le _, fun ρ => ?_⟩
      dsimp only [P_lp, detPairVotingLoopProto, pairVotingLoopProto]
      exact (ProtoOutTVLe.refl _ _).mono (by simp)
  | succ tLeft ih =>
      intro voteCounts P_lp
      let w : Fin M₀ → ℝ := fun i => ((2 : ℝ) ^ (-(2 * (ν : ℤ)))) ^ (voteCounts i)
      let r_cnt : Fin M₀ → ℕ := fun i =>
        if hi : i.val < L then
          if activeMask ⟨i.val, hi⟩ = true then pauliPositionCount M₀ w i else 0
        else 0
      let m₀ := ∑ i : Fin M₀, r_cnt i
      by_cases hm₀ : 1 ≤ m₀
      · have hc_eq := detPairVotingLoopProto_succ_pos labels F R p_bits p_pilot
          activeMask tLeft voteCounts hm₀
        have hi_eq := pairVotingLoopProto_succ_pos labels R a ha_pos ha_le ha_pow (fun l => (p_pilot l).toReal)
          activeMask tLeft voteCounts hm₀
        have hw_pos : ∀ i : Fin M₀, 0 < w i := fun i => by dsimp only [w]; positivity
        have hW_pos : 0 < ∑ j : Fin M₀, w j :=
          Finset.sum_pos (fun j _ => hw_pos j) ⟨⟨0, by dsimp only [M₀]; omega⟩, Finset.mem_univ _⟩
        have hpc := (pauliPositionCount_spec (show 1 ≤ M₀ by dsimp only [M₀]; omega) w
          (fun i => (hw_pos i).le) hW_pos).2
        have hm₀_le : m₀ ≤ m_max := by
          calc m₀ ≤ ∑ i : Fin M₀, pauliPositionCount M₀ w i :=
                Finset.sum_le_sum fun i _ => by dsimp only [r_cnt]; split_ifs <;> omega
            _ ≤ 2 * M₀ := hpc
        have hsum_max1 : ∑ i : Fin M₀, max 1 (r_cnt i) ≤ 3 * M₀ := by
          calc ∑ i : Fin M₀, max 1 (r_cnt i)
              ≤ ∑ i : Fin M₀, (1 + r_cnt i) := Finset.sum_le_sum fun i _ => by omega
            _ = M₀ + m₀ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
            _ ≤ 3 * M₀ := by dsimp only [m_max] at hm₀_le; omega
        have hoff_tv : (∑ i : Fin M₀, ((max 1 (r_cnt i) : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_bits : ℝ)) ≤
            ((9 * pairN a * ν ^ 3 : ℕ) : ℝ) * err_copy := by
          have h3M : (∑ i : Fin M₀, ((max 1 (r_cnt i) : ℕ) : ℝ)) ≤ 2 * (m_max : ℝ) := by
            have h1 : (∑ i : Fin M₀, ((max 1 (r_cnt i) : ℕ) : ℝ)) ≤ ((3 * M₀ : ℕ) : ℝ) := by
              rw [← Nat.cast_sum]; exact Nat.cast_le.mpr hsum_max1
            have h2 : ((3 * M₀ : ℕ) : ℝ) ≤ 2 * (m_max : ℝ) := by dsimp only [m_max]; push_cast; linarith
            exact h1.trans h2
          have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
          have hMmax1 : (1 : ℝ) ≤ (max 1 (Nat.ceil (1 / t_min)) : ℝ) := le_max_left 1 _
          have hm_le_err : (m_max : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) ≤ err_copy := by
            dsimp only [err_copy, pairCopyTVErr, pairVerifFieldBound]
            have h1 : (m_max : ℝ) ≤ (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) m_max, hMmax1]
            have hnn : 0 ≤ ((pauliS a : ℝ) + 64 * (1 : ℝ) ^ 2 * (m_max : ℝ) * (pauliS a : ℝ) / t_min +
                1 * (m_max : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse := by positivity
            nlinarith
          have h2_le_9 : (2 : ℝ) ≤ ((9 * pairN a * ν ^ 3 : ℕ) : ℝ) := by
            have hν3 : 1 ≤ ν ^ 3 := Nat.one_le_pow 3 ν (by omega)
            have : 2 ≤ 9 * pairN a * ν ^ 3 := by nlinarith [hN1, hν3]
            exact_mod_cast this
          calc (∑ i : Fin M₀, ((max 1 (r_cnt i) : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_bits : ℝ))
              ≤ (2 * (m_max : ℝ)) * (2 : ℝ) ^ (-(p_bits : ℝ)) := mul_le_mul_of_nonneg_right h3M h2p
            _ = 2 * ((m_max : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) := by ring
            _ ≤ 2 * err_copy := mul_le_mul_of_nonneg_left hm_le_err (by norm_num)
            _ ≤ ((9 * pairN a * ν ^ 3 : ℕ) : ℝ) * err_copy := mul_le_mul_of_nonneg_right h2_le_9 herr_nn
        let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀ :=
          Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
        let P_pos : Fin m₀ → PauliString n := fun q =>
          if hi : (ePos.symm q).1.val < L then labels ⟨(ePos.symm q).1.val, hi⟩ else pauliId n
        let p_pos : Fin m₀ → RatPair := fun q =>
          if hi : (ePos.symm q).1.val < L then p_pilot ⟨(ePos.symm q).1.val, hi⟩ else RatPair.ofNat 1
        have hp_pos : ∀ q : Fin m₀, 0 < (p_pos q).toReal := fun q => by
          dsimp only [p_pos]
          split_ifs with hi
          · have hlt0 : 0 < r_cnt (ePos.symm q).1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (ePos.symm q).2.isLt
            have hrc : r_cnt (ePos.symm q).1 =
                if activeMask ⟨(ePos.symm q).1.val, hi⟩ = true then pauliPositionCount M₀ w (ePos.symm q).1 else 0 := by
              dsimp only [r_cnt]; exact dite_eq_left hi
            rw [hrc] at hlt0
            by_cases hact : activeMask ⟨(ePos.symm q).1.val, hi⟩ = true
            · exact hact_pos _ hact
            · simp [hact] at hlt0
          · norm_num [RatPair.toReal_ofNat]

        have hrd := hF P_pos hm₀ hm₀_le p_pos hp_pos
        refine ⟨?_, ?_⟩
        · dsimp only [P_lp]
          rw [hc_eq]
          intro τ
          refine (protoBind_transcriptCopies_le _ _ hrd.1 (fun _ τ2 =>
            protoBind_transcriptCopies_le (C₂ := tLeft * (9 * pairN a * ν ^ 3)) _ _
              (fun τp => (compiledOffsetCellsProto_copies _ _ _ _ τp).le)
              (fun _ τ3 => by rw [protoMap_transcriptCopies]; exact (ih _).1 _) τ2) τ).trans_eq (by dsimp only [ν]; ring)
        · intro ρ
          refine ProtoOutTVLe.of_proto_eq hc_eq hi_eq ?_
          have hp_eq : (fun q => (p_pos q).toReal) =
              (fun q => if hi : (ePos.symm q).1.val < L then
                (p_pilot ⟨(ePos.symm q).1.val, hi⟩).toReal else 1) := by
            funext q
            dsimp only [p_pos]
            split_ifs <;> simp [RatPair.toReal_ofNat]
          have htv := hrd.2 ρ
          rw [hp_eq] at htv
          refine ProtoOutTVLe.mono
            (ε₁ := ((9 * pairN a * ν ^ 3 : ℕ) : ℝ) * err_copy +
              (((9 * pairN a * ν ^ 3 : ℕ) : ℝ) * err_copy +
                (tLeft : ℝ) * (((18 * pairN a * ν ^ 3 : ℕ) : ℝ) * err_copy))) ?_
            (by push_cast; ring_nf; exact le_rfl)
          refine ProtoOutTVLe.protoBindVal (πα := F.project) (πβ := id) htv (fun roundOut => ?_)
          refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := id)
            ((compiledOffsetCellsProto_tv M₀ (fun i => max 1 (r_cnt i)) (fun _ => le_max_left 1 _) p_bits
              (AdaptiveBatchProtocol.iidSupply ρ)).mono hoff_tv) (fun picks => ?_)
          exact ProtoOutTVLe.protoMap (π' := id) ((ih _).2 ρ) (fun _ => rfl)
      · have hc_eq := detPairVotingLoopProto_succ_neg labels F R p_bits p_pilot
          activeMask tLeft voteCounts hm₀
        have hi_eq := pairVotingLoopProto_succ_neg labels R a ha_pos ha_le ha_pow (fun l => (p_pilot l).toReal)
          activeMask tLeft voteCounts hm₀

        refine ⟨?_, fun ρ => ProtoOutTVLe.of_proto_eq hc_eq hi_eq
            ((ProtoOutTVLe.refl _ _).mono (by positivity))⟩
        dsimp only [P_lp]
        rw [hc_eq]
        exact fun _ => Nat.zero_le _
private noncomputable def e4IdealPilotProb {n L : ℕ} (labels : Fin L → PauliString n)
    (V_J : ℕ) (pilotOuts : Fin V_J → Fin n → Qubit × Qubit) : Fin L → ℝ :=
  fun l => (V_J : ℝ)⁻¹ * ∑ s' : Fin V_J, bellPauliSign (labels l) (pilotOuts s') / 4

private noncomputable def e4IdealActiveMask {n L : ℕ} (labels : Fin L → PauliString n)
    (a : ℝ) (V_J : ℕ) (pilotOuts : Fin V_J → Fin n → Qubit × Qubit) : Fin L → Bool :=
  fun l => decide (2 * a ^ 2 ≤ e4IdealPilotProb labels V_J pilotOuts l)

private noncomputable def e4IdealPost {n M : ℕ} (P : Fin M → PauliString n)
    (a : ℝ) (V_J T : ℕ) (pilotOuts : Fin V_J → Fin n → Qubit × Qubit)
    (roundVotes : Fin T → Fin ((Finset.univ.image P).erase (pauliId n)).card → Option Bool) : Fin M → ℝ :=
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let eL := labelSet.pauliLabelOrder
  let labels : Fin labelSet.card → PauliString n := fun l => (eL.symm l).1
  let p_pilot := e4IdealPilotProb labels V_J pilotOuts
  let activeMask := e4IdealActiveMask labels a V_J pilotOuts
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

private def e4RatPilot {n L V : ℕ} (labels : Fin L → PauliString n)
    (hV : 0 < V) (outs : Fin V → Fin n → Qubit × Qubit) (l : Fin L) : RatPair :=
  bellTallyRat hV (labels l) outs

private def e4Active {L : ℕ} (aExp : ℕ) (p : Fin L → RatPair) (l : Fin L) :=
  ((RatPair.ofNat 2).mul (RatPair.ofPow2Neg aExp).sq).leCheck (p l)

private lemma e4Active_eq {L : ℕ} {a : ℝ} {aExp : ℕ} (ha : a = (2 : ℝ) ^ (-(aExp : ℤ)))
    (p : Fin L → RatPair) :
    e4Active aExp p = fun l => decide (2 * a ^ 2 ≤ (p l).toReal) := by
  funext l
  simp [e4Active, RatPair.leCheck_eq_decide, RatPair.toReal_mul, RatPair.toReal_sq,
    RatPair.toReal_ofNat, RatPair.toReal_ofPow2Neg, ha]

private def e4Output {n V : ℕ} (aExp : ℕ) (hV : 0 < V)
    (P : PauliString n) (outs : Fin V → Fin n → Qubit × Qubit) (sgn : ℝ) :=
  if ((RatPair.ofNat 2).mul (RatPair.ofPow2Neg aExp).sq).leCheck (bellTallyRat hV P outs) = false
  then 0 else sgn * ((RatPair.ofPow2Neg aExp).toReal *
    ((pilotMagNat aExp V (bellTallyInt P outs) : ℤ) : ℝ))

private lemma e4Output_eq {n V : ℕ} {a : ℝ} {aExp : ℕ} (ha : a = (2 : ℝ) ^ (-(aExp : ℤ)))
    (hV : 0 < V) (P : PauliString n) (outs : Fin V → Fin n → Qubit × Qubit) (sgn : ℝ) :
    let p := (bellTallyRat hV P outs).toReal
    e4Output aExp hV P outs sgn =
      if decide (2 * a ^ 2 ≤ p) = false then 0 else sgn * (a * (Int.floor (2 * Real.sqrt p / a) : ℝ)) := by
  intro p
  unfold e4Output
  rw [RatPair.leCheck_eq_decide, RatPair.toReal_mul, RatPair.toReal_sq, RatPair.toReal_ofNat,
    RatPair.toReal_ofPow2Neg, ← ha, Nat.cast_ofNat]
  by_cases h : 2 * a ^ 2 ≤ p
  · have hp : 0 ≤ p := le_trans (by positivity) h
    have hs : 0 ≤ bellTallyInt P outs := by
      change 0 ≤ (bellTallyInt P outs : ℝ) / ((4 * V : ℕ) : ℝ) at hp
      have hpos : (0 : ℝ) < ((4 * V : ℕ) : ℝ) := by positivity
      have := (le_div_iff₀ hpos).mp hp
      rw [zero_mul] at this
      exact_mod_cast this
    rw [pilotMagNat_eq_floor hV hs, ← ha]
    rfl
  · change (if decide (2 * a ^ 2 ≤ p) = false then _ else _) = _
    simp [h]
private noncomputable def e4Post {n M : ℕ} (P : Fin M → PauliString n)
    (aExp V_J T : ℕ) (hV : 0 < V_J) (pilotOuts : Fin V_J → Fin n → Qubit × Qubit)
    (roundVotes : Fin T → Fin ((Finset.univ.image P).erase (pauliId n)).card → Option Bool) : Fin M → ℝ :=
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let eL := labelSet.pauliLabelOrder
  let labels : Fin labelSet.card → PauliString n := fun l => (eL.symm l).1
  fun i =>
    if hId : P i = pauliId n then 1
    else
      let l := eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩
      let posVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card
      let negVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card
      let sgn : ℝ := if negVotes ≤ posVotes then 1 else -1

      e4Output aExp hV (labels l) pilotOuts sgn

private lemma e4Post_eq {n M : ℕ} (P : Fin M → PauliString n)
    {a : ℝ} {aExp : ℕ} (ha : a = (2 : ℝ) ^ (-(aExp : ℤ))) (V T : ℕ) (hV : 0 < V)
    (po : Fin V → Fin n → Qubit × Qubit) :
    e4Post P aExp V T hV po = e4IdealPost P a V T po := by
  funext votes i
  dsimp only [e4Post, e4IdealPost, e4IdealActiveMask, e4IdealPilotProb]
  split
  · rfl
  · rw [e4Output_eq ha]
    simp only [bellTallyRat_toReal]
    rfl

structure E4Compiler where
  build : ∀ (n _m _R e _p : ℕ) (_α : ℝ), (2 : ℝ) ^ (-(e : ℤ)) ≤ 1 / 8 → E4RoundFamily n
  cert : ∀ (n m R e p : ℕ) (α : ℝ) (ha : (2 : ℝ) ^ (-(e : ℤ)) ≤ 1 / 8),
    1 ≤ m → 2 ≤ R → 0 < α →
    let a := (2 : ℝ) ^ (-(e : ℤ))
    (build n m R e p α ha).Spec R m a (by dsimp only [a]; positivity) ha ⟨e,rfl⟩
      (pairCopyTVErr a m (pauliStartStrength ((2 ^ R) ^ 2) m a) 1 α p)

lemma E4Compiler.spec (C : E4Compiler) (n m R e p : ℕ) (α a : ℝ)
    (ha : a = (2 : ℝ) ^ (-(e : ℤ))) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (hm : 1 ≤ m) (hR : 2 ≤ R) (hα : 0 < α) :
    (C.build n m R e p α (ha ▸ ha_le)).Spec R m a ha_pos ha_le ⟨e,ha⟩
      (pairCopyTVErr a m (pauliStartStrength ((2 ^ R) ^ 2) m a) 1 α p) := by
  subst a
  exact C.cert n m R e p α ha_le hm hR hα

def e4Run (C : E4Compiler) {n M : ℕ} (_hM : 2 ≤ M) (P : Fin M → PauliString n)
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
    let m_max := 2 * M₀
    let t_min := pauliStartStrength ((2 ^ R) ^ 2) m_max a
    let C_loop : ℕ := max 1 (T * (18 * pairN a * (2 ^ R) ^ 3))
    let B_coin : ℝ := (pauliS a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
      pairVerifFieldBound a m_max t_min 1 + (m_max : ℝ) / 2
    let α_pulse : ℝ := (2 : ℝ) ^ (-(8 * (J : ℤ))) / (2 * (C_loop : ℝ))
    have hα_pos : 0 < α_pulse := by
      have : (0 : ℝ) < (C_loop : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
      dsimp only [α_pulse]; positivity
    let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * J))))
    let V_J := pauliV a J

    have hV : 0 < V_J := le_max_left 1 _
    let F := C.build n m_max R prm.aExp p_bits α_pulse (prm.ha_eq ▸ ha_le)
    protoBind (protoRepeat V_J (bellPilotStep n)) fun po =>
      let p := e4RatPilot labels hV po
      protoMap (e4Post P prm.aExp V_J T hV po)
        (detPairVotingLoopProto labels F R p_bits p (e4Active prm.aExp p) T (fun _ => 0))

private lemma e4RunLarge (C : E4Compiler)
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
    let _α_pulse : ℝ := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ))
    let _p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
    let _V_J := pauliV prm.a prm.J
    ¬ ((M₀ : ℝ) ≤ prm.a⁻¹ ^ 2) →
    let P_run := e4Run C hM P ε hε0 hε1
    (∀ τ : AdaptiveBatchProtocol.Transcript P_run,
      (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
        ((2 : ℝ) ^ 90 * pairLambda) * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) ∧
    (∀ ρ : MState (QubitVec n),
      ProtoOutTVLe id P_run (pairRunProto hM P ε hε0 hε1)
        (AdaptiveBatchProtocol.iidSupply ρ) ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))))) := by
  intro labelSet L M₀ d₀ prm m_max t_min T C_loop B_coin α_pulse p_bits V_J hsmall P_run
  let eL := labelSet.pauliLabelOrder
  let labels : Fin L → PauliString n := fun l => (eL.symm l).1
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

  have hV : 0 < V_J := le_max_left 1 _
  let F := C.build n m_max prm.hExp prm.aExp p_bits α_pulse (prm.ha_eq ▸ ha_le8)
  let K_lp := fun po : Fin V_J → Fin n → Qubit × Qubit =>
    let p := e4RatPilot labels hV po
    detPairVotingLoopProto labels F prm.hExp p_bits p (e4Active prm.aExp p) T (fun _ => 0)
  let P_pil_id := protoRepeat V_J (bellPilotStep n)
  let K_lp_id : (Fin V_J → Fin n → Qubit × Qubit) →
      AdaptiveBatchProtocol (QubitVec n) (Fin T → Fin L → Option Bool) 2 :=
    fun pilotOuts => pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow
      (e4IdealPilotProb labels V_J pilotOuts) (e4IdealActiveMask labels prm.a V_J pilotOuts)
      T (fun _ : Fin M₀ => 0)
  let post := e4IdealPost P prm.a V_J T

  have hc_eq : P_run =
      protoBind P_pil_id fun po => protoMap (post po) (K_lp po) := by
    dsimp only [P_run, e4Run]
    rw [dite_eq_right hsmall]
    refine congrArg (protoBind P_pil_id) ?_
    funext po
    exact congrArg (fun g => protoMap g (K_lp po)) (e4Post_eq P prm.ha_eq V_J T hV po)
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

  have hloop_spec (po : Fin V_J → Fin n → Qubit × Qubit) :
      (∀ τ : AdaptiveBatchProtocol.Transcript (K_lp po), AdaptiveBatchProtocol.transcriptCopies τ ≤
        T * (9 * pairN prm.a * (2 ^ prm.hExp) ^ 3)) ∧
      ∀ ρ : MState (QubitVec n), ProtoOutTVLe id (K_lp po) (K_lp_id po) (AdaptiveBatchProtocol.iidSupply ρ)
        ((T : ℝ) * (((18 * pairN prm.a * (2 ^ prm.hExp) ^ 3 : ℕ) : ℝ) *
          pairCopyTVErr prm.a m_max t_min 1 α_pulse p_bits)) := by
    let p := e4RatPilot labels hV po
    have hact_pos : ∀ l, e4Active prm.aExp p l = true → 0 < (p l).toReal := by
      rw [e4Active_eq prm.ha_eq]
      exact fun _ hl => lt_of_lt_of_le (by positivity) (of_decide_eq_true hl)
    have hs := detPairVotingLoopProto_spec labels F prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow
      p (e4Active prm.aExp p) hact_pos hα_pos p_bits
      (C.spec n m_max prm.hExp prm.aExp p_bits α_pulse prm.a prm.ha_eq ha_pos ha_le8 hm_max_pos hR2 hα_pos)
      T (fun _ => 0)
    refine ⟨hs.1, ?_⟩
    have hp : (fun l => (p l).toReal) = e4IdealPilotProb labels V_J po :=
      funext fun l => bellTallyRat_toReal hV (labels l) po
    have hm : e4Active prm.aExp p = e4IdealActiveMask labels prm.a V_J po := by
      rw [e4Active_eq prm.ha_eq]
      funext l
      simp only [e4IdealActiveMask, ← hp]
    intro ρ
    refine ProtoOutTVLe.of_proto_eq rfl ?_ (hs.2 ρ)
    exact congrArg₂ (fun x y => pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow x y T (fun _ => 0))
      hp.symm hm.symm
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

  constructor
  · intro τ
    have hnat : AdaptiveBatchProtocol.transcriptCopies τ ≤ 2 * V_J + T * (9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) := by
      refine transcriptCopies_le_nat_of_proto_eq hc_eq _ (fun τ' => ?_) τ
      refine protoBind_transcriptCopies_le _ _ ?_ ?_ τ'
      · intro τp
        exact (protoRepeat_copies_le V_J (bellPilotStep n)
          (fun τ1 => (twoCopyStep_copies _ τ1).le) τp).trans_eq (by ring)
      · intro po τv
        rw [protoMap_transcriptCopies]
        exact (hloop_spec po).1 _
    have hpl_ge1 : 1 ≤ paperLog (2 + (d₀ : ℝ)) := paperLog_ge_one _
    have hTν3 : (T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (prm.H : ℝ) := by
      have hH_eq : prm.H = (2 ^ prm.hExp) ^ 2 := by rw [prm.hH_eq, ← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
      have hmul : T * (2 ^ prm.hExp) ^ 3 ≤ 16 * prm.J * prm.H := by
        rw [hH_eq, show (2 ^ prm.hExp) ^ 3 = prm.ν * (2 ^ prm.hExp) ^ 2 by rw [prm.hν_eq]; ring, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self (16 * prm.J) prm.ν)
      exact_mod_cast hmul
    have htot_r : (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
        2 * (V_J : ℝ) + 9 * (pairN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) := by
      have h1 : (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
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
    calc (AdaptiveBatchProtocol.transcriptCopies τ : ℝ)
        ≤ (16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
          linarith only [htot_r, hVJ_fac, hloop_r]
      _ ≤ (16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * ((16 : ℝ) ^ 4 * ε⁻¹ ^ 4) * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha4
            (by have := pauliC1_pos; have := pairLambda_pos; positivity)) (Nat.cast_nonneg _)) (by linarith only [hpl_ge1])
      _ = ((16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * (16 : ℝ) ^ 4) * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by ring
      _ ≤ ((2 : ℝ) ^ 90 * pairLambda) * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_sum (by positivity))
            (Nat.cast_nonneg _)) (by linarith only [hpl_ge1])

  · intro ρ
    refine ProtoOutTVLe.of_proto_eq hc_eq hi_eq ?_
    refine ProtoOutTVLe.mono (ε₁ := 0 + (2 : ℝ) ^ (-(8 * (prm.J : ℤ)))) ?_ (by simp)
    exact ProtoOutTVLe.protoBindVal (ProtoOutTVLe.refl _ _) fun po =>
      ProtoOutTVLe.protoMap (π' := id) (((hloop_spec po).2 ρ).mono htv_budget) fun _ => rfl

def detPairOutDen {n M : ℕ} (_hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1) : ℕ :=
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
  let M₀ := max 2 L
  let d := (pauliCommMatrix P).rank / 2
  let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  if (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2 then
    max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
  else 2 ^ prm.aExp

lemma detPairOutDen_pos {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < detPairOutDen hM P ε hε0 hε1 := by
  unfold detPairOutDen; dsimp only
  split_ifs
  · exact le_max_left 1 _
  · exact Nat.two_pow_pos _
private lemma e4Direct_exact_rat {K : ℕ} (x : Fin K → Qubit) :
    ∃ z : ℤ, z.natAbs ≤ K ∧
      (K : ℝ)⁻¹ * (∑ j, if x j = 0 then (1 : ℝ) else -1) = (z : ℝ) / (K : ℝ) := by
  let z : ℤ := ∑ j, if x j = 0 then (1 : ℤ) else -1
  have hz : |z| ≤ (K : ℤ) := by
    calc |z| ≤ ∑ j, |(if x j = 0 then (1 : ℤ) else -1)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _j : Fin K, (1 : ℤ) := Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      _ = (K : ℤ) := by simp
  refine ⟨z, by exact_mod_cast (show (z.natAbs : ℤ) ≤ K by rw [Int.natCast_natAbs]; exact hz), ?_⟩
  rw [inv_mul_eq_div]
  congr 1
  simp [z, apply_ite Int.cast]

private lemma e4Voted_exact_rat {n V D : ℕ} (P : PauliString n)
    (xs : Fin V → Fin n → Qubit × Qubit) (hV : 0 < V)
    {a : ℝ} (ha : 0 < a) (he : a = 1 / (D : ℝ)) (positive : Prop) [Decidable positive] :
    let p : ℝ := (V : ℝ)⁻¹ * ∑ j, bellPauliSign P (xs j) / 4
    ∃ z : ℤ, z.natAbs ≤ D ∧
      (if positive then (1 : ℝ) else -1) * (a * (⌊2 * Real.sqrt p / a⌋ : ℤ)) = (z : ℝ) / (D : ℝ) := by
  intro p
  have hp : p ≤ 1 / 4 := by
    dsimp only [p]
    rw [inv_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr hV : (0 : ℝ) < V)]
    calc ∑ j, bellPauliSign P (xs j) / 4
        ≤ ∑ _j : Fin V, (1 / 4 : ℝ) := Finset.sum_le_sum fun j _ => by
          linarith [(bellPauliSign_bounds P (xs j)).2]
      _ = _ := by simp [mul_comm]
  have hs : Real.sqrt p ≤ 1 / 2 := by
    apply (Real.sqrt_le_iff).mpr
    constructor <;> linarith
  let m : ℤ := ⌊2 * Real.sqrt p / a⌋
  have hm : 0 ≤ m := Int.floor_nonneg.mpr (by positivity)
  have hm' : m ≤ (D : ℤ) := by
    have h : (m : ℝ) ≤ (D : ℝ) := by
      apply (Int.floor_le _).trans
      rw [he, one_div, div_inv_eq_mul]
      nlinarith [Nat.cast_nonneg (α := ℝ) D]
    exact_mod_cast h
  refine ⟨if positive then m else -m, by split_ifs <;> omega, ?_⟩
  change (if positive then (1 : ℝ) else -1) * (a * (m : ℝ)) = _
  rw [he]
  split_ifs <;> simp [div_eq_mul_inv, mul_comm]

private lemma e4OutputRat {n V D : ℕ} (P : PauliString n)
    (xs : Fin V → Fin n → Qubit × Qubit) (hV : 0 < V)
    {a : ℝ} {e : ℕ} (ha : 0 < a) (he : a = 1 / (D : ℝ)) (hae : a = (2 : ℝ) ^ (-(e : ℤ)))
    (positive : Prop) [Decidable positive] :
    ∃ z : ℤ, z.natAbs ≤ D ∧
      e4Output e hV P xs (if positive then (1 : ℝ) else -1) = (z : ℝ) / (D : ℝ) := by
  rw [e4Output_eq hae]
  simp only [bellTallyRat_toReal]
  split
  · exact ⟨0, Nat.zero_le _, by simp⟩
  · exact e4Voted_exact_rat P xs hV ha he positive

set_option maxHeartbeats 2000000 in
lemma e4Run_out_exact_rat (C : E4Compiler)
    {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (τ : (e4Run C hM P ε hε0 hε1).Transcript) (i : Fin M) :
    let D := detPairOutDen hM P ε hε0 hε1
    ∃ z : ℤ, z.natAbs ≤ D ∧
      AdaptiveBatchProtocol.transcriptOut τ i = (z : ℝ) / (D : ℝ) := by
  intro D
  revert τ
  unfold e4Run
  dsimp only [D, detPairOutDen]
  set prm := Classical.choice (exists_pairNoCapParams
    (show 2 ≤ max 2 ((Finset.image P Finset.univ).erase (pauliId n)).card by omega)
    ((pauliCommMatrix P).rank / 2)
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  by_cases hsmall : ((max 2 ((Finset.image P Finset.univ).erase (pauliId n)).card : ℕ) : ℝ) ≤ prm.a⁻¹ ^ 2
  · rw [dite_eq_left hsmall, ite_eq_left hsmall]
    intro τ
    let K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
    have hKpos : 0 < K_dir := le_max_left 1 _
    rw [congrFun (protoMap_transcriptOut _ _ τ) i]
    split
    · refine ⟨(K_dir : ℤ), by rw [Int.natAbs_natCast], ?_⟩
      have hKR : (K_dir : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
      change (1 : ℝ) = ((K_dir : ℤ) : ℝ) / (K_dir : ℝ)
      simp [div_self hKR]
    · exact e4Direct_exact_rat _
  · rw [dite_eq_right hsmall, ite_eq_right hsmall]
    intro τ
    set D₂ := 2 ^ prm.aExp
    have hDpos : 0 < D₂ := Nat.two_pow_pos _
    have ha_eq : prm.a = 1 / (D₂ : ℝ) := by
      dsimp only [D₂]; rw [prm.ha_eq, _root_.zpow_neg, zpow_natCast]; simp [one_div]
    have hV_pos : 0 < pauliV prm.a prm.J := le_max_left 1 _
    obtain ⟨τp, τv, hτ⟩ := protoBind_transcriptOut_exists _ _ τ
    rw [hτ, congrFun (protoMap_transcriptOut _ _ τv) i]
    dsimp only [e4Post]
    split
    · refine ⟨(D₂ : ℤ), by simp, ?_⟩
      have hDR : (D₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
      simp
    · exact e4OutputRat _ _ hV_pos prm.ha_pos ha_eq prm.ha_eq _

theorem e4Run_spec (C : E4Compiler) :
    ∃ (C_pair : ℝ), 0 < C_pair ∧
    ∀ {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
      {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1),
      let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
      let M₀ := max 2 labelSet.card
      let d₀ := (pauliCommMatrix P).rank / 2
      let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
        (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
      let prot := e4Run C hM P ε hε0 hε1
      (∀ τ : AdaptiveBatchProtocol.Transcript prot,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          C_pair * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) ∧
      ∀ (ρ : MState (QubitVec n)),
        ProtoOutTVLe id prot (pairRunProto hM P ε hε0 hε1)
          (AdaptiveBatchProtocol.iidSupply ρ) ((2 : ℝ) ^ (-(8 * (prm.J : ℤ)))) := by

  obtain ⟨C₀, hC₀, hs⟩ := prop_pair_run
  refine ⟨max C₀ ((2 : ℝ) ^ 90 * pairLambda), lt_of_lt_of_le hC₀ (le_max_left _ _), ?_⟩
  intro n M hM P ε hε0 hε1 labelSet M₀ d₀ prm prot
  have hlog : 0 ≤ paperLog (2 + (d₀ : ℝ)) := zero_le_one.trans (paperLog_ge_one _)
  by_cases hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2
  · have he : prot = pairRunProto hM P ε hε0 hε1 := by
      dsimp only [prot, e4Run, pairRunProto]
      rw [dite_eq_left hsmall, dite_eq_left hsmall]
    dsimp only [prot]
    dsimp only [prot] at he
    rw [he]
    refine ⟨fun τ => ((hs hM P hε0 hε1).1 τ).trans ?_, fun ρ => (ProtoOutTVLe.refl _ _).mono (by positivity)⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity)) (Nat.cast_nonneg _)) hlog
  · have h := e4RunLarge C hM P hε0 hε1 hsmall
    refine ⟨fun τ => (h.1 τ).trans ?_, h.2⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity)) (Nat.cast_nonneg _)) hlog

def e4Trotter (D α : ℝ) : ℕ := max 1 ⌈D ^ 2 / α⌉₊
def e4SynthBits (R m : ℕ) (α : ℝ) : ℕ :=
  max 1 ⌈Real.logb 2 (2 * ((R : ℝ) * ((6 * m : ℕ) : ℝ)) / α)⌉₊

lemma e4Trotter_spec (D : ℝ) {α : ℝ} (hα : 0 < α) :
    D ^ 2 / (2 * (e4Trotter D α : ℝ)) ≤ α / 2 := by
  have hr : 0 < (e4Trotter D α : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
  have h : D ^ 2 / α ≤ (e4Trotter D α : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  rw [div_le_iff₀ hα] at h
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [h]

lemma e4SynthBits_spec {R m : ℕ} (hR : 1 ≤ R) (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α) :
    (R : ℝ) * ((6 * m : ℕ) : ℝ) * (2 : ℝ) ^ (-(e4SynthBits R m α : ℝ)) ≤ α / 2 := by
  let X := 2 * ((R : ℝ) * ((6 * m : ℕ) : ℝ)) / α
  have hX : 0 < X := by
    have : 0 < R := hR
    have : 0 < m := hm
    dsimp only [X]
    positivity
  have hp : Real.logb 2 X ≤ (e4SynthBits R m α : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have h := Real.rpow_le_rpow_of_exponent_le one_le_two hp
  rw [Real.rpow_logb (by norm_num) (by norm_num) hX] at h
  dsimp only [X] at h
  rw [div_le_iff₀ hα] at h
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [h]

def e4DetCompiler (synth : UniformFiniteSynth1) : E4Compiler where
  build n m R e p α ha :=
    let a := (2 : ℝ) ^ (-(e : ℤ))
    let D := pairPulseD a m (pauliStartStrength ((2 ^ R) ^ 2) m a) 1
    let r := e4Trotter D α
    { Out := DetPairRetryOut n
      run := fun P hm q => detPairRoundProto synth P R e ha hm q r (e4SynthBits r m α) p
      project := DetPairRetryOut.toIdeal }
  cert := by
    intro n m R e p α ha hm hR hα a m₀ P hm₀ hle q hq
    let D := pairPulseD a m (pauliStartStrength ((2 ^ R) ^ 2) m a) 1
    let r := e4Trotter D α
    have hr : 1 ≤ r := le_max_left 1 _
    exact detPairRoundProto_spec synth P R hR e ha hm₀ hle q hq hα r (e4SynthBits r m α) p hr
      (le_max_left 1 _) (e4Trotter_spec D hα) (e4SynthBits_spec hr hm hα)

/-- Single deterministic paired run with the same small-list branch as the ideal estimator. -/
def detPairRunProto (synth : UniformFiniteSynth1) {n M : ℕ} (hM : 2 ≤ M)
    (P : Fin M → PauliString n) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :=
  e4Run (e4DetCompiler synth) hM P ε hε0 hε1

theorem detPairRunProto_spec (synth : UniformFiniteSynth1) :
    ∃ (C_pair : ℝ), 0 < C_pair ∧
    ∀ {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
      {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1),
      let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
      let M₀ := max 2 labelSet.card
      let d₀ := (pauliCommMatrix P).rank / 2
      let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
        (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
      let prot := detPairRunProto synth hM P ε hε0 hε1
      (∀ τ : AdaptiveBatchProtocol.Transcript prot,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          C_pair * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) ∧
      ∀ (ρ : MState (QubitVec n)),
        ProtoOutTVLe id prot (pairRunProto hM P ε hε0 hε1)
          (AdaptiveBatchProtocol.iidSupply ρ) ((2 : ℝ) ^ (-(8 * (prm.J : ℤ)))) := by
  exact e4Run_spec (e4DetCompiler synth)

lemma detPairRunProto_out_exact_rat (synth : UniformFiniteSynth1)
    {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (τ : (detPairRunProto synth hM P ε hε0 hε1).Transcript) (i : Fin M) :
    let D := detPairOutDen hM P ε hε0 hε1
    ∃ z : ℤ, z.natAbs ≤ D ∧
      AdaptiveBatchProtocol.transcriptOut τ i = (z : ℝ) / (D : ℝ) := by
  exact e4Run_out_exact_rat (e4DetCompiler synth) hM P ε hε0 hε1 τ i

end WUP.PauliTomography
