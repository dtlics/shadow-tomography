import WUP.PauliTomography.UniformVote
import WUP.PauliTomography.UniformRetryProtocol
import WUP.PauliTomography.UniformRoute

/-! # Voting with a bounded-word controller on every branch -/
namespace WUP.PauliTomography.UniformRetry
open WUP.Foundations WUP.WeakMeasurement

noncomputable def dispatch (synth : UniformFiniteSynth1) {n L : ℕ}
    (labels : Fin L → PauliString n) (R aExp : ℕ) (k : ℕ) (hk : 1 ≤ k)
    (p_pilot_rat : Fin L → RatPair)
    (R_trot p_sk p_bits : ℕ)
    {t : ℕ} (r_cnt : Fin (max 2 L) → ℕ)
    (resume : (Fin L → Option Bool) →
      AdaptiveBatchProtocol (QubitVec n) (Fin t → Fin L → Option Bool) 2) :
    AdaptiveBatchProtocol (QubitVec n) (Fin (t+1) → Fin L → Option Bool) 2 :=
      let M₀ := max 2 L
      let m₀ := ∑ i : Fin M₀, r_cnt i
      if hm₀ : 1 ≤ m₀ then
        let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀ :=
          Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
        let P_pos : Fin m₀ → PauliString n := fun q =>
          let i := (ePos.symm q).1
          if hi : i.val < L then labels ⟨i.val, hi⟩ else pauliId n
        let p_pos_rat : Fin m₀ → RatPair := fun q =>
          let i := (ePos.symm q).1
          if hi : i.val < L then p_pilot_rat ⟨i.val, hi⟩ else RatPair.ofNat 1
        protoBind (roundRAM synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits) fun roundOut =>
          let roundVote : Fin L → Option Bool := fun l =>
            if hl : l.val < M₀ then
              let i : Fin M₀ := ⟨l.val, hl⟩
              runFirst r_cnt roundOut.voteSign i
            else none
          protoMap (fun rest => Fin.cons roundVote rest) (resume roundVote)
      else
        .halt (fun _ _ => none)

noncomputable def drive (synth : UniformFiniteSynth1) {n L : ℕ}
    (labels : Fin L → PauliString n) (R aExp : ℕ) (k : ℕ) (hk : 1 ≤ k)
    (p_pilot_rat : Fin L → RatPair) (activeMask : Fin L → Bool)
    (R_trot p_sk p_bits : ℕ) (T : ℕ) :
    (t : ℕ) → (Fin (max 2 L) → ℕ) →
      AdaptiveBatchProtocol (QubitVec n) (Fin t → Fin L → Option Bool) 2
  | 0, _ => .halt Fin.elim0
  | t+1, v =>
      dispatch synth labels R aExp k hk p_pilot_rat R_trot p_sk p_bits
        (runAlloc (2 ^ R) T activeMask v) fun votes =>
          drive synth labels R aExp k hk p_pilot_rat activeMask R_trot p_sk p_bits T t
            (runUpdate (2 ^ R) T activeMask v votes)

/-- Equality of protocols, including every continuation even on a transcript
of probability zero. The inductive invariant bounds all counters on entry. -/
theorem drive_eq (synth : UniformFiniteSynth1) {n L : ℕ}
    (labels : Fin L → PauliString n) (R aExp : ℕ) (k : ℕ) (hk : 1 ≤ k)
    (p_pilot_rat : Fin L → RatPair) (activeMask : Fin L → Bool)
    (R_trot p_sk p_bits : ℕ) (T t : ℕ)
    (v : Fin (max 2 L) → ℕ) (hv : ∀ i, v i + t ≤ T) :
    drive synth labels R aExp k hk p_pilot_rat activeMask R_trot p_sk p_bits T t v =
      detPauliVotingLoopProto synth labels R aExp k hk p_pilot_rat activeMask R_trot p_sk p_bits t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    rw [drive, runAlloc_eq _ _ _ _ (by intro i; have := hv i; omega)]
    have hc : (fun votes => drive synth labels R aExp k hk p_pilot_rat activeMask R_trot p_sk p_bits T t
          (runUpdate (2 ^ R) T activeMask v votes)) =
        (fun votes => detPauliVotingLoopProto synth labels R aExp k hk p_pilot_rat activeMask R_trot p_sk p_bits t
          (update activeMask v votes)) := by
      funext votes
      rw [runUpdate_eq _ _ _ _ hv]
      exact ih _ (update_bound activeMask v votes hv)
    rw [hc]
    unfold dispatch
    have hcard : Fintype.card (Σ i, Fin (alloc (2^R) activeMask v i)) =
        ∑ i, alloc (2^R) activeMask v i := by simp [Fintype.card_sigma]
    simp only [roundRAM_eq,runFirst_eq hcard (alloc_bound _ _ _)]
    rfl

theorem drive_from_zero (synth : UniformFiniteSynth1) {n L : ℕ}
    (labels : Fin L → PauliString n) (R aExp : ℕ) (k : ℕ) (hk : 1 ≤ k)
    (p_pilot_rat : Fin L → RatPair) (activeMask : Fin L → Bool)
    (R_trot p_sk p_bits : ℕ) (T : ℕ) :
    drive synth labels R aExp k hk p_pilot_rat activeMask R_trot p_sk p_bits T T (fun _ => 0) =
      detPauliVotingLoopProto synth labels R aExp k hk p_pilot_rat activeMask R_trot p_sk p_bits T (fun _ => 0) :=
  drive_eq synth labels R aExp k hk p_pilot_rat activeMask R_trot p_sk p_bits T T _ (by simp)

end WUP.PauliTomography.UniformRetry
