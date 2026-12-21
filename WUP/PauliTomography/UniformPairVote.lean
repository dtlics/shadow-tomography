import WUP.PauliTomography.UniformVote
import WUP.PauliTomography.StructuralE4Run
import WUP.PauliTomography.UniformPairRow
import WUP.PauliTomography.UniformPairPicks

/-! # Paired voting using bounded-word row allocation and counter updates -/
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.WeakMeasurement WUP.PauliTomography.UniformRetry

lemma alloc_sum {L : ℕ} (ν : ℕ) (active : Fin L → Bool) (v : Fin (max 2 L) → ℕ) :
    alloc ν active v = fun i : Fin (max 2 L) =>
      if h : i.val < L then
        if active ⟨i,h⟩ = true then pauliPosCountInt (max 2 L) ν (∑ j, v j) v i else 0
      else 0 := by
  funext i
  unfold alloc
  split_ifs <;> try rfl
  have h : 1 ≤ max 2 L := by omega
  rw [pauliPosCountInt_eq_pauliPositionCount h v (fun j => Finset.le_sup (f := v) (Finset.mem_univ j)),
    pauliPosCountInt_eq_pauliPositionCount h v
      (fun j => Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))]

noncomputable def dispatch {n L : ℕ}
    (labels : Fin L → PauliString n) (F : E4RoundFamily n)
    (p_pilot : Fin L → RatPair)
    (p_bits : ℕ)
    {t : ℕ} (r_cnt : Fin (max 2 L) → ℕ)
    (resume : (Fin L → Option Bool) →
      AdaptiveBatchProtocol (QubitVec n) (Fin t → Fin L → Option Bool) 2) :
    AdaptiveBatchProtocol (QubitVec n) (Fin (t+1) → Fin L → Option Bool) 2 :=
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
          protoBind (picks (B := 2) (max 2 L) (fun i => max 1 (r_cnt i)) (fun _ => le_max_left 1 _) p_bits) fun picks =>
            let roundVote : Fin L → Option Bool := fun l =>
              if hl : l.val < (max 2 L) then
                let i : Fin (max 2 L) := ⟨l.val, hl⟩
                runPick r_cnt (F.project roundOut).voteSign i (picks i)
              else none
            protoMap (fun rest => Fin.cons roundVote rest) (resume roundVote)
      else
        .halt (fun _ _ => none)


private noncomputable def dispatchRef {n L : ℕ}
    (labels : Fin L → PauliString n) (F : E4RoundFamily n)
    (p_pilot : Fin L → RatPair)
    (p_bits : ℕ)
    {t : ℕ} (r_cnt : Fin (max 2 L) → ℕ)
    (resume : (Fin L → Option Bool) →
      AdaptiveBatchProtocol (QubitVec n) (Fin t → Fin L → Option Bool) 2) :
    AdaptiveBatchProtocol (QubitVec n) (Fin (t+1) → Fin L → Option Bool) 2 :=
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
            protoMap (fun rest => Fin.cons roundVote rest) (resume roundVote)
      else
        .halt (fun _ _ => none)


private theorem dispatch_eq {n L : ℕ}
    (labels : Fin L → PauliString n) (F : E4RoundFamily n)
    (p_pilot : Fin L → RatPair)
    (p_bits : ℕ)
    {t : ℕ} (r_cnt : Fin (max 2 L) → ℕ)
    (resume : (Fin L → Option Bool) →
      AdaptiveBatchProtocol (QubitVec n) (Fin t → Fin L → Option Bool) 2) 
    (hb : ∑ i, r_cnt i ≤ 2*max 2 L) :
    dispatch labels F p_pilot p_bits r_cnt resume = dispatchRef labels F p_pilot p_bits r_cnt resume := by
  have hcard : Fintype.card (Σ i, Fin (r_cnt i)) = ∑ i, r_cnt i := by simp [Fintype.card_sigma]
  unfold dispatch dispatchRef
  simp only [picks_eq, runPick_eq hcard hb]

noncomputable def drive {n L : ℕ}
    (labels : Fin L → PauliString n) (F : E4RoundFamily n) (R : ℕ)
    (p_pilot : Fin L → RatPair) (activeMask : Fin L → Bool)
    (p_bits : ℕ) (T : ℕ) :
    (t : ℕ) → (Fin (max 2 L) → ℕ) →
      AdaptiveBatchProtocol (QubitVec n) (Fin t → Fin L → Option Bool) 2
  | 0, _ => .halt Fin.elim0
  | t+1, v =>
      dispatch labels F p_pilot p_bits
        (runAlloc (2 ^ R) T activeMask v) fun votes =>
          drive labels F R p_pilot activeMask p_bits T t
            (runUpdate (2 ^ R) T activeMask v votes)

/-- Equality of protocols, including every continuation even on a transcript
of probability zero. The inductive invariant bounds all counters on entry. -/
theorem drive_eq {n L : ℕ}
    (labels : Fin L → PauliString n) (F : E4RoundFamily n) (R : ℕ)
    (p_pilot : Fin L → RatPair) (activeMask : Fin L → Bool)
    (p_bits : ℕ) (T t : ℕ)
    (v : Fin (max 2 L) → ℕ) (hv : ∀ i, v i + t ≤ T) :
    drive labels F R p_pilot activeMask p_bits T t v =
      detPairVotingLoopProto labels F R p_bits p_pilot activeMask t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    rw [drive, runAlloc_eq _ _ _ _ (by intro i; have := hv i; omega)]
    have hc : (fun votes => drive labels F R p_pilot activeMask p_bits T t
          (runUpdate (2 ^ R) T activeMask v votes)) =
        (fun votes => detPairVotingLoopProto labels F R p_bits p_pilot activeMask t
          (update activeMask v votes)) := by
      funext votes
      rw [runUpdate_eq _ _ _ _ hv]
      exact ih _ (update_bound activeMask v votes hv)
    rw [hc]
    rw [dispatch_eq _ _ _ _ _ _ (alloc_bound _ _ _),alloc_sum]
    rfl

theorem drive_from_zero {n L : ℕ}
    (labels : Fin L → PauliString n) (F : E4RoundFamily n) (R : ℕ)
    (p_pilot : Fin L → RatPair) (activeMask : Fin L → Bool)
    (p_bits : ℕ) (T : ℕ) :
    drive labels F R p_pilot activeMask p_bits T T (fun _ => 0) =
      detPairVotingLoopProto labels F R p_bits p_pilot activeMask T (fun _ => 0) :=
  drive_eq labels F R p_pilot activeMask p_bits T T _ (by simp)

end WUP.PauliTomography.UniformPair






