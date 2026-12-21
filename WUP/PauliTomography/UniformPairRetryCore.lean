import WUP.PauliTomography.StructuralE4Retry
import WUP.PauliTomography.UniformRetryRoutes
import WUP.PauliTomography.UniformTransition

/-! # Retry tree with explicit RAM control of activity and transition flags -/
namespace WUP.PauliTomography.UniformPair
open WUP.PauliTomography.UniformRetry
noncomputable section
open WUP.Foundations WUP.WeakMeasurement

def restrictChecked {n M : ℕ} (st : DetPairRetryState n M) (missed : Finset (Fin M)) :
    DetPairRetryState n M :=
  letI := checkIncluded missed st.active
  if h : missed ⊆ st.active then st.restrict missed h
  else { active := ∅, groups := [],
         assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := st.zPrev }

lemma restrictChecked_eq {n M : ℕ} (st : DetPairRetryState n M) (missed : Finset (Fin M)) :
    restrictChecked st missed =
      if h : missed ⊆ st.active then st.restrict missed h
      else { active := ∅, groups := [],
             assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := st.zPrev } := by
  unfold restrictChecked
  rw [checkIncluded_eq]

def flagUpdate {n M : ℕ} (S : Finset (Fin M)) (out : DetPairTransitionOut n S.card) :
    DetPairTransitionOut n S.card :=
  { out with passed := selectFlags S out.passed }

lemma flagUpdate_eq {n M : ℕ} (S : Finset (Fin M)) (out : DetPairTransitionOut n S.card) :
    flagUpdate S out = out := by
  unfold flagUpdate
  rw [selectFlags_eq]

def routeFlags {n M : ℕ} {β : Type*} (S : Finset (Fin M))
    (k : DetPairTransitionOut n S.card → β) : DetPairTransitionOut n S.card → β :=
  fun raw => k (flagUpdate S raw)

lemma routeFlags_eq {n M : ℕ} {β : Type*} (S : Finset (Fin M))
    (k : DetPairTransitionOut n S.card → β) : routeFlags S k = k := by
  funext raw; unfold routeFlags; rw [flagUpdate_eq]

noncomputable def quarter {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → DetPairRetryState n m₀ → AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : DetPairRetryState n m₀) :
    AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m₀) 2 :=
  if 0 < runActive curSt.active then
    protoBind (sub qIdx qFin qE curSt) fun o₁ =>
      let missSt := restrictChecked curSt o₁.missed
      protoMap (fun o₂ =>
        { passedState := o₁.passedState.merge o₂.passedState
          missed := o₂.missed
          voteSign := fun i => runMerge (o₁.voteSign i) (o₂.voteSign i) })
        (sub qIdx qFin qE missSt)
  else
    .halt { passedState := { active := ∅, groups := [],
                             assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := curSt.zPrev }
            missed := ∅, voteSign := fun _ => none }

theorem quarter_eq {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → DetPairRetryState n m₀ → AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m₀) 2) :
    quarter sub = detPairRetryQuarter sub := by
  funext idx f e st
  by_cases h : st.active.Nonempty <;>
    simp only [quarter, runMerge_eq, runActive_eq, Finset.card_pos, restrictChecked_eq, detPairRetryQuarter,h,↓reduceIte]
  rfl

abbrev Transition := ∀ {n m G : ℕ},
    1 ≤ m → (aExp uExp E : ℕ) → Bool →
    (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8 →
    DetPairSavedBundle n m G → (Fin m → RatPair) → (Fin m → RatPair) →
    ℕ → ℕ → ℕ → AdaptiveBatchProtocol (QubitVec n) (DetPairTransitionOut n m) 2

noncomputable def retryCore (tr : Transition)
    {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R aExp : ℕ) (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm₀ : 1 ≤ m₀) (p_pos_rat : Fin m₀ → RatPair)
    (R_trot p_sk p_bits : ℕ) :
    (r : ℕ) → (idx : ℕ) → (isFinal : Bool) → (E_end : ℕ) →
      DetPairRetryState n m₀ →
      AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m₀) 2
  | 0, idx, isFinal, E_end, cst =>
      letI := checkActive cst.active
      if hne : cst.active.Nonempty then
        let H := (2 ^ R) ^ 2
        let t_cur := pauliScheduleStrengthExp H m₀ aExp idx
        let t_next := pauliScheduleStrengthExp H m₀ aExp (idx + 1)
        if hwf : (∀ g : Fin cst.groups.length, (cst.groups.get g).2.uExp = t_cur) ∧
            (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
              (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
              hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂) then
          let cbun := cst.toBundle P_pos t_cur hne hwf.1 hwf.2.1 hwf.2.2
          let eA := cst.active.pauliActiveOrder
          have hm_act : 1 ≤ cst.active.card := Finset.card_pos.mpr hne
          let p_sub : Fin cst.active.card → RatPair := fun q => p_pos_rat (eA.symm q).1
          let z_sub : Fin cst.active.card → RatPair := fun q => cst.zPrev (eA.symm q).1
          protoMap (routeFlags cst.active fun out : DetPairTransitionOut n cst.active.card =>
            let passedSet : Finset (Fin m₀) :=
              cst.active.filter fun i => if hi : i ∈ cst.active then out.passed (eA ⟨i, hi⟩) = true else false
            let missedSet : Finset (Fin m₀) := cst.active \ passedSet
            let newState : DetPairRetryState n m₀ :=
              { active := passedSet
                groups := [⟨cst.active.card, out.outVerif⟩]
                assign := fun i hi =>
                  have hiA : i ∈ cst.active := (Finset.mem_filter.mp hi).1
                  ⟨⟨0, by simp⟩, eA ⟨i, hiA⟩⟩
                zPrev := fun i => if hi : i ∈ cst.active then out.zNew (eA ⟨i, hi⟩) else cst.zPrev i }
            { passedState := newState
              missed := missedSet
              voteSign := fun i => if hi : i ∈ cst.active then out.voteSign (eA ⟨i, hi⟩) else none })
            (tr hm_act aExp t_next E_end isFinal
              ha_le cbun p_sub z_sub R_trot p_sk p_bits)
        else
          .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), cst.zPrev⟩,
                  missed := cst.active, voteSign := fun _ => none }
      else
        .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), cst.zPrev⟩,
                missed := ∅, voteSign := fun _ => none }
  | r + 1, idx, isFinal, E_end, cst =>
      let qLen := 4 ^ r
      let kScale := 2 ^ (r + 1)
      let sub := retryCore tr P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits r
      protoBind (quarter sub idx false kScale cst) fun o0 =>
      protoBind (quarter sub (idx + qLen) false kScale o0.passedState) fun o1 =>
      protoBind (quarter sub (idx + 2 * qLen) false kScale o1.passedState) fun o2 =>
      protoMap (fun o3 : DetPairRetryOut n m₀ =>
        { passedState := o3.passedState
          missed := o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed
          voteSign := o3.voteSign })
        (quarter sub (idx + 3 * qLen) isFinal E_end o2.passedState)

set_option maxHeartbeats 1600000 in
theorem retryCore_eq (synth : UniformFiniteSynth1) (tr : Transition)
    (htr : @tr = @detPairTransitionProto synth)
    {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R aExp : ℕ) (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm₀ : 1 ≤ m₀) (p_pos_rat : Fin m₀ → RatPair)
    (R_trot p_sk p_bits r : ℕ) :
    retryCore @tr P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits r =
    detPairRetrySubProto synth P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits r := by
  subst tr
  induction r with
  | zero =>
    funext idx f e st
    rw [retryCore,detPairRetrySubProto]
    simp only [routeFlags_eq]
  | succ r ih =>
    funext idx f e st
    rw [retryCore,detPairRetrySubProto,ih,quarter_eq]

end
end WUP.PauliTomography.UniformPair
